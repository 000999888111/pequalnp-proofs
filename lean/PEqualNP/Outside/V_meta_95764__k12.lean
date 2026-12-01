import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_95764__k12_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev X := Fin 7 → Bool
abbrev F := X → Bool

def target : F :=
  fun x : Fin 7 → Bool =>
    (28365991152858600897488564353712478039 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : Circuit :=
  ⟨[⟨.and, [1, 2]⟩, ⟨.and, [0, 4]⟩, ⟨.and, [7, 5]⟩, ⟨.or, [8, 9]⟩,
    ⟨.and, [4, 5]⟩, ⟨.or, [11, 6]⟩, ⟨.and, [10, 12]⟩, ⟨.and, [3, 13]⟩,
    ⟨.or, [1, 2]⟩, ⟨.and, [0, 15]⟩, ⟨.or, [16, 14]⟩, ⟨.not, [17]⟩], 18⟩

theorem witness_fan : FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by simp, by decide⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem witness_eval : ∀ x : Fin 7 → Bool, witness.eval (List.ofFn x) = target x := by
  decide +kernel

theorem upper : HasCircuitSize 7 target 12 :=
  ⟨witness, witness_fan, by decide, witness_eval⟩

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


namespace CoreSigned

section Live

variable {α : Type} [DecidableEq α]

def build (ops : α → α → Finset α) (goal : α) : ℕ → Finset α → Prop
  | 0, available => goal ∈ available
  | k + 1, available => build ops goal k available ∨
    ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧
      ∃ z ∈ ops a b, build ops goal k (insert z available)

def live (ops : α → α → Finset α) (goal : α) : ℕ → Finset α → Prop
  | 0, s => s = {goal}
  | k + 1, s => live ops goal k s ∨
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ ops a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live ops goal k (insert z rest)

set_option maxRecDepth 100000 in
theorem compress {ops : α → α → Finset α} {goal : α} {k : ℕ} {available : Finset α}
    (h : build ops goal k available) : ∃ s ⊆ available, live ops goal k s := by
  induction k generalizing available with
  | zero =>
    exact ⟨{goal}, Finset.singleton_subset_iff.mpr h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩
    · obtain ⟨s, hs, hrun⟩ := ih skip
      exact ⟨s, hs, Or.inl hrun⟩
    · obtain ⟨t, ht, hrun⟩ := ih tail
      by_cases sub : t ⊆ available
      · exact ⟨t, sub, Or.inl hrun⟩
      · have hzmem : z ∈ t := by
          by_contra hn
          apply sub
          intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ available := by
          intro hh
          exact sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ available := by
          intro u hu
          have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s := insert a (insert b rest)
        have hs : s ⊆ available := Finset.insert_subset ha (Finset.insert_subset hb hrest)
        refine ⟨s, hs, Or.inr ⟨a, by simp [s], b, by simp [s], hab, z, hz,
          fun h => hzout (hs h), rest, rfl, ?_⟩⟩
        simpa [rest, Finset.insert_erase hzmem] using hrun

set_option maxRecDepth 100000 in
theorem live_card {ops : α → α → Finset α} {goal : α} {k : ℕ} {s : Finset α}
    (h : live ops goal k s) : s.card ≤ k + 1 := by
  induction k generalizing s with
  | zero => change s = {goal} at h; simp [h]
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩
    · exact (ih skip).trans (by omega)
    · have hzrest : z ∉ rest := fun hm => hout (by simp [hm])
      have htail := ih tail
      rw [Finset.card_insert_of_notMem hzrest] at htail
      have h₁ := Finset.card_insert_le a (insert b rest)
      have h₂ := Finset.card_insert_le b rest
      omega

set_option maxRecDepth 100000 in
theorem live_separates {ops : α → α → Finset α} {goal : α} (D : α → Prop)
    (hd : D goal) (hops : ∀ a b, ∀ z ∈ ops a b, D z → D a ∨ D b)
    {k : ℕ} {s : Finset α} (h : live ops goal k s) : ∃ w ∈ s, D w := by
  induction k generalizing s with
  | zero => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩
    · exact ih skip
    · obtain ⟨w, hw, hD⟩ := ih tail
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hops a b w hz hD with h | h
        · exact ⟨a, ha, h⟩
        · exact ⟨b, hb, h⟩
      · exact ⟨w, by simp [hw], hD⟩

set_option maxRecDepth 100000 in
theorem first_live {ops : α → α → Finset α} {goal : α} {k : ℕ} {s : Finset α}
    (h : live ops goal (k + 1) s) :
    s = {goal} ∨
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ ops a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live ops goal k (insert z rest) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rcases h with skip | step
    · rcases ih skip with done | ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, tail⟩
      · exact .inl done
      · exact .inr ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, Or.inl tail⟩
    · exact .inr step

end Live

def singles {α : Type} : List α → List (α × List α)
  | [] => []
  | a :: rest => (a, rest) :: (singles rest).map (fun (b, bs) => (b, a :: bs))

def pairs {α : Type} : List α → List (α × α × List α)
  | [] => []
  | a :: rest => (singles rest).map (fun (b, bs) => (a, b, bs)) ++
      (pairs rest).map (fun (b, c, bs) => (b, c, a :: bs))

set_option maxRecDepth 100000 in
theorem pick_one {α : Type} {a : α} {ws : List α} (h : a ∈ ws) :
    ∃ rest, (a, rest) ∈ singles ws ∧ ws.Perm (a :: rest) := by
  induction ws with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with e | h
    · subst x; exact ⟨xs, by simp [singles], .refl _⟩
    · obtain ⟨rest, hm, hp⟩ := ih h
      refine ⟨x :: rest, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(a, rest), hm, rfl⟩), ?_⟩
      exact (hp.cons x).trans (.swap _ _ _)

set_option maxRecDepth 100000 in
theorem pick_two {α : Type} {a b : α} {ws : List α} (ha : a ∈ ws) (hb : b ∈ ws) (hne : a ≠ b) :
    ∃ rest, ((a, b, rest) ∈ pairs ws ∨ (b, a, rest) ∈ pairs ws) ∧
      ws.Perm (a :: b :: rest) := by
  induction ws with
  | nil => simp at ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with h | ha
    · subst x
      obtain ⟨r, hm, hp⟩ := pick_one ((List.mem_cons.mp hb).resolve_left (Ne.symm hne))
      exact ⟨r, .inl (List.mem_append_left _ (List.mem_map.mpr ⟨(b, r), hm, rfl⟩)), hp.cons a⟩
    · rcases List.mem_cons.mp hb with h | hb
      · subst x
        obtain ⟨r, hm, hp⟩ := pick_one (ws := xs) (a := a) (by assumption)
        exact ⟨r, .inr (List.mem_append_left _ (List.mem_map.mpr ⟨(a, r), hm, rfl⟩)),
          (hp.cons b).trans (.swap _ _ _)⟩
      · obtain ⟨r, hm, hp⟩ := ih ha hb
        refine ⟨x :: r, ?_,
          (hp.cons x).trans ((List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons a))⟩
        rcases hm with hm | hm
        · exact .inl (List.mem_append_right _ (List.mem_map.mpr ⟨(a, b, r), hm, rfl⟩))
        · exact .inr (List.mem_append_right _ (List.mem_map.mpr ⟨(b, a, r), hm, rfl⟩))

end CoreSigned

namespace SignedProjection
variable {α β : Type} [DecidableEq α] [DecidableEq β] [Zero β]

def avail (pin : α → β) (S : Finset α) := (S.image pin).erase 0
def lost (pin : α → β) (S : Finset α) := (S.filter fun x => pin x = 0).card

theorem avail_mem (pin : α → β) {S : Finset α} {x : β} :
    x ∈ avail pin S ↔ x ≠ 0 ∧ ∃ a ∈ S, pin a = x := by simp [avail]

theorem avail_mono (pin : α → β) {S T : Finset α} (h : S ⊆ T) : avail pin S ⊆ avail pin T := by
  intro y hy
  obtain ⟨hn,x,hx,rfl⟩ := (avail_mem pin).mp hy
  exact (avail_mem pin).mpr ⟨hn,x,h hx,rfl⟩

theorem avail_cases (pin : α → β) {S : Finset α} {c : α} {x : β} (h : x ∈ avail pin (insert c S)) :
    x = pin c ∨ x ∈ avail pin S := by
  obtain ⟨hn,y,hy,rfl⟩ := (avail_mem pin).mp h
  rcases Finset.mem_insert.mp hy with rfl|hy
  · exact Or.inl rfl
  · exact Or.inr ((avail_mem pin).mpr ⟨hn,y,hy,rfl⟩)

theorem lost_insert (pin : α → β) (c : α) (S : Finset α) :
    lost pin (insert c S) = lost pin S + (if pin c = 0 ∧ c ∉ S then 1 else 0) := by
  by_cases mem : c ∈ S
  · rw [Finset.insert_eq_of_mem mem,ite_eq_right (fun q => q.2 mem),Nat.add_zero]
  · by_cases h : pin c = 0
    · rw [ite_eq_left ⟨h,mem⟩]
      unfold lost
      rw [Finset.filter_insert,ite_eq_left h,Finset.card_insert_of_notMem]
      exact fun q => mem (Finset.mem_filter.mp q).1
    · rw [ite_eq_right (fun q => h q.1),Nat.add_zero]
      unfold lost
      rw [Finset.filter_insert,ite_eq_right h]

theorem projected (pin : α → β) (ops : α → α → Finset α) (ops2 : β → β → Finset β) (goal : α)
    (hgoal : pin goal ≠ 0)
    (maps : ∀ {a b c}, c ∈ ops a b → pin c ∈ ops2 (pin a) (pin b))
    (idA : ∀ {a b c}, c ∈ ops2 a b → a = 0 → c = 0 ∨ c = b)
    (idB : ∀ {a b c}, c ∈ ops2 a b → b = 0 → c = 0 ∨ c = a)
    (idS : ∀ {a b c}, c ∈ ops2 a b → a = b → c = 0 ∨ c = b)
    {k : Nat} {S : Finset α} (h : CoreSigned.live ops goal k S) :
    ∃ j, j + lost pin S ≤ k ∧ ∃ T ⊆ avail pin S, CoreSigned.live ops2 (pin goal) j T := by
  induction k generalizing S with
  | zero =>
    change S = {goal} at h
    subst S
    exact ⟨0,by simp [lost,hgoal],{(pin goal)},by simp [avail,hgoal],rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a,_,b,_,ne,c,op,fresh,U,rfl,tail⟩
    · obtain ⟨j,hj,ws,sub,hws⟩ := ih skip
      exact ⟨j,by omega,ws,sub,hws⟩
    let prev := insert a (insert b U)
    have cnew : c ∉ U := fun h => fresh (by simp [h])
    have repr := maps op
    obtain ⟨j,limit,T,sub,path⟩ := ih tail
    have both (ha : pin a = 0) (hb : pin b = 0) : pin c = 0 := by
      exact (idA repr ha).elim id (fun e => e.trans hb)
    have skipcost : lost pin prev ≤ lost pin (insert c U) + 1 := by
      simp only [prev,lost_insert]
      split_ifs <;> grind
    have liftU : avail pin U ⊆ avail pin prev := avail_mono pin (by intro u hu; simp [prev,hu])
    by_cases useful : pin c ∈ T ∧ pin c ∉ avail pin prev
    · have nz := ((avail_mem pin).mp (sub useful.1)).1
      have df (v : α) (hv : v ∈ prev) : pin c ≠ pin v := by
        intro e
        exact useful.2 ((avail_mem pin).mpr ⟨nz,v,hv,e.symm⟩)
      have da := df a (by simp [prev])
      have db := df b (by simp [prev])
      have ha : pin a ≠ 0 := fun e => (idA repr e).elim nz db
      have hb : pin b ≠ 0 := fun e => (idB repr e).elim nz da
      have distinct : pin a ≠ pin b := fun e => (idS repr e).elim nz db
      have vcost : lost pin prev ≤ lost pin (insert c U) := by
        simp only [prev,lost_insert]
        split_ifs <;> grind
      let V := T.erase (pin c)
      have old (v : β) (hv : v ∈ V) : v ∈ avail pin U :=
        (avail_cases pin (sub (Finset.mem_erase.mp hv).2)).resolve_left (Finset.mem_erase.mp hv).1
      let B := insert (pin a) (insert (pin b) V)
      refine ⟨j+1,by change j+1+lost pin prev ≤ k+1; omega,B,?_,Or.inr ?_⟩
      · intro v hv
        rcases Finset.mem_insert.mp hv with rfl|hv
        · exact (avail_mem pin).mpr ⟨ha,a,by simp,rfl⟩
        rcases Finset.mem_insert.mp hv with rfl|hv
        · exact (avail_mem pin).mpr ⟨hb,b,by simp,rfl⟩
        exact liftU (old _ hv)
      · refine ⟨pin a,by simp [B],pin b,by simp [B],distinct,pin c,?_,?_,V,rfl,?_⟩
        · exact repr
        · simp [B,V,da,db]
        · rwa [show insert (pin c) V = T from Finset.insert_erase useful.1]
    · refine ⟨j,by change j+lost pin prev ≤ k+1; omega,T,?_,path⟩
      intro v hv
      rcases avail_cases pin (sub hv) with rfl|old
      · by_contra miss
        exact useful ⟨hv,miss⟩
      · exact liftU old

end SignedProjection

namespace SignedProjection
variable {n : Nat}

def signedOps (a b : BitVec n) := [a &&& b, a ||| b, a &&& ~~~b, b &&& ~~~a].toFinset

theorem zero_left {a b c : BitVec n} (h : c ∈ signedOps a b) (eq : a = 0) : c = 0 ∨ c = b := by
  subst a
  simpa [signedOps,or_comm] using h

theorem zero_right {a b c : BitVec n} (h : c ∈ signedOps a b) (eq : b = 0) : c = 0 ∨ c = a := by
  subst b
  simpa [signedOps,or_comm] using h

theorem equal_inputs {a b c : BitVec n} (h : c ∈ signedOps a b) (eq : a = b) : c = 0 ∨ c = b := by
  subst a
  simpa [signedOps,or_comm] using h

def signedPin (mask : BitVec n) (base : Fin n) (x : BitVec n) : BitVec n :=
  (if x[base.val] then ~~~x else x) &&& mask

theorem masked_ops (m : BitVec n) {a b c : BitVec n} (h : c ∈ signedOps a b) :
    c &&& m ∈ signedOps (a &&& m) (b &&& m) := by
  simp only [signedOps,List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at *
  rcases h with rfl|rfl|rfl|rfl
  · left; ext i h; simp [Bool.and_assoc, Bool.and_left_comm, Bool.and_comm]
  · right;left; ext i h; simp only [BitVec.getElem_or,BitVec.getElem_and]; cases a[i] <;> cases b[i] <;> simp
  · right;right;left; ext i h
    simp only [BitVec.getElem_and,BitVec.getElem_not]
    cases a[i] <;> cases b[i] <;> cases m[i] <;> decide
  · right;right;right; ext i h
    simp only [BitVec.getElem_and,BitVec.getElem_not]
    cases a[i] <;> cases b[i] <;> cases m[i] <;> decide

def polarity (b : Bool) (x : BitVec n) := if b then ~~~x else x

theorem polarity_ops (i : Fin n) {a b z : BitVec n} (h : z ∈ signedOps a b) :
    polarity (z[i.val]) z ∈ signedOps (polarity (a[i.val]) a) (polarity (b[i.val]) b) := by
  simp only [signedOps,List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at *
  rcases h with rfl|rfl|rfl|rfl <;>
    simp only [BitVec.getElem_and,BitVec.getElem_or,BitVec.getElem_not] <;>
    cases a[i.val] <;> cases b[i.val] <;>
    simp [polarity,BitVec.not_and,BitVec.not_or,BitVec.and_comm,BitVec.or_comm]

theorem signedPin_ops (m : BitVec n) (i : Fin n) {a b z : BitVec n} (h : z ∈ signedOps a b) :
    signedPin m i z ∈ signedOps (signedPin m i a) (signedPin m i b) :=
  masked_ops m (polarity_ops i h)

theorem live_build {α : Type} [DecidableEq α] {ops : α → α → Finset α} {goal : α}
    {k : Nat} {S V : Finset α} (h : CoreSigned.live ops goal k S) (sub : S ⊆ V) :
    CoreSigned.build ops goal k V := by
  induction k generalizing S V with
  | zero => change S = {goal} at h; subst S; exact sub (Finset.mem_singleton_self _)
  | succ k ih =>
    rcases h with skip|⟨a,ha,b,hb,ne,c,opc,_,rest,eq,tail⟩
    · exact Or.inl (ih skip sub)
    · refine Or.inr ⟨a,sub ha,b,sub hb,ne,c,opc,ih tail ?_⟩
      intro v hv
      rcases Finset.mem_insert.mp hv with rfl|hr
      · simp
      · exact Finset.mem_insert_of_mem (sub (eq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hr)))

end SignedProjection

namespace SignedProjection
variable {α : Type} [DecidableEq α]

def generated (ops : α → α → Finset α) (stock : Finset α) : List (α × α × α) → Finset α → Prop
  | [], result => stock = result
  | (a,b,w) :: rest, result =>
    a ∈ stock ∧ b ∈ stock ∧ a ≠ b ∧ w ∈ ops a b ∧ generated ops (insert w stock) rest result

theorem extend_generated {ops : α → α → Finset α} {goal : α} {stock result : Finset α}
    {recipe : List (α × α × α)} {k : ℕ}
    (h : generated ops stock recipe result) (tail : CoreSigned.build ops goal k result) :
    CoreSigned.build ops goal (k + recipe.length) stock := by
  induction recipe generalizing stock with
  | nil => change stock = result at h; simpa [h] using tail
  | cons step rest ih =>
    obtain ⟨a,b,w⟩ := step
    rcases h with ⟨ha,hb,hn,ho,hrest⟩
    change CoreSigned.build ops goal (k+rest.length+1) stock
    exact Or.inr ⟨a,ha,b,hb,hn,w,ho,ih hrest⟩

theorem pad_build {ops : α → α → Finset α} {goal : α} {S : Finset α} {a b : Nat}
    (le : a ≤ b) (ha : CoreSigned.build ops goal a S) : CoreSigned.build ops goal b S := by
  induction le with
  | refl => exact ha
  | step _ ih => exact Or.inl ih

end SignedProjection

namespace SignedProjection
variable {n : Nat}

theorem exclude_cut (m : BitVec n) (i : Fin n) (goal : BitVec n) (k cap : ℕ)
    (S A U : Finset (BitVec n)) (recipes : List (BitVec n × BitVec n × BitVec n))
    (nonzero : signedPin m i goal ≠ 0)
    (bound : ¬ CoreSigned.build signedOps (signedPin m i goal) cap A)
    (regen : generated signedOps A recipes U) (sub : avail (signedPin m i) S ⊆ U)
    (budget : recipes.length + k ≤ cap + lost (signedPin m i) S) :
    ¬ CoreSigned.live signedOps goal k S := by
  intro h
  obtain ⟨j, hj, T, ht, path⟩ := projected (signedPin m i) signedOps signedOps goal nonzero
    (signedPin_ops m i) zero_left zero_right equal_inputs h
  have localRun := live_build path (ht.trans sub)
  exact bound (pad_build (by omega) (extend_generated regen localRun))

end SignedProjection


namespace SignedProjection
open CoreSigned (live build first_live live_card pairs pick_two live_separates)

abbrev Word := BitVec 64
def signedList (a b : Word) := [a &&& b, a ||| b, a &&& ~~~b, b &&& ~~~a]
theorem ops_swap (a b : Word) : signedOps a b = signedOps b a := by
  ext z
  simp only [signedOps, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
  rw [BitVec.and_comm a b, BitVec.or_comm a b]
  tauto
def keepChoices (a b : Word) (r : List Word) : List (List Word) := [r, a :: r, b :: r, a :: b :: r]

theorem recover_kept {ws r : List Word} {a b : Word} {needed : Finset Word}
    (hp : ws.Perm (a :: b :: r)) (hn : ws.Nodup)
    (hs : ws.toFinset = insert a (insert b needed)) :
    ∃ kept ∈ keepChoices a b r, kept.Nodup ∧ kept.toFinset = needed := by
  have habr := hp.nodup_iff.mp hn
  have hbase : ws.toFinset = insert a (insert b r.toFinset) := by
    ext v
    simp [hp.mem_iff]
  have henne : ∀ v, v ∈ r ↔ v ∈ needed ∧ v ≠ a ∧ v ≠ b := by
    intro v
    have he : (v ∈ insert a (insert b r.toFinset)) ↔ v ∈ insert a (insert b needed) := by
      rw [← hbase, ← hs]
    simp only [Finset.mem_insert, List.mem_toFinset] at he
    simp only [List.nodup_cons, List.mem_cons, not_or] at habr
    grind
  by_cases ha : a ∈ needed <;> by_cases hb : b ∈ needed
  · refine ⟨a :: b :: r, by simp [keepChoices], habr, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨a :: r, by simp [keepChoices], ?_, ?_⟩
    · simp_all [List.nodup_cons]
    · ext v; simp [henne]; grind
  · refine ⟨b :: r, by simp [keepChoices], (List.nodup_cons.mp habr).2, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨r, by simp [keepChoices], (List.nodup_cons.mp (List.nodup_cons.mp habr).2).2, ?_⟩
    ext v; simp [henne]; grind

theorem singleton_list {goal : Word} {ws : List Word} (hn : ws.Nodup) (hs : ws.toFinset = {goal}) : ws = [goal] := by
  have hc := List.toFinset_card_of_nodup hn
  rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => simpa using hs
    | cons => simp at hc

def insertW (v : Word) : List Word → List Word
  | [] => [v]
  | x :: xs => if v ≤ x then v :: x :: xs else x :: insertW v xs

def ordered (ws : List Word) := ws.foldr insertW []

theorem insertW_perm (v : Word) (ws : List Word) : (insertW v ws).Perm (v :: ws) := by
  induction ws with
  | nil => exact .refl _
  | cons x xs ih =>
    simp only [insertW]
    split
    · exact .refl _
    · exact (ih.cons x).trans (.swap _ _ _)

theorem ordered_perm (ws : List Word) : (ordered ws).Perm ws := by
  induction ws with
  | nil => exact .refl _
  | cons x xs ih => exact (insertW_perm x (ordered xs)).trans (ih.cons x)

theorem perm_set {u v : List Word} (p : u.Perm v) : u.toFinset = v.toFinset := by
  ext a
  simpa only [List.mem_toFinset] using (p.mem_iff : a ∈ u ↔ a ∈ v)

def children (k : Nat) (ws : List Word) : List (List Word) :=
  (pairs ws).flatMap fun (a,b,r) => (signedList a b).flatMap fun z =>
    if z ∈ ws then [] else
      (keepChoices a b r).filterMap fun kept =>
        if kept.length ≤ k then some (ordered (z :: kept)) else none

theorem zero_prune {goal : Word} (nz : goal ≠ 0) {k : Nat} {S : Finset Word}
    (h : live signedOps goal k S) : ∃ j ≤ k, ∃ T ⊆ S.erase 0, live signedOps goal j T := by
  obtain ⟨j,le,T,sub,path⟩ := projected id signedOps signedOps goal nz (fun q => q)
    zero_left zero_right equal_inputs h
  refine ⟨j,by omega,T,?_,path⟩
  simpa [avail] using sub

theorem step_no (goal : Word) (n : Nat) (ws : List Word) (hn : ws.Nodup)
    (done_ : ws ≠ [goal])
    (children_ : ∀ qs ∈ children n ws, ¬ live signedOps goal n qs.toFinset)
    : ¬ live signedOps goal (n+1) ws.toFinset := by
  intro h
  rcases first_live h with done | ⟨a, ha, b, hb, hab, z, hz, hout, needed, hs, tail⟩
  · exact done_ (singleton_list hn done)
  obtain ⟨r,hm,hp⟩ := pick_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab
  have go {a b : Word} (hp : ws.Perm (a :: b :: r)) (hmem : (a,b,r) ∈ pairs ws)
      (hset : ws.toFinset = insert a (insert b needed)) (hop : z ∈ signedOps a b) : False := by
    obtain ⟨kept,hkeep,hnk,hfin⟩ := recover_kept hp hn hset
    have hznew : z ∉ kept := by
      intro hu
      apply hout
      rw [hset]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hfin ▸ List.mem_toFinset.mpr hu))
    have hnd : (z :: kept).Nodup := List.nodup_cons.mpr ⟨hznew, hnk⟩
    have hraw : live signedOps goal n (z :: kept).toFinset := by simpa [hfin] using tail
    have hc := live_card hraw
    rw [List.toFinset_card_of_nodup hnd, List.length_cons] at hc
    have hzws : z ∉ ws := by simpa using hout
    have hp' := ordered_perm (z :: kept)
    have mem : ordered (z :: kept) ∈ children n ws := by
      apply List.mem_flatMap.mpr
      refine ⟨(a,b,r),hmem,List.mem_flatMap.mpr ⟨z,List.mem_toFinset.mp hop,?_⟩⟩
      simpa only [hzws,ite_false] using
        (List.mem_filterMap.mpr ⟨kept,hkeep,by simp [show kept.length ≤ n by omega]⟩ :
          ordered (z::kept) ∈ ((keepChoices a b r).filterMap fun kept =>
            if kept.length ≤ n then some (ordered (z :: kept)) else none))
    exact children_ _ mem ((perm_set hp').symm ▸ hraw)
  rcases hm with direct|swap
  · exact go hp direct hs hz
  · exact go (hp.trans (.swap _ _ _)) swap (by rw [hs, Finset.insert_comm]) (ops_swap a b ▸ hz)
end SignedProjection

namespace SignedProjection
abbrev V64 := BitVec 64

def bitAt (w : V64) (n : Nat) := w.getLsbD n
def mismatch (g : V64) (ws : List V64) (p q : Nat) :=
  (bitAt g p != bitAt g q) && ws.all (fun w => bitAt w p == bitAt w q)

theorem mismatch_sound {g : V64} {ws : List V64} {p q : Nat} (pp : p < 64) (qq : q < 64)
    (cert : mismatch g ws p q = true) (k : ℕ) : ¬ CoreSigned.live signedOps g k ws.toFinset := by
  intro h
  have parts := Bool.and_eq_true_iff.mp cert
  let D : V64 → Prop := fun w => bitAt w p ≠ bitAt w q
  have dg : D g := by simpa [D] using parts.1
  have hop (a b : V64) (z : V64) (hz : z ∈ signedOps a b) (dz : D z) : D a ∨ D b := by
    by_contra! fail
    apply dz
    obtain ⟨ea,eb⟩ := fail
    simp only [D, not_not] at ea eb
    change bitAt a p = bitAt a q at ea
    change bitAt b p = bitAt b q at eb
    simp only [signedOps, List.mem_toFinset,List.mem_cons, List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl <;>
      simpa only [bitAt, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not,
        pp,qq,decide_true, Bool.true_and, show a.getLsbD p = a.getLsbD q from ea,
        show b.getLsbD p = b.getLsbD q from eb]
  obtain ⟨x,hx,dx⟩ := CoreSigned.live_separates D dg hop h
  exact dx (beq_iff_eq.mp (List.all_eq_true.mp parts.2 x (List.mem_toFinset.mp hx)))

end SignedProjection

namespace SignedProjection
abbrev View := Word × Fin 64 × Word × List Word × Nat × (Nat → Nat)
abbrev Node := Nat × Nat × List Word × (Nat → Nat)
def vm (v : View) := v.1
def va (v : View) := v.2.1
def vg (v : View) := v.2.2.1
def vs (v : View) := v.2.2.2.1
def vk (v : View) := v.2.2.2.2.1
def vh (v : View) := v.2.2.2.2.2
def nv (a : Node) := a.1
def nk (a : Node) := a.2.1
def ns (a : Node) := a.2.2.1
def nh (a : Node) := a.2.2.2

def recipeRun : Nat → Nat → List Word → Option (List (Word × Word × Word) × List Word)
  | 0, code, ws => if code = 1 then some ([],ws) else none
  | fuel+1, code, ws => if code = 1 then some ([],ws) else
    let i := code % 16
    let j := (code / 16) % 16
    let o := (code / 256) % 4
    match ws[i]?, ws[j]? with
    | some a, some b => if a = b then none else
      let w := (signedList a b).getD o 0
      match recipeRun fuel (code / 1024) (ws++[w]) with
      | some (rs,ws') => some ((a,b,w)::rs,ws')
      | none => none
    | _,_ => none

theorem recipeRun_sound (fuel code : Nat) (ws : List Word) {rs out}
    (h : recipeRun fuel code ws = some (rs,out)) :
    generated signedOps ws.toFinset rs out.toFinset := by
  induction fuel generalizing code ws rs out with
  | zero =>
    simp only [recipeRun] at h
    split at h
    · cases h; rfl
    · contradiction
  | succ k ih =>
    simp only [recipeRun] at h
    split at h
    · cases h; rfl
    split at h <;> try contradiction
    rename_i a b ha hb
    split at h <;> try contradiction
    rename_i ne
    split at h <;> try contradiction
    rename_i tail end_ ht
    cases h
    set r := (code / 256) % 4
    let w := (signedList a b).getD r 0
    change a ∈ ws.toFinset ∧ b ∈ ws.toFinset ∧ a ≠ b ∧ w ∈ signedOps a b ∧ _
    refine ⟨List.mem_toFinset.mpr (List.mem_of_getElem? ha),
      List.mem_toFinset.mpr (List.mem_of_getElem? hb),ne,?_,?_⟩
    · have hr : r < 4 := Nat.mod_lt _ (by decide)
      change w ∈ (signedList a b).toFinset
      simp only [List.mem_toFinset]
      have hr' : r < (signedList a b).length := by simpa [signedList] using hr
      simpa [w, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr'] using
        (List.getElem_mem (l := signedList a b) (i := r) hr')
    · have eq : (ws++[w]).toFinset = insert w ws.toFinset := by
        ext x
        simp [or_comm]
      rw [← eq]
      exact ih _ _ ht

def ViewOK (v : View) := ¬ CoreSigned.build signedOps (vg v) (vk v) (vs v).toFinset

def cutOK (v : View) (g : Word) (k : Nat) (ws : List Word) (recipe : Nat) : Bool :=
  let p := signedPin (vm v) (va v)
  if p g != vg v || p g == 0 then false else
    match recipeRun 12 recipe (vs v) with
    | none => false
    | some (rs,out) =>
      decide (avail p ws.toFinset ⊆ out.toFinset) &&
      decide (rs.length+k ≤ vk v + lost p ws.toFinset)

theorem cutOK_sound {v : View} {g : Word} {k : Nat} {ws : List Word} {recipe : Nat}
    (hv : ViewOK v) (hc : cutOK v g k ws recipe = true) :
    ¬ CoreSigned.live signedOps g k ws.toFinset := by
  simp only [cutOK] at hc
  split at hc <;> try contradiction
  rename_i ok
  split at hc <;> try contradiction
  rename_i rs out hr
  have parts := Bool.and_eq_true_iff.mp hc
  have good : signedPin (vm v) (va v) g = vg v ∧ signedPin (vm v) (va v) g ≠ 0 := by
    simpa using ok
  apply exclude_cut (vm v) (va v) g k (vk v) ws.toFinset (vs v).toFinset out.toFinset rs good.2
    (good.1 ▸ hv) (recipeRun_sound _ _ _ hr) (of_decide_eq_true parts.1)
    (of_decide_eq_true parts.2)

end SignedProjection

namespace SignedProjection.Fast
abbrev Table (α : Type) := Nat × (Nat → Option α)
def get {α : Type} (t : Table α) (i : Nat) : Option α := if i < t.1 then t.2 i else none

def checkHint (views : Table View) (nodes : Table Node) (vID : Nat) (g : Word)
    (k : Nat) (ws : List Word) (hint : Nat) : Bool :=
  let val := hint/4
  match hint % 4 with
  | 0 => mismatch g ws (val % 64) ((val/64)%64)
  | 1 => match (get nodes val) with
    | some a => (nv a == vID) && (nk a == k) && (ns a == ws)
    | none => false
  | 2 =>
    let j := val % 1024
    if j < vID then
      match (get views j) with
      | some v => cutOK v g k ws (val/1024)
      | none => false
    else false
  | _ => (k == 0 && ws.toFinset != {g}) || decide (k+1 < ws.toFinset.card)

theorem checkHint_sound {views : Table View} {nodes : Table Node} {vID : Nat} {g : Word}
    {k : Nat} {ws : List Word} {h : Nat}
    (known : ∀ i < vID, ∀ v, (get views i) = some v → ViewOK v)
    (closed : ∀ (i : Nat) (a : Node), (get nodes i) = some a → nv a = vID → nk a = k →
      ¬ CoreSigned.live signedOps g k (ns a).toFinset)
    (ok : checkHint views nodes vID g k ws h = true) : ¬ CoreSigned.live signedOps g k ws.toFinset := by
  simp only [checkHint] at ok
  split at ok
  · exact mismatch_sound (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) ok k
  · split at ok <;> try contradiction
    rename_i a ha
    simp only [Bool.and_eq_true,beq_iff_eq] at ok
    exact ok.2 ▸ closed _ a ha ok.1.1 ok.1.2
  · split at ok <;> try contradiction
    rename_i lt
    split at ok <;> try contradiction
    rename_i v hv
    exact cutOK_sound (known _ lt _ hv) ok
  · simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,decide_eq_true_eq] at ok
    intro h
    rcases ok with ⟨rfl,ne⟩|wide
    · exact ne h
    · exact (Nat.not_lt_of_ge (CoreSigned.live_card h)) wide

def scanFrom {α : Type} (f : Nat → α → Bool) : Nat → List α → Bool
  | _, [] => true
  | i, x::xs => f i x && scanFrom f (i+1) xs

theorem scanFrom_sound {α : Type} (f : Nat → α → Bool) {i : Nat} {xs : List α}
    (ok : scanFrom f i xs = true) {x : α} (hx : x ∈ xs) : ∃ j, f j x = true := by
  induction xs generalizing i with
  | nil => simp at hx
  | cons a xs ih =>
    have parts := Bool.and_eq_true_iff.mp ok
    rcases List.mem_cons.mp hx with rfl|hm
    · exact ⟨_,parts.1⟩
    · exact ih parts.2 hm

def evalNode (views : Table View) (nodes : Table Node) (a : Node) : Bool :=
  match (get views (nv a)) with
  | none => false
  | some v => decide (ns a).Nodup && (ns a != [vg v]) &&
    match nk a with
    | 0 => true
    | k+1 => scanFrom (fun i ws => checkHint views nodes (nv a) (vg v) k ws (nh a i)) 0
               (children k (ns a))

def evalRoot (views : Table View) (nodes : Table Node) (i : Nat) (v : View) : Bool :=
  scanFrom (fun q ws => checkHint views nodes i (vg v) (vk v) ws (vh v q)) 0 (vs v).sublists

theorem view_from_earlier (views : Table View) (nodes : Table Node) (vID : Nat) (v : View)
    (hv : (get views vID) = some v)
    (earlier : ∀ i < vID, ∀ w, (get views i) = some w → ViewOK w)
    (hroots : evalRoot views nodes vID v = true)
    (hnodes : ∀ (i : Nat) (a : Node), (get nodes i) = some a → evalNode views nodes a = true) :
    ViewOK v := by
  have closed (k : Nat) : ∀ (i : Nat) (a : Node), (get nodes i) = some a → nv a = vID → nk a = k →
      ¬ CoreSigned.live signedOps (vg v) k (ns a).toFinset := by
    induction k with
    | zero =>
      intro i a found owner fuel h
      have ok := hnodes i a found
      simp only [evalNode,owner,hv,fuel,Bool.and_true,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] at ok
      exact ok.2 (singleton_list ok.1 h)
    | succ k ih =>
      intro i a found owner fuel
      have ok := hnodes i a found
      simp only [evalNode,owner,hv,fuel,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] at ok
      apply step_no _ _ _ ok.1.1 ok.1.2
      intro ws hm
      obtain ⟨j,good⟩ := scanFrom_sound _ ok.2 hm
      exact checkHint_sound earlier ih good
  intro build_
  classical
  obtain ⟨S, sub, path⟩ := CoreSigned.compress build_
  let ws := (vs v).filter (· ∈ S)
  have eq : ws.toFinset = S := by
    ext w
    simp only [ws,List.mem_toFinset,List.mem_filter,decide_eq_true_eq,and_iff_right_iff_imp]
    exact fun hw => List.mem_toFinset.mp (sub hw)
  obtain ⟨q,hq⟩ := scanFrom_sound _ hroots (show ws ∈ (vs v).sublists from
    List.mem_sublists.mpr (List.filter_sublist ..))
  exact checkHint_sound earlier (closed _) hq (eq.symm ▸ path)

theorem whole_sound (views : Table View) (nodes : Table Node)
    (allRoots : ∀ (i : Nat) (v : View), (get views i) = some v → evalRoot views nodes i v = true)
    (allNodes : ∀ (i : Nat) (a : Node), (get nodes i) = some a → evalNode views nodes a = true)
    (i : Nat) (v : View) (hv : (get views i) = some v) : ViewOK v := by
  induction i using Nat.strong_induction_on generalizing v with
  | ind i ih => exact view_from_earlier views nodes i v hv ih (allRoots i v hv) allNodes

def checkRootAt (views : Table View) (nodes : Table Node) (i : Nat) : Bool :=
  match (get views i) with
  | some v => evalRoot views nodes i v
  | none => true

def checkNodeAt (views : Table View) (nodes : Table Node) (i : Nat) : Bool :=
  match (get nodes i) with
  | some a => evalNode views nodes a
  | none => true

def passBlock (check : Nat → Bool) (start : Nat) : Nat → Bool
  | 0 => true
  | n+1 => passBlock check start n && check (start+n)

theorem block_at (check : Nat → Bool) {s n i} (ok : passBlock check s n = true)
    (lo : s ≤ i) (hi : i < s+n) : check i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    have parts := Bool.and_eq_true_iff.mp ok
    by_cases lt : i < s+n
    · exact ih parts.1 lt
    · have eq : i = s+n := by omega
      exact eq ▸ parts.2

theorem merge_blocks {c : Nat → Bool} {s a b : Nat} (x : passBlock c s a = true)
    (y : passBlock c (s+a) b = true) : passBlock c s (a+b) = true := by
  induction b with
  | zero => simpa using x
  | succ b ih =>
    have parts := Bool.and_eq_true_iff.mp y
    change passBlock c s (a+b) && c (s+(a+b)) = true
    exact Bool.and_eq_true_iff.mpr ⟨ih parts.1,by simpa [Nat.add_assoc] using parts.2⟩

theorem certified_view (views : Table View) (nodes : Table Node)
    (roots : passBlock (checkRootAt views nodes) 0 views.1 = true)
    (states : passBlock (checkNodeAt views nodes) 0 nodes.1 = true)
    {i : Nat} {v : View} (hv : (get views i) = some v) : ViewOK v := by
  apply whole_sound views nodes _ _ i v hv
  · intro j w hw
    have hj : j < views.1 := by by_contra! lo; simp [get, Nat.not_lt_of_ge lo] at hw
    have ok := block_at _ roots (i := j) (Nat.zero_le _) (by omega)
    simpa [checkRootAt,hw] using ok
  · intro j a ha
    have hj : j < nodes.1 := by by_contra! lo; simp [get, Nat.not_lt_of_ge lo] at ha
    have ok := block_at _ states (i := j) (Nat.zero_le _) (by omega)
    simpa [checkNodeAt,ha] using ok

end SignedProjection.Fast


namespace SignedProjection
def wb0 : Array (BitVec 64) := #[0xaaaaaaaaaaaaaaaa,0xff00ff00ff00ff00,0xf0f0f0f0f0f0f0f0,0xcccccccccccccccc,0xffff0000ffff0000,0xffffffff00000000,0xc0c0c0c0c0c0c0c0,0x4444444444444444,0x5050505050505050,0xfcfcfcfcfcfcfcfc,0xf0f00000f0f00000,0xcccc0000cccc0000,0x8282828282828282,0x4848484848484848,0x6060606060606060,0x6666000066660000,0x5a005a005a005a00,0xc300c300c300c300,0x5a5a00005a5a0000,0x6600660066006600,0xc3c30000c3c30000,0x2222222222222222,0xa0a0a0a0a0a0a0a,0x6666666600000000,0xc3c3c3c300000000,0x5a5a5a5a00000000,0x5555000055550000,0xc0c00000c0c00000,0xff000000ff000000,0x5050000050500000,0xff000000,0x4444000044440000]
def wb1 : Array (BitVec 64) := #[0xffffffffff000000,0x4040404040404040,0xf0f00f0f00000000,0xa000a000a000a00,0x2200220022002200,0xa0a00a0aa0a00a0a,0x5555aaaa00000000,0x5500aa005500aa00,0xcc003300cc003300,0x8888222288882222,0xcccc333300000000,0xf0000f00f0000f00,0x6060000060600000,0x4848000048480000,0x8200820082008200,0xc0c03030c0c03030,0xc0c00c0cc0c00c0c,0x4444888844448888,0x300030003000300,0x5050a0a05050a0a0,0x4040808040408080,0x1200120012001200,0x4141000041410000,0x600060006000600,0x4040101040401010,0xff00000000000000,0x4040040440400404,0x4040000040400000,0xf0f000000000000,0x4040080840400808,0x55000000aa000000,0x30300000c0c00000]
def wb2 : Array (BitVec 64) := #[0x50000a0050000a00,0x660066000000000,0xcccc0000,0x5500550000000000,0x3c003c000000000,0xa0a0000a0a00000,0xf000000f0000000,0x4800120048001200,0x8888000044440000,0xa500a5000000000,0xf0f00000,0xaa00000055000000,0xaaaa000000000000,0xc000c0000c000c00,0xc0000300c0000300,0xf00000000f000000,0xf000f00000000000,0x2222000088880000,0x3333000000000000,0x1248000012480000,0x4100820041008200,0x202020202020202,0x2040204020402040,0x50005000a000a000,0x2244000022440000,0x2244224400000000,0x1248124800000000,0xa0a0000050500000,0xf000000000f00000,0x6000060060000600,0x6060060600000000,0x660000006600000]
def wb3 : Array (BitVec 64) := #[0x1040104010401040,0x8040804080408040,0x8080020280800202,0xa000a0000a000a00,0x8241000082410000,0x280028002800280,0x4040202040402020,0xaa00aa00,0x8241824100000000,0xcc00000000cc0000,0x4400440088008800,0xc0c0000c0c00000,0xaa00000000aa0000,0x4141828200000000,0xc0c0030300000000,0xcc00cc00,0xf000f000,0x440044004400440,0x4848121200000000,0x33000000cc000000,0x3c0000003c00000,0x50500a0a00000000,0xaaaa0000,0x4444222200000000,0x4400220044002200,0xa5000000a500000,0x840084008400840,0xa8a8a8a8a8a8a8a8,0x200020002000200,0xb0b0b0b0b0b0b0b0,0xf2f2f2f2f2f2f2f2,0xcececececececece]
def wb4 : Array (BitVec 64) := #[0x8c8c8c8c8c8c8c8c,0xff0000000000ff00,0xcc00cc0033003300,0xeaeaeaeaeaeaeaea,0xffff000000000000,0xaa00aa00aa00aa00,0xf000f000f000f000,0xaaaa00000000aaaa,0x7373000073730000,0xeaea0000eaea0000,0xcc00cc00cc00cc00,0xc0c0c0c030303030,0xcccc00000000cccc,0x8888888822222222,0x4f4f00004f4f0000,0x5500550055005500,0xcccccccc00000000,0xf0f000000000f0f0,0xcccc000033330000,0xf0f0f0f0,0xcccccccc,0xaaaaaaaa,0xffffffffcc00cc00,0xffffffff55005500,0xcc000000,0x3300330033003300,0xfffffffff000f000,0xfffffffff0f0f0f0,0xf000f000f000f00,0xffffffffcccccccc,0xffffffffaaaaaaaa,0x55000000]
def wb5 : Array (BitVec 64) := #[0xf0000000,0xf000000000000000,0xc0c00000,0xc0ccccc0c0ccccc,0x5a00000000000000,0x3030f0f03030f0f0,0xcc000000000000,0xc300000000000000,0x5500000000000000,0x6600000000000000,0xfafaaaaafafaaaaa,0xe0e0a0a0e0e0a0a0,0x404000040400000,0x6600000066000000,0x7070303070703030,0x3f3f00003f3f0000,0x4400000000440000,0xc3000000c3000000,0xaa000000000000,0x4c4c0c0c4c4c0c0c,0x6666666666000000,0x40004000400040,0x1010000040400000,0x5858585858585858,0xa0a0f0f0a0a0f0f0,0xc000000000c00000,0x50500000,0x5a5a5a5a5a000000,0x5a0000005a000000,0x44440000,0x5000000000500000,0xafaf0000afaf0000]
def wb6 : Array (BitVec 64) := #[0x6464646464646464,0x8888cccc8888cccc,0xc3c3c3c3c3000000,0x8080000040400000,0xc8c88888c8c88888,0xbbbb0000bbbb0000,0xeeeeaaaaeeeeaaaa,0x5a5a0000000000,0x60000000600000,0x2222000000000000,0xf0000000000000,0x808000040400000,0xa0a000000000000,0x2020000040400000,0xc0000000c00000,0x50000000500000,0x48480000484800,0x4242424200000000,0xc3c30000000000,0x303000000000000,0xc0c00000c0c000,0x5a000000,0x8200000000008200,0x7300730073007300,0x8000800002000200,0x82820000828200,0x41000000410000,0x44440000444400,0x66660000000000,0x50500000505000,0x4f004f004f004f00,0x48000000480000]
def wb7 : Array (BitVec 64) := #[0x4242000042420000,0x6000000000600000,0x60600000606000,0x5000500000000000,0xc3000000,0x44000000440000,0x66000000,0x4800000000480000,0x4200420042004200,0xea00ea00ea00ea00,0x222200000000,0x140014000000000,0x60006000000000,0xeaeaeaea,0xcc00000000000000,0x5454a8a85454a8a8,0x840084000000000,0x2000200002000200,0x48480000,0x2000020020000200,0x44004400000000,0xc000030000000000,0xcccc3030cccc3030,0x60600000,0xce00ce00ce00ce,0x4400440000000000,0x30000000c0000000,0x121200000000,0x400020004000200,0x7373737300000000,0xc00000000c000000,0x4100820000000000]
def wb8 : Array (BitVec 64) := #[0xf0f0f000f0f0f0,0xf0f00c0cf0f00c0c,0x4f4f4f4f00000000,0x48004800000000,0x8080020200000000,0x1040104000000000,0x800020008000200,0xf2f2f2f2,0x2040000020400000,0x4800120000000000,0xcececece,0xc000c00000000000,0xf200f200f200f2,0x33000000000000,0x2040204000000000,0x440044000000000,0x8080808080808080,0xc000c000,0x50000000a0000000,0x808080808080808,0xeaeaeaea00000000,0x101020200000000,0x8800000044000000,0x808020200000000,0x1100000044000000,0xc000000c0000000,0x1010020200000000,0x440000004400000,0x20200000202,0x8000020080000200,0xffffffff8c8c8c8c,0x2244000000000000]
def wb9 : Array (BitVec 64) := #[0x4400000088000000,0x44004400,0x1248000000000000,0xa000a00,0xffa8ffa8ffa8ffa8,0x50000a0000000000,0x2020202020202020,0x840000008400000,0x30300000000,0x41004100000000,0xcccccc00cccccc,0x4400220000000000,0xa000000050000000,0xf000000000000,0x828200000000,0x8040000080400000,0x5000000005000000,0x50005000,0x2020020200000000,0x1000020010000200,0x500000050000000,0x8241000000000000,0x8040804000000000,0x4000400004000400,0x3c0000000000000,0xffffffffb0b0b0b0,0x82008200,0x50005000000000,0xffffffffa8a8a8a8,0x140000001400000,0x404020200000000,0x100020001000200]
def wb10 : Array (BitVec 64) := #[0x6000060000000000,0xc000c000000000,0x660000000000000,0xa0a00000000,0xa50000000000000,0x60600000000,0x1040000010400000,0x4000400080008000,0xa00000050000000,0x5000050000000000,0x44008800,0x4000400020002000,0x8800000000220000,0x60060000000,0xc0000000300000,0xc0030000000000,0x240000002400000,0xf000f0000f000f00,0xaa0000,0x4100000082000000,0x8822000000000000,0xc00c0000,0x44008800000000,0x120000001200,0x500000000000a000,0x60000000600,0x1040020800000000,0x300c0000000,0xc0000c00000000,0xc0000000000c0000,0x60006000,0x8000020040000100]
def wb11 : Array (BitVec 64) := #[0x220044000000,0x4400000022000000,0x88220000,0x500000000a000000,0xc0000003000000,0x140028000000000,0xc00000000000c000,0x22000088000000,0xa0050000000,0x820000008200,0x3000000c0000000,0x40004080008000,0x5000a000000000,0xf200f200f200f200,0x2020020220200202,0x220000002200,0x222200002222,0x600000000000600,0x2200000044000000,0xccc0ccc0ccc0ccc,0x5000000000005000,0x120048000000,0xf0f0f0f0a0a0a0a0,0xc03000000000000,0x8040000000008040,0xcccccccc88888888,0xa0000a00,0x600000060000000,0x1200000000001200,0xa000000000000a00,0x1200000048000000,0x440000000000440]
def wb12 : Array (BitVec 64) := #[0x60060000000000,0x4000020040000200,0x8000200008000200,0x4100000000410000,0x840000002100000,0x1040000000001040,0x88002200,0x5000000a000000,0x8008000040040000,0xc000300000000000,0xf00000000000f000,0x44444444,0x5555888855558888,0x5000a000,0x4000400010001000,0xc0003000,0x3333333330303030,0xffff0000,0x4000800004000800,0x41000082000000,0x40200000402000,0x100020040008000,0x2040000000002040,0xf0f0000f0f00000,0x101040400000,0xcccccccc0c0c0c0c,0x6000000006000000,0x4000040000400004,0x100010002000200,0xa00a000000000000,0x1040000002080000,0x4800000000004800]
def wb13 : Array (BitVec 64) := #[0x8040000002010000,0xffb0ffb0ffb0ffb0,0xaa0000000000aa00,0xc3000000c30000,0x400020040002000,0x800020040001000,0xcc00cc0000000000,0xc000c00030003000,0x8800880022002200,0x20280800000,0x1122000000000000,0x4800004800000000,0xc000000000300000,0xeecceecceecceecc,0x48000012000000,0x5555a0a05555a0a0,0xa0a00000a0a,0xc000000000000c00,0x400040002000200,0x5000000000a00000,0xcc0000000000cc00,0x33330000cccc0000,0x4400000000880000,0x88000044000000,0x80840400000,0x440000002200000,0x8040020100000000,0x280000000000280,0xff00ff0000000000,0x55000000000000,0xa0000000000a0000,0x80008002000200]
def wb14 : Array (BitVec 64) := #[0x80020000800200,0x48120000000000,0xa00000000000a00,0x40040000400400,0x50a000000000000,0x808020208080202,0x800080002000200,0x40100000401000,0x4400000000008800,0xa0000000a00,0x1020000040800000,0x500a0000000000,0x30000000300,0x50a00000,0x4000100000400010,0x41820000000000,0x44880000,0x4400110000000000,0xc0000c0000000,0x101000040400000,0x4000100080002000,0x4800000012000000,0x5a0000005a0000,0x40004010001000,0x4000080000400008,0xa0000a0000000,0xff8cff8cff8cff8c,0xa00a0000,0x408000040800000,0x55005500aa00aa00,0xfaf0faf0faf0faf0,0x6000600000000000]
def wb15 : Array (BitVec 64) := #[0x40004004000400,0x44000022000000,0x44220000000000,0x4040020200000000,0x6000000000006000,0x8200000041000000,0x22002200,0x60000006000000,0x40080000400800,0x48004800,0x2040020400000000,0x1000100002000200,0x4000040080000800,0x2040000002040000,0xff00000000ff0000,0x4400000000004400,0x808040400000,0xc0c0c0c0,0x40440400000,0x202000080800000,0x802000080200000,0x82820000,0x2200000000002200,0xea00ea00ea00ea,0x40800000408000,0x8020000040100000,0x5000005000000000,0x4000400008000800,0xc0300000,0x820041000000,0x840021000000000,0xff00ff00]
def wb16 : Array (BitVec 64) := #[0x300000c0000000,0xf2f20000f2f2,0xf3f0f3f0f3f0f3f0,0xaaaa000055550000,0x840000000000840,0x40004008000800,0x88000000220000,0xc000000003000000,0x5000a00000000000,0x4100410000000000,0x22222222,0x440022000000000,0xffffa8a8ffffa8a8,0x5700570057005700,0xf0f0f0f0fafafafa,0x2000020040000400,0x4800480000000000,0xcece0000cece,0x6000006000000000,0x2002000080080000,0x606000000000000,0xa0f0a0f0a0f0a0f0,0x240024000000000,0xf0f0f0f030303030,0x8282000000000000,0x8200000000820000,0xc00000c000000000,0x30f030f030f030f0,0x88002200000000,0x40004020002000,0x4000200000400020,0xa0000a00000000]
def wb17 : Array (BitVec 64) := #[0xce00ce00ce00ce00,0x202040400000,0x8200008200000000,0x1000020040000800,0x4000800000400080,0x88cc88cc88cc88cc,0xf0f0f0f0c0c0c0c,0xa0000050000000,0xcc00000033000000,0x66000000660000,0x8000020000800002,0x3003000000000000,0xc0000c00,0xcccccccceeeeeeee,0x300000000000300,0x1212000000000000,0x50505050,0xc0003000000000,0xcfcccfcccfcccfcc,0x140000002800000,0x4400004400000000,0x1010000200400000,0xff444444ff444444,0xf0f0f0f00000000,0xcccc3333cccc3333,0x41004182008200,0x6666666666666666,0xf4f44444f4f44444,0x2200000000220000,0xa0a0a0a0e0e0e0e0,0x5a000000000000,0x5000500a000a00]
def wb18 : Array (BitVec 64) := #[0x5555555500000000,0x4040aaa84000a8a8,0xdcdcdcdcdcdcdcdc,0xaaa8aaa840000000,0xa2a0a2a0a2a0a2a0,0xff00f000,0x4848121248481212,0xffffffff,0x400000000000a800,0xffffffffffffffff,0xe0080000,0x2222aaaa2222aaaa,0x40000022002000,0xfcfcf0f0fcfcf0f0,0xbabafafababafafa,0xbfbf0000bfbf0000,0xf4f4f4f4f4f4f4f4,0x4f444f444f444f44,0x6260222062202020,0x62002000,0xc2c08280c2808080,0x22222222f2f2f2f2,0xaa88000055440000,0x22000000880000,0xfafafafaf8f8f8f8,0xbb00bb00bb00bb00,0xaaaaaaaa88888888,0x44444444f4f4f4f4,0xddddddddd0d0d0d0,0xf0f00f0ff0f00f0f,0xeac0eac0eac0eac0,0x2020606020206060]
def wb19 : Array (BitVec 64) := #[0x4800480012001200,0x4040cccc4040cccc,0x8a888a888a888a88,0x8383000083830000,0x6000600006000600,0x40000400400004,0xcc000000330000,0x4a080000,0x5000500050005000,0xa08000040000000,0xeeeeeeeeecececec,0xffffffff50005000,0xea00aa0000a800a8,0xaa00aa0000aa00aa,0x2244224422440000,0xaeaeeeeeaeaeeeee,0xa0aaaaa0a0aaaaa,0xffff00000000ffff,0xeeaaeeaaeeaaeeaa,0x3230323032303230,0xeeeeeeeeaeaeaeae,0xf5f5f0f0f5f5f0f0,0x3030303070707070,0x140028001400280,0xdddd0000dddd0000,0xaaaaaaaafafafafa,0x440044002200220,0xd5c0d5c0d5c0d5c0,0xaaaa0000aaaa0000,0xff0a0a0aff0a0a0a,0x1012000000400000,0xfcfc0000]
def wb20 : Array (BitVec 64) := #[0x5a5a5a5a10101010,0xffffffff50505050,0xdcdc5050dcdc5050,0x7350735073507350,0xeaa8a8a8,0x888888888a8a8a8a,0xc0c0c0c00c0c0c0c,0xc8c8888822202020,0x3c003c003c00000,0xf0f0f0f00f0f0f0f,0xffffffff0a0a0a0a,0x660066004400440,0xff222222ff222222,0x4100410082008200,0xe0e0a0a00a080808,0xfffffffff500f500,0x30303030c0c0c0c0,0xf0f0f0f000000000,0xf0f0f0ff0f0f0f0,0xa080000e0a00000,0x2800280,0xa080a08e0a0a0a0,0xddddccccddddcccc,0xaaaaaaaaeeeeeeee,0x40000a0000000008,0x4444444488888888,0xaaaaaaaa55555555,0xa0a0a0acececece,0x8888888844444444,0xaa00aa0055005500,0xf5f5f5f5c4c4c4c4,0x2222222220202020]
def wb21 : Array (BitVec 64) := #[0xfffffffffcfcfcfc,0x1010a0a01010a0a0,0xa0a0a0aa0a0a0a0,0xa0aaa0aaa0aaa0aa,0x33333333cccccccc,0xa8000040000000,0x22202220c8888888,0xcece0a0acece0a0a,0x3b0a3b0a3b0a3b0a,0xce0ace0ace0ace0a,0xa8fca8fca8fca8fc,0xfcfc00000000fcfc,0x4444000000004444,0xa0a000000000a0a,0x5050000000005050,0xa500a500a500a50,0xffffffff3f3f0000,0x808484808084848,0x2240000000002000,0xa000000a00000,0xc0c000000000c0c0,0x2222000000002222,0x48484848,0x808080802020202,0x5050505010101010,0xcccccccc30303030,0xaaa8000040000000,0x60606060,0x1010505010105050,0xbfbfaaaabfbfaaaa,0x5500aa00000000,0xf000f0000c000c00]
def wb22 : Array (BitVec 64) := #[0xc0c0c0c040404040,0xf0c0000f0c00000,0xa00000000a00,0xc2c2c2c2c2c2c2c2,0x40820000008000,0xc000200008000000,0xc2c2c2c2,0xf000c0000f000c00,0x5a005a00,0x1515000015150000,0x22220000,0xc0c00303c0c00303,0xf000f0000f000000,0xc000c00003000300,0x4800120000480012,0x550000000000aa00,0x660000000000,0x1212121210101010,0xeaa80000,0xa400a000a000800,0xc30000000000c300,0x3030303032323232,0xc4c4c4c4c4c4c4c4,0xa0a00808a0a00808,0x6060606064646464,0x606060604040404,0x2626000026260000,0x5a5a5a5a08080808,0x4444444440404040,0x6400640064006400,0x6000200002000000,0x404040404040404]
def wb23 : Array (BitVec 64) := #[0x2040204002040204,0xaa00,0x6260626062606260,0xfcfcfcfca8a8a8a8,0x4000000082008000,0xc0c0c0c0eaeaeaea,0x5050505040404040,0x3f003f003f003f00,0xc000c000c000c000,0x4a480a084a080808,0x1010101010101010,0xfcfcfcfc54545454,0x1a1a00001a1a0000,0xc0c0c0c0e0e0e0e,0x5555a8a85555a8a8,0xc100c100c100c100,0xcccc0202cccc0202,0x400000004400200,0xc0c03232c0c03232,0x6666666660606060,0x6060606040404040,0x8080303080803030,0x8888202088882020,0xf2f20000f2f20000,0x82828282c2c2c2c2,0x2a2a2a2a2a2a2a2a,0xc0c0030380800202,0xa00a000050050000,0xdd00dd00dd00dd00,0x2040020020000000,0x1010020240400808,0xa0a0000]
def wb24 : Array (BitVec 64) := #[0x4848101048481010,0xffffffffdd00dd00,0xf5f50000f5f50000,0xd0d0d0d0d0d0d0d0,0xffcc0000,0xf2f2f2f200000000,0xa5008400a500840,0x40401010,0xa500a5008400840,0xa500a500a500000,0x4444202044442020,0xafafafaf8c8c8c8c,0x50500a0a50000a00,0xb0b00000b0b00000,0x40002000400020,0xeceeeceeeceeecee,0xfcfcfc00fcfcfc,0x40402020,0xfcfcfcfc,0x4444222244002200,0x40400808,0x4000a800000000,0x4141808041418080,0xa8a8000054540000,0x380038003800380,0x28000000280,0xc3c3c3c3c0c0c0c0,0xfc00fc00fc00fc00,0xfffffffffc00fc00,0xc0800302c0800302,0xea00a800,0x303030302020202]
def wb25 : Array (BitVec 64) := #[0x8241824180408040,0x8241824182410000,0x4040020240400202,0xa000000000a0000,0xaaaaaaaa00000000,0xff00000000cc0000,0x4040f0f04040f0f0,0xc0c0c0c4c4c4c4c,0x4644464446444644,0xf8faf8faf8faf8fa,0xc0c0c0c080808080,0x54005400a800a800,0x55004400aa008800,0x55005500a000a000,0x8080c0c08080c0c0,0x4a484a484a484a48,0x202000020200000,0x8082808280828082,0xc2008000,0xffff8c8cffff8c8c,0x40408080,0x41410000,0x5454545454545454,0x2244204022442040,0x2244224420402040,0x50500a0a50500a0a,0x202020200000000,0x4848121248001200,0x88aa88aa88aa88aa,0x6060040460600404,0x40400404,0x660044006600440]
def wb26 : Array (BitVec 64) := #[0x8282828202020202,0x5555aaaa5555aaaa,0x6000600,0x8241804082418040,0xc2c28282c2c28282,0x40400000aaa8a8a8,0xf2f22222f2f22222,0xe0c0e0c0e0c0e0c,0x6600000000006600,0xc000c003000300,0xcece0000cece0000,0x50505050dcdcdcdc,0x2240220022002000,0xc0008002000000,0x400000000000640,0x330000cc000000,0x5250525052505250,0xeaea0000eaea,0x40a80000,0xc8000000200000,0x4000a00000000800,0x8040804002010201,0xa0a000050500000,0x406000000400000,0x2222000044440000,0xe0000800000000,0x140014002800280,0x48020000080000,0x5050080850500808,0x840080002000000,0x4848484808080808,0x660066006600000]
def wb27 : Array (BitVec 64) := #[0xc8200000,0x8820000040000000,0x4400220000440022,0x44004422002200,0x840021008400210,0x4000220000000020,0xfcfc0000fcfc0000,0x840084002100210,0x4848484858585858,0x2040020420400204,0x40400a0840000808,0x44220000442200,0xa8a8fcfca8a8fcfc,0xc3c30000,0xcccccccc33333333,0x200000c8000000,0xe0000800,0x4400440044004400,0xc200000000008000,0x8822000044110000,0xc0c0c0c0c2c2c2c2,0xc0c00200c0800000,0xd5d5c0c0d5d5c0c0,0xc200000000800000,0xc8002000,0xff000000000000,0xc030000c0300000,0xeae800000000a8a8,0x55550000aaaa0000,0x4000a800,0x404020240402020,0xe000a0000a000800]
def wb28 : Array (BitVec 64) := #[0x2020020240400404,0x660000000000660,0x5500550088008800,0xf444f444f444f444,0x40000000a0000800,0xe0e00a0ae0e00a0a,0xc8002000000000,0x2c0028002800080,0x2020020040000000,0x6200000000002000,0x5a5a5a5a50505050,0x40000800400008,0x121248480000,0xc0c00303c0000300,0xc000800002000000,0xff00000000f00000,0x4400440022002200,0x8040800002000000,0x4141828241008200,0x404444404044444,0x400044000000200,0x100000001400200,0x5a5a0000,0xc30000c300000000,0xa008000040000000,0x60006006000600,0x4000000000a80000,0xaf00af00af00af00,0x6600000000660000,0x40001000400010,0xf222f222f222f222,0x1040020810400208]
def wb29 : Array (BitVec 64) := #[0x5050505058585858,0x500a0000500a00,0x400a0000000800,0x5a00005a00000000,0x8241824182418241,0x828241410000,0x2222222288888888,0xf0f0000a0a00000,0x6600006600000000,0x2244000000002244,0xcc00000000330000,0xf0000000000f0000,0xfff00000,0x6060060660000600,0x6666666620202020,0x8280000040000000,0xe0e00a08e0a00808,0xe000000000000800,0x12001200,0x5a5a5a5a48484848,0xc300c300,0xc00030000c000300,0x5500aa00,0x4000000022002000,0x1000000000001240,0x5a5a5a5a5a5a5a5a,0xdc50dc50dc50dc50,0x4444444404040404,0x4040404000000000,0x6666666604040404,0xffc0c0c0ffc0c0c0,0x50000a000050000a]
def wb30 : Array (BitVec 64) := #[0xa0a0a0a0a2a2a2a2,0xb0b0f0f0b0b0f0f0,0x41820000418200,0x3c003c003c003c0,0x3030000c0c00000,0x6666666644444444,0x8240000000008000,0x2220000040000000,0x60660600000,0xf0f000000f0f0000,0x2c0000000000080,0xaa000055000000,0xc3c3c3c380808080,0x3000300,0x1248104012481040,0x222040000000,0x5800580058005800,0x808020040000000,0x8000000c0200000,0x33300000ccc00000,0xcc003300000000,0xf0000f00000000,0x400000000a000800,0x40220000002000,0xffffffffc0c0c0c0,0xf000f00f000f000,0x240020002000000,0xc000030000c00003,0x40000082008000,0xa0a50500000,0x440022004400220,0x4800020000080000]
def wb31 : Array (BitVec 64) := #[0xff00cc00,0x6200000000200000,0x8282000041410000,0xc300000000c30000,0x1248124810401040,0xe000000000080000,0xcc003300,0x8241000000008241,0x4000000088002000,0x4040020040000000,0xffffffff22222222,0xc200008000000000,0x62200000,0x4000000a000800,0xffffffff44004400,0xa0840000000,0x505080805050808,0x33003300cc00cc00,0x4848020048080000,0x6060060660600606,0x6060020060200000,0x55005000aa00a000,0xeaeaaaaaeaeaaaaa,0x50000500a0000a00,0x400044004400640,0x8080020240400101,0x5a00000000005a00,0x1122000044880000,0x1000104010401240,0xf500f500f500f500,0x4444444464646464,0x8240820082008000]
def wb32 : Array (BitVec 64) := #[0x5757000057570000,0x2f222f222f222f22,0xf0000f00,0x404888804048888,0xea00000000a80000,0xa0a0a0a00a0a0a0a,0x4141828241418282,0x66000000000000,0x4a00000000080000,0xf000f00000f000f0,0xf0000f0000000,0x80000e0000000,0xc0c0c0cc0c0c0c0,0x100014000000200,0x5757575700000000,0x4a00000800000000,0x3f3f3f3f2a2a2a2a,0x4444222244442222,0x6060606020202020,0x4040828040008080,0xa8a80000a8a8,0xa0a0a0a050505050,0x4400110088002200,0xffffb0b0ffffb0b0,0x2244224422442244,0x3333333300000000,0x8c8c00008c8c0000,0xea0000000000a800,0x4242424242424242,0x55555555aaaaaaaa,0x4240020042000000,0x40600400000]
def wb33 : Array (BitVec 64) := #[0xc0820000808000,0x6000060000600006,0x4848484840404040,0x66660000666600,0x60220000202000,0x200c0800000,0xc8c82222c8c82222,0xcc00cc0000cc00cc,0xc800880022002000,0x50a000050a00000,0xfcfcccccfcfccccc,0xff00ff0000ff00ff,0xffffffffc000c000,0xea00aa00ea00a800,0x1212000048480000,0x404000200400000,0x4444444400000000,0x8282828280808080,0xffffffffbbbb0000,0x40000000aa00a800,0x303c0c00000,0x502000010000000,0x101020240408080,0x4141414140404040,0x2040200002000000,0x20000000c0080000,0x101000200400000,0xf00f0000,0xc8c82220c8882020,0x50505050a0a0a0a0,0x55005500aa000000,0xf000000000000f00]
def wb34 : Array (BitVec 64) := #[0xfc00000000fc0000,0x1102000004000000,0x22200000c8880000,0xaaa0000055500000,0x480a0000080800,0xc0030000c00300,0x6000020000200000,0x660066006600660,0xcc330000,0xeae80000eaa80000,0x4800080002000000,0x40008000400080,0x840020008000000,0x3333000088880000,0xbbbbbbbbb0b0b0b0,0xa40000000000800,0xc3c3c3c382828282,0xffffffff44444444,0xfaaafaaafaaafaaa,0xf0f00202f0f00202,0x4000820000000080,0xc3c30000c3c300,0xc2800000,0x101200400000,0xc3000000000000,0x8080020040000000,0x55aa0000,0x202000008080000,0x4040404010101010,0x5a000000005a0000,0x828040000000,0xcececece00000000]
def wb35 : Array (BitVec 64) := #[0x30030000c00c0000,0x80800c0c80800c0c,0x606000060600000,0xffaaaaaaffaaaaaa,0x5a0000000000,0x1248000000001248,0x88888888c8c8c8c8,0x1000104000000200,0xe8000000000000,0x500050000a000a00,0xc000020000800000,0x4040222040002020,0x240024002400240,0xa50000000000a50,0x222244440000,0x4a000800,0x54fc54fc54fc54fc,0xc0c0c0c000000000,0x808020240401010,0x48000802000000,0x5000a00005000a00,0xc3c3c3c3c3c3c3c3,0x2000000c0800000,0xff505050ff505050,0xc0020000800000,0x66660000,0x3c00000000003c0,0xa0a0a0a08080808,0x66006600,0xc0c00e0ec0c00e0e,0xc30000000000,0x1000000010400200]
def wb36 : Array (BitVec 64) := #[0x60020000200000,0x60002002000000,0xaaaaaaaaa0a0a0a0,0xffffffffafaf0000,0xc800000000200000,0x8040020180400201,0xc2c0c2c0c2c0c2c0,0x5a5a00005a5a00,0x1248124812480000,0xeae8aaa8eaa8a8a8,0x82828282,0xfafafafababababa,0x60060000600600,0x6200002000000000,0xa0a0a0a,0x1040104002080208,0xfc00fc00,0x5500000000aa0000,0x4100820000410082,0x1248124812481248,0x1111202011112020,0x48120000481200,0x4a00000000000800,0x8040020080000000,0x48004812001200,0x8c8ccccc8c8ccccc]
def wordsGet (i : Nat) : Option (BitVec 64) :=
 if i<576 then
  if i<288 then
   if i<128 then
    if i<64 then
     if i<32 then
      wb0[(i-0)]?
     else
      wb1[(i-32)]?
    else
     if i<96 then
      wb2[(i-64)]?
     else
      wb3[(i-96)]?
   else
    if i<192 then
     if i<160 then
      wb4[(i-128)]?
     else
      wb5[(i-160)]?
    else
     if i<224 then
      wb6[(i-192)]?
     else
      if i<256 then
       wb7[(i-224)]?
      else
       wb8[(i-256)]?
  else
   if i<416 then
    if i<352 then
     if i<320 then
      wb9[(i-288)]?
     else
      wb10[(i-320)]?
    else
     if i<384 then
      wb11[(i-352)]?
     else
      wb12[(i-384)]?
   else
    if i<480 then
     if i<448 then
      wb13[(i-416)]?
     else
      wb14[(i-448)]?
    else
     if i<512 then
      wb15[(i-480)]?
     else
      if i<544 then
       wb16[(i-512)]?
      else
       wb17[(i-544)]?
 else
  if i<864 then
   if i<704 then
    if i<640 then
     if i<608 then
      wb18[(i-576)]?
     else
      wb19[(i-608)]?
    else
     if i<672 then
      wb20[(i-640)]?
     else
      wb21[(i-672)]?
   else
    if i<768 then
     if i<736 then
      wb22[(i-704)]?
     else
      wb23[(i-736)]?
    else
     if i<800 then
      wb24[(i-768)]?
     else
      if i<832 then
       wb25[(i-800)]?
      else
       wb26[(i-832)]?
  else
   if i<1024 then
    if i<928 then
     if i<896 then
      wb27[(i-864)]?
     else
      wb28[(i-896)]?
    else
     if i<960 then
      wb29[(i-928)]?
     else
      if i<992 then
       wb30[(i-960)]?
      else
       wb31[(i-992)]?
   else
    if i<1088 then
     if i<1056 then
      wb32[(i-1024)]?
     else
      wb33[(i-1056)]?
    else
     if i<1120 then
      wb34[(i-1088)]?
     else
      if i<1152 then
       wb35[(i-1120)]?
      else
       wb36[(i-1152)]?
def w (i : Nat) : BitVec 64 := (wordsGet i).getD 0
def lb0 : Array Nat := #[1,5,9,13,17,21,25,29,33,37,41,45,49,53,57,61,65,69,73,77,81,85,89,93,97,101,105,109,113,117,121,125]
def lb1 : Array Nat := #[129,133,137,141,145,149,153,157,161,165,169,173,177,181,185,189,193,197,201,205,209,213,217,221,225,229,233,237,241,245,249,253]
def lb2 : Array Nat := #[257,261,265,269,273,277,281,285,289,293,297,301,305,309,313,317,321,325,329,333,337,341,345,349,353,357,361,365,369,373,377,381]
def lb3 : Array Nat := #[385,389,393,397,401,405,409,413,417,421,425,429,433,437,441,445,449,453,457,461,465,469,473,477,481,485,489,493,497,501,505,509]
def lb4 : Array Nat := #[513,517,521,525,529,533,537,541,545,549,553,557,561,565,569,573,577,581,585,589,593,597,601,605,609,613,617,621,625,629,633,637]
def lb5 : Array Nat := #[641,645,649,653,657,661,665,669,673,677,681,685,689,693,697,701,705,709,713,717,721,725,729,733,737,741,745,749,753,757,761,765]
def lb6 : Array Nat := #[768,769,772,773,776,777,781,784,785,789,792,793,797,800,801,804,805,808,809,813,817,821,824,825,829,832,833,836,837,840,841,845]
def lb7 : Array Nat := #[848,849,853,856,857,861,865,869,873,877,881,885,889,893,896,897,900,901,904,905,909,913,917,920,921,925,929,933,937,941,945,949]
def lb8 : Array Nat := #[953,957,961,964,965,968,969,973,977,981,985,989,993,997,1001,1005,1009,1013,1017,1021,1025,1029,1033,1037,1041,1045,1049,1053,1057,1061,1065,1069]
def lb9 : Array Nat := #[1073,1077,1081,1085,1089,1093,1097,1101,1105,1109,1113,1117,1121,1125,1129,1133,1137,1141,1145,1149,1153,1157,1161,1165,1169,1173,1177,1181,1185,1189,1193,1197]
def lb10 : Array Nat := #[1201,1205,1209,1213,1217,1221,1225,1229,1233,1237,1241,1245,1249,1253,1257,1261,1265,1269,1273,1277,1280,1281,1284,1285,1288,1289,1292,1293,1296,1297,1301,1304]
def lb11 : Array Nat := #[1305,1309,1312,1313,1316,1317,1320,1321,1325,1328,1329,1333,1336,1337,1341,1344,1345,1348,1349,1352,1353,1357,1360,1361,1365,1368,1369,1373,1377,1381,1385,1389]
def lb12 : Array Nat := #[1393,1397,1401,1405,1408,1409,1412,1413,1416,1417,1421,1424,1425,1429,1432,1433,1437,1441,1445,1449,1453,1457,1461,1465,1469,1473,1476,1477,1481,1485,1488,1489]
def lb13 : Array Nat := #[1493,1497,1501,1505,1509,1513,1517,1521,1525,1529,1533,1537,1541,1545,1549,1553,1556,1557,1561,1565,1569,1573,1577,1581,1585,1589,1593,1597,1601,1605,1609,1612]
def lb14 : Array Nat := #[1613,1617,1620,1621,1625,1629,1633,1637,1641,1645,1649,1653,1657,1661,1665,1669,1673,1676,1677,1681,1684,1685,1689,1693,1697,1701,1705,1709,1713,1717,1721,1725]
def lb15 : Array Nat := #[1729,1733,1737,1740,1741,1745,1748,1749,1752,1753,1757,1761,1765,1769,1773,1777,1781,1785,1789,1793,1796,1797,1800,1801,1805,1808,1809,1812,1813,1816,1817,1821]
def lb16 : Array Nat := #[1824,1825,1828,1829,1832,1833,1837,1840,1841,1845,1848,1849,1853,1856,1857,1860,1861,1864,1865,1869,1872,1873,1877,1880,1881,1885,1889,1893,1897,1901,1905,1909]
def lb17 : Array Nat := #[1913,1917,1920,1921,1924,1925,1928,1929,1933,1936,1937,1941,1944,1945,1949,1953,1957,1961,1965,1969,1973,1977,1981,1985,1989,1993,1997,2001,2005,2009,2013,2017]
def lb18 : Array Nat := #[2021,2025,2029,2033,2037,2041,2045,2049,2053,2057,2061,2065,2069,2073,2077,2081,2085,2089,2093,2097,2101,2105,2109,2113,2117,2121,2125,2129,2133,2137,2141,2145]
def lb19 : Array Nat := #[2149,2153,2157,2161,2165,2169,2173,2177,2181,2185,2189,2193,2197,2201,2205,2209,2213,2217,2221,2225,2229,2233,2237,2241,2245,2249,2253,2257,2261,2265,2269,2273]
def lb20 : Array Nat := #[2277,2281,2285,2289,2293,2297,2301,2305,2309,2313,2317,2321,2325,2329,2333,2336,2337,2341,2345,2349,2353,2357,2361,2365,2369,2373,2377,2380,2381,2385,2388,2389]
def lb21 : Array Nat := #[2393,2396,2397,2401,2404,2405,2409,2413,2417,2421,2425,2429,2433,2437,2441,2444,2445,2449,2452,2453,2457,2460,2461,2465,2468,2469,2473,2477,2481,2485,2489,2493]
def lb22 : Array Nat := #[2497,2501,2505,2508,2509,2513,2516,2517,2521,2525,2529,2532,2533,2537,2541,2545,2549,2553,2557,2561,2565,2569,2573,2577,2581,2585,2589,2592,2593,2597,2601,2605]
def lb23 : Array Nat := #[2609,2613,2617,2621,2625,2629,2633,2637,2641,2645,2649,2653,2657,2660,2661,2665,2669,2673,2677,2681,2685,2689,2693,2697,2701,2705,2709,2713,2717,2721,2724,2725]
def lb24 : Array Nat := #[2729,2733,2737,2741,2745,2749,2753,2757,2761,2765,2769,2773,2777,2781,2785,2789,2793,2797,2801,2805,2809,2813,2817,2820,2821,2824,2825,2829,2832,2833,2837,2840]
def lb25 : Array Nat := #[2841,2845,2848,2849,2852,2853,2856,2857,2861,2864,2865,2869,2872,2873,2877,2880,2881,2884,2885,2888,2889,2893,2896,2897,2901,2904,2905,2909,2912,2913,2917,2920]
def lb26 : Array Nat := #[2921,2925,2928,2929,2933,2937,2941,2945,2948,2949,2952,2953,2957,2960,2961,2965,2968,2969,2973,2976,2977,2981,2984,2985,2989,2992,2993,2997,3000,3001,3005,3009]
def lb27 : Array Nat := #[3013,3017,3021,3025,3029,3033,3037,3040,3041,3045,3048,3049,3053,3057,3061,3065,3069,3073,3077,3081,3085,3089,3093,3097,3101,3105,3109,3113,3116,3117,3121,3125]
def lb28 : Array Nat := #[3129,3133,3137,3141,3145,3149,3153,3157,3161,3165,3169,3172,3173,3177,3181,3185,3189,3193,3197,3201,3205,3209,3213,3217,3221,3225,3229,3233,3236,3237,3241,3245]
def lb29 : Array Nat := #[3249,3253,3257,3261,3265,3269,3273,3277,3281,3285,3289,3293,3297,3301,3305,3309,3313,3317,3321,3325,3329,3332,3333,3337,3341,3344,3345,3349,3352,3353,3357,3360]
def lb30 : Array Nat := #[3361,3364,3365,3368,3369,3372,3373,3376,3377,3381,3384,3385,3389,3392,3393,3396,3397,3400,3401,3405,3408,3409,3413,3416,3417,3421,3424,3425,3429,3432,3433,3437]
def lb31 : Array Nat := #[3440,3441,3445,3449,3453,3457,3460,3461,3464,3465,3469,3472,3473,3477,3480,3481,3485,3488,3489,3493,3496,3497,3501,3504,3505,3509,3512,3513,3517,3521,3525,3529]
def lb32 : Array Nat := #[3533,3537,3541,3545,3549,3552,3553,3557,3561,3565,3568,3569,3573,3577,3581,3585,3589,3593,3597,3601,3605,3609,3613,3617,3621,3625,3629,3633,3637,3641,3645,3649]
def lb33 : Array Nat := #[3653,3657,3661,3665,3669,3673,3677,3681,3685,3689,3693,3697,3701,3705,3709,3713,3717,3721,3725,3729,3733,3737,3741,3745,3749,3753,3757,3761,3765,3769,3773,3777]
def lb34 : Array Nat := #[3781,3785,3789,3793,3797,3801,3805,3809,3813,3817,3821,3825,3829,3833,3837,3841,3844,3845,3849,3853,3857,3861,3864,3865,3869,3873,3876,3877,3881,3885,3889,3892]
def lb35 : Array Nat := #[3893,3896,3897,3901,3904,3905,3908,3909,3912,3913,3917,3920,3921,3925,3928,3929,3933,3936,3937,3941,3944,3945,3949,3952,3953,3957,3961,3965,3968,3969,3972,3973]
def lb36 : Array Nat := #[3977,3981,3985,3989,3992,3993,3997,4000,4001,4005,4008,4009,4013,4016,4017,4021,4024,4025,4029,4033,4037,4041,4045,4049,4053,4057,4061,4065,4069,4073,4077,4081]
def lb37 : Array Nat := #[4085,4089,4093,4097,4098,4101,4102,4105,4106,4109,4110,4113,4114,4117,4118,4121,4122,4125,4126,4129,4130,4133,4134,4137,4138,4141,4142,4145,4146,4149,4150,4153]
def lb38 : Array Nat := #[4154,4157,4158,4161,4162,4165,4166,4169,4170,4173,4174,4177,4178,4181,4182,4185,4186,4189,4190,4193,4194,4197,4198,4201,4202,4205,4206,4209,4210,4213,4214,4217]
def lb39 : Array Nat := #[4218,4221,4222,4225,4226,4229,4230,4233,4234,4237,4238,4241,4242,4245,4246,4249,4250,4253,4254,4257,4258,4261,4262,4265,4266,4269,4270,4273,4274,4277,4278,4281]
def lb40 : Array Nat := #[4282,4285,4286,4289,4290,4293,4294,4297,4298,4301,4302,4305,4306,4309,4310,4313,4314,4317,4318,4321,4322,4325,4326,4329,4330,4333,4334,4337,4338,4341,4342,4345]
def lb41 : Array Nat := #[4346,4349,4350,4353,4354,4357,4358,4361,4362,4365,4366,4369,4370,4373,4374,4377,4378,4381,4382,4385,4386,4389,4390,4393,4394,4397,4398,4401,4402,4405,4406,4409]
def lb42 : Array Nat := #[4410,4413,4414,4417,4418,4421,4422,4425,4426,4429,4430,4433,4434,4437,4438,4441,4442,4445,4446,4449,4450,4453,4454,4457,4458,4461,4462,4465,4466,4469,4470,4473]
def lb43 : Array Nat := #[4474,4477,4478,4481,4482,4485,4486,4489,4490,4493,4494,4497,4498,4501,4502,4505,4506,4509,4510,4513,4514,4517,4518,4521,4522,4525,4526,4529,4530,4533,4534,4537]
def lb44 : Array Nat := #[4538,4541,4542,4545,4546,4549,4550,4553,4554,4557,4558,4561,4562,4565,4566,4569,4570,4574,4578,4582,4586,4590,4594,4598,4602,4606,4610,4614,4618,4622,4626,4630]
def lb45 : Array Nat := #[4634,4638,4642,4646,4650,4654,4658,4662,4666,4670,4674,4678,4682,4686,4690,4868,4872,4880,4888,4896,4900,4912,4920,4928,4932,4936,4944,4952,4960,4968,4992,4996]
def lb46 : Array Nat := #[5000,5056,5060,5088,5096,5380,5384,5392,5400,5408,5412,5416,5432,5440,5444,5448,5452,5456,5464,5472,5488,5504,5508,5520,5568,5572,5600,5616,5676,5684,5692,5708]
def lb47 : Array Nat := #[5716,5732,5740,5748,5752,5772,5780,5788,5836,5844,5848,5892,5912,5924,5956,5968,5972,5976,5984,5992,6000,6016,6020,6024,6032,6040,6080,6084,6088,6096,6432,6436]
def lb48 : Array Nat := #[6440,6448,6456,6464,6468,6472,6480,6488,6492,6496,6504,6512,6528,6532,6536,6544,6560,6568,6576,6592,6596,6600,6608,6624,6632,6640,6748,6756,6776,6872,6948,6960]
def lb49 : Array Nat := #[6980,7000,7012,7016,7044,7048,7072,7080,7104,7108,7136,7144,7260,7268,7276,7288,7384,7460,7464,7492,7512,7532,7536,7556,7584,7600,7616,7620,7648,7664,7712,7716]
def lb50 : Array Nat := #[7720,7728,7736,7744,7752,7760,7768,7776,7784,7788,7792,7796,7808,7816,7824,7832,7840,7848,7856,7864,7872,7880,7888,7904,7912,7920,7972,8024,8056,8492,8500,8508]
def lb51 : Array Nat := #[8556,8564,8576,8612,8964,8968,8976,8984,8996,9008,9016,9028,9032,9048,9064,9088,9092,9096,9104,9112,9152,9160,9476,9488,9496,9508,9512,9528,9552,9560,9600,9604]
def lb52 : Array Nat := #[9608,9612,9616,9624,9664,9680,9804,9812,9820,9868,9876,9892,9932,9940,9944,9988,10008,10020,10072,10116,10132,10136,10500,10504,10512,10528,10532,10536,10544,10552,10560,10564]
def lb53 : Array Nat := #[10568,10576,10592,10600,10608,10624,10628,10632,10640,10648,10656,10664,10672,10680,10688,10692,10696,10704,10720,10728,10736,10872,10916,10968,11044,11056,11160,11176,11192,11204,11384,11428]
def lb54 : Array Nat := #[11480,11556,11560,11616,11672,11692,11696,11704,11716,11760,12068,12184,12216,12228,12636,12652,12660,12736,12748,12756,12772,13124,13128,13144,13160,13188,13240,13252,13256,13648,13656,13680]
def lb55 : Array Nat := #[13700,13752,13764,13776,13848,13856,13880,13888,13896,13904,13912,13920,13928,13936,13952,13956,13960,13968,13976,13984,13992,14000,14008,14016,14020,14024,14032,14036,14048,14056,14064,14168]
def lb56 : Array Nat := #[14212,14276,14296,14436,14456,14500,14552,14628,14632,14640,14660,14664,14672,14688,14696,14704,14724,14728,14736,14784,14788,14792,14800,14812,14816,14824,14832,14948,14968,15012,15052,15064]
def lb57 : Array Nat := #[15076,15172,15208,15300,15336,15460,15480,15524,15572,15576,15588,15652,15684,15728,15812,15856,15912,15928,15944,15952,15960,15968,15976,15984,16024,16032,16040,16048,16056,16096,16104,16112]
def lb58 : Array Nat := #[4260266,4260278,4260286,4260290,4260298,4260370,4260374,4260378,4260414,4260426,4260430,4260434,4325802,4325806,4325810,4325818,4325822,4325830,4325838,4325842,4325906,4325910,4325914,4325950,4325954,4325958,4325962,4325966,4325970,4329898,4329902,4329906]
def lb59 : Array Nat := #[4329910,4329914,4329918,4329922,4329926,4329930,4329934,4329938,4329942,4329946,4329950,4330002,4330006,4330010,4330046,4330050,4330054,4330058,4330062,4330066,4391446,4391450,4391486,4391490,4391494,4391498,4391502,4395434,4395538,4395542,4395546,4395550]
def lb60 : Array Nat := #[4395582,4395586,4395590,4395594,4395598,4395602,4399530,4399634,4399638,4399642,4399646,4399678,4399682,4399686,4399690,4399694,4399698,4456994,4456998,4457006,4457014,4457022,4457034,4461082,4461090,4461094,4461118,4461134,4461138,4465178,4465186,4469274]
def lb61 : Array Nat := #[4469310,5308842,5308862,5308946,5308950,5308954,5308990,5309002,5309006,5309010,5374378,5374382,5374386,5374394,5374398,5374406,5374414,5374418,5374482,5374486,5374490,5374526,5374538,5378474,5378494,5378578,5378582,5378586,5378622,5378638,5378642,5439974]
def lb62 : Array Nat := #[5439978,5440018,5440062,5440066,5440070,5444070,5444082,5444158,5444162,5444166,5448166,5448170,5448174,5448178,5448182,5448254,5505554,5505558,5505574,5505578,5505582,5505586,5505590,5505598,5505602,5505606,5505610,5505614,5505618,5509650,5509654,5509666]
def lb63 : Array Nat := #[5509670,5509674,5509678,5509694,5509698,5509702,5509706,5509710,5509714,5513746,5513750,5513762,5517842,5517846,5517886,5517890,5517894,6357418,6357438,6357442,6357450,6357470,6357522,6357526,6357530,6357566,6357570,6357574,6357578,6357582,6357586,6422954]
def lb64 : Array Nat := #[6422958,6422962,6422970,6422974,6422982,6423058,6423062,6423066,6423102,6423114,6427050,6427070,6427154,6427158,6427162,6427198,6427214,6427218,6488562,6488638,6488642,6488646,6488650,6492650,6492690,6492734,6492738,6492742,6492750,6492754,6496786,6496830]
def lb65 : Array Nat := #[6496834,6496838,6554130,6554134,6554146,6554150,6554158,6554174,6554178,6554182,6554186,6554190,6554194,6558226,6558230,6558246,6558254,6558258,6558262,6558270,6558274,6558278,6558282,6558286,6558290,6562322,6562326,6566462,6566466,6566470,7405994,7406014]
def lb66 : Array Nat := #[7406018,7406026,7406038,7406042,7406046,7406098,7406102,7406106,7406142,7406146,7406150,7406154,7406158,7406162,7471530,7471534,7471538,7471546,7471550,7471558,7471566,7471570,7471634,7471638,7471642,7471678,7471682,7471686,7471690,7471694,7471698,7475626]
def lb67 : Array Nat := #[7475646,7475730,7475734,7475738,7475774,7475778,7475782,7475786,7475790,7475794,7537066,7537170,7537174,7537178,7537182,7537214,7537218,7537222,7537226,7537234,7541270,7541274,7541310,7541314,7541318,7541326,7541330,7545366,7545370,7545406,7545410,7545414]
def lb68 : Array Nat := #[7602714,7602722,7602750,7602762,7606818,7606830,7606838,7606846,7606862,7606866,7610914,7615038,4363190858,4363190862,4364239442,4365288018,4365353554,4429251154,4497539646,4498457166,4499636802,4499636806,4500554322,4501738046,4502651458,4502651462,4502651474,4502782530,4502782534,4502786642,4503700042,4503835202]
def lb69 : Array Nat := #[4503835206,4504879690,4504883790,4504883794,4568777150,4572905918,4576252442,4576256538,4579394074,4631761474,4631761478,4631826962,4631827018,4631831058,4635886102,4635951682,4635951686,4635951698,4636017174,4636017234,4640014870,4640014930,4640211478,4643160638,4643160650,4643160654,4644209218,4644209222,4644209234,4644274750,4644278846,4644278850]
def lb70 : Array Nat := #[4644405826,4644405830,4646306370,4646306374,4646306386,4648403490,4648403538,4648469026,5435884106,5435884110,5436015166,5436015182,5436019262,5436019274,5437981262,5437981266,5439029834,5439029842,5574431298,5574431302,5577441858,5577441862,5577572930,5577572934,5649863086,5649863090,5649863094,5649863098,5649863106,5649863110,5649863114,5649863118]
def lb71 : Array Nat := #[5649863122,5649863126,5649863130,5649863134,5649928722,5649932818,5650973202,5652025874,5652029970,5653070354,5704389194,5704454722,5704454726,5704454738,5706551870,5706617366,5706617418,5706621462,5707534922,5707600446,5707600466,5708579410,5708644886,5708644930,5708644934,5710742078,5710742082,5710742086,5710807570,5710807634,5711725134,5711790654]
def lb72 : Array Nat := #[5711798806,5712708178,5712839190,5714805310,5714805322,5714805326,5714936382,5714940478,5715001874,5715853886,5715853898,5715853902,5715984958,5715989014,5715989054,5716902466,5716902470,5716902482,5716968002,5716968006,5717951038,5718999614,5720048190,5720117826,5720117830,5721096786,5721162302,5721162314,5721162318,5721166354,5721166398,5721166402]
def lb73 : Array Nat := #[5721166406,5721166410,5721166414,5721166418,5721231894,5721235990,5721236030,5721236034,5721236038,5721236042,5721236046,5721236050,5722214930,5722276414,5722280510,5723193930,5723193934,5724242450,5724242506,5724242510,5724307986,5724308034,5724308038,5724308050,5724373526,5724377682,6509625930,6643974730,6648173134,6715212222,6719340990,6778131018]
def lb74 : Array Nat := #[6778196542,6778196554,6778196558,6778200650,6780293694,6780293710,6780359242,6781276746,6781342270,6782321174,6782321230,6782386750,6782386754,6782386758,6782386762,6782386766,6782386770,6782394958,6782394962,6784483902,6784483914,6784549454,6784557590,6785466962,6785532478,6785532482,6785532486,6785532498,6786449942,6786450002,6788547146,6788547150]
def lb75 : Array Nat := #[6788678206,6788682302,6788682306,6788747798,6789595722,6789595726,6790644286,6790644290,6790644294,6790644298,6790644302,6790644306,6790713922,6790713926,6792741438,6792741450,6792741454,6792942146,6792942150,6793790014,6793790018,6793790022,6793790026,6793790030,6793790034,6793855554,6793855558,6793859650,6794838562,6794838610,6794904098,6796935742]
def lb76 : Array Nat := #[6796935754,6796935758,6797005346,6797066814,6797070910,6797984318,6797984330,6797984334,6798053922,6798115390,6798119486,7583367758,7585464914,7717716542,7719813698,7719813702,7720866386,7721914942,7723876946,7852921418,7853052490,7857177154,7857177158,7857242702,7857250834,7861240402,7861441042,7864451650,7865434690,7865434694,7865434706,7866483266]
def lb77 : Array Nat := #[7866483270,7867597374,7867601470,7868650006,7869629010,7870677522,7870743058,7870808642,7871726102,7871791638,4811642835522,4811642835526,4826537857602,4826537857606,5910081770050,5910081770054,5927264780874,5927264784974,5927264784978,8123997950530,8123997950534]
def labelsGet (i : Nat) : Option Nat :=
 if i<1248 then
  if i<608 then
   if i<288 then
    if i<128 then
     if i<64 then
      if i<32 then
       lb0[(i-0)]?
      else
       lb1[(i-32)]?
     else
      if i<96 then
       lb2[(i-64)]?
      else
       lb3[(i-96)]?
    else
     if i<192 then
      if i<160 then
       lb4[(i-128)]?
      else
       lb5[(i-160)]?
     else
      if i<224 then
       lb6[(i-192)]?
      else
       if i<256 then
        lb7[(i-224)]?
       else
        lb8[(i-256)]?
   else
    if i<448 then
     if i<352 then
      if i<320 then
       lb9[(i-288)]?
      else
       lb10[(i-320)]?
     else
      if i<384 then
       lb11[(i-352)]?
      else
       if i<416 then
        lb12[(i-384)]?
       else
        lb13[(i-416)]?
    else
     if i<512 then
      if i<480 then
       lb14[(i-448)]?
      else
       lb15[(i-480)]?
     else
      if i<544 then
       lb16[(i-512)]?
      else
       if i<576 then
        lb17[(i-544)]?
       else
        lb18[(i-576)]?
  else
   if i<928 then
    if i<768 then
     if i<672 then
      if i<640 then
       lb19[(i-608)]?
      else
       lb20[(i-640)]?
     else
      if i<704 then
       lb21[(i-672)]?
      else
       if i<736 then
        lb22[(i-704)]?
       else
        lb23[(i-736)]?
    else
     if i<832 then
      if i<800 then
       lb24[(i-768)]?
      else
       lb25[(i-800)]?
     else
      if i<864 then
       lb26[(i-832)]?
      else
       if i<896 then
        lb27[(i-864)]?
       else
        lb28[(i-896)]?
   else
    if i<1088 then
     if i<992 then
      if i<960 then
       lb29[(i-928)]?
      else
       lb30[(i-960)]?
     else
      if i<1024 then
       lb31[(i-992)]?
      else
       if i<1056 then
        lb32[(i-1024)]?
       else
        lb33[(i-1056)]?
    else
     if i<1152 then
      if i<1120 then
       lb34[(i-1088)]?
      else
       lb35[(i-1120)]?
     else
      if i<1184 then
       lb36[(i-1152)]?
      else
       if i<1216 then
        lb37[(i-1184)]?
       else
        lb38[(i-1216)]?
 else
  if i<1856 then
   if i<1536 then
    if i<1376 then
     if i<1312 then
      if i<1280 then
       lb39[(i-1248)]?
      else
       lb40[(i-1280)]?
     else
      if i<1344 then
       lb41[(i-1312)]?
      else
       lb42[(i-1344)]?
    else
     if i<1440 then
      if i<1408 then
       lb43[(i-1376)]?
      else
       lb44[(i-1408)]?
     else
      if i<1472 then
       lb45[(i-1440)]?
      else
       if i<1504 then
        lb46[(i-1472)]?
       else
        lb47[(i-1504)]?
   else
    if i<1696 then
     if i<1600 then
      if i<1568 then
       lb48[(i-1536)]?
      else
       lb49[(i-1568)]?
     else
      if i<1632 then
       lb50[(i-1600)]?
      else
       if i<1664 then
        lb51[(i-1632)]?
       else
        lb52[(i-1664)]?
    else
     if i<1760 then
      if i<1728 then
       lb53[(i-1696)]?
      else
       lb54[(i-1728)]?
     else
      if i<1792 then
       lb55[(i-1760)]?
      else
       if i<1824 then
        lb56[(i-1792)]?
       else
        lb57[(i-1824)]?
  else
   if i<2176 then
    if i<2016 then
     if i<1920 then
      if i<1888 then
       lb58[(i-1856)]?
      else
       lb59[(i-1888)]?
     else
      if i<1952 then
       lb60[(i-1920)]?
      else
       if i<1984 then
        lb61[(i-1952)]?
       else
        lb62[(i-1984)]?
    else
     if i<2080 then
      if i<2048 then
       lb63[(i-2016)]?
      else
       lb64[(i-2048)]?
     else
      if i<2112 then
       lb65[(i-2080)]?
      else
       if i<2144 then
        lb66[(i-2112)]?
       else
        lb67[(i-2144)]?
   else
    if i<2336 then
     if i<2240 then
      if i<2208 then
       lb68[(i-2176)]?
      else
       lb69[(i-2208)]?
     else
      if i<2272 then
       lb70[(i-2240)]?
      else
       if i<2304 then
        lb71[(i-2272)]?
       else
        lb72[(i-2304)]?
    else
     if i<2400 then
      if i<2368 then
       lb73[(i-2336)]?
      else
       lb74[(i-2368)]?
     else
      if i<2432 then
       lb75[(i-2400)]?
      else
       if i<2464 then
        lb76[(i-2432)]?
       else
        lb77[(i-2464)]?
def hints (enc i : Nat) : Nat := (labelsGet ((enc >>> (i * 12)) % 4096)).getD 0
def vb0 : Array View := #[
⟨w 889,⟨48,by decide⟩,w 1128,[w 178,w 166,w 202],3,hints 0x6dc6db6dc6e26dc6db6dc⟩,
⟨w 712,⟨9,by decide⟩,w 1135,[w 489,w 305,w 213],3,hints 0x132632c32660932632c326⟩,
⟨w 1148,⟨9,by decide⟩,w 595,[w 289,w 350,w 230],3,hints 0x23ca3c73c76093ca3c73c7⟩,
⟨w 948,⟨8,by decide⟩,w 818,[w 314,w 273,w 228],3,hints 0x346145a4615ff46145a461⟩,
⟨w 998,⟨8,by decide⟩,w 888,[w 390,w 399,w 152],3,hints 0x43c73c13c761e3c73c13c7⟩,
⟨w 950,⟨9,by decide⟩,w 893,[w 330,w 397,w 159],3,hints 0x53263c732633f3263c7326⟩,
⟨w 1026,⟨8,by decide⟩,w 880,[w 378,w 556,w 160],3,hints 0x6326324326631326324326⟩,
⟨w 702,⟨33,by decide⟩,w 789,[w 342,w 364,w 445],3,hints 0x7671682671675671682671⟩,
⟨w 980,⟨32,by decide⟩,w 902,[w 540,w 561,w 166],3,hints 0x868267f6826d968267f682⟩,
⟨w 981,⟨32,by decide⟩,w 857,[w 543,w 348,w 202],3,hints 0x96716706716e0671670671⟩,
⟨w 877,⟨16,by decide⟩,w 1110,[w 501,w 162,w 228],3,hints 0xa5f15ee5f16045f15ee5f1⟩,
⟨w 918,⟨17,by decide⟩,w 615,[w 242,w 186,w 213],3,hints 0xb5b95bb5b96095b95bb5b9⟩,
⟨w 1145,⟨17,by decide⟩,w 1004,[w 189,w 247,w 230],3,hints 0xc5d25d15d16095d25d15d1⟩,
⟨w 931,⟨33,by decide⟩,w 1039,[w 427,w 506,w 164],3,hints 0xd671673671718671673671⟩,
⟨w 936,⟨33,by decide⟩,w 1165,[w 564,w 530,w 169],3,hints 0xe683682682718683682682⟩,
⟨w 964,⟨22,by decide⟩,w 1142,[w 499,w 362,w 211],3,hints 0xf5f164b5f15fb5f164b5f1⟩,
⟨w 614,⟨16,by decide⟩,w 851,[w 518,w 334,w 166],3,hints 0x105d15ce5d16d55d15ce5d1⟩,
⟨w 1132,⟨6,by decide⟩,w 986,[w 124,w 336,w 534],3,hints 0x116075ff60969a6075ff609⟩,
⟨w 938,⟨16,by decide⟩,w 1156,[w 332,w 428,w 238],3,hints 0x125d15ce5d17215d15ce5d1⟩,
⟨w 802,⟨1,by decide⟩,w 1001,[w 385,w 59,w 483],3,hints 0x1364663f64b69a64663f64b⟩,
⟨w 919,⟨32,by decide⟩,w 1003,[w 546,w 538,w 167],3,hints 0x14695693695710695693695⟩,
⟨w 653,⟨9,by decide⟩,w 740,[w 327,w 339,w 521],3,hints 0x15461609461490461609461⟩,
⟨w 717,⟨8,by decide⟩,w 910,[w 216,w 519,w 267],3,hints 0x166095ff6096ca6095ff609⟩,
⟨w 1157,⟨0,by decide⟩,w 1175,[w 285,w 303,w 442],3,hints 0x1765b65a65c69a65b65a65c⟩,
⟨w 1087,⟨8,by decide⟩,w 945,[w 381,w 433,w 161],3,hints 0x1832632432672b326324326⟩,
⟨w 873,⟨2,by decide⟩,w 765,[w 243,w 264,w 490],3,hints 0x1963463163669a634631636⟩,
⟨w 868,⟨4,by decide⟩,w 1100,[w 262,w 295,w 510],3,hints 0x1a62161e62369a62161e623⟩,
⟨w 962,⟨9,by decide⟩,w 708,[w 504,w 218,w 463],3,hints 0x1b46146e4616aa46146e461⟩,
⟨w 1173,⟨9,by decide⟩,w 859,[w 455,w 223,w 449],3,hints 0x1c5bb5b95b96aa5bb5b95b9⟩,
⟨w 1093,⟨8,by decide⟩,w 1144,[w 448,w 206,w 335],3,hints 0x1d5f15ed5f169a5f15ed5f1⟩,
⟨w 929,⟨9,by decide⟩,w 930,[w 488,w 207,w 459],3,hints 0x1e3263393266aa326339326⟩,
⟨w 875,⟨9,by decide⟩,w 983,[w 404,w 229,w 482],3,hints 0x1f3c73d73c76aa3c73d73c7⟩
]
def vb1 : Array View := #[
⟨w 1164,⟨9,by decide⟩,w 1152,[w 451,w 200,w 384],3,hints 0x205d25d15d16aa5d25d15d1⟩,
⟨w 1096,⟨16,by decide⟩,w 864,[w 354,w 508,w 152],3,hints 0x215d15ce5d16205d15ce5d1⟩,
⟨w 1083,⟨16,by decide⟩,w 586,[w 475,w 341,w 160],3,hints 0x225b95b85b96335b95b85b9⟩,
⟨w 883,⟨16,by decide⟩,w 865,[w 505,w 278,w 340],3,hints 0x2364864564b6dd64864564b⟩,
⟨w 989,⟨20,by decide⟩,w 1007,[w 440,w 360,w 323],3,hints 0x2464a64664b66d64a64664b⟩,
⟨w 736,⟨2,by decide⟩,w 1080,[w 241,w 493,w 270],3,hints 0x256055ff6096c16055ff609⟩,
⟨w 1176,⟨9,by decide⟩,w 1139,[w 471,w 430,w 259],3,hints 0x2660b60960967160b609609⟩,
⟨w 1114,⟨17,by decide⟩,w 850,[w 464,w 461,w 159],3,hints 0x275b95d15b95bd5b95d15b9⟩,
⟨w 921,⟨9,by decide⟩,w 1153,[w 480,w 487,w 236],3,hints 0x2860a60960968260a609609⟩,
⟨w 1138,⟨4,by decide⟩,w 977,[w 421,w 203,w 279],3,hints 0x2964664164b69c64664164b⟩,
⟨w 949,⟨8,by decide⟩,w 709,[w 386,w 254,w 393],3,hints 0x2a62361e6236c162361e623⟩,
⟨w 871,⟨4,by decide⟩,w 861,[w 454,w 388,w 240],3,hints 0x2b6065ff6096b86065ff609⟩,
⟨w 1129,⟨9,by decide⟩,w 982,[w 507,w 355,w 227],3,hints 0x2c32660932635c326609326⟩,
⟨w 987,⟨0,by decide⟩,w 1130,[w 554,w 185,w 245],3,hints 0x2d5f15eb5f16965f15eb5f1⟩,
⟨w 1034,⟨28,by decide⟩,w 1035,[w 473,w 466,w 301],3,hints 0x2e63664a63663b63664a636⟩,
⟨w 847,⟨26,by decide⟩,w 879,[w 359,w 512,w 269],3,hints 0x2f62364b62362962364b623⟩,
⟨w 912,⟨9,by decide⟩,w 951,[w 331,w 353,w 249],3,hints 0x303c76093c73fa3c76093c7⟩,
⟨w 994,⟨16,by decide⟩,w 943,[w 195,w 485,w 536],3,hints 0x3164764664b6ff64764664b⟩,
⟨w 995,⟨16,by decide⟩,w 887,[w 537,w 185,w 167],3,hints 0x325f15ee5f170a5f15ee5f1⟩,
⟨w 724,⟨8,by decide⟩,w 882,[w 214,w 358,w 167],3,hints 0x3346145a46170746145a461⟩,
⟨w 1015,⟨9,by decide⟩,w 900,[w 492,w 274,w 329],3,hints 0x34326636326356326636326⟩,
⟨w 1134,⟨18,by decide⟩,w 975,[w 545,w 352,w 234],3,hints 0x3564864664b67d64864664b⟩,
⟨w 990,⟨5,by decide⟩,w 753,[w 252,w 283,w 523],3,hints 0x3628f5e028f2b828f5e028f⟩,
⟨w 933,⟨16,by decide⟩,w 1118,[w 496,w 509,w 302],3,hints 0x3764764664b69264764664b⟩,
⟨w 999,⟨0,by decide⟩,w 966,[w 376,w 214,w 309],3,hints 0x3845a4564616e445a456461⟩,
⟨w 866,⟨1,by decide⟩,w 869,[w 542,w 176,w 299],3,hints 0x3915c17915c6aa15c17915c⟩,
⟨w 1120,⟨18,by decide⟩,w 1081,[w 531,w 250,w 555],3,hints 0x3a5b964b5b95c25b964b5b9⟩,
⟨w 841,⟨8,by decide⟩,w 845,[w 447,w 356,w 321],3,hints 0x3b6095ff6096916095ff609⟩,
⟨w 854,⟨20,by decide⟩,w 617,[w 203,w 328,w 204],3,hints 0x3c64a64664b6d764a64664b⟩,
⟨w 856,⟨18,by decide⟩,w 967,[w 205,w 370,w 201],3,hints 0x3d64864664b6de64864664b⟩,
⟨w 897,⟨5,by decide⟩,w 846,[w 383,w 369,w 322],3,hints 0x3e1b028f1b01e81b028f1b0⟩,
⟨w 959,⟨1,by decide⟩,w 664,[w 472,w 190,w 293],3,hints 0x3f0c40e30c46aa0c40e30c4⟩
]
def vb2 : Array View := #[
⟨w 937,⟨2,by decide⟩,w 690,[w 406,w 502,w 287],3,hints 0x403c13bc3c76e43c13bc3c7⟩,
⟨w 763,⟨16,by decide⟩,w 920,[w 392,w 300,w 413],3,hints 0x4164a64464b6d664a64464b⟩,
⟨w 1125,⟨3,by decide⟩,w 952,[w 389,w 380,w 290],3,hints 0x421b028f1b01e81b028f1b0⟩,
⟨w 896,⟨2,by decide⟩,w 904,[w 527,w 205,w 306],3,hints 0x4364664064b69b64664064b⟩,
⟨w 927,⟨3,by decide⟩,w 1151,[w 307,w 326,w 346],3,hints 0x4428f5e028f2b828f5e028f⟩,
⟨w 1133,⟨4,by decide⟩,w 1103,[w 516,w 450,w 324],3,hints 0x4532431f3266e432431f326⟩,
⟨w 631,⟨7,by decide⟩,w 917,[w 319,w 317,w 357],3,hints 0x4628f5e028f2b828f5e028f⟩,
⟨w 890,⟨20,by decide⟩,w 978,[w 500,w 281,w 375],3,hints 0x475d164b5d15d95d164b5d1⟩,
⟨w 1170,⟨1,by decide⟩,w 1108,[w 548,w 387,w 255],3,hints 0x481fd2171fd6aa1fd2171fd⟩,
⟨w 1057,⟨1,by decide⟩,w 1094,[w 411,w 225,w 320],3,hints 0x495d25d15d16aa5d25d15d1⟩,
⟨w 1146,⟨6,by decide⟩,w 970,[w 443,w 558,w 312],3,hints 0x4a1fd2021fd6fb1fd2021fd⟩,
⟨w 939,⟨16,by decide⟩,w 997,[w 446,w 349,w 161],3,hints 0x4b5b95b85b972c5b95b85b9⟩,
⟨w 1046,⟨9,by decide⟩,w 1000,[w 468,w 288,w 465],3,hints 0x4c3c76233c73f73c76233c7⟩,
⟨w 718,⟨1,by decide⟩,w 991,[w 462,w 231,w 265],3,hints 0x4d5bb5b95b96aa5bb5b95b9⟩,
⟨w 853,⟨0,by decide⟩,w 913,[w 216,w 416,w 310],3,hints 0x4e6035ff6096ca6035ff609⟩,
⟨w 1017,⟨0,by decide⟩,w 1113,[w 351,w 195,w 260],3,hints 0x4f64663e64b69964663e64b⟩,
⟨w 1018,⟨9,by decide⟩,w 1174,[w 415,w 372,w 164],3,hints 0x5032632c32671832632c326⟩,
⟨w 840,⟨9,by decide⟩,w 905,[w 495,w 484,w 169],3,hints 0x513ca3c73c77183ca3c73c7⟩,
⟨w 858,⟨7,by decide⟩,w 1037,[w 412,w 563,w 235],3,hints 0x5228f2a428f68a28f2a428f⟩,
⟨w 1078,⟨7,by decide⟩,w 1082,[w 405,w 467,w 277],3,hints 0x535e45e05e06625e45e05e0⟩,
⟨w 908,⟨19,by decide⟩,w 1111,[w 408,w 373,w 251],3,hints 0x545e05e45e06625e05e45e0⟩,
⟨w 1140,⟨9,by decide⟩,w 852,[w 402,w 304,w 520],3,hints 0x5532633f3266c632633f326⟩,
⟨w 1169,⟨17,by decide⟩,w 922,[w 438,w 435,w 168],3,hints 0x565b95d15b95c45b95d15b9⟩,
⟨w 968,⟨21,by decide⟩,w 1055,[w 498,w 333,w 325],3,hints 0x575e05e45e06625e05e45e0⟩,
⟨w 1076,⟨22,by decide⟩,w 1061,[w 425,w 347,w 296],3,hints 0x585f164b5f15f65f164b5f1⟩,
⟨w 924,⟨17,by decide⟩,w 993,[w 176,w 225,w 169],3,hints 0x595d25d15d17185d25d15d1⟩,
⟨w 894,⟨5,by decide⟩,w 1071,[w 420,w 172,w 318],3,hints 0x5a5e45e05e06625e45e05e0⟩,
⟨w 971,⟨24,by decide⟩,w 677,[w 439,w 551,w 178],3,hints 0x5b64a64864b6d864a64864b⟩,
⟨w 608,⟨9,by decide⟩,w 1098,[w 398,w 469,w 528],3,hints 0x5c60b6096096bb60b609609⟩,
⟨w 1117,⟨17,by decide⟩,w 1032,[w 231,w 190,w 164],3,hints 0x5d5b95bb5b97185b95bb5b9⟩,
⟨w 575,⟨9,by decide⟩,w 1005,[w 517,w 391,w 315],3,hints 0x5e326609326350326609326⟩,
⟨w 1122,⟨21,by decide⟩,w 855,[w 172,w 379,w 532],3,hints 0x5f5e05e45e06d15e05e45e0⟩
]
def vb3 : Array View := #[
⟨w 569,⟨9,by decide⟩,w 988,[w 363,w 403,w 297],3,hints 0x60461609461484461609461⟩,
⟨w 766,⟨3,by decide⟩,w 565,[w 547,w 182,w 282],3,hints 0x615e45e05e06625e45e05e0⟩,
⟨w 612,⟨9,by decide⟩,w 734,[w 311,w 410,w 479],3,hints 0x6260a6096096c660a609609⟩,
⟨w 1019,⟨19,by decide⟩,w 1089,[w 458,w 280,w 426],3,hints 0x6361c61b61b6d161c61b61b⟩,
⟨w 1167,⟨3,by decide⟩,w 1127,[w 491,w 414,w 261],3,hints 0x6428f2a428f68a28f2a428f⟩,
⟨w 1065,⟨21,by decide⟩,w 1077,[w 476,w 308,w 452],3,hints 0x6562f62e62e6d162f62e62e⟩,
⟨w 867,⟨9,by decide⟩,w 588,[w 541,w 481,w 244],3,hints 0x663c76093c73ee3c76093c7⟩,
⟨w 1070,⟨19,by decide⟩,w 638,[w 182,w 382,w 559],3,hints 0x675e05e45e06d15e05e45e0⟩,
⟨w 634,⟨5,by decide⟩,w 916,[w 434,w 441,w 271],3,hints 0x6828f2a428f68a28f2a428f⟩,
⟨w 719,⟨9,by decide⟩,w 584,[w 456,w 344,w 168],3,hints 0x693263c732636a3263c7326⟩,
⟨w 511,⟨8,by decide⟩,w 798,[w 103,w 111,w 112,w 30],5,hints 0x763263243263c13263243265ff3263243263c1326324326⟩,
⟨w 1041,⟨1,by decide⟩,w 1131,[w 102,w 120,w 31,w 119],5,hints 0x8315c64615c17915c3d715c69a15c64615c17915c3d715c⟩,
⟨w 825,⟨1,by decide⟩,w 874,[w 61,w 64,w 29,w 117],5,hints 0x900c46460c40e30c43390c469a0c46460c40e30c43390c4⟩,
⟨w 963,⟨6,by decide⟩,w 903,[w 101,w 50,w 116,w 68],5,hints 0x9d1fd2021fd5ff1fd2021fd69a1fd2021fd5ff1fd2021fd⟩,
⟨w 715,⟨0,by decide⟩,w 885,[w 98,w 78,w 27,w 110],5,hints 0xaa5f16465f15eb5f15ed5f169a5f16465f15eb5f15ed5f1⟩,
⟨w 401,⟨16,by decide⟩,w 722,[w 118,w 66,w 74,w 30],5,hints 0xb75b95b85b95ce5b95b85b96045b95b85b95ce5b95b85b9⟩,
⟨w 687,⟨4,by decide⟩,w 723,[w 122,w 35,w 121,w 73],5,hints 0xc832431f3265ff32431f32669a32431f3265ff32431f326⟩,
⟨w 1030,⟨1,by decide⟩,w 1043,[w 52,w 84,w 54,w 109],5,hints 0xdc1fd6461fd2171fd46e1fd69a1fd6461fd2171fd46e1fd⟩,
⟨w 1048,⟨2,by decide⟩,w 844,[w 86,w 36,w 88,w 89],5,hints 0xec3c13bc3c75ff3c13bc3c769a3c13bc3c75ff3c13bc3c7⟩,
⟨w 582,⟨1,by decide⟩,w 1010,[w 56,w 71,w 45,w 114],5,hints 0xfd5bb6465bb5b95b95b95b969a5bb6465bb5b95b95b95b9⟩,
⟨w 1011,⟨1,by decide⟩,w 1012,[w 58,w 93,w 44,w 94],5,hints 0x10c5d26465d25d15d15d15d169a5d26465d25d15d15d15d1⟩,
⟨w 1095,⟨5,by decide⟩,w 1016,[w 113,w 55,w 95,w 65],5,hints 0x1191b028f1b02a41b028f1b02b81b028f1b02a41b028f1b0⟩,
⟨w 1171,⟨3,by decide⟩,w 1020,[w 96,w 53,w 83,w 90],5,hints 0x1261b028f1b02a41b028f1b02b81b028f1b02a41b028f1b0⟩,
⟨w 932,⟨0,by decide⟩,w 1023,[w 97,w 46,w 100,w 104],5,hints 0x13345a4564615ff45a45646169a45a4564615ff45a456461⟩,
⟨w 494,⟨16,by decide⟩,w 1028,[w 108,w 105,w 92,w 57],5,hints 0x1405b95b85b95ce5b95b85b970a5b95b85b95ce5b95b85b9⟩,
⟨w 477,⟨9,by decide⟩,w 1075,[w 106,w 87,w 62,w 67],5,hints 0x14d3263c73266093263c73263563263c73266093263c7326⟩,
⟨w 407,⟨20,by decide⟩,w 659,[w 69,w 107,w 70,w 60],5,hints 0x1605d164a5d16465d164a5d15d95d164a5d16465d164a5d1⟩,
⟨w 515,⟨16,by decide⟩,w 698,[w 72,w 91,w 75,w 76],5,hints 0x17564a64864a64664a64864b6d664a64864a64664a64864b⟩,
⟨w 337,⟨8,by decide⟩,w 895,[w 99,w 77,w 79,w 80],5,hints 0x1853263243265ff3263243266c13263243265ff326324326⟩,
⟨w 437,⟨18,by decide⟩,w 1090,[w 81,w 63,w 115,w 82],5,hints 0x1965b96485b96465b964b5b95c25b96485b96465b964b5b9⟩,
⟨w 1052,⟨1,by decide⟩,w 1054,[w 33,w 232,w 224,w 209],4,hints 0x1996ad6046075ff60260960969a69d6046075ff602609609⟩,
⟨w 1109,⟨8,by decide⟩,w 1056,[w 217,w 212,w 419,w 210],4,hints 0x19d46145a4616af46145a46169a46145a46169f46145a461⟩
]
def vb4 : Array View := #[
⟨w 1059,⟨9,by decide⟩,w 1060,[w 219,w 226,w 553,w 220],4,hints 0x1a13ca3c73c76af3ca3c73c76aa3ca3c73c76aa3ca3c73c7⟩,
⟨w 1159,⟨9,by decide⟩,w 1092,[w 208,w 221,w 470,w 199],4,hints 0x1a432632c3266af32632c3266aa32632c3266aa32632c326⟩,
⟨w 129,⟨8,by decide⟩,w 1051,[w 418,w 436,w 394,w 57],4,hints 0x1a53263243263c13263243267073263243263c1326324326⟩,
⟨w 130,⟨8,by decide⟩,w 1064,[w 424,w 423,w 552,w 422],4,hints 0x1a63c73c13c75ff3c73c13c76b83c73c13c75ff3c73c13c7⟩,
⟨w 1,⟨8,by decide⟩,w 1069,[w 133,w 138,w 134,w 28,w 444],6,hints 0x5783263243263c13263243265ff3263243263c132632432669a3263243263c13263243265ff3263243263c1326324326⟩,
⟨w 4,⟨16,by decide⟩,w 1097,[w 636,w 11,w 10,w 28,w 132],6,hints 0x5825b95b85b95ce5b95b85b96045b95b85b95ce5b95b85b96ea5b95b85b95ce5b95b85b96045b95b85b95ce5b95b85b9⟩,
⟨w 583,⟨0,by decide⟩,w 644,[w 149,w 148,w 147,w 511,w 401],6,hints 0x5780c40c20c41560c40c20c46040c40c20c41560c40c20c45ff0c40c20c41560c40c20c46040c40c20c41560c40c20c4⟩,
⟨w 1067,⟨0,by decide⟩,w 620,[w 621,w 1063,w 1033,w 494,w 444],6,hints 0x5920c40c20c41560c40c20c473c0c40c20c41560c40c20c46960c40c20c41560c40c20c469f0c40c20c41560c40c20c4⟩,
⟨w 625,⟨0,by decide⟩,w 891,[w 135,w 140,w 145,w 129,w 132],6,hints 0x1ad0c40c20c41560c40c20c47140c40c20c41560c40c20c46e40c40c20c41560c40c20c46e60c40c20c41560c40c20c4⟩,
⟨w 666,⟨0,by decide⟩,w 579,[w 668,w 1045,w 669,w 515,w 804],6,hints 0x59564a64864a64664a64864a64264a64864a64664a64864b66564a64864a64664a64864a64264a64864a64664a64864b⟩,
⟨w 1053,⟨1,by decide⟩,w 837,[w 665,w 1085,w 477,w 892,w 576],6,hints 0x5930c415c0c46040c415c0c45ff0c415c0c46090c415c0c40f20c415c0c46040c415c0c45ff0c415c0c46090c415c0c4⟩,
⟨w 878,⟨0,by decide⟩,w 647,[w 141,w 139,w 130,w 146,w 144],6,hints 0x1b515c15615c60415c15615c5ff15c15615c60415c15615c66415c15615c60415c15615c5ff15c15615c60415c15615c⟩,
⟨w 676,⟨2,by decide⟩,w 678,[w 934,w 656,w 1009,w 437,w 1049],6,hints 0x5970c46480c46460c46480c46420c46480c46460c464b0c40f00c46480c46460c46480c46420c46480c46460c464b0c4⟩,
⟨w 649,⟨0,by decide⟩,w 654,[w 1029,w 646,w 337,w 969,w 657],6,hints 0x5960c40c20c46040c40c20c45ff0c40c20c46040c40c20c46760c40c20c46040c40c20c45ff0c40c20c46040c40c20c4⟩,
⟨w 658,⟨4,by decide⟩,w 661,[w 674,w 1036,w 985,w 407,w 567],6,hints 0x59415c64a15c64615c64a15c64215c64a15c64615c64a15c18615c64a15c64615c64a15c64215c64a15c64615c64a15c⟩,
⟨w 833,⟨1,by decide⟩,w 577,[w 49,w 51,w 39,w 26,w 38],7,hints 0x1ca0c415c0c46460c415c0c40dd0c415c0c43330c415c0c469a0c415c0c46460c415c0c40dd0c415c0c43330c415c0c4⟩,
⟨w 568,⟨0,by decide⟩,w 1084,[w 41,w 47,w 40,w 11,w 42],7,hints 0x1df15c15615c64615c15615c5af15c15615c5b415c15615c69a15c15615c64615c15615c5af15c15615c5b415c15615c⟩,
⟨w 605,⟨0,by decide⟩,w 944,[w 37,w 48,w 43,w 10,w 34],7,hints 0x1f70c40c20c46460c40c20c45c50c40c20c45ca0c40c20c469a0c40c20c46460c40c20c45c50c40c20c45ca0c40c20c4⟩,
⟨w 570,⟨1,by decide⟩,w 594,[w 7,w 14,w 19,w 15,w 23],7,hints 0x23a15f15c15c60415f15c15c5ff15f15c15c60915f15c15c69a15f15c15c60415f15c15c5ff15f15c15c60915f15c15c⟩,
⟨w 953,⟨1,by decide⟩,w 745,[w 13,w 8,w 16,w 18,w 25],7,hints 0x26b0c40ca0c46040c40ca0c45ff0c40ca0c46090c40ca0c469a0c40ca0c46040c40ca0c45ff0c40ca0c46090c40ca0c4⟩,
⟨w 1141,⟨0,by decide⟩,w 596,[w 12,w 6,w 17,w 20,w 24],7,hints 0x29f1fd1f41fd6041fd1f41fd5ff1fd1f41fd6041fd1f41fd69a1fd1f41fd6041fd1f41fd5ff1fd1f41fd6041fd1f41fd⟩,
⟨w 585,⟨0,by decide⟩,w 1161,[w 0,w 3,w 2,w 1,w 4,w 5],9,hints 0x58f0c40c20c41560c40c20c46040c40c20c41560c40c20c45ff0c40c20c41560c40c20c46040c40c20c41560c40c20c469a0c40c20c41560c40c20c46040c40c20c41560c40c20c45ff0c40c20c41560c40c20c46040c40c20c41560c40c20c4⟩
]
def viewsGet (i : Nat) : Option View :=
 if i<64 then
  if i<32 then
   vb0[(i-0)]?
  else
   vb1[(i-32)]?
 else
  if i<96 then
   vb2[(i-64)]?
  else
   if i<128 then
    vb3[(i-96)]?
   else
    vb4[(i-128)]?
def nb0 : Array Node := #[
⟨0,3,[w 178,w 166,w 202],hints 0x6db6f96db6fa6e26e26fa6f96fa6db6e26db6dc6e26dc6e36f96e36e36e26e36dc6f96dc6e36db6db6dc6fa6dc6dc6db6dc6e36fa6e3⟩,
⟨1,3,[w 489,w 305,w 213],hints 0x32c64232c60b60960960b64260132c60932c32664232664a60960964a64264a32660932632632c32664a60b60b64a32c32932660b326⟩,
⟨2,3,[w 289,w 350,w 230],hints 0x3c76423c76486096096486426483c76093c73ca6423ca60a60960960a6426003ca6093ca60a64860a3ca3c73c73ca6483c360a3c73c7⟩,
⟨3,3,[w 314,w 273,w 228],hints 0x45a64245a6475ff5ff64764264745a5ff45a4615ff4616096426096095ff60946164246160945a45f46164746146145a461609647609⟩,
⟨4,3,[w 390,w 399,w 152],hints 0x3c16413c164861e61e6486416483c161e3c13c761e3c762364162362361e6233c76413c76233c13c53c76483c73c73c13c7623648623⟩,
⟨5,3,[w 330,w 397,w 159],hints 0x3c73e03c764833f33f6483e03da3c733f3c732633f32664a3e03e064a33f33c3263e032632664832664a3c73c764a64864a3263c7326⟩,
⟨6,3,[w 378,w 556,w 160],hints 0x32464032464a63163164a64064a32463132432663132663664063663663163632664032663632432432664a32632632432663664a636⟩,
⟨7,3,[w 342,w 364,w 445],hints 0x6826856826f96756756f96856846826756826716756716fa6856856fa6756746716856716716f96716fa6826826fa6f96fa671682671⟩,
⟨8,3,[w 540,w 561,w 166],hints 0x67f6f167f6f96d96d96f96f16f967f6d967f6826d96826dc6f16dc6dc6d96dc6826f16826dc67f6816826f968268267f6826dc6f96dc⟩,
⟨9,3,[w 543,w 348,w 202],hints 0x6706f06706fa6e06e06fa6f06fa6706e06706716e06716e36f06e36e36e06e36716f06716e36706706716fa6716716706716e36fa6e3⟩,
⟨10,3,[w 501,w 162,w 228],hints 0x5ee6465ee6476046046476466475ee6045ee5f16045f16096466096096046095f16465f16095ee5f05f16475f15f15ee5f1609647609⟩,
⟨11,3,[w 242,w 186,w 213],hints 0x5bb6465bb60b60960960b6466065bb6095bb5b96465b964a60960964a64664a5b96095b95b95bb5b964a60b60b64a5bb5ba5b960b5b9⟩,
⟨12,3,[w 189,w 247,w 230],hints 0x5d16465d16486096096486466485d16095d15d26465d260a60960960a6466055d26095d260a64860a5d25d15d15d26485cf60a5d15d1⟩,
⟨13,3,[w 427,w 506,w 164],hints 0x67373867371a71871871a73871267371867367173867173f71871873f73873f67171867167167367173f71a71a73f67367267171a671⟩,
⟨14,3,[w 564,w 530,w 169],hints 0x68273868273e71871873e73873e68271868268373868371971871871973871168371868371973e71968368268268373e680719682682⟩,
⟨15,3,[w 499,w 362,w 211],hints 0x64b65764b7145fb5fb71465765464b5fb64b5f15fb5f17186576577185fb5fa5f16575f15f17145f171864b64b7187147185f164b5f1⟩,
⟨16,3,[w 518,w 334,w 166],hints 0x5ce6e95ce6f96d56d56f96e96f95ce6d55ce5d16d55d16dc6e96dc6dc6d56dc5d16e95d16dc5ce5d05d16f95d15d15ce5d16dc6f96dc⟩,
⟨17,3,[w 124,w 336,w 534],hints 0x5ff6ea5ff6f269a69a6f26ea6f25ff69a5ff60769a6076a96ea6aa6a969a6a96076ea6076a95ff6096076f26096075ff6076a96f26a9⟩,
⟨18,3,[w 332,w 428,w 238],hints 0x5ce7335ce73e72172173e73373e5ce7215ce5d17215d17247337247247217245d17335d17245ce5d05d173e5d15d15ce5d172473e724⟩,
⟨19,3,[w 385,w 59,w 483],hints 0x63f6ea63f6ef69a69a6ef6ea6ef63f69a63f64669a6466a66ea6aa6a669a6a66466ea6466a663f64b6466ef64b64663f6466a66ef6a6⟩,
⟨20,3,[w 546,w 538,w 167],hints 0x69373869373d71071073d73873d69371069369571069571873871871871071869573869571869369469573d69569569369571873d718⟩,
⟨21,3,[w 327,w 339,w 521],hints 0x60961760973c49049073c61761060949060946149046173d61761773d49048746161746146173c46173d60960973d73c73d461609461⟩,
⟨22,3,[w 216,w 519,w 267],hints 0x5ff7355ff73c6ca6ca73c73573c5ff6ca5ff6096ca6096cc7356cc6cc6ca6cc6097356096cc5ff60860973c6096095ff6096cc73c6cc⟩,
⟨23,3,[w 285,w 303,w 442],hints 0x65a6ea65a6ee69a69a6ee6ea6ee65a69a65a65b69a65b6a56ea6aa6a569a6a565b6ea65b6a565a65c65b6ee65c65b65a65b6a56ee6a5⟩,
⟨24,3,[w 381,w 433,w 161],hints 0x32473032473f72b72b73f73073f32472b32432672b32672f73072f72f72b72f32673032672f32432432673f32632632432672f73f72f⟩,
⟨25,3,[w 243,w 264,w 490],hints 0x6316ea6316f069a69a6f06ea6f063169a63163469a6346a76ea6aa6a769a6a76346ea6346a76316366346f06366346316346a76f06a7⟩,
⟨26,3,[w 262,w 295,w 510],hints 0x61e6ea61e6f169a69a6f16ea6f161e69a61e62169a6216a86ea6aa6a869a6a86216ea6216a861e6236216f162362161e6216a86f16a8⟩,
⟨27,3,[w 504,w 218,w 463],hints 0x46e6ea46e6ae6aa6aa6ae6ea69e46e6aa46e4616ea4616f76aa6aa6f76ea6f74616aa46146146e4616f76ae6ae6f746e4644616ae461⟩,
⟨28,3,[w 455,w 223,w 449],hints 0x5b96ea5b96f56aa6aa6f56ea6f55b96aa5b95bb6ea5bb6ac6aa6aa6ac6ea69c5bb6aa5bb6ac6f56ac5bb5b95b95bb6f55b56ac5b95b9⟩,
⟨29,3,[w 448,w 206,w 335],hints 0x5ed6ea5ed6f369a69a6f36ea6f35ed69a5ed5f169a5f16aa6ea6aa6aa69a6aa5f16ea5f16aa5ed5f05f16f35f15f15ed5f16aa6f36aa⟩,
⟨30,3,[w 488,w 207,w 459],hints 0x3396ea3396b16aa6aa6b16ea6a13396aa3393266ea3266fa6aa6aa6fa6ea6fa3266aa3263263393266fa6b16b16fa3393363266b1326⟩,
⟨31,3,[w 404,w 229,w 482],hints 0x3d76ea3d76b06aa6aa6b06ea6a03d76aa3d73c76ea3c76f96aa6aa6f96ea6f93c76aa3c73c73d73c76f96b06b06f93d73d13c76b03c7⟩
]
def nb1 : Array Node := #[
⟨32,3,[w 451,w 200,w 384],hints 0x5d16ea5d16f46aa6aa6f46ea6f45d16aa5d15d26ea5d26ab6aa6aa6ab6ea69b5d26aa5d26ab6f46ab5d25d15d15d26f45cb6ab5d15d1⟩,
⟨33,3,[w 354,w 508,w 152],hints 0x5ce6455ce6486206206486456485ce6205ce5d16205d16236456236236206235d16455d16235ce5d05d16485d15d15ce5d1623648623⟩,
⟨34,3,[w 475,w 341,w 160],hints 0x5b86445b864a63363364a64464a5b86335b85b96335b96366446366366336365b96445b96365b85b85b964a5b95b95b85b963664a636⟩,
⟨35,3,[w 505,w 278,w 340],hints 0x6457226457236dd6dd7237227236456dd6456486dd6486e27226e36e26dd6e26487226486e264564b64872364b6486456486e27236e2⟩,
⟨36,3,[w 440,w 360,w 323],hints 0x6466a46466a666d66d6a66a46a664666d64664a66d64a6706a467167066d67064a6a464a67064664b64a6a664b64a64664a6706a6670⟩,
⟨37,3,[w 241,w 493,w 270],hints 0x5ff6e85ff6f26c16c16f26e86f25ff6c15ff6056c16056c46e86c66c46c16c46056e86056c45ff6096056f26096055ff6056c46f26c4⟩,
⟨38,3,[w 471,w 430,w 259],hints 0x6096ed6096f26716716f26ed6f260967160960b6ed60b6736716716736ed66960b67160b6736f267360b60960960b6f2601673609609⟩,
⟨39,3,[w 464,w 461,w 159],hints 0x5d15d45d16485bd5bd6485d45d35d15bd5d15b95bd5b964a5d45d464a5bd5bc5b95d45b95b96485b964a5d15d164a64864a5b95d15b9⟩,
⟨40,3,[w 480,w 487,w 236],hints 0x6096ec6096f26826826f26ec6f260968260960a6ec60a6836826826836ec67a60a68260a6836f268360a60960960a6f2600683609609⟩,
⟨41,3,[w 421,w 203,w 279],hints 0x6416d76416d969c69c6d96d76d964169c64164669c6466a66d76aa6a669c6a66466d76466a664164b6466d964b6466416466a66d96a6⟩,
⟨42,3,[w 386,w 254,w 393],hints 0x61e73661e73b6c16c173b73673b61e6c161e6236c16236c67366c66c66c16c66237366236c661e62262373b62362361e6236c673b6c6⟩,
⟨43,3,[w 454,w 388,w 240],hints 0x5ff6e95ff6f26b86b86f26e96f25ff6b85ff6066b86066ba6e96bb6ba6b86ba6066e96066ba5ff6096066f26096065ff6066ba6f26ba⟩,
⟨44,3,[w 507,w 355,w 227],hints 0x60961960973c35c35c73c61961260935c60932635c32673f61961973f35c35932661932632673c32673f60960973f73c73f326609326⟩,
⟨45,3,[w 554,w 185,w 245],hints 0x5eb7345eb7396966967397347395eb6965eb5f16965f16aa7346aa6aa6966aa5f17345f16aa5eb5f05f17395f15f15eb5f16aa7396aa⟩,
⟨46,3,[w 473,w 466,w 301],hints 0x64a65564a6db63b63b6db65565464a63b64a63663b6366dc6556556dc63b63a6366556366366db6366dc64a64a6dc6db6dc63664a636⟩,
⟨47,3,[w 359,w 512,w 269],hints 0x64b65664b6e26296296e265665464b62964b6236296236e36566566e36296286236566236236e26236e364b64b6e36e26e362364b623⟩,
⟨48,3,[w 331,w 353,w 249],hints 0x60961860973c3fa3fa73c6186116093fa6093c73fa3c773e61861873e3fa3f43c76183c73c773c3c773e60960973e73c73e3c76093c7⟩,
⟨49,3,[w 195,w 485,w 536],hints 0x64670d6467146ff6ff71470d7146466ff6466476ff64770170d7027016ff70164770d64770164664b64771464b647646647701714701⟩,
⟨50,3,[w 537,w 185,w 167],hints 0x5ee7345ee73d70a70a73d73473d5ee70a5ee5f170a5f171873471871870a7185f17345f17185ee5f05f173d5f15f15ee5f171873d718⟩,
⟨51,3,[w 214,w 358,w 167],hints 0x45a73145a73d70770773d73173d45a70745a46170746171873171871870771846173146171845a45f46173d46146145a46171873d718⟩,
⟨52,3,[w 492,w 274,w 329],hints 0x63663d63673a35635673a63d63863635663632635632673f63d63d73f35635332663d32632673a32673f63663673f73a73f326636326⟩,
⟨53,3,[w 545,w 352,w 234],hints 0x6466a36466a667d67d6a66a36a664667d64664867d64867f6a368267f67d67f6486a364867f64664b6486a664b64864664867f6a667f⟩,
⟨54,3,[w 252,w 283,w 523],hints 0x5e05ea5e071d2b82b871d5ea5e65e02b85e028f2b828f71f5ea5ea71f2b82b228f5ea28f28f71d28f71f5e05e071f71d71f28f5e028f⟩,
⟨55,3,[w 496,w 509,w 302],hints 0x6466a26466a66926926a66a26a66466926466476926476936a26956936926936476a264769364664b6476a664b6476466476936a6693⟩,
⟨56,3,[w 376,w 214,w 309],hints 0x4567074567136e46e47137077134566e445645a6e445a6f77076fb6f76e46f745a70745a6f745646145a71346145a45645a6f77136f7⟩,
⟨57,3,[w 542,w 176,w 299],hints 0x1797341796b36aa6aa6b37346a01796aa17915c73415c73e6aa6aa73e73473e15c6aa15c15c17915c73e6b36b373e17917315c6b315c⟩,
⟨58,3,[w 531,w 250,w 555],hints 0x64b65964b72e5c25c272e65965464b5c264b5b95c25b972f65965972f5c25c15b96595b95b972e5b972f64b64b72f72e72f5b964b5b9⟩,
⟨59,3,[w 447,w 356,w 321],hints 0x5ff6eb5ff6f26916916f26eb6f25ff6915ff6096916096956eb6956956916956096eb6096955ff6086096f26096095ff6096956f2695⟩,
⟨60,3,[w 203,w 328,w 204],hints 0x64670f6467146d76d771470f7146466d764664a6d764a6db70f6dc6db6d76db64a70f64a6db64664b64a71464b64a64664a6db7146db⟩,
⟨61,3,[w 205,w 370,w 201],hints 0x64670e6467146de6de71470e7146466de6466486de6486e270e6e36e26de6e264870e6486e264664b64871464b6486466486e27146e2⟩,
⟨62,3,[w 383,w 369,w 322],hints 0x28f2cb28f71f1e81e871f2cb2c628f1e828f1b01e81b07202cb2cb7201e81e61b02cb1b01b071f1b072028f28f72071f7201b028f1b0⟩,
⟨63,3,[w 472,w 190,w 293],hints 0xe37340e36b46aa6aa6b47346a10e36aa0e30c47340c473f6aa6aa73f73473f0c46aa0c40c40e30c473f6b46b473f0e30e00c46b40c4⟩
]
def nb2 : Array Node := #[
⟨64,3,[w 406,w 502,w 287],hints 0x3bc7073bc7156e46e47157077153bc6e43bc3c16e43c16f97076fb6f96e46f93c17073c16f93bc3c73c17153c73c13bc3c16f97156f9⟩,
⟨65,3,[w 392,w 300,w 413],hints 0x64472d64472e6d66d672e72d72e6446d664464a6d664a6db72d6dc6db6d66db64a72d64a6db64464b64a72e64b64a64464a6db72e6db⟩,
⟨66,3,[w 389,w 380,w 290],hints 0x28f2cb28f7291e81e87292cb2c328f1e828f1b01e81b072a2cb2cb72a1e81e31b02cb1b01b07291b072a28f28f72a72972a1b028f1b0⟩,
⟨67,3,[w 527,w 205,w 306],hints 0x6406de6406e069b69b6e06de6e064069b64064669b6466a66de6aa6a669b6a66466de6466a664064b6466e064b6466406466a66e06a6⟩,
⟨68,3,[w 307,w 326,w 346],hints 0x5e05ea5e07272b82b87275ea5e55e02b85e028f2b828f7295ea5ea7292b82af28f5ea28f28f72728f7295e05e072972772928f5e028f⟩,
⟨69,3,[w 516,w 450,w 324],hints 0x31f70731f7166e46e471670771631f6e431f3246e43246fa7076fb6fa6e46fa3247073246fa31f32632471632632431f3246fa7166fa⟩,
⟨70,3,[w 319,w 317,w 357],hints 0x5e05ea5e07052b82b87055ea5e75e02b85e028f2b828f7065ea5ea7062b82b528f5ea28f28f70528f7065e05e070670570628f5e028f⟩,
⟨71,3,[w 500,w 281,w 375],hints 0x64b65864b7235d95d972365865464b5d964b5d15d95d17246586587245d95d85d16585d15d17235d172464b64b7247237245d164b5d1⟩,
⟨72,3,[w 548,w 387,w 255],hints 0x2177342176b26aa6aa6b273469e2176aa2171fd7341fd73d6aa6aa73d73473d1fd6aa1fd1fd2171fd73d6b26b273d21720d1fd6b21fd⟩,
⟨73,3,[w 411,w 225,w 320],hints 0x5d17345d173a6aa6aa73a73473a5d16aa5d15d27345d26ab6aa6aa6ab7346975d26aa5d26ab73a6ab5d25d15d15d273a5c66ab5d15d1⟩,
⟨74,3,[w 443,w 558,w 312],hints 0x2027072026fc6fb6fb6fc7076e52026fb2021fd7071fd7186fb6fb7187077181fd6fb1fd1fd2021fd7186fc6fc7182022001fd6fc1fd⟩,
⟨75,3,[w 446,w 349,w 161],hints 0x5b87325b873f72c72c73f73273f5b872c5b85b972c5b972f73272f72f72c72f5b97325b972f5b85b85b973f5b95b95b85b972f73f72f⟩,
⟨76,3,[w 468,w 288,w 465],hints 0x62362b62373b3f73f773b62b6266233f76233c73f73c773e62b62b73e3f73f13c762b3c73c773b3c773e62362373e73b73e3c76233c7⟩,
⟨77,3,[w 462,w 231,w 265],hints 0x5b97345b973b6aa6aa73b73473b5b96aa5b95bb7345bb6ac6aa6aa6ac7346985bb6aa5bb6ac73b6ac5bb5b95b95bb73b5b16ac5b95b9⟩,
⟨78,3,[w 216,w 416,w 310],hints 0x5ff6e75ff6f26ca6ca6f26e76f25ff6ca5ff6036ca6036cb6e76cc6cb6ca6cb6036e76036cb5ff6096036f26096035ff6036cb6f26cb⟩,
⟨79,3,[w 351,w 195,w 260],hints 0x63e6ff63e7006996997006ff70063e69963e6466996466a66ff6aa6a66996a66466ff6466a663e64b64670064b64663e6466a67006a6⟩,
⟨80,3,[w 415,w 372,w 164],hints 0x32c73132c71a71871871a73170932c71832c32673132673f71871873f73173f32671832632632c32673f71a71a73f32c32932671a326⟩,
⟨81,3,[w 495,w 484,w 169],hints 0x3c77313c773e71871873e73173e3c77183c73ca7313ca7197187187197317083ca7183ca71973e7193ca3c73c73ca73e3c37193c73c7⟩,
⟨82,3,[w 412,w 563,w 235],hints 0x2a47032a468e68a68a68e7036882a468a2a428f70328f70668a68a70670370628f68a28f28f2a428f70668e68e7062a42a128f68e28f⟩,
⟨83,3,[w 405,w 467,w 277],hints 0x5e07045e07056626627057047055e06625e05e47045e466366266266370465f5e46625e46637056635e45e05e05e47055de6635e05e0⟩,
⟨84,3,[w 408,w 373,w 251],hints 0x5e46be5e46636626626636be6605e46625e45e06be5e06bf6626626bf6be6bf5e06625e05e05e45e06bf6636636bf5e45e25e06635e0⟩,
⟨85,3,[w 402,w 304,w 520],hints 0x33f73633f6c96c66c66c97366c333f6c633f32673632673f6c66c673f73673f3266c632632633f32673f6c96c973f33f33c3266c9326⟩,
⟨86,3,[w 438,w 435,w 168],hints 0x5d15db5d173e5c45c473e5db5da5d15c45d15b95c45b973f5db5db73f5c45c35b95db5b95b973e5b973f5d15d173f73e73f5b95d15b9⟩,
⟨87,3,[w 498,w 333,w 325],hints 0x5e46b55e46636626626636b56615e46625e45e06b55e06b66626626b66b56b65e06625e05e05e45e06b66636636b65e45e35e06635e0⟩,
⟨88,3,[w 425,w 347,w 296],hints 0x64b65064b6a65f65f66a665064c64b5f664b5f15f65f16aa6506506aa5f65f55f16505f15f16a65f16aa64b64b6aa6a66aa5f164b5f1⟩,
⟨89,3,[w 176,w 225,w 169],hints 0x5d17345d173e71871873e73473e5d17185d15d27345d271971871871973470b5d27185d271973e7195d25d15d15d273e5cf7195d15d1⟩,
⟨90,3,[w 420,w 172,w 318],hints 0x5e071c5e071d66266271d71c71d5e06625e05e471c5e466366266266371c65e5e46625e466371d6635e45e05e05e471d5dd6635e05e0⟩,
⟨91,3,[w 439,w 551,w 178],hints 0x6486df6486e26d86d86e26df6e26486d864864a6d864a6db6df6dc6db6d86db64a6df64a6db64864b64a6e264b64a64864a6db6e26db⟩,
⟨92,3,[w 398,w 469,w 528],hints 0x60973760973c6bb6bb73c73773c6096bb60960b73760b6bc6bb6bb6bc7376b960b6bb60b6bc73c6bc60b60960960b73c6016bc609609⟩,
⟨93,3,[w 231,w 190,w 164],hints 0x5bb7345bb71a71871871a73470c5bb7185bb5b97345b973f71871873f73473f5b97185b95b95bb5b973f71a71a73f5bb5ba5b971a5b9⟩,
⟨94,3,[w 517,w 391,w 315],hints 0x6096166096f23503506f261660f6093506093263503266fa6166166fa35034d3266163263266f23266fa6096096fa6f26fa326609326⟩,
⟨95,3,[w 172,w 379,w 532],hints 0x5e471c5e46d46d16d16d471c6d05e46d15e45e071c5e07206d16d172071c7205e06d15e05e05e45e07206d46d47205e45e35e06d45e0⟩
]
def nb3 : Array Node := #[
⟨96,3,[w 363,w 403,w 297],hints 0x6096136096f24844846f261360c6094846094614844616f76136136f748447c4616134614616f24616f76096096f76f26f7461609461⟩,
⟨97,3,[w 547,w 182,w 282],hints 0x5e07265e07276626627277267275e06625e05e47265e466366266266372665d5e46625e46637276635e45e05e05e47275dc6635e05e0⟩,
⟨98,3,[w 311,w 410,w 479],hints 0x60973660973c6c66c673c73673c6096c660960a73660a6c76c66c66c77366c260a6c660a6c773c6c760a60960960a73c6006c7609609⟩,
⟨99,3,[w 458,w 280,w 426],hints 0x61b72661b7286d16d172872672861b6d161b61c72661c6d36d16d16d37266ce61c6d161c6d37286d361c61b61b61c72861a6d361b61b⟩,
⟨100,3,[w 491,w 414,w 261],hints 0x2a47252a468e68a68a68e7256862a468a2a428f72528f72968a68a72972572928f68a28f28f2a428f72968e68e7292a429b28f68e28f⟩,
⟨101,3,[w 476,w 308,w 452],hints 0x62e71c62e71e6d16d171e71c71e62e6d162e62f71c62f6d26d16d16d271c6ce62f6d162f6d271e6d262f62e62e62f71e62c6d262e62e⟩,
⟨102,3,[w 541,w 481,w 244],hints 0x6096156096f23ee3ee6f261560e6093ee6093c73ee3c76f96156156f93ee3e83c76153c73c76f23c76f96096096f96f26f93c76093c7⟩,
⟨103,3,[w 182,w 382,w 559],hints 0x5e47265e46d46d16d16d47266cf5e46d15e45e07265e072a6d16d172a72672a5e06d15e05e05e45e072a6d46d472a5e45e25e06d45e0⟩,
⟨104,3,[w 434,w 441,w 271],hints 0x2a471b2a468e68a68a68e71b6872a468a2a428f71b28f71f68a68a71f71b71f28f68a28f28f2a428f71f68e68e71f2a429e28f68e28f⟩,
⟨105,3,[w 456,w 344,w 168],hints 0x3c740a3c773e36a36a73e40a4053c736a3c732636a32673f40a40a73f36a36732640a32632673e32673f3c73c773f73e73f3263c7326⟩,
⟨106,4,[w 486,w 103,w 111,w 112,w 30],hints 0x3c15ff6483c16425ff64a5ff6483c164a3c13266235ff3263264613c132632232664a5ff6425ff6423c16483c16483243243c7326⟩,
⟨106,4,[w 289,w 103,w 111,w 112,w 30],hints 0x3c15ff6483c13245ff6423243243c16483243c76096093c73c13c73c76093223243c76425ff6425ff6483c16483c164a324326326⟩,
⟨106,4,[w 291,w 103,w 111,w 112,w 30],hints 0x6425ff6485ff3245ff64a32432464a64a3243c76365ff3c73bf3c76483244613243c75ff6425ff6423c13c132464a32464a326326⟩,
⟨106,4,[w 305,w 103,w 111,w 112,w 30],hints 0x3c15ff6423c13245ff64a3243243c164a3243266096093263bf3c13263243263266096425ff6425ff6483c164a32464a3243c7326⟩,
⟨106,4,[w 737,w 103,w 111,w 112,w 30],hints 0x3c16486483c132464a64a3243243c164a3246086096423c16363c16093246233246095ff5ff3c16483c164832464a32464a326326⟩,
⟨106,4,[w 159,w 103,w 111,w 112,w 30],hints 0x3c15ff6483c13245ff64a3243243c164a3246085ff3263263c73c73263243263263c76425ff6483c16483c164a32464a324609326⟩,
⟨106,4,[w 103,w 273,w 111,w 112,w 30],hints 0x3c15ff6423c13245ff6423243243c14aa6425ff6425ff6483c164a3243266096093263263c73c73263243263263c7326461461326⟩,
⟨106,4,[w 103,w 111,w 112,w 1168,w 30],hints 0x6425ff6425ff6425ff6485ff3c13c16425ff64a5ff32432464864a4aa3266096093266093263266093263c73c73263c73263263c7⟩,
⟨106,4,[w 103,w 152,w 111,w 112,w 30],hints 0x3c15ff6483c13245ff4ac3243c16483246425ff6483c16483c164a3243266096093263263c73c73263243263263c7326623623326⟩,
⟨106,4,[w 103,w 111,w 112,w 30,w 992],hints 0x5ff5ff3c16486483c13c16486483c132432464264a4ac6483c164a3c13c73263263c73266096093263263c73c73263c73263263c7⟩,
⟨106,4,[w 103,w 111,w 160,w 112,w 30],hints 0x3c15ff4b06425ff6483c13245ff64a3243243c164a32432464a64a3243266096093263263c73c73263266366363263243263263c7⟩,
⟨106,4,[w 103,w 111,w 112,w 30,w 581],hints 0x5ff5ff3c13c16426484b032464a64a32432464a64a32432464a64a3243263c73c73263266096093263263c73c73263243263263c7⟩,
⟨106,5,[w 103,w 111,w 112,w 30],hints 0x4b03c16423c14b06485ff5ff0756486426480743c15ff3c14ac3246423244ac64a5ff5ff07364a64264a0723245ff3244aa3246483244aa64a3c13c107164a64864a0703243c132406f3265ff32606e6096426094ae6095ff6094ae32664232606d3263c132606c3c76483c74a63c73c13c74a632664832606b3c732432406a32664a3264a83263243264a83c764a3c7⟩,
⟨107,4,[w 782,w 102,w 120,w 31,w 119],hints 0x17969a67d1796aa6aa6a66ea6a61796b01793c169a6ea3c13c16481793c13c73c16a66ea69a6ea69a1796b31796b364664615c15c⟩,
⟨107,4,[w 252,w 102,w 120,w 31,w 119],hints 0x17969a67d1796466ea69a6466b31793d73d715c68218615c15c6f917315c3c764615c69a6ea69a6ea6b31796b31796a66463c115c⟩,
⟨107,4,[w 59,w 102,w 120,w 31,w 119],hints 0x6ea69a6a36a36466aa6a66466a66466466a615c68218615c15c6b317315c3c716415c6ea69a6ea69a1791796466a66466a664815c⟩,
⟨107,4,[w 102,w 120,w 31,w 778,w 119],hints 0x6ea69a6ea69a17969a67d1796b31796466aa6a66466a66466466a66a61793d73d764869a6f964815c15c1796481736466486486a6⟩,
⟨107,4,[w 785,w 102,w 120,w 31,w 119],hints 0x17969a6a31796466aa6a66466a61793d73d768267f69a1796f917967f6466a664667f6ea69a1796b31796b36466a66466a615c15c⟩,
⟨107,4,[w 318,w 102,w 120,w 31,w 119],hints 0x1796b367d1796466a66a66466a61793d73d76826ea15c15c64817315c15c3c716415c69a69a6b31796b31796a66466a664667f15c⟩,
⟨107,4,[w 367,w 102,w 120,w 31,w 119],hints 0x17969a67d1796466ea69a6464e264617915c68218615c15c64817315c15c3c13c115c69a6ea69a6ea6b31796a66463c115c3c115c⟩,
⟨107,4,[w 229,w 102,w 120,w 31,w 119],hints 0x6ea69a6a36a36aa6aa6a66ea4e26b36a615c68218615c15c6483dd15c15c3c716415c6ea69a6ea69a1791796466466f915c6f915c⟩,
⟨107,4,[w 102,w 299,w 120,w 31,w 119],hints 0x1796b367d1796466ea5166b31793d73d769a69a6b31796b31796a664615c68218615c15c64817315c15c3c716415c15c73e73e15c⟩
]
def nb4 : Array Node := #[
⟨107,4,[w 102,w 120,w 31,w 119,w 787],hints 0x6ea69a1796b36b317917969a6a317964664669a6a65166a61796b017915c3c13c115c15c67f67f15c15c64817315c15c3c13c115c⟩,
⟨107,4,[w 189,w 102,w 120,w 31,w 119],hints 0x50e6b369a6466aa6a66466a66466466a615c68218615c15c64864815c15c3c716415c6ea69a1791796466a66466a664815c64815c⟩,
⟨107,4,[w 234,w 102,w 120,w 31,w 119],hints 0x50e6ea1796466a66a66466a61793d73d715c67f67f15c15c64817315c15c3c716415c69a69a6b31796a66466a664667f15c67f15c⟩,
⟨107,5,[w 102,w 120,w 31,w 119],hints 0x821796ea1790816b369a69a50e6b36ea67d50e17969a17951664669a6465166a66ea6aa0806a669a6a607f6466ea64607e6a66b36a607d6461791794e26466b33d74e26a61793d707c15c6ea15c07b67f69a68255867f6ea18655815c69a15c4ca15c17915c4ca6486b364807a64817917307915c6b315c07815c64615c0773c16a63c75103c164616451015c6a615c⟩,
⟨108,4,[w 907,w 61,w 64,w 29,w 117],hints 0xe369a66d0e36aa6aa6a66ea6a60e36b10e332469a6ea32432464a0e33243263246a66ea69a6ea69a0e36b40e36b46466460c40c4⟩,
⟨108,4,[w 307,w 61,w 64,w 29,w 117],hints 0xe369a66d0e36466ea69a6466b40e33393390c46710f00c40c46fa0e00c43266460c469a6ea69a6ea6b40e36b40e36a66463240c4⟩,
⟨108,4,[w 59,w 61,w 64,w 29,w 117],hints 0x6ea69a6a46a46466aa6a66466a66466466a60c46710f00c40c46b40e00c43260cf0c46ea69a6ea69a0e30e36466a66466a664a0c4⟩,
⟨108,4,[w 61,w 64,w 29,w 860,w 117],hints 0x6ea69a6ea69a0e369a66d0e36b40e36466aa6a66466a66466466a66a60e333933964a69a6fa64a0c40c40e364a0e064664a64a6a6⟩,
⟨108,4,[w 788,w 61,w 64,w 29,w 117],hints 0xe369a6a40e36466aa6a66466a60e333933967167069a0e36fa0e36706466a66466706ea69a0e36b40e36b46466a66466a60c40c4⟩,
⟨108,4,[w 282,w 61,w 64,w 29,w 117],hints 0xe36b466d0e36466a66a66466a60e33393396716ea0c40c464a0e00c40c43260cf0c469a69a6b40e36b40e36a66466a66466700c4⟩,
⟨108,4,[w 457,w 61,w 64,w 29,w 117],hints 0xe369a66d0e36466ea69a6464e06460e30c46710f00c40c464a0e00c40c43243240c469a6ea69a6ea6b40e36a66463240c43240c4⟩,
⟨108,4,[w 207,w 61,w 64,w 29,w 117],hints 0x6ea69a6a46a46aa6aa6a66ea4e06b46a60c46710f00c40c464a3420c40c43260cf0c46ea69a6ea69a0e30e36466466fa0c46fa0c4⟩,
⟨108,4,[w 61,w 293,w 64,w 29,w 117],hints 0xe36b466d0e36466ea5226b40e333933969a69a6b40e36b40e36a66460c46710f00c40c464a0e00c40c43260cf0c40c473f73f0c4⟩,
⟨108,4,[w 61,w 64,w 29,w 117,w 780],hints 0x6ea69a0e36b46b40e30e369a6a40e364664669a6a65226a60e36b10e30c43243240c40c46706700c40c464a0e00c40c43243240c4⟩,
⟨108,4,[w 186,w 61,w 64,w 29,w 117],hints 0x4ec6b469a6466aa6a66466a66466466a60c46710f00c40c464a64a0c40c43260cf0c46ea69a0e30e36466a66466a664a0c464a0c4⟩,
⟨108,4,[w 323,w 61,w 64,w 29,w 117],hints 0x4ec6ea0e36466a66a66466a60e33393390c46706700c40c464a0e00c40c43260cf0c469a69a6b40e36a66466a66466700c46700c4⟩,
⟨108,5,[w 61,w 64,w 29,w 117],hints 0x8f0e36ea0e308e6b469a69a4ec6b46ea66d4ec0e369a0e352264669a6465226a66ea6aa08d6a669a6a608c6466ea64608b6a66b46a608a6460e30e34e06466b43394e06a60e33390890c46ea0c408867069a6715666706ea0f05660c469a0c44ca0c40e30c44ca64a6b464a08764a0e30e00860c46b40c40850c46460c40843246a632652c3246460cf52c0c46a60c4⟩,
⟨109,4,[w 124,w 101,w 50,w 116,w 68],hints 0x5ff69a6f25ff69a6ea69a6eb5ff6f25ff6f31fd69522c1fd1fd5f12171fd1fd6fc20069a6ea69a6ea5ff6f25ff6f22022026091fd⟩,
⟨109,4,[w 101,w 50,w 792,w 116,w 68],hints 0x5ff69a6f25ff69a6ea69a6ea5ff6f25ff6f22026ea6912022026f25ed2026fc2026096aa6aa6095ff6096096aa1fd1fd202609200⟩,
⟨109,4,[w 793,w 101,w 50,w 116,w 68],hints 0x6fb69a6f269a2026ea6912022026f26f32025f16ea69a5f15f05f16f22026092025f169a6ea69a6ea5ff5ff2026fc2026fc1fd1fd⟩,
⟨109,4,[w 317,w 101,w 50,w 116,w 68],hints 0x5ff69a6ea5ff2026ea6912022026fc5ed2021fd69522c1fd5f05ff1fd1fd6aa2001fd6ea69a6ea69a6f25ff6fc2026fc2025f11fd⟩,
⟨109,4,[w 660,w 101,w 50,w 116,w 68],hints 0x5ff6fb6f25ff2026ea6eb2022026f25ed2026946956ea5ff6f25ff6952026aa20269569a69a5ff6f25ff6f22026fc2026fc1fd1fd⟩,
⟨109,4,[w 235,w 101,w 50,w 116,w 68],hints 0x5ff69a6f25ff2026fc6912022026f25ed20269469a1fd1fd5f12171fd1fd6092001fd6ea69a6f25ff6f25ff6fc2026fc2026951fd⟩,
⟨109,4,[w 460,w 101,w 50,w 116,w 68],hints 0x6fb69a6f269a69a6ea69a6eb4de6fc6f21fd69522c1fd1fd5f12171fd1fd6095f21fd69a6ea69a6ea5ff5ff2022026aa1fd6aa1fd⟩,
⟨109,4,[w 206,w 101,w 50,w 116,w 68],hints 0x5ff69a6ea5ff2026ea6912024de5ff2021fd69522c1fd1fd5f15f11fd1fd6092001fd6ea69a6ea69a6f25ff6fc2025f11fd5f11fd⟩,
⟨109,4,[w 973,w 101,w 50,w 116,w 68],hints 0x5ff6fb6f25ff51a6fc6ea5ff6f25ff6f31fd69522c1fd1fd5f12171fd1fd6096091fd69a69a5ff6f25ff6f22022026091fd6091fd⟩,
⟨109,4,[w 321,w 101,w 50,w 116,w 68],hints 0x5ff69a6f25ff51a69a2022026f25ed2021fd6956951fd1fd5f12171fd1fd6092001fd6ea69a6f25ff6f25ff6fc2026951fd6951fd⟩,
⟨109,4,[w 101,w 50,w 312,w 116,w 68],hints 0x5ff69a5386ea69a6f25ff2026fc6912022026fc5ed2022026fc6fc2021fd69522c1fd1fd5f12171fd1fd7187181fd1fd6092001fd⟩,
⟨109,4,[w 101,w 50,w 116,w 68,w 648],hints 0x69a69a5ff5ff6ea6f25382026fc6fc2022026ea6eb2022026f26f32021fd5f15f11fd1fd6956951fd1fd5f15f11fd1fd6092001fd⟩,
⟨109,5,[w 101,w 50,w 116,w 68],hints 0x5385ff6ea5ff5386f269a69a09c6f26ea6f209b5ff69a5ff09a20269a2020996fc6ea6ea51a6fc69a69151a2026ea2020982025ff2020976fc6f26f24de6fc5ff5ed4de2026f22020961fd69a1fd0956956ea69554869569a22c5481fd6ea1fd0941fd5ff1fd0935f16f25f15305f15ff2175301fd6f21fd4c61fd2021fd4c66096fc6090926092022000911fd6fc1fd⟩,
⟨110,4,[w 285,w 98,w 78,w 27,w 110],hints 0x5eb69a5f65eb6466ea69a64664b5eb6465eb5f16ea69a5f15f05f15f163e5f16464d269a6ea69a6ea65a5eb65a5eb6a66466aa5f1⟩,
⟨110,4,[w 98,w 78,w 797,w 27,w 110],hints 0x5eb69a5f65eb69a6ea69a6ea5eb6ee5eb6ee69a6a66a66ea63e5eb5ed5ed64664669a6aa6aa6ea5eb63e5eb63f5f15f16a66aa4d2⟩
]
def nb5 : Array Node := #[
⟨110,4,[w 284,w 98,w 78,w 27,w 110],hints 0x63e69a65063e6466a66a664664b64b6466a65f16ea69a5f15f05f163e5f16466a65f169a6ea69a6ea5eb5eb6a66466a66466aa5f1⟩,
⟨110,4,[w 59,w 98,w 78,w 27,w 110],hints 0x5eb69a5f65eb6466a66a664665a5eb5ed5ed69a6aa6aa6ea5f05eb6aa6a66466aa6466ea69a6ea69a63e5eb6466a66466a65f15f1⟩,
⟨110,4,[w 260,w 98,w 78,w 27,w 110],hints 0x5eb6fb6505eb6466a66a664664b5eb5ed5ed5f16ea5425f05f15f163f5f16466a65f169a69a7005eb7005eb6a66466a66466aa5f1⟩,
⟨110,4,[w 98,w 78,w 27,w 110,w 762],hints 0x6ea69a63e5eb5eb63e5eb69a5f65eb6466a66a66466466a66a664664b5eb5ed5ed5f15f169a6aa5425eb63e5eb63e6a66466aa646⟩,
⟨110,4,[w 460,w 98,w 78,w 27,w 110],hints 0x5eb69a5f65eb6466ea69a64664b6465eb5f16aa6aa5f15f05f15f16aa5f16466aa5f169a6ea69a6ea63e5eb6a66466aa5f16aa5f1⟩,
⟨110,4,[w 206,w 98,w 78,w 27,w 110],hints 0x63e69a65063e69a6a66a66ea64b63e6a65f16aa6aa5f165a5f15f163f5f16aa6aa5f16ea69a6ea69a5eb5eb6466465f16aa5f16aa⟩,
⟨110,4,[w 98,w 245,w 78,w 27,w 110],hints 0x5eb6fb5f65eb6466ea4fe64b5eb5ed5ed69a69a7395eb7395eb6a66465f16aa6aa5f15f05f15f163f5f16466aa5f15f16aa6aa5f1⟩,
⟨110,4,[w 98,w 78,w 27,w 110,w 909],hints 0x6ea69a5eb63e63e5eb5eb69a6505eb64664669a6a64fe63e5eb63e5eb5f16aa6aa5f15f16aa6aa5f15f05f15f163f5f16aa6aa5f1⟩,
⟨110,4,[w 162,w 98,w 78,w 27,w 110],hints 0x6fb6ee69a6466a66a66466a66466466a65f16aa6aa5f16aa5f15f16aa5f16466aa5f16ea69a5eb5eb6466a66466a65f16aa5f16aa⟩,
⟨110,4,[w 296,w 98,w 78,w 27,w 110],hints 0x6fb6ea5eb6466a66a664664b5eb5ed5ed5f16aa6aa5f15f05f15f163f5f16466aa5f169a69a6ee5eb6a66466a66466aa5f16aa5f1⟩,
⟨110,5,[w 98,w 78,w 27,w 110],hints 0xa95eb6ea5eb0a86ee69a69a5546ee6ea5f65545eb69a5eb4fe64669a6464fe6a66ea6a60a76a669a6a60a66466ea6460a56a663e64b0a46465eb5eb4de64663e5ed4de6a65eb5ed5425f169a5f15426aa6ea6aa0a36aa69a6aa0a25f16ea5f10a16aa5eb5f00a05f163e5f14ca5f15eb5f14ca6aa63e63f4d25f16a65f14d26aa64664609f6aa6a66aa09e5f16465f1⟩,
⟨111,4,[w 714,w 118,w 66,w 74,w 30],hints 0x5ce6046485ce64660464a6046485ce64a5ce5b96236045b95b95f15ce5b95b75b964a6046466046465ce6485ce6485b85b85d15b9⟩,
⟨111,4,[w 189,w 118,w 66,w 74,w 30],hints 0x5ce6046485ce5b86046465b85b85ce6485b85d16096095d15ce5d15d16095b75b85d16466046466046485ce6485ce64a5b85b95b9⟩,
⟨111,4,[w 767,w 118,w 66,w 74,w 30],hints 0x6466046486045b860464a5b85b864a64a5b85d16366045d15cd5d16485b85f15b85d16046466046465ce5ce5b864a5b864a5b95b9⟩,
⟨111,4,[w 186,w 118,w 66,w 74,w 30],hints 0x5ce6046465ce5b860464a5b85b85ce64a5b85b96096095b95cd5ce5b95b85b95b96096466046466046485ce64a5b864a5b85d15b9⟩,
⟨111,4,[w 338,w 118,w 66,w 74,w 30],hints 0x5ce6486485ce5b864a64a5b85b85ce64a5b86036096465ce6365ce6095b86235b86096046045ce6485ce6485b864a5b864a5b95b9⟩,
⟨111,4,[w 159,w 118,w 66,w 74,w 30],hints 0x5ce6046485ce5b860464a5b85b85ce64a5b86036045b95b95d15d15b95b85b95b95d16466046485ce6485ce64a5b864a5b86095b9⟩,
⟨111,4,[w 118,w 162,w 66,w 74,w 30],hints 0x5ce6046465ce5b86046465b85b85ce4b86466046466046485ce64a5b85b96096095b95b95d15d15b95b85b95b95d15b95f15f15b9⟩,
⟨111,4,[w 118,w 66,w 74,w 639,w 30],hints 0x6466046466046466046486045ce5ce64660464a6045b85b864864a4b85b96096095b96095b95b96095b95d15d15b95d15b95b95d1⟩,
⟨111,4,[w 118,w 152,w 66,w 74,w 30],hints 0x5ce6046485ce5b86044e65b85ce6485b86466046485ce6485ce64a5b85b96096095b95b95d15d15b95b85b95b95d15b96236235b9⟩,
⟨111,4,[w 118,w 66,w 74,w 30,w 772],hints 0x6046045ce6486485ce5ce6486485ce5b85b864664a4e66485ce64a5ce5d15b95b95d15b96096095b95b95d15d15b95d15b95b95d1⟩,
⟨111,4,[w 118,w 66,w 160,w 74,w 30],hints 0x5ce6044e86466046485ce5b860464a5b85b85ce64a5b85b864a64a5b85b96096095b95b95d15d15b95b96366365b95b85b95b95d1⟩,
⟨111,4,[w 118,w 66,w 74,w 30,w 940],hints 0x6046045ce5ce6466484e85b864a64a5b85b864a64a5b85b864a64a5b85b95d15d15b95b96096095b95b95d15d15b95b85b95b95d1⟩,
⟨111,5,[w 118,w 66,w 74,w 30],hints 0x4e85ce6465ce4e86486046040b66486466480b55ce6045ce4e65b86465b84e664a6046040b464a64664a0b35b86045b84b85b86485b84b864a5ce5ce0b264a64864a0b15b85ce5b80b05b96045b90af6096466094f26096046094f25b96465b90ae5b95ce5b90ad5d16485d14ba5d15ce5d14ba5b96485b90ac5d15b85b80ab5b964a5b94bc5b95b85b94bc5d164a5d1⟩,
⟨112,4,[w 181,w 122,w 35,w 121,w 73],hints 0x5ff69a6f25ff6066aa6a86066096096066a832469a6ea3243245ff6f23243263246066ea69a6ea69a6f25ff6f25ff31f31f6fa324⟩,
⟨112,4,[w 124,w 122,w 35,w 121,w 73],hints 0x5ff69a6f25ff31f6ba35031f31f62133931f6ea69a6fa69a6f25ff6fa5ff32631f6fa69a6ea69a6ea5ff6f25ff6f260631f324324⟩,
⟨112,4,[w 295,w 122,w 35,w 121,w 73],hints 0x5ff69a6ea5ff31f6aa35031f31f60960631f32469a6ea3243245ff4d83263263246066ea69a6ea69a6f25ff62131f62131f6fa324⟩,
⟨112,4,[w 122,w 35,w 121,w 774,w 73],hints 0x6ea69a6ea69a6ea69a6f269a5ff5ff31f6aa35031f6a831f31f6a831f60633931f6ea69a6fa69a3243246f26fa4d831f60631f607⟩,
⟨112,4,[w 240,w 122,w 35,w 121,w 73],hints 0x5ff69a6f25ff31f6aa6a831f31f60933931f32469a4fa3245ff6f23243263263246076ea69a6f25ff6f25ff6ba31f6ba31f6fa324⟩,
⟨112,4,[w 122,w 35,w 121,w 73,w 776],hints 0x69a69a5ff6f26f25ff5ff6f26f25ff60631f31f60631f6a835031f31f60933931f3243246ea6fa4fa6f25ff6fa5ff31f60631f606⟩,
⟨112,4,[w 457,w 122,w 35,w 121,w 73],hints 0x6ea69a6f269a6066ea69a6066096066f232469a6fa3243246fa6fa32462132432460769a6ea69a6ea5ff5ff31f31f3246fa3246fa⟩,
⟨112,4,[w 207,w 122,w 35,w 121,w 73],hints 0x5ff69a6ea5ff31f6aa35031f6095ff31f32469a6fa3243245ff6fa3243263263246a96ea69a6ea69a6f25ff60631f6fa3246fa324⟩
]
def nb6 : Array Node := #[
⟨112,4,[w 291,w 122,w 35,w 121,w 73],hints 0x5ff6f26f25ff6aa6a86ea5ff6f25ff6a83246fa6fa3243245ff6fa3246ba3243246a969a69a5ff6f25ff6f231f31f3246fa3246fa⟩,
⟨112,4,[w 315,w 122,w 35,w 121,w 73],hints 0x5ff69a6f25ff6aa69a31f31f60933931f32469a6fa3243245ff6fa3243263263246076ea69a6f25ff6f25ff6a831f6fa3246fa324⟩,
⟨112,4,[w 122,w 35,w 324,w 121,w 73],hints 0x5ff69a52e6ea69a6f25ff31f6aa35031f31f60933931f31f71671631f32469a6fa3243245ff6fa3243246fa6fa324326326324607⟩,
⟨112,4,[w 122,w 35,w 121,w 73,w 777],hints 0x69a69a5ff5ff6ea6f252e31f60660631f31f6a86a831f31f60660631f3246fa6fa3243246fa6fa3243246fa6fa324326326324607⟩,
⟨112,5,[w 122,w 35,w 121,w 73],hints 0x52e5ff6ea5ff52e6f269a69a0c66f26ea6f20c55ff69a5ff0c331f69a31f0c16a86ea6aa5606a869a35056031f6ea31f0bf31f5ff31f0be6066f26094e06065ff3394e031f6f231f4fa3246ea3244fa6fa69a69a0bd6fa6ea6fa0bc32469a3244d83246f23244d86fa5ff5ff0bb6fa6f26fa0ba3245ff3240b96fa31f3260b83246063264c632431f3244c66fa606607⟩,
⟨113,4,[w 1099,w 52,w 84,w 54,w 109],hints 0x21769a6922176aa6aa6a66ea6a62176ae21745a69a6ea45a45a64721745a46145a6a66ea69a6ea69a2176b22176b26466461fd1fd⟩,
⟨113,4,[w 319,w 52,w 84,w 54,w 109],hints 0x21769a6922176466ea69a6466b221746e46e1fd6952241fd1fd6f720d1fd4616461fd69a6ea69a6ea6b22176b22176a664645a1fd⟩,
⟨113,4,[w 59,w 52,w 84,w 54,w 109],hints 0x6ea69a6a26a26466aa6a66466a66466466a61fd6952241fd1fd6b220d1fd4612021fd6ea69a6ea69a2172176466a66466a66471fd⟩,
⟨113,4,[w 52,w 84,w 54,w 790,w 109],hints 0x6ea69a6ea69a21769a6922176b22176466aa6a66466a66466466a66a621746e46e64769a6f76471fd1fd21764720d6466476476a6⟩,
⟨113,4,[w 820,w 52,w 84,w 54,w 109],hints 0x21769a6a22176466aa6a66466a621746e46e69569369a2176f72176936466a66466936ea69a2176b22176b26466a66466a61fd1fd⟩,
⟨113,4,[w 277,w 52,w 84,w 54,w 109],hints 0x2176b26922176466a66a66466a621746e46e6956ea1fd1fd64720d1fd1fd4612021fd69a69a6b22176b22176a66466a66466931fd⟩,
⟨113,4,[w 361,w 52,w 84,w 54,w 109],hints 0x21769a6922176466ea69a6464da6462171fd6952241fd1fd64720d1fd1fd45a45a1fd69a6ea69a6ea6b22176a664645a1fd45a1fd⟩,
⟨113,4,[w 218,w 52,w 84,w 54,w 109],hints 0x6ea69a6a26a26aa6aa6a66ea4da6b26a61fd6952241fd1fd6474711fd1fd4612021fd6ea69a6ea69a2172176466466f71fd6f71fd⟩,
⟨113,4,[w 52,w 255,w 84,w 54,w 109],hints 0x2176b26922176466ea5346b221746e46e69a69a6b22176b22176a66461fd6952241fd1fd64720d1fd1fd4612021fd1fd73d73d1fd⟩,
⟨113,4,[w 52,w 84,w 54,w 109,w 914],hints 0x6ea69a2176b26b221721769a6a221764664669a6a65346a62176ae2171fd45a45a1fd1fd6936931fd1fd64720d1fd1fd45a45a1fd⟩,
⟨113,4,[w 821,w 52,w 84,w 54,w 109],hints 0x5126b269a6466aa6a66466a66466466a61fd6952241fd1fd6476471fd1fd4612021fd6ea69a2172176466a66466a66471fd6471fd⟩,
⟨113,4,[w 302,w 52,w 84,w 54,w 109],hints 0x5126ea2176466a66a66466a621746e46e1fd6936931fd1fd64720d1fd1fd4612021fd69a69a6b22176a66466a66466931fd6931fd⟩,
⟨113,5,[w 52,w 84,w 54,w 109],hints 0xda2176ea2170d86b269a69a5126b26ea69251221769a21753464669a6465346a66ea6aa0d76a669a6a60d56466ea6460d46a66b26a60d36462172174da6466b246e4da6a621746e0d21fd6ea1fd0d069369a69554a6936ea22454a1fd69a1fd4ca1fd2171fd4ca6476b26470ce64721720d0cc1fd6b21fd0cb1fd6461fd0c945a6a646153045a6462025301fd6a61fd⟩,
⟨114,4,[w 181,w 86,w 36,w 88,w 89],hints 0x5ff69a6f25ff6056aa6a76056096096056a73c169a6ea3c13c15ff6f23c13c73c16056ea69a6ea69a6f25ff6f25ff3bc3bc6f93c1⟩,
⟨114,4,[w 124,w 86,w 36,w 88,w 89],hints 0x5ff69a6f25ff3bc6c43ee3bc3bc6343d73bc6ea69a6f969a6f25ff6f95ff3c73bc6f969a6ea69a6ea5ff6f25ff6f26053bc3c13c1⟩,
⟨114,4,[w 264,w 86,w 36,w 88,w 89],hints 0x5ff69a6ea5ff3bc6aa3ee3bc3bc6096053bc3c169a6ea3c13c15ff4d63c73c73c16056ea69a6ea69a6f25ff6343bc6343bc6f93c1⟩,
⟨114,4,[w 86,w 36,w 88,w 823,w 89],hints 0x6ea69a6ea69a6ea69a6f269a5ff5ff3bc6aa3ee3bc6a73bc3bc6a73bc6053d73bc6ea69a6f969a3c13c16f26f94d63bc6053bc607⟩,
⟨114,4,[w 270,w 86,w 36,w 88,w 89],hints 0x5ff69a6f25ff3bc6aa6a73bc3bc6093d73bc3c169a4ee3c15ff6f23c13c73c73c16076ea69a6f25ff6f25ff6c43bc6c43bc6f93c1⟩,
⟨114,4,[w 86,w 36,w 88,w 89,w 824],hints 0x69a69a5ff6f26f25ff5ff6f26f25ff6053bc3bc6053bc6a73ee3bc3bc6093d73bc3c13c16ea6f94ee6f25ff6f95ff3bc6053bc605⟩,
⟨114,4,[w 367,w 86,w 36,w 88,w 89],hints 0x6ea69a6f269a6056ea69a6056096056f23c169a6f93c13c16f96f93c16343c13c160769a6ea69a6ea5ff5ff3bc3bc3c16f93c16f9⟩,
⟨114,4,[w 229,w 86,w 36,w 88,w 89],hints 0x5ff69a6ea5ff3bc6aa3ee3bc6095ff3bc3c169a6f93c13c15ff6f93c13c73c73c16a96ea69a6ea69a6f25ff6053bc6f93c16f93c1⟩,
⟨114,4,[w 486,w 86,w 36,w 88,w 89],hints 0x5ff6f26f25ff6aa6a76ea5ff6f25ff6a73c16f96f93c13c15ff6f93c16c43c13c16a969a69a5ff6f25ff6f23bc3bc3c16f93c16f9⟩,
⟨114,4,[w 244,w 86,w 36,w 88,w 89],hints 0x5ff69a6f25ff6aa69a3bc3bc6093d73bc3c169a6f93c13c15ff6f93c13c73c73c16076ea69a6f25ff6f25ff6a73bc6f93c16f93c1⟩,
⟨114,4,[w 86,w 36,w 287,w 88,w 89],hints 0x5ff69a5246ea69a6f25ff3bc6aa3ee3bc3bc6093d73bc3bc7157153bc3c169a6f93c13c15ff6f93c13c16f96f93c13c73c73c1607⟩,
⟨114,4,[w 86,w 36,w 88,w 89,w 622],hints 0x69a69a5ff5ff6ea6f25243bc6056053bc3bc6a76a73bc3bc6056053bc3c16f96f93c13c16f96f93c13c16f96f93c13c73c73c1607⟩,
⟨114,5,[w 86,w 36,w 88,w 89],hints 0x5245ff6ea5ff5246f269a69a0eb6f26ea6f20ea5ff69a5ff0e93bc69a3bc0e86a76ea6aa5706a769a3ee5703bc6ea3bc0e73bc5ff3bc0e66056f26094e26055ff3d74e23bc6f23bc4ee3c16ea3c14ee6f969a69a0e56f96ea6f90e43c169a3c14d63c16f23c14d66f95ff5ff0e26f96f26f90e13c15ff3c10df6f93bc3c70de3c16053c74c63c13bc3c14c66f9605607⟩,
⟨115,4,[w 925,w 56,w 71,w 45,w 114],hints 0x5b969a5bf5b96aa6aa6a66ea6235b95b45b96ea69a69c69c6415b961f5b94d86ac6a66ea69a6ea69a6f15b96f15b96466465bb5bb⟩
]
def nb7 : Array Node := #[
⟨115,4,[w 262,w 56,w 71,w 45,w 114],hints 0x5b969a5bf5b96466ea69a64661e5b961e5b95bb69a6d75bb6415b95b15b94d86465bb69a6ea69a6ea61e5b961e5b96a66466ac5bb⟩,
⟨115,4,[w 59,w 56,w 71,w 45,w 114],hints 0x5b969a5bf5b96466aa6a66466235b95b45b96ea69a69c69c6ac5b95b16466a66466a86ea69a6ea69a6415b96466a66466a65bb5bb⟩,
⟨115,4,[w 56,w 71,w 45,w 768,w 114],hints 0x6ea69a6ea69a64169a6526415b95b96466aa6a66466a66466466a66416466466a65bb69a6d75bb6ac5bb6415bb5b15bb6a66215bb⟩,
⟨115,4,[w 775,w 56,w 71,w 45,w 114],hints 0x5b969a5bf5b96466aa6a66466235b95b45b94f66ac69a6415b96415b96466a66466a86ea69a6415b96415b96466a66466a65bb5bb⟩,
⟨115,4,[w 279,w 56,w 71,w 45,w 114],hints 0x5b96d96525b96466a66a66466235b95b45b94f66ea5bb6415b95b15b95bb6a66215bb69a69a6d95b96d95b96a66466a66466ac5bb⟩,
⟨115,4,[w 343,w 56,w 71,w 45,w 114],hints 0x5b969a5bf5b96466ea69a6466236465b95bb69a69c5bb6ac5b95b15b95bb6ac6215bb69a6ea69a6ea61e5b96a66466ac5bb6ac5bb⟩,
⟨115,4,[w 223,w 56,w 71,w 45,w 114],hints 0x61e69a65261e6aa6aa6a66ea62361e6a65bb69a69c5bb6415bb5bb61f5bb6a66a85bb6ea69a6ea69a5b95b96466465bb6ac5bb6ac⟩,
⟨115,4,[w 56,w 265,w 71,w 45,w 114],hints 0x5b96dc5bf5b96466ea53e6235b95b45b969a69a73b5b973b5b96a66465bb6ac6ac5bb6415b95b15b95bb6ac6215bb5bb6ac6ac5bb⟩,
⟨115,4,[w 56,w 71,w 45,w 114,w 827],hints 0x6ea69a5b961e61e5b95b969a6525b964664669a6a653e61e5b961e5b95bb6ac6ac5bb5bb69a69c5bb6415b95b15b95bb6a66a85bb⟩,
⟨115,4,[w 242,w 56,w 71,w 45,w 114],hints 0x6dc6d969a6466aa6a66466a66466466a65bb69a69c5bb6ac5bb5bb6ac5bb6a66215bb6ea69a5b95b96466a66466a65bb6ac5bb6ac⟩,
⟨115,4,[w 251,w 56,w 71,w 45,w 114],hints 0x6dc6ea5b96466a66a66466235b95b45b95bb6ac6ac5bb6415b95b15b95bb6a66215bb69a69a6d95b96a66466a66466ac5bb6ac5bb⟩,
⟨115,5,[w 56,w 71,w 45,w 114],hints 0xfc5b96ea5b90fb6d969a69a54c6d96ea5bf54c5b969a5b953e64669a64653e6a66ea6aa0fa6a669a6a60f96466ea6460f86a661e6230f66465b95b94dc64661e5b44dc6a65b95b90f55bb6ea5bb0f46ac69a69a4f66ac6ea69c4f65bb69a5bb4ca6ac6416414ca5bb5b95b90f35bb6415b10f16ac5b95b90ef5bb6465bb0ed6ac6a66a64d86ac6466214d85bb6a65bb⟩,
⟨116,4,[w 613,w 58,w 93,w 44,w 94],hints 0x5d169a5d65d16aa6aa6a66ea6365d15ca5d16ea69a69b69b6405d16325d14d66ab6a66ea69a6ea69a6f05d16f05d16466465d25d2⟩,
⟨116,4,[w 243,w 58,w 93,w 44,w 94],hints 0x5d169a5d65d16466ea69a6466315d16315d15d269a6de5d26405d15c65d14d66465d269a6ea69a6ea6315d16315d16a66466ab5d2⟩,
⟨116,4,[w 59,w 58,w 93,w 44,w 94],hints 0x5d169a5d65d16466aa6a66466365d15ca5d16ea69a69b69b6ab5d15c66466a66466a76ea69a6ea69a6405d16466a66466a65d25d2⟩,
⟨116,4,[w 58,w 93,w 44,w 829,w 94],hints 0x6ea69a6ea69a64069a6516405d15d16466aa6a66466a66466466a66406466466a65d269a6de5d26ab5d26405d25c65d26a66345d2⟩,
⟨116,4,[w 830,w 58,w 93,w 44,w 94],hints 0x5d169a5d65d16466aa6a66466365d15ca5d152a6ab69a6405d16405d16466a66466a76ea69a6405d16405d16466a66466a65d25d2⟩,
⟨116,4,[w 306,w 58,w 93,w 44,w 94],hints 0x5d16e06515d16466a66a66466365d15ca5d152a6ea5d26405d15c65d15d26a66345d269a69a6e05d16e05d16a66466a66466ab5d2⟩,
⟨116,4,[w 345,w 58,w 93,w 44,w 94],hints 0x5d169a5d65d16466ea69a6466366465d15d269a69b5d26ab5d15c65d15d26ab6345d269a6ea69a6ea6315d16a66466ab5d26ab5d2⟩,
⟨116,4,[w 200,w 58,w 93,w 44,w 94],hints 0x63169a6516316aa6aa6a66ea6366316a65d269a69b5d26405d25d26325d26a66a75d26ea69a6ea69a5d15d16466465d26ab5d26ab⟩,
⟨116,4,[w 58,w 320,w 93,w 44,w 94],hints 0x5d16e35d65d16466ea5366365d15ca5d169a69a73a5d173a5d16a66465d26ab6ab5d26405d15c65d15d26ab6345d25d26ab6ab5d2⟩,
⟨116,4,[w 58,w 93,w 44,w 94,w 941],hints 0x6ea69a5d16316315d15d169a6515d164664669a6a65366315d16315d15d26ab6ab5d25d269a69b5d26405d15c65d15d26a66a75d2⟩,
⟨116,4,[w 247,w 58,w 93,w 44,w 94],hints 0x6e36e069a6466aa6a66466a66466466a65d269a69b5d26ab5d25d26ab5d26a66345d26ea69a5d15d16466a66466a65d26ab5d26ab⟩,
⟨116,4,[w 325,w 58,w 93,w 44,w 94],hints 0x6e36ea5d16466a66a66466365d15ca5d15d26ab6ab5d26405d15c65d15d26a66345d269a69a6e05d16a66466a66466ab5d26ab5d2⟩,
⟨116,5,[w 58,w 93,w 44,w 94],hints 0x10b5d16ea5d110a6e069a69a5526e06ea5d65525d169a5d153664669a6465366a66ea6aa1096a669a6a61086466ea6461076a66316361066465d15d14e46466315ca4e46a65d15d11045d26ea5d21026ab69a69a52a6ab6ea69b52a5d269a5d24ca6ab6406404ca5d25d15d11015d26405c61006ab5d15d10ff5d26465d20fe6ab6a66a64d66ab6466344d65d26a65d2⟩,
⟨117,4,[w 181,w 113,w 55,w 95,w 65],hints 0x2a42b868e2a428f5ea2b228f28f68e29e28f61b2b82fe61b6b62a42ed2ed2db61b28f5ea2b85ea2b868e2a468e2a471f28f1b01b0⟩,
⟨117,4,[w 124,w 113,w 55,w 95,w 65],hints 0x2a42b868e2a42b85ea2b861d2a468e2a46b71b068a1d41b01b05e01c21b02db71f1b02b85ea2b85ea2a468e2a468e28f28f61b1b0⟩,
⟨117,4,[w 283,w 113,w 55,w 95,w 65],hints 0x2a42b85ea2a428f5ea2b228f28f71f29e28f1b068a1d41b01b02a41c21b028f68b1b05ea2b85ea2b868e2a471f28f71f28f5e01b0⟩,
⟨117,4,[w 113,w 55,w 95,w 831,w 65],hints 0x5ea2b85ea2b85ea2b868e2b82a42a428f5ea2b228f28f71f71f28f28f68e6b728f5e02b85e95e01b01b068e5e01c25e028f5e128f⟩,
⟨117,4,[w 271,w 113,w 55,w 95,w 65],hints 0x2a42b868e2a428f71f2b228f28f68e29e28f1b02b81d41b05e01c21b01b028f5e11b05ea2b868e2a468e2a471f28f71f28f68a1b0⟩,
⟨117,4,[w 113,w 55,w 95,w 65,w 651],hints 0x2b82b82a468e68e2a42a468e68e2a428f71f71f28f28f5ea61d28f28f68e29e28f1b01b05ea68a1d468a2a468d2a468a28f68b28f⟩,
⟨117,4,[w 345,w 113,w 55,w 95,w 65],hints 0x5ea2b868e2b82b85ea2b861d4e471f68e1b068a1d41b01b05e01c21b01b061b5e11b02b85ea2b85ea2a42a428f28f6b61b06b61b0⟩
]
def nb8 : Array Node := #[
⟨117,4,[w 200,w 113,w 55,w 95,w 65],hints 0x2a42b85ea2a428f5ea2b228f4e42a428f1b068a1d41b01b05e05e01b01b028f61b1b05ea2b85ea2b868e2a471f28f5e01b05e01b0⟩,
⟨117,4,[w 834,w 113,w 55,w 95,w 65],hints 0x2a468e68e2a44f471f5ea2a468e2a46b71b068a1d41b01b05e01c21b01b061b61b1b02b82b82a468e2a468e28f28f61b1b061b1b0⟩,
⟨117,4,[w 236,w 113,w 55,w 95,w 65],hints 0x2a42b868e2a44f42b828f28f68e29e28f1b068a68a1b01b05e01c21b01b028f5e11b05ea2b868e2a468e2a471f28f68a1b068a1b0⟩,
⟨117,4,[w 113,w 55,w 322,w 95,w 65],hints 0x2a42b85205ea2b868e2a428f71f2b228f28f71f29e28f28f71f71f28f1b068a1d41b01b05e01c21b01b07207201b01b028f5e11b0⟩,
⟨117,4,[w 113,w 55,w 95,w 65,w 863],hints 0x2b82b82a42a45ea68e52028f71f71f28f28f5ea61d28f28f68e6b728f1b05e05e01b01b068a68a1b01b05e05e01b01b028f5e11b0⟩,
⟨117,5,[w 113,w 55,w 95,w 65],hints 0x5202a45ea2a452068e2b82b811868e5ea68e1172a42b82a411628f2b828f11571f5ea5ea4f471f2b82b24f428f5ea28f11428f2a428f11371f68e68e4e471f2a429e4e428f68e28f5741b05ea1b057468a2b868a11268a5ea1d41111b02b81b05101b068e1b05105e02a45e01105e068e1c210f1b02a41b010e1b071f1b010d61b28f28f4c661b71f5e14c61b028f1b0⟩,
⟨118,4,[w 181,w 96,w 53,w 83,w 90],hints 0x2a42b868e2a428f5ea2af28f28f68e29b28f62d2b839c62d6bf2a438b38b37c62d28f5ea2b85ea2b868e2a468e2a472928f1b01b0⟩,
⟨118,4,[w 124,w 96,w 53,w 83,w 90],hints 0x2a42b868e2a42b85ea2b86302a468e2a46c01b068a1d11b01b05e01bf1b037c7291b02b85ea2b85ea2a468e2a468e28f28f62d1b0⟩,
⟨118,4,[w 326,w 96,w 53,w 83,w 90],hints 0x2a42b85ea2a428f5ea2af28f28f72929b28f1b068a1d11b01b02a41bf1b028f68b1b05ea2b85ea2b868e2a472928f72928f5df1b0⟩,
⟨118,4,[w 96,w 53,w 83,w 974,w 90],hints 0x5ea2b85ea2b85ea2b868e2b82a42a428f5ea2af28f28f72972928f28f68e6c028f5df2b85e85df1b01b068e5df1bf5df28f5e128f⟩,
⟨118,4,[w 261,w 96,w 53,w 83,w 90],hints 0x2a42b868e2a428f7292af28f28f68e29b28f1b02b81d11b05e01bf1b01b028f5e11b05ea2b868e2a468e2a472928f72928f6891b0⟩,
⟨118,4,[w 96,w 53,w 83,w 90,w 996],hints 0x2b82b82a468e68e2a42a468e68e2a428f72972928f28f5ea63028f28f68e29b28f1b01b05ea6891d16892a468c2a468928f68b28f⟩,
⟨118,4,[w 343,w 96,w 53,w 83,w 90],hints 0x5ea2b868e2b82b85ea2b86304dc72968e1b068a1d11b01b05e01bf1b01b062d5e11b02b85ea2b85ea2a42a428f28f6bf1b06bf1b0⟩,
⟨118,4,[w 223,w 96,w 53,w 83,w 90],hints 0x2a42b85ea2a428f5ea2af28f4dc2a428f1b068a1d11b01b05df5df1b01b028f62d1b05ea2b85ea2b868e2a472928f5df1b05df1b0⟩,
⟨118,4,[w 946,w 96,w 53,w 83,w 90],hints 0x2a468e68e2a44f07295ea2a468e2a46c01b068a1d11b01b05e01bf1b01b062d62d1b02b82b82a468e2a468e28f28f62d1b062d1b0⟩,
⟨118,4,[w 259,w 96,w 53,w 83,w 90],hints 0x2a42b868e2a44f02b828f28f68e29b28f1b06896891b01b05e01bf1b01b028f5e11b05ea2b868e2a468e2a472928f6891b06891b0⟩,
⟨118,4,[w 96,w 53,w 290,w 83,w 90],hints 0x2a42b85285ea2b868e2a428f7292af28f28f72929b28f28f72972928f1b068a1d11b01b05e01bf1b01b072a72a1b01b028f5e11b0⟩,
⟨118,4,[w 96,w 53,w 83,w 90,w 1160],hints 0x2b82b82a42a45ea68e52828f72972928f28f5ea63028f28f68e6c028f1b05df5df1b01b06896891b01b05df5df1b01b028f5e11b0⟩,
⟨118,5,[w 96,w 53,w 83,w 90],hints 0x5282a45ea2a452868e2b82b812568e5ea68e1242a42b82a412328f2b828f1227295ea5ea4f07292b82af4f028f5ea28f12128f2a428f12072968e68e4dc7292a429b4dc28f68e28f56c1b05ea1b056c6892b868a11f6895ea1d111e1b02b81b052c1b068e1b052c5df2a45e011d5df68e1bf11c1b02a41b011b1b07291b011a62d28f28f4c662d7295e14c61b028f1b0⟩,
⟨119,4,[w 181,w 97,w 46,w 100,w 104],hints 0x5ff69a6f25ff6036aa6a56036096096036a545a69a6ea45a45a5ff6f245a46145a6036ea69a6ea69a6f25ff6f25ff4564566f745a⟩,
⟨119,4,[w 124,w 97,w 46,w 100,w 104],hints 0x5ff69a6f25ff4566cb48445645665b46e4566ea69a6f769a6f25ff6f75ff4614566f769a6ea69a6ea5ff6f25ff6f260345645a45a⟩,
⟨119,4,[w 303,w 97,w 46,w 100,w 104],hints 0x5ff69a6ea5ff4566aa48445645660960345645a69a6ea45a45a5ff4d246146145a6036ea69a6ea69a6f25ff65b45665b4566f745a⟩,
⟨119,4,[w 97,w 46,w 100,w 835,w 104],hints 0x6ea69a6ea69a6ea69a6f269a5ff5ff4566aa4844566a54564566a545660346e4566ea69a6f769a45a45a6f26f74d2456603456607⟩,
⟨119,4,[w 310,w 97,w 46,w 100,w 104],hints 0x5ff69a6f25ff4566aa6a545645660946e45645a69a54045a5ff6f245a46146145a6076ea69a6f25ff6f25ff6cb4566cb4566f745a⟩,
⟨119,4,[w 97,w 46,w 100,w 104,w 800],hints 0x69a69a5ff6f26f25ff5ff6f26f25ff6034564566034566a548445645660946e45645a45a6ea6f75406f25ff6f75ff456603456603⟩,
⟨119,4,[w 361,w 97,w 46,w 100,w 104],hints 0x6ea69a6f269a6036ea69a6036096036f245a69a6f745a45a6f76f745a65b45a45a60769a6ea69a6ea5ff5ff45645645a6f745a6f7⟩,
⟨119,4,[w 218,w 97,w 46,w 100,w 104],hints 0x5ff69a6ea5ff4566aa4844566095ff45645a69a6f745a45a5ff6f745a46146145a6a96ea69a6ea69a6f25ff6034566f745a6f745a⟩,
⟨119,4,[w 314,w 97,w 46,w 100,w 104],hints 0x5ff6f26f25ff6aa6a56ea5ff6f25ff6a545a6f76f745a45a5ff6f745a6cb45a45a6a969a69a5ff6f25ff6f245645645a6f745a6f7⟩,
⟨119,4,[w 297,w 97,w 46,w 100,w 104],hints 0x5ff69a6f25ff6aa69a45645660946e45645a69a6f745a45a5ff6f745a46146145a6076ea69a6f25ff6f25ff6a54566f745a6f745a⟩,
⟨119,4,[w 97,w 46,w 309,w 100,w 104],hints 0x5ff69a5146ea69a6f25ff4566aa48445645660946e45645671371345645a69a6f745a45a5ff6f745a45a6f76f745a46146145a607⟩,
⟨119,4,[w 97,w 46,w 100,w 104,w 801],hints 0x69a69a5ff5ff6ea6f25144566036034564566a56a545645660360345645a6f76f745a45a6f76f745a45a6f76f745a46146145a607⟩,
⟨119,5,[w 97,w 46,w 100,w 104],hints 0x5145ff6ea5ff5146f269a69a1326f26ea6f21315ff69a5ff13045669a45612f6a56ea6aa5646a569a4845644566ea45612e4565ff45612d6036f26094da6035ff46e4da4566f245654045a6ea45a5406f769a69a12c6f76ea6f712b45a69a45a4d245a6f245a4d26f75ff5ff12a6f76f26f712945a5ff45a1286f745646112745a6034614c645a45645a4c66f7603607⟩
]
def nb9 : Array Node := #[
⟨120,4,[w 572,w 108,w 105,w 92,w 57],hints 0x5ce70a73e5ce73470a73f70a73e5ce73f5ce5b972470a5b95b95f15ce5b95b75b973f70a73470a7345ce73e5ce73e5b85b85d15b9⟩,
⟨120,4,[w 176,w 108,w 105,w 92,w 57],hints 0x5ce70a73e5ce5b870a7345b85b85ce73e5b85d17187185d15ce5d15d17185b75b85d173470a73470a73e5ce73e5ce73f5b85b95b9⟩,
⟨120,4,[w 803,w 108,w 105,w 92,w 57],hints 0x73470a73e70a5b870a73f5b85b873f73f5b85d172f70a5d15cd5d173e5b85f15b85d170a73470a7345ce5ce5b873f5b873f5b95b9⟩,
⟨120,4,[w 190,w 108,w 105,w 92,w 57],hints 0x5ce70a7345ce5b870a73f5b85b85ce73f5b85b97187185b95cd5ce5b95b85b95b971873470a73470a73e5ce73f5b873f5b85d15b9⟩,
⟨120,4,[w 338,w 108,w 105,w 92,w 57],hints 0x5ce73e73e5ce5b873f73f5b85b85ce73f5b87177187345ce72f5ce7185b87245b871870a70a5ce73e5ce73e5b873f5b873f5b95b9⟩,
⟨120,4,[w 168,w 108,w 105,w 92,w 57],hints 0x5ce70a73e5ce5b870a73f5b85b85ce73f5b871770a5b95b95d15d15b95b85b95b95d173470a73e5ce73e5ce73f5b873f5b87185b9⟩,
⟨120,4,[w 108,w 185,w 105,w 92,w 57],hints 0x5ce70a7345ce5b870a7345b85b85ce50873470a73470a73e5ce73f5b85b97187185b95b95d15d15b95b85b95b95d15b95f15f15b9⟩,
⟨120,4,[w 108,w 105,w 92,w 1088,w 57],hints 0x73470a73470a73470a73e70a5ce5ce73470a73f70a5b85b873e73f5085b97187185b97185b95b97185b95d15d15b95d15b95b95d1⟩,
⟨120,4,[w 108,w 238,w 105,w 92,w 57],hints 0x5ce70a73e5ce5b870a4c85b85ce73e5b873470a73e5ce73e5ce73f5b85b97187185b95b95d15d15b95b85b95b95d15b97247245b9⟩,
⟨120,4,[w 108,w 105,w 92,w 57,w 805],hints 0x70a70a5ce73e73e5ce5ce73e73e5ce5b85b873473f4c873e5ce73f5ce5d15b95b95d15b97187185b95b95d15d15b95d15b95b95d1⟩,
⟨120,4,[w 108,w 105,w 161,w 92,w 57],hints 0x5ce70a53a73470a73e5ce5b870a73f5b85b85ce73f5b85b873f73f5b85b97187185b95b95d15d15b95b972f72f5b95b85b95b95d1⟩,
⟨120,4,[w 108,w 105,w 92,w 57,w 911],hints 0x70a70a5ce5ce73473e53a5b873f73f5b85b873f73f5b85b873f73f5b85b95d15d15b95b97187185b95b95d15d15b95b85b95b95d1⟩,
⟨120,5,[w 108,w 105,w 92,w 57],hints 0x53a5ce7345ce53a73e70a70a13f73e73473e13e5ce70a5ce4c85b87345b84c873f70a70a13d73f73473f13c5b870a5b85085b873e5b850873f5ce5ce13b73f73e73f13a5b85ce5b81395b970a5b913871873471855071870a7185505b97345b91375b95ce5b91365d173e5d155e5d15ce5d155e5b973e5b91355d15b85b81345b973f5b95565b95b85b95565d173f5d1⟩,
⟨121,4,[w 327,w 106,w 87,w 62,w 67],hints 0x6093566106093c73563f13c73c760973c3c73263f735332632660973c3263263c74ce49035649035673c60973c60973e3c773f326⟩,
⟨121,4,[w 106,w 87,w 811,w 62,w 67],hints 0x60935661060935661735661773c60973c6093f735648a48a73c60973e6093c73c73563f735648d73c60973f60932632673e73f4ce⟩,
⟨121,4,[w 288,w 106,w 87,w 62,w 67],hints 0x6093566106093c73563f13c73c760973e3c73263f735332632660953c3263c773e32662b35662b35673c60973e3c773e3c773f326⟩,
⟨121,4,[w 106,w 87,w 62,w 812,w 67],hints 0x3563f73563f76173566276276096093c73563f13c73c773e73e3c73c773e73e3c73563f73563f732632673c73f53c73e3c773f3c7⟩,
⟨121,4,[w 249,w 106,w 87,w 62,w 67],hints 0x6093f76106093c76173f13c73c760973e3c73263f735332660973c3263263c773e32635635673c60973c60973e3c773e3c773f326⟩,
⟨121,4,[w 106,w 87,w 62,w 67,w 898],hints 0x3f735660973c73c6096093566276093c773e73e3c73c735648a3c73c760973e3c732632635673f35373c60973f60973e3c773f3c7⟩,
⟨121,4,[w 106,w 274,w 87,w 62,w 67],hints 0x6093566106093c73563f13c73c760950c63d35663d35673c60973e3c73263f735332632660973f3263263c773f32632673f73f326⟩,
⟨121,4,[w 106,w 87,w 62,w 1013,w 67],hints 0x3f73563f73566173566393566096093f73563f73563c73c773c73e50c3263f735332632673f73f32632673f73f32632673f73f326⟩,
⟨121,4,[w 106,w 227,w 87,w 62,w 67],hints 0x6093566106093c73563f13c760973c3c73f735673c60973c60973e3c732661735332632660973f3263263c773f32632673f73f326⟩,
⟨121,4,[w 106,w 87,w 62,w 67,w 813],hints 0x35635660973c73c6096093f76396093c73c73f773e3f173c60973e60932673f73f3263263f748d32632660973f32632673f73f326⟩,
⟨121,4,[w 106,w 87,w 168,w 62,w 67],hints 0x60935661061735673c6093c73563f13c73c760973e3c73c773e73e3c73263f735332632660973f32632673f73f3263263c773f326⟩,
⟨121,4,[w 106,w 87,w 62,w 67,w 1086],hints 0x35635660960961773c6103c773e73e3c73c761763c3c73c773e73e3c732673f73f32632661762a32632673f73f3263263c773f326⟩,
⟨121,5,[w 106,w 87,w 62,w 67],hints 0x57660961760957673c35635614c73c61761014b6093566094fc3c73f73c74fc73e35635614a73e3f73f11493c73563c750c3c773c3c750c73e60960914873e73c73e1473c76093c750432635632650473f3f73f714673f3563531453263f732653c32673c32653c73f60960914473f73c73f1433266093264ce32673e3264ce73f3c73c714273f73e73f1413263c7326⟩,
⟨122,4,[w 816,w 69,w 107,w 70,w 60],hints 0x6465d963b64664a5d965764a64964a64a7145f16dc5d95f15f16467145f15ef5f164a5d96585d96587146467146466db64a5d15d1⟩,
⟨122,4,[w 172,w 69,w 107,w 70,w 60],hints 0x6465d963b6466585d95fb5fb6467146466db5d17185d85d15d16365d45d15ef6db5d16585d96585d964671464671464a64a5f15d1⟩,
⟨122,4,[w 691,w 69,w 107,w 70,w 60],hints 0x6465d965564664a5d95fb64a64964a64a6db6367185d963663563664663664a6db6365d96585d96587146466db64a6db64a5d15d1⟩,
⟨122,4,[w 308,w 69,w 107,w 70,w 60],hints 0x6585d963b63b64a5d95fb64a6db64a64a6db5d16dc5d85d16357145d15d15f15d25d16585d96585d964664664a6db64a6db6365d1⟩,
⟨122,4,[w 204,w 69,w 107,w 70,w 60],hints 0x64671465564664a6db6db64a64964a64a6db5d16585d85d16365d45d15d15f15d25d15d95d97146467146466db64a6db64a6dc5d1⟩,
⟨122,4,[w 69,w 107,w 70,w 60,w 935],hints 0x6585d96467147146466465d963b64664a6db6db64a64a5d95fb64a64964a64a6db5d15d15d96dc5d86dc6467186466db64a6dc64a⟩
]
def nb10 : Array Node := #[
⟨122,4,[w 69,w 281,w 107,w 70,w 60],hints 0x6585d963b63b6585d95fb5fb6db7145326585d96585d964664664a64a5d16dc5d85d15d16365d45d15d15f15d25d15d17247245d1⟩,
⟨122,4,[w 69,w 107,w 70,w 705,w 60],hints 0x6585d96585d96465d965564671464664a5d965764a6db64a64664a5325d16dc5d85d15d15f15f15d15d16366365d15d15f15f15d1⟩,
⟨122,4,[w 162,w 69,w 107,w 70,w 60],hints 0x6465d963b6464c26db5d96467146466db5d16dc5d85d15d16365d45d15d15f15f15d16585d964671464671464a64a5f15d15f15d1⟩,
⟨122,4,[w 211,w 69,w 107,w 70,w 60],hints 0x6467146556464c265864a64964a64a7145d16dc5fc5d15d16365d45d15d15f15d25d15d95d97146467146466db64a7185d17185d1⟩,
⟨122,4,[w 160,w 69,w 107,w 70,w 60],hints 0x5007145d964a5d95fb64a6db64a64a6db5d16dc5d85d15d16366365d15d15f15d25d16585d964664664a6db64a6db6365d16365d1⟩,
⟨122,4,[w 301,w 69,w 107,w 70,w 60],hints 0x50065864664a6db6db64a64964a64a6db5d16dc6dc5d15d16365d45d15d15f15d25d15d95d97146466db64a6db64a6dc5d16dc5d1⟩,
⟨122,5,[w 69,w 107,w 70,w 60],hints 0x15e64665864615d7145d95d950071465863b5006465d964615b64a65864a1596db5d95d94c26db6585fb4c264a5d964a5326db64664953264a71464a15764a64664a1556db7146db51c5d15d95d151c6dc6586dc1536dc5d95d81525d16585d11515d17145d115063664663656e6367145d456e5d16465d114f5d16db5d114e5f164a5f15625f16db5d25625d164a5d1⟩,
⟨123,4,[w 195,w 72,w 91,w 75,w 76],hints 0x6466d66d86466e36d66e26d66467146466e26dc6dc6db6dd6467146466db6db6e25066ff6d66ff6d664671464671464864864a64a⟩,
⟨123,4,[w 72,w 91,w 791,w 75,w 76],hints 0x6466d66d86466d670d6d670d6467146467146486d66d76486466486487146e264864a6dd6d664a64664a64a7146db64a64864a506⟩,
⟨123,4,[w 278,w 72,w 91,w 75,w 76],hints 0x7186d66df6d66486d66d76486e26486486e26dc6dc6db6de6db7144ea6486e26486db7226d67226d66466466486e26486e264a64a⟩,
⟨123,4,[w 72,w 91,w 75,w 598,w 76],hints 0x6d66dd6d66dd6466d66d86467146466486d66d76486e26486486e26466486486e264a6dd6d664a6db64a64664a4ea64864a64a6e2⟩,
⟨123,4,[w 189,w 72,w 91,w 75,w 76],hints 0x6466dd6df6466486e36e26486466486486e26dc6db6dd6467146466db6486e26486db6d66d66467146467146486e26486e264a64a⟩,
⟨123,4,[w 201,w 72,w 91,w 75,w 76],hints 0x6466d66d86466486d66d76486466486486e26dc6d664a64664a64a71464864a64a6e26dd6d67146467146466e26486e26486db64a⟩,
⟨123,4,[w 72,w 300,w 91,w 75,w 76],hints 0x7186d66d86d86e36d66d76d76e271452672d6d672d6d664664664864864a6dc6db64a6db64a64a6db6db64a64a6db6db64a64a6db⟩,
⟨123,4,[w 72,w 91,w 75,w 1091,w 76],hints 0x6dd6d66dd6d66466d66df6467146466486d66dd6486e264864664852664a6dc6db64a6db64a64a6db64664a64a6db64864a64a6db⟩,
⟨123,4,[w 186,w 72,w 91,w 75,w 76],hints 0x6466d66d86466e36e26d66467146466e264a6dc6db64a64664a64a6db6db64a64a6db6dd6d664671464671464864864a6db64a6db⟩,
⟨123,4,[w 204,w 72,w 91,w 75,w 76],hints 0x6466dd6df6466e36dd64864664864871464a6db6db64a64664a64a6db64864a64a6db6d66d67146467146466e26486db64a6db64a⟩,
⟨123,4,[w 159,w 72,w 91,w 75,w 76],hints 0x7187146d66486d66d76486e26486486e264a6dc6db64a6db64a64a6db64864a64a6db70d6d66466466486e26486e264a6db64a6db⟩,
⟨123,4,[w 178,w 72,w 91,w 75,w 76],hints 0x71870d6466486e26e26486466486486e264a6db6db64a64664a64a6db64864a64a6db6d66d67146466e26486e26486db64a6db64a⟩,
⟨123,5,[w 72,w 91,w 75,w 76],hints 0x17464670d6461727146d66d655a71470d6d855a6466d66461706486dd64816e6e26d66d651c6e26dd6d751c6486d66485266e264664652664871464816d64864664816b6e27146e216a64a6d664a1686db6dd6dc51e6db6d66db51e64a6dd64a4ea6db6466464ea64a71464a16764a64664a1656db7146db5066db64864850664a6e264a16364a64864a1616db6e26db⟩,
⟨124,4,[w 241,w 99,w 77,w 79,w 80],hints 0x5ff6c173c5ff7366c173f6c173c5ff73f5ff3266cc6c13263266235ff32632232673f6c17366c17365ff73c5ff73c324324609326⟩,
⟨124,4,[w 311,w 99,w 77,w 79,w 80],hints 0x5ff6c173c5ff3246c17363243245ff73c3246096c66c66096086096096c63223246097366c17366c173c5ff73c5ff73f324326326⟩,
⟨124,4,[w 706,w 99,w 77,w 79,w 80],hints 0x7366c173c6c13246c173f32432473f73f32460972f6c160960860973c3246233246096c17366c17365ff5ff32473f32473f326326⟩,
⟨124,4,[w 304,w 99,w 77,w 79,w 80],hints 0x5ff6c17365ff3246c173f3243245ff73f3243266c66c63266085ff3263243263266c67366c17366c173c5ff73f32473f324609326⟩,
⟨124,4,[w 291,w 99,w 77,w 79,w 80],hints 0x5ff73c73c5ff32473f73f3243245ff73f3246c56c67365ff72f5ff6c63246cc3246c66c16c15ff73c5ff73c32473f32473f326326⟩,
⟨124,4,[w 227,w 99,w 77,w 79,w 80],hints 0x5ff6c173c5ff3246c173f3243245ff73f3246c56c13263266096093263243263266097366c173c5ff73c5ff73f32473f3246c6326⟩,
⟨124,4,[w 99,w 254,w 77,w 79,w 80],hints 0x5ff6c17365ff3246c17363243245ff4f87366c17366c173c5ff73f3243266c66c6326326609609326324326326609326623623326⟩,
⟨124,4,[w 99,w 77,w 79,w 711,w 80],hints 0x7366c17366c17366c173c6c15ff5ff7366c173f6c132432473c73f4f83266c66c63266c63263266c6326609609326609326326609⟩,
⟨124,4,[w 99,w 267,w 77,w 79,w 80],hints 0x5ff6c173c5ff3246c14d03245ff73c3247366c173c5ff73c5ff73f3243266c66c63263266096093263243263266093266cc6cc326⟩,
⟨124,4,[w 99,w 77,w 79,w 80,w 703],hints 0x6c16c15ff73c73c5ff5ff73c73c5ff32432473673f4d073c5ff73f5ff6093263266093266c66c6326326609609326609326326609⟩,
⟨124,4,[w 99,w 77,w 161,w 79,w 80],hints 0x5ff6c14d47366c173c5ff3246c173f3243245ff73f32432473f73f3243266c66c632632660960932632672f72f326324326326609⟩,
⟨124,4,[w 99,w 77,w 79,w 80,w 716],hints 0x6c16c15ff5ff73673c4d432473f73f32432473f73f32432473f73f3243266096093263266c66c6326326609609326324326326609⟩
]
def nb11 : Array Node := #[
⟨124,5,[w 99,w 77,w 79,w 80],hints 0x4d45ff7365ff4d473c6c16c118373c73673c1825ff6c15ff4d03247363244d073f6c16c118173f73673f1803246c13244f832473c3244f873f5ff5ff17f73f73c73f17e3245ff32417d3266c132617c6c67366c64fc6c66c16c64fc32673632617b3265ff32617a60973c60954e6095ff60954e32673c32617860932432417732673f32656832632432656860973f609⟩,
⟨125,4,[w 1115,w 81,w 63,w 115,w 82],hints 0x6465c26296466485c265764864b64b6487145f16e35c25f15f16467145f15f05f16485c26595c26597146467146466e26485b95b9⟩,
⟨125,4,[w 182,w 81,w 63,w 115,w 82],hints 0x6465c26296466595c25fb5fb6467146466e25b97185c15b95b96235bd5b95f06e25b96595c26595c26467146467146486485f15b9⟩,
⟨125,4,[w 599,w 81,w 63,w 115,w 82],hints 0x6465c26566466485c25fb64864b64b6486e26237185c26236226236466236486e26235c26595c26597146466e26486e26485b95b9⟩,
⟨125,4,[w 280,w 81,w 63,w 115,w 82],hints 0x6595c26296296485c25fb6486e26486486e25b96e35c15b96227145b95b95f15bb5b96595c26595c26466466486e26486e26235b9⟩,
⟨125,4,[w 201,w 81,w 63,w 115,w 82],hints 0x6467146566466486e26e264864b64b6486e25b96595c15b96235bd5b95b95f15bb5b95c25c27146467146466e26486e26486e35b9⟩,
⟨125,4,[w 81,w 63,w 115,w 82,w 1101],hints 0x6595c26467147146466465c26296466486e26e26486485c25fb64864b64b6486e25b95b95c26e35c16e36467186466e26486e3648⟩,
⟨125,4,[w 81,w 250,w 63,w 115,w 82],hints 0x6595c26296296595c25fb5fb6e27145186595c26595c26466466486485b96e35c15b95b96235bd5b95b95f15bb5b95b972f72f5b9⟩,
⟨125,4,[w 81,w 63,w 115,w 979,w 82],hints 0x6595c26595c26465c26566467146466485c26576486e26486466485185b96e35c15b95b95f15f15b95b96236235b95b95f15f15b9⟩,
⟨125,4,[w 162,w 81,w 63,w 115,w 82],hints 0x6465c26296464c26e25c26467146466e25b96e35c15b95b96235bd5b95b95f15f15b96595c26467146467146486485f15b95f15b9⟩,
⟨125,4,[w 211,w 81,w 63,w 115,w 82],hints 0x6467146566464c265964864b64b6487145b96e35fd5b95b96235bd5b95b95f15bb5b95c25c27146467146466e26487185b97185b9⟩,
⟨125,4,[w 152,w 81,w 63,w 115,w 82],hints 0x5027145c26485c25fb6486e26486486e25b96e35c15b95b96236235b95b95f15bb5b96595c26466466486e26486e26235b96235b9⟩,
⟨125,4,[w 269,w 81,w 63,w 115,w 82],hints 0x5026596466486e26e264864b64b6486e25b96e36e35b95b96235bd5b95b95f15bb5b95c25c27146466e26486e26486e35b96e35b9⟩,
⟨125,5,[w 81,w 63,w 115,w 82],hints 0x1956466596461947145c25c25027146596295026465c26461936486596481926e25c25c24c26e26595fb4c26485c26485186e264664b51864871464b1916486466481906e27146e251e5b95c25b951e6e36596e318f6e35c25c118d5b96595b918c5b97145b918a62364662356a6237145bd56a5b96465b91895b96e25b91875f16485f15725f16e25bb5725b96485b9⟩,
⟨126,3,[w 956,w 232,w 224,w 209],hints 0x60269d6f26026076aa6a66076096096076a66ea69d6ad6026f86026f86076a9607⟩,
⟨126,3,[w 826,w 232,w 224,w 209],hints 0x6026fb6536026076a66a66076096096076a669d69d6ad6026f86026a96076a6607⟩,
⟨126,4,[w 33,w 232,w 224,w 209],hints 0x5ff6ea5ff6f269a69a6f26ea6535ff69a5ff60469a6046a66ea6aa6a669a6a66046ea6046a65ff6096046f26096045ff6046a66f26a61986ea6ea6ad69a69a6ad6ea69d19769a69d6ad6426426f85ff5ff6f86426026ad5ff6026f86466466ad6046046ad6466076f8604607⟩,
⟨127,3,[w 217,w 212,w 1112,w 210],hints 0x6ea69f45a69f6f745a45a6af6cd45a4616aa6aa4614616f66ae46145f4614616aa⟩,
⟨127,3,[w 1150,w 217,w 212,w 210],hints 0x45a6fb5fb45a4616aa6aa46145f4614616aa69f69f6cd45a6f645a6aa4616aa461⟩,
⟨127,4,[w 217,w 212,w 419,w 210],hints 0x19c6ea6ea6af69a69a6af6ea69f19b69a69f45a6ea45a6f769a69a6f76ea5fb45a69a45a45a6f645a5ee6af5ee5ee6f646645a6af45a46169a4616aa6ea6aa6aa69a6aa4616ea4614616af4615f16f65f15f16af46e4616f64616aa45a45f4616f746146145a4616aa6f76aa⟩,
⟨128,3,[w 219,w 226,w 1031,w 220],hints 0x6ea6aa3c76aa6e23c73c76af6c83c73ca6aa6a03ca3ca6af6e13ca6ab3c73c33c7⟩,
⟨128,3,[w 720,w 219,w 226,w 220],hints 0x3c76e35d93c73ca6ab6ab3ca6ab3c73c33c76aa6aa6c83c76f63c76ab3ca6ab3ca⟩,
⟨128,4,[w 219,w 226,w 553,w 220],hints 0x1a06ea6ea6af6aa6aa6af6ea69f19f6aa6aa3c76ea3c76e26aa6aa6e26ea5d93c76aa3c73c76f63c75ce6af5d15ce6f63cf3c76af3c73ca6ea3ca6ab6aa6aa6ab6ea69b3ca6aa3ca3ca6f63ca5d26af5d25d26f65cc3ca6af3ca6ab6f96ab3ca3c73c73ca6f93c36ab3c73c7⟩,
⟨129,3,[w 208,w 221,w 574,w 199],hints 0x6ea6aa32c6aa6a132c32c6af6da32c3266aa6db3263266af6bd3263266ac329326⟩,
⟨129,3,[w 1124,w 208,w 221,w 199],hints 0x32c6ac6ac32c3266dc5c23263266ac3293266aa6aa6ac32c6ac32c6bd3266f6326⟩,
⟨129,4,[w 208,w 221,w 470,w 199],hints 0x1a36ea6ea6af6aa6aa6af6ea69f1a26aa6aa32c6ea32c6ac6aa6aa6ac6ea69c32c6aa32c32c6f632c5bb6af5bb5bb6f65b632c6af32c3266ea3266db6aa6aa6db6ea5c23266aa3263266f63265b86af5b95b86f63313266af32632632c3266fa6ac6ac6fa32c3293266ac326⟩,
⟨130,4,[w 418,w 436,w 394,w 57],hints 0x3c17313c173e70770773e73173e3c17073c132473132473f70770773f73173f32470732432473e32473f3c13c173f73e73f3243c13243267073267187317187187077183267313263263c13263c773e3c73c73c13c732673e3263c732432432673f3263263243263c773f3c7⟩,
⟨131,4,[w 424,w 423,w 552,w 422],hints 0x5ff7375ff73c6b86b873c73773c5ff6b85ff3c17373c173e6b86b873e73773e3c16b83c13c173c3c173e5ff5ff73e73c73e3c15ff3c13c76b83c76bb7376bb6bb6b86bb3c77373c73c75ff3c760973c6096095ff6093c773c3c76093c13c53c773e3c73c73c13c760973e609⟩,
⟨136,5,[w 693,w 135,w 140,w 145,w 129,w 132],hints 0x7076e46e66e61566e219a1561563c11641566e46fa6fa7076fa7146fe6fa6f91566fa1560c46dc1050c40c43260d10c40c41fd1560c40c00c46fa7076e47076e47144d47144a41566f91566f90c20c215c0c4⟩,
⟨136,5,[w 684,w 135,w 140,w 145,w 129,w 132],hints 0x7076e46e66e61566e219a1561563c11641560c26db1030c20c23240cf0c20c21566f90c215c6e319e15c15c3c716915c15615c15c6f90c00c215c6e47076e47074a47144d47146f91566f91566fa0c20c40c4⟩,
⟨136,5,[w 685,w 135,w 140,w 145,w 129,w 132],hints 0x7076e46e66e66e46f96f97076f97146fd6f90c26db1030c20c23240cf0c20c26fa6fa0c215c6e319e15c15c3c716915c15415c6f90c21fd0c215c7076e47076e47144d47144a41561560c26fa0c26fa0c40c4⟩,
⟨136,5,[w 686,w 135,w 140,w 145,w 129,w 132],hints 0x7076e46e66e61566e219a1561563c11641560c26db1030c20c23240cf0c20c21566fa0c20c46dc1050c40c43260d10c41541560c40c20c40c46fa6e47076e47074a47144d47146f91566fa0c26fa0c215c0c4⟩
]
def nb12 : Array Node := #[
⟨136,5,[w 135,w 692,w 140,w 145,w 129,w 132],hints 0x7076e46e66e61566e219a1561563c11641560c26db1030c20c23240cf0c20c215650a6e47076e47074a471459c7146f91566fa0c20c46dc1050c40c43260d10c40c415c15c0c40c20c40c415c0c41fd1fd0c4⟩,
⟨136,5,[w 135,w 140,w 145,w 683,w 129,w 132],hints 0x7076e46e66e66e47076e47074a471459c7146e46f96f97076f97146fd6f91561566e46fa6fa7076fa7146fe6fa0c20c26f96fa50a0c46dc1050c40c43260d10c47180c40c47180c415c15c0c415c0c40c415c⟩,
⟨136,6,[w 135,w 140,w 145,w 129,w 132],hints 0x59c59c70770759c7146e46e459c7147076e659c4a46e46e64a41566e41564a46e27076e24a46e26e419a4a415670715659c1564a415659c3c17143c159c3c159c16459c1567141564a40c26e40c24a46db7076db4a46db6e41034a40c27070c259c0c24a40c259c32471432459c32459c0cf59c0c27140c250a0c26f90c250a6fa1561561ac6fa6f96fa1ab0c21560c24a40c47070c44a46dc6e46dc4a46dc7071054a40c46e40c459c0c47140c459c32659c3264a43267140d14a40c44a40c41aa0c41560c41a915c6f915c54415c15615c5440c46f90c41a815c0c20c21a70c46fa0c45460c40c20c454615c6fa15c⟩,
⟨139,5,[w 695,w 141,w 139,w 130,w 146,w 144],hints 0x5ff66466b5ff6046646686045ff6046046f66e96646f96646f25ff6f95ff6f96046fd60415c69566415c15c5d117615c15c3c716915c15a15c6f96646e96646e95ff6f25ff6f26044d06044c415615660915c⟩,
⟨139,5,[w 1116,w 141,w 139,w 130,w 146,w 144],hints 0x5ff66466b5ff6046646686045ff6046046f61566646e91561565ce1711561563c11641566096716716095ff60960967160460960967115a1566096e96646e96646f25ff6f25ff4c46044d06046f915615c15c⟩,
⟨139,5,[w 522,w 141,w 139,w 130,w 146,w 144],hints 0x5ff6f26f25ff6046e96ed6045ff6046046f61566f96f91561565ce1711561563c11641566706716e95ff6dc5ff6716046bb6046711566951566716646645ff6f25ff6f260459d6044c41566f91566f915c15c⟩,
⟨139,5,[w 1072,w 141,w 139,w 130,w 146,w 144],hints 0x5ff66466b5ff6046646686045ff6046046f61566646f91561565ce1711561563c116415667066415c15c5d117615c15c3c716915c15a15c15c6096e96646f25ff6f25ff4c460459d6046f91566f915667115c⟩,
⟨139,5,[w 141,w 1137,w 139,w 130,w 146,w 144],hints 0x5ff66466b5ff6046646686045ff6046046f61566644d01565ce1711561563c11641566e96646f25ff6f25ff4c460459d6046f915615c67167115c15c5d117615c15c3c716915c15a15c15c60915c69569515c⟩,
⟨139,5,[w 141,w 139,w 130,w 146,w 144,w 697],hints 0x6646645ff6f26f25ff5ff6f26f25ff6044c459d6046046e96ed6045ff6046046f61561566e96f94d06f25ff6f95ff6f96046fd60460915c15c60915c67167115c15c5d117615c15c3c716915c60915c15c609⟩,
⟨139,6,[w 141,w 139,w 130,w 146,w 144],hints 0x4c45ff6d55ff4c46f26646644c46f26d566b4c45ff6645ff59d6046b860459d4c466466459d59d6b866859d60466460459d59d5ff5ff59d6046f260459d6045ff60459d4c46f26f64d01566e91564d06f96646641b46f96e96f91b31566641564c41566f21564c45ce5ff5ce4c45ce6f21714c41565ff15659d1564c415659d3c16043c159d3c159d16459d1566041561b215c66415c1b16716e967150467166467150415c6e915c4c415c5ff15c4c45d16f25d14c45d15ff1764c415c6f215c59d15c60415c59d3c759d3c74c43c76041694c415c4c415c1af60915615a1ae15c6f915c55c15c15615c55c6096f9609⟩,
⟨143,5,[w 59,w 49,w 51,w 39,w 26,w 38],hints 0xdd69a66c0dd6466aa6a664633f0dd33333315c68218615c15c0dd16f15c15c3c716415c0c46710f00c40c41760d90c40c43260cf0c40c415c7510c46ea69a6ea69a2170dd6466a66466a664815c64a0c4⟩,
⟨143,5,[w 713,w 49,w 51,w 39,w 26,w 38],hints 0x21769a6922176466aa6a66466a621746e46e15c68218615c15c0e321715c15c3c716415c0c46710f00c40c41792170c40c43260cf0c40c415c8530c44ae69a4b269a0dd0dd4b26464ae64657a15c64815c74d0c464a0c4⟩,
⟨143,5,[w 52,w 51,w 39,w 26,w 396,w 38],hints 0xc46710f00c40d969a66c0d91760c46466aa6a66463260c40cf0c433c0d932f32f15c68218615c15c0c47af0c415c0d921715c15c3c716415c64a69a6fa64a84f0c42170d92140d964664a64a6a664815c⟩,
⟨143,5,[w 52,w 49,w 39,w 26,w 431,w 38],hints 0x15c68218615c16f69a67c16f0dd15c6466aa6a66463c715c16415c3da16f3cd3cd0c46710f00c40c415c7af0c40c416f2170c40c43260cf0c464869a6f964885315c21716f21116f6466486486a664a0c4⟩,
⟨143,6,[w 52,w 49,w 51,w 39,w 26,w 38],hints 0xdd6ea0dd67569a69a6756ea66c0dd69a0dd64669a6466a66ea6aa6a669a6a66466ea6466a633f33f6460dd0dd64633f3336a60dd33315c6ea15c67f69a68267f6ea18615c69a15c15c17615c74e0dd0dd1b917616f15c0dd15c15c64615c3c16a63c73c164616415c6a615c0c46ea0c467069a6716706ea0f00c469a0c40c40dd0c474d1761761b80dd0d90c41760c40c46460c43246a63263246460cf0c46a60c40c45860c458615c15c5865865864ae6ea6ea4b269a69a4b26ea6ea4ae69a69a1b721721757a0dd0dd57a2172171b60dd0dd4b26466464ae6a66a64ae6466464b26a66a658658664858615c15c58658664a4ae0c40c4⟩,
⟨143,5,[w 31,w 51,w 239,w 39,w 26,w 38],hints 0x21469a67c2146466aa6a664647721446b46b0c46710f00c40c46b20d90c40c43260cf0c464869a6f96482140e02146b26466486486a615c0c464a69a6fa64a0dd0dd64664a64a6a68000c464864a64a751⟩,
⟨143,5,[w 49,w 29,w 239,w 39,w 26,w 38],hints 0x21169a66c2116466aa6a664647421146846815c68218615c15c6b216f15c15c3c716415c64869a6f96481762116466486486a680115c64a69a6fa64a2111732116b264664a64a6a60c40c464864a64a751⟩,
⟨143,5,[w 49,w 51,w 39,w 26,w 750,w 38],hints 0x6ea69a6ea69a0dd69a66c0dd6b20dd6466aa6a66466a66466466a633f0dd33333364869a6f964815c15c1760dd16f16f6466486486a664a69a6fa64a0c40c40dd1760d90d964664a64a6a664864a64a7af⟩,
⟨143,5,[w 1044,w 49,w 51,w 39,w 26,w 38],hints 0x6ea69a6a26a26466aa6a66466a66466466a664869a6f96486b46486486b26466486486a664a69a6fa64a6b364a64a6b264664a64a6a664864a64a8044ae69a4b269a0dd0dd4b26464ae64615c15c57a6480c40c47ab64a⟩,
⟨143,6,[w 49,w 51,w 239,w 39,w 26,w 38],hints 0xdd6ea0dd67569a69a6756ea66c0dd69a0dd64669a6466a66ea6aa6a669a6a66466ea6466a633f33f6460dd0dd64633f3336a60dd3334ae6ea6ea4b269a69a4b26ea6ea4ae69a69a57a0dd0dd1be6b26b21bd0dd0dd57a6b26b24b26466464ae6a66a64ae6466464b26a66a66486ea6486f969a69a6f96ea6f964869a6487ac1761766480dd0dd6481762111bc0dd2116f96466466486a66486486466486f96a66a658658615c64857a15c64a6ea64a6fa69a69a6fa6ea6fa64a69a64a7ab0dd0dd64a17617664a0dd0dd1bb1762146fa64664664a6a664a64a64664a6fa6a66a65865860c464a57a0c458664864864a58664a586586586⟩,
⟨143,5,[w 673,w 49,w 51,w 39,w 26,w 38],hints 0xdd69a66c0dd6466aa6a664633f0dd33333364869a6f96481760dd1760dd6466486486a60c46710f00c40c41760d90c40c43260cf0c40c46476480c44ae69a4b269a1760dd1760dd4b26464ae64615c15c57a0c464a0c4⟩,
⟨143,6,[w 31,w 49,w 51,w 39,w 26,w 38],hints 0x1766ea17668569a69a6856ea67c17669a17664669a6466a66ea6aa6a669a6a66466ea6466a63e03e06461761766463e03d46a61763d415c6ea15c67f69a68267f6ea18615c69a15c15c17615c6486b264864817616f15c6b215c15c64615c3c16a63c73c164616415c6a615c0c46ea0c467069a6716706ea0f00c469a0c40c457a0c457a17617657a57a0d90c46460c43246a63263246460cf0c46a60c40c46480c475115c15c1bb6486480c415c0c44ae6ea6ea4b269a69a4b26ea6ea4ae69a69a57a57a0dd57a1760dd4b26466464ae6a66a64ae6466464b26a66a61c164864857c15c15c57c6486481b615c15c57a57a64a57a0c40c4⟩,
⟨143,5,[w 1008,w 49,w 51,w 39,w 26,w 38],hints 0xdd69a66c0dd6466aa6a664633f0dd33333315c68218615c15c0dd17615c15c3c716415c64a69a6fa64a0dd1760d90d964664a64a6a61fd15c64a15c4ae69a4b269a0dd1760dd1764b26464ae64664815c0c40c457a64a⟩,
⟨143,6,[w 49,w 51,w 39,w 26,w 396,w 38],hints 0x4ae6ea6ea4b269a69a4b26ea6ea4ae69a69a0dd6ea0dd67569a69a6756ea66c0dd69a0dd57a57a1760dd57a0dd64669a6466a66ea6aa6a669a6a66466ea6466a64ae6a66464b26466464ae6466a64b26a66a633f33f6460dd0dd64633f3336a60dd33315c6ea15c67f69a68267f6ea18615c69a15c15c1c415c64857c6486481bd64815c57c15c15c21715c6480dd0dd64821721115c0dd15c15c64615c3c16a63c73c164616415c6a615c64a6ea64a6fa69a69a6fa6ea6fa64a69a64a57a57a0c464a57a0c457a0dd0dd64a57a64a57a57a0d96fa64664664a6a664a64a64664a6fa6a66a67af64864864a15c15c64a64864a1b815c15c⟩,
⟨143,5,[w 1027,w 49,w 51,w 39,w 26,w 38],hints 0xdd69a66c0dd6466aa6a664633f0dd33333315c68218615c15c0dd16f15c15c3c716415c64a69a6fa64a0dd1760dd17664664a64a6a664715c64a15c4ae69a4b269a0dd1760dd1764b26464ae64657a15c64815c0c40c4⟩,
⟨143,6,[w 49,w 29,w 51,w 39,w 26,w 38],hints 0xdd6ea0dd67569a69a6756ea66c0dd69a0dd64669a6466a66ea6aa6a669a6a66466ea6466a633f33f6460dd0dd64633f3336a60dd33315c6ea15c67f69a68267f6ea18615c69a15c15c57c15c57c0dd0dd57c57c16f15c64615c3c16a63c73c164616415c6a615c4ae6ea6ea4b269a69a4b26ea6ea4ae69a69a57c57c17657a0dd0dd4b26466464ae6a66a64ae6466464b26a66a657c57c64857a15c15c0c46ea0c467069a6716706ea0f00c469a0c40c40dd0c464a6b264a64a0dd0d90c46b20c40c46460c43246a63263246460cf0c46a60c40c47510c464a15c15c64a1bc64a0c415c0c40c457a0c464a1c664a64a57a64a0c41b60c4⟩,
⟨143,5,[w 1172,w 49,w 51,w 39,w 26,w 38],hints 0xdd69a66c0dd6466aa6a664633f0dd33333364869a6f96481760dd16f16f6466486486a60c46710f00c40c41760dd0c40c43260cf0c40c41fd6480c44ae69a4b269a1760dd1760dd4b26464ae64615c15c57a64864a0c4⟩,
⟨143,6,[w 49,w 51,w 39,w 26,w 431,w 38],hints 0x4ae6ea6ea4b269a69a4b26ea6ea4ae69a69a1766ea17668569a69a6856ea67c17669a17657c57c0dd17657a0dd64669a6466a66ea6aa6a669a6a66466ea6466a64ae6a66464b26466464ae6466a64b26a66a63e03e06461761766463e03d46a61763d46486ea6486f969a69a6f96ea6f964869a64857c57c15c64857a15c57c17617664857c64857c57c16f6f96466466486a66486486466486f96a66a60c46ea0c467069a6716706ea0f00c469a0c40c41c80c464a57a64a64a1bd64a0c457a0c40c42170c464a17617664a2172140c41760c40c46460c43246a63263246460cf0c46a60c40c46480c464a7af64a64a64864a0c41b90c4⟩,
⟨143,7,[w 49,w 51,w 39,w 26,w 38],hints 0x4ae0dd6ea0dd4b267569a69a4b26756ea66c4ae0dd69a0dd4ae64669a6464ae6a66ea6aa4ae6a669a6a64ae6466ea6464ae6a633f33f4b26460dd0dd4ae64633f3334b26a60dd3334ae15c6ea15c4b267f69a6824b267f6ea1864ae15c69a15c57c15c17615c57c6480dd0dd1c964817616f1c715c0dd15c4b215c64615c4ae3c16a63c74ae3c16461644b215c6a615c4ae0c46ea0c44b267069a6714b26706ea0f04ae0c469a0c457a0c40dd0c457a64a1761761c564a0dd0d91c30c41760c44b20c46460c44ae3246a63264ae3246460cf4b20c46a60c45860c46480c458664a15c15c1c064a64864a1ba0c415c0c4⟩,
⟨144,5,[w 41,w 47,w 40,w 11,w 752,w 42],hints 0x69a4b469a4ac5af69a5bf5af6415af6466a66a66464ac6466464b461e5af5b45b464869a6f964857a6481561565eb5af6485af6466486486a615c68218b15c15c5b95b915c15c5b95b915c15c3c716915c15a15c15c5b9⟩,
⟨144,5,[w 284,w 41,w 47,w 40,w 11,w 42],hints 0x64169a6526416466a66a66466416466466a664869a6f96486416486488026466486486a615c68218b15c15c5b95b915c15c3c716915c15a15c15c5b969a6ea69a6ea5af5af6a66466a66461561566aa15c⟩,
⟨144,5,[w 453,w 41,w 27,w 40,w 11,w 42],hints 0x5af69a5bf5af6466a66a664661e5af5b45b464869a6f96486415af6466486486a615c68218415c15c5f117315c15c3c716215c15c5f15f115c15618667f1561568025af1561561643c11567ad1565b915c⟩
]
def nb13 : Array Node := #[
⟨144,6,[w 453,w 41,w 47,w 40,w 11,w 42],hints 0x5af6ea5af6d969a69a6d96ea5bf5af69a5af64669a6466a66ea6a66a669a6a66466ea6466a661e61e6465af5af64661e5b46a65af5b46486ea6486f969a69a6f96ea6f964869a6488026416416485af5af6486416481cd5af5af6f96466466486a66486486466486f96a66a615c69a15c6826ea68268269a18b15c6ea15c15c5af15c5f16415f15f15af5af15c64115c15c6a615c3c76463c73c76a616915c64615c58a58a15a15c58a15c58a6486484ac69a69a4b46ea6ea4b469a69a4ac6ea6ea57a5af5af1cc6416411cb5af5af57a6416414b46a66a64ac6466464ac6a66a64b464664658a58a15657a64815658a58a5b957a15c15c⟩,
⟨144,5,[w 59,w 41,w 47,w 40,w 11,w 42],hints 0x5af69a5bf5af6466a66a664661e5af5b45b415667f1861561565af8511561563c116415615c68218b15c15c5b95b915c15c3c716915c15a15c15c5b96ea69a6ea69a6415af6466a66466a66481565f115c⟩,
⟨144,5,[w 41,w 1050,w 47,w 40,w 11,w 42],hints 0x64169a6526416466a66a66466416466466a615667f18615615663e6411561563c11641564ac69a4b469a5af5af4b46464ac64657a15664815615c68218b15c15c5b95b915c15c3c716915c15a15c15c5b915c5b95b915c⟩,
⟨144,5,[w 56,w 41,w 40,w 11,w 246,w 42],hints 0x15667f18615664169a6526415af1566466a66a66463c11561641566416466466a65b96aa6aa5b915a15a1566aa6aa5b91731735b96235f35b964869a6f964874f1566416486488516466486486a615c15c⟩,
⟨144,6,[w 56,w 41,w 47,w 40,w 11,w 42],hints 0x5af6ea5af6d969a69a6d96ea5bf5af69a5af64669a6466a66ea6a66a669a6a66466ea6466a661e61e6465af5af64661e5b46a65af5b41566ea15667f69a67f67f6ea18615669a1561566411568515af5af1d26416411565af1561566461563c16a63c13c16461641566a61565b969a5b96aa6ea6aa6aa69a6aa5b96ea5b96aa5af5b85b96415b95b95af5b96aa6416415b96a65b96236466236236a65bd5b96465b958a58a15a58a1561565b958a5b94ac6ea6ea4b469a69a4b46ea6ea4ac69a69a1d064164157a5af5af57a6416411cf5af5af4b46466464ac6a66a64ac6466464b46a66a658a58a64857a15615658a58a15c57a5b915c⟩,
⟨144,5,[w 41,w 47,w 754,w 40,w 11,w 42],hints 0x64169a6526416466a66a66466416466466a669a4b469a4ac64157a5af5af6464ac6464b415667f1861561565eb6411561563c116415664815615c68218b15c15c5b95b915c15c3c716915c5b915c15c5b915615c15c5b9⟩,
⟨144,5,[w 368,w 41,w 27,w 47,w 40,w 42],hints 0x6466a66a664615667f1861561563c116415664169a6526416466416466a66481565b96dc5be5b95b96235b35b91565f11565b95b95f15f15b95af5bf69a5af5b45b461e5af1568021565af84f5af15c15c⟩,
⟨144,6,[w 368,w 41,w 47,w 40,w 11,w 42],hints 0x6416ea6416f169a69a6f16ea65264169a64164669a6466a66ea6a66a669a6a66466ea6466a66416416466f16466466416466a66f16a61566ea15667f69a67f67f6ea18615669a1561566411566488026486486416481561d61561566461563c16a63c13c16461641566a61565b969a5b96dc6ea6dc6dc69a69a5b96ea5b957a57a5b85b957a5b957a6416415b96a65b96236466236236a65bd5b96465b95b91561565f16485f15f11561565b96485b94ac69a69a4b46ea6ea4b469a69a4ac6ea6ea57a57a5af57a6415af4b46a66a64ac6466464ac6a66a64b46466465801561561cc6486481d515615658064864857a57a15c57a5b915c⟩,
⟨144,5,[w 757,w 41,w 47,w 40,w 11,w 42],hints 0x5af69a5bf5af6466a66a664661e5af5b45b464869a6f964863e5af6485af6466486486a615c68218b15c15c5b95b915c15c3c716915c5b915c15c5b94ac69a4b469a57a5af6415af4b46464ac64615615615c5b915c5b9⟩,
⟨144,5,[w 31,w 41,w 47,w 40,w 246,w 42],hints 0x5af69a5bf5af6466a66a664661e5af5b45b464869a6f96481561566466486486a615c6825f815c5b815c15c6aa15c3c716915c6aa15c15c5b164169a6526418005af6466416466a66486416488515b915c⟩,
⟨144,6,[w 31,w 41,w 47,w 40,w 11,w 42],hints 0x5af6ea5af6d969a69a6d96ea5bf5af69a5af64669a6466a66ea6a66a669a6a66466ea6466a661e61e6465af5af64661e5b46a65af5b41566ea15667f69a67f67f6ea18615669a1561568511566485af5af6481d96481565af1561566461563c16a63c13c16461641566a615615c69a15c6826ea68268269a18b15c6ea15c57a57a5b857a5af5af15c57a15c15c6a615c3c76463c73c76a616915c64615c6aa15615a15c64815c15c15615c6aa6486484ac6ea6ea4b469a69a4b46ea6ea4ac69a69a57a57a64157a5af5af4b46466464ac6a66a64ac6466464b46a66a61d86486485801561565806486481cf15615657a57a5b957a15c15c⟩,
⟨144,5,[w 41,w 47,w 1062,w 40,w 11,w 42],hints 0x5af69a5bf5af6466a66a664661e5af5b45b469a4b469a4ac5af6415af74d6464ac6464b415667f1861561565af7ad1561563c116415664815615657a5f16ea69a5f15af5f15af1795f16466a65f115c15c1565f11565bb⟩,
⟨144,6,[w 41,w 27,w 47,w 40,w 11,w 42],hints 0x5af6ea5af6d969a69a6d96ea5bf5af69a5af64669a6466a66ea6a66a669a6a66466ea6466a661e61e6465af5af64661e5b46a65af5b41566ea15667f69a67f67f6ea18615669a1561565801565805af5af5805805801566461563c16a63c13c16461641566a61564ac6ea6ea4b469a69a4b46ea6ea4ac69a69a58058064157a5af5af4b46466464ac6a66a64ac6466464b46a66a658058064857a15615615c69a15c6826ea68268269a18b15c6ea15c15c5af15c5b91d65b95b95af5b915c74d15c15c6a615c3c76463c73c76a616915c64615c5b915615a15c1cd15c15c15615c5b97525b915c1cf15c5f157a5f15f11db5f115c57a15c⟩,
⟨144,5,[w 758,w 41,w 47,w 40,w 11,w 42],hints 0x64169a6526416466a66a66466416466466a664869a6f964864164864874f6466486486a669a6aa6aa6ea6aa6416b36416a66466aa6466aa6486ac6484ac69a4b469a5af5af7ab6414b46464ac64615615657a64815c15c⟩,
⟨144,6,[w 41,w 47,w 40,w 11,w 246,w 42],hints 0x4ac6ea6ea4b469a69a4b46ea6ea4ac69a69a6416ea6416f169a69a6f16ea65264169a6415805805af64157a5af64669a6466a66ea6a66a669a6a66466ea6466a64ac6a66464b46466464ac6466a64b46a66a66416416466f16466466416466a66f16a66486ea6486f969a69a6f96ea6f964869a64858058015664857a1565806416416485806485805805806f96466466486a66486486466486f96a66a615c69a15c6826ea68268269a18b15c6ea15c6aa57a6aa15c1cc15c15c57a15c6aa1dd6aa15c1d915c5b96415b95b97ab5b915c64115c15c6a615c3c76463c73c76a616915c64615c5b91d25b915c64815c15c7b015c5b96485b9⟩,
⟨144,7,[w 41,w 47,w 40,w 11,w 42],hints 0x4ac5af6ea5af4b46d969a69a4b46d96ea5bf4ac5af69a5af4ac64669a6464ac6a66ea6a64ac6a669a6a64ac6466ea6464ac6a661e61e4b46465af5af4ac64661e5b44b46a65af5b44ac1566ea1564b467f69a67f4b467f6ea1864ac15669a1565801566411565806485af5af1de6486416481dc1565af1564b41566461564ac3c16a63c14ac3c16461644b41566a61564ac15c69a15c4b46826ea6824b468269a18b4ac15c6ea15c1da15c5af15c1d75b96415b957a5b95af5b957a15c64115c4b415c6a615c4ac3c76463c74ac3c76a61694b415c64615c1d35b915615a1ce15c64815c58a15c15615c58a5b96485b9⟩,
⟨145,5,[w 37,w 48,w 43,w 10,w 1107,w 34],hints 0x69a4b669a4b05c569a5d65c56405c56466a66a66464b06466464b66315c55ca5ca64a69a6fa64a57c64a0c20c25eb5c564a5c564664a64a6a60c46710f20c40c45d15d10c40c45d15d10c40c43260d10c40c00c40c45d1⟩,
⟨145,5,[w 284,w 37,w 48,w 43,w 10,w 34],hints 0x64069a6516406466a66a66466406466466a664a69a6fa64a64064a64a80264664a64a6a60c46710f20c40c45d15d10c40c43260d10c40c00c40c45d169a6ea69a6ea5c55c56a66466a66460c20c26aa0c4⟩,
⟨145,5,[w 366,w 37,w 27,w 43,w 10,w 34],hints 0x5c569a5d65c56466a66a66466315c55ca5ca64a69a6fa64a6405c564664a64a6a60c46710ee0c40c45f10e00c40c43260cd0c40c45f15f10c40c20f06700c20c28025c50c20c20cf3240c27ad0c25d10c4⟩,
⟨145,6,[w 366,w 37,w 48,w 43,w 10,w 34],hints 0x5c56ea5c56e069a69a6e06ea5d65c569a5c564669a6466a66ea6a66a669a6a66466ea6466a66316316465c55c56466315ca6a65c55ca64a6ea64a6fa69a69a6fa6ea6fa64a69a64a80264064064a5c55c564a64064a1e25c55c56fa64664664a6a664a64a64664a6fa6a66a60c469a0c46716ea67167169a0f20c46ea0c40c45c50c45f16405f15f15c55c50c46400c40c46a60c43266463263266a60d10c46460c458c58c0c00c458c0c458c64a64a4b069a69a4b66ea6ea4b669a69a4b06ea6ea57c5c55c51e16406401e05c55c557c6406404b66a66a64b06466464b06a66a64b664664658c58c0c257c64a0c258c58c5d157c0c40c4⟩,
⟨145,5,[w 59,w 37,w 48,w 43,w 10,w 34],hints 0x5c569a5d65c56466a66a66466315c55ca5ca0c26700f00c20c25c58510c20c23240cf0c20c46710f20c40c45d15d10c40c43260d10c40c20c40c45d16ea69a6ea69a6405c56466a66466a664a0c25f10c4⟩,
⟨145,5,[w 37,w 781,w 48,w 43,w 10,w 34],hints 0x64069a6516406466a66a66466406466466a60c26700f00c20c263e6400c20c23240cf0c24b069a4b669a5c55c54b66464b064657c0c264a0c20c46710f20c40c45d15d10c40c43260d10c40c20c40c45d10c45d15d10c4⟩,
⟨145,5,[w 58,w 37,w 43,w 10,w 257,w 34],hints 0xc26700f00c264069a6516405c50c26466a66a66463240c20cf0c26406466466a65d16aa6aa5d10c20c00c26aa6aa5d10e00e05d16365f45d164a69a6fa64a74f0c264064a64a85164664a64a6a60c40c4⟩,
⟨145,6,[w 58,w 37,w 48,w 43,w 10,w 34],hints 0x5c56ea5c56e069a69a6e06ea5d65c569a5c564669a6466a66ea6a66a669a6a66466ea6466a66316316465c55c56466315ca6a65c55ca0c26ea0c267069a6706706ea0f00c269a0c20c26400c28515c55c51e96406400c25c50c20c26460c23246a63243246460cf0c26a60c25d169a5d16aa6ea6aa6aa69a6aa5d16ea5d16aa5c55d05d16405d15d15c55d16aa6406405d16a65d16366466366366a65d45d16465d158c58c0c058c0c20c25d158c5d14b06ea6ea4b669a69a4b66ea6ea4b069a69a1e764064057c5c55c557c6406401e55c55c54b66466464b06a66a64b06466464b66a66a658c58c64a57c0c20c258c58c0c457c5d10c4⟩,
⟨145,5,[w 37,w 48,w 1149,w 43,w 10,w 34],hints 0x64069a6516406466a66a66466406466466a669a4b669a4b064057c5c55c56464b06464b60c26700f00c20c25eb6400c20c23240cf0c264a0c20c46710f20c40c45d15d10c40c43260d10c45d10c40c45d10c20c40c45d1⟩,
⟨145,5,[w 432,w 37,w 27,w 48,w 43,w 34],hints 0x6466a66a66460c26700f00c20c23240cf0c264069a6516406466406466a664a0c25d16e35d55d15d16365c95d10c25f10c25d15d15f15f15d15c55d669a5c55ca5ca6315c50c28020c25c58505c50c40c4⟩,
⟨145,6,[w 432,w 37,w 48,w 43,w 10,w 34],hints 0x6406ea6406f069a69a6f06ea65164069a64064669a6466a66ea6a66a669a6a66466ea6466a66406406466f06466466406466a66f06a60c26ea0c267069a6706706ea0f00c269a0c20c26400c264a80264a64a64064a0c21ec0c20c26460c23246a63243246460cf0c26a60c25d169a5d16e36ea6e36e369a69a5d16ea5d157c57c5d05d157c5d157c6406405d16a65d16366466366366a65d45d16465d15d10c20c25f164a5f15f10c20c25d164a5d14b069a69a4b66ea6ea4b669a69a4b06ea6ea57c57c5c557c6405c54b66a66a64b06466464b06a66a64b66466465800c20c21e164a64a1eb0c20c258064a64a57c57c0c457c5d10c4⟩,
⟨145,5,[w 1121,w 37,w 48,w 43,w 10,w 34],hints 0x5c569a5d65c56466a66a66466315c55ca5ca64a69a6fa64a63e5c564a5c564664a64a6a60c46710f20c40c45d15d10c40c43260d10c45d10c40c45d14b069a4b669a57c5c56405c54b66464b06460c20c20c45d10c45d1⟩,
⟨145,5,[w 29,w 37,w 48,w 43,w 257,w 34],hints 0x5c569a5d65c56466a66a66466315c55ca5ca64a69a6fa64a0c20c264664a64a6a60c46715f70c45d00c40c46aa0c43260d10c46aa0c40c45c664069a6516408015c56466406466a664a64064a8515d10c4⟩,
⟨145,6,[w 29,w 37,w 48,w 43,w 10,w 34],hints 0x5c56ea5c56e069a69a6e06ea5d65c569a5c564669a6466a66ea6a66a669a6a66466ea6466a66316316465c55c56466315ca6a65c55ca0c26ea0c267069a6706706ea0f00c269a0c20c28510c264a5c55c564a1ef64a0c25c50c20c26460c23246a63243246460cf0c26a60c20c469a0c46716ea67167169a0f20c46ea0c457c57c5d057c5c55c50c457c0c40c46a60c43266463263266a60d10c46460c46aa0c20c20c464a0c40c40c20c46aa64a64a4b06ea6ea4b669a69a4b66ea6ea4b069a69a57c57c64057c5c55c54b66466464b06a66a64b06466464b66a66a61ee64a64a5800c20c258064a64a1e50c20c257c57c5d157c0c40c4⟩,
⟨145,5,[w 37,w 48,w 901,w 43,w 10,w 34],hints 0x5c569a5d65c56466a66a66466315c55ca5ca69a4b669a4b05c56405c574e6464b06464b60c26700f00c20c25c57ad0c20c23240cf0c264a0c20c257c5f16ea69a5f15c55f15c50e35f16466a65f10c40c40c25f10c25d2⟩,
⟨145,6,[w 37,w 27,w 48,w 43,w 10,w 34],hints 0x5c56ea5c56e069a69a6e06ea5d65c569a5c564669a6466a66ea6a66a669a6a66466ea6466a66316316465c55c56466315ca6a65c55ca0c26ea0c267069a6706706ea0f00c269a0c20c25800c25805c55c55805805800c26460c23246a63243246460cf0c26a60c24b06ea6ea4b669a69a4b66ea6ea4b069a69a58058064057c5c55c54b66466464b06a66a64b06466464b66a66a658058064a57c0c20c20c469a0c46716ea67167169a0f20c46ea0c40c45c50c45d11ec5d15d15c55d10c474e0c40c46a60c43266463263266a60d10c46460c45d10c20c20c41e20c40c40c20c45d17535d10c41e50c45f157c5f15f11f15f10c457c0c4⟩
]
def nb14 : Array Node := #[
⟨145,5,[w 727,w 37,w 48,w 43,w 10,w 34],hints 0x64069a6516406466a66a66466406466466a664a69a6fa64a64064a64a74f64664a64a6a669a6aa6aa6ea6aa6406b46406a66466aa6466aa64a6ab64a4b069a4b669a5c55c57ac6404b66464b06460c20c257c64a0c40c4⟩,
⟨145,6,[w 37,w 48,w 43,w 10,w 257,w 34],hints 0x4b06ea6ea4b669a69a4b66ea6ea4b069a69a6406ea6406f069a69a6f06ea65164069a6405805805c564057c5c564669a6466a66ea6a66a669a6a66466ea6466a64b06a66464b66466464b06466a64b66a66a66406406466f06466466406466a66f06a664a6ea64a6fa69a69a6fa6ea6fa64a69a64a5805800c264a57c0c258064064064a58064a5805805806fa64664664a6a664a64a64664a6fa6a66a60c469a0c46716ea67167169a0f20c46ea0c46aa57c6aa0c41e10c40c457c0c46aa1f36aa0c41ef0c45d16405d15d17ac5d10c46400c40c46a60c43266463263266a60d10c46460c45d11e95d10c464a0c40c47b10c45d164a5d1⟩,
⟨145,7,[w 37,w 48,w 43,w 10,w 34],hints 0x4b05c56ea5c54b66e069a69a4b66e06ea5d64b05c569a5c54b064669a6464b06a66ea6a64b06a669a6a64b06466ea6464b06a66316314b66465c55c54b06466315ca4b66a65c55ca4b00c26ea0c24b667069a6704b66706ea0f04b00c269a0c25800c26400c258064a5c55c51f564a64064a1f20c25c50c24b60c26460c24b03246a63244b03246460cf4b60c26a60c24b00c469a0c44b66716ea6714b667169a0f24b00c46ea0c41f00c45c50c41ed5d16405d157c5d15c55d157c0c46400c44b60c46a60c44b03266463264b03266a60d14b60c46460c41ea5d10c20c21e40c464a0c458c0c40c20c458c5d164a5d1⟩,
⟨146,5,[w 59,w 7,w 14,w 19,w 15,w 23],hints 0x5ff69a6ea5ff6046aa6a66046096096046a615c68218615c15c5d117115c15c3c716415c15f68367815f15f5ff5c815f15f3ca3bc15f60a15c15815c6ea69a6ea69a6425ff64660464660464815c5d215f⟩,
⟨146,5,[w 730,w 7,w 14,w 19,w 15,w 23],hints 0x64269a6536426046aa6a66046426046046a615c68218615c15c5ce5ce15c15c3c716415c15f68367815f15f17960a15f15f3ca3bc15f60a15c15815c4a869a54669a5ff5ff6046466046465ce15c5ce15c60a15f5d215f⟩,
⟨146,5,[w 33,w 7,w 192,w 19,w 15,w 23],hints 0x5ff69a6535ff6046aa6a66046096096046a615c68218615c15c5d117115c15c3c716415c1581886801581581735cf1581581663c315860a15c64869a6f96486425ff6485ff64660464860459815c15f158⟩,
⟨146,5,[w 33,w 14,w 192,w 19,w 15,w 23],hints 0x5ff69a6535ff6046aa6a66046096096046a660a69a69b60a6425ff6006006466046056051586801881581585cf1731581583c316615815c15c15f68367815f15f5d25c815f15f3ca3bc15f59815f648158⟩,
⟨146,5,[w 36,w 33,w 14,w 19,w 15,w 23],hints 0x5ff69a6535ff6466ea69a6465ff6465ff6f615c68218615c15c5d117115c15c3c116615c15f68367815f15f5d25c815f15f16c64615f64815c60a69b69a60a6006005ff6426056053c315c3c115c3ca15f⟩,
⟨146,6,[w 33,w 7,w 14,w 19,w 15,w 23],hints 0x5ff6ea5ff6f269a69a6f26ea6535ff69a5ff60469a6046a66ea6aa6a669a6a66046ea6046a65ff6096046f26096045ff6046a66f26a615c6ea15c67f69a68267f6ea18615c69a15c15c64215c5ce5ff5d15ce64217115c5ff15c15c64615c3c16043c73c164616415c60415c60a6ea60a6ab69a69a6ab6ea69b60a69a60a6ab64264260a5ff5ff60a6426006ab5ff6001ff64664660a60460460a6466057f460460560a59860a59815c15c1fe1fc1584a86ea6ea4c069a69a4c06ea6ea4a869a69a1fa64264257a5ff5ff57a6426421f85ff5ff5886466464a86046044a864664658860460459859864857a15c15c59859815f57a60a15f⟩,
⟨146,5,[w 7,w 44,w 192,w 19,w 15,w 23],hints 0x5ff69a6ea5ff6046aa6a66046096096046a615c68218615c15c5ff17115c15c3c716415c64869a6f96486425ff6466046486045ce15c1581886801581581735d21581581663c315860a15c1585d25cf158⟩,
⟨146,5,[w 7,w 14,w 733,w 19,w 15,w 23],hints 0x5ff69a6535ff6046aa6a66046096096046a64a869a4c069a6425ff6425ff64660415c68218615c15c5d117115c15c60416415c15c3c164815c15f68367815f15f5d25c815f15f3ca3ca15f15f3ca3ca15f64815c15815c⟩,
⟨146,5,[w 124,w 7,w 14,w 19,w 15,w 23],hints 0x5ff69a6535ff6466ea69a6465ff6465ff6f615c68218615c15c5d117115c15c3c764815c15f68367815f15f5d25c815f15f3ca3bc15f64815c15815c69a6ea69a6ea5ff6425ff6426046043c115c60a15f⟩,
⟨146,6,[w 7,w 14,w 192,w 19,w 15,w 23],hints 0x5ff6ea5ff6f269a69a6f26ea6535ff69a5ff60469a6046a66ea6aa6a669a6a66046ea6046a65ff6096046f26096045ff6046a66f26a64a86ea6ea4c069a69a4c06ea6ea4a869a69a57a6426424bc5ff5ff4bc64264257a5ff5ff2066466465886046045886466462056046046486ea6486f969a69a6f96ea6f964869a6487b16426426485ff5ff6486426482035ff5ff6f96466466486046046486466486f960460459859815c64857a15c15f6ea15f68369a6836836ea67815f69a15f15f64215f5d25ff5d25d26425c815f5ff15f15f64615f3ca6043ca3ca6463bc15f60415f59859860a15f57a15f59864864815f59815f1fe1fc158⟩,
⟨146,5,[w 33,w 7,w 14,w 19,w 15,w 23],hints 0x5ff69a6535ff6046aa6a66046096096046a615c68218615c15c5d117115c15c3c716415c60a69a69b60a6425ff60060064660460560560a15c1586ea69a6ea69a6425ff6425ff64660464660464815c15f15f⟩,
⟨146,5,[w 7,w 14,w 192,w 19,w 15,w 23],hints 0x5ff69a6535ff6046aa6a66046096096046a66ea69a6ea69a6425ff6425ff64660464660464869a6f96486425ff6485ff64660464860415c15c15f68367815f15f5d25c815f15f3ca3bc15f60a15f64815f158⟩,
⟨146,5,[w 7,w 14,w 19,w 15,w 957],hints 0x5ff6ea5ff6f269a69a6f26ea6535ff69a5ff60469a6046a66ea6aa6a669a6a66046ea6046a65ff6096046f26096045ff6046a66f26a615c6ea15c67f69a68267f6ea64815c69a15c15c64215c5ce5ff5d15ce64217115c5ff15c15c64615c3c16043c73c164616415c60415c15f6ea15f68369a60a6836ea67815f69a15f15f64215f5d25ff5d25d26425c815f5ff15f15f64615f3ca6043ca3ca6463bc15f60415f69b6f969b15f15c15c15f6f915f69b15c15c⟩,
⟨146,6,[w 735,w 7,w 14,w 19,w 15,w 23],hints 0x5ff6ea5ff6f269a69a6f26ea6535ff69a5ff60469a6046a66ea6aa6a669a6a66046ea6046a65ff6096046f26096045ff6046a66f26a615c6ea15c67f69a68267f6ea18615c69a15c15c64215c5ce5ff5d15ce64217115c5ff15c15c64615c3c16043c73c164616415c60415c15f6ea15f68369a6836836ea67815f69a15f15f64215f5d25ff5d25d26425c815f5ff15f15f64615f3ca6043ca3ca6463bc15f60415f5985986ad15f59815f59815c15c4a85984a859869a69a4c059820c59869a69a58c59858c57a5ff5ff57a59857a58c5ff5ff5885985885986046044a85984a858860460420b59864857a15c15c20959860a57a15f15f⟩,
⟨146,5,[w 7,w 14,w 19,w 15,w 942],hints 0x5ff6ea5ff6f269a69a6f26ea6535ff69a5ff60469a6046a66ea6aa6a669a6a66046ea6046a65ff6096046f26096045ff6046a66f26a66486ea15c18669a15c1866ea18664869a6481866426426485ff5ff6486426481865ff5ff18664664664860460464864664818660460460a6ea60a68369a6836836ea15f60a69a15f68364264260a5ff5ff60a6426006835ff60068364664660a60460460a64660568360460560a64860a68318618668364864860a18660a⟩,
⟨146,5,[w 294,w 36,w 14,w 19,w 15,w 23],hints 0x5ff69a6535ff6466ea69a6465ff6465ff6f664869a6f96486425ff6485ff6466486486f960a69b69a60a6006005ff64260560560a6486ad60a15f67868315f15f5c85d215f15f64616c15f15c15c15f3ca58815f⟩,
⟨146,5,[w 294,w 7,w 44,w 19,w 15,w 23],hints 0x5ff69a6ea5ff6046aa6a66046096096046a664869a6f96486425ff64660464860460a69a69d60a6ab5ff60260264660460560560a6f864860a15c68218615c15c5ff17115c15c3c716415c15c5ce57a15c15815c⟩,
⟨146,6,[w 294,w 7,w 14,w 19,w 15,w 23],hints 0x5ff6ea5ff6f269a69a6f26ea6535ff69a5ff60469a6046a66ea6aa6a669a6a66046ea6046a65ff6096046f26096045ff6046a66f26a66486ea6486f969a69a6f96ea6f964869a6488556426426485ff5ff6486426482135ff5ff6f96466466486046046486466486f960460460a6ea60a6ab69a69a6ab6ea69b60a69a60a6ab64264260a5ff5ff60a6426006ab5ff60021264664660a60460460a6466057446046055985986ad59864864860a59860a4a85984a859869a69a4c059821059869a69a57a59857a58c5ff5ff58c59858c57a5ff5ff58e59858e58860460458859858859860460420959815c57a64815c20b59815f57a60a15f⟩,
⟨146,5,[w 7,w 14,w 738,w 19,w 15,w 23],hints 0x5ff69a6535ff6466ea69a6465ff6465ff6f669a4c069a4a85ff4bc5ff74d6046046465883c169a6ea3c13c15ff6423c16463c116416415c15c15f68367815f15f5d25c815f15f3ca3bc15f58815f15f60a6ad15f15f3c1⟩,
⟨146,4,[w 36,w 7,w 14,w 15,w 180],hints 0x5ff5ff64669a15c64864815c15c5d117115c15f68364615f15f5d25cc15f64815c15815c6046046a664660d60d6af64f3c715c16415c3bc15f⟩,
⟨146,5,[w 36,w 7,w 14,w 173,w 15,w 23],hints 0x6ea69a6f669a64669a2186465ff5ff15c68218615c15c5d117115c15c64864815c15f68367b15f15f5d25cc15f15f58864615f64815c15815c6aa6aa6a66ea6a66f66af6a660460457a6463c715c16415c3bc15f⟩,
⟨146,6,[w 36,w 7,w 14,w 19,w 15,w 23],hints 0x5ff6ea5ff6f269a69a6f26ea6535ff69a5ff64669a6464a86ea6ea4a869a69a6466ea6464a85ff5ff6466f26466465ff5ff2196f26f615c6ea15c67f69a68267f6ea18615c69a15c15c64215c5ce5ff5d15ce64217115c5ff15c15c64615c3c14a83c13c16463c115c84215c15f6ea15f68369a6836836ea67815f69a15f15f64215f5d25ff5d25d26425c815f5ff15f58858816c58864664615f58815f21264864815f15c15c15f6481581ff15c15c4a869a69a4a86ea6ea4a869a69a4a86ea6ea57a5ff5ff4bc6426424bc5ff5ff57a64264258858860457a64660458e3c13c120615c15c2163c13c158e15c15c5885883ca57a15f15f⟩,
⟨146,5,[w 607,w 7,w 14,w 19,w 15,w 23],hints 0x5ff69a6ea5ff6046aa6a66046096096046a664869a6f96486405ff6485ff64660464860415f68367815f15f5ff5c815f15f3ca3bc15f60a15f15f60a4a869a4c069a57a5ff6425ff8416044a860415c15c15f60a15f5d2⟩,
⟨146,4,[w 31,w 7,w 14,w 19,w 180],hints 0x6096095ff6ea15c5ff64815c15c3c716415c15f5ff60015f15f3ca3bc15f64815c15815c6425ff6535ff64f60d65360d64815c64815c5d215f⟩,
⟨146,5,[w 31,w 7,w 14,w 173,w 19,w 23],hints 0x6aa6aa6a66ea5ff69a21c5ff60960915c6825d615c15c3c716415c15c5ff64815c15f68367815f15f3ca3bc15f15f5ff60015f64815c15815c6ea69a6f269a6f26a66f66a66425ff57a5ff64815c64815c5d215f⟩,
⟨146,6,[w 31,w 7,w 14,w 19,w 15,w 23],hints 0x5ff6ea5ff4bc69a69a4bc6ea6ea5ff69a5ff60469a6046a66ea6aa6a669a6a66046ea6046a65ff6096044bc6096045ff6046a621d6a615c6ea15c67f69a68267f6ea18615c69a15c15c75315c5ce5ff5d15ce4bc17115c5ff15c15c64615c3c16043c73c164616415c60415c15f6ea15f68369a6836836ea67815f69a15f15f57a15f57a5ff5ff57a57a5c815f64615f3ca6043ca3ca6463bc15f60415f6ab64864815f15c15c15f6481586ab15c15c4a86ea6ea4bc69a69a4bc6ea6ea4a869a69a57a57a64257a5ff5ff5886466464a86046044a864664658860460421b64864858c15c15c58c6486481f815c15c57a57a5d257a15f15f⟩,
⟨146,5,[w 7,w 756,w 14,w 19,w 15,w 23],hints 0x5ff69a6535ff6046aa6a66046096096046a615c69a18615c15c5d117115c15c3c716415c6ea69a6ea69a6425ff6425ff64660464660464815c60a68367860a6425ff60060064660460560560a15c15815c15f15f68360a⟩,
⟨146,5,[w 729,w 7,w 14,w 19,w 15,w 23],hints 0x5ff6f26535ff6046a66a66046096096046a615c6826ea15c15c5d117115c15c3c716415c15f68367815f15f5d25c815f15f3ca3bc15f6ab15c15f15c69a69a5986ea74d5ff4bc5ff6a66046a660464815c60a15f6ab15f⟩,
⟨146,6,[w 7,w 14,w 19,w 15,w 23,w 965],hints 0x4c04a869a6ea57a69a5ff4bc5ff64257a6426424bc6425ff57a5ff5ff6ea5ff6f24bc6f26f26ea6535ff4a85ff6045886046464a86466465886466044a86046044a86046a66ea6a66a64a86a66046ea6046a65ff6096046f26096045ff6046a66f26a615c22015c6485986486484c064815c21f15c15c6ea15c67f4c067f67f6ea67f15c4a815c15c64215c5ce5ff5d15ce64217115c5ff15c15c64615c3c16043c73c164616415c60415c4a84a815f68357a15f4a86ea6ea6834c06834a84a86786836426427195ff5ff7196426426835ff5ff6836466466ab6046046ab6466466836046046ab64864868315c15c6836486486ab15c15c⟩
]
def nb15 : Array Node := #[
⟨146,5,[w 7,w 14,w 728,w 19,w 15,w 23],hints 0x5ff69a6535ff6046aa6a66046096096046a66ea69a6ea69a6425ff6425ff64660464660464869a6ea6486425ff6485ff64660464860415c15c15f68367815f15f5d25c815f15f3ca3bc15f60a15f15f6ab64815f158158⟩,
⟨146,5,[w 7,w 1042,w 14,w 19,w 15,w 23],hints 0x5ff69a6f25ff6046aa6a66046096096046a664869a6586486425ff6485ff6466046486046ea69a59869a6f25ff6f25ff8416044a860415c15c60a68368360a6425ff60060064660460560560a68364860a60a68315f15f⟩,
⟨146,6,[w 395,w 7,w 14,w 19,w 15,w 23],hints 0x5ff4a85ff6f269a69a6f24bc6f25ff69a5ff60469a6046a64a86aa6a669a6a66044a86046a65ff6096046f26096045ff6046a66f26a615c4a815c67f69a68267f4c018615c69a15c15c64215c5ce5ff5d15ce64217115c5ff15c15c64615c3c16043c73c164616415c60415c4a84a818e6834c06834a869a69a6836426427195ff5ff7196426426835ff5ff6836466466ab6046046ab6466466836046046ab64864868315c15c6836486486ab15c15c4a84c06ea57a69a69a4bc64264257a5ff5ff57a6426424bc5ff5ff5886466464a86046044a864664658860460422564864859815c15c2236486484c015c15c4a84a815f57a68315f⟩,
⟨146,5,[w 7,w 808,w 14,w 19,w 15,w 23],hints 0x5ff69a6535ff6466ea69a6465ff6465ff6f615c68218615c15c5d117115c15c3c764815c69a4c069a4a85ff4bc5ff57a60460464684164815c3c115c60a69a69b60a6425ff60060064660a60560560a15c64815c15f15f⟩,
⟨146,4,[w 55,w 7,w 14,w 15,w 180],hints 0x5ff5ff64669a15c63364615c15c5d13cf15c15f60a60a15f15f5d25cc15f60a15c15815c6046046a664660d60d6af64f16415c60a15f60a15f⟩,
⟨146,5,[w 55,w 7,w 14,w 173,w 15,w 23],hints 0x6ea69a6f669a64669a22a6465ff5ff15c6823e615c15c5d13cf15c15c63364615c15f68367b15f15f5d25cc15f15f60a60a15f60a15c15815c6aa6aa6a66ea6a66f66af6a660460458c64616415c60a15f60a15f⟩,
⟨146,6,[w 55,w 7,w 14,w 19,w 15,w 23],hints 0x5ff6ea5ff6f269a69a6f26ea6535ff69a5ff64669a6464a86ea6ea4a869a69a6466ea6464a85ff5ff6466f26466465ff5ff22b6f26f615c6ea15c67f69a68267f6ea18615c69a15c15c64215c5ce5ff5d15ce64217115c5ff15c58e58e3c758e64664615c58e15c15f6ea15f68369a6836836ea67815f69a15f15f64215f5d25ff5d25d26425c815f5ff15f15f64615f3ca4a83ca3ca6463bc15f84115f60a6f960a15f15c15c15f6f915860a15c15c4a869a69a4a86ea6ea4a869a69a4a86ea6ea58c5ff5ff4bc6426424bc5ff5ff58c64264258e58e60457a64660458e58e3c157a15c15c58860a60a20615f15f22860a60a58815f15f⟩,
⟨146,5,[w 915,w 7,w 14,w 19,w 15,w 23],hints 0x5ff69a6ea5ff6046aa6a66046096096046a615c68218615c15c5d117115c15c3c716415c5d269a6de5d21795d25d25ff5d26046345d26f815c5d215c4a869a4c069a74d5ff6425ff5886044a860457a15c64815c15f15f⟩,
⟨146,4,[w 7,w 44,w 14,w 19,w 180],hints 0x6096095ff6ea15c5ff18615c15c3c716415c6425ff6535ff64f60d65360d5d115c15f5ff60015f15f3ca3bc15f60a15c15815c15f5d25c815f⟩,
⟨146,5,[w 7,w 44,w 14,w 173,w 19,w 23],hints 0x6aa6aa6a66ea5ff69a22f5ff60960915c68218615c15c3c716415c15c5ff58c15c6ea69a6f269a6f26a66f66a66425ff58c5ff5d115c15f68367815f15f3ca3bc15f15f5ff60015f60a15c15815c15f5d25c815f⟩,
⟨146,6,[w 7,w 44,w 14,w 19,w 15,w 23],hints 0x5ff6ea5ff4bc69a69a4bc6ea6ea5ff69a5ff60469a6046a66ea6aa6a669a6a66046ea6046a65ff6096044bc6096045ff6046a62306a615c6ea15c67f69a68267f6ea18615c69a15c15c58c15c58c5ff5ff58c58c17115c64615c3c16043c73c164616415c60415c4a86ea6ea4bc69a69a4bc6ea6ea4a869a69a58c58c64257a5ff5ff58e6466464a86046044a864664658e60460458c58c5ce57a15c15c15f6ea15f68369a6836836ea67815f69a15f15f74d15f5d25ff5d25d24bc5d215f5ff15f15f64615f3ca6043ca3ca6463bc15f60415f60a21360a15f15c15c15f20315860a15c15c15f57a15f5d222e5d25d257a5d215f1f815f⟩,
⟨146,5,[w 732,w 7,w 14,w 19,w 15,w 23],hints 0x5ff69a6535ff6046aa6a66046096096046a615c68218615c15c5d117115c15c3c716415c60a69a69b60a6425ff60060064660460560560a15c15815c6ea69a6ea69a6425ff6425ff64660464660464815c6f915c15f15f⟩,
⟨146,5,[w 671,w 7,w 14,w 19,w 15,w 23],hints 0x5ff6f26535ff6046a66a66046096096046a664867f1866486425ff6485ff64660464860460a6186ea60a6425ff60060064660460560560a67f64860a69a69a5986ea57a5ff4bc5ff6a66046a660415c15c67f64815f15f⟩,
⟨146,6,[w 7,w 14,w 19,w 15,w 23,w 755],hints 0x4c04a869a6ea57a69a5ff4bc5ff64258c6426424bc6425ff58c5ff5ff6ea5ff6f24bc6f26f26ea6535ff4a85ff60458e6046464a864664658e6466044a86046044a86046a66ea6a66a64a86a66046ea6046a65ff6096046f26096045ff6046a66f26a64a84a815c67f57a15c4a86ea6ea67f4c067f4a84a818667f6426426e25ff5ff6e264264267f5ff5ff67f64664673e60460473e64664667f60460460a23360a15f59815f15f4c015f60a23260a15f6ea15f6834c06836836ea67815f4a815f15f64215f5d25ff5d25d26425c815f5ff15f15f64615f3ca6043ca3ca6463bc15f60415f60a6f960a15f67f15f15f6f915f60a67f60a⟩,
⟨146,5,[w 7,w 1022,w 14,w 19,w 15,w 23],hints 0x5ff69a6535ff6046aa6a66046096096046a664868267f6486425ff6485ff6466046486046ea69a6ea69a6425ff6425ff64660464660415c15c64867f15f18e6ea15f15f5d25c815f15f3ca3bc15f64815f15815860a15f⟩,
⟨146,5,[w 955,w 7,w 14,w 19,w 15,w 23],hints 0x5ff69a6f25ff6046aa6a66046096096046a615c68218615c15c5d117115c15c3c716415c15f69a67815f15f5d25c815f15f3ca3bc15f6f915c15f15c6ea69a59869a6f25ff6f25ff5886044a86046f915c64815c60a15f⟩,
⟨146,6,[w 699,w 7,w 14,w 19,w 15,w 23],hints 0x5ff4a85ff6f269a69a6f24bc6f25ff69a5ff60469a6046a64a86aa6a669a6a66044a86046a65ff6096046f26096045ff6046a66f26a64a84a868267f4c067f4a869a69a67f6426426e25ff5ff6e264264267f5ff5ff67f64664673e60460473e64664667f60460415f4a815f68369a6836834c068315f69a15f15f64215f5d25ff5d25d26425c815f5ff15f15f64615f3ca6043ca3ca6463bc15f60415f60a6f960a15f67f15f15f6f915f60a67f60a4a84c06ea57a69a69a4bc64264258c5ff5ff58c6426424bc5ff5ff58e6466464a86046044a864664658e6046044a84a815c57a67f15c23615f15f59860a60a23515f15f4c060a60a⟩,
⟨146,5,[w 7,w 14,w 19,w 15,w 180],hints 0x4a86ea5ff65369a5ff6536ea6534a869a69a4a869a6046a66ea6046a669a6a64bc6ea6ea6a665360d6146f260d6146536536a66f26a615c6ea15c64869a6486486ea64815c69a15c15c65315c5ce8e05d15ce65317115c22f15c15c22a15c3c16a63c73c18e116415c6a615c15f6ea15f60a69a60a60a6ea60a15f69a15f15f65315f5d28d85d25d26535c815f21c15f15f21815f3ca6a63ca3ca8de3bc15f6a615f60a64860a15f15c15c15f64815860a15c15c⟩,
⟨146,6,[w 7,w 14,w 173,w 19,w 15,w 23],hints 0x4a86ea6ea6f269a69a6f26ea6f24a869a69a4a869a6aa6a66ea6aa6a669a6a64a86ea6ea6a659a6a659a6f26f259a59a6af4a859a4a859a69a69a4a859a2384a869a69a4a84a85ff57a6f25ff4a84bc60457a6a660415c6ea15c67f69a68267f6ea18615c69a15c15c6f215c5ce7675d15ce6f217115c23015c15c22b15c3c16a63c73c176816415c6a615c15c58c15c64858e64864858c64815c58e15c15f6ea15f68369a6836836ea67815f69a15f15f6f215f5d275e5d25d26f25c815f21d15f15f21915f3ca6a63ca3ca7653bc15f6a615f15f57a15f60a58860a60a57a60a15f58815f60a64860a15f15c15c15f64815860a15c15c⟩,
⟨146,7,[w 7,w 14,w 19,w 15,w 23],hints 0x4a85ff6ea5ff4bc6f269a69a4bc6f26ea6534a85ff69a5ff4a860469a6044a86a66ea6aa4a86a669a6a64a86046ea6044a86a65ff6094bc6046f26094a86045ff6042396a66f26a64a815c6ea15c23767f69a68223467f6ea1864a815c69a15c58c15c64215c58c5ce5ff5d14bc5ce64217123115c5ff15c22d15c64615c4a83c16043c758e3c164616458e15c60415c4a815f6ea15f22768369a6832216836ea6784a815f69a15f57a15f64215f57a5d25ff5d24bc5d26425c821e15f5ff15f21a15f64615f4a83ca6043ca5883ca6463bc58815f60415f21560a64860a20e15f15c15c20815f64815820160a15c15c⟩,
⟨147,5,[w 59,w 13,w 8,w 16,w 18,w 25],hints 0x5ff69a6ea5ff6046aa6a66046096096046a60ca6736670ca0ca5ff5b20ca0ca32c31f0ca0c46710f00c40c45b90db0c40c43260cf0c40c460b0c70c46ea69a6ea69a6425ff6466046466045bb0ca64a0c4⟩,
⟨147,5,[w 748,w 13,w 8,w 16,w 18,w 25],hints 0x64269a6536426046aa6a66046426046046a60ca6736670ca0ca0e360b0ca0ca32c31f0ca0c46710f00c40c45b85b80c40c43260cf0c40c460b0c70c44a669a54469a5ff5ff60464660464660b0ca5bb0ca5b80c45b80c4⟩,
⟨147,5,[w 33,w 13,w 183,w 16,w 18,w 25],hints 0x5ff69a6535ff6046aa6a66046096096046a660b69a69c60b6425ff6016016466046066060c76666720c70c75b15ba0c70c731c3290c70c40c40ca6736670ca0ca5bb5b20ca0ca32c31f0ca5980ca64a0c7⟩,
⟨147,5,[w 33,w 8,w 183,w 16,w 18,w 25],hints 0x5ff69a6535ff6046aa6a66046096096046a60c46710f00c40c45b90db0c40c43260cf0c40c76726660c70c75ba5b10c70c732931c0c760b0c464a69a6fa64a6425ff64a5ff64660464a6045980c40ca0c7⟩,
⟨147,5,[w 35,w 33,w 13,w 16,w 18,w 25],hints 0x5ff69a6535ff6466ea69a6465ff6465ff6f60c46710f00c40c45b90db0c40c43243240c40ca6736670ca0ca5bb5b20ca0ca0d66460ca64a0c460b69c69a60b6016015ff6426066063240c43240c432c0ca⟩,
⟨147,6,[w 33,w 13,w 8,w 16,w 18,w 25],hints 0x5ff6ea5ff6f269a69a6f26ea6535ff69a5ff60469a6046a66ea6aa6a669a6a66046ea6046a65ff6096046f26096045ff6046a66f26a660b6ea60b6ac69a69a6ac6ea69c60b69a60b6ac64264260b5ff5ff60b6426016ac5ff60123f64664660b60460460b6466067f36046060c46ea0c467069a6716706ea0f00c469a0c40c46420c45b85ff5b95b86420db0c45ff0c40c46460c43246043263246460cf0c46040c40c45980c459860b60b23e23d0c74a66ea6ea4be69a69a4be6ea6ea4a669a69a23c64264257c5ff5ff57c64264223b5ff5ff5846466464a66046044a66466465846046045985980ca57c60b0ca59859864a57c0c40c4⟩,
⟨147,5,[w 45,w 8,w 183,w 16,w 18,w 25],hints 0x5ff69a6ea5ff6046aa6a66046096096046a60c46710f00c40c45ff0db0c40c43260cf0c40c76726670c70c70e05bb0c70c732931f0c760b0c464a69a6fa64a6425ff64660464a6045b80c45bb0c75ba0c7⟩,
⟨147,5,[w 13,w 8,w 976,w 16,w 18,w 25],hints 0x5ff69a6535ff6046aa6a66046096096046a64a669a4be69a6425ff6425ff6466040ca6736670ca0ca5bb5b20ca0ca32c32c0ca0ca32c32c0ca0c46710f00c40c45b90db0c40c46040cf0c40c432464a0c40c464a0c70c4⟩,
⟨147,5,[w 124,w 13,w 8,w 16,w 18,w 25],hints 0x5ff69a6535ff6466ea69a6465ff6465ff6f60ca6736670ca0ca5bb5b20ca0ca32c31f0ca0c46710f00c40c45b90db0c40c432664a0c40c464a0c70c469a6ea69a6ea5ff6425ff64260460460b0ca3240c4⟩,
⟨147,6,[w 13,w 8,w 183,w 16,w 18,w 25],hints 0x5ff6ea5ff6f269a69a6f26ea6535ff69a5ff60469a6046a66ea6aa6a669a6a66046ea6046a65ff6096046f26096045ff6046a66f26a64a66ea6ea4be69a69a4be6ea6ea4a669a69a57c6426424ba5ff5ff4ba64264257c5ff5ff2436466465846046045846466462426046040ca6ea0ca67369a6736736ea6670ca69a0ca0ca6420ca5bb5ff5bb5bb6425b20ca5ff0ca0ca6460ca32c60432c32c64631f0ca6040ca59859860b0ca57c0ca64a6ea64a6fa69a69a6fa6ea6fa64a69a64a7b064264264a5ff5ff64a64264a2415ff5ff6fa64664664a60460464a64664a6fa6046045985980c464a57c0c45980ca0ca64a59864a23e23d0c7⟩,
⟨147,5,[w 33,w 13,w 8,w 16,w 18,w 25],hints 0x5ff69a6535ff6046aa6a66046096096046a660b69a69c60b6425ff6016016466046066060c46710f00c40c45b90db0c40c43260cf0c40c460b0c76ea69a6ea69a6425ff6425ff6466046466040ca0ca64a0c4⟩,
⟨147,5,[w 13,w 8,w 183,w 16,w 18,w 25],hints 0x5ff69a6535ff6046aa6a66046096096046a66ea69a6ea69a6425ff6425ff6466046466040ca6736670ca0ca5bb5b20ca0ca32c31f0ca60b0ca64a69a6fa64a6425ff64a5ff64660464a6040c40c40ca64a0c7⟩
]
def nb16 : Array Node := #[
⟨147,5,[w 13,w 8,w 16,w 18,w 731],hints 0x5ff6ea5ff6f269a69a6f26ea6535ff69a5ff60469a6046a66ea6aa6a669a6a66046ea6046a65ff6096046f26096045ff6046a66f26a660b6ea60b67369a6736736ea0ca60b69a0ca67364264260b5ff5ff60b6426016735ff60167364664660b60460460b64660667360460664a6ea0c40f069a0c40f06ea0f064a69a64a0f064264264a5ff5ff64a64264a0f05ff5ff0f064664664a60460464a64664a0f06046040f06730f064a60b60b64a67364a0f060b60b⟩,
⟨147,5,[w 275,w 45,w 8,w 16,w 18,w 25],hints 0x5ff69a6ea5ff6046aa6a66046096096046a660b69a69d60b6ac5ff60260264660460660664a69a6fa64a6425ff64660464a6046f860b64a60b0c46710f00c40c45ff0db0c40c43260cf0c40c70c40c45b857c0c4⟩,
⟨147,5,[w 275,w 35,w 13,w 16,w 18,w 25],hints 0x5ff69a6535ff6466ea69a6465ff6465ff6f664a69a6fa64a6425ff64a5ff64664a64a6fa60b69c69a60b6016015ff64260660660b64a6ad60b0ca6676730ca0ca5b25bb0ca0ca6460d60ca0c40c40ca32c5840ca⟩,
⟨147,6,[w 275,w 13,w 8,w 16,w 18,w 25],hints 0x5ff6ea5ff6f269a69a6f26ea6535ff69a5ff60469a6046a66ea6aa6a669a6a66046ea6046a65ff6096046f26096045ff6046a66f26a660b6ea60b6ac69a69a6ac6ea69c60b69a60b6ac64264260b5ff5ff60b6426016ac5ff60124964664660b60460460b64660674360460664a6ea64a6fa69a69a6fa6ea6fa64a69a64a85464264264a5ff5ff64a64264a2485ff5ff6fa64664664a60460464a64664a6fa6046045985986ad64a59864a59860b60b4a65984a659869a69a4be59824759869a69a57c59857c58a5ff5ff58a59858a57c5ff5ff5905985905846046045845985845986046042465980ca57c60b0ca2455980c457c64a0c4⟩,
⟨147,5,[w 13,w 8,w 16,w 18,w 640],hints 0x5ff6ea5ff6f269a69a6f26ea6535ff69a5ff60469a6046a66ea6aa6a669a6a66046ea6046a65ff6096046f26096045ff6046a66f26a60ca6ea0ca67369a60b6736ea6670ca69a0ca0ca6420ca5bb5ff5bb5bb6425b20ca5ff0ca0ca6460ca32c60432c32c64631f0ca6040ca0c46ea0c467069a6716706ea64a0c469a0c40c46420c45b85ff5b95b86420db0c45ff0c40c46460c43246043263246460cf0c46040c40c40ca0c46fa69c69c6fa0ca0ca0c469c0c4⟩,
⟨147,6,[w 746,w 13,w 8,w 16,w 18,w 25],hints 0x5ff6ea5ff6f269a69a6f26ea6535ff69a5ff60469a6046a66ea6aa6a669a6a66046ea6046a65ff6096046f26096045ff6046a66f26a60ca6ea0ca67369a6736736ea6670ca69a0ca0ca6420ca5bb5ff5bb5bb6425b20ca5ff0ca0ca6460ca32c60432c32c64631f0ca6040ca0c46ea0c467069a6716706ea0f00c469a0c40c46420c45b85ff5b95b86420db0c45ff0c40c46460c43246043263246460cf0c46040c45985986ad5980ca0ca0c45980c44a65984a659869a69a4be59824b59869a69a58a59858a57c5ff5ff57c59857c58a5ff5ff58459858459060460459059859058460460424559860b57c0ca0ca24659864a57c0c40c4⟩,
⟨147,5,[w 13,w 8,w 848,w 16,w 18,w 25],hints 0x5ff69a6535ff6466ea69a6465ff6465ff6f669a4be69a4a65ff4ba5ff57c60460464684060b69a69c60b6425ff60160164660b6066060ca0ca0c46710f00c40c45b90db0c40c432664a0c40c464a3240c40c460b64a0c4⟩,
⟨147,4,[w 53,w 13,w 8,w 18,w 187],hints 0x5ff5ff64669a0ca60b6210ca0ca5bb5b60ca0c46206460c40c45b93310c40c460b0c70c46046046a664660d60d6af64f60b0ca60b0ca0cf0c4⟩,
⟨147,5,[w 53,w 13,w 8,w 188,w 18,w 25],hints 0x6ea69a6f669a64669a24e6465ff5ff0ca67366a0ca0ca5bb5b60ca0ca60b6210ca0c46713480c40c45b93310c40c46206460c40c460b0c70c46aa6aa6a66ea6a66f66af6a660460458a64660b0ca60b0ca0cf0c4⟩,
⟨147,6,[w 53,w 13,w 8,w 16,w 18,w 25],hints 0x5ff6ea5ff6f269a69a6f26ea6535ff69a5ff64669a6464a66ea6ea4a669a69a6466ea6464a65ff5ff6466f26466465ff5ff24f6f26f60ca6ea0ca67369a6736736ea6670ca69a0ca0ca6420ca5bb5ff5bb5bb6425b20ca5ff0ca0ca6460ca32c4a632c32c64631f0ca8400ca0c46ea0c467069a6716706ea0f00c469a0c40c46420c45b85ff5b95b86420db0c45ff0c45905903265906466460c45900c40c40ca0c46fa60b60b6fa0ca0c70c460b0c44a669a69a4a66ea6ea4a669a69a4a66ea6ea58a5ff5ff4ba6426424ba5ff5ff58a64264259059060457c64660458460b60b2430ca0ca24d60b60b5840ca0ca59059032457c0c40c4⟩,
⟨147,5,[w 700,w 13,w 8,w 16,w 18,w 25],hints 0x5ff69a6ea5ff6046aa6a66046096096046a65bb69a6d75bb0e35bb5bb5ff5bb6046215bb0c46710f00c40c45b90db0c40c43260cf0c40c46f85bb0c44a669a4be69a74e5ff6425ff5846044a66040ca0ca57c0c464a0c4⟩,
⟨147,4,[w 45,w 13,w 8,w 16,w 187],hints 0x6096095ff6ea0ca5ff6010ca0ca32c31f0ca0c45ff0f00c40c43260cf0c40c460b0c70c46425ff6535ff64f60d65360d5bb0ca5b20ca5b90c4⟩,
⟨147,5,[w 45,w 13,w 8,w 188,w 16,w 25],hints 0x6aa6aa6a66ea5ff69a2525ff6096090ca6736670ca0ca32c31f0ca0ca5ff6010ca0c46710f00c40c43260cf0c40c45ff58a0c40c460b0c70c46ea69a6f269a6f26a66f66a66425ff58a5ff5bb0ca5b20ca5b90c4⟩,
⟨147,6,[w 45,w 13,w 8,w 16,w 18,w 25],hints 0x5ff6ea5ff4ba69a69a4ba6ea6ea5ff69a5ff60469a6046a66ea6aa6a669a6a66046ea6046a65ff6096044ba6096045ff6046a62536a60ca6ea0ca67369a6736736ea6670ca69a0ca0ca74e0ca5bb5ff5bb5bb4ba5bb0ca5ff0ca0ca6460ca32c60432c32c64631f0ca6040ca0c46ea0c467069a6716706ea0f00c469a0c40c458a0c458a5ff5ff58a58a0db0c46460c43246043263246460cf0c46040c40c40ca0c424860b60b2410ca0c70c460b0c44a66ea6ea4ba69a69a4ba6ea6ea4a669a69a58a58a64257c5ff5ff5906466464a66046044a66466465906046042515bb5bb57c0ca0ca57c5bb5bb23b0ca0ca58a58a5b857c0c40c4⟩,
⟨147,5,[w 13,w 742,w 8,w 16,w 18,w 25],hints 0x5ff69a6535ff6046aa6a66046096096046a660b69a69c60b6425ff6016016466046066066ea69a6ea69a6425ff6425ff6466046466040ca0ca0c46710f00c40c45b90db0c40c43260cf0c40c460b0c70c40c464a6fa0c4⟩,
⟨147,5,[w 1147,w 13,w 8,w 16,w 18,w 25],hints 0x5ff6f26535ff6046a66a66046096096046a660b6196ea60b6425ff60160164660460660664a6700f064a6425ff64a5ff64660464a60467060b64a60b69a69a5986ea57c5ff4ba5ff6a66046a66040ca0ca0c40c467064a⟩,
⟨147,6,[w 13,w 8,w 16,w 18,w 25,w 947],hints 0x4be4a669a6ea57c69a5ff4ba5ff64258a6426424ba6425ff58a5ff5ff6ea5ff6f24ba6f26f26ea6535ff4a65ff6045906046464a66466465906466044a66046044a66046a66ea6a66a64a66a66046ea6046a65ff6096046f26096045ff6046a66f26a660b25660b0ca5980ca0ca4be0ca60b25560b0ca6ea0ca6734be6736736ea6670ca4a60ca0ca6420ca5bb5ff5bb5bb6425b20ca5ff0ca0ca6460ca32c60432c32c64631f0ca6040ca4a64a60c467057c0c44a66ea6ea6704be6704a64a60f06706426426db5ff5ff6db6426426705ff5ff67064664673f60460473f6466466706046046700ca0ca6fa60b60b6fa0ca0ca67060b60b⟩,
⟨147,5,[w 13,w 8,w 928,w 16,w 18,w 25],hints 0x5ff69a6535ff6046aa6a66046096096046a66ea69a6ea69a6425ff6425ff6466046466040ca0f76ea0ca0ca5bb5b20ca0ca32c31f0ca60b0ca64a67167064a6425ff64a5ff64660464a6040c40c464a6700ca64a0c70c7⟩,
⟨147,5,[w 13,w 696,w 8,w 16,w 18,w 25],hints 0x5ff69a6f25ff6046aa6a66046096096046a60ca69a6670ca0ca5bb5b20ca0ca32c31f0ca6ea69a59869a6f25ff6f25ff5846044a660460b0ca0c46710f00c40c45b90db0c40c43260cf0c40c46fa0ca0c40c46fa64a0c4⟩,
⟨147,6,[w 694,w 13,w 8,w 16,w 18,w 25],hints 0x5ff4a65ff6f269a69a6f24ba6f25ff69a5ff60469a6046a64a66aa6a669a6a66044a66046a65ff6096046f26096045ff6046a66f26a60ca4a60ca67369a6736734be6730ca69a0ca0ca6420ca5bb5ff5bb5bb6425b20ca5ff0ca0ca6460ca32c60432c32c64631f0ca6040ca4a64a66716704be6704a669a69a6706426426db5ff5ff6db6426426705ff5ff67064664673f60460473f6466466706046046700ca0ca6fa60b60b6fa0ca0ca67060b60b4a64be6ea57c69a69a4ba64264258a5ff5ff58a6426424ba5ff5ff5906466464a66046044a66466465906046042590ca0ca59860b60b2580ca0ca4be60b60b4a64a60c457c6700c4⟩,
⟨147,5,[w 13,w 815,w 8,w 16,w 18,w 25],hints 0x5ff69a6535ff6466ea69a6465ff6465ff6f60ca6736670ca0ca5bb5b20ca0ca32c31f0ca69a4be69a4a65ff4ba5ff74e6046046465840ca5840ca60b32469a6ea3243245ff6423246463240cf0cf0ca6ad0ca3240c40c4⟩,
⟨147,4,[w 35,w 13,w 8,w 18,w 187],hints 0x5ff5ff64669a0ca6736460ca0ca5bb5b60ca0c464a64a0c40c45b90db0c40c464a0c70c46046046a664660d60d6af64f31f0ca3260c40cf0c4⟩,
⟨147,5,[w 35,w 13,w 8,w 188,w 18,w 25],hints 0x6ea69a6f669a64669a25c6465ff5ff0ca67366a0ca0ca5bb5b60ca0ca5846460ca0c46710f00c40c45b90db0c40c464a64a0c40c464a0c70c46aa6aa6a66ea6a66f66af6a660460457c64631f0ca3260c40cf0c4⟩,
⟨147,6,[w 35,w 13,w 8,w 16,w 18,w 25],hints 0x5ff6ea5ff6f269a69a6f26ea6535ff69a5ff64669a6464a66ea6ea4a669a69a6466ea6464a65ff5ff6466f26466465ff5ff25d6f26f60ca6ea0ca67369a6736736ea6670ca69a0ca0ca6420ca5bb5ff5bb5bb6425b20ca5ff0ca5845840d65846466460ca5840ca0c46ea0c467069a6716706ea0f00c469a0c40c46420c45b85ff5b95b86420db0c45ff0c40c46460c43244a63243246463240c48430c40c40ca0c464a24964a64a0ca0c70c423f0c44a669a69a4a66ea6ea4a669a69a4a66ea6ea57c5ff5ff4ba6426424ba5ff5ff57c64264258458460457c64660458458432c57c0ca0ca5903243242430c40c425b3243245900c40c4⟩,
⟨147,5,[w 689,w 13,w 8,w 16,w 18,w 25],hints 0x5ff69a6ea5ff6046aa6a66046096096046a60ca6736670ca0ca5ff5b20ca0ca32c31f0ca64a69a6fa64a6415ff64a5ff64660464a6040ca60b0ca60b4a669a4be69a57c5ff6425ff8406044a66040ca60b0ca5bb0c40c4⟩,
⟨147,4,[w 13,w 29,w 8,w 16,w 187],hints 0x6096095ff6ea0ca5ff6010ca0ca32c31f0ca6425ff6535ff64f60d65360d5bb0ca0c45ff64a0c40c43260cf0c40c464a0c70c40c464a64a0c4⟩,
⟨147,5,[w 13,w 29,w 8,w 188,w 16,w 25],hints 0x6aa6aa6a66ea5ff69a2605ff6096090ca6736670ca0ca32c31f0ca0ca5ff6010ca6ea69a6f269a6f26a66f66a66425ff57c5ff5bb0ca0c46715bf0c40c43260cf0c40c45ff64a0c40c464a0c70c40c464a64a0c4⟩,
⟨147,6,[w 13,w 29,w 8,w 16,w 18,w 25],hints 0x5ff6ea5ff4ba69a69a4ba6ea6ea5ff69a5ff60469a6046a66ea6aa6a669a6a66046ea6046a65ff6096044ba6096045ff6046a62616a60ca6ea0ca67369a6736736ea6670ca69a0ca0ca57c0ca57c5ff5ff57c57c5b20ca6460ca32c60432c32c64631f0ca6040ca4a66ea6ea4ba69a69a4ba6ea6ea4a669a69a57c57c64257c5ff5ff5846466464a66046044a664664658460460457c57c5bb57c0ca0ca0c46ea0c467069a6716706ea0f00c469a0c40c47520c45b85ff5b95b84ba0db0c45ff0c40c46460c43246043263246460cf0c46040c40c40ca0c464a6ac64a64a0ca0c70c46ac0c40c458a0c464a25f64a64a58a64a0c423b0c4⟩,
⟨147,5,[w 1058,w 13,w 8,w 16,w 18,w 25],hints 0x5ff69a6535ff6046aa6a66046096096046a660b67366760b6425ff6016016466046066060c469a0f00c40c45b90db0c40c43260cf0c40c460b0c70c46ea69a6ea69a6425ff6425ff6466046466040ca0ca67360b64a0c4⟩,
⟨147,5,[w 721,w 13,w 8,w 16,w 18,w 25],hints 0x5ff6f26535ff6046a66a66046096096046a60ca6736670ca0ca5bb5b20ca0ca32c31f0ca0c46716ea0c40c45b90db0c40c43260cf0c40c46ac0ca0c469a69a5986ea74e5ff4ba5ff6a66046a660460b0ca6ac0ca64a0c4⟩,
⟨147,6,[w 13,w 8,w 16,w 18,w 25,w 906],hints 0x4be4a669a6ea57c69a5ff4ba5ff64257c6426424ba6425ff57c5ff5ff6ea5ff6f24ba6f26f26ea6535ff4a65ff6045846046464a66466465846466044a66046044a66046a66ea6a66a64a66a66046ea6046a65ff6096046f26096045ff6046a66f26a64a64a60ca67357c0ca4a66ea6ea6734be6734a64a666767364264271a5ff5ff71a6426426735ff5ff6736466466ac6046046ac6466466736046040c42640c464a59864a64a4be64a0c42630c40c46ea0c46704be6706706ea6700c44a60c40c46420c45b85ff5b95b86420db0c45ff0c40c46460c43246043263246460cf0c46040c40c46730c464a6ac64a64a67364a0c46ac0c4⟩,
⟨147,5,[w 13,w 872,w 8,w 16,w 18,w 25],hints 0x5ff69a6535ff6046aa6a66046096096046a60ca6736670ca0ca5bb5b20ca0ca32c31f0ca6ea69a6ea69a6425ff6425ff6466046466040ca60b0ca6ac64a69a6ea64a6425ff64a5ff64660464a6040ca64a0c70c70c40c4⟩
]
def nb17 : Array Node := #[
⟨147,5,[w 862,w 13,w 8,w 16,w 18,w 25],hints 0x5ff69a6f25ff6046aa6a66046096096046a660b67367360b6425ff60160164660460660664a69a65964a6425ff64a5ff64660464a60467360b64a60b6ea69a59869a6f25ff6f25ff8406044a660467360b0ca0ca0c40c4⟩,
⟨147,6,[w 560,w 13,w 8,w 16,w 18,w 25],hints 0x5ff4a65ff6f269a69a6f24ba6f25ff69a5ff60469a6046a64a66aa6a669a6a66044a66046a65ff6096046f26096045ff6046a66f26a64a64a60f76734be6734a669a69a67364264271a5ff5ff71a6426426735ff5ff6736466466ac6046046ac6466466736046040c44a60c467069a6716704be0f00c469a0c40c46420c45b85ff5b95b86420db0c45ff0c40c46460c43246043263246460cf0c46040c40c46730c464a6ac64a64a67364a0c46ac0c44a64be6ea57c69a69a4ba64264257c5ff5ff57c6426424ba5ff5ff5846466464a66046044a66466465846046044a64a60ca57c6730ca26764a64a5980c40c426664a64a4be0c40c4⟩,
⟨147,5,[w 13,w 8,w 16,w 18,w 187],hints 0x4a66ea5ff65369a5ff6536ea6534a669a69a4a669a6046a66ea6046a669a6a64ba6ea6ea6a665360d6146f260d6146536536a66f26a60ca6ea0ca60b69a60b60b6ea60b0ca69a0ca0ca6530ca5bb8d95bb5bb6535b20ca2600ca0ca25c0ca32c6a632c32c8dc31f0ca6a60ca0c46ea0c464a69a64a64a6ea64a0c469a0c40c46530c45b88df5b95b86530db0c42520c40c424e0c43246a63263248e20cf0c46a60c40c40ca0c464a60b60b64a0ca0c70c460b0c4⟩,
⟨147,6,[w 13,w 8,w 188,w 16,w 18,w 25],hints 0x4a66ea6ea6f269a69a6f26ea6f24a669a69a4a669a6aa6a66ea6aa6a669a6a64a66ea6ea6a659b6a659b6f26f259b59b6af4a659b4a659b69a69a4a659b2694a669a69a4a64a65ff57c6f25ff4a64ba60457c6a66040ca6ea0ca67369a6736736ea6670ca69a0ca0ca6f20ca5bb75f5bb5bb6f25b20ca2610ca0ca25d0ca32c6a632c32c76331f0ca6a60ca0ca57c0ca60b58460b60b57c60b0ca5840ca0c46ea0c467069a6716706ea0f00c469a0c40c46f20c45b87665b95b86f20db0c42530c40c424f0c43246a63263247690cf0c46a60c40c458a0c464a59064a64a58a64a0c45900c40c40ca0c464a60b60b64a0ca0c70c460b0c4⟩,
⟨147,7,[w 13,w 8,w 16,w 18,w 25],hints 0x4a65ff6ea5ff4ba6f269a69a4ba6f26ea6534a65ff69a5ff4a660469a6044a66a66ea6aa4a66a669a6a64a66046ea6044a66a65ff6094ba6046f26094a66045ff60426a6a66f26a64a60ca6ea0ca26867369a6732656736ea6674a60ca69a0ca57c0ca6420ca57c5bb5ff5bb4ba5bb6425b22620ca5ff0ca25e0ca6460ca4a632c60432c58432c64631f5840ca6040ca4a60c46ea0c425a67069a6712576706ea0f04a60c469a0c458a0c46420c458a5b85ff5b94ba5b86420db2540c45ff0c42500c46460c44a63246043265903246460cf5900c46040c424c0c40ca0c424a64a60b60b24464a0ca0c72400c460b0c4⟩,
⟨148,5,[w 85,w 12,w 6,w 17,w 20,w 24],hints 0x5ff69a6535ff6046a66a66045ff6046046a664769a6f76476425ff6475ff6466046476041fd69522c1fd1fd5f12171fd1fd46120a1fd1fb1fd64769a6ea69a6ea5ff6425ff6426046466046461f41f46091fd⟩,
⟨148,5,[w 33,w 12,w 6,w 17,w 20,w 24],hints 0x5ff69a6535ff6046a66a66045ff6046046a61f46932241f41f45ee20f1f41f445a2021f46096aa6aa6095ff6096096426046096096461fb1f46096ea69a6ea69a6425ff6425ff6466046466046471f41fd1fd⟩,
⟨148,5,[w 12,w 6,w 17,w 20,w 972],hints 0x5ff6ea5ff6f269a69a6f26ea6535ff69a5ff60469a6046a66ea6a66a669a6a66046ea6046a65ff5ff6046f26046045ff6046a66f26a66476ea1f422469a1f42246ea22464769a6472246426426475ff5ff6476426472245ff5ff22464664664760460464764664722460460460969a1fd22c6ea1fd22c69a22c6096ea60922c5ff5ff6096426096095ff60922c64264222c60460460964660960960460922c64664660922460922c64764722c224224609647609⟩,
⟨148,5,[w 272,w 46,w 6,w 17,w 20,w 24],hints 0x5ff69a6535ff6466ea69a6465ff6465ff6f664769a6f86476425ff6475ff6466476476f86096aa6aa6095ff6096096426046096096476ad6091fd69522c1fd1fd5f12171fd1fd64620a1fd1fb1fd1fd46157e1fd⟩,
⟨148,5,[w 272,w 12,w 27,w 17,w 20,w 24],hints 0x5ff69a6ea5ff6046a66a66045ff6046046a664769a6f76476425ff6466046476046096aa6aa6096026096096aa6046096096466096476f86091f46932241f41f45ff20f1f41f445a2021f41f45ee5801f41fd1fd⟩,
⟨148,6,[w 272,w 12,w 6,w 17,w 20,w 24],hints 0x5ff6ea5ff6f269a69a6f26ea6535ff69a5ff60469a6046a66ea6a66a669a6a66046ea6046a65ff5ff6046f26046045ff6046a66f26a66476ea6476f769a69a6f76ea6f764769a64774f6426426475ff5ff6476426472705ff5ff6f76466466476046046476466476f760460460969a6096aa6ea6aa6aa69a6aa6096ea6096aa5ff5ff6096426096095ff6096aa6426424c660460460964660960960460926f6466466095986095986476475985986ad4aa5984aa59869a69a4cc59826e59869a69a5865985865805ff5ff5805985805865ff5ff57e59857e5986046044aa5984aa59860460426d5981f45806471f426c5981fd5806091fd⟩,
⟨148,5,[w 710,w 12,w 6,w 17,w 20],hints 0x6a65ff5ff6046f26046045ff6046a66f26a61f46421f45ee5ff5ee5ee64220f1f45ff1f41f46461f445a60445a45a6462021f46041f41fd5ff1fd5f16425f15f15ff2171fd6421fd1fd6041fd46164646146160420a1fd6461fd6aa1f41f41fd6f71fd1fd1f41fd6aa6f76aa69a5ff5ff6ea6f26536ea5ff5ff69a6f269a6ea60460469a6a66a669a6046046ea6a66a669a1f41f46ea6936476ea1f41f469a6936936ea1fd1fd69a69560969a1fd1fd6ea695695⟩,
⟨148,6,[w 12,w 6,w 707,w 17,w 20,w 24],hints 0x5ff6ea5ff6f269a69a6f26ea6535ff69a5ff60469a6046a66ea6a66a669a6a66046ea6046a65ff5ff6046f26046045ff6046a66f26a659869a69a4cc59827259869a69a4aa5984aa5805ff5ff5865985865865ff5ff58059858059160460457e59857e57e6046045915985911f46ea1f469369a6936936ea2241f469a1f41f46421f45ee5ff5ee5ee64220f1f45ff1f41f46461f445a60445a45a6462021f46041f459826c6471f457e1f41fd69a1fd6956ea69569569a22c1fd6ea1fd1fd5ff1fd5f16425f15f15ff2171fd6421fd1fd6041fd46164646146160420a1fd6461fd59826d6091fd57e1fd5981f41f41fd5981fd5985986ad⟩,
⟨148,5,[w 124,w 12,w 6,w 17,w 20,w 24],hints 0x5ff69a6535ff6466ea69a6465ff6465ff6f61f46932241f41f45ee20f1f41f44506471f41fd69522c1fd1fd5f12171fd1fd46120a1fd1fb1fd1fd64769a6ea69a6ea5ff6425ff64260460445a1f46091fd⟩,
⟨148,5,[w 12,w 6,w 751,w 17,w 20,w 24],hints 0x5ff69a6535ff6046a66a66045ff6046046a64aa69a4cc69a6425ff6425ff6466041f46932241f41f45ee20f1f41f46042021f41f445a6471f41fd69522c1fd1fd5f12171fd1fd4614611fd1fd4614611fd1fb1fd1fd647⟩,
⟨148,5,[w 85,w 33,w 12,w 17,w 20,w 24],hints 0x5ff69a6535ff6046a66a66045ff6046046a61fb6942221fb1fb5f020d1fb1fb45f2001fb64769a6f76476425ff6475ff6466046476041fd1fd1f42246931f41f420f5ee1f41f420245a1f46091fb5981f4⟩,
⟨148,5,[w 85,w 33,w 6,w 17,w 20,w 24],hints 0x5ff69a6535ff6046a66a66045ff6046046a61fb6942221fb1fb5f020d1fb1fb45f2001fb1fd22c6951fd1fd2175f11fd1fd20a4611fd6471fd6096aa6aa6095ff6096096426046096096461f41fb5981fd⟩,
⟨148,5,[w 85,w 12,w 27,w 17,w 20,w 24],hints 0x5ff69a6ea5ff6046a66a66045ff6046046a664769a6f76476425ff6466046476041fd6952221fd1fd5f120d1fd1fd4612001fd1fd5f15f11fd1f42246931f41f420f5ff1f41f420245a1f45ee1f46091fd⟩,
⟨148,6,[w 85,w 12,w 6,w 17,w 20,w 24],hints 0x5ff6ea5ff6f269a69a6f26ea6535ff69a5ff60469a6046a66ea6a66a669a6a66046ea6046a65ff5ff6046f26046045ff6046a66f26a66476ea6476f769a69a6f76ea6f764769a6478026426426475ff5ff6476426472785ff5ff6f76466466476046046476466476f76046041fd69a1fd6956ea69569569a22c1fd6ea1fd1fd5ff1fd5f16425f15f15ff2171fd6421fd1fd6041fd46164646146160420a1fd6461fd2772761fb1fd5981fd5986476474aa69a69a4c26ea6ea4cc69a69a4aa6ea6ea5805ff5ff4b86426424b85ff5ff58064264227560460457e64664657e6046042746466465985981f457e6471f459859860957e1fd1fd⟩,
⟨148,5,[w 59,w 12,w 6,w 17,w 20,w 24],hints 0x5ff69a6ea5ff6046a66a66045ff6046046a61f46932241f41f45ee20f1f41f445a2021f41fd69522c1fd1fd5ec6091fd1fd46120a1fd1fb1fd1fd6096ea69a6ea69a6425ff6466046466046471f45f11fd⟩,
⟨148,5,[w 12,w 611,w 6,w 17,w 20,w 24],hints 0x64269a6536426046a66a66046426046046a61f46932241f41f45ee5ee1f41f445a2021f44aa69a4cc69a5ff5ff6046466046465ee1f45ee1f41fd69522c1fd1fd6092171fd1fd46120a1fd1fb1fd1fd6091fd5f16091fd⟩,
⟨148,5,[w 33,w 46,w 6,w 17,w 20,w 24],hints 0x5ff69a6535ff6466ea69a6465ff6465ff6f61fb6942221fb1fb5f020d1fb1fb45a2001fb6096aa6aa6095ff60960964260460945a1fb45a1fb1fd22c6951fd1fd2175f11fd1fd20a6461fd6471fd4611fd⟩,
⟨148,6,[w 33,w 12,w 6,w 17,w 20,w 24],hints 0x5ff6ea5ff6f269a69a6f26ea6535ff69a5ff60469a6046a66ea6a66a669a6a66046ea6046a65ff5ff6046f26046045ff6046a66f26a61f46ea1f469369a6936936ea2241f469a1f41f46421f45ee5ff5ee5ee64220f1f45ff1f41f46461f445a60445a45a6462021f46041f460969a6096aa6ea6aa6aa69a6aa6096ea6096aa5ff5ff6096426096095ff6096aa6426427f560460460964660960960460927c6466462772761fb5981f41f46095986094aa6ea6ea4cc69a69a4cc6ea6ea4aa69a69a27b6426425805ff5ff58064264227a5ff5ff57e6466464aa6046044aa64664657e60460459859864757e1f41f45985981fd57e6091fd⟩,
⟨148,5,[w 12,w 6,w 1158,w 17,w 20,w 24],hints 0x5ff69a6535ff6466ea69a6465ff6465ff6f669a4c269a4aa5ff4b85ff58060460464674145a69a6ea45a45a5ff64245a64645a2022021f41f41fd69522c1fd1fd5f12171fd1fd46120a1fd6091fd1fd57e45a1fd1fd6ad⟩,
⟨148,4,[w 46,w 12,w 6,w 20,w 194],hints 0x5ff5ff64669a1f46476471f41f45ee20f1f41fd64622c1fd1fd5f12171fd1fb1fd1fd6476046046a664660d60d6af64f45a1f42021f44611fd⟩,
⟨148,5,[w 46,w 12,w 6,w 177,w 20,w 24],hints 0x6ea69a6f669a64669a27f6465ff5ff1f46932241f41f45ee20f1f41f46476471f41fd69522c1fd1fd5f12171fd1fd6465911fd1fb1fd1fd64769a6a66a66ea6a66f66af6a660460458664645a1f42021f44611fd⟩,
⟨148,6,[w 46,w 12,w 6,w 17,w 20,w 24],hints 0x5ff6ea5ff6f269a69a6f26ea6535ff69a5ff64669a6464aa6ea6ea4aa69a69a6466ea6464aa5ff5ff6466f26466465ff5ff2806f26f61f46ea1f469369a6936936ea2241f469a1f41f46421f45ee5ff5ee5ee64220f1f45ff1f41f46461f445a4aa45a45a64645a1f47411f41fd69a1fd6956ea69569569a22c1fd6ea1fd1fd5ff1fd5f16425f15f15ff2171fd6421fd1fd5911fd59164664659159120a27c1f41fb1fd6471fd1fd1f41fd26f6476474aa69a69a4aa6ea6ea4aa69a69a4aa6ea6ea5865ff5ff4b86426424b85ff5ff58664264259159160457e64660457e45a45a2741f41f427e45a45a57e1f41f459159146157e1fd1fd⟩,
⟨148,5,[w 814,w 12,w 6,w 17,w 20,w 24],hints 0x5ff69a6ea5ff6046a66a66045ff6046046a664769a6f764763e5ff6475ff6466046476041fd69522c1fd1fd5ec6091fd1fd46120a1fd6091fd1fd6094aa69a4cc69a8515ff6425ff57e6044aa6041f41f41fd5f11fd609⟩,
⟨148,4,[w 54,w 12,w 6,w 17,w 194],hints 0x6046045ff6ea1f45ff6471f41f445a2021f41fd5fe5ff1fd1fd46120a1fd1fb1fd1fd6476425ff6535ff64f60d65360d6471f46471f42171fd⟩,
⟨148,5,[w 54,w 12,w 6,w 177,w 17,w 24],hints 0x69f6a66a66ea5ff69a2835ff6046041f46935f61f41f445a2021f41f45ff6471f41fd6955f91fd1fd46120a1fd1fd5fe5ff1fd1fb1fd1fd6476ea69a6f269a6f26a66f66a66425ff5865ff6471f46471f42171fd⟩,
⟨148,6,[w 54,w 12,w 6,w 17,w 20,w 24],hints 0x5ff6ea5ff4b869a69a4b86ea6ea5ff69a5ff60469a6046a66ea6a66a669a6a66046ea6046a65ff5ff6044b86046045ff6046a62846a61f46ea1f469369a6936936ea2241f469a1f41f48511f45ee5ff5ee5ee4b820f1f45ff1f41f46461f445a60445a45a6462021f46041f41fd69a1fd6956ea69569569a22c1fd6ea1fd5865865ec5865ff5ff1fd5861fd1fd6041fd46164646146160420a1fd6461fd6aa1f41fb1fd6471fd1fd1f41fd6aa6476474aa6ea6ea4b869a69a4b86ea6ea4aa69a69a58658664257e5ff5ff5916466464aa6046044aa6466465916046042826476475801f41f458064764727a1f41f45865865f157e1fd1fd⟩,
⟨148,5,[w 12,w 810,w 6,w 17,w 20,w 24],hints 0x5ff69a6f25ff6046a66a66045ff6046046a664769a6576476425ff6475ff6466046476046ea69a59869a6f25ff6f25ff57e6044aa6041f41f460969522c6095ff6096096426046096096466096476956091fd1fd695609⟩
]
def nb18 : Array Node := #[
⟨148,5,[w 799,w 12,w 6,w 17,w 20,w 24],hints 0x5ff69a6535ff6046a66a66045ff6046046a664769a6ea6476425ff6475ff6466046476041fd69522c1fd1fd5f12171fd1fd46120a1fd1fb1fd1fd64769a6ea69a6ea5ff6425ff6426046466046461f41f46091fd6aa1fd⟩,
⟨148,6,[w 12,w 6,w 17,w 20,w 24,w 1104],hints 0x4cc4aa6ea69a57e69a6425866425ff4b85ff5ff5865ff6424b86425ff4aa5ff6f269a69a6f24b86f25ff69a5ff6464aa6466045916046044aa60464659164660469a6046a64aa6a66a669a6a66044aa6046a65ff5ff6046f26046045ff6046a66f26a66472876471f44cc1f41f45981f46472866471f44aa1f469369a6936934cc2241f469a1f41f46421f45ee5ff5ee5ee64220f1f45ff1f41f46461f445a60445a45a6462021f46041f44aa4aa1fd69557e1fd4aa69a69a6954cc6954aa4aa22c6955ff5ff7186426427185ff5ff6956426426956046046aa6466466aa6046046956466466aa1f41f46956476476951f41f46aa647647⟩,
⟨148,5,[w 12,w 6,w 884,w 17,w 20,w 24],hints 0x5ff6f26535ff6046a66a66045ff6046046a66ea59869a69a5ff4b85ff5806046a66046a61f468f6ea1f41f45ee20f1f41f445a2021f46471f41fd69522c1fd1fd5f12171fd1fd46120a1fd6091fd1fd6aa1f41fd1fd6aa⟩,
⟨148,5,[w 12,w 704,w 6,w 17,w 20,w 24],hints 0x5ff69a6535ff6046a66a66045ff6046046a61f469a2241f41f45ee20f1f41f445a2021f46ea69a6ea69a6425ff6425ff6466046466046471f46096956956095ff6096096426046096096461fb1fb1f46096096951fd1fd⟩,
⟨148,6,[w 1162,w 12,w 6,w 17,w 20,w 24],hints 0x5ff6ea5ff6f24b86f26f26ea6535ff4aa5ff6044aa6046a66ea6a66a64aa6a66046ea6046a65ff5ff6046f26046045ff6046a66f26a61f46ea1f46934cc6936936ea6931f44aa1f41f46421f45ee5ff5ee5ee64220f1f45ff1f41f46461f445a60445a45a6462021f46041f44aa4aa6906954cc6954aa6ea6ea6955ff5ff7186426427185ff5ff6956426426956046046aa6466466aa6046046956466466aa1f41f46956476476951f41f46aa6476474aa4cc69a57e6ea69a5865ff5ff4b86426424b85ff5ff5866426424aa6046045916466465916046044aa64664628a1f41f44c26476472891f41f45986476474aa4aa1fd57e6951fd⟩,
⟨148,5,[w 817,w 12,w 6,w 17,w 20,w 24],hints 0x5ff69a6535ff6466ea69a6465ff6465ff6f61f46932241f41f45ee20f1f41f44506471f46096aa6aa6095ff6096096426036096096461f46471f46094aa69a4cc69a8515ff4b85ff57e6466046041f445a1f46471fd1fd⟩,
⟨148,4,[w 50,w 12,w 6,w 20,w 194],hints 0x5ff5ff64669a1f46436461f41f45ee4661f41fd6096091fd1fd5f146e1fd1fb1fd1fd6096046046a664660d60d6af64f2021f46091fd6091fd⟩,
⟨148,5,[w 50,w 12,w 6,w 177,w 20,w 24],hints 0x6ea69a6f669a64669a28d6465ff5ff1f469347e1f41f45ee4661f41f46436461f41fd6954841fd1fd5f146e1fd1fd6096091fd1fb1fd1fd60969a6a66a66ea6a66f66af6a660460457e6462021f46091fd6091fd⟩,
⟨148,6,[w 50,w 12,w 6,w 17,w 20,w 24],hints 0x5ff6ea5ff6f269a69a6f26ea6535ff69a5ff64669a6464aa6ea6ea4aa69a69a6466ea6464aa5ff5ff6466f26466465ff5ff28e6f26f61f46ea1f469369a6936936ea2241f469a1f41f46421f45ee5ff5ee5ee64220f1f45ff1f457e57e45057e6466461f457e1f41fd69a1fd6956ea69569569a22c1fd6ea1fd1fd5ff1fd5f16425f15f15ff2171fd6421fd1fd8441fd4616464614614aa20a1fd6461fd6091f41fb1fd6f71fd1fd1f41fd6096f76094aa69a69a4aa6ea6ea4aa69a69a4aa6ea6ea5805ff5ff4b86426424b85ff5ff58064264257e57e60457e64660457e57e45a57e1f41f428c6096095911fd1fd5916096092741fd1fd⟩,
⟨148,5,[w 12,w 6,w 836,w 17,w 20,w 24],hints 0x5ff69a6ea5ff6046a66a66045ff6046046a669a4c269a4aa5ff6425ff5806044aa6047411f46932241f41f45ee20f1f41f445a2021f46471f41f45805f16ea69a5f15ff5f12172175f16466045f11fd1fd1f45f11f46f8⟩,
⟨148,4,[w 12,w 27,w 6,w 17,w 194],hints 0x6046045ff6ea1f45ff2241f41f445a2021f46425ff6535ff64f60d65360d5ee1f41fd6096091fd1fd46120a1fd1fb1fd1fd6091fd5f12171fd⟩,
⟨148,5,[w 12,w 27,w 6,w 177,w 17,w 24],hints 0x69f6a66a66ea5ff69a2925ff6046041f46932241f41f445a2021f41f45ff5801f46ea69a6f269a6f26a66f66a66425ff57e5ff5ee1f41fd69522c1fd1fd46120a1fd1fd6096091fd1fb1fd1fd6091fd5f12171fd⟩,
⟨148,6,[w 12,w 27,w 6,w 17,w 20,w 24],hints 0x5ff6ea5ff4b869a69a4b86ea6ea5ff69a5ff60469a6046a66ea6a66a669a6a66046ea6046a65ff5ff6044b86046045ff6046a62936a61f46ea1f469369a6936936ea2241f469a1f41f45801f45805ff5ff58058020f1f46461f445a60445a45a6462021f46041f44aa6ea6ea4b869a69a4b86ea6ea4aa69a69a58058064257e5ff5ff57e6466464aa6046044aa64664657e6046045805805ee57e1f41f41fd69a1fd6956ea69569569a22c1fd6ea1fd1fd5ff1fd5f14b85f15f15ff5f11fd7511fd1fd6041fd46164646146160420a1fd6461fd6091f41fb1fd2781fd1fd1f41fd6092706091fd27a1fd5f15865f15f12915f11fd5861fd⟩,
⟨148,5,[w 1073,w 12,w 6,w 17,w 20,w 24],hints 0x5ff6f26535ff6046a66a66045ff6046046a66476932246476425ff6475ff6466046476046096ea6176095ff60960964260460960964660964769360969a69a5986ea8515ff4b85ff6a66046a66041f41f46936471fd1fd⟩,
⟨148,5,[w 1079,w 12,w 6,w 17,w 20,w 24],hints 0x5ff69a6535ff6046a66a66045ff6046046a61f46932241f41f45ee20f1f41f445a2021f460969969a6095ff6096096426046096096461fb1fb1f46096ea69a6ea69a6425ff6425ff6466046466046471f46f71f41fd1fd⟩,
⟨148,6,[w 12,w 6,w 17,w 20,w 24,w 794],hints 0x4c24aa69a6ea57e69a5ff4b85ff6425806426424b86425ff5805ff5ff6ea5ff6f24b86f26f26ea6535ff4aa5ff60457e6046464aa64664657e6466044aa6046044aa6046a66ea6a66a64aa6a66046ea6046a65ff5ff6046f26046045ff6046a66f26a64aa4aa1f469357e1f44aa6ea6ea6934c26934aa4aa2246936426426f75ff5ff6f76426426935ff5ff69364664673d60460473d6466466936046046092966091fd4c21fd1fd5981fd6092956091fd4aa1fd6956ea6956954cc22c1fd6ea1fd1fd5ff1fd5f16425f15f15ff2171fd6421fd1fd6041fd46164646146160420a1fd6461fd6096936091fd6f71fd1fd6931fd6096f7609⟩,
⟨148,5,[w 12,w 760,w 6,w 17,w 20,w 24],hints 0x5ff69a6f25ff6046a66a66045ff6046046a61f46932241f41f45ee20f1f41f445a2021f469a59869a6ea5ff6f25ff6f26044aa6047411f46471f46f71fd69069a1fd1fd5f12171fd1fd46120a1fd1f41fd1fd6f76091fd⟩,
⟨148,5,[w 832,w 12,w 6,w 17,w 20,w 24],hints 0x5ff69a6535ff6046a66a66045ff6046046a66476936936476425ff6475ff6466046476041fd6ea22c1fd1fd5f12171fd1fd46120a1fd1fb1fd1fd64769a6ea69a6ea5ff6425ff6426046466046466936471f41f46091fd⟩,
⟨148,6,[w 497,w 12,w 6,w 17,w 20,w 24],hints 0x5ff4aa5ff6f269a69a6f24b86f25ff69a5ff60469a6046a64aa6a66a669a6a66044aa6046a65ff5ff6046f26046045ff6046a66f26a64aa4aa68f6934c26934aa69a69a6936426426f75ff5ff6f76426426935ff5ff69364664673d60460473d6466466936046041fd69a1fd6954cc69569569a6951fd4aa1fd1fd5ff1fd5f16425f15f15ff2171fd6421fd1fd6041fd46164646146160420a1fd6461fd6096936091fd6f71fd1fd6931fd6096f76094aa4c26ea57e69a69a4b86426425805ff5ff5806426424b85ff5ff57e6466464aa6046044aa64664657e6046044aa4aa1f457e6931f42991fd1fd4cc6096092981fd1fd598609609⟩,
⟨148,5,[w 12,w 6,w 17,w 20,w 194],hints 0x4aa6ea5ff65369a5ff6536ea6534aa69a69a4aa69a6046a66ea6046a669a6a64b86ea6ea6a665360d6146f260d6146536536a66f26a61f46ea1f464769a6476476ea6471f469a1f41f46531f45ee8db5ee5ee65320f1f42921f41f428d1f445a6a645a45a8da2021f46a61f41fd69a1fd6096ea60960969a6091fd6ea1fd1fd2831fd5f16535f15f18dd2171fd6531fd1fd6a61fd4618e34614616a620a1fd27f1fd6091f41fb1fd6471fd1fd1f41fd609647609⟩,
⟨148,6,[w 12,w 6,w 177,w 17,w 20,w 24],hints 0x4aa6ea6ea6f269a69a6f26ea6f24aa69a69a4aa69a69a6a66ea6a66a669a6a64aa6ea6ea6a65996a65996f26f25995996af4aa5994aa59969a69a4aa59929c4aa69a69a4aa4aa5ff57e6f25ff4aa4b860457e6a66041f46ea1f469369a6936936ea2241f469a1f41f46f21f45ee7615ee5ee6f220f1f42931f41f428e1f445a6a645a45a7602021f46a61f41f45801f464757e6476475806471f457e1f41fd69a1fd6956ea69569569a22c1fd6ea1fd1fd2841fd5f16f25f15f17642171fd6f21fd1fd6a61fd46176a4614616a620a1fd2801fd1fd5911fd6095866096095916091fd5861fd6091f41fb1fd6471fd1fd1f41fd609647609⟩,
⟨148,7,[w 12,w 6,w 17,w 20,w 24],hints 0x4aa5ff6ea5ff4b86f269a69a4b86f26ea6534aa5ff69a5ff4aa60469a6044aa6a66ea6a64aa6a669a6a64aa6046ea6044aa6a65ff5ff4b86046f26044aa6045ff60429d6a66f26a64aa1f46ea1f429a69369a6932976936ea2244aa1f469a1f45801f46421f45805ee5ff5ee4b85ee64220f2941f45ff1f42901f46461f44aa45a60445a57e45a64620257e1f46041f44aa1fd69a1fd28b6956ea69528869569a22c4aa1fd6ea1fd2851fd5ff1fd4b85f16425f15865f15ff2175861fd6421fd5911fd6041fd5914616464614aa46160420a2811fd6461fd27d6091f41fb2791fd6471fd2731fd1f41fd271609647609⟩,
⟨149,6,[w 0,w 11,w 2,w 126,w 1,w 4,w 5],hints 0x5ff69a6ea5ff6046a66a66045ff6046046a60c20f06700c20c20db5ff0c20c20cf3240c215667f2241561565ce20f1561563c12021566480c264a69a6fa64a6425ff64660464a60499c0c25b80c25ee15664a1560c46710ee0c40c45b90d90c40c43260cd0c40c415c0c20c40c415c15c0c40c45b95b90c4⟩,
⟨149,6,[w 85,w 0,w 3,w 126,w 1,w 4,w 5],hints 0x5ff69a6535ff6046a66a66045ff6046046a66486f969a6485ff6485ff9a06046486046f964a69a6fa64a6425ff64a5ff64660464a60464864a64a88c0c46710f20c40c45b90dd0c40c43260d10c40c415c15c0c40c00c40c415c15618667f1561561715ce1561561643c11565a91561f415660b0c4⟩,
⟨149,6,[w 0,w 3,w 2,w 365,w 126,w 4,w 5],hints 0x5ff69a6535ff69a4a469a4e85ff4a45ff4b66046a66a66045ff6046046a690460415667f1861561565ce1711566f91561563c116415664a69a6fa64a6425ff64a5ff95e64a0c20c264660464a6041f415664a1560c467134a0c40c45b93330c40c415c15c0c40c43c71690c40c415c15c0c40c00c40c415c⟩,
⟨149,5,[w 513,w 268,w 0,w 3,w 2,w 5],hints 0x15667f18615664a69a6fa64a1f415664a1560c467160c0c40c415c15c0c40c00c40c415c6046a66a66041561641563c160464a33133115c0c415c0c45ff65369a5ff1561711565ce5ff64a0cf0cf15c0c415c0c45ff6046a6604⟩,
⟨149,5,[w 263,w 268,w 0,w 3,w 2,w 4],hints 0x1565ce1711566425ff64a5ff1f415664a1560c45b93330c40c415c15c0c40c00c40c415c6a66046045ff1561641563c160464a64660415c0c415c0c45ff6535ff69a15664815667f64a6fa0cf0cf15c0c415c0c46046a66046a6⟩,
⟨149,6,[w 268,w 0,w 3,w 2,w 126,w 4,w 5],hints 0x5ff69a6535ff69a2a669a5785ff2a55ff4b015667f1861561565ce17115664815664a69a6fa64a6425ff64a5ff90464a0cf0cf1f415664a1560c467134a0c40c45b93330c40c415c15c0c40c415c15c0c40c00c40c415c6046a66a66046a66046045ff95e6041561641563c160464a64660415c0c415c0c4⟩,
⟨149,6,[w 0,w 3,w 2,w 759,w 126,w 1,w 5],hints 0x6046a66a660469a4b669a4b06044b06044b65ff69a6535ff6045ff6046a69155ff15667f1861561563c11641569a01561565ce17115664a69a6fa64a64660464a60499664a0c20c26425ff64a5ff1f415664a1560c46715c00c40c43260d10c40c415c15c0c40c45d11760c40c415c15c0c40c00c40c415c⟩,
⟨149,6,[w 513,w 0,w 3,w 2,w 126,w 1,w 5],hints 0x6046a66a660469a59469a5826042a56044a415667f1861561563c116415664815664a69a6fa64a64660464a60499c64a0db0db1f415664a1560c46715c00c40c43260d10c40c415c15c0c40c415c15c0c40c00c40c415c5ff65369a5ff6a66045ff6047805ff1561711565ce5ff64a6425ff15c0c415c0c4⟩,
⟨149,6,[w 0,w 3,w 2,w 773,w 126,w 1,w 4],hints 0x5ff6046046a65ff5825ff4b06045786044e869a5ff6535ff6a66046a660492f69a1565ce1711561563c116415664815615667f1861566425ff64a5ff64660464a60498064a0c20c264a69a6fa64a1f415664a1560c45b90dd0c40c43260d10c40c415c15c0c40c468218b0c40c415c15c0c40c00c40c415c⟩,
⟨149,6,[w 263,w 0,w 3,w 2,w 126,w 1,w 4],hints 0x5ff6046046a65ff5945ff4b66042a66044a41565ce1711561563c11641566f91566425ff64a5ff64660464a60492f64a64a0f01f415664a1560c45b90dd0c40c43260d10c40c415c15c0c40c415c15c0c40c00c40c415c5ff6535ff69a6046a66046a698069a15618615667f64a6fa64a69a15c0c415c0c4⟩
]
def nb19 : Array Node := #[
⟨149,7,[w 0,w 3,w 2,w 126,w 1,w 4,w 5],hints 0x5ff6ea5ff6f269a69a6f26ea6535ff69a5ff60469a6046a66ea6a66a669a6a66046ea6046a65ff5ff6046f26046045ff6046a66f26a65a069a69a5a82ab5a85a869a69a5a02aa5a08765ff5ff59f2a959f59f5ff5ff7802a878058860460459e2a759e59e6046044a42a34a41566ea15667f69a67f67f6ea18615669a1561566421565ce5ff5ce5ce6421711565ff1561566461563c16043c13c16461641566041562a27a76481565a915664a6ea64a6fa69a69a6fa6ea6fa64a69a64a8fa64264264a5ff5ff64a64264a2a05ff5ff6fa64664664a60460464a64664a6fa6046047fc5ac5ac64a7f964a64a5ac0c27a97480c27a97a91f464a15615664a7a964a7a91561560c469a0c46716ea67167169a0f20c46ea0c40c45ff0c45b96425b95b95ff0dd0c46420c40c46040c43266463263266040d10c46460c40c47800c415c5ac15c15c87615c0c45ac0c40c41560c415c7fd15c15c15615c0c47fd0c415c7fc0c00c464a0c40c47fc0c415c64a15c⟩,
⟨149,6,[w 21,w 0,w 3,w 2,w 365,w 4,w 5],hints 0x5ff69a6535ff6046a66a66045ff6046046a615667f1861561565ce1711561563c116415664a69a6fa64a6425ff64a5ff64660464a6046f915664a1560c467134a0c40c45b93330c40c446120a0c40c41fd1560c40c00c464a69a6ea69a6ea5ff6425ff6426046466046461566f91566f90c20c215c0c4⟩,
⟨149,6,[w 263,w 21,w 0,w 3,w 2,w 1,w 4],hints 0x5ff6046046a61565ce1711561563c11641566425ff64a5ff64660464a6046f915664a1560c45b90dd0c40c43260d10c40c41fd1560c40c00c464a5ff6425ff6426046466046461566f91566f90f064a15c0c45ff6535ff69a6046a66046a615664815667f64a6fa64a69a1fd0c41fd0c46ea69a69a6ea⟩,
⟨149,7,[w 21,w 0,w 3,w 2,w 126,w 1,w 4,w 5],hints 0x5ff69a6535ff6046a66a66045ff6046046a669a2ae69a7f85ff7f75ff7fb6047f66042ad15667f1861561565ce1711561563c116415664815664a69a6fa64a6425ff64a5ff64660464a6045ac64a64a7498cf15664a1560c46710f20c40c45b90dd0c40c43260d10c40c41fd1fd0c40c41fd1560c40c00c464a69a6ea69a6ea5ff6425ff6426046466046467495a91562a27fd7fc64a15c0c4⟩,
⟨149,6,[w 85,w 123,w 3,w 2,w 1,w 4,w 5],hints 0x5ff69a6535ff6046a66a66045ff6046046a664869a6f96486425ff6485ff64660464860464a69a6fa64a6425ff64a5ff64660464a60464864a64a88e0c46710f20c40c45b90dd0c40c43260d10c40c415c15c0c40c00c40c415c6096aa6aa6095ff60960964260460960964660b60960a6095a90c4⟩,
⟨149,6,[w 85,w 0,w 127,w 2,w 1,w 4,w 5],hints 0x5ff69a6535ff6046a66a66045ff6046046a664869a6f96486425ff6485ff64660464860464a6fa69a64a5ff64a5ff99f60464a6046fa64864a64a88c0c46710f20c40c45b90dd0c40c43260d10c40c415c15c0c40c00c40c415c0c20f06700c20c20db5b80c20c20cf3240c21f40c25a90c260a0c4⟩,
⟨149,6,[w 85,w 0,w 11,w 2,w 1,w 4,w 5],hints 0x5ff69a6ea5ff6046a66a66045ff6046046a664869a6f96489b45ff6485ff64660464860464a69a6fa64a6425ff64660464a60464864a64a89a0c46710ee0c40c45b90d90c40c43260cd0c40c415c0c70c40c45b95b90c40c20f06700c20c20db5ff0c20c20cf3240c21560c25b80c26090c4⟩,
⟨149,6,[w 85,w 0,w 3,w 10,w 1,w 4,w 5],hints 0x5ff69a6ea5ff6046a66a66045ff6046046a664869a6f96486425ff64660464860464a69a6fa64a9b35ff64a5ff64660464a60464864a64a89a0c46711840c40c45b916f0c40c43261620c40c45d15d10c40c00c40c415c15618667f1561561715ff1561561643c11565ce1560c20c26090c4⟩,
⟨149,7,[w 85,w 0,w 3,w 2,w 1,w 4,w 5],hints 0x5ff6ea5ff6f269a69a6f26ea6535ff69a5ff60469a6046a66ea6a66a669a6a66046ea6046a65ff5ff6046f26046045ff6046a66f26a66486ea6486f969a69a6f96ea6f964869a6489a06426426485ff5ff6486426482b65ff5ff6f96466466486046046486466486f960460464a6ea64a6fa69a69a6fa6ea6fa64a69a64a99f64264264a5ff5ff64a64264a2b45ff5ff6fa64664664a60460464a64664a6fa6046047fe64864864a7fe64a64a64864a7fe7fe7fe0c469a0c46716ea67167169a0f20c46ea0c40c45ff0c45b96425b95b95ff0dd0c46420c40c46040c43266463263266040d10c46460c40c47a80c415c64815c15c7a815c0c46480c415c7a70c00c464a0c40c47a70c415c64a15c5a069a69a5a36ea6ea5a369a69a5a06ea6ea5a95ff5ff59f64264259f5ff5ff5a96426424a460460459e64664659e6046044a46466467fc2a21565a964815684b2b30c25a964a0c284b2b16095a90c40c4⟩,
⟨149,7,[w 85,w 21,w 0,w 3,w 2,w 1,w 4,w 5],hints 0x5ff69a6535ff6046a66a66045ff6046046a664869a6f96486425ff6485ff64660464860464a69a6fa64a6425ff64a5ff64660464a60464864a64a7fe0c46710f20c40c45b90dd0c40c43260d10c40c41fd0ca0c40c00c464a69a6ea69a6ea5ff6425ff6426046466046467a82a26487a764a15c0c469a6ea69a6ea5ff6425ff64260464660464615615684b64a84b0c484b5a9⟩,
⟨149,7,[w 21,w 0,w 3,w 771,w 2,w 1,w 4,w 5],hints 0x5ff69a6535ff6046a66a66045ff6046046a615667f1861561565ce1711561563c11641566ea69a6ea69a6425ff6425ff64660464660464815664a69a6fa64a6425ff64a5ff64660464a6047fe15664a1565ac64a64a7490c46710f20c40c45b90dd0c40c43260d10c40c41fd1560c40c41fd1fd0c40c00c464a69a6ea69a6ea5ff6425ff6426046466046467a81565ad7fc5a90c20c26090c4⟩,
⟨149,7,[w 36,w 21,w 0,w 3,w 2,w 1,w 4,w 5],hints 0x5ff69a6535ff6466ea69a6465ff6465ff6f615667f1861561565ce1711561563c13c115664a69a6fa64a6425ff64a5ff64664a64a6fa64815664a1560c46710f20c40c45b90dd0c40c43260d10c40c41fd1560c40c00c464a69a6ea69a6ea5ff6425ff6425886467f61566481566480c20c215c0c469a6ea69a6ea5ff6425ff6426046043c11563c11567b664a7b60c47b65a9⟩,
⟨149,6,[w 21,w 0,w 3,w 2,w 1,w 4,w 769],hints 0x5ff6426425ff6046466a66045ff6046046a61566486481561565ce1711561563c11641566ea64a64a69a6425ff64a5ff65660464a60464815664a1560c43263260c40c45b90dd0c40c43263260c40c41fd1560c40c00c464a69a6ea69a6ea5ff6425ff6426049a56045881566481566480c20c215c0c4⟩,
⟨149,7,[w 21,w 0,w 3,w 764,w 2,w 1,w 4,w 5],hints 0x5ff69a6535ff6046a66a66045ff6046046a615667f1861561565ce1711561563c11641567f869a2bc69a6425ff6425ff64660464815664815664a69a6fa64a6425ff64a5ff6fa60464a60464815664a1566fa64a64a6fa0c46710f20c40c45b90dd0c40c43263260c40c41fd1560c40c43263260c40c00c464a69a6ea69a6ea5ff6425ff6427f66045881566481566488095a90c20c215c0c4⟩,
⟨149,7,[w 21,w 0,w 3,w 632,w 2,w 1,w 4,w 5],hints 0x5ff69a6ea5ff6046a66a66045ff6046046a615667f1861561565ce1711561563c11641566ea69a6ea69a6425ff64660464660464815664815664a69a6fa64a8145ff64a5ff64660464a60464815664a15681464a64a8140c46710f20c40c45b95b90c40c43260d10c40c41fd1560c40c45b95b90c40c00c464a69a6ea69a6ea7c25ff5a96046466046461566481566488135a90c20c215c0c4⟩,
⟨149,7,[w 21,w 0,w 3,w 2,w 1,w 4,w 5,w 1002],hints 0x6ea69a6425ff5ff6425ff69a6f25ff6466046046466046a66a66045ff6046046a664815615664815667f1861561565ce1711561563c116415664a6fa6fa64a64a69a6fa64a6425ff64a5ff64660464a60464815664a1560c46716710c40c46716710c40c45b90dd0c40c43260d10c40c41fd1560c40c00c464a7965a969a5a37f85ff6425ff64260464660464615664815664867064a6820c4⟩,
⟨149,7,[w 522,w 21,w 0,w 3,w 2,w 1,w 4,w 5],hints 0x5ff6f26535ff6046a66a66045ff6046046a615667f67f1561565ce1711561563c116415664a6fa6fa64a6425ff64a5ff64660464a60464815664a1560c46710f20c40c45b90dd0c40c43260d10c40c41fd1560c40c00c464a7f85a36ea5ff6425ff64260464660464615664815664867064a6820c469a69a5ff6425ff64260464660464615664815664888364a8830c48835a9⟩,
⟨149,7,[w 22,w 21,w 0,w 3,w 2,w 1,w 4,w 5],hints 0x5ff69a6535ff6046a66a66045ff6046046a664869a6f96486425ff6485ff64660464860464a69a6fa64a6425ff64a5ff64660464a60464864a64a7fe1fd69522c1fd1fd5f12171fd1fd46120a1fd1f61fd6481f91fd64a69a6ea69a6ea5ff6425ff6426046466046465ad6487fd6480c20c215c15c69a6ea69a6ea5ff6425ff6426046466046461561565ac64a84b64a0c40c484b5ac5ac7a7⟩,
⟨149,7,[w 21,w 8,w 0,w 3,w 2,w 1,w 4,w 5],hints 0x5ff69a6535ff6046a66a66045ff6046046a615667f1861561565ce1711561563c116415664a69a6fa64a6425ff64a5ff64660464a60498c15664a1560c46710f20c40c45b90dd0c40c43260d10c41f61560c40c00c464a6ea69a6ea69a6425ff6425ff64660464660464815664a5ac64a7491fd0c469a6ea69a6ea5ff6425ff6426046466046461567a81565ad0c20c26090c47fc5a9⟩,
⟨149,7,[w 21,w 133,w 0,w 3,w 2,w 1,w 4,w 5],hints 0x5ff69a6535ff6466ea69a6465ff6465ff6f615667f1861561565ce1711561563c13c115664a69a6fa64a6425ff64a5ff64664a64a6fa64815664a1560c46710f20c40c45b90dd0c40c46460d10c41fd1560c40c00c464a69a6ea69a6ea5ff6425ff6426046043c11563c11565ac64a7b664a3260c469a6ea69a6ea5ff6425ff64258864659e6461566481566480c20c215c0c45ac7b65ac85c⟩,
⟨149,6,[w 21,w 0,w 3,w 2,w 1,w 4,w 151],hints 0x5ff6426425ff6046466a66045ff6046046a61566486481561565ce1711561563c11641566ea64a64a69a6425ff64a5ff65660464a60464815664a1560c46713260c40c45b90dd0c40c43196040c40c41fd1560c40c00c464a69a6ea69a6ea5ff6425ff6426048226045881566481566480c20c215c0c4⟩,
⟨149,7,[w 21,w 143,w 0,w 3,w 2,w 1,w 4,w 5],hints 0x5ff69a6535ff6046a66a66045ff6046046a615667f1861561565ce1711561563c116415664a69a6fa64a6425ff64a5ff6fa60464a60464815664a1560c46710f20c40c45b90dd0c43196040c40c41fd1560c40c00c464a7f869a2c569a6425ff6425ff64660464815664815664a6fa64a6fa3260c469a6ea69a6ea5ff6425ff64260459e6045881566481566480c20c215c0c48095a9⟩,
⟨149,7,[w 21,w 26,w 0,w 3,w 2,w 1,w 4,w 5],hints 0x5ff69a6ea5ff6046a66a66045ff6046046a615667f1861561565ce1711561563c116415664a69a6fa64a98e5ff64a5ff64660464a60464815664a1560c46710f20c45b05ff0c40c43260d10c40c41fd1560c40c00c464a6ea69a6ea69a6425ff64660464660464815664815664a81464a7795b90c469a6ea69a6ea5ff7c25ff5a96046466046461566481566480c20c215c0c48135a9⟩,
⟨149,7,[w 21,w 0,w 3,w 2,w 1,w 4,w 5,w 158],hints 0x6ea69a6425ff5ff6425ff69a6f25ff6466046046466046a66a66045ff6046046a664815615664815667f1861561565ce1711561563c116415664a6fa6fa64a64a69a6fa64a6425ff64a5ff64660464a60464815664a1560c40c469a6710f25ff6425ff64260464660464615664815664866f67164a7965a969a5a369a5a05ff6425ff6426046466046461566481566480c20c2682671⟩,
⟨149,7,[w 149,w 21,w 0,w 3,w 2,w 1,w 4,w 5],hints 0x5ff6f26535ff6046a66a66045ff6046046a615667f67f1561565ce1711561563c116415664a6fa6fa64a6425ff64a5ff64660464a60464815664a1566656716ea5ff6425ff64260464660464615664815664866f67164a5a06ea5a36ea5ff6425ff6426046466046461566481566480c20c268267169a69a5ff6425ff6426046466046461566481566485ac64a88364a0c40c48835ac5ac7da⟩,
⟨149,6,[w 21,w 0,w 27,w 2,w 1,w 4,w 5],hints 0x5ff69a6ea5ff6046a66a66045ff6046046a615667f1861561565ce1711561563c116415664a69a6fa64a6425ff64660464a6046481560c46710ee0c40c45b90d90c40c43260cd0c40c41fd0c70c40c45f15f10c40c20f06700c20c20db5b80c20c20cf3240c20c289a1560c29410c215c0c4⟩,
⟨149,6,[w 21,w 175,w 0,w 2,w 1,w 4,w 5],hints 0x64269a6526426046a66a66046426046046a615667f1861561565ce5ce1561563c11641560c46710ee0c40c45b95b90c40c43260cd0c40c41fd0c70c464a69a6fa64a5ff5ff60464a6046465ce1565ce1565b90c45b90c40c20f06700c20c25b85b80c20c20cf3240c20c29921560c215c0c40c25b85b80c2⟩,
⟨149,7,[w 21,w 0,w 6,w 2,w 1,w 4,w 5],hints 0x5ff6ea5ff6f269a69a6f26ea6535ff69a5ff60469a6046a66ea6a66a669a6a66046ea6046a65ff5ff6046f26046045ff6046a66f26a61566ea15667f69a67f67f6ea18615669a1561566421565ce5ff5ce5ce6421711565ff1561566461563c16043c13c164616415660415664a6ea64a6fa69a69a6fa6ea6fa64a69a64a2cd64264264a5ff5ff64a64264a2cc5ff5ff6fa64664664a60460464a64664a6fa60460484b7fe64864a1561560c469a0c46716ea67167169a0ee0c46ea0c40c45ff0c45b96425b95b95ff0d90c46420c40c46040c43266463263266040cd0c46460c40c41560c41fd7fe1fd1fd1560c70c488d0c40c47490c41fd64a1fd1fd7fc1fd0c464a0c40c269a0c26706ea0f067069a6700c26ea0c20c25ff0c25b86420db5b85ff5b80c26420c20c26040c23246460cf3246043240c26460c20c21560c27fe7fe7fe7a91561560c288d0c27a97fc7fc0c264a0c274974915c0c20c40c4⟩,
⟨149,7,[w 21,w 0,w 6,w 3,w 2,w 1,w 4,w 5],hints 0x5ff69a6535ff6046a66a66045ff6046046a615667f1861561565ce1711561563c11641566ea69a6ea69a6425ff6425ff6466046466047fe1567fe6ea69a6ea69a6425ff6425ff64660464660464815664a64a0c46710f20c40c45b90dd0c40c43260d10c40c41fd1560c40c00c47490c41fd1fd0c469a6ea69a6ea5ff6425ff6426046466046461567fe15674a0c20c27fc5a915c0c4⟩,
⟨149,7,[w 21,w 0,w 3,w 2,w 9,w 1,w 4,w 5],hints 0x5ff69a6535ff6046a66a66045ff6046046a66ea69a6ea69a6425ff6425ff64660464660464869a6f96486425ff6485ff64660464860415615664a69a6fa64a6425ff64a5ff64660464a60484b64a64864a7fe0c46710f20c40c45b90dd0c40c43260d10c45ac0c40c484b0c41fd0ca0c41f90c464a69a6ea69a6ea5ff6425ff6426046466046465ac7a75ac84b7a86487a96487a764a15c0c4⟩,
⟨149,6,[w 21,w 0,w 3,w 2,w 1,w 4,w 150],hints 0x5ff6426425ff6046466a66045ff6046046a61566486481561565ce1711561563c116415664a64a6fa69a6425ff6425ff6566046fe6046481566481560c43263260c40c45b90dd0c40c43263260c40c41fd1560c40c00c46fa69a6ea69a6ea5ff6425ff6426047dd6045881566481566480c20c215c0c4⟩,
⟨149,7,[w 21,w 0,w 138,w 3,w 2,w 1,w 4,w 5],hints 0x5ff69a6535ff6046a66a66045ff6046046a615667f1861561565ce1711561563c11641566ea69a6fa69a6425ff6425ff6fa6046fe6481566481567f869a2d169a6425ff6425ff64660464815664815664a64a0c46710f20c40c45b90dd0c40c43263260c40c41fd1560c40c00c46fa0c43263260c469a6ea69a6ea5ff6425ff64260459e6045881566481566480c20c28095a915c0c4⟩
]
def nb20 : Array Node := #[
⟨149,7,[w 21,w 153,w 0,w 3,w 2,w 1,w 4,w 5],hints 0x5ff69a6535ff6466ea69a6465ff6465ff6f615667f1861561565ce1711561563c13c11566ea69a6fa69a6425ff6425ff6456466fa6481566481560c46710f20c40c45b90dd0c40c43260d10c40c41fd1560c40c00c46fa69a6ea69a6ea5ff6425ff6426046043c11563c115664a64a7b60c45ac0c469a6ea69a6ea5ff6425ff64258864659e6461566481566480c20c215c0c45ac7b65ac85c⟩,
⟨149,6,[w 21,w 165,w 0,w 2,w 1,w 4,w 5],hints 0x5ff69a6ea5ff6046a66a66045ff6046046a664869a6f96486405ff6485ff6466046486040c46710ee0c40c45b90d90c40c43260cd0c40c41fd1fd0c464a69a6fa64a8145ff64a5ff6fa60464a6041561561fd0c41fd0c40c20f06700c20c20db5b80c20c20cf3240c20c26485ee0c215c0c40c264a99c0c2⟩,
⟨149,5,[w 21,w 0,w 11,w 2,w 1,w 32],hints 0x6046045ff6ea1565ff6481561563c11641566425ff64a5ff64e64a64a60d64815664a1560c462333c0c40c43260cd0c40c41fd0c70c40c45b90dd0c40c20f05ff0c20c20cf3240c20c26481560c25b80c215c0c4⟩,
⟨149,6,[w 21,w 0,w 11,w 2,w 28,w 1,w 5],hints 0x69f6a66a66ea5ff69a2d55ff60460415667f5d61561563c11641561565ff64815664a69a6fa64a6fa64a64a6a66425ff64a5ff64815664a1560c46710ee0c40c43260cd0c40c462333c0c40c41fd0c70c40c45b90dd0c40c20f06700c20c20cf3240c20c28925ff0c20c26481560c25b80c215c0c4⟩,
⟨149,7,[w 21,w 0,w 11,w 2,w 1,w 4,w 5],hints 0x5ff6ea5ff7f269a69a7f76ea6ea5ff69a5ff60469a6046a66ea6a66a669a6a66046ea6046a65ff5ff6047f76046045ff6046a62d66a61566ea15667f69a67f67f6ea18615669a1561568991565ce5ff5ce5ce7f71711565ff1561566461563c16043c13c164616415660415664a6ea64a6fa69a69a6fa6ea6fa64a69a64a81481464264a5ff5ff6fa64664664a60460464a64664a6fa6046042d464864864a15615664a64864a2cc1561560c469a0c46716ea67167169a0ee0c46ea0c40c45ff0c45b98145b95b95ff0d90c48920c40c46040c43266463263266040cd0c46460c40c41560c41fd6481fd1fd1560c70c46480c40c47790c45b964a5b95b98165b90c464a0c40c269a0c26706ea0f067069a6700c26ea0c20c25ff0c28148140db7c35ff5ff0c28920c20c26040c23246460cf3246043240c26460c20c21560c22b46486482a01561560c26480c27c38165b80c264a0c277777915c0c20c40c4⟩,
⟨149,7,[w 21,w 0,w 11,w 3,w 2,w 1,w 4,w 5],hints 0x5ff69a6ea5ff6046a66a66045ff6046046a615667f1861561565ce1711561563c11641566ea69a6ea69a8145ff8146466046466046481566481566ea69a6ea69a6425ff64660464660464815664815664a64a0c46710f20c40c45b95b90c40c43260d10c40c41fd1560c40c00c47790c45b95b90c469a6ea69a6ea5ff8145ff7766046466046461566481566480c20c27c35a915c0c4⟩,
⟨149,7,[w 21,w 0,w 3,w 2,w 1,w 4,w 5,w 157],hints 0x69a69a5ff6426425ff5ff6f26535ff6046466466046046a66a66045ff6046046a615664864815615667f67f1561565ce1711561563c116415664a64a6ea6fa6596425ff6425ff6466046466046481566481565ac0c40c48830c46710f20c40c45b90dd0c40c43260d10c40c41fd1560c466f0c46fa5ac7da5ac8835a06ea5a66ea5ff6425ff64260464660464615664815664867067015c0c4⟩,
⟨149,7,[w 148,w 21,w 0,w 3,w 2,w 1,w 4,w 5],hints 0x5ff69a6f25ff6046a66a66045ff6046046a615667f1861561565ce1711561563c11641566e96fa69a6425ff6425ff6466046466046481566481560c46716710c40c45b90dd0c40c43260d10c40c41fd1560c466f0c46fa69a82569a5a05ff6425ff64260464660464615664815664867067015c0c46ea69a6425ff6425ff64660464660464815664815664a64a0c46710c46717965a9⟩,
⟨149,6,[w 0,w 3,w 2,w 926,w 1,w 4,w 5],hints 0x5ff69a6535ff6046a66a66045ff6046046a669a6ea69a6ea5ff6f25ff6f260464660495e15667f1861561565ce1711561563c11641566481561566f964a69a6fa64a6425ff64a5ff6fa60464a6046fa64a0c20c245a15664a1560c46710f20c40c45b90dd0c40c43260d10c40c415c3c70c40c41fd1560c40c00c40c43c7⟩,
⟨149,6,[w 21,w 0,w 3,w 2,w 1,w 4,w 154],hints 0x5ff6426425ff6046466a66045ff6046046a61563c11861561565ce1711561566041641566ea64a64a69a6425ff64a5ff65660464a6046f915664a1560c44614610c40c45b90dd0c40c43260d10c40c41fd1560c40c00c464a69a6ea69a6ea5ff6425ff6426047e96044a41566f91566f90c20c215c0c4⟩,
⟨149,7,[w 21,w 0,w 3,w 134,w 2,w 1,w 4,w 5],hints 0x5ff69a6535ff6046a66a66045ff6046046a615667f1861561565ce1711561566041647f869a2dd69a6425ff6425ff6466043c115664a69a6fa64a6425ff64a5ff6fa60464a6046f915664a1566fa64a64a6fa0c46710f20c40c45b90dd0c40c43260d10c40c41fd1560c40c44614610c40c00c464a69a6ea69a6ea5ff6425ff64260459e6044a41566f91566f97727a82dc5ad0c20c215c0c4⟩,
⟨149,6,[w 1025,w 0,w 3,w 2,w 1,w 4,w 5],hints 0x5ff69a6535ff6046a66a66045ff6046046a615667f1861561565ce1711561563c116415632469a6fa3243245ff64a32431732432460432415664a1560c46710f20c40c45b90dd0c40c43263260c40c41fd1560c40c00c40c460969a6ea69a6ea5ff6425ff6426046466046461566f915664832464a0c20c215c0c43260c4⟩,
⟨149,6,[w 21,w 0,w 562,w 2,w 1,w 4,w 5],hints 0x5ff69a6535ff6466ea69a6465ff6465ff6f615667f1861561565ce1711561563b564815664a6fa69a64a5ff64a5ff81460460464a6fa6481563c11560c46710f20c40c45b90dd0c40c43260cd0c40c41fd1560c40c00c40c464a3246ea69a3243246425ff3240cf0cf3246461566481563245ac3240c20c215c0c4⟩,
⟨149,7,[w 156,w 21,w 0,w 3,w 2,w 1,w 4,w 5],hints 0x5ff69a6535ff6466ea69a6465ff6465ff6f615667f1861561565ce1711563b564615664a69a6fa64a6425ff64a5ff64664a64a6fa6f915664a1560c46710f20c40c45b90dd0c40c43263260c40c41fd1560c40c00c464a69a6ea69a6ea5ff6425ff6424a464659e6461566f91566f90c20c215c0c469a6ea69a6ea5ff6425ff6426046043c11567fe64a2e064a3260c43260c457e5882df4a4⟩,
⟨149,6,[w 0,w 3,w 2,w 838,w 1,w 4,w 5],hints 0x5ff69a6ea5ff6046a66a66045ff6046046a669a59469a5a05ff6425ff78060459e60458815667f1861561565ce1711561563c116415664815615695364a69a6fa64a84f5ff64a5ff64660464a6048f364a0c20c25ee15664a1560c46710f20c40c45b90dd0c40c43260d10c40c415c5d10c40c41fd1560c40c00c40c45d1⟩,
⟨149,7,[w 21,w 0,w 3,w 10,w 2,w 1,w 4,w 5],hints 0x5ff69a6ea5ff6046a66a66045ff6046046a615667f1861561565ff1711563c11641566ea69a6ea69a6425ff6466046466045ce15664a69a6fa64a89b5ff64a5ff64660464a60489a15664a15681464a64a2cc0c46710f20c40c45b90dd0c40c43260d10c40c41fd1560c40c45f15f10c40c00c464a69a6ea69a6ea5ff59f5ff7806046466046461562b61567847807c22e25a90c20c215c0c4⟩,
⟨149,6,[w 0,w 3,w 604,w 2,w 1,w 4,w 5],hints 0x5ff69a6535ff6046a66a66045ff6046046a615667f1861561565ce1711561563c11641566ea69a6ea69a6425ff6425ff6466046466046481566f91560c269a0f00c20c25b80db0c20c23240cf0c20c215664a0c20c264a64a0c20c46716710c40c45b90dd0c40c43260d10c40c41541560c40c41fd15c0c40c20c40c4609⟩,
⟨149,6,[w 21,w 400,w 0,w 2,w 1,w 4,w 5],hints 0x5ff6f26535ff6046a66a66045ff6046046a664867f1866486425ff6485ff6466046486040c46710f20c40c45b90d90c40c43260cd0c40c41fd0ca0c464a69a6fa64a8145ff64a5ff6a660464a60415615664a64864a0c41f90c40c26ea6640c20c20db5b80c20c20cf3240c20c26481f40c215c0c40c264a5ac0c2⟩,
⟨149,7,[w 21,w 0,w 3,w 2,w 1,w 4,w 5,w 155],hints 0x69a69a5ff6426425ff5ff6f26535ff6046466466046046a66a66045ff6046046a61561566ea67f1866425ff6425ff6466046466042e564a64a7fe64a6fa6fa64a6425ff64a5ff64660464a6046f964a64a67f0c41fd1fd0c40c46716710c40c45b90dd0c40c43260d10c40c41fd1fd0c40c00c464a2e45a35a84a65a06ea4a46ea5ff6425ff64260464660464667f6f967f6f90c20c215c0c4⟩,
⟨149,6,[w 597,w 0,w 3,w 2,w 1,w 4,w 5],hints 0x5ff69a6f25ff6046a66a66045ff6046046a615667f1861561565ce1711561563c116415664a69a6fa64a6425ff64a5ff64660464a6041f415664a1560c46710f20c40c45b90dd0c40c43260d10c40c415c15c0c40c00c40c415c69a92f69a6ea5ff6f25ff6f260459e6045881566481566f964a6fa0c20c215c0c415c0c4⟩,
⟨149,7,[w 147,w 21,w 0,w 3,w 2,w 1,w 4,w 5],hints 0x5ff69a6f25ff6046a66a66045ff6046046a667667f69a6425ff6425ff64660464660464a69a6fa64a6425ff64a5ff64660464a6046f964a64a67f0c46710f20c40c45b90dd0c40c43260d10c40c41fd1fd0c40c00c464a69a82f69a5a05ff6425ff64260464660464667f6f967f6f90c20c215c0c46ea69a6425ff6425ff64660464660415615664a6fa64a6fa1fd0c41fd0c47a88372e75ad⟩,
⟨149,6,[w 0,w 3,w 2,w 1,w 652,w 4,w 5],hints 0x5ff69a6f25ff69a6ea69a6ea5ff6425ff6f26046a66a66045ff6046046a664660460496015667f1861561565ce1711566f91561566f91563c116415664a69a6fa64a61e5ff64a5ff6fa64a0c20c262060464a60464815664a1560c46710f20c40c45b90dd0c40c415c6090c40c43260d10c40c41fd1560c40c00c40c4609⟩,
⟨149,6,[w 21,w 0,w 3,w 2,w 1,w 4,w 32],hints 0x5ff5ff65369a6046046a66ea60d60d6536a61566486481561565ce1711561563c11641566ea64a64a69a65264a64a2d565664a64a6a664815664a1560c46236230c40c45b90dd0c40c43260d10c40c41fd1560c40c00c464a69a6ea69a6ea9266537ed6536a67ec6a64a41566481566480c20c215c0c4⟩,
⟨149,7,[w 21,w 0,w 3,w 2,w 28,w 1,w 4,w 5],hints 0x6ea69a6f269a69a6a66a66ea6a66f26af7f869a2ea69a5ff5ff60460415667f1861561565ce1711561563c116415615664864815664a69a6fa64a6f264a64a2d66fa64a64a6a66fa64a64a6fa64815664a1560c46710f20c40c45b90dd0c40c43260d10c40c46236230c40c41fd1560c40c00c464a69a6ea69a6ea78b6f259f6f26a659e6a64a478b7c22e95a91566481566480c20c215c0c4⟩,
⟨149,8,[w 21,w 0,w 3,w 2,w 1,w 4,w 5],hints 0x7f75ff6ea5ff7f26f269a69a7f76f26ea6537f85ff69a5ff7f660469a6047f16a66ea6a67f66a669a6a67f86046ea6047f66a65ff5ff7f76046f26047f66045ff6042eb6a66f26a67f81566ea1562e867f69a67f2e667f6ea1867f815669a1567fb1566421567fb5ce5ff5ce7f75ce6421712e31565ff1562e11566461567f63c16043c17f63c16461642de1566041567f864a6ea64a2da6fa69a69a2d96fa6ea6fa7f864a69a64a81481464264281464a5ff5ff7f764a64264a2d82d75ff5ff2d36fa6466467f664a6046047f664a64664a2d26fa6046047fe7fe6486487fe64a1561562d064a64864a2cf2ce1561567f80c469a0c42ca6716ea6712c967169a0f27f80c46ea0c42c80c45ff0c47f75b96425b97c25b95ff0dd7c20c46420c42c70c46040c47f63266463267f63266040d12c40c46460c42c20c41560c42c11fd6481fd7a81fd1561567a80c46480c45ac5ac5ac0c05ac0c45ac0c45ac5ac64a64a7f85a069a69a2c05a36ea6ea2bf4a469a69a7f85a06ea6ea2be5a95ff5ff7f759f6426427f759f5ff5ff7c25a96426422bd4a46046047f659e6466467f659e6046042bb4a46466462ba5ad1561562b92b76486482b02ac1561567a85ad6486485ac5ac5ac0c27c25a964a0c25ac5ac5ac15c7c25a90c40c4⟩,
⟨149,6,[w 33,w 3,w 131,w 2,w 1,w 4,w 5],hints 0x5ff69a6535ff6046a66a66045ff6046046a615667f1861561565ce1711561563c11641560c46710f20c40c45b90dd0c40c43260d10c40c415c15c0c40c26700f00c20c25b80db0c20c23240cf0c20c21568d10c20c40c20c415c1fd22c6951fd1fd2175f11fd1fd20a4611fd0ca1565a90c415f0c2⟩,
⟨149,6,[w 33,w 128,w 0,w 2,w 1,w 4,w 5],hints 0x5ff69a6535ff6046a66a66045ff6046046a615667f1861561565ce1711561563c11641560c46710f20c40c45b90dd0c40c43260d10c40c415c15c0c40c26700f00c20c25b80db0c20c23240cf0c20c21568c80c20c40c20c415c64a69a6fa64a6425ff64a5ff64660464a60464715615f0c45a90c2⟩,
⟨149,6,[w 33,w 0,w 125,w 3,w 1,w 4,w 5],hints 0x5ff69a6535ff6046a66a66045ff6046046a60c26700f00c20c25b80db0c20c23240cf0c215667f1861561565ce1711561563c11641561560c28c80c20c46710f20c40c45b90dd0c40c43260d10c40c20c40c415c0c415c15c0c464869a6f96486425ff6485ff6466046486046470c25a91560ca0c4⟩,
⟨149,6,[w 59,w 0,w 3,w 2,w 1,w 4,w 5],hints 0x5ff69a6ea5ff6046a66a66045ff6046046a615667f1861561565ce1711561563c11641560c26700f00c20c25b80db0c20c23240cf0c20c21568c40c20c46710f20c40c45b90dd0c40c43260d10c40c415c15c0c40c20c40c415c6ea69a6ea69a6425ff64660464660464815664a0c25f10c4⟩,
⟨149,6,[w 0,w 591,w 3,w 2,w 1,w 4,w 5],hints 0x64269a6536426046a66a66046426046046a615667f1861561565ce5ce1561563c11641560c26700f00c20c25b85b80c20c23240cf0c20c21569780c25a069a5a269a5ff5ff6046466046465ce1565ce1565b80c25b80c20c46710f20c40c45b95b90c40c43260d10c40c415c15c0c40c20c40c415c0c45b95b90c4⟩,
⟨149,7,[w 33,w 0,w 3,w 2,w 1,w 4,w 5],hints 0x5ff6ea5ff6f269a69a6f26ea6535ff69a5ff60469a6046a66ea6a66a669a6a66046ea6046a65ff5ff6046f26046045ff6046a66f26a61566ea15667f69a67f67f6ea18615669a1561566421565ce5ff5ce5ce6421711565ff1561566461563c16043c13c16461641566041560c26ea0c267069a6706706ea0f00c269a0c20c26420c25b85ff5b85b86420db0c25ff0c20c26460c23246043243246460cf0c26040c20c284d0c284d15615684d84d84d0c21560c20c469a0c46716ea67167169a0f20c46ea0c40c45ff0c45b96425b95b95ff0dd0c46420c40c46040c43266463263266040d10c46460c40c41560c415c74a15c15c15615c0c474a0c415c0c20c20c47490c40c40c20c415c74915c5a06ea6ea5a469a69a5a46ea6ea5a069a69a2f26426425a95ff5ff5a96426422f15ff5ff4a464664659e60460459e64664657e60460484b2f06485a91561567fc2ef64a5a90c20c27fc2ee1fd5a90c40c4⟩,
⟨149,7,[w 33,w 7,w 0,w 3,w 2,w 1,w 4,w 5],hints 0x5ff69a6535ff6046a66a66045ff6046046a615667f1861561565ce1711561563c11641560c26700f00c20c25b80db0c20c23240cf0c20c215684d0c215c68218b15c15c5d117615c15c3c716915c15615c15c6090c00c215c6ea69a6ea69a6425ff6425ff6466046466042f015674a7490c20c40c46ea69a6ea69a6425ff6425ff6466046466046481567fc0c27fc15c7fc5a9⟩
]
def nb21 : Array Node := #[
⟨149,7,[w 7,w 0,w 3,w 2,w 592,w 1,w 4,w 5],hints 0x5ff69a6535ff6046a66a66045ff6046046a66ea69a6ea69a6425ff6425ff64660464660464869a6f96486425ff6485ff6466046486041561560c26700f00c20c25b80db0c20c23240cf0c20c25ac7a70c20c284d6480c215c68218b15c15c5d117615c15c3c716915c60915c15c60960915c15c6090c00c215c6ea69a6ea69a6425ff6425ff64660464660484b5a96485ad74a64a0c21fd15c⟩,
⟨149,5,[w 142,w 0,w 3,w 2,w 417,w 5],hints 0x6046a66a66041646796f91641561561646040c26700f00c20c23240cf0c20c22026480c20c46710f20c40c415c15c0c40c415c15c0c40c20c40c415c5ff69a6535ff6045ff6046a65ff1646481645b80c20db0c25b90c40dd0c4⟩,
⟨149,6,[w 0,w 125,w 3,w 2,w 417,w 4,w 5],hints 0x5ff69a6535ff6046a66a66045ff6046046a664869a6f96486425ff6485ff6466046486040c26700f00c20c25b80db0c20c23240cf0c20c26476480c257869a7c569a2f65ff4b05ff96460416416490a0c264a0c20c46710f20c40c45b90dd0c40c415c15c0c40c415c15c0c40c20c40c415c0c415c15c0c4⟩,
⟨149,5,[w 222,w 142,w 0,w 3,w 2,w 5],hints 0x15667f6371560c26700f00c20c21566480c20c46710f20c40c415c15c0c40c20c40c415c5ff69a6535ff5ff1563cf1565b80c20db0c25b90c40dd0c46046a66a66046041561641563240c20cf0c23260c40d10c45ff6046046a6⟩,
⟨149,5,[w 222,w 258,w 0,w 3,w 2,w 4],hints 0x1565ce3cf1560c25b80db0c20c21566480c20c45b90dd0c40c415c15c0c40c20c40c415c69a5ff6535ff69a1563e61566700c20f00c26710c40f20c45ff6046046a66041561641563240c20cf0c23260c40d10c46046a66a6604⟩,
⟨149,6,[w 222,w 0,w 125,w 3,w 2,w 4,w 5],hints 0x5ff69a6535ff64869a6f96486425ff6485ff0c26700f00c20c25b80db0c20c26476480c22f969a4a469a2f85ff4a45ff1561569640c26fa0c20c46710f20c40c45b90dd0c40c415c15c0c40c20c40c415c0c415c15c0c46046a66a66045ff6046046a66046466486043240c20cf0c290a6043260c40d10c4⟩,
⟨149,6,[w 0,w 125,w 3,w 2,w 1,w 1047,w 5],hints 0x5ff69a6535ff6046a66a66045ff6046046a664869a6f96486425ff6485ff6466046486040c26700f00c20c25b80db0c20c23240cf0c20c26476480c258269a4a469a9735ff4a46044b060417117194d0c264a0c20c46710f20c40c415c15c0c40c43260d10c40c415c15c0c40c20c40c415c0c415c15c0c4⟩,
⟨149,6,[w 142,w 0,w 3,w 2,w 1,w 5],hints 0x60469a6046a66ea6a66a669a6a66046ea6041566ea15667f69a67f67f6ea5d615669a1561566461563c16043c13c16461641566041560c26ea0c267069a6706706ea0f00c269a0c20c26460c23246043243246460cf0c26040c20c26480c285115615696b6486480c21560c20c469a0c46716ea67167169a0f20c46ea0c40c46040c43266463263266040d10c46460c40c41560c415c64815c15c15615c0c46480c415c0c20c20c49760c40c40c20c415c96b15c5ff6ea5ff6f269a69a6f26ea6535ff69a5ff6f26046045ff6a65ff5ff6046046f26a66a65ff6485ff6421561566426481715ff1561565ff5b85b86420c20c26425b80db5ff0c20c26425b95b95ff0c40c45ff5b90dd6420c40c4⟩,
⟨149,5,[w 142,w 0,w 3,w 2,w 1,w 313],hints 0x6046a66a66041561565d66486466046486040c26700f00c20c23240cf0c20c26476480c20c415c15c0c40c43260d10c40c415c15c0c40c20c40c415c5ff69a6535ff6045ff6046a65ff6426485ff5b80c20db0c25b90c40dd0c4⟩,
⟨149,5,[w 142,w 258,w 0,w 3,w 2,w 1],hints 0x1563c11641560c23240cf0c20c21566480c20c43260d10c40c415c15c0c40c20c40c415c6a66046a660469a1565d61566700c20f00c26710c40f20c46045ff6046a65ff1561711565b80c20db0c25b90c40dd0c45ff69a6535ff⟩,
⟨149,6,[w 142,w 0,w 125,w 3,w 2,w 1,w 5],hints 0x6046a66a660464869a6f96486466046486040c26700f00c20c23240cf0c20c26476480c22ff69a2fd69a2f86042f66041561569670c296b0c20c46710f20c40c43260d10c40c415c15c0c40c20c40c415c0c415c15c0c45ff69a6535ff6045ff6046a65ff6426485ff5b80c20db0c27c75ff5b90c40dd0c4⟩,
⟨149,6,[w 142,w 0,w 3,w 2,w 1,w 4,w 5],hints 0x6ea69a6ea69a6046a66a66046a66046046a615667f1861561565c56481561563c11641560c26700f00c20c25b85b80c20c23240cf0c20c21566480c20c46710f20c40c45b95b90c40c43260d10c40c415c15c0c40c20c40c415c6ea69a6ea69a5ff5ff6046a66046a66481565ce1565b80c25b80c25b90c45b90c4⟩,
⟨149,6,[w 0,w 125,w 3,w 2,w 1,w 4,w 313],hints 0x5ff69a6535ff6046a66a66045ff6046046a664869a6f96486425ff6485ff6466046486040c26700f00c20c25b80db0c20c23240cf0c20c26476480c298669a2fd5ff4a45ff4a46047c56041866489320c26fa0c20c415c15c0c40c45b90dd0c40c43260d10c40c415c15c0c40c20c40c415c0c415c15c0c4⟩,
⟨149,6,[w 258,w 0,w 125,w 3,w 2,w 1,w 4],hints 0x5ff6046046a66425ff6485ff6466046486040c25b80db0c20c23240cf0c20c26476480c22ff5ff5825ff2f96045786041561569860c264a0c20c45b90dd0c40c43260d10c40c415c15c0c40c20c40c415c0c415c15c0c469a5ff6535ff6a66046a660469a6486f96486700c20f00c293269a6710c40f20c4⟩,
⟨149,6,[w 0,w 125,w 3,w 10,w 1,w 4,w 5],hints 0x5ff69a6ea5ff6046a66a66045ff6046046a664869a6f96486425ff6466046486040c26700f00c20c25b80db0c20c23240cf0c20c26476480c215667f1861561565ff1711561563c11641561565ce5a91561560c264a0c20c46710f20c40c45b90dd0c40c43260d10c40c45d15d10c40c20c40c415c0c415c15c0c4⟩,
⟨149,7,[w 0,w 125,w 3,w 2,w 1,w 4,w 5],hints 0x5ff6ea5ff6f269a69a6f26ea6535ff69a5ff60469a6046a66ea6a66a669a6a66046ea6046a65ff5ff6046f26046045ff6046a66f26a66486ea6486f969a69a6f96ea6f964869a6489756426426485ff5ff6486426483045ff5ff6f96466466486046046486466486f96046040c26ea0c267069a6706706ea0f00c269a0c20c26420c25b85ff5b85b86420db0c25ff0c20c26460c23246043243246460cf0c26040c20c26480c274b74b64774b6486480c274b0c25a03035a05a769a69a5a73025a75a069a69a3013002fc8195ff5ff7c72fb7c757a5ff5ff4a42fa4a459e60460459e2f759e57e6046047492f01565a96481565ac84b5ac8480c20c27a674b64a5ac0c20c20c469a0c46716ea67167169a0f20c46ea0c40c45ff0c45b96425b95b95ff0dd0c46420c40c46040c43266463263266040d10c46460c40c484c0c415c64815c15c84c15c0c46480c415c0c20c20c484b0c40c40c20c415c84b15c0c45ac0c415c7c715c15c5ac15c0c48190c4⟩,
⟨149,6,[w 7,w 222,w 0,w 3,w 2,w 4,w 5],hints 0x5ff69a6535ff15667f3e61561565ce3cf1560c26700f00c20c25b80db0c20c21566480c215c6823eb15c15c5d13d415c15615c15c6090c00c215c6046a66a66045ff6046046a66041561641563240c20cf0c260915c60915c6ea69a6ea69a6425ff6425ff6481566481566fa0c20c40c4646604646604⟩,
⟨149,6,[w 7,w 142,w 0,w 3,w 2,w 1,w 5],hints 0x6046a66a660415667f5d61561563c11641560c26700f00c20c23240cf0c20c21566480c215c6825d715c15c3c716915c15615c15c6090c00c215c5ff69a6535ff6045ff6046a65ff1561711565b80c20db0c260915c60915c6ea69a6ea69a64660464660464815664815696b0c20c40c46425ff6425ff⟩,
⟨149,6,[w 7,w 0,w 3,w 2,w 1,w 4,w 313],hints 0x5ff69a6535ff6046a66a66045ff6046046a61561561866486425ff6485ff6466046486040c26700f00c20c25b80db0c20c23240cf0c20c22246480c260915c15c60915c5d117615c15c3c716915c60915c15c6090c00c215c6ea69a6ea69a6425ff6425ff6466046466046481866481866fa0c20c40c4⟩,
⟨149,7,[w 7,w 0,w 125,w 3,w 2,w 1,w 4,w 5],hints 0x5ff69a6535ff6046a66a66045ff6046046a664869a6f96486425ff6485ff6466046486040c26700f00c20c25b80db0c20c23240cf0c20c288f6480c284769a30869a3075ff84a5ff3066048456041561565ac0c27a70c215c68218b15c15c5d117615c15c3c716915c60915c15c6090c00c215c60915c15c6096ea69a6ea69a6425ff6425ff64660464660484c6482f084b0c27a75a90c40c4⟩,
⟨149,6,[w 7,w 0,w 3,w 2,w 1,w 4,w 1006],hints 0x5ff6426425ff6046466a66045ff6046046a61566486481561565ce1711561563c11641560c26700f00c20c25b80db0c20c23240cf0c20c21566480c215c68218b15c15c5d117615c15c3c716915c15615c15c6090c00c215c6ea69a6ea69a6425ff6425ff57e6049316046481566481566fa0c20c40c4⟩,
⟨149,7,[w 881,w 7,w 0,w 3,w 2,w 1,w 4,w 5],hints 0x5ff69a6535ff6046a66a66045ff6046046a615667f1861561565ce1711561563c11641560c26700f00c20c25b80db0c20c23240cf0c20c21566480c215c68218b15c15c5d117615c15c3c716915c15615c15c6090c00c215c6ea69a6ea69a6425ff6425ff57e6048456481566481566fa0c20c40c484769a30a69a6425ff6425ff6466046481566481568090c280915c8095a9⟩,
⟨149,7,[w 7,w 0,w 601,w 3,w 2,w 1,w 4,w 5],hints 0x5ff69a6535ff6466ea69a6465ff6465ff6f615667f1861561565ce1711561563c13c11560c26700f00c20c25b80db0c20c23243240c20c21566480c269a6ea69a6ea5ff6425ff6426046043c11563c11563240c23240c215c68218b15c15c5d117615c15c3c73c715c15615c15c6090c00c215c15c3c73c715c6ea69a6ea69a6425ff6425ff84564657e6481566481566fa0c27b65a90c40c4⟩,
⟨149,6,[w 0,w 961,w 3,w 2,w 1,w 4,w 5],hints 0x5ff69a6ea5ff6046a66a66045ff6046046a664869a6f96486405ff6485ff6466046486040c26700f00c20c25b80db0c20c23240cf0c20c26476480c25a069a7eb69a9735ff6425ff57e60459e6041561569440c264a0c20c46710f20c40c45b90dd0c40c43260d10c40c415c15c0c40c20c40c415c0c415c15c0c4⟩,
⟨149,6,[w 31,w 0,w 2,w 9,w 1,w 4,w 5],hints 0x5ff69a6ea5ff6046a66a66045ff6046046a60c26700f00c20c25b80db0c20c23240cf0c264869a6f96489ad5ff6485ff6466046486041560c20c46710f20c40c45b02140c40c43260d10c40c20c40c46090c415c0c70c464a69a6fa64a6425ff64660464a60495b0c264864a64a8c45b90c4⟩,
⟨149,5,[w 31,w 0,w 3,w 2,w 1,w 32],hints 0x6046045ff6ea1565ff6481561563c11641560c25ff5bf0c20c23240cf0c20c21566480c20c46096090c40c43260d10c40c415c15c0c40c20c40c415c6425ff6535ff64f60d65360d64815664815664a0c20dd0c4⟩,
⟨149,6,[w 31,w 0,w 3,w 2,w 28,w 1,w 5],hints 0x69f6a66a66ea5ff69a30f5ff60460415667f5d61561563c11641561565ff6481560c26705bf0c20c23240cf0c20c25ff8700c20c21566480c20c46715c00c40c43260d10c40c46096090c40c415c15c0c40c20c40c415c6ea69a6f269a6f26a66f66a66425ff8bd5ff64815664815664a0c20dd0c4⟩,
⟨149,7,[w 31,w 0,w 3,w 2,w 1,w 4,w 5],hints 0x5ff6ea5ff83f69a69a8466ea6ea5ff69a5ff60469a6046a66ea6a66a669a6a66046ea6046a65ff5ff6048466046045ff6046a63106a61566ea15667f69a67f67f6ea18615669a1561568c31565ce5ff5ce5ce8461711565ff1561566461563c16043c13c16461641566041560c26ea0c267069a6706706ea0f00c269a0c20c28700c25b85ff5b85b88700db0c25ff0c20c26460c23246043243246460cf0c26040c20c26480c28c415615630e6486480c21560c20c469a0c46716ea67167169a0f20c46ea0c40c45ff0c45d17765b05d15ff1760c47760c40c46040c43266463263266040d10c46460c40c41560c415c64815c15c15615c0c46480c415c0c20c20c47790c40c40c20c415c77915c5a06ea6ea5a269a69a5a26ea6ea5a069a69a86f57a6425a95ff5ff4a464664659e60460459e64664657e60460430d6486485ab1561565ab6486482f115615681357a64a5a90c20c286f57a5b95a90c40c4⟩,
⟨149,7,[w 31,w 7,w 0,w 3,w 2,w 1,w 4,w 5],hints 0x5ff69a6ea5ff6046a66a66045ff6046046a615667f1861561565ce1711561563c11641560c26700f00c20c25b80db0c20c23240cf0c20c21566480c215c68218b15c15c5d117615c15c3c716915c15615c15c6090c00c215c6ea69a6ea69a57a5ff7766466046466046481566481567790c20c40c46ea69a6ea69a6425ff6466046466046481566481568160c281615c5a95a9⟩,
⟨149,6,[w 806,w 0,w 3,w 2,w 1,w 4,w 5],hints 0x5ff69a6535ff6046a66a66045ff6046046a65ce69a5d95ce5c55ce5ce5ff5ce6046465ce0c26700f00c20c25b80db0c20c23240cf0c20c25ce9500c20c46710f20c40c45b90dd0c40c43260d10c40c415c15c0c40c20c40c415c6ea69a6ea69a6425ff6425ff64660464660415615664a0c28ee0c215c0c415c0c4⟩,
⟨149,5,[w 0,w 197,w 10,w 9,w 1,w 5],hints 0x6046a66a66040c26702240c20c23242020c264869a6516486466046486045ce0c25ff69a6fa5ff6045ff6046465b80c220f0c25ff64a64a5ff0c46712260c40c43262040c40c20c40c46090c45d15ba0c40c45b95d10c4⟩,
⟨149,6,[w 0,w 197,w 2,w 9,w 1,w 4,w 5],hints 0x64269a6526426046a66a66046426046046a60c26700f00c20c25b85b80c20c23240cf0c264869a6f96486426486483146466046486041560c264a69a6fa64a5ff5ff60464a6046465b80c25b80c295064a64a6480c46710f20c40c45d10dd0c40c43260d10c40c20c40c46090c415c0c70c40c45b95d10c4⟩
]
def nb22 : Array Node := #[
⟨149,6,[w 0,w 197,w 3,w 10,w 2,w 1,w 5],hints 0x6046a66a660415667f1861561563c116415664269a6536426466046466045ce1560c26700f00c20c23240cf0c20c21563140c20c26416420c25ff69a79e5ff6045ff6046465ff1561711565ff64296e5ff5b80c20db0c20c46710f20c40c43260d10c40c415c15c0c40c45d15d10c40c20c40c415c0c45b95d10c4⟩,
⟨149,7,[w 0,w 197,w 3,w 2,w 1,w 4,w 5],hints 0x6426ea6426f269a69a6f26ea65364269a64260469a6046a66ea6a66a669a6a66046ea6046a66426426046f26046046426046a66f26a61566ea15667f69a67f67f6ea18615669a1561566421565ce9755ce5ce6425ce1563161561566461563c16043c13c16461641566041560c26ea0c267069a6706706ea0f00c269a0c20c26420c25b87775b85b86425b80c27770c20c26460c23246043243246460cf0c26040c20c26480c29781561563156486480c21560c25a057a5a05a269a69a5a257a5a25a069a69a77657a5ff5a96425ff4a460460459e64664659e60460457a6466463135ce5ce5ab1561565ab5ce5ce57a1561565a95b85b886f0c20c27c25b85b85a90c20c20c469a0c46716ea67167169a0f20c46ea0c40c486f0c45d16425d15d186f0dd0c46420c40c46040c43266463263266040d10c46460c40c41560c415c64815c15c15615c0c46480c415c0c20c20c48720c40c40c20c415c77715c0c486f0c45d15a95b95d17765d10c45a90c4⟩,
⟨149,6,[w 7,w 0,w 3,w 2,w 1,w 4,w 1074],hints 0x5ff5ff6536426466046046466426046046a61565ce5ce1561565ce5ce1561563c11641560c25b85b80c20c25b85b80c20c23240cf0c20c21566480c215c5d15d115c15c5d15d115c15c3c716915c15615c15c6090c00c215c6ea69a6ea69a6429a864257a6466046466046481566481566fa0c20c40c4⟩,
⟨149,7,[w 7,w 0,w 197,w 3,w 2,w 1,w 4,w 5],hints 0x64269a6536426046a66a66046426046046a615667f1861561565ce5ce1561563c11641560c26700f00c20c25b85b80c20c23240cf0c20c21566480c284769a31a69a5ff5ff6046466046465ce1565ce1565b80c25b80c215c68218b15c15c5d15d115c15c3c716915c15615c15c6090c00c215c15c5d15d115c6ea69a6ea69a86f64257a6466046466046481566481567770c25a95a90c40c4⟩,
⟨149,7,[w 7,w 0,w 3,w 2,w 1,w 4,w 5,w 1105],hints 0x69a69a5ff6426425ff5ff6f26535ff6046466466046046a66a66045ff6046046a615664864815615667f67f1561565ce1711561563c11641560c26706700c20c26706700c20c25b80db0c20c23240cf0c20c21566480c215c68268215c15c68268215c15c5d117615c15c3c716915c15615c15c6090c00c215c8835a96ea5a48476425ff6425ff6466046466046481566481566fa0c267115c⟩,
⟨149,7,[w 395,w 7,w 0,w 3,w 2,w 1,w 4,w 5],hints 0x5ff69a6f25ff6046a66a66045ff6046046a615667f1861561565ce1711561563c11641560c26700f00c20c25b80db0c20c23240cf0c20c21566480c215c68218b15c15c5d117615c15c3c716915c15615c15c6090c00c215c8475a469a6425ff6425ff6466046466046481566481566fa0c267115c6ea69a6425ff6425ff6466046466046481566481567960c279615c7965a9⟩,
⟨149,7,[w 22,w 7,w 0,w 3,w 2,w 1,w 4,w 5],hints 0x5ff69a6535ff6046a66a66045ff6046046a664869a6f96486425ff6485ff6466046486040c26700f00c20c25b80db0c20c23240cf0c20c298c6480c215c68218b15c15c5d117615c15c3c716915c15415c6481f90c215c6ea69a6ea69a6425ff6425ff6466046466046485ad64874a64a0c21fd15c69a6ea69a6ea5ff6425ff6426046466046461561560c27a70c25ac60915c84b5a9⟩,
⟨149,7,[w 7,w 8,w 0,w 3,w 2,w 1,w 4,w 5],hints 0x5ff69a6535ff6046a66a66045ff6046046a615667f1861561565ce1711561563c11641560c26700f00c20c25b80db0c20c23240cf0c20c215684d0c26096aa6aa6095ff6096096426046096096461541566090c00c26096ea69a6ea69a6425ff6425ff6466046466046481567fc0c25ac0c215c15c6ea69a6ea69a6425ff6425ff64660464660484c1565ad15664a0c20c40c45ac7fc5ac749⟩,
⟨149,7,[w 7,w 133,w 0,w 3,w 2,w 1,w 4,w 5],hints 0x5ff69a6535ff6466ea69a6465ff6465ff6f615667f1861561565ce1711561563c13c11560c26700f00c20c25b80db0c20c23243240c20c21566480c215c68218b15c15c5d117615c15c64616915615c15c6480c00c215c69a6ea69a6ea5ff6425ff6426046043c11563c11563240c23240c23c715c6ea69a6ea69a6425ff6425ff64659e64658464815664815664a0c20c40c47b65a9⟩,
⟨149,6,[w 7,w 0,w 3,w 2,w 1,w 4,w 151],hints 0x5ff6426425ff6046466a66045ff6046046a61566486481561565ce1711561563c11641560c26700f00c20c25b80db0c20c23240cf0c20c21566480c215c6823c715c15c5d117615c15c3b960415c15615c15c6480c00c215c6ea69a6ea69a6425ff6425ff58460482260464815664815664a0c20c40c4⟩,
⟨149,7,[w 7,w 143,w 0,w 3,w 2,w 1,w 4,w 5],hints 0x5ff69a6535ff6046a66a66045ff6046046a615667f1861561565ce1711561563c11641560c26700f00c20c25b80db0c20c23240cf0c20c21566480c215c68218b15c15c5d117615c3b960415c15615c15c6480c00c215c84769a32569a6425ff6425ff6466046481566481568090c25ac0c23c715c6ea69a6ea69a6425ff6425ff58460459e60464815664815664a0c20c40c45ac8095ac75a⟩,
⟨149,7,[w 7,w 26,w 0,w 3,w 2,w 1,w 4,w 5],hints 0x5ff69a6ea5ff6046a66a66045ff6046046a615667f1861561565ce1711561563c11641560c26700f00c20c25b80db0c20c23240cf0c20c21566480c215c68218b15c5c75ff15c15c3c716915c15615c15c6480c00c215c6ea69a6ea69a6425ff6466046466046481566481568160c28700c25d115c6ea69a6ea69a86f5ff5a95ff64660464660464815664815664a0c20c40c486f5a95a9776⟩,
⟨149,7,[w 7,w 0,w 3,w 2,w 1,w 4,w 5,w 158],hints 0x6ea69a6425ff5ff6425ff69a6f25ff6466046046466046a66a66045ff6046046a664815615664815667f1861561565ce1711561563c11641565ac0c20c27960c26700f00c20c25b80db0c20c23240cf0c20c21566480c215c15c69a68218b5ff6425ff64260464660464615664815664866f0c26825ac82a5ac7965a069a5a469a6425ff6425ff64660464660464815664815664a0c2671671⟩,
⟨149,7,[w 149,w 7,w 0,w 3,w 2,w 1,w 4,w 5],hints 0x5ff6f26535ff6046a66a66045ff6046046a615667f67f1561565ce1711561563c11641560c26706700c20c25b80db0c20c23240cf0c20c21566480c26776826ea5ff6425ff64260464660464615664815664866f0c26826ea8256ea5a06425ff6425ff64660464660464815664815664a0c267167169a69a5ff6425ff6426046466046461566481566480c26700c267015c15c8835a9⟩,
⟨149,7,[w 7,w 0,w 6,w 3,w 2,w 1,w 4,w 5],hints 0x5ff69a6535ff6046a66a66045ff6046046a615667f1861561565ce1711561563c11641560c26700f00c20c25b80db0c20c23240cf0c20c215684d6ea69a6ea69a6425ff6425ff6466046466046481567fc0c215c68218b15c15c5d117615c15c3c716915c15615c15c6090c00c215c15c5ac7fc15c6ea69a6ea69a6425ff6425ff64660464660474b15674a1567490c25ac7fc5ac7490c40c4⟩,
⟨149,6,[w 7,w 0,w 10,w 9,w 1,w 4,w 5],hints 0x5ff69a6ea5ff6046a66a66045ff6046046a60c26702240c20c25b820f0c20c23242020c264869a6f96486425ff6466046486045ce0c20c76666720c70c75b15d10c70c731c3290c70c20c00c26090c75d15ba0c764a69a6fa64a3145ff64a5ff64660464a60489e0c264864a64a8c40c40c4⟩,
⟨149,7,[w 7,w 0,w 2,w 9,w 1,w 4,w 5],hints 0x5ff6ea5ff6f269a69a6f26ea6535ff69a5ff60469a6046a66ea6a66a669a6a66046ea6046a65ff5ff6046f26046045ff6046a66f26a60c26ea0c267069a6706706ea0f00c269a0c20c26420c25b85ff5b85b86420db0c25ff0c20c26460c23246043243246460cf0c26040c26486ea6486f969a69a6f96ea6f964869a6488d56426426485ff5ff64864264832e5ff5ff6f96466466486046046486466486f960460484d7fc1566480c20c215c69a15c6826ea68268269a22915c6ea15c15c5ff15c5d16425d15d15ff21415c64215c15c60415c3c76463c73c760420715c64615c6090c20c215c7a70c015c0c20c260984b60960984d60915c64815c15c8c90c76096480c764a6ea64a6fa69a69a6fa6ea6fa64a69a64a31564264264a5ff5ff64a64264a30e5ff5ff6fa64664664a60460464a64664a6fa60460474b84b84b64a0c20c274b64864864a8c964a64a64864a84d84d84d7a77a70c464a15c0c4⟩,
⟨149,7,[w 7,w 0,w 3,w 2,w 9,w 1,w 4,w 5],hints 0x5ff69a6535ff6046a66a66045ff6046046a66ea69a6ea69a6425ff6425ff64660464660464869a6f96486425ff6485ff6466046486041561566ea69a6ea69a6425ff6425ff6466046466040c20c264884d84d15c68218b15c15c5d117615c15c3c716915c60915c15c60960915c15c6091f97a715c6ea69a6ea69a6425ff6425ff64660464660484b5a96487a864884d64a64a0c40c4⟩,
⟨149,6,[w 7,w 0,w 3,w 2,w 1,w 4,w 150],hints 0x5ff6426425ff6046466a66045ff6046046a61566486481561565ce1711561563c11641560c23240f00c20c25b80db0c20c26040cf0c20c21566480c215c68218b15c15c5d117615c15c3c716915c15615c15c6090c00c215c6ea69a6ea69a6425ff6425ff57e6047dd6046481566481566fa0c20c40c4⟩,
⟨149,7,[w 7,w 0,w 138,w 3,w 2,w 1,w 4,w 5],hints 0x5ff69a6535ff6046a66a66045ff6046046a615667f1861561565ce1711561563c11641560c26700f00c20c25b80db0c20c26040cf0c21566480c284769a33469a6425ff6425ff6466046481566481563240c215c68218b15c15c5d117615c15c3c716915c15615c15c6090c00c215c15c5ac80915c6ea69a6ea69a6425ff6425ff57e60459e6046481566481566fa0c25ac8095ac75a0c40c4⟩,
⟨149,7,[w 153,w 7,w 0,w 3,w 2,w 1,w 4,w 5],hints 0x5ff69a6535ff6466ea69a6465ff6465ff6f615667f1861561565ce1711561563c13c11560c26700f00c20c25b80db0c23176460c20c21566480c215c68218b15c15c5d117615c15c3c73c715c15615c15c6090c00c215c6ea69a6ea69a6425ff6425ff64659e64657e6481566481566fa0c20c40c469a6ea69a6ea5ff6425ff6426046043c11563c11563240c23c715c3c715c7b65a9⟩,
⟨149,7,[w 7,w 0,w 11,w 3,w 2,w 1,w 4,w 5],hints 0x5ff69a6ea5ff6046a66a66045ff6046046a615667f1861561565ce1711561563c11641560c26700f00c20c25ff0db0c23240cf0c20c21566480c26ea69a6ea69a6425ff6466046466046481566481565b80c215c68218b15c15c5d117615c15c3c716915c15615c15c6090c00c215c15c77681615c6ea69a6ea69a7775ff7765ff6466046466046481566481567770c25a95a97767760c40c4⟩,
⟨149,7,[w 7,w 0,w 3,w 2,w 1,w 4,w 5,w 157],hints 0x69a69a5ff6426425ff5ff6f26535ff6046466466046046a66a66045ff6046046a615664864815615667f67f1561565ce1711561563c11641560c20c26ea6700f06425ff6425ff64660464660464815664815615c68268215c15c68268215c15c5d117615c15c3c716915c15615c15c60966f67015c8835a96ea7d36ea5a06425ff6425ff6466046466046481566481566fa6700c40c4⟩,
⟨149,7,[w 148,w 7,w 0,w 3,w 2,w 1,w 4,w 5],hints 0x5ff69a6f25ff6046a66a66045ff6046046a615667f1861561565ce1711561563c116415666467069a6425ff6425ff64660464660464815664815615c68218b15c15c5d117615c15c3c716915c15615c15c60966f67015c5a069a5a569a6425ff6425ff6466046466046481566481566fa6700c40c46ea69a6425ff6425ff6466046466046481566481560c20c25ac15c79615c7965ac5ac82a⟩,
⟨149,6,[w 0,w 3,w 2,w 899,w 1,w 4,w 5],hints 0x5ff69a6535ff6046a66a66045ff6046046a66ea69a6ea69a6425ff6425ff64660464660415667f1861561565ce1711561566041641561563c16481560c26700f00c20c25b80db0c20c23240cf0c20c264a64a0c20c215664a0c215c68218b15c15c5d117615c15c3c73c715c15c3c70c40c415615c15c6090c20c00c215c⟩,
⟨149,6,[w 371,w 7,w 0,w 2,w 1,w 4,w 5],hints 0x5ff69a6535ff6046a66a66045ff6046046a615667f1861561565ce1711561563c116415615c68218b15c15c5d117615c15c3c716915c15615c15c60964a69a6ea64a6425ff64a5ff64560464a60464715664a1560c40c40c26700f00c20c25b80db0c20c23240cf0c20c21566480c20c00c20c215c0c264a5ac0c2⟩,
⟨149,6,[w 7,w 0,w 3,w 2,w 1,w 4,w 154],hints 0x5ff6426425ff6046466a66045ff6046046a61563c11861561565ce1711561566041641560c26700f00c20c25b80db0c20c23240cf0c20c21566f90c215c3c73c715c15c5d117615c15c3c73c715c15615c15c6090c00c215c6ea69a6ea69a6425ff6425ff57e6047e96046f91566f915664a0c20c40c4⟩,
⟨149,7,[w 7,w 0,w 3,w 134,w 2,w 1,w 4,w 5],hints 0x5ff69a6535ff6046a66a66045ff6046046a615667f1861561565ce17115615660416484769a34069a6425ff6425ff6466043c11560c26700f00c20c25b80db0c20c23240cf0c20c21566f90c20c233e84d0c215c68218b15c15c5d117615c15c3c73c715c15615c15c60915c3c73c715c0c00c215c6ea69a6ea69a6425ff6425ff57e60459e6046f91566f915657e4a633d57e64a0c20c40c4⟩,
⟨149,6,[w 593,w 0,w 3,w 2,w 1,w 4,w 5],hints 0x5ff69a6535ff6466ea69a6465ff6465ff6f615667f1861561565ce1711561563b56481560c26700f00c20c25b80db0c20c23243240c20c21566480c215c68218b15c15c5d117615c15c32632615c15615c15c3260c20c00c215c69a7c569a5a05ff9a25ff8c36046046469646481563c11563240c23240c232615c0c40c4⟩,
⟨149,7,[w 156,w 7,w 0,w 3,w 2,w 1,w 4,w 5],hints 0x5ff69a6535ff6466ea69a6465ff6465ff6f615667f1861561565ce1711563b56461560c26700f00c20c25b80db0c20c23243240c20c21566f90c215c68218b15c15c5d117615c15c3c716915c15615c15c6090c00c215c6ea69a6ea69a6425ff6425ff64659e64657e6f91566f915664a0c20c40c469a6ea69a6ea5ff6425ff6426046043c11563240c23240c260915c60915c74a8683435ad⟩,
⟨149,6,[w 0,w 3,w 2,w 571,w 1,w 4,w 5],hints 0x5ff69a6535ff6046a66a66045ff6046046a66ea69a6ea69a6425ff6425ff64660464660415667f1861561565ff1711561563c11641561565ce6481560c26700f00c20c25b80db0c20c23240cf0c20c264a64a0c20c215664a0c215c68218b15c15c5d15d115c15c3c716915c15c5d10c40c415615c15c6090c20c00c215c⟩,
⟨149,6,[w 163,w 7,w 0,w 2,w 1,w 4,w 5],hints 0x5ff69a6ea5ff6046a66a66045ff6046046a615667f1861561565ce1711561563c116415615c68218b15c15c5d117615c15c3c716915c15615c15c60964a69a6fa64a6415ff64a5ff64660464a60464715664a1560c40c40c26700f00c20c25b80db0c20c23240cf0c20c21566480c20c00c20c215c0c264a5a90c2⟩
]
def nb23 : Array Node := #[
⟨149,7,[w 7,w 0,w 3,w 10,w 2,w 1,w 4,w 5],hints 0x5ff69a6ea5ff6046a66a66045ff6046046a615667f1861561565ff1711563c11641566ea69a6ea69a6425ff6466046466045ce1560c26700f00c20c25b80db0c20c23240cf0c20c215632e0c20c23468700c215c68218b15c15c5d15d115c15c3c716915c15615c15c60915c5d15d115c0c00c215c6ea69a6ea69a3165ff7805ff64660464660430415678415657a57c3452f164a0c20c40c4⟩,
⟨149,6,[w 0,w 1102,w 3,w 2,w 1,w 4,w 5],hints 0x5ff6f26535ff6046a66a66045ff6046046a664867f1866486425ff6485ff6466046486040c26706700c20c25b80db0c20c23240cf0c20c26476480c269a69a9326ea8c35ff92e5ff6a66046a660415615667f6486700c264a0c20c46820f20c40c45b90dd0c40c43260d10c40c415c15c0c40c20c40c415c0c415c15c0c4⟩,
⟨149,7,[w 7,w 0,w 3,w 2,w 1,w 4,w 5,w 155],hints 0x69a69a5ff6426425ff5ff6f26535ff6046466466046046a66a66045ff6046046a61561566ea67f1866425ff6425ff6466046466040c26706700c20c26706700c20c25b80db0c20c23240cf0c20c267f6f90c260915c15c60915c68218b15c15c5d117615c15c3c716915c60915c15c6090c00c215c3495ad7e774a6ea7e16ea5a06425ff6425ff6466046466046f967f6f967f64a0c20c40c4⟩,
⟨149,6,[w 603,w 0,w 3,w 2,w 1,w 4,w 5],hints 0x5ff69a6535ff6046a66a66045ff6046046a664867f67f6486425ff6485ff6466046486040c26700f00c20c25b80db0c20c23240cf0c20c264a64a0c215c68268215c15c5d117615c15c3c716915c1f615c15c6090c20c00c215c6ea69a6ea69a6425ff6425ff64660464660415615664867f64a0c264a0c215c6090c40c4⟩,
⟨149,6,[w 7,w 0,w 409,w 2,w 1,w 4,w 5],hints 0x5ff69a6f25ff6046a66a66045ff6046046a615667f2241561565ce20f1561563c12021560c26700f00c20c25b80db0c20c23240cf0c20c21566480c215c68222915c15c5d121415c15c3c720715c15615c15c6090c20c00c215c64a69a65964a6425ff64a5ff64660464a60464715664a15664a0c25ac0c20c40c4⟩,
⟨149,7,[w 147,w 7,w 0,w 3,w 2,w 1,w 4,w 5],hints 0x5ff69a6f25ff6046a66a66045ff6046046a667667f69a6425ff6425ff6466046466040c26700f00c20c25b80db0c20c23240cf0c20c267f6f90c215c68268215c15c5d117615c15c3c716915c60915c15c6090c00c215c5a069a4a469a6425ff6425ff6466046466046f967f6f967f64a0c20c40c46ea69a6425ff6425ff64660464660415615634e0c284d0c215c60915c6094a65a734c5a4⟩,
⟨149,6,[w 0,w 3,w 2,w 1,w 566,w 4,w 5],hints 0x64269a6536426ea69a6ea69a5ff5ff6428bd6466a66a66466426466466a66046046466a615667f1861561565ce1711561566486481561563c11641560c26700f00c20c25b80db0c20c264a64a0c20c23240cf0c20c215664a0c215c68218b15c15c5d117615c15c6090c40c415c3c716915c15615c15c6090c20c00c215c⟩,
⟨149,6,[w 298,w 7,w 0,w 2,w 1,w 4,w 5],hints 0x5ff69a6f25ff6046a66a66045ff6046046a615667f1861561565ce1711561563c116415615c68218b15c15c5d117615c15c3c716915c15615c15c60964a69a6ea64a6415ff64a5ff64560464a60464815664a1560c40c40c26700f00c20c25b80db0c20c23240cf0c20c21566f90c20c00c20c215c0c264a5a90c2⟩,
⟨149,6,[w 7,w 0,w 3,w 2,w 1,w 4,w 32],hints 0x5ff5ff65369a6046046a66ea60d60d6536a61566486481561565ce1711561563c11641560c26700f00c20c25b80db0c20c23240cf0c20c21566480c215c60960915c15c5d117615c15c3c716915c15615c15c6090c00c215c6ea69a6ea69a6537ed65330f4a46a67ec6a664815664815664a0c20c40c4⟩,
⟨149,7,[w 7,w 0,w 3,w 2,w 28,w 1,w 4,w 5],hints 0x6ea69a6f269a69a6a66a66ea6a66f26af84769a35469a5ff5ff60460415667f1861561565ce1711561563c11641561566486481560c26700f00c20c25b80db0c20c23240cf0c20c23528700c20c21566480c215c68218b15c15c5d117615c15c3c716915c15c60960915c15615c15c6090c00c215c6ea69a6ea69a6f278b6f23104a46a659e6a657a4ac35157e64815664815664a0c20c40c4⟩,
⟨149,8,[w 7,w 0,w 3,w 2,w 1,w 4,w 5],hints 0x8465ff6ea5ff83f6f269a69a8466f26ea6538475ff69a5ff84560469a60483e6a66ea6a68456a669a6a68476046ea6048456a65ff5ff8466046f26048456045ff6043556a66f26a68471566ea15634f67f69a67f34b67f6ea18684715669a15684a15664215684a5ce5ff5ce8465ce6421713471565ff1563441566461568453c16043c18453c16461643411566041568470c26ea0c233b67069a67033a6706ea0f08470c269a0c28700c26420c28705b85ff5b88465b86420db3380c25ff0c23370c26460c28453246043248453246460cf3350c26040c284d0c26480c284d84d15615633233064864832d0c21560c284715c69a15c32b6826ea68232a68269a18b84715c6ea15c32815c5ff15c8465d16425d17765d15ff17677615c64215c32715c60415c8453c76463c78453c760416932315c64615c32160915615632015c64815c74a15c15615c74a6096486095ac5ac5ac0c05ac5ac0c20c25ac15c5ac15c8475a06ea6ea31e5a469a69a31d4a46ea6ea8475a069a69a31b3186426427765a95ff5ff8465a96426423123115ff5ff30c4a464664684559e60460484559e64664630b4a460460430930564864874a5ad1561562f55ad6486482f42f31561565ac5ac5ac64a7765a90c20c25ac5ac5ac0c47765a915c0c4⟩,
⟨149,6,[w 0,w 3,w 544,w 127,w 2,w 4,w 5],hints 0x5ff69a6535ff64869a6f96486425ff6485ff69a4a469a4c45ff4a45ff4b46489641561566046a66a66045ff6046046a660464664860490a6040c26700f00c20c25b80db0c20c21f46480c26fa0c20c23240cf0c20c46710f20c40c45b90dd0c40c415c15c0c415c0c40c415c0c43260d10c40c20c40c415c⟩,
⟨149,5,[w 529,w 248,w 0,w 3,w 2,w 5],hints 0x64869a6f96480c26700f00c20c21f464a0c20c467160c0c40c415c15c0c40c20c40c415c6046a66a66046046483cf3cf0c20cf0c23240c415c0c415c5ff65369a5ff5ff6481641640c20db0c25b80c415c0c415c5ff6046a6604⟩,
⟨149,5,[w 266,w 248,w 0,w 3,w 2,w 4],hints 0x6425ff6485ff0c25b80db0c20c21f46480c20c45b90dd0c40c415c15c0c40c20c40c415c6a66046045ff6046486466040c20cf0c23240c415c0c415c5ff6535ff69a6486f91641640c264a0c26700c415c0c415c6046a66046a6⟩,
⟨149,6,[w 248,w 0,w 3,w 127,w 2,w 4,w 5],hints 0x5ff69a6535ff64869a6f96486425ff6485ff69a35b69a5785ff35a5ff4ac64890a1641640c26700f00c20c25b80db0c20c21f46480c264a0c20c46710f20c40c45b90dd0c40c415c15c0c415c0c40c415c0c20c40c415c6046a66a66046a66046045ff6046486466049646040c20cf0c23240c415c0c415c⟩,
⟨149,6,[w 0,w 3,w 842,w 127,w 2,w 1,w 5],hints 0x6046a66a660464869a6f964864660464860469a4b469a4ac6044ac6044b46489951561565ff69a6535ff6045ff6046a65ff6426485ff9165ff0c26700f00c20c23240cf0c20c21f46480c299f0c20c25b80db0c20c46710f20c40c43260d10c40c415c15c0c415c0c40c415c0c45b90dd0c40c20c40c415c⟩,
⟨149,6,[w 529,w 0,w 3,w 127,w 2,w 1,w 5],hints 0x6046a66a660464869a6f964864660464860469a81769a58260435a6044a464899d1711710c26700f00c20c23240cf0c20c21f46480c264a0c20c46710f20c40c43260d10c40c415c15c0c415c0c40c415c0c20c40c415c5ff65369a5ff6a66045ff6045ff6486425ff7765ff0c20db0c25b80c415c0c415c⟩,
⟨149,6,[w 0,w 3,w 1119,w 127,w 2,w 1,w 4],hints 0x5ff6046046a66425ff6485ff6466046486045ff5825ff4ac6045786044c464898615615669a5ff6535ff6a66046a660469a6486f964893269a0c25b80db0c20c23240cf0c20c21f46480c264a0c20c26700f00c20c45b90dd0c40c43260d10c40c415c15c0c415c0c40c415c0c46710f20c40c20c40c415c⟩,
⟨149,6,[w 266,w 0,w 3,w 127,w 2,w 1,w 4],hints 0x5ff6046046a66425ff6485ff6466046486045ff8175ff4b460435b6044a46489326481860c25b80db0c20c23240cf0c20c21f46480c26fa0c20c45b90dd0c40c43260d10c40c415c15c0c415c0c40c415c0c20c40c415c5ff6535ff69a6046a66046a66486f964869a98669a0c20f00c26700c415c0c415c⟩,
⟨149,6,[w 0,w 3,w 127,w 10,w 1,w 4,w 5],hints 0x5ff69a6ea5ff6046a66a66045ff6046046a664869a6f96486425ff64660464860415618667f1561561715ff1561561643c11561569955ce1560c26702240c20c25b820f0c20c23242020c20c25ee6480c264a0c20c46711840c40c45b916f0c40c43261620c40c45d15d10c415c0c40c415c0c20c40c415c⟩,
⟨149,7,[w 0,w 3,w 127,w 2,w 1,w 4,w 5],hints 0x5ff6ea5ff6f269a69a6f26ea6535ff69a5ff60469a6046a66ea6a66a669a6a66046ea6046a65ff5ff6046f26046045ff6046a66f26a66486ea6486f969a69a6f96ea6f964869a6488fb6426426485ff5ff6486426483625ff5ff6f96466466486046046486466486f96046045a069a69a5a63615a65a669a69a5a03605a086f5ff5ff59f35f59f59f5ff5ff77635e77658460460459e35d59e59e6046044a43584a48486486485ac84b5ac5ac6481567487a91560c26ea0c267069a6706706ea0f00c269a0c20c26420c25b85ff5b85b86420db0c25ff0c20c26460c23246043243246460cf0c26040c20c26480c27a97a91f47a96486480c27a90c22b37a764a0c25a90c20c469a0c46716ea67167169a0f20c46ea0c40c45ff0c45b96425b95b95ff0dd0c46420c40c46040c43266463263266040d10c46460c40c484c0c415c64815c15c84c15c0c46480c415c77615c0c484b0c40c486f0c415c7a715c15c0c20c20c484b0c40c40c20c415c84b15c⟩,
⟨149,6,[w 22,w 0,w 3,w 544,w 2,w 4,w 5],hints 0x5ff69a6535ff64869a6f96486425ff6485ff6046a66a66045ff6046046a66046466486040c26700f00c20c25b80db0c20c26fa6480c20c23240cf0c215c6823eb15c15c5d13d415c15415c64815c46120a15c0c21fd0c215c69a6ea69a6ea5ff6425ff6421561566046466046460c26fa0c26fa0c40c4⟩,
⟨149,6,[w 266,w 22,w 0,w 3,w 2,w 1,w 4],hints 0x5ff6046046a66425ff6485ff6466046486040c25b80db0c20c23240cf0c20c26fa6480c215c5d117615c15c3c716915c15415c6480c21fd0c215c5ff6425ff6426046466046461866480c26fa0c26fa0c40c45ff6535ff69a6046a66046a66486f964869a0c264a0c26701fd15c1fd15c6ea69a69a6ea⟩,
⟨149,7,[w 22,w 0,w 3,w 127,w 2,w 1,w 4,w 5],hints 0x5ff69a6535ff6046a66a66045ff6046046a664869a6f96486425ff6485ff64660464860469a36569a8075ff8065ff7fa6048056043646487a764874a0c26700f00c20c25b80db0c20c23240cf0c20c28cf6480c264a0c215c68218b15c15c5d117615c15c3c716915c15415c64815c1fd1fd15c0c21fd0c215c69a6ea69a6ea5ff6425ff64260464660464684c6485ac5a90c22b384b0c40c4⟩,
⟨149,7,[w 85,w 22,w 0,w 3,w 2,w 1,w 4,w 5],hints 0x5ff69a6535ff6046a66a66045ff6046046a664869a6f96486425ff6485ff64660464860464a69a6fa64a6425ff64a5ff64660464a60464864a64a7fe15c68218b15c15c5d117615c15c3c716915c15415c64815c1fd15f15c69a6ea69a6ea5ff6425ff6426046466046467a86487a72b364a0c40c469a6ea69a6ea5ff6425ff6426046466046467fd6480c20c27fd15c5ac5a9⟩,
⟨149,7,[w 22,w 0,w 726,w 3,w 2,w 1,w 4,w 5],hints 0x5ff69a6535ff6046a66a66045ff6046046a664869a6f96486425ff6485ff6466046486040c26700f00c20c25b80db0c20c23240cf0c20c27fe6480c26ea69a6ea69a6425ff6425ff6466046466046485ad64874a64a0c215c68218b15c15c5d117615c15c3c716915c15415c6480c21fd0c215c15c1fd1fd15c69a6ea69a6ea5ff6425ff6426046466046461561567a70c25ac84b5a960915c⟩,
⟨149,7,[w 35,w 22,w 0,w 3,w 2,w 1,w 4,w 5],hints 0x5ff69a6535ff6466ea69a6465ff6465ff6f664869a6f96486425ff6485ff6466486486f90c26700f00c20c25b80db0c20c23243240c20c264a64a0c215c68218b15c15c5d117615c15c3c716915c15415c6480c21fd0c215c69a6ea69a6ea5ff6425ff6425846468051561560c264a0c264a0c40c469a6ea69a6ea5ff6425ff6426046047bd6483240c23240c27bd15c7bd5a9⟩,
⟨149,6,[w 22,w 0,w 3,w 2,w 1,w 4,w 655],hints 0x5ff6426425ff6046466a66045ff6046046a66ea64864869a6425ff6485ff6556046486040c264a64a0c20c25b80db0c20c23240cf0c20c264a64a0c215c3c73c715c15c5d117615c15c3c73c715c15415c6480c21fd0c215c69a6ea69a6ea5ff6425ff6426049a66045841561560c264a0c264a0c40c4⟩,
⟨149,7,[w 22,w 0,w 3,w 2,w 1021,w 1,w 4,w 5],hints 0x5ff69a6535ff6046a66a66045ff6046046a680769a36c69a6425ff6425ff64660464869a6f96486425ff6485ff6f96046486046f96486486f90c26700f00c20c25b80db0c20c23240cf0c20c264a64a0c20c264a64a0c215c68218b15c15c5d117615c15c3c73c715c15c3c73c715c15415c6480c21fd0c215c69a6ea69a6ea5ff6425ff6428056045848105a91561560c264a0c264a0c40c4⟩,
⟨149,7,[w 22,w 0,w 3,w 2,w 770,w 1,w 4,w 5],hints 0x5ff69a6ea5ff6046a66a66045ff6046046a66ea69a6ea69a6425ff64660464660464869a6f96488155ff6485ff6466046486048156486488150c26700f00c20c25b80db0c20c23240cf0c20c264a64a0c20c264a64a0c215c68218b15c15c5d15d115c15c3c716915c15c5d15d115c15415c6480c21fd0c215c69a6ea69a6ea7c75ff5a96046466046468195a91561560c264a0c264a0c40c4⟩,
⟨149,7,[w 22,w 0,w 3,w 2,w 1,w 4,w 5,w 650],hints 0x6ea69a6425ff5ff6425ff69a6f25ff6466046046466046a66a66045ff6046046a66486f96f964864869a6f96486425ff6485ff64660464860464a0c20c264a0c26700f00c20c25b80db0c20c23240cf0c20c264a64a0c215c68268215c15c68268215c15c5d117615c15c3c716915c15415c6480c21fd0c215c79b5a969a5a38075ff6425ff64260464660464667f6480c264a0c264a67115c⟩,
⟨149,7,[w 1166,w 22,w 0,w 3,w 2,w 1,w 4,w 5],hints 0x5ff6f26535ff6046a66a66045ff6046046a66486f96f96486425ff6485ff6466046486040c26706700c20c25b80db0c20c23240cf0c20c264a64a0c215c68218b15c15c5d117615c15c3c716915c15415c6480c21fd0c215c8075a36ea5ff6425ff64260464660464667f6480c264a0c264a67115c69a69a5ff6425ff6426046466046468886480c264a0c264a88815c8885a9⟩
]
def nb24 : Array Node := #[
⟨149,7,[w 22,w 133,w 0,w 3,w 2,w 1,w 4,w 5],hints 0x5ff69a6535ff6466ea69a6465ff6465ff6f664869a6f96486425ff6485ff6466486486f90c26700f00c20c25b80db0c20c23243240c20c264a64a0c215c68218b15c15c5d117615c15c64616915415c6480c21fd0c215c69a6ea69a6ea5ff6425ff6426046045ad6487bd6483240c23240c23c715c69a6ea69a6ea5ff6425ff64258464659e6461561560c264a0c264a0c40c45ad7bd5ad868⟩,
⟨149,6,[w 22,w 0,w 3,w 2,w 1,w 4,w 151],hints 0x5ff6426425ff6046466a66045ff6046046a66ea64864869a6425ff6485ff6556046486040c264a64a0c20c25b80db0c20c23240cf0c20c264a64a0c215c6823c715c15c5d117615c15c3b960415c15415c6480c21fd0c215c69a6ea69a6ea5ff6425ff6426048226045841561560c264a0c264a0c40c4⟩,
⟨149,7,[w 22,w 143,w 0,w 3,w 2,w 1,w 4,w 5],hints 0x5ff69a6535ff6046a66a66045ff6046046a664869a6f96486425ff6485ff6f96046486040c26700f00c20c25b80db0c20c23240cf0c20c264a64a0c215c68218b15c15c5d117615c3b960415c15415c6480c21fd0c215c80769a37269a6425ff6425ff6466046486f96486f964a0c264a0c23c715c69a6ea69a6ea5ff6425ff64260459e6045841561560c264a0c264a0c40c48105a9⟩,
⟨149,7,[w 22,w 26,w 0,w 3,w 2,w 1,w 4,w 5],hints 0x5ff69a6ea5ff6046a66a66045ff6046046a664869a6f964898f5ff6485ff6466046486040c26700f00c20c25b80db0c20c23240cf0c20c264a64a0c215c68218b15c5c75ff15c15c3c716915c15415c6480c21fd0c215c6ea69a6ea69a6425ff64660464660464881564878464a0c264a0c25d115c69a6ea69a6ea5ff7c75ff5a96046466046461561560c264a0c264a0c40c48195a9⟩,
⟨149,7,[w 22,w 0,w 3,w 2,w 1,w 4,w 5,w 158],hints 0x6ea69a6425ff5ff6425ff69a6f25ff6466046046466046a66a66045ff6046046a66486f96f964864869a6f96486425ff6485ff64660464860464a0c20c264a0c26700f00c20c25b80db0c20c23240cf0c20c264a64a0c215c15c69a68218b5ff6425ff64260464660464667e6826480c264a0c264a79b5a969a5a369a5a05ff6425ff6426046466046461561560c264a0c264a671671⟩,
⟨149,7,[w 149,w 22,w 0,w 3,w 2,w 1,w 4,w 5],hints 0x5ff6f26535ff6046a66a66045ff6046046a66486f96f96486425ff6485ff6466046486040c26706700c20c25b80db0c20c23240cf0c20c264a64a0c26776826ea5ff6425ff64260464660464667e6826480c264a0c264a5a06ea5a36ea5ff6425ff6426046466046461561560c264a0c264a67167169a69a5ff6425ff6426046466046465ad6488886480c264a0c264a15c15c8885ad5ad7e7⟩,
⟨149,6,[w 22,w 0,w 27,w 3,w 1,w 4,w 5],hints 0x5ff69a6ea5ff6046a66a66045ff6046046a60c26700f00c20c25b80db0c20c23240cf0c264869a6f96486425ff64660464860464a0c215c68218415c15c5d116f15c15c3c716215c0c21fd0c215c15c5f15f115c15618667f1561561715ce1561561643c11560c289a0c215694f1560c40c4⟩,
⟨149,6,[w 22,w 175,w 0,w 3,w 1,w 4,w 5],hints 0x64269a6516426046a66a66046426046046a60c26700f00c20c25b85b80c20c23240cf0c215c68218415c15c5d15d115c15c3c716215c0c21fd0c215c64869a6f96485ff5ff6046486046465b80c25b80c25d115c5d115c15618667f1561565ce5ce1561561643c11560c29920c21560c40c41565ce5ce156⟩,
⟨149,7,[w 22,w 0,w 6,w 3,w 1,w 4,w 5],hints 0x5ff6ea5ff6f269a69a6f26ea6535ff69a5ff60469a6046a66ea6a66a669a6a66046ea6046a65ff5ff6046f26046045ff6046a66f26a60c26ea0c267069a6706706ea0f00c269a0c20c26420c25b85ff5b85b86420db0c25ff0c20c26460c23246043243246460cf0c26040c26486ea6486f969a69a6f96ea6f964869a6483786426426485ff5ff6486426483775ff5ff6f96466466486046046486466486f96046047fd7fe64a6480c20c215c69a15c6826ea68268269a18415c6ea15c15c5ff15c5d16425d15d15ff16f15c64215c15c60415c3c76463c73c760416215c64615c15c0c20c21fd7fe1fd1fd0c20c215c88c15c15c74a15c1fd6481fd1fd84c1fd15c64815c15669a15667f6ea18667f69a67f1566ea1561565ff1565ce6421715ce5ff5ce1566421561566041563c16461643c16043c11566461561560c20c27fe7fe7fe7a90c20c215688c1567a984c84c15664815674a74a0c415615c0c4⟩,
⟨149,7,[w 22,w 0,w 6,w 3,w 2,w 1,w 4,w 5],hints 0x5ff69a6535ff6046a66a66045ff6046046a66ea69a6ea69a6425ff6425ff6466046466040c26700f00c20c25b80db0c20c23240cf0c20c27fe7fe6ea69a6ea69a6425ff6425ff64660464660464864864a0c215c68218b15c15c5d117615c15c3c716915c15415c74a0c21fd0c215c15c1fd1fd15c69a6ea69a6ea5ff6425ff6426046466046461561560c27fe0c274984c5a90c40c4⟩,
⟨149,7,[w 22,w 0,w 3,w 2,w 9,w 1,w 4,w 5],hints 0x5ff69a6535ff6046a66a66045ff6046046a66ea69a6ea69a6425ff6425ff64660464660464869a6f96486425ff6485ff6466046486047fd64864a69a6fa64a6425ff64a5ff64660464a6040c20c264864a7fe15c68218b15c15c5d117615c15c3c716915c7a715c15c7fd1f615c64815c1fd15f15c69a6ea69a6ea5ff6425ff6426046466046467a77a75ac5ac7a86487a764a7a964a0c40c4⟩,
⟨149,6,[w 0,w 3,w 681,w 2,w 1,w 4,w 5],hints 0x5ff69a6535ff6046a66a66045ff6046046a664869a6f96486425ff6485ff6f960464860469a6ea69a6ea5ff6f25ff6f26046466049646486f91561560c26700f00c20c25b80db0c20c23240cf0c20c245a6480c264a0c20c26fa15c68218b15c15c5d117615c15c3260d115c15415c15c3260c40c432615c0c21fd0c215c⟩,
⟨149,6,[w 22,w 0,w 3,w 2,w 1,w 4,w 150],hints 0x5ff6426425ff6046466a66045ff6046046a66ea64864869a6425ff6485ff6556046486040c23240f00c20c25b80db0c20c26040cf0c20c26fa6480c215c46146115c15c5d117615c15c3c716915c15415c6480c21fd0c215c69a6ea69a6ea5ff6425ff6426047dd6044a41561560c26fa0c26fa0c40c4⟩,
⟨149,7,[w 22,w 0,w 138,w 3,w 2,w 1,w 4,w 5],hints 0x5ff69a6535ff6046a66a66045ff6046046a664869a6f96486425ff6485ff6f96046486040c26700f00c20c25b80db0c20c26040cf0c26fa6480c280769a37e69a6425ff6425ff6466046486f96486f93240c215c68218b15c15c5d117615c15c3c716915c15415c6480c21fd0c215c15c46146115c69a6ea69a6ea5ff6425ff64260459e6044a41561560c26fa0c26fa75a7a737d5ac0c40c4⟩,
⟨149,6,[w 680,w 0,w 3,w 2,w 1,w 4,w 5],hints 0x5ff69a6535ff6046a66a66045ff6046046a63c169a6f93c13c15ff6483c13b53c13c16040c26700f00c20c25b80db0c20c23240cf0c20c23c16480c215c68218b15c15c5d117615c15c3c73c715c15415c15c6090c21fd0c215c69a6ea69a6ea5ff6425ff6426046466046463c16481561560c26fa0c264a0c40c43c715c⟩,
⟨149,6,[w 22,w 0,w 3,w 514,w 1,w 4,w 5],hints 0x5ff69a6535ff6466ea69a6465ff6465ff6f66486f969a6485ff6485ff8986046046486f90c26700f00c20c25b80db0c20c231764a0c20c264a3240c215c68218b15c15c5d117615c15c3c716215c15415c15c6480c21fd0c215c3c16ea69a3c13c16425ff3c11641643c16465ac3c11561560c264a0c23c10c40c4⟩,
⟨149,7,[w 22,w 153,w 0,w 3,w 2,w 1,w 4,w 5],hints 0x5ff69a6535ff6466ea69a6465ff6465ff6f664869a6f96486425ff6485ff6466486486f90c26700f00c20c25b80db0c23176460c20c26fa6480c215c68218b15c15c5d117615c15c3c73c715c15415c6480c21fd0c215c69a6ea69a6ea5ff6425ff6426046047fe6483816483240c23c715c3c715c69a6ea69a6ea5ff6425ff6424a464659e6461561560c26fa0c26fa0c40c458457e3804a4⟩,
⟨149,6,[w 0,w 3,w 679,w 2,w 1,w 4,w 5],hints 0x5ff69a6ea5ff6046a66a66045ff6046046a664869a6f96488505ff6485ff64660464860469a81769a5a05ff6425ff77660459e6045846488ff1561560c26700f00c20c25b80db0c20c23240cf0c20c25ee6480c264a0c20c294415c68218b15c15c5b90dd15c15c3c716915c15415c15c5b90c40c45b915c0c21fd0c215c⟩,
⟨149,7,[w 22,w 0,w 11,w 3,w 2,w 1,w 4,w 5],hints 0x5ff69a6ea5ff6046a66a66045ff6046046a664869a6f964889c5ff6485ff6466046486040c26700f00c20c25ff0db0c23240cf0c20c289a6480c26ea69a6ea69a6425ff6466046466046488156483775b80c215c68218b15c15c5d117615c15c3c716915c15415c6480c21fd0c215c15c5f15f115c69a6ea69a6ea5ff59f5ff7766046466046461561560c22b40c27797767c73835a90c40c4⟩,
⟨149,6,[w 0,w 3,w 2,w 670,w 1,w 4,w 5],hints 0x5ff69a6535ff6046a66a66045ff6046046a66ea69a6ea69a6425ff6425ff64660464660415669a1861561565ce1711561563c11641561566486481560c26700f00c20c25b80db0c20c23240cf0c20c264a6fa0c20c21566480c215c68268215c15c5d117615c15c3c716915c15c1fd0c40c415615c15c6090c20c00c215c⟩,
⟨149,6,[w 22,w 550,w 0,w 3,w 1,w 4,w 5],hints 0x5ff6f26535ff6046a66a66045ff6046046a664a6700f064a6425ff64a5ff64660464a60415c68218b15c15c5d116f15c15c3c716215c15c1fd15f15c64869a6f96488985ff6485ff6a66046486040c20c264864a64815c1f615c1566ea6761561561715ce1561561643c115615664a1f41560c40c41566485ac156⟩,
⟨149,7,[w 22,w 0,w 3,w 2,w 1,w 4,w 5,w 157],hints 0x69a69a5ff6426425ff5ff6f26535ff6046466466046046a66a66045ff6046046a63866486487fe6486f96f96486425ff6485ff6466046486040c20c26ea6700f06425ff6425ff6466046466046486fa64867015c1fd1fd15c15c68268215c15c5d117615c15c3c716915c15415c64815c1fd1fd15c3855a35a64a85a06ea4a46ea5ff6425ff6426046466046461561566706fa6706fa0c40c4⟩,
⟨149,6,[w 667,w 0,w 3,w 2,w 1,w 4,w 5],hints 0x5ff69a6f25ff6046a66a66045ff6046046a664869a6f96486425ff6485ff6466046486040c26700f00c20c25b80db0c20c23240cf0c20c21f46480c20c466518b0c40c45b90dd0c40c43260d10c40c415c15c0c40c20c40c415c69a93269a6ea5ff6f25ff6f260459e6045846486f91561560c264a0c26fa0c415c0c415c⟩,
⟨149,7,[w 148,w 22,w 0,w 3,w 2,w 1,w 4,w 5],hints 0x5ff69a6f25ff6046a66a66045ff6046046a664869a6f96486425ff6485ff64660464860466467069a6425ff6425ff6466046466046486fa64867015c68218b15c15c5d117615c15c3c716915c15415c64815c1fd1fd15c69a82569a5a05ff6425ff6426046466046461561566706fa6706fa0c40c46ea69a6425ff6425ff6466046466046486f96486f90c20c21fd15c1fd15c7a782a3885ac⟩,
⟨149,6,[w 22,w 0,w 3,w 2,w 1,w 4,w 154],hints 0x5ff6426425ff6046466a66045ff6046046a66486486f969a6425ff6425ff6556046fd6040c264a64a0c20c25b80db0c20c23240cf0c20c264a64a0c215c3c73c715c15c5d117615c15c3c73c715c15415c6f90c21fd0c215c69a6ea69a6ea5ff6425ff6426047e96045841561560c264a0c264a0c40c4⟩,
⟨149,7,[w 22,w 0,w 3,w 134,w 2,w 1,w 4,w 5],hints 0x5ff69a6535ff6046a66a66045ff6046046a66ea69a6f969a6425ff6425ff6f96046fd80769a38a69a6425ff6425ff6466046486480c26700f00c20c25b80db0c20c23240cf0c20c264a64a0c20c264a64a0c215c68218b15c15c5d117615c15c3c73c715c15415c6f915c3c73c715c0c21fd0c215c69a6ea69a6ea5ff6425ff64260459e6045841561568105a90c264a0c264a0c40c4⟩,
⟨149,7,[w 22,w 156,w 0,w 3,w 2,w 1,w 4,w 5],hints 0x5ff69a6535ff6466ea69a6465ff6465ff6f66ea69a6f969a6425ff6425ff6446466f90c26700f00c20c25b80db0c20c23243240c20c264a64a0c215c68218b15c15c5d117615c15c3c716915c15415c6f90c21fd0c215c69a6ea69a6ea5ff6425ff6426046046486483240c23240c27bd15c5ad15c69a6ea69a6ea5ff6425ff64258464659e6461561560c264a0c264a0c40c45ad7bd5ad868⟩,
⟨149,6,[w 22,w 163,w 0,w 3,w 1,w 4,w 5],hints 0x5ff69a6ea5ff6046a66a66045ff6046046a664a69a6fa64a6415ff64a5ff64660464a60415c68218415c15c5d116f15c15c3c716215c15c1fd1fd15c64869a6f96488985ff6485ff6f96046486040c20c21fd15c1fd15c15618667f1561561715ce1561561643c115615664a5ee1560c40c4156648995156⟩,
⟨149,5,[w 22,w 0,w 3,w 10,w 1,w 32],hints 0x6046045ff6ea6425ff6485ff64d64864860d0c25ff64a0c20c23240cf0c20c264a64a0c215c6363da15c15c3c716215c15c5d117615c0c21fd0c215c1561865ff1561561643c11565ce1560c264a0c21560c40c4⟩,
⟨149,6,[w 22,w 0,w 3,w 10,w 28,w 1,w 5],hints 0x69f6a66a66ea5ff69a38f5ff60460464869a6f96486f96486486a66425ff6485ff0c26705bf0c20c23240cf0c20c25ff64a0c20c264a64a0c215c68218415c15c3c716215c15c6363da15c15c5d117615c0c21fd0c215c15618667f1561561643c11561568975ff1565ce1560c264a0c21560c40c4⟩,
⟨149,7,[w 22,w 0,w 3,w 10,w 1,w 4,w 5],hints 0x5ff6ea5ff80369a69a8066ea6ea5ff69a5ff60469a6046a66ea6a66a669a6a66046ea6046a65ff5ff6048066046045ff6046a63906a66486ea6486f969a69a6f96ea6f964869a6488158156426485ff5ff6f96466466486046046486466486f96046040c26ea0c267069a6706706ea0f00c269a0c20c28980c25b85ff5b85b88060db0c25ff0c20c26460c23246043243246460cf0c26040c20c26480c264a38e64a64a64864a0c23770c215c69a15c6826ea68268269a18415c6ea15c15c5ff15c5d18155d15d15ff16f15c89715c15c60415c3c76463c73c760416215c64615c15c78415c5d16485d15d181c5d115c64815c15c0c20c21fd64a1fd1fd0c20c215c64a15c15669a15667f6ea18667f69a67f1566ea1561565ff1568158151717c45ff5ff1568971561566041563c16461643c16043c11566461567c481c5ce1566481561560c20c22b664a64a3620c20c215664a1567787840c415615c0c4⟩,
⟨149,7,[w 22,w 0,w 3,w 10,w 2,w 1,w 4,w 5],hints 0x5ff69a6ea5ff6046a66a66045ff6046046a66ea69a6ea69a8155ff8156466046466046ea69a6ea69a6425ff6466046466046486480c26700f00c20c25b80db0c20c23240cf0c20c264a64a0c20c264a64a0c215c68218b15c15c5d15d115c15c3c716915c15415c78415c5d15d115c0c21fd0c215c69a6ea69a6ea5ff8155ff7806046466046461561567c45a90c264a0c264a0c40c4⟩
]
def nb25 : Array Node := #[
⟨149,7,[w 22,w 0,w 3,w 2,w 1,w 4,w 5,w 155],hints 0x69a69a5ff6426425ff5ff6f26535ff6046466466046046a66a66045ff6046046a66486486ea6f96586425ff6425ff6466046466040c264a64a0c20c26706700c20c25b80db0c20c23240cf0c20c264a64a0c25ad15c15c88815c68218b15c15c5d117615c15c3c716915c67e15c6f90c21fd0c215c5ad7e75ad8885a06ea5a86ea5ff6425ff64260464660464667f67f0c264a0c264a0c40c4⟩,
⟨149,7,[w 147,w 22,w 0,w 3,w 2,w 1,w 4,w 5],hints 0x5ff69a6f25ff6046a66a66045ff6046046a66e86f969a6425ff6425ff6466046466040c26700f00c20c25b80db0c20c23240cf0c20c264a64a0c215c68268215c15c5d117615c15c3c716915c67e15c6f90c21fd0c215c69a82f69a5a05ff6425ff64260464660464667f67f0c264a0c264a0c40c46ea69a6425ff6425ff64660464660464864864a0c264a0c215c68215c68279b5a9⟩,
⟨149,6,[w 0,w 3,w 2,w 1,w 637,w 4,w 5],hints 0x5ff69a6f25ff69a6ea69a6ea5ff6425ff6f26046a66a66045ff6046046a664660460496164869a6f96486315ff6485ff6f96481561566336046486040c26700f00c20c25b80db0c26fa0c20c26fa0c23240cf0c20c264a64a0c215c68218b15c15c5d117615c0c40c460915c15c3c716915c15415c15c6090c21fd0c215c⟩,
⟨149,6,[w 22,w 0,w 3,w 2,w 1,w 4,w 32],hints 0x5ff5ff65369a6046046a66ea60d60d6536a66ea64864869a65164864838f6556486486a60c264a64a0c20c25b80db0c20c23240cf0c20c264a64a0c215c63663615c15c5d117615c15c3c716915c15415c6480c21fd0c215c69a6ea69a6ea9266537ed6536a67ec6a64a41561560c264a0c264a0c40c4⟩,
⟨149,7,[w 22,w 0,w 3,w 2,w 28,w 1,w 4,w 5],hints 0x6ea69a6f269a69a6a66a66ea6a66f26af80769a39669a5ff5ff60460464869a6f96486f26486483906f96486486a66f96486486f90c26700f00c20c25b80db0c20c23240cf0c20c264a64a0c20c264a64a0c215c68218b15c15c5d117615c15c3c716915c15c63663615c15415c6480c21fd0c215c69a6ea69a6ea78b6f259f6f26a659e6a64a478b7c73955a91561560c264a0c264a0c40c4⟩,
⟨149,8,[w 22,w 0,w 3,w 2,w 1,w 4,w 5],hints 0x8065ff6ea5ff8036f269a69a8066f26ea6538075ff69a5ff80560469a6047ff6a66ea6a68056a669a6a68076046ea6048056a65ff5ff8066046f26048056045ff6043976a66f26a68076486ea6483946f969a69a3936f96ea6f980764869a6488158156426428156485ff5ff8066486426483923915ff5ff38d6f964664680564860460480564864664838c6f96046048070c26ea0c238967069a6703876706ea0f08070c269a0c27fa0c26420c27fa5b85ff5b88065b86420db3840c25ff0c23820c26460c28053246043248053246460cf37f0c26040c27fe0c26480c27fe64a7fe64a37b64a64864a37a0c23790c280715c69a15c3766826ea68237568269a18b80715c6ea15c37415c5ff15c8065d16425d17c75d15ff1767c715c64215c37315c60415c8053c76463c78053c760416937115c64615c5ad5ad5ad1545ad15c5ad15c5ad5ad64864832015c0c20c22c11fd64a1fd7a71fd0c20c27a715c64a15c8075a069a69a3705a36ea6ea36f4a469a69a8075a06ea6ea36e5a95ff5ff80659f64264280659f5ff5ff7c75a964264236d4a460460480559e64664680559e60460436b4a46466465ad5ad5ad1567c75a96481563695ac0c20c23682b764a64a3663630c20c27a75ac64a64a5ad5ad5ad0c47c75a915c0c4⟩,
⟨149,7,[w 33,w 8,w 0,w 3,w 2,w 1,w 4,w 5],hints 0x5ff69a6535ff6046a66a66045ff6046046a615667f1861561565ce1711561563c11641560c26700f00c20c25b80db0c20c23240cf0c20c215684d0c20c46710f20c40c45b90dd0c40c43260d10c41541560c40c20c40c46096ea69a6ea69a6425ff6425ff64660464660474a1562ef0c274915c0c46ea69a6ea69a6425ff6425ff64660464660484c15664a0c284c0c45ac5a9⟩,
⟨149,7,[w 8,w 0,w 3,w 578,w 2,w 1,w 4,w 5],hints 0x5ff69a6535ff6046a66a66045ff6046046a615667f1861561565ce1711561563c11641566ea69a6ea69a6425ff6425ff6466046466045ad1567a815664a69a6fa64a6425ff64a5ff64660464a60484d15664a1560c20c20c46710f20c40c45b90dd0c40c43260d10c41541560c46090c40c46096090c40c46096ea69a6ea69a6425ff6425ff6466046466046481567fc5a964a5ac7491fd0c4⟩,
⟨149,5,[w 136,w 0,w 3,w 2,w 474,w 5],hints 0x6046a66a660415667f1861561563c11641560cf6686fa0cf0c20c20cf60420215664a1560c46716250c415c0c40c415c0c415c15c0c415c0c40c415c5ff69a6535ff6045ff6046a65ce1561711565ff0cf64a0cf5d10c41760c4⟩,
⟨149,6,[w 128,w 0,w 3,w 2,w 474,w 4,w 5],hints 0x5ff69a6535ff6046a66a66045ff6046046a615667f1861561565ce1711561563c116415664a69a6fa64a6425ff64a5ff64660464a60464715664a1560c467134a0c40c45b93330c415c0c40c415c0c415c15c0c415c0c40c415c57869a7bf69a39b5ff4ac5ff95e6049041566481560cf0cf0c415c0c415c⟩,
⟨149,5,[w 215,w 136,w 0,w 3,w 2,w 5],hints 0x15667f1861560c26706240c20c215664a0c20c46716250c40c415c15c0c40c20c40c415c5ff69a6535ff5ce1561711565ff0c23310c25d10c41760c46046a66a66043c11561641566040c20cf0c23c70c41690c45ff6046046a6⟩,
⟨149,5,[w 215,w 253,w 0,w 3,w 2,w 4],hints 0x1565ce1711560c25b83310c20c215664a0c20c45b93330c40c415c15c0c40c20c40c415c69a5ff6535ff67f15618615669a0c23480c26820c418b0c45ff6046046a63c11561641566040c20cf0c23c70c41690c46046a66a6604⟩,
⟨149,6,[w 215,w 128,w 0,w 3,w 2,w 4,w 5],hints 0x5ff69a6535ff15667f1861561565ce17115664a69a6fa64a6425ff64a5ff64715664a1560c467134a0c40c45b93330c40c415c15c0c415c0c40c415c39f69a4a469a39e5ff4a45ff95e1566f91560c20c20c415c0c415c6046a66a66045ff6046046a63c115616415660464664a6043c70c41690c4904604⟩,
⟨149,6,[w 128,w 0,w 3,w 2,w 1,w 819,w 5],hints 0x5ff69a6535ff6046a66a66045ff6046046a615667f1861561565ce1711561563c116415664a69a6fa64a6425ff64a5ff64660464a60464715664a1560c46715c00c415c0c40c415c0c43260d10c40c415c15c0c415c0c40c415c58269a4a469a96e5ff4a46044ac60494c1566481560db0db0c415c0c415c⟩,
⟨149,6,[w 136,w 0,w 3,w 2,w 1,w 5],hints 0x60469a6046a66ea6a66a669a6a66046ea6041566ea15667f69a67f67f6ea18615669a1561566461563c16043c13c16461641566041560c26ea0c267069a6706706ea5bf0c269a0c20c26460c23246043243246460cf0c26040c20c28510c264a15615664a96b64a0c21560c20c469a0c46716ea67167169a5c00c46ea0c40c46040c43266463263266040d10c46460c40c41560c415c97015c15c15615c0c496b0c415c0c20c20c464a0c40c40c20c415c64a15c5ff6ea5ff6f269a69a6f26ea6535ff69a5ff6f26046045ff6a65ff5ff6046046f26a66a65ff5ce5ce6421561566425ce1715ff1561565ff64a5ff6420c20c264264a0db5ff0c20c26425d15d15ff0c40c45ff5d11766420c40c4⟩,
⟨149,5,[w 136,w 0,w 3,w 2,w 1,w 286],hints 0x6046a66a660415667f1861561563c11641560c20c25bf64a64660464a60464715664a15615c0c40c415c0c43260d10c40c415c15c0c415c0c40c415c5ff69a6535ff6045ff6046a65ce1561711565ff64264a5ff5d10c41760c4⟩,
⟨149,5,[w 136,w 253,w 0,w 3,w 2,w 1],hints 0x1563c11641560c23240cf0c20c215664a0c20c43260d10c40c415c15c0c40c20c40c415c6a66046a660467f15618615669a0c25bf0c26820c418b0c46045ff6046a65ce1561711565ff0c20db0c25d10c41760c45ff69a6535ff⟩,
⟨149,6,[w 136,w 128,w 0,w 3,w 2,w 1,w 5],hints 0x6046a66a660415667f1861561563c116415664a69a6fa64a64660464a60464715664a1560c46715c00c40c43260d10c40c415c15c0c415c0c40c415c3a469a3a369a39e60439b60496815696b1560c20c20c415c0c415c5ff69a6535ff6045ff6046a65ce1561711565ff64264a5ff5d10c41760c47c25ff⟩,
⟨149,6,[w 136,w 0,w 3,w 2,w 1,w 4,w 5],hints 0x6ea69a6ea69a6046a66a66046a66046046a615667f1861561565ce5ce1561563c11641560c26700f00c20c25af64a0c20c23240cf0c20c215664a0c20c46710f20c40c45b90dd0c40c43260d10c40c415c15c0c40c20c40c415c6ea69a6ea69a5ff5ff6046a66046a65ce1565ce15664a0c25b80c25d10c45d10c4⟩,
⟨149,6,[w 128,w 0,w 3,w 2,w 1,w 4,w 286],hints 0x5ff69a6535ff6046a66a66045ff6046046a615667f1861561565ce1711561563c116415664a69a6fa64a6425ff64a5ff64660464a60464715664a15615c0c40c415c0c45b90dd0c40c43260d10c40c415c15c0c415c0c40c415c98069a3a35ff4a45ff4a46047bf60492f1566f91560f064a0c415c0c415c⟩,
⟨149,6,[w 253,w 128,w 0,w 3,w 2,w 1,w 4],hints 0x5ff6046046a61565ce1711561563c11641566425ff64a5ff64660464a60464715664a1560c45b90dd0c40c43260d10c40c415c15c0c415c0c40c415c3a45ff5825ff39f6045786049801566481560c20c20c415c0c415c69a5ff6535ff6a66046a660467f15618615669a64a6fa64a6820c418b0c492f69a⟩,
⟨149,6,[w 128,w 0,w 11,w 2,w 1,w 4,w 5],hints 0x5ff69a6ea5ff6046a66a66045ff6046046a615667f1861561565ce1711561563c116415664a69a6fa64a6425ff64660464a60464715664a1560c46710f20c40c45b95b90c40c43260d10c40c415c15c0c40c45b95b90c40c26700f00c20c25ff0db0c20c23240cf0c20c21566480c20c25b85a90c20c40c20c415c⟩,
⟨149,7,[w 128,w 0,w 3,w 2,w 1,w 4,w 5],hints 0x5ff6ea5ff6f269a69a6f26ea6535ff69a5ff60469a6046a66ea6a66a669a6a66046ea6046a65ff5ff6046f26046045ff6046a66f26a61566ea15667f69a67f67f6ea18615669a1561566421565ce5ff5ce5ce6421711565ff1561566461563c16043c13c164616415660415664a6ea64a6fa69a69a6fa6ea6fa64a69a64a97464264264a5ff5ff64a64264a3a95ff5ff6fa64664664a60460464a64664a6fa60460474b74b64764a15615664a74b64a74b1561560c469a0c46716ea67167169a0f20c46ea0c40c45ff0c45b96425b95b95ff0dd0c46420c40c46040c43266463263266040d10c46460c40c41560c415c7fd15c15c15615c0c47fd0c415c7fc15c0c464a0c40c47fc0c415c64a15c5a03a85a05a569a69a5a53a75a55a069a69a3a63a53a28135ff5ff7c23a17c257c5ff5ff4a43a04a459e60460459e39d59e57e6046045ac7fc5ac7f91561567a674b6485ac1561567492ef0c25a964a0c27c20c40c47fc15c15c7490c40c481315c15c⟩,
⟨149,6,[w 8,w 215,w 0,w 3,w 2,w 4,w 5],hints 0x5ff69a6535ff15667f1861561565ce1711560c26703480c20c25b83310c20c215664a0c20c467134a0c40c45b93330c41541560c40c20c40c46096046a66a66045ff6046046a63c11561641566040c20cf0c26090c46090c46ea69a6ea69a6425ff6425ff6f915664a0c264a0c215c0c4646604646604⟩,
⟨149,6,[w 8,w 136,w 0,w 3,w 2,w 1,w 5],hints 0x6046a66a660415667f1861561563c11641560c26705bf0c20c23240cf0c20c215664a0c20c46715c00c40c43260d10c41541560c40c20c40c46095ff69a6535ff6045ff6046a65ce1561711565ff0c20db0c26090c46090c46ea69a6ea69a64660464660496b15664a0c264a0c215c0c46425ff6425ff⟩,
⟨149,6,[w 8,w 0,w 3,w 2,w 1,w 4,w 286],hints 0x5ff69a6535ff6046a66a66045ff6046046a615667f1861561565ce1711561563c11641560c20c20f064a6425ff64a5ff64660464a60422415664a1566090c40c46090c45b90dd0c40c43260d10c41541560c46090c40c46096ea69a6ea69a6425ff6425ff6466046466046f915664a0f064a0f015c0c4⟩,
⟨149,7,[w 8,w 128,w 0,w 3,w 2,w 1,w 4,w 5],hints 0x5ff69a6535ff6046a66a66045ff6046046a615667f1861561565ce1711561563c116415664a69a6fa64a6425ff64a5ff64660464a60488f15664a1560c46710f20c40c45b90dd0c40c43260d10c41541560c46090c40c460985869a3ad69a3ac5ff8495ff3ab6048566047491567a81560c20c20c46090c46096ea69a6ea69a6425ff6425ff6466046466047fd1567fc64a2ef15c0c45ac5a9⟩,
⟨149,6,[w 8,w 0,w 3,w 2,w 1,w 4,w 619],hints 0x5ff6426425ff6046466a66045ff6046046a615667f1861561565ce1711561563c11641560c264a64a0c20c25b80db0c20c23240cf0c20c215664a0c20c46710f20c40c45b90dd0c40c43260d10c41541560c40c20c40c46096ea69a6ea69a6425ff6425ff57e6049346046f915664a0c264a0c215c0c4⟩,
⟨149,7,[w 616,w 8,w 0,w 3,w 2,w 1,w 4,w 5],hints 0x5ff69a6535ff6046a66a66045ff6046046a615667f1861561565ce1711561563c11641560c26700f00c20c25b80db0c20c23240cf0c20c215664a0c20c46710f20c40c45b90dd0c40c43260d10c41541560c40c20c40c46096ea69a6ea69a6425ff6425ff57e6048566f915664a0c264a0c215c0c485869a3af69a6425ff6425ff64660481015664a0c264a0c28100c48105a9⟩,
⟨149,7,[w 8,w 0,w 923,w 3,w 2,w 1,w 4,w 5],hints 0x5ff69a6535ff6466ea69a6465ff6465ff6f615667f1861561565ce1711561563c13c11560c26700f00c20c25b80db0c20c23243240c20c215664a0c269a6ea69a6ea5ff6425ff6426046043c11563c11563240c23240c20c46710f20c40c45b90dd0c40c43263260c41541560c40c20c40c46090c43263260c46ea69a6ea69a6425ff6425ff85664657e6f915664a0c264a0c27bd5a915c0c4⟩,
⟨149,6,[w 1177,w 0,w 3,w 2,w 1,w 4,w 5],hints 0x5ff69a6ea5ff6046a66a66045ff6046046a615667f1861561565ce1711561563c116415664a69a6fa64a6415ff64a5ff64660464a60464715664a1560c46710f20c40c45b90dd0c40c43260d10c40c415c15c0c415c0c40c415c5a069a7df69a96e5ff6425ff57e60459e6049531566481560c20c20c415c0c415c⟩,
⟨149,6,[w 29,w 0,w 3,w 9,w 1,w 4,w 5],hints 0x5ff69a6ea5ff6046a66a66045ff6046046a615667f1861561565ce1711561563c116415664a69a6fa64a9ac5ff64a5ff64660464a6040c20c20c46712260c40c45b92110c40c43262040c41560c40c46090c70c40c415c64869a6f96486425ff64660464860495b15664a64864a8c45d10c4⟩
]
def nb26 : Array Node := #[
⟨149,5,[w 29,w 0,w 3,w 2,w 1,w 32],hints 0x6046045ff6ea1565ff5d61561563c11641560c25ff64a0c20c23240cf0c20c215664a0c20c46096090c40c43260d10c40c415c15c0c40c20c40c415c6425ff6535ff64f60d65360d64815664a0c264a0c21760c4⟩,
⟨149,6,[w 29,w 0,w 3,w 2,w 28,w 1,w 5],hints 0x69f6a66a66ea5ff69a3b45ff60460415667f5d61561563c11641561565ff8711560c26705bf0c20c23240cf0c20c25ff64a0c20c215664a0c20c46715c00c40c43260d10c40c46096090c40c415c15c0c40c20c40c415c6ea69a6f269a6f26a66f66a66425ff8be5ff64815664a0c264a0c21760c4⟩,
⟨149,7,[w 29,w 0,w 3,w 2,w 1,w 4,w 5],hints 0x5ff6ea5ff85269a69a8576ea6ea5ff69a5ff60469a6046a66ea6a66a669a6a66046ea6046a65ff5ff6048576046045ff6046a63b66a61566ea15667f69a67f67f6ea18615669a1561568711565ce5ff5ce5ce8711711565ff1561566461563c16043c13c16461641566041560c26ea0c267069a6706706ea0f00c269a0c20c28c20c25b85ff5b85b88570db0c25ff0c20c26460c23246043243246460cf0c26040c20c28c40c264a15615664a3b364a0c21560c20c469a0c46716ea67167169a0f20c46ea0c40c45ff0c45b97805b95b95ff0dd0c47800c40c46040c43266463263266040d10c46460c40c41560c415c78415c15c15615c0c47840c415c0c20c20c464a0c40c40c20c415c64a15c5a06ea6ea5a269a69a5a26ea6ea5a069a69a87657c6425a95ff5ff4a464664659e60460459e64664657e60460481957c6485a91561563b264a64a5aa0c20c25aa64a64a2f10c20c287657c5d15a90c40c4⟩,
⟨149,7,[w 29,w 8,w 0,w 3,w 2,w 1,w 4,w 5],hints 0x5ff69a6ea5ff6046a66a66045ff6046046a615667f1861561565ce1711561563c11641560c26700f00c20c25b80db0c20c23240cf0c20c215664a0c20c46710f20c40c45b90dd0c40c43260d10c41541560c40c20c40c46096ea69a6ea69a57c5ff78064660464660478415664a0c264a0c215c0c46ea69a6ea69a6425ff64660464660481c15664a0c264a0c281c0c45a95a9⟩,
⟨149,6,[w 609,w 0,w 3,w 2,w 1,w 4,w 5],hints 0x5ff69a6535ff6046a66a66045ff6046046a615667f1861561565ce1711561563c11641565b869a5c25b85af5b85b85ff5b86046465b85b81569501560c46710f20c40c45b95b90c40c43260d10c40c415c15c0c415c0c40c415c6ea69a6ea69a6425ff6425ff6466046466046481568f91560c20c20c415c0c415c⟩,
⟨149,5,[w 0,w 191,w 11,w 9,w 1,w 5],hints 0x6046a66a66040c26702240c20c23242020c264a69a65164a64660464a6045b80c25ff69a6f95ff6045ff6046465ce0c220f0c25ff64a6485ff0c46712260c40c43262040c40c20c40c46090c45b95b90c40c45b95b90c4⟩,
⟨149,6,[w 0,w 191,w 3,w 9,w 1,w 4,w 5],hints 0x64269a6516426046a66a66046426046046a615667f1861561565ce5ce1561563c116415664a69a6fa64a64264a64a3bb64660464a6040c20c264869a6f96485ff5ff6046486046465ce1565ce15695064a64864a0c46712260c40c45b95b90c40c43262040c41560c40c46090c70c40c415c0c45b95b90c4⟩,
⟨149,6,[w 0,w 191,w 11,w 3,w 2,w 1,w 5],hints 0x6046a66a660415667f1861561563c11641560c26700f00c20c23240cf0c20c21563bb0c264269a6536426466046466046401566421565b80c25ff69a7985ff6045ff6046465ce1561711565ff0c20db0c25ff6429735ff0c46710f20c40c43260d10c40c415c15c0c40c20c40c415c0c45b95b90c40c45b95b90c4⟩,
⟨149,7,[w 0,w 191,w 3,w 2,w 1,w 4,w 5],hints 0x6426ea6426f269a69a6f26ea65364269a64260469a6046a66ea6a66a669a6a66046ea6046a66426426046f26046046426046a66f26a61566ea15667f69a67f67f6ea18615669a1561566421565ce7785ce5ce6425ce1567781561566461563c16043c13c16461641566041560c26ea0c267069a6706706ea0f00c269a0c20c26420c25b89745b85b86425b80c23be0c20c26460c23246043243246460cf0c26040c20c29780c264a15615664a3bd64a0c21560c25a057c5a05a269a69a5a257c5a25a069a69a78057c5ff5a96425ff4a460460459e64664659e60460457c6466465a95ce5ce8761561567c75ce5ce5a91561563ba5b85b85aa0c20c25aa5b85b857c0c20c20c469a0c46716ea67167169a0f20c46ea0c40c48760c45b96425b95b98765b90c46420c40c46040c43266463263266040d10c46460c40c41560c415c87915c15c15615c0c47780c415c0c20c20c464a0c40c40c20c415c64a15c0c48760c45b95a95b95b97805b90c45a90c4⟩,
⟨149,6,[w 8,w 0,w 3,w 2,w 1,w 4,w 1155],hints 0x5ff5ff6536426466046046466426046046a61565ce5ce1561565ce5ce1561563c11641560c25b85b80c20c25b85b80c20c23240cf0c20c215664a0c20c45b95b90c40c45b95b90c40c43260d10c41541560c40c20c40c46096ea69a6ea69a6429a964257c6466046466046f915664a0c264a0c215c0c4⟩,
⟨149,7,[w 8,w 0,w 191,w 3,w 2,w 1,w 4,w 5],hints 0x64269a6536426046a66a66046426046046a615667f1861561565ce5ce1561563c11641560c26700f00c20c25b85b80c20c23240cf0c20c215664a0c285869a3c269a5ff5ff6046466046465ce1565ce1565b80c25b80c20c46710f20c40c45b95b90c40c43260d10c41541560c40c20c40c46090c45b95b90c46ea69a6ea69a87664257c64660464660477815664a0c264a0c25a95a915c0c4⟩,
⟨149,7,[w 8,w 0,w 3,w 2,w 1,w 4,w 5,w 641],hints 0x69a69a5ff6426425ff5ff6f26535ff6046466466046046a66a66045ff6046046a615667f67f15615667f67f1561565ce1711561563c11641560c264a64a0c20c26706700c20c25b80db0c20c23240cf0c20c215664a0c20c46716710c40c46716710c40c45b90dd0c40c43260d10c41541560c40c20c40c46098885a96ea5a48586425ff6425ff6466046466046f915664a0c264a0c26820c4⟩,
⟨149,7,[w 560,w 8,w 0,w 3,w 2,w 1,w 4,w 5],hints 0x5ff69a6f25ff6046a66a66045ff6046046a615667f1861561565ce1711561563c11641560c26700f00c20c25b80db0c20c23240cf0c20c215664a0c20c46710f20c40c45b90dd0c40c43260d10c41541560c40c20c40c46098585a469a6425ff6425ff6466046466046f915664a0c264a0c26820c46ea69a6425ff6425ff64660464660479b15664a0c264a0c279b0c479b5a9⟩,
⟨149,7,[w 8,w 133,w 0,w 3,w 2,w 1,w 4,w 5],hints 0x5ff69a6535ff6466ea69a6465ff6465ff6f615667f1861561565ce1711561563c13c11560c26700f00c20c25b80db0c20c23243240c20c215664a0c20c46710f20c40c45b90dd0c40c46460d11541560c40c20c40c464a69a6ea69a6ea5ff6425ff6426046043c11563c11563240c23240c23260c46ea69a6ea69a6425ff6425ff64659e64658464815664a0c264a0c215c0c47bd5a9⟩,
⟨149,6,[w 8,w 0,w 3,w 2,w 1,w 4,w 151],hints 0x5ff6426425ff6046466a66045ff6046046a615667f1861561565ce1711561563c11641560c264a64a0c20c25b80db0c20c23240cf0c20c215664a0c20c46713260c40c45b90dd0c40c43196040c41541560c40c20c40c464a6ea69a6ea69a6425ff6425ff58460482260464815664a0c264a0c215c0c4⟩,
⟨149,7,[w 8,w 143,w 0,w 3,w 2,w 1,w 4,w 5],hints 0x5ff69a6535ff6046a66a66045ff6046046a615667f1861561565ce1711561563c11641560c26700f00c20c25b80db0c20c23240cf0c20c215664a0c20c46710f20c40c45b90dd0c43196040c41541560c40c20c40c464a85869a3cb69a6425ff6425ff6466048101565ad15664a0c264a0c23260c46ea69a6ea69a6425ff6425ff58460459e60464815664a0c264a0c215c0c45ad8105ad772⟩,
⟨149,7,[w 8,w 26,w 0,w 3,w 2,w 1,w 4,w 5],hints 0x5ff69a6ea5ff6046a66a66045ff6046046a615667f1861561565ce1711561563c11641560c26700f00c20c25b80db0c20c23240cf0c20c215664a0c20c46710f20c45b05ff0c40c43260d10c41541560c40c20c40c464a6ea69a6ea69a6425ff64660464660481c15687115664a0c264a0c25b90c46ea69a6ea69a8765ff5a95ff64660464660464815664a0c264a0c215c0c48765a95a9780⟩,
⟨149,7,[w 8,w 0,w 3,w 2,w 1,w 4,w 5,w 158],hints 0x6ea69a6425ff5ff6425ff69a6f25ff6466046046466046a66a66045ff6046046a65ad15615679b15667f1861561565ce1711561563c116415664a0c20c264a0c26700f00c20c25b80db0c20c23240cf0c20c215664a0c20c40c469a6710f25ff6425ff64260464660464667e1566710c264a0c264a5ad8375ad79b5a069a5a469a6425ff6425ff64660464660464815664a0c264a0c2682671⟩,
⟨149,7,[w 149,w 8,w 0,w 3,w 2,w 1,w 4,w 5],hints 0x5ff6f26535ff6046a66a66045ff6046046a615667f67f1561565ce1711561563c11641560c26706700c20c25b80db0c20c23240cf0c20c215664a0c26656716ea5ff6425ff64260464660464667e1566710c264a0c264a6ea82f6ea5a06425ff6425ff64660464660464815664a0c264a0c268267169a69a5ff6425ff64260464660464615667f15667f0c264a0c264a0c40c48885a9⟩,
⟨149,7,[w 8,w 0,w 6,w 3,w 2,w 1,w 4,w 5],hints 0x5ff69a6535ff6046a66a66045ff6046046a615667f1861561565ce1711561563c11641560c26700f00c20c25b80db0c20c23240cf0c20c215684d6ea69a6ea69a6425ff6425ff64660464660484c15664a0c20c46710f20c40c45b90dd0c40c43260d10c41541560c40c20c40c46090c474984c0c46ea69a6ea69a6425ff6425ff64660464660474a15674b0c27490c25ac5ac74974915c0c4⟩,
⟨149,6,[w 8,w 0,w 11,w 9,w 1,w 4,w 5],hints 0x5ff69a6ea5ff6046a66a66045ff6046046a60c26702240c20c25ce20f0c20c23242020c264a69a6fa64a6425ff64660464a6045b80c20c46712260c40c45b95b90c40c43262040c40c20c40c46090c45b95b90c464869a6f96483bb5ff6485ff6466046486048930c264a64864a8c40c70c4⟩,
⟨149,7,[w 8,w 0,w 3,w 9,w 1,w 4,w 5],hints 0x5ff6ea5ff6f269a69a6f26ea6535ff69a5ff60469a6046a66ea6a66a669a6a66046ea6046a65ff5ff6046f26046045ff6046a66f26a61566ea15667f69a67f67f6ea18615669a1561566421565ce5ff5ce5ce6421711565ff1561566461563c16043c13c164616415660415664a6ea64a6fa69a69a6fa6ea6fa64a69a64a8d464264264a5ff5ff64a64264a3d55ff5ff6fa64664664a60460464a64664a6fa60460484d84c0c264a1560c20c469a0c46716ea67167169a2260c46ea0c40c45ff0c45b96425b95b95ff2110c46420c40c46040c43266463263266042040c46460c46091561560c47a80c40c41560c46097fd60960984d6090c464a0c40c48c80c460964a1586486ea6486f969a69a6f96ea6f964869a6483bd6426426485ff5ff6486426483b35ff5ff6f96466466486046046486466486f960460474b7fd7fd64815615674b64a64a6488c864864864a64a84d84d84d7a87a815c6480c40c4⟩,
⟨149,7,[w 8,w 0,w 3,w 2,w 9,w 1,w 4,w 5],hints 0x5ff69a6535ff6046a66a66045ff6046046a66ea69a6ea69a6425ff6425ff6466046466046ea69a6ea69a6425ff6425ff64660464660415615664a69a6fa64a6425ff64a5ff64660464a6040c20c284d64a84d0c46710f20c40c45b90dd0c40c43260d10c46090c40c46091f67a80c46090c40c46096ea69a6ea69a6425ff6425ff6466046466047fd5a964864864a7a764a84d15c0c4⟩,
⟨149,6,[w 0,w 3,w 954,w 2,w 1,w 4,w 5],hints 0x5ff69a6535ff6046a66a66045ff6046046a615667f1861561565ce1711561563c11641566ea69a6ea69a6425ff6425ff6466046466046481566481560c26700f00c20c25b80db0c20c26040cf0c20c215664a0c20c232464a0c20c46710f20c40c45b90dd0c40c43263260c40c41541560c40c432615c0c40c20c40c4609⟩,
⟨149,6,[w 539,w 8,w 0,w 3,w 1,w 4,w 5],hints 0x5ff69a6535ff6046a66a66045ff6046046a60c26700f00c20c25b80db0c20c23240cf0c20c46710f20c40c45b90dd0c40c43260d10c40c20c40c460964869a6ea6486425ff6485ff6446046486046470c26480c215c0c415667f1861561565ce1711561563c11641561560c264a0c21540c41560c41566485ac156⟩,
⟨149,6,[w 8,w 0,w 3,w 2,w 1,w 4,w 150],hints 0x5ff6426425ff6046466a66045ff6046046a615667f1861561565ce1711561563c11641560c23240f00c20c25b80db0c20c26040cf0c20c21566fa0c20c43263260c40c45b90dd0c40c43263260c41541560c40c20c40c46096ea69a6ea69a6425ff6425ff57e6047dd6046481566fa0c26fa0c215c0c4⟩,
⟨149,7,[w 8,w 0,w 138,w 3,w 2,w 1,w 4,w 5],hints 0x5ff69a6535ff6046a66a66045ff6046046a615667f1861561565ce1711561563c11641560c26700f00c20c25b80db0c20c26040cf0c21566fa0c285869a3dc69a6425ff6425ff6466043db15684d1563240c20c46710f20c40c45b90dd0c40c43263260c41541560c40c20c40c46090c43263260c46ea69a6ea69a6425ff6425ff57e60459e6046481566fa0c26fa0c257e4a83d957e15c0c4⟩,
⟨149,6,[w 643,w 0,w 3,w 2,w 1,w 4,w 5],hints 0x5ff69a6535ff6466ea69a6465ff6465ff6f615667f1861561565ce1711561563c13c11560c26700f00c20c25b80db0c20c231764a0c20c215664a0c20c46710f20c40c45b90dd0c40c43260d10c40c41541560c40c20c40c43c769a7bf69a5a05ff9a15ff8c260460464695e3c11563c115664a0c23240c23c70c415c0c4⟩,
⟨149,7,[w 153,w 8,w 0,w 3,w 2,w 1,w 4,w 5],hints 0x5ff69a6535ff6466ea69a6465ff6465ff6f615667f1861561565ce1711561563c13c11560c26700f00c20c25b80db0c23176460c20c21566fa0c20c46710f20c40c45b90dd0c40c43260d10c41541560c40c20c40c46096ea69a6ea69a6425ff6425ff64659e64657e6481566fa0c26fa0c215c0c469a6ea69a6ea5ff6425ff6426046043c11563c11563240c26090c46090c474985c3df5ac⟩,
⟨149,6,[w 0,w 3,w 642,w 2,w 1,w 4,w 5],hints 0x5ff69a6535ff6046a66a66045ff6046046a615667f1861561565ce1711561563c11641566ea69a6ea69a6425ff6425ff6466046466046481566481560c26700f00c20c25ff0db0c20c23240cf0c20c215664a0c20c25b864a0c20c46710f20c40c45b95b90c40c43260d10c40c41541560c40c45b915c0c40c20c40c4609⟩,
⟨149,6,[w 165,w 8,w 0,w 3,w 1,w 4,w 5],hints 0x5ff69a6ea5ff6046a66a66045ff6046046a60c26700f00c20c25b80db0c20c23240cf0c20c46710f20c40c45b90dd0c40c43260d10c40c20c40c460964869a6f96486405ff6485ff6466046486046470c26480c215c0c415667f1861561565ce1711561563c11641561560c264a0c21540c41560c41566485a9156⟩,
⟨149,7,[w 8,w 0,w 11,w 3,w 2,w 1,w 4,w 5],hints 0x5ff69a6ea5ff6046a66a66045ff6046046a615667f1861561565ce1711561563c11641560c26700f00c20c25ff0db0c23240cf0c20c21563d50c26ea69a6ea69a6425ff6466046466043e31568711565b80c20c46710f20c40c45b95b90c40c43260d10c41541560c40c20c40c46090c45b95b90c46ea69a6ea69a3be5ff7765ff6466046466046481563a90c27790c257c57a3e22f115c0c4⟩
]
def nb27 : Array Node := #[
⟨149,6,[w 0,w 779,w 3,w 2,w 1,w 4,w 5],hints 0x5ff6f26535ff6046a66a66045ff6046046a615667f67f1561565ce1711561563c116415664a6700f064a6425ff64a5ff64660464a60464715664a15669a69a92f6ea8c25ff92d5ff6a66046a660467f1566481560c20c267064a0c46710f20c40c45b90dd0c40c43260d10c40c415c15c0c415c0c40c415c15c0c40c415c⟩,
⟨149,7,[w 8,w 0,w 3,w 2,w 1,w 4,w 5,w 157],hints 0x69a69a5ff6426425ff5ff6f26535ff6046466466046046a66a66045ff6046046a615667f67f15615667f67f1561565ce1711561563c11641560c20c26ea6700f06425ff6425ff6466046466046701566fa1566090c40c46090c46710f20c40c45b90dd0c40c43260d10c41541560c46090c40c46093e55ac7da7496ea7d36ea5a06425ff6425ff6466046466046481566fa6706fa67015c0c4⟩,
⟨149,6,[w 843,w 0,w 3,w 2,w 1,w 4,w 5],hints 0x5ff69a6535ff6046a66a66045ff6046046a615667f1861561565ce1711561563c116415664a67067064a6425ff64a5ff64660464a60464815664a1560c46716710c40c45b90dd0c40c43260d10c40c41541560c41f90c40c46096ea69a6ea69a6425ff6425ff6466046466046481566481560c20c264a6700c46090c415c⟩,
⟨149,6,[w 8,w 0,w 3,w 535,w 1,w 4,w 5],hints 0x5ff69a6f25ff6046a66a66045ff6046046a615667f1861561565ce1711561563c11641560c26702240c20c25b820f0c20c23242020c20c215664a0c20c46712260c40c45b92110c40c43262040c40c41541560c40c20c40c460964869a6586486425ff6485ff6466046486046481565ac1566470c26480c215c0c4⟩,
⟨149,7,[w 148,w 8,w 0,w 3,w 2,w 1,w 4,w 5],hints 0x5ff69a6f25ff6046a66a66045ff6046046a615667f1861561565ce1711561563c116415666467069a6425ff6425ff6466046466046701566fa1560c46716710c40c45b90dd0c40c43260d10c41541560c46090c40c46095a069a4a469a6425ff6425ff6466046466046481566fa6706fa67015c0c46ea69a6425ff6425ff6466046466043ea15684d1560c20c20c46090c46094a85a53e95a4⟩,
⟨149,6,[w 8,w 0,w 3,w 2,w 1,w 4,w 154],hints 0x5ff6426425ff6046466a66045ff6046046a61563c11861561565ce1711561566041641560c264a64a0c20c25b80db0c20c23240cf0c20c215664a0c20c46710f20c40c45b90dd0c40c43260d10c41541560c40c20c40c46096ea69a6ea69a6425ff6425ff57e6047e96046f915664a0c264a0c215c0c4⟩,
⟨149,7,[w 8,w 0,w 3,w 134,w 2,w 1,w 4,w 5],hints 0x5ff69a6535ff6046a66a66045ff6046046a615667f1861561565ce17115615660416485869a3ed69a6425ff6425ff6466043c11560c26700f00c20c25b80db0c20c23240cf0c20c215664a0c20c264a64a0c20c46710f20c40c45b90dd0c40c43260d10c41541560c40c45ad8100c40c20c40c46096ea69a6ea69a6425ff6425ff57e60459e6046f91565ad8105ad77264a0c264a0c215c0c4⟩,
⟨149,7,[w 156,w 8,w 0,w 3,w 2,w 1,w 4,w 5],hints 0x5ff69a6535ff6466ea69a6465ff6465ff6f615667f1861561565ce1711563b56461560c26700f00c20c25b80db0c20c23243240c20c215664a0c20c46710f20c40c45b90dd0c40c43263260c41541560c40c20c40c46096ea69a6ea69a6425ff6425ff64659e64657e6f915664a0c264a0c215c0c469a6ea69a6ea5ff6425ff6426046043c11563240c23240c23260c43260c47bd5a9⟩,
⟨149,7,[w 8,w 0,w 3,w 10,w 2,w 1,w 4,w 5],hints 0x5ff69a6ea5ff6046a66a66045ff6046046a615667f1861561565ff1711563c11641566ea69a6ea69a6425ff6466046466045ce1560c26700f00c20c25b80db0c20c23240cf0c20c215664a0c20c264a64a0c20c46710f20c40c45b90dd0c40c43260d10c41541560c40c478081c0c40c20c40c46096ea69a6ea69a7785ff7805ff6466046466047781565a95a978078064a0c264a0c215c0c4⟩,
⟨149,7,[w 8,w 0,w 3,w 2,w 1,w 4,w 5,w 155],hints 0x69a69a5ff6426425ff5ff6f26535ff6046466466046046a66a66045ff6046046a61561566ea67f1866425ff6425ff6466046466040c264a64a0c20c26706700c20c25b80db0c20c23240cf0c20c264a64a0c20c46716710c40c46716710c40c45b90dd0c40c43260d10c467e67f0c40c20c40c46098885a96ea7e16ea5a06425ff6425ff6466046466046f967f64a0c264a0c215c0c4⟩,
⟨149,7,[w 147,w 8,w 0,w 3,w 2,w 1,w 4,w 5],hints 0x5ff69a6f25ff6046a66a66045ff6046046a667667f69a6425ff6425ff6466046466040c26700f00c20c25b80db0c20c23240cf0c20c264a64a0c20c46710f20c40c45b90dd0c40c43260d10c467e67f0c40c20c40c46095a069a5a769a6425ff6425ff6466046466046f967f64a0c264a0c215c0c46ea69a6425ff6425ff64660464660415615664a0c264a0c25ad0c479b0c479b5ad5ad837⟩,
⟨149,6,[w 0,w 3,w 2,w 1,w 1143,w 4,w 5],hints 0x64269a6536426ea69a6ea69a5ff5ff6428be6466a66a66466426466466a66046046466a615667f1861561565ce1711561566486481561563c11641560c26700f00c20c25b80db0c20c264a64a0c20c23240cf0c20c215664a0c20c46710f20c40c45b90dd0c40c460915c0c40c43260d10c40c41541560c40c20c40c4609⟩,
⟨149,6,[w 256,w 8,w 0,w 3,w 1,w 4,w 5],hints 0x5ff69a6f25ff6046a66a66045ff6046046a60c26700f00c20c25b80db0c20c23240cf0c20c46710f20c40c45b90dd0c40c43260d10c40c20c40c460964869a6ea6486405ff6485ff64460464860464a0c264a0c215c0c415667f1861561565ce1711561563c11641561560c26fa0c21540c41560c41566485a9156⟩,
⟨149,6,[w 8,w 0,w 3,w 2,w 1,w 4,w 32],hints 0x5ff5ff65369a6046046a66ea60d60d6536a615667f1861561565ce1711561563c11641560c264a64a0c20c25b80db0c20c23240cf0c20c215664a0c20c46096090c40c45b90dd0c40c43260d10c41541560c40c20c40c46096ea69a6ea69a6537ed6533b44a46a67ec6a664815664a0c264a0c215c0c4⟩,
⟨149,7,[w 8,w 0,w 3,w 2,w 28,w 1,w 4,w 5],hints 0x6ea69a6f269a69a6a66a66ea6a66f26af85869a3f969a5ff5ff60460415667f1861561565ce1711561563c11641561563f88711560c26700f00c20c25b80db0c20c23240cf0c20c264a64a0c20c215664a0c20c46710f20c40c45b90dd0c40c43260d10c40c46096090c41541560c40c20c40c46096ea69a6ea69a6f278b6f23b64a46a659e6a657c4ae3f657e64815664a0c264a0c215c0c4⟩,
⟨149,8,[w 8,w 0,w 3,w 2,w 1,w 4,w 5],hints 0x8575ff6ea5ff8526f269a69a8576f26ea6538585ff69a5ff85660469a60484e6a66ea6a68566a669a6a68586046ea6048566a65ff5ff8576046f26048566045ff6043fb6a66f26a68581566ea1563f567f69a67f3f367f6ea18685815669a1568711566421568715ce5ff5ce8575ce6421713f21565ff1563f01566461568563c16043c18563c16461643ef1566041568580c26ea0c23ec67069a6703e76706ea0f08580c269a0c28490c26420c28495b85ff5b88575b86420db3e40c25ff0c23e10c26460c28563246043248563246460cf3de0c26040c284d0c284d0c284d64a1561563d864a3d664a3d30c21560c28580c469a0c43d26716ea6713d067169a0f28580c46ea0c43ce0c45ff0c48575b96425b97805b95ff0dd7800c46420c43cc0c46040c48563266463268563266040d13c90c46460c45ad5ad5ad1545ad5ad1561565ad0c45ad0c43216090c20c22c20c464a0c47490c40c20c474960964a6098585a06ea6ea3c85a469a69a3c64a46ea6ea8585a069a69a3c43c06426427805a95ff5ff8575a96426423b83b75ff5ff3b14a464664685659e60460485659e6466463b04a46046045ad5ad5ad6487805a91561563ae3aa64a64a7495ac0c20c239a5ac64a64a3992f30c20c25ad5ad5ad15c7805a90c40c4⟩,
⟨149,6,[w 0,w 429,w 2,w 9,w 1,w 4,w 5],hints 0x5ff69a6535ff6466ea69a6465ff6465ff6f632469a6ea3243245ff6423246463240cf0cf64869a6f96486425ff6485ff6466486486f915615664a6fa69a64a5ff64a5ff8ca60460464a6fa0c20c23248ea64864a64a8c90c46710f20c40c45b90dd0c40c43260d10c43240c40c460a0c415c15c0c415c0c40c415c⟩,
⟨149,6,[w 839,w 0,w 3,w 2,w 1,w 4,w 5],hints 0x5ff69a6535ff6466ea69a6465ff6465ff6f615667f1861561565ce1711561563b564615632469a6fa3243245ff64a3246463240cf0cf1f415664a1560c46710f20c40c45b90dd0c40c43260d10c40c415c15c0c415c0c40c415c69a6ea69a6ea5ff6425ff6426046049036463c11560c20c232464a0c415c0c415c⟩,
⟨149,7,[w 0,w 3,w 429,w 2,w 1,w 4,w 5],hints 0x5ff6ea5ff6f269a69a6f26ea6535ff69a5ff64669a6467a16ea6ea7a369a69a6466ea6467a35ff5ff6466f26466465ff5ff4a46f26f61566ea15667f69a67f67f6ea18615669a1561566421565ce5ff5ce5ce6421711565ff1561566461563c17a33c13c16463c11564a41565a069a69a5a65885a65a669a69a5a07a15a086f5ff5ff59f58859f59f5ff5ff7765887765ac6466048087a36047b56466465ac7b65ac84c3c13c13fe1561565843c13c174a1561563246ea3247a169a69a7a16ea6ea32469a3243246423249125ff5ff8f66426423245ff3247a36466463247a33243246460cf7a35880cf3246483248f51561563fd64864832415615658885c0c23245a90c20c469a0c46716ea67167169a0f20c46ea0c40c45ff0c45b96425b95b95ff0dd0c46420c40c45880c43266463263267a30d10c46460c40c41560c415c64815c15c15615c0c46480c415c77615c0c47b60c40c486f0c415c85c15c15c32415c0c47b60c40c43240c415c7b615c⟩,
⟨149,6,[w 0,w 3,w 478,w 9,w 1,w 4,w 5],hints 0x5ff69a6535ff6466ea69a6465ff6465ff6f63c169a6ea3c13c15ff6423c16463c11641646486f969a6485ff6485ff8cc6046046486f91561563c15ac64a69a6fa64a6425ff64a5ff64664a64a6fa0c20c264864a64a8c80c46710f20c40c45b90dd0c40c431f0d10c43c10c40c460b0c415c15c0c415c0c40c415c⟩,
⟨149,6,[w 627,w 0,w 3,w 2,w 1,w 4,w 5],hints 0x5ff69a6535ff6466ea69a6465ff6465ff6f63c169a6f93c13c15ff6483c16463c11641640c26700f00c20c25b80db0c20c23176460c20c21f46480c20c46710f20c40c45b90dd0c40c43260d10c40c415c15c0c40c20c40c415c69a6ea69a6ea5ff6425ff6426046049096461561563c16483240c215c0c415c0c4⟩,
⟨149,7,[w 0,w 3,w 2,w 478,w 1,w 4,w 5],hints 0x5ff6ea5ff6f269a69a6f26ea6535ff69a5ff64669a6467aa6ea6ea7b269a69a6466ea6467b25ff5ff6466f26466465ff5ff4a46f26f65a069a69a5a85845a85a869a69a5a07aa5a08765ff5ff59f58459f59f5ff5ff7805847805ad64660480f7b26047bc6466465ad7bd5ad3c16ea3c17aa69a69a7aa6ea6ea3c169a3c13c16423c19135ff5ff9026426423c15ff3c17b26466463c17b23c13c16461647b25841645848681563c15a91560c26ea0c267069a6706706ea0f00c269a0c20c26420c25b85ff5b85b86420db0c25ff0c20c26460c23247b23243246463240c24a40c20c24010c23247fc3243245843240c27490c20c28f50c264a3c13c164a40064a0c23c10c20c469a0c46716ea67167169a0f20c46ea0c40c45ff0c45b96425b95b95ff0dd0c46420c40c45840c43c76463c73c77b20d10c46460c40c47800c415c7bd15c15c87615c0c48680c40c43c10c415c7bd15c15c3c115c0c47bd0c415c0c20c20c464a0c40c40c20c415c64a15c⟩,
⟨149,6,[w 0,w 3,w 606,w 2,w 1,w 4,w 5],hints 0x5ff69a6535ff6466ea69a6465ff6465ff6f615667f1861561565ce1711561563c13c115669a59369a5a05ff99b5ff8b760460464695e3c11563c11560c26700f00c20c25b80db0c20c23243240c20c21568f50c20c23243240c20c46710f20c40c45b90dd0c40c44610d10c40c415c15c0c40c41fd1fd0c40c20c40c415c⟩,
⟨149,7,[w 133,w 0,w 6,w 3,w 2,w 1,w 4,w 5],hints 0x5ff69a6535ff6466ea69a6465ff6465ff6f615667f1861561565ce1711561563c13c11560c26700f00c20c25b80db0c20c23243240c20c215675c6ea69a6ea69a6425ff6425ff64659e64658464815664a0c20c46710f20c40c45b90dd0c40c46460d10c415c15c0c40c20c40c415c0c41fd1fd0c469a6ea69a6ea5ff6425ff6426046043c11563c11563240c23240c274985c4035ac3260c4⟩,
⟨149,6,[w 1136,w 0,w 3,w 2,w 1,w 4,w 5],hints 0x5ff69a6535ff6046a66a66045ff6046046a63c169a6f93c13c15ff6483c13b53c13c160432469a6fa3243245ff64a3243173243246043243c164a3240c46710f20c40c45b90dd0c40c46090d10c40c415c15c0c415c0c40c415c6ea69a6ea69a6425ff6425ff6466046466041561566483c10c20c264a3240c46090c4326⟩,
⟨149,6,[w 123,w 133,w 3,w 2,w 1,w 4,w 5],hints 0x5ff69a6535ff6466ea69a6465ff6465ff6f664869a6f96486425ff6485ff6466486486f964a69a6fa64a6425ff64a5ff64664a64a6fa64864a64a8916096aa6aa6095ff60960964260460960964860b60960964a60a6090c46710f20c40c45b90dd0c40c46460d10c40c415c15c0c40c20c40c415c0c43269930c4⟩,
⟨149,7,[w 133,w 0,w 3,w 2,w 9,w 1,w 4,w 5],hints 0x5ff69a6535ff6466ea69a6465ff6465ff6f66ea69a6ea69a6425ff6425ff64659e6464a464869a6f96486425ff6485ff6466486486f915615664a69a6fa64a6425ff64a5ff64664a64a6fa0c20c264864a75c0c46710f20c40c45b90dd0c40c46460d185c0c40c44070c415c15c0c415c0c40c415c69a6ea69a6ea5ff6425ff6426046044064a458457e7a86484006487a764a3fd64a3260c4⟩,
⟨149,8,[w 133,w 0,w 3,w 2,w 1,w 4,w 5],hints 0x7745ff6ea5ff5786f269a69a7746f26ea6537755ff69a5ff59e64669a64659e5786ea6ea59e59e69a69a59e6466ea64659e59e5ff5ff59e6466f264659e6465ff5ff59e4a46f26f67751566ea15657867f69a67f57867f6ea18677515669a1567591566421567595ce5ff5ce7745ce6421714a41565ff15659e15664615659e3c159e3c159e3c16463c159e1564a41567750c26ea0c257867069a6705786706ea0f07750c269a0c27580c26420c27585b85ff5b87745b86420db4a40c25ff0c259e0c26460c259e32459e32459e32464632459e0c24a40c275c0c26480c275c64a15615640864a64864a4040c21560c27750c469a0c45786716ea67157867169a0f27750c46ea0c44a40c45ff0c47745b96425b981f5b95ff0dd81f0c46420c459e0c44a40c459e59e64664659e59e59e0d13c90c41560c437115c64815c86815c15615c8680c46480c432315c0c20c22c40c464a0c485c0c40c20c485c15c64a15c7755a069a69a5785a16ea6ea57857869a69a7755a06ea6ea4a45a95ff5ff77459f64264277459f5ff5ff81f5a964264259e59e4a460481f5a96466044a45ad3c13c14a44a41561564a44023c13c18685ad1561564a45ac3243244a44a40c20c24a43ff32432485c5ac0c20c259e59e59e32681f5a90c40c4⟩,
⟨149,6,[w 549,w 0,w 6,w 2,w 1,w 4,w 5],hints 0x5ff69a6535ff6046a66a66045ff6046046a615667f1861561565ce1711561563c116415664a69a6ea64a6425ff64a5ff64560464a6046481560c46710f20c40c45b90dd0c40c43191690c40c415c15c0c40c41fd1fd0c40c26700f00c20c25b80db0c20c23240cf0c20c21568c90c20c264a9470c20c40c20c415c⟩,
⟨149,7,[w 549,w 0,w 3,w 2,w 1,w 4,w 5],hints 0x5ff6ea5ff6f269a69a6f26ea6535ff69a5ff60469a6046a66ea6a66a669a6a66046ea6046a65ff5ff6046f26046045ff6046a66f26a61566ea15667f69a67f67f6ea18615669a1561566421565ce5ff5ce5ce6421711565ff1561564a41563c16043c13c174516415660415664a6ea64a73f69a69a73f6ea6ea64a69a64a97964264264a5ff5ff64a64264a4a45ff5ff7454a464564a60460464a74564a74560460495764864864a15615664a64864a40b1561560c469a0c46716ea67167169a0f20c46ea0c40c45ff0c45b96425b95b95ff0dd0c46420c40c46040c43c77453193c76041690c44a40c40c41560c415c64815c15c15615c0c46480c415c80915c0c464a0c40c48090c415c64a15c5a06ea6ea5a569a69a5a56ea6ea5a069a69a4a46f26f28135ff5ff7c26f26f24a45ff5ff5ac8095ac8086046047b57456465ac60460457e6f96f97fd1561567a86f96f94a615615675a57e0c25a964a0c27c20c40c480915c15c75a0c40c481315c15c⟩,
⟨149,6,[w 533,w 0,w 6,w 3,w 1,w 4,w 5],hints 0x5ff69a6535ff6046a66a66045ff6046046a60c26700f00c20c25b80db0c20c23240cf0c264869a6ea6486425ff6485ff64460464860464a0c20c46710f20c40c45b90dd0c40c43260d10c40c20c40c415c0c41fd1fd0c415667f1861561565ce1711561563c11641561560c28c80c21566485ac15615c0c415c0c4⟩,
⟨149,7,[w 533,w 0,w 3,w 2,w 1,w 4,w 5],hints 0x5ff6ea5ff6f269a69a6f26ea6535ff69a5ff60469a6046a66ea6a66a669a6a66046ea6046a65ff5ff6046f26046045ff6046a66f26a66486ea64873e69a69a73e6ea6ea64869a64897a6426426485ff5ff6486426484a45ff5ff7544a46446486046046487546487546046040c26ea0c267069a6706706ea0f00c269a0c20c26420c25b85ff5b85b86420db0c25ff0c20c24a40c23246043243247540cf0c26040c20c26480c264a95764a64a64864a0c240d0c20c469a0c46716ea67167169a0f20c46ea0c40c45ff0c45b96425b95b95ff0dd0c46420c40c46040c43267543263266040d10c44a40c40c48100c415c64815c15c81015c0c46480c415c0c20c20c464a0c40c40c20c415c64a15c5a06ea6ea5a769a69a5a76ea6ea5a069a69a4a46f26f28195ff5ff7c76f26f24a45ff5ff5ad8105ad80f6046047bc7546465ad60460477257e1565a964815657e6fa6fa84b0c20c27a76fa6fa4a60c20c27c715c15c8100c40c477215c15c8190c40c4⟩
]
def nb28 : Array Node := #[
⟨149,6,[w 0,w 6,w 3,w 2,w 1,w 4,w 151],hints 0x5ff6426425ff6046466a66045ff6046046a615667f1861561565ce1711561563c11641560c26700f00c20c25b80db0c20c23240cf0c20c21569376ea69a6ea69a6425ff6425ff58460482260464815664a0c20c46713260c40c45b90dd0c40c43196040c40c415c15c0c40c20c40c415c0c41fd1fd0c4⟩,
⟨149,6,[w 0,w 3,w 2,w 9,w 1,w 4,w 151],hints 0x5ff6426425ff6046466a66045ff6046046a66ea69a6ea69a6425ff6425ff4a46048226046ea64864869a6425ff6485ff6556046486041561566ea64a64a69a6425ff64a5ff65660464a6040c20c264864a9370c46713260c40c45b90dd0c40c43196040c46aa0c40c46aa0c415c15c0c415c0c40c415c⟩,
⟨149,7,[w 0,w 3,w 2,w 1,w 4,w 151],hints 0x9385ff6ea5ff59264269a6429386426ea6425925ff69a5ff82260469a6048226a66ea6468226a669a6a68226046ea6048226a65ff5ff8226046f26048226045ff6048226a66f26a64a41566ea15681264869a6484a46486ea6484a415669a1569361566421569365ce5ff5ce9385ce6421715921565ff1568221564a41568223c16043c18223c18221648221566041564a40c26ea0c24a464a69a64a4a464a6ea64a4a40c269a0c29350c26420c29355b85ff5b89385b86420db5920c25ff0c28220c24a40c28223246043248223248220cf8220c26040c29370c26480c293764a15615641064a64864a40f0c21560c28220c469a0c48226716ea67182267169a32686d0c46ea0c45920c45ff0c49385b96425b99265b95ff0dd9260c46420c48220c46040c48226aa8223198226aa6046048220c44a40c43cb0c41560c437215c64815c92215c15615c9220c46480c432515c0c20c22c50c464a0c491b0c40c20c491b15c64a15c⟩,
⟨149,6,[w 0,w 3,w 635,w 2,w 1,w 4,w 5],hints 0x5ff69a6535ff6046a66a66045ff6046046a615667f1861561565ce1711561563c11641566ea69a6ea69a6425ff6425ff6466046466046481566481560c26700f00c20c25b80db0c20c23240cf0c20c215664a0c20c264a64a0c20c46710f20c40c45b90dd0c40c431920a0c40c415c15c0c40c41fd1fd0c40c20c40c415c⟩,
⟨149,7,[w 143,w 0,w 6,w 3,w 2,w 1,w 4,w 5],hints 0x5ff69a6535ff6046a66a66045ff6046046a615667f1861561565ce1711561563c11641560c26700f00c20c25b80db0c20c23240cf0c20c215685e6ea69a6ea69a6425ff6425ff58460459e60464815664a0c20c46710f20c40c45b90dd0c43196040c40c415c15c0c40c20c40c415c0c41fd1fd0c476d69a40f69a6425ff6425ff64660440d15674a15640b0c27490c24a658441257e3260c4⟩,
⟨149,6,[w 682,w 0,w 3,w 2,w 1,w 4,w 5],hints 0x5ff69a6535ff6046a66a66045ff6046046a664869a6f96486425ff6485ff6f960464860464a69a6fa64a6425ff64a5ff6fa60464a60464864a64a9570c46710f20c40c45b90dd0c40c43196090c40c415c15c0c415c0c40c415c6ea69a6ea69a6f25ff6f25ff9646046466041561566f96480c20c26fa64a0c43260c4609⟩,
⟨149,6,[w 143,w 123,w 3,w 2,w 1,w 4,w 5],hints 0x5ff69a6535ff6046a66a66045ff6046046a664869a6f96486425ff6485ff6f960460660664a69a6fa64a6425ff64a5ff6fa60460560564864a64a8900c46710f20c40c45b90dd0c40c431959e0c40c415c15c0c40c20c40c415c6096aa6aa6096426096095ff64660960960b64860960960a64a6093260c4⟩,
⟨149,7,[w 143,w 0,w 3,w 2,w 9,w 1,w 4,w 5],hints 0x5ff69a6535ff6046a66a66045ff6046046a66ea69a6ea69a6425ff6425ff4a460459e60464869a6f96486425ff6485ff6f960464860415615664a69a6fa64a6425ff64a5ff6fa60464a6040c20c264864a85e0c46710f20c40c45b90dd0c43196040c475a0c40c44150c415c15c0c415c0c40c415c7bb69a41069a6425ff6425ff6466044145ac7a775a6486f96486f964a6fa64a6fa3260c4⟩,
⟨149,8,[w 143,w 0,w 3,w 2,w 1,w 4,w 5],hints 0x86c5ff6ea5ff5786f269a69a86c6f26ea65386d5ff69a5ff59e60469a60459e6a66ea6a659e6a669a6a659e6046ea60459e6a65ff5ff59e6046f260459e6045ff60459e6a66f26a686d1566ea15657867f69a67f57867f6ea18686d15669a15685b15664215685b5ce5ff5ce86c5ce6421714a41565ff15659e1564a415659e3c16043c159e3c159e16459e15660415686d0c26ea0c257867069a6705786706ea0f086d0c269a0c285a0c26420c285a5b85ff5b886c5b86420db4a40c25ff0c259e0c24a40c259e32460432459e32459e0cf59e0c26040c285e0c26480c285e64a15615641664a64864a4130c21560c286d0c469a0c45786716ea67157867169a0f286d0c46ea0c44a40c45ff0c486c5b96425b978b5b95ff0dd78b0c46420c459e59e59e31959e59e60460459e0c44a40c43cc0c41560c437315c64815c77215c15615c7720c46480c432715c0c20c22c70c464a0c475a0c40c20c475a15c64a15c86d5a05785a05785a169a69a5785784a441186d5a069a69a4a44a464264278b5a95ff5ff86c5a96426425844a45ff5ff59e59e4a464678b5a96046044a440e6486487725ad1561564a45ad6486485844a41561564a440c64a64a75a5ac0c20c24a45ac64a64a5844a40c20c259e59e59e32678b5a90c40c4⟩,
⟨149,7,[w 31,w 26,w 0,w 3,w 2,w 1,w 4,w 5],hints 0x5ff69a6ea5ff6046a66a66045ff6046046a615667f1861561565ce1711561563c11641560c26700f00c20c25b80db0c20c23240cf0c20c21566480c20c46710f20c45b05ff0c40c43260d10c40c415c15c0c40c20c40c415c6ea69a6ea69a7765ff64660464660464815664815657a0c28705d10c46ea69a6ea69a86f5ff64660464660464815664815664a0c286f0c486f5a9⟩,
⟨149,7,[w 26,w 0,w 3,w 662,w 2,w 1,w 4,w 5],hints 0x5ff69a6ea5ff6046a66a66045ff6046046a615667f1861561565ce1711561563c11641566ea69a6ea69a5a95ff7c25ff64660464660464815664815664a69a6fa64a8705ff64a5ff64660464a60464815664a1560c20c20c46710f20c45b05ff0c40c43260d10c40c415c15c0c415c0c40c415c15c0c40c415c6ea69a6ea69a6425ff6466046466046481566481568135a964a5aa8705b90c4⟩,
⟨149,4,[w 174,w 0,w 3,w 1,w 32],hints 0x6046045ff6ea0c25ff64a0c20c23242020c20c46096090c40c43262040c40c20c40c415c1565ff6481561563c11641561560c264a0c215c0c415c0c4⟩,
⟨149,5,[w 174,w 0,w 3,w 28,w 1,w 5],hints 0x69f6a66a66ea5ff69a41a5ff6046040c26705f60c20c23242020c20c25ff64a0c20c46715f70c40c43262040c40c46096090c40c20c40c415c15667f5d61561563c11641561565ff6481561560c264a0c215c0c415c0c4⟩,
⟨149,6,[w 174,w 0,w 3,w 1,w 4,w 5],hints 0x5ff6ea5ff93e69a69a95c6ea6ea5ff69a5ff60469a6046a66ea6a66a669a6a66046ea6046a65ff5ff60495c6046045ff6046a641b6a60c26ea0c267069a6706706ea2240c269a0c20c257a0c25b85ff5b85b894c20f0c25ff0c20c26460c23246043243246462020c26040c20c469a0c46716ea67167169a2260c46ea0c40c45ff0c45b99535b95b95ff2110c494c0c40c46040c43266463263266042040c46460c415c0c20c20c464a0c40c40c20c415c64a15c1566ea15667f69a67f67f6ea18615669a15615657c1565ce5ff5ce5ce9681711565ff1561566461563c16043c13c164616415660415615664a1566480c20c264864a64a1560c20c264815c15c1560c40c415615c15c6480c40c4⟩,
⟨149,6,[w 174,w 0,w 3,w 2,w 1,w 4,w 5],hints 0x5ff69a6ea5ff6046a66a66045ff6046046a66ea69a6ea69a57c5ff9685ff6466046466040c26700f00c20c25b80db0c20c23240cf0c20c21f464a0c20c46710f20c40c45b90dd0c40c43260d10c40c415c15c0c40c20c40c415c6ea69a6ea69a6425ff9165ff64660464660415615664a0c264a0c215c0c415c0c4⟩,
⟨149,6,[w 193,w 0,w 6,w 2,w 1,w 4,w 5],hints 0x5ff69a6ea5ff6046a66a66045ff6046046a615667f1861561565ce1711561563c116415664a69a6fa64a6415ff64a5ff64660464a6046481560c46710f20c40c45b01760c40c43260d10c40c415c15c0c40c41fd1fd0c40c26700f00c20c25b80db0c20c23240cf0c20c21568d30c20c264a9480c20c40c20c415c⟩,
⟨149,5,[w 193,w 0,w 3,w 2,w 1,w 32],hints 0x6046045ff6ea1565ff6481561563c11641566415ff64a5ff64e64a64a60d64815664a1560c46096090c40c43260d10c40c415c15c0c415c0c40c415c97c5ff6425ff6f660d64f60d41a1566511560c20c20c415c0c415c⟩,
⟨149,6,[w 193,w 0,w 3,w 2,w 28,w 1,w 5],hints 0x69f6a66a66ea5ff69a41f5ff60460415667f5d61561563c11641561565ff64815664a69a6fa64a6fa64a64a6a66415ff64a5ff64815664a1560c46715c00c40c43260d10c40c46096090c40c415c15c0c415c0c40c415c79f69a6f269a6f66a659e6a66f25ff6425ff41b1566f21560c20c20c415c0c415c⟩,
⟨149,7,[w 193,w 0,w 3,w 2,w 1,w 4,w 5],hints 0x5ff6ea5ff74269a69a7466ea6ea5ff69a5ff60469a6046a66ea6a66a669a6a66046ea6046a65ff5ff6047466046045ff6046a64206a61566ea15667f69a67f67f6ea18615669a15615695a1565ce5ff5ce5ce7461711565ff1561566461563c16043c13c164616415660415664a6ea64a6fa69a69a6fa6ea6fa64a69a64a77777764164a5ff5ff64a77764a7775ff5ff6fa64664664a60460464a64664a6fa60460495b64864864a15615664a64864a41e1561560c469a0c46716ea67167169a0f20c46ea0c40c45ff0c45d18135b05d15ff1760c48130c40c46040c43266463263266040d10c46460c40c41560c415c64815c15c15615c0c46480c415c81615c0c464a0c40c48160c415c64a15c5a057a5a05a569a69a5a557a5a55a069a69a5a98135a98135ff5ff7c27776425a95ff5ff4a457a4a459e60460459e57a59e57a60460441d57a41c81b1561567c957a7c957a15615677657a0c25a964a0c27c20c40c45a915c15c5a90c40c481315c15c⟩,
⟨149,6,[w 26,w 174,w 0,w 3,w 1,w 4,w 5],hints 0x5ff69a6ea5ff6046a66a66045ff6046046a60c26702240c20c25b820f0c20c23242020c20c46712260c45b25ff0c40c43262040c40c20c40c415c15667f1861561565ce1711561563c11641561560c264a0c215c0c415c0c46ea69a6ea69a94c5ff64660464660464a0c264a0c25b90c4648156648156⟩,
⟨149,7,[w 26,w 193,w 0,w 3,w 2,w 1,w 4,w 5],hints 0x5ff69a6ea5ff6046a66a66045ff6046046a615667f1861561565ce1711561563c116415664a69a6fa64a8945ff64a5ff64660464a60464815664a1560c46710f20c45b05ff0c40c43260d10c40c415c15c0c415c0c40c415c88069a59569a5a95ff7c25ff4a460486b6044221568731560c20c20c415c0c415c6ea69a6ea69a8135ff64660464660464815664815677764a57a5d10c47c25a9⟩,
⟨149,7,[w 29,w 26,w 0,w 3,w 2,w 1,w 4,w 5],hints 0x5ff69a6ea5ff6046a66a66045ff6046046a615667f1861561565ce1711561563c11641560c26700f00c20c25b80db0c20c23240cf0c20c215664a0c20c46710f20c45b05ff0c40c43260d10c40c415c15c0c40c20c40c415c6ea69a6ea69a7805ff64660464660457c15687164a0c264a0c25b90c46ea69a6ea69a8765ff64660464660464815664a0c264a0c28760c48765a9⟩,
⟨149,7,[w 26,w 0,w 3,w 2,w 629,w 1,w 4,w 5],hints 0x5ff69a6ea5ff6046a66a66045ff6046046a66ea69a6ea69a5a95ff7c75ff64660464660464869a6f96488715ff6485ff6466046486041561560c26700f00c20c25b80db0c20c23240cf0c20c264a64a0c20c264a64a0c20c46710f20c45b05ff0c40c43260d10c40c415c15c0c40c415c15c0c40c20c40c415c6ea69a6ea69a6425ff6466046466048195a96485ab87164a0c264a0c25d10c4⟩,
⟨149,4,[w 179,w 0,w 2,w 1,w 32],hints 0x6046045ff6ea1565ff6481561563c12021560c46096090c40c43260d10c40c415c15c0c40c25ff64a0c20c23240cf0c20c215664a0c20c40c20c415c⟩,
⟨149,5,[w 179,w 0,w 2,w 28,w 1,w 5],hints 0x69f6a66a66ea5ff69a4265ff60460415667f5f61561563c12021561565ff6481560c46715c00c40c43260d10c40c46096090c40c415c15c0c40c26705bf0c20c23240cf0c20c25ff64a0c20c215664a0c20c40c20c415c⟩,
⟨149,6,[w 179,w 0,w 2,w 1,w 4,w 5],hints 0x5ff6ea5ff93d69a69a9496ea6ea5ff69a5ff60469a6046a66ea6a66a669a6a66046ea6046a65ff5ff6049496046045ff6046a64276a61566ea15667f69a67f67f6ea22415669a15615657c1565ce5ff5ce5ce94d20f1565ff1561566461563c16043c13c16462021566041560c469a0c46716ea67167169a0f20c46ea0c40c45ff0c45b99445b95b95ff0dd0c494d0c40c46040c43266463263266040d10c46460c40c41560c415c64815c15c15615c0c46480c40c26ea0c267069a6706706ea0f00c269a0c20c257a0c25b85ff5b85b89670db0c25ff0c20c26460c23246043243246460cf0c26040c20c26480c264a15615664a64864a0c21560c264a0c40c40c215c0c20c20c40c464a15c15c⟩,
⟨149,6,[w 179,w 0,w 3,w 2,w 1,w 4,w 5],hints 0x5ff69a6ea5ff6046a66a66045ff6046046a615667f1861561565ce1711561563c11641566ea69a6ea69a57a5ff9675ff6466046466041f41566481560c46710f20c40c45b90dd0c40c43260d10c40c415c15c0c415c0c40c415c6ea69a6ea69a6425ff9155ff6466046466046481566481560c20c20c415c0c415c⟩,
⟨149,6,[w 184,w 0,w 6,w 3,w 1,w 4,w 5],hints 0x5ff69a6ea5ff6046a66a66045ff6046046a60c26700f00c20c25b80db0c20c23240cf0c264869a6f96486405ff6485ff64660464860464a0c20c46710f20c40c45b90dd0c40c43260d10c40c20c40c415c0c41fd1fd0c415667f1861561565ce1711561563c11641561560c28d20c215664895815615c0c415c0c4⟩,
⟨149,5,[w 184,w 0,w 3,w 2,w 1,w 32],hints 0x6046045ff6ea6405ff6485ff64d64864860d0c25ff64a0c20c23240cf0c20c264a64a0c20c46096090c40c43260d10c40c415c15c0c40c20c40c415c97e5ff6425ff6f660d64f60d1561564260c26520c215c0c415c0c4⟩,
⟨149,6,[w 184,w 0,w 3,w 2,w 28,w 1,w 5],hints 0x69f6a66a66ea5ff69a42b5ff60460464869a6f96486f96486486a66405ff6485ff0c26705bf0c20c23240cf0c20c25ff64a0c20c264a64a0c20c46715c00c40c43260d10c40c46096090c40c415c15c0c40c20c40c415c79f69a6f269a6f66a659e6a66f25ff6425ff1561564270c26f20c215c0c415c0c4⟩,
⟨149,7,[w 184,w 0,w 3,w 2,w 1,w 4,w 5],hints 0x5ff6ea5ff75069a69a7556ea6ea5ff69a5ff60469a6046a66ea6a66a669a6a66046ea6046a65ff5ff6047556046045ff6046a642c6a66486ea6486f969a69a6f96ea6f964869a6487787786406485ff5ff6487786487785ff5ff6f96466466486046046486466486f96046040c26ea0c267069a6706706ea0f00c269a0c20c29590c25b85ff5b85b87550db0c25ff0c20c26460c23246043243246460cf0c26040c20c26480c264a95b64a64a64864a0c242a0c20c469a0c46716ea67167169a0f20c46ea0c40c45ff0c45b98195b95b95ff0dd0c48190c40c46040c43266463263266040d10c46460c40c481c0c415c64815c15c81c15c0c46480c415c0c20c20c464a0c40c40c20c415c64a15c5a057c5a05a769a69a5a757c5a75a069a69a5a98195a98195ff5ff7c77786425a95ff5ff4a457c4a459e60460459e57c59e57c60460478057c1565a964815642957c42881a0c20c27c857c7c857a0c20c27c715c15c5a90c40c45a915c15c8190c40c4⟩,
⟨149,6,[w 179,w 26,w 0,w 2,w 1,w 4,w 5],hints 0x5ff69a6ea5ff6046a66a66045ff6046046a615667f2241561565ce20f1561563c12021560c46710f20c45b05ff0c40c43260d10c40c415c15c0c46ea69a6ea69a94d5ff6466046466046481566481565b90c40c26700f00c20c25b80db0c20c23240cf0c20c215664a0c20c40c20c415c0c264a64a0c2⟩
]
def nb29 : Array Node := #[
⟨149,7,[w 26,w 184,w 0,w 3,w 2,w 1,w 4,w 5],hints 0x5ff69a6ea5ff6046a66a66045ff6046046a664869a6f96488955ff6485ff6466046486040c26700f00c20c25b80db0c20c23240cf0c20c264a64a0c20c46710f20c45b05ff0c40c43260d10c40c415c15c0c40c20c40c415c88069a59569a5a95ff7c75ff4a460486b60415615642e0c28730c215c0c415c0c46ea69a6ea69a8195ff64660464660477864857c64a0c264a0c25b90c47c75a9⟩,
⟨149,6,[w 0,w 3,w 886,w 2,w 1,w 4,w 5],hints 0x5ff69a6535ff6046a66a66045ff6046046a615667f1861561565ce1711561563c11641566ea69a6ea69a6425ff6425ff6466046466046481566481560c26700f00c20c25b80db0c20c23240cf0c20c215664a0c20c264a64a0c20c46710f20c40c45b02170c40c43260d10c40c415c15c0c40c41fd1fd0c40c20c40c415c⟩,
⟨149,6,[w 175,w 26,w 0,w 3,w 2,w 1,w 5],hints 0x6046a66a660415667f1861561563c11641560c26700f00c20c23240cf0c20c21569900c20c46710f20c40c43260d10c40c415c15c0c40c20c40c415c64269a6536426466046466046401566421566410c26420c25b90c45ff69a8815ff6045ff6046465ce1561711565b80c20db0c25b00c45ff0c45ff6425a95ff⟩,
⟨149,7,[w 26,w 0,w 6,w 3,w 2,w 1,w 4,w 5],hints 0x5ff69a6ea5ff6046a66a66045ff6046046a615667f1861561565ce1711561563c11641560c26700f00c20c25b80db0c20c23240cf0c20c21568736ea69a6ea69a4315ff8705ff64660464660464815664a0c20c46710f20c45b05ff0c40c43260d10c40c415c15c0c40c20c40c415c0c41fd1fd0c46ea69a6ea69a6425ff64660464660442a15678215641e0c27810c257a5804302f15b90c4⟩,
⟨149,6,[w 876,w 0,w 3,w 2,w 1,w 4,w 5],hints 0x5ff69a6ea5ff6046a66a66045ff6046046a664869a6f96488015ff6485ff64660464860464a69a6fa64a8005ff64a5ff64660464a60464864a64a95b0c46710f20c40c45b06090c40c43260d10c40c415c15c0c415c0c40c415c5a069a7c069a5a95ff6425ff57e60459e6041561568f96480c20c28ee64a0c45b90c4609⟩,
⟨149,7,[w 26,w 0,w 3,w 2,w 9,w 1,w 4,w 5],hints 0x5ff69a6ea5ff6046a66a66045ff6046046a66ea69a6ea69a8705ff59f5ff64660464660464869a6f96488d75ff6485ff64660464860415615664a69a6fa64a8d65ff64a5ff64660464a6040c20c264864a8730c46710f20c45b05ff0c40c43260d10c46aa0c40c46aa0c415c15c0c415c0c40c415c6ea69a6ea69a6425ff6466046466044335aa7c88706487c96483b364a7c864a30e5b90c4⟩,
⟨149,6,[w 26,w 0,w 3,w 2,w 1,w 32],hints 0x8e95ff60460d6ea60460d5ff5ff7ed6ea6ea1566ea1566485ff5ff6486ea6481565ff1561564a41563c160d3c13c18e916415660d1560c26ea0c264a5ff5ff64a6ea64a0c25ff0c20c24a40c232460d3243248e90cf0c260d0c20c26480c264a15615664a64864a0c21560c20c45ff0c46716ea5fe6715ff5ff0c46ea0c40c460d0c43268e932632660d0d10c44a40c40c41560c415c64815c15c15615c0c46480c415c0c20c20c464a0c40c40c20c415c64a15c7916ea6426535ff5ff6536ea6538e95ff5ff6f24a464f65360d60d6538e96536f260d60d42b6486486531561566536486483b415615641f64a64a6530c20c265364a64a30f0c20c28e67ed0dd6530c40c4⟩,
⟨149,7,[w 26,w 0,w 3,w 2,w 28,w 1,w 5],hints 0x86b69a69f6a66ea6a66a669a6a68a86ea6ea5ff86a5ff86e69a69a86a4a44355ff69a5ff81f59f6045ff6a66041566ea15667f69a67f67f6ea5d615669a1561564a41563c16a63c13c186b1641566a61561568711566485ff5ff6488716481565ff1560c26ea0c267069a6706706ea5bf0c269a0c20c24a40c23246a632432486b0cf0c26a60c20c28700c264a5ff5ff64a87064a0c25ff0c20c26480c264a15615664a64864a0c21560c20c469a0c46716ea67167169a5c00c46ea0c40c46a60c432686b3263266a60d10c44a40c40c45ff0c478b5a95fe4a45ff5ff0c45a90c40c41560c415c64815c15c15615c0c46480c415c0c20c20c464a0c40c40c20c415c64a15c79f6ea6ea6f269a69a6f26ea6f279f69a69a6f24a46f259e6a66a659e86b6f66f26a66a66f25a964259e5ff5ff78b5a95a96f25ff5ff42c6486486f21561566f26486483b615615642064a64a6f20c20c26f264a64a3100c20c278b78b0dd6f20c40c4⟩,
⟨149,8,[w 26,w 0,w 3,w 2,w 1,w 4,w 5],hints 0x59f5ff6ea5ff59f58269a69a59f59f6ea6ea59f5ff69a5ff86b60469a60486a6a66ea6a686b6a669a6a68806046ea60486b6a65ff5ff59f60459f60486b6045ff60459f6a64366a68801566ea15658267f69a67f58267f6ea18688015669a1568711568711568715ce5ff5ce59f5ce59f17159f1565ff1564a415664615686b3c16043c186b3c16461644a41566041568800c26ea0c258267069a6705826706ea0f08800c269a0c28700c28700c28705b85ff5b859f5b859f0db59f0c25ff0c24a40c26460c286b32460432486b3246460cf4a40c26040c28730c26480c287364a15615643464a64864a4320c21560c28800c469a0c45826716ea67158267169a0f28800c46ea0c45a95a95a95b05a95a95ff5ff5a90c45a90c44a40c46040c486b32664632686b3266040d14a40c46460c43ce0c41560c437415c64815c78415c15615c7840c46480c432815c0c20c22c80c464a0c47790c40c20c477915c64a15c8805a06ea6ea5825a269a69a5825826ea6ea8805a069a69a5a95a95a96425a95a95ff5ff4a44a464664686b59e60460486b59e6466464a44a460460442f42d6486488715ab1561564255ab6486484243b715615642342164a64a8705aa0c20c24195aa64a64a4183110c20c25a95a95a95b95a95a90c40c4⟩,
⟨149,6,[w 1040,w 0,w 3,w 2,w 1,w 4,w 5],hints 0x5ff69a6535ff6046a66a66045ff6046046a615667f1861561565ce1711561563c11641560c26700f00c20c25b80db0c20c23240cf0c20c215664a0c21fd6710f21fd1fd5f12171fd1fd46120a1fd1561fd1566480c21fd0c264a69a6ea69a6ea5ff6425ff6426046466046461566481566480c264a0c264a0c40c46711fd⟩,
⟨149,6,[w 0,w 6,w 377,w 2,w 1,w 4,w 5],hints 0x5ff69a6f25ff6046a66a66045ff6046046a615667f1861561565ce1711561563c11641560c26700f00c20c25b80db0c20c23240cf0c20c21568c90c264a69a65964a6425ff64a5ff64660464a60464815664a0c28ac0c215c6710f215c15c5d117615c15c3c716915c15815c15c6090c40c40c215c15c64a15f15c⟩,
⟨149,6,[w 0,w 6,w 3,w 374,w 1,w 4,w 5],hints 0x5ff69a6f25ff6046a66a66045ff6046046a615667f1861561565ce1711561563c11641560c26700f00c20c25b80db0c20c23240cf0c20c21568c80c264869a6586486425ff6485ff6466046486046481565ac15664a0c20c46710f20c40c45b90dd0c40c43260d10c40c415c1560c40c20c40c46090c46480ca0c4⟩,
⟨149,7,[w 0,w 6,w 3,w 2,w 1,w 4,w 5,w 158],hints 0x6ea69a6425ff5ff6425ff69a6f25ff6466046046466046a66a66045ff6046046a674a15615643a15667f1861561565ce1711561563c11641567490c20c24390c26700f00c20c25b80db0c20c23240cf0c20c21567dc4385a45a44a65a069a4a469a6425ff6425ff64660464660464815664a0c20c40c469a6710f25ff6425ff6426046466046461566821566710c26710c2682671695695671⟩,
⟨149,6,[w 0,w 3,w 2,w 739,w 1,w 4,w 5],hints 0x5ff69a6f25ff6046a66a66045ff6046046a66ea69a93269a6f25ff6f25ff57e60459e60464869a6f96486425ff6485ff6466046486041561566f964864a69a6fa64a6425ff64a5ff64660464a6040c20c26fa64a64864a64a8b36096710f26095ff6096096426046096096460c40c467160960964860b60960964a60a609⟩,
⟨149,7,[w 0,w 3,w 2,w 9,w 1,w 4,w 5,w 158],hints 0x6ea69a6425ff5ff6425ff69a6f25ff6466046046466046a66a66045ff6046046a67a782a5ac43c5a069a7d569a6425ff6425ff6466046466046486f96f964864869a6f96486425ff6485ff64660464860415615664a6fa6fa64a64a69a6fa64a6425ff64a5ff64660464a6040c20c264864a7dc0c40c469a6710f25ff6425ff6426046466046466aa6716716aa67164868264868264a67164a⟩,
⟨149,6,[w 630,w 0,w 3,w 2,w 1,w 4,w 5],hints 0x5ff69a6f25ff6046a66a66045ff6046046a66e869a6f969a6425ff6425ff6466046466040c26700f00c20c25b80db0c20c23240cf0c20c21f464a0c20c46710f20c40c45b90dd0c40c43260d10c40c415c15c0c40c20c40c415c98569a6ea69a6425ff6425ff64660464660415615664a0c264a0c215c0c415c0c4⟩,
⟨149,7,[w 0,w 377,w 3,w 2,w 1,w 4,w 5],hints 0x5ff8b25ff6f269a69a6f28b26f25ff69a5ff60469a6046a67406a66a669a6a66047476046a65ff5ff6046f26046045ff6046a66f26a615674715667f69a67f67f4a418615669a1561566421565ce5ff5ce5ce6421711565ff1561566461563c16043c13c164616415660415664a74764a74769a69a7475a565964a69a64a8c064264264a5ff5ff64a64264a7425ff5ff74064664664a60460464a64664a7406046048b364864864a15615664a64864a4391561568827476ea5ac69a69a5ac7965ac79569a69a7426f26f28135ff5ff7c26f26f27425ff5ff7404a44a459e60460459e74059e74060460443e6f96f97fd1561567a86f96f94a615615682a5a40c25a964a0c215c69a15c67179267167169a0f215c74715c15c5ff15c5d16425d15d15ff17615c64215c15c60415c3c76463c73c760416915c64615c60915615615c64815c15c15615c60964860915c79615c67164a64a67179615f15c64a15c15c7960c46717c20c467182a67115c81315c⟩,
⟨149,6,[w 807,w 0,w 3,w 2,w 1,w 4,w 5],hints 0x5ff69a6f25ff6046a66a66045ff6046046a615667f1861561565ce1711561563c11641566e969a6fa69a6425ff6425ff6466046466041f41566481560c46710f20c40c45b90dd0c40c43260d10c40c415c15c0c415c0c40c415c97f69a6ea69a6425ff6425ff6466046466046481566481560c20c20c415c0c415c⟩,
⟨149,7,[w 0,w 3,w 374,w 2,w 1,w 4,w 5],hints 0x5ff8b65ff6f269a69a6f28b66f25ff69a5ff60469a6046a674c6a66a669a6a66047566046a65ff5ff6046f26046045ff6046a66f26a664875664875669a69a7565a765864869a6488c16426426485ff5ff6486426487505ff5ff74c64664664860460464864664874c6046048877566ea5ad69a69a5ad79b5ad79a69a69a7506f26f28195ff5ff7c76f26f27505ff5ff74c4a44a459e60460459e74c59e74c6046048375a41565a96481560c27560c267069a6706704a40f00c269a0c20c26420c25b85ff5b85b86420db0c25ff0c20c26460c23246043243246460cf0c26040c20c26480c264a8b364a64a64864a0c243a0c20c284b0c26fa4406fa6fa7a76fa0c24a60c20c469a0c467179967167169a0f20c47560c40c45ff0c45b96425b95b95ff0dd0c46420c40c46040c43266463263266040d10c46460c40c479b0c468264864868279b0ca0c46480c40c479b0c46827c715c6828376820c48190c46090c20c20c464a0c40c40c20c460964a609⟩,
⟨149,8,[w 0,w 3,w 2,w 1,w 4,w 5,w 158],hints 0x5a05a35a06ea83b69a5a969a7d16425a96425a45ff5a25ff83b5ff5a95ff5a46425826427d15ff7d15ff5a06f269a69a7d16f27d16f25a05ff69a5ff7d064659e6465a46045a16047d060459e6045a46465786467d060469a6045a06a65786a67d06a669a6a65a06045a06047d06a65ff5ff7d16046f26047d06045ff6045786a66f26a65a46485ad6485a41565a41568371565ad1565a46484416485a01565a01565a067f69a67f5a067f4a41865a015669a1567d91566421567d95ce5ff5ce7d15ce6421715821565ff1565781566461567d03c16043c17d03c16461645781566041565a464a5ac64a5a40c25a40c282a0c25ac0c25a464a43f64a5a00c25a00c25a067069a6705a06704a40f05a00c269a0c27d80c26420c27d85b85ff5b87d15b86420db5820c25ff0c25780c26460c27d03246043247d03246460cf5780c26040c27dc0c26480c27dc64a15615643d64a64864a43b0c21560c25a05a05a00c483b6715a90c45a05a069a69a5a06715a36715a05a05a00f25826715ff5ff7d16dc64264283b6dc5ff5ff83b6716426425786716046047d06aa6466467d06aa6046045786716466463d067115615637568264864883768215615683767164864832a6820c20c22c967164a64a82a6710c20c282a68264a64a⟩,
⟨149,6,[w 0,w 557,w 2,w 9,w 1,w 4,w 5],hints 0x5ff6f26535ff6046a66a66045ff6046046a60c26646ea0c20c25b80db0c20c23240cf0c26486f96f96486425ff6485ff6466046486041560c264a6fa69a64a5ff64a5ff8ca60464a6046a60c264a0c28f064864a64a8c90c46710f20c40c45b90dd0c40c43260d10c40c20c40c460a0c415815f0c415c0c40c464a⟩,
⟨149,6,[w 749,w 0,w 3,w 2,w 1,w 4,w 5],hints 0x5ff6f26535ff6046a66a66045ff6046046a66ea67f1861866425ff6425ff6466046466040c26646fa0c20c25b80db0c20c23240cf0c20c264a64a0c20c46710f20c40c45b90dd0c40c43260d10c40c415c15c0c40c20c40c415c97f6ea69a69a5ff6425ff6426046466046461561560c264a0c264a0c415c0c415c⟩,
⟨149,7,[w 0,w 3,w 557,w 2,w 1,w 4,w 5],hints 0x5ff6ea5ff6f27a26f26f26ea6535ff7a55ff6048fc6046a66ea6a66a68fc6a66046ea6046a65ff5ff6046f26046045ff6046a66f26a61566ea15667f4a467f67f6ea67f1567a51561566421565ce5ff5ce5ce6421711565ff1561566461563c16043c13c16461641566041568826ea6ea5ac8835ac5ac6ea69a7957a569a86f5ff5ff59f7a259f59f5ff5ff7764a87767a160460459e6a66a659e6046047a16a66a684c15615644467f67f4a615615674a67f67f0c26ea0c27a57d46647a56ea6ea0c27a50c20c26420c25b85ff5b85b86420db0c25ff0c20c26460c23246043243246460cf0c26040c20c26480c28fd1561564436486480c21560c25a37da64a0c25a90c20c47a50c46716ea6716715a30f20c46ea0c40c45ff0c45b96425b95b95ff0dd0c46420c40c46040c43266463263266040d10c46460c40c41560c41fd6481fd1fd1561560c46480c468277615c0c48830c40c486f0c46827da6826820c20c20c48830c40c40c20c468288315f⟩,
⟨149,6,[w 0,w 3,w 526,w 9,w 1,w 4,w 5],hints 0x5ff6f26535ff6046a66a66045ff6046046a61566766ea1561565ce1711561563c11641566486f969a6485ff6485ff8cc6046486046a61566481565ac64a6fa6fa64a6425ff64a5ff64660464a6040c20c264864a64a8c815c67167115c15c5b217615c15c31f16915c15615c15c60b0c40c415c6480c70c715f15c⟩,
⟨149,6,[w 725,w 0,w 3,w 2,w 1,w 4,w 5],hints 0x5ff6f26535ff6046a66a66045ff6046046a61566766f91561565ce1711561563c11641566ea6700f00f06425ff6425ff6466046466046481566481560c46710f20c40c45b90dd0c40c43260d10c40c415c15c0c40c00c40c415c9856ea69a69a5ff6425ff6426046466046461566481566480c20c215c0c415c0c4⟩,
⟨149,7,[w 0,w 3,w 2,w 526,w 1,w 4,w 5],hints 0x5ff6ea5ff6f27ae6f26f26ea6535ff7b45ff6049086046a66ea6a66a69086a66046ea6046a65ff5ff6046f26046045ff6046a66f26a68876ea6ea5ad8885ad5ad6ea69a79a7b469a8765ff5ff59f7ae59f59f5ff5ff7804a67807aa60460459e6a66a659e6046047aa6a66a61566ea1567b47d66767b46ea6ea1567b41561566421565ce5ff5ce5ce6421711565ff1561566461563c16043c13c16461641566041565a37e76481565a91560c26ea0c26704a46706706ea6700c27b40c20c26420c25b85ff5b85b86420db0c25ff0c20c26460c23246043243246460cf0c26040c26704476700c27fc0c20c24a60c26707496700c28fd0c264a15615664a44664a0c21560c215c7b415c6716ea6716715a367115c6ea15c15c5ff15c5d16425d15d15ff17615c64215c15c60415c3c76463c73c760416915c64615c6717800c415c8880c415c87615c6717e767167115615615c88815c15c15615c6718880ca15c0c20c21fd64a1fd1fd0c20c215c64a15c⟩,
⟨149,6,[w 0,w 741,w 3,w 2,w 1,w 4,w 5],hints 0x5ff6f26535ff6046a66a66045ff6046046a615667f67f1561565ce1711561563c11641560c26706700c20c25b80db0c20c23240cf0c20c21568fd0c26ea92f69a69a5ff9a75ff8b76046a66046a615664815667f0c264a0c26701fd6716711fd1fd5f12171fd1fd46120a1fd1561fd1560ca0c21fd0c215f0c40c41fd671⟩,
⟨149,7,[w 149,w 0,w 6,w 3,w 2,w 1,w 4,w 5],hints 0x5ff6f26535ff6046a66a66045ff6046046a615667f67f1561565ce1711561563c11641560c26706700c20c25b80db0c20c23240cf0c20c215682c6ea8266ea5a06425ff6425ff64660464660464815664a0c26656716ea5ff6425ff6426046466046461566821566710c26710c268267169569567169a69a5ff6425ff64260464660464615667f15667f0c26700c26707497da4495ac0c40c4⟩,
⟨149,6,[w 0,w 3,w 2,w 747,w 1,w 4,w 5],hints 0x5ff69a6535ff6046a66a66045ff6046046a66ea69a6ea69a6425ff6425ff64660464660415669a1861561565ce1711561563c11641561566486481560c269a0f00c20c25b80db0c20c23240cf0c20c264a64a0c20c215664a0c26096716716095ff6096096426046096096466096710c40c41561541566090c20c00c2609⟩,
⟨149,7,[w 149,w 0,w 3,w 2,w 9,w 1,w 4,w 5],hints 0x5ff6f26535ff6046a66a66045ff6046046a66ea4a46ea5a06425ff6425ff6466046466046486f96f96486425ff6485ff64660464860415615664a6fa6fa64a6425ff64a5ff64660464a6040c20c264864a82c6656716ea5ff6425ff6426046466046466aa6716716aa67164868264868264a67164a69a69a5ff6425ff64260464660464644b5a34a65a37a86484466487a764a44364a0c40c4⟩,
⟨149,8,[w 149,w 0,w 3,w 2,w 1,w 4,w 5],hints 0x8235ff6ea5ff5a06f25826f28236f26ea6535a05ff5a05ff8226048226045a06a66ea6a68226a68226a65a06046ea6048226a65ff5ff8236046f26048226045ff6045786a66f26a65a01566ea1565a067f4a467f5a067f6ea67f5a01565a01568291566421568295ce5ff5ce8235ce6421715821565ff1565781566461568223c16043c18223c16461645781566041565a00c26ea0c25a06704a46705a06706ea6705a00c25a00c28280c26420c28285b85ff5b88235b86420db5820c25ff0c25780c26460c28223246043248223246460cf5780c26040c282c0c26480c282c64a15615644c64a64864a44a0c21560c25a05a05a06655a06715a36715a05a06ea6ea5826715ff5ff8236dc6426427ee6dc5ff5ff7ee6716426425786716046048226aa6466468226aa6046045786716466463d26711561563766826486487e76821561567e767164864832b6820c20c22ca67164a64a7da6710c20c27da68264a64a5a05a05a369a7ee5a96ea69a5a35a95ff5ff82359f64264282359f5ff5ff7ee5a96426425a357860460482259e64664682259e6046045a35a16466465a35ad1561565a35a36486485a34481561567e75ad6486485a35ac0c20c25a35a364a64a5a34450c20c27da5ac64a64a5a05a05a00c47ee5a96710c4⟩,
⟨149,5,[w 0,w 3,w 233,w 137,w 2,w 5],hints 0x15667f1861565ff69a6535ff5ce1561711566046a66a66043c11561641565ff6046046a60c26700f00c20c21565980c20c25b80db0c20c23240cf0c20c46710f20c40c415c15c0c40c45b92170c40c432620a0c40c20c40c415c⟩
]
def nb30 : Array Node := #[
⟨149,5,[w 0,w 3,w 233,w 276,w 2,w 4],hints 0x1565ce17115669a5ff6535ff67f1561861565ff6046046a63c11561641566046a66a66040c25b80db0c20c21565980c20c26700f00c20c23240cf0c20c45b90dd0c40c415c15c0c40c467122c0c40c432620a0c40c20c40c415c⟩,
⟨149,6,[w 0,w 3,w 233,w 131,w 2,w 4,w 5],hints 0x5ff69a6535ff15667f1861561565ce17115669a4a469a44f5ff4a45ff44e1566f915695e6046a66a66045ff6046046a63c11561641569046040c26700f00c20c25b80db0c20c21568b50c26fa0c20c29650c23240cf0c21fd69522c1fd1fd5f12171fd1561fd1560ca0c40c41fd46120a1fd0c21fd0c215f⟩,
⟨149,5,[w 503,w 0,w 3,w 137,w 2,w 5],hints 0x15667f1861565ff69a6535ff5ce1561711560c26700f00c20c21565980c20c25b80db0c21fd69534a1fd1561fd1560ca1fd5f12171fd0c21fd0c215f6046a66a66041561641563c16a66046045ff0c20cf0c23240c40c41fd326⟩,
⟨149,6,[w 503,w 0,w 3,w 131,w 2,w 4,w 5],hints 0x5ff69a6535ff15667f1861561565ce17115669a59369a5785ff4ae5ff4521566481569040c26700f00c20c25b80db0c20c21569990c264a0c20c290b1fd69522c1fd1fd5f12171fd1561fd1560ca3261fd0c21fd0c215f6046a66a66046a66046045ff1561641563c195e6040c20cf0c23241fd20a1fd461⟩,
⟨149,6,[w 0,w 3,w 137,w 2,w 1,w 5],hints 0x60469a6046a66ea6a66a669a6a66046ea6041566ea15667f69a67f67f6ea18615669a1561566461563c16043c13c16461641566041565ff6ea5ff6f269a69a6f26ea6535ff69a5ff6f26046045ff6a65ff5ff6046046f26a66a65ff5ce5ce6421561566425ce1715ff1561560c26ea0c267069a6706706ea0f00c269a0c20c26460c23246043243246460cf0c26040c20c29770c296f1561568bc8bc8bc0c21560c20c26420c25b85ff5b85b86420db0c25ff0c20c469a0c46716ea67167169a0f20c46ea0c40c46040c43266463263266040d10c46460c40c41560c415c97715c15c15615c0c474e0c40c45ff0c45f16425b95f15ff2170c46420c415c0c20c20c496f0c40c40c20c415c74d15c⟩,
⟨149,5,[w 0,w 3,w 137,w 276,w 2,w 1],hints 0x1563c11641566a66046a660467f1561861566045ff6046a65ce1561711565ff69a6535ff0c23240cf0c20c21565980c20c26700f00c20c25b80db0c20c43260d10c40c415c15c0c40c467122c0c40c45b92170c40c20c40c415c⟩,
⟨149,5,[w 237,w 0,w 3,w 137,w 2,w 1],hints 0x1563c11641566045ff6046a65ce1561711560c23240cf0c20c21565980c20c25b80db0c21fd46120a1fd1561fd1560ca1fd5f12171fd0c21fd0c215f6046a66046a615618615667f5ff6535ff69a0c20f00c26700c40c41fd671⟩,
⟨149,6,[w 0,w 3,w 137,w 131,w 2,w 1,w 5],hints 0x6046a66a660415667f1861561563c116415669a45769a45560445260444e1569771568bb5ff69a6535ff6045ff6046a65ce1561711565a95ff0c26700f00c20c23240cf0c20c21568bc0c296f0c20c28ba0c25b80db0c21fd69522c1fd1fd46120a1fd1561fd1560ca0c40c41fd5f12171fd0c21fd0c215f⟩,
⟨149,6,[w 0,w 3,w 137,w 2,w 1,w 4,w 5],hints 0x6ea69a6ea69a6046a66a66046a66046046a615667f1861561565ce5ce1561563c11641566ea69a6ea69a5ff5ff6046a66046a65ce1565ce1560c26700f00c20c25b85b80c20c23240cf0c20c21568bc0c20c25b85b80c20c46710f20c40c45f10dd0c40c43260d10c40c415c15c0c40c45b95f10c40c20c40c415c⟩,
⟨149,6,[w 849,w 0,w 3,w 131,w 2,w 1,w 5],hints 0x6046a66a660415667f1861561563c116415669a4a469a5826044ae6044a41566481569580c26700f00c20c23240cf0c20c215699e0c264a0c20c29481fd69522c1fd1fd46120a1fd1561fd1560ca5b91fd0c21fd0c215f5ff65369a5ff6a66045ff6041561711565ce8b75ff0c20db0c25b81fd2171fd5f1⟩,
⟨149,6,[w 0,w 3,w 276,w 131,w 2,w 1,w 4],hints 0x5ff6046046a61565ce1711561563c11641565ff5825ff45560457860444f15664815698069a5ff6535ff6a66046a660467f15618615692f69a0c25b80db0c20c23240cf0c20c21568c60c264a0c20c29870c26700f00c21fd5f12171fd1fd46120a1fd1561fd1560ca0c40c41fd69522c1fd0c21fd0c215f⟩,
⟨149,6,[w 237,w 0,w 3,w 131,w 2,w 1,w 4],hints 0x5ff6046046a61565ce1711561563c11641565ff4a45ff4576045936044a41566f915692f0c25b80db0c20c23240cf0c20c21569a40c26fa0c20c29331fd5f12171fd1fd46120a1fd1561fd1560ca6711fd0c21fd0c215f5ff6535ff69a6046a66046a615618615667f98069a0c20f00c26701fd22c1fd695⟩,
⟨149,7,[w 0,w 3,w 131,w 2,w 1,w 4,w 5],hints 0x5ff6ea5ff6f269a69a6f26ea6535ff69a5ff60469a6046a66ea6a66a669a6a66046ea6046a65ff5ff6046f26046045ff6046a66f26a61566ea15667f69a67f67f6ea18615669a1561566421565ce5ff5ce5ce6421711565ff1561566461563c16043c13c16461641566041565a069a69a5a445d5a45a469a69a5a045c5a05805ff5ff5a945b5a95a95ff5ff45945845458460460459e45359e59e6046044a44514a45ac1561567c784c6488761561565ac7fc5ac0c26ea0c267069a6706706ea0f00c269a0c20c26420c25b85ff5b85b86420db0c25ff0c20c26460c23246043243246460cf0c26040c20c284c0c27fc1561567a97a97a90c21560c27fc7c264a0c27fc0c20c286f0c284c7497491fd69a1fd6956ea69569569a22c1fd6ea1fd1fd5ff1fd5f16425f15f15ff2171fd6421fd1fd6041fd46164646146160420a1fd6461fd84c1561561fd84c1fd1fd15615684c84c0ca2ee7490c41fd5a90c47fc0c20c21fd7fc1fd1fd0c20c27fc7fc15f⟩,
⟨149,6,[w 0,w 6,w 3,w 233,w 2,w 4,w 5],hints 0x5ff69a6535ff15667f1861561565ce1711566046a66a66045ff6046046a63c11561641560c26700f00c20c25b80db0c20c21568b50c23240cf0c26ea69a6ea69a6425ff6425ff6f91566466046466046fa0c20c46710f20c40c45b90dd0c40c415c15c0c40c432620a0c40c20c40c415c0c41fd1fd0c4⟩,
⟨149,6,[w 0,w 6,w 3,w 137,w 2,w 1,w 5],hints 0x6046a66a660415667f1861561563c11641565ff69a6535ff6045ff6046a65ce1561711560c26700f00c20c23240cf0c20c21568bc0c25b80db0c26ea69a6ea69a6466046466049771566425ff6425ff96f0c20c46710f20c40c43260d10c40c415c15c0c40c45b92170c40c20c40c415c0c41fd1fd0c4⟩,
⟨149,6,[w 237,w 0,w 6,w 3,w 2,w 1,w 4],hints 0x5ff6046046a61565ce1711561563c11641560c25b80db0c20c23240cf0c20c21569a46425ff6425ff6466046466046f91566fa0c21fd5f12171fd1fd46120a1fd1561fd1566710c21fd0c26826711fd1fd6715ff6535ff69a6046a66046a615618615667f0c20f00c267069a6ea6ea69a0c40c41fd671⟩,
⟨149,7,[w 0,w 6,w 3,w 131,w 2,w 1,w 4,w 5],hints 0x5ff69a6535ff6046a66a66045ff6046046a615667f1861561565ce1711561563c116415669a46369a76d5ff7485ff46260476b60446015674a1567490c26700f00c20c25b80db0c20c23240cf0c20c21567a97490c20c27496ea69a6ea69a6425ff6425ff64660464660484c1565ac5a97fc0c21fd69522c1fd1fd5f12171fd1fd46120a1fd1561fd15698b0c40c40c21fd0c293a2ee1fd7fc⟩,
⟨149,7,[w 761,w 0,w 6,w 3,w 2,w 1,w 4,w 5],hints 0x5ff69a6535ff6046a66a66045ff6046046a615667f1861561565ce1711561563c11641560c26700f00c20c25b80db0c20c23240cf0c20c21567fe6ea69a6ea69a6425ff6425ff64660464660464815664a0c21fd69522c1fd1fd5f12171fd1fd46120a1fd1561fd15674a0c21fd0c27497491fd5ac69a6ea69a6ea5ff6425ff64260464660464615674a15674a0c27490c27497fc5a90c40c4⟩,
⟨149,7,[w 33,w 0,w 6,w 3,w 2,w 1,w 4,w 5],hints 0x5ff69a6535ff6046a66a66045ff6046046a615667f1861561565ce1711561563c11641560c26700f00c20c25b80db0c20c23240cf0c20c215684d6ea69a6ea69a6425ff6425ff64660464660484d15684d0c20c46710f20c40c45b90dd0c40c43260d10c40c415c15c0c40c20c40c415c7492ee0c46ea69a6ea69a6425ff6425ff64660464660474b15674b0c25ac5a91fd0c4⟩,
⟨149,6,[w 0,w 6,w 3,w 2,w 1,w 4,w 1068],hints 0x5ff6426425ff6046466a66045ff6046046a615667f1861561565ce1711561563c11641560c26700f00c20c25b80db0c20c23240cf0c20c21569236ea69a6ea69a6425ff6425ff57e60491d6046f91566fa0c20c44614610c40c45b90dd0c40c43260d10c40c415c15c0c40c20c40c415c0c41fd1fd0c4⟩,
⟨149,7,[w 0,w 744,w 6,w 3,w 2,w 1,w 4,w 5],hints 0x5ff69a6535ff6046a66a66045ff6046046a615667f1861561565ce1711561563c11641560c26700f00c20c25b80db0c20c23240cf0c20c21567736ea69a6ea69a6425ff6425ff57e60476b6f91566fa0c276d69a46a69a6425ff6425ff6466048111568110c28115a90c46710f20c40c45b90dd0c40c43260d10c40c415c15c0c40c20c40c415c0c41fd1fd0c40c44614610c4⟩,
⟨149,7,[w 743,w 0,w 6,w 3,w 2,w 1,w 4,w 5],hints 0x5ff69a6535ff6466ea69a6465ff6465ff6f615667f1861561565ce1711561563c13c11560c26700f00c20c25b80db0c20c23243240c20c21568696ea69a6ea69a6425ff6425ff76b64657e6f91566fa0c20c46710f20c40c45b90dd0c40c43263260c40c415c15c0c40c20c40c415c0c41fd1fd0c469a6ea69a6ea5ff6425ff6426046043c11563c11563240c23240c27be5a93260c43260c4⟩,
⟨149,6,[w 0,w 3,w 1014,w 2,w 1,w 4,w 5],hints 0x5ff69a6ea5ff6046a66a66045ff6046046a615667f1861561565ce1711561563c116415669a82469a5a05ff6425ff8b760459e6045841566481569580c26700f00c20c25b80db0c20c23240cf0c20c21568ed0c264a0c20c29485f16ea69a5f15ff5f12172175f16466045f11565f11565bb0c40c40c25f10c25d2⟩,
⟨149,5,[w 0,w 27,w 3,w 2,w 1,w 32],hints 0x6046045ff6ea1565ff5d61561563c11641560c25ff5bf0c20c23240cf0c20c21569b20c26425ff6535ff64f60d65360d64815664a0c20c46096090c40c43260d10c40c415c15c0c40c20c40c415c0c45f12170c4⟩,
⟨149,6,[w 0,w 27,w 3,w 2,w 28,w 1,w 5],hints 0x69f6a66a66ea5ff69a4705ff60460415667f5d61561563c11641561565ff7821560c26705bf0c20c23240cf0c20c25ff7810c20c21568a30c26ea69a6f269a6f26a66f66a66425ff8bf5ff64815664a0c20c46715c00c40c43260d10c40c46096090c40c415c15c0c40c20c40c415c0c45f12170c4⟩,
⟨149,7,[w 0,w 27,w 3,w 2,w 1,w 4,w 5],hints 0x5ff6ea5ff76269a69a76c6ea6ea5ff69a5ff60469a6046a66ea6a66a669a6a66046ea6046a65ff5ff60476c6046045ff6046a64726a61566ea15667f69a67f67f6ea18615669a1561567821565ce5ff5ce5ce7821711565ff1561566461563c16043c13c16461641566041560c26ea0c267069a6706706ea0f00c269a0c20c27810c25b85ff5b85b87810db0c25ff0c20c26460c23246043243246460cf0c26040c20c27850c27851561567857857850c21560c25a06ea6ea5a269a69a5a26ea6ea5a069a69a8775806425a95ff5ff4a464664659e60460459e64664657e60460481a5806485a915615687758064a5a90c20c20c469a0c46716ea67167169a0f20c46ea0c40c45ff0c45b976c5b95b95ff0dd0c48b70c40c46040c43266463263266040d10c46460c40c41560c415c37715c15c15615c0c48b90c415c0c20c20c42cc0c40c40c20c415c8b815c0c42f10c45f15a95f15f146f5f10c45a90c4⟩,
⟨149,7,[w 0,w 27,w 6,w 3,w 2,w 1,w 4,w 5],hints 0x5ff69a6ea5ff6046a66a66045ff6046046a615667f1861561565ce1711561563c11641560c26700f00c20c25b80db0c20c23240cf0c20c21567856ea69a6ea69a5805ff7816466046466047851567850c26ea69a6ea69a6425ff64660464660481d15681d0c25aa5a90c46710f20c40c45b90dd0c40c43260d10c40c415c15c0c40c20c40c415c0c41fd1fd0c40c45f15f10c4⟩,
⟨149,6,[w 0,w 701,w 3,w 2,w 1,w 4,w 5],hints 0x5ff69a6535ff6046a66a66045ff6046046a615667f1861561565ce1711561563c11641560c26700f00c20c25b80db0c20c23240cf0c20c21568f40c269a6ea69a6ea5ff6425ff6426046466046461565a91566480c25a90c264a5b96dc69a5b95ff5b90dd0dd5b96096095b91565d11565b90c25b90c25d10c40c4⟩,
⟨149,7,[w 175,w 0,w 3,w 2,w 1,w 4,w 5],hints 0x6426ea6426f269a69a6f26ea65364269a64260469a6046a66ea6a66a669a6a66046ea6046a66426426046f26046046426046a66f26a61566ea15667f69a67f67f6ea18615669a1561566421565ce8785ce5ce6425ce1568781561566461563c16043c13c16461641566041560c26ea0c267069a6706706ea0f00c269a0c20c26420c25b88775b85b86425b80c28770c20c26460c23246043243246460cf0c26040c20c28780c287715615687a87a87a0c21560c20c469a0c46716ea67167169a0f20c46ea0c40c44310c45b96425b95b99665b90c46420c40c46040c43266463263266040d10c46460c40c41560c415c37815c15c15615c0c496a0c415c0c20c20c42cd0c40c40c20c415c96915c5a05805a05a269a69a5a25805a25a069a69a7815805ff5a96425ff4a460460459e64664659e6046045806466465aa5ce5ce8761561567c75ce5ce5aa1561567815b85b886f0c20c27c25b85b88770c20c25a95b95b95800c40c44765b95b95a90c40c4⟩,
⟨149,6,[w 0,w 6,w 3,w 2,w 1,w 4,w 688],hints 0x5ff5ff6536426466046046466426046046a61565ce5ce1561565ce5ce1561563c11641560c25b85b80c20c25b85b80c20c23240cf0c20c21569396ea69a6ea69a6429a36425806466046466046f91566fa0c20c45b95b90c40c45b95b90c40c43260d10c40c415c15c0c40c20c40c415c0c41fd1fd0c4⟩,
⟨149,7,[w 175,w 0,w 6,w 3,w 2,w 1,w 4,w 5],hints 0x64269a6536426046a66a66046426046046a615667f1861561565ce5ce1561563c11641560c26700f00c20c25b85b80c20c23240cf0c20c215687a6ea69a6ea69a8776425806466046466048781568770c20c46710f20c40c45b95b90c40c43260d10c40c415c15c0c40c20c40c415c0c41fd1fd0c476d69a47969a5ff5ff6046466046465ce1565ce1565b80c25b80c25aa5a95b90c45b90c4⟩,
⟨149,7,[w 0,w 6,w 3,w 2,w 1,w 4,w 5,w 984],hints 0x69a69a5ff6426425ff5ff6f26535ff6046466466046046a66a66045ff6046046a615667f67f15615667f67f1561565ce1711561563c11641560c26706700c20c26706700c20c25b80db0c20c23240cf0c20c21567e88895a96ea5a576d6425ff6425ff6466046466046f91566fa0c20c41fd1fd0c40c46716710c40c45b90dd0c40c43260d10c40c415c15c0c40c20c40c415c0c41fd1fd0c4⟩
]
def nb31 : Array Node := #[
⟨149,7,[w 497,w 0,w 6,w 3,w 2,w 1,w 4,w 5],hints 0x5ff69a6f25ff6046a66a66045ff6046046a615667f1861561565ce1711561563c11641560c26700f00c20c25b80db0c20c23240cf0c20c215683876d5a569a6425ff6425ff6466046466046f91566fa0c20c46710f20c40c45b90dd0c40c43260d10c40c415c15c0c40c20c40c415c0c41fd1fd0c46ea69a6425ff6425ff64660464660479c15679c0c279c5a91fd0c41fd0c4⟩,
⟨149,6,[w 0,w 6,w 3,w 2,w 1,w 4,w 150],hints 0x5ff6426425ff6046466a66045ff6046046a615667f1861561565ce1711561563c11641560c23240f00c20c25b80db0c20c26040cf0c20c21569236ea69a6ea69a6425ff6425ff57e6047dd6046481566fa0c20c43263260c40c45b90dd0c40c43263260c40c415c15c0c40c20c40c415c0c41fd1fd0c4⟩,
⟨149,7,[w 0,w 6,w 138,w 3,w 2,w 1,w 4,w 5],hints 0x5ff69a6535ff6046a66a66045ff6046046a615667f1861561565ce1711561563c11641560c26700f00c20c25b80db0c20c26040cf0c215677376d69a47f69a6425ff6425ff6466048111565ae1563240c26ea69a6ea69a6425ff6425ff57e60459e6046481566fa0c25ae8115ae7730c46710f20c40c45b90dd0c40c43263260c40c415c15c0c40c20c40c415c0c43263260c40c41fd1fd0c4⟩,
⟨149,7,[w 153,w 0,w 6,w 3,w 2,w 1,w 4,w 5],hints 0x5ff69a6535ff6466ea69a6465ff6465ff6f615667f1861561565ce1711561563c13c11560c26700f00c20c25b80db0c23176460c20c21568696ea69a6ea69a6425ff6425ff64659e64657e6481566fa0c20c46710f20c40c45b90dd0c40c43260d10c40c415c15c0c40c20c40c415c0c41fd1fd0c469a6ea69a6ea5ff6425ff6426046043c11563c11563240c27be5a93c70c43c70c4⟩,
⟨149,7,[w 0,w 6,w 11,w 3,w 2,w 1,w 4,w 5],hints 0x5ff69a6ea5ff6046a66a66045ff6046046a615667f1861561565ce1711561563c11641560c26700f00c20c25ff0db0c23240cf0c20c21567856ea69a6ea69a6425ff64660464660481d1567821565b80c26ea69a6ea69a8775ff5aa5ff6466046466046481568770c28775aa5aa7810c46710f20c40c45b95b90c40c43260d10c40c415c15c0c40c20c40c415c0c45b95b90c40c41fd1fd0c4⟩,
⟨149,7,[w 0,w 6,w 3,w 2,w 1,w 4,w 5,w 157],hints 0x69a69a5ff6426425ff5ff6f26535ff6046466466046046a66a66045ff6046046a615667f67f15615667f67f1561565ce1711561563c11641560c20c26ea6700f06425ff6425ff6466046466046701567e88895a96ea5a56ea5a06425ff6425ff6466046466046481566fa67015c0c40c415c0c46710f20c40c45b90dd0c40c43260d10c40c415c15c0c415c0c40c415c0c41fd1fd0c4⟩,
⟨149,7,[w 148,w 0,w 6,w 3,w 2,w 1,w 4,w 5],hints 0x5ff69a6f25ff6046a66a66045ff6046046a615667f1861561565ce1711561563c116415666467069a6425ff6425ff6466046466046701568385a069a5a569a6425ff6425ff6466046466046481566fa6700c46716710c40c45b90dd0c40c43260d10c40c415c15c0c415c0c40c415c0c41fd1fd0c46ea69a6425ff6425ff64660464660479c1565ae1560c20c279c5ae5ae8380c415c0c415c⟩,
⟨149,6,[w 0,w 6,w 3,w 2,w 1,w 4,w 154],hints 0x5ff6426425ff6046466a66045ff6046046a61563c11861561565ce1711561566041641560c26700f00c20c25b80db0c20c23240cf0c20c21569236ea69a6ea69a6425ff6425ff57e6047e96046f915664a0c20c43c73c70c40c45b90dd0c40c43260d10c40c415c15c0c40c20c40c415c0c41fd1fd0c4⟩,
⟨149,7,[w 0,w 6,w 3,w 134,w 2,w 1,w 4,w 5],hints 0x5ff69a6535ff6046a66a66045ff6046046a615667f1861561565ce17115615660416476d69a48669a6425ff6425ff6466043c11560c26700f00c20c25b80db0c20c23240cf0c20c21567730c28115ae0c26ea69a6ea69a6425ff6425ff57e60459e6046f91565ae8115ae77364a0c20c46710f20c40c45b90dd0c40c43260d10c40c415c15c0c40c43c73c70c40c20c40c415c0c41fd1fd0c4⟩,
⟨149,7,[w 156,w 0,w 6,w 3,w 2,w 1,w 4,w 5],hints 0x5ff69a6535ff6466ea69a6465ff6465ff6f615667f1861561565ce1711563b56461560c26700f00c20c25b80db0c20c23243240c20c21568696ea69a6ea69a6425ff6425ff64659e64657e6f915664a0c20c46710f20c40c45b90dd0c40c43263260c40c415c15c0c40c20c40c415c0c41fd1fd0c469a6ea69a6ea5ff6425ff6426046043c11563240c23240c27be5a93260c43260c4⟩,
⟨149,7,[w 0,w 6,w 3,w 10,w 2,w 1,w 4,w 5],hints 0x5ff69a6ea5ff6046a66a66045ff6046046a615667f1861561565ff1711563c11641566ea69a6ea69a6425ff6466046466045ce1560c26700f00c20c25b80db0c20c23240cf0c20c21567850c281d7810c26ea69a6ea69a8785ff7815ff6466046466048781565aa5aa78178164a0c20c46710f20c40c45b90dd0c40c43260d10c40c415c15c0c40c45d15d10c40c20c40c415c0c41fd1fd0c4⟩,
⟨149,7,[w 0,w 6,w 3,w 2,w 1,w 4,w 5,w 155],hints 0x69a69a5ff6426425ff5ff6f26535ff6046466466046046a66a66045ff6046046a61561566ea67f1866425ff6425ff6466046466040c26706700c20c26706700c20c25b80db0c20c23240cf0c20c267f7e88895a96ea7e26ea5a06425ff6425ff6466046466046f967f64a0c20c415c15c0c40c46716710c40c45b90dd0c40c43260d10c40c415c15c0c40c20c40c415c0c41fd1fd0c4⟩,
⟨149,7,[w 147,w 0,w 6,w 3,w 2,w 1,w 4,w 5],hints 0x5ff69a6f25ff6046a66a66045ff6046046a667667f69a6425ff6425ff6466046466040c26700f00c20c25b80db0c20c23240cf0c20c267f8385a069a5a769a6425ff6425ff6466046466046f967f64a0c20c46710f20c40c45b90dd0c40c43260d10c40c415c15c0c40c20c40c415c0c41fd1fd0c46ea69a6425ff6425ff64660464660415615679c0c25ae0c279c5ae5ae83815c0c415c0c4⟩,
⟨149,6,[w 0,w 3,w 2,w 1,w 958,w 4,w 5],hints 0x64269a6536426ea69a6ea69a5ff5ff6428bf6466a66a66466426466466a66046046466a615667f1861561565ce1711561566486481561563c11641560c26700f00c20c25b80db0c20c264a64a0c20c23240cf0c20c215664a0c20c46710f20c40c45b90dd0c40c41fd1fd0c40c43260d10c40c415c15c0c40c20c40c415c⟩,
⟨149,6,[w 298,w 0,w 6,w 2,w 1,w 4,w 5],hints 0x5ff69a6f25ff6046a66a66045ff6046046a615667f1861561565ce1711561563c116415664a69a6ea64a6415ff64a5ff64560464a6046481560c46710f20c40c45b90dd0c40c43260d10c40c415c15c0c40c41fd1fd0c40c26700f00c20c25b80db0c20c23240cf0c20c21568d30c20c264a97b0c20c40c20c415c⟩,
⟨149,6,[w 256,w 0,w 6,w 3,w 1,w 4,w 5],hints 0x5ff69a6f25ff6046a66a66045ff6046046a60c26700f00c20c25b80db0c20c23240cf0c264869a6ea6486405ff6485ff64460464860464a0c20c46710f20c40c45b90dd0c40c43260d10c40c20c40c415c0c41fd1fd0c415667f1861561565ce1711561563c11641561560c28d20c21566485aa15615c0c415c0c4⟩,
⟨149,6,[w 0,w 6,w 3,w 2,w 1,w 4,w 32],hints 0x5ff5ff65369a6046046a66ea60d60d6536a615667f1861561565ce1711561563c11641560c26700f00c20c25b80db0c20c23240cf0c20c215692b6ea69a6ea69a6537ed6534704a46a67ec6a664815664a0c20c46096090c40c45b90dd0c40c43260d10c40c415c15c0c40c20c40c415c0c41fd1fd0c4⟩,
⟨149,7,[w 0,w 6,w 3,w 2,w 28,w 1,w 4,w 5],hints 0x6ea69a6f269a69a6a66a66ea6a66f26af76d69a49369a5ff5ff60460415667f1861561565ce1711561563c11641561564927821560c26700f00c20c25b80db0c20c23240cf0c20c24917810c20c21567906ea69a6ea69a6f278c6f24724a46a659e6a65804ac48f57e64815664a0c20c46710f20c40c45b90dd0c40c43260d10c40c46096090c40c415c15c0c40c20c40c415c0c41fd1fd0c4⟩,
⟨149,8,[w 0,w 6,w 3,w 2,w 1,w 4,w 5],hints 0x76c5ff6ea5ff7626f269a69a76c6f26ea65376d5ff69a5ff76b60469a60475d6a66ea6a676b6a669a6a676d6046ea60476b6a65ff5ff76c6046f260476b6045ff6044946a66f26a676d1566ea15648e67f69a67f48c67f6ea18676d15669a1567821566421567825ce5ff5ce76c5ce64217148b1565ff15648915664615676b3c16043c176b3c164616448815660415676d0c26ea0c248567069a6704836706ea0f076d0c269a0c27810c26420c27815b85ff5b876c5b86420db4820c25ff0c24810c26460c276b32460432476b3246460cf4800c26040c25ae0c25ae0c25ae5ae1561565ae5ae5ae5ae76d5a06ea6ea47d5a569a69a47b4a46ea6ea76d5a069a69a47a4786426427815aa5ff5ff76c5aa6426424754735ff5ff46d4a464664676b59e60460476b59e64664646c4a46046045ae5ae5ae6487485a91561565ae5ae5ae64a7485a90c20c276d0c469a0c444a6716ea67143b67169a0f276d0c46ea0c44320c45ff0c476c5b96425b97485b95ff0dd7480c46420c44130c46040c476b32664632676b3266040d14040c46460c43d30c41560c437a15c37915c74a15c15615c74a0c474a0c432d15c0c20c22cf0c42ce0c47490c40c20c474915c74915c4690c42f30c44671fd5ac1fd4651fd45e1fd7490c45ac0c4⟩,
⟨149,5,[w 0,w 3,w 2,w 292,w 524,w 5],hints 0x5ff69a6535ff6046a66a66045ff6046046a664869a6f96481641646485ff3cf3cf64860464a69a6fa64a0cf0cf64a5ff33133164a60464864a64a59860966e6aa6090d10d16096423333336096465d35d360b6095bc5bc60a609⟩,
⟨149,5,[w 0,w 3,w 2,w 292,w 4,w 316],hints 0x5ff69a6535ff6046a66a66045ff6046046a61641646f96486425ff6485ff6466046486040cf0cf6fa64a6425ff64a5ff64660464a60464864a64a5980d10d16aa6095ff60960964260460960964660964860b60960964a60a609⟩,
⟨149,6,[w 123,w 0,w 3,w 2,w 292,w 4,w 5],hints 0x5ff69a6535ff6046a66a66045ff6046046a664869a6f96486425ff6485ff64660464860464a69a6fa64a6425ff64a5ff64660464a60464864a64a9016096aa6aa6095ff60960964260460960964660964860b60960964a60a60957869a49769a4ae5ff4965ff96460416416490a6480cf0cf90564a0d10d1⟩,
⟨149,6,[w 525,w 123,w 0,w 3,w 2,w 4,w 5],hints 0x5ff69a6535ff64869a6f96486425ff6485ff64a69a6fa64a6425ff64a5ff64864a64a95d6096aa6aa6095ff60960964260964860b60960964a60a6094f269a4a469a4b25ff4a45ff1561569646480c20c295f64a0c40c46046a66a66045ff6046046a660464664860460464664a60460960460964690a604⟩,
⟨149,6,[w 123,w 0,w 3,w 2,w 1,w 524,w 5],hints 0x5ff69a6535ff6046a66a66045ff6046046a664869a6f96486425ff6485ff64660464860464a69a6fa64a6425ff64a5ff64660464a60464864a64a9116096aa6aa6095ff60960964260460960964660964860b60960964a60a60958269a7c069a5a95ff4a46044966041711719106480db0db90f64a0dd0dd⟩,
⟨149,6,[w 1024,w 123,w 0,w 3,w 2,w 1,w 5],hints 0x6046a66a660464869a6f964864660464860464a69a6fa64a64660464a60464864a64a96b6096aa6aa60960460960964660964860b60960964a60a6094ae69a4b269a4b26044ae6041561568f96480c20c28ee64a0c40c45ff69a6535ff6045ff6046a65ff6426485ff5ff64264a5ff6095ff6096429145ff⟩,
⟨149,6,[w 123,w 0,w 3,w 2,w 1,w 4,w 316],hints 0x5ff69a6535ff6046a66a66045ff6046046a664869a6f96486425ff6485ff64660464860464a69a6fa64a6425ff64a5ff64660464a60464864a64a9196096aa6aa6095ff60960964260460960964660964860b60960964a60a60998669a4b25ff7c05ff4a46044976041866489326480f064a93064a0f2609⟩,
⟨149,6,[w 1038,w 123,w 0,w 3,w 2,w 1,w 4],hints 0x5ff6046046a66425ff6485ff6466046486046425ff64a5ff64660464a60464864a64a97d5ff60960964260460960964660964860b60960964a60a6094ae5ff5825ff4f26045786041561569866480c20c298164a0c40c469a5ff6535ff6a66046a660469a6486f964869a64a6fa64a6aa6096aa60993269a⟩,
⟨149,6,[w 123,w 0,w 11,w 2,w 1,w 4,w 5],hints 0x5ff69a6ea5ff6046a66a66045ff6046046a664869a6f96489ab5ff6485ff64660464860464a69a6fa64a6425ff64660464a60464864a64a8966096aa6aa6096006096096aa60460960964660964860b60960964a60a6090c26700f00c20c25ff0db0c20c23240cf0c20c21568f70c20c25b88ee0c20c40c4⟩,
⟨149,6,[w 123,w 0,w 3,w 10,w 1,w 4,w 5],hints 0x5ff69a6ea5ff6046a66a66045ff6046046a664869a6f96486425ff64660464860464a69a6fa64a9aa5ff64a5ff64660464a60464864a64a8966096aa6aa6096016096096aa60460960964660964860b60960964a60a60915667f1861561565ff1711561563c11641561565ce8f91560c20c28f81560c40c4⟩,
⟨149,7,[w 123,w 0,w 3,w 2,w 1,w 4,w 5],hints 0x5ff6ea5ff6f269a69a6f26ea6535ff69a5ff60469a6046a66ea6a66a669a6a66046ea6046a65ff5ff6046f26046045ff6046a66f26a66486ea6486f969a69a6f96ea6f964869a6488aa6426426485ff5ff64864264849f5ff5ff6f96466466486046046486466486f960460464a6ea64a6fa69a69a6fa6ea6fa64a69a64a8a964264264a5ff5ff64a64264a49e5ff5ff6fa64664664a60460464a64664a6fa60460484b64864864a7fd64a64a64864a74b74b74b60969a6096aa6ea6aa6aa69a6aa6096ea6096aa5ff5ff6096426096095ff6096aa6426424156046046096466096096046094076466466097fd6097fd6486487fd7fd60b60964860960984b60984b64a64a84b84b60a60964a6095a049d5a05a369a69a5a349c5a35a069a69a5a949b5a959f5ff5ff59f49a59f5a95ff5ff4a44994a459e60460459e49859e57e6046047807fd1565ac6481565ac84b5ac81964864877684b0c284b64a0c27a77fd7a781364a64a7a72b10c45a96090c4⟩,
⟨149,6,[w 525,w 0,w 3,w 2,w 9,w 4,w 5],hints 0x5ff69a6535ff6ea69a6ea69a6425ff6425ff64869a6f96486425ff6485ff15615664a69a6fa64a6425ff64a5ff0c20c264864a95d0c467134a0c40c45b93330c46090c40c46090c415c15c0c415c0c40c415c6046a66a66045ff6046046a660464664660460464664860460464664a6046090c40d10c4⟩,
⟨149,6,[w 0,w 3,w 2,w 9,w 1,w 4,w 316],hints 0x5ff69a6535ff6046a66a66045ff6046046a66ea69a6ea69a6425ff6425ff64660464660464869a6f96486425ff6485ff64660464860418664864a69a6fa64a6425ff64a5ff64660464a6040f064a64864a9190c40c40f26095ff6096096426046096096466090f20f260960964818b60960964a0f2609⟩
]
def nb32 : Array Node := #[
⟨149,7,[w 123,w 0,w 3,w 2,w 9,w 1,w 4,w 5],hints 0x5ff69a6535ff6046a66a66045ff6046046a66ea69a6ea69a6425ff6425ff64660464660464869a6f96486425ff6485ff6466046486047fd64864a69a6fa64a6425ff64a5ff64660464a60484b64a64864a74b6096aa6aa6095ff6096096426046096096466092b184b6096488ce60960964a8d06097bb69a4a269a7a65ff7ba5ff4a16047b96045ac5a97a86487a76487a764a7a764a0c40c4⟩,
⟨149,7,[w 85,w 0,w 3,w 2,w 9,w 1,w 4,w 5],hints 0x5ff69a6535ff6046a66a66045ff6046046a66ea69a6ea69a6425ff6425ff64660464660464869a6f96486425ff6485ff6466046486047fe64864a69a6fa64a6425ff64a5ff64660464a6047fe64a64864a7fe0c46710f20c40c45b90dd0c40c43260d10c47a70c42b10c415c15c0c415c0c40c415c69a6ea69a6ea5ff6425ff6426046466046465ac5a97a96487a964a6090c4⟩,
⟨149,7,[w 822,w 0,w 3,w 2,w 9,w 1,w 4,w 5],hints 0x5ff69a6535ff6046a66a66045ff6046046a66ea69a6ea69a6425ff6425ff64660464660464869a6f96486425ff6485ff64660464860415615664a69a6fa64a6425ff64a5ff64660464a6040c20c264864a84d6096aa6aa6095ff6096096426046096096467a75ac6096096487a860960964a7a76096ea69a6ea69a6425ff6425ff64660464660484b5a96487a86487a864a7a764a7a70c40c4⟩,
⟨149,6,[w 0,w 3,w 2,w 9,w 1,w 4,w 150],hints 0x5ff6426425ff6046466a66045ff6046046a66ea69a6ea69a6425ff6425ff57e6047dd6046ea64864869a6425ff6485ff65560464860415615664a64a6fa69a6425ff6425ff6566046fe6040c20c26486fa9230c43263260c40c45b90dd0c40c43263260c46090c40c46090c415c15c0c415c0c40c415c⟩,
⟨149,7,[w 0,w 138,w 3,w 2,w 9,w 1,w 4,w 5],hints 0x5ff69a6535ff6046a66a66045ff6046046a66ea69a6ea69a6425ff6425ff57e60459e60464869a6f96486425ff6485ff6f96046486041561566ea69a6fa69a6425ff6425ff6fa6046fe0c20c26486fa7737bb69a4a969a6425ff6425ff6466048115a96486f96486f964a64a0c46710f20c40c45b90dd0c40c43263260c46090c40c46090c415c15c0c415c0c40c415c0c43263260c4⟩,
⟨149,7,[w 153,w 0,w 3,w 2,w 9,w 1,w 4,w 5],hints 0x5ff69a6535ff6466ea69a6465ff6465ff6f66ea69a6ea69a6425ff6425ff64659e64657e64869a6f96486425ff6485ff6466486486f91561566ea69a6fa69a6425ff6425ff6456466fa0c20c26486fa8690c46710f20c40c45b90dd0c40c43260d10c46090c40c46090c415c15c0c415c0c40c415c69a6ea69a6ea5ff6425ff6426046045ae8697be5ae5ae6487be64864a64a3c70c43c70c4⟩,
⟨149,6,[w 0,w 198,w 2,w 9,w 1,w 4,w 5],hints 0x5ff69a6ea5ff6046a66a66045ff6046046a60c26700f00c20c25b80db0c20c23240cf0c264869a6f96489af5ff6485ff6466046486041560c264a6fa69a64a5ff64a5ff8ca60464a6046fa0c264a0c28ee64864a64a8b15b96dc69a5b95ff5b90dd0dd5b96236045b90c25b90c260a5b95cf5d25b90c40c4⟩,
⟨149,5,[w 0,w 11,w 2,w 9,w 1,w 32],hints 0x6046045ff6ea0c25ff0f00c20c23240cf0c26ea5ff6485ff65564864860d1560c26425ff64a5ff64e64a64a60d5b80c264864a64a9b20c46096090c40c43260d10c40c20c40c46090c415c0c70c40c45b90dd0c4⟩,
⟨149,6,[w 0,w 11,w 2,w 9,w 28,w 1,w 5],hints 0x69f6a66a66ea5ff69a4b15ff6046040c26700f00c20c23240cf0c20c25ff7c80c264869a6f96486f96486486a66f95ff6485ff1560c264a69a6fa64a6fa64a64a6a66425ff64a5ff5b80c264864a64a8a30c46710f20c40c43260d10c40c46096090c40c20c40c46090c415c0c70c40c45b90dd0c4⟩,
⟨149,7,[w 0,w 11,w 2,w 9,w 1,w 4,w 5],hints 0x5ff6ea5ff7b869a69a7ba6ea6ea5ff69a5ff60469a6046a66ea6a66a669a6a66046ea6046a65ff5ff6047ba6046045ff6046a64b36a60c26ea0c267069a6706706ea0f00c269a0c20c27c80c281a5ff5ff7c87c80db0c25ff0c20c26460c23246043243246460cf0c26040c26486ea6486f969a69a6f96ea6f964869a6488d38d38d36485ff5ff6487c86487855ff5ff6f96466466486046046486466486f96046047858771566480c20c264a6ea64a6fa69a69a6fa6ea6fa64a69a64a7c87c864264a5ff5ff6fa64664664a60460464a64664a6fa60460481d81a5b864a0c20c281d64864864a8d364a64a64864a7857857850c469a0c46716ea67167169a0f20c46ea0c40c45ff0c45b97ba5b95b95ff5b90c48ca0c40c46040c43266463263266040d10c46460c46090c20c20c42b40c40c40c20c460949e6090c43d50c415c64815c15c8cb0c70c46480c40c430e0c45b964a5b95b94af5b90c464a0c4⟩,
⟨149,7,[w 0,w 11,w 3,w 2,w 9,w 1,w 4,w 5],hints 0x5ff69a6ea5ff6046a66a66045ff6046046a66ea69a6ea69a5aa5ff7c85ff64660464660464869a6f96488d35ff6485ff6466046486041561566ea69a6ea69a7c85ff7c86466046466040c20c26487857856ea69a6ea69a6425ff64660464660481a5a96487c964878564a64a0c46710f20c40c45b95b90c40c43260d10c46090c40c46090c415c15c0c415c0c40c415c0c45b95b90c4⟩,
⟨149,7,[w 0,w 3,w 2,w 9,w 1,w 4,w 5,w 157],hints 0x69a69a5ff6426425ff5ff6f26535ff6046466466046046a66a66045ff6046046a68895ae7e85ae6ea5a66ea5a06425ff6425ff6466046466048896486485ae6486f96f96486425ff6485ff64660464860415615664a64a6ea6fa6596425ff6425ff6466046466046706706486fa7e815c0c40c415c0c46710f20c40c45b90dd0c40c43260d10c46090c40c46090c415c15c0c415c0c40c415c⟩,
⟨149,7,[w 148,w 0,w 3,w 2,w 9,w 1,w 4,w 5],hints 0x5ff69a6f25ff6046a66a66045ff6046046a65a069a7e269a6425ff6425ff64660464660464869a6f96486425ff6485ff6466046486041561566e96fa69a6425ff6425ff6466046466046706706486fa8380c46716710c40c45b90dd0c40c43260d10c46090c40c46090c415c15c0c415c0c40c415c6ea69a6425ff6425ff64660464660479c5a96486f96486f964a64a0c415c0c415c⟩,
⟨149,6,[w 0,w 3,w 2,w 9,w 1,w 4,w 154],hints 0x5ff6426425ff6046466a66045ff6046046a66ea69a6ea69a6425ff6425ff57e6047e96046486486f969a6425ff6425ff6556046fd6041561566ea64a64a69a6425ff64a5ff65660464a6040c20c26f964a9230c43c73c70c40c45b90dd0c40c43260d10c46090c40c46090c415c15c0c415c0c40c415c⟩,
⟨149,7,[w 0,w 3,w 134,w 2,w 9,w 1,w 4,w 5],hints 0x5ff69a6535ff6046a66a66045ff6046046a66ea69a6ea69a6425ff6425ff57e60459e6046ea69a6f969a6425ff6425ff6f96046fd1561567bb69a4bd69a6425ff6425ff6466048115a964864864a69a6fa64a6425ff64a5ff6fa60464a6040c20c26f964a7736fa64a64a6fa0c46710f20c40c45b90dd0c40c43260d10c46090c40c46090c415c15c0c40c43c73c70c415c0c40c415c⟩,
⟨149,7,[w 156,w 0,w 3,w 2,w 9,w 1,w 4,w 5],hints 0x5ff69a6535ff6466ea69a6465ff6465ff6f66ea69a6ea69a6425ff6425ff64659e64657e6ea69a6f969a6425ff6425ff6446466f915615664a69a6fa64a6425ff64a5ff64664a64a6fa0c20c26f964a8690c46710f20c40c45b90dd0c40c43263260c46090c40c46090c415c15c0c415c0c40c415c69a6ea69a6ea5ff6425ff6426046045ae8697be5ae6486485ae64a7be64a3260c43260c4⟩,
⟨149,6,[w 0,w 3,w 170,w 9,w 1,w 4,w 5],hints 0x5ff69a6ea5ff6046a66a66045ff6046046a615667f1861561565ce1711561563c11641566486f969a6485ff6485ff8cc6046486046f91566481568f964a69a6fa64a9ae5ff64a5ff64660464a6040c20c264864a64a8b15d16d769a5d15ff5d11761765d16216045d11565d115660b0c40c45ba5ba5d25d1⟩,
⟨149,5,[w 0,w 3,w 10,w 9,w 1,w 32],hints 0x6046045ff6ea1565ff1861561563c11641566425ff6485ff64d64864860d5ce1566ea5ff64a5ff65664a64a60d0c20c264864a64a9b20c46096090c40c43262040c41560c40c46090c45d11760c40c70c40c415c⟩,
⟨149,6,[w 0,w 3,w 10,w 9,w 28,w 1,w 5],hints 0x69f6a66a66ea5ff69a4c55ff60460415667f1861561563c11641561565ff8d215664869a6f96486f96486486a66425ff6485ff5ce15664a69a6fa64a6fa64a64a6a66fa5ff64a5ff0c20c264864a64a8a30c46715c00c40c43262040c40c46096090c41560c40c46090c45d11760c40c70c40c415c⟩,
⟨149,7,[w 0,w 3,w 10,w 9,w 1,w 4,w 5],hints 0x5ff6ea5ff7b869a69a7ba6ea6ea5ff69a5ff60469a6046a66ea6a66a669a6a66046ea6046a65ff5ff6047ba6046045ff6046a64c76a61566ea15667f69a67f67f6ea18615669a1561568d215681b5ff5ff7c97c91711565ff1561566461563c16043c13c16461641566041566486ea6486f969a69a6f96ea6f964869a6487c97c96426485ff5ff6f96466466486046046486466486f960460481d81b5ce64815615664a6ea64a6fa69a69a6fa6ea6fa64a69a64a8d28d28d264a5ff5ff64a7c964a7855ff5ff6fa64664664a60460464a64664a6fa6046047858780c264a1560c28d264864864a81d64a64a64864a7857857850c469a0c46716ea67167169a2260c46ea0c40c45ff0c45b97ba5b95b95ff2110c48cc0c40c46040c43266463263266042040c46460c46091561560c42b60c40c41560c460949f6090c43b30c45d16485d15d14c35d10c46480c415c32e0c70c464a0c40c48cd0c415c64a15c⟩,
⟨149,7,[w 0,w 3,w 10,w 2,w 9,w 1,w 4,w 5],hints 0x5ff69a6ea5ff6046a66a66045ff6046046a66ea69a6ea69a7815ff7c95ff6466046466046ea69a6ea69a7c95ff7c96466046466041561566ea69a6ea69a6425ff64660464660481b5a964864864a69a6fa64a8d25ff64a5ff64660464a6040c20c278564a7857c864a64a7850c46710f20c40c45b90dd0c40c43260d10c46090c40c46090c415c15c0c40c45d15d10c415c0c40c415c⟩,
⟨149,7,[w 0,w 3,w 2,w 9,w 1,w 4,w 5,w 155],hints 0x69a69a5ff6426425ff5ff6f26535ff6046466466046046a66a66045ff6046046a68895ae7e85ae6ea5a86ea5a06425ff6425ff6466046466046486486ea6f96586425ff6425ff64660464660467f67f88964a64a5ae64a6fa6fa64a6425ff64a5ff64660464a6040c20c26f964a7e80c415c15c0c40c46716710c40c45b90dd0c40c43260d10c46090c40c46090c415c15c0c415c0c40c415c⟩,
⟨149,7,[w 147,w 0,w 3,w 2,w 9,w 1,w 4,w 5],hints 0x5ff69a6f25ff6046a66a66045ff6046046a65a069a83169a6425ff6425ff6466046466046e86f969a6425ff6425ff64660464660467f67f64a69a6fa64a6425ff64a5ff64660464a6040c20c26f964a8380c46710f20c40c45b90dd0c40c43260d10c46090c40c46090c415c15c0c415c0c40c415c6ea69a6425ff6425ff64660464660479c5a964864864a6fa64a6fa15c0c415c0c4⟩,
⟨149,6,[w 0,w 3,w 2,w 9,w 1,w 4,w 796],hints 0x5ff6426425ff6046466a66045ff6046046a66ea69a6ea69a6425ff6425ff57e60492c6046ea64864869a6425ff6485ff6556046486041561566ea64a64a69a6425ff64a5ff65660464a6040c20c264864a9230c43263260c40c45b90dd0c40c43263260c46090c40c46090c415c15c0c415c0c40c415c⟩,
⟨149,7,[w 0,w 3,w 2,w 795,w 9,w 1,w 4,w 5],hints 0x5ff69a6535ff6046a66a66045ff6046046a66ea69a6ea69a6425ff6425ff57e6047b97bb69a4d169a6425ff6425ff6466048115a964869a6f96486425ff6485ff6f96046486041561566f96486486f964a69a6fa64a6425ff64a5ff6fa60464a6040c20c26fa64a64a6fa64864a7730c46710f20c40c45b90dd0c40c43263260c46090c40c46090c43263260c40c415c15c0c415c0c40c415c⟩,
⟨149,7,[w 50,w 0,w 3,w 2,w 9,w 1,w 4,w 5],hints 0x5ff69a6535ff6466ea69a6465ff6465ff6f66ea69a6ea69a6425ff6425ff7b964657e64869a6f96486425ff6485ff6466486486f915615664a69a6fa64a6425ff64a5ff64664a64a6fa0c20c264864a8690c46710f20c40c45b90dd0c40c43260d10c46090c40c46090c415c15c0c415c0c40c415c69a6ea69a6ea5ff6425ff6426046047be5a97be6487be64a6090c46090c4⟩,
⟨149,7,[w 0,w 3,w 2,w 870,w 9,w 1,w 4,w 5],hints 0x5ff69a6ea5ff6046a66a66045ff6046046a66ea69a6ea69a5aa5ff7c86466046466046ea69a6ea69a6425ff64660464660481a5a964869a6f96487c95ff6485ff6466046486041561567c96486487c964a69a6fa64a7c85ff64a5ff64660464a6040c20c27c864a64a7c864864a7850c46710f20c40c45b95b90c40c43260d10c46090c40c46090c45b95b90c40c415c15c0c415c0c40c415c⟩,
⟨149,7,[w 0,w 3,w 2,w 9,w 1,w 4,w 5,w 672],hints 0x69a69a5ff6426425ff5ff6f26535ff6046466466046046a66a66045ff6046046a68895a96ea5a67bb6425ff6425ff6466046466048896486486f96f96486425ff6485ff64660464860467f64888964a64a6fa6fa64a6425ff64a5ff64660464a60467064a64864a7e86090c40c46090c46710f20c40c45b90dd0c40c43260d10c46090c40c46090c415c15c0c415c0c40c415c⟩,
⟨149,7,[w 786,w 0,w 3,w 2,w 9,w 1,w 4,w 5],hints 0x5ff69a6f25ff6046a66a66045ff6046046a67bb5a669a6425ff6425ff64660464660464869a6f96486425ff6485ff64660464860467f64864a69a6fa64a6425ff64a5ff64660464a60467064a64864a8380c46716710c40c45b90dd0c40c43260d10c46090c40c46090c415c15c0c415c0c40c415c6ea69a6425ff6425ff64660464660479c5a96486f96486f964a6fa64a6fa0c46090c4609⟩,
⟨149,6,[w 784,w 0,w 3,w 2,w 1,w 4,w 5],hints 0x5ff69a6f25ff6046a66a66045ff6046046a664869a6f96486315ff6485ff63360464860464a69a6fa64a61e5ff64a5ff62060464a60464864a64a9520c46710f20c40c45b90dd0c40c43260d10c40c415c15c0c415c0c40c415c6ea69a6ea69a6f25ff6425ff9626046466041561566f96480c20c26fa64a0c46090c4609⟩,
⟨149,6,[w 0,w 3,w 2,w 9,w 1,w 4,w 32],hints 0x5ff5ff65369a6046046a66ea60d60d6536a66ea69a6ea69a6537ed6539274a46a67ec6a66ea64864869a6516486484c56556486486a61561566ea64a64a69a65264a64a4b165664a64a6a60c20c264864a92b0c46096090c40c45b90dd0c40c43260d10c46090c40c46090c415c15c0c415c0c40c415c⟩,
⟨149,7,[w 0,w 3,w 2,w 9,w 28,w 1,w 4,w 5],hints 0x6ea69a6f269a69a6a66a66ea6a66f26af7bb69a4df69a5ff5ff6046046ea69a6ea69a6f259f6f278c4a46a659e6a65aa4dd7c878c64869a6f96486f26486484c76f96486486a66f96486486f915615664a69a6fa64a6f264a64a4b36fa64a64a6a66fa64a64a6fa0c20c264864a7900c46710f20c40c45b90dd0c40c43260d10c40c46096090c46090c40c46090c415c15c0c415c0c40c415c⟩
]
def nb33 : Array Node := #[
⟨149,8,[w 0,w 3,w 2,w 9,w 1,w 4,w 5],hints 0x7ba5ff6ea5ff7b86f269a69a7ba6f26ea6537bb5ff69a5ff7b960469a6047b76a66ea6a67b96a669a6a67bb6046ea6047b96a65ff5ff7ba6046f26047b96045ff6044e16a66f26a67bb5a06ea6ea4db4a469a69a4d95a66ea6ea7bb5a069a69a7c85aa6426427ba59f5ff5ff7ba59f6426424d75aa5ff5ff4d54a46466467b959e6046047b959e6466464d34a46046047bb6486ea6484cf6f969a69a4cd6f96ea6f97bb64869a6487c97c96426427c96485ff5ff7ba6486426484cb4c95ff5ff4c16f96466467b96486046047b96486466484bf6f96046045ae5ae5ae1567a66485a91567bb64a6ea64a4bb6fa69a69a4b96fa6ea6fa7bb64a69a64a7c87c86426427c864a5ff5ff7ba64a64264a4b74b55ff5ff4ad6fa6466467b964a6046047b964a64664a4ab6fa6046045ae5ae5ae0c27a664a5a90c25ae5ae6486485ae64a5ae64a5ae5ae5ae5ae7bb0c469a0c444c6716ea67143d67169a0f27bb0c46ea0c44340c45ff0c47ba5b96425b97a65b95ff0dd7a60c46420c44160c46040c47b93266463267b93266040d14080c46460c44a76095ac6094a50c42b70c47a70c45ac0c44a36094a06093d80c43d60c437b15c64815c7a815c7a815c7a80c46480c433215c33015c2d00c464a0c47a70c47a70c47a715c64a15c⟩,
⟨149,7,[w 0,w 3,w 626,w 2,w 1,w 4,w 5],hints 0x5ff6ea5ff6f269a69a6f26ea6535ff69a5ff60469a6046a66ea6a66a669a6a66046ea6046a65ff5ff6046f26046045ff6046a66f26a61566ea15667f69a67f67f6ea18615669a1561566421565ce5ff5ce5ce6421711565ff1561564a41563c16043c13c17a31641566041565a069a69a5a46ea6ea5a469a69a5a06ea6ea4a45ff5ff5a96f26f25a95ff5ff4a46f26f25ac6046047cf7a364687d6046045ac8095ac4a81561565ad6f96f95ad1561565846f96f90c26ea0c267069a6706706ea0f00c269a0c20c26420c25b85ff5b85b86420db0c25ff0c20c24a40c23246043243247a30cf0c26040c20c26480c26fa1561566fa6486480c21560c26fa7c264a0c28090c20c286f0c26fa75a6fa32669a3266bb6ea6bb6bb69a69a3266ea3263265ff3266236426236235ff5ff3266423267a36046043267a33263266040d17a34a40d132615615646164846146115615632664832657e75a0c43265a90c48090c20c23266fa3263260c20c28096fa3ca⟩,
⟨149,7,[w 539,w 0,w 3,w 2,w 1,w 4,w 5],hints 0x5ff6ea5ff6f269a69a6f26ea6535ff69a5ff60469a6046a66ea6a66a669a6a66046ea6046a65ff5ff6046f26046045ff6046a66f26a66486ea64873e69a69a73e6ea6ea64869a64896d6426426485ff5ff6486426484a45ff5ff8614a46446486046046488616488616046040c26ea0c267069a6706706ea0f00c269a0c20c26420c25b85ff5b85b86420db0c25ff0c20c24a40c23246043243248610cf0c26040c20c26480c26fa81145a6fa6486480c28110c20c469a0c46716ea67167169a0f20c46ea0c40c45ff0c45b96425b95b95ff0dd0c46420c40c46040c43268613263266040d10c44a40c40c43db0c415c64815c15c94a15c0c46480c415c0c20c20c46fa0c40c40c20c415c6fa15c5a06ea6ea5a769a69a5a76ea6ea5a069a69a4a46f26f281a5ff5ff7c86f26f24a45ff5ff5ae8115ae80f6046047bc8616465ae60460477357e1565a96481567736fa6fa8480c20c27a66fa64a8110c20c27a715c15c4a80c40c458415c15c84b0c40c4⟩,
⟨149,7,[w 0,w 3,w 2,w 1,w 4,w 150],hints 0x9245ff6ea5ff59264269a6429246426ea6425925ff69a5ff7dd60469a6047dd6a66ea6467dd6a669a6a67dd6046ea6047dd6a65ff5ff7dd6046f26047dd6045ff6047dd6a66f26a64a41566ea1567c664869a6484a46486ea6484a415669a1569201566421569205ce5ff5ce9245ce6421715921565ff1567dd1564a41567dd3c16043c17dd3c17dd1647dd15660415677e0c26ea0c27dd67069a3247dd6706ea0f07dd0c269a0c29270c26420c29275b85ff5b89245b86420db5920c25ff0c27dd0c24a40c27dd6596046047dd6597dd0cf7dd0c26040c29230c26480c29236fa1561564a96fa64864847f0c21560c24a40c469a0c44a43266ea3267bf32669a3264a40c46ea0c45920c45ff0c49245b96425b991a5b95ff0dd91a0c46420c47dd0c46040c47dd3267dd3267dd3266043267dd0c44a40c43dc0c41560c437e15c64815c91c15c15615c91c0c46480c433415c0c20c22d10c46fa0c491b0c40c20c491b15c6fa15c⟩,
⟨149,8,[w 0,w 138,w 3,w 2,w 1,w 4,w 5],hints 0x77d5ff6ea5ff5786f269a69a77d6f26ea65377e5ff69a5ff59e60469a60459e6a66ea6a659e6a669a6a659e6046ea60459e6a65ff5ff59e6046f260459e6045ff60459e6a66f26a677e1566ea15657867f69a67f57867f6ea18677e15669a1567701566421567705ce5ff5ce77d5ce6421714a41565ff15659e1564a415659e3c16043c159e3c159e16459e15660415677e0c26ea0c257867069a6705786706ea0f077e0c269a0c278c0c26420c278c5b85ff5b877d5b86420db4a40c25ff0c259e0c24a40c259e59e60460459e59e59e0cf7730c26480c27736fa1561564ab6fa6486484800c21560c277e5a05785a05785a169a69a5785784a44e977e5a069a69a4a44a464264278c5aa5ff5ff77d5aa64264257e4a45ff5ff59e59e4a46467575a96046044a44e76486487735ae1561564a45ae64864857e4a415615659e59e59e3247575a90c20c277e0c469a0c45786716ea67157867169a0f277e0c46ea0c44a40c45ff0c477d5b96425b97575b95ff0dd7570c46420c459e0c46040c459e32659e32659e32660432659e0c44a40c43de0c41560c437f15c64815c75b15c15615c75b0c46480c433515c0c20c22d20c46fa0c475a0c40c20c475a15c6fa15c57e0c44a40c44a43265ac3264a43264e532675a0c45ac0c4⟩,
⟨149,6,[w 0,w 3,w 2,w 809,w 1,w 4,w 5],hints 0x5ff69a6535ff6466ea69a6465ff6465ff6f66ea69a6ea69a6425ff6425ff64690e60460415667f1861561565ce1711561563b56461563c11560c26700f00c20c25b80db0c20c231764a0c23240c20c29480c215664a0c215c68218b15c15c5d117615c15c3c716915c0c40c415c60915615c15c0ca0c21fd0c215c⟩,
⟨149,7,[w 828,w 0,w 3,w 2,w 1,w 4,w 5],hints 0x5ff6ea5ff6f269a69a6f26ea6535ff69a5ff64669a6467406ea6ea74569a69a6466ea6467455ff5ff6466f26466465ff5ff4a46f26f61566ea15667f69a67f67f6ea18615669a1561566421565ce5ff5ce5ce6421711565ff1561566461563c17453c13c16463c11564a41560c26ea0c267069a6706706ea0f00c269a0c20c26420c25b85ff5b85b86420db0c25ff0c20c26460c264a74531764a64664a0c25880c20c26480c264a15615664a64864a0c21560c23c769a3c76aa6ea6aa6aa69a6aa3c76ea3c73c75ff3c76096426096095ff6093c76423c77455883b93c76463c73c77453c77456466466091561563c76483c73c71561566096486093c70c20c27b664a64a7b60c20c23c764a3c75a07405a05a369a69a5a35885a35a069a69a5a95885a959f5ff5ff59f58859f5a95ff5ff5ac7b65ac7cf64664687d7456045ac6466045ad15615657e3c13c14ed1561565ad3c13c17760c20c27b664a32485c0c20c281364a64a85c5880c45a93c70c4⟩,
⟨149,6,[w 580,w 0,w 3,w 2,w 1,w 4,w 5],hints 0x5ff69a6535ff6466ea69a6465ff6465ff6f63c169a6f93c13c15ff6483c16463c11641640c26700f00c20c25b80db0c20c231764a0c20c23c164a0c20c46710f20c40c45b90dd0c40c43260d10c40c46480ca0c40c20c40c464a69a6ea69a6ea5ff6425ff6426046049076461561563c16489440c23240c215c0c4⟩,
⟨149,7,[w 0,w 3,w 2,w 514,w 1,w 4,w 5],hints 0x5ff6ea5ff6f269a69a6f26ea6535ff69a5ff64669a64680a6ea6ea80c69a69a6466ea64680c5ff5ff6466f26466465ff5ff4a46f26f65a069a69a5a857e5a85a869a69a5a080a5a08775ff5ff59f57e59f59f5ff5ff78157e7815ae64660480f80c6047bc6466465ae7be5ae3c16ea3c180a69a69a80a6ea6ea3c169a3c13c16423c19185ff5ff90d6426423c15ff3c180c6466463c180c3c13c164616480c57e16457e8691563c15a91560c26ea0c267069a6706706ea0f00c269a0c20c26420c25b85ff5b85b86420db0c25ff0c20c26460c264a80c31764a64664a0c257e0c20c28690c264a7f964a64a7be3240c27480c20c27be0c264a3c13c164a7be64a0c23c10c20c469a0c46716ea67167169a0f20c46ea0c40c45ff0c45b96425b95b95ff0dd0c46420c40c44a40c432664632632680c0d10c46460c40c47490c415c57e15c15c7fc15c0c44f10c40c43c10c415c38115c15c3c115c0c48fe0c415c0c20c20c464a0c40c40c20c415c64a15c⟩,
⟨149,8,[w 153,w 0,w 3,w 2,w 1,w 4,w 5],hints 0x8745ff6ea5ff5786f269a69a8746f26ea6538755ff69a5ff59e64669a64659e5786ea6ea59e59e69a69a59e6466ea64659e59e5ff5ff59e6466f264659e6465ff5ff59e4a46f26f68751566ea15657867f69a67f57867f6ea18687515669a1568661566421568665ce5ff5ce8745ce6421714a41565ff15659e15664615659e3c159e3c159e3c16463c159e1564a41568750c26ea0c257867069a6705786706ea0f08750c269a0c28200c26420c28205b85ff5b88745b86420db4a40c25ff0c259e59e59e31759e59e64664659e0c24a40c28690c26480c28696fa1561564ad6fa6486484810c21560c28750c469a0c45786716ea67157867169a0f28750c46ea0c44a40c45ff0c48745b96425b98595b95ff0dd8590c46420c459e0c44a40c459e32664632659e32659e0d159e0c46460c43e10c41560c438215c64815c85d15c15615c85d0c46480c433715c0c20c22d30c46fa0c485c0c40c20c485c15c6fa15c8755a069a69a5785a16ea6ea57857869a69a8755a06ea6ea4a45aa5ff5ff87459f64264287459f5ff5ff8205aa64264259e59e4a46048595a96466044a45ae3c13c14a44a41561564a44f33c13c18695ae15615659e59e59e3248595a90c20c24a44ef3c73c785c5ac0c40c44a45ac3c73c74a44a40c40c4⟩,
⟨149,4,[w 0,w 3,w 171,w 1,w 32],hints 0x6046045ff6ea1565ff6481561563c11641560c25ff5bf0c20c23240cf0c20c21566480c20c46096090c40c43260d10c40c415c1560c40c20c40c45d2⟩,
⟨149,5,[w 0,w 3,w 171,w 28,w 1,w 5],hints 0x69f6a66a66ea5ff69a4f75ff60460415667f5d61561563c11641561565ff6481560c26705bf0c20c23240cf0c20c25ff57a0c20c21566480c20c46715c00c40c43260d10c40c46096090c40c415c1560c40c20c40c45d2⟩,
⟨149,6,[w 0,w 3,w 171,w 1,w 4,w 5],hints 0x5ff6ea5ff8a569a69a8b46ea6ea5ff69a5ff60469a6046a66ea6a66a669a6a66046ea6046a65ff5ff6048b46046045ff6046a64f96a61566ea15667f69a67f67f6ea18615669a1561565801565ce5ff5ce5ce8bb1711565ff1561566461563c16043c13c16461641566041560c26ea0c267069a6706706ea0f00c269a0c20c29580c25b85ff5b85b88af0db0c25ff0c20c26460c23246043243246460cf0c26040c20c26480c25801561568b96486480c21560c20c469a0c46716ea67167169a0f20c46ea0c40c45ff0c45b99585b95b95ff0dd0c457a0c40c46040c43266463263266040d10c46460c40c41560c45f164815c5f11561560c46480c46090c20c20c49540c40c40c20c460957a5d2⟩,
⟨149,6,[w 0,w 3,w 171,w 2,w 1,w 4,w 5],hints 0x5ff69a6ea5ff6046a66a66045ff6046046a66ea69a6ea69a74e5ff8bb5ff6466046466046ea69a6ea69a6425ff7c75ff6466046466041561560c26700f00c20c25b80db0c20c23240cf0c20c25808b10c20c264a8ee0c20c46710f20c40c45b90dd0c40c43260d10c40c45f10ca0c40c415c5f10c40c20c40c45d2⟩,
⟨149,5,[w 0,w 3,w 198,w 2,w 1,w 32],hints 0x6046045ff6ea1565ff6481561563c11641565ff6425ff8c560d64f60d6f61566511564f70c25ff5bf0c20c23240cf0c20c21566480c264a0c20c29b00dd6235ff0dd3333336230dd1562111560dd0c40c40c20dd0c25d2⟩,
⟨149,6,[w 0,w 3,w 198,w 2,w 28,w 1,w 5],hints 0x69f6a66a66ea5ff69a4ff5ff60460415667f5d61561563c11641561565ff64815669a6f269a79f6a659e6a66f65ff6425ff6f21566f21564f90c26705bf0c20c23240cf0c20c25ff7c30c20c21566480c264a0c20c278b0dd66c69a0dd3333336230dd0dd6235ff0dd1562111560dd0c40c40c20dd0c25d2⟩,
⟨149,7,[w 0,w 3,w 198,w 2,w 1,w 4,w 5],hints 0x5ff6ea5ff7a269a69a7a46ea6ea5ff69a5ff60469a6046a66ea6a66a669a6a66046ea6046a65ff5ff6047a46046045ff6046a65016a61566ea15667f69a67f67f6ea18615669a1561568ec1565ce5ff5ce5ce7a41711565ff1561566461563c16043c13c16461641566041565a069a69a5a457a5a45a469a69a5a057a5a086f5ff5ff5a986f6425a95ff5ff7767c377657a60460459e57a59e59e6046044a457a4a457a15615681557a8157c41561564fd57a4fb0c26ea0c267069a6706706ea0f00c269a0c20c286f0c25b85ff5b85b87c30db0c25ff0c20c26460c23246043243246460cf0c26040c20c26480c28ed1561564af6486480c21560c28167c264a0c25a90c20c286f0c286f5a95a95b969a5b96dc6ea6dc6dc69a69a5b96ea5b986f5ff5ff5b986f5b95b95ff0dd86f86f0dd5b96045b96236466236236046045b96465b95b91561565f16485f15f11561565b96485b957a7760c45b95a90c48160c20c25b98165b95b90c20c28168165d2⟩,
⟨149,6,[w 0,w 11,w 3,w 171,w 1,w 4,w 5],hints 0x5ff69a6ea5ff6046a66a66045ff6046046a615667f1861561565ce1711561563c11641560c26700f00c20c25ff0db0c23240cf0c20c21566480c26ea69a6ea69a9585ff6466046466046481566481565b80c20c46710f20c40c45b95b90c40c43260d10c40c415c1560c40c20c40c46090c45b95b90c4⟩,
⟨149,7,[w 0,w 11,w 3,w 198,w 2,w 1,w 4,w 5],hints 0x5ff69a6ea5ff6046a66a66045ff6046046a615667f1861561565ce1711561563c116415669a59769a7975ff7765ff77660477c6044a415677a1565050c26700f00c20c25ff0db0c23240cf0c20c21566480c28140c20c27766ea69a6ea69a86f5ff6466046466046481566481565a95a95b80c25b96dc69a5b95ff5b95b998d5b96236045b91565f11565b90c40c40c25b90c293b57a5b986f⟩,
⟨149,7,[w 587,w 0,w 11,w 3,w 2,w 1,w 4,w 5],hints 0x5ff69a6ea5ff6046a66a66045ff6046046a615667f1861561565ce1711561563c11641560c26700f00c20c25ff0db0c23240cf0c20c21566480c26ea69a6ea69a6425ff64660464660464815664815664a0c25b96dc69a5b95ff5b95b97765b96236045b91565f11565b90c25b90c27797765b95a969a6ea69a6ea5ff7765ff7766046466046461566481566480c28140c25aa86f5a90c40c4⟩,
⟨149,7,[w 31,w 0,w 11,w 3,w 2,w 1,w 4,w 5],hints 0x5ff69a6ea5ff6046a66a66045ff6046046a615667f1861561565ce1711561563c11641560c26700f00c20c25ff0db0c23240cf0c20c21566480c26ea69a6ea69a8705ff6466046466046481566481565b80c20c46710f20c40c45d11760c40c43260d10c40c415c15c0c40c20c40c415c77657a0c46ea69a6ea69a7775ff6466046466046481566481567770c25a95a95b90c4⟩,
⟨149,7,[w 0,w 27,w 11,w 3,w 2,w 1,w 4,w 5],hints 0x5ff69a6ea5ff6046a66a66045ff6046046a615667f1861561565ce1711561563c11641560c26700f00c20c25ff0db0c23240cf0c20c21567850c26ea69a6ea69a7815ff6466046466045801567825b80c26ea69a6ea69a8775ff6466046466046481568770c28775a90c46710f20c40c45b95b90c40c43260d10c40c415c15c0c40c20c40c415c0c45b95b90c40c45f15f10c4⟩,
⟨149,7,[w 0,w 11,w 3,w 2,w 589,w 1,w 4,w 5],hints 0x5ff69a6ea5ff6046a66a66045ff6046046a66ea69a6ea69a5aa5ff7c85ff64660464660464869a6f96487825ff6485ff6466046486041561560c26700f00c20c25ff0db0c23240cf0c20c25aa7c80c20c27856480c26ea69a6ea69a6425ff64660464660481a5a96485ab78264a0c20c46710f20c40c45b95b90c40c43260d10c40c415c15c0c40c415c15c0c40c20c40c415c0c45b95b90c4⟩,
⟨149,6,[w 0,w 590,w 3,w 2,w 1,w 4,w 5],hints 0x5ff69a6ea5ff6046a66a66045ff6046046a615667f1861561565ce1711561563c11641560c26700f00c20c25b80db0c20c23240cf0c20c21566480c269a6ea69a6ea5ff5a95ff6426046466046461566481566480c28f30c264a15c68218b15c15c5d117615c15c3c716915c15615c15c0ca0c21fd0c215c0c40c4⟩,
⟨149,5,[w 165,w 0,w 3,w 2,w 1,w 32],hints 0x6046045ff6ea6405ff6485ff64d64864860d0c25ff5bf0c20c23240cf0c20c25ee6480c20c46096090c40c43260d10c40c415c15c0c40c20c40c415c9885ff6425ff6f660d64f60d1561569b20c264a0c215c0c415c0c4⟩,
⟨149,6,[w 165,w 0,w 3,w 2,w 28,w 1,w 5],hints 0x69f6a66a66ea5ff69a5135ff60460464869a6f96486f96486486a66405ff6485ff0c26705bf0c20c23240cf0c20c25ff81a0c20c25ee6480c20c46715c00c40c43260d10c40c46096090c40c415c15c0c40c20c40c415c79f69a6f269a6f66a659e6a66f25ff6425ff15615678c0c264a0c215c0c415c0c4⟩,
⟨149,7,[w 165,w 0,w 3,w 2,w 1,w 4,w 5],hints 0x5ff6ea5ff86069a69a8626ea6ea5ff69a5ff60469a6046a66ea6a66a669a6a66046ea6046a65ff5ff6048626046045ff6046a65156a66486ea6486f969a69a6f96ea6f964869a6488788786406485ff5ff6488786488785ff5ff6f96466466486046046486466486f96046040c26ea0c267069a6706706ea0f00c269a0c20c281a0c25b85ff5b85b881a0db0c25ff0c20c26460c23246043243246460cf0c26040c20c26480c281d81d5ee81d6486480c281d0c20c469a0c46716ea67167169a0f20c46ea0c40c45ff0c45b98625b95b95ff0dd0c494b0c40c46040c43266463263266040d10c46460c40c43e30c415c64815c15c94f15c0c46480c415c0c20c20c42d40c40c40c20c415c94e15c5a05805a05a769a69a5a75805a75a069a69a5aa81a5aa8195ff5ff7c78786425aa5ff5ff4a45804a459e60460459e58059e57e6046047815801565a96481565aa81a5aa8480c20c27a681d64a5aa0c20c27c715c15c57a0c40c451115c15c8190c40c4⟩,
⟨149,7,[w 165,w 0,w 11,w 3,w 2,w 1,w 4,w 5],hints 0x5ff69a6ea5ff6046a66a66045ff6046046a664869a6f96488a05ff6485ff6466046486040c26700f00c20c25ff0db0c23240cf0c20c289d6480c26ea69a6ea69a81a5ff6466046466048786485805b80c20c46710f20c40c45b95b90c40c43260d10c40c415c15c0c40c20c40c415c0c45b95b90c479769a59769a5aa5ff7c85ff4a460477c6041561565aa0c27c80c27c85a915c0c415c0c4⟩,
⟨149,6,[w 0,w 11,w 3,w 2,w 1,w 32],hints 0x8e45ff60460d6ea60460d5ff5ff7ed6ea6ea1566ea1566485ff5ff6486ea6481565ff1561564a41563c160d3c13c18e416415660d1560c26ea0c26705ff5ff6706ea0f00c25ff0c20c24a40c232460d3243248e40cf0c260d0c20c26480c29b21561564b16486480c21560c28846ea6426535ff5ff6536ea6538e45ff5ff6f24a464f65360d60d6538e46536f260d60d5136486486531561566536486484701561568e77ed5b86530c20c20c45ff0c46096ea6096095ff6090c46ea0c40c460d0c43268e432632660d0d10c44a40c40c41560c415c64815c15c15615c0c46480c415c0c20c20c42d50c40c40c20c415c9b015c0c430f0c45b96535b95b94ff0dd0c46530c4⟩,
⟨149,7,[w 0,w 11,w 3,w 2,w 28,w 1,w 5],hints 0x77c69a69f6a66ea6a66a669a6a68a66ea6ea5ff77b5ff77f69a69a77b4a451b5ff69a5ff82059f6045ff6a66041566ea15667f69a67f67f6ea5d615669a1561564a41563c16a63c13c177c1641566a61561567821566485ff5ff6487826481565ff1560c26ea0c267069a6706706ea0f00c269a0c20c24a40c23246a632432477c0cf0c26a60c20c25aa0c24a45ff5ff78c5aa5aa0c25ff0c20c26480c28a31561564b36486480c21560c279f6ea6ea6f269a69a6f26ea6f279f69a69a6f24a46f259e6a66a659e77c6f66f26a66a66f25aa64259e5ff5ff78c5aa5aa6f25ff5ff5156486486f21561566f264864847215615678c78c5b86f20c20c20c469a0c46716ea67167169a0f20c46ea0c40c46a60c432677c3263266a60d10c44a40c40c45ff0c46097766096095ff6090c47760c40c41560c415c64815c15c15615c0c46480c415c0c20c20c42d60c40c40c20c415c8a115c0c43100c45b96f25b95b95010dd0c46f20c4⟩,
⟨149,8,[w 0,w 11,w 3,w 2,w 1,w 4,w 5],hints 0x59f5ff6ea5ff59f58269a69a59f59f6ea6ea59f5ff69a5ff77c60469a60477b6a66ea6a677c6a669a6a67976046ea60477c6a65ff5ff59f60459f60477c6045ff60459f6a651d6a67971566ea15658267f69a67f58267f6ea18679715669a1567821567821567825ce5ff5ce59f5ce59f17159f1565ff1564a415664615677c3c16043c177c3c16461644a41566041567970c26ea0c258267069a6705826706ea0f07970c269a0c25aa0c25aa0c25aa5aa5ff5ff5aa5aa5aa0db4a40c26460c277c32460432477c3246460cf4a40c26040c27850c26480c27857851561564b74b56486484820c21560c27975a06ea6ea5825a269a69a5825826ea6ea7975a069a69a5aa5aa5aa6427765a95ff5ff4a44a464664677c59e60460477c59e6466464a44a46046045195176486487825ab15615650f5ab64864850d4731561565aa5aa5aa5b87765a90c20c27970c469a0c45826716ea67158267169a0f27970c46ea0c459f0c45ff0c459f5b959f5b97765b95ff5b97760c47760c44a40c46040c477c32664632677c3266040d14a40c46460c43e40c41560c438415c64815c77a15c15615c77a0c46480c433815c0c20c22d80c42d70c47790c40c20c477915c77915c50b0c43110c45095b95a95b95075b95035b97760c45a90c4⟩,
⟨149,6,[w 0,w 3,w 2,w 600,w 1,w 4,w 5],hints 0x5ff6f26535ff6046a66a66045ff6046046a669a69a6ea98a6425ff6425ff6466046466046ea67f1861866425ff6425ff64660464660415615664a6700f064a6425ff64a5ff64660464a6040c20c264a94867064a64a67015c68218b15c15c5d117615c15c3c716915c0c40c415c60960915c15c0ca15c1fd15f15c⟩
]
def nb34 : Array Node := #[
⟨149,7,[w 602,w 0,w 3,w 2,w 1,w 4,w 5],hints 0x5ff6ea5ff6f27426f26f26ea6535ff7475ff6048ab6046a66ea6a66a68ab6a66046ea6046a65ff5ff6046f26046045ff6046a66f26a61566ea15667f4a467f67f6ea67f1567471561566421565ce5ff5ce5ce6421711565ff1561566461563c16043c13c164616415660415664a6ea64a6707936706706ea0f064a74764a67064264264a5ff5ff64a64264a6705ff5ff67064664664a60460464a64664a67060460467064864864a15615664a64864a67015615615c74715c7476ea6ea7475a318b15c6ea15c15c5ff15c5d16425d15d15ff17615c64215c15c60415c3c76463c73c760416915c64615c60915615615c64815c15c15615c60964860915c67015c88364a64a88367015f15c64a15c7a074769a5ac6ea69a5ac8835ac88b6ea6ea5a94a85a959f5ff5ff59f74259f5a95ff5ff7406a66a659e60460459e6a66a67406046045ad67f67f4a815615652167f67f5ad1561567766700c288364a0c27da67067081364a64a7da5a30c45a915c0c4⟩,
⟨149,6,[w 960,w 0,w 3,w 2,w 1,w 4,w 5],hints 0x5ff6f26535ff6046a66a66045ff6046046a61566766f91561565ce1711561563c116415664a6700f064a6425ff64a5ff64660464a6041f415664a1560c46710f20c40c45b90dd0c40c43260d10c40c46481560c40c00c40c464a9846ea69a69a5ff6425ff64260464660464615664815664894464a0c20c215c0c4⟩,
⟨149,7,[w 550,w 0,w 3,w 2,w 1,w 4,w 5],hints 0x5ff6ea5ff6f280b6f26f26ea6535ff80e5ff60499a6046a66ea6a66a699a6a66046ea6046a65ff5ff6046f26046045ff6046a66f26a61566ea15680e83267680e6ea6ea15680e1561566421565ce5ff5ce5ce6421711565ff1561566461563c16043c13c164616415660415664a6ea64a6708856706706ea0f064a80e64a67064264264a5ff5ff64a64264a6705ff5ff67064664664a60460464a64664a6706046046708891f464a15615664a88964a6701561560c480e0c46716ea6716714a40f20c46ea0c40c45ff0c45b96425b95b95ff0dd0c46420c40c46040c43266463263266040d10c46460c40c41560c415c38615c15c15615c0c49970c415c67015c0c464a0c40c46700c415c64a15c79a80e69a5ae6ea69a5ae8895ae8876ea6ea7814aa78159f5ff5ff59f80b59f8775ff5ff80a6a66a659e60460459e6a66a680a6046047e85a66485a91561567486700c288964a0c27e86706707f964a64a5250c40c47fc15c15c7490c40c44a815c15c⟩,
⟨149,8,[w 0,w 3,w 2,w 1,w 4,w 5,w 157],hints 0x5a05a55a069a7d76ea5a969a7de5ff59f5ff7ef6425aa6427de64259f6425a65ff5aa5ff7de5ff6ea5ff5a06f25826f27de6f26ea6535a05ff5a05ff7dd60459e6045a66465a16467dd64659e6465a66045786047dd6047dd6045a06a66ea6a67dd6a67dd6a65a06046ea6047dd6a65ff5ff7de6046f26047dd6045ff6045786a66f26a65a61565271567e86485ae6485a66485a66485a61565ae1565a01566ea1565a067f4a467f5a067f6ea67f5a01565a01567e51566421567e55ce5ff5ce7de5ce6421715821565ff1565781566461567dd3c16043c17dd3c16461645781566041565a05a05a00c27d76705a90c25a05a06ea6ea5a06705a56705a05a05a00f07ef6706426427ef6db5ff5ff7de6db6426425826705ff5ff5786706466467dd73f6046047dd73f6466465786706046047e86706486487e86fa1561564b96fa6486484836701561565a615c5ac15c5a60c45a30c47da0c45ac0c45a615c52315c5a00c45a00c45a06716ea6715a06714a40f25a00c46ea0c45820c45ff0c47de5b96425b97d75b95ff0dd7d70c46420c45780c46040c47dd3266463267dd3266040d15780c46460c43e70c41560c438715c64815c7db15c15615c7db0c46480c433a15c67015c2d90c46fa0c47da0c46700c47da15c6fa15c⟩,
⟨149,6,[w 573,w 0,w 3,w 2,w 1,w 4,w 5],hints 0x5ff69a6f25ff6046a66a66045ff6046046a66e869a6f969a6425ff6425ff6466046466040c26700f00c20c25b80db0c20c23240cf0c20c26fa6fa0c20c46710f20c40c45b90dd0c40c43260d10c40c41fd1fd0c40c20c40c415f98469a6ea69a6425ff6425ff64660464660415615664a0c28ee0c215c0c41fd0c4⟩,
⟨149,7,[w 0,w 663,w 3,w 2,w 1,w 4,w 5],hints 0x5ff8ef5ff6f269a69a6f28ef6f25ff69a5ff60469a6046a67a16a66a669a6a66047a56046a65ff5ff6046f26046045ff6046a66f26a61567a515667f69a67f67f4a418615669a1561566421565ce5ff5ce5ce6421711565ff1561566461563c16043c13c16461641566041560c27a50c267069a6706705a50f00c269a0c20c26420c25b85ff5b85b86420db0c25ff0c20c26460c23246043243246460cf0c26040c20c26480c26fa1561566fa6486480c21560c27a069a69a5ac7965ac5ac69a69a88b7a56ea7a25ff5ff5a96f26f25a95ff5ff7a26f26f27a160460459e7a159e59e6046047a14a44a44a81561565ad6f96f95ad15615652b6f96f97960c20c27c26fa64a86f0c20c282a6fa6fa0c469a0c47a57d26657a569a69a0c47a50c40c45ff0c45b96425b95b95ff0dd0c46420c40c46040c43266463263266040d10c46460c40c41560c41fd6481fd1fd1561560c46480c47960c20c20c46fa0c40c40c20c47966fa15f5a482a15c0c45a90c4⟩,
⟨149,6,[w 0,w 3,w 2,w 1163,w 1,w 4,w 5],hints 0x5ff69a6f25ff6046a66a66045ff6046046a669a6ea69a98a5ff6425ff64260464660464615667f1861561565ce1711561563c11641566481561566480c26700f00c20c25b80db0c20c23240cf0c28f30c20c264a0c21566480c215c68218b15c15c5d117615c15c3c716915c0c40c415615c15c60b0c21f90c215c⟩,
⟨149,7,[w 0,w 3,w 535,w 2,w 1,w 4,w 5],hints 0x5ff9635ff6f269a69a6f29636f25ff69a5ff60469a6046a685f6a66a669a6a66048636046a65ff5ff6046f26046045ff6046a66f26a664886364886369a69a8635a765864869a6489726426426485ff5ff6486426488605ff5ff85f64664664860460464864664885f6046048878636ea5ae69a69a5ae79c5ae79a69a69a8606f26f281a5ff5ff7c86f26f28605ff5ff85f4a44a459e60460459e85f59e85f6046048385a51565a96481560c28630c267069a6706705a50f00c269a0c20c26420c25b85ff5b85b86420db0c25ff0c20c26460c23246043243246460cf0c26040c20c26480c26fa79c1f46fa6486480c279c0c20c28480c26fa8386fa6fa7a664a0c279c0c20c469a0c46714a467167169a0f20c48630c40c45ff0c45b96425b95b95ff0dd0c46420c40c46040c43266463263266040d10c46460c40c43ea0c415c64815c15c95515c0c46480c40c44a80c415c7a715c15c52f15c0c484b0c415c0c20c20c46fa0c40c40c20c415c6fa15c⟩,
⟨149,8,[w 148,w 0,w 3,w 2,w 1,w 4,w 5],hints 0x82e5ff82e5ff5a06f269a69a82e6f282e6f25a05ff69a5ff82d60469a6045a06a65786a682d6a669a6a65a06045a060482d6a65ff5ff82e6046f260482d6045ff6045786a66f26a65a01565a01565a067f69a67f5a067f4a41865a015669a1568351566421568355ce5ff5ce82e5ce6421715821565ff15657815664615682d3c16043c182d3c16461645781566041565a05a05a06645a06705a56705a05a069a69a83c67064264283c6db5ff5ff82e6db6426425826705ff5ff57867064664682d73f60460482d73f6466465786706046048386706486488386fa1561564bb6fa6486484856701561565a00c469a0c45a06714a46715a067169a6715a00c45a00c45820c45ff0c482e5b96425b98275b95ff0dd8270c46420c45780c46040c482d32664632682d3266040d15780c46460c43ec0c41560c438915c64815c82b15c15615c82b0c46480c433b15c67015c2da0c46fa0c482a0c46700c482a15c6fa15c5a05a05a56ea8275a969a69a5a558264264283c5aa5ff5ff82e5aa6426425a55a25ff5ff5a557864664682d59e60460482d59e6466465a55a16046045a55316486488385ae1561565a55ae6486485a55a51561565a05a05a00c28275a96700c25a55ac0c40c45a55a415c15c5a552d0c40c482a5ac15c15c⟩,
⟨149,7,[w 0,w 3,w 2,w 1106,w 1,w 4,w 5],hints 0x5ff6ea5ff6f269a69a6f26ea6535ff69a5ff60469a6046a66ea6a66a669a6a66046ea6046a65ff5ff6046f26046045ff6046a66f26a65a069a69a5a46ea6ea5a469a69a5a06ea6ea4a45ff5ff5a96f26f25a95ff5ff4a46f26f25ad6046047cf7b264687d6046045ad8105ad1566ea15667f69a67f67f6ea18615669a1561566421565ce5ff5ce5ce6421711565ff1561564a41563c16043c13c17b21641566041566f97c76481568101561568761566f97726f90c26ea0c267069a6706706ea0f00c269a0c20c26420c25b85ff5b85b86420db0c25ff0c20c24a40c23246043243247b20cf0c26040c26fa5ac6fa0c24a60c20c25ac0c26fa5886fa0c26f90c264a15615664a6f964a0c21560c23c769a3c76c66ea6c66c669a69a3c76ea3c73c75ff3c76366426366365ff5ff3c76423c77b26046043c77b23c73c76041697b24a416957e7720c43c75a90c48101561563c76f93c73c71561568106f932c3c70c20c246164a4614610c20c23c764a3c7⟩,
⟨149,7,[w 371,w 0,w 3,w 2,w 1,w 4,w 5],hints 0x5ff6ea5ff6f269a69a6f26ea6535ff69a5ff60469a6046a66ea6a66a669a6a66046ea6046a65ff5ff6046f26046045ff6046a66f26a61566ea15667f69a67f67f6ea18615669a1561566421565ce5ff5ce5ce6421711565ff1561564a41563c16043c13c180c16415660415664a6ea64a73f69a69a73f6ea6ea64a69a64a96c64264264a5ff5ff64a64264a4a45ff5ff80c4a464564a60460464a80c64a80c6046048116f945a64a15615664a6f964a8111561560c469a0c46716ea67167169a0f20c46ea0c40c45ff0c45b96425b95b95ff0dd0c46420c40c46040c432680c3263266040d10c44a40c40c41560c415c6f915c15c15615c0c46f90c415c33e15c0c464a0c40c493f0c415c64a15c5a06ea6ea5a569a69a5a56ea6ea5a069a69a4a46f26f25aa5ff5ff5aa6f26f24a45ff5ff5ae8115ae8086046047b580c6465ae6046047736f96f97f91561567a66f964881115615677357e0c25a964a0c25ac0c40c44a615c15c5880c40c45ac15c15c⟩,
⟨149,7,[w 0,w 3,w 2,w 1,w 4,w 154],hints 0x9255ff6ea5ff59264269a6429256426ea6425925ff69a5ff7e960469a6047e96a66ea6467e96a669a6a67e96046ea6047e96a65ff5ff7e96046f26047e96045ff6047e96a66f26a67891566ea1567e967f69a3c17e967f6ea1867e915669a1569281566421569285ce5ff5ce9255ce6421715921565ff1567e91564a41567e96586046047e96587e91647e91566041564a40c26ea0c24a464a69a64a4a464a6ea64a4a40c269a0c291f0c26420c291f5b85ff5b89255b86420db5920c25ff0c27e90c24a40c27e93246043247e93247e90cf7e90c26040c29230c26f90c292364a1561564bd64a6f964a4860c21560c24a40c469a0c44a43c76ea3c77c53c769a3c74a40c46ea0c45920c45ff0c49255b96425b991e5b95ff0dd91e0c46420c47e90c46040c47e93267e93267e93266040d17e90c44a40c43ed0c41560c438a15c6f915c92215c15615c9220c46f90c434015c0c20c22dd0c464a0c49210c40c20c492115c64a15c⟩,
⟨149,8,[w 0,w 3,w 134,w 2,w 1,w 4,w 5],hints 0x7885ff6ea5ff5786f269a69a7886f26ea6537895ff69a5ff59e60469a60459e6a66ea6a659e6a669a6a659e6046ea60459e6a65ff5ff59e6046f260459e6045ff60459e6a66f26a67891566ea15657867f69a67f57867f6ea18678915669a15678d15664215678d5ce5ff5ce7885ce6421714a41565ff15659e1564a415659e59e60460459e59e59e1647895a05785a05785a169a69a5785784a45397895a069a69a4a44a464264278d5ab5ff5ff7885ab64264257e4a45ff5ff59e59e4a464676e5a960460459e59e59e3c176e5a91561567890c26ea0c257867069a6705786706ea0f07890c269a0c276f0c26420c276f5b85ff5b87885b86420db4a40c25ff0c259e0c24a40c259e32460432459e32459e0cf59e0c26040c27730c26f90c277364a1561564bf64a6f964a4880c21560c27730c25ae0c24a464a53764a4a464a5ae64a57e0c24a40c27890c469a0c45786716ea67157867169a0f27890c46ea0c44a40c45ff0c47885b96425b976e5b95ff0dd76e0c46420c459e0c46040c459e32659e32659e3266040d159e0c44a40c43ef0c41560c438c15c6f915c77215c15615c7720c46f90c457e0c44a40c44a43c75ad3c74a43c75353c77720c45ad0c434115c0c20c22de0c464a0c47710c40c20c477115c64a15c⟩,
⟨149,6,[w 0,w 3,w 783,w 2,w 1,w 4,w 5],hints 0x5ff69a6535ff6466ea69a6465ff6465ff6f615667f1861561565ce1711561563b56481566ea69a6ea69a6425ff6425ff64690c6046041563c11569580c26700f00c20c25b80db0c20c23176460c20c21566480c23240c20c46710f20c40c45b90dd0c40c43260d10c40c41fd1560c415c0c40c46090c20c40c415f⟩,
⟨149,7,[w 675,w 0,w 3,w 2,w 1,w 4,w 5],hints 0x5ff6ea5ff6f269a69a6f26ea6535ff69a5ff64669a64674c6ea6ea75469a69a6466ea6467545ff5ff6466f26466465ff5ff4a46f26f61566ea15667f69a67f67f6ea18615669a1561566421565ce5ff5ce5ce6421711565ff1561566461566487543b56486466481565841560c26ea0c267069a6706706ea0f00c269a0c20c26420c25b85ff5b85b86420db0c25ff0c20c26460c23247543243246463240c24a40c20c26480c264a15615664a64864a0c21560c232669a3266aa6ea6aa6aa69a6aa3266ea3263265ff3266096426096095ff6093266423267545843193266463263267543267546466463261561567bd6486487bd1561563266483266090c20c232664a3263260c20c260964a6095a074c5a05a369a69a5a35845a35a069a69a5a95845a959f5ff5ff59f58459f5a95ff5ff5ad7bd5ad7cf64664687d7546045ad6466047801561567bd6483c18681561568196486485ac0c20c257e32432453d0c20c25ac3243248685840c45a93260c4⟩,
⟨149,6,[w 610,w 0,w 3,w 2,w 1,w 4,w 5],hints 0x5ff69a6535ff6466ea69a6465ff6465ff6f615667f1861561565ce1711561563b564815632469a6fa3243245ff64a3246463240cf0cf32415664a15615c68218b15c15c5d117615c15c3c716915c15615c15c64815c64a15f15c69a6ea69a6ea5ff6425ff6426046049066469531563c11560c20c232464a0c40c4⟩,
⟨149,7,[w 0,w 3,w 562,w 2,w 1,w 4,w 5],hints 0x5ff6ea5ff6f269a69a6f26ea6535ff69a5ff64669a64685f6ea6ea86169a69a6466ea6468615ff5ff6466f26466465ff5ff4a46f26f61566ea15667f69a67f67f6ea18615669a1561566421565ce5ff5ce5ce6421711565ff1561566461566488613b564864664815657e1565a069a69a5a657e5a65a669a69a5a085f5a05aa5ff5ff59f57e59f59f5ff5ff5aa57e5aa5ae6466048088616047b56466465ae7be5ae8486486488691561567be6483c17481561563246ea32485f69a69a85f6ea6ea32469a3243246423249175ff5ff9006426423245ff3248616466463248613243246460cf86157e0cf3246483247be1561567be64864832415615657e8690c23245a90c20c469a0c46716ea67167169a0f20c46ea0c40c45ff0c45b96425b95b95ff0dd0c46420c40c44a40c43266463263268610d10c46460c40c41560c415c64815c15c15615c0c46480c415c5ac15c0c457e0c40c45ac0c415c54115c15c32415c0c42e00c40c43240c415c8f215c⟩,
⟨149,8,[w 156,w 0,w 3,w 2,w 1,w 4,w 5],hints 0x87b5ff6ea5ff5786f269a69a87b6f26ea65387c5ff69a5ff59e64669a64659e5786ea6ea59e59e69a69a59e6466ea64659e59e5ff5ff59e6466f264659e6465ff5ff59e4a46f26f687c1566ea15657867f69a67f57867f6ea18687c15669a1568211566421568215ce5ff5ce87b5ce6421714a41565ff15659e59e59e3b559e59e64664659e1564a415687c0c26ea0c257867069a6705786706ea0f087c0c269a0c28650c26420c28655b85ff5b887b5b86420db4a40c25ff0c259e0c26460c259e32459e32459e32464632459e0c24a40c28690c26f90c286964a1561564c164a6f964a4890c21560c287c0c469a0c45786716ea67157867169a0f287c0c46ea0c44a40c45ff0c487b5b96425b98645b95ff0dd8640c46420c459e0c44a40c459e32664632659e32659e32659e0c46460c43f00c41560c438d15c6f915c86815c15615c8680c46f90c434415c0c20c22e10c464a0c48670c40c20c486715c64a15c87c5a069a69a5785a16ea6ea57857869a69a87c5a06ea6ea4a45ab5ff5ff87b59f64264287b59f5ff5ff8215ab64264259e59e4a46048645a964660459e59e59e3c18645a91561564a45ae3243244a44a40c20c24a45433243248695ae0c20c24a453f3263268685ad0c40c44a45ad3263264a44a40c40c4⟩,
⟨149,4,[w 0,w 196,w 2,w 1,w 32],hints 0x6046045ff6ea1565ff5d61561563c11641560c25ff64a0c20c23240cf0c20c215664a0c215c60960915c15c3c716915c15815c15c5bb0c40c40c215c⟩,
⟨149,5,[w 0,w 196,w 2,w 28,w 1,w 5],hints 0x69f6a66a66ea5ff69a5475ff60460415667f5d61561563c11641561565ff57c1560c26705bf0c20c23240cf0c20c25ff64a0c20c215664a0c215c6825d715c15c3c716915c15c60960915c15815c15c5bb0c40c40c215c⟩,
⟨149,6,[w 0,w 196,w 2,w 1,w 4,w 5],hints 0x5ff6ea5ff8a469a69a8ae6ea6ea5ff69a5ff60469a6046a66ea6a66a669a6a66046ea6046a65ff5ff6048ae6046045ff6046a65496a61566ea15667f69a67f67f6ea18615669a1561569481565ce5ff5ce5ce8b01711565ff1561566461563c16043c13c16461641566041560c26ea0c267069a6706706ea0f00c269a0c20c25800c25b85ff5b85b88ba0db0c25ff0c20c26460c23246043243246460cf0c26040c20c25800c264a15615664a8b864a0c21560c215c69a15c6826ea68268269a18b15c6ea15c15c5ff15c5d19485d15d15ff17615c74d15c15c60415c3c76463c73c760416915c64615c60915615815c94515c15c15615c60957c5bb15c0c20c45f164a0c45f10c20c215c64a15c⟩,
⟨149,6,[w 0,w 196,w 3,w 2,w 1,w 4,w 5],hints 0x5ff69a6ea5ff6046a66a66045ff6046046a615667f1861561565ce1711561563c11641566ea69a6ea69a74d5ff8ba5ff6466046466045801568b11566ea69a6ea69a6425ff7c25ff6466046466046481568f91560c20c215c68218b15c15c5d117615c15c3c716915c15615c15c5bb15c5f115f15c0c40c45f115c⟩,
⟨149,5,[w 0,w 3,w 2,w 170,w 1,w 32],hints 0x6046045ff6ea5ff6425ff8c760d64f60d6f61565ff5d61561563c11641566481561569b10c25ff64a0c20c23240cf0c26520c20c25470c215664a0c21766365ff1763d43d46361760c40c41561761565bb0c22140c2176⟩,
⟨149,6,[w 0,w 3,w 2,w 170,w 28,w 1,w 5],hints 0x69f6a66a66ea5ff69a54f5ff60460469a6f269a79f6a659e6a66f65ff6425ff6f215667f5d61561563c11641561565ff7c415664815615678b0c26705bf0c20c23240cf0c20c25ff64a0c26f20c20c25490c215664a0c217667c69a1763d43d46361761766365ff1760c40c41561761565bb0c22140c2176⟩,
⟨149,7,[w 0,w 3,w 2,w 170,w 1,w 4,w 5],hints 0x5ff6ea5ff7ae69a69a7b36ea6ea5ff69a5ff60469a6046a66ea6a66a669a6a66046ea6046a65ff5ff6047b36046045ff6046a65516a65a069a69a5a457c5a45a469a69a5a057c5a08765ff5ff5a98766425a95ff5ff7807c478057c60460459e57c59e59e6046044a457c4a41566ea15667f69a67f67f6ea18615669a1561568761565ce5ff5ce5ce7c41711565ff1561566461563c16043c13c164616415660415681c7c76481565a91561568761568765a95a90c26ea0c267069a6706706ea0f00c269a0c20c28eb0c25b85ff5b85b87b30db0c25ff0c20c26460c23246043243246460cf0c26040c257c8148140c257c0c20c27c30c257c54d54b0c28ed0c264a15615664a4c364a0c21560c25d169a5d16e36ea6e36e369a69a5d16ea5d18765ff5ff5d18765d15d15ff1768768761765d16045d16366466366366046045d16465d157c7800c45d15a90c481c1561565d181c5d15d115615681c81c5bb5d10c20c25f164a5f15f10c20c25d164a5d1⟩,
⟨149,6,[w 0,w 196,w 10,w 2,w 1,w 4,w 5],hints 0x5ff69a6ea5ff6046a66a66045ff6046046a615667f1861561565ff1711563c11641566ea69a6ea69a9485ff6466046466045ce1560c26700f00c20c25b80db0c20c23240cf0c20c215664a0c20c264a64a0c215c68218b15c15c5d15d115c15c3c716915c15815c15c60915c5d15d115c0c40c40c215c⟩,
⟨149,7,[w 0,w 3,w 10,w 2,w 170,w 1,w 4,w 5],hints 0x5ff69a6ea5ff6046a66a66045ff6046046a669a59469a79d5ff7805ff7806047876044a415667f1861561565ff1711563c11641568151561567806ea69a6ea69a8765ff6466046466045a95a95ce1560c26700f00c20c25b80db0c20c23240cf0c27830c20c25550c215664a0c20c264a64a0c25d16e369a5d15ff5d15d19915d16366045d10c40c41565d115693c57c5d18760c25f10c25d1⟩,
⟨149,7,[w 624,w 0,w 3,w 10,w 2,w 1,w 4,w 5],hints 0x5ff69a6ea5ff6046a66a66045ff6046046a615667f1861561565ff1711563c11641566ea69a6ea69a6425ff6466046466046481560c26700f00c20c25b80db0c20c23240cf0c20c215664a0c20c264a64a0c25d16e369a5d15ff5d15d17805d16366045d11565d11567847805d15a90c25f10c25d169a6ea69a6ea5ff7805ff7806046466046461568151565ab8765a90c264a0c264a0c40c4⟩,
⟨149,7,[w 29,w 0,w 3,w 10,w 2,w 1,w 4,w 5],hints 0x5ff69a6ea5ff6046a66a66045ff6046046a615667f1861561565ff1711563c11641566ea69a6ea69a8715ff6466046466045ce1560c26700f00c20c25b80db0c20c23240cf0c20c215664a0c20c264a64a0c20c46710f20c40c45b90dd0c40c43260d10c40c415c15c0c478057c0c40c20c40c415c6ea69a6ea69a7785ff6466046466047781565a95a964a0c264a0c25d10c4⟩,
⟨149,7,[w 0,w 27,w 3,w 10,w 2,w 1,w 4,w 5],hints 0x5ff69a6ea5ff6046a66a66045ff6046046a615667f1861561565ff1711563c11641566ea69a6ea69a7825ff6466046466045ce1560c26700f00c20c25b80db0c20c23240cf0c20c21567850c20c25807816ea69a6ea69a8785ff6466046466048781565aa5a964a0c20c46710f20c40c45b90dd0c40c43260d10c40c415c15c0c40c45d15d10c40c20c40c415c0c45f15f10c4⟩,
⟨149,7,[w 0,w 3,w 10,w 2,w 1066,w 1,w 4,w 5],hints 0x5ff69a6ea5ff6046a66a66045ff6046046a66ea69a6ea69a7815ff7815ff64660464660415667f1861561565ff1711563c11641561565ab7c91566ea69a6ea69a6425ff6466046466048775a964815664a69a6fa64a7815ff64a5ff64660464a6040c20c278515664a1565aa64a7810c46710f20c40c45b90dd0c40c43260d10c415c0c40c415c0c415c15c0c40c45d15d10c415c0c40c415c⟩,
⟨149,6,[w 0,w 623,w 3,w 2,w 1,w 4,w 5],hints 0x5ff69a6ea5ff6046a66a66045ff6046046a615667f1861561565ce1711561563c11641560c26700f00c20c25b80db0c20c23240cf0c20c215664a0c269a6ea69a6ea5ff5a95ff6426046466046461568ff1566480c264a0c264a0c46710f20c40c45b90dd0c40c43260d10c40c41fd1560c40c20c40c415f15c0c4⟩
]
def nb35 : Array Node := #[
⟨149,5,[w 163,w 0,w 3,w 2,w 1,w 32],hints 0x6046045ff6ea1565ff5d61561563c11641566415ff64a5ff64e64a64a60d5ee15664a1560c46096090c40c43260d10c40c415c15c0c415c0c40c415c9825ff6425ff6f660d64f60d9b21566481560c20c20c415c0c415c⟩,
⟨149,6,[w 163,w 0,w 3,w 2,w 28,w 1,w 5],hints 0x69f6a66a66ea5ff69a5635ff60460415667f5d61561563c11641561565ff81b15664a69a6fa64a6fa64a64a6a66415ff64a5ff5ee15664a1560c46715c00c40c43260d10c40c46096090c40c415c15c0c415c0c40c415c79f69a6f269a6f66a659e6a66f25ff6425ff78c1566481560c20c20c415c0c415c⟩,
⟨149,7,[w 163,w 0,w 3,w 2,w 1,w 4,w 5],hints 0x5ff6ea5ff80b69a69a80d6ea6ea5ff69a5ff60469a6046a66ea6a66a669a6a66046ea6046a65ff5ff60480d6046045ff6046a65656a61566ea15667f69a67f67f6ea18615669a1561568771565ce5ff5ce5ce81b1711565ff1561566461563c16043c13c164616415660415664a6ea64a6fa69a69a6fa6ea6fa64a69a64a87787764164a5ff5ff64a87764a8775ff5ff6fa64664664a60460464a64664a6fa60460481d81d5ee64a15615664a81d64a81d1561560c469a0c46716ea67167169a0f20c46ea0c40c45ff0c45b980d5b95b95ff0dd0c49400c40c46040c43266463263266040d10c46460c40c41560c415c38e15c15c15615c0c49420c415c34615c0c464a0c40c49410c415c64a15c5a05805a05a569a69a5a55805a55a069a69a78181b7818135ff5ff7c28776428775ff5ff4a45804a459e60460459e58059e57e6046045aa8775aa7f91561567a681d6485aa1561567815800c25a964a0c27c20c40c457c15c15c5610c40c481315c15c⟩,
⟨149,7,[w 163,w 0,w 3,w 10,w 2,w 1,w 4,w 5],hints 0x5ff69a6ea5ff6046a66a66045ff6046046a615667f1861561565ff1711563c11641566ea69a6ea69a8775ff6466046466045ce15664a69a6fa64a89f5ff64a5ff64660464a60489d15664a15687764a5800c46710f20c40c45b90dd0c40c43260d10c40c415c15c0c40c45d15d10c415c0c40c415c79d69a59469a7815ff7815ff4a46047876047811567c91565aa5a90c20c20c415c0c415c⟩,
⟨149,6,[w 0,w 3,w 10,w 2,w 1,w 32],hints 0x8e55ff60460d6ea60460d5ff5ff7ed6ea6ea1566ea15667f5ff5ff67f6ea1861565ff1561564a41563c160d3c13c18e516415660d15688a6ea6426535ff5ff6536ea6538e55ff5ff6f24a464f65360d60d6538e56536f260d60d8e87ed5ce6531561560c26ea0c264a5ff5ff64a6ea64a0c25ff0c20c24a40c232460d3243248e50cf0c260d0c20c29b20c264a15615664a4c564a0c21560c20c26530c264a56364a64a65364a0c24700c20c45ff0c46096ea6096095ff6090c46ea0c40c460d0c43268e532632660d0d10c44a40c40c41560c415c38f15c15c15615c0c49b10c40c43b40c45d16535d15d154f1760c46530c415c0c20c20c464a0c40c40c20c415c64a15c⟩,
⟨149,7,[w 0,w 3,w 10,w 2,w 28,w 1,w 5],hints 0x78769a69f6a66ea6a66a669a6a68a76ea6ea5ff7865ff78a69a69a7864a456b5ff69a5ff82159f6045ff6a66041566ea15667f69a67f67f6ea18615669a1561564a41563c16a63c13c17871641566a61561565ab1564a45ff5ff78d5ab5ab1565ff15679f6ea6ea6f269a69a6f26ea6f279f69a69a6f24a46f259e6a66a659e7876f66f26a66a66f25ab64259e5ff5ff78d5ab5ab6f25ff5ff78d78d5ce6f21561560c26ea0c267069a6706706ea5bf0c269a0c20c24a40c23246a63243247870cf0c26a60c20c27810c264a5ff5ff64a78164a0c25ff0c20c28a30c264a15615664a4c764a0c21560c20c26f20c264a56564a64a6f264a0c24720c20c469a0c46716ea67167169a5c00c46ea0c40c46a60c43267873263266a60d10c44a40c40c45ff0c46097806096095ff6090c47800c40c41560c415c39015c15c15615c0c48a20c40c43b60c45d16f25d15d15511760c46f20c415c0c20c20c464a0c40c40c20c415c64a15c⟩,
⟨149,8,[w 0,w 3,w 10,w 2,w 1,w 4,w 5],hints 0x59f5ff6ea5ff59f58269a69a59f59f6ea6ea59f5ff69a5ff78760469a6047866a66ea6a67876a669a6a679d6046ea6047876a65ff5ff59f60459f6047876045ff60459f6a656d6a679d1566ea15658267f69a67f58267f6ea18679d15669a1565ab1565ab1565ab5ab5ff5ff5ab5ab5ab1714a41566461567873c16043c17873c16461644a415660415679d5a06ea6ea5825a269a69a5825826ea6ea79d5a069a69a5ab5ab5ab6427805a95ff5ff4a44a464664678759e60460478759e6466464a44a46046045ab5ab5ab5ce7805a915615679d0c26ea0c258267069a6705826706ea0f079d0c269a0c27810c27810c27815b85ff5b859f5b859f0db59f0c25ff0c24a40c26460c27873246043247873246460cf4a40c26040c27850c27850c278564a1561564cb64a4c964a48b0c21560c27810c25aa0c256964a56764a55f64a5aa64a55d0c24730c279d0c469a0c45826716ea67158267169a0f279d0c46ea0c459f0c45ff0c459f5b959f5b97805b95ff0dd7800c47800c44a40c46040c47873266463267873266040d14a40c46460c43f20c41560c439215c39115c78415c15615c7840c47840c455b0c43b70c45595d15a95d15575d15535d17800c45a90c434715c0c20c22e30c464a0c47830c40c20c478315c64a15c⟩,
⟨149,6,[w 0,w 3,w 618,w 2,w 1,w 4,w 5],hints 0x5ff6f26535ff6046a66a66045ff6046046a664867f1866486425ff6485ff64660464860469a69a6ea9896425ff6425ff6466046466041561566489586ea6700f00f06425ff6425ff64660464660464867f6486700c20c20c46710f20c40c45b90dd0c40c43260d10c40c41fd0ca0c415c0c40c46096090c40c415f⟩,
⟨149,7,[w 1154,w 0,w 3,w 2,w 1,w 4,w 5],hints 0x5ff6ea5ff6f27506f26f26ea6535ff7565ff6048ad6046a66ea6a66a68ad6a66046ea6046a65ff5ff6046f26046045ff6046a66f26a66486ea64867f79467f67f6ea18664875664867f6426426485ff5ff64864264867f5ff5ff67f64664664860460464864664867f6046040c26ea0c26704a46706706ea6700c27560c20c26420c25b85ff5b85b86420db0c25ff0c20c26460c23246043243246460cf0c26040c20c26480c264a67f64a64a64864a0c267f0c20c47560c47566ea6ea7565a30f20c46ea0c40c45ff0c45b96425b95b95ff0dd0c46420c40c46040c43266463263266040d10c46460c40c467f0c488864864888867f0ca0c46480c46090c20c20c464a0c40c40c20c460964a6097a075669a5ad6ea69a5ad8885ad88b6ea6ea5a94a65a959f5ff5ff59f75059f5a95ff5ff74c6a66a659e60460459e6a66a674c60460478067f1568886481567e767f67f8196486485ac6706704a60c20c25716706705ac0c20c27e75a315c5a90c40c4⟩,
⟨149,6,[w 645,w 0,w 3,w 2,w 1,w 4,w 5],hints 0x5ff6f26535ff6046a66a66045ff6046046a664867f1866486425ff6485ff6466046486040c26646fa0c20c25b80db0c20c23240cf0c20c21f464a0c215c68218b15c15c5d117615c15c3c716915c15415c15c6480c264a0c215c9836ea69a69a5ff6425ff6426046466046469536481561560c264a0c264a0c40c4⟩,
⟨149,7,[w 400,w 0,w 3,w 2,w 1,w 4,w 5],hints 0x5ff6ea5ff6f28606f26f26ea6535ff8635ff6049986046a66ea6a66a69986a66046ea6046a65ff5ff6046f26046045ff6046a66f26a66486ea64867f88667f67f6ea18664886364867f6426426485ff5ff64864264867f5ff5ff67f64664664860460464864664867f6046040c26ea0c28638306648636ea6ea0c28630c20c26420c25b85ff5b85b86420db0c25ff0c20c26460c23246043243246460cf0c26040c20c26480c288967f1f48896486480c267f0c20c48630c46716ea6716714a40f20c46ea0c40c45ff0c45b96425b95b95ff0dd0c46420c40c46040c43266463263266040d10c46460c40c467f0c415c64815c15c67f15c0c46480c415c0c20c20c42e50c40c40c20c415c99415c79586369a5ae6ea69a5ae8895ae8826ea6ea5aa4aa5aa59f5ff5ff59f86059f5aa5ff5ff85f6a66a659e60460459e6a66a685f60460474867f1568896481567e867f67f8486486487e85a664a5a90c20c257515c15c5ac0c40c45ac15c15c4a60c40c4⟩,
⟨149,8,[w 0,w 3,w 2,w 1,w 4,w 5,w 155],hints 0x5a05a75a069a7e36ea5a969a7ea5ff59f5ff7f06425ab6427ea64259f6425a85ff5ab5ff7ea5ff6ea5ff5a06f25826f27ea6f26ea6535a05ff5a05ff7e960459e6045a86465a16467e964659e6465a86045786047e96047e96045a06a66ea6a67e96a67e96a65a06046ea6047e96a65ff5ff7ea6046f26047e96045ff6045786a66f26a65a05a05a01567e367f5a91565a05a06ea6ea5a067f5a767f5a05a05a01867f067f6426427f06e25ff5ff7ea6e264264258267f5ff5ff57867f6466467e973e6046047e973e64664657867f6046045a80c25770c27e864a5ae64a5a864a5a664a5a80c25ae0c25a00c26ea0c25a06704a46705a06706ea6705a00c25a00c27e40c26420c27e45b85ff5b87ea5b86420db5820c25ff0c25780c26460c27e93246043247e93246460cf5780c26040c27e80c26f90c27e864a67f64a4cd64a6f964a48c0c267f0c25a80c45ad0c45a815c5a315c7e715c5ad15c5a80c45730c45a00c45a00c45a06716ea6715a06714a46715a00c46ea0c45820c45ff0c47ea5b96425b97e35b95ff0dd7e30c46420c45780c46040c47e93266463267e93266040d15780c46460c43f30c467f0c439315c6f915c7e715c67f15c7e70c46f90c434b15c0c20c22e60c464a0c47e60c40c20c47e615c64a15c⟩,
⟨149,6,[w 1126,w 0,w 3,w 2,w 1,w 4,w 5],hints 0x5ff69a6f25ff6046a66a66045ff6046046a615667f1861561565ce1711561563c11641566e969a6fa69a6425ff6425ff6466046466046f91566fa15615c68218b15c15c5d117615c15c3c716915c15615c15c0ca15c1fd1fd15c98369a6ea69a6425ff6425ff6466046466046481568f91560c20c20c40c41fd15c⟩,
⟨149,7,[w 0,w 633,w 3,w 2,w 1,w 4,w 5],hints 0x5ff8f15ff6f269a69a6f28f16f25ff69a5ff60469a6046a67aa6a66a669a6a66047b46046a65ff5ff6046f26046045ff6046a66f26a61567b415667f69a67f67f5a718615669a1561566421565ce5ff5ce5ce6421711565ff1561566461563c16043c13c16461641566041560c27b40c267069a6706704a40f00c269a0c20c26420c25b85ff5b85b86420db0c25ff0c20c26460c23246043243246460cf0c26040c20c26f90c264a15615664a6f964a0c21560c27a069a69a5ad79b5ad5ad69a69a88b7b46ea7ae5ff5ff5a96f26f25a95ff5ff7ae6f26f27aa60460459e7aa59e59e6046047aa4a44a479b1561567c76f96488761561568376f96f94a60c20c25ac6fa6fa5ac0c20c257b6fa6fa15c69a15c7b47e06777b469a69a15c7b415c15c5ff15c5d16425d15d15ff17615c64215c15c60415c3c76463c73c760416915c64615c79b15615615c6f915c15c15615c79b6f90ca15c0c20c21fd64a1fd1fd0c20c215c64a15c5a48370c415c5a90c4⟩,
⟨149,6,[w 0,w 3,w 628,w 2,w 1,w 4,w 5],hints 0x5ff69a6f25ff6046a66a66045ff6046046a615667f1861561565ce1711561563c116415669a6ea69a9895ff6425ff6426046466046461568ff1566480c26700f00c20c25b80db0c20c23240cf0c20c215664a0c264a0c20c264a0c46710f20c40c45b90dd0c40c43260d10c40c41f61560c415c0c40c20c40c460a⟩,
⟨149,7,[w 0,w 409,w 3,w 2,w 1,w 4,w 5],hints 0x5ff9565ff6f269a69a6f29566f25ff69a5ff60469a6046a680a6a66a669a6a660480e6046a65ff5ff6046f26046045ff6046a66f26a615680e15667f69a67f67f5a718615669a1561566421565ce5ff5ce5ce6421711565ff1561566461563c16043c13c164616415660415664a80e64a80e69a69a80e5a565964a69a64a97164264264a5ff5ff64a64264a80b5ff5ff80a64664664a60460464a64664a80a60460479c6f91f464a15615664a6f964a79c15615688280e6ea5ae69a69a5ae79c5ae79569a69a80b6f26f25aa5ff5ff5aa6f26f280b5ff5ff80a4a44a459e60460459e80a59e80a6046048386f96f97f91561567a66f964879c1561568385a50c25a964a0c20c469a0c46714a467167169a0f20c480e0c40c45ff0c45b96425b95b95ff0dd0c46420c40c46040c43266463263266040d10c46460c40c41560c415c6f915c15c15615c0c46f90c415c34e15c0c464a0c40c49460c415c64a15c15c4a615c0c45ac0c40c457f0c415c5ac15c⟩,
⟨149,8,[w 147,w 0,w 3,w 2,w 1,w 4,w 5],hints 0x83a5ff83a5ff5a06f269a69a83a6f283a6f25a05ff69a5ff83960469a6045a06a65786a68396a669a6a65a06045a06048396a65ff5ff83a6046f26048396045ff6045786a66f26a65a05a05a06765a067f5a767f5a05a069a69a83d67f64264283d6e25ff5ff83a6e264264258267f5ff5ff57867f64664683973e60460483973e64664657867f6046045a00c25a00c25a067069a6705a06704a40f05a00c269a0c28340c26420c28345b85ff5b883a5b86420db5820c25ff0c25780c26460c28393246043248393246460cf5780c26040c28380c26f90c283864a67f64a4cf64a6f964a48e0c267f0c25a00c469a0c45a06714a46715a067169a0f25a00c45a00c45820c45ff0c483a5b96425b98335b95ff0dd8330c46420c45780c46040c48393266463268393266040d15780c46460c43f50c467f0c439415c6f915c83715c67f15c8370c46f90c434f15c0c20c22e80c464a0c48360c40c20c483615c64a15c5a05a05a76ea8335a969a69a5a758264264283d5ab5ff5ff83a5ab6426425a75a25ff5ff5a757864664683959e60460483959e6466465a75a16046045a05a05a01568335a967f1565a758164a64a8385ae0c20c25a75ae64a64a5a75a50c20c25a75ad15c15c5a75a40c40c45a757d15c15c8375ad0c40c4⟩,
⟨149,7,[w 0,w 3,w 2,w 1,w 1123,w 4,w 5],hints 0x5ff6ea5ff6f269a69a6f26ea6f25ff69a5ff5a069a69a5a46ea6ea5a469a69a5a06ea6ea87d5ff5ff5a96f26425a95ff5ff78b6f26f260469a6046a66ea6a66a669a6a66046ea6046a65ff5ff6046f26046045ff6046a66f26a67c17cf6466045a960460487d60487d5a95a91566ea15667f69a67f67f6ea18615669a1561566f21565ce5ff5ce5ce6f21711565ff1566f98156f91564ae1561567c41566f95846f91564a41563c16043c13c17c11641566041560c26ea0c267069a6706706ea0f00c269a0c20c26f20c25b85ff5b85b86f20db0c25ff0c26fa8146fa0c24ac0c20c27c30c26fa5886fa0c24a40c23246043243247c10cf0c26040c20c26480c264a15615664a64864a0c21560c260969a6097186ea6ea71869a69a6096ea60987d5ff5ff6096f26096095ff60987d6f233f58478b0c46095a90c47c16046046097c16096096046097c14a45bd6091561566366486366361561566096486096090c20c262364a6236230c20c260964a609⟩,
⟨149,7,[w 298,w 0,w 3,w 2,w 1,w 4,w 5],hints 0x5ff6ea5ff6f269a69a6f26ea6f25ff69a5ff60469a6046a66ea6a66a669a6a66046ea6046a65ff5ff6046f26046045ff6046a66f26a61566ea15667f69a67f67f6ea18615669a1561566f21565ce5ff5ce5ce6f21711565ff1561564a41563c16043c13c181816415660415664a6ea64a73f69a69a73f6ea6ea64a69a64a87e6f261e64a5ff5ff64a6f264a87e5ff5ff8184a462064a60460464a81864a81860460495264864864a15615664a64864a4911561560c469a0c46716ea67167169a0f20c46ea0c40c45ff0c45b96f25b95b95ff0dd0c46f20c40c46040c43268183263266040d10c44a40c40c41560c415c64815c15c15615c0c46480c415c35215c0c464a0c40c49430c415c64a15c5a06ea6ea5a569a69a5a56ea6ea5a069a69a78c6f26f28135ff5ff7c26f264287e5ff5ff5aa87e5aa8086046047b58186465aa60460457e6f96f981b1561567c96f96f94ac15615678c57e0c25a964a0c27c20c40c44ac15c15c5880c40c481315c15c⟩,
⟨149,7,[w 256,w 0,w 3,w 2,w 1,w 4,w 5],hints 0x5ff6ea5ff6f269a69a6f26ea6f25ff69a5ff60469a6046a66ea6a66a669a6a66046ea6046a65ff5ff6046f26046045ff6046a66f26a66486ea64873e69a69a73e6ea6ea64869a64887f6f26316485ff5ff6486f264887f5ff5ff81e4a463364860460464881e64881e6046040c26ea0c267069a6706706ea0f00c269a0c20c26f20c25b85ff5b85b86f20db0c25ff0c20c24a40c232460432432481e0cf0c26040c20c26480c264a95264a64a64864a0c24920c20c469a0c46716ea67167169a0f20c46ea0c40c45ff0c45b96f25b95b95ff0dd0c46f20c40c46040c432681e3263266040d10c44a40c40c43f80c415c64815c15c95115c0c46480c415c0c20c20c464a0c40c40c20c415c64a15c5a06ea6ea5a769a69a5a76ea6ea5a069a69a78d6f26f28195ff5ff7c76f264287f5ff5ff5ab87f5ab80f6046047bc81e6465ab60460478d57e1565a964815657e6fa6fa81a0c20c27c86fa6fa4ac0c20c27c715c15c4ae0c40c458415c15c8190c40c4⟩,
⟨149,7,[w 0,w 3,w 2,w 1,w 4,w 32],hints 0x7ed7ed6ea5ff7ec65369a5ff7ec6536ea6537ec7ec69a69a7ec7ec69a6047ec6a66ea6047ec6a669a6a67ec7ed6ea6ea7ec6a665360d7ec6146f260d7ec6146536537ec6a66f26a64a41566ea1567cd64869a6487cb6486ea6484a415669a1569281566531569285ce9285ce7ed5ce6531717ed15656b1567ec1564a41567ec3c16a63c17ec3c17ec1647ec1566a61564a40c26ea0c24a464a69a64a7ce64a6ea64a4a40c269a0c29270c26530c29275b89275b87ed5b86530db7ed0c251b0c27ec0c24a40c27ec3246a63247ec3247ec0cf7ec0c26a60c292b0c26480c292b64a1561564df64a64864a4930c21560c24a40c469a0c47cc6096ea6097ca60969a6094a40c46ea0c47ed0c44350c47ed5b96535b99265b99260dd9260c46530c47ec0c46a60c47ec3267ec3267ec3266a60d17ec0c44a40c43f90c41560c439615c64815c92a15c15615c92a0c46480c435415c0c20c22ea0c464a0c49290c40c20c492915c64a15c⟩,
⟨149,8,[w 0,w 3,w 2,w 28,w 1,w 4,w 5],hints 0x59f59f6ea6ea59f6f269a69a59f6f26ea6f259f79f69a69a59e59e69a69a59e6a66ea6a659e6a669a6a659e79f6ea6ea59e6a659e6a659e59f6f26f259e59e59e6af79f5a05785a05785a169a69a5785784a458b79f5a069a69a59e59e59e5ff78b5a96f25ff59e59e59f60478b5a96a660479f1566ea15657867f69a67f57867f6ea18679f15669a15678d1566f215678d5ce78d5ce59f5ce6f217159f15656d15659e1564a415659e3c16a63c159e3c159e16459e1566a615678d1565ab1564a46485896484a46485ab6484a41564a415679f0c26ea0c257867069a6705786706ea0f079f0c269a0c278c0c26f20c278c5b878c5b859f5b86f20db59f0c251d0c259e0c24a40c259e3246a632459e32459e0cf59e0c26a60c278c0c25aa0c24a464a58764a4a464a5aa64a4a40c24a40c27900c26480c279064a1561564e164a64864a4940c21560c279f0c469a0c45786716ea67157867169a0f279f0c46ea0c459f0c44360c459f5b96f25b978b5b978b0dd78b0c46f20c459e0c46a60c459e32659e32659e3266a60d159e0c44a40c44a40c44a40c44a46095a96094a460958560978b0c45a90c43fb0c41560c439715c64815c78f15c15615c78f0c46480c435515c0c20c22eb0c464a0c478e0c40c20c478e15c64a15c⟩,
⟨149,9,[w 0,w 3,w 2,w 1,w 4,w 5],hints 0x59f5ff6ea5ff5826f269a69a59f6f26ea6535a05ff69a5ff59e60469a6045786a66ea6a659e6a669a6a65a06046ea60459e6a65ff5ff59f6046f260459e6045ff60458d6a66f26a65a01566ea15658367f69a67f57967f6ea1865a015669a1565ab1566421565ab5ce5ff5ce59f5ce64217156f1565ff15654515664615659e3c16043c159e3c164616453b1566041565a00c26ea0c253367069a6705296706ea0f05a00c269a0c25aa0c26420c25aa5b85ff5b859f5b86420db51f0c25ff0c24f50c26460c259e32460432459e3246460cf4eb0c26040c25ae0c26480c25ae64a1561564e364a64864a4950c21560c25a00c469a0c444d6716ea67144267169a0f25a00c46ea0c44370c45ff0c459f5b96425b95a95b95ff0dd5a90c46420c44170c46040c459e32664632659e3266040d14090c46460c43fc0c41560c439815c64815c5ad15c15615c5ad0c46480c435715c0c20c22ec0c464a0c45ac0c40c20c45ac15c64a15c⟩
]
def nodesGet (i : Nat) : Option Node :=
 if i<576 then
  if i<288 then
   if i<128 then
    if i<64 then
     if i<32 then
      nb0[(i-0)]?
     else
      nb1[(i-32)]?
    else
     if i<96 then
      nb2[(i-64)]?
     else
      nb3[(i-96)]?
   else
    if i<192 then
     if i<160 then
      nb4[(i-128)]?
     else
      nb5[(i-160)]?
    else
     if i<224 then
      nb6[(i-192)]?
     else
      if i<256 then
       nb7[(i-224)]?
      else
       nb8[(i-256)]?
  else
   if i<416 then
    if i<352 then
     if i<320 then
      nb9[(i-288)]?
     else
      nb10[(i-320)]?
    else
     if i<384 then
      nb11[(i-352)]?
     else
      nb12[(i-384)]?
   else
    if i<480 then
     if i<448 then
      nb13[(i-416)]?
     else
      nb14[(i-448)]?
    else
     if i<512 then
      nb15[(i-480)]?
     else
      if i<544 then
       nb16[(i-512)]?
      else
       nb17[(i-544)]?
 else
  if i<864 then
   if i<704 then
    if i<640 then
     if i<608 then
      nb18[(i-576)]?
     else
      nb19[(i-608)]?
    else
     if i<672 then
      nb20[(i-640)]?
     else
      nb21[(i-672)]?
   else
    if i<768 then
     if i<736 then
      nb22[(i-704)]?
     else
      nb23[(i-736)]?
    else
     if i<800 then
      nb24[(i-768)]?
     else
      if i<832 then
       nb25[(i-800)]?
      else
       nb26[(i-832)]?
  else
   if i<992 then
    if i<928 then
     if i<896 then
      nb27[(i-864)]?
     else
      nb28[(i-896)]?
    else
     if i<960 then
      nb29[(i-928)]?
     else
      nb30[(i-960)]?
   else
    if i<1056 then
     if i<1024 then
      nb31[(i-992)]?
     else
      nb32[(i-1024)]?
    else
     if i<1088 then
      nb33[(i-1056)]?
     else
      if i<1120 then
       nb34[(i-1088)]?
      else
       nb35[(i-1120)]?
def fastViews : Fast.Table View := ⟨150,viewsGet⟩
def fastNodes : Fast.Table Node := ⟨1143,nodesGet⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem certifiedRoots : Fast.passBlock (Fast.checkRootAt fastViews fastNodes) 0 150 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn0 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 24 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn24 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 24 24 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn48 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 48 24 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn72 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 72 24 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn96 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 96 24 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn120 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 120 24 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn144 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 144 24 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn168 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 168 24 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn192 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 192 24 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn216 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 216 24 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn240 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 240 24 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn264 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 264 24 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn288 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 288 24 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn312 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 312 24 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn336 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 336 24 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn360 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 360 24 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn384 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 384 24 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn408 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 408 24 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn432 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 432 24 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn456 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 456 24 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn480 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 480 24 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn504 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 504 24 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn528 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 528 24 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn552 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 552 24 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn576 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 576 24 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn600 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 600 24 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn624 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 624 24 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn648 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 648 24 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn672 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 672 24 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn696 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 696 24 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn720 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 720 24 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn744 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 744 24 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn768 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 768 24 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn792 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 792 24 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn816 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 816 24 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn840 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 840 24 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn864 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 864 24 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn888 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 888 24 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn912 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 912 24 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn936 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 936 24 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn960 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 960 24 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn984 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 984 24 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn1008 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 1008 24 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn1032 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 1032 24 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn1056 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 1056 24 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn1080 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 1080 24 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn1104 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 1104 24 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn1128 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 1128 15 = true := by decide +kernel
theorem mn1 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 48 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 24 24 cn0 cn24
theorem mn2 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 72 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 48 24 mn1 cn48
theorem mn3 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 96 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 72 24 mn2 cn72
theorem mn4 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 120 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 96 24 mn3 cn96
theorem mn5 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 144 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 120 24 mn4 cn120
theorem mn6 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 168 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 144 24 mn5 cn144
theorem mn7 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 192 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 168 24 mn6 cn168
theorem mn8 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 216 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 192 24 mn7 cn192
theorem mn9 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 240 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 216 24 mn8 cn216
theorem mn10 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 264 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 240 24 mn9 cn240
theorem mn11 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 288 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 264 24 mn10 cn264
theorem mn12 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 312 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 288 24 mn11 cn288
theorem mn13 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 336 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 312 24 mn12 cn312
theorem mn14 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 360 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 336 24 mn13 cn336
theorem mn15 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 384 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 360 24 mn14 cn360
theorem mn16 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 408 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 384 24 mn15 cn384
theorem mn17 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 432 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 408 24 mn16 cn408
theorem mn18 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 456 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 432 24 mn17 cn432
theorem mn19 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 480 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 456 24 mn18 cn456
theorem mn20 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 504 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 480 24 mn19 cn480
theorem mn21 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 528 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 504 24 mn20 cn504
theorem mn22 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 552 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 528 24 mn21 cn528
theorem mn23 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 576 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 552 24 mn22 cn552
theorem mn24 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 600 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 576 24 mn23 cn576
theorem mn25 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 624 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 600 24 mn24 cn600
theorem mn26 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 648 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 624 24 mn25 cn624
theorem mn27 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 672 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 648 24 mn26 cn648
theorem mn28 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 696 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 672 24 mn27 cn672
theorem mn29 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 720 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 696 24 mn28 cn696
theorem mn30 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 744 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 720 24 mn29 cn720
theorem mn31 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 768 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 744 24 mn30 cn744
theorem mn32 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 792 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 768 24 mn31 cn768
theorem mn33 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 816 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 792 24 mn32 cn792
theorem mn34 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 840 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 816 24 mn33 cn816
theorem mn35 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 864 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 840 24 mn34 cn840
theorem mn36 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 888 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 864 24 mn35 cn864
theorem mn37 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 912 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 888 24 mn36 cn888
theorem mn38 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 936 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 912 24 mn37 cn912
theorem mn39 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 960 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 936 24 mn38 cn936
theorem mn40 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 984 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 960 24 mn39 cn960
theorem mn41 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 1008 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 984 24 mn40 cn984
theorem mn42 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 1032 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 1008 24 mn41 cn1008
theorem mn43 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 1056 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 1032 24 mn42 cn1032
theorem mn44 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 1080 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 1056 24 mn43 cn1056
theorem mn45 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 1104 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 1080 24 mn44 cn1080
theorem mn46 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 1128 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 1104 24 mn45 cn1104
theorem mn47 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 1143 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 1128 15 mn46 cn1128
theorem certifiedNodes : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 1143 = true := mn47
def rootViewIdx : Nat := 149

end SignedProjection

abbrev W64 := BitVec 64

def pt64 (m : ℕ) : X := fun i : Fin 7 =>
  match i.val with
  | 0 => m.testBit 0
  | 1 => m.testBit 1
  | 2 => m.testBit 2
  | 3 => true
  | 4 => m.testBit 3
  | 5 => m.testBit 4
  | _ => m.testBit 5

def proj64 (f : F) : W64 :=
  (BitVec.ofBoolListLE
    (List.ofFn fun m : Fin 64 => f (pt64 m.val))).cast
    List.length_ofFn

theorem proj64_getLsbD (f : F) (m : ℕ) :
    (proj64 f).getLsbD m = if m < 64 then f (pt64 m) else false := by
  simp only [proj64, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  by_cases hm : m < 64 <;> simp [hm]

def norm64 (w : W64) : W64 := if w[0] then ~~~w else w

theorem norm64_not (w : W64) : norm64 (~~~w) = norm64 w := by
  unfold norm64
  cases hw : w[0] <;> simp [hw]

set_option maxRecDepth 32000 in
theorem norm64_const (b : Bool) : norm64 (proj64 (fun _ => b)) = 0 := by
  cases b <;> decide +kernel

theorem norm64_zero : norm64 0 = 0 := by decide
theorem norm64_allOnes : norm64 (BitVec.allOnes 64) = 0 := by decide

theorem signedOps64_zero_bit (a b z : W64) (ha : a[0] = false) (hb : b[0] = false)
    (hz : z ∈ SignedProjection.signedOps a b) : z[0] = false := by
  simp only [SignedProjection.signedOps, List.mem_toFinset, List.mem_cons,
    List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl <;> simp [ha, hb]

theorem proj64_not (f : F) : proj64 (fun x => !f x) = ~~~(proj64 f) := by
  apply BitVec.eq_of_getLsbD_eq
  intro m
  rw [BitVec.getLsbD_not, proj64_getLsbD, proj64_getLsbD]
  by_cases hm : m < 64 <;> simp [hm]

theorem proj64_and (a b : F) : proj64 (comb true a b) = proj64 a &&& proj64 b := by
  apply BitVec.eq_of_getLsbD_eq
  intro m
  rw [BitVec.getLsbD_and, proj64_getLsbD, proj64_getLsbD, proj64_getLsbD]
  by_cases hm : m < 64 <;> simp [hm, comb]

theorem proj64_or (a b : F) : proj64 (comb false a b) = proj64 a ||| proj64 b := by
  apply BitVec.eq_of_getLsbD_eq
  intro m
  rw [BitVec.getLsbD_or, proj64_getLsbD, proj64_getLsbD, proj64_getLsbD]
  by_cases hm : m < 64 <;> simp [hm, comb]

def Holds64 (S : Finset W64) (w : W64) : Prop :=
  norm64 w = 0 ∨ norm64 w ∈ S

theorem holds64_comb (S : Finset W64) (hS0 : ∀ u ∈ S, u[0] = false)
    (t : Bool) (a b : F) (ha : Holds64 S (proj64 a)) (hb : Holds64 S (proj64 b)) :
    Holds64 S (proj64 (comb t a b)) ∨
      ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ ∃ z ∈ SignedProjection.signedOps u v,
        Holds64 (insert z S) (proj64 (comb t a b)) := by
  have h64 : ∀ (x y : W64) (hx : norm64 x = 0 ∨ norm64 x ∈ S) (hy : norm64 y = 0 ∨ norm64 y ∈ S),
      (norm64 (if t then x &&& y else x ||| y) = 0 ∨ norm64 (if t then x &&& y else x ||| y) ∈ S) ∨
      ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ ∃ z ∈ SignedProjection.signedOps u v,
        norm64 (if t then x &&& y else x ||| y) = 0 ∨
        norm64 (if t then x &&& y else x ||| y) ∈ insert z S := by
    intro x y hx hy
    have hz_all : ∀ u : W64, norm64 u = 0 → u = 0 ∨ u = ~~~0 := by
      intro u hu
      unfold norm64 at hu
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
          rw [show (0 : W64) ||| y = y from BitVec.zero_or]; exact hy
        · left; simp only [ite_true]
          rw [show (0 : W64) &&& y = 0 from BitVec.zero_and]; exact norm64_zero
      · left
        cases t
        · left
          change norm64 (BitVec.allOnes 64 ||| y) = 0
          rw [BitVec.allOnes_or]; exact norm64_allOnes
        · change norm64 (BitVec.allOnes 64 &&& y) = 0 ∨ norm64 (BitVec.allOnes 64 &&& y) ∈ S
          rw [BitVec.allOnes_and]; exact hy
    rcases hy with hy0 | hym
    · rcases hz_all y hy0 with rfl | rfl
      · left
        cases t
        · simp only [Bool.false_eq_true, ite_false]
          rw [show x ||| (0 : W64) = x from BitVec.or_zero]; exact Or.inr hxm
        · left; simp only [ite_true]
          rw [show x &&& (0 : W64) = 0 from BitVec.and_zero]; exact norm64_zero
      · left
        cases t
        · left
          change norm64 (x ||| BitVec.allOnes 64) = 0
          rw [BitVec.or_allOnes]; exact norm64_allOnes
        · change norm64 (x &&& BitVec.allOnes 64) = 0 ∨ norm64 (x &&& BitVec.allOnes 64) ∈ S
          rw [BitVec.and_allOnes]; exact Or.inr hxm
    have ex : x = norm64 x ∨ x = ~~~(norm64 x) := by
      unfold norm64; cases h : x[0] <;> simp
    have ey : y = norm64 y ∨ y = ~~~(norm64 y) := by
      unfold norm64; cases h : y[0] <;> simp
    generalize hu_eq : norm64 x = u at hxm ex
    generalize hv_eq : norm64 y = v at hym ey
    have hu0 : u[0] = false := hS0 u hxm
    have hv0 : v[0] = false := hS0 v hym
    by_cases huv : u = v
    · left
      subst huv
      rcases ex with hxu | hxu <;> rcases ey with hyv | hyv <;> rw [hxu, hyv] <;> cases t <;>
        simp only [Bool.false_eq_true, ite_false, ite_true, BitVec.and_self, BitVec.or_self,
          BitVec.and_not_self, BitVec.not_and_self, BitVec.or_not_self, BitVec.not_or_self,
          norm64_not, norm64_zero, norm64_allOnes]
      all_goals first
        | exact Or.inl trivial
        | exact Or.inr (by simpa [norm64, hu0] using hxm)
    · right
      refine ⟨u, hxm, v, hym, huv, ?_⟩
      have n_of (z : W64) (hz : z ∈ SignedProjection.signedOps u v) : norm64 z = z := by
        unfold norm64; simp [signedOps64_zero_bit u v z hu0 hv0 hz]
      have step_ok (z : W64) (hz : z ∈ SignedProjection.signedOps u v)
          (heq : norm64 (if t then x &&& y else x ||| y) = z) :
          ∃ z ∈ SignedProjection.signedOps u v, norm64 (if t then x &&& y else x ||| y) = 0 ∨
            norm64 (if t then x &&& y else x ||| y) ∈ insert z S :=
        ⟨z, hz, Or.inr (by simp [heq])⟩
      rcases ex with hxu | hxu <;> rcases ey with hyv | hyv <;> cases t
      · exact step_ok (u ||| v) (by simp [SignedProjection.signedOps]) (by rw [hxu, hyv]; simp only [Bool.false_eq_true, ite_false]; exact n_of _ (by simp [SignedProjection.signedOps]))
      · exact step_ok (u &&& v) (by simp [SignedProjection.signedOps]) (by rw [hxu, hyv]; simp only [ite_true]; exact n_of _ (by simp [SignedProjection.signedOps]))
      · exact step_ok (v &&& ~~~u) (by simp [SignedProjection.signedOps]) (by
          rw [hxu, hyv]; simp only [Bool.false_eq_true, ite_false]
          rw [show u ||| ~~~v = ~~~(v &&& ~~~u) by
            rw [BitVec.not_and, BitVec.not_not, BitVec.or_comm], norm64_not]
          exact n_of _ (by simp [SignedProjection.signedOps]))
      · exact step_ok (u &&& ~~~v) (by simp [SignedProjection.signedOps]) (by rw [hxu, hyv]; simp only [ite_true]; exact n_of _ (by simp [SignedProjection.signedOps]))
      · exact step_ok (u &&& ~~~v) (by simp [SignedProjection.signedOps]) (by
          rw [hxu, hyv]; simp only [Bool.false_eq_true, ite_false]
          rw [show ~~~u ||| v = ~~~(u &&& ~~~v) by
            rw [BitVec.not_and, BitVec.not_not], norm64_not]
          exact n_of _ (by simp [SignedProjection.signedOps]))
      · exact step_ok (v &&& ~~~u) (by simp [SignedProjection.signedOps]) (by
          rw [hxu, hyv]; simp only [ite_true]; rw [BitVec.and_comm]; exact n_of _ (by simp [SignedProjection.signedOps]))
      · exact step_ok (u &&& v) (by simp [SignedProjection.signedOps]) (by
          rw [hxu, hyv]; simp only [Bool.false_eq_true, ite_false]
          rw [show ~~~u ||| ~~~v = ~~~(u &&& v) from BitVec.not_and.symm, norm64_not]
          exact n_of _ (by simp [SignedProjection.signedOps]))
      · exact step_ok (u ||| v) (by simp [SignedProjection.signedOps]) (by
          rw [hxu, hyv]; simp only [ite_true]
          rw [show ~~~u &&& ~~~v = ~~~(u ||| v) from BitVec.not_or.symm, norm64_not]
          exact n_of _ (by simp [SignedProjection.signedOps]))
  have hc : proj64 (comb t a b) = if t then proj64 a &&& proj64 b else proj64 a ||| proj64 b := by
    cases t
    · exact proj64_or a b
    · exact proj64_and a b
  rw [hc]
  exact h64 (proj64 a) (proj64 b) ha hb

theorem holds64_of_av {s : Set F} {S : Finset W64} (hS : ∀ g ∈ s, Holds64 S (proj64 g))
    {f : F} (hf : Av s f) : Holds64 S (proj64 f) := by
  rcases hf with ⟨c, rfl⟩ | ⟨u, hu, heq⟩
  · exact Or.inl (norm64_const c)
  · rcases heq with h | h
    · rw [h]; exact hS u hu
    · rw [h, proj64_not]; simpa [Holds64, norm64_not] using hS u hu

theorem prog_to_build64 {s : Set F} {f : F} {k : ℕ} (p : Prog s f k) :
    ∀ S : Finset W64, (∀ u ∈ S, u[0] = false) → (∀ g ∈ s, Holds64 S (proj64 g)) →
      norm64 (proj64 f) ≠ 0 → CoreSigned.build SignedProjection.signedOps (norm64 (proj64 f)) k S := by
  induction p with
  | @done s f h =>
    intro S _ hS hnz
    exact (holds64_of_av hS h).resolve_left hnz
  | @gate s f a b k tag ha hb tail ih =>
    intro S hS0 hS hnz
    have hha := holds64_of_av hS ha
    have hhb := holds64_of_av hS hb
    rcases holds64_comb S hS0 tag a b hha hhb with h0 | ⟨u, hu, v, hv, hne, z, hz, h1⟩
    · refine Or.inl (ih S hS0 ?_ hnz)
      intro g hg
      rcases Set.mem_insert_iff.mp hg with rfl | hg
      · exact h0
      · exact hS g hg
    · refine Or.inr ⟨u, hu, v, hv, hne, z, hz, ih (insert z S) ?_ ?_ hnz⟩
      · intro w hw
        rcases Finset.mem_insert.mp hw with h | hw
        · rw [h]; exact signedOps64_zero_bit u v z (hS0 u hu) (hS0 v hv) hz
        · exact hS0 w hw
      · intro g hg
        rcases Set.mem_insert_iff.mp hg with rfl | hg
        · exact h1
        · rcases hS g hg with h0' | hm'
          · exact Or.inl h0'
          · exact Or.inr (Finset.mem_insert_of_mem hm')

def vars64 : List W64 :=
  [0xaaaaaaaaaaaaaaaa#64, 0xcccccccccccccccc#64, 0xf0f0f0f0f0f0f0f0#64,
   0xff00ff00ff00ff00#64, 0xffff0000ffff0000#64, 0xffffffff00000000#64]

def f1 : F := rs 3 true target

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem f1_norm : norm64 (proj64 f1) = 0xeae8aaa8eaa8a8a8#64 := by decide +kernel

def rootMatches64 (item : Option SignedProjection.View) : Bool :=
  match item with
  | none => false
  | some v => SignedProjection.vg v == (0xeae8aaa8eaa8a8a8#64 : W64) &&
      SignedProjection.vk v == 9 &&
      (SignedProjection.vs v).toFinset == vars64.toFinset

theorem no_f1_9 : ¬ CoreSigned.build SignedProjection.signedOps (0xeae8aaa8eaa8a8a8#64 : W64) 9 vars64.toFinset := by
  have shape : rootMatches64 (SignedProjection.Fast.get SignedProjection.fastViews SignedProjection.rootViewIdx) = true := by
    decide +kernel
  cases ev : SignedProjection.Fast.get SignedProjection.fastViews SignedProjection.rootViewIdx with
  | none => simp [rootMatches64, ev] at shape
  | some v =>
    have valid := SignedProjection.Fast.certified_view SignedProjection.fastViews SignedProjection.fastNodes
      SignedProjection.certifiedRoots SignedProjection.certifiedNodes ev
    simp only [rootMatches64, ev, Bool.and_eq_true, beq_iff_eq] at shape
    rcases shape with ⟨⟨hg, hk⟩, hs⟩
    unfold SignedProjection.ViewOK at valid
    rw [hg, hk, hs] at valid
    exact valid

set_option maxRecDepth 32000 in
theorem low10_f1 : Low 10 f1 := by
  intro k p
  by_contra hlt
  have hk : k ≤ 9 := by omega
  have hb : CoreSigned.build SignedProjection.signedOps (norm64 (proj64 f1)) k vars64.toFinset := by
    apply prog_to_build64 p vars64.toFinset
    · intro u hu
      simp only [vars64, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact Or.inr (by decide +kernel)
      · exact Or.inr (by decide +kernel)
      · exact Or.inr (by decide +kernel)
      · exact Or.inl (by decide +kernel)
      · exact Or.inr (by decide +kernel)
      · exact Or.inr (by decide +kernel)
      · exact Or.inr (by decide +kernel)
    · rw [f1_norm]; decide
  rw [f1_norm] at hb
  exact no_f1_9 (SignedProjection.pad_build hk hb)

theorem nsmp1 : ¬ Smp 3 true target :=
  good_at (i := 3) (c := true) (f := target) 49 0 3 (by decide +kernel)

theorem low11_target : Low 11 target :=
  one 3 true nsmp1 low10_f1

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


theorem lower : ∀ t : ℕ, HasCircuitSize 7 target t → 12 ≤ t := by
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
  have h11 := low11_target k p
  change gs.length ≤ t at hsize
  omega

end PEqualNP.Outside.V_meta_95764__k12_aux

theorem PEqualNP.Outside.V_meta_95764__k12 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (28365991152858600897488564353712478039 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (28365991152858600897488564353712478039 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_95764__k12_aux.upper, PEqualNP.Outside.V_meta_95764__k12_aux.lower⟩
