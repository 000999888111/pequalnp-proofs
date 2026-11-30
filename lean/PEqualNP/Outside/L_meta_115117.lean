import Mathlib.Tactic.Convert
import Mathlib.Tactic.Tauto
import PEqualNP.Defs


namespace PEqualNP.Outside.L_meta_115117

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev X := Fin 7 → Bool
abbrev F := X → Bool

def Cst (f : F) : Prop := ∃ b, f = fun _ => b

def Av (s : Set F) (f : F) : Prop := Cst f ∨ ∃ u ∈ s, f = u ∨ f = fun x => !u x

def comb (t : Bool) (a b : F) : F := fun x => if t then a x && b x else a x || b x

def rs (i : Fin 7) (c : Bool) (f : F) : F := fun x => f (Function.update x i c)

def Ind (i : Fin 7) (f : F) : Prop := ∀ x b, f (Function.update x i b) = f x

def Smp (i : Fin 7) (c : Bool) (f : F) : Prop := Ind i f ∨ Cst (rs i c f)

def LI (i : Fin 7) (f : F) : Prop := Ind i f ∨ ∃ e, f = fun x => xor (x i) e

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

theorem li_av {s : Set F} {i} (hs : ∀ u ∈ s, LI i u) {f} (h : Av s f) : LI i f := by
  rcases h with ⟨b, rfl⟩ | ⟨u, hu, rfl | rfl⟩
  · exact Or.inl fun _ _ => rfl
  · exact hs _ hu
  · rcases hs _ hu with h | ⟨e, rfl⟩
    · exact Or.inl fun x b => congrArg not (h x b)
    · exact Or.inr ⟨!e, by funext x; cases e <;> simp⟩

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

theorem li_smp {i c f} (h : LI i f) : Smp i c f := by
  rcases h with h | ⟨e, rfl⟩
  · exact Or.inl h
  · exact Or.inr ⟨xor c e, by funext x; simp [rs]⟩

theorem kill {i : Fin 7} {t : Bool} {a b : F} (h : (∃ e, a = fun x => xor (x i) e) ∨
    ∃ e, b = fun x => xor (x i) e) : ∃ c, Cst (rs i c (comb t a b)) := by
  rcases h with ⟨e, rfl⟩ | ⟨e, rfl⟩
  · refine ⟨xor e (!t), !t, ?_⟩
    funext x
    cases t <;> cases e <;> simp [rs, comb]
  · refine ⟨xor e (!t), !t, ?_⟩
    funext x
    cases t <;> cases e <;> simp [rs, comb]

theorem double {i : Fin 7} {s : Set F} {f k} (p : Prog s f k) (hs : ∀ u ∈ s, LI i u)
    (hf : ∀ c, ¬ Smp i c f) :
    ∃ c, ∀ t : Set F, (∀ u ∈ s, Av t (rs i c u)) → ∃ j, j + 2 ≤ k ∧ Prog t (rs i c f) j := by
  induction p with
  | done h => exact absurd (li_smp (li_av hs h)) (hf true)
  | @gate s f a b k tag ha hb tail ih =>
    by_cases hl : (∃ e, a = fun x => xor (x i) e) ∨ ∃ e, b = fun x => xor (x i) e
    · obtain ⟨c, hc⟩ := kill (t := tag) hl
      refine ⟨c, fun t ht => ?_⟩
      obtain ⟨j, hj, q⟩ := strict tail t (by
        intro u hu
        rcases Set.mem_insert_iff.mp hu with rfl | hu
        · exact Or.inl hc
        · exact ht _ hu) (by
        intro u hu
        rcases Set.mem_insert_iff.mp hu with rfl | hu
        · exact Or.inr hc
        · exact li_smp (hs _ hu)) (hf c)
      exact ⟨j, by omega, q⟩
    · have ia := (li_av hs ha).resolve_right (fun h => hl (.inl h))
      have ib := (li_av hs hb).resolve_right (fun h => hl (.inr h))
      obtain ⟨c, hc⟩ := ih (by
        intro u hu
        rcases Set.mem_insert_iff.mp hu with rfl | hu
        · exact Or.inl fun x e => by simp only [comb, ia x e, ib x e]
        · exact hs _ hu) hf
      refine ⟨c, fun t ht => ?_⟩
      obtain ⟨j, hj, q⟩ := hc (insert (comb tag (rs i c a) (rs i c b)) t) (by
        intro u hu
        rcases Set.mem_insert_iff.mp hu with rfl | hu
        · exact av_mem (Set.mem_insert _ _)
        · exact av_ins _ (ht _ hu))
      exact ⟨j + 1, by omega, .gate tag (av_rs ht ha) (av_rs ht hb) q⟩

def stock : Set F := Set.range fun (i : Fin 7) (x : X) => x i

theorem stock_li (i) : ∀ u ∈ stock, LI i u := by
  rintro _ ⟨j, rfl⟩
  by_cases h : j = i
  · subst h
    exact Or.inr ⟨false, by simp⟩
  · exact Or.inl fun x b => by simp [Function.update_of_ne h]

theorem stock_rs (i c) : ∀ u ∈ stock, Av stock (rs i c u) := by
  rintro _ ⟨j, rfl⟩
  by_cases h : j = i
  · subst h
    exact Or.inl ⟨c, by funext x; simp [rs]⟩
  · exact Or.inr ⟨_, ⟨j, rfl⟩, Or.inl (by funext x; simp [rs, Function.update_of_ne h])⟩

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

def Low (n : ℕ) (f : F) : Prop := ∀ k, Prog stock f k → n ≤ k

theorem one {n f} (i c) (h : ¬ Smp i c f) (t : Low n (rs i c f)) : Low (n + 1) f := by
  intro k p
  obtain ⟨j, hj, q⟩ := strict p stock (stock_rs i c) (fun u hu => li_smp (stock_li i u hu))
    h
  have := t j q
  omega

theorem two {n f} (i) (h0 : ¬ Smp i false f) (h1 : ¬ Smp i true f)
    (t0 : Low n (rs i false f)) (t1 : Low n (rs i true f)) : Low (n + 2) f := by
  intro k p
  obtain ⟨c, hc⟩ := double p (stock_li i) (by
    intro c
    cases c
    · exact h0
    · exact h1)
  obtain ⟨j, hj, q⟩ := hc stock (stock_rs i c)
  cases c
  · have := t0 j q
    omega
  · have := t1 j q
    omega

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

theorem all_not_not {n : ℕ} {f : F} (hl : Low n f) (gs : List Gate) (o : ℕ)
    (hg : ∀ g ∈ gs, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2)
    (hn : gs.length ≤ n)
    (he : ∀ x : X, Circuit.eval ⟨gs, o⟩ (List.ofFn x) = f x) :
    ∀ g ∈ gs, (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2 := by
  obtain ⟨k, hk, p⟩ := toProg gs hg o
    (List.ofFn fun (i : Fin 7) (x : X) => x i) stock (by
      intro u hu
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hu
      exact av_mem ⟨i, rfl⟩)
  have e : rd (gs.foldl (fun w g => w ++ [gv w g])
      (List.ofFn fun (i : Fin 7) (x : X) => x i)) o = f := by
    funext x
    rw [← he x, rd, fold_eval, List.map_ofFn]
    rfl
  rw [e] at p
  have h := hl k p
  have hle := List.length_filter_le (fun g => !isNot g) gs
  have hall : ∀ g ∈ gs, (!isNot g) = true := by
    rw [← List.length_filter_eq_length_iff]
    omega
  intro g hm
  have h2 := hall g hm
  refine ⟨?_, (hg g hm).2⟩
  rcases (hg g hm).1 with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · simp [isNot, h] at h2

namespace CoreSearch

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

abbrev W := BitVec 128

def ops (x y : W) : List W := [x &&& y, x ||| y, x &&& ~~~y, y &&& ~~~x]
def sep (x : W) : BitVec 64 := ((x >>> 64) ^^^ x).setWidth 64
def cuts (ws : List W) : BitVec 64 := ws.foldr (fun w v => sep w ||| v) 0
def goal : W := (-1 : BitVec 64) ++ (0 : BitVec 64)
def singles {α : Type} : List α → List (α × List α)
  | [] => []
  | a :: rest => (a, rest) :: (singles rest).map (fun (b, bs) => (b, a :: bs))

def pairs {α : Type} : List α → List (α × α × List α)
  | [] => []
  | a :: rest => (singles rest).map (fun (b, bs) => (a, b, bs)) ++
      (pairs rest).map (fun (b, c, bs) => (b, c, a :: bs))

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

abbrev basicOps (a b : W) : Finset W := (ops a b).toFinset

def differs (i : Fin 64) (w : W) : Prop :=
  w.getLsbD (64+i.val) ≠ w.getLsbD i.val

theorem ops_differs (i : Fin 64) (a b : W) (z : W) (hz : z ∈ basicOps a b)
    (hd : differs i z) : differs i a ∨ differs i b := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  by_contra! fail
  obtain ⟨ha,hb⟩ := fail
  apply hd
  unfold differs at ha hb
  simp only [not_not] at ha hb
  have hi : 64+i.val < 128 := by omega
  have hi' : i.val < 128 := by omega
  rcases hz with rfl | rfl | rfl | rfl <;>
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, hi, hi', decide_true,
      Bool.true_and, ha, hb]

theorem cuts_spec (ws : List W) (i : Fin 64) :
    (cuts ws).getLsbD i.val = true ↔ ∃ w ∈ ws, differs i w := by
  induction ws with
  | nil => simp [cuts]
  | cons a rest ih =>
    change (sep a ||| cuts rest).getLsbD i.val = true ↔ _
    rw [BitVec.getLsbD_or, Bool.or_eq_true, ih]
    have bx (p q : Bool) : Bool.xor p q = true ↔ p ≠ q := by cases p <;> cases q <;> decide
    simp [sep, i.isLt, differs, Nat.add_comm, bx]

theorem cuts_full {g : W} (hg : g = goal ∨ g = ~~~goal) {k : ℕ} {ws : List W}
    (h : live basicOps g k ws.toFinset) : cuts ws = -1 := by
  have hd : ∀ i, differs i g := by rcases hg with rfl | rfl <;> unfold differs <;> decide +kernel
  apply BitVec.eq_of_getElem_eq
  intro j hj
  have hw := live_separates (differs ⟨j, hj⟩) (hd ⟨j,hj⟩) (ops_differs ⟨j, hj⟩) h
  have hbit := (cuts_spec ws ⟨j, hj⟩).mpr (by simpa using hw)
  change (cuts ws)[j] = (BitVec.allOnes 64)[j]
  rw [BitVec.getElem_allOnes]
  simpa only [BitVec.getLsbD_eq_getElem hj] using hbit

theorem ops_swap (a b : W) : basicOps a b = basicOps b a := by
  ext z
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
  rw [BitVec.and_comm a b, BitVec.or_comm a b]
  tauto

def keepChoices (a b : W) (r : List W) : List (List W) := [r, a :: r, b :: r, a :: b :: r]

theorem recover_kept {ws r : List W} {a b : W} {needed : Finset W}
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

theorem singleton_list {goal : W} {ws : List W} (hn : ws.Nodup) (hs : ws.toFinset = {goal}) : ws = [goal] := by
  have hc := List.toFinset_card_of_nodup hn
  rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => simpa using hs
    | cons => simp at hc

def dispatch (extra : ℕ) (next : ℕ → List W → Bool) (a b : W) (r : List W) : Bool :=
  let base := cuts r
  (ops a b).any fun w =>
    let v := sep w ||| base
    ((v == -1) && next extra (w :: r)) ||
    ((extra != 0) && (((v ||| sep a == -1) && next (extra - 1) (w :: a :: r)) ||
                       ((v ||| sep b == -1) && next (extra - 1) (w :: b :: r)))) ||
    ((extra ≥ 2) && (v ||| sep a ||| sep b == -1) && next (extra - 2) (w :: a :: b :: r))

def optimized : ℕ → ℕ → List W → Bool
  | 0, _, ws => (ws == [goal] || ws == [~~~goal])
  | k + 1, extra, ws => (ws == [goal] || ws == [~~~goal]) ||
    (pairs ws).any (fun (a, b, r) => dispatch extra (optimized k) a b r)

theorem dispatch_complete {k extra : ℕ} {a b z : W} {r kept : List W}
    (next : ℕ → List W → Bool)
    (hz : z ∈ basicOps a b) (hk : kept ∈ keepChoices a b r)
    (he : extra + r.length = k) (hn : kept.length ≤ k)
    (hc : cuts (z :: kept) = -1) (ht : next (k - kept.length) (z :: kept) = true) :
    dispatch extra next a b r = true := by
  apply List.any_eq_true.mpr
  refine ⟨z, List.mem_toFinset.mp hz, ?_⟩
  simp [keepChoices] at hk
  rcases hk with rfl | rfl | rfl | rfl <;>
    simp only [cuts, List.foldr_cons] at hc ⊢ <;>
    (try simp only [List.length_cons] at *) <;>
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne]
  · left; left; exact ⟨hc, by convert ht using 2; omega⟩
  · left; right; exact ⟨by omega, .inl ⟨by convert hc using 1; ac_rfl, by convert ht using 2; omega⟩⟩
  · left; right; exact ⟨by omega, .inr ⟨by convert hc using 1; ac_rfl, by convert ht using 2; omega⟩⟩
  · right; exact ⟨⟨by omega, by convert hc using 1; ac_rfl⟩, by convert ht using 2; omega⟩

theorem optimized_complete {g : W} (hg : g = goal ∨ g = ~~~goal) (n : ℕ) (ws : List W) (extra : ℕ) (hn : ws.Nodup)
    (room : extra + ws.length = n + 1) (h : live basicOps g n ws.toFinset) :
    optimized n extra ws = true := by
  induction n generalizing ws extra with
  | zero => rcases hg with rfl | rfl <;> simp [optimized, singleton_list hn h]
  | succ k ih =>
    rcases first_live h with done | ⟨a, ha, b, hb, hab, z, hz, hout, needed, hs, tail⟩
    · rcases hg with rfl | rfl <;> simp [optimized, singleton_list hn done]
    · obtain ⟨r, hm, hp⟩ := pick_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab
      have go {a b : W} (perm : ws.Perm (a :: b :: r))
          (hset : ws.toFinset = insert a (insert b needed)) (hop : z ∈ basicOps a b) :
          dispatch extra (optimized k) a b r = true := by
        obtain ⟨kept, hk, hnk, hfin⟩ := recover_kept perm hn hset
        have hznew : z ∉ kept := by
          intro hu
          apply hout
          rw [hset]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hfin ▸ (List.mem_toFinset.mpr hu)))
        have hnd : (z :: kept).Nodup := List.nodup_cons.mpr ⟨hznew, hnk⟩
        have hl : live basicOps g k (z :: kept).toFinset := by
          simpa [hfin] using tail
        have hc := live_card hl
        rw [List.toFinset_card_of_nodup hnd, List.length_cons] at hc
        have len := perm.length_eq
        simp only [List.length_cons] at len
        apply dispatch_complete (k := k) (extra := extra) (optimized k) hop hk (by omega) (by omega) (cuts_full hg hl)
        apply ih _ _ hnd _ hl
        simp; omega
      simp only [optimized, Bool.or_eq_true, List.any_eq_true]
      right
      rcases hm with direct | swap
      · exact ⟨(a, b, r), direct, go hp hs hz⟩
      · exact ⟨(b, a, r), swap, go (hp.trans (.swap _ _ _)) (by rw [hs, Finset.insert_comm]) (ops_swap a b ▸ hz)⟩

def search (n : ℕ) (inputs : List W) : Bool :=
  inputs.sublists.any fun ws =>
    decide (ws.length ≤ n+1) && (cuts ws == -1) && optimized n (n+1-ws.length) ws

theorem search_complete {g : W} (hg : g = goal ∨ g = ~~~goal) (n : ℕ) (inputs : List W)
    (hn : inputs.Nodup) (h : build basicOps g n inputs.toFinset) : search n inputs = true := by
  classical
  obtain ⟨s,hs,hl⟩ := compress h
  let ws := inputs.filter (· ∈ s)
  have eq : ws.toFinset = s := by
    ext w
    simp only [ws, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
    exact fun hw => List.mem_toFinset.mp (hs hw)
  have hnd : ws.Nodup := hn.filter _
  have hl' : live basicOps g n ws.toFinset := eq.symm ▸ hl
  have sz := live_card hl'
  rw [List.toFinset_card_of_nodup hnd] at sz
  exact List.any_eq_true.mpr ⟨ws,List.mem_sublists.mpr (List.filter_sublist ..),
    by simp [sz, cuts_full hg hl', optimized_complete hg n ws _ hnd (by omega : n+1-ws.length+ws.length=n+1) hl']⟩

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def holds (av : Finset W) (z : W) : Prop :=
  z = 0 ∨ z = ~~~0 ∨ ∃ a ∈ av, z = a ∨ z = ~~~a

theorem holds_insert {av : Finset W} {z a : W} (h : holds av z) : holds (insert a av) z := by
  rcases h with h|h|⟨u,hu,he⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨u,Finset.mem_insert_of_mem hu,he⟩)

theorem holds_not {av : Finset W} {z : W} (h : holds av z) : holds av (~~~z) := by
  rcases h with rfl|rfl|⟨a,ha,he⟩
  · exact .inr (.inl rfl)
  · exact .inl BitVec.not_not
  · rcases he with he|he <;> rw [he]
    · exact .inr (.inr ⟨a, ha, .inr rfl⟩)
    · exact .inr (.inr ⟨a, ha, .inl BitVec.not_not⟩)

def reachable (av : Finset W) (z : W) : Prop :=
  holds av z ∨ ∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ w ∈ basicOps a b, holds (insert w av) z

theorem reachable_not {av : Finset W} {z : W} (h : reachable av z) : reachable av (~~~z) := by
  rcases h with h|⟨a,ha,b,hb,ne,w,hop,hw⟩
  · exact .inl (holds_not h)
  · exact .inr ⟨a,ha,b,hb,ne,w,hop,holds_not hw⟩

set_option maxRecDepth 5000 in
theorem and_reach {av : Finset W} {x y : W} (hx : holds av x) (hy : holds av y) :
    reachable av (x &&& y) := by
  have const : holds av (0 : W) := .inl rfl
  have oldx := hx
  rcases hx with rfl|rfl|⟨a,ha,ea⟩
  · rw [show (0 : W) &&& y = 0 from BitVec.zero_and]; exact .inl const
  · change reachable av (BitVec.allOnes 128 &&& y)
    rw [BitVec.allOnes_and]; exact .inl hy
  rcases hy with rfl|rfl|⟨b,hb,eb⟩
  · rw [show x &&& (0 : W) = 0 from BitVec.and_zero]; exact .inl const
  · change reachable av (x &&& BitVec.allOnes 128)
    rw [BitVec.and_allOnes]; exact .inl oldx
  by_cases h : a = b
  · subst b
    rcases ea with ea|ea <;> rcases eb with eb|eb <;> rw [ea,eb] <;>
      simp only [BitVec.and_self, BitVec.and_not_self, BitVec.not_and_self] <;>
      first | exact .inl const | exact .inl (.inr (.inr ⟨a,ha,.inl rfl⟩)) |
        exact .inl (.inr (.inr ⟨a,ha,.inr rfl⟩))
  have add (w : W) (hw : w ∈ basicOps a b) (z : W) (hz : z = w ∨ z = ~~~w) :
      reachable av z :=
    .inr ⟨a,ha,b,hb,h,w,hw,.inr (.inr ⟨w,Finset.mem_insert_self ..,hz⟩)⟩
  rcases ea with ea|ea <;> rcases eb with eb|eb <;> rw [ea,eb]
  · exact add _ (by simp [basicOps,ops] : a &&& b ∈ basicOps a b) _ (.inl rfl)
  · exact add _ (by simp [basicOps,ops] : a &&& ~~~b ∈ basicOps a b) _ (.inl rfl)
  · exact add _ (by simp [basicOps,ops] : b &&& ~~~a ∈ basicOps a b) _ (.inl (BitVec.and_comm ..))
  · exact add _ (by simp [basicOps,ops] : a ||| b ∈ basicOps a b) _ (.inr BitVec.not_or.symm)

theorem or_reach {av : Finset W} {x y : W} (hx : holds av x) (hy : holds av y) :
    reachable av (x ||| y) := by
  simpa only [BitVec.not_and, BitVec.not_not] using reachable_not (and_reach (holds_not hx) (holds_not hy))

private def natSep (w : Nat) : Nat := ((w >>> 64) ^^^ w) % 18446744073709551616

def natCuts (ws : List Nat) : Nat := ws.foldr (fun w v => natSep w ||| v) 0

private def natOps (x y : Nat) : List Nat :=
  [x &&& y, x ||| y, x &&& (340282366920938463463374607431768211455 - y), y &&& (340282366920938463463374607431768211455 - x)]

def forceWord (value : Nat) (next : Nat → Bool) : Bool :=
  match Nat.succ value with
  | 0 => next 0
  | Nat.succ prior => next prior

theorem forceWord_eq (value : Nat) (next : Nat → Bool) : forceWord value next = next value := rfl

def natDispatch (extra : Nat) (next : Nat → List Nat → Bool) (a b : Nat) (r : List Nat) : Bool :=
  forceWord (natCuts r) fun base =>
  (natOps a b).any fun raw => forceWord raw fun w =>
    forceWord (natSep w ||| base) fun v =>
    ((v == 18446744073709551615) && next extra (w :: r)) ||
    ((extra != 0) && (((v ||| natSep a == 18446744073709551615) && next (extra - 1) (w :: a :: r)) ||
                       ((v ||| natSep b == 18446744073709551615) && next (extra - 1) (w :: b :: r)))) ||
    ((extra ≥ 2) && (v ||| natSep a ||| natSep b == 18446744073709551615) && next (extra - 2) (w :: a :: b :: r))

def natOptimized : Nat → Nat → List Nat → Bool
  | 0, _, ws => (ws == [340282366920938463444927863358058659840] || ws == [18446744073709551615])
  | k + 1, extra, ws => (ws == [340282366920938463444927863358058659840] || ws == [18446744073709551615]) ||
    (pairs ws).any (fun (a, b, r) => natDispatch extra (natOptimized k) a b r)

def replay (n : Nat) (roots : List Nat) : Bool :=
  roots.sublists.any fun ws =>
    decide (ws.length ≤ n + 1) && (natCuts ws == 18446744073709551615) && natOptimized n (n + 1 - ws.length) ws

private theorem natSep_eq (w : W) : natSep w.toNat = (sep w).toNat := by
  simp only [natSep, sep, BitVec.toNat_setWidth, BitVec.toNat_xor, BitVec.toNat_ushiftRight]

private theorem natCuts_eq (ws : List W) : natCuts (ws.map BitVec.toNat) = (cuts ws).toNat := by
  induction ws with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.map_cons, natCuts, cuts, List.foldr_cons] at ih ⊢
    rw [natSep_eq, ih, BitVec.toNat_or]

private theorem natOps_eq (a b : W) : natOps a.toNat b.toNat = (ops a b).map BitVec.toNat := by
  simp only [natOps, ops, List.map_cons, List.map_nil, BitVec.toNat_and, BitVec.toNat_or, BitVec.toNat_not]

private theorem beqNat {n : ℕ} (x y : BitVec n) : (x.toNat == y.toNat) = (x == y) :=
  Bool.eq_iff_iff.mpr (by simp only [beq_iff_eq, BitVec.toNat_inj])

private theorem beqSingle (ws : List W) (w : W) :
    (ws.map BitVec.toNat == [w.toNat]) = (ws == [w]) := by
  cases ws with
  | nil => rfl
  | cons a rest =>
    cases rest with
    | nil => simpa [List.beq] using beqNat a w
    | cons b other => simp [beqNat]

private theorem singles_map {α β : Type} (f : α → β) (ws : List α) :
    singles (ws.map f) = (singles ws).map (fun (a, r) => (f a, r.map f)) := by
  induction ws with
  | nil => rfl
  | cons a r ih => simp only [List.map_cons, singles, ih, List.map_map]; rfl

private theorem pairs_map {α β : Type} (f : α → β) (ws : List α) :
    pairs (ws.map f) = (pairs ws).map (fun (a, b, r) => (f a, f b, r.map f)) := by
  induction ws with
  | nil => rfl
  | cons a r ih =>
    simp only [List.map_cons, pairs, singles_map, ih, List.map_append, List.map_map]
    rfl

private theorem natDispatch_eq (extra : ℕ) (a b : W) (r : List W)
    (natNext : Nat → List Nat → Bool) (wordNext : Nat → List W → Bool)
    (next_eq : ∀ e ws, natNext e (ws.map BitVec.toNat) = wordNext e ws) :
    natDispatch extra natNext a.toNat b.toNat (r.map BitVec.toNat) =
      dispatch extra wordNext a b r := by
  simp only [natDispatch, forceWord_eq, dispatch, natOps_eq, List.any_map]
  congr 1
  funext w
  have hmask : 18446744073709551615 = (-1 : BitVec 64).toNat := rfl
  have h0 := next_eq extra (w :: r)
  have ha := next_eq (extra - 1) (w :: a :: r)
  have hb := next_eq (extra - 1) (w :: b :: r)
  have hab := next_eq (extra - 2) (w :: a :: b :: r)
  simp only [List.map_cons] at h0 ha hb hab
  simp only [Function.comp_apply, natSep_eq, natCuts_eq, ← BitVec.toNat_or, hmask, beqNat, h0, ha, hb, hab]


private theorem natOptimized_eq (fuel extra : ℕ) (ws : List W) :
    natOptimized fuel extra (ws.map BitVec.toNat) = optimized fuel extra ws := by
  have h1 : 340282366920938463444927863358058659840 = goal.toNat := rfl
  have h2 : 18446744073709551615 = (~~~goal).toNat := rfl
  induction fuel generalizing extra ws with
  | zero => simp only [optimized, natOptimized, h1, h2, beqSingle]
  | succ n ih =>
    simp only [optimized, natOptimized, h1, h2, beqSingle, pairs_map, List.any_map]
    congr 1
    congr 1
    funext p
    obtain ⟨a, b, r⟩ := p
    exact natDispatch_eq extra a b r (natOptimized n) (optimized n) ih

theorem replay_eq (n : ℕ) (ws : List W) : replay n (ws.map BitVec.toNat) = search n ws := by
  have hmask : 18446744073709551615 = (-1 : BitVec 64).toNat := rfl
  simp only [replay, search, List.sublists_map, List.any_map]
  congr 1
  funext ws
  simp only [Function.comp_apply, List.length_map, natCuts_eq, hmask, beqNat, natOptimized_eq]

def columnBit (w : W) (i : Fin 128) : Bool := w[i.val]

def point (columns : List W) (i : Fin 128) : X :=
  fun j => columnBit (columns.getD j.val 0) i

def Rep (queries : Fin 128 → X) (f : F) (w : W) : Prop :=
  ∀ i, f (queries i) = columnBit w i

theorem rep_not {queries f w} (h : Rep queries f w) :
    Rep queries (fun x => !f x) (~~~w) := by
  intro i
  simpa only [columnBit, BitVec.getElem_not] using congrArg not (h i)

theorem rep_comb {queries a b wa wb} (ha : Rep queries a wa) (hb : Rep queries b wb) (t : Bool) :
    Rep queries (comb t a b) (if t then wa &&& wb else wa ||| wb) := by
  intro i
  cases t <;> simp [comb, columnBit, ha i, hb i]

theorem rep_av {queries : Fin 128 → X} {s : Set F} {f : F} {roots : Finset W}
    (inv : ∀ u ∈ s, ∃ w, Rep queries u w ∧ holds roots w) (h : Av s f) :
    ∃ w, Rep queries f w ∧ holds roots w := by
  rcases h with ⟨b, rfl⟩ | ⟨u, hu, rfl | rfl⟩
  · cases b
    · exact ⟨0, fun i => by simp [columnBit], .inl rfl⟩
    · refine ⟨~~~0, ?_, .inr (.inl rfl)⟩
      intro i
      exact (BitVec.getElem_allOnes i.val i.isLt).symm
  · exact inv _ hu
  · obtain ⟨w, hw, hav⟩ := inv _ hu
    exact ⟨~~~w, rep_not hw, holds_not hav⟩

theorem project_prog {queries : Fin 128 → X} {g : W}
    (nonzero : g ≠ 0) (nonone : g ≠ ~~~0)
    {s : Set F} {f : F} {k : ℕ} (p : Prog s f k) (target : Rep queries f g) :
    ∀ roots : Finset W, (∀ u ∈ s, ∃ w, Rep queries u w ∧ holds roots w) →
      build basicOps g k roots ∨ build basicOps (~~~g) k roots := by
  induction p with
  | done av =>
    intro roots inv
    obtain ⟨w, hw, hp⟩ := rep_av inv av
    have e : w = g := BitVec.eq_of_getElem_eq (fun i hi => (hw ⟨i, hi⟩).symm.trans (target ⟨i, hi⟩))
    subst w
    rcases hp with h | h | ⟨v, hv, h | h⟩
    · exact (nonzero h).elim
    · exact (nonone h).elim
    · exact .inl (h.symm ▸ hv)
    · right
      change ~~~g ∈ roots
      rw [h, BitVec.not_not]
      exact hv
  | @gate s f a b k t ha hb tail ih =>
    intro roots inv
    obtain ⟨wa, hwa, ava⟩ := rep_av inv ha
    obtain ⟨wb, hwb, avb⟩ := rep_av inv hb
    let z := if t then wa &&& wb else wa ||| wb
    have hz : Rep queries (comb t a b) z := rep_comb hwa hwb t
    have hreach : reachable roots z := by
      cases t
      · exact or_reach ava avb
      · exact and_reach ava avb
    rcases hreach with old | ⟨u, hu, v, hv, ne, w, hw, new⟩
    · have h : ∀ y ∈ insert (comb t a b) s, ∃ w, Rep queries y w ∧ holds roots w := by
        intro y hy
        rcases Set.mem_insert_iff.mp hy with rfl | hy
        · exact ⟨z, hz, old⟩
        · exact inv _ hy
      rcases ih target roots h with l | r
      · exact .inl (.inl l)
      · exact .inr (.inl r)
    · have h : ∀ y ∈ insert (comb t a b) s, ∃ v, Rep queries y v ∧ holds (insert w roots) v := by
        intro y hy
        rcases Set.mem_insert_iff.mp hy with rfl | hy
        · exact ⟨z, hz, new⟩
        · obtain ⟨v, hv, hav⟩ := inv _ hy
          exact ⟨v, hv, holds_insert hav⟩
      rcases ih target (insert w roots) h with l | r
      · exact .inl (.inr ⟨u, hu, v, hv, ne, w, hw, l⟩)
      · exact .inr (.inr ⟨u, hu, v, hv, ne, w, hw, r⟩)

theorem root_at (columns roots : List W)
    (h : columns.all (fun w => w == 0 || w == ~~~0 || roots.contains w) = true)
    (i : ℕ) : holds roots.toFinset (columns.getD i 0) := by
  rw [List.getD_eq_getElem?_getD]
  cases e : columns[i]? with
  | none => exact .inl rfl
  | some w =>
    have ok := List.all_eq_true.mp h w (List.mem_of_getElem? e)
    simp only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at ok
    rcases ok with (h0 | h1) | hw
    · exact .inl h0
    · exact .inr (.inl h1)
    · exact .inr (.inr ⟨w, List.mem_toFinset.mpr hw, .inl rfl⟩)

theorem build_extend {g : W} {k a : ℕ} {roots : Finset W}
    (h : build basicOps g k roots) (le : k ≤ a) : build basicOps g a roots := by
  induction le with
  | refl => exact h
  | step _ ih => exact .inl ih

theorem lower {n : ℕ} {f : F} (columns roots : List W)
    (distinct : roots.Nodup)
    (valid : columns.all (fun w => w == 0 || w == ~~~0 || roots.contains w) = true)
    (sample : Rep (point columns) f goal)
    (reject : replay n (roots.map BitVec.toNat) = false) : Low (n + 1) f := by
  intro k p
  by_contra! small
  have repr : ∀ u ∈ stock, ∃ w, Rep (point columns) u w ∧ holds roots.toFinset w := by
    rintro u ⟨i, rfl⟩
    exact ⟨columns.getD i.val 0, fun _ => rfl, root_at columns roots valid i.val⟩
  have h := project_prog (queries := point columns) (g := goal)
    (by decide) (by decide) p sample roots.toFinset repr
  have bound : k ≤ n := by omega
  have yes : search n roots = true := by
    rcases h with h | h
    · exact search_complete (.inl rfl) n roots distinct (build_extend h bound)
    · exact search_complete (.inr rfl) n roots distinct (build_extend h bound)
  rw [← replay_eq, reject] at yes
  contradiction

end CoreSearch
def columns : List CoreSearch.W := [297693474547649472120685373040364733425, 340258246667921414380244845918599646214, 163736234215902479008656201504452522040, 203950903697721405797186986644867137472, 26002942830313105663257238320355196928, 0, 39959916618410862897059211518148608000]

def roots : List CoreSearch.W := [297693474547649472120685373040364733425, 340258246667921414380244845918599646214, 163736234215902479008656201504452522040, 203950903697721405797186986644867137472, 26002942830313105663257238320355196928, 39959916618410862897059211518148608000]

def rootN : List Nat := [297693474547649472120685373040364733425, 340258246667921414380244845918599646214, 163736234215902479008656201504452522040, 203950903697721405797186986644867137472, 26002942830313105663257238320355196928, 39959916618410862897059211518148608000]

namespace Cert

open CoreSearch

def misses (known : List (Nat × List Nat)) (extra : Nat) (ws : List Nat) : Bool :=
  !known.contains (extra, ws)

theorem dispatch_mono {a b e : Nat} {ws : List Nat} {f g : Nat → List Nat → Bool}
    (h : ∀ j v, f j v = true → g j v = true) (hit : natDispatch e f a b ws = true) :
    natDispatch e g a b ws = true := by
  simp only [natDispatch, forceWord_eq, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true] at hit ⊢
  obtain ⟨w, hw, branch⟩ := hit
  refine ⟨w, hw, ?_⟩
  rcases branch with ((⟨cut, win⟩ | ⟨ne, ⟨cut, win⟩ | ⟨cut, win⟩⟩) | ⟨cut, win⟩)
  · exact Or.inl (Or.inl ⟨cut, h _ _ win⟩)
  · exact Or.inl (Or.inr ⟨ne, Or.inl ⟨cut, h _ _ win⟩⟩)
  · exact Or.inl (Or.inr ⟨ne, Or.inr ⟨cut, h _ _ win⟩⟩)
  · exact Or.inr ⟨cut, h _ _ win⟩

def probe (e : Nat) (ws : List Nat) (f : Nat → List Nat → Bool) : Bool :=
  (ws == [340282366920938463444927863358058659840] || ws == [18446744073709551615]) ||
    (pairs ws).any (fun (a, b, r) => natDispatch e f a b r)

theorem closed {known : List (Nat × List Nat)} {k : Nat}
    (h : ∀ p ∈ known, natOptimized k p.1 p.2 = false) :
    ∀ e ws, natOptimized k e ws = true → misses known e ws = true := by
  intro e ws hpos
  unfold misses
  cases hc : known.contains (e, ws) with
  | false => rfl
  | true => exact False.elim (Bool.noConfusion (hpos.symm.trans (h _ (List.contains_iff_mem.mp hc))))

theorem step {ws : List Nat} {k e : Nat} (known : List (Nat × List Nat))
    (test : probe e ws (misses known) = false)
    (h : ∀ p ∈ known, natOptimized k p.1 p.2 = false) : natOptimized (k+1) e ws = false := by
  apply Bool.eq_false_iff.mpr
  intro pos
  change probe e ws (natOptimized k) = true at pos
  have hg : probe e ws (misses known) = true := by
    simp only [probe, Bool.or_eq_true, List.any_eq_true] at pos ⊢
    rcases pos with (win | win) | ⟨⟨a,b,r⟩, hp, hit⟩
    · exact Or.inl (Or.inl win)
    · exact Or.inl (Or.inr win)
    · exact Or.inr ⟨(a,b,r), hp, dispatch_mono (closed h) hit⟩
  simp [test] at hg

def w0 : Nat := 297669354294632423040211863540863074304
def w1 : Nat := 297693474547649472120685373040364733425
def w2 : Nat := 340258246667921414380244845918599646214
def w3 : Nat := 163736234215902479008656201504452522040
def w4 : Nat := 203950903697721405797186986644867137472
def w5 : Nat := 26002942830313105663257238320355196928
def w6 : Nat := 39959916618410862897059211518148608000
def s0 : Nat × List Nat := (1, [w0, w1, w2, w3, w4, w5, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s0ok : natOptimized 7 s0.1 s0.2 = false := by
  decide +kernel
def w7 : Nat := 340282366920938463460718355418101305335
def s1 : Nat × List Nat := (1, [w7, w1, w2, w3, w4, w5, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s1ok : natOptimized 7 s1.1 s1.2 = false := by
  decide +kernel
def w8 : Nat := 24120253017049080473509499501659121
def s2 : Nat × List Nat := (1, [w8, w1, w2, w3, w4, w5, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s2ok : natOptimized 7 s2.1 s2.2 = false := by
  decide +kernel
def w9 : Nat := 42588892373288991340032982377736571910
def s3 : Nat × List Nat := (1, [w9, w1, w2, w3, w4, w5, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s3ok : natOptimized 7 s3.1 s3.2 = false := by
  decide +kernel
def w10 : Nat := 121147341842613487669773525715495419952
def s4 : Nat × List Nat := (1, [w10, w1, w3, w2, w4, w5, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s4ok : natOptimized 7 s4.1 s4.2 = false := by
  decide +kernel
def w11 : Nat := 340282366920938463459568048829321835513
def s5 : Nat × List Nat := (1, [w11, w1, w3, w2, w4, w5, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s5ok : natOptimized 7 s5.1 s5.2 = false := by
  decide +kernel
def w12 : Nat := 176546132705035984450911847324869313473
def s6 : Nat × List Nat := (1, [w12, w1, w3, w2, w4, w5, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s6ok : natOptimized 7 s6.1 s6.2 = false := by
  decide +kernel
def w13 : Nat := 42588892373288991338882675788957102088
def s7 : Nat × List Nat := (1, [w13, w1, w3, w2, w4, w5, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s7ok : natOptimized 7 s7.1 s7.2 = false := by
  decide +kernel
def w14 : Nat := 203898930020017009397677553314267399104
def s8 : Nat × List Nat := (1, [w14, w1, w2, w3, w5, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s8ok : natOptimized 6 s8.1 s8.2 = false := by
  decide +kernel
def s9 : Nat × List Nat := (0, [w14, w14, w1, w2, w3, w5, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s9ok : natOptimized 6 s9.1 s9.2 = false := by
  decide +kernel
def s10 : Nat × List Nat := (1, [w1, w14, w2, w3, w5, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s10ok : natOptimized 6 s10.1 s10.2 = false := by
  decide +kernel
def s11 : Nat × List Nat := (0, [w1, w14, w1, w2, w3, w5, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s11ok : natOptimized 6 s11.1 s11.2 = false := by
  decide +kernel
def w15 : Nat := 0
def s12 : Nat × List Nat := (0, [w15, w14, w1, w2, w3, w5, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s12ok : natOptimized 6 s12.1 s12.2 = false := by
  decide +kernel
def w16 : Nat := 93794544527632462723007819726097334321
def s13 : Nat × List Nat := (1, [w16, w14, w2, w3, w5, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s13ok : natOptimized 6 s13.1 s13.2 = false := by
  decide +kernel
def s14 : Nat × List Nat := (1, [w16, w1, w2, w3, w5, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s14ok : natOptimized 6 s14.1 s14.2 = false := by
  decide +kernel
def s15 : Nat × List Nat := (0, [w16, w14, w1, w2, w3, w5, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s15ok : natOptimized 6 s15.1 s15.2 = false := by
  decide +kernel
def w17 : Nat := 203875541221281912827046441618356830208
def s16 : Nat × List Nat := (0, [w17, w14, w2, w1, w3, w5, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s16ok : natOptimized 6 s16.1 s16.2 = false := by
  decide +kernel
def w18 : Nat := 340281635466656510950875957614510215110
def s17 : Nat × List Nat := (1, [w18, w2, w1, w3, w5, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s17ok : natOptimized 6 s17.1 s17.2 = false := by
  decide +kernel
def s18 : Nat × List Nat := (0, [w18, w14, w2, w1, w3, w5, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s18ok : natOptimized 6 s18.1 s18.2 = false := by
  decide +kernel
def w19 : Nat := 23388798735096570631111695910568896
def s19 : Nat × List Nat := (1, [w19, w2, w1, w3, w5, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s19ok : natOptimized 6 s19.1 s19.2 = false := by
  decide +kernel
def s20 : Nat × List Nat := (0, [w19, w14, w2, w1, w3, w5, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s20ok : natOptimized 6 s20.1 s20.2 = false := by
  decide +kernel
def w20 : Nat := 136382705446639501553198404300242816006
def s21 : Nat × List Nat := (0, [w20, w14, w2, w1, w3, w5, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s21ok : natOptimized 6 s21.1 s21.2 = false := by
  decide +kernel
def w21 : Nat := 33417643499041758557863225186804826112
def s22 : Nat × List Nat := (0, [w21, w14, w3, w1, w2, w5, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s22ok : natOptimized 6 s22.1 s22.2 = false := by
  decide +kernel
def w22 : Nat := 334217520736877729848470529631915095032
def s23 : Nat × List Nat := (0, [w22, w14, w3, w1, w2, w5, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s23ok : natOptimized 6 s23.1 s23.2 = false := by
  decide +kernel
def w23 : Nat := 170481286520975250839814328127462572992
def s24 : Nat × List Nat := (0, [w23, w14, w3, w1, w2, w5, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s24ok : natOptimized 6 s24.1 s24.2 = false := by
  decide +kernel
def w24 : Nat := 130318590716860720450792976317647695928
def s25 : Nat × List Nat := (0, [w24, w14, w3, w1, w2, w5, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s25ok : natOptimized 6 s25.1 s25.2 = false := by
  decide +kernel
def w25 : Nat := 22625433562806973756842993950386028544
def s26 : Nat × List Nat := (0, [w25, w14, w5, w1, w2, w3, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s26ok : natOptimized 6 s26.1 s26.2 = false := by
  decide +kernel
def w26 : Nat := 207276439287523141304091797684236567488
def s27 : Nat × List Nat := (0, [w26, w14, w5, w1, w2, w3, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s27ok : natOptimized 6 s27.1 s27.2 = false := by
  decide +kernel
def w27 : Nat := 181273496457210035640834559363881370560
def s28 : Nat × List Nat := (0, [w27, w14, w5, w1, w2, w3, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s28ok : natOptimized 6 s28.1 s28.2 = false := by
  decide +kernel
def w28 : Nat := 3377509267506131906414244369969168384
def s29 : Nat × List Nat := (0, [w28, w14, w5, w1, w2, w3, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s29ok : natOptimized 6 s29.1 s29.2 = false := by
  decide +kernel
def w29 : Nat := 31930058063601957395825828790844522496
def s30 : Nat × List Nat := (0, [w29, w14, w6, w1, w2, w3, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s30ok : natOptimized 6 s30.1 s30.2 = false := by
  decide +kernel
def w30 : Nat := 211928788574825914898910936041571484608
def s31 : Nat × List Nat := (0, [w30, w14, w6, w1, w2, w3, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s31ok : natOptimized 6 s31.1 s31.2 = false := by
  decide +kernel
def w31 : Nat := 171968871956415052001851724523422876608
def s32 : Nat × List Nat := (0, [w31, w14, w6, w1, w2, w3, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s32ok : natOptimized 6 s32.1 s32.2 = false := by
  decide +kernel
def w32 : Nat := 8029858554808905501233382727304085504
def s33 : Nat × List Nat := (0, [w32, w14, w6, w1, w2, w3, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s33ok : natOptimized 6 s33.1 s33.2 = false := by
  decide +kernel
def s34 : Nat × List Nat := (0, [w0, w1, w2, w14, w3, w5, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s34ok : natOptimized 6 s34.1 s34.2 = false := by
  decide +kernel
def s35 : Nat × List Nat := (0, [w7, w1, w2, w14, w3, w5, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s35ok : natOptimized 6 s35.1 s35.2 = false := by
  decide +kernel
def s36 : Nat × List Nat := (0, [w8, w1, w2, w14, w3, w5, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s36ok : natOptimized 6 s36.1 s36.2 = false := by
  decide +kernel
def s37 : Nat × List Nat := (0, [w9, w1, w2, w14, w3, w5, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s37ok : natOptimized 6 s37.1 s37.2 = false := by
  decide +kernel
def s38 : Nat × List Nat := (0, [w10, w1, w3, w14, w2, w5, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s38ok : natOptimized 6 s38.1 s38.2 = false := by
  decide +kernel
def s39 : Nat × List Nat := (0, [w11, w1, w3, w14, w2, w5, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s39ok : natOptimized 6 s39.1 s39.2 = false := by
  decide +kernel
def s40 : Nat × List Nat := (0, [w12, w1, w3, w14, w2, w5, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s40ok : natOptimized 6 s40.1 s40.2 = false := by
  decide +kernel
def s41 : Nat × List Nat := (0, [w13, w1, w3, w14, w2, w5, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s41ok : natOptimized 6 s41.1 s41.2 = false := by
  decide +kernel
def w33 : Nat := 25949397265850108044095741836148195328
def s42 : Nat × List Nat := (1, [w33, w1, w14, w2, w3, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s42ok : natOptimized 6 s42.1 s42.2 = false := by
  decide +kernel
def s43 : Nat × List Nat := (0, [w33, w1, w5, w14, w2, w3, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s43ok : natOptimized 6 s43.1 s43.2 = false := by
  decide +kernel
def w34 : Nat := 297747020112112469739846869524571735025
def s44 : Nat × List Nat := (0, [w34, w1, w5, w14, w2, w3, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s44ok : natOptimized 6 s44.1 s44.2 = false := by
  decide +kernel
def w35 : Nat := 271744077281799364076589631204216538097
def s45 : Nat × List Nat := (1, [w35, w1, w14, w2, w3, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s45ok : natOptimized 6 s45.1 s45.2 = false := by
  decide +kernel
def s46 : Nat × List Nat := (0, [w35, w1, w5, w14, w2, w3, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s46ok : natOptimized 6 s46.1 s46.2 = false := by
  decide +kernel
def w36 : Nat := 53545564462997619161496484207001600
def s47 : Nat × List Nat := (0, [w36, w1, w5, w14, w2, w3, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s47ok : natOptimized 6 s47.1 s47.2 = false := by
  decide +kernel
def w37 : Nat := 39906320113348725813725262768014098432
def s48 : Nat × List Nat := (1, [w37, w1, w14, w2, w3, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s48ok : natOptimized 6 s48.1 s48.2 = false := by
  decide +kernel
def s49 : Nat × List Nat := (0, [w37, w1, w6, w14, w2, w3, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s49ok : natOptimized 6 s49.1 s49.2 = false := by
  decide +kernel
def w38 : Nat := 297747071052711609204019321790499242993
def s50 : Nat × List Nat := (0, [w38, w1, w6, w14, w2, w3, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s50ok : natOptimized 6 s50.1 s50.2 = false := by
  decide +kernel
def w39 : Nat := 257787154434300746306960110272350634993
def s51 : Nat × List Nat := (1, [w39, w1, w14, w2, w3, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s51ok : natOptimized 6 s51.1 s51.2 = false := by
  decide +kernel
def s52 : Nat × List Nat := (0, [w39, w1, w6, w14, w2, w3, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s52ok : natOptimized 6 s52.1 s52.2 = false := by
  decide +kernel
def w40 : Nat := 53596505062137083333948750134509568
def s53 : Nat × List Nat := (0, [w40, w1, w6, w14, w2, w3, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s53ok : natOptimized 6 s53.1 s53.2 = false := by
  decide +kernel
def w41 : Nat := 163714793806121443422557697217163952128
def s54 : Nat × List Nat := (0, [w41, w2, w3, w14, w1, w5, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s54ok : natOptimized 6 s54.1 s54.2 = false := by
  decide +kernel
def w42 : Nat := 340279687077702449966343350205888216126
def s55 : Nat × List Nat := (0, [w42, w2, w3, w14, w1, w5, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s55ok : natOptimized 6 s55.1 s55.2 = false := by
  decide +kernel
def w43 : Nat := 176543452861799970957687148701435694086
def s56 : Nat × List Nat := (0, [w43, w2, w3, w14, w1, w5, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s56ok : natOptimized 6 s56.1 s56.2 = false := by
  decide +kernel
def w44 : Nat := 21440409781035586098504287288569912
def s57 : Nat × List Nat := (0, [w44, w2, w3, w14, w1, w5, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s57ok : natOptimized 6 s57.1 s57.2 = false := by
  decide +kernel
def w45 : Nat := 25978846038735769087767311099575533568
def s58 : Nat × List Nat := (0, [w45, w2, w5, w14, w1, w3, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s58ok : natOptimized 6 s58.1 s58.2 = false := by
  decide +kernel
def w46 : Nat := 340282343459498750955734773139379309574
def s59 : Nat × List Nat := (1, [w46, w2, w14, w1, w3, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s59ok : natOptimized 6 s59.1 s59.2 = false := by
  decide +kernel
def s60 : Nat × List Nat := (0, [w46, w2, w5, w14, w1, w3, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s60ok : natOptimized 6 s60.1 s60.2 = false := by
  decide +kernel
def w47 : Nat := 314279400629185645292477534819024112646
def s61 : Nat × List Nat := (0, [w47, w2, w5, w14, w1, w3, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s61ok : natOptimized 6 s61.1 s61.2 = false := by
  decide +kernel
def w48 : Nat := 24096791577336575489927220779663360
def s62 : Nat × List Nat := (1, [w48, w2, w14, w1, w3, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s62ok : natOptimized 6 s62.1 s62.2 = false := by
  decide +kernel
def s63 : Nat × List Nat := (0, [w48, w2, w5, w14, w1, w3, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s63ok : natOptimized 6 s63.1 s63.2 = false := by
  decide +kernel
def w49 : Nat := 39935796366825869695396866681154306048
def s64 : Nat × List Nat := (0, [w49, w2, w6, w14, w1, w3, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s64ok : natOptimized 6 s64.1 s64.2 = false := by
  decide +kernel
def w50 : Nat := 340282366919506407581907190755593948166
def s65 : Nat × List Nat := (1, [w50, w2, w14, w1, w3, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s65ok : natOptimized 6 s65.1 s65.2 = false := by
  decide +kernel
def s66 : Nat × List Nat := (0, [w50, w2, w6, w14, w1, w3, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s66ok : natOptimized 6 s66.1 s66.2 = false := by
  decide +kernel
def w51 : Nat := 300322450301095544684847979237445340166
def s67 : Nat × List Nat := (0, [w51, w2, w6, w14, w1, w3, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s67ok : natOptimized 6 s67.1 s67.2 = false := by
  decide +kernel
def w52 : Nat := 24120251584993201662344836994301952
def s68 : Nat × List Nat := (1, [w52, w2, w14, w1, w3, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s68ok : natOptimized 6 s68.1 s68.2 = false := by
  decide +kernel
def s69 : Nat × List Nat := (0, [w52, w2, w6, w14, w1, w3, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s69ok : natOptimized 6 s69.1 s69.2 = false := by
  decide +kernel
def w53 : Nat := 25330296977941795326639345697753137152
def s70 : Nat × List Nat := (0, [w53, w3, w5, w14, w1, w2, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s70ok : natOptimized 6 s70.1 s70.2 = false := by
  decide +kernel
def w54 : Nat := 164408880068273789345274094127054581816
def s71 : Nat × List Nat := (0, [w54, w3, w5, w14, w1, w2, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s71ok : natOptimized 6 s71.1 s71.2 = false := by
  decide +kernel
def w55 : Nat := 138405937237960683682016855806699384888
def s72 : Nat × List Nat := (0, [w55, w3, w5, w14, w1, w2, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s72ok : natOptimized 6 s72.1 s72.2 = false := by
  decide +kernel
def w56 : Nat := 672645852371310336617892622602059776
def s73 : Nat × List Nat := (0, [w56, w3, w5, w14, w1, w2, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s73ok : natOptimized 6 s73.1 s73.2 = false := by
  decide +kernel
def w57 : Nat := 34634965120886931245462125522989350912
def s74 : Nat × List Nat := (0, [w57, w3, w6, w14, w1, w2, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s74ok : natOptimized 6 s74.1 s74.2 = false := by
  decide +kernel
def w58 : Nat := 169061185713426410660253287499611779128
def s75 : Nat × List Nat := (0, [w58, w3, w6, w14, w1, w2, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s75ok : natOptimized 6 s75.1 s75.2 = false := by
  decide +kernel
def w59 : Nat := 129101269095015547763194075981463171128
def s76 : Nat × List Nat := (0, [w59, w3, w6, w14, w1, w2, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s76ok : natOptimized 6 s76.1 s76.2 = false := by
  decide +kernel
def w60 : Nat := 5324951497523931651597085995159257088
def s77 : Nat × List Nat := (0, [w60, w3, w6, w14, w1, w2, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s77ok : natOptimized 6 s77.1 s77.2 = false := by
  decide +kernel
def w61 : Nat := 24009100831762849383871176734941380608
def s78 : Nat × List Nat := (0, [w61, w5, w6, w14, w1, w2, w3])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s78ok : natOptimized 6 s78.1 s78.2 = false := by
  decide +kernel
def w62 : Nat := 41953758616961119176445273103562424320
def s79 : Nat × List Nat := (0, [w62, w5, w6, w14, w1, w2, w3])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s79ok : natOptimized 6 s79.1 s79.2 = false := by
  decide +kernel
def w63 : Nat := 1993841998550256279386061585413816320
def s80 : Nat × List Nat := (0, [w63, w5, w6, w14, w1, w2, w3])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s80ok : natOptimized 6 s80.1 s80.2 = false := by
  decide +kernel
def w64 : Nat := 15950815786648013513188034783207227392
def s81 : Nat × List Nat := (0, [w64, w5, w6, w14, w1, w2, w3])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s81ok : natOptimized 6 s81.1 s81.2 = false := by
  decide +kernel
def s82 : Nat × List Nat := (2, [w14, w1, w2, w3, w5, w6])
theorem s82ok : natOptimized 7 s82.1 s82.2 = false := by
  apply step [s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27, s28, s29, s30, s31, s32, s33, s34, s35, s36, s37, s38, s39, s40, s41, s42, s43, s44, s45, s46, s47, s48, s49, s50, s51, s52, s53, s54, s55, s56, s57, s58, s59, s60, s61, s62, s63, s64, s65, s66, s67, s68, s69, s70, s71, s72, s73, s74, s75, s76, s77, s78, s79, s80, s81] (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨s8ok, s9ok, s10ok, s11ok, s12ok, s13ok, s14ok, s15ok, s16ok, s17ok, s18ok, s19ok, s20ok, s21ok, s22ok, s23ok, s24ok, s25ok, s26ok, s27ok, s28ok, s29ok, s30ok, s31ok, s32ok, s33ok, s34ok, s35ok, s36ok, s37ok, s38ok, s39ok, s40ok, s41ok, s42ok, s43ok, s44ok, s45ok, s46ok, s47ok, s48ok, s49ok, s50ok, s51ok, s52ok, s53ok, s54ok, s55ok, s56ok, s57ok, s58ok, s59ok, s60ok, s61ok, s62ok, s63ok, s64ok, s65ok, s66ok, s67ok, s68ok, s69ok, s70ok, s71ok, s72ok, s73ok, s74ok, s75ok, s76ok, s77ok, s78ok, s79ok, s80ok, s81ok, List.forall_mem_nil _⟩
def s83 : Nat × List Nat := (1, [w14, w1, w4, w2, w3, w5, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s83ok : natOptimized 7 s83.1 s83.2 = false := by
  decide +kernel
def w65 : Nat := 297745448225353868520194806370964471793
def s84 : Nat × List Nat := (1, [w65, w1, w4, w2, w3, w5, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s84ok : natOptimized 7 s84.1 s84.2 = false := by
  decide +kernel
def s85 : Nat × List Nat := (0, [w16, w16, w1, w2, w3, w5, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s85ok : natOptimized 6 s85.1 s85.2 = false := by
  decide +kernel
def s86 : Nat × List Nat := (1, [w1, w16, w2, w3, w5, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s86ok : natOptimized 6 s86.1 s86.2 = false := by
  decide +kernel
def s87 : Nat × List Nat := (0, [w1, w16, w1, w2, w3, w5, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s87ok : natOptimized 6 s87.1 s87.2 = false := by
  decide +kernel
def s88 : Nat × List Nat := (0, [w15, w16, w1, w2, w3, w5, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s88ok : natOptimized 6 s88.1 s88.2 = false := by
  decide +kernel
def s89 : Nat × List Nat := (1, [w14, w16, w2, w3, w5, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s89ok : natOptimized 6 s89.1 s89.2 = false := by
  decide +kernel
def s90 : Nat × List Nat := (0, [w14, w16, w1, w2, w3, w5, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s90ok : natOptimized 6 s90.1 s90.2 = false := by
  decide +kernel
def w66 : Nat := 93793813073350510213165421922506244096
def s91 : Nat × List Nat := (0, [w66, w16, w2, w1, w3, w5, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s91ok : natOptimized 6 s91.1 s91.2 = false := by
  decide +kernel
def w67 : Nat := 340258978122203366890087243722190736439
def s92 : Nat × List Nat := (1, [w67, w2, w1, w3, w5, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s92ok : natOptimized 6 s92.1 s92.2 = false := by
  decide +kernel
def s93 : Nat × List Nat := (0, [w67, w16, w2, w1, w3, w5, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s93ok : natOptimized 6 s93.1 s93.2 = false := by
  decide +kernel
def w68 : Nat := 731454281952509842397803591090225
def s94 : Nat × List Nat := (1, [w68, w2, w1, w3, w5, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s94ok : natOptimized 6 s94.1 s94.2 = false := by
  decide +kernel
def s95 : Nat × List Nat := (0, [w68, w16, w2, w1, w3, w5, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s95ok : natOptimized 6 s95.1 s95.2 = false := by
  decide +kernel
def w69 : Nat := 246464433594570904167079423996093402118
def s96 : Nat × List Nat := (0, [w69, w16, w2, w1, w3, w5, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s96ok : natOptimized 6 s96.1 s96.2 = false := by
  decide +kernel
def w70 : Nat := 87729698343571729111910300528690593840
def s97 : Nat × List Nat := (0, [w70, w16, w3, w1, w2, w5, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s97ok : natOptimized 6 s97.1 s97.2 = false := by
  decide +kernel
def w71 : Nat := 169801080399963212619753720701859262521
def s98 : Nat × List Nat := (1, [w71, w16, w1, w2, w5, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s98ok : natOptimized 6 s98.1 s98.2 = false := by
  decide +kernel
def s99 : Nat × List Nat := (0, [w71, w16, w3, w1, w2, w5, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s99ok : natOptimized 6 s99.1 s99.2 = false := by
  decide +kernel
def w72 : Nat := 6064846184060733611097519197406740481
def s100 : Nat × List Nat := (0, [w72, w16, w3, w1, w2, w5, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s100ok : natOptimized 6 s100.1 s100.2 = false := by
  decide +kernel
def w73 : Nat := 76006535872330749896745900975761928200
def s101 : Nat × List Nat := (1, [w73, w16, w1, w2, w5, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s101ok : natOptimized 6 s101.1 s101.2 = false := by
  decide +kernel
def s102 : Nat × List Nat := (0, [w73, w16, w3, w1, w2, w5, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s102ok : natOptimized 6 s102.1 s102.2 = false := by
  decide +kernel
def w74 : Nat := 3323963703043134287252747885762166784
def s103 : Nat × List Nat := (0, [w74, w16, w5, w1, w2, w3, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s103ok : natOptimized 6 s103.1 s103.2 = false := by
  decide +kernel
def w75 : Nat := 116473523654902434099012310160690364465
def s104 : Nat × List Nat := (0, [w75, w16, w5, w1, w2, w3, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s104ok : natOptimized 6 s104.1 s104.2 = false := by
  decide +kernel
def w76 : Nat := 90470580824589328435755071840335167537
def s105 : Nat × List Nat := (0, [w76, w16, w5, w1, w2, w3, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s105ok : natOptimized 6 s105.1 s105.2 = false := by
  decide +kernel
def w77 : Nat := 22678979127269971376004490434593030144
def s106 : Nat × List Nat := (0, [w77, w16, w5, w1, w2, w3, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s106ok : natOptimized 6 s106.1 s106.2 = false := by
  decide +kernel
def w78 : Nat := 7976262049746768417899433977169575936
def s107 : Nat × List Nat := (0, [w78, w16, w6, w1, w2, w3, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s107ok : natOptimized 6 s107.1 s107.2 = false := by
  decide +kernel
def w79 : Nat := 125778199096296557202167597267076366385
def s108 : Nat × List Nat := (0, [w79, w16, w6, w1, w2, w3, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s108ok : natOptimized 6 s108.1 s108.2 = false := by
  decide +kernel
def w80 : Nat := 85818282477885694305108385748927758385
def s109 : Nat × List Nat := (0, [w80, w16, w6, w1, w2, w3, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s109ok : natOptimized 6 s109.1 s109.2 = false := by
  decide +kernel
def w81 : Nat := 31983654568664094479159777540979032064
def s110 : Nat × List Nat := (0, [w81, w16, w6, w1, w2, w3, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s110ok : natOptimized 6 s110.1 s110.2 = false := by
  decide +kernel
def s111 : Nat × List Nat := (0, [w0, w1, w2, w16, w3, w5, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s111ok : natOptimized 6 s111.1 s111.2 = false := by
  decide +kernel
def s112 : Nat × List Nat := (0, [w7, w1, w2, w16, w3, w5, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s112ok : natOptimized 6 s112.1 s112.2 = false := by
  decide +kernel
def s113 : Nat × List Nat := (0, [w8, w1, w2, w16, w3, w5, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s113ok : natOptimized 6 s113.1 s113.2 = false := by
  decide +kernel
def s114 : Nat × List Nat := (0, [w9, w1, w2, w16, w3, w5, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s114ok : natOptimized 6 s114.1 s114.2 = false := by
  decide +kernel
def s115 : Nat × List Nat := (0, [w10, w1, w3, w16, w2, w5, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s115ok : natOptimized 6 s115.1 s115.2 = false := by
  decide +kernel
def s116 : Nat × List Nat := (0, [w11, w1, w3, w16, w2, w5, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s116ok : natOptimized 6 s116.1 s116.2 = false := by
  decide +kernel
def s117 : Nat × List Nat := (0, [w12, w1, w3, w16, w2, w5, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s117ok : natOptimized 6 s117.1 s117.2 = false := by
  decide +kernel
def s118 : Nat × List Nat := (0, [w13, w1, w3, w16, w2, w5, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s118ok : natOptimized 6 s118.1 s118.2 = false := by
  decide +kernel
def s119 : Nat × List Nat := (1, [w33, w1, w16, w2, w3, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s119ok : natOptimized 6 s119.1 s119.2 = false := by
  decide +kernel
def s120 : Nat × List Nat := (0, [w33, w1, w5, w16, w2, w3, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s120ok : natOptimized 6 s120.1 s120.2 = false := by
  decide +kernel
def s121 : Nat × List Nat := (0, [w34, w1, w5, w16, w2, w3, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s121ok : natOptimized 6 s121.1 s121.2 = false := by
  decide +kernel
def s122 : Nat × List Nat := (1, [w35, w1, w16, w2, w3, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s122ok : natOptimized 6 s122.1 s122.2 = false := by
  decide +kernel
def s123 : Nat × List Nat := (0, [w35, w1, w5, w16, w2, w3, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s123ok : natOptimized 6 s123.1 s123.2 = false := by
  decide +kernel
def s124 : Nat × List Nat := (0, [w36, w1, w5, w16, w2, w3, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s124ok : natOptimized 6 s124.1 s124.2 = false := by
  decide +kernel
def s125 : Nat × List Nat := (1, [w37, w1, w16, w2, w3, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s125ok : natOptimized 6 s125.1 s125.2 = false := by
  decide +kernel
def s126 : Nat × List Nat := (0, [w37, w1, w6, w16, w2, w3, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s126ok : natOptimized 6 s126.1 s126.2 = false := by
  decide +kernel
def s127 : Nat × List Nat := (0, [w38, w1, w6, w16, w2, w3, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s127ok : natOptimized 6 s127.1 s127.2 = false := by
  decide +kernel
def s128 : Nat × List Nat := (1, [w39, w1, w16, w2, w3, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s128ok : natOptimized 6 s128.1 s128.2 = false := by
  decide +kernel
def s129 : Nat × List Nat := (0, [w39, w1, w6, w16, w2, w3, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s129ok : natOptimized 6 s129.1 s129.2 = false := by
  decide +kernel
def s130 : Nat × List Nat := (0, [w40, w1, w6, w16, w2, w3, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s130ok : natOptimized 6 s130.1 s130.2 = false := by
  decide +kernel
def s131 : Nat × List Nat := (0, [w41, w2, w3, w16, w1, w5, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s131ok : natOptimized 6 s131.1 s131.2 = false := by
  decide +kernel
def s132 : Nat × List Nat := (0, [w42, w2, w3, w16, w1, w5, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s132ok : natOptimized 6 s132.1 s132.2 = false := by
  decide +kernel
def s133 : Nat × List Nat := (0, [w43, w2, w3, w16, w1, w5, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s133ok : natOptimized 6 s133.1 s133.2 = false := by
  decide +kernel
def s134 : Nat × List Nat := (0, [w44, w2, w3, w16, w1, w5, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s134ok : natOptimized 6 s134.1 s134.2 = false := by
  decide +kernel
def s135 : Nat × List Nat := (0, [w45, w2, w5, w16, w1, w3, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s135ok : natOptimized 6 s135.1 s135.2 = false := by
  decide +kernel
def s136 : Nat × List Nat := (1, [w46, w2, w16, w1, w3, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s136ok : natOptimized 6 s136.1 s136.2 = false := by
  decide +kernel
def s137 : Nat × List Nat := (0, [w46, w2, w5, w16, w1, w3, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s137ok : natOptimized 6 s137.1 s137.2 = false := by
  decide +kernel
def s138 : Nat × List Nat := (0, [w47, w2, w5, w16, w1, w3, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s138ok : natOptimized 6 s138.1 s138.2 = false := by
  decide +kernel
def s139 : Nat × List Nat := (1, [w48, w2, w16, w1, w3, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s139ok : natOptimized 6 s139.1 s139.2 = false := by
  decide +kernel
def s140 : Nat × List Nat := (0, [w48, w2, w5, w16, w1, w3, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s140ok : natOptimized 6 s140.1 s140.2 = false := by
  decide +kernel
def s141 : Nat × List Nat := (0, [w49, w2, w6, w16, w1, w3, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s141ok : natOptimized 6 s141.1 s141.2 = false := by
  decide +kernel
def s142 : Nat × List Nat := (1, [w50, w2, w16, w1, w3, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s142ok : natOptimized 6 s142.1 s142.2 = false := by
  decide +kernel
def s143 : Nat × List Nat := (0, [w50, w2, w6, w16, w1, w3, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s143ok : natOptimized 6 s143.1 s143.2 = false := by
  decide +kernel
def s144 : Nat × List Nat := (0, [w51, w2, w6, w16, w1, w3, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s144ok : natOptimized 6 s144.1 s144.2 = false := by
  decide +kernel
def s145 : Nat × List Nat := (1, [w52, w2, w16, w1, w3, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s145ok : natOptimized 6 s145.1 s145.2 = false := by
  decide +kernel
def s146 : Nat × List Nat := (0, [w52, w2, w6, w16, w1, w3, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s146ok : natOptimized 6 s146.1 s146.2 = false := by
  decide +kernel
def s147 : Nat × List Nat := (0, [w53, w3, w5, w16, w1, w2, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s147ok : natOptimized 6 s147.1 s147.2 = false := by
  decide +kernel
def s148 : Nat × List Nat := (0, [w54, w3, w5, w16, w1, w2, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s148ok : natOptimized 6 s148.1 s148.2 = false := by
  decide +kernel
def s149 : Nat × List Nat := (0, [w55, w3, w5, w16, w1, w2, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s149ok : natOptimized 6 s149.1 s149.2 = false := by
  decide +kernel
def s150 : Nat × List Nat := (0, [w56, w3, w5, w16, w1, w2, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s150ok : natOptimized 6 s150.1 s150.2 = false := by
  decide +kernel
def s151 : Nat × List Nat := (0, [w57, w3, w6, w16, w1, w2, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s151ok : natOptimized 6 s151.1 s151.2 = false := by
  decide +kernel
def s152 : Nat × List Nat := (0, [w58, w3, w6, w16, w1, w2, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s152ok : natOptimized 6 s152.1 s152.2 = false := by
  decide +kernel
def s153 : Nat × List Nat := (0, [w59, w3, w6, w16, w1, w2, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s153ok : natOptimized 6 s153.1 s153.2 = false := by
  decide +kernel
def s154 : Nat × List Nat := (0, [w60, w3, w6, w16, w1, w2, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s154ok : natOptimized 6 s154.1 s154.2 = false := by
  decide +kernel
def s155 : Nat × List Nat := (0, [w61, w5, w6, w16, w1, w2, w3])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s155ok : natOptimized 6 s155.1 s155.2 = false := by
  decide +kernel
def s156 : Nat × List Nat := (0, [w62, w5, w6, w16, w1, w2, w3])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s156ok : natOptimized 6 s156.1 s156.2 = false := by
  decide +kernel
def s157 : Nat × List Nat := (0, [w63, w5, w6, w16, w1, w2, w3])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s157ok : natOptimized 6 s157.1 s157.2 = false := by
  decide +kernel
def s158 : Nat × List Nat := (0, [w64, w5, w6, w16, w1, w2, w3])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s158ok : natOptimized 6 s158.1 s158.2 = false := by
  decide +kernel
def s159 : Nat × List Nat := (2, [w16, w1, w2, w3, w5, w6])
theorem s159ok : natOptimized 7 s159.1 s159.2 = false := by
  apply step [s14, s85, s86, s87, s88, s89, s8, s90, s91, s92, s93, s94, s95, s96, s97, s98, s99, s100, s101, s102, s103, s104, s105, s106, s107, s108, s109, s110, s111, s112, s113, s114, s115, s116, s117, s118, s119, s120, s121, s122, s123, s124, s125, s126, s127, s128, s129, s130, s131, s132, s133, s134, s135, s136, s137, s138, s139, s140, s141, s142, s143, s144, s145, s146, s147, s148, s149, s150, s151, s152, s153, s154, s155, s156, s157, s158] (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨s14ok, s85ok, s86ok, s87ok, s88ok, s89ok, s8ok, s90ok, s91ok, s92ok, s93ok, s94ok, s95ok, s96ok, s97ok, s98ok, s99ok, s100ok, s101ok, s102ok, s103ok, s104ok, s105ok, s106ok, s107ok, s108ok, s109ok, s110ok, s111ok, s112ok, s113ok, s114ok, s115ok, s116ok, s117ok, s118ok, s119ok, s120ok, s121ok, s122ok, s123ok, s124ok, s125ok, s126ok, s127ok, s128ok, s129ok, s130ok, s131ok, s132ok, s133ok, s134ok, s135ok, s136ok, s137ok, s138ok, s139ok, s140ok, s141ok, s142ok, s143ok, s144ok, s145ok, s146ok, s147ok, s148ok, s149ok, s150ok, s151ok, s152ok, s153ok, s154ok, s155ok, s156ok, s157ok, s158ok, List.forall_mem_nil _⟩
def s160 : Nat × List Nat := (1, [w16, w1, w4, w2, w3, w5, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s160ok : natOptimized 7 s160.1 s160.2 = false := by
  decide +kernel
def w82 : Nat := 51973677704396399509433330599738368
def s161 : Nat × List Nat := (1, [w82, w1, w4, w2, w3, w5, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s161ok : natOptimized 7 s161.1 s161.2 = false := by
  decide +kernel
def s162 : Nat × List Nat := (1, [w33, w1, w2, w3, w4, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s162ok : natOptimized 6 s162.1 s162.2 = false := by
  decide +kernel
def s163 : Nat × List Nat := (0, [w33, w33, w1, w2, w3, w4, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s163ok : natOptimized 6 s163.1 s163.2 = false := by
  decide +kernel
def s164 : Nat × List Nat := (1, [w1, w33, w2, w3, w4, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s164ok : natOptimized 6 s164.1 s164.2 = false := by
  decide +kernel
def s165 : Nat × List Nat := (0, [w1, w33, w1, w2, w3, w4, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s165ok : natOptimized 6 s165.1 s165.2 = false := by
  decide +kernel
def s166 : Nat × List Nat := (0, [w15, w33, w1, w2, w3, w4, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s166ok : natOptimized 6 s166.1 s166.2 = false := by
  decide +kernel
def s167 : Nat × List Nat := (1, [w35, w33, w2, w3, w4, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s167ok : natOptimized 6 s167.1 s167.2 = false := by
  decide +kernel
def s168 : Nat × List Nat := (1, [w35, w1, w2, w3, w4, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s168ok : natOptimized 6 s168.1 s168.2 = false := by
  decide +kernel
def s169 : Nat × List Nat := (0, [w35, w33, w1, w2, w3, w4, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s169ok : natOptimized 6 s169.1 s169.2 = false := by
  decide +kernel
def w83 : Nat := 25925300474272771468645471800969396224
def s170 : Nat × List Nat := (0, [w83, w33, w2, w1, w3, w4, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s170ok : natOptimized 6 s170.1 s170.2 = false := by
  decide +kernel
def w84 : Nat := 340282343459498750955695115953778445318
def s171 : Nat × List Nat := (1, [w84, w2, w1, w3, w4, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s171ok : natOptimized 6 s171.1 s171.2 = false := by
  decide +kernel
def s172 : Nat × List Nat := (0, [w84, w33, w2, w1, w3, w4, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s172ok : natOptimized 6 s172.1 s172.2 = false := by
  decide +kernel
def w85 : Nat := 24096791577336575450270035178799104
def s173 : Nat × List Nat := (1, [w85, w2, w1, w3, w4, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s173ok : natOptimized 6 s173.1 s173.2 = false := by
  decide +kernel
def s174 : Nat × List Nat := (0, [w85, w33, w2, w1, w3, w4, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s174ok : natOptimized 6 s174.1 s174.2 = false := by
  decide +kernel
def w86 : Nat := 314332946193648642911599374117630249990
def s175 : Nat × List Nat := (0, [w86, w33, w2, w1, w3, w4, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s175ok : natOptimized 6 s175.1 s175.2 = false := by
  decide +kernel
def w87 : Nat := 25276751413478797708667815463975124992
def s176 : Nat × List Nat := (0, [w87, w33, w3, w1, w2, w4, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s176ok : natOptimized 6 s176.1 s176.2 = false := by
  decide +kernel
def w88 : Nat := 164408880068273789344084127876625592376
def s177 : Nat × List Nat := (1, [w88, w33, w1, w2, w4, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s177ok : natOptimized 6 s177.1 s177.2 = false := by
  decide +kernel
def s178 : Nat × List Nat := (0, [w88, w33, w3, w1, w2, w4, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s178ok : natOptimized 6 s178.1 s178.2 = false := by
  decide +kernel
def w89 : Nat := 672645852371310335427926372173070336
def s179 : Nat × List Nat := (0, [w89, w33, w3, w1, w2, w4, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s179ok : natOptimized 6 s179.1 s179.2 = false := by
  decide +kernel
def w90 : Nat := 138459482802423681299988386040477397048
def s180 : Nat × List Nat := (1, [w90, w33, w1, w2, w4, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s180ok : natOptimized 6 s180.1 s180.2 = false := by
  decide +kernel
def s181 : Nat × List Nat := (0, [w90, w33, w3, w1, w2, w4, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s181ok : natOptimized 6 s181.1 s181.2 = false := by
  decide +kernel
def s182 : Nat × List Nat := (0, [w25, w33, w4, w1, w2, w3, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s182ok : natOptimized 6 s182.1 s182.2 = false := by
  decide +kernel
def w91 : Nat := 207274867400764540084439734530629304256
def s183 : Nat × List Nat := (0, [w91, w33, w4, w1, w2, w3, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s183ok : natOptimized 6 s183.1 s183.2 = false := by
  decide +kernel
def s184 : Nat × List Nat := (0, [w74, w33, w4, w1, w2, w3, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s184ok : natOptimized 6 s184.1 s184.2 = false := by
  decide +kernel
def w92 : Nat := 181325470134914432040343992694481108928
def s185 : Nat × List Nat := (0, [w92, w33, w4, w1, w2, w3, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s185ok : natOptimized 6 s185.1 s185.2 = false := by
  decide +kernel
def w93 : Nat := 23955555270409208972794535285358592000
def s186 : Nat × List Nat := (0, [w93, w33, w6, w1, w2, w3, w4])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s186ok : natOptimized 6 s186.1 s186.2 = false := by
  decide +kernel
def w94 : Nat := 41953758613851761968360418068938211328
def s187 : Nat × List Nat := (0, [w94, w33, w6, w1, w2, w3, w4])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s187ok : natOptimized 6 s187.1 s187.2 = false := by
  decide +kernel
def w95 : Nat := 1993841995440899071301206550789603328
def s188 : Nat × List Nat := (0, [w95, w33, w6, w1, w2, w3, w4])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s188ok : natOptimized 6 s188.1 s188.2 = false := by
  decide +kernel
def w96 : Nat := 16004361348001653924264676232790016000
def s189 : Nat × List Nat := (0, [w96, w33, w6, w1, w2, w3, w4])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s189ok : natOptimized 6 s189.1 s189.2 = false := by
  decide +kernel
def s190 : Nat × List Nat := (0, [w0, w1, w2, w33, w3, w4, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s190ok : natOptimized 6 s190.1 s190.2 = false := by
  decide +kernel
def s191 : Nat × List Nat := (0, [w7, w1, w2, w33, w3, w4, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s191ok : natOptimized 6 s191.1 s191.2 = false := by
  decide +kernel
def s192 : Nat × List Nat := (0, [w8, w1, w2, w33, w3, w4, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s192ok : natOptimized 6 s192.1 s192.2 = false := by
  decide +kernel
def s193 : Nat × List Nat := (0, [w9, w1, w2, w33, w3, w4, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s193ok : natOptimized 6 s193.1 s193.2 = false := by
  decide +kernel
def s194 : Nat × List Nat := (0, [w10, w1, w3, w33, w2, w4, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s194ok : natOptimized 6 s194.1 s194.2 = false := by
  decide +kernel
def s195 : Nat × List Nat := (0, [w11, w1, w3, w33, w2, w4, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s195ok : natOptimized 6 s195.1 s195.2 = false := by
  decide +kernel
def s196 : Nat × List Nat := (0, [w12, w1, w3, w33, w2, w4, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s196ok : natOptimized 6 s196.1 s196.2 = false := by
  decide +kernel
def s197 : Nat × List Nat := (0, [w13, w1, w3, w33, w2, w4, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s197ok : natOptimized 6 s197.1 s197.2 = false := by
  decide +kernel
def s198 : Nat × List Nat := (1, [w14, w1, w33, w2, w3, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s198ok : natOptimized 6 s198.1 s198.2 = false := by
  decide +kernel
def s199 : Nat × List Nat := (0, [w14, w1, w4, w33, w2, w3, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s199ok : natOptimized 6 s199.1 s199.2 = false := by
  decide +kernel
def s200 : Nat × List Nat := (0, [w65, w1, w4, w33, w2, w3, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s200ok : natOptimized 6 s200.1 s200.2 = false := by
  decide +kernel
def s201 : Nat × List Nat := (1, [w16, w1, w33, w2, w3, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s201ok : natOptimized 6 s201.1 s201.2 = false := by
  decide +kernel
def s202 : Nat × List Nat := (0, [w16, w1, w4, w33, w2, w3, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s202ok : natOptimized 6 s202.1 s202.2 = false := by
  decide +kernel
def s203 : Nat × List Nat := (0, [w82, w1, w4, w33, w2, w3, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s203ok : natOptimized 6 s203.1 s203.2 = false := by
  decide +kernel
def s204 : Nat × List Nat := (1, [w37, w1, w33, w2, w3, w4])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s204ok : natOptimized 6 s204.1 s204.2 = false := by
  decide +kernel
def s205 : Nat × List Nat := (0, [w37, w1, w6, w33, w2, w3, w4])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s205ok : natOptimized 6 s205.1 s205.2 = false := by
  decide +kernel
def s206 : Nat × List Nat := (0, [w38, w1, w6, w33, w2, w3, w4])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s206ok : natOptimized 6 s206.1 s206.2 = false := by
  decide +kernel
def s207 : Nat × List Nat := (1, [w39, w1, w33, w2, w3, w4])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s207ok : natOptimized 6 s207.1 s207.2 = false := by
  decide +kernel
def s208 : Nat × List Nat := (0, [w39, w1, w6, w33, w2, w3, w4])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s208ok : natOptimized 6 s208.1 s208.2 = false := by
  decide +kernel
def s209 : Nat × List Nat := (0, [w40, w1, w6, w33, w2, w3, w4])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s209ok : natOptimized 6 s209.1 s209.2 = false := by
  decide +kernel
def s210 : Nat × List Nat := (0, [w41, w2, w3, w33, w1, w4, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s210ok : natOptimized 6 s210.1 s210.2 = false := by
  decide +kernel
def s211 : Nat × List Nat := (0, [w42, w2, w3, w33, w1, w4, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s211ok : natOptimized 6 s211.1 s211.2 = false := by
  decide +kernel
def s212 : Nat × List Nat := (0, [w43, w2, w3, w33, w1, w4, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s212ok : natOptimized 6 s212.1 s212.2 = false := by
  decide +kernel
def s213 : Nat × List Nat := (0, [w44, w2, w3, w33, w1, w4, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s213ok : natOptimized 6 s213.1 s213.2 = false := by
  decide +kernel
def w97 : Nat := 203927514898986309226534338677054639104
def s214 : Nat × List Nat := (0, [w97, w2, w4, w33, w1, w3, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s214ok : natOptimized 6 s214.1 s214.2 = false := by
  decide +kernel
def w98 : Nat := 340281635466656510950897493886412144582
def s215 : Nat × List Nat := (1, [w98, w2, w33, w1, w3, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s215ok : natOptimized 6 s215.1 s215.2 = false := by
  decide +kernel
def s216 : Nat × List Nat := (0, [w98, w2, w4, w33, w1, w3, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s216ok : natOptimized 6 s216.1 s216.2 = false := by
  decide +kernel
def w99 : Nat := 136330731768935105153710507241545007110
def s217 : Nat × List Nat := (0, [w99, w2, w4, w33, w1, w3, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s217ok : natOptimized 6 s217.1 s217.2 = false := by
  decide +kernel
def w100 : Nat := 23388798735096570652647967812498368
def s218 : Nat × List Nat := (1, [w100, w2, w33, w1, w3, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s218ok : natOptimized 6 s218.1 s218.2 = false := by
  decide +kernel
def s219 : Nat × List Nat := (0, [w100, w2, w4, w33, w1, w3, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s219ok : natOptimized 6 s219.1 s219.2 = false := by
  decide +kernel
def s220 : Nat × List Nat := (0, [w49, w2, w6, w33, w1, w3, w4])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s220ok : natOptimized 6 s220.1 s220.2 = false := by
  decide +kernel
def s221 : Nat × List Nat := (1, [w50, w2, w33, w1, w3, w4])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s221ok : natOptimized 6 s221.1 s221.2 = false := by
  decide +kernel
def s222 : Nat × List Nat := (0, [w50, w2, w6, w33, w1, w3, w4])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s222ok : natOptimized 6 s222.1 s222.2 = false := by
  decide +kernel
def s223 : Nat × List Nat := (0, [w51, w2, w6, w33, w1, w3, w4])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s223ok : natOptimized 6 s223.1 s223.2 = false := by
  decide +kernel
def s224 : Nat × List Nat := (1, [w52, w2, w33, w1, w3, w4])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s224ok : natOptimized 6 s224.1 s224.2 = false := by
  decide +kernel
def s225 : Nat × List Nat := (0, [w52, w2, w6, w33, w1, w3, w4])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s225ok : natOptimized 6 s225.1 s225.2 = false := by
  decide +kernel
def w101 : Nat := 33469617176746154956200736489738350592
def s226 : Nat × List Nat := (0, [w101, w3, w4, w33, w1, w2, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s226ok : natOptimized 6 s226.1 s226.2 = false := by
  decide +kernel
def w102 : Nat := 334217520736877729849642451659581308920
def s227 : Nat × List Nat := (0, [w102, w3, w4, w33, w1, w2, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s227ok : natOptimized 6 s227.1 s227.2 = false := by
  decide +kernel
def w103 : Nat := 130266617039156324052455465014714171448
def s228 : Nat × List Nat := (0, [w103, w3, w4, w33, w1, w2, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s228ok : natOptimized 6 s228.1 s228.2 = false := by
  decide +kernel
def w104 : Nat := 170481286520975250840986250155128786880
def s229 : Nat × List Nat := (0, [w104, w3, w4, w33, w1, w2, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s229ok : natOptimized 6 s229.1 s229.2 = false := by
  decide +kernel
def s230 : Nat × List Nat := (0, [w57, w3, w6, w33, w1, w2, w4])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s230ok : natOptimized 6 s230.1 s230.2 = false := by
  decide +kernel
def s231 : Nat × List Nat := (0, [w58, w3, w6, w33, w1, w2, w4])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s231ok : natOptimized 6 s231.1 s231.2 = false := by
  decide +kernel
def s232 : Nat × List Nat := (0, [w59, w3, w6, w33, w1, w2, w4])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s232ok : natOptimized 6 s232.1 s232.2 = false := by
  decide +kernel
def s233 : Nat × List Nat := (0, [w60, w3, w6, w33, w1, w2, w4])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s233ok : natOptimized 6 s233.1 s233.2 = false := by
  decide +kernel
def w105 : Nat := 31982031738211314802444482249618358272
def s234 : Nat × List Nat := (0, [w105, w4, w6, w33, w1, w2, w3])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s234ok : natOptimized 6 s234.1 s234.2 = false := by
  decide +kernel
def w106 : Nat := 211928788577920953891801715913397387200
def s235 : Nat × List Nat := (0, [w106, w4, w6, w33, w1, w2, w3])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s235ok : natOptimized 6 s235.1 s235.2 = false := by
  decide +kernel
def w107 : Nat := 171968871959510090994742504395248779200
def s236 : Nat × List Nat := (0, [w107, w4, w6, w33, w1, w2, w3])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s236ok : natOptimized 6 s236.1 s236.2 = false := by
  decide +kernel
def w108 : Nat := 7977884880199548094614729268530249728
def s237 : Nat × List Nat := (0, [w108, w4, w6, w33, w1, w2, w3])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s237ok : natOptimized 6 s237.1 s237.2 = false := by
  decide +kernel
def s238 : Nat × List Nat := (2, [w33, w1, w2, w3, w4, w6])
theorem s238ok : natOptimized 7 s238.1 s238.2 = false := by
  apply step [s162, s163, s164, s165, s166, s167, s168, s169, s170, s171, s172, s173, s174, s175, s176, s177, s178, s179, s180, s181, s182, s183, s184, s185, s186, s187, s188, s189, s190, s191, s192, s193, s194, s195, s196, s197, s198, s199, s200, s201, s202, s203, s204, s205, s206, s207, s208, s209, s210, s211, s212, s213, s214, s215, s216, s217, s218, s219, s220, s221, s222, s223, s224, s225, s226, s227, s228, s229, s230, s231, s232, s233, s234, s235, s236, s237] (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨s162ok, s163ok, s164ok, s165ok, s166ok, s167ok, s168ok, s169ok, s170ok, s171ok, s172ok, s173ok, s174ok, s175ok, s176ok, s177ok, s178ok, s179ok, s180ok, s181ok, s182ok, s183ok, s184ok, s185ok, s186ok, s187ok, s188ok, s189ok, s190ok, s191ok, s192ok, s193ok, s194ok, s195ok, s196ok, s197ok, s198ok, s199ok, s200ok, s201ok, s202ok, s203ok, s204ok, s205ok, s206ok, s207ok, s208ok, s209ok, s210ok, s211ok, s212ok, s213ok, s214ok, s215ok, s216ok, s217ok, s218ok, s219ok, s220ok, s221ok, s222ok, s223ok, s224ok, s225ok, s226ok, s227ok, s228ok, s229ok, s230ok, s231ok, s232ok, s233ok, s234ok, s235ok, s236ok, s237ok, List.forall_mem_nil _⟩
def s239 : Nat × List Nat := (1, [w33, w1, w5, w2, w3, w4, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s239ok : natOptimized 7 s239.1 s239.2 = false := by
  decide +kernel
def s240 : Nat × List Nat := (1, [w34, w1, w5, w2, w3, w4, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s240ok : natOptimized 7 s240.1 s240.2 = false := by
  decide +kernel
def s241 : Nat × List Nat := (2, [w35, w1, w2, w3, w4, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s241ok : natOptimized 7 s241.1 s241.2 = false := by
  decide +kernel
def s242 : Nat × List Nat := (1, [w35, w1, w5, w2, w3, w4, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s242ok : natOptimized 7 s242.1 s242.2 = false := by
  decide +kernel
def s243 : Nat × List Nat := (1, [w36, w1, w5, w2, w3, w4, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s243ok : natOptimized 7 s243.1 s243.2 = false := by
  decide +kernel
def s244 : Nat × List Nat := (1, [w37, w1, w2, w3, w4, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s244ok : natOptimized 6 s244.1 s244.2 = false := by
  decide +kernel
def s245 : Nat × List Nat := (0, [w37, w37, w1, w2, w3, w4, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s245ok : natOptimized 6 s245.1 s245.2 = false := by
  decide +kernel
def s246 : Nat × List Nat := (1, [w1, w37, w2, w3, w4, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s246ok : natOptimized 6 s246.1 s246.2 = false := by
  decide +kernel
def s247 : Nat × List Nat := (0, [w1, w37, w1, w2, w3, w4, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s247ok : natOptimized 6 s247.1 s247.2 = false := by
  decide +kernel
def s248 : Nat × List Nat := (0, [w15, w37, w1, w2, w3, w4, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s248ok : natOptimized 6 s248.1 s248.2 = false := by
  decide +kernel
def s249 : Nat × List Nat := (1, [w39, w37, w2, w3, w4, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s249ok : natOptimized 6 s249.1 s249.2 = false := by
  decide +kernel
def s250 : Nat × List Nat := (1, [w39, w1, w2, w3, w4, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s250ok : natOptimized 6 s250.1 s250.2 = false := by
  decide +kernel
def s251 : Nat × List Nat := (0, [w39, w37, w1, w2, w3, w4, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s251ok : natOptimized 6 s251.1 s251.2 = false := by
  decide +kernel
def w109 : Nat := 39882199861763732612354780140106940416
def s252 : Nat × List Nat := (0, [w109, w37, w2, w1, w3, w4, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s252ok : natOptimized 6 s252.1 s252.2 = false := by
  decide +kernel
def w110 : Nat := 340282366919506407581615328546506804230
def s253 : Nat × List Nat := (1, [w110, w2, w1, w3, w4, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s253ok : natOptimized 6 s253.1 s253.2 = false := by
  decide +kernel
def s254 : Nat × List Nat := (0, [w110, w37, w2, w1, w3, w4, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s254ok : natOptimized 6 s254.1 s254.2 = false := by
  decide +kernel
def w111 : Nat := 24120251584993201370482627907158016
def s255 : Nat × List Nat := (1, [w111, w2, w1, w3, w4, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s255ok : natOptimized 6 s255.1 s255.2 = false := by
  decide +kernel
def s256 : Nat × List Nat := (0, [w111, w37, w2, w1, w3, w4, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s256ok : natOptimized 6 s256.1 s256.2 = false := by
  decide +kernel
def w112 : Nat := 300376046806157681767890065778492705798
def s257 : Nat × List Nat := (0, [w112, w37, w2, w1, w3, w4, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s257ok : natOptimized 6 s257.1 s257.2 = false := by
  decide +kernel
def w113 : Nat := 34581368615824794163570345570872590336
def s258 : Nat × List Nat := (0, [w113, w37, w3, w1, w2, w4, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s258ok : natOptimized 6 s258.1 s258.2 = false := by
  decide +kernel
def w114 : Nat := 169061185713426410658811118701594030136
def s259 : Nat × List Nat := (1, [w114, w37, w1, w2, w4, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s259ok : natOptimized 6 s259.1 s259.2 = false := by
  decide +kernel
def s260 : Nat × List Nat := (0, [w114, w37, w3, w1, w2, w4, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s260ok : natOptimized 6 s260.1 s260.2 = false := by
  decide +kernel
def w115 : Nat := 5324951497523931650154917197141508096
def s261 : Nat × List Nat := (0, [w115, w37, w3, w1, w2, w4, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s261ok : natOptimized 6 s261.1 s261.2 = false := by
  decide +kernel
def w116 : Nat := 129154865600077684845085855933579931704
def s262 : Nat × List Nat := (1, [w116, w37, w1, w2, w4, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s262ok : natOptimized 6 s262.1 s262.2 = false := by
  decide +kernel
def s263 : Nat × List Nat := (0, [w116, w37, w3, w1, w2, w4, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s263ok : natOptimized 6 s263.1 s263.2 = false := by
  decide +kernel
def s264 : Nat × List Nat := (0, [w29, w37, w4, w1, w2, w3, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s264ok : natOptimized 6 s264.1 s264.2 = false := by
  decide +kernel
def w117 : Nat := 211927165747468174215086420622036713408
def s265 : Nat × List Nat := (0, [w117, w37, w4, w1, w2, w3, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s265ok : natOptimized 6 s265.1 s265.2 = false := by
  decide +kernel
def s266 : Nat × List Nat := (0, [w78, w37, w4, w1, w2, w3, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s266ok : natOptimized 6 s266.1 s266.2 = false := by
  decide +kernel
def w118 : Nat := 172020845634119448401361157854022614976
def s267 : Nat × List Nat := (0, [w118, w37, w4, w1, w2, w3, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s267ok : natOptimized 6 s267.1 s267.2 = false := by
  decide +kernel
def s268 : Nat × List Nat := (0, [w93, w37, w5, w1, w2, w3, w4])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s268ok : natOptimized 6 s268.1 s268.2 = false := by
  decide +kernel
def w119 : Nat := 41953707673252622504187965803010703360
def s269 : Nat × List Nat := (0, [w119, w37, w5, w1, w2, w3, w4])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s269ok : natOptimized 6 s269.1 s269.2 = false := by
  decide +kernel
def w120 : Nat := 15950764842939516840930727482655506432
def s270 : Nat × List Nat := (0, [w120, w37, w5, w1, w2, w3, w4])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s270ok : natOptimized 6 s270.1 s270.2 = false := by
  decide +kernel
def w121 : Nat := 2047387559903896690462703034996604928
def s271 : Nat × List Nat := (0, [w121, w37, w5, w1, w2, w3, w4])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s271ok : natOptimized 6 s271.1 s271.2 = false := by
  decide +kernel
def s272 : Nat × List Nat := (0, [w0, w1, w2, w37, w3, w4, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s272ok : natOptimized 6 s272.1 s272.2 = false := by
  decide +kernel
def s273 : Nat × List Nat := (0, [w7, w1, w2, w37, w3, w4, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s273ok : natOptimized 6 s273.1 s273.2 = false := by
  decide +kernel
def s274 : Nat × List Nat := (0, [w8, w1, w2, w37, w3, w4, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s274ok : natOptimized 6 s274.1 s274.2 = false := by
  decide +kernel
def s275 : Nat × List Nat := (0, [w9, w1, w2, w37, w3, w4, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s275ok : natOptimized 6 s275.1 s275.2 = false := by
  decide +kernel
def s276 : Nat × List Nat := (0, [w10, w1, w3, w37, w2, w4, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s276ok : natOptimized 6 s276.1 s276.2 = false := by
  decide +kernel
def s277 : Nat × List Nat := (0, [w11, w1, w3, w37, w2, w4, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s277ok : natOptimized 6 s277.1 s277.2 = false := by
  decide +kernel
def s278 : Nat × List Nat := (0, [w12, w1, w3, w37, w2, w4, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s278ok : natOptimized 6 s278.1 s278.2 = false := by
  decide +kernel
def s279 : Nat × List Nat := (0, [w13, w1, w3, w37, w2, w4, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s279ok : natOptimized 6 s279.1 s279.2 = false := by
  decide +kernel
def s280 : Nat × List Nat := (1, [w14, w1, w37, w2, w3, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s280ok : natOptimized 6 s280.1 s280.2 = false := by
  decide +kernel
def s281 : Nat × List Nat := (0, [w14, w1, w4, w37, w2, w3, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s281ok : natOptimized 6 s281.1 s281.2 = false := by
  decide +kernel
def s282 : Nat × List Nat := (0, [w65, w1, w4, w37, w2, w3, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s282ok : natOptimized 6 s282.1 s282.2 = false := by
  decide +kernel
def s283 : Nat × List Nat := (1, [w16, w1, w37, w2, w3, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s283ok : natOptimized 6 s283.1 s283.2 = false := by
  decide +kernel
def s284 : Nat × List Nat := (0, [w16, w1, w4, w37, w2, w3, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s284ok : natOptimized 6 s284.1 s284.2 = false := by
  decide +kernel
def s285 : Nat × List Nat := (0, [w82, w1, w4, w37, w2, w3, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s285ok : natOptimized 6 s285.1 s285.2 = false := by
  decide +kernel
def s286 : Nat × List Nat := (1, [w33, w1, w37, w2, w3, w4])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s286ok : natOptimized 6 s286.1 s286.2 = false := by
  decide +kernel
def s287 : Nat × List Nat := (0, [w33, w1, w5, w37, w2, w3, w4])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s287ok : natOptimized 6 s287.1 s287.2 = false := by
  decide +kernel
def s288 : Nat × List Nat := (0, [w34, w1, w5, w37, w2, w3, w4])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s288ok : natOptimized 6 s288.1 s288.2 = false := by
  decide +kernel
def s289 : Nat × List Nat := (1, [w35, w1, w37, w2, w3, w4])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s289ok : natOptimized 6 s289.1 s289.2 = false := by
  decide +kernel
def s290 : Nat × List Nat := (0, [w35, w1, w5, w37, w2, w3, w4])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s290ok : natOptimized 6 s290.1 s290.2 = false := by
  decide +kernel
def s291 : Nat × List Nat := (0, [w36, w1, w5, w37, w2, w3, w4])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s291ok : natOptimized 6 s291.1 s291.2 = false := by
  decide +kernel
def s292 : Nat × List Nat := (0, [w41, w2, w3, w37, w1, w4, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s292ok : natOptimized 6 s292.1 s292.2 = false := by
  decide +kernel
def s293 : Nat × List Nat := (0, [w42, w2, w3, w37, w1, w4, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s293ok : natOptimized 6 s293.1 s293.2 = false := by
  decide +kernel
def s294 : Nat × List Nat := (0, [w43, w2, w3, w37, w1, w4, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s294ok : natOptimized 6 s294.1 s294.2 = false := by
  decide +kernel
def s295 : Nat × List Nat := (0, [w44, w2, w3, w37, w1, w4, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s295ok : natOptimized 6 s295.1 s295.2 = false := by
  decide +kernel
def s296 : Nat × List Nat := (0, [w97, w2, w4, w37, w1, w3, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s296ok : natOptimized 6 s296.1 s296.2 = false := by
  decide +kernel
def s297 : Nat × List Nat := (1, [w98, w2, w37, w1, w3, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s297ok : natOptimized 6 s297.1 s297.2 = false := by
  decide +kernel
def s298 : Nat × List Nat := (0, [w98, w2, w4, w37, w1, w3, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s298ok : natOptimized 6 s298.1 s298.2 = false := by
  decide +kernel
def s299 : Nat × List Nat := (0, [w99, w2, w4, w37, w1, w3, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s299ok : natOptimized 6 s299.1 s299.2 = false := by
  decide +kernel
def s300 : Nat × List Nat := (1, [w100, w2, w37, w1, w3, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s300ok : natOptimized 6 s300.1 s300.2 = false := by
  decide +kernel
def s301 : Nat × List Nat := (0, [w100, w2, w4, w37, w1, w3, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s301ok : natOptimized 6 s301.1 s301.2 = false := by
  decide +kernel
def s302 : Nat × List Nat := (0, [w45, w2, w5, w37, w1, w3, w4])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s302ok : natOptimized 6 s302.1 s302.2 = false := by
  decide +kernel
def s303 : Nat × List Nat := (1, [w46, w2, w37, w1, w3, w4])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s303ok : natOptimized 6 s303.1 s303.2 = false := by
  decide +kernel
def s304 : Nat × List Nat := (0, [w46, w2, w5, w37, w1, w3, w4])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s304ok : natOptimized 6 s304.1 s304.2 = false := by
  decide +kernel
def s305 : Nat × List Nat := (0, [w47, w2, w5, w37, w1, w3, w4])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s305ok : natOptimized 6 s305.1 s305.2 = false := by
  decide +kernel
def s306 : Nat × List Nat := (1, [w48, w2, w37, w1, w3, w4])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s306ok : natOptimized 6 s306.1 s306.2 = false := by
  decide +kernel
def s307 : Nat × List Nat := (0, [w48, w2, w5, w37, w1, w3, w4])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s307ok : natOptimized 6 s307.1 s307.2 = false := by
  decide +kernel
def s308 : Nat × List Nat := (0, [w101, w3, w4, w37, w1, w2, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s308ok : natOptimized 6 s308.1 s308.2 = false := by
  decide +kernel
def s309 : Nat × List Nat := (0, [w102, w3, w4, w37, w1, w2, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s309ok : natOptimized 6 s309.1 s309.2 = false := by
  decide +kernel
def s310 : Nat × List Nat := (0, [w103, w3, w4, w37, w1, w2, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s310ok : natOptimized 6 s310.1 s310.2 = false := by
  decide +kernel
def s311 : Nat × List Nat := (0, [w104, w3, w4, w37, w1, w2, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s311ok : natOptimized 6 s311.1 s311.2 = false := by
  decide +kernel
def s312 : Nat × List Nat := (0, [w53, w3, w5, w37, w1, w2, w4])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s312ok : natOptimized 6 s312.1 s312.2 = false := by
  decide +kernel
def s313 : Nat × List Nat := (0, [w54, w3, w5, w37, w1, w2, w4])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s313ok : natOptimized 6 s313.1 s313.2 = false := by
  decide +kernel
def s314 : Nat × List Nat := (0, [w55, w3, w5, w37, w1, w2, w4])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s314ok : natOptimized 6 s314.1 s314.2 = false := by
  decide +kernel
def s315 : Nat × List Nat := (0, [w56, w3, w5, w37, w1, w2, w4])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s315ok : natOptimized 6 s315.1 s315.2 = false := by
  decide +kernel
def w122 : Nat := 22677356534487172132499033967931949056
def s316 : Nat × List Nat := (0, [w122, w4, w5, w37, w1, w2, w3])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s316ok : natOptimized 6 s316.1 s316.2 = false := by
  decide +kernel
def w123 : Nat := 207276489993547339327945190997290385344
def s317 : Nat × List Nat := (0, [w123, w4, w5, w37, w1, w2, w3])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s317ok : natOptimized 6 s317.1 s317.2 = false := by
  decide +kernel
def w124 : Nat := 181273547163234233664687952676935188416
def s318 : Nat × List Nat := (0, [w124, w4, w5, w37, w1, w2, w3])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s318ok : natOptimized 6 s318.1 s318.2 = false := by
  decide +kernel
def w125 : Nat := 3325586295825933530758204352423247872
def s319 : Nat × List Nat := (0, [w125, w4, w5, w37, w1, w2, w3])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s319ok : natOptimized 6 s319.1 s319.2 = false := by
  decide +kernel
def s320 : Nat × List Nat := (2, [w37, w1, w2, w3, w4, w5])
theorem s320ok : natOptimized 7 s320.1 s320.2 = false := by
  apply step [s244, s245, s246, s247, s248, s249, s250, s251, s252, s253, s254, s255, s256, s257, s258, s259, s260, s261, s262, s263, s264, s265, s266, s267, s268, s269, s270, s271, s272, s273, s274, s275, s276, s277, s278, s279, s280, s281, s282, s283, s284, s285, s286, s287, s288, s289, s290, s291, s292, s293, s294, s295, s296, s297, s298, s299, s300, s301, s302, s303, s304, s305, s306, s307, s308, s309, s310, s311, s312, s313, s314, s315, s316, s317, s318, s319] (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨s244ok, s245ok, s246ok, s247ok, s248ok, s249ok, s250ok, s251ok, s252ok, s253ok, s254ok, s255ok, s256ok, s257ok, s258ok, s259ok, s260ok, s261ok, s262ok, s263ok, s264ok, s265ok, s266ok, s267ok, s268ok, s269ok, s270ok, s271ok, s272ok, s273ok, s274ok, s275ok, s276ok, s277ok, s278ok, s279ok, s280ok, s281ok, s282ok, s283ok, s284ok, s285ok, s286ok, s287ok, s288ok, s289ok, s290ok, s291ok, s292ok, s293ok, s294ok, s295ok, s296ok, s297ok, s298ok, s299ok, s300ok, s301ok, s302ok, s303ok, s304ok, s305ok, s306ok, s307ok, s308ok, s309ok, s310ok, s311ok, s312ok, s313ok, s314ok, s315ok, s316ok, s317ok, s318ok, s319ok, List.forall_mem_nil _⟩
def s321 : Nat × List Nat := (1, [w37, w1, w6, w2, w3, w4, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s321ok : natOptimized 7 s321.1 s321.2 = false := by
  decide +kernel
def s322 : Nat × List Nat := (1, [w38, w1, w6, w2, w3, w4, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s322ok : natOptimized 7 s322.1 s322.2 = false := by
  decide +kernel
def s323 : Nat × List Nat := (2, [w39, w1, w2, w3, w4, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s323ok : natOptimized 7 s323.1 s323.2 = false := by
  decide +kernel
def s324 : Nat × List Nat := (1, [w39, w1, w6, w2, w3, w4, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s324ok : natOptimized 7 s324.1 s324.2 = false := by
  decide +kernel
def s325 : Nat × List Nat := (1, [w40, w1, w6, w2, w3, w4, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s325ok : natOptimized 7 s325.1 s325.2 = false := by
  decide +kernel
def s326 : Nat × List Nat := (1, [w41, w2, w3, w1, w4, w5, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s326ok : natOptimized 7 s326.1 s326.2 = false := by
  decide +kernel
def s327 : Nat × List Nat := (1, [w42, w2, w3, w1, w4, w5, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s327ok : natOptimized 7 s327.1 s327.2 = false := by
  decide +kernel
def s328 : Nat × List Nat := (1, [w43, w2, w3, w1, w4, w5, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s328ok : natOptimized 7 s328.1 s328.2 = false := by
  decide +kernel
def s329 : Nat × List Nat := (1, [w44, w2, w3, w1, w4, w5, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s329ok : natOptimized 7 s329.1 s329.2 = false := by
  decide +kernel
def s330 : Nat × List Nat := (1, [w97, w2, w4, w1, w3, w5, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s330ok : natOptimized 7 s330.1 s330.2 = false := by
  decide +kernel
def s331 : Nat × List Nat := (1, [w2, w98, w1, w3, w5, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s331ok : natOptimized 6 s331.1 s331.2 = false := by
  decide +kernel
def s332 : Nat × List Nat := (0, [w2, w98, w2, w1, w3, w5, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s332ok : natOptimized 6 s332.1 s332.2 = false := by
  decide +kernel
def s333 : Nat × List Nat := (1, [w98, w2, w1, w3, w5, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s333ok : natOptimized 6 s333.1 s333.2 = false := by
  decide +kernel
def s334 : Nat × List Nat := (0, [w98, w98, w2, w1, w3, w5, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s334ok : natOptimized 6 s334.1 s334.2 = false := by
  decide +kernel
def s335 : Nat × List Nat := (1, [w100, w98, w1, w3, w5, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s335ok : natOptimized 6 s335.1 s335.2 = false := by
  decide +kernel
def s336 : Nat × List Nat := (1, [w100, w2, w1, w3, w5, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s336ok : natOptimized 6 s336.1 s336.2 = false := by
  decide +kernel
def s337 : Nat × List Nat := (0, [w100, w98, w2, w1, w3, w5, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s337ok : natOptimized 6 s337.1 s337.2 = false := by
  decide +kernel
def s338 : Nat × List Nat := (0, [w15, w98, w2, w1, w3, w5, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s338ok : natOptimized 6 s338.1 s338.2 = false := by
  decide +kernel
def w126 : Nat := 297692743093367519610842975236773643200
def s339 : Nat × List Nat := (1, [w126, w1, w2, w3, w5, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s339ok : natOptimized 6 s339.1 s339.2 = false := by
  decide +kernel
def s340 : Nat × List Nat := (0, [w126, w98, w1, w2, w3, w5, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s340ok : natOptimized 6 s340.1 s340.2 = false := by
  decide +kernel
def w127 : Nat := 340282366920938463460739891690003234807
def s341 : Nat × List Nat := (0, [w127, w98, w1, w2, w3, w5, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s341ok : natOptimized 6 s341.1 s341.2 = false := by
  decide +kernel
def w128 : Nat := 42588892373288991340054518649638501382
def s342 : Nat × List Nat := (0, [w128, w98, w1, w2, w3, w5, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s342ok : natOptimized 6 s342.1 s342.2 = false := by
  decide +kernel
def s343 : Nat × List Nat := (1, [w68, w1, w2, w3, w5, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s343ok : natOptimized 6 s343.1 s343.2 = false := by
  decide +kernel
def s344 : Nat × List Nat := (0, [w68, w98, w1, w2, w3, w5, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s344ok : natOptimized 6 s344.1 s344.2 = false := by
  decide +kernel
def w129 : Nat := 163735583911067190673716151012881870848
def s345 : Nat × List Nat := (1, [w129, w98, w2, w1, w5, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s345ok : natOptimized 6 s345.1 s345.2 = false := by
  decide +kernel
def s346 : Nat × List Nat := (0, [w129, w98, w3, w2, w1, w5, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s346ok : natOptimized 6 s346.1 s346.2 = false := by
  decide +kernel
def w130 : Nat := 340282285771491799285837544377982795774
def s347 : Nat × List Nat := (0, [w130, w98, w3, w2, w1, w5, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s347ok : natOptimized 6 s347.1 s347.2 = false := by
  decide +kernel
def w131 : Nat := 176546051555589320277181342873530273734
def s348 : Nat × List Nat := (1, [w131, w98, w2, w1, w5, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s348ok : natOptimized 6 s348.1 s348.2 = false := by
  decide +kernel
def s349 : Nat × List Nat := (0, [w131, w98, w3, w2, w1, w5, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s349ok : natOptimized 6 s349.1 s349.2 = false := by
  decide +kernel
def w132 : Nat := 650304835288334940050491570651192
def s350 : Nat × List Nat := (0, [w132, w98, w3, w2, w1, w5, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s350ok : natOptimized 6 s350.1 s350.2 = false := by
  decide +kernel
def w133 : Nat := 26002211376031153167799227897560301568
def s351 : Nat × List Nat := (0, [w133, w98, w5, w2, w1, w3, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s351ok : natOptimized 6 s351.1 s351.2 = false := by
  decide +kernel
def w134 : Nat := 340282366920938463446355504309207039942
def s352 : Nat × List Nat := (0, [w134, w98, w5, w2, w1, w3, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s352ok : natOptimized 6 s352.1 s352.2 = false := by
  decide +kernel
def w135 : Nat := 314279424090625357783098265988851843014
def s353 : Nat × List Nat := (0, [w135, w98, w5, w2, w1, w3, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s353ok : natOptimized 6 s353.1 s353.2 = false := by
  decide +kernel
def w136 : Nat := 731454281952495458010422794895360
def s354 : Nat × List Nat := (0, [w136, w98, w5, w2, w1, w3, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s354ok : natOptimized 6 s354.1 s354.2 = false := by
  decide +kernel
def w137 : Nat := 39959185164128910400988711415311237120
def s355 : Nat × List Nat := (0, [w137, w98, w6, w2, w1, w3, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s355ok : natOptimized 6 s355.1 s355.2 = false := by
  decide +kernel
def w138 : Nat := 340282366920938463446967993989249515462
def s356 : Nat × List Nat := (0, [w138, w98, w6, w2, w1, w3, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s356ok : natOptimized 6 s356.1 s356.2 = false := by
  decide +kernel
def w139 : Nat := 300322450302527600549908782471100907462
def s357 : Nat × List Nat := (0, [w139, w98, w6, w2, w1, w3, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s357ok : natOptimized 6 s357.1 s357.2 = false := by
  decide +kernel
def w140 : Nat := 731454281952496070500102837370880
def s358 : Nat × List Nat := (0, [w140, w98, w6, w2, w1, w3, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s358ok : natOptimized 6 s358.1 s358.2 = false := by
  decide +kernel
def s359 : Nat × List Nat := (0, [w0, w2, w1, w98, w3, w5, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s359ok : natOptimized 6 s359.1 s359.2 = false := by
  decide +kernel
def s360 : Nat × List Nat := (0, [w7, w2, w1, w98, w3, w5, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s360ok : natOptimized 6 s360.1 s360.2 = false := by
  decide +kernel
def s361 : Nat × List Nat := (0, [w9, w2, w1, w98, w3, w5, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s361ok : natOptimized 6 s361.1 s361.2 = false := by
  decide +kernel
def s362 : Nat × List Nat := (0, [w8, w2, w1, w98, w3, w5, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s362ok : natOptimized 6 s362.1 s362.2 = false := by
  decide +kernel
def s363 : Nat × List Nat := (0, [w41, w2, w3, w98, w1, w5, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s363ok : natOptimized 6 s363.1 s363.2 = false := by
  decide +kernel
def s364 : Nat × List Nat := (0, [w42, w2, w3, w98, w1, w5, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s364ok : natOptimized 6 s364.1 s364.2 = false := by
  decide +kernel
def s365 : Nat × List Nat := (0, [w43, w2, w3, w98, w1, w5, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s365ok : natOptimized 6 s365.1 s365.2 = false := by
  decide +kernel
def s366 : Nat × List Nat := (0, [w44, w2, w3, w98, w1, w5, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s366ok : natOptimized 6 s366.1 s366.2 = false := by
  decide +kernel
def s367 : Nat × List Nat := (0, [w45, w2, w5, w98, w1, w3, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s367ok : natOptimized 6 s367.1 s367.2 = false := by
  decide +kernel
def s368 : Nat × List Nat := (1, [w46, w2, w98, w1, w3, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s368ok : natOptimized 6 s368.1 s368.2 = false := by
  decide +kernel
def s369 : Nat × List Nat := (0, [w46, w2, w5, w98, w1, w3, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s369ok : natOptimized 6 s369.1 s369.2 = false := by
  decide +kernel
def s370 : Nat × List Nat := (0, [w47, w2, w5, w98, w1, w3, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s370ok : natOptimized 6 s370.1 s370.2 = false := by
  decide +kernel
def s371 : Nat × List Nat := (1, [w48, w2, w98, w1, w3, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s371ok : natOptimized 6 s371.1 s371.2 = false := by
  decide +kernel
def s372 : Nat × List Nat := (0, [w48, w2, w5, w98, w1, w3, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s372ok : natOptimized 6 s372.1 s372.2 = false := by
  decide +kernel
def s373 : Nat × List Nat := (0, [w49, w2, w6, w98, w1, w3, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s373ok : natOptimized 6 s373.1 s373.2 = false := by
  decide +kernel
def s374 : Nat × List Nat := (1, [w50, w2, w98, w1, w3, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s374ok : natOptimized 6 s374.1 s374.2 = false := by
  decide +kernel
def s375 : Nat × List Nat := (0, [w50, w2, w6, w98, w1, w3, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s375ok : natOptimized 6 s375.1 s375.2 = false := by
  decide +kernel
def s376 : Nat × List Nat := (0, [w51, w2, w6, w98, w1, w3, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s376ok : natOptimized 6 s376.1 s376.2 = false := by
  decide +kernel
def s377 : Nat × List Nat := (1, [w52, w2, w98, w1, w3, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s377ok : natOptimized 6 s377.1 s377.2 = false := by
  decide +kernel
def s378 : Nat × List Nat := (0, [w52, w2, w6, w98, w1, w3, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s378ok : natOptimized 6 s378.1 s378.2 = false := by
  decide +kernel
def s379 : Nat × List Nat := (0, [w10, w1, w3, w98, w2, w5, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s379ok : natOptimized 6 s379.1 s379.2 = false := by
  decide +kernel
def s380 : Nat × List Nat := (0, [w11, w1, w3, w98, w2, w5, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s380ok : natOptimized 6 s380.1 s380.2 = false := by
  decide +kernel
def s381 : Nat × List Nat := (0, [w12, w1, w3, w98, w2, w5, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s381ok : natOptimized 6 s381.1 s381.2 = false := by
  decide +kernel
def s382 : Nat × List Nat := (0, [w13, w1, w3, w98, w2, w5, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s382ok : natOptimized 6 s382.1 s382.2 = false := by
  decide +kernel
def s383 : Nat × List Nat := (1, [w33, w1, w98, w2, w3, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s383ok : natOptimized 6 s383.1 s383.2 = false := by
  decide +kernel
def s384 : Nat × List Nat := (0, [w33, w1, w5, w98, w2, w3, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s384ok : natOptimized 6 s384.1 s384.2 = false := by
  decide +kernel
def s385 : Nat × List Nat := (0, [w34, w1, w5, w98, w2, w3, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s385ok : natOptimized 6 s385.1 s385.2 = false := by
  decide +kernel
def s386 : Nat × List Nat := (1, [w35, w1, w98, w2, w3, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s386ok : natOptimized 6 s386.1 s386.2 = false := by
  decide +kernel
def s387 : Nat × List Nat := (0, [w35, w1, w5, w98, w2, w3, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s387ok : natOptimized 6 s387.1 s387.2 = false := by
  decide +kernel
def s388 : Nat × List Nat := (0, [w36, w1, w5, w98, w2, w3, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s388ok : natOptimized 6 s388.1 s388.2 = false := by
  decide +kernel
def s389 : Nat × List Nat := (1, [w37, w1, w98, w2, w3, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s389ok : natOptimized 6 s389.1 s389.2 = false := by
  decide +kernel
def s390 : Nat × List Nat := (0, [w37, w1, w6, w98, w2, w3, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s390ok : natOptimized 6 s390.1 s390.2 = false := by
  decide +kernel
def s391 : Nat × List Nat := (0, [w38, w1, w6, w98, w2, w3, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s391ok : natOptimized 6 s391.1 s391.2 = false := by
  decide +kernel
def s392 : Nat × List Nat := (1, [w39, w1, w98, w2, w3, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s392ok : natOptimized 6 s392.1 s392.2 = false := by
  decide +kernel
def s393 : Nat × List Nat := (0, [w39, w1, w6, w98, w2, w3, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s393ok : natOptimized 6 s393.1 s393.2 = false := by
  decide +kernel
def s394 : Nat × List Nat := (0, [w40, w1, w6, w98, w2, w3, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s394ok : natOptimized 6 s394.1 s394.2 = false := by
  decide +kernel
def s395 : Nat × List Nat := (0, [w53, w3, w5, w98, w2, w1, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s395ok : natOptimized 6 s395.1 s395.2 = false := by
  decide +kernel
def s396 : Nat × List Nat := (0, [w54, w3, w5, w98, w2, w1, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s396ok : natOptimized 6 s396.1 s396.2 = false := by
  decide +kernel
def s397 : Nat × List Nat := (0, [w55, w3, w5, w98, w2, w1, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s397ok : natOptimized 6 s397.1 s397.2 = false := by
  decide +kernel
def s398 : Nat × List Nat := (0, [w56, w3, w5, w98, w2, w1, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s398ok : natOptimized 6 s398.1 s398.2 = false := by
  decide +kernel
def s399 : Nat × List Nat := (0, [w57, w3, w6, w98, w2, w1, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s399ok : natOptimized 6 s399.1 s399.2 = false := by
  decide +kernel
def s400 : Nat × List Nat := (0, [w58, w3, w6, w98, w2, w1, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s400ok : natOptimized 6 s400.1 s400.2 = false := by
  decide +kernel
def s401 : Nat × List Nat := (0, [w59, w3, w6, w98, w2, w1, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s401ok : natOptimized 6 s401.1 s401.2 = false := by
  decide +kernel
def s402 : Nat × List Nat := (0, [w60, w3, w6, w98, w2, w1, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s402ok : natOptimized 6 s402.1 s402.2 = false := by
  decide +kernel
def s403 : Nat × List Nat := (0, [w61, w5, w6, w98, w2, w1, w3])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s403ok : natOptimized 6 s403.1 s403.2 = false := by
  decide +kernel
def s404 : Nat × List Nat := (0, [w62, w5, w6, w98, w2, w1, w3])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s404ok : natOptimized 6 s404.1 s404.2 = false := by
  decide +kernel
def s405 : Nat × List Nat := (0, [w63, w5, w6, w98, w2, w1, w3])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s405ok : natOptimized 6 s405.1 s405.2 = false := by
  decide +kernel
def s406 : Nat × List Nat := (0, [w64, w5, w6, w98, w2, w1, w3])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s406ok : natOptimized 6 s406.1 s406.2 = false := by
  decide +kernel
def s407 : Nat × List Nat := (2, [w98, w2, w1, w3, w5, w6])
theorem s407ok : natOptimized 7 s407.1 s407.2 = false := by
  apply step [s331, s332, s333, s334, s335, s336, s337, s338, s339, s340, s341, s342, s343, s344, s345, s346, s347, s348, s349, s350, s351, s352, s353, s354, s355, s356, s357, s358, s359, s360, s361, s362, s363, s364, s365, s366, s367, s368, s369, s370, s371, s372, s373, s374, s375, s376, s377, s378, s379, s380, s381, s382, s383, s384, s385, s386, s387, s388, s389, s390, s391, s392, s393, s394, s395, s396, s397, s398, s399, s400, s401, s402, s403, s404, s405, s406] (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨s331ok, s332ok, s333ok, s334ok, s335ok, s336ok, s337ok, s338ok, s339ok, s340ok, s341ok, s342ok, s343ok, s344ok, s345ok, s346ok, s347ok, s348ok, s349ok, s350ok, s351ok, s352ok, s353ok, s354ok, s355ok, s356ok, s357ok, s358ok, s359ok, s360ok, s361ok, s362ok, s363ok, s364ok, s365ok, s366ok, s367ok, s368ok, s369ok, s370ok, s371ok, s372ok, s373ok, s374ok, s375ok, s376ok, s377ok, s378ok, s379ok, s380ok, s381ok, s382ok, s383ok, s384ok, s385ok, s386ok, s387ok, s388ok, s389ok, s390ok, s391ok, s392ok, s393ok, s394ok, s395ok, s396ok, s397ok, s398ok, s399ok, s400ok, s401ok, s402ok, s403ok, s404ok, s405ok, s406ok, List.forall_mem_nil _⟩
def s408 : Nat × List Nat := (1, [w98, w2, w4, w1, w3, w5, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s408ok : natOptimized 7 s408.1 s408.2 = false := by
  decide +kernel
def s409 : Nat × List Nat := (1, [w99, w2, w4, w1, w3, w5, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s409ok : natOptimized 7 s409.1 s409.2 = false := by
  decide +kernel
def s410 : Nat × List Nat := (2, [w100, w2, w1, w3, w5, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s410ok : natOptimized 7 s410.1 s410.2 = false := by
  decide +kernel
def s411 : Nat × List Nat := (1, [w100, w2, w4, w1, w3, w5, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s411ok : natOptimized 7 s411.1 s411.2 = false := by
  decide +kernel
def s412 : Nat × List Nat := (1, [w45, w2, w5, w1, w3, w4, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s412ok : natOptimized 7 s412.1 s412.2 = false := by
  decide +kernel
def s413 : Nat × List Nat := (1, [w2, w46, w1, w3, w4, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s413ok : natOptimized 6 s413.1 s413.2 = false := by
  decide +kernel
def s414 : Nat × List Nat := (0, [w2, w46, w2, w1, w3, w4, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s414ok : natOptimized 6 s414.1 s414.2 = false := by
  decide +kernel
def s415 : Nat × List Nat := (1, [w46, w2, w1, w3, w4, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s415ok : natOptimized 6 s415.1 s415.2 = false := by
  decide +kernel
def s416 : Nat × List Nat := (0, [w46, w46, w2, w1, w3, w4, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s416ok : natOptimized 6 s416.1 s416.2 = false := by
  decide +kernel
def s417 : Nat × List Nat := (1, [w48, w46, w1, w3, w4, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s417ok : natOptimized 6 s417.1 s417.2 = false := by
  decide +kernel
def s418 : Nat × List Nat := (1, [w48, w2, w1, w3, w4, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s418ok : natOptimized 6 s418.1 s418.2 = false := by
  decide +kernel
def s419 : Nat × List Nat := (0, [w48, w46, w2, w1, w3, w4, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s419ok : natOptimized 6 s419.1 s419.2 = false := by
  decide +kernel
def s420 : Nat × List Nat := (0, [w15, w46, w2, w1, w3, w4, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s420ok : natOptimized 6 s420.1 s420.2 = false := by
  decide +kernel
def w141 : Nat := 297693451086209759615662133576041873408
def s421 : Nat × List Nat := (1, [w141, w1, w2, w3, w4, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s421ok : natOptimized 6 s421.1 s421.2 = false := by
  decide +kernel
def s422 : Nat × List Nat := (0, [w141, w46, w1, w2, w3, w4, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s422ok : natOptimized 6 s422.1 s422.2 = false := by
  decide +kernel
def w142 : Nat := 340282366920938463460758012603702169591
def s423 : Nat × List Nat := (0, [w142, w46, w1, w2, w3, w4, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s423ok : natOptimized 6 s423.1 s423.2 = false := by
  decide +kernel
def w143 : Nat := 42588892373288991340072639563337436166
def s424 : Nat × List Nat := (0, [w143, w46, w1, w2, w3, w4, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s424ok : natOptimized 6 s424.1 s424.2 = false := by
  decide +kernel
def w144 : Nat := 23461439712505023239464322860017
def s425 : Nat × List Nat := (1, [w144, w1, w2, w3, w4, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s425ok : natOptimized 6 s425.1 s425.2 = false := by
  decide +kernel
def s426 : Nat × List Nat := (0, [w144, w46, w1, w2, w3, w4, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s426ok : natOptimized 6 s426.1 s426.2 = false := by
  decide +kernel
def w145 : Nat := 163736213299667496732942827722055876608
def s427 : Nat × List Nat := (0, [w145, w46, w3, w2, w1, w4, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s427ok : natOptimized 6 s427.1 s427.2 = false := by
  decide +kernel
def w146 : Nat := 340282364375733733231448146921775955006
def s428 : Nat × List Nat := (0, [w146, w46, w3, w2, w1, w4, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s428ok : natOptimized 6 s428.1 s428.2 = false := by
  decide +kernel
def w147 : Nat := 176546130159831254222791945417323432966
def s429 : Nat × List Nat := (0, [w147, w46, w3, w2, w1, w4, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s429ok : natOptimized 6 s429.1 s429.2 = false := by
  decide +kernel
def w148 : Nat := 20916234982275713373782396645432
def s430 : Nat × List Nat := (0, [w148, w46, w3, w2, w1, w4, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s430ok : natOptimized 6 s430.1 s430.2 = false := by
  decide +kernel
def w149 : Nat := 203950880236281693306566255475039407104
def s431 : Nat × List Nat := (0, [w149, w46, w4, w2, w1, w3, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s431ok : natOptimized 6 s431.1 s431.2 = false := by
  decide +kernel
def s432 : Nat × List Nat := (0, [w134, w46, w4, w2, w1, w3, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s432ok : natOptimized 6 s432.1 s432.2 = false := by
  decide +kernel
def w150 : Nat := 136331463223217057649168517664339902470
def s433 : Nat × List Nat := (0, [w150, w46, w4, w2, w1, w3, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s433ok : natOptimized 6 s433.1 s433.2 = false := by
  decide +kernel
def w151 : Nat := 23461439712490620731169827730368
def s434 : Nat × List Nat := (0, [w151, w46, w4, w2, w1, w3, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s434ok : natOptimized 6 s434.1 s434.2 = false := by
  decide +kernel
def w152 : Nat := 39959893156971228914934581195498848256
def s435 : Nat × List Nat := (0, [w152, w46, w6, w2, w1, w3, w4])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s435ok : natOptimized 6 s435.1 s435.2 = false := by
  decide +kernel
def w153 : Nat := 340282366920938384937859403462029069318
def s436 : Nat × List Nat := (0, [w153, w46, w6, w2, w1, w3, w4])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s436ok : natOptimized 6 s436.1 s436.2 = false := by
  decide +kernel
def w154 : Nat := 300322450302527522040800191943880461318
def s437 : Nat × List Nat := (0, [w154, w46, w6, w2, w1, w3, w4])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s437ok : natOptimized 6 s437.1 s437.2 = false := by
  decide +kernel
def w155 : Nat := 23461439633982124630322649759744
def s438 : Nat × List Nat := (0, [w155, w46, w6, w2, w1, w3, w4])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s438ok : natOptimized 6 s438.1 s438.2 = false := by
  decide +kernel
def s439 : Nat × List Nat := (0, [w0, w2, w1, w46, w3, w4, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s439ok : natOptimized 6 s439.1 s439.2 = false := by
  decide +kernel
def s440 : Nat × List Nat := (0, [w7, w2, w1, w46, w3, w4, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s440ok : natOptimized 6 s440.1 s440.2 = false := by
  decide +kernel
def s441 : Nat × List Nat := (0, [w9, w2, w1, w46, w3, w4, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s441ok : natOptimized 6 s441.1 s441.2 = false := by
  decide +kernel
def s442 : Nat × List Nat := (0, [w8, w2, w1, w46, w3, w4, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s442ok : natOptimized 6 s442.1 s442.2 = false := by
  decide +kernel
def s443 : Nat × List Nat := (0, [w41, w2, w3, w46, w1, w4, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s443ok : natOptimized 6 s443.1 s443.2 = false := by
  decide +kernel
def s444 : Nat × List Nat := (0, [w42, w2, w3, w46, w1, w4, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s444ok : natOptimized 6 s444.1 s444.2 = false := by
  decide +kernel
def s445 : Nat × List Nat := (0, [w43, w2, w3, w46, w1, w4, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s445ok : natOptimized 6 s445.1 s445.2 = false := by
  decide +kernel
def s446 : Nat × List Nat := (0, [w44, w2, w3, w46, w1, w4, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s446ok : natOptimized 6 s446.1 s446.2 = false := by
  decide +kernel
def s447 : Nat × List Nat := (0, [w97, w2, w4, w46, w1, w3, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s447ok : natOptimized 6 s447.1 s447.2 = false := by
  decide +kernel
def s448 : Nat × List Nat := (1, [w98, w2, w46, w1, w3, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s448ok : natOptimized 6 s448.1 s448.2 = false := by
  decide +kernel
def s449 : Nat × List Nat := (0, [w98, w2, w4, w46, w1, w3, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s449ok : natOptimized 6 s449.1 s449.2 = false := by
  decide +kernel
def s450 : Nat × List Nat := (0, [w99, w2, w4, w46, w1, w3, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s450ok : natOptimized 6 s450.1 s450.2 = false := by
  decide +kernel
def s451 : Nat × List Nat := (1, [w100, w2, w46, w1, w3, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s451ok : natOptimized 6 s451.1 s451.2 = false := by
  decide +kernel
def s452 : Nat × List Nat := (0, [w100, w2, w4, w46, w1, w3, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s452ok : natOptimized 6 s452.1 s452.2 = false := by
  decide +kernel
def s453 : Nat × List Nat := (0, [w49, w2, w6, w46, w1, w3, w4])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s453ok : natOptimized 6 s453.1 s453.2 = false := by
  decide +kernel
def s454 : Nat × List Nat := (1, [w50, w2, w46, w1, w3, w4])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s454ok : natOptimized 6 s454.1 s454.2 = false := by
  decide +kernel
def s455 : Nat × List Nat := (0, [w50, w2, w6, w46, w1, w3, w4])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s455ok : natOptimized 6 s455.1 s455.2 = false := by
  decide +kernel
def s456 : Nat × List Nat := (0, [w51, w2, w6, w46, w1, w3, w4])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s456ok : natOptimized 6 s456.1 s456.2 = false := by
  decide +kernel
def s457 : Nat × List Nat := (1, [w52, w2, w46, w1, w3, w4])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s457ok : natOptimized 6 s457.1 s457.2 = false := by
  decide +kernel
def s458 : Nat × List Nat := (0, [w52, w2, w6, w46, w1, w3, w4])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s458ok : natOptimized 6 s458.1 s458.2 = false := by
  decide +kernel
def s459 : Nat × List Nat := (0, [w10, w1, w3, w46, w2, w4, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s459ok : natOptimized 6 s459.1 s459.2 = false := by
  decide +kernel
def s460 : Nat × List Nat := (0, [w11, w1, w3, w46, w2, w4, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s460ok : natOptimized 6 s460.1 s460.2 = false := by
  decide +kernel
def s461 : Nat × List Nat := (0, [w12, w1, w3, w46, w2, w4, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s461ok : natOptimized 6 s461.1 s461.2 = false := by
  decide +kernel
def s462 : Nat × List Nat := (0, [w13, w1, w3, w46, w2, w4, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s462ok : natOptimized 6 s462.1 s462.2 = false := by
  decide +kernel
def s463 : Nat × List Nat := (1, [w14, w1, w46, w2, w3, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s463ok : natOptimized 6 s463.1 s463.2 = false := by
  decide +kernel
def s464 : Nat × List Nat := (0, [w14, w1, w4, w46, w2, w3, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s464ok : natOptimized 6 s464.1 s464.2 = false := by
  decide +kernel
def s465 : Nat × List Nat := (0, [w65, w1, w4, w46, w2, w3, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s465ok : natOptimized 6 s465.1 s465.2 = false := by
  decide +kernel
def s466 : Nat × List Nat := (1, [w16, w1, w46, w2, w3, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s466ok : natOptimized 6 s466.1 s466.2 = false := by
  decide +kernel
def s467 : Nat × List Nat := (0, [w16, w1, w4, w46, w2, w3, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s467ok : natOptimized 6 s467.1 s467.2 = false := by
  decide +kernel
def s468 : Nat × List Nat := (0, [w82, w1, w4, w46, w2, w3, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s468ok : natOptimized 6 s468.1 s468.2 = false := by
  decide +kernel
def s469 : Nat × List Nat := (1, [w37, w1, w46, w2, w3, w4])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s469ok : natOptimized 6 s469.1 s469.2 = false := by
  decide +kernel
def s470 : Nat × List Nat := (0, [w37, w1, w6, w46, w2, w3, w4])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s470ok : natOptimized 6 s470.1 s470.2 = false := by
  decide +kernel
def s471 : Nat × List Nat := (0, [w38, w1, w6, w46, w2, w3, w4])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s471ok : natOptimized 6 s471.1 s471.2 = false := by
  decide +kernel
def s472 : Nat × List Nat := (1, [w39, w1, w46, w2, w3, w4])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s472ok : natOptimized 6 s472.1 s472.2 = false := by
  decide +kernel
def s473 : Nat × List Nat := (0, [w39, w1, w6, w46, w2, w3, w4])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s473ok : natOptimized 6 s473.1 s473.2 = false := by
  decide +kernel
def s474 : Nat × List Nat := (0, [w40, w1, w6, w46, w2, w3, w4])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s474ok : natOptimized 6 s474.1 s474.2 = false := by
  decide +kernel
def s475 : Nat × List Nat := (0, [w101, w3, w4, w46, w2, w1, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s475ok : natOptimized 6 s475.1 s475.2 = false := by
  decide +kernel
def s476 : Nat × List Nat := (0, [w102, w3, w4, w46, w2, w1, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s476ok : natOptimized 6 s476.1 s476.2 = false := by
  decide +kernel
def s477 : Nat × List Nat := (0, [w103, w3, w4, w46, w2, w1, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s477ok : natOptimized 6 s477.1 s477.2 = false := by
  decide +kernel
def s478 : Nat × List Nat := (0, [w104, w3, w4, w46, w2, w1, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s478ok : natOptimized 6 s478.1 s478.2 = false := by
  decide +kernel
def s479 : Nat × List Nat := (0, [w57, w3, w6, w46, w2, w1, w4])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s479ok : natOptimized 6 s479.1 s479.2 = false := by
  decide +kernel
def s480 : Nat × List Nat := (0, [w58, w3, w6, w46, w2, w1, w4])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s480ok : natOptimized 6 s480.1 s480.2 = false := by
  decide +kernel
def s481 : Nat × List Nat := (0, [w59, w3, w6, w46, w2, w1, w4])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s481ok : natOptimized 6 s481.1 s481.2 = false := by
  decide +kernel
def s482 : Nat × List Nat := (0, [w60, w3, w6, w46, w2, w1, w4])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s482ok : natOptimized 6 s482.1 s482.2 = false := by
  decide +kernel
def s483 : Nat × List Nat := (0, [w105, w4, w6, w46, w2, w1, w3])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s483ok : natOptimized 6 s483.1 s483.2 = false := by
  decide +kernel
def s484 : Nat × List Nat := (0, [w106, w4, w6, w46, w2, w1, w3])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s484ok : natOptimized 6 s484.1 s484.2 = false := by
  decide +kernel
def s485 : Nat × List Nat := (0, [w107, w4, w6, w46, w2, w1, w3])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s485ok : natOptimized 6 s485.1 s485.2 = false := by
  decide +kernel
def s486 : Nat × List Nat := (0, [w108, w4, w6, w46, w2, w1, w3])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s486ok : natOptimized 6 s486.1 s486.2 = false := by
  decide +kernel
def s487 : Nat × List Nat := (2, [w46, w2, w1, w3, w4, w6])
theorem s487ok : natOptimized 7 s487.1 s487.2 = false := by
  apply step [s413, s414, s415, s416, s417, s418, s419, s420, s421, s422, s423, s424, s425, s426, s427, s428, s429, s430, s431, s432, s433, s434, s435, s436, s437, s438, s439, s440, s441, s442, s443, s444, s445, s446, s447, s448, s449, s450, s451, s452, s453, s454, s455, s456, s457, s458, s459, s460, s461, s462, s463, s464, s465, s466, s467, s468, s469, s470, s471, s472, s473, s474, s475, s476, s477, s478, s479, s480, s481, s482, s483, s484, s485, s486] (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨s413ok, s414ok, s415ok, s416ok, s417ok, s418ok, s419ok, s420ok, s421ok, s422ok, s423ok, s424ok, s425ok, s426ok, s427ok, s428ok, s429ok, s430ok, s431ok, s432ok, s433ok, s434ok, s435ok, s436ok, s437ok, s438ok, s439ok, s440ok, s441ok, s442ok, s443ok, s444ok, s445ok, s446ok, s447ok, s448ok, s449ok, s450ok, s451ok, s452ok, s453ok, s454ok, s455ok, s456ok, s457ok, s458ok, s459ok, s460ok, s461ok, s462ok, s463ok, s464ok, s465ok, s466ok, s467ok, s468ok, s469ok, s470ok, s471ok, s472ok, s473ok, s474ok, s475ok, s476ok, s477ok, s478ok, s479ok, s480ok, s481ok, s482ok, s483ok, s484ok, s485ok, s486ok, List.forall_mem_nil _⟩
def s488 : Nat × List Nat := (1, [w46, w2, w5, w1, w3, w4, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s488ok : natOptimized 7 s488.1 s488.2 = false := by
  decide +kernel
def s489 : Nat × List Nat := (1, [w47, w2, w5, w1, w3, w4, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s489ok : natOptimized 7 s489.1 s489.2 = false := by
  decide +kernel
def s490 : Nat × List Nat := (0, [w15, w48, w2, w1, w3, w4, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s490ok : natOptimized 6 s490.1 s490.2 = false := by
  decide +kernel
def s491 : Nat × List Nat := (1, [w46, w48, w1, w3, w4, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s491ok : natOptimized 6 s491.1 s491.2 = false := by
  decide +kernel
def s492 : Nat × List Nat := (0, [w46, w48, w2, w1, w3, w4, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s492ok : natOptimized 6 s492.1 s492.2 = false := by
  decide +kernel
def s493 : Nat × List Nat := (0, [w48, w48, w2, w1, w3, w4, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s493ok : natOptimized 6 s493.1 s493.2 = false := by
  decide +kernel
def s494 : Nat × List Nat := (1, [w2, w48, w1, w3, w4, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s494ok : natOptimized 6 s494.1 s494.2 = false := by
  decide +kernel
def s495 : Nat × List Nat := (0, [w2, w48, w2, w1, w3, w4, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s495ok : natOptimized 6 s495.1 s495.2 = false := by
  decide +kernel
def s496 : Nat × List Nat := (1, [w85, w1, w2, w3, w4, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s496ok : natOptimized 6 s496.1 s496.2 = false := by
  decide +kernel
def s497 : Nat × List Nat := (0, [w85, w48, w1, w2, w3, w4, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s497ok : natOptimized 6 s497.1 s497.2 = false := by
  decide +kernel
def w156 : Nat := 297693474547649472120725030225965597681
def s498 : Nat × List Nat := (0, [w156, w48, w1, w2, w3, w4, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s498ok : natOptimized 6 s498.1 s498.2 = false := by
  decide +kernel
def w157 : Nat := 39657185600864256
def s499 : Nat × List Nat := (0, [w157, w48, w1, w2, w3, w4, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s499ok : natOptimized 6 s499.1 s499.2 = false := by
  decide +kernel
def w158 : Nat := 297669377756072135545235103005185934321
def s500 : Nat × List Nat := (1, [w158, w1, w2, w3, w4, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s500ok : natOptimized 6 s500.1 s500.2 = false := by
  decide +kernel
def s501 : Nat × List Nat := (0, [w158, w48, w1, w2, w3, w4, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s501ok : natOptimized 6 s501.1 s501.2 = false := by
  decide +kernel
def w159 : Nat := 21419493546053310385130504891924480
def s502 : Nat × List Nat := (0, [w159, w48, w3, w2, w1, w4, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s502ok : natOptimized 6 s502.1 s502.2 = false := by
  decide +kernel
def w160 : Nat := 163738911513933762273760998220340260920
def s503 : Nat × List Nat := (1, [w160, w48, w2, w1, w4, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s503ok : natOptimized 6 s503.1 s503.2 = false := by
  decide +kernel
def s504 : Nat × List Nat := (0, [w160, w48, w3, w2, w1, w4, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s504ok : natOptimized 6 s504.1 s504.2 = false := by
  decide +kernel
def w161 : Nat := 2677298031283265104796715887738880
def s505 : Nat × List Nat := (0, [w161, w48, w3, w2, w1, w4, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s505ok : natOptimized 6 s505.1 s505.2 = false := by
  decide +kernel
def w162 : Nat := 163714814722356425698271070999560597560
def s506 : Nat × List Nat := (1, [w162, w48, w2, w1, w4, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s506ok : natOptimized 6 s506.1 s506.2 = false := by
  decide +kernel
def s507 : Nat × List Nat := (0, [w162, w48, w3, w2, w1, w4, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s507ok : natOptimized 6 s507.1 s507.2 = false := by
  decide +kernel
def w163 : Nat := 23365337295384080031916797984768000
def s508 : Nat × List Nat := (0, [w163, w48, w4, w2, w1, w3, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s508ok : natOptimized 6 s508.1 s508.2 = false := by
  decide +kernel
def w164 : Nat := 203951635152003358292644997067662032832
def s509 : Nat × List Nat := (0, [w164, w48, w4, w2, w1, w3, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s509ok : natOptimized 6 s509.1 s509.2 = false := by
  decide +kernel
def s510 : Nat × List Nat := (0, [w136, w48, w4, w2, w1, w3, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s510ok : natOptimized 6 s510.1 s510.2 = false := by
  decide +kernel
def w165 : Nat := 203927538360426021717155069846882369472
def s511 : Nat × List Nat := (0, [w165, w48, w4, w2, w1, w3, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s511ok : natOptimized 6 s511.1 s511.2 = false := by
  decide +kernel
def w166 : Nat := 24096790145359219537714514344542208
def s512 : Nat × List Nat := (0, [w166, w48, w6, w2, w1, w3, w4])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s512ok : natOptimized 6 s512.1 s512.2 = false := by
  decide +kernel
def w167 : Nat := 39959916619842840253011424224583729152
def s513 : Nat × List Nat := (0, [w167, w48, w6, w2, w1, w3, w4])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s513ok : natOptimized 6 s513.1 s513.2 = false := by
  decide +kernel
def w168 : Nat := 1431977355952212706435121152
def s514 : Nat × List Nat := (0, [w168, w48, w6, w2, w1, w3, w4])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s514ok : natOptimized 6 s514.1 s514.2 = false := by
  decide +kernel
def w169 : Nat := 39935819828265503677521497003804065792
def s515 : Nat × List Nat := (0, [w169, w48, w6, w2, w1, w3, w4])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s515ok : natOptimized 6 s515.1 s515.2 = false := by
  decide +kernel
def s516 : Nat × List Nat := (0, [w0, w2, w1, w48, w3, w4, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s516ok : natOptimized 6 s516.1 s516.2 = false := by
  decide +kernel
def s517 : Nat × List Nat := (0, [w7, w2, w1, w48, w3, w4, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s517ok : natOptimized 6 s517.1 s517.2 = false := by
  decide +kernel
def s518 : Nat × List Nat := (0, [w9, w2, w1, w48, w3, w4, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s518ok : natOptimized 6 s518.1 s518.2 = false := by
  decide +kernel
def s519 : Nat × List Nat := (0, [w8, w2, w1, w48, w3, w4, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s519ok : natOptimized 6 s519.1 s519.2 = false := by
  decide +kernel
def s520 : Nat × List Nat := (0, [w41, w2, w3, w48, w1, w4, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s520ok : natOptimized 6 s520.1 s520.2 = false := by
  decide +kernel
def s521 : Nat × List Nat := (0, [w42, w2, w3, w48, w1, w4, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s521ok : natOptimized 6 s521.1 s521.2 = false := by
  decide +kernel
def s522 : Nat × List Nat := (0, [w43, w2, w3, w48, w1, w4, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s522ok : natOptimized 6 s522.1 s522.2 = false := by
  decide +kernel
def s523 : Nat × List Nat := (0, [w44, w2, w3, w48, w1, w4, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s523ok : natOptimized 6 s523.1 s523.2 = false := by
  decide +kernel
def s524 : Nat × List Nat := (0, [w97, w2, w4, w48, w1, w3, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s524ok : natOptimized 6 s524.1 s524.2 = false := by
  decide +kernel
def s525 : Nat × List Nat := (1, [w98, w2, w48, w1, w3, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s525ok : natOptimized 6 s525.1 s525.2 = false := by
  decide +kernel
def s526 : Nat × List Nat := (0, [w98, w2, w4, w48, w1, w3, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s526ok : natOptimized 6 s526.1 s526.2 = false := by
  decide +kernel
def s527 : Nat × List Nat := (0, [w99, w2, w4, w48, w1, w3, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s527ok : natOptimized 6 s527.1 s527.2 = false := by
  decide +kernel
def s528 : Nat × List Nat := (1, [w100, w2, w48, w1, w3, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s528ok : natOptimized 6 s528.1 s528.2 = false := by
  decide +kernel
def s529 : Nat × List Nat := (0, [w100, w2, w4, w48, w1, w3, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s529ok : natOptimized 6 s529.1 s529.2 = false := by
  decide +kernel
def s530 : Nat × List Nat := (0, [w49, w2, w6, w48, w1, w3, w4])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s530ok : natOptimized 6 s530.1 s530.2 = false := by
  decide +kernel
def s531 : Nat × List Nat := (1, [w50, w2, w48, w1, w3, w4])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s531ok : natOptimized 6 s531.1 s531.2 = false := by
  decide +kernel
def s532 : Nat × List Nat := (0, [w50, w2, w6, w48, w1, w3, w4])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s532ok : natOptimized 6 s532.1 s532.2 = false := by
  decide +kernel
def s533 : Nat × List Nat := (0, [w51, w2, w6, w48, w1, w3, w4])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s533ok : natOptimized 6 s533.1 s533.2 = false := by
  decide +kernel
def s534 : Nat × List Nat := (1, [w52, w2, w48, w1, w3, w4])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s534ok : natOptimized 6 s534.1 s534.2 = false := by
  decide +kernel
def s535 : Nat × List Nat := (0, [w52, w2, w6, w48, w1, w3, w4])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s535ok : natOptimized 6 s535.1 s535.2 = false := by
  decide +kernel
def s536 : Nat × List Nat := (0, [w10, w1, w3, w48, w2, w4, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s536ok : natOptimized 6 s536.1 s536.2 = false := by
  decide +kernel
def s537 : Nat × List Nat := (0, [w11, w1, w3, w48, w2, w4, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s537ok : natOptimized 6 s537.1 s537.2 = false := by
  decide +kernel
def s538 : Nat × List Nat := (0, [w12, w1, w3, w48, w2, w4, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s538ok : natOptimized 6 s538.1 s538.2 = false := by
  decide +kernel
def s539 : Nat × List Nat := (0, [w13, w1, w3, w48, w2, w4, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s539ok : natOptimized 6 s539.1 s539.2 = false := by
  decide +kernel
def s540 : Nat × List Nat := (1, [w14, w1, w48, w2, w3, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s540ok : natOptimized 6 s540.1 s540.2 = false := by
  decide +kernel
def s541 : Nat × List Nat := (0, [w14, w1, w4, w48, w2, w3, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s541ok : natOptimized 6 s541.1 s541.2 = false := by
  decide +kernel
def s542 : Nat × List Nat := (0, [w65, w1, w4, w48, w2, w3, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s542ok : natOptimized 6 s542.1 s542.2 = false := by
  decide +kernel
def s543 : Nat × List Nat := (1, [w16, w1, w48, w2, w3, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s543ok : natOptimized 6 s543.1 s543.2 = false := by
  decide +kernel
def s544 : Nat × List Nat := (0, [w16, w1, w4, w48, w2, w3, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s544ok : natOptimized 6 s544.1 s544.2 = false := by
  decide +kernel
def s545 : Nat × List Nat := (0, [w82, w1, w4, w48, w2, w3, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s545ok : natOptimized 6 s545.1 s545.2 = false := by
  decide +kernel
def s546 : Nat × List Nat := (1, [w37, w1, w48, w2, w3, w4])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s546ok : natOptimized 6 s546.1 s546.2 = false := by
  decide +kernel
def s547 : Nat × List Nat := (0, [w37, w1, w6, w48, w2, w3, w4])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s547ok : natOptimized 6 s547.1 s547.2 = false := by
  decide +kernel
def s548 : Nat × List Nat := (0, [w38, w1, w6, w48, w2, w3, w4])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s548ok : natOptimized 6 s548.1 s548.2 = false := by
  decide +kernel
def s549 : Nat × List Nat := (1, [w39, w1, w48, w2, w3, w4])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s549ok : natOptimized 6 s549.1 s549.2 = false := by
  decide +kernel
def s550 : Nat × List Nat := (0, [w39, w1, w6, w48, w2, w3, w4])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s550ok : natOptimized 6 s550.1 s550.2 = false := by
  decide +kernel
def s551 : Nat × List Nat := (0, [w40, w1, w6, w48, w2, w3, w4])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s551ok : natOptimized 6 s551.1 s551.2 = false := by
  decide +kernel
def s552 : Nat × List Nat := (0, [w101, w3, w4, w48, w2, w1, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s552ok : natOptimized 6 s552.1 s552.2 = false := by
  decide +kernel
def s553 : Nat × List Nat := (0, [w102, w3, w4, w48, w2, w1, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s553ok : natOptimized 6 s553.1 s553.2 = false := by
  decide +kernel
def s554 : Nat × List Nat := (0, [w103, w3, w4, w48, w2, w1, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s554ok : natOptimized 6 s554.1 s554.2 = false := by
  decide +kernel
def s555 : Nat × List Nat := (0, [w104, w3, w4, w48, w2, w1, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s555ok : natOptimized 6 s555.1 s555.2 = false := by
  decide +kernel
def s556 : Nat × List Nat := (0, [w57, w3, w6, w48, w2, w1, w4])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s556ok : natOptimized 6 s556.1 s556.2 = false := by
  decide +kernel
def s557 : Nat × List Nat := (0, [w58, w3, w6, w48, w2, w1, w4])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s557ok : natOptimized 6 s557.1 s557.2 = false := by
  decide +kernel
def s558 : Nat × List Nat := (0, [w59, w3, w6, w48, w2, w1, w4])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s558ok : natOptimized 6 s558.1 s558.2 = false := by
  decide +kernel
def s559 : Nat × List Nat := (0, [w60, w3, w6, w48, w2, w1, w4])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s559ok : natOptimized 6 s559.1 s559.2 = false := by
  decide +kernel
def s560 : Nat × List Nat := (0, [w105, w4, w6, w48, w2, w1, w3])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s560ok : natOptimized 6 s560.1 s560.2 = false := by
  decide +kernel
def s561 : Nat × List Nat := (0, [w106, w4, w6, w48, w2, w1, w3])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s561ok : natOptimized 6 s561.1 s561.2 = false := by
  decide +kernel
def s562 : Nat × List Nat := (0, [w107, w4, w6, w48, w2, w1, w3])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s562ok : natOptimized 6 s562.1 s562.2 = false := by
  decide +kernel
def s563 : Nat × List Nat := (0, [w108, w4, w6, w48, w2, w1, w3])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s563ok : natOptimized 6 s563.1 s563.2 = false := by
  decide +kernel
def s564 : Nat × List Nat := (2, [w48, w2, w1, w3, w4, w6])
theorem s564ok : natOptimized 7 s564.1 s564.2 = false := by
  apply step [s490, s491, s415, s492, s418, s493, s494, s495, s496, s497, s498, s499, s500, s501, s502, s503, s504, s505, s506, s507, s508, s509, s510, s511, s512, s513, s514, s515, s516, s517, s518, s519, s520, s521, s522, s523, s524, s525, s526, s527, s528, s529, s530, s531, s532, s533, s534, s535, s536, s537, s538, s539, s540, s541, s542, s543, s544, s545, s546, s547, s548, s549, s550, s551, s552, s553, s554, s555, s556, s557, s558, s559, s560, s561, s562, s563] (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨s490ok, s491ok, s415ok, s492ok, s418ok, s493ok, s494ok, s495ok, s496ok, s497ok, s498ok, s499ok, s500ok, s501ok, s502ok, s503ok, s504ok, s505ok, s506ok, s507ok, s508ok, s509ok, s510ok, s511ok, s512ok, s513ok, s514ok, s515ok, s516ok, s517ok, s518ok, s519ok, s520ok, s521ok, s522ok, s523ok, s524ok, s525ok, s526ok, s527ok, s528ok, s529ok, s530ok, s531ok, s532ok, s533ok, s534ok, s535ok, s536ok, s537ok, s538ok, s539ok, s540ok, s541ok, s542ok, s543ok, s544ok, s545ok, s546ok, s547ok, s548ok, s549ok, s550ok, s551ok, s552ok, s553ok, s554ok, s555ok, s556ok, s557ok, s558ok, s559ok, s560ok, s561ok, s562ok, s563ok, List.forall_mem_nil _⟩
def s565 : Nat × List Nat := (1, [w48, w2, w5, w1, w3, w4, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s565ok : natOptimized 7 s565.1 s565.2 = false := by
  decide +kernel
def s566 : Nat × List Nat := (1, [w49, w2, w6, w1, w3, w4, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s566ok : natOptimized 7 s566.1 s566.2 = false := by
  decide +kernel
def s567 : Nat × List Nat := (1, [w2, w50, w1, w3, w4, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s567ok : natOptimized 6 s567.1 s567.2 = false := by
  decide +kernel
def s568 : Nat × List Nat := (0, [w2, w50, w2, w1, w3, w4, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s568ok : natOptimized 6 s568.1 s568.2 = false := by
  decide +kernel
def s569 : Nat × List Nat := (1, [w50, w2, w1, w3, w4, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s569ok : natOptimized 6 s569.1 s569.2 = false := by
  decide +kernel
def s570 : Nat × List Nat := (0, [w50, w50, w2, w1, w3, w4, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s570ok : natOptimized 6 s570.1 s570.2 = false := by
  decide +kernel
def s571 : Nat × List Nat := (1, [w52, w50, w1, w3, w4, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s571ok : natOptimized 6 s571.1 s571.2 = false := by
  decide +kernel
def s572 : Nat × List Nat := (1, [w52, w2, w1, w3, w4, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s572ok : natOptimized 6 s572.1 s572.2 = false := by
  decide +kernel
def s573 : Nat × List Nat := (0, [w52, w50, w2, w1, w3, w4, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s573ok : natOptimized 6 s573.1 s573.2 = false := by
  decide +kernel
def s574 : Nat × List Nat := (0, [w15, w50, w2, w1, w3, w4, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s574ok : natOptimized 6 s574.1 s574.2 = false := by
  decide +kernel
def w170 : Nat := 297693474546217416241582346168770232320
def s575 : Nat × List Nat := (1, [w170, w1, w2, w3, w4, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s575ok : natOptimized 6 s575.1 s575.2 = false := by
  decide +kernel
def s576 : Nat × List Nat := (0, [w170, w50, w1, w2, w3, w4, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s576ok : natOptimized 6 s576.1 s576.2 = false := by
  decide +kernel
def w171 : Nat := 340282366920938463461010217627188449271
def s577 : Nat × List Nat := (0, [w171, w50, w1, w2, w3, w4, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s577ok : natOptimized 6 s577.1 s577.2 = false := by
  decide +kernel
def w172 : Nat := 42588892373288991340324844586823715846
def s578 : Nat × List Nat := (0, [w172, w50, w1, w2, w3, w4, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s578ok : natOptimized 6 s578.1 s578.2 = false := by
  decide +kernel
def w173 : Nat := 1432055879103026871594501105
def s579 : Nat × List Nat := (1, [w173, w1, w2, w3, w4, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s579ok : natOptimized 6 s579.1 s579.2 = false := by
  decide +kernel
def s580 : Nat × List Nat := (0, [w173, w50, w1, w2, w3, w4, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s580ok : natOptimized 6 s580.1 s580.2 = false := by
  decide +kernel
def w174 : Nat := 163736234214625774833575195406533394432
def s581 : Nat × List Nat := (0, [w174, w50, w3, w2, w1, w4, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s581ok : natOptimized 6 s581.1 s581.2 = false := by
  decide +kernel
def w175 : Nat := 340282366920783111756988196853513075774
def s582 : Nat × List Nat := (0, [w175, w50, w3, w2, w1, w4, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s582ok : natOptimized 6 s582.1 s582.2 = false := by
  decide +kernel
def w176 : Nat := 176546132704880632748331995349060553734
def s583 : Nat × List Nat := (0, [w176, w50, w3, w2, w1, w4, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s583ok : natOptimized 6 s583.1 s583.2 = false := by
  decide +kernel
def w177 : Nat := 1276704175081006097919127608
def s584 : Nat × List Nat := (0, [w177, w50, w3, w2, w1, w4, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s584ok : natOptimized 6 s584.1 s584.2 = false := by
  decide +kernel
def w178 : Nat := 203950903696289349932126183411211570176
def s585 : Nat × List Nat := (0, [w178, w50, w4, w2, w1, w3, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s585ok : natOptimized 6 s585.1 s585.2 = false := by
  decide +kernel
def s586 : Nat × List Nat := (0, [w138, w50, w4, w2, w1, w3, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s586ok : natOptimized 6 s586.1 s586.2 = false := by
  decide +kernel
def w179 : Nat := 136331463223217057649781007344382377990
def s587 : Nat × List Nat := (0, [w179, w50, w4, w2, w1, w3, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s587ok : natOptimized 6 s587.1 s587.2 = false := by
  decide +kernel
def w180 : Nat := 1432055865060803233655567296
def s588 : Nat × List Nat := (0, [w180, w50, w4, w2, w1, w3, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s588ok : natOptimized 6 s588.1 s588.2 = false := by
  decide +kernel
def w181 : Nat := 26002942828881128307305025613920075776
def s589 : Nat × List Nat := (0, [w181, w50, w5, w2, w1, w3, w4])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s589ok : natOptimized 6 s589.1 s589.2 = false := by
  decide +kernel
def s590 : Nat × List Nat := (0, [w153, w50, w5, w2, w1, w3, w4])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s590ok : natOptimized 6 s590.1 s590.2 = false := by
  decide +kernel
def w182 : Nat := 314279424090625279274602165141673872390
def s591 : Nat × List Nat := (0, [w182, w50, w5, w2, w1, w3, w4])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s591ok : natOptimized 6 s591.1 s591.2 = false := by
  decide +kernel
def s592 : Nat × List Nat := (0, [w168, w50, w5, w2, w1, w3, w4])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s592ok : natOptimized 6 s592.1 s592.2 = false := by
  decide +kernel
def s593 : Nat × List Nat := (0, [w0, w2, w1, w50, w3, w4, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s593ok : natOptimized 6 s593.1 s593.2 = false := by
  decide +kernel
def s594 : Nat × List Nat := (0, [w7, w2, w1, w50, w3, w4, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s594ok : natOptimized 6 s594.1 s594.2 = false := by
  decide +kernel
def s595 : Nat × List Nat := (0, [w9, w2, w1, w50, w3, w4, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s595ok : natOptimized 6 s595.1 s595.2 = false := by
  decide +kernel
def s596 : Nat × List Nat := (0, [w8, w2, w1, w50, w3, w4, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s596ok : natOptimized 6 s596.1 s596.2 = false := by
  decide +kernel
def s597 : Nat × List Nat := (0, [w41, w2, w3, w50, w1, w4, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s597ok : natOptimized 6 s597.1 s597.2 = false := by
  decide +kernel
def s598 : Nat × List Nat := (0, [w42, w2, w3, w50, w1, w4, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s598ok : natOptimized 6 s598.1 s598.2 = false := by
  decide +kernel
def s599 : Nat × List Nat := (0, [w43, w2, w3, w50, w1, w4, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s599ok : natOptimized 6 s599.1 s599.2 = false := by
  decide +kernel
def s600 : Nat × List Nat := (0, [w44, w2, w3, w50, w1, w4, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s600ok : natOptimized 6 s600.1 s600.2 = false := by
  decide +kernel
def s601 : Nat × List Nat := (0, [w97, w2, w4, w50, w1, w3, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s601ok : natOptimized 6 s601.1 s601.2 = false := by
  decide +kernel
def s602 : Nat × List Nat := (1, [w98, w2, w50, w1, w3, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s602ok : natOptimized 6 s602.1 s602.2 = false := by
  decide +kernel
def s603 : Nat × List Nat := (0, [w98, w2, w4, w50, w1, w3, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s603ok : natOptimized 6 s603.1 s603.2 = false := by
  decide +kernel
def s604 : Nat × List Nat := (0, [w99, w2, w4, w50, w1, w3, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s604ok : natOptimized 6 s604.1 s604.2 = false := by
  decide +kernel
def s605 : Nat × List Nat := (1, [w100, w2, w50, w1, w3, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s605ok : natOptimized 6 s605.1 s605.2 = false := by
  decide +kernel
def s606 : Nat × List Nat := (0, [w100, w2, w4, w50, w1, w3, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s606ok : natOptimized 6 s606.1 s606.2 = false := by
  decide +kernel
def s607 : Nat × List Nat := (0, [w45, w2, w5, w50, w1, w3, w4])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s607ok : natOptimized 6 s607.1 s607.2 = false := by
  decide +kernel
def s608 : Nat × List Nat := (1, [w46, w2, w50, w1, w3, w4])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s608ok : natOptimized 6 s608.1 s608.2 = false := by
  decide +kernel
def s609 : Nat × List Nat := (0, [w46, w2, w5, w50, w1, w3, w4])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s609ok : natOptimized 6 s609.1 s609.2 = false := by
  decide +kernel
def s610 : Nat × List Nat := (0, [w47, w2, w5, w50, w1, w3, w4])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s610ok : natOptimized 6 s610.1 s610.2 = false := by
  decide +kernel
def s611 : Nat × List Nat := (1, [w48, w2, w50, w1, w3, w4])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s611ok : natOptimized 6 s611.1 s611.2 = false := by
  decide +kernel
def s612 : Nat × List Nat := (0, [w48, w2, w5, w50, w1, w3, w4])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s612ok : natOptimized 6 s612.1 s612.2 = false := by
  decide +kernel
def s613 : Nat × List Nat := (0, [w10, w1, w3, w50, w2, w4, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s613ok : natOptimized 6 s613.1 s613.2 = false := by
  decide +kernel
def s614 : Nat × List Nat := (0, [w11, w1, w3, w50, w2, w4, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s614ok : natOptimized 6 s614.1 s614.2 = false := by
  decide +kernel
def s615 : Nat × List Nat := (0, [w12, w1, w3, w50, w2, w4, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s615ok : natOptimized 6 s615.1 s615.2 = false := by
  decide +kernel
def s616 : Nat × List Nat := (0, [w13, w1, w3, w50, w2, w4, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s616ok : natOptimized 6 s616.1 s616.2 = false := by
  decide +kernel
def s617 : Nat × List Nat := (1, [w14, w1, w50, w2, w3, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s617ok : natOptimized 6 s617.1 s617.2 = false := by
  decide +kernel
def s618 : Nat × List Nat := (0, [w14, w1, w4, w50, w2, w3, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s618ok : natOptimized 6 s618.1 s618.2 = false := by
  decide +kernel
def s619 : Nat × List Nat := (0, [w65, w1, w4, w50, w2, w3, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s619ok : natOptimized 6 s619.1 s619.2 = false := by
  decide +kernel
def s620 : Nat × List Nat := (1, [w16, w1, w50, w2, w3, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s620ok : natOptimized 6 s620.1 s620.2 = false := by
  decide +kernel
def s621 : Nat × List Nat := (0, [w16, w1, w4, w50, w2, w3, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s621ok : natOptimized 6 s621.1 s621.2 = false := by
  decide +kernel
def s622 : Nat × List Nat := (0, [w82, w1, w4, w50, w2, w3, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s622ok : natOptimized 6 s622.1 s622.2 = false := by
  decide +kernel
def s623 : Nat × List Nat := (1, [w33, w1, w50, w2, w3, w4])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s623ok : natOptimized 6 s623.1 s623.2 = false := by
  decide +kernel
def s624 : Nat × List Nat := (0, [w33, w1, w5, w50, w2, w3, w4])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s624ok : natOptimized 6 s624.1 s624.2 = false := by
  decide +kernel
def s625 : Nat × List Nat := (0, [w34, w1, w5, w50, w2, w3, w4])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s625ok : natOptimized 6 s625.1 s625.2 = false := by
  decide +kernel
def s626 : Nat × List Nat := (1, [w35, w1, w50, w2, w3, w4])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s626ok : natOptimized 6 s626.1 s626.2 = false := by
  decide +kernel
def s627 : Nat × List Nat := (0, [w35, w1, w5, w50, w2, w3, w4])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s627ok : natOptimized 6 s627.1 s627.2 = false := by
  decide +kernel
def s628 : Nat × List Nat := (0, [w36, w1, w5, w50, w2, w3, w4])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s628ok : natOptimized 6 s628.1 s628.2 = false := by
  decide +kernel
def s629 : Nat × List Nat := (0, [w101, w3, w4, w50, w2, w1, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s629ok : natOptimized 6 s629.1 s629.2 = false := by
  decide +kernel
def s630 : Nat × List Nat := (0, [w102, w3, w4, w50, w2, w1, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s630ok : natOptimized 6 s630.1 s630.2 = false := by
  decide +kernel
def s631 : Nat × List Nat := (0, [w103, w3, w4, w50, w2, w1, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s631ok : natOptimized 6 s631.1 s631.2 = false := by
  decide +kernel
def s632 : Nat × List Nat := (0, [w104, w3, w4, w50, w2, w1, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s632ok : natOptimized 6 s632.1 s632.2 = false := by
  decide +kernel
def s633 : Nat × List Nat := (0, [w53, w3, w5, w50, w2, w1, w4])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s633ok : natOptimized 6 s633.1 s633.2 = false := by
  decide +kernel
def s634 : Nat × List Nat := (0, [w54, w3, w5, w50, w2, w1, w4])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s634ok : natOptimized 6 s634.1 s634.2 = false := by
  decide +kernel
def s635 : Nat × List Nat := (0, [w55, w3, w5, w50, w2, w1, w4])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s635ok : natOptimized 6 s635.1 s635.2 = false := by
  decide +kernel
def s636 : Nat × List Nat := (0, [w56, w3, w5, w50, w2, w1, w4])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s636ok : natOptimized 6 s636.1 s636.2 = false := by
  decide +kernel
def s637 : Nat × List Nat := (0, [w122, w4, w5, w50, w2, w1, w3])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s637ok : natOptimized 6 s637.1 s637.2 = false := by
  decide +kernel
def s638 : Nat × List Nat := (0, [w123, w4, w5, w50, w2, w1, w3])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s638ok : natOptimized 6 s638.1 s638.2 = false := by
  decide +kernel
def s639 : Nat × List Nat := (0, [w124, w4, w5, w50, w2, w1, w3])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s639ok : natOptimized 6 s639.1 s639.2 = false := by
  decide +kernel
def s640 : Nat × List Nat := (0, [w125, w4, w5, w50, w2, w1, w3])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s640ok : natOptimized 6 s640.1 s640.2 = false := by
  decide +kernel
def s641 : Nat × List Nat := (2, [w50, w2, w1, w3, w4, w5])
theorem s641ok : natOptimized 7 s641.1 s641.2 = false := by
  apply step [s567, s568, s569, s570, s571, s572, s573, s574, s575, s576, s577, s578, s579, s580, s581, s582, s583, s584, s585, s586, s587, s588, s589, s590, s591, s592, s593, s594, s595, s596, s597, s598, s599, s600, s601, s602, s603, s604, s605, s606, s607, s608, s609, s610, s611, s612, s613, s614, s615, s616, s617, s618, s619, s620, s621, s622, s623, s624, s625, s626, s627, s628, s629, s630, s631, s632, s633, s634, s635, s636, s637, s638, s639, s640] (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨s567ok, s568ok, s569ok, s570ok, s571ok, s572ok, s573ok, s574ok, s575ok, s576ok, s577ok, s578ok, s579ok, s580ok, s581ok, s582ok, s583ok, s584ok, s585ok, s586ok, s587ok, s588ok, s589ok, s590ok, s591ok, s592ok, s593ok, s594ok, s595ok, s596ok, s597ok, s598ok, s599ok, s600ok, s601ok, s602ok, s603ok, s604ok, s605ok, s606ok, s607ok, s608ok, s609ok, s610ok, s611ok, s612ok, s613ok, s614ok, s615ok, s616ok, s617ok, s618ok, s619ok, s620ok, s621ok, s622ok, s623ok, s624ok, s625ok, s626ok, s627ok, s628ok, s629ok, s630ok, s631ok, s632ok, s633ok, s634ok, s635ok, s636ok, s637ok, s638ok, s639ok, s640ok, List.forall_mem_nil _⟩
def s642 : Nat × List Nat := (1, [w50, w2, w6, w1, w3, w4, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s642ok : natOptimized 7 s642.1 s642.2 = false := by
  decide +kernel
def s643 : Nat × List Nat := (1, [w51, w2, w6, w1, w3, w4, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s643ok : natOptimized 7 s643.1 s643.2 = false := by
  decide +kernel
def s644 : Nat × List Nat := (0, [w15, w52, w2, w1, w3, w4, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s644ok : natOptimized 6 s644.1 s644.2 = false := by
  decide +kernel
def s645 : Nat × List Nat := (1, [w50, w52, w1, w3, w4, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s645ok : natOptimized 6 s645.1 s645.2 = false := by
  decide +kernel
def s646 : Nat × List Nat := (0, [w50, w52, w2, w1, w3, w4, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s646ok : natOptimized 6 s646.1 s646.2 = false := by
  decide +kernel
def s647 : Nat × List Nat := (0, [w52, w52, w2, w1, w3, w4, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s647ok : natOptimized 6 s647.1 s647.2 = false := by
  decide +kernel
def s648 : Nat × List Nat := (1, [w2, w52, w1, w3, w4, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s648ok : natOptimized 6 s648.1 s648.2 = false := by
  decide +kernel
def s649 : Nat × List Nat := (0, [w2, w52, w2, w1, w3, w4, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s649ok : natOptimized 6 s649.1 s649.2 = false := by
  decide +kernel
def s650 : Nat × List Nat := (1, [w111, w1, w2, w3, w4, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s650ok : natOptimized 6 s650.1 s650.2 = false := by
  decide +kernel
def s651 : Nat × List Nat := (0, [w111, w52, w1, w2, w3, w4, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s651ok : natOptimized 6 s651.1 s651.2 = false := by
  decide +kernel
def w183 : Nat := 297693474547649472120977235249451877361
def s652 : Nat × List Nat := (0, [w183, w52, w1, w2, w3, w4, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s652ok : natOptimized 6 s652.1 s652.2 = false := by
  decide +kernel
def w184 : Nat := 291862209087143936
def s653 : Nat × List Nat := (0, [w184, w52, w1, w2, w3, w4, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s653ok : natOptimized 6 s653.1 s653.2 = false := by
  decide +kernel
def w185 : Nat := 297669354296064478919314890412457575409
def s654 : Nat × List Nat := (1, [w185, w1, w2, w3, w4, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s654ok : natOptimized 6 s654.1 s654.2 = false := by
  decide +kernel
def s655 : Nat × List Nat := (0, [w185, w52, w1, w2, w3, w4, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s655ok : natOptimized 6 s655.1 s655.2 = false := by
  decide +kernel
def w186 : Nat := 21440408504331411017498189369442304
def s656 : Nat × List Nat := (0, [w186, w52, w3, w2, w1, w4, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s656ok : natOptimized 6 s656.1 s656.2 = false := by
  decide +kernel
def w187 : Nat := 163738914058983140799301048152077381688
def s657 : Nat × List Nat := (1, [w187, w52, w2, w1, w4, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s657ok : natOptimized 6 s657.1 s657.2 = false := by
  decide +kernel
def s658 : Nat × List Nat := (0, [w187, w52, w3, w2, w1, w4, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s658ok : natOptimized 6 s658.1 s658.2 = false := by
  decide +kernel
def w188 : Nat := 2679843080661790644846647624859648
def s659 : Nat × List Nat := (0, [w188, w52, w3, w2, w1, w4, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s659ok : natOptimized 6 s659.1 s659.2 = false := by
  decide +kernel
def w189 : Nat := 163714793807398147597638703315083079736
def s660 : Nat × List Nat := (1, [w189, w52, w2, w1, w4, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s660ok : natOptimized 6 s660.1 s660.2 = false := by
  decide +kernel
def s661 : Nat × List Nat := (0, [w189, w52, w3, w2, w1, w4, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s661ok : natOptimized 6 s661.1 s661.2 = false := by
  decide +kernel
def w190 : Nat := 23388797303040705591844734156931072
def s662 : Nat × List Nat := (0, [w190, w52, w4, w2, w1, w3, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s662ok : natOptimized 6 s662.1 s662.2 = false := by
  decide +kernel
def w191 : Nat := 203951635152003358293257486747704508352
def s663 : Nat × List Nat := (0, [w191, w52, w4, w2, w1, w3, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s663ok : natOptimized 6 s663.1 s663.2 = false := by
  decide +kernel
def s664 : Nat × List Nat := (0, [w140, w52, w4, w2, w1, w3, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s664ok : natOptimized 6 s664.1 s664.2 = false := by
  decide +kernel
def w192 : Nat := 203927514900418365091595141910710206400
def s665 : Nat × List Nat := (0, [w192, w52, w4, w2, w1, w3, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s665ok : natOptimized 6 s665.1 s665.2 = false := by
  decide +kernel
def s666 : Nat × List Nat := (0, [w166, w52, w5, w2, w1, w3, w4])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s666ok : natOptimized 6 s666.1 s666.2 = false := by
  decide +kernel
def w193 : Nat := 26002966291752739645381868643004956672
def s667 : Nat × List Nat := (0, [w193, w52, w5, w2, w1, w3, w4])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s667ok : natOptimized 6 s667.1 s667.2 = false := by
  decide +kernel
def s668 : Nat × List Nat := (0, [w155, w52, w5, w2, w1, w3, w4])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s668ok : natOptimized 6 s668.1 s668.2 = false := by
  decide +kernel
def w194 : Nat := 25978846040167746443719523806010654720
def s669 : Nat × List Nat := (0, [w194, w52, w5, w2, w1, w3, w4])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s669ok : natOptimized 6 s669.1 s669.2 = false := by
  decide +kernel
def s670 : Nat × List Nat := (0, [w0, w2, w1, w52, w3, w4, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s670ok : natOptimized 6 s670.1 s670.2 = false := by
  decide +kernel
def s671 : Nat × List Nat := (0, [w7, w2, w1, w52, w3, w4, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s671ok : natOptimized 6 s671.1 s671.2 = false := by
  decide +kernel
def s672 : Nat × List Nat := (0, [w9, w2, w1, w52, w3, w4, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s672ok : natOptimized 6 s672.1 s672.2 = false := by
  decide +kernel
def s673 : Nat × List Nat := (0, [w8, w2, w1, w52, w3, w4, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s673ok : natOptimized 6 s673.1 s673.2 = false := by
  decide +kernel
def s674 : Nat × List Nat := (0, [w41, w2, w3, w52, w1, w4, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s674ok : natOptimized 6 s674.1 s674.2 = false := by
  decide +kernel
def s675 : Nat × List Nat := (0, [w42, w2, w3, w52, w1, w4, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s675ok : natOptimized 6 s675.1 s675.2 = false := by
  decide +kernel
def s676 : Nat × List Nat := (0, [w43, w2, w3, w52, w1, w4, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s676ok : natOptimized 6 s676.1 s676.2 = false := by
  decide +kernel
def s677 : Nat × List Nat := (0, [w44, w2, w3, w52, w1, w4, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s677ok : natOptimized 6 s677.1 s677.2 = false := by
  decide +kernel
def s678 : Nat × List Nat := (0, [w97, w2, w4, w52, w1, w3, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s678ok : natOptimized 6 s678.1 s678.2 = false := by
  decide +kernel
def s679 : Nat × List Nat := (1, [w98, w2, w52, w1, w3, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s679ok : natOptimized 6 s679.1 s679.2 = false := by
  decide +kernel
def s680 : Nat × List Nat := (0, [w98, w2, w4, w52, w1, w3, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s680ok : natOptimized 6 s680.1 s680.2 = false := by
  decide +kernel
def s681 : Nat × List Nat := (0, [w99, w2, w4, w52, w1, w3, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s681ok : natOptimized 6 s681.1 s681.2 = false := by
  decide +kernel
def s682 : Nat × List Nat := (1, [w100, w2, w52, w1, w3, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s682ok : natOptimized 6 s682.1 s682.2 = false := by
  decide +kernel
def s683 : Nat × List Nat := (0, [w100, w2, w4, w52, w1, w3, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s683ok : natOptimized 6 s683.1 s683.2 = false := by
  decide +kernel
def s684 : Nat × List Nat := (0, [w45, w2, w5, w52, w1, w3, w4])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s684ok : natOptimized 6 s684.1 s684.2 = false := by
  decide +kernel
def s685 : Nat × List Nat := (1, [w46, w2, w52, w1, w3, w4])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s685ok : natOptimized 6 s685.1 s685.2 = false := by
  decide +kernel
def s686 : Nat × List Nat := (0, [w46, w2, w5, w52, w1, w3, w4])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s686ok : natOptimized 6 s686.1 s686.2 = false := by
  decide +kernel
def s687 : Nat × List Nat := (0, [w47, w2, w5, w52, w1, w3, w4])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s687ok : natOptimized 6 s687.1 s687.2 = false := by
  decide +kernel
def s688 : Nat × List Nat := (1, [w48, w2, w52, w1, w3, w4])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s688ok : natOptimized 6 s688.1 s688.2 = false := by
  decide +kernel
def s689 : Nat × List Nat := (0, [w48, w2, w5, w52, w1, w3, w4])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s689ok : natOptimized 6 s689.1 s689.2 = false := by
  decide +kernel
def s690 : Nat × List Nat := (0, [w10, w1, w3, w52, w2, w4, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s690ok : natOptimized 6 s690.1 s690.2 = false := by
  decide +kernel
def s691 : Nat × List Nat := (0, [w11, w1, w3, w52, w2, w4, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s691ok : natOptimized 6 s691.1 s691.2 = false := by
  decide +kernel
def s692 : Nat × List Nat := (0, [w12, w1, w3, w52, w2, w4, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s692ok : natOptimized 6 s692.1 s692.2 = false := by
  decide +kernel
def s693 : Nat × List Nat := (0, [w13, w1, w3, w52, w2, w4, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s693ok : natOptimized 6 s693.1 s693.2 = false := by
  decide +kernel
def s694 : Nat × List Nat := (1, [w14, w1, w52, w2, w3, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s694ok : natOptimized 6 s694.1 s694.2 = false := by
  decide +kernel
def s695 : Nat × List Nat := (0, [w14, w1, w4, w52, w2, w3, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s695ok : natOptimized 6 s695.1 s695.2 = false := by
  decide +kernel
def s696 : Nat × List Nat := (0, [w65, w1, w4, w52, w2, w3, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s696ok : natOptimized 6 s696.1 s696.2 = false := by
  decide +kernel
def s697 : Nat × List Nat := (1, [w16, w1, w52, w2, w3, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s697ok : natOptimized 6 s697.1 s697.2 = false := by
  decide +kernel
def s698 : Nat × List Nat := (0, [w16, w1, w4, w52, w2, w3, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s698ok : natOptimized 6 s698.1 s698.2 = false := by
  decide +kernel
def s699 : Nat × List Nat := (0, [w82, w1, w4, w52, w2, w3, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s699ok : natOptimized 6 s699.1 s699.2 = false := by
  decide +kernel
def s700 : Nat × List Nat := (1, [w33, w1, w52, w2, w3, w4])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s700ok : natOptimized 6 s700.1 s700.2 = false := by
  decide +kernel
def s701 : Nat × List Nat := (0, [w33, w1, w5, w52, w2, w3, w4])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s701ok : natOptimized 6 s701.1 s701.2 = false := by
  decide +kernel
def s702 : Nat × List Nat := (0, [w34, w1, w5, w52, w2, w3, w4])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s702ok : natOptimized 6 s702.1 s702.2 = false := by
  decide +kernel
def s703 : Nat × List Nat := (1, [w35, w1, w52, w2, w3, w4])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s703ok : natOptimized 6 s703.1 s703.2 = false := by
  decide +kernel
def s704 : Nat × List Nat := (0, [w35, w1, w5, w52, w2, w3, w4])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s704ok : natOptimized 6 s704.1 s704.2 = false := by
  decide +kernel
def s705 : Nat × List Nat := (0, [w36, w1, w5, w52, w2, w3, w4])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s705ok : natOptimized 6 s705.1 s705.2 = false := by
  decide +kernel
def s706 : Nat × List Nat := (0, [w101, w3, w4, w52, w2, w1, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s706ok : natOptimized 6 s706.1 s706.2 = false := by
  decide +kernel
def s707 : Nat × List Nat := (0, [w102, w3, w4, w52, w2, w1, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s707ok : natOptimized 6 s707.1 s707.2 = false := by
  decide +kernel
def s708 : Nat × List Nat := (0, [w103, w3, w4, w52, w2, w1, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s708ok : natOptimized 6 s708.1 s708.2 = false := by
  decide +kernel
def s709 : Nat × List Nat := (0, [w104, w3, w4, w52, w2, w1, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s709ok : natOptimized 6 s709.1 s709.2 = false := by
  decide +kernel
def s710 : Nat × List Nat := (0, [w53, w3, w5, w52, w2, w1, w4])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s710ok : natOptimized 6 s710.1 s710.2 = false := by
  decide +kernel
def s711 : Nat × List Nat := (0, [w54, w3, w5, w52, w2, w1, w4])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s711ok : natOptimized 6 s711.1 s711.2 = false := by
  decide +kernel
def s712 : Nat × List Nat := (0, [w55, w3, w5, w52, w2, w1, w4])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s712ok : natOptimized 6 s712.1 s712.2 = false := by
  decide +kernel
def s713 : Nat × List Nat := (0, [w56, w3, w5, w52, w2, w1, w4])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s713ok : natOptimized 6 s713.1 s713.2 = false := by
  decide +kernel
def s714 : Nat × List Nat := (0, [w122, w4, w5, w52, w2, w1, w3])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s714ok : natOptimized 6 s714.1 s714.2 = false := by
  decide +kernel
def s715 : Nat × List Nat := (0, [w123, w4, w5, w52, w2, w1, w3])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s715ok : natOptimized 6 s715.1 s715.2 = false := by
  decide +kernel
def s716 : Nat × List Nat := (0, [w124, w4, w5, w52, w2, w1, w3])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s716ok : natOptimized 6 s716.1 s716.2 = false := by
  decide +kernel
def s717 : Nat × List Nat := (0, [w125, w4, w5, w52, w2, w1, w3])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s717ok : natOptimized 6 s717.1 s717.2 = false := by
  decide +kernel
def s718 : Nat × List Nat := (2, [w52, w2, w1, w3, w4, w5])
theorem s718ok : natOptimized 7 s718.1 s718.2 = false := by
  apply step [s644, s645, s569, s646, s572, s647, s648, s649, s650, s651, s652, s653, s654, s655, s656, s657, s658, s659, s660, s661, s662, s663, s664, s665, s666, s667, s668, s669, s670, s671, s672, s673, s674, s675, s676, s677, s678, s679, s680, s681, s682, s683, s684, s685, s686, s687, s688, s689, s690, s691, s692, s693, s694, s695, s696, s697, s698, s699, s700, s701, s702, s703, s704, s705, s706, s707, s708, s709, s710, s711, s712, s713, s714, s715, s716, s717] (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨s644ok, s645ok, s569ok, s646ok, s572ok, s647ok, s648ok, s649ok, s650ok, s651ok, s652ok, s653ok, s654ok, s655ok, s656ok, s657ok, s658ok, s659ok, s660ok, s661ok, s662ok, s663ok, s664ok, s665ok, s666ok, s667ok, s668ok, s669ok, s670ok, s671ok, s672ok, s673ok, s674ok, s675ok, s676ok, s677ok, s678ok, s679ok, s680ok, s681ok, s682ok, s683ok, s684ok, s685ok, s686ok, s687ok, s688ok, s689ok, s690ok, s691ok, s692ok, s693ok, s694ok, s695ok, s696ok, s697ok, s698ok, s699ok, s700ok, s701ok, s702ok, s703ok, s704ok, s705ok, s706ok, s707ok, s708ok, s709ok, s710ok, s711ok, s712ok, s713ok, s714ok, s715ok, s716ok, s717ok, List.forall_mem_nil _⟩
def s719 : Nat × List Nat := (1, [w52, w2, w6, w1, w3, w4, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s719ok : natOptimized 7 s719.1 s719.2 = false := by
  decide +kernel
def s720 : Nat × List Nat := (1, [w101, w3, w4, w1, w2, w5, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s720ok : natOptimized 7 s720.1 s720.2 = false := by
  decide +kernel
def s721 : Nat × List Nat := (1, [w102, w3, w4, w1, w2, w5, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s721ok : natOptimized 7 s721.1 s721.2 = false := by
  decide +kernel
def s722 : Nat × List Nat := (1, [w103, w3, w4, w1, w2, w5, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s722ok : natOptimized 7 s722.1 s722.2 = false := by
  decide +kernel
def s723 : Nat × List Nat := (1, [w104, w3, w4, w1, w2, w5, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s723ok : natOptimized 7 s723.1 s723.2 = false := by
  decide +kernel
def s724 : Nat × List Nat := (1, [w53, w3, w5, w1, w2, w4, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s724ok : natOptimized 7 s724.1 s724.2 = false := by
  decide +kernel
def s725 : Nat × List Nat := (1, [w54, w3, w5, w1, w2, w4, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s725ok : natOptimized 7 s725.1 s725.2 = false := by
  decide +kernel
def s726 : Nat × List Nat := (1, [w55, w3, w5, w1, w2, w4, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s726ok : natOptimized 7 s726.1 s726.2 = false := by
  decide +kernel
def s727 : Nat × List Nat := (1, [w56, w3, w5, w1, w2, w4, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s727ok : natOptimized 7 s727.1 s727.2 = false := by
  decide +kernel
def s728 : Nat × List Nat := (1, [w57, w3, w6, w1, w2, w4, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s728ok : natOptimized 7 s728.1 s728.2 = false := by
  decide +kernel
def s729 : Nat × List Nat := (1, [w58, w3, w6, w1, w2, w4, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s729ok : natOptimized 7 s729.1 s729.2 = false := by
  decide +kernel
def s730 : Nat × List Nat := (1, [w59, w3, w6, w1, w2, w4, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s730ok : natOptimized 7 s730.1 s730.2 = false := by
  decide +kernel
def s731 : Nat × List Nat := (1, [w60, w3, w6, w1, w2, w4, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s731ok : natOptimized 7 s731.1 s731.2 = false := by
  decide +kernel
def s732 : Nat × List Nat := (1, [w122, w4, w5, w1, w2, w3, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s732ok : natOptimized 7 s732.1 s732.2 = false := by
  decide +kernel
def s733 : Nat × List Nat := (1, [w123, w4, w5, w1, w2, w3, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s733ok : natOptimized 7 s733.1 s733.2 = false := by
  decide +kernel
def s734 : Nat × List Nat := (1, [w124, w4, w5, w1, w2, w3, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s734ok : natOptimized 7 s734.1 s734.2 = false := by
  decide +kernel
def s735 : Nat × List Nat := (1, [w125, w4, w5, w1, w2, w3, w6])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s735ok : natOptimized 7 s735.1 s735.2 = false := by
  decide +kernel
def s736 : Nat × List Nat := (1, [w105, w4, w6, w1, w2, w3, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s736ok : natOptimized 7 s736.1 s736.2 = false := by
  decide +kernel
def s737 : Nat × List Nat := (1, [w106, w4, w6, w1, w2, w3, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s737ok : natOptimized 7 s737.1 s737.2 = false := by
  decide +kernel
def s738 : Nat × List Nat := (1, [w107, w4, w6, w1, w2, w3, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s738ok : natOptimized 7 s738.1 s738.2 = false := by
  decide +kernel
def s739 : Nat × List Nat := (1, [w108, w4, w6, w1, w2, w3, w5])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s739ok : natOptimized 7 s739.1 s739.2 = false := by
  decide +kernel
def s740 : Nat × List Nat := (1, [w61, w5, w6, w1, w2, w3, w4])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s740ok : natOptimized 7 s740.1 s740.2 = false := by
  decide +kernel
def s741 : Nat × List Nat := (1, [w62, w5, w6, w1, w2, w3, w4])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s741ok : natOptimized 7 s741.1 s741.2 = false := by
  decide +kernel
def s742 : Nat × List Nat := (1, [w63, w5, w6, w1, w2, w3, w4])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s742ok : natOptimized 7 s742.1 s742.2 = false := by
  decide +kernel
def s743 : Nat × List Nat := (1, [w64, w5, w6, w1, w2, w3, w4])
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem s743ok : natOptimized 7 s743.1 s743.2 = false := by
  decide +kernel
def s744 : Nat × List Nat := (3, [w1, w2, w3, w4, w5, w6])
theorem s744ok : natOptimized 8 s744.1 s744.2 = false := by
  apply step [s0, s1, s2, s3, s4, s5, s6, s7, s82, s83, s84, s159, s160, s161, s238, s239, s240, s241, s242, s243, s320, s321, s322, s323, s324, s325, s326, s327, s328, s329, s330, s407, s408, s409, s410, s411, s412, s487, s488, s489, s564, s565, s566, s641, s642, s643, s718, s719, s720, s721, s722, s723, s724, s725, s726, s727, s728, s729, s730, s731, s732, s733, s734, s735, s736, s737, s738, s739, s740, s741, s742, s743] (by decide +kernel)
  simp only [List.forall_mem_cons]
  exact ⟨s0ok, s1ok, s2ok, s3ok, s4ok, s5ok, s6ok, s7ok, s82ok, s83ok, s84ok, s159ok, s160ok, s161ok, s238ok, s239ok, s240ok, s241ok, s242ok, s243ok, s320ok, s321ok, s322ok, s323ok, s324ok, s325ok, s326ok, s327ok, s328ok, s329ok, s330ok, s407ok, s408ok, s409ok, s410ok, s411ok, s412ok, s487ok, s488ok, s489ok, s564ok, s565ok, s566ok, s641ok, s642ok, s643ok, s718ok, s719ok, s720ok, s721ok, s722ok, s723ok, s724ok, s725ok, s726ok, s727ok, s728ok, s729ok, s730ok, s731ok, s732ok, s733ok, s734ok, s735ok, s736ok, s737ok, s738ok, s739ok, s740ok, s741ok, s742ok, s743ok, List.forall_mem_nil _⟩

end Cert

theorem opt_reject : CoreSearch.natOptimized 8 3 rootN = false := Cert.s744ok

theorem root_required : ∀ ws ∈ rootN.sublists, CoreSearch.natCuts ws = 18446744073709551615 → ws = rootN := by decide +kernel

theorem reject : CoreSearch.replay 8 (roots.map BitVec.toNat) = false := by
  change CoreSearch.replay 8 rootN = false
  apply List.any_eq_false.mpr
  intro ws hws
  by_cases hc : CoreSearch.natCuts ws = 18446744073709551615
  · obtain rfl := root_required ws hws hc
    change ¬ ((_ && _) && CoreSearch.natOptimized 8 3 rootN) = true
    rw [opt_reject]
    simp
  · intro hit
    exact hc (beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hit).1).2)

def target : F := fun x => Nat.testBit (16927600298078816456 * 2 ^ 64 + 16918027949847398600) (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)

def witness : Circuit := ⟨[⟨.and, [1, 2]⟩, ⟨.or, [7, 0]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [9, 6]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [1, 11]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [5, 10]⟩, ⟨.and, [14, 13]⟩, ⟨.or, [12, 15]⟩, ⟨.and, [8, 16]⟩], 17⟩

theorem basis : Monotone2 witness := by simp [Monotone2, witness]
set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem correct : ∀ x : X, witness.eval (List.ofFn x) = target x := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
theorem lowerBound : Low 10 target := by
  apply one 5 true (good_at 13 3 0 (by decide +kernel))
  exact CoreSearch.lower (n := 8) columns roots (by decide +kernel) (by decide +kernel)
    (by unfold CoreSearch.Rep; decide +kernel) reject

end PEqualNP.Outside.L_meta_115117

open PEqualNP.Outside.L_meta_115117 PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

theorem PEqualNP.Outside.L_meta_115117 : (∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => Nat.testBit 312259110480709446909994799149569591496 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) = Nat.testBit 312259110480709446909994799149569591496 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)) := by
  intro s h
  by_cases enough : 11 ≤ s
  · exact ⟨witness, basis, enough, correct⟩
  obtain ⟨⟨gs,o⟩, fit, size, computes⟩ := h
  have hf : ∀ g ∈ gs, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2 := by
    intro g hg
    exact ⟨by simpa using (fit g hg).1, (fit g hg).2⟩
  change gs.length ≤ s at size
  exact ⟨⟨gs,o⟩, all_not_not lowerBound gs o hf (by omega) computes, size, computes⟩
