import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_107125__k10_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev X := Fin 7 → Bool
abbrev F := X → Bool

def target : F :=
  fun x : Fin 7 → Bool =>
    (338926825904885791021943437172242644992 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : Circuit :=
  ⟨[⟨.and, [2, 4]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [8, 5]⟩, ⟨.or, [0, 8]⟩, ⟨.and, [10, 6]⟩, ⟨.and, [6, 4]⟩, ⟨.and, [3, 12]⟩, ⟨.or, [7, 11]⟩, ⟨.or, [9, 13]⟩, ⟨.and, [15, 14]⟩], 16⟩

theorem witness_fan : FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by simp, by decide⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem witness_eval : ∀ x : Fin 7 → Bool, witness.eval (List.ofFn x) = target x := by
  decide +kernel

theorem upper : HasCircuitSize 7 target 10 :=
  ⟨witness, witness_fan, by decide, witness_eval⟩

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

abbrev Word := BitVec 128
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
abbrev V64 := BitVec 128

def bitAt (w : V64) (n : Nat) := w.getLsbD n
def mismatch (g : V64) (ws : List V64) (p q : Nat) :=
  (bitAt g p != bitAt g q) && ws.all (fun w => bitAt w p == bitAt w q)

theorem mismatch_sound {g : V64} {ws : List V64} {p q : Nat} (pp : p < 128) (qq : q < 128)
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
abbrev View := Word × Fin 128 × Word × List Word × Nat × (Nat → Nat)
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
  | 0 => mismatch g ws (val % 128) ((val/128)%128)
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
def wb0 : Array (BitVec 128) := #[0x60600000606000006060000060600000,0x60606060000000006060606000000000,0x60006000600060006000600060006000,0x40404040404040404040404040404040,0x60606060606060600000000000000000,0xf000f000f000f000000000000000000,0xff000000ff000000000000000000000,0xcc00cc00cc00cc00000000000000000,0xaa00aa00aa00aa00000000000000000,0xff00ff0000000000000000000000000,0x600000600000000060000060000000,0x600060600060000000000000000000,0x50500000505000005050000050500000,0x55000000550000005500000055000000,0x55550000555500000000000000000000,0x55550000000000005555000000000000,0x44440000444400004444000044440000,0xf000f00000000000f000f000,0xaa00aa0000000000aa00aa00,0xcc00cc0000000000cc00cc00,0x600060000000000060006000000000,0x60600000606000000000000000000000,0x2200220022002200000000000000000,0xff00ff000000000000000000,0x400040400040000040004040004000,0x1000100040004000000000000000000,0x60006000600060000000000000000000,0x1100110000000000000000000000000,0x6060000060600000000000000000,0xff00000000000000ff000000,0x55000000aa000000000000000000000,0x50005000a000a000000000000000000]
def wb1 : Array (BitVec 128) := #[0x5500550000000000000000000000000,0x3000300030003000000000000000000,0x44440000000000000000000000000000,0xffff0000ffff0000ffff0000ffff0000,0xffffffffffffffff0000000000000000,0x2200220000000000220022000000000,0x20002000200020000000000000000000,0x60606060000000000000000000000000,0x3c003c0000000000000000000000000,0x500000000000000050000000,0xff00ff00ff00ff00ff00ff00ff00ff00,0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x2200000022000000220000002200000,0xffffffff00000000ffffffff00000000,0x3c0000003c000000000000000000000,0xcccccccccccccccccccccccccccccccc,0x3300000033000000000000000000000,0x4400440088008800000000000000000,0x40400000000000000000000040400000,0x40404040000000000000000000000000,0x2800280028002800000000000000000,0x20000000200000002000000020000000,0x3300330000000000000000000000000,0x400040000000000040004000,0x60604040606040404040404040404040,0x606060600000000000000000,0x606000000000000060600000,0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x550000000000000000000000,0x440000000000000044000000,0x800080000000000040004000,0x20000020200000200000000000000000]
def wb2 : Array (BitVec 128) := #[0x20002000000000002000200000000000,0x200020020002000000000000000000,0x300000030000000000000000000000,0x800080000000000080008000,0xa000a000000000000000000,0x20000020000000002000002000000000,0x40400000101000000000000000000000,0x40004000200020000000000000000000,0xa000a0000000000000000000,0x40004000000000000000000040004000,0x200020000000000020002000000000,0x820000000000000082000000,0x500050000000000000000000,0x44000000000000000000000044000000,0x4040404000000000404040400000,0x200000200000000020000020000000,0x44000000110000000000000000000000,0xa00000000000000050000000,0x20400000204000000000000000000000,0x2100210000000000000000000000000,0xa00000000000000a0000000,0x80008000000000080008000,0x300030000000000000000000000000,0x200020200020000000000000000000,0x3000000030000000000000000000000,0x6060000000000000606000000000,0x40400000202000000000000000000000,0x20202020202020200000000000000000,0x600000000000000060000000,0x40404040404040400000000000000000,0x1100000044000000000000000000000,0x400040004000404000400040004000]
def wb3 : Array (BitVec 128) := #[0x600000006000006000000060000000,0x60604040606040400000000000000000,0x2100000021000000000000000000000,0x600060006000600000000000000000,0x600060000000000000000000,0x60606060404040406060606040404040,0x2000200020002000000000000000000,0x60000000600000006000000060000000,0x20402040000000000000000000000000,0x2000200020002000200020002000200,0x600060000000006000600000000000,0x820082000000000000000000,0x6000600000000000600060000000,0x6060606000000000000000000000,0xff0000000000000000000000000,0x6020600000000000000040000000,0x2300220020000000000000000000000,0x200020200020000020000020000000,0x5500000055000000000000000000000,0x600060600060000060006060006000,0x60606020600040000000000000000000,0x50500000505000000000000000000000,0xa000a0000000000a000a000,0x2200220020000000020000000000000,0x550000000000000055000000,0x60606060606060606060606060606060,0xaa000000000000000000000,0x55005500aa00aa00000000000000000,0xff00000000000000cc000000,0x40406060404060600000000000000000,0xf0000000f000000000000000000,0x600060006000606000600060006000]
def wb4 : Array (BitVec 128) := #[0x44400000000000000000000040000000,0x40404000200000000000000000000000,0x600040600040000040004040004000,0x820082000000000082008200,0x3300330033003300000000000000000,0x54500000540000005050000040000000,0x2200220022002200220022002200220,0x2100210021002100000000000000000,0x100000040004000000000000000000,0x2c00280020000000000000000000000,0x20002000200020002000200020002000,0x500050000000000050005000,0x6060606000000000606060600000,0x60606060000060600000000000000000,0x5050000050500000000000000000000,0x3c003c003c003c00000000000000000,0x600020000000006000000040000000,0x44440000000000000000000044440000,0x60600000000000006060000060600000,0x600020600040000060000040000000,0x20002000200000002000000000000000,0x200020200000000020000000000000,0x40404000000000000000000040000000,0x2000000020000000200000002000000,0x60600000404000006060000040400000,0x6060202060600000000000000000,0x60606060202000006060606020200000,0x60604040606040406060404060604040,0x606040400000000060604040,0x60004000600040006000400060004000,0x5500000000000000000000000000000,0x1000100020002000000000000000000]
def wb5 : Array (BitVec 128) := #[0x4000400080008000000000000000000,0xcc00cc000000000000000000,0xc0000000c000000000000000000000,0x200000002000000020000000200000,0x60606060404040400000000000000000,0x330033000000000000000000,0x300000003000000000000000000000,0x4040000040404040404040404040,0x4040000040400000000000000000,0x60000060000000000000000000,0x60000060000000,0x600000600000000000000000000000,0xff00aa00ff00aa00000000000000000,0x110000000000000000000000000,0x55555555555555550000000000000000,0x1100100000000000000000000000000,0x15150000151500000000000000000000,0xff000000000000000000000,0xff00ff00ff000000000000000000000,0xff00000000000000000000000000000,0xf0000000f0000000000000000000000,0xff00ff00f0000000000000000000000,0xff00aa0000000000000000000000000,0xfa00fa00fa00fa00000000000000000,0xf000f000000000000000000,0xcc00cc00,0x4040000040400004444000044440000,0x4040000040400000404000004040000,0x40400000404000004040000040400000,0x600060000000000060000000,0x60600000606060606060000060600000,0x60606060000060606060606000000000]
def wb6 : Array (BitVec 128) := #[0x6000000060006000600060006000,0x60606060606000006060606000000000,0x60606060606000006060606060600000,0x60606060606000000000000000000000,0x600000006000006060000060600000,0x60600060606000600000000000000000,0x60000000600000006000600060006000,0x606060006060600000000000000000,0x60602020606020206060000060600000,0x540000000000000040000000,0xff00ff0000000000cc00cc00,0xff00ff0000000000ff00ff00,0xa00080000000000040000000,0x6000000060000000600000006000,0x1100110044004400000000000000000,0x500040000000000040000000,0xf000f0000000000000000000000000,0x1100100044004000000000000000000,0x33333333333333330000000000000000,0x20000020200000202000002020000020,0x45004000a0008000000000000000000,0x20000020200000002000000000000000,0x60606020600040006060000040000000,0x505000000000000050500000,0xa0008000000000080000000,0x40404040000000000000000040404040,0x600060600060000060000060000000,0xa000a0000000000050005000,0x55550000555500005555000055550000,0x100000004000000000000000000000,0x300030030003000000000000000000,0x600060000000000060006000]
def wb7 : Array (BitVec 128) := #[0x600040000000000040000000,0x200020200020000020002020002000,0x6060000040400000606000004040,0x20200000202000002020000020200000,0xff00f000ff00f000000000000000000,0xaf00aa00af00aa00000000000000000,0xef00ea00e000c000000000000000000,0x60606000606060006060000060600000,0xff00ff00ff00ff00000000000000000,0xf0000000f000000000000000000000,0xfe00cc0000000000c0000000,0x44440000444400000000000000000000,0xffffffffffffffffffffffffffffffff,0x40400000404000006060000060600000,0x44400000100000000000000000000000,0x2100200020000000000000000000000,0x44440000111100000000000000000000,0x40404040202020200000000000000000,0x20402040204020400000000000000000,0x300020020000000000000000000000,0x600060600000000060006000000000,0x820080000000000080000000,0x3300000000000000ff000000,0x1100000000000000000000000000000,0x20402000200000000000000000000000,0x1000110040004000000000000000000,0xfefaeeaafe00cc00f0f00000c0000000]
def wordsGet (i : Nat) : Option (BitVec 128) :=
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
    wb7[(i-224)]?
def w (i : Nat) : BitVec 128 := (wordsGet i).getD 0
def lb0 : Array Nat := #[1,3,5,9,13,17,21,25,29,33,37,41,45,49,53,57,61,65,69,73,77,81,85,89,93,97,101,105,109,113,117,121]
def lb1 : Array Nat := #[125,129,133,137,141,145,149,153,157,161,165,169,173,177,181,185,189,193,197,201,205,209,213,217,221,225,229,233,237,241,245,249]
def lb2 : Array Nat := #[253,257,261,265,269,273,277,281,285,289,293,297,301,305,309,313,317,321,325,329,333,337,341,345,349,353,357,361,365,369,373,377]
def lb3 : Array Nat := #[381,385,389,393,397,401,405,409,413,417,421,425,429,433,437,441,445,449,453,457,461,465,469,473,477,481,485,489,493,497,501,505]
def lb4 : Array Nat := #[509,513,517,521,525,529,533,537,541,4098,4102,4106,4110,4114,4118,4122,4126,4130,4134,4138,4142,4146,4150,4154,4158,4162,4166,4170,4174,4178,4182,4186]
def lb5 : Array Nat := #[4190,4194,4198,4202,4206,4210,15384,15412,15416,15420,15448,15452,15456,15464,15468,15472,15476,15508,15512,15540,15544,15640,15700,15704,15932,15964,15972,15980,15988,15992,16056,26704]
def lb6 : Array Nat := #[26708,26712,26716,26736,26740,26768,26772,26776,26780,26800,26804,26816,26820,26824,26828,26944,26960,27072,27220,27224,27236,27252,27284,27288,27300,27316,27320,27344,27364,27476,27732,27736]
def lb7 : Array Nat := #[27740,27800,27832,27848,27856,27860,27928,28056,30832,30836,30944,30956,31348,31380,31412,31416,31472,31572,37920,37928,37932,37944,37992,38056,38152,38156,38168,38172,38176,38180,38224,38232]
def lb8 : Array Nat := #[38240,38288,38304,38444,38460,38508,38572,38684,38692,38696,38740,38744,38748,38800,38808,38816,39960,39988,39992,40088,40116,40120,40216,40240,40244,40276,40280,40344,40504,40508,40740,40756]
def lb9 : Array Nat := #[40760,45668,45676,45684,45844,45856,45860,45876,45892,45900,45904,45908,45916,45920,45984,46048,46184,46312,46408,46424,46428,46432,46436,46480,46488,46496,46952,47200,47216,47220,47408,47412]
def lb10 : Array Nat := #[47440,47448,47456,47468,47668,47728,47732,47796,47892,47924,47956,47960,47984,48436,48472,48536,49796,49924,50048,50828,51080,51860,51864,51876,51892,51940,51988,51992,51996,52004,52020,52052]
def lb11 : Array Nat := #[52056,52060,52108,52112,52120,53020,53028,53084,53144,54036,54052,54160,54176,54240,54664,54680,54688,54692,54752,55988,56116,56216,56240,56376,56504,56628,56728,56756,59728,59732,59736,59740]
def lb12 : Array Nat := #[59744,59792,59800,59808,59840,59852,59872,59988,60180,60244,60248,60312,60384,60504,60752,60756,60760,60764,60768,60824,60832,60872,60884,60896,61408,62432,62568,62696,62816,62920,62944,4329550]
def lb13 : Array Nat := #[4456554,5374026,5505130,6422602,7475278,7602282,7606382]
def labelsGet (i : Nat) : Option Nat :=
 if i<224 then
  if i<96 then
   if i<32 then
    lb0[(i-0)]?
   else
    if i<64 then
     lb1[(i-32)]?
    else
     lb2[(i-64)]?
  else
   if i<160 then
    if i<128 then
     lb3[(i-96)]?
    else
     lb4[(i-128)]?
   else
    if i<192 then
     lb5[(i-160)]?
    else
     lb6[(i-192)]?
 else
  if i<320 then
   if i<256 then
    lb7[(i-224)]?
   else
    if i<288 then
     lb8[(i-256)]?
    else
     lb9[(i-288)]?
  else
   if i<384 then
    if i<352 then
     lb10[(i-320)]?
    else
     lb11[(i-352)]?
   else
    if i<416 then
     lb12[(i-384)]?
    else
     lb13[(i-416)]?
def hints (enc i : Nat) : Nat := (labelsGet ((enc >>> (i * 9)) % 512)).getD 0
def vb0 : Array View := #[
⟨w 223,⟨13,by decide⟩,w 224,[w 55,w 92,w 100],3,hints 0x2c150b0892c150b0⟩,
⟨w 120,⟨24,by decide⟩,w 201,[w 61,w 41,w 60],3,hints 0x12bd5ab0982bd5ab0⟩,
⟨w 211,⟨5,by decide⟩,w 213,[w 53,w 69,w 63],3,hints 0x1bb5d8f0a33b5d8f0⟩,
⟨w 217,⟨6,by decide⟩,w 150,[w 73,w 50,w 51],3,hints 0x22a950b0bbaa950b0⟩,
⟨w 138,⟨13,by decide⟩,w 148,[w 53,w 64,w 38],3,hints 0x2bb9d8f0a33b9d8f0⟩,
⟨w 225,⟨13,by decide⟩,w 149,[w 79,w 74,w 87],3,hints 0x3359aadba3359aadb⟩,
⟨w 139,⟨12,by decide⟩,w 207,[w 55,w 41,w 76],3,hints 0x3abd50b0892bd50b0⟩,
⟨w 206,⟨70,by decide⟩,w 136,[w 25,w 94,w 27],3,hints 0x73f702fd813f672fd⟩,
⟨w 219,⟨12,by decide⟩,w 204,[w 62,w 81,w 72],3,hints 0x7abd50b08e2bd50b0⟩,
⟨w 118,⟨13,by decide⟩,w 216,[w 85,w 84,w 68],3,hints 0x82f170bd822f170bd⟩,
⟨w 145,⟨18,by decide⟩,w 128,[w 50,w 77,w 34],3,hints 0x8ab554b0c6ab554b0⟩,
⟨w 240,⟨80,by decide⟩,w 238,[w 70,w 80,w 34],3,hints 0x950a8143c750a8143⟩,
⟨w 242,⟨70,by decide⟩,w 248,[w 38,w 82,w 104],3,hints 0x9d2e934cba52e934c⟩,
⟨w 222,⟨72,by decide⟩,w 243,[w 65,w 66,w 86],3,hints 0xa4b64d2daecb64d2d⟩,
⟨w 241,⟨69,by decide⟩,w 129,[w 71,w 90,w 51],3,hints 0xad2a934cbcd2a934c⟩,
⟨w 131,⟨9,by decide⟩,w 245,[w 67,w 75,w 107],3,hints 0xb2e970bd8eae970bd⟩,
⟨w 135,⟨68,by decide⟩,w 239,[w 102,w 98,w 83],3,hints 0xbcaa4d2db54aa4d2d⟩,
⟨w 115,⟨13,by decide⟩,w 147,[w 24,w 10,w 20,w 11],5,hints 0x102c150b06aac150b0892c150b06aac150b0⟩,
⟨w 4,⟨69,by decide⟩,w 116,[w 93,w 26,w 21,w 39],4,hints 0x11c622d18a4c622d18b1c622d18a4c622d18⟩,
⟨w 132,⟨68,by decide⟩,w 112,[w 22,w 33,w 48,w 54],4,hints 0x134b6572d934b6572dad4b6572d934b6572d⟩,
⟨w 140,⟨21,by decide⟩,w 111,[w 78,w 108,w 89,w 109],4,hints 0x13ac154b05a2c154b0a32c154b05a2c154b0⟩,
⟨w 127,⟨13,by decide⟩,w 144,[w 95,w 96,w 106,w 99],4,hints 0x142c150b0762c150b05bac150b0762c150b0⟩,
⟨w 134,⟨5,by decide⟩,w 119,[w 105,w 44,w 37,w 22],4,hints 0x15b71acd869351b6db90b71acd869351b6db⟩,
⟨w 143,⟨70,by decide⟩,w 137,[w 52,w 33,w 46,w 40],4,hints 0x174b6592d934b6592db2cb6592d934b6592d⟩,
⟨w 123,⟨69,by decide⟩,w 212,[w 49,w 31,w 30,w 32],4,hints 0x19c220f09934220f09bec220f09934220f09⟩,
⟨w 121,⟨5,by decide⟩,w 214,[w 3,w 2,w 0,w 1,w 4],7,hints 0x312c154b0542c154b0692c154b0542c154b0892c154b0542c154b0692c154b0542c154b0⟩,
⟨w 220,⟨16,by decide⟩,w 133,[w 16,w 12,w 13,w 15,w 14],6,hints 0x35abd5aaf552bd5ab05fabd5aaf552bd5ab0982bd5aaf552bd5ab05fabd5aaf552bd5ab0⟩,
⟨w 203,⟨8,by decide⟩,w 234,[w 18,w 19,w 17,w 29,w 23],6,hints 0x394b55eb056ab95eb0542a55eb056ab95eb079bd15eb056ab95eb0542a55eb056ab95eb0⟩,
⟨w 232,⟨68,by decide⟩,w 230,[w 8,w 7,w 5,w 6,w 9],6,hints 0x42cb5f8fd7d3edf8fd934b5f8fd7d3edf8fdad4b5f8fd7d3edf8fd934b5f8fd7d3edf8fd⟩,
⟨w 236,⟨0,by decide⟩,w 250,[w 59,w 47,w 43,w 42,w 35,w 45,w 36],9,hints 0x444b55eb056ab95eb0552ad5eb056ab95eb0542a55eb056ab95eb0552ad5eb056ab95eb05fb015eb056ab95eb0552ad5eb056ab95eb0542a55eb056ab95eb0552ad5eb056ab95eb079bd15eb056ab95eb0552ad5eb056ab95eb0542a55eb056ab95eb0552ad5eb056ab95eb05fb015eb056ab95eb0552ad5eb056ab95eb0542a55eb056ab95eb0552ad5eb056ab95eb0⟩
]
def viewsGet (i : Nat) : Option View :=
 vb0[(i-0)]?
def nb0 : Array Node := #[
⟨0,3,[w 55,w 92,w 100],hints 0x5451951498944a9346a4aa224a8584496118a346231128c2c28cb08c2a15eb0a4ac160a8584629318⟩,
⟨1,3,[w 61,w 41,w 60],hints 0x56cf15b42984c2853ca12b660ad57cc15f359e4da6b309aabe78af9aab560afa12c15ead57cd68535⟩,
⟨2,3,[w 53,w 69,w 63],hints 0x76555d95aa351ab555ad3b28cec76d19db48aad329146a43b6aaeda43b1e0edad3c1daec76d22b548⟩,
⟨3,3,[w 73,w 50,w 51],hints 0x546355193bbddf278dc9aa2eea8555dd557ac6deef577bd2ab1aaabd2a160aac9ac154a8555eb277a⟩,
⟨4,3,[w 53,w 64,w 38],hints 0x765cdd974a351ae973ba3b28cec77519dd49b9d329346a4bbae6eea4bb1e0eeba3c1dcec77526e949⟩,
⟨5,3,[w 79,w 74,w 87],hints 0x6ad55ab5ea351abd55af3568cd56b519ad49aad329346a4b5aaad6a4b55b6d6af36dacd56b526bd49⟩,
⟨6,3,[w 55,w 41,w 76],hints 0x544f1513e8944a7d3c9f2a224a857c495f179e4622f128babe78af8baa160af9f2c15ea857c5e7d17⟩,
⟨7,1,[w 25,w 175],hints 0x8040201⟩,
⟨7,2,[w 25,w 209,w 27],hints 0x273859c821ff839cbfdfafd⟩,
⟨7,2,[w 221,w 25,w 27],hints 0x1fb7e9bbf70b39c0ce5fefd⟩,
⟨7,2,[w 25,w 247,w 27],hints 0x30b397ee1a6efd7ee0706fd⟩,
⟨7,1,[w 249,w 27],hints 0x8040201⟩,
⟨7,2,[w 173,w 25,w 27],hints 0x1fb85c33f67339c1bf418fd⟩,
⟨7,3,[w 25,w 94,w 27],hints 0x6dfb0b818140b037e9c82e05397ec09fb86bf5fb0d0280bf6fcfd7e829fb33c0cda66097fbf702fd⟩,
⟨8,3,[w 62,w 81,w 72],hints 0x5451551498e4729345a4aa238a857c715f1fa2c823f1c8fabe8aaf8faa160afa4ac15ea857c7e931f⟩,
⟨9,3,[w 85,w 84,w 68],hints 0x5c48d7126824124d23932e208b85e411790891c261104842f246bc842e17abc932f578b85e4224d08⟩,
⟨10,3,[w 50,w 77,w 34],hints 0x55669559dc6e373b9aceaab1aaa56e355b95cd65b2b8dcaab734adcaaa960adceac15aaa56e573b95⟩,
⟨11,3,[w 70,w 80,w 34],hints 0xa0672819dc763b3b9cced031d40a163a8595ce65b2b8ecad0b3942cad028742ced0e8540a16573b95⟩,
⟨12,3,[w 38,w 82,w 104],hints 0xa4e429393ba5d32790c9d26e949a5dd29775c85daeb74bad2f214bbad26994bc9d329749a5dd72775⟩,
⟨13,3,[w 65,w 66,w 86],hints 0x936024d81aed770380c0c9abb2696d765b63c058ec75db1cb7012db1c9a592dc0cb65b2696d8f0363⟩,
⟨14,3,[w 71,w 90,w 51],hints 0xa4e3e9393bcde7278fc9d26f349a55e6957ac7deef579bd52b1f4abd526994ac9d329549a55eb277a⟩,
⟨15,3,[w 67,w 75,w 107],hints 0x5c48571268ec764d21932e23ab85d475751e90c823d1d8f2ea42ba8f2e17aba932f574b85d47a4d1e⟩,
⟨16,3,[w 102,w 98,w 83],hints 0x935f24d81b55ab037cc0c9ad526955aa556bbe5b2d76ab5caaf92ab5c9a5b2ac0cb65526955af036b⟩,
⟨17,3,[w 10,w 130,w 20,w 11],hints 0x6ac4a26d55846230b058356c8b054449cea85436d64a8582bd60d7⟩,
⟨17,3,[w 24,w 10,w 244,w 11],hints 0x6ac4a26d55444a9ea85436d64a85846230b058356c8b057ac160d7⟩,
⟨17,4,[w 24,w 171,w 10,w 20,w 11],hints 0x35625136aaa224e75436d64a8a344912d50cb5692a85846230b058356c8b057ac160d75823830b0⟩,
⟨17,3,[w 113,w 10,w 20,w 11],hints 0x6ac5e26d557c5e92af57b9162af5846230b058591aab06bac160af⟩,
⟨17,3,[w 189,w 24,w 10,w 11],hints 0x6dd2692db5846230b0722c160db6ac4e8cd5542a1aadb5859160d5⟩,
⟨17,4,[w 24,w 10,w 20,w 11,w 218],hints 0x44a241c6ab5512d5a3579aaa85451a92e76ad79ab490dac1608e5846230b058356c8b08c2c16118⟩,
⟨17,4,[w 170,w 24,w 10,w 20,w 11],hints 0x35625136ad3293126ad79ab495846230b058356c8b08c2c16118a3449ab5e6ad7950a8584616118⟩,
⟨17,4,[w 169,w 24,w 10,w 20,w 11],hints 0x3568d5e6ad328ca85436d64a85846230b058356c8b057ac160d78944abcd5af35692a88c2c230b0⟩,
⟨17,5,[w 24,w 10,w 20,w 11],hints 0x44b56aad544d7a251244d7aab1344b5624d50faa28ca80f52625120ed268d490d2a224a844aa1aaa844b5abcdb44b59aab244aa2bca8472c224b0474628d18474622518472c28cb0472c236b047591aad5475923764472c1aab04746150af472c1acb0472c150b047461acd7⟩
]
def nb1 : Array Node := #[
⟨18,3,[w 26,w 21,w 97,w 39],hints 0x23163adc631563c5d8e93188b58ebd168c45e31648b52e3316⟩,
⟨18,3,[w 168,w 26,w 21,w 39],hints 0x29363b05262d63af45a2d4ca5c5a3163adc6317188bc62314b⟩,
⟨18,4,[w 93,w 26,w 21,w 39],hints 0xa4e269393b1d8f2789afd26c7498b5d22d7ab1d8ef574af45ac7168b5262d4ac9d3295498d45b27168c6423164b1d8ec990adc62c7188c64e3022a4d244393c5c629318b245a2f18a546231168c592954b⟩,
⟨19,3,[w 22,w 88,w 48,w 54],hints 0x30b5dafd7e575dc04ae4d2b96d8ec72db1cb65b6395cb65b63⟩,
⟨19,3,[w 166,w 22,w 48,w 54],hints 0x24d5dbe49a5b63b1cb6592d96d8e575dbe4af072bc64b6572d⟩,
⟨19,4,[w 22,w 33,w 48,w 54],hints 0x935f24d81ad56b037cafc9ab52695daa5786ad56b0d6aaecaeb52b12c9a4d2bc0cae572695893038396d6a5b63be58ec75ab1cb6f92db1c9a4d2dc0cb65b2696d8f0363b1cae572dc34b65b2b96d8f0d63⟩,
⟨20,4,[w 78,w 108,w 89,w 109],hints 0x5a555695fa351abf55a3ad28cb455519554aaad3295465baaaaaaa552d1557aafd7ef4b4592aabeaa585e16164a351ac978ab2c28cb0582d16164afd7ec8b459ac2beb0b22a95eb0a52c160aa58592954b⟩,
⟨21,4,[w 95,w 96,w 106,w 99],hints 0x76561d95a5badeb55878bb16eec542dd5193ac56326b75aaa2b0a8543b150eead3c1dcec5a2a2b4a8582dd6164ac562c8b75b2c2b0b0586416164763b2c990adac1d8b0b22a15eb0772c160a858591dcef⟩,
⟨22,3,[w 151,w 44,w 37,w 22],hints 0x1a5216eb49b15790b61b6db6c57db92b95b7256d26a3524cd8⟩,
⟨22,3,[w 163,w 44,w 37,w 22],hints 0x1a5216eb4a5b2d93565a55d69499b92b95b71a8d4694adb0d8⟩,
⟨22,4,[w 105,w 44,w 37,w 22],hints 0x69555a55a90c86b5556eb4a42d26b485ad26aac9a4d219335aaad693349b6d6ad36dacd26b49ab5266e485b92baacae572195b72aadc95daa56dc69349b96a6a4ada4d41549a4cdc6b359b9266c0a5acd8⟩,
⟨23,3,[w 52,w 88,w 46,w 40],hints 0x32d66b3d9e5966c94b24d2c96da2d12db44b65b68964b65b68⟩,
⟨23,3,[w 162,w 52,w 46,w 40],hints 0x24d66c849a5b68b44b6572d96da25966c84b3292ccc4b6592d⟩,
⟨23,4,[w 52,w 33,w 46,w 40],hints 0x936424d93b2d972790b3c9acb26965aa5997b2d972f6ab34b2cb2c16c9a4d2cc9cb25926960b3279496d965b68c85a2d165b44b7212db449a4d2dc9cb65b2696da32768b44b2592dcbcb65b2c96da32f68⟩,
⟨24,3,[w 160,w 31,w 30,w 32],hints 0x24d859749a597fcbcb25b2d9660e117087c221126b94221309⟩,
⟨24,3,[w 159,w 31,w 30,w 32],hints 0x24d859749a137186c26133a85426110fb84221182934225909⟩,
⟨24,3,[w 49,w 31,w 158,w 30],hints 0x30b2683cb6190783df70d078449b3d08845f6ff0884c26112c⟩,
⟨24,3,[w 122,w 49,w 31,w 30],hints 0x20f2b95c1e1185c14221309844b24d2695c1e5707bfc232308⟩,
⟨24,4,[w 49,w 31,w 30,w 32],hints 0x935f64d8119617037d97498632683cbe0f6fbedbedf2f8741efb0783c9a0f2bc0cb657268641f0307846461170bedc2e19187c22fb088464e119e9349b3d93c14224d081841e130895c261107840be572c⟩,
⟨25,5,[w 3,w 157,w 0,w 1,w 4],hints 0x69561a55e8944abd588ab4a24d25451951938944b2746a32a224a85434950d9af36db2d25a2a2bca8554495516ac45a2d128b2aab0aa553b1557a6934af4ec6aaa9a4aa8b2a150aa6caa954a855459b2d9584496164a351ac912892c28cb05837d61646934ac8df69ac1a4b0b22a150b06cac160a858591b2d9b22a954b0a52c160aa58592954b⟩,
⟨25,5,[w 156,w 3,w 2,w 0,w 1,w 4],hints 0x2c712ad4495112a32a150db6b2a155168b2a9555aaf2a950aa553656146892c1615ab22c150b05835d54b05852e255589555a4d25435950d6555e9557a584616164⟩,
⟨25,5,[w 3,w 2,w 0,w 97,w 1,w 4],hints 0x1a563ad34a2512c4b4b12d25455726a85436d68a85452726a85545a2caa55349aaaa5545a2caa542a954d958556acb058349a6b05846118b0542c160d7552c1614b⟩,
⟨25,6,[w 3,w 2,w 0,w 155,w 1,w 4],hints 0xd2aab4ab5128956aab1569449a48c894492b55aaa3225121b556aa89693486b5aad231a4d244d6ab4a8a32a327128964e8d465444950a8692a1c35a70b85a4b454569508b45b595089542aa24aa8b5562d16894595555552a9d8aabd349a57a7635554d25522d12895522d54aa44aa9188d1a45950a85538554aa542aa2ce1712c224b046d1a8c8c894496146582c1beb046b49a48c6fb4d60d258231191858225608c542a1608b5823516d7462a954b0a52c160aa58236954b⟩,
⟨25,5,[w 3,w 2,w 0,w 1,w 154,w 4],hints 0x28d12a3449a5126eb49bed25444a8ca854359aca854359aca85545a2caa5552a94aa55349aaaa542a954d98946231468c59160b06f34ac8d25429d50d755461554a⟩,
⟨25,5,[w 3,w 125,w 2,w 0,w 1,w 4],hints 0x1a5466eb495144a32a150db5a2a155168b2a954d26aaa950aa553662512ad34ab4d2c9aa292a88b2aa2caa5846230b058349a6b0542c160d7552c1614a5846230b0⟩,
⟨25,6,[w 227,w 3,w 2,w 0,w 1,w 4],hints 0xd2aab4ab5128956aab1569449a4a8a32a327128964e8d465444950a8692a1c35a70b85a4b45456950aa892aa2d558b45a25165555554aa762aaf4d2695e9d8d5553495516542a154e1552a950aa8b385c48c8944a31468c462251846d1a8d186fb7ec8d269591bedf8c349a48d45a9d18a8544611718b22a95518a546230aa55592954a1cd1a8c8c894492b46a3232251244b49a48c6fb7c70d269225bedf45a2dac89542a1174aa522554aa44d2a948c552a9188c5822630b0⟩,
⟨25,5,[w 58,w 3,w 2,w 0,w 101,w 4],hints 0x8ad1a2b466b455ccd66db6dad5a5545a2caaa52a9554a772a954d98ac522b46582c1c2d66bb5d554a55529bf15a337d16df6934950a85545954df69b4dbf5b⟩,
⟨25,4,[w 153,w 3,w 2,w 0,w 1],hints 0x5436d68a855349aaaa542a954d958349a6b0542c160d7552c1614a8934a2ad2892a292a88b2aa2caa8c2c230b0⟩,
⟨25,5,[w 3,w 2,w 152,w 0,w 1,w 4],hints 0x1bf128ab7e8d12a4c49bf5a6fd2479124ac49a4d26fd6950a85545a2caa5537ebcaa8b2a955168b2a955168946231466fd69a6d38c5251918582c1131855461554a⟩,
⟨25,5,[w 226,w 3,w 2,w 0,w 1,w 4],hints 0x1a5128ab4a8d12a4c49b6db6952555168b2a954d26aaaa2caa554596146892c160d269ac14eb05852554b05852e25468951ab4d245b4950a88b2aa2caa8c2c2c8b0⟩,
⟨25,5,[w 3,w 2,w 0,w 1,w 164,w 4],hints 0x2251269519bad26956b20d25452692a85464f26a85436d68a85545a2caa5545a2caa55349aaaa542a954d95851ac8b058462c8b058349a6b0542c160d7552c1614a⟩,
⟨25,6,[w 3,w 2,w 0,w 1,w 101,w 4],hints 0x8c894492b46a323225121fd1a8cdfaab7f211289642ab156fc49be8b44b49be89692a28ca8a4c4a2549a35255112545247d495423150a8462a2923da4aa1bea86b0edacd66fad15089542aa24aa8b5562d1689459555555529134a5522554aa44aaa9489a52a912aabd37dbf7a44c6d54df5545950a85535954aa542aa2cd66ca322512b251a8d64894491b46a322512b0b222560896fb7ec88bb222512d3b22a1508d6b35918a854591acd7b22a95489a552912aa55592954a⟩
]
def nb2 : Array Node := #[
⟨25,5,[w 3,w 2,w 0,w 200,w 1,w 4],hints 0x1a5128ab4a8d12a3449a497692268d12a4c49a55a6952550a85545a2caa55349aaaa8b2a955168b2a955165844624b058349a6b04dac16118a6ac16149552c1614b⟩,
⟨25,5,[w 237,w 3,w 2,w 0,w 1,w 4],hints 0x1a5128ab4a8912a4c49a55a6952555168b2a954d26aaaa2caa5545961188c2c160d269ac230b05846154b0585291712a3449a55a6956950a8554595516584616118⟩,
⟨25,5,[w 28,w 91,w 3,w 2,w 0,w 1],hints 0x5436d68a855349aaaa542a954d958349a6b0542c160d7552c1614aa3349bad2a22a28ca8a52aa94aa8c2c224d28ab4a92a88b2aa2caa88ac224b0895191712⟩,
⟨25,6,[w 91,w 3,w 2,w 0,w 1,w 4],hints 0xd2bc34ab5128956af11569449a4a821aa293128952537495444950a8692a1ad5a6db59a4b45456950aa892aa2c9b8b45a25165523554aa762aaf4d2695e9d8d5553495516542a154d6552a950aa8b359b29b4dc453712892c116b05837d608d6934918df69ac1a4b0462a150b06b2c160a858235acd7462a954b0a52c160aa58236954a4da2e8c9b89449135aad231a4d24bd6ab489693488549a4a3150a820d26928c542a11b4aa522554aa44d2a948c552a9369b8c26d60b0⟩,
⟨25,5,[w 199,w 3,w 2,w 0,w 1,w 4],hints 0x1a546ad3495144a32a150db5a2a155168b2a954d26aaa950aa5536561188c2c160d269ac150b05835d54b0585922512ad34ab4d2c9aa292a88b2aa2caa8c2c230b0⟩,
⟨25,5,[w 3,w 103,w 26,w 0,w 1,w 4],hints 0x6958dbad26cd61ced96db6db35f8945a2cd2af34a2cd98d36555585baa954d26aaa950aa5545936aa5846230b058349a6b0712c160da5846230b0552c16118⟩,
⟨25,6,[w 3,w 103,w 2,w 0,w 1,w 4],hints 0xd2aab4ab5128956aab1569449a4d6a335b27128964e8d466b449ac896936dad5a6db59a4d644d6abe898944a2d558b45a251623556b116763b2f4d2695e9d8ec8b349a51644c5916d66b22512d922d1a8c9b894493746a327a251244bb1d8896934912ec76225a4d244a25509b6b2a1128b5526e2caa584496118a346231128c2c28cb05837d61646934ac8df69ac1a4b08c385c2b06b2c160e158461acd7b245a2cb044ac161165859117648c23230b045ac1608c584611718⟩,
⟨25,5,[w 3,w 2,w 0,w 197,w 1,w 4],hints 0x1a5128ab4a8d12ad34ab4d25444b26a85436d68a85452726a85544224aa55349aaaa5552a2caa542a954d95846230b058349a6b058592c8b0542c160d7552c1614b⟩,
⟨25,6,[w 205,w 3,w 2,w 0,w 1,w 4],hints 0xd2aab4ab5128956aab1569449a4d6a335b27128964e8d466b449ac896936dad5a6db59a4d644d6abeaa892aa9555a552a25125555554aa762a912d269225d8d555349548944a9954895522dacd6584496118a346231128c2c28cb05837d61646934ac8df69ac1a4b08c385c2b06b2c160e158461acd7b22a954b0a52c160aa58592954b2444a249ba351937128927a8d4644dd2e889693491374ba225a4d244a25509b6b2a1128b8b26d54aa45c62308b582c117188c22d60b0⟩,
⟨25,5,[w 3,w 2,w 0,w 231,w 1,w 4],hints 0x1a5466eb4a2512a3555a55a6956a8d49a4d55a55a6952550a8555296eaa55349aaaa8b2a9549ba4aa9551a5846230b058349a6b0b22c161648c2c16118552c1614b⟩,
⟨25,5,[w 196,w 3,w 2,w 0,w 1,w 4],hints 0x1a5128ab4a8912a4c49a55a6952555168b2a954d26aaaa2caa5545961188c2c160d269ac230b05846154b0585911312a3449a55a6956950a8554595516584616118⟩,
⟨25,5,[w 28,w 3,w 26,w 2,w 0,w 1],hints 0x5436d68a855349aaaa542a954d9a334ae8d2a22a28ca88b2a960d269ac150b05835d54b05859161188c2c2c6d2ad34a92a8aaaaab0aa8944913468c2c230b0⟩,
⟨25,6,[w 3,w 26,w 2,w 0,w 1,w 4],hints 0xd2aab4ab49bb1d6aaadd69225a4a8262a29355a4d2537495455550a8692a1ad5a6db59a4b45456950aa4f2a93755aaa6d36b7553b154896934912ec6aaa9a4aa44aa150aa6b2a954a855119acd94da7a249baac491374ba279a4d244dd2e89e693489749a4a7950a825526929e542a1369b8b26d54aa582356118aac62309b8c2c2aab05837d61646934ac8df69ac1a4b08c2a150b06b2c160a858461acd7b22a954b044ac160aa585911b6458279611845c62308c8c2c13cb0⟩,
⟨25,5,[w 3,w 2,w 0,w 1,w 195,w 4],hints 0x28d126944a2ad26956b12d25444b26a85452726a85436d68a85545a2caa5552a94aa55349aaaa542a954d95846230b058592c8b058349a6b0542c160d7552c1614b⟩,
⟨25,6,[w 3,w 2,w 0,w 1,w 194,w 4],hints 0x9da351937128926e8d462744a24d2aab4b131289626aadd69449a49d44d69a49b6935a8cd6c9c4a2593a3519ad126b27512a86b26d509d69349ac9d6b22512b4554495516aac5a2d128b2aaaaaa8b2262caa44aa95489554591316553b1557a6934af4ec6aaa9a4aa8b3b9dcaa6b2a954ee55459acd9584496118a346231128c2c28cb08c23230b045ac1608c5846117185837d61646934ac8df69ac1a4b08c385c2b06b2c160e158461acd7b22a954b0a52c160aa58592954b⟩,
⟨25,5,[w 3,w 2,w 0,w 1,w 141,w 4],hints 0x2251269519bad26956ab4d2545128ca85464e92a85436d68a85545a2caa5545a2caa55349aaaa542a954d95846230b05846230b058349a6b0542c160d7552c1614b⟩,
⟨25,5,[w 58,w 57,w 3,w 2,w 0,w 4],hints 0x6dd8dcedb5545a2caa782a954db5846230b0722c160db552c1614b8ac56b4dbc436e2caa8b2aa30b08c2c1a563c3b4950a85535554d25834d60d26956936d2⟩,
⟨25,6,[w 58,w 3,w 2,w 0,w 1,w 4],hints 0x51aad8eb5128956aab1544c4a2ad6a335b27128964e8d466b449ac8944b6dac9d6b276b55a554495516aac5a2d128b2aaaaaa555d1557aad56af574af2aab4aa8b3b9dcaa6b2a954ee55459acd9584496118a346231128c2c28cb0582256164ad56ac83badac2b4b08c385c2b06b2c160e158461acd7b22a954b0a52c160aa58592954b2851a8c9b894493746a323225124ea75a49bad3493a9d5426daca844aa954898b45912aa552262d1645ac1608c8c46118b05822e3118⟩,
⟨25,4,[w 28,w 2,w 0,w 56,w 1],hints 0x160d269ac150db5a2a160a85835d54d26aaa960aa5859150aa5536624d28ab4a30b08c2c1cea88b2aa2caa⟩,
⟨25,5,[w 2,w 0,w 56,w 1,w 4],hints 0x69555a55a8944ab5558ab4a24d2584496118aac6231128c2c2aab05837d61646934ac8df69ac1a4b05414d518b8944b17a173aa224a85434950d6ad36dacd25a2a2b4a86b2c160a88c2a150b05835a30d7554495516aac5a2d128b2aaaaaa553b1557a6934af4ec6aaa9a4aa462c160aab22a954b058232c9648b2a150aa6b2a954a855459acd9⟩,
⟨25,5,[w 2,w 21,w 0,w 56,w 1,w 4],hints 0xd289455a4b08c46160b06934d60a88939d50db5a2a160a85835ca712c534b14d2d1ac316a85545a2caa55349aaaa582a96164542a954d95552e96aa⟩,
⟨25,5,[w 167,w 2,w 21,w 0,w 1,w 4],hints 0xd289455a4a88939d50db5a2a28d12c534b14d2a4aa155168b2a954d26aaa950aa55365554ba5aa961188c2c160d269ac150b05835f42b0552c1614b⟩,
⟨25,5,[w 192,w 3,w 2,w 0,w 1,w 4],hints 0x1a5128ab49511273aa150db5a2a2254a89555d8d27634950d65435961188c2c160d269ac150b05835e9cb05852e255589519d8d27634950d65435954aa585916164⟩,
⟨25,5,[w 3,w 2,w 0,w 1,w 193,w 4],hints 0x28d12aac4aab126ec49a4d254449cea854359aca854359aca85545a2caa5552a94aa555eaf4aa542a954d95846230b058592c8b058592c8b0542c160d7552c1614b⟩,
⟨25,5,[w 28,w 3,w 2,w 21,w 0,w 1],hints 0x150db5a2a28cd26eb4a88a855349aaaa542a954d9555296eaa58349a6b0542c160d758518a6b0552c1614b8934a2ad273aa137128b2aa2caa8c2c230b0⟩,
⟨25,6,[w 3,w 2,w 21,w 0,w 1,w 4],hints 0xd2aab4ab5128956aab1569449a4a82caa137128926d36e75434950d6ad36dacd25a2a2b4a84d9668c9b894491389c4a31a4d22c627129d69349369ba4a6d50a8554495516aac5a2d128b2aaaaaa553b1557a6934af4ec6aaa9a4aa8b2a150aa6b2a954a855459acd955225554a2bd2a9489a52a93caa584496118aac6231128c2c2aab05837d61646934ac8df69ac1a4b08c2a150b06b2c160a858461acd758231605645a34aa8c2a2c116b0b22a954b0a52c160aa58592954b⟩,
⟨25,5,[w 3,w 198,w 2,w 0,w 1,w 4],hints 0x1a5466eb495144a32a150db5a2a221168b555d8d27634950d65435a8d5589449d8d27634950d65435954aa5846230b058349a6b0542c160d78b2c161648c2c16118⟩,
⟨25,5,[w 3,w 2,w 0,w 1,w 191,w 4],hints 0x22512aad1aab468ac55a4d2545128ca854359aca854359aca85545a2caa5545a2caa5556abcaa542a954d95846230b05846230b05856ab6b0542c160d7552c1614b⟩,
⟨25,5,[w 57,w 28,w 3,w 2,w 0,w 1],hints 0x5436d68a855349aaaa542a954d958349a6b0542c160d7552c1614bb1b4aaad2a4aa22caa8b2aa30b08c2c1bad2a22a28ca88b2aa2caa8c2c230b0894493b46⟩,
⟨25,6,[w 28,w 3,w 2,w 0,w 1,w 4],hints 0xd22eb4ab546a356936dd69519a49b4dd113746a32a0b2a85434950d6ad36dacd25a2a2b4a85551955164dc5a2d468b2a898aa553b1557a6934af4ec6aaa9a4aa8b2a150aa6b2a954a855459acd95810d6118a3462309b8c2c28cb05837d61646934ac8df69ac1a4b08c2a150b06b2c160a858461acd7b22a954b0a52c160aa58592954b4d966249ba3449135aad275a4d22e56ab48969349369ba4a6d50a82dc5a2c89552a913168b27954aa45c62308c582c119188c22d60b0⟩,
⟨25,5,[w 3,w 2,w 0,w 190,w 1,w 4],hints 0x1a5466eb4a2512a3555a49b6956a8d49a4d55a5886952550a85545a2caa55349aaaabd2a9557a8b2a955165846230b058349a6b0b22c161648c2c16118552c1614b⟩,
⟨25,5,[w 3,w 2,w 146,w 0,w 1,w 4],hints 0x1a5128ab4a8912a4c49a55a695253b12a3449a55a6956950a85545a2caa55349aaaa8b2a955168b2a955165846230b058349a6b08c2c161188c2c16118552c1614b⟩
]
def nb3 : Array Node := #[
⟨25,6,[w 57,w 3,w 2,w 0,w 1,w 4],hints 0x9b4dd8d3755aab4912d2541755149aad26929ba4aa2aaa85434950d628b6dacd25a2a112a8555cd5516aac5a2d738b2aaaaaa553b1557a6934af4ec6aaa9a4aa8b2a150aa6b2a954a855459acd9585e16118aac6231788c2c2aab05837d61646934ac8df69ac1a4b08c2a150b06b2c160a858461acd7b22a954b0a52c160aa58592954b4da26249baac49369bad26da4d230526929d542a0bf49a4a3150a844c5a2c89552a913168b27954aa45c62308c582c119188c22d60b0⟩,
⟨25,7,[w 3,w 2,w 0,w 1,w 4],hints 0x30b4aaad24dd6a25124dd6aab1544b4a24d22f2a28ca84dd2625124dd268d492d2a224a844aa1a4a82935ab4db27b59a4b444aa2b4a844aaa24aa4dc5aab164dc5a251626aaaaaaa44aa9d8aa44de9a4d244de9d8d544aa9a4aa44c5950a824aa9acaa44aa950aa23c59acd9222c224b04dc628d184dc62251846ac28cb044ac1beb046d91a4d220591bed344ac1a4b01d46150a846ac1acb01bac150b046c61acd746d9154aa44ac294b044ac154b046d92954b⟩,
⟨26,4,[w 176,w 16,w 12,w 13,w 15],hints 0x552fd86aa56b3996ad552b55acb57afd82af552bd5f4056abd5ecd982fda0bf992aa64aa982b684ad9aabe6aaf⟩,
⟨26,5,[w 188,w 16,w 12,w 13,w 15,w 14],hints 0x2fe60d05faaa64b7552a97ec35532e614265b399ccba12a9d4aa65cc26b359e37d7edf5faaa6aaaa04d596cd31cc129306fafdbebf554c9553256ab55eaf⟩,
⟨26,5,[w 187,w 16,w 12,w 13,w 15,w 14],hints 0x2fe60d05faaa64b7552a97ec35532e614265b399ccba12a9d4aa65abe793057abd7ec157aa95eafa0ab15ecb984f2613c452fd28bf992aa64aa56ab66aaf⟩,
⟨26,5,[w 235,w 16,w 12,w 13,w 15,w 14],hints 0x2fe78d05faaa6532552a97ec3552b6854256ab59ccb56aa95aad65abe789357afd82af552bd5f4056abd5ecd984c320bfc82fe64aa992ab2aadcaab66aaf⟩,
⟨26,5,[w 215,w 16,w 12,w 13,w 14],hints 0x15531554c91532994c56eaa452a99d3c676126331c24f19ece98b399caa553aa64eb752a954ce993395f3157cd679359acc66aaf9e2bd14aa552be80af57aa95e8aa05066ae372abd9caf57b8d5f35673397f3c5fdf262d0be4f278bf98afd7eaa553a264c3742a954bf992fd148a56afd9cad5fabd5edf9ab05beaf57afe6abf⟩,
⟨26,4,[w 186,w 12,w 13,w 15,w 14],hints 0x5fcc1a0bf554ca64aa552fd86aa56cc284ad56b3996ad552b55acb57cd66aaf57afd82af552bd5f4156abd5ecd⟩,
⟨26,5,[w 16,w 117,w 12,w 13,w 15,w 14],hints 0x2fe61315faaa6532552a97ec3552b660d156b3996ad552b55acb9e4c2f8bfbe2fe80aaa02aa84ad57cd66aaf57afd82af552bd5f4156abd5ecd579a126af⟩,
⟨26,5,[w 142,w 16,w 12,w 13,w 15,w 14],hints 0x2fe78d05faaa64b7552a97ec3554ee78ad56b3996ad552b55acb57cd66aaf57afd82af552bd5f4156abd5ecd984c114bf49afe64aa992aa84ad9aabe6aaf⟩,
⟨26,6,[w 16,w 12,w 13,w 15,w 14],hints 0x452ff36bf455f26130455f336d0452fe60bf452aa60aa454c91532454ca60b7452a914aa452a9d0aa456757ebf45675d0c3452a97eaa352b678ad4a50a61304a50a794234ab660ad452b57ead4532ccece4532d7ecb452b514ad4532d54aa452b664ad452b554ad4532e64cb49abe60af4a4d6793549cd66135332be78af452bdbeaf456797ebf45679bec1452bd7eaf4522954aa452be80af452bd54af4522a814149cd55aad32abd96af49abd5aaf324d596cd⟩,
⟨27,4,[w 246,w 18,w 19,w 17,w 23],hints 0x56bcdeaad57bf1f8af56abd5efc81bcde8f45dab55cae5e2bd60b0543cdeca856aa15b2757aa15efc542e152a9⟩,
⟨27,5,[w 18,w 161,w 19,w 17,w 29,w 23],hints 0x2a24d26542b6432356aa15aad93abe4322542bd5f2656abd5f4279bccd8a8452a124ad44ab5f8af90cb65b3d5c2a152a95dab55cae5e2bd60b096a25232d⟩,
⟨27,4,[w 18,w 19,w 17,w 124,w 23],hints 0x543cdeca856bcdeaad542b55b277dbf1f92257abd50fc56c5d5afc81bcde8f45c2a152a95dab55cae843f1fafd⟩,
⟨27,5,[w 18,w 19,w 17,w 29,w 23,w 202],hints 0x485e68a542a0dca879bd9508956ab530ad79bd55aa856ab64eaf57bcdf9225449950fc56c5d5afc44cb65a8a81bcde8f45c2a152a95dab55cae843f1fafd⟩,
⟨27,5,[w 185,w 18,w 19,w 17,w 29,w 23],hints 0x2a24d26542b6432356aa15aad93bedf9215449950fc56c5d5afc90cb65b3d5c2a152a95dab55cae843f1fafd79bcd5126544995b4256d095eaf44cb5252d⟩,
⟨27,5,[w 165,w 18,w 19,w 17,w 29,w 23],hints 0x2a1e6f6542b5e6f556aa15aad93bede6af542bd5f2656abd5f4281bcde8f45c2a152a95dab55cae5e2bd60b090bce4ca8932a284ada12b5f8af96a265a8a⟩,
⟨27,6,[w 18,w 19,w 17,w 29,w 23],hints 0x452a242a845499e6f34549a42f6452a1e6a844ab624ad47d09e6f344d0a24f547ab5e6ad44a2950a8452b64cad44ab550ad4522a4d2738abde6af383f242fc37bf1e6fc36abe42af453f150a8452be4caf452bd50af453f24cfc47bf15aad44abe84af44abd5aaf47bf284fc452460703454b5e6f3454b606f445229e6f44522970b8454b550a8454b570a94522950a9454b576bb44a255aad44a2576ae454b55aae454b578bc452295eaf44a2578b044cb55eb0⟩,
⟨28,5,[w 8,w 7,w 5,w 183,w 6,w 9],hints 0x49ab55f9356af95abe49b0326c0c1eb55d83c1e570c83be9f4fcad571f8fc93401f8a07e3f139077e3f2592db656a5b2696cb6d96396c1e5afb843f1fafd⟩,
⟨28,4,[w 8,w 7,w 5,w 6,w 182],hints 0x9356abf267d56abafa7d4adfefa7e56ab8fc7e49a00fc7d3f1f92c96d8eb52d934b65b6d83be9f6fb843f1fafd⟩,
⟨28,5,[w 8,w 7,w 5,w 6,w 172,w 9],hints 0x569435a3a49ab55f936064cfaad575f4fa83c1df4fa95c31f4fcad571f8fc84421f8fc934d5f8fa7e3f2592dbe56a5b6396c9a5b6d83bea0efa843f210fc⟩,
⟨28,5,[w 114,w 8,w 7,w 5,w 6,w 9],hints 0x49ab55f933eab55d7d3ea570c7d3f2b55c7e3f24d357e3e9f8fc9658ac763be4964d6383be9f6fb843f1fafdbe56af95ac0c9a66fa99bea6afc9abf25b2d⟩,
⟨28,5,[w 32,w 8,w 7,w 5,w 6,w 9],hints 0x49ab55f933eab55d7d3ea56ff7d3f2b55c7e3f24d007e3e9f8fc9658ab52d934b65b8183be9f6fb843f1fafdbe56b0326c0c9adefab7beae0fcb83f2c72d⟩,
⟨28,5,[w 33,w 8,w 5,w 6,w 9],hints 0x24d7e9360ab95cc15fac326ae499f56a7d5beb95cb7daa02faae3e9f5267d4cf053399c99fcfac13ea5b5c96d8efd63b1d72c72dbf4b6c726934b7052d96c9a5b63c158ec70783cb5f4fa96c1df7637d3edf96a7e5c2b95cb85aad4fcae3f1f9267e4d705009ac9a4cfcc13f1389c963f1f4fc7e4b5fb08b1bf6112d843f2c6fc⟩,
⟨28,4,[w 8,w 7,w 5,w 6,w 181],hints 0x9349abf5f7d4aebafa7d4e1fefa7e4d66afc7e4d66afc7d3f1f980b14b65b7db1cb65b6383be9f6fb843f1fafd⟩,
⟨28,5,[w 8,w 7,w 180,w 5,w 6,w 9],hints 0x616b55fafbeab55d7d3eb02ff4b568f35a9349a56fa7e56ab8fc7e4d66afc7d3f1f99f7e4d66afc96d8ec72db1cb65b6383be9f6fbb1cb65b63843f1fafd⟩,
⟨28,5,[w 8,w 7,w 5,w 6,w 228,w 9],hints 0x5aab56aad49ab57c936064d2bad5aa56fa7d49a56ff7e56ab8fc503f1f89c7e49a00fc99bf1f92c96d8ec72db1cb65b63934b65b6395cb65b34843f1fafd⟩,
⟨28,5,[w 126,w 8,w 7,w 5,w 6,w 9],hints 0x616b55fafcaeb56a95c9257817e56ab8fc7e4d66afc99bf1f92c96d8ec72db1cb65b6395cb65b34843f1fafdb556ad55a93499f4fa7e4d5f935b64b6d92d⟩,
⟨28,4,[w 229,w 7,w 5,w 6,w 9],hints 0x9356abf267d56abafa7d4ae16fa7e56ab8fc7e49a00fc7d3f1f92c96d8ec72d934b65b6383be9f6fb843f1fafd⟩,
⟨28,5,[w 233,w 8,w 7,w 5,w 6,w 9],hints 0x49ab57c933eab55d7d4924cfa7e56ab8fc7e49a00fc7d3f1f9a496d8ec72d934b65b6383be9f6fb843f1fafdbe56af95ac0c9a56fa4e3f140fc484b4fb2d⟩,
⟨28,5,[w 184,w 8,w 7,w 5,w 6,w 9],hints 0x49ab55f935a6df5a936064d6f7e56ab8fc7e49a00fcb7bf1f99796d8ec72d934b65b63b1cb65b63843f1fafdb556a4d8193605f4fa7e5c1f97096d8e5b63⟩,
⟨28,5,[w 208,w 8,w 7,w 5,w 6,w 9],hints 0x49ad581935a6d4fa7d4adfefa7e5aa04fc7e49a00fc7d3f1f92c96d8ec72d934b65b6383be9f6fb843f1fafdad56b0326c0c9adefa4e3f140fcb1cb6c72d⟩
]
def nb4 : Array Node := #[
⟨28,5,[w 8,w 7,w 5,w 179,w 6,w 9],hints 0x49ab55fbe56b03267d56abafa7d4adfefa7d61b0cfa7e56ab8fc7e49a00fc7e67b3cfc7d3f1f92c96d8ec72d934b65b6396e67332d83be9f6fb843f1fafd⟩,
⟨28,5,[w 8,w 7,w 5,w 6,w 9,w 178],hints 0x56ab526935f3035f7d4ae56fa7d5bedefa7d4ae56fa7e4d66afc7e5c2e0fc7e4d66afc7d3f1f92c50cb65a9096d8ec72db1cb65b6383be9f6fb843f1fafd⟩,
⟨28,5,[w 177,w 8,w 7,w 5,w 6,w 9],hints 0x617035a7d56abafa7d4ae56fa7e56ab8fc7e4d66afc7d3f1f92c96d8ec72db1cb65b6383be9f6fb843f1fafdbe56a4d2695bea56fa9abf26afc96d8e5b63⟩,
⟨28,5,[w 110,w 8,w 7,w 5,w 6,w 9],hints 0x616f9267d5bedefa7d4adfefa7e5c2e0fc7e49a00fc7d3f1f92c96d8ec72d934b65b6383be9f6fb843f1fafdad56b0326b7beadefab83f2e0fcb1cb6c72d⟩,
⟨28,6,[w 8,w 7,w 5,w 6,w 9],hints 0x4249af92641e06b55a41606f95f40c9ab526403ead4fa3fdbeb55a4b5bed55d4b3eab4fa3f3ea4cfa3e4af032b3dcae4cff3d3eb02fa4e3f2cafc4e5c2b55a4e5c2cb5c4e3f2b4fc4e3f326fc4e4d64d264e4d727004e3f24cfc4e1e1f4fa4e3f256fc4e3f1f4fc4e272572c3bcb6b52d4858ef96350d8eb56350cb6f92d3b58e4d26484b7032d3acb64d2d4858f03634cd8e0f07484b5f4fa39cb60efb4858df4fb4e4b611084e5a1f8fc4e5a210fd4e4b5f8fd⟩,
⟨29,8,[w 174,w 47,w 43,w 42,w 35,w 45,w 36],hints 0x48b02a0c04dd4607034dd46a1064530206c051aa642a951c9a070351c9a430551aa606a951aa580a951b1aa2c651b1980be51aa6a2a9452ae06ab4dbe2a0f84dbe206f846aaea0ab452add2ab455b980c0455b9d2c4452ad80ab51be152a951aad8cab51aad52ab51be18cca4daba3aae4dd0a07034dd0a3b044daba06ae4dab980ae46b32a2cc4db3180cc452baa2ae51a8d52a951aba4cae51ab952ae51a8e4d274db3156ab452b9f0ae4dab956ae4e331f0cc4e2c206b04dbf242fc4dbf206fc4e2c242b0452c1c0b04e5c180c046dc1c0c24e2c180b051bf152a951ac18cb051ac152b051bf18cc846a3556ab4e2c250b0452c156b04e236512945bf15cae4dac198b04dac15cb04e3f198ce51a8d46f451cb606f4454b6f92d4fd4980c046d4af9524fcb580c051d4a7d3f51cb552a951cb67d2d51d4952a946d49f0f94fcb556ab454b5f0f84fd4956ab45cb6852d4dd8d5cae4dd8e85424fcb55cae4dcb5f8fd4dd5160b04fd51f8fc4e4b560b0⟩,
⟨29,8,[w 210,w 59,w 47,w 43,w 42,w 35,w 45,w 36],hints 0xbfa9afea2f379d46a6f75fbcd7ea8982a24cf379c9a60f6543cd50a85faa18b5162b157eb45454550aa79aa9f1537c3e1e6f85554d54aa742aadcbf5fdb9d0c3552fd54f8542a154c5552a950aa7c31592ad892b684f379d0a24f556bcd5aad5fab5975165b2d7ecb56d455ba5542a15b2656ab550add2c9a4ecb552a95af856ab554ad65be196a552bc94af379abd38af57b7d5fa65faff4cdf60abd7eafd2aa150af62abd5ea857e958ac7d32a954af942bd5eaa57e9a5128462b55aaf65abd5ead57a7196cd52c0e072d79bce5b037a695e6f496b49a5525fafea4d2604b57ec0a92e1712d542a25ab854d4950a9a92e5732d552aa5ab955d4954ab96aed776356ab6c6bb574b55aae96af1795457abea8bc584b55eb0d027242a379bcd4951a8e997ebfd3546a2a45faff4b269328d50a851c9a4da5542a34d289429154aa524a251a6552a93942a12695aad4d50a848c56ab744a57e28d5eaf51cb65ba5aa5534b2d96a8ea954⟩,
⟨29,9,[w 59,w 47,w 43,w 42,w 35,w 45,w 36],hints 0x522fea0bf52545e6f352546a0f7522fde6bf51aa242a851c99e6f351c9a42f651aa1e6a851aa17ea851b16a2c551b157eb451aa2a2a8522a9e6aa523e2a0f8523e1e6f8522aaa0aa522a9d0aa525b97ebf525b9d0c3522a97eaa51be150a851aa98aaa51aa950aa51be18ac9512b624ad51509e6f35150a24f5512b5e6ad522b57ead5232ea2cb5232d7ecb522b6a2ad51a8d50a851ab64cad51ab550ad51a8e4d275232d54aa522b5f0ad522b554ad5232df0cb43abde6af52bf242fc52bf1e6fc46abe42af522bdbeaf525c17ebf525c1bec1522bd7eaf51bf150a851abd8aaf51abd50af51bf18ac75229154aa522be50af522bd54af52292512946bf15aad46abd96af46abd5aaf46bf196cd51a1a070351cb5e6f351cb606f451a8de6f4454b5a4d2455497ebf45549a4c0454b57ec04554970b8454b550a8454b570a94554950a94554972b9454b554aa454b572ab4554954ab46cb576bb4558d5aad46d8d76ae454b55aae46cb578bc455515eaf46d5178b0454b55eb0⟩
]
def nodesGet (i : Nat) : Option Node :=
 if i<64 then
  if i<32 then
   nb0[(i-0)]?
  else
   nb1[(i-32)]?
 else
  if i<96 then
   nb2[(i-64)]?
  else
   if i<128 then
    nb3[(i-96)]?
   else
    nb4[(i-128)]?
def fastViews : Fast.Table View := ⟨30,viewsGet⟩
def fastNodes : Fast.Table Node := ⟨136,nodesGet⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem certifiedRoots : Fast.passBlock (Fast.checkRootAt fastViews fastNodes) 0 30 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn0 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn16 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 16 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn32 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 32 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn48 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 48 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn64 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 64 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn80 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 80 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn96 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 96 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn112 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 112 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn128 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 128 8 = true := by decide +kernel
theorem mn1 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 32 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 16 16 cn0 cn16
theorem mn2 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 48 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 32 16 mn1 cn32
theorem mn3 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 64 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 48 16 mn2 cn48
theorem mn4 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 80 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 64 16 mn3 cn64
theorem mn5 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 96 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 80 16 mn4 cn80
theorem mn6 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 112 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 96 16 mn5 cn96
theorem mn7 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 128 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 112 16 mn6 cn112
theorem mn8 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 136 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 128 8 mn7 cn128
theorem certifiedNodes : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 136 = true := mn8
def rootViewIdx : Nat := 29

end SignedProjection

abbrev W128 := BitVec 128

def pt128 (m : ℕ) : X := fun i : Fin 7 => m.testBit i.val

def proj128 (f : F) : W128 :=
  (BitVec.ofBoolListLE
    (List.ofFn fun m : Fin 128 => f (pt128 m.val))).cast
    List.length_ofFn

theorem proj128_getLsbD (f : F) (m : ℕ) :
    (proj128 f).getLsbD m = if m < 128 then f (pt128 m) else false := by
  simp only [proj128, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  by_cases hm : m < 128 <;> simp [hm]

def norm128 (w : W128) : W128 := if w[0] then ~~~w else w

theorem norm128_not (w : W128) : norm128 (~~~w) = norm128 w := by
  unfold norm128
  cases hw : w[0] <;> simp [hw]

set_option maxRecDepth 32000 in
theorem norm128_const (b : Bool) : norm128 (proj128 (fun _ => b)) = 0 := by
  cases b <;> decide +kernel

theorem norm128_zero : norm128 0 = 0 := by decide
theorem norm128_allOnes : norm128 (BitVec.allOnes 128) = 0 := by decide

theorem signedOps128_zero_bit (a b z : W128) (ha : a[0] = false) (hb : b[0] = false)
    (hz : z ∈ SignedProjection.signedOps a b) : z[0] = false := by
  simp only [SignedProjection.signedOps, List.mem_toFinset, List.mem_cons,
    List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl <;> simp [ha, hb]

theorem proj128_not (f : F) : proj128 (fun x => !f x) = ~~~(proj128 f) := by
  apply BitVec.eq_of_getLsbD_eq
  intro m
  rw [BitVec.getLsbD_not, proj128_getLsbD, proj128_getLsbD]
  by_cases hm : m < 128 <;> simp [hm]

theorem proj128_and (a b : F) : proj128 (comb true a b) = proj128 a &&& proj128 b := by
  apply BitVec.eq_of_getLsbD_eq
  intro m
  rw [BitVec.getLsbD_and, proj128_getLsbD, proj128_getLsbD, proj128_getLsbD]
  by_cases hm : m < 128 <;> simp [hm, comb]

theorem proj128_or (a b : F) : proj128 (comb false a b) = proj128 a ||| proj128 b := by
  apply BitVec.eq_of_getLsbD_eq
  intro m
  rw [BitVec.getLsbD_or, proj128_getLsbD, proj128_getLsbD, proj128_getLsbD]
  by_cases hm : m < 128 <;> simp [hm, comb]

def Holds128 (S : Finset W128) (w : W128) : Prop :=
  norm128 w = 0 ∨ norm128 w ∈ S

theorem holds128_comb (S : Finset W128) (hS0 : ∀ u ∈ S, u[0] = false)
    (t : Bool) (a b : F) (ha : Holds128 S (proj128 a)) (hb : Holds128 S (proj128 b)) :
    Holds128 S (proj128 (comb t a b)) ∨
      ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ ∃ z ∈ SignedProjection.signedOps u v,
        Holds128 (insert z S) (proj128 (comb t a b)) := by
  have h128 : ∀ (x y : W128) (hx : norm128 x = 0 ∨ norm128 x ∈ S) (hy : norm128 y = 0 ∨ norm128 y ∈ S),
      (norm128 (if t then x &&& y else x ||| y) = 0 ∨ norm128 (if t then x &&& y else x ||| y) ∈ S) ∨
      ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ ∃ z ∈ SignedProjection.signedOps u v,
        norm128 (if t then x &&& y else x ||| y) = 0 ∨
        norm128 (if t then x &&& y else x ||| y) ∈ insert z S := by
    intro x y hx hy
    have hz_all : ∀ u : W128, norm128 u = 0 → u = 0 ∨ u = ~~~0 := by
      intro u hu
      unfold norm128 at hu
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
          rw [show (0 : W128) ||| y = y from BitVec.zero_or]; exact hy
        · left; simp only [ite_true]
          rw [show (0 : W128) &&& y = 0 from BitVec.zero_and]; exact norm128_zero
      · left
        cases t
        · left
          change norm128 (BitVec.allOnes 128 ||| y) = 0
          rw [BitVec.allOnes_or]; exact norm128_allOnes
        · change norm128 (BitVec.allOnes 128 &&& y) = 0 ∨ norm128 (BitVec.allOnes 128 &&& y) ∈ S
          rw [BitVec.allOnes_and]; exact hy
    rcases hy with hy0 | hym
    · rcases hz_all y hy0 with rfl | rfl
      · left
        cases t
        · simp only [Bool.false_eq_true, ite_false]
          rw [show x ||| (0 : W128) = x from BitVec.or_zero]; exact Or.inr hxm
        · left; simp only [ite_true]
          rw [show x &&& (0 : W128) = 0 from BitVec.and_zero]; exact norm128_zero
      · left
        cases t
        · left
          change norm128 (x ||| BitVec.allOnes 128) = 0
          rw [BitVec.or_allOnes]; exact norm128_allOnes
        · change norm128 (x &&& BitVec.allOnes 128) = 0 ∨ norm128 (x &&& BitVec.allOnes 128) ∈ S
          rw [BitVec.and_allOnes]; exact Or.inr hxm
    have ex : x = norm128 x ∨ x = ~~~(norm128 x) := by
      unfold norm128; cases h : x[0] <;> simp
    have ey : y = norm128 y ∨ y = ~~~(norm128 y) := by
      unfold norm128; cases h : y[0] <;> simp
    generalize hu_eq : norm128 x = u at hxm ex
    generalize hv_eq : norm128 y = v at hym ey
    have hu0 : u[0] = false := hS0 u hxm
    have hv0 : v[0] = false := hS0 v hym
    by_cases huv : u = v
    · left
      subst huv
      rcases ex with hxu | hxu <;> rcases ey with hyv | hyv <;> rw [hxu, hyv] <;> cases t <;>
        simp only [Bool.false_eq_true, ite_false, ite_true, BitVec.and_self, BitVec.or_self,
          BitVec.and_not_self, BitVec.not_and_self, BitVec.or_not_self, BitVec.not_or_self,
          norm128_not, norm128_zero, norm128_allOnes]
      all_goals first
        | exact Or.inl trivial
        | exact Or.inr (by simpa [norm128, hu0] using hxm)
    · right
      refine ⟨u, hxm, v, hym, huv, ?_⟩
      have n_of (z : W128) (hz : z ∈ SignedProjection.signedOps u v) : norm128 z = z := by
        unfold norm128; simp [signedOps128_zero_bit u v z hu0 hv0 hz]
      have step_ok (z : W128) (hz : z ∈ SignedProjection.signedOps u v)
          (heq : norm128 (if t then x &&& y else x ||| y) = z) :
          ∃ z ∈ SignedProjection.signedOps u v, norm128 (if t then x &&& y else x ||| y) = 0 ∨
            norm128 (if t then x &&& y else x ||| y) ∈ insert z S :=
        ⟨z, hz, Or.inr (by simp [heq])⟩
      rcases ex with hxu | hxu <;> rcases ey with hyv | hyv <;> cases t
      · exact step_ok (u ||| v) (by simp [SignedProjection.signedOps]) (by rw [hxu, hyv]; simp only [Bool.false_eq_true, ite_false]; exact n_of _ (by simp [SignedProjection.signedOps]))
      · exact step_ok (u &&& v) (by simp [SignedProjection.signedOps]) (by rw [hxu, hyv]; simp only [ite_true]; exact n_of _ (by simp [SignedProjection.signedOps]))
      · exact step_ok (v &&& ~~~u) (by simp [SignedProjection.signedOps]) (by
          rw [hxu, hyv]; simp only [Bool.false_eq_true, ite_false]
          rw [show u ||| ~~~v = ~~~(v &&& ~~~u) by
            rw [BitVec.not_and, BitVec.not_not, BitVec.or_comm], norm128_not]
          exact n_of _ (by simp [SignedProjection.signedOps]))
      · exact step_ok (u &&& ~~~v) (by simp [SignedProjection.signedOps]) (by rw [hxu, hyv]; simp only [ite_true]; exact n_of _ (by simp [SignedProjection.signedOps]))
      · exact step_ok (u &&& ~~~v) (by simp [SignedProjection.signedOps]) (by
          rw [hxu, hyv]; simp only [Bool.false_eq_true, ite_false]
          rw [show ~~~u ||| v = ~~~(u &&& ~~~v) by
            rw [BitVec.not_and, BitVec.not_not], norm128_not]
          exact n_of _ (by simp [SignedProjection.signedOps]))
      · exact step_ok (v &&& ~~~u) (by simp [SignedProjection.signedOps]) (by
          rw [hxu, hyv]; simp only [ite_true]; rw [BitVec.and_comm]; exact n_of _ (by simp [SignedProjection.signedOps]))
      · exact step_ok (u &&& v) (by simp [SignedProjection.signedOps]) (by
          rw [hxu, hyv]; simp only [Bool.false_eq_true, ite_false]
          rw [show ~~~u ||| ~~~v = ~~~(u &&& v) from BitVec.not_and.symm, norm128_not]
          exact n_of _ (by simp [SignedProjection.signedOps]))
      · exact step_ok (u ||| v) (by simp [SignedProjection.signedOps]) (by
          rw [hxu, hyv]; simp only [ite_true]
          rw [show ~~~u &&& ~~~v = ~~~(u ||| v) from BitVec.not_or.symm, norm128_not]
          exact n_of _ (by simp [SignedProjection.signedOps]))
  have hc : proj128 (comb t a b) = if t then proj128 a &&& proj128 b else proj128 a ||| proj128 b := by
    cases t
    · exact proj128_or a b
    · exact proj128_and a b
  rw [hc]
  exact h128 (proj128 a) (proj128 b) ha hb

theorem holds128_of_av {s : Set F} {S : Finset W128} (hS : ∀ g ∈ s, Holds128 S (proj128 g))
    {f : F} (hf : Av s f) : Holds128 S (proj128 f) := by
  rcases hf with ⟨c, rfl⟩ | ⟨u, hu, heq⟩
  · exact Or.inl (norm128_const c)
  · rcases heq with h | h
    · rw [h]; exact hS u hu
    · rw [h, proj128_not]; simpa [Holds128, norm128_not] using hS u hu

theorem prog_to_build128 {s : Set F} {f : F} {k : ℕ} (p : Prog s f k) :
    ∀ S : Finset W128, (∀ u ∈ S, u[0] = false) → (∀ g ∈ s, Holds128 S (proj128 g)) →
      norm128 (proj128 f) ≠ 0 → CoreSigned.build SignedProjection.signedOps (norm128 (proj128 f)) k S := by
  induction p with
  | @done s f h =>
    intro S _ hS hnz
    exact (holds128_of_av hS h).resolve_left hnz
  | @gate s f a b k tag ha hb tail ih =>
    intro S hS0 hS hnz
    have hha := holds128_of_av hS ha
    have hhb := holds128_of_av hS hb
    rcases holds128_comb S hS0 tag a b hha hhb with h0 | ⟨u, hu, v, hv, hne, z, hz, h1⟩
    · refine Or.inl (ih S hS0 ?_ hnz)
      intro g hg
      rcases Set.mem_insert_iff.mp hg with rfl | hg
      · exact h0
      · exact hS g hg
    · refine Or.inr ⟨u, hu, v, hv, hne, z, hz, ih (insert z S) ?_ ?_ hnz⟩
      · intro w hw
        rcases Finset.mem_insert.mp hw with h | hw
        · rw [h]; exact signedOps128_zero_bit u v z (hS0 u hu) (hS0 v hv) hz
        · exact hS0 w hw
      · intro g hg
        rcases Set.mem_insert_iff.mp hg with rfl | hg
        · exact h1
        · rcases hS g hg with h0' | hm'
          · exact Or.inl h0'
          · exact Or.inr (Finset.mem_insert_of_mem hm')

def vars128 : List W128 :=
  [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa#128,
   0xcccccccccccccccccccccccccccccccc#128,
   0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0#128,
   0xff00ff00ff00ff00ff00ff00ff00ff00#128,
   0xffff0000ffff0000ffff0000ffff0000#128,
   0xffffffff00000000ffffffff00000000#128,
   0xffffffffffffffff0000000000000000#128]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem target_norm : norm128 (proj128 target) = 0xfefaeeaafe00cc00f0f00000c0000000#128 := by decide +kernel

def rootMatches128 (item : Option SignedProjection.View) : Bool :=
  match item with
  | none => false
  | some v => SignedProjection.vg v == (0xfefaeeaafe00cc00f0f00000c0000000#128 : W128) &&
      SignedProjection.vk v == 9 &&
      (SignedProjection.vs v).toFinset == vars128.toFinset

theorem no_target_9 : ¬ CoreSigned.build SignedProjection.signedOps (0xfefaeeaafe00cc00f0f00000c0000000#128 : W128) 9 vars128.toFinset := by
  have shape : rootMatches128 (SignedProjection.Fast.get SignedProjection.fastViews SignedProjection.rootViewIdx) = true := by
    decide +kernel
  cases ev : SignedProjection.Fast.get SignedProjection.fastViews SignedProjection.rootViewIdx with
  | none => simp [rootMatches128, ev] at shape
  | some v =>
    have valid := SignedProjection.Fast.certified_view SignedProjection.fastViews SignedProjection.fastNodes
      SignedProjection.certifiedRoots SignedProjection.certifiedNodes ev
    simp only [rootMatches128, ev, Bool.and_eq_true, beq_iff_eq] at shape
    rcases shape with ⟨⟨hg, hk⟩, hs⟩
    unfold SignedProjection.ViewOK at valid
    rw [hg, hk, hs] at valid
    exact valid

set_option maxRecDepth 32000 in
theorem low10_target : Low 10 target := by
  intro k p
  by_contra hlt
  have hk : k ≤ 9 := by omega
  have hb : CoreSigned.build SignedProjection.signedOps (norm128 (proj128 target)) k vars128.toFinset := by
    apply prog_to_build128 p vars128.toFinset
    · intro u hu
      simp only [vars128, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact Or.inr (by decide +kernel)
      · exact Or.inr (by decide +kernel)
      · exact Or.inr (by decide +kernel)
      · exact Or.inr (by decide +kernel)
      · exact Or.inr (by decide +kernel)
      · exact Or.inr (by decide +kernel)
      · exact Or.inr (by decide +kernel)
    · rw [target_norm]; decide
  rw [target_norm] at hb
  exact no_target_9 (SignedProjection.pad_build hk hb)

theorem lower : ∀ t : ℕ, HasCircuitSize 7 target t → 10 ≤ t := by
  intro t ⟨⟨gs, o⟩, hF, hsize, hev⟩
  have hle : (gs.filter fun g => !isNot g).length ≤ gs.length := List.length_filter_le _ gs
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
  have hlow := low10_target k p
  change gs.length ≤ t at hsize
  omega

end PEqualNP.Outside.V_meta_107125__k10_aux

theorem PEqualNP.Outside.V_meta_107125__k10 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (338926825904885791021943437172242644992 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (338926825904885791021943437172242644992 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_107125__k10_aux.upper, PEqualNP.Outside.V_meta_107125__k10_aux.lower⟩
