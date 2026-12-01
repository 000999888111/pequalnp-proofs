import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_102069__k10_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev X := Fin 7 → Bool
abbrev F := X → Bool

def target : F :=
  fun x : Fin 7 → Bool =>
    (340266484605486881498795955143154073600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : Circuit :=
  ⟨[⟨.or, [0, 1]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [8, 2]⟩, ⟨.and, [3, 4]⟩, ⟨.and, [5, 10]⟩, ⟨.and, [5, 9]⟩, ⟨.or, [10, 12]⟩, ⟨.and, [7, 11]⟩, ⟨.or, [14, 6]⟩, ⟨.and, [15, 13]⟩], 16⟩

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
def wb0 : Array (BitVec 128) := #[0xa000a000a000a000a000a000a000a000,0xa00aa00aa00aa00a0000000000000000,0xa00aa00a00000000a00aa00a00000000,0xa00a0000a00a0000a00a0000a00a0000,0x50005000500050005000500050005000,0x50055005500550050000000000000000,0x80088008800880088008800880088008,0x50055005000000005005500500000000,0x50050000500500005005000050050000,0x40044004400440044004400440044004,0x55550000000000005555000000000000,0x5a0000000000005a00000000000000,0x50005000500050000000000000000000,0xa00a0000a00a00000000000000000000,0xa00aa00a000000000000000000000000,0x40040000400400004004000040040000,0xa00a000000000000a00a000000000000,0x40044004000000004004400400000000,0x480000004800004800000048000000,0x55555555000000000000000000000000,0x55005500000000005500550000000000,0x50505050000000005050505000000000,0x44444444000000004444444400000000,0x5a0000005a00000000000000000000,0xf0f00000f0f00000000000000000000,0xf0000000f000000f0000000f0000000,0xc0c00000c0c0000c0c00000c0c00000,0x44440000444400004444000044440000,0xa0a00000a0a0000a0a00000a0a00000,0x55550000555500000000000000000000,0x50500000505000005050000050500000,0x500000005000005000000050000000]
def wb1 : Array (BitVec 128) := #[0x40000000400000004000000040000000,0x55000000550000005500000055000000,0xa0000000a0000000a0000000a0000000,0xa000a00000000000a000a00000000000,0x80080000800800000000000000000000,0xa000a000a000a0000000000000000000,0x40004000000000004000400000000000,0x50055005000000000000000000000000,0x40040000000000004004000000000000,0x80088008800880080000000000000000,0x20000000200000002000000020000000,0x50005000000000005000500000000000,0xf0f000000000000f0f0000000000000,0x80088008000000008008800800000000,0x50000000500000005000000050000000,0x80008000000000008000800000000000,0x80080000800800008008000080080000,0x50050000500500000000000000000000,0x80008000800080000000000000000000,0x80000000800000008000000080000000,0x80088008000000000000000000000000,0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0xcccccccccccccccccccccccccccccccc,0xffff0000ffff0000ffff0000ffff0000,0x80080000000000008008000000000000,0xffffffffffffffff0000000000000000,0xff00ff00ff00ff00ff00ff00ff00ff00,0xffffffff00000000ffffffff00000000,0x20002000200020000000000000000000,0x40004000400040000000000000000000,0x20080000000000002008000000000000,0x80000000800000002000000020000000]
def wb2 : Array (BitVec 128) := #[0x40040000400400000000000000000000,0x12000000120000001200000012000000,0x20002000000000002000200000000000,0x20080000200800000000000000000000,0x8080000080800000000000000000000,0x5050000000000000000000000000000,0x40044004000000000000000000000000,0x12001200120012000000000000000000,0x12001200000000001200120000000000,0x20082008000000000000000000000000,0x80008000800080008000800080008,0x10000000100000004000000040000000,0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0xa002a00200000000a002a00200000000,0x20082008000000002008200800000000,0x20080000200800002008000020080000,0xa0020000a0020000a0020000a0020000,0x80008000800080008000800080008000,0x20082008200820080000000000000000,0x40004000400040004000400040004000,0xa002a002a002a0020000000000000000,0x40044004400440040000000000000000,0x80008000000000002000200000000000,0x2080000000000002080000000000000,0xa000000000000005000000000000000,0x100000001000001000000010000000,0x2080000020800000000000000000000,0x20000000200000008000000080000000,0x8000000080000002000000020000000,0x40004000400044004400440044004,0x50005500550050000000000000000,0x50050000000000000000000000000000]
def wb3 : Array (BitVec 128) := #[0x2000000020000002000000020000000,0x8080000000000002020000000000000,0x20002000000000008000800000000000,0x10001000000000004000400000000000,0xa00a0000a00a0000a00a0000,0x20002000200020002000200020002000,0x20008000200080000000000000000000,0x10001000100010001000100010001000,0x10001000100010000000000000000000,0x10100000101000000000000000000000,0x40400000404000000000000000000000,0x20200000202000000000000000000000,0x10100000000000004040000000000000,0x120000001200000000000000000000,0x20200000000000002020000000000000,0x5000000000000005000000000000000,0xa00a00000000a00aa00a00000000,0x80080000000000002002000000000000,0x40100000401000000000000000000000,0x50000000500000000000000000000000,0x20008000000000002000800000000000,0x40400000000000004040000000000000,0x80008000200020000000000000000000,0x4040000000000000404000000000000,0x5000000000000000500000000000000,0x20000000800000002000000080000000,0x80002000800020000000000000000000,0x4040000000000004040000000000000,0xa0a0000000000000000000000000000,0x5a0000005a00004800000048000000,0x55005000550050000000000000000,0x580000005800005800000058000000]
def wb4 : Array (BitVec 128) := #[0x41000000000000004100000000000000,0x5000000050005000500050005000,0x41004100000000000000000000000000,0x50005000000000000000000000000000,0x50000000000000005000000000000000,0x80002000000000008000200000000000,0x500050005000500050005000,0x8080000000000008080000000000000,0x8080000000000004040000000000000,0x8000000080000008000000080000000,0x20002000800080000000000000000000,0x80000000200000008000000020000000,0x40100000000000004010000000000000,0xa00aa00aa00a0000000000000000,0x5a00000000000000,0xa000a00000000a00aa00a00000000,0x5a0000005a00005a0000005a000000,0xa0000000a00000000000000000000000,0xaa00a000aa00a0000000000000000,0xa008a000a0000000a000000000000000,0x80008a00aa00a0000000000000000,0xa0000a00a0000000a0000a00a0000,0x8000800000000a00aa00a00000000,0xaa00a00000000a00aa00a00000000,0x80088000000000008000000000000000,0x4444444400000000,0x50045000500000004000000000000000,0x5500000055000000,0xaa00a00000000000aa00a00000000,0x8a00aa00aa00a0000000000000000,0xa000000000000000a000000000000000,0x50000000500005005000050050000]
def wb5 : Array (BitVec 128) := #[0x40000000400004004000040040000,0x440044000000004444444400000000,0xa002a002000000000000000000000000,0xa0000000a0000a00a0000a00a0000,0xa002000000000000a002000000000000,0x120000000000001200000000000000,0x10001000000000001000100000000000,0x10001000100010004000400040004000,0x5a0000000000000000000000000000,0xa000a000a0000000a000a000a000,0x45005000000004004500500000000,0x20002000800080002000200080008000,0x50010000500100001001000010010000,0x50015001000000001001100100000000,0xa00aa00aa00aa00aa00aa00aa00aa00a,0xffffffffffffffffffffffffffffffff,0x40400000400000004000000000000000,0x80000a00a000000080000a00a0000,0x50005000000005005500500000000,0x8a00a00000000a00aa00a00000000,0x8a00a0008a00a0000000000000000,0x55000000550000000000000000000000,0x8a00a000000000008a00a00000000,0x55545050000000004400000000000000,0x50055005500550055005500550055005,0x55550000555500005555000055550000,0x80000a00a0000a00a0000a00a0000,0x20002000800000002000000000000000,0xaa00aa00aa00a0000000000000000,0x40100000400000004000000000000000,0x80008000800000002000000000000000,0x580000000000004a00000000000000]
def wb6 : Array (BitVec 128) := #[0x20008000200080002000800020008000,0x20082000000000002000000000000000,0x80002000800020008000200080002000,0xa0000a00a0000a00a0000a00a0000,0x8080000080000008000000000000000,0x8080000080800008080000080800000,0x41004100000000004100410000000000,0xa00a0000000000000000000000000000,0x80002000800000008000000000000000,0x2080000020800002080000020800000,0x40004000000004004400400000000,0x10001000100000004000000000000000,0x55555555000000005555555500000000,0x500000000000005000000000000000,0x8080000080000002000000000000000,0x40004000400000004000000000000000,0x2000200000000000200020000000000,0x40400000404000004040000040400000,0x50040000000000004000000000000000,0x20080000200000002000000000000000,0xa000a000a000a000a000a000,0xf0f0f0f0f0f0f0f0000000000000000,0xf0000000f00000000000000000000,0xf0000000f0000000,0xf0f00000f0f0000f0000000f0000000,0xf0f000000000000f000000000000000,0xf0000000f0000000000000000000000,0x11001100000000005500550000000000,0x550000005500000000000000000000,0x55550000555500005500000055000000,0x55550000000000005500000000000000,0x550000000000005555000000000000]
def wb7 : Array (BitVec 128) := #[0x20008000200000002000000000000000,0xa0000000a000a000a000a000a000,0x10100000101000004040000040400000,0xf000000000000f0f0000000000000,0x80080000800000008000000000000000,0x44004400000000004400440000000000,0x80088000800000008000000000000000,0x40040000400000004000000000000000,0x20082000200000000000000000000000,0x20200000202000002020000020200000,0x40100000401000004010000040100000,0x80080000800800002002000020020000,0x80008000800000008000000000000000,0x40044000400000004000000000000000,0x55540000550000004400000000000000,0x8080000080800002020000020200000,0x80008000200000008000000000000000,0x41004000000000004000000000000000,0xa000aa00aa00a0000000000000000,0x5040000000000000400000000000000,0x5500550000000000,0x5050000000000000505000000000000,0x2080000020000002000000000000000,0xa0a0000000000005050000000000000,0xa080000000000004000000000000000,0xfffcf0f0ff000000ee00000000000000,0x80008000200020008000800020002000,0x40000500500004004000050050000,0x5040000000000004000000000000000,0x480000000000004800000000000000,0x20082008200820082008200820082008,0x20082000200000002000000000000000]
def wb8 : Array (BitVec 128) := #[0x55005000000005005500500000000,0x12001200120012001200120012001200,0x12001000120000000200000000000000,0x20200000200000002000000000000000,0x5050505000000000000000000000000,0xa0020000a00200000000000000000000,0xa0000000000000a00000000000000,0xf0c00000f000000e000000000000000,0x40044000400000000000000000000000,0x5050000000000005050000000000000,0x40044000000000004000000000000000,0x20002000200020008000800080008000,0x50000500500005005000050050000,0x10100000100000004000000000000000,0x8000000080000a00a0000a00a0000,0xf0f00000f0f0000f0f00000f0f00000,0x44444444000000000000000000000000,0x80008000800080002000200020002000,0xff00ff00ff00ff000000000000000000,0x50050000000000005005000000000000,0x55005500000000000000000000000000,0x20002000200000008000000000000000,0xff00ff00ff00ff00,0xa000a000000000000000000000000000,0x80080000800000002000000000000000,0x80088000800000000000000000000000]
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
    if i<256 then
     wb7[(i-224)]?
    else
     wb8[(i-256)]?
def w (i : Nat) : BitVec 128 := (wordsGet i).getD 0
def lb0 : Array Nat := #[1,5,9,13,17,21,25,29,33,37,41,45,49,53,57,61,65,69,73,77,81,85,89,93,97,101,105,109,113,117,121,125]
def lb1 : Array Nat := #[129,133,137,141,145,149,153,157,161,165,169,173,177,181,185,189,193,197,201,205,209,213,217,221,225,229,233,237,241,245,249,253]
def lb2 : Array Nat := #[257,261,265,269,273,277,281,285,289,293,297,301,305,309,313,317,321,325,329,333,337,341,345,349,353,357,361,365,369,373,377,381]
def lb3 : Array Nat := #[385,389,393,397,401,405,409,413,417,421,425,429,433,437,441,445,449,453,457,461,465,469,473,477,481,485,489,493,497,501,505,509]
def lb4 : Array Nat := #[513,517,521,525,529,533,537,541,545,549,553,557,561,565,569,573,577,581,585,589,593,597,601,605,609,613,617,621,625,629,633,637]
def lb5 : Array Nat := #[641,645,649,653,657,661,665,669,673,677,681,685,689,693,697,701,705,709,713,717,721,725,729,733,737,741,745,749,753,757,761,765]
def lb6 : Array Nat := #[769,773,777,781,785,789,793,797,801,805,809,813,817,821,4098,4102,4106,4110,4114,4118,4122,4126,4130,4134,4138,4142,4146,4150,4154,4158,4162,4166]
def lb7 : Array Nat := #[4170,4174,4178,4182,4186,4190,4194,4198,4202,4206,4210,4214,4218,4222,4226,4230,4234,4238,4242,4246,4250,4254,4258,29284,29292,29296,29300,29304,29308,29348,29356,29360]
def lb8 : Array Nat := #[29364,29372,29380,29388,29396,29404,29408,29424,29508,29636,29800,29804,29816,29820,29864,29868,29880,29884,29896,29900,29912,29916,29920,29924,29936,30316,30328,30440,30448,30532,30660,31284]
def lb9 : Array Nat := #[31292,31300,31348,31356,31364,31412,31420,31428,31436,31444,31452,31472,31684,31864,31868,31928,31944,31952,31960,31964,31968,31984,31988,32068,32076,32196,32372,32380,32436,32444,32460,32476]
def lb10 : Array Nat := #[32504,45120,45152,45156,45160,45168,45172,45176,45280,45296,45344,45360,45376,45380,45384,45392,45404,45668,45680,45684,45808,45860,45872,45892,45900,45920,46184,46200,46408,46708,46716,46924]
def lb11 : Array Nat := #[46952,47152,47168,47216,47220,47224,47296,47344,47408,47416,47424,47432,47440,47468,47552,47668,47676,47684,47732,47740,47796,47812,47924,47932,47940,47948,47956,47984,48068,48248,48440,48456]
def lb12 : Array Nat := #[48464,48472,48500,48756,48764,48948,48956,48972,49016,51344,51348,51352,51376,51408,51472,51584,51588,51592,51596,51616,51860,52100,52368,52376,52616,55344,55440,55472,55480,55488,55536,55600]
def lb13 : Array Nat := #[55608,55616,55680,55688,55712,55716,55724,55744,55860,55868,55988,55996,56004,56116,56124,56132,56196,56204,56240,56260,56504,56632,56712,56736,56744,56756,57012,57020,57140,57148,57228,57272]
def lb14 : Array Nat := #[58568,58584,58588,58696,58712,58760,58792,58816,58820,59076,59084,59092,59096,59100,59212,59224,59276,59332,59336,59600,59608,59632,59728,59736,59840,59844,59848,60116,60244,60632,60760,61664]
def lb15 : Array Nat := #[61680,61856,61864,61888,62192,62404,63728,63936,64452,4259966,4259970,4325502,4325506,4329602,4391038,4391042,4395134,4395138,4399230,4399234,4460690,4460694,4464794,4464798,5509266,6357118,6357122,6422654,6422658,6426754,6488190,6488194]
def lb16 : Array Nat := #[6492286,6492290,6496382,6496386,6557842,6557846,6561946,6561950,6561954,7405694,7405698,7471230,7471234,7475330,7536766,7536770,7540862,7540866,7544958,7544962,7606418,7606422,7606426,7606430,4564586626,4564652158,4564652162,4564656254,4564656258,4568776834,4568842366,4568842370]
def lb17 : Array Nat := #[4568850562,4572905602,4573036670,4573036674,4573040770,4577099902,4577099906,4577165438,4577165442,4577169538,4742856183938,4742923358338,4742927556738,4747214127230,4747222524034,4751509094526,4751513292930,4755741085826]
def labelsGet (i : Nat) : Option Nat :=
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
  if i<416 then
   if i<352 then
    if i<320 then
     lb9[(i-288)]?
    else
     lb10[(i-320)]?
   else
    if i<384 then
     lb11[(i-352)]?
    else
     lb12[(i-384)]?
  else
   if i<480 then
    if i<448 then
     lb13[(i-416)]?
    else
     lb14[(i-448)]?
   else
    if i<512 then
     lb15[(i-480)]?
    else
     if i<544 then
      lb16[(i-512)]?
     else
      lb17[(i-544)]?
def hints (enc i : Nat) : Nat := (labelsGet ((enc >>> (i * 10)) % 1024)).getD 0
def vb0 : Array View := #[
⟨w 83,⟨14,by decide⟩,w 207,[w 32,w 38,w 61],3,hints 0x12f4b5365f52f4b536⟩,
⟨w 275,⟨48,by decide⟩,w 210,[w 40,w 132,w 95],3,hints 0x5354c136701354c136⟩,
⟨w 85,⟨66,by decide⟩,w 264,[w 61,w 64,w 70],3,hints 0x97f5f9826d57f5f982⟩,
⟨w 45,⟨35,by decide⟩,w 152,[w 47,w 56,w 52],3,hints 0xd3e4f5406ed3e4f540⟩,
⟨w 15,⟨18,by decide⟩,w 231,[w 32,w 40,w 64],3,hints 0x11304b5365f5304b536⟩,
⟨w 17,⟨34,by decide⟩,w 266,[w 38,w 40,w 70],3,hints 0x15304bd366d1304bd36⟩,
⟨w 250,⟨13,by decide⟩,w 240,[w 139,w 47,w 118],3,hints 0x193d4e9405c93d4e940⟩,
⟨w 48,⟨19,by decide⟩,w 228,[w 51,w 56,w 36],3,hints 0x1d3e4ed406113e4ed40⟩,
⟨w 209,⟨22,by decide⟩,w 176,[w 32,w 117,w 106],3,hints 0x21324b5365f5324b536⟩,
⟨w 235,⟨17,by decide⟩,w 280,[w 63,w 113,w 36],3,hints 0x25274892b60d274892b⟩,
⟨w 41,⟨67,by decide⟩,w 281,[w 50,w 36,w 52],3,hints 0x2987619886f58761988⟩,
⟨w 267,⟨15,by decide⟩,w 277,[w 91,w 98,w 60],3,hints 0x2d3d4ed405cd3d4ed40⟩,
⟨w 245,⟨48,by decide⟩,w 243,[w 119,w 120,w 69],3,hints 0x3116449177011644917⟩,
⟨w 247,⟨52,by decide⟩,w 248,[w 136,w 88,w 124],3,hints 0x35354c936731354c936⟩,
⟨w 265,⟨52,by decide⟩,w 252,[w 123,w 111,w 69],3,hints 0x39354c936705354c936⟩,
⟨w 171,⟨15,by decide⟩,w 187,[w 121,w 66,w 138],3,hints 0x3d2548d2b6112548d2b⟩,
⟨w 198,⟨40,by decide⟩,w 241,[w 38,w 128,w 130],3,hints 0x41344bd366d1344bd36⟩,
⟨w 197,⟨23,by decide⟩,w 196,[w 137,w 135,w 68],3,hints 0x453f4ed405793f4ed40⟩,
⟨w 79,⟨19,by decide⟩,w 211,[w 42,w 62,w 67],3,hints 0x49284892b5c9284892b⟩,
⟨w 194,⟨13,by decide⟩,w 200,[w 51,w 133,w 122],3,hints 0x4d3c4ed406113c4ed40⟩,
⟨w 81,⟨15,by decide⟩,w 236,[w 51,w 47,w 50],3,hints 0x513d4ed406113d4ed40⟩,
⟨w 201,⟨23,by decide⟩,w 246,[w 96,w 87,w 90],3,hints 0x552a4892b54d2a4892b⟩,
⟨w 78,⟨35,by decide⟩,w 193,[w 66,w 62,w 73],3,hints 0x59284952b6a9284952b⟩,
⟨w 192,⟨15,by decide⟩,w 224,[w 42,w 116,w 102],3,hints 0x5d264892b5c9264892b⟩,
⟨w 273,⟨13,by decide⟩,w 190,[w 63,w 86,w 50],3,hints 0x61254892b60d254892b⟩,
⟨w 82,⟨67,by decide⟩,w 232,[w 60,w 67,w 73],3,hints 0x65795d97b6b5795d97b⟩,
⟨w 233,⟨21,by decide⟩,w 259,[w 42,w 110,w 107],3,hints 0x69294892b5c9294892b⟩,
⟨w 239,⟨21,by decide⟩,w 206,[w 92,w 97,w 68],3,hints 0x6d294892b575294892b⟩,
⟨w 167,⟨14,by decide⟩,w 203,[w 75,w 99,w 104],3,hints 0x712f4b5365952f4b536⟩,
⟨w 234,⟨20,by decide⟩,w 189,[w 32,w 140,w 114],3,hints 0x75314b5365f5314b536⟩,
⟨w 226,⟨22,by decide⟩,w 269,[w 75,w 108,w 105],3,hints 0x79324b536595324b536⟩,
⟨w 9,⟨2,by decide⟩,w 237,[w 83,w 15,w 17,w 85],5,hints 0x7d304bd304b5304bd365f5304bd304b5304bd36⟩
]
def vb1 : Array View := #[
⟨w 6,⟨3,by decide⟩,w 230,[w 81,w 48,w 45,w 41],5,hints 0x813e4f53e4ed3e4f5406113e4f53e4ed3e4f540⟩,
⟨w 254,⟨3,by decide⟩,w 255,[w 101,w 79,w 78,w 82],5,hints 0x852849528489284952b5c92849528489284952b⟩,
⟨w 257,⟨9,by decide⟩,w 258,[w 103,w 65,w 72,w 71],4,hints 0x91073f4ff3dcf941906545073f4ff3dcf941906⟩,
⟨w 144,⟨25,by decide⟩,w 191,[w 18,w 31,w 11,w 23],4,hints 0xc53541d1c41906419064253541d1c4190641906⟩,
⟨w 184,⟨0,by decide⟩,w 154,[w 9,w 4,w 8,w 7,w 5],7,hints 0x18d354c1354bd354c1354b5354c1354bd354c13658d354c1354bd354c1354b5354c1354bd354c136⟩,
⟨w 174,⟨1,by decide⟩,w 147,[w 6,w 0,w 3,w 2,w 1],7,hints 0x2c9d149d284952649d284892349d28495264ad2b5c97349d284952649d284892349d28495264ad2b⟩,
⟨w 185,⟨16,by decide⟩,w 238,[w 27,w 30,w 33,w 10,w 29],6,hints 0x2e516761164491645116429164311644917451175091651516449164511642916431164491745117⟩,
⟨w 204,⟨32,by decide⟩,w 183,[w 22,w 21,w 20,w 10,w 19],6,hints 0x3091663d164491645116439164411644917451176251664916449164511643916441164491745117⟩,
⟨w 271,⟨20,by decide⟩,w 263,[w 28,w 26,w 25,w 44,w 24],6,hints 0x3252b4d52b4a52b4a92b4892b48d2b4a52b4a92b5152b4d52b4a52b4a92b4892b48d2b4a52b4a92b⟩,
⟨w 175,⟨0,by decide⟩,w 249,[w 53,w 54,w 76,w 58,w 55,w 59,w 57],9,hints 0x335064590663d06459064090640d0641106415063f5063f90640106405064090640d0641106415063dd063e1063e9063f1064090640d0641106415063f5063f90640106405064090640d064110641506509064590651506459064090640d0641106415063f5063f90640106405064090640d0641106415063dd063e1063e9063f1064090640d0641106415063f5063f90640106405064090640d064110641506⟩
]
def viewsGet (i : Nat) : Option View :=
 if i<32 then
  vb0[(i-0)]?
 else
  vb1[(i-32)]?
def nb0 : Array Node := #[
⟨0,3,[w 32,w 38,w 61],hints 0x4b5b44b5b55f57d6d5b46d52d5f52d4bd7d4bd7e6d1825f97d5f92f6d12f5f92d4d92f6d5364bd2d4bd7e6d57e⟩,
⟨1,3,[w 40,w 132,w 95],hints 0x4c1e64c1e7701c079de679d30701304d5c04d5c7799c871dc071d357993571d304d93579d364d5304d5c779dc7⟩,
⟨2,3,[w 61,w 64,w 70],hints 0x5f9c35f9c56d5b5715c37157e6d57e5fdb55fdb670db96d9b56d97f70d7f6d97e6097f715825fd7e5fdb6715b6⟩,
⟨3,3,[w 47,w 56,w 52],hints 0x4f5ca4f5d06edbb741ca7413d6ed3d4f9bb4f9be729bf6f9bb6f93e7293e6f93d5013e741404f93d4f9be741be⟩,
⟨4,3,[w 32,w 40,w 64],hints 0x4b5c04b5c35f57d70dc070d2d5f52d4c17d4c17f701825fd7d5fd30701305fd2d4d93070d364c12d4c17f70d7f⟩,
⟨5,3,[w 38,w 40,w 70],hints 0x4bdc04bdc56d1b4715c07152f6d12f4c1b44c1b6701b96d9b46d930701306d92f4d930715364c12f4c1b6715b6⟩,
⟨6,3,[w 139,w 47,w 118],hints 0x4e9bb4e9bc5c9726f1bb6f13a5c93a4f5724f5766ed7b5d9725d93d6ed3d5d93a5013d6f1404f53a4f5766f176⟩,
⟨7,3,[w 51,w 56,w 36],hints 0x4edca4edce61184739ca7393b6113b4f9844f9877298861d8461d3e7293e61d3b5013e739404f93b4f98773987⟩,
⟨8,3,[w 32,w 117,w 106],hints 0x4b5dd4b5de5f57d779dd7792d5f52d4c97d4c981775826057d60532775326052d4d932779364c92d4c98177981⟩,
⟨9,3,[w 63,w 113,w 36],hints 0x489c9489ce60d83739c97392260d2249d8349d877258861d8361d277252761d224ad277392b49d2249d8773987⟩,
⟨10,3,[w 50,w 36,w 52],hints 0x619ce619d06f5bd741ce741866f58661dbd61dbe739bf6f9bd6f987739876f986621877418861d8661dbe741be⟩,
⟨11,3,[w 91,w 98,w 60],hints 0x4edab4edad5cd736b5ab6b53b5cd3b4f5734f5766ad7b5d9735d93d6ad3d5d93b5013d6b5404f53b4f5766b576⟩,
⟨12,3,[w 119,w 120,w 69],hints 0x449df449e3701c078ddf78d1270112459c0459c777dc871dc071d1677d1671d1245d1678d1745912459c778dc7⟩,
⟨13,3,[w 136,w 88,w 124],hints 0x4c9e44c9e5731cc795e479532731324d5cc4d5d1791d2745cc7453579135745324d935795364d5324d5d1795d1⟩,
⟨14,3,[w 123,w 111,w 69],hints 0x4c9e04c9e3705c178de078d32705324d5c14d5c7781c871dc171d357813571d324d93578d364d5324d5c778dc7⟩,
⟨15,3,[w 121,w 66,w 138],hints 0x48daa48dae611846b9aa6b9236112349584495866a98861984619256a925619234ad256b92b49523495866b986⟩,
⟨16,3,[w 38,w 128,w 130],hints 0x4bddf4bde16d1b4785df7852f6d12f4d1b44d1b777db96ddb46dd3477d346dd2f4d934785364d12f4d1b7785b7⟩,
⟨17,3,[w 137,w 135,w 68],hints 0x4edcd4edce5795e739cd7393b5793b4fd5e4fd5f7356057d5e57d3f7353f57d3b5013f739404fd3b4fd5f7395f⟩,
⟨18,3,[w 42,w 62,w 67],hints 0x489ca489ce5c972739ca739225c9224a1724a1797297b5e5725e528729285e5224ad287392b4a1224a17973979⟩,
⟨19,3,[w 51,w 133,w 122],hints 0x4edaa4edad611846b5aa6b53b6113b4f1844f1856a988615846153c6a93c6153b5013c6b5404f13b4f1856b585⟩,
⟨20,3,[w 51,w 47,w 50],hints 0x4edbb4edbd611846f5bb6f53b6113b4f5844f5866ed88619846193d6ed3d6193b5013d6f5404f53b4f5866f586⟩,
⟨21,3,[w 96,w 87,w 90],hints 0x489cd489ce54d53739cd7392254d224a9534a95873559561535612a7352a561224ad2a7392b4a9224a95873958⟩,
⟨22,3,[w 66,w 62,w 73],hints 0x495ca495d06a9aa741ca741256a9254a1aa4a1b1729b26c5aa6c528729286c5254ad287412b4a1254a1b1741b1⟩,
⟨23,3,[w 42,w 116,w 102],hints 0x489bb489bd5c9726f5bb6f5225c92249972499776ed7b5dd725dd266ed265dd224ad266f52b49922499776f577⟩,
⟨24,3,[w 63,w 86,w 50],hints 0x489ba489bd60d836f5ba6f52260d2249583495866e98861983619256e925619224ad256f52b49522495866f586⟩,
⟨25,3,[w 60,w 67,w 73],hints 0x5d9ce5d9d06b5ad741ce741766b5765e5ad5e5b1739b26c5ad6c579739796c5765ed797417b5e5765e5b1741b1⟩,
⟨26,3,[w 42,w 110,w 107],hints 0x489db489dc5c972771db771225c9224a5724a57a76d7b5e9725e92976d295e9224ad297712b4a5224a57a7717a⟩,
⟨27,3,[w 92,w 97,w 68],hints 0x489cb489ce5755d739cb73922575224a55d4a55f72d6057d5d57d2972d2957d224ad297392b4a5224a55f7395f⟩,
⟨28,3,[w 75,w 99,w 104],hints 0x4b59c4b59f5956567d9c67d2d5952d4bd654bd686716d5a1655a12f6712f5a12d4d92f67d364bd2d4bd6867d68⟩,
⟨29,3,[w 32,w 140,w 114],hints 0x4b5d34b5d65f57d759d37592d5f52d4c57d4c58074d826017d6013174d316012d4d931759364c52d4c58075980⟩,
⟨30,3,[w 75,w 108,w 105],hints 0x4b5d44b5d659565759d47592d5952d4c9654c96c7516d5b1655b132751325b12d4d932759364c92d4c96c7596c⟩,
⟨31,5,[w 83,w 15,w 17,w 85],hints 0x3412d6d12d341b55f57d341b56d1b53412d5f52d3492f5f52f3497e6d17e3497e5f57e3492f6d12f3497e4b52d3492f6d52f3492f4b52f3497e6d57e339305f5303397f7017f3397f5f57f33930701303397f4b52d3393070d30339304b5303397f70d7f339b64bd2f3393071530339304bd30339b6715b6⟩
]
def nb1 : Array Node := #[
⟨32,5,[w 81,w 48,w 45,w 41],hints 0x3453b6ed3b345bd61184345bd6edbd3453b6113b3553d6113d355866ed8635586611863553d6ed3d345864ed3b3453d6f53d3453d4ed3d345866f5863613e6113e361877298736187611873613e7293e345874ed3b3453e7393e3453e4ed3e3458773987355be4f53d3553e7413e3553e4f53e355be741be⟩,
⟨33,5,[w 101,w 79,w 78,w 82],hints 0x391226a922391ad5c972391ad6a9ad391225c922381255c925381766a976381765c976381256a9253817648922381256b5253812548925381766b57639d285c92839d797297939d795c97939d28729283917948922391287392839128489283917973979381b14952538128741283812849528381b1741b1⟩,
⟨34,3,[w 166,w 65,w 72,w 71],hints 0x3e55266cf93f559558fd419063f55641d526950767cf9694fd3fcff⟩,
⟨34,3,[w 208,w 65,w 72,w 71],hints 0x69952551543f559558fd558fd3f55641d52695073e4f93fcff3f556⟩,
⟨34,4,[w 103,w 65,w 72,w 71],hints 0x3dd9b3dd9f5455167d9b59cf7544f73f5513f55566d5955551554fd66cfd554f7418fd67d063f4f73f55567d5541d6341da55455169563549075450708d9f67d073dcf741d9f3e4223dcf9695685a1073f4fd41d683fda53f4ff⟩,
⟨35,2,[w 127,w 11,w 125],hints 0x4191a469064713947107469063e506⟩,
⟨35,3,[w 18,w 127,w 11,w 23],hints 0x419cf4210641d0976507469063e506471090951c46906469067451c⟩,
⟨35,2,[w 89,w 109,w 11],hints 0x759064dd06759063e506471397651c⟩,
⟨35,3,[w 89,w 18,w 11,w 23],hints 0x419cf4210609d094e53946d063ed0641d0976507759063e5064711c⟩,
⟨35,3,[w 253,w 31,w 11,w 23],hints 0x419d74210641d097650775d063ed064d5094793546d06745074711c⟩,
⟨35,3,[w 165,w 31,w 11,w 23],hints 0x46dd24751b41d09765074d91b4691b4d51e42535419064711c41dd1⟩,
⟨35,3,[w 18,w 31,w 11,w 125],hints 0x419194650641d09765074b5063e5064d53546506465064e50709507⟩,
⟨35,3,[w 109,w 18,w 31,w 11],hints 0x4b5063e50646d063e10609d074711c7590642106425077650747935⟩,
⟨35,3,[w 18,w 205,w 11,w 23],hints 0x419cf4210641d09765074b5064d5094793546d063ed06745074711c⟩,
⟨35,3,[w 262,w 18,w 11,w 23],hints 0x4b5da4e12d4d509479354d9364d5d741dd942507419064711c74507⟩,
⟨35,3,[w 18,w 31,w 168,w 11],hints 0x739064b5063e50641d097650746d063e1064d50947935745074711c⟩,
⟨35,3,[w 142,w 18,w 31,w 11],hints 0x7690741dcf749354d5d7745074711c4190641dd941d094d51e4d509⟩,
⟨35,4,[w 18,w 31,w 11,w 23],hints 0x41909419ce0c1ce73909421060bd0641dd541dd942509765d576507425070b92d4b5074190641d2d3e42d419064d42c4d5d1425097442b47935425350a91946d35419064d5193e02941906744287453541d074d426471d141d1c⟩,
⟨36,4,[w 15,w 115,w 4,w 7,w 5],hints 0x4b5a06812d4c1a368d304b5304c1c358d695a52d33d2d5a9304d59e71d354b5354d5a04c1354d5a34d56933935⟩,
⟨36,4,[w 126,w 15,w 4,w 7,w 5],hints 0x4b56359d2d4c16d58d304b5304c1c34d563595354b5354d5a04c1354d5a3679695a52d6812d68d305a9305a5355f935⟩,
⟨36,4,[w 15,w 46,w 12,w 7,w 5],hints 0x4b5a06812d58d636852d68d2d4c1695a5304b5304c1694c16a5a5304d5c771d354b5354d5a04d5a3349354c1354d569⟩,
⟨36,5,[w 15,w 46,w 4,w 7,w 5],hints 0x4b59c4b5a058d636819c59d2d58d2d3396358da3701a368d6358c34701c03392d4b5a370da368d2d4b4cf70dc30cd6358d69671695a5635a4326719e5a52d4b4cf681a033d2d4b56968169338cf4c16968d304d57d4d5c758d6371d7d5953558d3533d2d4b535681354d52d4d4cf681a071cd271d3568d354d4ce4d5c768da371cce4bd355a5354d4ce4d5c75a569⟩,
⟨36,4,[w 160,w 4,w 8,w 7,w 5],hints 0x4b56359d2d58d695a59e4b5a04b5694c16a5a9304b5304c16a5a5304c1a34d563595354b5354d5a04bd354c1354d56b⟩,
⟨36,4,[w 15,w 12,w 4,w 49,w 7],hints 0x5a52d70d2d4b5304c1c34c1c05a5306812d6812d5a5635a59e5a9304b5354d5a04d56971d354c1354d5c74d59e34935⟩,
⟨36,5,[w 15,w 12,w 4,w 8,w 7,w 5],hints 0x12d681a04b5c05a5690dd2d6812d5a530700ce4b5304c1c35a5304c03458d636812d6812d5a4cf5a4325a9304d5c771d354b5354d5a04bd354c1354d5c74d43634935⟩,
⟨36,4,[w 129,w 15,w 4,w 7,w 5],hints 0x4b5a06812d5b56d5a9c04b5c34b56a4d59e71d354b5354d5a05fd354d56b679695a5634b5c34b5694c1304d5c74d569⟩,
⟨36,5,[w 15,w 4,w 49,w 7,w 5],hints 0x4b59e4b5a033da06819e6812d33d2d33ccf58d69679695a5c35a4cf4b52d33dc370d694b52d4c19e4c16a3416a5a99e5a9300dd305a92d4b53070d304c12d4c16a70d6a4c1694c16a0e56a5a9695a9300c9304d4d24d5c76799e71cd071d356793533d2d4b535681354d52d4d4cf681a04d4ce4d5c75a56971cce71d355a53571d304c1355a9354d5304d5c75a96b⟩,
⟨36,6,[w 15,w 4,w 8,w 7,w 5],hints 0x33d2d6712d33da058d6333da06716733d2d58d2d33ccf58d6333d696716933d6958d6933c3a6719e33d694b52d33ccf681a033ccf4b52d33d69681693393058d303416a7016a3396a58d6a0e130701303396a4b52d33d3070d30339304b53033d6a70d6a339a35a56933d3033d30339305a53033da30d5a3349355f535341c758d63341c75f5653493558d3533ccf4b52d33d356813533d354b53533ccf681a0338ce3392f339355a535349c74c130339355a935339354c135349c75a96b⟩,
⟨36,4,[w 17,w 131,w 4,w 8,w 5],hints 0x4bd695a52f4c16b5ad304bd304c1c566d676812f33d2f689304d56771d354bd354d5694c1354d56b4d5a03b535⟩,
⟨36,4,[w 94,w 17,w 4,w 8,w 5],hints 0x4bd695a52f4c16b5ad304bd304c1c54d59b671354bd354d5694c1354d56b59d675a52f5a52f5ad305ad30681356d535⟩,
⟨36,4,[w 17,w 43,w 12,w 8,w 5],hints 0x4bd695a52f5996b5a52f5ad2f4c1a0681304bd304c1694c16b681304d5c771d354bd354d5694d56b34d354c1354d5a0⟩,
⟨36,5,[w 17,w 43,w 4,w 8,w 5],hints 0x4bd654bd6966d695a5655a52f66d2f339655996b7016b5ad655ac3e701c03392f4bd6b7156b5ad2f4bccf715c50f59b66da0595656819b59c3c595676812f4bccf5a56933d2f4bda05a5697eccf4c1a05ad304d5b44d5c75956571db4671355953533d2f4bd355a5354d52f4d4cf5a56971cd371d355ad354d4ce4d5c75ad6b71ced4b535681354d4ed4d5c7681a0⟩
]
def nb2 : Array Node := #[
⟨36,4,[w 202,w 4,w 8,w 7,w 5],hints 0x66d6559d674bd695a52f5a52f4bd694c16b5ad305ad304c16b4bd304c1a24d565671354b5354bd354d5694c1354d56b⟩,
⟨36,4,[w 17,w 12,w 4,w 8,w 39],hints 0x4bda07152f4c1c0681304bd304c1c559d9b681675a52f5a52f5ad304d5a071d354bd354d5694c1354d5c74d56734d35⟩,
⟨36,5,[w 17,w 12,w 4,w 8,w 7,w 5],hints 0x1c0681a01052f5a5694bd694bd2f5a530700ce681304c03e4bd304c1c559565680cf6803c5a52f5a52f5ad304d5c771d354b5354bd354d5694c1354d5c74d44034d35⟩,
⟨36,4,[w 134,w 17,w 4,w 8,w 5],hints 0x4bd695a52f59da659dc04bdc54bda24d56771d354bd354d5696d9354d5a359da059d9b4bdc54bda04c1304d5c74d5a0⟩,
⟨36,5,[w 17,w 4,w 8,w 39,w 5],hints 0x848cf66da059d674bd674bd6933d695a5675a52f33d2f4bccf4bdc5681a0714cf7152f6812f4c1674c16b3416b5ad675ad30105304c1a04c1a210da2689a0689300f1306892f4bd30715304c12f4c1a2715a24d4d34d5c759d6771cd071d3559d354d4ed4d5c7681a071ced71d356813533d2f4bd355a5354d52f4d4cf5a56971d304c1355ad354d5304d5c75ad6b⟩,
⟨36,6,[w 17,w 4,w 8,w 7,w 5],hints 0x33ccf66d9b33da05956533da066d6733c445956733d2f5952f33d6966d6933d695956933d2f66d2f33d6933d6933d2f6812f33d2f33d2f33d696816933930595303416b7016b3396b5956b10930701303396b6816b33d3033d30339306813033d6b0fd6b339a24bd2f33d3071530339304bd3033da2715a234d356d135341c759565341c76d19c34d35595353b4ed3b52d3b5356813533ccf4bd2f33d355a53533d354bd3533ccf5a56934dc74c130339355ad35339354c13534dc75ad6b⟩,
⟨36,4,[w 256,w 9,w 4,w 8,w 5],hints 0x4bd685a12f4c16a5a9304bd304c1a24d563595354bd354d5694c1354d56b4b56359d2d4bd2d4bd684c12d4c16a4d52d4d5a0⟩,
⟨36,5,[w 9,w 115,w 4,w 8,w 7,w 5],hints 0x4b59f67d2d4bd9b6792f4b52f4bd9f4c1a2689304b5304c1c34bd304c1a258d631192d33d2d5a12f5a9304d59b671354b5354d5a04bd354d4324c1354d5a34d4ea3b535⟩,
⟨36,5,[w 126,w 9,w 4,w 8,w 7,w 5],hints 0x4b56359d2d4bd6158d2f4b52f4bd9f4c16258d304b5304c1c34bd304c1a24d563595354b5354d5a04bd354d4334c1354d5a366d6367d2d67d2d7152f5a12f689305a93071d3571d35⟩,
⟨36,4,[w 9,w 46,w 12,w 49,w 7],hints 0x70d2d7152d6992d6892d58d6369da24b5304c19f4c1688b5304c16a679304b5354d5a04d5c771d354d5a268d354c1354d5c7⟩,
⟨36,5,[w 9,w 46,w 12,w 8,w 7,w 5],hints 0x4b59f67d2d701c5714494b59f4b59f58d6367d2d6892d689c569da24c1c0341304b5304c19f4bd304c16a865304d5c771d354b5354d5a0715354d4344d5a268d354c1354d5c7⟩,
⟨36,5,[w 9,w 46,w 4,w 49,w 7,w 5],hints 0x4b59f67d2d58d6370d2d7152d675a2688494b5a24b5c3689c569da24bd9b6792f4b52f4bd9f4bd688792f4c1304d59b671354b5354d5a04d5c771d356d9354d5a34bd354d5c7⟩,
⟨36,6,[w 9,w 46,w 4,w 8,w 7,w 5],hints 0x12d66d2d67d6358d9f66d674b5634b4cf58d637159b66dc558d6312d9b66ccf4b52d7159f67dc54b52d33d9f67cce58d63689c0689a258d63129c0700ce4b52d689c3689a24b52d33dc370da2339a233dc5714ce339a71216358cd066d9b3416358c4766d9b33d2d4b4cf67d9f33d2d4b4cf67d9f824ce4bced7152f7e4cf4c0ed689304d57d4d5c758d6371d7d5953558d357a52d4b53567d354d52d4d4cf67da07a5c5715357a5354d5c54d4cf7a43571db66d935689354d5b64d5c7689a371ced71d357a5354d4ed4d5c77a5c7⟩,
⟨36,4,[w 268,w 9,w 4,w 7,w 5],hints 0x4b56359d2d4c16a5a9304b5304c16a4d563595354b5354d5a04c1354d56b4bd685a12f4b52f4bd684c12f4c1a24d52f4d569⟩,
⟨36,5,[w 9,w 131,w 4,w 8,w 7,w 5],hints 0x4b56359d2d4bd685a12f4b52f4bd684c16a5a9304b5304c16a4bd304c1c566d6367d2d1352f33d2f689304d563595354b5354d43c4bd354d5694c1354d56b4d4ea3b535⟩,
⟨36,5,[w 94,w 9,w 4,w 8,w 7,w 5],hints 0x4b59966d2d4bd685a12f4b52f4bd684c16a5a9304b5304c16a4bd304c1c54d59b671354b5354d43d4bd354d5694c1354d56b58d6370d2d67d2d5a12f5a12f5a9305a93071d3571d35⟩,
⟨36,4,[w 9,w 43,w 12,w 8,w 39],hints 0x4bdc57152f5a99b5b96a5b52f5a92f4c19f8bd304bd304c1684c16a59d304d5c771d354bd354d5694d56a5ad354c1354d5c7⟩,
⟨36,5,[w 9,w 43,w 12,w 8,w 7,w 5],hints 0x701c370c504bd685a12f5a12f4bd6858d6a5a9c35b96a5a12f5a92f4c1c0341304b5304bd304c1684c16a86d304d5c771d3570d354d43e4bd354d5694d56a5ad354c1354d5c7⟩,
⟨36,5,[w 9,w 43,w 4,w 8,w 39,w 5],hints 0x66d634bd685a12f4bdc57152f5996a5a8505a9c35b96a4bd6a4bdc54b56359d2d4b59f8892d4bd2d4bd684c1304d563595354d5c771d354bd354d5695fd354d56b4b5354d5c7⟩,
⟨36,6,[w 9,w 43,w 4,w 8,w 7,w 5],hints 0xcf66d9b70d6358dc366d9b1496358d2f58d2f5a19b5a16858d684bd9b4bd6870d684bccf4bd2f70d2f5a0cf5a0ce58d635a9c05a96a58d6a145c07016a3396a33dc370cce3396e3392f4bd6a7156a5a92f4bccf715c513d9b66cd058d633419b66c4e58d6382cce4b4ed70d2d33d2f4bccf5a16833d2f4bccf5a1687eccf4c0ed5a9304d57d4d5c758d6371d7d5953558d357adc370d357ad354d5c34d4cf7ac3f7ad2f4bd355a1354d52f4d4cf5a16971d7f5fd355a9354d57f4d5c75a96b71ced71d357ad354d4ed4d5c77adc7⟩,
⟨36,3,[w 170,w 4,w 8,w 5],hints 0x4bd695a52f4c16b5ad304bd304c1a34d567681354bd354d5694c1354d56b⟩,
⟨36,4,[w 4,w 172,w 8,w 7,w 5],hints 0x4b56359d2d4bd9c58d2f4b52f4bda04d56558d35151354d52d5a5354c16a5a9304b5304c16a4bd304c1a34d56b4d530⟩,
⟨36,3,[w 251,w 4,w 7,w 5],hints 0x4b5656812d4c16b5ad304b5304c16b4d5695a5354b5354d5694c1354d5a3⟩,
⟨36,4,[w 4,w 173,w 8,w 7,w 5],hints 0x4b56566d2d4bd695a52f4b52f4bd694d56566d3568135159354d52f4c16b5ad304b5304c16b4bd304c1a24d5a34d530⟩,
⟨36,5,[w 93,w 4,w 8,w 7,w 5],hints 0x4b59b4b5a058d636819b59d2d58d2d4bd634bd6966d695a5635a52f66d2f5a52d4b52f6812f4bd2d4bd69681694c1634c16a7016a5a9635a930701305a92d4b53070d304c12d4c16a70d6a6892f4bd30715304c12f4c1a2715a24d5c04d5c758d6371dc05953558d3515d2d4b535681354d52d4d440681a01552f4bd355a5354d52f4d4365a56971d304c1355a9354d5304d5c75a96b⟩,
⟨36,5,[w 93,w 12,w 4,w 8,w 7,w 5],hints 0x12d681a04b52f5a5694bd2d4bd2f5a530700ce4b5304c1c34bd304c1c558d636812d6812d5a52f5a52f5a9304d5c771d354b5354d5a04bd354d5694c1354d5c73b535⟩,
⟨36,5,[w 159,w 9,w 4,w 8,w 7,w 5],hints 0x4b59f67d2d585685a19b4b59f4b5684c1a2689304b5304c1c35a1304c1a24d59b671354b5354d5a05f9354d5694c1354d5a37019b58d634b59f4b59f4bd2f4c1a24c16a4d4ed4d436⟩,
⟨36,5,[w 178,w 9,w 4,w 8,w 7,w 5],hints 0x6656367d634bd685a12f5a12f4bd684c16a5a9305a9304c16a4bd304c1c54d563595356d5354d5a04bd354d5694c1354d56b7016366d634b52d4bd684bd684c16a4c16a4d4ed4d440⟩,
⟨36,5,[w 9,w 12,w 4,w 49,w 8,w 7],hints 0x4b52f4bd9f70d2d70d2d5a12f4b5304c1c34bd304c0494c1c03393067d2d67d2d66d2f6792f58d638959b5a9304b5354d5a04bd354d4374d5c771d354c1354d5c74d59b67135⟩,
⟨36,5,[w 9,w 12,w 4,w 8,w 39,w 7],hints 0x67d2d4b52f4bd684bdc57152f4b5304c0504c1c0339304bd304c1c558d2d59d2d58d9b89d635a12f5a12f5a9304b5354d4414d5c771d354bd354d5694c1354d5c74d56359535⟩,
⟨36,6,[w 9,w 12,w 4,w 8,w 7,w 5],hints 0x12d7012d67cd067d9f7019f4b45d4b52f7012f5a0d05a168701684bc5c4bd684b52d4bd9f4bd2f4b52f5a19f5a13033930341c0700ce338ce3392d4b53070d304c12d4c05170dc33392f4bd30715304c12f4c04a715c5838ce58ced7016316d9f67ccf4b52d33d9f67c4e4b52d169685a0cf4bd2f33d685a0474bd2f7f8d05a8ed4c1304d5c04d5c77b9c771dc071d357b9357b92d4b53567d354d52d4d44267da07b92f4bd355a1354d52f4d4385a16971d304c1357b9354d5304d5c77b9c74d4ed4d4597b8587b8ed3b5357b935⟩,
⟨36,5,[w 129,w 9,w 4,w 8,w 7,w 5],hints 0x4b59f67d2d4bd9b6792f4b52f4bd9f5896a5a9c04b5c34b56a4bd6a4bdc54d59b671354b5354d5a04bd354d4395fd354d56b66dc058d634b5c34b5c34bdc54bd684c1304d5c74d5c7⟩
]
def nb3 : Array Node := #[
⟨36,6,[w 9,w 4,w 49,w 8,w 7,w 5],hints 0x12d66d2d67ccf67d9f66d9f4b4cf4b52f33d2f3419b66ccf33d9e33d2d4b52f67d2f4bd2d4bccf67d9f840cf58ced66d6333dc370ccf4b52d33dc370ccf4b52d800d05a0ed4bd2f4c19b4c16a3416a5a99b5a930171305a92d4b53070d304c12d4c16a70d6a6892f4bd3033d304c12f4c1a212da24c0ce4c16a17d6a5a8ce5a93011d304d5b44d5c766d9b71db46713566d357c12d4b53567d354d52d4d4cf67da07c12f4bd357c1354d52f4d4cf7c03a4d4ed4d5c77c1c771ced71d357c13571d304c1355a9354d5304d5c75a96b⟩,
⟨36,5,[w 134,w 9,w 4,w 8,w 7,w 5],hints 0x4b56359d2d4bd685a12f4b52f4bd6858da258dc04b5a24b5c34bdc54bda24d563595354b5354d4434bd354d5696d9354d5a358dc058d9b4b5c34b59f4bdc54bdc54c1304d5c74d5c7⟩,
⟨36,6,[w 9,w 4,w 8,w 39,w 7,w 5],hints 0x12d33d2d3416358ccf33d67848cf66ced58d63808d067ced4b52d4bd634bd6833d685a1635a12f33d2f5a12d4b52f33d2f4bd2d4bd6833d684bccf4bdc533dc5714cf7152f33d2f4c1634c16a3416a5a9635a930175305a92d4b53033d304c12d4c16a1496a4c0ce4c1a2185a2688ce68930139306892f4bd30715304c12f4c1a2715a24d57d4d5c758d6371d7d5953558d357c92d4b5357c9354d52d4d4cf7c8444d4ed4d5c77c9c771ced71d357c9357c92f4bd355a1354d52f4d4cf5a16971d304c1355a9354d5304d5c75a96b⟩,
⟨36,7,[w 9,w 4,w 8,w 7,w 5],hints 0x33d2d66d2d3419f58d6333d9f66d671892d58d2d33d2f58d2f3416866d6833d6858d681812f66d2f33d684b52d33d2f67d2f33d2f4b52f33d6867d683393058d303416a7016a3396a58d6a17930701303396a4b52d33d3070d30339304b53014d6a70d6a339a24bd2f33d3071530339304bd30131a2715a23b5355f5353b5c758d633b5c75f5653b53558d353b4ed4b52d3b53567d353b5354b5353b44567da03b4ed4bd2f33d355a135339354bd353483b5a169339c74c130339355a935339354c135339c75a96b⟩,
⟨37,3,[w 157,w 0,w 3,w 2],hints 0x48d264997748d284a179499284a1b15cd236b9235dd265dd265e5285e528⟩,
⟨37,4,[w 0,w 164,w 3,w 2,w 1],hints 0x6ad736b9735cd775ddab5ddae74177191737457348d234992649d795e5275e52749d795dd2749db14a12849d79⟩,
⟨37,4,[w 182,w 0,w 3,w 2,w 1],hints 0x48d736ad235cd775ddab48d2048d7749d795e52748d2749d795dd2749db16ad736ad736b92374177499266c5274a128⟩,
⟨37,3,[w 179,w 0,w 3,w 1],hints 0x499775dd264a1795e528499284a1b148d736b92349923499774a1234a179⟩,
⟨37,4,[w 0,w 261,w 3,w 2,w 1],hints 0x48dae6b923499ab7412648d26499ae5cd7319d23745235dd264a1785e12848d284a178499284a1b14a1795e128⟩,
⟨37,4,[w 180,w 0,w 3,w 2,w 1],hints 0x48d736b923499705cd2648d26499ae4a1785e12848d284a178499284a1b16ad736b9236b923741265dd266c5285e528⟩,
⟨37,4,[w 0,w 80,w 16,w 2,w 1],hints 0x6ad736b973729737417348d235cd775ddab5ddae74577499267457749d785e1275e12749d785e12749d784a12849db1⟩,
⟨37,4,[w 0,w 80,w 13,w 2,w 1],hints 0x48dae6b9235cd737392374123499ab7452648d26499ae499777452649d785e12748d2749d7849d785e1274a12849db1⟩,
⟨37,5,[w 0,w 80,w 3,w 2,w 1],hints 0x48dab48dae5cd736b9ab6b9235cd23355735cdd06adab741735cc6b6adab3552348dd06b9ae7412348c6a6b9ae1a5735cdd16adab745735cc686adab1992348dd16b9ae7452348c656b9ae828d4499d17412649d7349d78729785e1735e127729275e12348d277392749d2349d78739786c4d46c5277412749cd449db1741b16c4ee4a1277452849cee49db1745b1⟩,
⟨37,4,[w 177,w 0,w 3,w 2,w 1],hints 0x6ad736b973499ab5cd2648126499ae49d795e5275e52749d794992749db15cdab5cdab739ae48d235dd265e5274a128⟩,
⟨37,3,[w 186,w 0,w 2,w 1],hints 0x48d736b9234a1795e52848d284a179499775dd2648d26499774a1264a1b1⟩,
⟨37,4,[w 0,w 162,w 3,w 2,w 1],hints 0x48d7373923499775dd2648d26499776ad736b9231b926745264a1795e52848d284a179499284a1b04a1b16c128⟩,
⟨37,4,[w 148,w 0,w 3,w 2,w 1],hints 0x48da96ad23499775dd2648d26499774a1795e52848d284a179499284a1b05cd73739236b9235dd265dd265e5285e528⟩,
⟨37,4,[w 0,w 77,w 16,w 3,w 1],hints 0x5cd775ddab7297373973499266ad736b9736b9777457748d23745ae49d795e5275dd2749db05e52749d794a12849d79⟩,
⟨37,4,[w 0,w 77,w 3,w 14,w 1],hints 0x6ad73499775dd26499d07412648d737452348dae74523499234997749d795e52749db06c1274992749db04a12849d79⟩,
⟨37,5,[w 0,w 77,w 3,w 2,w 1],hints 0x345ab6adce5cd73739ab6ac725cd7349973499776ad775dd735dd266ad265ddce5dd2634526499ce499771c5771c1ab6add15cd73745ab6ac6f5cd73830d448dd1739231b526499d15dd7774526498655dd7749d7349d79729795e5735e527729275e4d45e5277392749cd149d79739796c126499277412749d2649db0741b05e4ee4a1277452849cee49d7974579⟩,
⟨37,4,[w 270,w 0,w 3,w 2,w 1],hints 0x48dae6b9235c1775ddab48dae48d774a1785e12848d284a1785dd284a1b1729ab5cd7348dae48dae499264a1784a179⟩,
⟨37,4,[w 150,w 0,w 3,w 2,w 1],hints 0x6a5736b973499775dd265dd26499774a1795e5285e5284a179499284a1b0729736ad7348d2349977499774a1794a179⟩,
⟨37,4,[w 0,w 84,w 13,w 3,w 2],hints 0x48d26499ae73923739235dd266b9236b9236ad26745265cd73745ab48d284a178499284a1b04a1785e1284a1795e128⟩,
⟨37,4,[w 0,w 84,w 3,w 14,w 2],hints 0x6b92348d2649977499d0741265cd23745235cdab745735dd265dd2648d284a1784a1b06c128499284a1b04a1795e128⟩,
⟨37,5,[w 0,w 84,w 3,w 2,w 1],hints 0x48dca48dae361ae6b9ca6b9231dd23499ca49977361775ddca5dd261d9265dd2348d266b92649923499776b97783cd45cdd1729731d5ae6b9d148d23745ae6b86f48d231d1775ddd149926745775dc68499264a0d44a178729785e0d45e128729285e12348d28739284a1234a178739786c12649928741284a1264a1b0741b04a0ee4a178745795e0ee5e12874528⟩,
⟨37,5,[w 74,w 0,w 16,w 3,w 2,w 1],hints 0x1ab5cdae5cd735dd776ad776b8d1729737297348d234992649d785e1275e12749d785dd2749db05e12749d7872973745731c5ae745ae1a97774577195d1744d44a128⟩,
⟨37,5,[w 74,w 0,w 13,w 3,w 2,w 1],hints 0x1236b9ae48d266acd548d26499ae5cd7373923739235dd2649d785e12748d2749d784992749db049d785e1271d9ab745ab73923745231ad26745261a1d1744d44a128⟩,
⟨37,5,[w 74,w 0,w 3,w 14,w 2,w 1],hints 0x1235ccd16ad736b923499775dd2648d2649977499d07412649d785e12748d2749d7849db06c1274992749db01dd73745731c923745231bdd1744d474126745264a128⟩,
⟨37,6,[w 74,w 0,w 3,w 2,w 1],hints 0x345236ad23361ae5cd73345ae6adae1ed235cd23355265cd26361776ad77355775cd771e9266ad263557748d23345266b9263452648d261e5776b977351275cd273517872978351785cd7835127729273517848d2334527739273452748d273517873978351b04992635127741273512749927351b0741b035078729ca351d15cd73351d1729d1350d45cd7335073739ce345d148d23345d1739d1350d448d233506c741d0351d149926351d1741d1350d4499263b8ee3b9283b9d149d28⟩,
⟨37,4,[w 100,w 48,w 0,w 2,w 1],hints 0x489726b92249d785e1274892749d78611725cd734ed2248d234f9274a128499775dd26489264997749d2649db14993d3b926⟩,
⟨37,5,[w 48,w 0,w 3,w 14,w 2,w 1],hints 0x1225c8d16ad726b922499775dd2648926499774987d3552649d785e1274892749d7849db16c5274992749db1611725cd734ed2248d23355d1744d94f5264f9274a128⟩,
⟨37,6,[w 48,w 0,w 3,w 2,w 1],hints 0x345226ad22361ae5c972345ae6adae1f9225c922355265c926355776ad77355775c977355266ad263557748922345266b9263452648926355776b977385275c9273617872978361785c97839527729273857848922345277392734527489273957873978355b14992635527355273552749927355b1395b1354d561184355d15c972355d161173354d95c973354d54ed3b345d148922345d14ed23354dd489233b8ee3b93d3b9d149926355d14f93e354d449d27354d44f928355d149d28⟩
]
def nb4 : Array Node := #[
⟨37,4,[w 112,w 45,w 0,w 3,w 1],hints 0x495775dd2549d795e5274952749db06ed736ad734f525499264f9274a12848d736b923495234957749d2349d7948d3b3b923⟩,
⟨37,5,[w 45,w 0,w 13,w 3,w 2,w 1],hints 0x1236b9ae48d256a8d548d25495ae5cd7320123345235dd2549d795e52748d2749d794952749db049d795e5276edaa6adab4ed234f52549926345d1744d94f9274a128⟩,
⟨37,6,[w 45,w 0,w 3,w 2,w 1],hints 0x345236a923345ae5cd73345ae6a9ae345235cd23355255cd25361776a977355775cd77205256a9253457748d23345256b9253452548d25345776b977351275cd273617972979351795cd7937527729273457948d2334527345273452748d273457937579351b04952535527741273512749527375b0741b0344d16edbb345d15cd73345d16edab344d95cd733b8ee3b93b3b9d148d23344d14f53d345d149525345d14f526344dd49526345d14f93e344d449d27344d14f928345d149d28⟩,
⟨37,4,[w 141,w 41,w 0,w 3,w 2],hints 0x48d264997648d284a178499284a1b06f5236b923619265dd2661d285e5285cd236b5235d9265d9265e1285e1285cd843b973⟩,
⟨37,5,[w 41,w 0,w 16,w 3,w 2,w 1],hints 0x1ab5cdad5cd735d9766ad766b4d120d733617348d23499264a1785e1285e1284a1785d9284a1b05e1284a178611736f5ad6b9ae619765dd77361d1744d961d285e528⟩,
⟨37,6,[w 41,w 0,w 3,w 2,w 1],hints 0x345236ad23361ad5cd73345ad6adad361235cd23355265cd26361766ad76355765cd76361266ad263557648d23345266b5263452648d26211766b576361285cd283617836178361785cd7836128365283657848d2334528739283452848d283657873978365b04992635528741283552849928365b0741b03b8ee3b9843b9d15cd73360d86f5bd345d148d23345d16f5ae360d948d23360d861986355d149926355d161977360d949926361d161d87360d44a128360d461d79361d14a128⟩,
⟨37,4,[w 188,w 6,w 0,w 3,w 2],hints 0x48925495764892749d784952749db04ed2248d234f525499264f9274a1285c9226b5225d9255d9255e1275e1275c9845cd73⟩,
⟨37,5,[w 6,w 158,w 0,w 3,w 2,w 1],hints 0x6a9726b5725c9765d9aa5d9ad741765c9785e1ca5e1b06c1785d9785e1b02197236172489224952549d27611725cd736f5ad6b9ae619765dd7761d785e579744dd3b9d1⟩,
⟨37,5,[w 156,w 6,w 0,w 3,w 2,w 1],hints 0x489726a9225c9765d9aa4891f489765c9785e1ca48921489785d9785e1b0611725cd734ed2248d23619765dd7761d785e5796a9726a9726b52274176495256c17849d27744ee744dd⟩,
⟨37,4,[w 151,w 6,w 0,w 3,w 1],hints 0x495765d92549d785e1274952749db0611725cd734f525499264f9274a128489726b522495224957649d2249d784893b48d23⟩,
⟨37,5,[w 6,w 145,w 0,w 3,w 2,w 1],hints 0x489ad6b522495aa7412548925495ad49db06c1274892749dce4952749db05c97222522345225d9255e1276edaa6adab4ed2248d234f525499264f9274a128744d93b9d1⟩,
⟨37,5,[w 146,w 6,w 0,w 3,w 2,w 1],hints 0x489726b5224956f5c92548925495ad49d715c9274892749dce4952749db0611725cd734ed2248d234f525499264f9274a1286a9726b5226b522741255d9256c1275e127744ee744d9⟩,
⟨37,4,[w 6,w 34,w 35,w 16,w 1],hints 0x72972741726c9726c172489226cdb05ed7b5e1aa495255f17849d278a978611725cd73741d1744dd6f9b06c5b161d785e579⟩,
⟨37,5,[w 6,w 34,w 35,w 3,w 2,w 1],hints 0x6a9726a9725c9aa5c9aa739d07408c6a9726c172489226c1d06cdb05c9785e1aa5e1ce5f1784952549d2786178611725cd73739d1744dd741d1744e56f9b06c5b161d785e579⟩,
⟨37,4,[w 6,w 34,w 37,w 13,w 2],hints 0x73922741226c9226c1225c9726cdb04ad2b49dad49d764b12749d788ad274ed2248d23741d1744d96f9b06c5b14f9274a128⟩,
⟨37,5,[w 6,w 34,w 37,w 3,w 2,w 1],hints 0x489ad6b522729d07408e489ad489ad5c9726b5226c1226c1d06cdb049dca4b1274892749dad4952749d7886927729d1744d94ed2248d23741d1744e56f9b06c5b14f9274a128⟩,
⟨37,5,[w 6,w 34,w 0,w 16,w 2,w 1],hints 0x6a9726b5727297274172489225c9b05c9ca6bdb06c08c6c1d06cdb05c9765d9aa5d9ad34576495258757649d27611725cd736f5ad6b9ae741d1744dd6f9b06c5b1619765dd77⟩,
⟨37,5,[w 6,w 34,w 0,w 13,w 2,w 1],hints 0x489ad6b5225c97273922741226b1b06c08e489b0489ce6c1d06cdb0495aa3612548925495ad4957687d2549d276edaa6adab4ed2248d23741d1744d96f9b06c5b14f52549926⟩,
⟨37,6,[w 6,w 34,w 0,w 3,w 2,w 1],hints 0x1226a9226b5725c9ad6a9ad48972488d55c972741aa6a9d05c972245aa6a8d548922741ad6b5d048922241ad6b4e25c9726c1ca6c1b05c97223dca728e2489226c1ce6c1b048922235ce739b0351b0355d0740d5351b322d725c8d86a9aa361725c88a6a9aa22122488d16b5ad34522488876b5ad828d4494ee741257e8d549cee6c1277a984611d15c972745845ccd95c9737a93b4edd1489227453b48cdd489237a9d0741d17a9d1745d0744d57a8e5745be6f8d46c1b07a9be6c5d16c1b1744ee744e17a8e17a8ee3b9d17a9d1⟩,
⟨37,5,[w 149,w 6,w 0,w 3,w 2,w 1],hints 0x6a9726b572495aa5c92547d25495ad5c9785e1ca5e1b06c17849524495b0611725cd736f5ad6b9ae4f5254992661d785e5795c9aa5c9aa739ad489225d9255e1b049d27744ee744d4⟩,
⟨37,4,[w 195,w 6,w 0,w 2,w 1],hints 0x489726b52249d785e1274892749d78611725cd734ed2248d234f9274a128495765d925489254957649d2549db04953d49926⟩,
⟨37,5,[w 6,w 279,w 0,w 3,w 2,w 1],hints 0x4897273922495765d925489254957649d785e1274892749d784952749dd06a9726b52225125355256c127611725cd734ed2248d234f525499264f9274a128744d93b9d1⟩,
⟨37,5,[w 242,w 6,w 0,w 3,w 2,w 1],hints 0x489a86a922495765d925489254957649d785e1274892749d784952749dd06edaa6adab4ed2248d234f525499264f9274a1285c972739226b5225d9255d9255e1275e127744ee744d4⟩,
⟨37,4,[w 6,w 35,w 37,w 3,w 14],hints 0x495d0741255e1aa5f1785ed255e12549dad4b1274ad2b49d7649d788b127739d1744d94f5254992661d785e5794f9274a128⟩,
⟨37,5,[w 6,w 35,w 37,w 3,w 2,w 1],hints 0x729ce73897495765d9255d925495765c9785e1ce5f1785d9255e12549dca4b127489274952749d7649d7887127729d1744d9739d1744dd4f5254992661d785e5794f9274a128⟩,
⟨37,5,[w 6,w 35,w 0,w 16,w 3,w 1],hints 0x5c9765d9aa7297273972495255c9785e1ca5d9785e08c5e1ce5f1786a9726b5726b5763557648922885ad49d27611725cd73619765dd77739d1744dd61d785e5796f5ad6b9ae⟩,
⟨37,5,[w 6,w 35,w 0,w 3,w 14,w 1],hints 0x6a972495765d925495d0741255d5785e0975e1ce5f17849578495d04897236122489ad88d22495224957649d27611725cd73739d1744d94f5254992661d785e5794ed2248d23⟩,
⟨37,6,[w 6,w 35,w 0,w 3,w 2,w 1],hints 0xd16a9aa739725c9ce6a9aa269725c9255c9255d9aa5d9765c976495aa4957673976494d149525739255d8995d8e25c9725e1ca5e1785c978261ca7297835178345ce738d13457c3892549578741785e1254948d741d0259aa6a8d85c972361aa6a8955c972830d4488ee7392224d25494d55d97635525494875d9767f0d149cee5e1277b184611d15c972745845ccd95c9737b1ce739d17b1d1745ce744d17b0dd7b13d4f5d1495257453d498e5495267458761cd45e1787b1875e5d15e179744ee744d47b0d47b0ee3b9d17b1d1⟩,
⟨37,5,[w 163,w 6,w 0,w 3,w 2,w 1],hints 0x489ad6b5225bd765d9aa489ad4897649db06c1274892749dce5d92749db06edaa6adab4ed2248d23619765dd774f9274a128729aa5c972489ad489ad4952549db049d78744ee744e0⟩,
⟨37,5,[w 143,w 6,w 0,w 3,w 2,w 1],hints 0x6a1726b572495765d9255d9254957649d785e1275e12749d784952749dd0611725cd736f5ad6b9ae4f525499264f9274a128729726a97248922495764957649d7849d78744ee744dd⟩,
⟨37,5,[w 6,w 37,w 0,w 13,w 3,w 2],hints 0x48925495ad73922739225d9254892749dce4952749c8e49dca4b1276b5226b5226a925355255c972899aa5e1274ed2248d234f52549926729d1744d94f9274a1286edaa6adab⟩,
⟨37,5,[w 6,w 37,w 0,w 3,w 14,w 2],hints 0x6b5224892549576495d0741254892749c9749dca4b1274952749dd05c922345225c9aa8a1725d9255d9255e1274ed2248d23729d1744d94f525499264f9274a128611725cd73⟩
]
def nb5 : Array Node := #[
⟨37,6,[w 6,w 37,w 0,w 3,w 2,w 1],hints 0x122729226b4d86b5ad729ad4889f48925729255d8d85d976729764949e4957648922495ad49525489255d9ad5d92735127361ca728d83512c38922489277392749d2249c98739ce38925495277412749d2549c8f741d083cd45c8ee72972275ad6b4d148922345ad6b49548922271765d8d549525355765d88a495257fcd85e0ee49d277bdca729d17bdd1745ca744d87bcd97bd3b4edd1489227453b48cdd489237bd3d4f5d1495257453d498e5495267453e4f8d449d277bd3e4a1d149d28744ee744e67bce67bcee3b9d17bdd1⟩,
⟨37,5,[w 56,w 0,w 16,w 3,w 2,w 1],hints 0x1ab5cdae5cd735dd776ad776b8d1729737297348d234992649d795e5275e52749d795dd2749db15e52749d797297374573355ae345773b9d14f9274a128⟩,
⟨37,5,[w 169,w 6,w 0,w 3,w 2,w 1],hints 0x6a9726b5725c9765d9aa5d9ad7417649dca5c9274852749dce4912749dd0611725cd736f5ad6b9ae619765dd774f9274a1285c9ca5c9ca6b5ce489225d9d0495255e127375d13b9d1⟩,
⟨37,5,[w 6,w 0,w 199,w 3,w 2,w 1],hints 0x489726b522495765d925489254957672972739227412549d785e1274892749d784952749db049de87a127611725cd734ed2248d234f525499263b9d1744d94f9274a128⟩,
⟨37,5,[w 141,w 6,w 0,w 3,w 2,w 1],hints 0x489ad6b522495765d925489254957649d785e1274892749d784952749db0729d1744834ed2248d234f525499264f9274a1285c9726b5226b5225d9255d9255e1275e127365d13b9d1⟩,
⟨37,4,[w 6,w 0,w 16,w 13,w 14],hints 0x5d9ad8c576495ad8c125495768b92549db26c12749d7b5e1274ad2b49d786f5ad6b9ae619765dd774f525499264f9274a128⟩,
⟨37,5,[w 6,w 0,w 16,w 13,w 2,w 1],hints 0x6a9ad6b4a55c9765d9ad34576495aa3612548925495768812549d785e1275e12749d7849d785e1274952749d786edaa6adab6f5ad6b9ae619765dd774f525499264f9274a128⟩,
⟨37,5,[w 6,w 0,w 16,w 3,w 14,w 1],hints 0x6a9725d1765d8a55d9ad355764897236122489ad891224952549d785e12749db06c1275d92749db04892749d78611725cd736f5ad6b9ae619765dd774ed2248d234f9274a128⟩,
⟨37,6,[w 6,w 0,w 16,w 3,w 2,w 1],hints 0xd16a9aa6b5725c9ad6a9ad29d725c8d55c9725d9aa5d9765c976299aa6a97635576345ad6b4d1344d1291ca728d85c972361ca728a35c972834d5488ee6b5227f4d1494ee5d92549d7249d78729785e1725e127729275e1ad5e1273452749dad49d78265786c1765d9273552749d7649db0241b05e0d45e1272892749cd449d7821d787b584611d15c972745845cc845c9737b5bd6f5d16b5ad745bd6b8d16b5ae7b586619d15d976745865dcd55d9777b4ee3b9d17b5d1744ee744a17b4dd7453e4f87949d277b53e4a1d149d28⟩,
⟨37,5,[w 36,w 0,w 13,w 3,w 2,w 1],hints 0x1236b9ae48d266acd548d26499ae5cd7373923739235dd264a1785e12848d284a178499284a1b14a1785e128355ab7392374523361263b9d161d285e528⟩,
⟨37,5,[w 225,w 6,w 0,w 3,w 2,w 1],hints 0x489ad6b522495aa7412548925495ad5c5785e1ca489ce4897849578495d06edaa6adab4ed2248d234f5254992661d785e5796a9ca5c972489ce489ce495d04957649d2735dd13b9d1⟩,
⟨37,5,[w 112,w 6,w 0,w 3,w 2,w 1],hints 0x6a9726a972495765d9255d9254957649d785e1275e12749d784952749db0611725cd73739d1744804f525499264f9274a1286a9726a97248922495764957649d7849d7835dd13b9d1⟩,
⟨37,5,[w 6,w 0,w 13,w 3,w 14,w 2],hints 0x6b52248925494a5495aa355255c922345225c9aa8a5725d9254892749d7849db06c1274952749db049d785e1274ed2248d236edaa6adab4f52549926611725cd734f9274a128⟩,
⟨37,6,[w 6,w 0,w 13,w 3,w 2,w 1],hints 0x1226a9226b4d86b5ad6a9ad488ac4892535525361aa6a8d5354d535522489256b52549522494a66b5ad844d55c8ee6a9722adce738d148922345ce738a348922804d85d8ee4952549daa49d78361785e1aa5e127279275e122489277392749d2249d78739786c125495273552749d2549db0245b049cd449d782a9785e0d45e127229277c5bb6edd16a9aa745bb6acd86a9ab7c53b4edd1489227453b48c81489237c53d4f5d1495257453d498d5495267c4ee3b9d17c5d1744ee744a97c4d97453e4f87a49d277c53e4a1d149d28⟩,
⟨37,5,[w 52,w 0,w 3,w 14,w 2,w 1],hints 0x1235ccd16ad736b923499775dd2648d2649977499d0741264a1795e52848d284a1794a1b06c128499284a1b034573361233b9d174126745266f9286c528⟩,
⟨37,5,[w 212,w 6,w 0,w 3,w 2,w 1],hints 0x4897273922495765d92548925495765c9b05c9ca489b0489ce495d0495b0611725cd734ed2248d234f525499266f9b06c5b15c9ca5c9aa489ce489ad495d0495d049d27365d13b9d1⟩,
⟨37,5,[w 100,w 6,w 0,w 3,w 2,w 1],hints 0x489726b5225c9aa5c9aa489ad489ad49d785e1274892749d786c12749db0611725cd734ed2248d23741d17447d4f9274a1285c9aa5c9aa489ad489ad4952549db049db0395d13b9d1⟩,
⟨37,6,[w 6,w 0,w 3,w 14,w 2,w 1],hints 0x12234522361725c8d1344d184cd16a8ee5c97280cd86b4ee489224957249576361765d9725d9252b1255d9224892534525495224957629d76494d5495d02c1d0740d57412528d2549d7249d78361785e1725e12727d275e122489273452749d2249d782697849cd449db02bdb06c0d46c127255276c125495277412749d2549db0741b07cd84611d15c972745845ccd85c9737cd3b4edd1489227453b48cd1489237ccee3b9d17cdd1744ee744ae7ccd97cd3d4f5d1495257453d4987e495267453e4f87b49d277cd3e4a1d149d28⟩,
⟨37,7,[w 6,w 0,w 3,w 2,w 1],hints 0x345226a922361ad5c972345ad6a9ad2c5225c922355255c925361766a976355765c9762b5256a9253557648922345256b52534525489252a1766b576389275c9273617872978361785c978281277292738978489223452773927345274892726d7873978389b04952535527741273552749527249b0741b03b8ee611843b9d15c9723b9d1611733b8855c9733b8ee4ed3b3b9d1489223b9d14ed233b882489233b8ee4f53d3b9d1495253b9d14f5263b87f495263b9d14f93e3b87c49d273b8ee4f928389d149d28⟩,
⟨38,4,[w 223,w 27,w 30,w 33,w 29],hints 0x449505311258d42515454c912451144594251116449164594e4593546116429425210a4490a4494c4292d4310c4590a459d7⟩,
⟨38,5,[w 27,w 30,w 181,w 33,w 10,w 29],hints 0x10a70dc342912701d542912449c3509422cd0a33d0a5311274dc0705c14b50a4310c4c91245114760da33dd8459c771d1642916459d744916459c7458ec349164593546116⟩,
⟨38,4,[w 27,w 30,w 33,w 222,w 29],hints 0x429425210a54150531d5449124294c58d42515454b50a4310c5b14c53d4f459425111642916459d7571164594e4593546116⟩,
⟨38,5,[w 27,w 30,w 33,w 10,w 29,w 221],hints 0x1c0508cf4290a2d50a509484291244942531d5429c34294c359d8760cf58d42515454b50a4310c5b14c53d4f34916458eb459425111642916459d7571164594e4593546116⟩,
⟨38,5,[w 155,w 27,w 30,w 33,w 10,w 29],hints 0x10a70dc342950531c0429c34294c74dc0705c14b50a4310c5b14c53d4f459c771d1642916459d7571164594e459354611650942429c3429c344912369d833dd8459c7459c7⟩,
⟨38,5,[w 220,w 27,w 30,w 33,w 10,w 29],hints 0x10a50948429505091242912449c358d42515454b50a4310c4c91245114459425111642916459d744916459c745935461167014270d0a70d0a53112760d6760cf71d1671d16⟩,
⟨38,6,[w 27,w 30,w 33,w 10,w 29],hints 0x33d0a7010a369c35094233dc3701483690a5090a2e112509122dd4c701502d94c5094c2d112701123694c4290a33d1270d1233d12429123694c70d4c358d658d63359d850942359d858d45358da50945358d64b52d33dd84290a33dd84b50c358da4290c33dd84c93233ccf44912358d64c914359d8449143491656916359c750942349c7569443591650916348d64290a33d167591633d1642916358da759d7349c74491235916531163491644916359c75314e3491634916359357613534935349183591676116⟩,
⟨39,5,[w 229,w 22,w 21,w 20,w 10,w 19],hints 0x10e6258d4399b6258c6310e7150e715926498f7052f439104418f6919363d976258b62d0e71d0e785c778cd36618f645916d1896d189439c5439c5449126e18f6e18f45916⟩,
⟨39,4,[w 219,w 22,w 21,w 10,w 19],hints 0x439896350e6499263dc14bd0e441104598962d1643916459e14593546116449896311243912449c6449324511445912459c7⟩,
⟨39,5,[w 272,w 22,w 21,w 20,w 10,w 19],hints 0x10e6258d439126258c4490e44912719926498f7812f439104413244914451166258b43916459e144916459e3459354611665d897150e7150e2ed12379126618f6618f71d16⟩,
⟨39,5,[w 153,w 22,w 21,w 20,w 10,w 19],hints 0x10e6258d439126258c4490e44912719926498f7812f4391044132449144519671d89439c7439e2449e3449c76618f6459165d89439c5439c5449e3449e33698f3718f45916⟩,
⟨39,5,[w 260,w 22,w 20,w 10,w 19],hints 0x441d3441c564992715d363510649104519b451e36499278d9b631146491436910441147151445110450da715c645997459c76499271d9762d166491636910441167851645910458da785e271d144511678d1645914459c778dc7368da7058f6499263dc563dd844110761c57158f4411063de363da445114691e36918f4511463dc76459845916661c76618f45916⟩,
⟨39,4,[w 161,w 21,w 20,w 10,w 19],hints 0x439896350e449896311243912449c56499263dc14bd0e441104c912451144598962d1643916459e244916459c74593546116⟩
]
def nb6 : Array Node := #[
⟨39,5,[w 22,w 21,w 276,w 20,w 10,w 19],hints 0x10e6258d439126258c43912449c566d897850e7850e78d126499263dc14bd0e441104c9124511463da46918f4598962d1643916459e244916459c7458bf34d164593546116⟩,
⟨39,5,[w 244,w 22,w 21,w 20,w 10,w 19],hints 0x10e6258d4399a78d89439c5439c66499263dc14bd0e4411063da464d8f4598962d1643916459e271d16459c7459354611666d89439c5439c5449123698f33d8f459c7459c7⟩,
⟨39,6,[w 22,w 21,w 20,w 10,w 19],hints 0x33d0e7010e369c56258933dc57018d3690e6250e3791266d12305e362589379e366d8c3011262512368da4390e33d127151233d1243912368da715c6368be625923698f701923698f6258f368da701c13698f4bd2f33dd84390e33dd84bd103698f4391033d8f4c93233da444912369a44c9143698f4491434d1665d162f5c76258934dc765d8b2f1166251634cda4390e33d167851633d1643916368da785e234dc7449123791678d1634d16449162e9c778dc734d16661163693563d3534d35661183691663d16⟩,
⟨40,4,[w 227,w 28,w 26,w 25,w 24],hints 0x4a550531294d54551d354c9294a92a4ad455192b4a52b4ad334ad357212b48945525224a5224a54c4892d48d234ad224ad2e⟩,
⟨40,5,[w 28,w 26,w 218,w 25,w 44,w 24],hints 0x12270dc3489297052c489294a5c35154530d2236d22531294d5c771d354b52248d234c9294a92a4d4e337d354adc17092b4892b4ad2e4a52b4ad334acdc36d2b4ad357212b⟩,
⟨40,4,[w 28,w 26,w 25,w 217,w 24],hints 0x4894552522541505312c4a5294894c4d54551d354b52248d23571354d54e4ad455192b4892b4ad2e55d2b4ad4d4ad357212b⟩,
⟨40,5,[w 28,w 26,w 25,w 44,w 24,w 216],hints 0x1c1514db489223152251549489294a5455312c489c34894c37d354d4e94d54551d354b52248d23571354d54e37d2b4acdb4ad455192b4892b4ad2e55d2b4ad4d4ad357212b⟩,
⟨40,5,[w 215,w 28,w 26,w 25,w 44,w 24],hints 0x12270dc348950531c1489c34894c4d5c771d354b52248d23571354d54e4adc17092b4892b4ad2e55d2b4ad4d4ad357212b51545489c3489c34a5294d5c74d5c74acdf4acdb⟩,
⟨40,5,[w 214,w 28,w 26,w 25,w 44,w 24],hints 0x122515494895051529489294a5c34d54551d354b52248d234c9294a92a4ad455192b4892b4ad2e4a52b4ad334ad357212b7054570d2270d225312971d3571d353712b36d2b⟩,
⟨40,6,[w 28,w 26,w 25,w 44,w 24],hints 0x36d2270522371c35154536dc3705493712251522321295152931d4c705503194c5154c31129705293714c4892236d2970d2936d29489293714c70d4c37d3556d3537dc75154537dc756d4737d3551535370dc4b52d36d354892236d354b523370dc4892337dc74c93237d354a52937d354c92a37dc74a52a36d2b54d2b36cdb51545370df54d463712b5152b370dc4892236d2b4b52b36d2b4892b370dc4b52e370df4a5293712b4c92b3712b4a52b370dc4c9333712b7452b370dc4d535370df745c83712b4d52b⟩,
⟨41,8,[w 213,w 53,w 54,w 58,w 55,w 59,w 57],hints 0x85cfa624fa85d8e58d6385d8e6256785cfa58cfa8590058d008594a6254a8594a58d4a85900625008594a3e8fa8590063900859003e9008594a6394a8510458d043394c6254c3394c58d4c339046250485d4c3e8fa85d046390485d043e90485d4c6394c85a16401008590471504859044010485a16715c6839165f516339c758d63839c75f5653391658d1685e174310c85d163e8fa85d16430fc85e173e8fc85a16441108591640100859164410185a1640101839c74511433916411048391645105339c741105851065c9068521458d63852155c9648510658d06852153e8fa8510643106851063e906852144310d852154010085106441068510640106852144411185215411048510645106851064110685214451158510674506852144591685215745c885106459063d9f43d9458518f58d4585e1770dc485d8f3e8fa85d8f70d8f85e173e8fa8598f5294b859d840100859d85294a8598f401008518f5314f851a441104339a45314c8518f411043398f71d9183998459168399871d983398f459168518f85190851954190685195855958518f41906⟩,
⟨41,8,[w 53,w 54,w 76,w 274,w 58,w 55,w 59,w 57],hints 0xf7624f7639f76398e6258e3ddf73dcfd700fd529895294a7014a3f5893f54a3dcf73f58e3f4fd3dcfd5298e529023c10234189624f13c18c7dcf73dd0263902408f7409f76398e7d8fd3f50271502408fd409f6715c5850f0508f2625427dd9f67cf53dcf73d59f67df73dcf77d94a528f43f4fd3d14a529f63f4fd810d0530f240902339896258f7018f63d8963df4701c17dd224898f3dcf763d223e9f73dcfa63d25495d83f4fd761254018f3f50063d294a5a440902691294118f4090463cf263da4811a4690f26918f7d18f45997459c76258971d9762d16625167dd0a429163dcf74590a3e1f73dcf87d90e439163f4fd4590e3f9f63f4fe71d1244916409024591240dc740903458ed458e63c0e6338ed3b5163bd16459984593563d354d5984611663d1641994419f4625897d59462906625067d4f73dd0642906418f7419f44290b7d4fd3f50643906418fd419f44390f7d502409064490641902419f444913419f4419f43c8f27d5f43cd063c906419954192b63d2b4ad9541d0663d06419d1419f4459167d5d17210645906⟩,
⟨41,8,[w 278,w 53,w 54,w 76,w 58,w 55,w 59,w 57],hints 0xf7624f763a076398e6258e3de073dcfd700fd529895294a7014a3f5893f54a3dcf73f58e3f4fd3dcfd5298e528ce3c141530f0530d062589530f73dde36398e78cf73dd4c6394c818fd3f54c7154c530fd3f606715c6339896258f7018f63d8963e08701c181d224898f3dcf763d223ea073dcfa63d25495d83f4fd761254018f3f50063d6c5b1a45314c6916c53d8f5314f45997459c76258971d9762d166251681d0a429163dcf74590a3e2073dcf88190e439163f4fd4590e3fa063f4fe71d5c57116531164595c459c75314e459984593563d354d5984611663d164199441a0462589815946290662506814f73dd0642906418f741a044290b814fd3f50643906418fd41a044390f8155755d06531064195741a045314d419954192b63d2b4ad9541d0663d06419d141a0445916815d172106459067e0f0508f26254281cf73dcf56398e3d4f73de076398e818fd3f4f45294a3d0fd3f6065294a7d0d0408f2531027d0d07d0f263d8f3ca043ca0463d8f3c116458ed71dc73b516458ef71dc73c90641a04814f381106418f2810f2⟩,
⟨41,9,[w 53,w 54,w 76,w 58,w 55,w 59,w 57],hints 0x3d4f7624f73d58e509423d58e625483d4f7508f73d0fd508fd3d14a6254a3d14a5094a3d0fd624fd3d14a3dcf73d0fd638fd3d0fd3dcfd3d14a6394a33902509023314c6254c3394c5094c32d02625023d54c3dcf73d502639023d5023dd023d54c6394c3d0f43f4fd3d102715023d1023f5023d0f4715c6338ca58d633698f509423d98f58d453d8f6509453d4f5489223d58f3dcf73d58f488fa3d4f53dcfa3d18f495253d1d83f4fd3d1d8495003d18f3f5003c98f4a5293c9a4409023c9a44a5043c98f409043b516569163a1c7509423b5c7569443a116509163d4f54290a3d5163dcf73d516428f83d4f53dcf83d0f44390e3d1163f4fd3d116438fe3d0f43f4fe3b5c74491233916409023b51644903339c7409033b516661163393563d353b535661183391663d163c906545063c8f2509423c8f3545433c906509063c8f33dcf73c906429063c9063dd063c8f24290b3c8f33f4fd3c906439063c9063f5063c8f24390f3c8f3409023c906449063c906409063c8f2449133c906655063c92b63d2b3c92b655073c90663d063c906745063c8f2459163ccf3745c83b50645906⟩
]
def nodesGet (i : Nat) : Option Node :=
 if i<96 then
  if i<32 then
   nb0[(i-0)]?
  else
   if i<64 then
    nb1[(i-32)]?
   else
    nb2[(i-64)]?
 else
  if i<160 then
   if i<128 then
    nb3[(i-96)]?
   else
    nb4[(i-128)]?
  else
   if i<192 then
    nb5[(i-160)]?
   else
    nb6[(i-192)]?
def fastViews : Fast.Table View := ⟨42,viewsGet⟩
def fastNodes : Fast.Table Node := ⟨206,nodesGet⟩
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem certifiedRoots : Fast.passBlock (Fast.checkRootAt fastViews fastNodes) 0 42 = true := by decide +kernel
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
theorem cn128 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 128 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn144 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 144 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn160 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 160 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn176 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 176 16 = true := by decide +kernel
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem cn192 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 192 14 = true := by decide +kernel
theorem mn1 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 32 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 16 16 cn0 cn16
theorem mn2 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 48 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 32 16 mn1 cn32
theorem mn3 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 64 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 48 16 mn2 cn48
theorem mn4 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 80 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 64 16 mn3 cn64
theorem mn5 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 96 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 80 16 mn4 cn80
theorem mn6 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 112 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 96 16 mn5 cn96
theorem mn7 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 128 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 112 16 mn6 cn112
theorem mn8 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 144 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 128 16 mn7 cn128
theorem mn9 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 160 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 144 16 mn8 cn144
theorem mn10 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 176 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 160 16 mn9 cn160
theorem mn11 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 192 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 176 16 mn10 cn176
theorem mn12 : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 206 = true := @Fast.merge_blocks (Fast.checkNodeAt fastViews fastNodes) 0 192 14 mn11 cn192
theorem certifiedNodes : Fast.passBlock (Fast.checkNodeAt fastViews fastNodes) 0 206 = true := mn12
def rootViewIdx : Nat := 41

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
theorem target_norm : norm128 (proj128 target) = 0xfffcf0f0ff000000ee00000000000000#128 := by decide +kernel

def rootMatches128 (item : Option SignedProjection.View) : Bool :=
  match item with
  | none => false
  | some v => SignedProjection.vg v == (0xfffcf0f0ff000000ee00000000000000#128 : W128) &&
      SignedProjection.vk v == 9 &&
      (SignedProjection.vs v).toFinset == vars128.toFinset

theorem no_target_9 : ¬ CoreSigned.build SignedProjection.signedOps (0xfffcf0f0ff000000ee00000000000000#128 : W128) 9 vars128.toFinset := by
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

end PEqualNP.Outside.V_meta_102069__k10_aux

theorem PEqualNP.Outside.V_meta_102069__k10 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340266484605486881498795955143154073600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340266484605486881498795955143154073600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_102069__k10_aux.upper, PEqualNP.Outside.V_meta_102069__k10_aux.lower⟩
