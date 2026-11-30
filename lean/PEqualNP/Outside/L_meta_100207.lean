import Mathlib.Tactic.Convert
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_100207

namespace TwoLit2114967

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

abbrev W := BitVec 216

def ops (x y : W) : List W := [x &&& y, x ||| y, ~~~x, ~~~y]

def sep (x : W) : BitVec 108 := ((x >>> 108) ^^^ x).setWidth 108

def cuts (ws : List W) : BitVec 108 := ws.foldr (fun w v => sep w ||| v) 0

def goal : W := (-1 : BitVec 108) ++ (0 : BitVec 108)

def singles {α : Type} : List α → List (α × List α)
  | [] => []
  | a :: rest => (a, rest) :: (singles rest).map (fun (b, bs) => (b, a :: bs))

def pairs {α : Type} : List α → List (α × α × List α)
  | [] => []
  | a :: rest => (singles rest).map (fun (b, bs) => (a, b, bs)) ++
      (pairs rest).map (fun (b, c, bs) => (b, c, a :: bs))

def rawInputs : List W :=
  [0xffffffffffff003003003003003003003003003, 0xfffffffff000000fff00000c00c00c00c00c00c00c00c00c, 0xfff000fff000000fff000000070070070070070070070070070, 0xfff000000000000000000000000195195195195195195195195195, 0xfff000000fff0000000006a06a06a06a06a06a06a06a06a0, 0xd4ad4ad4ad4ad4ad4ad4ad4ad4a]

def inputs : List W := rawInputs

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

def differs (i : Fin 108) (w : W) : Prop :=
  w.getLsbD (108 + i.val) ≠ w.getLsbD i.val

theorem ops_differs (i : Fin 108) (a b : W) (z : W) (hz : z ∈ basicOps a b)
    (hd : differs i z) : differs i a ∨ differs i b := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  unfold differs at hd ⊢
  have h₁ : 108 + i.val < 216 := by omega
  have h₂ : i.val < 216 := by omega
  rcases hz with rfl | rfl | rfl | rfl <;> revert hd <;>
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, h₁, h₂, decide_true, Bool.true_and] <;>
    cases a.getLsbD (108 + i.val) <;> cases a.getLsbD i.val <;>
    cases b.getLsbD (108 + i.val) <;> cases b.getLsbD i.val <;> simp

theorem goal_differs : ∀ i : Fin 108, differs i goal := by
  unfold differs
  decide

theorem cuts_spec (ws : List W) (i : Fin 108) :
    (cuts ws).getLsbD i.val = true ↔ ∃ w ∈ ws, differs i w := by
  induction ws with
  | nil => simp [cuts]
  | cons a rest ih =>
    change (sep a ||| cuts rest).getLsbD i.val = true ↔ _
    rw [BitVec.getLsbD_or, Bool.or_eq_true, ih]
    have hi : i.val < 216 := by omega
    simp [sep, i.isLt, differs, hi, Nat.add_comm]

theorem cuts_full {k : ℕ} {ws : List W} (h : live basicOps goal k ws.toFinset) :
    cuts ws = -1 := by
  apply BitVec.eq_of_getElem_eq
  intro j hj
  have hw := live_separates (differs ⟨j, hj⟩) (goal_differs ⟨j, hj⟩) (ops_differs ⟨j, hj⟩) h
  have hbit := (cuts_spec ws ⟨j, hj⟩).mpr (by simpa using hw)
  change (cuts ws)[j] = (BitVec.allOnes 108)[j]
  rw [BitVec.getElem_allOnes]
  simpa only [BitVec.getLsbD_eq_getElem hj] using hbit

theorem ops_swap (a b : W) : basicOps a b = basicOps b a := by
  ext z
  simp [basicOps, ops, BitVec.and_comm, BitVec.or_comm, or_comm, or_left_comm, or_assoc]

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

theorem singleton_list {ws : List W} (hn : ws.Nodup) (hs : ws.toFinset = {goal}) : ws = [goal] := by
  have hc := List.toFinset_card_of_nodup hn
  rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => simpa using hs
    | cons => simp at hc

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def oldPossible (w : List W) (z : W) : Bool :=
  z == 0 || z == BitVec.allOnes 216 || w.any (fun u => z == u ||
    w.any (fun v => z == (u &&& v) || z == (u ||| v)))

private def possible (w : List W) (z : W) : Bool :=
  oldPossible w z || w.any (fun a => z == ~~~a)

private def bit (k : Fin 216) (z : W) : Bool := z[k.val]

private theorem read_bit (w : List W) (i : ℕ) (k : Fin 216) :
    (w.map (bit k)).getD i false = bit k (w.getD i 0) := by
  by_cases h : i < w.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_none (Nat.le_of_not_gt h), bit]

private theorem read_wire (w : List W) (i : ℕ) : w.getD i 0 = 0 ∨ w.getD i 0 ∈ w := by
  by_cases h : i < w.length
  · exact Or.inr (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h])
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_gt h)]

private theorem oldAtom {ws : List W} {x : W} (hx : x = 0 ∨ x ∈ ws) : oldPossible ws x := by
  rcases hx with rfl | hx
  · simp [oldPossible]
  · simp only [oldPossible, Bool.or_eq_true, beq_iff_eq, List.any_eq_true]
    exact .inr ⟨x, hx, .inl rfl⟩

private theorem oldPair {ws : List W} {x y : W} (hx : x = 0 ∨ x ∈ ws) (hy : y = 0 ∨ y ∈ ws) :
    oldPossible ws (x &&& y) ∧ oldPossible ws (x ||| y) := by
  rcases hx with rfl | hx
  · simpa [oldPossible] using oldAtom hy
  rcases hy with rfl | hy
  · simpa [oldPossible] using oldAtom (.inr hx)
  · simp only [oldPossible, Bool.or_eq_true, beq_iff_eq, List.any_eq_true]
    constructor
    · exact .inr ⟨x, hx, .inr ⟨y, hy, .inl rfl⟩⟩
    · exact .inr ⟨x, hx, .inr ⟨y, hy, .inr rfl⟩⟩

private theorem atom {ws : List W} {x : W} (hx : x = 0 ∨ x ∈ ws) : possible ws x :=
  Bool.or_eq_true_iff.mpr (.inl (oldAtom hx))

private theorem pair {ws : List W} {x y : W} (hx : x = 0 ∨ x ∈ ws) (hy : y = 0 ∨ y ∈ ws) :
    possible ws (x &&& y) ∧ possible ws (x ||| y) := by
  obtain ⟨a,b⟩ := oldPair hx hy
  exact ⟨Bool.or_eq_true_iff.mpr (.inl a), Bool.or_eq_true_iff.mpr (.inl b)⟩

private theorem inv {ws : List W} {x : W} (hx : x = 0 ∨ x ∈ ws) : possible ws (~~~x) := by
  rcases hx with rfl | h
  · simp [possible, oldPossible]
  · apply Bool.or_eq_true_iff.mpr
    exact .inr (List.any_eq_true.mpr ⟨x, h, by simp⟩)

private def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private def legal (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

set_option maxRecDepth 2000 in
private theorem gate_table (w ws : List W) (hw : w ⊆ ws) (g : Gate) (hg : legal g) :
    ∃ z, possible ws z ∧ ∀ k, step (w.map (bit k)) g = (w ++ [z]).map (bit k) := by
  have mem (i : ℕ) : w.getD i 0 = 0 ∨ w.getD i 0 ∈ ws :=
    (read_wire w i).imp_right (fun h => hw h)
  obtain ⟨op, args⟩ := g
  obtain ⟨hop, hlen⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change args.length ≤ 2 at hlen
  cases args with
  | nil =>
    rcases hop with rfl | rfl | rfl
    · exact ⟨BitVec.allOnes 216, by simp [possible, oldPossible], by simp [step, GateOp.eval, bit]; decide⟩
    · exact ⟨0, by simp [possible, oldPossible], by simp [step, GateOp.eval, bit]⟩
    · exact ⟨BitVec.allOnes 216, by simp [possible, oldPossible], by simp [step, GateOp.eval, bit]; decide⟩
  | cons i tail =>
    cases tail with
    | nil =>
      rcases hop with rfl | rfl | rfl
      · exact ⟨_, atom (mem i),
          by simp only [step, List.map_cons, List.map_nil, read_bit]; simp [GateOp.eval]⟩
      · exact ⟨_, atom (mem i),
          by simp only [step, List.map_cons, List.map_nil, read_bit]; simp [GateOp.eval]⟩
      · exact ⟨_, inv (mem i), by simp only [step, List.map_cons, List.map_nil, read_bit]; simp [GateOp.eval, bit]⟩
    | cons j tail =>
      cases tail with
      | cons => simp at hlen
      | nil =>
        rcases hop with rfl | rfl | rfl
        · exact ⟨_, (pair (mem i) (mem j)).1,
            by simp only [step, List.map_cons, List.map_nil, read_bit]; simp [GateOp.eval, bit]⟩
        · exact ⟨_, (pair (mem i) (mem j)).2,
            by simp only [step, List.map_cons, List.map_nil, read_bit]; simp [GateOp.eval, bit]⟩
        · exact ⟨_, inv (mem i), by simp only [step, List.map_cons, List.map_nil, read_bit]; simp [GateOp.eval, bit]⟩

def represents (available : Finset W) (w : List W) : Prop :=
  ∀ u ∈ w, u = 0 ∨ u = BitVec.allOnes 216 ∨ u ∈ available

theorem classifyOld {available : Finset W} {ws : List W} (hw : represents available ws)
    {z : W} (hz : oldPossible ws z) :
    z = 0 ∨ z = BitVec.allOnes 216 ∨ z ∈ available ∨
      ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧ z ∈ basicOps a b := by
  have lift {t : W} (h : t = 0 ∨ t = BitVec.allOnes 216 ∨ t ∈ available) :
      t = 0 ∨ t = BitVec.allOnes 216 ∨ t ∈ available ∨
        ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧ t ∈ basicOps a b :=
    h.imp_right (Or.imp_right Or.inl)
  simp only [oldPossible, Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at hz
  rcases hz with ((h | h) | ⟨x, hx, h | ⟨y, hy, h | h⟩⟩)
  · exact .inl h
  · exact .inr (.inl h)
  · subst z; exact lift (hw _ hx)
  · subst z
    rcases hw _ hx with rfl | rfl | hu
    · left; simp
    · rw [BitVec.allOnes_and]; exact lift (hw _ hy)
    rcases hw _ hy with rfl | rfl | hv
    · left; simp
    · rw [BitVec.and_allOnes]; exact .inr (.inr (.inl hu))
    by_cases h : x = y
    · subst h; rw [BitVec.and_self]; exact .inr (.inr (.inl hu))
    · exact .inr (.inr (.inr ⟨x, hu, y, hv, h, by simp [basicOps, ops]⟩))
  · subst z
    rcases hw _ hx with rfl | rfl | hu
    · rw [show (0 : W) ||| y = y by ext i hi; simp]; exact lift (hw _ hy)
    · right; left; exact BitVec.allOnes_or
    rcases hw _ hy with rfl | rfl | hv
    · rw [show x ||| (0 : W) = x by ext i hi; simp]; exact .inr (.inr (.inl hu))
    · right; left; exact BitVec.or_allOnes
    by_cases h : x = y
    · subst h; rw [BitVec.or_self]; exact .inr (.inr (.inl hu))
    · exact .inr (.inr (.inr ⟨x, hu, y, hv, h, by simp [basicOps, ops]⟩))

theorem classify {available : Finset W} {ws : List W} (hw : represents available ws)
    (more : ∀ a : W, ∃ b ∈ available, a ≠ b)
    {z : W} (hz : possible ws z) :
    z = 0 ∨ z = BitVec.allOnes 216 ∨ z ∈ available ∨
      ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧ z ∈ basicOps a b := by
  rcases Bool.or_eq_true_iff.mp hz with old | neg
  · exact classifyOld hw old
  obtain ⟨a, ha, he⟩ := List.any_eq_true.mp neg
  have eq : z = ~~~a := beq_iff_eq.mp he
  subst z
  rcases hw a ha with rfl | rfl | h
  · right; left; rfl
  · left; rfl
  · obtain ⟨b, hb, hn⟩ := more a
    exact .inr (.inr (.inr ⟨a,h,b,hb,hn,by simp [basicOps, ops]⟩))

private theorem compile (gs : List Gate) (out : ℕ) (hg : ∀ g ∈ gs, legal g)
    (w : List W) (av : Finset W) (hw : represents av w)
    (more : ∀ a : W, ∃ b ∈ av, a ≠ b)
    (he : ∀ k, (gs.foldl step (w.map (bit k))).getD out false = bit k goal) :
    build basicOps goal gs.length av := by
  induction gs generalizing w av with
  | nil =>
    have hval : w.getD out 0 = goal := by
      apply BitVec.eq_of_getElem_eq
      intro i hi
      simpa only [List.foldl_nil, read_bit, bit] using he ⟨i, hi⟩
    have hr := read_wire w out
    rw [hval] at hr
    rcases hr with hz | hm
    · exact False.elim ((by decide : goal ≠ (0 : W)) hz)
    · rcases hw _ hm with h | h | h
      · exact False.elim ((by decide : goal ≠ (0 : W)) h)
      · exact False.elim ((by decide : goal ≠ BitVec.allOnes 216) h)
      · exact h
  | cons g gs ih =>
    obtain ⟨z, hz, hstep⟩ := gate_table w w (fun _ h => h) g (hg g (by simp))
    have fn := ih (fun g' h => hg g' (by simp [h])) (w ++ [z])
    have he' : ∀ k, (gs.foldl step ((w ++ [z]).map (bit k))).getD out false = bit k goal := by
      intro k; simpa only [List.foldl_cons, hstep] using he k
    have appendOK (h : z = 0 ∨ z = BitVec.allOnes 216 ∨ z ∈ av) : represents av (w ++ [z]) := by
      intro u hu
      rcases List.mem_append.mp hu with old | fresh
      · exact hw _ old
      · have eq : u = z := List.mem_singleton.mp fresh
        exact eq ▸ h
    rcases classify hw more hz with h | h | h | ⟨a, ha, b, hb, hab, hop⟩
    · exact Or.inl (fn av (appendOK (.inl h)) more he')
    · exact Or.inl (fn av (appendOK (.inr (.inl h))) more he')
    · exact Or.inl (fn av (appendOK (.inr (.inr h))) more he')
    · refine Or.inr ⟨a, ha, b, hb, hab, z, hop, fn (insert z av) ?_ (fun a => by obtain ⟨b,hb,hne⟩ := more a; exact ⟨b, Finset.mem_insert_of_mem hb, hne⟩) he'⟩
      intro u hu
      rcases List.mem_append.mp hu with hu | hu
      · exact (hw _ hu).imp_right (Or.imp_right (Finset.mem_insert_of_mem ·))
      · simp_all

def dispatch (extra : ℕ) (next : ℕ → List W → Bool) (a b : W) (r : List W) : Bool :=
  let base := cuts r
  (ops a b).any fun w =>
    let v := sep w ||| base
    (!(w == a || w == b || r.contains w)) && (
    ((v == -1) && next extra (w :: r)) ||
    ((extra != 0) && (((v ||| sep a == -1) && next (extra - 1) (w :: a :: r)) ||
                       ((v ||| sep b == -1) && next (extra - 1) (w :: b :: r)))) ||
    ((extra ≥ 2) && (v ||| sep a ||| sep b == -1) && next (extra - 2) (w :: a :: b :: r)))

def optimized : ℕ → ℕ → List W → Bool
  | 0, _, ws => ws == [goal]
  | k + 1, extra, ws => ws == [goal] ||
    (pairs ws).any (fun (a, b, r) => dispatch extra (optimized k) a b r)

theorem dispatch_complete {k extra : ℕ} {a b z : W} {r kept : List W}
    (next : ℕ → List W → Bool)
    (hz : z ∈ basicOps a b) (hk : kept ∈ keepChoices a b r)
    (hnew : z ∉ a :: b :: r)
    (he : extra + r.length = k) (hn : kept.length ≤ k)
    (hc : cuts (z :: kept) = -1) (ht : next (k - kept.length) (z :: kept) = true) :
    dispatch extra next a b r = true := by
  apply List.any_eq_true.mpr
  refine ⟨z, List.mem_toFinset.mp hz, ?_⟩
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simpa [and_assoc] using hnew
  simp [keepChoices] at hk
  rcases hk with rfl | rfl | rfl | rfl <;>
    simp only [cuts, List.foldr_cons] at hc ⊢ <;>
    (try simp only [List.length_cons] at *) <;>
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne]
  · left; left; exact ⟨hc, by convert ht using 2; omega⟩
  · left; right; exact ⟨by omega, .inl ⟨by convert hc using 1; ac_rfl, by convert ht using 2; omega⟩⟩
  · left; right; exact ⟨by omega, .inr ⟨by convert hc using 1; ac_rfl, by convert ht using 2; omega⟩⟩
  · right; exact ⟨⟨by omega, by convert hc using 1; ac_rfl⟩, by convert ht using 2; omega⟩

theorem optimized_complete (n : ℕ) (ws : List W) (extra : ℕ) (hn : ws.Nodup)
    (room : extra + ws.length = n + 1) (h : live basicOps goal n ws.toFinset) :
    optimized n extra ws = true := by
  induction n generalizing ws extra with
  | zero => simp [optimized, singleton_list hn h]
  | succ k ih =>
    rcases first_live h with done | ⟨a, ha, b, hb, hab, z, hz, hout, needed, hs, tail⟩
    · simp [optimized, singleton_list hn done]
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
        have hl : live basicOps goal k (z :: kept).toFinset := by
          simpa [hfin] using tail
        have hc := live_card hl
        rw [List.toFinset_card_of_nodup hnd, List.length_cons] at hc
        have len := perm.length_eq
        simp only [List.length_cons] at len
        apply dispatch_complete (k := k) (extra := extra) (optimized k) hop hk (by
          intro hm
          exact hout (List.mem_toFinset.mpr (perm.mem_iff.mpr hm))) (by omega) (by omega) (cuts_full hl)
        apply ih _ _ hnd _ hl
        simp; omega
      simp only [optimized, Bool.or_eq_true, List.any_eq_true]
      right
      rcases hm with direct | swap
      · exact ⟨(a, b, r), direct, go hp hs hz⟩
      · exact ⟨(b, a, r), swap, go (hp.trans (.swap _ _ _)) (by rw [hs, Finset.insert_comm]) (ops_swap a b ▸ hz)⟩

def A (u v : Fin 6) : Bool := (2114967 : ℕ).testBit (6 * min u.val v.val + max u.val v.val)

def input (i j : Fin 6) := List.ofFn fun k : Fin 6 => decide (k=i ∨ k=j)

def Spec (C : Circuit) := ∀ i j, C.eval (input i j)=A i j

def posL : List (Fin 6 × Fin 6) :=
  [(0, 0), (0, 1), (0, 2), (0, 4), (1, 1), (1, 2), (1, 4), (2, 2), (3, 3)]

def negL : List (Fin 6 × Fin 6) :=
  [(0, 3), (0, 5), (1, 3), (1, 5), (2, 3), (2, 4), (2, 5), (3, 4), (3, 5), (4, 4), (4, 5), (5, 5)]

def samp (k : Fin 216) : Fin 6 × Fin 6 :=
  if k.val < 108 then negL.getD (k.val % 12) (0, 0) else posL.getD ((k.val - 108) / 12) (0, 0)

theorem input_rows : ∀ k : Fin 216,
    rawInputs.map (bit k) = input (samp k).1 (samp k).2 := by
  decide +kernel

theorem goal_rows : ∀ k : Fin 216, bit k goal = A (samp k).1 (samp k).2 := by
  decide +kernel

theorem rows_eval (C : Circuit) (hr : Spec C) (k : Fin 216) :
    (C.gates.foldl step (rawInputs.map (bit k))).getD C.output false = bit k goal := by
  rw [input_rows k, goal_rows k]
  exact hr (samp k).1 (samp k).2

theorem initial_rep : represents inputs.toFinset rawInputs := by
  intro u hu
  exact .inr (.inr (List.mem_toFinset.mpr hu))

theorem get_build (C : Circuit) (hg : FanInTwo C) (hr : Spec C) :
    build basicOps goal C.gates.length inputs.toFinset :=
  compile C.gates C.output hg rawInputs inputs.toFinset initial_rep (fun a => by
    let l := rawInputs.getD 0 0
    let r := rawInputs.getD 1 0
    have dl : l ∈ inputs.toFinset := by decide +kernel
    have dr : r ∈ inputs.toFinset := by decide +kernel
    have ne : l ≠ r := by decide +kernel
    by_cases h : a = l
    · exact ⟨r,dr,h ▸ ne⟩
    · exact ⟨l,dl,h⟩) (rows_eval C hr)

theorem extend_live {m n : ℕ} {s : Finset W} (le : m ≤ n) (h : live basicOps goal m s) :
    live basicOps goal n s := by
  induction le with
  | refl => exact h
  | step _ ih => exact Or.inl ih

theorem inputs_nodup : inputs.Nodup := by decide +kernel

end TwoLit2114967

namespace TwoLit2114967

def putWire (x : W) : List W → List W
  | [] => [x]
  | y :: ys => if x.toNat ≤ y.toNat then x :: y :: ys else y :: putWire x ys

theorem put_perm (x : W) (xs : List W) : (putWire x xs).Perm (x :: xs) := by
  induction xs with
  | nil => exact .refl _
  | cons y ys ih =>
    simp only [putWire]
    split
    · exact .refl _
    · exact (ih.cons y).trans (.swap _ _ _)

def canon : List W → List W
  | [] => []
  | x :: xs => putWire x (canon xs)

theorem canon_perm (xs : List W) : (canon xs).Perm xs := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih => exact (put_perm x _).trans (ih.cons x)

theorem canon_set (ws : List W) : (canon ws).toFinset = ws.toFinset := by
  ext x
  exact (List.mem_toFinset.trans (canon_perm ws).mem_iff).trans List.mem_toFinset.symm

def passes (oracle : ℕ → ℕ → List W → Bool) (k extra : ℕ) (ws : List W) : Bool :=
  ws == [goal] || (pairs ws).any (fun (a,b,r) => dispatch extra (oracle k) a b r)

theorem passes_complete (oracle : ℕ → ℕ → List W → Bool) (k extra : ℕ) (ws : List W)
    (hn : ws.Nodup) (room : extra + ws.length = k + 2)
    (nextOK : ∀ w e, w.Nodup → e + w.length = k + 1 → live basicOps goal k w.toFinset → oracle k e w = true)
    (h : live basicOps goal (k+1) ws.toFinset) : passes oracle k extra ws = true := by
  unfold passes
  rcases first_live h with done | ⟨a, ha, b, hb, hab, z, hz, hout, needed, hs, tail⟩
  · simp [singleton_list hn done]
  · obtain ⟨r, hm, hp⟩ := pick_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab
    have go {a b : W} (perm : ws.Perm (a :: b :: r))
        (hset : ws.toFinset = insert a (insert b needed)) (hop : z ∈ basicOps a b) :
        dispatch extra (oracle k) a b r = true := by
      obtain ⟨kept, hk, hnk, hfin⟩ := recover_kept perm hn hset
      have hznew : z ∉ kept := by
        intro hu
        apply hout
        rw [hset]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hfin ▸ (List.mem_toFinset.mpr hu)))
      have hnd : (z :: kept).Nodup := List.nodup_cons.mpr ⟨hznew, hnk⟩
      have hl : live basicOps goal k (z :: kept).toFinset := by
        simpa [hfin] using tail
      have hc := live_card hl
      rw [List.toFinset_card_of_nodup hnd, List.length_cons] at hc
      have len := perm.length_eq
      simp only [List.length_cons] at len
      apply dispatch_complete (k := k) (extra := extra) (oracle k) hop hk (by
        intro hm
        exact hout (List.mem_toFinset.mpr (perm.mem_iff.mpr hm))) (by omega) (by omega) (cuts_full hl)
      apply nextOK _ _ hnd _ hl
      simp; omega
    simp only [Bool.or_eq_true, List.any_eq_true]
    right
    rcases hm with direct | swap
    · exact ⟨(a, b, r), direct, go hp hs hz⟩
    · exact ⟨(b, a, r), swap, go (hp.trans (.swap _ _ _)) (by rw [hs, Finset.insert_comm]) (ops_swap a b ▸ hz)⟩

def loses (k : ℕ) (w : List W) : Prop := ¬live basicOps goal k w.toFinset

def avoid (kids : List (List W)) (_ _ : ℕ) (w : List W) : Bool :=
  !(kids.contains (canon w))

theorem certify (k : ℕ) (ws : List W) (kids : List (List W))
    (hkids : ∀ c ∈ kids, loses k c)
    (hroom : k+2-ws.length + ws.length = k+2) (hnd : ws.Nodup)
    (hcheck : passes (avoid kids) k (k+2-ws.length) ws = false) : loses (k+1) ws := by
  intro h
  have hx := passes_complete (avoid kids) k (k+2-ws.length) ws hnd hroom (fun w e _ _ hw => by
    by_cases hm : canon w ∈ kids
    · exact False.elim (hkids _ hm (by simpa only [canon_set] using hw))
    · simp [avoid, hm]) h
  rw [hcheck] at hx
  contradiction

theorem leaf (k : ℕ) (ws : List W) (hroom : k+1-ws.length + ws.length = k+1)
    (hnd : ws.Nodup) (hcheck : optimized k (k+1-ws.length) ws = false) : loses k ws := by
  intro h
  have hx := optimized_complete k ws _ hnd hroom h
  rw [hcheck] at hx
  contradiction

end TwoLit2114967

namespace TwoLit2114967

theorem noKids (k : ℕ) : ∀ z ∈ ([] : List (List W)), loses k z := by simp

theorem moreKids {k : ℕ} {z : List W} {zs : List (List W)} (h : loses k z)
    (hs : ∀ v ∈ zs, loses k v) : ∀ v ∈ z :: zs, loses k v := by
  intro v hv
  rcases List.mem_cons.mp hv with rfl | hv
  · exact h
  · exact hs v hv

theorem initialLoss (roots : List (List W))
    (hr : ∀ w ∈ roots, loses 7 w)
    (hcov : inputs.sublists.all (fun w => decide (8 < w.length) || (cuts w != -1) || roots.contains (canon w)) = true) :
    ¬(∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 7 ∧
      Spec C) := by
  rintro ⟨C,hg,hs,hrep⟩
  obtain ⟨S,hsub,hl⟩ := compress (get_build C hg hrep)
  have full := extend_live hs hl
  let l := inputs.filter (fun w => decide (w ∈ S))
  have eq : l.toFinset = S := by
    ext v
    simp only [l, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨List.mem_toFinset.mp (hsub h),h⟩
  have hlive : live basicOps goal 7 l.toFinset := eq ▸ full
  have hrow := List.all_eq_true.mp hcov l (List.mem_sublists.mpr List.filter_sublist)
  have hnd : l.Nodup := inputs_nodup.filter _
  have bound := live_card hlive
  rw [List.toFinset_card_of_nodup hnd] at bound
  have fits : decide (8 < l.length) = false := by simp; omega
  have hc := cuts_full hlive
  have hm : canon l ∈ roots := by simpa [fits,hc] using hrow
  exact hr _ hm (by simpa only [canon_set] using hlive)

end TwoLit2114967

namespace TwoLit2114967
def w2 : W := 0xfff000000000000000000000000000000
def w4 : W := 0xfff000000000000000000000000000000000
def w8 : W := 0x1001001001001001001001001
def w16 : W := 0xfff000000000000000000000000000000000000
def w24 : W := 0xfff000000000001001001001001001001001001
def w31 : W := 0xffffffffffff001001001001001001001001001
def w32 : W := 0x2002002002002002002002002
def w59 : W := 0xfff000ffffff003003003003003003003003003
def w61 : W := 0xffffff000fff003003003003003003003003003
def w63 : W := 0xffffffffffff003003003003003003003003003
def w128 : W := 0xfff000000000000000000000000000000000000000000
def w132 : W := 0xfff000000fff000000000000000000000000000000000
def w191 : W := 0xfff000ffffffffffff003003003003003003003003003
def w256 : W := 0x4004004004004004004004004
def w264 : W := 0x5005005005005005005005005
def w319 : W := 0xffffffffffff007007007007007007007007007
def w512 : W := 0xfff000000000000000000000000000000000000000000000
def w528 : W := 0xfff000000fff000000000000000000000000000000000000
def w575 : W := 0xfff000000ffffffffffff003003003003003003003003003
def w768 : W := 0xfff000000000000000000004004004004004004004004004
def w792 : W := 0xfff000000fff000000000005005005005005005005005005
def w831 : W := 0xfff000000ffffffffffff007007007007007007007007007
def w962 : W := 0xfffffffff000000fff000004004004004004004004004004
def w991 : W := 0xfffffffffffffffffffff005005005005005005005005005
def w1023 : W := 0xfffffffffffffffffffff007007007007007007007007007
def w1024 : W := 0x8008008008008008008008008
def w1056 : W := 0xa00a00a00a00a00a00a00a00a
def w1087 : W := 0xffffffffffff00b00b00b00b00b00b00b00b00b
def w1858 : W := 0xfff000fff000000fff00000c00c00c00c00c00c00c00c00c
def w1915 : W := 0xfff000ffffff000ffffff00f00f00f00f00f00f00f00f00f
def w1919 : W := 0xfff000fffffffffffffff00f00f00f00f00f00f00f00f00f
def w1984 : W := 0xfffffffff00000000000000c00c00c00c00c00c00c00c00c
def w1986 : W := 0xfffffffff000000fff00000c00c00c00c00c00c00c00c00c
def w1990 : W := 0xfffffffff000ffffff00000c00c00c00c00c00c00c00c00c
def w1994 : W := 0xfffffffff000000fff00000d00d00d00d00d00d00d00d00d
def w2002 : W := 0xffffffffffff000fff00000c00c00c00c00c00c00c00c00c
def w2010 : W := 0xffffffffffff000fff00000d00d00d00d00d00d00d00d00d
def w2015 : W := 0xfffffffffffffffffffff00d00d00d00d00d00d00d00d00d
def w2018 : W := 0xfffffffff000000fff00000e00e00e00e00e00e00e00e00e
def w2043 : W := 0xffffffffffff000ffffff00f00f00f00f00f00f00f00f00f
def w2047 : W := 0xfffffffffffffffffffff00f00f00f00f00f00f00f00f00f
def w4096 : W := 0x10010010010010010010010010
def w4100 : W := 0xfff000000010010010010010010010010010
def w4104 : W := 0x11011011011011011011011011
def w4159 : W := 0xffffffffffff013013013013013013013013013
def w4224 : W := 0xfff000000000000000010010010010010010010010010
def w4228 : W := 0xfff000000fff000000010010010010010010010010010
def w4287 : W := 0xfff000ffffffffffff013013013013013013013013013
def w4352 : W := 0x14014014014014014014014014
def w4360 : W := 0x15015015015015015015015015
def w4415 : W := 0xffffffffffff017017017017017017017017017
def w6082 : W := 0xfffffffff000000fff00001c01c01c01c01c01c01c01c01c
def w6086 : W := 0xfffffffff000ffffff00001c01c01c01c01c01c01c01c01c
def w6090 : W := 0xfffffffff000000fff00001d01d01d01d01d01d01d01d01d
def w6143 : W := 0xfffffffffffffffffffff01f01f01f01f01f01f01f01f01f
def w8192 : W := 0x20020020020020020020020020
def w8255 : W := 0xffffffffffff023023023023023023023023023
def w10178 : W := 0xfffffffff000000fff00002c02c02c02c02c02c02c02c02c
def w10239 : W := 0xfffffffffffffffffffff02f02f02f02f02f02f02f02f02f
def w12288 : W := 0x30030030030030030030030030
def w14468 : W := 0xfff000fff000000fff000000030030030030030030030030030
def w16384 : W := 0x40040040040040040040040040
def w16447 : W := 0xffffffffffff043043043043043043043043043
def w18370 : W := 0xfffffffff000000fff00004c04c04c04c04c04c04c04c04c
def w18431 : W := 0xfffffffffffffffffffff04f04f04f04f04f04f04f04f04f
def w20480 : W := 0x50050050050050050050050050
def w20543 : W := 0xffffffffffff053053053053053053053053053
def w22466 : W := 0xfffffffff000000fff00005c05c05c05c05c05c05c05c05c
def w22660 : W := 0xfff000fff000000fff000000050050050050050050050050050
def w22719 : W := 0xfff000fff000ffffffffffff053053053053053053053053053
def w24518 : W := 0xffffffffffff000ffffff00005c05c05c05c05c05c05c05c05c
def w30720 : W := 0xfff000000000000000000000070070070070070070070070070
def w30724 : W := 0xfff000000000000fff000000070070070070070070070070070
def w30848 : W := 0xfff000fff000000000000000070070070070070070070070070
def w30852 : W := 0xfff000fff000000fff000000070070070070070070070070070
def w30854 : W := 0xfff000fff000000ffffff000070070070070070070070070070
def w30860 : W := 0xfff000fff000000fff000000071071071071071071071071071
def w30868 : W := 0xfff000fff000ffffff000000070070070070070070070070070
def w30884 : W := 0xfff000fff000000fff000000072072072072072072072072072
def w30911 : W := 0xfff000fff000ffffffffffff073073073073073073073073073
def w31108 : W := 0xfff000fff000000fff000000074074074074074074074074074
def w31116 : W := 0xfff000fff000000fff000000075075075075075075075075075
def w31364 : W := 0xfffffffff000000fff000000070070070070070070070070070
def w31380 : W := 0xfffffffff000ffffff000000070070070070070070070070070
def w31876 : W := 0xfff000fff000000fff000000078078078078078078078078078
def w31908 : W := 0xfff000fff000000fff00000007a07a07a07a07a07a07a07a07a
def w32710 : W := 0xffffffffffff000ffffff00007c07c07c07c07c07c07c07c07c
def w32767 : W := 0xffffffffffffffffffffffff07f07f07f07f07f07f07f07f07f
def w39375 : W := 0xffffff000ffffff000fffffffff015015015015015015015015015
def w65536 : W := 0x80080080080080080080080080
def w65599 : W := 0xffffffffffff083083083083083083083083083
def w67522 : W := 0xfffffffff000000fff00008c08c08c08c08c08c08c08c08c
def w67583 : W := 0xfffffffffffffffffffff08f08f08f08f08f08f08f08f08f
def w69632 : W := 0x90090090090090090090090090
def w69695 : W := 0xffffffffffff093093093093093093093093093
def w71618 : W := 0xfffffffff000000fff00009c09c09c09c09c09c09c09c09c
def w73728 : W := 0xa00a00a00a00a00a00a00a00a0
def w96388 : W := 0xfff000fff000000fff0000000f00f00f00f00f00f00f00f00f0
def w102664 : W := 0xfff000000000000000000000000095095095095095095095095095
def w131072 : W := 0x100100100100100100100100100
def w131135 : W := 0xffffffffffff103103103103103103103103103
def w133058 : W := 0xfffffffff000000fff00010c10c10c10c10c10c10c10c10c
def w133119 : W := 0xfffffffffffffffffffff10f10f10f10f10f10f10f10f10f
def w135168 : W := 0x110110110110110110110110110
def w135231 : W := 0xffffffffffff113113113113113113113113113
def w137154 : W := 0xfffffffff000000fff00011c11c11c11c11c11c11c11c11c
def w161924 : W := 0xfff000fff000000fff000000170170170170170170170170170
def w168200 : W := 0xfff000000000000000000000000115115115115115115115115115
def w229640 : W := 0xfff000000000000000000000000185185185185185185185185185
def w233736 : W := 0xfff000000000000000000000000195195195195195195195195195
def w233738 : W := 0xfff000000000000000000fff000195195195195195195195195195
def w233740 : W := 0xfff000000000000000fff000000195195195195195195195195195
def w233752 : W := 0xfff000000000000fff000000000195195195195195195195195195
def w233768 : W := 0xfff000000000000000000000000197197197197197197197197197
def w233791 : W := 0xfff000000000000ffffffffffff197197197197197197197197197
def w233864 : W := 0xfff000000fff000000000000000195195195195195195195195195
def w233868 : W := 0xfff000000fff000000fff000000195195195195195195195195195
def w234248 : W := 0xfff000fff000000000000000000195195195195195195195195195
def w234264 : W := 0xfff000fff000000fff000000000195195195195195195195195195
def w234760 : W := 0xfff00000000000000000000000019d19d19d19d19d19d19d19d19d
def w234792 : W := 0xfff00000000000000000000000019f19f19f19f19f19f19f19f19f
def w235466 : W := 0xfff000fffffffff000000fff00019d19d19d19d19d19d19d19d19d
def w235519 : W := 0xfff000fffffffffffffffffffff19f19f19f19f19f19f19f19f19f
def w241928 : W := 0xfff0000000000000000000000001b51b51b51b51b51b51b51b51b5
def w250120 : W := 0xfff0000000000000000000000001d51d51d51d51d51d51d51d51d5
def w260492 : W := 0xffffff000fff000000fff0000001f51f51f51f51f51f51f51f51f5
def w273111 : W := 0xffffffffffffffffffffffff220220220220220220220220220
def w336400 : W := 0xfff000000fff0000000002a02a02a02a02a02a02a02a02a0
def w361307 : W := 0xfff000fff000ffffff000ffffff285285285285285285285285285
def w371679 : W := 0xfffffffffffffffffffffffffff2a52a52a52a52a52a52a52a52a5
def w374784 : W := 0xffffff0000000000000000000002b02b02b02b02b02b02b02b02b0
def w374813 : W := 0xffffff000000000ffffff000fff2b12b12b12b12b12b12b12b12b1
def w375744 : W := 0xfffffffffffffff0000000000002b42b42b42b42b42b42b42b42b4
def w375775 : W := 0xfffffffffffffffffffffffffff2b52b52b52b52b52b52b52b52b5
def w524288 : W := 0x400400400400400400400400400
def w524351 : W := 0xffffffffffff403403403403403403403403403
def w526274 : W := 0xfffffffff000000fff00040c40c40c40c40c40c40c40c40c
def w526335 : W := 0xfffffffffffffffffffff40f40f40f40f40f40f40f40f40f
def w555140 : W := 0xfff000fff000000fff000000470470470470470470470470470
def w758024 : W := 0xfff000000000000000000000000595595595595595595595595595
def w860160 : W := 0x6a06a06a06a06a06a06a06a06a0
def w860176 : W := 0xfff0000000006a06a06a06a06a06a06a06a06a0
def w860672 : W := 0xfff0000000000000000006a06a06a06a06a06a06a06a06a0
def w860688 : W := 0xfff000000fff0000000006a06a06a06a06a06a06a06a06a0
def w860690 : W := 0xfff000000fff000fff0006a06a06a06a06a06a06a06a06a0
def w860692 : W := 0xfff000000ffffff0000006a06a06a06a06a06a06a06a06a0
def w860696 : W := 0xfff000000fff0000000006a16a16a16a16a16a16a16a16a1
def w860720 : W := 0xfff000000fff0000000006a26a26a26a26a26a26a26a26a2
def w860735 : W := 0xfff000000ffffffffffff6a36a36a36a36a36a36a36a36a3
def w860816 : W := 0xffffff000fff0000000006a06a06a06a06a06a06a06a06a0
def w860820 : W := 0xffffff000ffffff0000006a06a06a06a06a06a06a06a06a0
def w860944 : W := 0xfff000000fff0000000006a46a46a46a46a46a46a46a46a4
def w860952 : W := 0xfff000000fff0000000006a56a56a56a56a56a56a56a56a5
def w861712 : W := 0xfff000000fff0000000006a86a86a86a86a86a86a86a86a8
def w861744 : W := 0xfff000000fff0000000006aa6aa6aa6aa6aa6aa6aa6aa6aa
def w862162 : W := 0xffffffffffff000fff0006ac6ac6ac6ac6ac6ac6ac6ac6ac
def w862207 : W := 0xfffffffffffffffffffff6af6af6af6af6af6af6af6af6af
def w864784 : W := 0xfff000000fff0000000006b06b06b06b06b06b06b06b06b0
def w864788 : W := 0xfff000000ffffff0000006b06b06b06b06b06b06b06b06b0
def w864792 : W := 0xfff000000fff0000000006b16b16b16b16b16b16b16b16b1
def w864831 : W := 0xfff000000ffffffffffff6b36b36b36b36b36b36b36b36b3
def w864912 : W := 0xffffff000fff0000000006b06b06b06b06b06b06b06b06b0
def w865040 : W := 0xfff000000fff0000000006b46b46b46b46b46b46b46b46b4
def w866258 : W := 0xffffffffffff000fff0006bc6bc6bc6bc6bc6bc6bc6bc6bc
def w877072 : W := 0xfff000000fff0000000006e06e06e06e06e06e06e06e06e0
def w881168 : W := 0xfff000000fff0000000006f06f06f06f06f06f06f06f06f0
def w883348 : W := 0xfffffffff000ffffff0000006f06f06f06f06f06f06f06f06f0
def w883391 : W := 0xfffffffff000ffffffffffff6f36f36f36f36f36f36f36f36f3
def w884694 : W := 0xfffffffffffffffffffff0006fc6fc6fc6fc6fc6fc6fc6fc6fc
def w884735 : W := 0xffffffffffffffffffffffff6ff6ff6ff6ff6ff6ff6ff6ff6ff
def w900063 : W := 0xfffffffffffffffffffffffffff6b56b56b56b56b56b56b56b56b5
def w991760 : W := 0xfff000000fff0000000007a07a07a07a07a07a07a07a07a0
def w995856 : W := 0xfff000000fff0000000007b07b07b07b07b07b07b07b07b0
def w1028888 : W := 0xfff000fff000000fff0000000007b57b57b57b57b57b57b57b57b5
def w1068263 : W := 0xfff000ffffff000fffffffff84a84a84a84a84a84a84a84a84a
def w1197088 : W := 0x94a94a94a94a94a94a94a94a94a
def w1213803 : W := 0xfff000000000fff000000ffffff90f90f90f90f90f90f90f90f90f
def w1232367 : W := 0xffffff000ffffff000fffffffff94f94f94f94f94f94f94f94f94f
def w1234944 : W := 0xffffff000000000000000000000950950950950950950950950950
def w1234989 : W := 0xffffff000000000000fff000fff953953953953953953953953953
def w1236416 : W := 0xffffff000ffffff00000000000095c95c95c95c95c95c95c95c95c
def w1236463 : W := 0xffffff000ffffff000fffffffff95f95f95f95f95f95f95f95f95f
def w1236479 : W := 0xffffff000ffffffffffffffffff95f95f95f95f95f95f95f95f95f
def w1236975 : W := 0xfffffffffffffff000fffffffff95f95f95f95f95f95f95f95f95f
def w1236991 : W := 0xfffffffffffffffffffffffffff95f95f95f95f95f95f95f95f95f
def w1721376 : W := 0xd4ad4ad4ad4ad4ad4ad4ad4ad4a
def w1721378 : W := 0xfff000d4ad4ad4ad4ad4ad4ad4ad4ad4a
def w1721380 : W := 0xfff000000d4ad4ad4ad4ad4ad4ad4ad4ad4a
def w1721384 : W := 0xd4bd4bd4bd4bd4bd4bd4bd4bd4b
def w1721392 : W := 0xfff000000000d4ad4ad4ad4ad4ad4ad4ad4ad4a
def w1721407 : W := 0xffffffffffffd4bd4bd4bd4bd4bd4bd4bd4bd4b
def w1721504 : W := 0xfff000000000000000d4ad4ad4ad4ad4ad4ad4ad4ad4a
def w1721508 : W := 0xfff000000fff000000d4ad4ad4ad4ad4ad4ad4ad4ad4a
def w1721632 : W := 0xd4ed4ed4ed4ed4ed4ed4ed4ed4e
def w1721640 : W := 0xd4fd4fd4fd4fd4fd4fd4fd4fd4f
def w1721888 : W := 0xfff000000000000000000d4ad4ad4ad4ad4ad4ad4ad4ad4a
def w1721904 : W := 0xfff000000fff000000000d4ad4ad4ad4ad4ad4ad4ad4ad4a
def w1722338 : W := 0xfffffffff000000fff000d4ed4ed4ed4ed4ed4ed4ed4ed4e
def w1722367 : W := 0xfffffffffffffffffffffd4fd4fd4fd4fd4fd4fd4fd4fd4f
def w1725472 : W := 0xd5ad5ad5ad5ad5ad5ad5ad5ad5a
def w1725480 : W := 0xd5bd5bd5bd5bd5bd5bd5bd5bd5b
def w1725503 : W := 0xffffffffffffd5bd5bd5bd5bd5bd5bd5bd5bd5b
def w1725728 : W := 0xd5ed5ed5ed5ed5ed5ed5ed5ed5e
def w1726434 : W := 0xfffffffff000000fff000d5ed5ed5ed5ed5ed5ed5ed5ed5e
def w1729568 : W := 0xd6ad6ad6ad6ad6ad6ad6ad6ad6a
def w1733664 : W := 0xd7ad7ad7ad7ad7ad7ad7ad7ad7a
def w1735844 : W := 0xfff000fff000000fff000000d7ad7ad7ad7ad7ad7ad7ad7ad7a
def w1735871 : W := 0xfff000fff000ffffffffffffd7bd7bd7bd7bd7bd7bd7bd7bd7b
def w1736678 : W := 0xffffffffffff000ffffff000d7ed7ed7ed7ed7ed7ed7ed7ed7e
def w1736703 : W := 0xffffffffffffffffffffffffd7fd7fd7fd7fd7fd7fd7fd7fd7f
def w1760751 : W := 0xffffff000ffffff000fffffffffd5fd5fd5fd5fd5fd5fd5fd5fd5f
def w1786912 : W := 0xdcadcadcadcadcadcadcadcadca
def w1791008 : W := 0xddaddaddaddaddaddaddaddadda
def w1795104 : W := 0xdeadeadeadeadeadeadeadeadea
def w1824040 : W := 0xfff000000000000000000000000ddfddfddfddfddfddfddfddfddf
def w1863415 : W := 0xffffffffffffffffffffffffe6ae6ae6ae6ae6ae6ae6ae6ae6a
def w1867511 : W := 0xffffffffffffffffffffffffe7ae7ae7ae7ae7ae7ae7ae7ae7a
def w1928951 : W := 0xffffffffffffffffffffffffeeaeeaeeaeeaeeaeeaeeaeeaeea
def w1994487 : W := 0xfffffffffffffffffffffffff6af6af6af6af6af6af6af6af6a
def w2057776 : W := 0xfff000000fff000000000feafeafeafeafeafeafeafeafea
def w2057791 : W := 0xfff000000fffffffffffffebfebfebfebfebfebfebfebfeb
def w2058226 : W := 0xffffffffffff000fff000feefeefeefeefeefeefeefeefee
def w2058239 : W := 0xffffffffffffffffffffffeffeffeffeffeffeffeffeffef
def w2061872 : W := 0xfff000000fff000000000ffaffaffaffaffaffaffaffaffa
def w2064052 : W := 0xfffffffff000ffffff000000ffaffaffaffaffaffaffaffaffa
def w2064384 : W := 0xfff000000000000000000000000f80f80f80f80f80f80f80f80f80
def w2064441 : W := 0xfff000000000000fff000000ffff83f83f83f83f83f83f83f83f83
def w2066240 : W := 0xfff000fff000fff000000000000f8cf8cf8cf8cf8cf8cf8cf8cf8c
def w2066299 : W := 0xfff000fff000ffffff000fffffff8ff8ff8ff8ff8ff8ff8ff8ff8f
def w2066303 : W := 0xfff000fff000ffffffffffffffff8ff8ff8ff8ff8ff8ff8ff8ff8f
def w2066427 : W := 0xfff000ffffffffffff000fffffff8ff8ff8ff8ff8ff8ff8ff8ff8f
def w2066431 : W := 0xfff000ffffffffffffffffffffff8ff8ff8ff8ff8ff8ff8ff8ff8f
def w2074491 : W := 0xfff000fff000ffffff000fffffffaffaffaffaffaffaffaffaffaf
def w2082683 : W := 0xfff000fff000ffffff000fffffffcffcffcffcffcffcffcffcffcf
def w2091069 : W := 0xffffff000000000ffffff000ffffe3fe3fe3fe3fe3fe3fe3fe3fe3
def w2092992 : W := 0xfffffffffffffff000000000000fecfecfecfecfecfecfecfecfec
def w2093055 : W := 0xffffffffffffffffffffffffffffeffeffeffeffeffeffeffeffef
def w2094904 : W := 0xfff000fff000000fff000000000fffffffffffffffffffffffffff
def w2095104 : W := 0xffffff000000000000000000000ff0ff0ff0ff0ff0ff0ff0ff0ff0
def w2095165 : W := 0xffffff000000000ffffff000fffff3ff3ff3ff3ff3ff3ff3ff3ff3
def w2095167 : W := 0xffffff000000000ffffffffffffff3ff3ff3ff3ff3ff3ff3ff3ff3
def w2095236 : W := 0xffffff000fff000000fff000000ff0ff0ff0ff0ff0ff0ff0ff0ff0
def w2095293 : W := 0xffffff000fff000ffffff000fffff3ff3ff3ff3ff3ff3ff3ff3ff3
def w2096160 : W := 0xffffff000000000000000000000ffaffaffaffaffaffaffaffaffa
def w2096189 : W := 0xffffff000000000ffffff000fffffbffbffbffbffbffbffbffbffb
def w2097088 : W := 0xfffffffffffffff000000000000ffcffcffcffcffcffcffcffcffc
def w2097090 : W := 0xfffffffffffffff000000fff000ffcffcffcffcffcffcffcffcffc
def w2097092 : W := 0xfffffffffffffff000fff000000ffcffcffcffcffcffcffcffcffc
def w2097120 : W := 0xfffffffffffffff000000000000ffeffeffeffeffeffeffeffeffe
def s4x0 : List W := [w860688, w2047, w30852, w233736, w375775]
def s4x1 : List W := [w1721376, w860720, w2047, w30852, w233736]
def s4x2 : List W := [w1721376, w2047, w30852, w233736, w1236463]
def s4x3 : List W := [w1721376, w860688, w2047, w30852, w233736]
def s4x4 : List W := [w1721376, w860688, w2047, w30884, w233736]
def s4x5 : List W := [w1721376, w860688, w2047, w233736, w2066299]
def s4x6 : List W := [w1721376, w860688, w2047, w30852, w233768]
def s4x7 : List W := [w1721376, w860688, w2047, w30852, w1863415]
def s4x8 : List W := [w1721376, w860688, w30852, w233736, w2095104]
def s4x9 : List W := [w860688, w1722367, w30852, w233736, w375775]
def s4x10 : List W := [w860688, w1986, w30852, w1824040, w375744]
def s4x11 : List W := [w1721407, w2057776, w1722338, w30852, w233736]
def s4x12 : List W := [w1721407, w2057776, w1986, w1735844, w233736]
def s4x13 : List W := [w1721407, w2057776, w1986, w30852, w1824040]
def s4x14 : List W := [w1721376, w2057776, w1722367, w30852, w233736]
def s4x15 : List W := [w1721407, w1986, w30852, w1824040, w1236463]
def s4x16 : List W := [w1721376, w1722367, w30852, w233736, w1236463]
def s4x17 : List W := [w1721407, w860688, w1722338, w1735844, w233736]
def s4x18 : List W := [w1721407, w860688, w1722338, w30852, w1824040]
def s4x19 : List W := [w1721376, w860688, w1722367, w30852, w233736]
def s4x20 : List W := [w1721407, w860688, w30852, w1824040, w2095165]
def s4x21 : List W := [w1721407, w860688, w1986, w1735844, w1824040]
def s4x22 : List W := [w1721376, w860688, w1722367, w1735844, w233736]
def s4x23 : List W := [w1721407, w860688, w1986, w1824040, w2066299]
def s4x24 : List W := [w1721376, w860688, w1722367, w233736, w2066299]
def s4x25 : List W := [w1721407, w2057791, w1986, w30852, w1824040]
def s4x26 : List W := [w860688, w1722367, w30852, w1824040]
def s4x27 : List W := [w1721407, w860688, w1722367, w30852, w1824040]
def s4x28 : List W := [w860688, w1986, w1722367, w30852, w1824040]
def s4x29 : List W := [w1721407, w860688, w1986, w1735871, w1824040]
def s4x30 : List W := [w860688, w1986, w30852, w1735871, w1824040]
def s4x31 : List W := [w1721407, w860688, w1986, w30852, w273111]
def s4x32 : List W := [w1721407, w1986, w862162, w30852, w1824040]
def s4x33 : List W := [w1721407, w860688, w1986, w883348, w1824040]
def s4x34 : List W := [w1721407, w860688, w1986, w32710, w1824040]
def s4x35 : List W := [w1721407, w860688, w30852, w32710, w1824040]
def s4x36 : List W := [w20480, w1721407, w860688, w1986, w1824040]
def s4x37 : List W := [w1721376, w860688, w1722367, w30852, w1824040]
def s4x38 : List W := [w860688, w1722367, w30852, w233736, w1824040]
def s4x39 : List W := [w4096, w1721407, w860688, w1986, w1824040]
def s4x40 : List W := [w1721376, w860688, w1722367, w30852, w1863415]
def s4x41 : List W := [w1721376, w2057791, w1722367, w30852, w233736]
def s4x42 : List W := [w1721376, w860688, w30852, w233736, w374784]
def s4x43 : List W := [w1721376, w1722367, w2058239, w30852, w233736]
def s4x44 : List W := [w1721376, w860688, w1722367, w883348, w233736]
def s4x45 : List W := [w1721376, w860688, w1722367, w30852, w1028888]
def s4x46 : List W := [w1721376, w860688, w1722367, w1736703, w233736]
def s4x47 : List W := [w1721376, w860688, w30852, w1736703, w233736]
def s4x48 : List W := [w4096, w1721376, w860688, w1722367, w233736]
def s4x49 : List W := [w1721376, w860688, w1722367, w1735871, w233736]
def s4x50 : List W := [w1721376, w862162, w1722367, w30852, w233736]
def s4x51 : List W := [w1721376, w860688, w1722367, w32710, w233736]
def s4x52 : List W := [w1721376, w860688, w1735871, w32710, w233736]
def s4x53 : List W := [w1721376, w1721407, w1986, w883348, w1028888]
def s4x54 : List W := [w1725472, w1721407, w860688, w1986, w233736]
def s4x55 : List W := [w1721376, w1725503, w860688, w1986, w233736]
def s4x56 : List W := [w1721376, w1721407, w864784, w1986, w233736]
def s4x57 : List W := [w1721376, w1721407, w860688, w6082, w233736]
def s4x58 : List W := [w1721407, w860735, w1986, w30852, w1824040]
def s4x59 : List W := [w1721407, w860688, w2047, w30852, w1824040]
def s4x60 : List W := [w1721407, w860688, w1986, w30911, w1824040]
def s4x61 : List W := [w63, w2057791, w1986, w30852, w1824040]
def s4x62 : List W := [w63, w860688, w1722367, w30852, w1824040]
def s4x63 : List W := [w63, w860688, w1986, w1735871, w1824040]
def s4x64 : List W := [w1721376, w860735, w1722367, w30852, w233736]
def s4x65 : List W := [w1721376, w2057791, w2047, w30852, w233736]
def s4x66 : List W := [w1721376, w860688, w2047, w1735871, w233736]
def s4x67 : List W := [w1721376, w860688, w1722367, w30911, w233736]
def s4x68 : List W := [w860735, w2047, w30852, w233736, w375775]
def s4x69 : List W := [w2047, w30852, w233736, w1236463, w375775]
def s4x70 : List W := [w2047, w862207, w30852, w233736, w375775]
def s4x71 : List W := [w860688, w30852, w233736, w2095104, w375775]
def s4x72 : List W := [w860688, w2047, w883348, w233736, w375775]
def s4x73 : List W := [w860688, w2047, w233736, w2066299, w375775]
def s4x74 : List W := [w860688, w2047, w30852, w1028888, w375775]
def s4x75 : List W := [w860688, w2047, w30852, w1863415, w375775]
def s4x76 : List W := [w336400, w2047, w30852, w233736, w375775]
def s4x77 : List W := [w860688, w2047, w30852, w233736, w900063]
def s4x78 : List W := [w860688, w2047, w32767, w233736, w375775]
def s4x79 : List W := [w860688, w30852, w32767, w233736, w375775]
def s4x80 : List W := [w860688, w991, w30852, w233736, w375775]
def s4x81 : List W := [w4096, w860688, w2047, w233736, w375775]
def s4x82 : List W := [w860688, w2047, w14468, w233736, w375775]
def s4x83 : List W := [w860688, w2047, w30852, w102664, w375775]
def s4x84 : List W := [w860688, w2047, w30911, w233736, w375775]
def s4x85 : List W := [w862162, w2047, w30852, w233736, w375775]
def s4x86 : List W := [w860688, w2047, w32710, w233736, w375775]
def s4x87 : List W := [w860688, w30911, w32710, w233736, w375775]
def s4x88 : List W := [w860688, w2015, w30852, w233736, w375775]
def s4x89 : List W := [w63, w1986, w883348, w1028888, w375775]
def s4x90 : List W := [w860688, w1023, w30852, w233736, w375775]
def s4x91 : List W := [w4159, w860688, w1986, w233736, w375775]
def s4x92 : List W := [w63, w864784, w1986, w233736, w375775]
def s4x93 : List W := [w63, w860688, w6082, w233736, w375775]
def s4x94 : List W := [w2057776, w2047, w30852, w233736, w375775]
def s4x95 : List W := [w860688, w2047, w1735844, w233736, w375775]
def s4x96 : List W := [w860688, w2047, w30852, w1824040, w375775]
def s4x97 : List W := [w1721376, w336400, w2047, w30852, w233736]
def s4x98 : List W := [w1721376, w860688, w991, w30852, w233736]
def s4x99 : List W := [w1721376, w860688, w2047, w14468, w233736]
def s4x100 : List W := [w1721376, w860688, w2047, w30852, w102664]
def s4x101 : List W := [w1721376, w860688, w2015, w30852, w233736]
def s4x102 : List W := [w1721376, w860688, w1023, w30852, w233736]
def s4x103 : List W := [w2057776, w1986, w1735844, w233736, w2097088]
def s4x104 : List W := [w2057776, w1986, w30852, w1824040, w2097088]
def s4x105 : List W := [w2057776, w1986, w883348, w233736, w2097088]
def s4x106 : List W := [w2057776, w1986, w30852, w1028888, w2097088]
def s4x107 : List W := [w860688, w1722338, w30852, w1824040, w2097088]
def s4x108 : List W := [w860688, w1986, w1735844, w1824040, w2097088]
def s4x109 : List W := [w1721376, w1986, w883348, w1028888, w2097088]
def s4x110 : List W := [w1725472, w860688, w1986, w233736, w2097088]
def s4x111 : List W := [w1721376, w864784, w1986, w233736, w2097088]
def s4x112 : List W := [w1721376, w860688, w6082, w233736, w2097088]
def s4x113 : List W := [w1721376, w860672, w2047, w30852, w233736]
def s4x114 : List W := [w1721376, w860688, w2047, w30848, w233736]
def s4x115 : List W := [w1721376, w860672, w1986, w30911, w233736]
def s4x116 : List W := [w1721376, w860688, w526335, w30852, w233736]
def s4x117 : List W := [w1721376, w860688, w2047, w555140, w233736]
def s4x118 : List W := [w1721376, w860688, w2047, w30852, w758024]
def s4x119 : List W := [w63, w1986, w1735844, w233736, w39375]
def s4x120 : List W := [w63, w1986, w30852, w1824040, w39375]
def s4x121 : List W := [w1721376, w2047, w30852, w233736, w39375]
def s4x122 : List W := [w63, w2057776, w1722338, w1735844, w233736]
def s4x123 : List W := [w63, w2057776, w1722338, w30852, w1824040]
def s4x124 : List W := [w63, w2057776, w1735844, w233736, w2095165]
def s4x125 : List W := [w63, w2057776, w30852, w1824040, w2095165]
def s4x126 : List W := [w2057776, w2047, w1735844, w233736]
def s4x127 : List W := [w63, w2057776, w2047, w1735844, w233736]
def s4x128 : List W := [w2057776, w1986, w2047, w1735844, w233736]
def s4x129 : List W := [w2057776, w1986, w1735844, w1735871, w233736]
def s4x130 : List W := [w63, w2057776, w1986, w233736, w361307]
def s4x131 : List W := [w63, w2057776, w1986, w1735844, w1863415]
def s4x132 : List W := [w63, w2057776, w1986, w1735844, w2094904]
def s4x133 : List W := [w63, w2057776, w1735844, w1736678, w233736]
def s4x134 : List W := [w63, w2057776, w1986, w1735844, w1824040]
def s4x135 : List W := [w1721376, w2057776, w2047, w1735844, w233736]
def s4x136 : List W := [w2057776, w2047, w30852, w1735844, w233736]
def s4x137 : List W := [w2057776, w1986, w1735844, w30911, w233736]
def s4x138 : List W := [w63, w2057776, w1735844, w32710, w233736]
def s4x139 : List W := [w63, w2057776, w1986, w1824040, w2066299]
def s4x140 : List W := [w1721376, w2057776, w2047, w233736, w2066299]
def s4x141 : List W := [w2057776, w2047, w30852, w1824040]
def s4x142 : List W := [w63, w2057776, w2047, w30852, w1824040]
def s4x143 : List W := [w2057776, w1986, w2047, w30852, w1824040]
def s4x144 : List W := [w63, w2057776, w1986, w30911, w1824040]
def s4x145 : List W := [w2057776, w1986, w30852, w30911, w1824040]
def s4x146 : List W := [w63, w2057776, w1986, w30852, w273111]
def s4x147 : List W := [w63, w1986, w2058226, w30852, w1824040]
def s4x148 : List W := [w63, w2057776, w1986, w2064052, w1824040]
def s4x149 : List W := [w63, w2057776, w1986, w32710, w1824040]
def s4x150 : List W := [w63, w2057776, w30852, w32710, w1824040]
def s4x151 : List W := [w20480, w63, w2057776, w1986, w1824040]
def s4x152 : List W := [w1721376, w2057776, w2047, w30852, w1824040]
def s4x153 : List W := [w2057776, w2047, w30852, w233736, w1824040]
def s4x154 : List W := [w4096, w63, w2057776, w1986, w1824040]
def s4x155 : List W := [w1721376, w2057776, w2047, w30852, w1863415]
def s4x156 : List W := [w1056, w2057776, w2047, w30852, w233736]
def s4x157 : List W := [w1721376, w2057776, w30852, w233736, w2095104]
def s4x158 : List W := [w1721376, w2047, w2058239, w30852, w233736]
def s4x159 : List W := [w1721376, w2057776, w2047, w2064052, w233736]
def s4x160 : List W := [w1721376, w2057776, w2047, w30852, w2094904]
def s4x161 : List W := [w1721376, w2057776, w2047, w32767, w233736]
def s4x162 : List W := [w1721376, w2057776, w30852, w32767, w233736]
def s4x163 : List W := [w4096, w1721376, w2057776, w2047, w233736]
def s4x164 : List W := [w1721376, w2057776, w2047, w30911, w233736]
def s4x165 : List W := [w1721376, w2058226, w2047, w30852, w233736]
def s4x166 : List W := [w1721376, w2057776, w2047, w32710, w233736]
def s4x167 : List W := [w1721376, w2057776, w30911, w32710, w233736]
def s4x168 : List W := [w1721376, w63, w1986, w2064052, w2094904]
def s4x169 : List W := [w1725472, w63, w2057776, w1986, w233736]
def s4x170 : List W := [w1721376, w4159, w2057776, w1986, w233736]
def s4x171 : List W := [w1721376, w63, w2061872, w1986, w233736]
def s4x172 : List W := [w1721376, w63, w2057776, w6082, w233736]
def s4x173 : List W := [w2057776, w2047, w30852, w233736, w1236463]
def s4x174 : List W := [w860688, w2047, w30852, w233736, w39375]
def s4x175 : List W := [w63, w1986, w883348, w233736, w39375]
def s4x176 : List W := [w63, w1986, w30852, w1028888, w39375]
def s4x177 : List W := [w528, w2057776, w2047, w30852, w233736]
def s4x178 : List W := [w860688, w2057776, w30852, w233736, w2095104]
def s4x179 : List W := [w2057776, w2047, w883348, w233736]
def s4x180 : List W := [w860688, w2057776, w2047, w883348, w233736]
def s4x181 : List W := [w2057776, w2047, w30852, w883348, w233736]
def s4x182 : List W := [w860688, w2057776, w2047, w233736, w2066299]
def s4x183 : List W := [w2057776, w2047, w30852, w1028888]
def s4x184 : List W := [w860688, w2057776, w2047, w30852, w1028888]
def s4x185 : List W := [w2057776, w2047, w30852, w233736, w1028888]
def s4x186 : List W := [w860688, w2057776, w2047, w30852, w1863415]
def s4x187 : List W := [w860688, w2057776, w2047, w2064052, w233736]
def s4x188 : List W := [w860688, w2057776, w2047, w30852, w2094904]
def s4x189 : List W := [w860688, w2057776, w2047, w32767, w233736]
def s4x190 : List W := [w860688, w2057776, w30852, w32767, w233736]
def s4x191 : List W := [w4096, w860688, w2057776, w2047, w233736]
def s4x192 : List W := [w860688, w2057776, w2047, w30911, w233736]
def s4x193 : List W := [w63, w2057776, w2047, w883348, w233736]
def s4x194 : List W := [w63, w2057776, w2047, w30852, w1028888]
def s4x195 : List W := [w2057776, w1986, w2047, w883348, w233736]
def s4x196 : List W := [w2057776, w1986, w2047, w30852, w1028888]
def s4x197 : List W := [w860688, w2057776, w2047, w32710, w233736]
def s4x198 : List W := [w63, w2057776, w883348, w233736, w2095165]
def s4x199 : List W := [w63, w2057776, w30852, w1028888, w2095165]
def s4x200 : List W := [w63, w2057776, w1986, w30911, w1028888]
def s4x201 : List W := [w2057776, w1986, w30852, w30911, w1028888]
def s4x202 : List W := [w860688, w2057776, w30911, w32710, w233736]
def s4x203 : List W := [w63, w2057776, w1986, w1028888, w2066299]
def s4x204 : List W := [w63, w2057776, w1986, w883348, w1863415]
def s4x205 : List W := [w63, w2057776, w1986, w233736, w1213803]
def s4x206 : List W := [w63, w2057776, w1986, w883348, w2094904]
def s4x207 : List W := [w63, w2057776, w1986, w883348, w1028888]
def s4x208 : List W := [w24, w2057776, w1986, w30852, w1028888]
def s4x209 : List W := [w63, w2057776, w1986, w30852, w1068263]
def s4x210 : List W := [w63, w2057776, w1986, w2064052, w1028888]
def s4x211 : List W := [w63, w2057776, w1986, w32710, w1028888]
def s4x212 : List W := [w63, w2057776, w30852, w32710, w1028888]
def s4x213 : List W := [w63, w768, w2057776, w30852, w1028888]
def s4x214 : List W := [w12288, w63, w2057776, w1986, w1028888]
def s4x215 : List W := [w4096, w63, w2057776, w1986, w1028888]
def s4x216 : List W := [w63, w860688, w1986, w2064052, w2094904]
def s4x217 : List W := [w4159, w860688, w2057776, w1986, w233736]
def s4x218 : List W := [w63, w864784, w2057776, w1986, w233736]
def s4x219 : List W := [w63, w860688, w2061872, w1986, w233736]
def s4x220 : List W := [w63, w860688, w2057776, w6082, w233736]
def s4x221 : List W := [w860688, w2057776, w2047, w1735844, w233736]
def s4x222 : List W := [w63, w2057776, w1986, w1735844, w1028888]
def s4x223 : List W := [w63, w860688, w1986, w1735844, w2094904]
def s4x224 : List W := [w860688, w2057776, w2047, w30852, w1824040]
def s4x225 : List W := [w63, w2057776, w1986, w883348, w1824040]
def s4x226 : List W := [w63, w860688, w1986, w2064052, w1824040]
def s4x227 : List W := [w1721376, w2057776, w2047, w883348, w233736]
def s4x228 : List W := [w1721376, w2057776, w2047, w30852, w1028888]
def s4x229 : List W := [w1721376, w860688, w2047, w2064052, w233736]
def s4x230 : List W := [w1721376, w860688, w2047, w30852, w2094904]
def s4x231 : List W := [w1721376, w63, w1986, w883348, w2094904]
def s4x232 : List W := [w1721376, w63, w1986, w2064052, w1028888]
def s4x233 : List W := [w63, w1722338, w30852, w1824040, w1236463]
def s4x234 : List W := [w63, w1986, w1735844, w1824040, w1236463]
def s4x235 : List W := [w1721376, w2047, w1735844, w233736, w1236463]
def s4x236 : List W := [w1721376, w2047, w233736, w2066299, w1236463]
def s4x237 : List W := [w1721376, w2047, w30852, w1824040, w1236463]
def s4x238 : List W := [w1721376, w2047, w30852, w1863415, w1236463]
def s4x239 : List W := [w1197088, w2047, w30852, w233736, w1236463]
def s4x240 : List W := [w1721376, w2047, w30852, w233736, w1760751]
def s4x241 : List W := [w1721376, w30852, w233736, w2095104, w1236463]
def s4x242 : List W := [w1721376, w2047, w32767, w233736, w1236463]
def s4x243 : List W := [w1721376, w30852, w32767, w233736, w1236463]
def s4x244 : List W := [w1721376, w2047, w30852, w233736, w1236991]
def s4x245 : List W := [w4096, w1721376, w2047, w233736, w1236463]
def s4x246 : List W := [w1721376, w2047, w22660, w233736, w1236463]
def s4x247 : List W := [w1721376, w2047, w30852, w168200, w1236463]
def s4x248 : List W := [w1721376, w2047, w30911, w233736, w1236463]
def s4x249 : List W := [w1721376, w2047, w30852, w233736, w1236479]
def s4x250 : List W := [w1721376, w2047, w32710, w233736, w1236463]
def s4x251 : List W := [w1721376, w2047, w30852, w233736, w1236975]
def s4x252 : List W := [w1721376, w1986, w30911, w233736, w1236479]
def s4x253 : List W := [w1721376, w30911, w32710, w233736, w1236463]
def s4x254 : List W := [w1721376, w63, w32710, w233736, w1236975]
def s4x255 : List W := [w1725472, w63, w1986, w233736, w1236463]
def s4x256 : List W := [w1721376, w4159, w1986, w233736, w1236463]
def s4x257 : List W := [w1721376, w63, w6082, w233736, w1236463]
def s4x258 : List W := [w1721376, w1986, w22719, w233736, w1236463]
def s4x259 : List W := [w1721376, w63, w24518, w233736, w1236463]
def s4x260 : List W := [w1721376, w63, w1986, w22660, w168200]
def s4x261 : List W := [w1197088, w860688, w2047, w30852, w233736]
def s4x262 : List W := [w1721376, w2047, w883348, w233736, w1236463]
def s4x263 : List W := [w1721376, w2047, w30852, w1028888, w1236463]
def s4x264 : List W := [w1721376, w860688, w2047, w22660, w233736]
def s4x265 : List W := [w1721376, w860688, w2047, w30852, w168200]
def s4x266 : List W := [w1721376, w860688, w1986, w22719, w233736]
def s4x267 : List W := [w1721376, w63, w860688, w24518, w233736]
def s4x268 : List W := [w1721376, w861712, w2047, w30852, w233736]
def s4x269 : List W := [w1721376, w860688, w2047, w31876, w233736]
def s4x270 : List W := [w1721376, w860688, w2047, w30852, w234760]
def s4x271 : List W := [w63, w860688, w30852, w1824040, w374813]
def s4x272 : List W := [w63, w860688, w1722338, w1735844, w1824040]
def s4x273 : List W := [w63, w860688, w1722338, w1824040, w2066299]
def s4x274 : List W := [w63, w860735, w1722338, w30852, w1824040]
def s4x275 : List W := [w860688, w1722338, w1722367, w30852, w1824040]
def s4x276 : List W := [w63, w860688, w1722338, w30911, w1824040]
def s4x277 : List W := [w860688, w1722338, w30852, w30911, w1824040]
def s4x278 : List W := [w63, w860688, w1722338, w30852, w273111]
def s4x279 : List W := [w63, w1722338, w2058226, w30852, w1824040]
def s4x280 : List W := [w63, w860688, w1722338, w883348, w1824040]
def s4x281 : List W := [w63, w860688, w1722338, w1736678, w1824040]
def s4x282 : List W := [w63, w860688, w30852, w1736678, w1824040]
def s4x283 : List W := [w20480, w63, w860688, w1722338, w1824040]
def s4x284 : List W := [w4096, w63, w860688, w1722338, w1824040]
def s4x285 : List W := [w1721376, w2058226, w1722367, w30852, w233736]
def s4x286 : List W := [w1721376, w860688, w1722367, w1736678, w233736]
def s4x287 : List W := [w1721376, w860688, w30911, w1736678, w233736]
def s4x288 : List W := [w1721376, w63, w1722338, w883348, w1028888]
def s4x289 : List W := [w1725472, w63, w860688, w1722338, w233736]
def s4x290 : List W := [w1721376, w4159, w860688, w1722338, w233736]
def s4x291 : List W := [w1721376, w63, w864784, w1722338, w233736]
def s4x292 : List W := [w1721376, w63, w860688, w1726434, w233736]
def s4x293 : List W := [w860688, w1722338, w2047, w30852, w1824040]
def s4x294 : List W := [w63, w1722338, w862162, w30852, w1824040]
def s4x295 : List W := [w63, w860688, w1722338, w32710, w1824040]
def s4x296 : List W := [w63, w860688, w1986, w1736678, w1824040]
def s4x297 : List W := [w1721376, w860688, w2047, w1736678, w233736]
def s4x298 : List W := [w63, w860688, w1735844, w1824040, w2095165]
def s4x299 : List W := [w1721376, w63, w883348, w1028888, w2095165]
def s4x300 : List W := [w1725472, w63, w860688, w233736, w2095165]
def s4x301 : List W := [w1721376, w4159, w860688, w233736, w2095165]
def s4x302 : List W := [w1721376, w63, w864784, w233736, w2095165]
def s4x303 : List W := [w1721376, w860176, w2047, w30852, w233736]
def s4x304 : List W := [w1721376, w860688, w2047, w30724, w233736]
def s4x305 : List W := [w1721376, w860176, w63, w32710, w233736]
def s4x306 : List W := [w1721376, w860688, w18431, w30852, w233736]
def s4x307 : List W := [w1721376, w877072, w2047, w30852, w233736]
def s4x308 : List W := [w1721376, w860688, w2047, w30852, w250120]
def s4x309 : List W := [w63, w860688, w1986, w1824040, w361307]
def s4x310 : List W := [w1721376, w860688, w2047, w233736, w361307]
def s4x311 : List W := [w63, w860735, w1986, w1735844, w1824040]
def s4x312 : List W := [w860688, w2047, w1735844, w1824040]
def s4x313 : List W := [w63, w860688, w2047, w1735844, w1824040]
def s4x314 : List W := [w860688, w1986, w2047, w1735844, w1824040]
def s4x315 : List W := [w860688, w1986, w1735844, w1735871, w1824040]
def s4x316 : List W := [w63, w860688, w1986, w1735844, w273111]
def s4x317 : List W := [w63, w1986, w862162, w1735844, w1824040]
def s4x318 : List W := [w63, w860688, w1735844, w1736678, w1824040]
def s4x319 : List W := [w1725472, w63, w860688, w1986, w1824040]
def s4x320 : List W := [w1721376, w860688, w2047, w1735844, w1824040]
def s4x321 : List W := [w860688, w2047, w1735844, w233736, w1824040]
def s4x322 : List W := [w1725472, w63, w860688, w1986, w233736]
def s4x323 : List W := [w1721376, w860688, w2047, w1735844, w1863415]
def s4x324 : List W := [w1721376, w860735, w2047, w1735844, w233736]
def s4x325 : List W := [w1721376, w860688, w1735844, w233736, w2095104]
def s4x326 : List W := [w1721376, w2047, w862207, w1735844, w233736]
def s4x327 : List W := [w1721376, w860688, w2047, w1735844, w1028888]
def s4x328 : List W := [w1721376, w860688, w2047, w1736703, w233736]
def s4x329 : List W := [w1721376, w860688, w1735844, w1736703, w233736]
def s4x330 : List W := [w135168, w1721376, w860688, w2047, w233736]
def s4x331 : List W := [w1721376, w862162, w2047, w1735844, w233736]
def s4x332 : List W := [w1721376, w860688, w1735871, w1736678, w233736]
def s4x333 : List W := [w1721376, w135231, w860688, w1986, w233736]
def s4x334 : List W := [w1721376, w63, w995856, w1986, w233736]
def s4x335 : List W := [w1721376, w63, w860688, w137154, w233736]
def s4x336 : List W := [w860688, w2047, w30852, w1735844, w1824040]
def s4x337 : List W := [w860688, w1986, w1735844, w30911, w1824040]
def s4x338 : List W := [w63, w860688, w1735844, w32710, w1824040]
def s4x339 : List W := [w1721376, w860688, w1735844, w32767, w233736]
def s4x340 : List W := [w1721376, w860688, w2047, w1824040, w2066299]
def s4x341 : List W := [w1721376, w860688, w2047, w1863415, w2066299]
def s4x342 : List W := [w1721376, w860688, w2047, w233736, w2082683]
def s4x343 : List W := [w1721376, w860735, w2047, w233736, w2066299]
def s4x344 : List W := [w1721376, w860688, w233736, w2066299, w2095104]
def s4x345 : List W := [w1721376, w2047, w862207, w233736, w2066299]
def s4x346 : List W := [w1721376, w860688, w2047, w1028888, w2066299]
def s4x347 : List W := [w1721376, w860688, w2047, w233736, w2074491]
def s4x348 : List W := [w1721376, w860688, w1915, w233736, w2066299]
def s4x349 : List W := [w1721376, w860688, w2047, w233736, w2066431]
def s4x350 : List W := [w1721376, w860688, w2047, w229640, w233736]
def s4x351 : List W := [w1721376, w860688, w2047, w233736, w2066303]
def s4x352 : List W := [w1721376, w862162, w2047, w233736, w2066299]
def s4x353 : List W := [w1721376, w860688, w2047, w233736, w2066427]
def s4x354 : List W := [w1721376, w860688, w2043, w233736, w2066299]
def s4x355 : List W := [w1721376, w860688, w1919, w233736, w2066299]
def s4x356 : List W := [w1721376, w860688, w32767, w233736, w2066299]
def s4x357 : List W := [w1721376, w860688, w1915, w30852, w233736]
def s4x358 : List W := [w1721376, w860688, w2043, w30852, w233736]
def s4x359 : List W := [w1721376, w860688, w1919, w30852, w233736]
def s4x360 : List W := [w1721376, w860688, w133119, w30852, w233736]
def s4x361 : List W := [w1721376, w991760, w2047, w30852, w233736]
def s4x362 : List W := [w1721376, w860688, w2047, w161924, w233736]
def s4x363 : List W := [w1721376, w860688, w2047, w30852, w273111]
def s4x364 : List W := [w1721376, w860735, w2047, w30852, w1824040]
def s4x365 : List W := [w860688, w2047, w1722367, w30852, w1824040]
def s4x366 : List W := [w1721376, w860688, w30852, w1824040, w2095104]
def s4x367 : List W := [w1721376, w2047, w862207, w30852, w1824040]
def s4x368 : List W := [w1721376, w860688, w2047, w883348, w1824040]
def s4x369 : List W := [w1721376, w860688, w2047, w32767, w1824040]
def s4x370 : List W := [w1721376, w860688, w30852, w32767, w1824040]
def s4x371 : List W := [w20480, w1721376, w860688, w2047, w1824040]
def s4x372 : List W := [w1721376, w860688, w2047, w30911, w1824040]
def s4x373 : List W := [w1721376, w862162, w2047, w30852, w1824040]
def s4x374 : List W := [w1721376, w860688, w2047, w32710, w1824040]
def s4x375 : List W := [w1721376, w860688, w30911, w32710, w1824040]
def s4x376 : List W := [w1721376, w20543, w860688, w1986, w1824040]
def s4x377 : List W := [w1721376, w63, w881168, w1986, w1824040]
def s4x378 : List W := [w1721376, w63, w860688, w22466, w1824040]
def s4x379 : List W := [w4096, w1721376, w860688, w2047, w1824040]
def s4x380 : List W := [w20480, w1721376, w860688, w2047, w233736]
def s4x381 : List W := [w1721376, w4159, w860688, w1986, w1824040]
def s4x382 : List W := [w1721376, w63, w864784, w1986, w1824040]
def s4x383 : List W := [w1721376, w63, w860688, w6082, w1824040]
def s4x384 : List W := [w1721376, w20543, w860688, w1986, w233736]
def s4x385 : List W := [w1721376, w63, w881168, w1986, w233736]
def s4x386 : List W := [w1721376, w63, w860688, w22466, w233736]
def s4x387 : List W := [w1721376, w860688, w2047, w30852, w1994487]
def s4x388 : List W := [w1721376, w860735, w2047, w30852, w1863415]
def s4x389 : List W := [w1721376, w860688, w30852, w1863415, w2095104]
def s4x390 : List W := [w1721376, w2047, w862207, w30852, w1863415]
def s4x391 : List W := [w1721376, w860688, w2047, w883348, w1863415]
def s4x392 : List W := [w1721376, w860688, w2047, w30852, w1928951]
def s4x393 : List W := [w1721376, w860688, w2047, w32767, w1863415]
def s4x394 : List W := [w1721376, w860688, w30852, w32767, w1863415]
def s4x395 : List W := [w1721376, w860688, w2047, w1863415, w1867511]
def s4x396 : List W := [w1721376, w860688, w2047, w30911, w1863415]
def s4x397 : List W := [w1721376, w862162, w2047, w30852, w1863415]
def s4x398 : List W := [w1721376, w860688, w2047, w32710, w1863415]
def s4x399 : List W := [w1721376, w860688, w30911, w32710, w1863415]
def s4x400 : List W := [w1721376, w860688, w2047, w1867511, w233736]
def s4x401 : List W := [w4096, w1721376, w860688, w2047, w1863415]
def s4x402 : List W := [w1725472, w63, w860688, w1986, w1863415]
def s4x403 : List W := [w1721376, w4159, w860688, w1986, w1863415]
def s4x404 : List W := [w1721376, w63, w864784, w1986, w1863415]
def s4x405 : List W := [w1721376, w63, w860688, w6082, w1863415]
def s4x406 : List W := [w1721392, w860688, w2047, w30852, w233736]
def s4x407 : List W := [w1721392, w860688, w1986, w30911, w233736]
def s4x408 : List W := [w1721376, w860688, w2002, w30911, w233736]
def s4x409 : List W := [w1721376, w860688, w2047, w30868, w233736]
def s4x410 : List W := [w1721376, w860688, w2047, w30852, w233752]
def s4x411 : List W := [w1721376, w860688, w1986, w30911, w233752]
def s4x412 : List W := [w1721376, w2047, w30852, w233736, w1236416]
def s4x413 : List W := [w1721376, w860735, w30852, w233736, w2095104]
def s4x414 : List W := [w1721376, w2047, w862207, w30852, w233736]
def s4x415 : List W := [w1721376, w860735, w2047, w883391, w233736]
def s4x416 : List W := [w1721376, w860735, w2047, w32767, w233736]
def s4x417 : List W := [w4096, w1721376, w860735, w2047, w233736]
def s4x418 : List W := [w1721376, w860735, w2047, w30911, w233736]
def s4x419 : List W := [w1721376, w860735, w2047, w32710, w233736]
def s4x420 : List W := [w1725472, w63, w860735, w1986, w233736]
def s4x421 : List W := [w1721376, w4159, w860735, w1986, w233736]
def s4x422 : List W := [w1721376, w63, w864831, w1986, w233736]
def s4x423 : List W := [w1721376, w63, w860735, w6082, w233736]
def s4x424 : List W := [w1721376, w860735, w2047, w883348, w233736]
def s4x425 : List W := [w1721376, w860688, w2047, w883391, w233736]
def s4x426 : List W := [w1721376, w860690, w2047, w30852, w233736]
def s4x427 : List W := [w1721376, w860688, w2047, w30854, w233736]
def s4x428 : List W := [w1721376, w861744, w2047, w30852, w233736]
def s4x429 : List W := [w1721376, w860688, w2047, w31908, w233736]
def s4x430 : List W := [w1721376, w860688, w2047, w30852, w234792]
def s4x431 : List W := [w1721376, w862207, w1722367, w30852, w233736]
def s4x432 : List W := [w1721376, w860688, w1722367, w32767, w233736]
def s4x433 : List W := [w1721376, w860688, w30852, w233736, w2096160]
def s4x434 : List W := [w1721376, w860688, w883348, w233736, w2095104]
def s4x435 : List W := [w1721376, w860688, w30852, w1028888, w2095104]
def s4x436 : List W := [w860160, w1721376, w30852, w233736, w2095104]
def s4x437 : List W := [w4096, w1721376, w860688, w233736, w2095104]
def s4x438 : List W := [w1721376, w860688, w30720, w233736, w2095104]
def s4x439 : List W := [w1721376, w860688, w30852, w233736, w2095236]
def s4x440 : List W := [w1721376, w862207, w30852, w233736, w2095104]
def s4x441 : List W := [w860160, w1721376, w2047, w30852, w233736]
def s4x442 : List W := [w1721376, w860688, w32767, w233736, w2095104]
def s4x443 : List W := [w1721376, w860688, w2047, w30720, w233736]
def s4x444 : List W := [w860688, w1721904, w2047, w30852, w233736]
def s4x445 : List W := [w1721376, w860688, w2047, w31380, w233736]
def s4x446 : List W := [w1721376, w860688, w2047, w30852, w234264]
def s4x447 : List W := [w1721376, w528, w860688, w32767, w233736]
def s4x448 : List W := [w1721376, w2047, w30852, w233736, w1234944]
def s4x449 : List W := [w1721376, w2047, w862207, w32767, w233736]
def s4x450 : List W := [w1721376, w862207, w30852, w233736, w235519]
def s4x451 : List W := [w1721376, w2047, w862207, w884735, w233736]
def s4x452 : List W := [w4096, w1721376, w2047, w862207, w233736]
def s4x453 : List W := [w1721376, w2047, w862207, w883348, w233736]
def s4x454 : List W := [w1721376, w860688, w2047, w884735, w233736]
def s4x455 : List W := [w1729568, w860688, w2047, w30852, w233736]
def s4x456 : List W := [w1721376, w860688, w10239, w30852, w233736]
def s4x457 : List W := [w1721376, w860688, w2047, w30852, w241928]
def s4x458 : List W := [w8192, w1721376, w860688, w32767, w233736]
def s4x459 : List W := [w1721376, w860688, w2047, w233736, w1213803]
def s4x460 : List W := [w1721376, w2047, w883348, w1028888]
def s4x461 : List W := [w1721376, w860688, w2047, w883348, w1028888]
def s4x462 : List W := [w1721376, w2047, w883348, w233736, w1028888]
def s4x463 : List W := [w69632, w1721376, w860688, w2047, w233736]
def s4x464 : List W := [w1721376, w2047, w30852, w883348, w1028888]
def s4x465 : List W := [w1786912, w860688, w2047, w30852, w233736]
def s4x466 : List W := [w1721376, w860688, w67583, w30852, w233736]
def s4x467 : List W := [w1721376, w860688, w2047, w96388, w233736]
def s4x468 : List W := [w1721376, w860688, w2047, w30852, w1068263]
def s4x469 : List W := [w1721376, w860688, w2047, w32767, w1028888]
def s4x470 : List W := [w1721376, w860688, w30852, w32767, w1028888]
def s4x471 : List W := [w1721376, w792, w860688, w30852, w1028888]
def s4x472 : List W := [w12288, w1721376, w860688, w2047, w1028888]
def s4x473 : List W := [w1721376, w792, w860688, w30852, w233736]
def s4x474 : List W := [w4096, w1721376, w860688, w2047, w1028888]
def s4x475 : List W := [w12288, w1721376, w860688, w2047, w233736]
def s4x476 : List W := [w1721508, w860688, w2047, w30852, w233736]
def s4x477 : List W := [w1721376, w860820, w2047, w30852, w233736]
def s4x478 : List W := [w1721376, w860688, w2047, w30852, w233868]
def s4x479 : List W := [w1721376, w860688, w2047, w233736, w2064384]
def s4x480 : List W := [w1721376, w860688, w32767, w233736, w235519]
def s4x481 : List W := [w4360, w1721376, w860688, w2047]
def s4x482 : List W := [w4360, w1721376, w860688, w2047, w32767]
def s4x483 : List W := [w4360, w1721376, w860688, w2047, w233736]
def s4x484 : List W := [w1721376, w860688, w30852, w233736, w2064384]
def s4x485 : List W := [w1721376, w860688, w32767, w233736, w260492]
def s4x486 : List W := [w4360, w1721376, w860688, w30852, w32767]
def s4x487 : List W := [w4360, w1721376, w860688, w2047, w30852]
def s4x488 : List W := [w1721640, w860688, w2047, w30852, w233736]
def s4x489 : List W := [w1721376, w860952, w2047, w30852, w233736]
def s4x490 : List W := [w1721376, w860688, w2047, w31116, w233736]
def s4x491 : List W := [w264, w4096, w1721376, w860688, w2047]
def s4x492 : List W := [w1721376, w4228, w860688, w2047, w233736]
def s4x493 : List W := [w1725472, w860688, w2047, w233736]
def s4x494 : List W := [w4096, w1725472, w860688, w2047, w233736]
def s4x495 : List W := [w1721376, w1725472, w860688, w2047, w233736]
def s4x496 : List W := [w1721376, w860688, w2047, w233736, w2093055]
def s4x497 : List W := [w1721376, w864784, w2047, w233736]
def s4x498 : List W := [w4096, w1721376, w864784, w2047, w233736]
def s4x499 : List W := [w1721376, w860688, w864784, w2047, w233736]
def s4x500 : List W := [w1721376, w860688, w6143, w233736]
def s4x501 : List W := [w4096, w1721376, w860688, w6143, w233736]
def s4x502 : List W := [w1721376, w860688, w2047, w6143, w233736]
def s4x503 : List W := [w1725472, w860688, w2047, w30852, w233736]
def s4x504 : List W := [w1721376, w864784, w2047, w30852, w233736]
def s4x505 : List W := [w1721376, w860688, w6143, w30852, w233736]
def s4x506 : List W := [w73728, w1721376, w2047, w30852, w233736]
def s4x507 : List W := [w1721376, w860688, w30911, w233736, w2095104]
def s4x508 : List W := [w1721380, w860688, w2047, w30852, w233736]
def s4x509 : List W := [w1721376, w860692, w2047, w30852, w233736]
def s4x510 : List W := [w1721376, w860688, w2047, w30852, w233740]
def s4x511 : List W := [w1721376, w860688, w2047, w233736, w2066240]
def s4x512 : List W := [w1721376, w2047, w862207, w30911, w233736]
def s4x513 : List W := [w1721376, w860688, w2047, w30911, w1028888]
def s4x514 : List W := [w1721376, w860688, w2047, w32767, w233736]
def s4x515 : List W := [w4104, w1721376, w860688, w2047, w233736]
def s4x516 : List W := [w1721376, w860688, w30852, w32767, w233736]
def s4x517 : List W := [w1721384, w860688, w2047, w30852, w233736]
def s4x518 : List W := [w1721376, w860696, w2047, w30852, w233736]
def s4x519 : List W := [w1721376, w860688, w2047, w30860, w233736]
def s4x520 : List W := [w1721376, w4100, w860688, w2047, w233736]
def s4x521 : List W := [w1721376, w63, w2047, w883348, w1028888]
def s4x522 : List W := [w4360, w1721376, w63, w860688, w2047]
def s4x523 : List W := [w1725472, w63, w860688, w2047, w233736]
def s4x524 : List W := [w1721376, w4159, w860688, w2047, w233736]
def s4x525 : List W := [w1721376, w63, w864784, w2047, w233736]
def s4x526 : List W := [w1721376, w63, w860688, w6143, w233736]
def s4x527 : List W := [w1721376, w862162, w30852, w233736, w2095104]
def s4x528 : List W := [w1721376, w860688, w32710, w233736, w2095104]
def s4x529 : List W := [w1721888, w860688, w2047, w30852, w233736]
def s4x530 : List W := [w1721376, w860688, w2047, w31364, w233736]
def s4x531 : List W := [w1721376, w860688, w2047, w30852, w234248]
def s4x532 : List W := [w1721376, w2047, w30852, w233736, w1234989]
def s4x533 : List W := [w1721376, w862162, w2047, w884694, w233736]
def s4x534 : List W := [w1721376, w862162, w2047, w32767, w233736]
def s4x535 : List W := [w4096, w1721376, w862162, w2047, w233736]
def s4x536 : List W := [w1721376, w862162, w2047, w883348, w233736]
def s4x537 : List W := [w1721376, w860688, w2047, w884694, w233736]
def s4x538 : List W := [w1721376, w862162, w2047, w32710, w233736]
def s4x539 : List W := [w1721376, w2047, w862207, w32710, w233736]
def s4x540 : List W := [w1721376, w1986, w2047, w883348, w1028888]
def s4x541 : List W := [w1721376, w860688, w2047, w32710, w1028888]
def s4x542 : List W := [w1721504, w860688, w2047, w30852, w233736]
def s4x543 : List W := [w1721376, w860816, w2047, w30852, w233736]
def s4x544 : List W := [w1721376, w860688, w2047, w30852, w233864]
def s4x545 : List W := [w1721376, w860688, w2047, w233736, w2064441]
def s4x546 : List W := [w4352, w1721376, w860688, w2047, w233736]
def s4x547 : List W := [w1721632, w860688, w2047, w30852, w233736]
def s4x548 : List W := [w1721376, w860944, w2047, w30852, w233736]
def s4x549 : List W := [w1721376, w860688, w2047, w31108, w233736]
def s4x550 : List W := [w1721376, w4224, w860688, w2047, w233736]
def s4x551 : List W := [w4360, w1721376, w860688, w1986, w2047]
def s4x552 : List W := [w1725472, w860688, w1986, w2047, w233736]
def s4x553 : List W := [w1721376, w864784, w1986, w2047, w233736]
def s4x554 : List W := [w1721376, w860688, w6082, w2047, w233736]
def s4x555 : List W := [w1721376, w860688, w1986, w6143, w233736]
def s4x556 : List W := [w1721376, w862162, w2047, w30911, w233736]
def s4x557 : List W := [w4360, w1721376, w63, w860688, w1986]
def s4x558 : List W := [w1721376, w4159, w860688, w1986, w233736]
def s4x559 : List W := [w1725480, w63, w860688, w1986, w233736]
def s4x560 : List W := [w1721376, w63, w864792, w1986, w233736]
def s4x561 : List W := [w1721376, w63, w860688, w6090, w233736]
def s4x562 : List W := [w1721376, w860688, w32710, w233736, w2066240]
def s4x563 : List W := [w1729568, w860688, w1986, w30911, w233736]
def s4x564 : List W := [w1721376, w860688, w10178, w30911, w233736]
def s4x565 : List W := [w1721376, w860688, w1986, w30911, w241928]
def s4x566 : List W := [w1721376, w860688, w30911, w32710, w1028888]
def s4x567 : List W := [w1721376, w860688, w30911, w233736, w2064441]
def s4x568 : List W := [w73728, w1721376, w1986, w30911, w233736]
def s4x569 : List W := [w1721376, w63, w864788, w1986, w233736]
def s4x570 : List W := [w1721376, w63, w860688, w6086, w233736]
def s4x571 : List W := [w63, w1721888, w860688, w32710, w233736]
def s4x572 : List W := [w1721376, w860688, w575, w32710, w233736]
def s4x573 : List W := [w1721376, w63, w860688, w32710, w234248]
def s4x574 : List W := [w1725472, w63, w1986, w862162, w233736]
def s4x575 : List W := [w1721376, w4159, w1986, w862162, w233736]
def s4x576 : List W := [w1721376, w63, w6082, w862162, w233736]
def s4x577 : List W := [w1721376, w63, w1986, w866258, w233736]
def s4x578 : List W := [w1729568, w63, w860688, w32710, w233736]
def s4x579 : List W := [w1721376, w8255, w860688, w32710, w233736]
def s4x580 : List W := [w1721376, w63, w860688, w32710, w241928]
def s4x581 : List W := [w1721376, w63, w1986, w1213803, w1028888]
def s4x582 : List W := [w1721376, w63, w1986, w1068263, w883348]
def s4x583 : List W := [w1721376, w24, w1986, w883348, w1028888]
def s4x584 : List W := [w1721376, w63, w768, w883348, w1028888]
def s4x585 : List W := [w1721376, w63, w864784, w1986, w1028888]
def s4x586 : List W := [w1721376, w63, w864784, w1986, w233736]
def s4x587 : List W := [w1791008, w63, w860688, w1986, w233736]
def s4x588 : List W := [w1721376, w69695, w860688, w1986, w233736]
def s4x589 : List W := [w1721376, w63, w860688, w71618, w233736]
def s4x590 : List W := [w1721376, w860688, w2010, w30852, w1028888]
def s4x591 : List W := [w1721376, w860688, w831, w30852, w1028888]
def s4x592 : List W := [w1733664, w63, w860688, w1986, w1028888]
def s4x593 : List W := [w1721376, w860688, w2010, w30852, w233736]
def s4x594 : List W := [w1721376, w860688, w831, w30852, w233736]
def s4x595 : List W := [w1725472, w63, w860688, w1986, w1028888]
def s4x596 : List W := [w1721376, w4159, w860688, w1986, w1028888]
def s4x597 : List W := [w1721376, w63, w860688, w6082, w1028888]
def s4x598 : List W := [w1733664, w63, w860688, w1986, w233736]
def s4x599 : List W := [w1721376, w63, w860688, w6082, w233736]
def s4x600 : List W := [w1725728, w63, w860688, w1986, w233736]
def s4x601 : List W := [w1721376, w4415, w860688, w1986, w233736]
def s4x602 : List W := [w1721376, w63, w865040, w1986, w233736]
def s4x603 : List W := [w73728, w1721376, w63, w32710, w233736]
def s4x604 : List W := [w1721376, w4287, w860688, w1986, w233736]
def s4x605 : List W := [w1721376, w63, w864912, w1986, w233736]
def s4x606 : List W := [w1725472, w1725503, w860688, w1986, w233736]
def s4x607 : List W := [w63, w860688, w1986, w233736, w371679]
def s4x608 : List W := [w1725472, w63, w2061872, w1986, w233736]
def s4x609 : List W := [w1725472, w63, w860688, w1726434, w233736]
def s4x610 : List W := [w1725472, w4159, w860688, w1986, w233736]
def s4x611 : List W := [w1725472, w63, w864784, w1986, w233736]
def s4x612 : List W := [w1725472, w63, w860688, w6082, w233736]
def s4x613 : List W := [w1721376, w860688, w1986, w233736, w2092992]
def s4x614 : List W := [w1721376, w4159, w864831, w1986, w233736]
def s4x615 : List W := [w1721376, w4159, w860688, w6143, w233736]
def s4x616 : List W := [w1721376, w4159, w864784, w1986, w233736]
def s4x617 : List W := [w1721376, w4159, w860688, w6082, w233736]
def s4x618 : List W := [w63, w864784, w2061872, w1986, w233736]
def s4x619 : List W := [w1721376, w63, w1986, w233736, w1232367]
def s4x620 : List W := [w1721376, w63, w864784, w6082, w233736]
def s4x621 : List W := [w1721376, w63, w860688, w233736, w2091069]
def s4x622 : List W := [w1721376, w860688, w6082, w6143, w233736]
def s4x623 : List W := [w1721376, w63, w6082, w866258, w233736]
def s4x624 : List W := [w1795104, w63, w1986, w30852, w233736]
def s5x0 : List W := [w63, w860688, w1986, w30852, w233736, w375775]
def s5x1 : List W := [w1721376, w860688, w1986, w30852, w233736, w2097088]
def s5x2 : List W := [w1721376, w63, w860720, w1986, w30852, w233736]
def s5x3 : List W := [w1721376, w63, w1986, w30852, w233736, w1236463]
def s5x4 : List W := [w1721376, w63, w860688, w2018, w30852, w233736]
def s5x5 : List W := [w1721376, w63, w860688, w30852, w233736, w2095165]
def s5x6 : List W := [w1721376, w63, w860688, w1986, w30884, w233736]
def s5x7 : List W := [w1721376, w63, w860688, w1986, w233736, w2066299]
def s5x8 : List W := [w1721376, w63, w860688, w1986, w30852, w233768]
def s5x9 : List W := [w1721376, w63, w860688, w1986, w30852, w1863415]
def s5x10 : List W := [w32, w1721376, w860688, w2047, w30852, w233736]
def s5x11 : List W := [w1721407, w860688, w1986, w30852, w233736, w375775]
def s5x12 : List W := [w1721376, w860688, w1986, w30852, w233736, w375744]
def s5x13 : List W := [w1721376, w1721407, w2057776, w1986, w30852, w233736]
def s5x14 : List W := [w1721376, w1721407, w1986, w30852, w233736, w1236463]
def s5x15 : List W := [w1721376, w1721407, w860688, w1722338, w30852, w233736]
def s5x16 : List W := [w1721376, w1721407, w860688, w30852, w233736, w2095165]
def s5x17 : List W := [w1721376, w1721407, w860688, w1986, w1735844, w233736]
def s5x18 : List W := [w1721376, w1721407, w860688, w1986, w233736, w2066299]
def s5x19 : List W := [w1721407, w860688, w1986, w30852, w1824040]
def s5x20 : List W := [w1721376, w1721407, w860688, w1986, w30852, w1824040]
def s5x21 : List W := [w1721407, w860688, w1986, w30852, w233736, w1824040]
def s5x22 : List W := [w1721376, w1721407, w860688, w1986, w30852, w1863415]
def s5x23 : List W := [w1721376, w1721407, w2057791, w1986, w30852, w233736]
def s5x24 : List W := [w1721376, w860688, w1722367, w30852, w233736]
def s5x25 : List W := [w1721376, w1721407, w860688, w1722367, w30852, w233736]
def s5x26 : List W := [w1721376, w860688, w1986, w1722367, w30852, w233736]
def s5x27 : List W := [w1721376, w1721407, w860688, w1986, w1735871, w233736]
def s5x28 : List W := [w1721376, w860688, w1986, w30852, w1735871, w233736]
def s5x29 : List W := [w1721376, w1721407, w1986, w862162, w30852, w233736]
def s5x30 : List W := [w1721376, w1721407, w860688, w1986, w883348, w233736]
def s5x31 : List W := [w1721376, w1721407, w860688, w1986, w30852, w1028888]
def s5x32 : List W := [w1721376, w1721407, w860688, w1986, w32710, w233736]
def s5x33 : List W := [w1721376, w1721407, w860688, w30852, w32710, w233736]
def s5x34 : List W := [w4096, w1721376, w1721407, w860688, w1986, w233736]
def s5x35 : List W := [w63, w1721407, w860688, w1986, w30852, w1824040]
def s5x36 : List W := [w1721376, w1721407, w860735, w1986, w30852, w233736]
def s5x37 : List W := [w1721376, w1721407, w860688, w2047, w30852, w233736]
def s5x38 : List W := [w1721376, w1721407, w860688, w1986, w30911, w233736]
def s5x39 : List W := [w1721376, w63, w2057791, w1986, w30852, w233736]
def s5x40 : List W := [w1721376, w63, w860688, w1722367, w30852, w233736]
def s5x41 : List W := [w1721376, w63, w860688, w1986, w1735871, w233736]
def s5x42 : List W := [w63, w860735, w1986, w30852, w233736, w375775]
def s5x43 : List W := [w860688, w1986, w30852, w233736, w2097088, w375775]
def s5x44 : List W := [w63, w1986, w30852, w233736, w1236463, w375775]
def s5x45 : List W := [w860688, w2047, w30852, w233736, w375775]
def s5x46 : List W := [w63, w860688, w2047, w30852, w233736, w375775]
def s5x47 : List W := [w860688, w1986, w2047, w30852, w233736, w375775]
def s5x48 : List W := [w63, w860688, w30852, w233736, w2095165, w375775]
def s5x49 : List W := [w63, w860688, w1986, w30911, w233736, w375775]
def s5x50 : List W := [w860688, w1986, w30852, w30911, w233736, w375775]
def s5x51 : List W := [w63, w860688, w1986, w233736, w2066299, w375775]
def s5x52 : List W := [w63, w860688, w1986, w30852, w1863415, w375775]
def s5x53 : List W := [w31, w860688, w1986, w30852, w233736, w375775]
def s5x54 : List W := [w1721376, w63, w860688, w1986, w30852, w233736]
def s5x55 : List W := [w63, w1986, w862162, w30852, w233736, w375775]
def s5x56 : List W := [w63, w860688, w1986, w883348, w233736, w375775]
def s5x57 : List W := [w63, w860688, w1986, w30852, w1028888, w375775]
def s5x58 : List W := [w63, w336400, w1986, w30852, w233736, w375775]
def s5x59 : List W := [w63, w860688, w1986, w30852, w233736, w900063]
def s5x60 : List W := [w63, w860688, w1986, w32710, w233736, w375775]
def s5x61 : List W := [w63, w860688, w30852, w32710, w233736, w375775]
def s5x62 : List W := [w63, w860688, w962, w30852, w233736, w375775]
def s5x63 : List W := [w4096, w63, w860688, w1986, w233736, w375775]
def s5x64 : List W := [w63, w860688, w1986, w14468, w233736, w375775]
def s5x65 : List W := [w63, w860688, w1986, w30852, w102664, w375775]
def s5x66 : List W := [w63, w2057776, w1986, w30852, w233736, w375775]
def s5x67 : List W := [w63, w860688, w1722338, w30852, w233736, w375775]
def s5x68 : List W := [w63, w860688, w1986, w1735844, w233736, w375775]
def s5x69 : List W := [w63, w860688, w1986, w30852, w1824040, w375775]
def s5x70 : List W := [w1721376, w860688, w2047, w30852, w233736, w375775]
def s5x71 : List W := [w1721376, w31, w860688, w1986, w30852, w233736]
def s5x72 : List W := [w1721376, w63, w336400, w1986, w30852, w233736]
def s5x73 : List W := [w1721376, w63, w860688, w962, w30852, w233736]
def s5x74 : List W := [w1721376, w63, w860688, w1986, w14468, w233736]
def s5x75 : List W := [w1721376, w63, w860688, w1986, w30852, w102664]
def s5x76 : List W := [w1721376, w2057776, w1986, w30852, w233736, w2097088]
def s5x77 : List W := [w860688, w2057776, w1986, w30852, w233736, w2097088]
def s5x78 : List W := [w1721376, w1986, w30852, w233736, w1236463, w2097088]
def s5x79 : List W := [w1721376, w860688, w1722338, w30852, w233736, w2097088]
def s5x80 : List W := [w1721376, w860688, w30852, w233736, w2095165, w2097088]
def s5x81 : List W := [w1721376, w860688, w1986, w1735844, w233736, w2097088]
def s5x82 : List W := [w1721376, w860688, w1986, w233736, w2066299, w2097088]
def s5x83 : List W := [w1721376, w860688, w1986, w30852, w1824040, w2097088]
def s5x84 : List W := [w1721376, w860688, w1986, w30852, w1863415, w2097088]
def s5x85 : List W := [w1721376, w860688, w1986, w30852, w233736, w2097120]
def s5x86 : List W := [w1721376, w1986, w862162, w30852, w233736, w2097088]
def s5x87 : List W := [w1721376, w860688, w1986, w883348, w233736, w2097088]
def s5x88 : List W := [w1721376, w860688, w1986, w30852, w1028888, w2097088]
def s5x89 : List W := [w1721376, w860672, w1986, w30852, w233736, w2097088]
def s5x90 : List W := [w1721376, w860688, w1986, w32710, w233736, w2097088]
def s5x91 : List W := [w1721376, w860688, w30852, w32710, w233736, w2097088]
def s5x92 : List W := [w1721376, w860688, w1984, w30852, w233736, w2097088]
def s5x93 : List W := [w1721376, w860688, w1986, w30852, w233736, w2097090]
def s5x94 : List W := [w4096, w1721376, w860688, w1986, w233736, w2097088]
def s5x95 : List W := [w1721376, w860688, w1986, w30848, w233736, w2097088]
def s5x96 : List W := [w1721376, w860688, w1986, w30852, w233736, w2097092]
def s5x97 : List W := [w1721376, w860735, w1986, w30852, w233736, w2097088]
def s5x98 : List W := [w1721376, w860688, w2047, w30852, w233736, w2097088]
def s5x99 : List W := [w1721376, w860688, w1986, w30911, w233736, w2097088]
def s5x100 : List W := [w1721376, w63, w860672, w1986, w30852, w233736]
def s5x101 : List W := [w1721376, w63, w860688, w1984, w30852, w233736]
def s5x102 : List W := [w1721376, w63, w860688, w1986, w30848, w233736]
def s5x103 : List W := [w1721376, w524351, w860688, w1986, w30852, w233736]
def s5x104 : List W := [w1721376, w63, w860688, w526274, w30852, w233736]
def s5x105 : List W := [w1721376, w63, w860688, w1986, w555140, w233736]
def s5x106 : List W := [w1721376, w63, w860688, w1986, w30852, w758024]
def s5x107 : List W := [w524288, w1721376, w860688, w2047, w30852, w233736]
def s5x108 : List W := [w1721376, w63, w1986, w30852, w233736, w39375]
def s5x109 : List W := [w1721376, w63, w2057776, w1722338, w30852, w233736]
def s5x110 : List W := [w1721376, w63, w2057776, w30852, w233736, w2095165]
def s5x111 : List W := [w63, w2057776, w1986, w1735844, w233736]
def s5x112 : List W := [w1721376, w63, w2057776, w1986, w1735844, w233736]
def s5x113 : List W := [w63, w2057776, w1986, w30852, w1735844, w233736]
def s5x114 : List W := [w1721376, w63, w2057776, w1986, w233736, w2066299]
def s5x115 : List W := [w63, w2057776, w1986, w30852, w1824040]
def s5x116 : List W := [w1721376, w63, w2057776, w1986, w30852, w1824040]
def s5x117 : List W := [w63, w2057776, w1986, w30852, w233736, w1824040]
def s5x118 : List W := [w1721376, w63, w2057776, w1986, w30852, w1863415]
def s5x119 : List W := [w1721376, w2057776, w2047, w30852, w233736]
def s5x120 : List W := [w1721376, w63, w2057776, w2047, w30852, w233736]
def s5x121 : List W := [w1721376, w2057776, w1986, w2047, w30852, w233736]
def s5x122 : List W := [w1721376, w63, w2057776, w1986, w30911, w233736]
def s5x123 : List W := [w1721376, w2057776, w1986, w30852, w30911, w233736]
def s5x124 : List W := [w1721376, w63, w1986, w2058226, w30852, w233736]
def s5x125 : List W := [w1721376, w63, w2057776, w1986, w2064052, w233736]
def s5x126 : List W := [w1721376, w63, w2057776, w1986, w30852, w2094904]
def s5x127 : List W := [w1721376, w63, w2057776, w1986, w32710, w233736]
def s5x128 : List W := [w1721376, w63, w2057776, w30852, w32710, w233736]
def s5x129 : List W := [w4096, w1721376, w63, w2057776, w1986, w233736]
def s5x130 : List W := [w63, w2057776, w1986, w30852, w233736, w1236463]
def s5x131 : List W := [w63, w860688, w1986, w30852, w233736, w39375]
def s5x132 : List W := [w860688, w2057776, w2047, w30852, w233736]
def s5x133 : List W := [w63, w860688, w2057776, w2047, w30852, w233736]
def s5x134 : List W := [w860688, w2057776, w1986, w2047, w30852, w233736]
def s5x135 : List W := [w63, w860688, w2057776, w30852, w233736, w2095165]
def s5x136 : List W := [w63, w860688, w2057776, w1986, w30911, w233736]
def s5x137 : List W := [w860688, w2057776, w1986, w30852, w30911, w233736]
def s5x138 : List W := [w63, w860688, w2057776, w1986, w233736, w2066299]
def s5x139 : List W := [w63, w860688, w2057776, w1986, w30852, w1863415]
def s5x140 : List W := [w63, w2057776, w1986, w883348, w233736]
def s5x141 : List W := [w63, w860688, w2057776, w1986, w883348, w233736]
def s5x142 : List W := [w63, w2057776, w1986, w30852, w883348, w233736]
def s5x143 : List W := [w63, w2057776, w1986, w30852, w1028888]
def s5x144 : List W := [w63, w860688, w2057776, w1986, w30852, w1028888]
def s5x145 : List W := [w63, w2057776, w1986, w30852, w233736, w1028888]
def s5x146 : List W := [w63, w860688, w2057776, w1986, w2064052, w233736]
def s5x147 : List W := [w63, w860688, w2057776, w1986, w30852, w2094904]
def s5x148 : List W := [w63, w860688, w2057776, w1986, w32710, w233736]
def s5x149 : List W := [w63, w860688, w2057776, w30852, w32710, w233736]
def s5x150 : List W := [w4096, w63, w860688, w2057776, w1986, w233736]
def s5x151 : List W := [w63, w860688, w2057776, w1986, w1735844, w233736]
def s5x152 : List W := [w63, w860688, w2057776, w1986, w30852, w1824040]
def s5x153 : List W := [w1721376, w860688, w2057776, w2047, w30852, w233736]
def s5x154 : List W := [w1721376, w63, w2057776, w1986, w883348, w233736]
def s5x155 : List W := [w1721376, w63, w2057776, w1986, w30852, w1028888]
def s5x156 : List W := [w1721376, w63, w860688, w1986, w2064052, w233736]
def s5x157 : List W := [w1721376, w63, w860688, w1986, w30852, w2094904]
def s5x158 : List W := [w1721376, w63, w1722338, w30852, w233736, w1236463]
def s5x159 : List W := [w1721376, w63, w30852, w233736, w2095165, w1236463]
def s5x160 : List W := [w1721376, w63, w1986, w1735844, w233736, w1236463]
def s5x161 : List W := [w1721376, w63, w1986, w233736, w2066299, w1236463]
def s5x162 : List W := [w1721376, w63, w1986, w30852, w1824040, w1236463]
def s5x163 : List W := [w1721376, w63, w1986, w30852, w1863415, w1236463]
def s5x164 : List W := [w1197088, w63, w1986, w30852, w233736, w1236463]
def s5x165 : List W := [w1721376, w63, w1986, w30852, w233736, w1760751]
def s5x166 : List W := [w1721376, w2047, w30852, w233736, w1236463]
def s5x167 : List W := [w1721376, w63, w2047, w30852, w233736, w1236463]
def s5x168 : List W := [w1721376, w1986, w2047, w30852, w233736, w1236463]
def s5x169 : List W := [w1721376, w63, w1986, w30911, w233736, w1236463]
def s5x170 : List W := [w1721376, w1986, w30852, w30911, w233736, w1236463]
def s5x171 : List W := [w1721376, w63, w1986, w30852, w233736, w1236479]
def s5x172 : List W := [w1721376, w63, w1986, w32710, w233736, w1236463]
def s5x173 : List W := [w1721376, w63, w30852, w32710, w233736, w1236463]
def s5x174 : List W := [w1721376, w63, w1986, w30852, w233736, w1236975]
def s5x175 : List W := [w4096, w1721376, w63, w1986, w233736, w1236463]
def s5x176 : List W := [w1721376, w63, w1986, w22660, w233736, w1236463]
def s5x177 : List W := [w1721376, w63, w1986, w30852, w168200, w1236463]
def s5x178 : List W := [w1197088, w63, w860688, w1986, w30852, w233736]
def s5x179 : List W := [w1721376, w860688, w2047, w30852, w233736, w1236463]
def s5x180 : List W := [w1721376, w63, w1986, w883348, w233736, w1236463]
def s5x181 : List W := [w1721376, w63, w1986, w30852, w1028888, w1236463]
def s5x182 : List W := [w1721376, w63, w860688, w1986, w22660, w233736]
def s5x183 : List W := [w1721376, w63, w860688, w1986, w30852, w168200]
def s5x184 : List W := [w1721376, w1087, w860688, w1986, w30852, w233736]
def s5x185 : List W := [w1721376, w63, w861712, w1986, w30852, w233736]
def s5x186 : List W := [w1721376, w63, w860688, w1986, w31876, w233736]
def s5x187 : List W := [w1721376, w63, w860688, w1986, w30852, w234760]
def s5x188 : List W := [w1024, w1721376, w860688, w2047, w30852, w233736]
def s5x189 : List W := [w1721376, w63, w860688, w30852, w233736, w374813]
def s5x190 : List W := [w1721376, w63, w860688, w1722338, w1735844, w233736]
def s5x191 : List W := [w1721376, w63, w860688, w1722338, w233736, w2066299]
def s5x192 : List W := [w63, w860688, w1722338, w30852, w1824040]
def s5x193 : List W := [w1721376, w63, w860688, w1722338, w30852, w1824040]
def s5x194 : List W := [w63, w860688, w1722338, w30852, w233736, w1824040]
def s5x195 : List W := [w1721376, w63, w860688, w1722338, w30852, w1863415]
def s5x196 : List W := [w1721376, w63, w860735, w1722338, w30852, w233736]
def s5x197 : List W := [w1721376, w860688, w1722338, w1722367, w30852, w233736]
def s5x198 : List W := [w1721376, w63, w860688, w1722338, w30911, w233736]
def s5x199 : List W := [w1721376, w860688, w1722338, w30852, w30911, w233736]
def s5x200 : List W := [w1721376, w63, w1722338, w2058226, w30852, w233736]
def s5x201 : List W := [w1721376, w63, w860688, w1722338, w883348, w233736]
def s5x202 : List W := [w1721376, w63, w860688, w1722338, w30852, w1028888]
def s5x203 : List W := [w1721376, w63, w860688, w1722338, w1736678, w233736]
def s5x204 : List W := [w1721376, w63, w860688, w30852, w1736678, w233736]
def s5x205 : List W := [w4096, w1721376, w63, w860688, w1722338, w233736]
def s5x206 : List W := [w63, w860688, w1986, w1722338, w30852, w1824040]
def s5x207 : List W := [w1721376, w860688, w1722338, w2047, w30852, w233736]
def s5x208 : List W := [w1721376, w63, w1722338, w862162, w30852, w233736]
def s5x209 : List W := [w1721376, w63, w860688, w1722338, w32710, w233736]
def s5x210 : List W := [w1721376, w63, w860688, w1986, w1736678, w233736]
def s5x211 : List W := [w1721376, w63, w860688, w1735844, w233736, w2095165]
def s5x212 : List W := [w1721376, w63, w860688, w233736, w2066299, w2095165]
def s5x213 : List W := [w1721376, w63, w860688, w30852, w1824040, w2095165]
def s5x214 : List W := [w1721376, w63, w860688, w30852, w1863415, w2095165]
def s5x215 : List W := [w1721376, w63, w860688, w30852, w233736, w2096189]
def s5x216 : List W := [w1721376, w63, w860735, w30852, w233736, w2095165]
def s5x217 : List W := [w1721376, w63, w860688, w30911, w233736, w2095165]
def s5x218 : List W := [w1721376, w860688, w30852, w30911, w233736, w2095165]
def s5x219 : List W := [w1721376, w61, w860688, w30852, w233736, w2095165]
def s5x220 : List W := [w1721376, w63, w860688, w30852, w233736, w2095167]
def s5x221 : List W := [w1721376, w63, w860688, w883348, w233736, w2095165]
def s5x222 : List W := [w1721376, w63, w860688, w30852, w1028888, w2095165]
def s5x223 : List W := [w1721376, w860176, w63, w30852, w233736, w2095165]
def s5x224 : List W := [w4096, w1721376, w63, w860688, w233736, w2095165]
def s5x225 : List W := [w1721376, w63, w860688, w30724, w233736, w2095165]
def s5x226 : List W := [w1721376, w63, w860688, w30852, w233736, w2095293]
def s5x227 : List W := [w1721376, w860688, w2047, w30852, w233736, w2095165]
def s5x228 : List W := [w1721376, w61, w860688, w1986, w30852, w233736]
def s5x229 : List W := [w1721376, w63, w862162, w30852, w233736, w2095165]
def s5x230 : List W := [w1721376, w860176, w63, w1986, w30852, w233736]
def s5x231 : List W := [w1721376, w63, w860688, w32710, w233736, w2095165]
def s5x232 : List W := [w1721376, w63, w860688, w1986, w30724, w233736]
def s5x233 : List W := [w1721376, w16447, w860688, w1986, w30852, w233736]
def s5x234 : List W := [w1721376, w63, w877072, w1986, w30852, w233736]
def s5x235 : List W := [w1721376, w63, w860688, w18370, w30852, w233736]
def s5x236 : List W := [w1721376, w63, w860688, w1986, w30852, w250120]
def s5x237 : List W := [w16384, w1721376, w860688, w2047, w30852, w233736]
def s5x238 : List W := [w1721376, w63, w860688, w1986, w233736, w361307]
def s5x239 : List W := [w63, w860688, w1986, w1735844, w1824040]
def s5x240 : List W := [w1721376, w63, w860688, w1986, w1735844, w1824040]
def s5x241 : List W := [w63, w860688, w1986, w1735844, w233736, w1824040]
def s5x242 : List W := [w1721376, w63, w860688, w1986, w1735844, w1863415]
def s5x243 : List W := [w1721376, w63, w860735, w1986, w1735844, w233736]
def s5x244 : List W := [w1721376, w860688, w2047, w1735844, w233736]
def s5x245 : List W := [w1721376, w63, w860688, w2047, w1735844, w233736]
def s5x246 : List W := [w1721376, w860688, w1986, w2047, w1735844, w233736]
def s5x247 : List W := [w1721376, w860688, w1986, w1735844, w1735871, w233736]
def s5x248 : List W := [w1721376, w63, w1986, w862162, w1735844, w233736]
def s5x249 : List W := [w1721376, w63, w860688, w1986, w1735844, w1028888]
def s5x250 : List W := [w1721376, w63, w860688, w1735844, w1736678, w233736]
def s5x251 : List W := [w135168, w1721376, w63, w860688, w1986, w233736]
def s5x252 : List W := [w63, w860688, w1986, w30852, w1735844, w1824040]
def s5x253 : List W := [w1721376, w860688, w2047, w30852, w1735844, w233736]
def s5x254 : List W := [w1721376, w860688, w1986, w1735844, w30911, w233736]
def s5x255 : List W := [w1721376, w63, w860688, w1735844, w32710, w233736]
def s5x256 : List W := [w1721376, w63, w860688, w1986, w1824040, w2066299]
def s5x257 : List W := [w1721376, w63, w860688, w1986, w1863415, w2066299]
def s5x258 : List W := [w1721376, w63, w860688, w1986, w233736, w2082683]
def s5x259 : List W := [w1721376, w63, w860735, w1986, w233736, w2066299]
def s5x260 : List W := [w1721376, w860688, w2047, w233736, w2066299]
def s5x261 : List W := [w1721376, w63, w860688, w2047, w233736, w2066299]
def s5x262 : List W := [w1721376, w860688, w1986, w2047, w233736, w2066299]
def s5x263 : List W := [w1721376, w59, w860688, w1986, w233736, w2066299]
def s5x264 : List W := [w1721376, w63, w860688, w1986, w233736, w2066303]
def s5x265 : List W := [w1721376, w63, w1986, w862162, w233736, w2066299]
def s5x266 : List W := [w1721376, w63, w860688, w1986, w1028888, w2066299]
def s5x267 : List W := [w1721376, w63, w860688, w1986, w233736, w2074491]
def s5x268 : List W := [w1721376, w63, w860688, w1858, w233736, w2066299]
def s5x269 : List W := [w1721376, w63, w860688, w1986, w233736, w2066427]
def s5x270 : List W := [w1721376, w63, w860688, w1986, w229640, w233736]
def s5x271 : List W := [w1721376, w860688, w2047, w30852, w233736, w2066299]
def s5x272 : List W := [w1721376, w860688, w1986, w30911, w233736, w2066299]
def s5x273 : List W := [w1721376, w59, w860688, w1986, w30852, w233736]
def s5x274 : List W := [w1721376, w63, w860688, w32710, w233736, w2066299]
def s5x275 : List W := [w1721376, w63, w860688, w1858, w30852, w233736]
def s5x276 : List W := [w1721376, w131135, w860688, w1986, w30852, w233736]
def s5x277 : List W := [w1721376, w63, w991760, w1986, w30852, w233736]
def s5x278 : List W := [w1721376, w63, w860688, w133058, w30852, w233736]
def s5x279 : List W := [w1721376, w63, w860688, w1986, w161924, w233736]
def s5x280 : List W := [w131072, w1721376, w860688, w2047, w30852, w233736]
def s5x281 : List W := [w1721376, w63, w860688, w1986, w30852, w273111]
def s5x282 : List W := [w1721376, w63, w860735, w1986, w30852, w1824040]
def s5x283 : List W := [w1721376, w860688, w2047, w30852, w1824040]
def s5x284 : List W := [w1721376, w63, w860688, w2047, w30852, w1824040]
def s5x285 : List W := [w1721376, w860688, w1986, w2047, w30852, w1824040]
def s5x286 : List W := [w1721376, w63, w860688, w1986, w30911, w1824040]
def s5x287 : List W := [w1721376, w860688, w1986, w30852, w30911, w1824040]
def s5x288 : List W := [w1721376, w63, w1986, w862162, w30852, w1824040]
def s5x289 : List W := [w1721376, w63, w860688, w1986, w883348, w1824040]
def s5x290 : List W := [w1721376, w63, w860688, w1986, w32710, w1824040]
def s5x291 : List W := [w1721376, w63, w860688, w30852, w32710, w1824040]
def s5x292 : List W := [w20480, w1721376, w63, w860688, w1986, w1824040]
def s5x293 : List W := [w1721376, w860688, w2047, w30852, w233736, w1824040]
def s5x294 : List W := [w4096, w1721376, w63, w860688, w1986, w1824040]
def s5x295 : List W := [w20480, w1721376, w63, w860688, w1986, w233736]
def s5x296 : List W := [w1721376, w63, w860688, w1986, w30852, w1994487]
def s5x297 : List W := [w1721376, w63, w860735, w1986, w30852, w1863415]
def s5x298 : List W := [w1721376, w860688, w2047, w30852, w1863415]
def s5x299 : List W := [w1721376, w63, w860688, w2047, w30852, w1863415]
def s5x300 : List W := [w1721376, w860688, w1986, w2047, w30852, w1863415]
def s5x301 : List W := [w1721376, w63, w860688, w1986, w30911, w1863415]
def s5x302 : List W := [w1721376, w860688, w1986, w30852, w30911, w1863415]
def s5x303 : List W := [w1721376, w63, w1986, w862162, w30852, w1863415]
def s5x304 : List W := [w1721376, w63, w860688, w1986, w883348, w1863415]
def s5x305 : List W := [w1721376, w63, w860688, w1986, w30852, w1928951]
def s5x306 : List W := [w1721376, w63, w860688, w1986, w32710, w1863415]
def s5x307 : List W := [w1721376, w63, w860688, w30852, w32710, w1863415]
def s5x308 : List W := [w1721376, w63, w860688, w1986, w1863415, w1867511]
def s5x309 : List W := [w1721376, w860688, w2047, w30852, w1863415, w233736]
def s5x310 : List W := [w1721376, w63, w860688, w1986, w1867511, w233736]
def s5x311 : List W := [w4096, w1721376, w63, w860688, w1986, w1863415]
def s5x312 : List W := [w1721392, w63, w860688, w1986, w30852, w233736]
def s5x313 : List W := [w1721376, w63, w860688, w2002, w30852, w233736]
def s5x314 : List W := [w1721376, w63, w860688, w1986, w30868, w233736]
def s5x315 : List W := [w1721376, w63, w860688, w1986, w30852, w233752]
def s5x316 : List W := [w1721376, w16, w860688, w2047, w30852, w233736]
def s5x317 : List W := [w1721376, w16, w860688, w1986, w30911, w233736]
def s5x318 : List W := [w1721376, w63, w1986, w30852, w233736, w1236416]
def s5x319 : List W := [w1721376, w860735, w2047, w30852, w233736]
def s5x320 : List W := [w1721376, w63, w860735, w2047, w30852, w233736]
def s5x321 : List W := [w1721376, w860735, w1986, w2047, w30852, w233736]
def s5x322 : List W := [w1721376, w63, w860735, w1986, w30911, w233736]
def s5x323 : List W := [w1721376, w860735, w1986, w30852, w233736, w233791]
def s5x324 : List W := [w1721376, w63, w1986, w862207, w30852, w233736]
def s5x325 : List W := [w1721376, w63, w860735, w1986, w883391, w233736]
def s5x326 : List W := [w1721376, w63, w860735, w1986, w32710, w233736]
def s5x327 : List W := [w1721376, w63, w860735, w30852, w32710, w233736]
def s5x328 : List W := [w4096, w1721376, w63, w860735, w1986, w233736]
def s5x329 : List W := [w1721376, w860688, w860735, w2047, w30852, w233736]
def s5x330 : List W := [w1721376, w63, w860735, w1986, w883348, w233736]
def s5x331 : List W := [w1721376, w63, w860688, w1986, w883391, w233736]
def s5x332 : List W := [w1721378, w63, w860688, w1986, w30852, w233736]
def s5x333 : List W := [w1721376, w63, w860690, w1986, w30852, w233736]
def s5x334 : List W := [w1721376, w63, w860688, w1986, w30854, w233736]
def s5x335 : List W := [w1721376, w63, w860688, w1986, w30852, w233738]
def s5x336 : List W := [w1721376, w2, w860688, w2047, w30852, w233736]
def s5x337 : List W := [w1056, w1721376, w860688, w2047, w30852, w233736]
def s5x338 : List W := [w1721376, w860688, w2047, w1722367, w30852, w233736]
def s5x339 : List W := [w1721376, w860688, w30852, w233736, w2095104]
def s5x340 : List W := [w1721376, w860688, w2047, w30852, w233736, w2095104]
def s5x341 : List W := [w1721376, w528, w860688, w2047, w30852, w233736]
def s5x342 : List W := [w1721376, w2047, w862207, w30852, w233736]
def s5x343 : List W := [w1721376, w860688, w2047, w862207, w30852, w233736]
def s5x344 : List W := [w8192, w1721376, w860688, w2047, w30852, w233736]
def s5x345 : List W := [w1721376, w860688, w2047, w883348, w233736]
def s5x346 : List W := [w1721376, w860688, w2047, w30852, w883348, w233736]
def s5x347 : List W := [w65536, w1721376, w860688, w2047, w30852, w233736]
def s5x348 : List W := [w1721376, w860688, w2047, w30852, w1028888]
def s5x349 : List W := [w1721376, w860688, w2047, w30852, w233736, w1028888]
def s5x350 : List W := [w1721376, w132, w860688, w2047, w30852, w233736]
def s5x351 : List W := [w1721376, w860688, w2047, w32767, w233736]
def s5x352 : List W := [w1721376, w860688, w30852, w32767, w233736]
def s5x353 : List W := [w1721376, w860688, w2047, w30852, w32767, w233736]
def s5x354 : List W := [w264, w1721376, w860688, w2047, w30852, w233736]
def s5x355 : List W := [w1721376, w860688, w2047, w30852, w233736, w235519]
def s5x356 : List W := [w4096, w1721376, w860688, w2047, w233736]
def s5x357 : List W := [w4096, w1721376, w860688, w2047, w30852, w233736]
def s5x358 : List W := [w1721376, w860688, w2047, w30852, w233736, w260492]
def s5x359 : List W := [w1721376, w63, w860688, w30852, w233736, w2095104]
def s5x360 : List W := [w1721376, w4, w860688, w2047, w30852, w233736]
def s5x361 : List W := [w1721376, w860688, w2047, w30911, w233736]
def s5x362 : List W := [w1721376, w63, w860688, w2047, w30911, w233736]
def s5x363 : List W := [w1721376, w860688, w2047, w30852, w30911, w233736]
def s5x364 : List W := [w8, w1721376, w860688, w2047, w30852, w233736]
def s5x365 : List W := [w1721376, w860688, w2047, w30852, w233736, w233791]
def s5x366 : List W := [w1721376, w63, w2047, w862207, w30852, w233736]
def s5x367 : List W := [w1721376, w63, w860688, w2047, w883348, w233736]
def s5x368 : List W := [w1721376, w63, w860688, w2047, w30852, w1028888]
def s5x369 : List W := [w1721376, w63, w860688, w2047, w32767, w233736]
def s5x370 : List W := [w1721376, w63, w860688, w30852, w32767, w233736]
def s5x371 : List W := [w4096, w1721376, w63, w860688, w2047, w233736]
def s5x372 : List W := [w1721376, w860688, w1986, w30852, w233736, w2095104]
def s5x373 : List W := [w1721376, w512, w860688, w2047, w30852, w233736]
def s5x374 : List W := [w1721376, w862162, w2047, w30852, w233736]
def s5x375 : List W := [w1721376, w860688, w862162, w2047, w30852, w233736]
def s5x376 : List W := [w1721376, w1986, w862162, w2047, w30852, w233736]
def s5x377 : List W := [w1721376, w1986, w2047, w862207, w30852, w233736]
def s5x378 : List W := [w1721376, w860688, w1986, w2047, w883348, w233736]
def s5x379 : List W := [w1721376, w860688, w1986, w2047, w30852, w1028888]
def s5x380 : List W := [w1721376, w128, w860688, w2047, w30852, w233736]
def s5x381 : List W := [w1721376, w860688, w2047, w32710, w233736]
def s5x382 : List W := [w1721376, w860688, w1986, w2047, w32710, w233736]
def s5x383 : List W := [w1721376, w860688, w2047, w30852, w32710, w233736]
def s5x384 : List W := [w256, w1721376, w860688, w2047, w30852, w233736]
def s5x385 : List W := [w1721376, w860688, w2047, w30852, w233736, w235466]
def s5x386 : List W := [w1721376, w860688, w1986, w2047, w32767, w233736]
def s5x387 : List W := [w1721376, w860688, w1986, w30852, w32767, w233736]
def s5x388 : List W := [w4096, w1721376, w860688, w1986, w2047, w233736]
def s5x389 : List W := [w1721376, w860688, w1986, w2047, w30911, w233736]
def s5x390 : List W := [w1721376, w63, w862162, w2047, w30852, w233736]
def s5x391 : List W := [w1721376, w63, w860688, w2047, w32710, w233736]
def s5x392 : List W := [w1721376, w63, w860688, w1986, w32767, w233736]
def s5x393 : List W := [w1721380, w63, w860688, w1986, w30852, w233736]
def s5x394 : List W := [w1721376, w63, w860692, w1986, w30852, w233736]
def s5x395 : List W := [w1721376, w63, w860688, w1990, w30852, w233736]
def s5x396 : List W := [w1721376, w63, w860688, w1986, w30852, w233740]
def s5x397 : List W := [w1721376, w63, w860688, w1986, w233736, w2066240]
def s5x398 : List W := [w1721376, w860688, w1986, w30911, w233736, w233791]
def s5x399 : List W := [w1721376, w63, w1986, w862162, w30911, w233736]
def s5x400 : List W := [w1721376, w63, w860688, w1986, w30911, w1028888]
def s5x401 : List W := [w1721376, w63, w860688, w30911, w32767, w233736]
def s5x402 : List W := [w4104, w1721376, w63, w860688, w1986, w233736]
def s5x403 : List W := [w1721376, w860688, w1986, w30852, w233736, w2066240]
def s5x404 : List W := [w1721376, w1986, w862162, w30852, w30911, w233736]
def s5x405 : List W := [w8192, w1721376, w860688, w1986, w30911, w233736]
def s5x406 : List W := [w1721376, w860688, w1986, w30852, w30911, w1028888]
def s5x407 : List W := [w1721376, w860688, w30911, w32710, w233736]
def s5x408 : List W := [w1721376, w860688, w1986, w30911, w32710, w233736]
def s5x409 : List W := [w1721376, w860688, w30852, w30911, w32710, w233736]
def s5x410 : List W := [w1721376, w860688, w30852, w30911, w32767, w233736]
def s5x411 : List W := [w1721376, w860688, w1986, w30911, w233736, w260492]
def s5x412 : List W := [w1721376, w63, w860688, w30911, w32710, w233736]
def s5x413 : List W := [w1721384, w63, w860688, w1986, w30852, w233736]
def s5x414 : List W := [w1721376, w63, w860696, w1986, w30852, w233736]
def s5x415 : List W := [w1721376, w63, w860688, w1994, w30852, w233736]
def s5x416 : List W := [w1721376, w63, w860688, w1986, w30860, w233736]
def s5x417 : List W := [w1721376, w4100, w63, w860688, w1986, w233736]
def s5x418 : List W := [w63, w1721888, w860688, w1986, w30852, w233736]
def s5x419 : List W := [w1721376, w860688, w575, w1986, w30852, w233736]
def s5x420 : List W := [w1721376, w63, w860688, w1986, w31364, w233736]
def s5x421 : List W := [w1721376, w63, w860688, w1986, w30852, w234248]
def s5x422 : List W := [w1721376, w63, w512, w860688, w32710, w233736]
def s5x423 : List W := [w1721376, w63, w1986, w30852, w233736, w1234989]
def s5x424 : List W := [w1721376, w63, w1986, w862162, w32710, w233736]
def s5x425 : List W := [w1721376, w63, w862162, w30852, w233736, w235466]
def s5x426 : List W := [w1721376, w63, w1986, w862162, w884694, w233736]
def s5x427 : List W := [w4096, w1721376, w63, w1986, w862162, w233736]
def s5x428 : List W := [w1721376, w63, w1986, w862162, w883348, w233736]
def s5x429 : List W := [w1721376, w63, w860688, w1986, w884694, w233736]
def s5x430 : List W := [w1729568, w63, w860688, w1986, w30852, w233736]
def s5x431 : List W := [w1721376, w8255, w860688, w1986, w30852, w233736]
def s5x432 : List W := [w1721376, w63, w860688, w10178, w30852, w233736]
def s5x433 : List W := [w1721376, w63, w860688, w1986, w30852, w241928]
def s5x434 : List W := [w8192, w1721376, w63, w860688, w32710, w233736]
def s5x435 : List W := [w1721376, w63, w860688, w1986, w233736, w1213803]
def s5x436 : List W := [w1721376, w63, w1986, w883348, w1028888]
def s5x437 : List W := [w1721376, w63, w860688, w1986, w883348, w1028888]
def s5x438 : List W := [w1721376, w63, w1986, w883348, w233736, w1028888]
def s5x439 : List W := [w69632, w1721376, w63, w860688, w1986, w233736]
def s5x440 : List W := [w1721376, w63, w1986, w30852, w883348, w1028888]
def s5x441 : List W := [w1786912, w63, w860688, w1986, w30852, w233736]
def s5x442 : List W := [w1721376, w65599, w860688, w1986, w30852, w233736]
def s5x443 : List W := [w1721376, w63, w860688, w67522, w30852, w233736]
def s5x444 : List W := [w1721376, w63, w860688, w1986, w96388, w233736]
def s5x445 : List W := [w1721376, w63, w860688, w1986, w30852, w1068263]
def s5x446 : List W := [w1721376, w24, w860688, w1986, w30852, w1028888]
def s5x447 : List W := [w1721376, w63, w860688, w1986, w32710, w1028888]
def s5x448 : List W := [w1721376, w63, w860688, w30852, w32710, w1028888]
def s5x449 : List W := [w1721376, w63, w768, w860688, w30852, w1028888]
def s5x450 : List W := [w12288, w1721376, w63, w860688, w1986, w1028888]
def s5x451 : List W := [w1721376, w24, w860688, w1986, w30852, w233736]
def s5x452 : List W := [w1721376, w63, w768, w860688, w30852, w233736]
def s5x453 : List W := [w4096, w1721376, w63, w860688, w1986, w1028888]
def s5x454 : List W := [w12288, w1721376, w63, w860688, w1986, w233736]
def s5x455 : List W := [w63, w1721504, w860688, w1986, w30852, w233736]
def s5x456 : List W := [w1721376, w191, w860688, w1986, w30852, w233736]
def s5x457 : List W := [w1721376, w63, w860816, w1986, w30852, w233736]
def s5x458 : List W := [w1721376, w63, w860688, w1986, w30852, w233864]
def s5x459 : List W := [w1721376, w63, w860688, w1986, w233736, w2064441]
def s5x460 : List W := [w1721376, w860688, w1986, w32710, w32767, w233736]
def s5x461 : List W := [w1721376, w63, w860688, w32710, w233736, w235466]
def s5x462 : List W := [w4352, w1721376, w63, w860688, w1986, w233736]
def s5x463 : List W := [w1721376, w63, w860688, w30852, w233736, w2064441]
def s5x464 : List W := [w1721376, w860688, w30852, w32710, w32767, w233736]
def s5x465 : List W := [w1721376, w63, w860688, w32710, w233736, w260492]
def s5x466 : List W := [w1721632, w63, w860688, w1986, w30852, w233736]
def s5x467 : List W := [w1721376, w319, w860688, w1986, w30852, w233736]
def s5x468 : List W := [w1721376, w63, w860944, w1986, w30852, w233736]
def s5x469 : List W := [w1721376, w63, w860688, w1986, w31108, w233736]
def s5x470 : List W := [w1721376, w63, w4224, w860688, w1986, w233736]
def s5x471 : List W := [w1725472, w63, w860688, w1986, w233736]
def s5x472 : List W := [w4096, w1725472, w63, w860688, w1986, w233736]
def s5x473 : List W := [w1721376, w1725472, w63, w860688, w1986, w233736]
def s5x474 : List W := [w1721376, w63, w860688, w1986, w233736, w2093055]
def s5x475 : List W := [w1721376, w4159, w860688, w1986, w233736]
def s5x476 : List W := [w4096, w1721376, w4159, w860688, w1986, w233736]
def s5x477 : List W := [w1721376, w63, w4159, w860688, w1986, w233736]
def s5x478 : List W := [w1721376, w63, w864784, w1986, w233736]
def s5x479 : List W := [w4096, w1721376, w63, w864784, w1986, w233736]
def s5x480 : List W := [w1721376, w63, w860688, w864784, w1986, w233736]
def s5x481 : List W := [w1721376, w63, w860688, w6082, w233736]
def s5x482 : List W := [w4096, w1721376, w63, w860688, w6082, w233736]
def s5x483 : List W := [w1721376, w63, w860688, w1986, w6082, w233736]
def s5x484 : List W := [w1725472, w63, w860688, w1986, w30852, w233736]
def s5x485 : List W := [w1721376, w4159, w860688, w1986, w30852, w233736]
def s5x486 : List W := [w1721376, w63, w864784, w1986, w30852, w233736]
def s5x487 : List W := [w1721376, w63, w860688, w6082, w30852, w233736]
def s5x488 : List W := [w73728, w1721376, w63, w1986, w30852, w233736]
def s6x0 : List W := [w32, w1721376, w63, w860688, w1986, w30852, w233736]
def s6x1 : List W := [w1721376, w1721407, w860688, w1986, w30852, w233736]
def s6x2 : List W := [w1721376, w63, w1721407, w860688, w1986, w30852, w233736]
def s6x3 : List W := [w63, w860688, w1986, w30852, w233736, w375775]
def s6x4 : List W := [w1721376, w63, w860688, w1986, w30852, w233736, w375775]
def s6x5 : List W := [w1721376, w860688, w1986, w30852, w233736, w2097088]
def s6x6 : List W := [w1721376, w63, w860688, w1986, w30852, w233736, w2097088]
def s6x7 : List W := [w524288, w1721376, w63, w860688, w1986, w30852, w233736]
def s6x8 : List W := [w1721376, w63, w2057776, w1986, w30852, w233736]
def s6x9 : List W := [w63, w860688, w2057776, w1986, w30852, w233736]
def s6x10 : List W := [w1721376, w63, w860688, w2057776, w1986, w30852, w233736]
def s6x11 : List W := [w1721376, w63, w1986, w30852, w233736, w1236463]
def s6x12 : List W := [w1721376, w63, w860688, w1986, w30852, w233736, w1236463]
def s6x13 : List W := [w1024, w1721376, w63, w860688, w1986, w30852, w233736]
def s6x14 : List W := [w1721376, w63, w860688, w1722338, w30852, w233736]
def s6x15 : List W := [w1721376, w63, w860688, w1986, w1722338, w30852, w233736]
def s6x16 : List W := [w1721376, w63, w860688, w30852, w233736, w2095165]
def s6x17 : List W := [w1721376, w63, w860688, w1986, w30852, w233736, w2095165]
def s6x18 : List W := [w16384, w1721376, w63, w860688, w1986, w30852, w233736]
def s6x19 : List W := [w1721376, w63, w860688, w1986, w1735844, w233736]
def s6x20 : List W := [w1721376, w63, w860688, w1986, w30852, w1735844, w233736]
def s6x21 : List W := [w1721376, w63, w860688, w1986, w233736, w2066299]
def s6x22 : List W := [w1721376, w63, w860688, w1986, w30852, w233736, w2066299]
def s6x23 : List W := [w131072, w1721376, w63, w860688, w1986, w30852, w233736]
def s6x24 : List W := [w1721376, w63, w860688, w1986, w30852, w1824040]
def s6x25 : List W := [w1721376, w63, w860688, w1986, w30852, w233736, w1824040]
def s6x26 : List W := [w1721376, w63, w860688, w1986, w30852, w1863415]
def s6x27 : List W := [w1721376, w63, w860688, w1986, w30852, w1863415, w233736]
def s6x28 : List W := [w1721376, w16, w63, w860688, w1986, w30852, w233736]
def s6x29 : List W := [w1721376, w63, w860735, w1986, w30852, w233736]
def s6x30 : List W := [w1721376, w63, w860688, w860735, w1986, w30852, w233736]
def s6x31 : List W := [w1721376, w2, w63, w860688, w1986, w30852, w233736]
def s6x32 : List W := [w1721376, w860688, w2047, w30852, w233736]
def s6x33 : List W := [w1721376, w63, w860688, w2047, w30852, w233736]
def s6x34 : List W := [w1721376, w860688, w1986, w2047, w30852, w233736]
def s6x35 : List W := [w1721376, w63, w860688, w1986, w2047, w30852, w233736]
def s6x36 : List W := [w1721376, w4, w63, w860688, w1986, w30852, w233736]
def s6x37 : List W := [w1721376, w63, w860688, w1986, w30911, w233736]
def s6x38 : List W := [w1721376, w860688, w1986, w30852, w30911, w233736]
def s6x39 : List W := [w1721376, w63, w860688, w1986, w30852, w30911, w233736]
def s6x40 : List W := [w8, w1721376, w63, w860688, w1986, w30852, w233736]
def s6x41 : List W := [w1721376, w63, w860688, w1986, w30852, w233736, w233791]
def s6x42 : List W := [w1721376, w63, w512, w860688, w1986, w30852, w233736]
def s6x43 : List W := [w1721376, w63, w1986, w862162, w30852, w233736]
def s6x44 : List W := [w1721376, w63, w860688, w1986, w862162, w30852, w233736]
def s6x45 : List W := [w8192, w1721376, w63, w860688, w1986, w30852, w233736]
def s6x46 : List W := [w1721376, w63, w860688, w1986, w883348, w233736]
def s6x47 : List W := [w1721376, w63, w860688, w1986, w30852, w883348, w233736]
def s6x48 : List W := [w65536, w1721376, w63, w860688, w1986, w30852, w233736]
def s6x49 : List W := [w1721376, w63, w860688, w1986, w30852, w1028888]
def s6x50 : List W := [w1721376, w63, w860688, w1986, w30852, w233736, w1028888]
def s6x51 : List W := [w1721376, w63, w128, w860688, w1986, w30852, w233736]
def s6x52 : List W := [w1721376, w63, w860688, w1986, w32710, w233736]
def s6x53 : List W := [w1721376, w63, w860688, w30852, w32710, w233736]
def s6x54 : List W := [w1721376, w63, w860688, w1986, w30852, w32710, w233736]
def s6x55 : List W := [w256, w1721376, w63, w860688, w1986, w30852, w233736]
def s6x56 : List W := [w1721376, w63, w860688, w1986, w30852, w233736, w235466]
def s6x57 : List W := [w4096, w1721376, w63, w860688, w1986, w233736]
def s6x58 : List W := [w4096, w1721376, w63, w860688, w1986, w30852, w233736]
def s6x59 : List W := [w1721376, w63, w860688, w1986, w30852, w233736, w260492]
def s7x0 : List W := [w1721376, w63, w860688, w1986, w30852, w233736]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x0 : loses 4 s4x0 :=
  leaf 4 s4x0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x1 : loses 4 s4x1 :=
  leaf 4 s4x1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x2 : loses 4 s4x2 :=
  leaf 4 s4x2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x3 : loses 4 s4x3 :=
  leaf 4 s4x3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x4 : loses 4 s4x4 :=
  leaf 4 s4x4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x5 : loses 4 s4x5 :=
  leaf 4 s4x5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x6 : loses 4 s4x6 :=
  leaf 4 s4x6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x7 : loses 4 s4x7 :=
  leaf 4 s4x7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x8 : loses 4 s4x8 :=
  leaf 4 s4x8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x9 : loses 4 s4x9 :=
  leaf 4 s4x9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x10 : loses 4 s4x10 :=
  leaf 4 s4x10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x11 : loses 4 s4x11 :=
  leaf 4 s4x11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x12 : loses 4 s4x12 :=
  leaf 4 s4x12 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x13 : loses 4 s4x13 :=
  leaf 4 s4x13 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x14 : loses 4 s4x14 :=
  leaf 4 s4x14 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x15 : loses 4 s4x15 :=
  leaf 4 s4x15 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x16 : loses 4 s4x16 :=
  leaf 4 s4x16 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x17 : loses 4 s4x17 :=
  leaf 4 s4x17 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x18 : loses 4 s4x18 :=
  leaf 4 s4x18 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x19 : loses 4 s4x19 :=
  leaf 4 s4x19 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x20 : loses 4 s4x20 :=
  leaf 4 s4x20 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x21 : loses 4 s4x21 :=
  leaf 4 s4x21 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x22 : loses 4 s4x22 :=
  leaf 4 s4x22 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x23 : loses 4 s4x23 :=
  leaf 4 s4x23 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x24 : loses 4 s4x24 :=
  leaf 4 s4x24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x25 : loses 4 s4x25 :=
  leaf 4 s4x25 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x26 : loses 4 s4x26 :=
  leaf 4 s4x26 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x27 : loses 4 s4x27 :=
  leaf 4 s4x27 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x28 : loses 4 s4x28 :=
  leaf 4 s4x28 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x29 : loses 4 s4x29 :=
  leaf 4 s4x29 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x30 : loses 4 s4x30 :=
  leaf 4 s4x30 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x31 : loses 4 s4x31 :=
  leaf 4 s4x31 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x32 : loses 4 s4x32 :=
  leaf 4 s4x32 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x33 : loses 4 s4x33 :=
  leaf 4 s4x33 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x34 : loses 4 s4x34 :=
  leaf 4 s4x34 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x35 : loses 4 s4x35 :=
  leaf 4 s4x35 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x36 : loses 4 s4x36 :=
  leaf 4 s4x36 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x37 : loses 4 s4x37 :=
  leaf 4 s4x37 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x38 : loses 4 s4x38 :=
  leaf 4 s4x38 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x39 : loses 4 s4x39 :=
  leaf 4 s4x39 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x40 : loses 4 s4x40 :=
  leaf 4 s4x40 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x41 : loses 4 s4x41 :=
  leaf 4 s4x41 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x42 : loses 4 s4x42 :=
  leaf 4 s4x42 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x43 : loses 4 s4x43 :=
  leaf 4 s4x43 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x44 : loses 4 s4x44 :=
  leaf 4 s4x44 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x45 : loses 4 s4x45 :=
  leaf 4 s4x45 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x46 : loses 4 s4x46 :=
  leaf 4 s4x46 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x47 : loses 4 s4x47 :=
  leaf 4 s4x47 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x48 : loses 4 s4x48 :=
  leaf 4 s4x48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x49 : loses 4 s4x49 :=
  leaf 4 s4x49 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x50 : loses 4 s4x50 :=
  leaf 4 s4x50 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x51 : loses 4 s4x51 :=
  leaf 4 s4x51 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x52 : loses 4 s4x52 :=
  leaf 4 s4x52 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x53 : loses 4 s4x53 :=
  leaf 4 s4x53 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x54 : loses 4 s4x54 :=
  leaf 4 s4x54 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x55 : loses 4 s4x55 :=
  leaf 4 s4x55 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x56 : loses 4 s4x56 :=
  leaf 4 s4x56 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x57 : loses 4 s4x57 :=
  leaf 4 s4x57 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x58 : loses 4 s4x58 :=
  leaf 4 s4x58 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x59 : loses 4 s4x59 :=
  leaf 4 s4x59 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x60 : loses 4 s4x60 :=
  leaf 4 s4x60 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x61 : loses 4 s4x61 :=
  leaf 4 s4x61 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x62 : loses 4 s4x62 :=
  leaf 4 s4x62 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x63 : loses 4 s4x63 :=
  leaf 4 s4x63 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x64 : loses 4 s4x64 :=
  leaf 4 s4x64 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x65 : loses 4 s4x65 :=
  leaf 4 s4x65 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x66 : loses 4 s4x66 :=
  leaf 4 s4x66 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x67 : loses 4 s4x67 :=
  leaf 4 s4x67 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x68 : loses 4 s4x68 :=
  leaf 4 s4x68 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x69 : loses 4 s4x69 :=
  leaf 4 s4x69 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x70 : loses 4 s4x70 :=
  leaf 4 s4x70 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x71 : loses 4 s4x71 :=
  leaf 4 s4x71 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x72 : loses 4 s4x72 :=
  leaf 4 s4x72 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x73 : loses 4 s4x73 :=
  leaf 4 s4x73 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x74 : loses 4 s4x74 :=
  leaf 4 s4x74 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x75 : loses 4 s4x75 :=
  leaf 4 s4x75 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x76 : loses 4 s4x76 :=
  leaf 4 s4x76 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x77 : loses 4 s4x77 :=
  leaf 4 s4x77 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x78 : loses 4 s4x78 :=
  leaf 4 s4x78 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x79 : loses 4 s4x79 :=
  leaf 4 s4x79 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x80 : loses 4 s4x80 :=
  leaf 4 s4x80 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x81 : loses 4 s4x81 :=
  leaf 4 s4x81 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x82 : loses 4 s4x82 :=
  leaf 4 s4x82 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x83 : loses 4 s4x83 :=
  leaf 4 s4x83 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x84 : loses 4 s4x84 :=
  leaf 4 s4x84 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x85 : loses 4 s4x85 :=
  leaf 4 s4x85 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x86 : loses 4 s4x86 :=
  leaf 4 s4x86 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x87 : loses 4 s4x87 :=
  leaf 4 s4x87 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x88 : loses 4 s4x88 :=
  leaf 4 s4x88 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x89 : loses 4 s4x89 :=
  leaf 4 s4x89 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x90 : loses 4 s4x90 :=
  leaf 4 s4x90 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x91 : loses 4 s4x91 :=
  leaf 4 s4x91 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x92 : loses 4 s4x92 :=
  leaf 4 s4x92 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x93 : loses 4 s4x93 :=
  leaf 4 s4x93 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x94 : loses 4 s4x94 :=
  leaf 4 s4x94 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x95 : loses 4 s4x95 :=
  leaf 4 s4x95 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x96 : loses 4 s4x96 :=
  leaf 4 s4x96 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x97 : loses 4 s4x97 :=
  leaf 4 s4x97 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x98 : loses 4 s4x98 :=
  leaf 4 s4x98 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x99 : loses 4 s4x99 :=
  leaf 4 s4x99 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x100 : loses 4 s4x100 :=
  leaf 4 s4x100 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x101 : loses 4 s4x101 :=
  leaf 4 s4x101 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x102 : loses 4 s4x102 :=
  leaf 4 s4x102 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x103 : loses 4 s4x103 :=
  leaf 4 s4x103 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x104 : loses 4 s4x104 :=
  leaf 4 s4x104 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x105 : loses 4 s4x105 :=
  leaf 4 s4x105 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x106 : loses 4 s4x106 :=
  leaf 4 s4x106 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x107 : loses 4 s4x107 :=
  leaf 4 s4x107 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x108 : loses 4 s4x108 :=
  leaf 4 s4x108 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x109 : loses 4 s4x109 :=
  leaf 4 s4x109 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x110 : loses 4 s4x110 :=
  leaf 4 s4x110 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x111 : loses 4 s4x111 :=
  leaf 4 s4x111 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x112 : loses 4 s4x112 :=
  leaf 4 s4x112 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x113 : loses 4 s4x113 :=
  leaf 4 s4x113 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x114 : loses 4 s4x114 :=
  leaf 4 s4x114 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x115 : loses 4 s4x115 :=
  leaf 4 s4x115 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x116 : loses 4 s4x116 :=
  leaf 4 s4x116 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x117 : loses 4 s4x117 :=
  leaf 4 s4x117 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x118 : loses 4 s4x118 :=
  leaf 4 s4x118 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x119 : loses 4 s4x119 :=
  leaf 4 s4x119 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x120 : loses 4 s4x120 :=
  leaf 4 s4x120 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x121 : loses 4 s4x121 :=
  leaf 4 s4x121 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x122 : loses 4 s4x122 :=
  leaf 4 s4x122 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x123 : loses 4 s4x123 :=
  leaf 4 s4x123 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x124 : loses 4 s4x124 :=
  leaf 4 s4x124 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x125 : loses 4 s4x125 :=
  leaf 4 s4x125 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x126 : loses 4 s4x126 :=
  leaf 4 s4x126 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x127 : loses 4 s4x127 :=
  leaf 4 s4x127 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x128 : loses 4 s4x128 :=
  leaf 4 s4x128 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x129 : loses 4 s4x129 :=
  leaf 4 s4x129 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x130 : loses 4 s4x130 :=
  leaf 4 s4x130 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x131 : loses 4 s4x131 :=
  leaf 4 s4x131 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x132 : loses 4 s4x132 :=
  leaf 4 s4x132 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x133 : loses 4 s4x133 :=
  leaf 4 s4x133 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x134 : loses 4 s4x134 :=
  leaf 4 s4x134 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x135 : loses 4 s4x135 :=
  leaf 4 s4x135 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x136 : loses 4 s4x136 :=
  leaf 4 s4x136 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x137 : loses 4 s4x137 :=
  leaf 4 s4x137 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x138 : loses 4 s4x138 :=
  leaf 4 s4x138 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x139 : loses 4 s4x139 :=
  leaf 4 s4x139 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x140 : loses 4 s4x140 :=
  leaf 4 s4x140 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x141 : loses 4 s4x141 :=
  leaf 4 s4x141 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x142 : loses 4 s4x142 :=
  leaf 4 s4x142 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x143 : loses 4 s4x143 :=
  leaf 4 s4x143 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x144 : loses 4 s4x144 :=
  leaf 4 s4x144 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x145 : loses 4 s4x145 :=
  leaf 4 s4x145 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x146 : loses 4 s4x146 :=
  leaf 4 s4x146 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x147 : loses 4 s4x147 :=
  leaf 4 s4x147 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x148 : loses 4 s4x148 :=
  leaf 4 s4x148 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x149 : loses 4 s4x149 :=
  leaf 4 s4x149 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x150 : loses 4 s4x150 :=
  leaf 4 s4x150 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x151 : loses 4 s4x151 :=
  leaf 4 s4x151 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x152 : loses 4 s4x152 :=
  leaf 4 s4x152 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x153 : loses 4 s4x153 :=
  leaf 4 s4x153 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x154 : loses 4 s4x154 :=
  leaf 4 s4x154 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x155 : loses 4 s4x155 :=
  leaf 4 s4x155 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x156 : loses 4 s4x156 :=
  leaf 4 s4x156 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x157 : loses 4 s4x157 :=
  leaf 4 s4x157 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x158 : loses 4 s4x158 :=
  leaf 4 s4x158 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x159 : loses 4 s4x159 :=
  leaf 4 s4x159 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x160 : loses 4 s4x160 :=
  leaf 4 s4x160 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x161 : loses 4 s4x161 :=
  leaf 4 s4x161 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x162 : loses 4 s4x162 :=
  leaf 4 s4x162 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x163 : loses 4 s4x163 :=
  leaf 4 s4x163 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x164 : loses 4 s4x164 :=
  leaf 4 s4x164 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x165 : loses 4 s4x165 :=
  leaf 4 s4x165 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x166 : loses 4 s4x166 :=
  leaf 4 s4x166 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x167 : loses 4 s4x167 :=
  leaf 4 s4x167 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x168 : loses 4 s4x168 :=
  leaf 4 s4x168 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x169 : loses 4 s4x169 :=
  leaf 4 s4x169 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x170 : loses 4 s4x170 :=
  leaf 4 s4x170 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x171 : loses 4 s4x171 :=
  leaf 4 s4x171 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x172 : loses 4 s4x172 :=
  leaf 4 s4x172 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x173 : loses 4 s4x173 :=
  leaf 4 s4x173 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x174 : loses 4 s4x174 :=
  leaf 4 s4x174 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x175 : loses 4 s4x175 :=
  leaf 4 s4x175 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x176 : loses 4 s4x176 :=
  leaf 4 s4x176 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x177 : loses 4 s4x177 :=
  leaf 4 s4x177 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x178 : loses 4 s4x178 :=
  leaf 4 s4x178 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x179 : loses 4 s4x179 :=
  leaf 4 s4x179 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x180 : loses 4 s4x180 :=
  leaf 4 s4x180 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x181 : loses 4 s4x181 :=
  leaf 4 s4x181 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x182 : loses 4 s4x182 :=
  leaf 4 s4x182 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x183 : loses 4 s4x183 :=
  leaf 4 s4x183 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x184 : loses 4 s4x184 :=
  leaf 4 s4x184 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x185 : loses 4 s4x185 :=
  leaf 4 s4x185 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x186 : loses 4 s4x186 :=
  leaf 4 s4x186 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x187 : loses 4 s4x187 :=
  leaf 4 s4x187 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x188 : loses 4 s4x188 :=
  leaf 4 s4x188 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x189 : loses 4 s4x189 :=
  leaf 4 s4x189 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x190 : loses 4 s4x190 :=
  leaf 4 s4x190 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x191 : loses 4 s4x191 :=
  leaf 4 s4x191 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x192 : loses 4 s4x192 :=
  leaf 4 s4x192 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x193 : loses 4 s4x193 :=
  leaf 4 s4x193 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x194 : loses 4 s4x194 :=
  leaf 4 s4x194 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x195 : loses 4 s4x195 :=
  leaf 4 s4x195 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x196 : loses 4 s4x196 :=
  leaf 4 s4x196 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x197 : loses 4 s4x197 :=
  leaf 4 s4x197 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x198 : loses 4 s4x198 :=
  leaf 4 s4x198 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x199 : loses 4 s4x199 :=
  leaf 4 s4x199 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x200 : loses 4 s4x200 :=
  leaf 4 s4x200 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x201 : loses 4 s4x201 :=
  leaf 4 s4x201 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x202 : loses 4 s4x202 :=
  leaf 4 s4x202 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x203 : loses 4 s4x203 :=
  leaf 4 s4x203 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x204 : loses 4 s4x204 :=
  leaf 4 s4x204 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x205 : loses 4 s4x205 :=
  leaf 4 s4x205 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x206 : loses 4 s4x206 :=
  leaf 4 s4x206 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x207 : loses 4 s4x207 :=
  leaf 4 s4x207 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x208 : loses 4 s4x208 :=
  leaf 4 s4x208 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x209 : loses 4 s4x209 :=
  leaf 4 s4x209 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x210 : loses 4 s4x210 :=
  leaf 4 s4x210 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x211 : loses 4 s4x211 :=
  leaf 4 s4x211 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x212 : loses 4 s4x212 :=
  leaf 4 s4x212 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x213 : loses 4 s4x213 :=
  leaf 4 s4x213 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x214 : loses 4 s4x214 :=
  leaf 4 s4x214 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x215 : loses 4 s4x215 :=
  leaf 4 s4x215 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x216 : loses 4 s4x216 :=
  leaf 4 s4x216 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x217 : loses 4 s4x217 :=
  leaf 4 s4x217 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x218 : loses 4 s4x218 :=
  leaf 4 s4x218 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x219 : loses 4 s4x219 :=
  leaf 4 s4x219 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x220 : loses 4 s4x220 :=
  leaf 4 s4x220 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x221 : loses 4 s4x221 :=
  leaf 4 s4x221 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x222 : loses 4 s4x222 :=
  leaf 4 s4x222 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x223 : loses 4 s4x223 :=
  leaf 4 s4x223 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x224 : loses 4 s4x224 :=
  leaf 4 s4x224 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x225 : loses 4 s4x225 :=
  leaf 4 s4x225 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x226 : loses 4 s4x226 :=
  leaf 4 s4x226 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x227 : loses 4 s4x227 :=
  leaf 4 s4x227 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x228 : loses 4 s4x228 :=
  leaf 4 s4x228 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x229 : loses 4 s4x229 :=
  leaf 4 s4x229 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x230 : loses 4 s4x230 :=
  leaf 4 s4x230 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x231 : loses 4 s4x231 :=
  leaf 4 s4x231 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x232 : loses 4 s4x232 :=
  leaf 4 s4x232 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x233 : loses 4 s4x233 :=
  leaf 4 s4x233 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x234 : loses 4 s4x234 :=
  leaf 4 s4x234 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x235 : loses 4 s4x235 :=
  leaf 4 s4x235 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x236 : loses 4 s4x236 :=
  leaf 4 s4x236 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x237 : loses 4 s4x237 :=
  leaf 4 s4x237 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x238 : loses 4 s4x238 :=
  leaf 4 s4x238 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x239 : loses 4 s4x239 :=
  leaf 4 s4x239 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x240 : loses 4 s4x240 :=
  leaf 4 s4x240 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x241 : loses 4 s4x241 :=
  leaf 4 s4x241 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x242 : loses 4 s4x242 :=
  leaf 4 s4x242 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x243 : loses 4 s4x243 :=
  leaf 4 s4x243 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x244 : loses 4 s4x244 :=
  leaf 4 s4x244 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x245 : loses 4 s4x245 :=
  leaf 4 s4x245 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x246 : loses 4 s4x246 :=
  leaf 4 s4x246 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x247 : loses 4 s4x247 :=
  leaf 4 s4x247 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x248 : loses 4 s4x248 :=
  leaf 4 s4x248 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x249 : loses 4 s4x249 :=
  leaf 4 s4x249 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x250 : loses 4 s4x250 :=
  leaf 4 s4x250 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x251 : loses 4 s4x251 :=
  leaf 4 s4x251 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x252 : loses 4 s4x252 :=
  leaf 4 s4x252 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x253 : loses 4 s4x253 :=
  leaf 4 s4x253 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x254 : loses 4 s4x254 :=
  leaf 4 s4x254 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x255 : loses 4 s4x255 :=
  leaf 4 s4x255 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x256 : loses 4 s4x256 :=
  leaf 4 s4x256 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x257 : loses 4 s4x257 :=
  leaf 4 s4x257 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x258 : loses 4 s4x258 :=
  leaf 4 s4x258 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x259 : loses 4 s4x259 :=
  leaf 4 s4x259 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x260 : loses 4 s4x260 :=
  leaf 4 s4x260 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x261 : loses 4 s4x261 :=
  leaf 4 s4x261 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x262 : loses 4 s4x262 :=
  leaf 4 s4x262 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x263 : loses 4 s4x263 :=
  leaf 4 s4x263 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x264 : loses 4 s4x264 :=
  leaf 4 s4x264 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x265 : loses 4 s4x265 :=
  leaf 4 s4x265 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x266 : loses 4 s4x266 :=
  leaf 4 s4x266 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x267 : loses 4 s4x267 :=
  leaf 4 s4x267 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x268 : loses 4 s4x268 :=
  leaf 4 s4x268 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x269 : loses 4 s4x269 :=
  leaf 4 s4x269 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x270 : loses 4 s4x270 :=
  leaf 4 s4x270 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x271 : loses 4 s4x271 :=
  leaf 4 s4x271 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x272 : loses 4 s4x272 :=
  leaf 4 s4x272 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x273 : loses 4 s4x273 :=
  leaf 4 s4x273 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x274 : loses 4 s4x274 :=
  leaf 4 s4x274 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x275 : loses 4 s4x275 :=
  leaf 4 s4x275 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x276 : loses 4 s4x276 :=
  leaf 4 s4x276 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x277 : loses 4 s4x277 :=
  leaf 4 s4x277 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x278 : loses 4 s4x278 :=
  leaf 4 s4x278 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x279 : loses 4 s4x279 :=
  leaf 4 s4x279 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x280 : loses 4 s4x280 :=
  leaf 4 s4x280 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x281 : loses 4 s4x281 :=
  leaf 4 s4x281 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x282 : loses 4 s4x282 :=
  leaf 4 s4x282 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x283 : loses 4 s4x283 :=
  leaf 4 s4x283 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x284 : loses 4 s4x284 :=
  leaf 4 s4x284 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x285 : loses 4 s4x285 :=
  leaf 4 s4x285 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x286 : loses 4 s4x286 :=
  leaf 4 s4x286 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x287 : loses 4 s4x287 :=
  leaf 4 s4x287 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x288 : loses 4 s4x288 :=
  leaf 4 s4x288 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x289 : loses 4 s4x289 :=
  leaf 4 s4x289 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x290 : loses 4 s4x290 :=
  leaf 4 s4x290 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x291 : loses 4 s4x291 :=
  leaf 4 s4x291 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x292 : loses 4 s4x292 :=
  leaf 4 s4x292 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x293 : loses 4 s4x293 :=
  leaf 4 s4x293 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x294 : loses 4 s4x294 :=
  leaf 4 s4x294 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x295 : loses 4 s4x295 :=
  leaf 4 s4x295 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x296 : loses 4 s4x296 :=
  leaf 4 s4x296 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x297 : loses 4 s4x297 :=
  leaf 4 s4x297 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x298 : loses 4 s4x298 :=
  leaf 4 s4x298 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x299 : loses 4 s4x299 :=
  leaf 4 s4x299 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x300 : loses 4 s4x300 :=
  leaf 4 s4x300 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x301 : loses 4 s4x301 :=
  leaf 4 s4x301 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x302 : loses 4 s4x302 :=
  leaf 4 s4x302 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x303 : loses 4 s4x303 :=
  leaf 4 s4x303 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x304 : loses 4 s4x304 :=
  leaf 4 s4x304 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x305 : loses 4 s4x305 :=
  leaf 4 s4x305 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x306 : loses 4 s4x306 :=
  leaf 4 s4x306 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x307 : loses 4 s4x307 :=
  leaf 4 s4x307 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x308 : loses 4 s4x308 :=
  leaf 4 s4x308 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x309 : loses 4 s4x309 :=
  leaf 4 s4x309 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x310 : loses 4 s4x310 :=
  leaf 4 s4x310 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x311 : loses 4 s4x311 :=
  leaf 4 s4x311 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x312 : loses 4 s4x312 :=
  leaf 4 s4x312 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x313 : loses 4 s4x313 :=
  leaf 4 s4x313 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x314 : loses 4 s4x314 :=
  leaf 4 s4x314 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x315 : loses 4 s4x315 :=
  leaf 4 s4x315 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x316 : loses 4 s4x316 :=
  leaf 4 s4x316 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x317 : loses 4 s4x317 :=
  leaf 4 s4x317 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x318 : loses 4 s4x318 :=
  leaf 4 s4x318 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x319 : loses 4 s4x319 :=
  leaf 4 s4x319 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x320 : loses 4 s4x320 :=
  leaf 4 s4x320 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x321 : loses 4 s4x321 :=
  leaf 4 s4x321 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x322 : loses 4 s4x322 :=
  leaf 4 s4x322 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x323 : loses 4 s4x323 :=
  leaf 4 s4x323 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x324 : loses 4 s4x324 :=
  leaf 4 s4x324 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x325 : loses 4 s4x325 :=
  leaf 4 s4x325 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x326 : loses 4 s4x326 :=
  leaf 4 s4x326 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x327 : loses 4 s4x327 :=
  leaf 4 s4x327 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x328 : loses 4 s4x328 :=
  leaf 4 s4x328 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x329 : loses 4 s4x329 :=
  leaf 4 s4x329 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x330 : loses 4 s4x330 :=
  leaf 4 s4x330 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x331 : loses 4 s4x331 :=
  leaf 4 s4x331 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x332 : loses 4 s4x332 :=
  leaf 4 s4x332 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x333 : loses 4 s4x333 :=
  leaf 4 s4x333 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x334 : loses 4 s4x334 :=
  leaf 4 s4x334 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x335 : loses 4 s4x335 :=
  leaf 4 s4x335 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x336 : loses 4 s4x336 :=
  leaf 4 s4x336 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x337 : loses 4 s4x337 :=
  leaf 4 s4x337 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x338 : loses 4 s4x338 :=
  leaf 4 s4x338 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x339 : loses 4 s4x339 :=
  leaf 4 s4x339 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x340 : loses 4 s4x340 :=
  leaf 4 s4x340 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x341 : loses 4 s4x341 :=
  leaf 4 s4x341 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x342 : loses 4 s4x342 :=
  leaf 4 s4x342 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x343 : loses 4 s4x343 :=
  leaf 4 s4x343 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x344 : loses 4 s4x344 :=
  leaf 4 s4x344 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x345 : loses 4 s4x345 :=
  leaf 4 s4x345 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x346 : loses 4 s4x346 :=
  leaf 4 s4x346 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x347 : loses 4 s4x347 :=
  leaf 4 s4x347 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x348 : loses 4 s4x348 :=
  leaf 4 s4x348 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x349 : loses 4 s4x349 :=
  leaf 4 s4x349 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x350 : loses 4 s4x350 :=
  leaf 4 s4x350 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x351 : loses 4 s4x351 :=
  leaf 4 s4x351 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x352 : loses 4 s4x352 :=
  leaf 4 s4x352 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x353 : loses 4 s4x353 :=
  leaf 4 s4x353 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x354 : loses 4 s4x354 :=
  leaf 4 s4x354 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x355 : loses 4 s4x355 :=
  leaf 4 s4x355 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x356 : loses 4 s4x356 :=
  leaf 4 s4x356 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x357 : loses 4 s4x357 :=
  leaf 4 s4x357 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x358 : loses 4 s4x358 :=
  leaf 4 s4x358 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x359 : loses 4 s4x359 :=
  leaf 4 s4x359 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x360 : loses 4 s4x360 :=
  leaf 4 s4x360 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x361 : loses 4 s4x361 :=
  leaf 4 s4x361 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x362 : loses 4 s4x362 :=
  leaf 4 s4x362 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x363 : loses 4 s4x363 :=
  leaf 4 s4x363 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x364 : loses 4 s4x364 :=
  leaf 4 s4x364 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x365 : loses 4 s4x365 :=
  leaf 4 s4x365 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x366 : loses 4 s4x366 :=
  leaf 4 s4x366 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x367 : loses 4 s4x367 :=
  leaf 4 s4x367 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x368 : loses 4 s4x368 :=
  leaf 4 s4x368 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x369 : loses 4 s4x369 :=
  leaf 4 s4x369 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x370 : loses 4 s4x370 :=
  leaf 4 s4x370 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x371 : loses 4 s4x371 :=
  leaf 4 s4x371 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x372 : loses 4 s4x372 :=
  leaf 4 s4x372 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x373 : loses 4 s4x373 :=
  leaf 4 s4x373 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x374 : loses 4 s4x374 :=
  leaf 4 s4x374 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x375 : loses 4 s4x375 :=
  leaf 4 s4x375 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x376 : loses 4 s4x376 :=
  leaf 4 s4x376 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x377 : loses 4 s4x377 :=
  leaf 4 s4x377 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x378 : loses 4 s4x378 :=
  leaf 4 s4x378 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x379 : loses 4 s4x379 :=
  leaf 4 s4x379 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x380 : loses 4 s4x380 :=
  leaf 4 s4x380 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x381 : loses 4 s4x381 :=
  leaf 4 s4x381 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x382 : loses 4 s4x382 :=
  leaf 4 s4x382 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x383 : loses 4 s4x383 :=
  leaf 4 s4x383 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x384 : loses 4 s4x384 :=
  leaf 4 s4x384 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x385 : loses 4 s4x385 :=
  leaf 4 s4x385 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x386 : loses 4 s4x386 :=
  leaf 4 s4x386 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x387 : loses 4 s4x387 :=
  leaf 4 s4x387 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x388 : loses 4 s4x388 :=
  leaf 4 s4x388 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x389 : loses 4 s4x389 :=
  leaf 4 s4x389 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x390 : loses 4 s4x390 :=
  leaf 4 s4x390 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x391 : loses 4 s4x391 :=
  leaf 4 s4x391 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x392 : loses 4 s4x392 :=
  leaf 4 s4x392 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x393 : loses 4 s4x393 :=
  leaf 4 s4x393 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x394 : loses 4 s4x394 :=
  leaf 4 s4x394 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x395 : loses 4 s4x395 :=
  leaf 4 s4x395 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x396 : loses 4 s4x396 :=
  leaf 4 s4x396 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x397 : loses 4 s4x397 :=
  leaf 4 s4x397 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x398 : loses 4 s4x398 :=
  leaf 4 s4x398 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x399 : loses 4 s4x399 :=
  leaf 4 s4x399 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x400 : loses 4 s4x400 :=
  leaf 4 s4x400 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x401 : loses 4 s4x401 :=
  leaf 4 s4x401 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x402 : loses 4 s4x402 :=
  leaf 4 s4x402 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x403 : loses 4 s4x403 :=
  leaf 4 s4x403 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x404 : loses 4 s4x404 :=
  leaf 4 s4x404 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x405 : loses 4 s4x405 :=
  leaf 4 s4x405 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x406 : loses 4 s4x406 :=
  leaf 4 s4x406 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x407 : loses 4 s4x407 :=
  leaf 4 s4x407 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x408 : loses 4 s4x408 :=
  leaf 4 s4x408 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x409 : loses 4 s4x409 :=
  leaf 4 s4x409 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x410 : loses 4 s4x410 :=
  leaf 4 s4x410 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x411 : loses 4 s4x411 :=
  leaf 4 s4x411 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x412 : loses 4 s4x412 :=
  leaf 4 s4x412 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x413 : loses 4 s4x413 :=
  leaf 4 s4x413 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x414 : loses 4 s4x414 :=
  leaf 4 s4x414 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x415 : loses 4 s4x415 :=
  leaf 4 s4x415 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x416 : loses 4 s4x416 :=
  leaf 4 s4x416 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x417 : loses 4 s4x417 :=
  leaf 4 s4x417 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x418 : loses 4 s4x418 :=
  leaf 4 s4x418 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x419 : loses 4 s4x419 :=
  leaf 4 s4x419 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x420 : loses 4 s4x420 :=
  leaf 4 s4x420 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x421 : loses 4 s4x421 :=
  leaf 4 s4x421 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x422 : loses 4 s4x422 :=
  leaf 4 s4x422 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x423 : loses 4 s4x423 :=
  leaf 4 s4x423 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x424 : loses 4 s4x424 :=
  leaf 4 s4x424 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x425 : loses 4 s4x425 :=
  leaf 4 s4x425 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x426 : loses 4 s4x426 :=
  leaf 4 s4x426 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x427 : loses 4 s4x427 :=
  leaf 4 s4x427 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x428 : loses 4 s4x428 :=
  leaf 4 s4x428 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x429 : loses 4 s4x429 :=
  leaf 4 s4x429 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x430 : loses 4 s4x430 :=
  leaf 4 s4x430 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x431 : loses 4 s4x431 :=
  leaf 4 s4x431 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x432 : loses 4 s4x432 :=
  leaf 4 s4x432 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x433 : loses 4 s4x433 :=
  leaf 4 s4x433 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x434 : loses 4 s4x434 :=
  leaf 4 s4x434 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x435 : loses 4 s4x435 :=
  leaf 4 s4x435 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x436 : loses 4 s4x436 :=
  leaf 4 s4x436 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x437 : loses 4 s4x437 :=
  leaf 4 s4x437 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x438 : loses 4 s4x438 :=
  leaf 4 s4x438 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x439 : loses 4 s4x439 :=
  leaf 4 s4x439 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x440 : loses 4 s4x440 :=
  leaf 4 s4x440 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x441 : loses 4 s4x441 :=
  leaf 4 s4x441 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x442 : loses 4 s4x442 :=
  leaf 4 s4x442 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x443 : loses 4 s4x443 :=
  leaf 4 s4x443 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x444 : loses 4 s4x444 :=
  leaf 4 s4x444 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x445 : loses 4 s4x445 :=
  leaf 4 s4x445 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x446 : loses 4 s4x446 :=
  leaf 4 s4x446 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x447 : loses 4 s4x447 :=
  leaf 4 s4x447 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x448 : loses 4 s4x448 :=
  leaf 4 s4x448 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x449 : loses 4 s4x449 :=
  leaf 4 s4x449 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x450 : loses 4 s4x450 :=
  leaf 4 s4x450 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x451 : loses 4 s4x451 :=
  leaf 4 s4x451 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x452 : loses 4 s4x452 :=
  leaf 4 s4x452 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x453 : loses 4 s4x453 :=
  leaf 4 s4x453 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x454 : loses 4 s4x454 :=
  leaf 4 s4x454 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x455 : loses 4 s4x455 :=
  leaf 4 s4x455 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x456 : loses 4 s4x456 :=
  leaf 4 s4x456 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x457 : loses 4 s4x457 :=
  leaf 4 s4x457 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x458 : loses 4 s4x458 :=
  leaf 4 s4x458 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x459 : loses 4 s4x459 :=
  leaf 4 s4x459 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x460 : loses 4 s4x460 :=
  leaf 4 s4x460 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x461 : loses 4 s4x461 :=
  leaf 4 s4x461 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x462 : loses 4 s4x462 :=
  leaf 4 s4x462 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x463 : loses 4 s4x463 :=
  leaf 4 s4x463 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x464 : loses 4 s4x464 :=
  leaf 4 s4x464 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x465 : loses 4 s4x465 :=
  leaf 4 s4x465 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x466 : loses 4 s4x466 :=
  leaf 4 s4x466 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x467 : loses 4 s4x467 :=
  leaf 4 s4x467 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x468 : loses 4 s4x468 :=
  leaf 4 s4x468 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x469 : loses 4 s4x469 :=
  leaf 4 s4x469 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x470 : loses 4 s4x470 :=
  leaf 4 s4x470 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x471 : loses 4 s4x471 :=
  leaf 4 s4x471 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x472 : loses 4 s4x472 :=
  leaf 4 s4x472 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x473 : loses 4 s4x473 :=
  leaf 4 s4x473 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x474 : loses 4 s4x474 :=
  leaf 4 s4x474 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x475 : loses 4 s4x475 :=
  leaf 4 s4x475 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x476 : loses 4 s4x476 :=
  leaf 4 s4x476 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x477 : loses 4 s4x477 :=
  leaf 4 s4x477 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x478 : loses 4 s4x478 :=
  leaf 4 s4x478 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x479 : loses 4 s4x479 :=
  leaf 4 s4x479 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x480 : loses 4 s4x480 :=
  leaf 4 s4x480 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x481 : loses 4 s4x481 :=
  leaf 4 s4x481 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x482 : loses 4 s4x482 :=
  leaf 4 s4x482 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x483 : loses 4 s4x483 :=
  leaf 4 s4x483 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x484 : loses 4 s4x484 :=
  leaf 4 s4x484 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x485 : loses 4 s4x485 :=
  leaf 4 s4x485 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x486 : loses 4 s4x486 :=
  leaf 4 s4x486 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x487 : loses 4 s4x487 :=
  leaf 4 s4x487 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x488 : loses 4 s4x488 :=
  leaf 4 s4x488 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x489 : loses 4 s4x489 :=
  leaf 4 s4x489 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x490 : loses 4 s4x490 :=
  leaf 4 s4x490 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x491 : loses 4 s4x491 :=
  leaf 4 s4x491 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x492 : loses 4 s4x492 :=
  leaf 4 s4x492 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x493 : loses 4 s4x493 :=
  leaf 4 s4x493 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x494 : loses 4 s4x494 :=
  leaf 4 s4x494 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x495 : loses 4 s4x495 :=
  leaf 4 s4x495 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x496 : loses 4 s4x496 :=
  leaf 4 s4x496 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x497 : loses 4 s4x497 :=
  leaf 4 s4x497 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x498 : loses 4 s4x498 :=
  leaf 4 s4x498 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x499 : loses 4 s4x499 :=
  leaf 4 s4x499 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x500 : loses 4 s4x500 :=
  leaf 4 s4x500 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x501 : loses 4 s4x501 :=
  leaf 4 s4x501 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x502 : loses 4 s4x502 :=
  leaf 4 s4x502 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x503 : loses 4 s4x503 :=
  leaf 4 s4x503 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x504 : loses 4 s4x504 :=
  leaf 4 s4x504 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x505 : loses 4 s4x505 :=
  leaf 4 s4x505 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x506 : loses 4 s4x506 :=
  leaf 4 s4x506 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x507 : loses 4 s4x507 :=
  leaf 4 s4x507 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x508 : loses 4 s4x508 :=
  leaf 4 s4x508 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x509 : loses 4 s4x509 :=
  leaf 4 s4x509 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x510 : loses 4 s4x510 :=
  leaf 4 s4x510 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x511 : loses 4 s4x511 :=
  leaf 4 s4x511 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x512 : loses 4 s4x512 :=
  leaf 4 s4x512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x513 : loses 4 s4x513 :=
  leaf 4 s4x513 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x514 : loses 4 s4x514 :=
  leaf 4 s4x514 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x515 : loses 4 s4x515 :=
  leaf 4 s4x515 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x516 : loses 4 s4x516 :=
  leaf 4 s4x516 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x517 : loses 4 s4x517 :=
  leaf 4 s4x517 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x518 : loses 4 s4x518 :=
  leaf 4 s4x518 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x519 : loses 4 s4x519 :=
  leaf 4 s4x519 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x520 : loses 4 s4x520 :=
  leaf 4 s4x520 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x521 : loses 4 s4x521 :=
  leaf 4 s4x521 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x522 : loses 4 s4x522 :=
  leaf 4 s4x522 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x523 : loses 4 s4x523 :=
  leaf 4 s4x523 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x524 : loses 4 s4x524 :=
  leaf 4 s4x524 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x525 : loses 4 s4x525 :=
  leaf 4 s4x525 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x526 : loses 4 s4x526 :=
  leaf 4 s4x526 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x527 : loses 4 s4x527 :=
  leaf 4 s4x527 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x528 : loses 4 s4x528 :=
  leaf 4 s4x528 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x529 : loses 4 s4x529 :=
  leaf 4 s4x529 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x530 : loses 4 s4x530 :=
  leaf 4 s4x530 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x531 : loses 4 s4x531 :=
  leaf 4 s4x531 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x532 : loses 4 s4x532 :=
  leaf 4 s4x532 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x533 : loses 4 s4x533 :=
  leaf 4 s4x533 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x534 : loses 4 s4x534 :=
  leaf 4 s4x534 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x535 : loses 4 s4x535 :=
  leaf 4 s4x535 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x536 : loses 4 s4x536 :=
  leaf 4 s4x536 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x537 : loses 4 s4x537 :=
  leaf 4 s4x537 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x538 : loses 4 s4x538 :=
  leaf 4 s4x538 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x539 : loses 4 s4x539 :=
  leaf 4 s4x539 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x540 : loses 4 s4x540 :=
  leaf 4 s4x540 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x541 : loses 4 s4x541 :=
  leaf 4 s4x541 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x542 : loses 4 s4x542 :=
  leaf 4 s4x542 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x543 : loses 4 s4x543 :=
  leaf 4 s4x543 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x544 : loses 4 s4x544 :=
  leaf 4 s4x544 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x545 : loses 4 s4x545 :=
  leaf 4 s4x545 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x546 : loses 4 s4x546 :=
  leaf 4 s4x546 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x547 : loses 4 s4x547 :=
  leaf 4 s4x547 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x548 : loses 4 s4x548 :=
  leaf 4 s4x548 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x549 : loses 4 s4x549 :=
  leaf 4 s4x549 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x550 : loses 4 s4x550 :=
  leaf 4 s4x550 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x551 : loses 4 s4x551 :=
  leaf 4 s4x551 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x552 : loses 4 s4x552 :=
  leaf 4 s4x552 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x553 : loses 4 s4x553 :=
  leaf 4 s4x553 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x554 : loses 4 s4x554 :=
  leaf 4 s4x554 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x555 : loses 4 s4x555 :=
  leaf 4 s4x555 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x556 : loses 4 s4x556 :=
  leaf 4 s4x556 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x557 : loses 4 s4x557 :=
  leaf 4 s4x557 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x558 : loses 4 s4x558 :=
  leaf 4 s4x558 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x559 : loses 4 s4x559 :=
  leaf 4 s4x559 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x560 : loses 4 s4x560 :=
  leaf 4 s4x560 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x561 : loses 4 s4x561 :=
  leaf 4 s4x561 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x562 : loses 4 s4x562 :=
  leaf 4 s4x562 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x563 : loses 4 s4x563 :=
  leaf 4 s4x563 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x564 : loses 4 s4x564 :=
  leaf 4 s4x564 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x565 : loses 4 s4x565 :=
  leaf 4 s4x565 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x566 : loses 4 s4x566 :=
  leaf 4 s4x566 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x567 : loses 4 s4x567 :=
  leaf 4 s4x567 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x568 : loses 4 s4x568 :=
  leaf 4 s4x568 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x569 : loses 4 s4x569 :=
  leaf 4 s4x569 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x570 : loses 4 s4x570 :=
  leaf 4 s4x570 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x571 : loses 4 s4x571 :=
  leaf 4 s4x571 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x572 : loses 4 s4x572 :=
  leaf 4 s4x572 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x573 : loses 4 s4x573 :=
  leaf 4 s4x573 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x574 : loses 4 s4x574 :=
  leaf 4 s4x574 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x575 : loses 4 s4x575 :=
  leaf 4 s4x575 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x576 : loses 4 s4x576 :=
  leaf 4 s4x576 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x577 : loses 4 s4x577 :=
  leaf 4 s4x577 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x578 : loses 4 s4x578 :=
  leaf 4 s4x578 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x579 : loses 4 s4x579 :=
  leaf 4 s4x579 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x580 : loses 4 s4x580 :=
  leaf 4 s4x580 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x581 : loses 4 s4x581 :=
  leaf 4 s4x581 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x582 : loses 4 s4x582 :=
  leaf 4 s4x582 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x583 : loses 4 s4x583 :=
  leaf 4 s4x583 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x584 : loses 4 s4x584 :=
  leaf 4 s4x584 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x585 : loses 4 s4x585 :=
  leaf 4 s4x585 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x586 : loses 4 s4x586 :=
  leaf 4 s4x586 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x587 : loses 4 s4x587 :=
  leaf 4 s4x587 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x588 : loses 4 s4x588 :=
  leaf 4 s4x588 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x589 : loses 4 s4x589 :=
  leaf 4 s4x589 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x590 : loses 4 s4x590 :=
  leaf 4 s4x590 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x591 : loses 4 s4x591 :=
  leaf 4 s4x591 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x592 : loses 4 s4x592 :=
  leaf 4 s4x592 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x593 : loses 4 s4x593 :=
  leaf 4 s4x593 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x594 : loses 4 s4x594 :=
  leaf 4 s4x594 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x595 : loses 4 s4x595 :=
  leaf 4 s4x595 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x596 : loses 4 s4x596 :=
  leaf 4 s4x596 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x597 : loses 4 s4x597 :=
  leaf 4 s4x597 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x598 : loses 4 s4x598 :=
  leaf 4 s4x598 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x599 : loses 4 s4x599 :=
  leaf 4 s4x599 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x600 : loses 4 s4x600 :=
  leaf 4 s4x600 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x601 : loses 4 s4x601 :=
  leaf 4 s4x601 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x602 : loses 4 s4x602 :=
  leaf 4 s4x602 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x603 : loses 4 s4x603 :=
  leaf 4 s4x603 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x604 : loses 4 s4x604 :=
  leaf 4 s4x604 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x605 : loses 4 s4x605 :=
  leaf 4 s4x605 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x606 : loses 4 s4x606 :=
  leaf 4 s4x606 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x607 : loses 4 s4x607 :=
  leaf 4 s4x607 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x608 : loses 4 s4x608 :=
  leaf 4 s4x608 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x609 : loses 4 s4x609 :=
  leaf 4 s4x609 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x610 : loses 4 s4x610 :=
  leaf 4 s4x610 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x611 : loses 4 s4x611 :=
  leaf 4 s4x611 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x612 : loses 4 s4x612 :=
  leaf 4 s4x612 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x613 : loses 4 s4x613 :=
  leaf 4 s4x613 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x614 : loses 4 s4x614 :=
  leaf 4 s4x614 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x615 : loses 4 s4x615 :=
  leaf 4 s4x615 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x616 : loses 4 s4x616 :=
  leaf 4 s4x616 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x617 : loses 4 s4x617 :=
  leaf 4 s4x617 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x618 : loses 4 s4x618 :=
  leaf 4 s4x618 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x619 : loses 4 s4x619 :=
  leaf 4 s4x619 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x620 : loses 4 s4x620 :=
  leaf 4 s4x620 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x621 : loses 4 s4x621 :=
  leaf 4 s4x621 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x622 : loses 4 s4x622 :=
  leaf 4 s4x622 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x623 : loses 4 s4x623 :=
  leaf 4 s4x623 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b4x624 : loses 4 s4x624 :=
  leaf 4 s4x624 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x0 : loses 5 s5x0 :=
  certify 4 s5x0 [s4x0]
    (moreKids b4x0 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x1 : loses 5 s5x1 :=
  certify 4 s5x1 []
    (noKids 4)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x2 : loses 5 s5x2 :=
  certify 4 s5x2 [s4x1]
    (moreKids b4x1 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x3 : loses 5 s5x3 :=
  certify 4 s5x3 [s4x2]
    (moreKids b4x2 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x4 : loses 5 s5x4 :=
  certify 4 s5x4 [s4x3]
    (moreKids b4x3 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x5 : loses 5 s5x5 :=
  certify 4 s5x5 []
    (noKids 4)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x6 : loses 5 s5x6 :=
  certify 4 s5x6 [s4x4]
    (moreKids b4x4 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x7 : loses 5 s5x7 :=
  certify 4 s5x7 [s4x5]
    (moreKids b4x5 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x8 : loses 5 s5x8 :=
  certify 4 s5x8 [s4x6]
    (moreKids b4x6 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x9 : loses 5 s5x9 :=
  certify 4 s5x9 [s4x7]
    (moreKids b4x7 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x10 : loses 5 s5x10 :=
  certify 4 s5x10 [s4x0, s4x1, s4x2, s4x4, s4x5, s4x6, s4x7, s4x8]
    (moreKids b4x0 (moreKids b4x1 (moreKids b4x2 (moreKids b4x4 (moreKids b4x5 (moreKids b4x6 (moreKids b4x7 (moreKids b4x8 (noKids 4)))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x11 : loses 5 s5x11 :=
  certify 4 s5x11 [s4x9]
    (moreKids b4x9 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x12 : loses 5 s5x12 :=
  certify 4 s5x12 [s4x10]
    (moreKids b4x10 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x13 : loses 5 s5x13 :=
  certify 4 s5x13 [s4x11, s4x12, s4x13, s4x14]
    (moreKids b4x11 (moreKids b4x12 (moreKids b4x13 (moreKids b4x14 (noKids 4)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x14 : loses 5 s5x14 :=
  certify 4 s5x14 [s4x15, s4x16]
    (moreKids b4x15 (moreKids b4x16 (noKids 4)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x15 : loses 5 s5x15 :=
  certify 4 s5x15 [s4x11, s4x17, s4x18, s4x19]
    (moreKids b4x11 (moreKids b4x17 (moreKids b4x18 (moreKids b4x19 (noKids 4)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x16 : loses 5 s5x16 :=
  certify 4 s5x16 [s4x20]
    (moreKids b4x20 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x17 : loses 5 s5x17 :=
  certify 4 s5x17 [s4x12, s4x17, s4x21, s4x22]
    (moreKids b4x12 (moreKids b4x17 (moreKids b4x21 (moreKids b4x22 (noKids 4)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x18 : loses 5 s5x18 :=
  certify 4 s5x18 [s4x23, s4x24]
    (moreKids b4x23 (moreKids b4x24 (noKids 4)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x19 : loses 5 s5x19 :=
  certify 4 s5x19 [s4x10, s4x15, s4x20, s4x23, s4x25, s4x26, s4x27, s4x28, s4x29, s4x30, s4x31, s4x32, s4x33, s4x34, s4x35, s4x36]
    (moreKids b4x10 (moreKids b4x15 (moreKids b4x20 (moreKids b4x23 (moreKids b4x25 (moreKids b4x26 (moreKids b4x27 (moreKids b4x28 (moreKids b4x29 (moreKids b4x30 (moreKids b4x31 (moreKids b4x32 (moreKids b4x33 (moreKids b4x34 (moreKids b4x35 (moreKids b4x36 (noKids 4)))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x20 : loses 5 s5x20 :=
  certify 4 s5x20 [s4x10, s4x13, s4x15, s4x18, s4x20, s4x21, s4x23, s4x31, s4x37]
    (moreKids b4x10 (moreKids b4x13 (moreKids b4x15 (moreKids b4x18 (moreKids b4x20 (moreKids b4x21 (moreKids b4x23 (moreKids b4x31 (moreKids b4x37 (noKids 4))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x21 : loses 5 s5x21 :=
  certify 4 s5x21 [s4x10, s4x15, s4x20, s4x23, s4x31, s4x38, s4x39]
    (moreKids b4x10 (moreKids b4x15 (moreKids b4x20 (moreKids b4x23 (moreKids b4x31 (moreKids b4x38 (moreKids b4x39 (noKids 4))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x22 : loses 5 s5x22 :=
  certify 4 s5x22 [s4x40]
    (moreKids b4x40 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x23 : loses 5 s5x23 :=
  certify 4 s5x23 [s4x25, s4x41]
    (moreKids b4x25 (moreKids b4x41 (noKids 4)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x24 : loses 5 s5x24 :=
  certify 4 s5x24 [s4x9, s4x14, s4x16, s4x22, s4x24, s4x26, s4x37, s4x38, s4x40, s4x42, s4x43, s4x44, s4x45, s4x46, s4x47, s4x48]
    (moreKids b4x9 (moreKids b4x14 (moreKids b4x16 (moreKids b4x22 (moreKids b4x24 (moreKids b4x26 (moreKids b4x37 (moreKids b4x38 (moreKids b4x40 (moreKids b4x42 (moreKids b4x43 (moreKids b4x44 (moreKids b4x45 (moreKids b4x46 (moreKids b4x47 (moreKids b4x48 (noKids 4)))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x25 : loses 5 s5x25 :=
  certify 4 s5x25 [s4x9, s4x16, s4x24, s4x27, s4x40, s4x41, s4x42, s4x49]
    (moreKids b4x9 (moreKids b4x16 (moreKids b4x24 (moreKids b4x27 (moreKids b4x40 (moreKids b4x41 (moreKids b4x42 (moreKids b4x49 (noKids 4)))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x26 : loses 5 s5x26 :=
  certify 4 s5x26 [s4x9, s4x16, s4x24, s4x28, s4x40, s4x42, s4x50, s4x51]
    (moreKids b4x9 (moreKids b4x16 (moreKids b4x24 (moreKids b4x28 (moreKids b4x40 (moreKids b4x42 (moreKids b4x50 (moreKids b4x51 (noKids 4)))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x27 : loses 5 s5x27 :=
  certify 4 s5x27 [s4x29, s4x49]
    (moreKids b4x29 (moreKids b4x49 (noKids 4)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x28 : loses 5 s5x28 :=
  certify 4 s5x28 [s4x30, s4x47, s4x52]
    (moreKids b4x30 (moreKids b4x47 (moreKids b4x52 (noKids 4))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x29 : loses 5 s5x29 :=
  certify 4 s5x29 [s4x32, s4x50]
    (moreKids b4x32 (moreKids b4x50 (noKids 4)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x30 : loses 5 s5x30 :=
  certify 4 s5x30 [s4x33, s4x44, s4x53]
    (moreKids b4x33 (moreKids b4x44 (moreKids b4x53 (noKids 4))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x31 : loses 5 s5x31 :=
  certify 4 s5x31 [s4x45, s4x53]
    (moreKids b4x45 (moreKids b4x53 (noKids 4)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x32 : loses 5 s5x32 :=
  certify 4 s5x32 [s4x34, s4x51]
    (moreKids b4x34 (moreKids b4x51 (noKids 4)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x33 : loses 5 s5x33 :=
  certify 4 s5x33 [s4x35, s4x47, s4x52]
    (moreKids b4x35 (moreKids b4x47 (moreKids b4x52 (noKids 4))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x34 : loses 5 s5x34 :=
  certify 4 s5x34 [s4x39, s4x48, s4x54, s4x55, s4x56, s4x57]
    (moreKids b4x39 (moreKids b4x48 (moreKids b4x54 (moreKids b4x55 (moreKids b4x56 (moreKids b4x57 (noKids 4)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x35 : loses 5 s5x35 :=
  certify 4 s5x35 [s4x10, s4x15, s4x20, s4x23, s4x31, s4x58, s4x59, s4x60, s4x61, s4x62, s4x63]
    (moreKids b4x10 (moreKids b4x15 (moreKids b4x20 (moreKids b4x23 (moreKids b4x31 (moreKids b4x58 (moreKids b4x59 (moreKids b4x60 (moreKids b4x61 (moreKids b4x62 (moreKids b4x63 (noKids 4))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x36 : loses 5 s5x36 :=
  certify 4 s5x36 [s4x58, s4x64]
    (moreKids b4x58 (moreKids b4x64 (noKids 4)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x37 : loses 5 s5x37 :=
  certify 4 s5x37 [s4x0, s4x2, s4x5, s4x7, s4x8, s4x19, s4x59, s4x65, s4x66]
    (moreKids b4x0 (moreKids b4x2 (moreKids b4x5 (moreKids b4x7 (moreKids b4x8 (moreKids b4x19 (moreKids b4x59 (moreKids b4x65 (moreKids b4x66 (noKids 4))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x38 : loses 5 s5x38 :=
  certify 4 s5x38 [s4x60, s4x67]
    (moreKids b4x60 (moreKids b4x67 (noKids 4)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x39 : loses 5 s5x39 :=
  certify 4 s5x39 [s4x61, s4x65]
    (moreKids b4x61 (moreKids b4x65 (noKids 4)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x40 : loses 5 s5x40 :=
  certify 4 s5x40 [s4x9, s4x16, s4x24, s4x40, s4x42, s4x62, s4x64, s4x67]
    (moreKids b4x9 (moreKids b4x16 (moreKids b4x24 (moreKids b4x40 (moreKids b4x42 (moreKids b4x62 (moreKids b4x64 (moreKids b4x67 (noKids 4)))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x41 : loses 5 s5x41 :=
  certify 4 s5x41 [s4x63, s4x66]
    (moreKids b4x63 (moreKids b4x66 (noKids 4)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x42 : loses 5 s5x42 :=
  certify 4 s5x42 [s4x68]
    (moreKids b4x68 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x43 : loses 5 s5x43 :=
  certify 4 s5x43 []
    (noKids 4)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x44 : loses 5 s5x44 :=
  certify 4 s5x44 [s4x69]
    (moreKids b4x69 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x45 : loses 5 s5x45 :=
  certify 4 s5x45 [s4x3, s4x69, s4x70, s4x71, s4x72, s4x73, s4x74, s4x75, s4x76, s4x77, s4x78, s4x79, s4x80, s4x81, s4x82, s4x83]
    (moreKids b4x3 (moreKids b4x69 (moreKids b4x70 (moreKids b4x71 (moreKids b4x72 (moreKids b4x73 (moreKids b4x74 (moreKids b4x75 (moreKids b4x76 (moreKids b4x77 (moreKids b4x78 (moreKids b4x79 (moreKids b4x80 (moreKids b4x81 (moreKids b4x82 (moreKids b4x83 (noKids 4)))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x46 : loses 5 s5x46 :=
  certify 4 s5x46 [s4x3, s4x68, s4x69, s4x71, s4x73, s4x75, s4x84]
    (moreKids b4x3 (moreKids b4x68 (moreKids b4x69 (moreKids b4x71 (moreKids b4x73 (moreKids b4x75 (moreKids b4x84 (noKids 4))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x47 : loses 5 s5x47 :=
  certify 4 s5x47 [s4x3, s4x69, s4x71, s4x73, s4x75, s4x85, s4x86]
    (moreKids b4x3 (moreKids b4x69 (moreKids b4x71 (moreKids b4x73 (moreKids b4x75 (moreKids b4x85 (moreKids b4x86 (noKids 4))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x48 : loses 5 s5x48 :=
  certify 4 s5x48 []
    (noKids 4)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x49 : loses 5 s5x49 :=
  certify 4 s5x49 [s4x84]
    (moreKids b4x84 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x50 : loses 5 s5x50 :=
  certify 4 s5x50 [s4x79, s4x87]
    (moreKids b4x79 (moreKids b4x87 (noKids 4)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x51 : loses 5 s5x51 :=
  certify 4 s5x51 [s4x73]
    (moreKids b4x73 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x52 : loses 5 s5x52 :=
  certify 4 s5x52 [s4x75]
    (moreKids b4x75 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x53 : loses 5 s5x53 :=
  certify 4 s5x53 [s4x88]
    (moreKids b4x88 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x54 : loses 5 s5x54 :=
  certify 4 s5x54 [s4x3]
    (moreKids b4x3 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x55 : loses 5 s5x55 :=
  certify 4 s5x55 [s4x85]
    (moreKids b4x85 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x56 : loses 5 s5x56 :=
  certify 4 s5x56 [s4x72, s4x89]
    (moreKids b4x72 (moreKids b4x89 (noKids 4)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x57 : loses 5 s5x57 :=
  certify 4 s5x57 [s4x74, s4x89]
    (moreKids b4x74 (moreKids b4x89 (noKids 4)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x58 : loses 5 s5x58 :=
  certify 4 s5x58 [s4x76]
    (moreKids b4x76 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x59 : loses 5 s5x59 :=
  certify 4 s5x59 [s4x77]
    (moreKids b4x77 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x60 : loses 5 s5x60 :=
  certify 4 s5x60 [s4x86]
    (moreKids b4x86 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x61 : loses 5 s5x61 :=
  certify 4 s5x61 [s4x79, s4x87]
    (moreKids b4x79 (moreKids b4x87 (noKids 4)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x62 : loses 5 s5x62 :=
  certify 4 s5x62 [s4x90]
    (moreKids b4x90 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x63 : loses 5 s5x63 :=
  certify 4 s5x63 [s4x81, s4x91, s4x92, s4x93]
    (moreKids b4x81 (moreKids b4x91 (moreKids b4x92 (moreKids b4x93 (noKids 4)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x64 : loses 5 s5x64 :=
  certify 4 s5x64 [s4x82]
    (moreKids b4x82 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x65 : loses 5 s5x65 :=
  certify 4 s5x65 [s4x83]
    (moreKids b4x83 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x66 : loses 5 s5x66 :=
  certify 4 s5x66 [s4x94]
    (moreKids b4x94 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x67 : loses 5 s5x67 :=
  certify 4 s5x67 [s4x9]
    (moreKids b4x9 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x68 : loses 5 s5x68 :=
  certify 4 s5x68 [s4x95]
    (moreKids b4x95 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x69 : loses 5 s5x69 :=
  certify 4 s5x69 [s4x96]
    (moreKids b4x96 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x70 : loses 5 s5x70 :=
  certify 4 s5x70 [s4x2, s4x5, s4x7, s4x8, s4x9, s4x69, s4x71, s4x73, s4x75, s4x94, s4x95, s4x96, s4x97, s4x98, s4x99, s4x100]
    (moreKids b4x2 (moreKids b4x5 (moreKids b4x7 (moreKids b4x8 (moreKids b4x9 (moreKids b4x69 (moreKids b4x71 (moreKids b4x73 (moreKids b4x75 (moreKids b4x94 (moreKids b4x95 (moreKids b4x96 (moreKids b4x97 (moreKids b4x98 (moreKids b4x99 (moreKids b4x100 (noKids 4)))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x71 : loses 5 s5x71 :=
  certify 4 s5x71 [s4x101]
    (moreKids b4x101 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x72 : loses 5 s5x72 :=
  certify 4 s5x72 [s4x97]
    (moreKids b4x97 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x73 : loses 5 s5x73 :=
  certify 4 s5x73 [s4x102]
    (moreKids b4x102 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x74 : loses 5 s5x74 :=
  certify 4 s5x74 [s4x99]
    (moreKids b4x99 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x75 : loses 5 s5x75 :=
  certify 4 s5x75 [s4x100]
    (moreKids b4x100 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x76 : loses 5 s5x76 :=
  certify 4 s5x76 [s4x103, s4x104]
    (moreKids b4x103 (moreKids b4x104 (noKids 4)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x77 : loses 5 s5x77 :=
  certify 4 s5x77 [s4x105, s4x106]
    (moreKids b4x105 (moreKids b4x106 (noKids 4)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x78 : loses 5 s5x78 :=
  certify 4 s5x78 []
    (noKids 4)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x79 : loses 5 s5x79 :=
  certify 4 s5x79 [s4x107]
    (moreKids b4x107 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x80 : loses 5 s5x80 :=
  certify 4 s5x80 [s4x8]
    (moreKids b4x8 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x81 : loses 5 s5x81 :=
  certify 4 s5x81 [s4x103, s4x108]
    (moreKids b4x103 (moreKids b4x108 (noKids 4)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x82 : loses 5 s5x82 :=
  certify 4 s5x82 []
    (noKids 4)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x83 : loses 5 s5x83 :=
  certify 4 s5x83 [s4x104, s4x107, s4x108]
    (moreKids b4x104 (moreKids b4x107 (moreKids b4x108 (noKids 4))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x84 : loses 5 s5x84 :=
  certify 4 s5x84 []
    (noKids 4)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x85 : loses 5 s5x85 :=
  certify 4 s5x85 []
    (noKids 4)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x86 : loses 5 s5x86 :=
  certify 4 s5x86 []
    (noKids 4)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x87 : loses 5 s5x87 :=
  certify 4 s5x87 [s4x105, s4x109]
    (moreKids b4x105 (moreKids b4x109 (noKids 4)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x88 : loses 5 s5x88 :=
  certify 4 s5x88 [s4x106, s4x109]
    (moreKids b4x106 (moreKids b4x109 (noKids 4)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x89 : loses 5 s5x89 :=
  certify 4 s5x89 []
    (noKids 4)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x90 : loses 5 s5x90 :=
  certify 4 s5x90 []
    (noKids 4)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x91 : loses 5 s5x91 :=
  certify 4 s5x91 []
    (noKids 4)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x92 : loses 5 s5x92 :=
  certify 4 s5x92 []
    (noKids 4)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x93 : loses 5 s5x93 :=
  certify 4 s5x93 []
    (noKids 4)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x94 : loses 5 s5x94 :=
  certify 4 s5x94 [s4x110, s4x111, s4x112]
    (moreKids b4x110 (moreKids b4x111 (moreKids b4x112 (noKids 4))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x95 : loses 5 s5x95 :=
  certify 4 s5x95 []
    (noKids 4)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x96 : loses 5 s5x96 :=
  certify 4 s5x96 []
    (noKids 4)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x97 : loses 5 s5x97 :=
  certify 4 s5x97 []
    (noKids 4)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x98 : loses 5 s5x98 :=
  certify 4 s5x98 [s4x0, s4x2, s4x5, s4x7, s4x8, s4x113, s4x114]
    (moreKids b4x0 (moreKids b4x2 (moreKids b4x5 (moreKids b4x7 (moreKids b4x8 (moreKids b4x113 (moreKids b4x114 (noKids 4))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x99 : loses 5 s5x99 :=
  certify 4 s5x99 [s4x115]
    (moreKids b4x115 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x100 : loses 5 s5x100 :=
  certify 4 s5x100 [s4x113, s4x115]
    (moreKids b4x113 (moreKids b4x115 (noKids 4)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x101 : loses 5 s5x101 :=
  certify 4 s5x101 [s4x3]
    (moreKids b4x3 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x102 : loses 5 s5x102 :=
  certify 4 s5x102 [s4x114]
    (moreKids b4x114 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x103 : loses 5 s5x103 :=
  certify 4 s5x103 [s4x116]
    (moreKids b4x116 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x104 : loses 5 s5x104 :=
  certify 4 s5x104 [s4x116]
    (moreKids b4x116 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x105 : loses 5 s5x105 :=
  certify 4 s5x105 [s4x117]
    (moreKids b4x117 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x106 : loses 5 s5x106 :=
  certify 4 s5x106 [s4x118]
    (moreKids b4x118 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x107 : loses 5 s5x107 :=
  certify 4 s5x107 [s4x0, s4x2, s4x5, s4x7, s4x8, s4x116, s4x117, s4x118]
    (moreKids b4x0 (moreKids b4x2 (moreKids b4x5 (moreKids b4x7 (moreKids b4x8 (moreKids b4x116 (moreKids b4x117 (moreKids b4x118 (noKids 4)))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x108 : loses 5 s5x108 :=
  certify 4 s5x108 [s4x119, s4x120, s4x121]
    (moreKids b4x119 (moreKids b4x120 (moreKids b4x121 (noKids 4))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x109 : loses 5 s5x109 :=
  certify 4 s5x109 [s4x11, s4x14, s4x122, s4x123]
    (moreKids b4x11 (moreKids b4x14 (moreKids b4x122 (moreKids b4x123 (noKids 4)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x110 : loses 5 s5x110 :=
  certify 4 s5x110 [s4x124, s4x125]
    (moreKids b4x124 (moreKids b4x125 (noKids 4)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x111 : loses 5 s5x111 :=
  certify 4 s5x111 [s4x103, s4x119, s4x124, s4x126, s4x127, s4x128, s4x129, s4x130, s4x131, s4x132, s4x133]
    (moreKids b4x103 (moreKids b4x119 (moreKids b4x124 (moreKids b4x126 (moreKids b4x127 (moreKids b4x128 (moreKids b4x129 (moreKids b4x130 (moreKids b4x131 (moreKids b4x132 (moreKids b4x133 (noKids 4))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x112 : loses 5 s5x112 :=
  certify 4 s5x112 [s4x12, s4x103, s4x119, s4x122, s4x124, s4x130, s4x131, s4x134, s4x135]
    (moreKids b4x12 (moreKids b4x103 (moreKids b4x119 (moreKids b4x122 (moreKids b4x124 (moreKids b4x130 (moreKids b4x131 (moreKids b4x134 (moreKids b4x135 (noKids 4))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x113 : loses 5 s5x113 :=
  certify 4 s5x113 [s4x103, s4x119, s4x124, s4x130, s4x131, s4x136, s4x137, s4x138]
    (moreKids b4x103 (moreKids b4x119 (moreKids b4x124 (moreKids b4x130 (moreKids b4x131 (moreKids b4x136 (moreKids b4x137 (moreKids b4x138 (noKids 4)))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x114 : loses 5 s5x114 :=
  certify 4 s5x114 [s4x139, s4x140]
    (moreKids b4x139 (moreKids b4x140 (noKids 4)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x115 : loses 5 s5x115 :=
  certify 4 s5x115 [s4x61, s4x104, s4x120, s4x125, s4x139, s4x141, s4x142, s4x143, s4x144, s4x145, s4x146, s4x147, s4x148, s4x149, s4x150, s4x151]
    (moreKids b4x61 (moreKids b4x104 (moreKids b4x120 (moreKids b4x125 (moreKids b4x139 (moreKids b4x141 (moreKids b4x142 (moreKids b4x143 (moreKids b4x144 (moreKids b4x145 (moreKids b4x146 (moreKids b4x147 (moreKids b4x148 (moreKids b4x149 (moreKids b4x150 (moreKids b4x151 (noKids 4)))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x116 : loses 5 s5x116 :=
  certify 4 s5x116 [s4x13, s4x104, s4x120, s4x123, s4x125, s4x134, s4x139, s4x146, s4x152]
    (moreKids b4x13 (moreKids b4x104 (moreKids b4x120 (moreKids b4x123 (moreKids b4x125 (moreKids b4x134 (moreKids b4x139 (moreKids b4x146 (moreKids b4x152 (noKids 4))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x117 : loses 5 s5x117 :=
  certify 4 s5x117 [s4x104, s4x120, s4x125, s4x139, s4x146, s4x153, s4x154]
    (moreKids b4x104 (moreKids b4x120 (moreKids b4x125 (moreKids b4x139 (moreKids b4x146 (moreKids b4x153 (moreKids b4x154 (noKids 4))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x118 : loses 5 s5x118 :=
  certify 4 s5x118 [s4x131, s4x155]
    (moreKids b4x131 (moreKids b4x155 (noKids 4)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x119 : loses 5 s5x119 :=
  certify 4 s5x119 [s4x14, s4x94, s4x121, s4x126, s4x135, s4x136, s4x140, s4x141, s4x152, s4x153, s4x155, s4x156, s4x157, s4x158, s4x159, s4x160, s4x161, s4x162, s4x163]
    (moreKids b4x14 (moreKids b4x94 (moreKids b4x121 (moreKids b4x126 (moreKids b4x135 (moreKids b4x136 (moreKids b4x140 (moreKids b4x141 (moreKids b4x152 (moreKids b4x153 (moreKids b4x155 (moreKids b4x156 (moreKids b4x157 (moreKids b4x158 (moreKids b4x159 (moreKids b4x160 (moreKids b4x161 (moreKids b4x162 (moreKids b4x163 (noKids 4))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x120 : loses 5 s5x120 :=
  certify 4 s5x120 [s4x65, s4x94, s4x121, s4x127, s4x140, s4x142, s4x155, s4x157, s4x164]
    (moreKids b4x65 (moreKids b4x94 (moreKids b4x121 (moreKids b4x127 (moreKids b4x140 (moreKids b4x142 (moreKids b4x155 (moreKids b4x157 (moreKids b4x164 (noKids 4))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x121 : loses 5 s5x121 :=
  certify 4 s5x121 [s4x94, s4x121, s4x128, s4x140, s4x143, s4x155, s4x157, s4x165, s4x166]
    (moreKids b4x94 (moreKids b4x121 (moreKids b4x128 (moreKids b4x140 (moreKids b4x143 (moreKids b4x155 (moreKids b4x157 (moreKids b4x165 (moreKids b4x166 (noKids 4))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x122 : loses 5 s5x122 :=
  certify 4 s5x122 [s4x144, s4x164]
    (moreKids b4x144 (moreKids b4x164 (noKids 4)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x123 : loses 5 s5x123 :=
  certify 4 s5x123 [s4x137, s4x145, s4x162, s4x167]
    (moreKids b4x137 (moreKids b4x145 (moreKids b4x162 (moreKids b4x167 (noKids 4)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x124 : loses 5 s5x124 :=
  certify 4 s5x124 [s4x147, s4x165]
    (moreKids b4x147 (moreKids b4x165 (noKids 4)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x125 : loses 5 s5x125 :=
  certify 4 s5x125 [s4x148, s4x159, s4x168]
    (moreKids b4x148 (moreKids b4x159 (moreKids b4x168 (noKids 4))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x126 : loses 5 s5x126 :=
  certify 4 s5x126 [s4x132, s4x160, s4x168]
    (moreKids b4x132 (moreKids b4x160 (moreKids b4x168 (noKids 4))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x127 : loses 5 s5x127 :=
  certify 4 s5x127 [s4x149, s4x166]
    (moreKids b4x149 (moreKids b4x166 (noKids 4)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x128 : loses 5 s5x128 :=
  certify 4 s5x128 [s4x138, s4x150, s4x162, s4x167]
    (moreKids b4x138 (moreKids b4x150 (moreKids b4x162 (moreKids b4x167 (noKids 4)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x129 : loses 5 s5x129 :=
  certify 4 s5x129 [s4x154, s4x163, s4x169, s4x170, s4x171, s4x172]
    (moreKids b4x154 (moreKids b4x163 (moreKids b4x169 (moreKids b4x170 (moreKids b4x171 (moreKids b4x172 (noKids 4)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x130 : loses 5 s5x130 :=
  certify 4 s5x130 [s4x173]
    (moreKids b4x173 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x131 : loses 5 s5x131 :=
  certify 4 s5x131 [s4x174, s4x175, s4x176]
    (moreKids b4x174 (moreKids b4x175 (moreKids b4x176 (noKids 4))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x132 : loses 5 s5x132 :=
  certify 4 s5x132 [s4x173, s4x174, s4x177, s4x178, s4x179, s4x180, s4x181, s4x182, s4x183, s4x184, s4x185, s4x186, s4x187, s4x188, s4x189, s4x190, s4x191]
    (moreKids b4x173 (moreKids b4x174 (moreKids b4x177 (moreKids b4x178 (moreKids b4x179 (moreKids b4x180 (moreKids b4x181 (moreKids b4x182 (moreKids b4x183 (moreKids b4x184 (moreKids b4x185 (moreKids b4x186 (moreKids b4x187 (moreKids b4x188 (moreKids b4x189 (moreKids b4x190 (moreKids b4x191 (noKids 4))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x133 : loses 5 s5x133 :=
  certify 4 s5x133 [s4x173, s4x174, s4x178, s4x182, s4x186, s4x192, s4x193, s4x194]
    (moreKids b4x173 (moreKids b4x174 (moreKids b4x178 (moreKids b4x182 (moreKids b4x186 (moreKids b4x192 (moreKids b4x193 (moreKids b4x194 (noKids 4)))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x134 : loses 5 s5x134 :=
  certify 4 s5x134 [s4x173, s4x174, s4x178, s4x182, s4x186, s4x195, s4x196, s4x197]
    (moreKids b4x173 (moreKids b4x174 (moreKids b4x178 (moreKids b4x182 (moreKids b4x186 (moreKids b4x195 (moreKids b4x196 (moreKids b4x197 (noKids 4)))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x135 : loses 5 s5x135 :=
  certify 4 s5x135 [s4x198, s4x199]
    (moreKids b4x198 (moreKids b4x199 (noKids 4)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x136 : loses 5 s5x136 :=
  certify 4 s5x136 [s4x192, s4x200]
    (moreKids b4x192 (moreKids b4x200 (noKids 4)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x137 : loses 5 s5x137 :=
  certify 4 s5x137 [s4x190, s4x201, s4x202]
    (moreKids b4x190 (moreKids b4x201 (moreKids b4x202 (noKids 4))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x138 : loses 5 s5x138 :=
  certify 4 s5x138 [s4x182, s4x203]
    (moreKids b4x182 (moreKids b4x203 (noKids 4)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x139 : loses 5 s5x139 :=
  certify 4 s5x139 [s4x186, s4x204]
    (moreKids b4x186 (moreKids b4x204 (noKids 4)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x140 : loses 5 s5x140 :=
  certify 4 s5x140 [s4x105, s4x175, s4x179, s4x193, s4x195, s4x198, s4x204, s4x205, s4x206]
    (moreKids b4x105 (moreKids b4x175 (moreKids b4x179 (moreKids b4x193 (moreKids b4x195 (moreKids b4x198 (moreKids b4x204 (moreKids b4x205 (moreKids b4x206 (noKids 4))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x141 : loses 5 s5x141 :=
  certify 4 s5x141 [s4x105, s4x175, s4x180, s4x198, s4x204, s4x205, s4x207]
    (moreKids b4x105 (moreKids b4x175 (moreKids b4x180 (moreKids b4x198 (moreKids b4x204 (moreKids b4x205 (moreKids b4x207 (noKids 4))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x142 : loses 5 s5x142 :=
  certify 4 s5x142 [s4x105, s4x175, s4x181, s4x198, s4x204, s4x205]
    (moreKids b4x105 (moreKids b4x175 (moreKids b4x181 (moreKids b4x198 (moreKids b4x204 (moreKids b4x205 (noKids 4)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x143 : loses 5 s5x143 :=
  certify 4 s5x143 [s4x106, s4x176, s4x183, s4x194, s4x196, s4x199, s4x200, s4x201, s4x203, s4x208, s4x209, s4x210, s4x211, s4x212, s4x213, s4x214]
    (moreKids b4x106 (moreKids b4x176 (moreKids b4x183 (moreKids b4x194 (moreKids b4x196 (moreKids b4x199 (moreKids b4x200 (moreKids b4x201 (moreKids b4x203 (moreKids b4x208 (moreKids b4x209 (moreKids b4x210 (moreKids b4x211 (moreKids b4x212 (moreKids b4x213 (moreKids b4x214 (noKids 4)))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x144 : loses 5 s5x144 :=
  certify 4 s5x144 [s4x106, s4x176, s4x184, s4x199, s4x203, s4x207, s4x209]
    (moreKids b4x106 (moreKids b4x176 (moreKids b4x184 (moreKids b4x199 (moreKids b4x203 (moreKids b4x207 (moreKids b4x209 (noKids 4))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x145 : loses 5 s5x145 :=
  certify 4 s5x145 [s4x106, s4x176, s4x185, s4x199, s4x203, s4x209, s4x215]
    (moreKids b4x106 (moreKids b4x176 (moreKids b4x185 (moreKids b4x199 (moreKids b4x203 (moreKids b4x209 (moreKids b4x215 (noKids 4))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x146 : loses 5 s5x146 :=
  certify 4 s5x146 [s4x187, s4x210, s4x216]
    (moreKids b4x187 (moreKids b4x210 (moreKids b4x216 (noKids 4))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x147 : loses 5 s5x147 :=
  certify 4 s5x147 [s4x188, s4x206, s4x216]
    (moreKids b4x188 (moreKids b4x206 (moreKids b4x216 (noKids 4))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x148 : loses 5 s5x148 :=
  certify 4 s5x148 [s4x197, s4x211]
    (moreKids b4x197 (moreKids b4x211 (noKids 4)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x149 : loses 5 s5x149 :=
  certify 4 s5x149 [s4x190, s4x202, s4x212]
    (moreKids b4x190 (moreKids b4x202 (moreKids b4x212 (noKids 4))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x150 : loses 5 s5x150 :=
  certify 4 s5x150 [s4x191, s4x215, s4x217, s4x218, s4x219, s4x220]
    (moreKids b4x191 (moreKids b4x215 (moreKids b4x217 (moreKids b4x218 (moreKids b4x219 (moreKids b4x220 (noKids 4)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x151 : loses 5 s5x151 :=
  certify 4 s5x151 [s4x103, s4x119, s4x124, s4x130, s4x131, s4x221, s4x222, s4x223]
    (moreKids b4x103 (moreKids b4x119 (moreKids b4x124 (moreKids b4x130 (moreKids b4x131 (moreKids b4x221 (moreKids b4x222 (moreKids b4x223 (noKids 4)))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x152 : loses 5 s5x152 :=
  certify 4 s5x152 [s4x104, s4x120, s4x125, s4x139, s4x146, s4x224, s4x225, s4x226]
    (moreKids b4x104 (moreKids b4x120 (moreKids b4x125 (moreKids b4x139 (moreKids b4x146 (moreKids b4x224 (moreKids b4x225 (moreKids b4x226 (noKids 4)))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x153 : loses 5 s5x153 :=
  certify 4 s5x153 [s4x0, s4x2, s4x5, s4x7, s4x8, s4x94, s4x121, s4x140, s4x155, s4x157, s4x173, s4x174, s4x178, s4x182, s4x186, s4x221, s4x224, s4x227, s4x228, s4x229, s4x230]
    (moreKids b4x0 (moreKids b4x2 (moreKids b4x5 (moreKids b4x7 (moreKids b4x8 (moreKids b4x94 (moreKids b4x121 (moreKids b4x140 (moreKids b4x155 (moreKids b4x157 (moreKids b4x173 (moreKids b4x174 (moreKids b4x178 (moreKids b4x182 (moreKids b4x186 (moreKids b4x221 (moreKids b4x224 (moreKids b4x227 (moreKids b4x228 (moreKids b4x229 (moreKids b4x230 (noKids 4))))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x154 : loses 5 s5x154 :=
  certify 4 s5x154 [s4x105, s4x175, s4x198, s4x204, s4x205, s4x225, s4x227, s4x231]
    (moreKids b4x105 (moreKids b4x175 (moreKids b4x198 (moreKids b4x204 (moreKids b4x205 (moreKids b4x225 (moreKids b4x227 (moreKids b4x231 (noKids 4)))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x155 : loses 5 s5x155 :=
  certify 4 s5x155 [s4x106, s4x176, s4x199, s4x203, s4x209, s4x222, s4x228, s4x232]
    (moreKids b4x106 (moreKids b4x176 (moreKids b4x199 (moreKids b4x203 (moreKids b4x209 (moreKids b4x222 (moreKids b4x228 (moreKids b4x232 (noKids 4)))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x156 : loses 5 s5x156 :=
  certify 4 s5x156 [s4x226, s4x229, s4x232]
    (moreKids b4x226 (moreKids b4x229 (moreKids b4x232 (noKids 4))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x157 : loses 5 s5x157 :=
  certify 4 s5x157 [s4x223, s4x230, s4x231]
    (moreKids b4x223 (moreKids b4x230 (moreKids b4x231 (noKids 4))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x158 : loses 5 s5x158 :=
  certify 4 s5x158 [s4x16, s4x233]
    (moreKids b4x16 (moreKids b4x233 (noKids 4)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x159 : loses 5 s5x159 :=
  certify 4 s5x159 []
    (noKids 4)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x160 : loses 5 s5x160 :=
  certify 4 s5x160 [s4x234, s4x235]
    (moreKids b4x234 (moreKids b4x235 (noKids 4)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x161 : loses 5 s5x161 :=
  certify 4 s5x161 [s4x236]
    (moreKids b4x236 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x162 : loses 5 s5x162 :=
  certify 4 s5x162 [s4x15, s4x233, s4x234, s4x237]
    (moreKids b4x15 (moreKids b4x233 (moreKids b4x234 (moreKids b4x237 (noKids 4)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x163 : loses 5 s5x163 :=
  certify 4 s5x163 [s4x238]
    (moreKids b4x238 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x164 : loses 5 s5x164 :=
  certify 4 s5x164 [s4x239]
    (moreKids b4x239 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x165 : loses 5 s5x165 :=
  certify 4 s5x165 [s4x240]
    (moreKids b4x240 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x166 : loses 5 s5x166 :=
  certify 4 s5x166 [s4x3, s4x16, s4x69, s4x235, s4x236, s4x237, s4x238, s4x239, s4x240, s4x241, s4x242, s4x243, s4x244, s4x245, s4x246, s4x247]
    (moreKids b4x3 (moreKids b4x16 (moreKids b4x69 (moreKids b4x235 (moreKids b4x236 (moreKids b4x237 (moreKids b4x238 (moreKids b4x239 (moreKids b4x240 (moreKids b4x241 (moreKids b4x242 (moreKids b4x243 (moreKids b4x244 (moreKids b4x245 (moreKids b4x246 (moreKids b4x247 (noKids 4)))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x167 : loses 5 s5x167 :=
  certify 4 s5x167 [s4x3, s4x69, s4x236, s4x238, s4x241, s4x248, s4x249]
    (moreKids b4x3 (moreKids b4x69 (moreKids b4x236 (moreKids b4x238 (moreKids b4x241 (moreKids b4x248 (moreKids b4x249 (noKids 4))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x168 : loses 5 s5x168 :=
  certify 4 s5x168 [s4x3, s4x69, s4x236, s4x238, s4x241, s4x250, s4x251]
    (moreKids b4x3 (moreKids b4x69 (moreKids b4x236 (moreKids b4x238 (moreKids b4x241 (moreKids b4x250 (moreKids b4x251 (noKids 4))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x169 : loses 5 s5x169 :=
  certify 4 s5x169 [s4x248, s4x252]
    (moreKids b4x248 (moreKids b4x252 (noKids 4)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x170 : loses 5 s5x170 :=
  certify 4 s5x170 [s4x243, s4x253]
    (moreKids b4x243 (moreKids b4x253 (noKids 4)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x171 : loses 5 s5x171 :=
  certify 4 s5x171 [s4x249, s4x252]
    (moreKids b4x249 (moreKids b4x252 (noKids 4)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x172 : loses 5 s5x172 :=
  certify 4 s5x172 [s4x250, s4x254]
    (moreKids b4x250 (moreKids b4x254 (noKids 4)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x173 : loses 5 s5x173 :=
  certify 4 s5x173 [s4x243, s4x253]
    (moreKids b4x243 (moreKids b4x253 (noKids 4)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x174 : loses 5 s5x174 :=
  certify 4 s5x174 [s4x251, s4x254]
    (moreKids b4x251 (moreKids b4x254 (noKids 4)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x175 : loses 5 s5x175 :=
  certify 4 s5x175 [s4x245, s4x255, s4x256, s4x257]
    (moreKids b4x245 (moreKids b4x255 (moreKids b4x256 (moreKids b4x257 (noKids 4)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x176 : loses 5 s5x176 :=
  certify 4 s5x176 [s4x246, s4x258, s4x259, s4x260]
    (moreKids b4x246 (moreKids b4x258 (moreKids b4x259 (moreKids b4x260 (noKids 4)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x177 : loses 5 s5x177 :=
  certify 4 s5x177 [s4x247, s4x260]
    (moreKids b4x247 (moreKids b4x260 (noKids 4)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x178 : loses 5 s5x178 :=
  certify 4 s5x178 [s4x261]
    (moreKids b4x261 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x179 : loses 5 s5x179 :=
  certify 4 s5x179 [s4x0, s4x5, s4x7, s4x8, s4x69, s4x173, s4x236, s4x238, s4x241, s4x261, s4x262, s4x263, s4x264, s4x265]
    (moreKids b4x0 (moreKids b4x5 (moreKids b4x7 (moreKids b4x8 (moreKids b4x69 (moreKids b4x173 (moreKids b4x236 (moreKids b4x238 (moreKids b4x241 (moreKids b4x261 (moreKids b4x262 (moreKids b4x263 (moreKids b4x264 (moreKids b4x265 (noKids 4)))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x180 : loses 5 s5x180 :=
  certify 4 s5x180 [s4x262]
    (moreKids b4x262 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x181 : loses 5 s5x181 :=
  certify 4 s5x181 [s4x263]
    (moreKids b4x263 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x182 : loses 5 s5x182 :=
  certify 4 s5x182 [s4x264, s4x266, s4x267]
    (moreKids b4x264 (moreKids b4x266 (moreKids b4x267 (noKids 4))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x183 : loses 5 s5x183 :=
  certify 4 s5x183 [s4x265]
    (moreKids b4x265 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x184 : loses 5 s5x184 :=
  certify 4 s5x184 [s4x3]
    (moreKids b4x3 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x185 : loses 5 s5x185 :=
  certify 4 s5x185 [s4x268]
    (moreKids b4x268 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x186 : loses 5 s5x186 :=
  certify 4 s5x186 [s4x269]
    (moreKids b4x269 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x187 : loses 5 s5x187 :=
  certify 4 s5x187 [s4x270]
    (moreKids b4x270 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x188 : loses 5 s5x188 :=
  certify 4 s5x188 [s4x0, s4x2, s4x5, s4x7, s4x8, s4x268, s4x269, s4x270]
    (moreKids b4x0 (moreKids b4x2 (moreKids b4x5 (moreKids b4x7 (moreKids b4x8 (moreKids b4x268 (moreKids b4x269 (moreKids b4x270 (noKids 4)))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x189 : loses 5 s5x189 :=
  certify 4 s5x189 [s4x271]
    (moreKids b4x271 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x190 : loses 5 s5x190 :=
  certify 4 s5x190 [s4x17, s4x22, s4x122, s4x272]
    (moreKids b4x17 (moreKids b4x22 (moreKids b4x122 (moreKids b4x272 (noKids 4)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x191 : loses 5 s5x191 :=
  certify 4 s5x191 [s4x24, s4x273]
    (moreKids b4x24 (moreKids b4x273 (noKids 4)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x192 : loses 5 s5x192 :=
  certify 4 s5x192 [s4x26, s4x62, s4x107, s4x233, s4x271, s4x273, s4x274, s4x275, s4x276, s4x277, s4x278, s4x279, s4x280, s4x281, s4x282, s4x283]
    (moreKids b4x26 (moreKids b4x62 (moreKids b4x107 (moreKids b4x233 (moreKids b4x271 (moreKids b4x273 (moreKids b4x274 (moreKids b4x275 (moreKids b4x276 (moreKids b4x277 (moreKids b4x278 (moreKids b4x279 (moreKids b4x280 (moreKids b4x281 (moreKids b4x282 (moreKids b4x283 (noKids 4)))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x193 : loses 5 s5x193 :=
  certify 4 s5x193 [s4x18, s4x37, s4x107, s4x123, s4x233, s4x271, s4x272, s4x273, s4x278]
    (moreKids b4x18 (moreKids b4x37 (moreKids b4x107 (moreKids b4x123 (moreKids b4x233 (moreKids b4x271 (moreKids b4x272 (moreKids b4x273 (moreKids b4x278 (noKids 4))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x194 : loses 5 s5x194 :=
  certify 4 s5x194 [s4x38, s4x107, s4x233, s4x271, s4x273, s4x278, s4x284]
    (moreKids b4x38 (moreKids b4x107 (moreKids b4x233 (moreKids b4x271 (moreKids b4x273 (moreKids b4x278 (moreKids b4x284 (noKids 4))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x195 : loses 5 s5x195 :=
  certify 4 s5x195 [s4x40]
    (moreKids b4x40 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x196 : loses 5 s5x196 :=
  certify 4 s5x196 [s4x64, s4x274]
    (moreKids b4x64 (moreKids b4x274 (noKids 4)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x197 : loses 5 s5x197 :=
  certify 4 s5x197 [s4x9, s4x16, s4x24, s4x40, s4x42, s4x275, s4x285, s4x286]
    (moreKids b4x9 (moreKids b4x16 (moreKids b4x24 (moreKids b4x40 (moreKids b4x42 (moreKids b4x275 (moreKids b4x285 (moreKids b4x286 (noKids 4)))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x198 : loses 5 s5x198 :=
  certify 4 s5x198 [s4x67, s4x276]
    (moreKids b4x67 (moreKids b4x276 (noKids 4)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x199 : loses 5 s5x199 :=
  certify 4 s5x199 [s4x47, s4x277, s4x287]
    (moreKids b4x47 (moreKids b4x277 (moreKids b4x287 (noKids 4))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x200 : loses 5 s5x200 :=
  certify 4 s5x200 [s4x279, s4x285]
    (moreKids b4x279 (moreKids b4x285 (noKids 4)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x201 : loses 5 s5x201 :=
  certify 4 s5x201 [s4x44, s4x280, s4x288]
    (moreKids b4x44 (moreKids b4x280 (moreKids b4x288 (noKids 4))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x202 : loses 5 s5x202 :=
  certify 4 s5x202 [s4x45, s4x288]
    (moreKids b4x45 (moreKids b4x288 (noKids 4)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x203 : loses 5 s5x203 :=
  certify 4 s5x203 [s4x281, s4x286]
    (moreKids b4x281 (moreKids b4x286 (noKids 4)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x204 : loses 5 s5x204 :=
  certify 4 s5x204 [s4x47, s4x282, s4x287]
    (moreKids b4x47 (moreKids b4x282 (moreKids b4x287 (noKids 4))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x205 : loses 5 s5x205 :=
  certify 4 s5x205 [s4x48, s4x284, s4x289, s4x290, s4x291, s4x292]
    (moreKids b4x48 (moreKids b4x284 (moreKids b4x289 (moreKids b4x290 (moreKids b4x291 (moreKids b4x292 (noKids 4)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x206 : loses 5 s5x206 :=
  certify 4 s5x206 [s4x28, s4x107, s4x147, s4x233, s4x271, s4x273, s4x278, s4x293, s4x294, s4x295, s4x296]
    (moreKids b4x28 (moreKids b4x107 (moreKids b4x147 (moreKids b4x233 (moreKids b4x271 (moreKids b4x273 (moreKids b4x278 (moreKids b4x293 (moreKids b4x294 (moreKids b4x295 (moreKids b4x296 (noKids 4))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x207 : loses 5 s5x207 :=
  certify 4 s5x207 [s4x0, s4x2, s4x5, s4x7, s4x8, s4x19, s4x165, s4x293, s4x297]
    (moreKids b4x0 (moreKids b4x2 (moreKids b4x5 (moreKids b4x7 (moreKids b4x8 (moreKids b4x19 (moreKids b4x165 (moreKids b4x293 (moreKids b4x297 (noKids 4))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x208 : loses 5 s5x208 :=
  certify 4 s5x208 [s4x50, s4x294]
    (moreKids b4x50 (moreKids b4x294 (noKids 4)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x209 : loses 5 s5x209 :=
  certify 4 s5x209 [s4x51, s4x295]
    (moreKids b4x51 (moreKids b4x295 (noKids 4)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x210 : loses 5 s5x210 :=
  certify 4 s5x210 [s4x296, s4x297]
    (moreKids b4x296 (moreKids b4x297 (noKids 4)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x211 : loses 5 s5x211 :=
  certify 4 s5x211 [s4x124, s4x298]
    (moreKids b4x124 (moreKids b4x298 (noKids 4)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x212 : loses 5 s5x212 :=
  certify 4 s5x212 []
    (noKids 4)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x213 : loses 5 s5x213 :=
  certify 4 s5x213 [s4x20, s4x125, s4x298]
    (moreKids b4x20 (moreKids b4x125 (moreKids b4x298 (noKids 4))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x214 : loses 5 s5x214 :=
  certify 4 s5x214 []
    (noKids 4)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x215 : loses 5 s5x215 :=
  certify 4 s5x215 []
    (noKids 4)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x216 : loses 5 s5x216 :=
  certify 4 s5x216 []
    (noKids 4)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x217 : loses 5 s5x217 :=
  certify 4 s5x217 []
    (noKids 4)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x218 : loses 5 s5x218 :=
  certify 4 s5x218 []
    (noKids 4)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x219 : loses 5 s5x219 :=
  certify 4 s5x219 []
    (noKids 4)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x220 : loses 5 s5x220 :=
  certify 4 s5x220 []
    (noKids 4)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x221 : loses 5 s5x221 :=
  certify 4 s5x221 [s4x198, s4x299]
    (moreKids b4x198 (moreKids b4x299 (noKids 4)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x222 : loses 5 s5x222 :=
  certify 4 s5x222 [s4x199, s4x299]
    (moreKids b4x199 (moreKids b4x299 (noKids 4)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x223 : loses 5 s5x223 :=
  certify 4 s5x223 []
    (noKids 4)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x224 : loses 5 s5x224 :=
  certify 4 s5x224 [s4x300, s4x301, s4x302]
    (moreKids b4x300 (moreKids b4x301 (moreKids b4x302 (noKids 4))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x225 : loses 5 s5x225 :=
  certify 4 s5x225 []
    (noKids 4)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x226 : loses 5 s5x226 :=
  certify 4 s5x226 []
    (noKids 4)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x227 : loses 5 s5x227 :=
  certify 4 s5x227 [s4x0, s4x2, s4x5, s4x7, s4x8, s4x303, s4x304]
    (moreKids b4x0 (moreKids b4x2 (moreKids b4x5 (moreKids b4x7 (moreKids b4x8 (moreKids b4x303 (moreKids b4x304 (noKids 4))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x228 : loses 5 s5x228 :=
  certify 4 s5x228 [s4x3]
    (moreKids b4x3 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x229 : loses 5 s5x229 :=
  certify 4 s5x229 []
    (noKids 4)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x230 : loses 5 s5x230 :=
  certify 4 s5x230 [s4x303, s4x305]
    (moreKids b4x303 (moreKids b4x305 (noKids 4)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x231 : loses 5 s5x231 :=
  certify 4 s5x231 [s4x305]
    (moreKids b4x305 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x232 : loses 5 s5x232 :=
  certify 4 s5x232 [s4x304]
    (moreKids b4x304 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x233 : loses 5 s5x233 :=
  certify 4 s5x233 [s4x306]
    (moreKids b4x306 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x234 : loses 5 s5x234 :=
  certify 4 s5x234 [s4x307]
    (moreKids b4x307 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x235 : loses 5 s5x235 :=
  certify 4 s5x235 [s4x306]
    (moreKids b4x306 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x236 : loses 5 s5x236 :=
  certify 4 s5x236 [s4x308]
    (moreKids b4x308 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x237 : loses 5 s5x237 :=
  certify 4 s5x237 [s4x0, s4x2, s4x5, s4x7, s4x8, s4x306, s4x307, s4x308]
    (moreKids b4x0 (moreKids b4x2 (moreKids b4x5 (moreKids b4x7 (moreKids b4x8 (moreKids b4x306 (moreKids b4x307 (moreKids b4x308 (noKids 4)))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x238 : loses 5 s5x238 :=
  certify 4 s5x238 [s4x130, s4x309, s4x310]
    (moreKids b4x130 (moreKids b4x309 (moreKids b4x310 (noKids 4))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x239 : loses 5 s5x239 :=
  certify 4 s5x239 [s4x63, s4x108, s4x223, s4x226, s4x234, s4x296, s4x298, s4x309, s4x311, s4x312, s4x313, s4x314, s4x315, s4x316, s4x317, s4x318, s4x319]
    (moreKids b4x63 (moreKids b4x108 (moreKids b4x223 (moreKids b4x226 (moreKids b4x234 (moreKids b4x296 (moreKids b4x298 (moreKids b4x309 (moreKids b4x311 (moreKids b4x312 (moreKids b4x313 (moreKids b4x314 (moreKids b4x315 (moreKids b4x316 (moreKids b4x317 (moreKids b4x318 (moreKids b4x319 (noKids 4))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x240 : loses 5 s5x240 :=
  certify 4 s5x240 [s4x21, s4x108, s4x134, s4x234, s4x272, s4x298, s4x309, s4x316, s4x320]
    (moreKids b4x21 (moreKids b4x108 (moreKids b4x134 (moreKids b4x234 (moreKids b4x272 (moreKids b4x298 (moreKids b4x309 (moreKids b4x316 (moreKids b4x320 (noKids 4))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x241 : loses 5 s5x241 :=
  certify 4 s5x241 [s4x108, s4x234, s4x298, s4x309, s4x316, s4x321, s4x322]
    (moreKids b4x108 (moreKids b4x234 (moreKids b4x298 (moreKids b4x309 (moreKids b4x316 (moreKids b4x321 (moreKids b4x322 (noKids 4))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x242 : loses 5 s5x242 :=
  certify 4 s5x242 [s4x131, s4x323]
    (moreKids b4x131 (moreKids b4x323 (noKids 4)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x243 : loses 5 s5x243 :=
  certify 4 s5x243 [s4x311, s4x324]
    (moreKids b4x311 (moreKids b4x324 (noKids 4)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x244 : loses 5 s5x244 :=
  certify 4 s5x244 [s4x22, s4x95, s4x126, s4x135, s4x221, s4x229, s4x235, s4x310, s4x312, s4x320, s4x321, s4x323, s4x325, s4x326, s4x327, s4x328, s4x329, s4x330]
    (moreKids b4x22 (moreKids b4x95 (moreKids b4x126 (moreKids b4x135 (moreKids b4x221 (moreKids b4x229 (moreKids b4x235 (moreKids b4x310 (moreKids b4x312 (moreKids b4x320 (moreKids b4x321 (moreKids b4x323 (moreKids b4x325 (moreKids b4x326 (moreKids b4x327 (moreKids b4x328 (moreKids b4x329 (moreKids b4x330 (noKids 4)))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x245 : loses 5 s5x245 :=
  certify 4 s5x245 [s4x66, s4x95, s4x127, s4x235, s4x310, s4x313, s4x323, s4x324, s4x325]
    (moreKids b4x66 (moreKids b4x95 (moreKids b4x127 (moreKids b4x235 (moreKids b4x310 (moreKids b4x313 (moreKids b4x323 (moreKids b4x324 (moreKids b4x325 (noKids 4))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x246 : loses 5 s5x246 :=
  certify 4 s5x246 [s4x95, s4x128, s4x235, s4x297, s4x310, s4x314, s4x323, s4x325, s4x331]
    (moreKids b4x95 (moreKids b4x128 (moreKids b4x235 (moreKids b4x297 (moreKids b4x310 (moreKids b4x314 (moreKids b4x323 (moreKids b4x325 (moreKids b4x331 (noKids 4))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x247 : loses 5 s5x247 :=
  certify 4 s5x247 [s4x129, s4x315, s4x329, s4x332]
    (moreKids b4x129 (moreKids b4x315 (moreKids b4x329 (moreKids b4x332 (noKids 4)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x248 : loses 5 s5x248 :=
  certify 4 s5x248 [s4x317, s4x331]
    (moreKids b4x317 (moreKids b4x331 (noKids 4)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x249 : loses 5 s5x249 :=
  certify 4 s5x249 [s4x222, s4x223, s4x232, s4x327]
    (moreKids b4x222 (moreKids b4x223 (moreKids b4x232 (moreKids b4x327 (noKids 4)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x250 : loses 5 s5x250 :=
  certify 4 s5x250 [s4x133, s4x318, s4x329, s4x332]
    (moreKids b4x133 (moreKids b4x318 (moreKids b4x329 (moreKids b4x332 (noKids 4)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x251 : loses 5 s5x251 :=
  certify 4 s5x251 [s4x322, s4x330, s4x333, s4x334, s4x335]
    (moreKids b4x322 (moreKids b4x330 (moreKids b4x333 (moreKids b4x334 (moreKids b4x335 (noKids 4))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x252 : loses 5 s5x252 :=
  certify 4 s5x252 [s4x30, s4x108, s4x234, s4x282, s4x298, s4x309, s4x316, s4x336, s4x337, s4x338]
    (moreKids b4x30 (moreKids b4x108 (moreKids b4x234 (moreKids b4x282 (moreKids b4x298 (moreKids b4x309 (moreKids b4x316 (moreKids b4x336 (moreKids b4x337 (moreKids b4x338 (noKids 4)))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x253 : loses 5 s5x253 :=
  certify 4 s5x253 [s4x0, s4x2, s4x5, s4x7, s4x8, s4x47, s4x95, s4x136, s4x235, s4x310, s4x323, s4x325, s4x336, s4x339]
    (moreKids b4x0 (moreKids b4x2 (moreKids b4x5 (moreKids b4x7 (moreKids b4x8 (moreKids b4x47 (moreKids b4x95 (moreKids b4x136 (moreKids b4x235 (moreKids b4x310 (moreKids b4x323 (moreKids b4x325 (moreKids b4x336 (moreKids b4x339 (noKids 4)))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x254 : loses 5 s5x254 :=
  certify 4 s5x254 [s4x137, s4x287, s4x337, s4x339]
    (moreKids b4x137 (moreKids b4x287 (moreKids b4x337 (moreKids b4x339 (noKids 4)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x255 : loses 5 s5x255 :=
  certify 4 s5x255 [s4x52, s4x138, s4x338, s4x339]
    (moreKids b4x52 (moreKids b4x138 (moreKids b4x338 (moreKids b4x339 (noKids 4)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x256 : loses 5 s5x256 :=
  certify 4 s5x256 [s4x23, s4x139, s4x273, s4x340]
    (moreKids b4x23 (moreKids b4x139 (moreKids b4x273 (moreKids b4x340 (noKids 4)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x257 : loses 5 s5x257 :=
  certify 4 s5x257 [s4x341]
    (moreKids b4x341 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x258 : loses 5 s5x258 :=
  certify 4 s5x258 [s4x342]
    (moreKids b4x342 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x259 : loses 5 s5x259 :=
  certify 4 s5x259 [s4x343]
    (moreKids b4x343 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x260 : loses 5 s5x260 :=
  certify 4 s5x260 [s4x3, s4x24, s4x73, s4x140, s4x182, s4x236, s4x340, s4x341, s4x342, s4x344, s4x345, s4x346, s4x347, s4x348, s4x349, s4x350]
    (moreKids b4x3 (moreKids b4x24 (moreKids b4x73 (moreKids b4x140 (moreKids b4x182 (moreKids b4x236 (moreKids b4x340 (moreKids b4x341 (moreKids b4x342 (moreKids b4x344 (moreKids b4x345 (moreKids b4x346 (moreKids b4x347 (moreKids b4x348 (moreKids b4x349 (moreKids b4x350 (noKids 4)))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x261 : loses 5 s5x261 :=
  certify 4 s5x261 [s4x3, s4x73, s4x236, s4x341, s4x343, s4x344, s4x351]
    (moreKids b4x3 (moreKids b4x73 (moreKids b4x236 (moreKids b4x341 (moreKids b4x343 (moreKids b4x344 (moreKids b4x351 (noKids 4))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x262 : loses 5 s5x262 :=
  certify 4 s5x262 [s4x3, s4x73, s4x236, s4x341, s4x344, s4x352, s4x353]
    (moreKids b4x3 (moreKids b4x73 (moreKids b4x236 (moreKids b4x341 (moreKids b4x344 (moreKids b4x352 (moreKids b4x353 (noKids 4))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x263 : loses 5 s5x263 :=
  certify 4 s5x263 [s4x354]
    (moreKids b4x354 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x264 : loses 5 s5x264 :=
  certify 4 s5x264 [s4x351]
    (moreKids b4x351 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x265 : loses 5 s5x265 :=
  certify 4 s5x265 [s4x352]
    (moreKids b4x352 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x266 : loses 5 s5x266 :=
  certify 4 s5x266 [s4x203, s4x346]
    (moreKids b4x203 (moreKids b4x346 (noKids 4)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x267 : loses 5 s5x267 :=
  certify 4 s5x267 [s4x347]
    (moreKids b4x347 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x268 : loses 5 s5x268 :=
  certify 4 s5x268 [s4x355]
    (moreKids b4x355 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x269 : loses 5 s5x269 :=
  certify 4 s5x269 [s4x353]
    (moreKids b4x353 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x270 : loses 5 s5x270 :=
  certify 4 s5x270 [s4x350]
    (moreKids b4x350 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x271 : loses 5 s5x271 :=
  certify 4 s5x271 [s4x0, s4x2, s4x7, s4x8, s4x73, s4x236, s4x341, s4x344, s4x356, s4x357]
    (moreKids b4x0 (moreKids b4x2 (moreKids b4x7 (moreKids b4x8 (moreKids b4x73 (moreKids b4x236 (moreKids b4x341 (moreKids b4x344 (moreKids b4x356 (moreKids b4x357 (noKids 4)))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x272 : loses 5 s5x272 :=
  certify 4 s5x272 [s4x356]
    (moreKids b4x356 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x273 : loses 5 s5x273 :=
  certify 4 s5x273 [s4x358]
    (moreKids b4x358 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x274 : loses 5 s5x274 :=
  certify 4 s5x274 [s4x356]
    (moreKids b4x356 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x275 : loses 5 s5x275 :=
  certify 4 s5x275 [s4x359]
    (moreKids b4x359 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x276 : loses 5 s5x276 :=
  certify 4 s5x276 [s4x360]
    (moreKids b4x360 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x277 : loses 5 s5x277 :=
  certify 4 s5x277 [s4x361]
    (moreKids b4x361 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x278 : loses 5 s5x278 :=
  certify 4 s5x278 [s4x360]
    (moreKids b4x360 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x279 : loses 5 s5x279 :=
  certify 4 s5x279 [s4x362]
    (moreKids b4x362 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x280 : loses 5 s5x280 :=
  certify 4 s5x280 [s4x0, s4x2, s4x5, s4x7, s4x8, s4x360, s4x361, s4x362]
    (moreKids b4x0 (moreKids b4x2 (moreKids b4x5 (moreKids b4x7 (moreKids b4x8 (moreKids b4x360 (moreKids b4x361 (moreKids b4x362 (noKids 4)))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x281 : loses 5 s5x281 :=
  certify 4 s5x281 [s4x31, s4x146, s4x278, s4x316, s4x363]
    (moreKids b4x31 (moreKids b4x146 (moreKids b4x278 (moreKids b4x316 (moreKids b4x363 (noKids 4))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x282 : loses 5 s5x282 :=
  certify 4 s5x282 [s4x58, s4x61, s4x274, s4x311, s4x364]
    (moreKids b4x58 (moreKids b4x61 (moreKids b4x274 (moreKids b4x311 (moreKids b4x364 (noKids 4))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x283 : loses 5 s5x283 :=
  certify 4 s5x283 [s4x26, s4x37, s4x96, s4x141, s4x152, s4x224, s4x230, s4x237, s4x312, s4x320, s4x336, s4x340, s4x363, s4x365, s4x366, s4x367, s4x368, s4x369, s4x370, s4x371]
    (moreKids b4x26 (moreKids b4x37 (moreKids b4x96 (moreKids b4x141 (moreKids b4x152 (moreKids b4x224 (moreKids b4x230 (moreKids b4x237 (moreKids b4x312 (moreKids b4x320 (moreKids b4x336 (moreKids b4x340 (moreKids b4x363 (moreKids b4x365 (moreKids b4x366 (moreKids b4x367 (moreKids b4x368 (moreKids b4x369 (moreKids b4x370 (moreKids b4x371 (noKids 4)))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x284 : loses 5 s5x284 :=
  certify 4 s5x284 [s4x59, s4x62, s4x96, s4x142, s4x237, s4x313, s4x340, s4x363, s4x364, s4x366, s4x372]
    (moreKids b4x59 (moreKids b4x62 (moreKids b4x96 (moreKids b4x142 (moreKids b4x237 (moreKids b4x313 (moreKids b4x340 (moreKids b4x363 (moreKids b4x364 (moreKids b4x366 (moreKids b4x372 (noKids 4))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x285 : loses 5 s5x285 :=
  certify 4 s5x285 [s4x28, s4x96, s4x143, s4x237, s4x293, s4x314, s4x340, s4x363, s4x366, s4x373, s4x374]
    (moreKids b4x28 (moreKids b4x96 (moreKids b4x143 (moreKids b4x237 (moreKids b4x293 (moreKids b4x314 (moreKids b4x340 (moreKids b4x363 (moreKids b4x366 (moreKids b4x373 (moreKids b4x374 (noKids 4))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x286 : loses 5 s5x286 :=
  certify 4 s5x286 [s4x60, s4x63, s4x144, s4x276, s4x372]
    (moreKids b4x60 (moreKids b4x63 (moreKids b4x144 (moreKids b4x276 (moreKids b4x372 (noKids 4))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x287 : loses 5 s5x287 :=
  certify 4 s5x287 [s4x30, s4x145, s4x277, s4x337, s4x370, s4x375]
    (moreKids b4x30 (moreKids b4x145 (moreKids b4x277 (moreKids b4x337 (moreKids b4x370 (moreKids b4x375 (noKids 4)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x288 : loses 5 s5x288 :=
  certify 4 s5x288 [s4x32, s4x147, s4x294, s4x317, s4x373]
    (moreKids b4x32 (moreKids b4x147 (moreKids b4x294 (moreKids b4x317 (moreKids b4x373 (noKids 4))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x289 : loses 5 s5x289 :=
  certify 4 s5x289 [s4x33, s4x225, s4x226, s4x231, s4x280, s4x368]
    (moreKids b4x33 (moreKids b4x225 (moreKids b4x226 (moreKids b4x231 (moreKids b4x280 (moreKids b4x368 (noKids 4)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x290 : loses 5 s5x290 :=
  certify 4 s5x290 [s4x34, s4x149, s4x295, s4x296, s4x374]
    (moreKids b4x34 (moreKids b4x149 (moreKids b4x295 (moreKids b4x296 (moreKids b4x374 (noKids 4))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x291 : loses 5 s5x291 :=
  certify 4 s5x291 [s4x35, s4x150, s4x282, s4x338, s4x370, s4x375]
    (moreKids b4x35 (moreKids b4x150 (moreKids b4x282 (moreKids b4x338 (moreKids b4x370 (moreKids b4x375 (noKids 4)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x292 : loses 5 s5x292 :=
  certify 4 s5x292 [s4x36, s4x151, s4x283, s4x319, s4x371, s4x376, s4x377, s4x378]
    (moreKids b4x36 (moreKids b4x151 (moreKids b4x283 (moreKids b4x319 (moreKids b4x371 (moreKids b4x376 (moreKids b4x377 (moreKids b4x378 (noKids 4)))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x293 : loses 5 s5x293 :=
  certify 4 s5x293 [s4x0, s4x2, s4x5, s4x7, s4x8, s4x38, s4x96, s4x153, s4x237, s4x321, s4x340, s4x363, s4x366, s4x379, s4x380]
    (moreKids b4x0 (moreKids b4x2 (moreKids b4x5 (moreKids b4x7 (moreKids b4x8 (moreKids b4x38 (moreKids b4x96 (moreKids b4x153 (moreKids b4x237 (moreKids b4x321 (moreKids b4x340 (moreKids b4x363 (moreKids b4x366 (moreKids b4x379 (moreKids b4x380 (noKids 4))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x294 : loses 5 s5x294 :=
  certify 4 s5x294 [s4x39, s4x154, s4x284, s4x319, s4x379, s4x381, s4x382, s4x383]
    (moreKids b4x39 (moreKids b4x154 (moreKids b4x284 (moreKids b4x319 (moreKids b4x379 (moreKids b4x381 (moreKids b4x382 (moreKids b4x383 (noKids 4)))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x295 : loses 5 s5x295 :=
  certify 4 s5x295 [s4x322, s4x380, s4x384, s4x385, s4x386]
    (moreKids b4x322 (moreKids b4x380 (moreKids b4x384 (moreKids b4x385 (moreKids b4x386 (noKids 4))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x296 : loses 5 s5x296 :=
  certify 4 s5x296 [s4x387]
    (moreKids b4x387 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x297 : loses 5 s5x297 :=
  certify 4 s5x297 [s4x388]
    (moreKids b4x388 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x298 : loses 5 s5x298 :=
  certify 4 s5x298 [s4x3, s4x40, s4x75, s4x155, s4x186, s4x238, s4x323, s4x341, s4x387, s4x389, s4x390, s4x391, s4x392, s4x393, s4x394, s4x395]
    (moreKids b4x3 (moreKids b4x40 (moreKids b4x75 (moreKids b4x155 (moreKids b4x186 (moreKids b4x238 (moreKids b4x323 (moreKids b4x341 (moreKids b4x387 (moreKids b4x389 (moreKids b4x390 (moreKids b4x391 (moreKids b4x392 (moreKids b4x393 (moreKids b4x394 (moreKids b4x395 (noKids 4)))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x299 : loses 5 s5x299 :=
  certify 4 s5x299 [s4x3, s4x75, s4x238, s4x341, s4x388, s4x389, s4x396]
    (moreKids b4x3 (moreKids b4x75 (moreKids b4x238 (moreKids b4x341 (moreKids b4x388 (moreKids b4x389 (moreKids b4x396 (noKids 4))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x300 : loses 5 s5x300 :=
  certify 4 s5x300 [s4x3, s4x75, s4x238, s4x341, s4x389, s4x397, s4x398]
    (moreKids b4x3 (moreKids b4x75 (moreKids b4x238 (moreKids b4x341 (moreKids b4x389 (moreKids b4x397 (moreKids b4x398 (noKids 4))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x301 : loses 5 s5x301 :=
  certify 4 s5x301 [s4x396]
    (moreKids b4x396 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x302 : loses 5 s5x302 :=
  certify 4 s5x302 [s4x394, s4x399]
    (moreKids b4x394 (moreKids b4x399 (noKids 4)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x303 : loses 5 s5x303 :=
  certify 4 s5x303 [s4x397]
    (moreKids b4x397 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x304 : loses 5 s5x304 :=
  certify 4 s5x304 [s4x204, s4x391]
    (moreKids b4x204 (moreKids b4x391 (noKids 4)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x305 : loses 5 s5x305 :=
  certify 4 s5x305 [s4x392]
    (moreKids b4x392 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x306 : loses 5 s5x306 :=
  certify 4 s5x306 [s4x398]
    (moreKids b4x398 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x307 : loses 5 s5x307 :=
  certify 4 s5x307 [s4x394, s4x399]
    (moreKids b4x394 (moreKids b4x399 (noKids 4)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x308 : loses 5 s5x308 :=
  certify 4 s5x308 [s4x395]
    (moreKids b4x395 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x309 : loses 5 s5x309 :=
  certify 4 s5x309 [s4x0, s4x2, s4x5, s4x8, s4x75, s4x238, s4x341, s4x389, s4x400, s4x401]
    (moreKids b4x0 (moreKids b4x2 (moreKids b4x5 (moreKids b4x8 (moreKids b4x75 (moreKids b4x238 (moreKids b4x341 (moreKids b4x389 (moreKids b4x400 (moreKids b4x401 (noKids 4)))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x310 : loses 5 s5x310 :=
  certify 4 s5x310 [s4x400]
    (moreKids b4x400 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x311 : loses 5 s5x311 :=
  certify 4 s5x311 [s4x401, s4x402, s4x403, s4x404, s4x405]
    (moreKids b4x401 (moreKids b4x402 (moreKids b4x403 (moreKids b4x404 (moreKids b4x405 (noKids 4))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x312 : loses 5 s5x312 :=
  certify 4 s5x312 [s4x406, s4x407]
    (moreKids b4x406 (moreKids b4x407 (noKids 4)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x313 : loses 5 s5x313 :=
  certify 4 s5x313 [s4x3, s4x408]
    (moreKids b4x3 (moreKids b4x408 (noKids 4)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x314 : loses 5 s5x314 :=
  certify 4 s5x314 [s4x409]
    (moreKids b4x409 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x315 : loses 5 s5x315 :=
  certify 4 s5x315 [s4x410, s4x411]
    (moreKids b4x410 (moreKids b4x411 (noKids 4)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x316 : loses 5 s5x316 :=
  certify 4 s5x316 [s4x0, s4x2, s4x5, s4x7, s4x8, s4x406, s4x409, s4x410]
    (moreKids b4x0 (moreKids b4x2 (moreKids b4x5 (moreKids b4x7 (moreKids b4x8 (moreKids b4x406 (moreKids b4x409 (moreKids b4x410 (noKids 4)))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x317 : loses 5 s5x317 :=
  certify 4 s5x317 [s4x407, s4x408, s4x411]
    (moreKids b4x407 (moreKids b4x408 (moreKids b4x411 (noKids 4))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x318 : loses 5 s5x318 :=
  certify 4 s5x318 [s4x412]
    (moreKids b4x412 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x319 : loses 5 s5x319 :=
  certify 4 s5x319 [s4x64, s4x65, s4x68, s4x324, s4x343, s4x364, s4x388, s4x412, s4x413, s4x414, s4x415, s4x416, s4x417]
    (moreKids b4x64 (moreKids b4x65 (moreKids b4x68 (moreKids b4x324 (moreKids b4x343 (moreKids b4x364 (moreKids b4x388 (moreKids b4x412 (moreKids b4x413 (moreKids b4x414 (moreKids b4x415 (moreKids b4x416 (moreKids b4x417 (noKids 4))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x320 : loses 5 s5x320 :=
  certify 4 s5x320 [s4x68, s4x343, s4x388, s4x412, s4x413, s4x418]
    (moreKids b4x68 (moreKids b4x343 (moreKids b4x388 (moreKids b4x412 (moreKids b4x413 (moreKids b4x418 (noKids 4)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x321 : loses 5 s5x321 :=
  certify 4 s5x321 [s4x68, s4x343, s4x388, s4x412, s4x413, s4x414, s4x419]
    (moreKids b4x68 (moreKids b4x343 (moreKids b4x388 (moreKids b4x412 (moreKids b4x413 (moreKids b4x414 (moreKids b4x419 (noKids 4))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x322 : loses 5 s5x322 :=
  certify 4 s5x322 [s4x418]
    (moreKids b4x418 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x323 : loses 5 s5x323 :=
  certify 4 s5x323 []
    (noKids 4)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x324 : loses 5 s5x324 :=
  certify 4 s5x324 [s4x414]
    (moreKids b4x414 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x325 : loses 5 s5x325 :=
  certify 4 s5x325 [s4x415]
    (moreKids b4x415 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x326 : loses 5 s5x326 :=
  certify 4 s5x326 [s4x419]
    (moreKids b4x419 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x327 : loses 5 s5x327 :=
  certify 4 s5x327 []
    (noKids 4)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x328 : loses 5 s5x328 :=
  certify 4 s5x328 [s4x417, s4x420, s4x421, s4x422, s4x423]
    (moreKids b4x417 (moreKids b4x420 (moreKids b4x421 (moreKids b4x422 (moreKids b4x423 (noKids 4))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x329 : loses 5 s5x329 :=
  certify 4 s5x329 [s4x0, s4x2, s4x5, s4x7, s4x8, s4x68, s4x343, s4x388, s4x412, s4x413, s4x424, s4x425]
    (moreKids b4x0 (moreKids b4x2 (moreKids b4x5 (moreKids b4x7 (moreKids b4x8 (moreKids b4x68 (moreKids b4x343 (moreKids b4x388 (moreKids b4x412 (moreKids b4x413 (moreKids b4x424 (moreKids b4x425 (noKids 4)))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x330 : loses 5 s5x330 :=
  certify 4 s5x330 [s4x424]
    (moreKids b4x424 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x331 : loses 5 s5x331 :=
  certify 4 s5x331 [s4x425]
    (moreKids b4x425 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x332 : loses 5 s5x332 :=
  certify 4 s5x332 []
    (noKids 4)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x333 : loses 5 s5x333 :=
  certify 4 s5x333 [s4x426]
    (moreKids b4x426 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x334 : loses 5 s5x334 :=
  certify 4 s5x334 [s4x427]
    (moreKids b4x427 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x335 : loses 5 s5x335 :=
  certify 4 s5x335 []
    (noKids 4)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x336 : loses 5 s5x336 :=
  certify 4 s5x336 [s4x0, s4x2, s4x5, s4x7, s4x8, s4x426, s4x427]
    (moreKids b4x0 (moreKids b4x2 (moreKids b4x5 (moreKids b4x7 (moreKids b4x8 (moreKids b4x426 (moreKids b4x427 (noKids 4))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x337 : loses 5 s5x337 :=
  certify 4 s5x337 [s4x0, s4x2, s4x5, s4x7, s4x8, s4x156, s4x428, s4x429, s4x430]
    (moreKids b4x0 (moreKids b4x2 (moreKids b4x5 (moreKids b4x7 (moreKids b4x8 (moreKids b4x156 (moreKids b4x428 (moreKids b4x429 (moreKids b4x430 (noKids 4))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x338 : loses 5 s5x338 :=
  certify 4 s5x338 [s4x0, s4x2, s4x5, s4x7, s4x8, s4x9, s4x16, s4x24, s4x40, s4x42, s4x158, s4x328, s4x365, s4x431, s4x432]
    (moreKids b4x0 (moreKids b4x2 (moreKids b4x5 (moreKids b4x7 (moreKids b4x8 (moreKids b4x9 (moreKids b4x16 (moreKids b4x24 (moreKids b4x40 (moreKids b4x42 (moreKids b4x158 (moreKids b4x328 (moreKids b4x365 (moreKids b4x431 (moreKids b4x432 (noKids 4))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x339 : loses 5 s5x339 :=
  certify 4 s5x339 [s4x3, s4x71, s4x157, s4x178, s4x241, s4x325, s4x344, s4x366, s4x389, s4x433, s4x434, s4x435, s4x436, s4x437, s4x438, s4x439]
    (moreKids b4x3 (moreKids b4x71 (moreKids b4x157 (moreKids b4x178 (moreKids b4x241 (moreKids b4x325 (moreKids b4x344 (moreKids b4x366 (moreKids b4x389 (moreKids b4x433 (moreKids b4x434 (moreKids b4x435 (moreKids b4x436 (moreKids b4x437 (moreKids b4x438 (moreKids b4x439 (noKids 4)))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x340 : loses 5 s5x340 :=
  certify 4 s5x340 [s4x0, s4x2, s4x5, s4x7, s4x71, s4x241, s4x344, s4x389, s4x440, s4x441, s4x442, s4x443]
    (moreKids b4x0 (moreKids b4x2 (moreKids b4x5 (moreKids b4x7 (moreKids b4x71 (moreKids b4x241 (moreKids b4x344 (moreKids b4x389 (moreKids b4x440 (moreKids b4x441 (moreKids b4x442 (moreKids b4x443 (noKids 4)))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x341 : loses 5 s5x341 :=
  certify 4 s5x341 [s4x0, s4x2, s4x5, s4x7, s4x8, s4x177, s4x444, s4x445, s4x446, s4x447]
    (moreKids b4x0 (moreKids b4x2 (moreKids b4x5 (moreKids b4x7 (moreKids b4x8 (moreKids b4x177 (moreKids b4x444 (moreKids b4x445 (moreKids b4x446 (moreKids b4x447 (noKids 4)))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x342 : loses 5 s5x342 :=
  certify 4 s5x342 [s4x70, s4x158, s4x326, s4x345, s4x367, s4x390, s4x431, s4x440, s4x448, s4x449, s4x450, s4x451, s4x452]
    (moreKids b4x70 (moreKids b4x158 (moreKids b4x326 (moreKids b4x345 (moreKids b4x367 (moreKids b4x390 (moreKids b4x431 (moreKids b4x440 (moreKids b4x448 (moreKids b4x449 (moreKids b4x450 (moreKids b4x451 (moreKids b4x452 (noKids 4))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x343 : loses 5 s5x343 :=
  certify 4 s5x343 [s4x0, s4x2, s4x5, s4x7, s4x8, s4x70, s4x345, s4x390, s4x440, s4x448, s4x453, s4x454]
    (moreKids b4x0 (moreKids b4x2 (moreKids b4x5 (moreKids b4x7 (moreKids b4x8 (moreKids b4x70 (moreKids b4x345 (moreKids b4x390 (moreKids b4x440 (moreKids b4x448 (moreKids b4x453 (moreKids b4x454 (noKids 4)))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x344 : loses 5 s5x344 :=
  certify 4 s5x344 [s4x0, s4x2, s4x5, s4x7, s4x8, s4x455, s4x456, s4x457, s4x458]
    (moreKids b4x0 (moreKids b4x2 (moreKids b4x5 (moreKids b4x7 (moreKids b4x8 (moreKids b4x455 (moreKids b4x456 (moreKids b4x457 (moreKids b4x458 (noKids 4))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x345 : loses 5 s5x345 :=
  certify 4 s5x345 [s4x44, s4x72, s4x179, s4x180, s4x227, s4x229, s4x262, s4x368, s4x391, s4x434, s4x453, s4x454, s4x459, s4x460, s4x461, s4x462, s4x463]
    (moreKids b4x44 (moreKids b4x72 (moreKids b4x179 (moreKids b4x180 (moreKids b4x227 (moreKids b4x229 (moreKids b4x262 (moreKids b4x368 (moreKids b4x391 (moreKids b4x434 (moreKids b4x453 (moreKids b4x454 (moreKids b4x459 (moreKids b4x460 (moreKids b4x461 (moreKids b4x462 (moreKids b4x463 (noKids 4))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x346 : loses 5 s5x346 :=
  certify 4 s5x346 [s4x0, s4x2, s4x5, s4x7, s4x8, s4x72, s4x181, s4x262, s4x391, s4x434, s4x459, s4x464]
    (moreKids b4x0 (moreKids b4x2 (moreKids b4x5 (moreKids b4x7 (moreKids b4x8 (moreKids b4x72 (moreKids b4x181 (moreKids b4x262 (moreKids b4x391 (moreKids b4x434 (moreKids b4x459 (moreKids b4x464 (noKids 4)))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x347 : loses 5 s5x347 :=
  certify 4 s5x347 [s4x0, s4x2, s4x5, s4x7, s4x8, s4x465, s4x466, s4x467]
    (moreKids b4x0 (moreKids b4x2 (moreKids b4x5 (moreKids b4x7 (moreKids b4x8 (moreKids b4x465 (moreKids b4x466 (moreKids b4x467 (noKids 4)))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x348 : loses 5 s5x348 :=
  certify 4 s5x348 [s4x45, s4x74, s4x183, s4x184, s4x228, s4x230, s4x263, s4x327, s4x346, s4x435, s4x460, s4x461, s4x464, s4x468, s4x469, s4x470, s4x471, s4x472]
    (moreKids b4x45 (moreKids b4x74 (moreKids b4x183 (moreKids b4x184 (moreKids b4x228 (moreKids b4x230 (moreKids b4x263 (moreKids b4x327 (moreKids b4x346 (moreKids b4x435 (moreKids b4x460 (moreKids b4x461 (moreKids b4x464 (moreKids b4x468 (moreKids b4x469 (moreKids b4x470 (moreKids b4x471 (moreKids b4x472 (noKids 4)))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x349 : loses 5 s5x349 :=
  certify 4 s5x349 [s4x0, s4x2, s4x5, s4x7, s4x8, s4x74, s4x185, s4x263, s4x346, s4x435, s4x462, s4x468, s4x473, s4x474, s4x475]
    (moreKids b4x0 (moreKids b4x2 (moreKids b4x5 (moreKids b4x7 (moreKids b4x8 (moreKids b4x74 (moreKids b4x185 (moreKids b4x263 (moreKids b4x346 (moreKids b4x435 (moreKids b4x462 (moreKids b4x468 (moreKids b4x473 (moreKids b4x474 (moreKids b4x475 (noKids 4))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x350 : loses 5 s5x350 :=
  certify 4 s5x350 [s4x0, s4x2, s4x5, s4x7, s4x8, s4x476, s4x477, s4x478]
    (moreKids b4x0 (moreKids b4x2 (moreKids b4x5 (moreKids b4x7 (moreKids b4x8 (moreKids b4x476 (moreKids b4x477 (moreKids b4x478 (noKids 4)))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x351 : loses 5 s5x351 :=
  certify 4 s5x351 [s4x78, s4x161, s4x189, s4x242, s4x328, s4x369, s4x393, s4x432, s4x442, s4x447, s4x449, s4x454, s4x469, s4x479, s4x480, s4x481, s4x482, s4x483]
    (moreKids b4x78 (moreKids b4x161 (moreKids b4x189 (moreKids b4x242 (moreKids b4x328 (moreKids b4x369 (moreKids b4x393 (moreKids b4x432 (moreKids b4x442 (moreKids b4x447 (moreKids b4x449 (moreKids b4x454 (moreKids b4x469 (moreKids b4x479 (moreKids b4x480 (moreKids b4x481 (moreKids b4x482 (moreKids b4x483 (noKids 4)))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x352 : loses 5 s5x352 :=
  certify 4 s5x352 [s4x47, s4x79, s4x162, s4x190, s4x243, s4x339, s4x356, s4x370, s4x394, s4x458, s4x470, s4x484, s4x485, s4x486]
    (moreKids b4x47 (moreKids b4x79 (moreKids b4x162 (moreKids b4x190 (moreKids b4x243 (moreKids b4x339 (moreKids b4x356 (moreKids b4x370 (moreKids b4x394 (moreKids b4x458 (moreKids b4x470 (moreKids b4x484 (moreKids b4x485 (moreKids b4x486 (noKids 4)))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x353 : loses 5 s5x353 :=
  certify 4 s5x353 [s4x0, s4x2, s4x5, s4x7, s4x8, s4x78, s4x79, s4x242, s4x243, s4x356, s4x393, s4x394, s4x442, s4x479, s4x484, s4x487]
    (moreKids b4x0 (moreKids b4x2 (moreKids b4x5 (moreKids b4x7 (moreKids b4x8 (moreKids b4x78 (moreKids b4x79 (moreKids b4x242 (moreKids b4x243 (moreKids b4x356 (moreKids b4x393 (moreKids b4x394 (moreKids b4x442 (moreKids b4x479 (moreKids b4x484 (moreKids b4x487 (noKids 4)))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x354 : loses 5 s5x354 :=
  certify 4 s5x354 [s4x0, s4x2, s4x5, s4x7, s4x8, s4x488, s4x489, s4x490, s4x491]
    (moreKids b4x0 (moreKids b4x2 (moreKids b4x5 (moreKids b4x7 (moreKids b4x8 (moreKids b4x488 (moreKids b4x489 (moreKids b4x490 (moreKids b4x491 (noKids 4))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x355 : loses 5 s5x355 :=
  certify 4 s5x355 [s4x0, s4x2, s4x5, s4x7, s4x8, s4x450, s4x480, s4x492]
    (moreKids b4x0 (moreKids b4x2 (moreKids b4x5 (moreKids b4x7 (moreKids b4x8 (moreKids b4x450 (moreKids b4x480 (moreKids b4x492 (noKids 4)))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x356 : loses 5 s5x356 :=
  certify 4 s5x356 [s4x48, s4x81, s4x163, s4x191, s4x245, s4x379, s4x401, s4x437, s4x452, s4x474, s4x491, s4x493, s4x494, s4x495, s4x496, s4x497, s4x498, s4x499, s4x500, s4x501, s4x502]
    (moreKids b4x48 (moreKids b4x81 (moreKids b4x163 (moreKids b4x191 (moreKids b4x245 (moreKids b4x379 (moreKids b4x401 (moreKids b4x437 (moreKids b4x452 (moreKids b4x474 (moreKids b4x491 (moreKids b4x493 (moreKids b4x494 (moreKids b4x495 (moreKids b4x496 (moreKids b4x497 (moreKids b4x498 (moreKids b4x499 (moreKids b4x500 (moreKids b4x501 (moreKids b4x502 (noKids 4))))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x357 : loses 5 s5x357 :=
  certify 4 s5x357 [s4x0, s4x2, s4x5, s4x7, s4x8, s4x81, s4x245, s4x401, s4x437, s4x496, s4x503, s4x504, s4x505]
    (moreKids b4x0 (moreKids b4x2 (moreKids b4x5 (moreKids b4x7 (moreKids b4x8 (moreKids b4x81 (moreKids b4x245 (moreKids b4x401 (moreKids b4x437 (moreKids b4x496 (moreKids b4x503 (moreKids b4x504 (moreKids b4x505 (noKids 4))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x358 : loses 5 s5x358 :=
  certify 4 s5x358 [s4x0, s4x2, s4x5, s4x7, s4x8, s4x485, s4x506]
    (moreKids b4x0 (moreKids b4x2 (moreKids b4x5 (moreKids b4x7 (moreKids b4x8 (moreKids b4x485 (moreKids b4x506 (noKids 4))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x359 : loses 5 s5x359 :=
  certify 4 s5x359 [s4x3, s4x71, s4x241, s4x344, s4x389, s4x413, s4x507]
    (moreKids b4x3 (moreKids b4x71 (moreKids b4x241 (moreKids b4x344 (moreKids b4x389 (moreKids b4x413 (moreKids b4x507 (noKids 4))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x360 : loses 5 s5x360 :=
  certify 4 s5x360 [s4x0, s4x2, s4x5, s4x7, s4x8, s4x508, s4x509, s4x510]
    (moreKids b4x0 (moreKids b4x2 (moreKids b4x5 (moreKids b4x7 (moreKids b4x8 (moreKids b4x508 (moreKids b4x509 (moreKids b4x510 (noKids 4)))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x361 : loses 5 s5x361 :=
  certify 4 s5x361 [s4x66, s4x67, s4x84, s4x164, s4x192, s4x248, s4x372, s4x396, s4x425, s4x507, s4x511, s4x512, s4x513, s4x514, s4x515]
    (moreKids b4x66 (moreKids b4x67 (moreKids b4x84 (moreKids b4x164 (moreKids b4x192 (moreKids b4x248 (moreKids b4x372 (moreKids b4x396 (moreKids b4x425 (moreKids b4x507 (moreKids b4x511 (moreKids b4x512 (moreKids b4x513 (moreKids b4x514 (moreKids b4x515 (noKids 4))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x362 : loses 5 s5x362 :=
  certify 4 s5x362 [s4x84, s4x248, s4x396, s4x418, s4x507, s4x511]
    (moreKids b4x84 (moreKids b4x248 (moreKids b4x396 (moreKids b4x418 (moreKids b4x507 (moreKids b4x511 (noKids 4)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x363 : loses 5 s5x363 :=
  certify 4 s5x363 [s4x0, s4x2, s4x5, s4x7, s4x8, s4x84, s4x248, s4x396, s4x507, s4x511, s4x516]
    (moreKids b4x0 (moreKids b4x2 (moreKids b4x5 (moreKids b4x7 (moreKids b4x8 (moreKids b4x84 (moreKids b4x248 (moreKids b4x396 (moreKids b4x507 (moreKids b4x511 (moreKids b4x516 (noKids 4))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x364 : loses 5 s5x364 :=
  certify 4 s5x364 [s4x0, s4x2, s4x5, s4x7, s4x8, s4x517, s4x518, s4x519]
    (moreKids b4x0 (moreKids b4x2 (moreKids b4x5 (moreKids b4x7 (moreKids b4x8 (moreKids b4x517 (moreKids b4x518 (moreKids b4x519 (noKids 4)))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x365 : loses 5 s5x365 :=
  certify 4 s5x365 [s4x0, s4x2, s4x5, s4x7, s4x8, s4x520]
    (moreKids b4x0 (moreKids b4x2 (moreKids b4x5 (moreKids b4x7 (moreKids b4x8 (moreKids b4x520 (noKids 4)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x366 : loses 5 s5x366 :=
  certify 4 s5x366 [s4x70, s4x345, s4x390, s4x440, s4x448, s4x512]
    (moreKids b4x70 (moreKids b4x345 (moreKids b4x390 (moreKids b4x440 (moreKids b4x448 (moreKids b4x512 (noKids 4)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x367 : loses 5 s5x367 :=
  certify 4 s5x367 [s4x72, s4x193, s4x262, s4x391, s4x424, s4x425, s4x434, s4x459, s4x521]
    (moreKids b4x72 (moreKids b4x193 (moreKids b4x262 (moreKids b4x391 (moreKids b4x424 (moreKids b4x425 (moreKids b4x434 (moreKids b4x459 (moreKids b4x521 (noKids 4))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x368 : loses 5 s5x368 :=
  certify 4 s5x368 [s4x74, s4x194, s4x263, s4x346, s4x435, s4x468, s4x513, s4x521]
    (moreKids b4x74 (moreKids b4x194 (moreKids b4x263 (moreKids b4x346 (moreKids b4x435 (moreKids b4x468 (moreKids b4x513 (moreKids b4x521 (noKids 4)))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x369 : loses 5 s5x369 :=
  certify 4 s5x369 [s4x78, s4x242, s4x393, s4x416, s4x442, s4x479, s4x522]
    (moreKids b4x78 (moreKids b4x242 (moreKids b4x393 (moreKids b4x416 (moreKids b4x442 (moreKids b4x479 (moreKids b4x522 (noKids 4))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x370 : loses 5 s5x370 :=
  certify 4 s5x370 [s4x79, s4x243, s4x356, s4x394, s4x484]
    (moreKids b4x79 (moreKids b4x243 (moreKids b4x356 (moreKids b4x394 (moreKids b4x484 (noKids 4))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x371 : loses 5 s5x371 :=
  certify 4 s5x371 [s4x81, s4x245, s4x401, s4x417, s4x437, s4x496, s4x523, s4x524, s4x525, s4x526]
    (moreKids b4x81 (moreKids b4x245 (moreKids b4x401 (moreKids b4x417 (moreKids b4x437 (moreKids b4x496 (moreKids b4x523 (moreKids b4x524 (moreKids b4x525 (moreKids b4x526 (noKids 4)))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x372 : loses 5 s5x372 :=
  certify 4 s5x372 [s4x3, s4x71, s4x241, s4x344, s4x389, s4x527, s4x528]
    (moreKids b4x3 (moreKids b4x71 (moreKids b4x241 (moreKids b4x344 (moreKids b4x389 (moreKids b4x527 (moreKids b4x528 (noKids 4))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x373 : loses 5 s5x373 :=
  certify 4 s5x373 [s4x0, s4x2, s4x5, s4x7, s4x8, s4x529, s4x530, s4x531]
    (moreKids b4x0 (moreKids b4x2 (moreKids b4x5 (moreKids b4x7 (moreKids b4x8 (moreKids b4x529 (moreKids b4x530 (moreKids b4x531 (noKids 4)))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x374 : loses 5 s5x374 :=
  certify 4 s5x374 [s4x50, s4x85, s4x165, s4x331, s4x352, s4x373, s4x397, s4x414, s4x527, s4x532, s4x533, s4x534, s4x535]
    (moreKids b4x50 (moreKids b4x85 (moreKids b4x165 (moreKids b4x331 (moreKids b4x352 (moreKids b4x373 (moreKids b4x397 (moreKids b4x414 (moreKids b4x527 (moreKids b4x532 (moreKids b4x533 (moreKids b4x534 (moreKids b4x535 (noKids 4))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x375 : loses 5 s5x375 :=
  certify 4 s5x375 [s4x0, s4x2, s4x5, s4x7, s4x8, s4x85, s4x352, s4x397, s4x527, s4x532, s4x536, s4x537]
    (moreKids b4x0 (moreKids b4x2 (moreKids b4x5 (moreKids b4x7 (moreKids b4x8 (moreKids b4x85 (moreKids b4x352 (moreKids b4x397 (moreKids b4x527 (moreKids b4x532 (moreKids b4x536 (moreKids b4x537 (noKids 4)))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x376 : loses 5 s5x376 :=
  certify 4 s5x376 [s4x85, s4x352, s4x397, s4x527, s4x532, s4x538]
    (moreKids b4x85 (moreKids b4x352 (moreKids b4x397 (moreKids b4x527 (moreKids b4x532 (moreKids b4x538 (noKids 4)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x377 : loses 5 s5x377 :=
  certify 4 s5x377 [s4x70, s4x345, s4x390, s4x440, s4x448, s4x539]
    (moreKids b4x70 (moreKids b4x345 (moreKids b4x390 (moreKids b4x440 (moreKids b4x448 (moreKids b4x539 (noKids 4)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x378 : loses 5 s5x378 :=
  certify 4 s5x378 [s4x72, s4x195, s4x262, s4x391, s4x434, s4x459, s4x536, s4x537, s4x540]
    (moreKids b4x72 (moreKids b4x195 (moreKids b4x262 (moreKids b4x391 (moreKids b4x434 (moreKids b4x459 (moreKids b4x536 (moreKids b4x537 (moreKids b4x540 (noKids 4))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x379 : loses 5 s5x379 :=
  certify 4 s5x379 [s4x74, s4x196, s4x263, s4x346, s4x435, s4x468, s4x540, s4x541]
    (moreKids b4x74 (moreKids b4x196 (moreKids b4x263 (moreKids b4x346 (moreKids b4x435 (moreKids b4x468 (moreKids b4x540 (moreKids b4x541 (noKids 4)))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x380 : loses 5 s5x380 :=
  certify 4 s5x380 [s4x0, s4x2, s4x5, s4x7, s4x8, s4x542, s4x543, s4x544]
    (moreKids b4x0 (moreKids b4x2 (moreKids b4x5 (moreKids b4x7 (moreKids b4x8 (moreKids b4x542 (moreKids b4x543 (moreKids b4x544 (noKids 4)))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x381 : loses 5 s5x381 :=
  certify 4 s5x381 [s4x51, s4x86, s4x166, s4x197, s4x250, s4x297, s4x374, s4x398, s4x514, s4x528, s4x537, s4x539, s4x541, s4x545, s4x546]
    (moreKids b4x51 (moreKids b4x86 (moreKids b4x166 (moreKids b4x197 (moreKids b4x250 (moreKids b4x297 (moreKids b4x374 (moreKids b4x398 (moreKids b4x514 (moreKids b4x528 (moreKids b4x537 (moreKids b4x539 (moreKids b4x541 (moreKids b4x545 (moreKids b4x546 (noKids 4))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x382 : loses 5 s5x382 :=
  certify 4 s5x382 [s4x86, s4x250, s4x398, s4x528, s4x538, s4x545]
    (moreKids b4x86 (moreKids b4x250 (moreKids b4x398 (moreKids b4x528 (moreKids b4x538 (moreKids b4x545 (noKids 4)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x383 : loses 5 s5x383 :=
  certify 4 s5x383 [s4x0, s4x2, s4x5, s4x7, s4x8, s4x86, s4x250, s4x398, s4x516, s4x528, s4x545]
    (moreKids b4x0 (moreKids b4x2 (moreKids b4x5 (moreKids b4x7 (moreKids b4x8 (moreKids b4x86 (moreKids b4x250 (moreKids b4x398 (moreKids b4x516 (moreKids b4x528 (moreKids b4x545 (noKids 4))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x384 : loses 5 s5x384 :=
  certify 4 s5x384 [s4x0, s4x2, s4x5, s4x7, s4x8, s4x547, s4x548, s4x549]
    (moreKids b4x0 (moreKids b4x2 (moreKids b4x5 (moreKids b4x7 (moreKids b4x8 (moreKids b4x547 (moreKids b4x548 (moreKids b4x549 (noKids 4)))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x385 : loses 5 s5x385 :=
  certify 4 s5x385 [s4x0, s4x2, s4x5, s4x7, s4x8, s4x550]
    (moreKids b4x0 (moreKids b4x2 (moreKids b4x5 (moreKids b4x7 (moreKids b4x8 (moreKids b4x550 (noKids 4)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x386 : loses 5 s5x386 :=
  certify 4 s5x386 [s4x78, s4x242, s4x393, s4x442, s4x479, s4x534, s4x551]
    (moreKids b4x78 (moreKids b4x242 (moreKids b4x393 (moreKids b4x442 (moreKids b4x479 (moreKids b4x534 (moreKids b4x551 (noKids 4))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x387 : loses 5 s5x387 :=
  certify 4 s5x387 [s4x79, s4x243, s4x356, s4x394, s4x484]
    (moreKids b4x79 (moreKids b4x243 (moreKids b4x356 (moreKids b4x394 (moreKids b4x484 (noKids 4))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x388 : loses 5 s5x388 :=
  certify 4 s5x388 [s4x81, s4x245, s4x401, s4x437, s4x496, s4x535, s4x552, s4x553, s4x554, s4x555]
    (moreKids b4x81 (moreKids b4x245 (moreKids b4x401 (moreKids b4x437 (moreKids b4x496 (moreKids b4x535 (moreKids b4x552 (moreKids b4x553 (moreKids b4x554 (moreKids b4x555 (noKids 4)))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x389 : loses 5 s5x389 :=
  certify 4 s5x389 [s4x84, s4x248, s4x396, s4x507, s4x511, s4x514, s4x556]
    (moreKids b4x84 (moreKids b4x248 (moreKids b4x396 (moreKids b4x507 (moreKids b4x511 (moreKids b4x514 (moreKids b4x556 (noKids 4))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x390 : loses 5 s5x390 :=
  certify 4 s5x390 [s4x85, s4x352, s4x397, s4x414, s4x527, s4x532, s4x556]
    (moreKids b4x85 (moreKids b4x352 (moreKids b4x397 (moreKids b4x414 (moreKids b4x527 (moreKids b4x532 (moreKids b4x556 (noKids 4))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x391 : loses 5 s5x391 :=
  certify 4 s5x391 [s4x86, s4x250, s4x398, s4x419, s4x514, s4x528, s4x545]
    (moreKids b4x86 (moreKids b4x250 (moreKids b4x398 (moreKids b4x419 (moreKids b4x514 (moreKids b4x528 (moreKids b4x545 (noKids 4))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x392 : loses 5 s5x392 :=
  certify 4 s5x392 [s4x514, s4x557]
    (moreKids b4x514 (moreKids b4x557 (noKids 4)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x393 : loses 5 s5x393 :=
  certify 4 s5x393 [s4x508]
    (moreKids b4x508 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x394 : loses 5 s5x394 :=
  certify 4 s5x394 [s4x509]
    (moreKids b4x509 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x395 : loses 5 s5x395 :=
  certify 4 s5x395 [s4x3]
    (moreKids b4x3 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x396 : loses 5 s5x396 :=
  certify 4 s5x396 [s4x510]
    (moreKids b4x510 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x397 : loses 5 s5x397 :=
  certify 4 s5x397 [s4x511]
    (moreKids b4x511 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x398 : loses 5 s5x398 :=
  certify 4 s5x398 [s4x558]
    (moreKids b4x558 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x399 : loses 5 s5x399 :=
  certify 4 s5x399 [s4x556]
    (moreKids b4x556 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x400 : loses 5 s5x400 :=
  certify 4 s5x400 [s4x200, s4x513]
    (moreKids b4x200 (moreKids b4x513 (noKids 4)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x401 : loses 5 s5x401 :=
  certify 4 s5x401 []
    (noKids 4)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x402 : loses 5 s5x402 :=
  certify 4 s5x402 [s4x515, s4x558, s4x559, s4x560, s4x561]
    (moreKids b4x515 (moreKids b4x558 (moreKids b4x559 (moreKids b4x560 (moreKids b4x561 (noKids 4))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x403 : loses 5 s5x403 :=
  certify 4 s5x403 [s4x562]
    (moreKids b4x562 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x404 : loses 5 s5x404 :=
  certify 4 s5x404 []
    (noKids 4)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x405 : loses 5 s5x405 :=
  certify 4 s5x405 [s4x458, s4x563, s4x564, s4x565]
    (moreKids b4x458 (moreKids b4x563 (moreKids b4x564 (moreKids b4x565 (noKids 4)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x406 : loses 5 s5x406 :=
  certify 4 s5x406 [s4x201, s4x470, s4x566]
    (moreKids b4x201 (moreKids b4x470 (moreKids b4x566 (noKids 4))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x407 : loses 5 s5x407 :=
  certify 4 s5x407 [s4x52, s4x87, s4x167, s4x202, s4x253, s4x287, s4x375, s4x399, s4x562, s4x566, s4x567]
    (moreKids b4x52 (moreKids b4x87 (moreKids b4x167 (moreKids b4x202 (moreKids b4x253 (moreKids b4x287 (moreKids b4x375 (moreKids b4x399 (moreKids b4x562 (moreKids b4x566 (moreKids b4x567 (noKids 4))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x408 : loses 5 s5x408 :=
  certify 4 s5x408 [s4x87, s4x253, s4x399, s4x562, s4x567]
    (moreKids b4x87 (moreKids b4x253 (moreKids b4x399 (moreKids b4x562 (moreKids b4x567 (noKids 4))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x409 : loses 5 s5x409 :=
  certify 4 s5x409 [s4x87, s4x253, s4x399, s4x516, s4x562, s4x567]
    (moreKids b4x87 (moreKids b4x253 (moreKids b4x399 (moreKids b4x516 (moreKids b4x562 (moreKids b4x567 (noKids 4)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x410 : loses 5 s5x410 :=
  certify 4 s5x410 [s4x79, s4x243, s4x356, s4x394, s4x484]
    (moreKids b4x79 (moreKids b4x243 (moreKids b4x356 (moreKids b4x394 (moreKids b4x484 (noKids 4))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x411 : loses 5 s5x411 :=
  certify 4 s5x411 [s4x485, s4x568]
    (moreKids b4x485 (moreKids b4x568 (noKids 4)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x412 : loses 5 s5x412 :=
  certify 4 s5x412 [s4x87, s4x253, s4x399, s4x562, s4x567]
    (moreKids b4x87 (moreKids b4x253 (moreKids b4x399 (moreKids b4x562 (moreKids b4x567 (noKids 4))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x413 : loses 5 s5x413 :=
  certify 4 s5x413 [s4x517]
    (moreKids b4x517 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x414 : loses 5 s5x414 :=
  certify 4 s5x414 [s4x518]
    (moreKids b4x518 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x415 : loses 5 s5x415 :=
  certify 4 s5x415 [s4x3]
    (moreKids b4x3 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x416 : loses 5 s5x416 :=
  certify 4 s5x416 [s4x519]
    (moreKids b4x519 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x417 : loses 5 s5x417 :=
  certify 4 s5x417 [s4x520, s4x558, s4x569, s4x570]
    (moreKids b4x520 (moreKids b4x558 (moreKids b4x569 (moreKids b4x570 (noKids 4)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x418 : loses 5 s5x418 :=
  certify 4 s5x418 [s4x529, s4x571]
    (moreKids b4x529 (moreKids b4x571 (noKids 4)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x419 : loses 5 s5x419 :=
  certify 4 s5x419 [s4x3, s4x572]
    (moreKids b4x3 (moreKids b4x572 (noKids 4)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x420 : loses 5 s5x420 :=
  certify 4 s5x420 [s4x530]
    (moreKids b4x530 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x421 : loses 5 s5x421 :=
  certify 4 s5x421 [s4x531, s4x573]
    (moreKids b4x531 (moreKids b4x573 (noKids 4)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x422 : loses 5 s5x422 :=
  certify 4 s5x422 [s4x571, s4x572, s4x573]
    (moreKids b4x571 (moreKids b4x572 (moreKids b4x573 (noKids 4))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x423 : loses 5 s5x423 :=
  certify 4 s5x423 [s4x532]
    (moreKids b4x532 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x424 : loses 5 s5x424 :=
  certify 4 s5x424 [s4x538]
    (moreKids b4x538 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x425 : loses 5 s5x425 :=
  certify 4 s5x425 []
    (noKids 4)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x426 : loses 5 s5x426 :=
  certify 4 s5x426 [s4x533]
    (moreKids b4x533 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x427 : loses 5 s5x427 :=
  certify 4 s5x427 [s4x535, s4x574, s4x575, s4x576, s4x577]
    (moreKids b4x535 (moreKids b4x574 (moreKids b4x575 (moreKids b4x576 (moreKids b4x577 (noKids 4))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x428 : loses 5 s5x428 :=
  certify 4 s5x428 [s4x536]
    (moreKids b4x536 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x429 : loses 5 s5x429 :=
  certify 4 s5x429 [s4x537]
    (moreKids b4x537 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x430 : loses 5 s5x430 :=
  certify 4 s5x430 [s4x455, s4x563, s4x578]
    (moreKids b4x455 (moreKids b4x563 (moreKids b4x578 (noKids 4))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x431 : loses 5 s5x431 :=
  certify 4 s5x431 [s4x456, s4x579]
    (moreKids b4x456 (moreKids b4x579 (noKids 4)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x432 : loses 5 s5x432 :=
  certify 4 s5x432 [s4x456, s4x564]
    (moreKids b4x456 (moreKids b4x564 (noKids 4)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x433 : loses 5 s5x433 :=
  certify 4 s5x433 [s4x457, s4x565, s4x580]
    (moreKids b4x457 (moreKids b4x565 (moreKids b4x580 (noKids 4))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x434 : loses 5 s5x434 :=
  certify 4 s5x434 [s4x458, s4x578, s4x579, s4x580]
    (moreKids b4x458 (moreKids b4x578 (moreKids b4x579 (moreKids b4x580 (noKids 4)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x435 : loses 5 s5x435 :=
  certify 4 s5x435 [s4x205, s4x459, s4x581]
    (moreKids b4x205 (moreKids b4x459 (moreKids b4x581 (noKids 4))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x436 : loses 5 s5x436 :=
  certify 4 s5x436 [s4x53, s4x89, s4x109, s4x231, s4x232, s4x288, s4x299, s4x460, s4x521, s4x540, s4x581, s4x582, s4x583, s4x584, s4x585]
    (moreKids b4x53 (moreKids b4x89 (moreKids b4x109 (moreKids b4x231 (moreKids b4x232 (moreKids b4x288 (moreKids b4x299 (moreKids b4x460 (moreKids b4x521 (moreKids b4x540 (moreKids b4x581 (moreKids b4x582 (moreKids b4x583 (moreKids b4x584 (moreKids b4x585 (noKids 4))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x437 : loses 5 s5x437 :=
  certify 4 s5x437 [s4x89, s4x109, s4x207, s4x299, s4x461, s4x581, s4x582]
    (moreKids b4x89 (moreKids b4x109 (moreKids b4x207 (moreKids b4x299 (moreKids b4x461 (moreKids b4x581 (moreKids b4x582 (noKids 4))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x438 : loses 5 s5x438 :=
  certify 4 s5x438 [s4x89, s4x109, s4x299, s4x462, s4x581, s4x582, s4x586]
    (moreKids b4x89 (moreKids b4x109 (moreKids b4x299 (moreKids b4x462 (moreKids b4x581 (moreKids b4x582 (moreKids b4x586 (noKids 4))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x439 : loses 5 s5x439 :=
  certify 4 s5x439 [s4x463, s4x586, s4x587, s4x588, s4x589]
    (moreKids b4x463 (moreKids b4x586 (moreKids b4x587 (moreKids b4x588 (moreKids b4x589 (noKids 4))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x440 : loses 5 s5x440 :=
  certify 4 s5x440 [s4x89, s4x109, s4x299, s4x464, s4x581, s4x582]
    (moreKids b4x89 (moreKids b4x109 (moreKids b4x299 (moreKids b4x464 (moreKids b4x581 (moreKids b4x582 (noKids 4)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x441 : loses 5 s5x441 :=
  certify 4 s5x441 [s4x465]
    (moreKids b4x465 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x442 : loses 5 s5x442 :=
  certify 4 s5x442 [s4x466]
    (moreKids b4x466 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x443 : loses 5 s5x443 :=
  certify 4 s5x443 [s4x466]
    (moreKids b4x466 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x444 : loses 5 s5x444 :=
  certify 4 s5x444 [s4x467]
    (moreKids b4x467 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x445 : loses 5 s5x445 :=
  certify 4 s5x445 [s4x209, s4x468, s4x582]
    (moreKids b4x209 (moreKids b4x468 (moreKids b4x582 (noKids 4))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x446 : loses 5 s5x446 :=
  certify 4 s5x446 [s4x208, s4x583, s4x590]
    (moreKids b4x208 (moreKids b4x583 (moreKids b4x590 (noKids 4))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x447 : loses 5 s5x447 :=
  certify 4 s5x447 [s4x211, s4x541]
    (moreKids b4x211 (moreKids b4x541 (noKids 4)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x448 : loses 5 s5x448 :=
  certify 4 s5x448 [s4x212, s4x470, s4x566]
    (moreKids b4x212 (moreKids b4x470 (moreKids b4x566 (noKids 4))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x449 : loses 5 s5x449 :=
  certify 4 s5x449 [s4x213, s4x584, s4x591]
    (moreKids b4x213 (moreKids b4x584 (moreKids b4x591 (noKids 4))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x450 : loses 5 s5x450 :=
  certify 4 s5x450 [s4x214, s4x472, s4x585, s4x592]
    (moreKids b4x214 (moreKids b4x472 (moreKids b4x585 (moreKids b4x592 (noKids 4)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x451 : loses 5 s5x451 :=
  certify 4 s5x451 [s4x593]
    (moreKids b4x593 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x452 : loses 5 s5x452 :=
  certify 4 s5x452 [s4x594]
    (moreKids b4x594 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x453 : loses 5 s5x453 :=
  certify 4 s5x453 [s4x215, s4x474, s4x585, s4x595, s4x596, s4x597]
    (moreKids b4x215 (moreKids b4x474 (moreKids b4x585 (moreKids b4x595 (moreKids b4x596 (moreKids b4x597 (noKids 4)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x454 : loses 5 s5x454 :=
  certify 4 s5x454 [s4x475, s4x586, s4x598]
    (moreKids b4x475 (moreKids b4x586 (moreKids b4x598 (noKids 4))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x455 : loses 5 s5x455 :=
  certify 4 s5x455 [s4x542]
    (moreKids b4x542 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x456 : loses 5 s5x456 :=
  certify 4 s5x456 [s4x3]
    (moreKids b4x3 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x457 : loses 5 s5x457 :=
  certify 4 s5x457 [s4x543]
    (moreKids b4x543 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x458 : loses 5 s5x458 :=
  certify 4 s5x458 [s4x544]
    (moreKids b4x544 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x459 : loses 5 s5x459 :=
  certify 4 s5x459 [s4x545]
    (moreKids b4x545 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x460 : loses 5 s5x460 :=
  certify 4 s5x460 []
    (noKids 4)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x461 : loses 5 s5x461 :=
  certify 4 s5x461 [s4x599]
    (moreKids b4x599 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x462 : loses 5 s5x462 :=
  certify 4 s5x462 [s4x546, s4x599, s4x600, s4x601, s4x602]
    (moreKids b4x546 (moreKids b4x599 (moreKids b4x600 (moreKids b4x601 (moreKids b4x602 (noKids 4))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x463 : loses 5 s5x463 :=
  certify 4 s5x463 [s4x567]
    (moreKids b4x567 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x464 : loses 5 s5x464 :=
  certify 4 s5x464 [s4x79, s4x243, s4x356, s4x394, s4x484]
    (moreKids b4x79 (moreKids b4x243 (moreKids b4x356 (moreKids b4x394 (moreKids b4x484 (noKids 4))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x465 : loses 5 s5x465 :=
  certify 4 s5x465 [s4x485, s4x603]
    (moreKids b4x485 (moreKids b4x603 (noKids 4)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x466 : loses 5 s5x466 :=
  certify 4 s5x466 [s4x547]
    (moreKids b4x547 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x467 : loses 5 s5x467 :=
  certify 4 s5x467 [s4x3]
    (moreKids b4x3 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x468 : loses 5 s5x468 :=
  certify 4 s5x468 [s4x548]
    (moreKids b4x548 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x469 : loses 5 s5x469 :=
  certify 4 s5x469 [s4x549]
    (moreKids b4x549 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x470 : loses 5 s5x470 :=
  certify 4 s5x470 [s4x550, s4x599, s4x604, s4x605]
    (moreKids b4x550 (moreKids b4x599 (moreKids b4x604 (moreKids b4x605 (noKids 4)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x471 : loses 5 s5x471 :=
  certify 4 s5x471 [s4x110, s4x219, s4x255, s4x300, s4x319, s4x402, s4x420, s4x493, s4x523, s4x552, s4x574, s4x595, s4x606, s4x607, s4x608, s4x609]
    (moreKids b4x110 (moreKids b4x219 (moreKids b4x255 (moreKids b4x300 (moreKids b4x319 (moreKids b4x402 (moreKids b4x420 (moreKids b4x493 (moreKids b4x523 (moreKids b4x552 (moreKids b4x574 (moreKids b4x595 (moreKids b4x606 (moreKids b4x607 (moreKids b4x608 (moreKids b4x609 (noKids 4)))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x472 : loses 5 s5x472 :=
  certify 4 s5x472 [s4x110, s4x255, s4x300, s4x402, s4x494, s4x607, s4x610, s4x611, s4x612]
    (moreKids b4x110 (moreKids b4x255 (moreKids b4x300 (moreKids b4x402 (moreKids b4x494 (moreKids b4x607 (moreKids b4x610 (moreKids b4x611 (moreKids b4x612 (noKids 4))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x473 : loses 5 s5x473 :=
  certify 4 s5x473 [s4x54, s4x55, s4x110, s4x169, s4x171, s4x255, s4x289, s4x292, s4x300, s4x319, s4x402, s4x495, s4x607]
    (moreKids b4x54 (moreKids b4x55 (moreKids b4x110 (moreKids b4x169 (moreKids b4x171 (moreKids b4x255 (moreKids b4x289 (moreKids b4x292 (moreKids b4x300 (moreKids b4x319 (moreKids b4x402 (moreKids b4x495 (moreKids b4x607 (noKids 4))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x474 : loses 5 s5x474 :=
  certify 4 s5x474 [s4x496]
    (moreKids b4x496 (noKids 4))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x475 : loses 5 s5x475 :=
  certify 4 s5x475 [s4x55, s4x91, s4x170, s4x217, s4x256, s4x290, s4x301, s4x381, s4x403, s4x500, s4x555, s4x575, s4x596, s4x613, s4x614, s4x615]
    (moreKids b4x55 (moreKids b4x91 (moreKids b4x170 (moreKids b4x217 (moreKids b4x256 (moreKids b4x290 (moreKids b4x301 (moreKids b4x381 (moreKids b4x403 (moreKids b4x500 (moreKids b4x555 (moreKids b4x575 (moreKids b4x596 (moreKids b4x613 (moreKids b4x614 (moreKids b4x615 (noKids 4)))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x476 : loses 5 s5x476 :=
  certify 4 s5x476 [s4x91, s4x256, s4x301, s4x403, s4x501, s4x610, s4x613, s4x616, s4x617]
    (moreKids b4x91 (moreKids b4x256 (moreKids b4x301 (moreKids b4x403 (moreKids b4x501 (moreKids b4x610 (moreKids b4x613 (moreKids b4x616 (moreKids b4x617 (noKids 4))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x477 : loses 5 s5x477 :=
  certify 4 s5x477 [s4x91, s4x256, s4x301, s4x403, s4x421, s4x422, s4x524, s4x526, s4x613]
    (moreKids b4x91 (moreKids b4x256 (moreKids b4x301 (moreKids b4x403 (moreKids b4x421 (moreKids b4x422 (moreKids b4x524 (moreKids b4x526 (moreKids b4x613 (noKids 4))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x478 : loses 5 s5x478 :=
  certify 4 s5x478 [s4x56, s4x92, s4x111, s4x171, s4x291, s4x302, s4x382, s4x404, s4x422, s4x497, s4x525, s4x553, s4x577, s4x585, s4x618, s4x619]
    (moreKids b4x56 (moreKids b4x92 (moreKids b4x111 (moreKids b4x171 (moreKids b4x291 (moreKids b4x302 (moreKids b4x382 (moreKids b4x404 (moreKids b4x422 (moreKids b4x497 (moreKids b4x525 (moreKids b4x553 (moreKids b4x577 (moreKids b4x585 (moreKids b4x618 (moreKids b4x619 (noKids 4)))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x479 : loses 5 s5x479 :=
  certify 4 s5x479 [s4x92, s4x111, s4x302, s4x404, s4x498, s4x611, s4x616, s4x619, s4x620]
    (moreKids b4x92 (moreKids b4x111 (moreKids b4x302 (moreKids b4x404 (moreKids b4x498 (moreKids b4x611 (moreKids b4x616 (moreKids b4x619 (moreKids b4x620 (noKids 4))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x480 : loses 5 s5x480 :=
  certify 4 s5x480 [s4x92, s4x111, s4x218, s4x219, s4x302, s4x404, s4x499, s4x585, s4x619]
    (moreKids b4x92 (moreKids b4x111 (moreKids b4x218 (moreKids b4x219 (moreKids b4x302 (moreKids b4x404 (moreKids b4x499 (moreKids b4x585 (moreKids b4x619 (noKids 4))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x481 : loses 5 s5x481 :=
  certify 4 s5x481 [s4x57, s4x93, s4x112, s4x172, s4x220, s4x257, s4x292, s4x383, s4x405, s4x423, s4x500, s4x526, s4x597, s4x621, s4x622, s4x623]
    (moreKids b4x57 (moreKids b4x93 (moreKids b4x112 (moreKids b4x172 (moreKids b4x220 (moreKids b4x257 (moreKids b4x292 (moreKids b4x383 (moreKids b4x405 (moreKids b4x423 (moreKids b4x500 (moreKids b4x526 (moreKids b4x597 (moreKids b4x621 (moreKids b4x622 (moreKids b4x623 (noKids 4)))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x482 : loses 5 s5x482 :=
  certify 4 s5x482 [s4x93, s4x112, s4x257, s4x405, s4x501, s4x612, s4x617, s4x620, s4x621]
    (moreKids b4x93 (moreKids b4x112 (moreKids b4x257 (moreKids b4x405 (moreKids b4x501 (moreKids b4x612 (moreKids b4x617 (moreKids b4x620 (moreKids b4x621 (noKids 4))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x483 : loses 5 s5x483 :=
  certify 4 s5x483 [s4x93, s4x112, s4x257, s4x405, s4x554, s4x555, s4x576, s4x577, s4x621]
    (moreKids b4x93 (moreKids b4x112 (moreKids b4x257 (moreKids b4x405 (moreKids b4x554 (moreKids b4x555 (moreKids b4x576 (moreKids b4x577 (moreKids b4x621 (noKids 4))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x484 : loses 5 s5x484 :=
  certify 4 s5x484 [s4x110, s4x255, s4x300, s4x402, s4x503, s4x607]
    (moreKids b4x110 (moreKids b4x255 (moreKids b4x300 (moreKids b4x402 (moreKids b4x503 (moreKids b4x607 (noKids 4)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x485 : loses 5 s5x485 :=
  certify 4 s5x485 [s4x91, s4x256, s4x301, s4x403, s4x505, s4x613]
    (moreKids b4x91 (moreKids b4x256 (moreKids b4x301 (moreKids b4x403 (moreKids b4x505 (moreKids b4x613 (noKids 4)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x486 : loses 5 s5x486 :=
  certify 4 s5x486 [s4x92, s4x111, s4x302, s4x404, s4x504, s4x619]
    (moreKids b4x92 (moreKids b4x111 (moreKids b4x302 (moreKids b4x404 (moreKids b4x504 (moreKids b4x619 (noKids 4)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x487 : loses 5 s5x487 :=
  certify 4 s5x487 [s4x93, s4x112, s4x257, s4x405, s4x505, s4x621]
    (moreKids b4x93 (moreKids b4x112 (moreKids b4x257 (moreKids b4x405 (moreKids b4x505 (moreKids b4x621 (noKids 4)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x488 : loses 5 s5x488 :=
  certify 4 s5x488 [s4x506, s4x568, s4x603, s4x624]
    (moreKids b4x506 (moreKids b4x568 (moreKids b4x603 (moreKids b4x624 (noKids 4)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x0 : loses 6 s6x0 :=
  certify 5 s6x0 [s5x0, s5x1, s5x2, s5x3, s5x4, s5x5, s5x6, s5x7, s5x8, s5x9, s5x10]
    (moreKids b5x0 (moreKids b5x1 (moreKids b5x2 (moreKids b5x3 (moreKids b5x4 (moreKids b5x5 (moreKids b5x6 (moreKids b5x7 (moreKids b5x8 (moreKids b5x9 (moreKids b5x10 (noKids 5))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x1 : loses 6 s6x1 :=
  certify 5 s6x1 [s5x11, s5x12, s5x13, s5x14, s5x15, s5x16, s5x17, s5x18, s5x19, s5x20, s5x21, s5x22, s5x23, s5x24, s5x25, s5x26, s5x27, s5x28, s5x29, s5x30, s5x31, s5x32, s5x33, s5x34]
    (moreKids b5x11 (moreKids b5x12 (moreKids b5x13 (moreKids b5x14 (moreKids b5x15 (moreKids b5x16 (moreKids b5x17 (moreKids b5x18 (moreKids b5x19 (moreKids b5x20 (moreKids b5x21 (moreKids b5x22 (moreKids b5x23 (moreKids b5x24 (moreKids b5x25 (moreKids b5x26 (moreKids b5x27 (moreKids b5x28 (moreKids b5x29 (moreKids b5x30 (moreKids b5x31 (moreKids b5x32 (moreKids b5x33 (moreKids b5x34 (noKids 5)))))))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x2 : loses 6 s6x2 :=
  certify 5 s6x2 [s5x0, s5x1, s5x3, s5x5, s5x7, s5x9, s5x11, s5x12, s5x14, s5x16, s5x18, s5x22, s5x35, s5x36, s5x37, s5x38, s5x39, s5x40, s5x41]
    (moreKids b5x0 (moreKids b5x1 (moreKids b5x3 (moreKids b5x5 (moreKids b5x7 (moreKids b5x9 (moreKids b5x11 (moreKids b5x12 (moreKids b5x14 (moreKids b5x16 (moreKids b5x18 (moreKids b5x22 (moreKids b5x35 (moreKids b5x36 (moreKids b5x37 (moreKids b5x38 (moreKids b5x39 (moreKids b5x40 (moreKids b5x41 (noKids 5))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x3 : loses 6 s6x3 :=
  certify 5 s6x3 [s5x42, s5x43, s5x44, s5x45, s5x46, s5x47, s5x48, s5x49, s5x50, s5x51, s5x52, s5x53, s5x54, s5x55, s5x56, s5x57, s5x58, s5x59, s5x60, s5x61, s5x62, s5x63, s5x64, s5x65]
    (moreKids b5x42 (moreKids b5x43 (moreKids b5x44 (moreKids b5x45 (moreKids b5x46 (moreKids b5x47 (moreKids b5x48 (moreKids b5x49 (moreKids b5x50 (moreKids b5x51 (moreKids b5x52 (moreKids b5x53 (moreKids b5x54 (moreKids b5x55 (moreKids b5x56 (moreKids b5x57 (moreKids b5x58 (moreKids b5x59 (moreKids b5x60 (moreKids b5x61 (moreKids b5x62 (moreKids b5x63 (moreKids b5x64 (moreKids b5x65 (noKids 5)))))))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x4 : loses 6 s6x4 :=
  certify 5 s6x4 [s5x1, s5x3, s5x5, s5x7, s5x9, s5x11, s5x43, s5x44, s5x48, s5x51, s5x52, s5x66, s5x67, s5x68, s5x69, s5x70, s5x71, s5x72, s5x73, s5x74, s5x75]
    (moreKids b5x1 (moreKids b5x3 (moreKids b5x5 (moreKids b5x7 (moreKids b5x9 (moreKids b5x11 (moreKids b5x43 (moreKids b5x44 (moreKids b5x48 (moreKids b5x51 (moreKids b5x52 (moreKids b5x66 (moreKids b5x67 (moreKids b5x68 (moreKids b5x69 (moreKids b5x70 (moreKids b5x71 (moreKids b5x72 (moreKids b5x73 (moreKids b5x74 (moreKids b5x75 (noKids 5))))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x5 : loses 6 s6x5 :=
  certify 5 s6x5 [s5x43, s5x54, s5x76, s5x77, s5x78, s5x79, s5x80, s5x81, s5x82, s5x83, s5x84, s5x85, s5x86, s5x87, s5x88, s5x89, s5x90, s5x91, s5x92, s5x93, s5x94, s5x95, s5x96]
    (moreKids b5x43 (moreKids b5x54 (moreKids b5x76 (moreKids b5x77 (moreKids b5x78 (moreKids b5x79 (moreKids b5x80 (moreKids b5x81 (moreKids b5x82 (moreKids b5x83 (moreKids b5x84 (moreKids b5x85 (moreKids b5x86 (moreKids b5x87 (moreKids b5x88 (moreKids b5x89 (moreKids b5x90 (moreKids b5x91 (moreKids b5x92 (moreKids b5x93 (moreKids b5x94 (moreKids b5x95 (moreKids b5x96 (noKids 5))))))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x6 : loses 6 s6x6 :=
  certify 5 s6x6 [s5x0, s5x3, s5x5, s5x7, s5x9, s5x43, s5x78, s5x80, s5x82, s5x84, s5x97, s5x98, s5x99, s5x100, s5x101, s5x102]
    (moreKids b5x0 (moreKids b5x3 (moreKids b5x5 (moreKids b5x7 (moreKids b5x9 (moreKids b5x43 (moreKids b5x78 (moreKids b5x80 (moreKids b5x82 (moreKids b5x84 (moreKids b5x97 (moreKids b5x98 (moreKids b5x99 (moreKids b5x100 (moreKids b5x101 (moreKids b5x102 (noKids 5)))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x7 : loses 6 s6x7 :=
  certify 5 s6x7 [s5x0, s5x1, s5x3, s5x5, s5x7, s5x9, s5x103, s5x104, s5x105, s5x106, s5x107]
    (moreKids b5x0 (moreKids b5x1 (moreKids b5x3 (moreKids b5x5 (moreKids b5x7 (moreKids b5x9 (moreKids b5x103 (moreKids b5x104 (moreKids b5x105 (moreKids b5x106 (moreKids b5x107 (noKids 5))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x8 : loses 6 s6x8 :=
  certify 5 s6x8 [s5x13, s5x39, s5x66, s5x76, s5x108, s5x109, s5x110, s5x111, s5x112, s5x113, s5x114, s5x115, s5x116, s5x117, s5x118, s5x119, s5x120, s5x121, s5x122, s5x123, s5x124, s5x125, s5x126, s5x127, s5x128, s5x129]
    (moreKids b5x13 (moreKids b5x39 (moreKids b5x66 (moreKids b5x76 (moreKids b5x108 (moreKids b5x109 (moreKids b5x110 (moreKids b5x111 (moreKids b5x112 (moreKids b5x113 (moreKids b5x114 (moreKids b5x115 (moreKids b5x116 (moreKids b5x117 (moreKids b5x118 (moreKids b5x119 (moreKids b5x120 (moreKids b5x121 (moreKids b5x122 (moreKids b5x123 (moreKids b5x124 (moreKids b5x125 (moreKids b5x126 (moreKids b5x127 (moreKids b5x128 (moreKids b5x129 (noKids 5)))))))))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x9 : loses 6 s6x9 :=
  certify 5 s6x9 [s5x77, s5x130, s5x131, s5x132, s5x133, s5x134, s5x135, s5x136, s5x137, s5x138, s5x139, s5x140, s5x141, s5x142, s5x143, s5x144, s5x145, s5x146, s5x147, s5x148, s5x149, s5x150]
    (moreKids b5x77 (moreKids b5x130 (moreKids b5x131 (moreKids b5x132 (moreKids b5x133 (moreKids b5x134 (moreKids b5x135 (moreKids b5x136 (moreKids b5x137 (moreKids b5x138 (moreKids b5x139 (moreKids b5x140 (moreKids b5x141 (moreKids b5x142 (moreKids b5x143 (moreKids b5x144 (moreKids b5x145 (moreKids b5x146 (moreKids b5x147 (moreKids b5x148 (moreKids b5x149 (moreKids b5x150 (noKids 5)))))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x10 : loses 6 s6x10 :=
  certify 5 s6x10 [s5x0, s5x1, s5x3, s5x5, s5x7, s5x9, s5x66, s5x76, s5x77, s5x108, s5x110, s5x114, s5x118, s5x130, s5x131, s5x135, s5x138, s5x139, s5x151, s5x152, s5x153, s5x154, s5x155, s5x156, s5x157]
    (moreKids b5x0 (moreKids b5x1 (moreKids b5x3 (moreKids b5x5 (moreKids b5x7 (moreKids b5x9 (moreKids b5x66 (moreKids b5x76 (moreKids b5x77 (moreKids b5x108 (moreKids b5x110 (moreKids b5x114 (moreKids b5x118 (moreKids b5x130 (moreKids b5x131 (moreKids b5x135 (moreKids b5x138 (moreKids b5x139 (moreKids b5x151 (moreKids b5x152 (moreKids b5x153 (moreKids b5x154 (moreKids b5x155 (moreKids b5x156 (moreKids b5x157 (noKids 5))))))))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x11 : loses 6 s6x11 :=
  certify 5 s6x11 [s5x14, s5x44, s5x54, s5x78, s5x158, s5x159, s5x160, s5x161, s5x162, s5x163, s5x164, s5x165, s5x166, s5x167, s5x168, s5x169, s5x170, s5x171, s5x172, s5x173, s5x174, s5x175, s5x176, s5x177]
    (moreKids b5x14 (moreKids b5x44 (moreKids b5x54 (moreKids b5x78 (moreKids b5x158 (moreKids b5x159 (moreKids b5x160 (moreKids b5x161 (moreKids b5x162 (moreKids b5x163 (moreKids b5x164 (moreKids b5x165 (moreKids b5x166 (moreKids b5x167 (moreKids b5x168 (moreKids b5x169 (moreKids b5x170 (moreKids b5x171 (moreKids b5x172 (moreKids b5x173 (moreKids b5x174 (moreKids b5x175 (moreKids b5x176 (moreKids b5x177 (noKids 5)))))))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x12 : loses 6 s6x12 :=
  certify 5 s6x12 [s5x0, s5x1, s5x5, s5x7, s5x9, s5x44, s5x78, s5x130, s5x159, s5x161, s5x163, s5x178, s5x179, s5x180, s5x181, s5x182, s5x183]
    (moreKids b5x0 (moreKids b5x1 (moreKids b5x5 (moreKids b5x7 (moreKids b5x9 (moreKids b5x44 (moreKids b5x78 (moreKids b5x130 (moreKids b5x159 (moreKids b5x161 (moreKids b5x163 (moreKids b5x178 (moreKids b5x179 (moreKids b5x180 (moreKids b5x181 (moreKids b5x182 (moreKids b5x183 (noKids 5))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x13 : loses 6 s6x13 :=
  certify 5 s6x13 [s5x0, s5x1, s5x3, s5x5, s5x7, s5x9, s5x184, s5x185, s5x186, s5x187, s5x188]
    (moreKids b5x0 (moreKids b5x1 (moreKids b5x3 (moreKids b5x5 (moreKids b5x7 (moreKids b5x9 (moreKids b5x184 (moreKids b5x185 (moreKids b5x186 (moreKids b5x187 (moreKids b5x188 (noKids 5))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x14 : loses 6 s6x14 :=
  certify 5 s6x14 [s5x15, s5x24, s5x40, s5x67, s5x79, s5x109, s5x158, s5x189, s5x190, s5x191, s5x192, s5x193, s5x194, s5x195, s5x196, s5x197, s5x198, s5x199, s5x200, s5x201, s5x202, s5x203, s5x204, s5x205]
    (moreKids b5x15 (moreKids b5x24 (moreKids b5x40 (moreKids b5x67 (moreKids b5x79 (moreKids b5x109 (moreKids b5x158 (moreKids b5x189 (moreKids b5x190 (moreKids b5x191 (moreKids b5x192 (moreKids b5x193 (moreKids b5x194 (moreKids b5x195 (moreKids b5x196 (moreKids b5x197 (moreKids b5x198 (moreKids b5x199 (moreKids b5x200 (moreKids b5x201 (moreKids b5x202 (moreKids b5x203 (moreKids b5x204 (moreKids b5x205 (noKids 5)))))))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x15 : loses 6 s6x15 :=
  certify 5 s6x15 [s5x0, s5x1, s5x3, s5x5, s5x7, s5x9, s5x26, s5x67, s5x79, s5x124, s5x158, s5x189, s5x191, s5x195, s5x206, s5x207, s5x208, s5x209, s5x210]
    (moreKids b5x0 (moreKids b5x1 (moreKids b5x3 (moreKids b5x5 (moreKids b5x7 (moreKids b5x9 (moreKids b5x26 (moreKids b5x67 (moreKids b5x79 (moreKids b5x124 (moreKids b5x158 (moreKids b5x189 (moreKids b5x191 (moreKids b5x195 (moreKids b5x206 (moreKids b5x207 (moreKids b5x208 (moreKids b5x209 (moreKids b5x210 (noKids 5))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x16 : loses 6 s6x16 :=
  certify 5 s6x16 [s5x16, s5x48, s5x54, s5x80, s5x110, s5x135, s5x159, s5x211, s5x212, s5x213, s5x214, s5x215, s5x216, s5x217, s5x218, s5x219, s5x220, s5x221, s5x222, s5x223, s5x224, s5x225, s5x226]
    (moreKids b5x16 (moreKids b5x48 (moreKids b5x54 (moreKids b5x80 (moreKids b5x110 (moreKids b5x135 (moreKids b5x159 (moreKids b5x211 (moreKids b5x212 (moreKids b5x213 (moreKids b5x214 (moreKids b5x215 (moreKids b5x216 (moreKids b5x217 (moreKids b5x218 (moreKids b5x219 (moreKids b5x220 (moreKids b5x221 (moreKids b5x222 (moreKids b5x223 (moreKids b5x224 (moreKids b5x225 (moreKids b5x226 (noKids 5))))))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x17 : loses 6 s6x17 :=
  certify 5 s6x17 [s5x0, s5x1, s5x3, s5x7, s5x9, s5x48, s5x80, s5x159, s5x212, s5x214, s5x227, s5x228, s5x229, s5x230, s5x231, s5x232]
    (moreKids b5x0 (moreKids b5x1 (moreKids b5x3 (moreKids b5x7 (moreKids b5x9 (moreKids b5x48 (moreKids b5x80 (moreKids b5x159 (moreKids b5x212 (moreKids b5x214 (moreKids b5x227 (moreKids b5x228 (moreKids b5x229 (moreKids b5x230 (moreKids b5x231 (moreKids b5x232 (noKids 5)))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x18 : loses 6 s6x18 :=
  certify 5 s6x18 [s5x0, s5x1, s5x3, s5x5, s5x7, s5x9, s5x233, s5x234, s5x235, s5x236, s5x237]
    (moreKids b5x0 (moreKids b5x1 (moreKids b5x3 (moreKids b5x5 (moreKids b5x7 (moreKids b5x9 (moreKids b5x233 (moreKids b5x234 (moreKids b5x235 (moreKids b5x236 (moreKids b5x237 (noKids 5))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x19 : loses 6 s6x19 :=
  certify 5 s6x19 [s5x17, s5x41, s5x68, s5x81, s5x111, s5x112, s5x151, s5x156, s5x160, s5x190, s5x210, s5x211, s5x238, s5x239, s5x240, s5x241, s5x242, s5x243, s5x244, s5x245, s5x246, s5x247, s5x248, s5x249, s5x250, s5x251]
    (moreKids b5x17 (moreKids b5x41 (moreKids b5x68 (moreKids b5x81 (moreKids b5x111 (moreKids b5x112 (moreKids b5x151 (moreKids b5x156 (moreKids b5x160 (moreKids b5x190 (moreKids b5x210 (moreKids b5x211 (moreKids b5x238 (moreKids b5x239 (moreKids b5x240 (moreKids b5x241 (moreKids b5x242 (moreKids b5x243 (moreKids b5x244 (moreKids b5x245 (moreKids b5x246 (moreKids b5x247 (moreKids b5x248 (moreKids b5x249 (moreKids b5x250 (moreKids b5x251 (noKids 5)))))))))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x20 : loses 6 s6x20 :=
  certify 5 s6x20 [s5x0, s5x1, s5x3, s5x5, s5x7, s5x9, s5x28, s5x68, s5x81, s5x113, s5x160, s5x204, s5x211, s5x238, s5x242, s5x252, s5x253, s5x254, s5x255]
    (moreKids b5x0 (moreKids b5x1 (moreKids b5x3 (moreKids b5x5 (moreKids b5x7 (moreKids b5x9 (moreKids b5x28 (moreKids b5x68 (moreKids b5x81 (moreKids b5x113 (moreKids b5x160 (moreKids b5x204 (moreKids b5x211 (moreKids b5x238 (moreKids b5x242 (moreKids b5x252 (moreKids b5x253 (moreKids b5x254 (moreKids b5x255 (noKids 5))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x21 : loses 6 s6x21 :=
  certify 5 s6x21 [s5x18, s5x51, s5x54, s5x82, s5x114, s5x138, s5x161, s5x191, s5x212, s5x256, s5x257, s5x258, s5x259, s5x260, s5x261, s5x262, s5x263, s5x264, s5x265, s5x266, s5x267, s5x268, s5x269, s5x270]
    (moreKids b5x18 (moreKids b5x51 (moreKids b5x54 (moreKids b5x82 (moreKids b5x114 (moreKids b5x138 (moreKids b5x161 (moreKids b5x191 (moreKids b5x212 (moreKids b5x256 (moreKids b5x257 (moreKids b5x258 (moreKids b5x259 (moreKids b5x260 (moreKids b5x261 (moreKids b5x262 (moreKids b5x263 (moreKids b5x264 (moreKids b5x265 (moreKids b5x266 (moreKids b5x267 (moreKids b5x268 (moreKids b5x269 (moreKids b5x270 (noKids 5)))))))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x22 : loses 6 s6x22 :=
  certify 5 s6x22 [s5x0, s5x1, s5x3, s5x5, s5x9, s5x51, s5x82, s5x161, s5x212, s5x257, s5x271, s5x272, s5x273, s5x274, s5x275]
    (moreKids b5x0 (moreKids b5x1 (moreKids b5x3 (moreKids b5x5 (moreKids b5x9 (moreKids b5x51 (moreKids b5x82 (moreKids b5x161 (moreKids b5x212 (moreKids b5x257 (moreKids b5x271 (moreKids b5x272 (moreKids b5x273 (moreKids b5x274 (moreKids b5x275 (noKids 5))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x23 : loses 6 s6x23 :=
  certify 5 s6x23 [s5x0, s5x1, s5x3, s5x5, s5x7, s5x9, s5x276, s5x277, s5x278, s5x279, s5x280]
    (moreKids b5x0 (moreKids b5x1 (moreKids b5x3 (moreKids b5x5 (moreKids b5x7 (moreKids b5x9 (moreKids b5x276 (moreKids b5x277 (moreKids b5x278 (moreKids b5x279 (moreKids b5x280 (noKids 5))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x24 : loses 6 s6x24 :=
  certify 5 s6x24 [s5x19, s5x20, s5x35, s5x69, s5x83, s5x115, s5x116, s5x152, s5x157, s5x162, s5x192, s5x193, s5x206, s5x213, s5x239, s5x240, s5x252, s5x256, s5x281, s5x282, s5x283, s5x284, s5x285, s5x286, s5x287, s5x288, s5x289, s5x290, s5x291, s5x292]
    (moreKids b5x19 (moreKids b5x20 (moreKids b5x35 (moreKids b5x69 (moreKids b5x83 (moreKids b5x115 (moreKids b5x116 (moreKids b5x152 (moreKids b5x157 (moreKids b5x162 (moreKids b5x192 (moreKids b5x193 (moreKids b5x206 (moreKids b5x213 (moreKids b5x239 (moreKids b5x240 (moreKids b5x252 (moreKids b5x256 (moreKids b5x281 (moreKids b5x282 (moreKids b5x283 (moreKids b5x284 (moreKids b5x285 (moreKids b5x286 (moreKids b5x287 (moreKids b5x288 (moreKids b5x289 (moreKids b5x290 (moreKids b5x291 (moreKids b5x292 (noKids 5)))))))))))))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x25 : loses 6 s6x25 :=
  certify 5 s6x25 [s5x0, s5x1, s5x3, s5x5, s5x7, s5x9, s5x21, s5x69, s5x83, s5x117, s5x162, s5x194, s5x213, s5x241, s5x256, s5x281, s5x293, s5x294, s5x295]
    (moreKids b5x0 (moreKids b5x1 (moreKids b5x3 (moreKids b5x5 (moreKids b5x7 (moreKids b5x9 (moreKids b5x21 (moreKids b5x69 (moreKids b5x83 (moreKids b5x117 (moreKids b5x162 (moreKids b5x194 (moreKids b5x213 (moreKids b5x241 (moreKids b5x256 (moreKids b5x281 (moreKids b5x293 (moreKids b5x294 (moreKids b5x295 (noKids 5))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x26 : loses 6 s6x26 :=
  certify 5 s6x26 [s5x22, s5x52, s5x54, s5x84, s5x118, s5x139, s5x163, s5x195, s5x214, s5x242, s5x257, s5x296, s5x297, s5x298, s5x299, s5x300, s5x301, s5x302, s5x303, s5x304, s5x305, s5x306, s5x307, s5x308]
    (moreKids b5x22 (moreKids b5x52 (moreKids b5x54 (moreKids b5x84 (moreKids b5x118 (moreKids b5x139 (moreKids b5x163 (moreKids b5x195 (moreKids b5x214 (moreKids b5x242 (moreKids b5x257 (moreKids b5x296 (moreKids b5x297 (moreKids b5x298 (moreKids b5x299 (moreKids b5x300 (moreKids b5x301 (moreKids b5x302 (moreKids b5x303 (moreKids b5x304 (moreKids b5x305 (moreKids b5x306 (moreKids b5x307 (moreKids b5x308 (noKids 5)))))))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x27 : loses 6 s6x27 :=
  certify 5 s6x27 [s5x0, s5x1, s5x3, s5x5, s5x7, s5x52, s5x84, s5x163, s5x214, s5x257, s5x309, s5x310, s5x311]
    (moreKids b5x0 (moreKids b5x1 (moreKids b5x3 (moreKids b5x5 (moreKids b5x7 (moreKids b5x52 (moreKids b5x84 (moreKids b5x163 (moreKids b5x214 (moreKids b5x257 (moreKids b5x309 (moreKids b5x310 (moreKids b5x311 (noKids 5))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x28 : loses 6 s6x28 :=
  certify 5 s6x28 [s5x0, s5x1, s5x3, s5x5, s5x7, s5x9, s5x312, s5x313, s5x314, s5x315, s5x316, s5x317]
    (moreKids b5x0 (moreKids b5x1 (moreKids b5x3 (moreKids b5x5 (moreKids b5x7 (moreKids b5x9 (moreKids b5x312 (moreKids b5x313 (moreKids b5x314 (moreKids b5x315 (moreKids b5x316 (moreKids b5x317 (noKids 5)))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x29 : loses 6 s6x29 :=
  certify 5 s6x29 [s5x36, s5x39, s5x42, s5x97, s5x196, s5x216, s5x243, s5x259, s5x282, s5x297, s5x318, s5x319, s5x320, s5x321, s5x322, s5x323, s5x324, s5x325, s5x326, s5x327, s5x328]
    (moreKids b5x36 (moreKids b5x39 (moreKids b5x42 (moreKids b5x97 (moreKids b5x196 (moreKids b5x216 (moreKids b5x243 (moreKids b5x259 (moreKids b5x282 (moreKids b5x297 (moreKids b5x318 (moreKids b5x319 (moreKids b5x320 (moreKids b5x321 (moreKids b5x322 (moreKids b5x323 (moreKids b5x324 (moreKids b5x325 (moreKids b5x326 (moreKids b5x327 (moreKids b5x328 (noKids 5))))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x30 : loses 6 s6x30 :=
  certify 5 s6x30 [s5x0, s5x1, s5x3, s5x5, s5x7, s5x9, s5x42, s5x97, s5x216, s5x259, s5x297, s5x318, s5x329, s5x330, s5x331]
    (moreKids b5x0 (moreKids b5x1 (moreKids b5x3 (moreKids b5x5 (moreKids b5x7 (moreKids b5x9 (moreKids b5x42 (moreKids b5x97 (moreKids b5x216 (moreKids b5x259 (moreKids b5x297 (moreKids b5x318 (moreKids b5x329 (moreKids b5x330 (moreKids b5x331 (noKids 5))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x31 : loses 6 s6x31 :=
  certify 5 s6x31 [s5x0, s5x1, s5x3, s5x5, s5x7, s5x9, s5x332, s5x333, s5x334, s5x335, s5x336]
    (moreKids b5x0 (moreKids b5x1 (moreKids b5x3 (moreKids b5x5 (moreKids b5x7 (moreKids b5x9 (moreKids b5x332 (moreKids b5x333 (moreKids b5x334 (moreKids b5x335 (moreKids b5x336 (noKids 5))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x32 : loses 6 s6x32 :=
  certify 5 s6x32 [s5x24, s5x45, s5x70, s5x107, s5x119, s5x132, s5x153, s5x166, s5x179, s5x237, s5x244, s5x253, s5x260, s5x271, s5x280, s5x283, s5x293, s5x298, s5x309, s5x337, s5x338, s5x339, s5x340, s5x341, s5x342, s5x343, s5x344, s5x345, s5x346, s5x347, s5x348, s5x349, s5x350, s5x351, s5x352, s5x353, s5x354, s5x355, s5x356, s5x357, s5x358]
    (moreKids b5x24 (moreKids b5x45 (moreKids b5x70 (moreKids b5x107 (moreKids b5x119 (moreKids b5x132 (moreKids b5x153 (moreKids b5x166 (moreKids b5x179 (moreKids b5x237 (moreKids b5x244 (moreKids b5x253 (moreKids b5x260 (moreKids b5x271 (moreKids b5x280 (moreKids b5x283 (moreKids b5x293 (moreKids b5x298 (moreKids b5x309 (moreKids b5x337 (moreKids b5x338 (moreKids b5x339 (moreKids b5x340 (moreKids b5x341 (moreKids b5x342 (moreKids b5x343 (moreKids b5x344 (moreKids b5x345 (moreKids b5x346 (moreKids b5x347 (moreKids b5x348 (moreKids b5x349 (moreKids b5x350 (moreKids b5x351 (moreKids b5x352 (moreKids b5x353 (moreKids b5x354 (moreKids b5x355 (moreKids b5x356 (moreKids b5x357 (moreKids b5x358 (noKids 5))))))))))))))))))))))))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x33 : loses 6 s6x33 :=
  certify 5 s6x33 [s5x10, s5x37, s5x40, s5x45, s5x46, s5x70, s5x98, s5x120, s5x133, s5x166, s5x167, s5x179, s5x245, s5x260, s5x261, s5x271, s5x284, s5x298, s5x299, s5x309, s5x316, s5x319, s5x320, s5x329, s5x339, s5x340, s5x359, s5x360, s5x361, s5x362, s5x363, s5x364, s5x365, s5x366, s5x367, s5x368, s5x369, s5x370, s5x371]
    (moreKids b5x10 (moreKids b5x37 (moreKids b5x40 (moreKids b5x45 (moreKids b5x46 (moreKids b5x70 (moreKids b5x98 (moreKids b5x120 (moreKids b5x133 (moreKids b5x166 (moreKids b5x167 (moreKids b5x179 (moreKids b5x245 (moreKids b5x260 (moreKids b5x261 (moreKids b5x271 (moreKids b5x284 (moreKids b5x298 (moreKids b5x299 (moreKids b5x309 (moreKids b5x316 (moreKids b5x319 (moreKids b5x320 (moreKids b5x329 (moreKids b5x339 (moreKids b5x340 (moreKids b5x359 (moreKids b5x360 (moreKids b5x361 (moreKids b5x362 (moreKids b5x363 (moreKids b5x364 (moreKids b5x365 (moreKids b5x366 (moreKids b5x367 (moreKids b5x368 (moreKids b5x369 (moreKids b5x370 (moreKids b5x371 (noKids 5))))))))))))))))))))))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x34 : loses 6 s6x34 :=
  certify 5 s6x34 [s5x26, s5x45, s5x47, s5x70, s5x121, s5x134, s5x166, s5x168, s5x179, s5x188, s5x207, s5x227, s5x246, s5x260, s5x262, s5x271, s5x285, s5x298, s5x300, s5x309, s5x339, s5x340, s5x372, s5x373, s5x374, s5x375, s5x376, s5x377, s5x378, s5x379, s5x380, s5x381, s5x382, s5x383, s5x384, s5x385, s5x386, s5x387, s5x388]
    (moreKids b5x26 (moreKids b5x45 (moreKids b5x47 (moreKids b5x70 (moreKids b5x121 (moreKids b5x134 (moreKids b5x166 (moreKids b5x168 (moreKids b5x179 (moreKids b5x188 (moreKids b5x207 (moreKids b5x227 (moreKids b5x246 (moreKids b5x260 (moreKids b5x262 (moreKids b5x271 (moreKids b5x285 (moreKids b5x298 (moreKids b5x300 (moreKids b5x309 (moreKids b5x339 (moreKids b5x340 (moreKids b5x372 (moreKids b5x373 (moreKids b5x374 (moreKids b5x375 (moreKids b5x376 (moreKids b5x377 (moreKids b5x378 (moreKids b5x379 (moreKids b5x380 (moreKids b5x381 (moreKids b5x382 (moreKids b5x383 (moreKids b5x384 (moreKids b5x385 (moreKids b5x386 (moreKids b5x387 (moreKids b5x388 (noKids 5))))))))))))))))))))))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x35 : loses 6 s6x35 :=
  certify 5 s6x35 [s5x0, s5x1, s5x3, s5x5, s5x7, s5x9, s5x46, s5x47, s5x98, s5x167, s5x168, s5x227, s5x261, s5x262, s5x299, s5x300, s5x321, s5x324, s5x336, s5x359, s5x372, s5x389, s5x390, s5x391, s5x392]
    (moreKids b5x0 (moreKids b5x1 (moreKids b5x3 (moreKids b5x5 (moreKids b5x7 (moreKids b5x9 (moreKids b5x46 (moreKids b5x47 (moreKids b5x98 (moreKids b5x167 (moreKids b5x168 (moreKids b5x227 (moreKids b5x261 (moreKids b5x262 (moreKids b5x299 (moreKids b5x300 (moreKids b5x321 (moreKids b5x324 (moreKids b5x336 (moreKids b5x359 (moreKids b5x372 (moreKids b5x389 (moreKids b5x390 (moreKids b5x391 (moreKids b5x392 (noKids 5))))))))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x36 : loses 6 s6x36 :=
  certify 5 s6x36 [s5x0, s5x1, s5x3, s5x5, s5x7, s5x9, s5x360, s5x393, s5x394, s5x395, s5x396]
    (moreKids b5x0 (moreKids b5x1 (moreKids b5x3 (moreKids b5x5 (moreKids b5x7 (moreKids b5x9 (moreKids b5x360 (moreKids b5x393 (moreKids b5x394 (moreKids b5x395 (moreKids b5x396 (noKids 5))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x37 : loses 6 s6x37 :=
  certify 5 s6x37 [s5x38, s5x41, s5x49, s5x99, s5x122, s5x136, s5x169, s5x198, s5x217, s5x286, s5x301, s5x317, s5x322, s5x331, s5x361, s5x362, s5x389, s5x392, s5x397, s5x398, s5x399, s5x400, s5x401, s5x402]
    (moreKids b5x38 (moreKids b5x41 (moreKids b5x49 (moreKids b5x99 (moreKids b5x122 (moreKids b5x136 (moreKids b5x169 (moreKids b5x198 (moreKids b5x217 (moreKids b5x286 (moreKids b5x301 (moreKids b5x317 (moreKids b5x322 (moreKids b5x331 (moreKids b5x361 (moreKids b5x362 (moreKids b5x389 (moreKids b5x392 (moreKids b5x397 (moreKids b5x398 (moreKids b5x399 (moreKids b5x400 (moreKids b5x401 (moreKids b5x402 (noKids 5)))))))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x38 : loses 6 s6x38 :=
  certify 5 s6x38 [s5x28, s5x50, s5x123, s5x137, s5x170, s5x199, s5x218, s5x254, s5x272, s5x287, s5x302, s5x352, s5x387, s5x403, s5x404, s5x405, s5x406, s5x407, s5x408, s5x409, s5x410, s5x411]
    (moreKids b5x28 (moreKids b5x50 (moreKids b5x123 (moreKids b5x137 (moreKids b5x170 (moreKids b5x199 (moreKids b5x218 (moreKids b5x254 (moreKids b5x272 (moreKids b5x287 (moreKids b5x302 (moreKids b5x352 (moreKids b5x387 (moreKids b5x403 (moreKids b5x404 (moreKids b5x405 (moreKids b5x406 (moreKids b5x407 (moreKids b5x408 (moreKids b5x409 (moreKids b5x410 (moreKids b5x411 (noKids 5)))))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x39 : loses 6 s6x39 :=
  certify 5 s6x39 [s5x0, s5x1, s5x3, s5x5, s5x7, s5x9, s5x49, s5x50, s5x99, s5x169, s5x170, s5x217, s5x218, s5x272, s5x301, s5x302, s5x363, s5x370, s5x397, s5x403, s5x412]
    (moreKids b5x0 (moreKids b5x1 (moreKids b5x3 (moreKids b5x5 (moreKids b5x7 (moreKids b5x9 (moreKids b5x49 (moreKids b5x50 (moreKids b5x99 (moreKids b5x169 (moreKids b5x170 (moreKids b5x217 (moreKids b5x218 (moreKids b5x272 (moreKids b5x301 (moreKids b5x302 (moreKids b5x363 (moreKids b5x370 (moreKids b5x397 (moreKids b5x403 (moreKids b5x412 (noKids 5))))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x40 : loses 6 s6x40 :=
  certify 5 s6x40 [s5x0, s5x1, s5x3, s5x5, s5x7, s5x9, s5x364, s5x413, s5x414, s5x415, s5x416]
    (moreKids b5x0 (moreKids b5x1 (moreKids b5x3 (moreKids b5x5 (moreKids b5x7 (moreKids b5x9 (moreKids b5x364 (moreKids b5x413 (moreKids b5x414 (moreKids b5x415 (moreKids b5x416 (noKids 5))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x41 : loses 6 s6x41 :=
  certify 5 s6x41 [s5x0, s5x1, s5x3, s5x5, s5x7, s5x9, s5x323, s5x365, s5x398, s5x417]
    (moreKids b5x0 (moreKids b5x1 (moreKids b5x3 (moreKids b5x5 (moreKids b5x7 (moreKids b5x9 (moreKids b5x323 (moreKids b5x365 (moreKids b5x398 (moreKids b5x417 (noKids 5)))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x42 : loses 6 s6x42 :=
  certify 5 s6x42 [s5x0, s5x1, s5x3, s5x5, s5x7, s5x9, s5x373, s5x418, s5x419, s5x420, s5x421, s5x422]
    (moreKids b5x0 (moreKids b5x1 (moreKids b5x3 (moreKids b5x5 (moreKids b5x7 (moreKids b5x9 (moreKids b5x373 (moreKids b5x418 (moreKids b5x419 (moreKids b5x420 (moreKids b5x421 (moreKids b5x422 (noKids 5)))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x43 : loses 6 s6x43 :=
  certify 5 s6x43 [s5x29, s5x55, s5x86, s5x124, s5x208, s5x229, s5x248, s5x265, s5x288, s5x303, s5x324, s5x374, s5x376, s5x390, s5x399, s5x404, s5x423, s5x424, s5x425, s5x426, s5x427]
    (moreKids b5x29 (moreKids b5x55 (moreKids b5x86 (moreKids b5x124 (moreKids b5x208 (moreKids b5x229 (moreKids b5x248 (moreKids b5x265 (moreKids b5x288 (moreKids b5x303 (moreKids b5x324 (moreKids b5x374 (moreKids b5x376 (moreKids b5x390 (moreKids b5x399 (moreKids b5x404 (moreKids b5x423 (moreKids b5x424 (moreKids b5x425 (moreKids b5x426 (moreKids b5x427 (noKids 5))))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x44 : loses 6 s6x44 :=
  certify 5 s6x44 [s5x0, s5x1, s5x3, s5x5, s5x7, s5x9, s5x55, s5x86, s5x229, s5x265, s5x303, s5x375, s5x423, s5x428, s5x429]
    (moreKids b5x0 (moreKids b5x1 (moreKids b5x3 (moreKids b5x5 (moreKids b5x7 (moreKids b5x9 (moreKids b5x55 (moreKids b5x86 (moreKids b5x229 (moreKids b5x265 (moreKids b5x303 (moreKids b5x375 (moreKids b5x423 (moreKids b5x428 (moreKids b5x429 (noKids 5))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x45 : loses 6 s6x45 :=
  certify 5 s6x45 [s5x0, s5x1, s5x3, s5x5, s5x7, s5x9, s5x344, s5x405, s5x430, s5x431, s5x432, s5x433, s5x434]
    (moreKids b5x0 (moreKids b5x1 (moreKids b5x3 (moreKids b5x5 (moreKids b5x7 (moreKids b5x9 (moreKids b5x344 (moreKids b5x405 (moreKids b5x430 (moreKids b5x431 (moreKids b5x432 (moreKids b5x433 (moreKids b5x434 (noKids 5))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x46 : loses 6 s6x46 :=
  certify 5 s6x46 [s5x30, s5x56, s5x87, s5x140, s5x141, s5x154, s5x156, s5x180, s5x201, s5x221, s5x289, s5x304, s5x330, s5x331, s5x345, s5x367, s5x378, s5x428, s5x429, s5x435, s5x436, s5x437, s5x438, s5x439]
    (moreKids b5x30 (moreKids b5x56 (moreKids b5x87 (moreKids b5x140 (moreKids b5x141 (moreKids b5x154 (moreKids b5x156 (moreKids b5x180 (moreKids b5x201 (moreKids b5x221 (moreKids b5x289 (moreKids b5x304 (moreKids b5x330 (moreKids b5x331 (moreKids b5x345 (moreKids b5x367 (moreKids b5x378 (moreKids b5x428 (moreKids b5x429 (moreKids b5x435 (moreKids b5x436 (moreKids b5x437 (moreKids b5x438 (moreKids b5x439 (noKids 5)))))))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x47 : loses 6 s6x47 :=
  certify 5 s6x47 [s5x0, s5x1, s5x3, s5x5, s5x7, s5x9, s5x56, s5x87, s5x142, s5x180, s5x221, s5x304, s5x346, s5x435, s5x440]
    (moreKids b5x0 (moreKids b5x1 (moreKids b5x3 (moreKids b5x5 (moreKids b5x7 (moreKids b5x9 (moreKids b5x56 (moreKids b5x87 (moreKids b5x142 (moreKids b5x180 (moreKids b5x221 (moreKids b5x304 (moreKids b5x346 (moreKids b5x435 (moreKids b5x440 (noKids 5))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x48 : loses 6 s6x48 :=
  certify 5 s6x48 [s5x0, s5x1, s5x3, s5x5, s5x7, s5x9, s5x347, s5x441, s5x442, s5x443, s5x444]
    (moreKids b5x0 (moreKids b5x1 (moreKids b5x3 (moreKids b5x5 (moreKids b5x7 (moreKids b5x9 (moreKids b5x347 (moreKids b5x441 (moreKids b5x442 (moreKids b5x443 (moreKids b5x444 (noKids 5))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x49 : loses 6 s6x49 :=
  certify 5 s6x49 [s5x31, s5x57, s5x88, s5x143, s5x144, s5x155, s5x157, s5x181, s5x202, s5x222, s5x249, s5x266, s5x348, s5x368, s5x379, s5x400, s5x406, s5x436, s5x437, s5x440, s5x445, s5x446, s5x447, s5x448, s5x449, s5x450]
    (moreKids b5x31 (moreKids b5x57 (moreKids b5x88 (moreKids b5x143 (moreKids b5x144 (moreKids b5x155 (moreKids b5x157 (moreKids b5x181 (moreKids b5x202 (moreKids b5x222 (moreKids b5x249 (moreKids b5x266 (moreKids b5x348 (moreKids b5x368 (moreKids b5x379 (moreKids b5x400 (moreKids b5x406 (moreKids b5x436 (moreKids b5x437 (moreKids b5x440 (moreKids b5x445 (moreKids b5x446 (moreKids b5x447 (moreKids b5x448 (moreKids b5x449 (moreKids b5x450 (noKids 5)))))))))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x50 : loses 6 s6x50 :=
  certify 5 s6x50 [s5x0, s5x1, s5x3, s5x5, s5x7, s5x9, s5x57, s5x88, s5x145, s5x181, s5x222, s5x266, s5x349, s5x438, s5x445, s5x451, s5x452, s5x453, s5x454]
    (moreKids b5x0 (moreKids b5x1 (moreKids b5x3 (moreKids b5x5 (moreKids b5x7 (moreKids b5x9 (moreKids b5x57 (moreKids b5x88 (moreKids b5x145 (moreKids b5x181 (moreKids b5x222 (moreKids b5x266 (moreKids b5x349 (moreKids b5x438 (moreKids b5x445 (moreKids b5x451 (moreKids b5x452 (moreKids b5x453 (moreKids b5x454 (noKids 5))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x51 : loses 6 s6x51 :=
  certify 5 s6x51 [s5x0, s5x1, s5x3, s5x5, s5x7, s5x9, s5x380, s5x455, s5x456, s5x457, s5x458]
    (moreKids b5x0 (moreKids b5x1 (moreKids b5x3 (moreKids b5x5 (moreKids b5x7 (moreKids b5x9 (moreKids b5x380 (moreKids b5x455 (moreKids b5x456 (moreKids b5x457 (moreKids b5x458 (noKids 5))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x52 : loses 6 s6x52 :=
  certify 5 s6x52 [s5x32, s5x60, s5x90, s5x127, s5x148, s5x172, s5x209, s5x210, s5x231, s5x290, s5x306, s5x326, s5x381, s5x382, s5x391, s5x392, s5x422, s5x424, s5x429, s5x447, s5x459, s5x460, s5x461, s5x462]
    (moreKids b5x32 (moreKids b5x60 (moreKids b5x90 (moreKids b5x127 (moreKids b5x148 (moreKids b5x172 (moreKids b5x209 (moreKids b5x210 (moreKids b5x231 (moreKids b5x290 (moreKids b5x306 (moreKids b5x326 (moreKids b5x381 (moreKids b5x382 (moreKids b5x391 (moreKids b5x392 (moreKids b5x422 (moreKids b5x424 (moreKids b5x429 (moreKids b5x447 (moreKids b5x459 (moreKids b5x460 (moreKids b5x461 (moreKids b5x462 (noKids 5)))))))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x53 : loses 6 s6x53 :=
  certify 5 s6x53 [s5x33, s5x61, s5x91, s5x128, s5x149, s5x173, s5x204, s5x255, s5x274, s5x291, s5x307, s5x327, s5x352, s5x370, s5x407, s5x409, s5x412, s5x434, s5x448, s5x463, s5x464, s5x465]
    (moreKids b5x33 (moreKids b5x61 (moreKids b5x91 (moreKids b5x128 (moreKids b5x149 (moreKids b5x173 (moreKids b5x204 (moreKids b5x255 (moreKids b5x274 (moreKids b5x291 (moreKids b5x307 (moreKids b5x327 (moreKids b5x352 (moreKids b5x370 (moreKids b5x407 (moreKids b5x409 (moreKids b5x412 (moreKids b5x434 (moreKids b5x448 (moreKids b5x463 (moreKids b5x464 (moreKids b5x465 (noKids 5)))))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x54 : loses 6 s6x54 :=
  certify 5 s6x54 [s5x0, s5x1, s5x3, s5x5, s5x7, s5x9, s5x60, s5x61, s5x90, s5x91, s5x172, s5x173, s5x231, s5x274, s5x306, s5x307, s5x383, s5x387, s5x408, s5x459, s5x463]
    (moreKids b5x0 (moreKids b5x1 (moreKids b5x3 (moreKids b5x5 (moreKids b5x7 (moreKids b5x9 (moreKids b5x60 (moreKids b5x61 (moreKids b5x90 (moreKids b5x91 (moreKids b5x172 (moreKids b5x173 (moreKids b5x231 (moreKids b5x274 (moreKids b5x306 (moreKids b5x307 (moreKids b5x383 (moreKids b5x387 (moreKids b5x408 (moreKids b5x459 (moreKids b5x463 (noKids 5))))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x55 : loses 6 s6x55 :=
  certify 5 s6x55 [s5x0, s5x1, s5x3, s5x5, s5x7, s5x9, s5x384, s5x466, s5x467, s5x468, s5x469]
    (moreKids b5x0 (moreKids b5x1 (moreKids b5x3 (moreKids b5x5 (moreKids b5x7 (moreKids b5x9 (moreKids b5x384 (moreKids b5x466 (moreKids b5x467 (moreKids b5x468 (moreKids b5x469 (noKids 5))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x56 : loses 6 s6x56 :=
  certify 5 s6x56 [s5x0, s5x1, s5x3, s5x5, s5x7, s5x9, s5x385, s5x425, s5x461, s5x470]
    (moreKids b5x0 (moreKids b5x1 (moreKids b5x3 (moreKids b5x5 (moreKids b5x7 (moreKids b5x9 (moreKids b5x385 (moreKids b5x425 (moreKids b5x461 (moreKids b5x470 (noKids 5)))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x57 : loses 6 s6x57 :=
  certify 5 s6x57 [s5x34, s5x63, s5x94, s5x129, s5x150, s5x175, s5x205, s5x224, s5x294, s5x311, s5x328, s5x356, s5x371, s5x388, s5x427, s5x453, s5x471, s5x472, s5x473, s5x474, s5x475, s5x476, s5x477, s5x478, s5x479, s5x480, s5x481, s5x482, s5x483]
    (moreKids b5x34 (moreKids b5x63 (moreKids b5x94 (moreKids b5x129 (moreKids b5x150 (moreKids b5x175 (moreKids b5x205 (moreKids b5x224 (moreKids b5x294 (moreKids b5x311 (moreKids b5x328 (moreKids b5x356 (moreKids b5x371 (moreKids b5x388 (moreKids b5x427 (moreKids b5x453 (moreKids b5x471 (moreKids b5x472 (moreKids b5x473 (moreKids b5x474 (moreKids b5x475 (moreKids b5x476 (moreKids b5x477 (moreKids b5x478 (moreKids b5x479 (moreKids b5x480 (moreKids b5x481 (moreKids b5x482 (moreKids b5x483 (noKids 5))))))))))))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x58 : loses 6 s6x58 :=
  certify 5 s6x58 [s5x0, s5x1, s5x3, s5x5, s5x7, s5x9, s5x63, s5x94, s5x175, s5x224, s5x311, s5x357, s5x474, s5x484, s5x485, s5x486, s5x487]
    (moreKids b5x0 (moreKids b5x1 (moreKids b5x3 (moreKids b5x5 (moreKids b5x7 (moreKids b5x9 (moreKids b5x63 (moreKids b5x94 (moreKids b5x175 (moreKids b5x224 (moreKids b5x311 (moreKids b5x357 (moreKids b5x474 (moreKids b5x484 (moreKids b5x485 (moreKids b5x486 (moreKids b5x487 (noKids 5))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x59 : loses 6 s6x59 :=
  certify 5 s6x59 [s5x0, s5x1, s5x3, s5x5, s5x7, s5x9, s5x358, s5x411, s5x465, s5x488]
    (moreKids b5x0 (moreKids b5x1 (moreKids b5x3 (moreKids b5x5 (moreKids b5x7 (moreKids b5x9 (moreKids b5x358 (moreKids b5x411 (moreKids b5x465 (moreKids b5x488 (noKids 5)))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x0 : loses 7 s7x0 :=
  certify 6 s7x0 [s6x0, s6x1, s6x2, s6x3, s6x4, s6x5, s6x6, s6x7, s6x8, s6x9, s6x10, s6x11, s6x12, s6x13, s6x14, s6x15, s6x16, s6x17, s6x18, s6x19, s6x20, s6x21, s6x22, s6x23, s6x24, s6x25, s6x26, s6x27, s6x28, s6x29, s6x30, s6x31, s6x32, s6x33, s6x34, s6x35, s6x36, s6x37, s6x38, s6x39, s6x40, s6x41, s6x42, s6x43, s6x44, s6x45, s6x46, s6x47, s6x48, s6x49, s6x50, s6x51, s6x52, s6x53, s6x54, s6x55, s6x56, s6x57, s6x58, s6x59]
    (moreKids b6x0 (moreKids b6x1 (moreKids b6x2 (moreKids b6x3 (moreKids b6x4 (moreKids b6x5 (moreKids b6x6 (moreKids b6x7 (moreKids b6x8 (moreKids b6x9 (moreKids b6x10 (moreKids b6x11 (moreKids b6x12 (moreKids b6x13 (moreKids b6x14 (moreKids b6x15 (moreKids b6x16 (moreKids b6x17 (moreKids b6x18 (moreKids b6x19 (moreKids b6x20 (moreKids b6x21 (moreKids b6x22 (moreKids b6x23 (moreKids b6x24 (moreKids b6x25 (moreKids b6x26 (moreKids b6x27 (moreKids b6x28 (moreKids b6x29 (moreKids b6x30 (moreKids b6x31 (moreKids b6x32 (moreKids b6x33 (moreKids b6x34 (moreKids b6x35 (moreKids b6x36 (moreKids b6x37 (moreKids b6x38 (moreKids b6x39 (moreKids b6x40 (moreKids b6x41 (moreKids b6x42 (moreKids b6x43 (moreKids b6x44 (moreKids b6x45 (moreKids b6x46 (moreKids b6x47 (moreKids b6x48 (moreKids b6x49 (moreKids b6x50 (moreKids b6x51 (moreKids b6x52 (moreKids b6x53 (moreKids b6x54 (moreKids b6x55 (moreKids b6x56 (moreKids b6x57 (moreKids b6x58 (moreKids b6x59 (noKids 6)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
end TwoLit2114967

namespace TwoLit2114967
theorem lower : ¬(∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧
    C.size ≤ 7 ∧ Spec C) :=
  initialLoss [s7x0]
    (moreKids b7x0 (noKids 7))
    (by decide +kernel)


end TwoLit2114967

end PEqualNP.Outside.L_meta_100207

theorem PEqualNP.Outside.L_meta_100207 : (¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 7 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2114967 : ℕ).testBit (6 * min i.val j.val + max i.val j.val))) :=
  PEqualNP.Outside.L_meta_100207.TwoLit2114967.lower
