import Mathlib.Data.List.GetD
import Mathlib.Tactic.Convert
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_100241.Minor

namespace TwoLit8721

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

abbrev W := BitVec 88

def ops (x y : W) : List W := [x &&& y, x ||| y, ~~~x, ~~~y]

def sep (x : W) : BitVec 44 := ((x >>> 44) ^^^ x).setWidth 44

def cuts (ws : List W) : BitVec 44 := ws.foldr (fun w v => sep w ||| v) 0

def goal : W := (-1 : BitVec 44) ++ (0 : BitVec 44)

def singles {α : Type} : List α → List (α × List α)
  | [] => []
  | a :: rest => (a, rest) :: (singles rest).map (fun (b, bs) => (b, a :: bs))

def pairs {α : Type} : List α → List (α × α × List α)
  | [] => []
  | a :: rest => (singles rest).map (fun (b, bs) => (a, b, bs)) ++
      (pairs rest).map (fun (b, c, bs) => (b, c, a :: bs))

def rawInputs : List W :=
  [0x3fffff00e01c03807, 0x1ffc000000720e41c839, 0xffe000000001a4348690d2, 0xffe00000000648c9192324, 0x1fffff800d01a0340680]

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

def differs (i : Fin 44) (w : W) : Prop :=
  w.getLsbD (44 + i.val) ≠ w.getLsbD i.val

theorem ops_differs (i : Fin 44) (a b : W) (z : W) (hz : z ∈ basicOps a b)
    (hd : differs i z) : differs i a ∨ differs i b := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  unfold differs at hd ⊢
  have h₁ : 44 + i.val < 88 := by omega
  have h₂ : i.val < 88 := by omega
  rcases hz with rfl | rfl | rfl | rfl <;> revert hd <;>
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, h₁, h₂, decide_true, Bool.true_and] <;>
    cases a.getLsbD (44 + i.val) <;> cases a.getLsbD i.val <;>
    cases b.getLsbD (44 + i.val) <;> cases b.getLsbD i.val <;> simp

theorem goal_differs : ∀ i : Fin 44, differs i goal := by
  unfold differs
  decide

theorem cuts_spec (ws : List W) (i : Fin 44) :
    (cuts ws).getLsbD i.val = true ↔ ∃ w ∈ ws, differs i w := by
  induction ws with
  | nil => simp [cuts]
  | cons a rest ih =>
    change (sep a ||| cuts rest).getLsbD i.val = true ↔ _
    rw [BitVec.getLsbD_or, Bool.or_eq_true, ih]
    have hi : i.val < 88 := by omega
    simp [sep, i.isLt, differs, hi, Nat.add_comm]

theorem cuts_full {k : ℕ} {ws : List W} (h : live basicOps goal k ws.toFinset) :
    cuts ws = -1 := by
  apply BitVec.eq_of_getElem_eq
  intro j hj
  have hw := live_separates (differs ⟨j, hj⟩) (goal_differs ⟨j, hj⟩) (ops_differs ⟨j, hj⟩) h
  have hbit := (cuts_spec ws ⟨j, hj⟩).mpr (by simpa using hw)
  change (cuts ws)[j] = (BitVec.allOnes 44)[j]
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
  z == 0 || z == BitVec.allOnes 88 || w.any (fun u => z == u ||
    w.any (fun v => z == (u &&& v) || z == (u ||| v)))

private def possible (w : List W) (z : W) : Bool :=
  oldPossible w z || w.any (fun a => z == ~~~a)

private def bit (k : Fin 88) (z : W) : Bool := z[k.val]

private theorem read_bit (w : List W) (i : ℕ) (k : Fin 88) :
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
    · exact ⟨BitVec.allOnes 88, by simp [possible, oldPossible], by simp [step, GateOp.eval, bit]; decide⟩
    · exact ⟨0, by simp [possible, oldPossible], by simp [step, GateOp.eval, bit]⟩
    · exact ⟨BitVec.allOnes 88, by simp [possible, oldPossible], by simp [step, GateOp.eval, bit]; decide⟩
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
  ∀ u ∈ w, u = 0 ∨ u = BitVec.allOnes 88 ∨ u ∈ available

theorem classifyOld {available : Finset W} {ws : List W} (hw : represents available ws)
    {z : W} (hz : oldPossible ws z) :
    z = 0 ∨ z = BitVec.allOnes 88 ∨ z ∈ available ∨
      ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧ z ∈ basicOps a b := by
  have lift {t : W} (h : t = 0 ∨ t = BitVec.allOnes 88 ∨ t ∈ available) :
      t = 0 ∨ t = BitVec.allOnes 88 ∨ t ∈ available ∨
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
    z = 0 ∨ z = BitVec.allOnes 88 ∨ z ∈ available ∨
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
      · exact False.elim ((by decide : goal ≠ BitVec.allOnes 88) h)
      · exact h
  | cons g gs ih =>
    obtain ⟨z, hz, hstep⟩ := gate_table w w (fun _ h => h) g (hg g (by simp))
    have fn := ih (fun g' h => hg g' (by simp [h])) (w ++ [z])
    have he' : ∀ k, (gs.foldl step ((w ++ [z]).map (bit k))).getD out false = bit k goal := by
      intro k; simpa only [List.foldl_cons, hstep] using he k
    have appendOK (h : z = 0 ∨ z = BitVec.allOnes 88 ∨ z ∈ av) : represents av (w ++ [z]) := by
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

def A (u v : Fin 5) : Bool := (8721 : ℕ).testBit (5 * min u.val v.val + max u.val v.val)

def input (i j : Fin 5) := List.ofFn fun k : Fin 5 => decide (k=i ∨ k=j)

def Spec (C : Circuit) := ∀ i j, C.eval (input i j)=A i j

def posL : List (Fin 5 × Fin 5) :=
  [(0, 0), (0, 4), (1, 4), (2, 3)]

def negL : List (Fin 5 × Fin 5) :=
  [(0, 1), (0, 2), (0, 3), (1, 1), (1, 2), (1, 3), (2, 2), (2, 4), (3, 3), (3, 4), (4, 4)]

def samp (k : Fin 88) : Fin 5 × Fin 5 :=
  if k.val < 44 then negL.getD (k.val % 11) (0, 0) else posL.getD ((k.val - 44) / 11) (0, 0)

theorem input_rows : ∀ k : Fin 88,
    rawInputs.map (bit k) = input (samp k).1 (samp k).2 := by
  decide +kernel

theorem goal_rows : ∀ k : Fin 88, bit k goal = A (samp k).1 (samp k).2 := by
  decide +kernel

theorem rows_eval (C : Circuit) (hr : Spec C) (k : Fin 88) :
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

end TwoLit8721

namespace TwoLit8721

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

end TwoLit8721

namespace TwoLit8721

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

end TwoLit8721

namespace TwoLit8721
def w0 : W := 0x0
def w2 : W := 0x200400801
def w4 : W := 0x400801002
def w6 : W := 0x600c01803
def w8 : W := 0x801002004
def w10 : W := 0xa01402805
def w12 : W := 0xc01803006
def w15 : W := 0x7ff00e01c03807
def w16 : W := 0x3ff80000000000000
def w18 : W := 0x3ff80000200400801
def w20 : W := 0x3ff80000400801002
def w23 : W := 0x3fffff00600c01803
def w24 : W := 0x3ff80000801002004
def w27 : W := 0x3fffff00a01402805
def w29 : W := 0x3fffff00c01803006
def w31 : W := 0x3fffff00e01c03807
def w64 : W := 0x2004008010
def w66 : W := 0x2204408811
def w68 : W := 0x2404809012
def w95 : W := 0x3fffff02e05c0b817
def w128 : W := 0x4008010020
def w130 : W := 0x4208410821
def w136 : W := 0x4809012024
def w159 : W := 0x3fffff04e09c13827
def w192 : W := 0x600c018030
def w226 : W := 0x720e41c839
def w256 : W := 0x1ffc0000000000000000
def w258 : W := 0x1ffc0000000200400801
def w272 : W := 0x1fffff80000000000000
def w287 : W := 0x1ffffffff00e01c03807
def w320 : W := 0x1ffc0000002004008010
def w354 : W := 0x1ffc000000320640c819
def w384 : W := 0x1ffc0000004008010020
def w418 : W := 0x1ffc000000520a414829
def w480 : W := 0x1ffc000000700e01c038
def w482 : W := 0x1ffc000000720e41c839
def w486 : W := 0x1ffc000000760ec1d83b
def w490 : W := 0x1ffc0000007a0f41e83d
def w498 : W := 0x1fffff8000720e41c839
def w511 : W := 0x1ffffffff07e0fc1f83f
def w615 : W := 0x7ff0b616c2d85b
def w1024 : W := 0xffe0000000000000000000
def w1028 : W := 0xffe0000000000400801002
def w1032 : W := 0xffe0000000000801002004
def w1055 : W := 0xffe003fffff00e01c03807
def w1088 : W := 0xffe0000000002004008010
def w1152 : W := 0xffe0000000004008010020
def w1506 : W := 0xfffffc000000720e41c839
def w1604 : W := 0xffe000000000a414829052
def w2048 : W := 0x10020040080
def w2052 : W := 0x10420841082
def w2064 : W := 0x3ff80010020040080
def w2079 : W := 0x3fffff10e21c43887
def w2112 : W := 0x12024048090
def w2304 : W := 0x1ffc0000010020040080
def w2530 : W := 0x1ffc000001722e45c8b9
def w2628 : W := 0x1a4348690d2
def w3072 : W := 0xffe0000000010020040080
def w3588 : W := 0xffe00000000184308610c2
def w3648 : W := 0xffe000000001a0340680d0
def w3652 : W := 0xffe000000001a4348690d2
def w3654 : W := 0xffe000000001a634c698d3
def w3660 : W := 0xffe000000001ac3586b0d6
def w3668 : W := 0xffe003ff8001a4348690d2
def w3679 : W := 0xffe003fffff1ae35c6b8d7
def w3780 : W := 0xffe000000001e43c8790f2
def w3908 : W := 0xfffffc000001a4348690d2
def w4070 : W := 0xfffffc000001f63ec7d8fb
def w4095 : W := 0xfffffffffff1fe3fc7f8ff
def w4267 : W := 0x7ff25a4b49692d
def w5256 : W := 0xffe0000000024849092124
def w5645 : W := 0xffe000007ff28c518a3146
def w5856 : W := 0xffe000000002f05e0bc178
def w5871 : W := 0xffe000007ff2fe5fcbf97f
def w5887 : W := 0xffe003fffff2fe5fcbf97f
def w6127 : W := 0xfffffc007ff2fe5fcbf97f
def w7919 : W := 0xffe000007ff3fe7fcff9ff
def w8192 : W := 0x40080100200
def w8200 : W := 0x40881102204
def w8208 : W := 0x3ff80040080100200
def w8223 : W := 0x3fffff40e81d03a07
def w8320 : W := 0x44088110220
def w8448 : W := 0x1ffc0000040080100200
def w8674 : W := 0x1ffc000004728e51ca39
def w9216 : W := 0xffe0000000040080100200
def w10240 : W := 0x500a0140280
def w11844 : W := 0xffe000000005a4b49692d2
def w12424 : W := 0x648c9192324
def w13320 : W := 0xffe00000000608c1182304
def w13440 : W := 0xffe00000000640c8190320
def w13448 : W := 0xffe00000000648c9192324
def w13450 : W := 0xffe0000000064ac9592b25
def w13452 : W := 0xffe0000000064cc9993326
def w13464 : W := 0xffe003ff800648c9192324
def w13471 : W := 0xffe003fffff64ec9d93b27
def w13512 : W := 0xffe00000000668cd19a334
def w13704 : W := 0xfffffc00000648c9192324
def w13802 : W := 0xfffffc0000067acf59eb3d
def w13823 : W := 0xfffffffffff67ecfd9fb3f
def w14063 : W := 0xffe000007ff6fedfdbfb7f
def w15496 : W := 0xffe00000000748e91d23a4
def w16076 : W := 0xffe000000007ecfd9fb3f6
def w16095 : W := 0xffe003fffff7eefddfbbf7
def w16366 : W := 0xfffffc000007feffdffbff
def w16691 : W := 0x1ffffffff81302604c09
def w18704 : W := 0x1fffff80090120240480
def w18965 : W := 0x3fffff98530a614c2
def w19296 : W := 0x1ffc000009b13626c4d8
def w19319 : W := 0x1ffffffff9b736e6dcdb
def w19327 : W := 0x1ffffffff9bf37e6fcdf
def w19447 : W := 0x1ffffffff9f73ee7dcfb
def w20343 : W := 0xfffffffffff9b736e6dcdb
def w24575 : W := 0xfffffffffffbff7feffdff
def w24848 : W := 0x1fffff800c0180300600
def w26640 : W := 0x3ff800d01a0340680
def w26880 : W := 0x1ffc00000d01a0340680
def w26896 : W := 0x1fffff800d01a0340680
def w26898 : W := 0x1fffff800d03a0740e81
def w26900 : W := 0x1fffff800d05a0b41682
def w26904 : W := 0x1fffff800d09a1342684
def w26911 : W := 0x1ffffffffd0fa1f43e87
def w26960 : W := 0x1fffff800d21a4348690
def w27024 : W := 0x1fffff800d41a83506a0
def w27122 : W := 0x1fffff800d73ae75ceb9
def w27135 : W := 0x1ffffffffd7faff5febf
def w27511 : W := 0x1ffffffffdb7b6f6dedb
def w27920 : W := 0xffffffff800d01a0340680
def w28500 : W := 0xffffffff800da5b4b696d2
def w28511 : W := 0xfffffffffffdafb5f6bed7
def w28662 : W := 0xffffffff800df7bef7defb
def w28697 : W := 0x3fffffe09c1382704
def w29088 : W := 0x1ffc00000e51ca394728
def w29115 : W := 0x1ffffffffe5bcb796f2d
def w29119 : W := 0x1ffffffffe5fcbf97f2f
def w29179 : W := 0x1ffffffffe7bcf79ef3d
def w30139 : W := 0xfffffffffffe5bcb796f2d
def w30719 : W := 0xfffffffffffeffdffbff7f
def w31163 : W := 0x1fffffffff5beb7d6fad
def w31743 : W := 0x1fffffffffffffffffff
def w32152 : W := 0xffffffff800f49e93d27a4
def w32159 : W := 0xffffffffffff4fe9fd3fa7
def w32250 : W := 0xffffffff800f7bef7defbd
def w32256 : W := 0xffe00000000f81f03e07c0
def w32285 : W := 0xffe003ffffff8df1be37c6
def w32287 : W := 0xffe003ffffff8ff1fe3fc7
def w32349 : W := 0xffe003ffffffadf5beb7d6
def w32413 : W := 0xffe003ffffffcdf9bf37e6
def w32511 : W := 0xffe003ffffffffffffffff
def w32541 : W := 0xffffffffffff8df1be37c6
def w32639 : W := 0xffffffffffffbff7feffdf
def w32703 : W := 0xffffffffffffdffbff7fef
def w32732 : W := 0xffffffff800fedfdbfb7f6
def w32736 : W := 0xfffffc00000ff1fe3fc7f8
def w32738 : W := 0xfffffc00000ff3fe7fcff9
def w32740 : W := 0xfffffc00000ff5febfd7fa
def w32744 : W := 0xfffffc00000ff9ff3fe7fc
def w32751 : W := 0xfffffc007fffffffffffff
def w32752 : W := 0xffffffff800ff1fe3fc7f8
def w32759 : W := 0xfffffffffffff7feffdffb
def w32763 : W := 0xfffffffffffffbff7feffd
def w32765 : W := 0xfffffffffffffdffbff7fe
def w32767 : W := 0xffffffffffffffffffffff
def s5x0 : List W := [w31, w482, w26896, w3652, w13448, w32765]
def s5x1 : List W := [w482, w26896, w3652, w13448, w32736]
def s5x2 : List W := [w2, w482, w26896, w3652, w13448, w32736]
def s5x3 : List W := [w31, w482, w26896, w3652, w13448, w32736]
def s5x4 : List W := [w31, w26896, w3652, w13448, w32285]
def s5x5 : List W := [w2, w31, w26896, w3652, w13448, w32285]
def s5x6 : List W := [w31, w482, w26896, w3652, w13448, w32285]
def s5x7 : List W := [w0, w31, w482, w26896, w3652, w13448]
def s5x8 : List W := [w31, w482, w26898, w3652, w13448]
def s5x9 : List W := [w2, w31, w482, w26898, w3652, w13448]
def s5x10 : List W := [w31, w482, w26896, w26898, w3652, w13448]
def s5x11 : List W := [w31, w482, w3652, w13448, w5871]
def s5x12 : List W := [w2, w31, w482, w3652, w13448, w5871]
def s5x13 : List W := [w31, w482, w26896, w3652, w13448, w5871]
def s5x14 : List W := [w31, w482, w26896, w3654, w13448]
def s5x15 : List W := [w2, w31, w482, w26896, w3654, w13448]
def s5x16 : List W := [w31, w482, w26896, w3652, w3654, w13448]
def s5x17 : List W := [w31, w482, w26896, w29115, w13448]
def s5x18 : List W := [w2, w31, w482, w26896, w29115, w13448]
def s5x19 : List W := [w31, w482, w26896, w29115, w3652, w13448]
def s5x20 : List W := [w31, w482, w26896, w3652, w13450]
def s5x21 : List W := [w2, w31, w482, w26896, w3652, w13450]
def s5x22 : List W := [w31, w482, w26896, w3652, w13448, w13450]
def s5x23 : List W := [w31, w482, w26896, w19319, w3652]
def s5x24 : List W := [w2, w31, w482, w26896, w19319, w3652]
def s5x25 : List W := [w31, w482, w26896, w19319, w3652, w13448]
def s5x26 : List W := [w2, w31, w26896, w511, w3652, w13448]
def s5x27 : List W := [w2, w482, w26896, w511, w3652, w13448]
def s5x28 : List W := [w2, w16, w482, w26896, w3652, w13448]
def s5x29 : List W := [w2, w31, w482, w26911, w3652, w13448]
def s5x30 : List W := [w2, w482, w26896, w3652, w13448, w3679]
def s5x31 : List W := [w2, w482, w26896, w3652, w13448, w13471]
def s5x32 : List W := [w2, w31, w256, w3652, w13448]
def s5x33 : List W := [w2, w31, w256, w482, w3652, w13448]
def s5x34 : List W := [w2, w31, w256, w26896, w3652, w13448]
def s5x35 : List W := [w2, w31, w482, w26896, w13448, w4070]
def s5x36 : List W := [w2, w31, w26896, w3652, w13448, w4070]
def s5x37 : List W := [w2, w31, w482, w26896, w3652, w13802]
def s5x38 : List W := [w2, w31, w26896, w3652, w13448, w13802]
def s5x39 : List W := [w2, w31, w482, w26896, w13448, w28500]
def s5x40 : List W := [w2, w31, w482, w3652, w13448, w28500]
def s5x41 : List W := [w2, w31, w482, w26896, w3652, w32152]
def s5x42 : List W := [w2, w31, w482, w3652, w13448, w32152]
def s5x43 : List W := [w256, w482, w511, w3652, w13448]
def s5x44 : List W := [w256, w482, w26896, w511, w3652, w13448]
def s5x45 : List W := [w26896, w27122, w511, w3652, w13448]
def s5x46 : List W := [w482, w26896, w27122, w511, w3652, w13448]
def s5x47 : List W := [w26896, w511, w3652, w13448, w32285]
def s5x48 : List W := [w482, w26896, w511, w3652, w13448, w32285]
def s5x49 : List W := [w482, w511, w3652, w13448, w5871]
def s5x50 : List W := [w482, w26896, w511, w3652, w13448, w5871]
def s5x51 : List W := [w482, w26896, w3652, w13448, w32256]
def s5x52 : List W := [w482, w26896, w511, w3652, w13448, w32256]
def s5x53 : List W := [w64, w482, w26896, w511, w3652, w13448]
def s5x54 : List W := [w26896, w511, w13448, w4070]
def s5x55 : List W := [w482, w26896, w511, w13448, w4070]
def s5x56 : List W := [w26896, w511, w3652, w13448, w4070]
def s5x57 : List W := [w482, w26896, w511, w3652, w13448, w4070]
def s5x58 : List W := [w482, w26896, w511, w29115, w13448]
def s5x59 : List W := [w482, w26896, w511, w29115, w3652, w13448]
def s5x60 : List W := [w128, w482, w26896, w511, w3652, w13448]
def s5x61 : List W := [w26896, w511, w3652, w13802]
def s5x62 : List W := [w482, w26896, w511, w3652, w13802]
def s5x63 : List W := [w26896, w511, w3652, w13448, w13802]
def s5x64 : List W := [w482, w26896, w511, w3652, w13448, w13802]
def s5x65 : List W := [w482, w26896, w511, w19319, w3652]
def s5x66 : List W := [w482, w26896, w511, w19319, w3652, w13448]
def s5x67 : List W := [w482, w272, w26896, w3652, w13448]
def s5x68 : List W := [w482, w272, w511, w3652, w13448]
def s5x69 : List W := [w482, w272, w26896, w511, w3652, w13448]
def s5x70 : List W := [w482, w26896, w511, w27135, w3652, w13448]
def s5x71 : List W := [w2048, w482, w26896, w511, w3652, w13448]
def s5x72 : List W := [w482, w26896, w511, w13448, w28500]
def s5x73 : List W := [w482, w511, w3652, w13448, w28500]
def s5x74 : List W := [w482, w26896, w511, w3652, w13448, w28500]
def s5x75 : List W := [w8192, w482, w26896, w511, w3652, w13448]
def s5x76 : List W := [w482, w26896, w511, w3652, w32152]
def s5x77 : List W := [w482, w511, w3652, w13448, w32152]
def s5x78 : List W := [w482, w26896, w511, w3652, w13448, w32152]
def s5x79 : List W := [w68, w482, w26896, w511, w3652, w13448]
def s5x80 : List W := [w482, w26896, w3652, w13448, w4095]
def s5x81 : List W := [w482, w26896, w511, w3652, w13448, w4095]
def s5x82 : List W := [w136, w482, w26896, w511, w3652, w13448]
def s5x83 : List W := [w482, w26896, w3652, w13448, w13823]
def s5x84 : List W := [w482, w26896, w511, w3652, w13448, w13823]
def s5x85 : List W := [w482, w26896, w511, w1024, w3652, w13448]
def s5x86 : List W := [w482, w26896, w511, w3652, w13448, w16076]
def s5x87 : List W := [w482, w26896, w511, w3652, w13448, w32736]
def s5x88 : List W := [w31, w26896, w511, w3652, w13448, w32285]
def s5x89 : List W := [w16, w482, w26896, w511, w3652, w13448]
def s5x90 : List W := [w31, w482, w511, w26911, w3652, w13448]
def s5x91 : List W := [w482, w26896, w511, w26911, w3652, w13448]
def s5x92 : List W := [w31, w482, w511, w3652, w13448, w5871]
def s5x93 : List W := [w31, w482, w26896, w3652, w13448, w32256]
def s5x94 : List W := [w4, w482, w26896, w511, w3652, w13448]
def s5x95 : List W := [w482, w26896, w511, w3652, w13448, w3679]
def s5x96 : List W := [w31, w482, w26896, w511, w29115, w13448]
def s5x97 : List W := [w8, w482, w26896, w511, w3652, w13448]
def s5x98 : List W := [w482, w26896, w511, w3652, w13448, w13471]
def s5x99 : List W := [w31, w482, w26896, w511, w19319, w3652]
def s5x100 : List W := [w31, w256, w482, w511, w3652, w13448]
def s5x101 : List W := [w31, w26896, w27122, w511, w3652, w13448]
def s5x102 : List W := [w31, w26896, w511, w13448, w4070]
def s5x103 : List W := [w31, w482, w26896, w511, w13448, w4070]
def s5x104 : List W := [w31, w26896, w511, w3652, w13448, w4070]
def s5x105 : List W := [w31, w26896, w511, w3652, w13802]
def s5x106 : List W := [w31, w482, w26896, w511, w3652, w13802]
def s5x107 : List W := [w31, w26896, w511, w3652, w13448, w13802]
def s5x108 : List W := [w31, w482, w272, w3652, w13448]
def s5x109 : List W := [w31, w482, w272, w26896, w3652, w13448]
def s5x110 : List W := [w31, w482, w272, w511, w3652, w13448]
def s5x111 : List W := [w31, w482, w26896, w27135, w3652, w13448]
def s5x112 : List W := [w31, w482, w26896, w511, w13448, w28500]
def s5x113 : List W := [w31, w482, w511, w3652, w13448, w28500]
def s5x114 : List W := [w31, w482, w26896, w511, w3652, w32152]
def s5x115 : List W := [w31, w482, w511, w3652, w13448, w32152]
def s5x116 : List W := [w68, w31, w482, w26896, w3652, w13448]
def s5x117 : List W := [w31, w482, w26896, w3652, w13448, w4095]
def s5x118 : List W := [w136, w31, w482, w26896, w3652, w13448]
def s5x119 : List W := [w31, w482, w26896, w3652, w13448, w13823]
def s5x120 : List W := [w256, w482, w3652, w13448, w32736]
def s5x121 : List W := [w256, w482, w26896, w3652, w13448, w32736]
def s5x122 : List W := [w482, w26896, w27122, w3652, w13448, w32736]
def s5x123 : List W := [w26896, w3652, w13448, w32285, w32736]
def s5x124 : List W := [w482, w26896, w3652, w13448, w32285, w32736]
def s5x125 : List W := [w482, w3652, w13448, w5871, w32736]
def s5x126 : List W := [w482, w26896, w3652, w13448, w5871, w32736]
def s5x127 : List W := [w64, w482, w26896, w3652, w13448, w32736]
def s5x128 : List W := [w482, w26896, w13448, w4070, w32736]
def s5x129 : List W := [w26896, w3652, w13448, w4070, w32736]
def s5x130 : List W := [w482, w26896, w3652, w13448, w4070, w32736]
def s5x131 : List W := [w482, w26896, w29115, w13448, w32736]
def s5x132 : List W := [w482, w26896, w29115, w3652, w13448, w32736]
def s5x133 : List W := [w128, w482, w26896, w3652, w13448, w32736]
def s5x134 : List W := [w482, w26896, w3652, w13802, w32736]
def s5x135 : List W := [w26896, w3652, w13448, w13802, w32736]
def s5x136 : List W := [w482, w26896, w3652, w13448, w13802, w32736]
def s5x137 : List W := [w482, w26896, w19319, w3652, w32736]
def s5x138 : List W := [w482, w26896, w19319, w3652, w13448, w32736]
def s5x139 : List W := [w480, w482, w26896, w3652, w13448, w32736]
def s5x140 : List W := [w482, w26896, w3652, w13448, w32738]
def s5x141 : List W := [w482, w26896, w3652, w13448, w32736, w32738]
def s5x142 : List W := [w31, w482, w26896, w3652, w13448]
def s5x143 : List W := [w2048, w482, w26896, w3652, w13448, w32736]
def s5x144 : List W := [w482, w26896, w13448, w32736, w28500]
def s5x145 : List W := [w482, w3652, w13448, w32736, w28500]
def s5x146 : List W := [w482, w26896, w3652, w13448, w32736, w28500]
def s5x147 : List W := [w8192, w482, w26896, w3652, w13448, w32736]
def s5x148 : List W := [w482, w26896, w3652, w32736, w32152]
def s5x149 : List W := [w482, w3652, w13448, w32736, w32152]
def s5x150 : List W := [w482, w26896, w3652, w13448, w32736, w32152]
def s5x151 : List W := [w482, w26880, w3652, w13448]
def s5x152 : List W := [w482, w26880, w26896, w3652, w13448]
def s5x153 : List W := [w482, w26880, w3652, w13448, w32736]
def s5x154 : List W := [w482, w26880, w26896, w3652, w13448, w32736]
def s5x155 : List W := [w482, w26896, w3652, w13448, w32736, w32752]
def s5x156 : List W := [w482, w26896, w1024, w3652, w13448, w32736]
def s5x157 : List W := [w482, w26896, w3652, w13448, w16076, w32736]
def s5x158 : List W := [w482, w26896, w3648, w3652, w13448, w32736]
def s5x159 : List W := [w482, w26896, w3652, w13448, w32740]
def s5x160 : List W := [w482, w26896, w3652, w13448, w32736, w32740]
def s5x161 : List W := [w482, w26896, w3652, w13440, w13448, w32736]
def s5x162 : List W := [w482, w26896, w3652, w13448, w32744]
def s5x163 : List W := [w482, w26896, w3652, w13448, w32736, w32744]
def s5x164 : List W := [w31, w26896, w3652, w13448, w32285, w32736]
def s5x165 : List W := [w16, w482, w26896, w3652, w13448, w32736]
def s5x166 : List W := [w482, w26911, w3652, w13448, w32736]
def s5x167 : List W := [w31, w482, w26911, w3652, w13448, w32736]
def s5x168 : List W := [w482, w26896, w26911, w3652, w13448, w32736]
def s5x169 : List W := [w31, w482, w3652, w13448, w5871, w32736]
def s5x170 : List W := [w4, w482, w26896, w3652, w13448, w32736]
def s5x171 : List W := [w482, w26896, w3652, w13448, w3679, w32736]
def s5x172 : List W := [w31, w482, w26896, w29115, w13448, w32736]
def s5x173 : List W := [w8, w482, w26896, w3652, w13448, w32736]
def s5x174 : List W := [w482, w26896, w3652, w13448, w13471, w32736]
def s5x175 : List W := [w31, w482, w26896, w19319, w3652, w32736]
def s5x176 : List W := [w0, w482, w26896, w3652, w13448, w32736]
def s5x177 : List W := [w31, w482, w26896, w3652, w13448, w32767]
def s5x178 : List W := [w482, w26896, w3652, w13448, w32736, w32767]
def s5x179 : List W := [w31, w256, w482, w3652, w13448, w32736]
def s5x180 : List W := [w31, w482, w26896, w13448, w4070, w32736]
def s5x181 : List W := [w31, w26896, w3652, w13448, w4070, w32736]
def s5x182 : List W := [w31, w482, w26896, w3652, w13802, w32736]
def s5x183 : List W := [w31, w26896, w3652, w13448, w13802, w32736]
def s5x184 : List W := [w31, w480, w482, w26896, w3652, w13448]
def s5x185 : List W := [w31, w482, w26896, w3652, w13448, w32738]
def s5x186 : List W := [w31, w482, w26896, w13448, w32736, w28500]
def s5x187 : List W := [w31, w482, w3652, w13448, w32736, w28500]
def s5x188 : List W := [w31, w482, w26896, w3652, w32736, w32152]
def s5x189 : List W := [w31, w482, w3652, w13448, w32736, w32152]
def s5x190 : List W := [w31, w482, w26880, w3652, w13448]
def s5x191 : List W := [w31, w482, w26880, w26896, w3652, w13448]
def s5x192 : List W := [w31, w482, w26880, w3652, w13448, w32736]
def s5x193 : List W := [w31, w482, w26896, w3652, w13448, w32752]
def s5x194 : List W := [w31, w482, w26896, w3648, w3652, w13448]
def s5x195 : List W := [w31, w482, w26896, w3652, w13448, w32740]
def s5x196 : List W := [w31, w482, w26896, w3652, w13440, w13448]
def s5x197 : List W := [w31, w482, w26896, w3652, w13448, w32744]
def s5x198 : List W := [w16, w26896, w3652, w13448, w32285]
def s5x199 : List W := [w16, w31, w26896, w3652, w13448, w32285]
def s5x200 : List W := [w31, w26911, w3652, w13448, w32285]
def s5x201 : List W := [w31, w26896, w26911, w3652, w13448, w32285]
def s5x202 : List W := [w31, w3652, w13448, w5871, w32285]
def s5x203 : List W := [w31, w26896, w3652, w13448, w5871, w32285]
def s5x204 : List W := [w4, w31, w26896, w3652, w13448, w32285]
def s5x205 : List W := [w26896, w3652, w13448, w3679, w32285]
def s5x206 : List W := [w31, w26896, w3652, w13448, w3679, w32285]
def s5x207 : List W := [w31, w26896, w29115, w13448, w32285]
def s5x208 : List W := [w31, w26896, w29115, w3652, w13448, w32285]
def s5x209 : List W := [w8, w31, w26896, w3652, w13448, w32285]
def s5x210 : List W := [w26896, w3652, w13448, w13471, w32285]
def s5x211 : List W := [w31, w26896, w3652, w13448, w13471, w32285]
def s5x212 : List W := [w31, w26896, w19319, w3652, w32285]
def s5x213 : List W := [w31, w26896, w19319, w3652, w13448, w32285]
def s5x214 : List W := [w29, w26896, w3652, w13448, w32285]
def s5x215 : List W := [w29, w31, w26896, w3652, w13448, w32285]
def s5x216 : List W := [w31, w26896, w3652, w13448, w32285, w32287]
def s5x217 : List W := [w2048, w31, w26896, w3652, w13448, w32285]
def s5x218 : List W := [w31, w26896, w13448, w32285, w28500]
def s5x219 : List W := [w31, w3652, w13448, w32285, w28500]
def s5x220 : List W := [w31, w26896, w3652, w13448, w32285, w28500]
def s5x221 : List W := [w8192, w31, w26896, w3652, w13448, w32285]
def s5x222 : List W := [w31, w26896, w3652, w32285, w32152]
def s5x223 : List W := [w31, w3652, w13448, w32285, w32152]
def s5x224 : List W := [w31, w26896, w3652, w13448, w32285, w32152]
def s5x225 : List W := [w26640, w31, w26896, w3652, w13448, w32285]
def s5x226 : List W := [w31, w3652, w13448, w32285, w32541]
def s5x227 : List W := [w31, w26896, w3652, w13448, w32285, w32541]
def s5x228 : List W := [w31, w26896, w1024, w3652, w13448, w32285]
def s5x229 : List W := [w31, w26896, w3652, w13448, w16076, w32285]
def s5x230 : List W := [w31, w26896, w3588, w13448, w32285]
def s5x231 : List W := [w31, w26896, w3588, w3652, w13448, w32285]
def s5x232 : List W := [w31, w26896, w3652, w13448, w32349]
def s5x233 : List W := [w31, w26896, w3652, w13448, w32285, w32349]
def s5x234 : List W := [w31, w26896, w3652, w13320, w32285]
def s5x235 : List W := [w31, w26896, w3652, w13320, w13448, w32285]
def s5x236 : List W := [w31, w26896, w3652, w13448, w32413]
def s5x237 : List W := [w31, w26896, w3652, w13448, w32285, w32413]
def s5x238 : List W := [w16, w482, w26896, w3652, w13448, w32285]
def s5x239 : List W := [w31, w482, w26911, w3652, w13448, w32285]
def s5x240 : List W := [w31, w482, w3652, w13448, w5871, w32285]
def s5x241 : List W := [w482, w26896, w3652, w13448, w3679, w32285]
def s5x242 : List W := [w31, w482, w26896, w29115, w13448, w32285]
def s5x243 : List W := [w482, w26896, w3652, w13448, w13471, w32285]
def s5x244 : List W := [w31, w482, w26896, w19319, w3652, w32285]
def s5x245 : List W := [w29, w482, w26896, w3652, w13448]
def s5x246 : List W := [w29, w31, w482, w26896, w3652, w13448]
def s5x247 : List W := [w29, w482, w26896, w3652, w13448, w32285]
def s5x248 : List W := [w31, w482, w26896, w3652, w13448, w32287]
def s5x249 : List W := [w31, w256, w3652, w13448, w32285]
def s5x250 : List W := [w31, w256, w482, w3652, w13448, w32285]
def s5x251 : List W := [w31, w256, w26896, w3652, w13448, w32285]
def s5x252 : List W := [w31, w26896, w27122, w3652, w13448, w32285]
def s5x253 : List W := [w64, w31, w26896, w3652, w13448, w32285]
def s5x254 : List W := [w31, w26896, w13448, w32285, w4070]
def s5x255 : List W := [w31, w482, w26896, w13448, w32285, w4070]
def s5x256 : List W := [w31, w26896, w3652, w13448, w32285, w4070]
def s5x257 : List W := [w128, w31, w26896, w3652, w13448, w32285]
def s5x258 : List W := [w31, w26896, w3652, w32285, w13802]
def s5x259 : List W := [w31, w482, w26896, w3652, w32285, w13802]
def s5x260 : List W := [w31, w26896, w3652, w13448, w32285, w13802]
def s5x261 : List W := [w0, w31, w26896, w3652, w13448, w32285]
def s5x262 : List W := [w31, w26896, w3652, w13448, w32285, w32767]
def s5x263 : List W := [w31, w482, w26896, w13448, w32285, w28500]
def s5x264 : List W := [w31, w482, w3652, w13448, w32285, w28500]
def s5x265 : List W := [w31, w482, w26896, w3652, w32285, w32152]
def s5x266 : List W := [w31, w482, w3652, w13448, w32285, w32152]
def s5x267 : List W := [w26640, w31, w482, w26896, w3652, w13448]
def s5x268 : List W := [w31, w482, w3652, w13448, w32541]
def s5x269 : List W := [w31, w482, w26896, w3652, w13448, w32541]
def s5x270 : List W := [w31, w482, w3652, w13448, w32285, w32541]
def s5x271 : List W := [w31, w482, w26896, w3588, w13448]
def s5x272 : List W := [w31, w482, w26896, w3588, w3652, w13448]
def s5x273 : List W := [w31, w482, w26896, w3588, w13448, w32285]
def s5x274 : List W := [w31, w482, w26896, w3652, w13448, w32349]
def s5x275 : List W := [w31, w482, w26896, w3652, w13320]
def s5x276 : List W := [w31, w482, w26896, w3652, w13320, w13448]
def s5x277 : List W := [w31, w482, w26896, w3652, w13320, w32285]
def s5x278 : List W := [w31, w482, w26896, w3652, w13448, w32413]
def s5x279 : List W := [w0, w16, w482, w26896, w3652, w13448]
def s5x280 : List W := [w498, w26896, w3652, w13448]
def s5x281 : List W := [w16, w498, w26896, w3652, w13448]
def s5x282 : List W := [w482, w498, w26896, w3652, w13448]
def s5x283 : List W := [w16, w482, w498, w26896, w3652, w13448]
def s5x284 : List W := [w482, w26896, w3652, w13448, w32751]
def s5x285 : List W := [w16, w482, w26896, w3652, w13448, w32751]
def s5x286 : List W := [w16, w482, w3652, w13448, w5871]
def s5x287 : List W := [w16, w482, w26896, w3652, w13448, w5871]
def s5x288 : List W := [w16, w482, w26896, w13448, w3668]
def s5x289 : List W := [w482, w26896, w3652, w13448, w3668]
def s5x290 : List W := [w16, w482, w26896, w3652, w13448, w3668]
def s5x291 : List W := [w16, w482, w26896, w29115, w13448]
def s5x292 : List W := [w16, w482, w26896, w29115, w3652, w13448]
def s5x293 : List W := [w16, w482, w26896, w3652, w13464]
def s5x294 : List W := [w482, w26896, w3652, w13448, w13464]
def s5x295 : List W := [w16, w482, w26896, w3652, w13448, w13464]
def s5x296 : List W := [w16, w482, w26896, w19319, w3652]
def s5x297 : List W := [w16, w482, w26896, w19319, w3652, w13448]
def s5x298 : List W := [w16, w256, w482, w26896, w3652, w13448]
def s5x299 : List W := [w16, w482, w26896, w27122, w3652, w13448]
def s5x300 : List W := [w64, w16, w482, w26896, w3652, w13448]
def s5x301 : List W := [w16, w482, w26896, w13448, w4070]
def s5x302 : List W := [w16, w26896, w3652, w13448, w4070]
def s5x303 : List W := [w16, w482, w26896, w3652, w13448, w4070]
def s5x304 : List W := [w128, w16, w482, w26896, w3652, w13448]
def s5x305 : List W := [w16, w482, w26896, w3652, w13802]
def s5x306 : List W := [w16, w26896, w3652, w13448, w13802]
def s5x307 : List W := [w16, w482, w26896, w3652, w13448, w13802]
def s5x308 : List W := [w2048, w16, w482, w26896, w3652, w13448]
def s5x309 : List W := [w16, w482, w26896, w13448, w28500]
def s5x310 : List W := [w16, w482, w3652, w13448, w28500]
def s5x311 : List W := [w16, w482, w26896, w3652, w13448, w28500]
def s5x312 : List W := [w8192, w16, w482, w26896, w3652, w13448]
def s5x313 : List W := [w16, w482, w26896, w3652, w32152]
def s5x314 : List W := [w16, w482, w3652, w13448, w32152]
def s5x315 : List W := [w16, w482, w26896, w3652, w13448, w32152]
def s5x316 : List W := [w16, w482, w26896, w1024, w3652, w13448]
def s5x317 : List W := [w16, w482, w26896, w3652, w13448, w16076]
def s5x318 : List W := [w31, w482, w26896, w3652, w13448, w32751]
def s5x319 : List W := [w31, w498, w26896, w3652, w13448]
def s5x320 : List W := [w16, w31, w498, w26896, w3652, w13448]
def s5x321 : List W := [w31, w482, w498, w26896, w3652, w13448]
def s5x322 : List W := [w16, w31, w482, w3652, w13448, w5871]
def s5x323 : List W := [w31, w482, w26896, w13448, w3668]
def s5x324 : List W := [w16, w31, w482, w26896, w13448, w3668]
def s5x325 : List W := [w31, w482, w26896, w3652, w13448, w3668]
def s5x326 : List W := [w16, w31, w482, w26896, w29115, w13448]
def s5x327 : List W := [w31, w482, w26896, w3652, w13464]
def s5x328 : List W := [w16, w31, w482, w26896, w3652, w13464]
def s5x329 : List W := [w31, w482, w26896, w3652, w13448, w13464]
def s5x330 : List W := [w16, w31, w482, w26896, w19319, w3652]
def s5x331 : List W := [w16, w31, w482, w26911, w3652, w13448]
def s5x332 : List W := [w16, w482, w26896, w26911, w3652, w13448]
def s5x333 : List W := [w4, w16, w482, w26896, w3652, w13448]
def s5x334 : List W := [w16, w482, w26896, w3652, w13448, w3679]
def s5x335 : List W := [w8, w16, w482, w26896, w3652, w13448]
def s5x336 : List W := [w16, w482, w26896, w3652, w13448, w13471]
def s5x337 : List W := [w16, w31, w256, w482, w3652, w13448]
def s5x338 : List W := [w16, w31, w482, w26896, w13448, w4070]
def s5x339 : List W := [w16, w31, w26896, w3652, w13448, w4070]
def s5x340 : List W := [w16, w31, w482, w26896, w3652, w13802]
def s5x341 : List W := [w16, w31, w26896, w3652, w13448, w13802]
def s5x342 : List W := [w16, w31, w482, w26896, w13448, w28500]
def s5x343 : List W := [w16, w31, w482, w3652, w13448, w28500]
def s5x344 : List W := [w16, w31, w482, w26896, w3652, w32152]
def s5x345 : List W := [w16, w31, w482, w3652, w13448, w32152]
def s5x346 : List W := [w31, w482, w3652, w5856, w13448]
def s5x347 : List W := [w31, w482, w26911, w3652, w5856, w13448]
def s5x348 : List W := [w4, w31, w482, w26911, w3652, w13448]
def s5x349 : List W := [w482, w26911, w3652, w13448, w3679]
def s5x350 : List W := [w31, w482, w26911, w3652, w13448, w3679]
def s5x351 : List W := [w31, w482, w26911, w29115, w13448]
def s5x352 : List W := [w31, w482, w26911, w29115, w3652, w13448]
def s5x353 : List W := [w8, w31, w482, w26911, w3652, w13448]
def s5x354 : List W := [w482, w26911, w3652, w13448, w13471]
def s5x355 : List W := [w31, w482, w26911, w3652, w13448, w13471]
def s5x356 : List W := [w31, w482, w19319, w26911, w3652]
def s5x357 : List W := [w31, w482, w19319, w26911, w3652, w13448]
def s5x358 : List W := [w31, w258, w3652, w13448]
def s5x359 : List W := [w31, w258, w482, w3652, w13448]
def s5x360 : List W := [w31, w258, w26911, w3652, w13448]
def s5x361 : List W := [w31, w258, w482, w26911, w3652, w13448]
def s5x362 : List W := [w31, w482, w26911, w27135, w3652, w13448]
def s5x363 : List W := [w64, w31, w482, w26911, w3652, w13448]
def s5x364 : List W := [w31, w482, w26911, w13448, w4070]
def s5x365 : List W := [w31, w26911, w3652, w13448, w4070]
def s5x366 : List W := [w31, w482, w26911, w3652, w13448, w4070]
def s5x367 : List W := [w128, w31, w482, w26911, w3652, w13448]
def s5x368 : List W := [w31, w482, w26911, w3652, w13802]
def s5x369 : List W := [w31, w26911, w3652, w13448, w13802]
def s5x370 : List W := [w31, w482, w26911, w3652, w13448, w13802]
def s5x371 : List W := [w2052, w31, w482, w26911, w3652, w13448]
def s5x372 : List W := [w31, w482, w3652, w13448, w28511]
def s5x373 : List W := [w31, w482, w26911, w3652, w13448, w28511]
def s5x374 : List W := [w8200, w31, w482, w26911, w3652, w13448]
def s5x375 : List W := [w31, w482, w3652, w13448, w32159]
def s5x376 : List W := [w31, w482, w26911, w3652, w13448, w32159]
def s5x377 : List W := [w31, w482, w26911, w1024, w3652, w13448]
def s5x378 : List W := [w31, w482, w26911, w3652, w13448, w16076]
def s5x379 : List W := [w31, w482, w26911, w3652, w13448, w5871]
def s5x380 : List W := [w31, w482, w26896, w3652, w5856, w13448]
def s5x381 : List W := [w482, w26896, w26911, w3652, w13448, w3679]
def s5x382 : List W := [w31, w482, w26896, w26911, w29115, w13448]
def s5x383 : List W := [w482, w26896, w26911, w3652, w13448, w13471]
def s5x384 : List W := [w31, w482, w26896, w19319, w26911, w3652]
def s5x385 : List W := [w31, w256, w482, w26911, w3652, w13448]
def s5x386 : List W := [w31, w482, w27122, w26911, w3652, w13448]
def s5x387 : List W := [w31, w258, w26896, w3652, w13448]
def s5x388 : List W := [w31, w258, w482, w26896, w3652, w13448]
def s5x389 : List W := [w31, w258, w26896, w26911, w3652, w13448]
def s5x390 : List W := [w31, w482, w26896, w26911, w13448, w4070]
def s5x391 : List W := [w31, w26896, w26911, w3652, w13448, w4070]
def s5x392 : List W := [w31, w482, w26896, w26911, w3652, w13802]
def s5x393 : List W := [w31, w26896, w26911, w3652, w13448, w13802]
def s5x394 : List W := [w2048, w31, w482, w26911, w3652, w13448]
def s5x395 : List W := [w31, w482, w26896, w26911, w13448, w28500]
def s5x396 : List W := [w31, w482, w26911, w3652, w13448, w28500]
def s5x397 : List W := [w8192, w31, w482, w26911, w3652, w13448]
def s5x398 : List W := [w31, w482, w26896, w26911, w3652, w32152]
def s5x399 : List W := [w31, w482, w26911, w3652, w13448, w32152]
def s5x400 : List W := [w2052, w31, w482, w26896, w3652, w13448]
def s5x401 : List W := [w31, w482, w26896, w3652, w13448, w28511]
def s5x402 : List W := [w8200, w31, w482, w26896, w3652, w13448]
def s5x403 : List W := [w31, w482, w26896, w3652, w13448, w32159]
def s5x404 : List W := [w4, w31, w482, w3652, w13448, w5871]
def s5x405 : List W := [w482, w3652, w13448, w5871, w3679]
def s5x406 : List W := [w31, w482, w3652, w13448, w5871, w3679]
def s5x407 : List W := [w31, w482, w29115, w13448, w5871]
def s5x408 : List W := [w31, w482, w29115, w3652, w13448, w5871]
def s5x409 : List W := [w8, w31, w482, w3652, w13448, w5871]
def s5x410 : List W := [w482, w3652, w13448, w5871, w13471]
def s5x411 : List W := [w31, w482, w3652, w13448, w5871, w13471]
def s5x412 : List W := [w31, w482, w19319, w3652, w5871]
def s5x413 : List W := [w31, w482, w19319, w3652, w13448, w5871]
def s5x414 : List W := [w15, w31, w482, w3652, w13448, w5871]
def s5x415 : List W := [w482, w3652, w13448, w5887]
def s5x416 : List W := [w31, w482, w3652, w13448, w5887]
def s5x417 : List W := [w482, w3652, w13448, w5871, w5887]
def s5x418 : List W := [w31, w482, w3652, w13448, w5871, w5887]
def s5x419 : List W := [w64, w31, w482, w3652, w13448, w5871]
def s5x420 : List W := [w31, w482, w13448, w5871, w4070]
def s5x421 : List W := [w31, w3652, w13448, w5871, w4070]
def s5x422 : List W := [w31, w482, w3652, w13448, w5871, w4070]
def s5x423 : List W := [w128, w31, w482, w3652, w13448, w5871]
def s5x424 : List W := [w31, w482, w3652, w5871, w13802]
def s5x425 : List W := [w31, w3652, w13448, w5871, w13802]
def s5x426 : List W := [w31, w482, w3652, w13448, w5871, w13802]
def s5x427 : List W := [w226, w31, w482, w3652, w13448]
def s5x428 : List W := [w226, w31, w482, w3652, w13448, w5871]
def s5x429 : List W := [w31, w482, w3652, w13448, w5871, w6127]
def s5x430 : List W := [w31, w482, w1024, w3652, w13448, w5871]
def s5x431 : List W := [w31, w482, w3652, w13448, w16076, w5871]
def s5x432 : List W := [w31, w482, w1604, w13448, w5871]
def s5x433 : List W := [w31, w482, w1604, w3652, w13448, w5871]
def s5x434 : List W := [w31, w482, w3652, w13448, w7919]
def s5x435 : List W := [w31, w482, w3652, w13448, w5871, w7919]
def s5x436 : List W := [w31, w482, w3652, w5256, w5871]
def s5x437 : List W := [w31, w482, w3652, w5256, w13448, w5871]
def s5x438 : List W := [w31, w482, w3652, w13448, w14063]
def s5x439 : List W := [w31, w482, w3652, w13448, w5871, w14063]
def s5x440 : List W := [w482, w26896, w3652, w13448, w5871, w3679]
def s5x441 : List W := [w31, w482, w26896, w29115, w13448, w5871]
def s5x442 : List W := [w482, w26896, w3652, w13448, w5871, w13471]
def s5x443 : List W := [w31, w482, w26896, w19319, w3652, w5871]
def s5x444 : List W := [w15, w31, w482, w26896, w3652, w13448]
def s5x445 : List W := [w482, w26896, w3652, w13448, w5887]
def s5x446 : List W := [w31, w482, w26896, w3652, w13448, w5887]
def s5x447 : List W := [w482, w26896, w3652, w13448, w5871, w5887]
def s5x448 : List W := [w31, w256, w482, w3652, w13448, w5871]
def s5x449 : List W := [w31, w482, w27122, w3652, w13448, w5871]
def s5x450 : List W := [w31, w482, w26896, w13448, w5871, w4070]
def s5x451 : List W := [w31, w26896, w3652, w13448, w5871, w4070]
def s5x452 : List W := [w31, w482, w26896, w3652, w5871, w13802]
def s5x453 : List W := [w31, w26896, w3652, w13448, w5871, w13802]
def s5x454 : List W := [w226, w31, w482, w26896, w3652, w13448]
def s5x455 : List W := [w31, w482, w26896, w3652, w13448, w6127]
def s5x456 : List W := [w2048, w31, w482, w3652, w13448, w5871]
def s5x457 : List W := [w31, w482, w13448, w5871, w28500]
def s5x458 : List W := [w31, w482, w26896, w13448, w5871, w28500]
def s5x459 : List W := [w31, w482, w3652, w13448, w5871, w28500]
def s5x460 : List W := [w8192, w31, w482, w3652, w13448, w5871]
def s5x461 : List W := [w31, w482, w3652, w5871, w32152]
def s5x462 : List W := [w31, w482, w26896, w3652, w5871, w32152]
def s5x463 : List W := [w31, w482, w3652, w13448, w5871, w32152]
def s5x464 : List W := [w0, w31, w482, w3652, w13448, w5871]
def s5x465 : List W := [w31, w482, w3652, w13448, w5871, w32767]
def s5x466 : List W := [w31, w482, w26896, w1604, w13448]
def s5x467 : List W := [w31, w482, w26896, w1604, w3652, w13448]
def s5x468 : List W := [w31, w482, w26896, w1604, w13448, w5871]
def s5x469 : List W := [w31, w482, w26896, w3652, w13448, w7919]
def s5x470 : List W := [w31, w482, w26896, w3652, w5256]
def s5x471 : List W := [w31, w482, w26896, w3652, w5256, w13448]
def s5x472 : List W := [w31, w482, w26896, w3652, w5256, w5871]
def s5x473 : List W := [w31, w482, w26896, w3652, w13448, w14063]
def s5x474 : List W := [w31, w482, w26896, w3652, w13448, w32763]
def s5x475 : List W := [w31, w486, w26896, w3652, w13448]
def s5x476 : List W := [w4, w31, w486, w26896, w3652, w13448]
def s5x477 : List W := [w31, w482, w486, w26896, w3652, w13448]
def s5x478 : List W := [w31, w482, w26900, w3652, w13448]
def s5x479 : List W := [w4, w31, w482, w26900, w3652, w13448]
def s5x480 : List W := [w31, w482, w26896, w26900, w3652, w13448]
def s5x481 : List W := [w4, w31, w482, w26896, w29115, w13448]
def s5x482 : List W := [w31, w482, w26896, w3652, w13452]
def s5x483 : List W := [w4, w31, w482, w26896, w3652, w13452]
def s5x484 : List W := [w31, w482, w26896, w3652, w13448, w13452]
def s5x485 : List W := [w4, w31, w482, w26896, w19319, w3652]
def s5x486 : List W := [w4, w31, w482, w26896, w13448, w3679]
def s5x487 : List W := [w4, w482, w26896, w3652, w13448, w3679]
def s5x488 : List W := [w4, w482, w26896, w3652, w13448, w13471]
def s5x489 : List W := [w4, w31, w256, w482, w3652, w13448]
def s5x490 : List W := [w4, w31, w482, w26896, w13448, w4070]
def s5x491 : List W := [w4, w31, w26896, w3652, w13448, w4070]
def s5x492 : List W := [w4, w31, w482, w26896, w3652, w13802]
def s5x493 : List W := [w4, w31, w26896, w3652, w13448, w13802]
def s5x494 : List W := [w4, w31, w482, w26896, w13448, w28500]
def s5x495 : List W := [w4, w31, w482, w3652, w13448, w28500]
def s5x496 : List W := [w4, w31, w482, w26896, w3652, w32152]
def s5x497 : List W := [w4, w31, w482, w3652, w13448, w32152]
def s5x498 : List W := [w4, w31, w482, w26896, w1024, w13448]
def s5x499 : List W := [w256, w482, w3652, w13448, w3679]
def s5x500 : List W := [w256, w482, w26896, w3652, w13448, w3679]
def s5x501 : List W := [w482, w26896, w27122, w3652, w13448, w3679]
def s5x502 : List W := [w64, w482, w26896, w3652, w13448, w3679]
def s5x503 : List W := [w26896, w13448, w3679, w4070]
def s5x504 : List W := [w482, w26896, w13448, w3679, w4070]
def s5x505 : List W := [w26896, w3652, w13448, w3679, w4070]
def s5x506 : List W := [w482, w26896, w3652, w13448, w3679, w4070]
def s5x507 : List W := [w482, w26896, w29115, w13448, w3679]
def s5x508 : List W := [w482, w26896, w29115, w3652, w13448, w3679]
def s5x509 : List W := [w128, w482, w26896, w3652, w13448, w3679]
def s5x510 : List W := [w482, w26896, w3652, w3679, w13802]
def s5x511 : List W := [w26896, w3652, w13448, w3679, w13802]
def s5x512 : List W := [w482, w26896, w3652, w13448, w3679, w13802]
def s5x513 : List W := [w482, w26896, w19319, w3652, w3679]
def s5x514 : List W := [w482, w26896, w19319, w3652, w13448, w3679]
def s5x515 : List W := [w66, w482, w26896, w3652, w13448, w3679]
def s5x516 : List W := [w482, w26896, w3652, w13448, w3679, w4095]
def s5x517 : List W := [w482, w29088, w26896, w3652, w13448]
def s5x518 : List W := [w482, w29088, w26896, w3652, w13448, w3679]
def s5x519 : List W := [w2048, w482, w26896, w3652, w13448, w3679]
def s5x520 : List W := [w482, w3652, w13448, w3679, w28500]
def s5x521 : List W := [w482, w26896, w3652, w13448, w3679, w28500]
def s5x522 : List W := [w8192, w482, w26896, w3652, w13448, w3679]
def s5x523 : List W := [w482, w26896, w3652, w3679, w32152]
def s5x524 : List W := [w482, w3652, w13448, w3679, w32152]
def s5x525 : List W := [w482, w26896, w3652, w13448, w3679, w32152]
def s5x526 : List W := [w2064, w482, w26896, w3652, w13448]
def s5x527 : List W := [w2064, w482, w26896, w3652, w13448, w3679]
def s5x528 : List W := [w482, w3652, w13448, w3679, w28511]
def s5x529 : List W := [w482, w26896, w3652, w13448, w3679, w28511]
def s5x530 : List W := [w482, w26896, w1024, w3652, w13448, w3679]
def s5x531 : List W := [w482, w26896, w3652, w13448, w16076, w3679]
def s5x532 : List W := [w482, w26896, w1032, w3652, w3679]
def s5x533 : List W := [w482, w26896, w1032, w3652, w13448, w3679]
def s5x534 : List W := [w482, w26896, w3652, w13448, w16095]
def s5x535 : List W := [w482, w26896, w3652, w13448, w3679, w16095]
def s5x536 : List W := [w31, w482, w26896, w29115, w13448, w3679]
def s5x537 : List W := [w8, w482, w26896, w3652, w13448, w3679]
def s5x538 : List W := [w482, w26896, w3652, w13448, w3679, w13471]
def s5x539 : List W := [w31, w482, w26896, w19319, w3652, w3679]
def s5x540 : List W := [w31, w482, w29088, w26896, w3652, w13448]
def s5x541 : List W := [w31, w256, w482, w3652, w13448, w3679]
def s5x542 : List W := [w31, w26896, w13448, w3679, w4070]
def s5x543 : List W := [w31, w482, w26896, w13448, w3679, w4070]
def s5x544 : List W := [w31, w26896, w3652, w13448, w3679, w4070]
def s5x545 : List W := [w31, w482, w26896, w3652, w3679, w13802]
def s5x546 : List W := [w31, w26896, w3652, w13448, w3679, w13802]
def s5x547 : List W := [w66, w31, w482, w26896, w3652, w13448]
def s5x548 : List W := [w31, w482, w26896, w13448, w3679, w28500]
def s5x549 : List W := [w31, w482, w3652, w13448, w3679, w28500]
def s5x550 : List W := [w31, w482, w26896, w3652, w3679, w32152]
def s5x551 : List W := [w31, w482, w3652, w13448, w3679, w32152]
def s5x552 : List W := [w2064, w31, w482, w26896, w3652, w13448]
def s5x553 : List W := [w31, w482, w3652, w13448, w3679, w28511]
def s5x554 : List W := [w31, w482, w26896, w13448, w16076, w3679]
def s5x555 : List W := [w31, w482, w26896, w1032, w3652]
def s5x556 : List W := [w31, w482, w26896, w1032, w3652, w13448]
def s5x557 : List W := [w31, w482, w26896, w1032, w3652, w3679]
def s5x558 : List W := [w31, w482, w26896, w3652, w13448, w16095]
def s5x559 : List W := [w27, w482, w26896, w29115, w13448]
def s5x560 : List W := [w27, w31, w482, w26896, w29115, w13448]
def s5x561 : List W := [w31, w482, w26896, w29115, w29119, w13448]
def s5x562 : List W := [w8, w31, w482, w26896, w29115, w13448]
def s5x563 : List W := [w482, w26896, w29115, w13448, w13471]
def s5x564 : List W := [w31, w482, w26896, w29115, w13448, w13471]
def s5x565 : List W := [w31, w482, w26896, w19319, w29115]
def s5x566 : List W := [w31, w482, w26896, w19319, w29115, w13448]
def s5x567 : List W := [w31, w256, w482, w29115, w13448]
def s5x568 : List W := [w31, w256, w482, w26896, w29115, w13448]
def s5x569 : List W := [w31, w482, w26896, w27122, w29115, w13448]
def s5x570 : List W := [w31, w418, w26896, w29115, w13448]
def s5x571 : List W := [w31, w418, w482, w26896, w29115, w13448]
def s5x572 : List W := [w31, w482, w26896, w29179, w13448]
def s5x573 : List W := [w31, w482, w26896, w29115, w29179, w13448]
def s5x574 : List W := [w128, w31, w482, w26896, w29115, w13448]
def s5x575 : List W := [w31, w482, w26896, w29115, w13802]
def s5x576 : List W := [w31, w26896, w29115, w13448, w13802]
def s5x577 : List W := [w31, w482, w26896, w29115, w13448, w13802]
def s5x578 : List W := [w31, w482, w24848, w29115, w13448]
def s5x579 : List W := [w31, w482, w24848, w26896, w29115, w13448]
def s5x580 : List W := [w31, w482, w26896, w31163, w13448]
def s5x581 : List W := [w31, w482, w26896, w29115, w31163, w13448]
def s5x582 : List W := [w8192, w31, w482, w26896, w29115, w13448]
def s5x583 : List W := [w31, w482, w26896, w29115, w32152]
def s5x584 : List W := [w31, w482, w29115, w13448, w32152]
def s5x585 : List W := [w31, w482, w26896, w29115, w13448, w32152]
def s5x586 : List W := [w12424, w31, w482, w26896, w29115, w13448]
def s5x587 : List W := [w31, w482, w26896, w29115, w13448, w30139]
def s5x588 : List W := [w27, w482, w26896, w3652, w13448]
def s5x589 : List W := [w27, w31, w482, w26896, w3652, w13448]
def s5x590 : List W := [w27, w482, w26896, w29115, w3652, w13448]
def s5x591 : List W := [w31, w482, w26896, w29119, w3652, w13448]
def s5x592 : List W := [w482, w26896, w29115, w3652, w13448, w13471]
def s5x593 : List W := [w31, w482, w26896, w19319, w29115, w3652]
def s5x594 : List W := [w31, w256, w482, w29115, w3652, w13448]
def s5x595 : List W := [w31, w418, w26896, w3652, w13448]
def s5x596 : List W := [w31, w418, w482, w26896, w3652, w13448]
def s5x597 : List W := [w31, w418, w26896, w29115, w3652, w13448]
def s5x598 : List W := [w31, w482, w26896, w29179, w3652, w13448]
def s5x599 : List W := [w64, w31, w482, w26896, w29115, w13448]
def s5x600 : List W := [w31, w26896, w29115, w13448, w4070]
def s5x601 : List W := [w31, w482, w26896, w29115, w13448, w4070]
def s5x602 : List W := [w31, w26896, w29115, w3652, w13448, w4070]
def s5x603 : List W := [w31, w482, w26896, w29115, w3652, w13802]
def s5x604 : List W := [w31, w26896, w29115, w3652, w13448, w13802]
def s5x605 : List W := [w31, w482, w24848, w3652, w13448]
def s5x606 : List W := [w31, w482, w24848, w26896, w3652, w13448]
def s5x607 : List W := [w31, w482, w24848, w29115, w3652, w13448]
def s5x608 : List W := [w31, w482, w26896, w31163, w3652, w13448]
def s5x609 : List W := [w2048, w31, w482, w26896, w29115, w13448]
def s5x610 : List W := [w31, w482, w29115, w13448, w28500]
def s5x611 : List W := [w31, w482, w26896, w29115, w13448, w28500]
def s5x612 : List W := [w31, w482, w29115, w3652, w13448, w28500]
def s5x613 : List W := [w31, w482, w26896, w29115, w3652, w32152]
def s5x614 : List W := [w31, w482, w29115, w3652, w13448, w32152]
def s5x615 : List W := [w0, w31, w482, w26896, w29115, w13448]
def s5x616 : List W := [w31, w482, w26896, w29115, w13448, w32767]
def s5x617 : List W := [w12424, w31, w482, w26896, w3652, w13448]
def s5x618 : List W := [w31, w482, w26896, w3652, w13448, w30139]
def s5x619 : List W := [w31, w482, w26896, w29115, w1024, w13448]
def s5x620 : List W := [w31, w482, w26896, w29115, w13448, w16076]
def s5x621 : List W := [w31, w482, w26896, w3652, w13448, w32759]
def s5x622 : List W := [w31, w490, w26896, w3652, w13448]
def s5x623 : List W := [w8, w31, w490, w26896, w3652, w13448]
def s5x624 : List W := [w31, w482, w490, w26896, w3652, w13448]
def s5x625 : List W := [w31, w482, w26904, w3652, w13448]
def s5x626 : List W := [w8, w31, w482, w26904, w3652, w13448]
def s5x627 : List W := [w31, w482, w26896, w26904, w3652, w13448]
def s5x628 : List W := [w31, w482, w26896, w3660, w13448]
def s5x629 : List W := [w8, w31, w482, w26896, w3660, w13448]
def s5x630 : List W := [w31, w482, w26896, w3652, w3660, w13448]
def s5x631 : List W := [w8, w31, w482, w26896, w19319, w3652]
def s5x632 : List W := [w8, w31, w482, w26896, w3652, w13471]
def s5x633 : List W := [w8, w482, w26896, w3652, w13448, w13471]
def s5x634 : List W := [w8, w31, w256, w482, w3652, w13448]
def s5x635 : List W := [w8, w31, w482, w26896, w13448, w4070]
def s5x636 : List W := [w8, w31, w26896, w3652, w13448, w4070]
def s5x637 : List W := [w8, w31, w482, w26896, w3652, w13802]
def s5x638 : List W := [w8, w31, w26896, w3652, w13448, w13802]
def s5x639 : List W := [w8, w31, w482, w26896, w13448, w28500]
def s5x640 : List W := [w8, w31, w482, w3652, w13448, w28500]
def s5x641 : List W := [w8, w31, w482, w26896, w3652, w32152]
def s5x642 : List W := [w8, w31, w482, w3652, w13448, w32152]
def s5x643 : List W := [w8, w31, w482, w26896, w1024, w3652]
def s5x644 : List W := [w256, w482, w3652, w13448, w13471]
def s5x645 : List W := [w256, w482, w26896, w3652, w13448, w13471]
def s5x646 : List W := [w482, w26896, w27122, w3652, w13448, w13471]
def s5x647 : List W := [w64, w482, w26896, w3652, w13448, w13471]
def s5x648 : List W := [w482, w26896, w13448, w13471, w4070]
def s5x649 : List W := [w26896, w3652, w13448, w13471, w4070]
def s5x650 : List W := [w482, w26896, w3652, w13448, w13471, w4070]
def s5x651 : List W := [w128, w482, w26896, w3652, w13448, w13471]
def s5x652 : List W := [w26896, w3652, w13471, w13802]
def s5x653 : List W := [w482, w26896, w3652, w13471, w13802]
def s5x654 : List W := [w26896, w3652, w13448, w13471, w13802]
def s5x655 : List W := [w482, w26896, w3652, w13448, w13471, w13802]
def s5x656 : List W := [w482, w26896, w19319, w3652, w13471]
def s5x657 : List W := [w482, w26896, w19319, w3652, w13448, w13471]
def s5x658 : List W := [w130, w482, w26896, w3652, w13448, w13471]
def s5x659 : List W := [w482, w26896, w3652, w13448, w13471, w13823]
def s5x660 : List W := [w482, w19296, w26896, w3652, w13448]
def s5x661 : List W := [w482, w19296, w26896, w3652, w13448, w13471]
def s5x662 : List W := [w2048, w482, w26896, w3652, w13448, w13471]
def s5x663 : List W := [w482, w26896, w13448, w13471, w28500]
def s5x664 : List W := [w482, w3652, w13448, w13471, w28500]
def s5x665 : List W := [w482, w26896, w3652, w13448, w13471, w28500]
def s5x666 : List W := [w8192, w482, w26896, w3652, w13448, w13471]
def s5x667 : List W := [w482, w3652, w13448, w13471, w32152]
def s5x668 : List W := [w482, w26896, w3652, w13448, w13471, w32152]
def s5x669 : List W := [w8208, w482, w26896, w3652, w13448]
def s5x670 : List W := [w8208, w482, w26896, w3652, w13448, w13471]
def s5x671 : List W := [w482, w3652, w13448, w13471, w32159]
def s5x672 : List W := [w482, w26896, w3652, w13448, w13471, w32159]
def s5x673 : List W := [w482, w26896, w1024, w3652, w13448, w13471]
def s5x674 : List W := [w482, w26896, w3652, w13448, w16076, w13471]
def s5x675 : List W := [w482, w26896, w1028, w13448, w13471]
def s5x676 : List W := [w482, w26896, w1028, w3652, w13448, w13471]
def s5x677 : List W := [w482, w26896, w3652, w13448, w13471, w16095]
def s5x678 : List W := [w31, w482, w26896, w19319, w3652, w13471]
def s5x679 : List W := [w31, w482, w19296, w26896, w3652, w13448]
def s5x680 : List W := [w31, w256, w482, w3652, w13448, w13471]
def s5x681 : List W := [w31, w482, w26896, w13448, w13471, w4070]
def s5x682 : List W := [w31, w26896, w3652, w13448, w13471, w4070]
def s5x683 : List W := [w31, w26896, w3652, w13471, w13802]
def s5x684 : List W := [w31, w482, w26896, w3652, w13471, w13802]
def s5x685 : List W := [w31, w26896, w3652, w13448, w13471, w13802]
def s5x686 : List W := [w130, w31, w482, w26896, w3652, w13448]
def s5x687 : List W := [w31, w482, w26896, w13448, w13471, w28500]
def s5x688 : List W := [w31, w482, w3652, w13448, w13471, w28500]
def s5x689 : List W := [w31, w482, w26896, w3652, w13471, w32152]
def s5x690 : List W := [w31, w482, w3652, w13448, w13471, w32152]
def s5x691 : List W := [w8208, w31, w482, w26896, w3652, w13448]
def s5x692 : List W := [w31, w482, w3652, w13448, w13471, w32159]
def s5x693 : List W := [w31, w482, w26896, w3652, w16076, w13471]
def s5x694 : List W := [w31, w482, w26896, w1028, w13448]
def s5x695 : List W := [w31, w482, w26896, w1028, w3652, w13448]
def s5x696 : List W := [w31, w482, w26896, w1028, w13448, w13471]
def s5x697 : List W := [w23, w482, w26896, w19319, w3652]
def s5x698 : List W := [w23, w31, w482, w26896, w19319, w3652]
def s5x699 : List W := [w31, w482, w26896, w19319, w19327, w3652]
def s5x700 : List W := [w31, w256, w482, w19319, w3652]
def s5x701 : List W := [w31, w256, w482, w26896, w19319, w3652]
def s5x702 : List W := [w31, w482, w26896, w27122, w19319, w3652]
def s5x703 : List W := [w31, w354, w26896, w19319, w3652]
def s5x704 : List W := [w31, w354, w482, w26896, w19319, w3652]
def s5x705 : List W := [w31, w482, w26896, w19447, w3652]
def s5x706 : List W := [w31, w482, w26896, w19319, w19447, w3652]
def s5x707 : List W := [w64, w31, w482, w26896, w19319, w3652]
def s5x708 : List W := [w31, w482, w26896, w19319, w4070]
def s5x709 : List W := [w31, w26896, w19319, w3652, w4070]
def s5x710 : List W := [w31, w482, w26896, w19319, w3652, w4070]
def s5x711 : List W := [w31, w482, w18704, w19319, w3652]
def s5x712 : List W := [w31, w482, w18704, w26896, w19319, w3652]
def s5x713 : List W := [w31, w482, w26896, w27511, w3652]
def s5x714 : List W := [w31, w482, w26896, w19319, w27511, w3652]
def s5x715 : List W := [w2048, w31, w482, w26896, w19319, w3652]
def s5x716 : List W := [w31, w482, w26896, w19319, w28500]
def s5x717 : List W := [w31, w482, w19319, w3652, w28500]
def s5x718 : List W := [w31, w482, w26896, w19319, w3652, w28500]
def s5x719 : List W := [w2628, w31, w482, w26896, w19319, w3652]
def s5x720 : List W := [w31, w482, w26896, w19319, w3652, w20343]
def s5x721 : List W := [w23, w482, w26896, w3652, w13448]
def s5x722 : List W := [w23, w31, w482, w26896, w3652, w13448]
def s5x723 : List W := [w23, w482, w26896, w19319, w3652, w13448]
def s5x724 : List W := [w31, w482, w26896, w19327, w3652, w13448]
def s5x725 : List W := [w31, w256, w482, w19319, w3652, w13448]
def s5x726 : List W := [w31, w354, w26896, w3652, w13448]
def s5x727 : List W := [w31, w354, w482, w26896, w3652, w13448]
def s5x728 : List W := [w31, w354, w26896, w19319, w3652, w13448]
def s5x729 : List W := [w31, w482, w26896, w19447, w3652, w13448]
def s5x730 : List W := [w31, w482, w26896, w19319, w13448, w4070]
def s5x731 : List W := [w31, w26896, w19319, w3652, w13448, w4070]
def s5x732 : List W := [w128, w31, w482, w26896, w19319, w3652]
def s5x733 : List W := [w31, w26896, w19319, w3652, w13802]
def s5x734 : List W := [w31, w482, w26896, w19319, w3652, w13802]
def s5x735 : List W := [w31, w26896, w19319, w3652, w13448, w13802]
def s5x736 : List W := [w31, w482, w18704, w3652, w13448]
def s5x737 : List W := [w31, w482, w18704, w26896, w3652, w13448]
def s5x738 : List W := [w31, w482, w18704, w19319, w3652, w13448]
def s5x739 : List W := [w31, w482, w26896, w27511, w3652, w13448]
def s5x740 : List W := [w31, w482, w26896, w19319, w13448, w28500]
def s5x741 : List W := [w31, w482, w19319, w3652, w13448, w28500]
def s5x742 : List W := [w8192, w31, w482, w26896, w19319, w3652]
def s5x743 : List W := [w31, w482, w19319, w3652, w32152]
def s5x744 : List W := [w31, w482, w26896, w19319, w3652, w32152]
def s5x745 : List W := [w31, w482, w19319, w3652, w13448, w32152]
def s5x746 : List W := [w2628, w31, w482, w26896, w3652, w13448]
def s5x747 : List W := [w31, w482, w26896, w3652, w13448, w20343]
def s5x748 : List W := [w0, w31, w482, w26896, w19319, w3652]
def s5x749 : List W := [w31, w482, w26896, w19319, w3652, w32767]
def s5x750 : List W := [w31, w482, w26896, w19319, w1024, w3652]
def s5x751 : List W := [w31, w482, w26896, w19319, w3652, w16076]
def s5x752 : List W := [w0, w31, w256, w482, w3652, w13448]
def s5x753 : List W := [w31, w482, w287, w3652, w13448]
def s5x754 : List W := [w256, w482, w287, w3652, w13448]
def s5x755 : List W := [w31, w256, w482, w287, w3652, w13448]
def s5x756 : List W := [w31, w482, w3652, w13448, w32511]
def s5x757 : List W := [w31, w256, w482, w3652, w13448, w32511]
def s5x758 : List W := [w31, w256, w482, w13448, w3908]
def s5x759 : List W := [w31, w482, w3652, w13448, w3908]
def s5x760 : List W := [w31, w256, w482, w3652, w13448, w3908]
def s5x761 : List W := [w31, w256, w482, w3652, w13704]
def s5x762 : List W := [w31, w482, w3652, w13448, w13704]
def s5x763 : List W := [w31, w256, w482, w3652, w13448, w13704]
def s5x764 : List W := [w64, w31, w256, w482, w3652, w13448]
def s5x765 : List W := [w31, w256, w482, w13448, w4070]
def s5x766 : List W := [w31, w256, w3652, w13448, w4070]
def s5x767 : List W := [w31, w256, w482, w3652, w13448, w4070]
def s5x768 : List W := [w128, w31, w256, w482, w3652, w13448]
def s5x769 : List W := [w31, w256, w482, w3652, w13802]
def s5x770 : List W := [w31, w256, w3652, w13448, w13802]
def s5x771 : List W := [w31, w256, w482, w3652, w13448, w13802]
def s5x772 : List W := [w31, w256, w482, w1024, w3652, w13448]
def s5x773 : List W := [w31, w256, w482, w3652, w13448, w16076]
def s5x774 : List W := [w482, w26896, w287, w3652, w13448]
def s5x775 : List W := [w31, w482, w26896, w287, w3652, w13448]
def s5x776 : List W := [w256, w482, w26896, w287, w3652, w13448]
def s5x777 : List W := [w31, w482, w26896, w3652, w13448, w32511]
def s5x778 : List W := [w31, w482, w26896, w13448, w3908]
def s5x779 : List W := [w31, w256, w482, w26896, w13448, w3908]
def s5x780 : List W := [w31, w482, w26896, w3652, w13448, w3908]
def s5x781 : List W := [w31, w482, w26896, w3652, w13704]
def s5x782 : List W := [w31, w256, w482, w26896, w3652, w13704]
def s5x783 : List W := [w31, w482, w26896, w3652, w13448, w13704]
def s5x784 : List W := [w31, w256, w482, w27122, w3652, w13448]
def s5x785 : List W := [w31, w256, w26896, w27122, w3652, w13448]
def s5x786 : List W := [w31, w256, w482, w26896, w13448, w4070]
def s5x787 : List W := [w31, w256, w26896, w3652, w13448, w4070]
def s5x788 : List W := [w31, w256, w482, w26896, w3652, w13802]
def s5x789 : List W := [w31, w256, w26896, w3652, w13448, w13802]
def s5x790 : List W := [w2048, w31, w256, w482, w3652, w13448]
def s5x791 : List W := [w31, w256, w482, w26896, w13448, w28500]
def s5x792 : List W := [w31, w256, w482, w3652, w13448, w28500]
def s5x793 : List W := [w8192, w31, w256, w482, w3652, w13448]
def s5x794 : List W := [w31, w256, w482, w26896, w3652, w32152]
def s5x795 : List W := [w31, w256, w482, w3652, w13448, w32152]
def s5x796 : List W := [w18, w482, w26896, w3652, w13448]
def s5x797 : List W := [w18, w31, w482, w26896, w3652, w13448]
def s5x798 : List W := [w18, w482, w26896, w27122, w3652, w13448]
def s5x799 : List W := [w31, w482, w26896, w3652, w13448, w5645]
def s5x800 : List W := [w31, w482, w26896, w27122, w13448, w4070]
def s5x801 : List W := [w31, w26896, w27122, w3652, w13448, w4070]
def s5x802 : List W := [w31, w482, w26896, w27122, w3652, w13802]
def s5x803 : List W := [w31, w26896, w27122, w3652, w13448, w13802]
def s5x804 : List W := [w31, w482, w26896, w27122, w13448, w28500]
def s5x805 : List W := [w31, w482, w27122, w3652, w13448, w28500]
def s5x806 : List W := [w31, w482, w26896, w27122, w3652, w32152]
def s5x807 : List W := [w31, w482, w27122, w3652, w13448, w32152]
def s5x808 : List W := [w2112, w31, w482, w26896, w3652, w13448]
def s5x809 : List W := [w31, w482, w26896, w13448, w28662]
def s5x810 : List W := [w31, w482, w26896, w27122, w13448, w28662]
def s5x811 : List W := [w31, w482, w26896, w3652, w13448, w28662]
def s5x812 : List W := [w8320, w31, w482, w26896, w3652, w13448]
def s5x813 : List W := [w31, w482, w26896, w3652, w32250]
def s5x814 : List W := [w31, w482, w26896, w27122, w3652, w32250]
def s5x815 : List W := [w31, w482, w26896, w3652, w13448, w32250]
def s5x816 : List W := [w95, w482, w26896, w3652, w13448]
def s5x817 : List W := [w64, w95, w482, w26896, w3652, w13448]
def s5x818 : List W := [w31, w95, w482, w26896, w3652, w13448]
def s5x819 : List W := [w31, w482, w26896, w3652, w13448, w32703]
def s5x820 : List W := [w31, w482, w26960, w3652, w13448]
def s5x821 : List W := [w64, w31, w482, w26960, w3652, w13448]
def s5x822 : List W := [w31, w482, w26896, w26960, w3652, w13448]
def s5x823 : List W := [w31, w482, w26896, w3652, w13512]
def s5x824 : List W := [w64, w31, w482, w26896, w3652, w13512]
def s5x825 : List W := [w31, w482, w26896, w3652, w13448, w13512]
def s5x826 : List W := [w64, w31, w482, w26896, w13448, w4070]
def s5x827 : List W := [w64, w31, w26896, w3652, w13448, w4070]
def s5x828 : List W := [w64, w31, w482, w26896, w3652, w13802]
def s5x829 : List W := [w64, w31, w26896, w3652, w13448, w13802]
def s5x830 : List W := [w64, w31, w482, w26896, w13448, w28500]
def s5x831 : List W := [w64, w31, w482, w3652, w13448, w28500]
def s5x832 : List W := [w64, w31, w482, w26896, w3652, w32152]
def s5x833 : List W := [w64, w31, w482, w3652, w13448, w32152]
def s5x834 : List W := [w6, w31, w482, w26896, w13448, w4070]
def s5x835 : List W := [w482, w26896, w13448, w4070, w4095]
def s5x836 : List W := [w31, w482, w26896, w13448, w4070, w4095]
def s5x837 : List W := [w31, w28697, w482, w26896, w13448]
def s5x838 : List W := [w31, w28697, w482, w26896, w13448, w4070]
def s5x839 : List W := [w128, w31, w482, w26896, w13448, w4070]
def s5x840 : List W := [w31, w482, w26896, w4070, w13802]
def s5x841 : List W := [w31, w482, w26896, w13448, w4070, w13802]
def s5x842 : List W := [w8192, w31, w482, w26896, w13448, w4070]
def s5x843 : List W := [w31, w482, w26896, w4070, w32152]
def s5x844 : List W := [w31, w482, w13448, w4070, w32152]
def s5x845 : List W := [w31, w482, w26896, w13448, w4070, w32152]
def s5x846 : List W := [w31, w482, w2304, w13448, w4070]
def s5x847 : List W := [w31, w482, w2304, w26896, w13448, w4070]
def s5x848 : List W := [w31, w482, w26896, w13448, w4070, w28662]
def s5x849 : List W := [w31, w482, w26896, w1152, w13448, w4070]
def s5x850 : List W := [w31, w482, w26896, w13448, w4070, w16366]
def s5x851 : List W := [w6, w31, w26896, w3652, w13448, w4070]
def s5x852 : List W := [w26896, w3652, w13448, w4070, w4095]
def s5x853 : List W := [w31, w26896, w3652, w13448, w4070, w4095]
def s5x854 : List W := [w31, w28697, w26896, w3652, w13448]
def s5x855 : List W := [w31, w28697, w26896, w3652, w13448, w4070]
def s5x856 : List W := [w2048, w31, w26896, w3652, w13448, w4070]
def s5x857 : List W := [w31, w3652, w13448, w4070, w28500]
def s5x858 : List W := [w31, w26896, w3652, w13448, w4070, w28500]
def s5x859 : List W := [w8192, w31, w26896, w3652, w13448, w4070]
def s5x860 : List W := [w31, w26896, w3652, w4070, w32152]
def s5x861 : List W := [w31, w3652, w13448, w4070, w32152]
def s5x862 : List W := [w31, w26896, w3652, w13448, w4070, w32152]
def s5x863 : List W := [w31, w2304, w3652, w13448, w4070]
def s5x864 : List W := [w31, w2304, w26896, w3652, w13448, w4070]
def s5x865 : List W := [w31, w26896, w3652, w13448, w4070, w28662]
def s5x866 : List W := [w31, w26896, w1024, w3652, w13448, w4070]
def s5x867 : List W := [w31, w26896, w3652, w13448, w16076, w4070]
def s5x868 : List W := [w31, w26896, w1152, w3652, w13448, w4070]
def s5x869 : List W := [w31, w26896, w3652, w13448, w16366]
def s5x870 : List W := [w31, w26896, w3652, w13448, w4070, w16366]
def s5x871 : List W := [w6, w31, w482, w26896, w3652, w13448]
def s5x872 : List W := [w482, w26896, w3652, w13448, w4070, w4095]
def s5x873 : List W := [w31, w28697, w482, w26896, w3652, w13448]
def s5x874 : List W := [w128, w31, w26896, w3652, w13448, w4070]
def s5x875 : List W := [w31, w482, w26896, w3652, w4070, w13802]
def s5x876 : List W := [w31, w26896, w3652, w13448, w4070, w13802]
def s5x877 : List W := [w2048, w31, w482, w26896, w13448, w4070]
def s5x878 : List W := [w31, w482, w26896, w13448, w4070, w28500]
def s5x879 : List W := [w31, w482, w3652, w13448, w4070, w28500]
def s5x880 : List W := [w31, w482, w26896, w3652, w4070, w32152]
def s5x881 : List W := [w31, w482, w3652, w13448, w4070, w32152]
def s5x882 : List W := [w31, w482, w2304, w3652, w13448]
def s5x883 : List W := [w31, w482, w2304, w26896, w3652, w13448]
def s5x884 : List W := [w31, w482, w2304, w3652, w13448, w4070]
def s5x885 : List W := [w31, w482, w26896, w1024, w13448, w4070]
def s5x886 : List W := [w31, w482, w26896, w13448, w16076, w4070]
def s5x887 : List W := [w31, w482, w26896, w1152, w3652, w13448]
def s5x888 : List W := [w31, w482, w26896, w3652, w13448, w16366]
def s5x889 : List W := [w159, w482, w26896, w3652, w13448]
def s5x890 : List W := [w128, w159, w482, w26896, w3652, w13448]
def s5x891 : List W := [w31, w159, w482, w26896, w3652, w13448]
def s5x892 : List W := [w31, w482, w26896, w3652, w13448, w32639]
def s5x893 : List W := [w31, w482, w27024, w3652, w13448]
def s5x894 : List W := [w128, w31, w482, w27024, w3652, w13448]
def s5x895 : List W := [w31, w482, w26896, w27024, w3652, w13448]
def s5x896 : List W := [w31, w482, w26896, w3780, w13448]
def s5x897 : List W := [w128, w31, w482, w26896, w3780, w13448]
def s5x898 : List W := [w31, w482, w26896, w3652, w3780, w13448]
def s5x899 : List W := [w128, w31, w482, w26896, w3652, w13802]
def s5x900 : List W := [w128, w31, w26896, w3652, w13448, w13802]
def s5x901 : List W := [w128, w31, w482, w26896, w13448, w28500]
def s5x902 : List W := [w128, w31, w482, w3652, w13448, w28500]
def s5x903 : List W := [w128, w31, w482, w26896, w3652, w32152]
def s5x904 : List W := [w128, w31, w482, w3652, w13448, w32152]
def s5x905 : List W := [w10, w31, w482, w26896, w3652, w13802]
def s5x906 : List W := [w482, w26896, w3652, w13802, w13823]
def s5x907 : List W := [w31, w482, w26896, w3652, w13802, w13823]
def s5x908 : List W := [w31, w18965, w482, w26896, w3652]
def s5x909 : List W := [w31, w18965, w482, w26896, w3652, w13802]
def s5x910 : List W := [w2048, w31, w482, w26896, w3652, w13802]
def s5x911 : List W := [w31, w482, w26896, w13802, w28500]
def s5x912 : List W := [w31, w482, w3652, w13802, w28500]
def s5x913 : List W := [w31, w482, w26896, w3652, w13802, w28500]
def s5x914 : List W := [w31, w482, w8448, w3652, w13802]
def s5x915 : List W := [w31, w482, w8448, w26896, w3652, w13802]
def s5x916 : List W := [w31, w482, w26896, w3652, w13802, w32250]
def s5x917 : List W := [w31, w482, w26896, w1088, w3652, w13802]
def s5x918 : List W := [w31, w482, w26896, w3652, w13802, w16366]
def s5x919 : List W := [w10, w31, w26896, w3652, w13448, w13802]
def s5x920 : List W := [w26896, w3652, w13448, w13802, w13823]
def s5x921 : List W := [w31, w26896, w3652, w13448, w13802, w13823]
def s5x922 : List W := [w31, w18965, w26896, w3652, w13448]
def s5x923 : List W := [w31, w18965, w26896, w3652, w13448, w13802]
def s5x924 : List W := [w2048, w31, w26896, w3652, w13448, w13802]
def s5x925 : List W := [w31, w26896, w13448, w13802, w28500]
def s5x926 : List W := [w31, w3652, w13448, w13802, w28500]
def s5x927 : List W := [w31, w26896, w3652, w13448, w13802, w28500]
def s5x928 : List W := [w8192, w31, w26896, w3652, w13448, w13802]
def s5x929 : List W := [w31, w3652, w13448, w13802, w32152]
def s5x930 : List W := [w31, w26896, w3652, w13448, w13802, w32152]
def s5x931 : List W := [w31, w8448, w3652, w13448, w13802]
def s5x932 : List W := [w31, w8448, w26896, w3652, w13448, w13802]
def s5x933 : List W := [w31, w26896, w3652, w13448, w13802, w32250]
def s5x934 : List W := [w31, w26896, w1024, w3652, w13448, w13802]
def s5x935 : List W := [w31, w26896, w3652, w13448, w16076, w13802]
def s5x936 : List W := [w31, w26896, w1088, w3652, w13448, w13802]
def s5x937 : List W := [w31, w26896, w3652, w13448, w13802, w16366]
def s5x938 : List W := [w10, w31, w482, w26896, w3652, w13448]
def s5x939 : List W := [w482, w26896, w3652, w13448, w13802, w13823]
def s5x940 : List W := [w31, w18965, w482, w26896, w3652, w13448]
def s5x941 : List W := [w31, w482, w26896, w13448, w13802, w28500]
def s5x942 : List W := [w31, w482, w3652, w13448, w13802, w28500]
def s5x943 : List W := [w8192, w31, w482, w26896, w3652, w13802]
def s5x944 : List W := [w31, w482, w26896, w3652, w13802, w32152]
def s5x945 : List W := [w31, w482, w3652, w13448, w13802, w32152]
def s5x946 : List W := [w31, w482, w8448, w3652, w13448]
def s5x947 : List W := [w31, w482, w8448, w26896, w3652, w13448]
def s5x948 : List W := [w31, w482, w8448, w3652, w13448, w13802]
def s5x949 : List W := [w31, w482, w26896, w1024, w3652, w13802]
def s5x950 : List W := [w31, w482, w26896, w3652, w16076, w13802]
def s5x951 : List W := [w31, w482, w26896, w1088, w3652, w13448]
def s5x952 : List W := [w2079, w482, w26896, w3652, w13448]
def s5x953 : List W := [w2048, w2079, w482, w26896, w3652, w13448]
def s5x954 : List W := [w31, w2079, w482, w26896, w3652, w13448]
def s5x955 : List W := [w31, w482, w26896, w3652, w13448, w30719]
def s5x956 : List W := [w31, w2530, w26896, w3652, w13448]
def s5x957 : List W := [w2048, w31, w2530, w26896, w3652, w13448]
def s5x958 : List W := [w31, w482, w2530, w26896, w3652, w13448]
def s5x959 : List W := [w31, w482, w26896, w3652, w15496]
def s5x960 : List W := [w2048, w31, w482, w26896, w3652, w15496]
def s5x961 : List W := [w31, w482, w26896, w3652, w13448, w15496]
def s5x962 : List W := [w2048, w31, w482, w26896, w13448, w28500]
def s5x963 : List W := [w2048, w31, w482, w3652, w13448, w28500]
def s5x964 : List W := [w2048, w31, w482, w26896, w3652, w32152]
def s5x965 : List W := [w2048, w31, w482, w3652, w13448, w32152]
def s5x966 : List W := [w20, w482, w26896, w13448, w28500]
def s5x967 : List W := [w20, w31, w482, w26896, w13448, w28500]
def s5x968 : List W := [w31, w482, w26896, w13448, w28500, w28511]
def s5x969 : List W := [w4267, w31, w482, w26896, w13448]
def s5x970 : List W := [w4267, w31, w482, w26896, w13448, w28500]
def s5x971 : List W := [w31, w320, w482, w26896, w13448, w28500]
def s5x972 : List W := [w31, w482, w26896, w13448, w28500, w28662]
def s5x973 : List W := [w8192, w31, w482, w26896, w13448, w28500]
def s5x974 : List W := [w31, w482, w26896, w28500, w32152]
def s5x975 : List W := [w31, w482, w26896, w13448, w28500, w32152]
def s5x976 : List W := [w31, w482, w26896, w9216, w13448, w28500]
def s5x977 : List W := [w31, w482, w26896, w13448, w28500, w32732]
def s5x978 : List W := [w20, w482, w3652, w13448, w28500]
def s5x979 : List W := [w20, w31, w482, w3652, w13448, w28500]
def s5x980 : List W := [w31, w482, w3652, w13448, w28500, w28511]
def s5x981 : List W := [w4267, w31, w482, w3652, w13448]
def s5x982 : List W := [w4267, w31, w482, w3652, w13448, w28500]
def s5x983 : List W := [w31, w320, w482, w3652, w13448]
def s5x984 : List W := [w31, w320, w482, w3652, w13448, w28500]
def s5x985 : List W := [w31, w482, w3652, w13448, w28500, w28662]
def s5x986 : List W := [w31, w482, w1024, w3652, w13448, w28500]
def s5x987 : List W := [w31, w482, w3652, w13448, w16076, w28500]
def s5x988 : List W := [w31, w482, w3652, w9216, w13448, w28500]
def s5x989 : List W := [w31, w482, w3652, w13448, w32732]
def s5x990 : List W := [w31, w482, w3652, w13448, w28500, w32732]
def s5x991 : List W := [w20, w482, w26896, w3652, w13448]
def s5x992 : List W := [w20, w31, w482, w26896, w3652, w13448]
def s5x993 : List W := [w20, w482, w26896, w3652, w13448, w28500]
def s5x994 : List W := [w4267, w31, w482, w26896, w3652, w13448]
def s5x995 : List W := [w31, w320, w482, w26896, w3652, w13448]
def s5x996 : List W := [w8192, w31, w482, w3652, w13448, w28500]
def s5x997 : List W := [w31, w482, w26896, w3652, w28500, w32152]
def s5x998 : List W := [w31, w482, w3652, w13448, w28500, w32152]
def s5x999 : List W := [w31, w482, w26896, w1024, w13448, w28500]
def s5x1000 : List W := [w31, w482, w26896, w13448, w16076, w28500]
def s5x1001 : List W := [w31, w482, w26896, w3652, w9216, w13448]
def s5x1002 : List W := [w31, w482, w26896, w3652, w13448, w32732]
def s5x1003 : List W := [w8223, w482, w26896, w3652, w13448]
def s5x1004 : List W := [w8192, w8223, w482, w26896, w3652, w13448]
def s5x1005 : List W := [w31, w8223, w482, w26896, w3652, w13448]
def s5x1006 : List W := [w31, w482, w26896, w3652, w13448, w24575]
def s5x1007 : List W := [w31, w8674, w26896, w3652, w13448]
def s5x1008 : List W := [w8192, w31, w8674, w26896, w3652, w13448]
def s5x1009 : List W := [w31, w482, w8674, w26896, w3652, w13448]
def s5x1010 : List W := [w31, w482, w26896, w11844, w13448]
def s5x1011 : List W := [w8192, w31, w482, w26896, w11844, w13448]
def s5x1012 : List W := [w31, w482, w26896, w3652, w11844, w13448]
def s5x1013 : List W := [w8192, w31, w482, w26896, w3652, w32152]
def s5x1014 : List W := [w8192, w31, w482, w3652, w13448, w32152]
def s5x1015 : List W := [w24, w482, w26896, w3652, w32152]
def s5x1016 : List W := [w24, w31, w482, w26896, w3652, w32152]
def s5x1017 : List W := [w31, w482, w26896, w3652, w32152, w32159]
def s5x1018 : List W := [w615, w31, w482, w26896, w3652]
def s5x1019 : List W := [w615, w31, w482, w26896, w3652, w32152]
def s5x1020 : List W := [w31, w384, w482, w26896, w3652, w32152]
def s5x1021 : List W := [w31, w482, w26896, w3652, w32152, w32250]
def s5x1022 : List W := [w31, w482, w26896, w3072, w3652, w32152]
def s5x1023 : List W := [w31, w482, w26896, w3652, w32152, w32732]
def s5x1024 : List W := [w24, w482, w3652, w13448, w32152]
def s5x1025 : List W := [w24, w31, w482, w3652, w13448, w32152]
def s5x1026 : List W := [w31, w482, w3652, w13448, w32152, w32159]
def s5x1027 : List W := [w615, w31, w482, w3652, w13448]
def s5x1028 : List W := [w615, w31, w482, w3652, w13448, w32152]
def s5x1029 : List W := [w31, w384, w482, w3652, w13448]
def s5x1030 : List W := [w31, w384, w482, w3652, w13448, w32152]
def s5x1031 : List W := [w31, w482, w3652, w13448, w32152, w32250]
def s5x1032 : List W := [w31, w482, w1024, w3652, w13448, w32152]
def s5x1033 : List W := [w31, w482, w3652, w13448, w16076, w32152]
def s5x1034 : List W := [w31, w482, w3072, w3652, w13448, w32152]
def s5x1035 : List W := [w31, w482, w3652, w13448, w32152, w32732]
def s5x1036 : List W := [w24, w482, w26896, w3652, w13448]
def s5x1037 : List W := [w24, w31, w482, w26896, w3652, w13448]
def s5x1038 : List W := [w24, w482, w26896, w3652, w13448, w32152]
def s5x1039 : List W := [w615, w31, w482, w26896, w3652, w13448]
def s5x1040 : List W := [w31, w384, w482, w26896, w3652, w13448]
def s5x1041 : List W := [w31, w482, w26896, w1024, w3652, w32152]
def s5x1042 : List W := [w31, w482, w26896, w3652, w16076, w32152]
def s5x1043 : List W := [w31, w482, w26896, w3072, w3652, w13448]
def s5x1044 : List W := [w482, w26896, w3652, w13448, w1055]
def s5x1045 : List W := [w31, w482, w26896, w3652, w13448, w1055]
def s5x1046 : List W := [w482, w26896, w1024, w3652, w13448, w1055]
def s5x1047 : List W := [w31, w482, w26896, w31743, w3652, w13448]
def s5x1048 : List W := [w31, w26896, w3652, w13448, w1506]
def s5x1049 : List W := [w31, w482, w26896, w3652, w13448, w1506]
def s5x1050 : List W := [w31, w26896, w1024, w3652, w13448, w1506]
def s5x1051 : List W := [w31, w482, w3652, w13448, w27920]
def s5x1052 : List W := [w31, w482, w26896, w3652, w13448, w27920]
def s5x1053 : List W := [w31, w482, w1024, w3652, w13448, w27920]
def s5x1054 : List W := [w31, w482, w26896, w1024, w16076]
def s5x1055 : List W := [w31, w482, w26896, w1024, w3652, w16076]
def s5x1056 : List W := [w31, w482, w26896, w1024, w13448, w16076]
def s5x1057 : List W := [w12, w31, w482, w26896, w3652, w13448]
def s5x1058 : List W := [w482, w26896, w3652, w13448, w16076, w16095]
def s5x1059 : List W := [w31, w482, w26896, w16691, w3652, w13448]
def s5x1060 : List W := [w192, w31, w482, w26896, w3652, w13448]
def s5x1061 : List W := [w31, w26896, w3652, w13448, w16076, w16366]
def s5x1062 : List W := [w10240, w31, w482, w26896, w3652, w13448]
def s5x1063 : List W := [w31, w482, w3652, w13448, w16076, w32732]
def s6x0 : List W := [w2, w31, w482, w26896, w3652, w13448]
def s6x1 : List W := [w482, w26896, w511, w3652, w13448]
def s6x2 : List W := [w31, w482, w26896, w511, w3652, w13448]
def s6x3 : List W := [w482, w26896, w3652, w13448, w32736]
def s6x4 : List W := [w31, w482, w26896, w3652, w13448, w32736]
def s6x5 : List W := [w31, w26896, w3652, w13448, w32285]
def s6x6 : List W := [w31, w482, w26896, w3652, w13448, w32285]
def s6x7 : List W := [w16, w482, w26896, w3652, w13448]
def s6x8 : List W := [w16, w31, w482, w26896, w3652, w13448]
def s6x9 : List W := [w31, w482, w26911, w3652, w13448]
def s6x10 : List W := [w31, w482, w26896, w26911, w3652, w13448]
def s6x11 : List W := [w31, w482, w3652, w13448, w5871]
def s6x12 : List W := [w31, w482, w26896, w3652, w13448, w5871]
def s6x13 : List W := [w4, w31, w482, w26896, w3652, w13448]
def s6x14 : List W := [w482, w26896, w3652, w13448, w3679]
def s6x15 : List W := [w31, w482, w26896, w3652, w13448, w3679]
def s6x16 : List W := [w31, w482, w26896, w29115, w13448]
def s6x17 : List W := [w31, w482, w26896, w29115, w3652, w13448]
def s6x18 : List W := [w8, w31, w482, w26896, w3652, w13448]
def s6x19 : List W := [w482, w26896, w3652, w13448, w13471]
def s6x20 : List W := [w31, w482, w26896, w3652, w13448, w13471]
def s6x21 : List W := [w31, w482, w26896, w19319, w3652]
def s6x22 : List W := [w31, w482, w26896, w19319, w3652, w13448]
def s6x23 : List W := [w31, w256, w482, w3652, w13448]
def s6x24 : List W := [w31, w256, w482, w26896, w3652, w13448]
def s6x25 : List W := [w31, w482, w26896, w27122, w3652, w13448]
def s6x26 : List W := [w64, w31, w482, w26896, w3652, w13448]
def s6x27 : List W := [w31, w482, w26896, w13448, w4070]
def s6x28 : List W := [w31, w26896, w3652, w13448, w4070]
def s6x29 : List W := [w31, w482, w26896, w3652, w13448, w4070]
def s6x30 : List W := [w128, w31, w482, w26896, w3652, w13448]
def s6x31 : List W := [w31, w482, w26896, w3652, w13802]
def s6x32 : List W := [w31, w26896, w3652, w13448, w13802]
def s6x33 : List W := [w31, w482, w26896, w3652, w13448, w13802]
def s6x34 : List W := [w2048, w31, w482, w26896, w3652, w13448]
def s6x35 : List W := [w31, w482, w26896, w13448, w28500]
def s6x36 : List W := [w31, w482, w3652, w13448, w28500]
def s6x37 : List W := [w31, w482, w26896, w3652, w13448, w28500]
def s6x38 : List W := [w8192, w31, w482, w26896, w3652, w13448]
def s6x39 : List W := [w31, w482, w26896, w3652, w32152]
def s6x40 : List W := [w31, w482, w3652, w13448, w32152]
def s6x41 : List W := [w31, w482, w26896, w3652, w13448, w32152]
def s6x42 : List W := [w31, w482, w26896, w1024, w3652, w13448]
def s6x43 : List W := [w31, w482, w26896, w3652, w13448, w16076]
def s7x0 : List W := [w31, w482, w26896, w3652, w13448]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x0 : loses 5 s5x0 :=
  leaf 5 s5x0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x1 : loses 5 s5x1 :=
  leaf 5 s5x1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x2 : loses 5 s5x2 :=
  leaf 5 s5x2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x3 : loses 5 s5x3 :=
  leaf 5 s5x3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x4 : loses 5 s5x4 :=
  leaf 5 s5x4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x5 : loses 5 s5x5 :=
  leaf 5 s5x5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x6 : loses 5 s5x6 :=
  leaf 5 s5x6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x7 : loses 5 s5x7 :=
  leaf 5 s5x7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x8 : loses 5 s5x8 :=
  leaf 5 s5x8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x9 : loses 5 s5x9 :=
  leaf 5 s5x9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x10 : loses 5 s5x10 :=
  leaf 5 s5x10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x11 : loses 5 s5x11 :=
  leaf 5 s5x11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x12 : loses 5 s5x12 :=
  leaf 5 s5x12 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x13 : loses 5 s5x13 :=
  leaf 5 s5x13 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x14 : loses 5 s5x14 :=
  leaf 5 s5x14 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x15 : loses 5 s5x15 :=
  leaf 5 s5x15 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x16 : loses 5 s5x16 :=
  leaf 5 s5x16 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x17 : loses 5 s5x17 :=
  leaf 5 s5x17 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x18 : loses 5 s5x18 :=
  leaf 5 s5x18 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x19 : loses 5 s5x19 :=
  leaf 5 s5x19 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x20 : loses 5 s5x20 :=
  leaf 5 s5x20 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x21 : loses 5 s5x21 :=
  leaf 5 s5x21 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x22 : loses 5 s5x22 :=
  leaf 5 s5x22 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x23 : loses 5 s5x23 :=
  leaf 5 s5x23 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x24 : loses 5 s5x24 :=
  leaf 5 s5x24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x25 : loses 5 s5x25 :=
  leaf 5 s5x25 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x26 : loses 5 s5x26 :=
  leaf 5 s5x26 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x27 : loses 5 s5x27 :=
  leaf 5 s5x27 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x28 : loses 5 s5x28 :=
  leaf 5 s5x28 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x29 : loses 5 s5x29 :=
  leaf 5 s5x29 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x30 : loses 5 s5x30 :=
  leaf 5 s5x30 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x31 : loses 5 s5x31 :=
  leaf 5 s5x31 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x32 : loses 5 s5x32 :=
  leaf 5 s5x32 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x33 : loses 5 s5x33 :=
  leaf 5 s5x33 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x34 : loses 5 s5x34 :=
  leaf 5 s5x34 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x35 : loses 5 s5x35 :=
  leaf 5 s5x35 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x36 : loses 5 s5x36 :=
  leaf 5 s5x36 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x37 : loses 5 s5x37 :=
  leaf 5 s5x37 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x38 : loses 5 s5x38 :=
  leaf 5 s5x38 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x39 : loses 5 s5x39 :=
  leaf 5 s5x39 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x40 : loses 5 s5x40 :=
  leaf 5 s5x40 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x41 : loses 5 s5x41 :=
  leaf 5 s5x41 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x42 : loses 5 s5x42 :=
  leaf 5 s5x42 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x43 : loses 5 s5x43 :=
  leaf 5 s5x43 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x44 : loses 5 s5x44 :=
  leaf 5 s5x44 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x45 : loses 5 s5x45 :=
  leaf 5 s5x45 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x46 : loses 5 s5x46 :=
  leaf 5 s5x46 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x47 : loses 5 s5x47 :=
  leaf 5 s5x47 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x48 : loses 5 s5x48 :=
  leaf 5 s5x48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x49 : loses 5 s5x49 :=
  leaf 5 s5x49 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x50 : loses 5 s5x50 :=
  leaf 5 s5x50 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x51 : loses 5 s5x51 :=
  leaf 5 s5x51 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x52 : loses 5 s5x52 :=
  leaf 5 s5x52 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x53 : loses 5 s5x53 :=
  leaf 5 s5x53 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x54 : loses 5 s5x54 :=
  leaf 5 s5x54 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x55 : loses 5 s5x55 :=
  leaf 5 s5x55 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x56 : loses 5 s5x56 :=
  leaf 5 s5x56 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x57 : loses 5 s5x57 :=
  leaf 5 s5x57 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x58 : loses 5 s5x58 :=
  leaf 5 s5x58 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x59 : loses 5 s5x59 :=
  leaf 5 s5x59 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x60 : loses 5 s5x60 :=
  leaf 5 s5x60 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x61 : loses 5 s5x61 :=
  leaf 5 s5x61 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x62 : loses 5 s5x62 :=
  leaf 5 s5x62 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x63 : loses 5 s5x63 :=
  leaf 5 s5x63 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x64 : loses 5 s5x64 :=
  leaf 5 s5x64 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x65 : loses 5 s5x65 :=
  leaf 5 s5x65 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x66 : loses 5 s5x66 :=
  leaf 5 s5x66 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x67 : loses 5 s5x67 :=
  leaf 5 s5x67 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x68 : loses 5 s5x68 :=
  leaf 5 s5x68 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x69 : loses 5 s5x69 :=
  leaf 5 s5x69 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x70 : loses 5 s5x70 :=
  leaf 5 s5x70 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x71 : loses 5 s5x71 :=
  leaf 5 s5x71 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x72 : loses 5 s5x72 :=
  leaf 5 s5x72 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x73 : loses 5 s5x73 :=
  leaf 5 s5x73 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x74 : loses 5 s5x74 :=
  leaf 5 s5x74 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x75 : loses 5 s5x75 :=
  leaf 5 s5x75 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x76 : loses 5 s5x76 :=
  leaf 5 s5x76 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x77 : loses 5 s5x77 :=
  leaf 5 s5x77 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x78 : loses 5 s5x78 :=
  leaf 5 s5x78 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x79 : loses 5 s5x79 :=
  leaf 5 s5x79 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x80 : loses 5 s5x80 :=
  leaf 5 s5x80 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x81 : loses 5 s5x81 :=
  leaf 5 s5x81 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x82 : loses 5 s5x82 :=
  leaf 5 s5x82 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x83 : loses 5 s5x83 :=
  leaf 5 s5x83 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x84 : loses 5 s5x84 :=
  leaf 5 s5x84 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x85 : loses 5 s5x85 :=
  leaf 5 s5x85 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x86 : loses 5 s5x86 :=
  leaf 5 s5x86 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x87 : loses 5 s5x87 :=
  leaf 5 s5x87 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x88 : loses 5 s5x88 :=
  leaf 5 s5x88 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x89 : loses 5 s5x89 :=
  leaf 5 s5x89 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x90 : loses 5 s5x90 :=
  leaf 5 s5x90 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x91 : loses 5 s5x91 :=
  leaf 5 s5x91 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x92 : loses 5 s5x92 :=
  leaf 5 s5x92 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x93 : loses 5 s5x93 :=
  leaf 5 s5x93 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x94 : loses 5 s5x94 :=
  leaf 5 s5x94 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x95 : loses 5 s5x95 :=
  leaf 5 s5x95 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x96 : loses 5 s5x96 :=
  leaf 5 s5x96 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x97 : loses 5 s5x97 :=
  leaf 5 s5x97 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x98 : loses 5 s5x98 :=
  leaf 5 s5x98 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x99 : loses 5 s5x99 :=
  leaf 5 s5x99 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x100 : loses 5 s5x100 :=
  leaf 5 s5x100 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x101 : loses 5 s5x101 :=
  leaf 5 s5x101 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x102 : loses 5 s5x102 :=
  leaf 5 s5x102 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x103 : loses 5 s5x103 :=
  leaf 5 s5x103 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x104 : loses 5 s5x104 :=
  leaf 5 s5x104 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x105 : loses 5 s5x105 :=
  leaf 5 s5x105 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x106 : loses 5 s5x106 :=
  leaf 5 s5x106 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x107 : loses 5 s5x107 :=
  leaf 5 s5x107 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x108 : loses 5 s5x108 :=
  leaf 5 s5x108 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x109 : loses 5 s5x109 :=
  leaf 5 s5x109 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x110 : loses 5 s5x110 :=
  leaf 5 s5x110 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x111 : loses 5 s5x111 :=
  leaf 5 s5x111 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x112 : loses 5 s5x112 :=
  leaf 5 s5x112 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x113 : loses 5 s5x113 :=
  leaf 5 s5x113 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x114 : loses 5 s5x114 :=
  leaf 5 s5x114 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x115 : loses 5 s5x115 :=
  leaf 5 s5x115 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x116 : loses 5 s5x116 :=
  leaf 5 s5x116 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x117 : loses 5 s5x117 :=
  leaf 5 s5x117 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x118 : loses 5 s5x118 :=
  leaf 5 s5x118 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x119 : loses 5 s5x119 :=
  leaf 5 s5x119 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x120 : loses 5 s5x120 :=
  leaf 5 s5x120 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x121 : loses 5 s5x121 :=
  leaf 5 s5x121 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x122 : loses 5 s5x122 :=
  leaf 5 s5x122 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x123 : loses 5 s5x123 :=
  leaf 5 s5x123 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x124 : loses 5 s5x124 :=
  leaf 5 s5x124 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x125 : loses 5 s5x125 :=
  leaf 5 s5x125 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x126 : loses 5 s5x126 :=
  leaf 5 s5x126 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x127 : loses 5 s5x127 :=
  leaf 5 s5x127 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x128 : loses 5 s5x128 :=
  leaf 5 s5x128 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x129 : loses 5 s5x129 :=
  leaf 5 s5x129 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x130 : loses 5 s5x130 :=
  leaf 5 s5x130 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x131 : loses 5 s5x131 :=
  leaf 5 s5x131 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x132 : loses 5 s5x132 :=
  leaf 5 s5x132 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x133 : loses 5 s5x133 :=
  leaf 5 s5x133 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x134 : loses 5 s5x134 :=
  leaf 5 s5x134 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x135 : loses 5 s5x135 :=
  leaf 5 s5x135 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x136 : loses 5 s5x136 :=
  leaf 5 s5x136 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x137 : loses 5 s5x137 :=
  leaf 5 s5x137 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x138 : loses 5 s5x138 :=
  leaf 5 s5x138 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x139 : loses 5 s5x139 :=
  leaf 5 s5x139 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x140 : loses 5 s5x140 :=
  leaf 5 s5x140 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x141 : loses 5 s5x141 :=
  leaf 5 s5x141 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x142 : loses 5 s5x142 :=
  leaf 5 s5x142 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x143 : loses 5 s5x143 :=
  leaf 5 s5x143 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x144 : loses 5 s5x144 :=
  leaf 5 s5x144 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x145 : loses 5 s5x145 :=
  leaf 5 s5x145 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x146 : loses 5 s5x146 :=
  leaf 5 s5x146 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x147 : loses 5 s5x147 :=
  leaf 5 s5x147 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x148 : loses 5 s5x148 :=
  leaf 5 s5x148 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x149 : loses 5 s5x149 :=
  leaf 5 s5x149 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x150 : loses 5 s5x150 :=
  leaf 5 s5x150 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x151 : loses 5 s5x151 :=
  leaf 5 s5x151 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x152 : loses 5 s5x152 :=
  leaf 5 s5x152 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x153 : loses 5 s5x153 :=
  leaf 5 s5x153 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x154 : loses 5 s5x154 :=
  leaf 5 s5x154 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x155 : loses 5 s5x155 :=
  leaf 5 s5x155 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x156 : loses 5 s5x156 :=
  leaf 5 s5x156 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x157 : loses 5 s5x157 :=
  leaf 5 s5x157 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x158 : loses 5 s5x158 :=
  leaf 5 s5x158 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x159 : loses 5 s5x159 :=
  leaf 5 s5x159 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x160 : loses 5 s5x160 :=
  leaf 5 s5x160 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x161 : loses 5 s5x161 :=
  leaf 5 s5x161 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x162 : loses 5 s5x162 :=
  leaf 5 s5x162 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x163 : loses 5 s5x163 :=
  leaf 5 s5x163 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x164 : loses 5 s5x164 :=
  leaf 5 s5x164 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x165 : loses 5 s5x165 :=
  leaf 5 s5x165 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x166 : loses 5 s5x166 :=
  leaf 5 s5x166 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x167 : loses 5 s5x167 :=
  leaf 5 s5x167 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x168 : loses 5 s5x168 :=
  leaf 5 s5x168 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x169 : loses 5 s5x169 :=
  leaf 5 s5x169 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x170 : loses 5 s5x170 :=
  leaf 5 s5x170 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x171 : loses 5 s5x171 :=
  leaf 5 s5x171 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x172 : loses 5 s5x172 :=
  leaf 5 s5x172 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x173 : loses 5 s5x173 :=
  leaf 5 s5x173 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x174 : loses 5 s5x174 :=
  leaf 5 s5x174 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x175 : loses 5 s5x175 :=
  leaf 5 s5x175 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x176 : loses 5 s5x176 :=
  leaf 5 s5x176 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x177 : loses 5 s5x177 :=
  leaf 5 s5x177 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x178 : loses 5 s5x178 :=
  leaf 5 s5x178 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x179 : loses 5 s5x179 :=
  leaf 5 s5x179 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x180 : loses 5 s5x180 :=
  leaf 5 s5x180 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x181 : loses 5 s5x181 :=
  leaf 5 s5x181 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x182 : loses 5 s5x182 :=
  leaf 5 s5x182 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x183 : loses 5 s5x183 :=
  leaf 5 s5x183 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x184 : loses 5 s5x184 :=
  leaf 5 s5x184 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x185 : loses 5 s5x185 :=
  leaf 5 s5x185 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x186 : loses 5 s5x186 :=
  leaf 5 s5x186 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x187 : loses 5 s5x187 :=
  leaf 5 s5x187 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x188 : loses 5 s5x188 :=
  leaf 5 s5x188 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x189 : loses 5 s5x189 :=
  leaf 5 s5x189 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x190 : loses 5 s5x190 :=
  leaf 5 s5x190 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x191 : loses 5 s5x191 :=
  leaf 5 s5x191 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x192 : loses 5 s5x192 :=
  leaf 5 s5x192 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x193 : loses 5 s5x193 :=
  leaf 5 s5x193 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x194 : loses 5 s5x194 :=
  leaf 5 s5x194 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x195 : loses 5 s5x195 :=
  leaf 5 s5x195 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x196 : loses 5 s5x196 :=
  leaf 5 s5x196 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x197 : loses 5 s5x197 :=
  leaf 5 s5x197 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x198 : loses 5 s5x198 :=
  leaf 5 s5x198 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x199 : loses 5 s5x199 :=
  leaf 5 s5x199 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x200 : loses 5 s5x200 :=
  leaf 5 s5x200 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x201 : loses 5 s5x201 :=
  leaf 5 s5x201 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x202 : loses 5 s5x202 :=
  leaf 5 s5x202 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x203 : loses 5 s5x203 :=
  leaf 5 s5x203 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x204 : loses 5 s5x204 :=
  leaf 5 s5x204 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x205 : loses 5 s5x205 :=
  leaf 5 s5x205 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x206 : loses 5 s5x206 :=
  leaf 5 s5x206 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x207 : loses 5 s5x207 :=
  leaf 5 s5x207 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x208 : loses 5 s5x208 :=
  leaf 5 s5x208 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x209 : loses 5 s5x209 :=
  leaf 5 s5x209 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x210 : loses 5 s5x210 :=
  leaf 5 s5x210 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x211 : loses 5 s5x211 :=
  leaf 5 s5x211 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x212 : loses 5 s5x212 :=
  leaf 5 s5x212 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x213 : loses 5 s5x213 :=
  leaf 5 s5x213 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x214 : loses 5 s5x214 :=
  leaf 5 s5x214 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x215 : loses 5 s5x215 :=
  leaf 5 s5x215 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x216 : loses 5 s5x216 :=
  leaf 5 s5x216 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x217 : loses 5 s5x217 :=
  leaf 5 s5x217 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x218 : loses 5 s5x218 :=
  leaf 5 s5x218 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x219 : loses 5 s5x219 :=
  leaf 5 s5x219 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x220 : loses 5 s5x220 :=
  leaf 5 s5x220 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x221 : loses 5 s5x221 :=
  leaf 5 s5x221 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x222 : loses 5 s5x222 :=
  leaf 5 s5x222 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x223 : loses 5 s5x223 :=
  leaf 5 s5x223 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x224 : loses 5 s5x224 :=
  leaf 5 s5x224 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x225 : loses 5 s5x225 :=
  leaf 5 s5x225 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x226 : loses 5 s5x226 :=
  leaf 5 s5x226 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x227 : loses 5 s5x227 :=
  leaf 5 s5x227 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x228 : loses 5 s5x228 :=
  leaf 5 s5x228 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x229 : loses 5 s5x229 :=
  leaf 5 s5x229 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x230 : loses 5 s5x230 :=
  leaf 5 s5x230 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x231 : loses 5 s5x231 :=
  leaf 5 s5x231 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x232 : loses 5 s5x232 :=
  leaf 5 s5x232 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x233 : loses 5 s5x233 :=
  leaf 5 s5x233 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x234 : loses 5 s5x234 :=
  leaf 5 s5x234 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x235 : loses 5 s5x235 :=
  leaf 5 s5x235 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x236 : loses 5 s5x236 :=
  leaf 5 s5x236 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x237 : loses 5 s5x237 :=
  leaf 5 s5x237 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x238 : loses 5 s5x238 :=
  leaf 5 s5x238 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x239 : loses 5 s5x239 :=
  leaf 5 s5x239 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x240 : loses 5 s5x240 :=
  leaf 5 s5x240 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x241 : loses 5 s5x241 :=
  leaf 5 s5x241 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x242 : loses 5 s5x242 :=
  leaf 5 s5x242 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x243 : loses 5 s5x243 :=
  leaf 5 s5x243 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x244 : loses 5 s5x244 :=
  leaf 5 s5x244 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x245 : loses 5 s5x245 :=
  leaf 5 s5x245 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x246 : loses 5 s5x246 :=
  leaf 5 s5x246 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x247 : loses 5 s5x247 :=
  leaf 5 s5x247 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x248 : loses 5 s5x248 :=
  leaf 5 s5x248 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x249 : loses 5 s5x249 :=
  leaf 5 s5x249 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x250 : loses 5 s5x250 :=
  leaf 5 s5x250 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x251 : loses 5 s5x251 :=
  leaf 5 s5x251 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x252 : loses 5 s5x252 :=
  leaf 5 s5x252 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x253 : loses 5 s5x253 :=
  leaf 5 s5x253 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x254 : loses 5 s5x254 :=
  leaf 5 s5x254 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x255 : loses 5 s5x255 :=
  leaf 5 s5x255 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x256 : loses 5 s5x256 :=
  leaf 5 s5x256 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x257 : loses 5 s5x257 :=
  leaf 5 s5x257 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x258 : loses 5 s5x258 :=
  leaf 5 s5x258 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x259 : loses 5 s5x259 :=
  leaf 5 s5x259 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x260 : loses 5 s5x260 :=
  leaf 5 s5x260 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x261 : loses 5 s5x261 :=
  leaf 5 s5x261 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x262 : loses 5 s5x262 :=
  leaf 5 s5x262 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x263 : loses 5 s5x263 :=
  leaf 5 s5x263 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x264 : loses 5 s5x264 :=
  leaf 5 s5x264 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x265 : loses 5 s5x265 :=
  leaf 5 s5x265 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x266 : loses 5 s5x266 :=
  leaf 5 s5x266 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x267 : loses 5 s5x267 :=
  leaf 5 s5x267 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x268 : loses 5 s5x268 :=
  leaf 5 s5x268 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x269 : loses 5 s5x269 :=
  leaf 5 s5x269 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x270 : loses 5 s5x270 :=
  leaf 5 s5x270 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x271 : loses 5 s5x271 :=
  leaf 5 s5x271 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x272 : loses 5 s5x272 :=
  leaf 5 s5x272 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x273 : loses 5 s5x273 :=
  leaf 5 s5x273 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x274 : loses 5 s5x274 :=
  leaf 5 s5x274 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x275 : loses 5 s5x275 :=
  leaf 5 s5x275 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x276 : loses 5 s5x276 :=
  leaf 5 s5x276 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x277 : loses 5 s5x277 :=
  leaf 5 s5x277 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x278 : loses 5 s5x278 :=
  leaf 5 s5x278 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x279 : loses 5 s5x279 :=
  leaf 5 s5x279 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x280 : loses 5 s5x280 :=
  leaf 5 s5x280 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x281 : loses 5 s5x281 :=
  leaf 5 s5x281 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x282 : loses 5 s5x282 :=
  leaf 5 s5x282 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x283 : loses 5 s5x283 :=
  leaf 5 s5x283 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x284 : loses 5 s5x284 :=
  leaf 5 s5x284 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x285 : loses 5 s5x285 :=
  leaf 5 s5x285 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x286 : loses 5 s5x286 :=
  leaf 5 s5x286 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x287 : loses 5 s5x287 :=
  leaf 5 s5x287 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x288 : loses 5 s5x288 :=
  leaf 5 s5x288 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x289 : loses 5 s5x289 :=
  leaf 5 s5x289 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x290 : loses 5 s5x290 :=
  leaf 5 s5x290 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x291 : loses 5 s5x291 :=
  leaf 5 s5x291 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x292 : loses 5 s5x292 :=
  leaf 5 s5x292 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x293 : loses 5 s5x293 :=
  leaf 5 s5x293 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x294 : loses 5 s5x294 :=
  leaf 5 s5x294 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x295 : loses 5 s5x295 :=
  leaf 5 s5x295 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x296 : loses 5 s5x296 :=
  leaf 5 s5x296 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x297 : loses 5 s5x297 :=
  leaf 5 s5x297 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x298 : loses 5 s5x298 :=
  leaf 5 s5x298 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x299 : loses 5 s5x299 :=
  leaf 5 s5x299 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x300 : loses 5 s5x300 :=
  leaf 5 s5x300 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x301 : loses 5 s5x301 :=
  leaf 5 s5x301 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x302 : loses 5 s5x302 :=
  leaf 5 s5x302 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x303 : loses 5 s5x303 :=
  leaf 5 s5x303 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x304 : loses 5 s5x304 :=
  leaf 5 s5x304 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x305 : loses 5 s5x305 :=
  leaf 5 s5x305 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x306 : loses 5 s5x306 :=
  leaf 5 s5x306 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x307 : loses 5 s5x307 :=
  leaf 5 s5x307 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x308 : loses 5 s5x308 :=
  leaf 5 s5x308 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x309 : loses 5 s5x309 :=
  leaf 5 s5x309 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x310 : loses 5 s5x310 :=
  leaf 5 s5x310 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x311 : loses 5 s5x311 :=
  leaf 5 s5x311 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x312 : loses 5 s5x312 :=
  leaf 5 s5x312 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x313 : loses 5 s5x313 :=
  leaf 5 s5x313 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x314 : loses 5 s5x314 :=
  leaf 5 s5x314 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x315 : loses 5 s5x315 :=
  leaf 5 s5x315 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x316 : loses 5 s5x316 :=
  leaf 5 s5x316 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x317 : loses 5 s5x317 :=
  leaf 5 s5x317 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x318 : loses 5 s5x318 :=
  leaf 5 s5x318 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x319 : loses 5 s5x319 :=
  leaf 5 s5x319 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x320 : loses 5 s5x320 :=
  leaf 5 s5x320 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x321 : loses 5 s5x321 :=
  leaf 5 s5x321 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x322 : loses 5 s5x322 :=
  leaf 5 s5x322 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x323 : loses 5 s5x323 :=
  leaf 5 s5x323 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x324 : loses 5 s5x324 :=
  leaf 5 s5x324 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x325 : loses 5 s5x325 :=
  leaf 5 s5x325 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x326 : loses 5 s5x326 :=
  leaf 5 s5x326 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x327 : loses 5 s5x327 :=
  leaf 5 s5x327 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x328 : loses 5 s5x328 :=
  leaf 5 s5x328 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x329 : loses 5 s5x329 :=
  leaf 5 s5x329 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x330 : loses 5 s5x330 :=
  leaf 5 s5x330 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x331 : loses 5 s5x331 :=
  leaf 5 s5x331 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x332 : loses 5 s5x332 :=
  leaf 5 s5x332 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x333 : loses 5 s5x333 :=
  leaf 5 s5x333 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x334 : loses 5 s5x334 :=
  leaf 5 s5x334 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x335 : loses 5 s5x335 :=
  leaf 5 s5x335 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x336 : loses 5 s5x336 :=
  leaf 5 s5x336 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x337 : loses 5 s5x337 :=
  leaf 5 s5x337 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x338 : loses 5 s5x338 :=
  leaf 5 s5x338 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x339 : loses 5 s5x339 :=
  leaf 5 s5x339 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x340 : loses 5 s5x340 :=
  leaf 5 s5x340 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x341 : loses 5 s5x341 :=
  leaf 5 s5x341 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x342 : loses 5 s5x342 :=
  leaf 5 s5x342 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x343 : loses 5 s5x343 :=
  leaf 5 s5x343 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x344 : loses 5 s5x344 :=
  leaf 5 s5x344 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x345 : loses 5 s5x345 :=
  leaf 5 s5x345 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x346 : loses 5 s5x346 :=
  leaf 5 s5x346 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x347 : loses 5 s5x347 :=
  leaf 5 s5x347 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x348 : loses 5 s5x348 :=
  leaf 5 s5x348 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x349 : loses 5 s5x349 :=
  leaf 5 s5x349 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x350 : loses 5 s5x350 :=
  leaf 5 s5x350 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x351 : loses 5 s5x351 :=
  leaf 5 s5x351 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x352 : loses 5 s5x352 :=
  leaf 5 s5x352 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x353 : loses 5 s5x353 :=
  leaf 5 s5x353 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x354 : loses 5 s5x354 :=
  leaf 5 s5x354 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x355 : loses 5 s5x355 :=
  leaf 5 s5x355 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x356 : loses 5 s5x356 :=
  leaf 5 s5x356 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x357 : loses 5 s5x357 :=
  leaf 5 s5x357 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x358 : loses 5 s5x358 :=
  leaf 5 s5x358 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x359 : loses 5 s5x359 :=
  leaf 5 s5x359 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x360 : loses 5 s5x360 :=
  leaf 5 s5x360 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x361 : loses 5 s5x361 :=
  leaf 5 s5x361 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x362 : loses 5 s5x362 :=
  leaf 5 s5x362 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x363 : loses 5 s5x363 :=
  leaf 5 s5x363 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x364 : loses 5 s5x364 :=
  leaf 5 s5x364 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x365 : loses 5 s5x365 :=
  leaf 5 s5x365 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x366 : loses 5 s5x366 :=
  leaf 5 s5x366 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x367 : loses 5 s5x367 :=
  leaf 5 s5x367 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x368 : loses 5 s5x368 :=
  leaf 5 s5x368 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x369 : loses 5 s5x369 :=
  leaf 5 s5x369 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x370 : loses 5 s5x370 :=
  leaf 5 s5x370 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x371 : loses 5 s5x371 :=
  leaf 5 s5x371 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x372 : loses 5 s5x372 :=
  leaf 5 s5x372 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x373 : loses 5 s5x373 :=
  leaf 5 s5x373 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x374 : loses 5 s5x374 :=
  leaf 5 s5x374 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x375 : loses 5 s5x375 :=
  leaf 5 s5x375 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x376 : loses 5 s5x376 :=
  leaf 5 s5x376 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x377 : loses 5 s5x377 :=
  leaf 5 s5x377 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x378 : loses 5 s5x378 :=
  leaf 5 s5x378 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x379 : loses 5 s5x379 :=
  leaf 5 s5x379 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x380 : loses 5 s5x380 :=
  leaf 5 s5x380 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x381 : loses 5 s5x381 :=
  leaf 5 s5x381 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x382 : loses 5 s5x382 :=
  leaf 5 s5x382 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x383 : loses 5 s5x383 :=
  leaf 5 s5x383 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x384 : loses 5 s5x384 :=
  leaf 5 s5x384 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x385 : loses 5 s5x385 :=
  leaf 5 s5x385 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x386 : loses 5 s5x386 :=
  leaf 5 s5x386 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x387 : loses 5 s5x387 :=
  leaf 5 s5x387 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x388 : loses 5 s5x388 :=
  leaf 5 s5x388 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x389 : loses 5 s5x389 :=
  leaf 5 s5x389 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x390 : loses 5 s5x390 :=
  leaf 5 s5x390 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x391 : loses 5 s5x391 :=
  leaf 5 s5x391 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x392 : loses 5 s5x392 :=
  leaf 5 s5x392 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x393 : loses 5 s5x393 :=
  leaf 5 s5x393 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x394 : loses 5 s5x394 :=
  leaf 5 s5x394 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x395 : loses 5 s5x395 :=
  leaf 5 s5x395 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x396 : loses 5 s5x396 :=
  leaf 5 s5x396 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x397 : loses 5 s5x397 :=
  leaf 5 s5x397 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x398 : loses 5 s5x398 :=
  leaf 5 s5x398 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x399 : loses 5 s5x399 :=
  leaf 5 s5x399 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x400 : loses 5 s5x400 :=
  leaf 5 s5x400 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x401 : loses 5 s5x401 :=
  leaf 5 s5x401 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x402 : loses 5 s5x402 :=
  leaf 5 s5x402 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x403 : loses 5 s5x403 :=
  leaf 5 s5x403 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x404 : loses 5 s5x404 :=
  leaf 5 s5x404 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x405 : loses 5 s5x405 :=
  leaf 5 s5x405 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x406 : loses 5 s5x406 :=
  leaf 5 s5x406 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x407 : loses 5 s5x407 :=
  leaf 5 s5x407 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x408 : loses 5 s5x408 :=
  leaf 5 s5x408 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x409 : loses 5 s5x409 :=
  leaf 5 s5x409 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x410 : loses 5 s5x410 :=
  leaf 5 s5x410 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x411 : loses 5 s5x411 :=
  leaf 5 s5x411 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x412 : loses 5 s5x412 :=
  leaf 5 s5x412 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x413 : loses 5 s5x413 :=
  leaf 5 s5x413 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x414 : loses 5 s5x414 :=
  leaf 5 s5x414 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x415 : loses 5 s5x415 :=
  leaf 5 s5x415 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x416 : loses 5 s5x416 :=
  leaf 5 s5x416 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x417 : loses 5 s5x417 :=
  leaf 5 s5x417 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x418 : loses 5 s5x418 :=
  leaf 5 s5x418 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x419 : loses 5 s5x419 :=
  leaf 5 s5x419 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x420 : loses 5 s5x420 :=
  leaf 5 s5x420 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x421 : loses 5 s5x421 :=
  leaf 5 s5x421 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x422 : loses 5 s5x422 :=
  leaf 5 s5x422 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x423 : loses 5 s5x423 :=
  leaf 5 s5x423 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x424 : loses 5 s5x424 :=
  leaf 5 s5x424 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x425 : loses 5 s5x425 :=
  leaf 5 s5x425 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x426 : loses 5 s5x426 :=
  leaf 5 s5x426 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x427 : loses 5 s5x427 :=
  leaf 5 s5x427 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x428 : loses 5 s5x428 :=
  leaf 5 s5x428 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x429 : loses 5 s5x429 :=
  leaf 5 s5x429 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x430 : loses 5 s5x430 :=
  leaf 5 s5x430 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x431 : loses 5 s5x431 :=
  leaf 5 s5x431 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x432 : loses 5 s5x432 :=
  leaf 5 s5x432 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x433 : loses 5 s5x433 :=
  leaf 5 s5x433 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x434 : loses 5 s5x434 :=
  leaf 5 s5x434 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x435 : loses 5 s5x435 :=
  leaf 5 s5x435 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x436 : loses 5 s5x436 :=
  leaf 5 s5x436 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x437 : loses 5 s5x437 :=
  leaf 5 s5x437 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x438 : loses 5 s5x438 :=
  leaf 5 s5x438 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x439 : loses 5 s5x439 :=
  leaf 5 s5x439 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x440 : loses 5 s5x440 :=
  leaf 5 s5x440 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x441 : loses 5 s5x441 :=
  leaf 5 s5x441 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x442 : loses 5 s5x442 :=
  leaf 5 s5x442 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x443 : loses 5 s5x443 :=
  leaf 5 s5x443 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x444 : loses 5 s5x444 :=
  leaf 5 s5x444 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x445 : loses 5 s5x445 :=
  leaf 5 s5x445 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x446 : loses 5 s5x446 :=
  leaf 5 s5x446 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x447 : loses 5 s5x447 :=
  leaf 5 s5x447 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x448 : loses 5 s5x448 :=
  leaf 5 s5x448 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x449 : loses 5 s5x449 :=
  leaf 5 s5x449 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x450 : loses 5 s5x450 :=
  leaf 5 s5x450 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x451 : loses 5 s5x451 :=
  leaf 5 s5x451 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x452 : loses 5 s5x452 :=
  leaf 5 s5x452 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x453 : loses 5 s5x453 :=
  leaf 5 s5x453 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x454 : loses 5 s5x454 :=
  leaf 5 s5x454 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x455 : loses 5 s5x455 :=
  leaf 5 s5x455 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x456 : loses 5 s5x456 :=
  leaf 5 s5x456 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x457 : loses 5 s5x457 :=
  leaf 5 s5x457 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x458 : loses 5 s5x458 :=
  leaf 5 s5x458 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x459 : loses 5 s5x459 :=
  leaf 5 s5x459 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x460 : loses 5 s5x460 :=
  leaf 5 s5x460 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x461 : loses 5 s5x461 :=
  leaf 5 s5x461 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x462 : loses 5 s5x462 :=
  leaf 5 s5x462 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x463 : loses 5 s5x463 :=
  leaf 5 s5x463 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x464 : loses 5 s5x464 :=
  leaf 5 s5x464 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x465 : loses 5 s5x465 :=
  leaf 5 s5x465 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x466 : loses 5 s5x466 :=
  leaf 5 s5x466 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x467 : loses 5 s5x467 :=
  leaf 5 s5x467 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x468 : loses 5 s5x468 :=
  leaf 5 s5x468 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x469 : loses 5 s5x469 :=
  leaf 5 s5x469 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x470 : loses 5 s5x470 :=
  leaf 5 s5x470 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x471 : loses 5 s5x471 :=
  leaf 5 s5x471 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x472 : loses 5 s5x472 :=
  leaf 5 s5x472 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x473 : loses 5 s5x473 :=
  leaf 5 s5x473 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x474 : loses 5 s5x474 :=
  leaf 5 s5x474 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x475 : loses 5 s5x475 :=
  leaf 5 s5x475 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x476 : loses 5 s5x476 :=
  leaf 5 s5x476 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x477 : loses 5 s5x477 :=
  leaf 5 s5x477 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x478 : loses 5 s5x478 :=
  leaf 5 s5x478 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x479 : loses 5 s5x479 :=
  leaf 5 s5x479 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x480 : loses 5 s5x480 :=
  leaf 5 s5x480 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x481 : loses 5 s5x481 :=
  leaf 5 s5x481 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x482 : loses 5 s5x482 :=
  leaf 5 s5x482 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x483 : loses 5 s5x483 :=
  leaf 5 s5x483 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x484 : loses 5 s5x484 :=
  leaf 5 s5x484 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x485 : loses 5 s5x485 :=
  leaf 5 s5x485 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x486 : loses 5 s5x486 :=
  leaf 5 s5x486 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x487 : loses 5 s5x487 :=
  leaf 5 s5x487 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x488 : loses 5 s5x488 :=
  leaf 5 s5x488 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x489 : loses 5 s5x489 :=
  leaf 5 s5x489 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x490 : loses 5 s5x490 :=
  leaf 5 s5x490 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x491 : loses 5 s5x491 :=
  leaf 5 s5x491 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x492 : loses 5 s5x492 :=
  leaf 5 s5x492 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x493 : loses 5 s5x493 :=
  leaf 5 s5x493 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x494 : loses 5 s5x494 :=
  leaf 5 s5x494 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x495 : loses 5 s5x495 :=
  leaf 5 s5x495 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x496 : loses 5 s5x496 :=
  leaf 5 s5x496 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x497 : loses 5 s5x497 :=
  leaf 5 s5x497 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x498 : loses 5 s5x498 :=
  leaf 5 s5x498 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x499 : loses 5 s5x499 :=
  leaf 5 s5x499 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x500 : loses 5 s5x500 :=
  leaf 5 s5x500 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x501 : loses 5 s5x501 :=
  leaf 5 s5x501 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x502 : loses 5 s5x502 :=
  leaf 5 s5x502 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x503 : loses 5 s5x503 :=
  leaf 5 s5x503 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x504 : loses 5 s5x504 :=
  leaf 5 s5x504 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x505 : loses 5 s5x505 :=
  leaf 5 s5x505 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x506 : loses 5 s5x506 :=
  leaf 5 s5x506 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x507 : loses 5 s5x507 :=
  leaf 5 s5x507 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x508 : loses 5 s5x508 :=
  leaf 5 s5x508 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x509 : loses 5 s5x509 :=
  leaf 5 s5x509 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x510 : loses 5 s5x510 :=
  leaf 5 s5x510 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x511 : loses 5 s5x511 :=
  leaf 5 s5x511 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x512 : loses 5 s5x512 :=
  leaf 5 s5x512 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x513 : loses 5 s5x513 :=
  leaf 5 s5x513 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x514 : loses 5 s5x514 :=
  leaf 5 s5x514 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x515 : loses 5 s5x515 :=
  leaf 5 s5x515 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x516 : loses 5 s5x516 :=
  leaf 5 s5x516 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x517 : loses 5 s5x517 :=
  leaf 5 s5x517 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x518 : loses 5 s5x518 :=
  leaf 5 s5x518 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x519 : loses 5 s5x519 :=
  leaf 5 s5x519 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x520 : loses 5 s5x520 :=
  leaf 5 s5x520 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x521 : loses 5 s5x521 :=
  leaf 5 s5x521 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x522 : loses 5 s5x522 :=
  leaf 5 s5x522 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x523 : loses 5 s5x523 :=
  leaf 5 s5x523 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x524 : loses 5 s5x524 :=
  leaf 5 s5x524 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x525 : loses 5 s5x525 :=
  leaf 5 s5x525 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x526 : loses 5 s5x526 :=
  leaf 5 s5x526 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x527 : loses 5 s5x527 :=
  leaf 5 s5x527 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x528 : loses 5 s5x528 :=
  leaf 5 s5x528 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x529 : loses 5 s5x529 :=
  leaf 5 s5x529 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x530 : loses 5 s5x530 :=
  leaf 5 s5x530 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x531 : loses 5 s5x531 :=
  leaf 5 s5x531 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x532 : loses 5 s5x532 :=
  leaf 5 s5x532 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x533 : loses 5 s5x533 :=
  leaf 5 s5x533 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x534 : loses 5 s5x534 :=
  leaf 5 s5x534 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x535 : loses 5 s5x535 :=
  leaf 5 s5x535 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x536 : loses 5 s5x536 :=
  leaf 5 s5x536 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x537 : loses 5 s5x537 :=
  leaf 5 s5x537 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x538 : loses 5 s5x538 :=
  leaf 5 s5x538 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x539 : loses 5 s5x539 :=
  leaf 5 s5x539 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x540 : loses 5 s5x540 :=
  leaf 5 s5x540 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x541 : loses 5 s5x541 :=
  leaf 5 s5x541 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x542 : loses 5 s5x542 :=
  leaf 5 s5x542 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x543 : loses 5 s5x543 :=
  leaf 5 s5x543 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x544 : loses 5 s5x544 :=
  leaf 5 s5x544 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x545 : loses 5 s5x545 :=
  leaf 5 s5x545 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x546 : loses 5 s5x546 :=
  leaf 5 s5x546 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x547 : loses 5 s5x547 :=
  leaf 5 s5x547 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x548 : loses 5 s5x548 :=
  leaf 5 s5x548 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x549 : loses 5 s5x549 :=
  leaf 5 s5x549 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x550 : loses 5 s5x550 :=
  leaf 5 s5x550 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x551 : loses 5 s5x551 :=
  leaf 5 s5x551 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x552 : loses 5 s5x552 :=
  leaf 5 s5x552 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x553 : loses 5 s5x553 :=
  leaf 5 s5x553 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x554 : loses 5 s5x554 :=
  leaf 5 s5x554 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x555 : loses 5 s5x555 :=
  leaf 5 s5x555 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x556 : loses 5 s5x556 :=
  leaf 5 s5x556 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x557 : loses 5 s5x557 :=
  leaf 5 s5x557 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x558 : loses 5 s5x558 :=
  leaf 5 s5x558 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x559 : loses 5 s5x559 :=
  leaf 5 s5x559 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x560 : loses 5 s5x560 :=
  leaf 5 s5x560 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x561 : loses 5 s5x561 :=
  leaf 5 s5x561 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x562 : loses 5 s5x562 :=
  leaf 5 s5x562 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x563 : loses 5 s5x563 :=
  leaf 5 s5x563 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x564 : loses 5 s5x564 :=
  leaf 5 s5x564 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x565 : loses 5 s5x565 :=
  leaf 5 s5x565 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x566 : loses 5 s5x566 :=
  leaf 5 s5x566 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x567 : loses 5 s5x567 :=
  leaf 5 s5x567 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x568 : loses 5 s5x568 :=
  leaf 5 s5x568 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x569 : loses 5 s5x569 :=
  leaf 5 s5x569 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x570 : loses 5 s5x570 :=
  leaf 5 s5x570 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x571 : loses 5 s5x571 :=
  leaf 5 s5x571 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x572 : loses 5 s5x572 :=
  leaf 5 s5x572 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x573 : loses 5 s5x573 :=
  leaf 5 s5x573 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x574 : loses 5 s5x574 :=
  leaf 5 s5x574 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x575 : loses 5 s5x575 :=
  leaf 5 s5x575 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x576 : loses 5 s5x576 :=
  leaf 5 s5x576 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x577 : loses 5 s5x577 :=
  leaf 5 s5x577 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x578 : loses 5 s5x578 :=
  leaf 5 s5x578 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x579 : loses 5 s5x579 :=
  leaf 5 s5x579 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x580 : loses 5 s5x580 :=
  leaf 5 s5x580 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x581 : loses 5 s5x581 :=
  leaf 5 s5x581 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x582 : loses 5 s5x582 :=
  leaf 5 s5x582 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x583 : loses 5 s5x583 :=
  leaf 5 s5x583 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x584 : loses 5 s5x584 :=
  leaf 5 s5x584 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x585 : loses 5 s5x585 :=
  leaf 5 s5x585 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x586 : loses 5 s5x586 :=
  leaf 5 s5x586 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x587 : loses 5 s5x587 :=
  leaf 5 s5x587 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x588 : loses 5 s5x588 :=
  leaf 5 s5x588 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x589 : loses 5 s5x589 :=
  leaf 5 s5x589 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x590 : loses 5 s5x590 :=
  leaf 5 s5x590 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x591 : loses 5 s5x591 :=
  leaf 5 s5x591 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x592 : loses 5 s5x592 :=
  leaf 5 s5x592 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x593 : loses 5 s5x593 :=
  leaf 5 s5x593 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x594 : loses 5 s5x594 :=
  leaf 5 s5x594 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x595 : loses 5 s5x595 :=
  leaf 5 s5x595 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x596 : loses 5 s5x596 :=
  leaf 5 s5x596 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x597 : loses 5 s5x597 :=
  leaf 5 s5x597 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x598 : loses 5 s5x598 :=
  leaf 5 s5x598 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x599 : loses 5 s5x599 :=
  leaf 5 s5x599 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x600 : loses 5 s5x600 :=
  leaf 5 s5x600 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x601 : loses 5 s5x601 :=
  leaf 5 s5x601 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x602 : loses 5 s5x602 :=
  leaf 5 s5x602 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x603 : loses 5 s5x603 :=
  leaf 5 s5x603 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x604 : loses 5 s5x604 :=
  leaf 5 s5x604 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x605 : loses 5 s5x605 :=
  leaf 5 s5x605 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x606 : loses 5 s5x606 :=
  leaf 5 s5x606 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x607 : loses 5 s5x607 :=
  leaf 5 s5x607 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x608 : loses 5 s5x608 :=
  leaf 5 s5x608 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x609 : loses 5 s5x609 :=
  leaf 5 s5x609 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x610 : loses 5 s5x610 :=
  leaf 5 s5x610 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x611 : loses 5 s5x611 :=
  leaf 5 s5x611 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x612 : loses 5 s5x612 :=
  leaf 5 s5x612 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x613 : loses 5 s5x613 :=
  leaf 5 s5x613 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x614 : loses 5 s5x614 :=
  leaf 5 s5x614 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x615 : loses 5 s5x615 :=
  leaf 5 s5x615 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x616 : loses 5 s5x616 :=
  leaf 5 s5x616 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x617 : loses 5 s5x617 :=
  leaf 5 s5x617 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x618 : loses 5 s5x618 :=
  leaf 5 s5x618 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x619 : loses 5 s5x619 :=
  leaf 5 s5x619 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x620 : loses 5 s5x620 :=
  leaf 5 s5x620 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x621 : loses 5 s5x621 :=
  leaf 5 s5x621 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x622 : loses 5 s5x622 :=
  leaf 5 s5x622 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x623 : loses 5 s5x623 :=
  leaf 5 s5x623 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x624 : loses 5 s5x624 :=
  leaf 5 s5x624 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x625 : loses 5 s5x625 :=
  leaf 5 s5x625 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x626 : loses 5 s5x626 :=
  leaf 5 s5x626 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x627 : loses 5 s5x627 :=
  leaf 5 s5x627 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x628 : loses 5 s5x628 :=
  leaf 5 s5x628 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x629 : loses 5 s5x629 :=
  leaf 5 s5x629 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x630 : loses 5 s5x630 :=
  leaf 5 s5x630 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x631 : loses 5 s5x631 :=
  leaf 5 s5x631 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x632 : loses 5 s5x632 :=
  leaf 5 s5x632 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x633 : loses 5 s5x633 :=
  leaf 5 s5x633 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x634 : loses 5 s5x634 :=
  leaf 5 s5x634 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x635 : loses 5 s5x635 :=
  leaf 5 s5x635 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x636 : loses 5 s5x636 :=
  leaf 5 s5x636 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x637 : loses 5 s5x637 :=
  leaf 5 s5x637 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x638 : loses 5 s5x638 :=
  leaf 5 s5x638 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x639 : loses 5 s5x639 :=
  leaf 5 s5x639 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x640 : loses 5 s5x640 :=
  leaf 5 s5x640 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x641 : loses 5 s5x641 :=
  leaf 5 s5x641 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x642 : loses 5 s5x642 :=
  leaf 5 s5x642 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x643 : loses 5 s5x643 :=
  leaf 5 s5x643 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x644 : loses 5 s5x644 :=
  leaf 5 s5x644 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x645 : loses 5 s5x645 :=
  leaf 5 s5x645 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x646 : loses 5 s5x646 :=
  leaf 5 s5x646 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x647 : loses 5 s5x647 :=
  leaf 5 s5x647 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x648 : loses 5 s5x648 :=
  leaf 5 s5x648 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x649 : loses 5 s5x649 :=
  leaf 5 s5x649 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x650 : loses 5 s5x650 :=
  leaf 5 s5x650 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x651 : loses 5 s5x651 :=
  leaf 5 s5x651 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x652 : loses 5 s5x652 :=
  leaf 5 s5x652 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x653 : loses 5 s5x653 :=
  leaf 5 s5x653 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x654 : loses 5 s5x654 :=
  leaf 5 s5x654 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x655 : loses 5 s5x655 :=
  leaf 5 s5x655 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x656 : loses 5 s5x656 :=
  leaf 5 s5x656 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x657 : loses 5 s5x657 :=
  leaf 5 s5x657 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x658 : loses 5 s5x658 :=
  leaf 5 s5x658 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x659 : loses 5 s5x659 :=
  leaf 5 s5x659 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x660 : loses 5 s5x660 :=
  leaf 5 s5x660 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x661 : loses 5 s5x661 :=
  leaf 5 s5x661 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x662 : loses 5 s5x662 :=
  leaf 5 s5x662 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x663 : loses 5 s5x663 :=
  leaf 5 s5x663 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x664 : loses 5 s5x664 :=
  leaf 5 s5x664 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x665 : loses 5 s5x665 :=
  leaf 5 s5x665 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x666 : loses 5 s5x666 :=
  leaf 5 s5x666 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x667 : loses 5 s5x667 :=
  leaf 5 s5x667 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x668 : loses 5 s5x668 :=
  leaf 5 s5x668 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x669 : loses 5 s5x669 :=
  leaf 5 s5x669 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x670 : loses 5 s5x670 :=
  leaf 5 s5x670 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x671 : loses 5 s5x671 :=
  leaf 5 s5x671 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x672 : loses 5 s5x672 :=
  leaf 5 s5x672 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x673 : loses 5 s5x673 :=
  leaf 5 s5x673 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x674 : loses 5 s5x674 :=
  leaf 5 s5x674 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x675 : loses 5 s5x675 :=
  leaf 5 s5x675 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x676 : loses 5 s5x676 :=
  leaf 5 s5x676 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x677 : loses 5 s5x677 :=
  leaf 5 s5x677 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x678 : loses 5 s5x678 :=
  leaf 5 s5x678 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x679 : loses 5 s5x679 :=
  leaf 5 s5x679 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x680 : loses 5 s5x680 :=
  leaf 5 s5x680 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x681 : loses 5 s5x681 :=
  leaf 5 s5x681 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x682 : loses 5 s5x682 :=
  leaf 5 s5x682 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x683 : loses 5 s5x683 :=
  leaf 5 s5x683 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x684 : loses 5 s5x684 :=
  leaf 5 s5x684 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x685 : loses 5 s5x685 :=
  leaf 5 s5x685 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x686 : loses 5 s5x686 :=
  leaf 5 s5x686 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x687 : loses 5 s5x687 :=
  leaf 5 s5x687 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x688 : loses 5 s5x688 :=
  leaf 5 s5x688 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x689 : loses 5 s5x689 :=
  leaf 5 s5x689 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x690 : loses 5 s5x690 :=
  leaf 5 s5x690 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x691 : loses 5 s5x691 :=
  leaf 5 s5x691 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x692 : loses 5 s5x692 :=
  leaf 5 s5x692 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x693 : loses 5 s5x693 :=
  leaf 5 s5x693 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x694 : loses 5 s5x694 :=
  leaf 5 s5x694 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x695 : loses 5 s5x695 :=
  leaf 5 s5x695 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x696 : loses 5 s5x696 :=
  leaf 5 s5x696 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x697 : loses 5 s5x697 :=
  leaf 5 s5x697 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x698 : loses 5 s5x698 :=
  leaf 5 s5x698 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x699 : loses 5 s5x699 :=
  leaf 5 s5x699 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x700 : loses 5 s5x700 :=
  leaf 5 s5x700 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x701 : loses 5 s5x701 :=
  leaf 5 s5x701 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x702 : loses 5 s5x702 :=
  leaf 5 s5x702 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x703 : loses 5 s5x703 :=
  leaf 5 s5x703 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x704 : loses 5 s5x704 :=
  leaf 5 s5x704 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x705 : loses 5 s5x705 :=
  leaf 5 s5x705 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x706 : loses 5 s5x706 :=
  leaf 5 s5x706 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x707 : loses 5 s5x707 :=
  leaf 5 s5x707 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x708 : loses 5 s5x708 :=
  leaf 5 s5x708 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x709 : loses 5 s5x709 :=
  leaf 5 s5x709 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x710 : loses 5 s5x710 :=
  leaf 5 s5x710 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x711 : loses 5 s5x711 :=
  leaf 5 s5x711 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x712 : loses 5 s5x712 :=
  leaf 5 s5x712 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x713 : loses 5 s5x713 :=
  leaf 5 s5x713 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x714 : loses 5 s5x714 :=
  leaf 5 s5x714 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x715 : loses 5 s5x715 :=
  leaf 5 s5x715 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x716 : loses 5 s5x716 :=
  leaf 5 s5x716 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x717 : loses 5 s5x717 :=
  leaf 5 s5x717 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x718 : loses 5 s5x718 :=
  leaf 5 s5x718 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x719 : loses 5 s5x719 :=
  leaf 5 s5x719 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x720 : loses 5 s5x720 :=
  leaf 5 s5x720 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x721 : loses 5 s5x721 :=
  leaf 5 s5x721 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x722 : loses 5 s5x722 :=
  leaf 5 s5x722 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x723 : loses 5 s5x723 :=
  leaf 5 s5x723 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x724 : loses 5 s5x724 :=
  leaf 5 s5x724 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x725 : loses 5 s5x725 :=
  leaf 5 s5x725 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x726 : loses 5 s5x726 :=
  leaf 5 s5x726 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x727 : loses 5 s5x727 :=
  leaf 5 s5x727 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x728 : loses 5 s5x728 :=
  leaf 5 s5x728 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x729 : loses 5 s5x729 :=
  leaf 5 s5x729 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x730 : loses 5 s5x730 :=
  leaf 5 s5x730 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x731 : loses 5 s5x731 :=
  leaf 5 s5x731 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x732 : loses 5 s5x732 :=
  leaf 5 s5x732 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x733 : loses 5 s5x733 :=
  leaf 5 s5x733 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x734 : loses 5 s5x734 :=
  leaf 5 s5x734 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x735 : loses 5 s5x735 :=
  leaf 5 s5x735 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x736 : loses 5 s5x736 :=
  leaf 5 s5x736 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x737 : loses 5 s5x737 :=
  leaf 5 s5x737 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x738 : loses 5 s5x738 :=
  leaf 5 s5x738 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x739 : loses 5 s5x739 :=
  leaf 5 s5x739 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x740 : loses 5 s5x740 :=
  leaf 5 s5x740 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x741 : loses 5 s5x741 :=
  leaf 5 s5x741 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x742 : loses 5 s5x742 :=
  leaf 5 s5x742 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x743 : loses 5 s5x743 :=
  leaf 5 s5x743 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x744 : loses 5 s5x744 :=
  leaf 5 s5x744 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x745 : loses 5 s5x745 :=
  leaf 5 s5x745 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x746 : loses 5 s5x746 :=
  leaf 5 s5x746 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x747 : loses 5 s5x747 :=
  leaf 5 s5x747 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x748 : loses 5 s5x748 :=
  leaf 5 s5x748 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x749 : loses 5 s5x749 :=
  leaf 5 s5x749 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x750 : loses 5 s5x750 :=
  leaf 5 s5x750 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x751 : loses 5 s5x751 :=
  leaf 5 s5x751 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x752 : loses 5 s5x752 :=
  leaf 5 s5x752 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x753 : loses 5 s5x753 :=
  leaf 5 s5x753 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x754 : loses 5 s5x754 :=
  leaf 5 s5x754 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x755 : loses 5 s5x755 :=
  leaf 5 s5x755 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x756 : loses 5 s5x756 :=
  leaf 5 s5x756 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x757 : loses 5 s5x757 :=
  leaf 5 s5x757 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x758 : loses 5 s5x758 :=
  leaf 5 s5x758 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x759 : loses 5 s5x759 :=
  leaf 5 s5x759 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x760 : loses 5 s5x760 :=
  leaf 5 s5x760 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x761 : loses 5 s5x761 :=
  leaf 5 s5x761 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x762 : loses 5 s5x762 :=
  leaf 5 s5x762 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x763 : loses 5 s5x763 :=
  leaf 5 s5x763 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x764 : loses 5 s5x764 :=
  leaf 5 s5x764 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x765 : loses 5 s5x765 :=
  leaf 5 s5x765 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x766 : loses 5 s5x766 :=
  leaf 5 s5x766 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x767 : loses 5 s5x767 :=
  leaf 5 s5x767 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x768 : loses 5 s5x768 :=
  leaf 5 s5x768 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x769 : loses 5 s5x769 :=
  leaf 5 s5x769 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x770 : loses 5 s5x770 :=
  leaf 5 s5x770 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x771 : loses 5 s5x771 :=
  leaf 5 s5x771 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x772 : loses 5 s5x772 :=
  leaf 5 s5x772 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x773 : loses 5 s5x773 :=
  leaf 5 s5x773 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x774 : loses 5 s5x774 :=
  leaf 5 s5x774 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x775 : loses 5 s5x775 :=
  leaf 5 s5x775 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x776 : loses 5 s5x776 :=
  leaf 5 s5x776 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x777 : loses 5 s5x777 :=
  leaf 5 s5x777 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x778 : loses 5 s5x778 :=
  leaf 5 s5x778 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x779 : loses 5 s5x779 :=
  leaf 5 s5x779 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x780 : loses 5 s5x780 :=
  leaf 5 s5x780 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x781 : loses 5 s5x781 :=
  leaf 5 s5x781 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x782 : loses 5 s5x782 :=
  leaf 5 s5x782 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x783 : loses 5 s5x783 :=
  leaf 5 s5x783 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x784 : loses 5 s5x784 :=
  leaf 5 s5x784 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x785 : loses 5 s5x785 :=
  leaf 5 s5x785 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x786 : loses 5 s5x786 :=
  leaf 5 s5x786 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x787 : loses 5 s5x787 :=
  leaf 5 s5x787 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x788 : loses 5 s5x788 :=
  leaf 5 s5x788 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x789 : loses 5 s5x789 :=
  leaf 5 s5x789 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x790 : loses 5 s5x790 :=
  leaf 5 s5x790 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x791 : loses 5 s5x791 :=
  leaf 5 s5x791 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x792 : loses 5 s5x792 :=
  leaf 5 s5x792 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x793 : loses 5 s5x793 :=
  leaf 5 s5x793 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x794 : loses 5 s5x794 :=
  leaf 5 s5x794 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x795 : loses 5 s5x795 :=
  leaf 5 s5x795 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x796 : loses 5 s5x796 :=
  leaf 5 s5x796 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x797 : loses 5 s5x797 :=
  leaf 5 s5x797 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x798 : loses 5 s5x798 :=
  leaf 5 s5x798 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x799 : loses 5 s5x799 :=
  leaf 5 s5x799 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x800 : loses 5 s5x800 :=
  leaf 5 s5x800 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x801 : loses 5 s5x801 :=
  leaf 5 s5x801 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x802 : loses 5 s5x802 :=
  leaf 5 s5x802 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x803 : loses 5 s5x803 :=
  leaf 5 s5x803 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x804 : loses 5 s5x804 :=
  leaf 5 s5x804 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x805 : loses 5 s5x805 :=
  leaf 5 s5x805 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x806 : loses 5 s5x806 :=
  leaf 5 s5x806 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x807 : loses 5 s5x807 :=
  leaf 5 s5x807 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x808 : loses 5 s5x808 :=
  leaf 5 s5x808 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x809 : loses 5 s5x809 :=
  leaf 5 s5x809 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x810 : loses 5 s5x810 :=
  leaf 5 s5x810 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x811 : loses 5 s5x811 :=
  leaf 5 s5x811 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x812 : loses 5 s5x812 :=
  leaf 5 s5x812 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x813 : loses 5 s5x813 :=
  leaf 5 s5x813 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x814 : loses 5 s5x814 :=
  leaf 5 s5x814 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x815 : loses 5 s5x815 :=
  leaf 5 s5x815 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x816 : loses 5 s5x816 :=
  leaf 5 s5x816 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x817 : loses 5 s5x817 :=
  leaf 5 s5x817 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x818 : loses 5 s5x818 :=
  leaf 5 s5x818 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x819 : loses 5 s5x819 :=
  leaf 5 s5x819 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x820 : loses 5 s5x820 :=
  leaf 5 s5x820 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x821 : loses 5 s5x821 :=
  leaf 5 s5x821 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x822 : loses 5 s5x822 :=
  leaf 5 s5x822 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x823 : loses 5 s5x823 :=
  leaf 5 s5x823 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x824 : loses 5 s5x824 :=
  leaf 5 s5x824 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x825 : loses 5 s5x825 :=
  leaf 5 s5x825 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x826 : loses 5 s5x826 :=
  leaf 5 s5x826 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x827 : loses 5 s5x827 :=
  leaf 5 s5x827 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x828 : loses 5 s5x828 :=
  leaf 5 s5x828 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x829 : loses 5 s5x829 :=
  leaf 5 s5x829 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x830 : loses 5 s5x830 :=
  leaf 5 s5x830 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x831 : loses 5 s5x831 :=
  leaf 5 s5x831 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x832 : loses 5 s5x832 :=
  leaf 5 s5x832 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x833 : loses 5 s5x833 :=
  leaf 5 s5x833 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x834 : loses 5 s5x834 :=
  leaf 5 s5x834 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x835 : loses 5 s5x835 :=
  leaf 5 s5x835 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x836 : loses 5 s5x836 :=
  leaf 5 s5x836 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x837 : loses 5 s5x837 :=
  leaf 5 s5x837 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x838 : loses 5 s5x838 :=
  leaf 5 s5x838 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x839 : loses 5 s5x839 :=
  leaf 5 s5x839 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x840 : loses 5 s5x840 :=
  leaf 5 s5x840 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x841 : loses 5 s5x841 :=
  leaf 5 s5x841 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x842 : loses 5 s5x842 :=
  leaf 5 s5x842 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x843 : loses 5 s5x843 :=
  leaf 5 s5x843 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x844 : loses 5 s5x844 :=
  leaf 5 s5x844 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x845 : loses 5 s5x845 :=
  leaf 5 s5x845 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x846 : loses 5 s5x846 :=
  leaf 5 s5x846 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x847 : loses 5 s5x847 :=
  leaf 5 s5x847 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x848 : loses 5 s5x848 :=
  leaf 5 s5x848 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x849 : loses 5 s5x849 :=
  leaf 5 s5x849 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x850 : loses 5 s5x850 :=
  leaf 5 s5x850 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x851 : loses 5 s5x851 :=
  leaf 5 s5x851 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x852 : loses 5 s5x852 :=
  leaf 5 s5x852 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x853 : loses 5 s5x853 :=
  leaf 5 s5x853 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x854 : loses 5 s5x854 :=
  leaf 5 s5x854 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x855 : loses 5 s5x855 :=
  leaf 5 s5x855 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x856 : loses 5 s5x856 :=
  leaf 5 s5x856 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x857 : loses 5 s5x857 :=
  leaf 5 s5x857 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x858 : loses 5 s5x858 :=
  leaf 5 s5x858 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x859 : loses 5 s5x859 :=
  leaf 5 s5x859 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x860 : loses 5 s5x860 :=
  leaf 5 s5x860 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x861 : loses 5 s5x861 :=
  leaf 5 s5x861 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x862 : loses 5 s5x862 :=
  leaf 5 s5x862 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x863 : loses 5 s5x863 :=
  leaf 5 s5x863 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x864 : loses 5 s5x864 :=
  leaf 5 s5x864 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x865 : loses 5 s5x865 :=
  leaf 5 s5x865 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x866 : loses 5 s5x866 :=
  leaf 5 s5x866 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x867 : loses 5 s5x867 :=
  leaf 5 s5x867 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x868 : loses 5 s5x868 :=
  leaf 5 s5x868 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x869 : loses 5 s5x869 :=
  leaf 5 s5x869 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x870 : loses 5 s5x870 :=
  leaf 5 s5x870 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x871 : loses 5 s5x871 :=
  leaf 5 s5x871 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x872 : loses 5 s5x872 :=
  leaf 5 s5x872 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x873 : loses 5 s5x873 :=
  leaf 5 s5x873 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x874 : loses 5 s5x874 :=
  leaf 5 s5x874 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x875 : loses 5 s5x875 :=
  leaf 5 s5x875 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x876 : loses 5 s5x876 :=
  leaf 5 s5x876 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x877 : loses 5 s5x877 :=
  leaf 5 s5x877 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x878 : loses 5 s5x878 :=
  leaf 5 s5x878 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x879 : loses 5 s5x879 :=
  leaf 5 s5x879 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x880 : loses 5 s5x880 :=
  leaf 5 s5x880 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x881 : loses 5 s5x881 :=
  leaf 5 s5x881 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x882 : loses 5 s5x882 :=
  leaf 5 s5x882 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x883 : loses 5 s5x883 :=
  leaf 5 s5x883 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x884 : loses 5 s5x884 :=
  leaf 5 s5x884 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x885 : loses 5 s5x885 :=
  leaf 5 s5x885 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x886 : loses 5 s5x886 :=
  leaf 5 s5x886 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x887 : loses 5 s5x887 :=
  leaf 5 s5x887 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x888 : loses 5 s5x888 :=
  leaf 5 s5x888 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x889 : loses 5 s5x889 :=
  leaf 5 s5x889 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x890 : loses 5 s5x890 :=
  leaf 5 s5x890 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x891 : loses 5 s5x891 :=
  leaf 5 s5x891 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x892 : loses 5 s5x892 :=
  leaf 5 s5x892 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x893 : loses 5 s5x893 :=
  leaf 5 s5x893 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x894 : loses 5 s5x894 :=
  leaf 5 s5x894 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x895 : loses 5 s5x895 :=
  leaf 5 s5x895 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x896 : loses 5 s5x896 :=
  leaf 5 s5x896 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x897 : loses 5 s5x897 :=
  leaf 5 s5x897 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x898 : loses 5 s5x898 :=
  leaf 5 s5x898 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x899 : loses 5 s5x899 :=
  leaf 5 s5x899 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x900 : loses 5 s5x900 :=
  leaf 5 s5x900 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x901 : loses 5 s5x901 :=
  leaf 5 s5x901 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x902 : loses 5 s5x902 :=
  leaf 5 s5x902 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x903 : loses 5 s5x903 :=
  leaf 5 s5x903 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x904 : loses 5 s5x904 :=
  leaf 5 s5x904 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x905 : loses 5 s5x905 :=
  leaf 5 s5x905 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x906 : loses 5 s5x906 :=
  leaf 5 s5x906 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x907 : loses 5 s5x907 :=
  leaf 5 s5x907 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x908 : loses 5 s5x908 :=
  leaf 5 s5x908 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x909 : loses 5 s5x909 :=
  leaf 5 s5x909 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x910 : loses 5 s5x910 :=
  leaf 5 s5x910 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x911 : loses 5 s5x911 :=
  leaf 5 s5x911 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x912 : loses 5 s5x912 :=
  leaf 5 s5x912 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x913 : loses 5 s5x913 :=
  leaf 5 s5x913 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x914 : loses 5 s5x914 :=
  leaf 5 s5x914 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x915 : loses 5 s5x915 :=
  leaf 5 s5x915 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x916 : loses 5 s5x916 :=
  leaf 5 s5x916 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x917 : loses 5 s5x917 :=
  leaf 5 s5x917 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x918 : loses 5 s5x918 :=
  leaf 5 s5x918 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x919 : loses 5 s5x919 :=
  leaf 5 s5x919 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x920 : loses 5 s5x920 :=
  leaf 5 s5x920 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x921 : loses 5 s5x921 :=
  leaf 5 s5x921 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x922 : loses 5 s5x922 :=
  leaf 5 s5x922 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x923 : loses 5 s5x923 :=
  leaf 5 s5x923 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x924 : loses 5 s5x924 :=
  leaf 5 s5x924 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x925 : loses 5 s5x925 :=
  leaf 5 s5x925 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x926 : loses 5 s5x926 :=
  leaf 5 s5x926 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x927 : loses 5 s5x927 :=
  leaf 5 s5x927 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x928 : loses 5 s5x928 :=
  leaf 5 s5x928 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x929 : loses 5 s5x929 :=
  leaf 5 s5x929 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x930 : loses 5 s5x930 :=
  leaf 5 s5x930 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x931 : loses 5 s5x931 :=
  leaf 5 s5x931 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x932 : loses 5 s5x932 :=
  leaf 5 s5x932 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x933 : loses 5 s5x933 :=
  leaf 5 s5x933 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x934 : loses 5 s5x934 :=
  leaf 5 s5x934 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x935 : loses 5 s5x935 :=
  leaf 5 s5x935 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x936 : loses 5 s5x936 :=
  leaf 5 s5x936 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x937 : loses 5 s5x937 :=
  leaf 5 s5x937 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x938 : loses 5 s5x938 :=
  leaf 5 s5x938 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x939 : loses 5 s5x939 :=
  leaf 5 s5x939 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x940 : loses 5 s5x940 :=
  leaf 5 s5x940 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x941 : loses 5 s5x941 :=
  leaf 5 s5x941 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x942 : loses 5 s5x942 :=
  leaf 5 s5x942 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x943 : loses 5 s5x943 :=
  leaf 5 s5x943 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x944 : loses 5 s5x944 :=
  leaf 5 s5x944 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x945 : loses 5 s5x945 :=
  leaf 5 s5x945 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x946 : loses 5 s5x946 :=
  leaf 5 s5x946 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x947 : loses 5 s5x947 :=
  leaf 5 s5x947 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x948 : loses 5 s5x948 :=
  leaf 5 s5x948 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x949 : loses 5 s5x949 :=
  leaf 5 s5x949 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x950 : loses 5 s5x950 :=
  leaf 5 s5x950 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x951 : loses 5 s5x951 :=
  leaf 5 s5x951 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x952 : loses 5 s5x952 :=
  leaf 5 s5x952 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x953 : loses 5 s5x953 :=
  leaf 5 s5x953 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x954 : loses 5 s5x954 :=
  leaf 5 s5x954 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x955 : loses 5 s5x955 :=
  leaf 5 s5x955 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x956 : loses 5 s5x956 :=
  leaf 5 s5x956 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x957 : loses 5 s5x957 :=
  leaf 5 s5x957 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x958 : loses 5 s5x958 :=
  leaf 5 s5x958 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x959 : loses 5 s5x959 :=
  leaf 5 s5x959 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x960 : loses 5 s5x960 :=
  leaf 5 s5x960 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x961 : loses 5 s5x961 :=
  leaf 5 s5x961 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x962 : loses 5 s5x962 :=
  leaf 5 s5x962 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x963 : loses 5 s5x963 :=
  leaf 5 s5x963 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x964 : loses 5 s5x964 :=
  leaf 5 s5x964 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x965 : loses 5 s5x965 :=
  leaf 5 s5x965 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x966 : loses 5 s5x966 :=
  leaf 5 s5x966 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x967 : loses 5 s5x967 :=
  leaf 5 s5x967 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x968 : loses 5 s5x968 :=
  leaf 5 s5x968 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x969 : loses 5 s5x969 :=
  leaf 5 s5x969 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x970 : loses 5 s5x970 :=
  leaf 5 s5x970 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x971 : loses 5 s5x971 :=
  leaf 5 s5x971 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x972 : loses 5 s5x972 :=
  leaf 5 s5x972 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x973 : loses 5 s5x973 :=
  leaf 5 s5x973 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x974 : loses 5 s5x974 :=
  leaf 5 s5x974 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x975 : loses 5 s5x975 :=
  leaf 5 s5x975 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x976 : loses 5 s5x976 :=
  leaf 5 s5x976 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x977 : loses 5 s5x977 :=
  leaf 5 s5x977 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x978 : loses 5 s5x978 :=
  leaf 5 s5x978 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x979 : loses 5 s5x979 :=
  leaf 5 s5x979 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x980 : loses 5 s5x980 :=
  leaf 5 s5x980 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x981 : loses 5 s5x981 :=
  leaf 5 s5x981 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x982 : loses 5 s5x982 :=
  leaf 5 s5x982 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x983 : loses 5 s5x983 :=
  leaf 5 s5x983 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x984 : loses 5 s5x984 :=
  leaf 5 s5x984 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x985 : loses 5 s5x985 :=
  leaf 5 s5x985 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x986 : loses 5 s5x986 :=
  leaf 5 s5x986 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x987 : loses 5 s5x987 :=
  leaf 5 s5x987 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x988 : loses 5 s5x988 :=
  leaf 5 s5x988 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x989 : loses 5 s5x989 :=
  leaf 5 s5x989 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x990 : loses 5 s5x990 :=
  leaf 5 s5x990 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x991 : loses 5 s5x991 :=
  leaf 5 s5x991 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x992 : loses 5 s5x992 :=
  leaf 5 s5x992 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x993 : loses 5 s5x993 :=
  leaf 5 s5x993 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x994 : loses 5 s5x994 :=
  leaf 5 s5x994 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x995 : loses 5 s5x995 :=
  leaf 5 s5x995 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x996 : loses 5 s5x996 :=
  leaf 5 s5x996 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x997 : loses 5 s5x997 :=
  leaf 5 s5x997 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x998 : loses 5 s5x998 :=
  leaf 5 s5x998 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x999 : loses 5 s5x999 :=
  leaf 5 s5x999 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x1000 : loses 5 s5x1000 :=
  leaf 5 s5x1000 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x1001 : loses 5 s5x1001 :=
  leaf 5 s5x1001 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x1002 : loses 5 s5x1002 :=
  leaf 5 s5x1002 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x1003 : loses 5 s5x1003 :=
  leaf 5 s5x1003 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x1004 : loses 5 s5x1004 :=
  leaf 5 s5x1004 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x1005 : loses 5 s5x1005 :=
  leaf 5 s5x1005 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x1006 : loses 5 s5x1006 :=
  leaf 5 s5x1006 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x1007 : loses 5 s5x1007 :=
  leaf 5 s5x1007 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x1008 : loses 5 s5x1008 :=
  leaf 5 s5x1008 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x1009 : loses 5 s5x1009 :=
  leaf 5 s5x1009 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x1010 : loses 5 s5x1010 :=
  leaf 5 s5x1010 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x1011 : loses 5 s5x1011 :=
  leaf 5 s5x1011 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x1012 : loses 5 s5x1012 :=
  leaf 5 s5x1012 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x1013 : loses 5 s5x1013 :=
  leaf 5 s5x1013 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x1014 : loses 5 s5x1014 :=
  leaf 5 s5x1014 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x1015 : loses 5 s5x1015 :=
  leaf 5 s5x1015 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x1016 : loses 5 s5x1016 :=
  leaf 5 s5x1016 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x1017 : loses 5 s5x1017 :=
  leaf 5 s5x1017 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x1018 : loses 5 s5x1018 :=
  leaf 5 s5x1018 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x1019 : loses 5 s5x1019 :=
  leaf 5 s5x1019 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x1020 : loses 5 s5x1020 :=
  leaf 5 s5x1020 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x1021 : loses 5 s5x1021 :=
  leaf 5 s5x1021 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x1022 : loses 5 s5x1022 :=
  leaf 5 s5x1022 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x1023 : loses 5 s5x1023 :=
  leaf 5 s5x1023 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x1024 : loses 5 s5x1024 :=
  leaf 5 s5x1024 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x1025 : loses 5 s5x1025 :=
  leaf 5 s5x1025 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x1026 : loses 5 s5x1026 :=
  leaf 5 s5x1026 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x1027 : loses 5 s5x1027 :=
  leaf 5 s5x1027 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x1028 : loses 5 s5x1028 :=
  leaf 5 s5x1028 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x1029 : loses 5 s5x1029 :=
  leaf 5 s5x1029 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x1030 : loses 5 s5x1030 :=
  leaf 5 s5x1030 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x1031 : loses 5 s5x1031 :=
  leaf 5 s5x1031 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x1032 : loses 5 s5x1032 :=
  leaf 5 s5x1032 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x1033 : loses 5 s5x1033 :=
  leaf 5 s5x1033 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x1034 : loses 5 s5x1034 :=
  leaf 5 s5x1034 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x1035 : loses 5 s5x1035 :=
  leaf 5 s5x1035 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x1036 : loses 5 s5x1036 :=
  leaf 5 s5x1036 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x1037 : loses 5 s5x1037 :=
  leaf 5 s5x1037 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x1038 : loses 5 s5x1038 :=
  leaf 5 s5x1038 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x1039 : loses 5 s5x1039 :=
  leaf 5 s5x1039 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x1040 : loses 5 s5x1040 :=
  leaf 5 s5x1040 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x1041 : loses 5 s5x1041 :=
  leaf 5 s5x1041 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x1042 : loses 5 s5x1042 :=
  leaf 5 s5x1042 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x1043 : loses 5 s5x1043 :=
  leaf 5 s5x1043 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x1044 : loses 5 s5x1044 :=
  leaf 5 s5x1044 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x1045 : loses 5 s5x1045 :=
  leaf 5 s5x1045 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x1046 : loses 5 s5x1046 :=
  leaf 5 s5x1046 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x1047 : loses 5 s5x1047 :=
  leaf 5 s5x1047 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x1048 : loses 5 s5x1048 :=
  leaf 5 s5x1048 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x1049 : loses 5 s5x1049 :=
  leaf 5 s5x1049 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x1050 : loses 5 s5x1050 :=
  leaf 5 s5x1050 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x1051 : loses 5 s5x1051 :=
  leaf 5 s5x1051 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x1052 : loses 5 s5x1052 :=
  leaf 5 s5x1052 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x1053 : loses 5 s5x1053 :=
  leaf 5 s5x1053 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x1054 : loses 5 s5x1054 :=
  leaf 5 s5x1054 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x1055 : loses 5 s5x1055 :=
  leaf 5 s5x1055 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x1056 : loses 5 s5x1056 :=
  leaf 5 s5x1056 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x1057 : loses 5 s5x1057 :=
  leaf 5 s5x1057 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x1058 : loses 5 s5x1058 :=
  leaf 5 s5x1058 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x1059 : loses 5 s5x1059 :=
  leaf 5 s5x1059 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x1060 : loses 5 s5x1060 :=
  leaf 5 s5x1060 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x1061 : loses 5 s5x1061 :=
  leaf 5 s5x1061 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x1062 : loses 5 s5x1062 :=
  leaf 5 s5x1062 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b5x1063 : loses 5 s5x1063 :=
  leaf 5 s5x1063 (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x0 : loses 6 s6x0 :=
  certify 5 s6x0 [s5x0, s5x1, s5x2, s5x3, s5x4, s5x5, s5x6, s5x7, s5x8, s5x9, s5x10, s5x11, s5x12, s5x13, s5x14, s5x15, s5x16, s5x17, s5x18, s5x19, s5x20, s5x21, s5x22, s5x23, s5x24, s5x25, s5x26, s5x27, s5x28, s5x29, s5x30, s5x31, s5x32, s5x33, s5x34, s5x35, s5x36, s5x37, s5x38, s5x39, s5x40, s5x41, s5x42]
    (moreKids b5x0 (moreKids b5x1 (moreKids b5x2 (moreKids b5x3 (moreKids b5x4 (moreKids b5x5 (moreKids b5x6 (moreKids b5x7 (moreKids b5x8 (moreKids b5x9 (moreKids b5x10 (moreKids b5x11 (moreKids b5x12 (moreKids b5x13 (moreKids b5x14 (moreKids b5x15 (moreKids b5x16 (moreKids b5x17 (moreKids b5x18 (moreKids b5x19 (moreKids b5x20 (moreKids b5x21 (moreKids b5x22 (moreKids b5x23 (moreKids b5x24 (moreKids b5x25 (moreKids b5x26 (moreKids b5x27 (moreKids b5x28 (moreKids b5x29 (moreKids b5x30 (moreKids b5x31 (moreKids b5x32 (moreKids b5x33 (moreKids b5x34 (moreKids b5x35 (moreKids b5x36 (moreKids b5x37 (moreKids b5x38 (moreKids b5x39 (moreKids b5x40 (moreKids b5x41 (moreKids b5x42 (noKids 5))))))))))))))))))))))))))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x1 : loses 6 s6x1 :=
  certify 5 s6x1 [s5x43, s5x44, s5x45, s5x46, s5x47, s5x48, s5x49, s5x50, s5x51, s5x52, s5x53, s5x54, s5x55, s5x56, s5x57, s5x58, s5x59, s5x60, s5x61, s5x62, s5x63, s5x64, s5x65, s5x66, s5x67, s5x68, s5x69, s5x70, s5x71, s5x72, s5x73, s5x74, s5x75, s5x76, s5x77, s5x78, s5x79, s5x80, s5x81, s5x82, s5x83, s5x84, s5x85, s5x86]
    (moreKids b5x43 (moreKids b5x44 (moreKids b5x45 (moreKids b5x46 (moreKids b5x47 (moreKids b5x48 (moreKids b5x49 (moreKids b5x50 (moreKids b5x51 (moreKids b5x52 (moreKids b5x53 (moreKids b5x54 (moreKids b5x55 (moreKids b5x56 (moreKids b5x57 (moreKids b5x58 (moreKids b5x59 (moreKids b5x60 (moreKids b5x61 (moreKids b5x62 (moreKids b5x63 (moreKids b5x64 (moreKids b5x65 (moreKids b5x66 (moreKids b5x67 (moreKids b5x68 (moreKids b5x69 (moreKids b5x70 (moreKids b5x71 (moreKids b5x72 (moreKids b5x73 (moreKids b5x74 (moreKids b5x75 (moreKids b5x76 (moreKids b5x77 (moreKids b5x78 (moreKids b5x79 (moreKids b5x80 (moreKids b5x81 (moreKids b5x82 (moreKids b5x83 (moreKids b5x84 (moreKids b5x85 (moreKids b5x86 (noKids 5)))))))))))))))))))))))))))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x2 : loses 6 s6x2 :=
  certify 5 s6x2 [s5x1, s5x3, s5x4, s5x6, s5x11, s5x13, s5x17, s5x19, s5x23, s5x25, s5x26, s5x27, s5x47, s5x48, s5x49, s5x50, s5x51, s5x52, s5x58, s5x59, s5x65, s5x66, s5x87, s5x88, s5x89, s5x90, s5x91, s5x92, s5x93, s5x94, s5x95, s5x96, s5x97, s5x98, s5x99, s5x100, s5x101, s5x102, s5x103, s5x104, s5x105, s5x106, s5x107, s5x108, s5x109, s5x110, s5x111, s5x112, s5x113, s5x114, s5x115, s5x116, s5x117, s5x118, s5x119]
    (moreKids b5x1 (moreKids b5x3 (moreKids b5x4 (moreKids b5x6 (moreKids b5x11 (moreKids b5x13 (moreKids b5x17 (moreKids b5x19 (moreKids b5x23 (moreKids b5x25 (moreKids b5x26 (moreKids b5x27 (moreKids b5x47 (moreKids b5x48 (moreKids b5x49 (moreKids b5x50 (moreKids b5x51 (moreKids b5x52 (moreKids b5x58 (moreKids b5x59 (moreKids b5x65 (moreKids b5x66 (moreKids b5x87 (moreKids b5x88 (moreKids b5x89 (moreKids b5x90 (moreKids b5x91 (moreKids b5x92 (moreKids b5x93 (moreKids b5x94 (moreKids b5x95 (moreKids b5x96 (moreKids b5x97 (moreKids b5x98 (moreKids b5x99 (moreKids b5x100 (moreKids b5x101 (moreKids b5x102 (moreKids b5x103 (moreKids b5x104 (moreKids b5x105 (moreKids b5x106 (moreKids b5x107 (moreKids b5x108 (moreKids b5x109 (moreKids b5x110 (moreKids b5x111 (moreKids b5x112 (moreKids b5x113 (moreKids b5x114 (moreKids b5x115 (moreKids b5x116 (moreKids b5x117 (moreKids b5x118 (moreKids b5x119 (noKids 5))))))))))))))))))))))))))))))))))))))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x3 : loses 6 s6x3 :=
  certify 5 s6x3 [s5x3, s5x120, s5x121, s5x122, s5x123, s5x124, s5x125, s5x126, s5x127, s5x128, s5x129, s5x130, s5x131, s5x132, s5x133, s5x134, s5x135, s5x136, s5x137, s5x138, s5x139, s5x140, s5x141, s5x142, s5x143, s5x144, s5x145, s5x146, s5x147, s5x148, s5x149, s5x150, s5x151, s5x152, s5x153, s5x154, s5x155, s5x156, s5x157, s5x158, s5x159, s5x160, s5x161, s5x162, s5x163]
    (moreKids b5x3 (moreKids b5x120 (moreKids b5x121 (moreKids b5x122 (moreKids b5x123 (moreKids b5x124 (moreKids b5x125 (moreKids b5x126 (moreKids b5x127 (moreKids b5x128 (moreKids b5x129 (moreKids b5x130 (moreKids b5x131 (moreKids b5x132 (moreKids b5x133 (moreKids b5x134 (moreKids b5x135 (moreKids b5x136 (moreKids b5x137 (moreKids b5x138 (moreKids b5x139 (moreKids b5x140 (moreKids b5x141 (moreKids b5x142 (moreKids b5x143 (moreKids b5x144 (moreKids b5x145 (moreKids b5x146 (moreKids b5x147 (moreKids b5x148 (moreKids b5x149 (moreKids b5x150 (moreKids b5x151 (moreKids b5x152 (moreKids b5x153 (moreKids b5x154 (moreKids b5x155 (moreKids b5x156 (moreKids b5x157 (moreKids b5x158 (moreKids b5x159 (moreKids b5x160 (moreKids b5x161 (moreKids b5x162 (moreKids b5x163 (noKids 5))))))))))))))))))))))))))))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x4 : loses 6 s6x4 :=
  certify 5 s6x4 [s5x2, s5x4, s5x6, s5x7, s5x11, s5x13, s5x17, s5x19, s5x23, s5x25, s5x87, s5x123, s5x124, s5x125, s5x126, s5x131, s5x132, s5x137, s5x138, s5x164, s5x165, s5x166, s5x167, s5x168, s5x169, s5x170, s5x171, s5x172, s5x173, s5x174, s5x175, s5x176, s5x177, s5x178, s5x179, s5x180, s5x181, s5x182, s5x183, s5x184, s5x185, s5x186, s5x187, s5x188, s5x189, s5x190, s5x191, s5x192, s5x193, s5x194, s5x195, s5x196, s5x197]
    (moreKids b5x2 (moreKids b5x4 (moreKids b5x6 (moreKids b5x7 (moreKids b5x11 (moreKids b5x13 (moreKids b5x17 (moreKids b5x19 (moreKids b5x23 (moreKids b5x25 (moreKids b5x87 (moreKids b5x123 (moreKids b5x124 (moreKids b5x125 (moreKids b5x126 (moreKids b5x131 (moreKids b5x132 (moreKids b5x137 (moreKids b5x138 (moreKids b5x164 (moreKids b5x165 (moreKids b5x166 (moreKids b5x167 (moreKids b5x168 (moreKids b5x169 (moreKids b5x170 (moreKids b5x171 (moreKids b5x172 (moreKids b5x173 (moreKids b5x174 (moreKids b5x175 (moreKids b5x176 (moreKids b5x177 (moreKids b5x178 (moreKids b5x179 (moreKids b5x180 (moreKids b5x181 (moreKids b5x182 (moreKids b5x183 (moreKids b5x184 (moreKids b5x185 (moreKids b5x186 (moreKids b5x187 (moreKids b5x188 (moreKids b5x189 (moreKids b5x190 (moreKids b5x191 (moreKids b5x192 (moreKids b5x193 (moreKids b5x194 (moreKids b5x195 (moreKids b5x196 (moreKids b5x197 (noKids 5))))))))))))))))))))))))))))))))))))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x5 : loses 6 s6x5 :=
  certify 5 s6x5 [s5x6, s5x123, s5x142, s5x164, s5x198, s5x199, s5x200, s5x201, s5x202, s5x203, s5x204, s5x205, s5x206, s5x207, s5x208, s5x209, s5x210, s5x211, s5x212, s5x213, s5x214, s5x215, s5x216, s5x217, s5x218, s5x219, s5x220, s5x221, s5x222, s5x223, s5x224, s5x225, s5x226, s5x227, s5x228, s5x229, s5x230, s5x231, s5x232, s5x233, s5x234, s5x235, s5x236, s5x237]
    (moreKids b5x6 (moreKids b5x123 (moreKids b5x142 (moreKids b5x164 (moreKids b5x198 (moreKids b5x199 (moreKids b5x200 (moreKids b5x201 (moreKids b5x202 (moreKids b5x203 (moreKids b5x204 (moreKids b5x205 (moreKids b5x206 (moreKids b5x207 (moreKids b5x208 (moreKids b5x209 (moreKids b5x210 (moreKids b5x211 (moreKids b5x212 (moreKids b5x213 (moreKids b5x214 (moreKids b5x215 (moreKids b5x216 (moreKids b5x217 (moreKids b5x218 (moreKids b5x219 (moreKids b5x220 (moreKids b5x221 (moreKids b5x222 (moreKids b5x223 (moreKids b5x224 (moreKids b5x225 (moreKids b5x226 (moreKids b5x227 (moreKids b5x228 (moreKids b5x229 (moreKids b5x230 (moreKids b5x231 (moreKids b5x232 (moreKids b5x233 (moreKids b5x234 (moreKids b5x235 (moreKids b5x236 (moreKids b5x237 (noKids 5)))))))))))))))))))))))))))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x6 : loses 6 s6x6 :=
  certify 5 s6x6 [s5x1, s5x3, s5x5, s5x7, s5x11, s5x13, s5x17, s5x19, s5x23, s5x25, s5x47, s5x48, s5x88, s5x123, s5x124, s5x164, s5x177, s5x202, s5x203, s5x207, s5x208, s5x212, s5x213, s5x238, s5x239, s5x240, s5x241, s5x242, s5x243, s5x244, s5x245, s5x246, s5x247, s5x248, s5x249, s5x250, s5x251, s5x252, s5x253, s5x254, s5x255, s5x256, s5x257, s5x258, s5x259, s5x260, s5x261, s5x262, s5x263, s5x264, s5x265, s5x266, s5x267, s5x268, s5x269, s5x270, s5x271, s5x272, s5x273, s5x274, s5x275, s5x276, s5x277, s5x278]
    (moreKids b5x1 (moreKids b5x3 (moreKids b5x5 (moreKids b5x7 (moreKids b5x11 (moreKids b5x13 (moreKids b5x17 (moreKids b5x19 (moreKids b5x23 (moreKids b5x25 (moreKids b5x47 (moreKids b5x48 (moreKids b5x88 (moreKids b5x123 (moreKids b5x124 (moreKids b5x164 (moreKids b5x177 (moreKids b5x202 (moreKids b5x203 (moreKids b5x207 (moreKids b5x208 (moreKids b5x212 (moreKids b5x213 (moreKids b5x238 (moreKids b5x239 (moreKids b5x240 (moreKids b5x241 (moreKids b5x242 (moreKids b5x243 (moreKids b5x244 (moreKids b5x245 (moreKids b5x246 (moreKids b5x247 (moreKids b5x248 (moreKids b5x249 (moreKids b5x250 (moreKids b5x251 (moreKids b5x252 (moreKids b5x253 (moreKids b5x254 (moreKids b5x255 (moreKids b5x256 (moreKids b5x257 (moreKids b5x258 (moreKids b5x259 (moreKids b5x260 (moreKids b5x261 (moreKids b5x262 (moreKids b5x263 (moreKids b5x264 (moreKids b5x265 (moreKids b5x266 (moreKids b5x267 (moreKids b5x268 (moreKids b5x269 (moreKids b5x270 (moreKids b5x271 (moreKids b5x272 (moreKids b5x273 (moreKids b5x274 (moreKids b5x275 (moreKids b5x276 (moreKids b5x277 (moreKids b5x278 (noKids 5)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x7 : loses 6 s6x7 :=
  certify 5 s6x7 [s5x198, s5x238, s5x279, s5x280, s5x281, s5x282, s5x283, s5x284, s5x285, s5x286, s5x287, s5x288, s5x289, s5x290, s5x291, s5x292, s5x293, s5x294, s5x295, s5x296, s5x297, s5x298, s5x299, s5x300, s5x301, s5x302, s5x303, s5x304, s5x305, s5x306, s5x307, s5x308, s5x309, s5x310, s5x311, s5x312, s5x313, s5x314, s5x315, s5x316, s5x317]
    (moreKids b5x198 (moreKids b5x238 (moreKids b5x279 (moreKids b5x280 (moreKids b5x281 (moreKids b5x282 (moreKids b5x283 (moreKids b5x284 (moreKids b5x285 (moreKids b5x286 (moreKids b5x287 (moreKids b5x288 (moreKids b5x289 (moreKids b5x290 (moreKids b5x291 (moreKids b5x292 (moreKids b5x293 (moreKids b5x294 (moreKids b5x295 (moreKids b5x296 (moreKids b5x297 (moreKids b5x298 (moreKids b5x299 (moreKids b5x300 (moreKids b5x301 (moreKids b5x302 (moreKids b5x303 (moreKids b5x304 (moreKids b5x305 (moreKids b5x306 (moreKids b5x307 (moreKids b5x308 (moreKids b5x309 (moreKids b5x310 (moreKids b5x311 (moreKids b5x312 (moreKids b5x313 (moreKids b5x314 (moreKids b5x315 (moreKids b5x316 (moreKids b5x317 (noKids 5))))))))))))))))))))))))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x8 : loses 6 s6x8 :=
  certify 5 s6x8 [s5x1, s5x3, s5x4, s5x6, s5x7, s5x11, s5x13, s5x17, s5x19, s5x23, s5x25, s5x28, s5x89, s5x165, s5x198, s5x199, s5x238, s5x284, s5x285, s5x286, s5x287, s5x291, s5x292, s5x296, s5x297, s5x318, s5x319, s5x320, s5x321, s5x322, s5x323, s5x324, s5x325, s5x326, s5x327, s5x328, s5x329, s5x330, s5x331, s5x332, s5x333, s5x334, s5x335, s5x336, s5x337, s5x338, s5x339, s5x340, s5x341, s5x342, s5x343, s5x344, s5x345]
    (moreKids b5x1 (moreKids b5x3 (moreKids b5x4 (moreKids b5x6 (moreKids b5x7 (moreKids b5x11 (moreKids b5x13 (moreKids b5x17 (moreKids b5x19 (moreKids b5x23 (moreKids b5x25 (moreKids b5x28 (moreKids b5x89 (moreKids b5x165 (moreKids b5x198 (moreKids b5x199 (moreKids b5x238 (moreKids b5x284 (moreKids b5x285 (moreKids b5x286 (moreKids b5x287 (moreKids b5x291 (moreKids b5x292 (moreKids b5x296 (moreKids b5x297 (moreKids b5x318 (moreKids b5x319 (moreKids b5x320 (moreKids b5x321 (moreKids b5x322 (moreKids b5x323 (moreKids b5x324 (moreKids b5x325 (moreKids b5x326 (moreKids b5x327 (moreKids b5x328 (moreKids b5x329 (moreKids b5x330 (moreKids b5x331 (moreKids b5x332 (moreKids b5x333 (moreKids b5x334 (moreKids b5x335 (moreKids b5x336 (moreKids b5x337 (moreKids b5x338 (moreKids b5x339 (moreKids b5x340 (moreKids b5x341 (moreKids b5x342 (moreKids b5x343 (moreKids b5x344 (moreKids b5x345 (noKids 5))))))))))))))))))))))))))))))))))))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x9 : loses 6 s6x9 :=
  certify 5 s6x9 [s5x29, s5x90, s5x166, s5x167, s5x200, s5x239, s5x346, s5x347, s5x348, s5x349, s5x350, s5x351, s5x352, s5x353, s5x354, s5x355, s5x356, s5x357, s5x358, s5x359, s5x360, s5x361, s5x362, s5x363, s5x364, s5x365, s5x366, s5x367, s5x368, s5x369, s5x370, s5x371, s5x372, s5x373, s5x374, s5x375, s5x376, s5x377, s5x378]
    (moreKids b5x29 (moreKids b5x90 (moreKids b5x166 (moreKids b5x167 (moreKids b5x200 (moreKids b5x239 (moreKids b5x346 (moreKids b5x347 (moreKids b5x348 (moreKids b5x349 (moreKids b5x350 (moreKids b5x351 (moreKids b5x352 (moreKids b5x353 (moreKids b5x354 (moreKids b5x355 (moreKids b5x356 (moreKids b5x357 (moreKids b5x358 (moreKids b5x359 (moreKids b5x360 (moreKids b5x361 (moreKids b5x362 (moreKids b5x363 (moreKids b5x364 (moreKids b5x365 (moreKids b5x366 (moreKids b5x367 (moreKids b5x368 (moreKids b5x369 (moreKids b5x370 (moreKids b5x371 (moreKids b5x372 (moreKids b5x373 (moreKids b5x374 (moreKids b5x375 (moreKids b5x376 (moreKids b5x377 (moreKids b5x378 (noKids 5))))))))))))))))))))))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x10 : loses 6 s6x10 :=
  certify 5 s6x10 [s5x1, s5x3, s5x4, s5x6, s5x11, s5x13, s5x17, s5x19, s5x23, s5x25, s5x91, s5x111, s5x166, s5x167, s5x168, s5x200, s5x201, s5x239, s5x331, s5x332, s5x346, s5x347, s5x351, s5x352, s5x356, s5x357, s5x379, s5x380, s5x381, s5x382, s5x383, s5x384, s5x385, s5x386, s5x387, s5x388, s5x389, s5x390, s5x391, s5x392, s5x393, s5x394, s5x395, s5x396, s5x397, s5x398, s5x399, s5x400, s5x401, s5x402, s5x403]
    (moreKids b5x1 (moreKids b5x3 (moreKids b5x4 (moreKids b5x6 (moreKids b5x11 (moreKids b5x13 (moreKids b5x17 (moreKids b5x19 (moreKids b5x23 (moreKids b5x25 (moreKids b5x91 (moreKids b5x111 (moreKids b5x166 (moreKids b5x167 (moreKids b5x168 (moreKids b5x200 (moreKids b5x201 (moreKids b5x239 (moreKids b5x331 (moreKids b5x332 (moreKids b5x346 (moreKids b5x347 (moreKids b5x351 (moreKids b5x352 (moreKids b5x356 (moreKids b5x357 (moreKids b5x379 (moreKids b5x380 (moreKids b5x381 (moreKids b5x382 (moreKids b5x383 (moreKids b5x384 (moreKids b5x385 (moreKids b5x386 (moreKids b5x387 (moreKids b5x388 (moreKids b5x389 (moreKids b5x390 (moreKids b5x391 (moreKids b5x392 (moreKids b5x393 (moreKids b5x394 (moreKids b5x395 (moreKids b5x396 (moreKids b5x397 (moreKids b5x398 (moreKids b5x399 (moreKids b5x400 (moreKids b5x401 (moreKids b5x402 (moreKids b5x403 (noKids 5))))))))))))))))))))))))))))))))))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x11 : loses 6 s6x11 :=
  certify 5 s6x11 [s5x12, s5x13, s5x49, s5x92, s5x125, s5x142, s5x169, s5x202, s5x240, s5x404, s5x405, s5x406, s5x407, s5x408, s5x409, s5x410, s5x411, s5x412, s5x413, s5x414, s5x415, s5x416, s5x417, s5x418, s5x419, s5x420, s5x421, s5x422, s5x423, s5x424, s5x425, s5x426, s5x427, s5x428, s5x429, s5x430, s5x431, s5x432, s5x433, s5x434, s5x435, s5x436, s5x437, s5x438, s5x439]
    (moreKids b5x12 (moreKids b5x13 (moreKids b5x49 (moreKids b5x92 (moreKids b5x125 (moreKids b5x142 (moreKids b5x169 (moreKids b5x202 (moreKids b5x240 (moreKids b5x404 (moreKids b5x405 (moreKids b5x406 (moreKids b5x407 (moreKids b5x408 (moreKids b5x409 (moreKids b5x410 (moreKids b5x411 (moreKids b5x412 (moreKids b5x413 (moreKids b5x414 (moreKids b5x415 (moreKids b5x416 (moreKids b5x417 (moreKids b5x418 (moreKids b5x419 (moreKids b5x420 (moreKids b5x421 (moreKids b5x422 (moreKids b5x423 (moreKids b5x424 (moreKids b5x425 (moreKids b5x426 (moreKids b5x427 (moreKids b5x428 (moreKids b5x429 (moreKids b5x430 (moreKids b5x431 (moreKids b5x432 (moreKids b5x433 (moreKids b5x434 (moreKids b5x435 (moreKids b5x436 (moreKids b5x437 (moreKids b5x438 (moreKids b5x439 (noKids 5))))))))))))))))))))))))))))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x12 : loses 6 s6x12 :=
  certify 5 s6x12 [s5x1, s5x3, s5x4, s5x6, s5x7, s5x17, s5x19, s5x23, s5x25, s5x50, s5x125, s5x126, s5x169, s5x177, s5x202, s5x203, s5x240, s5x286, s5x287, s5x322, s5x379, s5x407, s5x408, s5x412, s5x413, s5x440, s5x441, s5x442, s5x443, s5x444, s5x445, s5x446, s5x447, s5x448, s5x449, s5x450, s5x451, s5x452, s5x453, s5x454, s5x455, s5x456, s5x457, s5x458, s5x459, s5x460, s5x461, s5x462, s5x463, s5x464, s5x465, s5x466, s5x467, s5x468, s5x469, s5x470, s5x471, s5x472, s5x473]
    (moreKids b5x1 (moreKids b5x3 (moreKids b5x4 (moreKids b5x6 (moreKids b5x7 (moreKids b5x17 (moreKids b5x19 (moreKids b5x23 (moreKids b5x25 (moreKids b5x50 (moreKids b5x125 (moreKids b5x126 (moreKids b5x169 (moreKids b5x177 (moreKids b5x202 (moreKids b5x203 (moreKids b5x240 (moreKids b5x286 (moreKids b5x287 (moreKids b5x322 (moreKids b5x379 (moreKids b5x407 (moreKids b5x408 (moreKids b5x412 (moreKids b5x413 (moreKids b5x440 (moreKids b5x441 (moreKids b5x442 (moreKids b5x443 (moreKids b5x444 (moreKids b5x445 (moreKids b5x446 (moreKids b5x447 (moreKids b5x448 (moreKids b5x449 (moreKids b5x450 (moreKids b5x451 (moreKids b5x452 (moreKids b5x453 (moreKids b5x454 (moreKids b5x455 (moreKids b5x456 (moreKids b5x457 (moreKids b5x458 (moreKids b5x459 (moreKids b5x460 (moreKids b5x461 (moreKids b5x462 (moreKids b5x463 (moreKids b5x464 (moreKids b5x465 (moreKids b5x466 (moreKids b5x467 (moreKids b5x468 (moreKids b5x469 (moreKids b5x470 (moreKids b5x471 (moreKids b5x472 (moreKids b5x473 (noKids 5))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x13 : loses 6 s6x13 :=
  certify 5 s6x13 [s5x1, s5x3, s5x4, s5x6, s5x7, s5x11, s5x13, s5x17, s5x19, s5x23, s5x25, s5x94, s5x170, s5x204, s5x333, s5x348, s5x404, s5x474, s5x475, s5x476, s5x477, s5x478, s5x479, s5x480, s5x481, s5x482, s5x483, s5x484, s5x485, s5x486, s5x487, s5x488, s5x489, s5x490, s5x491, s5x492, s5x493, s5x494, s5x495, s5x496, s5x497, s5x498]
    (moreKids b5x1 (moreKids b5x3 (moreKids b5x4 (moreKids b5x6 (moreKids b5x7 (moreKids b5x11 (moreKids b5x13 (moreKids b5x17 (moreKids b5x19 (moreKids b5x23 (moreKids b5x25 (moreKids b5x94 (moreKids b5x170 (moreKids b5x204 (moreKids b5x333 (moreKids b5x348 (moreKids b5x404 (moreKids b5x474 (moreKids b5x475 (moreKids b5x476 (moreKids b5x477 (moreKids b5x478 (moreKids b5x479 (moreKids b5x480 (moreKids b5x481 (moreKids b5x482 (moreKids b5x483 (moreKids b5x484 (moreKids b5x485 (moreKids b5x486 (moreKids b5x487 (moreKids b5x488 (moreKids b5x489 (moreKids b5x490 (moreKids b5x491 (moreKids b5x492 (moreKids b5x493 (moreKids b5x494 (moreKids b5x495 (moreKids b5x496 (moreKids b5x497 (moreKids b5x498 (noKids 5)))))))))))))))))))))))))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x14 : loses 6 s6x14 :=
  certify 5 s6x14 [s5x80, s5x205, s5x241, s5x405, s5x440, s5x499, s5x500, s5x501, s5x502, s5x503, s5x504, s5x505, s5x506, s5x507, s5x508, s5x509, s5x510, s5x511, s5x512, s5x513, s5x514, s5x515, s5x516, s5x517, s5x518, s5x519, s5x520, s5x521, s5x522, s5x523, s5x524, s5x525, s5x526, s5x527, s5x528, s5x529, s5x530, s5x531, s5x532, s5x533, s5x534, s5x535]
    (moreKids b5x80 (moreKids b5x205 (moreKids b5x241 (moreKids b5x405 (moreKids b5x440 (moreKids b5x499 (moreKids b5x500 (moreKids b5x501 (moreKids b5x502 (moreKids b5x503 (moreKids b5x504 (moreKids b5x505 (moreKids b5x506 (moreKids b5x507 (moreKids b5x508 (moreKids b5x509 (moreKids b5x510 (moreKids b5x511 (moreKids b5x512 (moreKids b5x513 (moreKids b5x514 (moreKids b5x515 (moreKids b5x516 (moreKids b5x517 (moreKids b5x518 (moreKids b5x519 (moreKids b5x520 (moreKids b5x521 (moreKids b5x522 (moreKids b5x523 (moreKids b5x524 (moreKids b5x525 (moreKids b5x526 (moreKids b5x527 (moreKids b5x528 (moreKids b5x529 (moreKids b5x530 (moreKids b5x531 (moreKids b5x532 (moreKids b5x533 (moreKids b5x534 (moreKids b5x535 (noKids 5)))))))))))))))))))))))))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x15 : loses 6 s6x15 :=
  certify 5 s6x15 [s5x1, s5x3, s5x4, s5x6, s5x11, s5x13, s5x17, s5x19, s5x23, s5x25, s5x30, s5x95, s5x117, s5x171, s5x205, s5x206, s5x241, s5x334, s5x349, s5x350, s5x372, s5x381, s5x401, s5x405, s5x406, s5x440, s5x486, s5x487, s5x507, s5x508, s5x513, s5x514, s5x517, s5x518, s5x536, s5x537, s5x538, s5x539, s5x540, s5x541, s5x542, s5x543, s5x544, s5x545, s5x546, s5x547, s5x548, s5x549, s5x550, s5x551, s5x552, s5x553, s5x554, s5x555, s5x556, s5x557, s5x558]
    (moreKids b5x1 (moreKids b5x3 (moreKids b5x4 (moreKids b5x6 (moreKids b5x11 (moreKids b5x13 (moreKids b5x17 (moreKids b5x19 (moreKids b5x23 (moreKids b5x25 (moreKids b5x30 (moreKids b5x95 (moreKids b5x117 (moreKids b5x171 (moreKids b5x205 (moreKids b5x206 (moreKids b5x241 (moreKids b5x334 (moreKids b5x349 (moreKids b5x350 (moreKids b5x372 (moreKids b5x381 (moreKids b5x401 (moreKids b5x405 (moreKids b5x406 (moreKids b5x440 (moreKids b5x486 (moreKids b5x487 (moreKids b5x507 (moreKids b5x508 (moreKids b5x513 (moreKids b5x514 (moreKids b5x517 (moreKids b5x518 (moreKids b5x536 (moreKids b5x537 (moreKids b5x538 (moreKids b5x539 (moreKids b5x540 (moreKids b5x541 (moreKids b5x542 (moreKids b5x543 (moreKids b5x544 (moreKids b5x545 (moreKids b5x546 (moreKids b5x547 (moreKids b5x548 (moreKids b5x549 (moreKids b5x550 (moreKids b5x551 (moreKids b5x552 (moreKids b5x553 (moreKids b5x554 (moreKids b5x555 (moreKids b5x556 (moreKids b5x557 (moreKids b5x558 (noKids 5))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x16 : loses 6 s6x16 :=
  certify 5 s6x16 [s5x18, s5x19, s5x58, s5x96, s5x131, s5x142, s5x172, s5x207, s5x242, s5x291, s5x326, s5x351, s5x382, s5x407, s5x441, s5x559, s5x560, s5x561, s5x562, s5x563, s5x564, s5x565, s5x566, s5x567, s5x568, s5x569, s5x570, s5x571, s5x572, s5x573, s5x574, s5x575, s5x576, s5x577, s5x578, s5x579, s5x580, s5x581, s5x582, s5x583, s5x584, s5x585, s5x586, s5x587]
    (moreKids b5x18 (moreKids b5x19 (moreKids b5x58 (moreKids b5x96 (moreKids b5x131 (moreKids b5x142 (moreKids b5x172 (moreKids b5x207 (moreKids b5x242 (moreKids b5x291 (moreKids b5x326 (moreKids b5x351 (moreKids b5x382 (moreKids b5x407 (moreKids b5x441 (moreKids b5x559 (moreKids b5x560 (moreKids b5x561 (moreKids b5x562 (moreKids b5x563 (moreKids b5x564 (moreKids b5x565 (moreKids b5x566 (moreKids b5x567 (moreKids b5x568 (moreKids b5x569 (moreKids b5x570 (moreKids b5x571 (moreKids b5x572 (moreKids b5x573 (moreKids b5x574 (moreKids b5x575 (moreKids b5x576 (moreKids b5x577 (moreKids b5x578 (moreKids b5x579 (moreKids b5x580 (moreKids b5x581 (moreKids b5x582 (moreKids b5x583 (moreKids b5x584 (moreKids b5x585 (moreKids b5x586 (moreKids b5x587 (noKids 5)))))))))))))))))))))))))))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x17 : loses 6 s6x17 :=
  certify 5 s6x17 [s5x1, s5x3, s5x4, s5x6, s5x7, s5x11, s5x13, s5x23, s5x25, s5x59, s5x131, s5x132, s5x172, s5x177, s5x207, s5x208, s5x242, s5x292, s5x352, s5x407, s5x408, s5x441, s5x481, s5x507, s5x508, s5x536, s5x565, s5x566, s5x588, s5x589, s5x590, s5x591, s5x592, s5x593, s5x594, s5x595, s5x596, s5x597, s5x598, s5x599, s5x600, s5x601, s5x602, s5x603, s5x604, s5x605, s5x606, s5x607, s5x608, s5x609, s5x610, s5x611, s5x612, s5x613, s5x614, s5x615, s5x616, s5x617, s5x618, s5x619, s5x620]
    (moreKids b5x1 (moreKids b5x3 (moreKids b5x4 (moreKids b5x6 (moreKids b5x7 (moreKids b5x11 (moreKids b5x13 (moreKids b5x23 (moreKids b5x25 (moreKids b5x59 (moreKids b5x131 (moreKids b5x132 (moreKids b5x172 (moreKids b5x177 (moreKids b5x207 (moreKids b5x208 (moreKids b5x242 (moreKids b5x292 (moreKids b5x352 (moreKids b5x407 (moreKids b5x408 (moreKids b5x441 (moreKids b5x481 (moreKids b5x507 (moreKids b5x508 (moreKids b5x536 (moreKids b5x565 (moreKids b5x566 (moreKids b5x588 (moreKids b5x589 (moreKids b5x590 (moreKids b5x591 (moreKids b5x592 (moreKids b5x593 (moreKids b5x594 (moreKids b5x595 (moreKids b5x596 (moreKids b5x597 (moreKids b5x598 (moreKids b5x599 (moreKids b5x600 (moreKids b5x601 (moreKids b5x602 (moreKids b5x603 (moreKids b5x604 (moreKids b5x605 (moreKids b5x606 (moreKids b5x607 (moreKids b5x608 (moreKids b5x609 (moreKids b5x610 (moreKids b5x611 (moreKids b5x612 (moreKids b5x613 (moreKids b5x614 (moreKids b5x615 (moreKids b5x616 (moreKids b5x617 (moreKids b5x618 (moreKids b5x619 (moreKids b5x620 (noKids 5))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x18 : loses 6 s6x18 :=
  certify 5 s6x18 [s5x1, s5x3, s5x4, s5x6, s5x7, s5x11, s5x13, s5x17, s5x19, s5x23, s5x25, s5x97, s5x173, s5x209, s5x335, s5x353, s5x409, s5x537, s5x562, s5x621, s5x622, s5x623, s5x624, s5x625, s5x626, s5x627, s5x628, s5x629, s5x630, s5x631, s5x632, s5x633, s5x634, s5x635, s5x636, s5x637, s5x638, s5x639, s5x640, s5x641, s5x642, s5x643]
    (moreKids b5x1 (moreKids b5x3 (moreKids b5x4 (moreKids b5x6 (moreKids b5x7 (moreKids b5x11 (moreKids b5x13 (moreKids b5x17 (moreKids b5x19 (moreKids b5x23 (moreKids b5x25 (moreKids b5x97 (moreKids b5x173 (moreKids b5x209 (moreKids b5x335 (moreKids b5x353 (moreKids b5x409 (moreKids b5x537 (moreKids b5x562 (moreKids b5x621 (moreKids b5x622 (moreKids b5x623 (moreKids b5x624 (moreKids b5x625 (moreKids b5x626 (moreKids b5x627 (moreKids b5x628 (moreKids b5x629 (moreKids b5x630 (moreKids b5x631 (moreKids b5x632 (moreKids b5x633 (moreKids b5x634 (moreKids b5x635 (moreKids b5x636 (moreKids b5x637 (moreKids b5x638 (moreKids b5x639 (moreKids b5x640 (moreKids b5x641 (moreKids b5x642 (moreKids b5x643 (noKids 5)))))))))))))))))))))))))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x19 : loses 6 s6x19 :=
  certify 5 s6x19 [s5x83, s5x210, s5x243, s5x410, s5x442, s5x534, s5x563, s5x592, s5x644, s5x645, s5x646, s5x647, s5x648, s5x649, s5x650, s5x651, s5x652, s5x653, s5x654, s5x655, s5x656, s5x657, s5x658, s5x659, s5x660, s5x661, s5x662, s5x663, s5x664, s5x665, s5x666, s5x667, s5x668, s5x669, s5x670, s5x671, s5x672, s5x673, s5x674, s5x675, s5x676, s5x677]
    (moreKids b5x83 (moreKids b5x210 (moreKids b5x243 (moreKids b5x410 (moreKids b5x442 (moreKids b5x534 (moreKids b5x563 (moreKids b5x592 (moreKids b5x644 (moreKids b5x645 (moreKids b5x646 (moreKids b5x647 (moreKids b5x648 (moreKids b5x649 (moreKids b5x650 (moreKids b5x651 (moreKids b5x652 (moreKids b5x653 (moreKids b5x654 (moreKids b5x655 (moreKids b5x656 (moreKids b5x657 (moreKids b5x658 (moreKids b5x659 (moreKids b5x660 (moreKids b5x661 (moreKids b5x662 (moreKids b5x663 (moreKids b5x664 (moreKids b5x665 (moreKids b5x666 (moreKids b5x667 (moreKids b5x668 (moreKids b5x669 (moreKids b5x670 (moreKids b5x671 (moreKids b5x672 (moreKids b5x673 (moreKids b5x674 (moreKids b5x675 (moreKids b5x676 (moreKids b5x677 (noKids 5)))))))))))))))))))))))))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x20 : loses 6 s6x20 :=
  certify 5 s6x20 [s5x1, s5x3, s5x4, s5x6, s5x11, s5x13, s5x17, s5x19, s5x23, s5x25, s5x31, s5x98, s5x119, s5x174, s5x210, s5x211, s5x243, s5x336, s5x354, s5x355, s5x375, s5x383, s5x403, s5x410, s5x411, s5x442, s5x488, s5x538, s5x558, s5x563, s5x564, s5x592, s5x632, s5x633, s5x656, s5x657, s5x660, s5x661, s5x678, s5x679, s5x680, s5x681, s5x682, s5x683, s5x684, s5x685, s5x686, s5x687, s5x688, s5x689, s5x690, s5x691, s5x692, s5x693, s5x694, s5x695, s5x696]
    (moreKids b5x1 (moreKids b5x3 (moreKids b5x4 (moreKids b5x6 (moreKids b5x11 (moreKids b5x13 (moreKids b5x17 (moreKids b5x19 (moreKids b5x23 (moreKids b5x25 (moreKids b5x31 (moreKids b5x98 (moreKids b5x119 (moreKids b5x174 (moreKids b5x210 (moreKids b5x211 (moreKids b5x243 (moreKids b5x336 (moreKids b5x354 (moreKids b5x355 (moreKids b5x375 (moreKids b5x383 (moreKids b5x403 (moreKids b5x410 (moreKids b5x411 (moreKids b5x442 (moreKids b5x488 (moreKids b5x538 (moreKids b5x558 (moreKids b5x563 (moreKids b5x564 (moreKids b5x592 (moreKids b5x632 (moreKids b5x633 (moreKids b5x656 (moreKids b5x657 (moreKids b5x660 (moreKids b5x661 (moreKids b5x678 (moreKids b5x679 (moreKids b5x680 (moreKids b5x681 (moreKids b5x682 (moreKids b5x683 (moreKids b5x684 (moreKids b5x685 (moreKids b5x686 (moreKids b5x687 (moreKids b5x688 (moreKids b5x689 (moreKids b5x690 (moreKids b5x691 (moreKids b5x692 (moreKids b5x693 (moreKids b5x694 (moreKids b5x695 (moreKids b5x696 (noKids 5))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x21 : loses 6 s6x21 :=
  certify 5 s6x21 [s5x24, s5x25, s5x65, s5x99, s5x137, s5x142, s5x175, s5x212, s5x244, s5x296, s5x330, s5x356, s5x384, s5x412, s5x443, s5x485, s5x513, s5x539, s5x565, s5x593, s5x697, s5x698, s5x699, s5x700, s5x701, s5x702, s5x703, s5x704, s5x705, s5x706, s5x707, s5x708, s5x709, s5x710, s5x711, s5x712, s5x713, s5x714, s5x715, s5x716, s5x717, s5x718, s5x719, s5x720]
    (moreKids b5x24 (moreKids b5x25 (moreKids b5x65 (moreKids b5x99 (moreKids b5x137 (moreKids b5x142 (moreKids b5x175 (moreKids b5x212 (moreKids b5x244 (moreKids b5x296 (moreKids b5x330 (moreKids b5x356 (moreKids b5x384 (moreKids b5x412 (moreKids b5x443 (moreKids b5x485 (moreKids b5x513 (moreKids b5x539 (moreKids b5x565 (moreKids b5x593 (moreKids b5x697 (moreKids b5x698 (moreKids b5x699 (moreKids b5x700 (moreKids b5x701 (moreKids b5x702 (moreKids b5x703 (moreKids b5x704 (moreKids b5x705 (moreKids b5x706 (moreKids b5x707 (moreKids b5x708 (moreKids b5x709 (moreKids b5x710 (moreKids b5x711 (moreKids b5x712 (moreKids b5x713 (moreKids b5x714 (moreKids b5x715 (moreKids b5x716 (moreKids b5x717 (moreKids b5x718 (moreKids b5x719 (moreKids b5x720 (noKids 5)))))))))))))))))))))))))))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x22 : loses 6 s6x22 :=
  certify 5 s6x22 [s5x1, s5x3, s5x4, s5x6, s5x7, s5x11, s5x13, s5x17, s5x19, s5x66, s5x137, s5x138, s5x175, s5x177, s5x212, s5x213, s5x244, s5x297, s5x357, s5x412, s5x413, s5x443, s5x514, s5x565, s5x566, s5x593, s5x631, s5x656, s5x657, s5x678, s5x721, s5x722, s5x723, s5x724, s5x725, s5x726, s5x727, s5x728, s5x729, s5x730, s5x731, s5x732, s5x733, s5x734, s5x735, s5x736, s5x737, s5x738, s5x739, s5x740, s5x741, s5x742, s5x743, s5x744, s5x745, s5x746, s5x747, s5x748, s5x749, s5x750, s5x751]
    (moreKids b5x1 (moreKids b5x3 (moreKids b5x4 (moreKids b5x6 (moreKids b5x7 (moreKids b5x11 (moreKids b5x13 (moreKids b5x17 (moreKids b5x19 (moreKids b5x66 (moreKids b5x137 (moreKids b5x138 (moreKids b5x175 (moreKids b5x177 (moreKids b5x212 (moreKids b5x213 (moreKids b5x244 (moreKids b5x297 (moreKids b5x357 (moreKids b5x412 (moreKids b5x413 (moreKids b5x443 (moreKids b5x514 (moreKids b5x565 (moreKids b5x566 (moreKids b5x593 (moreKids b5x631 (moreKids b5x656 (moreKids b5x657 (moreKids b5x678 (moreKids b5x721 (moreKids b5x722 (moreKids b5x723 (moreKids b5x724 (moreKids b5x725 (moreKids b5x726 (moreKids b5x727 (moreKids b5x728 (moreKids b5x729 (moreKids b5x730 (moreKids b5x731 (moreKids b5x732 (moreKids b5x733 (moreKids b5x734 (moreKids b5x735 (moreKids b5x736 (moreKids b5x737 (moreKids b5x738 (moreKids b5x739 (moreKids b5x740 (moreKids b5x741 (moreKids b5x742 (moreKids b5x743 (moreKids b5x744 (moreKids b5x745 (moreKids b5x746 (moreKids b5x747 (moreKids b5x748 (moreKids b5x749 (moreKids b5x750 (moreKids b5x751 (noKids 5))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x23 : loses 6 s6x23 :=
  certify 5 s6x23 [s5x32, s5x33, s5x43, s5x100, s5x120, s5x179, s5x249, s5x250, s5x489, s5x499, s5x541, s5x567, s5x594, s5x634, s5x644, s5x680, s5x700, s5x725, s5x752, s5x753, s5x754, s5x755, s5x756, s5x757, s5x758, s5x759, s5x760, s5x761, s5x762, s5x763, s5x764, s5x765, s5x766, s5x767, s5x768, s5x769, s5x770, s5x771, s5x772, s5x773]
    (moreKids b5x32 (moreKids b5x33 (moreKids b5x43 (moreKids b5x100 (moreKids b5x120 (moreKids b5x179 (moreKids b5x249 (moreKids b5x250 (moreKids b5x489 (moreKids b5x499 (moreKids b5x541 (moreKids b5x567 (moreKids b5x594 (moreKids b5x634 (moreKids b5x644 (moreKids b5x680 (moreKids b5x700 (moreKids b5x725 (moreKids b5x752 (moreKids b5x753 (moreKids b5x754 (moreKids b5x755 (moreKids b5x756 (moreKids b5x757 (moreKids b5x758 (moreKids b5x759 (moreKids b5x760 (moreKids b5x761 (moreKids b5x762 (moreKids b5x763 (moreKids b5x764 (moreKids b5x765 (moreKids b5x766 (moreKids b5x767 (moreKids b5x768 (moreKids b5x769 (moreKids b5x770 (moreKids b5x771 (moreKids b5x772 (moreKids b5x773 (noKids 5)))))))))))))))))))))))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x24 : loses 6 s6x24 :=
  certify 5 s6x24 [s5x1, s5x3, s5x4, s5x6, s5x7, s5x11, s5x13, s5x17, s5x19, s5x23, s5x25, s5x34, s5x44, s5x120, s5x121, s5x179, s5x249, s5x250, s5x251, s5x298, s5x337, s5x385, s5x448, s5x500, s5x567, s5x568, s5x594, s5x645, s5x700, s5x701, s5x725, s5x756, s5x757, s5x774, s5x775, s5x776, s5x777, s5x778, s5x779, s5x780, s5x781, s5x782, s5x783, s5x784, s5x785, s5x786, s5x787, s5x788, s5x789, s5x790, s5x791, s5x792, s5x793, s5x794, s5x795]
    (moreKids b5x1 (moreKids b5x3 (moreKids b5x4 (moreKids b5x6 (moreKids b5x7 (moreKids b5x11 (moreKids b5x13 (moreKids b5x17 (moreKids b5x19 (moreKids b5x23 (moreKids b5x25 (moreKids b5x34 (moreKids b5x44 (moreKids b5x120 (moreKids b5x121 (moreKids b5x179 (moreKids b5x249 (moreKids b5x250 (moreKids b5x251 (moreKids b5x298 (moreKids b5x337 (moreKids b5x385 (moreKids b5x448 (moreKids b5x500 (moreKids b5x567 (moreKids b5x568 (moreKids b5x594 (moreKids b5x645 (moreKids b5x700 (moreKids b5x701 (moreKids b5x725 (moreKids b5x756 (moreKids b5x757 (moreKids b5x774 (moreKids b5x775 (moreKids b5x776 (moreKids b5x777 (moreKids b5x778 (moreKids b5x779 (moreKids b5x780 (moreKids b5x781 (moreKids b5x782 (moreKids b5x783 (moreKids b5x784 (moreKids b5x785 (moreKids b5x786 (moreKids b5x787 (moreKids b5x788 (moreKids b5x789 (moreKids b5x790 (moreKids b5x791 (moreKids b5x792 (moreKids b5x793 (moreKids b5x794 (moreKids b5x795 (noKids 5))))))))))))))))))))))))))))))))))))))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x25 : loses 6 s6x25 :=
  certify 5 s6x25 [s5x1, s5x3, s5x4, s5x6, s5x11, s5x13, s5x17, s5x19, s5x23, s5x25, s5x45, s5x46, s5x101, s5x111, s5x122, s5x252, s5x299, s5x386, s5x449, s5x501, s5x569, s5x646, s5x702, s5x784, s5x785, s5x796, s5x797, s5x798, s5x799, s5x800, s5x801, s5x802, s5x803, s5x804, s5x805, s5x806, s5x807, s5x808, s5x809, s5x810, s5x811, s5x812, s5x813, s5x814, s5x815]
    (moreKids b5x1 (moreKids b5x3 (moreKids b5x4 (moreKids b5x6 (moreKids b5x11 (moreKids b5x13 (moreKids b5x17 (moreKids b5x19 (moreKids b5x23 (moreKids b5x25 (moreKids b5x45 (moreKids b5x46 (moreKids b5x101 (moreKids b5x111 (moreKids b5x122 (moreKids b5x252 (moreKids b5x299 (moreKids b5x386 (moreKids b5x449 (moreKids b5x501 (moreKids b5x569 (moreKids b5x646 (moreKids b5x702 (moreKids b5x784 (moreKids b5x785 (moreKids b5x796 (moreKids b5x797 (moreKids b5x798 (moreKids b5x799 (moreKids b5x800 (moreKids b5x801 (moreKids b5x802 (moreKids b5x803 (moreKids b5x804 (moreKids b5x805 (moreKids b5x806 (moreKids b5x807 (moreKids b5x808 (moreKids b5x809 (moreKids b5x810 (moreKids b5x811 (moreKids b5x812 (moreKids b5x813 (moreKids b5x814 (moreKids b5x815 (noKids 5))))))))))))))))))))))))))))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x26 : loses 6 s6x26 :=
  certify 5 s6x26 [s5x1, s5x3, s5x4, s5x6, s5x7, s5x11, s5x13, s5x17, s5x19, s5x23, s5x25, s5x53, s5x127, s5x253, s5x300, s5x363, s5x419, s5x502, s5x599, s5x647, s5x707, s5x764, s5x816, s5x817, s5x818, s5x819, s5x820, s5x821, s5x822, s5x823, s5x824, s5x825, s5x826, s5x827, s5x828, s5x829, s5x830, s5x831, s5x832, s5x833]
    (moreKids b5x1 (moreKids b5x3 (moreKids b5x4 (moreKids b5x6 (moreKids b5x7 (moreKids b5x11 (moreKids b5x13 (moreKids b5x17 (moreKids b5x19 (moreKids b5x23 (moreKids b5x25 (moreKids b5x53 (moreKids b5x127 (moreKids b5x253 (moreKids b5x300 (moreKids b5x363 (moreKids b5x419 (moreKids b5x502 (moreKids b5x599 (moreKids b5x647 (moreKids b5x707 (moreKids b5x764 (moreKids b5x816 (moreKids b5x817 (moreKids b5x818 (moreKids b5x819 (moreKids b5x820 (moreKids b5x821 (moreKids b5x822 (moreKids b5x823 (moreKids b5x824 (moreKids b5x825 (moreKids b5x826 (moreKids b5x827 (moreKids b5x828 (moreKids b5x829 (moreKids b5x830 (moreKids b5x831 (moreKids b5x832 (moreKids b5x833 (noKids 5)))))))))))))))))))))))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x27 : loses 6 s6x27 :=
  certify 5 s6x27 [s5x35, s5x54, s5x55, s5x102, s5x103, s5x128, s5x180, s5x254, s5x255, s5x301, s5x338, s5x364, s5x390, s5x420, s5x450, s5x635, s5x648, s5x681, s5x708, s5x730, s5x765, s5x786, s5x800, s5x809, s5x834, s5x835, s5x836, s5x837, s5x838, s5x839, s5x840, s5x841, s5x842, s5x843, s5x844, s5x845, s5x846, s5x847, s5x848, s5x849, s5x850]
    (moreKids b5x35 (moreKids b5x54 (moreKids b5x55 (moreKids b5x102 (moreKids b5x103 (moreKids b5x128 (moreKids b5x180 (moreKids b5x254 (moreKids b5x255 (moreKids b5x301 (moreKids b5x338 (moreKids b5x364 (moreKids b5x390 (moreKids b5x420 (moreKids b5x450 (moreKids b5x635 (moreKids b5x648 (moreKids b5x681 (moreKids b5x708 (moreKids b5x730 (moreKids b5x765 (moreKids b5x786 (moreKids b5x800 (moreKids b5x809 (moreKids b5x834 (moreKids b5x835 (moreKids b5x836 (moreKids b5x837 (moreKids b5x838 (moreKids b5x839 (moreKids b5x840 (moreKids b5x841 (moreKids b5x842 (moreKids b5x843 (moreKids b5x844 (moreKids b5x845 (moreKids b5x846 (moreKids b5x847 (moreKids b5x848 (moreKids b5x849 (moreKids b5x850 (noKids 5))))))))))))))))))))))))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x28 : loses 6 s6x28 :=
  certify 5 s6x28 [s5x129, s5x181, s5x302, s5x339, s5x365, s5x391, s5x421, s5x451, s5x491, s5x503, s5x505, s5x542, s5x544, s5x600, s5x602, s5x636, s5x649, s5x682, s5x709, s5x731, s5x851, s5x852, s5x853, s5x854, s5x855, s5x856, s5x857, s5x858, s5x859, s5x860, s5x861, s5x862, s5x863, s5x864, s5x865, s5x866, s5x867, s5x868, s5x869, s5x870]
    (moreKids b5x129 (moreKids b5x181 (moreKids b5x302 (moreKids b5x339 (moreKids b5x365 (moreKids b5x391 (moreKids b5x421 (moreKids b5x451 (moreKids b5x491 (moreKids b5x503 (moreKids b5x505 (moreKids b5x542 (moreKids b5x544 (moreKids b5x600 (moreKids b5x602 (moreKids b5x636 (moreKids b5x649 (moreKids b5x682 (moreKids b5x709 (moreKids b5x731 (moreKids b5x851 (moreKids b5x852 (moreKids b5x853 (moreKids b5x854 (moreKids b5x855 (moreKids b5x856 (moreKids b5x857 (moreKids b5x858 (moreKids b5x859 (moreKids b5x860 (moreKids b5x861 (moreKids b5x862 (moreKids b5x863 (moreKids b5x864 (moreKids b5x865 (moreKids b5x866 (moreKids b5x867 (moreKids b5x868 (moreKids b5x869 (moreKids b5x870 (noKids 5)))))))))))))))))))))))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x29 : loses 6 s6x29 :=
  certify 5 s6x29 [s5x1, s5x3, s5x4, s5x6, s5x11, s5x13, s5x17, s5x19, s5x23, s5x25, s5x36, s5x56, s5x57, s5x80, s5x104, s5x117, s5x128, s5x129, s5x130, s5x180, s5x181, s5x254, s5x255, s5x256, s5x303, s5x366, s5x420, s5x421, s5x422, s5x450, s5x451, s5x490, s5x504, s5x506, s5x543, s5x600, s5x601, s5x602, s5x650, s5x708, s5x709, s5x710, s5x730, s5x731, s5x766, s5x767, s5x787, s5x801, s5x811, s5x826, s5x827, s5x837, s5x838, s5x854, s5x855, s5x871, s5x872, s5x873, s5x874, s5x875, s5x876, s5x877, s5x878, s5x879, s5x880, s5x881, s5x882, s5x883, s5x884, s5x885, s5x886, s5x887, s5x888]
    (moreKids b5x1 (moreKids b5x3 (moreKids b5x4 (moreKids b5x6 (moreKids b5x11 (moreKids b5x13 (moreKids b5x17 (moreKids b5x19 (moreKids b5x23 (moreKids b5x25 (moreKids b5x36 (moreKids b5x56 (moreKids b5x57 (moreKids b5x80 (moreKids b5x104 (moreKids b5x117 (moreKids b5x128 (moreKids b5x129 (moreKids b5x130 (moreKids b5x180 (moreKids b5x181 (moreKids b5x254 (moreKids b5x255 (moreKids b5x256 (moreKids b5x303 (moreKids b5x366 (moreKids b5x420 (moreKids b5x421 (moreKids b5x422 (moreKids b5x450 (moreKids b5x451 (moreKids b5x490 (moreKids b5x504 (moreKids b5x506 (moreKids b5x543 (moreKids b5x600 (moreKids b5x601 (moreKids b5x602 (moreKids b5x650 (moreKids b5x708 (moreKids b5x709 (moreKids b5x710 (moreKids b5x730 (moreKids b5x731 (moreKids b5x766 (moreKids b5x767 (moreKids b5x787 (moreKids b5x801 (moreKids b5x811 (moreKids b5x826 (moreKids b5x827 (moreKids b5x837 (moreKids b5x838 (moreKids b5x854 (moreKids b5x855 (moreKids b5x871 (moreKids b5x872 (moreKids b5x873 (moreKids b5x874 (moreKids b5x875 (moreKids b5x876 (moreKids b5x877 (moreKids b5x878 (moreKids b5x879 (moreKids b5x880 (moreKids b5x881 (moreKids b5x882 (moreKids b5x883 (moreKids b5x884 (moreKids b5x885 (moreKids b5x886 (moreKids b5x887 (moreKids b5x888 (noKids 5))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x30 : loses 6 s6x30 :=
  certify 5 s6x30 [s5x1, s5x3, s5x4, s5x6, s5x7, s5x11, s5x13, s5x17, s5x19, s5x23, s5x25, s5x60, s5x133, s5x257, s5x304, s5x367, s5x423, s5x509, s5x574, s5x651, s5x732, s5x768, s5x839, s5x874, s5x889, s5x890, s5x891, s5x892, s5x893, s5x894, s5x895, s5x896, s5x897, s5x898, s5x899, s5x900, s5x901, s5x902, s5x903, s5x904]
    (moreKids b5x1 (moreKids b5x3 (moreKids b5x4 (moreKids b5x6 (moreKids b5x7 (moreKids b5x11 (moreKids b5x13 (moreKids b5x17 (moreKids b5x19 (moreKids b5x23 (moreKids b5x25 (moreKids b5x60 (moreKids b5x133 (moreKids b5x257 (moreKids b5x304 (moreKids b5x367 (moreKids b5x423 (moreKids b5x509 (moreKids b5x574 (moreKids b5x651 (moreKids b5x732 (moreKids b5x768 (moreKids b5x839 (moreKids b5x874 (moreKids b5x889 (moreKids b5x890 (moreKids b5x891 (moreKids b5x892 (moreKids b5x893 (moreKids b5x894 (moreKids b5x895 (moreKids b5x896 (moreKids b5x897 (moreKids b5x898 (moreKids b5x899 (moreKids b5x900 (moreKids b5x901 (moreKids b5x902 (moreKids b5x903 (moreKids b5x904 (noKids 5)))))))))))))))))))))))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x31 : loses 6 s6x31 :=
  certify 5 s6x31 [s5x37, s5x61, s5x62, s5x105, s5x106, s5x134, s5x182, s5x258, s5x259, s5x305, s5x340, s5x368, s5x392, s5x424, s5x452, s5x492, s5x510, s5x545, s5x575, s5x603, s5x769, s5x788, s5x802, s5x813, s5x828, s5x840, s5x875, s5x905, s5x906, s5x907, s5x908, s5x909, s5x910, s5x911, s5x912, s5x913, s5x914, s5x915, s5x916, s5x917, s5x918]
    (moreKids b5x37 (moreKids b5x61 (moreKids b5x62 (moreKids b5x105 (moreKids b5x106 (moreKids b5x134 (moreKids b5x182 (moreKids b5x258 (moreKids b5x259 (moreKids b5x305 (moreKids b5x340 (moreKids b5x368 (moreKids b5x392 (moreKids b5x424 (moreKids b5x452 (moreKids b5x492 (moreKids b5x510 (moreKids b5x545 (moreKids b5x575 (moreKids b5x603 (moreKids b5x769 (moreKids b5x788 (moreKids b5x802 (moreKids b5x813 (moreKids b5x828 (moreKids b5x840 (moreKids b5x875 (moreKids b5x905 (moreKids b5x906 (moreKids b5x907 (moreKids b5x908 (moreKids b5x909 (moreKids b5x910 (moreKids b5x911 (moreKids b5x912 (moreKids b5x913 (moreKids b5x914 (moreKids b5x915 (moreKids b5x916 (moreKids b5x917 (moreKids b5x918 (noKids 5))))))))))))))))))))))))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x32 : loses 6 s6x32 :=
  certify 5 s6x32 [s5x135, s5x183, s5x306, s5x341, s5x369, s5x393, s5x425, s5x453, s5x493, s5x511, s5x546, s5x576, s5x604, s5x638, s5x652, s5x654, s5x683, s5x685, s5x733, s5x735, s5x869, s5x919, s5x920, s5x921, s5x922, s5x923, s5x924, s5x925, s5x926, s5x927, s5x928, s5x929, s5x930, s5x931, s5x932, s5x933, s5x934, s5x935, s5x936, s5x937]
    (moreKids b5x135 (moreKids b5x183 (moreKids b5x306 (moreKids b5x341 (moreKids b5x369 (moreKids b5x393 (moreKids b5x425 (moreKids b5x453 (moreKids b5x493 (moreKids b5x511 (moreKids b5x546 (moreKids b5x576 (moreKids b5x604 (moreKids b5x638 (moreKids b5x652 (moreKids b5x654 (moreKids b5x683 (moreKids b5x685 (moreKids b5x733 (moreKids b5x735 (moreKids b5x869 (moreKids b5x919 (moreKids b5x920 (moreKids b5x921 (moreKids b5x922 (moreKids b5x923 (moreKids b5x924 (moreKids b5x925 (moreKids b5x926 (moreKids b5x927 (moreKids b5x928 (moreKids b5x929 (moreKids b5x930 (moreKids b5x931 (moreKids b5x932 (moreKids b5x933 (moreKids b5x934 (moreKids b5x935 (moreKids b5x936 (moreKids b5x937 (noKids 5)))))))))))))))))))))))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x33 : loses 6 s6x33 :=
  certify 5 s6x33 [s5x1, s5x3, s5x4, s5x6, s5x11, s5x13, s5x17, s5x19, s5x23, s5x25, s5x38, s5x63, s5x64, s5x83, s5x107, s5x119, s5x134, s5x135, s5x136, s5x182, s5x183, s5x258, s5x259, s5x260, s5x307, s5x370, s5x424, s5x425, s5x426, s5x452, s5x453, s5x512, s5x575, s5x576, s5x577, s5x603, s5x604, s5x637, s5x653, s5x655, s5x684, s5x733, s5x734, s5x735, s5x770, s5x771, s5x789, s5x803, s5x815, s5x829, s5x841, s5x876, s5x888, s5x899, s5x900, s5x908, s5x909, s5x922, s5x923, s5x938, s5x939, s5x940, s5x941, s5x942, s5x943, s5x944, s5x945, s5x946, s5x947, s5x948, s5x949, s5x950, s5x951]
    (moreKids b5x1 (moreKids b5x3 (moreKids b5x4 (moreKids b5x6 (moreKids b5x11 (moreKids b5x13 (moreKids b5x17 (moreKids b5x19 (moreKids b5x23 (moreKids b5x25 (moreKids b5x38 (moreKids b5x63 (moreKids b5x64 (moreKids b5x83 (moreKids b5x107 (moreKids b5x119 (moreKids b5x134 (moreKids b5x135 (moreKids b5x136 (moreKids b5x182 (moreKids b5x183 (moreKids b5x258 (moreKids b5x259 (moreKids b5x260 (moreKids b5x307 (moreKids b5x370 (moreKids b5x424 (moreKids b5x425 (moreKids b5x426 (moreKids b5x452 (moreKids b5x453 (moreKids b5x512 (moreKids b5x575 (moreKids b5x576 (moreKids b5x577 (moreKids b5x603 (moreKids b5x604 (moreKids b5x637 (moreKids b5x653 (moreKids b5x655 (moreKids b5x684 (moreKids b5x733 (moreKids b5x734 (moreKids b5x735 (moreKids b5x770 (moreKids b5x771 (moreKids b5x789 (moreKids b5x803 (moreKids b5x815 (moreKids b5x829 (moreKids b5x841 (moreKids b5x876 (moreKids b5x888 (moreKids b5x899 (moreKids b5x900 (moreKids b5x908 (moreKids b5x909 (moreKids b5x922 (moreKids b5x923 (moreKids b5x938 (moreKids b5x939 (moreKids b5x940 (moreKids b5x941 (moreKids b5x942 (moreKids b5x943 (moreKids b5x944 (moreKids b5x945 (moreKids b5x946 (moreKids b5x947 (moreKids b5x948 (moreKids b5x949 (moreKids b5x950 (moreKids b5x951 (noKids 5))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x34 : loses 6 s6x34 :=
  certify 5 s6x34 [s5x1, s5x3, s5x4, s5x6, s5x7, s5x11, s5x13, s5x17, s5x19, s5x23, s5x25, s5x71, s5x143, s5x217, s5x308, s5x394, s5x456, s5x519, s5x609, s5x662, s5x715, s5x790, s5x856, s5x877, s5x910, s5x924, s5x952, s5x953, s5x954, s5x955, s5x956, s5x957, s5x958, s5x959, s5x960, s5x961, s5x962, s5x963, s5x964, s5x965]
    (moreKids b5x1 (moreKids b5x3 (moreKids b5x4 (moreKids b5x6 (moreKids b5x7 (moreKids b5x11 (moreKids b5x13 (moreKids b5x17 (moreKids b5x19 (moreKids b5x23 (moreKids b5x25 (moreKids b5x71 (moreKids b5x143 (moreKids b5x217 (moreKids b5x308 (moreKids b5x394 (moreKids b5x456 (moreKids b5x519 (moreKids b5x609 (moreKids b5x662 (moreKids b5x715 (moreKids b5x790 (moreKids b5x856 (moreKids b5x877 (moreKids b5x910 (moreKids b5x924 (moreKids b5x952 (moreKids b5x953 (moreKids b5x954 (moreKids b5x955 (moreKids b5x956 (moreKids b5x957 (moreKids b5x958 (moreKids b5x959 (moreKids b5x960 (moreKids b5x961 (moreKids b5x962 (moreKids b5x963 (moreKids b5x964 (moreKids b5x965 (noKids 5)))))))))))))))))))))))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x35 : loses 6 s6x35 :=
  certify 5 s6x35 [s5x39, s5x72, s5x112, s5x144, s5x186, s5x218, s5x263, s5x309, s5x342, s5x395, s5x457, s5x458, s5x639, s5x663, s5x687, s5x716, s5x740, s5x791, s5x804, s5x809, s5x901, s5x911, s5x925, s5x941, s5x966, s5x967, s5x968, s5x969, s5x970, s5x971, s5x972, s5x973, s5x974, s5x975, s5x976, s5x977]
    (moreKids b5x39 (moreKids b5x72 (moreKids b5x112 (moreKids b5x144 (moreKids b5x186 (moreKids b5x218 (moreKids b5x263 (moreKids b5x309 (moreKids b5x342 (moreKids b5x395 (moreKids b5x457 (moreKids b5x458 (moreKids b5x639 (moreKids b5x663 (moreKids b5x687 (moreKids b5x716 (moreKids b5x740 (moreKids b5x791 (moreKids b5x804 (moreKids b5x809 (moreKids b5x901 (moreKids b5x911 (moreKids b5x925 (moreKids b5x941 (moreKids b5x966 (moreKids b5x967 (moreKids b5x968 (moreKids b5x969 (moreKids b5x970 (moreKids b5x971 (moreKids b5x972 (moreKids b5x973 (moreKids b5x974 (moreKids b5x975 (moreKids b5x976 (moreKids b5x977 (noKids 5)))))))))))))))))))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x36 : loses 6 s6x36 :=
  certify 5 s6x36 [s5x40, s5x73, s5x113, s5x145, s5x187, s5x219, s5x264, s5x372, s5x495, s5x520, s5x549, s5x610, s5x612, s5x640, s5x664, s5x688, s5x717, s5x741, s5x831, s5x857, s5x879, s5x902, s5x912, s5x926, s5x942, s5x978, s5x979, s5x980, s5x981, s5x982, s5x983, s5x984, s5x985, s5x986, s5x987, s5x988, s5x989, s5x990]
    (moreKids b5x40 (moreKids b5x73 (moreKids b5x113 (moreKids b5x145 (moreKids b5x187 (moreKids b5x219 (moreKids b5x264 (moreKids b5x372 (moreKids b5x495 (moreKids b5x520 (moreKids b5x549 (moreKids b5x610 (moreKids b5x612 (moreKids b5x640 (moreKids b5x664 (moreKids b5x688 (moreKids b5x717 (moreKids b5x741 (moreKids b5x831 (moreKids b5x857 (moreKids b5x879 (moreKids b5x902 (moreKids b5x912 (moreKids b5x926 (moreKids b5x942 (moreKids b5x978 (moreKids b5x979 (moreKids b5x980 (moreKids b5x981 (moreKids b5x982 (moreKids b5x983 (moreKids b5x984 (moreKids b5x985 (moreKids b5x986 (moreKids b5x987 (moreKids b5x988 (moreKids b5x989 (moreKids b5x990 (noKids 5)))))))))))))))))))))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x37 : loses 6 s6x37 :=
  certify 5 s6x37 [s5x1, s5x3, s5x4, s5x6, s5x11, s5x13, s5x17, s5x19, s5x23, s5x25, s5x74, s5x144, s5x145, s5x146, s5x186, s5x187, s5x218, s5x219, s5x220, s5x263, s5x264, s5x310, s5x311, s5x343, s5x396, s5x401, s5x457, s5x458, s5x459, s5x494, s5x521, s5x548, s5x610, s5x611, s5x612, s5x665, s5x716, s5x717, s5x718, s5x740, s5x741, s5x792, s5x805, s5x811, s5x830, s5x858, s5x878, s5x913, s5x927, s5x962, s5x963, s5x969, s5x970, s5x981, s5x982, s5x991, s5x992, s5x993, s5x994, s5x995, s5x996, s5x997, s5x998, s5x999, s5x1000, s5x1001, s5x1002]
    (moreKids b5x1 (moreKids b5x3 (moreKids b5x4 (moreKids b5x6 (moreKids b5x11 (moreKids b5x13 (moreKids b5x17 (moreKids b5x19 (moreKids b5x23 (moreKids b5x25 (moreKids b5x74 (moreKids b5x144 (moreKids b5x145 (moreKids b5x146 (moreKids b5x186 (moreKids b5x187 (moreKids b5x218 (moreKids b5x219 (moreKids b5x220 (moreKids b5x263 (moreKids b5x264 (moreKids b5x310 (moreKids b5x311 (moreKids b5x343 (moreKids b5x396 (moreKids b5x401 (moreKids b5x457 (moreKids b5x458 (moreKids b5x459 (moreKids b5x494 (moreKids b5x521 (moreKids b5x548 (moreKids b5x610 (moreKids b5x611 (moreKids b5x612 (moreKids b5x665 (moreKids b5x716 (moreKids b5x717 (moreKids b5x718 (moreKids b5x740 (moreKids b5x741 (moreKids b5x792 (moreKids b5x805 (moreKids b5x811 (moreKids b5x830 (moreKids b5x858 (moreKids b5x878 (moreKids b5x913 (moreKids b5x927 (moreKids b5x962 (moreKids b5x963 (moreKids b5x969 (moreKids b5x970 (moreKids b5x981 (moreKids b5x982 (moreKids b5x991 (moreKids b5x992 (moreKids b5x993 (moreKids b5x994 (moreKids b5x995 (moreKids b5x996 (moreKids b5x997 (moreKids b5x998 (moreKids b5x999 (moreKids b5x1000 (moreKids b5x1001 (moreKids b5x1002 (noKids 5))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x38 : loses 6 s6x38 :=
  certify 5 s6x38 [s5x1, s5x3, s5x4, s5x6, s5x7, s5x11, s5x13, s5x17, s5x19, s5x23, s5x25, s5x75, s5x147, s5x221, s5x312, s5x397, s5x460, s5x522, s5x582, s5x666, s5x742, s5x793, s5x842, s5x859, s5x928, s5x943, s5x973, s5x996, s5x1003, s5x1004, s5x1005, s5x1006, s5x1007, s5x1008, s5x1009, s5x1010, s5x1011, s5x1012, s5x1013, s5x1014]
    (moreKids b5x1 (moreKids b5x3 (moreKids b5x4 (moreKids b5x6 (moreKids b5x7 (moreKids b5x11 (moreKids b5x13 (moreKids b5x17 (moreKids b5x19 (moreKids b5x23 (moreKids b5x25 (moreKids b5x75 (moreKids b5x147 (moreKids b5x221 (moreKids b5x312 (moreKids b5x397 (moreKids b5x460 (moreKids b5x522 (moreKids b5x582 (moreKids b5x666 (moreKids b5x742 (moreKids b5x793 (moreKids b5x842 (moreKids b5x859 (moreKids b5x928 (moreKids b5x943 (moreKids b5x973 (moreKids b5x996 (moreKids b5x1003 (moreKids b5x1004 (moreKids b5x1005 (moreKids b5x1006 (moreKids b5x1007 (moreKids b5x1008 (moreKids b5x1009 (moreKids b5x1010 (moreKids b5x1011 (moreKids b5x1012 (moreKids b5x1013 (moreKids b5x1014 (noKids 5)))))))))))))))))))))))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x39 : loses 6 s6x39 :=
  certify 5 s6x39 [s5x41, s5x76, s5x114, s5x148, s5x188, s5x222, s5x265, s5x313, s5x344, s5x398, s5x461, s5x462, s5x496, s5x523, s5x550, s5x583, s5x613, s5x794, s5x806, s5x813, s5x832, s5x843, s5x860, s5x880, s5x964, s5x974, s5x997, s5x1015, s5x1016, s5x1017, s5x1018, s5x1019, s5x1020, s5x1021, s5x1022, s5x1023]
    (moreKids b5x41 (moreKids b5x76 (moreKids b5x114 (moreKids b5x148 (moreKids b5x188 (moreKids b5x222 (moreKids b5x265 (moreKids b5x313 (moreKids b5x344 (moreKids b5x398 (moreKids b5x461 (moreKids b5x462 (moreKids b5x496 (moreKids b5x523 (moreKids b5x550 (moreKids b5x583 (moreKids b5x613 (moreKids b5x794 (moreKids b5x806 (moreKids b5x813 (moreKids b5x832 (moreKids b5x843 (moreKids b5x860 (moreKids b5x880 (moreKids b5x964 (moreKids b5x974 (moreKids b5x997 (moreKids b5x1015 (moreKids b5x1016 (moreKids b5x1017 (moreKids b5x1018 (moreKids b5x1019 (moreKids b5x1020 (moreKids b5x1021 (moreKids b5x1022 (moreKids b5x1023 (noKids 5)))))))))))))))))))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x40 : loses 6 s6x40 :=
  certify 5 s6x40 [s5x42, s5x77, s5x115, s5x149, s5x189, s5x223, s5x266, s5x375, s5x497, s5x524, s5x551, s5x584, s5x614, s5x642, s5x667, s5x690, s5x743, s5x745, s5x833, s5x844, s5x861, s5x881, s5x904, s5x929, s5x945, s5x989, s5x1024, s5x1025, s5x1026, s5x1027, s5x1028, s5x1029, s5x1030, s5x1031, s5x1032, s5x1033, s5x1034, s5x1035]
    (moreKids b5x42 (moreKids b5x77 (moreKids b5x115 (moreKids b5x149 (moreKids b5x189 (moreKids b5x223 (moreKids b5x266 (moreKids b5x375 (moreKids b5x497 (moreKids b5x524 (moreKids b5x551 (moreKids b5x584 (moreKids b5x614 (moreKids b5x642 (moreKids b5x667 (moreKids b5x690 (moreKids b5x743 (moreKids b5x745 (moreKids b5x833 (moreKids b5x844 (moreKids b5x861 (moreKids b5x881 (moreKids b5x904 (moreKids b5x929 (moreKids b5x945 (moreKids b5x989 (moreKids b5x1024 (moreKids b5x1025 (moreKids b5x1026 (moreKids b5x1027 (moreKids b5x1028 (moreKids b5x1029 (moreKids b5x1030 (moreKids b5x1031 (moreKids b5x1032 (moreKids b5x1033 (moreKids b5x1034 (moreKids b5x1035 (noKids 5)))))))))))))))))))))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x41 : loses 6 s6x41 :=
  certify 5 s6x41 [s5x1, s5x3, s5x4, s5x6, s5x11, s5x13, s5x17, s5x19, s5x23, s5x25, s5x78, s5x148, s5x149, s5x150, s5x188, s5x189, s5x222, s5x223, s5x224, s5x265, s5x266, s5x314, s5x315, s5x345, s5x399, s5x403, s5x461, s5x462, s5x463, s5x525, s5x583, s5x584, s5x585, s5x613, s5x614, s5x641, s5x668, s5x689, s5x743, s5x744, s5x745, s5x795, s5x807, s5x815, s5x845, s5x862, s5x903, s5x930, s5x944, s5x965, s5x975, s5x998, s5x1002, s5x1013, s5x1014, s5x1018, s5x1019, s5x1027, s5x1028, s5x1036, s5x1037, s5x1038, s5x1039, s5x1040, s5x1041, s5x1042, s5x1043]
    (moreKids b5x1 (moreKids b5x3 (moreKids b5x4 (moreKids b5x6 (moreKids b5x11 (moreKids b5x13 (moreKids b5x17 (moreKids b5x19 (moreKids b5x23 (moreKids b5x25 (moreKids b5x78 (moreKids b5x148 (moreKids b5x149 (moreKids b5x150 (moreKids b5x188 (moreKids b5x189 (moreKids b5x222 (moreKids b5x223 (moreKids b5x224 (moreKids b5x265 (moreKids b5x266 (moreKids b5x314 (moreKids b5x315 (moreKids b5x345 (moreKids b5x399 (moreKids b5x403 (moreKids b5x461 (moreKids b5x462 (moreKids b5x463 (moreKids b5x525 (moreKids b5x583 (moreKids b5x584 (moreKids b5x585 (moreKids b5x613 (moreKids b5x614 (moreKids b5x641 (moreKids b5x668 (moreKids b5x689 (moreKids b5x743 (moreKids b5x744 (moreKids b5x745 (moreKids b5x795 (moreKids b5x807 (moreKids b5x815 (moreKids b5x845 (moreKids b5x862 (moreKids b5x903 (moreKids b5x930 (moreKids b5x944 (moreKids b5x965 (moreKids b5x975 (moreKids b5x998 (moreKids b5x1002 (moreKids b5x1013 (moreKids b5x1014 (moreKids b5x1018 (moreKids b5x1019 (moreKids b5x1027 (moreKids b5x1028 (moreKids b5x1036 (moreKids b5x1037 (moreKids b5x1038 (moreKids b5x1039 (moreKids b5x1040 (moreKids b5x1041 (moreKids b5x1042 (moreKids b5x1043 (noKids 5))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x42 : loses 6 s6x42 :=
  certify 5 s6x42 [s5x1, s5x3, s5x4, s5x6, s5x7, s5x11, s5x13, s5x17, s5x19, s5x23, s5x25, s5x85, s5x156, s5x228, s5x316, s5x377, s5x430, s5x498, s5x530, s5x619, s5x643, s5x673, s5x750, s5x772, s5x866, s5x885, s5x934, s5x949, s5x986, s5x999, s5x1032, s5x1041, s5x1044, s5x1045, s5x1046, s5x1047, s5x1048, s5x1049, s5x1050, s5x1051, s5x1052, s5x1053, s5x1054, s5x1055, s5x1056]
    (moreKids b5x1 (moreKids b5x3 (moreKids b5x4 (moreKids b5x6 (moreKids b5x7 (moreKids b5x11 (moreKids b5x13 (moreKids b5x17 (moreKids b5x19 (moreKids b5x23 (moreKids b5x25 (moreKids b5x85 (moreKids b5x156 (moreKids b5x228 (moreKids b5x316 (moreKids b5x377 (moreKids b5x430 (moreKids b5x498 (moreKids b5x530 (moreKids b5x619 (moreKids b5x643 (moreKids b5x673 (moreKids b5x750 (moreKids b5x772 (moreKids b5x866 (moreKids b5x885 (moreKids b5x934 (moreKids b5x949 (moreKids b5x986 (moreKids b5x999 (moreKids b5x1032 (moreKids b5x1041 (moreKids b5x1044 (moreKids b5x1045 (moreKids b5x1046 (moreKids b5x1047 (moreKids b5x1048 (moreKids b5x1049 (moreKids b5x1050 (moreKids b5x1051 (moreKids b5x1052 (moreKids b5x1053 (moreKids b5x1054 (moreKids b5x1055 (moreKids b5x1056 (noKids 5))))))))))))))))))))))))))))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b6x43 : loses 6 s6x43 :=
  certify 5 s6x43 [s5x1, s5x3, s5x4, s5x6, s5x11, s5x13, s5x17, s5x19, s5x23, s5x25, s5x86, s5x157, s5x229, s5x317, s5x378, s5x431, s5x531, s5x534, s5x554, s5x558, s5x620, s5x674, s5x693, s5x751, s5x773, s5x867, s5x869, s5x886, s5x888, s5x935, s5x950, s5x987, s5x989, s5x1000, s5x1002, s5x1033, s5x1042, s5x1054, s5x1055, s5x1056, s5x1057, s5x1058, s5x1059, s5x1060, s5x1061, s5x1062, s5x1063]
    (moreKids b5x1 (moreKids b5x3 (moreKids b5x4 (moreKids b5x6 (moreKids b5x11 (moreKids b5x13 (moreKids b5x17 (moreKids b5x19 (moreKids b5x23 (moreKids b5x25 (moreKids b5x86 (moreKids b5x157 (moreKids b5x229 (moreKids b5x317 (moreKids b5x378 (moreKids b5x431 (moreKids b5x531 (moreKids b5x534 (moreKids b5x554 (moreKids b5x558 (moreKids b5x620 (moreKids b5x674 (moreKids b5x693 (moreKids b5x751 (moreKids b5x773 (moreKids b5x867 (moreKids b5x869 (moreKids b5x886 (moreKids b5x888 (moreKids b5x935 (moreKids b5x950 (moreKids b5x987 (moreKids b5x989 (moreKids b5x1000 (moreKids b5x1002 (moreKids b5x1033 (moreKids b5x1042 (moreKids b5x1054 (moreKids b5x1055 (moreKids b5x1056 (moreKids b5x1057 (moreKids b5x1058 (moreKids b5x1059 (moreKids b5x1060 (moreKids b5x1061 (moreKids b5x1062 (moreKids b5x1063 (noKids 5))))))))))))))))))))))))))))))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem b7x0 : loses 7 s7x0 :=
  certify 6 s7x0 [s6x0, s6x1, s6x2, s6x3, s6x4, s6x5, s6x6, s6x7, s6x8, s6x9, s6x10, s6x11, s6x12, s6x13, s6x14, s6x15, s6x16, s6x17, s6x18, s6x19, s6x20, s6x21, s6x22, s6x23, s6x24, s6x25, s6x26, s6x27, s6x28, s6x29, s6x30, s6x31, s6x32, s6x33, s6x34, s6x35, s6x36, s6x37, s6x38, s6x39, s6x40, s6x41, s6x42, s6x43]
    (moreKids b6x0 (moreKids b6x1 (moreKids b6x2 (moreKids b6x3 (moreKids b6x4 (moreKids b6x5 (moreKids b6x6 (moreKids b6x7 (moreKids b6x8 (moreKids b6x9 (moreKids b6x10 (moreKids b6x11 (moreKids b6x12 (moreKids b6x13 (moreKids b6x14 (moreKids b6x15 (moreKids b6x16 (moreKids b6x17 (moreKids b6x18 (moreKids b6x19 (moreKids b6x20 (moreKids b6x21 (moreKids b6x22 (moreKids b6x23 (moreKids b6x24 (moreKids b6x25 (moreKids b6x26 (moreKids b6x27 (moreKids b6x28 (moreKids b6x29 (moreKids b6x30 (moreKids b6x31 (moreKids b6x32 (moreKids b6x33 (moreKids b6x34 (moreKids b6x35 (moreKids b6x36 (moreKids b6x37 (moreKids b6x38 (moreKids b6x39 (moreKids b6x40 (moreKids b6x41 (moreKids b6x42 (moreKids b6x43 (noKids 6)))))))))))))))))))))))))))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
end TwoLit8721

namespace TwoLit8721
theorem lower : ¬(∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧
    C.size ≤ 7 ∧ Spec C) :=
  initialLoss [s7x0]
    (moreKids b7x0 (noKids 7))
    (by decide +kernel)


end TwoLit8721

end PEqualNP.Outside.L_meta_100241.Minor

namespace PEqualNP.Outside.L_meta_100241
theorem Minor : (¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 7 ∧ ∀ i j : Fin 5, C.eval (List.ofFn fun a : Fin 5 => decide (a = i ∨ a = j)) = (8721 : ℕ).testBit (5 * min i.val j.val + max i.val j.val))) :=
  PEqualNP.Outside.L_meta_100241.Minor.TwoLit8721.lower

end PEqualNP.Outside.L_meta_100241

namespace PEqualNP.Outside.L_meta_100241
namespace BooleanPin
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

inductive Ref where
  | low | high | wire (i : Nat)
  deriving DecidableEq
open Ref

def rd (x : List Bool) : Ref → Bool
  | low => false
  | high => true
  | wire i => x.getD i false

def args (a : List Ref) (g : Gate) : List Ref := g.inputs.map (fun i => a.getD i low)

def legal (g : Gate) := g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧
  g.inputs.length ≤ 2 ∧ (g.op=.not → g.inputs.length ≤ 1)

def drop : GateOp → List Ref → Option Ref
  | .and, [] => some high
  | .or, [] => some low
  | .not, [] => some high
  | .and, [a] | .or, [a] => some a
  | .and, [low,_] | .and, [_,low] => some low
  | .and, [high,a] | .and, [a,high] => some a
  | .or, [high,_] | .or, [_,high] => some high
  | .or, [low,a] | .or, [a,low] => some a
  | .not, [low] => some high
  | .not, [high] => some low
  | _, _ => none

def index (lim : Nat) : Ref → Nat
  | wire i => i
  | _ => lim

def wired (g : Gate) (as : List Ref) (lim : Nat) : Gate :=
  ⟨g.op, as.map (index lim)⟩

def plan (lim : Nat) (a : List Ref) : List Gate → List Gate × List Ref
  | [] => ([], a)
  | g :: gs =>
    let as := args a g
    match drop g.op as with
    | some z => plan lim (a ++ [z]) gs
    | none =>
      let res := plan (lim + 1) (a ++ [wire lim]) gs
      (wired g as lim :: res.1, res.2)

def step (x : List Bool) (g : Gate) : List Bool :=
  x ++ [g.op.eval (g.inputs.map (fun i => x.getD i false))]

def valid (a : List Ref) (lim : Nat) := ∀ i, wire i ∈ a → i < lim

private theorem arg_sem (x : List Bool) (a : List Ref) (g : Gate) :
    g.inputs.map (fun i => (a.map (rd x)).getD i false) = (args a g).map (rd x) := by
  simp only [args,List.map_map]
  apply List.map_congr_left
  intro i _
  by_cases h : i<a.length
  · simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem,h]
  · have hh : a.length ≤ i := by omega
    simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none,hh,rd]

private theorem drop_sem (x : List Bool) (op : GateOp) (as : List Ref) (z : Ref)
    (h : drop op as = some z) : op.eval (as.map (rd x)) = rd x z := by
  revert h
  fun_cases drop op as <;> simp_all [GateOp.eval,rd] <;> rintro rfl <;> simp

private theorem drop_mem (op : GateOp) (as : List Ref) (i : Nat)
    (h : drop op as = some (wire i)) : wire i ∈ as := by
  revert h
  fun_cases drop op as <;> simp_all

private theorem getRef_mem {a : List Ref} {j i : Nat} (h : a.getD j low=wire i) : wire i ∈ a := by
  by_cases hj : j<a.length
  · have hz : a[j]=wire i := by simpa [List.getD_eq_getElem?_getD,hj] using h
    exact hz ▸ List.getElem_mem hj
  · simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none (by omega : a.length ≤ j)] at h

private theorem args_valid (a : List Ref) (g : Gate) (lim : Nat)
    (h : valid a lim) : valid (args a g) lim := by
  intro i hi
  obtain ⟨j,_,he⟩ := List.mem_map.mp hi
  exact h i (getRef_mem he)

private theorem wired_sem (x : List Bool) (op : GateOp) (as : List Ref)
    (h : drop op as=none) (ho : op=.and ∨ op=.or ∨ op=.not) (len : as.length≤2)
    (unary : op=.not → as.length≤1) :
    op.eval ((as.map (index x.length)).map (fun i => x.getD i false))=op.eval (as.map (rd x)) := by
  rcases as with _|⟨a,as⟩
  · rcases ho with rfl|rfl|rfl <;> rfl
  rcases as with _|⟨b,as⟩
  · cases a <;> rcases ho with rfl|rfl|rfl <;> simp_all [drop,index,rd,GateOp.eval]
  rcases as with _|⟨c,as⟩
  · cases a <;> cases b <;> rcases ho with rfl|rfl|rfl <;> simp_all [drop,index,rd,GateOp.eval]
  · simp at len

private theorem prefix_rd (x : List Bool) (a : List Ref) (v : Bool) (h : valid a x.length) :
    a.map (rd (x++[v])) = a.map (rd x) := by
  apply List.map_congr_left
  intro k hk
  cases k with
  | low | high => rfl
  | wire i => exact List.getD_append _ _ _ _ (h i hk)

theorem plan_sound (gs : List Gate) (a : List Ref) (x : List Bool) (validity : valid a x.length) (ok : ∀ g∈gs,legal g) :
    gs.foldl step (a.map (rd x)) =
      (plan x.length a gs).2.map (rd ((plan x.length a gs).1.foldl step x)) := by
  induction gs generalizing a x with
  | nil => rfl
  | cons g gs ih =>
    have tail : ∀ q∈gs,legal q := fun q h => ok q (List.mem_cons_of_mem _ h)
    obtain ⟨opok,sz,one⟩ := ok g (by simp)
    let v := g.op.eval ((args a g).map (rd x))
    have eq : step (a.map (rd x)) g = a.map (rd x) ++ [v] := by simp only [step,v,arg_sem]
    cases hd : drop g.op (args a g) with
    | some z =>
      have vz := drop_sem x _ _ _ hd
      have va : valid (a++[z]) x.length := by
        intro i hi
        rcases List.mem_append.mp hi with ha | hz
        · exact validity _ ha
        · have he : wire i = z := by simpa using hz
          subst z
          exact args_valid a g _ validity _ (drop_mem _ _ _ hd)
      simpa only [List.foldl_cons,eq,plan,hd,List.map_append,List.map_cons,List.map_nil,← vz] using ih (a++[z]) x va tail
    | none =>
      let y := x ++ [v]
      have hy : y.length = x.length+1 := by simp [y]
      have gate : step x (wired g (args a g) x.length) = y := by
        unfold step wired
        rw [wired_sem x _ _ hd (by simpa using opok) (by simpa [args] using sz) (fun h => by simpa [args] using one h)]
      have mapped : (a++[wire x.length]).map (rd y) = a.map (rd x)++[v] := by
        simp [y,prefix_rd x a v validity,rd,List.getD_eq_getElem?_getD]
      have va : valid (a++[wire x.length]) y.length := by
        intro i hi
        rcases List.mem_append.mp hi with ha | haz
        · have hi := validity _ ha
          omega
        · have hi : i=x.length := by simpa using haz
          omega
      have next := ih (a++[wire x.length]) y va tail
      rw [mapped,hy] at next
      simpa only [List.foldl_cons,eq,plan,hd,gate] using next


theorem plan_size (gs : List Gate) (a : List Ref) (lim : Nat) :
    (plan lim a gs).1.length ≤ gs.length := by
  induction gs generalizing a lim with
  | nil => exact Nat.le_refl _
  | cons g gs ih =>
    cases hd : drop g.op (args a g) with
    | some z => simpa only [plan,hd,List.length_cons] using (ih (a++[z]) lim).trans (Nat.le_succ _)
    | none => simpa only [plan,hd,List.length_cons] using Nat.succ_le_succ (ih (a++[wire lim]) (lim+1))

theorem plan_legal (gs : List Gate) (a : List Ref) (lim : Nat)
    (ok : ∀ g ∈ gs, legal g) : ∀ g ∈ (plan lim a gs).1, legal g := by
  induction gs generalizing a lim with
  | nil => simp [plan]
  | cons g gs ih =>
    have tail : ∀ k∈gs, legal k := fun k hk => ok k (List.mem_cons_of_mem _ hk)
    cases hd : drop g.op (args a g) with
    | some z => simpa only [plan,hd] using ih (a++[z]) lim tail
    | none =>
      simp only [plan,hd,List.mem_cons]
      intro k hk
      rcases hk with rfl | h
      · simpa [legal,wired,args] using ok g (by simp)
      · exact ih _ _ tail k h

private theorem must_drop {op : GateOp} {as : List Ref} (hop : op=.and ∨ op=.or ∨ op=.not)
    (sz : as.length≤2) (unary : op=.not → as.length≤1) (hz : low ∈ as) : ∃z, drop op as=some z := by
  rcases as with _|⟨a,as⟩
  · simp at hz
  rcases as with _|⟨b,as⟩
  · cases a <;> rcases hop with rfl|rfl|rfl <;> simp_all [drop]
  rcases as with _|⟨c,as⟩
  · cases a <;> cases b <;> rcases hop with rfl|rfl|rfl <;> simp_all [drop]
  · simp at sz

theorem plan_strict (gs : List Gate) (a : List Ref) (lim p : Nat)
    (validp : p < a.length) (pinned : a.getD p low=low)
    (ok : ∀ g∈gs, legal g) (used : ∃ g∈gs, p∈g.inputs) :
    (plan lim a gs).1.length < gs.length := by
  induction gs generalizing lim a with
  | nil => simp at used
  | cons g gs ih =>
    have tail : ∀ k∈gs, legal k := fun k hk => ok k (List.mem_cons_of_mem _ hk)
    by_cases hp : p∈g.inputs
    · have hz : low ∈ args a g := List.mem_map.mpr ⟨p,hp,pinned⟩
      obtain ⟨hop,sz,one⟩ := ok g (by simp)
      obtain ⟨z, hd⟩ := must_drop (by simpa using hop) (by simpa [args] using sz) (fun h => by simpa [args] using one h) hz
      simpa only [plan,hd,List.length_cons] using Nat.lt_succ_of_le (plan_size gs (a++[z]) lim)
    · obtain ⟨k,hk,hit⟩ := used
      have htt : ∃ u∈gs, p∈u.inputs := ⟨k,(List.mem_cons.mp hk).resolve_left (by rintro rfl; exact hp hit),hit⟩
      have go (z : Ref) (l : Nat) : (plan l (a++[z]) gs).1.length < gs.length := by
        apply ih _ _ (by simp; omega) _ tail htt
        exact (List.getD_append _ _ _ _ validp).trans pinned
      cases hd : drop g.op (args a g) with
      | none => simpa only [plan,hd,List.length_cons] using Nat.succ_lt_succ (go _ (lim+1))
      | some z => simpa only [plan,hd,List.length_cons] using (go z lim).trans_le (Nat.le_succ _)


private theorem lookup_map (x : List Bool) (a : List Ref) (i : Nat) :
    (a.map (rd x)).getD i false = rd x (a.getD i low) := by
  simpa [args] using arg_sem x a ⟨.or,[i]⟩

private theorem wire_count (gs : List Gate) (x : List Bool) :
    (gs.foldl step x).length = x.length+gs.length := by
  induction gs generalizing x with
  | nil => simp
  | cons g gs ih => simp [ih,step]; omega



noncomputable def cleanGate (g : Gate) : Gate := by
  classical
  exact ⟨g.op,if g.op=.not then g.inputs.take 1 else g.inputs⟩
noncomputable def clean (C : Circuit) : Circuit := ⟨C.gates.map cleanGate,C.output⟩

theorem clean_eval (C : Circuit) (x : List Bool) : (clean C).eval x=C.eval x := by
  have go (gs : List Gate) (y : List Bool) : (gs.map cleanGate).foldl step y=gs.foldl step y := by
    induction gs generalizing y with
    | nil => rfl
    | cons g gs ih =>
      simp only [List.map_cons,List.foldl_cons,ih]
      have eq : step y (cleanGate g)=step y g := by
        by_cases h : g.op=.not
        · rcases g with ⟨op,ins⟩
          dsimp at h;subst op
          cases ins <;> simp [step,cleanGate,GateOp.eval]
        · simp [step,cleanGate,h]
      rw [eq]
  exact congrArg (fun z : List Bool => z.getD C.output false) (go C.gates x)

theorem clean_legal (C : Circuit) (h : FanInTwo C) : ∀g∈(clean C).gates,legal g := by
  intro g hg
  obtain ⟨q,hq,rfl⟩:=List.mem_map.mp hg
  obtain ⟨hop,sz⟩:=h q hq
  by_cases hn : q.op=.not <;> simp [legal,cleanGate,hn,hop,sz]

def specialize (n : Nat) (a : List Ref) (C : Circuit) : Circuit :=
  let w:=plan n a C.gates
  ⟨w.1,index (n+w.1.length) (w.2.getD C.output low)⟩

theorem output_value (C : Circuit) (a : List Ref) (x : List Bool) (va : valid a x.length)
    (hg : ∀g∈C.gates,legal g) :
    C.eval (a.map (rd x)) =
      rd ((plan x.length a C.gates).1.foldl step x) ((plan x.length a C.gates).2.getD C.output low) := by
  change (C.gates.foldl step (a.map (rd x))).getD C.output false=_
  rw [plan_sound _ _ _ va hg,lookup_map]

theorem specialized_eval (C : Circuit) (a : List Ref) (x : List Bool) (va : valid a x.length)
    (hg : ∀g∈C.gates,legal g)
    (hn : (plan x.length a C.gates).2.getD C.output low ≠ high) :
    (specialize x.length a C).eval x=C.eval (a.map (rd x)) := by
  rw [output_value C a x va hg]
  let b:=plan x.length a C.gates
  let y:=b.1.foldl step x
  have hy : y.length=x.length+b.1.length := wire_count _ _
  change y.getD (index (x.length+b.1.length) (b.2.getD C.output low)) false=rd y (b.2.getD C.output low)
  cases e : b.2.getD C.output low with
  | wire j => rfl
  | high => exact (hn e).elim
  | low => simp [index,rd,←hy,List.getD_eq_getElem?_getD]

def agreeOff (p : Nat) (x y : List Bool) := x.length=y.length ∧ ∀i,i≠p → x.getD i false=y.getD i false

private theorem step_agree {p} (g : Gate) (x y : List Bool) (h : agreeOff p x y) (skip : p∉g.inputs) :
    agreeOff p (step x g) (step y g) := by
  have same : g.inputs.map (fun i => x.getD i false)=g.inputs.map (fun i => y.getD i false) :=
    List.map_congr_left (fun i hi => h.2 i (fun e => skip (e ▸ hi)))
  refine ⟨by simp [step,h.1],?_⟩
  intro i hi
  by_cases hh : i<x.length
  · rw [step,step,List.getD_append _ _ _ _ hh,List.getD_append _ _ _ _ (h.1 ▸ hh)]
    exact h.2 i hi
  · simp only [step,same]
    simp only [List.getD_eq_getElem?_getD,List.getElem?_append_right (Nat.le_of_not_gt hh),
      List.getElem?_append_right (show y.length ≤ i by have := h.1;omega),h.1]

private theorem hold_raw (gs : List Gate) (x : List Bool) (p : Nat) (hp : p<x.length) :
    (gs.foldl step x).getD p false=x.getD p false := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih =>
    rw [List.foldl_cons,ih _ (by simp [step];omega)]
    exact List.getD_append _ _ _ _ hp

theorem uses_pin (C : Circuit) (p : Nat) (x y z : List Bool)
    (h : agreeOff p x y) (ne : C.eval x≠C.eval y)
    (hz : p<z.length) (raw : C.eval z≠z.getD p false) : ∃g∈C.gates,p∈g.inputs := by
  by_contra! no
  have run (gs : List Gate) (a b : List Bool) (same : agreeOff p a b) (skip : ∀g∈gs,p∉g.inputs) :
      agreeOff p (gs.foldl step a) (gs.foldl step b) := by
    induction gs generalizing a b with
    | nil => exact same
    | cons g gs ih =>
      exact ih _ _ (step_agree _ _ _ same (skip g (by simp))) (fun q hq => skip q (by simp [hq]))
  by_cases hraw : C.output=p
  · apply raw
    change (C.gates.foldl step z).getD C.output false=_
    rw [hraw,hold_raw _ _ _ hz]
  · exact ne ((run C.gates x y h no).2 C.output hraw)

theorem shrink (C : Circuit) (hc : FanInTwo C) (n p : Nat) (a : List Ref)
    (va : valid a n) (hp : p<a.length) (pin : a.getD p low=low)
    (sensitive : ∃x y,agreeOff p x y ∧ C.eval x≠C.eval y)
    (other : ∃z,p<z.length ∧ C.eval z≠z.getD p false)
    (not_true : ∃x : List Bool,x.length=n ∧ C.eval (a.map (rd x))=false) :
    ∃D : Circuit,FanInTwo D ∧ D.size<C.size ∧ ∀x : List Bool,x.length=n → D.eval x=C.eval (a.map (rd x)) := by
  let E:=clean C
  have he : ∀z,E.eval z=C.eval z := clean_eval C
  have ge := clean_legal C hc
  obtain ⟨x,y,h,ne⟩:=sensitive
  obtain ⟨z,hz,raw⟩:=other
  have use:=uses_pin E p x y z h (by simpa only [he] using ne) hz (by simpa only [he] using raw)
  let D:=specialize n a E
  refine ⟨D,?_,?_,?_⟩
  · intro g hg
    have ok:=plan_legal E.gates a n ge g hg
    exact ⟨ok.1,ok.2.1⟩
  · have small := plan_strict E.gates a n p hp pin ge use
    simpa [D,specialize,E,clean,Circuit.size] using small
  · obtain ⟨w,hw,hv⟩:=not_true
    have entry := output_value E a w (hw ▸ va) ge
    rw [hw,he,hv] at entry
    have no : (plan n a E.gates).2.getD E.output low≠high := by
      intro eq;rw [eq] at entry;contradiction
    intro w hw
    have ans:=specialized_eval E a w (hw ▸ va) ge (by simpa only [hw] using no)
    simpa only [hw,he,D] using ans
end BooleanPin

namespace VertexFive
open BooleanPin BooleanPin.Ref PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def sample {n} (i j : Fin n) := List.ofFn (fun k : Fin n => decide (k=i ∨ k=j))
def G {n} (m : Nat) (i j : Fin n) := m.testBit (n*min i.val j.val+max i.val j.val)
def embed (i : Fin 5) : Fin 6 := [ (0 : Fin 6), (1 : Fin 6), (2 : Fin 6), (3 : Fin 6), (5 : Fin 6) ].getD i.val 0
def wires : List Ref := [wire 0,wire 1,wire 2,wire 3,low,wire 4]
theorem project :
    ∀i j : Fin 5,wires.map (rd (sample i j))=sample (embed i) (embed j) ∧
      G 35889 (embed i) (embed j)=G 8721 i j := by decide +kernel
theorem sensitive : agreeOff 4 (sample (1:Fin 6) 1) (sample (1:Fin 6) 4) := by
  refine ⟨rfl,?_⟩
  intro i diff
  by_cases small : i<6
  · have he : ∀k : Fin 6,k.val≠4 → (sample (1:Fin 6) 1).getD k.val false=(sample (1:Fin 6) 4).getD k.val false := by decide +kernel
    exact he ⟨i,small⟩ diff
  · have l : (sample (1:Fin 6) 1).length ≤ i := by simp [sample];omega
    have r : (sample (1:Fin 6) 4).length ≤ i := by simp [sample];omega
    simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none l,List.getElem?_eq_none r]
theorem transfer (C : Circuit) (hc : FanInTwo C)
    (he : ∀i j : Fin 6,C.eval (sample i j)=G 35889 i j) :
    ∃D : Circuit, FanInTwo D ∧ D.size<C.size ∧ ∀i j : Fin 5,D.eval (sample i j)=G 8721 i j := by
  have good : valid wires 5 := by intro i hi;simp [wires] at hi;omega
  obtain ⟨D,hg,less,sim⟩:=shrink C hc 5 4 wires good (by decide) (by decide)
    ⟨sample (1:Fin 6) 1,sample (1:Fin 6) 4,sensitive,by rw [he,he];decide⟩
    ⟨sample (0:Fin 6) 0,by decide,by rw [he];decide⟩
    ⟨sample (0:Fin 5) 1,by decide,by rw [(project 0 1).1,he];decide⟩
  refine ⟨D,hg,less,?_⟩
  intro i j
  rw [sim _ (by simp [sample]),(project i j).1,he,(project i j).2]
end VertexFive
end PEqualNP.Outside.L_meta_100241

theorem PEqualNP.Outside.L_meta_100241 : (¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 8 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (35889 : ℕ).testBit (6 * min i.val j.val + max i.val j.val))) := by
  rintro ⟨C, hc, hs, he⟩
  obtain ⟨D, hd, hsize, table⟩ := PEqualNP.Outside.L_meta_100241.VertexFive.transfer C hc he
  exact PEqualNP.Outside.L_meta_100241.Minor ⟨D, hd, by omega, table⟩
