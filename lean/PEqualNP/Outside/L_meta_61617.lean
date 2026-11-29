import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61617

-- No AND/OR circuit of fan-in two with at most 5 gates represents the 5 by 5 graph with mask 3247136 on the
-- one-a-side promise. The passage from circuits to sets of live wires (build, live, compress, cuts, compile and
-- their proofs) is the checked file lean/PEqualNP/Outside/L_meta_6343.lean of this repository, by Bastian Milan
-- (PR 12547, Apache-2.0), in the form of L_meta_20636.lean. The search differs: it consults a small table of
-- live sets (ents) that are shown dead one theorem each, by a local search that stops at other entries;
-- table_sound proves that this is enough.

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

abbrev W := BitVec 252

def ops (x y : W) : List W := [x &&& y, x ||| y]

def sep (x : W) : BitVec 126 := ((x >>> 126) &&& ~~~x).setWidth 126

def cuts (ws : List W) : BitVec 126 := ws.foldr (fun w v => sep w ||| v) 0

def goal : W := (-1 : BitVec 126) ++ (0 : BitVec 126)

def singles {α : Type} : List α → List (α × List α)
  | [] => []
  | a :: rest => (a, rest) :: (singles rest).map (fun (b, bs) => (b, a :: bs))

def pairs {α : Type} : List α → List (α × α × List α)
  | [] => []
  | a :: rest => (singles rest).map (fun (b, bs) => (a, b, bs)) ++
      (pairs rest).map (fun (b, c, bs) => (b, c, a :: bs))

def rawInputs : List W :=
  [0x1f0007c001f0007c001f0007c001f, 0xffffc01e00078001e00078001e00078001e0, 0xfffffffff000000e00038000e00038000e00038000e00, 0xfffffffff0000000000000070001c00070001c00070001c0007000, 0xfffffffff000000000000000000000038000e00038000e00038000e00038000, 0x3ffff00003ffff00003ffffffffc0001000040001000040001000040001, 0xffffc0000ffffc0000ffffc0000000000022000880022000880022000880022, 0x9244249109244249109244249109244, 0x12488492212488492212488492212488, 0x24910924424910924424910924424910]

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

def differs (i : Fin 126) (w : W) : Prop :=
  w.getLsbD (126 + i.val) = true ∧ w.getLsbD i.val = false

theorem ops_differs (i : Fin 126) (a b : W) (z : W) (hz : z ∈ basicOps a b)
    (hd : differs i z) : differs i a ∨ differs i b := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  unfold differs at hd ⊢
  rcases hz with rfl | rfl <;> revert hd <;>
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or] <;>
    cases a.getLsbD (126 + i.val) <;> cases a.getLsbD i.val <;>
    cases b.getLsbD (126 + i.val) <;> cases b.getLsbD i.val <;> simp

theorem goal_differs : ∀ i : Fin 126, differs i goal := by
  unfold differs
  decide +kernel

theorem cuts_spec (ws : List W) (i : Fin 126) :
    (cuts ws).getLsbD i.val = true ↔ ∃ w ∈ ws, differs i w := by
  induction ws with
  | nil => simp [cuts]
  | cons a rest ih =>
    change (sep a ||| cuts rest).getLsbD i.val = true ↔ _
    rw [BitVec.getLsbD_or, Bool.or_eq_true, ih]
    have hi : i.val < 252 := by omega
    simp [sep, i.isLt, differs, hi, Nat.add_comm]

theorem cuts_full {k : ℕ} {ws : List W} (h : live basicOps goal k ws.toFinset) :
    cuts ws = -1 := by
  apply BitVec.eq_of_getElem_eq
  intro j hj
  have hw := live_separates (differs ⟨j, hj⟩) (goal_differs ⟨j, hj⟩) (ops_differs ⟨j, hj⟩) h
  have hbit := (cuts_spec ws ⟨j, hj⟩).mpr (by simpa using hw)
  change (cuts ws)[j] = (BitVec.allOnes 126)[j]
  rw [BitVec.getElem_allOnes]
  simpa only [BitVec.getLsbD_eq_getElem hj] using hbit

theorem ops_swap (a b : W) : basicOps a b = basicOps b a := by
  ext z
  simp [basicOps, ops, BitVec.and_comm, BitVec.or_comm]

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

private def possible (w : List W) (z : W) : Bool :=
  z == 0 || z == BitVec.allOnes 252 || w.any (fun u => z == u ||
    w.any (fun v => z == (u &&& v) || z == (u ||| v)))

private def bit (k : Fin 252) (z : W) : Bool := z[k.val]

private theorem read_bit (w : List W) (i : ℕ) (k : Fin 252) :
    (w.map (bit k)).getD i false = bit k (w.getD i 0) := by
  by_cases h : i < w.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_none (Nat.le_of_not_gt h), bit]

private theorem read_wire (w : List W) (i : ℕ) : w.getD i 0 = 0 ∨ w.getD i 0 ∈ w := by
  by_cases h : i < w.length
  · exact Or.inr (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h])
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_gt h)]

private theorem atom {ws : List W} {x : W} (hx : x = 0 ∨ x ∈ ws) : possible ws x := by
  rcases hx with rfl | hx
  · simp [possible]
  · simp only [possible, Bool.or_eq_true, beq_iff_eq, List.any_eq_true]
    exact .inr ⟨x, hx, .inl rfl⟩

private theorem pair {ws : List W} {x y : W} (hx : x = 0 ∨ x ∈ ws) (hy : y = 0 ∨ y ∈ ws) :
    possible ws (x &&& y) ∧ possible ws (x ||| y) := by
  rcases hx with rfl | hx
  · simpa [possible] using atom hy
  rcases hy with rfl | hy
  · simpa [possible] using atom (.inr hx)
  · simp only [possible, Bool.or_eq_true, beq_iff_eq, List.any_eq_true]
    constructor
    · exact .inr ⟨x, hx, .inr ⟨y, hy, .inl rfl⟩⟩
    · exact .inr ⟨x, hx, .inr ⟨y, hy, .inr rfl⟩⟩

private def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private def legal (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2

set_option maxRecDepth 2000 in
private theorem gate_table (w ws : List W) (hw : w ⊆ ws) (g : Gate) (hg : legal g) :
    ∃ z, possible ws z ∧ ∀ k, step (w.map (bit k)) g = (w ++ [z]).map (bit k) := by
  have mem (i : ℕ) : w.getD i 0 = 0 ∨ w.getD i 0 ∈ ws :=
    (read_wire w i).imp_right (fun h => hw h)
  obtain ⟨op, args⟩ := g
  obtain ⟨hop, hlen⟩ := hg
  change op = .and ∨ op = .or at hop
  change args.length ≤ 2 at hlen
  cases args with
  | nil =>
    rcases hop with rfl | rfl
    · exact ⟨BitVec.allOnes 252, by simp [possible], by simp [step, GateOp.eval, bit]; decide⟩
    · exact ⟨0, by simp [possible], by simp [step, GateOp.eval, bit]⟩
  | cons i tail =>
    cases tail with
    | nil =>
      rcases hop with rfl | rfl
      · exact ⟨_, atom (mem i),
          by simp only [step, List.map_cons, List.map_nil, read_bit]; simp [GateOp.eval]⟩
      · exact ⟨_, atom (mem i),
          by simp only [step, List.map_cons, List.map_nil, read_bit]; simp [GateOp.eval]⟩
    | cons j tail =>
      cases tail with
      | cons => simp at hlen
      | nil =>
        rcases hop with rfl | rfl
        · exact ⟨_, (pair (mem i) (mem j)).1,
            by simp only [step, List.map_cons, List.map_nil, read_bit]; simp [GateOp.eval, bit]⟩
        · exact ⟨_, (pair (mem i) (mem j)).2,
            by simp only [step, List.map_cons, List.map_nil, read_bit]; simp [GateOp.eval, bit]⟩

def represents (available : Finset W) (w : List W) : Prop :=
  ∀ u ∈ w, u = 0 ∨ u = BitVec.allOnes 252 ∨ u ∈ available

theorem classify {available : Finset W} {ws : List W} (hw : represents available ws)
    {z : W} (hz : possible ws z) :
    z = 0 ∨ z = BitVec.allOnes 252 ∨ z ∈ available ∨
      ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧ z ∈ basicOps a b := by
  have lift {t : W} (h : t = 0 ∨ t = BitVec.allOnes 252 ∨ t ∈ available) :
      t = 0 ∨ t = BitVec.allOnes 252 ∨ t ∈ available ∨
        ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧ t ∈ basicOps a b :=
    h.imp_right (Or.imp_right Or.inl)
  simp only [possible, Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at hz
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

private theorem compile (gs : List Gate) (out : ℕ) (hg : ∀ g ∈ gs, legal g)
    (w : List W) (av : Finset W) (hw : represents av w)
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
      · exact False.elim ((by decide : goal ≠ BitVec.allOnes 252) h)
      · exact h
  | cons g gs ih =>
    obtain ⟨z, hz, hstep⟩ := gate_table w w (fun _ h => h) g (hg g (by simp))
    have fn := ih (fun g' h => hg g' (by simp [h])) (w ++ [z])
    have he' : ∀ k, (gs.foldl step ((w ++ [z]).map (bit k))).getD out false = bit k goal := by
      intro k; simpa only [List.foldl_cons, hstep] using he k
    have appendOK (h : z = 0 ∨ z = BitVec.allOnes 252 ∨ z ∈ av) : represents av (w ++ [z]) := by
      intro u hu
      rcases List.mem_append.mp hu with old | fresh
      · exact hw _ old
      · have eq : u = z := List.mem_singleton.mp fresh
        exact eq ▸ h
    rcases classify hw hz with h | h | h | ⟨a, ha, b, hb, hab, hop⟩
    · exact Or.inl (fn av (appendOK (.inl h)) he')
    · exact Or.inl (fn av (appendOK (.inr (.inl h))) he')
    · exact Or.inl (fn av (appendOK (.inr (.inr h))) he')
    · refine Or.inr ⟨a, ha, b, hb, hab, z, hop, fn (insert z av) ?_ he'⟩
      intro u hu
      rcases List.mem_append.mp hu with hu | hu
      · exact (hw _ hu).imp_right (Or.imp_right (Finset.mem_insert_of_mem ·))
      · simp_all

def lowK : ℕ := 5

def canon (l : List W) : List W := l.insertionSort (fun a b => a.toNat ≤ b.toNat)

theorem canon_perm (l : List W) : (canon l).Perm l := List.perm_insertionSort _ l

theorem canon_toFinset (l : List W) : (canon l).toFinset = l.toFinset := by
  ext v
  simp only [List.mem_toFinset]
  exact (canon_perm l).mem_iff

theorem canon_nodup {l : List W} (h : l.Nodup) : (canon l).Nodup := (canon_perm l).nodup_iff.mpr h

theorem canon_length (l : List W) : (canon l).length = l.length := (canon_perm l).length_eq

def canonB (c : Bool) (l : List W) : List W := if c then canon l else l

theorem canonB_toFinset (c : Bool) (l : List W) : (canonB c l).toFinset = l.toFinset := by
  cases c
  · rfl
  · exact canon_toFinset l

theorem canonB_nodup {c : Bool} {l : List W} (h : l.Nodup) : (canonB c l).Nodup := by
  cases c
  · exact h
  · exact canon_nodup h

theorem canonB_length (c : Bool) (l : List W) : (canonB c l).length = l.length := by
  cases c
  · rfl
  · exact canon_length l

def ltL : List W → List W → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => decide (a.toNat < b.toNat) || (a == b && ltL as bs)

inductive Tbl where
  | leaf : Tbl
  | node : Tbl → List W → ℕ → Tbl → Tbl

def Tbl.find : Tbl → List W → Option ℕ
  | .leaf, _ => none
  | .node l key k r, ws => if ws == key then some k else if ltL ws key then l.find ws else r.find ws

def Tbl.ins : Tbl → List W → ℕ → Tbl
  | .leaf, ws, k => .node .leaf ws k .leaf
  | .node l key k' r, ws, k =>
    if ws == key then .node l key k r
    else if ltL ws key then .node (l.ins ws k) key k' r else .node l key k' (r.ins ws k)

theorem Tbl.find_ins : ∀ (t : Tbl) (ws ws' : List W) (k k' : ℕ),
    (t.ins ws k).find ws' = some k' → (ws' = ws ∧ k' = k) ∨ t.find ws' = some k' := by
  intro t
  induction t with
  | leaf =>
    intro ws ws' k k' h
    simp only [Tbl.ins, Tbl.find] at h
    by_cases e : (ws' == ws) = true
    · rw [if_pos e] at h
      left; exact ⟨by simpa using e, by simpa using h.symm⟩
    · rw [if_neg e] at h
      simp at h
  | node l key kk r ihl ihr =>
    intro ws ws' k k' h
    simp only [Tbl.ins] at h
    by_cases e1 : (ws == key) = true
    · rw [if_pos e1] at h
      simp only [Tbl.find] at h ⊢
      by_cases e2 : (ws' == key) = true
      · rw [if_pos e2] at h
        left
        have a1 : ws = key := by simpa using e1
        have a2 : ws' = key := by simpa using e2
        exact ⟨a2.trans a1.symm, by simpa using h.symm⟩
      · rw [if_neg e2] at h ⊢
        right; exact h
    · rw [if_neg e1] at h
      by_cases e3 : ltL ws key = true
      · rw [if_pos e3] at h
        simp only [Tbl.find] at h ⊢
        by_cases e2 : (ws' == key) = true
        · rw [if_pos e2] at h ⊢; right; exact h
        · rw [if_neg e2] at h ⊢
          by_cases e4 : ltL ws' key = true
          · rw [if_pos e4] at h ⊢
            exact ihl ws ws' k k' h
          · rw [if_neg e4] at h ⊢
            right; exact h
      · rw [if_neg e3] at h
        simp only [Tbl.find] at h ⊢
        by_cases e2 : (ws' == key) = true
        · rw [if_pos e2] at h ⊢; right; exact h
        · rw [if_neg e2] at h ⊢
          by_cases e4 : ltL ws' key = true
          · rw [if_pos e4] at h ⊢
            right; exact h
          · rw [if_neg e4] at h ⊢
            exact ihr ws ws' k k' h

def mkT (es : List (List W × ℕ)) : Tbl := es.foldl (fun t e => t.ins e.1 e.2) Tbl.leaf

theorem find_foldl : ∀ (es : List (List W × ℕ)) (t : Tbl) (ws : List W) (k : ℕ),
    (es.foldl (fun t e => t.ins e.1 e.2) t).find ws = some k → (ws, k) ∈ es ∨ t.find ws = some k := by
  intro es
  induction es with
  | nil => intro t ws k h; right; exact h
  | cons e es ih =>
    obtain ⟨e1, e2⟩ := e
    intro t ws k h
    rw [List.foldl_cons] at h
    rcases ih (t.ins e1 e2) ws k h with h1 | h1
    · left; exact List.mem_cons_of_mem _ h1
    · rcases Tbl.find_ins t e1 ws e2 k h1 with ⟨a1, a2⟩ | h2
      · left; rw [a1, a2]; exact List.mem_cons_self
      · right; exact h2

theorem find_mkT (es : List (List W × ℕ)) (ws : List W) (k : ℕ) (h : (mkT es).find ws = some k) :
    (ws, k) ∈ es := by
  rcases find_foldl es Tbl.leaf ws k h with h1 | h1
  · exact h1
  · simp [Tbl.find] at h1

def memB (w : W) : List W → Bool
  | [] => false
  | a :: as => a == w || memB w as

theorem memB_iff (w : W) (l : List W) : memB w l = true ↔ w ∈ l := by
  induction l with
  | nil => simp [memB]
  | cons a as ih =>
    simp only [memB, Bool.or_eq_true, beq_iff_eq, ih, List.mem_cons]
    constructor
    · rintro (h | h)
      · exact .inl h.symm
      · exact .inr h
    · rintro (h | h)
      · exact .inl h.symm
      · exact .inr h

def nodupB : List W → Bool
  | [] => true
  | a :: as => !memB a as && nodupB as

theorem nodupB_iff (l : List W) : nodupB l = true ↔ l.Nodup := by
  induction l with
  | nil => simp [nodupB]
  | cons a as ih =>
    simp only [nodupB, Bool.and_eq_true, Bool.not_eq_true', List.nodup_cons, ih]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun hm => ?_, h2⟩
      rw [(memB_iff a as).mpr hm] at h1
      exact Bool.noConfusion h1
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h2⟩
      cases hb : memB a as with
      | false => rfl
      | true => exact absurd ((memB_iff a as).mp hb) h1

def dispatchC (cb : Bool) (extra : ℕ) (next : ℕ → List W → Bool) (a b : W) (r : List W) : Bool :=
  let base := cuts r
  (ops a b).any fun w =>
    let v := sep w ||| base
    ((v == -1) && next extra (canonB cb (w :: r))) ||
    ((extra != 0) && (((v ||| sep a == -1) && next (extra - 1) (canonB cb (w :: a :: r))) ||
                       ((v ||| sep b == -1) && next (extra - 1) (canonB cb (w :: b :: r))))) ||
    ((extra ≥ 2) && (v ||| sep a ||| sep b == -1) && next (extra - 2) (canonB cb (w :: a :: b :: r)))

theorem dispatchC_complete {cb : Bool} {k extra : ℕ} {a b z : W} {r kept : List W}
    (next : ℕ → List W → Bool)
    (hz : z ∈ basicOps a b) (hk : kept ∈ keepChoices a b r)
    (he : extra + r.length = k) (hn : kept.length ≤ k)
    (hc : cuts (z :: kept) = -1) (ht : next (k - kept.length) (canonB cb (z :: kept)) = true) :
    dispatchC cb extra next a b r = true := by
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

def knownT (T : Tbl) (ws : List W) (k : ℕ) : Bool :=
  decide (lowK ≤ k) && (match T.find ws with
    | some k' => decide (k ≤ k')
    | none => false)

theorem knownT_spec {T : Tbl} {ws : List W} {k : ℕ} (h : knownT T ws k = true) :
    ∃ k', T.find ws = some k' ∧ k ≤ k' := by
  unfold knownT at h
  rw [Bool.and_eq_true] at h
  obtain ⟨_, h2⟩ := h
  cases hf : T.find ws with
  | none => rw [hf] at h2; simp at h2
  | some k' => rw [hf] at h2; exact ⟨k', rfl, by simpa using h2⟩

def optT (T : Tbl) : ℕ → ℕ → List W → Bool
  | 0, _, ws => ws == [goal]
  | k + 1, extra, ws => ws == [goal] ||
      (!(knownT T ws (k + 1)) && (pairs ws).any (fun (a, b, r) => dispatchC (decide (lowK ≤ k)) extra (optT T k) a b r))

def expT (T : Tbl) (k extra : ℕ) (ws : List W) : Bool :=
  ws == [goal] || (pairs ws).any (fun (a, b, r) => dispatchC (decide (lowK ≤ k - 1)) extra (optT T (k - 1)) a b r)

def chk (T : Tbl) (e : List W × ℕ) : Bool :=
  decide (1 ≤ e.2) && nodupB e.1 && decide (e.1.length ≤ e.2 + 1) && !(expT T e.2 (e.2 + 1 - e.1.length) e.1)

theorem extend_live {m n : ℕ} {s : Finset W} (le : m ≤ n) (h : live basicOps goal m s) :
    live basicOps goal n s := by
  induction le with
  | refl => exact h
  | step _ ih => exact Or.inl ih

theorem expand_dead {T : Tbl} {cb : Bool} {j K0 extra : ℕ} {ws : List W}
    (hS : ∀ (e : ℕ) (c : List W), c.Nodup → e + c.length = K0 + 1 → optT T K0 e c = false →
      ¬ live basicOps goal j c.toFinset)
    (hne : ws ≠ [goal]) (hn : ws.Nodup) (room : extra + ws.length = K0 + 2)
    (hjK : j ≤ K0)
    (hany : (pairs ws).any (fun (a, b, r) => dispatchC cb extra (optT T K0) a b r) = false) :
    ¬ live basicOps goal (j + 1) ws.toFinset := by
  intro h
  rcases first_live h with done | ⟨a, ha, b, hb, hab, z, hz, hout, needed, hs, tail⟩
  · exact hne (singleton_list hn done)
  · obtain ⟨r, hm, hp⟩ := pick_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab
    have go {a b : W} (hmem : (a, b, r) ∈ pairs ws) (perm : ws.Perm (a :: b :: r))
        (hset : ws.toFinset = insert a (insert b needed)) (hop : z ∈ basicOps a b) : False := by
      obtain ⟨kept, hk, hnk, hfin⟩ := recover_kept perm hn hset
      have hznew : z ∉ kept := by
        intro hu
        apply hout
        rw [hset]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hfin ▸ (List.mem_toFinset.mpr hu)))
      have hnd : (z :: kept).Nodup := List.nodup_cons.mpr ⟨hznew, hnk⟩
      have hl : live basicOps goal j (z :: kept).toFinset := by
        simpa [hfin] using tail
      have hc := live_card hl
      rw [List.toFinset_card_of_nodup hnd, List.length_cons] at hc
      have len := perm.length_eq
      simp only [List.length_cons] at len
      have hfalse : dispatchC cb extra (optT T K0) a b r = false := by
        have hx := List.any_eq_false.mp hany (a, b, r) hmem
        simpa using hx
      have hchild : optT T K0 (K0 - kept.length) (canonB cb (z :: kept)) = false := by
        cases hv : optT T K0 (K0 - kept.length) (canonB cb (z :: kept)) with
        | false => rfl
        | true =>
          have ht := dispatchC_complete (cb := cb) (k := K0) (extra := extra) (optT T K0) hop hk (by omega) (by omega)
            (cuts_full hl) hv
          rw [ht] at hfalse
          exact Bool.noConfusion hfalse
      have hroom : (K0 - kept.length) + (canonB cb (z :: kept)).length = K0 + 1 := by
        rw [canonB_length, List.length_cons]; omega
      have hdead := hS (K0 - kept.length) (canonB cb (z :: kept)) (canonB_nodup hnd) hroom hchild
      apply hdead
      rw [canonB_toFinset]; exact hl
    rcases hm with direct | swap
    · exact go direct hp hs hz
    · exact go swap (hp.trans (.swap _ _ _)) (by rw [hs, Finset.insert_comm]) (ops_swap a b ▸ hz)

theorem table_sound {ents : List (List W × ℕ)} (hv : ∀ e ∈ ents, chk (mkT ents) e = true) :
    ∀ j : ℕ,
      (∀ (K' e : ℕ) (c : List W), j ≤ K' → c.Nodup → e + c.length = K' + 1 →
          optT (mkT ents) K' e c = false → ¬ live basicOps goal j c.toFinset) ∧
      (∀ (ws : List W) (k : ℕ), (ws, k) ∈ ents → j ≤ k → ¬ live basicOps goal j ws.toFinset) := by
  have entry : ∀ (ws : List W) (k : ℕ), (ws, k) ∈ ents →
      1 ≤ k ∧ ws.Nodup ∧ ws.length ≤ k + 1 ∧ expT (mkT ents) k (k + 1 - ws.length) ws = false := by
    intro ws k hmem
    have hchk := hv _ hmem
    simp only [chk, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hchk
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hchk
    exact ⟨h1, (nodupB_iff ws).mp h2, h3, h4⟩
  intro j
  induction j with
  | zero =>
    constructor
    · intro K' e c _ hn _ hopt hl
      have hc : c = [goal] := singleton_list hn hl
      rw [hc] at hopt
      cases K' <;> simp [optT] at hopt
    · intro ws k hmem _ hl
      obtain ⟨_, hn, _, h4⟩ := entry ws k hmem
      have hc : ws = [goal] := singleton_list hn hl
      rw [hc] at h4
      simp [expT] at h4
  | succ j ih =>
    obtain ⟨ihS, _⟩ := ih
    have hQ : ∀ (ws : List W) (k : ℕ), (ws, k) ∈ ents → j + 1 ≤ k →
        ¬ live basicOps goal (j + 1) ws.toFinset := by
      intro ws k hmem hjk
      obtain ⟨h1, hn, h3, h4⟩ := entry ws k hmem
      obtain ⟨K0, hK0⟩ : ∃ K0, k = K0 + 1 := ⟨k - 1, by omega⟩
      rw [hK0] at h4 h3 hjk
      simp only [expT, Bool.or_eq_false_iff, Nat.add_sub_cancel] at h4
      obtain ⟨hne, hany⟩ := h4
      exact expand_dead (fun e c hcn hroom hopt => ihS K0 e c (by omega) hcn hroom hopt)
        (by simpa using hne) hn (by omega) (by omega) hany
    refine ⟨?_, hQ⟩
    intro K' e c hjK hn hroom hopt
    obtain ⟨K0, hK0⟩ : ∃ K0, K' = K0 + 1 := ⟨K' - 1, by omega⟩
    rw [hK0] at hopt hroom hjK
    simp only [optT, Bool.or_eq_false_iff] at hopt
    obtain ⟨hne, hrest⟩ := hopt
    cases hk : knownT (mkT ents) c (K0 + 1) with
    | true =>
      obtain ⟨k'', hf, hle⟩ := knownT_spec hk
      exact hQ c k'' (find_mkT ents c k'' hf) (by omega)
    | false =>
      rw [hk] at hrest
      have hany : (pairs c).any (fun (a, b, r) => dispatchC (decide (lowK ≤ K0)) e (optT (mkT ents) K0) a b r) = false := by
        simpa using hrest
      exact expand_dead (fun e' c' hcn hroom' hopt' => ihS K0 e' c' (by omega) hcn hroom' hopt')
        (by simpa using hne) hn (by omega) (by omega) hany

theorem all_of_chunks {β : Type} (F : β → Bool) (n : ℕ) : ∀ (m : ℕ) (L : List β), L.length ≤ n * m →
    (∀ j < m, ((L.drop (n * j)).take n).all F = true) → L.all F = true := by
  intro m
  induction m with
  | zero =>
    intro L hl _
    have h0 : L = [] := List.eq_nil_of_length_eq_zero (by simpa using hl)
    simp [h0]
  | succ m ih =>
    intro L hl h
    rw [← List.take_append_drop n L, List.all_append, Bool.and_eq_true]
    refine ⟨by simpa using h 0 (by omega), ih (L.drop n) ?_ ?_⟩
    · rw [List.length_drop]
      rw [Nat.mul_succ] at hl
      generalize n * m = t at *
      omega
    · intro j hj
      have e : List.drop (n * j) (List.drop n L) = List.drop (n * (j + 1)) L := by
        rw [List.drop_drop]
        congr 1
        ring
      rw [e]
      exact h (j + 1) (by omega)


def ents : List (List W × ℕ) :=
  []

def TT : Tbl := mkT ents

theorem ents_ok : ents.all (chk TT) = true :=
  all_of_chunks (chk TT) 1 0 ents (by decide +kernel) (fun j hj => by
    interval_cases j
    exacts [])

def frontOK (l : List W) : Bool :=
  decide (6 < l.length) || !(optT TT 5 (6 - l.length) (canon l))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
theorem front_0 : ((inputs.sublists.drop (128 * 0)).take 128).all frontOK = true := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
theorem front_1 : ((inputs.sublists.drop (128 * 1)).take 128).all frontOK = true := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
theorem front_2 : ((inputs.sublists.drop (128 * 2)).take 128).all frontOK = true := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
theorem front_3 : ((inputs.sublists.drop (128 * 3)).take 128).all frontOK = true := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
theorem front_4 : ((inputs.sublists.drop (128 * 4)).take 128).all frontOK = true := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
theorem front_5 : ((inputs.sublists.drop (128 * 5)).take 128).all frontOK = true := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
theorem front_6 : ((inputs.sublists.drop (128 * 6)).take 128).all frontOK = true := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
theorem front_7 : ((inputs.sublists.drop (128 * 7)).take 128).all frontOK = true := by
  decide +kernel

theorem all_front : inputs.sublists.all frontOK = true :=
  all_of_chunks frontOK 128 8 inputs.sublists (by decide +kernel) (fun j hj => by
    interval_cases j
    exacts [front_0, front_1, front_2, front_3, front_4, front_5, front_6, front_7])

def A : Fin 5 → Fin 5 → Bool := fun (u : Fin 5) (v : Fin 5) => (3247136 : ℕ).testBit (5 * u.val + v.val)

def posL : List (Fin 5 × Fin 5) :=
  [(1, 0), (2, 0), (2, 1), (3, 0), (3, 1), (4, 0), (4, 1)]

def negL : List (Fin 5 × Fin 5) :=
  [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (1, 1), (1, 2), (1, 3), (1, 4), (2, 2), (2, 3), (2, 4), (3, 2), (3, 3), (3, 4), (4, 2), (4, 3), (4, 4)]

def samp (k : Fin 252) : Fin 5 × Fin 5 :=
  if k.val < 126 then negL.getD (k.val % 18) (0, 0) else posL.getD ((k.val - 126) / 18) (0, 0)

theorem input_rows : ∀ k : Fin 252,
    rawInputs.map (bit k) = PEqualNP.Represents.oneEach (samp k).1 (samp k).2 := by
  decide +kernel

theorem goal_rows : ∀ k : Fin 252, bit k goal = A (samp k).1 (samp k).2 := by
  decide +kernel

theorem rows_eval (C : Circuit) (hr : PEqualNP.Represents.Represents A C) (k : Fin 252) :
    (C.gates.foldl step (rawInputs.map (bit k))).getD C.output false = bit k goal := by
  rw [input_rows k, goal_rows k]
  exact hr (samp k).1 (samp k).2

theorem initial_rep : represents inputs.toFinset rawInputs := by
  intro u hu
  exact .inr (.inr (List.mem_toFinset.mpr hu))

theorem get_build (C : Circuit) (hg : Monotone2 C) (hr : PEqualNP.Represents.Represents A C) :
    build basicOps goal C.gates.length inputs.toFinset :=
  compile C.gates C.output hg rawInputs inputs.toFinset initial_rep (rows_eval C hr)

theorem inputs_nodup : inputs.Nodup := by decide +kernel

theorem no_small (C : Circuit) (hm : Monotone2 C) (hs : C.size ≤ 5)
    (hr : PEqualNP.Represents.Represents A C) : False := by
  obtain ⟨S, hsub, hl⟩ := compress (get_build C hm hr)
  have hl3 : live basicOps goal 5 S := extend_live hs hl
  let l := inputs.filter (fun w => decide (w ∈ S))
  have hlS : l.toFinset = S := by
    ext v
    simp only [l, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨List.mem_toFinset.mp (hsub h), h⟩
  have hnd : l.Nodup := inputs_nodup.filter _
  have hcard := live_card hl3
  rw [← hlS, List.toFinset_card_of_nodup hnd] at hcard
  have hmem : l ∈ inputs.sublists := List.mem_sublists.mpr List.filter_sublist
  have hrow := List.all_eq_true.mp all_front l hmem
  have h4 : decide (6 < l.length) = false := by simp; omega
  simp only [frontOK] at hrow
  rw [h4] at hrow
  have hopt : optT TT 5 (6 - l.length) (canon l) = false := by simpa using hrow
  have hS := (table_sound (ents := ents) (fun e he => List.all_eq_true.mp ents_ok e he) 5).1
  have hdead := hS 5 (6 - l.length) (canon l) (Nat.le_refl _) (canon_nodup hnd)
    (by rw [canon_length]; omega) hopt
  apply hdead
  rw [canon_toFinset, hlS]; exact hl3

end PEqualNP.Outside.L_meta_61617

theorem PEqualNP.Outside.L_meta_61617 : ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 5 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 3247136 (5 * i.val + j.val)) C) := by
  exact fun ⟨C, hm, _, hs, hr⟩ => PEqualNP.Outside.L_meta_61617.no_small C hm hs hr
