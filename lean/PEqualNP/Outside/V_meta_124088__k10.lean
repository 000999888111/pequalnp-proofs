import PEqualNP.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Sublists

namespace PEqualNP.Outside.V_meta_124088__k10_aux

section Live

variable {α : Type} [DecidableEq α]

private def build (ops : α → α → Finset α) (goal : α) : ℕ → Finset α → Prop
  | 0, available => goal ∈ available
  | k + 1, available => build ops goal k available ∨
    ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧
      ∃ z ∈ ops a b, build ops goal k (insert z available)

private def live (ops : α → α → Finset α) (goal : α) : ℕ → Finset α → Prop
  | 0, s => s = {goal}
  | k + 1, s => live ops goal k s ∨
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ ops a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live ops goal k (insert z rest)

private theorem compress {ops : α → α → Finset α} {goal : α} {k : ℕ} {available : Finset α}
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

private theorem live_card {ops : α → α → Finset α} {goal : α} {k : ℕ} {s : Finset α}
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

private theorem live_separates {ops : α → α → Finset α} {goal : α} (D : α → Prop)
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

private theorem first_live {ops : α → α → Finset α} {goal : α} {k : ℕ} {s : Finset α}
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

private abbrev W := BitVec 616

private def ops (x y : W) : List W := [x &&& y, x ||| y]

private abbrev basicOps (a b : W) : Finset W := (ops a b).toFinset

private def sep (x : W) : BitVec 308 := ((x >>> 308) &&& ~~~x).setWidth 308

private def cuts (ws : List W) : BitVec 308 := ws.foldr (fun w v => sep w ||| v) 0

private def allP : BitVec 308 := BitVec.allOnes 308

private def goal : W := (BitVec.allOnes 308) ++ (0 : BitVec 308)

private def singles {α : Type} : List α → List (α × List α)
  | [] => []
  | a :: rest => (a, rest) :: (singles rest).map (fun (b, bs) => (b, a :: bs))

private def pairs {α : Type} : List α → List (α × α × List α)
  | [] => []
  | a :: rest => (singles rest).map (fun (b, bs) => (a, b, bs)) ++
      (pairs rest).map (fun (b, c, bs) => (b, c, a :: bs))

private theorem pick_one {α : Type} {a : α} {ws : List α} (h : a ∈ ws) :
    ∃ rest, (a, rest) ∈ singles ws ∧ ws.Perm (a :: rest) := by
  induction ws with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with e | h
    · subst x; exact ⟨xs, by simp [singles], .refl _⟩
    · obtain ⟨rest, hm, hp⟩ := ih h
      refine ⟨x :: rest, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(a, rest), hm, rfl⟩), ?_⟩
      exact (hp.cons x).trans (.swap _ _ _)

private theorem pick_two {α : Type} {a b : α} {ws : List α}
    (ha : a ∈ ws) (hb : b ∈ ws) (hne : a ≠ b) :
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

private def differs (i : Fin 308) (w : W) : Prop :=
  w.getLsbD (308 + i.val) = true ∧ w.getLsbD i.val = false

private theorem ops_differs (i : Fin 308) (a b : W) (z : W) (hz : z ∈ basicOps a b)
    (hd : differs i z) : differs i a ∨ differs i b := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  unfold differs at hd ⊢
  rcases hz with rfl | rfl <;> revert hd <;>
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or] <;>
    cases a.getLsbD (308 + i.val) <;> cases a.getLsbD i.val <;>
    cases b.getLsbD (308 + i.val) <;> cases b.getLsbD i.val <;> simp

private theorem goal_differs : ∀ i : Fin 308, differs i goal := by intro i; unfold differs; revert i; decide +kernel

private theorem cuts_spec (ws : List W) (i : Fin 308) :
    (cuts ws).getLsbD i.val = true ↔ ∃ w ∈ ws, differs i w := by
  induction ws with
  | nil => simp [cuts]
  | cons a rest ih =>
    change (sep a ||| cuts rest).getLsbD i.val = true ↔ _
    rw [BitVec.getLsbD_or, Bool.or_eq_true, ih]
    have hi : i.val < 616 := by omega
    simp [sep, i.isLt, differs, hi, Nat.add_comm]

private theorem cuts_full {k : ℕ} {ws : List W} (h : live basicOps goal k ws.toFinset) :
    cuts ws = allP := by
  apply BitVec.eq_of_getElem_eq
  intro j hj
  have hw := live_separates (differs ⟨j, hj⟩) (goal_differs ⟨j, hj⟩) (ops_differs ⟨j, hj⟩) h
  have hbit := (cuts_spec ws ⟨j, hj⟩).mpr (by simpa using hw)
  change (cuts ws)[j] = (BitVec.allOnes 308)[j]
  rw [BitVec.getElem_allOnes]
  simpa only [BitVec.getLsbD_eq_getElem hj] using hbit

private theorem ops_swap (a b : W) : basicOps a b = basicOps b a := by
  ext z
  simp [basicOps, ops, BitVec.and_comm, BitVec.or_comm]

private def keepChoices {α : Type} (a b : α) (r : List α) : List (List α) :=
  [r, a :: r, b :: r, a :: b :: r]

private theorem recover_kept_map {ids rIds : List ℕ} {aId bId : ℕ} {f : ℕ → W}
    {needed : Finset W}
    (hp : ids.Perm (aId :: bId :: rIds)) (hn : (ids.map f).Nodup)
    (hs : (ids.map f).toFinset = insert (f aId) (insert (f bId) needed)) :
    ∃ kept ∈ keepChoices aId bId rIds, (kept.map f).Nodup ∧ (kept.map f).toFinset = needed := by
  have hpW : (ids.map f).Perm (f aId :: f bId :: rIds.map f) := hp.map f
  have habr := hpW.nodup_iff.mp hn
  have hbase : (ids.map f).toFinset = insert (f aId) (insert (f bId) (rIds.map f).toFinset) := by
    ext v
    simp [hpW.mem_iff]
  have henne : ∀ v, v ∈ rIds.map f ↔ v ∈ needed ∧ v ≠ f aId ∧ v ≠ f bId := by
    intro v
    have he : (v ∈ insert (f aId) (insert (f bId) (rIds.map f).toFinset)) ↔
        v ∈ insert (f aId) (insert (f bId) needed) := by
      rw [← hbase, ← hs]
    simp only [Finset.mem_insert, List.mem_toFinset] at he
    simp only [List.nodup_cons, List.mem_cons, not_or] at habr
    grind
  by_cases ha : f aId ∈ needed <;> by_cases hb : f bId ∈ needed
  · refine ⟨aId :: bId :: rIds, by simp [keepChoices], habr, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨aId :: rIds, by simp [keepChoices], ?_, ?_⟩
    · simp_all [List.nodup_cons]
    · ext v; simp [henne]; grind
  · refine ⟨bId :: rIds, by simp [keepChoices], (List.nodup_cons.mp habr).2, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨rIds, by simp [keepChoices], (List.nodup_cons.mp (List.nodup_cons.mp habr).2).2, ?_⟩
    ext v; simp [henne]; grind

private theorem singleton_list {ws : List W} (hn : ws.Nodup) (hs : ws.toFinset = {goal}) :
    ws = [goal] := by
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
  z == 0 || z == BitVec.allOnes 616 || w.any (fun u => z == u ||
    w.any (fun v => z == (u &&& v) || z == (u ||| v)))

private def bit (k : Fin 616) (z : W) : Bool := z[k.val]

private theorem read_bit (w : List W) (i : ℕ) (k : Fin 616) :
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
    · exact ⟨BitVec.allOnes 616, by simp [possible],
        by intro k; simp only [step, GateOp.eval, List.map_append, List.map_cons, List.map_nil, List.all_nil, bit, BitVec.getElem_allOnes]⟩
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

private def represents (available : Finset W) (w : List W) : Prop :=
  ∀ u ∈ w, u = 0 ∨ u = BitVec.allOnes 616 ∨ u ∈ available

private theorem classify {available : Finset W} {ws : List W} (hw : represents available ws)
    {z : W} (hz : possible ws z) :
    z = 0 ∨ z = BitVec.allOnes 616 ∨ z ∈ available ∨
      ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧ z ∈ basicOps a b := by
  have lift {t : W} (h : t = 0 ∨ t = BitVec.allOnes 616 ∨ t ∈ available) :
      t = 0 ∨ t = BitVec.allOnes 616 ∨ t ∈ available ∨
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
    · exact False.elim ((by decide +kernel : goal ≠ (0 : W)) hz)
    · rcases hw _ hm with h | h | h
      · exact False.elim ((by decide +kernel : goal ≠ (0 : W)) h)
      · exact False.elim ((by decide +kernel : goal ≠ BitVec.allOnes 616) h)
      · exact h
  | cons g gs ih =>
    obtain ⟨z, hz, hstep⟩ := gate_table w w (fun _ h => h) g (hg g (by simp))
    have fn := ih (fun g' h => hg g' (by simp [h])) (w ++ [z])
    have he' : ∀ k, (gs.foldl step ((w ++ [z]).map (bit k))).getD out false = bit k goal := by
      intro k; simpa only [List.foldl_cons, hstep] using he k
    have appendOK (h : z = 0 ∨ z = BitVec.allOnes 616 ∨ z ∈ av) :
        represents av (w ++ [z]) := by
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

-- Balanced binary tree structures for O(log N) kernel verification
private inductive BST
  | e
  | n (v : ℕ) (l r : BST)

private def bstMem (x : ℕ) : BST → Bool
  | .e => false
  | .n v l r =>
    if x == v then true
    else if x < v then bstMem x l
    else bstMem x r

private def allBST (p : ℕ → Bool) : BST → Bool
  | .e => true
  | .n v l r => p v && allBST p l && allBST p r

private theorem allBST_mem {p : ℕ → Bool} {t : BST} {x : ℕ}
    (ha : allBST p t = true) (hm : bstMem x t = true) : p x = true := by
  induction t with
  | e => simp [bstMem] at hm
  | n v l r ihl ihr =>
    simp only [allBST, Bool.and_eq_true] at ha
    simp only [bstMem] at hm
    split_ifs at hm with h1 h2
    · have : x = v := beq_iff_eq.mp h1
      exact this ▸ ha.1.1
    · exact ihl ha.1.2 hm
    · exact ihr ha.2 hm

private inductive WArr
  | l (w : W)
  | b (lo hi : WArr)

private def wGet : ℕ → ℕ → WArr → W
  | _, _, .l w => w
  | 0, _, .b lo _ => wGet 0 0 lo
  | d + 1, i, .b lo hi =>
    if i % 2 == 0 then wGet d (i / 2) lo else wGet d (i / 2) hi

private inductive IdBST
  | e
  | n (w : W) (id : ℕ) (l r : IdBST)

private def idOf (x : W) : IdBST → Option ℕ
  | .e => none
  | .n w id l r =>
    if x == w then some id
    else if x.toNat < w.toNat then idOf x l
    else idOf x r

private def wireArr : WArr :=
  (.b (.b (.b (.b (.b (.b (.b (.l 0xfc0003f0000fc0003f0000fc0003f0000fc0003f0000fc0003f0000fc0003f0000fc0003f0000) (.l 0xfffffc00000fffffc00000fffffffffff0000000000000000000000fffffc00000fffffc0000014028c500a314028c500a314028c500a314028c500a314028c500a314028c500a314028c500a3)) (.b (.l 0xfffffc00000000003fffff000000000000000000000000000000000fffffc0000004008410021040084100210400841002104008410021040084100210400841002104008410021) (.l 0x0))) (.b (.b (.l 0x3fffff00000000000fffffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (.l 0xffffffffffffffffffffff00000000000fffffc00000fffffc0000000000000000000003fffff4380210e0084380210e0084380210e0084380210e0084380210e0084380210e0084380210e008)) (.b (.l 0x3fffff0000000000000000000000fffffc0000000000000000000003fffff000003fffff081f80207e0081f80207e0081f80207e0081f80207e0081f80207e0081f80207e0081f80207e0) (.l 0x0)))) (.b (.b (.b (.l 0x3ffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000) (.l 0xfffffc00000fffffc00000fffffffffffffffffffffffffffffffffffffffffffffffffc00000140f8c503e3140f8c503e3140f8c503e3140f8c503e3140f8c503e3140f8c503e3140f8c503e3)) (.b (.l 0xfffffc00000000003fffffffffffffffffffffffffffffffffffffffffffc00000040f84103e1040f84103e1040f84103e1040f84103e1040f84103e1040f84103e1040f84103e1) (.l 0x0))) (.b (.b (.l 0x3fffff00000000000ffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000) (.l 0x0)) (.b (.l 0xfffffc0000000000000000fffffc000000000000000000000000000fffffc0000000000000000fc020bf0082fc020bf0082fc020bf0082fc020bf0082fc020bf0082fc020bf0082fc020bf0082) (.l 0x0))))) (.b (.b (.b (.b (.l 0x3fffff00000000000000003fffff20a47c8291f20a47c8291f20a47c8291f20a47c8291f20a47c8291f20a47c8291f20a47c8291f) (.l 0xfffffc00000fffffc00000fffffffffff000003ffffffffffffffffffffffffffffffffc0000014028c500a314028c500a314028c500a314028c500a314028c500a314028c500a314028c500a3)) (.b (.l 0xfffffc00000000003fffff000003ffffffffffffffffffffffffffffffffc0000004008410021040084100210400841002104008410021040084100210400841002104008410021) (.l 0x0))) (.b (.b (.l 0x3fffff00000000000fffffc00000fffffc0000000000000000000003fffff41002104008410021040084100210400841002104008410021040084100210400841002104008) (.l 0x0)) (.b (.l 0x3fffff000003ffffffffffffffff000003ffffffffffffffffffffffffffffffffffffff08710021c4008710021c4008710021c4008710021c4008710021c4008710021c4008710021c40) (.l 0x0)))) (.b (.b (.b (.l 0xfffffc00000000003fffff000000000000000000000020af9082be420af9082be420af9082be420af9082be420af9082be420af9082be420af9082be4) (.l 0xffffffffffffffffc000000000000000000000000000000003fffff000000000000000000000023a4108e90423a4108e90423a4108e90423a4108e90423a4108e90423a4108e90423a4108e904)) (.b (.l 0x3fffff0000000000000000000000000003ffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000) (.l 0x0))) (.b (.b (.l 0x3ffffffffffffffff000003fffff00000000000000000000000000000000082784209e1082784209e1082784209e1082784209e1082784209e1082784209e1082784209e10) (.l 0x0)) (.b (.l 0xfffffc0000000000000000fffffc00000000003ffffffffffffffffffffffffffffffffffffff10027c4009f10027c4009f10027c4009f10027c4009f10027c4009f10027c4009f10027c4009f) (.l 0x0)))))) (.b (.b (.b (.b (.b (.l 0x3fffff00007c0001f00007c0001f00007c0001f00007c0001f00007c0001f00007c0001f00007c0001f) (.l 0xfffffc00000fffffc00000fffffffffff0000000000000000000000fffffc00000fffffffffff14028c500a314028c500a314028c500a314028c500a314028c500a314028c500a314028c500a3)) (.b (.l 0xfffffc00000000003fffff000000000000000000000000000000000fffffffffff04008410021040084100210400841002104008410021040084100210400841002104008410021) (.l 0x0))) (.b (.b (.l 0x3fffff00000000000fffffc00000fffffc00000000000000000000000000041002104008410021040084100210400841002104008410021040084100210400841002104008) (.l 0xffffffffffffffffffffff00000000000ffffffffffffffffffffffffffffffffffffffc000004380210e0084380210e0084380210e0084380210e0084380210e0084380210e0084380210e008)) (.b (.l 0x3fffff0000000000000000000000ffffffffffffffffffffffffffffffffffffffffffff081f80207e0081f80207e0081f80207e0081f80207e0081f80207e0081f80207e0081f80207e0) (.l 0x0)))) (.b (.b (.b (.l 0xfffffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (.l 0xffffffffffffffffc0000000000000000000000000000000000000000000000000000003fffff0380000e0000380000e0000380000e0000380000e0000380000e0000380000e0000380000e000)) (.b (.l 0x3fffff00000000000000000000000000000000000000000000000003fffff000003fffff08110020440081100204400811002044008110020440081100204400811002044008110020440) (.l 0x0))) (.b (.b (.l 0x3ffffffffffffffff0000000000000000000000000000000000000000000000700001c0000700001c0000700001c0000700001c0000700001c0000700001c0000700001c00) (.l 0x0)) (.b (.l 0xfffffc0000000000000000fffffc000000000000000000000000000fffffc00000000003fffff10027c4009f10027c4009f10027c4009f10027c4009f10027c4009f10027c4009f10027c4009f) (.l 0x0))))) (.b (.b (.b (.b (.l 0x3fffff0000000000000000000000000003fffff82487e0921f82487e0921f82487e0921f82487e0921f82487e0921f82487e0921f82487e0921f) (.l 0xfffffc00000fffffc00000ffffffffffffffffc0000000000000000fffffc00000fffffc0000014028c500a314028c500a314028c500a314028c500a314028c500a314028c500a314028c500a3)) (.b (.l 0xfffffc00000000003ffffffffffc000000000000000000000000000fffffc0000004008410021040084100210400841002104008410021040084100210400841002104008410021) (.l 0x0))) (.b (.b (.l 0x3fffff00000000000ffffffffffffffffffffffffffffffffffffffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000) (.l 0x0)) (.b (.l 0x3fffff000003fffffffffffffffffffffc0000000000000000000003fffff000003fffff087f8021fe0087f8021fe0087f8021fe0087f8021fe0087f8021fe0087f8021fe0087f8021fe0) (.l 0x0)))) (.b (.b (.b (.l 0xffffffffffffffffffffffffffffffffffffffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000) (.l 0xffffffffffffffffc0000000000000000000003ffffffffffffffffffffffffffffffffc000000380000e0000380000e0000380000e0000380000e0000380000e0000380000e0000380000e000)) (.b (.l 0x3fffff0000000000000000000000fffffc000000000000000000000000000000003fffff00000000000000000000000000000000000000000000000000000000000000000000000000000) (.l 0x0))) (.b (.b (.l 0x3fffffffffffffffffffffc0000000000000000000000000000000000000000700001c0000700001c0000700001c0000700001c0000700001c0000700001c0000700001c00) (.l 0x0)) (.b (.l 0xfffffc0000000000000000fffffc00000fffffc0000000000000000fffffc0000000000000000100f88403e2100f88403e2100f88403e2100f88403e2100f88403e2100f88403e2100f88403e2) (.l 0x0))))))) (.b (.b (.b (.b (.b (.b (.l 0x3fffff00000000000000000000000000000000000000000000000000000000000000000000000000000) (.l 0xfffffc00000fffffc00000fffffffffff0000000000000000000000fffffc00000fffffc00000fc028ff00a3fc028ff00a3fc028ff00a3fc028ff00a3fc028ff00a3fc028ff00a3fc028ff00a3)) (.b (.l 0xfffffc00000000003fffff000000000000000000000000000000000fffffc00000fc0087f0021fc0087f0021fc0087f0021fc0087f0021fc0087f0021fc0087f0021fc0087f0021) (.l 0x0))) (.b (.b (.l 0x3fffff00000000000fffffc000000000000000000000000000000003fffff00000000000000000000000000000000000000000000000000000000000000000000000000000) (.l 0xffffffffffffffffffffff00000000000fffffc00000fffffc0000000000000000000003fffff43807d0e01f43807d0e01f43807d0e01f43807d0e01f43807d0e01f43807d0e01f43807d0e01f)) (.b (.l 0x3fffff0000000000000000000000ffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000) (.l 0x0)))) (.b (.b (.b (.l 0x3ffffffffffffffffffffffffffffffffffffff00007c0001f00007c0001f00007c0001f00007c0001f00007c0001f00007c0001f00007c0001f) (.l 0xffffffffffffffffc0000000000000000000000000000000000000000000000000000000000000380000e0000380000e0000380000e0000380000e0000380000e0000380000e0000380000e000)) (.b (.l 0x3fffff0000000000000000000000000000000000000000000000000000000000003fffff00000000000000000000000000000000000000000000000000000000000000000000000000000) (.l 0x0))) (.b (.b (.l 0x3fffff00000000000ffffffffffffffffffffffffffffffffffffffffffff41007d0401f41007d0401f41007d0401f41007d0401f41007d0401f41007d0401f41007d0401f) (.l 0x0)) (.b (.l 0xfffffc0000000000000000fffffc000000000000000000000000000fffffc00000000003fffff10020840082100208400821002084008210020840082100208400821002084008210020840082) (.l 0x0))))) (.b (.b (.b (.b (.l 0x3fffff00000000000000000000000000000000082484209210824842092108248420921082484209210824842092108248420921082484209210) (.l 0xfffffc00000fffffc00000fffffffffff000003ffffffffffffffffffffffffffffffffffffff1402fc500bf1402fc500bf1402fc500bf1402fc500bf1402fc500bf1402fc500bf1402fc500bf)) (.b (.l 0xfffffc00000000003fffff000003ffffffffffffffffffffffffffffffffffffff0400fc1003f0400fc1003f0400fc1003f0400fc1003f0400fc1003f0400fc1003f0400fc1003f) (.l 0x0))) (.b (.b (.l 0x3fffff00000000000fffffc00000fffffc0000000000000000000003fffff41007d0401f41007d0401f41007d0401f41007d0401f41007d0401f41007d0401f41007d0401f) (.l 0x0)) (.b (.l 0x3fffff000003fffffffffffffffffffffc0000000000000000000003fffff000003fffff08710021c4008710021c4008710021c4008710021c4008710021c4008710021c4008710021c40) (.l 0x0)))) (.b (.b (.b (.l 0xfffffffffff000000000000000000000000000000000824fc2093f0824fc2093f0824fc2093f0824fc2093f0824fc2093f0824fc2093f0824fc2093f0) (.l 0xffffffffffffffffc0000000000000000000003fffff00000000000000000000000000000000083c8420f21083c8420f21083c8420f21083c8420f21083c8420f21083c8420f21083c8420f210)) (.b (.l 0x3fffff0000000000000000000000000003ffffffffffffffffffffffffffffffffffffff08110020440081100204400811002044008110020440081100204400811002044008110020440) (.l 0x0))) (.b (.b (.l 0x3ffffffffffffffff000003ffffffffffffffffffffffffffffffffc0000000700001c0000700001c0000700001c0000700001c0000700001c0000700001c0000700001c00) (.l 0x0)) (.b (.l 0xfffffc0000000000000000fffffc00000fffffc0000000000000000fffffc000000000000000010020840082100208400821002084008210020840082100208400821002084008210020840082) (.l 0x0)))))) (.b (.b (.b (.b (.b (.l 0x3fffff000000000000000000000020a4108290420a4108290420a4108290420a4108290420a4108290420a4108290420a41082904) (.l 0xfffffc00000fffffc00000fffffffffff0000000000000000000000fffffc00000fffffffffff1402fc500bf1402fc500bf1402fc500bf1402fc500bf1402fc500bf1402fc500bf1402fc500bf)) (.b (.l 0xfffffc00000000003fffff000000000000000000000000000000000fffffffffff0400fc1003f0400fc1003f0400fc1003f0400fc1003f0400fc1003f0400fc1003f0400fc1003f) (.l 0x0))) (.b (.b (.l 0x3fffff00000000000fffffc00000fffffc000000000000000000000000000fd0023f4008fd0023f4008fd0023f4008fd0023f4008fd0023f4008fd0023f4008fd0023f4008) (.l 0x0)) (.b (.l 0x3fffff000003ffffffffffffffff0000000000000000000000000003fffff000003fffff08710021c4008710021c4008710021c4008710021c4008710021c4008710021c4008710021c40) (.l 0x0)))) (.b (.b (.b (.l 0xfffffc00000000000000000000000000000000000000000f80003e0000f80003e0000f80003e0000f80003e0000f80003e0000f80003e0000f80003e0) (.l 0xffffffffffffffffc0000000000000000000000000000000000000000000000000000003fffff03807c0e01f03807c0e01f03807c0e01f03807c0e01f03807c0e01f03807c0e01f03807c0e01f)) (.b (.l 0x3fffff00000000000000000000000000000000000000000000000003fffff000003ffffffc1103f0440fc1103f0440fc1103f0440fc1103f0440fc1103f0440fc1103f0440fc1103f0440) (.l 0x0))) (.b (.b (.l 0x3ffffffffffffffff00000000000000003fffff000000000000000000000020f41083d0420f41083d0420f41083d0420f41083d0420f41083d0420f41083d0420f41083d04) (.l 0x0)) (.b (.l 0xfffffc0000000000000000fffffc00000000003ffffffffffffffffffffffffffffffffc0000010020840082100208400821002084008210020840082100208400821002084008210020840082) (.l 0x0))))) (.b (.b (.b (.b (.l 0x3ffffffffffffffffffffffffffffffffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000) (.l 0xfffffc00000fffffc00000ffffffffffffffffc0000000000000000fffffc00000fffffc00000140f8c503e3140f8c503e3140f8c503e3140f8c503e3140f8c503e3140f8c503e3140f8c503e3)) (.b (.l 0xfffffc00000000003ffffffffffc000000000000000000000000000fffffc00000040f84103e1040f84103e1040f84103e1040f84103e1040f84103e1040f84103e1040f84103e1) (.l 0x0))) (.b (.b (.l 0x3fffff00000000000ffffffffffffffffffffffffffffffffffffffc0000041002104008410021040084100210400841002104008410021040084100210400841002104008) (.l 0x0)) (.b (.l 0xfffffc0000000000000000fffffc000000000000000000000000000fffffc000000000000000010020840082100208400821002084008210020840082100208400821002084008210020840082) (.l 0x0)))) (.b (.b (.b (.l 0xffffffffffffffffffffffffffffffffffffffc00000000f80003e0000f80003e0000f80003e0000f80003e0000f80003e0000f80003e0000f80003e0) (.l 0xffffffffffffffffffffff00000000000fffffc00000fffffc0000000000000000000000000004380210e0084380210e0084380210e0084380210e0084380210e0084380210e0084380210e008)) (.b (.l 0x3fffff0000000000000000000000fffffc0000000000000000000003fffff000003fffff08110020440081100204400811002044008110020440081100204400811002044008110020440) (.l 0x0))) (.b (.b (.l 0x3fffffffffffffffffffffc00000000000000000000000000000000000000007f8001fe0007f8001fe0007f8001fe0007f8001fe0007f8001fe0007f8001fe0007f8001fe0) (.l 0x0)) (.b (.l 0xfffffc0000000000000000fffffc00000ffffffffffffffffffffffffffffffffffffffc00000100f88403e2100f88403e2100f88403e2100f88403e2100f88403e2100f88403e2100f88403e2) (.l 0x0))))))))

private def wireW (i : ℕ) : W := wGet 7 i wireArr

private def wireIdTree : IdBST :=
  (.n 0x3fffff0000000000000000000000000000000000000000000000000000000000003fffff00000000000000000000000000000000000000000000000000000000000000000000000000000 41 (.n 0x3fffff00000000000fffffc00000fffffc0000000000000000000003fffff41002104008410021040084100210400841002104008410021040084100210400841002104008 20 (.n 0xfffffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 10 (.n 0x3fffff00000000000000000000000000000000082484209210824842092108248420921082484209210824842092108248420921082484209210 5 (.n 0x3fffff00007c0001f00007c0001f00007c0001f00007c0001f00007c0001f00007c0001f00007c0001f 2 (.n 0x3fffff00000000000000000000000000000000000000000000000000000000000000000000000000000 1 (.n 0xfc0003f0000fc0003f0000fc0003f0000fc0003f0000fc0003f0000fc0003f0000fc0003f0000 0 .e .e) .e) (.n 0x3fffff00000000000000003fffff20a47c8291f20a47c8291f20a47c8291f20a47c8291f20a47c8291f20a47c8291f20a47c8291f 4 (.n 0x3fffff000000000000000000000020a4108290420a4108290420a4108290420a4108290420a4108290420a4108290420a41082904 3 .e .e) .e)) (.n 0x3ffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000 8 (.n 0x3ffffffffffffffffffffffffffffffffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000 7 (.n 0x3fffff0000000000000000000000000003fffff82487e0921f82487e0921f82487e0921f82487e0921f82487e0921f82487e0921f82487e0921f 6 .e .e) .e) (.n 0x3ffffffffffffffffffffffffffffffffffffff00007c0001f00007c0001f00007c0001f00007c0001f00007c0001f00007c0001f00007c0001f 9 .e .e))) (.n 0xffffffffffffffffffffffffffffffffffffffc00000000f80003e0000f80003e0000f80003e0000f80003e0000f80003e0000f80003e0000f80003e0 15 (.n 0xfffffffffff000000000000000000000000000000000824fc2093f0824fc2093f0824fc2093f0824fc2093f0824fc2093f0824fc2093f0824fc2093f0 13 (.n 0xfffffc00000000003fffff000000000000000000000020af9082be420af9082be420af9082be420af9082be420af9082be420af9082be420af9082be4 12 (.n 0xfffffc00000000000000000000000000000000000000000f80003e0000f80003e0000f80003e0000f80003e0000f80003e0000f80003e0000f80003e0 11 .e .e) .e) (.n 0xffffffffffffffffffffffffffffffffffffffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000 14 .e .e)) (.n 0x3fffff00000000000fffffc00000fffffc00000000000000000000000000041002104008410021040084100210400841002104008410021040084100210400841002104008 18 (.n 0x3fffff00000000000fffffc000000000000000000000000000000003fffff00000000000000000000000000000000000000000000000000000000000000000000000000000 17 (.n 0x3fffff00000000000fffffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 16 .e .e) .e) (.n 0x3fffff00000000000fffffc00000fffffc000000000000000000000000000fd0023f4008fd0023f4008fd0023f4008fd0023f4008fd0023f4008fd0023f4008fd0023f4008 19 .e .e)))) (.n 0x3fffffffffffffffffffffc00000000000000000000000000000000000000007f8001fe0007f8001fe0007f8001fe0007f8001fe0007f8001fe0007f8001fe0007f8001fe0 31 (.n 0x3ffffffffffffffff0000000000000000000000000000000000000000000000700001c0000700001c0000700001c0000700001c0000700001c0000700001c0000700001c00 26 (.n 0x3fffff00000000000ffffffffffffffffffffffffffffffffffffffc0000041002104008410021040084100210400841002104008410021040084100210400841002104008 23 (.n 0x3fffff00000000000ffffffffffffffffffffffffffffffffffffffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000 22 (.n 0x3fffff00000000000fffffc00000fffffc0000000000000000000003fffff41007d0401f41007d0401f41007d0401f41007d0401f41007d0401f41007d0401f41007d0401f 21 .e .e) .e) (.n 0x3fffff00000000000ffffffffffffffffffffffffffffffffffffffffffff41007d0401f41007d0401f41007d0401f41007d0401f41007d0401f41007d0401f41007d0401f 25 (.n 0x3fffff00000000000ffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000 24 .e .e) .e)) (.n 0x3ffffffffffffffff000003ffffffffffffffffffffffffffffffffc0000000700001c0000700001c0000700001c0000700001c0000700001c0000700001c0000700001c00 29 (.n 0x3ffffffffffffffff000003fffff00000000000000000000000000000000082784209e1082784209e1082784209e1082784209e1082784209e1082784209e1082784209e10 28 (.n 0x3ffffffffffffffff00000000000000003fffff000000000000000000000020f41083d0420f41083d0420f41083d0420f41083d0420f41083d0420f41083d0420f41083d04 27 .e .e) .e) (.n 0x3fffffffffffffffffffffc0000000000000000000000000000000000000000700001c0000700001c0000700001c0000700001c0000700001c0000700001c0000700001c00 30 .e .e))) (.n 0xfffffc00000000003fffff000003ffffffffffffffffffffffffffffffffc0000004008410021040084100210400841002104008410021040084100210400841002104008410021 36 (.n 0xfffffc00000000003fffff000000000000000000000000000000000fffffffffff04008410021040084100210400841002104008410021040084100210400841002104008410021 34 (.n 0xfffffc00000000003fffff000000000000000000000000000000000fffffc00000fc0087f0021fc0087f0021fc0087f0021fc0087f0021fc0087f0021fc0087f0021fc0087f0021 33 (.n 0xfffffc00000000003fffff000000000000000000000000000000000fffffc0000004008410021040084100210400841002104008410021040084100210400841002104008410021 32 .e .e) .e) (.n 0xfffffc00000000003fffff000000000000000000000000000000000fffffffffff0400fc1003f0400fc1003f0400fc1003f0400fc1003f0400fc1003f0400fc1003f0400fc1003f 35 .e .e)) (.n 0xfffffc00000000003ffffffffffc000000000000000000000000000fffffc00000040f84103e1040f84103e1040f84103e1040f84103e1040f84103e1040f84103e1040f84103e1 39 (.n 0xfffffc00000000003ffffffffffc000000000000000000000000000fffffc0000004008410021040084100210400841002104008410021040084100210400841002104008410021 38 (.n 0xfffffc00000000003fffff000003ffffffffffffffffffffffffffffffffffffff0400fc1003f0400fc1003f0400fc1003f0400fc1003f0400fc1003f0400fc1003f0400fc1003f 37 .e .e) .e) (.n 0xfffffc00000000003fffffffffffffffffffffffffffffffffffffffffffc00000040f84103e1040f84103e1040f84103e1040f84103e1040f84103e1040f84103e1040f84103e1 40 .e .e))))) (.n 0xfffffc0000000000000000fffffc00000fffffc0000000000000000fffffc0000000000000000100f88403e2100f88403e2100f88403e2100f88403e2100f88403e2100f88403e2100f88403e2 62 (.n 0x3fffff000003ffffffffffffffff000003ffffffffffffffffffffffffffffffffffffff08710021c4008710021c4008710021c4008710021c4008710021c4008710021c4008710021c40 52 (.n 0x3fffff0000000000000000000000fffffc0000000000000000000003fffff000003fffff08110020440081100204400811002044008110020440081100204400811002044008110020440 47 (.n 0x3fffff0000000000000000000000000003ffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000 44 (.n 0x3fffff00000000000000000000000000000000000000000000000003fffff000003ffffffc1103f0440fc1103f0440fc1103f0440fc1103f0440fc1103f0440fc1103f0440fc1103f0440 43 (.n 0x3fffff00000000000000000000000000000000000000000000000003fffff000003fffff08110020440081100204400811002044008110020440081100204400811002044008110020440 42 .e .e) .e) (.n 0x3fffff0000000000000000000000fffffc000000000000000000000000000000003fffff00000000000000000000000000000000000000000000000000000000000000000000000000000 46 (.n 0x3fffff0000000000000000000000000003ffffffffffffffffffffffffffffffffffffff08110020440081100204400811002044008110020440081100204400811002044008110020440 45 .e .e) .e)) (.n 0x3fffff0000000000000000000000ffffffffffffffffffffffffffffffffffffffffffff081f80207e0081f80207e0081f80207e0081f80207e0081f80207e0081f80207e0081f80207e0 50 (.n 0x3fffff0000000000000000000000ffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000 49 (.n 0x3fffff0000000000000000000000fffffc0000000000000000000003fffff000003fffff081f80207e0081f80207e0081f80207e0081f80207e0081f80207e0081f80207e0081f80207e0 48 .e .e) .e) (.n 0x3fffff000003ffffffffffffffff0000000000000000000000000003fffff000003fffff08710021c4008710021c4008710021c4008710021c4008710021c4008710021c4008710021c40 51 .e .e))) (.n 0xfffffc0000000000000000fffffc000000000000000000000000000fffffc00000000003fffff10020840082100208400821002084008210020840082100208400821002084008210020840082 57 (.n 0xfffffc0000000000000000fffffc000000000000000000000000000fffffc000000000000000010020840082100208400821002084008210020840082100208400821002084008210020840082 55 (.n 0x3fffff000003fffffffffffffffffffffc0000000000000000000003fffff000003fffff087f8021fe0087f8021fe0087f8021fe0087f8021fe0087f8021fe0087f8021fe0087f8021fe0 54 (.n 0x3fffff000003fffffffffffffffffffffc0000000000000000000003fffff000003fffff08710021c4008710021c4008710021c4008710021c4008710021c4008710021c4008710021c40 53 .e .e) .e) (.n 0xfffffc0000000000000000fffffc000000000000000000000000000fffffc0000000000000000fc020bf0082fc020bf0082fc020bf0082fc020bf0082fc020bf0082fc020bf0082fc020bf0082 56 .e .e)) (.n 0xfffffc0000000000000000fffffc00000000003ffffffffffffffffffffffffffffffffffffff10027c4009f10027c4009f10027c4009f10027c4009f10027c4009f10027c4009f10027c4009f 60 (.n 0xfffffc0000000000000000fffffc00000000003ffffffffffffffffffffffffffffffffc0000010020840082100208400821002084008210020840082100208400821002084008210020840082 59 (.n 0xfffffc0000000000000000fffffc000000000000000000000000000fffffc00000000003fffff10027c4009f10027c4009f10027c4009f10027c4009f10027c4009f10027c4009f10027c4009f 58 .e .e) .e) (.n 0xfffffc0000000000000000fffffc00000fffffc0000000000000000fffffc000000000000000010020840082100208400821002084008210020840082100208400821002084008210020840082 61 .e .e)))) (.n 0xffffffffffffffffc0000000000000000000000000000000000000000000000000000000000000380000e0000380000e0000380000e0000380000e0000380000e0000380000e0000380000e000 73 (.n 0xfffffc00000fffffc00000fffffffffff000003ffffffffffffffffffffffffffffffffc0000014028c500a314028c500a314028c500a314028c500a314028c500a314028c500a314028c500a3 68 (.n 0xfffffc00000fffffc00000fffffffffff0000000000000000000000fffffc00000fffffc00000fc028ff00a3fc028ff00a3fc028ff00a3fc028ff00a3fc028ff00a3fc028ff00a3fc028ff00a3 65 (.n 0xfffffc00000fffffc00000fffffffffff0000000000000000000000fffffc00000fffffc0000014028c500a314028c500a314028c500a314028c500a314028c500a314028c500a314028c500a3 64 (.n 0xfffffc0000000000000000fffffc00000ffffffffffffffffffffffffffffffffffffffc00000100f88403e2100f88403e2100f88403e2100f88403e2100f88403e2100f88403e2100f88403e2 63 .e .e) .e) (.n 0xfffffc00000fffffc00000fffffffffff0000000000000000000000fffffc00000fffffffffff1402fc500bf1402fc500bf1402fc500bf1402fc500bf1402fc500bf1402fc500bf1402fc500bf 67 (.n 0xfffffc00000fffffc00000fffffffffff0000000000000000000000fffffc00000fffffffffff14028c500a314028c500a314028c500a314028c500a314028c500a314028c500a314028c500a3 66 .e .e) .e)) (.n 0xfffffc00000fffffc00000ffffffffffffffffc0000000000000000fffffc00000fffffc00000140f8c503e3140f8c503e3140f8c503e3140f8c503e3140f8c503e3140f8c503e3140f8c503e3 71 (.n 0xfffffc00000fffffc00000ffffffffffffffffc0000000000000000fffffc00000fffffc0000014028c500a314028c500a314028c500a314028c500a314028c500a314028c500a314028c500a3 70 (.n 0xfffffc00000fffffc00000fffffffffff000003ffffffffffffffffffffffffffffffffffffff1402fc500bf1402fc500bf1402fc500bf1402fc500bf1402fc500bf1402fc500bf1402fc500bf 69 .e .e) .e) (.n 0xfffffc00000fffffc00000fffffffffffffffffffffffffffffffffffffffffffffffffc00000140f8c503e3140f8c503e3140f8c503e3140f8c503e3140f8c503e3140f8c503e3140f8c503e3 72 .e .e))) (.n 0xffffffffffffffffc0000000000000000000003ffffffffffffffffffffffffffffffffc000000380000e0000380000e0000380000e0000380000e0000380000e0000380000e0000380000e000 78 (.n 0xffffffffffffffffc000000000000000000000000000000003fffff000000000000000000000023a4108e90423a4108e90423a4108e90423a4108e90423a4108e90423a4108e90423a4108e904 76 (.n 0xffffffffffffffffc0000000000000000000000000000000000000000000000000000003fffff03807c0e01f03807c0e01f03807c0e01f03807c0e01f03807c0e01f03807c0e01f03807c0e01f 75 (.n 0xffffffffffffffffc0000000000000000000000000000000000000000000000000000003fffff0380000e0000380000e0000380000e0000380000e0000380000e0000380000e0000380000e000 74 .e .e) .e) (.n 0xffffffffffffffffc0000000000000000000003fffff00000000000000000000000000000000083c8420f21083c8420f21083c8420f21083c8420f21083c8420f21083c8420f21083c8420f210 77 .e .e)) (.n 0xffffffffffffffffffffff00000000000fffffc00000fffffc0000000000000000000003fffff43807d0e01f43807d0e01f43807d0e01f43807d0e01f43807d0e01f43807d0e01f43807d0e01f 81 (.n 0xffffffffffffffffffffff00000000000fffffc00000fffffc0000000000000000000003fffff4380210e0084380210e0084380210e0084380210e0084380210e0084380210e0084380210e008 80 (.n 0xffffffffffffffffffffff00000000000fffffc00000fffffc0000000000000000000000000004380210e0084380210e0084380210e0084380210e0084380210e0084380210e0084380210e008 79 .e .e) .e) (.n 0xffffffffffffffffffffff00000000000ffffffffffffffffffffffffffffffffffffffc000004380210e0084380210e0084380210e0084380210e0084380210e0084380210e0084380210e008 82 .e .e))))))

private def encode : List ℕ → ℕ
  | [] => 0
  | x :: xs => (x + 1) + 128 * encode xs

private def decode : ℕ → ℕ → List ℕ
  | 0, _ => []
  | fuel + 1, c =>
    if c == 0 then []
    else ((c % 128) - 1) :: decode fuel (c / 128)

private theorem decode_encode : ∀ (fuel : ℕ) (xs : List ℕ),
    xs.length ≤ fuel → (∀ x ∈ xs, x + 1 < 128) → decode fuel (encode xs) = xs := by
  intro fuel
  induction fuel with
  | zero =>
    intro xs hl _
    cases xs with
    | nil => rfl
    | cons => simp at hl
  | succ fuel ih =>
    intro xs hl hb
    cases xs with
    | nil => simp [encode, decode]
    | cons x xs =>
      have hx : x + 1 < 128 := hb x (by simp)
      have hne : (x + 1) + 128 * encode xs ≠ 0 := by omega
      have hmod : ((x + 1) + 128 * encode xs) % 128 = x + 1 := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
      have hdiv : ((x + 1) + 128 * encode xs) / 128 = encode xs := by
        rw [Nat.add_mul_div_left _ _ (by decide : 0 < 128), Nat.div_eq_of_lt hx, Nat.zero_add]
      simp only [encode, decode, beq_iff_eq, hne, ite_false, hmod, Nat.add_sub_cancel, hdiv]
      congr 1
      exact ih xs (by simp at hl; omega) (fun y hy => hb y (by simp [hy]))

private def insertNat (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertNat x ys

private theorem insertNat_length (x : ℕ) (xs : List ℕ) :
    (insertNat x xs).length = xs.length + 1 := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    simp only [insertNat]
    split_ifs <;> simp [ih]

private theorem mem_insertNat (x y : ℕ) (xs : List ℕ) :
    y ∈ insertNat x xs ↔ y = x ∨ y ∈ xs := by
  induction xs with
  | nil => simp [insertNat]
  | cons z zs ih =>
    simp only [insertNat]
    split_ifs with h
    · simp
    · simp only [List.mem_cons, ih]; tauto

private def sortNat : List ℕ → List ℕ
  | [] => []
  | x :: xs => insertNat x (sortNat xs)

private theorem sortNat_length (xs : List ℕ) : (sortNat xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [sortNat, insertNat_length, ih]

private theorem mem_sortNat (y : ℕ) (xs : List ℕ) : y ∈ sortNat xs ↔ y ∈ xs := by
  induction xs with
  | nil => simp [sortNat]
  | cons x xs ih => simp [sortNat, mem_insertNat, ih]

private def strictSorted : List W → Bool
  | [] => true
  | [_] => true
  | x :: y :: rest => decide (x.toNat < y.toNat) && strictSorted (y :: rest)

private theorem strictSorted_lt {x : W} {xs : List W}
    (h : strictSorted (x :: xs) = true) : ∀ y ∈ xs, x.toNat < y.toNat := by
  induction xs generalizing x with
  | nil => intro y hy; simp at hy
  | cons z zs ih =>
    simp only [strictSorted, Bool.and_eq_true, decide_eq_true_eq] at h
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact h.1
    · exact Nat.lt_trans h.1 (ih h.2 y hy)

private theorem strictSorted_nodup {ws : List W} (h : strictSorted ws = true) : ws.Nodup := by
  induction ws with
  | nil => simp
  | cons x xs ih =>
    cases xs with
    | nil => simp
    | cons y ys =>
      have hlt := strictSorted_lt h
      simp only [strictSorted, Bool.and_eq_true] at h
      exact List.nodup_cons.mpr ⟨fun hm => Nat.lt_irrefl _ (hlt x hm), ih h.2⟩

private def inDead (tbl : BST) (w : W) (keptIds : List ℕ) : Bool :=
  match idOf w wireIdTree with
  | none => false
  | some wid =>
    wireW wid == w &&
    decide (wid + 1 < 128) &&
    let nxt := sortNat (wid :: keptIds)
    decide (nxt.length ≤ 11) &&
    bstMem (encode nxt) tbl

private def checkPair (tbl : BST) (rem : ℕ) (aId bId : ℕ) (rIds : List ℕ) : Bool :=
  let a := wireW aId
  let b := wireW bId
  let r := rIds.map wireW
  let base := cuts r
  let sa := sep a
  let sb := sep b
  let lenR := rIds.length
  (ops a b).all fun w =>
    if w == a || w == b || r.elem w then true
    else
      let v := sep w ||| base
      (!(decide (lenR ≤ rem) && v == allP) || inDead tbl w rIds) &&
      (!(decide (lenR + 1 ≤ rem) && (v ||| sa) == allP) || inDead tbl w (aId :: rIds)) &&
      (!(decide (lenR + 1 ≤ rem) && (v ||| sb) == allP) || inDead tbl w (bId :: rIds)) &&
      (!(decide (lenR + 2 ≤ rem) && (v ||| sa ||| sb) == allP) || inDead tbl w (aId :: bId :: rIds))

private def checkState (tbl : BST) (rem : ℕ) (code : ℕ) : Bool :=
  let ids := decode 11 code
  let ws := ids.map wireW
  strictSorted ws &&
  !(ws == [goal]) &&
  ids.all (fun i => decide (i + 1 < 128)) &&
  (pairs ids).all (fun (aId, bId, rIds) => checkPair tbl rem aId bId rIds)

private def dead_0 : BST :=
  .e
private def dead_1 : BST :=
  .e
private def dead_2 : BST :=
  .e
private def dead_3 : BST :=
  (.n 0xa10591b (.n 0x9511a17 (.n 0x9505a19 .e .e) .e) (.n 0xa12169b .e .e))
private def dead_4 : BST :=
  (.n 0x507eb509b (.n 0x4a88d8988 (.n 0x4a82d0d10 (.n 0x4a82ccd9a (.n 0x4a76d1097 (.n 0x4a70d1217 (.n 0x4a70d1099 .e .e) .e) (.n 0x4a82c4f1a .e .e)) (.n 0x4a82d0b0f (.n 0x4a82d0908 .e .e) (.n 0x4a82d0b83 .e .e))) (.n 0x4a88d0888 (.n 0x4a82d8b08 (.n 0x4a82d4d0c .e .e) (.n 0x4a88acd97 .e .e)) (.n 0x4a88d0c10 (.n 0x4a88d098f .e .e) (.n 0x4a88d4c0c .e .e)))) (.n 0x4f82d4b0c (.n 0x4a90b4d93 (.n 0x4a8ad4b0c (.n 0x4a8ac4f16 .e .e) (.n 0x4a8cd498c .e .e)) (.n 0x4f82ccd96 (.n 0x4f82c4f16 .e .e) (.n 0x4f82d0b10 .e .e))) (.n 0x4f8ad0b0c (.n 0x4f88d498c (.n 0x4f88d0990 .e .e) (.n 0x4f8ac4d96 .e .e)) (.n 0x5070b541b (.n 0x4f8cd098c .e .e) (.n 0x5070c909b .e .e))))) (.n 0x5090acf0a (.n 0x5082d460a (.n 0x5082ccd8a (.n 0x5082c4d89 (.n 0x5082bcd88 (.n 0x5082b4d8c .e .e) .e) (.n 0x5082c4f0a .e .e)) (.n 0x5082d0783 (.n 0x5082d0609 .e .e) (.n 0x5082d080a .e .e))) (.n 0x508ad4603 (.n 0x5086d0608 (.n 0x5082d8403 .e .e) (.n 0x508ac4f03 .e .e)) (.n 0x5090a8d88 (.n 0x508ed0403 .e .e) (.n 0x5090acd89 .e .e)))) (.n 0x5382ccd83 (.n 0x5182c4d88 (.n 0x509111a08 (.n 0x5090b8d8a .e .e) (.n 0x5092acf03 .e .e)) (.n 0x5190acd88 (.n 0x5182d0608 .e .e) (.n 0x5382c4f03 .e .e))) (.n 0x538ad0603 (.n 0x5382d4603 (.n 0x5382d0803 .e .e) (.n 0x538ac4d83 .e .e)) (.n 0x5390b8d83 (.n 0x5390acf03 .e .e) (.n 0x5392acd83 .e .e))))))
private def dead_5_c0 : BST :=
  (.n 0x253d5ca0d93 (.n 0x253b56a0f18 (.n 0x25386890888 (.n 0x25386684d9a (.n 0x25386284f1a (.n 0x25385aa0d93 (.n 0x25385690d97 .e .e) .e) (.n 0x25386294f16 .e .e)) (.n 0x25386884b83 (.n 0x25386884b0f (.n 0x25386884908 .e .e) .e) (.n 0x25386884d10 .e .e))) (.n 0x25386a94b0c (.n 0x25386a84d0c (.n 0x25386890c10 (.n 0x2538689098f .e .e) .e) (.n 0x25386a90c0c .e .e)) (.n 0x25386c90988 (.n 0x25386c84b08 (.n 0x25386a9898c .e .e) .e) (.n 0x253b5684d97 .e .e)))) (.n 0x253b6a9498c (.n 0x253b688498f (.n 0x253b5ca0d98 (.n 0x253b56a4f13 (.n 0x253b56a4d98 .e .e) .e) (.n 0x253b6884888 .e .e)) (.n 0x253b689c988 (.n 0x253b6894c0c (.n 0x253b6884c10 .e .e) .e) (.n 0x253b6a84c0c .e .e))) (.n 0x253c6894b0c (.n 0x253c6294d96 (.n 0x253c6284f16 (.n 0x253b6c84988 .e .e) .e) (.n 0x253c6890c0c .e .e)) (.n 0x253c6a9098c (.n 0x253c6a84b0c .e .e) (.n 0x253d56a0f13 .e .e))))) (.n 0x2541626c989 (.n 0x2541566cb0f (.n 0x253f5a84d93 (.n 0x253f5690f18 (.n 0x253e6890988 (.n 0x253d6a8498c .e .e) .e) (.n 0x253f5698f13 .e .e)) (.n 0x25405690d98 (.n 0x253f5c98d93 (.n 0x253f5c90d98 .e .e) .e) (.n 0x25405690f13 .e .e))) (.n 0x2541567cb08 (.n 0x25415678b10 (.n 0x2541566cd10 (.n 0x2541566cb83 .e .e) .e) (.n 0x25415678d0c .e .e)) (.n 0x25415c6cd0c (.n 0x25415a6c98c .e .e) (.n 0x2541606cb08 .e .e)))) (.n 0x2541684c609 (.n 0x25416278c03 (.n 0x2541627898a (.n 0x2541626cd08 (.n 0x2541626ca88 .e .e) .e) (.n 0x25416278b08 .e .e)) (.n 0x2541666cc03 (.n 0x2541666cb08 (.n 0x2541666c98a .e .e) .e) (.n 0x25416844403 .e .e))) (.n 0x25416858808 (.n 0x25416854608 (.n 0x2541684c80a (.n 0x2541684c783 .e .e) .e) (.n 0x25416858588 .e .e)) (.n 0x25416868608 (.n 0x25416860803 .e .e) (.n 0x25416880b08 .e .e))))))
private def dead_5_c1 : BST :=
  (.n 0x25456a4c603 (.n 0x2544684c608 (.n 0x2544566c98f (.n 0x25416e6cb08 (.n 0x25416a60603 (.n 0x25416a58608 (.n 0x25416a4c60a .e .e) .e) (.n 0x25416c4c403 .e .e)) (.n 0x2543684c608 (.n 0x2542626cb08 (.n 0x25416ed0b08 .e .e) .e) (.n 0x2544566c888 .e .e))) (.n 0x25445c6cc0c (.n 0x25445678c0c (.n 0x25445678990 (.n 0x2544566cc10 .e .e) .e) (.n 0x2544567c988 .e .e)) (.n 0x2544626cb08 (.n 0x2544606c988 .e .e) (.n 0x2544684c588 .e .e)))) (.n 0x25446ed0988 (.n 0x25446860608 (.n 0x2544684c808 (.n 0x2544684c708 (.n 0x2544684c688 .e .e) .e) (.n 0x25446858608 .e .e)) (.n 0x254468c4988 (.n 0x254468a0988 (.n 0x25446880988 .e .e) .e) (.n 0x25446a4c608 .e .e))) (.n 0x2545626cc03 (.n 0x25455c6cb0c (.n 0x25455678b0c (.n 0x25447ed0988 .e .e) .e) (.n 0x2545626cb08 .e .e)) (.n 0x25456858608 (.n 0x25456278983 .e .e) (.n 0x25456860603 .e .e))))) (.n 0x27b86284f16 (.n 0x25485c6c98a (.n 0x2548546c988 (.n 0x2546684c608 (.n 0x25465c6c98c (.n 0x2546567898c .e .e) .e) (.n 0x2547684c403 .e .e)) (.n 0x2548567898a (.n 0x2548566ca88 (.n 0x2548566c989 .e .e) .e) (.n 0x25485678c03 .e .e))) (.n 0x25495678983 (.n 0x254888d0988 (.n 0x2548626cb08 (.n 0x25485c6cc03 .e .e) .e) (.n 0x2549566cc03 .e .e)) (.n 0x25c1684c608 (.n 0x25c1626c988 .e .e) (.n 0x25c8566c988 .e .e)))) (.n 0x27bb56a4d93 (.n 0x27b86894b0c (.n 0x27b86884b10 (.n 0x27b86684d96 (.n 0x27b86294d96 .e .e) .e) (.n 0x27b86890990 .e .e)) (.n 0x27b86a9098c (.n 0x27b86a84b0c (.n 0x27b8689898c .e .e) .e) (.n 0x27bb56a0f13 .e .e))) (.n 0x27bc6284d96 (.n 0x27bb689498c (.n 0x27bb6884990 (.n 0x27bb5ca0d93 .e .e) .e) (.n 0x27bb6a8498c .e .e)) (.n 0x27bc689098c (.n 0x27bc6884b0c .e .e) (.n 0x27bd56a0d93 .e .e))))))
private def dead_5_c2 : BST :=
  (.n 0x28386884609 (.n 0x27c5566cb0c (.n 0x27c16278983 (.n 0x27c1566cb10 (.n 0x27bf5c90d93 (.n 0x27bf5698d93 (.n 0x27bf5690f13 .e .e) .e) (.n 0x27c05690d93 .e .e)) (.n 0x27c1626c98a (.n 0x27c15c6cb0c (.n 0x27c15678b0c .e .e) .e) (.n 0x27c1626cb08 .e .e))) (.n 0x27c16a4c603 (.n 0x27c1684c803 (.n 0x27c1684c60a (.n 0x27c1666c983 .e .e) .e) (.n 0x27c16858608 .e .e)) (.n 0x27c45c6c98c (.n 0x27c4567898c (.n 0x27c4566c990 .e .e) .e) (.n 0x27c4684c608 .e .e)))) (.n 0x283856a0f0a (.n 0x27c85678983 (.n 0x27c6566c98c (.n 0x27c5684c603 (.n 0x27c5626c983 .e .e) .e) (.n 0x27c8566c98a .e .e)) (.n 0x283854a0d88 (.n 0x27c9566c983 (.n 0x27c85c6c983 .e .e) .e) (.n 0x283856a0d89 .e .e))) (.n 0x28386284d89 (.n 0x28385ca0d8a (.n 0x28385a84d8c (.n 0x283856a4f03 .e .e) .e) (.n 0x28385e84d88 .e .e)) (.n 0x28386294f03 (.n 0x28386284f0a .e .e) (.n 0x28386684d8a .e .e))))) (.n 0x283f5684d89 (.n 0x283a6884608 (.n 0x283868a1208 (.n 0x2838688c608 (.n 0x2838688480a (.n 0x28386884783 .e .e) .e) (.n 0x2838689c403 .e .e)) (.n 0x28386c84403 (.n 0x28386a94603 (.n 0x28386a8460a .e .e) .e) (.n 0x283a56a0d88 .e .e))) (.n 0x283c6894603 (.n 0x283c6284f03 (.n 0x283c5ca0d83 (.n 0x283c56a0f03 .e .e) .e) (.n 0x283c6294d83 .e .e)) (.n 0x283e6884403 (.n 0x283c6a84603 .e .e) (.n 0x283f5484d88 .e .e)))) (.n 0x2841566c783 (.n 0x283f5c94d83 (.n 0x283f5694f03 (.n 0x283f568cd88 (.n 0x283f5684f0a .e .e) .e) (.n 0x283f5c84d8a .e .e)) (.n 0x2841546c608 (.n 0x28405684f03 (.n 0x283f76d1088 .e .e) .e) (.n 0x2841566c609 .e .e))) (.n 0x28415c6c60a (.n 0x28415678803 (.n 0x2841567860a (.n 0x2841566c80a .e .e) .e) (.n 0x2841567c403 .e .e)) (.n 0x2841626c402 (.n 0x2841606c403 .e .e) (.n 0x2841626c508 .e .e))))))
private def dead_5_c3 : BST :=
  (.n 0x2849566c403 (.n 0x28455678603 (.n 0x284168a0403 (.n 0x28416830508 (.n 0x2841682c403 (.n 0x2841666c403 (.n 0x28416278403 .e .e) .e) (.n 0x28416830402 .e .e)) (.n 0x28416880403 (.n 0x28416858608 (.n 0x28416840403 .e .e) .e) (.n 0x28416890608 .e .e))) (.n 0x284176d0608 (.n 0x28416e6c403 (.n 0x28416a30403 (.n 0x284168c4403 .e .e) .e) (.n 0x28416ed0403 .e .e)) (.n 0x2843566c608 (.n 0x28417ed0403 .e .e) (.n 0x284482d0608 .e .e)))) (.n 0x2848566cb08 (.n 0x2848566c402 (.n 0x28456830403 (.n 0x2845626c403 (.n 0x28455c6c603 .e .e) .e) (.n 0x2847566c403 .e .e)) (.n 0x2848566c407 (.n 0x2848566c405 (.n 0x2848566c403 .e .e) .e) (.n 0x2848566c508 .e .e))) (.n 0x2848686c403 (.n 0x28485c6c403 (.n 0x28485690d88 (.n 0x28485678403 .e .e) .e) (.n 0x2848626c403 .e .e)) (.n 0x284882d0403 (.n 0x284876acd88 .e .e) (.n 0x284888acd88 .e .e))))) (.n 0x29b86294d83 (.n 0x294a82c4d88 (.n 0x28b856a0d88 (.n 0x284c82d0608 (.n 0x284c82c4d88 (.n 0x284a88d0608 .e .e) .e) (.n 0x284c90acd88 .e .e)) (.n 0x28bf5684d88 (.n 0x28b86884608 (.n 0x28b86284d88 .e .e) .e) (.n 0x28c1566c608 .e .e))) (.n 0x29b856a0f03 (.n 0x295082d0608 (.n 0x295082c4d88 (.n 0x294a82d0608 .e .e) .e) (.n 0x295090acd88 .e .e)) (.n 0x29b85ca0d83 (.n 0x29b856a4d83 .e .e) (.n 0x29b86284f03 .e .e)))) (.n 0x29bf5c84d83 (.n 0x29bc56a0d83 (.n 0x29b86894603 (.n 0x29b86884803 (.n 0x29b86684d83 .e .e) .e) (.n 0x29b86a84603 .e .e)) (.n 0x29bf5684f03 (.n 0x29bc6884603 (.n 0x29bc6284d83 .e .e) .e) (.n 0x29bf5694d83 .e .e))) (.n 0x29c1626c403 (.n 0x29c15678603 (.n 0x29c1566c803 (.n 0x29c05684d83 .e .e) .e) (.n 0x29c15c6c603 .e .e)) (.n 0x29c5566c603 (.n 0x29c16830403 .e .e) (.n 0x29c8566c403 .e .e))))))
private def dead_5 : BST :=
  (.n 0x27bd688498c (.n 0x254168c4b08 dead_5_c0 dead_5_c1) (.n 0x2841626cb08 dead_5_c2 dead_5_c3))
private def dead_6_c0 : BST :=
  (.n 0x129c2e4a6cb0c (.n 0x129c2b486cc10 (.n 0x129c2b426cb0f (.n 0x2841626c403 (.n 0x25416858608 (.n 0x2541626cb08 .e .e) (.n 0x2544684c608 .e .e)) (.n 0x2848566c403 (.n 0x28416830403 .e .e) (.n 0x129c2a506c988 .e .e))) (.n 0x129c2b4278d0c (.n 0x129c2b426cd10 (.n 0x129c2b426cb83 .e .e) (.n 0x129c2b4278b10 .e .e)) (.n 0x129c2b486c888 (.n 0x129c2b427cb08 .e .e) (.n 0x129c2b486c98f .e .e)))) (.n 0x129c2b507898a (.n 0x129c2b4a78b0c (.n 0x129c2b4878c0c (.n 0x129c2b4878990 .e .e) (.n 0x129c2b487c988 .e .e)) (.n 0x129c2b506c989 (.n 0x129c2b4c7898c .e .e) (.n 0x129c2b506ca88 .e .e))) (.n 0x129c2d426c98c (.n 0x129c2b526cc03 (.n 0x129c2b5078c03 .e .e) (.n 0x129c2b5278983 .e .e)) (.n 0x129c2e486cc0c (.n 0x129c2e426cd0c .e .e) .e)))) (.n 0x129c314a6cc03 (.n 0x129c31426cd08 (.n 0x129c30426cb08 (.n 0x129c2e506c98a (.n 0x129c2e4c6c98c .e .e) (.n 0x129c2e506cc03 .e .e)) (.n 0x129c31426c989 (.n 0x129c30486c988 .e .e) (.n 0x129c31426ca88 .e .e))) (.n 0x129c31446cb08 (.n 0x129c314278b08 (.n 0x129c31427898a .e .e) (.n 0x129c314278c03 .e .e)) (.n 0x129c314a6cb08 (.n 0x129c31486cb08 .e .e) .e))) (.n 0x129c34424c783 (.n 0x129c33426cb08 (.n 0x129c31506cb08 (.n 0x129c314a78983 .e .e) (.n 0x129c33426c98a .e .e)) (.n 0x129c344244403 (.n 0x129c33426cc03 .e .e) (.n 0x129c34424c609 .e .e))) (.n 0x129c344258808 (.n 0x129c344254608 (.n 0x129c34424c80a .e .e) (.n 0x129c344258588 .e .e)) (.n 0x129c344268608 (.n 0x129c344260803 .e .e) .e)))))
private def dead_6_c1 : BST :=
  (.n 0x129dab4278990 (.n 0x129c35424c60a (.n 0x129c344880988 (.n 0x129c34484c708 (.n 0x129c34484c588 (.n 0x129c34464c608 .e .e) (.n 0x129c34484c688 .e .e)) (.n 0x129c344858608 (.n 0x129c34484c808 .e .e) (.n 0x129c344860608 .e .e))) (.n 0x129c344e4c403 (.n 0x129c344a60603 (.n 0x129c344a58608 .e .e) (.n 0x129c344c4c608 .e .e)) (.n 0x129c346284b08 (.n 0x129c345090988 .e .e) (.n 0x129c346290988 .e .e)))) (.n 0x129c376890988 (.n 0x129c354a4c603 (.n 0x129c354260603 (.n 0x129c354258608 .e .e) (.n 0x129c35484c608 .e .e)) (.n 0x129c37426cb08 (.n 0x129c36424c403 .e .e) (.n 0x129c376884b08 .e .e))) (.n 0x129dab426c888 (.n 0x129d2b506c988 (.n 0x129cb1426cb08 .e .e) (.n 0x129d34424c608 .e .e)) (.n 0x129dab426cc10 (.n 0x129dab426c98f .e .e) .e)))) (.n 0x129db4424c588 (.n 0x129dab526c988 (.n 0x129dab4a7898c (.n 0x129dab427c988 (.n 0x129dab4278c0c .e .e) (.n 0x129dab4a6cc0c .e .e)) (.n 0x129dab506cc08 (.n 0x129dab4e6c988 .e .e) (.n 0x129dab5078988 .e .e))) (.n 0x129db0426c988 (.n 0x129dae4a6c98c (.n 0x129dae426cc0c .e .e) (.n 0x129dae506c988 .e .e)) (.n 0x129db1486c988 (.n 0x129db1426cb08 .e .e) .e))) (.n 0x129db44a4c608 (.n 0x129db44258608 (.n 0x129db4424c708 (.n 0x129db4424c688 .e .e) (.n 0x129db4424c808 .e .e)) (.n 0x129db44280988 (.n 0x129db44260608 .e .e) (.n 0x129db4484c608 .e .e))) (.n 0x129db5424c608 (.n 0x129db45084988 (.n 0x129db4506c988 .e .e) (.n 0x129db46284988 .e .e)) (.n 0x129e2b4278b0c (.n 0x129db76884988 .e .e) .e)))))
private def dead_6_c2 : BST :=
  (.n 0x129fab4a6cc03 (.n 0x129e35424c603 (.n 0x129e31426cb08 (.n 0x129e2b5078983 (.n 0x129e2b4a6cb0c (.n 0x129e2b487898c .e .e) (.n 0x129e2b506cc03 .e .e)) (.n 0x129e2e486c98c (.n 0x129e2e426cb0c .e .e) (.n 0x129e2e506c983 .e .e))) (.n 0x129e344258608 (.n 0x129e314278983 (.n 0x129e31426cc03 .e .e) (.n 0x129e314a6c983 .e .e)) (.n 0x129e34484c608 (.n 0x129e344260603 .e .e) (.n 0x129e344a4c603 .e .e)))) (.n 0x129fab426c989 (.n 0x129eb4424c608 (.n 0x129eab506c988 (.n 0x129eab427898c .e .e) (.n 0x129eae426c98c .e .e)) (.n 0x129f34424c403 (.n 0x129f2b486c988 .e .e) (.n 0x129faa426c988 .e .e))) (.n 0x129fab466c988 (.n 0x129fab427898a (.n 0x129fab426ca88 .e .e) (.n 0x129fab4278c03 .e .e)) (.n 0x129fab4878988 (.n 0x129fab486cc08 .e .e) .e)))) (.n 0x12a0aa364c608 (.n 0x129fb1426cb08 (.n 0x129fae426c98a (.n 0x129fab4c6c988 (.n 0x129fab4a78983 .e .e) (.n 0x129fab506cb08 .e .e)) (.n 0x129fae486c988 (.n 0x129fae426cc03 .e .e) (.n 0x129fae4a6c983 .e .e))) (.n 0x12a02b426cc03 (.n 0x129fb86890988 (.n 0x129fb4486c988 .e .e) (.n 0x129fbb6884988 .e .e)) (.n 0x12a02b486c988 (.n 0x12a02b4278983 .e .e) .e))) (.n 0x12a0ab3660803 (.n 0x12a0ab364c80a (.n 0x12a0ab364c609 (.n 0x12a0ab3644403 .e .e) (.n 0x12a0ab364c783 .e .e)) (.n 0x12a0ab3658588 (.n 0x12a0ab3654608 .e .e) (.n 0x12a0ab3658808 .e .e))) (.n 0x12a0ab3c58608 (.n 0x12a0ab3c4c60a (.n 0x12a0ab3668608 .e .e) (.n 0x12a0ab3c4c803 .e .e)) (.n 0x12a0ab3e4c403 (.n 0x12a0ab3c60603 .e .e) .e)))))
private def dead_6_c3 : BST :=
  (.n 0x12a0b43030403 (.n 0x12a0b13c4c403 (.n 0x12a0b13658403 (.n 0x12a0b0364c403 (.n 0x12a0ae3658608 (.n 0x12a0ae364c60a .e .e) (.n 0x12a0ae3660603 .e .e)) (.n 0x12a0b1364c508 (.n 0x12a0b1364c402 .e .e) (.n 0x12a0b13658401 .e .e))) (.n 0x12a0b13658988 (.n 0x12a0b13658406 (.n 0x12a0b13658404 .e .e) (.n 0x12a0b13658608 .e .e)) (.n 0x12a0b1384c403 (.n 0x12a0b13660403 .e .e) (.n 0x12a0b13a4c403 .e .e)))) (.n 0x12a0b42638403 (.n 0x12a0b4262c403 (.n 0x12a0b1566cb08 (.n 0x12a0b1426cb08 .e .e) (.n 0x12a0b3364c403 .e .e)) (.n 0x12a0b42630508 (.n 0x12a0b42630402 .e .e) (.n 0x12a0b42634403 .e .e))) (.n 0x12a0b42c30404 (.n 0x12a0b42c30401 (.n 0x12a0b42640403 .e .e) (.n 0x12a0b42c30403 .e .e)) (.n 0x12a0b42c4c608 (.n 0x12a0b42c30406 .e .e) .e)))) (.n 0x12a12b3658608 (.n 0x12a0b52630403 (.n 0x12a0b4484c608 (.n 0x12a0b4404c403 (.n 0x12a0b43658608 .e .e) (.n 0x12a0b44258608 .e .e)) (.n 0x12a0b45658608 (.n 0x12a0b4504c403 .e .e) (.n 0x12a0b4624c403 .e .e))) (.n 0x12a0b86858608 (.n 0x12a0b7684c403 (.n 0x12a0b7364c403 .e .e) (.n 0x12a0b8626cb08 .e .e)) (.n 0x12a0bf684c403 (.n 0x12a0bb684c608 .e .e) .e))) (.n 0x12a22b3650608 (.n 0x12a22b364c608 (.n 0x12a1ab364c608 (.n 0x12a131364c403 .e .e) (.n 0x12a22b364c588 .e .e)) (.n 0x12a22b364c708 (.n 0x12a22b364c688 .e .e) (.n 0x12a22b364c808 .e .e))) (.n 0x12a22b406c988 (.n 0x12a22b3660608 (.n 0x12a22b3658608 .e .e) (.n 0x12a22b3c4c608 .e .e)) (.n 0x12a22e364c608 (.n 0x12a22b506c988 .e .e) .e)))))
private def dead_6_c4 : BST :=
  (.n 0x12a42b486c988 (.n 0x12a2ab3c4c603 (.n 0x12a234484c608 (.n 0x12a2342630404 (.n 0x12a2342630401 (.n 0x12a231566c988 .e .e) (.n 0x12a2342630403 .e .e)) (.n 0x12a234364c608 (.n 0x12a2342630406 .e .e) (.n 0x12a234424c608 .e .e))) (.n 0x12a23f566c988 (.n 0x12a238684c608 (.n 0x12a234564c608 .e .e) (.n 0x12a23b684c608 .e .e)) (.n 0x12a2ab3658608 (.n 0x12a241684c608 .e .e) (.n 0x12a2ab3660603 .e .e)))) (.n 0x12a42b364c405 (.n 0x12a32b364c608 (.n 0x12a2b1364c403 (.n 0x12a2ae364c603 .e .e) (.n 0x12a2b42630403 .e .e)) (.n 0x12a42b364c402 (.n 0x12a3ab364c403 .e .e) (.n 0x12a42b364c403 .e .e))) (.n 0x12a42b3658988 (.n 0x12a42b364c508 (.n 0x12a42b364c407 .e .e) (.n 0x12a42b3658608 .e .e)) (.n 0x12a42b3c4c403 (.n 0x12a42b3660403 .e .e) .e)))) (.n 0x132541684c608 (.n 0x12a4ab364c403 (.n 0x12a434364c403 (.n 0x12a42e364c403 (.n 0x12a42c364c403 .e .e) (.n 0x12a431364c403 .e .e)) (.n 0x12a441684c403 (.n 0x12a43b566c988 .e .e) (.n 0x12a444566c988 .e .e))) (.n 0x12dfab426c988 (.n 0x12dc31426c988 (.n 0x12dc2b506c988 .e .e) (.n 0x12dc34424c608 .e .e)) (.n 0x132541626c988 (.n 0x12e0ab364c608 .e .e) .e))) (.n 0x13dc2b4a6cb0c (.n 0x13dc2b426cb10 (.n 0x1360ab3658608 (.n 0x132548566c988 .e .e) (.n 0x13a0ab3658608 .e .e)) (.n 0x13dc2b486c990 (.n 0x13dc2b4278b0c .e .e) (.n 0x13dc2b487898c .e .e))) (.n 0x13dc2b526c983 (.n 0x13dc2b506c98a (.n 0x13dc2b4c6c98c .e .e) (.n 0x13dc2b5078983 .e .e)) (.n 0x13dc2e486c98c (.n 0x13dc2e426cb0c .e .e) .e)))))
private def dead_6_c5 : BST :=
  (.n 0x13e0ab364c803 (.n 0x13ddae426c98c (.n 0x13dc344258608 (.n 0x13dc314a6c983 (.n 0x13dc31426cb08 (.n 0x13dc31426c98a .e .e) (.n 0x13dc314278983 .e .e)) (.n 0x13dc34424c60a (.n 0x13dc33426c983 .e .e) (.n 0x13dc34424c803 .e .e))) (.n 0x13ddab426c990 (.n 0x13dc344a4c603 (.n 0x13dc34484c608 .e .e) (.n 0x13dc35424c603 .e .e)) (.n 0x13ddab4a6c98c (.n 0x13ddab427898c .e .e) (.n 0x13ddab506c988 .e .e)))) (.n 0x13dfab426c98a (.n 0x13de2b506c983 (.n 0x13de2b426cb0c (.n 0x13ddb4424c608 .e .e) (.n 0x13de2b486c98c .e .e)) (.n 0x13de34424c603 (.n 0x13de31426c983 .e .e) (.n 0x13deab426c98c .e .e))) (.n 0x13dfae426c983 (.n 0x13dfab486c988 (.n 0x13dfab4278983 .e .e) (.n 0x13dfab4a6c983 .e .e)) (.n 0x13e0ab364c60a (.n 0x13e02b426c983 .e .e) .e)))) (.n 0x141c2b427c403 (.n 0x13e42b364c403 (.n 0x13e0b1364c403 (.n 0x13e0ab3c4c603 (.n 0x13e0ab3658608 .e .e) (.n 0x13e0ae364c603 .e .e)) (.n 0x13e22b364c608 (.n 0x13e0b42630403 .e .e) (.n 0x13e2ab364c603 .e .e))) (.n 0x141c2b426c80a (.n 0x141c2b426c609 (.n 0x141c2a426c608 .e .e) (.n 0x141c2b426c783 .e .e)) (.n 0x141c2b4278803 (.n 0x141c2b427860a .e .e) .e))) (.n 0x141c2b506cb08 (.n 0x141c2b506c402 (.n 0x141c2b4a78603 (.n 0x141c2b466c608 .e .e) (.n 0x141c2b4e6c403 .e .e)) (.n 0x141c2b506c407 (.n 0x141c2b506c405 .e .e) (.n 0x141c2b506c508 .e .e))) (.n 0x141c2e426c60a (.n 0x141c2b5090d88 (.n 0x141c2b5078403 .e .e) (.n 0x141c2b526c403 .e .e)) (.n 0x141c2e506c403 (.n 0x141c2e4a6c603 .e .e) .e)))))
private def dead_6_c6 : BST :=
  (.n 0x1420b13620303 (.n 0x141f2b426c403 (.n 0x141c34506c403 (.n 0x141c34422c403 (.n 0x141c314278403 (.n 0x141c31426c508 (.n 0x141c31426c402 .e .e) (.n 0x141c31426cb08 .e .e)) (.n 0x141c31506c403 (.n 0x141c314a6c403 .e .e) (.n 0x141c33426c403 .e .e))) (.n 0x141c344258608 (.n 0x141c344230508 (.n 0x141c344230402 .e .e) (.n 0x141c344240403 .e .e)) (.n 0x141c344884608 (.n 0x141c344280403 .e .e) (.n 0x141c344a30403 .e .e)))) (.n 0x141db86884608 (.n 0x141c37426c403 (.n 0x141c346284403 (.n 0x141c345084403 .e .e) (.n 0x141c354230403 .e .e)) (.n 0x141d2b426c608 (.n 0x141c376884403 .e .e) (.n 0x141db856a0d88 .e .e))) (.n 0x141e2e426c603 (.n 0x141e2b4a6c603 (.n 0x141e2b4278603 .e .e) (.n 0x141e2b506c403 .e .e)) (.n 0x141e344230403 (.n 0x141e31426c403 .e .e) .e)))) (.n 0x14202b426c403 (.n 0x141fab4a6c403 (.n 0x141fab426c508 (.n 0x141fab426c405 (.n 0x141fab426c402 .e .e) (.n 0x141fab426c407 .e .e)) (.n 0x141fab4278403 (.n 0x141fab426cb08 .e .e) (.n 0x141fab4884d88 .e .e))) (.n 0x141fb4426c403 (.n 0x141fae426c403 (.n 0x141fab506c403 .e .e) (.n 0x141fb1426c403 .e .e)) (.n 0x141fbb5684d88 (.n 0x141fb86884403 .e .e) .e))) (.n 0x1420ab3c30403 (.n 0x1420ab3630407 (.n 0x1420ab3630402 (.n 0x1420ab362c403 .e .e) (.n 0x1420ab3630405 .e .e)) (.n 0x1420ab3640403 (.n 0x1420ab3630508 .e .e) (.n 0x1420ab3658608 .e .e))) (.n 0x1420ae3630403 (.n 0x1420ab486c608 (.n 0x1420ab406c403 .e .e) (.n 0x1420ab506c403 .e .e)) (.n 0x1420b13620203 (.n 0x1420b13620181 .e .e) .e))))) (.n 0x14253b6884608 (.n 0x1420bf566c403 (.n 0x1420b42630403 (.n 0x1420b1566c403 (.n 0x1420b1364c403 (.n 0x1420b13630403 .e .e) (.n 0x1420b1426c403 .e .e)) (.n 0x1420b41820203 (.n 0x1420b41820181 .e .e) (.n 0x1420b41820303 .e .e))) (.n 0x1420b8626c403 (.n 0x1420b44230403 (.n 0x1420b43630403 .e .e) (.n 0x1420b45630403 .e .e)) (.n 0x1420bb566c608 (.n 0x1420b86830403 .e .e) .e))) (.n 0x14242b426c403 (.n 0x14242b3620203 (.n 0x1422ab3630403 (.n 0x142241566c608 .e .e) (.n 0x14242b3620181 .e .e)) (.n 0x14242b3630403 (.n 0x14242b3620303 .e .e) (.n 0x14242b364c403 .e .e))) (.n 0x142441566c403 (.n 0x142438566c403 (.n 0x14242b506c403 .e .e) (.n 0x14243f566c403 .e .e)) (.n 0x14253b56a0d88 (.n 0x1425386890608 .e .e) .e)))) (.n 0x14a83856a0d88 (.n 0x1426386884608 (.n 0x142544566c608 (.n 0x142541626c403 (.n 0x14253f5690d88 .e .e) (.n 0x1425416830403 .e .e)) (.n 0x14263856a0d88 (.n 0x142548566c403 .e .e) (.n 0x1426386284d88 .e .e))) (.n 0x14a5386284d88 (.n 0x142641566c608 (.n 0x14263f5684d88 .e .e) (.n 0x145c2b426c608 .e .e)) (.n 0x14a541566c608 (.n 0x14a5386884608 .e .e) .e))) (.n 0x14dc2b506c403 (.n 0x14a841566c608 (.n 0x14a8386884608 (.n 0x14a8386284d88 .e .e) (.n 0x14a83f5684d88 .e .e)) (.n 0x14dc2b4278603 (.n 0x14dc2b426c803 .e .e) (.n 0x14dc2b4a6c603 .e .e))) (.n 0x14de2b426c603 (.n 0x14dc31426c403 (.n 0x14dc2e426c603 .e .e) (.n 0x14dc344230403 .e .e)) (.n 0x14e0ab3630403 (.n 0x14dfab426c403 .e .e) .e))))))
private def dead_6 : BST :=
  (.n 0x12a231364c403 (.n 0x129e2b486cc0c (.n 0x129c344280b08 dead_6_c0 dead_6_c1) (.n 0x12a0ab406cb08 dead_6_c2 dead_6_c3)) (.n 0x141c30426c403 (.n 0x13dc2e506c983 dead_6_c4 dead_6_c5) dead_6_c6))
private def dead_7_c0 : BST :=
  (.n 0x94e15a43660608 (.n 0x94e15a1364c80a (.n 0x12a42b364c403 (.n 0x129fab486c988 (.n 0x129c34484c608 (.n 0x129c344258608 (.n 0x129c31426cb08 .e .e) .e) (.n 0x129db4424c608 (.n 0x129dab506c988 .e .e) .e)) (.n 0x12a0b42630403 (.n 0x12a0b1364c403 (.n 0x12a0ab3658608 .e .e) .e) (.n 0x12a22b364c608 .e .e))) (.n 0x1420ab3630403 (.n 0x141c344230403 (.n 0x141c31426c403 (.n 0x141c2b506c403 .e .e) .e) (.n 0x141fab426c403 .e .e)) (.n 0x94e15a1364c609 (.n 0x94e15a13644403 (.n 0x94e1521364c608 .e .e) .e) (.n 0x94e15a1364c783 .e .e)))) (.n 0x94e15a13e4c403 (.n 0x94e15a13668608 (.n 0x94e15a13658808 (.n 0x94e15a13658588 (.n 0x94e15a13654608 .e .e) .e) (.n 0x94e15a13660803 .e .e)) (.n 0x94e15a13c58608 (.n 0x94e15a13c4c803 (.n 0x94e15a13c4c60a .e .e) .e) (.n 0x94e15a13c60603 .e .e))) (.n 0x94e15a4364c688 (.n 0x94e15a3364c608 (.n 0x94e15a23658608 (.n 0x94e15a1406cb08 .e .e) .e) (.n 0x94e15a4364c588 .e .e)) (.n 0x94e15a43650608 (.n 0x94e15a4364c808 (.n 0x94e15a4364c708 .e .e) .e) (.n 0x94e15a43658608 .e .e))))) (.n 0x94e17213660603 (.n 0x94e15a8364c508 (.n 0x94e15a6364c608 (.n 0x94e15a53658608 (.n 0x94e15a4406c988 (.n 0x94e15a43c4c608 .e .e) .e) (.n 0x94e15a53c4c603 (.n 0x94e15a53660603 .e .e) .e)) (.n 0x94e15a8364c405 (.n 0x94e15a8364c402 (.n 0x94e15a7364c403 .e .e) .e) (.n 0x94e15a8364c407 .e .e))) (.n 0x94e15a8486c988 (.n 0x94e15a83660403 (.n 0x94e15a83658988 (.n 0x94e15a83658608 .e .e) .e) (.n 0x94e15a83c4c403 .e .e)) (.n 0x94e1721364c60a (.n 0x94e1628364c403 (.n 0x94e15a9364c403 .e .e) .e) (.n 0x94e17213658608 .e .e)))) (.n 0x94e18a13658406 (.n 0x94e18a1364c402 (.n 0x94e1728364c403 (.n 0x94e1725364c603 (.n 0x94e1724364c608 .e .e) .e) (.n 0x94e1821364c403 .e .e)) (.n 0x94e18a13658403 (.n 0x94e18a13658401 (.n 0x94e18a1364c508 .e .e) .e) (.n 0x94e18a13658404 .e .e))) (.n 0x94e18a13a4c403 (.n 0x94e18a13660403 (.n 0x94e18a13658988 (.n 0x94e18a13658608 .e .e) .e) (.n 0x94e18a1384c403 .e .e)) (.n 0x94e18a4364c403 (.n 0x94e18a2364c403 (.n 0x94e18a13c4c403 .e .e) .e) (.n 0x94e18a5364c403 .e .e))))))
private def dead_7_c1 : BST :=
  (.n 0x94ed5a1364c808 (.n 0x94e1a242630406 (.n 0x94e1a212c30403 (.n 0x94e1a212630508 (.n 0x94e19a1364c403 (.n 0x94e18ab486c988 (.n 0x94e18ab426cb08 .e .e) .e) (.n 0x94e1a212630402 (.n 0x94e1a21262c403 .e .e) .e)) (.n 0x94e1a212640403 (.n 0x94e1a212638403 (.n 0x94e1a212634403 .e .e) .e) (.n 0x94e1a212c30401 .e .e))) (.n 0x94e1a213658608 (.n 0x94e1a212c4c608 (.n 0x94e1a212c30406 (.n 0x94e1a212c30404 .e .e) .e) (.n 0x94e1a213030403 .e .e)) (.n 0x94e1a242630403 (.n 0x94e1a242630401 (.n 0x94e1a21404c403 .e .e) .e) (.n 0x94e1a242630404 .e .e)))) (.n 0x94e1ba1364c403 (.n 0x94e1a28424c403 (.n 0x94e1a252630403 (.n 0x94e1a24424c608 (.n 0x94e1a24364c608 .e .e) .e) (.n 0x94e1a28364c403 .e .e)) (.n 0x94e1a31424c403 (.n 0x94e1a2b484c608 (.n 0x94e1a2b4258608 .e .e) .e) (.n 0x94e1aa12630403 .e .e))) (.n 0x94e58a1364c403 (.n 0x94e55a4364c608 (.n 0x94e55a13658608 (.n 0x94e1bb4424c403 .e .e) .e) (.n 0x94e55a8364c403 .e .e)) (.n 0x94ed5a1364c688 (.n 0x94ed5a1364c588 (.n 0x94e95a1364c608 .e .e) .e) (.n 0x94ed5a1364c708 .e .e))))) (.n 0x94eda212630404 (.n 0x94ed5a8364c403 (.n 0x94ed5a1406c988 (.n 0x94ed5a13660608 (.n 0x94ed5a13658608 (.n 0x94ed5a13650608 .e .e) .e) (.n 0x94ed5a13c4c608 .e .e)) (.n 0x94ed5a5364c608 (.n 0x94ed5a4364c608 (.n 0x94ed5a2364c608 .e .e) .e) (.n 0x94ed5a8364c401 .e .e))) (.n 0x94ed721364c608 (.n 0x94ed5a8364c608 (.n 0x94ed5a8364c406 (.n 0x94ed5a8364c404 .e .e) .e) (.n 0x94ed5a8426c988 .e .e)) (.n 0x94eda212630401 (.n 0x94ed8ab426c988 (.n 0x94ed8a1364c403 .e .e) .e) (.n 0x94eda212630403 .e .e)))) (.n 0x94f15a5364c603 (.n 0x94edc34424c608 (.n 0x94eda2b424c608 (.n 0x94eda21364c608 (.n 0x94eda212630406 .e .e) .e) (.n 0x94edc2b506c988 .e .e)) (.n 0x94f15a13c4c603 (.n 0x94f15a13660603 (.n 0x94f15a13658608 .e .e) .e) (.n 0x94f15a4364c608 .e .e))) (.n 0x94f55a1364c608 (.n 0x94f18a1364c403 (.n 0x94f1721364c603 (.n 0x94f15a8364c403 .e .e) .e) (.n 0x94f1a212630403 .e .e)) (.n 0x94fd5a1364c405 (.n 0x94fd5a1364c402 (.n 0x94f95a1364c403 .e .e) .e) (.n 0x94fd5a1364c407 .e .e))))))
private def dead_7_c2 : BST :=
  (.n 0x95055a13658608 (.n 0x95015a1364c403 (.n 0x94fd5a4426c988 (.n 0x94fd5a4364c401 (.n 0x94fd5a13660403 (.n 0x94fd5a13658988 (.n 0x94fd5a13658608 .e .e) .e) (.n 0x94fd5a2364c403 (.n 0x94fd5a13c4c403 .e .e) .e)) (.n 0x94fd5a4364c406 (.n 0x94fd5a4364c404 (.n 0x94fd5a4364c403 .e .e) .e) (.n 0x94fd5a4364c608 .e .e))) (.n 0x94fd8a1364c403 (.n 0x94fd621364c403 (.n 0x94fd5a8364c403 (.n 0x94fd5a5364c403 .e .e) .e) (.n 0x94fd721364c403 .e .e)) (.n 0x94fdc34424c403 (.n 0x94fdc2b486c988 (.n 0x94fda21364c403 .e .e) .e) (.n 0x94fddab426c988 .e .e)))) (.n 0x950559b2c30401 (.n 0x950559b2630508 (.n 0x950559b2630405 (.n 0x950559b2630402 (.n 0x950559b262c403 .e .e) .e) (.n 0x950559b2630407 .e .e)) (.n 0x950559b2640403 (.n 0x950559b2638403 (.n 0x950559b2634403 .e .e) .e) (.n 0x950559b2830403 .e .e))) (.n 0x950559b3030403 (.n 0x950559b2c30406 (.n 0x950559b2c30404 (.n 0x950559b2c30403 .e .e) .e) (.n 0x950559b2c4c608 .e .e)) (.n 0x950559e2630403 (.n 0x950559d2630403 (.n 0x950559c2630403 .e .e) .e) (.n 0x95055a0364c403 .e .e))))) (.n 0x9505dab364c608 (.n 0x95058ab364c403 (.n 0x950589b2620181 (.n 0x950561b2630403 (.n 0x95055a8364c403 (.n 0x95055a4364c608 .e .e) .e) (.n 0x950571b2630403 .e .e)) (.n 0x950589b2630403 (.n 0x950589b2620303 (.n 0x950589b2620203 .e .e) .e) (.n 0x95058a1364c403 .e .e))) (.n 0x9505a212630403 (.n 0x9505a131820303 (.n 0x9505a131820203 (.n 0x9505a131820181 .e .e) .e) (.n 0x9505a1b2630403 .e .e)) (.n 0x9505c31364c403 (.n 0x9505c2b3658608 (.n 0x9505a2b2630403 .e .e) .e) (.n 0x9505c342630403 .e .e)))) (.n 0x9511dab364c608 (.n 0x951159b2630404 (.n 0x951159b2630401 (.n 0x950959b2630403 (.n 0x9505fab364c403 .e .e) .e) (.n 0x951159b2630403 .e .e)) (.n 0x95115a4364c608 (.n 0x95115a1364c608 (.n 0x951159b2630406 .e .e) .e) (.n 0x9511c2b364c608 .e .e))) (.n 0x952159b2620303 (.n 0x952159b2620181 (.n 0x951559b2630403 (.n 0x95120ab364c608 .e .e) .e) (.n 0x952159b2620203 .e .e)) (.n 0x95215a8364c403 (.n 0x95215a1364c403 (.n 0x952159b2630403 .e .e) .e) (.n 0x9521c2b364c403 .e .e))))))
private def dead_7_c3 : BST :=
  (.n 0xa0e15a8364c403 (.n 0x9ee1a212630403 (.n 0x9d0559b2630403 (.n 0x9929fab426c988 (.n 0x9929c2b506c988 (.n 0x96e15a1364c608 (.n 0x95220ab364c403 .e .e) .e) (.n 0x9929c34424c608 (.n 0x9929c31426c988 .e .e) .e)) (.n 0x9b0559b2630403 (.n 0x9ae15a13658608 (.n 0x992a0ab364c608 .e .e) .e) (.n 0x9ce15a13658608 .e .e))) (.n 0x9ee15a4364c608 (.n 0x9ee15a13658608 (.n 0x9ee15a1364c803 (.n 0x9ee15a1364c60a .e .e) .e) (.n 0x9ee15a13c4c603 .e .e)) (.n 0x9ee1721364c603 (.n 0x9ee15a8364c403 (.n 0x9ee15a5364c603 .e .e) .e) (.n 0x9ee18a1364c403 .e .e)))) (.n 0xa0e15a13640403 (.n 0xa0e15a1362c403 (.n 0x9efd5a1364c403 (.n 0x9ef15a1364c603 (.n 0x9eed5a1364c608 .e .e) .e) (.n 0x9f0559b2630403 .e .e)) (.n 0xa0e15a13630407 (.n 0xa0e15a13630405 (.n 0xa0e15a13630402 .e .e) .e) (.n 0xa0e15a13630508 .e .e))) (.n 0xa0e15a53630403 (.n 0xa0e15a1406c403 (.n 0xa0e15a13c30403 (.n 0xa0e15a13658608 .e .e) .e) (.n 0xa0e15a4426c608 .e .e)) (.n 0xa0e15a83620303 (.n 0xa0e15a83620203 (.n 0xa0e15a83620181 .e .e) .e) (.n 0xa0e15a83630403 .e .e))))) (.n 0xa0fd5a13630403 (.n 0xa0e1a211820203 (.n 0xa0e18a13620303 (.n 0xa0e18a13620181 (.n 0xa0e17213630403 (.n 0xa0e15a8426c403 .e .e) .e) (.n 0xa0e18a13620203 .e .e)) (.n 0xa0e18ab426c403 (.n 0xa0e18a1364c403 (.n 0xa0e18a13630403 .e .e) .e) (.n 0xa0e1a211820181 .e .e))) (.n 0xa0edc2b426c608 (.n 0xa0e1a213630403 (.n 0xa0e1a212630403 (.n 0xa0e1a211820303 .e .e) .e) (.n 0xa0e1a2b4230403 .e .e)) (.n 0xa0fd5a13620203 (.n 0xa0fd5a13620181 (.n 0xa0f15a13630403 .e .e) .e) (.n 0xa0fd5a13620303 .e .e)))) (.n 0xa129c2b506c403 (.n 0xa10559b1820303 (.n 0xa10559b1820181 (.n 0xa0fdc2b426c403 (.n 0xa0fd5a1364c403 .e .e) .e) (.n 0xa10559b1820203 .e .e)) (.n 0xa105c2b3630403 (.n 0xa1055a13630403 (.n 0xa10559b2630403 .e .e) .e) (.n 0xa129c2b486c608 .e .e))) (.n 0xa12a0ab3630403 (.n 0xa129dab426c608 (.n 0xa129c344230403 (.n 0xa129c31426c403 .e .e) .e) (.n 0xa129fab426c403 .e .e)) (.n 0xa541c2b426c608 (.n 0xa529c2b426c608 (.n 0xa131c2b426c608 .e .e) .e) (.n 0xa6e15a13630403 .e .e))))))
private def dead_7 : BST :=
  (.n 0x94fd5a1364c508 (.n 0x94e18a8364c403 dead_7_c0 dead_7_c1) (.n 0x9521fab364c403 dead_7_c2 dead_7_c3))
private def dead_8 : BST :=
  (.n 0x4a70ad421364c403 (.n 0x4a70ad09b2c30403 (.n 0x4a70ad09b262c403 (.n 0x94e1a212630403 (.n 0x94e15a8364c403 (.n 0x94e15a4364c608 (.n 0x94e15a13658608 .e .e) .e) (.n 0x94e18a1364c403 .e .e)) (.n 0x950559b2630403 (.n 0x94fd5a1364c403 (.n 0x94ed5a1364c608 .e .e) .e) (.n 0xa0e15a13630403 .e .e))) (.n 0x4a70ad09b2634403 (.n 0x4a70ad09b2630407 (.n 0x4a70ad09b2630405 (.n 0x4a70ad09b2630402 .e .e) .e) (.n 0x4a70ad09b2630508 .e .e)) (.n 0x4a70ad09b2830403 (.n 0x4a70ad09b2640403 (.n 0x4a70ad09b2638403 .e .e) .e) (.n 0x4a70ad09b2c30401 .e .e)))) (.n 0x4a70ad21b2630401 (.n 0x4a70ad09c2630403 (.n 0x4a70ad09b2c4c608 (.n 0x4a70ad09b2c30406 (.n 0x4a70ad09b2c30404 .e .e) .e) (.n 0x4a70ad09b3030403 .e .e)) (.n 0x4a70ad0a0364c403 (.n 0x4a70ad09e2630403 (.n 0x4a70ad09d2630403 .e .e) .e) (.n 0x4a70ad11b2630403 .e .e))) (.n 0x4a70ad29b2630403 (.n 0x4a70ad21b2630406 (.n 0x4a70ad21b2630404 (.n 0x4a70ad21b2630403 .e .e) .e) (.n 0x4a70ad221364c608 .e .e)) (.n 0x4a70ad41b2620303 (.n 0x4a70ad41b2620203 (.n 0x4a70ad41b2620181 .e .e) .e) (.n 0x4a70ad41b2630403 .e .e))))) (.n 0x4a7ead09b2620181 (.n 0x4a70d10931820303 (.n 0x4a70c509b2620303 (.n 0x4a70c509b2620181 (.n 0x4a70b909b2630403 (.n 0x4a70b109b2630403 .e .e) .e) (.n 0x4a70c509b2620203 .e .e)) (.n 0x4a70d10931820181 (.n 0x4a70c55a1364c403 (.n 0x4a70c509b2630403 .e .e) .e) (.n 0x4a70d10931820203 .e .e))) (.n 0x4a76ad09b2630403 (.n 0x4a72ad09b2630403 (.n 0x4a70d15a12630403 (.n 0x4a70d109b2630403 .e .e) .e) (.n 0x4a76ad09b2630401 .e .e)) (.n 0x4a76e15a1364c608 (.n 0x4a76ad09b2630406 (.n 0x4a76ad09b2630404 .e .e) .e) (.n 0x4a78ad09b2630403 .e .e)))) (.n 0x4c94e15a1364c608 (.n 0x4a82acd931820181 (.n 0x4a7ead09b2630403 (.n 0x4a7ead09b2620303 (.n 0x4a7ead09b2620203 .e .e) .e) (.n 0x4a7ee15a1364c403 .e .e)) (.n 0x4a82ad09b2630403 (.n 0x4a82acd931820303 (.n 0x4a82acd931820203 .e .e) .e) (.n 0x4a82e159b2630403 .e .e))) (.n 0x5070ad09b1820203 (.n 0x4f70ad09b2630403 (.n 0x4e70ad09b2630403 (.n 0x4d70ad09b2630403 .e .e) .e) (.n 0x5070ad09b1820181 .e .e)) (.n 0x5070ad09b2630403 (.n 0x5070ad09b1820303 .e .e) (.n 0x5094e15a13630403 .e .e))))))
private def dead_9 : BST :=
  (.n 0x25385684d931820203 (.n 0x25385684d931820181 (.n 0x4a70ad09b2630403 .e .e) .e) (.n 0x25385684d931820303 .e .e))

private def dead : ℕ → BST
  | 0 => dead_0
  | 1 => dead_1
  | 2 => dead_2
  | 3 => dead_3
  | 4 => dead_4
  | 5 => dead_5
  | 6 => dead_6
  | 7 => dead_7
  | 8 => dead_8
  | 9 => dead_9
  | _ => .e

private theorem hvalid_0 : allBST (checkState dead_0 0) dead_1 = true := rfl
private theorem hvalid_1 : allBST (checkState dead_1 1) dead_2 = true := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_2 : allBST (checkState dead_2 2) dead_3 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_3 : allBST (checkState dead_3 3) dead_4 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_4_c0 : allBST (checkState dead_4 4) dead_5_c0 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_4_c1 : allBST (checkState dead_4 4) dead_5_c1 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_4_c2 : allBST (checkState dead_4 4) dead_5_c2 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_4_c3 : allBST (checkState dead_4 4) dead_5_c3 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_4 : allBST (checkState dead_4 4) dead_5 = true := by
  simp only [dead_5, allBST, hvalid_4_c0, hvalid_4_c1, hvalid_4_c2, hvalid_4_c3, Bool.and_true]
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_5_c0 : allBST (checkState dead_5 5) dead_6_c0 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_5_c1 : allBST (checkState dead_5 5) dead_6_c1 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_5_c2 : allBST (checkState dead_5 5) dead_6_c2 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_5_c3 : allBST (checkState dead_5 5) dead_6_c3 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_5_c4 : allBST (checkState dead_5 5) dead_6_c4 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_5_c5 : allBST (checkState dead_5 5) dead_6_c5 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_5_c6 : allBST (checkState dead_5 5) dead_6_c6 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_5 : allBST (checkState dead_5 5) dead_6 = true := by
  simp only [dead_6, allBST, hvalid_5_c0, hvalid_5_c1, hvalid_5_c2, hvalid_5_c3, hvalid_5_c4, hvalid_5_c5, hvalid_5_c6, Bool.and_true]
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_6_c0 : allBST (checkState dead_6 6) dead_7_c0 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_6_c1 : allBST (checkState dead_6 6) dead_7_c1 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_6_c2 : allBST (checkState dead_6 6) dead_7_c2 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_6_c3 : allBST (checkState dead_6 6) dead_7_c3 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_6 : allBST (checkState dead_6 6) dead_7 = true := by
  simp only [dead_7, allBST, hvalid_6_c0, hvalid_6_c1, hvalid_6_c2, hvalid_6_c3, Bool.and_true]
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_7 : allBST (checkState dead_7 7) dead_8 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_8 : allBST (checkState dead_8 8) dead_9 = true := by
  decide +kernel

private theorem hvalid_all (r : ℕ) (hr : r < 9) :
    allBST (checkState (dead r) r) (dead (r + 1)) = true := by
  match r with
  | 0 => exact hvalid_0
  | 1 => exact hvalid_1
  | 2 => exact hvalid_2
  | 3 => exact hvalid_3
  | 4 => exact hvalid_4
  | 5 => exact hvalid_5
  | 6 => exact hvalid_6
  | 7 => exact hvalid_7
  | 8 => exact hvalid_8
  | n + 9 => omega

private def DeadCode (r : ℕ) (S : Finset W) : Prop :=
  ∃ code : ℕ, bstMem code (dead r) = true ∧ ((decode 11 code).map wireW).toFinset = S

private theorem inDead_sound {r : ℕ} {w : W} {keptIds : List ℕ}
    (hb : ∀ i ∈ keptIds, i + 1 < 128)
    (h : inDead (dead r) w keptIds = true) :
    DeadCode r (insert w (keptIds.map wireW).toFinset) := by
  unfold inDead at h
  cases hid : idOf w wireIdTree with
  | none => simp [hid] at h
  | some wid =>
    simp only [hid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    rcases h with ⟨⟨hw, hwid⟩, hlen, hmem⟩
    refine ⟨encode (sortNat (wid :: keptIds)), hmem, ?_⟩
    have hball : ∀ i ∈ sortNat (wid :: keptIds), i + 1 < 128 := by
      intro i hi
      rw [mem_sortNat] at hi
      rcases List.mem_cons.mp hi with rfl | hi
      · exact hwid
      · exact hb i hi
    rw [decode_encode 11 _ hlen hball]
    ext u
    simp only [List.mem_toFinset, List.mem_map, Finset.mem_insert]
    constructor
    · rintro ⟨i, hi, rfl⟩
      rw [mem_sortNat] at hi
      rcases List.mem_cons.mp hi with rfl | hi
      · exact Or.inl hw
      · exact Or.inr ⟨i, hi, rfl⟩
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact ⟨wid, (mem_sortNat _ _).mpr (by simp), hw⟩
      · exact ⟨i, (mem_sortNat _ _).mpr (List.mem_cons_of_mem _ hi), rfl⟩

private theorem checkPair_sound {r aId bId : ℕ} {rIds keptIds : List ℕ} {z : W}
    (hcp : checkPair (dead r) r aId bId rIds = true)
    (hb : ∀ i ∈ aId :: bId :: rIds, i + 1 < 128)
    (hz : z ∈ basicOps (wireW aId) (wireW bId))
    (hnot : z ≠ wireW aId ∧ z ≠ wireW bId ∧ z ∉ rIds.map wireW)
    (hk : keptIds ∈ keepChoices aId bId rIds)
    (hlen : keptIds.length ≤ r)
    (hcut : cuts (z :: keptIds.map wireW) = allP) :
    DeadCode r (insert z (keptIds.map wireW).toFinset) := by
  unfold checkPair at hcp
  have hze := List.all_eq_true.mp hcp z (List.mem_toFinset.mp hz)
  have hcond : (z == wireW aId || z == wireW bId || (rIds.map wireW).elem z) = false := by
    simp [hnot.1, hnot.2.1, hnot.2.2]
  simp only [hcond, Bool.false_eq_true, ite_false, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne] at hze
  have hbk : ∀ i ∈ keptIds, i + 1 < 128 := by
    simp only [keepChoices, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl
    · exact fun i hi => hb i (by simp [hi])
    · exact fun i hi => hb i (by rcases List.mem_cons.mp hi with rfl | hi <;> simp [hi])
    · exact fun i hi => hb i (by rcases List.mem_cons.mp hi with rfl | hi <;> simp [hi])
    · exact hb
  simp only [keepChoices, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · simp only [cuts, List.foldr_cons] at hcut
    apply inDead_sound hbk
    rcases hze.1.1.1 with (h1 | h2) | h3
    · exact False.elim (h1 hlen)
    · exact False.elim (h2 hcut)
    · exact h3
  · simp only [List.map_cons, cuts, List.foldr_cons] at hcut
    simp only [List.length_cons] at hlen
    have hcut' : (sep z ||| cuts (rIds.map wireW)) ||| sep (wireW aId) = allP := by
      rw [← hcut]; unfold cuts; ac_rfl
    apply inDead_sound hbk
    rcases hze.1.1.2 with (h1 | h2) | h3
    · exact False.elim (h1 hlen)
    · exact False.elim (h2 hcut')
    · exact h3
  · simp only [List.map_cons, cuts, List.foldr_cons] at hcut
    simp only [List.length_cons] at hlen
    have hcut' : (sep z ||| cuts (rIds.map wireW)) ||| sep (wireW bId) = allP := by
      rw [← hcut]; unfold cuts; ac_rfl
    apply inDead_sound hbk
    rcases hze.1.2 with (h1 | h2) | h3
    · exact False.elim (h1 hlen)
    · exact False.elim (h2 hcut')
    · exact h3
  · simp only [List.map_cons, cuts, List.foldr_cons] at hcut
    simp only [List.length_cons] at hlen
    have hcut' : ((sep z ||| cuts (rIds.map wireW)) ||| sep (wireW aId)) ||| sep (wireW bId) = allP := by
      rw [← hcut]; unfold cuts; ac_rfl
    apply inDead_sound hbk
    rcases hze.2 with (h1 | h2) | h3
    · exact False.elim (h1 hlen)
    · exact False.elim (h2 hcut')
    · exact h3

private theorem dead_sound : ∀ r ≤ 9, ∀ S : Finset W, DeadCode r S → ¬ live basicOps goal r S := by
  intro r
  induction r with
  | zero =>
    intro _ S ⟨code, hmem, _⟩ _
    simp [dead, dead_0, bstMem] at hmem
  | succ r ih =>
    intro hr S ⟨code, hmem, hS⟩ hl
    have hchk := allBST_mem (hvalid_all r (by omega)) hmem
    unfold checkState at hchk
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at hchk
    rcases hchk with ⟨⟨⟨hsort, hnegoal⟩, hallB⟩, hpairs⟩
    set ids := decode 11 code
    have hndW : (ids.map wireW).Nodup := strictSorted_nodup hsort
    have hallB' : ∀ i ∈ ids, i + 1 < 128 := fun i hi =>
      decide_eq_true_eq.mp (List.all_eq_true.mp hallB i hi)
    rcases first_live hl with hdone | ⟨a, ha, b, hb, hab, z, hz, hout, needed, hs, tail⟩
    · exact hnegoal (singleton_list hndW (hS.trans hdone))
    · have ha' : a ∈ ids.map wireW := List.mem_toFinset.mp (hS ▸ ha)
      have hb' : b ∈ ids.map wireW := List.mem_toFinset.mp (hS ▸ hb)
      obtain ⟨aId, haId, rfl⟩ := List.mem_map.mp ha'
      obtain ⟨bId, hbId, rfl⟩ := List.mem_map.mp hb'
      have habId : aId ≠ bId := fun e => hab (e ▸ rfl)
      obtain ⟨rIds, hm, hp⟩ := pick_two haId hbId habId
      have go {xId yId : ℕ} (perm : ids.Perm (xId :: yId :: rIds))
          (hset : (ids.map wireW).toFinset = insert (wireW xId) (insert (wireW yId) needed))
          (hop : z ∈ basicOps (wireW xId) (wireW yId))
          (hpair : (xId, yId, rIds) ∈ pairs ids) : False := by
        obtain ⟨keptIds, hk, hnk, hfin⟩ := recover_kept_map perm hndW hset
        have hznew : z ∉ keptIds.map wireW := by
          intro hu
          apply hout
          rw [← hS, hset]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hfin ▸ (List.mem_toFinset.mpr hu)))
        have hndZ : (z :: keptIds.map wireW).Nodup := List.nodup_cons.mpr ⟨hznew, hnk⟩
        have hl' : live basicOps goal r (z :: keptIds.map wireW).toFinset := by
          simpa [hfin] using tail
        have hc := live_card hl'
        rw [List.toFinset_card_of_nodup hndZ, List.length_cons, List.length_map] at hc
        have hnot : z ≠ wireW xId ∧ z ≠ wireW yId ∧ z ∉ rIds.map wireW := by
          have hzout : z ∉ ids.map wireW := fun hu => hout (hS ▸ List.mem_toFinset.mpr hu)
          have hpW := (perm.map wireW).mem_iff (a := z)
          simp only [List.map_cons, List.mem_cons] at hpW
          exact ⟨fun e => hzout (hpW.mpr (.inl e)),
                 fun e => hzout (hpW.mpr (.inr (.inl e))),
                 fun hu => hzout (hpW.mpr (.inr (.inr hu)))⟩
        have hbx : ∀ i ∈ xId :: yId :: rIds, i + 1 < 128 := fun i hi =>
          hallB' i (perm.mem_iff.mpr hi)
        have hcp := List.all_eq_true.mp hpairs (xId, yId, rIds) hpair
        have hdc := checkPair_sound hcp hbx hop hnot hk (by omega) (cuts_full hl')
        exact ih (by omega) _ hdc (hfin ▸ tail)
      rcases hm with direct | swap
      · exact go hp (hS.trans hs) hz direct
      · exact go (hp.trans (.swap _ _ _)) (by rw [hS, hs, Finset.insert_comm])
          (ops_swap (wireW aId) (wireW bId) ▸ hz) swap

private def A : Fin 6 → Fin 6 → Bool :=
  fun (u : Fin 6) (v : Fin 6) => (123015106 : ℕ).testBit (6 * u.val + v.val)

private def posL : List (Fin 6 × Fin 6) := [(0, 1), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (2, 4), (3, 0), (3, 2), (3, 4), (4, 0), (4, 1), (4, 2)]

private def negL : List (Fin 6 × Fin 6) := [(0, 0), (0, 2), (0, 3), (0, 4), (0, 5), (2, 0), (2, 1), (2, 2), (2, 3), (2, 5), (3, 1), (3, 3), (3, 5), (4, 3), (4, 4), (4, 5), (5, 0), (5, 1), (5, 2), (5, 3), (5, 4), (5, 5)]

private def samp (i : Fin 616) : Fin 6 × Fin 6 :=
  if i.val < 308 then negL.getD (i.val % 22) (0, 0)
  else posL.getD ((i.val - 308) / 22) (0, 0)

private def rawInputs : List W := [0x3fffff00007c0001f00007c0001f00007c0001f00007c0001f00007c0001f00007c0001f00007c0001f, 0x3ffffffffffffffffffffffffffffffffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0xfffffc00000000000000000000000000000000000000000f80003e0000f80003e0000f80003e0000f80003e0000f80003e0000f80003e0000f80003e0, 0x3ffffffffffffffff0000000000000000000000000000000000000000000000700001c0000700001c0000700001c0000700001c0000700001c0000700001c0000700001c00, 0xffffffffffffffffc0000000000000000000000000000000000000000000000000000000000000380000e0000380000e0000380000e0000380000e0000380000e0000380000e0000380000e000, 0xfc0003f0000fc0003f0000fc0003f0000fc0003f0000fc0003f0000fc0003f0000fc0003f0000, 0xfffffc00000000003fffff000000000000000000000000000000000fffffc0000004008410021040084100210400841002104008410021040084100210400841002104008410021, 0x3fffff00000000000000000000000000000000000000000000000003fffff000003fffff08110020440081100204400811002044008110020440081100204400811002044008110020440, 0xfffffc0000000000000000fffffc000000000000000000000000000fffffc000000000000000010020840082100208400821002084008210020840082100208400821002084008210020840082, 0x3fffff000000000000000000000020a4108290420a4108290420a4108290420a4108290420a4108290420a4108290420a41082904, 0x3fffff00000000000fffffc00000fffffc00000000000000000000000000041002104008410021040084100210400841002104008410021040084100210400841002104008, 0x3fffff00000000000000000000000000000000082484209210824842092108248420921082484209210824842092108248420921082484209210]

private theorem input_rows : ∀ i : Fin 616,
    rawInputs.map (bit i) = PEqualNP.Represents.oneEach (samp i).1 (samp i).2 := by
  decide +kernel

private theorem goal_rows : ∀ i : Fin 616, bit i goal = A (samp i).1 (samp i).2 := by
  decide +kernel

private theorem rows_eval (C : Circuit) (hr : PEqualNP.Represents.Represents A C) (i : Fin 616) :
    (C.gates.foldl step (rawInputs.map (bit i))).getD C.output false = bit i goal := by
  rw [input_rows i, goal_rows i]
  exact hr (samp i).1 (samp i).2

private theorem initial_rep : represents rawInputs.toFinset rawInputs := by
  intro u hu
  exact .inr (.inr (List.mem_toFinset.mpr hu))

private theorem get_build (C : Circuit) (hg : Monotone2 C) (hr : PEqualNP.Represents.Represents A C) :
    build basicOps goal C.gates.length rawInputs.toFinset :=
  compile C.gates C.output hg rawInputs rawInputs.toFinset initial_rep (rows_eval C hr)

private theorem extend_live {m n : ℕ} {s : Finset W} (le : m ≤ n) (h : live basicOps goal m s) :
    live basicOps goal n s := by
  induction le with
  | refl => exact h
  | step _ ih => exact Or.inl ih

private theorem inputs_nodup : rawInputs.Nodup := by decide +kernel

private def inDeadList (tbl : BST) (l : List W) : Bool :=
  match l.mapM (fun w => idOf w wireIdTree) with
  | none => false
  | some ids =>
    ids.map wireW == l &&
    ids.all (fun i => decide (i + 1 < 128)) &&
    let s := sortNat ids
    decide (s.length ≤ 11) &&
    bstMem (encode s) tbl

private theorem inDeadList_sound {r : ℕ} {l : List W}
    (h : inDeadList (dead r) l = true) : DeadCode r l.toFinset := by
  unfold inDeadList at h
  cases hm : l.mapM (fun w => idOf w wireIdTree) with
  | none => simp [hm] at h
  | some ids =>
    simp only [hm, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    rcases h with ⟨⟨hmap, hallB⟩, hlen, hmem⟩
    refine ⟨encode (sortNat ids), hmem, ?_⟩
    have hb : ∀ i ∈ sortNat ids, i + 1 < 128 := fun i hi =>
      decide_eq_true_eq.mp (List.all_eq_true.mp hallB i ((mem_sortNat i ids).mp hi))
    rw [decode_encode 11 _ hlen hb]
    rw [← hmap]
    ext u
    simp only [List.mem_toFinset, List.mem_map, mem_sortNat]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem all_front : rawInputs.sublists.all
    (fun l => decide (10 < l.length) || (cuts l != allP) || inDeadList (dead 9) l) = true := by
  decide +kernel

private theorem no_small (C : Circuit) (hm : Monotone2 C) (hs : C.size ≤ 9)
    (hr : PEqualNP.Represents.Represents A C) : False := by
  obtain ⟨S, hsub, hl⟩ := compress (get_build C hm hr)
  have hlK : live basicOps goal 9 S := extend_live hs hl
  let l := rawInputs.filter (fun w => decide (w ∈ S))
  have hlS : l.toFinset = S := by
    ext v
    simp only [l, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨List.mem_toFinset.mp (hsub h), h⟩
  have hnd : l.Nodup := inputs_nodup.filter _
  have hcard := live_card hlK
  rw [← hlS, List.toFinset_card_of_nodup hnd] at hcard
  have hcut := cuts_full (hlS ▸ hlK)
  have hmem : l ∈ rawInputs.sublists := List.mem_sublists.mpr List.filter_sublist
  have hrow := List.all_eq_true.mp all_front l hmem
  have hlen : decide (10 < l.length) = false := by simp; omega
  have hcutf : (cuts l != allP) = false := by simp [hcut]
  rw [hlen, hcutf] at hrow
  simp only [Bool.false_or] at hrow
  have hdc := inDeadList_sound hrow
  exact dead_sound 9 (le_refl _) S (hlS ▸ hdc) hlK

end PEqualNP.Outside.V_meta_124088__k10_aux

theorem PEqualNP.Outside.V_meta_124088__k10 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 123015106 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 123015106 (6 * i.val + j.val)) C →
  10 ≤ C.size) := by
  refine ⟨?_, ?_⟩
  · exact ⟨({ gates := [{ op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [4, 0] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [12, 7] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [2, 3] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [13, 1] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [3, 4] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [10, 14] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [8, 6] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [16, 18] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [17, 19] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [15, 20] }], output := 21 } : PEqualNP.CircuitLowerBounds.Circuit), by simp [PEqualNP.MetaComplexity.Monotone2], by decide, by decide, by decide +kernel⟩
  · intro C hm _ hr
    by_contra hlt
    exact PEqualNP.Outside.V_meta_124088__k10_aux.no_small C hm (by omega) hr
