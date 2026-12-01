import PEqualNP.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Sublists

namespace PEqualNP.Outside.V_meta_124105__k11_aux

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

private abbrev W := BitVec 640

private def ops (x y : W) : List W := [x &&& y, x ||| y]

private abbrev basicOps (a b : W) : Finset W := (ops a b).toFinset

private def sep (x : W) : BitVec 320 := ((x >>> 320) &&& ~~~x).setWidth 320

private def cuts (ws : List W) : BitVec 320 := ws.foldr (fun w v => sep w ||| v) 0

private def allP : BitVec 320 := BitVec.allOnes 320

private def goal : W := (BitVec.allOnes 320) ++ (0 : BitVec 320)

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

private def differs (i : Fin 320) (w : W) : Prop :=
  w.getLsbD (320 + i.val) = true ∧ w.getLsbD i.val = false

private theorem ops_differs (i : Fin 320) (a b : W) (z : W) (hz : z ∈ basicOps a b)
    (hd : differs i z) : differs i a ∨ differs i b := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  unfold differs at hd ⊢
  rcases hz with rfl | rfl <;> revert hd <;>
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or] <;>
    cases a.getLsbD (320 + i.val) <;> cases a.getLsbD i.val <;>
    cases b.getLsbD (320 + i.val) <;> cases b.getLsbD i.val <;> simp

private theorem goal_differs : ∀ i : Fin 320, differs i goal := by intro i; unfold differs; revert i; decide +kernel

private theorem cuts_spec (ws : List W) (i : Fin 320) :
    (cuts ws).getLsbD i.val = true ↔ ∃ w ∈ ws, differs i w := by
  induction ws with
  | nil => simp [cuts]
  | cons a rest ih =>
    change (sep a ||| cuts rest).getLsbD i.val = true ↔ _
    rw [BitVec.getLsbD_or, Bool.or_eq_true, ih]
    have hi : i.val < 640 := by omega
    simp [sep, i.isLt, differs, hi, Nat.add_comm]

private theorem cuts_full {k : ℕ} {ws : List W} (h : live basicOps goal k ws.toFinset) :
    cuts ws = allP := by
  apply BitVec.eq_of_getElem_eq
  intro j hj
  have hw := live_separates (differs ⟨j, hj⟩) (goal_differs ⟨j, hj⟩) (ops_differs ⟨j, hj⟩) h
  have hbit := (cuts_spec ws ⟨j, hj⟩).mpr (by simpa using hw)
  change (cuts ws)[j] = (BitVec.allOnes 320)[j]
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
  z == 0 || z == BitVec.allOnes 640 || w.any (fun u => z == u ||
    w.any (fun v => z == (u &&& v) || z == (u ||| v)))

private def bit (k : Fin 640) (z : W) : Bool := z[k.val]

private theorem read_bit (w : List W) (i : ℕ) (k : Fin 640) :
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
    · exact ⟨BitVec.allOnes 640, by simp [possible],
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
  ∀ u ∈ w, u = 0 ∨ u = BitVec.allOnes 640 ∨ u ∈ available

private theorem classify {available : Finset W} {ws : List W} (hw : represents available ws)
    {z : W} (hz : possible ws z) :
    z = 0 ∨ z = BitVec.allOnes 640 ∨ z ∈ available ∨
      ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧ z ∈ basicOps a b := by
  have lift {t : W} (h : t = 0 ∨ t = BitVec.allOnes 640 ∨ t ∈ available) :
      t = 0 ∨ t = BitVec.allOnes 640 ∨ t ∈ available ∨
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
      · exact False.elim ((by decide +kernel : goal ≠ BitVec.allOnes 640) h)
      · exact h
  | cons g gs ih =>
    obtain ⟨z, hz, hstep⟩ := gate_table w w (fun _ h => h) g (hg g (by simp))
    have fn := ih (fun g' h => hg g' (by simp [h])) (w ++ [z])
    have he' : ∀ k, (gs.foldl step ((w ++ [z]).map (bit k))).getD out false = bit k goal := by
      intro k; simpa only [List.foldl_cons, hstep] using he k
    have appendOK (h : z = 0 ∨ z = BitVec.allOnes 640 ∨ z ∈ av) :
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
  (.b (.b (.b (.b (.b (.b (.l 0xfc00fc00fc00fc00fc00fc00fc00fc00fc00fc00fc00fc00fc00fc00fc00fc00fc00fc00fc00fc00) (.l 0xffffffffffff0000ffff0000ffffffff0000ffff0000ffffffff0000ffff0000ffffffff00004c0b4c0b4c0b4c0b4c0b4c0b4c0b4c0b4c0b4c0b4c0b4c0b4c0b4c0b4c0b4c0b4c0b4c0b4c0b4c0b)) (.b (.l 0xffffffffffffffffffffffffffffffffffffffff00000000000000000000000000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c0) (.l 0xffffffffffffffff000000000000000000000000000000000000000000000000000000000000000003000300030003000300030003000300030003000300030003000300030003000300030003000300))) (.b (.b (.l 0xffffffffffffffffffffffffffffffffffffffff000000600060006000600060006000600060006000600060006000600060006000600060006000600060) (.l 0xffff0000ffffffffffff00000000ffffffffffff00000000ffffffffffff00000000ffffffff00008c138c138c138c138c138c138c138c138c138c138c138c138c138c138c138c138c138c138c138c13)) (.b (.l 0xffffffff000000000000ffffffff000000000000ffffffff000000000000ffffffff00000c030c030c030c030c030c030c030c030c030c030c030c030c030c030c030c030c030c030c030c03) (.l 0x0)))) (.b (.b (.b (.l 0xffffffffffffffffffff000000200020002000200020002000200020002000200020002000200020002000200020002000200020) (.l 0xffff00000000ffffffff000000000000ffffffff000000000000ffffffff000000000000ffff000084118411841184118411841184118411841184118411841184118411841184118411841184118411)) (.b (.l 0xffff0000000000000000ffff0000000000000000ffff0000000000000000ffff000004010401040104010401040104010401040104010401040104010401040104010401040104010401) (.l 0xffffffffffffffffffffffff0000ffffffffffffffff0000ffffffffffffffff0000ffffffffffffcc1fcc1fcc1fcc1fcc1fcc1fcc1fcc1fcc1fcc1fcc1fcc1fcc1fcc1fcc1fcc1fcc1fcc1fcc1fcc1f))) (.b (.b (.l 0xffffffffffffffffffff0000000000000000000000000000000000000000000000800080008000800080008000800080008000800080008000800080008000800080008000800080) (.l 0xffffffff0000ffffffffffff00000000ffffffffffff00000000ffffffffffff00000000ffff0000c419c419c419c419c419c419c419c419c419c419c419c419c419c419c419c419c419c419c419c419)) (.b (.l 0xffff0000ffff0000ffff00000000ffff0000ffff00000000ffff0000ffff00000000ffff000044094409440944094409440944094409440944094409440944094409440944094409440944094409) (.l 0x0))))) (.b (.b (.b (.b (.l 0xffff001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f) (.l 0xffff000000000000ffff0000000000000000ffff0000000000000000ffff0000000000000000000080108010801080108010801080108010801080108010801080108010801080108010801080108010)) (.b (.l 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000e000e000e000e000e000e000e000e000e000e000e000e000e000e000e000e000e000e000e000e0) (.l 0xffffffffffffffff00000000ffff0000000000000000ffff0000000000000000ffff00000000000013041304130413041304130413041304130413041304130413041304130413041304130413041304))) (.b (.b (.l 0xffff0000000000000000ffff0000000000000000ffff00000000000011041104110411041104110411041104110411041104110411041104110411041104110411041104) (.l 0xffffffff00000000ffffffff000000000000ffffffff000000000000ffffffff0000000000000000c018c018c018c018c018c018c018c018c018c018c018c018c018c018c018c018c018c018c018c018)) (.b (.l 0xffff000000000000ffff0000000000000000ffff0000000000000000ffff000000000000000040084008400840084008400840084008400840084008400840084008400840084008400840084008) (.l 0x0)))) (.b (.b (.b (.l 0xffffffffffffffffffff00000000000000000000000000400040004000400040004000400040004000400040004000400040004000400040004000400040) (.l 0xffff0000ffff0000ffff00000000ffff0000ffff00000000ffff0000ffff00000000ffff0000000088128812881288128812881288128812881288128812881288128812881288128812881288128812)) (.b (.l 0xffff0000000000000000ffff0000000000000000ffff0000000000000000ffff0000000008020802080208020802080208020802080208020802080208020802080208020802080208020802) (.l 0x0))) (.b (.b (.l 0xffffffffffffffffffff00000000000000000000ffffffffffffffffffff000000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a0) (.l 0xffffffffffff0000ffffffff0000ffff0000ffffffff0000ffff0000ffffffff0000ffff00000000c81ac81ac81ac81ac81ac81ac81ac81ac81ac81ac81ac81ac81ac81ac81ac81ac81ac81ac81ac81a)) (.b (.l 0xffffffff00000000ffff0000ffff00000000ffff0000ffff00000000ffff0000ffff00000000480a480a480a480a480a480a480a480a480a480a480a480a480a480a480a480a480a480a480a480a) (.l 0x0)))))) (.b (.b (.b (.b (.b (.l 0xffff00000000000000000000000000000000000000000000000000000000000000000000000000000000) (.l 0xffffffffffff0000ffff0000ffffffff0000ffff0000ffffffff0000ffff0000ffffffffffff4c1f4c1f4c1f4c1f4c1f4c1f4c1f4c1f4c1f4c1f4c1f4c1f4c1f4c1f4c1f4c1f4c1f4c1f4c1f4c1f)) (.b (.l 0xffffffffffffffffffffffffffffffffffffffff00000000000000000000ffff22e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e0) (.l 0xffffffffffffffff000000000000000000000000000000000000000000000000000000000000ffff23e023e023e023e023e023e023e023e023e023e023e023e023e023e023e023e023e023e023e023e0))) (.b (.b (.l 0xffffffffffffffffffffffffffffffffffffffffffff22e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e0) (.l 0xffff0000ffffffffffff00000000ffffffffffff00000000ffffffffffff00000000ffffffffffff8c1f8c1f8c1f8c1f8c1f8c1f8c1f8c1f8c1f8c1f8c1f8c1f8c1f8c1f8c1f8c1f8c1f8c1f8c1f8c1f)) (.b (.l 0xffffffff000000000000ffffffff000000000000ffffffff000000000000ffffffffffff0c1f0c1f0c1f0c1f0c1f0c1f0c1f0c1f0c1f0c1f0c1f0c1f0c1f0c1f0c1f0c1f0c1f0c1f0c1f0c1f) (.l 0x0)))) (.b (.b (.b (.l 0xffffffffffffffffffffffff22e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e0) (.l 0xffff00000000ffffffff000000000000ffffffff000000000000ffffffff000000000000ffffffff841f841f841f841f841f841f841f841f841f841f841f841f841f841f841f841f841f841f841f841f)) (.b (.l 0xffff0000000000000000ffff0000000000000000ffff0000000000000000ffffffff041f041f041f041f041f041f041f041f041f041f041f041f041f041f041f041f041f041f041f041f) (.l 0x0))) (.b (.b (.l 0xffffffffffffffffffff0000000000000000000000000000000000000000ffff22e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e0) (.l 0xffffffff0000ffffffffffff00000000ffffffffffff00000000ffffffffffff00000000ffffffffc41fc41fc41fc41fc41fc41fc41fc41fc41fc41fc41fc41fc41fc41fc41fc41fc41fc41fc41fc41f)) (.b (.l 0xffff0000ffff0000ffff00000000ffff0000ffff00000000ffff0000ffff00000000ffffffff441f441f441f441f441f441f441f441f441f441f441f441f441f441f441f441f441f441f441f441f) (.l 0x0))))) (.b (.b (.b (.b (.l 0xffff22e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e0) (.l 0xffff000000000000ffff0000000000000000ffff0000000000000000ffff0000000000000000ffff801f801f801f801f801f801f801f801f801f801f801f801f801f801f801f801f801f801f801f801f)) (.b (.l 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff22e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e0) (.l 0xffffffffffffffffffffffff0000ffffffffffffffff0000ffffffffffffffff0000ffffffff0000cc1bcc1bcc1bcc1bcc1bcc1bcc1bcc1bcc1bcc1bcc1bcc1bcc1bcc1bcc1bcc1bcc1bcc1bcc1bcc1b))) (.b (.b (.l 0xffff0000000000000000ffff0000000000000000ffff00000000ffff111f111f111f111f111f111f111f111f111f111f111f111f111f111f111f111f111f111f111f111f) (.l 0xffffffff00000000ffffffff000000000000ffffffff000000000000ffffffff000000000000ffffc01fc01fc01fc01fc01fc01fc01fc01fc01fc01fc01fc01fc01fc01fc01fc01fc01fc01fc01fc01f)) (.b (.l 0xffff000000000000ffff0000000000000000ffff0000000000000000ffff000000000000ffff401f401f401f401f401f401f401f401f401f401f401f401f401f401f401f401f401f401f401f401f) (.l 0x0)))) (.b (.b (.b (.l 0xffffffffffffffffffff00000000000000000000ffff22e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e0) (.l 0xffff0000ffff0000ffff00000000ffff0000ffff00000000ffff0000ffff00000000ffff0000ffff881f881f881f881f881f881f881f881f881f881f881f881f881f881f881f881f881f881f881f881f)) (.b (.l 0xffff0000000000000000ffff0000000000000000ffff0000000000000000ffff0000ffff081f081f081f081f081f081f081f081f081f081f081f081f081f081f081f081f081f081f081f081f) (.l 0x0))) (.b (.b (.l 0xffffffffffffffffffff00000000000000000000ffffffffffffffffffffffff22e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e0) (.l 0xffffffffffff0000ffffffff0000ffff0000ffffffff0000ffff0000ffffffff0000ffff0000ffffc81fc81fc81fc81fc81fc81fc81fc81fc81fc81fc81fc81fc81fc81fc81fc81fc81fc81fc81fc81f)) (.b (.l 0xffffffff00000000ffff0000ffff00000000ffff0000ffff00000000ffff0000ffff0000ffff481f481f481f481f481f481f481f481f481f481f481f481f481f481f481f481f481f481f481f481f) (.l 0x0)))))))

private def wireW (i : ℕ) : W := wGet 6 i wireArr

private def wireIdTree : IdBST :=
  (.n 0xffff000000000000ffff0000000000000000ffff0000000000000000ffff000000000000000040084008400840084008400840084008400840084008400840084008400840084008400840084008 26 (.n 0xffffffffffffffffffff0000000000000000000000000000000000000000ffff22e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e0 13 (.n 0xffffffffffffffffffff00000000000000000000000000400040004000400040004000400040004000400040004000400040004000400040004000400040 6 (.n 0xffff22e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e0 3 (.n 0xffff00000000000000000000000000000000000000000000000000000000000000000000000000000000 1 (.n 0xfc00fc00fc00fc00fc00fc00fc00fc00fc00fc00fc00fc00fc00fc00fc00fc00fc00fc00fc00fc00 0 .e .e) (.n 0xffff001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f 2 .e .e)) (.n 0xffffffffffffffffffffffff22e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e0 5 (.n 0xffffffffffffffffffff000000200020002000200020002000200020002000200020002000200020002000200020002000200020 4 .e .e) .e)) (.n 0xffff0000000000000000ffff0000000000000000ffff00000000000011041104110411041104110411041104110411041104110411041104110411041104110411041104 10 (.n 0xffffffffffffffffffffffffffffffffffffffff000000600060006000600060006000600060006000600060006000600060006000600060006000600060 8 (.n 0xffffffffffffffffffff00000000000000000000ffff22e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e0 7 .e .e) (.n 0xffffffffffffffffffffffffffffffffffffffffffff22e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e0 9 .e .e)) (.n 0xffffffffffffffffffff0000000000000000000000000000000000000000000000800080008000800080008000800080008000800080008000800080008000800080008000800080 12 (.n 0xffff0000000000000000ffff0000000000000000ffff00000000ffff111f111f111f111f111f111f111f111f111f111f111f111f111f111f111f111f111f111f111f111f 11 .e .e) .e))) (.n 0xffff0000000000000000ffff0000000000000000ffff0000000000000000ffff000004010401040104010401040104010401040104010401040104010401040104010401040104010401 20 (.n 0xffffffffffffffffffffffffffffffffffffffff00000000000000000000ffff22e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e0 17 (.n 0xffffffffffffffffffff00000000000000000000ffffffffffffffffffffffff22e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e0 15 (.n 0xffffffffffffffffffff00000000000000000000ffffffffffffffffffff000000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a000a0 14 .e .e) (.n 0xffffffffffffffffffffffffffffffffffffffff00000000000000000000000000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c000c0 16 .e .e)) (.n 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff22e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e0 19 (.n 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000e000e000e000e000e000e000e000e000e000e000e000e000e000e000e000e000e000e000e000e0 18 .e .e) .e)) (.n 0xffff0000000000000000ffff0000000000000000ffff0000000000000000ffff0000ffff081f081f081f081f081f081f081f081f081f081f081f081f081f081f081f081f081f081f081f081f 23 (.n 0xffff0000000000000000ffff0000000000000000ffff0000000000000000ffff0000000008020802080208020802080208020802080208020802080208020802080208020802080208020802 22 (.n 0xffff0000000000000000ffff0000000000000000ffff0000000000000000ffffffff041f041f041f041f041f041f041f041f041f041f041f041f041f041f041f041f041f041f041f041f 21 .e .e) .e) (.n 0xffffffff000000000000ffffffff000000000000ffffffff000000000000ffffffffffff0c1f0c1f0c1f0c1f0c1f0c1f0c1f0c1f0c1f0c1f0c1f0c1f0c1f0c1f0c1f0c1f0c1f0c1f0c1f0c1f 25 (.n 0xffffffff000000000000ffffffff000000000000ffffffff000000000000ffffffff00000c030c030c030c030c030c030c030c030c030c030c030c030c030c030c030c030c030c030c030c03 24 .e .e) .e)))) (.n 0xffff0000ffffffffffff00000000ffffffffffff00000000ffffffffffff00000000ffffffff00008c138c138c138c138c138c138c138c138c138c138c138c138c138c138c138c138c138c138c138c13 40 (.n 0xffffffffffff0000ffff0000ffffffff0000ffff0000ffffffff0000ffff0000ffffffffffff4c1f4c1f4c1f4c1f4c1f4c1f4c1f4c1f4c1f4c1f4c1f4c1f4c1f4c1f4c1f4c1f4c1f4c1f4c1f4c1f 33 (.n 0xffffffff00000000ffff0000ffff00000000ffff0000ffff00000000ffff0000ffff00000000480a480a480a480a480a480a480a480a480a480a480a480a480a480a480a480a480a480a480a480a 30 (.n 0xffff0000ffff0000ffff00000000ffff0000ffff00000000ffff0000ffff00000000ffff000044094409440944094409440944094409440944094409440944094409440944094409440944094409 28 (.n 0xffff000000000000ffff0000000000000000ffff0000000000000000ffff000000000000ffff401f401f401f401f401f401f401f401f401f401f401f401f401f401f401f401f401f401f401f401f 27 .e .e) (.n 0xffff0000ffff0000ffff00000000ffff0000ffff00000000ffff0000ffff00000000ffffffff441f441f441f441f441f441f441f441f441f441f441f441f441f441f441f441f441f441f441f441f 29 .e .e)) (.n 0xffffffffffff0000ffff0000ffffffff0000ffff0000ffffffff0000ffff0000ffffffff00004c0b4c0b4c0b4c0b4c0b4c0b4c0b4c0b4c0b4c0b4c0b4c0b4c0b4c0b4c0b4c0b4c0b4c0b4c0b4c0b 32 (.n 0xffffffff00000000ffff0000ffff00000000ffff0000ffff00000000ffff0000ffff0000ffff481f481f481f481f481f481f481f481f481f481f481f481f481f481f481f481f481f481f481f481f 31 .e .e) .e)) (.n 0xffff00000000ffffffff000000000000ffffffff000000000000ffffffff000000000000ffffffff841f841f841f841f841f841f841f841f841f841f841f841f841f841f841f841f841f841f841f841f 37 (.n 0xffff000000000000ffff0000000000000000ffff0000000000000000ffff0000000000000000ffff801f801f801f801f801f801f801f801f801f801f801f801f801f801f801f801f801f801f801f801f 35 (.n 0xffff000000000000ffff0000000000000000ffff0000000000000000ffff0000000000000000000080108010801080108010801080108010801080108010801080108010801080108010801080108010 34 .e .e) (.n 0xffff00000000ffffffff000000000000ffffffff000000000000ffffffff000000000000ffff000084118411841184118411841184118411841184118411841184118411841184118411841184118411 36 .e .e)) (.n 0xffff0000ffff0000ffff00000000ffff0000ffff00000000ffff0000ffff00000000ffff0000ffff881f881f881f881f881f881f881f881f881f881f881f881f881f881f881f881f881f881f881f881f 39 (.n 0xffff0000ffff0000ffff00000000ffff0000ffff00000000ffff0000ffff00000000ffff0000000088128812881288128812881288128812881288128812881288128812881288128812881288128812 38 .e .e) .e))) (.n 0xffffffffffff0000ffffffff0000ffff0000ffffffff0000ffff0000ffffffff0000ffff0000ffffc81fc81fc81fc81fc81fc81fc81fc81fc81fc81fc81fc81fc81fc81fc81fc81fc81fc81fc81fc81f 47 (.n 0xffffffff0000ffffffffffff00000000ffffffffffff00000000ffffffffffff00000000ffff0000c419c419c419c419c419c419c419c419c419c419c419c419c419c419c419c419c419c419c419c419 44 (.n 0xffffffff00000000ffffffff000000000000ffffffff000000000000ffffffff0000000000000000c018c018c018c018c018c018c018c018c018c018c018c018c018c018c018c018c018c018c018c018 42 (.n 0xffff0000ffffffffffff00000000ffffffffffff00000000ffffffffffff00000000ffffffffffff8c1f8c1f8c1f8c1f8c1f8c1f8c1f8c1f8c1f8c1f8c1f8c1f8c1f8c1f8c1f8c1f8c1f8c1f8c1f8c1f 41 .e .e) (.n 0xffffffff00000000ffffffff000000000000ffffffff000000000000ffffffff000000000000ffffc01fc01fc01fc01fc01fc01fc01fc01fc01fc01fc01fc01fc01fc01fc01fc01fc01fc01fc01fc01f 43 .e .e)) (.n 0xffffffffffff0000ffffffff0000ffff0000ffffffff0000ffff0000ffffffff0000ffff00000000c81ac81ac81ac81ac81ac81ac81ac81ac81ac81ac81ac81ac81ac81ac81ac81ac81ac81ac81ac81a 46 (.n 0xffffffff0000ffffffffffff00000000ffffffffffff00000000ffffffffffff00000000ffffffffc41fc41fc41fc41fc41fc41fc41fc41fc41fc41fc41fc41fc41fc41fc41fc41fc41fc41fc41fc41f 45 .e .e) .e)) (.n 0xffffffffffffffff00000000ffff0000000000000000ffff0000000000000000ffff00000000000013041304130413041304130413041304130413041304130413041304130413041304130413041304 50 (.n 0xffffffffffffffff000000000000000000000000000000000000000000000000000000000000ffff23e023e023e023e023e023e023e023e023e023e023e023e023e023e023e023e023e023e023e023e0 49 (.n 0xffffffffffffffff000000000000000000000000000000000000000000000000000000000000000003000300030003000300030003000300030003000300030003000300030003000300030003000300 48 .e .e) .e) (.n 0xffffffffffffffffffffffff0000ffffffffffffffff0000ffffffffffffffff0000ffffffffffffcc1fcc1fcc1fcc1fcc1fcc1fcc1fcc1fcc1fcc1fcc1fcc1fcc1fcc1fcc1fcc1fcc1fcc1fcc1fcc1f 52 (.n 0xffffffffffffffffffffffff0000ffffffffffffffff0000ffffffffffffffff0000ffffffff0000cc1bcc1bcc1bcc1bcc1bcc1bcc1bcc1bcc1bcc1bcc1bcc1bcc1bcc1bcc1bcc1bcc1bcc1bcc1bcc1b 51 .e .e) .e)))))

private def encode : List ℕ → ℕ
  | [] => 0
  | x :: xs => (x + 1) + 64 * encode xs

private def decode : ℕ → ℕ → List ℕ
  | 0, _ => []
  | fuel + 1, c =>
    if c == 0 then []
    else ((c % 64) - 1) :: decode fuel (c / 64)

private theorem decode_encode : ∀ (fuel : ℕ) (xs : List ℕ),
    xs.length ≤ fuel → (∀ x ∈ xs, x + 1 < 64) → decode fuel (encode xs) = xs := by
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
      have hx : x + 1 < 64 := hb x (by simp)
      have hne : (x + 1) + 64 * encode xs ≠ 0 := by omega
      have hmod : ((x + 1) + 64 * encode xs) % 64 = x + 1 := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
      have hdiv : ((x + 1) + 64 * encode xs) / 64 = encode xs := by
        rw [Nat.add_mul_div_left _ _ (by decide : 0 < 64), Nat.div_eq_of_lt hx, Nat.zero_add]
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
    decide (wid + 1 < 64) &&
    let nxt := sortNat (wid :: keptIds)
    decide (nxt.length ≤ 12) &&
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
  let ids := decode 12 code
  let ws := ids.map wireW
  strictSorted ws &&
  !(ws == [goal]) &&
  ids.all (fun i => decide (i + 1 < 64)) &&
  (pairs ids).all (fun (aId, bId, rIds) => checkPair tbl rem aId bId rIds)

private def dead_0 : BST :=
  .e
private def dead_1 : BST :=
  .e
private def dead_2 : BST :=
  .e
private def dead_3 : BST :=
  (.n 0xd7150b (.n 0xd334c2 (.n 0xd3150c .e .e) .e) (.n 0xd724cb .e .e))
private def dead_4 : BST :=
  (.n 0x32bd64cb (.n 0x31b5850b (.n 0x31a1d50b (.n 0x3196050b (.n 0x3192150b (.n 0x318e250b (.n 0x318e150c .e .e) .e) (.n 0x3195f50c .e .e)) (.n 0x319dd50c (.n 0x3199f50b .e .e) (.n 0x319de50b .e .e))) (.n 0x31ad950c (.n 0x31a5c50b (.n 0x31a5b50c .e .e) (.n 0x31a9b50b .e .e)) (.n 0x31b1950b (.n 0x31ada50b .e .e) (.n 0x31b5750c .e .e)))) (.n 0x329de4cb (.n 0x328e24cb (.n 0x31bd650b (.n 0x31bd550c (.n 0x31b9750b .e .e) .e) (.n 0x31c1550b .e .e)) (.n 0x329604cb (.n 0x329214cb .e .e) (.n 0x3299f4cb .e .e))) (.n 0x32ada4cb (.n 0x32a5c4cb (.n 0x32a1d4cb .e .e) (.n 0x32a9b4cb .e .e)) (.n 0x32b584cb (.n 0x32b194cb .e .e) (.n 0x32b974cb .e .e))))) (.n 0x34c542c3 (.n 0x34c4d30a (.n 0x33a5b4c2 (.n 0x3395f4c2 (.n 0x338e14c2 (.n 0x32c154cb .e .e) .e) (.n 0x339dd4c2 .e .e)) (.n 0x33b574c2 (.n 0x33ad94c2 .e .e) (.n 0x33bd54c2 .e .e))) (.n 0x34c51306 (.n 0x34c4f308 (.n 0x34c4e309 .e .e) (.n 0x34c50307 .e .e)) (.n 0x34c532c2 (.n 0x34c52305 .e .e) (.n 0x34c53304 .e .e)))) (.n 0x35c4f2c8 (.n 0x34cd1142 (.n 0x34ccd242 (.n 0x34c932c3 .e .e) (.n 0x34ccf1c2 .e .e)) (.n 0x35c4d2ca (.n 0x34cd3103 .e .e) (.n 0x35c4e2c9 .e .e))) (.n 0x35c532c4 (.n 0x35c512c6 (.n 0x35c502c7 .e .e) (.n 0x35c522c5 .e .e)) (.n 0x35c8f2c7 (.n 0x35c8d2c9 .e .e) (.n 0x35c912c5 .e .e))))))
private def dead_5_c0 : BST :=
  (.n 0xc657ce309 (.n 0xc6388e2c9 (.n 0xc6384d30a (.n 0xc6375850b (.n 0xc6371950b (.n 0xc636da50b (.n 0xc636d950c .e .e) .e) (.n 0xc6375750c .e .e)) (.n 0xc637d650b (.n 0xc637d550c (.n 0xc6379750b .e .e) .e) (.n 0xc6381550b .e .e))) (.n 0xc63852305 (.n 0xc63850307 (.n 0xc6384f308 (.n 0xc6384e309 .e .e) .e) (.n 0xc63851306 .e .e)) (.n 0xc638542c3 (.n 0xc63853304 (.n 0xc638532c2 .e .e) .e) (.n 0xc6388d2ca .e .e)))) (.n 0xc6484e2c9 (.n 0xc638932c4 (.n 0xc638912c6 (.n 0xc638902c7 (.n 0xc6388f2c8 .e .e) .e) (.n 0xc638922c5 .e .e)) (.n 0xc647d550b (.n 0xc6475750b (.n 0xc646d950b .e .e) .e) (.n 0xc6484d2ca .e .e))) (.n 0xc648532c4 (.n 0xc648512c6 (.n 0xc648502c7 (.n 0xc6484f2c8 .e .e) .e) (.n 0xc648522c5 .e .e)) (.n 0xc6571750b (.n 0xc656d850b (.n 0xc656d750c .e .e) .e) (.n 0xc657cd30a .e .e))))) (.n 0xc667d12c6 (.n 0xc6580f2c8 (.n 0xc657d32c2 (.n 0xc657d1306 (.n 0xc657d0307 (.n 0xc657cf308 .e .e) .e) (.n 0xc657d2305 .e .e)) (.n 0xc6580d2ca (.n 0xc657d42c3 (.n 0xc657d3304 .e .e) .e) (.n 0xc6580e2c9 .e .e))) (.n 0xc666d750b (.n 0xc658122c5 (.n 0xc658112c6 (.n 0xc658102c7 .e .e) .e) (.n 0xc658132c4 .e .e)) (.n 0xc667cf2c8 (.n 0xc667ce2c9 (.n 0xc667cd2ca .e .e) .e) (.n 0xc667d02c7 .e .e)))) (.n 0xc67751306 (.n 0xc6771550b (.n 0xc676d550c (.n 0xc667d32c4 (.n 0xc667d22c5 .e .e) .e) (.n 0xc676d650b .e .e)) (.n 0xc6774f308 (.n 0xc6774e309 (.n 0xc6774d30a .e .e) .e) (.n 0xc67750307 .e .e))) (.n 0xc6778d2ca (.n 0xc67753304 (.n 0xc677532c2 (.n 0xc67752305 .e .e) .e) (.n 0xc677542c3 .e .e)) (.n 0xc677902c7 (.n 0xc6778f2c8 (.n 0xc6778e2c9 .e .e) .e) (.n 0xc677912c6 .e .e))))))
private def dead_5_c1 : BST :=
  (.n 0xc6b651306 (.n 0xc6970e2c9 (.n 0xc696cd30a (.n 0xc6874f2c8 (.n 0xc6874d2ca (.n 0xc686d550b (.n 0xc677932c4 .e .e) .e) (.n 0xc6874e2c9 .e .e)) (.n 0xc687522c5 (.n 0xc687512c6 (.n 0xc687502c7 .e .e) .e) (.n 0xc687532c4 .e .e))) (.n 0xc696d2305 (.n 0xc696d0307 (.n 0xc696cf308 (.n 0xc696ce309 .e .e) .e) (.n 0xc696d1306 .e .e)) (.n 0xc696d42c3 (.n 0xc696d3304 (.n 0xc696d32c2 .e .e) .e) (.n 0xc6970d2ca .e .e)))) (.n 0xc6a6d12c6 (.n 0xc697132c4 (.n 0xc697112c6 (.n 0xc697102c7 (.n 0xc6970f2c8 .e .e) .e) (.n 0xc697122c5 .e .e)) (.n 0xc6a6cf2c8 (.n 0xc6a6ce2c9 (.n 0xc6a6cd2ca .e .e) .e) (.n 0xc6a6d02c7 .e .e))) (.n 0xc6b61550b (.n 0xc6b5d550c (.n 0xc6a6d32c4 (.n 0xc6a6d22c5 .e .e) .e) (.n 0xc6b5d650b .e .e)) (.n 0xc6b64f308 (.n 0xc6b64e309 (.n 0xc6b64d30a .e .e) .e) (.n 0xc6b650307 .e .e))))) (.n 0xc6d5cd30a (.n 0xc6b6922c5 (.n 0xc6b68d2ca (.n 0xc6b653304 (.n 0xc6b6532c2 (.n 0xc6b652305 .e .e) .e) (.n 0xc6b6542c3 .e .e)) (.n 0xc6b6902c7 (.n 0xc6b68f2c8 (.n 0xc6b68e2c9 .e .e) .e) (.n 0xc6b6912c6 .e .e))) (.n 0xc6c64f2c8 (.n 0xc6c64d2ca (.n 0xc6c5d550b (.n 0xc6b6932c4 .e .e) .e) (.n 0xc6c64e2c9 .e .e)) (.n 0xc6c6522c5 (.n 0xc6c6512c6 (.n 0xc6c6502c7 .e .e) .e) (.n 0xc6c6532c4 .e .e)))) (.n 0xc6d60e2c9 (.n 0xc6d5d2305 (.n 0xc6d5d0307 (.n 0xc6d5cf308 (.n 0xc6d5ce309 .e .e) .e) (.n 0xc6d5d1306 .e .e)) (.n 0xc6d5d42c3 (.n 0xc6d5d3304 (.n 0xc6d5d32c2 .e .e) .e) (.n 0xc6d60d2ca .e .e))) (.n 0xc6d6132c4 (.n 0xc6d6112c6 (.n 0xc6d6102c7 (.n 0xc6d60f2c8 .e .e) .e) (.n 0xc6d6122c5 .e .e)) (.n 0xc6e5ce2c9 (.n 0xc6e5cd2ca .e .e) (.n 0xc6e5cf2c8 .e .e))))))
private def dead_5_c2 : BST :=
  (.n 0xca484d2c9 (.n 0xc7054d2ca (.n 0xc6f5532c2 (.n 0xc6f54e309 (.n 0xc6e5d32c4 (.n 0xc6e5d22c5 (.n 0xc6e5d12c6 .e .e) .e) (.n 0xc6f54d30a .e .e)) (.n 0xc6f551306 (.n 0xc6f550307 (.n 0xc6f54f308 .e .e) .e) (.n 0xc6f552305 .e .e))) (.n 0xc6f58f2c8 (.n 0xc6f58d2ca (.n 0xc6f5542c3 (.n 0xc6f553304 .e .e) .e) (.n 0xc6f58e2c9 .e .e)) (.n 0xc6f5922c5 (.n 0xc6f5912c6 (.n 0xc6f5902c7 .e .e) .e) (.n 0xc6f5932c4 .e .e)))) (.n 0xca37974cb (.n 0xc705522c5 (.n 0xc705502c7 (.n 0xc7054f2c8 (.n 0xc7054e2c9 .e .e) .e) (.n 0xc705512c6 .e .e)) (.n 0xca37194cb (.n 0xca36da4cb (.n 0xc705532c4 .e .e) .e) (.n 0xca37584cb .e .e))) (.n 0xca388f2c7 (.n 0xca38532c3 (.n 0xca38154cb (.n 0xca37d64cb .e .e) .e) (.n 0xca388d2c9 .e .e)) (.n 0xca47574cb (.n 0xca46d94cb (.n 0xca38912c5 .e .e) .e) (.n 0xca47d54cb .e .e))))) (.n 0xca874d2c9 (.n 0xca67cd2c9 (.n 0xca57d32c3 (.n 0xca56d84cb (.n 0xca48512c5 (.n 0xca484f2c7 .e .e) .e) (.n 0xca57174cb .e .e)) (.n 0xca58112c5 (.n 0xca580f2c7 (.n 0xca580d2c9 .e .e) .e) (.n 0xca66d74cb .e .e))) (.n 0xca77532c3 (.n 0xca76d64cb (.n 0xca67d12c5 (.n 0xca67cf2c7 .e .e) .e) (.n 0xca77154cb .e .e)) (.n 0xca77912c5 (.n 0xca778f2c7 (.n 0xca778d2c9 .e .e) .e) (.n 0xca86d54cb .e .e)))) (.n 0xcab5d64cb (.n 0xca970f2c7 (.n 0xca96d32c3 (.n 0xca87512c5 (.n 0xca874f2c7 .e .e) .e) (.n 0xca970d2c9 .e .e)) (.n 0xcaa6cf2c7 (.n 0xcaa6cd2c9 (.n 0xca97112c5 .e .e) .e) (.n 0xcaa6d12c5 .e .e))) (.n 0xcab6912c5 (.n 0xcab68d2c9 (.n 0xcab6532c3 (.n 0xcab6154cb .e .e) .e) (.n 0xcab68f2c7 .e .e)) (.n 0xcac64d2c9 (.n 0xcac5d54cb .e .e) (.n 0xcac64f2c7 .e .e))))))
private def dead_5_c3 : BST :=
  (.n 0xceb653103 (.n 0xce3851142 (.n 0xcaf58f2c7 (.n 0xcae5cd2c9 (.n 0xcad60f2c7 (.n 0xcad60d2c9 (.n 0xcad5d32c3 .e .e) .e) (.n 0xcad6112c5 .e .e)) (.n 0xcaf5532c3 (.n 0xcae5d12c5 (.n 0xcae5cf2c7 .e .e) .e) (.n 0xcaf58d2c9 .e .e))) (.n 0xce36d94c2 (.n 0xcb054f2c7 (.n 0xcb054d2c9 (.n 0xcaf5912c5 .e .e) .e) (.n 0xcb05512c5 .e .e)) (.n 0xce384d242 (.n 0xce37d54c2 (.n 0xce37574c2 .e .e) .e) (.n 0xce384f1c2 .e .e)))) (.n 0xce7751142 (.n 0xce57d1142 (.n 0xce57cd242 (.n 0xce56d74c2 (.n 0xce3853103 .e .e) .e) (.n 0xce57cf1c2 .e .e)) (.n 0xce774d242 (.n 0xce76d54c2 (.n 0xce57d3103 .e .e) .e) (.n 0xce774f1c2 .e .e))) (.n 0xce96d3103 (.n 0xce96cf1c2 (.n 0xce96cd242 (.n 0xce7753103 .e .e) .e) (.n 0xce96d1142 .e .e)) (.n 0xceb64f1c2 (.n 0xceb64d242 (.n 0xceb5d54c2 .e .e) .e) (.n 0xceb651142 .e .e))))) (.n 0xd3144b142 (.n 0xd3134b283 (.n 0xcef54d242 (.n 0xced5d1142 (.n 0xced5cf1c2 (.n 0xced5cd242 .e .e) .e) (.n 0xced5d3103 .e .e)) (.n 0xcef553103 (.n 0xcef551142 (.n 0xcef54f1c2 .e .e) .e) (.n 0xd3134b242 .e .e))) (.n 0xd3138c1c5 (.n 0xd3134c244 (.n 0xd3134c205 (.n 0xd3134c1c6 .e .e) .e) (.n 0xd3138b243 .e .e)) (.n 0xd313cc1c4 (.n 0xd313cb203 (.n 0xd313cb1c2 .e .e) .e) (.n 0xd3140b1c3 .e .e)))) (.n 0xd333c7103 (.n 0xd3234b243 (.n 0xd3148b143 (.n 0xd3144c144 (.n 0xd3144b183 .e .e) .e) (.n 0xd314cb103 .e .e)) (.n 0xd33347142 (.n 0xd3244b143 (.n 0xd323cb1c3 .e .e) .e) (.n 0xd33349103 .e .e))) (.n 0xd7138b1c5 (.n 0xd7134b205 (.n 0xd7134b1c6 (.n 0xd33445103 .e .e) .e) (.n 0xd7134b244 .e .e)) (.n 0xd7144b144 (.n 0xd713cb1c4 .e .e) (.n 0xd7234b1c5 .e .e))))))
private def dead_5 : BST :=
  (.n 0xc6e5d02c7 (.n 0xc677922c5 dead_5_c0 dead_5_c1) (.n 0xcac6512c5 dead_5_c2 dead_5_c3))
private def dead_6_c0 : BST :=
  (.n 0x318dd5d3304 (.n 0x318db6922c5 (.n 0x318db652305 (.n 0x318db64e309 (.n 0x318db61550b (.n 0x318db5d650b (.n 0x318db5d550c .e .e) .e) (.n 0x318db64d30a .e .e)) (.n 0x318db650307 (.n 0x318db64f308 .e .e) (.n 0x318db651306 .e .e))) (.n 0x318db68e2c9 (.n 0x318db6542c3 (.n 0x318db653304 (.n 0x318db6532c2 .e .e) .e) (.n 0x318db68d2ca .e .e)) (.n 0x318db6902c7 (.n 0x318db68f2c8 .e .e) (.n 0x318db6912c6 .e .e)))) (.n 0x318dc6532c4 (.n 0x318dc64f2c8 (.n 0x318dc64d2ca (.n 0x318dc5d550b (.n 0x318db6932c4 .e .e) .e) (.n 0x318dc64e2c9 .e .e)) (.n 0x318dc6512c6 (.n 0x318dc6502c7 .e .e) (.n 0x318dc6522c5 .e .e))) (.n 0x318dd5d0307 (.n 0x318dd5ce309 (.n 0x318dd5cd30a .e .e) (.n 0x318dd5cf308 .e .e)) (.n 0x318dd5d2305 (.n 0x318dd5d1306 .e .e) (.n 0x318dd5d32c2 .e .e))))) (.n 0x318df54e309 (.n 0x318de5cd2ca (.n 0x318dd6102c7 (.n 0x318dd60e2c9 (.n 0x318dd60d2ca (.n 0x318dd5d42c3 .e .e) .e) (.n 0x318dd60f2c8 .e .e)) (.n 0x318dd6122c5 (.n 0x318dd6112c6 .e .e) (.n 0x318dd6132c4 .e .e))) (.n 0x318de5d12c6 (.n 0x318de5cf2c8 (.n 0x318de5ce2c9 .e .e) (.n 0x318de5d02c7 .e .e)) (.n 0x318de5d32c4 (.n 0x318de5d22c5 .e .e) (.n 0x318df54d30a .e .e)))) (.n 0x318df58e2c9 (.n 0x318df5532c2 (.n 0x318df551306 (.n 0x318df550307 (.n 0x318df54f308 .e .e) .e) (.n 0x318df552305 .e .e)) (.n 0x318df5542c3 (.n 0x318df553304 .e .e) (.n 0x318df58d2ca .e .e))) (.n 0x318df5922c5 (.n 0x318df5902c7 (.n 0x318df58f2c8 .e .e) (.n 0x318df5912c6 .e .e)) (.n 0x318e054d2ca (.n 0x318df5932c4 .e .e) (.n 0x318e054e2c9 .e .e))))))
private def dead_6_c1 : BST :=
  (.n 0x3191b6532c4 (.n 0x318e144b183 (.n 0x318e134c244 (.n 0x318e134b242 (.n 0x318e05522c5 (.n 0x318e05512c6 (.n 0x318e05502c7 .e .e) .e) (.n 0x318e05532c4 .e .e)) (.n 0x318e134c1c6 (.n 0x318e134b283 .e .e) (.n 0x318e134c205 .e .e))) (.n 0x318e13cb203 (.n 0x318e138c1c5 (.n 0x318e138b243 .e .e) (.n 0x318e13cb1c2 .e .e)) (.n 0x318e140b1c3 (.n 0x318e13cc1c4 .e .e) (.n 0x318e144b142 .e .e)))) (.n 0x318e244b144 (.n 0x318e234b205 (.n 0x318e14cb103 (.n 0x318e148b143 (.n 0x318e144c144 .e .e) .e) (.n 0x318e234b1c6 .e .e)) (.n 0x318e238b1c5 (.n 0x318e234b244 .e .e) (.n 0x318e23cb1c4 .e .e))) (.n 0x3191b64f2c8 (.n 0x3191b64d2ca (.n 0x3191b5d550b .e .e) (.n 0x3191b64e2c9 .e .e)) (.n 0x3191b6512c6 (.n 0x3191b6502c7 .e .e) (.n 0x3191b6522c5 .e .e))))) (.n 0x3192134b244 (.n 0x3191f54e2c9 (.n 0x3191d5d12c6 (.n 0x3191d5cf2c8 (.n 0x3191d5ce2c9 (.n 0x3191d5cd2ca .e .e) .e) (.n 0x3191d5d02c7 .e .e)) (.n 0x3191d5d32c4 (.n 0x3191d5d22c5 .e .e) (.n 0x3191f54d2ca .e .e))) (.n 0x3191f5522c5 (.n 0x3191f5502c7 (.n 0x3191f54f2c8 .e .e) (.n 0x3191f5512c6 .e .e)) (.n 0x3192134b1c6 (.n 0x3191f5532c4 .e .e) (.n 0x3192134b205 .e .e)))) (.n 0x3195b5d2305 (.n 0x3195b5ce309 (.n 0x3192144b144 (.n 0x319213cb1c4 (.n 0x3192138b1c5 .e .e) .e) (.n 0x3195b5cd30a .e .e)) (.n 0x3195b5d0307 (.n 0x3195b5cf308 .e .e) (.n 0x3195b5d1306 .e .e))) (.n 0x3195b60d2ca (.n 0x3195b5d3304 (.n 0x3195b5d32c2 .e .e) (.n 0x3195b5d42c3 .e .e)) (.n 0x3195b60f2c8 (.n 0x3195b60e2c9 .e .e) (.n 0x3195b6102c7 .e .e))))))
private def dead_6_c2 : BST :=
  (.n 0x3199b5cf2c8 (.n 0x3195f3cb1c2 (.n 0x3195c5d32c4 (.n 0x3195c5cf2c8 (.n 0x3195c5cd2ca (.n 0x3195b6132c4 (.n 0x3195b6122c5 .e .e) .e) (.n 0x3195c5ce2c9 .e .e)) (.n 0x3195c5d12c6 (.n 0x3195c5d02c7 .e .e) (.n 0x3195c5d22c5 .e .e))) (.n 0x3195f34c205 (.n 0x3195f34b283 (.n 0x3195f34b242 .e .e) (.n 0x3195f34c1c6 .e .e)) (.n 0x3195f38b243 (.n 0x3195f34c244 .e .e) (.n 0x3195f38c1c5 .e .e)))) (.n 0x3196034b1c6 (.n 0x3195f44b183 (.n 0x3195f40b1c3 (.n 0x3195f3cc1c4 (.n 0x3195f3cb203 .e .e) .e) (.n 0x3195f44b142 .e .e)) (.n 0x3195f48b143 (.n 0x3195f44c144 .e .e) (.n 0x3195f4cb103 .e .e))) (.n 0x319603cb1c4 (.n 0x3196034b244 (.n 0x3196034b205 .e .e) (.n 0x3196038b1c5 .e .e)) (.n 0x3199b5cd2ca (.n 0x3196044b144 .e .e) (.n 0x3199b5ce2c9 .e .e))))) (.n 0x319db5532c2 (.n 0x3199f3cb1c4 (.n 0x3199f34b1c6 (.n 0x3199b5d22c5 (.n 0x3199b5d12c6 (.n 0x3199b5d02c7 .e .e) .e) (.n 0x3199b5d32c4 .e .e)) (.n 0x3199f34b244 (.n 0x3199f34b205 .e .e) (.n 0x3199f38b1c5 .e .e))) (.n 0x319db54f308 (.n 0x319db54d30a (.n 0x3199f44b144 .e .e) (.n 0x319db54e309 .e .e)) (.n 0x319db551306 (.n 0x319db550307 .e .e) (.n 0x319db552305 .e .e)))) (.n 0x319db5932c4 (.n 0x319db58f2c8 (.n 0x319db58d2ca (.n 0x319db5542c3 (.n 0x319db553304 .e .e) .e) (.n 0x319db58e2c9 .e .e)) (.n 0x319db5912c6 (.n 0x319db5902c7 .e .e) (.n 0x319db5922c5 .e .e))) (.n 0x319dc5502c7 (.n 0x319dc54e2c9 (.n 0x319dc54d2ca .e .e) (.n 0x319dc54f2c8 .e .e)) (.n 0x319dc5522c5 (.n 0x319dc5512c6 .e .e) (.n 0x319dc5532c4 .e .e))))))
private def dead_6_c3 : BST :=
  (.n 0x31a1d44b144 (.n 0x319de34b205 (.n 0x319dd3cc1c4 (.n 0x319dd38b243 (.n 0x319dd34c205 (.n 0x319dd34c1c6 (.n 0x319dd34b283 .e .e) .e) (.n 0x319dd34c244 .e .e)) (.n 0x319dd3cb1c2 (.n 0x319dd38c1c5 .e .e) (.n 0x319dd3cb203 .e .e))) (.n 0x319dd44c144 (.n 0x319dd44b142 (.n 0x319dd40b1c3 .e .e) (.n 0x319dd44b183 .e .e)) (.n 0x319dd4cb103 (.n 0x319dd48b143 .e .e) (.n 0x319de34b1c6 .e .e)))) (.n 0x31a1b5512c6 (.n 0x31a1b54d2ca (.n 0x319de3cb1c4 (.n 0x319de38b1c5 (.n 0x319de34b244 .e .e) .e) (.n 0x319de44b144 .e .e)) (.n 0x31a1b54f2c8 (.n 0x31a1b54e2c9 .e .e) (.n 0x31a1b5502c7 .e .e))) (.n 0x31a1d34b205 (.n 0x31a1b5532c4 (.n 0x31a1b5522c5 .e .e) (.n 0x31a1d34b1c6 .e .e)) (.n 0x31a1d38b1c5 (.n 0x31a1d34b244 .e .e) (.n 0x31a1d3cb1c4 .e .e))))) (.n 0x31a5c34b1c6 (.n 0x31a5b3cb203 (.n 0x31a5b34c244 (.n 0x31a5b34c1c6 (.n 0x31a5b34b283 (.n 0x31a5b34b242 .e .e) .e) (.n 0x31a5b34c205 .e .e)) (.n 0x31a5b38c1c5 (.n 0x31a5b38b243 .e .e) (.n 0x31a5b3cb1c2 .e .e))) (.n 0x31a5b44b183 (.n 0x31a5b40b1c3 (.n 0x31a5b3cc1c4 .e .e) (.n 0x31a5b44b142 .e .e)) (.n 0x31a5b48b143 (.n 0x31a5b44c144 .e .e) (.n 0x31a5b4cb103 .e .e)))) (.n 0x31a9b38b1c5 (.n 0x31a5c44b144 (.n 0x31a5c38b1c5 (.n 0x31a5c34b244 (.n 0x31a5c34b205 .e .e) .e) (.n 0x31a5c3cb1c4 .e .e)) (.n 0x31a9b34b205 (.n 0x31a9b34b1c6 .e .e) (.n 0x31a9b34b244 .e .e))) (.n 0x31ad754e309 (.n 0x31a9b44b144 (.n 0x31a9b3cb1c4 .e .e) (.n 0x31ad754d30a .e .e)) (.n 0x31ad7550307 (.n 0x31ad754f308 .e .e) (.n 0x31ad7551306 .e .e))))))
private def dead_6_c4 : BST :=
  (.n 0x31ada34b1c6 (.n 0x31ad85532c4 (.n 0x31ad75922c5 (.n 0x31ad758e2c9 (.n 0x31ad75542c3 (.n 0x31ad7553304 (.n 0x31ad75532c2 .e .e) .e) (.n 0x31ad758d2ca .e .e)) (.n 0x31ad75902c7 (.n 0x31ad758f2c8 .e .e) (.n 0x31ad75912c6 .e .e))) (.n 0x31ad854f2c8 (.n 0x31ad854d2ca (.n 0x31ad75932c4 .e .e) (.n 0x31ad854e2c9 .e .e)) (.n 0x31ad85512c6 (.n 0x31ad85502c7 .e .e) (.n 0x31ad85522c5 .e .e)))) (.n 0x31ad93cb203 (.n 0x31ad934c244 (.n 0x31ad934c1c6 (.n 0x31ad934b283 (.n 0x31ad934b242 .e .e) .e) (.n 0x31ad934c205 .e .e)) (.n 0x31ad938c1c5 (.n 0x31ad938b243 .e .e) (.n 0x31ad93cb1c2 .e .e))) (.n 0x31ad944b183 (.n 0x31ad940b1c3 (.n 0x31ad93cc1c4 .e .e) (.n 0x31ad944b142 .e .e)) (.n 0x31ad948b143 (.n 0x31ad944c144 .e .e) (.n 0x31ad94cb103 .e .e))))) (.n 0x31b193cb1c4 (.n 0x31b175502c7 (.n 0x31ada44b144 (.n 0x31ada38b1c5 (.n 0x31ada34b244 (.n 0x31ada34b205 .e .e) .e) (.n 0x31ada3cb1c4 .e .e)) (.n 0x31b1754e2c9 (.n 0x31b1754d2ca .e .e) (.n 0x31b1754f2c8 .e .e))) (.n 0x31b1934b1c6 (.n 0x31b175522c5 (.n 0x31b175512c6 .e .e) (.n 0x31b175532c4 .e .e)) (.n 0x31b1934b244 (.n 0x31b1934b205 .e .e) (.n 0x31b1938b1c5 .e .e)))) (.n 0x31b573cb1c2 (.n 0x31b5734c205 (.n 0x31b5734b283 (.n 0x31b5734b242 (.n 0x31b1944b144 .e .e) .e) (.n 0x31b5734c1c6 .e .e)) (.n 0x31b5738b243 (.n 0x31b5734c244 .e .e) (.n 0x31b5738c1c5 .e .e))) (.n 0x31b5744b142 (.n 0x31b573cc1c4 (.n 0x31b573cb203 .e .e) (.n 0x31b5740b1c3 .e .e)) (.n 0x31b5744c144 (.n 0x31b5744b183 .e .e) (.n 0x31b5748b143 .e .e))))))
private def dead_6_c5 : BST :=
  (.n 0x31bd644b144 (.n 0x31bd534c244 (.n 0x31b9734b244 (.n 0x31b583cb1c4 (.n 0x31b5834b244 (.n 0x31b5834b205 (.n 0x31b5834b1c6 .e .e) .e) (.n 0x31b5838b1c5 .e .e)) (.n 0x31b9734b1c6 (.n 0x31b5844b144 .e .e) (.n 0x31b9734b205 .e .e))) (.n 0x31bd534b242 (.n 0x31b973cb1c4 (.n 0x31b9738b1c5 .e .e) (.n 0x31b9744b144 .e .e)) (.n 0x31bd534c1c6 (.n 0x31bd534b283 .e .e) (.n 0x31bd534c205 .e .e)))) (.n 0x31bd544c144 (.n 0x31bd53cc1c4 (.n 0x31bd53cb1c2 (.n 0x31bd538c1c5 (.n 0x31bd538b243 .e .e) .e) (.n 0x31bd53cb203 .e .e)) (.n 0x31bd544b142 (.n 0x31bd540b1c3 .e .e) (.n 0x31bd544b183 .e .e))) (.n 0x31bd634b205 (.n 0x31bd54cb103 (.n 0x31bd548b143 .e .e) (.n 0x31bd634b1c6 .e .e)) (.n 0x31bd638b1c5 (.n 0x31bd634b244 .e .e) (.n 0x31bd63cb1c4 .e .e))))) (.n 0x328dd5d32c3 (.n 0x328db6532c3 (.n 0x31c153cb1c4 (.n 0x31c1534b244 (.n 0x31c1534b205 (.n 0x31c1534b1c6 .e .e) .e) (.n 0x31c1538b1c5 .e .e)) (.n 0x328db5d64cb (.n 0x31c1544b144 .e .e) (.n 0x328db6154cb .e .e))) (.n 0x328dc5d54cb (.n 0x328db68f2c7 (.n 0x328db68d2c9 .e .e) (.n 0x328db6912c5 .e .e)) (.n 0x328dc64f2c7 (.n 0x328dc64d2c9 .e .e) (.n 0x328dc6512c5 .e .e)))) (.n 0x328df58f2c7 (.n 0x328de5cf2c7 (.n 0x328dd6112c5 (.n 0x328dd60f2c7 (.n 0x328dd60d2c9 .e .e) .e) (.n 0x328de5cd2c9 .e .e)) (.n 0x328df5532c3 (.n 0x328de5d12c5 .e .e) (.n 0x328df58d2c9 .e .e))) (.n 0x328e05512c5 (.n 0x328e054d2c9 (.n 0x328df5912c5 .e .e) (.n 0x328e054f2c7 .e .e)) (.n 0x328e13cb1c3 (.n 0x328e134b243 .e .e) (.n 0x328e144b143 .e .e))))))
private def dead_6_c6 : BST :=
  (.n 0x329dd34b243 (.n 0x3295c5cf2c7 (.n 0x3291f54f2c7 (.n 0x3291d5cd2c9 (.n 0x3291b64f2c7 (.n 0x3291b64d2c9 (.n 0x3291b5d54cb .e .e) .e) (.n 0x3291b6512c5 .e .e)) (.n 0x3291d5d12c5 (.n 0x3291d5cf2c7 .e .e) (.n 0x3291f54d2c9 .e .e))) (.n 0x3295b60d2c9 (.n 0x3292134b1c5 (.n 0x3291f5512c5 .e .e) (.n 0x3295b5d32c3 .e .e)) (.n 0x3295b6112c5 (.n 0x3295b60f2c7 .e .e) (.n 0x3295c5cd2c9 .e .e)))) (.n 0x3299f34b1c5 (.n 0x3296034b1c5 (.n 0x3295f3cb1c3 (.n 0x3295f34b243 (.n 0x3295c5d12c5 .e .e) .e) (.n 0x3295f44b143 .e .e)) (.n 0x3299b5cf2c7 (.n 0x3299b5cd2c9 .e .e) (.n 0x3299b5d12c5 .e .e))) (.n 0x329db5912c5 (.n 0x329db58d2c9 (.n 0x329db5532c3 .e .e) (.n 0x329db58f2c7 .e .e)) (.n 0x329dc54f2c7 (.n 0x329dc54d2c9 .e .e) (.n 0x329dc5512c5 .e .e))))) (.n 0x32ad854d2c9 (.n 0x32a5b3cb1c3 (.n 0x32a1b54f2c7 (.n 0x329de34b1c5 (.n 0x329dd44b143 (.n 0x329dd3cb1c3 .e .e) .e) (.n 0x32a1b54d2c9 .e .e)) (.n 0x32a1d34b1c5 (.n 0x32a1b5512c5 .e .e) (.n 0x32a5b34b243 .e .e))) (.n 0x32ad75532c3 (.n 0x32a5c34b1c5 (.n 0x32a5b44b143 .e .e) (.n 0x32a9b34b1c5 .e .e)) (.n 0x32ad758f2c7 (.n 0x32ad758d2c9 .e .e) (.n 0x32ad75912c5 .e .e)))) (.n 0x32b175512c5 (.n 0x32ad944b143 (.n 0x32ad934b243 (.n 0x32ad85512c5 (.n 0x32ad854f2c7 .e .e) .e) (.n 0x32ad93cb1c3 .e .e)) (.n 0x32b1754d2c9 (.n 0x32ada34b1c5 .e .e) (.n 0x32b1754f2c7 .e .e))) (.n 0x32b5744b143 (.n 0x32b5734b243 (.n 0x32b1934b1c5 .e .e) (.n 0x32b573cb1c3 .e .e)) (.n 0x32b9734b1c5 (.n 0x32b5834b1c5 .e .e) (.n 0x32bd534b243 .e .e))))))
private def dead_6_c7 : BST :=
  (.n 0x339dd349103 (.n 0x338e1347142 (.n 0x338dd5cd242 (.n 0x338db64d242 (.n 0x32c1534b1c5 (.n 0x32bd634b1c5 (.n 0x32bd544b143 .e .e) .e) (.n 0x338db5d54c2 .e .e)) (.n 0x338db651142 (.n 0x338db64f1c2 .e .e) (.n 0x338db653103 .e .e))) (.n 0x338df54d242 (.n 0x338dd5d1142 (.n 0x338dd5cf1c2 .e .e) (.n 0x338dd5d3103 .e .e)) (.n 0x338df551142 (.n 0x338df54f1c2 .e .e) (.n 0x338df553103 .e .e)))) (.n 0x3395f349103 (.n 0x3395b5cf1c2 (.n 0x338e1445103 (.n 0x338e13c7103 (.n 0x338e1349103 .e .e) .e) (.n 0x3395b5cd242 .e .e)) (.n 0x3395b5d3103 (.n 0x3395b5d1142 .e .e) (.n 0x3395f347142 .e .e))) (.n 0x339db54f1c2 (.n 0x3395f445103 (.n 0x3395f3c7103 .e .e) (.n 0x339db54d242 .e .e)) (.n 0x339db553103 (.n 0x339db551142 .e .e) (.n 0x339dd347142 .e .e))))) (.n 0x33b573c7103 (.n 0x33ad7551142 (.n 0x33a5b3c7103 (.n 0x33a5b347142 (.n 0x339dd445103 (.n 0x339dd3c7103 .e .e) .e) (.n 0x33a5b349103 .e .e)) (.n 0x33ad754d242 (.n 0x33a5b445103 .e .e) (.n 0x33ad754f1c2 .e .e))) (.n 0x33ad93c7103 (.n 0x33ad9347142 (.n 0x33ad7553103 .e .e) (.n 0x33ad9349103 .e .e)) (.n 0x33b57347142 (.n 0x33ad9445103 .e .e) (.n 0x33b57349103 .e .e)))) (.n 0x34c4d2c9103 (.n 0x33bd5445103 (.n 0x33bd5349103 (.n 0x33bd5347142 (.n 0x33b57445103 .e .e) .e) (.n 0x33bd53c7103 .e .e)) (.n 0x34c4d2c7183 (.n 0x34c4d2c7142 .e .e) (.n 0x34c4d2c8143 .e .e))) (.n 0x34c512c5103 (.n 0x34c4e2c7143 (.n 0x34c4d307144 .e .e) (.n 0x34c4f2c7103 .e .e)) (.n 0x34ccd1c5103 (.n 0x34c8d2c7143 .e .e) (.n 0x35c4d2c7144 .e .e))))))
private def dead_6 : BST :=
  (.n 0x31ad7552305 (.n 0x3195b6112c6 (.n 0x318e054f2c8 dead_6_c0 dead_6_c1) (.n 0x319dd34b242 dead_6_c2 dead_6_c3)) (.n 0x328e234b1c5 (.n 0x31b574cb103 dead_6_c4 dead_6_c5) (.n 0x32bd53cb1c3 dead_6_c6 dead_6_c7)))
private def dead_7_c0 : BST :=
  (.n 0xc637175522c5 (.n 0xc636d934c1c6 (.n 0xc636d75902c7 (.n 0xc636d75532c2 (.n 0xc636d7550307 (.n 0xc636d754e309 (.n 0xc636d754d30a .e .e) (.n 0xc636d754f308 .e .e)) (.n 0xc636d7552305 (.n 0xc636d7551306 .e .e) .e)) (.n 0xc636d758d2ca (.n 0xc636d75542c3 (.n 0xc636d7553304 .e .e) .e) (.n 0xc636d758f2c8 (.n 0xc636d758e2c9 .e .e) .e))) (.n 0xc636d85502c7 (.n 0xc636d854d2ca (.n 0xc636d75922c5 (.n 0xc636d75912c6 .e .e) (.n 0xc636d75932c4 .e .e)) (.n 0xc636d854f2c8 (.n 0xc636d854e2c9 .e .e) .e)) (.n 0xc636d85532c4 (.n 0xc636d85522c5 (.n 0xc636d85512c6 .e .e) .e) (.n 0xc636d934b283 (.n 0xc636d934b242 .e .e) .e)))) (.n 0xc636d94cb103 (.n 0xc636d93cc1c4 (.n 0xc636d938c1c5 (.n 0xc636d934c244 (.n 0xc636d934c205 .e .e) (.n 0xc636d938b243 .e .e)) (.n 0xc636d93cb203 (.n 0xc636d93cb1c2 .e .e) .e)) (.n 0xc636d944b183 (.n 0xc636d944b142 (.n 0xc636d940b1c3 .e .e) .e) (.n 0xc636d948b143 (.n 0xc636d944c144 .e .e) .e))) (.n 0xc636da44b144 (.n 0xc636da34b244 (.n 0xc636da34b205 (.n 0xc636da34b1c6 .e .e) .e) (.n 0xc636da3cb1c4 (.n 0xc636da38b1c5 .e .e) .e)) (.n 0xc6371754f2c8 (.n 0xc6371754e2c9 (.n 0xc6371754d2ca .e .e) .e) (.n 0xc637175512c6 (.n 0xc637175502c7 .e .e) .e))))) (.n 0xc6375834b205 (.n 0xc6375738b243 (.n 0xc6371944b144 (.n 0xc6371934b244 (.n 0xc6371934b1c6 (.n 0xc637175532c4 .e .e) (.n 0xc6371934b205 .e .e)) (.n 0xc637193cb1c4 (.n 0xc6371938b1c5 .e .e) .e)) (.n 0xc6375734c1c6 (.n 0xc6375734b283 (.n 0xc6375734b242 .e .e) .e) (.n 0xc6375734c244 (.n 0xc6375734c205 .e .e) .e))) (.n 0xc6375744b142 (.n 0xc637573cb203 (.n 0xc637573cb1c2 (.n 0xc6375738c1c5 .e .e) .e) (.n 0xc6375740b1c3 (.n 0xc637573cc1c4 .e .e) .e)) (.n 0xc6375748b143 (.n 0xc6375744c144 (.n 0xc6375744b183 .e .e) .e) (.n 0xc6375834b1c6 (.n 0xc637574cb103 .e .e) .e)))) (.n 0xc637d534c1c6 (.n 0xc6379734b244 (.n 0xc6375844b144 (.n 0xc6375838b1c5 (.n 0xc6375834b244 .e .e) (.n 0xc637583cb1c4 .e .e)) (.n 0xc6379734b205 (.n 0xc6379734b1c6 .e .e) .e)) (.n 0xc6379744b144 (.n 0xc637973cb1c4 (.n 0xc6379738b1c5 .e .e) .e) (.n 0xc637d534b283 (.n 0xc637d534b242 .e .e) .e))) (.n 0xc637d53cb203 (.n 0xc637d538b243 (.n 0xc637d534c244 (.n 0xc637d534c205 .e .e) .e) (.n 0xc637d53cb1c2 (.n 0xc637d538c1c5 .e .e) .e)) (.n 0xc637d544b142 (.n 0xc637d540b1c3 (.n 0xc637d53cc1c4 .e .e) .e) (.n 0xc637d544c144 (.n 0xc637d544b183 .e .e) .e))))))
private def dead_7_c1 : BST :=
  (.n 0xc656d734c1c6 (.n 0xc646d75502c7 (.n 0xc6381544b144 (.n 0xc637d644b144 (.n 0xc637d634b244 (.n 0xc637d634b1c6 (.n 0xc637d54cb103 .e .e) (.n 0xc637d634b205 .e .e)) (.n 0xc637d63cb1c4 (.n 0xc637d638b1c5 .e .e) .e)) (.n 0xc6381534b244 (.n 0xc6381534b205 (.n 0xc6381534b1c6 .e .e) .e) (.n 0xc638153cb1c4 (.n 0xc6381538b1c5 .e .e) .e))) (.n 0xc6384f2c7103 (.n 0xc6384d2c9103 (.n 0xc6384d2c7183 (.n 0xc6384d2c7142 .e .e) (.n 0xc6384d2c8143 .e .e)) (.n 0xc6384e2c7143 (.n 0xc6384d307144 .e .e) .e)) (.n 0xc646d754d2ca (.n 0xc6388d2c7144 (.n 0xc638512c5103 .e .e) .e) (.n 0xc646d754f2c8 (.n 0xc646d754e2c9 .e .e) .e)))) (.n 0xc6475738b1c5 (.n 0xc646d938b1c5 (.n 0xc646d934b1c6 (.n 0xc646d75522c5 (.n 0xc646d75512c6 .e .e) (.n 0xc646d75532c4 .e .e)) (.n 0xc646d934b244 (.n 0xc646d934b205 .e .e) .e)) (.n 0xc6475734b1c6 (.n 0xc646d944b144 (.n 0xc646d93cb1c4 .e .e) .e) (.n 0xc6475734b244 (.n 0xc6475734b205 .e .e) .e))) (.n 0xc647d538b1c5 (.n 0xc647d534b1c6 (.n 0xc6475744b144 (.n 0xc647573cb1c4 .e .e) .e) (.n 0xc647d534b244 (.n 0xc647d534b205 .e .e) .e)) (.n 0xc6484d2c7144 (.n 0xc647d544b144 (.n 0xc647d53cb1c4 .e .e) .e) (.n 0xc656d734b283 (.n 0xc656d734b242 .e .e) .e))))) (.n 0xc6571744b144 (.n 0xc656d74cb103 (.n 0xc656d73cc1c4 (.n 0xc656d738c1c5 (.n 0xc656d734c244 (.n 0xc656d734c205 .e .e) (.n 0xc656d738b243 .e .e)) (.n 0xc656d73cb203 (.n 0xc656d73cb1c2 .e .e) .e)) (.n 0xc656d744b183 (.n 0xc656d744b142 (.n 0xc656d740b1c3 .e .e) .e) (.n 0xc656d748b143 (.n 0xc656d744c144 .e .e) .e))) (.n 0xc656d844b144 (.n 0xc656d834b244 (.n 0xc656d834b205 (.n 0xc656d834b1c6 .e .e) .e) (.n 0xc656d83cb1c4 (.n 0xc656d838b1c5 .e .e) .e)) (.n 0xc6571734b244 (.n 0xc6571734b205 (.n 0xc6571734b1c6 .e .e) .e) (.n 0xc657173cb1c4 (.n 0xc6571738b1c5 .e .e) .e)))) (.n 0xc666d738b1c5 (.n 0xc657cf2c7103 (.n 0xc657cd2c9103 (.n 0xc657cd2c7183 (.n 0xc657cd2c7142 .e .e) (.n 0xc657cd2c8143 .e .e)) (.n 0xc657ce2c7143 (.n 0xc657cd307144 .e .e) .e)) (.n 0xc666d734b1c6 (.n 0xc6580d2c7144 (.n 0xc657d12c5103 .e .e) .e) (.n 0xc666d734b244 (.n 0xc666d734b205 .e .e) .e))) (.n 0xc676d534c1c6 (.n 0xc667cd2c7144 (.n 0xc666d744b144 (.n 0xc666d73cb1c4 .e .e) .e) (.n 0xc676d534b283 (.n 0xc676d534b242 .e .e) .e)) (.n 0xc676d538b243 (.n 0xc676d534c244 (.n 0xc676d534c205 .e .e) .e) (.n 0xc676d53cb1c2 (.n 0xc676d538c1c5 .e .e) .e))))))
private def dead_7_c2 : BST :=
  (.n 0xc6b5d538b243 (.n 0xc6774f2c7103 (.n 0xc676d644b144 (.n 0xc676d54cb103 (.n 0xc676d544b183 (.n 0xc676d540b1c3 (.n 0xc676d53cc1c4 .e .e) (.n 0xc676d544b142 .e .e)) (.n 0xc676d548b143 (.n 0xc676d544c144 .e .e) .e)) (.n 0xc676d634b244 (.n 0xc676d634b205 (.n 0xc676d634b1c6 .e .e) .e) (.n 0xc676d63cb1c4 (.n 0xc676d638b1c5 .e .e) .e))) (.n 0xc6774d2c7142 (.n 0xc6771538b1c5 (.n 0xc6771534b205 (.n 0xc6771534b1c6 .e .e) (.n 0xc6771534b244 .e .e)) (.n 0xc6771544b144 (.n 0xc677153cb1c4 .e .e) .e)) (.n 0xc6774d2c9103 (.n 0xc6774d2c8143 (.n 0xc6774d2c7183 .e .e) .e) (.n 0xc6774e2c7143 (.n 0xc6774d307144 .e .e) .e)))) (.n 0xc696cd2c9103 (.n 0xc686d53cb1c4 (.n 0xc686d534b205 (.n 0xc6778d2c7144 (.n 0xc677512c5103 .e .e) (.n 0xc686d534b1c6 .e .e)) (.n 0xc686d538b1c5 (.n 0xc686d534b244 .e .e) .e)) (.n 0xc696cd2c7142 (.n 0xc6874d2c7144 (.n 0xc686d544b144 .e .e) .e) (.n 0xc696cd2c8143 (.n 0xc696cd2c7183 .e .e) .e))) (.n 0xc6a6cd2c7144 (.n 0xc696cf2c7103 (.n 0xc696ce2c7143 (.n 0xc696cd307144 .e .e) .e) (.n 0xc6970d2c7144 (.n 0xc696d12c5103 .e .e) .e)) (.n 0xc6b5d534c1c6 (.n 0xc6b5d534b283 (.n 0xc6b5d534b242 .e .e) .e) (.n 0xc6b5d534c244 (.n 0xc6b5d534c205 .e .e) .e))))) (.n 0xc6b64d2c8143 (.n 0xc6b5d634b244 (.n 0xc6b5d544b183 (.n 0xc6b5d53cc1c4 (.n 0xc6b5d53cb1c2 (.n 0xc6b5d538c1c5 .e .e) (.n 0xc6b5d53cb203 .e .e)) (.n 0xc6b5d544b142 (.n 0xc6b5d540b1c3 .e .e) .e)) (.n 0xc6b5d54cb103 (.n 0xc6b5d548b143 (.n 0xc6b5d544c144 .e .e) .e) (.n 0xc6b5d634b205 (.n 0xc6b5d634b1c6 .e .e) .e))) (.n 0xc6b61534b244 (.n 0xc6b5d644b144 (.n 0xc6b5d63cb1c4 (.n 0xc6b5d638b1c5 .e .e) .e) (.n 0xc6b61534b205 (.n 0xc6b61534b1c6 .e .e) .e)) (.n 0xc6b61544b144 (.n 0xc6b6153cb1c4 (.n 0xc6b61538b1c5 .e .e) .e) (.n 0xc6b64d2c7183 (.n 0xc6b64d2c7142 .e .e) .e)))) (.n 0xc6c64d2c7144 (.n 0xc6c5d534b1c6 (.n 0xc6b64f2c7103 (.n 0xc6b64d307144 (.n 0xc6b64d2c9103 .e .e) (.n 0xc6b64e2c7143 .e .e)) (.n 0xc6b68d2c7144 (.n 0xc6b6512c5103 .e .e) .e)) (.n 0xc6c5d538b1c5 (.n 0xc6c5d534b244 (.n 0xc6c5d534b205 .e .e) .e) (.n 0xc6c5d544b144 (.n 0xc6c5d53cb1c4 .e .e) .e))) (.n 0xc6d5ce2c7143 (.n 0xc6d5cd2c8143 (.n 0xc6d5cd2c7183 (.n 0xc6d5cd2c7142 .e .e) .e) (.n 0xc6d5cd307144 (.n 0xc6d5cd2c9103 .e .e) .e)) (.n 0xc6d60d2c7144 (.n 0xc6d5d12c5103 (.n 0xc6d5cf2c7103 .e .e) .e) (.n 0xc6f54d2c7142 (.n 0xc6e5cd2c7144 .e .e) .e))))))
private def dead_7_c3 : BST :=
  (.n 0xca76d634b1c5 (.n 0xca375744b143 (.n 0xca36d854d2c9 (.n 0xc6f58d2c7144 (.n 0xc6f54e2c7143 (.n 0xc6f54d2c9103 (.n 0xc6f54d2c8143 .e .e) (.n 0xc6f54d307144 .e .e)) (.n 0xc6f5512c5103 (.n 0xc6f54f2c7103 .e .e) .e)) (.n 0xca36d758d2c9 (.n 0xca36d75532c3 (.n 0xc7054d2c7144 .e .e) .e) (.n 0xca36d75912c5 (.n 0xca36d758f2c7 .e .e) .e))) (.n 0xca371754d2c9 (.n 0xca36d93cb1c3 (.n 0xca36d85512c5 (.n 0xca36d854f2c7 .e .e) (.n 0xca36d934b243 .e .e)) (.n 0xca36da34b1c5 (.n 0xca36d944b143 .e .e) .e)) (.n 0xca371934b1c5 (.n 0xca37175512c5 (.n 0xca371754f2c7 .e .e) .e) (.n 0xca37573cb1c3 (.n 0xca375734b243 .e .e) .e)))) (.n 0xca475734b1c5 (.n 0xca381534b1c5 (.n 0xca37d53cb1c3 (.n 0xca379734b1c5 (.n 0xca375834b1c5 .e .e) (.n 0xca37d534b243 .e .e)) (.n 0xca37d634b1c5 (.n 0xca37d544b143 .e .e) .e)) (.n 0xca46d754f2c7 (.n 0xca46d754d2c9 (.n 0xca384d2c7143 .e .e) .e) (.n 0xca46d934b1c5 (.n 0xca46d75512c5 .e .e) .e))) (.n 0xca571734b1c5 (.n 0xca56d73cb1c3 (.n 0xca56d734b243 (.n 0xca47d534b1c5 .e .e) .e) (.n 0xca56d834b1c5 (.n 0xca56d744b143 .e .e) .e)) (.n 0xca76d534b243 (.n 0xca66d734b1c5 (.n 0xca57cd2c7143 .e .e) .e) (.n 0xca76d544b143 (.n 0xca76d53cb1c3 .e .e) .e))))) (.n 0xce3757445103 (.n 0xcaf54d2c7143 (.n 0xcab5d544b143 (.n 0xca96cd2c7143 (.n 0xca774d2c7143 (.n 0xca771534b1c5 .e .e) (.n 0xca86d534b1c5 .e .e)) (.n 0xcab5d53cb1c3 (.n 0xcab5d534b243 .e .e) .e)) (.n 0xcab64d2c7143 (.n 0xcab61534b1c5 (.n 0xcab5d634b1c5 .e .e) .e) (.n 0xcad5cd2c7143 (.n 0xcac5d534b1c5 .e .e) .e))) (.n 0xce36d9349103 (.n 0xce36d7551142 (.n 0xce36d754f1c2 (.n 0xce36d754d242 .e .e) .e) (.n 0xce36d9347142 (.n 0xce36d7553103 .e .e) .e)) (.n 0xce3757347142 (.n 0xce36d9445103 (.n 0xce36d93c7103 .e .e) .e) (.n 0xce37573c7103 (.n 0xce3757349103 .e .e) .e)))) (.n 0xce76d53c7103 (.n 0xce56d7349103 (.n 0xce37d5445103 (.n 0xce37d5349103 (.n 0xce37d5347142 .e .e) (.n 0xce37d53c7103 .e .e)) (.n 0xce56d7347142 (.n 0xce384d1c5103 .e .e) .e)) (.n 0xce57cd1c5103 (.n 0xce56d7445103 (.n 0xce56d73c7103 .e .e) .e) (.n 0xce76d5349103 (.n 0xce76d5347142 .e .e) .e))) (.n 0xceb5d53c7103 (.n 0xce96cd1c5103 (.n 0xce774d1c5103 (.n 0xce76d5445103 .e .e) .e) (.n 0xceb5d5349103 (.n 0xceb5d5347142 .e .e) .e)) (.n 0xced5cd1c5103 (.n 0xceb64d1c5103 (.n 0xceb5d5445103 .e .e) .e) (.n 0xd3134b1c5103 (.n 0xcef54d1c5103 .e .e) .e))))))
private def dead_7 : BST :=
  (.n 0xc676d53cb203 (.n 0xc637d548b143 dead_7_c0 dead_7_c1) (.n 0xc6f54d2c7183 dead_7_c2 dead_7_c3))
private def dead_8_c0 : BST :=
  (.n 0x318db64f2c7103 (.n 0x318db5d634b205 (.n 0x318db5d53cb203 (.n 0x318db5d534c244 (.n 0x318db5d534c1c6 (.n 0x318db5d534b283 (.n 0x318db5d534b242 .e .e) .e) (.n 0x318db5d534c205 .e .e)) (.n 0x318db5d538c1c5 (.n 0x318db5d538b243 .e .e) (.n 0x318db5d53cb1c2 .e .e))) (.n 0x318db5d544c144 (.n 0x318db5d544b142 (.n 0x318db5d540b1c3 (.n 0x318db5d53cc1c4 .e .e) .e) (.n 0x318db5d544b183 .e .e)) (.n 0x318db5d54cb103 (.n 0x318db5d548b143 .e .e) (.n 0x318db5d634b1c6 .e .e)))) (.n 0x318db6153cb1c4 (.n 0x318db61534b1c6 (.n 0x318db5d63cb1c4 (.n 0x318db5d638b1c5 (.n 0x318db5d634b244 .e .e) .e) (.n 0x318db5d644b144 .e .e)) (.n 0x318db61534b244 (.n 0x318db61534b205 .e .e) (.n 0x318db61538b1c5 .e .e))) (.n 0x318db64d2c8143 (.n 0x318db64d2c7142 (.n 0x318db61544b144 .e .e) (.n 0x318db64d2c7183 .e .e)) (.n 0x318db64d307144 (.n 0x318db64d2c9103 .e .e) (.n 0x318db64e2c7143 .e .e))))) (.n 0x318dd5d12c5103 (.n 0x318dc64d2c7144 (.n 0x318dc5d534b244 (.n 0x318dc5d534b1c6 (.n 0x318db68d2c7144 (.n 0x318db6512c5103 .e .e) .e) (.n 0x318dc5d534b205 .e .e)) (.n 0x318dc5d53cb1c4 (.n 0x318dc5d538b1c5 .e .e) (.n 0x318dc5d544b144 .e .e))) (.n 0x318dd5cd2c9103 (.n 0x318dd5cd2c7183 (.n 0x318dd5cd2c7142 .e .e) (.n 0x318dd5cd2c8143 .e .e)) (.n 0x318dd5ce2c7143 (.n 0x318dd5cd307144 .e .e) (.n 0x318dd5cf2c7103 .e .e)))) (.n 0x318df54f2c7103 (.n 0x318df54d2c8143 (.n 0x318df54d2c7142 (.n 0x318de5cd2c7144 (.n 0x318dd60d2c7144 .e .e) .e) (.n 0x318df54d2c7183 .e .e)) (.n 0x318df54d307144 (.n 0x318df54d2c9103 .e .e) (.n 0x318df54e2c7143 .e .e))) (.n 0x318e134b1c5103 (.n 0x318df58d2c7144 (.n 0x318df5512c5103 .e .e) (.n 0x318e054d2c7144 .e .e)) (.n 0x3191b5d534b205 (.n 0x3191b5d534b1c6 .e .e) (.n 0x3191b5d534b244 .e .e))))))
private def dead_8_c1 : BST :=
  (.n 0x31ad754d2c9103 (.n 0x3199b5cd2c7144 (.n 0x3195b5cd2c9103 (.n 0x3191f54d2c7144 (.n 0x3191b64d2c7144 (.n 0x3191b5d544b144 (.n 0x3191b5d53cb1c4 .e .e) .e) (.n 0x3191d5cd2c7144 .e .e)) (.n 0x3195b5cd2c7183 (.n 0x3195b5cd2c7142 .e .e) (.n 0x3195b5cd2c8143 .e .e))) (.n 0x3195b5d12c5103 (.n 0x3195b5ce2c7143 (.n 0x3195b5cd307144 .e .e) (.n 0x3195b5cf2c7103 .e .e)) (.n 0x3195c5cd2c7144 (.n 0x3195b60d2c7144 .e .e) (.n 0x3195f34b1c5103 .e .e)))) (.n 0x319db58d2c7144 (.n 0x319db54d307144 (.n 0x319db54d2c8143 (.n 0x319db54d2c7183 (.n 0x319db54d2c7142 .e .e) .e) (.n 0x319db54d2c9103 .e .e)) (.n 0x319db54f2c7103 (.n 0x319db54e2c7143 .e .e) (.n 0x319db5512c5103 .e .e))) (.n 0x31a5b34b1c5103 (.n 0x319dd34b1c5103 (.n 0x319dc54d2c7144 .e .e) (.n 0x31a1b54d2c7144 .e .e)) (.n 0x31ad754d2c7183 (.n 0x31ad754d2c7142 .e .e) (.n 0x31ad754d2c8143 .e .e))))) (.n 0x328dc5d534b1c5 (.n 0x31b5734b1c5103 (.n 0x31ad758d2c7144 (.n 0x31ad754f2c7103 (.n 0x31ad754e2c7143 (.n 0x31ad754d307144 .e .e) .e) (.n 0x31ad75512c5103 .e .e)) (.n 0x31ad934b1c5103 (.n 0x31ad854d2c7144 .e .e) (.n 0x31b1754d2c7144 .e .e))) (.n 0x328db5d544b143 (.n 0x328db5d534b243 (.n 0x31bd534b1c5103 .e .e) (.n 0x328db5d53cb1c3 .e .e)) (.n 0x328db61534b1c5 (.n 0x328db5d634b1c5 .e .e) (.n 0x328db64d2c7143 .e .e)))) (.n 0x338db5d53c7103 (.n 0x329db54d2c7143 (.n 0x3291b5d534b1c5 (.n 0x328df54d2c7143 (.n 0x328dd5cd2c7143 .e .e) .e) (.n 0x3295b5cd2c7143 .e .e)) (.n 0x338db5d5347142 (.n 0x32ad754d2c7143 .e .e) (.n 0x338db5d5349103 .e .e))) (.n 0x338df54d1c5103 (.n 0x338db64d1c5103 (.n 0x338db5d5445103 .e .e) (.n 0x338dd5cd1c5103 .e .e)) (.n 0x339db54d1c5103 (.n 0x3395b5cd1c5103 .e .e) (.n 0x33ad754d1c5103 .e .e))))))
private def dead_8 : BST :=
  (.n 0x3191b5d538b1c5 dead_8_c0 dead_8_c1)
private def dead_9 : BST :=
  (.n 0xc636d934b1c5103 (.n 0xc636d754e2c7143 (.n 0xc636d754d2c8143 (.n 0xc636d754d2c7183 (.n 0xc636d754d2c7142 .e .e) .e) (.n 0xc636d754d307144 (.n 0xc636d754d2c9103 .e .e) .e)) (.n 0xc636d758d2c7144 (.n 0xc636d75512c5103 (.n 0xc636d754f2c7103 .e .e) .e) (.n 0xc636d854d2c7144 .e .e))) (.n 0xc656d734b1c5103 (.n 0xc637d534b1c5103 (.n 0xc6375734b1c5103 (.n 0xc6371754d2c7144 .e .e) .e) (.n 0xc646d754d2c7144 .e .e)) (.n 0xca36d754d2c7143 (.n 0xc6b5d534b1c5103 (.n 0xc676d534b1c5103 .e .e) .e) (.n 0xce36d754d1c5103 .e .e))))
private def dead_10 : BST :=
  (.n 0x318db5d534b1c5103 .e .e)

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
  | 10 => dead_10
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
private theorem hvalid_5_c7 : allBST (checkState dead_5 5) dead_6_c7 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_5 : allBST (checkState dead_5 5) dead_6 = true := by
  simp only [dead_6, allBST, hvalid_5_c0, hvalid_5_c1, hvalid_5_c2, hvalid_5_c3, hvalid_5_c4, hvalid_5_c5, hvalid_5_c6, hvalid_5_c7, Bool.and_true]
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
private theorem hvalid_7_c0 : allBST (checkState dead_7 7) dead_8_c0 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_7_c1 : allBST (checkState dead_7 7) dead_8_c1 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_7 : allBST (checkState dead_7 7) dead_8 = true := by
  simp only [dead_8, allBST, hvalid_7_c0, hvalid_7_c1, Bool.and_true]
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_8 : allBST (checkState dead_8 8) dead_9 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_9 : allBST (checkState dead_9 9) dead_10 = true := by
  decide +kernel

private theorem hvalid_all (r : ℕ) (hr : r < 10) :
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
  | 9 => exact hvalid_9
  | n + 10 => omega

private def DeadCode (r : ℕ) (S : Finset W) : Prop :=
  ∃ code : ℕ, bstMem code (dead r) = true ∧ ((decode 12 code).map wireW).toFinset = S

private theorem inDead_sound {r : ℕ} {w : W} {keptIds : List ℕ}
    (hb : ∀ i ∈ keptIds, i + 1 < 64)
    (h : inDead (dead r) w keptIds = true) :
    DeadCode r (insert w (keptIds.map wireW).toFinset) := by
  unfold inDead at h
  cases hid : idOf w wireIdTree with
  | none => simp [hid] at h
  | some wid =>
    simp only [hid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    rcases h with ⟨⟨hw, hwid⟩, hlen, hmem⟩
    refine ⟨encode (sortNat (wid :: keptIds)), hmem, ?_⟩
    have hball : ∀ i ∈ sortNat (wid :: keptIds), i + 1 < 64 := by
      intro i hi
      rw [mem_sortNat] at hi
      rcases List.mem_cons.mp hi with rfl | hi
      · exact hwid
      · exact hb i hi
    rw [decode_encode 12 _ hlen hball]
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
    (hb : ∀ i ∈ aId :: bId :: rIds, i + 1 < 64)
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
  have hbk : ∀ i ∈ keptIds, i + 1 < 64 := by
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

private theorem dead_sound : ∀ r ≤ 10, ∀ S : Finset W, DeadCode r S → ¬ live basicOps goal r S := by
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
    set ids := decode 12 code
    have hndW : (ids.map wireW).Nodup := strictSorted_nodup hsort
    have hallB' : ∀ i ∈ ids, i + 1 < 64 := fun i hi =>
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
        have hbx : ∀ i ∈ xId :: yId :: rIds, i + 1 < 64 := fun i hi =>
          hallB' i (perm.mem_iff.mpr hi)
        have hcp := List.all_eq_true.mp hpairs (xId, yId, rIds) hpair
        have hdc := checkPair_sound hcp hbx hop hnot hk (by omega) (cuts_full hl')
        exact ih (by omega) _ hdc (hfin ▸ tail)
      rcases hm with direct | swap
      · exact go hp (hS.trans hs) hz direct
      · exact go (hp.trans (.swap _ _ _)) (by rw [hS, hs, Finset.insert_comm])
          (ops_swap (wireW aId) (wireW bId) ▸ hz) swap

private def A : Fin 6 → Fin 6 → Bool :=
  fun (u : Fin 6) (v : Fin 6) => (870284744 : ℕ).testBit (6 * u.val + v.val)

private def posL : List (Fin 6 × Fin 6) := [(0, 3), (1, 0), (1, 1), (1, 2), (1, 4), (1, 5), (2, 0), (2, 1), (2, 2), (2, 4), (2, 5), (3, 0), (3, 1), (3, 2), (3, 4), (3, 5), (4, 0), (4, 1), (4, 4), (4, 5)]

private def negL : List (Fin 6 × Fin 6) := [(0, 0), (0, 1), (0, 2), (0, 4), (0, 5), (1, 3), (2, 3), (3, 3), (4, 2), (4, 3), (5, 0), (5, 1), (5, 2), (5, 3), (5, 4), (5, 5)]

private def samp (i : Fin 640) : Fin 6 × Fin 6 :=
  if i.val < 320 then negL.getD (i.val % 16) (0, 0)
  else posL.getD ((i.val - 320) / 16) (0, 0)

private def rawInputs : List W := [0xffff001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f, 0xffffffffffffffffffff000000200020002000200020002000200020002000200020002000200020002000200020002000200020, 0xffffffffffffffffffff00000000000000000000000000400040004000400040004000400040004000400040004000400040004000400040004000400040, 0xffffffffffffffffffff0000000000000000000000000000000000000000000000800080008000800080008000800080008000800080008000800080008000800080008000800080, 0xffffffffffffffff000000000000000000000000000000000000000000000000000000000000000003000300030003000300030003000300030003000300030003000300030003000300030003000300, 0xfc00fc00fc00fc00fc00fc00fc00fc00fc00fc00fc00fc00fc00fc00fc00fc00fc00fc00fc00fc00, 0xffff0000000000000000ffff0000000000000000ffff0000000000000000ffff000004010401040104010401040104010401040104010401040104010401040104010401040104010401, 0xffff0000000000000000ffff0000000000000000ffff0000000000000000ffff0000000008020802080208020802080208020802080208020802080208020802080208020802080208020802, 0xffff0000000000000000ffff0000000000000000ffff00000000000011041104110411041104110411041104110411041104110411041104110411041104110411041104, 0xffff22e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e022e0, 0xffff000000000000ffff0000000000000000ffff0000000000000000ffff000000000000000040084008400840084008400840084008400840084008400840084008400840084008400840084008, 0xffff000000000000ffff0000000000000000ffff0000000000000000ffff0000000000000000000080108010801080108010801080108010801080108010801080108010801080108010801080108010]

private theorem input_rows : ∀ i : Fin 640,
    rawInputs.map (bit i) = PEqualNP.Represents.oneEach (samp i).1 (samp i).2 := by
  decide +kernel

private theorem goal_rows : ∀ i : Fin 640, bit i goal = A (samp i).1 (samp i).2 := by
  decide +kernel

private theorem rows_eval (C : Circuit) (hr : PEqualNP.Represents.Represents A C) (i : Fin 640) :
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
    ids.all (fun i => decide (i + 1 < 64)) &&
    let s := sortNat ids
    decide (s.length ≤ 12) &&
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
    have hb : ∀ i ∈ sortNat ids, i + 1 < 64 := fun i hi =>
      decide_eq_true_eq.mp (List.all_eq_true.mp hallB i ((mem_sortNat i ids).mp hi))
    rw [decode_encode 12 _ hlen hb]
    rw [← hmap]
    ext u
    simp only [List.mem_toFinset, List.mem_map, mem_sortNat]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem all_front : rawInputs.sublists.all
    (fun l => decide (11 < l.length) || (cuts l != allP) || inDeadList (dead 10) l) = true := by
  decide +kernel

private theorem no_small (C : Circuit) (hm : Monotone2 C) (hs : C.size ≤ 10)
    (hr : PEqualNP.Represents.Represents A C) : False := by
  obtain ⟨S, hsub, hl⟩ := compress (get_build C hm hr)
  have hlK : live basicOps goal 10 S := extend_live hs hl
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
  have hlen : decide (11 < l.length) = false := by simp; omega
  have hcutf : (cuts l != allP) = false := by simp [hcut]
  rw [hlen, hcutf] at hrow
  simp only [Bool.false_or] at hrow
  have hdc := inDeadList_sound hrow
  exact dead_sound 10 (le_refl _) S (hlS ▸ hdc) hlK

end PEqualNP.Outside.V_meta_124105__k11_aux

theorem PEqualNP.Outside.V_meta_124105__k11 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 870284744 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 870284744 (6 * i.val + j.val)) C →
  11 ≤ C.size) := by
  refine ⟨?_, ?_⟩
  · exact ⟨({ gates := [{ op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [1, 2] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [3, 12] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [4, 13] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [0, 9] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [6, 11] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [8, 13] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [7, 10] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [16, 18] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [14, 19] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [15, 17] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [20, 21] }], output := 22 } : PEqualNP.CircuitLowerBounds.Circuit), by simp [PEqualNP.MetaComplexity.Monotone2], by decide, by decide, by decide +kernel⟩
  · intro C hm _ hr
    by_contra hlt
    exact PEqualNP.Outside.V_meta_124105__k11_aux.no_small C hm (by omega) hr
