import PEqualNP.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Sublists

namespace PEqualNP.Outside.V_meta_124257__k11_aux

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

private abbrev W := BitVec 646

private def ops (x y : W) : List W := [x &&& y, x ||| y]

private abbrev basicOps (a b : W) : Finset W := (ops a b).toFinset

private def sep (x : W) : BitVec 323 := ((x >>> 323) &&& ~~~x).setWidth 323

private def cuts (ws : List W) : BitVec 323 := ws.foldr (fun w v => sep w ||| v) 0

private def allP : BitVec 323 := BitVec.allOnes 323

private def goal : W := (BitVec.allOnes 323) ++ (0 : BitVec 323)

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

private def differs (i : Fin 323) (w : W) : Prop :=
  w.getLsbD (323 + i.val) = true ∧ w.getLsbD i.val = false

private theorem ops_differs (i : Fin 323) (a b : W) (z : W) (hz : z ∈ basicOps a b)
    (hd : differs i z) : differs i a ∨ differs i b := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  unfold differs at hd ⊢
  rcases hz with rfl | rfl <;> revert hd <;>
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or] <;>
    cases a.getLsbD (323 + i.val) <;> cases a.getLsbD i.val <;>
    cases b.getLsbD (323 + i.val) <;> cases b.getLsbD i.val <;> simp

private theorem goal_differs : ∀ i : Fin 323, differs i goal := by intro i; unfold differs; revert i; decide +kernel

private theorem cuts_spec (ws : List W) (i : Fin 323) :
    (cuts ws).getLsbD i.val = true ↔ ∃ w ∈ ws, differs i w := by
  induction ws with
  | nil => simp [cuts]
  | cons a rest ih =>
    change (sep a ||| cuts rest).getLsbD i.val = true ↔ _
    rw [BitVec.getLsbD_or, Bool.or_eq_true, ih]
    have hi : i.val < 646 := by omega
    simp [sep, i.isLt, differs, hi, Nat.add_comm]

private theorem cuts_full {k : ℕ} {ws : List W} (h : live basicOps goal k ws.toFinset) :
    cuts ws = allP := by
  apply BitVec.eq_of_getElem_eq
  intro j hj
  have hw := live_separates (differs ⟨j, hj⟩) (goal_differs ⟨j, hj⟩) (ops_differs ⟨j, hj⟩) h
  have hbit := (cuts_spec ws ⟨j, hj⟩).mpr (by simpa using hw)
  change (cuts ws)[j] = (BitVec.allOnes 323)[j]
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
  z == 0 || z == BitVec.allOnes 646 || w.any (fun u => z == u ||
    w.any (fun v => z == (u &&& v) || z == (u ||| v)))

private def bit (k : Fin 646) (z : W) : Bool := z[k.val]

private theorem read_bit (w : List W) (i : ℕ) (k : Fin 646) :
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
    · exact ⟨BitVec.allOnes 646, by simp [possible],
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
  ∀ u ∈ w, u = 0 ∨ u = BitVec.allOnes 646 ∨ u ∈ available

private theorem classify {available : Finset W} {ws : List W} (hw : represents available ws)
    {z : W} (hz : possible ws z) :
    z = 0 ∨ z = BitVec.allOnes 646 ∨ z ∈ available ∨
      ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧ z ∈ basicOps a b := by
  have lift {t : W} (h : t = 0 ∨ t = BitVec.allOnes 646 ∨ t ∈ available) :
      t = 0 ∨ t = BitVec.allOnes 646 ∨ t ∈ available ∨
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
      · exact False.elim ((by decide +kernel : goal ≠ BitVec.allOnes 646) h)
      · exact h
  | cons g gs ih =>
    obtain ⟨z, hz, hstep⟩ := gate_table w w (fun _ h => h) g (hg g (by simp))
    have fn := ih (fun g' h => hg g' (by simp [h])) (w ++ [z])
    have he' : ∀ k, (gs.foldl step ((w ++ [z]).map (bit k))).getD out false = bit k goal := by
      intro k; simpa only [List.foldl_cons, hstep] using he k
    have appendOK (h : z = 0 ∨ z = BitVec.allOnes 646 ∨ z ∈ av) :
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
  (.b (.b (.b (.b (.b (.b (.b (.l 0xfc001f8003f0007e000fc001f8003f0007e000fc001f8003f0007e000fc001f8003f0007e000fc0) (.l 0x7fffffffffffffffffffffffffffffffffffff80000000000000000000000000000000000000070b50e16a1c2d4385a870b50e16a1c2d4385a870b50e16a1c2d4385a870b50e16a1c2d4385a870b5)) (.b (.l 0xffffffffffffff8000000000000000000000000000000000000000000000000000000004782a8f0551e0aa3c154782a8f0551e0aa3c154782a8f0551e0aa3c154782a8f0551e0aa3c154782a) (.l 0x0))) (.b (.b (.l 0x7fffffffffffffffffffffffffffffffffffff80000000000000000004483e8907d120fa241f4483e8907d120fa241f4483e8907d120fa241f4483e8907d120fa241f4483e) (.l 0x3fffffffff0000000003ffff8000000001ffffc00000000000001ffffc00000000000001ffffc0000001000020000400008000100002000040000800010000200004000080001000020000400008000100)) (.b (.l 0x7ffff0000000000000000000000000000000007ffffffffffffffffff80000000000000000000209d0413a08274104e8209d0413a08274104e8209d0413a08274104e8209d0413a08274104e8209d) (.l 0x0)))) (.b (.b (.b (.l 0x3ffff800000000000003ffff800000000000003ffff800000000000000000000000000000000000000000000000000000000000000000000000000000000) (.l 0x3ffff8000000001fffffffff80000fffffffffc000000000fffffffffc000000000fffffffffc0000103002060040c008180103002060040c008180103002060040c008180103002060040c00818010300)) (.b (.l 0xffffffffffffffffffffffffffffffffffffffffffffffffffff80000000000000000000703c0e0781c0f0381e0703c0e0781c0f0381e0703c0e0781c0f0381e0703c0e0781c0f0381e0703c) (.l 0x0))) (.b (.b (.l 0xffffe0000000007ffff000000000000007ffff000000000000007ffff0000000000000020fc041f8083f0107e020fc041f8083f0107e020fc041f8083f0107e020fc041f8083f0107e020fc0) (.l 0x3ffffffffffffffffffc00007ffffffffe0000000007ffffffffe0000000007ffffffffe00000000078600f0c01e1803c30078600f0c01e1803c30078600f0c01e1803c30078600f0c01e1803c30078600)) (.b (.l 0x7ffff000000000000007fffffffffffffffffffffffffffffffffffff8000000000000000000020bd0417a082f4105e820bd0417a082f4105e820bd0417a082f4105e820bd0417a082f4105e820bd) (.l 0x0))))) (.b (.b (.b (.b (.l 0x7ffffffffffffffffff80000000000000000000000c000180003000060000c000180003000060000c000180003000060000c000180003000060000c) (.l 0x3ffff800000000000003ffff8000000001ffffc00000000000001ffffc00000000000001ffffc0000001000020000400008000100002000040000800010000200004000080001000020000400008000100)) (.b (.l 0xffffffffffffff800000000000003ffff800000000000003ffff800000000000003ffff870000e0001c0003800070000e0001c0003800070000e0001c0003800070000e0001c000380007000) (.l 0x0))) (.b (.b (.l 0x1ffffc000000000ffffe00000000000000ffffe00000000000000ffffe00000000010fc021f8043f0087e010fc021f8043f0087e010fc021f8043f0087e010fc021f8043f0087e010fc0) (.l 0x3fffffffff00001ffffc000000000ffffe00003ffff80000ffffe00003ffff80000ffffe00003fffff9240f2481e4903c92079240f2481e4903c92079240f2481e4903c92079240f2481e4903c92079240)) (.b (.l 0x7ffff000000000000007ffffffffffffffffff80000000000000000000000000000000000000020b50416a082d4105a820b50416a082d4105a820b50416a082d4105a820b50416a082d4105a820b5) (.l 0x0)))) (.b (.b (.b (.l 0x7ffffffffffffffffff800000000000000000000000000000000000004483a89075120ea241d4483a89075120ea241d4483a89075120ea241d4483a89075120ea241d4483a) (.l 0x3fffffffff0000000000000000000000000000000000000000000000000000000000000000000000078000f0001e0003c00078000f0001e0003c00078000f0001e0003c00078000f0001e0003c00078000)) (.b (.l 0x7ffff0000000000000000000000000000000000000000000000000000000000000000000000002fd505faa0bf5417ea82fd505faa0bf5417ea82fd505faa0bf5417ea82fd505faa0bf5417ea82fd5) (.l 0x0))) (.b (.b (.l 0xfffffffffc00007ffffffffe0000000007ffffffffe0000000007ffffffffe00000000030fc061f80c3f0187e030fc061f80c3f0187e030fc061f80c3f0187e030fc061f80c3f0187e030fc0) (.l 0x0)) (.b (.l 0x7ffffffffffffffffff800000000000000000000000000000000000000000000000000000000070950e12a1c254384a870950e12a1c254384a870950e12a1c254384a870950e12a1c254384a87095) (.l 0x0)))))) (.b (.b (.b (.b (.b (.l 0x7ffffffffffffffffff80003000060000c000180003000060000c000180003000060000c000180003000060000c000180003) (.l 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffff8000000000000000000070bd0e17a1c2f4385e870bd0e17a1c2f4385e870bd0e17a1c2f4385e870bd0e17a1c2f4385e870bd)) (.b (.l 0xffffffffffffff80000000000000000007ffffffffffffffffff80000000000000000000700c0e0181c03038060700c0e0181c03038060700c0e0181c03038060700c0e0181c03038060700c) (.l 0x0))) (.b (.b (.l 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffc483f8907f120fe241fc483f8907f120fe241fc483f8907f120fe241fc483f8907f120fe241fc483f) (.l 0x3fffffffff00001ffffc000000000ffffe00000000000000ffffe00000000000000ffffe00000000078200f0401e0803c10078200f0401e0803c10078200f0401e0803c10078200f0401e0803c10078200)) (.b (.l 0x7ffff0000000000000000000000000000000007fffffffffffffffffffffffffffffffffffff8209f0413e0827c104f8209f0413e0827c104f8209f0413e0827c104f8209f0413e0827c104f8209f) (.l 0x0)))) (.b (.b (.b (.l 0x3ffff800000000000003ffff800000000000003ffff89fc013f8027f004fe009fc013f8027f004fe009fc013f8027f004fe009fc013f8027f004fe009fc0) (.l 0x3ffff80000ffffffffffffffffffffffffffffc00007fffffffffffffc00007fffffffffffffc00003070060e00c1c0183803070060e00c1c0183803070060e00c1c0183803070060e00c1c01838030700)) (.b (.l 0x7ffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (.l 0x0))) (.b (.b (.l 0xffffe0000000007ffff0000000003fffffffff0000000003fffffffff0000000003ffffa944052880a51014a202944052880a51014a202944052880a51014a202944052880a51014a2029440) (.l 0x3ffffffffffffffffffc00007ffffffffe00003fffffffffffffe00003fffffffffffffe00003fffff9640f2c81e5903cb2079640f2c81e5903cb2079640f2c81e5903cb2079640f2c81e5903cb2079640)) (.b (.l 0x7ffff000000000000007ffffffffffffffffffffffffffffffffffffffffffffffffffffffff820bf0417e082fc105f820bf0417e082fc105f820bf0417e082fc105f820bf0417e082fc105f820bf) (.l 0x0))))) (.b (.b (.b (.b (.l 0x7fffffffffffffffffffffffffffffffffffff8000f0001e0003c00078000f0001e0003c00078000f0001e0003c00078000f0001e0003c00078000f) (.l 0x3ffff800000000000003ffff8000000001fffffffff8000000001fffffffff8000000001fffffffff801000020000400008000100002000040000800010000200004000080001000020000400008000100)) (.b (.l 0xfffffffffffffffffffffffffffffffff80000000000000000000000000000000000000070300e0601c0c03818070300e0601c0c03818070300e0601c0c03818070300e0601c0c0381807030) (.l 0x0))) (.b (.b (.l 0x1ffffc000000000ffffe00003ffff80000ffffe00003ffff80000ffffe00003ffff992403248064900c920192403248064900c920192403248064900c920192403248064900c92019240) (.l 0x3fffffffffffffe0000000007ffff0000000003fffffffff0000000003fffffffff0000000003fffff8400f0801e1003c20078400f0801e1003c20078400f0801e1003c20078400f0801e1003c20078400)) (.b (.l 0x7ffff000000000000007ffffffffffffffffff80000000000000000007ffffffffffffffffff820b70416e082dc105b820b70416e082dc105b820b70416e082dc105b820b70416e082dc105b820b7) (.l 0x0)))) (.b (.b (.b (.l 0x7ffffffffffffffffff80000000000000000007ffffffffffffffffffc483b89077120ee241dc483b89077120ee241dc483b89077120ee241dc483b89077120ee241dc483b) (.l 0x3fffffffff00000000000000000000000000003ffff800000000000003ffff800000000000003fffff8000f0001e0003c00078000f0001e0003c00078000f0001e0003c00078000f0001e0003c00078000)) (.b (.l 0x7ffff00000000000000000000000000000000000000000000000000007ffffffffffffffffff820970412e0825c104b820970412e0825c104b820970412e0825c104b820970412e0825c104b82097) (.l 0x0))) (.b (.b (.l 0xfffffffffc00007ffffffffe00003fffffffffffffe00003fffffffffffffe00003ffffb964072c80e5901cb203964072c80e5901cb203964072c80e5901cb203964072c80e5901cb2039640) (.l 0x0)) (.b (.l 0x7ffffffffffffffffff80000000000000000007ffffffffffffffffff80000000000000000000709d0e13a1c274384e8709d0e13a1c274384e8709d0e13a1c274384e8709d0e13a1c274384e8709d) (.l 0x0))))))) (.b (.b (.b (.b (.b (.b (.l 0x4482a89055120aa24154482a89055120aa24154482a89055120aa24154482a89055120aa24154482a) (.l 0x7fffffffffffffffffffffffffffffffffffff80000000000000000007ffffffffffffffffff870b70e16e1c2dc385b870b70e16e1c2dc385b870b70e16e1c2dc385b870b70e16e1c2dc385b870b7)) (.b (.l 0xffffffffffffff800000000000000000000000000000000000007ffffffffffffffffff870030e0061c00c3801870030e0061c00c3801870030e0061c00c3801870030e0061c00c380187003) (.l 0x0))) (.b (.b (.l 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffff8003f0007e000fc001f8003f0007e000fc001f8003f0007e000fc001f8003f0007e000fc001f8003f) (.l 0x3fffffffff0000000003ffff8000000001ffffc00000000000001ffffc00000000000001ffffc0000021950432a0865410ca821950432a0865410ca821950432a0865410ca821950432a0865410ca82195)) (.b (.l 0x7ffff0000000000000000000000000000000007fffffffffffffffffffffffffffffffffffff8000f0001e0003c00078000f0001e0003c00078000f0001e0003c00078000f0001e0003c00078000f) (.l 0x0)))) (.b (.b (.b (.l 0x3ffff800000000000003ffff800000000000003ffff890401208024100482009040120802410048200904012080241004820090401208024100482009040) (.l 0x3ffff80000ffffe00003fffffffff00001ffffc00007ffff00001ffffc00007ffff00001ffffc00002050040a008140102802050040a008140102802050040a008140102802050040a0081401028020500)) (.b (.l 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8703f0e07e1c0fc381f8703f0e07e1c0fc381f8703f0e07e1c0fc381f8703f0e07e1c0fc381f8703f) (.l 0x0))) (.b (.b (.l 0xffffe0000000007ffff0000000003fffffffff0000000003fffffffff0000000003ffffa04004080081001020020400408008100102002040040800810010200204004080081001020020400) (.l 0x3ffffffffffffffffffc00007ffffffffe00003fffffffffffffe00003fffffffffffffe00003fffff8600f0c01e1803c30078600f0c01e1803c30078600f0c01e1803c30078600f0c01e1803c30078600)) (.b (.l 0x7ffff000000000000007ffffffffffffffffffffffffffffffffffffffffffffffffffffffff8003f0007e000fc001f8003f0007e000fc001f8003f0007e000fc001f8003f0007e000fc001f8003f) (.l 0x0))))) (.b (.b (.b (.b (.l 0x7ffffffffffffffffff80000000000000000004482e8905d120ba24174482e8905d120ba24174482e8905d120ba24174482e8905d120ba24174482e) (.l 0x3ffff800000000000003ffff8000000001ffffc00000000000001ffffc00000000000001ffffc000000fc001f8003f0007e000fc001f8003f0007e000fc001f8003f0007e000fc001f8003f0007e000fc0)) (.b (.l 0xffffffffffffff800000000000003ffff800000000000003ffff800000000000003ffff8f0401e0803c10078200f0401e0803c10078200f0401e0803c10078200f0401e0803c10078200f040) (.l 0x0))) (.b (.b (.l 0x1ffffc000000000ffffe00003ffff80000ffffe00003ffff80000ffffe00003ffff902002040040800810010200204004080081001020020400408008100102002040040800810010200) (.l 0x3fffffffffffffe0000000007ffff000000000000007ffff000000000000007ffff0000000000000078400f0801e1003c20078400f0801e1003c20078400f0801e1003c20078400f0801e1003c20078400)) (.b (.l 0x7ffff000000000000007ffffffffffffffffff80000000000000000007ffffffffffffffffff8003300066000cc00198003300066000cc00198003300066000cc00198003300066000cc001980033) (.l 0x0)))) (.b (.b (.b (.l 0x7ffffffffffffffffff80000000000000000007ffffffffffffffffff8003300066000cc00198003300066000cc00198003300066000cc00198003300066000cc001980033) (.l 0x3fffffffff000000000000000000000000000000000000000000000000000000000000000000000007c82af9055f20abe4157c82af9055f20abe4157c82af9055f20abe4157c82af9055f20abe4157c82a)) (.b (.l 0x7ffff00000000000000000000000000000000000000000000000000007ffffffffffffffffff80003000060000c000180003000060000c000180003000060000c000180003000060000c000180003) (.l 0x0))) (.b (.b (.l 0xfffffffffc00007ffffffffe00003fffffffffffffe00003fffffffffffffe00003ffffb060060c00c180183003060060c00c180183003060060c00c180183003060060c00c1801830030600) (.l 0x0)) (.b (.l 0x7ffffffffffffffffff800000000000000000000000000000000000007ffffffffffffffffff870970e12e1c25c384b870970e12e1c25c384b870970e12e1c25c384b870970e12e1c25c384b87097) (.l 0x0)))))) (.b (.b (.b (.b (.b (.l 0x7ffffffffffffffffffc482b89057120ae2415c482b89057120ae2415c482b89057120ae2415c482b89057120ae2415c482b) (.l 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff870bf0e17e1c2fc385f870bf0e17e1c2fc385f870bf0e17e1c2fc385f870bf0e17e1c2fc385f870bf)) (.b (.l 0xffffffffffffff80000000000000000007fffffffffffffffffffffffffffffffffffff8700f0e01e1c03c38078700f0e01e1c03c38078700f0e01e1c03c38078700f0e01e1c03c38078700f) (.l 0x0))) (.b (.b (.l 0x1ffffc000000000ffffe00000000000000ffffe00000000000000ffffe000000000102002040040800810010200204004080081001020020400408008100102002040040800810010200) (.l 0x3fffffffff00001ffffc000000000ffffe00003ffff80000ffffe00003ffff80000ffffe00003fffff8200f0401e0803c10078200f0401e0803c10078200f0401e0803c10078200f0401e0803c10078200)) (.b (.l 0x7ffff000000000000007ffffffffffffffffff800000000000000000000000000000000000000003000060000c000180003000060000c000180003000060000c000180003000060000c0001800030) (.l 0x0)))) (.b (.b (.b (.l 0x7ffffffffffffffffff800000000000000000000000000000000000000003000060000c000180003000060000c000180003000060000c000180003000060000c0001800030) (.l 0x3fffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)) (.b (.l 0x7ffff00000000000000000000000000000000000000000000000000000000000000000000000020950412a08254104a820950412a08254104a820950412a08254104a820950412a08254104a82095) (.l 0x0))) (.b (.b (.l 0xfffffffffc00007ffffffffe0000000007ffffffffe0000000007ffffffffe0000000003060060c00c180183003060060c00c180183003060060c00c180183003060060c00c1801830030600) (.l 0x0)) (.b (.l 0x7ffffffffffffffffff800000000000000000000000000000000000000000000000000000000070000e0001c0003800070000e0001c0003800070000e0001c0003800070000e0001c000380007000) (.l 0x0))))) (.b (.b (.b (.b (.l 0x7fffffffffffffffffffffffffffffffffffffc482f8905f120be2417c482f8905f120be2417c482f8905f120be2417c482f8905f120be2417c482f) (.l 0x3ffff800000000000003ffff8000000001fffffffff8000000001fffffffff8000000001fffffffff89140122802450048a009140122802450048a009140122802450048a009140122802450048a009140)) (.b (.l 0xfffffffffffffffffffffffffffffffff80000000000000000007ffffffffffffffffff870330e0661c0cc3819870330e0661c0cc3819870330e0661c0cc3819870330e0661c0cc381987033) (.l 0x0))) (.b (.b (.l 0xffffe0000000007ffff000000000000007ffff000000000000007ffff00000000000000204004080081001020020400408008100102002040040800810010200204004080081001020020400) (.l 0x3fffffffffffffe0000000007ffff0000000003fffffffff0000000003fffffffff0000000003fffff9440f2881e5103ca2079440f2881e5103ca2079440f2881e5103ca2079440f2881e5103ca2079440)) (.b (.l 0x7ffff000000000000007fffffffffffffffffffffffffffffffffffff80000000000000000000003c00078000f0001e0003c00078000f0001e0003c00078000f0001e0003c00078000f0001e0003c) (.l 0x0)))) (.b (.b (.b (.l 0x7fffffffffffffffffffffffffffffffffffff80000000000000000000003c00078000f0001e0003c00078000f0001e0003c00078000f0001e0003c00078000f0001e0003c) (.l 0x3fffffffff00000000000000000000000000003ffff800000000000003ffff800000000000003fffff9040f2081e4103c82079040f2081e4103c82079040f2081e4103c82079040f2081e4103c82079040)) (.b (.l 0x7ffff0000000000000000000000000000000007ffffffffffffffffff80000000000000000000000c000180003000060000c000180003000060000c000180003000060000c000180003000060000c) (.l 0x0))) (.b (.b (.l 0xffffffffffffff800000000000000000000000000000000000000000000000000000000070000e0001c0003800070000e0001c0003800070000e0001c0003800070000e0001c000380007000) (.l 0x0)) (.b (.l 0x7ffffffffffffffffff80000000000000000007fffffffffffffffffffffffffffffffffffff8709f0e13e1c27c384f8709f0e13e1c27c384f8709f0e13e1c27c384f8709f0e13e1c27c384f8709f) (.l 0x0))))))))

private def wireW (i : ℕ) : W := wGet 7 i wireArr

private def wireIdTree : IdBST :=
  (.n 0x7ffff00000000000000000000000000000000000000000000000000007ffffffffffffffffff80003000060000c000180003000060000c000180003000060000c000180003000060000c000180003 45 (.n 0x1ffffc000000000ffffe00003ffff80000ffffe00003ffff80000ffffe00003ffff992403248064900c920192403248064900c920192403248064900c920192403248064900c92019240 22 (.n 0x7ffffffffffffffffff800000000000000000000000000000000000000003000060000c000180003000060000c000180003000060000c000180003000060000c0001800030 11 (.n 0x7ffffffffffffffffff80000000000000000004482e8905d120ba24174482e8905d120ba24174482e8905d120ba24174482e8905d120ba24174482e 5 (.n 0x7ffffffffffffffffff80003000060000c000180003000060000c000180003000060000c000180003000060000c000180003 2 (.n 0x4482a89055120aa24154482a89055120aa24154482a89055120aa24154482a89055120aa24154482a 1 (.n 0xfc001f8003f0007e000fc001f8003f0007e000fc001f8003f0007e000fc001f8003f0007e000fc0 0 .e .e) .e) (.n 0x7ffffffffffffffffff80000000000000000000000c000180003000060000c000180003000060000c000180003000060000c000180003000060000c 4 (.n 0x7ffffffffffffffffffc482b89057120ae2415c482b89057120ae2415c482b89057120ae2415c482b89057120ae2415c482b 3 .e .e) .e)) (.n 0x3ffff800000000000003ffff800000000000003ffff800000000000000000000000000000000000000000000000000000000000000000000000000000000 8 (.n 0x7fffffffffffffffffffffffffffffffffffffc482f8905f120be2417c482f8905f120be2417c482f8905f120be2417c482f8905f120be2417c482f 7 (.n 0x7fffffffffffffffffffffffffffffffffffff8000f0001e0003c00078000f0001e0003c00078000f0001e0003c00078000f0001e0003c00078000f 6 .e .e) .e) (.n 0x3ffff800000000000003ffff800000000000003ffff89fc013f8027f004fe009fc013f8027f004fe009fc013f8027f004fe009fc013f8027f004fe009fc0 10 (.n 0x3ffff800000000000003ffff800000000000003ffff890401208024100482009040120802410048200904012080241004820090401208024100482009040 9 .e .e) .e))) (.n 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffff8003f0007e000fc001f8003f0007e000fc001f8003f0007e000fc001f8003f0007e000fc001f8003f 17 (.n 0x7ffffffffffffffffff80000000000000000007ffffffffffffffffffc483b89077120ee241dc483b89077120ee241dc483b89077120ee241dc483b89077120ee241dc483b 14 (.n 0x7ffffffffffffffffff80000000000000000007ffffffffffffffffff8003300066000cc00198003300066000cc00198003300066000cc00198003300066000cc001980033 13 (.n 0x7ffffffffffffffffff800000000000000000000000000000000000004483a89075120ea241d4483a89075120ea241d4483a89075120ea241d4483a89075120ea241d4483a 12 .e .e) .e) (.n 0x7fffffffffffffffffffffffffffffffffffff80000000000000000004483e8907d120fa241f4483e8907d120fa241f4483e8907d120fa241f4483e8907d120fa241f4483e 16 (.n 0x7fffffffffffffffffffffffffffffffffffff80000000000000000000003c00078000f0001e0003c00078000f0001e0003c00078000f0001e0003c00078000f0001e0003c 15 .e .e) .e)) (.n 0x1ffffc000000000ffffe00000000000000ffffe00000000000000ffffe00000000010fc021f8043f0087e010fc021f8043f0087e010fc021f8043f0087e010fc021f8043f0087e010fc0 20 (.n 0x1ffffc000000000ffffe00000000000000ffffe00000000000000ffffe000000000102002040040800810010200204004080081001020020400408008100102002040040800810010200 19 (.n 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffc483f8907f120fe241fc483f8907f120fe241fc483f8907f120fe241fc483f8907f120fe241fc483f 18 .e .e) .e) (.n 0x1ffffc000000000ffffe00003ffff80000ffffe00003ffff80000ffffe00003ffff902002040040800810010200204004080081001020020400408008100102002040040800810010200 21 .e .e)))) (.n 0xffffffffffffff80000000000000000007ffffffffffffffffff80000000000000000000700c0e0181c03038060700c0e0181c03038060700c0e0181c03038060700c0e0181c03038060700c 34 (.n 0xfffffffffc00007ffffffffe0000000007ffffffffe0000000007ffffffffe00000000030fc061f80c3f0187e030fc061f80c3f0187e030fc061f80c3f0187e030fc061f80c3f0187e030fc0 28 (.n 0xffffe0000000007ffff0000000003fffffffff0000000003fffffffff0000000003ffffa04004080081001020020400408008100102002040040800810010200204004080081001020020400 25 (.n 0xffffe0000000007ffff000000000000007ffff000000000000007ffff0000000000000020fc041f8083f0107e020fc041f8083f0107e020fc041f8083f0107e020fc041f8083f0107e020fc0 24 (.n 0xffffe0000000007ffff000000000000007ffff000000000000007ffff00000000000000204004080081001020020400408008100102002040040800810010200204004080081001020020400 23 .e .e) .e) (.n 0xfffffffffc00007ffffffffe0000000007ffffffffe0000000007ffffffffe0000000003060060c00c180183003060060c00c180183003060060c00c180183003060060c00c1801830030600 27 (.n 0xffffe0000000007ffff0000000003fffffffff0000000003fffffffff0000000003ffffa944052880a51014a202944052880a51014a202944052880a51014a202944052880a51014a2029440 26 .e .e) .e)) (.n 0xffffffffffffff800000000000000000000000000000000000000000000000000000000070000e0001c0003800070000e0001c0003800070000e0001c0003800070000e0001c000380007000 31 (.n 0xfffffffffc00007ffffffffe00003fffffffffffffe00003fffffffffffffe00003ffffb964072c80e5901cb203964072c80e5901cb203964072c80e5901cb203964072c80e5901cb2039640 30 (.n 0xfffffffffc00007ffffffffe00003fffffffffffffe00003fffffffffffffe00003ffffb060060c00c180183003060060c00c180183003060060c00c180183003060060c00c1801830030600 29 .e .e) .e) (.n 0xffffffffffffff800000000000000000000000000000000000007ffffffffffffffffff870030e0061c00c3801870030e0061c00c3801870030e0061c00c3801870030e0061c00c380187003 33 (.n 0xffffffffffffff8000000000000000000000000000000000000000000000000000000004782a8f0551e0aa3c154782a8f0551e0aa3c154782a8f0551e0aa3c154782a8f0551e0aa3c154782a 32 .e .e) .e))) (.n 0xffffffffffffffffffffffffffffffffffffffffffffffffffff80000000000000000000703c0e0781c0f0381e0703c0e0781c0f0381e0703c0e0781c0f0381e0703c0e0781c0f0381e0703c 40 (.n 0xffffffffffffff800000000000003ffff800000000000003ffff800000000000003ffff8f0401e0803c10078200f0401e0803c10078200f0401e0803c10078200f0401e0803c10078200f040 37 (.n 0xffffffffffffff800000000000003ffff800000000000003ffff800000000000003ffff870000e0001c0003800070000e0001c0003800070000e0001c0003800070000e0001c000380007000 36 (.n 0xffffffffffffff80000000000000000007fffffffffffffffffffffffffffffffffffff8700f0e01e1c03c38078700f0e01e1c03c38078700f0e01e1c03c38078700f0e01e1c03c38078700f 35 .e .e) .e) (.n 0xfffffffffffffffffffffffffffffffff80000000000000000007ffffffffffffffffff870330e0661c0cc3819870330e0661c0cc3819870330e0661c0cc3819870330e0661c0cc381987033 39 (.n 0xfffffffffffffffffffffffffffffffff80000000000000000000000000000000000000070300e0601c0c03818070300e0601c0c03818070300e0601c0c03818070300e0601c0c0381807030 38 .e .e) .e)) (.n 0x7ffff00000000000000000000000000000000000000000000000000000000000000000000000020950412a08254104a820950412a08254104a820950412a08254104a820950412a08254104a82095 43 (.n 0x7ffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 42 (.n 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8703f0e07e1c0fc381f8703f0e07e1c0fc381f8703f0e07e1c0fc381f8703f0e07e1c0fc381f8703f 41 .e .e) .e) (.n 0x7ffff0000000000000000000000000000000000000000000000000000000000000000000000002fd505faa0bf5417ea82fd505faa0bf5417ea82fd505faa0bf5417ea82fd505faa0bf5417ea82fd5 44 .e .e))))) (.n 0x3ffff800000000000003ffff8000000001ffffc00000000000001ffffc00000000000001ffffc0000001000020000400008000100002000040000800010000200004000080001000020000400008000100 68 (.n 0x7ffff000000000000007ffffffffffffffffffffffffffffffffffffffffffffffffffffffff8003f0007e000fc001f8003f0007e000fc001f8003f0007e000fc001f8003f0007e000fc001f8003f 57 (.n 0x7ffff000000000000007ffffffffffffffffff800000000000000000000000000000000000000003000060000c000180003000060000c000180003000060000c000180003000060000c0001800030 51 (.n 0x7ffff0000000000000000000000000000000007ffffffffffffffffff80000000000000000000209d0413a08274104e8209d0413a08274104e8209d0413a08274104e8209d0413a08274104e8209d 48 (.n 0x7ffff0000000000000000000000000000000007ffffffffffffffffff80000000000000000000000c000180003000060000c000180003000060000c000180003000060000c000180003000060000c 47 (.n 0x7ffff00000000000000000000000000000000000000000000000000007ffffffffffffffffff820970412e0825c104b820970412e0825c104b820970412e0825c104b820970412e0825c104b82097 46 .e .e) .e) (.n 0x7ffff0000000000000000000000000000000007fffffffffffffffffffffffffffffffffffff8209f0413e0827c104f8209f0413e0827c104f8209f0413e0827c104f8209f0413e0827c104f8209f 50 (.n 0x7ffff0000000000000000000000000000000007fffffffffffffffffffffffffffffffffffff8000f0001e0003c00078000f0001e0003c00078000f0001e0003c00078000f0001e0003c00078000f 49 .e .e) .e)) (.n 0x7ffff000000000000007ffffffffffffffffff80000000000000000007ffffffffffffffffff820b70416e082dc105b820b70416e082dc105b820b70416e082dc105b820b70416e082dc105b820b7 54 (.n 0x7ffff000000000000007ffffffffffffffffff80000000000000000007ffffffffffffffffff8003300066000cc00198003300066000cc00198003300066000cc00198003300066000cc001980033 53 (.n 0x7ffff000000000000007ffffffffffffffffff80000000000000000000000000000000000000020b50416a082d4105a820b50416a082d4105a820b50416a082d4105a820b50416a082d4105a820b5 52 .e .e) .e) (.n 0x7ffff000000000000007fffffffffffffffffffffffffffffffffffff8000000000000000000020bd0417a082f4105e820bd0417a082f4105e820bd0417a082f4105e820bd0417a082f4105e820bd 56 (.n 0x7ffff000000000000007fffffffffffffffffffffffffffffffffffff80000000000000000000003c00078000f0001e0003c00078000f0001e0003c00078000f0001e0003c00078000f0001e0003c 55 .e .e) .e))) (.n 0x7ffffffffffffffffff80000000000000000007fffffffffffffffffffffffffffffffffffff8709f0e13e1c27c384f8709f0e13e1c27c384f8709f0e13e1c27c384f8709f0e13e1c27c384f8709f 63 (.n 0x7ffffffffffffffffff800000000000000000000000000000000000000000000000000000000070950e12a1c254384a870950e12a1c254384a870950e12a1c254384a870950e12a1c254384a87095 60 (.n 0x7ffffffffffffffffff800000000000000000000000000000000000000000000000000000000070000e0001c0003800070000e0001c0003800070000e0001c0003800070000e0001c000380007000 59 (.n 0x7ffff000000000000007ffffffffffffffffffffffffffffffffffffffffffffffffffffffff820bf0417e082fc105f820bf0417e082fc105f820bf0417e082fc105f820bf0417e082fc105f820bf 58 .e .e) .e) (.n 0x7ffffffffffffffffff80000000000000000007ffffffffffffffffff80000000000000000000709d0e13a1c274384e8709d0e13a1c274384e8709d0e13a1c274384e8709d0e13a1c274384e8709d 62 (.n 0x7ffffffffffffffffff800000000000000000000000000000000000007ffffffffffffffffff870970e12e1c25c384b870970e12e1c25c384b870970e12e1c25c384b870970e12e1c25c384b87097 61 .e .e) .e)) (.n 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffff8000000000000000000070bd0e17a1c2f4385e870bd0e17a1c2f4385e870bd0e17a1c2f4385e870bd0e17a1c2f4385e870bd 66 (.n 0x7fffffffffffffffffffffffffffffffffffff80000000000000000007ffffffffffffffffff870b70e16e1c2dc385b870b70e16e1c2dc385b870b70e16e1c2dc385b870b70e16e1c2dc385b870b7 65 (.n 0x7fffffffffffffffffffffffffffffffffffff80000000000000000000000000000000000000070b50e16a1c2d4385a870b50e16a1c2d4385a870b50e16a1c2d4385a870b50e16a1c2d4385a870b5 64 .e .e) .e) (.n 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff870bf0e17e1c2fc385f870bf0e17e1c2fc385f870bf0e17e1c2fc385f870bf0e17e1c2fc385f870bf 67 .e .e)))) (.n 0x3fffffffff0000000003ffff8000000001ffffc00000000000001ffffc00000000000001ffffc0000001000020000400008000100002000040000800010000200004000080001000020000400008000100 80 (.n 0x3ffff80000ffffffffffffffffffffffffffffc00007fffffffffffffc00007fffffffffffffc00003070060e00c1c0183803070060e00c1c0183803070060e00c1c0183803070060e00c1c01838030700 74 (.n 0x3ffff800000000000003ffff8000000001fffffffff8000000001fffffffff8000000001fffffffff89140122802450048a009140122802450048a009140122802450048a009140122802450048a009140 71 (.n 0x3ffff800000000000003ffff8000000001fffffffff8000000001fffffffff8000000001fffffffff801000020000400008000100002000040000800010000200004000080001000020000400008000100 70 (.n 0x3ffff800000000000003ffff8000000001ffffc00000000000001ffffc00000000000001ffffc000000fc001f8003f0007e000fc001f8003f0007e000fc001f8003f0007e000fc001f8003f0007e000fc0 69 .e .e) .e) (.n 0x3ffff80000ffffe00003fffffffff00001ffffc00007ffff00001ffffc00007ffff00001ffffc00002050040a008140102802050040a008140102802050040a008140102802050040a0081401028020500 73 (.n 0x3ffff8000000001fffffffff80000fffffffffc000000000fffffffffc000000000fffffffffc0000103002060040c008180103002060040c008180103002060040c008180103002060040c00818010300 72 .e .e) .e)) (.n 0x3fffffffff000000000000000000000000000000000000000000000000000000000000000000000007c82af9055f20abe4157c82af9055f20abe4157c82af9055f20abe4157c82af9055f20abe4157c82a 77 (.n 0x3fffffffff0000000000000000000000000000000000000000000000000000000000000000000000078000f0001e0003c00078000f0001e0003c00078000f0001e0003c00078000f0001e0003c00078000 76 (.n 0x3fffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 75 .e .e) .e) (.n 0x3fffffffff00000000000000000000000000003ffff800000000000003ffff800000000000003fffff9040f2081e4103c82079040f2081e4103c82079040f2081e4103c82079040f2081e4103c82079040 79 (.n 0x3fffffffff00000000000000000000000000003ffff800000000000003ffff800000000000003fffff8000f0001e0003c00078000f0001e0003c00078000f0001e0003c00078000f0001e0003c00078000 78 .e .e) .e))) (.n 0x3fffffffffffffe0000000007ffff0000000003fffffffff0000000003fffffffff0000000003fffff8400f0801e1003c20078400f0801e1003c20078400f0801e1003c20078400f0801e1003c20078400 86 (.n 0x3fffffffff00001ffffc000000000ffffe00003ffff80000ffffe00003ffff80000ffffe00003fffff8200f0401e0803c10078200f0401e0803c10078200f0401e0803c10078200f0401e0803c10078200 83 (.n 0x3fffffffff00001ffffc000000000ffffe00000000000000ffffe00000000000000ffffe00000000078200f0401e0803c10078200f0401e0803c10078200f0401e0803c10078200f0401e0803c10078200 82 (.n 0x3fffffffff0000000003ffff8000000001ffffc00000000000001ffffc00000000000001ffffc0000021950432a0865410ca821950432a0865410ca821950432a0865410ca821950432a0865410ca82195 81 .e .e) .e) (.n 0x3fffffffffffffe0000000007ffff000000000000007ffff000000000000007ffff0000000000000078400f0801e1003c20078400f0801e1003c20078400f0801e1003c20078400f0801e1003c20078400 85 (.n 0x3fffffffff00001ffffc000000000ffffe00003ffff80000ffffe00003ffff80000ffffe00003fffff9240f2481e4903c92079240f2481e4903c92079240f2481e4903c92079240f2481e4903c92079240 84 .e .e) .e)) (.n 0x3ffffffffffffffffffc00007ffffffffe00003fffffffffffffe00003fffffffffffffe00003fffff8600f0c01e1803c30078600f0c01e1803c30078600f0c01e1803c30078600f0c01e1803c30078600 89 (.n 0x3ffffffffffffffffffc00007ffffffffe0000000007ffffffffe0000000007ffffffffe00000000078600f0c01e1803c30078600f0c01e1803c30078600f0c01e1803c30078600f0c01e1803c30078600 88 (.n 0x3fffffffffffffe0000000007ffff0000000003fffffffff0000000003fffffffff0000000003fffff9440f2881e5103ca2079440f2881e5103ca2079440f2881e5103ca2079440f2881e5103ca2079440 87 .e .e) .e) (.n 0x3ffffffffffffffffffc00007ffffffffe00003fffffffffffffe00003fffffffffffffe00003fffff9640f2c81e5903cb2079640f2c81e5903cb2079640f2c81e5903cb2079640f2c81e5903cb2079640 90 .e .e))))))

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
  ids.all (fun i => decide (i + 1 < 128)) &&
  (pairs ids).all (fun (aId, bId, rIds) => checkPair tbl rem aId bId rIds)

private def dead_0 : BST :=
  .e
private def dead_1 : BST :=
  .e
private def dead_2 : BST :=
  (.n 0x16a2c4 (.n 0x1663c4 .e .e) .e)
private def dead_3 : BST :=
  (.n 0xad1e214 (.n 0xa71621a (.n 0x9b1e21c (.n 0x9b1621e (.n 0x992d312 .e .e) .e) (.n 0x9f1621c .e .e)) (.n 0xa916218 (.n 0xa71e218 .e .e) (.n 0xad16216 .e .e))) (.n 0xb31de92 (.n 0xb31d62a (.n 0xb316209 (.n 0xaf16214 .e .e) .e) (.n 0xb31dda0 .e .e)) (.n 0xb515da0 (.n 0xb51562a .e .e) (.n 0xb515e92 .e .e))))
private def dead_4_c0 : BST :=
  (.n 0x508b11d9c (.n 0x4f8aed01c (.n 0x4d8af4f12 (.n 0x4c9698705 (.n 0x4c9498a12 (.n 0x4c9298c12 (.n 0x4c8a98e12 .e .e) .e) (.n 0x4c9698607 (.n 0x4c968090a .e .e) .e)) (.n 0x4d8ae931c (.n 0x4d8ab151e (.n 0x4c9698803 .e .e) .e) (.n 0x4d8aed01e .e .e))) (.n 0x4d8ef4e12 (.n 0x4d8b10e09 (.n 0x4d8b10d14 (.n 0x4d8b10c16 .e .e) .e) (.n 0x4d8eed01c (.n 0x4d8eb151c .e .e) .e)) (.n 0x4d9721e92 (.n 0x4d9721da0 (.n 0x4d8f10c14 .e .e) .e) (.n 0x4f8ab151c .e .e)))) (.n 0x508aed41c (.n 0x508aed11c (.n 0x508ae901c (.n 0x4f8b10c14 (.n 0x4f8af4e12 .e .e) .e) (.n 0x508aed09c (.n 0x508aed01c .e .e) .e)) (.n 0x508aed31c (.n 0x508aed21c (.n 0x508aed19c .e .e) .e) (.n 0x508aed39c .e .e))) (.n 0x508afdd9c (.n 0x508af5d9c (.n 0x508aed51c (.n 0x508aed49c .e .e) .e) (.n 0x508af9d9c .e .e)) (.n 0x508b09d9c (.n 0x508b05d9c (.n 0x508b01d9c .e .e) .e) (.n 0x508b0dd9c .e .e))))) (.n 0x568af4b12 (.n 0x538eb1518 (.n 0x52a12d012 (.n 0x519a98e12 (.n 0x509715da0 (.n 0x509525da0 .e .e) .e) (.n 0x529b2d312 (.n 0x51a080e12 .e .e) .e)) (.n 0x538af4d12 (.n 0x538aed01a (.n 0x538ab151a .e .e) .e) (.n 0x538b10c09 .e .e))) (.n 0x548aed018 (.n 0x539521da0 (.n 0x538ef4c12 (.n 0x538eed018 .e .e) .e) (.n 0x548ab1518 (.n 0x539521e92 .e .e) .e)) (.n 0x568ab1516 (.n 0x558aed01c (.n 0x548af4c12 .e .e) .e) (.n 0x568aed016 .e .e)))) (.n 0x598ab1292 (.n 0x569321e92 (.n 0x568eed014 (.n 0x568eb1514 (.n 0x568b10a09 .e .e) .e) (.n 0x569321da0 (.n 0x568ef4a12 .e .e) .e)) (.n 0x578af4a12 (.n 0x578aed014 (.n 0x578ab1514 .e .e) .e) (.n 0x588aed01c .e .e))) (.n 0x598aed017 (.n 0x598aed009 (.n 0x598ae900a (.n 0x598ab1509 .e .e) .e) (.n 0x598aed00a .e .e)) (.n 0x598aed10a (.n 0x598aed01f (.n 0x598aed01b .e .e) .e) (.n 0x598aed18a .e .e))))))
private def dead_4_c1 : BST :=
  (.n 0x598b0890a (.n 0x598af4f92 (.n 0x598af4909 (.n 0x598aed48a (.n 0x598aed40a (.n 0x598aed38a .e .e) .e) (.n 0x598af090a (.n 0x598aed50a .e .e) .e)) (.n 0x598af4b92 (.n 0x598af490b (.n 0x598af490a .e .e) .e) (.n 0x598af4d92 .e .e))) (.n 0x598afdd8a (.n 0x598af890a (.n 0x598af5d8a (.n 0x598af5312 .e .e) .e) (.n 0x598afc90a (.n 0x598af9d8a .e .e) .e)) (.n 0x598b0490a (.n 0x598b01d8a (.n 0x598b0090a .e .e) .e) (.n 0x598b05d8a .e .e)))) (.n 0x59a28090a (.n 0x598eb1012 (.n 0x598b0dd8a (.n 0x598b0c90a (.n 0x598b09d8a .e .e) .e) (.n 0x598b11d8a (.n 0x598b1090a .e .e) .e)) (.n 0x59a115da0 (.n 0x599115e92 (.n 0x599115da0 .e .e) .e) (.n 0x59a115e92 .e .e))) (.n 0x59b115e92 (.n 0x59ab15e92 (.n 0x59ab15da0 (.n 0x59a521012 .e .e) .e) (.n 0x59b115da0 .e .e)) (.n 0x5bb315da0 (.n 0x5b8aed01c (.n 0x5a8ab1012 .e .e) .e) (.n 0x5bb315e92 .e .e)))))
private def dead_4 : BST :=
  (.n 0x598aed20a dead_4_c0 dead_4_c1)
private def dead_5_c0 : BST :=
  (.n 0x26c57680c16 (.n 0x26c55880f12 (.n 0x26494c60705 (.n 0x26454c70607 (.n 0x598af490a (.n 0x598aed00a (.n 0x508aed01c .e .e) .e) (.n 0x26454c60a12 (.n 0x2645407090a .e .e) .e)) (.n 0x2649406090a (.n 0x26454c70803 (.n 0x26454c70705 .e .e) .e) (.n 0x26494c60607 .e .e))) (.n 0x264b4030507 (.n 0x264a4c50607 (.n 0x264a405090a (.n 0x26494c60803 .e .e) .e) (.n 0x264a4c50803 (.n 0x264a4c50705 .e .e) .e)) (.n 0x264b4c30283 (.n 0x264b4040503 (.n 0x264b4038505 .e .e) .e) (.n 0x26c55698e12 .e .e)))) (.n 0x26c56498e0c (.n 0x26c55a98e12 (.n 0x26c558a8c16 (.n 0x26c55898e12 (.n 0x26c55894e12 .e .e) .e) (.n 0x26c558a8e09 (.n 0x26c558a8d14 .e .e) .e)) (.n 0x26c56098e0e (.n 0x26c55e98e12 (.n 0x26c55c98e10 .e .e) .e) (.n 0x26c56298e12 .e .e))) (.n 0x26c56e98e12 (.n 0x26c56a98e12 (.n 0x26c56898e07 (.n 0x26c56698e12 .e .e) .e) (.n 0x26c56c98e05 .e .e)) (.n 0x26c57480e0a (.n 0x26c57298e12 (.n 0x26c57098e03 .e .e) .e) (.n 0x26c57498c14 .e .e))))) (.n 0x26c57a7090b (.n 0x26c57698e0a (.n 0x26c57680f9c (.n 0x26c57680e0a (.n 0x26c57680e09 (.n 0x26c57680d14 .e .e) .e) (.n 0x26c57680e1b (.n 0x26c57680e17 .e .e) .e)) (.n 0x26c5768ce0a (.n 0x26c57688e0a (.n 0x26c57684e0a .e .e) .e) (.n 0x26c57690e0a .e .e))) (.n 0x26c5787090a (.n 0x26c576a0e0a (.n 0x26c5769ce0a (.n 0x26c57698e12 .e .e) .e) (.n 0x26c576a8e0a (.n 0x26c576a4e0a .e .e) .e)) (.n 0x26c57a70909 (.n 0x26c57a68a12 (.n 0x26c57a60b12 .e .e) .e) (.n 0x26c57a7090a .e .e)))) (.n 0x26c5807090a (.n 0x26c57aece0a (.n 0x26c57a70d92 (.n 0x26c57a70b92 (.n 0x26c57a7098a .e .e) .e) (.n 0x26c57a98e12 (.n 0x26c57a7ce12 .e .e) .e)) (.n 0x26c57e7090a (.n 0x26c57cece0a (.n 0x26c57c7090a .e .e) .e) (.n 0x26c57eece0a .e .e))) (.n 0x26c584ece0a (.n 0x26c582ece0a (.n 0x26c5827090a (.n 0x26c580ece0a .e .e) .e) (.n 0x26c5847090a .e .e)) (.n 0x26c58860a09 (.n 0x26c586ece0a (.n 0x26c5867090a .e .e) .e) (.n 0x26c5887090a .e .e))))))
private def dead_5_c1 : BST :=
  (.n 0x284558a8e12 (.n 0x26cb90dd005 (.n 0x26ca92b1312 (.n 0x26c88af4e12 (.n 0x26c77680c14 (.n 0x26c758a8c14 (.n 0x26c75880e12 .e .e) .e) (.n 0x26c88aed01c (.n 0x26c77a60a12 .e .e) .e)) (.n 0x26ca90ed014 (.n 0x26c990f4c12 (.n 0x26c990ed018 .e .e) .e) (.n 0x26ca90f4a12 .e .e))) (.n 0x26cb90b1012 (.n 0x26cb8ab1312 (.n 0x26ca92f490a (.n 0x26ca92ed00a .e .e) .e) (.n 0x26cb8af490a (.n 0x26cb8aed00a .e .e) .e)) (.n 0x26cb90cd00c (.n 0x26cb90c500e (.n 0x26cb90bd010 .e .e) .e) (.n 0x26cb90d5007 .e .e)))) (.n 0x28455880e12 (.n 0x27c55880e12 (.n 0x26cb90f4705 (.n 0x26cb90f4607 (.n 0x26cb90e5003 .e .e) .e) (.n 0x27455898e12 (.n 0x26cb90f4803 .e .e) .e)) (.n 0x27c57a60a12 (.n 0x27c57680c14 (.n 0x27c558a8c14 .e .e) .e) (.n 0x28455680e12 .e .e))) (.n 0x28455890e12 (.n 0x28455888e12 (.n 0x28455884e12 (.n 0x28455880e92 .e .e) .e) (.n 0x2845588ce12 .e .e)) (.n 0x284558a0e12 (.n 0x2845589ce12 (.n 0x28455898e12 .e .e) .e) (.n 0x284558a4e12 .e .e))))) (.n 0x28456684e0c (.n 0x28456284e0e (.n 0x28455e98e10 (.n 0x28455e84e10 (.n 0x28455e80e12 (.n 0x28455c80e10 .e .e) .e) (.n 0x28455e8ce10 (.n 0x28455e88e10 .e .e) .e)) (.n 0x28456080e0e (.n 0x28455ea4e10 (.n 0x28455e9ce10 .e .e) .e) (.n 0x28456280e12 .e .e))) (.n 0x28456480e0c (.n 0x28456298e0e (.n 0x2845628ce0e (.n 0x28456288e0e .e .e) .e) (.n 0x284562a0e0e (.n 0x2845629ce0e .e .e) .e)) (.n 0x28456680e10 (.n 0x28456680e0e (.n 0x28456680e0c .e .e) .e) (.n 0x28456680e12 .e .e)))) (.n 0x28456a90e07 (.n 0x28456880e07 (.n 0x28456690e0c (.n 0x2845668ce0c (.n 0x28456688e0c .e .e) .e) (.n 0x2845669ce0c (.n 0x28456698e0c .e .e) .e)) (.n 0x28456a88e07 (.n 0x28456a84e07 (.n 0x28456a80e12 .e .e) .e) (.n 0x28456a8ce07 .e .e))) (.n 0x28456e80e05 (.n 0x28456acd01c (.n 0x28456a9ce07 (.n 0x28456a98e07 .e .e) .e) (.n 0x28456c80e05 .e .e)) (.n 0x28456e80e12 (.n 0x28456e80e10 (.n 0x28456e80e07 .e .e) .e) (.n 0x28456e84e05 .e .e))))))
private def dead_5_c2 : BST :=
  (.n 0x284576a8c14 (.n 0x28457680c14 (.n 0x28457280e12 (.n 0x28456ecd01c (.n 0x28456e9ce05 (.n 0x28456e98e05 (.n 0x28456e8ce05 .e .e) .e) (.n 0x28456ec501c (.n 0x28456ea0e05 .e .e) .e)) (.n 0x28457280e07 (.n 0x28457280e03 (.n 0x28457080e03 .e .e) .e) (.n 0x28457280e0e .e .e))) (.n 0x284572a4e03 (.n 0x2845728ce03 (.n 0x28457288e03 (.n 0x28457284e03 .e .e) .e) (.n 0x2845729ce03 (.n 0x28457298e03 .e .e) .e)) (.n 0x284572dd01c (.n 0x284572cd01c (.n 0x284572bd01c .e .e) .e) (.n 0x28457480c14 .e .e)))) (.n 0x28457680e14 (.n 0x28457680e0a (.n 0x28457680e03 (.n 0x28457680e02 (.n 0x28457680e01 .e .e) .e) (.n 0x28457680e07 (.n 0x28457680e05 .e .e) .e)) (.n 0x28457680e10 (.n 0x28457680e0e (.n 0x28457680e0c .e .e) .e) (.n 0x28457680e12 .e .e))) (.n 0x28457690c14 (.n 0x28457688c14 (.n 0x28457684c14 (.n 0x28457680e18 .e .e) .e) (.n 0x2845768cc14 .e .e)) (.n 0x284576a0c14 (.n 0x2845769cc14 (.n 0x28457698c14 .e .e) .e) (.n 0x284576a4c14 .e .e))))) (.n 0x28457ee4e03 (.n 0x28457acce0c (.n 0x284576dd01c (.n 0x284576c501c (.n 0x284576bd01c (.n 0x284576b101c .e .e) .e) (.n 0x284576d501c (.n 0x284576cd01c .e .e) .e)) (.n 0x28457abce10 (.n 0x28457ab0e12 (.n 0x284576e501c .e .e) .e) (.n 0x28457ac4e0e .e .e))) (.n 0x28457ccce0c (.n 0x28457ae4e03 (.n 0x28457adce05 (.n 0x28457ad4e07 .e .e) .e) (.n 0x28457cbce10 (.n 0x28457aecc14 .e .e) .e)) (.n 0x28457ec4e0e (.n 0x28457cecc14 (.n 0x28457cdce05 .e .e) .e) (.n 0x28457ecce0c .e .e)))) (.n 0x284586ecc14 (.n 0x284582e4e03 (.n 0x284580ecc14 (.n 0x284580cce0c (.n 0x28457eecc14 .e .e) .e) (.n 0x284582dce05 (.n 0x284582d4e07 .e .e) .e)) (.n 0x284584ecc14 (.n 0x284584dce05 (.n 0x284582ecc14 .e .e) .e) (.n 0x284586e4e03 .e .e))) (.n 0x284a92bd010 (.n 0x284a8aed014 (.n 0x28498aed018 (.n 0x284588ecc14 .e .e) .e) (.n 0x284a92b1012 .e .e)) (.n 0x284a92d5007 (.n 0x284a92cd00c (.n 0x284a92c500e .e .e) .e) (.n 0x284a92dd005 .e .e))))))
private def dead_5_c3 : BST :=
  (.n 0x29c57688c0a (.n 0x294d9498a12 (.n 0x28cd4c60a12 (.n 0x284b8add005 (.n 0x284b8ac500e (.n 0x284b8abd010 (.n 0x284b8ab1012 .e .e) .e) (.n 0x284b8ad5007 (.n 0x284b8acd00c .e .e) .e)) (.n 0x284d8af4e12 (.n 0x284d8aed01c (.n 0x284b8ae5003 .e .e) .e) (.n 0x28cd407090a .e .e))) (.n 0x28d04070705 (.n 0x28cd4c70803 (.n 0x28cd4c70705 (.n 0x28cd4c70607 .e .e) .e) (.n 0x28d04070607 (.n 0x28d04060a12 .e .e) .e)) (.n 0x294d9080e12 (.n 0x294d8a98e12 (.n 0x28d04070803 .e .e) .e) (.n 0x294d9298c12 .e .e)))) (.n 0x29c55880d12 (.n 0x29509280c12 (.n 0x294d9698705 (.n 0x294d9698607 (.n 0x294d968090a .e .e) .e) (.n 0x29508a80e12 (.n 0x294d9698803 .e .e) .e)) (.n 0x29509680705 (.n 0x29509680607 (.n 0x29509480a12 .e .e) .e) (.n 0x29509680803 .e .e))) (.n 0x29c57680c09 (.n 0x29c558a8c09 (.n 0x29c55898e12 (.n 0x29c55894c12 .e .e) .e) (.n 0x29c57480c0a .e .e)) (.n 0x29c57680d98 (.n 0x29c57680c17 (.n 0x29c57680c0a .e .e) .e) (.n 0x29c57680e0a .e .e))))) (.n 0x29c5826090a (.n 0x29c57a60b92 (.n 0x29c576a8c0a (.n 0x29c5769cc0a (.n 0x29c57690c0a (.n 0x29c5768cc0a .e .e) .e) (.n 0x29c576a4c0a (.n 0x29c576a0c0a .e .e) .e)) (.n 0x29c57a6090a (.n 0x29c57a60909 (.n 0x29c5786090a .e .e) .e) (.n 0x29c57a6090b .e .e))) (.n 0x29c57cecc0a (.n 0x29c57a98c12 (.n 0x29c57a7090a (.n 0x29c57a6cc12 .e .e) .e) (.n 0x29c57c6090a (.n 0x29c57aecc0a .e .e) .e)) (.n 0x29c5806090a (.n 0x29c57eecc0a (.n 0x29c57e6090a .e .e) .e) (.n 0x29c580ecc0a .e .e)))) (.n 0x29ca8aed00a (.n 0x29c5886090a (.n 0x29c584ecc0a (.n 0x29c5846090a (.n 0x29c582ecc0a .e .e) .e) (.n 0x29c586ecc0a (.n 0x29c5866090a .e .e) .e)) (.n 0x29c88aed018 (.n 0x29c75880c12 (.n 0x29c588ecc0a .e .e) .e) (.n 0x29c88af4c12 .e .e))) (.n 0x29ca90cd00c (.n 0x29ca90bd010 (.n 0x29ca90b1012 (.n 0x29ca8af490a .e .e) .e) (.n 0x29ca90c500e .e .e)) (.n 0x29ca90e5003 (.n 0x29ca90dd005 (.n 0x29ca90d5007 .e .e) .e) (.n 0x29ca90f4607 .e .e))))))
private def dead_5_c4 : BST :=
  (.n 0x2b457aeca0a (.n 0x2b457480a0a (.n 0x2ac56680e0c (.n 0x29d2948090a (.n 0x29d08af4c12 (.n 0x29d08aed018 (.n 0x29ca90f4803 .e .e) .e) (.n 0x29d29080c12 (.n 0x29d1406090a .e .e) .e)) (.n 0x2ac55e80e10 (.n 0x2ac55880e12 (.n 0x2a455880c12 .e .e) .e) (.n 0x2ac56280e0e .e .e))) (.n 0x2ad38af4c12 (.n 0x2ac57280e03 (.n 0x2ac56e80e05 (.n 0x2ac56a80e07 .e .e) .e) (.n 0x2ad38aed018 (.n 0x2ac57680c14 .e .e) .e)) (.n 0x2b455898e12 (.n 0x2b455894a12 (.n 0x2b455880b12 .e .e) .e) (.n 0x2b4558a8a09 .e .e)))) (.n 0x2b4576a4a0a (.n 0x2b457688a0a (.n 0x2b457680b94 (.n 0x2b457680a0a (.n 0x2b457680a09 .e .e) .e) (.n 0x2b457680e0a (.n 0x2b457680d94 .e .e) .e)) (.n 0x2b45769ca0a (.n 0x2b457690a0a (.n 0x2b45768ca0a .e .e) .e) (.n 0x2b4576a0a0a .e .e))) (.n 0x2b457a5090b (.n 0x2b457a50909 (.n 0x2b45785090a (.n 0x2b4576a8a0a .e .e) .e) (.n 0x2b457a5090a .e .e)) (.n 0x2b457a7090a (.n 0x2b457a6ca12 (.n 0x2b457a5ca12 .e .e) .e) (.n 0x2b457a98a12 .e .e))))) (.n 0x2b4990c500e (.n 0x2b45865090a (.n 0x2b4580eca0a (.n 0x2b457e5090a (.n 0x2b457ceca0a (.n 0x2b457c5090a .e .e) .e) (.n 0x2b45805090a (.n 0x2b457eeca0a .e .e) .e)) (.n 0x2b45845090a (.n 0x2b4582eca0a (.n 0x2b45825090a .e .e) .e) (.n 0x2b4584eca0a .e .e))) (.n 0x2b488af4a12 (.n 0x2b4588eca0a (.n 0x2b45885090a (.n 0x2b4586eca0a .e .e) .e) (.n 0x2b488aed014 (.n 0x2b475880a12 .e .e) .e)) (.n 0x2b4990b1012 (.n 0x2b498af490a (.n 0x2b498aed00a .e .e) .e) (.n 0x2b4990bd010 .e .e)))) (.n 0x2b529080a12 (.n 0x2b4990f4705 (.n 0x2b4990dd005 (.n 0x2b4990d5007 (.n 0x2b4990cd00c .e .e) .e) (.n 0x2b4990f4607 (.n 0x2b4990e5003 .e .e) .e)) (.n 0x2b508af4a12 (.n 0x2b508aed014 (.n 0x2b4990f4803 .e .e) .e) (.n 0x2b51405090a .e .e))) (.n 0x2c455880e12 (.n 0x2b538af490a (.n 0x2b538aed00a (.n 0x2b52928090a .e .e) .e) (.n 0x2bc55880a12 .e .e)) (.n 0x2c456680e0c (.n 0x2c456280e0e (.n 0x2c455e80e10 .e .e) .e) (.n 0x2c456a80e07 .e .e))))))
private def dead_5_c5 : BST :=
  (.n 0x2cc5668070a (.n 0x2cc55e8080a (.n 0x2cc55880f92 (.n 0x2cc55880909 (.n 0x2c568aed014 (.n 0x2c457680c14 (.n 0x2c457280e03 .e .e) .e) (.n 0x2cc5568090a (.n 0x2c568af4a12 .e .e) .e)) (.n 0x2cc55880b92 (.n 0x2cc5588090b (.n 0x2cc5588090a .e .e) .e) (.n 0x2cc55880d92 .e .e))) (.n 0x2cc5589c90a (.n 0x2cc5589090a (.n 0x2cc5588c90a (.n 0x2cc5588890a .e .e) .e) (.n 0x2cc55899012 (.n 0x2cc55898e12 .e .e) .e)) (.n 0x2cc558a890a (.n 0x2cc558a490a (.n 0x2cc558a090a .e .e) .e) (.n 0x2cc55c8080a .e .e)))) (.n 0x2cc5628090a (.n 0x2cc55e8c80a (.n 0x2cc55e80d90 (.n 0x2cc55e80b90 (.n 0x2cc55e8090a .e .e) .e) (.n 0x2cc55e8880a (.n 0x2cc55e80f90 .e .e) .e)) (.n 0x2cc5608070a (.n 0x2cc55ea480a (.n 0x2cc55e9c80a .e .e) .e) (.n 0x2cc5628070a .e .e))) (.n 0x2cc5628c70a (.n 0x2cc56280f8e (.n 0x2cc56280d8e (.n 0x2cc56280b8e .e .e) .e) (.n 0x2cc5628870a .e .e)) (.n 0x2cc5648060a (.n 0x2cc562a070a (.n 0x2cc5629c70a .e .e) .e) (.n 0x2cc5668060a .e .e))))) (.n 0x2cc56e80505 (.n 0x2cc56a80507 (.n 0x2cc5668860a (.n 0x2cc56680b8c (.n 0x2cc5668090a (.n 0x2cc5668080a .e .e) .e) (.n 0x2cc56680f8c (.n 0x2cc56680d8c .e .e) .e)) (.n 0x2cc5669c60a (.n 0x2cc5669060a (.n 0x2cc5668c60a .e .e) .e) (.n 0x2cc56880507 .e .e))) (.n 0x2cc56a8c507 (.n 0x2cc56a80d87 (.n 0x2cc56a80b87 (.n 0x2cc56a8090a .e .e) .e) (.n 0x2cc56a88507 (.n 0x2cc56a80f87 .e .e) .e)) (.n 0x2cc56acd00a (.n 0x2cc56a9c507 (.n 0x2cc56a90507 .e .e) .e) (.n 0x2cc56c80505 .e .e)))) (.n 0x2cc56ec500a (.n 0x2cc56e80f85 (.n 0x2cc56e8090a (.n 0x2cc56e8080a (.n 0x2cc56e80507 .e .e) .e) (.n 0x2cc56e80d85 (.n 0x2cc56e80b85 .e .e) .e)) (.n 0x2cc56e9c505 (.n 0x2cc56e8c505 (.n 0x2cc56e88505 .e .e) .e) (.n 0x2cc56ea0505 .e .e))) (.n 0x2cc5728070a (.n 0x2cc57280503 (.n 0x2cc57080503 (.n 0x2cc56ecd00a .e .e) .e) (.n 0x2cc57280507 .e .e)) (.n 0x2cc57280d83 (.n 0x2cc57280b83 (.n 0x2cc5728090a .e .e) .e) (.n 0x2cc57280f83 .e .e))))))
private def dead_5_c6 : BST :=
  (.n 0x2cc57a4860a (.n 0x2cc576cd00a (.n 0x2cc57680507 (.n 0x2cc572dd00a (.n 0x2cc572a4503 (.n 0x2cc5729c503 (.n 0x2cc5728c503 .e .e) .e) (.n 0x2cc572cd00a (.n 0x2cc572bd00a .e .e) .e)) (.n 0x2cc57680503 (.n 0x2cc57680502 (.n 0x2cc57680501 .e .e) .e) (.n 0x2cc57680505 .e .e))) (.n 0x2cc57680c0a (.n 0x2cc5768080a (.n 0x2cc5768070a (.n 0x2cc5768060a .e .e) .e) (.n 0x2cc57680a0a (.n 0x2cc5768090a .e .e) .e)) (.n 0x2cc576bd00a (.n 0x2cc576b100a (.n 0x2cc57680e0a .e .e) .e) (.n 0x2cc576c500a .e .e)))) (.n 0x2cc57a38585 (.n 0x2cc57840503 (.n 0x2cc576e500a (.n 0x2cc576dd00a (.n 0x2cc576d500a .e .e) .e) (.n 0x2cc57838505 (.n 0x2cc57830507 .e .e) .e)) (.n 0x2cc57a38505 (.n 0x2cc57a30587 (.n 0x2cc57a30507 .e .e) .e) (.n 0x2cc57a38507 .e .e))) (.n 0x2cc57a48501 (.n 0x2cc57a40583 (.n 0x2cc57a40507 (.n 0x2cc57a40503 .e .e) .e) (.n 0x2cc57a4070a .e .e)) (.n 0x2cc57a48505 (.n 0x2cc57a48503 (.n 0x2cc57a48502 .e .e) .e) (.n 0x2cc57a48507 .e .e))))) (.n 0x2cc57acc60a (.n 0x2cc57a7090a (.n 0x2cc57a5c803 (.n 0x2cc57a5090a (.n 0x2cc57a4880a (.n 0x2cc57a4870a .e .e) .e) (.n 0x2cc57a5c705 (.n 0x2cc57a5c607 .e .e) .e)) (.n 0x2cc57a6c705 (.n 0x2cc57a6c607 (.n 0x2cc57a6090a .e .e) .e) (.n 0x2cc57a6c803 .e .e))) (.n 0x2cc57a98705 (.n 0x2cc57a7c803 (.n 0x2cc57a7c705 (.n 0x2cc57a7c607 .e .e) .e) (.n 0x2cc57a98607 (.n 0x2cc57a8090a .e .e) .e)) (.n 0x2cc57abc80a (.n 0x2cc57ab090a (.n 0x2cc57a98803 .e .e) .e) (.n 0x2cc57ac470a .e .e)))) (.n 0x2cc57e38505 (.n 0x2cc57c40503 (.n 0x2cc57ae4503 (.n 0x2cc57adc505 (.n 0x2cc57ad4507 .e .e) .e) (.n 0x2cc57c38505 (.n 0x2cc57c30507 .e .e) .e)) (.n 0x2cc57cdc505 (.n 0x2cc57ccc60a (.n 0x2cc57cbc80a .e .e) .e) (.n 0x2cc57e30507 .e .e))) (.n 0x2cc58030507 (.n 0x2cc57ecc60a (.n 0x2cc57ec470a (.n 0x2cc57e40503 .e .e) .e) (.n 0x2cc57ee4503 .e .e)) (.n 0x2cc58238505 (.n 0x2cc58230507 (.n 0x2cc580cc60a .e .e) .e) (.n 0x2cc58240503 .e .e))))))
private def dead_5_c7 : BST :=
  (.n 0x2cd58abd010 (.n 0x2cd08abd010 (.n 0x2cc88acd00c (.n 0x2cc58640503 (.n 0x2cc58438505 (.n 0x2cc582e4503 (.n 0x2cc582dc505 .e .e) .e) (.n 0x2cc584dc505 .e .e)) (.n 0x2cc88abd010 (.n 0x2cc88ab1012 (.n 0x2cc586e4503 .e .e) .e) (.n 0x2cc88ac500e .e .e))) (.n 0x2cc88af4705 (.n 0x2cc88ae5003 (.n 0x2cc88add005 (.n 0x2cc88ad5007 .e .e) .e) (.n 0x2cc88af4607 .e .e)) (.n 0x2ccd8af490a (.n 0x2ccd8aed00a (.n 0x2cc88af4803 .e .e) .e) (.n 0x2cd08ab1012 .e .e)))) (.n 0x2cd14038505 (.n 0x2cd08ae5003 (.n 0x2cd08ad5007 (.n 0x2cd08acd00c (.n 0x2cd08ac500e .e .e) .e) (.n 0x2cd08add005 .e .e)) (.n 0x2cd08af4803 (.n 0x2cd08af4705 (.n 0x2cd08af4607 .e .e) .e) (.n 0x2cd14030507 .e .e))) (.n 0x2cd29080803 (.n 0x2cd29080607 (.n 0x2cd28a8090a (.n 0x2cd14040503 .e .e) .e) (.n 0x2cd29080705 .e .e)) (.n 0x2cd38af490a (.n 0x2cd38aed00a .e .e) (.n 0x2cd58ab1012 .e .e))))) (.n 0x2cd88af4705 (.n 0x2cd68af490a (.n 0x2cd58ae5003 (.n 0x2cd58ad5007 (.n 0x2cd58acd00c (.n 0x2cd58ac500e .e .e) .e) (.n 0x2cd58add005 .e .e)) (.n 0x2cd58af4803 (.n 0x2cd58af4705 (.n 0x2cd58af4607 .e .e) .e) (.n 0x2cd68aed00a .e .e))) (.n 0x2cd88ad5007 (.n 0x2cd88ac500e (.n 0x2cd88abd010 (.n 0x2cd88ab1012 .e .e) .e) (.n 0x2cd88acd00c .e .e)) (.n 0x2cd88ae5003 (.n 0x2cd88add005 .e .e) (.n 0x2cd88af4607 .e .e)))) (.n 0x2dd98abd010 (.n 0x2dc56680e0c (.n 0x2dc55e80e10 (.n 0x2dc55880e12 (.n 0x2cd88af4803 .e .e) .e) (.n 0x2dc56280e0e .e .e)) (.n 0x2dc57280e03 (.n 0x2dc56e80e05 (.n 0x2dc56a80e07 .e .e) .e) (.n 0x2dd98ab1012 .e .e))) (.n 0x2dd98ae5003 (.n 0x2dd98ad5007 (.n 0x2dd98acd00c (.n 0x2dd98ac500e .e .e) .e) (.n 0x2dd98add005 .e .e)) (.n 0x2dd98af4705 (.n 0x2dd98af4607 .e .e) (.n 0x2dd98af4803 .e .e))))))
private def dead_5 : BST :=
  (.n 0x29ca90f4705 (.n 0x28456e88e05 (.n 0x26c588ece0a dead_5_c0 dead_5_c1) (.n 0x284a92e5003 dead_5_c2 dead_5_c3)) (.n 0x2cc57288503 (.n 0x2c456e80e05 dead_5_c4 dead_5_c5) (.n 0x2cc582d4507 dead_5_c6 dead_5_c7)))
private def dead_6_c0 : BST :=
  (.n 0x1362ab407090a (.n 0x2cc57280503 (.n 0x28457680c14 (.n 0x28456280e0e (.n 0x26c57a7090a (.n 0x26c57680e0a (.n 0x26c55898e12 .e .e) .e) (.n 0x28455e80e10 (.n 0x28455880e12 .e .e) .e)) (.n 0x28456e80e05 (.n 0x28456a80e07 (.n 0x28456680e0c .e .e) .e) (.n 0x28457280e03 .e .e))) (.n 0x2cc55e8080a (.n 0x2b457680a0a (.n 0x29c57a6090a (.n 0x29c57680c0a .e .e) .e) (.n 0x2cc5588090a (.n 0x2b457a5090a .e .e) .e)) (.n 0x2cc56a80507 (.n 0x2cc5668060a (.n 0x2cc5628070a .e .e) .e) (.n 0x2cc56e80505 .e .e)))) (.n 0x1322a63830283 (.n 0x1322a03838505 (.n 0x2cc57a40503 (.n 0x2cc57a38505 (.n 0x2cc57a30507 .e .e) .e) (.n 0x1322a03830507 (.n 0x1322a0305090a .e .e) .e)) (.n 0x1322a63050705 (.n 0x1322a63050607 (.n 0x1322a03840503 .e .e) .e) (.n 0x1322a63050803 .e .e))) (.n 0x1325202830507 (.n 0x1324a03040503 (.n 0x1324a03038505 (.n 0x1324a03030507 .e .e) .e) (.n 0x1324a63030283 .e .e)) (.n 0x1325262830283 (.n 0x1325202840503 (.n 0x1325202838505 .e .e) .e) (.n 0x1325a01828283 .e .e))))) (.n 0x1362ac4c70807 (.n 0x1362ac4070b92 (.n 0x1362ac4068a12 (.n 0x1362ab4c70705 (.n 0x1362ab4c70607 (.n 0x1362ab4c60a12 .e .e) .e) (.n 0x1362ac4060b12 (.n 0x1362ab4c70803 .e .e) .e)) (.n 0x1362ac407090b (.n 0x1362ac407090a (.n 0x1362ac4070909 .e .e) .e) (.n 0x1362ac407098a .e .e))) (.n 0x1362ac467090a (.n 0x1362ac407ce12 (.n 0x1362ac407490a (.n 0x1362ac4070d92 .e .e) .e) (.n 0x1362ac447090a (.n 0x1362ac427090a .e .e) .e)) (.n 0x1362ac4c60a12 (.n 0x1362ac4a60a12 (.n 0x1362ac487090a .e .e) .e) (.n 0x1362ac4c70707 .e .e)))) (.n 0x1362ac4c70a12 (.n 0x1362ac4c70907 (.n 0x1362ac4c70902 (.n 0x1362ac4c70901 (.n 0x1362ac4c7080e .e .e) .e) (.n 0x1362ac4c70905 (.n 0x1362ac4c70903 .e .e) .e)) (.n 0x1362ac4c7090e (.n 0x1362ac4c7090c (.n 0x1362ac4c7090a .e .e) .e) (.n 0x1362ac4c70910 .e .e))) (.n 0x1362ac527090a (.n 0x1362ac4e7090a (.n 0x1362ac4c80e12 (.n 0x1362ac4c70c12 .e .e) .e) (.n 0x1362ac507090a .e .e)) (.n 0x1362ad407090a (.n 0x1362ac547090a (.n 0x1362ac5460a09 .e .e) .e) (.n 0x1362ad4c60a12 .e .e))))))
private def dead_6_c1 : BST :=
  (.n 0x1362b3407070a (.n 0x1362b04c60a0e (.n 0x1362af427080a (.n 0x1362af407088a (.n 0x1362ae407080a (.n 0x1362ad4c70803 (.n 0x1362ad4c70705 .e .e) .e) (.n 0x1362ae4c70605 (.n 0x1362ae4c60a10 .e .e) .e)) (.n 0x1362af4070d90 (.n 0x1362af4070b90 (.n 0x1362af407090a .e .e) .e) (.n 0x1362af407ce10 .e .e))) (.n 0x1362af4c70803 (.n 0x1362af4c60a12 (.n 0x1362af467080a (.n 0x1362af447080a .e .e) .e) (.n 0x1362af4c70705 (.n 0x1362af4c70607 .e .e) .e)) (.n 0x1362af527080a (.n 0x1362af4e7080a (.n 0x1362af4c7080a .e .e) .e) (.n 0x1362b0407070a .e .e)))) (.n 0x1362b14c70607 (.n 0x1362b1407ce0e (.n 0x1362b1407090a (.n 0x1362b1407078a (.n 0x1362b04c70603 .e .e) .e) (.n 0x1362b14070d8e (.n 0x1362b14070b8e .e .e) .e)) (.n 0x1362b1467070a (.n 0x1362b1447070a (.n 0x1362b1427070a .e .e) .e) (.n 0x1362b14c60a12 .e .e))) (.n 0x1362b1507070a (.n 0x1362b14c70803 (.n 0x1362b14c7070a (.n 0x1362b14c70705 .e .e) .e) (.n 0x1362b14e7070a .e .e)) (.n 0x1362b3407060a (.n 0x1362b24c60a0c (.n 0x1362b2407060a .e .e) .e) (.n 0x1362b3407068a .e .e))))) (.n 0x1362b54270507 (.n 0x1362b34c70607 (.n 0x1362b3427060a (.n 0x1362b34070b8c (.n 0x1362b3407090a (.n 0x1362b3407080a .e .e) .e) (.n 0x1362b3407ce0c (.n 0x1362b34070d8c .e .e) .e)) (.n 0x1362b3487060a (.n 0x1362b3467060a (.n 0x1362b3447060a .e .e) .e) (.n 0x1362b34c60a12 .e .e))) (.n 0x1362b54070508 (.n 0x1362b44070507 (.n 0x1362b34e7060a (.n 0x1362b34c7060a .e .e) .e) (.n 0x1362b44c70283 (.n 0x1362b44c60a07 .e .e) .e)) (.n 0x1362b54070d87 (.n 0x1362b54070b87 (.n 0x1362b5407090a .e .e) .e) (.n 0x1362b5407ce07 .e .e)))) (.n 0x1362b64070505 (.n 0x1362b54c70607 (.n 0x1362b54870507 (.n 0x1362b54670507 (.n 0x1362b54470507 .e .e) .e) (.n 0x1362b54c70507 (.n 0x1362b54c60a12 .e .e) .e)) (.n 0x1362b54e70507 (.n 0x1362b54c70803 (.n 0x1362b54c70705 .e .e) .e) (.n 0x1362b56680e0a .e .e))) (.n 0x1362b7407080a (.n 0x1362b74070506 (.n 0x1362b74070505 (.n 0x1362b64c60a05 .e .e) .e) (.n 0x1362b74070507 .e .e)) (.n 0x1362b74070d85 (.n 0x1362b74070b85 (.n 0x1362b7407090a .e .e) .e) (.n 0x1362b7407ce05 .e .e))))))
private def dead_6_c2 : BST :=
  (.n 0x1362bb407080a (.n 0x1362b94670503 (.n 0x1362b84c60a03 (.n 0x1362b74e70505 (.n 0x1362b74c60a12 (.n 0x1362b74670505 (.n 0x1362b74470505 .e .e) .e) (.n 0x1362b74c70705 (.n 0x1362b74c70505 .e .e) .e)) (.n 0x1362b76680e0a (.n 0x1362b76280e0a (.n 0x1362b75070505 .e .e) .e) (.n 0x1362b84070503 .e .e))) (.n 0x1362b94070b83 (.n 0x1362b94070507 (.n 0x1362b94070504 (.n 0x1362b94070503 .e .e) .e) (.n 0x1362b9407090a (.n 0x1362b9407070a .e .e) .e)) (.n 0x1362b94270503 (.n 0x1362b9407ce03 (.n 0x1362b94070d83 .e .e) .e) (.n 0x1362b94470503 .e .e)))) (.n 0x1362bb4060a0a (.n 0x1362b95e80e0a (.n 0x1362b94c70803 (.n 0x1362b94c70503 (.n 0x1362b94c60a12 .e .e) .e) (.n 0x1362b95270503 (.n 0x1362b94e70503 .e .e) .e)) (.n 0x1362ba4060a0a (.n 0x1362b96e80e0a (.n 0x1362b96680e0a .e .e) .e) (.n 0x1362bb4060a09 .e .e))) (.n 0x1362bb4070503 (.n 0x1362bb4070501 (.n 0x1362bb406cc14 (.n 0x1362bb4060b94 .e .e) .e) (.n 0x1362bb4070502 .e .e)) (.n 0x1362bb407060a (.n 0x1362bb4070507 (.n 0x1362bb4070505 .e .e) .e) (.n 0x1362bb407070a .e .e))))) (.n 0x1362bc3830507 (.n 0x1362bb5060a0a (.n 0x1362bb4660a0a (.n 0x1362bb4070c0a (.n 0x1362bb4070a0a (.n 0x1362bb407090a .e .e) .e) (.n 0x1362bb4460a0a (.n 0x1362bb4260a0a .e .e) .e)) (.n 0x1362bb4c60a12 (.n 0x1362bb4c60a0a (.n 0x1362bb4860a0a .e .e) .e) (.n 0x1362bb4e60a0a .e .e))) (.n 0x1362bb6680e0a (.n 0x1362bb5880e0a (.n 0x1362bb5460a0a (.n 0x1362bb5260a0a .e .e) .e) (.n 0x1362bb6280e0a (.n 0x1362bb5e80e0a .e .e) .e)) (.n 0x1362bb7280e0a (.n 0x1362bb6e80e0a (.n 0x1362bb6a80e0a .e .e) .e) (.n 0x1362bc305090a .e .e)))) (.n 0x1362bd3834507 (.n 0x1362bd305098a (.n 0x1362bd3050909 (.n 0x1362bc3840503 (.n 0x1362bc3838505 .e .e) .e) (.n 0x1362bd305090b (.n 0x1362bd305090a .e .e) .e)) (.n 0x1362bd3830508 (.n 0x1362bd3660a12 (.n 0x1362bd305ca12 .e .e) .e) (.n 0x1362bd3830587 .e .e))) (.n 0x1362bd3840504 (.n 0x1362bd3838585 (.n 0x1362bd3838507 (.n 0x1362bd3838506 .e .e) .e) (.n 0x1362bd383c505 .e .e)) (.n 0x1362bd384070a (.n 0x1362bd3840583 (.n 0x1362bd3840507 .e .e) .e) (.n 0x1362bd3844503 .e .e))))))
private def dead_6_c3 : BST :=
  (.n 0x1362bf3840503 (.n 0x1362bd4c70705 (.n 0x1362bd385c803 (.n 0x1362bd384870a (.n 0x1362bd3848505 (.n 0x1362bd3848503 (.n 0x1362bd3848502 .e .e) .e) (.n 0x1362bd384860a (.n 0x1362bd3848507 .e .e) .e)) (.n 0x1362bd385c607 (.n 0x1362bd385090a (.n 0x1362bd384880a .e .e) .e) (.n 0x1362bd385c705 .e .e))) (.n 0x1362bd3e70705 (.n 0x1362bd386c705 (.n 0x1362bd386c607 (.n 0x1362bd386090a .e .e) .e) (.n 0x1362bd3e70607 (.n 0x1362bd386c803 .e .e) .e)) (.n 0x1362bd4c60a12 (.n 0x1362bd407090a (.n 0x1362bd3e70803 .e .e) .e) (.n 0x1362bd4c70607 .e .e)))) (.n 0x1362be3830507 (.n 0x1362bd6a70507 (.n 0x1362bd5e7080a (.n 0x1362bd587090a (.n 0x1362bd4c70803 .e .e) .e) (.n 0x1362bd667060a (.n 0x1362bd627070a .e .e) .e)) (.n 0x1362bd7660a0a (.n 0x1362bd7270503 (.n 0x1362bd6e70505 .e .e) .e) (.n 0x1362be305090a .e .e))) (.n 0x1362be6e70505 (.n 0x1362be5e7080a (.n 0x1362be3840503 (.n 0x1362be3838505 .e .e) .e) (.n 0x1362be667060a .e .e)) (.n 0x1362bf3830507 (.n 0x1362bf305090a (.n 0x1362be7660a0a .e .e) .e) (.n 0x1362bf3838505 .e .e))))) (.n 0x1362c33840503 (.n 0x1362c13838505 (.n 0x1362c03830507 (.n 0x1362bf7270503 (.n 0x1362bf667060a (.n 0x1362bf627070a .e .e) .e) (.n 0x1362c0305090a (.n 0x1362bf7660a0a .e .e) .e)) (.n 0x1362c1305090a (.n 0x1362c07660a0a (.n 0x1362c0667060a .e .e) .e) (.n 0x1362c13830507 .e .e))) (.n 0x1362c2305090a (.n 0x1362c16e70505 (.n 0x1362c16a70507 (.n 0x1362c13840503 .e .e) .e) (.n 0x1362c17660a0a (.n 0x1362c17270503 .e .e) .e)) (.n 0x1362c27660a0a (.n 0x1362c26e70505 (.n 0x1362c23838505 .e .e) .e) (.n 0x1362c3305090a .e .e)))) (.n 0x1364456a80e07 (.n 0x1363ac4060a12 (.n 0x1362c4305090a (.n 0x1362c37660a0a (.n 0x1362c37270503 .e .e) .e) (.n 0x13632c407090a (.n 0x1362c47660a0a .e .e) .e)) (.n 0x1364456280e0e (.n 0x1364455e80e10 (.n 0x1364455880e12 .e .e) .e) (.n 0x1364456680e0c .e .e))) (.n 0x1364457a70607 (.n 0x1364457680c14 (.n 0x1364457280e03 (.n 0x1364456e80e05 .e .e) .e) (.n 0x1364457a60a12 .e .e)) (.n 0x1364c55898c12 (.n 0x1364457a70803 (.n 0x1364457a70705 .e .e) .e) (.n 0x1364c57680c0a .e .e))))))
private def dead_6_c4 : BST :=
  (.n 0x1365c5668060a (.n 0x1365487a50705 (.n 0x1365455898a12 (.n 0x1364c86e80c05 (.n 0x1364c86280c0e (.n 0x1364c85e80c10 (.n 0x1364c85880c12 .e .e) .e) (.n 0x1364c86a80c07 (.n 0x1364c86680c0c .e .e) .e)) (.n 0x1364c87a60705 (.n 0x1364c87a60607 (.n 0x1364c87280c03 .e .e) .e) (.n 0x1364c87a60803 .e .e))) (.n 0x1365486680a0c (.n 0x1365485880a12 (.n 0x1365457a5090a (.n 0x1365457680a0a .e .e) .e) (.n 0x1365486280a0e (.n 0x1365485e80a10 .e .e) .e)) (.n 0x1365487280a03 (.n 0x1365486e80a05 (.n 0x1365486a80a07 .e .e) .e) (.n 0x1365487a50607 .e .e)))) (.n 0x1365497280503 (.n 0x1365495e8080a (.n 0x1365495898607 (.n 0x136549588090a (.n 0x1365487a50803 .e .e) .e) (.n 0x1365495898803 (.n 0x1365495898705 .e .e) .e)) (.n 0x1365496a80507 (.n 0x136549668060a (.n 0x136549628070a .e .e) .e) (.n 0x1365496e80505 .e .e))) (.n 0x1365c55898607 (.n 0x1365497a40503 (.n 0x1365497a38505 (.n 0x1365497a30507 .e .e) .e) (.n 0x1365c5588090a .e .e)) (.n 0x1365c55e8080a (.n 0x1365c55898803 (.n 0x1365c55898705 .e .e) .e) (.n 0x1365c5628070a .e .e))))) (.n 0x1422ab4070705 (.n 0x1365c86280603 (.n 0x1365c57a40503 (.n 0x1365c57280503 (.n 0x1365c56e80505 (.n 0x1365c56a80507 .e .e) .e) (.n 0x1365c57a38505 (.n 0x1365c57a30507 .e .e) .e)) (.n 0x1365c85880803 (.n 0x1365c85880705 (.n 0x1365c85880607 .e .e) .e) (.n 0x1365c85e80605 .e .e))) (.n 0x13a2ac4c70705 (.n 0x13a2ac407090a (.n 0x1365c87a30283 (.n 0x1365c86a80283 .e .e) .e) (.n 0x13a2ac4c70607 (.n 0x13a2ac4c60a12 .e .e) .e)) (.n 0x1422ab4060a12 (.n 0x13e2ac4060a12 (.n 0x13a2ac4c70803 .e .e) .e) (.n 0x1422ab4070607 .e .e)))) (.n 0x1422ac4070905 (.n 0x1422ac4070807 (.n 0x1422ac4060a92 (.n 0x1422ac4060a12 (.n 0x1422ab4070803 .e .e) .e) (.n 0x1422ac4070707 (.n 0x1422ac4064a12 .e .e) .e)) (.n 0x1422ac4070902 (.n 0x1422ac4070901 (.n 0x1422ac407080e .e .e) .e) (.n 0x1422ac4070903 .e .e))) (.n 0x1422ac4070910 (.n 0x1422ac407090c (.n 0x1422ac407090a (.n 0x1422ac4070907 .e .e) .e) (.n 0x1422ac407090e .e .e)) (.n 0x1422ac4074607 (.n 0x1422ac4070c12 (.n 0x1422ac4070a12 .e .e) .e) (.n 0x1422ac4074705 .e .e))))))
private def dead_6_c5 : BST :=
  (.n 0x1422af4460a10 (.n 0x1422ac4e70803 (.n 0x1422ac4670705 (.n 0x1422ac4470607 (.n 0x1422ac4270705 (.n 0x1422ac4270607 (.n 0x1422ac4260a12 .e .e) .e) (.n 0x1422ac4460a12 (.n 0x1422ac4270803 .e .e) .e)) (.n 0x1422ac4660a12 (.n 0x1422ac4470803 (.n 0x1422ac4470705 .e .e) .e) (.n 0x1422ac4670607 .e .e))) (.n 0x1422ac4c70705 (.n 0x1422ac4870607 (.n 0x1422ac4860a12 (.n 0x1422ac4670803 .e .e) .e) (.n 0x1422ac4c70607 (.n 0x1422ac4c60a12 .e .e) .e)) (.n 0x1422ac4e70607 (.n 0x1422ac4e60a12 (.n 0x1422ac4c70803 .e .e) .e) (.n 0x1422ac4e70705 .e .e)))) (.n 0x1422af4070801 (.n 0x1422ae4060a10 (.n 0x1422ac5260a12 (.n 0x1422ac5070705 (.n 0x1422ac5060a12 .e .e) .e) (.n 0x1422ac5460a12 (.n 0x1422ac5270803 .e .e) .e)) (.n 0x1422af4070607 (.n 0x1422af4060a12 (.n 0x1422ae4070605 .e .e) .e) (.n 0x1422af4070705 .e .e))) (.n 0x1422af407080c (.n 0x1422af4070805 (.n 0x1422af4070803 (.n 0x1422af4070802 .e .e) .e) (.n 0x1422af407080a .e .e)) (.n 0x1422af4260a10 (.n 0x1422af4070c10 (.n 0x1422af4070a10 .e .e) .e) (.n 0x1422af4270605 .e .e))))) (.n 0x1422b14070c0e (.n 0x1422b04070603 (.n 0x1422af4e60a10 (.n 0x1422af4670605 (.n 0x1422af4660a10 (.n 0x1422af4470605 .e .e) .e) (.n 0x1422af4c70605 (.n 0x1422af4c60a10 .e .e) .e)) (.n 0x1422af5880e10 (.n 0x1422af5260a10 (.n 0x1422af4e70605 .e .e) .e) (.n 0x1422b04060a0e .e .e))) (.n 0x1422b14070705 (.n 0x1422b14070701 (.n 0x1422b14070607 (.n 0x1422b14060a12 .e .e) .e) (.n 0x1422b14070703 (.n 0x1422b14070702 .e .e) .e)) (.n 0x1422b14070803 (.n 0x1422b1407070c (.n 0x1422b1407070a .e .e) .e) (.n 0x1422b14070a0e .e .e)))) (.n 0x1422b15060a0e (.n 0x1422b14670603 (.n 0x1422b14460a0e (.n 0x1422b14270603 (.n 0x1422b14260a0e .e .e) .e) (.n 0x1422b14660a0e (.n 0x1422b14470603 .e .e) .e)) (.n 0x1422b14e60a0e (.n 0x1422b14c70603 (.n 0x1422b14c60a0e .e .e) .e) (.n 0x1422b14e70603 .e .e))) (.n 0x1422b34060a0e (.n 0x1422b24060a0c (.n 0x1422b15e80e0c (.n 0x1422b15880e0e .e .e) .e) (.n 0x1422b34060a0c .e .e)) (.n 0x1422b34070601 (.n 0x1422b34060a12 (.n 0x1422b34060a10 .e .e) .e) (.n 0x1422b34070602 .e .e))))))
private def dead_6_c6 : BST :=
  (.n 0x1422b64060a05 (.n 0x1422b54070507 (.n 0x1422b34e60a0c (.n 0x1422b34260a0c (.n 0x1422b3407060a (.n 0x1422b34070607 (.n 0x1422b34070605 .e .e) .e) (.n 0x1422b34070c0c (.n 0x1422b34070a0c .e .e) .e)) (.n 0x1422b34860a0c (.n 0x1422b34660a0c (.n 0x1422b34460a0c .e .e) .e) (.n 0x1422b34c60a0c .e .e))) (.n 0x1422b54060a12 (.n 0x1422b36280e0c (.n 0x1422b35e80e0c (.n 0x1422b35880e0c .e .e) .e) (.n 0x1422b44070283 (.n 0x1422b44060a07 .e .e) .e)) (.n 0x1422b54070383 (.n 0x1422b54070382 (.n 0x1422b54070381 .e .e) .e) (.n 0x1422b54070385 .e .e)))) (.n 0x1422b54670283 (.n 0x1422b54260a07 (.n 0x1422b54070803 (.n 0x1422b54070705 (.n 0x1422b54070607 .e .e) .e) (.n 0x1422b54070c07 (.n 0x1422b54070a07 .e .e) .e)) (.n 0x1422b54470283 (.n 0x1422b54460a07 (.n 0x1422b54270283 .e .e) .e) (.n 0x1422b54660a07 .e .e))) (.n 0x1422b54e70283 (.n 0x1422b54c70283 (.n 0x1422b54c60a07 (.n 0x1422b54860a07 .e .e) .e) (.n 0x1422b54e60a07 .e .e)) (.n 0x1422b56280e03 (.n 0x1422b55e80e05 (.n 0x1422b55880e07 .e .e) .e) (.n 0x1422b56680c14 .e .e))))) (.n 0x1422b76680c14 (.n 0x1422b74070a05 (.n 0x1422b74070282 (.n 0x1422b74060a10 (.n 0x1422b74060a07 (.n 0x1422b74060a05 .e .e) .e) (.n 0x1422b74070281 (.n 0x1422b74060a12 .e .e) .e)) (.n 0x1422b74070605 (.n 0x1422b74070505 (.n 0x1422b74070283 .e .e) .e) (.n 0x1422b74070705 .e .e))) (.n 0x1422b74e60a05 (.n 0x1422b74460a05 (.n 0x1422b74260a05 (.n 0x1422b74070c05 .e .e) .e) (.n 0x1422b74c60a05 (.n 0x1422b74660a05 .e .e) .e)) (.n 0x1422b75e80e05 (.n 0x1422b75880e05 (.n 0x1422b75060a05 .e .e) .e) (.n 0x1422b76280c14 .e .e)))) (.n 0x1422b94070603 (.n 0x1422b94060a12 (.n 0x1422b94060a03 (.n 0x1422b84060a03 (.n 0x1422b76a80e05 .e .e) .e) (.n 0x1422b94060a0e (.n 0x1422b94060a07 .e .e) .e)) (.n 0x1422b94070283 (.n 0x1422b94070182 (.n 0x1422b94070181 .e .e) .e) (.n 0x1422b94070503 .e .e))) (.n 0x1422b94460a03 (.n 0x1422b94070c03 (.n 0x1422b94070a03 (.n 0x1422b94070803 .e .e) .e) (.n 0x1422b94260a03 .e .e)) (.n 0x1422b94e60a03 (.n 0x1422b94c60a03 (.n 0x1422b94660a03 .e .e) .e) (.n 0x1422b95260a03 .e .e))))))
private def dead_6_c7 : BST :=
  (.n 0x1422bf7260a03 (.n 0x1422bb7280c14 (.n 0x1422bb4060a0a (.n 0x1422bb4060a01 (.n 0x1422b96680c14 (.n 0x1422b96280e03 (.n 0x1422b95e80c14 .e .e) .e) (.n 0x1422b96e80c14 (.n 0x1422b96a80e03 .e .e) .e)) (.n 0x1422bb4060a05 (.n 0x1422bb4060a03 (.n 0x1422bb4060a02 .e .e) .e) (.n 0x1422bb4060a07 .e .e))) (.n 0x1422bb5e80c14 (.n 0x1422bb4060a10 (.n 0x1422bb4060a0e (.n 0x1422bb4060a0c .e .e) .e) (.n 0x1422bb5880c14 (.n 0x1422bb4060a12 .e .e) .e)) (.n 0x1422bb6a80c14 (.n 0x1422bb6680c14 (.n 0x1422bb6280c14 .e .e) .e) (.n 0x1422bb6e80c14 .e .e)))) (.n 0x1422bd6a70283 (.n 0x1422bd5e70605 (.n 0x1422bd5870705 (.n 0x1422bd5870607 (.n 0x1422bd5860a12 .e .e) .e) (.n 0x1422bd5e60a10 (.n 0x1422bd5870803 .e .e) .e)) (.n 0x1422bd6660a0c (.n 0x1422bd6270603 (.n 0x1422bd6260a0e .e .e) .e) (.n 0x1422bd6a60a07 .e .e))) (.n 0x1422be6660a0c (.n 0x1422be5e60a10 (.n 0x1422bd7260a03 (.n 0x1422bd6e60a05 .e .e) .e) (.n 0x1422be5e70605 .e .e)) (.n 0x1422bf6270603 (.n 0x1422bf6260a0e (.n 0x1422be6e60a05 .e .e) .e) (.n 0x1422bf6660a0c .e .e))))) (.n 0x1425495880607 (.n 0x1424c56680c0c (.n 0x1422c26e60a05 (.n 0x1422c16a70283 (.n 0x1422c16a60a07 (.n 0x1422c06660a0c .e .e) .e) (.n 0x1422c17260a03 (.n 0x1422c16e60a05 .e .e) .e)) (.n 0x1424c55e80c10 (.n 0x1424c55880c12 (.n 0x1422c37260a03 .e .e) .e) (.n 0x1424c56280c0e .e .e))) (.n 0x1425456280a0e (.n 0x1424c57280c03 (.n 0x1424c56e80c05 (.n 0x1424c56a80c07 .e .e) .e) (.n 0x1425455e80a10 (.n 0x1425455880a12 .e .e) .e)) (.n 0x1425456e80a05 (.n 0x1425456a80a07 (.n 0x1425456680a0c .e .e) .e) (.n 0x1425457280a03 .e .e)))) (.n 0x1425c56a80283 (.n 0x1425c55880607 (.n 0x1425495e80605 (.n 0x1425495880803 (.n 0x1425495880705 .e .e) .e) (.n 0x1425496a80283 (.n 0x1425496280603 .e .e) .e)) (.n 0x1425c55e80605 (.n 0x1425c55880803 (.n 0x1425c55880705 .e .e) .e) (.n 0x1425c56280603 .e .e))) (.n 0x1426c56a80e07 (.n 0x1426c56280e0e (.n 0x1426c55e80e10 (.n 0x1426c55880e12 .e .e) .e) (.n 0x1426c56680e0c .e .e)) (.n 0x1426c57680c14 (.n 0x1426c57280e03 (.n 0x1426c56e80e05 .e .e) .e) (.n 0x1426c57a60a12 .e .e))))))
private def dead_6_c8 : BST :=
  (.n 0x14a84a4050607 (.n 0x14a6c84070705 (.n 0x1468203050607 (.n 0x1466a03840503 (.n 0x1466a0305090a (.n 0x1426c57a70803 (.n 0x1426c57a70705 .e .e) .e) (.n 0x1466a03838505 (.n 0x1466a03830507 .e .e) .e)) (.n 0x1466a63050803 (.n 0x1466a63050705 (.n 0x1466a63050607 .e .e) .e) (.n 0x1466a63830283 .e .e))) (.n 0x14a6c54c70607 (.n 0x1468203830283 (.n 0x1468203050803 (.n 0x1468203050705 .e .e) .e) (.n 0x14a6c54c60a12 (.n 0x14a6c5407090a .e .e) .e)) (.n 0x14a6c84060a12 (.n 0x14a6c54c70803 (.n 0x14a6c54c70705 .e .e) .e) (.n 0x14a6c84070607 .e .e)))) (.n 0x14a6cb4038505 (.n 0x14a6ca405090a (.n 0x14a6c94c60607 (.n 0x14a6c9406090a (.n 0x14a6c84070803 .e .e) .e) (.n 0x14a6c94c60803 (.n 0x14a6c94c60705 .e .e) .e)) (.n 0x14a6ca4c50803 (.n 0x14a6ca4c50705 (.n 0x14a6ca4c50607 .e .e) .e) (.n 0x14a6cb4030507 .e .e))) (.n 0x14a8454070705 (.n 0x14a8454060a12 (.n 0x14a6cb4c30283 (.n 0x14a6cb4040503 .e .e) .e) (.n 0x14a8454070607 .e .e)) (.n 0x14a8494060705 (.n 0x14a8494060607 (.n 0x14a8454070803 .e .e) .e) (.n 0x14a8494060803 .e .e))))) (.n 0x14e2ac526090a (.n 0x14e2ac407090a (.n 0x14e2ac406090a (.n 0x14a84b4030283 (.n 0x14a84a4050803 (.n 0x14a84a4050705 .e .e) .e) (.n 0x14e2ac4060909 (.n 0x14e2ab406090a .e .e) .e)) (.n 0x14e2ac406490a (.n 0x14e2ac4060b92 (.n 0x14e2ac406090b .e .e) .e) (.n 0x14e2ac406cc12 .e .e))) (.n 0x14e2ac4c70705 (.n 0x14e2ac486090a (.n 0x14e2ac466090a (.n 0x14e2ac446090a .e .e) .e) (.n 0x14e2ac4c70607 (.n 0x14e2ac4c60a12 .e .e) .e)) (.n 0x14e2ac4e6090a (.n 0x14e2ac4c80c12 (.n 0x14e2ac4c70803 .e .e) .e) (.n 0x14e2ac506090a .e .e)))) (.n 0x14e2b0406070a (.n 0x14e2af407080a (.n 0x14e2af406090a (.n 0x14e2ae406080a (.n 0x14e2ac546090a .e .e) .e) (.n 0x14e2af406cc10 (.n 0x14e2af4060b90 .e .e) .e)) (.n 0x14e2af4e6080a (.n 0x14e2af466080a (.n 0x14e2af446080a .e .e) .e) (.n 0x14e2af526080a .e .e))) (.n 0x14e2b1446070a (.n 0x14e2b1406cc0e (.n 0x14e2b14060b8e (.n 0x14e2b1406090a .e .e) .e) (.n 0x14e2b1407070a .e .e)) (.n 0x14e2b1506070a (.n 0x14e2b14e6070a (.n 0x14e2b1466070a .e .e) .e) (.n 0x14e2b2406060a .e .e))))))
private def dead_6_c9 : BST :=
  (.n 0x14e2b94460503 (.n 0x14e2b74060505 (.n 0x14e2b44060507 (.n 0x14e2b3407060a (.n 0x14e2b3406090a (.n 0x14e2b3406080a (.n 0x14e2b3406070a .e .e) .e) (.n 0x14e2b3406cc0c (.n 0x14e2b34060b8c .e .e) .e)) (.n 0x14e2b3486060a (.n 0x14e2b3466060a (.n 0x14e2b3446060a .e .e) .e) (.n 0x14e2b34e6060a .e .e))) (.n 0x14e2b54660507 (.n 0x14e2b5406cc07 (.n 0x14e2b54060b87 (.n 0x14e2b5406090a .e .e) .e) (.n 0x14e2b54460507 (.n 0x14e2b54070507 .e .e) .e)) (.n 0x14e2b56680c0a (.n 0x14e2b54e60507 (.n 0x14e2b54860507 .e .e) .e) (.n 0x14e2b64060505 .e .e)))) (.n 0x14e2b76280c0a (.n 0x14e2b74070505 (.n 0x14e2b7406090a (.n 0x14e2b7406080a (.n 0x14e2b74060507 .e .e) .e) (.n 0x14e2b7406cc05 (.n 0x14e2b74060b85 .e .e) .e)) (.n 0x14e2b74e60505 (.n 0x14e2b74660505 (.n 0x14e2b74460505 .e .e) .e) (.n 0x14e2b75060505 .e .e))) (.n 0x14e2b9406070a (.n 0x14e2b94060503 (.n 0x14e2b84060503 (.n 0x14e2b76680c0a .e .e) .e) (.n 0x14e2b94060507 .e .e)) (.n 0x14e2b9406cc03 (.n 0x14e2b94060b83 (.n 0x14e2b9406090a .e .e) .e) (.n 0x14e2b94070503 .e .e))))) (.n 0x14e2bb6e80c0a (.n 0x14e2bb4060507 (.n 0x14e2b96e80c0a (.n 0x14e2b95260503 (.n 0x14e2b94e60503 (.n 0x14e2b94660503 .e .e) .e) (.n 0x14e2b96680c0a (.n 0x14e2b95e80c0a .e .e) .e)) (.n 0x14e2bb4060503 (.n 0x14e2bb4060502 (.n 0x14e2bb4060501 .e .e) .e) (.n 0x14e2bb4060505 .e .e))) (.n 0x14e2bb5880c0a (.n 0x14e2bb406080a (.n 0x14e2bb406070a (.n 0x14e2bb406060a .e .e) .e) (.n 0x14e2bb4060a0a (.n 0x14e2bb406090a .e .e) .e)) (.n 0x14e2bb6680c0a (.n 0x14e2bb6280c0a (.n 0x14e2bb5e80c0a .e .e) .e) (.n 0x14e2bb6a80c0a .e .e)))) (.n 0x14e2bd3048501 (.n 0x14e2bd3038507 (.n 0x14e2bc3038505 (.n 0x14e2bc3030507 (.n 0x14e2bb7280c0a .e .e) .e) (.n 0x14e2bd3030587 (.n 0x14e2bc3040503 .e .e) .e)) (.n 0x14e2bd3040583 (.n 0x14e2bd3040507 (.n 0x14e2bd3038585 .e .e) .e) (.n 0x14e2bd304070a .e .e))) (.n 0x14e2bd304860a (.n 0x14e2bd3048505 (.n 0x14e2bd3048503 (.n 0x14e2bd3048502 .e .e) .e) (.n 0x14e2bd3048507 .e .e)) (.n 0x14e2bd305090a (.n 0x14e2bd304880a (.n 0x14e2bd304870a .e .e) .e) (.n 0x14e2bd305c607 .e .e))))))
private def dead_6_c10 : BST :=
  (.n 0x14e4455880c12 (.n 0x14e2be5e6080a (.n 0x14e2bd4c60803 (.n 0x14e2bd3838505 (.n 0x14e2bd3660705 (.n 0x14e2bd3660607 (.n 0x14e2bd305c803 .e .e) .e) (.n 0x14e2bd3830507 (.n 0x14e2bd3660803 .e .e) .e)) (.n 0x14e2bd4c60607 (.n 0x14e2bd406090a (.n 0x14e2bd3840503 .e .e) .e) (.n 0x14e2bd4c60705 .e .e))) (.n 0x14e2bd6e60505 (.n 0x14e2bd626070a (.n 0x14e2bd5e6080a (.n 0x14e2bd586090a .e .e) .e) (.n 0x14e2bd6a60507 (.n 0x14e2bd666060a .e .e) .e)) (.n 0x14e2be3038505 (.n 0x14e2be3030507 (.n 0x14e2bd7260503 .e .e) .e) (.n 0x14e2be3040503 .e .e)))) (.n 0x14e2c13030507 (.n 0x14e2bf626070a (.n 0x14e2bf3030507 (.n 0x14e2be6e60505 (.n 0x14e2be666060a .e .e) .e) (.n 0x14e2bf3040503 (.n 0x14e2bf3038505 .e .e) .e)) (.n 0x14e2c03030507 (.n 0x14e2bf7260503 (.n 0x14e2bf666060a .e .e) .e) (.n 0x14e2c0666060a .e .e))) (.n 0x14e2c17260503 (.n 0x14e2c16a60507 (.n 0x14e2c13040503 (.n 0x14e2c13038505 .e .e) .e) (.n 0x14e2c16e60505 .e .e)) (.n 0x14e2c33040503 (.n 0x14e2c26e60505 (.n 0x14e2c23038505 .e .e) .e) (.n 0x14e2c37260503 .e .e))))) (.n 0x14e5485880803 (.n 0x14e5455e8080a (.n 0x14e4457280c03 (.n 0x14e4456680c0c (.n 0x14e4456280c0e (.n 0x14e4455e80c10 .e .e) .e) (.n 0x14e4456e80c05 (.n 0x14e4456a80c07 .e .e) .e)) (.n 0x14e4457a60803 (.n 0x14e4457a60705 (.n 0x14e4457a60607 .e .e) .e) (.n 0x14e545588090a .e .e))) (.n 0x14e5457a30507 (.n 0x14e5456a80507 (.n 0x14e545668060a (.n 0x14e545628070a .e .e) .e) (.n 0x14e5457280503 (.n 0x14e5456e80505 .e .e) .e)) (.n 0x14e5485880607 (.n 0x14e5457a40503 (.n 0x14e5457a38505 .e .e) .e) (.n 0x14e5485880705 .e .e)))) (.n 0x14e8456a80c07 (.n 0x14e6c57a6090a (.n 0x14e5486a80283 (.n 0x14e5486280603 (.n 0x14e5485e80605 .e .e) .e) (.n 0x14e6c57680c0a (.n 0x14e5487a30283 .e .e) .e)) (.n 0x14e8456280c0e (.n 0x14e8455e80c10 (.n 0x14e8455880c12 .e .e) .e) (.n 0x14e8456680c0c .e .e))) (.n 0x14e8457a60803 (.n 0x14e8457a60607 (.n 0x14e8457280c03 (.n 0x14e8456e80c05 .e .e) .e) (.n 0x14e8457a60705 .e .e)) (.n 0x14e8a03040503 (.n 0x14e8a03038505 (.n 0x14e8a03030507 .e .e) .e) (.n 0x14e945406090a .e .e))))))
private def dead_6_c11 : BST :=
  (.n 0x15a2ac4c70803 (.n 0x1569c56680c0c (.n 0x1562af4070605 (.n 0x1562ac4060a12 (.n 0x14e94a4030507 (.n 0x14e9484060803 (.n 0x14e9484060705 .e .e) .e) (.n 0x14e94a4040503 (.n 0x14e94a4038505 .e .e) .e)) (.n 0x1562ac4070803 (.n 0x1562ac4070705 (.n 0x1562ac4070607 .e .e) .e) (.n 0x1562af4060a10 .e .e))) (.n 0x1562b74060a05 (.n 0x1562b34060a0c (.n 0x1562b14070603 (.n 0x1562b14060a0e .e .e) .e) (.n 0x1562b54070283 (.n 0x1562b54060a07 .e .e) .e)) (.n 0x1569c55e80c10 (.n 0x1569c55880c12 (.n 0x1562b94060a03 .e .e) .e) (.n 0x1569c56280c0e .e .e)))) (.n 0x15a2ac405490a (.n 0x1569c57a60803 (.n 0x1569c57280c03 (.n 0x1569c56e80c05 (.n 0x1569c56a80c07 .e .e) .e) (.n 0x1569c57a60705 (.n 0x1569c57a60607 .e .e) .e)) (.n 0x15a2ac405090a (.n 0x15a2ac4050909 (.n 0x15a2ab405090a .e .e) .e) (.n 0x15a2ac405090b .e .e))) (.n 0x15a2ac465090a (.n 0x15a2ac407090a (.n 0x15a2ac406ca12 (.n 0x15a2ac405ca12 .e .e) .e) (.n 0x15a2ac445090a .e .e)) (.n 0x15a2ac4c70607 (.n 0x15a2ac4c60a12 (.n 0x15a2ac485090a .e .e) .e) (.n 0x15a2ac4c70705 .e .e))))) (.n 0x15a2b14e5070a (.n 0x15a2af445080a (.n 0x15a2ae405080a (.n 0x15a2ac505090a (.n 0x15a2ac4e5090a (.n 0x15a2ac4c80a12 .e .e) .e) (.n 0x15a2ac545090a (.n 0x15a2ac525090a .e .e) .e)) (.n 0x15a2af406ca10 (.n 0x15a2af405ca10 (.n 0x15a2af405090a .e .e) .e) (.n 0x15a2af407080a .e .e))) (.n 0x15a2b1405ca0e (.n 0x15a2af525080a (.n 0x15a2af4e5080a (.n 0x15a2af465080a .e .e) .e) (.n 0x15a2b1405090a (.n 0x15a2b0405070a .e .e) .e)) (.n 0x15a2b1445070a (.n 0x15a2b1407070a (.n 0x15a2b1406ca0e .e .e) .e) (.n 0x15a2b1465070a .e .e)))) (.n 0x15a2b3465060a (.n 0x15a2b3405090a (.n 0x15a2b3405060a (.n 0x15a2b2405060a (.n 0x15a2b1505070a .e .e) .e) (.n 0x15a2b3405080a (.n 0x15a2b3405070a .e .e) .e)) (.n 0x15a2b3407060a (.n 0x15a2b3406ca0c (.n 0x15a2b3405ca0c .e .e) .e) (.n 0x15a2b3445060a .e .e))) (.n 0x15a2b5405ca07 (.n 0x15a2b44050507 (.n 0x15a2b34e5060a (.n 0x15a2b3485060a .e .e) .e) (.n 0x15a2b5405090a .e .e)) (.n 0x15a2b54450507 (.n 0x15a2b54070507 (.n 0x15a2b5406ca07 .e .e) .e) (.n 0x15a2b54650507 .e .e))))))
private def dead_6_c12 : BST :=
  (.n 0x15a2bb5e80a0a (.n 0x15a2b9405ca03 (.n 0x15a2b74450505 (.n 0x15a2b7405080a (.n 0x15a2b64050505 (.n 0x15a2b56680a0a (.n 0x15a2b54e50507 .e .e) .e) (.n 0x15a2b74050507 (.n 0x15a2b74050505 .e .e) .e)) (.n 0x15a2b7406ca05 (.n 0x15a2b7405ca05 (.n 0x15a2b7405090a .e .e) .e) (.n 0x15a2b74070505 .e .e))) (.n 0x15a2b84050503 (.n 0x15a2b75050505 (.n 0x15a2b74e50505 (.n 0x15a2b74650505 .e .e) .e) (.n 0x15a2b76680a0a (.n 0x15a2b76280a0a .e .e) .e)) (.n 0x15a2b9405070a (.n 0x15a2b94050507 (.n 0x15a2b94050503 .e .e) .e) (.n 0x15a2b9405090a .e .e)))) (.n 0x15a2bb4050502 (.n 0x15a2b95250503 (.n 0x15a2b94450503 (.n 0x15a2b94070503 (.n 0x15a2b9406ca03 .e .e) .e) (.n 0x15a2b94e50503 (.n 0x15a2b94650503 .e .e) .e)) (.n 0x15a2b96e80a0a (.n 0x15a2b96680a0a (.n 0x15a2b95e80a0a .e .e) .e) (.n 0x15a2bb4050501 .e .e))) (.n 0x15a2bb405070a (.n 0x15a2bb4050507 (.n 0x15a2bb4050505 (.n 0x15a2bb4050503 .e .e) .e) (.n 0x15a2bb405060a .e .e)) (.n 0x15a2bb4060a0a (.n 0x15a2bb405090a (.n 0x15a2bb405080a .e .e) .e) (.n 0x15a2bb5880a0a .e .e))))) (.n 0x15a2bd284880a (.n 0x15a2bd2838585 (.n 0x15a2bc2830507 (.n 0x15a2bb6a80a0a (.n 0x15a2bb6680a0a (.n 0x15a2bb6280a0a .e .e) .e) (.n 0x15a2bb7280a0a (.n 0x15a2bb6e80a0a .e .e) .e)) (.n 0x15a2bd2830587 (.n 0x15a2bc2840503 (.n 0x15a2bc2838505 .e .e) .e) (.n 0x15a2bd2838507 .e .e))) (.n 0x15a2bd2848503 (.n 0x15a2bd284070a (.n 0x15a2bd2840583 (.n 0x15a2bd2840507 .e .e) .e) (.n 0x15a2bd2848502 (.n 0x15a2bd2848501 .e .e) .e)) (.n 0x15a2bd284860a (.n 0x15a2bd2848507 (.n 0x15a2bd2848505 .e .e) .e) (.n 0x15a2bd284870a .e .e)))) (.n 0x15a2bd405090a (.n 0x15a2bd3650705 (.n 0x15a2bd2e50803 (.n 0x15a2bd2e50705 (.n 0x15a2bd2e50607 .e .e) .e) (.n 0x15a2bd3650607 (.n 0x15a2bd305090a .e .e) .e)) (.n 0x15a2bd3838505 (.n 0x15a2bd3830507 (.n 0x15a2bd3650803 .e .e) .e) (.n 0x15a2bd3840503 .e .e))) (.n 0x15a2bd5e5080a (.n 0x15a2bd4c50803 (.n 0x15a2bd4c50705 (.n 0x15a2bd4c50607 .e .e) .e) (.n 0x15a2bd585090a .e .e)) (.n 0x15a2bd6a50507 (.n 0x15a2bd665060a (.n 0x15a2bd625070a .e .e) .e) (.n 0x15a2bd6e50505 .e .e))))))
private def dead_6_c13 : BST :=
  (.n 0x15a4c57a38505 (.n 0x15a2c26e50505 (.n 0x15a2bf665060a (.n 0x15a2be6e50505 (.n 0x15a2be2840503 (.n 0x15a2be2838505 (.n 0x15a2be2830507 .e .e) .e) (.n 0x15a2be665060a (.n 0x15a2be5e5080a .e .e) .e)) (.n 0x15a2bf2840503 (.n 0x15a2bf2838505 (.n 0x15a2bf2830507 .e .e) .e) (.n 0x15a2bf625070a .e .e))) (.n 0x15a2c12840503 (.n 0x15a2c0665060a (.n 0x15a2c02830507 (.n 0x15a2bf7250503 .e .e) .e) (.n 0x15a2c12838505 (.n 0x15a2c12830507 .e .e) .e)) (.n 0x15a2c17250503 (.n 0x15a2c16e50505 (.n 0x15a2c16a50507 .e .e) .e) (.n 0x15a2c22838505 .e .e)))) (.n 0x15a4457a50705 (.n 0x15a4456680a0c (.n 0x15a4455880a12 (.n 0x15a2c37250503 (.n 0x15a2c32840503 .e .e) .e) (.n 0x15a4456280a0e (.n 0x15a4455e80a10 .e .e) .e)) (.n 0x15a4457280a03 (.n 0x15a4456e80a05 (.n 0x15a4456a80a07 .e .e) .e) (.n 0x15a4457a50607 .e .e))) (.n 0x15a4c5668060a (.n 0x15a4c55e8080a (.n 0x15a4c5588090a (.n 0x15a4457a50803 .e .e) .e) (.n 0x15a4c5628070a .e .e)) (.n 0x15a4c57280503 (.n 0x15a4c56e80505 (.n 0x15a4c56a80507 .e .e) .e) (.n 0x15a4c57a30507 .e .e))))) (.n 0x15a8a02838505 (.n 0x15a8455880a12 (.n 0x15a4c86280603 (.n 0x15a4c85880705 (.n 0x15a4c85880607 (.n 0x15a4c57a40503 .e .e) .e) (.n 0x15a4c85e80605 (.n 0x15a4c85880803 .e .e) .e)) (.n 0x15a6c57680a0a (.n 0x15a4c87a30283 (.n 0x15a4c86a80283 .e .e) .e) (.n 0x15a6c57a5090a .e .e))) (.n 0x15a8457280a03 (.n 0x15a8456680a0c (.n 0x15a8456280a0e (.n 0x15a8455e80a10 .e .e) .e) (.n 0x15a8456e80a05 (.n 0x15a8456a80a07 .e .e) .e)) (.n 0x15a8457a50803 (.n 0x15a8457a50705 (.n 0x15a8457a50607 .e .e) .e) (.n 0x15a8a02830507 .e .e)))) (.n 0x15a9c5628070a (.n 0x15a9494030507 (.n 0x15a9484050607 (.n 0x15a945405090a (.n 0x15a8a02840503 .e .e) .e) (.n 0x15a9484050803 (.n 0x15a9484050705 .e .e) .e)) (.n 0x15a9c5588090a (.n 0x15a9494040503 (.n 0x15a9494038505 .e .e) .e) (.n 0x15a9c55e8080a .e .e))) (.n 0x15a9c57a30507 (.n 0x15a9c56e80505 (.n 0x15a9c56a80507 (.n 0x15a9c5668060a .e .e) .e) (.n 0x15a9c57280503 .e .e)) (.n 0x1622ac4060a12 (.n 0x15a9c57a40503 (.n 0x15a9c57a38505 .e .e) .e) (.n 0x1622ac4070607 .e .e))))))
private def dead_6_c14 : BST :=
  (.n 0x1662ac405c705 (.n 0x1662ab4038505 (.n 0x162b455880a12 (.n 0x1622b34060a0c (.n 0x1622af4070605 (.n 0x1622af4060a10 (.n 0x1622ac4070803 .e .e) .e) (.n 0x1622b14070603 (.n 0x1622b14060a0e .e .e) .e)) (.n 0x1622b74060a05 (.n 0x1622b54070283 (.n 0x1622b54060a07 .e .e) .e) (.n 0x1622b94060a03 .e .e))) (.n 0x162b457280a03 (.n 0x162b456680a0c (.n 0x162b456280a0e (.n 0x162b455e80a10 .e .e) .e) (.n 0x162b456e80a05 (.n 0x162b456a80a07 .e .e) .e)) (.n 0x162b457a50803 (.n 0x162b457a50705 (.n 0x162b457a50607 .e .e) .e) (.n 0x1662ab4030507 .e .e)))) (.n 0x1662ac4048501 (.n 0x1662ac4038585 (.n 0x1662ac4030587 (.n 0x1662ac4030507 (.n 0x1662ab4040503 .e .e) .e) (.n 0x1662ac4038507 (.n 0x1662ac4038505 .e .e) .e)) (.n 0x1662ac4040583 (.n 0x1662ac4040507 (.n 0x1662ac4040503 .e .e) .e) (.n 0x1662ac404070a .e .e))) (.n 0x1662ac404860a (.n 0x1662ac4048505 (.n 0x1662ac4048503 (.n 0x1662ac4048502 .e .e) .e) (.n 0x1662ac4048507 .e .e)) (.n 0x1662ac405090a (.n 0x1662ac404880a (.n 0x1662ac404870a .e .e) .e) (.n 0x1662ac405c607 .e .e))))) (.n 0x1662ac4c80803 (.n 0x1662ac4438505 (.n 0x1662ac407090a (.n 0x1662ac406c607 (.n 0x1662ac406090a (.n 0x1662ac405c803 .e .e) .e) (.n 0x1662ac406c803 (.n 0x1662ac406c705 .e .e) .e)) (.n 0x1662ac407c803 (.n 0x1662ac407c705 (.n 0x1662ac407c607 .e .e) .e) (.n 0x1662ac4430507 .e .e))) (.n 0x1662ac4c70607 (.n 0x1662ac4638505 (.n 0x1662ac4630507 (.n 0x1662ac4440503 .e .e) .e) (.n 0x1662ac4830507 (.n 0x1662ac4640503 .e .e) .e)) (.n 0x1662ac4c80607 (.n 0x1662ac4c70803 (.n 0x1662ac4c70705 .e .e) .e) (.n 0x1662ac4c80705 .e .e)))) (.n 0x1662af4040502 (.n 0x1662ae4030505 (.n 0x1662ac4e40503 (.n 0x1662ac4e38505 (.n 0x1662ac4e30507 .e .e) .e) (.n 0x1662ac5240503 (.n 0x1662ac5038505 .e .e) .e)) (.n 0x1662af4038505 (.n 0x1662af4030507 (.n 0x1662af4030505 .e .e) .e) (.n 0x1662af4040501 .e .e))) (.n 0x1662af405c605 (.n 0x1662af404060a (.n 0x1662af4040505 (.n 0x1662af4040503 .e .e) .e) (.n 0x1662af405080a .e .e)) (.n 0x1662af407080a (.n 0x1662af406c605 (.n 0x1662af406080a .e .e) .e) (.n 0x1662af407c605 .e .e))))))
private def dead_6_c15 : BST :=
  (.n 0x1662b54040503 (.n 0x1662b1588070a (.n 0x1662b1403860a (.n 0x1662b14030507 (.n 0x1662af588080a (.n 0x1662af4e30505 (.n 0x1662af4630505 .e .e) .e) (.n 0x1662b14030503 (.n 0x1662b04030503 .e .e) .e)) (.n 0x1662b14038503 (.n 0x1662b14038502 (.n 0x1662b14038501 .e .e) .e) (.n 0x1662b14038505 .e .e))) (.n 0x1662b1407070a (.n 0x1662b1405c603 (.n 0x1662b1405070a (.n 0x1662b14040503 .e .e) .e) (.n 0x1662b1406c603 (.n 0x1662b1406070a .e .e) .e)) (.n 0x1662b14630503 (.n 0x1662b14430503 (.n 0x1662b1407c603 .e .e) .e) (.n 0x1662b14e30503 .e .e)))) (.n 0x1662b35e8060a (.n 0x1662b34030507 (.n 0x1662b34030502 (.n 0x1662b34030501 (.n 0x1662b15e8060a .e .e) .e) (.n 0x1662b34030505 (.n 0x1662b34030503 .e .e) .e)) (.n 0x1662b3407060a (.n 0x1662b3406060a (.n 0x1662b3405060a .e .e) .e) (.n 0x1662b3588060a .e .e))) (.n 0x1662b54028382 (.n 0x1662b54028283 (.n 0x1662b44028283 (.n 0x1662b3628060a .e .e) .e) (.n 0x1662b54028381 .e .e)) (.n 0x1662b54030507 (.n 0x1662b54028385 (.n 0x1662b54028383 .e .e) .e) (.n 0x1662b54038505 .e .e))))) (.n 0x1662b75e80505 (.n 0x1662b55e80505 (.n 0x1662b5407c283 (.n 0x1662b54060507 (.n 0x1662b5405c283 (.n 0x1662b54050507 .e .e) .e) (.n 0x1662b54070507 (.n 0x1662b5406c283 .e .e) .e)) (.n 0x1662b54e28283 (.n 0x1662b54628283 (.n 0x1662b54428283 .e .e) .e) (.n 0x1662b55880507 .e .e))) (.n 0x1662b74038505 (.n 0x1662b74028282 (.n 0x1662b74028281 (.n 0x1662b56280503 .e .e) .e) (.n 0x1662b74030505 (.n 0x1662b74028283 .e .e) .e)) (.n 0x1662b74070505 (.n 0x1662b74060505 (.n 0x1662b74050505 .e .e) .e) (.n 0x1662b75880505 .e .e)))) (.n 0x1662b96280503 (.n 0x1662b94040503 (.n 0x1662b94028182 (.n 0x1662b94028181 (.n 0x1662b76a80505 .e .e) .e) (.n 0x1662b94030503 (.n 0x1662b94028283 .e .e) .e)) (.n 0x1662b94070503 (.n 0x1662b94060503 (.n 0x1662b94050503 .e .e) .e) (.n 0x1662b95880503 .e .e))) (.n 0x1662bd1828382 (.n 0x1662bd1828283 (.n 0x1662bc1828283 (.n 0x1662b96a80503 .e .e) .e) (.n 0x1662bd1828381 .e .e)) (.n 0x1662bd182c283 (.n 0x1662bd1828385 (.n 0x1662bd1828383 .e .e) .e) (.n 0x1662bd1c28281 .e .e))))))
private def dead_6_c16 : BST :=
  (.n 0x1666c55e8080a (.n 0x1662bd4c30283 (.n 0x1662bd3030507 (.n 0x1662bd2030503 (.n 0x1662bd2028181 (.n 0x1662bd1c30505 (.n 0x1662bd1c28283 .e .e) .e) (.n 0x1662bd2028283 (.n 0x1662bd2028182 .e .e) .e)) (.n 0x1662bd2840503 (.n 0x1662bd2838505 (.n 0x1662bd2830507 .e .e) .e) (.n 0x1662bd2e30283 .e .e))) (.n 0x1662bd3840503 (.n 0x1662bd3630283 (.n 0x1662bd3040503 (.n 0x1662bd3038505 .e .e) .e) (.n 0x1662bd3838505 (.n 0x1662bd3830507 .e .e) .e)) (.n 0x1662bd4038505 (.n 0x1662bd4030507 (.n 0x1662bd3e30283 .e .e) .e) (.n 0x1662bd4040503 .e .e)))) (.n 0x1662c11828283 (.n 0x1662bd6a28283 (.n 0x1662bd5840503 (.n 0x1662bd5838505 (.n 0x1662bd5830507 .e .e) .e) (.n 0x1662bd6230503 (.n 0x1662bd5e30505 .e .e) .e)) (.n 0x1662bf1828283 (.n 0x1662be5e30505 (.n 0x1662be1828283 .e .e) .e) (.n 0x1662bf6230503 .e .e))) (.n 0x1664455e80605 (.n 0x1664455880705 (.n 0x1664455880607 (.n 0x1662c16a28283 .e .e) .e) (.n 0x1664455880803 .e .e)) (.n 0x1664457a30283 (.n 0x1664456a80283 (.n 0x1664456280603 .e .e) .e) (.n 0x1666c5588090a .e .e))))) (.n 0x1669c55e8080a (.n 0x1668455880803 (.n 0x1666c57a30507 (.n 0x1666c56a80507 (.n 0x1666c5668060a (.n 0x1666c5628070a .e .e) .e) (.n 0x1666c57280503 (.n 0x1666c56e80505 .e .e) .e)) (.n 0x1668455880607 (.n 0x1666c57a40503 (.n 0x1666c57a38505 .e .e) .e) (.n 0x1668455880705 .e .e))) (.n 0x1669454030507 (.n 0x1668456a80283 (.n 0x1668456280603 (.n 0x1668455e80605 .e .e) .e) (.n 0x1668a01828283 (.n 0x1668457a30283 .e .e) .e)) (.n 0x1669484030283 (.n 0x1669454040503 (.n 0x1669454038505 .e .e) .e) (.n 0x1669c5588090a .e .e)))) (.n 0x166ac55880803 (.n 0x1669c57a30507 (.n 0x1669c56a80507 (.n 0x1669c5668060a (.n 0x1669c5628070a .e .e) .e) (.n 0x1669c57280503 (.n 0x1669c56e80505 .e .e) .e)) (.n 0x166ac55880607 (.n 0x1669c57a40503 (.n 0x1669c57a38505 .e .e) .e) (.n 0x166ac55880705 .e .e))) (.n 0x166b45588090a (.n 0x166ac56a80283 (.n 0x166ac56280603 (.n 0x166ac55e80605 .e .e) .e) (.n 0x166ac57a30283 .e .e)) (.n 0x166b45668060a (.n 0x166b45628070a (.n 0x166b455e8080a .e .e) .e) (.n 0x166b456a80507 .e .e))))))
private def dead_6_c17 : BST :=
  (.n 0x16e2ac4070705 (.n 0x166c455880803 (.n 0x166b457a40503 (.n 0x166b457a30507 (.n 0x166b457280503 .e .e) (.n 0x166b457a38505 .e .e)) (.n 0x166c455880705 (.n 0x166c455880607 .e .e) .e)) (.n 0x166c456a80283 (.n 0x166c456280603 (.n 0x166c455e80605 .e .e) .e) (.n 0x16e2ac4070607 (.n 0x166c457a30283 .e .e) .e))) (.n 0x16ecc55880705 (.n 0x16e2b14070603 (.n 0x16e2af4070605 (.n 0x16e2ac4070803 .e .e) .e) (.n 0x16ecc55880607 (.n 0x16e2b54070283 .e .e) .e)) (.n 0x16ecc56280603 (.n 0x16ecc55e80605 (.n 0x16ecc55880803 .e .e) .e) (.n 0x16ecc57a30283 (.n 0x16ecc56a80283 .e .e) .e))))
private def dead_6 : BST :=
  (.n 0x14e2b3406060a (.n 0x1422ac4074803 (.n 0x1362bd3848501 (.n 0x1362b74270505 (.n 0x1362ad4c70607 dead_6_c0 dead_6_c1) dead_6_c2) (.n 0x1364c57a6090a dead_6_c3 dead_6_c4)) (.n 0x1422b95880e03 (.n 0x1422b34070603 dead_6_c5 dead_6_c6) (.n 0x1426c57a70607 dead_6_c7 dead_6_c8))) (.n 0x1622ac4070705 (.n 0x15a2b54850507 (.n 0x14e9484060607 (.n 0x14e2bd305c705 dead_6_c9 dead_6_c10) dead_6_c11) (.n 0x15a2bd7250503 dead_6_c12 dead_6_c13)) (.n 0x1662bd1c28282 (.n 0x1662af4430505 dead_6_c14 dead_6_c15) (.n 0x166b456e80505 dead_6_c16 dead_6_c17))))
private def dead_7_c0 : BST :=
  (.n 0x15a2b3405060a (.n 0x1422af4070605 (.n 0x1362b94070503 (.n 0x1362af407080a (.n 0x1362ac4c70607 (.n 0x1362ac4c60a12 (.n 0x1362ac407090a .e .e) .e) (.n 0x1362ac4c70803 (.n 0x1362ac4c70705 .e .e) .e)) (.n 0x1362b54070507 (.n 0x1362b3407060a (.n 0x1362b1407070a .e .e) .e) (.n 0x1362b74070505 .e .e))) (.n 0x1422ac4060a12 (.n 0x1362bd3830507 (.n 0x1362bd305090a (.n 0x1362bb4060a0a .e .e) .e) (.n 0x1362bd3840503 (.n 0x1362bd3838505 .e .e) .e)) (.n 0x1422ac4070803 (.n 0x1422ac4070705 (.n 0x1422ac4070607 .e .e) .e) (.n 0x1422af4060a10 .e .e)))) (.n 0x14e2b3406060a (.n 0x1422b74060a05 (.n 0x1422b34060a0c (.n 0x1422b14070603 (.n 0x1422b14060a0e .e .e) .e) (.n 0x1422b54070283 (.n 0x1422b54060a07 .e .e) .e)) (.n 0x14e2af406080a (.n 0x14e2ac406090a (.n 0x1422b94060a03 .e .e) .e) (.n 0x14e2b1406070a .e .e))) (.n 0x14e2bd3038505 (.n 0x14e2b94060503 (.n 0x14e2b74060505 (.n 0x14e2b54060507 .e .e) .e) (.n 0x14e2bd3030507 .e .e)) (.n 0x15a2af405080a (.n 0x15a2ac405090a (.n 0x14e2bd3040503 .e .e) .e) (.n 0x15a2b1405070a .e .e))))) (.n 0x9b155a03830507 (.n 0x1662b14030503 (.n 0x15a2bd2840503 (.n 0x15a2b94050503 (.n 0x15a2b74050505 (.n 0x15a2b54050507 .e .e) .e) (.n 0x15a2bd2838505 (.n 0x15a2bd2830507 .e .e) .e)) (.n 0x1662ac4040503 (.n 0x1662ac4038505 (.n 0x1662ac4030507 .e .e) .e) (.n 0x1662af4030505 .e .e))) (.n 0x991501c1828283 (.n 0x99150182830507 (.n 0x1662bd1828283 (.n 0x1662b54028283 .e .e) .e) (.n 0x99150182840503 (.n 0x99150182838505 .e .e) .e)) (.n 0x99290141828283 (.n 0x99250181828283 (.n 0x99153182830283 .e .e) .e) (.n 0x9b155a0305090a .e .e)))) (.n 0x9b15620305490a (.n 0x9b155a63830283 (.n 0x9b155a63050607 (.n 0x9b155a03840503 (.n 0x9b155a03838505 .e .e) .e) (.n 0x9b155a63050803 (.n 0x9b155a63050705 .e .e) .e)) (.n 0x9b15620305090b (.n 0x9b15620305090a (.n 0x9b156203050909 .e .e) .e) (.n 0x9b15620305098a .e .e))) (.n 0x9b156203830587 (.n 0x9b156203660a12 (.n 0x9b15620325090a (.n 0x9b15620305ca12 .e .e) .e) (.n 0x9b156203830508 .e .e)) (.n 0x9b156203838507 (.n 0x9b156203838506 (.n 0x9b156203834507 .e .e) .e) (.n 0x9b156203838585 .e .e))))))
private def dead_7_c1 : BST :=
  (.n 0x9b156263050807 (.n 0x9b156203a30507 (.n 0x9b15620384860a (.n 0x9b156203848501 (.n 0x9b156203840583 (.n 0x9b156203840507 (.n 0x9b156203840504 .e .e) .e) (.n 0x9b156203844503 (.n 0x9b15620384070a .e .e) .e)) (.n 0x9b156203848505 (.n 0x9b156203848503 (.n 0x9b156203848502 .e .e) .e) (.n 0x9b156203848507 .e .e))) (.n 0x9b15620385c803 (.n 0x9b15620385090a (.n 0x9b15620384880a (.n 0x9b15620384870a .e .e) .e) (.n 0x9b15620385c705 (.n 0x9b15620385c607 .e .e) .e)) (.n 0x9b15620386c705 (.n 0x9b15620386c607 (.n 0x9b15620386090a .e .e) .e) (.n 0x9b15620386c803 .e .e)))) (.n 0x9b156223830507 (.n 0x9b15621305090a (.n 0x9b156203e70607 (.n 0x9b156203a40503 (.n 0x9b156203a38505 .e .e) .e) (.n 0x9b156203e70803 (.n 0x9b156203e70705 .e .e) .e)) (.n 0x9b156213840503 (.n 0x9b156213838505 (.n 0x9b156213830507 .e .e) .e) (.n 0x9b15622305090a .e .e))) (.n 0x9b156233838505 (.n 0x9b15623305090a (.n 0x9b156223840503 (.n 0x9b156223838505 .e .e) .e) (.n 0x9b156233830507 .e .e)) (.n 0x9b156243830507 (.n 0x9b15624305090a (.n 0x9b156233840503 .e .e) .e) (.n 0x9b156263050707 .e .e))))) (.n 0x9b156263840182 (.n 0x9b156263830381 (.n 0x9b156263050907 (.n 0x9b156263050902 (.n 0x9b156263050901 (.n 0x9b15626305080e .e .e) .e) (.n 0x9b156263050905 (.n 0x9b156263050903 .e .e) .e)) (.n 0x9b15626305090e (.n 0x9b15626305090c (.n 0x9b15626305090a .e .e) .e) (.n 0x9b156263050910 .e .e))) (.n 0x9b156263838282 (.n 0x9b156263830385 (.n 0x9b156263830383 (.n 0x9b156263830382 .e .e) .e) (.n 0x9b156263838281 (.n 0x9b156263830507 .e .e) .e)) (.n 0x9b156263838605 (.n 0x9b156263838505 (.n 0x9b156263838283 .e .e) .e) (.n 0x9b156263840181 .e .e)))) (.n 0x9b156264070607 (.n 0x9b156263850803 (.n 0x9b156263840603 (.n 0x9b156263840503 (.n 0x9b156263840283 .e .e) .e) (.n 0x9b156263850705 (.n 0x9b156263850607 .e .e) .e)) (.n 0x9b156263860803 (.n 0x9b156263860705 (.n 0x9b156263860607 .e .e) .e) (.n 0x9b156264060a12 .e .e))) (.n 0x9b156273838505 (.n 0x9b15627305090a (.n 0x9b156264070803 (.n 0x9b156264070705 .e .e) .e) (.n 0x9b156273830507 .e .e)) (.n 0x9b156283838505 (.n 0x9b15628305090a (.n 0x9b156273840503 .e .e) .e) (.n 0x9b15629305090a .e .e))))))
private def dead_7_c2 : BST :=
  (.n 0x9b157a7305080a (.n 0x9b157a03840502 (.n 0x9b157203830505 (.n 0x9b156a63050607 (.n 0x9b156a03830507 (.n 0x9b156a0305090a (.n 0x9b1562a305090a .e .e) .e) (.n 0x9b156a03840503 (.n 0x9b156a03838505 .e .e) .e)) (.n 0x9b156a63830283 (.n 0x9b156a63050803 (.n 0x9b156a63050705 .e .e) .e) (.n 0x9b15720305080a .e .e))) (.n 0x9b157a03830506 (.n 0x9b157a0305090a (.n 0x9b157a0305088a (.n 0x9b157263050605 .e .e) .e) (.n 0x9b157a03660a10 (.n 0x9b157a0305ca10 .e .e) .e)) (.n 0x9b157a03838505 (.n 0x9b157a03834505 (.n 0x9b157a03830507 .e .e) .e) (.n 0x9b157a03840501 .e .e)))) (.n 0x9b157a2305080a (.n 0x9b157a0386080a (.n 0x9b157a0384060a (.n 0x9b157a03840505 (.n 0x9b157a03840503 .e .e) .e) (.n 0x9b157a0385c605 (.n 0x9b157a0385080a .e .e) .e)) (.n 0x9b157a1305080a (.n 0x9b157a03e70605 (.n 0x9b157a0386c605 .e .e) .e) (.n 0x9b157a13830505 .e .e))) (.n 0x9b157a63050705 (.n 0x9b157a33830505 (.n 0x9b157a3305080a (.n 0x9b157a23830505 .e .e) .e) (.n 0x9b157a63050607 .e .e)) (.n 0x9b157a63830283 (.n 0x9b157a6305080a (.n 0x9b157a63050803 .e .e) .e) (.n 0x9b157a63830505 .e .e))))) (.n 0x9b158a0386070a (.n 0x9b158a03830504 (.n 0x9b158263050603 (.n 0x9b157ac407080a (.n 0x9b157a9305080a (.n 0x9b157a73830505 .e .e) .e) (.n 0x9b158203830503 (.n 0x9b15820305070a .e .e) .e)) (.n 0x9b158a0305ca0e (.n 0x9b158a0305090a (.n 0x9b158a0305078a .e .e) .e) (.n 0x9b158a03660a0e .e .e))) (.n 0x9b158a03838505 (.n 0x9b158a03838501 (.n 0x9b158a03834503 (.n 0x9b158a03830507 .e .e) .e) (.n 0x9b158a03838503 (.n 0x9b158a03838502 .e .e) .e)) (.n 0x9b158a0385070a (.n 0x9b158a03840503 (.n 0x9b158a0383860a .e .e) .e) (.n 0x9b158a0385c603 .e .e)))) (.n 0x9b158a6305070a (.n 0x9b158a23830503 (.n 0x9b158a1305070a (.n 0x9b158a03e70603 (.n 0x9b158a0386c603 .e .e) .e) (.n 0x9b158a2305070a (.n 0x9b158a13830503 .e .e) .e)) (.n 0x9b158a63050607 (.n 0x9b158a33830503 (.n 0x9b158a3305070a .e .e) .e) (.n 0x9b158a63050705 .e .e))) (.n 0x9b158a73830503 (.n 0x9b158a63830503 (.n 0x9b158a63830283 (.n 0x9b158a63050803 .e .e) .e) (.n 0x9b158a7305070a .e .e)) (.n 0x9b158af407060a (.n 0x9b158ac407070a (.n 0x9b158a8305070a .e .e) .e) (.n 0x9b15920305060a .e .e))))))
private def dead_7_c3 : BST :=
  (.n 0x9b15aa0386c283 (.n 0x9b159af407060a (.n 0x9b159a03830507 (.n 0x9b159a03660a0c (.n 0x9b159a0305080a (.n 0x9b159a0305070a (.n 0x9b159a0305068a .e .e) .e) (.n 0x9b159a0305ca0c (.n 0x9b159a0305090a .e .e) .e)) (.n 0x9b159a03830503 (.n 0x9b159a03830502 (.n 0x9b159a03830501 .e .e) .e) (.n 0x9b159a03830505 .e .e))) (.n 0x9b159a4305060a (.n 0x9b159a1305060a (.n 0x9b159a0386060a (.n 0x9b159a0385060a .e .e) .e) (.n 0x9b159a3305060a (.n 0x9b159a2305060a .e .e) .e)) (.n 0x9b159a7305060a (.n 0x9b159a6305060a (.n 0x9b159a63050607 .e .e) .e) (.n 0x9b159ac407060a .e .e)))) (.n 0x9b15aa03828381 (.n 0x9b15aa0305090a (.n 0x9b15a203828283 (.n 0x9b15a203050507 (.n 0x9b159b1407060a .e .e) .e) (.n 0x9b15aa03050508 (.n 0x9b15a263050283 .e .e) .e)) (.n 0x9b15aa03828284 (.n 0x9b15aa03660a07 (.n 0x9b15aa0305ca07 .e .e) .e) (.n 0x9b15aa03828303 .e .e))) (.n 0x9b15aa03838505 (.n 0x9b15aa03828385 (.n 0x9b15aa03828383 (.n 0x9b15aa03828382 .e .e) .e) (.n 0x9b15aa03830507 .e .e)) (.n 0x9b15aa0385c283 (.n 0x9b15aa03850507 (.n 0x9b15aa03840503 .e .e) .e) (.n 0x9b15aa03860507 .e .e))))) (.n 0x9b15ba03050505 (.n 0x9b15aa63050705 (.n 0x9b15aa33050507 (.n 0x9b15aa13828283 (.n 0x9b15aa13050507 (.n 0x9b15aa03e70283 .e .e) .e) (.n 0x9b15aa23828283 (.n 0x9b15aa23050507 .e .e) .e)) (.n 0x9b15aa63050507 (.n 0x9b15aa43050507 (.n 0x9b15aa33828283 .e .e) .e) (.n 0x9b15aa63050607 .e .e))) (.n 0x9b15aac4070507 (.n 0x9b15aa63830283 (.n 0x9b15aa63828283 (.n 0x9b15aa63050803 .e .e) .e) (.n 0x9b15aa73828283 (.n 0x9b15aa73050507 .e .e) .e)) (.n 0x9b15ab34060a0a (.n 0x9b15ab14070503 (.n 0x9b15aaf4070505 .e .e) .e) (.n 0x9b15b203050505 .e .e)))) (.n 0x9b15ba03838505 (.n 0x9b15ba03660a05 (.n 0x9b15ba0305080a (.n 0x9b15ba03050507 (.n 0x9b15ba03050506 .e .e) .e) (.n 0x9b15ba0305ca05 (.n 0x9b15ba0305090a .e .e) .e)) (.n 0x9b15ba03828283 (.n 0x9b15ba03828282 (.n 0x9b15ba03828281 .e .e) .e) (.n 0x9b15ba03830505 .e .e))) (.n 0x9b15ba33050505 (.n 0x9b15ba13050505 (.n 0x9b15ba03860505 (.n 0x9b15ba03850505 .e .e) .e) (.n 0x9b15ba23050505 .e .e)) (.n 0x9b15ba73050505 (.n 0x9b15ba63050705 (.n 0x9b15ba63050505 .e .e) .e) (.n 0x9b15ba83050505 .e .e))))))
private def dead_7_c4 : BST :=
  (.n 0x9b15daf4060a0a (.n 0x9b15ca33050503 (.n 0x9b15ca0305ca03 (.n 0x9b15ca03050503 (.n 0x9b15bb34060a0a (.n 0x9b15bb14060a0a (.n 0x9b15baf4070505 .e .e) .e) (.n 0x9b15c203050503 (.n 0x9b15bb54070505 .e .e) .e)) (.n 0x9b15ca0305070a (.n 0x9b15ca03050507 (.n 0x9b15ca03050504 .e .e) .e) (.n 0x9b15ca0305090a .e .e))) (.n 0x9b15ca03840503 (.n 0x9b15ca03828182 (.n 0x9b15ca03828181 (.n 0x9b15ca03660a03 .e .e) .e) (.n 0x9b15ca03830503 (.n 0x9b15ca03828283 .e .e) .e)) (.n 0x9b15ca13050503 (.n 0x9b15ca03860503 (.n 0x9b15ca03850503 .e .e) .e) (.n 0x9b15ca23050503 .e .e)))) (.n 0x9b15da03050501 (.n 0x9b15caf4060a0a (.n 0x9b15ca73050503 (.n 0x9b15ca63050803 (.n 0x9b15ca63050503 .e .e) .e) (.n 0x9b15cac4070503 (.n 0x9b15ca93050503 .e .e) .e)) (.n 0x9b15cb54070503 (.n 0x9b15cb34060a0a (.n 0x9b15cb14070503 .e .e) .e) (.n 0x9b15cb74060a0a .e .e))) (.n 0x9b15da0305060a (.n 0x9b15da03050505 (.n 0x9b15da03050503 (.n 0x9b15da03050502 .e .e) .e) (.n 0x9b15da03050507 .e .e)) (.n 0x9b15da0305090a (.n 0x9b15da0305080a (.n 0x9b15da0305070a .e .e) .e) (.n 0x9b15dac4060a0a .e .e))))) (.n 0x9b15e982848501 (.n 0x9b15e982830587 (.n 0x9b15e182830507 (.n 0x9b15db54060a0a (.n 0x9b15db34060a0a (.n 0x9b15db14060a0a .e .e) .e) (.n 0x9b15db94060a0a (.n 0x9b15db74060a0a .e .e) .e)) (.n 0x9b15e1c1828283 (.n 0x9b15e182840503 (.n 0x9b15e182838505 .e .e) .e) (.n 0x9b15e982830508 .e .e))) (.n 0x9b15e982840504 (.n 0x9b15e982838507 (.n 0x9b15e982838506 (.n 0x9b15e982834507 .e .e) .e) (.n 0x9b15e98283c505 (.n 0x9b15e982838585 .e .e) .e)) (.n 0x9b15e98284070a (.n 0x9b15e982840583 (.n 0x9b15e982840507 .e .e) .e) (.n 0x9b15e982844503 .e .e)))) (.n 0x9b15e9b3050607 (.n 0x9b15e98284870a (.n 0x9b15e982848505 (.n 0x9b15e982848503 (.n 0x9b15e982848502 .e .e) .e) (.n 0x9b15e98284860a (.n 0x9b15e982848507 .e .e) .e)) (.n 0x9b15e982e50705 (.n 0x9b15e982e50607 (.n 0x9b15e98284880a .e .e) .e) (.n 0x9b15e982e50803 .e .e))) (.n 0x9b15e9c1828381 (.n 0x9b15e9c1828284 (.n 0x9b15e9b3050803 (.n 0x9b15e9b3050705 .e .e) .e) (.n 0x9b15e9c1828303 .e .e)) (.n 0x9b15e9c1828385 (.n 0x9b15e9c1828383 (.n 0x9b15e9c1828382 .e .e) .e) (.n 0x9b15e9c182c283 .e .e))))))
private def dead_7_c5 : BST :=
  (.n 0x9b15f2f305080a (.n 0x9b15ea63050607 (.n 0x9b15e9c2840503 (.n 0x9b15e9c2028182 (.n 0x9b15e9c1c28283 (.n 0x9b15e9c1c28282 (.n 0x9b15e9c1c28281 .e .e) .e) (.n 0x9b15e9c2028181 (.n 0x9b15e9c1c30505 .e .e) .e)) (.n 0x9b15e9c2830507 (.n 0x9b15e9c2030503 (.n 0x9b15e9c2028283 .e .e) .e) (.n 0x9b15e9c2838505 .e .e))) (.n 0x9b15e9f3830283 (.n 0x9b15e9c3038505 (.n 0x9b15e9c3030507 (.n 0x9b15e9c2e30283 .e .e) .e) (.n 0x9b15e9c3630283 (.n 0x9b15e9c3040503 .e .e) .e)) (.n 0x9b15ea03838505 (.n 0x9b15ea03830507 (.n 0x9b15ea0305090a .e .e) .e) (.n 0x9b15ea03840503 .e .e)))) (.n 0x9b15eb13830503 (.n 0x9b15eac3838505 (.n 0x9b15ea63830283 (.n 0x9b15ea63050803 (.n 0x9b15ea63050705 .e .e) .e) (.n 0x9b15eac3830507 (.n 0x9b15eac305090a .e .e) .e)) (.n 0x9b15eaf3830505 (.n 0x9b15eaf305080a (.n 0x9b15eac3840503 .e .e) .e) (.n 0x9b15eb1305070a .e .e))) (.n 0x9b15eb93050503 (.n 0x9b15eb53828283 (.n 0x9b15eb53050507 (.n 0x9b15eb3305060a .e .e) .e) (.n 0x9b15eb73050505 .e .e)) (.n 0x9b15f182840503 (.n 0x9b15f182838505 (.n 0x9b15f182830507 .e .e) .e) (.n 0x9b15f1c1828283 .e .e))))) (.n 0x9b161182838505 (.n 0x9b15fb93050503 (.n 0x9b15f982840503 (.n 0x9b15f373050505 (.n 0x9b15f33305060a (.n 0x9b15f2f3830505 .e .e) .e) (.n 0x9b15f982838505 (.n 0x9b15f982830507 .e .e) .e)) (.n 0x9b15fb13830503 (.n 0x9b15fb1305070a (.n 0x9b15f9c1828283 .e .e) .e) (.n 0x9b15fb3305060a .e .e))) (.n 0x9b1609c1828283 (.n 0x9b160982830507 (.n 0x9b16033305060a (.n 0x9b160182830507 .e .e) .e) (.n 0x9b160982840503 (.n 0x9b160982838505 .e .e) .e)) (.n 0x9b160b73050505 (.n 0x9b160b53828283 (.n 0x9b160b53050507 .e .e) .e) (.n 0x9b160b93050503 .e .e)))) (.n 0x9b222ac4070803 (.n 0x9b196203838505 (.n 0x9b161b93050503 (.n 0x9b161982840503 (.n 0x9b161373050505 .e .e) .e) (.n 0x9b196203830507 (.n 0x9b19620305090a .e .e) .e)) (.n 0x9b222ac4070607 (.n 0x9b222ac4060a12 (.n 0x9b196203840503 .e .e) .e) (.n 0x9b222ac4070705 .e .e))) (.n 0x9b222b34060a0c (.n 0x9b222b14060a0e (.n 0x9b222af4070605 (.n 0x9b222af4060a10 .e .e) .e) (.n 0x9b222b14070603 .e .e)) (.n 0x9b222b74060a05 (.n 0x9b222b54070283 (.n 0x9b222b54060a07 .e .e) .e) (.n 0x9b222b94060a03 .e .e))))))
private def dead_7_c6 : BST :=
  (.n 0x9b2a43d2830283 (.n 0x9b264354060283 (.n 0x9b262b54060507 (.n 0x9b262ac4c60705 (.n 0x9b222bd3830283 (.n 0x9b222bd3050803 (.n 0x9b222bd3050705 .e .e) .e) (.n 0x9b262ac4c60607 (.n 0x9b262ac406090a .e .e) .e)) (.n 0x9b262b1406070a (.n 0x9b262af406080a (.n 0x9b262ac4c60803 .e .e) .e) (.n 0x9b262b3406060a .e .e))) (.n 0x9b2642c4060607 (.n 0x9b262bd3030507 (.n 0x9b262b94060503 (.n 0x9b262b74060505 .e .e) .e) (.n 0x9b262bd3040503 (.n 0x9b262bd3038505 .e .e) .e)) (.n 0x9b2642f4060605 (.n 0x9b2642c4060803 (.n 0x9b2642c4060705 .e .e) .e) (.n 0x9b264314060603 .e .e)))) (.n 0x9b2a2b94050503 (.n 0x9b2a2af405080a (.n 0x9b2a2ac4c50607 (.n 0x9b2a2ac405090a (.n 0x9b2643d3030283 .e .e) .e) (.n 0x9b2a2ac4c50803 (.n 0x9b2a2ac4c50705 .e .e) .e)) (.n 0x9b2a2b54050507 (.n 0x9b2a2b3405060a (.n 0x9b2a2b1405070a .e .e) .e) (.n 0x9b2a2b74050505 .e .e))) (.n 0x9b2a42c4050705 (.n 0x9b2a2bd2840503 (.n 0x9b2a2bd2838505 (.n 0x9b2a2bd2830507 .e .e) .e) (.n 0x9b2a42c4050607 .e .e)) (.n 0x9b2a4314050603 (.n 0x9b2a42f4050605 (.n 0x9b2a42c4050803 .e .e) .e) (.n 0x9b2a4354050283 .e .e))))) (.n 0x9d156263050607 (.n 0x9b2e2ac4040503 (.n 0x9b2a4b14030503 (.n 0x9b2a4ac4040503 (.n 0x9b2a4ac4038505 (.n 0x9b2a4ac4030507 .e .e) .e) (.n 0x9b2a4af4030505 (.n 0x9b2a4ac4c30283 .e .e) .e)) (.n 0x9b2e2ac4030507 (.n 0x9b2a4bd1828283 (.n 0x9b2a4b54028283 .e .e) .e) (.n 0x9b2e2ac4038505 .e .e))) (.n 0x9b2e42c4030283 (.n 0x9b2e2b14030503 (.n 0x9b2e2af4030505 (.n 0x9b2e2ac4c30283 .e .e) .e) (.n 0x9b2e2bd1828283 (.n 0x9b2e2b54028283 .e .e) .e)) (.n 0x9d156203838505 (.n 0x9d156203830507 (.n 0x9d15620305090a .e .e) .e) (.n 0x9d156203840503 .e .e)))) (.n 0xa1156203050901 (.n 0xa1155a03050803 (.n 0x9d156263830283 (.n 0x9d156263050803 (.n 0x9d156263050705 .e .e) .e) (.n 0xa1155a03050705 (.n 0xa1155a03050607 .e .e) .e)) (.n 0xa1156203050807 (.n 0xa1156203050707 (.n 0xa1155a03830283 .e .e) .e) (.n 0xa115620305080e .e .e))) (.n 0xa115620305090a (.n 0xa1156203050905 (.n 0xa1156203050903 (.n 0xa1156203050902 .e .e) .e) (.n 0xa1156203050907 .e .e)) (.n 0xa1156203050910 (.n 0xa115620305090e (.n 0xa115620305090c .e .e) .e) (.n 0xa1156203054607 .e .e))))))
private def dead_7_c7 : BST :=
  (.n 0xa1156263830283 (.n 0xa1156203850803 (.n 0xa1156203838282 (.n 0xa1156203830382 (.n 0xa1156203250705 (.n 0xa1156203250607 (.n 0xa1156203054803 .e .e) .e) (.n 0xa1156203830381 (.n 0xa1156203250803 .e .e) .e)) (.n 0xa1156203830507 (.n 0xa1156203830385 (.n 0xa1156203830383 .e .e) .e) (.n 0xa1156203838281 .e .e))) (.n 0xa1156203840283 (.n 0xa1156203838605 (.n 0xa1156203838505 (.n 0xa1156203838283 .e .e) .e) (.n 0xa1156203840182 (.n 0xa1156203840181 .e .e) .e)) (.n 0xa1156203850607 (.n 0xa1156203840603 (.n 0xa1156203840503 .e .e) .e) (.n 0xa1156203850705 .e .e)))) (.n 0xa1156223050803 (.n 0xa1156213050705 (.n 0xa1156203860803 (.n 0xa1156203860705 (.n 0xa1156203860607 .e .e) .e) (.n 0xa1156213050607 (.n 0xa1156203a30283 .e .e) .e)) (.n 0xa1156223050607 (.n 0xa1156213830283 (.n 0xa1156213050803 .e .e) .e) (.n 0xa1156223050705 .e .e))) (.n 0xa1156233830283 (.n 0xa1156233050705 (.n 0xa1156233050607 (.n 0xa1156223830283 .e .e) .e) (.n 0xa1156233050803 .e .e)) (.n 0xa1156263050705 (.n 0xa1156263050607 (.n 0xa1156243050607 .e .e) .e) (.n 0xa1156263050803 .e .e))))) (.n 0xa1157a13050605 (.n 0xa1157a03050802 (.n 0xa1156293050803 (.n 0xa1156273050803 (.n 0xa1156273050705 (.n 0xa1156273050607 .e .e) .e) (.n 0xa1156283050705 (.n 0xa1156273830283 .e .e) .e)) (.n 0xa1157a03050705 (.n 0xa1157a03050607 (.n 0xa1157203050605 .e .e) .e) (.n 0xa1157a03050801 .e .e))) (.n 0xa1157a03830282 (.n 0xa1157a0305080a (.n 0xa1157a03050805 (.n 0xa1157a03050803 .e .e) .e) (.n 0xa1157a03830281 (.n 0xa1157a0305080c .e .e) .e)) (.n 0xa1157a03850605 (.n 0xa1157a03830505 (.n 0xa1157a03830283 .e .e) .e) (.n 0xa1157a03860605 .e .e)))) (.n 0xa1158a03050703 (.n 0xa1157ac4070605 (.n 0xa1157a63050605 (.n 0xa1157a33050605 (.n 0xa1157a23050605 .e .e) .e) (.n 0xa1157ac4060a10 (.n 0xa1157a73050605 .e .e) .e)) (.n 0xa1158a03050701 (.n 0xa1158a03050607 (.n 0xa1158203050603 .e .e) .e) (.n 0xa1158a03050702 .e .e))) (.n 0xa1158a03830181 (.n 0xa1158a0305070c (.n 0xa1158a0305070a (.n 0xa1158a03050705 .e .e) .e) (.n 0xa1158a03050803 .e .e)) (.n 0xa1158a03830503 (.n 0xa1158a03830283 (.n 0xa1158a03830182 .e .e) .e) (.n 0xa1158a03850603 .e .e))))))
private def dead_7_c8 : BST :=
  (.n 0xa115ba03050282 (.n 0xa115aa03050385 (.n 0xa1159a03050603 (.n 0xa1158ac4060a0e (.n 0xa1158a33050603 (.n 0xa1158a23050603 (.n 0xa1158a13050603 .e .e) .e) (.n 0xa1158a73050603 (.n 0xa1158a63050603 .e .e) .e)) (.n 0xa1159a03050601 (.n 0xa1158af4060a0c (.n 0xa1158ac4070603 .e .e) .e) (.n 0xa1159a03050602 .e .e))) (.n 0xa1159b14060a0c (.n 0xa1159a0305060a (.n 0xa1159a03050607 (.n 0xa1159a03050605 .e .e) .e) (.n 0xa1159af4060a0c (.n 0xa1159ac4060a0c .e .e) .e)) (.n 0xa115aa03050382 (.n 0xa115aa03050381 (.n 0xa115a203050283 .e .e) .e) (.n 0xa115aa03050383 .e .e)))) (.n 0xa115aa13050283 (.n 0xa115aa03814182 (.n 0xa115aa03050705 (.n 0xa115aa03050607 (.n 0xa115aa03050507 .e .e) .e) (.n 0xa115aa03814181 (.n 0xa115aa03050803 .e .e) .e)) (.n 0xa115aa03850283 (.n 0xa115aa03830283 (.n 0xa115aa03828283 .e .e) .e) (.n 0xa115aa03860283 .e .e))) (.n 0xa115aac4060a07 (.n 0xa115aa63050283 (.n 0xa115aa33050283 (.n 0xa115aa23050283 .e .e) .e) (.n 0xa115aa73050283 .e .e)) (.n 0xa115ab14060a03 (.n 0xa115aaf4060a05 (.n 0xa115aac4070283 .e .e) .e) (.n 0xa115ba03050281 .e .e))))) (.n 0xa115eb13050603 (.n 0xa115ca03050503 (.n 0xa115baf4060a05 (.n 0xa115ba03050605 (.n 0xa115ba03050505 (.n 0xa115ba03050283 .e .e) .e) (.n 0xa115bac4060a05 (.n 0xa115ba03050705 .e .e) .e)) (.n 0xa115ca03050182 (.n 0xa115ca03050181 (.n 0xa115bb54060a05 .e .e) .e) (.n 0xa115ca03050283 .e .e))) (.n 0xa115eac3050607 (.n 0xa115cac4060a03 (.n 0xa115ca03050803 (.n 0xa115ca03050603 .e .e) .e) (.n 0xa115cb54060a03 (.n 0xa115cb14060a03 .e .e) .e)) (.n 0xa115eac3830283 (.n 0xa115eac3050803 (.n 0xa115eac3050705 .e .e) .e) (.n 0xa115eaf3050605 .e .e)))) (.n 0xa12a2ac4050607 (.n 0xa1262ac4060705 (.n 0xa115fb13050603 (.n 0xa115f2f3050605 (.n 0xa115eb53050283 .e .e) .e) (.n 0xa1262ac4060607 (.n 0xa1160b53050283 .e .e) .e)) (.n 0xa1262b14060603 (.n 0xa1262af4060605 (.n 0xa1262ac4060803 .e .e) .e) (.n 0xa1262b54060283 .e .e))) (.n 0xa12a2b54050283 (.n 0xa12a2af4050605 (.n 0xa12a2ac4050803 (.n 0xa12a2ac4050705 .e .e) .e) (.n 0xa12a2b14050603 .e .e)) (.n 0xa1362ac4060a12 (.n 0xa12e2ac4030283 (.n 0xa12a4ac4030283 .e .e) .e) (.n 0xa1362ac4070607 .e .e))))))
private def dead_7_c9 : BST :=
  (.n 0xa5422a03050705 (.n 0xa5362a03830507 (.n 0xa1362bd3050607 (.n 0xa1362b34060a0c (.n 0xa1362af4070605 (.n 0xa1362af4060a10 (.n 0xa1362ac4070803 .e .e) .e) (.n 0xa1362b14070603 (.n 0xa1362b14060a0e .e .e) .e)) (.n 0xa1362b74060a05 (.n 0xa1362b54070283 (.n 0xa1362b54060a07 .e .e) .e) (.n 0xa1362b94060a03 .e .e))) (.n 0xa3350182840503 (.n 0xa1362bd3830283 (.n 0xa1362bd3050803 (.n 0xa1362bd3050705 .e .e) .e) (.n 0xa3350182838505 (.n 0xa3350182830507 .e .e) .e)) (.n 0xa3410182830283 (.n 0xa3353182830283 (.n 0xa33501c1828283 .e .e) .e) (.n 0xa5362a0305090a .e .e)))) (.n 0xa5364a03030507 (.n 0xa5362a63830283 (.n 0xa5362a63050607 (.n 0xa5362a03840503 (.n 0xa5362a03838505 .e .e) .e) (.n 0xa5362a63050803 (.n 0xa5362a63050705 .e .e) .e)) (.n 0xa5364203050803 (.n 0xa5364203050705 (.n 0xa5364203050607 .e .e) .e) (.n 0xa5364203830283 .e .e))) (.n 0xa5365202838505 (.n 0xa5364a63030283 (.n 0xa5364a03040503 (.n 0xa5364a03038505 .e .e) .e) (.n 0xa5365202830507 .e .e)) (.n 0xa5365a01828283 (.n 0xa5365262830283 (.n 0xa5365202840503 .e .e) .e) (.n 0xa5422a03050607 .e .e))))) (.n 0xa715620305090a (.n 0xa7156203040507 (.n 0xa7155a03038505 (.n 0xa5424a03030283 (.n 0xa5422a03830283 (.n 0xa5422a03050803 .e .e) .e) (.n 0xa7155a03030507 (.n 0xa5425202830283 .e .e) .e)) (.n 0xa7156203038507 (.n 0xa7156203030587 (.n 0xa7155a03040503 .e .e) .e) (.n 0xa7156203038585 .e .e))) (.n 0xa7156203048505 (.n 0xa7156203048501 (.n 0xa715620304070a (.n 0xa7156203040583 .e .e) .e) (.n 0xa7156203048503 (.n 0xa7156203048502 .e .e) .e)) (.n 0xa715620304870a (.n 0xa715620304860a (.n 0xa7156203048507 .e .e) .e) (.n 0xa715620304880a .e .e)))) (.n 0xa7156203838505 (.n 0xa7156203240503 (.n 0xa715620305c803 (.n 0xa715620305c705 (.n 0xa715620305c607 .e .e) .e) (.n 0xa7156203238505 (.n 0xa7156203230507 .e .e) .e)) (.n 0xa7156203660803 (.n 0xa7156203660705 (.n 0xa7156203660607 .e .e) .e) (.n 0xa7156203830507 .e .e))) (.n 0xa7156233030507 (.n 0xa7156223038505 (.n 0xa7156223030507 (.n 0xa7156203840503 .e .e) .e) (.n 0xa7156223040503 .e .e)) (.n 0xa7156243030507 (.n 0xa7156233040503 (.n 0xa7156233038505 .e .e) .e) (.n 0xa7156263050607 .e .e))))))
private def dead_7_c10 : BST :=
  (.n 0xa7158af406060a (.n 0xa7157a03830505 (.n 0xa7157203030505 (.n 0xa7156273030507 (.n 0xa7156264060607 (.n 0xa7156263830283 (.n 0xa7156263050803 .e .e) .e) (.n 0xa7156264060803 (.n 0xa7156264060705 .e .e) .e)) (.n 0xa7156283038505 (.n 0xa7156273040503 (.n 0xa7156273038505 .e .e) .e) (.n 0xa7156293040503 .e .e))) (.n 0xa7157a03040505 (.n 0xa7157a03040501 (.n 0xa7157a03038505 (.n 0xa7157a03030507 .e .e) .e) (.n 0xa7157a03040503 (.n 0xa7157a03040502 .e .e) .e)) (.n 0xa7157a0305c605 (.n 0xa7157a0305080a (.n 0xa7157a0304060a .e .e) .e) (.n 0xa7157a03660605 .e .e)))) (.n 0xa7158a0303860a (.n 0xa7158a03030507 (.n 0xa7157a73030505 (.n 0xa7157a33030505 (.n 0xa7157a23030505 .e .e) .e) (.n 0xa7158203030503 (.n 0xa7157ac406080a .e .e) .e)) (.n 0xa7158a03038503 (.n 0xa7158a03038502 (.n 0xa7158a03038501 .e .e) .e) (.n 0xa7158a03038505 .e .e))) (.n 0xa7158a03830503 (.n 0xa7158a0305c603 (.n 0xa7158a0305070a (.n 0xa7158a03040503 .e .e) .e) (.n 0xa7158a03660603 .e .e)) (.n 0xa7158a73030503 (.n 0xa7158a33030503 (.n 0xa7158a23030503 .e .e) .e) (.n 0xa7158ac406070a .e .e))))) (.n 0xa715aa23028283 (.n 0xa715aa03028381 (.n 0xa7159a0305060a (.n 0xa7159a03030503 (.n 0xa7159a03030502 (.n 0xa7159a03030501 .e .e) .e) (.n 0xa7159a03030507 (.n 0xa7159a03030505 .e .e) .e)) (.n 0xa7159b1406060a (.n 0xa7159af406060a (.n 0xa7159ac406060a .e .e) .e) (.n 0xa715a203028283 .e .e))) (.n 0xa715aa03040503 (.n 0xa715aa03028385 (.n 0xa715aa03028383 (.n 0xa715aa03028382 .e .e) .e) (.n 0xa715aa03038505 (.n 0xa715aa03030507 .e .e) .e)) (.n 0xa715aa03660283 (.n 0xa715aa0305c283 (.n 0xa715aa03050507 .e .e) .e) (.n 0xa715aa03828283 .e .e)))) (.n 0xa715ba03050505 (.n 0xa715ba03028281 (.n 0xa715aac4060507 (.n 0xa715aa73028283 (.n 0xa715aa33028283 .e .e) .e) (.n 0xa715ab14060503 (.n 0xa715aaf4060505 .e .e) .e)) (.n 0xa715ba03030505 (.n 0xa715ba03028283 (.n 0xa715ba03028282 .e .e) .e) (.n 0xa715ba03038505 .e .e))) (.n 0xa715ca03028182 (.n 0xa715bb54060505 (.n 0xa715baf4060505 (.n 0xa715bac4060505 .e .e) .e) (.n 0xa715ca03028181 .e .e)) (.n 0xa715ca03040503 (.n 0xa715ca03030503 (.n 0xa715ca03028283 .e .e) .e) (.n 0xa715ca03050503 .e .e))))))
private def dead_7_c11 : BST :=
  (.n 0xa7222b14060603 (.n 0xa715e9c1828283 (.n 0xa715e981c28283 (.n 0xa715e981828383 (.n 0xa715e181828283 (.n 0xa715cb54060503 (.n 0xa715cb14060503 .e .e) .e) (.n 0xa715e981828382 (.n 0xa715e981828381 .e .e) .e)) (.n 0xa715e981c28281 (.n 0xa715e98182c283 (.n 0xa715e981828385 .e .e) .e) (.n 0xa715e981c28282 .e .e))) (.n 0xa715e982830507 (.n 0xa715e982028182 (.n 0xa715e982028181 (.n 0xa715e981c30505 .e .e) .e) (.n 0xa715e982030503 (.n 0xa715e982028283 .e .e) .e)) (.n 0xa715e982e30283 (.n 0xa715e982840503 (.n 0xa715e982838505 .e .e) .e) (.n 0xa715e9b3030283 .e .e)))) (.n 0xa715f181828283 (.n 0xa715eac3038505 (.n 0xa715ea03040503 (.n 0xa715ea03038505 (.n 0xa715ea03030507 .e .e) .e) (.n 0xa715eac3030507 (.n 0xa715ea63030283 .e .e) .e)) (.n 0xa715eb13030503 (.n 0xa715eaf3030505 (.n 0xa715eac3040503 .e .e) .e) (.n 0xa715eb53028283 .e .e))) (.n 0xa7160b53028283 (.n 0xa715fb13030503 (.n 0xa715f981828283 (.n 0xa715f2f3030505 .e .e) .e) (.n 0xa7160981828283 .e .e)) (.n 0xa7222ac4060803 (.n 0xa7222ac4060705 (.n 0xa7222ac4060607 .e .e) .e) (.n 0xa7222af4060605 .e .e))))) (.n 0xa7422ac4060705 (.n 0xa7362ac406090a (.n 0xa72a2af4030505 (.n 0xa72a2ac4030507 (.n 0xa7222bd3030283 (.n 0xa7222b54060283 .e .e) .e) (.n 0xa72a2ac4040503 (.n 0xa72a2ac4038505 .e .e) .e)) (.n 0xa72a2bd1828283 (.n 0xa72a2b54028283 (.n 0xa72a2b14030503 .e .e) .e) (.n 0xa72a42c4030283 .e .e))) (.n 0xa7362b94060503 (.n 0xa7362b3406060a (.n 0xa7362b1406070a (.n 0xa7362af406080a .e .e) .e) (.n 0xa7362b74060505 (.n 0xa7362b54060507 .e .e) .e)) (.n 0xa7362bd3040503 (.n 0xa7362bd3038505 (.n 0xa7362bd3030507 .e .e) .e) (.n 0xa7422ac4060607 .e .e)))) (.n 0xa74a5201828283 (.n 0xa7450181828283 (.n 0xa7422b14060603 (.n 0xa7422af4060605 (.n 0xa7422ac4060803 .e .e) .e) (.n 0xa7422bd3030283 (.n 0xa7422b54060283 .e .e) .e)) (.n 0xa74a2a03040503 (.n 0xa74a2a03038505 (.n 0xa74a2a03030507 .e .e) .e) (.n 0xa74a4203030283 .e .e))) (.n 0xab157a03050605 (.n 0xab156203050803 (.n 0xab156203050705 (.n 0xab156203050607 .e .e) .e) (.n 0xab156203830283 .e .e)) (.n 0xab4e2ac4060607 (.n 0xab15aa03050283 (.n 0xab158a03050603 .e .e) .e) (.n 0xab4e2ac4060705 .e .e))))))
private def dead_7_c12 : BST :=
  (.n 0xad156263050705 (.n 0xad156202a30507 (.n 0xad156202840507 (.n 0xad155a02838505 (.n 0xab4e2b54060283 (.n 0xab4e2b14060603 (.n 0xab4e2af4060605 .e .e) .e) (.n 0xad155a02830507 (.n 0xab4e2bd3030283 .e .e) .e)) (.n 0xad156202838507 (.n 0xad156202830587 (.n 0xad155a02840503 .e .e) .e) (.n 0xad156202838585 .e .e))) (.n 0xad156202848505 (.n 0xad156202848501 (.n 0xad15620284070a (.n 0xad156202840583 .e .e) .e) (.n 0xad156202848503 (.n 0xad156202848502 .e .e) .e)) (.n 0xad15620284870a (.n 0xad15620284860a (.n 0xad156202848507 .e .e) .e) (.n 0xad15620284880a .e .e)))) (.n 0xad156203838505 (.n 0xad15620305090a (.n 0xad156202e50607 (.n 0xad156202a40503 (.n 0xad156202a38505 .e .e) .e) (.n 0xad156202e50803 (.n 0xad156202e50705 .e .e) .e)) (.n 0xad156203650803 (.n 0xad156203650705 (.n 0xad156203650607 .e .e) .e) (.n 0xad156203830507 .e .e))) (.n 0xad156232830507 (.n 0xad156222838505 (.n 0xad156222830507 (.n 0xad156203840503 .e .e) .e) (.n 0xad156222840503 .e .e)) (.n 0xad156242830507 (.n 0xad156232840503 (.n 0xad156232838505 .e .e) .e) (.n 0xad156263050607 .e .e))))) (.n 0xad157a03830505 (.n 0xad157202830505 (.n 0xad156272830507 (.n 0xad156264050607 (.n 0xad156263830283 (.n 0xad156263050803 .e .e) .e) (.n 0xad156264050803 (.n 0xad156264050705 .e .e) .e)) (.n 0xad156282838505 (.n 0xad156272840503 (.n 0xad156272838505 .e .e) .e) (.n 0xad156292840503 .e .e))) (.n 0xad157a02840505 (.n 0xad157a02840501 (.n 0xad157a02838505 (.n 0xad157a02830507 .e .e) .e) (.n 0xad157a02840503 (.n 0xad157a02840502 .e .e) .e)) (.n 0xad157a0305080a (.n 0xad157a02e50605 (.n 0xad157a0284060a .e .e) .e) (.n 0xad157a03650605 .e .e)))) (.n 0xad158a0283860a (.n 0xad158a02830507 (.n 0xad157a72830505 (.n 0xad157a32830505 (.n 0xad157a22830505 .e .e) .e) (.n 0xad158202830503 (.n 0xad157ac405080a .e .e) .e)) (.n 0xad158a02838503 (.n 0xad158a02838502 (.n 0xad158a02838501 .e .e) .e) (.n 0xad158a02838505 .e .e))) (.n 0xad158a03830503 (.n 0xad158a0305070a (.n 0xad158a02e50603 (.n 0xad158a02840503 .e .e) .e) (.n 0xad158a03650603 .e .e)) (.n 0xad158a72830503 (.n 0xad158a32830503 (.n 0xad158a22830503 .e .e) .e) (.n 0xad158ac405070a .e .e))))))
private def dead_7_c13 : BST :=
  (.n 0xad15cac4050503 (.n 0xad15aa22828283 (.n 0xad15aa02828381 (.n 0xad159a0305060a (.n 0xad159a02830503 (.n 0xad159a02830502 (.n 0xad159a02830501 .e .e) .e) (.n 0xad159a02830507 (.n 0xad159a02830505 .e .e) .e)) (.n 0xad159b1405060a (.n 0xad159af405060a (.n 0xad159ac405060a .e .e) .e) (.n 0xad15a202828283 .e .e))) (.n 0xad15aa02840503 (.n 0xad15aa02828385 (.n 0xad15aa02828383 (.n 0xad15aa02828382 .e .e) .e) (.n 0xad15aa02838505 (.n 0xad15aa02830507 .e .e) .e)) (.n 0xad15aa03650283 (.n 0xad15aa03050507 (.n 0xad15aa02e50283 .e .e) .e) (.n 0xad15aa03828283 .e .e)))) (.n 0xad15ba03050505 (.n 0xad15ba02828281 (.n 0xad15aac4050507 (.n 0xad15aa72828283 (.n 0xad15aa32828283 .e .e) .e) (.n 0xad15ab14050503 (.n 0xad15aaf4050505 .e .e) .e)) (.n 0xad15ba02830505 (.n 0xad15ba02828283 (.n 0xad15ba02828282 .e .e) .e) (.n 0xad15ba02838505 .e .e))) (.n 0xad15ca02828182 (.n 0xad15bb54050505 (.n 0xad15baf4050505 (.n 0xad15bac4050505 .e .e) .e) (.n 0xad15ca02828181 .e .e)) (.n 0xad15ca02840503 (.n 0xad15ca02830503 (.n 0xad15ca02828283 .e .e) .e) (.n 0xad15ca03050503 .e .e))))) (.n 0xad15e9c1828283 (.n 0xad15e941c28283 (.n 0xad15e941828383 (.n 0xad15e141828283 (.n 0xad15cb54050503 (.n 0xad15cb14050503 .e .e) .e) (.n 0xad15e941828382 (.n 0xad15e941828381 .e .e) .e)) (.n 0xad15e941c28281 (.n 0xad15e94182c283 (.n 0xad15e941828385 .e .e) .e) (.n 0xad15e941c28282 .e .e))) (.n 0xad15e972830283 (.n 0xad15e942028182 (.n 0xad15e942028181 (.n 0xad15e941c30505 .e .e) .e) (.n 0xad15e942030503 (.n 0xad15e942028283 .e .e) .e)) (.n 0xad15e982840503 (.n 0xad15e982838505 (.n 0xad15e982830507 .e .e) .e) (.n 0xad15e9b2830283 .e .e)))) (.n 0xad15f141828283 (.n 0xad15eac2838505 (.n 0xad15ea02840503 (.n 0xad15ea02838505 (.n 0xad15ea02830507 .e .e) .e) (.n 0xad15eac2830507 (.n 0xad15ea62830283 .e .e) .e)) (.n 0xad15eb12830503 (.n 0xad15eaf2830505 (.n 0xad15eac2840503 .e .e) .e) (.n 0xad15eb52828283 .e .e))) (.n 0xad160b52828283 (.n 0xad15fb12830503 (.n 0xad15f941828283 (.n 0xad15f2f2830505 .e .e) .e) (.n 0xad160941828283 .e .e)) (.n 0xad222ac4050803 (.n 0xad222ac4050705 (.n 0xad222ac4050607 .e .e) .e) (.n 0xad222af4050605 .e .e))))))
private def dead_7_c14 : BST :=
  (.n 0xb1156203050803 (.n 0xad422ac4050705 (.n 0xad362ac405090a (.n 0xad262af4030505 (.n 0xad262ac4030507 (.n 0xad222bd2830283 (.n 0xad222b54050283 .e .e) .e) (.n 0xad262ac4040503 (.n 0xad262ac4038505 .e .e) .e)) (.n 0xad262bd1828283 (.n 0xad262b54028283 (.n 0xad262b14030503 .e .e) .e) (.n 0xad2642c4030283 .e .e))) (.n 0xad362b94050503 (.n 0xad362b3405060a (.n 0xad362b1405070a (.n 0xad362af405080a .e .e) .e) (.n 0xad362b74050505 (.n 0xad362b54050507 .e .e) .e)) (.n 0xad362bd2840503 (.n 0xad362bd2838505 (.n 0xad362bd2830507 .e .e) .e) (.n 0xad422ac4050607 .e .e)))) (.n 0xad4a4a01828283 (.n 0xad450141828283 (.n 0xad422b14050603 (.n 0xad422af4050605 (.n 0xad422ac4050803 .e .e) .e) (.n 0xad422bd2830283 (.n 0xad422b54050283 .e .e) .e)) (.n 0xad4a2a02840503 (.n 0xad4a2a02838505 (.n 0xad4a2a02830507 .e .e) .e) (.n 0xad4a4202830283 .e .e))) (.n 0xad4e2b14030503 (.n 0xad4e2ac4040503 (.n 0xad4e2ac4038505 (.n 0xad4e2ac4030507 .e .e) .e) (.n 0xad4e2af4030505 .e .e)) (.n 0xb1156203050607 (.n 0xad4e2bd1828283 (.n 0xad4e2b54028283 .e .e) .e) (.n 0xb1156203050705 .e .e))))) (.n 0xb3156201c30505 (.n 0xb15a2bd2830283 (.n 0xb15a2ac4050705 (.n 0xb1158a03050603 (.n 0xb1157a03050605 (.n 0xb1156203830283 .e .e) .e) (.n 0xb15a2ac4050607 (.n 0xb115aa03050283 .e .e) .e)) (.n 0xb15a2b14050603 (.n 0xb15a2af4050605 (.n 0xb15a2ac4050803 .e .e) .e) (.n 0xb15a2b54050283 .e .e))) (.n 0xb3156201828385 (.n 0xb3156201828381 (.n 0xb3156201828283 (.n 0xb3155a01828283 .e .e) .e) (.n 0xb3156201828383 (.n 0xb3156201828382 .e .e) .e)) (.n 0xb3156201c28282 (.n 0xb3156201c28281 (.n 0xb315620182c283 .e .e) .e) (.n 0xb3156201c28283 .e .e)))) (.n 0xb3156203040503 (.n 0xb3156202838505 (.n 0xb3156202028283 (.n 0xb3156202028182 (.n 0xb3156202028181 .e .e) .e) (.n 0xb3156202830507 (.n 0xb3156202030503 .e .e) .e)) (.n 0xb3156203030507 (.n 0xb3156202e30283 (.n 0xb3156202840503 .e .e) .e) (.n 0xb3156203038505 .e .e))) (.n 0xb3156203e30283 (.n 0xb3156203838505 (.n 0xb3156203830507 (.n 0xb3156203630283 .e .e) .e) (.n 0xb3156203840503 .e .e)) (.n 0xb3156263830283 (.n 0xb3156231828283 (.n 0xb3156221828283 .e .e) .e) (.n 0xb3156264030283 .e .e))))))
private def dead_7_c15 : BST :=
  (.n 0xb3222ac4030283 (.n 0xb315aa01414181 (.n 0xb3158a01828181 (.n 0xb3157a02830505 (.n 0xb3157a01828282 (.n 0xb3157a01828281 .e .e) (.n 0xb3157a01828283 .e .e)) (.n 0xb3157a03830505 (.n 0xb3157a03030505 .e .e) (.n 0xb3157ac4030505 .e .e))) (.n 0xb3158a03030503 (.n 0xb3158a01828283 (.n 0xb3158a01828182 .e .e) (.n 0xb3158a02830503 .e .e)) (.n 0xb3158ac4030503 (.n 0xb3158a03830503 .e .e) .e))) (.n 0xb315e8c1414181 (.n 0xb315aa03028283 (.n 0xb315aa01828283 (.n 0xb315aa01414182 .e .e) (.n 0xb315aa02828283 .e .e)) (.n 0xb315aac4028283 (.n 0xb315aa03828283 .e .e) .e)) (.n 0xb315e9c1828283 (.n 0xb315e941828283 (.n 0xb315e8c1414182 .e .e) (.n 0xb315e981828283 .e .e)) (.n 0xb315eac1828283 (.n 0xb315ea01828283 .e .e) .e)))) (.n 0xb34e2b14030503 (.n 0xb3362bd1828283 (.n 0xb3362af4030505 (.n 0xb3362ac4038505 (.n 0xb3362ac4030507 .e .e) (.n 0xb3362ac4040503 .e .e)) (.n 0xb3362b54028283 (.n 0xb3362b14030503 .e .e) .e)) (.n 0xb34e2ac4038505 (.n 0xb34a2a01828283 (.n 0xb3422ac4030283 .e .e) (.n 0xb34e2ac4030507 .e .e)) (.n 0xb34e2af4030505 (.n 0xb34e2ac4040503 .e .e) .e))) (.n 0xb35a2af4030505 (.n 0xb35a2ac4030507 (.n 0xb34e2bd1828283 (.n 0xb34e2b54028283 .e .e) (.n 0xb3562ac4030283 .e .e)) (.n 0xb35a2ac4040503 (.n 0xb35a2ac4038505 .e .e) .e)) (.n 0xb3622ac4030283 (.n 0xb35a2b54028283 (.n 0xb35a2b14030503 .e .e) (.n 0xb35a2bd1828283 .e .e)) (.n 0xb7662ac4030283 (.n 0xb7156203830283 .e .e) .e)))))
private def dead_7 : BST :=
  (.n 0xa1158a03860603 (.n 0x9b15bac4070505 (.n 0x9b156293840503 (.n 0x9b15620383c505 dead_7_c0 dead_7_c1) (.n 0x9b159a0305060a dead_7_c2 dead_7_c3)) (.n 0x9b222bd3050607 (.n 0x9b15e9c1a28283 dead_7_c4 dead_7_c5) (.n 0xa1156203054705 dead_7_c6 dead_7_c7))) (.n 0xab4e2ac4060803 (.n 0xa7156263050705 (.n 0xa1362ac4070705 dead_7_c8 dead_7_c9) (.n 0xa715cac4060503 dead_7_c10 dead_7_c11)) (.n 0xad222b14050603 (.n 0xad158af405060a dead_7_c12 dead_7_c13) (.n 0xb3156271828283 dead_7_c14 dead_7_c15))))
private def dead_8_c0 : BST :=
  (.n 0xb3156201828283 (.n 0xa1156203050607 (.n 0x9b158a0305070a (.n 0x9b156263050705 (.n 0x9b156203838505 (.n 0x9b156203830507 (.n 0x9b15620305090a .e .e) .e) (.n 0x9b156263050607 (.n 0x9b156203840503 .e .e) .e)) (.n 0x9b157a0305080a (.n 0x9b156263830283 (.n 0x9b156263050803 .e .e) .e) (.n 0x9b157a03830505 .e .e))) (.n 0x9b15ca03050503 (.n 0x9b15aa03050507 (.n 0x9b159a0305060a (.n 0x9b158a03830503 .e .e) .e) (.n 0x9b15ba03050505 (.n 0x9b15aa03828283 .e .e) .e)) (.n 0x9b15e982840503 (.n 0x9b15e982838505 (.n 0x9b15e982830507 .e .e) .e) (.n 0x9b15e9c1828283 .e .e)))) (.n 0xa7158a03030503 (.n 0xa115aa03050283 (.n 0xa1156203830283 (.n 0xa1156203050803 (.n 0xa1156203050705 .e .e) .e) (.n 0xa1158a03050603 (.n 0xa1157a03050605 .e .e) .e)) (.n 0xa7156203040503 (.n 0xa7156203038505 (.n 0xa7156203030507 .e .e) .e) (.n 0xa7157a03030505 .e .e))) (.n 0xad156202840503 (.n 0xad156202830507 (.n 0xa715e981828283 (.n 0xa715aa03028283 .e .e) .e) (.n 0xad156202838505 .e .e)) (.n 0xad15aa02828283 (.n 0xad158a02830503 (.n 0xad157a02830505 .e .e) .e) (.n 0xad15e941828283 .e .e))))) (.n 0x4d8ab10182848505 (.n 0x4d8ab10182838507 (.n 0x4d8aad3182830283 (.n 0x4d8aad0182838505 (.n 0x4d8aad0182830507 (.n 0x4c8a80c141828283 .e .e) .e) (.n 0x4d8aad01c1828283 (.n 0x4d8aad0182840503 .e .e) .e)) (.n 0x4d8ab10182834507 (.n 0x4d8ab10182830587 (.n 0x4d8ab10182830508 .e .e) .e) (.n 0x4d8ab10182838506 .e .e))) (.n 0x4d8ab1018284070a (.n 0x4d8ab10182840504 (.n 0x4d8ab1018283c505 (.n 0x4d8ab10182838585 .e .e) .e) (.n 0x4d8ab10182840583 (.n 0x4d8ab10182840507 .e .e) .e)) (.n 0x4d8ab10182848502 (.n 0x4d8ab10182848501 (.n 0x4d8ab10182844503 .e .e) .e) (.n 0x4d8ab10182848503 .e .e)))) (.n 0x4d8ab10192830507 (.n 0x4d8ab10182a38505 (.n 0x4d8ab1018284870a (.n 0x4d8ab1018284860a (.n 0x4d8ab10182848507 .e .e) .e) (.n 0x4d8ab10182a30507 (.n 0x4d8ab1018284880a .e .e) .e)) (.n 0x4d8ab10182e50705 (.n 0x4d8ab10182e50607 (.n 0x4d8ab10182a40503 .e .e) .e) (.n 0x4d8ab10182e50803 .e .e))) (.n 0x4d8ab101b3050803 (.n 0x4d8ab101b3050607 (.n 0x4d8ab10192840503 (.n 0x4d8ab10192838505 .e .e) .e) (.n 0x4d8ab101b3050705 .e .e)) (.n 0x4d8ab101c1828381 (.n 0x4d8ab101c1828303 (.n 0x4d8ab101c1828284 .e .e) .e) (.n 0x4d8ab101c1828382 .e .e))))))
private def dead_8_c1 : BST :=
  (.n 0x4d8ab13182838505 (.n 0x4d8ab10982830507 (.n 0x4d8ab101c2030503 (.n 0x4d8ab101c1c28283 (.n 0x4d8ab101c1a28283 (.n 0x4d8ab101c182c283 (.n 0x4d8ab101c1828385 .e .e) .e) (.n 0x4d8ab101c1c28282 (.n 0x4d8ab101c1c28281 .e .e) .e)) (.n 0x4d8ab101c2028182 (.n 0x4d8ab101c2028181 (.n 0x4d8ab101c1c30505 .e .e) .e) (.n 0x4d8ab101c2028283 .e .e))) (.n 0x4d8ab101c3038505 (.n 0x4d8ab101c2840503 (.n 0x4d8ab101c2838505 (.n 0x4d8ab101c2830507 .e .e) .e) (.n 0x4d8ab101c3030507 (.n 0x4d8ab101c2e30283 .e .e) .e)) (.n 0x4d8ab101d1828283 (.n 0x4d8ab101c3630283 (.n 0x4d8ab101c3040503 .e .e) .e) (.n 0x4d8ab101f3830283 .e .e)))) (.n 0x4d8ab119c1828283 (.n 0x4d8ab11182840503 (.n 0x4d8ab109c1828283 (.n 0x4d8ab10982840503 (.n 0x4d8ab10982838505 .e .e) .e) (.n 0x4d8ab11182838505 (.n 0x4d8ab11182830507 .e .e) .e)) (.n 0x4d8ab11982838505 (.n 0x4d8ab11982830507 (.n 0x4d8ab111c1828283 .e .e) .e) (.n 0x4d8ab11982840503 .e .e))) (.n 0x4d8ab13182830385 (.n 0x4d8ab13182830382 (.n 0x4d8ab13182830381 (.n 0x4d8ab12182830507 .e .e) .e) (.n 0x4d8ab13182830383 .e .e)) (.n 0x4d8ab13182838282 (.n 0x4d8ab13182838281 (.n 0x4d8ab13182830507 .e .e) .e) (.n 0x4d8ab13182838283 .e .e))))) (.n 0x4d8ab50182830507 (.n 0x4d8ab131c3030283 (.n 0x4d8ab13182840603 (.n 0x4d8ab13182840182 (.n 0x4d8ab13182840181 (.n 0x4d8ab13182838605 .e .e) .e) (.n 0x4d8ab13182840503 (.n 0x4d8ab13182840283 .e .e) .e)) (.n 0x4d8ab131c1828283 (.n 0x4d8ab131c1814182 (.n 0x4d8ab131c1814181 .e .e) .e) (.n 0x4d8ab131c2830283 .e .e))) (.n 0x4d8ab13982838505 (.n 0x4d8ab13203050803 (.n 0x4d8ab13203050705 (.n 0x4d8ab13203050607 .e .e) .e) (.n 0x4d8ab13982830507 (.n 0x4d8ab13203830283 .e .e) .e)) (.n 0x4d8ab14182838505 (.n 0x4d8ab139c1828283 (.n 0x4d8ab13982840503 .e .e) .e) (.n 0x4d8ab14982840503 .e .e)))) (.n 0x4d8abd0182840502 (.n 0x4d8abd0182830506 (.n 0x4d8ab501c1828283 (.n 0x4d8ab50182840503 (.n 0x4d8ab50182838505 .e .e) .e) (.n 0x4d8ab90182830505 (.n 0x4d8ab53182830283 .e .e) .e)) (.n 0x4d8abd0182838505 (.n 0x4d8abd0182834505 (.n 0x4d8abd0182830507 .e .e) .e) (.n 0x4d8abd0182840501 .e .e))) (.n 0x4d8abd01b3050605 (.n 0x4d8abd018284060a (.n 0x4d8abd0182840505 (.n 0x4d8abd0182840503 .e .e) .e) (.n 0x4d8abd0182e50605 .e .e)) (.n 0x4d8abd01c1828283 (.n 0x4d8abd01c1828282 (.n 0x4d8abd01c1828281 .e .e) .e) (.n 0x4d8abd01c2830505 .e .e))))))
private def dead_8_c2 : BST :=
  (.n 0x4d8ad10182828283 (.n 0x4d8ac501c1828182 (.n 0x4d8ac50182830507 (.n 0x4d8abd3982830505 (.n 0x4d8abd1982830505 (.n 0x4d8abd1182830505 (.n 0x4d8abd0982830505 .e .e) .e) (.n 0x4d8abd3182830505 (.n 0x4d8abd3182830283 .e .e) .e)) (.n 0x4d8ac10182830503 (.n 0x4d8abd6203830505 (.n 0x4d8abd620305080a .e .e) .e) (.n 0x4d8ac50182830504 .e .e))) (.n 0x4d8ac5018283860a (.n 0x4d8ac50182838502 (.n 0x4d8ac50182838501 (.n 0x4d8ac50182834503 .e .e) .e) (.n 0x4d8ac50182838505 (.n 0x4d8ac50182838503 .e .e) .e)) (.n 0x4d8ac501b3050603 (.n 0x4d8ac50182e50603 (.n 0x4d8ac50182840503 .e .e) .e) (.n 0x4d8ac501c1828181 .e .e)))) (.n 0x4d8ac56203830503 (.n 0x4d8ac51982830503 (.n 0x4d8ac501c3030503 (.n 0x4d8ac501c2830503 (.n 0x4d8ac501c1828283 .e .e) .e) (.n 0x4d8ac51182830503 (.n 0x4d8ac50982830503 .e .e) .e)) (.n 0x4d8ac53982830503 (.n 0x4d8ac53182830503 (.n 0x4d8ac53182830283 .e .e) .e) (.n 0x4d8ac5620305070a .e .e))) (.n 0x4d8acd0182830505 (.n 0x4d8acd0182830502 (.n 0x4d8acd0182830501 (.n 0x4d8ac57a0305060a .e .e) .e) (.n 0x4d8acd0182830503 .e .e)) (.n 0x4d8acd7a0305060a (.n 0x4d8acd620305060a (.n 0x4d8acd0182830507 .e .e) .e) (.n 0x4d8acd8a0305060a .e .e))))) (.n 0x4d8ad53982828283 (.n 0x4d8ad501b3050283 (.n 0x4d8ad50182828385 (.n 0x4d8ad50182828381 (.n 0x4d8ad50182828303 (.n 0x4d8ad50182828284 .e .e) .e) (.n 0x4d8ad50182828383 (.n 0x4d8ad50182828382 .e .e) .e)) (.n 0x4d8ad50182840503 (.n 0x4d8ad50182838505 (.n 0x4d8ad50182830507 .e .e) .e) (.n 0x4d8ad50182e50283 .e .e))) (.n 0x4d8ad50982828283 (.n 0x4d8ad501c1828283 (.n 0x4d8ad501c1414182 (.n 0x4d8ad501c1414181 .e .e) .e) (.n 0x4d8ad501c3028283 (.n 0x4d8ad501c2828283 .e .e) .e)) (.n 0x4d8ad53182828283 (.n 0x4d8ad51982828283 (.n 0x4d8ad51182828283 .e .e) .e) (.n 0x4d8ad53182830283 .e .e)))) (.n 0x4d8add7a03050505 (.n 0x4d8add0182828282 (.n 0x4d8ad57a03050505 (.n 0x4d8ad56203828283 (.n 0x4d8ad56203050507 .e .e) .e) (.n 0x4d8add0182828281 (.n 0x4d8ad58a03050503 .e .e) .e)) (.n 0x4d8add0182838505 (.n 0x4d8add0182830505 (.n 0x4d8add0182828283 .e .e) .e) (.n 0x4d8add6203050505 .e .e))) (.n 0x4d8ae50182830503 (.n 0x4d8ae50182828182 (.n 0x4d8ae50182828181 (.n 0x4d8addaa03050505 .e .e) .e) (.n 0x4d8ae50182828283 .e .e)) (.n 0x4d8ae58a03050503 (.n 0x4d8ae56203050503 (.n 0x4d8ae50182840503 .e .e) .e) (.n 0x4d8ae5aa03050503 .e .e))))))
private def dead_8_c3 : BST :=
  (.n 0x4d8cb10182840503 (.n 0x4d8af4e181828283 (.n 0x4d8af4c141c28283 (.n 0x4d8af4c141828385 (.n 0x4d8af4c141828381 (.n 0x4d8af4c141828303 (.n 0x4d8af4c141828284 .e .e) .e) (.n 0x4d8af4c141828383 (.n 0x4d8af4c141828382 .e .e) .e)) (.n 0x4d8af4c141c28281 (.n 0x4d8af4c141a28283 (.n 0x4d8af4c14182c283 .e .e) .e) (.n 0x4d8af4c141c28282 .e .e))) (.n 0x4d8af4c172830283 (.n 0x4d8af4c142028182 (.n 0x4d8af4c142028181 (.n 0x4d8af4c141c30505 .e .e) .e) (.n 0x4d8af4c142030503 (.n 0x4d8af4c142028283 .e .e) .e)) (.n 0x4d8af4e0c1414182 (.n 0x4d8af4e0c1414181 (.n 0x4d8af4d982830283 .e .e) .e) (.n 0x4d8af4e141828283 .e .e)))) (.n 0x4d8af58982830503 (.n 0x4d8af56182830507 (.n 0x4d8af50182840503 (.n 0x4d8af50182838505 (.n 0x4d8af50182830507 .e .e) .e) (.n 0x4d8af53182830283 (.n 0x4d8af501c1828283 .e .e) .e)) (.n 0x4d8af561c1828283 (.n 0x4d8af56182840503 (.n 0x4d8af56182838505 .e .e) .e) (.n 0x4d8af57982830505 .e .e))) (.n 0x4d8afd8982830503 (.n 0x4d8af97982830505 (.n 0x4d8af8c141828283 (.n 0x4d8af5a982828283 .e .e) .e) (.n 0x4d8afcc141828283 .e .e)) (.n 0x4d8cb10182830507 (.n 0x4d8b05a982828283 (.n 0x4d8b04c141828283 .e .e) .e) (.n 0x4d8cb10182838505 .e .e))))) (.n 0x4d95156262830283 (.n 0x4d93156203038505 (.n 0x4d91157a03050605 (.n 0x4d91156203050705 (.n 0x4d91156203050607 (.n 0x4d8cb101c1828283 .e .e) .e) (.n 0x4d91156203830283 (.n 0x4d91156203050803 .e .e) .e)) (.n 0x4d9115e982830283 (.n 0x4d9115aa03050283 (.n 0x4d91158a03050603 .e .e) .e) (.n 0x4d93156203030507 .e .e))) (.n 0x4d9315e981828283 (.n 0x4d93157a03030505 (.n 0x4d93156263030283 (.n 0x4d93156203040503 .e .e) .e) (.n 0x4d9315aa03028283 (.n 0x4d93158a03030503 .e .e) .e)) (.n 0x4d95156202838505 (.n 0x4d95156202830507 (.n 0x4d93216203030283 .e .e) .e) (.n 0x4d95156202840503 .e .e)))) (.n 0x4e8ab101c1828283 (.n 0x4d95256201828283 (.n 0x4d9515aa02828283 (.n 0x4d95158a02830503 (.n 0x4d95157a02830505 .e .e) .e) (.n 0x4d95216202830283 (.n 0x4d9515e941828283 .e .e) .e)) (.n 0x4e8ab10182838505 (.n 0x4e8ab10182830507 (.n 0x4d97156201828283 .e .e) .e) (.n 0x4e8ab10182840503 .e .e))) (.n 0x508ab10182830383 (.n 0x508ab10182830381 (.n 0x508aad0182830283 (.n 0x4e8ab13182830283 .e .e) .e) (.n 0x508ab10182830382 .e .e)) (.n 0x508ab10182838281 (.n 0x508ab10182830507 (.n 0x508ab10182830385 .e .e) .e) (.n 0x508ab10182838282 .e .e))))))
private def dead_8_c4 : BST :=
  (.n 0x509b158a03050603 (.n 0x508abd0182830283 (.n 0x508ab101c1814182 (.n 0x508ab10182840503 (.n 0x508ab10182840181 (.n 0x508ab10182838605 (.n 0x508ab10182838505 .e .e) .e) (.n 0x508ab10182840283 (.n 0x508ab10182840182 .e .e) .e)) (.n 0x508ab10192830283 (.n 0x508ab10182a30283 (.n 0x508ab10182840603 .e .e) .e) (.n 0x508ab101c1814181 .e .e))) (.n 0x508ab11982830283 (.n 0x508ab101c3030283 (.n 0x508ab101c2830283 (.n 0x508ab101c1828283 .e .e) .e) (.n 0x508ab11182830283 (.n 0x508ab10982830283 .e .e) .e)) (.n 0x508abd0182830281 (.n 0x508ab13982830283 (.n 0x508ab13182830283 .e .e) .e) (.n 0x508abd0182830282 .e .e)))) (.n 0x508ad50182830283 (.n 0x508ac50182830503 (.n 0x508ac50182830181 (.n 0x508abd6203050605 (.n 0x508abd0182830505 .e .e) .e) (.n 0x508ac50182830283 (.n 0x508ac50182830182 .e .e) .e)) (.n 0x508ad50182814182 (.n 0x508ad50182814181 (.n 0x508ac56203050603 .e .e) .e) (.n 0x508ad50182828283 .e .e))) (.n 0x509b156203050607 (.n 0x5093156203030283 (.n 0x508af56182830283 (.n 0x508ad56203050283 .e .e) .e) (.n 0x5095156202830283 .e .e)) (.n 0x509b156203830283 (.n 0x509b156203050803 (.n 0x509b156203050705 .e .e) .e) (.n 0x509b157a03050605 .e .e))))) (.n 0x538ab10181c30505 (.n 0x529b290141828283 (.n 0x529b150182840503 (.n 0x519a80c141828283 (.n 0x509b15e982830283 (.n 0x509b15aa03050283 .e .e) .e) (.n 0x529b150182838505 (.n 0x529b150182830507 .e .e) .e)) (.n 0x529b210182830283 (.n 0x529b153182830283 (.n 0x529b1501c1828283 .e .e) .e) (.n 0x529b250181828283 .e .e))) (.n 0x538ab10181828385 (.n 0x538ab10181828381 (.n 0x538aad0181828283 (.n 0x52a1150182830283 .e .e) .e) (.n 0x538ab10181828383 (.n 0x538ab10181828382 .e .e) .e)) (.n 0x538ab10181c28282 (.n 0x538ab10181c28281 (.n 0x538ab1018182c283 .e .e) .e) (.n 0x538ab10181c28283 .e .e)))) (.n 0x538ab101c1828283 (.n 0x538ab10182838505 (.n 0x538ab10182028283 (.n 0x538ab10182028182 (.n 0x538ab10182028181 .e .e) .e) (.n 0x538ab10182830507 (.n 0x538ab10182030503 .e .e) .e)) (.n 0x538ab10191828283 (.n 0x538ab10182e30283 (.n 0x538ab10182840503 .e .e) .e) (.n 0x538ab101b3030283 .e .e))) (.n 0x538ab13981828283 (.n 0x538ab13182830283 (.n 0x538ab11981828283 (.n 0x538ab11181828283 .e .e) .e) (.n 0x538ab13203030283 .e .e)) (.n 0x538abd0181828283 (.n 0x538abd0181828282 (.n 0x538abd0181828281 .e .e) .e) (.n 0x538abd0182830505 .e .e))))))
private def dead_8_c5 : BST :=
  (.n 0x568ab101c1828283 (.n 0x53a1156203030283 (.n 0x538af4c141828283 (.n 0x538ad50181414182 (.n 0x538ac50182830503 (.n 0x538ac50181828182 (.n 0x538ac50181828181 .e .e) (.n 0x538ac50181828283 .e .e)) (.n 0x538ad50181414181 (.n 0x538ac56203030503 .e .e) .e)) (.n 0x538ad56203028283 (.n 0x538ad50182828283 (.n 0x538ad50181828283 .e .e) .e) (.n 0x538af4c0c1414182 (.n 0x538af4c0c1414181 .e .e) .e))) (.n 0x539b156203038505 (.n 0x5391156203030283 (.n 0x538af56181828283 (.n 0x538af50181828283 .e .e) .e) (.n 0x539b156203030507 (.n 0x5395156201828283 .e .e) .e)) (.n 0x539b158a03030503 (.n 0x539b157a03030505 (.n 0x539b156203040503 .e .e) .e) (.n 0x539b15e981828283 (.n 0x539b15aa03028283 .e .e) .e)))) (.n 0x568ab10141c28283 (.n 0x568ab10141828382 (.n 0x55a7156203030283 (.n 0x558ab10182830283 (.n 0x53a5150181828283 .e .e) .e) (.n 0x568ab10141828381 (.n 0x568aad0141828283 .e .e) .e)) (.n 0x568ab1014182c283 (.n 0x568ab10141828385 (.n 0x568ab10141828383 .e .e) .e) (.n 0x568ab10141c28282 (.n 0x568ab10141c28281 .e .e) .e))) (.n 0x568ab10151828283 (.n 0x568ab10142028182 (.n 0x568ab10142028181 (.n 0x568ab10141c30505 .e .e) .e) (.n 0x568ab10142030503 (.n 0x568ab10142028283 .e .e) .e)) (.n 0x568ab10182838505 (.n 0x568ab10182830507 (.n 0x568ab10172830283 .e .e) .e) (.n 0x568ab101b2830283 (.n 0x568ab10182840503 .e .e) .e))))) (.n 0x568af50141828283 (.n 0x568ac50141828182 (.n 0x568abd0141828281 (.n 0x568ab13182830283 (.n 0x568ab11941828283 (.n 0x568ab11141828283 .e .e) .e) (.n 0x568ab13941828283 (.n 0x568ab13202830283 .e .e) .e)) (.n 0x568abd0182830505 (.n 0x568abd0141828283 (.n 0x568abd0141828282 .e .e) .e) (.n 0x568ac50141828181 (.n 0x568abd6202830505 .e .e) .e))) (.n 0x568ad50141828283 (.n 0x568ac56202830503 (.n 0x568ac50182830503 (.n 0x568ac50141828283 .e .e) .e) (.n 0x568ad50141414182 (.n 0x568ad50141414181 .e .e) .e)) (.n 0x568af4a0c1414181 (.n 0x568ad56202828283 (.n 0x568ad50182828283 .e .e) .e) (.n 0x568af4c141828283 (.n 0x568af4a0c1414182 .e .e) .e)))) (.n 0x56a5150141828283 (.n 0x569b156202840503 (.n 0x5693156201828283 (.n 0x5691156202830283 (.n 0x568af56141828283 .e .e) .e) (.n 0x569b156202838505 (.n 0x569b156202830507 .e .e) .e)) (.n 0x569b15aa02828283 (.n 0x569b158a02830503 (.n 0x569b157a02830505 .e .e) .e) (.n 0x56a1156202830283 (.n 0x569b15e941828283 .e .e) .e))) (.n 0x598ab10141828283 (.n 0x58ad156202830283 (.n 0x588ab10182830283 (.n 0x56a7156201828283 .e .e) .e) (.n 0x598ab100c1414182 (.n 0x598ab100c1414181 .e .e) .e)) (.n 0x599b156201828283 (.n 0x598ab101c1828283 (.n 0x598ab10181828283 .e .e) .e) (.n 0x59ad156201828283 (.n 0x59a7156201828283 .e .e) .e))))))
private def dead_8 : BST :=
  (.n 0x4d8af0c141828283 (.n 0x4d8abd01c3030505 (.n 0x4d8ab101c1828383 dead_8_c0 dead_8_c1) dead_8_c2) (.n 0x538abd6203030505 (.n 0x508ab10182838283 dead_8_c3 dead_8_c4) dead_8_c5))
private def dead_9 : BST :=
  (.n 0x26c55898c141814181 (.n 0x26c55880c141a28283 (.n 0x538ab10181828283 (.n 0x4d8abd0182830505 (.n 0x4d8ab10182840503 (.n 0x4d8ab10182838505 (.n 0x4d8ab10182830507 .e .e) .e) (.n 0x4d8ab13182830283 (.n 0x4d8ab101c1828283 .e .e) .e)) (.n 0x4d8af4c141828283 (.n 0x4d8ad50182828283 (.n 0x4d8ac50182830503 .e .e) .e) (.n 0x508ab10182830283 .e .e))) (.n 0x26c55880c141828381 (.n 0x26c55880c141828284 (.n 0x26c55680c141828283 (.n 0x568ab10141828283 .e .e) .e) (.n 0x26c55880c141828303 .e .e)) (.n 0x26c55880c141828385 (.n 0x26c55880c141828383 (.n 0x26c55880c141828382 .e .e) .e) (.n 0x26c55880c14182c283 .e .e)))) (.n 0x26c55880c172830283 (.n 0x26c55880c142028181 (.n 0x26c55880c141c28283 (.n 0x26c55880c141c28282 (.n 0x26c55880c141c28281 .e .e) .e) (.n 0x26c55880c141c30505 .e .e)) (.n 0x26c55880c142030503 (.n 0x26c55880c142028283 (.n 0x26c55880c142028182 .e .e) .e) (.n 0x26c55880c151828283 .e .e))) (.n 0x26c55880e141828283 (.n 0x26c55880e0c1414181 (.n 0x26c55880d982830283 (.n 0x26c55880c941828283 .e .e) .e) (.n 0x26c55880e0c1414182 .e .e)) (.n 0x26c55888c141828283 (.n 0x26c55884c141828283 (.n 0x26c55880e181828283 .e .e) .e) (.n 0x26c5588cc141828283 .e .e))))) (.n 0x26c57a80c141828283 (.n 0x26c56280c141828181 (.n 0x26c55a80c141828283 (.n 0x26c558990182830283 (.n 0x26c55898c141828283 (.n 0x26c55898c141814182 .e .e) .e) (.n 0x26c5589cc141828283 .e .e)) (.n 0x26c55e80c141828283 (.n 0x26c55e80c141828282 (.n 0x26c55e80c141828281 .e .e) .e) (.n 0x26c55eb10182830505 .e .e))) (.n 0x26c56a80c141414182 (.n 0x26c562b10182830503 (.n 0x26c56280c141828283 (.n 0x26c56280c141828182 .e .e) .e) (.n 0x26c56a80c141414181 .e .e)) (.n 0x26c57a60a0c1414181 (.n 0x26c56ab10182828283 (.n 0x26c56a80c141828283 .e .e) .e) (.n 0x26c57a60a0c1414182 .e .e)))) (.n 0x284d8ab10182830283 (.n 0x26ca8ab10141828283 (.n 0x26c88ab10182830283 (.n 0x26c65880c141828283 (.n 0x26c57ab0c141828283 .e .e) .e) (.n 0x26c98ab10181828283 .e .e)) (.n 0x28455880c141814182 (.n 0x28455880c141814181 (.n 0x27455880c141828283 .e .e) .e) (.n 0x28455880c141828283 .e .e))) (.n 0x29cd8ab10181828283 (.n 0x29c55880c0c1414182 (.n 0x29c55880c0c1414181 (.n 0x294d8a80c141828283 .e .e) .e) (.n 0x29c55880c141828283 .e .e)) (.n 0x2b455880c141828283 (.n 0x2b455880a0c1414182 (.n 0x2b455880a0c1414181 .e .e) .e) (.n 0x2b4d8ab10141828283 .e .e))))))
private def dead_10 : BST :=
  (.n 0x1362ac4060a0c1414181 (.n 0x26c55880c141828283 .e .e) (.n 0x1362ac4060a0c1414182 .e .e))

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
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_1 : allBST (checkState dead_1 1) dead_2 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_2 : allBST (checkState dead_2 2) dead_3 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_3_c0 : allBST (checkState dead_3 3) dead_4_c0 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_3_c1 : allBST (checkState dead_3 3) dead_4_c1 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_3 : allBST (checkState dead_3 3) dead_4 = true := by
  simp only [dead_4, allBST, hvalid_3_c0, hvalid_3_c1, Bool.and_true]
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
private theorem hvalid_4_c4 : allBST (checkState dead_4 4) dead_5_c4 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_4_c5 : allBST (checkState dead_4 4) dead_5_c5 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_4_c6 : allBST (checkState dead_4 4) dead_5_c6 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_4_c7 : allBST (checkState dead_4 4) dead_5_c7 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_4 : allBST (checkState dead_4 4) dead_5 = true := by
  simp only [dead_5, allBST, hvalid_4_c0, hvalid_4_c1, hvalid_4_c2, hvalid_4_c3, hvalid_4_c4, hvalid_4_c5, hvalid_4_c6, hvalid_4_c7, Bool.and_true]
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
private theorem hvalid_5_c8 : allBST (checkState dead_5 5) dead_6_c8 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_5_c9 : allBST (checkState dead_5 5) dead_6_c9 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_5_c10 : allBST (checkState dead_5 5) dead_6_c10 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_5_c11 : allBST (checkState dead_5 5) dead_6_c11 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_5_c12 : allBST (checkState dead_5 5) dead_6_c12 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_5_c13 : allBST (checkState dead_5 5) dead_6_c13 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_5_c14 : allBST (checkState dead_5 5) dead_6_c14 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_5_c15 : allBST (checkState dead_5 5) dead_6_c15 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_5_c16 : allBST (checkState dead_5 5) dead_6_c16 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_5_c17 : allBST (checkState dead_5 5) dead_6_c17 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_5 : allBST (checkState dead_5 5) dead_6 = true := by
  simp only [dead_6, allBST, hvalid_5_c0, hvalid_5_c1, hvalid_5_c2, hvalid_5_c3, hvalid_5_c4, hvalid_5_c5, hvalid_5_c6, hvalid_5_c7, hvalid_5_c8, hvalid_5_c9, hvalid_5_c10, hvalid_5_c11, hvalid_5_c12, hvalid_5_c13, hvalid_5_c14, hvalid_5_c15, hvalid_5_c16, hvalid_5_c17, Bool.and_true]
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
private theorem hvalid_6_c4 : allBST (checkState dead_6 6) dead_7_c4 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_6_c5 : allBST (checkState dead_6 6) dead_7_c5 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_6_c6 : allBST (checkState dead_6 6) dead_7_c6 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_6_c7 : allBST (checkState dead_6 6) dead_7_c7 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_6_c8 : allBST (checkState dead_6 6) dead_7_c8 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_6_c9 : allBST (checkState dead_6 6) dead_7_c9 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_6_c10 : allBST (checkState dead_6 6) dead_7_c10 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_6_c11 : allBST (checkState dead_6 6) dead_7_c11 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_6_c12 : allBST (checkState dead_6 6) dead_7_c12 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_6_c13 : allBST (checkState dead_6 6) dead_7_c13 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_6_c14 : allBST (checkState dead_6 6) dead_7_c14 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_6_c15 : allBST (checkState dead_6 6) dead_7_c15 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_6 : allBST (checkState dead_6 6) dead_7 = true := by
  simp only [dead_7, allBST, hvalid_6_c0, hvalid_6_c1, hvalid_6_c2, hvalid_6_c3, hvalid_6_c4, hvalid_6_c5, hvalid_6_c6, hvalid_6_c7, hvalid_6_c8, hvalid_6_c9, hvalid_6_c10, hvalid_6_c11, hvalid_6_c12, hvalid_6_c13, hvalid_6_c14, hvalid_6_c15, Bool.and_true]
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
private theorem hvalid_7_c2 : allBST (checkState dead_7 7) dead_8_c2 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_7_c3 : allBST (checkState dead_7 7) dead_8_c3 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_7_c4 : allBST (checkState dead_7 7) dead_8_c4 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_7_c5 : allBST (checkState dead_7 7) dead_8_c5 = true := by
  decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem hvalid_7 : allBST (checkState dead_7 7) dead_8 = true := by
  simp only [dead_8, allBST, hvalid_7_c0, hvalid_7_c1, hvalid_7_c2, hvalid_7_c3, hvalid_7_c4, hvalid_7_c5, Bool.and_true]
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
  fun (u : Fin 6) (v : Fin 6) => (6912333661 : ℕ).testBit (6 * u.val + v.val)

private def posL : List (Fin 6 × Fin 6) := [(0, 0), (0, 2), (0, 3), (0, 4), (1, 0), (1, 2), (1, 3), (1, 4), (2, 0), (2, 2), (2, 3), (2, 4), (4, 2), (4, 3), (4, 4), (5, 1), (5, 2)]

private def negL : List (Fin 6 × Fin 6) := [(0, 1), (0, 5), (1, 1), (1, 5), (2, 1), (2, 5), (3, 0), (3, 1), (3, 2), (3, 3), (3, 4), (3, 5), (4, 0), (4, 1), (4, 5), (5, 0), (5, 3), (5, 4), (5, 5)]

private def samp (i : Fin 646) : Fin 6 × Fin 6 :=
  if i.val < 323 then negL.getD (i.val % 19) (0, 0)
  else posL.getD ((i.val - 323) / 19) (0, 0)

private def rawInputs : List W := [0x7ffffffffffffffffff80003000060000c000180003000060000c000180003000060000c000180003000060000c000180003, 0x7ffffffffffffffffff80000000000000000000000c000180003000060000c000180003000060000c000180003000060000c000180003000060000c, 0x7ffffffffffffffffff800000000000000000000000000000000000000003000060000c000180003000060000c000180003000060000c000180003000060000c0001800030, 0xfc001f8003f0007e000fc001f8003f0007e000fc001f8003f0007e000fc001f8003f0007e000fc0, 0xffffffffffffff800000000000000000000000000000000000000000000000000000000070000e0001c0003800070000e0001c0003800070000e0001c0003800070000e0001c000380007000, 0x3fffffffff0000000000000000000000000000000000000000000000000000000000000000000000078000f0001e0003c00078000f0001e0003c00078000f0001e0003c00078000f0001e0003c00078000, 0x3ffff800000000000003ffff800000000000003ffff890401208024100482009040120802410048200904012080241004820090401208024100482009040, 0x7ffff00000000000000000000000000000000000000000000000000000000000000000000000020950412a08254104a820950412a08254104a820950412a08254104a820950412a08254104a82095, 0x3ffff800000000000003ffff8000000001ffffc00000000000001ffffc00000000000001ffffc0000001000020000400008000100002000040000800010000200004000080001000020000400008000100, 0x1ffffc000000000ffffe00000000000000ffffe00000000000000ffffe000000000102002040040800810010200204004080081001020020400408008100102002040040800810010200, 0xffffe0000000007ffff000000000000007ffff000000000000007ffff00000000000000204004080081001020020400408008100102002040040800810010200204004080081001020020400, 0x4482a89055120aa24154482a89055120aa24154482a89055120aa24154482a89055120aa24154482a]

private theorem input_rows : ∀ i : Fin 646,
    rawInputs.map (bit i) = PEqualNP.Represents.oneEach (samp i).1 (samp i).2 := by
  decide +kernel

private theorem goal_rows : ∀ i : Fin 646, bit i goal = A (samp i).1 (samp i).2 := by
  decide +kernel

private theorem rows_eval (C : Circuit) (hr : PEqualNP.Represents.Represents A C) (i : Fin 646) :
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
    have hb : ∀ i ∈ sortNat ids, i + 1 < 128 := fun i hi =>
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

end PEqualNP.Outside.V_meta_124257__k11_aux

theorem PEqualNP.Outside.V_meta_124257__k11 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 6912333661 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 6912333661 (6 * i.val + j.val)) C →
  11 ≤ C.size) := by
  refine ⟨?_, ?_⟩
  · exact ⟨({ gates := [{ op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [0, 1] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [12, 2] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [13, 4] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [13, 6] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [15, 8] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [7, 16] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [16, 9] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [17, 5] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [18, 10] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [14, 20] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [21, 19] }], output := 22 } : PEqualNP.CircuitLowerBounds.Circuit), by simp [PEqualNP.MetaComplexity.Monotone2], by decide, by decide, by decide +kernel⟩
  · intro C hm _ hr
    by_contra hlt
    exact PEqualNP.Outside.V_meta_124257__k11_aux.no_small C hm (by omega) hr
