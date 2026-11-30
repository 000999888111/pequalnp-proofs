import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_97504_aux

-- Adapted from the Apache-2.0 live-wire checker by Bastian Milan (PR 12547),
-- as specialized in PEqualNP.Outside.L_meta_20588.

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

abbrev W := BitVec 180

def ops (x y : W) : List W := [x &&& y, x ||| y]

def sep (x : W) : BitVec 90 := ((x >>> 90) &&& ~~~x).setWidth 90

def cuts (ws : List W) : BitVec 90 := ws.foldr (fun w v => sep w ||| v) 0

def goal : W := (-1 : BitVec 90) ++ (0 : BitVec 90)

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

def differs (i : Fin 90) (w : W) : Prop :=
  w.getLsbD (90 + i.val) = true ∧ w.getLsbD i.val = false

theorem ops_differs (i : Fin 90) (a b : W) (z : W) (hz : z ∈ basicOps a b)
    (hd : differs i z) : differs i a ∨ differs i b := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  unfold differs at hd ⊢
  rcases hz with rfl | rfl <;> revert hd <;>
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or] <;>
    cases a.getLsbD (90 + i.val) <;> cases a.getLsbD i.val <;>
    cases b.getLsbD (90 + i.val) <;> cases b.getLsbD i.val <;> simp

theorem goal_differs : ∀ i : Fin 90, differs i goal := by
  unfold differs
  decide +kernel

theorem cuts_spec (ws : List W) (i : Fin 90) :
    (cuts ws).getLsbD i.val = true ↔ ∃ w ∈ ws, differs i w := by
  induction ws with
  | nil => simp [cuts]
  | cons a rest ih =>
    change (sep a ||| cuts rest).getLsbD i.val = true ↔ _
    rw [BitVec.getLsbD_or, Bool.or_eq_true, ih]
    have hi : i.val < 180 := by omega
    simp [sep, i.isLt, differs, hi, Nat.add_comm]

theorem cuts_full {k : ℕ} {ws : List W} (h : live basicOps goal k ws.toFinset) :
    cuts ws = -1 := by
  apply BitVec.eq_of_getElem_eq
  intro j hj
  have hw := live_separates (differs ⟨j, hj⟩) (goal_differs ⟨j, hj⟩) (ops_differs ⟨j, hj⟩) h
  have hbit := (cuts_spec ws ⟨j, hj⟩).mpr (by simpa using hw)
  change (cuts ws)[j] = (BitVec.allOnes 90)[j]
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

set_option maxRecDepth 100000 in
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

set_option maxRecDepth 100000 in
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
        apply dispatch_complete (k := k) (extra := extra) (optimized k) hop hk (by omega) (by omega) (cuts_full hl)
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

set_option maxRecDepth 100000 in
theorem search_complete (n : ℕ) (inputs : List W)
    (hn : inputs.Nodup) (h : build basicOps goal n inputs.toFinset) : search n inputs = true := by
  classical
  obtain ⟨s,hs,hl⟩ := compress h
  let ws := inputs.filter (· ∈ s)
  have eq : ws.toFinset = s := by
    ext w
    simp only [ws, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
    exact fun hw => List.mem_toFinset.mp (hs hw)
  have hnd : ws.Nodup := hn.filter _
  have hl' : live basicOps goal n ws.toFinset := eq.symm ▸ hl
  have sz := live_card hl'
  rw [List.toFinset_card_of_nodup hnd] at sz
  exact List.any_eq_true.mpr ⟨ws,List.mem_sublists.mpr (List.filter_sublist ..),
    by simp [sz, cuts_full hl', optimized_complete n ws _ hnd (by omega : n+1-ws.length+ws.length=n+1) hl']⟩

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def possible (w : List W) (z : W) : Bool :=
  z == 0 || z == BitVec.allOnes 180 || w.any (fun u => z == u ||
    w.any (fun v => z == (u &&& v) || z == (u ||| v)))

def bit (k : Fin 180) (z : W) : Bool := z[k.val]

theorem read_bit (w : List W) (i : ℕ) (k : Fin 180) :
    (w.map (bit k)).getD i false = bit k (w.getD i 0) := by
  by_cases h : i < w.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_none (Nat.le_of_not_gt h), bit]

theorem read_wire (w : List W) (i : ℕ) : w.getD i 0 = 0 ∨ w.getD i 0 ∈ w := by
  by_cases h : i < w.length
  · exact Or.inr (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h])
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_gt h)]

theorem atom {ws : List W} {x : W} (hx : x = 0 ∨ x ∈ ws) : possible ws x := by
  rcases hx with rfl | hx
  · simp [possible]
  · simp only [possible, Bool.or_eq_true, beq_iff_eq, List.any_eq_true]
    exact .inr ⟨x, hx, .inl rfl⟩

theorem pair {ws : List W} {x y : W} (hx : x = 0 ∨ x ∈ ws) (hy : y = 0 ∨ y ∈ ws) :
    possible ws (x &&& y) ∧ possible ws (x ||| y) := by
  rcases hx with rfl | hx
  · simpa [possible] using atom hy
  rcases hy with rfl | hy
  · simpa [possible] using atom (.inr hx)
  · simp only [possible, Bool.or_eq_true, beq_iff_eq, List.any_eq_true]
    constructor
    · exact .inr ⟨x, hx, .inr ⟨y, hy, .inl rfl⟩⟩
    · exact .inr ⟨x, hx, .inr ⟨y, hy, .inr rfl⟩⟩

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def legal (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2

set_option maxRecDepth 2000 in
theorem gate_table (w ws : List W) (hw : w ⊆ ws) (g : Gate) (hg : legal g) :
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
    · exact ⟨BitVec.allOnes 180, by simp [possible], by simp [step, GateOp.eval, bit]; decide⟩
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
  ∀ u ∈ w, u = 0 ∨ u = BitVec.allOnes 180 ∨ u ∈ available

theorem classify {available : Finset W} {ws : List W} (hw : represents available ws)
    {z : W} (hz : possible ws z) :
    z = 0 ∨ z = BitVec.allOnes 180 ∨ z ∈ available ∨
      ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧ z ∈ basicOps a b := by
  have lift {t : W} (h : t = 0 ∨ t = BitVec.allOnes 180 ∨ t ∈ available) :
      t = 0 ∨ t = BitVec.allOnes 180 ∨ t ∈ available ∨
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

abbrev State := ℕ × List W

def branches (extra : ℕ) (a b : W) (r : List W) : List State :=
  (ops a b).flatMap fun w =>
    let v := sep w ||| cuts r
    (if v == -1 then [(extra, w :: r)] else []) ++
    (if (extra != 0) && (v ||| sep a == -1) then [(extra-1, w :: a :: r)] else []) ++
    (if (extra != 0) && (v ||| sep b == -1) then [(extra-1, w :: b :: r)] else []) ++
    (if (extra ≥ 2) && (v ||| sep a ||| sep b == -1) then [(extra-2, w :: a :: b :: r)] else [])

theorem any_guard (p : Bool) (x : State) (f : State → Bool) :
    (if p then [x] else []).any f = (p && f x) := by cases p <;> simp

theorem branch_eq (extra : ℕ) (next : ℕ → List W → Bool) (a b : W) (r : List W) :
    dispatch extra next a b r = (branches extra a b r).any (fun x => next x.1 x.2) := by
  unfold dispatch branches
  rw [List.any_flatMap]
  dsimp only
  apply congrArg (List.any (ops a b))
  funext w
  simp only [List.any_append, any_guard]
  generalize (extra != 0) = b₁
  cases b₁ <;> simp [Bool.or_assoc, Bool.and_assoc]

def children (extra : ℕ) (ws : List W) : List State :=
  (pairs ws).flatMap fun (a,b,r) => branches extra a b r

theorem optimized_layer (k e : ℕ) (ws : List W) :
    optimized (k+1) e ws = ((ws == [goal] || ws == [~~~goal]) ||
      (children e ws).any (fun x => optimized k x.1 x.2)) := by
  simp only [optimized, children, List.any_flatMap]
  apply congrArg (fun z => (ws == [goal] || ws == [~~~goal]) || z)
  apply congrArg (List.any (pairs ws))
  funext ⟨a,b,r⟩
  exact branch_eq ..

theorem reject_of_children {k e : ℕ} {ws : List W} {layer : List State}
    (stop : (ws == [goal] || ws == [~~~goal]) = false)
    (split : children e ws = layer)
    (reject : (layer.any fun s => optimized k s.1 s.2) = false) :
    optimized (k+1) e ws = false := by rw [optimized_layer, stop, split, reject]; rfl



abbrev Rejected (k : ℕ) := {s : State // optimized k s.1 s.2 = false}

def leaf (k e : ℕ) (ws : List W) (check : optimized k e ws = false := by decide +kernel) :
    Rejected k := ⟨(e,ws),check⟩

theorem reject_list (k : ℕ) (xs : List (Rejected k)) :
    ((xs.map Subtype.val).any fun s => optimized k s.1 s.2) = false := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,List.any_cons,x.property,ih,Bool.false_or]

def node (k e : ℕ) (ws : List W) (xs : List (Rejected k))
    (stop : (ws == [goal] || ws == [~~~goal]) = false := by decide +kernel)
    (split : children e ws = xs.map Subtype.val := by decide +kernel) : Rejected (k+1) :=
  ⟨(e,ws),reject_of_children stop split (reject_list k xs)⟩



theorem cuts_super {k : ℕ} {ws rest : List W} (sub : ws ⊆ rest)
    (h : live basicOps goal k ws.toFinset) : cuts rest = -1 := by
  apply BitVec.eq_of_getElem_eq
  intro j hj
  obtain ⟨w, hw, hit⟩ := live_separates (differs ⟨j,hj⟩) (goal_differs ⟨j,hj⟩) (ops_differs ⟨j,hj⟩) h
  have hbit := (cuts_spec rest ⟨j,hj⟩).mpr ⟨w, sub (List.mem_toFinset.mp hw), hit⟩
  change (cuts rest)[j] = (BitVec.allOnes 90)[j]
  rw [BitVec.getElem_allOnes]
  simpa only [BitVec.getLsbD_eq_getElem hj] using hbit

def choices (pre : List W) : List W → List State
  | [] => if pre.length ≤ 7 ∧ cuts pre = -1 then [(7-pre.length, pre)] else []
  | a :: r => if pre.length ≤ 7 ∧ cuts (pre ++ a :: r) = -1 then
      choices pre r ++ choices (pre ++ [a]) r else []

theorem choices_mem (pre todo xs : List W) (sub : xs.Sublist todo) (nd : (pre ++ xs).Nodup)
    (hl : live basicOps goal 6 (pre ++ xs).toFinset) :
    (7-(pre ++ xs).length, pre ++ xs) ∈ choices pre todo := by
  induction todo generalizing pre xs with
  | nil =>
    have hnil : xs = [] := by simpa using sub
    subst xs
    simp only [List.append_nil] at nd hl ⊢
    have bound := live_card hl
    rw [List.toFinset_card_of_nodup nd] at bound
    simp [choices,bound,cuts_full hl]
  | cons a todo ih =>
    have bound := live_card hl
    rw [List.toFinset_card_of_nodup nd] at bound
    have small : pre.length ≤ 7 := by simp at bound; omega
    have full := cuts_super (rest := pre ++ a :: todo) ((List.Sublist.append (.refl pre) sub).subset) hl
    rw [choices,if_pos ⟨small,full⟩,List.mem_append]
    rcases List.sublist_cons_iff.mp sub with skip | ⟨ys,rfl,take⟩
    · left
      exact ih _ _ skip nd hl
    · right
      have e : pre ++ a :: ys = (pre ++ [a]) ++ ys := by simp
      rw [e] at nd hl ⊢
      exact ih _ _ take nd hl

def excluded (pre todo : List W) : Prop :=
  ((choices pre todo).any fun s => optimized 6 s.1 s.2) = false

theorem splitExcluded (pre : List W) (a : W) (r : List W)
    (h : excluded pre r) (j : excluded (pre ++ [a]) r) : excluded pre (a :: r) := by
  unfold excluded at *
  rw [choices]
  split <;> simp [h,j]

theorem block (pre todo : List W) (xs : List (Rejected 6))
    (h : choices pre todo = xs.map Subtype.val := by decide +kernel) : excluded pre todo := by
  unfold excluded
  rw [h]
  exact reject_list _ _

theorem impossible {bank : List W} (nd : bank.Nodup) (bad : excluded [] bank)
    (h : build basicOps goal 6 bank.toFinset) : False := by
  classical
  obtain ⟨s,hs,hl⟩ := compress h
  let ws := bank.filter (· ∈ s)
  have eq : ws.toFinset = s := by
    ext w
    simp only [ws,List.mem_toFinset,List.mem_filter,decide_eq_true_eq,and_iff_right_iff_imp]
    exact fun hw => List.mem_toFinset.mp (hs hw)
  have hn : ws.Nodup := nd.filter _
  have run : live basicOps goal 6 ws.toFinset := eq.symm ▸ hl
  have mem := choices_mem [] bank ws (List.filter_sublist ..) (by simpa using hn) (by simpa using run)
  have le := live_card run
  rw [List.toFinset_card_of_nodup hn] at le
  have accept := optimized_complete 6 ws (7-ws.length) hn (by omega) run
  unfold excluded at bad
  have yes : ((choices [] bank).any fun s => optimized 6 s.1 s.2) = true :=
    List.any_eq_true.mpr ⟨(7-ws.length,ws), by simpa using mem,accept⟩
  simp_all


def v0 : W := (((1124898 * 2^52 + 1482461793292586) * 2^52 + 603906761555968) * 2^52 + 1073709056)
def v1 : W := (((2247748 * 2^52 + 2683440019677772) * 2^52 + 1206714011484160) * 2^52 + 35183298347008)
def v2 : W := (((3145824 * 2^52 + 13194542198784) * 2^52 + 1688849860263936) * 2^52 + 35184372056064)
def v3 : W := (((3370598 * 2^52 + 3884418246062958) * 2^52 + 1809521261412352) * 2^52 + 35184372056064)
def v4 : W := (((3671664 * 2^52 + 226506307745798) * 2^52 + 1971149470695424) * 2^52 + 35184372088831)
def v5 : W := (((3970681 * 2^52 + 790710429891734) * 2^52 + 2131678168350720) * 2^52 + 35184372088831)
def v6 : W := (((4485256 * 2^52 + 3959462204818544) * 2^52 + 2407930464829695) * 2^52 + 4468415255281664)
def v7 : W := (((8880399 * 2^52 + 37247093081985) * 2^52 + 263882799054592) * 2^52 + 0)
def v8 : W := (((13103503 * 2^52 + 3995609752717297) * 2^52 + 2531075775528959) * 2^52 + 4468415255281664)
def v9 : W := (274869518336 * 2^52 + 0)
def v10 : W := (((2048 * 2^52 + 281483566907400) * 2^52 + 1374381146112) * 2^52 + 0)
def v11 : W := (((16253424 * 2^52 + 68171801360385) * 2^52 + 4222399520178176) * 2^52 + 0)
def v12 : W := (((13105551 * 2^52 + 4277093319624697) * 2^52 + 2532450156675071) * 2^52 + 4468415255281664)
def v13 : W := (274877906943 * 2^52 + 4503599627370495)
def v14 : W := (((16253424 * 2^52 + 68171801360385) * 2^52 + 4222399528566783) * 2^52 + 4503599627370495)
def v15 : W := (((16478198 * 2^52 + 3939395505224559) * 2^52 + 4343070929715199) * 2^52 + 4503599627370495)
def v16 : W := (((824857 * 2^52 + 777515887692950) * 2^52 + 442828308086784) * 2^52 + 32767)
def v17 : W := (((1536 * 2^52 + 211112675180550) * 2^52 + 824633720832) * 2^52 + 0)
def v18 : W := (((4193919 * 2^52 + 4450821458575358) * 2^52 + 2251524935778304) * 2^52 + 35184372088831)
def v19 : W := (((299017 * 2^52 + 564204122145936) * 2^52 + 160528697655296) * 2^52 + 0)
def v20 : W := (((13629343 * 2^52 + 4208921518264311) * 2^52 + 2813375385960447) * 2^52 + 4468415255314431)
def v21 : W := (((524304 * 2^52 + 2199090366464) * 2^52 + 281474976710656) * 2^52 + 0)
def v22 : W := (((16553977 * 2^52 + 843488598686871) * 2^52 + 4383752851554304) * 2^52 + 32767)
def v23 : W := (((13631391 * 2^52 + 4490405085171711) * 2^52 + 2814749767106559) * 2^52 + 4468415255314431)
def v24 : W := (((221190 * 2^52 + 3378627461776224) * 2^52 + 118747255799808) * 2^52 + 0)
def v25 : W := (((16252911 * 2^52 + 4501400537004031) * 2^52 + 4221849781141503) * 2^52 + 4503599627337728)
def v26 : W := (((3145824 * 2^52 + 13194542198784) * 2^52 + 1688849860263936) * 2^52 + 0)
def v27 : W := (((16478198 * 2^52 + 3939395505224559) * 2^52 + 4343070921326592) * 2^52 + 35184372056064)
def v28 : W := (((223238 * 2^52 + 3660111028683624) * 2^52 + 119846767427584) * 2^52 + 0)
def v29 : W := (((16252911 * 2^52 + 4501400537004031) * 2^52 + 4222124650659839) * 2^52 + 4503599627337728)
def v30 : W := (((12583296 * 2^52 + 52778168795137) * 2^52 + 2251799813685248) * 2^52 + 0)
def v31 : W := (((16773631 * 2^52 + 4011003385282545) * 2^52 + 4501675482021887) * 2^52 + 4468415255281664)
def v32 : W := (((12583296 * 2^52 + 52778168795137) * 2^52 + 2252074683203584) * 2^52 + 0)
def v33 : W := (((16775679 * 2^52 + 4292486952189945) * 2^52 + 4502774993649663) * 2^52 + 4468415255281664)
def v34 : W := (((525840 * 2^52 + 213311765547014) * 2^52 + 282299610431488) * 2^52 + 32767)
def v35 : W := (((16777215 * 2^52 + 4503599627370495) * 2^52 + 4503599627370495) * 2^52 + 4503599627370495)
def v36 : W := (((12804486 * 2^52 + 3431405630571361) * 2^52 + 2370547077873663) * 2^52 + 4468415255281664)
def v37 : W := (((12806534 * 2^52 + 3712889197478761) * 2^52 + 2371921459019775) * 2^52 + 4468415255281664)
def v38 : W := 0
def v39 : W := (((826905 * 2^52 + 1058999454600350) * 2^52 + 444202689232896) * 2^52 + 32767)
def v40 : W := (((2048 * 2^52 + 281483566907400) * 2^52 + 1099511627776) * 2^52 + 0)
def v41 : W := (((3370598 * 2^52 + 3884418246062958) * 2^52 + 1809796130930688) * 2^52 + 35184372056064)
def v42 : W := (((16255472 * 2^52 + 349655368267785) * 2^52 + 4223499031805952) * 2^52 + 0)
def v43 : W := (((824857 * 2^52 + 777515887692950) * 2^52 + 443103177605120) * 2^52 + 32767)
def v44 : W := (((13103503 * 2^52 + 3995609752717297) * 2^52 + 2531350645047295) * 2^52 + 4468415255281664)
def v45 : W := (((294921 * 2^52 + 1236988331136) * 2^52 + 158329674399744) * 2^52 + 0)
def v46 : W := (((9410335 * 2^52 + 813525992443799) * 2^52 + 548381432741632) * 2^52 + 32767)
def v47 : W := (((196614 * 2^52 + 824658887424) * 2^52 + 105553116266496) * 2^52 + 0)
def v48 : W := (((12054383 * 2^52 + 3920840680257519) * 2^52 + 1967850944200448) * 2^52 + 35184372056064)
def v49 : W := (((8388864 * 2^52 + 35185445863425) * 2^52 + 0) * 2^52 + 0)
def v50 : W := (((16744959 * 2^52 + 70233448578945) * 2^52 + 4486282319232768) * 2^52 + 0)
def v51 : W := (((266248 * 2^52 + 564066678998032) * 2^52 + 142936511610880) * 2^52 + 0)
def v52 : W := (((5043865 * 2^52 + 4172911413513462) * 2^52 + 2707822261305599) * 2^52 + 4468415255314431)
def v53 : W := (((24576 * 2^52 + 3377802802888800) * 2^52 + 13194139533312) * 2^52 + 0)
def v54 : W := (((7831278 * 2^52 + 4466077647992702) * 2^52 + 4204257586708735) * 2^52 + 4503599627337728)
def v55 : W := (((4194432 * 2^52 + 17592722931712) * 2^52 + 2251799813685248) * 2^52 + 0)
def v56 : W := (((16544248 * 2^52 + 4010041283247217) * 2^52 + 4378530171322623) * 2^52 + 4468415255281664)
def v57 : W := (((3147360 * 2^52 + 224307217379334) * 2^52 + 1689674493984768) * 2^52 + 35184372056064)
def v58 : W := (((16775167 * 2^52 + 4222116060463095) * 2^52 + 4502225246224383) * 2^52 + 4503599627370495)
def v59 : W := (((3670128 * 2^52 + 15393632565248) * 2^52 + 1970324836974592) * 2^52 + 0)
def v60 : W := (((16553977 * 2^52 + 843488598686871) * 2^52 + 4383752851554304) * 2^52 + 35184372088831)
def v61 : W := (((3972729 * 2^52 + 1072193996799134) * 2^52 + 2133052549496832) * 2^52 + 35184372088831)
def v62 : W := (((16249327 * 2^52 + 4008804294916081) * 2^52 + 4219925635792895) * 2^52 + 4503599627337728)
def v63 : W := (((16253424 * 2^52 + 68171801360385) * 2^52 + 4222399520178176) * 2^52 + 35184372056064)
def v64 : W := (((16251375 * 2^52 + 4290287861823481) * 2^52 + 4221300016939007) * 2^52 + 4503599627337728)
def v65 : W := (((1024 * 2^52 + 140741783453700) * 2^52 + 549755813888) * 2^52 + 0)
def v66 : W := (((3071581 * 2^52 + 3320214123917022) * 2^52 + 1648992563757056) * 2^52 + 35183298379775)
def v67 : W := (((147460 * 2^52 + 2252418307850816) * 2^52 + 79164837199872) * 2^52 + 0)
def v68 : W := (((15203791 * 2^52 + 4426631464544253) * 2^52 + 3658624949813247) * 2^52 + 4503598553628672)
def v69 : W := (((2097216 * 2^52 + 8796361465856) * 2^52 + 1125899906842624) * 2^52 + 0)
def v70 : W := (((16403956 * 2^52 + 2742815459572301) * 2^52 + 4303213624819712) * 2^52 + 35183298347008)
def v71 : W := (((149508 * 2^52 + 2533901874758216) * 2^52 + 80264348827648) * 2^52 + 0)
def v72 : W := (((15203791 * 2^52 + 4426631464544253) * 2^52 + 3658899819331583) * 2^52 + 4503598553628672)
def v73 : W := (((2247748 * 2^52 + 2683440019677772) * 2^52 + 1206988881002496) * 2^52 + 35183298347008)
def v74 : W := (((512 * 2^52 + 70370891726850) * 2^52 + 274877906944) * 2^52 + 0)
def v75 : W := (((1949243 * 2^52 + 2189606789258686) * 2^52 + 1046460191735808) * 2^52 + 1073741823)
def v76 : W := (((73730 * 2^52 + 1126209153925408) * 2^52 + 39582418599936) * 2^52 + 0)
def v77 : W := (((14154671 * 2^52 + 4351862392084475) * 2^52 + 3095400118484991) * 2^52 + 4468416328990720)
def v78 : W := (((1048608 * 2^52 + 4398180732928) * 2^52 + 562949953421312) * 2^52 + 0)
def v79 : W := (((16329714 * 2^52 + 1546235413920043) * 2^52 + 4263356328312832) * 2^52 + 1073709056)
def v80 : W := (((75778 * 2^52 + 1407692720832808) * 2^52 + 40681930227712) * 2^52 + 0)
def v81 : W := (((14154671 * 2^52 + 4351862392084475) * 2^52 + 3095674988003327) * 2^52 + 4468416328990720)
def v82 : W := (((1124898 * 2^52 + 1482461793292586) * 2^52 + 604181631074304) * 2^52 + 1073709056)
def v83 : W := (((562705 * 2^52 + 776416342509718) * 2^52 + 302090819731456) * 2^52 + 32767)
def v84 : W := (((16291825 * 2^52 + 842389053503639) * 2^52 + 4243015363198976) * 2^52 + 32767)
def v85 : W := (((3931767 * 2^52 + 4449721913392126) * 2^52 + 2110787447422976) * 2^52 + 35184372088831)
def v86 : W := (((36865 * 2^52 + 563104576962704) * 2^52 + 19791209299968) * 2^52 + 0)
def v87 : W := (((564753 * 2^52 + 1057899909417118) * 2^52 + 303465200877568) * 2^52 + 32767)
def v88 : W := (((262152 * 2^52 + 1099545183232) * 2^52 + 140737488355328) * 2^52 + 0)
def v89 : W := (((3632750 * 2^52 + 3885517791246190) * 2^52 + 1950258749767680) * 2^52 + 35184372056064)
def v90 : W := (((16515576 * 2^52 + 69271346543617) * 2^52 + 4363137008533504) * 2^52 + 0)
def v91 : W := (((264200 * 2^52 + 282583112090632) * 2^52 + 142111869501440) * 2^52 + 0)
def v92 : W := (((826905 * 2^52 + 1058999454600350) * 2^52 + 443927819714560) * 2^52 + 32767)
def v93 : W := (((13105551 * 2^52 + 4277093319624697) * 2^52 + 2532175287156735) * 2^52 + 4468415255281664)
def v94 : W := (((16255472 * 2^52 + 349655368267785) * 2^52 + 4223499040194559) * 2^52 + 4503599627370495)
def v95 : W := (((524304 * 2^52 + 2199090366464) * 2^52 + 281474976710656) * 2^52 + 32767)
def v96 : W := (((16553977 * 2^52 + 843488598686871) * 2^52 + 4383752859942911) * 2^52 + 4503599627370495)
def v97 : W := (((12583296 * 2^52 + 52778168795137) * 2^52 + 2251799822073855) * 2^52 + 4468415255281664)
def v98 : W := (((16773631 * 2^52 + 4011003385282545) * 2^52 + 4501675482021887) * 2^52 + 4503599627370495)
def v99 : W := (((2048 * 2^52 + 281483566907400) * 2^52 + 1374389534719) * 2^52 + 4503599627370495)
def v100 : W := 32767
def v101 : W := (((824857 * 2^52 + 777515887692950) * 2^52 + 443103185993727) * 2^52 + 4503599627370495)
def v102 : W := 35184372056064
def v103 : W := (((3370598 * 2^52 + 3884418246062958) * 2^52 + 1809796139319295) * 2^52 + 4503599627370495)
def v104 : W := (8388607 * 2^52 + 4468415255281664)
def v105 : W := (((13103503 * 2^52 + 3995609752717297) * 2^52 + 2531350645047295) * 2^52 + 4503599627370495)
def v106 : W := (((8882447 * 2^52 + 318730659989385) * 2^52 + 264982310682368) * 2^52 + 0)
def v107 : W := (((4487304 * 2^52 + 4240945771725944) * 2^52 + 2409029976457471) * 2^52 + 4468415255281664)
def v108 : W := (((3972729 * 2^52 + 1072193996799134) * 2^52 + 2132777679978496) * 2^52 + 35184372088831)
def v109 : W := (((3673712 * 2^52 + 507989874653198) * 2^52 + 1972248982323200) * 2^52 + 35184372088831)
def v110 : W := (((3894902 * 2^52 + 3886617336429422) * 2^52 + 2090996238123008) * 2^52 + 35184372088831)
def v111 : W := (((16254960 * 2^52 + 279284476540935) * 2^52 + 4223224153899008) * 2^52 + 35184372088831)
def v112 : W := (((3147872 * 2^52 + 294678109106184) * 2^52 + 1689949371891712) * 2^52 + 35184372056064)
def v113 : W := (((564753 * 2^52 + 1057899909417118) * 2^52 + 303190331359232) * 2^52 + 32767)
def v114 : W := (((264200 * 2^52 + 282583112090632) * 2^52 + 141836999983104) * 2^52 + 0)
def v115 : W := (((16740350 * 2^52 + 3940495050407791) * 2^52 + 4483808418070527) * 2^52 + 4503599627370495)
def v116 : W := (((2509900 * 2^52 + 2684539564861004) * 2^52 + 1347451499839488) * 2^52 + 35183298347008)
def v117 : W := (((1387050 * 2^52 + 1483561338475818) * 2^52 + 744644249911296) * 2^52 + 1073709056)
theorem b4 : excluded [] [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ []
theorem b9 : excluded [v16] [v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ []
theorem b15 : excluded [v16,v3] [v9,v10,v11,v12,v13,v14,v15] := block _ _ []
def c1 := leaf 5 0 [v17,v16,v3,v8,v11,v12]
def c2 := leaf 5 0 [v18,v16,v3,v8,v11,v12]
def c3 := leaf 5 0 [v19,v16,v8,v3,v11,v12]
def c4 := leaf 5 1 [v20,v16,v3,v11,v12]
def c5 := leaf 5 0 [v20,v16,v8,v3,v11,v12]
def c6 := leaf 5 0 [v21,v16,v11,v3,v8,v12]
def c7 := leaf 5 0 [v22,v16,v11,v3,v8,v12]
def c8 := leaf 5 0 [v19,v16,v12,v3,v8,v11]
def c9 := leaf 5 1 [v23,v16,v3,v8,v11]
def c10 := leaf 5 0 [v23,v16,v12,v3,v8,v11]
def c11 := leaf 5 0 [v24,v3,v8,v16,v11,v12]
def c12 := leaf 5 1 [v25,v3,v16,v11,v12]
def c13 := leaf 5 0 [v25,v3,v8,v16,v11,v12]
def c14 := leaf 5 0 [v26,v3,v11,v16,v8,v12]
def c15 := leaf 5 0 [v27,v3,v11,v16,v8,v12]
def c16 := leaf 5 1 [v28,v3,v16,v8,v11]
def c17 := leaf 5 0 [v28,v3,v12,v16,v8,v11]
def c18 := leaf 5 0 [v29,v3,v12,v16,v8,v11]
def c19 := leaf 5 1 [v30,v11,v16,v3,v12]
def c20 := leaf 5 0 [v30,v8,v11,v16,v3,v12]
def c21 := leaf 5 0 [v31,v8,v11,v16,v3,v12]
def c22 := leaf 5 1 [v8,v12,v16,v3,v11]
def c23 := leaf 5 0 [v8,v8,v12,v16,v3,v11]
def c24 := leaf 5 1 [v12,v8,v16,v3,v11]
def c25 := leaf 5 0 [v12,v8,v12,v16,v3,v11]
def c26 := leaf 5 0 [v32,v11,v12,v16,v3,v8]
def c27 := leaf 5 1 [v33,v11,v16,v3,v8]
def c28 := leaf 5 0 [v33,v11,v12,v16,v3,v8]
def c0 := node 5 2 [v16,v3,v8,v11,v12] [c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c21,c22,c23,c24,c25,c26,c27,c28]
def c30 := leaf 5 0 [v20,v16,v3,v11,v12,v15]
def c31 := leaf 5 0 [v23,v16,v3,v8,v11,v15]
def c32 := leaf 5 0 [v34,v16,v3,v8,v11,v12]
def c33 := leaf 5 0 [v35,v16,v3,v8,v11,v12]
def c34 := leaf 5 0 [v25,v3,v16,v11,v12,v15]
def c35 := leaf 5 0 [v28,v3,v16,v8,v11,v15]
def c36 := leaf 5 1 [v3,v16,v8,v11,v12]
def c37 := leaf 5 0 [v3,v3,v16,v8,v11,v12]
def c38 := leaf 5 0 [v3,v15,v16,v8,v11,v12]
def c39 := leaf 5 0 [v15,v3,v16,v8,v11,v12]
def c40 := leaf 5 0 [v30,v11,v16,v3,v12,v15]
def c41 := leaf 5 0 [v8,v12,v16,v3,v11,v15]
def c42 := leaf 5 0 [v12,v8,v16,v3,v11,v15]
def c43 := leaf 5 1 [v36,v16,v3,v11,v12]
def c44 := leaf 5 0 [v36,v8,v16,v3,v11,v12]
def c45 := leaf 5 0 [v36,v15,v16,v3,v11,v12]
def c46 := leaf 5 0 [v35,v8,v16,v3,v11,v12]
def c47 := leaf 5 0 [v33,v11,v16,v3,v8,v15]
def c48 := leaf 5 1 [v11,v16,v3,v8,v12]
def c49 := leaf 5 0 [v11,v11,v16,v3,v8,v12]
def c50 := leaf 5 0 [v11,v15,v16,v3,v8,v12]
def c51 := leaf 5 0 [v15,v11,v16,v3,v8,v12]
def c52 := leaf 5 1 [v37,v16,v3,v8,v11]
def c53 := leaf 5 0 [v37,v12,v16,v3,v8,v11]
def c54 := leaf 5 0 [v37,v15,v16,v3,v8,v11]
def c55 := leaf 5 0 [v35,v12,v16,v3,v8,v11]
def c29 := node 5 1 [v16,v3,v8,v11,v12,v15] [c30,c31,c32,c33,c34,c35,c36,c37,c38,c39,c40,c41,c42,c43,c44,c45,c46,c47,c48,c49,c50,c51,c52,c53,c54,c55]
def c56 := leaf 6 1 [v16,v3,v8,v11,v12,v14]
def c57 := leaf 6 0 [v16,v3,v8,v11,v12,v14,v15]
def c58 := leaf 6 1 [v16,v3,v8,v11,v12,v13]
def c59 := leaf 6 0 [v16,v3,v8,v11,v12,v13,v15]
def c60 := leaf 6 0 [v16,v3,v8,v11,v12,v13,v14]
def c62 := leaf 5 0 [v17,v16,v3,v8,v10,v11]
def c63 := leaf 5 0 [v18,v16,v3,v8,v10,v11]
def c64 := leaf 5 0 [v19,v16,v8,v3,v10,v11]
def c65 := leaf 5 0 [v20,v16,v8,v3,v10,v11]
def c66 := leaf 5 0 [v38,v16,v10,v3,v8,v11]
def c67 := leaf 5 1 [v39,v16,v3,v8,v11]
def c68 := leaf 5 0 [v39,v16,v10,v3,v8,v11]
def c69 := leaf 5 0 [v21,v16,v11,v3,v8,v10]
def c70 := leaf 5 0 [v22,v16,v11,v3,v8,v10]
def c71 := leaf 5 0 [v24,v3,v8,v16,v10,v11]
def c72 := leaf 5 0 [v25,v3,v8,v16,v10,v11]
def c73 := leaf 5 1 [v40,v3,v16,v8,v11]
def c74 := leaf 5 0 [v40,v3,v10,v16,v8,v11]
def c75 := leaf 5 0 [v41,v3,v10,v16,v8,v11]
def c76 := leaf 5 0 [v26,v3,v11,v16,v8,v10]
def c77 := leaf 5 0 [v27,v3,v11,v16,v8,v10]
def c78 := leaf 5 0 [v38,v8,v10,v16,v3,v11]
def c79 := leaf 5 0 [v12,v8,v10,v16,v3,v11]
def c80 := leaf 5 0 [v30,v8,v11,v16,v3,v10]
def c81 := leaf 5 0 [v31,v8,v11,v16,v3,v10]
def c82 := leaf 5 0 [v9,v10,v11,v16,v3,v8]
def c83 := leaf 5 2 [v42,v16,v3,v8]
def c84 := leaf 5 1 [v42,v10,v16,v3,v8]
def c85 := leaf 5 1 [v42,v11,v16,v3,v8]
def c86 := leaf 5 0 [v42,v10,v11,v16,v3,v8]
def c61 := node 5 2 [v16,v3,v8,v10,v11] [c62,c63,c64,c65,c66,c67,c68,c69,c70,c71,c72,c73,c74,c75,c76,c77,c78,c24,c79,c80,c81,c82,c83,c84,c85,c86]
def c88 := leaf 5 0 [v39,v16,v3,v8,v11,v15]
def c89 := leaf 5 0 [v34,v16,v3,v8,v10,v11]
def c90 := leaf 5 0 [v35,v16,v3,v8,v10,v11]
def c91 := leaf 5 0 [v40,v3,v16,v8,v11,v15]
def c92 := leaf 5 1 [v3,v16,v8,v10,v11]
def c93 := leaf 5 0 [v3,v3,v16,v8,v10,v11]
def c94 := leaf 5 0 [v3,v15,v16,v8,v10,v11]
def c95 := leaf 5 0 [v15,v3,v16,v8,v10,v11]
def c96 := leaf 5 0 [v36,v8,v16,v3,v10,v11]
def c97 := leaf 5 0 [v35,v8,v16,v3,v10,v11]
def c98 := leaf 5 1 [v42,v16,v3,v8,v15]
def c99 := leaf 5 0 [v42,v10,v16,v3,v8,v15]
def c100 := leaf 5 0 [v42,v11,v16,v3,v8,v15]
def c101 := leaf 5 1 [v10,v16,v3,v8,v11]
def c102 := leaf 5 0 [v10,v10,v16,v3,v8,v11]
def c103 := leaf 5 0 [v10,v15,v16,v3,v8,v11]
def c104 := leaf 5 0 [v15,v10,v16,v3,v8,v11]
def c105 := leaf 5 1 [v11,v16,v3,v8,v10]
def c106 := leaf 5 0 [v11,v11,v16,v3,v8,v10]
def c107 := leaf 5 0 [v11,v15,v16,v3,v8,v10]
def c108 := leaf 5 0 [v15,v11,v16,v3,v8,v10]
def c87 := node 5 1 [v16,v3,v8,v10,v11,v15] [c88,c89,c90,c91,c92,c93,c94,c95,c42,c96,c97,c98,c99,c100,c101,c102,c103,c104,c105,c106,c107,c108]
def c109 := leaf 6 1 [v16,v3,v8,v10,v11,v14]
def c110 := leaf 6 0 [v16,v3,v8,v10,v11,v14,v15]
def c111 := leaf 6 1 [v16,v3,v8,v10,v11,v13]
def c112 := leaf 6 0 [v16,v3,v8,v10,v11,v13,v15]
def c113 := leaf 6 0 [v16,v3,v8,v10,v11,v13,v14]
def c115 := leaf 5 0 [v20,v16,v3,v10,v11,v12]
def c116 := leaf 5 0 [v38,v16,v3,v8,v11,v12]
def c117 := leaf 5 0 [v39,v16,v3,v8,v11,v12]
def c118 := leaf 5 0 [v19,v16,v3,v8,v10,v11]
def c119 := leaf 5 0 [v23,v16,v3,v8,v10,v11]
def c120 := leaf 5 0 [v25,v3,v16,v10,v11,v12]
def c121 := leaf 5 0 [v40,v3,v16,v8,v11,v12]
def c122 := leaf 5 0 [v41,v3,v16,v8,v11,v12]
def c123 := leaf 5 0 [v28,v3,v16,v8,v10,v11]
def c124 := leaf 5 0 [v29,v3,v16,v8,v10,v11]
def c125 := leaf 5 0 [v38,v8,v16,v3,v11,v12]
def c126 := leaf 5 0 [v12,v8,v16,v3,v11,v12]
def c127 := leaf 5 0 [v30,v11,v16,v3,v10,v12]
def c128 := leaf 5 1 [v8,v16,v3,v10,v11]
def c129 := leaf 5 0 [v8,v8,v16,v3,v10,v11]
def c130 := leaf 5 0 [v8,v12,v16,v3,v10,v11]
def c131 := leaf 5 0 [v12,v8,v16,v3,v10,v11]
def c132 := leaf 5 0 [v9,v11,v16,v3,v8,v12]
def c133 := leaf 5 1 [v42,v16,v3,v8,v12]
def c134 := leaf 5 0 [v42,v10,v16,v3,v8,v12]
def c135 := leaf 5 0 [v42,v11,v16,v3,v8,v12]
def c136 := leaf 5 0 [v10,v12,v16,v3,v8,v11]
def c137 := leaf 5 1 [v12,v16,v3,v8,v11]
def c138 := leaf 5 0 [v12,v10,v16,v3,v8,v11]
def c139 := leaf 5 0 [v12,v12,v16,v3,v8,v11]
def c140 := leaf 5 0 [v32,v11,v16,v3,v8,v10]
def c141 := leaf 5 0 [v33,v11,v16,v3,v8,v10]
def c114 := node 5 1 [v16,v3,v8,v10,v11,v12] [c115,c116,c117,c118,c119,c120,c121,c122,c123,c124,c125,c126,c127,c128,c129,c130,c131,c132,c133,c134,c135,c101,c102,c136,c137,c138,c139,c140,c141]
def c142 := leaf 6 0 [v16,v3,v8,v10,v11,v12,v15]
def c143 := leaf 6 0 [v16,v3,v8,v10,v11,v12,v14]
def c144 := leaf 6 0 [v16,v3,v8,v10,v11,v12,v13]
theorem b17 : excluded [v16,v3,v8] [v10,v11,v12,v13,v14,v15] := block _ _ [c0,c29,c56,c57,c58,c59,c60,c61,c87,c109,c110,c111,c112,c113,c114,c142,c143,c144]
def c146 := leaf 5 0 [v20,v16,v3,v9,v11,v12]
def c147 := leaf 5 0 [v43,v16,v3,v8,v11,v12]
def c148 := leaf 5 0 [v23,v16,v3,v8,v9,v11]
def c149 := leaf 5 0 [v25,v3,v16,v9,v11,v12]
def c150 := leaf 5 0 [v38,v3,v16,v8,v11,v12]
def c151 := leaf 5 0 [v28,v3,v16,v8,v9,v11]
def c152 := leaf 5 0 [v44,v8,v16,v3,v11,v12]
def c153 := leaf 5 0 [v30,v11,v16,v3,v9,v12]
def c154 := leaf 5 0 [v8,v12,v16,v3,v9,v11]
def c155 := leaf 5 0 [v12,v8,v16,v3,v9,v11]
def c156 := leaf 5 0 [v11,v9,v16,v3,v8,v12]
def c157 := leaf 5 0 [v9,v12,v16,v3,v8,v11]
def c158 := leaf 5 0 [v12,v9,v16,v3,v8,v11]
def c159 := leaf 5 0 [v33,v11,v16,v3,v8,v9]
def c145 := node 5 1 [v16,v3,v8,v9,v11,v12] [c146,c116,c147,c148,c149,c150,c122,c151,c125,c152,c153,c154,c155,c132,c48,c156,c49,c157,c137,c158,c139,c159]
def c160 := leaf 6 0 [v16,v3,v8,v9,v11,v12,v15]
def c161 := leaf 6 0 [v16,v3,v8,v9,v11,v12,v14]
def c162 := leaf 6 0 [v16,v3,v8,v9,v11,v12,v13]
def c163 := leaf 6 1 [v16,v3,v8,v9,v10,v11]
def c164 := leaf 6 0 [v16,v3,v8,v9,v10,v11,v15]
def c165 := leaf 6 0 [v16,v3,v8,v9,v10,v11,v14]
def c166 := leaf 6 0 [v16,v3,v8,v9,v10,v11,v13]
def c167 := leaf 6 0 [v16,v3,v8,v9,v10,v11,v12]
theorem b18 : excluded [v16,v3,v8,v9] [v10,v11,v12,v13,v14,v15] := block _ _ [c145,c160,c161,c162,c163,c164,c165,c166,c167]
theorem b16 : excluded [v16,v3,v8] [v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b17 b18
theorem b14 : excluded [v16,v3] [v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b15 b16
def c169 := leaf 5 0 [v45,v16,v3,v8,v11,v12]
def c170 := leaf 5 0 [v46,v16,v3,v8,v11,v12]
def c171 := leaf 5 0 [v20,v16,v3,v7,v11,v12]
def c172 := leaf 5 0 [v23,v16,v3,v7,v8,v11]
def c173 := leaf 5 0 [v47,v3,v16,v8,v11,v12]
def c174 := leaf 5 0 [v48,v3,v16,v8,v11,v12]
def c175 := leaf 5 0 [v25,v3,v16,v7,v11,v12]
def c176 := leaf 5 0 [v28,v3,v16,v7,v8,v11]
def c177 := leaf 5 0 [v7,v8,v16,v3,v11,v12]
def c178 := leaf 5 1 [v8,v16,v3,v11,v12]
def c179 := leaf 5 0 [v8,v7,v16,v3,v11,v12]
def c180 := leaf 5 0 [v8,v8,v16,v3,v11,v12]
def c181 := leaf 5 0 [v49,v11,v16,v3,v8,v12]
def c182 := leaf 5 0 [v50,v11,v16,v3,v8,v12]
def c183 := leaf 5 0 [v7,v12,v16,v3,v8,v11]
def c184 := leaf 5 0 [v12,v7,v16,v3,v8,v11]
def c185 := leaf 5 0 [v30,v11,v16,v3,v7,v12]
def c186 := leaf 5 0 [v8,v12,v16,v3,v7,v11]
def c187 := leaf 5 0 [v12,v8,v16,v3,v7,v11]
def c188 := leaf 5 0 [v33,v11,v16,v3,v7,v8]
def c168 := node 5 1 [v16,v3,v7,v8,v11,v12] [c169,c170,c171,c172,c173,c174,c175,c176,c177,c178,c179,c180,c181,c182,c183,c137,c184,c139,c185,c186,c187,c188]
def c189 := leaf 6 0 [v16,v3,v7,v8,v11,v12,v15]
def c190 := leaf 6 0 [v16,v3,v7,v8,v11,v12,v14]
def c191 := leaf 6 0 [v16,v3,v7,v8,v11,v12,v13]
def c192 := leaf 6 1 [v16,v3,v7,v8,v10,v11]
def c193 := leaf 6 0 [v16,v3,v7,v8,v10,v11,v15]
def c194 := leaf 6 0 [v16,v3,v7,v8,v10,v11,v14]
def c195 := leaf 6 0 [v16,v3,v7,v8,v10,v11,v13]
def c196 := leaf 6 0 [v16,v3,v7,v8,v10,v11,v12]
def c197 := leaf 6 0 [v16,v3,v7,v8,v9,v11,v12]
def c198 := leaf 6 0 [v16,v3,v7,v8,v9,v10,v11]
theorem b19 : excluded [v16,v3,v7] [v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ [c168,c189,c190,c191,c192,c193,c194,c195,c196,c197,c198]
theorem b13 : excluded [v16,v3] [v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b14 b19
def c200 := leaf 5 0 [v51,v16,v3,v8,v11,v12]
def c201 := leaf 5 0 [v52,v16,v3,v8,v11,v12]
def c202 := leaf 5 0 [v20,v16,v3,v6,v11,v12]
def c203 := leaf 5 0 [v23,v16,v3,v6,v8,v11]
def c204 := leaf 5 0 [v53,v3,v16,v8,v11,v12]
def c205 := leaf 5 0 [v54,v3,v16,v8,v11,v12]
def c206 := leaf 5 0 [v25,v3,v16,v6,v11,v12]
def c207 := leaf 5 0 [v28,v3,v16,v6,v8,v11]
def c208 := leaf 5 0 [v6,v8,v16,v3,v11,v12]
def c209 := leaf 5 0 [v8,v6,v16,v3,v11,v12]
def c210 := leaf 5 0 [v55,v11,v16,v3,v8,v12]
def c211 := leaf 5 0 [v56,v11,v16,v3,v8,v12]
def c212 := leaf 5 0 [v6,v12,v16,v3,v8,v11]
def c213 := leaf 5 0 [v12,v6,v16,v3,v8,v11]
def c214 := leaf 5 0 [v30,v11,v16,v3,v6,v12]
def c215 := leaf 5 0 [v8,v12,v16,v3,v6,v11]
def c216 := leaf 5 0 [v12,v8,v16,v3,v6,v11]
def c217 := leaf 5 0 [v33,v11,v16,v3,v6,v8]
def c199 := node 5 1 [v16,v3,v6,v8,v11,v12] [c200,c201,c202,c203,c204,c205,c206,c207,c208,c178,c209,c180,c210,c211,c212,c137,c213,c139,c214,c215,c216,c217]
def c218 := leaf 6 0 [v16,v3,v6,v8,v11,v12,v15]
def c219 := leaf 6 0 [v16,v3,v6,v8,v11,v12,v14]
def c220 := leaf 6 0 [v16,v3,v6,v8,v11,v12,v13]
def c221 := leaf 6 1 [v16,v3,v6,v8,v10,v11]
def c222 := leaf 6 0 [v16,v3,v6,v8,v10,v11,v15]
def c223 := leaf 6 0 [v16,v3,v6,v8,v10,v11,v14]
def c224 := leaf 6 0 [v16,v3,v6,v8,v10,v11,v13]
def c225 := leaf 6 0 [v16,v3,v6,v8,v10,v11,v12]
def c226 := leaf 6 0 [v16,v3,v6,v8,v9,v11,v12]
def c227 := leaf 6 0 [v16,v3,v6,v8,v9,v10,v11]
def c228 := leaf 6 1 [v16,v3,v6,v7,v11,v12]
def c229 := leaf 6 0 [v16,v3,v6,v7,v11,v12,v15]
def c230 := leaf 6 0 [v16,v3,v6,v7,v11,v12,v14]
def c231 := leaf 6 0 [v16,v3,v6,v7,v11,v12,v13]
def c232 := leaf 6 1 [v16,v3,v6,v7,v10,v11]
def c233 := leaf 6 0 [v16,v3,v6,v7,v10,v11,v15]
def c234 := leaf 6 0 [v16,v3,v6,v7,v10,v11,v14]
def c235 := leaf 6 0 [v16,v3,v6,v7,v10,v11,v13]
def c236 := leaf 6 0 [v16,v3,v6,v7,v10,v11,v12]
def c237 := leaf 6 0 [v16,v3,v6,v7,v9,v11,v12]
def c238 := leaf 6 0 [v16,v3,v6,v7,v9,v10,v11]
def c239 := leaf 6 0 [v16,v3,v6,v7,v8,v11,v12]
def c240 := leaf 6 0 [v16,v3,v6,v7,v8,v10,v11]
theorem b20 : excluded [v16,v3,v6] [v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ [c199,c218,c219,c220,c221,c222,c223,c224,c225,c226,c227,c228,c229,c230,c231,c232,c233,c234,c235,c236,c237,c238,c239,c240]
theorem b12 : excluded [v16,v3] [v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b13 b20
def c242 := leaf 5 0 [v17,v3,v5,v8,v11,v12]
def c243 := leaf 5 1 [v16,v3,v8,v11,v12]
def c244 := leaf 5 0 [v16,v16,v3,v8,v11,v12]
def c245 := leaf 5 0 [v16,v5,v3,v8,v11,v12]
def c246 := leaf 5 0 [v5,v16,v3,v8,v11,v12]
def c247 := leaf 5 1 [v20,v3,v5,v11,v12]
def c248 := leaf 5 0 [v20,v16,v3,v5,v11,v12]
def c249 := leaf 5 0 [v20,v8,v3,v5,v11,v12]
def c250 := leaf 5 0 [v22,v11,v3,v5,v8,v12]
def c251 := leaf 5 1 [v23,v3,v5,v8,v11]
def c252 := leaf 5 0 [v23,v16,v3,v5,v8,v11]
def c253 := leaf 5 0 [v23,v12,v3,v5,v8,v11]
def c254 := leaf 5 0 [v57,v3,v16,v8,v11,v12]
def c255 := leaf 5 0 [v18,v3,v16,v8,v11,v12]
def c256 := leaf 5 0 [v25,v3,v16,v5,v11,v12]
def c257 := leaf 5 0 [v28,v3,v16,v5,v8,v11]
def c258 := leaf 5 0 [v19,v8,v16,v3,v11,v12]
def c259 := leaf 5 1 [v58,v16,v3,v11,v12]
def c260 := leaf 5 0 [v58,v5,v16,v3,v11,v12]
def c261 := leaf 5 0 [v58,v8,v16,v3,v11,v12]
def c262 := leaf 5 0 [v59,v11,v16,v3,v8,v12]
def c263 := leaf 5 0 [v60,v11,v16,v3,v8,v12]
def c264 := leaf 5 0 [v19,v12,v16,v3,v8,v11]
def c265 := leaf 5 0 [v30,v11,v16,v3,v5,v12]
def c266 := leaf 5 0 [v8,v12,v16,v3,v5,v11]
def c267 := leaf 5 0 [v12,v8,v16,v3,v5,v11]
def c268 := leaf 5 0 [v33,v11,v16,v3,v5,v8]
def c241 := node 5 1 [v16,v3,v5,v8,v11,v12] [c242,c243,c244,c245,c246,c247,c248,c249,c250,c251,c252,c253,c254,c255,c256,c257,c258,c259,c260,c261,c262,c263,c264,c55,c265,c266,c267,c268]
def c269 := leaf 6 0 [v16,v3,v5,v8,v11,v12,v15]
def c270 := leaf 6 0 [v16,v3,v5,v8,v11,v12,v14]
def c271 := leaf 6 0 [v16,v3,v5,v8,v11,v12,v13]
def c273 := leaf 5 0 [v17,v3,v5,v8,v10,v11]
def c274 := leaf 5 1 [v16,v3,v8,v10,v11]
def c275 := leaf 5 0 [v16,v16,v3,v8,v10,v11]
def c276 := leaf 5 0 [v16,v5,v3,v8,v10,v11]
def c277 := leaf 5 0 [v5,v16,v3,v8,v10,v11]
def c278 := leaf 5 0 [v20,v8,v3,v5,v10,v11]
def c279 := leaf 5 1 [v39,v3,v5,v8,v11]
def c280 := leaf 5 0 [v39,v16,v3,v5,v8,v11]
def c281 := leaf 5 0 [v39,v10,v3,v5,v8,v11]
def c282 := leaf 5 0 [v22,v11,v3,v5,v8,v10]
def c283 := leaf 5 0 [v57,v3,v16,v8,v10,v11]
def c284 := leaf 5 0 [v18,v3,v16,v8,v10,v11]
def c285 := leaf 5 0 [v40,v3,v16,v5,v8,v11]
def c286 := leaf 5 0 [v19,v8,v16,v3,v10,v11]
def c287 := leaf 5 0 [v58,v8,v16,v3,v10,v11]
def c288 := leaf 5 0 [v38,v10,v16,v3,v8,v11]
def c289 := leaf 5 0 [v61,v10,v16,v3,v8,v11]
def c290 := leaf 5 0 [v59,v11,v16,v3,v8,v10]
def c291 := leaf 5 0 [v60,v11,v16,v3,v8,v10]
def c292 := leaf 5 1 [v42,v16,v3,v5,v8]
def c293 := leaf 5 0 [v42,v10,v16,v3,v5,v8]
def c294 := leaf 5 0 [v42,v11,v16,v3,v5,v8]
def c272 := node 5 1 [v16,v3,v5,v8,v10,v11] [c273,c274,c275,c276,c277,c278,c279,c280,c281,c282,c283,c284,c285,c286,c287,c288,c289,c290,c291,c267,c292,c293,c294]
def c295 := leaf 6 0 [v16,v3,v5,v8,v10,v11,v15]
def c296 := leaf 6 0 [v16,v3,v5,v8,v10,v11,v14]
def c297 := leaf 6 0 [v16,v3,v5,v8,v10,v11,v13]
def c298 := leaf 6 0 [v16,v3,v5,v8,v10,v11,v12]
def c299 := leaf 6 0 [v16,v3,v5,v8,v9,v11,v12]
def c300 := leaf 6 0 [v16,v3,v5,v8,v9,v10,v11]
def c301 := leaf 6 0 [v16,v3,v5,v7,v8,v11,v12]
def c302 := leaf 6 0 [v16,v3,v5,v7,v8,v10,v11]
def c303 := leaf 6 0 [v16,v3,v5,v6,v8,v11,v12]
def c304 := leaf 6 0 [v16,v3,v5,v6,v8,v10,v11]
def c305 := leaf 6 0 [v16,v3,v5,v6,v7,v11,v12]
def c306 := leaf 6 0 [v16,v3,v5,v6,v7,v10,v11]
theorem b21 : excluded [v16,v3,v5] [v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ [c241,c269,c270,c271,c272,c295,c296,c297,c298,c299,c300,c301,c302,c303,c304,c305,c306]
theorem b11 : excluded [v16,v3] [v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b12 b21
def c307 := leaf 6 1 [v16,v3,v4,v8,v11,v12]
def c308 := leaf 6 0 [v16,v3,v4,v8,v11,v12,v15]
def c309 := leaf 6 0 [v16,v3,v4,v8,v11,v12,v14]
def c310 := leaf 6 0 [v16,v3,v4,v8,v11,v12,v13]
def c311 := leaf 6 1 [v16,v3,v4,v8,v10,v11]
def c312 := leaf 6 0 [v16,v3,v4,v8,v10,v11,v15]
def c313 := leaf 6 0 [v16,v3,v4,v8,v10,v11,v14]
def c314 := leaf 6 0 [v16,v3,v4,v8,v10,v11,v13]
def c315 := leaf 6 0 [v16,v3,v4,v8,v10,v11,v12]
def c316 := leaf 6 0 [v16,v3,v4,v8,v9,v11,v12]
def c317 := leaf 6 0 [v16,v3,v4,v8,v9,v10,v11]
def c318 := leaf 6 0 [v16,v3,v4,v7,v8,v11,v12]
def c319 := leaf 6 0 [v16,v3,v4,v7,v8,v10,v11]
def c320 := leaf 6 0 [v16,v3,v4,v6,v8,v11,v12]
def c321 := leaf 6 0 [v16,v3,v4,v6,v8,v10,v11]
def c322 := leaf 6 0 [v16,v3,v4,v6,v7,v11,v12]
def c323 := leaf 6 0 [v16,v3,v4,v6,v7,v10,v11]
def c324 := leaf 6 0 [v16,v3,v4,v5,v8,v11,v12]
def c325 := leaf 6 0 [v16,v3,v4,v5,v8,v10,v11]
theorem b22 : excluded [v16,v3,v4] [v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ [c307,c308,c309,c310,c311,c312,c313,c314,c315,c316,c317,c318,c319,c320,c321,c322,c323,c324,c325]
theorem b10 : excluded [v16,v3] [v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b11 b22
theorem b8 : excluded [v16] [v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b9 b10
theorem b24 : excluded [v16,v2] [v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ []
def c327 := leaf 5 0 [v20,v16,v2,v3,v11,v12]
def c328 := leaf 5 0 [v23,v16,v2,v3,v8,v11]
def c329 := leaf 5 0 [v2,v3,v16,v8,v11,v12]
def c330 := leaf 5 0 [v3,v2,v16,v8,v11,v12]
def c331 := leaf 5 1 [v62,v16,v3,v11,v12]
def c332 := leaf 5 0 [v62,v2,v16,v3,v11,v12]
def c333 := leaf 5 0 [v62,v8,v16,v3,v11,v12]
def c334 := leaf 5 0 [v26,v11,v16,v3,v8,v12]
def c335 := leaf 5 0 [v63,v11,v16,v3,v8,v12]
def c336 := leaf 5 0 [v38,v12,v16,v3,v8,v11]
def c337 := leaf 5 0 [v64,v12,v16,v3,v8,v11]
def c338 := leaf 5 0 [v25,v3,v16,v2,v11,v12]
def c339 := leaf 5 0 [v28,v3,v16,v2,v8,v11]
def c340 := leaf 5 0 [v30,v11,v16,v2,v3,v12]
def c341 := leaf 5 0 [v8,v12,v16,v2,v3,v11]
def c342 := leaf 5 0 [v12,v8,v16,v2,v3,v11]
def c343 := leaf 5 0 [v33,v11,v16,v2,v3,v8]
def c326 := node 5 1 [v16,v2,v3,v8,v11,v12] [c116,c246,c327,c328,c329,c36,c330,c37,c125,c331,c332,c333,c334,c335,c336,c337,c338,c339,c340,c341,c342,c343]
def c344 := leaf 6 0 [v16,v2,v3,v8,v11,v12,v15]
def c345 := leaf 6 0 [v16,v2,v3,v8,v11,v12,v14]
def c346 := leaf 6 0 [v16,v2,v3,v8,v11,v12,v13]
def c347 := leaf 6 1 [v16,v2,v3,v8,v10,v11]
def c348 := leaf 6 0 [v16,v2,v3,v8,v10,v11,v15]
def c349 := leaf 6 0 [v16,v2,v3,v8,v10,v11,v14]
def c350 := leaf 6 0 [v16,v2,v3,v8,v10,v11,v13]
def c351 := leaf 6 0 [v16,v2,v3,v8,v10,v11,v12]
def c352 := leaf 6 0 [v16,v2,v3,v8,v9,v11,v12]
def c353 := leaf 6 0 [v16,v2,v3,v8,v9,v10,v11]
def c354 := leaf 6 0 [v16,v2,v3,v7,v8,v11,v12]
def c355 := leaf 6 0 [v16,v2,v3,v7,v8,v10,v11]
def c356 := leaf 6 0 [v16,v2,v3,v6,v8,v11,v12]
def c357 := leaf 6 0 [v16,v2,v3,v6,v8,v10,v11]
def c358 := leaf 6 0 [v16,v2,v3,v6,v7,v11,v12]
def c359 := leaf 6 0 [v16,v2,v3,v6,v7,v10,v11]
def c360 := leaf 6 0 [v16,v2,v3,v5,v8,v11,v12]
def c361 := leaf 6 0 [v16,v2,v3,v5,v8,v10,v11]
theorem b26 : excluded [v16,v2,v3] [v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ [c326,c344,c345,c346,c347,c348,c349,c350,c351,c352,c353,c354,c355,c356,c357,c358,c359,c360,c361]
def c362 := leaf 6 0 [v16,v2,v3,v4,v8,v11,v12]
def c363 := leaf 6 0 [v16,v2,v3,v4,v8,v10,v11]
theorem b27 : excluded [v16,v2,v3,v4] [v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ [c362,c363]
theorem b25 : excluded [v16,v2,v3] [v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b26 b27
theorem b23 : excluded [v16,v2] [v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b24 b25
theorem b7 : excluded [v16] [v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b8 b23
theorem b30 : excluded [v16,v1] [v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ []
def c365 := leaf 5 0 [v65,v16,v3,v8,v11,v12]
def c366 := leaf 5 0 [v66,v16,v3,v8,v11,v12]
def c367 := leaf 5 0 [v20,v16,v1,v3,v11,v12]
def c368 := leaf 5 0 [v23,v16,v1,v3,v8,v11]
def c369 := leaf 5 0 [v1,v3,v16,v8,v11,v12]
def c370 := leaf 5 0 [v3,v1,v16,v8,v11,v12]
def c371 := leaf 5 0 [v67,v8,v16,v3,v11,v12]
def c372 := leaf 5 1 [v68,v16,v3,v11,v12]
def c373 := leaf 5 0 [v68,v1,v16,v3,v11,v12]
def c374 := leaf 5 0 [v68,v8,v16,v3,v11,v12]
def c375 := leaf 5 0 [v69,v11,v16,v3,v8,v12]
def c376 := leaf 5 0 [v70,v11,v16,v3,v8,v12]
def c377 := leaf 5 1 [v71,v16,v3,v8,v11]
def c378 := leaf 5 0 [v71,v1,v16,v3,v8,v11]
def c379 := leaf 5 0 [v71,v12,v16,v3,v8,v11]
def c380 := leaf 5 0 [v72,v12,v16,v3,v8,v11]
def c381 := leaf 5 0 [v25,v3,v16,v1,v11,v12]
def c382 := leaf 5 0 [v28,v3,v16,v1,v8,v11]
def c383 := leaf 5 0 [v30,v11,v16,v1,v3,v12]
def c384 := leaf 5 0 [v8,v12,v16,v1,v3,v11]
def c385 := leaf 5 0 [v12,v8,v16,v1,v3,v11]
def c386 := leaf 5 0 [v33,v11,v16,v1,v3,v8]
def c364 := node 5 1 [v16,v1,v3,v8,v11,v12] [c365,c366,c367,c368,c369,c36,c370,c37,c371,c372,c373,c374,c375,c376,c377,c378,c379,c380,c381,c382,c383,c384,c385,c386]
def c387 := leaf 6 0 [v16,v1,v3,v8,v11,v12,v15]
def c388 := leaf 6 0 [v16,v1,v3,v8,v11,v12,v14]
def c389 := leaf 6 0 [v16,v1,v3,v8,v11,v12,v13]
def c391 := leaf 5 0 [v65,v16,v3,v8,v10,v11]
def c392 := leaf 5 0 [v66,v16,v3,v8,v10,v11]
def c393 := leaf 5 0 [v39,v16,v1,v3,v8,v11]
def c394 := leaf 5 0 [v1,v3,v16,v8,v10,v11]
def c395 := leaf 5 0 [v3,v1,v16,v8,v10,v11]
def c396 := leaf 5 0 [v67,v8,v16,v3,v10,v11]
def c397 := leaf 5 0 [v68,v8,v16,v3,v10,v11]
def c398 := leaf 5 1 [v40,v16,v3,v8,v11]
def c399 := leaf 5 0 [v40,v1,v16,v3,v8,v11]
def c400 := leaf 5 0 [v40,v10,v16,v3,v8,v11]
def c401 := leaf 5 0 [v73,v10,v16,v3,v8,v11]
def c402 := leaf 5 0 [v69,v11,v16,v3,v8,v10]
def c403 := leaf 5 0 [v70,v11,v16,v3,v8,v10]
def c404 := leaf 5 0 [v40,v3,v16,v1,v8,v11]
def c405 := leaf 5 1 [v42,v16,v1,v3,v8]
def c406 := leaf 5 0 [v42,v10,v16,v1,v3,v8]
def c407 := leaf 5 0 [v42,v11,v16,v1,v3,v8]
def c390 := node 5 1 [v16,v1,v3,v8,v10,v11] [c391,c392,c393,c394,c92,c395,c93,c396,c397,c398,c399,c400,c401,c402,c403,c404,c385,c405,c406,c407]
def c408 := leaf 6 0 [v16,v1,v3,v8,v10,v11,v15]
def c409 := leaf 6 0 [v16,v1,v3,v8,v10,v11,v14]
def c410 := leaf 6 0 [v16,v1,v3,v8,v10,v11,v13]
def c411 := leaf 6 0 [v16,v1,v3,v8,v10,v11,v12]
def c412 := leaf 6 0 [v16,v1,v3,v8,v9,v11,v12]
def c413 := leaf 6 0 [v16,v1,v3,v8,v9,v10,v11]
def c414 := leaf 6 0 [v16,v1,v3,v7,v8,v11,v12]
def c415 := leaf 6 0 [v16,v1,v3,v7,v8,v10,v11]
def c416 := leaf 6 0 [v16,v1,v3,v6,v8,v11,v12]
def c417 := leaf 6 0 [v16,v1,v3,v6,v8,v10,v11]
def c418 := leaf 6 0 [v16,v1,v3,v6,v7,v11,v12]
def c419 := leaf 6 0 [v16,v1,v3,v6,v7,v10,v11]
def c420 := leaf 6 0 [v16,v1,v3,v5,v8,v11,v12]
def c421 := leaf 6 0 [v16,v1,v3,v5,v8,v10,v11]
theorem b32 : excluded [v16,v1,v3] [v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ [c364,c387,c388,c389,c390,c408,c409,c410,c411,c412,c413,c414,c415,c416,c417,c418,c419,c420,c421]
def c422 := leaf 6 0 [v16,v1,v3,v4,v8,v11,v12]
def c423 := leaf 6 0 [v16,v1,v3,v4,v8,v10,v11]
theorem b33 : excluded [v16,v1,v3,v4] [v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ [c422,c423]
theorem b31 : excluded [v16,v1,v3] [v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b32 b33
theorem b29 : excluded [v16,v1] [v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b30 b31
theorem b35 : excluded [v16,v1,v2] [v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ []
def c424 := leaf 6 0 [v16,v1,v2,v3,v8,v11,v12]
def c425 := leaf 6 0 [v16,v1,v2,v3,v8,v10,v11]
theorem b37 : excluded [v16,v1,v2,v3] [v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ [c424,c425]
theorem b38 : excluded [v16,v1,v2,v3,v4] [v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ []
theorem b36 : excluded [v16,v1,v2,v3] [v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b37 b38
theorem b34 : excluded [v16,v1,v2] [v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b35 b36
theorem b28 : excluded [v16,v1] [v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b29 b34
theorem b6 : excluded [v16] [v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b7 b28
theorem b42 : excluded [v16,v0] [v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ []
def c427 := leaf 5 0 [v74,v16,v3,v8,v11,v12]
def c428 := leaf 5 0 [v75,v16,v3,v8,v11,v12]
def c429 := leaf 5 0 [v20,v16,v0,v3,v11,v12]
def c430 := leaf 5 0 [v23,v16,v0,v3,v8,v11]
def c431 := leaf 5 0 [v0,v3,v16,v8,v11,v12]
def c432 := leaf 5 0 [v3,v0,v16,v8,v11,v12]
def c433 := leaf 5 0 [v76,v8,v16,v3,v11,v12]
def c434 := leaf 5 1 [v77,v16,v3,v11,v12]
def c435 := leaf 5 0 [v77,v0,v16,v3,v11,v12]
def c436 := leaf 5 0 [v77,v8,v16,v3,v11,v12]
def c437 := leaf 5 0 [v78,v11,v16,v3,v8,v12]
def c438 := leaf 5 0 [v79,v11,v16,v3,v8,v12]
def c439 := leaf 5 1 [v80,v16,v3,v8,v11]
def c440 := leaf 5 0 [v80,v0,v16,v3,v8,v11]
def c441 := leaf 5 0 [v80,v12,v16,v3,v8,v11]
def c442 := leaf 5 0 [v81,v12,v16,v3,v8,v11]
def c443 := leaf 5 0 [v25,v3,v16,v0,v11,v12]
def c444 := leaf 5 0 [v28,v3,v16,v0,v8,v11]
def c445 := leaf 5 0 [v30,v11,v16,v0,v3,v12]
def c446 := leaf 5 0 [v8,v12,v16,v0,v3,v11]
def c447 := leaf 5 0 [v12,v8,v16,v0,v3,v11]
def c448 := leaf 5 0 [v33,v11,v16,v0,v3,v8]
def c426 := node 5 1 [v16,v0,v3,v8,v11,v12] [c427,c428,c429,c430,c431,c36,c432,c37,c433,c434,c435,c436,c437,c438,c439,c440,c441,c442,c443,c444,c445,c446,c447,c448]
def c449 := leaf 6 0 [v16,v0,v3,v8,v11,v12,v15]
def c450 := leaf 6 0 [v16,v0,v3,v8,v11,v12,v14]
def c451 := leaf 6 0 [v16,v0,v3,v8,v11,v12,v13]
def c453 := leaf 5 0 [v74,v16,v3,v8,v10,v11]
def c454 := leaf 5 0 [v75,v16,v3,v8,v10,v11]
def c455 := leaf 5 0 [v39,v16,v0,v3,v8,v11]
def c456 := leaf 5 0 [v0,v3,v16,v8,v10,v11]
def c457 := leaf 5 0 [v3,v0,v16,v8,v10,v11]
def c458 := leaf 5 0 [v76,v8,v16,v3,v10,v11]
def c459 := leaf 5 0 [v77,v8,v16,v3,v10,v11]
def c460 := leaf 5 0 [v40,v0,v16,v3,v8,v11]
def c461 := leaf 5 0 [v82,v10,v16,v3,v8,v11]
def c462 := leaf 5 0 [v78,v11,v16,v3,v8,v10]
def c463 := leaf 5 0 [v79,v11,v16,v3,v8,v10]
def c464 := leaf 5 0 [v40,v3,v16,v0,v8,v11]
def c465 := leaf 5 1 [v42,v16,v0,v3,v8]
def c466 := leaf 5 0 [v42,v10,v16,v0,v3,v8]
def c467 := leaf 5 0 [v42,v11,v16,v0,v3,v8]
def c452 := node 5 1 [v16,v0,v3,v8,v10,v11] [c453,c454,c455,c456,c92,c457,c93,c458,c459,c398,c460,c400,c461,c462,c463,c464,c447,c465,c466,c467]
def c468 := leaf 6 0 [v16,v0,v3,v8,v10,v11,v15]
def c469 := leaf 6 0 [v16,v0,v3,v8,v10,v11,v14]
def c470 := leaf 6 0 [v16,v0,v3,v8,v10,v11,v13]
def c471 := leaf 6 0 [v16,v0,v3,v8,v10,v11,v12]
def c472 := leaf 6 0 [v16,v0,v3,v8,v9,v11,v12]
def c473 := leaf 6 0 [v16,v0,v3,v8,v9,v10,v11]
def c474 := leaf 6 0 [v16,v0,v3,v7,v8,v11,v12]
def c475 := leaf 6 0 [v16,v0,v3,v7,v8,v10,v11]
def c476 := leaf 6 0 [v16,v0,v3,v6,v8,v11,v12]
def c477 := leaf 6 0 [v16,v0,v3,v6,v8,v10,v11]
def c478 := leaf 6 0 [v16,v0,v3,v6,v7,v11,v12]
def c479 := leaf 6 0 [v16,v0,v3,v6,v7,v10,v11]
def c480 := leaf 6 0 [v16,v0,v3,v5,v8,v11,v12]
def c481 := leaf 6 0 [v16,v0,v3,v5,v8,v10,v11]
theorem b44 : excluded [v16,v0,v3] [v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ [c426,c449,c450,c451,c452,c468,c469,c470,c471,c472,c473,c474,c475,c476,c477,c478,c479,c480,c481]
def c482 := leaf 6 0 [v16,v0,v3,v4,v8,v11,v12]
def c483 := leaf 6 0 [v16,v0,v3,v4,v8,v10,v11]
theorem b45 : excluded [v16,v0,v3,v4] [v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ [c482,c483]
theorem b43 : excluded [v16,v0,v3] [v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b44 b45
theorem b41 : excluded [v16,v0] [v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b42 b43
theorem b47 : excluded [v16,v0,v2] [v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ []
def c484 := leaf 6 0 [v16,v0,v2,v3,v8,v11,v12]
def c485 := leaf 6 0 [v16,v0,v2,v3,v8,v10,v11]
theorem b49 : excluded [v16,v0,v2,v3] [v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ [c484,c485]
theorem b50 : excluded [v16,v0,v2,v3,v4] [v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ []
theorem b48 : excluded [v16,v0,v2,v3] [v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b49 b50
theorem b46 : excluded [v16,v0,v2] [v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b47 b48
theorem b40 : excluded [v16,v0] [v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b41 b46
def c486 := leaf 6 2 [v16,v0,v1,v8,v11]
def c487 := leaf 6 1 [v16,v0,v1,v8,v11,v15]
def c488 := leaf 6 1 [v16,v0,v1,v8,v11,v14]
def c489 := leaf 6 0 [v16,v0,v1,v8,v11,v14,v15]
def c490 := leaf 6 1 [v16,v0,v1,v8,v11,v13]
def c491 := leaf 6 0 [v16,v0,v1,v8,v11,v13,v15]
def c492 := leaf 6 0 [v16,v0,v1,v8,v11,v13,v14]
def c493 := leaf 6 1 [v16,v0,v1,v8,v11,v12]
def c494 := leaf 6 0 [v16,v0,v1,v8,v11,v12,v15]
def c495 := leaf 6 0 [v16,v0,v1,v8,v11,v12,v14]
def c496 := leaf 6 0 [v16,v0,v1,v8,v11,v12,v13]
def c497 := leaf 6 1 [v16,v0,v1,v8,v10,v11]
def c498 := leaf 6 0 [v16,v0,v1,v8,v10,v11,v15]
def c499 := leaf 6 0 [v16,v0,v1,v8,v10,v11,v14]
def c500 := leaf 6 0 [v16,v0,v1,v8,v10,v11,v13]
def c501 := leaf 6 0 [v16,v0,v1,v8,v10,v11,v12]
def c502 := leaf 6 1 [v16,v0,v1,v8,v9,v11]
def c503 := leaf 6 0 [v16,v0,v1,v8,v9,v11,v15]
def c504 := leaf 6 0 [v16,v0,v1,v8,v9,v11,v14]
def c505 := leaf 6 0 [v16,v0,v1,v8,v9,v11,v13]
def c506 := leaf 6 0 [v16,v0,v1,v8,v9,v11,v12]
def c507 := leaf 6 0 [v16,v0,v1,v8,v9,v10,v11]
theorem b57 : excluded [v16,v0,v1] [v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ [c486,c487,c488,c489,c490,c491,c492,c493,c494,c495,c496,c497,c498,c499,c500,c501,c502,c503,c504,c505,c506,c507]
def c508 := leaf 6 1 [v16,v0,v1,v7,v8,v11]
def c509 := leaf 6 0 [v16,v0,v1,v7,v8,v11,v15]
def c510 := leaf 6 0 [v16,v0,v1,v7,v8,v11,v14]
def c511 := leaf 6 0 [v16,v0,v1,v7,v8,v11,v13]
def c512 := leaf 6 0 [v16,v0,v1,v7,v8,v11,v12]
def c513 := leaf 6 0 [v16,v0,v1,v7,v8,v10,v11]
def c514 := leaf 6 0 [v16,v0,v1,v7,v8,v9,v11]
theorem b58 : excluded [v16,v0,v1,v7] [v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ [c508,c509,c510,c511,c512,c513,c514]
theorem b56 : excluded [v16,v0,v1] [v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b57 b58
def c515 := leaf 6 1 [v16,v0,v1,v6,v8,v11]
def c516 := leaf 6 0 [v16,v0,v1,v6,v8,v11,v15]
def c517 := leaf 6 0 [v16,v0,v1,v6,v8,v11,v14]
def c518 := leaf 6 0 [v16,v0,v1,v6,v8,v11,v13]
def c519 := leaf 6 0 [v16,v0,v1,v6,v8,v11,v12]
def c520 := leaf 6 0 [v16,v0,v1,v6,v8,v10,v11]
def c521 := leaf 6 0 [v16,v0,v1,v6,v8,v9,v11]
def c522 := leaf 6 1 [v16,v0,v1,v6,v7,v11]
def c523 := leaf 6 0 [v16,v0,v1,v6,v7,v11,v15]
def c524 := leaf 6 0 [v16,v0,v1,v6,v7,v11,v14]
def c525 := leaf 6 0 [v16,v0,v1,v6,v7,v11,v13]
def c526 := leaf 6 0 [v16,v0,v1,v6,v7,v11,v12]
def c527 := leaf 6 0 [v16,v0,v1,v6,v7,v10,v11]
def c528 := leaf 6 0 [v16,v0,v1,v6,v7,v9,v11]
def c529 := leaf 6 0 [v16,v0,v1,v6,v7,v8,v11]
theorem b59 : excluded [v16,v0,v1,v6] [v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ [c515,c516,c517,c518,c519,c520,c521,c522,c523,c524,c525,c526,c527,c528,c529]
theorem b55 : excluded [v16,v0,v1] [v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b56 b59
def c530 := leaf 6 1 [v16,v0,v1,v5,v8,v11]
def c531 := leaf 6 0 [v16,v0,v1,v5,v8,v11,v15]
def c532 := leaf 6 0 [v16,v0,v1,v5,v8,v11,v14]
def c533 := leaf 6 0 [v16,v0,v1,v5,v8,v11,v13]
def c534 := leaf 6 0 [v16,v0,v1,v5,v8,v11,v12]
def c535 := leaf 6 0 [v16,v0,v1,v5,v8,v10,v11]
def c536 := leaf 6 0 [v16,v0,v1,v5,v8,v9,v11]
def c537 := leaf 6 0 [v16,v0,v1,v5,v7,v8,v11]
def c538 := leaf 6 0 [v16,v0,v1,v5,v6,v8,v11]
def c539 := leaf 6 0 [v16,v0,v1,v5,v6,v7,v11]
theorem b60 : excluded [v16,v0,v1,v5] [v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ [c530,c531,c532,c533,c534,c535,c536,c537,c538,c539]
theorem b54 : excluded [v16,v0,v1] [v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b55 b60
def c540 := leaf 6 1 [v16,v0,v1,v4,v8,v11]
def c541 := leaf 6 0 [v16,v0,v1,v4,v8,v11,v15]
def c542 := leaf 6 0 [v16,v0,v1,v4,v8,v11,v14]
def c543 := leaf 6 0 [v16,v0,v1,v4,v8,v11,v13]
def c544 := leaf 6 0 [v16,v0,v1,v4,v8,v11,v12]
def c545 := leaf 6 0 [v16,v0,v1,v4,v8,v10,v11]
def c546 := leaf 6 0 [v16,v0,v1,v4,v8,v9,v11]
def c547 := leaf 6 0 [v16,v0,v1,v4,v7,v8,v11]
def c548 := leaf 6 0 [v16,v0,v1,v4,v6,v8,v11]
def c549 := leaf 6 0 [v16,v0,v1,v4,v6,v7,v11]
def c550 := leaf 6 0 [v16,v0,v1,v4,v5,v8,v11]
theorem b61 : excluded [v16,v0,v1,v4] [v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ [c540,c541,c542,c543,c544,c545,c546,c547,c548,c549,c550]
theorem b53 : excluded [v16,v0,v1] [v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b54 b61
def c552 := leaf 5 0 [v75,v16,v1,v3,v8,v11]
def c553 := leaf 5 0 [v66,v16,v0,v3,v8,v11]
def c554 := leaf 5 0 [v17,v16,v0,v1,v8,v11]
def c555 := leaf 5 0 [v18,v16,v0,v1,v8,v11]
def c556 := leaf 5 1 [v0,v16,v1,v8,v11]
def c557 := leaf 5 0 [v0,v0,v16,v1,v8,v11]
def c558 := leaf 5 0 [v0,v3,v16,v1,v8,v11]
def c559 := leaf 5 0 [v3,v0,v16,v1,v8,v11]
def c560 := leaf 5 0 [v77,v8,v16,v1,v3,v11]
def c561 := leaf 5 0 [v79,v11,v16,v1,v3,v8]
def c562 := leaf 5 1 [v1,v16,v0,v8,v11]
def c563 := leaf 5 0 [v1,v1,v16,v0,v8,v11]
def c564 := leaf 5 0 [v1,v3,v16,v0,v8,v11]
def c565 := leaf 5 0 [v3,v1,v16,v0,v8,v11]
def c566 := leaf 5 0 [v68,v8,v16,v0,v3,v11]
def c567 := leaf 5 0 [v70,v11,v16,v0,v3,v8]
def c568 := leaf 5 0 [v24,v8,v16,v0,v1,v11]
def c569 := leaf 5 0 [v25,v8,v16,v0,v1,v11]
def c570 := leaf 5 0 [v26,v11,v16,v0,v1,v8]
def c571 := leaf 5 0 [v27,v11,v16,v0,v1,v8]
def c551 := node 5 1 [v16,v0,v1,v3,v8,v11] [c552,c553,c554,c555,c398,c460,c399,c556,c557,c558,c559,c560,c561,c562,c563,c564,c565,c566,c567,c568,c569,c570,c571]
def c572 := leaf 6 0 [v16,v0,v1,v3,v8,v11,v15]
def c573 := leaf 6 0 [v16,v0,v1,v3,v8,v11,v14]
def c574 := leaf 6 0 [v16,v0,v1,v3,v8,v11,v13]
def c575 := leaf 6 0 [v16,v0,v1,v3,v8,v11,v12]
def c576 := leaf 6 0 [v16,v0,v1,v3,v8,v10,v11]
def c577 := leaf 6 0 [v16,v0,v1,v3,v8,v9,v11]
def c578 := leaf 6 0 [v16,v0,v1,v3,v7,v8,v11]
def c579 := leaf 6 0 [v16,v0,v1,v3,v6,v8,v11]
def c580 := leaf 6 0 [v16,v0,v1,v3,v6,v7,v11]
def c581 := leaf 6 0 [v16,v0,v1,v3,v5,v8,v11]
theorem b63 : excluded [v16,v0,v1,v3] [v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ [c551,c572,c573,c574,c575,c576,c577,c578,c579,c580,c581]
def c582 := leaf 6 0 [v16,v0,v1,v3,v4,v8,v11]
theorem b64 : excluded [v16,v0,v1,v3,v4] [v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ [c582]
theorem b62 : excluded [v16,v0,v1,v3] [v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b63 b64
theorem b52 : excluded [v16,v0,v1] [v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b53 b62
def c583 := leaf 6 1 [v16,v0,v1,v2,v8,v11]
def c584 := leaf 6 0 [v16,v0,v1,v2,v8,v11,v15]
def c585 := leaf 6 0 [v16,v0,v1,v2,v8,v11,v14]
def c586 := leaf 6 0 [v16,v0,v1,v2,v8,v11,v13]
def c587 := leaf 6 0 [v16,v0,v1,v2,v8,v11,v12]
def c588 := leaf 6 0 [v16,v0,v1,v2,v8,v10,v11]
def c589 := leaf 6 0 [v16,v0,v1,v2,v8,v9,v11]
def c590 := leaf 6 0 [v16,v0,v1,v2,v7,v8,v11]
def c591 := leaf 6 0 [v16,v0,v1,v2,v6,v8,v11]
def c592 := leaf 6 0 [v16,v0,v1,v2,v6,v7,v11]
def c593 := leaf 6 0 [v16,v0,v1,v2,v5,v8,v11]
theorem b67 : excluded [v16,v0,v1,v2] [v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ [c583,c584,c585,c586,c587,c588,c589,c590,c591,c592,c593]
def c594 := leaf 6 0 [v16,v0,v1,v2,v4,v8,v11]
theorem b68 : excluded [v16,v0,v1,v2,v4] [v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ [c594]
theorem b66 : excluded [v16,v0,v1,v2] [v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b67 b68
def c595 := leaf 6 0 [v16,v0,v1,v2,v3,v8,v11]
theorem b70 : excluded [v16,v0,v1,v2,v3] [v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ [c595]
theorem b71 : excluded [v16,v0,v1,v2,v3,v4] [v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ []
theorem b69 : excluded [v16,v0,v1,v2,v3] [v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b70 b71
theorem b65 : excluded [v16,v0,v1,v2] [v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b66 b69
theorem b51 : excluded [v16,v0,v1] [v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b52 b65
theorem b39 : excluded [v16,v0] [v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b40 b51
theorem b5 : excluded [v16] [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b6 b39
theorem b3 : excluded [] [v16,v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b4 b5
theorem b77 : excluded [v83] [v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ []
def c596 := leaf 6 1 [v83,v3,v6,v7,v11,v12]
def c597 := leaf 6 0 [v83,v3,v6,v7,v11,v12,v15]
def c598 := leaf 6 0 [v83,v3,v6,v7,v11,v12,v14]
def c599 := leaf 6 0 [v83,v3,v6,v7,v11,v12,v13]
def c600 := leaf 6 1 [v83,v3,v6,v7,v10,v11]
def c601 := leaf 6 0 [v83,v3,v6,v7,v10,v11,v15]
def c602 := leaf 6 0 [v83,v3,v6,v7,v10,v11,v14]
def c603 := leaf 6 0 [v83,v3,v6,v7,v10,v11,v13]
def c604 := leaf 6 0 [v83,v3,v6,v7,v10,v11,v12]
def c605 := leaf 6 0 [v83,v3,v6,v7,v9,v11,v12]
def c606 := leaf 6 0 [v83,v3,v6,v7,v9,v10,v11]
def c607 := leaf 6 0 [v83,v3,v6,v7,v8,v11,v12]
def c608 := leaf 6 0 [v83,v3,v6,v7,v8,v10,v11]
theorem b80 : excluded [v83,v3] [v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ [c596,c597,c598,c599,c600,c601,c602,c603,c604,c605,c606,c607,c608]
def c610 := leaf 5 0 [v83,v5,v3,v8,v11,v12]
def c611 := leaf 5 0 [v5,v83,v3,v8,v11,v12]
def c612 := leaf 5 0 [v20,v83,v3,v5,v11,v12]
def c613 := leaf 5 0 [v84,v11,v3,v5,v8,v12]
def c614 := leaf 5 0 [v23,v83,v3,v5,v8,v11]
def c615 := leaf 5 0 [v18,v3,v83,v8,v11,v12]
def c616 := leaf 5 0 [v25,v3,v83,v5,v11,v12]
def c617 := leaf 5 0 [v28,v3,v83,v5,v8,v11]
def c618 := leaf 5 0 [v19,v8,v83,v3,v11,v12]
def c619 := leaf 5 0 [v58,v5,v83,v3,v11,v12]
def c620 := leaf 5 0 [v60,v11,v83,v3,v8,v12]
def c621 := leaf 5 0 [v19,v12,v83,v3,v8,v11]
def c622 := leaf 5 0 [v30,v11,v83,v3,v5,v12]
def c623 := leaf 5 0 [v8,v12,v83,v3,v5,v11]
def c624 := leaf 5 0 [v12,v8,v83,v3,v5,v11]
def c625 := leaf 5 0 [v33,v11,v83,v3,v5,v8]
def c609 := node 5 1 [v83,v3,v5,v8,v11,v12] [c242,c610,c611,c247,c612,c249,c613,c251,c614,c253,c615,c616,c617,c618,c619,c620,c621,c622,c623,c624,c625]
def c626 := leaf 6 0 [v83,v3,v5,v8,v11,v12,v15]
def c627 := leaf 6 0 [v83,v3,v5,v8,v11,v12,v14]
def c628 := leaf 6 0 [v83,v3,v5,v8,v11,v12,v13]
def c629 := leaf 6 1 [v83,v3,v5,v8,v10,v11]
def c630 := leaf 6 0 [v83,v3,v5,v8,v10,v11,v15]
def c631 := leaf 6 0 [v83,v3,v5,v8,v10,v11,v14]
def c632 := leaf 6 0 [v83,v3,v5,v8,v10,v11,v13]
def c633 := leaf 6 0 [v83,v3,v5,v8,v10,v11,v12]
def c634 := leaf 6 0 [v83,v3,v5,v8,v9,v11,v12]
def c635 := leaf 6 0 [v83,v3,v5,v8,v9,v10,v11]
def c636 := leaf 6 0 [v83,v3,v5,v7,v8,v11,v12]
def c637 := leaf 6 0 [v83,v3,v5,v7,v8,v10,v11]
def c638 := leaf 6 0 [v83,v3,v5,v6,v8,v11,v12]
def c639 := leaf 6 0 [v83,v3,v5,v6,v8,v10,v11]
def c640 := leaf 6 0 [v83,v3,v5,v6,v7,v11,v12]
def c641 := leaf 6 0 [v83,v3,v5,v6,v7,v10,v11]
theorem b81 : excluded [v83,v3,v5] [v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ [c609,c626,c627,c628,c629,c630,c631,c632,c633,c634,c635,c636,c637,c638,c639,c640,c641]
theorem b79 : excluded [v83,v3] [v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b80 b81
def c642 := leaf 6 0 [v83,v3,v4,v6,v7,v11,v12]
def c643 := leaf 6 0 [v83,v3,v4,v6,v7,v10,v11]
def c644 := leaf 6 0 [v83,v3,v4,v5,v8,v11,v12]
def c645 := leaf 6 0 [v83,v3,v4,v5,v8,v10,v11]
theorem b82 : excluded [v83,v3,v4] [v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ [c642,c643,c644,c645]
theorem b78 : excluded [v83,v3] [v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b79 b82
theorem b76 : excluded [v83] [v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b77 b78
theorem b84 : excluded [v83,v2] [v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ []
def c646 := leaf 6 0 [v83,v2,v3,v6,v7,v11,v12]
def c647 := leaf 6 0 [v83,v2,v3,v6,v7,v10,v11]
def c648 := leaf 6 0 [v83,v2,v3,v5,v8,v11,v12]
def c649 := leaf 6 0 [v83,v2,v3,v5,v8,v10,v11]
theorem b86 : excluded [v83,v2,v3] [v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ [c646,c647,c648,c649]
theorem b87 : excluded [v83,v2,v3,v4] [v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ []
theorem b85 : excluded [v83,v2,v3] [v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b86 b87
theorem b83 : excluded [v83,v2] [v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b84 b85
theorem b75 : excluded [v83] [v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b76 b83
theorem b90 : excluded [v83,v1] [v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ []
def c650 := leaf 6 0 [v83,v1,v3,v6,v7,v11,v12]
def c651 := leaf 6 0 [v83,v1,v3,v6,v7,v10,v11]
def c652 := leaf 6 0 [v83,v1,v3,v5,v8,v11,v12]
def c653 := leaf 6 0 [v83,v1,v3,v5,v8,v10,v11]
theorem b92 : excluded [v83,v1,v3] [v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ [c650,c651,c652,c653]
theorem b93 : excluded [v83,v1,v3,v4] [v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ []
theorem b91 : excluded [v83,v1,v3] [v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b92 b93
theorem b89 : excluded [v83,v1] [v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b90 b91
theorem b94 : excluded [v83,v1,v2] [v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ []
theorem b88 : excluded [v83,v1] [v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b89 b94
theorem b74 : excluded [v83] [v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b75 b88
theorem b98 : excluded [v83,v0] [v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ []
def c654 := leaf 6 0 [v83,v0,v3,v6,v7,v11,v12]
def c655 := leaf 6 0 [v83,v0,v3,v6,v7,v10,v11]
def c656 := leaf 6 0 [v83,v0,v3,v5,v8,v11,v12]
def c657 := leaf 6 0 [v83,v0,v3,v5,v8,v10,v11]
theorem b100 : excluded [v83,v0,v3] [v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ [c654,c655,c656,c657]
theorem b101 : excluded [v83,v0,v3,v4] [v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ []
theorem b99 : excluded [v83,v0,v3] [v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b100 b101
theorem b97 : excluded [v83,v0] [v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b98 b99
theorem b102 : excluded [v83,v0,v2] [v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ []
theorem b96 : excluded [v83,v0] [v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b97 b102
def c658 := leaf 6 1 [v83,v0,v1,v6,v7,v11]
def c659 := leaf 6 0 [v83,v0,v1,v6,v7,v11,v15]
def c660 := leaf 6 0 [v83,v0,v1,v6,v7,v11,v14]
def c661 := leaf 6 0 [v83,v0,v1,v6,v7,v11,v13]
def c662 := leaf 6 0 [v83,v0,v1,v6,v7,v11,v12]
def c663 := leaf 6 0 [v83,v0,v1,v6,v7,v10,v11]
def c664 := leaf 6 0 [v83,v0,v1,v6,v7,v9,v11]
def c665 := leaf 6 0 [v83,v0,v1,v6,v7,v8,v11]
def c666 := leaf 6 1 [v83,v0,v1,v5,v8,v11]
def c667 := leaf 6 0 [v83,v0,v1,v5,v8,v11,v15]
def c668 := leaf 6 0 [v83,v0,v1,v5,v8,v11,v14]
def c669 := leaf 6 0 [v83,v0,v1,v5,v8,v11,v13]
def c670 := leaf 6 0 [v83,v0,v1,v5,v8,v11,v12]
def c671 := leaf 6 0 [v83,v0,v1,v5,v8,v10,v11]
def c672 := leaf 6 0 [v83,v0,v1,v5,v8,v9,v11]
def c673 := leaf 6 0 [v83,v0,v1,v5,v7,v8,v11]
def c674 := leaf 6 0 [v83,v0,v1,v5,v6,v8,v11]
def c675 := leaf 6 0 [v83,v0,v1,v5,v6,v7,v11]
theorem b106 : excluded [v83,v0,v1] [v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ [c658,c659,c660,c661,c662,c663,c664,c665,c666,c667,c668,c669,c670,c671,c672,c673,c674,c675]
def c676 := leaf 6 0 [v83,v0,v1,v4,v6,v7,v11]
def c677 := leaf 6 0 [v83,v0,v1,v4,v5,v8,v11]
theorem b107 : excluded [v83,v0,v1,v4] [v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ [c676,c677]
theorem b105 : excluded [v83,v0,v1] [v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b106 b107
def c678 := leaf 6 0 [v83,v0,v1,v3,v6,v7,v11]
def c679 := leaf 6 0 [v83,v0,v1,v3,v5,v8,v11]
theorem b109 : excluded [v83,v0,v1,v3] [v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ [c678,c679]
theorem b110 : excluded [v83,v0,v1,v3,v4] [v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ []
theorem b108 : excluded [v83,v0,v1,v3] [v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b109 b110
theorem b104 : excluded [v83,v0,v1] [v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b105 b108
def c680 := leaf 6 0 [v83,v0,v1,v2,v6,v7,v11]
def c681 := leaf 6 0 [v83,v0,v1,v2,v5,v8,v11]
theorem b113 : excluded [v83,v0,v1,v2] [v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ [c680,c681]
theorem b114 : excluded [v83,v0,v1,v2,v4] [v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ []
theorem b112 : excluded [v83,v0,v1,v2] [v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b113 b114
theorem b115 : excluded [v83,v0,v1,v2,v3] [v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ []
theorem b111 : excluded [v83,v0,v1,v2] [v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b112 b115
theorem b103 : excluded [v83,v0,v1] [v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b104 b111
theorem b95 : excluded [v83,v0] [v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b96 b103
theorem b73 : excluded [v83] [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b74 b95
theorem b120 : excluded [v83,v16] [v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ []
def c683 := leaf 5 0 [v83,v16,v3,v8,v11,v12]
def c684 := leaf 5 0 [v16,v83,v3,v8,v11,v12]
def c685 := leaf 5 0 [v17,v3,v16,v8,v11,v12]
def c686 := leaf 5 0 [v85,v3,v16,v8,v11,v12]
def c687 := leaf 5 0 [v86,v8,v16,v3,v11,v12]
def c688 := leaf 5 0 [v20,v83,v16,v3,v11,v12]
def c689 := leaf 5 0 [v20,v8,v16,v3,v11,v12]
def c690 := leaf 5 0 [v21,v11,v16,v3,v8,v12]
def c691 := leaf 5 0 [v84,v11,v16,v3,v8,v12]
def c692 := leaf 5 0 [v86,v12,v16,v3,v8,v11]
def c693 := leaf 5 0 [v23,v83,v16,v3,v8,v11]
def c694 := leaf 5 0 [v23,v12,v16,v3,v8,v11]
def c695 := leaf 5 0 [v20,v16,v83,v3,v11,v12]
def c696 := leaf 5 0 [v22,v11,v83,v3,v8,v12]
def c697 := leaf 5 0 [v23,v16,v83,v3,v8,v11]
def c698 := leaf 5 0 [v25,v3,v83,v16,v11,v12]
def c699 := leaf 5 0 [v28,v3,v83,v16,v8,v11]
def c700 := leaf 5 0 [v30,v11,v83,v16,v3,v12]
def c701 := leaf 5 0 [v8,v12,v83,v16,v3,v11]
def c702 := leaf 5 0 [v12,v8,v83,v16,v3,v11]
def c703 := leaf 5 0 [v33,v11,v83,v16,v3,v8]
def c682 := node 5 1 [v83,v16,v3,v8,v11,v12] [c683,c243,c684,c244,c685,c686,c687,c4,c688,c689,c690,c691,c692,c9,c693,c694,c615,c618,c695,c696,c621,c697,c698,c699,c700,c701,c702,c703]
def c704 := leaf 6 0 [v83,v16,v3,v8,v11,v12,v15]
def c705 := leaf 6 0 [v83,v16,v3,v8,v11,v12,v14]
def c706 := leaf 6 0 [v83,v16,v3,v8,v11,v12,v13]
def c708 := leaf 5 0 [v83,v16,v3,v8,v10,v11]
def c709 := leaf 5 0 [v16,v83,v3,v8,v10,v11]
def c710 := leaf 5 0 [v17,v3,v16,v8,v10,v11]
def c711 := leaf 5 0 [v85,v3,v16,v8,v10,v11]
def c712 := leaf 5 0 [v86,v8,v16,v3,v10,v11]
def c713 := leaf 5 0 [v20,v8,v16,v3,v10,v11]
def c714 := leaf 5 1 [v87,v16,v3,v8,v11]
def c715 := leaf 5 0 [v87,v83,v16,v3,v8,v11]
def c716 := leaf 5 0 [v87,v10,v16,v3,v8,v11]
def c717 := leaf 5 0 [v21,v11,v16,v3,v8,v10]
def c718 := leaf 5 0 [v84,v11,v16,v3,v8,v10]
def c719 := leaf 5 0 [v18,v3,v83,v8,v10,v11]
def c720 := leaf 5 0 [v19,v8,v83,v3,v10,v11]
def c721 := leaf 5 1 [v39,v83,v3,v8,v11]
def c722 := leaf 5 0 [v39,v16,v83,v3,v8,v11]
def c723 := leaf 5 0 [v39,v10,v83,v3,v8,v11]
def c724 := leaf 5 0 [v22,v11,v83,v3,v8,v10]
def c725 := leaf 5 0 [v40,v3,v83,v16,v8,v11]
def c726 := leaf 5 1 [v42,v83,v16,v3,v8]
def c727 := leaf 5 0 [v42,v10,v83,v16,v3,v8]
def c728 := leaf 5 0 [v42,v11,v83,v16,v3,v8]
def c707 := node 5 1 [v83,v16,v3,v8,v10,v11] [c708,c274,c709,c275,c710,c711,c712,c713,c288,c714,c715,c716,c717,c718,c719,c720,c721,c722,c723,c724,c725,c702,c726,c727,c728]
def c729 := leaf 6 0 [v83,v16,v3,v8,v10,v11,v15]
def c730 := leaf 6 0 [v83,v16,v3,v8,v10,v11,v14]
def c731 := leaf 6 0 [v83,v16,v3,v8,v10,v11,v13]
def c732 := leaf 6 0 [v83,v16,v3,v8,v10,v11,v12]
def c733 := leaf 6 0 [v83,v16,v3,v8,v9,v11,v12]
def c734 := leaf 6 0 [v83,v16,v3,v8,v9,v10,v11]
def c735 := leaf 6 0 [v83,v16,v3,v7,v8,v11,v12]
def c736 := leaf 6 0 [v83,v16,v3,v7,v8,v10,v11]
def c737 := leaf 6 0 [v83,v16,v3,v6,v8,v11,v12]
def c738 := leaf 6 0 [v83,v16,v3,v6,v8,v10,v11]
def c739 := leaf 6 0 [v83,v16,v3,v6,v7,v11,v12]
def c740 := leaf 6 0 [v83,v16,v3,v6,v7,v10,v11]
def c741 := leaf 6 0 [v83,v16,v3,v5,v8,v11,v12]
def c742 := leaf 6 0 [v83,v16,v3,v5,v8,v10,v11]
theorem b122 : excluded [v83,v16,v3] [v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ [c682,c704,c705,c706,c707,c729,c730,c731,c732,c733,c734,c735,c736,c737,c738,c739,c740,c741,c742]
def c743 := leaf 6 0 [v83,v16,v3,v4,v8,v11,v12]
def c744 := leaf 6 0 [v83,v16,v3,v4,v8,v10,v11]
theorem b123 : excluded [v83,v16,v3,v4] [v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ [c743,c744]
theorem b121 : excluded [v83,v16,v3] [v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b122 b123
theorem b119 : excluded [v83,v16] [v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b120 b121
theorem b125 : excluded [v83,v16,v2] [v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ []
def c745 := leaf 6 0 [v83,v16,v2,v3,v8,v11,v12]
def c746 := leaf 6 0 [v83,v16,v2,v3,v8,v10,v11]
theorem b127 : excluded [v83,v16,v2,v3] [v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ [c745,c746]
theorem b128 : excluded [v83,v16,v2,v3,v4] [v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ []
theorem b126 : excluded [v83,v16,v2,v3] [v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b127 b128
theorem b124 : excluded [v83,v16,v2] [v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b125 b126
theorem b118 : excluded [v83,v16] [v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b119 b124
theorem b131 : excluded [v83,v16,v1] [v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ []
def c747 := leaf 6 0 [v83,v16,v1,v3,v8,v11,v12]
def c748 := leaf 6 0 [v83,v16,v1,v3,v8,v10,v11]
theorem b133 : excluded [v83,v16,v1,v3] [v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ [c747,c748]
theorem b134 : excluded [v83,v16,v1,v3,v4] [v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ []
theorem b132 : excluded [v83,v16,v1,v3] [v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b133 b134
theorem b130 : excluded [v83,v16,v1] [v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b131 b132
theorem b135 : excluded [v83,v16,v1,v2] [v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ []
theorem b129 : excluded [v83,v16,v1] [v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b130 b135
theorem b117 : excluded [v83,v16] [v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b118 b129
theorem b139 : excluded [v83,v16,v0] [v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ []
def c749 := leaf 6 0 [v83,v16,v0,v3,v8,v11,v12]
def c750 := leaf 6 0 [v83,v16,v0,v3,v8,v10,v11]
theorem b141 : excluded [v83,v16,v0,v3] [v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ [c749,c750]
theorem b142 : excluded [v83,v16,v0,v3,v4] [v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ []
theorem b140 : excluded [v83,v16,v0,v3] [v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b141 b142
theorem b138 : excluded [v83,v16,v0] [v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b139 b140
theorem b143 : excluded [v83,v16,v0,v2] [v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ []
theorem b137 : excluded [v83,v16,v0] [v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b138 b143
def c751 := leaf 6 1 [v83,v16,v0,v1,v8,v11]
def c752 := leaf 6 0 [v83,v16,v0,v1,v8,v11,v15]
def c753 := leaf 6 0 [v83,v16,v0,v1,v8,v11,v14]
def c754 := leaf 6 0 [v83,v16,v0,v1,v8,v11,v13]
def c755 := leaf 6 0 [v83,v16,v0,v1,v8,v11,v12]
def c756 := leaf 6 0 [v83,v16,v0,v1,v8,v10,v11]
def c757 := leaf 6 0 [v83,v16,v0,v1,v8,v9,v11]
def c758 := leaf 6 0 [v83,v16,v0,v1,v7,v8,v11]
def c759 := leaf 6 0 [v83,v16,v0,v1,v6,v8,v11]
def c760 := leaf 6 0 [v83,v16,v0,v1,v6,v7,v11]
def c761 := leaf 6 0 [v83,v16,v0,v1,v5,v8,v11]
theorem b147 : excluded [v83,v16,v0,v1] [v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ [c751,c752,c753,c754,c755,c756,c757,c758,c759,c760,c761]
def c762 := leaf 6 0 [v83,v16,v0,v1,v4,v8,v11]
theorem b148 : excluded [v83,v16,v0,v1,v4] [v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ [c762]
theorem b146 : excluded [v83,v16,v0,v1] [v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b147 b148
def c763 := leaf 6 0 [v83,v16,v0,v1,v3,v8,v11]
theorem b150 : excluded [v83,v16,v0,v1,v3] [v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ [c763]
theorem b151 : excluded [v83,v16,v0,v1,v3,v4] [v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ []
theorem b149 : excluded [v83,v16,v0,v1,v3] [v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b150 b151
theorem b145 : excluded [v83,v16,v0,v1] [v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b146 b149
def c764 := leaf 6 0 [v83,v16,v0,v1,v2,v8,v11]
theorem b154 : excluded [v83,v16,v0,v1,v2] [v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ [c764]
theorem b155 : excluded [v83,v16,v0,v1,v2,v4] [v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ []
theorem b153 : excluded [v83,v16,v0,v1,v2] [v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b154 b155
theorem b156 : excluded [v83,v16,v0,v1,v2,v3] [v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ []
theorem b152 : excluded [v83,v16,v0,v1,v2] [v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b153 b156
theorem b144 : excluded [v83,v16,v0,v1] [v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b145 b152
theorem b136 : excluded [v83,v16,v0] [v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b137 b144
theorem b116 : excluded [v83,v16] [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b117 b136
theorem b72 : excluded [v83] [v16,v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b73 b116
theorem b2 : excluded [] [v83,v16,v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b3 b72
theorem b159 : excluded [v88] [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ []
theorem b164 : excluded [v88,v16] [v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ []
def c766 := leaf 5 0 [v88,v16,v3,v8,v11,v12]
def c767 := leaf 5 0 [v16,v88,v3,v8,v11,v12]
def c768 := leaf 5 1 [v89,v16,v8,v11,v12]
def c769 := leaf 5 0 [v89,v88,v16,v8,v11,v12]
def c770 := leaf 5 0 [v89,v3,v16,v8,v11,v12]
def c771 := leaf 5 0 [v88,v8,v16,v3,v11,v12]
def c772 := leaf 5 0 [v8,v88,v16,v3,v11,v12]
def c773 := leaf 5 0 [v38,v11,v16,v3,v8,v12]
def c774 := leaf 5 1 [v90,v16,v3,v8,v12]
def c775 := leaf 5 0 [v90,v88,v16,v3,v8,v12]
def c776 := leaf 5 0 [v90,v11,v16,v3,v8,v12]
def c777 := leaf 5 0 [v88,v12,v16,v3,v8,v11]
def c778 := leaf 5 0 [v12,v88,v16,v3,v8,v11]
def c779 := leaf 5 0 [v20,v16,v88,v3,v11,v12]
def c780 := leaf 5 0 [v23,v16,v88,v3,v8,v11]
def c781 := leaf 5 0 [v25,v3,v88,v16,v11,v12]
def c782 := leaf 5 0 [v28,v3,v88,v16,v8,v11]
def c783 := leaf 5 0 [v30,v11,v88,v16,v3,v12]
def c784 := leaf 5 0 [v8,v12,v88,v16,v3,v11]
def c785 := leaf 5 0 [v12,v8,v88,v16,v3,v11]
def c786 := leaf 5 0 [v33,v11,v88,v16,v3,v8]
def c765 := node 5 1 [v88,v16,v3,v8,v11,v12] [c766,c243,c767,c244,c150,c768,c769,c770,c771,c178,c772,c180,c773,c774,c775,c776,c777,c137,c778,c139,c779,c780,c781,c782,c783,c784,c785,c786]
def c787 := leaf 6 0 [v88,v16,v3,v8,v11,v12,v15]
def c788 := leaf 6 0 [v88,v16,v3,v8,v11,v12,v14]
def c789 := leaf 6 0 [v88,v16,v3,v8,v11,v12,v13]
def c791 := leaf 5 0 [v88,v16,v3,v8,v10,v11]
def c792 := leaf 5 0 [v16,v88,v3,v8,v10,v11]
def c793 := leaf 5 0 [v38,v3,v16,v8,v10,v11]
def c794 := leaf 5 1 [v89,v16,v8,v10,v11]
def c795 := leaf 5 0 [v89,v88,v16,v8,v10,v11]
def c796 := leaf 5 0 [v89,v3,v16,v8,v10,v11]
def c797 := leaf 5 0 [v88,v8,v16,v3,v10,v11]
def c798 := leaf 5 0 [v8,v88,v16,v3,v10,v11]
def c799 := leaf 5 1 [v91,v16,v3,v8,v11]
def c800 := leaf 5 0 [v91,v88,v16,v3,v8,v11]
def c801 := leaf 5 0 [v91,v10,v16,v3,v8,v11]
def c802 := leaf 5 0 [v38,v11,v16,v3,v8,v10]
def c803 := leaf 5 1 [v90,v16,v3,v8,v10]
def c804 := leaf 5 0 [v90,v88,v16,v3,v8,v10]
def c805 := leaf 5 0 [v90,v11,v16,v3,v8,v10]
def c806 := leaf 5 0 [v39,v16,v88,v3,v8,v11]
def c807 := leaf 5 0 [v40,v3,v88,v16,v8,v11]
def c808 := leaf 5 1 [v42,v88,v16,v3,v8]
def c809 := leaf 5 0 [v42,v10,v88,v16,v3,v8]
def c810 := leaf 5 0 [v42,v11,v88,v16,v3,v8]
def c790 := node 5 1 [v88,v16,v3,v8,v10,v11] [c791,c274,c792,c275,c793,c794,c795,c796,c797,c128,c798,c129,c288,c799,c800,c801,c802,c803,c804,c805,c806,c807,c785,c808,c809,c810]
def c811 := leaf 6 0 [v88,v16,v3,v8,v10,v11,v15]
def c812 := leaf 6 0 [v88,v16,v3,v8,v10,v11,v14]
def c813 := leaf 6 0 [v88,v16,v3,v8,v10,v11,v13]
def c814 := leaf 6 0 [v88,v16,v3,v8,v10,v11,v12]
def c815 := leaf 6 0 [v88,v16,v3,v8,v9,v11,v12]
def c816 := leaf 6 0 [v88,v16,v3,v8,v9,v10,v11]
def c817 := leaf 6 0 [v88,v16,v3,v7,v8,v11,v12]
def c818 := leaf 6 0 [v88,v16,v3,v7,v8,v10,v11]
def c819 := leaf 6 0 [v88,v16,v3,v6,v8,v11,v12]
def c820 := leaf 6 0 [v88,v16,v3,v6,v8,v10,v11]
def c821 := leaf 6 0 [v88,v16,v3,v6,v7,v11,v12]
def c822 := leaf 6 0 [v88,v16,v3,v6,v7,v10,v11]
def c823 := leaf 6 0 [v88,v16,v3,v5,v8,v11,v12]
def c824 := leaf 6 0 [v88,v16,v3,v5,v8,v10,v11]
theorem b166 : excluded [v88,v16,v3] [v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ [c765,c787,c788,c789,c790,c811,c812,c813,c814,c815,c816,c817,c818,c819,c820,c821,c822,c823,c824]
def c825 := leaf 6 0 [v88,v16,v3,v4,v8,v11,v12]
def c826 := leaf 6 0 [v88,v16,v3,v4,v8,v10,v11]
theorem b167 : excluded [v88,v16,v3,v4] [v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ [c825,c826]
theorem b165 : excluded [v88,v16,v3] [v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b166 b167
theorem b163 : excluded [v88,v16] [v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b164 b165
theorem b169 : excluded [v88,v16,v2] [v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ []
def c827 := leaf 6 0 [v88,v16,v2,v3,v8,v11,v12]
def c828 := leaf 6 0 [v88,v16,v2,v3,v8,v10,v11]
theorem b171 : excluded [v88,v16,v2,v3] [v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ [c827,c828]
theorem b172 : excluded [v88,v16,v2,v3,v4] [v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ []
theorem b170 : excluded [v88,v16,v2,v3] [v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b171 b172
theorem b168 : excluded [v88,v16,v2] [v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b169 b170
theorem b162 : excluded [v88,v16] [v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b163 b168
theorem b175 : excluded [v88,v16,v1] [v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ []
def c829 := leaf 6 0 [v88,v16,v1,v3,v8,v11,v12]
def c830 := leaf 6 0 [v88,v16,v1,v3,v8,v10,v11]
theorem b177 : excluded [v88,v16,v1,v3] [v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ [c829,c830]
theorem b178 : excluded [v88,v16,v1,v3,v4] [v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ []
theorem b176 : excluded [v88,v16,v1,v3] [v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b177 b178
theorem b174 : excluded [v88,v16,v1] [v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b175 b176
theorem b179 : excluded [v88,v16,v1,v2] [v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ []
theorem b173 : excluded [v88,v16,v1] [v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b174 b179
theorem b161 : excluded [v88,v16] [v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b162 b173
theorem b183 : excluded [v88,v16,v0] [v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ []
def c831 := leaf 6 0 [v88,v16,v0,v3,v8,v11,v12]
def c832 := leaf 6 0 [v88,v16,v0,v3,v8,v10,v11]
theorem b185 : excluded [v88,v16,v0,v3] [v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ [c831,c832]
theorem b186 : excluded [v88,v16,v0,v3,v4] [v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ []
theorem b184 : excluded [v88,v16,v0,v3] [v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b185 b186
theorem b182 : excluded [v88,v16,v0] [v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b183 b184
theorem b187 : excluded [v88,v16,v0,v2] [v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ []
theorem b181 : excluded [v88,v16,v0] [v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b182 b187
def c833 := leaf 6 1 [v88,v16,v0,v1,v8,v11]
def c834 := leaf 6 0 [v88,v16,v0,v1,v8,v11,v15]
def c835 := leaf 6 0 [v88,v16,v0,v1,v8,v11,v14]
def c836 := leaf 6 0 [v88,v16,v0,v1,v8,v11,v13]
def c837 := leaf 6 0 [v88,v16,v0,v1,v8,v11,v12]
def c838 := leaf 6 0 [v88,v16,v0,v1,v8,v10,v11]
def c839 := leaf 6 0 [v88,v16,v0,v1,v8,v9,v11]
def c840 := leaf 6 0 [v88,v16,v0,v1,v7,v8,v11]
def c841 := leaf 6 0 [v88,v16,v0,v1,v6,v8,v11]
def c842 := leaf 6 0 [v88,v16,v0,v1,v6,v7,v11]
def c843 := leaf 6 0 [v88,v16,v0,v1,v5,v8,v11]
theorem b191 : excluded [v88,v16,v0,v1] [v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ [c833,c834,c835,c836,c837,c838,c839,c840,c841,c842,c843]
def c844 := leaf 6 0 [v88,v16,v0,v1,v4,v8,v11]
theorem b192 : excluded [v88,v16,v0,v1,v4] [v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ [c844]
theorem b190 : excluded [v88,v16,v0,v1] [v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b191 b192
def c845 := leaf 6 0 [v88,v16,v0,v1,v3,v8,v11]
theorem b194 : excluded [v88,v16,v0,v1,v3] [v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ [c845]
theorem b195 : excluded [v88,v16,v0,v1,v3,v4] [v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ []
theorem b193 : excluded [v88,v16,v0,v1,v3] [v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b194 b195
theorem b189 : excluded [v88,v16,v0,v1] [v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b190 b193
def c846 := leaf 6 0 [v88,v16,v0,v1,v2,v8,v11]
theorem b198 : excluded [v88,v16,v0,v1,v2] [v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ [c846]
theorem b199 : excluded [v88,v16,v0,v1,v2,v4] [v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ []
theorem b197 : excluded [v88,v16,v0,v1,v2] [v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b198 b199
theorem b200 : excluded [v88,v16,v0,v1,v2,v3] [v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ []
theorem b196 : excluded [v88,v16,v0,v1,v2] [v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b197 b200
theorem b188 : excluded [v88,v16,v0,v1] [v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b189 b196
theorem b180 : excluded [v88,v16,v0] [v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b181 b188
theorem b160 : excluded [v88,v16] [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b161 b180
theorem b158 : excluded [v88] [v16,v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b159 b160
theorem b206 : excluded [v88,v83] [v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ []
def c848 := leaf 5 1 [v89,v83,v8,v11,v12]
def c849 := leaf 5 0 [v89,v88,v83,v8,v11,v12]
def c850 := leaf 5 0 [v89,v3,v83,v8,v11,v12]
def c851 := leaf 5 0 [v88,v8,v83,v3,v11,v12]
def c852 := leaf 5 0 [v8,v88,v83,v3,v11,v12]
def c853 := leaf 5 1 [v90,v83,v3,v8,v12]
def c854 := leaf 5 0 [v90,v88,v83,v3,v8,v12]
def c855 := leaf 5 0 [v90,v11,v83,v3,v8,v12]
def c856 := leaf 5 0 [v88,v12,v83,v3,v8,v11]
def c857 := leaf 5 0 [v12,v88,v83,v3,v8,v11]
def c858 := leaf 5 0 [v20,v83,v88,v3,v11,v12]
def c859 := leaf 5 0 [v23,v83,v88,v3,v8,v11]
def c860 := leaf 5 0 [v25,v3,v88,v83,v11,v12]
def c861 := leaf 5 0 [v28,v3,v88,v83,v8,v11]
def c862 := leaf 5 0 [v30,v11,v88,v83,v3,v12]
def c863 := leaf 5 0 [v8,v12,v88,v83,v3,v11]
def c864 := leaf 5 0 [v12,v8,v88,v83,v3,v11]
def c865 := leaf 5 0 [v33,v11,v88,v83,v3,v8]
def c847 := node 5 1 [v88,v83,v3,v8,v11,v12] [c243,c767,c684,c848,c849,c850,c851,c852,c853,c854,c855,c856,c857,c858,c859,c860,c861,c862,c863,c864,c865]
def c866 := leaf 6 0 [v88,v83,v3,v8,v11,v12,v15]
def c867 := leaf 6 0 [v88,v83,v3,v8,v11,v12,v14]
def c868 := leaf 6 0 [v88,v83,v3,v8,v11,v12,v13]
def c870 := leaf 5 1 [v89,v83,v8,v10,v11]
def c871 := leaf 5 0 [v89,v88,v83,v8,v10,v11]
def c872 := leaf 5 0 [v89,v3,v83,v8,v10,v11]
def c873 := leaf 5 0 [v88,v8,v83,v3,v10,v11]
def c874 := leaf 5 0 [v8,v88,v83,v3,v10,v11]
def c875 := leaf 5 1 [v91,v83,v3,v8,v11]
def c876 := leaf 5 0 [v91,v88,v83,v3,v8,v11]
def c877 := leaf 5 0 [v91,v10,v83,v3,v8,v11]
def c878 := leaf 5 1 [v90,v83,v3,v8,v10]
def c879 := leaf 5 0 [v90,v88,v83,v3,v8,v10]
def c880 := leaf 5 0 [v90,v11,v83,v3,v8,v10]
def c881 := leaf 5 0 [v87,v83,v88,v3,v8,v11]
def c882 := leaf 5 0 [v40,v3,v88,v83,v8,v11]
def c883 := leaf 5 1 [v42,v88,v83,v3,v8]
def c884 := leaf 5 0 [v42,v10,v88,v83,v3,v8]
def c885 := leaf 5 0 [v42,v11,v88,v83,v3,v8]
def c869 := node 5 1 [v88,v83,v3,v8,v10,v11] [c274,c792,c709,c870,c871,c872,c873,c874,c875,c876,c877,c878,c879,c880,c881,c882,c864,c883,c884,c885]
def c886 := leaf 6 0 [v88,v83,v3,v8,v10,v11,v15]
def c887 := leaf 6 0 [v88,v83,v3,v8,v10,v11,v14]
def c888 := leaf 6 0 [v88,v83,v3,v8,v10,v11,v13]
def c889 := leaf 6 0 [v88,v83,v3,v8,v10,v11,v12]
def c890 := leaf 6 0 [v88,v83,v3,v8,v9,v11,v12]
def c891 := leaf 6 0 [v88,v83,v3,v8,v9,v10,v11]
def c892 := leaf 6 0 [v88,v83,v3,v7,v8,v11,v12]
def c893 := leaf 6 0 [v88,v83,v3,v7,v8,v10,v11]
def c894 := leaf 6 0 [v88,v83,v3,v6,v8,v11,v12]
def c895 := leaf 6 0 [v88,v83,v3,v6,v8,v10,v11]
def c896 := leaf 6 0 [v88,v83,v3,v6,v7,v11,v12]
def c897 := leaf 6 0 [v88,v83,v3,v6,v7,v10,v11]
def c898 := leaf 6 0 [v88,v83,v3,v5,v8,v11,v12]
def c899 := leaf 6 0 [v88,v83,v3,v5,v8,v10,v11]
theorem b208 : excluded [v88,v83,v3] [v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ [c847,c866,c867,c868,c869,c886,c887,c888,c889,c890,c891,c892,c893,c894,c895,c896,c897,c898,c899]
def c900 := leaf 6 0 [v88,v83,v3,v4,v8,v11,v12]
def c901 := leaf 6 0 [v88,v83,v3,v4,v8,v10,v11]
theorem b209 : excluded [v88,v83,v3,v4] [v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ [c900,c901]
theorem b207 : excluded [v88,v83,v3] [v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b208 b209
theorem b205 : excluded [v88,v83] [v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b206 b207
theorem b211 : excluded [v88,v83,v2] [v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ []
def c902 := leaf 6 0 [v88,v83,v2,v3,v8,v11,v12]
def c903 := leaf 6 0 [v88,v83,v2,v3,v8,v10,v11]
theorem b213 : excluded [v88,v83,v2,v3] [v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ [c902,c903]
theorem b214 : excluded [v88,v83,v2,v3,v4] [v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ []
theorem b212 : excluded [v88,v83,v2,v3] [v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b213 b214
theorem b210 : excluded [v88,v83,v2] [v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b211 b212
theorem b204 : excluded [v88,v83] [v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b205 b210
theorem b217 : excluded [v88,v83,v1] [v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ []
def c904 := leaf 6 0 [v88,v83,v1,v3,v8,v11,v12]
def c905 := leaf 6 0 [v88,v83,v1,v3,v8,v10,v11]
theorem b219 : excluded [v88,v83,v1,v3] [v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ [c904,c905]
theorem b220 : excluded [v88,v83,v1,v3,v4] [v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ []
theorem b218 : excluded [v88,v83,v1,v3] [v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b219 b220
theorem b216 : excluded [v88,v83,v1] [v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b217 b218
theorem b221 : excluded [v88,v83,v1,v2] [v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ []
theorem b215 : excluded [v88,v83,v1] [v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b216 b221
theorem b203 : excluded [v88,v83] [v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b204 b215
theorem b225 : excluded [v88,v83,v0] [v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ []
def c906 := leaf 6 0 [v88,v83,v0,v3,v8,v11,v12]
def c907 := leaf 6 0 [v88,v83,v0,v3,v8,v10,v11]
theorem b227 : excluded [v88,v83,v0,v3] [v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ [c906,c907]
theorem b228 : excluded [v88,v83,v0,v3,v4] [v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ []
theorem b226 : excluded [v88,v83,v0,v3] [v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b227 b228
theorem b224 : excluded [v88,v83,v0] [v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b225 b226
theorem b229 : excluded [v88,v83,v0,v2] [v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ []
theorem b223 : excluded [v88,v83,v0] [v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b224 b229
def c908 := leaf 6 1 [v88,v83,v0,v1,v8,v11]
def c909 := leaf 6 0 [v88,v83,v0,v1,v8,v11,v15]
def c910 := leaf 6 0 [v88,v83,v0,v1,v8,v11,v14]
def c911 := leaf 6 0 [v88,v83,v0,v1,v8,v11,v13]
def c912 := leaf 6 0 [v88,v83,v0,v1,v8,v11,v12]
def c913 := leaf 6 0 [v88,v83,v0,v1,v8,v10,v11]
def c914 := leaf 6 0 [v88,v83,v0,v1,v8,v9,v11]
def c915 := leaf 6 0 [v88,v83,v0,v1,v7,v8,v11]
def c916 := leaf 6 0 [v88,v83,v0,v1,v6,v8,v11]
def c917 := leaf 6 0 [v88,v83,v0,v1,v6,v7,v11]
def c918 := leaf 6 0 [v88,v83,v0,v1,v5,v8,v11]
theorem b233 : excluded [v88,v83,v0,v1] [v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ [c908,c909,c910,c911,c912,c913,c914,c915,c916,c917,c918]
def c919 := leaf 6 0 [v88,v83,v0,v1,v4,v8,v11]
theorem b234 : excluded [v88,v83,v0,v1,v4] [v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ [c919]
theorem b232 : excluded [v88,v83,v0,v1] [v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b233 b234
def c920 := leaf 6 0 [v88,v83,v0,v1,v3,v8,v11]
theorem b236 : excluded [v88,v83,v0,v1,v3] [v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ [c920]
theorem b237 : excluded [v88,v83,v0,v1,v3,v4] [v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ []
theorem b235 : excluded [v88,v83,v0,v1,v3] [v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b236 b237
theorem b231 : excluded [v88,v83,v0,v1] [v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b232 b235
def c921 := leaf 6 0 [v88,v83,v0,v1,v2,v8,v11]
theorem b240 : excluded [v88,v83,v0,v1,v2] [v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ [c921]
theorem b241 : excluded [v88,v83,v0,v1,v2,v4] [v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ []
theorem b239 : excluded [v88,v83,v0,v1,v2] [v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b240 b241
theorem b242 : excluded [v88,v83,v0,v1,v2,v3] [v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ []
theorem b238 : excluded [v88,v83,v0,v1,v2] [v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b239 b242
theorem b230 : excluded [v88,v83,v0,v1] [v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b231 b238
theorem b222 : excluded [v88,v83,v0] [v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b223 b230
theorem b202 : excluded [v88,v83] [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b203 b222
theorem b247 : excluded [v88,v83,v16] [v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ []
def c922 := leaf 6 0 [v88,v83,v16,v3,v8,v11,v12]
def c923 := leaf 6 0 [v88,v83,v16,v3,v8,v10,v11]
theorem b249 : excluded [v88,v83,v16,v3] [v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ [c922,c923]
theorem b250 : excluded [v88,v83,v16,v3,v4] [v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ []
theorem b248 : excluded [v88,v83,v16,v3] [v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b249 b250
theorem b246 : excluded [v88,v83,v16] [v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b247 b248
theorem b251 : excluded [v88,v83,v16,v2] [v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ []
theorem b245 : excluded [v88,v83,v16] [v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b246 b251
theorem b252 : excluded [v88,v83,v16,v1] [v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ []
theorem b244 : excluded [v88,v83,v16] [v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b245 b252
theorem b254 : excluded [v88,v83,v16,v0] [v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ []
def c924 := leaf 6 0 [v88,v83,v16,v0,v1,v8,v11]
theorem b258 : excluded [v88,v83,v16,v0,v1] [v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ [c924]
theorem b259 : excluded [v88,v83,v16,v0,v1,v4] [v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ []
theorem b257 : excluded [v88,v83,v16,v0,v1] [v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b258 b259
theorem b260 : excluded [v88,v83,v16,v0,v1,v3] [v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ []
theorem b256 : excluded [v88,v83,v16,v0,v1] [v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b257 b260
theorem b261 : excluded [v88,v83,v16,v0,v1,v2] [v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ []
theorem b255 : excluded [v88,v83,v16,v0,v1] [v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b256 b261
theorem b253 : excluded [v88,v83,v16,v0] [v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b254 b255
theorem b243 : excluded [v88,v83,v16] [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b244 b253
theorem b201 : excluded [v88,v83] [v16,v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b202 b243
theorem b157 : excluded [v88] [v83,v16,v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b158 b201
theorem b1 : excluded [] [v88,v83,v16,v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b2 b157
theorem b265 : excluded [v40] [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ []
theorem b270 : excluded [v40,v16] [v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ []
def c926 := leaf 5 0 [v38,v40,v16,v3,v8,v11]
def c927 := leaf 5 2 [v92,v3,v8,v11]
def c928 := leaf 5 1 [v92,v40,v3,v8,v11]
def c929 := leaf 5 1 [v92,v16,v3,v8,v11]
def c930 := leaf 5 0 [v92,v40,v16,v3,v8,v11]
def c931 := leaf 5 0 [v40,v40,v3,v16,v8,v11]
def c932 := leaf 5 1 [v3,v40,v16,v8,v11]
def c933 := leaf 5 0 [v3,v40,v3,v16,v8,v11]
def c934 := leaf 5 0 [v38,v40,v8,v16,v3,v11]
def c935 := leaf 5 2 [v93,v16,v3,v11]
def c936 := leaf 5 1 [v93,v40,v16,v3,v11]
def c937 := leaf 5 1 [v93,v8,v16,v3,v11]
def c938 := leaf 5 0 [v93,v40,v8,v16,v3,v11]
def c939 := leaf 5 0 [v38,v40,v11,v16,v3,v8]
def c940 := leaf 5 1 [v42,v40,v16,v3,v8]
def c941 := leaf 5 0 [v42,v40,v11,v16,v3,v8]
def c942 := leaf 5 0 [v17,v16,v3,v40,v8,v11]
def c943 := leaf 5 0 [v18,v16,v3,v40,v8,v11]
def c944 := leaf 5 0 [v19,v16,v8,v40,v3,v11]
def c945 := leaf 5 0 [v20,v16,v8,v40,v3,v11]
def c946 := leaf 5 0 [v21,v16,v11,v40,v3,v8]
def c947 := leaf 5 0 [v22,v16,v11,v40,v3,v8]
def c948 := leaf 5 0 [v24,v3,v8,v40,v16,v11]
def c949 := leaf 5 0 [v25,v3,v8,v40,v16,v11]
def c950 := leaf 5 0 [v26,v3,v11,v40,v16,v8]
def c951 := leaf 5 0 [v27,v3,v11,v40,v16,v8]
def c952 := leaf 5 0 [v30,v8,v11,v40,v16,v3]
def c953 := leaf 5 0 [v31,v8,v11,v40,v16,v3]
def c925 := node 5 2 [v40,v16,v3,v8,v11] [c926,c927,c928,c929,c930,c73,c931,c932,c933,c934,c935,c936,c937,c938,c939,c83,c940,c85,c941,c942,c943,c944,c945,c946,c947,c948,c949,c950,c951,c952,c953]
def c955 := leaf 5 1 [v92,v3,v8,v11,v15]
def c956 := leaf 5 0 [v92,v40,v3,v8,v11,v15]
def c957 := leaf 5 0 [v92,v16,v3,v8,v11,v15]
def c958 := leaf 5 0 [v3,v40,v16,v8,v11,v15]
def c959 := leaf 5 1 [v93,v16,v3,v11,v15]
def c960 := leaf 5 0 [v93,v40,v16,v3,v11,v15]
def c961 := leaf 5 0 [v93,v8,v16,v3,v11,v15]
def c962 := leaf 5 0 [v42,v40,v16,v3,v8,v15]
def c963 := leaf 5 0 [v40,v40,v16,v3,v8,v11]
def c964 := leaf 5 0 [v40,v15,v16,v3,v8,v11]
def c965 := leaf 5 0 [v15,v40,v16,v3,v8,v11]
def c966 := leaf 5 0 [v34,v16,v40,v3,v8,v11]
def c967 := leaf 5 0 [v35,v16,v40,v3,v8,v11]
def c968 := leaf 5 0 [v3,v3,v40,v16,v8,v11]
def c969 := leaf 5 0 [v3,v15,v40,v16,v8,v11]
def c970 := leaf 5 0 [v15,v3,v40,v16,v8,v11]
def c971 := leaf 5 0 [v36,v8,v40,v16,v3,v11]
def c972 := leaf 5 0 [v35,v8,v40,v16,v3,v11]
def c973 := leaf 5 1 [v11,v40,v16,v3,v8]
def c974 := leaf 5 0 [v11,v11,v40,v16,v3,v8]
def c975 := leaf 5 0 [v11,v15,v40,v16,v3,v8]
def c976 := leaf 5 0 [v15,v11,v40,v16,v3,v8]
def c954 := node 5 1 [v40,v16,v3,v8,v11,v15] [c955,c956,c957,c91,c958,c959,c960,c961,c98,c962,c100,c398,c963,c964,c965,c966,c967,c932,c968,c969,c970,c971,c972,c973,c974,c975,c976]
def c978 := leaf 5 1 [v92,v3,v8,v11,v14]
def c979 := leaf 5 0 [v92,v40,v3,v8,v11,v14]
def c980 := leaf 5 0 [v92,v16,v3,v8,v11,v14]
def c981 := leaf 5 0 [v40,v3,v16,v8,v11,v14]
def c982 := leaf 5 0 [v3,v40,v16,v8,v11,v14]
def c983 := leaf 5 1 [v93,v16,v3,v11,v14]
def c984 := leaf 5 0 [v93,v40,v16,v3,v11,v14]
def c985 := leaf 5 0 [v93,v8,v16,v3,v11,v14]
def c986 := leaf 5 1 [v42,v16,v3,v8,v14]
def c987 := leaf 5 0 [v42,v40,v16,v3,v8,v14]
def c988 := leaf 5 0 [v42,v11,v16,v3,v8,v14]
def c989 := leaf 5 0 [v94,v40,v16,v3,v8,v11]
def c990 := leaf 5 0 [v95,v16,v40,v3,v8,v11]
def c991 := leaf 5 0 [v96,v16,v40,v3,v8,v11]
def c992 := leaf 5 0 [v2,v3,v40,v16,v8,v11]
def c993 := leaf 5 0 [v97,v8,v40,v16,v3,v11]
def c994 := leaf 5 0 [v98,v8,v40,v16,v3,v11]
def c995 := leaf 5 0 [v11,v14,v40,v16,v3,v8]
def c996 := leaf 5 0 [v14,v11,v40,v16,v3,v8]
def c977 := node 5 1 [v40,v16,v3,v8,v11,v14] [c978,c979,c980,c981,c982,c983,c984,c985,c986,c987,c988,c926,c989,c990,c991,c992,c970,c993,c994,c973,c974,c995,c996]
def c997 := leaf 6 0 [v40,v16,v3,v8,v11,v14,v15]
def c999 := leaf 5 1 [v92,v3,v8,v11,v13]
def c1000 := leaf 5 0 [v92,v40,v3,v8,v11,v13]
def c1001 := leaf 5 0 [v92,v16,v3,v8,v11,v13]
def c1002 := leaf 5 0 [v40,v3,v16,v8,v11,v13]
def c1003 := leaf 5 0 [v3,v40,v16,v8,v11,v13]
def c1004 := leaf 5 1 [v93,v16,v3,v11,v13]
def c1005 := leaf 5 0 [v93,v40,v16,v3,v11,v13]
def c1006 := leaf 5 0 [v93,v8,v16,v3,v11,v13]
def c1007 := leaf 5 1 [v42,v16,v3,v8,v13]
def c1008 := leaf 5 0 [v42,v40,v16,v3,v8,v13]
def c1009 := leaf 5 0 [v42,v11,v16,v3,v8,v13]
def c1010 := leaf 5 0 [v99,v40,v16,v3,v8,v11]
def c1011 := leaf 5 0 [v100,v16,v40,v3,v8,v11]
def c1012 := leaf 5 0 [v101,v16,v40,v3,v8,v11]
def c1013 := leaf 5 0 [v102,v3,v40,v16,v8,v11]
def c1014 := leaf 5 0 [v103,v3,v40,v16,v8,v11]
def c1015 := leaf 5 0 [v104,v8,v40,v16,v3,v11]
def c1016 := leaf 5 0 [v105,v8,v40,v16,v3,v11]
def c1017 := leaf 5 0 [v9,v11,v40,v16,v3,v8]
def c998 := node 5 1 [v40,v16,v3,v8,v11,v13] [c999,c1000,c1001,c1002,c1003,c1004,c1005,c1006,c1007,c1008,c1009,c926,c1010,c1011,c1012,c1013,c1014,c1015,c1016,c1017,c996]
def c1018 := leaf 6 0 [v40,v16,v3,v8,v11,v13,v15]
def c1019 := leaf 6 0 [v40,v16,v3,v8,v11,v13,v14]
def c1021 := leaf 5 1 [v92,v3,v8,v11,v12]
def c1022 := leaf 5 0 [v92,v40,v3,v8,v11,v12]
def c1023 := leaf 5 0 [v92,v16,v3,v8,v11,v12]
def c1024 := leaf 5 0 [v3,v40,v16,v8,v11,v12]
def c1025 := leaf 5 1 [v93,v16,v3,v11,v12]
def c1026 := leaf 5 0 [v93,v40,v16,v3,v11,v12]
def c1027 := leaf 5 0 [v93,v8,v16,v3,v11,v12]
def c1028 := leaf 5 0 [v42,v40,v16,v3,v8,v12]
def c1029 := leaf 5 0 [v40,v12,v16,v3,v8,v11]
def c1030 := leaf 5 0 [v12,v40,v16,v3,v8,v11]
def c1031 := leaf 5 0 [v20,v16,v40,v3,v11,v12]
def c1032 := leaf 5 0 [v19,v16,v40,v3,v8,v11]
def c1033 := leaf 5 0 [v23,v16,v40,v3,v8,v11]
def c1034 := leaf 5 0 [v25,v3,v40,v16,v11,v12]
def c1035 := leaf 5 0 [v28,v3,v40,v16,v8,v11]
def c1036 := leaf 5 0 [v29,v3,v40,v16,v8,v11]
def c1037 := leaf 5 0 [v30,v11,v40,v16,v3,v12]
def c1038 := leaf 5 1 [v8,v40,v16,v3,v11]
def c1039 := leaf 5 0 [v8,v8,v40,v16,v3,v11]
def c1040 := leaf 5 0 [v8,v12,v40,v16,v3,v11]
def c1041 := leaf 5 0 [v12,v8,v40,v16,v3,v11]
def c1042 := leaf 5 0 [v32,v11,v40,v16,v3,v8]
def c1043 := leaf 5 0 [v33,v11,v40,v16,v3,v8]
def c1020 := node 5 1 [v40,v16,v3,v8,v11,v12] [c116,c1021,c1022,c1023,c121,c36,c1024,c37,c125,c1025,c1026,c1027,c773,c133,c1028,c135,c398,c963,c1029,c137,c1030,c139,c1031,c1032,c1033,c1034,c1035,c1036,c1037,c1038,c1039,c1040,c1041,c1042,c1043]
def c1044 := leaf 6 0 [v40,v16,v3,v8,v11,v12,v15]
def c1045 := leaf 6 0 [v40,v16,v3,v8,v11,v12,v14]
def c1046 := leaf 6 0 [v40,v16,v3,v8,v11,v12,v13]
def c1048 := leaf 5 0 [v38,v16,v3,v8,v10,v11]
def c1049 := leaf 5 1 [v92,v3,v8,v10,v11]
def c1050 := leaf 5 0 [v92,v40,v3,v8,v10,v11]
def c1051 := leaf 5 0 [v92,v16,v3,v8,v10,v11]
def c1052 := leaf 5 0 [v40,v3,v16,v8,v10,v11]
def c1053 := leaf 5 0 [v3,v40,v16,v8,v10,v11]
def c1054 := leaf 5 0 [v38,v8,v16,v3,v10,v11]
def c1055 := leaf 5 1 [v93,v16,v3,v10,v11]
def c1056 := leaf 5 0 [v93,v40,v16,v3,v10,v11]
def c1057 := leaf 5 0 [v93,v8,v16,v3,v10,v11]
def c1058 := leaf 5 0 [v10,v40,v16,v3,v8,v11]
def c1059 := leaf 5 1 [v42,v16,v3,v8,v10]
def c1060 := leaf 5 0 [v42,v40,v16,v3,v8,v10]
def c1061 := leaf 5 0 [v42,v11,v16,v3,v8,v10]
def c1062 := leaf 5 0 [v38,v16,v40,v3,v8,v11]
def c1063 := leaf 5 0 [v39,v16,v40,v3,v8,v11]
def c1064 := leaf 5 0 [v40,v3,v40,v16,v8,v11]
def c1065 := leaf 5 0 [v41,v3,v40,v16,v8,v11]
def c1066 := leaf 5 0 [v38,v8,v40,v16,v3,v11]
def c1067 := leaf 5 0 [v42,v10,v40,v16,v3,v8]
def c1068 := leaf 5 0 [v42,v11,v40,v16,v3,v8]
def c1047 := node 5 1 [v40,v16,v3,v8,v10,v11] [c1048,c1049,c1050,c1051,c1052,c92,c1053,c93,c1054,c1055,c1056,c1057,c398,c963,c400,c101,c1058,c102,c802,c1059,c1060,c1061,c1062,c1063,c1064,c1065,c1066,c1041,c1017,c940,c1067,c1068]
def c1069 := leaf 6 0 [v40,v16,v3,v8,v10,v11,v15]
def c1070 := leaf 6 0 [v40,v16,v3,v8,v10,v11,v14]
def c1071 := leaf 6 0 [v40,v16,v3,v8,v10,v11,v13]
def c1072 := leaf 6 0 [v40,v16,v3,v8,v10,v11,v12]
def c1074 := leaf 5 1 [v92,v3,v8,v9,v11]
def c1075 := leaf 5 0 [v92,v40,v3,v8,v9,v11]
def c1076 := leaf 5 0 [v92,v16,v3,v8,v9,v11]
def c1077 := leaf 5 0 [v40,v3,v16,v8,v9,v11]
def c1078 := leaf 5 0 [v3,v40,v16,v8,v9,v11]
def c1079 := leaf 5 1 [v93,v16,v3,v9,v11]
def c1080 := leaf 5 0 [v93,v40,v16,v3,v9,v11]
def c1081 := leaf 5 0 [v93,v8,v16,v3,v9,v11]
def c1082 := leaf 5 0 [v10,v9,v16,v3,v8,v11]
def c1083 := leaf 5 1 [v42,v16,v3,v8,v9]
def c1084 := leaf 5 0 [v42,v40,v16,v3,v8,v9]
def c1085 := leaf 5 0 [v42,v11,v16,v3,v8,v9]
def c1086 := leaf 5 0 [v43,v16,v40,v3,v8,v11]
def c1087 := leaf 5 0 [v38,v3,v40,v16,v8,v11]
def c1088 := leaf 5 0 [v44,v8,v40,v16,v3,v11]
def c1089 := leaf 5 0 [v11,v9,v40,v16,v3,v8]
def c1073 := node 5 1 [v40,v16,v3,v8,v9,v11] [c1074,c1075,c1076,c1077,c1078,c1079,c1080,c1081,c926,c101,c1058,c1082,c1083,c1084,c1085,c1062,c1086,c1087,c1065,c1066,c1088,c1017,c973,c1089,c974]
def c1090 := leaf 6 0 [v40,v16,v3,v8,v9,v11,v15]
def c1091 := leaf 6 0 [v40,v16,v3,v8,v9,v11,v14]
def c1092 := leaf 6 0 [v40,v16,v3,v8,v9,v11,v13]
def c1093 := leaf 6 0 [v40,v16,v3,v8,v9,v11,v12]
def c1094 := leaf 6 0 [v40,v16,v3,v8,v9,v10,v11]
theorem b275 : excluded [v40,v16,v3] [v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ [c925,c954,c977,c997,c998,c1018,c1019,c1020,c1044,c1045,c1046,c1047,c1069,c1070,c1071,c1072,c1073,c1090,c1091,c1092,c1093,c1094]
def c1096 := leaf 5 1 [v92,v3,v7,v8,v11]
def c1097 := leaf 5 0 [v92,v40,v3,v7,v8,v11]
def c1098 := leaf 5 0 [v92,v16,v3,v7,v8,v11]
def c1099 := leaf 5 0 [v40,v3,v16,v7,v8,v11]
def c1100 := leaf 5 0 [v3,v40,v16,v7,v8,v11]
def c1101 := leaf 5 1 [v106,v16,v3,v8,v11]
def c1102 := leaf 5 0 [v106,v40,v16,v3,v8,v11]
def c1103 := leaf 5 0 [v106,v7,v16,v3,v8,v11]
def c1104 := leaf 5 1 [v93,v16,v3,v7,v11]
def c1105 := leaf 5 0 [v93,v40,v16,v3,v7,v11]
def c1106 := leaf 5 0 [v93,v8,v16,v3,v7,v11]
def c1107 := leaf 5 1 [v42,v16,v3,v7,v8]
def c1108 := leaf 5 0 [v42,v40,v16,v3,v7,v8]
def c1109 := leaf 5 0 [v42,v11,v16,v3,v7,v8]
def c1110 := leaf 5 0 [v45,v16,v40,v3,v8,v11]
def c1111 := leaf 5 0 [v46,v16,v40,v3,v8,v11]
def c1112 := leaf 5 0 [v47,v3,v40,v16,v8,v11]
def c1113 := leaf 5 0 [v48,v3,v40,v16,v8,v11]
def c1114 := leaf 5 0 [v7,v8,v40,v16,v3,v11]
def c1115 := leaf 5 0 [v8,v7,v40,v16,v3,v11]
def c1116 := leaf 5 0 [v49,v11,v40,v16,v3,v8]
def c1117 := leaf 5 0 [v50,v11,v40,v16,v3,v8]
def c1095 := node 5 1 [v40,v16,v3,v7,v8,v11] [c1096,c1097,c1098,c1099,c1100,c926,c1101,c1102,c1103,c1104,c1105,c1106,c1107,c1108,c1109,c1110,c1111,c1112,c1113,c1114,c1038,c1115,c1039,c1116,c1117]
def c1118 := leaf 6 0 [v40,v16,v3,v7,v8,v11,v15]
def c1119 := leaf 6 0 [v40,v16,v3,v7,v8,v11,v14]
def c1120 := leaf 6 0 [v40,v16,v3,v7,v8,v11,v13]
def c1121 := leaf 6 0 [v40,v16,v3,v7,v8,v11,v12]
def c1122 := leaf 6 0 [v40,v16,v3,v7,v8,v10,v11]
def c1123 := leaf 6 0 [v40,v16,v3,v7,v8,v9,v11]
theorem b276 : excluded [v40,v16,v3,v7] [v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ [c1095,c1118,c1119,c1120,c1121,c1122,c1123]
theorem b274 : excluded [v40,v16,v3] [v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b275 b276
def c1125 := leaf 5 1 [v92,v3,v6,v8,v11]
def c1126 := leaf 5 0 [v92,v40,v3,v6,v8,v11]
def c1127 := leaf 5 0 [v92,v16,v3,v6,v8,v11]
def c1128 := leaf 5 0 [v40,v3,v16,v6,v8,v11]
def c1129 := leaf 5 0 [v3,v40,v16,v6,v8,v11]
def c1130 := leaf 5 1 [v107,v16,v3,v8,v11]
def c1131 := leaf 5 0 [v107,v40,v16,v3,v8,v11]
def c1132 := leaf 5 0 [v107,v6,v16,v3,v8,v11]
def c1133 := leaf 5 1 [v93,v16,v3,v6,v11]
def c1134 := leaf 5 0 [v93,v40,v16,v3,v6,v11]
def c1135 := leaf 5 0 [v93,v8,v16,v3,v6,v11]
def c1136 := leaf 5 1 [v42,v16,v3,v6,v8]
def c1137 := leaf 5 0 [v42,v40,v16,v3,v6,v8]
def c1138 := leaf 5 0 [v42,v11,v16,v3,v6,v8]
def c1139 := leaf 5 0 [v51,v16,v40,v3,v8,v11]
def c1140 := leaf 5 0 [v52,v16,v40,v3,v8,v11]
def c1141 := leaf 5 0 [v53,v3,v40,v16,v8,v11]
def c1142 := leaf 5 0 [v54,v3,v40,v16,v8,v11]
def c1143 := leaf 5 0 [v6,v8,v40,v16,v3,v11]
def c1144 := leaf 5 0 [v8,v6,v40,v16,v3,v11]
def c1145 := leaf 5 0 [v55,v11,v40,v16,v3,v8]
def c1146 := leaf 5 0 [v56,v11,v40,v16,v3,v8]
def c1124 := node 5 1 [v40,v16,v3,v6,v8,v11] [c1125,c1126,c1127,c1128,c1129,c926,c1130,c1131,c1132,c1133,c1134,c1135,c1136,c1137,c1138,c1139,c1140,c1141,c1142,c1143,c1038,c1144,c1039,c1145,c1146]
def c1147 := leaf 6 0 [v40,v16,v3,v6,v8,v11,v15]
def c1148 := leaf 6 0 [v40,v16,v3,v6,v8,v11,v14]
def c1149 := leaf 6 0 [v40,v16,v3,v6,v8,v11,v13]
def c1150 := leaf 6 0 [v40,v16,v3,v6,v8,v11,v12]
def c1151 := leaf 6 0 [v40,v16,v3,v6,v8,v10,v11]
def c1152 := leaf 6 0 [v40,v16,v3,v6,v8,v9,v11]
def c1153 := leaf 6 1 [v40,v16,v3,v6,v7,v11]
def c1154 := leaf 6 0 [v40,v16,v3,v6,v7,v11,v15]
def c1155 := leaf 6 0 [v40,v16,v3,v6,v7,v11,v14]
def c1156 := leaf 6 0 [v40,v16,v3,v6,v7,v11,v13]
def c1157 := leaf 6 0 [v40,v16,v3,v6,v7,v11,v12]
def c1158 := leaf 6 0 [v40,v16,v3,v6,v7,v10,v11]
def c1159 := leaf 6 0 [v40,v16,v3,v6,v7,v9,v11]
def c1160 := leaf 6 0 [v40,v16,v3,v6,v7,v8,v11]
theorem b277 : excluded [v40,v16,v3,v6] [v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ [c1124,c1147,c1148,c1149,c1150,c1151,c1152,c1153,c1154,c1155,c1156,c1157,c1158,c1159,c1160]
theorem b273 : excluded [v40,v16,v3] [v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b274 b277
def c1162 := leaf 5 1 [v92,v3,v5,v8,v11]
def c1163 := leaf 5 0 [v92,v40,v3,v5,v8,v11]
def c1164 := leaf 5 0 [v92,v16,v3,v5,v8,v11]
def c1165 := leaf 5 0 [v3,v40,v16,v5,v8,v11]
def c1166 := leaf 5 0 [v108,v40,v16,v3,v8,v11]
def c1167 := leaf 5 1 [v93,v16,v3,v5,v11]
def c1168 := leaf 5 0 [v93,v40,v16,v3,v5,v11]
def c1169 := leaf 5 0 [v93,v8,v16,v3,v5,v11]
def c1170 := leaf 5 0 [v42,v40,v16,v3,v5,v8]
def c1171 := leaf 5 0 [v17,v3,v40,v5,v8,v11]
def c1172 := leaf 5 1 [v16,v40,v3,v8,v11]
def c1173 := leaf 5 0 [v16,v16,v40,v3,v8,v11]
def c1174 := leaf 5 0 [v16,v5,v40,v3,v8,v11]
def c1175 := leaf 5 0 [v5,v16,v40,v3,v8,v11]
def c1176 := leaf 5 0 [v20,v8,v40,v3,v5,v11]
def c1177 := leaf 5 0 [v22,v11,v40,v3,v5,v8]
def c1178 := leaf 5 0 [v57,v3,v40,v16,v8,v11]
def c1179 := leaf 5 0 [v18,v3,v40,v16,v8,v11]
def c1180 := leaf 5 0 [v27,v11,v40,v16,v5,v8]
def c1181 := leaf 5 0 [v19,v8,v40,v16,v3,v11]
def c1182 := leaf 5 0 [v58,v8,v40,v16,v3,v11]
def c1183 := leaf 5 0 [v59,v11,v40,v16,v3,v8]
def c1184 := leaf 5 0 [v60,v11,v40,v16,v3,v8]
def c1161 := node 5 1 [v40,v16,v3,v5,v8,v11] [c1162,c1163,c1164,c285,c1165,c926,c1166,c1167,c1168,c1169,c292,c1170,c294,c1171,c1172,c1173,c1174,c1175,c1176,c1177,c1178,c1179,c1180,c1181,c1182,c1183,c1184]
def c1185 := leaf 6 0 [v40,v16,v3,v5,v8,v11,v15]
def c1186 := leaf 6 0 [v40,v16,v3,v5,v8,v11,v14]
def c1187 := leaf 6 0 [v40,v16,v3,v5,v8,v11,v13]
def c1189 := leaf 5 0 [v92,v3,v5,v8,v11,v12]
def c1190 := leaf 5 0 [v3,v16,v5,v8,v11,v12]
def c1191 := leaf 5 0 [v108,v16,v3,v8,v11,v12]
def c1192 := leaf 5 0 [v93,v16,v3,v5,v11,v12]
def c1193 := leaf 5 0 [v42,v16,v3,v5,v8,v12]
def c1194 := leaf 5 0 [v40,v16,v3,v5,v8,v11]
def c1195 := leaf 5 0 [v12,v16,v3,v5,v8,v11]
def c1196 := leaf 5 0 [v16,v40,v3,v8,v11,v12]
def c1197 := leaf 5 0 [v20,v40,v3,v5,v11,v12]
def c1198 := leaf 5 0 [v23,v40,v3,v5,v8,v11]
def c1199 := leaf 5 0 [v58,v40,v16,v3,v11,v12]
def c1200 := leaf 5 0 [v19,v40,v16,v3,v8,v11]
def c1201 := leaf 5 0 [v35,v40,v16,v3,v8,v11]
def c1202 := leaf 5 0 [v8,v40,v16,v3,v5,v11]
def c1188 := node 5 0 [v40,v16,v3,v5,v8,v11,v12] [c1189,c1190,c116,c1191,c1192,c1193,c1194,c1195,c1196,c1197,c1198,c1199,c1200,c1201,c1202]
def c1203 := leaf 6 0 [v40,v16,v3,v5,v8,v10,v11]
def c1204 := leaf 6 0 [v40,v16,v3,v5,v8,v9,v11]
def c1205 := leaf 6 0 [v40,v16,v3,v5,v7,v8,v11]
def c1206 := leaf 6 0 [v40,v16,v3,v5,v6,v8,v11]
def c1207 := leaf 6 0 [v40,v16,v3,v5,v6,v7,v11]
theorem b278 : excluded [v40,v16,v3,v5] [v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ [c1161,c1185,c1186,c1187,c1188,c1203,c1204,c1205,c1206,c1207]
theorem b272 : excluded [v40,v16,v3] [v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b273 b278
def c1209 := leaf 5 1 [v92,v3,v4,v8,v11]
def c1210 := leaf 5 0 [v92,v40,v3,v4,v8,v11]
def c1211 := leaf 5 0 [v92,v16,v3,v4,v8,v11]
def c1212 := leaf 5 0 [v40,v3,v16,v4,v8,v11]
def c1213 := leaf 5 0 [v3,v40,v16,v4,v8,v11]
def c1214 := leaf 5 0 [v109,v40,v16,v3,v8,v11]
def c1215 := leaf 5 1 [v93,v16,v3,v4,v11]
def c1216 := leaf 5 0 [v93,v40,v16,v3,v4,v11]
def c1217 := leaf 5 0 [v93,v8,v16,v3,v4,v11]
def c1218 := leaf 5 1 [v42,v16,v3,v4,v8]
def c1219 := leaf 5 0 [v42,v40,v16,v3,v4,v8]
def c1220 := leaf 5 0 [v42,v11,v16,v3,v4,v8]
def c1221 := leaf 5 0 [v22,v11,v40,v3,v4,v8]
def c1222 := leaf 5 0 [v110,v3,v40,v16,v8,v11]
def c1223 := leaf 5 0 [v27,v11,v40,v16,v4,v8]
def c1224 := leaf 5 0 [v111,v11,v40,v16,v3,v8]
def c1208 := node 5 1 [v40,v16,v3,v4,v8,v11] [c1209,c1210,c1211,c1212,c1213,c926,c1214,c1215,c1216,c1217,c1218,c1219,c1220,c966,c1175,c1221,c1178,c1222,c1223,c1066,c1182,c1183,c1224]
def c1225 := leaf 6 0 [v40,v16,v3,v4,v8,v11,v15]
def c1226 := leaf 6 0 [v40,v16,v3,v4,v8,v11,v14]
def c1227 := leaf 6 0 [v40,v16,v3,v4,v8,v11,v13]
def c1228 := leaf 6 0 [v40,v16,v3,v4,v8,v11,v12]
def c1229 := leaf 6 0 [v40,v16,v3,v4,v8,v10,v11]
def c1230 := leaf 6 0 [v40,v16,v3,v4,v8,v9,v11]
def c1231 := leaf 6 0 [v40,v16,v3,v4,v7,v8,v11]
def c1232 := leaf 6 0 [v40,v16,v3,v4,v6,v8,v11]
def c1233 := leaf 6 0 [v40,v16,v3,v4,v6,v7,v11]
def c1234 := leaf 6 0 [v40,v16,v3,v4,v5,v8,v11]
theorem b279 : excluded [v40,v16,v3,v4] [v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ [c1208,c1225,c1226,c1227,c1228,c1229,c1230,c1231,c1232,c1233,c1234]
theorem b271 : excluded [v40,v16,v3] [v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b272 b279
theorem b269 : excluded [v40,v16] [v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b270 b271
theorem b281 : excluded [v40,v16,v2] [v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ []
def c1236 := leaf 5 1 [v92,v2,v3,v8,v11]
def c1237 := leaf 5 0 [v92,v40,v2,v3,v8,v11]
def c1238 := leaf 5 0 [v92,v16,v2,v3,v8,v11]
def c1239 := leaf 5 0 [v112,v40,v16,v3,v8,v11]
def c1240 := leaf 5 0 [v40,v3,v16,v2,v8,v11]
def c1241 := leaf 5 0 [v3,v40,v16,v2,v8,v11]
def c1242 := leaf 5 1 [v93,v16,v2,v3,v11]
def c1243 := leaf 5 0 [v93,v40,v16,v2,v3,v11]
def c1244 := leaf 5 0 [v93,v8,v16,v2,v3,v11]
def c1245 := leaf 5 1 [v42,v16,v2,v3,v8]
def c1246 := leaf 5 0 [v42,v40,v16,v2,v3,v8]
def c1247 := leaf 5 0 [v42,v11,v16,v2,v3,v8]
def c1248 := leaf 5 0 [v3,v2,v40,v16,v8,v11]
def c1249 := leaf 5 0 [v62,v8,v40,v16,v3,v11]
def c1250 := leaf 5 0 [v26,v11,v40,v16,v3,v8]
def c1251 := leaf 5 0 [v63,v11,v40,v16,v3,v8]
def c1252 := leaf 5 0 [v27,v11,v40,v16,v2,v8]
def c1235 := node 5 1 [v40,v16,v2,v3,v8,v11] [c1236,c1237,c1238,c926,c1239,c1240,c1241,c1242,c1243,c1244,c1245,c1246,c1247,c1062,c1175,c992,c932,c1248,c968,c1066,c1249,c1250,c1251,c1252]
def c1253 := leaf 6 0 [v40,v16,v2,v3,v8,v11,v15]
def c1254 := leaf 6 0 [v40,v16,v2,v3,v8,v11,v14]
def c1255 := leaf 6 0 [v40,v16,v2,v3,v8,v11,v13]
def c1256 := leaf 6 0 [v40,v16,v2,v3,v8,v11,v12]
def c1257 := leaf 6 0 [v40,v16,v2,v3,v8,v10,v11]
def c1258 := leaf 6 0 [v40,v16,v2,v3,v8,v9,v11]
def c1259 := leaf 6 0 [v40,v16,v2,v3,v7,v8,v11]
def c1260 := leaf 6 0 [v40,v16,v2,v3,v6,v8,v11]
def c1261 := leaf 6 0 [v40,v16,v2,v3,v6,v7,v11]
def c1262 := leaf 6 0 [v40,v16,v2,v3,v5,v8,v11]
theorem b283 : excluded [v40,v16,v2,v3] [v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ [c1235,c1253,c1254,c1255,c1256,c1257,c1258,c1259,c1260,c1261,c1262]
def c1263 := leaf 6 0 [v40,v16,v2,v3,v4,v8,v11]
theorem b284 : excluded [v40,v16,v2,v3,v4] [v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ [c1263]
theorem b282 : excluded [v40,v16,v2,v3] [v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b283 b284
theorem b280 : excluded [v40,v16,v2] [v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b281 b282
theorem b268 : excluded [v40,v16] [v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b269 b280
theorem b287 : excluded [v40,v16,v1] [v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ []
def c1265 := leaf 5 1 [v92,v1,v3,v8,v11]
def c1266 := leaf 5 0 [v92,v40,v1,v3,v8,v11]
def c1267 := leaf 5 0 [v92,v16,v1,v3,v8,v11]
def c1268 := leaf 5 0 [v1,v40,v16,v3,v8,v11]
def c1269 := leaf 5 0 [v3,v40,v16,v1,v8,v11]
def c1270 := leaf 5 1 [v93,v16,v1,v3,v11]
def c1271 := leaf 5 0 [v93,v40,v16,v1,v3,v11]
def c1272 := leaf 5 0 [v93,v8,v16,v1,v3,v11]
def c1273 := leaf 5 0 [v42,v40,v16,v1,v3,v8]
def c1274 := leaf 5 0 [v65,v16,v40,v3,v8,v11]
def c1275 := leaf 5 0 [v66,v16,v40,v3,v8,v11]
def c1276 := leaf 5 0 [v1,v3,v40,v16,v8,v11]
def c1277 := leaf 5 0 [v3,v1,v40,v16,v8,v11]
def c1278 := leaf 5 0 [v67,v8,v40,v16,v3,v11]
def c1279 := leaf 5 0 [v68,v8,v40,v16,v3,v11]
def c1280 := leaf 5 0 [v69,v11,v40,v16,v3,v8]
def c1281 := leaf 5 0 [v70,v11,v40,v16,v3,v8]
def c1264 := node 5 1 [v40,v16,v1,v3,v8,v11] [c1265,c1266,c1267,c398,c963,c399,c1268,c404,c1269,c1270,c1271,c1272,c405,c1273,c407,c1274,c1275,c1276,c932,c1277,c968,c1278,c1279,c1280,c1281]
def c1282 := leaf 6 0 [v40,v16,v1,v3,v8,v11,v15]
def c1283 := leaf 6 0 [v40,v16,v1,v3,v8,v11,v14]
def c1284 := leaf 6 0 [v40,v16,v1,v3,v8,v11,v13]
def c1285 := leaf 6 0 [v40,v16,v1,v3,v8,v11,v12]
def c1286 := leaf 6 0 [v40,v16,v1,v3,v8,v10,v11]
def c1287 := leaf 6 0 [v40,v16,v1,v3,v8,v9,v11]
def c1288 := leaf 6 0 [v40,v16,v1,v3,v7,v8,v11]
def c1289 := leaf 6 0 [v40,v16,v1,v3,v6,v8,v11]
def c1290 := leaf 6 0 [v40,v16,v1,v3,v6,v7,v11]
def c1291 := leaf 6 0 [v40,v16,v1,v3,v5,v8,v11]
theorem b289 : excluded [v40,v16,v1,v3] [v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ [c1264,c1282,c1283,c1284,c1285,c1286,c1287,c1288,c1289,c1290,c1291]
def c1292 := leaf 6 0 [v40,v16,v1,v3,v4,v8,v11]
theorem b290 : excluded [v40,v16,v1,v3,v4] [v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ [c1292]
theorem b288 : excluded [v40,v16,v1,v3] [v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b289 b290
theorem b286 : excluded [v40,v16,v1] [v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b287 b288
theorem b292 : excluded [v40,v16,v1,v2] [v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ []
def c1293 := leaf 6 0 [v40,v16,v1,v2,v3,v8,v11]
theorem b294 : excluded [v40,v16,v1,v2,v3] [v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ [c1293]
theorem b295 : excluded [v40,v16,v1,v2,v3,v4] [v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ []
theorem b293 : excluded [v40,v16,v1,v2,v3] [v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b294 b295
theorem b291 : excluded [v40,v16,v1,v2] [v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b292 b293
theorem b285 : excluded [v40,v16,v1] [v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b286 b291
theorem b267 : excluded [v40,v16] [v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b268 b285
theorem b299 : excluded [v40,v16,v0] [v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ []
def c1295 := leaf 5 1 [v92,v0,v3,v8,v11]
def c1296 := leaf 5 0 [v92,v40,v0,v3,v8,v11]
def c1297 := leaf 5 0 [v92,v16,v0,v3,v8,v11]
def c1298 := leaf 5 0 [v0,v40,v16,v3,v8,v11]
def c1299 := leaf 5 0 [v3,v40,v16,v0,v8,v11]
def c1300 := leaf 5 1 [v93,v16,v0,v3,v11]
def c1301 := leaf 5 0 [v93,v40,v16,v0,v3,v11]
def c1302 := leaf 5 0 [v93,v8,v16,v0,v3,v11]
def c1303 := leaf 5 0 [v42,v40,v16,v0,v3,v8]
def c1304 := leaf 5 0 [v74,v16,v40,v3,v8,v11]
def c1305 := leaf 5 0 [v75,v16,v40,v3,v8,v11]
def c1306 := leaf 5 0 [v0,v3,v40,v16,v8,v11]
def c1307 := leaf 5 0 [v3,v0,v40,v16,v8,v11]
def c1308 := leaf 5 0 [v76,v8,v40,v16,v3,v11]
def c1309 := leaf 5 0 [v77,v8,v40,v16,v3,v11]
def c1310 := leaf 5 0 [v78,v11,v40,v16,v3,v8]
def c1311 := leaf 5 0 [v79,v11,v40,v16,v3,v8]
def c1294 := node 5 1 [v40,v16,v0,v3,v8,v11] [c1295,c1296,c1297,c398,c963,c460,c1298,c464,c1299,c1300,c1301,c1302,c465,c1303,c467,c1304,c1305,c1306,c932,c1307,c968,c1308,c1309,c1310,c1311]
def c1312 := leaf 6 0 [v40,v16,v0,v3,v8,v11,v15]
def c1313 := leaf 6 0 [v40,v16,v0,v3,v8,v11,v14]
def c1314 := leaf 6 0 [v40,v16,v0,v3,v8,v11,v13]
def c1315 := leaf 6 0 [v40,v16,v0,v3,v8,v11,v12]
def c1316 := leaf 6 0 [v40,v16,v0,v3,v8,v10,v11]
def c1317 := leaf 6 0 [v40,v16,v0,v3,v8,v9,v11]
def c1318 := leaf 6 0 [v40,v16,v0,v3,v7,v8,v11]
def c1319 := leaf 6 0 [v40,v16,v0,v3,v6,v8,v11]
def c1320 := leaf 6 0 [v40,v16,v0,v3,v6,v7,v11]
def c1321 := leaf 6 0 [v40,v16,v0,v3,v5,v8,v11]
theorem b301 : excluded [v40,v16,v0,v3] [v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ [c1294,c1312,c1313,c1314,c1315,c1316,c1317,c1318,c1319,c1320,c1321]
def c1322 := leaf 6 0 [v40,v16,v0,v3,v4,v8,v11]
theorem b302 : excluded [v40,v16,v0,v3,v4] [v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ [c1322]
theorem b300 : excluded [v40,v16,v0,v3] [v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b301 b302
theorem b298 : excluded [v40,v16,v0] [v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b299 b300
theorem b304 : excluded [v40,v16,v0,v2] [v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ []
def c1323 := leaf 6 0 [v40,v16,v0,v2,v3,v8,v11]
theorem b306 : excluded [v40,v16,v0,v2,v3] [v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ [c1323]
theorem b307 : excluded [v40,v16,v0,v2,v3,v4] [v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ []
theorem b305 : excluded [v40,v16,v0,v2,v3] [v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b306 b307
theorem b303 : excluded [v40,v16,v0,v2] [v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b304 b305
theorem b297 : excluded [v40,v16,v0] [v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b298 b303
def c1325 := leaf 5 0 [v38,v16,v0,v1,v8,v11]
def c1326 := leaf 5 1 [v92,v0,v1,v8,v11]
def c1327 := leaf 5 0 [v92,v40,v0,v1,v8,v11]
def c1328 := leaf 5 0 [v92,v16,v0,v1,v8,v11]
def c1329 := leaf 5 0 [v40,v0,v16,v1,v8,v11]
def c1330 := leaf 5 0 [v0,v40,v16,v1,v8,v11]
def c1331 := leaf 5 0 [v40,v1,v16,v0,v8,v11]
def c1332 := leaf 5 0 [v1,v40,v16,v0,v8,v11]
def c1333 := leaf 5 0 [v38,v8,v16,v0,v1,v11]
def c1334 := leaf 5 1 [v93,v16,v0,v1,v11]
def c1335 := leaf 5 0 [v93,v40,v16,v0,v1,v11]
def c1336 := leaf 5 0 [v93,v8,v16,v0,v1,v11]
def c1337 := leaf 5 0 [v38,v11,v16,v0,v1,v8]
def c1338 := leaf 5 1 [v42,v16,v0,v1,v8]
def c1339 := leaf 5 0 [v42,v40,v16,v0,v1,v8]
def c1340 := leaf 5 0 [v42,v11,v16,v0,v1,v8]
def c1324 := node 5 1 [v40,v16,v0,v1,v8,v11] [c1325,c1326,c1327,c1328,c1329,c556,c1330,c557,c1331,c562,c1332,c563,c1333,c1334,c1335,c1336,c1337,c1338,c1339,c1340,c932,c1307,c1277]
def c1341 := leaf 6 0 [v40,v16,v0,v1,v8,v11,v15]
def c1342 := leaf 6 0 [v40,v16,v0,v1,v8,v11,v14]
def c1343 := leaf 6 0 [v40,v16,v0,v1,v8,v11,v13]
def c1344 := leaf 6 0 [v40,v16,v0,v1,v8,v11,v12]
def c1345 := leaf 6 0 [v40,v16,v0,v1,v8,v10,v11]
def c1346 := leaf 6 0 [v40,v16,v0,v1,v8,v9,v11]
def c1347 := leaf 6 0 [v40,v16,v0,v1,v7,v8,v11]
def c1348 := leaf 6 0 [v40,v16,v0,v1,v6,v8,v11]
def c1349 := leaf 6 0 [v40,v16,v0,v1,v6,v7,v11]
def c1350 := leaf 6 0 [v40,v16,v0,v1,v5,v8,v11]
theorem b311 : excluded [v40,v16,v0,v1] [v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ [c1324,c1341,c1342,c1343,c1344,c1345,c1346,c1347,c1348,c1349,c1350]
def c1351 := leaf 6 0 [v40,v16,v0,v1,v4,v8,v11]
theorem b312 : excluded [v40,v16,v0,v1,v4] [v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ [c1351]
theorem b310 : excluded [v40,v16,v0,v1] [v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b311 b312
def c1353 := leaf 5 0 [v92,v0,v1,v3,v8,v11]
def c1354 := leaf 5 0 [v40,v16,v1,v3,v8,v11]
def c1355 := leaf 5 0 [v0,v16,v1,v3,v8,v11]
def c1356 := leaf 5 0 [v40,v16,v0,v3,v8,v11]
def c1357 := leaf 5 0 [v1,v16,v0,v3,v8,v11]
def c1358 := leaf 5 0 [v40,v16,v0,v1,v8,v11]
def c1359 := leaf 5 0 [v3,v16,v0,v1,v8,v11]
def c1360 := leaf 5 0 [v93,v16,v0,v1,v3,v11]
def c1361 := leaf 5 0 [v42,v16,v0,v1,v3,v8]
def c1362 := leaf 5 0 [v3,v40,v16,v3,v8,v11]
def c1352 := node 5 0 [v40,v16,v0,v1,v3,v8,v11] [c1353,c1354,c1355,c1356,c1357,c1358,c1359,c1360,c1361,c963,c1362,c1330,c1269,c1332,c1299]
theorem b314 : excluded [v40,v16,v0,v1,v3] [v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ [c1352]
theorem b315 : excluded [v40,v16,v0,v1,v3,v4] [v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ []
theorem b313 : excluded [v40,v16,v0,v1,v3] [v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b314 b315
theorem b309 : excluded [v40,v16,v0,v1] [v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b310 b313
def c1363 := leaf 6 0 [v40,v16,v0,v1,v2,v8,v11]
theorem b318 : excluded [v40,v16,v0,v1,v2] [v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ [c1363]
theorem b319 : excluded [v40,v16,v0,v1,v2,v4] [v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ []
theorem b317 : excluded [v40,v16,v0,v1,v2] [v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b318 b319
theorem b320 : excluded [v40,v16,v0,v1,v2,v3] [v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ []
theorem b316 : excluded [v40,v16,v0,v1,v2] [v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b317 b320
theorem b308 : excluded [v40,v16,v0,v1] [v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b309 b316
theorem b296 : excluded [v40,v16,v0] [v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b297 b308
theorem b266 : excluded [v40,v16] [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b267 b296
theorem b264 : excluded [v40] [v16,v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b265 b266
theorem b326 : excluded [v40,v83] [v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ []
def c1364 := leaf 6 1 [v40,v83,v3,v6,v7,v11]
def c1365 := leaf 6 0 [v40,v83,v3,v6,v7,v11,v15]
def c1366 := leaf 6 0 [v40,v83,v3,v6,v7,v11,v14]
def c1367 := leaf 6 0 [v40,v83,v3,v6,v7,v11,v13]
def c1368 := leaf 6 0 [v40,v83,v3,v6,v7,v11,v12]
def c1369 := leaf 6 0 [v40,v83,v3,v6,v7,v10,v11]
def c1370 := leaf 6 0 [v40,v83,v3,v6,v7,v9,v11]
def c1371 := leaf 6 0 [v40,v83,v3,v6,v7,v8,v11]
def c1373 := leaf 5 1 [v113,v3,v5,v8,v11]
def c1374 := leaf 5 0 [v113,v40,v3,v5,v8,v11]
def c1375 := leaf 5 0 [v113,v83,v3,v5,v8,v11]
def c1376 := leaf 5 0 [v40,v3,v83,v5,v8,v11]
def c1377 := leaf 5 0 [v3,v40,v83,v5,v8,v11]
def c1378 := leaf 5 0 [v108,v40,v83,v3,v8,v11]
def c1379 := leaf 5 1 [v93,v83,v3,v5,v11]
def c1380 := leaf 5 0 [v93,v40,v83,v3,v5,v11]
def c1381 := leaf 5 0 [v93,v8,v83,v3,v5,v11]
def c1382 := leaf 5 1 [v42,v83,v3,v5,v8]
def c1383 := leaf 5 0 [v42,v40,v83,v3,v5,v8]
def c1384 := leaf 5 0 [v42,v11,v83,v3,v5,v8]
def c1385 := leaf 5 0 [v83,v5,v40,v3,v8,v11]
def c1386 := leaf 5 0 [v5,v83,v40,v3,v8,v11]
def c1387 := leaf 5 0 [v84,v11,v40,v3,v5,v8]
def c1388 := leaf 5 0 [v18,v3,v40,v83,v8,v11]
def c1389 := leaf 5 0 [v27,v11,v40,v83,v5,v8]
def c1390 := leaf 5 0 [v19,v8,v40,v83,v3,v11]
def c1391 := leaf 5 0 [v60,v11,v40,v83,v3,v8]
def c1372 := node 5 1 [v40,v83,v3,v5,v8,v11] [c1373,c1374,c1375,c1376,c1377,c1378,c1379,c1380,c1381,c1382,c1383,c1384,c1171,c1385,c1386,c1176,c1387,c1388,c1389,c1390,c1391]
def c1392 := leaf 6 0 [v40,v83,v3,v5,v8,v11,v15]
def c1393 := leaf 6 0 [v40,v83,v3,v5,v8,v11,v14]
def c1394 := leaf 6 0 [v40,v83,v3,v5,v8,v11,v13]
def c1395 := leaf 6 0 [v40,v83,v3,v5,v8,v11,v12]
def c1396 := leaf 6 0 [v40,v83,v3,v5,v8,v10,v11]
def c1397 := leaf 6 0 [v40,v83,v3,v5,v8,v9,v11]
def c1398 := leaf 6 0 [v40,v83,v3,v5,v7,v8,v11]
def c1399 := leaf 6 0 [v40,v83,v3,v5,v6,v8,v11]
def c1400 := leaf 6 0 [v40,v83,v3,v5,v6,v7,v11]
theorem b328 : excluded [v40,v83,v3] [v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ [c1364,c1365,c1366,c1367,c1368,c1369,c1370,c1371,c1372,c1392,c1393,c1394,c1395,c1396,c1397,c1398,c1399,c1400]
def c1401 := leaf 6 0 [v40,v83,v3,v4,v6,v7,v11]
def c1402 := leaf 6 0 [v40,v83,v3,v4,v5,v8,v11]
theorem b329 : excluded [v40,v83,v3,v4] [v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ [c1401,c1402]
theorem b327 : excluded [v40,v83,v3] [v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b328 b329
theorem b325 : excluded [v40,v83] [v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b326 b327
theorem b331 : excluded [v40,v83,v2] [v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ []
def c1403 := leaf 6 0 [v40,v83,v2,v3,v6,v7,v11]
def c1404 := leaf 6 0 [v40,v83,v2,v3,v5,v8,v11]
theorem b333 : excluded [v40,v83,v2,v3] [v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ [c1403,c1404]
theorem b334 : excluded [v40,v83,v2,v3,v4] [v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ []
theorem b332 : excluded [v40,v83,v2,v3] [v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b333 b334
theorem b330 : excluded [v40,v83,v2] [v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b331 b332
theorem b324 : excluded [v40,v83] [v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b325 b330
theorem b337 : excluded [v40,v83,v1] [v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ []
def c1405 := leaf 6 0 [v40,v83,v1,v3,v6,v7,v11]
def c1406 := leaf 6 0 [v40,v83,v1,v3,v5,v8,v11]
theorem b339 : excluded [v40,v83,v1,v3] [v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ [c1405,c1406]
theorem b340 : excluded [v40,v83,v1,v3,v4] [v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ []
theorem b338 : excluded [v40,v83,v1,v3] [v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b339 b340
theorem b336 : excluded [v40,v83,v1] [v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b337 b338
theorem b341 : excluded [v40,v83,v1,v2] [v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ []
theorem b335 : excluded [v40,v83,v1] [v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b336 b341
theorem b323 : excluded [v40,v83] [v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b324 b335
theorem b345 : excluded [v40,v83,v0] [v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ []
def c1407 := leaf 6 0 [v40,v83,v0,v3,v6,v7,v11]
def c1408 := leaf 6 0 [v40,v83,v0,v3,v5,v8,v11]
theorem b347 : excluded [v40,v83,v0,v3] [v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ [c1407,c1408]
theorem b348 : excluded [v40,v83,v0,v3,v4] [v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ []
theorem b346 : excluded [v40,v83,v0,v3] [v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b347 b348
theorem b344 : excluded [v40,v83,v0] [v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b345 b346
theorem b349 : excluded [v40,v83,v0,v2] [v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ []
theorem b343 : excluded [v40,v83,v0] [v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b344 b349
def c1409 := leaf 6 0 [v40,v83,v0,v1,v6,v7,v11]
def c1410 := leaf 6 0 [v40,v83,v0,v1,v5,v8,v11]
theorem b353 : excluded [v40,v83,v0,v1] [v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ [c1409,c1410]
theorem b354 : excluded [v40,v83,v0,v1,v4] [v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ []
theorem b352 : excluded [v40,v83,v0,v1] [v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b353 b354
theorem b355 : excluded [v40,v83,v0,v1,v3] [v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ []
theorem b351 : excluded [v40,v83,v0,v1] [v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b352 b355
theorem b356 : excluded [v40,v83,v0,v1,v2] [v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ []
theorem b350 : excluded [v40,v83,v0,v1] [v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b351 b356
theorem b342 : excluded [v40,v83,v0] [v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b343 b350
theorem b322 : excluded [v40,v83] [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b323 b342
theorem b361 : excluded [v40,v83,v16] [v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ []
def c1412 := leaf 5 1 [v113,v16,v3,v8,v11]
def c1413 := leaf 5 0 [v113,v40,v16,v3,v8,v11]
def c1414 := leaf 5 0 [v113,v83,v16,v3,v8,v11]
def c1415 := leaf 5 1 [v92,v83,v3,v8,v11]
def c1416 := leaf 5 0 [v92,v40,v83,v3,v8,v11]
def c1417 := leaf 5 0 [v92,v16,v83,v3,v8,v11]
def c1418 := leaf 5 0 [v3,v40,v83,v16,v8,v11]
def c1419 := leaf 5 1 [v93,v83,v16,v3,v11]
def c1420 := leaf 5 0 [v93,v40,v83,v16,v3,v11]
def c1421 := leaf 5 0 [v93,v8,v83,v16,v3,v11]
def c1422 := leaf 5 0 [v42,v40,v83,v16,v3,v8]
def c1423 := leaf 5 0 [v83,v16,v40,v3,v8,v11]
def c1424 := leaf 5 0 [v16,v83,v40,v3,v8,v11]
def c1425 := leaf 5 0 [v17,v3,v40,v16,v8,v11]
def c1426 := leaf 5 0 [v85,v3,v40,v16,v8,v11]
def c1427 := leaf 5 0 [v86,v8,v40,v16,v3,v11]
def c1428 := leaf 5 0 [v20,v8,v40,v16,v3,v11]
def c1429 := leaf 5 0 [v21,v11,v40,v16,v3,v8]
def c1430 := leaf 5 0 [v84,v11,v40,v16,v3,v8]
def c1431 := leaf 5 0 [v22,v11,v40,v83,v3,v8]
def c1411 := node 5 1 [v40,v83,v16,v3,v8,v11] [c926,c1412,c1413,c1414,c1415,c1416,c1417,c725,c1418,c1419,c1420,c1421,c726,c1422,c728,c1423,c1172,c1424,c1173,c1425,c1426,c1427,c1428,c1429,c1430,c1388,c1390,c1431]
def c1432 := leaf 6 0 [v40,v83,v16,v3,v8,v11,v15]
def c1433 := leaf 6 0 [v40,v83,v16,v3,v8,v11,v14]
def c1434 := leaf 6 0 [v40,v83,v16,v3,v8,v11,v13]
def c1436 := leaf 5 0 [v113,v16,v3,v8,v11,v12]
def c1437 := leaf 5 0 [v92,v83,v3,v8,v11,v12]
def c1438 := leaf 5 0 [v3,v83,v16,v8,v11,v12]
def c1439 := leaf 5 0 [v93,v83,v16,v3,v11,v12]
def c1440 := leaf 5 0 [v42,v83,v16,v3,v8,v12]
def c1441 := leaf 5 0 [v40,v83,v16,v3,v8,v11]
def c1442 := leaf 5 0 [v12,v83,v16,v3,v8,v11]
def c1443 := leaf 5 0 [v20,v40,v16,v3,v11,v12]
def c1444 := leaf 5 0 [v86,v40,v16,v3,v8,v11]
def c1445 := leaf 5 0 [v23,v40,v16,v3,v8,v11]
def c1446 := leaf 5 0 [v19,v40,v83,v3,v8,v11]
def c1447 := leaf 5 0 [v8,v40,v83,v16,v3,v11]
def c1435 := node 5 0 [v40,v83,v16,v3,v8,v11,v12] [c116,c1436,c1437,c1438,c1439,c1440,c1441,c1442,c1196,c1443,c1444,c1445,c1446,c1447]
def c1448 := leaf 6 0 [v40,v83,v16,v3,v8,v10,v11]
def c1449 := leaf 6 0 [v40,v83,v16,v3,v8,v9,v11]
def c1450 := leaf 6 0 [v40,v83,v16,v3,v7,v8,v11]
def c1451 := leaf 6 0 [v40,v83,v16,v3,v6,v8,v11]
def c1452 := leaf 6 0 [v40,v83,v16,v3,v6,v7,v11]
def c1453 := leaf 6 0 [v40,v83,v16,v3,v5,v8,v11]
theorem b363 : excluded [v40,v83,v16,v3] [v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ [c1411,c1432,c1433,c1434,c1435,c1448,c1449,c1450,c1451,c1452,c1453]
def c1454 := leaf 6 0 [v40,v83,v16,v3,v4,v8,v11]
theorem b364 : excluded [v40,v83,v16,v3,v4] [v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ [c1454]
theorem b362 : excluded [v40,v83,v16,v3] [v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b363 b364
theorem b360 : excluded [v40,v83,v16] [v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b361 b362
theorem b366 : excluded [v40,v83,v16,v2] [v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ []
def c1455 := leaf 6 0 [v40,v83,v16,v2,v3,v8,v11]
theorem b368 : excluded [v40,v83,v16,v2,v3] [v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ [c1455]
theorem b369 : excluded [v40,v83,v16,v2,v3,v4] [v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ []
theorem b367 : excluded [v40,v83,v16,v2,v3] [v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b368 b369
theorem b365 : excluded [v40,v83,v16,v2] [v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b366 b367
theorem b359 : excluded [v40,v83,v16] [v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b360 b365
theorem b372 : excluded [v40,v83,v16,v1] [v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ []
def c1456 := leaf 6 0 [v40,v83,v16,v1,v3,v8,v11]
theorem b374 : excluded [v40,v83,v16,v1,v3] [v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ [c1456]
theorem b375 : excluded [v40,v83,v16,v1,v3,v4] [v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ []
theorem b373 : excluded [v40,v83,v16,v1,v3] [v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b374 b375
theorem b371 : excluded [v40,v83,v16,v1] [v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b372 b373
theorem b376 : excluded [v40,v83,v16,v1,v2] [v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ []
theorem b370 : excluded [v40,v83,v16,v1] [v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b371 b376
theorem b358 : excluded [v40,v83,v16] [v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b359 b370
theorem b380 : excluded [v40,v83,v16,v0] [v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ []
def c1457 := leaf 6 0 [v40,v83,v16,v0,v3,v8,v11]
theorem b382 : excluded [v40,v83,v16,v0,v3] [v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ [c1457]
theorem b383 : excluded [v40,v83,v16,v0,v3,v4] [v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ []
theorem b381 : excluded [v40,v83,v16,v0,v3] [v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b382 b383
theorem b379 : excluded [v40,v83,v16,v0] [v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b380 b381
theorem b384 : excluded [v40,v83,v16,v0,v2] [v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ []
theorem b378 : excluded [v40,v83,v16,v0] [v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b379 b384
def c1458 := leaf 6 0 [v40,v83,v16,v0,v1,v8,v11]
theorem b388 : excluded [v40,v83,v16,v0,v1] [v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ [c1458]
theorem b389 : excluded [v40,v83,v16,v0,v1,v4] [v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ []
theorem b387 : excluded [v40,v83,v16,v0,v1] [v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b388 b389
theorem b390 : excluded [v40,v83,v16,v0,v1,v3] [v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ []
theorem b386 : excluded [v40,v83,v16,v0,v1] [v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b387 b390
theorem b391 : excluded [v40,v83,v16,v0,v1,v2] [v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ []
theorem b385 : excluded [v40,v83,v16,v0,v1] [v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b386 b391
theorem b377 : excluded [v40,v83,v16,v0] [v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b378 b385
theorem b357 : excluded [v40,v83,v16] [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b358 b377
theorem b321 : excluded [v40,v83] [v16,v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b322 b357
theorem b263 : excluded [v40] [v83,v16,v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b264 b321
theorem b394 : excluded [v40,v88] [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ []
theorem b399 : excluded [v40,v88,v16] [v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ []
def c1460 := leaf 5 1 [v114,v16,v3,v8,v11]
def c1461 := leaf 5 0 [v114,v40,v16,v3,v8,v11]
def c1462 := leaf 5 0 [v114,v88,v16,v3,v8,v11]
def c1463 := leaf 5 1 [v92,v88,v3,v8,v11]
def c1464 := leaf 5 0 [v92,v40,v88,v3,v8,v11]
def c1465 := leaf 5 0 [v92,v16,v88,v3,v8,v11]
def c1466 := leaf 5 0 [v3,v40,v88,v16,v8,v11]
def c1467 := leaf 5 1 [v93,v88,v16,v3,v11]
def c1468 := leaf 5 0 [v93,v40,v88,v16,v3,v11]
def c1469 := leaf 5 0 [v93,v8,v88,v16,v3,v11]
def c1470 := leaf 5 0 [v42,v40,v88,v16,v3,v8]
def c1471 := leaf 5 0 [v88,v16,v40,v3,v8,v11]
def c1472 := leaf 5 0 [v16,v88,v40,v3,v8,v11]
def c1473 := leaf 5 1 [v89,v40,v16,v8,v11]
def c1474 := leaf 5 0 [v89,v88,v40,v16,v8,v11]
def c1475 := leaf 5 0 [v89,v3,v40,v16,v8,v11]
def c1476 := leaf 5 0 [v88,v8,v40,v16,v3,v11]
def c1477 := leaf 5 0 [v8,v88,v40,v16,v3,v11]
def c1478 := leaf 5 0 [v38,v11,v40,v16,v3,v8]
def c1479 := leaf 5 1 [v90,v40,v16,v3,v8]
def c1480 := leaf 5 0 [v90,v88,v40,v16,v3,v8]
def c1481 := leaf 5 0 [v90,v11,v40,v16,v3,v8]
def c1459 := node 5 1 [v40,v88,v16,v3,v8,v11] [c926,c1460,c1461,c1462,c1463,c1464,c1465,c807,c1466,c1467,c1468,c1469,c808,c1470,c810,c1471,c1172,c1472,c1173,c1087,c1473,c1474,c1475,c1476,c1038,c1477,c1039,c1478,c1479,c1480,c1481]
def c1483 := leaf 5 0 [v114,v16,v3,v8,v11,v15]
def c1484 := leaf 5 0 [v92,v88,v3,v8,v11,v15]
def c1485 := leaf 5 0 [v93,v88,v16,v3,v11,v15]
def c1486 := leaf 5 0 [v42,v88,v16,v3,v8,v15]
def c1487 := leaf 5 0 [v40,v88,v16,v3,v8,v11]
def c1488 := leaf 5 0 [v16,v40,v3,v8,v11,v15]
def c1489 := leaf 5 0 [v89,v40,v16,v8,v11,v15]
def c1490 := leaf 5 0 [v8,v40,v16,v3,v11,v15]
def c1491 := leaf 5 0 [v90,v40,v16,v3,v8,v15]
def c1492 := leaf 5 0 [v115,v40,v16,v3,v8,v11]
def c1493 := leaf 5 0 [v11,v40,v88,v16,v3,v8]
def c1482 := node 5 0 [v40,v88,v16,v3,v8,v11,v15] [c1483,c1484,c1485,c1486,c1487,c1488,c1489,c1490,c1491,c926,c1492,c1466,c1493]
def c1494 := leaf 6 0 [v40,v88,v16,v3,v8,v11,v14]
def c1495 := leaf 6 0 [v40,v88,v16,v3,v8,v11,v13]
def c1497 := leaf 5 0 [v114,v16,v3,v8,v11,v12]
def c1498 := leaf 5 0 [v92,v88,v3,v8,v11,v12]
def c1499 := leaf 5 0 [v3,v88,v16,v8,v11,v12]
def c1500 := leaf 5 0 [v93,v88,v16,v3,v11,v12]
def c1501 := leaf 5 0 [v42,v88,v16,v3,v8,v12]
def c1502 := leaf 5 0 [v89,v40,v16,v8,v11,v12]
def c1503 := leaf 5 0 [v8,v40,v16,v3,v11,v12]
def c1504 := leaf 5 0 [v90,v40,v16,v3,v8,v12]
def c1505 := leaf 5 0 [v88,v40,v16,v3,v8,v11]
def c1506 := leaf 5 0 [v8,v40,v88,v16,v3,v11]
def c1496 := node 5 0 [v40,v88,v16,v3,v8,v11,v12] [c116,c1497,c1498,c1499,c1500,c1501,c1487,c778,c1196,c1502,c1503,c1504,c1505,c1030,c1506]
def c1508 := leaf 5 0 [v114,v16,v3,v8,v10,v11]
def c1509 := leaf 5 0 [v92,v88,v3,v8,v10,v11]
def c1510 := leaf 5 0 [v3,v88,v16,v8,v10,v11]
def c1511 := leaf 5 0 [v93,v88,v16,v3,v10,v11]
def c1512 := leaf 5 0 [v10,v88,v16,v3,v8,v11]
def c1513 := leaf 5 0 [v42,v88,v16,v3,v8,v10]
def c1514 := leaf 5 0 [v16,v40,v3,v8,v10,v11]
def c1515 := leaf 5 0 [v89,v40,v16,v8,v10,v11]
def c1516 := leaf 5 0 [v8,v40,v16,v3,v10,v11]
def c1517 := leaf 5 0 [v91,v40,v16,v3,v8,v11]
def c1518 := leaf 5 0 [v90,v40,v16,v3,v8,v10]
def c1507 := node 5 0 [v40,v88,v16,v3,v8,v10,v11] [c1048,c1508,c1509,c1510,c1511,c1487,c1512,c1513,c1514,c1515,c1516,c926,c1517,c1518,c1470]
def c1519 := leaf 6 0 [v40,v88,v16,v3,v8,v9,v11]
def c1520 := leaf 6 0 [v40,v88,v16,v3,v7,v8,v11]
def c1521 := leaf 6 0 [v40,v88,v16,v3,v6,v8,v11]
def c1522 := leaf 6 0 [v40,v88,v16,v3,v6,v7,v11]
def c1523 := leaf 6 0 [v40,v88,v16,v3,v5,v8,v11]
theorem b401 : excluded [v40,v88,v16,v3] [v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ [c1459,c1482,c1494,c1495,c1496,c1507,c1519,c1520,c1521,c1522,c1523]
def c1524 := leaf 6 0 [v40,v88,v16,v3,v4,v8,v11]
theorem b402 : excluded [v40,v88,v16,v3,v4] [v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ [c1524]
theorem b400 : excluded [v40,v88,v16,v3] [v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b401 b402
theorem b398 : excluded [v40,v88,v16] [v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b399 b400
theorem b404 : excluded [v40,v88,v16,v2] [v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ []
def c1525 := leaf 6 0 [v40,v88,v16,v2,v3,v8,v11]
theorem b406 : excluded [v40,v88,v16,v2,v3] [v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ [c1525]
theorem b407 : excluded [v40,v88,v16,v2,v3,v4] [v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ []
theorem b405 : excluded [v40,v88,v16,v2,v3] [v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b406 b407
theorem b403 : excluded [v40,v88,v16,v2] [v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b404 b405
theorem b397 : excluded [v40,v88,v16] [v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b398 b403
theorem b410 : excluded [v40,v88,v16,v1] [v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ []
def c1527 := leaf 5 0 [v114,v16,v1,v3,v8,v11]
def c1528 := leaf 5 0 [v92,v88,v1,v3,v8,v11]
def c1529 := leaf 5 0 [v93,v88,v16,v1,v3,v11]
def c1530 := leaf 5 0 [v42,v88,v16,v1,v3,v8]
def c1531 := leaf 5 0 [v16,v40,v1,v3,v8,v11]
def c1532 := leaf 5 0 [v116,v40,v16,v3,v8,v11]
def c1533 := leaf 5 0 [v89,v40,v16,v1,v8,v11]
def c1534 := leaf 5 0 [v8,v40,v16,v1,v3,v11]
def c1535 := leaf 5 0 [v90,v40,v16,v1,v3,v8]
def c1526 := node 5 0 [v40,v88,v16,v1,v3,v8,v11] [c1527,c1528,c1487,c1529,c1530,c1531,c926,c1532,c1533,c1534,c1535,c1466]
theorem b412 : excluded [v40,v88,v16,v1,v3] [v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ [c1526]
theorem b413 : excluded [v40,v88,v16,v1,v3,v4] [v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ []
theorem b411 : excluded [v40,v88,v16,v1,v3] [v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b412 b413
theorem b409 : excluded [v40,v88,v16,v1] [v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b410 b411
theorem b414 : excluded [v40,v88,v16,v1,v2] [v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ []
theorem b408 : excluded [v40,v88,v16,v1] [v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b409 b414
theorem b396 : excluded [v40,v88,v16] [v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b397 b408
theorem b418 : excluded [v40,v88,v16,v0] [v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ []
def c1537 := leaf 5 0 [v114,v16,v0,v3,v8,v11]
def c1538 := leaf 5 0 [v92,v88,v0,v3,v8,v11]
def c1539 := leaf 5 0 [v93,v88,v16,v0,v3,v11]
def c1540 := leaf 5 0 [v42,v88,v16,v0,v3,v8]
def c1541 := leaf 5 0 [v16,v40,v0,v3,v8,v11]
def c1542 := leaf 5 0 [v117,v40,v16,v3,v8,v11]
def c1543 := leaf 5 0 [v89,v40,v16,v0,v8,v11]
def c1544 := leaf 5 0 [v8,v40,v16,v0,v3,v11]
def c1545 := leaf 5 0 [v90,v40,v16,v0,v3,v8]
def c1536 := node 5 0 [v40,v88,v16,v0,v3,v8,v11] [c1537,c1538,c1487,c1539,c1540,c1541,c926,c1542,c1543,c1544,c1545,c1466]
theorem b420 : excluded [v40,v88,v16,v0,v3] [v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ [c1536]
theorem b421 : excluded [v40,v88,v16,v0,v3,v4] [v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ []
theorem b419 : excluded [v40,v88,v16,v0,v3] [v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b420 b421
theorem b417 : excluded [v40,v88,v16,v0] [v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b418 b419
theorem b422 : excluded [v40,v88,v16,v0,v2] [v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ []
theorem b416 : excluded [v40,v88,v16,v0] [v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b417 b422
def c1546 := leaf 6 0 [v40,v88,v16,v0,v1,v8,v11]
theorem b426 : excluded [v40,v88,v16,v0,v1] [v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ [c1546]
theorem b427 : excluded [v40,v88,v16,v0,v1,v4] [v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ []
theorem b425 : excluded [v40,v88,v16,v0,v1] [v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b426 b427
theorem b428 : excluded [v40,v88,v16,v0,v1,v3] [v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ []
theorem b424 : excluded [v40,v88,v16,v0,v1] [v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b425 b428
theorem b429 : excluded [v40,v88,v16,v0,v1,v2] [v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ []
theorem b423 : excluded [v40,v88,v16,v0,v1] [v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b424 b429
theorem b415 : excluded [v40,v88,v16,v0] [v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b416 b423
theorem b395 : excluded [v40,v88,v16] [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b396 b415
theorem b393 : excluded [v40,v88] [v16,v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b394 b395
theorem b435 : excluded [v40,v88,v83] [v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ []
def c1548 := leaf 5 1 [v114,v83,v3,v8,v11]
def c1549 := leaf 5 0 [v114,v40,v83,v3,v8,v11]
def c1550 := leaf 5 0 [v114,v88,v83,v3,v8,v11]
def c1551 := leaf 5 1 [v113,v88,v3,v8,v11]
def c1552 := leaf 5 0 [v113,v40,v88,v3,v8,v11]
def c1553 := leaf 5 0 [v113,v83,v88,v3,v8,v11]
def c1554 := leaf 5 0 [v3,v40,v88,v83,v8,v11]
def c1555 := leaf 5 1 [v93,v88,v83,v3,v11]
def c1556 := leaf 5 0 [v93,v40,v88,v83,v3,v11]
def c1557 := leaf 5 0 [v93,v8,v88,v83,v3,v11]
def c1558 := leaf 5 0 [v42,v40,v88,v83,v3,v8]
def c1559 := leaf 5 1 [v89,v40,v83,v8,v11]
def c1560 := leaf 5 0 [v89,v88,v40,v83,v8,v11]
def c1561 := leaf 5 0 [v89,v3,v40,v83,v8,v11]
def c1562 := leaf 5 0 [v88,v8,v40,v83,v3,v11]
def c1563 := leaf 5 0 [v8,v88,v40,v83,v3,v11]
def c1564 := leaf 5 1 [v90,v40,v83,v3,v8]
def c1565 := leaf 5 0 [v90,v88,v40,v83,v3,v8]
def c1566 := leaf 5 0 [v90,v11,v40,v83,v3,v8]
def c1547 := node 5 1 [v40,v88,v83,v3,v8,v11] [c1548,c1549,c1550,c1551,c1552,c1553,c882,c1554,c1555,c1556,c1557,c883,c1558,c885,c1172,c1472,c1424,c1559,c1560,c1561,c1562,c1563,c1564,c1565,c1566]
def c1567 := leaf 6 0 [v40,v88,v83,v3,v8,v11,v15]
def c1568 := leaf 6 0 [v40,v88,v83,v3,v8,v11,v14]
def c1569 := leaf 6 0 [v40,v88,v83,v3,v8,v11,v13]
def c1570 := leaf 6 0 [v40,v88,v83,v3,v8,v11,v12]
def c1571 := leaf 6 0 [v40,v88,v83,v3,v8,v10,v11]
def c1572 := leaf 6 0 [v40,v88,v83,v3,v8,v9,v11]
def c1573 := leaf 6 0 [v40,v88,v83,v3,v7,v8,v11]
def c1574 := leaf 6 0 [v40,v88,v83,v3,v6,v8,v11]
def c1575 := leaf 6 0 [v40,v88,v83,v3,v6,v7,v11]
def c1576 := leaf 6 0 [v40,v88,v83,v3,v5,v8,v11]
theorem b437 : excluded [v40,v88,v83,v3] [v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ [c1547,c1567,c1568,c1569,c1570,c1571,c1572,c1573,c1574,c1575,c1576]
def c1577 := leaf 6 0 [v40,v88,v83,v3,v4,v8,v11]
theorem b438 : excluded [v40,v88,v83,v3,v4] [v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ [c1577]
theorem b436 : excluded [v40,v88,v83,v3] [v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b437 b438
theorem b434 : excluded [v40,v88,v83] [v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b435 b436
theorem b440 : excluded [v40,v88,v83,v2] [v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ []
def c1578 := leaf 6 0 [v40,v88,v83,v2,v3,v8,v11]
theorem b442 : excluded [v40,v88,v83,v2,v3] [v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ [c1578]
theorem b443 : excluded [v40,v88,v83,v2,v3,v4] [v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ []
theorem b441 : excluded [v40,v88,v83,v2,v3] [v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b442 b443
theorem b439 : excluded [v40,v88,v83,v2] [v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b440 b441
theorem b433 : excluded [v40,v88,v83] [v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b434 b439
theorem b446 : excluded [v40,v88,v83,v1] [v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ []
def c1579 := leaf 6 0 [v40,v88,v83,v1,v3,v8,v11]
theorem b448 : excluded [v40,v88,v83,v1,v3] [v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ [c1579]
theorem b449 : excluded [v40,v88,v83,v1,v3,v4] [v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ []
theorem b447 : excluded [v40,v88,v83,v1,v3] [v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b448 b449
theorem b445 : excluded [v40,v88,v83,v1] [v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b446 b447
theorem b450 : excluded [v40,v88,v83,v1,v2] [v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ []
theorem b444 : excluded [v40,v88,v83,v1] [v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b445 b450
theorem b432 : excluded [v40,v88,v83] [v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b433 b444
theorem b454 : excluded [v40,v88,v83,v0] [v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ []
def c1580 := leaf 6 0 [v40,v88,v83,v0,v3,v8,v11]
theorem b456 : excluded [v40,v88,v83,v0,v3] [v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ [c1580]
theorem b457 : excluded [v40,v88,v83,v0,v3,v4] [v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ []
theorem b455 : excluded [v40,v88,v83,v0,v3] [v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b456 b457
theorem b453 : excluded [v40,v88,v83,v0] [v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b454 b455
theorem b458 : excluded [v40,v88,v83,v0,v2] [v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ []
theorem b452 : excluded [v40,v88,v83,v0] [v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b453 b458
def c1581 := leaf 6 0 [v40,v88,v83,v0,v1,v8,v11]
theorem b462 : excluded [v40,v88,v83,v0,v1] [v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ [c1581]
theorem b463 : excluded [v40,v88,v83,v0,v1,v4] [v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ []
theorem b461 : excluded [v40,v88,v83,v0,v1] [v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b462 b463
theorem b464 : excluded [v40,v88,v83,v0,v1,v3] [v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ []
theorem b460 : excluded [v40,v88,v83,v0,v1] [v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b461 b464
theorem b465 : excluded [v40,v88,v83,v0,v1,v2] [v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ []
theorem b459 : excluded [v40,v88,v83,v0,v1] [v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b460 b465
theorem b451 : excluded [v40,v88,v83,v0] [v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b452 b459
theorem b431 : excluded [v40,v88,v83] [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b432 b451
theorem b470 : excluded [v40,v88,v83,v16] [v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ []
def c1583 := leaf 5 0 [v114,v83,v16,v3,v8,v11]
def c1584 := leaf 5 0 [v113,v88,v16,v3,v8,v11]
def c1585 := leaf 5 0 [v92,v88,v83,v3,v8,v11]
def c1586 := leaf 5 0 [v93,v88,v83,v16,v3,v11]
def c1587 := leaf 5 0 [v42,v88,v83,v16,v3,v8]
def c1588 := leaf 5 0 [v16,v40,v16,v3,v8,v11]
def c1589 := leaf 5 0 [v88,v40,v83,v3,v8,v11]
def c1590 := leaf 5 0 [v16,v40,v83,v3,v8,v11]
def c1591 := leaf 5 0 [v89,v40,v83,v16,v8,v11]
def c1592 := leaf 5 0 [v90,v40,v83,v16,v3,v8]
def c1593 := leaf 5 0 [v83,v40,v88,v3,v8,v11]
def c1594 := leaf 5 0 [v16,v40,v88,v3,v8,v11]
def c1582 := node 5 0 [v40,v88,v83,v16,v3,v8,v11] [c1583,c1584,c1585,c1586,c1587,c926,c1588,c1589,c1590,c1591,c1447,c1592,c1593,c1594]
theorem b472 : excluded [v40,v88,v83,v16,v3] [v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ [c1582]
theorem b473 : excluded [v40,v88,v83,v16,v3,v4] [v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ []
theorem b471 : excluded [v40,v88,v83,v16,v3] [v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b472 b473
theorem b469 : excluded [v40,v88,v83,v16] [v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b470 b471
theorem b474 : excluded [v40,v88,v83,v16,v2] [v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ []
theorem b468 : excluded [v40,v88,v83,v16] [v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b469 b474
theorem b475 : excluded [v40,v88,v83,v16,v1] [v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ []
theorem b467 : excluded [v40,v88,v83,v16] [v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b468 b475
theorem b476 : excluded [v40,v88,v83,v16,v0] [v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := block _ _ []
theorem b466 : excluded [v40,v88,v83,v16] [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b467 b476
theorem b430 : excluded [v40,v88,v83] [v16,v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b431 b466
theorem b392 : excluded [v40,v88] [v83,v16,v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b393 b430
theorem b262 : excluded [v40] [v88,v83,v16,v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b263 b392
theorem b0 : excluded [] [v40,v88,v83,v16,v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15] := splitExcluded _ _ _ b1 b262
def bank : List W := [v40,v88,v83,v16,v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15]
theorem unsat : ¬ build basicOps goal 6 bank.toFinset := impossible (by decide +kernel) b0
namespace Full
abbrev X := BitVec 308
open PEqualNP.CircuitLowerBounds
def possible (w : List X) (z : X) : Bool :=
  z == 0 || z == BitVec.allOnes 308 || w.any (fun u => z == u ||
    w.any (fun v => z == (u &&& v) || z == (u ||| v)))

def bit (k : Fin 308) (z : X) : Bool := z[k.val]

theorem read_bit (w : List X) (i : ℕ) (k : Fin 308) :
    (w.map (bit k)).getD i false = bit k (w.getD i 0) := by
  by_cases h : i < w.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_none (Nat.le_of_not_gt h), bit]

theorem read_wire (w : List X) (i : ℕ) : w.getD i 0 = 0 ∨ w.getD i 0 ∈ w := by
  by_cases h : i < w.length
  · exact Or.inr (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h])
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_gt h)]

theorem atom {ws : List X} {x : X} (hx : x = 0 ∨ x ∈ ws) : possible ws x := by
  rcases hx with rfl | hx
  · simp [possible]
  · simp only [possible, Bool.or_eq_true, beq_iff_eq, List.any_eq_true]
    exact .inr ⟨x, hx, .inl rfl⟩

theorem pair {ws : List X} {x y : X} (hx : x = 0 ∨ x ∈ ws) (hy : y = 0 ∨ y ∈ ws) :
    possible ws (x &&& y) ∧ possible ws (x ||| y) := by
  rcases hx with rfl | hx
  · simpa [possible] using atom hy
  rcases hy with rfl | hy
  · simpa [possible] using atom (.inr hx)
  · simp only [possible, Bool.or_eq_true, beq_iff_eq, List.any_eq_true]
    constructor
    · exact .inr ⟨x, hx, .inr ⟨y, hy, .inl rfl⟩⟩
    · exact .inr ⟨x, hx, .inr ⟨y, hy, .inr rfl⟩⟩

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def legal (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2

set_option maxRecDepth 2000 in
theorem gate_table (w ws : List X) (hw : w ⊆ ws) (g : Gate) (hg : legal g) :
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
    · exact ⟨BitVec.allOnes 308, by simp [possible], by simp [step, GateOp.eval, bit]; decide⟩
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




def Trace : List X → List X → Prop
  | _, [] => True
  | w, z :: zs => possible w z ∧ Trace (w ++ [z]) zs

theorem record (gs : List Gate) (w : List X) (hg : ∀ g ∈ gs, legal g) :
    ∃ zs, zs.length = gs.length ∧ Trace w zs ∧
      ∀ k, gs.foldl step (w.map (bit k)) = (w ++ zs).map (bit k) := by
  induction gs generalizing w with
  | nil => exact ⟨[],rfl,True.intro,by simp⟩
  | cons g gs ih =>
    obtain ⟨z,hz,hs⟩ := gate_table w w (fun _ h => h) g (hg g (by simp))
    obtain ⟨zs,sz,ok,rows⟩ := ih (w ++ [z]) (fun a ha => hg a (by simp [ha]))
    refine ⟨z :: zs,by simp [sz],⟨hz,ok⟩,?_⟩
    intro k
    rw [List.foldl_cons,hs,rows]
    simp

end Full

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
abbrev X := Full.X
def proj (x : X) : W := x.setWidth 180

theorem proj_possible {w : List X} {z : X} (h : Full.possible w z) :
    possible (w.map proj) (proj z) := by
  simp only [Full.possible,Bool.or_eq_true,beq_iff_eq,List.any_eq_true] at h
  simp only [possible,Bool.or_eq_true,beq_iff_eq,List.any_eq_true]
  rcases h with ((rfl | rfl) | ⟨x,hx,rfl | ⟨y,hy,rfl | rfl⟩⟩)
  · exact .inl (.inl rfl)
  · exact .inl (.inr (by decide +kernel))
  · exact .inr ⟨_,List.mem_map_of_mem hx,.inl rfl⟩
  · exact .inr ⟨_,List.mem_map_of_mem hx,.inr ⟨_,List.mem_map_of_mem hy,.inl (by simp [proj])⟩⟩
  · exact .inr ⟨_,List.mem_map_of_mem hx,.inr ⟨_,List.mem_map_of_mem hy,.inr (by simp [proj])⟩⟩

def paid (fixed : List X) : List X → ℕ
  | [] => 0
  | z :: zs => if z ∈ fixed then paid fixed zs else paid fixed zs + 1

theorem accounting (fixed zs : List X) :
    paid fixed zs + (zs.filter (fun z => decide (z ∈ fixed))).length = zs.length := by
  induction zs with
  | nil => rfl
  | cons z zs ih =>
    by_cases hz : z ∈ fixed <;> simp [paid,hz,ih,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] at *

theorem affordable {fixed zs : List X} (cover : fixed ⊆ zs) :
    fixed.toFinset.card + paid fixed zs ≤ zs.length := by
  have sub : fixed.toFinset ⊆ (zs.filter (fun z => decide (z ∈ fixed))).toFinset := by
    intro x hx
    have hm := List.mem_toFinset.mp hx
    simpa using And.intro (cover hm) hm
  have bound := (Finset.card_le_card sub).trans (List.toFinset_card_le _)
  have eq := accounting fixed zs
  omega

theorem compile (fixed : List X) (zs w : List X) (av : Finset W)
    (free : ∀ z ∈ fixed, proj z = 0 ∨ proj z = BitVec.allOnes 180 ∨ proj z ∈ av)
    (rep : represents av (w.map proj)) (trace : Full.Trace w zs)
    (done_ : ∃ z ∈ w ++ zs, proj z = goal) : build basicOps goal (paid fixed zs) av := by
  induction zs generalizing w av with
  | nil =>
    obtain ⟨z,hz,eq⟩ := done_
    have hm := rep (proj z) (List.mem_map_of_mem (by simpa using hz : z ∈ w))
    rw [eq] at hm
    rcases hm with h | h | h
    · exact False.elim ((by decide : goal ≠ 0) h)
    · exact False.elim ((by decide : goal ≠ BitVec.allOnes 180) h)
    · exact h
  | cons z zs ih =>
    obtain ⟨poss,tail⟩ := trace
    have norm := proj_possible poss
    have exists_ : ∃ u ∈ (w ++ [z]) ++ zs, proj u = goal := by simpa using done_
    have appendOK {a : Finset W} (old : represents a (w.map proj))
        (new_ : proj z = 0 ∨ proj z = BitVec.allOnes 180 ∨ proj z ∈ a) :
        represents a ((w ++ [z]).map proj) := by
      intro u hu
      simp only [List.map_append,List.map_cons,List.map_nil,List.mem_append,List.mem_singleton] at hu
      rcases hu with hu | rfl
      · exact old _ hu
      · exact new_
    by_cases hz : z ∈ fixed
    · rw [paid,if_pos hz]
      exact ih _ _ free (appendOK rep (free z hz)) tail exists_
    · rw [paid,if_neg hz]
      rcases classify rep norm with h | h | h | ⟨a,ha,b,hb,ne,op⟩
      · exact .inl (ih _ _ free (appendOK rep (.inl h)) tail exists_)
      · exact .inl (ih _ _ free (appendOK rep (.inr (.inl h))) tail exists_)
      · exact .inl (ih _ _ free (appendOK rep (.inr (.inr h))) tail exists_)
      · let av' := insert (proj z) av
        have lift {u : W} (h : u = 0 ∨ u = BitVec.allOnes 180 ∨ u ∈ av) :
            u = 0 ∨ u = BitVec.allOnes 180 ∨ u ∈ av' :=
          h.imp_right (Or.imp_right (Finset.mem_insert_of_mem ·))
        exact .inr ⟨a,ha,b,hb,ne,_,op,ih _ av' (fun v hv => lift (free v hv))
          (appendOK (fun v hv => lift (rep v hv)) (.inr (.inr (by simp [av'])))) tail exists_⟩

theorem pad {m n : ℕ} {av : Finset W} (le : m ≤ n) (h : build basicOps goal m av) :
    build basicOps goal n av := by
  induction le with
  | refl => exact h
  | step _ ih => exact Or.inl ih


def raw : List X := [(((((187649984473770 * 2^52 + 3002399751580330) * 2^52 + 3002399740395520) * 2^52 + 0) * 2^52 + 274877906943) * 2^52 + 4503599627370495), (((((225179981368524 * 2^52 + 3602879701896396) * 2^52 + 3602879689037329) * 2^52 + 776416342509718) * 2^52 + 302090819731456) * 2^52 + 32767), (((((264917625139440 * 2^52 + 4238682002231055) * 2^52 + 264917610474018) * 2^52 + 1482461793292586) * 2^52 + 603906761555968) * 2^52 + 1073709056), (((((280379743338240 * 2^52 + 4486075893411855) * 2^52 + 4223219869568068) * 2^52 + 2683440019677772) * 2^52 + 1206714011484160) * 2^52 + 35183298347008), (((((281470681808895 * 2^52 + 68718428175) * 2^52 + 4502500120227976) * 2^52 + 3959462204818544) * 2^52 + 2407930464829695) * 2^52 + 4468415255281664), (((((281474976645120 * 2^52 + 68719476720) * 2^52 + 8880399) * 2^52 + 37247093081985) * 2^52 + 263882799054592) * 2^52 + 0), (((((281474976710655 * 2^52 + 4503530907893760) * 2^52 + 16253424) * 2^52 + 68171801360385) * 2^52 + 4222399520178176) * 2^52 + 0)]
def nums : List ℕ := [((11184810 * 2^52 + 3002399751577600) * 2^52 + 0), ((16777215 * 2^52 + 4503599627369130) * 2^52 + 3002399751580330), ((15728880 * 2^52 + 16492926078720) * 2^52 + 263886817259520), ((16773375 * 2^52 + 4239712810110975) * 2^52 + 281410551218160), ((16776960 * 2^52 + 4095) * 2^52 + 4222124650659840), ((16777215 * 2^52 + 4503599358939135) * 2^52 + 4503599627304960), ((10485920 * 2^52 + 10995284049920) * 2^52 + 0), ((16427770 * 2^52 + 3007897393606400) * 2^52 + 263886817259520), ((13421568 * 2^52 + 3276) * 2^52 + 3377699720527872), ((16777164 * 2^52 + 3602879701897215) * 2^52 + 4447304632028364), ((16773375 * 2^52 + 4239712810109610) * 2^52 + 187607034145440), ((16777215 * 2^52 + 4503599627370495) * 2^52 + 3096203268653050), ((8388608 * 2^52 + 0) * 2^52 + 0), ((15518880 * 2^52 + 10995284053196) * 2^52 + 3377699720527872), ((16427770 * 2^52 + 3007897130766080) * 2^52 + 263886817198080), ((16777215 * 2^52 + 4503599621779455) * 2^52 + 4503599627366400), ((16773324 * 2^52 + 3391770248088234) * 2^52 + 150085627316352), ((16777215 * 2^52 + 4450822263918591) * 2^52 + 4484826038857452), ((15239328 * 2^52 + 10995116280832) * 2^52 + 0), ((16707322 * 2^52 + 3007897298538444) * 2^52 + 3641586537725952), ((16777215 * 2^52 + 4450822263918591) * 2^52 + 3077433975172840), ((16777215 * 2^52 + 4503599627370495) * 2^52 + 4503595332337662), ((16703688 * 2^52 + 2265578202991240) * 2^52 + 140739635838976), ((16776958 * 2^52 + 4134089343635438) * 2^52 + 3650932529203328), ((16777215 * 2^52 + 4450822258331647) * 2^52 + 3077433975169024), ((16777215 * 2^52 + 4503599627366399) * 2^52 + 4503599627370216), ((15237248 * 2^52 + 8796093024256) * 2^52 + 0), ((16705768 * 2^52 + 2267777226247816) * 2^52 + 140739635838976), ((16776958 * 2^52 + 4098904430219246) * 2^52 + 2507440167878656), ((16777215 * 2^52 + 4486007171747839) * 2^52 + 4220926336493696), ((16777215 * 2^52 + 4503599627366399) * 2^52 + 4503595332337384), ((16777215 * 2^52 + 4503599627370495) * 2^52 + 4503599627370494), ((16777215 * 2^52 + 4503599627358207) * 2^52 + 4503586742271168)]
def table0 : X := BitVec.ofNat 308 (((((187649984473770 * 2^52 + 3002353938595840) * 2^52 + 0) * 2^52 + 0) * 2^52 + 274869518336) * 2^52 + 0)
def table1 : X := BitVec.ofNat 308 (((((281474976710655 * 2^52 + 4503576720878250) * 2^52 + 3002399756648944) * 2^52 + 68171801360385) * 2^52 + 4222399528566783) * 2^52 + 4503599627370495)
def table2 : X := BitVec.ofNat 308 (((((263886817259520 * 2^52 + 4222189076152335) * 2^52 + 1030792153088) * 2^52 + 281483566907400) * 2^52 + 1099511627776) * 2^52 + 0)
def table3 : X := BitVec.ofNat 308 (((((281410551218160 * 2^52 + 4502568819490575) * 2^52 + 4487106687888998) * 2^52 + 3884418246062958) * 2^52 + 1809521261412352) * 2^52 + 35184372056064)
def table4 : X := BitVec.ofNat 308 (((((281470681743360 * 2^52 + 68718428160) * 2^52 + 262152) * 2^52 + 1099545183232) * 2^52 + 140737488355328) * 2^52 + 0)
def table5 : X := BitVec.ofNat 308 (((((281474976710655 * 2^52 + 68719476735) * 2^52 + 4502500128846223) * 2^52 + 3995609752717297) * 2^52 + 2531075775528959) * 2^52 + 4468415255281664)
def table6 : X := BitVec.ofNat 308 (((((175924544839680 * 2^52 + 2814749767106560) * 2^52 + 0) * 2^52 + 0) * 2^52 + 0) * 2^52 + 0)
def table7 : X := BitVec.ofNat 308 (((((275612256893610 * 2^52 + 4409793247641615) * 2^52 + 1030792153088) * 2^52 + 281483566907400) * 2^52 + 1374381146112) * 2^52 + 0)
def table8 : X := BitVec.ofNat 308 (((((225176545394688 * 2^52 + 54974742528) * 2^52 + 0) * 2^52 + 0) * 2^52 + 0) * 2^52 + 0)
def table9 : X := BitVec.ofNat 308 (((((281474117717196 * 2^52 + 3602893445582028) * 2^52 + 3602879689299481) * 2^52 + 777515887692950) * 2^52 + 442828308086784) * 2^52 + 32767)
def table10 : X := BitVec.ofNat 308 (((((281410551218160 * 2^52 + 4502545918241290) * 2^52 + 2991404459491424) * 2^52 + 13194542198784) * 2^52 + 1688849860263936) * 2^52 + 35184372056064)
def table11 : X := BitVec.ofNat 308 (((((281474976710655 * 2^52 + 4503599622127535) * 2^52 + 4498101985046518) * 2^52 + 3939395505224559) * 2^52 + 4343070929715199) * 2^52 + 4503599627370495)
def table12 : X := BitVec.ofNat 308 (((((140737488355328 * 2^52 + 0) * 2^52 + 0) * 2^52 + 0) * 2^52 + 0) * 2^52 + 0)
def table13 : X := BitVec.ofNat 308 (((((260363601879040 * 2^52 + 2814804741849088) * 2^52 + 0) * 2^52 + 0) * 2^52 + 0) * 2^52 + 0)
def table14 : X := BitVec.ofNat 308 (((((275612256893610 * 2^52 + 64425492495) * 2^52 + 0) * 2^52 + 0) * 2^52 + 0) * 2^52 + 0)
def table15 : X := BitVec.ofNat 308 (((((281474976710655 * 2^52 + 4409797541625855) * 2^52 + 4503530920999311) * 2^52 + 4277093319624697) * 2^52 + 2532450156675071) * 2^52 + 4468415255281664)
def table16 : X := BitVec.ofNat 308 (((((281409692421312 * 2^52 + 3602045894952968) * 2^52 + 2393123565076480) * 2^52 + 0) * 2^52 + 0) * 2^52 + 0)
def table17 : X := BitVec.ofNat 308 (((((281474976514044 * 2^52 + 4503393468870350) * 2^52 + 4201160583714425) * 2^52 + 790710429891734) * 2^52 + 2131678168350720) * 2^52 + 35184372088831)
def table18 : X := BitVec.ofNat 308 (((((255673497591808 * 2^52 + 51539607552) * 2^52 + 0) * 2^52 + 0) * 2^52 + 0) * 2^52 + 0)
def table19 : X := BitVec.ofNat 308 (((((280302361180842 * 2^52 + 2814817627734031) * 2^52 + 0) * 2^52 + 0) * 2^52 + 0) * 2^52 + 0)
def table20 : X := BitVec.ofNat 308 (((((281474976514044 * 2^52 + 4503393463627406) * 2^52 + 4196762469795440) * 2^52 + 226506307745798) * 2^52 + 1971149470695424) * 2^52 + 35184372088831)
def table21 : X := BitVec.ofNat 308 (((((281474976710655 * 2^52 + 4503599627370479) * 2^52 + 4502500098965503) * 2^52 + 4503599627370495) * 2^52 + 4503599627370495) * 2^52 + 4503599627370495)
def table22 : X := BitVec.ofNat 308 (((((280241390012544 * 2^52 + 2251845045583880) * 2^52 + 0) * 2^52 + 0) * 2^52 + 0) * 2^52 + 0)
def table23 : X := BitVec.ofNat 308 (((((281470663589610 * 2^52 + 4165018477103119) * 2^52 + 2393123565076480) * 2^52 + 0) * 2^52 + 0) * 2^52 + 0)
def table24 : X := BitVec.ofNat 308 (((((281474976514044 * 2^52 + 4409660097359502) * 2^52 + 4196698444267520) * 2^52 + 0) * 2^52 + 0) * 2^52 + 0)
def table25 : X := BitVec.ofNat 308 (((((281474976710655 * 2^52 + 4503530907893759) * 2^52 + 4503594946527231) * 2^52 + 4503599627370495) * 2^52 + 4503599627370495) * 2^52 + 4503599627370495)
def table26 : X := BitVec.ofNat 308 (((((255638600974336 * 2^52 + 34359738368) * 2^52 + 0) * 2^52 + 0) * 2^52 + 0) * 2^52 + 0)
def table27 : X := BitVec.ofNat 308 (((((280276286630016 * 2^52 + 2251862225453064) * 2^52 + 0) * 2^52 + 0) * 2^52 + 0) * 2^52 + 0)
def table28 : X := BitVec.ofNat 308 (((((281470663458536 * 2^52 + 4090251682154510) * 2^52 + 2393087057854464) * 2^52 + 0) * 2^52 + 0) * 2^52 + 0)
def table29 : X := BitVec.ofNat 308 (((((281474976645118 * 2^52 + 4484426892308111) * 2^52 + 4196734951489536) * 2^52 + 0) * 2^52 + 0) * 2^52 + 0)
def table30 : X := BitVec.ofNat 308 (((((281474976710655 * 2^52 + 4503530907893743) * 2^52 + 4502495434899455) * 2^52 + 4503599627370495) * 2^52 + 4503599627370495) * 2^52 + 4503599627370495)
def table31 : X := BitVec.ofNat 308 (((((281474976710655 * 2^52 + 4503599627370495) * 2^52 + 4503599610593279) * 2^52 + 4503599627370495) * 2^52 + 4503599627370495) * 2^52 + 4503599627370495)
def table32 : X := BitVec.ofNat 308 (((((281474976710655 * 2^52 + 4503393468940239) * 2^52 + 4500287150620671) * 2^52 + 4503599627370495) * 2^52 + 4503324749463552) * 2^52 + 0)
def allTables : List X := [table0, table1, table2, table3, table4, table5, table6, table7, table8, table9, table10, table11, table12, table13, table14, table15, table16, table17, table18, table19, table20, table21, table22, table23, table24, table25, table26, table27, table28, table29, table30, table31, table32]
def fixed : List X := allTables.take 32
def rows : List ℕ := [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 65, 6, 10, 12, 18, 20, 24, 34, 36, 40, 48, 66, 68, 72, 80, 96, 6, 10, 12, 18, 20, 24, 34, 36, 40, 48, 66, 68, 72, 80, 96, 6, 10, 12, 18, 20, 24, 34, 36, 40, 48, 66, 68, 72, 80, 96, 6, 10, 12, 18, 20, 24, 34, 36, 40, 48, 66, 68, 72, 80, 96, 6, 10, 12, 18, 20, 24, 34, 36, 40, 48, 66, 68, 72, 80, 96, 6, 10, 12, 18, 20, 24, 34, 36, 40, 48, 66, 68, 72, 80, 96, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127]
def input (k : Fin 308) (i : Fin 7) : Bool := (rows.getD k.val 0).testBit i.val

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2500000 in
theorem rows_in : ∀ k : Fin 308, raw.map (Full.bit k) = List.ofFn (input k) := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2500000 in
theorem row_index : ∀ k : Fin 308, tableIndex (input k) = rows.getD k.val 0 := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
theorem lookup : ∀ (j : Fin 33) (k : Fin 308),
    Full.bit k (allTables.getD j.val 0) = (nums.getD j.val 0).testBit (rows.getD k.val 0) := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2500000 in
theorem finish (f : Fin 33 → (Fin 7 → Bool) → Bool)
    (hf : ∀ j x, f j x = (nums.getD j.val 0).testBit (tableIndex x))
    (gs : List Gate) (out : Fin 33 → ℕ) (sz : gs.length ≤ 38)
    (legal_ : ∀ g ∈ gs, Full.legal g)
    (ho : ∀ j x, Circuit.eval ⟨gs,out j⟩ (List.ofFn x) = f j x)
    (reject : ¬ build basicOps goal 6 bank.toFinset) : False := by
  obtain ⟨zs,len,trace,works⟩ := Full.record gs raw legal_
  have found (j : Fin 33) : (raw ++ zs).getD (out j) 0 = allTables.getD j.val 0 := by
    apply BitVec.eq_of_getElem_eq
    intro i hi
    let k : Fin 308 := ⟨i,hi⟩
    have eq := congrArg (fun xs : List Bool => xs.getD (out j) false) (works k)
    change (gs.foldl Full.step (raw.map (Full.bit k))).getD (out j) false =
      ((raw ++ zs).map (Full.bit k)).getD (out j) false at eq
    rw [rows_in,Full.read_bit] at eq
    change Circuit.eval ⟨gs,out j⟩ (List.ofFn (input k)) = _ at eq
    rw [ho,hf,row_index,← lookup] at eq
    exact eq.symm
  have mem (j : Fin 33) : allTables.getD j.val 0 ∈ zs := by
    have h := Full.read_wire (raw ++ zs) (out j)
    rw [found] at h
    have facts : ∀ j : Fin 33, allTables.getD j.val 0 ≠ 0 ∧ allTables.getD j.val 0 ∉ raw := by decide +kernel
    exact (List.mem_append.mp (h.resolve_left (facts j).1)).resolve_left (facts j).2
  have sub : fixed ⊆ zs := by
    have allmem : ∀ z ∈ fixed, ∃ j : Fin 33, allTables.getD j.val 0 = z := by
      rw [List.forall_mem_iff_get]
      decide +kernel
    intro z hz
    obtain ⟨j,rfl⟩ := allmem z hz
    exact mem j
  have bound := affordable sub
  have count : fixed.toFinset.card = 32 := by decide +kernel
  have budget : paid fixed zs ≤ 6 := by omega
  have free : ∀ z ∈ fixed, proj z = 0 ∨ proj z = BitVec.allOnes 180 ∨ proj z ∈ bank.toFinset := by
    rw [List.forall_mem_iff_get]
    decide +kernel
  have initial : represents bank.toFinset (raw.map proj) := by
    unfold represents
    rw [List.forall_mem_iff_get]
    decide +kernel
  have last : proj (allTables.getD 32 0) = goal := by decide +kernel
  exact reject (pad budget (compile fixed zs raw bank.toFinset free initial trace
    ⟨_,List.mem_append_right _ (mem (32 : Fin 33)),last⟩))


end PEqualNP.Outside.L_meta_97504_aux

theorem PEqualNP.Outside.L_meta_97504 : ∀ f : Fin 33 → (Fin 7 → Bool) → Bool, (∀ (j : Fin 33) (x : Fin 7 → Bool), f j x = Nat.testBit ([((11184810 * 2^52 + 3002399751577600) * 2^52 + 0), ((16777215 * 2^52 + 4503599627369130) * 2^52 + 3002399751580330), ((15728880 * 2^52 + 16492926078720) * 2^52 + 263886817259520), ((16773375 * 2^52 + 4239712810110975) * 2^52 + 281410551218160), ((16776960 * 2^52 + 4095) * 2^52 + 4222124650659840), ((16777215 * 2^52 + 4503599358939135) * 2^52 + 4503599627304960), ((10485920 * 2^52 + 10995284049920) * 2^52 + 0), ((16427770 * 2^52 + 3007897393606400) * 2^52 + 263886817259520), ((13421568 * 2^52 + 3276) * 2^52 + 3377699720527872), ((16777164 * 2^52 + 3602879701897215) * 2^52 + 4447304632028364), ((16773375 * 2^52 + 4239712810109610) * 2^52 + 187607034145440), ((16777215 * 2^52 + 4503599627370495) * 2^52 + 3096203268653050), ((8388608 * 2^52 + 0) * 2^52 + 0), ((15518880 * 2^52 + 10995284053196) * 2^52 + 3377699720527872), ((16427770 * 2^52 + 3007897130766080) * 2^52 + 263886817198080), ((16777215 * 2^52 + 4503599621779455) * 2^52 + 4503599627366400), ((16773324 * 2^52 + 3391770248088234) * 2^52 + 150085627316352), ((16777215 * 2^52 + 4450822263918591) * 2^52 + 4484826038857452), ((15239328 * 2^52 + 10995116280832) * 2^52 + 0), ((16707322 * 2^52 + 3007897298538444) * 2^52 + 3641586537725952), ((16777215 * 2^52 + 4450822263918591) * 2^52 + 3077433975172840), ((16777215 * 2^52 + 4503599627370495) * 2^52 + 4503595332337662), ((16703688 * 2^52 + 2265578202991240) * 2^52 + 140739635838976), ((16776958 * 2^52 + 4134089343635438) * 2^52 + 3650932529203328), ((16777215 * 2^52 + 4450822258331647) * 2^52 + 3077433975169024), ((16777215 * 2^52 + 4503599627366399) * 2^52 + 4503599627370216), ((15237248 * 2^52 + 8796093024256) * 2^52 + 0), ((16705768 * 2^52 + 2267777226247816) * 2^52 + 140739635838976), ((16776958 * 2^52 + 4098904430219246) * 2^52 + 2507440167878656), ((16777215 * 2^52 + 4486007171747839) * 2^52 + 4220926336493696), ((16777215 * 2^52 + 4503599627366399) * 2^52 + 4503595332337384), ((16777215 * 2^52 + 4503599627370495) * 2^52 + 4503599627370494), ((16777215 * 2^52 + 4503599627358207) * 2^52 + 4503586742271168)].getD (j : ℕ) 0) (Finset.sum Finset.univ (fun i : Fin 7 => if x i = true then 2 ^ (i : ℕ) else 0))) → ¬ ∃ (gates : List PEqualNP.CircuitLowerBounds.Gate) (out : Fin 33 → ℕ), gates.length ≤ 38 ∧ (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ (∀ (j : Fin 33) (x : Fin 7 → Bool), PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, out j⟩ (List.ofFn x) = f j x) := by
  intro f hf ex
  obtain ⟨gs,out,sz,legal_,ev⟩ := ex
  exact PEqualNP.Outside.L_meta_97504_aux.finish f hf gs out sz legal_ ev PEqualNP.Outside.L_meta_97504_aux.unsat
