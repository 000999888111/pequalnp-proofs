import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_98482

-- The live-wire search and its soundness proof follow the merged L-meta-12232 of this repository
-- (itself after the merged L-meta-8708, L-meta-8463 and L-meta-1449), changed here to monotone
-- gates, seven inputs and two goal wires (the output and the wire o).

section Live

variable {α : Type} [DecidableEq α]

def build (ops : α → α → Finset α) (g1 g2 : α) : ℕ → Finset α → Prop
  | 0, available => g1 ∈ available ∧ g2 ∈ available
  | k + 1, available => build ops g1 g2 k available ∨
    ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧
      ∃ z ∈ ops a b, build ops g1 g2 k (insert z available)

def live (ops : α → α → Finset α) (g1 g2 : α) : ℕ → Finset α → Prop
  | 0, s => s = {g1, g2}
  | k + 1, s => live ops g1 g2 k s ∨
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ ops a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live ops g1 g2 k (insert z rest)

theorem compress {ops : α → α → Finset α} {g1 g2 : α} {k : ℕ} {available : Finset α}
    (h : build ops g1 g2 k available) : ∃ s ⊆ available, live ops g1 g2 k s := by
  induction k generalizing available with
  | zero =>
    refine ⟨{g1, g2}, ?_, rfl⟩
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu
    · exact h.1
    · rw [Finset.mem_singleton.mp hu]; exact h.2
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

theorem live_card {ops : α → α → Finset α} {g1 g2 : α} {k : ℕ} {s : Finset α}
    (h : live ops g1 g2 k s) : s.card ≤ k + 2 := by
  induction k generalizing s with
  | zero => change s = {g1, g2} at h; rw [h]; exact Finset.card_le_two
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩
    · exact (ih skip).trans (by omega)
    · have hzrest : z ∉ rest := fun hm => hout (by simp [hm])
      have htail := ih tail
      rw [Finset.card_insert_of_notMem hzrest] at htail
      have h₁ := Finset.card_insert_le a (insert b rest)
      have h₂ := Finset.card_insert_le b rest
      omega

theorem live_separates {ops : α → α → Finset α} {g1 g2 : α} (D : α → Prop)
    (hd : D g1 ∨ D g2) (hops : ∀ a b, ∀ z ∈ ops a b, D z → D a ∨ D b)
    {k : ℕ} {s : Finset α} (h : live ops g1 g2 k s) : ∃ w ∈ s, D w := by
  induction k generalizing s with
  | zero =>
    change s = {g1, g2} at h
    rcases hd with hd | hd
    · exact ⟨g1, by simp [h], hd⟩
    · exact ⟨g2, by simp [h], hd⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩
    · exact ih skip
    · obtain ⟨w, hw, hD⟩ := ih tail
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hops a b w hz hD with h | h
        · exact ⟨a, ha, h⟩
        · exact ⟨b, hb, h⟩
      · exact ⟨w, by simp [hw], hD⟩

theorem first_live {ops : α → α → Finset α} {g1 g2 : α} {k : ℕ} {s : Finset α}
    (h : live ops g1 g2 (k + 1) s) :
    s = {g1, g2} ∨
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ ops a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live ops g1 g2 k (insert z rest) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rcases h with skip | step
    · rcases ih skip with done | ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, tail⟩
      · exact .inl done
      · exact .inr ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, Or.inl tail⟩
    · exact .inr step

end Live


abbrev W := BitVec 50
def ops (x y : W) : List W := [x &&& y, x ||| y]
def sep (x : W) : BitVec 25 := (x &&& ~~~(x >>> 25)).setWidth 25
def cuts (ws : List W) : BitVec 25 := ws.foldr (fun w v => sep w ||| v) 0
def gF : W := 0x2480001ffffff
def gG : W := 0x0000001ff0fff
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

def differs (i : Fin 25) (w : W) : Prop :=
  w.getLsbD i.val = true ∧ w.getLsbD (25 + i.val) = false

theorem ops_differs (i : Fin 25) (a b : W) (z : W) (hz : z ∈ basicOps a b)
    (hd : differs i z) : differs i a ∨ differs i b := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  unfold differs at hd ⊢
  rcases hz with rfl | rfl <;>
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, Bool.and_eq_true, Bool.or_eq_true,
      Bool.and_eq_false_iff, Bool.or_eq_false_iff] at hd <;> tauto

theorem cuts_spec (ws : List W) (i : Fin 25) :
    (cuts ws).getLsbD i.val = true ↔ ∃ w ∈ ws, differs i w := by
  induction ws with
  | nil => simp [cuts]
  | cons a rest ih =>
    change (sep a ||| cuts rest).getLsbD i.val = true ↔ _
    rw [BitVec.getLsbD_or, Bool.or_eq_true, ih]
    have h1 : i.val < 25 := i.isLt
    have h2 : i.val < 50 := by omega
    simp [sep, differs, h1, h2, Nat.add_comm]

theorem cuts_full {k : ℕ} {ws : List W}
    (h : live basicOps gF gG k ws.toFinset) : cuts ws = -1 := by
  have hd : ∀ i, differs i gF ∨ differs i gG := by unfold differs; decide +kernel
  apply BitVec.eq_of_getElem_eq
  intro j hj
  have hw := live_separates (differs ⟨j, hj⟩) (hd ⟨j,hj⟩) (ops_differs ⟨j, hj⟩) h
  have hbit := (cuts_spec ws ⟨j, hj⟩).mpr (by simpa using hw)
  change (cuts ws)[j] = (BitVec.allOnes 25)[j]
  rw [BitVec.getElem_allOnes]
  simpa only [BitVec.getLsbD_eq_getElem hj] using hbit

theorem ops_swap (a b : W) : basicOps a b = basicOps b a := by
  ext z
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
  rw [BitVec.and_comm a b, BitVec.or_comm a b]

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


theorem gF_ne_gG : gF ≠ gG := by decide

theorem pair_list {ws : List W} (hn : ws.Nodup) (hs : ws.toFinset = {gF, gG}) :
    ws = [gF, gG] ∨ ws = [gG, gF] := by
  have hc := List.toFinset_card_of_nodup hn
  rw [hs, Finset.card_pair gF_ne_gG] at hc
  match ws, hc with
  | [a, b], _ =>
    have ha : a ∈ ({gF, gG} : Finset W) := hs ▸ (by simp)
    have hb : b ∈ ({gF, gG} : Finset W) := hs ▸ (by simp)
    have hab : a ≠ b := by simpa using hn
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hab
    · exact .inl rfl
    · exact .inr rfl
    · exact absurd rfl hab

def body (extra : ℕ) (next : ℕ → List W → Bool) (a b : W) (r : List W) (w : W) : Bool :=
    let v := sep w ||| cuts r
    ((v == -1) && next extra (w :: r)) ||
    ((extra != 0) && (((v ||| sep a == -1) && next (extra - 1) (w :: a :: r)) ||
                       ((v ||| sep b == -1) && next (extra - 1) (w :: b :: r)))) ||
    ((extra ≥ 2) && (v ||| sep a ||| sep b == -1) && next (extra - 2) (w :: a :: b :: r))

def dispatch (extra : ℕ) (next : ℕ → List W → Bool) (a b : W) (r : List W) : Bool :=
  (ops a b).any (body extra next a b r)

def optimized : ℕ → ℕ → List W → Bool
  | 0, _, ws => (ws == [gF, gG] || ws == [gG, gF])
  | k + 1, extra, ws => (ws == [gF, gG] || ws == [gG, gF]) ||
    (pairs ws).any (fun (a, b, r) => dispatch extra (optimized k) a b r)

theorem dispatch_complete {k extra : ℕ} {a b z : W} {r kept : List W}
    (next : ℕ → List W → Bool)
    (hz : z ∈ basicOps a b) (hk : kept ∈ keepChoices a b r)
    (he : extra + r.length = k) (hn : kept.length ≤ k)
    (hc : cuts (z :: kept) = -1) (ht : next (k - kept.length) (z :: kept) = true) :
    dispatch extra next a b r = true := by
  apply List.any_eq_true.mpr
  refine ⟨z, List.mem_toFinset.mp hz, ?_⟩
  unfold body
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
    (room : extra + ws.length = n + 2) (h : live basicOps gF gG n ws.toFinset) :
    optimized n extra ws = true := by
  induction n generalizing ws extra with
  | zero => rcases pair_list hn h with e | e <;> simp [optimized, e]
  | succ k ih =>
    rcases first_live h with done | ⟨a, ha, b, hb, hab, z, hz, hout, needed, hs, tail⟩
    · rcases pair_list hn done with e | e <;> simp [optimized, e]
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
        have hl : live basicOps gF gG k (z :: kept).toFinset := by
          simpa [hfin] using tail
        have hc := live_card hl
        rw [List.toFinset_card_of_nodup hnd, List.length_cons] at hc
        have len := perm.length_eq
        simp only [List.length_cons] at len
        apply dispatch_complete (k := k + 1) (extra := extra) (optimized k) hop hk (by omega) (by omega) (cuts_full hl)
        convert ih _ _ hnd _ hl using 2
        simp; omega
      simp only [optimized, Bool.or_eq_true, List.any_eq_true]
      right
      rcases hm with direct | swap
      · exact ⟨(a, b, r), direct, go hp hs hz⟩
      · exact ⟨(b, a, r), swap, go (hp.trans (.swap _ _ _)) (by rw [hs, Finset.insert_comm]) (ops_swap a b ▸ hz)⟩

def search (n : ℕ) (inputs : List W) : Bool :=
  inputs.sublists.any fun ws =>
    decide (ws.length ≤ n+2) && (cuts ws == -1) && optimized n (n+2-ws.length) ws

theorem search_complete (n : ℕ) (inputs : List W)
    (hn : inputs.Nodup) (h : build basicOps gF gG n inputs.toFinset) : search n inputs = true := by
  classical
  obtain ⟨s,hs,hl⟩ := compress h
  let ws := inputs.filter (· ∈ s)
  have eq : ws.toFinset = s := by
    ext w
    simp only [ws, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
    exact fun hw => List.mem_toFinset.mp (hs hw)
  have hnd : ws.Nodup := hn.filter _
  have hl' : live basicOps gF gG n ws.toFinset := eq.symm ▸ hl
  have sz := live_card hl'
  rw [List.toFinset_card_of_nodup hnd] at sz
  exact List.any_eq_true.mpr ⟨ws,List.mem_sublists.mpr (List.filter_sublist ..),
    by simp [sz, cuts_full hl', optimized_complete n ws _ hnd (by omega : n+2-ws.length+ws.length=n+2) hl']⟩

def rows : List W :=
  [0x3feeeee00f000, 0x1b66667c00f00, 0x3ff777600f000, 0x09222223800f0, 0x2dbbbbbc0ff00, 0x000000007000f, 0x36dddddf8fff0]

def stepA (t : W × W × List W) : Bool := body 2 (optimized 6) t.1 t.2.1 t.2.2 (t.1 &&& t.2.1)
def stepO (t : W × W × List W) : Bool := body 2 (optimized 6) t.1 t.2.1 t.2.2 (t.1 ||| t.2.1)
def step1 (t : W × W × List W) : Bool := stepA t || stepO t

def tail (i : ℕ) : List (W × W × List W) := (pairs rows).drop i

theorem any_split {β : Type} (f : β → Bool) (l : List β) (h1 : (l.take 1).any f = false)
    (h2 : (l.drop 1).any f = false) : l.any f = false := by
  rw [← List.take_append_drop 1 l, List.any_append, h1, h2]; rfl

theorem any_or {β : Type} (f g : β → Bool) (l : List β) (h1 : l.any f = false)
    (h2 : l.any g = false) : l.any (fun x => f x || g x) = false := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.any_cons, Bool.or_eq_false_iff] at h1 h2 ⊢
    exact ⟨⟨h1.1, h2.1⟩, ih h1.2 h2.2⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem partA0 : ((tail 0).take 1).any stepA = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem partO0 : ((tail 0).take 1).any stepO = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem partA1 : ((tail 1).take 1).any stepA = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem partO1 : ((tail 1).take 1).any stepO = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem partA2 : ((tail 2).take 1).any stepA = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem partO2 : ((tail 2).take 1).any stepO = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem partA3 : ((tail 3).take 1).any stepA = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem partO3 : ((tail 3).take 1).any stepO = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem partA4 : ((tail 4).take 1).any stepA = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem partO4 : ((tail 4).take 1).any stepO = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem partA5 : ((tail 5).take 1).any stepA = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem partO5 : ((tail 5).take 1).any stepO = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem partA6 : ((tail 6).take 1).any stepA = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem partO6 : ((tail 6).take 1).any stepO = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem partA7 : ((tail 7).take 1).any stepA = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem partO7 : ((tail 7).take 1).any stepO = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem partA8 : ((tail 8).take 1).any stepA = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem partO8 : ((tail 8).take 1).any stepO = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem partA9 : ((tail 9).take 1).any stepA = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem partO9 : ((tail 9).take 1).any stepO = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem partA10 : ((tail 10).take 1).any stepA = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem partO10 : ((tail 10).take 1).any stepO = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem partA11 : ((tail 11).take 1).any stepA = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem partO11 : ((tail 11).take 1).any stepO = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem partA12 : ((tail 12).take 1).any stepA = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem partO12 : ((tail 12).take 1).any stepO = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem partA13 : ((tail 13).take 1).any stepA = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem partO13 : ((tail 13).take 1).any stepO = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem partA14 : ((tail 14).take 1).any stepA = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem partO14 : ((tail 14).take 1).any stepO = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem partA15 : ((tail 15).take 1).any stepA = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem partO15 : ((tail 15).take 1).any stepO = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem partA16 : ((tail 16).take 1).any stepA = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem partO16 : ((tail 16).take 1).any stepO = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem partA17 : ((tail 17).take 1).any stepA = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem partO17 : ((tail 17).take 1).any stepO = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem partA18 : ((tail 18).take 1).any stepA = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem partO18 : ((tail 18).take 1).any stepO = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem partA19 : ((tail 19).take 1).any stepA = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem partO19 : ((tail 19).take 1).any stepO = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem partA20 : ((tail 20).take 1).any stepA = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem partO20 : ((tail 20).take 1).any stepO = false := by
  decide +kernel

theorem tail_end : (tail 21).any step1 = false := by decide +kernel

theorem tail20 : (tail 20).any step1 = false :=
  any_split step1 (tail 20) (any_or stepA stepO _ partA20 partO20)
    (by rw [tail, List.drop_drop]; exact tail_end)

theorem tail19 : (tail 19).any step1 = false :=
  any_split step1 (tail 19) (any_or stepA stepO _ partA19 partO19)
    (by rw [tail, List.drop_drop]; exact tail20)

theorem tail18 : (tail 18).any step1 = false :=
  any_split step1 (tail 18) (any_or stepA stepO _ partA18 partO18)
    (by rw [tail, List.drop_drop]; exact tail19)

theorem tail17 : (tail 17).any step1 = false :=
  any_split step1 (tail 17) (any_or stepA stepO _ partA17 partO17)
    (by rw [tail, List.drop_drop]; exact tail18)

theorem tail16 : (tail 16).any step1 = false :=
  any_split step1 (tail 16) (any_or stepA stepO _ partA16 partO16)
    (by rw [tail, List.drop_drop]; exact tail17)

theorem tail15 : (tail 15).any step1 = false :=
  any_split step1 (tail 15) (any_or stepA stepO _ partA15 partO15)
    (by rw [tail, List.drop_drop]; exact tail16)

theorem tail14 : (tail 14).any step1 = false :=
  any_split step1 (tail 14) (any_or stepA stepO _ partA14 partO14)
    (by rw [tail, List.drop_drop]; exact tail15)

theorem tail13 : (tail 13).any step1 = false :=
  any_split step1 (tail 13) (any_or stepA stepO _ partA13 partO13)
    (by rw [tail, List.drop_drop]; exact tail14)

theorem tail12 : (tail 12).any step1 = false :=
  any_split step1 (tail 12) (any_or stepA stepO _ partA12 partO12)
    (by rw [tail, List.drop_drop]; exact tail13)

theorem tail11 : (tail 11).any step1 = false :=
  any_split step1 (tail 11) (any_or stepA stepO _ partA11 partO11)
    (by rw [tail, List.drop_drop]; exact tail12)

theorem tail10 : (tail 10).any step1 = false :=
  any_split step1 (tail 10) (any_or stepA stepO _ partA10 partO10)
    (by rw [tail, List.drop_drop]; exact tail11)

theorem tail9 : (tail 9).any step1 = false :=
  any_split step1 (tail 9) (any_or stepA stepO _ partA9 partO9)
    (by rw [tail, List.drop_drop]; exact tail10)

theorem tail8 : (tail 8).any step1 = false :=
  any_split step1 (tail 8) (any_or stepA stepO _ partA8 partO8)
    (by rw [tail, List.drop_drop]; exact tail9)

theorem tail7 : (tail 7).any step1 = false :=
  any_split step1 (tail 7) (any_or stepA stepO _ partA7 partO7)
    (by rw [tail, List.drop_drop]; exact tail8)

theorem tail6 : (tail 6).any step1 = false :=
  any_split step1 (tail 6) (any_or stepA stepO _ partA6 partO6)
    (by rw [tail, List.drop_drop]; exact tail7)

theorem tail5 : (tail 5).any step1 = false :=
  any_split step1 (tail 5) (any_or stepA stepO _ partA5 partO5)
    (by rw [tail, List.drop_drop]; exact tail6)

theorem tail4 : (tail 4).any step1 = false :=
  any_split step1 (tail 4) (any_or stepA stepO _ partA4 partO4)
    (by rw [tail, List.drop_drop]; exact tail5)

theorem tail3 : (tail 3).any step1 = false :=
  any_split step1 (tail 3) (any_or stepA stepO _ partA3 partO3)
    (by rw [tail, List.drop_drop]; exact tail4)

theorem tail2 : (tail 2).any step1 = false :=
  any_split step1 (tail 2) (any_or stepA stepO _ partA2 partO2)
    (by rw [tail, List.drop_drop]; exact tail3)

theorem tail1 : (tail 1).any step1 = false :=
  any_split step1 (tail 1) (any_or stepA stepO _ partA1 partO1)
    (by rw [tail, List.drop_drop]; exact tail2)

theorem tail0 : (tail 0).any step1 = false :=
  any_split step1 (tail 0) (any_or stepA stepO _ partA0 partO0)
    (by rw [tail, List.drop_drop]; exact tail1)

theorem root : optimized 7 2 rows = false := by
  rw [optimized]
  have h : (pairs rows).any (fun x => dispatch 2 (optimized 6) x.1 x.2.1 x.2.2) = false := by
    have e : (fun x : W × W × List W => dispatch 2 (optimized 6) x.1 x.2.1 x.2.2) = step1 := by
      funext x; simp [dispatch, ops, step1, stepA, stepO]
    rw [e]; exact tail0
  simp only [Bool.or_eq_false_iff]
  refine ⟨by decide, ?_⟩
  exact h

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def holds (av : Finset W) (z : W) : Prop :=
  z = 0 ∨ z = ~~~0 ∨ z ∈ av

theorem holds_insert {av : Finset W} {z a : W} (h : holds av z) : holds (insert a av) z := by
  rcases h with h|h|h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (Finset.mem_insert_of_mem h))

def reachable (av : Finset W) (z : W) : Prop :=
  holds av z ∨ ∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ w ∈ basicOps a b, holds (insert w av) z

theorem and_reach {av : Finset W} {x y : W} (hx : holds av x) (hy : holds av y) :
    reachable av (x &&& y) := by
  have const : holds av (0 : W) := .inl rfl
  rcases hx with rfl|rfl|ha
  · rw [show (0 : W) &&& y = 0 from BitVec.zero_and]; exact .inl const
  · change reachable av (BitVec.allOnes 50 &&& y)
    rw [BitVec.allOnes_and]; exact .inl hy
  rcases hy with rfl|rfl|hb
  · rw [show x &&& (0 : W) = 0 from BitVec.and_zero]; exact .inl const
  · change reachable av (x &&& BitVec.allOnes 50)
    rw [BitVec.and_allOnes]; exact .inl (.inr (.inr ha))
  by_cases h : x = y
  · subst y; rw [BitVec.and_self]; exact .inl (.inr (.inr ha))
  · exact .inr ⟨x, ha, y, hb, h, x &&& y, by simp [basicOps, ops],
      .inr (.inr (Finset.mem_insert_self ..))⟩

theorem or_reach {av : Finset W} {x y : W} (hx : holds av x) (hy : holds av y) :
    reachable av (x ||| y) := by
  rcases hx with rfl|rfl|ha
  · rw [show (0 : W) ||| y = y from BitVec.zero_or]; exact .inl hy
  · change reachable av (BitVec.allOnes 50 ||| y)
    rw [BitVec.allOnes_or]; exact .inl (.inr (.inl rfl))
  rcases hy with rfl|rfl|hb
  · rw [show x ||| (0 : W) = x from BitVec.or_zero]; exact .inl (.inr (.inr ha))
  · change reachable av (x ||| BitVec.allOnes 50)
    rw [BitVec.or_allOnes]; exact .inl (.inr (.inl rfl))
  by_cases h : x = y
  · subst y; rw [BitVec.or_self]; exact .inl (.inr (.inr ha))
  · exact .inr ⟨x, ha, y, hb, h, x ||| y, by simp [basicOps, ops],
      .inr (.inr (Finset.mem_insert_self ..))⟩

private def bit (k : Fin 50) (z : W) : Bool := z[k.val]
private def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private theorem read_bit (w : List W) (i : ℕ) (k : Fin 50) :
    (w.map (bit k)).getD i false = bit k (w.getD i 0) := by
  by_cases h : i < w.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_none (Nat.le_of_not_gt h), bit]

def legal (g : Gate) : Prop := (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2

def action (w : List W) (g : Gate) : W := match g.op with
  | .and => (g.inputs.map fun i => w.getD i 0).foldr (· &&& ·) (~~~0)
  | .or => (g.inputs.map fun i => w.getD i 0).foldr (· ||| ·) 0
  | _ => 0

set_option maxRecDepth 5000 in
theorem action_spec (w : List W) (g : Gate) (hg : legal g) (k : Fin 50) :
    step (w.map (bit k)) g = (w ++ [action w g]).map (bit k) := by
  obtain ⟨op,args⟩ := g
  obtain ⟨hop,cap⟩ := hg
  change op = .and ∨ op = .or at hop
  change args.length ≤ 2 at cap
  rcases args with _|⟨i,_|⟨j,_|⟨u,tail⟩⟩⟩ <;> simp at cap
  all_goals have bit0 : (0 : W)[k.val] = false := by simp
  all_goals rcases hop with rfl|rfl <;>
    simp only [step, List.map_cons,List.map_nil,read_bit,List.map_append] <;>
    simp only [action, GateOp.eval, List.foldr_cons,List.foldr_nil,
      List.all_cons,List.all_nil,List.any_cons,List.any_nil,List.map_cons,List.map_nil,id_eq,
      Bool.and_true,Bool.or_false, bit,BitVec.getElem_and,BitVec.getElem_or,BitVec.getElem_not,
      bit0,Bool.not_false]

theorem available_read {av : Finset W} {w : List W} (hw : ∀ u ∈ w, holds av u) (i : ℕ) :
    holds av (w.getD i 0) := by
  by_cases h : i < w.length
  · exact hw _ (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h])
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt h)]
    exact .inl rfl

set_option maxRecDepth 5000 in
theorem gate_reach (w : List W) (av : Finset W) (hw : ∀ u ∈ w, holds av u)
    (g : Gate) (hg : legal g) : reachable av (action w g) := by
  obtain ⟨op,args⟩ := g
  obtain ⟨hop,cap⟩ := hg
  change op = .and ∨ op = .or at hop
  change args.length ≤ 2 at cap
  rcases args with _|⟨i,_|⟨j,_|⟨u,tail⟩⟩⟩ <;> simp at cap
  all_goals rcases hop with rfl|rfl <;> simp only [
    action,List.map_nil,List.map_cons,List.foldr_nil,List.foldr_cons,
    show ∀ x : W, x ||| (0 : W) = x from fun x => BitVec.or_zero,
    show ∀ x : W, x &&& ~~~0 = x from fun x => BitVec.and_allOnes]
  all_goals first
    | exact .inl (.inl rfl)
    | exact .inl (.inr (.inl rfl))
    | exact .inl (available_read hw _)
    | exact and_reach (available_read hw _) (available_read hw _)
    | exact or_reach (available_read hw _) (available_read hw _)

theorem goal_mem {av : Finset W} {g : W} (h : holds av g) (h0 : g ≠ 0) (h1 : g ≠ ~~~0) : g ∈ av := by
  rcases h with h|h|h
  · exact absurd h h0
  · exact absurd h h1
  · exact h

set_option maxRecDepth 4000 in
theorem compile (gs : List Gate) (out o : ℕ) (hg : ∀ g ∈ gs, legal g)
    (w : List W) (av : Finset W) (hw : ∀ u ∈ w, holds av u)
    (he : ∀ k, (gs.foldl step (w.map (bit k))).getD out false = bit k gF)
    (ho : ∀ k, (gs.foldl step (w.map (bit k))).getD o false = bit k gG) :
    build basicOps gF gG gs.length av := by
  induction gs generalizing w av with
  | nil =>
    have hv : w.getD out 0 = gF := by
      apply BitVec.eq_of_getElem_eq
      intro i hi
      simpa only [List.foldl_nil, read_bit, bit] using he ⟨i,hi⟩
    have hv' : w.getD o 0 = gG := by
      apply BitVec.eq_of_getElem_eq
      intro i hi
      simpa only [List.foldl_nil, read_bit, bit] using ho ⟨i,hi⟩
    exact ⟨goal_mem (hv ▸ available_read hw out) (by decide) (by decide),
      goal_mem (hv' ▸ available_read hw o) (by decide) (by decide)⟩
  | cons g gs ih =>
    let z := action w g
    have stepOK := action_spec w g (hg g (by simp))
    have nextE : ∀ k, (gs.foldl step ((w ++ [z]).map (bit k))).getD out false = bit k gF := by
      intro k; simpa only [List.foldl_cons, stepOK] using he k
    have nextO : ∀ k, (gs.foldl step ((w ++ [z]).map (bit k))).getD o false = bit k gG := by
      intro k; simpa only [List.foldl_cons, stepOK] using ho k
    have tail := ih (fun t ht => hg t (by simp [ht])) (w ++ [z])
    have cont (A : Finset W) (hold : ∀ u ∈ w, holds A u) (new : holds A z) :=
      tail A (by
        intro u hu
        rcases List.mem_append.mp hu with hu|hu
        · exact hold u hu
        · exact (List.mem_singleton.mp hu) ▸ new) nextE nextO
    have stepClass := gate_reach w av hw g (hg g (by simp))
    rw [List.length_cons]
    rcases stepClass with existing|⟨a,ha,b,hb,ne,new,op,rep⟩
    · exact Or.inl (cont av hw existing)
    · exact Or.inr ⟨a,ha,b,hb,ne,new,op,cont (insert new av) (fun u hu => holds_insert (hw u hu)) rep⟩

theorem build_mono {a b : ℕ} {av : Finset W} (h : a ≤ b) (hr : build basicOps gF gG a av) :
    build basicOps gF gG b av := by
  induction h with
  | refl => exact hr
  | step _ ih => exact Or.inl ih

theorem others : (rows.sublists.all fun ws => ws == rows || cuts ws != -1) = true := by
  decide +kernel

def F (l : List Bool) : Bool :=
  (List.range 3).foldl (fun acc j => l.getD (2 * j + 1) false || (l.getD (2 * j + 2) false && acc)) (l.getD 0 false)

set_option maxRecDepth 100000 in
theorem sampleF : ∀ k : Fin 50, F (List.ofFn (fun i : Fin 7 => (rows.getD i.val 0)[k.val])) = gF[k.val] := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem sampleG : ∀ k : Fin 50,
    F ((List.ofFn (fun i : Fin 7 => (rows.getD i.val 0)[k.val])).set 0 false) = gG[k.val] := by
  decide +kernel

theorem rows_nodup : rows.Nodup := by decide +kernel

theorem solve (C : Circuit) (o : ℕ) (hm : Monotone2 C)
    (he : ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) = F (List.ofFn x))
    (ho : ∀ x : Fin 7 → Bool, (C.wires (List.ofFn x)).getD o false = F ((List.ofFn x).set 0 false)) :
    8 ≤ C.size := by
  by_contra! low
  obtain ⟨gs, out⟩ := C
  have hg : ∀ g ∈ gs, legal g := by
    intro g mem
    obtain ⟨op, cap⟩ := hm g mem
    refine ⟨?_, cap⟩
    simpa using op
  have init : ∀ u ∈ rows, holds rows.toFinset u := fun u hu => .inr (.inr (List.mem_toFinset.mpr hu))
  have same (k : Fin 50) : List.ofFn (fun i : Fin 7 => (rows.getD i.val 0)[k.val]) = rows.map (bit k) := by
    apply List.ext_getElem
    · simp [rows]
    · intro i hi hj
      have hlt : i < rows.length := by simpa using hj
      simp only [List.getElem_ofFn, List.getElem_map, bit, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hlt, Option.getD_some]
  have hE (k : Fin 50) : (gs.foldl step (rows.map (bit k))).getD out false = bit k gF := by
    have := he (fun i : Fin 7 => (rows.getD i.val 0)[k.val])
    rw [sampleF k, same k] at this
    exact this
  have hO (k : Fin 50) : (gs.foldl step (rows.map (bit k))).getD o false = bit k gG := by
    have := ho (fun i : Fin 7 => (rows.getD i.val 0)[k.val])
    rw [sampleG k, same k] at this
    exact this
  have run := compile gs out o hg rows rows.toFinset init hE hO
  have low' : gs.length ≤ 7 := by change gs.length < 8 at low; omega
  have run7 := build_mono low' run
  have hs := search_complete 7 rows rows_nodup run7
  unfold search at hs
  obtain ⟨ws, hws, hok⟩ := List.any_eq_true.mp hs
  have hoth := List.all_eq_true.mp others ws hws
  by_cases e : ws = rows
  · subst e
    rw [show 7 + 2 - rows.length = 2 from rfl, root] at hok
    simp at hok
  · have hc : (cuts ws == -1) = false := by simpa [e] using hoth
    rw [hc] at hok
    simp at hok

end PEqualNP.Outside.L_meta_98482

theorem PEqualNP.Outside.L_meta_98482 :
    let F : List Bool → Bool := fun l => (List.range 3).foldl (fun acc j => l.getD (2 * j + 1) false || (l.getD (2 * j + 2) false && acc)) (l.getD 0 false); ∀ (C : PEqualNP.CircuitLowerBounds.Circuit) (o : ℕ), PEqualNP.MetaComplexity.Monotone2 C → (∀ x : Fin 7 → Bool, C.eval (List.ofFn x) = F (List.ofFn x)) → o < 7 + C.size → (∀ x : Fin 7 → Bool, (C.wires (List.ofFn x)).getD o false = F ((List.ofFn x).set 0 false)) → 8 ≤ C.size := by
  intro F C o hm he _ ho
  exact PEqualNP.Outside.L_meta_98482.solve C o hm he ho
