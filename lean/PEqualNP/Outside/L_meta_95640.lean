import PEqualNP.Defs


-- Live-frontier framework adapted from PEqualNP.Outside.L_meta_15131, Apache-2.0.
namespace PEqualNP.Outside.L_meta_95640_aux.Fast
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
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

abbrev W := BitVec 128
def ops (x y : W) : List W := [x &&& y, x ||| y]
def sep (x : W) : BitVec 64 := (x &&& ~~~(x >>> 64)).setWidth 64
def cuts (ws : List W) : BitVec 64 := ws.foldr (fun w v => sep w ||| v) 0
def goal : W := (-1 : BitVec 64) ++ (0 : BitVec 64)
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

def differs (i : Fin 64) (w : W) : Prop :=
  ¬ w.getLsbD i.val ≤ w.getLsbD (64+i.val)

theorem monoBits : ∀ x y X Y : Bool, x≤X → y≤Y → ((x&&y)≤(X&&Y) ∧ (x||y)≤(X||Y)) := by
  decide +kernel

theorem ops_differs (i : Fin 64) (a b : W) (z : W) (hz : z ∈ basicOps a b)
    (hd : differs i z) : differs i a ∨ differs i b := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  by_contra! fail
  obtain ⟨ha,hb⟩ := fail
  apply hd
  unfold differs at ha hb
  simp only [not_not] at ha hb
  have pairs := monoBits _ _ _ _ ha hb
  rcases hz with rfl | rfl
  · simpa only [BitVec.getLsbD_and] using pairs.1
  · simpa only [BitVec.getLsbD_or] using pairs.2

theorem cuts_spec (ws : List W) (i : Fin 64) :
    (cuts ws).getLsbD i.val = true ↔ ∃ w ∈ ws, differs i w := by
  induction ws with
  | nil => simp [cuts]
  | cons a rest ih =>
    change (sep a ||| cuts rest).getLsbD i.val = true ↔ _
    rw [BitVec.getLsbD_or, Bool.or_eq_true, ih]
    have bx (p q : Bool) : (p && !q) = true ↔ ¬ p ≤ q := by cases p <;> cases q <;> decide
    simp only [sep, BitVec.getLsbD_setWidth, i.isLt, decide_true, Bool.true_and, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_ushiftRight, show i.val < 128 by omega, Bool.true_and]
    rw [bx]
    simp [differs]

theorem cuts_full {g : W} (hg : g = ~~~goal) {k : ℕ} {ws : List W}
    (h : live basicOps g k ws.toFinset) : cuts ws = -1 := by
  have hd : ∀ i, differs i g := by subst g; unfold differs; decide +kernel
  apply BitVec.eq_of_getElem_eq
  intro j hj
  have hw := live_separates (differs ⟨j, hj⟩) (hd ⟨j,hj⟩) (ops_differs ⟨j, hj⟩) h
  have hbit := (cuts_spec ws ⟨j, hj⟩).mpr (by simpa using hw)
  change (cuts ws)[j] = (BitVec.allOnes 64)[j]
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

theorem singleton_list {goal : W} {ws : List W} (hn : ws.Nodup) (hs : ws.toFinset = {goal}) : ws = [goal] := by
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
    if w ∈ a::b::r then false else
    let v := sep w ||| base
    ((v == -1) && next extra (w :: r)) ||
    ((extra != 0) && (((v ||| sep a == -1) && next (extra - 1) (w :: a :: r)) ||
                       ((v ||| sep b == -1) && next (extra - 1) (w :: b :: r)))) ||
    ((extra ≥ 2) && (v ||| sep a ||| sep b == -1) && next (extra - 2) (w :: a :: b :: r))

def optimized : ℕ → ℕ → List W → Bool
  | 0, _, ws => (ws == [goal] || ws == [~~~goal])
  | k + 1, extra, ws => (ws == [goal] || ws == [~~~goal]) ||
    (pairs ws).any (fun (a, b, r) => dispatch extra (optimized k) a b r)

theorem dispatch_complete {k extra : ℕ} {a b z : W} {r kept : List W}
    (next : ℕ → List W → Bool)
    (hz : z ∈ basicOps a b) (hnew : z ∉ a::b::r) (hk : kept ∈ keepChoices a b r)
    (he : extra + r.length = k) (hn : kept.length ≤ k)
    (hc : cuts (z :: kept) = -1) (ht : next (k - kept.length) (z :: kept) = true) :
    dispatch extra next a b r = true := by
  apply List.any_eq_true.mpr
  refine ⟨z, List.mem_toFinset.mp hz, ?_⟩
  rw [if_neg hnew]
  simp [keepChoices] at hk
  rcases hk with rfl | rfl | rfl | rfl <;>
    simp only [cuts, List.foldr_cons] at hc ⊢ <;>
    (try simp only [List.length_cons] at *) <;>
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne]
  · left; left; exact ⟨hc, by convert ht using 2; omega⟩
  · left; right; exact ⟨by omega, .inl ⟨by convert hc using 1; ac_rfl, by convert ht using 2; omega⟩⟩
  · left; right; exact ⟨by omega, .inr ⟨by convert hc using 1; ac_rfl, by convert ht using 2; omega⟩⟩
  · right; exact ⟨⟨by omega, by convert hc using 1; ac_rfl⟩, by convert ht using 2; omega⟩

theorem optimized_complete {g : W} (hg : g = ~~~goal) (n : ℕ) (ws : List W) (extra : ℕ) (hn : ws.Nodup)
    (room : extra + ws.length = n + 1) (h : live basicOps g n ws.toFinset) :
    optimized n extra ws = true := by
  induction n generalizing ws extra with
  | zero => subst g; simp [optimized, singleton_list hn h]
  | succ k ih =>
    rcases first_live h with done | ⟨a, ha, b, hb, hab, z, hz, hout, needed, hs, tail⟩
    · subst g; simp [optimized, singleton_list hn done]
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
        have hl : live basicOps g k (z :: kept).toFinset := by
          simpa [hfin] using tail
        have hc := live_card hl
        rw [List.toFinset_card_of_nodup hnd, List.length_cons] at hc
        have len := perm.length_eq
        simp only [List.length_cons] at len
        have hzall : z ∉ a::b::r := fun hz => hout (List.mem_toFinset.mpr (perm.mem_iff.mpr hz))
        apply dispatch_complete (k := k) (extra := extra) (optimized k) hop hzall hk (by omega) (by omega) (cuts_full hg hl)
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

theorem search_complete {g : W} (hg : g = ~~~goal) (n : ℕ) (inputs : List W)
    (hn : inputs.Nodup) (h : build basicOps g n inputs.toFinset) : search n inputs = true := by
  classical
  obtain ⟨s,hs,hl⟩ := compress h
  let ws := inputs.filter (· ∈ s)
  have eq : ws.toFinset = s := by
    ext w
    simp only [ws, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
    exact fun hw => List.mem_toFinset.mp (hs hw)
  have hnd : ws.Nodup := hn.filter _
  have hl' : live basicOps g n ws.toFinset := eq.symm ▸ hl
  have sz := live_card hl'
  rw [List.toFinset_card_of_nodup hnd] at sz
  exact List.any_eq_true.mpr ⟨ws,List.mem_sublists.mpr (List.filter_sublist ..),
    by simp [sz, cuts_full hg hl', optimized_complete hg n ws _ hnd (by omega : n+1-ws.length+ws.length=n+1) hl']⟩

end PEqualNP.Outside.L_meta_95640_aux.Fast


-- Live-frontier framework adapted from PEqualNP.Outside.L_meta_15131, Apache-2.0.
namespace PEqualNP.Outside.L_meta_95640_aux.Charge
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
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

set_option maxHeartbeats 0 in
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

set_option maxHeartbeats 0 in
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

set_option maxHeartbeats 0 in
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

set_option maxHeartbeats 0 in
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

abbrev W := BitVec 64
def ops (x y : W) : List W := [x &&& y, x ||| y]
abbrev basicOps (a b : W) : Finset W := (ops a b).toFinset

def holds (av : Finset W) (z : W) : Prop := z=0 ∨ z = ~~~0 ∨ z∈av

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem holds_insert {av : Finset W} {z a : W} (h : holds av z) : holds (insert a av) z := by
  rcases h with h|h|h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (Finset.mem_insert_of_mem h))

def reachable (av : Finset W) (z : W) : Prop :=
  holds av z ∨ ∃ a∈av, ∃ b∈av, a≠b ∧ z ∈ basicOps a b

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem and_reach {av : Finset W} {x y : W} (hx : holds av x) (hy : holds av y) :
    reachable av (x &&& y) := by
  rcases hx with rfl|rfl|hx
  · exact .inl (.inl (by simp))
  · change reachable av (BitVec.allOnes 64 &&& y)
    rw [BitVec.allOnes_and]
    exact .inl hy
  rcases hy with rfl|rfl|hy
  · exact .inl (.inl (by simp))
  · change reachable av (x &&& BitVec.allOnes 64)
    rw [BitVec.and_allOnes]
    exact .inl (.inr (.inr hx))
  by_cases e : x=y
  · subst y; exact .inl (by simpa using (show holds av x from .inr (.inr hx)))
  · exact .inr ⟨x,hx,y,hy,e,by simp [basicOps,ops]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem or_reach {av : Finset W} {x y : W} (hx : holds av x) (hy : holds av y) :
    reachable av (x ||| y) := by
  rcases hx with rfl|rfl|hx
  · exact .inl (by simpa using hy)
  · change reachable av (BitVec.allOnes 64 ||| y)
    rw [BitVec.allOnes_or]
    exact .inl (.inr (.inl rfl))
  rcases hy with rfl|rfl|hy
  · exact .inl (by simpa using (show holds av x from .inr (.inr hx)))
  · change reachable av (x ||| BitVec.allOnes 64)
    rw [BitVec.or_allOnes]
    exact .inl (.inr (.inl rfl))
  by_cases e : x=y
  · subst y; exact .inl (by simpa using (show holds av x from .inr (.inr hx)))
  · exact .inr ⟨x,hx,y,hy,e,by simp [basicOps,ops]⟩

def bit (k : Fin 64) (z : W) : Bool := z[k.val]
def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem read_bit (w : List W) (i : ℕ) (k : Fin 64) :
    (w.map (bit k)).getD i false = bit k (w.getD i 0) := by
  by_cases h : i < w.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_none (Nat.le_of_not_gt h), bit]

def legal (g : Gate) : Prop := (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2

def action (w : List W) (g : Gate) : W := match g.op with
  | .not => ~~~(g.inputs.head?.map (fun i => w.getD i 0)).getD 0
  | .and => (g.inputs.map fun i => w.getD i 0).foldr (· &&& ·) (~~~0)
  | .or => (g.inputs.map fun i => w.getD i 0).foldr (· ||| ·) 0
  | _ => 0

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem action_spec (w : List W) (g : Gate) (hg : legal g) (k : Fin 64) :
    step (w.map (bit k)) g = (w ++ [action w g]).map (bit k) := by
  obtain ⟨op,args⟩ := g
  obtain ⟨hop,cap⟩ := hg
  change op = .and ∨ op = .or at hop
  change args.length ≤ 2 at cap
  rcases args with _|⟨i,_|⟨j,_|⟨u,tail⟩⟩⟩ <;> simp at cap
  all_goals have bit0 : (0 : W)[k.val] = false := by change (0#64)[k.val] = false; simp
  all_goals rcases hop with rfl|rfl <;>
    simp only [step, List.map_cons,List.map_nil,read_bit,List.map_append] <;>
    simp only [action, GateOp.eval, List.foldr_cons,List.foldr_nil,List.head?_cons,List.head?_nil,
      List.headD_cons,List.headD_nil,Option.map_some,Option.map_none,Option.getD_some,Option.getD_none,
      List.all_cons,List.all_nil,List.any_cons,List.any_nil,List.map_cons,List.map_nil,id_eq,
      Bool.and_true,Bool.or_false, bit,BitVec.getElem_and,BitVec.getElem_or,BitVec.getElem_not,
      bit0,Bool.not_false]

def isBinary (g : Gate) : Bool := match g.op with
  | .not => false
  | _ => true
def binaryCost (gs : List Gate) := (gs.filter isBinary).length

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem available_read {av : Finset W} {w : List W} (hw : ∀ u ∈ w, holds av u) (i : ℕ) :
    holds av (w.getD i 0) := by
  by_cases h : i < w.length
  · exact hw _ (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h])
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt h)]
    exact .inl rfl

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem gate_reach (w : List W) (av : Finset W) (hw : ∀ u ∈ w, holds av u)
    (g : Gate) (hg : legal g) : reachable av (action w g) := by
  obtain ⟨op,args⟩ := g
  obtain ⟨hop,cap⟩ := hg
  change op = .and ∨ op = .or at hop
  change args.length ≤ 2 at cap
  rcases args with _|⟨i,_|⟨j,_|⟨u,tail⟩⟩⟩ <;> simp at cap
  all_goals rcases hop with rfl|rfl <;> simp only [action,List.map_nil,List.map_cons,List.foldr_nil,List.foldr_cons,
    show ∀ x : W, x ||| (0 : W) = x from fun x => BitVec.or_zero,
    show ∀ x : W, x &&& ~~~0 = x from fun x => BitVec.and_allOnes]
  all_goals first
    | exact .inl (.inl rfl)
    | exact .inl (.inr (.inl rfl))
    | exact .inl (available_read hw _)
    | exact and_reach (available_read hw _) (available_read hw _)
    | exact or_reach (available_read hw _) (available_read hw _)

def trace (w : List W) : List Gate → List W
  | [] => []
  | g::tail =>
    let z := action w g
    z :: trace (w++[z]) tail

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem trace_len (w : List W) (gs : List Gate) : (trace w gs).length = gs.length := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih => simp [trace,ih]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem held_output (w : List W) (gs : List Gate) (ok : ∀ g∈gs,legal g) (k : Fin 64) :
    gs.foldl step (w.map (bit k)) = (w ++ trace w gs).map (bit k) := by
  induction gs generalizing w with
  | nil => simp [trace]
  | cons g gs ih =>
    rw [List.foldl_cons,action_spec w g (ok _ (by simp))]
    rw [ih _ (fun d hd=>ok d (by simp [hd]))]
    simp [trace,List.append_assoc]

def cost (F : Finset W) (s : List W) : ℕ := s.countP (fun z=>decide (z∉F))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem budget (F : Finset W) (Need : Finset W) (w : List W) (gs : List Gate)
    (Fsub : Need⊆F) (made : Need⊆(trace w gs).toFinset) :
    Need.card+cost F (trace w gs)≤gs.length := by
  have h : Need⊆((trace w gs).filter (fun z=>decide (z∈F))).toFinset := by
    intro z hz
    apply List.mem_toFinset.mpr
    exact List.mem_filter.mpr ⟨List.mem_toFinset.mp (made hz),by simpa using Fsub hz⟩
  have q := (Finset.card_le_card h).trans (List.toFinset_card_le _)
  have each (l : List W) : (l.filter (fun z=>decide (z∈F))).length + cost F l = l.length := by
    induction l with
    | nil => rfl
    | cons z zs ih =>
      by_cases h : z∈F <;> simp [cost,List.countP_cons,h] at ih ⊢ <;> omega
  have e := each (trace w gs)
  rw [trace_len] at e
  omega

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lift {F : Finset W} {goal : W} {d e : ℕ} (h : d≤e)
    (run : build basicOps goal d F) : build basicOps goal e F := by
  induction h with
  | refl => exact run
  | step _ ih => exact .inl ih

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem work (F A : Finset W) (FA : F⊆A) (w : List W) (gs : List Gate)
    (ok : ∀ g∈gs,legal g) (inputs : ∀ u∈w,holds A u) (goal : W)
    (present : goal∈w++trace w gs) (nontrivial : goal≠0 ∧ goal≠~~~0) :
    build basicOps goal (cost F (trace w gs)) A := by
  induction gs generalizing A w with
  | nil =>
    have h : goal∈w := by simpa [trace] using present
    rcases inputs goal h with e|e|e
    · exact (nontrivial.1 e).elim
    · exact (nontrivial.2 e).elim
    · exact e
  | cons g tail ih =>
    let z := action w g
    have tailok : ∀ d∈tail,legal d := fun d hd=>ok d (by simp [hd])
    have done : goal∈(w++[z])++trace (w++[z]) tail := by
      simpa [trace,z,List.append_assoc] using present
    let k := cost F (trace (w++[z]) tail)
    have go (A' : Finset W) (u : A⊆A') (new : holds A' z) :
        build basicOps goal k A' := by
      apply ih A' (FA := FA.trans u) (w:=w++[z]) tailok _ done
      intro v hv
      rcases List.mem_append.mp hv with h | h
      · rcases inputs _ h with e|e|e
        · exact .inl e
        · exact .inr (.inl e)
        · exact .inr (.inr (u e))
      · obtain rfl := List.mem_singleton.mp h
        exact new
    by_cases hF : z∈F
    · have p := go A (fun _ h=>h) (.inr (.inr (FA hF)))
      simpa [cost,trace,z,List.countP_cons,hF,k] using p
    · have ak : cost F (trace w (g::tail)) = k+1 := by simp [cost,trace,z,List.countP_cons,hF,k]
      rw [ak]
      rcases gate_reach w A inputs g (ok _ (by simp)) with known|⟨a,ha,b,hb,neq,gen⟩
      · exact .inl (go A (fun _ h=>h) known)
      · exact .inr ⟨a,ha,b,hb,neq,z,gen,go (insert z A) (Finset.subset_insert _ _) (.inr (.inr (Finset.mem_insert_self _ _)))⟩

end PEqualNP.Outside.L_meta_95640_aux.Charge

namespace PEqualNP.Outside.L_meta_95640_aux.Exact
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.Outside.L_meta_95640_aux.Charge
def raws : List W := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000]
def baseGoals : List W := [0xaaaaaaaa00000000,0xffffffffaaaaaaaa,0xcc00cc00cc00cc00,0xffccffccffccffcc,0xf0f00000f0f00000,0xfffff0f0fffff0f0,0xc0000000c0000000,0xfcf0cc00fcf0cc00,0xffccf0c0ffccf0c0,0xfffffffcfffffffc,0xaa88a08000000000,0xffeefaeaffccf0c0,0xfcf0cc00a8a08800,0xfffffffffefaeeaa,0x8000000000000000,0xea88a080c0000000,0xfce0c800a8808000,0xfffefeeaffecf8c0,0xfffffffcfefaeea8,0xfffffffffffffffe,0xe880800080000000,0xfee8e880e8808000,0xfffefee8fee8e880,0xfffffffefffefee8]
def targets : List W := [0xaaaaaaaa00000000,0xffffffffaaaaaaaa,0xcc00cc00cc00cc00,0xffccffccffccffcc,0xf0f00000f0f00000,0xfffff0f0fffff0f0,0xc0000000c0000000,0xfcf0cc00fcf0cc00,0xffccf0c0ffccf0c0,0xfffffffcfffffffc,0xaa88a08000000000,0xffeefaeaffccf0c0,0xfcf0cc00a8a08800,0xfffffffffefaeeaa,0x8000000000000000,0xea88a080c0000000,0xfce0c800a8808000,0xfffefeeaffecf8c0,0xfffffffcfefaeea8,0xfffffffffffffffe,0xe880800080000000,0xfee8e880e8808000,0xfffefee8fee8e880,0xfffffffefffefee8,0xffeeee88ee888800]
def lastGoal : W := 0xffeeee88ee888800
def F : Finset W := (raws++baseGoals).toFinset
def Need : Finset W := baseGoals.toFinset
def t (j : Fin 25) := targets.getD j.val 0
def point (k : Fin 64) (i : Fin 6) : Bool := k.val.testBit i.val
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem raw_table : ∀ k : Fin 64,raws.map (bit k) = List.ofFn (point k) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem target_present : ∀ z∈Need,∃ j : Fin 25,t j=z := by
  intro z hz
  have h : (baseGoals.all (fun u => decide (∃ j : Fin 25,t j=u)))=true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h z (List.mem_toFinset.mp hz))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem no_raw : Disjoint Need raws.toFinset := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem no_zero : 0 ∉ Need := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem card_need : Need.card=24 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem included : Need ⊆ F := by
  intro w hw
  exact List.mem_toFinset.mpr (List.mem_append_right _ (List.mem_toFinset.mp hw))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem raw_in (z : W) (m : z∈raws) : holds F z :=
  .inr (.inr (List.mem_toFinset.mpr (List.mem_append_left _ m)))
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem readFit (gs : List Gate) (out : Fin 25→ℕ) (ok : ∀ g∈gs,legal g)
    (fit : ∀ j k,(Circuit.mk gs (out j)).eval (List.ofFn (point k)) = bit k (t j))
    (j : Fin 25) :
    (raws++trace raws gs).getD (out j) 0 = t j := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  let k : Fin 64 := ⟨i,hi⟩
  have x := fit j k
  rw [←raw_table] at x
  change (gs.foldl step (raws.map (bit k))).getD (out j) false = bit k (t j) at x
  rw [held_output raws gs ok,read_bit] at x
  exact x

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem no_short (obstruction : ¬build basicOps lastGoal 5 F)
    (gs : List Gate) (out : Fin 25→ℕ) (ok : ∀ g∈gs,legal g)
    (cap : gs.length≤29)
    (fit : ∀ j k,(Circuit.mk gs (out j)).eval (List.ofFn (point k)) = bit k (t j)) : False := by
  have gather : Need ⊆ (trace raws gs).toFinset := by
    intro z hz
    obtain ⟨j,rfl⟩ := target_present z hz
    have eq := readFit gs out ok fit j
    have pos : out j < (raws++trace raws gs).length := by
      by_contra! h
      rw [List.getD_eq_default _ _ h] at eq
      exact no_zero (eq.symm ▸ hz)
    have v : t j ∈ raws++trace raws gs := by
      rw [←eq,List.getD_eq_getElem _ _ pos]
      exact List.getElem_mem _
    rcases List.mem_append.mp v with hr|ht
    · exact (Finset.disjoint_left.mp no_raw hz (List.mem_toFinset.mpr hr)).elim
    · exact List.mem_toFinset.mpr ht
  have q := budget F Need raws gs included gather
  rw [card_need] at q
  have eq := readFit gs out ok fit 24
  change (raws++trace raws gs).getD (out 24) 0 = lastGoal at eq
  have pos : out 24 < (raws++trace raws gs).length := by
    by_contra! h
    rw [List.getD_eq_default _ _ h] at eq
    exact (by decide : (0 : W)≠lastGoal) eq
  have v : lastGoal ∈ raws++trace raws gs := by
    rw [←eq,List.getD_eq_getElem _ _ pos]
    exact List.getElem_mem _
  exact obstruction (lift (by omega) (work F F (Finset.Subset.refl _) raws gs ok raw_in lastGoal v (by decide)))

end PEqualNP.Outside.L_meta_95640_aux.Exact

namespace PEqualNP.Outside.L_meta_95640_aux.Map
open PEqualNP.Outside.L_meta_95640_aux.Charge

theorem build_map (pack : PEqualNP.Outside.L_meta_95640_aux.Charge.W→PEqualNP.Outside.L_meta_95640_aux.Fast.W)
    (and_map : ∀ a b,pack (a&&&b)=pack a &&& pack b)
    (or_map : ∀ a b,pack (a|||b)=pack a ||| pack b)
    {f : PEqualNP.Outside.L_meta_95640_aux.Charge.W} {k : ℕ} {B : Finset PEqualNP.Outside.L_meta_95640_aux.Charge.W}
    (H : PEqualNP.Outside.L_meta_95640_aux.Charge.build PEqualNP.Outside.L_meta_95640_aux.Charge.basicOps f k B) :
    PEqualNP.Outside.L_meta_95640_aux.Fast.build PEqualNP.Outside.L_meta_95640_aux.Fast.basicOps (pack f) k (B.image pack) := by
  induction k generalizing B with
  | zero =>
    change f∈B at H
    exact Finset.mem_image.mpr ⟨f,H,rfl⟩
  | succ k ih =>
    rcases H with skip | ⟨a,ha,b,hb,ab,z,hz,run⟩
    · exact Or.inl (ih skip)
    · have hz' : pack z∈PEqualNP.Outside.L_meta_95640_aux.Fast.basicOps (pack a) (pack b) := by
        simp only [PEqualNP.Outside.L_meta_95640_aux.Charge.basicOps,ops,List.mem_toFinset, List.mem_cons,List.mem_nil_iff,or_false] at hz
        rcases hz with rfl|rfl
        · rw [and_map]; simp [PEqualNP.Outside.L_meta_95640_aux.Fast.basicOps,PEqualNP.Outside.L_meta_95640_aux.Fast.ops]
        · rw [or_map]; simp [PEqualNP.Outside.L_meta_95640_aux.Fast.basicOps,PEqualNP.Outside.L_meta_95640_aux.Fast.ops]
      have ra := ih run
      rw [Finset.image_insert] at ra
      have ca : pack a∈B.image pack := Finset.mem_image.mpr ⟨a,ha,rfl⟩
      have cb : pack b∈B.image pack := Finset.mem_image.mpr ⟨b,hb,rfl⟩
      by_cases eq : pack a=pack b
      · have zz : pack z=pack b := by
          rw [eq] at hz'
          simpa [PEqualNP.Outside.L_meta_95640_aux.Fast.basicOps,PEqualNP.Outside.L_meta_95640_aux.Fast.ops] using hz'
        rw [zz, Finset.insert_eq_of_mem cb] at ra
        exact Or.inl ra
      · exact Or.inr ⟨pack a,ca,pack b,cb,eq,pack z,hz',ra⟩

end PEqualNP.Outside.L_meta_95640_aux.Map

namespace PEqualNP.Outside.L_meta_95640_aux.Official
open PEqualNP.Outside.L_meta_95640_aux.Charge PEqualNP.Outside.L_meta_95640_aux.Exact
def data : List Nat := [12297829379609722880, 18446744072277895850, 14699973487531969536, 18432388630850633676, 17361376567555522560, 18446727516610621680, 13835058058503389184, 18226291996584102912, 18432372086636605632, 18446744060824649724, 12288248054896656384, 18441953411349672128, 18226291995169556480, 18446744073692442282, 9223372036854775808, 16899934076545269760, 18221783997493575680, 18446461409025652928, 18446744060807540392, 18446744073709551614, 16753531353454084096, 18368186720584761344, 18446461400418674816, 18446744069414518504, 18441939796013647872]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem words : ∀ j : Fin 25,(t j).toNat = data.getD j.val 0 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem i_index : ∀ k : Fin 64, (Finset.sum Finset.univ (fun i : Fin 6 => if point k i = true then 2 ^ (i : ℕ) else 0)) = k.val := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem exact (obstruction : ¬build basicOps lastGoal 5 F) : ∀ f : Fin 25 → (Fin 6 → Bool) → Bool, (∀ (j : Fin 25) (x : Fin 6 → Bool), f j x = Nat.testBit ([12297829379609722880, 18446744072277895850, 14699973487531969536, 18432388630850633676, 17361376567555522560, 18446727516610621680, 13835058058503389184, 18226291996584102912, 18432372086636605632, 18446744060824649724, 12288248054896656384, 18441953411349672128, 18226291995169556480, 18446744073692442282, 9223372036854775808, 16899934076545269760, 18221783997493575680, 18446461409025652928, 18446744060807540392, 18446744073709551614, 16753531353454084096, 18368186720584761344, 18446461400418674816, 18446744069414518504, 18441939796013647872].getD (j : ℕ) 0) (Finset.sum Finset.univ (fun i : Fin 6 => if x i = true then 2 ^ (i : ℕ) else 0))) → ¬ ∃ (gates : List PEqualNP.CircuitLowerBounds.Gate) (out : Fin 25 → ℕ), gates.length ≤ 29 ∧ (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ (∀ (j : Fin 25) (x : Fin 6 → Bool), PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, out j⟩ (List.ofFn x) = f j x) := by
  intro f agree H
  obtain ⟨gs,out,cap,ok,fit⟩ := H
  apply no_short obstruction gs out ok cap
  intro j k
  rw [fit,agree]
  rw [i_index]
  change (data.getD j.val 0).testBit k.val = bit k (t j)
  rw [←words j]
  rw [BitVec.testBit_toNat,BitVec.getLsbD_eq_getElem k.isLt]; rfl

end PEqualNP.Outside.L_meta_95640_aux.Official

namespace PEqualNP.Outside.L_meta_95640_aux.Packed
open PEqualNP.Outside.L_meta_95640_aux.Fast
def free : List W := [0xb451919293010b1c7b459556dbdbef3,0xb4c624822ec0255759c0a599b6dedf7f,0xffffff5070ea7dff000001e1c7171400,0x7f39eb4c1401c408a63f6bfe07e7e68c,0x2800d0c094890e7dffbffff807f90f,0xc092d622c10370e0ba4bd7fffff801f0,0x1000010010a0820051556db800f0,0xcbd7df3be93370f1ffffdffffffdbff3,0x34002000040004000000219806c6c60c,0xffffefce3ec1e55fffffefffb7ffffff,0x2800504080090e000001e1c0071000,0xffffffd0f0fefdff7dffbfffff17fd0f,0x18000060000,0x3428205044800d0e000021f9c6c7d60c,0xffffefc030c0e55f7dffafffb717fd0f,0xffffffdefefffdffffffffffffffffff,0x15525100000,0xffffffc031c0f5ffffffffffffbffdff,0x1040000000000001f9c6c59600,0xffffff7bedb37dffffffffffffffffff,0x10000000000,0x1d525160000,0x1f9c6859400,0xffffffd071c0f5ffffffffffffffffff,0xffffff5aecb37dffffffffffffffffff,0xfffffffffffffdffffffffffffffffff,0x1d104040000,0x1fde7979400,0xffffff50608075ffffffffffffffffff,0xffffffdafdf3fdffffffffffffffffff]
def heads : List W := [0xb451919293010b1c7b459556dbdbef3,0xb4c624822ec0255759c0a599b6dedf7f,0xffffff5070ea7dff000001e1c7171400,0x7f39eb4c1401c408a63f6bfe07e7e68c,0x2800d0c094890e7dffbffff807f90f,0xc092d622c10370e0ba4bd7fffff801f0,0x1000010010a0820051556db800f0,0xcbd7df3be93370f1ffffdffffffdbff3,0x34002000040004000000219806c6c60c,0xffffefce3ec1e55fffffefffb7ffffff]
def cores : List (List W) := [[0xb451919293010b1c7b459556dbdbef3,0xb4c624822ec0255759c0a599b6dedf7f,0x7f39eb4c1401c408a63f6bfe07e7e68c,0x2800d0c094890e7dffbffff807f90f,0xc092d622c10370e0ba4bd7fffff801f0],[0xb4c624822ec0255759c0a599b6dedf7f,0x7f39eb4c1401c408a63f6bfe07e7e68c,0x2800d0c094890e7dffbffff807f90f,0x1000010010a0820051556db800f0,0xcbd7df3be93370f1ffffdffffffdbff3],[0x2800d0c094890e7dffbffff807f90f,0x1000010010a0820051556db800f0,0xcbd7df3be93370f1ffffdffffffdbff3,0x34002000040004000000219806c6c60c,0xffffefce3ec1e55fffffefffb7ffffff],[0xb451919293010b1c7b459556dbdbef3,0x2800d0c094890e7dffbffff807f90f,0xc092d622c10370e0ba4bd7fffff801f0,0x34002000040004000000219806c6c60c,0xffffefce3ec1e55fffffefffb7ffffff]]
def rows : List Nat := [19,19,26,26,35,35,35,41,50,11,15,19,23,25,26,27,29,30,31,35,39,41,42,43,45,46,47,49,50,51,53,54,55,56,57,58,59,60,61,62,63,56,50,25,49,26,41,50,56,56,25,56,25,25,50,19,19,41,25,50,50,56,19,41,7,22,22,28,7,37,38,37,22,0,14,20,37,38,44,24,40,36,16,4,17,5,6,22,33,2,10,3,12,7,52,48,1,34,8,9,21,32,28,18,13,44,38,13,37,14,44,44,13,38,7,28,44,28,7,38,13,13,14,13,14,14,44,38]
def free64 : List (BitVec 64) := [12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720,18446744069414584320,12297829379609722880,18446744072277895850,14699973487531969536,18432388630850633676,17361376567555522560,18446727516610621680,13835058058503389184,18226291996584102912,18432372086636605632,18446744060824649724,12288248054896656384,18441953411349672128,18226291995169556480,18446744073692442282,9223372036854775808,16899934076545269760,18221783997493575680,18446461409025652928,18446744060807540392,18446744073709551614,16753531353454084096,18368186720584761344,18446461400418674816,18446744069414518504]
def target64 : BitVec 64 := 18441939796013647872

def sep9 (i : Fin 9) (w : W) : Bool := w.getLsbD i.val && !(w.getLsbD (64+i.val))
def passed (xs : List W) : Bool := (List.finRange 9).all fun i=>xs.any (sep9 i)
def eligible (xs : List W) : Bool := decide (xs.length≤6) && passed xs

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem head_only : ∀ (i : Fin 9) (j : Fin 30), sep9 i (free.getD j.val 0) = true →
    (free.getD j.val 0) ∈ heads := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem core_detect :
    (heads.sublists.all fun xs=> !(eligible xs) ||
      cores.any (fun c=>c.all (fun x=>decide (x∈xs)))) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem core_exact : ∀ c : Fin 4, (cores.getD c.val []).length=5 ∧
    (cores.getD c.val []).Nodup ∧ optimized 5 1 (cores.getD c.val []) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem plus0 : ∀ j : Fin 30, (free.getD j.val 0) ∉ (cores.getD 0 []) →
    optimized 5 0 (free.getD j.val 0 :: cores.getD 0 [])=false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem plus1 : ∀ j : Fin 30, (free.getD j.val 0) ∉ (cores.getD 1 []) →
    optimized 5 0 (free.getD j.val 0 :: cores.getD 1 [])=false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem plus2 : ∀ j : Fin 30, (free.getD j.val 0) ∉ (cores.getD 2 []) →
    optimized 5 0 (free.getD j.val 0 :: cores.getD 2 [])=false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem plus3 : ∀ j : Fin 30, (free.getD j.val 0) ∉ (cores.getD 3 []) →
    optimized 5 0 (free.getD j.val 0 :: cores.getD 3 [])=false := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem plus (i : Fin 4) (j : Fin 30) (h : free.getD j.val 0 ∉ cores.getD i.val []) :
    optimized 5 0 (free.getD j.val 0 :: cores.getD i.val [])=false := by
  fin_cases i
  · exact plus0 j h
  · exact plus1 j h
  · exact plus2 j h
  · exact plus3 j h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem index_free (w : W) (h : w∈free) : ∃ j : Fin 30, free.getD j.val 0 = w := by
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem h
  exact ⟨⟨i,hi⟩,List.getD_eq_getElem _ _ hi⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem index_core (w : List W) (h : w∈cores) : ∃ j : Fin 4, cores.getD j.val []=w := by
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem h
  exact ⟨⟨i,hi⟩,List.getD_eq_getElem _ _ hi⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem no_packed : ¬ build basicOps (~~~goal) 5 free.toFinset := by
  intro wrapped
  obtain ⟨s,sub,h⟩ := compress wrapped
  have cap := live_card h
  let hard := heads.filter (·∈s)
  have nd : hard.Nodup := (by decide : heads.Nodup).filter _
  have subset : hard.toFinset ⊆ s := by
    intro w hw
    exact of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp hw)).2
  have len : hard.length≤6 := by
    rw [←List.toFinset_card_of_nodup nd]
    exact (Finset.card_le_card subset).trans cap
  have cov : passed hard = true := by
    apply List.all_eq_true.mpr
    intro i hi
    let j : Fin 64 := ⟨i.val,by omega⟩
    have works := live_separates (differs j) (by
      have h0 : ∀ j : Fin 64, differs j (~~~goal) := by unfold differs; decide +kernel
      exact h0 j) (ops_differs j) h
    obtain ⟨w,ws,d⟩ := works
    obtain ⟨k,hk⟩ := index_free w (List.mem_toFinset.mp (sub ws))
    have sb : sep9 i w=true := by
      unfold differs at d
      change ¬ w.getLsbD i.val ≤ w.getLsbD (64+i.val) at d
      unfold sep9
      cases ha : w.getLsbD i.val <;> cases hb : w.getLsbD (64+i.val) <;> simp_all
    have hw := head_only i k (by rw [hk]; exact sb)
    rw [hk] at hw
    apply List.any_eq_true.mpr
    exact ⟨w,List.mem_filter.mpr ⟨hw,decide_eq_true ws⟩,sb⟩
  have good : eligible hard = true := by simp [eligible,len,cov]
  have fin := List.all_eq_true.mp core_detect hard (List.mem_sublists.mpr (List.filter_sublist ..))
  simp only [good,Bool.not_true,Bool.false_or] at fin
  obtain ⟨c,hc,inc⟩ := List.any_eq_true.mp fin
  obtain ⟨i,ic⟩ := index_core c hc
  have coreSub : c.toFinset⊆s := by
    intro x hx
    have v := List.all_eq_true.mp inc x (List.mem_toFinset.mp hx)
    exact subset (List.mem_toFinset.mpr (of_decide_eq_true v))
  obtain ⟨lc,nc,cn⟩ := core_exact i
  rw [ic] at lc nc cn
  have cc : c.toFinset.card=5 := (List.toFinset_card_of_nodup nc).trans lc
  by_cases same : s=c.toFinset
  · have liveC : live basicOps (~~~goal) 5 c.toFinset := same ▸ h
    exact Bool.noConfusion (cn.symm.trans (optimized_complete rfl 5 c 1 nc (by omega) liveC))
  · have card1 : (s\c.toFinset).card=1 := by
      have e := Finset.card_sdiff_add_card_eq_card coreSub
      have p := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨coreSub,Ne.symm same⟩)
      omega
    obtain ⟨w,hw⟩ := Finset.card_eq_one.mp card1
    have wi : w∈s ∧ w∉c.toFinset := Finset.mem_sdiff.mp (hw.symm ▸ Finset.mem_singleton_self w)
    obtain ⟨j,hj⟩ := index_free w (List.mem_toFinset.mp (sub wi.1))
    have cnd : w∉c := fun m=>wi.2 (List.mem_toFinset.mpr m)
    have S : s=(w::c).toFinset := by
      ext x
      simp only [List.mem_toFinset,List.mem_cons]
      constructor
      · intro xm
        by_cases xc : x∈c
        · exact Or.inr xc
        · left
          exact Finset.mem_singleton.mp (hw ▸ Finset.mem_sdiff.mpr ⟨xm,fun y=>xc (List.mem_toFinset.mp y)⟩)
      · rintro (rfl|x)
        · exact wi.1
        · exact coreSub (List.mem_toFinset.mpr x)
    have N : (w::c).Nodup := List.nodup_cons.mpr ⟨cnd,nc⟩
    have impossible := plus i j (by rw [ic,hj];exact cnd)
    rw [ic,hj] at impossible
    exact Bool.noConfusion (impossible.symm.trans
      (optimized_complete rfl 5 (w::c) 0 N (by simp [lc]) (S ▸ h)))

end PEqualNP.Outside.L_meta_95640_aux.Packed


namespace PEqualNP.Outside.L_meta_95640_aux.Bridge
open PEqualNP.CircuitLowerBounds
abbrev W := PEqualNP.Outside.L_meta_95640_aux.Fast.W

def pack (w : BitVec 64) : W :=
    (BitVec.ofBoolListLE (List.ofFn (fun i : Fin 128 => w.getLsbD (PEqualNP.Outside.L_meta_95640_aux.Packed.rows.getD i.val 0)))).setWidth 128

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem packbit (w : BitVec 64) (i : Fin 128) :
    (pack w).getLsbD i.val = w.getLsbD (PEqualNP.Outside.L_meta_95640_aux.Packed.rows.getD i.val 0) := by
  simp only [pack,BitVec.getLsbD_setWidth,i.isLt,decide_true,Bool.true_and,BitVec.getLsbD_ofBoolListLE]
  have h : i.val < (List.ofFn (fun j : Fin 128=>w.getLsbD (PEqualNP.Outside.L_meta_95640_aux.Packed.rows.getD j.val 0))).length := by simp
  rw [List.getD_eq_getElem _ _ h]
  simp only [List.getElem_ofFn]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem andPack (a b : BitVec 64) : pack (a&&&b)=pack a &&&pack b := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  let j : Fin 128 := ⟨i,hi⟩
  rw [←BitVec.getLsbD_eq_getElem hi,←BitVec.getLsbD_eq_getElem hi,BitVec.getLsbD_and]
  rw [show i=j.val by rfl,packbit _ j,packbit _ j,packbit _ j,BitVec.getLsbD_and]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem orPack (a b : BitVec 64) : pack (a|||b)=pack a |||pack b := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  let j : Fin 128 := ⟨i,hi⟩
  rw [←BitVec.getLsbD_eq_getElem hi,←BitVec.getLsbD_eq_getElem hi,BitVec.getLsbD_or]
  rw [show i=j.val by rfl,packbit _ j,packbit _ j,packbit _ j,BitVec.getLsbD_or]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem packF : (PEqualNP.Outside.L_meta_95640_aux.Exact.raws++PEqualNP.Outside.L_meta_95640_aux.Exact.baseGoals).map pack = PEqualNP.Outside.L_meta_95640_aux.Packed.free := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem packGoal : pack PEqualNP.Outside.L_meta_95640_aux.Exact.lastGoal = ~~~PEqualNP.Outside.L_meta_95640_aux.Fast.goal := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem reject : ¬ PEqualNP.Outside.L_meta_95640_aux.Charge.build PEqualNP.Outside.L_meta_95640_aux.Charge.basicOps PEqualNP.Outside.L_meta_95640_aux.Exact.lastGoal 5 PEqualNP.Outside.L_meta_95640_aux.Exact.F := by
  intro h
  have r := PEqualNP.Outside.L_meta_95640_aux.Map.build_map pack andPack orPack h
  have hf : PEqualNP.Outside.L_meta_95640_aux.Exact.F.image pack = PEqualNP.Outside.L_meta_95640_aux.Packed.free.toFinset := by
    rw [←packF]
    unfold PEqualNP.Outside.L_meta_95640_aux.Exact.F
    ext x
    simp only [Finset.mem_image,List.mem_toFinset,List.mem_map]
  rw [packGoal,hf] at r
  exact PEqualNP.Outside.L_meta_95640_aux.Packed.no_packed r
end PEqualNP.Outside.L_meta_95640_aux.Bridge

theorem PEqualNP.Outside.L_meta_95640 :
  ∀ f : Fin 25 → (Fin 6 → Bool) → Bool, (∀ (j : Fin 25) (x : Fin 6 → Bool), f j x = Nat.testBit ([12297829379609722880, 18446744072277895850, 14699973487531969536, 18432388630850633676, 17361376567555522560, 18446727516610621680, 13835058058503389184, 18226291996584102912, 18432372086636605632, 18446744060824649724, 12288248054896656384, 18441953411349672128, 18226291995169556480, 18446744073692442282, 9223372036854775808, 16899934076545269760, 18221783997493575680, 18446461409025652928, 18446744060807540392, 18446744073709551614, 16753531353454084096, 18368186720584761344, 18446461400418674816, 18446744069414518504, 18441939796013647872].getD (j : ℕ) 0) (Finset.sum Finset.univ (fun i : Fin 6 => if x i = true then 2 ^ (i : ℕ) else 0))) → ¬ ∃ (gates : List PEqualNP.CircuitLowerBounds.Gate) (out : Fin 25 → ℕ), gates.length ≤ 29 ∧ (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ (∀ (j : Fin 25) (x : Fin 6 → Bool), PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, out j⟩ (List.ofFn x) = f j x) :=
  PEqualNP.Outside.L_meta_95640_aux.Official.exact PEqualNP.Outside.L_meta_95640_aux.Bridge.reject
