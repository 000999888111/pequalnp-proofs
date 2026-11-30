import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_94811__k10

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

abbrev W := BitVec 236

def ops (x y : W) : List W := [x &&& y, x ||| y, x &&& ~~~y, y &&& ~~~x]
def sep (x : W) : BitVec 118 := ((x >>> 118) ^^^ x).setWidth 118
def cuts (ws : List W) : BitVec 118 := ws.foldr (fun w v => sep w ||| v) 0
def goal : W := (-1 : BitVec 118) ++ (0 : BitVec 118)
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

def differs (i : Fin 118) (w : W) : Prop :=
  w.getLsbD (118+i.val) ≠ w.getLsbD i.val

theorem ops_differs (i : Fin 118) (a b : W) (z : W) (hz : z ∈ basicOps a b)
    (hd : differs i z) : differs i a ∨ differs i b := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  by_contra! fail
  obtain ⟨ha,hb⟩ := fail
  apply hd
  unfold differs at ha hb
  simp only [not_not] at ha hb
  have hi : 118+i.val < 236 := by omega
  have hi' : i.val < 236 := by omega
  rcases hz with rfl | rfl | rfl | rfl <;>
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, hi, hi', decide_true,
      Bool.true_and, ha, hb]

theorem cuts_spec (ws : List W) (i : Fin 118) :
    (cuts ws).getLsbD i.val = true ↔ ∃ w ∈ ws, differs i w := by
  induction ws with
  | nil => simp [cuts]
  | cons a rest ih =>
    change (sep a ||| cuts rest).getLsbD i.val = true ↔ _
    rw [BitVec.getLsbD_or, Bool.or_eq_true, ih]
    have bx (p q : Bool) : Bool.xor p q = true ↔ p ≠ q := by cases p <;> cases q <;> decide
    simp [sep, i.isLt, differs, Nat.add_comm, bx]

theorem cuts_full {g : W} (hg : g = goal ∨ g = ~~~goal) {k : ℕ} {ws : List W}
    (h : live basicOps g k ws.toFinset) : cuts ws = -1 := by
  have hd : ∀ i, differs i g := by rcases hg with rfl | rfl <;> unfold differs <;> decide +kernel
  apply BitVec.eq_of_getElem_eq
  intro j hj
  have hw := live_separates (differs ⟨j, hj⟩) (hd ⟨j,hj⟩) (ops_differs ⟨j, hj⟩) h
  have hbit := (cuts_spec ws ⟨j, hj⟩).mpr (by simpa using hw)
  change (cuts ws)[j] = (BitVec.allOnes 118)[j]
  rw [BitVec.getElem_allOnes]
  simpa only [BitVec.getLsbD_eq_getElem hj] using hbit

theorem ops_swap (a b : W) : basicOps a b = basicOps b a := by
  ext z
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
  rw [BitVec.and_comm a b, BitVec.or_comm a b]
  tauto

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

theorem optimized_complete {g : W} (hg : g = goal ∨ g = ~~~goal) (n : ℕ) (ws : List W) (extra : ℕ) (hn : ws.Nodup)
    (room : extra + ws.length = n + 1) (h : live basicOps g n ws.toFinset) :
    optimized n extra ws = true := by
  induction n generalizing ws extra with
  | zero => rcases hg with rfl | rfl <;> simp [optimized, singleton_list hn h]
  | succ k ih =>
    rcases first_live h with done | ⟨a, ha, b, hb, hab, z, hz, hout, needed, hs, tail⟩
    · rcases hg with rfl | rfl <;> simp [optimized, singleton_list hn done]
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
        apply dispatch_complete (k := k) (extra := extra) (optimized k) hop hk (by omega) (by omega) (cuts_full hg hl)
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

theorem search_complete {g : W} (hg : g = goal ∨ g = ~~~goal) (n : ℕ) (inputs : List W)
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

/-- one operation of `dispatch` (join session: the check is cut into one lemma per first gate) -/
def dispatchOp (extra : ℕ) (next : ℕ → List W → Bool) (a b : W) (r : List W) (w : W) : Bool :=
  let v := sep w ||| cuts r
  ((v == -1) && next extra (w :: r)) ||
  ((extra != 0) && (((v ||| sep a == -1) && next (extra - 1) (w :: a :: r)) ||
                     ((v ||| sep b == -1) && next (extra - 1) (w :: b :: r)))) ||
  ((extra ≥ 2) && (v ||| sep a ||| sep b == -1) && next (extra - 2) (w :: a :: b :: r))

theorem dispatch_ops (extra : ℕ) (next : ℕ → List W → Bool) (a b : W) (r : List W) :
    dispatch extra next a b r = (ops a b).any (dispatchOp extra next a b r) := rfl

/-- the search below the first gate: pair number `i` of the wires, operation number `j` -/
def part (n e : ℕ) (ws : List W) (i j : ℕ) : Bool :=
  dispatchOp e (optimized n) ((pairs ws).getD i (0, 0, [])).1 ((pairs ws).getD i (0, 0, [])).2.1
    ((pairs ws).getD i (0, 0, [])).2.2
    ((ops ((pairs ws).getD i (0, 0, [])).1 ((pairs ws).getD i (0, 0, [])).2.1).getD j 0)

/-- `part` with the pair and the new wire written out (so each lemma below starts from plain numbers) -/
theorem part_eq (n e : ℕ) (ws : List W) (i j : ℕ) (A B : W) (R : List W) (Z : W)
    (h1 : (pairs ws).getD i (0, 0, []) = (A, B, R)) (h2 : (ops A B).getD j 0 = Z) :
    part n e ws i j = dispatchOp e (optimized n) A B R Z := by
  simp only [part, h1, h2]

theorem optimized_split (n e : ℕ) (ws : List W) (L : ℕ) (hL : (pairs ws).length = L)
    (hg : (ws == [goal] || ws == [~~~goal]) = false)
    (h : ∀ i, i < L → ∀ j, j < 4 → part n e ws i j = false) : optimized (n + 1) e ws = false := by
  simp only [optimized, hg, Bool.false_or, List.any_eq_false]
  rintro ⟨a, b, r⟩ hx
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hx
  simp only [dispatch_ops, List.any_eq_true, not_exists, not_and, Bool.not_eq_true]
  intro w hw
  obtain ⟨j, hj, hwj⟩ := List.mem_iff_getElem.mp hw
  have hj4 : j < 4 := by simpa [ops] using hj
  have h2 := h i (hL ▸ hi) j hj4
  simp only [part, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some, he,
    List.getElem?_eq_getElem hj, hwj] at h2
  exact h2

theorem search_split (n : ℕ) (inputs : List W)
    (hmain : optimized n (n + 1 - inputs.length) inputs = false)
    (hrest : (inputs.sublists.any fun ws =>
      (!(ws == inputs)) && (decide (ws.length ≤ n+1) && (cuts ws == -1) && optimized n (n+1-ws.length) ws)) = false) :
    search n inputs = false := by
  simp only [search, List.any_eq_false] at hrest ⊢
  intro ws hws
  by_cases e : ws = inputs
  · subst e; simp [hmain]
  · have h := hrest ws hws
    simpa [e] using h

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def holds (av : Finset W) (z : W) : Prop :=
  z = 0 ∨ z = ~~~0 ∨ ∃ a ∈ av, z = a ∨ z = ~~~a

theorem holds_insert {av : Finset W} {z a : W} (h : holds av z) : holds (insert a av) z := by
  rcases h with h|h|⟨u,hu,he⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨u,Finset.mem_insert_of_mem hu,he⟩)

theorem holds_not {av : Finset W} {z : W} (h : holds av z) : holds av (~~~z) := by
  rcases h with rfl|rfl|⟨a,ha,he⟩
  · exact .inr (.inl rfl)
  · exact .inl BitVec.not_not
  · rcases he with he|he <;> rw [he]
    · exact .inr (.inr ⟨a, ha, .inr rfl⟩)
    · exact .inr (.inr ⟨a, ha, .inl BitVec.not_not⟩)

def reachable (av : Finset W) (z : W) : Prop :=
  holds av z ∨ ∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ w ∈ basicOps a b, holds (insert w av) z

theorem reachable_not {av : Finset W} {z : W} (h : reachable av z) : reachable av (~~~z) := by
  rcases h with h|⟨a,ha,b,hb,ne,w,hop,hw⟩
  · exact .inl (holds_not h)
  · exact .inr ⟨a,ha,b,hb,ne,w,hop,holds_not hw⟩

set_option maxRecDepth 5000 in
theorem and_reach {av : Finset W} {x y : W} (hx : holds av x) (hy : holds av y) :
    reachable av (x &&& y) := by
  have const : holds av (0 : W) := .inl rfl
  have oldx := hx
  rcases hx with rfl|rfl|⟨a,ha,ea⟩
  · rw [show (0 : W) &&& y = 0 from BitVec.zero_and]; exact .inl const
  · change reachable av (BitVec.allOnes 236 &&& y)
    rw [BitVec.allOnes_and]; exact .inl hy
  rcases hy with rfl|rfl|⟨b,hb,eb⟩
  · rw [show x &&& (0 : W) = 0 from BitVec.and_zero]; exact .inl const
  · change reachable av (x &&& BitVec.allOnes 236)
    rw [BitVec.and_allOnes]; exact .inl oldx
  by_cases h : a = b
  · subst b
    rcases ea with ea|ea <;> rcases eb with eb|eb <;> rw [ea,eb] <;>
      simp only [BitVec.and_self, BitVec.and_not_self, BitVec.not_and_self] <;>
      first | exact .inl const | exact .inl (.inr (.inr ⟨a,ha,.inl rfl⟩)) |
        exact .inl (.inr (.inr ⟨a,ha,.inr rfl⟩))
  have add (w : W) (hw : w ∈ basicOps a b) (z : W) (hz : z = w ∨ z = ~~~w) :
      reachable av z :=
    .inr ⟨a,ha,b,hb,h,w,hw,.inr (.inr ⟨w,Finset.mem_insert_self ..,hz⟩)⟩
  rcases ea with ea|ea <;> rcases eb with eb|eb <;> rw [ea,eb]
  · exact add _ (by simp [basicOps,ops] : a &&& b ∈ basicOps a b) _ (.inl rfl)
  · exact add _ (by simp [basicOps,ops] : a &&& ~~~b ∈ basicOps a b) _ (.inl rfl)
  · exact add _ (by simp [basicOps,ops] : b &&& ~~~a ∈ basicOps a b) _ (.inl (BitVec.and_comm ..))
  · exact add _ (by simp [basicOps,ops] : a ||| b ∈ basicOps a b) _ (.inr BitVec.not_or.symm)

theorem or_reach {av : Finset W} {x y : W} (hx : holds av x) (hy : holds av y) :
    reachable av (x ||| y) := by
  simpa only [BitVec.not_and, BitVec.not_not] using reachable_not (and_reach (holds_not hx) (holds_not hy))

private def bit (k : Fin 236) (z : W) : Bool := z[k.val]
private def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private theorem read_bit (w : List W) (i : ℕ) (k : Fin 236) :
    (w.map (bit k)).getD i false = bit k (w.getD i 0) := by
  by_cases h : i < w.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_none (Nat.le_of_not_gt h), bit]

def legal (g : Gate) : Prop := (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2

def action (w : List W) (g : Gate) : W := match g.op with
  | .not => ~~~(g.inputs.head?.map (fun i => w.getD i 0)).getD 0
  | .and => (g.inputs.map fun i => w.getD i 0).foldr (· &&& ·) (~~~0)
  | .or => (g.inputs.map fun i => w.getD i 0).foldr (· ||| ·) 0
  | _ => 0

set_option maxRecDepth 5000 in
theorem action_spec (w : List W) (g : Gate) (hg : legal g) (k : Fin 236) :
    step (w.map (bit k)) g = (w ++ [action w g]).map (bit k) := by
  obtain ⟨op,args⟩ := g
  obtain ⟨hop,cap⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change args.length ≤ 2 at cap
  rcases args with _|⟨i,_|⟨j,_|⟨u,tail⟩⟩⟩ <;> simp at cap
  all_goals have bit0 : (0 : W)[k.val] = false := by change (0#236)[k.val] = false; simp
  all_goals rcases hop with rfl|rfl|rfl <;>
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

theorem available_read {av : Finset W} {w : List W} (hw : ∀ u ∈ w, holds av u) (i : ℕ) :
    holds av (w.getD i 0) := by
  by_cases h : i < w.length
  · exact hw _ (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h])
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt h)]
    exact .inl rfl

set_option maxRecDepth 5000 in
theorem gate_reach (w : List W) (av : Finset W) (hw : ∀ u ∈ w, holds av u)
    (g : Gate) (hg : legal g) :
    if isBinary g then reachable av (action w g) else holds av (action w g) := by
  obtain ⟨op,args⟩ := g
  obtain ⟨hop,cap⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change args.length ≤ 2 at cap
  rcases args with _|⟨i,_|⟨j,_|⟨u,tail⟩⟩⟩ <;> simp at cap
  all_goals rcases hop with rfl|rfl|rfl <;> simp only [isBinary,Bool.false_eq_true,ite_false,ite_true,
    action,List.head?_nil,List.head?_cons,List.map_nil,List.map_cons,List.foldr_nil,List.foldr_cons,
    Option.map_none,Option.map_some,Option.getD_none,Option.getD_some,
    show ∀ x : W, x ||| (0 : W) = x from fun x => BitVec.or_zero,
    show ∀ x : W, x &&& ~~~0 = x from fun x => BitVec.and_allOnes]
  all_goals first
    | exact .inl (.inl rfl)
    | exact .inl (.inr (.inl rfl))
    | exact .inr (.inl rfl)
    | exact .inl (available_read hw _)
    | exact holds_not (available_read hw _)
    | exact and_reach (available_read hw _) (available_read hw _)
    | exact or_reach (available_read hw _) (available_read hw _)

set_option maxRecDepth 4000 in
theorem compile (gs : List Gate) (out : ℕ) (hg : ∀ g ∈ gs, legal g)
    (w : List W) (av : Finset W) (hw : ∀ u ∈ w, holds av u)
    (he : ∀ k, (gs.foldl step (w.map (bit k))).getD out false = bit k (~~~goal)) :
    ∃ t, (t = goal ∨ t = ~~~goal) ∧ build basicOps t (binaryCost gs) av := by
  induction gs generalizing w av with
  | nil =>
    have hv : w.getD out 0 = ~~~goal := by
      apply BitVec.eq_of_getElem_eq
      intro i hi
      simpa only [List.foldl_nil, read_bit, bit] using he ⟨i,hi⟩
    have h := hv ▸ available_read hw out
    rcases h with zero|ones|⟨t,ht,eq|eq⟩
    · exact False.elim ((by decide : ~~~goal ≠ 0) zero)
    · exact False.elim ((by decide : ~~~goal ≠ ~~~0) ones)
    · exact ⟨t, .inr eq.symm, ht⟩
    · exact ⟨t, .inl (by simpa only [BitVec.not_not] using congrArg (fun w : W => ~~~w) eq.symm), ht⟩
  | cons g gs ih =>
    let z := action w g
    have stepOK := action_spec w g (hg g (by simp))
    have nextEval : ∀ k, (gs.foldl step ((w ++ [z]).map (bit k))).getD out false = bit k (~~~goal) := by
      intro k; simpa only [List.foldl_cons, stepOK] using he k
    have tail := ih (fun t ht => hg t (by simp [ht])) (w ++ [z])
    have cont (A : Finset W) (hold : ∀ u ∈ w, holds A u) (new : holds A z) :=
      tail A (by
        intro u hu
        rcases List.mem_append.mp hu with hu|hu
        · exact hold u hu
        · exact (List.mem_singleton.mp hu) ▸ new) nextEval
    have stepClass := gate_reach w av hw g (hg g (by simp))
    cases neg : isBinary g
    · simp only [neg,Bool.false_eq_true,ite_false] at stepClass
      simpa [binaryCost,neg] using cont av hw stepClass
    · simp only [neg,ite_true] at stepClass
      have len : binaryCost (g::gs) = binaryCost gs+1 := by simp [binaryCost,neg]
      rw [len]
      rcases stepClass with existing|⟨a,ha,b,hb,ne,new,op,rep⟩
      · obtain ⟨t,ht,run⟩ := cont av hw existing
        exact ⟨t,ht,Or.inl run⟩
      · obtain ⟨t,ht,run⟩ := cont (insert new av) (fun u hu => holds_insert (hw u hu)) rep
        exact ⟨t,ht,Or.inr ⟨a,ha,b,hb,ne,new,op,run⟩⟩

def target (x : Fin 7 → Bool) : Bool :=
  Nat.testBit (22706260632414198857156127470277432119) (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)

theorem bound_from_search (inputs : List W) (width : inputs.length = 7)
    (nd : inputs.Nodup) (reject : search 8 inputs = false)
    (sample : ∀ k : Fin 236,
      target (fun i => (inputs.getD i.val 0)[k.val]) = (~~~goal)[k.val])
    (gs : List Gate) (o : ℕ) (hg : ∀ g ∈ gs, legal g)
    (he : ∀ x : Fin 7 → Bool, Circuit.eval ⟨gs,o⟩ (List.ofFn x) = target x) :
    8 < binaryCost gs := by
  by_contra! low
  have init : ∀ u ∈ inputs, holds inputs.toFinset u := by
    intro u hu
    exact .inr (.inr ⟨u, List.mem_toFinset.mpr hu, .inl rfl⟩)
  have evaluate (k : Fin 236) :
      (gs.foldl step (inputs.map (bit k))).getD o false = bit k (~~~goal) := by
    let x (i : Fin 7) : Bool := bit k (inputs.getD i.val 0)
    have same : List.ofFn x = inputs.map (bit k) := by
      apply List.ext_getElem
      · simp [width]
      · intro i hi hj
        have hlt : i < inputs.length := by simpa using hj
        simp only [List.getElem_ofFn, List.getElem_map, x, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hlt, Option.getD_some]
    change Circuit.eval ⟨gs,o⟩ (inputs.map (bit k)) = bit k (~~~goal)
    rw [← same, he]
    exact sample k
  obtain ⟨t, ht, run⟩ := compile gs o hg inputs inputs.toFinset init evaluate
  have lift {a b : ℕ} (h : a ≤ b) (hr : build basicOps t a inputs.toFinset) :
      build basicOps t b inputs.toFinset := by
    induction h with
    | refl => exact hr
    | step _ ih => exact Or.inl ih
  exact Bool.noConfusion (reject.symm.trans (search_complete ht 8 inputs nd (lift low run)))

def rows : List W :=
  [(0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W),
   (0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W),
   (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W),
   (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W),
   (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W),
   (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W),
   (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)]

def witness : Circuit :=
  ⟨[⟨.or, [0, 2]⟩, ⟨.or, [7, 3]⟩, ⟨.and, [1, 8]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [2, 10]⟩, ⟨.or, [11, 4]⟩, ⟨.or, [12, 5]⟩, ⟨.and, [0, 13]⟩, ⟨.or, [14, 9]⟩, ⟨.not, [15]⟩], 16⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_0_0 : dispatchOp 2 (optimized 7) (0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W) (0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W)
    [(0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W), (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W), (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W), (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W), (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)]
    (0xfffffe01004010208804010040822400000000000000000000000000000#236 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_0_1 : dispatchOp 2 (optimized 7) (0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W) (0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W)
    [(0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W), (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W), (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W), (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W), (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)]
    (0xfffffffffffffffffffffffffffffdb7b6e01c0701c78fe0701c071efbf#236 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_0_2 : dispatchOp 2 (optimized 7) (0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W) (0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W)
    [(0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W), (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W), (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W), (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W), (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)]
    (0x000000a8aa2a8bc472a2a8aa2f3c182586e00000000781e00000001ef87#236 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_0_3 : dispatchOp 2 (optimized 7) (0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W) (0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W)
    [(0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W), (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W), (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W), (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W), (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)]
    (0x000001565595641b055956559041c19230001c0701c00e00701c0700038#236 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_1_0 : dispatchOp 2 (optimized 7) (0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W) (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W)
    [(0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W), (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W), (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W), (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W), (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)]
    (0xb6f6d8882208824412208822093e0000826000000000000000000000f80#236 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_1_1 : dispatchOp 2 (optimized 7) (0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W) (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W)
    [(0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W), (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W), (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W), (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W), (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)]
    (0xffffffbbeefbbfedfeefbbeeffbf7e6dcfe66198661fb1f98661987efc7#236 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_1_2 : dispatchOp 2 (optimized 7) (0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W) (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W)
    [(0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W), (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W), (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W), (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W), (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)]
    (0x49092621886219a0e886218866803c2504800000000781e00000001e007#236 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_1_3 : dispatchOp 2 (optimized 7) (0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W) (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W)
    [(0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W), (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W), (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W), (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W), (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)]
    (0x00000112449124090449124490014248490661986618301986619860040#236 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_2_0 : dispatchOp 2 (optimized 7) (0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W) (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W)
    [(0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W), (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W), (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W), (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W), (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)]
    (0xdb5b68a0280a03e00280a0280f84002504800000000780000000001e000#236 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_2_1 : dispatchOp 2 (optimized 7) (0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W) (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W)
    [(0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W), (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W), (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W), (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W), (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)]
    (0xffffffedfb7edff6ffb7edfb7ffebe6dcfe781e0781fc1fe0781e07ff87#236 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_2_2 : dispatchOp 2 (optimized 7) (0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W) (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W)
    [(0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W), (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W), (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W), (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W), (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)]
    (0x24a4960982609804f8260982603a3c0082600000000001e000000000f87#236 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_2_3 : dispatchOp 2 (optimized 7) (0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W) (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W)
    [(0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W), (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W), (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W), (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W), (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)]
    (0x00000144511444120511445110408248490781e07818401e0781e061000#236 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_3_0 : dispatchOp 2 (optimized 7) (0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W) (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W)
    [(0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W), (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W), (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W), (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W), (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)]
    (0xe39c70a9800a988022a6002a62080800000000000000000000000000000#236 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_3_1 : dispatchOp 2 (optimized 7) (0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W) (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W)
    [(0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W), (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W), (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W), (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W), (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)]
    (0xffffffffaa7ffbe4fffea9ffefbe3faff7e7fe007fe781fff801ff9ef87#236 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_3_2 : dispatchOp 2 (optimized 7) (0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W) (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W)
    [(0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W), (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W), (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W), (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W), (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)]
    (0x1c638e002a600364d800a9800db6342586e00000000781e00000001ef87#236 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_3_3 : dispatchOp 2 (optimized 7) (0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W) (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W)
    [(0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W), (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W), (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W), (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W), (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)]
    (0x0000015600156000055800558000038a7107fe007fe0001ff801ff80000#236 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_4_0 : dispatchOp 2 (optimized 7) (0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W) (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W)
    [(0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W), (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W), (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W), (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W), (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)]
    (0xfc1f80a9aa60010042a6a98004101000000000000000000000000000000#236 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_4_1 : dispatchOp 2 (optimized 7) (0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W) (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W)
    [(0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W), (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W), (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W), (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W), (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)]
    (0xffffffffffea9be4ffffffaa6fbe3ff5fee7ffff800781fffffe001ef87#236 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_4_2 : dispatchOp 2 (optimized 7) (0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W) (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W)
    [(0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W), (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W), (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W), (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W), (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)]
    (0x03e07e00000a9ae4b800002a6bae2c2586e00000000781e00000001ef87#236 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_4_3 : dispatchOp 2 (optimized 7) (0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W) (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W)
    [(0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W), (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W), (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W), (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W), (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)]
    (0x000001565580000005595600000003d07807ffff8000001ffffe0000000#236 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_5_0 : dispatchOp 2 (optimized 7) (0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W) (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)
    [(0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W), (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W), (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W), (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W), (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W)]
    (0xffe004a9aa6a9be4f80000000020002500000000000781e000000000000#236 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_5_1 : dispatchOp 2 (optimized 7) (0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W) (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)
    [(0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W), (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W), (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W), (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W), (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W)]
    (0xfffffffffffffffffaa6a9aa6fbe3fff86f7ffffffffffe00000001ef87#236 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_5_2 : dispatchOp 2 (optimized 7) (0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W) (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)
    [(0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W), (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W), (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W), (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W), (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W)]
    (0x001ffa000000000002a6a9aa6f9e3c0086e00000000000000000001ef87#236 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_5_3 : dispatchOp 2 (optimized 7) (0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W) (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)
    [(0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W), (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W), (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W), (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W), (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W)]
    (0x000001565595641b00000000000003da0017fffffff87e0000000000000#236 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_6_0 : dispatchOp 2 (optimized 7) (0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W) (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W)
    [(0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W), (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W), (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W), (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W), (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)]
    (0xb6f6d912449124090449124490034000000000000000000000000000000#236 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_6_1 : dispatchOp 2 (optimized 7) (0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W) (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W)
    [(0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W), (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W), (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W), (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W), (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)]
    (0xffffffdf77ddf67f9f7ddf77d9ffe7dafb667d9f67d83e19f67d9f60ff8#236 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_6_2 : dispatchOp 2 (optimized 7) (0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W) (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W)
    [(0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W), (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W), (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W), (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W), (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)]
    (0x49092645114450328914451140c0a59230001c0701c00e00701c0700038#236 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_6_3 : dispatchOp 2 (optimized 7) (0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W) (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W)
    [(0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W), (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W), (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W), (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W), (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)]
    (0x000000882208824412208822093c0248cb6661986618301986619860fc0#236 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_7_0 : dispatchOp 2 (optimized 7) (0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W) (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W)
    [(0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W), (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W), (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W), (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W), (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)]
    (0xdb5b6944511444320511445110c08000000000000000000000000000000#236 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_7_1 : dispatchOp 2 (optimized 7) (0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W) (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W)
    [(0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W), (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W), (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W), (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W), (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)]
    (0xfffffff77ddf77fb8fddf77ddfc7e7ff7d879de779dfce1e779de77f038#236 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_7_2 : dispatchOp 2 (optimized 7) (0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W) (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W)
    [(0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W), (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W), (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W), (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W), (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)]
    (0x24a4961304c13009884c1304c003659230001c0701c00e00701c0700038#236 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_7_3 : dispatchOp 2 (optimized 7) (0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W) (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W)
    [(0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W), (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W), (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W), (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W), (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)]
    (0x000000a0280a03c00280a0280f04026d4d8781e0781fc01e0781e07f000#236 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_8_0 : dispatchOp 2 (optimized 7) (0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W) (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W)
    [(0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W), (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W), (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W), (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W), (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)]
    (0xe39c715700157000055c0055c000018230001c0001c0000070000700000#236 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_8_1 : dispatchOp 2 (optimized 7) (0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W) (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W)
    [(0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W), (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W), (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W), (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W), (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)]
    (0xffffffffd5dffcbbafff577ff2cbef9a7107fe077fe00e1ff81dff80038#236 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_8_2 : dispatchOp 2 (optimized 7) (0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W) (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W)
    [(0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W), (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W), (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W), (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W), (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)]
    (0x1c638e0055c0043b8801570010c3e4100000000700000e00001c0000038#236 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_8_3 : dispatchOp 2 (optimized 7) (0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W) (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W)
    [(0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W), (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W), (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W), (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W), (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)]
    (0x000000a8800a888022a2002a22080a084107e2007e20001f8801f880000#236 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_9_0 : dispatchOp 2 (optimized 7) (0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W) (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W)
    [(0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W), (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W), (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W), (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W), (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)]
    (0xfc1f815755c00000055d57000000019030001c0700000000701c0000000#236 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_9_1 : dispatchOp 2 (optimized 7) (0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W) (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W)
    [(0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W), (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W), (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W), (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W), (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)]
    (0xfffffffffff5753bcfffffd5d4d3f7d27807ffff81c00e1ffffe0700038#236 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_9_2 : dispatchOp 2 (optimized 7) (0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W) (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W)
    [(0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W), (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W), (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W), (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W), (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)]
    (0x03e07e000015743b88000055d0c3e4020000000001c00e0000000700038#236 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_9_3 : dispatchOp 2 (optimized 7) (0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W) (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W)
    [(0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W), (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W), (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W), (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W), (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)]
    (0x000000a8aa20010042a2a880041012404807e3f88000001f8fe20000000#236 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_10_0 : dispatchOp 2 (optimized 7) (0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W) (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)
    [(0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W), (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W), (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W), (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W), (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W)]
    (0xffe0055755d5743b880000000000019200001c0701c00e0000000000000#236 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_10_1 : dispatchOp 2 (optimized 7) (0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W) (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)
    [(0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W), (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W), (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W), (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W), (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W)]
    (0xfffffffffffffffffd5d5755d0e3e7ff3017ffffffffffe0701c0700038#236 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_10_2 : dispatchOp 2 (optimized 7) (0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W) (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)
    [(0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W), (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W), (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W), (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W), (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W)]
    (0x001ffa0000000000055d5755d0c3e4003000000000000000701c0700038#236 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_10_3 : dispatchOp 2 (optimized 7) (0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W) (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)
    [(0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W), (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W), (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W), (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W), (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W)]
    (0x000000a8aa2a8bc4700000000020026d0017e3f8fe3ff1e000000000000#236 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_11_0 : dispatchOp 2 (optimized 7) (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W) (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W)
    [(0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W), (0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W), (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W), (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W), (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)]
    (0x92524980601806400601806019040248490601806018001806018060000#236 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_11_1 : dispatchOp 2 (optimized 7) (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W) (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W)
    [(0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W), (0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W), (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W), (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W), (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)]
    (0xfffff9fe7f9fe7ff17f9fe7f9fffc26dcfe7e1f87e1ff01f87e1f87ffc0#236 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_11_2 : dispatchOp 2 (optimized 7) (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W) (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W)
    [(0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W), (0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W), (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W), (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W), (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)]
    (0x24a4901a0681a00d10681a06803b4000826060180600300180601800fc0#236 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_11_3 : dispatchOp 2 (optimized 7) (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W) (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W)
    [(0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W), (0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W), (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W), (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W), (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)]
    (0x49092064190641b20190641906c08025048180601807c0060180601f000#236 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_12_0 : dispatchOp 2 (optimized 7) (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W) (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W)
    [(0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W), (0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W), (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W), (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W), (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)]
    (0xa294519a0019a0000668006680080208410660006600001980019800000#236 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_12_1 : dispatchOp 2 (optimized 7) (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W) (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W)
    [(0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W), (0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W), (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W), (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W), (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)]
    (0xf7fef9ffe69ffecd37ff9a7ffb3f4bcafb67ff987ff8301ffe61ffe0fc0#236 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_12_2 : dispatchOp 2 (optimized 7) (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W) (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W)
    [(0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W), (0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W), (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W), (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W), (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)]
    (0x146288006680064d10019a00193740408a6001980018300006600060fc0#236 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_12_3 : dispatchOp 2 (optimized 7) (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W) (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W)
    [(0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W), (0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W), (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W), (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W), (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)]
    (0x4108206580065880219600196200098230019e0019e0000678006780000#236 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_13_0 : dispatchOp 2 (optimized 7) (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W) (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W)
    [(0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W), (0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W), (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W), (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W), (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)]
    (0xb416819a6680000006699a0000100240480661980000001986600000000#236 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_13_1 : dispatchOp 2 (optimized 7) (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W) (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W)
    [(0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W), (0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W), (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W), (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W), (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)]
    (0xfeffd9fffff9a74d57ffffe69d3f53d8fb67ffffe618301fffff9860fc0#236 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_13_2 : dispatchOp 2 (optimized 7) (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W) (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W)
    [(0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W), (0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W), (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W), (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W), (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)]
    (0x02e058000019a64d10000066992f4008836000006618300000019860fc0#236 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_13_3 : dispatchOp 2 (optimized 7) (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W) (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W)
    [(0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W), (0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W), (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W), (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W), (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)]
    (0x4809006599600100419665800400119030019e6780000006799e0000000#236 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_14_0 : dispatchOp 2 (optimized 7) (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W) (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)
    [(0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W), (0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W), (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W), (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W), (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W)]
    (0xb6e0019a6699a64d1000000000200248000661986618300000000000000#236 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_14_1 : dispatchOp 2 (optimized 7) (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W) (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)
    [(0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W), (0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W), (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W), (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W), (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W)]
    (0xfff6ddfffffffffffe699a66993f43ffcb77fffffffffff986619860fc0#236 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_14_2 : dispatchOp 2 (optimized 7) (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W) (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)
    [(0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W), (0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W), (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W), (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W), (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W)]
    (0x0016d8000000000006699a66991f4000cb6000000000001986619860fc0#236 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_14_3 : dispatchOp 2 (optimized 7) (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W) (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)
    [(0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W), (0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W), (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W), (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W), (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W)]
    (0x49000465996659b2e8000000000001b700119e6799e7cfe000000000000#236 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_15_0 : dispatchOp 2 (optimized 7) (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W) (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W)
    [(0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W), (0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W), (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W), (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W), (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)]
    (0xc31861e4001e40800790007902000208410780007800001e0001e000000#236 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_15_1 : dispatchOp 2 (optimized 7) (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W) (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W)
    [(0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W), (0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W), (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W), (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W), (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)]
    (0xfbdf79fff91ffff227ffe47fffcc8bef7d87ffe07fffc01fff81ffff000#236 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_15_2 : dispatchOp 2 (optimized 7) (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W) (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W)
    [(0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W), (0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W), (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W), (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W), (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)]
    (0x18430800790007720001e4001dc480650c8001e0001fc0000780007f000#236 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_15_3 : dispatchOp 2 (optimized 7) (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W) (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W)
    [(0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W), (0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W), (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W), (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W), (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)]
    (0x2084101b8001b800206e0006e008098230007e0007e00001f8001f80000#236 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_16_0 : dispatchOp 2 (optimized 7) (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W) (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W)
    [(0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W), (0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W), (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W), (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W), (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)]
    (0xd81b01e4790001000791e40004000240480781e00000001e07800000000#236 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_16_1 : dispatchOp 2 (optimized 7) (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W) (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W)
    [(0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W), (0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W), (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W), (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W), (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)]
    (0xff5fe9fffffe47f247fffff91fd493fd7d87fffff81fc01fffffe07f000#236 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_16_2 : dispatchOp 2 (optimized 7) (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W) (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W)
    [(0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W), (0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W), (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W), (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W), (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)]
    (0x03406800001e46f2000000791bc4802d05800000781fc0000001e07f000#236 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_16_3 : dispatchOp 2 (optimized 7) (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W) (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W)
    [(0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W), (0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W), (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W), (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W), (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)]
    (0x2404801b86e00000406e1b800010119030007e1f80000001f87e0000000#236 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_17_0 : dispatchOp 2 (optimized 7) (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W) (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)
    [(0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W), (0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W), (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W), (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W), (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W)]
    (0xdb4001e4791e47f2000000000000026d000781e0781fc00000000000000#236 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_17_1 : dispatchOp 2 (optimized 7) (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W) (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)
    [(0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W), (0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W), (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W), (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W), (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W)]
    (0xfffb6dffffffffffff91e4791fe483ff4d97fffffffffffe0781e07f000#236 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_17_2 : dispatchOp 2 (optimized 7) (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W) (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)
    [(0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W), (0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W), (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W), (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W), (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W)]
    (0x001b6800000000000791e4791fc480004d8000000000001e0781e07f000#236 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_17_3 : dispatchOp 2 (optimized 7) (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W) (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)
    [(0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W), (0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W), (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W), (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W), (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W)]
    (0x24a0041b86e1b80df80000000020019200107e1f87e03fe000000000000#236 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_18_0 : dispatchOp 2 (optimized 7) (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W) (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W)
    [(0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W), (0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W), (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W), (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W), (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)]
    (0xe01c01ff8000000007fe0000000003807007fe000000001ff8000000000#236 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_18_1 : dispatchOp 2 (optimized 7) (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W) (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W)
    [(0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W), (0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W), (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W), (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W), (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)]
    (0xff9ff1fffffff98067ffffffe6181bda7907ffffffe0001fffffff80000#236 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_18_2 : dispatchOp 2 (optimized 7) (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W) (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W)
    [(0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W), (0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W), (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W), (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W), (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)]
    (0x03807000001ff8802000007fe208080a010000007fe000000001ff80000#236 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_18_3 : dispatchOp 2 (optimized 7) (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W) (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W)
    [(0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W), (0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W), (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W), (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W), (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)]
    (0x1c0380007fe001004001ff8004101050080001ff8000000007fe0000000#236 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_19_0 : dispatchOp 2 (optimized 7) (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W) (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)
    [(0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W), (0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W), (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W), (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W), (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W)]
    (0xe38001ff801ff880200000000000038a0007fe007fe0000000000000000#236 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_19_1 : dispatchOp 2 (optimized 7) (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W) (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)
    [(0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W), (0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W), (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W), (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W), (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W)]
    (0xfffc75fffffffffffffe007fe2280bff7117fffffffffffff801ff80000#236 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_19_2 : dispatchOp 2 (optimized 7) (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W) (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)
    [(0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W), (0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W), (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W), (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W), (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W)]
    (0x001c70000000000007fe007fe2080800710000000000001ff801ff80000#236 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_19_3 : dispatchOp 2 (optimized 7) (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W) (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)
    [(0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W), (0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W), (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W), (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W), (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W)]
    (0x1c6004007fe0077fd800000000200075001001ff801fffe000000000000#236 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_20_0 : dispatchOp 2 (optimized 7) (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W) (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)
    [(0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W), (0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W), (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W), (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W), (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W)]
    (0xfc0001ffffe0010040000000000003d00007ffff8000000000000000000#236 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_20_1 : dispatchOp 2 (optimized 7) (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W) (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)
    [(0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W), (0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W), (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W), (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W), (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W)]
    (0xffff85ffffffffffffffff80043013ff7817fffffffffffffffe0000000#236 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_20_2 : dispatchOp 2 (optimized 7) (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W) (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)
    [(0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W), (0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W), (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W), (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W), (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W)]
    (0x001f80000000000007ffff8004101000780000000000001ffffe0000000#236 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_20_3 : dispatchOp 2 (optimized 7) (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W) (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)
    [(0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W), (0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W), (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W), (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W), (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W)]
    (0x03e00400001ffeffb80000000020002f001000007fffffe000000000000#236 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject : search 8 rows = false := by
  refine search_split 8 rows ?_ (by decide +kernel)
  refine optimized_split 7 2 rows 21 (by decide +kernel) (by decide +kernel) ?_
  intro i hi j hj
  interval_cases i
  · interval_cases j
    · exact (part_eq 7 2 rows 0 0 (0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W) (0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W)
        [(0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W), (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W), (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W), (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W), (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)]
        (0xfffffe01004010208804010040822400000000000000000000000000000#236 : W) (by decide +kernel) (by decide +kernel)).trans p_0_0
    · exact (part_eq 7 2 rows 0 1 (0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W) (0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W)
        [(0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W), (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W), (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W), (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W), (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)]
        (0xfffffffffffffffffffffffffffffdb7b6e01c0701c78fe0701c071efbf#236 : W) (by decide +kernel) (by decide +kernel)).trans p_0_1
    · exact (part_eq 7 2 rows 0 2 (0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W) (0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W)
        [(0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W), (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W), (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W), (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W), (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)]
        (0x000000a8aa2a8bc472a2a8aa2f3c182586e00000000781e00000001ef87#236 : W) (by decide +kernel) (by decide +kernel)).trans p_0_2
    · exact (part_eq 7 2 rows 0 3 (0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W) (0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W)
        [(0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W), (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W), (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W), (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W), (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)]
        (0x000001565595641b055956559041c19230001c0701c00e00701c0700038#236 : W) (by decide +kernel) (by decide +kernel)).trans p_0_3
  · interval_cases j
    · exact (part_eq 7 2 rows 1 0 (0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W) (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W)
        [(0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W), (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W), (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W), (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W), (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)]
        (0xb6f6d8882208824412208822093e0000826000000000000000000000f80#236 : W) (by decide +kernel) (by decide +kernel)).trans p_1_0
    · exact (part_eq 7 2 rows 1 1 (0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W) (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W)
        [(0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W), (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W), (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W), (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W), (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)]
        (0xffffffbbeefbbfedfeefbbeeffbf7e6dcfe66198661fb1f98661987efc7#236 : W) (by decide +kernel) (by decide +kernel)).trans p_1_1
    · exact (part_eq 7 2 rows 1 2 (0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W) (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W)
        [(0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W), (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W), (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W), (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W), (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)]
        (0x49092621886219a0e886218866803c2504800000000781e00000001e007#236 : W) (by decide +kernel) (by decide +kernel)).trans p_1_2
    · exact (part_eq 7 2 rows 1 3 (0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W) (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W)
        [(0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W), (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W), (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W), (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W), (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)]
        (0x00000112449124090449124490014248490661986618301986619860040#236 : W) (by decide +kernel) (by decide +kernel)).trans p_1_3
  · interval_cases j
    · exact (part_eq 7 2 rows 2 0 (0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W) (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W)
        [(0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W), (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W), (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W), (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W), (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)]
        (0xdb5b68a0280a03e00280a0280f84002504800000000780000000001e000#236 : W) (by decide +kernel) (by decide +kernel)).trans p_2_0
    · exact (part_eq 7 2 rows 2 1 (0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W) (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W)
        [(0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W), (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W), (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W), (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W), (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)]
        (0xffffffedfb7edff6ffb7edfb7ffebe6dcfe781e0781fc1fe0781e07ff87#236 : W) (by decide +kernel) (by decide +kernel)).trans p_2_1
    · exact (part_eq 7 2 rows 2 2 (0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W) (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W)
        [(0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W), (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W), (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W), (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W), (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)]
        (0x24a4960982609804f8260982603a3c0082600000000001e000000000f87#236 : W) (by decide +kernel) (by decide +kernel)).trans p_2_2
    · exact (part_eq 7 2 rows 2 3 (0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W) (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W)
        [(0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W), (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W), (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W), (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W), (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)]
        (0x00000144511444120511445110408248490781e07818401e0781e061000#236 : W) (by decide +kernel) (by decide +kernel)).trans p_2_3
  · interval_cases j
    · exact (part_eq 7 2 rows 3 0 (0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W) (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W)
        [(0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W), (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W), (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W), (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W), (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)]
        (0xe39c70a9800a988022a6002a62080800000000000000000000000000000#236 : W) (by decide +kernel) (by decide +kernel)).trans p_3_0
    · exact (part_eq 7 2 rows 3 1 (0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W) (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W)
        [(0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W), (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W), (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W), (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W), (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)]
        (0xffffffffaa7ffbe4fffea9ffefbe3faff7e7fe007fe781fff801ff9ef87#236 : W) (by decide +kernel) (by decide +kernel)).trans p_3_1
    · exact (part_eq 7 2 rows 3 2 (0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W) (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W)
        [(0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W), (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W), (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W), (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W), (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)]
        (0x1c638e002a600364d800a9800db6342586e00000000781e00000001ef87#236 : W) (by decide +kernel) (by decide +kernel)).trans p_3_2
    · exact (part_eq 7 2 rows 3 3 (0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W) (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W)
        [(0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W), (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W), (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W), (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W), (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)]
        (0x0000015600156000055800558000038a7107fe007fe0001ff801ff80000#236 : W) (by decide +kernel) (by decide +kernel)).trans p_3_3
  · interval_cases j
    · exact (part_eq 7 2 rows 4 0 (0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W) (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W)
        [(0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W), (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W), (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W), (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W), (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)]
        (0xfc1f80a9aa60010042a6a98004101000000000000000000000000000000#236 : W) (by decide +kernel) (by decide +kernel)).trans p_4_0
    · exact (part_eq 7 2 rows 4 1 (0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W) (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W)
        [(0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W), (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W), (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W), (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W), (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)]
        (0xffffffffffea9be4ffffffaa6fbe3ff5fee7ffff800781fffffe001ef87#236 : W) (by decide +kernel) (by decide +kernel)).trans p_4_1
    · exact (part_eq 7 2 rows 4 2 (0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W) (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W)
        [(0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W), (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W), (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W), (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W), (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)]
        (0x03e07e00000a9ae4b800002a6bae2c2586e00000000781e00000001ef87#236 : W) (by decide +kernel) (by decide +kernel)).trans p_4_2
    · exact (part_eq 7 2 rows 4 3 (0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W) (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W)
        [(0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W), (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W), (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W), (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W), (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)]
        (0x000001565580000005595600000003d07807ffff8000001ffffe0000000#236 : W) (by decide +kernel) (by decide +kernel)).trans p_4_3
  · interval_cases j
    · exact (part_eq 7 2 rows 5 0 (0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W) (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)
        [(0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W), (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W), (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W), (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W), (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W)]
        (0xffe004a9aa6a9be4f80000000020002500000000000781e000000000000#236 : W) (by decide +kernel) (by decide +kernel)).trans p_5_0
    · exact (part_eq 7 2 rows 5 1 (0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W) (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)
        [(0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W), (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W), (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W), (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W), (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W)]
        (0xfffffffffffffffffaa6a9aa6fbe3fff86f7ffffffffffe00000001ef87#236 : W) (by decide +kernel) (by decide +kernel)).trans p_5_1
    · exact (part_eq 7 2 rows 5 2 (0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W) (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)
        [(0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W), (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W), (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W), (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W), (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W)]
        (0x001ffa000000000002a6a9aa6f9e3c0086e00000000000000000001ef87#236 : W) (by decide +kernel) (by decide +kernel)).trans p_5_2
    · exact (part_eq 7 2 rows 5 3 (0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W) (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)
        [(0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W), (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W), (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W), (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W), (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W)]
        (0x000001565595641b00000000000003da0017fffffff87e0000000000000#236 : W) (by decide +kernel) (by decide +kernel)).trans p_5_3
  · interval_cases j
    · exact (part_eq 7 2 rows 6 0 (0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W) (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W)
        [(0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W), (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W), (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W), (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W), (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)]
        (0xb6f6d912449124090449124490034000000000000000000000000000000#236 : W) (by decide +kernel) (by decide +kernel)).trans p_6_0
    · exact (part_eq 7 2 rows 6 1 (0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W) (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W)
        [(0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W), (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W), (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W), (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W), (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)]
        (0xffffffdf77ddf67f9f7ddf77d9ffe7dafb667d9f67d83e19f67d9f60ff8#236 : W) (by decide +kernel) (by decide +kernel)).trans p_6_1
    · exact (part_eq 7 2 rows 6 2 (0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W) (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W)
        [(0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W), (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W), (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W), (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W), (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)]
        (0x49092645114450328914451140c0a59230001c0701c00e00701c0700038#236 : W) (by decide +kernel) (by decide +kernel)).trans p_6_2
    · exact (part_eq 7 2 rows 6 3 (0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W) (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W)
        [(0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W), (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W), (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W), (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W), (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)]
        (0x000000882208824412208822093c0248cb6661986618301986619860fc0#236 : W) (by decide +kernel) (by decide +kernel)).trans p_6_3
  · interval_cases j
    · exact (part_eq 7 2 rows 7 0 (0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W) (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W)
        [(0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W), (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W), (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W), (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W), (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)]
        (0xdb5b6944511444320511445110c08000000000000000000000000000000#236 : W) (by decide +kernel) (by decide +kernel)).trans p_7_0
    · exact (part_eq 7 2 rows 7 1 (0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W) (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W)
        [(0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W), (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W), (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W), (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W), (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)]
        (0xfffffff77ddf77fb8fddf77ddfc7e7ff7d879de779dfce1e779de77f038#236 : W) (by decide +kernel) (by decide +kernel)).trans p_7_1
    · exact (part_eq 7 2 rows 7 2 (0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W) (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W)
        [(0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W), (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W), (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W), (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W), (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)]
        (0x24a4961304c13009884c1304c003659230001c0701c00e00701c0700038#236 : W) (by decide +kernel) (by decide +kernel)).trans p_7_2
    · exact (part_eq 7 2 rows 7 3 (0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W) (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W)
        [(0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W), (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W), (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W), (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W), (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)]
        (0x000000a0280a03c00280a0280f04026d4d8781e0781fc01e0781e07f000#236 : W) (by decide +kernel) (by decide +kernel)).trans p_7_3
  · interval_cases j
    · exact (part_eq 7 2 rows 8 0 (0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W) (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W)
        [(0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W), (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W), (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W), (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W), (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)]
        (0xe39c715700157000055c0055c000018230001c0001c0000070000700000#236 : W) (by decide +kernel) (by decide +kernel)).trans p_8_0
    · exact (part_eq 7 2 rows 8 1 (0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W) (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W)
        [(0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W), (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W), (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W), (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W), (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)]
        (0xffffffffd5dffcbbafff577ff2cbef9a7107fe077fe00e1ff81dff80038#236 : W) (by decide +kernel) (by decide +kernel)).trans p_8_1
    · exact (part_eq 7 2 rows 8 2 (0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W) (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W)
        [(0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W), (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W), (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W), (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W), (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)]
        (0x1c638e0055c0043b8801570010c3e4100000000700000e00001c0000038#236 : W) (by decide +kernel) (by decide +kernel)).trans p_8_2
    · exact (part_eq 7 2 rows 8 3 (0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W) (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W)
        [(0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W), (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W), (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W), (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W), (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)]
        (0x000000a8800a888022a2002a22080a084107e2007e20001f8801f880000#236 : W) (by decide +kernel) (by decide +kernel)).trans p_8_3
  · interval_cases j
    · exact (part_eq 7 2 rows 9 0 (0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W) (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W)
        [(0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W), (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W), (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W), (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W), (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)]
        (0xfc1f815755c00000055d57000000019030001c0700000000701c0000000#236 : W) (by decide +kernel) (by decide +kernel)).trans p_9_0
    · exact (part_eq 7 2 rows 9 1 (0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W) (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W)
        [(0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W), (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W), (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W), (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W), (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)]
        (0xfffffffffff5753bcfffffd5d4d3f7d27807ffff81c00e1ffffe0700038#236 : W) (by decide +kernel) (by decide +kernel)).trans p_9_1
    · exact (part_eq 7 2 rows 9 2 (0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W) (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W)
        [(0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W), (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W), (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W), (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W), (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)]
        (0x03e07e000015743b88000055d0c3e4020000000001c00e0000000700038#236 : W) (by decide +kernel) (by decide +kernel)).trans p_9_2
    · exact (part_eq 7 2 rows 9 3 (0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W) (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W)
        [(0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W), (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W), (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W), (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W), (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)]
        (0x000000a8aa20010042a2a880041012404807e3f88000001f8fe20000000#236 : W) (by decide +kernel) (by decide +kernel)).trans p_9_3
  · interval_cases j
    · exact (part_eq 7 2 rows 10 0 (0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W) (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)
        [(0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W), (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W), (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W), (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W), (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W)]
        (0xffe0055755d5743b880000000000019200001c0701c00e0000000000000#236 : W) (by decide +kernel) (by decide +kernel)).trans p_10_0
    · exact (part_eq 7 2 rows 10 1 (0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W) (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)
        [(0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W), (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W), (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W), (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W), (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W)]
        (0xfffffffffffffffffd5d5755d0e3e7ff3017ffffffffffe0701c0700038#236 : W) (by decide +kernel) (by decide +kernel)).trans p_10_1
    · exact (part_eq 7 2 rows 10 2 (0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W) (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)
        [(0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W), (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W), (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W), (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W), (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W)]
        (0x001ffa0000000000055d5755d0c3e4003000000000000000701c0700038#236 : W) (by decide +kernel) (by decide +kernel)).trans p_10_2
    · exact (part_eq 7 2 rows 10 3 (0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W) (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)
        [(0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W), (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W), (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W), (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W), (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W)]
        (0x000000a8aa2a8bc4700000000020026d0017e3f8fe3ff1e000000000000#236 : W) (by decide +kernel) (by decide +kernel)).trans p_10_3
  · interval_cases j
    · exact (part_eq 7 2 rows 11 0 (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W) (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W)
        [(0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W), (0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W), (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W), (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W), (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)]
        (0x92524980601806400601806019040248490601806018001806018060000#236 : W) (by decide +kernel) (by decide +kernel)).trans p_11_0
    · exact (part_eq 7 2 rows 11 1 (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W) (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W)
        [(0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W), (0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W), (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W), (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W), (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)]
        (0xfffff9fe7f9fe7ff17f9fe7f9fffc26dcfe7e1f87e1ff01f87e1f87ffc0#236 : W) (by decide +kernel) (by decide +kernel)).trans p_11_1
    · exact (part_eq 7 2 rows 11 2 (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W) (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W)
        [(0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W), (0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W), (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W), (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W), (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)]
        (0x24a4901a0681a00d10681a06803b4000826060180600300180601800fc0#236 : W) (by decide +kernel) (by decide +kernel)).trans p_11_2
    · exact (part_eq 7 2 rows 11 3 (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W) (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W)
        [(0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W), (0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W), (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W), (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W), (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)]
        (0x49092064190641b20190641906c08025048180601807c0060180601f000#236 : W) (by decide +kernel) (by decide +kernel)).trans p_11_3
  · interval_cases j
    · exact (part_eq 7 2 rows 12 0 (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W) (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W)
        [(0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W), (0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W), (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W), (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W), (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)]
        (0xa294519a0019a0000668006680080208410660006600001980019800000#236 : W) (by decide +kernel) (by decide +kernel)).trans p_12_0
    · exact (part_eq 7 2 rows 12 1 (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W) (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W)
        [(0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W), (0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W), (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W), (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W), (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)]
        (0xf7fef9ffe69ffecd37ff9a7ffb3f4bcafb67ff987ff8301ffe61ffe0fc0#236 : W) (by decide +kernel) (by decide +kernel)).trans p_12_1
    · exact (part_eq 7 2 rows 12 2 (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W) (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W)
        [(0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W), (0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W), (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W), (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W), (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)]
        (0x146288006680064d10019a00193740408a6001980018300006600060fc0#236 : W) (by decide +kernel) (by decide +kernel)).trans p_12_2
    · exact (part_eq 7 2 rows 12 3 (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W) (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W)
        [(0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W), (0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W), (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W), (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W), (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)]
        (0x4108206580065880219600196200098230019e0019e0000678006780000#236 : W) (by decide +kernel) (by decide +kernel)).trans p_12_3
  · interval_cases j
    · exact (part_eq 7 2 rows 13 0 (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W) (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W)
        [(0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W), (0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W), (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W), (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W), (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)]
        (0xb416819a6680000006699a0000100240480661980000001986600000000#236 : W) (by decide +kernel) (by decide +kernel)).trans p_13_0
    · exact (part_eq 7 2 rows 13 1 (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W) (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W)
        [(0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W), (0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W), (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W), (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W), (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)]
        (0xfeffd9fffff9a74d57ffffe69d3f53d8fb67ffffe618301fffff9860fc0#236 : W) (by decide +kernel) (by decide +kernel)).trans p_13_1
    · exact (part_eq 7 2 rows 13 2 (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W) (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W)
        [(0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W), (0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W), (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W), (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W), (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)]
        (0x02e058000019a64d10000066992f4008836000006618300000019860fc0#236 : W) (by decide +kernel) (by decide +kernel)).trans p_13_2
    · exact (part_eq 7 2 rows 13 3 (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W) (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W)
        [(0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W), (0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W), (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W), (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W), (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)]
        (0x4809006599600100419665800400119030019e6780000006799e0000000#236 : W) (by decide +kernel) (by decide +kernel)).trans p_13_3
  · interval_cases j
    · exact (part_eq 7 2 rows 14 0 (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W) (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)
        [(0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W), (0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W), (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W), (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W), (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W)]
        (0xb6e0019a6699a64d1000000000200248000661986618300000000000000#236 : W) (by decide +kernel) (by decide +kernel)).trans p_14_0
    · exact (part_eq 7 2 rows 14 1 (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W) (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)
        [(0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W), (0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W), (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W), (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W), (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W)]
        (0xfff6ddfffffffffffe699a66993f43ffcb77fffffffffff986619860fc0#236 : W) (by decide +kernel) (by decide +kernel)).trans p_14_1
    · exact (part_eq 7 2 rows 14 2 (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W) (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)
        [(0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W), (0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W), (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W), (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W), (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W)]
        (0x0016d8000000000006699a66991f4000cb6000000000001986619860fc0#236 : W) (by decide +kernel) (by decide +kernel)).trans p_14_2
    · exact (part_eq 7 2 rows 14 3 (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W) (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)
        [(0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W), (0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W), (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W), (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W), (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W)]
        (0x49000465996659b2e8000000000001b700119e6799e7cfe000000000000#236 : W) (by decide +kernel) (by decide +kernel)).trans p_14_3
  · interval_cases j
    · exact (part_eq 7 2 rows 15 0 (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W) (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W)
        [(0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W), (0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W), (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W), (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W), (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)]
        (0xc31861e4001e40800790007902000208410780007800001e0001e000000#236 : W) (by decide +kernel) (by decide +kernel)).trans p_15_0
    · exact (part_eq 7 2 rows 15 1 (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W) (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W)
        [(0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W), (0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W), (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W), (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W), (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)]
        (0xfbdf79fff91ffff227ffe47fffcc8bef7d87ffe07fffc01fff81ffff000#236 : W) (by decide +kernel) (by decide +kernel)).trans p_15_1
    · exact (part_eq 7 2 rows 15 2 (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W) (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W)
        [(0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W), (0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W), (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W), (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W), (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)]
        (0x18430800790007720001e4001dc480650c8001e0001fc0000780007f000#236 : W) (by decide +kernel) (by decide +kernel)).trans p_15_2
    · exact (part_eq 7 2 rows 15 3 (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W) (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W)
        [(0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W), (0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W), (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W), (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W), (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)]
        (0x2084101b8001b800206e0006e008098230007e0007e00001f8001f80000#236 : W) (by decide +kernel) (by decide +kernel)).trans p_15_3
  · interval_cases j
    · exact (part_eq 7 2 rows 16 0 (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W) (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W)
        [(0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W), (0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W), (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W), (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W), (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)]
        (0xd81b01e4790001000791e40004000240480781e00000001e07800000000#236 : W) (by decide +kernel) (by decide +kernel)).trans p_16_0
    · exact (part_eq 7 2 rows 16 1 (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W) (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W)
        [(0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W), (0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W), (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W), (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W), (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)]
        (0xff5fe9fffffe47f247fffff91fd493fd7d87fffff81fc01fffffe07f000#236 : W) (by decide +kernel) (by decide +kernel)).trans p_16_1
    · exact (part_eq 7 2 rows 16 2 (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W) (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W)
        [(0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W), (0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W), (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W), (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W), (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)]
        (0x03406800001e46f2000000791bc4802d05800000781fc0000001e07f000#236 : W) (by decide +kernel) (by decide +kernel)).trans p_16_2
    · exact (part_eq 7 2 rows 16 3 (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W) (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W)
        [(0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W), (0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W), (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W), (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W), (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)]
        (0x2404801b86e00000406e1b800010119030007e1f80000001f87e0000000#236 : W) (by decide +kernel) (by decide +kernel)).trans p_16_3
  · interval_cases j
    · exact (part_eq 7 2 rows 17 0 (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W) (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)
        [(0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W), (0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W), (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W), (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W), (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W)]
        (0xdb4001e4791e47f2000000000000026d000781e0781fc00000000000000#236 : W) (by decide +kernel) (by decide +kernel)).trans p_17_0
    · exact (part_eq 7 2 rows 17 1 (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W) (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)
        [(0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W), (0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W), (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W), (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W), (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W)]
        (0xfffb6dffffffffffff91e4791fe483ff4d97fffffffffffe0781e07f000#236 : W) (by decide +kernel) (by decide +kernel)).trans p_17_1
    · exact (part_eq 7 2 rows 17 2 (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W) (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)
        [(0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W), (0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W), (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W), (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W), (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W)]
        (0x001b6800000000000791e4791fc480004d8000000000001e0781e07f000#236 : W) (by decide +kernel) (by decide +kernel)).trans p_17_2
    · exact (part_eq 7 2 rows 17 3 (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W) (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)
        [(0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W), (0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W), (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W), (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W), (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W)]
        (0x24a0041b86e1b80df80000000020019200107e1f87e03fe000000000000#236 : W) (by decide +kernel) (by decide +kernel)).trans p_17_3
  · interval_cases j
    · exact (part_eq 7 2 rows 18 0 (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W) (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W)
        [(0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W), (0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W), (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W), (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W), (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)]
        (0xe01c01ff8000000007fe0000000003807007fe000000001ff8000000000#236 : W) (by decide +kernel) (by decide +kernel)).trans p_18_0
    · exact (part_eq 7 2 rows 18 1 (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W) (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W)
        [(0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W), (0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W), (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W), (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W), (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)]
        (0xff9ff1fffffff98067ffffffe6181bda7907ffffffe0001fffffff80000#236 : W) (by decide +kernel) (by decide +kernel)).trans p_18_1
    · exact (part_eq 7 2 rows 18 2 (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W) (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W)
        [(0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W), (0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W), (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W), (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W), (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)]
        (0x03807000001ff8802000007fe208080a010000007fe000000001ff80000#236 : W) (by decide +kernel) (by decide +kernel)).trans p_18_2
    · exact (part_eq 7 2 rows 18 3 (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W) (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W)
        [(0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W), (0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W), (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W), (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W), (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)]
        (0x1c0380007fe001004001ff8004101050080001ff8000000007fe0000000#236 : W) (by decide +kernel) (by decide +kernel)).trans p_18_3
  · interval_cases j
    · exact (part_eq 7 2 rows 19 0 (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W) (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)
        [(0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W), (0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W), (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W), (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W), (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W)]
        (0xe38001ff801ff880200000000000038a0007fe007fe0000000000000000#236 : W) (by decide +kernel) (by decide +kernel)).trans p_19_0
    · exact (part_eq 7 2 rows 19 1 (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W) (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)
        [(0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W), (0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W), (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W), (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W), (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W)]
        (0xfffc75fffffffffffffe007fe2280bff7117fffffffffffff801ff80000#236 : W) (by decide +kernel) (by decide +kernel)).trans p_19_1
    · exact (part_eq 7 2 rows 19 2 (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W) (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)
        [(0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W), (0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W), (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W), (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W), (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W)]
        (0x001c70000000000007fe007fe2080800710000000000001ff801ff80000#236 : W) (by decide +kernel) (by decide +kernel)).trans p_19_2
    · exact (part_eq 7 2 rows 19 3 (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W) (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)
        [(0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W), (0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W), (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W), (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W), (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W)]
        (0x1c6004007fe0077fd800000000200075001001ff801fffe000000000000#236 : W) (by decide +kernel) (by decide +kernel)).trans p_19_3
  · interval_cases j
    · exact (part_eq 7 2 rows 20 0 (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W) (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)
        [(0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W), (0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W), (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W), (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W), (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W)]
        (0xfc0001ffffe0010040000000000003d00007ffff8000000000000000000#236 : W) (by decide +kernel) (by decide +kernel)).trans p_20_0
    · exact (part_eq 7 2 rows 20 1 (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W) (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)
        [(0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W), (0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W), (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W), (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W), (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W)]
        (0xffff85ffffffffffffffff80043013ff7817fffffffffffffffe0000000#236 : W) (by decide +kernel) (by decide +kernel)).trans p_20_1
    · exact (part_eq 7 2 rows 20 2 (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W) (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)
        [(0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W), (0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W), (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W), (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W), (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W)]
        (0x001f80000000000007ffff8004101000780000000000001ffffe0000000#236 : W) (by decide +kernel) (by decide +kernel)).trans p_20_2
    · exact (part_eq 7 2 rows 20 3 (0xfc1f81ffffe0010047ffff80041013d07807ffff8000001ffffe0000000#236 : W) (0xffe005fffffffffff8000000002003ff0017ffffffffffe000000000000#236 : W)
        [(0xfffffea9aa6a9be4faa6a9aa6fbe3c2586e00000000781e00000001ef87#236 : W), (0xffffff5755d5743b8d5d5755d0c3e59230001c0701c00e00701c0700038#236 : W), (0xb6f6d99a6699a64d16699a66993f4248cb6661986618301986619860fc0#236 : W), (0xdb5b69e4791e47f20791e4791fc4826d4d8781e0781fc01e0781e07f000#236 : W), (0xe39c71ff801ff88027fe007fe2080b8a7107fe007fe0001ff801ff80000#236 : W)]
        (0x03e00400001ffeffb80000000020002f001000007fffffe000000000000#236 : W) (by decide +kernel) (by decide +kernel)).trans p_20_3

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem witness_ok : ∀ x : Fin 7 → Bool, Circuit.eval witness (List.ofFn x) = target x := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem sample_ok : ∀ k : Fin 236, target (fun i => (rows.getD i.val 0)[k.val]) = (~~~goal)[k.val] := by
  decide +kernel

theorem orderStep (gs : List Gate) (hg : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or) :
    ∀ (w v : List Bool), w.length = v.length →
      (∀ i, w.getD i false = true → v.getD i false = true) →
      (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w).length
        = (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) v).length ∧
      ∀ i, (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w).getD i false = true →
        (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) v).getD i false = true := by
  induction gs with
  | nil => intro w v hl hm; exact ⟨hl, hm⟩
  | cons g gs ih =>
    intro w v hl hm
    simp only [List.foldl_cons]
    apply ih (fun g' hg' => hg g' (List.mem_cons_of_mem _ hg'))
    · simp [hl]
    · have hab : g.op.eval (g.inputs.map fun i => w.getD i false) = true →
          g.op.eval (g.inputs.map fun i => v.getD i false) = true := by
        rcases hg g (List.mem_cons_self) with h | h
        · rw [h]; simp only [GateOp.eval, List.all_eq_true, List.mem_map, id]
          rintro H x ⟨j, hj, rfl⟩
          exact hm j (H _ ⟨j, hj, rfl⟩)
        · rw [h]; simp only [GateOp.eval, List.any_eq_true, List.mem_map, id]
          rintro ⟨x, ⟨j, hj, rfl⟩, hx⟩
          exact ⟨_, ⟨j, hj, rfl⟩, hm j hx⟩
      intro i hi
      rcases lt_trichotomy i w.length with h1 | h1 | h1
      · rw [List.getD_append _ _ _ _ h1] at hi
        rw [List.getD_append _ _ _ _ (hl ▸ h1)]
        exact hm i hi
      · subst h1
        rw [List.getD_append_right _ _ _ _ le_rfl] at hi
        rw [hl, List.getD_append_right _ _ _ _ le_rfl] at *
        simp at hi ⊢
        exact hab hi
      · rw [List.getD_eq_default] at hi
        · simp at hi
        · simp; omega

theorem base {n : ℕ} (x y : Fin n → Bool) (hxy : ∀ j, x j = true → y j = true) :
    ∀ i, (List.ofFn x).getD i false = true → (List.ofFn y).getD i false = true := by
  intro i hi
  by_cases h : i < n
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, h, Option.getD] at hi ⊢
    simp_all
  · rw [List.getD_eq_default _ _ (by simp; omega)] at hi
    simp at hi

theorem mono_eval (C : Circuit) (hC : PEqualNP.MetaComplexity.Monotone2 C) {n : ℕ}
    (x y : Fin n → Bool) (hxy : ∀ j, x j = true → y j = true) :
    C.eval (List.ofFn x) = true → C.eval (List.ofFn y) = true := by
  have hg : ∀ g ∈ C.gates, g.op = GateOp.and ∨ g.op = GateOp.or := by
    intro g hg
    have := (hC g hg).1
    simpa using this
  exact (orderStep C.gates hg (List.ofFn x) (List.ofFn y) (by simp) (base x y hxy)).2 C.output

theorem checked : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (22706260632414198857156127470277432119 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (22706260632414198857156127470277432119 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t := by
  constructor
  · exact ⟨witness, by simp [FanInTwo,witness], by decide, witness_ok⟩
  · intro s hs
    obtain ⟨C, fits, size, computes⟩ := hs
    have h := bound_from_search rows rfl (by decide) reject sample_ok C.gates C.output fits computes
    by_cases hasNot : ∃ g ∈ C.gates, g.op = GateOp.not
    · obtain ⟨g, mem, op⟩ := hasNot
      have short : binaryCost C.gates < C.size :=
        (List.length_filter_lt_length_iff_exists (p := isBinary)).mpr
          ⟨g, mem, by simp [isBinary, op]⟩
      omega
    · have mono : Monotone2 C := by
        intro g mem
        obtain ⟨op, cap⟩ := fits g mem
        have no : g.op ≠ GateOp.not := fun h => hasNot ⟨g, mem, h⟩
        exact ⟨by simpa [no] using op, cap⟩
      let x0 : Fin 7 → Bool := fun i => Nat.testBit 1 i.val
      let x1 : Fin 7 → Bool := fun i => Nat.testBit 3 i.val
      have hle : ∀ j : Fin 7, x0 j = true → x1 j = true := by decide
      have imp := mono_eval C mono x0 x1 hle
      rw [computes, computes] at imp
      exact False.elim ((by decide +kernel : ¬ ((22706260632414198857156127470277432119 : ℕ).testBit (tableIndex x0) = true →
         (22706260632414198857156127470277432119 : ℕ).testBit (tableIndex x1) = true)) imp)

end PEqualNP.Outside.V_meta_94811__k10

theorem PEqualNP.Outside.V_meta_94811__k10 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (22706260632414198857156127470277432119 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (22706260632414198857156127470277432119 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  PEqualNP.Outside.V_meta_94811__k10.checked
