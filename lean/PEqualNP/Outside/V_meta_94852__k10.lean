import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_94852__k10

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

abbrev W := BitVec 226

def ops (x y : W) : List W := [x &&& y, x ||| y, x &&& ~~~y, y &&& ~~~x]
def sep (x : W) : BitVec 113 := ((x >>> 113) ^^^ x).setWidth 113
def cuts (ws : List W) : BitVec 113 := ws.foldr (fun w v => sep w ||| v) 0
def goal : W := (-1 : BitVec 113) ++ (0 : BitVec 113)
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

def differs (i : Fin 113) (w : W) : Prop :=
  w.getLsbD (113+i.val) ≠ w.getLsbD i.val

theorem ops_differs (i : Fin 113) (a b : W) (z : W) (hz : z ∈ basicOps a b)
    (hd : differs i z) : differs i a ∨ differs i b := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  by_contra! fail
  obtain ⟨ha,hb⟩ := fail
  apply hd
  unfold differs at ha hb
  simp only [not_not] at ha hb
  have hi : 113+i.val < 226 := by omega
  have hi' : i.val < 226 := by omega
  rcases hz with rfl | rfl | rfl | rfl <;>
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, hi, hi', decide_true,
      Bool.true_and, ha, hb]

theorem cuts_spec (ws : List W) (i : Fin 113) :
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
  change (cuts ws)[j] = (BitVec.allOnes 113)[j]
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
  · change reachable av (BitVec.allOnes 226 &&& y)
    rw [BitVec.allOnes_and]; exact .inl hy
  rcases hy with rfl|rfl|⟨b,hb,eb⟩
  · rw [show x &&& (0 : W) = 0 from BitVec.and_zero]; exact .inl const
  · change reachable av (x &&& BitVec.allOnes 226)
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

private def bit (k : Fin 226) (z : W) : Bool := z[k.val]
private def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private theorem read_bit (w : List W) (i : ℕ) (k : Fin 226) :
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
theorem action_spec (w : List W) (g : Gate) (hg : legal g) (k : Fin 226) :
    step (w.map (bit k)) g = (w ++ [action w g]).map (bit k) := by
  obtain ⟨op,args⟩ := g
  obtain ⟨hop,cap⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change args.length ≤ 2 at cap
  rcases args with _|⟨i,_|⟨j,_|⟨u,tail⟩⟩⟩ <;> simp at cap
  all_goals have bit0 : (0 : W)[k.val] = false := by change (0#226)[k.val] = false; simp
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
  Nat.testBit (28023253746430227177647480279376680319) (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)

theorem bound_from_search (inputs : List W) (width : inputs.length = 7)
    (nd : inputs.Nodup) (reject : search 8 inputs = false)
    (sample : ∀ k : Fin 226,
      target (fun i => (inputs.getD i.val 0)[k.val]) = (~~~goal)[k.val])
    (gs : List Gate) (o : ℕ) (hg : ∀ g ∈ gs, legal g)
    (he : ∀ x : Fin 7 → Bool, Circuit.eval ⟨gs,o⟩ (List.ofFn x) = target x) :
    8 < binaryCost gs := by
  by_contra! low
  have init : ∀ u ∈ inputs, holds inputs.toFinset u := by
    intro u hu
    exact .inr (.inr ⟨u, List.mem_toFinset.mpr hu, .inl rfl⟩)
  have evaluate (k : Fin 226) :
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
  [(0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W),
   (0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W),
   (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W),
   (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W),
   (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W),
   (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W),
   (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)]

def witness : Circuit :=
  ⟨[⟨.or, [0, 6]⟩, ⟨.and, [1, 2]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [9, 7]⟩, ⟨.and, [8, 10]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [12, 5]⟩, ⟨.and, [0, 13]⟩, ⟨.or, [14, 11]⟩, ⟨.not, [15]⟩], 16⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_0_0 : dispatchOp 2 (optimized 7) (0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W) (0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W)
    [(0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W), (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W), (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W), (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W), (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)]
    (0x3fec2108421085e0228a508a291f00000000000000f00000000000078#226 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_0_1 : dispatchOp 2 (optimized 7) (0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W) (0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W)
    [(0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W), (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W), (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W), (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W), (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)]
    (0x3ffffffffffffffffffffffffffffff2318c6318deff375d68dd75fff#226 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_0_2 : dispatchOp 2 (optimized 7) (0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W) (0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W)
    [(0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W), (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W), (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W), (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W), (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)]
    (0x000294a5294a780e91452a4514e0e000000000001e070000000000787#226 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_0_3 : dispatchOp 2 (optimized 7) (0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W) (0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W)
    [(0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W), (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W), (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W), (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W), (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)]
    (0x00114a5294a502114c308530c2001ff2318c6318c008375d68dd75800#226 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_1_0 : dispatchOp 2 (optimized 7) (0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W) (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W)
    [(0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W), (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W), (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W), (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W), (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)]
    (0x3fec842108423c20830c620c31f10000000000001e000000000000780#226 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_1_1 : dispatchOp 2 (optimized 7) (0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W) (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W)
    [(0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W), (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W), (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W), (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W), (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)]
    (0x3fffffffffffffffffffffffffffeef4c6318c631ff7c79e731e79fff#226 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_1_2 : dispatchOp 2 (optimized 7) (0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W) (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W)
    [(0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W), (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W), (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W), (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W), (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)]
    (0x0002318c6318c1ce30c318c30c0ee0000000000000f7000000000007f#226 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_1_3 : dispatchOp 2 (optimized 7) (0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W) (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W)
    [(0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W), (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W), (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W), (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W), (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)]
    (0x00114a5294a502114c308530c2000ef4c6318c630100c79e731e79800#226 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_2_0 : dispatchOp 2 (optimized 7) (0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W) (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W)
    [(0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W), (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W), (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W), (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W), (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)]
    (0x2ae2b02c0b02c842b00f02c03c2220000000000000000000000000000#226 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_2_1 : dispatchOp 2 (optimized 7) (0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W) (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W)
    [(0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W), (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W), (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W), (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W), (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)]
    (0x3feff5fd7f5ffdeff7ff7fdffdfff570f83e0f83fef7f81f83e07e7ff#226 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_2_2 : dispatchOp 2 (optimized 7) (0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W) (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W)
    [(0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W), (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W), (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W), (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W), (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)]
    (0x150c0581605835ac03c0780f01ddc000000000001ef700000000007ff#226 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_2_3 : dispatchOp 2 (optimized 7) (0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W) (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W)
    [(0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W), (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W), (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W), (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W), (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)]
    (0x000140501405000144300510c0001570f83e0f83e000f81f83e07e000#226 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_3_0 : dispatchOp 2 (optimized 7) (0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W) (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W)
    [(0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W), (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W), (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W), (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W), (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)]
    (0x3360b5800b581084b3c002cf004440000000000000000000000000000#226 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_3_1 : dispatchOp 2 (optimized 7) (0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W) (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W)
    [(0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W), (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W), (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W), (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W), (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)]
    (0x3fefffad7ffafdefffdf7fff7dfff980ffc00ffc1ef7ffe003ff807ff#226 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_3_2 : dispatchOp 2 (optimized 7) (0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W) (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W)
    [(0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W), (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W), (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W), (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W), (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)]
    (0x0c8e002d6002ed6a000f78003dbba000000000001ef700000000007ff#226 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_3_3 : dispatchOp 2 (optimized 7) (0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W) (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W)
    [(0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W), (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W), (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W), (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W), (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)]
    (0x00014a0014a000014c10053040001980ffc00ffc0000ffe003ff80000#226 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_4_0 : dispatchOp 2 (optimized 7) (0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W) (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W)
    [(0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W), (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W), (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W), (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W), (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)]
    (0x3c40b5ad60002108b3cf7800008880000000000000000000000000000#226 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_4_1 : dispatchOp 2 (optimized 7) (0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W) (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W)
    [(0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W), (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W), (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W), (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W), (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)]
    (0x3fefffffeb5afdeffffffacf3dfffe20fffff0001ef7fffffc00007ff#226 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_4_2 : dispatchOp 2 (optimized 7) (0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W) (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W)
    [(0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W), (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W), (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W), (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W), (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)]
    (0x03ae00000b5adce6000002cf3d776000000000001ef700000000007ff#226 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_4_3 : dispatchOp 2 (optimized 7) (0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W) (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W)
    [(0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W), (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W), (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W), (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W), (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)]
    (0x00014a52800000014c30800000001e20fffff0000000fffffc0000000#226 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_5_0 : dispatchOp 2 (optimized 7) (0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W) (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)
    [(0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W), (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W), (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W), (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W), (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W)]
    (0x3f80b5ad6b5afdee0000000000000000000000001ef70000000000000#226 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_5_1 : dispatchOp 2 (optimized 7) (0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W) (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)
    [(0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W), (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W), (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W), (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W), (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W)]
    (0x3ffffffffffffffebbeffaefbffff108ffffffffffff00000000007ff#226 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_5_2 : dispatchOp 2 (optimized 7) (0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W) (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)
    [(0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W), (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W), (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W), (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W), (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W)]
    (0x006e000000000000b3cf7acf3dffe00000000000000000000000007ff#226 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_5_3 : dispatchOp 2 (optimized 7) (0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W) (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)
    [(0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W), (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W), (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W), (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W), (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W)]
    (0x00114a5294a502100820802082001108ffffffffe1080000000000000#226 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_6_0 : dispatchOp 2 (optimized 7) (0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W) (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W)
    [(0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W), (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W), (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W), (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W), (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)]
    (0x3ffd4a5294a506314e38c538e3110ef0000000000000071c601c71800#226 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_6_1 : dispatchOp 2 (optimized 7) (0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W) (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W)
    [(0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W), (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W), (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W), (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W), (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)]
    (0x3ffdef7bdef7bff1efbef7befbff1ff6f7bdef7bdff8f7df7bdf7dff8#226 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_6_2 : dispatchOp 2 (optimized 7) (0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W) (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W)
    [(0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W), (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W), (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W), (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W), (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)]
    (0x00002108421081c020821082080e1102318c6318c0f8304108c104078#226 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_6_3 : dispatchOp 2 (optimized 7) (0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W) (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W)
    [(0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W), (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W), (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W), (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W), (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)]
    (0x00008421084238008104220410e00004c6318c631f00c082130208780#226 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_7_0 : dispatchOp 2 (optimized 7) (0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W) (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W)
    [(0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W), (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W), (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W), (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W), (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)]
    (0x2ae1605816058041643a0590e8021570300c0300c000301d00c074000#226 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_7_1 : dispatchOp 2 (optimized 7) (0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W) (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W)
    [(0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W), (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W), (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W), (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W), (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)]
    (0x3ffffb7edfb7cff3febfd7faff3f3ff2f9be6f9be0f8ff5febfd7f878#226 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_7_2 : dispatchOp 2 (optimized 7) (0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W) (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W)
    [(0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W), (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W), (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W), (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W), (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)]
    (0x151c0b02c0b007b00a80d02a031d0a820180601800f80740681d01878#226 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_7_3 : dispatchOp 2 (optimized 7) (0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W) (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W)
    [(0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W), (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W), (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W), (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W), (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)]
    (0x00029024090248029005024014202000c8320c832000c80283200a000#226 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_8_0 : dispatchOp 2 (optimized 7) (0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W) (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W)
    [(0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W), (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W), (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W), (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W), (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)]
    (0x33616b0016b000816e9005ba40041980318003180000374000dd00000#226 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_8_1 : dispatchOp 2 (optimized 7) (0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W) (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W)
    [(0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W), (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W), (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W), (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W), (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)]
    (0x3ffdffdadffd97f5fffad7ffeb5f5ff2ffcc6ffcc0f8fffd6bfff5878#226 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_8_2 : dispatchOp 2 (optimized 7) (0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W) (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W)
    [(0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W), (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W), (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W), (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W), (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)]
    (0x0c9c005ac0058770002ad000ab1b0672000c6000c0f8001d680075878#226 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_8_3 : dispatchOp 2 (optimized 7) (0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W) (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W)
    [(0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W), (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W), (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W), (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W), (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)]
    (0x00009480094810049140024500404000ce400ce40000c8a0032280000#226 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_9_0 : dispatchOp 2 (optimized 7) (0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W) (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W)
    [(0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W), (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W), (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W), (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W), (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)]
    (0x3c416b5ac00001016ebad00000081e20318c60000000375d680000000#226 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_9_1 : dispatchOp 2 (optimized 7) (0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W) (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W)
    [(0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W), (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W), (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W), (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W), (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)]
    (0x3ffdfffff6b5a7f9fffffdbaeb9f9ff2fffff318c0f8fffffcdd75878#226 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_9_2 : dispatchOp 2 (optimized 7) (0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W) (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W)
    [(0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W), (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W), (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W), (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W), (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)]
    (0x03bc000016b586f0000005baeb1701d200000318c0f8000000dd75878#226 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_9_3 : dispatchOp 2 (optimized 7) (0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W) (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W)
    [(0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W), (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W), (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W), (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W), (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)]
    (0x000094a5200020089145280000808000ce7390000000c8a2940000000#226 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_10_0 : dispatchOp 2 (optimized 7) (0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W) (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)
    [(0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W), (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W), (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W), (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W), (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W)]
    (0x3f916b5ad6b587f00820802082001100318c6318c0f80000000000000#226 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_10_1 : dispatchOp 2 (optimized 7) (0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W) (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)
    [(0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W), (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W), (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W), (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W), (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W)]
    (0x3ffdffffffffffff6ebad5baeb1f1ffaffffffffffff375d68dd75878#226 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_10_2 : dispatchOp 2 (optimized 7) (0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W) (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)
    [(0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W), (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W), (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W), (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W), (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W)]
    (0x006c000000000001669a559a691f0ef2000000000000375d68dd75878#226 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_10_3 : dispatchOp 2 (optimized 7) (0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W) (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)
    [(0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W), (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W), (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W), (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W), (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W)]
    (0x000094a5294a780e0000000000000008ce739ce73f070000000000000#226 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_11_0 : dispatchOp 2 (optimized 7) (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W) (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W)
    [(0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W), (0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W), (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W), (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W), (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)]
    (0x2ae1c0701c070801c43c0710f0200470c0300c030000c01e030078000#226 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_11_1 : dispatchOp 2 (optimized 7) (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W) (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W)
    [(0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W), (0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W), (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W), (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W), (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)]
    (0x3ffffe7f9fe7fe73ff3fe7fcfff33ff4fe3f8fe3ff00ff9ff3fe7ff80#226 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_11_2 : dispatchOp 2 (optimized 7) (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W) (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W)
    [(0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W), (0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W), (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W), (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W), (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)]
    (0x151c0e0380e036300b00e02c03d10a84060180601f000780701e01f80#226 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_11_3 : dispatchOp 2 (optimized 7) (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W) (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W)
    [(0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W), (0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W), (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W), (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W), (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)]
    (0x0002300c0300c042300300c00c023100380e0380e000380180e006000#226 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_12_0 : dispatchOp 2 (optimized 7) (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W) (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W)
    [(0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W), (0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W), (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W), (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W), (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)]
    (0x3361ce001ce01001cf10073c40400880c6000c600000c780031e00000#226 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_12_1 : dispatchOp 2 (optimized 7) (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W) (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W)
    [(0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W), (0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W), (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W), (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W), (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)]
    (0x3ffdfff39fff3eb5fffce7fff3f55ff4fff18fff1f00fffe73fff9f80#226 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_12_2 : dispatchOp 2 (optimized 7) (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W) (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W)
    [(0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W), (0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W), (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W), (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W), (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)]
    (0x0c9c007380072e30002ce000b3b10674003180031f00001e700079f80#226 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_12_3 : dispatchOp 2 (optimized 7) (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W) (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W)
    [(0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W), (0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W), (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W), (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W), (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)]
    (0x000031800318008430c000c30004510039c0039c0000386000e180000#226 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_13_0 : dispatchOp 2 (optimized 7) (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W) (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W)
    [(0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W), (0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W), (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W), (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W), (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)]
    (0x3c41ce7380002001cf3ce00000800e20c63180000000c79e700000000#226 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_13_1 : dispatchOp 2 (optimized 7) (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W) (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W)
    [(0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W), (0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W), (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W), (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W), (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)]
    (0x3ffdfffffce73f39ffffff3cf3f99ef4fffffc631f00ffffff1e79f80#226 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_13_2 : dispatchOp 2 (optimized 7) (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W) (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W)
    [(0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W), (0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W), (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W), (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W), (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)]
    (0x03bc00001ce71e300000073cf37100d400000c631f000000031e79f80#226 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_13_3 : dispatchOp 2 (optimized 7) (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W) (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W)
    [(0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W), (0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W), (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W), (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W), (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)]
    (0x0000318c6000010830c318000008900039ce7000000038618c0000000#226 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_14_0 : dispatchOp 2 (optimized 7) (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W) (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)
    [(0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W), (0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W), (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W), (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W), (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W)]
    (0x3f91ce739ce73e300820802082000000c6318c631f000000000000000#226 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_14_1 : dispatchOp 2 (optimized 7) (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W) (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)
    [(0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W), (0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W), (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W), (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W), (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W)]
    (0x3ffdffffffffffffcf3ce73cf3f11ffcffffffffffffc79e731e79f80#226 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_14_2 : dispatchOp 2 (optimized 7) (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W) (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)
    [(0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W), (0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W), (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W), (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W), (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W)]
    (0x006c000000000001c71c671c71f10ef4000000000000c79e731e79f80#226 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_14_3 : dispatchOp 2 (optimized 7) (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W) (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)
    [(0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W), (0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W), (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W), (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W), (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W)]
    (0x0000318c6318c1ce000000000000110839ce739ce0ff0000000000000#226 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_15_0 : dispatchOp 2 (optimized 7) (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W) (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W)
    [(0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W), (0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W), (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W), (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W), (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)]
    (0x2261f0001f000001f41007d040001100f8000f800000f80003e000000#226 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_15_1 : dispatchOp 2 (optimized 7) (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W) (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W)
    [(0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W), (0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W), (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W), (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W), (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)]
    (0x3be3fffc1fffd8c7ffff07fffc667df0fffe0fffe000ffff83fffe000#226 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_15_2 : dispatchOp 2 (optimized 7) (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W) (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W)
    [(0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W), (0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W), (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W), (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W), (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)]
    (0x0882007c0007c842002f0000bc222470003e0003e000001f80007e000#226 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_15_3 : dispatchOp 2 (optimized 7) (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W) (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W)
    [(0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W), (0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W), (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W), (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W), (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)]
    (0x11000f8000f810840bc0002f0044488007c0007c000007e0001f80000#226 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_16_0 : dispatchOp 2 (optimized 7) (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W) (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W)
    [(0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W), (0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W), (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W), (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W), (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)]
    (0x2841f07c00000001f43f000000001420f83e00000000f81f800000000#226 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_16_1 : dispatchOp 2 (optimized 7) (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W) (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W)
    [(0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W), (0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W), (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W), (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W), (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)]
    (0x3ee3ffffff07e94bffffffd0fcaabf70ffffff83e000ffffffe07e000#226 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_16_2 : dispatchOp 2 (optimized 7) (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W) (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W)
    [(0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W), (0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W), (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W), (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W), (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)]
    (0x02a200001f07c842000007d0fc22215000000f83e000000003e07e000#226 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_16_3 : dispatchOp 2 (optimized 7) (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W) (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W)
    [(0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W), (0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W), (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W), (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W), (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)]
    (0x14000f83e00021080bc0f80000888a0007c1f000000007e07c0000000#226 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_17_0 : dispatchOp 2 (optimized 7) (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W) (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)
    [(0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W), (0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W), (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W), (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W), (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W)]
    (0x2a81f07c1f07c8420020000080001100f83e0f83e0000000000000000#226 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_17_1 : dispatchOp 2 (optimized 7) (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W) (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)
    [(0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W), (0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W), (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W), (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W), (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W)]
    (0x3ff3fffffffffffffc3f87f0fe223578fffffffffffff81f83e07e000#226 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_17_2 : dispatchOp 2 (optimized 7) (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W) (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)
    [(0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W), (0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W), (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W), (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W), (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W)]
    (0x0062000000000001f41f07d07c222470000000000000f81f83e07e000#226 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_17_3 : dispatchOp 2 (optimized 7) (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W) (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)
    [(0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W), (0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W), (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W), (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W), (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W)]
    (0x15100f83e0f837bc080080200200000807c1f07c1fff0000000000000#226 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_18_0 : dispatchOp 2 (optimized 7) (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W) (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W)
    [(0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W), (0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W), (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W), (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W), (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)]
    (0x3041ff8000000001ffd0000000001800ffc000000000ffe0000000000#226 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_18_1 : dispatchOp 2 (optimized 7) (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W) (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W)
    [(0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W), (0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W), (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W), (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W), (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)]
    (0x3f61fffffff8318dffffffff40ccdfa0fffffffc0000ffffffff80000#226 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_18_2 : dispatchOp 2 (optimized 7) (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W) (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W)
    [(0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W), (0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W), (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W), (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W), (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)]
    (0x032000001ff81084000007ff4044418000000ffc0000000003ff80000#226 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_18_3 : dispatchOp 2 (optimized 7) (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W) (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W)
    [(0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W), (0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W), (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W), (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W), (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)]
    (0x0c00007fe0002108002ff80000888620003ff0000000001ffc0000000#226 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_19_0 : dispatchOp 2 (optimized 7) (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W) (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)
    [(0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W), (0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W), (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W), (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W), (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W)]
    (0x3301ff801ff810840800002000001100ffc00ffc00000000000000000#226 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_19_1 : dispatchOp 2 (optimized 7) (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W) (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)
    [(0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W), (0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W), (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W), (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W), (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W)]
    (0x3ff1fffffffffffffff087ffc2445988ffffffffffffffe003ff80000#226 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_19_2 : dispatchOp 2 (optimized 7) (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W) (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)
    [(0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W), (0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W), (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W), (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W), (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W)]
    (0x0060000000000001f7d007df40444880000000000000ffe003ff80000#226 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_19_3 : dispatchOp 2 (optimized 7) (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W) (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)
    [(0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W), (0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W), (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W), (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W), (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W)]
    (0x0c90007fe007ef7a0020800082000008003ff003ffff0000000000000#226 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_20_0 : dispatchOp 2 (optimized 7) (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W) (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)
    [(0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W), (0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W), (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W), (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W), (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W)]
    (0x3c01ffffe00021080820800000001000fffff00000000000000000000#226 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_20_1 : dispatchOp 2 (optimized 7) (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W) (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)
    [(0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W), (0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W), (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W), (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W), (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W)]
    (0x3fd1fffffffffffffffff82082889f28fffffffffffffffffc0000000#226 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_20_2 : dispatchOp 2 (optimized 7) (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W) (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)
    [(0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W), (0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W), (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W), (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W), (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W)]
    (0x0040000000000001f7df780000888e20000000000000fffffc0000000#226 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_20_3 : dispatchOp 2 (optimized 7) (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W) (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)
    [(0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W), (0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W), (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W), (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W), (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W)]
    (0x039000001fffdef6000000208200010800000fffffff0000000000000#226 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject : search 8 rows = false := by
  refine search_split 8 rows ?_ (by decide +kernel)
  refine optimized_split 7 2 rows 21 (by decide +kernel) (by decide +kernel) ?_
  intro i hi j hj
  interval_cases i
  · interval_cases j
    · exact (part_eq 7 2 rows 0 0 (0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W) (0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W)
        [(0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W), (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W), (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W), (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W), (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)]
        (0x3fec2108421085e0228a508a291f00000000000000f00000000000078#226 : W) (by decide +kernel) (by decide +kernel)).trans p_0_0
    · exact (part_eq 7 2 rows 0 1 (0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W) (0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W)
        [(0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W), (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W), (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W), (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W), (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)]
        (0x3ffffffffffffffffffffffffffffff2318c6318deff375d68dd75fff#226 : W) (by decide +kernel) (by decide +kernel)).trans p_0_1
    · exact (part_eq 7 2 rows 0 2 (0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W) (0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W)
        [(0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W), (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W), (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W), (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W), (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)]
        (0x000294a5294a780e91452a4514e0e000000000001e070000000000787#226 : W) (by decide +kernel) (by decide +kernel)).trans p_0_2
    · exact (part_eq 7 2 rows 0 3 (0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W) (0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W)
        [(0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W), (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W), (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W), (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W), (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)]
        (0x00114a5294a502114c308530c2001ff2318c6318c008375d68dd75800#226 : W) (by decide +kernel) (by decide +kernel)).trans p_0_3
  · interval_cases j
    · exact (part_eq 7 2 rows 1 0 (0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W) (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W)
        [(0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W), (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W), (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W), (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W), (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)]
        (0x3fec842108423c20830c620c31f10000000000001e000000000000780#226 : W) (by decide +kernel) (by decide +kernel)).trans p_1_0
    · exact (part_eq 7 2 rows 1 1 (0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W) (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W)
        [(0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W), (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W), (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W), (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W), (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)]
        (0x3fffffffffffffffffffffffffffeef4c6318c631ff7c79e731e79fff#226 : W) (by decide +kernel) (by decide +kernel)).trans p_1_1
    · exact (part_eq 7 2 rows 1 2 (0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W) (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W)
        [(0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W), (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W), (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W), (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W), (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)]
        (0x0002318c6318c1ce30c318c30c0ee0000000000000f7000000000007f#226 : W) (by decide +kernel) (by decide +kernel)).trans p_1_2
    · exact (part_eq 7 2 rows 1 3 (0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W) (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W)
        [(0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W), (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W), (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W), (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W), (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)]
        (0x00114a5294a502114c308530c2000ef4c6318c630100c79e731e79800#226 : W) (by decide +kernel) (by decide +kernel)).trans p_1_3
  · interval_cases j
    · exact (part_eq 7 2 rows 2 0 (0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W) (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W)
        [(0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W), (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W), (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W), (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W), (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)]
        (0x2ae2b02c0b02c842b00f02c03c2220000000000000000000000000000#226 : W) (by decide +kernel) (by decide +kernel)).trans p_2_0
    · exact (part_eq 7 2 rows 2 1 (0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W) (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W)
        [(0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W), (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W), (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W), (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W), (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)]
        (0x3feff5fd7f5ffdeff7ff7fdffdfff570f83e0f83fef7f81f83e07e7ff#226 : W) (by decide +kernel) (by decide +kernel)).trans p_2_1
    · exact (part_eq 7 2 rows 2 2 (0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W) (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W)
        [(0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W), (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W), (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W), (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W), (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)]
        (0x150c0581605835ac03c0780f01ddc000000000001ef700000000007ff#226 : W) (by decide +kernel) (by decide +kernel)).trans p_2_2
    · exact (part_eq 7 2 rows 2 3 (0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W) (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W)
        [(0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W), (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W), (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W), (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W), (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)]
        (0x000140501405000144300510c0001570f83e0f83e000f81f83e07e000#226 : W) (by decide +kernel) (by decide +kernel)).trans p_2_3
  · interval_cases j
    · exact (part_eq 7 2 rows 3 0 (0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W) (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W)
        [(0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W), (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W), (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W), (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W), (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)]
        (0x3360b5800b581084b3c002cf004440000000000000000000000000000#226 : W) (by decide +kernel) (by decide +kernel)).trans p_3_0
    · exact (part_eq 7 2 rows 3 1 (0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W) (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W)
        [(0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W), (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W), (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W), (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W), (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)]
        (0x3fefffad7ffafdefffdf7fff7dfff980ffc00ffc1ef7ffe003ff807ff#226 : W) (by decide +kernel) (by decide +kernel)).trans p_3_1
    · exact (part_eq 7 2 rows 3 2 (0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W) (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W)
        [(0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W), (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W), (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W), (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W), (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)]
        (0x0c8e002d6002ed6a000f78003dbba000000000001ef700000000007ff#226 : W) (by decide +kernel) (by decide +kernel)).trans p_3_2
    · exact (part_eq 7 2 rows 3 3 (0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W) (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W)
        [(0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W), (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W), (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W), (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W), (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)]
        (0x00014a0014a000014c10053040001980ffc00ffc0000ffe003ff80000#226 : W) (by decide +kernel) (by decide +kernel)).trans p_3_3
  · interval_cases j
    · exact (part_eq 7 2 rows 4 0 (0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W) (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W)
        [(0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W), (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W), (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W), (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W), (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)]
        (0x3c40b5ad60002108b3cf7800008880000000000000000000000000000#226 : W) (by decide +kernel) (by decide +kernel)).trans p_4_0
    · exact (part_eq 7 2 rows 4 1 (0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W) (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W)
        [(0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W), (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W), (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W), (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W), (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)]
        (0x3fefffffeb5afdeffffffacf3dfffe20fffff0001ef7fffffc00007ff#226 : W) (by decide +kernel) (by decide +kernel)).trans p_4_1
    · exact (part_eq 7 2 rows 4 2 (0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W) (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W)
        [(0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W), (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W), (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W), (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W), (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)]
        (0x03ae00000b5adce6000002cf3d776000000000001ef700000000007ff#226 : W) (by decide +kernel) (by decide +kernel)).trans p_4_2
    · exact (part_eq 7 2 rows 4 3 (0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W) (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W)
        [(0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W), (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W), (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W), (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W), (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)]
        (0x00014a52800000014c30800000001e20fffff0000000fffffc0000000#226 : W) (by decide +kernel) (by decide +kernel)).trans p_4_3
  · interval_cases j
    · exact (part_eq 7 2 rows 5 0 (0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W) (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)
        [(0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W), (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W), (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W), (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W), (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W)]
        (0x3f80b5ad6b5afdee0000000000000000000000001ef70000000000000#226 : W) (by decide +kernel) (by decide +kernel)).trans p_5_0
    · exact (part_eq 7 2 rows 5 1 (0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W) (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)
        [(0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W), (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W), (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W), (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W), (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W)]
        (0x3ffffffffffffffebbeffaefbffff108ffffffffffff00000000007ff#226 : W) (by decide +kernel) (by decide +kernel)).trans p_5_1
    · exact (part_eq 7 2 rows 5 2 (0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W) (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)
        [(0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W), (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W), (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W), (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W), (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W)]
        (0x006e000000000000b3cf7acf3dffe00000000000000000000000007ff#226 : W) (by decide +kernel) (by decide +kernel)).trans p_5_2
    · exact (part_eq 7 2 rows 5 3 (0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W) (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)
        [(0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W), (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W), (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W), (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W), (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W)]
        (0x00114a5294a502100820802082001108ffffffffe1080000000000000#226 : W) (by decide +kernel) (by decide +kernel)).trans p_5_3
  · interval_cases j
    · exact (part_eq 7 2 rows 6 0 (0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W) (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W)
        [(0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W), (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W), (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W), (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W), (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)]
        (0x3ffd4a5294a506314e38c538e3110ef0000000000000071c601c71800#226 : W) (by decide +kernel) (by decide +kernel)).trans p_6_0
    · exact (part_eq 7 2 rows 6 1 (0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W) (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W)
        [(0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W), (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W), (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W), (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W), (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)]
        (0x3ffdef7bdef7bff1efbef7befbff1ff6f7bdef7bdff8f7df7bdf7dff8#226 : W) (by decide +kernel) (by decide +kernel)).trans p_6_1
    · exact (part_eq 7 2 rows 6 2 (0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W) (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W)
        [(0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W), (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W), (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W), (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W), (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)]
        (0x00002108421081c020821082080e1102318c6318c0f8304108c104078#226 : W) (by decide +kernel) (by decide +kernel)).trans p_6_2
    · exact (part_eq 7 2 rows 6 3 (0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W) (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W)
        [(0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W), (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W), (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W), (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W), (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)]
        (0x00008421084238008104220410e00004c6318c631f00c082130208780#226 : W) (by decide +kernel) (by decide +kernel)).trans p_6_3
  · interval_cases j
    · exact (part_eq 7 2 rows 7 0 (0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W) (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W)
        [(0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W), (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W), (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W), (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W), (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)]
        (0x2ae1605816058041643a0590e8021570300c0300c000301d00c074000#226 : W) (by decide +kernel) (by decide +kernel)).trans p_7_0
    · exact (part_eq 7 2 rows 7 1 (0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W) (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W)
        [(0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W), (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W), (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W), (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W), (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)]
        (0x3ffffb7edfb7cff3febfd7faff3f3ff2f9be6f9be0f8ff5febfd7f878#226 : W) (by decide +kernel) (by decide +kernel)).trans p_7_1
    · exact (part_eq 7 2 rows 7 2 (0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W) (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W)
        [(0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W), (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W), (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W), (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W), (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)]
        (0x151c0b02c0b007b00a80d02a031d0a820180601800f80740681d01878#226 : W) (by decide +kernel) (by decide +kernel)).trans p_7_2
    · exact (part_eq 7 2 rows 7 3 (0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W) (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W)
        [(0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W), (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W), (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W), (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W), (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)]
        (0x00029024090248029005024014202000c8320c832000c80283200a000#226 : W) (by decide +kernel) (by decide +kernel)).trans p_7_3
  · interval_cases j
    · exact (part_eq 7 2 rows 8 0 (0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W) (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W)
        [(0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W), (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W), (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W), (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W), (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)]
        (0x33616b0016b000816e9005ba40041980318003180000374000dd00000#226 : W) (by decide +kernel) (by decide +kernel)).trans p_8_0
    · exact (part_eq 7 2 rows 8 1 (0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W) (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W)
        [(0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W), (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W), (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W), (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W), (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)]
        (0x3ffdffdadffd97f5fffad7ffeb5f5ff2ffcc6ffcc0f8fffd6bfff5878#226 : W) (by decide +kernel) (by decide +kernel)).trans p_8_1
    · exact (part_eq 7 2 rows 8 2 (0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W) (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W)
        [(0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W), (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W), (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W), (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W), (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)]
        (0x0c9c005ac0058770002ad000ab1b0672000c6000c0f8001d680075878#226 : W) (by decide +kernel) (by decide +kernel)).trans p_8_2
    · exact (part_eq 7 2 rows 8 3 (0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W) (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W)
        [(0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W), (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W), (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W), (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W), (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)]
        (0x00009480094810049140024500404000ce400ce40000c8a0032280000#226 : W) (by decide +kernel) (by decide +kernel)).trans p_8_3
  · interval_cases j
    · exact (part_eq 7 2 rows 9 0 (0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W) (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W)
        [(0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W), (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W), (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W), (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W), (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)]
        (0x3c416b5ac00001016ebad00000081e20318c60000000375d680000000#226 : W) (by decide +kernel) (by decide +kernel)).trans p_9_0
    · exact (part_eq 7 2 rows 9 1 (0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W) (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W)
        [(0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W), (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W), (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W), (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W), (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)]
        (0x3ffdfffff6b5a7f9fffffdbaeb9f9ff2fffff318c0f8fffffcdd75878#226 : W) (by decide +kernel) (by decide +kernel)).trans p_9_1
    · exact (part_eq 7 2 rows 9 2 (0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W) (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W)
        [(0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W), (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W), (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W), (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W), (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)]
        (0x03bc000016b586f0000005baeb1701d200000318c0f8000000dd75878#226 : W) (by decide +kernel) (by decide +kernel)).trans p_9_2
    · exact (part_eq 7 2 rows 9 3 (0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W) (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W)
        [(0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W), (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W), (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W), (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W), (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)]
        (0x000094a5200020089145280000808000ce7390000000c8a2940000000#226 : W) (by decide +kernel) (by decide +kernel)).trans p_9_3
  · interval_cases j
    · exact (part_eq 7 2 rows 10 0 (0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W) (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)
        [(0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W), (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W), (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W), (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W), (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W)]
        (0x3f916b5ad6b587f00820802082001100318c6318c0f80000000000000#226 : W) (by decide +kernel) (by decide +kernel)).trans p_10_0
    · exact (part_eq 7 2 rows 10 1 (0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W) (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)
        [(0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W), (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W), (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W), (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W), (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W)]
        (0x3ffdffffffffffff6ebad5baeb1f1ffaffffffffffff375d68dd75878#226 : W) (by decide +kernel) (by decide +kernel)).trans p_10_1
    · exact (part_eq 7 2 rows 10 2 (0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W) (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)
        [(0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W), (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W), (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W), (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W), (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W)]
        (0x006c000000000001669a559a691f0ef2000000000000375d68dd75878#226 : W) (by decide +kernel) (by decide +kernel)).trans p_10_2
    · exact (part_eq 7 2 rows 10 3 (0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W) (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)
        [(0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W), (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W), (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W), (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W), (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W)]
        (0x000094a5294a780e0000000000000008ce739ce73f070000000000000#226 : W) (by decide +kernel) (by decide +kernel)).trans p_10_3
  · interval_cases j
    · exact (part_eq 7 2 rows 11 0 (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W) (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W)
        [(0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W), (0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W), (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W), (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W), (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)]
        (0x2ae1c0701c070801c43c0710f0200470c0300c030000c01e030078000#226 : W) (by decide +kernel) (by decide +kernel)).trans p_11_0
    · exact (part_eq 7 2 rows 11 1 (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W) (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W)
        [(0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W), (0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W), (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W), (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W), (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)]
        (0x3ffffe7f9fe7fe73ff3fe7fcfff33ff4fe3f8fe3ff00ff9ff3fe7ff80#226 : W) (by decide +kernel) (by decide +kernel)).trans p_11_1
    · exact (part_eq 7 2 rows 11 2 (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W) (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W)
        [(0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W), (0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W), (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W), (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W), (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)]
        (0x151c0e0380e036300b00e02c03d10a84060180601f000780701e01f80#226 : W) (by decide +kernel) (by decide +kernel)).trans p_11_2
    · exact (part_eq 7 2 rows 11 3 (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W) (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W)
        [(0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W), (0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W), (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W), (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W), (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)]
        (0x0002300c0300c042300300c00c023100380e0380e000380180e006000#226 : W) (by decide +kernel) (by decide +kernel)).trans p_11_3
  · interval_cases j
    · exact (part_eq 7 2 rows 12 0 (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W) (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W)
        [(0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W), (0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W), (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W), (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W), (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)]
        (0x3361ce001ce01001cf10073c40400880c6000c600000c780031e00000#226 : W) (by decide +kernel) (by decide +kernel)).trans p_12_0
    · exact (part_eq 7 2 rows 12 1 (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W) (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W)
        [(0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W), (0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W), (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W), (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W), (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)]
        (0x3ffdfff39fff3eb5fffce7fff3f55ff4fff18fff1f00fffe73fff9f80#226 : W) (by decide +kernel) (by decide +kernel)).trans p_12_1
    · exact (part_eq 7 2 rows 12 2 (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W) (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W)
        [(0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W), (0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W), (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W), (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W), (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)]
        (0x0c9c007380072e30002ce000b3b10674003180031f00001e700079f80#226 : W) (by decide +kernel) (by decide +kernel)).trans p_12_2
    · exact (part_eq 7 2 rows 12 3 (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W) (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W)
        [(0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W), (0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W), (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W), (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W), (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)]
        (0x000031800318008430c000c30004510039c0039c0000386000e180000#226 : W) (by decide +kernel) (by decide +kernel)).trans p_12_3
  · interval_cases j
    · exact (part_eq 7 2 rows 13 0 (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W) (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W)
        [(0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W), (0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W), (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W), (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W), (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)]
        (0x3c41ce7380002001cf3ce00000800e20c63180000000c79e700000000#226 : W) (by decide +kernel) (by decide +kernel)).trans p_13_0
    · exact (part_eq 7 2 rows 13 1 (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W) (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W)
        [(0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W), (0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W), (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W), (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W), (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)]
        (0x3ffdfffffce73f39ffffff3cf3f99ef4fffffc631f00ffffff1e79f80#226 : W) (by decide +kernel) (by decide +kernel)).trans p_13_1
    · exact (part_eq 7 2 rows 13 2 (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W) (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W)
        [(0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W), (0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W), (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W), (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W), (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)]
        (0x03bc00001ce71e300000073cf37100d400000c631f000000031e79f80#226 : W) (by decide +kernel) (by decide +kernel)).trans p_13_2
    · exact (part_eq 7 2 rows 13 3 (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W) (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W)
        [(0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W), (0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W), (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W), (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W), (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)]
        (0x0000318c6000010830c318000008900039ce7000000038618c0000000#226 : W) (by decide +kernel) (by decide +kernel)).trans p_13_3
  · interval_cases j
    · exact (part_eq 7 2 rows 14 0 (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W) (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)
        [(0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W), (0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W), (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W), (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W), (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W)]
        (0x3f91ce739ce73e300820802082000000c6318c631f000000000000000#226 : W) (by decide +kernel) (by decide +kernel)).trans p_14_0
    · exact (part_eq 7 2 rows 14 1 (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W) (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)
        [(0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W), (0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W), (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W), (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W), (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W)]
        (0x3ffdffffffffffffcf3ce73cf3f11ffcffffffffffffc79e731e79f80#226 : W) (by decide +kernel) (by decide +kernel)).trans p_14_1
    · exact (part_eq 7 2 rows 14 2 (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W) (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)
        [(0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W), (0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W), (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W), (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W), (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W)]
        (0x006c000000000001c71c671c71f10ef4000000000000c79e731e79f80#226 : W) (by decide +kernel) (by decide +kernel)).trans p_14_2
    · exact (part_eq 7 2 rows 14 3 (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W) (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)
        [(0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W), (0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W), (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W), (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W), (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W)]
        (0x0000318c6318c1ce000000000000110839ce739ce0ff0000000000000#226 : W) (by decide +kernel) (by decide +kernel)).trans p_14_3
  · interval_cases j
    · exact (part_eq 7 2 rows 15 0 (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W) (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W)
        [(0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W), (0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W), (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W), (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W), (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)]
        (0x2261f0001f000001f41007d040001100f8000f800000f80003e000000#226 : W) (by decide +kernel) (by decide +kernel)).trans p_15_0
    · exact (part_eq 7 2 rows 15 1 (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W) (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W)
        [(0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W), (0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W), (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W), (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W), (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)]
        (0x3be3fffc1fffd8c7ffff07fffc667df0fffe0fffe000ffff83fffe000#226 : W) (by decide +kernel) (by decide +kernel)).trans p_15_1
    · exact (part_eq 7 2 rows 15 2 (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W) (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W)
        [(0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W), (0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W), (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W), (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W), (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)]
        (0x0882007c0007c842002f0000bc222470003e0003e000001f80007e000#226 : W) (by decide +kernel) (by decide +kernel)).trans p_15_2
    · exact (part_eq 7 2 rows 15 3 (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W) (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W)
        [(0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W), (0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W), (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W), (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W), (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)]
        (0x11000f8000f810840bc0002f0044488007c0007c000007e0001f80000#226 : W) (by decide +kernel) (by decide +kernel)).trans p_15_3
  · interval_cases j
    · exact (part_eq 7 2 rows 16 0 (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W) (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W)
        [(0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W), (0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W), (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W), (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W), (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)]
        (0x2841f07c00000001f43f000000001420f83e00000000f81f800000000#226 : W) (by decide +kernel) (by decide +kernel)).trans p_16_0
    · exact (part_eq 7 2 rows 16 1 (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W) (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W)
        [(0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W), (0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W), (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W), (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W), (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)]
        (0x3ee3ffffff07e94bffffffd0fcaabf70ffffff83e000ffffffe07e000#226 : W) (by decide +kernel) (by decide +kernel)).trans p_16_1
    · exact (part_eq 7 2 rows 16 2 (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W) (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W)
        [(0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W), (0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W), (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W), (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W), (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)]
        (0x02a200001f07c842000007d0fc22215000000f83e000000003e07e000#226 : W) (by decide +kernel) (by decide +kernel)).trans p_16_2
    · exact (part_eq 7 2 rows 16 3 (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W) (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W)
        [(0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W), (0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W), (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W), (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W), (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)]
        (0x14000f83e00021080bc0f80000888a0007c1f000000007e07c0000000#226 : W) (by decide +kernel) (by decide +kernel)).trans p_16_3
  · interval_cases j
    · exact (part_eq 7 2 rows 17 0 (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W) (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)
        [(0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W), (0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W), (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W), (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W), (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W)]
        (0x2a81f07c1f07c8420020000080001100f83e0f83e0000000000000000#226 : W) (by decide +kernel) (by decide +kernel)).trans p_17_0
    · exact (part_eq 7 2 rows 17 1 (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W) (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)
        [(0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W), (0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W), (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W), (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W), (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W)]
        (0x3ff3fffffffffffffc3f87f0fe223578fffffffffffff81f83e07e000#226 : W) (by decide +kernel) (by decide +kernel)).trans p_17_1
    · exact (part_eq 7 2 rows 17 2 (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W) (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)
        [(0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W), (0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W), (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W), (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W), (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W)]
        (0x0062000000000001f41f07d07c222470000000000000f81f83e07e000#226 : W) (by decide +kernel) (by decide +kernel)).trans p_17_2
    · exact (part_eq 7 2 rows 17 3 (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W) (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)
        [(0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W), (0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W), (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W), (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W), (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W)]
        (0x15100f83e0f837bc080080200200000807c1f07c1fff0000000000000#226 : W) (by decide +kernel) (by decide +kernel)).trans p_17_3
  · interval_cases j
    · exact (part_eq 7 2 rows 18 0 (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W) (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W)
        [(0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W), (0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W), (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W), (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W), (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)]
        (0x3041ff8000000001ffd0000000001800ffc000000000ffe0000000000#226 : W) (by decide +kernel) (by decide +kernel)).trans p_18_0
    · exact (part_eq 7 2 rows 18 1 (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W) (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W)
        [(0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W), (0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W), (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W), (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W), (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)]
        (0x3f61fffffff8318dffffffff40ccdfa0fffffffc0000ffffffff80000#226 : W) (by decide +kernel) (by decide +kernel)).trans p_18_1
    · exact (part_eq 7 2 rows 18 2 (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W) (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W)
        [(0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W), (0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W), (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W), (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W), (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)]
        (0x032000001ff81084000007ff4044418000000ffc0000000003ff80000#226 : W) (by decide +kernel) (by decide +kernel)).trans p_18_2
    · exact (part_eq 7 2 rows 18 3 (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W) (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W)
        [(0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W), (0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W), (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W), (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W), (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)]
        (0x0c00007fe0002108002ff80000888620003ff0000000001ffc0000000#226 : W) (by decide +kernel) (by decide +kernel)).trans p_18_3
  · interval_cases j
    · exact (part_eq 7 2 rows 19 0 (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W) (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)
        [(0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W), (0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W), (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W), (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W), (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W)]
        (0x3301ff801ff810840800002000001100ffc00ffc00000000000000000#226 : W) (by decide +kernel) (by decide +kernel)).trans p_19_0
    · exact (part_eq 7 2 rows 19 1 (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W) (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)
        [(0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W), (0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W), (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W), (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W), (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W)]
        (0x3ff1fffffffffffffff087ffc2445988ffffffffffffffe003ff80000#226 : W) (by decide +kernel) (by decide +kernel)).trans p_19_1
    · exact (part_eq 7 2 rows 19 2 (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W) (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)
        [(0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W), (0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W), (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W), (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W), (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W)]
        (0x0060000000000001f7d007df40444880000000000000ffe003ff80000#226 : W) (by decide +kernel) (by decide +kernel)).trans p_19_2
    · exact (part_eq 7 2 rows 19 3 (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W) (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)
        [(0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W), (0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W), (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W), (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W), (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W)]
        (0x0c90007fe007ef7a0020800082000008003ff003ffff0000000000000#226 : W) (by decide +kernel) (by decide +kernel)).trans p_19_3
  · interval_cases j
    · exact (part_eq 7 2 rows 20 0 (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W) (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)
        [(0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W), (0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W), (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W), (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W), (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W)]
        (0x3c01ffffe00021080820800000001000fffff00000000000000000000#226 : W) (by decide +kernel) (by decide +kernel)).trans p_20_0
    · exact (part_eq 7 2 rows 20 1 (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W) (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)
        [(0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W), (0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W), (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W), (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W), (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W)]
        (0x3fd1fffffffffffffffff82082889f28fffffffffffffffffc0000000#226 : W) (by decide +kernel) (by decide +kernel)).trans p_20_1
    · exact (part_eq 7 2 rows 20 2 (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W) (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)
        [(0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W), (0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W), (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W), (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W), (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W)]
        (0x0040000000000001f7df780000888e20000000000000fffffc0000000#226 : W) (by decide +kernel) (by decide +kernel)).trans p_20_2
    · exact (part_eq 7 2 rows 20 3 (0x3c41ffffe0002109fffff80000889e20fffff0000000fffffc0000000#226 : W) (0x3f91fffffffffffe0820802082001108ffffffffffff0000000000000#226 : W)
        [(0x3feeb5ad6b5afdeeb3cf7acf3dffe000000000001ef700000000007ff#226 : W), (0x3ffd6b5ad6b587f16ebad5baeb1f1ff2318c6318c0f8375d68dd75878#226 : W), (0x3ffdce739ce73e31cf3ce73cf3f10ef4c6318c631f00c79e731e79f80#226 : W), (0x2ae3f07c1f07c843f43f07d0fc223570f83e0f83e000f81f83e07e000#226 : W), (0x3361ff801ff81085ffd007ff40445980ffc00ffc0000ffe003ff80000#226 : W)]
        (0x039000001fffdef6000000208200010800000fffffff0000000000000#226 : W) (by decide +kernel) (by decide +kernel)).trans p_20_3

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem witness_ok : ∀ x : Fin 7 → Bool, Circuit.eval witness (List.ofFn x) = target x := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem sample_ok : ∀ k : Fin 226, target (fun i => (rows.getD i.val 0)[k.val]) = (~~~goal)[k.val] := by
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

theorem checked : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (28023253746430227177647480279376680319 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (28023253746430227177647480279376680319 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t := by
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
      let x1 : Fin 7 → Bool := fun i => Nat.testBit 9 i.val
      have hle : ∀ j : Fin 7, x0 j = true → x1 j = true := by decide
      have imp := mono_eval C mono x0 x1 hle
      rw [computes, computes] at imp
      exact False.elim ((by decide +kernel : ¬ ((28023253746430227177647480279376680319 : ℕ).testBit (tableIndex x0) = true →
         (28023253746430227177647480279376680319 : ℕ).testBit (tableIndex x1) = true)) imp)

end PEqualNP.Outside.V_meta_94852__k10

theorem PEqualNP.Outside.V_meta_94852__k10 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (28023253746430227177647480279376680319 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (28023253746430227177647480279376680319 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  PEqualNP.Outside.V_meta_94852__k10.checked
