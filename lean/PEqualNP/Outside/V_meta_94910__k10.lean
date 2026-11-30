import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_94910__k10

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

abbrev W := BitVec 244

def ops (x y : W) : List W := [x &&& y, x ||| y, x &&& ~~~y, y &&& ~~~x]
def sep (x : W) : BitVec 122 := ((x >>> 122) ^^^ x).setWidth 122
def cuts (ws : List W) : BitVec 122 := ws.foldr (fun w v => sep w ||| v) 0
def goal : W := (-1 : BitVec 122) ++ (0 : BitVec 122)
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

def differs (i : Fin 122) (w : W) : Prop :=
  w.getLsbD (122+i.val) ≠ w.getLsbD i.val

theorem ops_differs (i : Fin 122) (a b : W) (z : W) (hz : z ∈ basicOps a b)
    (hd : differs i z) : differs i a ∨ differs i b := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  by_contra! fail
  obtain ⟨ha,hb⟩ := fail
  apply hd
  unfold differs at ha hb
  simp only [not_not] at ha hb
  have hi : 122+i.val < 244 := by omega
  have hi' : i.val < 244 := by omega
  rcases hz with rfl | rfl | rfl | rfl <;>
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, hi, hi', decide_true,
      Bool.true_and, ha, hb]

theorem cuts_spec (ws : List W) (i : Fin 122) :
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
  change (cuts ws)[j] = (BitVec.allOnes 122)[j]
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
  · change reachable av (BitVec.allOnes 244 &&& y)
    rw [BitVec.allOnes_and]; exact .inl hy
  rcases hy with rfl|rfl|⟨b,hb,eb⟩
  · rw [show x &&& (0 : W) = 0 from BitVec.and_zero]; exact .inl const
  · change reachable av (x &&& BitVec.allOnes 244)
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

private def bit (k : Fin 244) (z : W) : Bool := z[k.val]
private def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private theorem read_bit (w : List W) (i : ℕ) (k : Fin 244) :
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
theorem action_spec (w : List W) (g : Gate) (hg : legal g) (k : Fin 244) :
    step (w.map (bit k)) g = (w ++ [action w g]).map (bit k) := by
  obtain ⟨op,args⟩ := g
  obtain ⟨hop,cap⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change args.length ≤ 2 at cap
  rcases args with _|⟨i,_|⟨j,_|⟨u,tail⟩⟩⟩ <;> simp at cap
  all_goals have bit0 : (0 : W)[k.val] = false := by change (0#244)[k.val] = false; simp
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
  Nat.testBit (116138040762720327627324444852109672319) (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)

theorem bound_from_search (inputs : List W) (width : inputs.length = 7)
    (nd : inputs.Nodup) (reject : search 8 inputs = false)
    (sample : ∀ k : Fin 244,
      target (fun i => (inputs.getD i.val 0)[k.val]) = (~~~goal)[k.val])
    (gs : List Gate) (o : ℕ) (hg : ∀ g ∈ gs, legal g)
    (he : ∀ x : Fin 7 → Bool, Circuit.eval ⟨gs,o⟩ (List.ofFn x) = target x) :
    8 < binaryCost gs := by
  by_contra! low
  have init : ∀ u ∈ inputs, holds inputs.toFinset u := by
    intro u hu
    exact .inr (.inr ⟨u, List.mem_toFinset.mpr hu, .inl rfl⟩)
  have evaluate (k : Fin 244) :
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
  [(0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W),
   (0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W),
   (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W),
   (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W),
   (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W),
   (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W),
   (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)]

def witness : Circuit :=
  ⟨[⟨.and, [1, 3]⟩, ⟨.and, [7, 4]⟩, ⟨.or, [8, 2]⟩, ⟨.and, [0, 9]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [11, 5]⟩, ⟨.and, [12, 6]⟩, ⟨.or, [1, 13]⟩, ⟨.and, [10, 14]⟩, ⟨.not, [15]⟩], 16⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_0_0 : dispatchOp 2 (optimized 7) (0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W) (0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W)
    [(0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W), (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W), (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W), (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W), (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)]
    (0xd7fffffffffff5b5a77bdfdef7ffffc00000000000000c6080632018c8199#244 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_0_1 : dispatchOp 2 (optimized 7) (0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W) (0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W)
    [(0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W), (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W), (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W), (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W), (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)]
    (0xffffffffffffffffffffffffffffffd4c3330ccc3335ef7ffffffffffffff#244 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_0_2 : dispatchOp 2 (optimized 7) (0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W) (0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W)
    [(0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W), (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W), (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W), (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W), (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)]
    (0x2800000000000a4a5884202108000000411104441110c217358c4d6312a22#244 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_0_3 : dispatchOp 2 (optimized 7) (0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W) (0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W)
    [(0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W), (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W), (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W), (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W), (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)]
    (0x0000000000000000000000000000001482220888222521084a10928425444#244 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_1_0 : dispatchOp 2 (optimized 7) (0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W) (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W)
    [(0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W), (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W), (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W), (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W), (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)]
    (0x7fdfff7ffdfffadeffcef7f3bdf9bbc00000000000000007318c4c6312222#244 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_1_1 : dispatchOp 2 (optimized 7) (0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W) (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W)
    [(0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W), (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W), (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W), (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W), (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)]
    (0xffffffffffffffffffffffffffffffc1555555555556fffff7fffdfffefff#244 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_1_2 : dispatchOp 2 (optimized 7) (0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W) (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W)
    [(0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W), (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W), (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W), (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W), (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)]
    (0x80200080020005210031080c42064400411104441110ce7084632118c8999#244 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_1_3 : dispatchOp 2 (optimized 7) (0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W) (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W)
    [(0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W), (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W), (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W), (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W), (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)]
    (0x0000000000000000000000000000000114445111444631884210908424444#244 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_2_0 : dispatchOp 2 (optimized 7) (0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W) (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W)
    [(0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W), (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W), (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W), (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W), (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)]
    (0x9861e187861e1f27c9f17c7c5f1e5e00001000400100c070340f0d03c2838#244 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_2_1 : dispatchOp 2 (optimized 7) (0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W) (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W)
    [(0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W), (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W), (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W), (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W), (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)]
    (0xffffffffffffffffffffffffffffffe6597965e59797cff7fdff7f7fdfbfb#244 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_2_2 : dispatchOp 2 (optimized 7) (0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W) (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W)
    [(0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W), (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W), (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W), (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W), (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)]
    (0x679e1e7879e1e0d8360e8383a0e1a1c04101040410100e0781e0607818383#244 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_2_3 : dispatchOp 2 (optimized 7) (0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W) (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W)
    [(0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W), (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W), (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W), (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W), (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)]
    (0x00000000000000000000000000000026186861a1868701804810120405040#244 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_3_0 : dispatchOp 2 (optimized 7) (0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W) (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W)
    [(0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W), (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W), (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W), (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W), (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)]
    (0xe07e01f807e01ff911ff887fe21fe400010004001000ce0035e00d7802b80#244 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_3_1 : dispatchOp 2 (optimized 7) (0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W) (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W)
    [(0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W), (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W), (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W), (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W), (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)]
    (0xfffffffffffffffffffffffffffffff85f917e45f917fe77ffef7ffbdffbb#244 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_3_2 : dispatchOp 2 (optimized 7) (0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W) (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W)
    [(0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W), (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W), (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W), (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W), (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)]
    (0x1f81fe07f81fe006ee0077801de01bc04011004401100077800f6003d803b#244 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_3_3 : dispatchOp 2 (optimized 7) (0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W) (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W)
    [(0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W), (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W), (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W), (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W), (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)]
    (0x000000000000000000000000000000381e807a01e80730004a00128005400#244 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_4_0 : dispatchOp 2 (optimized 7) (0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W) (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W)
    [(0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W), (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W), (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W), (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W), (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)]
    (0xff8001fff8001ffffe84207fffe00000400004440000ce7780000d7bd8000#244 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_4_1 : dispatchOp 2 (optimized 7) (0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W) (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W)
    [(0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W), (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W), (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W), (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W), (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)]
    (0xffffffffffffffffffffffffffffffffe1117ffe1117ffffb5ef7ffffabbb#244 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_4_2 : dispatchOp 2 (optimized 7) (0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W) (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W)
    [(0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W), (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W), (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W), (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W), (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)]
    (0x007ffe0007ffe000017bdf80001fffc0011100001110000035ef600002bbb#244 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_4_3 : dispatchOp 2 (optimized 7) (0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W) (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W)
    [(0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W), (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W), (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W), (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W), (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)]
    (0x0000000000000000000000000000003fa0007bba000731880000128420000#244 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_5_0 : dispatchOp 2 (optimized 7) (0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W) (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)
    [(0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W), (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W), (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W), (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W), (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W)]
    (0xfffffe0000001fffffffffa108000000411100000000ce77b5ef600000000#244 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_5_1 : dispatchOp 2 (optimized 7) (0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W) (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)
    [(0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W), (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W), (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W), (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W), (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W)]
    (0xffffffffffffffffffffffffffffffffffff84441117ffffffffed7bdabbb#244 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_5_2 : dispatchOp 2 (optimized 7) (0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W) (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)
    [(0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W), (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W), (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W), (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W), (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W)]
    (0x000001ffffffe0000000005ef7ffffc0000004441110000000000d7bdabbb#244 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_5_3 : dispatchOp 2 (optimized 7) (0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W) (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)
    [(0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W), (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W), (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W), (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W), (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W)]
    (0x0000000000000000000000000000003fbeee8000000731884a10800000000#244 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_6_0 : dispatchOp 2 (optimized 7) (0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W) (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W)
    [(0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W), (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W), (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W), (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W), (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)]
    (0x57dfff7ffdfff094a74ad7d2b5f9bbc000000000000421084210908424444#244 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_6_1 : dispatchOp 2 (optimized 7) (0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W) (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W)
    [(0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W), (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W), (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W), (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W), (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)]
    (0xffffffffffffffffffffffffffffffd59666599966673deffbfffeffff7ff#244 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_6_2 : dispatchOp 2 (optimized 7) (0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W) (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W)
    [(0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W), (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W), (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W), (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W), (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)]
    (0x80200080020005210031080c420644148222088822210c6088632218c9199#244 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_6_3 : dispatchOp 2 (optimized 7) (0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W) (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W)
    [(0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W), (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W), (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W), (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W), (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)]
    (0x2800000000000a4a58842021080000011444511144421087318c4c6312222#244 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_7_0 : dispatchOp 2 (optimized 7) (0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W) (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W)
    [(0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W), (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W), (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W), (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W), (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)]
    (0x9061e187861e152581715c5c571e5e04002000800205016048131204c5058#244 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_7_1 : dispatchOp 2 (optimized 7) (0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W) (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W)
    [(0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W), (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W), (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W), (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W), (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)]
    (0xdfffffffffffffb7effbfffefffffff69a7a69e9a7a7edf8fe7fbf9fefdfd#244 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_7_2 : dispatchOp 2 (optimized 7) (0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W) (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W)
    [(0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W), (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W), (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W), (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W), (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)]
    (0x479e1e7879e1e090260a8382a0e1a1d08202080820202c088260a09828585#244 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_7_3 : dispatchOp 2 (optimized 7) (0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W) (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W)
    [(0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W), (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W), (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W), (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W), (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)]
    (0x0800000000000a024880202008000022185861618582c090340c0d0302820#244 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_8_0 : dispatchOp 2 (optimized 7) (0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W) (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W)
    [(0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W), (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W), (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W), (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W), (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)]
    (0xc07e01f807e015b1017b885ee21fe4100200080020052c004a60129805580#244 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_8_1 : dispatchOp 2 (optimized 7) (0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W) (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W)
    [(0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W), (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W), (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W), (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W), (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)]
    (0xf7fffffffffffffdb7ffdffff7fffffc9fa27e89fa27ff68fff3bffceffdd#244 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_8_2 : dispatchOp 2 (optimized 7) (0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W) (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W)
    [(0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W), (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W), (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W), (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W), (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)]
    (0x1781fe07f81fe004a600578015e01bc480220088022001688013a004e805d#244 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_8_3 : dispatchOp 2 (optimized 7) (0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W) (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W)
    [(0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W), (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W), (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W), (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W), (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)]
    (0x2000000000000a4810840021000000281d807601d802d20035800d6002a00#244 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_9_0 : dispatchOp 2 (optimized 7) (0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W) (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W)
    [(0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W), (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W), (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W), (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W), (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)]
    (0xd78001fff80015b5a600005ef7e000148000088800052d688000129ce8000#244 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_9_1 : dispatchOp 2 (optimized 7) (0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W) (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W)
    [(0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W), (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W), (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W), (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W), (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)]
    (0xffffffffffffffffffffffffffffffffe2227ffe2227ffffca73bffffd5dd#244 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_9_2 : dispatchOp 2 (optimized 7) (0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W) (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W)
    [(0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W), (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W), (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W), (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W), (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)]
    (0x007ffe0007ffe000017bdf80001fffc002220000222000004a73a000055dd#244 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_9_3 : dispatchOp 2 (optimized 7) (0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W) (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W)
    [(0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W), (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W), (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W), (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W), (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)]
    (0x2800000000000a4a588420210800002b600077760002d29700000d6310000#244 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_10_0 : dispatchOp 2 (optimized 7) (0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W) (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)
    [(0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W), (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W), (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W), (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W), (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W)]
    (0xd7fffe00000015b5a77bdf80000000148222000000052d68ca73a00000000#244 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_10_1 : dispatchOp 2 (optimized 7) (0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W) (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)
    [(0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W), (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W), (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W), (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W), (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W)]
    (0xffffffffffffffffffffffffffffffffffff88882227fffffffff29ced5dd#244 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_10_2 : dispatchOp 2 (optimized 7) (0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W) (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)
    [(0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W), (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W), (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W), (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W), (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W)]
    (0x000001ffffffe0000000005ef7ffffc000000888222000000000129ced5dd#244 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_10_3 : dispatchOp 2 (optimized 7) (0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W) (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)
    [(0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W), (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W), (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W), (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W), (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W)]
    (0x2800000000000a4a588420210800002b7ddd80000002d297358c400000000#244 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_11_0 : dispatchOp 2 (optimized 7) (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W) (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W)
    [(0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W), (0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W), (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W), (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W), (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)]
    (0x1841e107841e1a06c9c074701d181a001040410104060180701c1c0706060#244 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_11_1 : dispatchOp 2 (optimized 7) (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W) (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W)
    [(0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W), (0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W), (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W), (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W), (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)]
    (0xffffffffffffffffffffffffffffffe71c7c71f1c7c7f1ff7f9fdfe7f7e7e#244 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_11_2 : dispatchOp 2 (optimized 7) (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W) (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W)
    [(0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W), (0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W), (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W), (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W), (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)]
    (0x679e1e7879e1e0d8360e8383a0e1a1c1040410104040300f0380c0e030606#244 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_11_3 : dispatchOp 2 (optimized 7) (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W) (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W)
    [(0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W), (0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W), (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W), (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W), (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)]
    (0x80200080020005210031080c42064426083820e08381c0700c030300c1818#244 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_12_0 : dispatchOp 2 (optimized 7) (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W) (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W)
    [(0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W), (0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W), (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W), (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W), (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)]
    (0x605e017805e01ad811ce8073a019a000140050014006300073801ce006600#244 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_12_1 : dispatchOp 2 (optimized 7) (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W) (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W)
    [(0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W), (0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W), (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W), (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W), (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)]
    (0xfffffffffffffffffffffffffffffff91fc47f11fc47ff8f7ffcdfff37fe6#244 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_12_2 : dispatchOp 2 (optimized 7) (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W) (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W)
    [(0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W), (0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W), (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W), (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W), (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)]
    (0x1f81fe07f81fe006ee0077801de01bc1004401100440018f001cc00730066#244 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_12_3 : dispatchOp 2 (optimized 7) (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W) (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W)
    [(0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W), (0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W), (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W), (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W), (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)]
    (0x80200080020005210031080c420644380b802e00b801ce000c60031801980#244 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_13_0 : dispatchOp 2 (optimized 7) (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W) (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W)
    [(0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W), (0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W), (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W), (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W), (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)]
    (0x7f80017ff8001adefe842073bde00001000051100006318f00001ce730000#244 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_13_1 : dispatchOp 2 (optimized 7) (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W) (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W)
    [(0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W), (0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W), (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W), (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W), (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)]
    (0xffdffffffdffffffffcef7fffff9bbfff4447fff4447fffff39cdffffe666#244 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_13_2 : dispatchOp 2 (optimized 7) (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W) (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W)
    [(0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W), (0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W), (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W), (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W), (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)]
    (0x005ffe0005ffe000014ad7800019bbc01444000144400000739cc00006666#244 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_13_3 : dispatchOp 2 (optimized 7) (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W) (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W)
    [(0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W), (0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W), (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W), (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W), (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)]
    (0x80000080000005210000000c4200003ee0002eee0001ce7080000318c8000#244 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_14_0 : dispatchOp 2 (optimized 7) (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W) (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)
    [(0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W), (0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W), (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W), (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W), (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W)]
    (0x7fdffe0000001adeffcef7a108000001144400000006318f739cc00000000#244 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_14_1 : dispatchOp 2 (optimized 7) (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W) (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)
    [(0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W), (0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W), (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W), (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W), (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W)]
    (0xffffff7ffdfffffffffffff3bdf9bbffffffd1114447fffffffffce736666#244 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_14_2 : dispatchOp 2 (optimized 7) (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W) (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)
    [(0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W), (0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W), (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W), (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W), (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W)]
    (0x0000017ffdffe00000000052b5f9bbc0000051114440000000001ce736666#244 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_14_3 : dispatchOp 2 (optimized 7) (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W) (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)
    [(0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W), (0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W), (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W), (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W), (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W)]
    (0x8020000000000521003108000000003eebbb80000001ce708c63200000000#244 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_15_0 : dispatchOp 2 (optimized 7) (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W) (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W)
    [(0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W), (0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W), (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W), (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W), (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)]
    (0x8060018006001f2101f1087c421e4420180060018007c0007c001f0007800#244 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_15_1 : dispatchOp 2 (optimized 7) (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W) (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W)
    [(0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W), (0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W), (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W), (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W), (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)]
    (0xf87fe1ff87fe1fffd9fffc7fff1ffe3e1ff87fe1ff87fff07fff1fffc7ff8#244 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_15_2 : dispatchOp 2 (optimized 7) (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W) (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W)
    [(0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W), (0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W), (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W), (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W), (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)]
    (0x1801e007801e0006c80074001d001a06007801e0078001f0001f0007c0078#244 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_15_3 : dispatchOp 2 (optimized 7) (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W) (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W)
    [(0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W), (0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W), (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W), (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W), (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)]
    (0x601e007801e000d8100e8003a001a01807801e0078003e0003e000f800780#244 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_16_0 : dispatchOp 2 (optimized 7) (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W) (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W)
    [(0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W), (0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W), (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W), (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W), (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)]
    (0x9800018780001f27c880207c5f000026000061e00007c1f000001f07c0000#244 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_16_1 : dispatchOp 2 (optimized 7) (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W) (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W)
    [(0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W), (0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W), (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W), (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W), (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)]
    (0xffe1e1fffe1e1ffffff57c7ffffe5e3ff8787fff8787fffffc1f1fffff878#244 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_16_2 : dispatchOp 2 (optimized 7) (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W) (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W)
    [(0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W), (0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W), (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W), (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W), (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)]
    (0x0061e000061e000001715c00001e5e0018780001878000007c1f000007878#244 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_16_3 : dispatchOp 2 (optimized 7) (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W) (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W)
    [(0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W), (0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W), (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W), (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W), (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)]
    (0x67800078780000d836040003a0e00019e0001e1e00003e0f800000f838000#244 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_17_0 : dispatchOp 2 (optimized 7) (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W) (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)
    [(0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W), (0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W), (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W), (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W), (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W)]
    (0x9861e00000001f27c9f17c2008000026187800000007c1f07c1f000000000#244 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_17_1 : dispatchOp 2 (optimized 7) (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W) (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)
    [(0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W), (0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W), (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W), (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W), (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W)]
    (0xffffff87861e1ffffffffffd5f1e5e3fffffe1e18787ffffffffff07c7878#244 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_17_2 : dispatchOp 2 (optimized 7) (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W) (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)
    [(0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W), (0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W), (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W), (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W), (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W)]
    (0x00000187861e00000000005c571e5e00000061e18780000000001f07c7878#244 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_17_3 : dispatchOp 2 (optimized 7) (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W) (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)
    [(0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W), (0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W), (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W), (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W), (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W)]
    (0x679e1e00000000d8360e838100000019e787800000003e0f83e0e00000000#244 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_18_0 : dispatchOp 2 (optimized 7) (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W) (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W)
    [(0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W), (0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W), (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W), (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W), (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)]
    (0xe00001f800001ff91084007fe200003800007e000007fe0000001ff800000#244 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_18_1 : dispatchOp 2 (optimized 7) (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W) (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W)
    [(0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W), (0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W), (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W), (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W), (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)]
    (0xfffe01ffffe01fffffffa87fffffe43fff807ffff807ffffffe01ffffff80#244 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_18_2 : dispatchOp 2 (optimized 7) (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W) (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W)
    [(0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W), (0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W), (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W), (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W), (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)]
    (0x007e000007e00000017b8800001fe4001f800001f80000007fe0000007f80#244 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_18_3 : dispatchOp 2 (optimized 7) (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W) (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W)
    [(0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W), (0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W), (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W), (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W), (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)]
    (0x1f800007f8000006ee0020001de00007e00001fe000001ff80000007f8000#244 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_19_0 : dispatchOp 2 (optimized 7) (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W) (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)
    [(0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W), (0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W), (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W), (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W), (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W)]
    (0xe07e000000001ff911ff8821000000381f8000000007fe007fe0000000000#244 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_19_1 : dispatchOp 2 (optimized 7) (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W) (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)
    [(0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W), (0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W), (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W), (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W), (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W)]
    (0xfffffff807e01fffffffffffea1fe43ffffffe01f807fffffffffff807f80#244 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_19_2 : dispatchOp 2 (optimized 7) (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W) (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)
    [(0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W), (0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W), (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W), (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W), (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W)]
    (0x000001f807e000000000005ee21fe40000007e01f800000000001ff807f80#244 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_19_3 : dispatchOp 2 (optimized 7) (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W) (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)
    [(0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W), (0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W), (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W), (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W), (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W)]
    (0x1f81fe0000000006ee00778008000007e07f8000000001ff801fe00000000#244 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_20_0 : dispatchOp 2 (optimized 7) (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W) (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)
    [(0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W), (0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W), (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W), (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W), (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W)]
    (0xff80000000001ffffe8420210800003fe00000000007ffff8000000000000#244 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_20_1 : dispatchOp 2 (optimized 7) (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W) (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)
    [(0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W), (0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W), (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W), (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W), (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W)]
    (0xfffffffff8001fffffffffffffe0003ffffffffe0007fffffffffffff8000#244 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_20_2 : dispatchOp 2 (optimized 7) (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W) (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)
    [(0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W), (0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W), (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W), (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W), (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W)]
    (0x000001fff80000000000005ef7e0000000007ffe0000000000001ffff8000#244 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_20_3 : dispatchOp 2 (optimized 7) (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W) (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)
    [(0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W), (0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W), (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W), (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W), (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W)]
    (0x007ffe0000000000017bdf80000000001fff8000000000007fffe00000000#244 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject : search 8 rows = false := by
  refine search_split 8 rows ?_ (by decide +kernel)
  refine optimized_split 7 2 rows 21 (by decide +kernel) (by decide +kernel) ?_
  intro i hi j hj
  interval_cases i
  · interval_cases j
    · exact (part_eq 7 2 rows 0 0 (0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W) (0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W)
        [(0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W), (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W), (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W), (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W), (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)]
        (0xd7fffffffffff5b5a77bdfdef7ffffc00000000000000c6080632018c8199#244 : W) (by decide +kernel) (by decide +kernel)).trans p_0_0
    · exact (part_eq 7 2 rows 0 1 (0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W) (0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W)
        [(0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W), (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W), (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W), (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W), (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)]
        (0xffffffffffffffffffffffffffffffd4c3330ccc3335ef7ffffffffffffff#244 : W) (by decide +kernel) (by decide +kernel)).trans p_0_1
    · exact (part_eq 7 2 rows 0 2 (0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W) (0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W)
        [(0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W), (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W), (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W), (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W), (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)]
        (0x2800000000000a4a5884202108000000411104441110c217358c4d6312a22#244 : W) (by decide +kernel) (by decide +kernel)).trans p_0_2
    · exact (part_eq 7 2 rows 0 3 (0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W) (0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W)
        [(0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W), (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W), (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W), (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W), (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)]
        (0x0000000000000000000000000000001482220888222521084a10928425444#244 : W) (by decide +kernel) (by decide +kernel)).trans p_0_3
  · interval_cases j
    · exact (part_eq 7 2 rows 1 0 (0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W) (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W)
        [(0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W), (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W), (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W), (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W), (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)]
        (0x7fdfff7ffdfffadeffcef7f3bdf9bbc00000000000000007318c4c6312222#244 : W) (by decide +kernel) (by decide +kernel)).trans p_1_0
    · exact (part_eq 7 2 rows 1 1 (0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W) (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W)
        [(0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W), (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W), (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W), (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W), (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)]
        (0xffffffffffffffffffffffffffffffc1555555555556fffff7fffdfffefff#244 : W) (by decide +kernel) (by decide +kernel)).trans p_1_1
    · exact (part_eq 7 2 rows 1 2 (0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W) (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W)
        [(0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W), (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W), (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W), (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W), (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)]
        (0x80200080020005210031080c42064400411104441110ce7084632118c8999#244 : W) (by decide +kernel) (by decide +kernel)).trans p_1_2
    · exact (part_eq 7 2 rows 1 3 (0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W) (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W)
        [(0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W), (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W), (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W), (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W), (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)]
        (0x0000000000000000000000000000000114445111444631884210908424444#244 : W) (by decide +kernel) (by decide +kernel)).trans p_1_3
  · interval_cases j
    · exact (part_eq 7 2 rows 2 0 (0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W) (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W)
        [(0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W), (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W), (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W), (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W), (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)]
        (0x9861e187861e1f27c9f17c7c5f1e5e00001000400100c070340f0d03c2838#244 : W) (by decide +kernel) (by decide +kernel)).trans p_2_0
    · exact (part_eq 7 2 rows 2 1 (0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W) (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W)
        [(0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W), (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W), (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W), (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W), (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)]
        (0xffffffffffffffffffffffffffffffe6597965e59797cff7fdff7f7fdfbfb#244 : W) (by decide +kernel) (by decide +kernel)).trans p_2_1
    · exact (part_eq 7 2 rows 2 2 (0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W) (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W)
        [(0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W), (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W), (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W), (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W), (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)]
        (0x679e1e7879e1e0d8360e8383a0e1a1c04101040410100e0781e0607818383#244 : W) (by decide +kernel) (by decide +kernel)).trans p_2_2
    · exact (part_eq 7 2 rows 2 3 (0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W) (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W)
        [(0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W), (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W), (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W), (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W), (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)]
        (0x00000000000000000000000000000026186861a1868701804810120405040#244 : W) (by decide +kernel) (by decide +kernel)).trans p_2_3
  · interval_cases j
    · exact (part_eq 7 2 rows 3 0 (0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W) (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W)
        [(0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W), (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W), (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W), (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W), (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)]
        (0xe07e01f807e01ff911ff887fe21fe400010004001000ce0035e00d7802b80#244 : W) (by decide +kernel) (by decide +kernel)).trans p_3_0
    · exact (part_eq 7 2 rows 3 1 (0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W) (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W)
        [(0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W), (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W), (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W), (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W), (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)]
        (0xfffffffffffffffffffffffffffffff85f917e45f917fe77ffef7ffbdffbb#244 : W) (by decide +kernel) (by decide +kernel)).trans p_3_1
    · exact (part_eq 7 2 rows 3 2 (0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W) (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W)
        [(0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W), (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W), (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W), (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W), (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)]
        (0x1f81fe07f81fe006ee0077801de01bc04011004401100077800f6003d803b#244 : W) (by decide +kernel) (by decide +kernel)).trans p_3_2
    · exact (part_eq 7 2 rows 3 3 (0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W) (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W)
        [(0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W), (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W), (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W), (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W), (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)]
        (0x000000000000000000000000000000381e807a01e80730004a00128005400#244 : W) (by decide +kernel) (by decide +kernel)).trans p_3_3
  · interval_cases j
    · exact (part_eq 7 2 rows 4 0 (0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W) (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W)
        [(0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W), (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W), (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W), (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W), (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)]
        (0xff8001fff8001ffffe84207fffe00000400004440000ce7780000d7bd8000#244 : W) (by decide +kernel) (by decide +kernel)).trans p_4_0
    · exact (part_eq 7 2 rows 4 1 (0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W) (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W)
        [(0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W), (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W), (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W), (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W), (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)]
        (0xffffffffffffffffffffffffffffffffe1117ffe1117ffffb5ef7ffffabbb#244 : W) (by decide +kernel) (by decide +kernel)).trans p_4_1
    · exact (part_eq 7 2 rows 4 2 (0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W) (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W)
        [(0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W), (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W), (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W), (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W), (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)]
        (0x007ffe0007ffe000017bdf80001fffc0011100001110000035ef600002bbb#244 : W) (by decide +kernel) (by decide +kernel)).trans p_4_2
    · exact (part_eq 7 2 rows 4 3 (0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W) (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W)
        [(0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W), (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W), (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W), (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W), (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)]
        (0x0000000000000000000000000000003fa0007bba000731880000128420000#244 : W) (by decide +kernel) (by decide +kernel)).trans p_4_3
  · interval_cases j
    · exact (part_eq 7 2 rows 5 0 (0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W) (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)
        [(0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W), (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W), (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W), (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W), (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W)]
        (0xfffffe0000001fffffffffa108000000411100000000ce77b5ef600000000#244 : W) (by decide +kernel) (by decide +kernel)).trans p_5_0
    · exact (part_eq 7 2 rows 5 1 (0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W) (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)
        [(0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W), (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W), (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W), (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W), (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W)]
        (0xffffffffffffffffffffffffffffffffffff84441117ffffffffed7bdabbb#244 : W) (by decide +kernel) (by decide +kernel)).trans p_5_1
    · exact (part_eq 7 2 rows 5 2 (0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W) (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)
        [(0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W), (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W), (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W), (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W), (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W)]
        (0x000001ffffffe0000000005ef7ffffc0000004441110000000000d7bdabbb#244 : W) (by decide +kernel) (by decide +kernel)).trans p_5_2
    · exact (part_eq 7 2 rows 5 3 (0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W) (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)
        [(0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W), (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W), (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W), (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W), (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W)]
        (0x0000000000000000000000000000003fbeee8000000731884a10800000000#244 : W) (by decide +kernel) (by decide +kernel)).trans p_5_3
  · interval_cases j
    · exact (part_eq 7 2 rows 6 0 (0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W) (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W)
        [(0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W), (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W), (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W), (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W), (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)]
        (0x57dfff7ffdfff094a74ad7d2b5f9bbc000000000000421084210908424444#244 : W) (by decide +kernel) (by decide +kernel)).trans p_6_0
    · exact (part_eq 7 2 rows 6 1 (0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W) (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W)
        [(0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W), (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W), (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W), (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W), (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)]
        (0xffffffffffffffffffffffffffffffd59666599966673deffbfffeffff7ff#244 : W) (by decide +kernel) (by decide +kernel)).trans p_6_1
    · exact (part_eq 7 2 rows 6 2 (0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W) (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W)
        [(0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W), (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W), (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W), (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W), (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)]
        (0x80200080020005210031080c420644148222088822210c6088632218c9199#244 : W) (by decide +kernel) (by decide +kernel)).trans p_6_2
    · exact (part_eq 7 2 rows 6 3 (0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W) (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W)
        [(0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W), (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W), (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W), (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W), (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)]
        (0x2800000000000a4a58842021080000011444511144421087318c4c6312222#244 : W) (by decide +kernel) (by decide +kernel)).trans p_6_3
  · interval_cases j
    · exact (part_eq 7 2 rows 7 0 (0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W) (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W)
        [(0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W), (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W), (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W), (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W), (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)]
        (0x9061e187861e152581715c5c571e5e04002000800205016048131204c5058#244 : W) (by decide +kernel) (by decide +kernel)).trans p_7_0
    · exact (part_eq 7 2 rows 7 1 (0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W) (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W)
        [(0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W), (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W), (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W), (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W), (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)]
        (0xdfffffffffffffb7effbfffefffffff69a7a69e9a7a7edf8fe7fbf9fefdfd#244 : W) (by decide +kernel) (by decide +kernel)).trans p_7_1
    · exact (part_eq 7 2 rows 7 2 (0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W) (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W)
        [(0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W), (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W), (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W), (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W), (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)]
        (0x479e1e7879e1e090260a8382a0e1a1d08202080820202c088260a09828585#244 : W) (by decide +kernel) (by decide +kernel)).trans p_7_2
    · exact (part_eq 7 2 rows 7 3 (0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W) (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W)
        [(0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W), (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W), (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W), (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W), (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)]
        (0x0800000000000a024880202008000022185861618582c090340c0d0302820#244 : W) (by decide +kernel) (by decide +kernel)).trans p_7_3
  · interval_cases j
    · exact (part_eq 7 2 rows 8 0 (0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W) (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W)
        [(0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W), (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W), (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W), (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W), (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)]
        (0xc07e01f807e015b1017b885ee21fe4100200080020052c004a60129805580#244 : W) (by decide +kernel) (by decide +kernel)).trans p_8_0
    · exact (part_eq 7 2 rows 8 1 (0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W) (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W)
        [(0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W), (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W), (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W), (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W), (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)]
        (0xf7fffffffffffffdb7ffdffff7fffffc9fa27e89fa27ff68fff3bffceffdd#244 : W) (by decide +kernel) (by decide +kernel)).trans p_8_1
    · exact (part_eq 7 2 rows 8 2 (0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W) (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W)
        [(0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W), (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W), (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W), (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W), (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)]
        (0x1781fe07f81fe004a600578015e01bc480220088022001688013a004e805d#244 : W) (by decide +kernel) (by decide +kernel)).trans p_8_2
    · exact (part_eq 7 2 rows 8 3 (0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W) (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W)
        [(0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W), (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W), (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W), (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W), (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)]
        (0x2000000000000a4810840021000000281d807601d802d20035800d6002a00#244 : W) (by decide +kernel) (by decide +kernel)).trans p_8_3
  · interval_cases j
    · exact (part_eq 7 2 rows 9 0 (0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W) (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W)
        [(0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W), (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W), (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W), (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W), (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)]
        (0xd78001fff80015b5a600005ef7e000148000088800052d688000129ce8000#244 : W) (by decide +kernel) (by decide +kernel)).trans p_9_0
    · exact (part_eq 7 2 rows 9 1 (0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W) (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W)
        [(0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W), (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W), (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W), (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W), (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)]
        (0xffffffffffffffffffffffffffffffffe2227ffe2227ffffca73bffffd5dd#244 : W) (by decide +kernel) (by decide +kernel)).trans p_9_1
    · exact (part_eq 7 2 rows 9 2 (0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W) (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W)
        [(0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W), (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W), (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W), (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W), (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)]
        (0x007ffe0007ffe000017bdf80001fffc002220000222000004a73a000055dd#244 : W) (by decide +kernel) (by decide +kernel)).trans p_9_2
    · exact (part_eq 7 2 rows 9 3 (0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W) (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W)
        [(0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W), (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W), (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W), (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W), (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)]
        (0x2800000000000a4a588420210800002b600077760002d29700000d6310000#244 : W) (by decide +kernel) (by decide +kernel)).trans p_9_3
  · interval_cases j
    · exact (part_eq 7 2 rows 10 0 (0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W) (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)
        [(0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W), (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W), (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W), (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W), (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W)]
        (0xd7fffe00000015b5a77bdf80000000148222000000052d68ca73a00000000#244 : W) (by decide +kernel) (by decide +kernel)).trans p_10_0
    · exact (part_eq 7 2 rows 10 1 (0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W) (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)
        [(0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W), (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W), (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W), (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W), (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W)]
        (0xffffffffffffffffffffffffffffffffffff88882227fffffffff29ced5dd#244 : W) (by decide +kernel) (by decide +kernel)).trans p_10_1
    · exact (part_eq 7 2 rows 10 2 (0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W) (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)
        [(0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W), (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W), (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W), (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W), (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W)]
        (0x000001ffffffe0000000005ef7ffffc000000888222000000000129ced5dd#244 : W) (by decide +kernel) (by decide +kernel)).trans p_10_2
    · exact (part_eq 7 2 rows 10 3 (0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W) (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)
        [(0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W), (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W), (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W), (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W), (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W)]
        (0x2800000000000a4a588420210800002b7ddd80000002d297358c400000000#244 : W) (by decide +kernel) (by decide +kernel)).trans p_10_3
  · interval_cases j
    · exact (part_eq 7 2 rows 11 0 (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W) (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W)
        [(0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W), (0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W), (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W), (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W), (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)]
        (0x1841e107841e1a06c9c074701d181a001040410104060180701c1c0706060#244 : W) (by decide +kernel) (by decide +kernel)).trans p_11_0
    · exact (part_eq 7 2 rows 11 1 (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W) (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W)
        [(0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W), (0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W), (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W), (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W), (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)]
        (0xffffffffffffffffffffffffffffffe71c7c71f1c7c7f1ff7f9fdfe7f7e7e#244 : W) (by decide +kernel) (by decide +kernel)).trans p_11_1
    · exact (part_eq 7 2 rows 11 2 (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W) (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W)
        [(0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W), (0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W), (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W), (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W), (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)]
        (0x679e1e7879e1e0d8360e8383a0e1a1c1040410104040300f0380c0e030606#244 : W) (by decide +kernel) (by decide +kernel)).trans p_11_2
    · exact (part_eq 7 2 rows 11 3 (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W) (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W)
        [(0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W), (0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W), (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W), (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W), (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)]
        (0x80200080020005210031080c42064426083820e08381c0700c030300c1818#244 : W) (by decide +kernel) (by decide +kernel)).trans p_11_3
  · interval_cases j
    · exact (part_eq 7 2 rows 12 0 (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W) (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W)
        [(0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W), (0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W), (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W), (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W), (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)]
        (0x605e017805e01ad811ce8073a019a000140050014006300073801ce006600#244 : W) (by decide +kernel) (by decide +kernel)).trans p_12_0
    · exact (part_eq 7 2 rows 12 1 (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W) (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W)
        [(0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W), (0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W), (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W), (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W), (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)]
        (0xfffffffffffffffffffffffffffffff91fc47f11fc47ff8f7ffcdfff37fe6#244 : W) (by decide +kernel) (by decide +kernel)).trans p_12_1
    · exact (part_eq 7 2 rows 12 2 (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W) (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W)
        [(0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W), (0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W), (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W), (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W), (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)]
        (0x1f81fe07f81fe006ee0077801de01bc1004401100440018f001cc00730066#244 : W) (by decide +kernel) (by decide +kernel)).trans p_12_2
    · exact (part_eq 7 2 rows 12 3 (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W) (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W)
        [(0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W), (0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W), (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W), (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W), (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)]
        (0x80200080020005210031080c420644380b802e00b801ce000c60031801980#244 : W) (by decide +kernel) (by decide +kernel)).trans p_12_3
  · interval_cases j
    · exact (part_eq 7 2 rows 13 0 (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W) (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W)
        [(0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W), (0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W), (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W), (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W), (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)]
        (0x7f80017ff8001adefe842073bde00001000051100006318f00001ce730000#244 : W) (by decide +kernel) (by decide +kernel)).trans p_13_0
    · exact (part_eq 7 2 rows 13 1 (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W) (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W)
        [(0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W), (0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W), (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W), (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W), (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)]
        (0xffdffffffdffffffffcef7fffff9bbfff4447fff4447fffff39cdffffe666#244 : W) (by decide +kernel) (by decide +kernel)).trans p_13_1
    · exact (part_eq 7 2 rows 13 2 (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W) (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W)
        [(0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W), (0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W), (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W), (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W), (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)]
        (0x005ffe0005ffe000014ad7800019bbc01444000144400000739cc00006666#244 : W) (by decide +kernel) (by decide +kernel)).trans p_13_2
    · exact (part_eq 7 2 rows 13 3 (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W) (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W)
        [(0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W), (0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W), (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W), (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W), (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)]
        (0x80000080000005210000000c4200003ee0002eee0001ce7080000318c8000#244 : W) (by decide +kernel) (by decide +kernel)).trans p_13_3
  · interval_cases j
    · exact (part_eq 7 2 rows 14 0 (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W) (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)
        [(0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W), (0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W), (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W), (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W), (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W)]
        (0x7fdffe0000001adeffcef7a108000001144400000006318f739cc00000000#244 : W) (by decide +kernel) (by decide +kernel)).trans p_14_0
    · exact (part_eq 7 2 rows 14 1 (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W) (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)
        [(0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W), (0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W), (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W), (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W), (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W)]
        (0xffffff7ffdfffffffffffff3bdf9bbffffffd1114447fffffffffce736666#244 : W) (by decide +kernel) (by decide +kernel)).trans p_14_1
    · exact (part_eq 7 2 rows 14 2 (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W) (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)
        [(0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W), (0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W), (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W), (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W), (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W)]
        (0x0000017ffdffe00000000052b5f9bbc0000051114440000000001ce736666#244 : W) (by decide +kernel) (by decide +kernel)).trans p_14_2
    · exact (part_eq 7 2 rows 14 3 (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W) (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)
        [(0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W), (0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W), (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W), (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W), (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W)]
        (0x8020000000000521003108000000003eebbb80000001ce708c63200000000#244 : W) (by decide +kernel) (by decide +kernel)).trans p_14_3
  · interval_cases j
    · exact (part_eq 7 2 rows 15 0 (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W) (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W)
        [(0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W), (0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W), (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W), (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W), (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)]
        (0x8060018006001f2101f1087c421e4420180060018007c0007c001f0007800#244 : W) (by decide +kernel) (by decide +kernel)).trans p_15_0
    · exact (part_eq 7 2 rows 15 1 (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W) (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W)
        [(0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W), (0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W), (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W), (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W), (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)]
        (0xf87fe1ff87fe1fffd9fffc7fff1ffe3e1ff87fe1ff87fff07fff1fffc7ff8#244 : W) (by decide +kernel) (by decide +kernel)).trans p_15_1
    · exact (part_eq 7 2 rows 15 2 (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W) (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W)
        [(0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W), (0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W), (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W), (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W), (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)]
        (0x1801e007801e0006c80074001d001a06007801e0078001f0001f0007c0078#244 : W) (by decide +kernel) (by decide +kernel)).trans p_15_2
    · exact (part_eq 7 2 rows 15 3 (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W) (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W)
        [(0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W), (0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W), (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W), (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W), (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)]
        (0x601e007801e000d8100e8003a001a01807801e0078003e0003e000f800780#244 : W) (by decide +kernel) (by decide +kernel)).trans p_15_3
  · interval_cases j
    · exact (part_eq 7 2 rows 16 0 (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W) (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W)
        [(0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W), (0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W), (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W), (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W), (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)]
        (0x9800018780001f27c880207c5f000026000061e00007c1f000001f07c0000#244 : W) (by decide +kernel) (by decide +kernel)).trans p_16_0
    · exact (part_eq 7 2 rows 16 1 (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W) (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W)
        [(0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W), (0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W), (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W), (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W), (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)]
        (0xffe1e1fffe1e1ffffff57c7ffffe5e3ff8787fff8787fffffc1f1fffff878#244 : W) (by decide +kernel) (by decide +kernel)).trans p_16_1
    · exact (part_eq 7 2 rows 16 2 (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W) (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W)
        [(0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W), (0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W), (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W), (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W), (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)]
        (0x0061e000061e000001715c00001e5e0018780001878000007c1f000007878#244 : W) (by decide +kernel) (by decide +kernel)).trans p_16_2
    · exact (part_eq 7 2 rows 16 3 (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W) (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W)
        [(0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W), (0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W), (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W), (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W), (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)]
        (0x67800078780000d836040003a0e00019e0001e1e00003e0f800000f838000#244 : W) (by decide +kernel) (by decide +kernel)).trans p_16_3
  · interval_cases j
    · exact (part_eq 7 2 rows 17 0 (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W) (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)
        [(0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W), (0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W), (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W), (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W), (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W)]
        (0x9861e00000001f27c9f17c2008000026187800000007c1f07c1f000000000#244 : W) (by decide +kernel) (by decide +kernel)).trans p_17_0
    · exact (part_eq 7 2 rows 17 1 (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W) (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)
        [(0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W), (0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W), (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W), (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W), (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W)]
        (0xffffff87861e1ffffffffffd5f1e5e3fffffe1e18787ffffffffff07c7878#244 : W) (by decide +kernel) (by decide +kernel)).trans p_17_1
    · exact (part_eq 7 2 rows 17 2 (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W) (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)
        [(0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W), (0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W), (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W), (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W), (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W)]
        (0x00000187861e00000000005c571e5e00000061e18780000000001f07c7878#244 : W) (by decide +kernel) (by decide +kernel)).trans p_17_2
    · exact (part_eq 7 2 rows 17 3 (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W) (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)
        [(0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W), (0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W), (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W), (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W), (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W)]
        (0x679e1e00000000d8360e838100000019e787800000003e0f83e0e00000000#244 : W) (by decide +kernel) (by decide +kernel)).trans p_17_3
  · interval_cases j
    · exact (part_eq 7 2 rows 18 0 (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W) (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W)
        [(0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W), (0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W), (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W), (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W), (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)]
        (0xe00001f800001ff91084007fe200003800007e000007fe0000001ff800000#244 : W) (by decide +kernel) (by decide +kernel)).trans p_18_0
    · exact (part_eq 7 2 rows 18 1 (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W) (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W)
        [(0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W), (0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W), (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W), (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W), (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)]
        (0xfffe01ffffe01fffffffa87fffffe43fff807ffff807ffffffe01ffffff80#244 : W) (by decide +kernel) (by decide +kernel)).trans p_18_1
    · exact (part_eq 7 2 rows 18 2 (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W) (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W)
        [(0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W), (0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W), (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W), (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W), (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)]
        (0x007e000007e00000017b8800001fe4001f800001f80000007fe0000007f80#244 : W) (by decide +kernel) (by decide +kernel)).trans p_18_2
    · exact (part_eq 7 2 rows 18 3 (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W) (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W)
        [(0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W), (0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W), (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W), (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W), (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)]
        (0x1f800007f8000006ee0020001de00007e00001fe000001ff80000007f8000#244 : W) (by decide +kernel) (by decide +kernel)).trans p_18_3
  · interval_cases j
    · exact (part_eq 7 2 rows 19 0 (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W) (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)
        [(0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W), (0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W), (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W), (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W), (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W)]
        (0xe07e000000001ff911ff8821000000381f8000000007fe007fe0000000000#244 : W) (by decide +kernel) (by decide +kernel)).trans p_19_0
    · exact (part_eq 7 2 rows 19 1 (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W) (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)
        [(0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W), (0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W), (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W), (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W), (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W)]
        (0xfffffff807e01fffffffffffea1fe43ffffffe01f807fffffffffff807f80#244 : W) (by decide +kernel) (by decide +kernel)).trans p_19_1
    · exact (part_eq 7 2 rows 19 2 (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W) (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)
        [(0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W), (0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W), (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W), (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W), (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W)]
        (0x000001f807e000000000005ee21fe40000007e01f800000000001ff807f80#244 : W) (by decide +kernel) (by decide +kernel)).trans p_19_2
    · exact (part_eq 7 2 rows 19 3 (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W) (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)
        [(0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W), (0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W), (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W), (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W), (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W)]
        (0x1f81fe0000000006ee00778008000007e07f8000000001ff801fe00000000#244 : W) (by decide +kernel) (by decide +kernel)).trans p_19_3
  · interval_cases j
    · exact (part_eq 7 2 rows 20 0 (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W) (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)
        [(0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W), (0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W), (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W), (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W), (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W)]
        (0xff80000000001ffffe8420210800003fe00000000007ffff8000000000000#244 : W) (by decide +kernel) (by decide +kernel)).trans p_20_0
    · exact (part_eq 7 2 rows 20 1 (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W) (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)
        [(0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W), (0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W), (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W), (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W), (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W)]
        (0xfffffffff8001fffffffffffffe0003ffffffffe0007fffffffffffff8000#244 : W) (by decide +kernel) (by decide +kernel)).trans p_20_1
    · exact (part_eq 7 2 rows 20 2 (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W) (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)
        [(0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W), (0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W), (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W), (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W), (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W)]
        (0x000001fff80000000000005ef7e0000000007ffe0000000000001ffff8000#244 : W) (by decide +kernel) (by decide +kernel)).trans p_20_2
    · exact (part_eq 7 2 rows 20 3 (0xff8001fff8001ffffe84207fffe0003fe0007ffe0007ffff80001ffff8000#244 : W) (0xfffffe0000001fffffffffa10800003fffff80000007ffffffffe00000000#244 : W)
        [(0xffffffffffffffffffffffffffffffc0411104441110ce77b5ef6d7bdabbb#244 : W), (0xd7fffffffffff5b5a77bdfdef7ffffd48222088822252d68ca73b29ced5dd#244 : W), (0x7fdfff7ffdfffadeffcef7f3bdf9bbc1144451114446318f739cdce736666#244 : W), (0x9861e187861e1f27c9f17c7c5f1e5e26187861e18787c1f07c1f1f07c7878#244 : W), (0xe07e01f807e01ff911ff887fe21fe4381f807e01f807fe007fe01ff807f80#244 : W)]
        (0x007ffe0000000000017bdf80000000001fff8000000000007fffe00000000#244 : W) (by decide +kernel) (by decide +kernel)).trans p_20_3

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem witness_ok : ∀ x : Fin 7 → Bool, Circuit.eval witness (List.ofFn x) = target x := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem sample_ok : ∀ k : Fin 244, target (fun i => (rows.getD i.val 0)[k.val]) = (~~~goal)[k.val] := by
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

theorem checked : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (116138040762720327627324444852109672319 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (116138040762720327627324444852109672319 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t := by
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
      let x0 : Fin 7 → Bool := fun i => Nat.testBit 3 i.val
      let x1 : Fin 7 → Bool := fun i => Nat.testBit 7 i.val
      have hle : ∀ j : Fin 7, x0 j = true → x1 j = true := by decide
      have imp := mono_eval C mono x0 x1 hle
      rw [computes, computes] at imp
      exact False.elim ((by decide +kernel : ¬ ((116138040762720327627324444852109672319 : ℕ).testBit (tableIndex x0) = true →
         (116138040762720327627324444852109672319 : ℕ).testBit (tableIndex x1) = true)) imp)

end PEqualNP.Outside.V_meta_94910__k10

theorem PEqualNP.Outside.V_meta_94910__k10 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (116138040762720327627324444852109672319 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (116138040762720327627324444852109672319 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  PEqualNP.Outside.V_meta_94910__k10.checked
