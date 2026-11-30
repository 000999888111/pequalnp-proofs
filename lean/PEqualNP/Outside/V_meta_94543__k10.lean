import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_94543__k10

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

abbrev W := BitVec 248

def ops (x y : W) : List W := [x &&& y, x ||| y, x &&& ~~~y, y &&& ~~~x]
def sep (x : W) : BitVec 124 := ((x >>> 124) ^^^ x).setWidth 124
def cuts (ws : List W) : BitVec 124 := ws.foldr (fun w v => sep w ||| v) 0
def goal : W := (-1 : BitVec 124) ++ (0 : BitVec 124)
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

def differs (i : Fin 124) (w : W) : Prop :=
  w.getLsbD (124+i.val) ≠ w.getLsbD i.val

theorem ops_differs (i : Fin 124) (a b : W) (z : W) (hz : z ∈ basicOps a b)
    (hd : differs i z) : differs i a ∨ differs i b := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  by_contra! fail
  obtain ⟨ha,hb⟩ := fail
  apply hd
  unfold differs at ha hb
  simp only [not_not] at ha hb
  have hi : 124+i.val < 248 := by omega
  have hi' : i.val < 248 := by omega
  rcases hz with rfl | rfl | rfl | rfl <;>
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, hi, hi', decide_true,
      Bool.true_and, ha, hb]

theorem cuts_spec (ws : List W) (i : Fin 124) :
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
  change (cuts ws)[j] = (BitVec.allOnes 124)[j]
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
  · change reachable av (BitVec.allOnes 248 &&& y)
    rw [BitVec.allOnes_and]; exact .inl hy
  rcases hy with rfl|rfl|⟨b,hb,eb⟩
  · rw [show x &&& (0 : W) = 0 from BitVec.and_zero]; exact .inl const
  · change reachable av (x &&& BitVec.allOnes 248)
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

private def bit (k : Fin 248) (z : W) : Bool := z[k.val]
private def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private theorem read_bit (w : List W) (i : ℕ) (k : Fin 248) :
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
theorem action_spec (w : List W) (g : Gate) (hg : legal g) (k : Fin 248) :
    step (w.map (bit k)) g = (w ++ [action w g]).map (bit k) := by
  obtain ⟨op,args⟩ := g
  obtain ⟨hop,cap⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change args.length ≤ 2 at cap
  rcases args with _|⟨i,_|⟨j,_|⟨u,tail⟩⟩⟩ <;> simp at cap
  all_goals have bit0 : (0 : W)[k.val] = false := by change (0#248)[k.val] = false; simp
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
  Nat.testBit (22695962397391862523711842370509542743) (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)

theorem bound_from_search (inputs : List W) (width : inputs.length = 7)
    (nd : inputs.Nodup) (reject : search 8 inputs = false)
    (sample : ∀ k : Fin 248,
      target (fun i => (inputs.getD i.val 0)[k.val]) = (~~~goal)[k.val])
    (gs : List Gate) (o : ℕ) (hg : ∀ g ∈ gs, legal g)
    (he : ∀ x : Fin 7 → Bool, Circuit.eval ⟨gs,o⟩ (List.ofFn x) = target x) :
    8 < binaryCost gs := by
  by_contra! low
  have init : ∀ u ∈ inputs, holds inputs.toFinset u := by
    intro u hu
    exact .inr (.inr ⟨u, List.mem_toFinset.mpr hu, .inl rfl⟩)
  have evaluate (k : Fin 248) :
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
  [(0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W),
   (0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W),
   (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W),
   (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W),
   (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W),
   (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W),
   (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)]

def witness : Circuit :=
  ⟨[⟨.or, [2, 3]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [0, 7]⟩, ⟨.and, [4, 9]⟩, ⟨.or, [0, 11]⟩, ⟨.or, [8, 12]⟩, ⟨.and, [1, 13]⟩, ⟨.or, [10, 14]⟩, ⟨.not, [15]⟩], 16⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_0_0 : dispatchOp 2 (optimized 7) (0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W) (0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W)
    [(0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W), (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W), (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W), (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W), (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)]
    (0xffffe010449008224804112410891290000000000000000000000000000000#248 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_0_1 : dispatchOp 2 (optimized 7) (0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W) (0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W)
    [(0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W), (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W), (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W), (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W), (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)]
    (0xfffffffffffffffffffffffffffffff777c0071ddf038eef81c777cf7bf36f#248 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_0_2 : dispatchOp 2 (optimized 7) (0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W) (0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W)
    [(0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W), (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W), (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W), (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W), (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)]
    (0x00000ae22265711132b8889908464960000007000703800381c001c0007007#248 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_0_3 : dispatchOp 2 (optimized 7) (0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W) (0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W)
    [(0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W), (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W), (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W), (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W), (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)]
    (0x0000150d990a86cc85436642e730a40777c0001dd8000eec0007760f7b8368#248 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_1_0 : dispatchOp 2 (optimized 7) (0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W) (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W)
    [(0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W), (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W), (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W), (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W), (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)]
    (0xbbbc08a2062451031228818900c24320000000000000000000000000000000#248 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_1_1 : dispatchOp 2 (optimized 7) (0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W) (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W)
    [(0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W), (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W), (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W), (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W), (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)]
    (0xfffffbf6fefdfb7f7efdbfbf3fcffffbbbc19f61e7cfb0f3e7d879f07c7c77#248 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_1_2 : dispatchOp 2 (optimized 7) (0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W) (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W)
    [(0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W), (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W), (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W), (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W), (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)]
    (0x4443e25060d1283068941834180d18d0000007000703800381c001c0007007#248 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_1_3 : dispatchOp 2 (optimized 7) (0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W) (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W)
    [(0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W), (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W), (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W), (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W), (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)]
    (0x000011049808824c044126022700a40bbbc19861e0cc30f0661878307c0c70#248 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_2_0 : dispatchOp 2 (optimized 7) (0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W) (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W)
    [(0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W), (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W), (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W), (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W), (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)]
    (0xdddc0a42604521302290981118045840000000000000000000000000000000#248 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_2_1 : dispatchOp 2 (optimized 7) (0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W) (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W)
    [(0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W), (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W), (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W), (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W), (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)]
    (0xfffffef7eeff7bf77fbdfbbff9cffffccc01e77e07f3bf03f9df81ff807f87#248 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_2_2 : dispatchOp 2 (optimized 7) (0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W) (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W)
    [(0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W), (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W), (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W), (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W), (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)]
    (0x2223e0b006b05803582c01ac00cb03b0000007000703800381c001c0007007#248 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_2_3 : dispatchOp 2 (optimized 7) (0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W) (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W)
    [(0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W), (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W), (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W), (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W), (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)]
    (0x00001405880a02c405016202e100a40ccc01e07e00f03f00781f803f800f80#248 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_3_0 : dispatchOp 2 (optimized 7) (0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W) (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W)
    [(0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W), (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W), (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W), (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W), (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)]
    (0xeee84af00005780002bc000118cf0000000007000003800001c00000007000#248 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_3_1 : dispatchOp 2 (optimized 7) (0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W) (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W)
    [(0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W), (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W), (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W), (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W), (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)]
    (0xfffffffb77fffdbbfffeddffffff5bf8ee85ff8007ffc003ffe001fffff007#248 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_3_2 : dispatchOp 2 (optimized 7) (0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W) (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W)
    [(0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W), (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W), (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W), (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W), (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)]
    (0x1117a00266f00133780099bc00005bf00000000007000003800001c0000007#248 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_3_3 : dispatchOp 2 (optimized 7) (0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W) (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W)
    [(0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W), (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W), (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W), (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W), (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)]
    (0x00001509110a848885424442e7300008ee85f88000fc40007e20003fff8000#248 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_4_0 : dispatchOp 2 (optimized 7) (0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W) (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W)
    [(0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W), (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W), (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W), (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W), (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)]
    (0xf0f28af266f0000002bc99bc00000000000007000700000001c001c0000000#248 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_4_1 : dispatchOp 2 (optimized 7) (0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W) (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W)
    [(0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W), (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W), (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W), (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W), (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)]
    (0xfffffffffff579337ffffffd5adf5bff0929ffffff038003ffffffc0007007#248 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_4_2 : dispatchOp 2 (optimized 7) (0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W) (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W)
    [(0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W), (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W), (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W), (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W), (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)]
    (0x0f0d6000000579337800000118cf5bf0000000000003800380000000007007#248 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_4_3 : dispatchOp 2 (optimized 7) (0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W) (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W)
    [(0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W), (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W), (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W), (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W), (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)]
    (0x0000150d99000000054366404210000f0929f8fff80000007e3ffe00000000#248 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_5_0 : dispatchOp 2 (optimized 7) (0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W) (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)
    [(0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W), (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W), (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W), (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W), (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W)]
    (0xff030af266f579337800000000000000000007000703800380000000000000#248 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_5_1 : dispatchOp 2 (optimized 7) (0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W) (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)
    [(0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W), (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W), (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W), (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W), (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W)]
    (0xfffffffffffffffffabc99bd9cef5bff9031ffffffffffff81c001c0007007#248 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_5_2 : dispatchOp 2 (optimized 7) (0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W) (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)
    [(0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W), (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W), (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W), (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W), (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W)]
    (0x00fce0000000000002bc99bd18cf5bf0000000000000000001c001c0007007#248 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_5_3 : dispatchOp 2 (optimized 7) (0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W) (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)
    [(0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W), (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W), (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W), (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W), (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W)]
    (0x0000150d990a86cc800000008420000f9031f8fff8fc7ffc00000000000000#248 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_6_0 : dispatchOp 2 (optimized 7) (0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W) (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W)
    [(0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W), (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W), (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W), (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W), (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)]
    (0xbbbc11049c08824e044127022780a60333c00001c00000e000007000780060#248 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_6_1 : dispatchOp 2 (optimized 7) (0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W) (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W)
    [(0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W), (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W), (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W), (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W), (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)]
    (0xfffffdbfdfbedfefdf6ff7eff7fbf7bfffc1987df8cc3efc661f7e3f7f8f78#248 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_6_2 : dispatchOp 2 (optimized 7) (0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W) (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W)
    [(0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W), (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W), (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W), (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W), (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)]
    (0x4443e41941920ca0c9065064d03910944400001c18000e0c0007060f038308#248 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_6_3 : dispatchOp 2 (optimized 7) (0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W) (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W)
    [(0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W), (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W), (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W), (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W), (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)]
    (0x000008a20224510112288089004241288801986020cc301066180830040c10#248 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_7_0 : dispatchOp 2 (optimized 7) (0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W) (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W)
    [(0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W), (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W), (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W), (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W), (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)]
    (0xdddc1405c80a02e405017202f100b4044400001c00000e000007000f000300#248 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_7_1 : dispatchOp 2 (optimized 7) (0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W) (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W)
    [(0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W), (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W), (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W), (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W), (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)]
    (0xffffff5ffddfaffeefd7ff77ffbdfedfffc1e07fd8f03fec781ff63ffb8fe8#248 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_7_2 : dispatchOp 2 (optimized 7) (0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W) (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W)
    [(0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W), (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W), (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W), (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W), (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)]
    (0x2223e11815908c0ac846056406b9029333c00001d80000ec000076007b8068#248 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_7_3 : dispatchOp 2 (optimized 7) (0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W) (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W)
    [(0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W), (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W), (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W), (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W), (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)]
    (0x00000a422045211022908811080448488801e06200f0310078188030800c80#248 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_8_0 : dispatchOp 2 (optimized 7) (0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W) (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W)
    [(0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W), (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W), (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W), (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W), (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)]
    (0xeee85519110a8c8885464442f7b9000066800000000000000000000f7b8000#248 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_8_1 : dispatchOp 2 (optimized 7) (0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W) (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W)
    [(0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W), (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W), (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W), (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W), (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)]
    (0xfffffffddd9ffeeecfff7767ffffb69fffc5ff9dd8ffceec7fe7763ffff368#248 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_8_2 : dispatchOp 2 (optimized 7) (0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W) (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W)
    [(0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W), (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W), (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W), (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W), (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)]
    (0x1117a004cc900266480133240000b6971140001dd8000eec00077600000368#248 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_8_3 : dispatchOp 2 (optimized 7) (0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W) (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W)
    [(0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W), (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W), (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W), (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W), (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)]
    (0x00000ae00005700002b80001084600088805ff8000ffc0007fe00030847000#248 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_9_0 : dispatchOp 2 (optimized 7) (0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W) (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W)
    [(0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W), (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W), (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W), (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W), (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)]
    (0xf0f2951ddd90000005477764421000070100001dd800000000077600000000#248 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_9_1 : dispatchOp 2 (optimized 7) (0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W) (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W)
    [(0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W), (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W), (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W), (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W), (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)]
    (0xfffffffffffa8eeecffffffef7b9b69f7fe9ffffff000eec7fffffcf7b8368#248 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_9_2 : dispatchOp 2 (optimized 7) (0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W) (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W)
    [(0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W), (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W), (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W), (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W), (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)]
    (0x0f0d6000000a8eeec8000002b5a9b69076c0000000000eec0000000f7b8368#248 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_9_3 : dispatchOp 2 (optimized 7) (0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W) (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W)
    [(0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W), (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W), (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W), (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W), (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)]
    (0x00000ae22260000002b88898000000080829ffe2270000007ff889c0000000#248 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_10_0 : dispatchOp 2 (optimized 7) (0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W) (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)
    [(0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W), (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W), (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W), (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W), (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W)]
    (0xff03151ddd9a8eeec8000000842000071000001dd8000eec00000000000000#248 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_10_1 : dispatchOp 2 (optimized 7) (0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W) (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)
    [(0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W), (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W), (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W), (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W), (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W)]
    (0xfffffffffffffffffd477766f7b9b69ff7f1ffffffffffff8007760f7b8368#248 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_10_2 : dispatchOp 2 (optimized 7) (0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W) (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)
    [(0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W), (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W), (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W), (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W), (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W)]
    (0x00fce00000000000054777667399b69067c00000000000000007760f7b8368#248 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_10_3 : dispatchOp 2 (optimized 7) (0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W) (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)
    [(0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W), (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W), (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W), (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W), (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W)]
    (0x00000ae22265711130000000000000088031ffe227fff11380000000000000#248 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_11_0 : dispatchOp 2 (optimized 7) (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W) (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W)
    [(0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W), (0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W), (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W), (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W), (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)]
    (0x999c1806880c03440601a2032100e4088801806000c0300060180030000c00#248 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_11_1 : dispatchOp 2 (optimized 7) (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W) (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W)
    [(0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W), (0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W), (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W), (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W), (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)]
    (0xfffc1fe7fe6ff3ff37f9ff9bffc6ff6fffc1f87fe0fc3ff07e1ff83ffc0ff0#248 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_11_2 : dispatchOp 2 (optimized 7) (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W) (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W)
    [(0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W), (0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W), (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W), (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W), (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)]
    (0x222001a01620d00b1068058806c2032333c01801e00c00f0060078007c0070#248 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_11_3 : dispatchOp 2 (optimized 7) (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W) (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W)
    [(0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W), (0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W), (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W), (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W), (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)]
    (0x44400641604320b021905810d80418444400601e00300f001807800f800380#248 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_12_0 : dispatchOp 2 (optimized 7) (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W) (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W)
    [(0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W), (0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W), (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W), (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W), (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)]
    (0xaaa819a0100cd0080668040327c20008aa81980000cc0000660000307c0000#248 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_12_1 : dispatchOp 2 (optimized 7) (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W) (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W)
    [(0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W), (0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W), (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W), (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W), (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)]
    (0xfffc5fff9f2fffcf97ffe7cbffffe72bffc5ffe1e0fff0f07ff8783ffffc70#248 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_12_2 : dispatchOp 2 (optimized 7) (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W) (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W)
    [(0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W), (0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W), (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W), (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W), (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)]
    (0x111400068e2003471001a3880000e72311400061e00030f000187800000c70#248 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_12_3 : dispatchOp 2 (optimized 7) (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W) (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W)
    [(0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W), (0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W), (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W), (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W), (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)]
    (0x4440465901032c8081964040d83d0000440467800033c00019e0000f83f000#248 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_13_0 : dispatchOp 2 (optimized 7) (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W) (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W)
    [(0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W), (0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W), (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W), (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W), (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)]
    (0xb0b019a69e2000000669a7880200000b09019861e000000066187800000000#248 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_13_1 : dispatchOp 2 (optimized 7) (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W) (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W)
    [(0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W), (0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W), (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W), (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W), (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)]
    (0xfbfe9ffffffcd34f17ffffff67d2e72fbbe9ffffffcc30f07ffffff07c0c70#248 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_13_2 : dispatchOp 2 (optimized 7) (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W) (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W)
    [(0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W), (0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W), (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W), (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W), (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)]
    (0x0b0c0000000cd34f1000000325c2e720b2c0000000cc30f0000000307c0c70#248 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_13_3 : dispatchOp 2 (optimized 7) (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W) (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W)
    [(0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W), (0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W), (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W), (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W), (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)]
    (0x4042865961d0000001965874401000040028679e1f00000019e787c0000000#248 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_14_0 : dispatchOp 2 (optimized 7) (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W) (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)
    [(0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W), (0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W), (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W), (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W), (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W)]
    (0xbb0019a69e2cd34f100000000400000b90019861e0cc30f000000000000000#248 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_14_1 : dispatchOp 2 (optimized 7) (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W) (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)
    [(0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W), (0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W), (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W), (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W), (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W)]
    (0xffbf1ffffffffffffe69a78ba7e2e72fbbf1ffffffffffffe61878307c0c70#248 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_14_2 : dispatchOp 2 (optimized 7) (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W) (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)
    [(0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W), (0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W), (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W), (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W), (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W)]
    (0x00bc0000000000000669a78b23c2e7202bc0000000000000661878307c0c70#248 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_14_3 : dispatchOp 2 (optimized 7) (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W) (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)
    [(0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W), (0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W), (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W), (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W), (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W)]
    (0x4403065961d32cb0e8000000802000040030679e1f33cf0f80000000000000#248 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_15_0 : dispatchOp 2 (optimized 7) (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W) (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W)
    [(0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W), (0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W), (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W), (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W), (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)]
    (0xccc81e41000f208007904003f9040008cc01e00000f000007800003f800000#248 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_15_1 : dispatchOp 2 (optimized 7) (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W) (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W)
    [(0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W), (0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W), (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W), (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W), (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)]
    (0xfffc5ffff94ffffca7fffe53fffffc4cee85fffe00ffff007fff803fffff80#248 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_15_2 : dispatchOp 2 (optimized 7) (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W) (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W)
    [(0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W), (0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W), (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W), (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W), (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)]
    (0x11140006e84003742001ba100000fc440000007e00003f00001f8000000f80#248 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_15_3 : dispatchOp 2 (optimized 7) (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W) (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W)
    [(0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W), (0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W), (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W), (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W), (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)]
    (0x222041b81100dc08806e044006fb000022841f80000fc00007e000007ff000#248 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_16_0 : dispatchOp 2 (optimized 7) (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W) (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W)
    [(0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W), (0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W), (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W), (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W), (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)]
    (0xd0d01e47e84000000791fa104000000c0801e07e00000000781f8000000000#248 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_16_1 : dispatchOp 2 (optimized 7) (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W) (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W)
    [(0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W), (0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W), (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W), (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W), (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)]
    (0xfdfe9fffffff23f427fffffffb14fc4fcd29fffffff03f007fffffff800f80#248 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_16_2 : dispatchOp 2 (optimized 7) (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W) (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W)
    [(0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W), (0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W), (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W), (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W), (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)]
    (0x0d0c0000000f23f420000003b904fc40c400000000f03f000000003f800f80#248 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_16_3 : dispatchOp 2 (optimized 7) (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W) (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W)
    [(0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W), (0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W), (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W), (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W), (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)]
    (0x202281b817b00000006e05ec0210000301281f81ff00000007e07fc0000000#248 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_17_0 : dispatchOp 2 (optimized 7) (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W) (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)
    [(0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W), (0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W), (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W), (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W), (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W)]
    (0xdd001e47e84f23f4200000008000000c8001e07e00f03f0000000000000000#248 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_17_1 : dispatchOp 2 (optimized 7) (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W) (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)
    [(0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W), (0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W), (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W), (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W), (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W)]
    (0xffdf1fffffffffffff91fa13fd24fc4fdc31fffffffffffff81f803f800f80#248 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_17_2 : dispatchOp 2 (optimized 7) (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W) (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)
    [(0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W), (0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W), (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W), (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W), (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W)]
    (0x00dc0000000000000791fa137904fc404c00000000000000781f803f800f80#248 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_17_3 : dispatchOp 2 (optimized 7) (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W) (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)
    [(0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W), (0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W), (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W), (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W), (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W)]
    (0x220301b817b0dc0bd80000000420000310301f81ff0fc0ff80000000000000#248 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_18_0 : dispatchOp 2 (optimized 7) (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W) (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W)
    [(0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W), (0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W), (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W), (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W), (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)]
    (0xe0e01ff91100000007fe4440421000080801ff80000000007fe00000000000#248 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_18_1 : dispatchOp 2 (optimized 7) (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W) (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W)
    [(0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W), (0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W), (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W), (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W), (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)]
    (0xfefadffffffffc8887ffffffffff000fefadffffffffc0007ffffffffff000#248 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_18_2 : dispatchOp 2 (optimized 7) (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W) (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W)
    [(0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W), (0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W), (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W), (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W), (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)]
    (0x0e084000000ffc8880000003bdef0000e684000000ffc0000000003ffff000#248 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_18_3 : dispatchOp 2 (optimized 7) (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W) (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W)
    [(0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W), (0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W), (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W), (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W), (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)]
    (0x10128006eef000000001bbbc000000070128007fff000000001fffc0000000#248 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_19_0 : dispatchOp 2 (optimized 7) (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W) (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)
    [(0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W), (0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W), (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W), (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W), (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W)]
    (0xee001ff9110ffc8880000000842000088001ff8000ffc00000000000000000#248 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_19_1 : dispatchOp 2 (optimized 7) (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W) (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)
    [(0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W), (0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W), (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W), (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W), (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W)]
    (0xffeb5ffffffffffffffe4443ffff000ffeb5ffffffffffffffe0003ffff000#248 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_19_2 : dispatchOp 2 (optimized 7) (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W) (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)
    [(0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W), (0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W), (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W), (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W), (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W)]
    (0x00e840000000000007fe44437bdf00006e840000000000007fe0003ffff000#248 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_19_3 : dispatchOp 2 (optimized 7) (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W) (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)
    [(0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W), (0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W), (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W), (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W), (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W)]
    (0x11030006eef0037778000000000000071030007fff003fff80000000000000#248 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_20_0 : dispatchOp 2 (optimized 7) (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W) (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)
    [(0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W), (0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W), (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W), (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W), (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W)]
    (0xf0021ffffff00000000000000000000f0021ffffff00000000000000000000#248 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_20_1 : dispatchOp 2 (optimized 7) (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W) (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)
    [(0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W), (0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W), (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W), (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W), (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W)]
    (0xfff39ffffffffffffffffffcc630000f9939ffffffffffffffffffc0000000#248 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_20_2 : dispatchOp 2 (optimized 7) (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W) (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)
    [(0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W), (0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W), (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W), (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W), (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W)]
    (0x00f080000000000007fffffc4210000009080000000000007fffffc0000000#248 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem p_20_3 : dispatchOp 2 (optimized 7) (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W) (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)
    [(0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W), (0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W), (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W), (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W), (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W)]
    (0x0f010000000ffffff8000000842000009010000000ffffff80000000000000#248 : W) = false := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject : search 8 rows = false := by
  refine search_split 8 rows ?_ (by decide +kernel)
  refine optimized_split 7 2 rows 21 (by decide +kernel) (by decide +kernel) ?_
  intro i hi j hj
  interval_cases i
  · interval_cases j
    · exact (part_eq 7 2 rows 0 0 (0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W) (0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W)
        [(0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W), (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W), (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W), (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W), (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)]
        (0xffffe010449008224804112410891290000000000000000000000000000000#248 : W) (by decide +kernel) (by decide +kernel)).trans p_0_0
    · exact (part_eq 7 2 rows 0 1 (0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W) (0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W)
        [(0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W), (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W), (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W), (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W), (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)]
        (0xfffffffffffffffffffffffffffffff777c0071ddf038eef81c777cf7bf36f#248 : W) (by decide +kernel) (by decide +kernel)).trans p_0_1
    · exact (part_eq 7 2 rows 0 2 (0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W) (0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W)
        [(0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W), (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W), (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W), (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W), (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)]
        (0x00000ae22265711132b8889908464960000007000703800381c001c0007007#248 : W) (by decide +kernel) (by decide +kernel)).trans p_0_2
    · exact (part_eq 7 2 rows 0 3 (0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W) (0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W)
        [(0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W), (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W), (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W), (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W), (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)]
        (0x0000150d990a86cc85436642e730a40777c0001dd8000eec0007760f7b8368#248 : W) (by decide +kernel) (by decide +kernel)).trans p_0_3
  · interval_cases j
    · exact (part_eq 7 2 rows 1 0 (0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W) (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W)
        [(0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W), (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W), (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W), (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W), (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)]
        (0xbbbc08a2062451031228818900c24320000000000000000000000000000000#248 : W) (by decide +kernel) (by decide +kernel)).trans p_1_0
    · exact (part_eq 7 2 rows 1 1 (0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W) (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W)
        [(0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W), (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W), (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W), (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W), (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)]
        (0xfffffbf6fefdfb7f7efdbfbf3fcffffbbbc19f61e7cfb0f3e7d879f07c7c77#248 : W) (by decide +kernel) (by decide +kernel)).trans p_1_1
    · exact (part_eq 7 2 rows 1 2 (0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W) (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W)
        [(0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W), (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W), (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W), (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W), (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)]
        (0x4443e25060d1283068941834180d18d0000007000703800381c001c0007007#248 : W) (by decide +kernel) (by decide +kernel)).trans p_1_2
    · exact (part_eq 7 2 rows 1 3 (0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W) (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W)
        [(0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W), (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W), (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W), (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W), (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)]
        (0x000011049808824c044126022700a40bbbc19861e0cc30f0661878307c0c70#248 : W) (by decide +kernel) (by decide +kernel)).trans p_1_3
  · interval_cases j
    · exact (part_eq 7 2 rows 2 0 (0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W) (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W)
        [(0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W), (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W), (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W), (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W), (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)]
        (0xdddc0a42604521302290981118045840000000000000000000000000000000#248 : W) (by decide +kernel) (by decide +kernel)).trans p_2_0
    · exact (part_eq 7 2 rows 2 1 (0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W) (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W)
        [(0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W), (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W), (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W), (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W), (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)]
        (0xfffffef7eeff7bf77fbdfbbff9cffffccc01e77e07f3bf03f9df81ff807f87#248 : W) (by decide +kernel) (by decide +kernel)).trans p_2_1
    · exact (part_eq 7 2 rows 2 2 (0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W) (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W)
        [(0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W), (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W), (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W), (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W), (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)]
        (0x2223e0b006b05803582c01ac00cb03b0000007000703800381c001c0007007#248 : W) (by decide +kernel) (by decide +kernel)).trans p_2_2
    · exact (part_eq 7 2 rows 2 3 (0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W) (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W)
        [(0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W), (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W), (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W), (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W), (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)]
        (0x00001405880a02c405016202e100a40ccc01e07e00f03f00781f803f800f80#248 : W) (by decide +kernel) (by decide +kernel)).trans p_2_3
  · interval_cases j
    · exact (part_eq 7 2 rows 3 0 (0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W) (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W)
        [(0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W), (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W), (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W), (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W), (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)]
        (0xeee84af00005780002bc000118cf0000000007000003800001c00000007000#248 : W) (by decide +kernel) (by decide +kernel)).trans p_3_0
    · exact (part_eq 7 2 rows 3 1 (0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W) (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W)
        [(0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W), (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W), (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W), (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W), (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)]
        (0xfffffffb77fffdbbfffeddffffff5bf8ee85ff8007ffc003ffe001fffff007#248 : W) (by decide +kernel) (by decide +kernel)).trans p_3_1
    · exact (part_eq 7 2 rows 3 2 (0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W) (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W)
        [(0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W), (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W), (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W), (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W), (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)]
        (0x1117a00266f00133780099bc00005bf00000000007000003800001c0000007#248 : W) (by decide +kernel) (by decide +kernel)).trans p_3_2
    · exact (part_eq 7 2 rows 3 3 (0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W) (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W)
        [(0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W), (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W), (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W), (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W), (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)]
        (0x00001509110a848885424442e7300008ee85f88000fc40007e20003fff8000#248 : W) (by decide +kernel) (by decide +kernel)).trans p_3_3
  · interval_cases j
    · exact (part_eq 7 2 rows 4 0 (0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W) (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W)
        [(0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W), (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W), (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W), (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W), (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)]
        (0xf0f28af266f0000002bc99bc00000000000007000700000001c001c0000000#248 : W) (by decide +kernel) (by decide +kernel)).trans p_4_0
    · exact (part_eq 7 2 rows 4 1 (0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W) (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W)
        [(0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W), (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W), (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W), (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W), (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)]
        (0xfffffffffff579337ffffffd5adf5bff0929ffffff038003ffffffc0007007#248 : W) (by decide +kernel) (by decide +kernel)).trans p_4_1
    · exact (part_eq 7 2 rows 4 2 (0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W) (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W)
        [(0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W), (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W), (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W), (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W), (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)]
        (0x0f0d6000000579337800000118cf5bf0000000000003800380000000007007#248 : W) (by decide +kernel) (by decide +kernel)).trans p_4_2
    · exact (part_eq 7 2 rows 4 3 (0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W) (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W)
        [(0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W), (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W), (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W), (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W), (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)]
        (0x0000150d99000000054366404210000f0929f8fff80000007e3ffe00000000#248 : W) (by decide +kernel) (by decide +kernel)).trans p_4_3
  · interval_cases j
    · exact (part_eq 7 2 rows 5 0 (0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W) (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)
        [(0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W), (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W), (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W), (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W), (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W)]
        (0xff030af266f579337800000000000000000007000703800380000000000000#248 : W) (by decide +kernel) (by decide +kernel)).trans p_5_0
    · exact (part_eq 7 2 rows 5 1 (0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W) (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)
        [(0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W), (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W), (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W), (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W), (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W)]
        (0xfffffffffffffffffabc99bd9cef5bff9031ffffffffffff81c001c0007007#248 : W) (by decide +kernel) (by decide +kernel)).trans p_5_1
    · exact (part_eq 7 2 rows 5 2 (0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W) (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)
        [(0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W), (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W), (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W), (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W), (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W)]
        (0x00fce0000000000002bc99bd18cf5bf0000000000000000001c001c0007007#248 : W) (by decide +kernel) (by decide +kernel)).trans p_5_2
    · exact (part_eq 7 2 rows 5 3 (0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W) (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)
        [(0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W), (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W), (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W), (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W), (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W)]
        (0x0000150d990a86cc800000008420000f9031f8fff8fc7ffc00000000000000#248 : W) (by decide +kernel) (by decide +kernel)).trans p_5_3
  · interval_cases j
    · exact (part_eq 7 2 rows 6 0 (0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W) (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W)
        [(0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W), (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W), (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W), (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W), (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)]
        (0xbbbc11049c08824e044127022780a60333c00001c00000e000007000780060#248 : W) (by decide +kernel) (by decide +kernel)).trans p_6_0
    · exact (part_eq 7 2 rows 6 1 (0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W) (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W)
        [(0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W), (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W), (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W), (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W), (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)]
        (0xfffffdbfdfbedfefdf6ff7eff7fbf7bfffc1987df8cc3efc661f7e3f7f8f78#248 : W) (by decide +kernel) (by decide +kernel)).trans p_6_1
    · exact (part_eq 7 2 rows 6 2 (0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W) (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W)
        [(0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W), (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W), (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W), (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W), (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)]
        (0x4443e41941920ca0c9065064d03910944400001c18000e0c0007060f038308#248 : W) (by decide +kernel) (by decide +kernel)).trans p_6_2
    · exact (part_eq 7 2 rows 6 3 (0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W) (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W)
        [(0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W), (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W), (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W), (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W), (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)]
        (0x000008a20224510112288089004241288801986020cc301066180830040c10#248 : W) (by decide +kernel) (by decide +kernel)).trans p_6_3
  · interval_cases j
    · exact (part_eq 7 2 rows 7 0 (0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W) (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W)
        [(0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W), (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W), (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W), (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W), (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)]
        (0xdddc1405c80a02e405017202f100b4044400001c00000e000007000f000300#248 : W) (by decide +kernel) (by decide +kernel)).trans p_7_0
    · exact (part_eq 7 2 rows 7 1 (0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W) (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W)
        [(0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W), (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W), (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W), (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W), (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)]
        (0xffffff5ffddfaffeefd7ff77ffbdfedfffc1e07fd8f03fec781ff63ffb8fe8#248 : W) (by decide +kernel) (by decide +kernel)).trans p_7_1
    · exact (part_eq 7 2 rows 7 2 (0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W) (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W)
        [(0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W), (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W), (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W), (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W), (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)]
        (0x2223e11815908c0ac846056406b9029333c00001d80000ec000076007b8068#248 : W) (by decide +kernel) (by decide +kernel)).trans p_7_2
    · exact (part_eq 7 2 rows 7 3 (0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W) (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W)
        [(0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W), (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W), (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W), (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W), (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)]
        (0x00000a422045211022908811080448488801e06200f0310078188030800c80#248 : W) (by decide +kernel) (by decide +kernel)).trans p_7_3
  · interval_cases j
    · exact (part_eq 7 2 rows 8 0 (0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W) (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W)
        [(0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W), (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W), (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W), (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W), (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)]
        (0xeee85519110a8c8885464442f7b9000066800000000000000000000f7b8000#248 : W) (by decide +kernel) (by decide +kernel)).trans p_8_0
    · exact (part_eq 7 2 rows 8 1 (0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W) (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W)
        [(0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W), (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W), (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W), (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W), (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)]
        (0xfffffffddd9ffeeecfff7767ffffb69fffc5ff9dd8ffceec7fe7763ffff368#248 : W) (by decide +kernel) (by decide +kernel)).trans p_8_1
    · exact (part_eq 7 2 rows 8 2 (0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W) (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W)
        [(0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W), (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W), (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W), (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W), (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)]
        (0x1117a004cc900266480133240000b6971140001dd8000eec00077600000368#248 : W) (by decide +kernel) (by decide +kernel)).trans p_8_2
    · exact (part_eq 7 2 rows 8 3 (0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W) (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W)
        [(0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W), (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W), (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W), (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W), (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)]
        (0x00000ae00005700002b80001084600088805ff8000ffc0007fe00030847000#248 : W) (by decide +kernel) (by decide +kernel)).trans p_8_3
  · interval_cases j
    · exact (part_eq 7 2 rows 9 0 (0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W) (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W)
        [(0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W), (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W), (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W), (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W), (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)]
        (0xf0f2951ddd90000005477764421000070100001dd800000000077600000000#248 : W) (by decide +kernel) (by decide +kernel)).trans p_9_0
    · exact (part_eq 7 2 rows 9 1 (0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W) (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W)
        [(0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W), (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W), (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W), (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W), (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)]
        (0xfffffffffffa8eeecffffffef7b9b69f7fe9ffffff000eec7fffffcf7b8368#248 : W) (by decide +kernel) (by decide +kernel)).trans p_9_1
    · exact (part_eq 7 2 rows 9 2 (0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W) (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W)
        [(0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W), (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W), (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W), (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W), (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)]
        (0x0f0d6000000a8eeec8000002b5a9b69076c0000000000eec0000000f7b8368#248 : W) (by decide +kernel) (by decide +kernel)).trans p_9_2
    · exact (part_eq 7 2 rows 9 3 (0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W) (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W)
        [(0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W), (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W), (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W), (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W), (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)]
        (0x00000ae22260000002b88898000000080829ffe2270000007ff889c0000000#248 : W) (by decide +kernel) (by decide +kernel)).trans p_9_3
  · interval_cases j
    · exact (part_eq 7 2 rows 10 0 (0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W) (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)
        [(0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W), (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W), (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W), (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W), (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W)]
        (0xff03151ddd9a8eeec8000000842000071000001dd8000eec00000000000000#248 : W) (by decide +kernel) (by decide +kernel)).trans p_10_0
    · exact (part_eq 7 2 rows 10 1 (0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W) (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)
        [(0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W), (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W), (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W), (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W), (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W)]
        (0xfffffffffffffffffd477766f7b9b69ff7f1ffffffffffff8007760f7b8368#248 : W) (by decide +kernel) (by decide +kernel)).trans p_10_1
    · exact (part_eq 7 2 rows 10 2 (0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W) (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)
        [(0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W), (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W), (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W), (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W), (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W)]
        (0x00fce00000000000054777667399b69067c00000000000000007760f7b8368#248 : W) (by decide +kernel) (by decide +kernel)).trans p_10_2
    · exact (part_eq 7 2 rows 10 3 (0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W) (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)
        [(0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W), (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W), (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W), (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W), (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W)]
        (0x00000ae22265711130000000000000088031ffe227fff11380000000000000#248 : W) (by decide +kernel) (by decide +kernel)).trans p_10_3
  · interval_cases j
    · exact (part_eq 7 2 rows 11 0 (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W) (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W)
        [(0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W), (0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W), (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W), (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W), (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)]
        (0x999c1806880c03440601a2032100e4088801806000c0300060180030000c00#248 : W) (by decide +kernel) (by decide +kernel)).trans p_11_0
    · exact (part_eq 7 2 rows 11 1 (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W) (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W)
        [(0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W), (0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W), (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W), (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W), (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)]
        (0xfffc1fe7fe6ff3ff37f9ff9bffc6ff6fffc1f87fe0fc3ff07e1ff83ffc0ff0#248 : W) (by decide +kernel) (by decide +kernel)).trans p_11_1
    · exact (part_eq 7 2 rows 11 2 (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W) (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W)
        [(0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W), (0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W), (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W), (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W), (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)]
        (0x222001a01620d00b1068058806c2032333c01801e00c00f0060078007c0070#248 : W) (by decide +kernel) (by decide +kernel)).trans p_11_2
    · exact (part_eq 7 2 rows 11 3 (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W) (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W)
        [(0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W), (0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W), (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W), (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W), (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)]
        (0x44400641604320b021905810d80418444400601e00300f001807800f800380#248 : W) (by decide +kernel) (by decide +kernel)).trans p_11_3
  · interval_cases j
    · exact (part_eq 7 2 rows 12 0 (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W) (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W)
        [(0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W), (0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W), (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W), (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W), (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)]
        (0xaaa819a0100cd0080668040327c20008aa81980000cc0000660000307c0000#248 : W) (by decide +kernel) (by decide +kernel)).trans p_12_0
    · exact (part_eq 7 2 rows 12 1 (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W) (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W)
        [(0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W), (0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W), (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W), (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W), (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)]
        (0xfffc5fff9f2fffcf97ffe7cbffffe72bffc5ffe1e0fff0f07ff8783ffffc70#248 : W) (by decide +kernel) (by decide +kernel)).trans p_12_1
    · exact (part_eq 7 2 rows 12 2 (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W) (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W)
        [(0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W), (0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W), (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W), (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W), (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)]
        (0x111400068e2003471001a3880000e72311400061e00030f000187800000c70#248 : W) (by decide +kernel) (by decide +kernel)).trans p_12_2
    · exact (part_eq 7 2 rows 12 3 (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W) (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W)
        [(0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W), (0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W), (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W), (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W), (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)]
        (0x4440465901032c8081964040d83d0000440467800033c00019e0000f83f000#248 : W) (by decide +kernel) (by decide +kernel)).trans p_12_3
  · interval_cases j
    · exact (part_eq 7 2 rows 13 0 (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W) (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W)
        [(0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W), (0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W), (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W), (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W), (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)]
        (0xb0b019a69e2000000669a7880200000b09019861e000000066187800000000#248 : W) (by decide +kernel) (by decide +kernel)).trans p_13_0
    · exact (part_eq 7 2 rows 13 1 (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W) (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W)
        [(0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W), (0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W), (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W), (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W), (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)]
        (0xfbfe9ffffffcd34f17ffffff67d2e72fbbe9ffffffcc30f07ffffff07c0c70#248 : W) (by decide +kernel) (by decide +kernel)).trans p_13_1
    · exact (part_eq 7 2 rows 13 2 (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W) (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W)
        [(0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W), (0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W), (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W), (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W), (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)]
        (0x0b0c0000000cd34f1000000325c2e720b2c0000000cc30f0000000307c0c70#248 : W) (by decide +kernel) (by decide +kernel)).trans p_13_2
    · exact (part_eq 7 2 rows 13 3 (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W) (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W)
        [(0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W), (0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W), (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W), (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W), (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)]
        (0x4042865961d0000001965874401000040028679e1f00000019e787c0000000#248 : W) (by decide +kernel) (by decide +kernel)).trans p_13_3
  · interval_cases j
    · exact (part_eq 7 2 rows 14 0 (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W) (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)
        [(0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W), (0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W), (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W), (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W), (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W)]
        (0xbb0019a69e2cd34f100000000400000b90019861e0cc30f000000000000000#248 : W) (by decide +kernel) (by decide +kernel)).trans p_14_0
    · exact (part_eq 7 2 rows 14 1 (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W) (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)
        [(0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W), (0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W), (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W), (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W), (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W)]
        (0xffbf1ffffffffffffe69a78ba7e2e72fbbf1ffffffffffffe61878307c0c70#248 : W) (by decide +kernel) (by decide +kernel)).trans p_14_1
    · exact (part_eq 7 2 rows 14 2 (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W) (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)
        [(0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W), (0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W), (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W), (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W), (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W)]
        (0x00bc0000000000000669a78b23c2e7202bc0000000000000661878307c0c70#248 : W) (by decide +kernel) (by decide +kernel)).trans p_14_2
    · exact (part_eq 7 2 rows 14 3 (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W) (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)
        [(0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W), (0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W), (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W), (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W), (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W)]
        (0x4403065961d32cb0e8000000802000040030679e1f33cf0f80000000000000#248 : W) (by decide +kernel) (by decide +kernel)).trans p_14_3
  · interval_cases j
    · exact (part_eq 7 2 rows 15 0 (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W) (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W)
        [(0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W), (0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W), (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W), (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W), (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)]
        (0xccc81e41000f208007904003f9040008cc01e00000f000007800003f800000#248 : W) (by decide +kernel) (by decide +kernel)).trans p_15_0
    · exact (part_eq 7 2 rows 15 1 (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W) (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W)
        [(0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W), (0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W), (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W), (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W), (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)]
        (0xfffc5ffff94ffffca7fffe53fffffc4cee85fffe00ffff007fff803fffff80#248 : W) (by decide +kernel) (by decide +kernel)).trans p_15_1
    · exact (part_eq 7 2 rows 15 2 (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W) (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W)
        [(0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W), (0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W), (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W), (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W), (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)]
        (0x11140006e84003742001ba100000fc440000007e00003f00001f8000000f80#248 : W) (by decide +kernel) (by decide +kernel)).trans p_15_2
    · exact (part_eq 7 2 rows 15 3 (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W) (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W)
        [(0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W), (0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W), (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W), (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W), (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)]
        (0x222041b81100dc08806e044006fb000022841f80000fc00007e000007ff000#248 : W) (by decide +kernel) (by decide +kernel)).trans p_15_3
  · interval_cases j
    · exact (part_eq 7 2 rows 16 0 (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W) (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W)
        [(0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W), (0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W), (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W), (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W), (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)]
        (0xd0d01e47e84000000791fa104000000c0801e07e00000000781f8000000000#248 : W) (by decide +kernel) (by decide +kernel)).trans p_16_0
    · exact (part_eq 7 2 rows 16 1 (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W) (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W)
        [(0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W), (0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W), (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W), (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W), (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)]
        (0xfdfe9fffffff23f427fffffffb14fc4fcd29fffffff03f007fffffff800f80#248 : W) (by decide +kernel) (by decide +kernel)).trans p_16_1
    · exact (part_eq 7 2 rows 16 2 (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W) (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W)
        [(0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W), (0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W), (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W), (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W), (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)]
        (0x0d0c0000000f23f420000003b904fc40c400000000f03f000000003f800f80#248 : W) (by decide +kernel) (by decide +kernel)).trans p_16_2
    · exact (part_eq 7 2 rows 16 3 (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W) (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W)
        [(0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W), (0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W), (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W), (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W), (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)]
        (0x202281b817b00000006e05ec0210000301281f81ff00000007e07fc0000000#248 : W) (by decide +kernel) (by decide +kernel)).trans p_16_3
  · interval_cases j
    · exact (part_eq 7 2 rows 17 0 (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W) (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)
        [(0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W), (0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W), (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W), (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W), (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W)]
        (0xdd001e47e84f23f4200000008000000c8001e07e00f03f0000000000000000#248 : W) (by decide +kernel) (by decide +kernel)).trans p_17_0
    · exact (part_eq 7 2 rows 17 1 (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W) (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)
        [(0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W), (0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W), (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W), (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W), (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W)]
        (0xffdf1fffffffffffff91fa13fd24fc4fdc31fffffffffffff81f803f800f80#248 : W) (by decide +kernel) (by decide +kernel)).trans p_17_1
    · exact (part_eq 7 2 rows 17 2 (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W) (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)
        [(0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W), (0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W), (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W), (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W), (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W)]
        (0x00dc0000000000000791fa137904fc404c00000000000000781f803f800f80#248 : W) (by decide +kernel) (by decide +kernel)).trans p_17_2
    · exact (part_eq 7 2 rows 17 3 (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W) (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)
        [(0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W), (0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W), (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W), (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W), (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W)]
        (0x220301b817b0dc0bd80000000420000310301f81ff0fc0ff80000000000000#248 : W) (by decide +kernel) (by decide +kernel)).trans p_17_3
  · interval_cases j
    · exact (part_eq 7 2 rows 18 0 (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W) (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W)
        [(0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W), (0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W), (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W), (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W), (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)]
        (0xe0e01ff91100000007fe4440421000080801ff80000000007fe00000000000#248 : W) (by decide +kernel) (by decide +kernel)).trans p_18_0
    · exact (part_eq 7 2 rows 18 1 (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W) (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W)
        [(0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W), (0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W), (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W), (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W), (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)]
        (0xfefadffffffffc8887ffffffffff000fefadffffffffc0007ffffffffff000#248 : W) (by decide +kernel) (by decide +kernel)).trans p_18_1
    · exact (part_eq 7 2 rows 18 2 (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W) (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W)
        [(0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W), (0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W), (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W), (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W), (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)]
        (0x0e084000000ffc8880000003bdef0000e684000000ffc0000000003ffff000#248 : W) (by decide +kernel) (by decide +kernel)).trans p_18_2
    · exact (part_eq 7 2 rows 18 3 (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W) (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W)
        [(0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W), (0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W), (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W), (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W), (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)]
        (0x10128006eef000000001bbbc000000070128007fff000000001fffc0000000#248 : W) (by decide +kernel) (by decide +kernel)).trans p_18_3
  · interval_cases j
    · exact (part_eq 7 2 rows 19 0 (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W) (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)
        [(0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W), (0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W), (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W), (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W), (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W)]
        (0xee001ff9110ffc8880000000842000088001ff8000ffc00000000000000000#248 : W) (by decide +kernel) (by decide +kernel)).trans p_19_0
    · exact (part_eq 7 2 rows 19 1 (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W) (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)
        [(0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W), (0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W), (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W), (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W), (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W)]
        (0xffeb5ffffffffffffffe4443ffff000ffeb5ffffffffffffffe0003ffff000#248 : W) (by decide +kernel) (by decide +kernel)).trans p_19_1
    · exact (part_eq 7 2 rows 19 2 (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W) (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)
        [(0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W), (0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W), (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W), (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W), (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W)]
        (0x00e840000000000007fe44437bdf00006e840000000000007fe0003ffff000#248 : W) (by decide +kernel) (by decide +kernel)).trans p_19_2
    · exact (part_eq 7 2 rows 19 3 (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W) (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)
        [(0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W), (0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W), (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W), (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W), (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W)]
        (0x11030006eef0037778000000000000071030007fff003fff80000000000000#248 : W) (by decide +kernel) (by decide +kernel)).trans p_19_3
  · interval_cases j
    · exact (part_eq 7 2 rows 20 0 (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W) (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)
        [(0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W), (0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W), (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W), (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W), (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W)]
        (0xf0021ffffff00000000000000000000f0021ffffff00000000000000000000#248 : W) (by decide +kernel) (by decide +kernel)).trans p_20_0
    · exact (part_eq 7 2 rows 20 1 (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W) (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)
        [(0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W), (0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W), (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W), (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W), (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W)]
        (0xfff39ffffffffffffffffffcc630000f9939ffffffffffffffffffc0000000#248 : W) (by decide +kernel) (by decide +kernel)).trans p_20_1
    · exact (part_eq 7 2 rows 20 2 (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W) (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)
        [(0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W), (0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W), (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W), (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W), (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W)]
        (0x00f080000000000007fffffc4210000009080000000000007fffffc0000000#248 : W) (by decide +kernel) (by decide +kernel)).trans p_20_2
    · exact (part_eq 7 2 rows 20 3 (0xf0f29ffffff0000007fffffc4210000f0929ffffff0000007fffffc0000000#248 : W) (0xff031ffffffffffff80000008420000f9031ffffffffffff80000000000000#248 : W)
        [(0xffffeaf266f579337abc99bd18cf5bf0000007000703800381c001c0007007#248 : W), (0xfffff51ddd9a8eeecd477766f7b9b69777c0001dd8000eec0007760f7b8368#248 : W), (0xbbbc19a69e2cd34f1669a78b27c2e72bbbc19861e0cc30f0661878307c0c70#248 : W), (0xdddc1e47e84f23f42791fa13f904fc4ccc01e07e00f03f00781f803f800f80#248 : W), (0xeee85ff9110ffc8887fe4443ffff0008ee85ff8000ffc0007fe0003ffff000#248 : W)]
        (0x0f010000000ffffff8000000842000009010000000ffffff80000000000000#248 : W) (by decide +kernel) (by decide +kernel)).trans p_20_3

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem witness_ok : ∀ x : Fin 7 → Bool, Circuit.eval witness (List.ofFn x) = target x := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem sample_ok : ∀ k : Fin 248, target (fun i => (rows.getD i.val 0)[k.val]) = (~~~goal)[k.val] := by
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

theorem checked : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (22695962397391862523711842370509542743 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (22695962397391862523711842370509542743 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t := by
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
      exact False.elim ((by decide +kernel : ¬ ((22695962397391862523711842370509542743 : ℕ).testBit (tableIndex x0) = true →
         (22695962397391862523711842370509542743 : ℕ).testBit (tableIndex x1) = true)) imp)

end PEqualNP.Outside.V_meta_94543__k10

theorem PEqualNP.Outside.V_meta_94543__k10 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (22695962397391862523711842370509542743 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (22695962397391862523711842370509542743 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  PEqualNP.Outside.V_meta_94543__k10.checked
