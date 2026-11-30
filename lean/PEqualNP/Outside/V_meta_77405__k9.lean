import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_77405__k9

-- The signed live-wire search and its soundness follow L-meta-8623, L-meta-8463 and L-meta-1449,
-- Apache-2.0 (generic part copied, word width and input count adapted).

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

-- Bit positions 0 through 974 sample false rows and 975 through 1949 sample true rows.
abbrev W := BitVec 1950
-- Free complementation leaves four binary choices up to output polarity.
def ops (x y : W) : List W := [x &&& y, x ||| y, x &&& ~~~y, y &&& ~~~x]
def sep (x : W) : BitVec 975 := ((x >>> 975) ^^^ x).setWidth 975
def cuts (ws : List W) : BitVec 975 := ws.foldr (fun w v => sep w ||| v) 0
def goal : W := (-1 : BitVec 975) ++ (0 : BitVec 975)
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

def differs (i : Fin 975) (w : W) : Prop :=
  w.getLsbD (975+i.val) ≠ w.getLsbD i.val

theorem ops_differs (i : Fin 975) (a b : W) (z : W) (hz : z ∈ basicOps a b)
    (hd : differs i z) : differs i a ∨ differs i b := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  by_contra! fail
  obtain ⟨ha,hb⟩ := fail
  apply hd
  unfold differs at ha hb
  simp only [not_not] at ha hb
  have hi : 975+i.val < 1950 := by omega
  have hi' : i.val < 1950 := by omega
  rcases hz with rfl | rfl | rfl | rfl <;>
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, hi, hi', decide_true,
      Bool.true_and, ha, hb]

theorem cuts_spec (ws : List W) (i : Fin 975) :
    (cuts ws).getLsbD i.val = true ↔ ∃ w ∈ ws, differs i w := by
  induction ws with
  | nil => simp [cuts]
  | cons a rest ih =>
    change (sep a ||| cuts rest).getLsbD i.val = true ↔ _
    rw [BitVec.getLsbD_or, Bool.or_eq_true, ih]
    have bx (p q : Bool) : Bool.xor p q = true ↔ p ≠ q := by cases p <;> cases q <;> decide
    simp [sep, i.isLt, differs, Nat.add_comm, bx]

set_option maxRecDepth 100000 in
theorem cuts_full {g : W} (hg : g = goal ∨ g = ~~~goal) {k : ℕ} {ws : List W}
    (h : live basicOps g k ws.toFinset) : cuts ws = -1 := by
  have hd : ∀ i, differs i g := by rcases hg with rfl | rfl <;> unfold differs <;> decide +kernel
  apply BitVec.eq_of_getElem_eq
  intro j hj
  have hw := live_separates (differs ⟨j, hj⟩) (hd ⟨j,hj⟩) (ops_differs ⟨j, hj⟩) h
  have hbit := (cuts_spec ws ⟨j, hj⟩).mpr (by simpa using hw)
  change (cuts ws)[j] = (BitVec.allOnes 975)[j]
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
  · change reachable av (BitVec.allOnes 1950 &&& y)
    rw [BitVec.allOnes_and]; exact .inl hy
  rcases hy with rfl|rfl|⟨b,hb,eb⟩
  · rw [show x &&& (0 : W) = 0 from BitVec.and_zero]; exact .inl const
  · change reachable av (x &&& BitVec.allOnes 1950)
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

private def bit (k : Fin 1950) (z : W) : Bool := z[k.val]
private def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private theorem read_bit (w : List W) (i : ℕ) (k : Fin 1950) :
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
theorem action_spec (w : List W) (g : Gate) (hg : legal g) (k : Fin 1950) :
    step (w.map (bit k)) g = (w ++ [action w g]).map (bit k) := by
  obtain ⟨op,args⟩ := g
  obtain ⟨hop,cap⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change args.length ≤ 2 at cap
  rcases args with _|⟨i,_|⟨j,_|⟨u,tail⟩⟩⟩ <;> simp at cap
  all_goals have bit0 : (0 : W)[k.val] = false := by change (0#1950)[k.val] = false; simp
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
    (he : ∀ k, (gs.foldl step (w.map (bit k))).getD out false = bit k goal) :
    ∃ t, (t = goal ∨ t = ~~~goal) ∧ build basicOps t (binaryCost gs) av := by
  induction gs generalizing w av with
  | nil =>
    have hv : w.getD out 0 = goal := by
      apply BitVec.eq_of_getElem_eq
      intro i hi
      simpa only [List.foldl_nil, read_bit, bit] using he ⟨i,hi⟩
    have h := hv ▸ available_read hw out
    rcases h with zero|ones|⟨t,ht,eq|eq⟩
    · exact False.elim ((by decide : goal ≠ 0) zero)
    · exact False.elim ((by decide : goal ≠ ~~~0) ones)
    · exact ⟨t, .inl eq.symm, ht⟩
    · exact ⟨t, .inr (by simpa only [BitVec.not_not] using congrArg (fun w : W => ~~~w) eq.symm), ht⟩
  | cons g gs ih =>
    let z := action w g
    have stepOK := action_spec w g (hg g (by simp))
    have nextEval : ∀ k, (gs.foldl step ((w ++ [z]).map (bit k))).getD out false = bit k goal := by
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

-- Splitting the search into small kernel checks.
theorem bool_glue (c1 c2 c3 c4 d1 d2 n1 n2 n3 n4 : Bool)
    (h1 : c1 = true → n1 = false) (h2 : (d1 && c2) = true → n2 = false)
    (h3 : (d1 && c3) = true → n3 = false) (h4 : (d2 && c4) = true → n4 = false) :
    ((c1 && n1) || (d1 && ((c2 && n2) || (c3 && n3))) || ((d2 && c4) && n4)) = false := by
  revert h1 h2 h3 h4
  cases c1 <;> cases c2 <;> cases c3 <;> cases c4 <;> cases d1 <;> cases d2 <;>
    cases n1 <;> cases n2 <;> cases n3 <;> cases n4 <;> decide

-- The sixteen candidate branches of `dispatch`: four gate results, each keeping none, a, b or both.
def cand (extra : ℕ) (a b : W) (r : List W) : List (Bool × ℕ × List W) :=
  (ops a b).flatMap fun w =>
    [((sep w ||| cuts r == -1), extra, w :: r),
     ((extra != 0) && (sep w ||| cuts r ||| sep a == -1), extra - 1, w :: a :: r),
     ((extra != 0) && (sep w ||| cuts r ||| sep b == -1), extra - 1, w :: b :: r),
     ((extra ≥ 2) && (sep w ||| cuts r ||| sep a ||| sep b == -1), extra - 2, w :: a :: b :: r)]

theorem dispatch_false (extra : ℕ) (next : ℕ → List W → Bool) (a b : W) (r : List W)
    (h : ∀ p ∈ cand extra a b r, p.1 = true → next p.2.1 p.2.2 = false) :
    dispatch extra next a b r = false := by
  simp only [dispatch]
  rw [List.any_eq_false]
  intro w hw
  have hc : ∀ p ∈ [((sep w ||| cuts r == -1), extra, w :: r),
      ((extra != 0) && (sep w ||| cuts r ||| sep a == -1), extra - 1, w :: a :: r),
      ((extra != 0) && (sep w ||| cuts r ||| sep b == -1), extra - 1, w :: b :: r),
      ((extra ≥ 2) && (sep w ||| cuts r ||| sep a ||| sep b == -1), extra - 2, w :: a :: b :: r)],
      p.1 = true → next p.2.1 p.2.2 = false :=
    fun p hp => h p (List.mem_flatMap.mpr ⟨w, hw, hp⟩)
  have h1 := hc ((sep w ||| cuts r == -1), extra, w :: r) (by simp)
  have h2 := hc (((extra != 0) && (sep w ||| cuts r ||| sep a == -1)), extra - 1, w :: a :: r) (by simp)
  have h3 := hc (((extra != 0) && (sep w ||| cuts r ||| sep b == -1)), extra - 1, w :: b :: r) (by simp)
  have h4 := hc (((extra ≥ 2) && (sep w ||| cuts r ||| sep a ||| sep b == -1)), extra - 2,
    w :: a :: b :: r) (by simp)
  dsimp only at h1 h2 h3 h4
  rw [Bool.not_eq_true]
  exact bool_glue _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4

theorem cand_of_idx (extra : ℕ) (next : ℕ → List W → Bool) (a b : W) (r : List W)
    (h : ∀ i : ℕ, i < 16 → ((cand extra a b r).getD i (false, 0, [])).1 = true →
      next ((cand extra a b r).getD i (false, 0, [])).2.1
        ((cand extra a b r).getD i (false, 0, [])).2.2 = false) :
    dispatch extra next a b r = false := by
  apply dispatch_false
  intro p hp
  obtain ⟨i, hi, hpi⟩ := List.getElem_of_mem hp
  have hlen : (cand extra a b r).length = 16 := rfl
  have hh := h i (hlen ▸ hi)
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some, hpi] at hh
  exact hh

-- From gen_hybrid.py (L-meta-8689 here): an `optimized` node is false when each first-pair part is.
theorem optimized_of_parts (K E np : ℕ) (v : List W)
    (hdone : (v == [goal] || v == [~~~goal]) = false)
    (hlen : (pairs v).length = np)
    (hparts : ∀ j : ℕ, j < np → dispatch E (optimized K) ((pairs v).getD j (0, 0, [])).1
        ((pairs v).getD j (0, 0, [])).2.1 ((pairs v).getD j (0, 0, [])).2.2 = false) :
    optimized (K + 1) E v = false := by
  simp only [optimized, hdone, Bool.false_or]
  rw [List.any_eq_false]
  intro p hp
  obtain ⟨j, hj, hpj⟩ := List.getElem_of_mem hp
  have h := hparts j (hlen ▸ hj)
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some, hpj] at h
  obtain ⟨a, b, r⟩ := p
  exact fun hc => Bool.false_ne_true (h.symm.trans hc)

-- The sample rows are all 975 pairs of a true row and a false row of the table.
def inputs : List W := [0x3fffffe000000ffffff8000003fffffe000000ffffffffffffc000001ffffffffffffffffffc000001ffffffffffff8000003ffffffffffff0000007ffffffffffffffffff0000007fffffc000001ffffffffffffffffffc000001ffffffffffffffffffc000001ffffffffffffffffffc000001ffffffffffff8820888410444208222104111082088841044420822210411108208884104442082221041110820888410444208222104111082088841044420822210411108208884104442082221041110820888410444208222104111082088841044420822210411108208884104442082221041110820888410444208222, 0x3ffffffffffff0000000000003ffffffffffff0000007fffffffffffe000000ffffffffffffffffffe000000ffffffffffffc000001ffffffffffff8000003ffffffffffffffffff8000000000001ffffff0000007fffffffffffe000000ffffffffffffffffffe000000ffffffffffffffffffe000000ffffff9049110824888412444209222104911082488841244420922210491108248884124442092221049110824888412444209222104911082488841244420922210491108248884124442092221049110824888412444209222104911082488841244420922210491108248884124442092221049110824888412444, 0x3ffffffffffffffffffffffffc0000000000000000007ffffffffffffffffff0000007ffffffffffffffffff0000000000000000001ffffffffffffffffffc000001ffffffffffffffffffffffffe0000000000007ffffffffffffffffff0000007ffffffffffffffffff0000007ffffffffffffffffff00000022822211411108a088845044422822211411108a088845044422822211411108a088845044422822211411108a088845044422822211411108a088845044422822211411108a088845044422822211411108a088845044422822211411108a088845044422822211411108a088845044422822211411108a0888, 0x3fffffffffffffffffffffffffffffffffffffffffff80000000000000000000000007ffffffffffffffffffffffffffffffffffffe0000000000000000000000001fffffffffffffffffffffffffffffffffffff80000000000000000000000007ffffffffffffffffffffffff8000000000000000000000000430c3c21861e10c30f0861878430c3c21861e10c30f0861878430c3c21861e10c30f0861878430c3c21861e10c30f0861878430c3c21861e10c30f0861878430c3c21861e10c30f0861878430c3c21861e10c30f0861878430c3c21861e10c30f0861878430c3c21861e10c30f0861878430c3c21861e10c30f0, 0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff800000000000000000000000000000000000000000000000000000000000001ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff800000000000000000000000000000000000000000000000007c0fc03e07e01f03f00f81f807c0fc03e07e01f03f00f81f807c0fc03e07e01f03f00f81f807c0fc03e07e01f03f00f81f807c0fc03e07e01f03f00f81f807c0fc03e07e01f03f00f81f807c0fc03e07e01f03f00f81f807c0fc03e07e01f03f00f81f807c0fc03e07e01f03f00f81f807c0fc03e07e01f03f00, 0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ff0003ff8001ffc000ffe0007ff0003ff8001ffc000ffe0007ff0003ff8001ffc000ffe0007ff0003ff8001ffc000ffe0007ff0003ff8001ffc000ffe0007ff0003ff8001ffc000ffe0007ff0003ff8001ffc000ffe0007ff0003ff8001ffc000ffe0007ff0003ff8001ffc000ffe0007ff0003ff8001ffc000]

def targetFun (x : Fin 6 → Bool) : Bool :=
  (18368193764639959272 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

theorem inputs_distinct : inputs.Nodup := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem sample_rows : ∀ j : Fin 1950,
    targetFun (fun k => (inputs.getD k.val 0)[j.val]) = goal[j.val] := by
  decide +kernel

theorem bound_from_impossible (n : ℕ)
    (impossible : ∀ t, t = goal ∨ t = ~~~goal → build basicOps t n inputs.toFinset → False)
    (gs : List Gate) (o : ℕ) (hg : ∀ g ∈ gs, legal g)
    (he : ∀ x : Fin 6 → Bool, Circuit.eval ⟨gs,o⟩ (List.ofFn x) = targetFun x) :
    n < binaryCost gs := by
  by_contra! low
  have init : ∀ u ∈ inputs, holds inputs.toFinset u := by
    intro u hu
    exact .inr (.inr ⟨u, List.mem_toFinset.mpr hu, .inl rfl⟩)
  have evaluate (k : Fin 1950) :
      (gs.foldl step (inputs.map (bit k))).getD o false = bit k goal := by
    let x (j : Fin 6) : Bool := bit k (inputs.getD j.val 0)
    have width : inputs.length = 6 := rfl
    have same : List.ofFn x = inputs.map (bit k) := by
      apply List.ext_getElem
      · simp [width]
      · intro j hj hsmall
        have hlt : j < inputs.length := by simpa using hsmall
        simp only [List.getElem_ofFn, List.getElem_map, x, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hlt, Option.getD_some]
    change Circuit.eval ⟨gs,o⟩ (inputs.map (bit k)) = bit k goal
    rw [← same, he]
    exact sample_rows k
  obtain ⟨t,ht,run⟩ := compile gs o hg inputs inputs.toFinset init evaluate
  have lift {a b : ℕ} (h : a ≤ b) (hr : build basicOps t a inputs.toFinset) :
      build basicOps t b inputs.toFinset := by
    induction h with
    | refl => exact hr
    | step _ ih => exact Or.inl ih
  exact impossible t ht (lift low run)

-- The search is split by the first pair of live wires: one kernel check per pair.
def part_0_c3 : Bool × ℕ × List W :=
  (cand 3 ((pairs inputs).getD 0 (0, 0, [])).1 ((pairs inputs).getD 0 (0, 0, [])).2.1 ((pairs inputs).getD 0 (0, 0, [])).2.2).getD 3 (false, 0, [])

def part_0_o3_n0 : W × W × List W := (pairs part_0_c3.2.2).getD 0 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_0_o3_d0 : dispatch part_0_c3.2.1 (optimized 6) (part_0_o3_n0).1 (part_0_o3_n0).2.1 (part_0_o3_n0).2.2 = false := by
  decide +kernel

def part_0_o3_n1 : W × W × List W := (pairs part_0_c3.2.2).getD 1 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_0_o3_d1 : dispatch part_0_c3.2.1 (optimized 6) (part_0_o3_n1).1 (part_0_o3_n1).2.1 (part_0_o3_n1).2.2 = false := by
  decide +kernel

def part_0_o3_n2 : W × W × List W := (pairs part_0_c3.2.2).getD 2 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_0_o3_d2 : dispatch part_0_c3.2.1 (optimized 6) (part_0_o3_n2).1 (part_0_o3_n2).2.1 (part_0_o3_n2).2.2 = false := by
  decide +kernel

def part_0_o3_n3 : W × W × List W := (pairs part_0_c3.2.2).getD 3 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_0_o3_d3 : dispatch part_0_c3.2.1 (optimized 6) (part_0_o3_n3).1 (part_0_o3_n3).2.1 (part_0_o3_n3).2.2 = false := by
  decide +kernel

def part_0_o3_n4 : W × W × List W := (pairs part_0_c3.2.2).getD 4 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_0_o3_d4 : dispatch part_0_c3.2.1 (optimized 6) (part_0_o3_n4).1 (part_0_o3_n4).2.1 (part_0_o3_n4).2.2 = false := by
  decide +kernel

def part_0_o3_n5 : W × W × List W := (pairs part_0_c3.2.2).getD 5 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_0_o3_d5 : dispatch part_0_c3.2.1 (optimized 6) (part_0_o3_n5).1 (part_0_o3_n5).2.1 (part_0_o3_n5).2.2 = false := by
  decide +kernel

def part_0_o3_n6 : W × W × List W := (pairs part_0_c3.2.2).getD 6 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_0_o3_d6 : dispatch part_0_c3.2.1 (optimized 6) (part_0_o3_n6).1 (part_0_o3_n6).2.1 (part_0_o3_n6).2.2 = false := by
  decide +kernel

def part_0_o3_n7 : W × W × List W := (pairs part_0_c3.2.2).getD 7 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_0_o3_d7 : dispatch part_0_c3.2.1 (optimized 6) (part_0_o3_n7).1 (part_0_o3_n7).2.1 (part_0_o3_n7).2.2 = false := by
  decide +kernel

def part_0_o3_n8 : W × W × List W := (pairs part_0_c3.2.2).getD 8 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_0_o3_d8 : dispatch part_0_c3.2.1 (optimized 6) (part_0_o3_n8).1 (part_0_o3_n8).2.1 (part_0_o3_n8).2.2 = false := by
  decide +kernel

def part_0_o3_n9 : W × W × List W := (pairs part_0_c3.2.2).getD 9 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_0_o3_d9 : dispatch part_0_c3.2.1 (optimized 6) (part_0_o3_n9).1 (part_0_o3_n9).2.1 (part_0_o3_n9).2.2 = false := by
  decide +kernel

def part_0_o3_n10 : W × W × List W := (pairs part_0_c3.2.2).getD 10 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_0_o3_d10 : dispatch part_0_c3.2.1 (optimized 6) (part_0_o3_n10).1 (part_0_o3_n10).2.1 (part_0_o3_n10).2.2 = false := by
  decide +kernel

def part_0_o3_n11 : W × W × List W := (pairs part_0_c3.2.2).getD 11 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_0_o3_d11 : dispatch part_0_c3.2.1 (optimized 6) (part_0_o3_n11).1 (part_0_o3_n11).2.1 (part_0_o3_n11).2.2 = false := by
  decide +kernel

def part_0_o3_n12 : W × W × List W := (pairs part_0_c3.2.2).getD 12 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_0_o3_d12 : dispatch part_0_c3.2.1 (optimized 6) (part_0_o3_n12).1 (part_0_o3_n12).2.1 (part_0_o3_n12).2.2 = false := by
  decide +kernel

def part_0_o3_n13 : W × W × List W := (pairs part_0_c3.2.2).getD 13 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_0_o3_d13 : dispatch part_0_c3.2.1 (optimized 6) (part_0_o3_n13).1 (part_0_o3_n13).2.1 (part_0_o3_n13).2.2 = false := by
  decide +kernel

def part_0_o3_n14 : W × W × List W := (pairs part_0_c3.2.2).getD 14 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_0_o3_d14 : dispatch part_0_c3.2.1 (optimized 6) (part_0_o3_n14).1 (part_0_o3_n14).2.1 (part_0_o3_n14).2.2 = false := by
  decide +kernel

def part_0_o3_n15 : W × W × List W := (pairs part_0_c3.2.2).getD 15 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_0_o3_d15 : dispatch part_0_c3.2.1 (optimized 6) (part_0_o3_n15).1 (part_0_o3_n15).2.1 (part_0_o3_n15).2.2 = false := by
  decide +kernel

def part_0_o3_n16 : W × W × List W := (pairs part_0_c3.2.2).getD 16 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_0_o3_d16 : dispatch part_0_c3.2.1 (optimized 6) (part_0_o3_n16).1 (part_0_o3_n16).2.1 (part_0_o3_n16).2.2 = false := by
  decide +kernel

def part_0_o3_n17 : W × W × List W := (pairs part_0_c3.2.2).getD 17 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_0_o3_d17 : dispatch part_0_c3.2.1 (optimized 6) (part_0_o3_n17).1 (part_0_o3_n17).2.1 (part_0_o3_n17).2.2 = false := by
  decide +kernel

def part_0_o3_n18 : W × W × List W := (pairs part_0_c3.2.2).getD 18 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_0_o3_d18 : dispatch part_0_c3.2.1 (optimized 6) (part_0_o3_n18).1 (part_0_o3_n18).2.1 (part_0_o3_n18).2.2 = false := by
  decide +kernel

def part_0_o3_n19 : W × W × List W := (pairs part_0_c3.2.2).getD 19 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_0_o3_d19 : dispatch part_0_c3.2.1 (optimized 6) (part_0_o3_n19).1 (part_0_o3_n19).2.1 (part_0_o3_n19).2.2 = false := by
  decide +kernel

def part_0_o3_n20 : W × W × List W := (pairs part_0_c3.2.2).getD 20 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_0_o3_d20 : dispatch part_0_c3.2.1 (optimized 6) (part_0_o3_n20).1 (part_0_o3_n20).2.1 (part_0_o3_n20).2.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem part_0_o3 : optimized 7 part_0_c3.2.1 part_0_c3.2.2 = false :=
  optimized_of_parts 6 part_0_c3.2.1 21 part_0_c3.2.2 (by decide +kernel) (by decide +kernel) (fun j hj => match j, hj with
    | 0, _ => part_0_o3_d0
    | 1, _ => part_0_o3_d1
    | 2, _ => part_0_o3_d2
    | 3, _ => part_0_o3_d3
    | 4, _ => part_0_o3_d4
    | 5, _ => part_0_o3_d5
    | 6, _ => part_0_o3_d6
    | 7, _ => part_0_o3_d7
    | 8, _ => part_0_o3_d8
    | 9, _ => part_0_o3_d9
    | 10, _ => part_0_o3_d10
    | 11, _ => part_0_o3_d11
    | 12, _ => part_0_o3_d12
    | 13, _ => part_0_o3_d13
    | 14, _ => part_0_o3_d14
    | 15, _ => part_0_o3_d15
    | 16, _ => part_0_o3_d16
    | 17, _ => part_0_o3_d17
    | 18, _ => part_0_o3_d18
    | 19, _ => part_0_o3_d19
    | 20, _ => part_0_o3_d20
    | j + 21, h => absurd h (by omega))

def part_0_c7 : Bool × ℕ × List W :=
  (cand 3 ((pairs inputs).getD 0 (0, 0, [])).1 ((pairs inputs).getD 0 (0, 0, [])).2.1 ((pairs inputs).getD 0 (0, 0, [])).2.2).getD 7 (false, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_0_o7 : optimized 7 part_0_c7.2.1 part_0_c7.2.2 = false := by
  decide +kernel

def part_0_c11 : Bool × ℕ × List W :=
  (cand 3 ((pairs inputs).getD 0 (0, 0, [])).1 ((pairs inputs).getD 0 (0, 0, [])).2.1 ((pairs inputs).getD 0 (0, 0, [])).2.2).getD 11 (false, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_0_o11 : optimized 7 part_0_c11.2.1 part_0_c11.2.2 = false := by
  decide +kernel

def part_0_c15 : Bool × ℕ × List W :=
  (cand 3 ((pairs inputs).getD 0 (0, 0, [])).1 ((pairs inputs).getD 0 (0, 0, [])).2.1 ((pairs inputs).getD 0 (0, 0, [])).2.2).getD 15 (false, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_0_o15 : optimized 7 part_0_c15.2.1 part_0_c15.2.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem part_0 : dispatch 3 (optimized 7) ((pairs inputs).getD 0 (0, 0, [])).1 ((pairs inputs).getD 0 (0, 0, [])).2.1 ((pairs inputs).getD 0 (0, 0, [])).2.2 = false :=
  cand_of_idx 3 (optimized 7) ((pairs inputs).getD 0 (0, 0, [])).1 ((pairs inputs).getD 0 (0, 0, [])).2.1 ((pairs inputs).getD 0 (0, 0, [])).2.2 (fun i hi => match i, hi with
    | 0, _ => fun hc => absurd hc (by decide +kernel)
    | 1, _ => fun hc => absurd hc (by decide +kernel)
    | 2, _ => fun hc => absurd hc (by decide +kernel)
    | 3, _ => fun _ => part_0_o3
    | 4, _ => fun hc => absurd hc (by decide +kernel)
    | 5, _ => fun hc => absurd hc (by decide +kernel)
    | 6, _ => fun hc => absurd hc (by decide +kernel)
    | 7, _ => fun _ => part_0_o7
    | 8, _ => fun hc => absurd hc (by decide +kernel)
    | 9, _ => fun hc => absurd hc (by decide +kernel)
    | 10, _ => fun hc => absurd hc (by decide +kernel)
    | 11, _ => fun _ => part_0_o11
    | 12, _ => fun hc => absurd hc (by decide +kernel)
    | 13, _ => fun hc => absurd hc (by decide +kernel)
    | 14, _ => fun hc => absurd hc (by decide +kernel)
    | 15, _ => fun _ => part_0_o15
    | i + 16, h => absurd h (by omega))

def part_1_c3 : Bool × ℕ × List W :=
  (cand 3 ((pairs inputs).getD 1 (0, 0, [])).1 ((pairs inputs).getD 1 (0, 0, [])).2.1 ((pairs inputs).getD 1 (0, 0, [])).2.2).getD 3 (false, 0, [])

def part_1_o3_n0 : W × W × List W := (pairs part_1_c3.2.2).getD 0 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_1_o3_d0 : dispatch part_1_c3.2.1 (optimized 6) (part_1_o3_n0).1 (part_1_o3_n0).2.1 (part_1_o3_n0).2.2 = false := by
  decide +kernel

def part_1_o3_n1 : W × W × List W := (pairs part_1_c3.2.2).getD 1 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_1_o3_d1 : dispatch part_1_c3.2.1 (optimized 6) (part_1_o3_n1).1 (part_1_o3_n1).2.1 (part_1_o3_n1).2.2 = false := by
  decide +kernel

def part_1_o3_n2 : W × W × List W := (pairs part_1_c3.2.2).getD 2 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_1_o3_d2 : dispatch part_1_c3.2.1 (optimized 6) (part_1_o3_n2).1 (part_1_o3_n2).2.1 (part_1_o3_n2).2.2 = false := by
  decide +kernel

def part_1_o3_n3 : W × W × List W := (pairs part_1_c3.2.2).getD 3 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_1_o3_d3 : dispatch part_1_c3.2.1 (optimized 6) (part_1_o3_n3).1 (part_1_o3_n3).2.1 (part_1_o3_n3).2.2 = false := by
  decide +kernel

def part_1_o3_n4 : W × W × List W := (pairs part_1_c3.2.2).getD 4 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_1_o3_d4 : dispatch part_1_c3.2.1 (optimized 6) (part_1_o3_n4).1 (part_1_o3_n4).2.1 (part_1_o3_n4).2.2 = false := by
  decide +kernel

def part_1_o3_n5 : W × W × List W := (pairs part_1_c3.2.2).getD 5 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_1_o3_d5 : dispatch part_1_c3.2.1 (optimized 6) (part_1_o3_n5).1 (part_1_o3_n5).2.1 (part_1_o3_n5).2.2 = false := by
  decide +kernel

def part_1_o3_n6 : W × W × List W := (pairs part_1_c3.2.2).getD 6 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_1_o3_d6 : dispatch part_1_c3.2.1 (optimized 6) (part_1_o3_n6).1 (part_1_o3_n6).2.1 (part_1_o3_n6).2.2 = false := by
  decide +kernel

def part_1_o3_n7 : W × W × List W := (pairs part_1_c3.2.2).getD 7 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_1_o3_d7 : dispatch part_1_c3.2.1 (optimized 6) (part_1_o3_n7).1 (part_1_o3_n7).2.1 (part_1_o3_n7).2.2 = false := by
  decide +kernel

def part_1_o3_n8 : W × W × List W := (pairs part_1_c3.2.2).getD 8 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_1_o3_d8 : dispatch part_1_c3.2.1 (optimized 6) (part_1_o3_n8).1 (part_1_o3_n8).2.1 (part_1_o3_n8).2.2 = false := by
  decide +kernel

def part_1_o3_n9 : W × W × List W := (pairs part_1_c3.2.2).getD 9 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_1_o3_d9 : dispatch part_1_c3.2.1 (optimized 6) (part_1_o3_n9).1 (part_1_o3_n9).2.1 (part_1_o3_n9).2.2 = false := by
  decide +kernel

def part_1_o3_n10 : W × W × List W := (pairs part_1_c3.2.2).getD 10 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_1_o3_d10 : dispatch part_1_c3.2.1 (optimized 6) (part_1_o3_n10).1 (part_1_o3_n10).2.1 (part_1_o3_n10).2.2 = false := by
  decide +kernel

def part_1_o3_n11 : W × W × List W := (pairs part_1_c3.2.2).getD 11 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_1_o3_d11 : dispatch part_1_c3.2.1 (optimized 6) (part_1_o3_n11).1 (part_1_o3_n11).2.1 (part_1_o3_n11).2.2 = false := by
  decide +kernel

def part_1_o3_n12 : W × W × List W := (pairs part_1_c3.2.2).getD 12 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_1_o3_d12 : dispatch part_1_c3.2.1 (optimized 6) (part_1_o3_n12).1 (part_1_o3_n12).2.1 (part_1_o3_n12).2.2 = false := by
  decide +kernel

def part_1_o3_n13 : W × W × List W := (pairs part_1_c3.2.2).getD 13 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_1_o3_d13 : dispatch part_1_c3.2.1 (optimized 6) (part_1_o3_n13).1 (part_1_o3_n13).2.1 (part_1_o3_n13).2.2 = false := by
  decide +kernel

def part_1_o3_n14 : W × W × List W := (pairs part_1_c3.2.2).getD 14 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_1_o3_d14 : dispatch part_1_c3.2.1 (optimized 6) (part_1_o3_n14).1 (part_1_o3_n14).2.1 (part_1_o3_n14).2.2 = false := by
  decide +kernel

def part_1_o3_n15 : W × W × List W := (pairs part_1_c3.2.2).getD 15 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_1_o3_d15 : dispatch part_1_c3.2.1 (optimized 6) (part_1_o3_n15).1 (part_1_o3_n15).2.1 (part_1_o3_n15).2.2 = false := by
  decide +kernel

def part_1_o3_n16 : W × W × List W := (pairs part_1_c3.2.2).getD 16 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_1_o3_d16 : dispatch part_1_c3.2.1 (optimized 6) (part_1_o3_n16).1 (part_1_o3_n16).2.1 (part_1_o3_n16).2.2 = false := by
  decide +kernel

def part_1_o3_n17 : W × W × List W := (pairs part_1_c3.2.2).getD 17 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_1_o3_d17 : dispatch part_1_c3.2.1 (optimized 6) (part_1_o3_n17).1 (part_1_o3_n17).2.1 (part_1_o3_n17).2.2 = false := by
  decide +kernel

def part_1_o3_n18 : W × W × List W := (pairs part_1_c3.2.2).getD 18 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_1_o3_d18 : dispatch part_1_c3.2.1 (optimized 6) (part_1_o3_n18).1 (part_1_o3_n18).2.1 (part_1_o3_n18).2.2 = false := by
  decide +kernel

def part_1_o3_n19 : W × W × List W := (pairs part_1_c3.2.2).getD 19 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_1_o3_d19 : dispatch part_1_c3.2.1 (optimized 6) (part_1_o3_n19).1 (part_1_o3_n19).2.1 (part_1_o3_n19).2.2 = false := by
  decide +kernel

def part_1_o3_n20 : W × W × List W := (pairs part_1_c3.2.2).getD 20 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_1_o3_d20 : dispatch part_1_c3.2.1 (optimized 6) (part_1_o3_n20).1 (part_1_o3_n20).2.1 (part_1_o3_n20).2.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem part_1_o3 : optimized 7 part_1_c3.2.1 part_1_c3.2.2 = false :=
  optimized_of_parts 6 part_1_c3.2.1 21 part_1_c3.2.2 (by decide +kernel) (by decide +kernel) (fun j hj => match j, hj with
    | 0, _ => part_1_o3_d0
    | 1, _ => part_1_o3_d1
    | 2, _ => part_1_o3_d2
    | 3, _ => part_1_o3_d3
    | 4, _ => part_1_o3_d4
    | 5, _ => part_1_o3_d5
    | 6, _ => part_1_o3_d6
    | 7, _ => part_1_o3_d7
    | 8, _ => part_1_o3_d8
    | 9, _ => part_1_o3_d9
    | 10, _ => part_1_o3_d10
    | 11, _ => part_1_o3_d11
    | 12, _ => part_1_o3_d12
    | 13, _ => part_1_o3_d13
    | 14, _ => part_1_o3_d14
    | 15, _ => part_1_o3_d15
    | 16, _ => part_1_o3_d16
    | 17, _ => part_1_o3_d17
    | 18, _ => part_1_o3_d18
    | 19, _ => part_1_o3_d19
    | 20, _ => part_1_o3_d20
    | j + 21, h => absurd h (by omega))

def part_1_c7 : Bool × ℕ × List W :=
  (cand 3 ((pairs inputs).getD 1 (0, 0, [])).1 ((pairs inputs).getD 1 (0, 0, [])).2.1 ((pairs inputs).getD 1 (0, 0, [])).2.2).getD 7 (false, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_1_o7 : optimized 7 part_1_c7.2.1 part_1_c7.2.2 = false := by
  decide +kernel

def part_1_c11 : Bool × ℕ × List W :=
  (cand 3 ((pairs inputs).getD 1 (0, 0, [])).1 ((pairs inputs).getD 1 (0, 0, [])).2.1 ((pairs inputs).getD 1 (0, 0, [])).2.2).getD 11 (false, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_1_o11 : optimized 7 part_1_c11.2.1 part_1_c11.2.2 = false := by
  decide +kernel

def part_1_c15 : Bool × ℕ × List W :=
  (cand 3 ((pairs inputs).getD 1 (0, 0, [])).1 ((pairs inputs).getD 1 (0, 0, [])).2.1 ((pairs inputs).getD 1 (0, 0, [])).2.2).getD 15 (false, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_1_o15 : optimized 7 part_1_c15.2.1 part_1_c15.2.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem part_1 : dispatch 3 (optimized 7) ((pairs inputs).getD 1 (0, 0, [])).1 ((pairs inputs).getD 1 (0, 0, [])).2.1 ((pairs inputs).getD 1 (0, 0, [])).2.2 = false :=
  cand_of_idx 3 (optimized 7) ((pairs inputs).getD 1 (0, 0, [])).1 ((pairs inputs).getD 1 (0, 0, [])).2.1 ((pairs inputs).getD 1 (0, 0, [])).2.2 (fun i hi => match i, hi with
    | 0, _ => fun hc => absurd hc (by decide +kernel)
    | 1, _ => fun hc => absurd hc (by decide +kernel)
    | 2, _ => fun hc => absurd hc (by decide +kernel)
    | 3, _ => fun _ => part_1_o3
    | 4, _ => fun hc => absurd hc (by decide +kernel)
    | 5, _ => fun hc => absurd hc (by decide +kernel)
    | 6, _ => fun hc => absurd hc (by decide +kernel)
    | 7, _ => fun _ => part_1_o7
    | 8, _ => fun hc => absurd hc (by decide +kernel)
    | 9, _ => fun hc => absurd hc (by decide +kernel)
    | 10, _ => fun hc => absurd hc (by decide +kernel)
    | 11, _ => fun _ => part_1_o11
    | 12, _ => fun hc => absurd hc (by decide +kernel)
    | 13, _ => fun hc => absurd hc (by decide +kernel)
    | 14, _ => fun hc => absurd hc (by decide +kernel)
    | 15, _ => fun _ => part_1_o15
    | i + 16, h => absurd h (by omega))

def part_2_c3 : Bool × ℕ × List W :=
  (cand 3 ((pairs inputs).getD 2 (0, 0, [])).1 ((pairs inputs).getD 2 (0, 0, [])).2.1 ((pairs inputs).getD 2 (0, 0, [])).2.2).getD 3 (false, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_2_o3 : optimized 7 part_2_c3.2.1 part_2_c3.2.2 = false := by
  decide +kernel

def part_2_c7 : Bool × ℕ × List W :=
  (cand 3 ((pairs inputs).getD 2 (0, 0, [])).1 ((pairs inputs).getD 2 (0, 0, [])).2.1 ((pairs inputs).getD 2 (0, 0, [])).2.2).getD 7 (false, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_2_o7 : optimized 7 part_2_c7.2.1 part_2_c7.2.2 = false := by
  decide +kernel

def part_2_c11 : Bool × ℕ × List W :=
  (cand 3 ((pairs inputs).getD 2 (0, 0, [])).1 ((pairs inputs).getD 2 (0, 0, [])).2.1 ((pairs inputs).getD 2 (0, 0, [])).2.2).getD 11 (false, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_2_o11 : optimized 7 part_2_c11.2.1 part_2_c11.2.2 = false := by
  decide +kernel

def part_2_c15 : Bool × ℕ × List W :=
  (cand 3 ((pairs inputs).getD 2 (0, 0, [])).1 ((pairs inputs).getD 2 (0, 0, [])).2.1 ((pairs inputs).getD 2 (0, 0, [])).2.2).getD 15 (false, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_2_o15 : optimized 7 part_2_c15.2.1 part_2_c15.2.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem part_2 : dispatch 3 (optimized 7) ((pairs inputs).getD 2 (0, 0, [])).1 ((pairs inputs).getD 2 (0, 0, [])).2.1 ((pairs inputs).getD 2 (0, 0, [])).2.2 = false :=
  cand_of_idx 3 (optimized 7) ((pairs inputs).getD 2 (0, 0, [])).1 ((pairs inputs).getD 2 (0, 0, [])).2.1 ((pairs inputs).getD 2 (0, 0, [])).2.2 (fun i hi => match i, hi with
    | 0, _ => fun hc => absurd hc (by decide +kernel)
    | 1, _ => fun hc => absurd hc (by decide +kernel)
    | 2, _ => fun hc => absurd hc (by decide +kernel)
    | 3, _ => fun _ => part_2_o3
    | 4, _ => fun hc => absurd hc (by decide +kernel)
    | 5, _ => fun hc => absurd hc (by decide +kernel)
    | 6, _ => fun hc => absurd hc (by decide +kernel)
    | 7, _ => fun _ => part_2_o7
    | 8, _ => fun hc => absurd hc (by decide +kernel)
    | 9, _ => fun hc => absurd hc (by decide +kernel)
    | 10, _ => fun hc => absurd hc (by decide +kernel)
    | 11, _ => fun _ => part_2_o11
    | 12, _ => fun hc => absurd hc (by decide +kernel)
    | 13, _ => fun hc => absurd hc (by decide +kernel)
    | 14, _ => fun hc => absurd hc (by decide +kernel)
    | 15, _ => fun _ => part_2_o15
    | i + 16, h => absurd h (by omega))

def part_3_c3 : Bool × ℕ × List W :=
  (cand 3 ((pairs inputs).getD 3 (0, 0, [])).1 ((pairs inputs).getD 3 (0, 0, [])).2.1 ((pairs inputs).getD 3 (0, 0, [])).2.2).getD 3 (false, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_3_o3 : optimized 7 part_3_c3.2.1 part_3_c3.2.2 = false := by
  decide +kernel

def part_3_c7 : Bool × ℕ × List W :=
  (cand 3 ((pairs inputs).getD 3 (0, 0, [])).1 ((pairs inputs).getD 3 (0, 0, [])).2.1 ((pairs inputs).getD 3 (0, 0, [])).2.2).getD 7 (false, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_3_o7 : optimized 7 part_3_c7.2.1 part_3_c7.2.2 = false := by
  decide +kernel

def part_3_c11 : Bool × ℕ × List W :=
  (cand 3 ((pairs inputs).getD 3 (0, 0, [])).1 ((pairs inputs).getD 3 (0, 0, [])).2.1 ((pairs inputs).getD 3 (0, 0, [])).2.2).getD 11 (false, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_3_o11 : optimized 7 part_3_c11.2.1 part_3_c11.2.2 = false := by
  decide +kernel

def part_3_c15 : Bool × ℕ × List W :=
  (cand 3 ((pairs inputs).getD 3 (0, 0, [])).1 ((pairs inputs).getD 3 (0, 0, [])).2.1 ((pairs inputs).getD 3 (0, 0, [])).2.2).getD 15 (false, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_3_o15 : optimized 7 part_3_c15.2.1 part_3_c15.2.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem part_3 : dispatch 3 (optimized 7) ((pairs inputs).getD 3 (0, 0, [])).1 ((pairs inputs).getD 3 (0, 0, [])).2.1 ((pairs inputs).getD 3 (0, 0, [])).2.2 = false :=
  cand_of_idx 3 (optimized 7) ((pairs inputs).getD 3 (0, 0, [])).1 ((pairs inputs).getD 3 (0, 0, [])).2.1 ((pairs inputs).getD 3 (0, 0, [])).2.2 (fun i hi => match i, hi with
    | 0, _ => fun hc => absurd hc (by decide +kernel)
    | 1, _ => fun hc => absurd hc (by decide +kernel)
    | 2, _ => fun hc => absurd hc (by decide +kernel)
    | 3, _ => fun _ => part_3_o3
    | 4, _ => fun hc => absurd hc (by decide +kernel)
    | 5, _ => fun hc => absurd hc (by decide +kernel)
    | 6, _ => fun hc => absurd hc (by decide +kernel)
    | 7, _ => fun _ => part_3_o7
    | 8, _ => fun hc => absurd hc (by decide +kernel)
    | 9, _ => fun hc => absurd hc (by decide +kernel)
    | 10, _ => fun hc => absurd hc (by decide +kernel)
    | 11, _ => fun _ => part_3_o11
    | 12, _ => fun hc => absurd hc (by decide +kernel)
    | 13, _ => fun hc => absurd hc (by decide +kernel)
    | 14, _ => fun hc => absurd hc (by decide +kernel)
    | 15, _ => fun _ => part_3_o15
    | i + 16, h => absurd h (by omega))

def part_4_c3 : Bool × ℕ × List W :=
  (cand 3 ((pairs inputs).getD 4 (0, 0, [])).1 ((pairs inputs).getD 4 (0, 0, [])).2.1 ((pairs inputs).getD 4 (0, 0, [])).2.2).getD 3 (false, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_4_o3 : optimized 7 part_4_c3.2.1 part_4_c3.2.2 = false := by
  decide +kernel

def part_4_c7 : Bool × ℕ × List W :=
  (cand 3 ((pairs inputs).getD 4 (0, 0, [])).1 ((pairs inputs).getD 4 (0, 0, [])).2.1 ((pairs inputs).getD 4 (0, 0, [])).2.2).getD 7 (false, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_4_o7 : optimized 7 part_4_c7.2.1 part_4_c7.2.2 = false := by
  decide +kernel

def part_4_c11 : Bool × ℕ × List W :=
  (cand 3 ((pairs inputs).getD 4 (0, 0, [])).1 ((pairs inputs).getD 4 (0, 0, [])).2.1 ((pairs inputs).getD 4 (0, 0, [])).2.2).getD 11 (false, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_4_o11 : optimized 7 part_4_c11.2.1 part_4_c11.2.2 = false := by
  decide +kernel

def part_4_c15 : Bool × ℕ × List W :=
  (cand 3 ((pairs inputs).getD 4 (0, 0, [])).1 ((pairs inputs).getD 4 (0, 0, [])).2.1 ((pairs inputs).getD 4 (0, 0, [])).2.2).getD 15 (false, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_4_o15 : optimized 7 part_4_c15.2.1 part_4_c15.2.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem part_4 : dispatch 3 (optimized 7) ((pairs inputs).getD 4 (0, 0, [])).1 ((pairs inputs).getD 4 (0, 0, [])).2.1 ((pairs inputs).getD 4 (0, 0, [])).2.2 = false :=
  cand_of_idx 3 (optimized 7) ((pairs inputs).getD 4 (0, 0, [])).1 ((pairs inputs).getD 4 (0, 0, [])).2.1 ((pairs inputs).getD 4 (0, 0, [])).2.2 (fun i hi => match i, hi with
    | 0, _ => fun hc => absurd hc (by decide +kernel)
    | 1, _ => fun hc => absurd hc (by decide +kernel)
    | 2, _ => fun hc => absurd hc (by decide +kernel)
    | 3, _ => fun _ => part_4_o3
    | 4, _ => fun hc => absurd hc (by decide +kernel)
    | 5, _ => fun hc => absurd hc (by decide +kernel)
    | 6, _ => fun hc => absurd hc (by decide +kernel)
    | 7, _ => fun _ => part_4_o7
    | 8, _ => fun hc => absurd hc (by decide +kernel)
    | 9, _ => fun hc => absurd hc (by decide +kernel)
    | 10, _ => fun hc => absurd hc (by decide +kernel)
    | 11, _ => fun _ => part_4_o11
    | 12, _ => fun hc => absurd hc (by decide +kernel)
    | 13, _ => fun hc => absurd hc (by decide +kernel)
    | 14, _ => fun hc => absurd hc (by decide +kernel)
    | 15, _ => fun _ => part_4_o15
    | i + 16, h => absurd h (by omega))

def part_5_c3 : Bool × ℕ × List W :=
  (cand 3 ((pairs inputs).getD 5 (0, 0, [])).1 ((pairs inputs).getD 5 (0, 0, [])).2.1 ((pairs inputs).getD 5 (0, 0, [])).2.2).getD 3 (false, 0, [])

def part_5_o3_n0 : W × W × List W := (pairs part_5_c3.2.2).getD 0 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_5_o3_d0 : dispatch part_5_c3.2.1 (optimized 6) (part_5_o3_n0).1 (part_5_o3_n0).2.1 (part_5_o3_n0).2.2 = false := by
  decide +kernel

def part_5_o3_n1 : W × W × List W := (pairs part_5_c3.2.2).getD 1 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_5_o3_d1 : dispatch part_5_c3.2.1 (optimized 6) (part_5_o3_n1).1 (part_5_o3_n1).2.1 (part_5_o3_n1).2.2 = false := by
  decide +kernel

def part_5_o3_n2 : W × W × List W := (pairs part_5_c3.2.2).getD 2 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_5_o3_d2 : dispatch part_5_c3.2.1 (optimized 6) (part_5_o3_n2).1 (part_5_o3_n2).2.1 (part_5_o3_n2).2.2 = false := by
  decide +kernel

def part_5_o3_n3 : W × W × List W := (pairs part_5_c3.2.2).getD 3 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_5_o3_d3 : dispatch part_5_c3.2.1 (optimized 6) (part_5_o3_n3).1 (part_5_o3_n3).2.1 (part_5_o3_n3).2.2 = false := by
  decide +kernel

def part_5_o3_n4 : W × W × List W := (pairs part_5_c3.2.2).getD 4 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_5_o3_d4 : dispatch part_5_c3.2.1 (optimized 6) (part_5_o3_n4).1 (part_5_o3_n4).2.1 (part_5_o3_n4).2.2 = false := by
  decide +kernel

def part_5_o3_n5 : W × W × List W := (pairs part_5_c3.2.2).getD 5 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_5_o3_d5 : dispatch part_5_c3.2.1 (optimized 6) (part_5_o3_n5).1 (part_5_o3_n5).2.1 (part_5_o3_n5).2.2 = false := by
  decide +kernel

def part_5_o3_n6 : W × W × List W := (pairs part_5_c3.2.2).getD 6 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_5_o3_d6 : dispatch part_5_c3.2.1 (optimized 6) (part_5_o3_n6).1 (part_5_o3_n6).2.1 (part_5_o3_n6).2.2 = false := by
  decide +kernel

def part_5_o3_n7 : W × W × List W := (pairs part_5_c3.2.2).getD 7 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_5_o3_d7 : dispatch part_5_c3.2.1 (optimized 6) (part_5_o3_n7).1 (part_5_o3_n7).2.1 (part_5_o3_n7).2.2 = false := by
  decide +kernel

def part_5_o3_n8 : W × W × List W := (pairs part_5_c3.2.2).getD 8 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_5_o3_d8 : dispatch part_5_c3.2.1 (optimized 6) (part_5_o3_n8).1 (part_5_o3_n8).2.1 (part_5_o3_n8).2.2 = false := by
  decide +kernel

def part_5_o3_n9 : W × W × List W := (pairs part_5_c3.2.2).getD 9 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_5_o3_d9 : dispatch part_5_c3.2.1 (optimized 6) (part_5_o3_n9).1 (part_5_o3_n9).2.1 (part_5_o3_n9).2.2 = false := by
  decide +kernel

def part_5_o3_n10 : W × W × List W := (pairs part_5_c3.2.2).getD 10 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_5_o3_d10 : dispatch part_5_c3.2.1 (optimized 6) (part_5_o3_n10).1 (part_5_o3_n10).2.1 (part_5_o3_n10).2.2 = false := by
  decide +kernel

def part_5_o3_n11 : W × W × List W := (pairs part_5_c3.2.2).getD 11 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_5_o3_d11 : dispatch part_5_c3.2.1 (optimized 6) (part_5_o3_n11).1 (part_5_o3_n11).2.1 (part_5_o3_n11).2.2 = false := by
  decide +kernel

def part_5_o3_n12 : W × W × List W := (pairs part_5_c3.2.2).getD 12 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_5_o3_d12 : dispatch part_5_c3.2.1 (optimized 6) (part_5_o3_n12).1 (part_5_o3_n12).2.1 (part_5_o3_n12).2.2 = false := by
  decide +kernel

def part_5_o3_n13 : W × W × List W := (pairs part_5_c3.2.2).getD 13 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_5_o3_d13 : dispatch part_5_c3.2.1 (optimized 6) (part_5_o3_n13).1 (part_5_o3_n13).2.1 (part_5_o3_n13).2.2 = false := by
  decide +kernel

def part_5_o3_n14 : W × W × List W := (pairs part_5_c3.2.2).getD 14 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_5_o3_d14 : dispatch part_5_c3.2.1 (optimized 6) (part_5_o3_n14).1 (part_5_o3_n14).2.1 (part_5_o3_n14).2.2 = false := by
  decide +kernel

def part_5_o3_n15 : W × W × List W := (pairs part_5_c3.2.2).getD 15 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_5_o3_d15 : dispatch part_5_c3.2.1 (optimized 6) (part_5_o3_n15).1 (part_5_o3_n15).2.1 (part_5_o3_n15).2.2 = false := by
  decide +kernel

def part_5_o3_n16 : W × W × List W := (pairs part_5_c3.2.2).getD 16 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_5_o3_d16 : dispatch part_5_c3.2.1 (optimized 6) (part_5_o3_n16).1 (part_5_o3_n16).2.1 (part_5_o3_n16).2.2 = false := by
  decide +kernel

def part_5_o3_n17 : W × W × List W := (pairs part_5_c3.2.2).getD 17 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_5_o3_d17 : dispatch part_5_c3.2.1 (optimized 6) (part_5_o3_n17).1 (part_5_o3_n17).2.1 (part_5_o3_n17).2.2 = false := by
  decide +kernel

def part_5_o3_n18 : W × W × List W := (pairs part_5_c3.2.2).getD 18 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_5_o3_d18 : dispatch part_5_c3.2.1 (optimized 6) (part_5_o3_n18).1 (part_5_o3_n18).2.1 (part_5_o3_n18).2.2 = false := by
  decide +kernel

def part_5_o3_n19 : W × W × List W := (pairs part_5_c3.2.2).getD 19 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_5_o3_d19 : dispatch part_5_c3.2.1 (optimized 6) (part_5_o3_n19).1 (part_5_o3_n19).2.1 (part_5_o3_n19).2.2 = false := by
  decide +kernel

def part_5_o3_n20 : W × W × List W := (pairs part_5_c3.2.2).getD 20 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_5_o3_d20 : dispatch part_5_c3.2.1 (optimized 6) (part_5_o3_n20).1 (part_5_o3_n20).2.1 (part_5_o3_n20).2.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem part_5_o3 : optimized 7 part_5_c3.2.1 part_5_c3.2.2 = false :=
  optimized_of_parts 6 part_5_c3.2.1 21 part_5_c3.2.2 (by decide +kernel) (by decide +kernel) (fun j hj => match j, hj with
    | 0, _ => part_5_o3_d0
    | 1, _ => part_5_o3_d1
    | 2, _ => part_5_o3_d2
    | 3, _ => part_5_o3_d3
    | 4, _ => part_5_o3_d4
    | 5, _ => part_5_o3_d5
    | 6, _ => part_5_o3_d6
    | 7, _ => part_5_o3_d7
    | 8, _ => part_5_o3_d8
    | 9, _ => part_5_o3_d9
    | 10, _ => part_5_o3_d10
    | 11, _ => part_5_o3_d11
    | 12, _ => part_5_o3_d12
    | 13, _ => part_5_o3_d13
    | 14, _ => part_5_o3_d14
    | 15, _ => part_5_o3_d15
    | 16, _ => part_5_o3_d16
    | 17, _ => part_5_o3_d17
    | 18, _ => part_5_o3_d18
    | 19, _ => part_5_o3_d19
    | 20, _ => part_5_o3_d20
    | j + 21, h => absurd h (by omega))

def part_5_c7 : Bool × ℕ × List W :=
  (cand 3 ((pairs inputs).getD 5 (0, 0, [])).1 ((pairs inputs).getD 5 (0, 0, [])).2.1 ((pairs inputs).getD 5 (0, 0, [])).2.2).getD 7 (false, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_5_o7 : optimized 7 part_5_c7.2.1 part_5_c7.2.2 = false := by
  decide +kernel

def part_5_c11 : Bool × ℕ × List W :=
  (cand 3 ((pairs inputs).getD 5 (0, 0, [])).1 ((pairs inputs).getD 5 (0, 0, [])).2.1 ((pairs inputs).getD 5 (0, 0, [])).2.2).getD 11 (false, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_5_o11 : optimized 7 part_5_c11.2.1 part_5_c11.2.2 = false := by
  decide +kernel

def part_5_c15 : Bool × ℕ × List W :=
  (cand 3 ((pairs inputs).getD 5 (0, 0, [])).1 ((pairs inputs).getD 5 (0, 0, [])).2.1 ((pairs inputs).getD 5 (0, 0, [])).2.2).getD 15 (false, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_5_o15 : optimized 7 part_5_c15.2.1 part_5_c15.2.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem part_5 : dispatch 3 (optimized 7) ((pairs inputs).getD 5 (0, 0, [])).1 ((pairs inputs).getD 5 (0, 0, [])).2.1 ((pairs inputs).getD 5 (0, 0, [])).2.2 = false :=
  cand_of_idx 3 (optimized 7) ((pairs inputs).getD 5 (0, 0, [])).1 ((pairs inputs).getD 5 (0, 0, [])).2.1 ((pairs inputs).getD 5 (0, 0, [])).2.2 (fun i hi => match i, hi with
    | 0, _ => fun hc => absurd hc (by decide +kernel)
    | 1, _ => fun hc => absurd hc (by decide +kernel)
    | 2, _ => fun hc => absurd hc (by decide +kernel)
    | 3, _ => fun _ => part_5_o3
    | 4, _ => fun hc => absurd hc (by decide +kernel)
    | 5, _ => fun hc => absurd hc (by decide +kernel)
    | 6, _ => fun hc => absurd hc (by decide +kernel)
    | 7, _ => fun _ => part_5_o7
    | 8, _ => fun hc => absurd hc (by decide +kernel)
    | 9, _ => fun hc => absurd hc (by decide +kernel)
    | 10, _ => fun hc => absurd hc (by decide +kernel)
    | 11, _ => fun _ => part_5_o11
    | 12, _ => fun hc => absurd hc (by decide +kernel)
    | 13, _ => fun hc => absurd hc (by decide +kernel)
    | 14, _ => fun hc => absurd hc (by decide +kernel)
    | 15, _ => fun _ => part_5_o15
    | i + 16, h => absurd h (by omega))

def part_6_c3 : Bool × ℕ × List W :=
  (cand 3 ((pairs inputs).getD 6 (0, 0, [])).1 ((pairs inputs).getD 6 (0, 0, [])).2.1 ((pairs inputs).getD 6 (0, 0, [])).2.2).getD 3 (false, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_6_o3 : optimized 7 part_6_c3.2.1 part_6_c3.2.2 = false := by
  decide +kernel

def part_6_c7 : Bool × ℕ × List W :=
  (cand 3 ((pairs inputs).getD 6 (0, 0, [])).1 ((pairs inputs).getD 6 (0, 0, [])).2.1 ((pairs inputs).getD 6 (0, 0, [])).2.2).getD 7 (false, 0, [])

def part_6_o7_n0 : W × W × List W := (pairs part_6_c7.2.2).getD 0 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_6_o7_d0 : dispatch part_6_c7.2.1 (optimized 6) (part_6_o7_n0).1 (part_6_o7_n0).2.1 (part_6_o7_n0).2.2 = false := by
  decide +kernel

def part_6_o7_n1 : W × W × List W := (pairs part_6_c7.2.2).getD 1 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_6_o7_d1 : dispatch part_6_c7.2.1 (optimized 6) (part_6_o7_n1).1 (part_6_o7_n1).2.1 (part_6_o7_n1).2.2 = false := by
  decide +kernel

def part_6_o7_n2 : W × W × List W := (pairs part_6_c7.2.2).getD 2 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_6_o7_d2 : dispatch part_6_c7.2.1 (optimized 6) (part_6_o7_n2).1 (part_6_o7_n2).2.1 (part_6_o7_n2).2.2 = false := by
  decide +kernel

def part_6_o7_n3 : W × W × List W := (pairs part_6_c7.2.2).getD 3 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_6_o7_d3 : dispatch part_6_c7.2.1 (optimized 6) (part_6_o7_n3).1 (part_6_o7_n3).2.1 (part_6_o7_n3).2.2 = false := by
  decide +kernel

def part_6_o7_n4 : W × W × List W := (pairs part_6_c7.2.2).getD 4 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_6_o7_d4 : dispatch part_6_c7.2.1 (optimized 6) (part_6_o7_n4).1 (part_6_o7_n4).2.1 (part_6_o7_n4).2.2 = false := by
  decide +kernel

def part_6_o7_n5 : W × W × List W := (pairs part_6_c7.2.2).getD 5 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_6_o7_d5 : dispatch part_6_c7.2.1 (optimized 6) (part_6_o7_n5).1 (part_6_o7_n5).2.1 (part_6_o7_n5).2.2 = false := by
  decide +kernel

def part_6_o7_n6 : W × W × List W := (pairs part_6_c7.2.2).getD 6 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_6_o7_d6 : dispatch part_6_c7.2.1 (optimized 6) (part_6_o7_n6).1 (part_6_o7_n6).2.1 (part_6_o7_n6).2.2 = false := by
  decide +kernel

def part_6_o7_n7 : W × W × List W := (pairs part_6_c7.2.2).getD 7 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_6_o7_d7 : dispatch part_6_c7.2.1 (optimized 6) (part_6_o7_n7).1 (part_6_o7_n7).2.1 (part_6_o7_n7).2.2 = false := by
  decide +kernel

def part_6_o7_n8 : W × W × List W := (pairs part_6_c7.2.2).getD 8 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_6_o7_d8 : dispatch part_6_c7.2.1 (optimized 6) (part_6_o7_n8).1 (part_6_o7_n8).2.1 (part_6_o7_n8).2.2 = false := by
  decide +kernel

def part_6_o7_n9 : W × W × List W := (pairs part_6_c7.2.2).getD 9 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_6_o7_d9 : dispatch part_6_c7.2.1 (optimized 6) (part_6_o7_n9).1 (part_6_o7_n9).2.1 (part_6_o7_n9).2.2 = false := by
  decide +kernel

def part_6_o7_n10 : W × W × List W := (pairs part_6_c7.2.2).getD 10 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_6_o7_d10 : dispatch part_6_c7.2.1 (optimized 6) (part_6_o7_n10).1 (part_6_o7_n10).2.1 (part_6_o7_n10).2.2 = false := by
  decide +kernel

def part_6_o7_n11 : W × W × List W := (pairs part_6_c7.2.2).getD 11 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_6_o7_d11 : dispatch part_6_c7.2.1 (optimized 6) (part_6_o7_n11).1 (part_6_o7_n11).2.1 (part_6_o7_n11).2.2 = false := by
  decide +kernel

def part_6_o7_n12 : W × W × List W := (pairs part_6_c7.2.2).getD 12 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_6_o7_d12 : dispatch part_6_c7.2.1 (optimized 6) (part_6_o7_n12).1 (part_6_o7_n12).2.1 (part_6_o7_n12).2.2 = false := by
  decide +kernel

def part_6_o7_n13 : W × W × List W := (pairs part_6_c7.2.2).getD 13 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_6_o7_d13 : dispatch part_6_c7.2.1 (optimized 6) (part_6_o7_n13).1 (part_6_o7_n13).2.1 (part_6_o7_n13).2.2 = false := by
  decide +kernel

def part_6_o7_n14 : W × W × List W := (pairs part_6_c7.2.2).getD 14 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_6_o7_d14 : dispatch part_6_c7.2.1 (optimized 6) (part_6_o7_n14).1 (part_6_o7_n14).2.1 (part_6_o7_n14).2.2 = false := by
  decide +kernel

def part_6_o7_n15 : W × W × List W := (pairs part_6_c7.2.2).getD 15 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_6_o7_d15 : dispatch part_6_c7.2.1 (optimized 6) (part_6_o7_n15).1 (part_6_o7_n15).2.1 (part_6_o7_n15).2.2 = false := by
  decide +kernel

def part_6_o7_n16 : W × W × List W := (pairs part_6_c7.2.2).getD 16 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_6_o7_d16 : dispatch part_6_c7.2.1 (optimized 6) (part_6_o7_n16).1 (part_6_o7_n16).2.1 (part_6_o7_n16).2.2 = false := by
  decide +kernel

def part_6_o7_n17 : W × W × List W := (pairs part_6_c7.2.2).getD 17 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_6_o7_d17 : dispatch part_6_c7.2.1 (optimized 6) (part_6_o7_n17).1 (part_6_o7_n17).2.1 (part_6_o7_n17).2.2 = false := by
  decide +kernel

def part_6_o7_n18 : W × W × List W := (pairs part_6_c7.2.2).getD 18 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_6_o7_d18 : dispatch part_6_c7.2.1 (optimized 6) (part_6_o7_n18).1 (part_6_o7_n18).2.1 (part_6_o7_n18).2.2 = false := by
  decide +kernel

def part_6_o7_n19 : W × W × List W := (pairs part_6_c7.2.2).getD 19 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_6_o7_d19 : dispatch part_6_c7.2.1 (optimized 6) (part_6_o7_n19).1 (part_6_o7_n19).2.1 (part_6_o7_n19).2.2 = false := by
  decide +kernel

def part_6_o7_n20 : W × W × List W := (pairs part_6_c7.2.2).getD 20 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_6_o7_d20 : dispatch part_6_c7.2.1 (optimized 6) (part_6_o7_n20).1 (part_6_o7_n20).2.1 (part_6_o7_n20).2.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem part_6_o7 : optimized 7 part_6_c7.2.1 part_6_c7.2.2 = false :=
  optimized_of_parts 6 part_6_c7.2.1 21 part_6_c7.2.2 (by decide +kernel) (by decide +kernel) (fun j hj => match j, hj with
    | 0, _ => part_6_o7_d0
    | 1, _ => part_6_o7_d1
    | 2, _ => part_6_o7_d2
    | 3, _ => part_6_o7_d3
    | 4, _ => part_6_o7_d4
    | 5, _ => part_6_o7_d5
    | 6, _ => part_6_o7_d6
    | 7, _ => part_6_o7_d7
    | 8, _ => part_6_o7_d8
    | 9, _ => part_6_o7_d9
    | 10, _ => part_6_o7_d10
    | 11, _ => part_6_o7_d11
    | 12, _ => part_6_o7_d12
    | 13, _ => part_6_o7_d13
    | 14, _ => part_6_o7_d14
    | 15, _ => part_6_o7_d15
    | 16, _ => part_6_o7_d16
    | 17, _ => part_6_o7_d17
    | 18, _ => part_6_o7_d18
    | 19, _ => part_6_o7_d19
    | 20, _ => part_6_o7_d20
    | j + 21, h => absurd h (by omega))

def part_6_c11 : Bool × ℕ × List W :=
  (cand 3 ((pairs inputs).getD 6 (0, 0, [])).1 ((pairs inputs).getD 6 (0, 0, [])).2.1 ((pairs inputs).getD 6 (0, 0, [])).2.2).getD 11 (false, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_6_o11 : optimized 7 part_6_c11.2.1 part_6_c11.2.2 = false := by
  decide +kernel

def part_6_c15 : Bool × ℕ × List W :=
  (cand 3 ((pairs inputs).getD 6 (0, 0, [])).1 ((pairs inputs).getD 6 (0, 0, [])).2.1 ((pairs inputs).getD 6 (0, 0, [])).2.2).getD 15 (false, 0, [])

def part_6_o15_n0 : W × W × List W := (pairs part_6_c15.2.2).getD 0 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_6_o15_d0 : dispatch part_6_c15.2.1 (optimized 6) (part_6_o15_n0).1 (part_6_o15_n0).2.1 (part_6_o15_n0).2.2 = false := by
  decide +kernel

def part_6_o15_n1 : W × W × List W := (pairs part_6_c15.2.2).getD 1 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_6_o15_d1 : dispatch part_6_c15.2.1 (optimized 6) (part_6_o15_n1).1 (part_6_o15_n1).2.1 (part_6_o15_n1).2.2 = false := by
  decide +kernel

def part_6_o15_n2 : W × W × List W := (pairs part_6_c15.2.2).getD 2 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_6_o15_d2 : dispatch part_6_c15.2.1 (optimized 6) (part_6_o15_n2).1 (part_6_o15_n2).2.1 (part_6_o15_n2).2.2 = false := by
  decide +kernel

def part_6_o15_n3 : W × W × List W := (pairs part_6_c15.2.2).getD 3 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_6_o15_d3 : dispatch part_6_c15.2.1 (optimized 6) (part_6_o15_n3).1 (part_6_o15_n3).2.1 (part_6_o15_n3).2.2 = false := by
  decide +kernel

def part_6_o15_n4 : W × W × List W := (pairs part_6_c15.2.2).getD 4 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_6_o15_d4 : dispatch part_6_c15.2.1 (optimized 6) (part_6_o15_n4).1 (part_6_o15_n4).2.1 (part_6_o15_n4).2.2 = false := by
  decide +kernel

def part_6_o15_n5 : W × W × List W := (pairs part_6_c15.2.2).getD 5 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_6_o15_d5 : dispatch part_6_c15.2.1 (optimized 6) (part_6_o15_n5).1 (part_6_o15_n5).2.1 (part_6_o15_n5).2.2 = false := by
  decide +kernel

def part_6_o15_n6 : W × W × List W := (pairs part_6_c15.2.2).getD 6 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_6_o15_d6 : dispatch part_6_c15.2.1 (optimized 6) (part_6_o15_n6).1 (part_6_o15_n6).2.1 (part_6_o15_n6).2.2 = false := by
  decide +kernel

def part_6_o15_n7 : W × W × List W := (pairs part_6_c15.2.2).getD 7 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_6_o15_d7 : dispatch part_6_c15.2.1 (optimized 6) (part_6_o15_n7).1 (part_6_o15_n7).2.1 (part_6_o15_n7).2.2 = false := by
  decide +kernel

def part_6_o15_n8 : W × W × List W := (pairs part_6_c15.2.2).getD 8 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_6_o15_d8 : dispatch part_6_c15.2.1 (optimized 6) (part_6_o15_n8).1 (part_6_o15_n8).2.1 (part_6_o15_n8).2.2 = false := by
  decide +kernel

def part_6_o15_n9 : W × W × List W := (pairs part_6_c15.2.2).getD 9 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_6_o15_d9 : dispatch part_6_c15.2.1 (optimized 6) (part_6_o15_n9).1 (part_6_o15_n9).2.1 (part_6_o15_n9).2.2 = false := by
  decide +kernel

def part_6_o15_n10 : W × W × List W := (pairs part_6_c15.2.2).getD 10 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_6_o15_d10 : dispatch part_6_c15.2.1 (optimized 6) (part_6_o15_n10).1 (part_6_o15_n10).2.1 (part_6_o15_n10).2.2 = false := by
  decide +kernel

def part_6_o15_n11 : W × W × List W := (pairs part_6_c15.2.2).getD 11 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_6_o15_d11 : dispatch part_6_c15.2.1 (optimized 6) (part_6_o15_n11).1 (part_6_o15_n11).2.1 (part_6_o15_n11).2.2 = false := by
  decide +kernel

def part_6_o15_n12 : W × W × List W := (pairs part_6_c15.2.2).getD 12 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_6_o15_d12 : dispatch part_6_c15.2.1 (optimized 6) (part_6_o15_n12).1 (part_6_o15_n12).2.1 (part_6_o15_n12).2.2 = false := by
  decide +kernel

def part_6_o15_n13 : W × W × List W := (pairs part_6_c15.2.2).getD 13 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_6_o15_d13 : dispatch part_6_c15.2.1 (optimized 6) (part_6_o15_n13).1 (part_6_o15_n13).2.1 (part_6_o15_n13).2.2 = false := by
  decide +kernel

def part_6_o15_n14 : W × W × List W := (pairs part_6_c15.2.2).getD 14 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_6_o15_d14 : dispatch part_6_c15.2.1 (optimized 6) (part_6_o15_n14).1 (part_6_o15_n14).2.1 (part_6_o15_n14).2.2 = false := by
  decide +kernel

def part_6_o15_n15 : W × W × List W := (pairs part_6_c15.2.2).getD 15 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_6_o15_d15 : dispatch part_6_c15.2.1 (optimized 6) (part_6_o15_n15).1 (part_6_o15_n15).2.1 (part_6_o15_n15).2.2 = false := by
  decide +kernel

def part_6_o15_n16 : W × W × List W := (pairs part_6_c15.2.2).getD 16 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_6_o15_d16 : dispatch part_6_c15.2.1 (optimized 6) (part_6_o15_n16).1 (part_6_o15_n16).2.1 (part_6_o15_n16).2.2 = false := by
  decide +kernel

def part_6_o15_n17 : W × W × List W := (pairs part_6_c15.2.2).getD 17 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_6_o15_d17 : dispatch part_6_c15.2.1 (optimized 6) (part_6_o15_n17).1 (part_6_o15_n17).2.1 (part_6_o15_n17).2.2 = false := by
  decide +kernel

def part_6_o15_n18 : W × W × List W := (pairs part_6_c15.2.2).getD 18 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_6_o15_d18 : dispatch part_6_c15.2.1 (optimized 6) (part_6_o15_n18).1 (part_6_o15_n18).2.1 (part_6_o15_n18).2.2 = false := by
  decide +kernel

def part_6_o15_n19 : W × W × List W := (pairs part_6_c15.2.2).getD 19 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_6_o15_d19 : dispatch part_6_c15.2.1 (optimized 6) (part_6_o15_n19).1 (part_6_o15_n19).2.1 (part_6_o15_n19).2.2 = false := by
  decide +kernel

def part_6_o15_n20 : W × W × List W := (pairs part_6_c15.2.2).getD 20 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_6_o15_d20 : dispatch part_6_c15.2.1 (optimized 6) (part_6_o15_n20).1 (part_6_o15_n20).2.1 (part_6_o15_n20).2.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem part_6_o15 : optimized 7 part_6_c15.2.1 part_6_c15.2.2 = false :=
  optimized_of_parts 6 part_6_c15.2.1 21 part_6_c15.2.2 (by decide +kernel) (by decide +kernel) (fun j hj => match j, hj with
    | 0, _ => part_6_o15_d0
    | 1, _ => part_6_o15_d1
    | 2, _ => part_6_o15_d2
    | 3, _ => part_6_o15_d3
    | 4, _ => part_6_o15_d4
    | 5, _ => part_6_o15_d5
    | 6, _ => part_6_o15_d6
    | 7, _ => part_6_o15_d7
    | 8, _ => part_6_o15_d8
    | 9, _ => part_6_o15_d9
    | 10, _ => part_6_o15_d10
    | 11, _ => part_6_o15_d11
    | 12, _ => part_6_o15_d12
    | 13, _ => part_6_o15_d13
    | 14, _ => part_6_o15_d14
    | 15, _ => part_6_o15_d15
    | 16, _ => part_6_o15_d16
    | 17, _ => part_6_o15_d17
    | 18, _ => part_6_o15_d18
    | 19, _ => part_6_o15_d19
    | 20, _ => part_6_o15_d20
    | j + 21, h => absurd h (by omega))

set_option maxRecDepth 32000 in
theorem part_6 : dispatch 3 (optimized 7) ((pairs inputs).getD 6 (0, 0, [])).1 ((pairs inputs).getD 6 (0, 0, [])).2.1 ((pairs inputs).getD 6 (0, 0, [])).2.2 = false :=
  cand_of_idx 3 (optimized 7) ((pairs inputs).getD 6 (0, 0, [])).1 ((pairs inputs).getD 6 (0, 0, [])).2.1 ((pairs inputs).getD 6 (0, 0, [])).2.2 (fun i hi => match i, hi with
    | 0, _ => fun hc => absurd hc (by decide +kernel)
    | 1, _ => fun hc => absurd hc (by decide +kernel)
    | 2, _ => fun hc => absurd hc (by decide +kernel)
    | 3, _ => fun _ => part_6_o3
    | 4, _ => fun hc => absurd hc (by decide +kernel)
    | 5, _ => fun hc => absurd hc (by decide +kernel)
    | 6, _ => fun hc => absurd hc (by decide +kernel)
    | 7, _ => fun _ => part_6_o7
    | 8, _ => fun hc => absurd hc (by decide +kernel)
    | 9, _ => fun hc => absurd hc (by decide +kernel)
    | 10, _ => fun hc => absurd hc (by decide +kernel)
    | 11, _ => fun _ => part_6_o11
    | 12, _ => fun hc => absurd hc (by decide +kernel)
    | 13, _ => fun hc => absurd hc (by decide +kernel)
    | 14, _ => fun hc => absurd hc (by decide +kernel)
    | 15, _ => fun _ => part_6_o15
    | i + 16, h => absurd h (by omega))

def part_7_c3 : Bool × ℕ × List W :=
  (cand 3 ((pairs inputs).getD 7 (0, 0, [])).1 ((pairs inputs).getD 7 (0, 0, [])).2.1 ((pairs inputs).getD 7 (0, 0, [])).2.2).getD 3 (false, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_7_o3 : optimized 7 part_7_c3.2.1 part_7_c3.2.2 = false := by
  decide +kernel

def part_7_c5 : Bool × ℕ × List W :=
  (cand 3 ((pairs inputs).getD 7 (0, 0, [])).1 ((pairs inputs).getD 7 (0, 0, [])).2.1 ((pairs inputs).getD 7 (0, 0, [])).2.2).getD 5 (false, 0, [])

def part_7_o5_n0 : W × W × List W := (pairs part_7_c5.2.2).getD 0 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_7_o5_d0 : dispatch part_7_c5.2.1 (optimized 6) (part_7_o5_n0).1 (part_7_o5_n0).2.1 (part_7_o5_n0).2.2 = false := by
  decide +kernel

def part_7_o5_n1 : W × W × List W := (pairs part_7_c5.2.2).getD 1 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_7_o5_d1 : dispatch part_7_c5.2.1 (optimized 6) (part_7_o5_n1).1 (part_7_o5_n1).2.1 (part_7_o5_n1).2.2 = false := by
  decide +kernel

def part_7_o5_n2 : W × W × List W := (pairs part_7_c5.2.2).getD 2 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_7_o5_d2 : dispatch part_7_c5.2.1 (optimized 6) (part_7_o5_n2).1 (part_7_o5_n2).2.1 (part_7_o5_n2).2.2 = false := by
  decide +kernel

def part_7_o5_n3 : W × W × List W := (pairs part_7_c5.2.2).getD 3 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_7_o5_d3 : dispatch part_7_c5.2.1 (optimized 6) (part_7_o5_n3).1 (part_7_o5_n3).2.1 (part_7_o5_n3).2.2 = false := by
  decide +kernel

def part_7_o5_n4 : W × W × List W := (pairs part_7_c5.2.2).getD 4 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_7_o5_d4 : dispatch part_7_c5.2.1 (optimized 6) (part_7_o5_n4).1 (part_7_o5_n4).2.1 (part_7_o5_n4).2.2 = false := by
  decide +kernel

def part_7_o5_n5 : W × W × List W := (pairs part_7_c5.2.2).getD 5 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_7_o5_d5 : dispatch part_7_c5.2.1 (optimized 6) (part_7_o5_n5).1 (part_7_o5_n5).2.1 (part_7_o5_n5).2.2 = false := by
  decide +kernel

def part_7_o5_n6 : W × W × List W := (pairs part_7_c5.2.2).getD 6 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_7_o5_d6 : dispatch part_7_c5.2.1 (optimized 6) (part_7_o5_n6).1 (part_7_o5_n6).2.1 (part_7_o5_n6).2.2 = false := by
  decide +kernel

def part_7_o5_n7 : W × W × List W := (pairs part_7_c5.2.2).getD 7 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_7_o5_d7 : dispatch part_7_c5.2.1 (optimized 6) (part_7_o5_n7).1 (part_7_o5_n7).2.1 (part_7_o5_n7).2.2 = false := by
  decide +kernel

def part_7_o5_n8 : W × W × List W := (pairs part_7_c5.2.2).getD 8 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_7_o5_d8 : dispatch part_7_c5.2.1 (optimized 6) (part_7_o5_n8).1 (part_7_o5_n8).2.1 (part_7_o5_n8).2.2 = false := by
  decide +kernel

def part_7_o5_n9 : W × W × List W := (pairs part_7_c5.2.2).getD 9 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_7_o5_d9 : dispatch part_7_c5.2.1 (optimized 6) (part_7_o5_n9).1 (part_7_o5_n9).2.1 (part_7_o5_n9).2.2 = false := by
  decide +kernel

def part_7_o5_n10 : W × W × List W := (pairs part_7_c5.2.2).getD 10 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_7_o5_d10 : dispatch part_7_c5.2.1 (optimized 6) (part_7_o5_n10).1 (part_7_o5_n10).2.1 (part_7_o5_n10).2.2 = false := by
  decide +kernel

def part_7_o5_n11 : W × W × List W := (pairs part_7_c5.2.2).getD 11 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_7_o5_d11 : dispatch part_7_c5.2.1 (optimized 6) (part_7_o5_n11).1 (part_7_o5_n11).2.1 (part_7_o5_n11).2.2 = false := by
  decide +kernel

def part_7_o5_n12 : W × W × List W := (pairs part_7_c5.2.2).getD 12 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_7_o5_d12 : dispatch part_7_c5.2.1 (optimized 6) (part_7_o5_n12).1 (part_7_o5_n12).2.1 (part_7_o5_n12).2.2 = false := by
  decide +kernel

def part_7_o5_n13 : W × W × List W := (pairs part_7_c5.2.2).getD 13 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_7_o5_d13 : dispatch part_7_c5.2.1 (optimized 6) (part_7_o5_n13).1 (part_7_o5_n13).2.1 (part_7_o5_n13).2.2 = false := by
  decide +kernel

def part_7_o5_n14 : W × W × List W := (pairs part_7_c5.2.2).getD 14 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_7_o5_d14 : dispatch part_7_c5.2.1 (optimized 6) (part_7_o5_n14).1 (part_7_o5_n14).2.1 (part_7_o5_n14).2.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem part_7_o5 : optimized 7 part_7_c5.2.1 part_7_c5.2.2 = false :=
  optimized_of_parts 6 part_7_c5.2.1 15 part_7_c5.2.2 (by decide +kernel) (by decide +kernel) (fun j hj => match j, hj with
    | 0, _ => part_7_o5_d0
    | 1, _ => part_7_o5_d1
    | 2, _ => part_7_o5_d2
    | 3, _ => part_7_o5_d3
    | 4, _ => part_7_o5_d4
    | 5, _ => part_7_o5_d5
    | 6, _ => part_7_o5_d6
    | 7, _ => part_7_o5_d7
    | 8, _ => part_7_o5_d8
    | 9, _ => part_7_o5_d9
    | 10, _ => part_7_o5_d10
    | 11, _ => part_7_o5_d11
    | 12, _ => part_7_o5_d12
    | 13, _ => part_7_o5_d13
    | 14, _ => part_7_o5_d14
    | j + 15, h => absurd h (by omega))

def part_7_c7 : Bool × ℕ × List W :=
  (cand 3 ((pairs inputs).getD 7 (0, 0, [])).1 ((pairs inputs).getD 7 (0, 0, [])).2.1 ((pairs inputs).getD 7 (0, 0, [])).2.2).getD 7 (false, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_7_o7 : optimized 7 part_7_c7.2.1 part_7_c7.2.2 = false := by
  decide +kernel

def part_7_c11 : Bool × ℕ × List W :=
  (cand 3 ((pairs inputs).getD 7 (0, 0, [])).1 ((pairs inputs).getD 7 (0, 0, [])).2.1 ((pairs inputs).getD 7 (0, 0, [])).2.2).getD 11 (false, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_7_o11 : optimized 7 part_7_c11.2.1 part_7_c11.2.2 = false := by
  decide +kernel

def part_7_c13 : Bool × ℕ × List W :=
  (cand 3 ((pairs inputs).getD 7 (0, 0, [])).1 ((pairs inputs).getD 7 (0, 0, [])).2.1 ((pairs inputs).getD 7 (0, 0, [])).2.2).getD 13 (false, 0, [])

def part_7_o13_n0 : W × W × List W := (pairs part_7_c13.2.2).getD 0 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_7_o13_d0 : dispatch part_7_c13.2.1 (optimized 6) (part_7_o13_n0).1 (part_7_o13_n0).2.1 (part_7_o13_n0).2.2 = false := by
  decide +kernel

def part_7_o13_n1 : W × W × List W := (pairs part_7_c13.2.2).getD 1 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_7_o13_d1 : dispatch part_7_c13.2.1 (optimized 6) (part_7_o13_n1).1 (part_7_o13_n1).2.1 (part_7_o13_n1).2.2 = false := by
  decide +kernel

def part_7_o13_n2 : W × W × List W := (pairs part_7_c13.2.2).getD 2 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_7_o13_d2 : dispatch part_7_c13.2.1 (optimized 6) (part_7_o13_n2).1 (part_7_o13_n2).2.1 (part_7_o13_n2).2.2 = false := by
  decide +kernel

def part_7_o13_n3 : W × W × List W := (pairs part_7_c13.2.2).getD 3 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_7_o13_d3 : dispatch part_7_c13.2.1 (optimized 6) (part_7_o13_n3).1 (part_7_o13_n3).2.1 (part_7_o13_n3).2.2 = false := by
  decide +kernel

def part_7_o13_n4 : W × W × List W := (pairs part_7_c13.2.2).getD 4 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_7_o13_d4 : dispatch part_7_c13.2.1 (optimized 6) (part_7_o13_n4).1 (part_7_o13_n4).2.1 (part_7_o13_n4).2.2 = false := by
  decide +kernel

def part_7_o13_n5 : W × W × List W := (pairs part_7_c13.2.2).getD 5 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_7_o13_d5 : dispatch part_7_c13.2.1 (optimized 6) (part_7_o13_n5).1 (part_7_o13_n5).2.1 (part_7_o13_n5).2.2 = false := by
  decide +kernel

def part_7_o13_n6 : W × W × List W := (pairs part_7_c13.2.2).getD 6 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_7_o13_d6 : dispatch part_7_c13.2.1 (optimized 6) (part_7_o13_n6).1 (part_7_o13_n6).2.1 (part_7_o13_n6).2.2 = false := by
  decide +kernel

def part_7_o13_n7 : W × W × List W := (pairs part_7_c13.2.2).getD 7 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_7_o13_d7 : dispatch part_7_c13.2.1 (optimized 6) (part_7_o13_n7).1 (part_7_o13_n7).2.1 (part_7_o13_n7).2.2 = false := by
  decide +kernel

def part_7_o13_n8 : W × W × List W := (pairs part_7_c13.2.2).getD 8 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_7_o13_d8 : dispatch part_7_c13.2.1 (optimized 6) (part_7_o13_n8).1 (part_7_o13_n8).2.1 (part_7_o13_n8).2.2 = false := by
  decide +kernel

def part_7_o13_n9 : W × W × List W := (pairs part_7_c13.2.2).getD 9 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_7_o13_d9 : dispatch part_7_c13.2.1 (optimized 6) (part_7_o13_n9).1 (part_7_o13_n9).2.1 (part_7_o13_n9).2.2 = false := by
  decide +kernel

def part_7_o13_n10 : W × W × List W := (pairs part_7_c13.2.2).getD 10 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_7_o13_d10 : dispatch part_7_c13.2.1 (optimized 6) (part_7_o13_n10).1 (part_7_o13_n10).2.1 (part_7_o13_n10).2.2 = false := by
  decide +kernel

def part_7_o13_n11 : W × W × List W := (pairs part_7_c13.2.2).getD 11 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_7_o13_d11 : dispatch part_7_c13.2.1 (optimized 6) (part_7_o13_n11).1 (part_7_o13_n11).2.1 (part_7_o13_n11).2.2 = false := by
  decide +kernel

def part_7_o13_n12 : W × W × List W := (pairs part_7_c13.2.2).getD 12 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_7_o13_d12 : dispatch part_7_c13.2.1 (optimized 6) (part_7_o13_n12).1 (part_7_o13_n12).2.1 (part_7_o13_n12).2.2 = false := by
  decide +kernel

def part_7_o13_n13 : W × W × List W := (pairs part_7_c13.2.2).getD 13 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_7_o13_d13 : dispatch part_7_c13.2.1 (optimized 6) (part_7_o13_n13).1 (part_7_o13_n13).2.1 (part_7_o13_n13).2.2 = false := by
  decide +kernel

def part_7_o13_n14 : W × W × List W := (pairs part_7_c13.2.2).getD 14 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_7_o13_d14 : dispatch part_7_c13.2.1 (optimized 6) (part_7_o13_n14).1 (part_7_o13_n14).2.1 (part_7_o13_n14).2.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem part_7_o13 : optimized 7 part_7_c13.2.1 part_7_c13.2.2 = false :=
  optimized_of_parts 6 part_7_c13.2.1 15 part_7_c13.2.2 (by decide +kernel) (by decide +kernel) (fun j hj => match j, hj with
    | 0, _ => part_7_o13_d0
    | 1, _ => part_7_o13_d1
    | 2, _ => part_7_o13_d2
    | 3, _ => part_7_o13_d3
    | 4, _ => part_7_o13_d4
    | 5, _ => part_7_o13_d5
    | 6, _ => part_7_o13_d6
    | 7, _ => part_7_o13_d7
    | 8, _ => part_7_o13_d8
    | 9, _ => part_7_o13_d9
    | 10, _ => part_7_o13_d10
    | 11, _ => part_7_o13_d11
    | 12, _ => part_7_o13_d12
    | 13, _ => part_7_o13_d13
    | 14, _ => part_7_o13_d14
    | j + 15, h => absurd h (by omega))

def part_7_c15 : Bool × ℕ × List W :=
  (cand 3 ((pairs inputs).getD 7 (0, 0, [])).1 ((pairs inputs).getD 7 (0, 0, [])).2.1 ((pairs inputs).getD 7 (0, 0, [])).2.2).getD 15 (false, 0, [])

def part_7_o15_n0 : W × W × List W := (pairs part_7_c15.2.2).getD 0 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_7_o15_d0 : dispatch part_7_c15.2.1 (optimized 6) (part_7_o15_n0).1 (part_7_o15_n0).2.1 (part_7_o15_n0).2.2 = false := by
  decide +kernel

def part_7_o15_n1 : W × W × List W := (pairs part_7_c15.2.2).getD 1 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_7_o15_d1 : dispatch part_7_c15.2.1 (optimized 6) (part_7_o15_n1).1 (part_7_o15_n1).2.1 (part_7_o15_n1).2.2 = false := by
  decide +kernel

def part_7_o15_n2 : W × W × List W := (pairs part_7_c15.2.2).getD 2 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_7_o15_d2 : dispatch part_7_c15.2.1 (optimized 6) (part_7_o15_n2).1 (part_7_o15_n2).2.1 (part_7_o15_n2).2.2 = false := by
  decide +kernel

def part_7_o15_n3 : W × W × List W := (pairs part_7_c15.2.2).getD 3 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_7_o15_d3 : dispatch part_7_c15.2.1 (optimized 6) (part_7_o15_n3).1 (part_7_o15_n3).2.1 (part_7_o15_n3).2.2 = false := by
  decide +kernel

def part_7_o15_n4 : W × W × List W := (pairs part_7_c15.2.2).getD 4 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_7_o15_d4 : dispatch part_7_c15.2.1 (optimized 6) (part_7_o15_n4).1 (part_7_o15_n4).2.1 (part_7_o15_n4).2.2 = false := by
  decide +kernel

def part_7_o15_n5 : W × W × List W := (pairs part_7_c15.2.2).getD 5 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_7_o15_d5 : dispatch part_7_c15.2.1 (optimized 6) (part_7_o15_n5).1 (part_7_o15_n5).2.1 (part_7_o15_n5).2.2 = false := by
  decide +kernel

def part_7_o15_n6 : W × W × List W := (pairs part_7_c15.2.2).getD 6 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_7_o15_d6 : dispatch part_7_c15.2.1 (optimized 6) (part_7_o15_n6).1 (part_7_o15_n6).2.1 (part_7_o15_n6).2.2 = false := by
  decide +kernel

def part_7_o15_n7 : W × W × List W := (pairs part_7_c15.2.2).getD 7 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_7_o15_d7 : dispatch part_7_c15.2.1 (optimized 6) (part_7_o15_n7).1 (part_7_o15_n7).2.1 (part_7_o15_n7).2.2 = false := by
  decide +kernel

def part_7_o15_n8 : W × W × List W := (pairs part_7_c15.2.2).getD 8 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_7_o15_d8 : dispatch part_7_c15.2.1 (optimized 6) (part_7_o15_n8).1 (part_7_o15_n8).2.1 (part_7_o15_n8).2.2 = false := by
  decide +kernel

def part_7_o15_n9 : W × W × List W := (pairs part_7_c15.2.2).getD 9 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_7_o15_d9 : dispatch part_7_c15.2.1 (optimized 6) (part_7_o15_n9).1 (part_7_o15_n9).2.1 (part_7_o15_n9).2.2 = false := by
  decide +kernel

def part_7_o15_n10 : W × W × List W := (pairs part_7_c15.2.2).getD 10 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_7_o15_d10 : dispatch part_7_c15.2.1 (optimized 6) (part_7_o15_n10).1 (part_7_o15_n10).2.1 (part_7_o15_n10).2.2 = false := by
  decide +kernel

def part_7_o15_n11 : W × W × List W := (pairs part_7_c15.2.2).getD 11 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_7_o15_d11 : dispatch part_7_c15.2.1 (optimized 6) (part_7_o15_n11).1 (part_7_o15_n11).2.1 (part_7_o15_n11).2.2 = false := by
  decide +kernel

def part_7_o15_n12 : W × W × List W := (pairs part_7_c15.2.2).getD 12 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_7_o15_d12 : dispatch part_7_c15.2.1 (optimized 6) (part_7_o15_n12).1 (part_7_o15_n12).2.1 (part_7_o15_n12).2.2 = false := by
  decide +kernel

def part_7_o15_n13 : W × W × List W := (pairs part_7_c15.2.2).getD 13 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_7_o15_d13 : dispatch part_7_c15.2.1 (optimized 6) (part_7_o15_n13).1 (part_7_o15_n13).2.1 (part_7_o15_n13).2.2 = false := by
  decide +kernel

def part_7_o15_n14 : W × W × List W := (pairs part_7_c15.2.2).getD 14 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_7_o15_d14 : dispatch part_7_c15.2.1 (optimized 6) (part_7_o15_n14).1 (part_7_o15_n14).2.1 (part_7_o15_n14).2.2 = false := by
  decide +kernel

def part_7_o15_n15 : W × W × List W := (pairs part_7_c15.2.2).getD 15 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_7_o15_d15 : dispatch part_7_c15.2.1 (optimized 6) (part_7_o15_n15).1 (part_7_o15_n15).2.1 (part_7_o15_n15).2.2 = false := by
  decide +kernel

def part_7_o15_n16 : W × W × List W := (pairs part_7_c15.2.2).getD 16 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_7_o15_d16 : dispatch part_7_c15.2.1 (optimized 6) (part_7_o15_n16).1 (part_7_o15_n16).2.1 (part_7_o15_n16).2.2 = false := by
  decide +kernel

def part_7_o15_n17 : W × W × List W := (pairs part_7_c15.2.2).getD 17 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_7_o15_d17 : dispatch part_7_c15.2.1 (optimized 6) (part_7_o15_n17).1 (part_7_o15_n17).2.1 (part_7_o15_n17).2.2 = false := by
  decide +kernel

def part_7_o15_n18 : W × W × List W := (pairs part_7_c15.2.2).getD 18 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_7_o15_d18 : dispatch part_7_c15.2.1 (optimized 6) (part_7_o15_n18).1 (part_7_o15_n18).2.1 (part_7_o15_n18).2.2 = false := by
  decide +kernel

def part_7_o15_n19 : W × W × List W := (pairs part_7_c15.2.2).getD 19 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_7_o15_d19 : dispatch part_7_c15.2.1 (optimized 6) (part_7_o15_n19).1 (part_7_o15_n19).2.1 (part_7_o15_n19).2.2 = false := by
  decide +kernel

def part_7_o15_n20 : W × W × List W := (pairs part_7_c15.2.2).getD 20 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_7_o15_d20 : dispatch part_7_c15.2.1 (optimized 6) (part_7_o15_n20).1 (part_7_o15_n20).2.1 (part_7_o15_n20).2.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem part_7_o15 : optimized 7 part_7_c15.2.1 part_7_c15.2.2 = false :=
  optimized_of_parts 6 part_7_c15.2.1 21 part_7_c15.2.2 (by decide +kernel) (by decide +kernel) (fun j hj => match j, hj with
    | 0, _ => part_7_o15_d0
    | 1, _ => part_7_o15_d1
    | 2, _ => part_7_o15_d2
    | 3, _ => part_7_o15_d3
    | 4, _ => part_7_o15_d4
    | 5, _ => part_7_o15_d5
    | 6, _ => part_7_o15_d6
    | 7, _ => part_7_o15_d7
    | 8, _ => part_7_o15_d8
    | 9, _ => part_7_o15_d9
    | 10, _ => part_7_o15_d10
    | 11, _ => part_7_o15_d11
    | 12, _ => part_7_o15_d12
    | 13, _ => part_7_o15_d13
    | 14, _ => part_7_o15_d14
    | 15, _ => part_7_o15_d15
    | 16, _ => part_7_o15_d16
    | 17, _ => part_7_o15_d17
    | 18, _ => part_7_o15_d18
    | 19, _ => part_7_o15_d19
    | 20, _ => part_7_o15_d20
    | j + 21, h => absurd h (by omega))

set_option maxRecDepth 32000 in
theorem part_7 : dispatch 3 (optimized 7) ((pairs inputs).getD 7 (0, 0, [])).1 ((pairs inputs).getD 7 (0, 0, [])).2.1 ((pairs inputs).getD 7 (0, 0, [])).2.2 = false :=
  cand_of_idx 3 (optimized 7) ((pairs inputs).getD 7 (0, 0, [])).1 ((pairs inputs).getD 7 (0, 0, [])).2.1 ((pairs inputs).getD 7 (0, 0, [])).2.2 (fun i hi => match i, hi with
    | 0, _ => fun hc => absurd hc (by decide +kernel)
    | 1, _ => fun hc => absurd hc (by decide +kernel)
    | 2, _ => fun hc => absurd hc (by decide +kernel)
    | 3, _ => fun _ => part_7_o3
    | 4, _ => fun hc => absurd hc (by decide +kernel)
    | 5, _ => fun _ => part_7_o5
    | 6, _ => fun hc => absurd hc (by decide +kernel)
    | 7, _ => fun _ => part_7_o7
    | 8, _ => fun hc => absurd hc (by decide +kernel)
    | 9, _ => fun hc => absurd hc (by decide +kernel)
    | 10, _ => fun hc => absurd hc (by decide +kernel)
    | 11, _ => fun _ => part_7_o11
    | 12, _ => fun hc => absurd hc (by decide +kernel)
    | 13, _ => fun _ => part_7_o13
    | 14, _ => fun hc => absurd hc (by decide +kernel)
    | 15, _ => fun _ => part_7_o15
    | i + 16, h => absurd h (by omega))

def part_8_c3 : Bool × ℕ × List W :=
  (cand 3 ((pairs inputs).getD 8 (0, 0, [])).1 ((pairs inputs).getD 8 (0, 0, [])).2.1 ((pairs inputs).getD 8 (0, 0, [])).2.2).getD 3 (false, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_8_o3 : optimized 7 part_8_c3.2.1 part_8_c3.2.2 = false := by
  decide +kernel

def part_8_c7 : Bool × ℕ × List W :=
  (cand 3 ((pairs inputs).getD 8 (0, 0, [])).1 ((pairs inputs).getD 8 (0, 0, [])).2.1 ((pairs inputs).getD 8 (0, 0, [])).2.2).getD 7 (false, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_8_o7 : optimized 7 part_8_c7.2.1 part_8_c7.2.2 = false := by
  decide +kernel

def part_8_c11 : Bool × ℕ × List W :=
  (cand 3 ((pairs inputs).getD 8 (0, 0, [])).1 ((pairs inputs).getD 8 (0, 0, [])).2.1 ((pairs inputs).getD 8 (0, 0, [])).2.2).getD 11 (false, 0, [])

def part_8_o11_n0 : W × W × List W := (pairs part_8_c11.2.2).getD 0 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_8_o11_d0 : dispatch part_8_c11.2.1 (optimized 6) (part_8_o11_n0).1 (part_8_o11_n0).2.1 (part_8_o11_n0).2.2 = false := by
  decide +kernel

def part_8_o11_n1 : W × W × List W := (pairs part_8_c11.2.2).getD 1 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_8_o11_d1 : dispatch part_8_c11.2.1 (optimized 6) (part_8_o11_n1).1 (part_8_o11_n1).2.1 (part_8_o11_n1).2.2 = false := by
  decide +kernel

def part_8_o11_n2 : W × W × List W := (pairs part_8_c11.2.2).getD 2 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_8_o11_d2 : dispatch part_8_c11.2.1 (optimized 6) (part_8_o11_n2).1 (part_8_o11_n2).2.1 (part_8_o11_n2).2.2 = false := by
  decide +kernel

def part_8_o11_n3 : W × W × List W := (pairs part_8_c11.2.2).getD 3 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_8_o11_d3 : dispatch part_8_c11.2.1 (optimized 6) (part_8_o11_n3).1 (part_8_o11_n3).2.1 (part_8_o11_n3).2.2 = false := by
  decide +kernel

def part_8_o11_n4 : W × W × List W := (pairs part_8_c11.2.2).getD 4 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_8_o11_d4 : dispatch part_8_c11.2.1 (optimized 6) (part_8_o11_n4).1 (part_8_o11_n4).2.1 (part_8_o11_n4).2.2 = false := by
  decide +kernel

def part_8_o11_n5 : W × W × List W := (pairs part_8_c11.2.2).getD 5 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_8_o11_d5 : dispatch part_8_c11.2.1 (optimized 6) (part_8_o11_n5).1 (part_8_o11_n5).2.1 (part_8_o11_n5).2.2 = false := by
  decide +kernel

def part_8_o11_n6 : W × W × List W := (pairs part_8_c11.2.2).getD 6 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_8_o11_d6 : dispatch part_8_c11.2.1 (optimized 6) (part_8_o11_n6).1 (part_8_o11_n6).2.1 (part_8_o11_n6).2.2 = false := by
  decide +kernel

def part_8_o11_n7 : W × W × List W := (pairs part_8_c11.2.2).getD 7 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_8_o11_d7 : dispatch part_8_c11.2.1 (optimized 6) (part_8_o11_n7).1 (part_8_o11_n7).2.1 (part_8_o11_n7).2.2 = false := by
  decide +kernel

def part_8_o11_n8 : W × W × List W := (pairs part_8_c11.2.2).getD 8 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_8_o11_d8 : dispatch part_8_c11.2.1 (optimized 6) (part_8_o11_n8).1 (part_8_o11_n8).2.1 (part_8_o11_n8).2.2 = false := by
  decide +kernel

def part_8_o11_n9 : W × W × List W := (pairs part_8_c11.2.2).getD 9 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_8_o11_d9 : dispatch part_8_c11.2.1 (optimized 6) (part_8_o11_n9).1 (part_8_o11_n9).2.1 (part_8_o11_n9).2.2 = false := by
  decide +kernel

def part_8_o11_n10 : W × W × List W := (pairs part_8_c11.2.2).getD 10 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_8_o11_d10 : dispatch part_8_c11.2.1 (optimized 6) (part_8_o11_n10).1 (part_8_o11_n10).2.1 (part_8_o11_n10).2.2 = false := by
  decide +kernel

def part_8_o11_n11 : W × W × List W := (pairs part_8_c11.2.2).getD 11 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_8_o11_d11 : dispatch part_8_c11.2.1 (optimized 6) (part_8_o11_n11).1 (part_8_o11_n11).2.1 (part_8_o11_n11).2.2 = false := by
  decide +kernel

def part_8_o11_n12 : W × W × List W := (pairs part_8_c11.2.2).getD 12 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_8_o11_d12 : dispatch part_8_c11.2.1 (optimized 6) (part_8_o11_n12).1 (part_8_o11_n12).2.1 (part_8_o11_n12).2.2 = false := by
  decide +kernel

def part_8_o11_n13 : W × W × List W := (pairs part_8_c11.2.2).getD 13 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_8_o11_d13 : dispatch part_8_c11.2.1 (optimized 6) (part_8_o11_n13).1 (part_8_o11_n13).2.1 (part_8_o11_n13).2.2 = false := by
  decide +kernel

def part_8_o11_n14 : W × W × List W := (pairs part_8_c11.2.2).getD 14 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_8_o11_d14 : dispatch part_8_c11.2.1 (optimized 6) (part_8_o11_n14).1 (part_8_o11_n14).2.1 (part_8_o11_n14).2.2 = false := by
  decide +kernel

def part_8_o11_n15 : W × W × List W := (pairs part_8_c11.2.2).getD 15 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_8_o11_d15 : dispatch part_8_c11.2.1 (optimized 6) (part_8_o11_n15).1 (part_8_o11_n15).2.1 (part_8_o11_n15).2.2 = false := by
  decide +kernel

def part_8_o11_n16 : W × W × List W := (pairs part_8_c11.2.2).getD 16 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_8_o11_d16 : dispatch part_8_c11.2.1 (optimized 6) (part_8_o11_n16).1 (part_8_o11_n16).2.1 (part_8_o11_n16).2.2 = false := by
  decide +kernel

def part_8_o11_n17 : W × W × List W := (pairs part_8_c11.2.2).getD 17 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_8_o11_d17 : dispatch part_8_c11.2.1 (optimized 6) (part_8_o11_n17).1 (part_8_o11_n17).2.1 (part_8_o11_n17).2.2 = false := by
  decide +kernel

def part_8_o11_n18 : W × W × List W := (pairs part_8_c11.2.2).getD 18 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_8_o11_d18 : dispatch part_8_c11.2.1 (optimized 6) (part_8_o11_n18).1 (part_8_o11_n18).2.1 (part_8_o11_n18).2.2 = false := by
  decide +kernel

def part_8_o11_n19 : W × W × List W := (pairs part_8_c11.2.2).getD 19 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_8_o11_d19 : dispatch part_8_c11.2.1 (optimized 6) (part_8_o11_n19).1 (part_8_o11_n19).2.1 (part_8_o11_n19).2.2 = false := by
  decide +kernel

def part_8_o11_n20 : W × W × List W := (pairs part_8_c11.2.2).getD 20 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_8_o11_d20 : dispatch part_8_c11.2.1 (optimized 6) (part_8_o11_n20).1 (part_8_o11_n20).2.1 (part_8_o11_n20).2.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem part_8_o11 : optimized 7 part_8_c11.2.1 part_8_c11.2.2 = false :=
  optimized_of_parts 6 part_8_c11.2.1 21 part_8_c11.2.2 (by decide +kernel) (by decide +kernel) (fun j hj => match j, hj with
    | 0, _ => part_8_o11_d0
    | 1, _ => part_8_o11_d1
    | 2, _ => part_8_o11_d2
    | 3, _ => part_8_o11_d3
    | 4, _ => part_8_o11_d4
    | 5, _ => part_8_o11_d5
    | 6, _ => part_8_o11_d6
    | 7, _ => part_8_o11_d7
    | 8, _ => part_8_o11_d8
    | 9, _ => part_8_o11_d9
    | 10, _ => part_8_o11_d10
    | 11, _ => part_8_o11_d11
    | 12, _ => part_8_o11_d12
    | 13, _ => part_8_o11_d13
    | 14, _ => part_8_o11_d14
    | 15, _ => part_8_o11_d15
    | 16, _ => part_8_o11_d16
    | 17, _ => part_8_o11_d17
    | 18, _ => part_8_o11_d18
    | 19, _ => part_8_o11_d19
    | 20, _ => part_8_o11_d20
    | j + 21, h => absurd h (by omega))

def part_8_c15 : Bool × ℕ × List W :=
  (cand 3 ((pairs inputs).getD 8 (0, 0, [])).1 ((pairs inputs).getD 8 (0, 0, [])).2.1 ((pairs inputs).getD 8 (0, 0, [])).2.2).getD 15 (false, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_8_o15 : optimized 7 part_8_c15.2.1 part_8_c15.2.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem part_8 : dispatch 3 (optimized 7) ((pairs inputs).getD 8 (0, 0, [])).1 ((pairs inputs).getD 8 (0, 0, [])).2.1 ((pairs inputs).getD 8 (0, 0, [])).2.2 = false :=
  cand_of_idx 3 (optimized 7) ((pairs inputs).getD 8 (0, 0, [])).1 ((pairs inputs).getD 8 (0, 0, [])).2.1 ((pairs inputs).getD 8 (0, 0, [])).2.2 (fun i hi => match i, hi with
    | 0, _ => fun hc => absurd hc (by decide +kernel)
    | 1, _ => fun hc => absurd hc (by decide +kernel)
    | 2, _ => fun hc => absurd hc (by decide +kernel)
    | 3, _ => fun _ => part_8_o3
    | 4, _ => fun hc => absurd hc (by decide +kernel)
    | 5, _ => fun hc => absurd hc (by decide +kernel)
    | 6, _ => fun hc => absurd hc (by decide +kernel)
    | 7, _ => fun _ => part_8_o7
    | 8, _ => fun hc => absurd hc (by decide +kernel)
    | 9, _ => fun hc => absurd hc (by decide +kernel)
    | 10, _ => fun hc => absurd hc (by decide +kernel)
    | 11, _ => fun _ => part_8_o11
    | 12, _ => fun hc => absurd hc (by decide +kernel)
    | 13, _ => fun hc => absurd hc (by decide +kernel)
    | 14, _ => fun hc => absurd hc (by decide +kernel)
    | 15, _ => fun _ => part_8_o15
    | i + 16, h => absurd h (by omega))

def part_9_c3 : Bool × ℕ × List W :=
  (cand 3 ((pairs inputs).getD 9 (0, 0, [])).1 ((pairs inputs).getD 9 (0, 0, [])).2.1 ((pairs inputs).getD 9 (0, 0, [])).2.2).getD 3 (false, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_9_o3 : optimized 7 part_9_c3.2.1 part_9_c3.2.2 = false := by
  decide +kernel

def part_9_c7 : Bool × ℕ × List W :=
  (cand 3 ((pairs inputs).getD 9 (0, 0, [])).1 ((pairs inputs).getD 9 (0, 0, [])).2.1 ((pairs inputs).getD 9 (0, 0, [])).2.2).getD 7 (false, 0, [])

def part_9_o7_n0 : W × W × List W := (pairs part_9_c7.2.2).getD 0 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_9_o7_d0 : dispatch part_9_c7.2.1 (optimized 6) (part_9_o7_n0).1 (part_9_o7_n0).2.1 (part_9_o7_n0).2.2 = false := by
  decide +kernel

def part_9_o7_n1 : W × W × List W := (pairs part_9_c7.2.2).getD 1 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_9_o7_d1 : dispatch part_9_c7.2.1 (optimized 6) (part_9_o7_n1).1 (part_9_o7_n1).2.1 (part_9_o7_n1).2.2 = false := by
  decide +kernel

def part_9_o7_n2 : W × W × List W := (pairs part_9_c7.2.2).getD 2 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_9_o7_d2 : dispatch part_9_c7.2.1 (optimized 6) (part_9_o7_n2).1 (part_9_o7_n2).2.1 (part_9_o7_n2).2.2 = false := by
  decide +kernel

def part_9_o7_n3 : W × W × List W := (pairs part_9_c7.2.2).getD 3 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_9_o7_d3 : dispatch part_9_c7.2.1 (optimized 6) (part_9_o7_n3).1 (part_9_o7_n3).2.1 (part_9_o7_n3).2.2 = false := by
  decide +kernel

def part_9_o7_n4 : W × W × List W := (pairs part_9_c7.2.2).getD 4 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_9_o7_d4 : dispatch part_9_c7.2.1 (optimized 6) (part_9_o7_n4).1 (part_9_o7_n4).2.1 (part_9_o7_n4).2.2 = false := by
  decide +kernel

def part_9_o7_n5 : W × W × List W := (pairs part_9_c7.2.2).getD 5 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_9_o7_d5 : dispatch part_9_c7.2.1 (optimized 6) (part_9_o7_n5).1 (part_9_o7_n5).2.1 (part_9_o7_n5).2.2 = false := by
  decide +kernel

def part_9_o7_n6 : W × W × List W := (pairs part_9_c7.2.2).getD 6 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_9_o7_d6 : dispatch part_9_c7.2.1 (optimized 6) (part_9_o7_n6).1 (part_9_o7_n6).2.1 (part_9_o7_n6).2.2 = false := by
  decide +kernel

def part_9_o7_n7 : W × W × List W := (pairs part_9_c7.2.2).getD 7 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_9_o7_d7 : dispatch part_9_c7.2.1 (optimized 6) (part_9_o7_n7).1 (part_9_o7_n7).2.1 (part_9_o7_n7).2.2 = false := by
  decide +kernel

def part_9_o7_n8 : W × W × List W := (pairs part_9_c7.2.2).getD 8 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_9_o7_d8 : dispatch part_9_c7.2.1 (optimized 6) (part_9_o7_n8).1 (part_9_o7_n8).2.1 (part_9_o7_n8).2.2 = false := by
  decide +kernel

def part_9_o7_n9 : W × W × List W := (pairs part_9_c7.2.2).getD 9 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_9_o7_d9 : dispatch part_9_c7.2.1 (optimized 6) (part_9_o7_n9).1 (part_9_o7_n9).2.1 (part_9_o7_n9).2.2 = false := by
  decide +kernel

def part_9_o7_n10 : W × W × List W := (pairs part_9_c7.2.2).getD 10 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_9_o7_d10 : dispatch part_9_c7.2.1 (optimized 6) (part_9_o7_n10).1 (part_9_o7_n10).2.1 (part_9_o7_n10).2.2 = false := by
  decide +kernel

def part_9_o7_n11 : W × W × List W := (pairs part_9_c7.2.2).getD 11 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_9_o7_d11 : dispatch part_9_c7.2.1 (optimized 6) (part_9_o7_n11).1 (part_9_o7_n11).2.1 (part_9_o7_n11).2.2 = false := by
  decide +kernel

def part_9_o7_n12 : W × W × List W := (pairs part_9_c7.2.2).getD 12 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_9_o7_d12 : dispatch part_9_c7.2.1 (optimized 6) (part_9_o7_n12).1 (part_9_o7_n12).2.1 (part_9_o7_n12).2.2 = false := by
  decide +kernel

def part_9_o7_n13 : W × W × List W := (pairs part_9_c7.2.2).getD 13 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_9_o7_d13 : dispatch part_9_c7.2.1 (optimized 6) (part_9_o7_n13).1 (part_9_o7_n13).2.1 (part_9_o7_n13).2.2 = false := by
  decide +kernel

def part_9_o7_n14 : W × W × List W := (pairs part_9_c7.2.2).getD 14 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_9_o7_d14 : dispatch part_9_c7.2.1 (optimized 6) (part_9_o7_n14).1 (part_9_o7_n14).2.1 (part_9_o7_n14).2.2 = false := by
  decide +kernel

def part_9_o7_n15 : W × W × List W := (pairs part_9_c7.2.2).getD 15 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_9_o7_d15 : dispatch part_9_c7.2.1 (optimized 6) (part_9_o7_n15).1 (part_9_o7_n15).2.1 (part_9_o7_n15).2.2 = false := by
  decide +kernel

def part_9_o7_n16 : W × W × List W := (pairs part_9_c7.2.2).getD 16 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_9_o7_d16 : dispatch part_9_c7.2.1 (optimized 6) (part_9_o7_n16).1 (part_9_o7_n16).2.1 (part_9_o7_n16).2.2 = false := by
  decide +kernel

def part_9_o7_n17 : W × W × List W := (pairs part_9_c7.2.2).getD 17 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_9_o7_d17 : dispatch part_9_c7.2.1 (optimized 6) (part_9_o7_n17).1 (part_9_o7_n17).2.1 (part_9_o7_n17).2.2 = false := by
  decide +kernel

def part_9_o7_n18 : W × W × List W := (pairs part_9_c7.2.2).getD 18 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_9_o7_d18 : dispatch part_9_c7.2.1 (optimized 6) (part_9_o7_n18).1 (part_9_o7_n18).2.1 (part_9_o7_n18).2.2 = false := by
  decide +kernel

def part_9_o7_n19 : W × W × List W := (pairs part_9_c7.2.2).getD 19 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_9_o7_d19 : dispatch part_9_c7.2.1 (optimized 6) (part_9_o7_n19).1 (part_9_o7_n19).2.1 (part_9_o7_n19).2.2 = false := by
  decide +kernel

def part_9_o7_n20 : W × W × List W := (pairs part_9_c7.2.2).getD 20 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_9_o7_d20 : dispatch part_9_c7.2.1 (optimized 6) (part_9_o7_n20).1 (part_9_o7_n20).2.1 (part_9_o7_n20).2.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem part_9_o7 : optimized 7 part_9_c7.2.1 part_9_c7.2.2 = false :=
  optimized_of_parts 6 part_9_c7.2.1 21 part_9_c7.2.2 (by decide +kernel) (by decide +kernel) (fun j hj => match j, hj with
    | 0, _ => part_9_o7_d0
    | 1, _ => part_9_o7_d1
    | 2, _ => part_9_o7_d2
    | 3, _ => part_9_o7_d3
    | 4, _ => part_9_o7_d4
    | 5, _ => part_9_o7_d5
    | 6, _ => part_9_o7_d6
    | 7, _ => part_9_o7_d7
    | 8, _ => part_9_o7_d8
    | 9, _ => part_9_o7_d9
    | 10, _ => part_9_o7_d10
    | 11, _ => part_9_o7_d11
    | 12, _ => part_9_o7_d12
    | 13, _ => part_9_o7_d13
    | 14, _ => part_9_o7_d14
    | 15, _ => part_9_o7_d15
    | 16, _ => part_9_o7_d16
    | 17, _ => part_9_o7_d17
    | 18, _ => part_9_o7_d18
    | 19, _ => part_9_o7_d19
    | 20, _ => part_9_o7_d20
    | j + 21, h => absurd h (by omega))

def part_9_c11 : Bool × ℕ × List W :=
  (cand 3 ((pairs inputs).getD 9 (0, 0, [])).1 ((pairs inputs).getD 9 (0, 0, [])).2.1 ((pairs inputs).getD 9 (0, 0, [])).2.2).getD 11 (false, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_9_o11 : optimized 7 part_9_c11.2.1 part_9_c11.2.2 = false := by
  decide +kernel

def part_9_c15 : Bool × ℕ × List W :=
  (cand 3 ((pairs inputs).getD 9 (0, 0, [])).1 ((pairs inputs).getD 9 (0, 0, [])).2.1 ((pairs inputs).getD 9 (0, 0, [])).2.2).getD 15 (false, 0, [])

def part_9_o15_n0 : W × W × List W := (pairs part_9_c15.2.2).getD 0 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_9_o15_d0 : dispatch part_9_c15.2.1 (optimized 6) (part_9_o15_n0).1 (part_9_o15_n0).2.1 (part_9_o15_n0).2.2 = false := by
  decide +kernel

def part_9_o15_n1 : W × W × List W := (pairs part_9_c15.2.2).getD 1 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_9_o15_d1 : dispatch part_9_c15.2.1 (optimized 6) (part_9_o15_n1).1 (part_9_o15_n1).2.1 (part_9_o15_n1).2.2 = false := by
  decide +kernel

def part_9_o15_n2 : W × W × List W := (pairs part_9_c15.2.2).getD 2 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_9_o15_d2 : dispatch part_9_c15.2.1 (optimized 6) (part_9_o15_n2).1 (part_9_o15_n2).2.1 (part_9_o15_n2).2.2 = false := by
  decide +kernel

def part_9_o15_n3 : W × W × List W := (pairs part_9_c15.2.2).getD 3 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_9_o15_d3 : dispatch part_9_c15.2.1 (optimized 6) (part_9_o15_n3).1 (part_9_o15_n3).2.1 (part_9_o15_n3).2.2 = false := by
  decide +kernel

def part_9_o15_n4 : W × W × List W := (pairs part_9_c15.2.2).getD 4 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_9_o15_d4 : dispatch part_9_c15.2.1 (optimized 6) (part_9_o15_n4).1 (part_9_o15_n4).2.1 (part_9_o15_n4).2.2 = false := by
  decide +kernel

def part_9_o15_n5 : W × W × List W := (pairs part_9_c15.2.2).getD 5 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_9_o15_d5 : dispatch part_9_c15.2.1 (optimized 6) (part_9_o15_n5).1 (part_9_o15_n5).2.1 (part_9_o15_n5).2.2 = false := by
  decide +kernel

def part_9_o15_n6 : W × W × List W := (pairs part_9_c15.2.2).getD 6 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_9_o15_d6 : dispatch part_9_c15.2.1 (optimized 6) (part_9_o15_n6).1 (part_9_o15_n6).2.1 (part_9_o15_n6).2.2 = false := by
  decide +kernel

def part_9_o15_n7 : W × W × List W := (pairs part_9_c15.2.2).getD 7 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_9_o15_d7 : dispatch part_9_c15.2.1 (optimized 6) (part_9_o15_n7).1 (part_9_o15_n7).2.1 (part_9_o15_n7).2.2 = false := by
  decide +kernel

def part_9_o15_n8 : W × W × List W := (pairs part_9_c15.2.2).getD 8 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_9_o15_d8 : dispatch part_9_c15.2.1 (optimized 6) (part_9_o15_n8).1 (part_9_o15_n8).2.1 (part_9_o15_n8).2.2 = false := by
  decide +kernel

def part_9_o15_n9 : W × W × List W := (pairs part_9_c15.2.2).getD 9 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_9_o15_d9 : dispatch part_9_c15.2.1 (optimized 6) (part_9_o15_n9).1 (part_9_o15_n9).2.1 (part_9_o15_n9).2.2 = false := by
  decide +kernel

def part_9_o15_n10 : W × W × List W := (pairs part_9_c15.2.2).getD 10 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_9_o15_d10 : dispatch part_9_c15.2.1 (optimized 6) (part_9_o15_n10).1 (part_9_o15_n10).2.1 (part_9_o15_n10).2.2 = false := by
  decide +kernel

def part_9_o15_n11 : W × W × List W := (pairs part_9_c15.2.2).getD 11 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_9_o15_d11 : dispatch part_9_c15.2.1 (optimized 6) (part_9_o15_n11).1 (part_9_o15_n11).2.1 (part_9_o15_n11).2.2 = false := by
  decide +kernel

def part_9_o15_n12 : W × W × List W := (pairs part_9_c15.2.2).getD 12 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_9_o15_d12 : dispatch part_9_c15.2.1 (optimized 6) (part_9_o15_n12).1 (part_9_o15_n12).2.1 (part_9_o15_n12).2.2 = false := by
  decide +kernel

def part_9_o15_n13 : W × W × List W := (pairs part_9_c15.2.2).getD 13 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_9_o15_d13 : dispatch part_9_c15.2.1 (optimized 6) (part_9_o15_n13).1 (part_9_o15_n13).2.1 (part_9_o15_n13).2.2 = false := by
  decide +kernel

def part_9_o15_n14 : W × W × List W := (pairs part_9_c15.2.2).getD 14 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_9_o15_d14 : dispatch part_9_c15.2.1 (optimized 6) (part_9_o15_n14).1 (part_9_o15_n14).2.1 (part_9_o15_n14).2.2 = false := by
  decide +kernel

def part_9_o15_n15 : W × W × List W := (pairs part_9_c15.2.2).getD 15 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_9_o15_d15 : dispatch part_9_c15.2.1 (optimized 6) (part_9_o15_n15).1 (part_9_o15_n15).2.1 (part_9_o15_n15).2.2 = false := by
  decide +kernel

def part_9_o15_n16 : W × W × List W := (pairs part_9_c15.2.2).getD 16 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_9_o15_d16 : dispatch part_9_c15.2.1 (optimized 6) (part_9_o15_n16).1 (part_9_o15_n16).2.1 (part_9_o15_n16).2.2 = false := by
  decide +kernel

def part_9_o15_n17 : W × W × List W := (pairs part_9_c15.2.2).getD 17 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_9_o15_d17 : dispatch part_9_c15.2.1 (optimized 6) (part_9_o15_n17).1 (part_9_o15_n17).2.1 (part_9_o15_n17).2.2 = false := by
  decide +kernel

def part_9_o15_n18 : W × W × List W := (pairs part_9_c15.2.2).getD 18 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_9_o15_d18 : dispatch part_9_c15.2.1 (optimized 6) (part_9_o15_n18).1 (part_9_o15_n18).2.1 (part_9_o15_n18).2.2 = false := by
  decide +kernel

def part_9_o15_n19 : W × W × List W := (pairs part_9_c15.2.2).getD 19 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_9_o15_d19 : dispatch part_9_c15.2.1 (optimized 6) (part_9_o15_n19).1 (part_9_o15_n19).2.1 (part_9_o15_n19).2.2 = false := by
  decide +kernel

def part_9_o15_n20 : W × W × List W := (pairs part_9_c15.2.2).getD 20 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_9_o15_d20 : dispatch part_9_c15.2.1 (optimized 6) (part_9_o15_n20).1 (part_9_o15_n20).2.1 (part_9_o15_n20).2.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem part_9_o15 : optimized 7 part_9_c15.2.1 part_9_c15.2.2 = false :=
  optimized_of_parts 6 part_9_c15.2.1 21 part_9_c15.2.2 (by decide +kernel) (by decide +kernel) (fun j hj => match j, hj with
    | 0, _ => part_9_o15_d0
    | 1, _ => part_9_o15_d1
    | 2, _ => part_9_o15_d2
    | 3, _ => part_9_o15_d3
    | 4, _ => part_9_o15_d4
    | 5, _ => part_9_o15_d5
    | 6, _ => part_9_o15_d6
    | 7, _ => part_9_o15_d7
    | 8, _ => part_9_o15_d8
    | 9, _ => part_9_o15_d9
    | 10, _ => part_9_o15_d10
    | 11, _ => part_9_o15_d11
    | 12, _ => part_9_o15_d12
    | 13, _ => part_9_o15_d13
    | 14, _ => part_9_o15_d14
    | 15, _ => part_9_o15_d15
    | 16, _ => part_9_o15_d16
    | 17, _ => part_9_o15_d17
    | 18, _ => part_9_o15_d18
    | 19, _ => part_9_o15_d19
    | 20, _ => part_9_o15_d20
    | j + 21, h => absurd h (by omega))

set_option maxRecDepth 32000 in
theorem part_9 : dispatch 3 (optimized 7) ((pairs inputs).getD 9 (0, 0, [])).1 ((pairs inputs).getD 9 (0, 0, [])).2.1 ((pairs inputs).getD 9 (0, 0, [])).2.2 = false :=
  cand_of_idx 3 (optimized 7) ((pairs inputs).getD 9 (0, 0, [])).1 ((pairs inputs).getD 9 (0, 0, [])).2.1 ((pairs inputs).getD 9 (0, 0, [])).2.2 (fun i hi => match i, hi with
    | 0, _ => fun hc => absurd hc (by decide +kernel)
    | 1, _ => fun hc => absurd hc (by decide +kernel)
    | 2, _ => fun hc => absurd hc (by decide +kernel)
    | 3, _ => fun _ => part_9_o3
    | 4, _ => fun hc => absurd hc (by decide +kernel)
    | 5, _ => fun hc => absurd hc (by decide +kernel)
    | 6, _ => fun hc => absurd hc (by decide +kernel)
    | 7, _ => fun _ => part_9_o7
    | 8, _ => fun hc => absurd hc (by decide +kernel)
    | 9, _ => fun hc => absurd hc (by decide +kernel)
    | 10, _ => fun hc => absurd hc (by decide +kernel)
    | 11, _ => fun _ => part_9_o11
    | 12, _ => fun hc => absurd hc (by decide +kernel)
    | 13, _ => fun hc => absurd hc (by decide +kernel)
    | 14, _ => fun hc => absurd hc (by decide +kernel)
    | 15, _ => fun _ => part_9_o15
    | i + 16, h => absurd h (by omega))

def part_10_c3 : Bool × ℕ × List W :=
  (cand 3 ((pairs inputs).getD 10 (0, 0, [])).1 ((pairs inputs).getD 10 (0, 0, [])).2.1 ((pairs inputs).getD 10 (0, 0, [])).2.2).getD 3 (false, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_10_o3 : optimized 7 part_10_c3.2.1 part_10_c3.2.2 = false := by
  decide +kernel

def part_10_c7 : Bool × ℕ × List W :=
  (cand 3 ((pairs inputs).getD 10 (0, 0, [])).1 ((pairs inputs).getD 10 (0, 0, [])).2.1 ((pairs inputs).getD 10 (0, 0, [])).2.2).getD 7 (false, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_10_o7 : optimized 7 part_10_c7.2.1 part_10_c7.2.2 = false := by
  decide +kernel

def part_10_c11 : Bool × ℕ × List W :=
  (cand 3 ((pairs inputs).getD 10 (0, 0, [])).1 ((pairs inputs).getD 10 (0, 0, [])).2.1 ((pairs inputs).getD 10 (0, 0, [])).2.2).getD 11 (false, 0, [])

def part_10_o11_n0 : W × W × List W := (pairs part_10_c11.2.2).getD 0 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_10_o11_d0 : dispatch part_10_c11.2.1 (optimized 6) (part_10_o11_n0).1 (part_10_o11_n0).2.1 (part_10_o11_n0).2.2 = false := by
  decide +kernel

def part_10_o11_n1 : W × W × List W := (pairs part_10_c11.2.2).getD 1 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_10_o11_d1 : dispatch part_10_c11.2.1 (optimized 6) (part_10_o11_n1).1 (part_10_o11_n1).2.1 (part_10_o11_n1).2.2 = false := by
  decide +kernel

def part_10_o11_n2 : W × W × List W := (pairs part_10_c11.2.2).getD 2 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_10_o11_d2 : dispatch part_10_c11.2.1 (optimized 6) (part_10_o11_n2).1 (part_10_o11_n2).2.1 (part_10_o11_n2).2.2 = false := by
  decide +kernel

def part_10_o11_n3 : W × W × List W := (pairs part_10_c11.2.2).getD 3 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_10_o11_d3 : dispatch part_10_c11.2.1 (optimized 6) (part_10_o11_n3).1 (part_10_o11_n3).2.1 (part_10_o11_n3).2.2 = false := by
  decide +kernel

def part_10_o11_n4 : W × W × List W := (pairs part_10_c11.2.2).getD 4 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_10_o11_d4 : dispatch part_10_c11.2.1 (optimized 6) (part_10_o11_n4).1 (part_10_o11_n4).2.1 (part_10_o11_n4).2.2 = false := by
  decide +kernel

def part_10_o11_n5 : W × W × List W := (pairs part_10_c11.2.2).getD 5 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_10_o11_d5 : dispatch part_10_c11.2.1 (optimized 6) (part_10_o11_n5).1 (part_10_o11_n5).2.1 (part_10_o11_n5).2.2 = false := by
  decide +kernel

def part_10_o11_n6 : W × W × List W := (pairs part_10_c11.2.2).getD 6 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_10_o11_d6 : dispatch part_10_c11.2.1 (optimized 6) (part_10_o11_n6).1 (part_10_o11_n6).2.1 (part_10_o11_n6).2.2 = false := by
  decide +kernel

def part_10_o11_n7 : W × W × List W := (pairs part_10_c11.2.2).getD 7 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_10_o11_d7 : dispatch part_10_c11.2.1 (optimized 6) (part_10_o11_n7).1 (part_10_o11_n7).2.1 (part_10_o11_n7).2.2 = false := by
  decide +kernel

def part_10_o11_n8 : W × W × List W := (pairs part_10_c11.2.2).getD 8 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_10_o11_d8 : dispatch part_10_c11.2.1 (optimized 6) (part_10_o11_n8).1 (part_10_o11_n8).2.1 (part_10_o11_n8).2.2 = false := by
  decide +kernel

def part_10_o11_n9 : W × W × List W := (pairs part_10_c11.2.2).getD 9 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_10_o11_d9 : dispatch part_10_c11.2.1 (optimized 6) (part_10_o11_n9).1 (part_10_o11_n9).2.1 (part_10_o11_n9).2.2 = false := by
  decide +kernel

def part_10_o11_n10 : W × W × List W := (pairs part_10_c11.2.2).getD 10 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_10_o11_d10 : dispatch part_10_c11.2.1 (optimized 6) (part_10_o11_n10).1 (part_10_o11_n10).2.1 (part_10_o11_n10).2.2 = false := by
  decide +kernel

def part_10_o11_n11 : W × W × List W := (pairs part_10_c11.2.2).getD 11 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_10_o11_d11 : dispatch part_10_c11.2.1 (optimized 6) (part_10_o11_n11).1 (part_10_o11_n11).2.1 (part_10_o11_n11).2.2 = false := by
  decide +kernel

def part_10_o11_n12 : W × W × List W := (pairs part_10_c11.2.2).getD 12 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_10_o11_d12 : dispatch part_10_c11.2.1 (optimized 6) (part_10_o11_n12).1 (part_10_o11_n12).2.1 (part_10_o11_n12).2.2 = false := by
  decide +kernel

def part_10_o11_n13 : W × W × List W := (pairs part_10_c11.2.2).getD 13 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_10_o11_d13 : dispatch part_10_c11.2.1 (optimized 6) (part_10_o11_n13).1 (part_10_o11_n13).2.1 (part_10_o11_n13).2.2 = false := by
  decide +kernel

def part_10_o11_n14 : W × W × List W := (pairs part_10_c11.2.2).getD 14 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_10_o11_d14 : dispatch part_10_c11.2.1 (optimized 6) (part_10_o11_n14).1 (part_10_o11_n14).2.1 (part_10_o11_n14).2.2 = false := by
  decide +kernel

def part_10_o11_n15 : W × W × List W := (pairs part_10_c11.2.2).getD 15 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_10_o11_d15 : dispatch part_10_c11.2.1 (optimized 6) (part_10_o11_n15).1 (part_10_o11_n15).2.1 (part_10_o11_n15).2.2 = false := by
  decide +kernel

def part_10_o11_n16 : W × W × List W := (pairs part_10_c11.2.2).getD 16 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_10_o11_d16 : dispatch part_10_c11.2.1 (optimized 6) (part_10_o11_n16).1 (part_10_o11_n16).2.1 (part_10_o11_n16).2.2 = false := by
  decide +kernel

def part_10_o11_n17 : W × W × List W := (pairs part_10_c11.2.2).getD 17 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_10_o11_d17 : dispatch part_10_c11.2.1 (optimized 6) (part_10_o11_n17).1 (part_10_o11_n17).2.1 (part_10_o11_n17).2.2 = false := by
  decide +kernel

def part_10_o11_n18 : W × W × List W := (pairs part_10_c11.2.2).getD 18 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_10_o11_d18 : dispatch part_10_c11.2.1 (optimized 6) (part_10_o11_n18).1 (part_10_o11_n18).2.1 (part_10_o11_n18).2.2 = false := by
  decide +kernel

def part_10_o11_n19 : W × W × List W := (pairs part_10_c11.2.2).getD 19 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_10_o11_d19 : dispatch part_10_c11.2.1 (optimized 6) (part_10_o11_n19).1 (part_10_o11_n19).2.1 (part_10_o11_n19).2.2 = false := by
  decide +kernel

def part_10_o11_n20 : W × W × List W := (pairs part_10_c11.2.2).getD 20 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_10_o11_d20 : dispatch part_10_c11.2.1 (optimized 6) (part_10_o11_n20).1 (part_10_o11_n20).2.1 (part_10_o11_n20).2.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem part_10_o11 : optimized 7 part_10_c11.2.1 part_10_c11.2.2 = false :=
  optimized_of_parts 6 part_10_c11.2.1 21 part_10_c11.2.2 (by decide +kernel) (by decide +kernel) (fun j hj => match j, hj with
    | 0, _ => part_10_o11_d0
    | 1, _ => part_10_o11_d1
    | 2, _ => part_10_o11_d2
    | 3, _ => part_10_o11_d3
    | 4, _ => part_10_o11_d4
    | 5, _ => part_10_o11_d5
    | 6, _ => part_10_o11_d6
    | 7, _ => part_10_o11_d7
    | 8, _ => part_10_o11_d8
    | 9, _ => part_10_o11_d9
    | 10, _ => part_10_o11_d10
    | 11, _ => part_10_o11_d11
    | 12, _ => part_10_o11_d12
    | 13, _ => part_10_o11_d13
    | 14, _ => part_10_o11_d14
    | 15, _ => part_10_o11_d15
    | 16, _ => part_10_o11_d16
    | 17, _ => part_10_o11_d17
    | 18, _ => part_10_o11_d18
    | 19, _ => part_10_o11_d19
    | 20, _ => part_10_o11_d20
    | j + 21, h => absurd h (by omega))

def part_10_c15 : Bool × ℕ × List W :=
  (cand 3 ((pairs inputs).getD 10 (0, 0, [])).1 ((pairs inputs).getD 10 (0, 0, [])).2.1 ((pairs inputs).getD 10 (0, 0, [])).2.2).getD 15 (false, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_10_o15 : optimized 7 part_10_c15.2.1 part_10_c15.2.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem part_10 : dispatch 3 (optimized 7) ((pairs inputs).getD 10 (0, 0, [])).1 ((pairs inputs).getD 10 (0, 0, [])).2.1 ((pairs inputs).getD 10 (0, 0, [])).2.2 = false :=
  cand_of_idx 3 (optimized 7) ((pairs inputs).getD 10 (0, 0, [])).1 ((pairs inputs).getD 10 (0, 0, [])).2.1 ((pairs inputs).getD 10 (0, 0, [])).2.2 (fun i hi => match i, hi with
    | 0, _ => fun hc => absurd hc (by decide +kernel)
    | 1, _ => fun hc => absurd hc (by decide +kernel)
    | 2, _ => fun hc => absurd hc (by decide +kernel)
    | 3, _ => fun _ => part_10_o3
    | 4, _ => fun hc => absurd hc (by decide +kernel)
    | 5, _ => fun hc => absurd hc (by decide +kernel)
    | 6, _ => fun hc => absurd hc (by decide +kernel)
    | 7, _ => fun _ => part_10_o7
    | 8, _ => fun hc => absurd hc (by decide +kernel)
    | 9, _ => fun hc => absurd hc (by decide +kernel)
    | 10, _ => fun hc => absurd hc (by decide +kernel)
    | 11, _ => fun _ => part_10_o11
    | 12, _ => fun hc => absurd hc (by decide +kernel)
    | 13, _ => fun hc => absurd hc (by decide +kernel)
    | 14, _ => fun hc => absurd hc (by decide +kernel)
    | 15, _ => fun _ => part_10_o15
    | i + 16, h => absurd h (by omega))

def part_11_c3 : Bool × ℕ × List W :=
  (cand 3 ((pairs inputs).getD 11 (0, 0, [])).1 ((pairs inputs).getD 11 (0, 0, [])).2.1 ((pairs inputs).getD 11 (0, 0, [])).2.2).getD 3 (false, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_11_o3 : optimized 7 part_11_c3.2.1 part_11_c3.2.2 = false := by
  decide +kernel

def part_11_c5 : Bool × ℕ × List W :=
  (cand 3 ((pairs inputs).getD 11 (0, 0, [])).1 ((pairs inputs).getD 11 (0, 0, [])).2.1 ((pairs inputs).getD 11 (0, 0, [])).2.2).getD 5 (false, 0, [])

def part_11_o5_n0 : W × W × List W := (pairs part_11_c5.2.2).getD 0 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_11_o5_d0 : dispatch part_11_c5.2.1 (optimized 6) (part_11_o5_n0).1 (part_11_o5_n0).2.1 (part_11_o5_n0).2.2 = false := by
  decide +kernel

def part_11_o5_n1 : W × W × List W := (pairs part_11_c5.2.2).getD 1 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_11_o5_d1 : dispatch part_11_c5.2.1 (optimized 6) (part_11_o5_n1).1 (part_11_o5_n1).2.1 (part_11_o5_n1).2.2 = false := by
  decide +kernel

def part_11_o5_n2 : W × W × List W := (pairs part_11_c5.2.2).getD 2 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_11_o5_d2 : dispatch part_11_c5.2.1 (optimized 6) (part_11_o5_n2).1 (part_11_o5_n2).2.1 (part_11_o5_n2).2.2 = false := by
  decide +kernel

def part_11_o5_n3 : W × W × List W := (pairs part_11_c5.2.2).getD 3 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_11_o5_d3 : dispatch part_11_c5.2.1 (optimized 6) (part_11_o5_n3).1 (part_11_o5_n3).2.1 (part_11_o5_n3).2.2 = false := by
  decide +kernel

def part_11_o5_n4 : W × W × List W := (pairs part_11_c5.2.2).getD 4 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_11_o5_d4 : dispatch part_11_c5.2.1 (optimized 6) (part_11_o5_n4).1 (part_11_o5_n4).2.1 (part_11_o5_n4).2.2 = false := by
  decide +kernel

def part_11_o5_n5 : W × W × List W := (pairs part_11_c5.2.2).getD 5 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_11_o5_d5 : dispatch part_11_c5.2.1 (optimized 6) (part_11_o5_n5).1 (part_11_o5_n5).2.1 (part_11_o5_n5).2.2 = false := by
  decide +kernel

def part_11_o5_n6 : W × W × List W := (pairs part_11_c5.2.2).getD 6 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_11_o5_d6 : dispatch part_11_c5.2.1 (optimized 6) (part_11_o5_n6).1 (part_11_o5_n6).2.1 (part_11_o5_n6).2.2 = false := by
  decide +kernel

def part_11_o5_n7 : W × W × List W := (pairs part_11_c5.2.2).getD 7 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_11_o5_d7 : dispatch part_11_c5.2.1 (optimized 6) (part_11_o5_n7).1 (part_11_o5_n7).2.1 (part_11_o5_n7).2.2 = false := by
  decide +kernel

def part_11_o5_n8 : W × W × List W := (pairs part_11_c5.2.2).getD 8 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_11_o5_d8 : dispatch part_11_c5.2.1 (optimized 6) (part_11_o5_n8).1 (part_11_o5_n8).2.1 (part_11_o5_n8).2.2 = false := by
  decide +kernel

def part_11_o5_n9 : W × W × List W := (pairs part_11_c5.2.2).getD 9 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_11_o5_d9 : dispatch part_11_c5.2.1 (optimized 6) (part_11_o5_n9).1 (part_11_o5_n9).2.1 (part_11_o5_n9).2.2 = false := by
  decide +kernel

def part_11_o5_n10 : W × W × List W := (pairs part_11_c5.2.2).getD 10 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_11_o5_d10 : dispatch part_11_c5.2.1 (optimized 6) (part_11_o5_n10).1 (part_11_o5_n10).2.1 (part_11_o5_n10).2.2 = false := by
  decide +kernel

def part_11_o5_n11 : W × W × List W := (pairs part_11_c5.2.2).getD 11 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_11_o5_d11 : dispatch part_11_c5.2.1 (optimized 6) (part_11_o5_n11).1 (part_11_o5_n11).2.1 (part_11_o5_n11).2.2 = false := by
  decide +kernel

def part_11_o5_n12 : W × W × List W := (pairs part_11_c5.2.2).getD 12 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_11_o5_d12 : dispatch part_11_c5.2.1 (optimized 6) (part_11_o5_n12).1 (part_11_o5_n12).2.1 (part_11_o5_n12).2.2 = false := by
  decide +kernel

def part_11_o5_n13 : W × W × List W := (pairs part_11_c5.2.2).getD 13 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_11_o5_d13 : dispatch part_11_c5.2.1 (optimized 6) (part_11_o5_n13).1 (part_11_o5_n13).2.1 (part_11_o5_n13).2.2 = false := by
  decide +kernel

def part_11_o5_n14 : W × W × List W := (pairs part_11_c5.2.2).getD 14 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_11_o5_d14 : dispatch part_11_c5.2.1 (optimized 6) (part_11_o5_n14).1 (part_11_o5_n14).2.1 (part_11_o5_n14).2.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem part_11_o5 : optimized 7 part_11_c5.2.1 part_11_c5.2.2 = false :=
  optimized_of_parts 6 part_11_c5.2.1 15 part_11_c5.2.2 (by decide +kernel) (by decide +kernel) (fun j hj => match j, hj with
    | 0, _ => part_11_o5_d0
    | 1, _ => part_11_o5_d1
    | 2, _ => part_11_o5_d2
    | 3, _ => part_11_o5_d3
    | 4, _ => part_11_o5_d4
    | 5, _ => part_11_o5_d5
    | 6, _ => part_11_o5_d6
    | 7, _ => part_11_o5_d7
    | 8, _ => part_11_o5_d8
    | 9, _ => part_11_o5_d9
    | 10, _ => part_11_o5_d10
    | 11, _ => part_11_o5_d11
    | 12, _ => part_11_o5_d12
    | 13, _ => part_11_o5_d13
    | 14, _ => part_11_o5_d14
    | j + 15, h => absurd h (by omega))

def part_11_c7 : Bool × ℕ × List W :=
  (cand 3 ((pairs inputs).getD 11 (0, 0, [])).1 ((pairs inputs).getD 11 (0, 0, [])).2.1 ((pairs inputs).getD 11 (0, 0, [])).2.2).getD 7 (false, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_11_o7 : optimized 7 part_11_c7.2.1 part_11_c7.2.2 = false := by
  decide +kernel

def part_11_c11 : Bool × ℕ × List W :=
  (cand 3 ((pairs inputs).getD 11 (0, 0, [])).1 ((pairs inputs).getD 11 (0, 0, [])).2.1 ((pairs inputs).getD 11 (0, 0, [])).2.2).getD 11 (false, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_11_o11 : optimized 7 part_11_c11.2.1 part_11_c11.2.2 = false := by
  decide +kernel

def part_11_c13 : Bool × ℕ × List W :=
  (cand 3 ((pairs inputs).getD 11 (0, 0, [])).1 ((pairs inputs).getD 11 (0, 0, [])).2.1 ((pairs inputs).getD 11 (0, 0, [])).2.2).getD 13 (false, 0, [])

def part_11_o13_n0 : W × W × List W := (pairs part_11_c13.2.2).getD 0 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_11_o13_d0 : dispatch part_11_c13.2.1 (optimized 6) (part_11_o13_n0).1 (part_11_o13_n0).2.1 (part_11_o13_n0).2.2 = false := by
  decide +kernel

def part_11_o13_n1 : W × W × List W := (pairs part_11_c13.2.2).getD 1 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_11_o13_d1 : dispatch part_11_c13.2.1 (optimized 6) (part_11_o13_n1).1 (part_11_o13_n1).2.1 (part_11_o13_n1).2.2 = false := by
  decide +kernel

def part_11_o13_n2 : W × W × List W := (pairs part_11_c13.2.2).getD 2 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_11_o13_d2 : dispatch part_11_c13.2.1 (optimized 6) (part_11_o13_n2).1 (part_11_o13_n2).2.1 (part_11_o13_n2).2.2 = false := by
  decide +kernel

def part_11_o13_n3 : W × W × List W := (pairs part_11_c13.2.2).getD 3 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_11_o13_d3 : dispatch part_11_c13.2.1 (optimized 6) (part_11_o13_n3).1 (part_11_o13_n3).2.1 (part_11_o13_n3).2.2 = false := by
  decide +kernel

def part_11_o13_n4 : W × W × List W := (pairs part_11_c13.2.2).getD 4 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_11_o13_d4 : dispatch part_11_c13.2.1 (optimized 6) (part_11_o13_n4).1 (part_11_o13_n4).2.1 (part_11_o13_n4).2.2 = false := by
  decide +kernel

def part_11_o13_n5 : W × W × List W := (pairs part_11_c13.2.2).getD 5 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_11_o13_d5 : dispatch part_11_c13.2.1 (optimized 6) (part_11_o13_n5).1 (part_11_o13_n5).2.1 (part_11_o13_n5).2.2 = false := by
  decide +kernel

def part_11_o13_n6 : W × W × List W := (pairs part_11_c13.2.2).getD 6 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_11_o13_d6 : dispatch part_11_c13.2.1 (optimized 6) (part_11_o13_n6).1 (part_11_o13_n6).2.1 (part_11_o13_n6).2.2 = false := by
  decide +kernel

def part_11_o13_n7 : W × W × List W := (pairs part_11_c13.2.2).getD 7 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_11_o13_d7 : dispatch part_11_c13.2.1 (optimized 6) (part_11_o13_n7).1 (part_11_o13_n7).2.1 (part_11_o13_n7).2.2 = false := by
  decide +kernel

def part_11_o13_n8 : W × W × List W := (pairs part_11_c13.2.2).getD 8 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_11_o13_d8 : dispatch part_11_c13.2.1 (optimized 6) (part_11_o13_n8).1 (part_11_o13_n8).2.1 (part_11_o13_n8).2.2 = false := by
  decide +kernel

def part_11_o13_n9 : W × W × List W := (pairs part_11_c13.2.2).getD 9 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_11_o13_d9 : dispatch part_11_c13.2.1 (optimized 6) (part_11_o13_n9).1 (part_11_o13_n9).2.1 (part_11_o13_n9).2.2 = false := by
  decide +kernel

def part_11_o13_n10 : W × W × List W := (pairs part_11_c13.2.2).getD 10 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_11_o13_d10 : dispatch part_11_c13.2.1 (optimized 6) (part_11_o13_n10).1 (part_11_o13_n10).2.1 (part_11_o13_n10).2.2 = false := by
  decide +kernel

def part_11_o13_n11 : W × W × List W := (pairs part_11_c13.2.2).getD 11 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_11_o13_d11 : dispatch part_11_c13.2.1 (optimized 6) (part_11_o13_n11).1 (part_11_o13_n11).2.1 (part_11_o13_n11).2.2 = false := by
  decide +kernel

def part_11_o13_n12 : W × W × List W := (pairs part_11_c13.2.2).getD 12 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_11_o13_d12 : dispatch part_11_c13.2.1 (optimized 6) (part_11_o13_n12).1 (part_11_o13_n12).2.1 (part_11_o13_n12).2.2 = false := by
  decide +kernel

def part_11_o13_n13 : W × W × List W := (pairs part_11_c13.2.2).getD 13 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_11_o13_d13 : dispatch part_11_c13.2.1 (optimized 6) (part_11_o13_n13).1 (part_11_o13_n13).2.1 (part_11_o13_n13).2.2 = false := by
  decide +kernel

def part_11_o13_n14 : W × W × List W := (pairs part_11_c13.2.2).getD 14 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_11_o13_d14 : dispatch part_11_c13.2.1 (optimized 6) (part_11_o13_n14).1 (part_11_o13_n14).2.1 (part_11_o13_n14).2.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem part_11_o13 : optimized 7 part_11_c13.2.1 part_11_c13.2.2 = false :=
  optimized_of_parts 6 part_11_c13.2.1 15 part_11_c13.2.2 (by decide +kernel) (by decide +kernel) (fun j hj => match j, hj with
    | 0, _ => part_11_o13_d0
    | 1, _ => part_11_o13_d1
    | 2, _ => part_11_o13_d2
    | 3, _ => part_11_o13_d3
    | 4, _ => part_11_o13_d4
    | 5, _ => part_11_o13_d5
    | 6, _ => part_11_o13_d6
    | 7, _ => part_11_o13_d7
    | 8, _ => part_11_o13_d8
    | 9, _ => part_11_o13_d9
    | 10, _ => part_11_o13_d10
    | 11, _ => part_11_o13_d11
    | 12, _ => part_11_o13_d12
    | 13, _ => part_11_o13_d13
    | 14, _ => part_11_o13_d14
    | j + 15, h => absurd h (by omega))

def part_11_c15 : Bool × ℕ × List W :=
  (cand 3 ((pairs inputs).getD 11 (0, 0, [])).1 ((pairs inputs).getD 11 (0, 0, [])).2.1 ((pairs inputs).getD 11 (0, 0, [])).2.2).getD 15 (false, 0, [])

def part_11_o15_n0 : W × W × List W := (pairs part_11_c15.2.2).getD 0 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_11_o15_d0 : dispatch part_11_c15.2.1 (optimized 6) (part_11_o15_n0).1 (part_11_o15_n0).2.1 (part_11_o15_n0).2.2 = false := by
  decide +kernel

def part_11_o15_n1 : W × W × List W := (pairs part_11_c15.2.2).getD 1 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_11_o15_d1 : dispatch part_11_c15.2.1 (optimized 6) (part_11_o15_n1).1 (part_11_o15_n1).2.1 (part_11_o15_n1).2.2 = false := by
  decide +kernel

def part_11_o15_n2 : W × W × List W := (pairs part_11_c15.2.2).getD 2 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_11_o15_d2 : dispatch part_11_c15.2.1 (optimized 6) (part_11_o15_n2).1 (part_11_o15_n2).2.1 (part_11_o15_n2).2.2 = false := by
  decide +kernel

def part_11_o15_n3 : W × W × List W := (pairs part_11_c15.2.2).getD 3 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_11_o15_d3 : dispatch part_11_c15.2.1 (optimized 6) (part_11_o15_n3).1 (part_11_o15_n3).2.1 (part_11_o15_n3).2.2 = false := by
  decide +kernel

def part_11_o15_n4 : W × W × List W := (pairs part_11_c15.2.2).getD 4 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_11_o15_d4 : dispatch part_11_c15.2.1 (optimized 6) (part_11_o15_n4).1 (part_11_o15_n4).2.1 (part_11_o15_n4).2.2 = false := by
  decide +kernel

def part_11_o15_n5 : W × W × List W := (pairs part_11_c15.2.2).getD 5 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_11_o15_d5 : dispatch part_11_c15.2.1 (optimized 6) (part_11_o15_n5).1 (part_11_o15_n5).2.1 (part_11_o15_n5).2.2 = false := by
  decide +kernel

def part_11_o15_n6 : W × W × List W := (pairs part_11_c15.2.2).getD 6 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_11_o15_d6 : dispatch part_11_c15.2.1 (optimized 6) (part_11_o15_n6).1 (part_11_o15_n6).2.1 (part_11_o15_n6).2.2 = false := by
  decide +kernel

def part_11_o15_n7 : W × W × List W := (pairs part_11_c15.2.2).getD 7 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_11_o15_d7 : dispatch part_11_c15.2.1 (optimized 6) (part_11_o15_n7).1 (part_11_o15_n7).2.1 (part_11_o15_n7).2.2 = false := by
  decide +kernel

def part_11_o15_n8 : W × W × List W := (pairs part_11_c15.2.2).getD 8 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_11_o15_d8 : dispatch part_11_c15.2.1 (optimized 6) (part_11_o15_n8).1 (part_11_o15_n8).2.1 (part_11_o15_n8).2.2 = false := by
  decide +kernel

def part_11_o15_n9 : W × W × List W := (pairs part_11_c15.2.2).getD 9 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_11_o15_d9 : dispatch part_11_c15.2.1 (optimized 6) (part_11_o15_n9).1 (part_11_o15_n9).2.1 (part_11_o15_n9).2.2 = false := by
  decide +kernel

def part_11_o15_n10 : W × W × List W := (pairs part_11_c15.2.2).getD 10 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_11_o15_d10 : dispatch part_11_c15.2.1 (optimized 6) (part_11_o15_n10).1 (part_11_o15_n10).2.1 (part_11_o15_n10).2.2 = false := by
  decide +kernel

def part_11_o15_n11 : W × W × List W := (pairs part_11_c15.2.2).getD 11 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_11_o15_d11 : dispatch part_11_c15.2.1 (optimized 6) (part_11_o15_n11).1 (part_11_o15_n11).2.1 (part_11_o15_n11).2.2 = false := by
  decide +kernel

def part_11_o15_n12 : W × W × List W := (pairs part_11_c15.2.2).getD 12 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_11_o15_d12 : dispatch part_11_c15.2.1 (optimized 6) (part_11_o15_n12).1 (part_11_o15_n12).2.1 (part_11_o15_n12).2.2 = false := by
  decide +kernel

def part_11_o15_n13 : W × W × List W := (pairs part_11_c15.2.2).getD 13 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_11_o15_d13 : dispatch part_11_c15.2.1 (optimized 6) (part_11_o15_n13).1 (part_11_o15_n13).2.1 (part_11_o15_n13).2.2 = false := by
  decide +kernel

def part_11_o15_n14 : W × W × List W := (pairs part_11_c15.2.2).getD 14 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_11_o15_d14 : dispatch part_11_c15.2.1 (optimized 6) (part_11_o15_n14).1 (part_11_o15_n14).2.1 (part_11_o15_n14).2.2 = false := by
  decide +kernel

def part_11_o15_n15 : W × W × List W := (pairs part_11_c15.2.2).getD 15 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_11_o15_d15 : dispatch part_11_c15.2.1 (optimized 6) (part_11_o15_n15).1 (part_11_o15_n15).2.1 (part_11_o15_n15).2.2 = false := by
  decide +kernel

def part_11_o15_n16 : W × W × List W := (pairs part_11_c15.2.2).getD 16 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_11_o15_d16 : dispatch part_11_c15.2.1 (optimized 6) (part_11_o15_n16).1 (part_11_o15_n16).2.1 (part_11_o15_n16).2.2 = false := by
  decide +kernel

def part_11_o15_n17 : W × W × List W := (pairs part_11_c15.2.2).getD 17 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_11_o15_d17 : dispatch part_11_c15.2.1 (optimized 6) (part_11_o15_n17).1 (part_11_o15_n17).2.1 (part_11_o15_n17).2.2 = false := by
  decide +kernel

def part_11_o15_n18 : W × W × List W := (pairs part_11_c15.2.2).getD 18 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_11_o15_d18 : dispatch part_11_c15.2.1 (optimized 6) (part_11_o15_n18).1 (part_11_o15_n18).2.1 (part_11_o15_n18).2.2 = false := by
  decide +kernel

def part_11_o15_n19 : W × W × List W := (pairs part_11_c15.2.2).getD 19 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_11_o15_d19 : dispatch part_11_c15.2.1 (optimized 6) (part_11_o15_n19).1 (part_11_o15_n19).2.1 (part_11_o15_n19).2.2 = false := by
  decide +kernel

def part_11_o15_n20 : W × W × List W := (pairs part_11_c15.2.2).getD 20 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_11_o15_d20 : dispatch part_11_c15.2.1 (optimized 6) (part_11_o15_n20).1 (part_11_o15_n20).2.1 (part_11_o15_n20).2.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem part_11_o15 : optimized 7 part_11_c15.2.1 part_11_c15.2.2 = false :=
  optimized_of_parts 6 part_11_c15.2.1 21 part_11_c15.2.2 (by decide +kernel) (by decide +kernel) (fun j hj => match j, hj with
    | 0, _ => part_11_o15_d0
    | 1, _ => part_11_o15_d1
    | 2, _ => part_11_o15_d2
    | 3, _ => part_11_o15_d3
    | 4, _ => part_11_o15_d4
    | 5, _ => part_11_o15_d5
    | 6, _ => part_11_o15_d6
    | 7, _ => part_11_o15_d7
    | 8, _ => part_11_o15_d8
    | 9, _ => part_11_o15_d9
    | 10, _ => part_11_o15_d10
    | 11, _ => part_11_o15_d11
    | 12, _ => part_11_o15_d12
    | 13, _ => part_11_o15_d13
    | 14, _ => part_11_o15_d14
    | 15, _ => part_11_o15_d15
    | 16, _ => part_11_o15_d16
    | 17, _ => part_11_o15_d17
    | 18, _ => part_11_o15_d18
    | 19, _ => part_11_o15_d19
    | 20, _ => part_11_o15_d20
    | j + 21, h => absurd h (by omega))

set_option maxRecDepth 32000 in
theorem part_11 : dispatch 3 (optimized 7) ((pairs inputs).getD 11 (0, 0, [])).1 ((pairs inputs).getD 11 (0, 0, [])).2.1 ((pairs inputs).getD 11 (0, 0, [])).2.2 = false :=
  cand_of_idx 3 (optimized 7) ((pairs inputs).getD 11 (0, 0, [])).1 ((pairs inputs).getD 11 (0, 0, [])).2.1 ((pairs inputs).getD 11 (0, 0, [])).2.2 (fun i hi => match i, hi with
    | 0, _ => fun hc => absurd hc (by decide +kernel)
    | 1, _ => fun hc => absurd hc (by decide +kernel)
    | 2, _ => fun hc => absurd hc (by decide +kernel)
    | 3, _ => fun _ => part_11_o3
    | 4, _ => fun hc => absurd hc (by decide +kernel)
    | 5, _ => fun _ => part_11_o5
    | 6, _ => fun hc => absurd hc (by decide +kernel)
    | 7, _ => fun _ => part_11_o7
    | 8, _ => fun hc => absurd hc (by decide +kernel)
    | 9, _ => fun hc => absurd hc (by decide +kernel)
    | 10, _ => fun hc => absurd hc (by decide +kernel)
    | 11, _ => fun _ => part_11_o11
    | 12, _ => fun hc => absurd hc (by decide +kernel)
    | 13, _ => fun _ => part_11_o13
    | 14, _ => fun hc => absurd hc (by decide +kernel)
    | 15, _ => fun _ => part_11_o15
    | i + 16, h => absurd h (by omega))

def part_12_c1 : Bool × ℕ × List W :=
  (cand 3 ((pairs inputs).getD 12 (0, 0, [])).1 ((pairs inputs).getD 12 (0, 0, [])).2.1 ((pairs inputs).getD 12 (0, 0, [])).2.2).getD 1 (false, 0, [])

def part_12_o1_n0 : W × W × List W := (pairs part_12_c1.2.2).getD 0 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_12_o1_d0 : dispatch part_12_c1.2.1 (optimized 6) (part_12_o1_n0).1 (part_12_o1_n0).2.1 (part_12_o1_n0).2.2 = false := by
  decide +kernel

def part_12_o1_n1 : W × W × List W := (pairs part_12_c1.2.2).getD 1 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_12_o1_d1 : dispatch part_12_c1.2.1 (optimized 6) (part_12_o1_n1).1 (part_12_o1_n1).2.1 (part_12_o1_n1).2.2 = false := by
  decide +kernel

def part_12_o1_n2 : W × W × List W := (pairs part_12_c1.2.2).getD 2 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_12_o1_d2 : dispatch part_12_c1.2.1 (optimized 6) (part_12_o1_n2).1 (part_12_o1_n2).2.1 (part_12_o1_n2).2.2 = false := by
  decide +kernel

def part_12_o1_n3 : W × W × List W := (pairs part_12_c1.2.2).getD 3 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_12_o1_d3 : dispatch part_12_c1.2.1 (optimized 6) (part_12_o1_n3).1 (part_12_o1_n3).2.1 (part_12_o1_n3).2.2 = false := by
  decide +kernel

def part_12_o1_n4 : W × W × List W := (pairs part_12_c1.2.2).getD 4 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_12_o1_d4 : dispatch part_12_c1.2.1 (optimized 6) (part_12_o1_n4).1 (part_12_o1_n4).2.1 (part_12_o1_n4).2.2 = false := by
  decide +kernel

def part_12_o1_n5 : W × W × List W := (pairs part_12_c1.2.2).getD 5 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_12_o1_d5 : dispatch part_12_c1.2.1 (optimized 6) (part_12_o1_n5).1 (part_12_o1_n5).2.1 (part_12_o1_n5).2.2 = false := by
  decide +kernel

def part_12_o1_n6 : W × W × List W := (pairs part_12_c1.2.2).getD 6 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_12_o1_d6 : dispatch part_12_c1.2.1 (optimized 6) (part_12_o1_n6).1 (part_12_o1_n6).2.1 (part_12_o1_n6).2.2 = false := by
  decide +kernel

def part_12_o1_n7 : W × W × List W := (pairs part_12_c1.2.2).getD 7 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_12_o1_d7 : dispatch part_12_c1.2.1 (optimized 6) (part_12_o1_n7).1 (part_12_o1_n7).2.1 (part_12_o1_n7).2.2 = false := by
  decide +kernel

def part_12_o1_n8 : W × W × List W := (pairs part_12_c1.2.2).getD 8 (0, 0, [])

def part_12_o1_d8_c0 : Bool × ℕ × List W :=
  (cand part_12_c1.2.1 (part_12_o1_n8).1 (part_12_o1_n8).2.1 (part_12_o1_n8).2.2).getD 0 (false, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_12_o1_d8_o0 : optimized 6 part_12_o1_d8_c0.2.1 part_12_o1_d8_c0.2.2 = false := by
  decide +kernel

def part_12_o1_d8_c1 : Bool × ℕ × List W :=
  (cand part_12_c1.2.1 (part_12_o1_n8).1 (part_12_o1_n8).2.1 (part_12_o1_n8).2.2).getD 1 (false, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_12_o1_d8_o1 : optimized 6 part_12_o1_d8_c1.2.1 part_12_o1_d8_c1.2.2 = false := by
  decide +kernel

def part_12_o1_d8_c2 : Bool × ℕ × List W :=
  (cand part_12_c1.2.1 (part_12_o1_n8).1 (part_12_o1_n8).2.1 (part_12_o1_n8).2.2).getD 2 (false, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_12_o1_d8_o2 : optimized 6 part_12_o1_d8_c2.2.1 part_12_o1_d8_c2.2.2 = false := by
  decide +kernel

def part_12_o1_d8_c3 : Bool × ℕ × List W :=
  (cand part_12_c1.2.1 (part_12_o1_n8).1 (part_12_o1_n8).2.1 (part_12_o1_n8).2.2).getD 3 (false, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_12_o1_d8_o3 : optimized 6 part_12_o1_d8_c3.2.1 part_12_o1_d8_c3.2.2 = false := by
  decide +kernel

def part_12_o1_d8_c7 : Bool × ℕ × List W :=
  (cand part_12_c1.2.1 (part_12_o1_n8).1 (part_12_o1_n8).2.1 (part_12_o1_n8).2.2).getD 7 (false, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_12_o1_d8_o7 : optimized 6 part_12_o1_d8_c7.2.1 part_12_o1_d8_c7.2.2 = false := by
  decide +kernel

def part_12_o1_d8_c9 : Bool × ℕ × List W :=
  (cand part_12_c1.2.1 (part_12_o1_n8).1 (part_12_o1_n8).2.1 (part_12_o1_n8).2.2).getD 9 (false, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_12_o1_d8_o9 : optimized 6 part_12_o1_d8_c9.2.1 part_12_o1_d8_c9.2.2 = false := by
  decide +kernel

def part_12_o1_d8_c11 : Bool × ℕ × List W :=
  (cand part_12_c1.2.1 (part_12_o1_n8).1 (part_12_o1_n8).2.1 (part_12_o1_n8).2.2).getD 11 (false, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_12_o1_d8_o11 : optimized 6 part_12_o1_d8_c11.2.1 part_12_o1_d8_c11.2.2 = false := by
  decide +kernel

def part_12_o1_d8_c14 : Bool × ℕ × List W :=
  (cand part_12_c1.2.1 (part_12_o1_n8).1 (part_12_o1_n8).2.1 (part_12_o1_n8).2.2).getD 14 (false, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_12_o1_d8_o14 : optimized 6 part_12_o1_d8_c14.2.1 part_12_o1_d8_c14.2.2 = false := by
  decide +kernel

def part_12_o1_d8_c15 : Bool × ℕ × List W :=
  (cand part_12_c1.2.1 (part_12_o1_n8).1 (part_12_o1_n8).2.1 (part_12_o1_n8).2.2).getD 15 (false, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_12_o1_d8_o15 : optimized 6 part_12_o1_d8_c15.2.1 part_12_o1_d8_c15.2.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem part_12_o1_d8 : dispatch part_12_c1.2.1 (optimized 6) (part_12_o1_n8).1 (part_12_o1_n8).2.1 (part_12_o1_n8).2.2 = false :=
  cand_of_idx part_12_c1.2.1 (optimized 6) (part_12_o1_n8).1 (part_12_o1_n8).2.1 (part_12_o1_n8).2.2 (fun i hi => match i, hi with
    | 0, _ => fun _ => part_12_o1_d8_o0
    | 1, _ => fun _ => part_12_o1_d8_o1
    | 2, _ => fun _ => part_12_o1_d8_o2
    | 3, _ => fun _ => part_12_o1_d8_o3
    | 4, _ => fun hc => absurd hc (by decide +kernel)
    | 5, _ => fun hc => absurd hc (by decide +kernel)
    | 6, _ => fun hc => absurd hc (by decide +kernel)
    | 7, _ => fun _ => part_12_o1_d8_o7
    | 8, _ => fun hc => absurd hc (by decide +kernel)
    | 9, _ => fun _ => part_12_o1_d8_o9
    | 10, _ => fun hc => absurd hc (by decide +kernel)
    | 11, _ => fun _ => part_12_o1_d8_o11
    | 12, _ => fun hc => absurd hc (by decide +kernel)
    | 13, _ => fun hc => absurd hc (by decide +kernel)
    | 14, _ => fun _ => part_12_o1_d8_o14
    | 15, _ => fun _ => part_12_o1_d8_o15
    | i + 16, h => absurd h (by omega))

def part_12_o1_n9 : W × W × List W := (pairs part_12_c1.2.2).getD 9 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_12_o1_d9 : dispatch part_12_c1.2.1 (optimized 6) (part_12_o1_n9).1 (part_12_o1_n9).2.1 (part_12_o1_n9).2.2 = false := by
  decide +kernel

def part_12_o1_n10 : W × W × List W := (pairs part_12_c1.2.2).getD 10 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_12_o1_d10 : dispatch part_12_c1.2.1 (optimized 6) (part_12_o1_n10).1 (part_12_o1_n10).2.1 (part_12_o1_n10).2.2 = false := by
  decide +kernel

def part_12_o1_n11 : W × W × List W := (pairs part_12_c1.2.2).getD 11 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_12_o1_d11 : dispatch part_12_c1.2.1 (optimized 6) (part_12_o1_n11).1 (part_12_o1_n11).2.1 (part_12_o1_n11).2.2 = false := by
  decide +kernel

def part_12_o1_n12 : W × W × List W := (pairs part_12_c1.2.2).getD 12 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_12_o1_d12 : dispatch part_12_c1.2.1 (optimized 6) (part_12_o1_n12).1 (part_12_o1_n12).2.1 (part_12_o1_n12).2.2 = false := by
  decide +kernel

def part_12_o1_n13 : W × W × List W := (pairs part_12_c1.2.2).getD 13 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_12_o1_d13 : dispatch part_12_c1.2.1 (optimized 6) (part_12_o1_n13).1 (part_12_o1_n13).2.1 (part_12_o1_n13).2.2 = false := by
  decide +kernel

def part_12_o1_n14 : W × W × List W := (pairs part_12_c1.2.2).getD 14 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_12_o1_d14 : dispatch part_12_c1.2.1 (optimized 6) (part_12_o1_n14).1 (part_12_o1_n14).2.1 (part_12_o1_n14).2.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem part_12_o1 : optimized 7 part_12_c1.2.1 part_12_c1.2.2 = false :=
  optimized_of_parts 6 part_12_c1.2.1 15 part_12_c1.2.2 (by decide +kernel) (by decide +kernel) (fun j hj => match j, hj with
    | 0, _ => part_12_o1_d0
    | 1, _ => part_12_o1_d1
    | 2, _ => part_12_o1_d2
    | 3, _ => part_12_o1_d3
    | 4, _ => part_12_o1_d4
    | 5, _ => part_12_o1_d5
    | 6, _ => part_12_o1_d6
    | 7, _ => part_12_o1_d7
    | 8, _ => part_12_o1_d8
    | 9, _ => part_12_o1_d9
    | 10, _ => part_12_o1_d10
    | 11, _ => part_12_o1_d11
    | 12, _ => part_12_o1_d12
    | 13, _ => part_12_o1_d13
    | 14, _ => part_12_o1_d14
    | j + 15, h => absurd h (by omega))

def part_12_c3 : Bool × ℕ × List W :=
  (cand 3 ((pairs inputs).getD 12 (0, 0, [])).1 ((pairs inputs).getD 12 (0, 0, [])).2.1 ((pairs inputs).getD 12 (0, 0, [])).2.2).getD 3 (false, 0, [])

def part_12_o3_n0 : W × W × List W := (pairs part_12_c3.2.2).getD 0 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_12_o3_d0 : dispatch part_12_c3.2.1 (optimized 6) (part_12_o3_n0).1 (part_12_o3_n0).2.1 (part_12_o3_n0).2.2 = false := by
  decide +kernel

def part_12_o3_n1 : W × W × List W := (pairs part_12_c3.2.2).getD 1 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_12_o3_d1 : dispatch part_12_c3.2.1 (optimized 6) (part_12_o3_n1).1 (part_12_o3_n1).2.1 (part_12_o3_n1).2.2 = false := by
  decide +kernel

def part_12_o3_n2 : W × W × List W := (pairs part_12_c3.2.2).getD 2 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_12_o3_d2 : dispatch part_12_c3.2.1 (optimized 6) (part_12_o3_n2).1 (part_12_o3_n2).2.1 (part_12_o3_n2).2.2 = false := by
  decide +kernel

def part_12_o3_n3 : W × W × List W := (pairs part_12_c3.2.2).getD 3 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_12_o3_d3 : dispatch part_12_c3.2.1 (optimized 6) (part_12_o3_n3).1 (part_12_o3_n3).2.1 (part_12_o3_n3).2.2 = false := by
  decide +kernel

def part_12_o3_n4 : W × W × List W := (pairs part_12_c3.2.2).getD 4 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_12_o3_d4 : dispatch part_12_c3.2.1 (optimized 6) (part_12_o3_n4).1 (part_12_o3_n4).2.1 (part_12_o3_n4).2.2 = false := by
  decide +kernel

def part_12_o3_n5 : W × W × List W := (pairs part_12_c3.2.2).getD 5 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_12_o3_d5 : dispatch part_12_c3.2.1 (optimized 6) (part_12_o3_n5).1 (part_12_o3_n5).2.1 (part_12_o3_n5).2.2 = false := by
  decide +kernel

def part_12_o3_n6 : W × W × List W := (pairs part_12_c3.2.2).getD 6 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_12_o3_d6 : dispatch part_12_c3.2.1 (optimized 6) (part_12_o3_n6).1 (part_12_o3_n6).2.1 (part_12_o3_n6).2.2 = false := by
  decide +kernel

def part_12_o3_n7 : W × W × List W := (pairs part_12_c3.2.2).getD 7 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_12_o3_d7 : dispatch part_12_c3.2.1 (optimized 6) (part_12_o3_n7).1 (part_12_o3_n7).2.1 (part_12_o3_n7).2.2 = false := by
  decide +kernel

def part_12_o3_n8 : W × W × List W := (pairs part_12_c3.2.2).getD 8 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_12_o3_d8 : dispatch part_12_c3.2.1 (optimized 6) (part_12_o3_n8).1 (part_12_o3_n8).2.1 (part_12_o3_n8).2.2 = false := by
  decide +kernel

def part_12_o3_n9 : W × W × List W := (pairs part_12_c3.2.2).getD 9 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_12_o3_d9 : dispatch part_12_c3.2.1 (optimized 6) (part_12_o3_n9).1 (part_12_o3_n9).2.1 (part_12_o3_n9).2.2 = false := by
  decide +kernel

def part_12_o3_n10 : W × W × List W := (pairs part_12_c3.2.2).getD 10 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_12_o3_d10 : dispatch part_12_c3.2.1 (optimized 6) (part_12_o3_n10).1 (part_12_o3_n10).2.1 (part_12_o3_n10).2.2 = false := by
  decide +kernel

def part_12_o3_n11 : W × W × List W := (pairs part_12_c3.2.2).getD 11 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_12_o3_d11 : dispatch part_12_c3.2.1 (optimized 6) (part_12_o3_n11).1 (part_12_o3_n11).2.1 (part_12_o3_n11).2.2 = false := by
  decide +kernel

def part_12_o3_n12 : W × W × List W := (pairs part_12_c3.2.2).getD 12 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_12_o3_d12 : dispatch part_12_c3.2.1 (optimized 6) (part_12_o3_n12).1 (part_12_o3_n12).2.1 (part_12_o3_n12).2.2 = false := by
  decide +kernel

def part_12_o3_n13 : W × W × List W := (pairs part_12_c3.2.2).getD 13 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_12_o3_d13 : dispatch part_12_c3.2.1 (optimized 6) (part_12_o3_n13).1 (part_12_o3_n13).2.1 (part_12_o3_n13).2.2 = false := by
  decide +kernel

def part_12_o3_n14 : W × W × List W := (pairs part_12_c3.2.2).getD 14 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_12_o3_d14 : dispatch part_12_c3.2.1 (optimized 6) (part_12_o3_n14).1 (part_12_o3_n14).2.1 (part_12_o3_n14).2.2 = false := by
  decide +kernel

def part_12_o3_n15 : W × W × List W := (pairs part_12_c3.2.2).getD 15 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_12_o3_d15 : dispatch part_12_c3.2.1 (optimized 6) (part_12_o3_n15).1 (part_12_o3_n15).2.1 (part_12_o3_n15).2.2 = false := by
  decide +kernel

def part_12_o3_n16 : W × W × List W := (pairs part_12_c3.2.2).getD 16 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_12_o3_d16 : dispatch part_12_c3.2.1 (optimized 6) (part_12_o3_n16).1 (part_12_o3_n16).2.1 (part_12_o3_n16).2.2 = false := by
  decide +kernel

def part_12_o3_n17 : W × W × List W := (pairs part_12_c3.2.2).getD 17 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_12_o3_d17 : dispatch part_12_c3.2.1 (optimized 6) (part_12_o3_n17).1 (part_12_o3_n17).2.1 (part_12_o3_n17).2.2 = false := by
  decide +kernel

def part_12_o3_n18 : W × W × List W := (pairs part_12_c3.2.2).getD 18 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_12_o3_d18 : dispatch part_12_c3.2.1 (optimized 6) (part_12_o3_n18).1 (part_12_o3_n18).2.1 (part_12_o3_n18).2.2 = false := by
  decide +kernel

def part_12_o3_n19 : W × W × List W := (pairs part_12_c3.2.2).getD 19 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_12_o3_d19 : dispatch part_12_c3.2.1 (optimized 6) (part_12_o3_n19).1 (part_12_o3_n19).2.1 (part_12_o3_n19).2.2 = false := by
  decide +kernel

def part_12_o3_n20 : W × W × List W := (pairs part_12_c3.2.2).getD 20 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_12_o3_d20 : dispatch part_12_c3.2.1 (optimized 6) (part_12_o3_n20).1 (part_12_o3_n20).2.1 (part_12_o3_n20).2.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem part_12_o3 : optimized 7 part_12_c3.2.1 part_12_c3.2.2 = false :=
  optimized_of_parts 6 part_12_c3.2.1 21 part_12_c3.2.2 (by decide +kernel) (by decide +kernel) (fun j hj => match j, hj with
    | 0, _ => part_12_o3_d0
    | 1, _ => part_12_o3_d1
    | 2, _ => part_12_o3_d2
    | 3, _ => part_12_o3_d3
    | 4, _ => part_12_o3_d4
    | 5, _ => part_12_o3_d5
    | 6, _ => part_12_o3_d6
    | 7, _ => part_12_o3_d7
    | 8, _ => part_12_o3_d8
    | 9, _ => part_12_o3_d9
    | 10, _ => part_12_o3_d10
    | 11, _ => part_12_o3_d11
    | 12, _ => part_12_o3_d12
    | 13, _ => part_12_o3_d13
    | 14, _ => part_12_o3_d14
    | 15, _ => part_12_o3_d15
    | 16, _ => part_12_o3_d16
    | 17, _ => part_12_o3_d17
    | 18, _ => part_12_o3_d18
    | 19, _ => part_12_o3_d19
    | 20, _ => part_12_o3_d20
    | j + 21, h => absurd h (by omega))

def part_12_c7 : Bool × ℕ × List W :=
  (cand 3 ((pairs inputs).getD 12 (0, 0, [])).1 ((pairs inputs).getD 12 (0, 0, [])).2.1 ((pairs inputs).getD 12 (0, 0, [])).2.2).getD 7 (false, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_12_o7 : optimized 7 part_12_c7.2.1 part_12_c7.2.2 = false := by
  decide +kernel

def part_12_c9 : Bool × ℕ × List W :=
  (cand 3 ((pairs inputs).getD 12 (0, 0, [])).1 ((pairs inputs).getD 12 (0, 0, [])).2.1 ((pairs inputs).getD 12 (0, 0, [])).2.2).getD 9 (false, 0, [])

def part_12_o9_n0 : W × W × List W := (pairs part_12_c9.2.2).getD 0 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_12_o9_d0 : dispatch part_12_c9.2.1 (optimized 6) (part_12_o9_n0).1 (part_12_o9_n0).2.1 (part_12_o9_n0).2.2 = false := by
  decide +kernel

def part_12_o9_n1 : W × W × List W := (pairs part_12_c9.2.2).getD 1 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_12_o9_d1 : dispatch part_12_c9.2.1 (optimized 6) (part_12_o9_n1).1 (part_12_o9_n1).2.1 (part_12_o9_n1).2.2 = false := by
  decide +kernel

def part_12_o9_n2 : W × W × List W := (pairs part_12_c9.2.2).getD 2 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_12_o9_d2 : dispatch part_12_c9.2.1 (optimized 6) (part_12_o9_n2).1 (part_12_o9_n2).2.1 (part_12_o9_n2).2.2 = false := by
  decide +kernel

def part_12_o9_n3 : W × W × List W := (pairs part_12_c9.2.2).getD 3 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_12_o9_d3 : dispatch part_12_c9.2.1 (optimized 6) (part_12_o9_n3).1 (part_12_o9_n3).2.1 (part_12_o9_n3).2.2 = false := by
  decide +kernel

def part_12_o9_n4 : W × W × List W := (pairs part_12_c9.2.2).getD 4 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_12_o9_d4 : dispatch part_12_c9.2.1 (optimized 6) (part_12_o9_n4).1 (part_12_o9_n4).2.1 (part_12_o9_n4).2.2 = false := by
  decide +kernel

def part_12_o9_n5 : W × W × List W := (pairs part_12_c9.2.2).getD 5 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_12_o9_d5 : dispatch part_12_c9.2.1 (optimized 6) (part_12_o9_n5).1 (part_12_o9_n5).2.1 (part_12_o9_n5).2.2 = false := by
  decide +kernel

def part_12_o9_n6 : W × W × List W := (pairs part_12_c9.2.2).getD 6 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_12_o9_d6 : dispatch part_12_c9.2.1 (optimized 6) (part_12_o9_n6).1 (part_12_o9_n6).2.1 (part_12_o9_n6).2.2 = false := by
  decide +kernel

def part_12_o9_n7 : W × W × List W := (pairs part_12_c9.2.2).getD 7 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_12_o9_d7 : dispatch part_12_c9.2.1 (optimized 6) (part_12_o9_n7).1 (part_12_o9_n7).2.1 (part_12_o9_n7).2.2 = false := by
  decide +kernel

def part_12_o9_n8 : W × W × List W := (pairs part_12_c9.2.2).getD 8 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_12_o9_d8 : dispatch part_12_c9.2.1 (optimized 6) (part_12_o9_n8).1 (part_12_o9_n8).2.1 (part_12_o9_n8).2.2 = false := by
  decide +kernel

def part_12_o9_n9 : W × W × List W := (pairs part_12_c9.2.2).getD 9 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_12_o9_d9 : dispatch part_12_c9.2.1 (optimized 6) (part_12_o9_n9).1 (part_12_o9_n9).2.1 (part_12_o9_n9).2.2 = false := by
  decide +kernel

def part_12_o9_n10 : W × W × List W := (pairs part_12_c9.2.2).getD 10 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_12_o9_d10 : dispatch part_12_c9.2.1 (optimized 6) (part_12_o9_n10).1 (part_12_o9_n10).2.1 (part_12_o9_n10).2.2 = false := by
  decide +kernel

def part_12_o9_n11 : W × W × List W := (pairs part_12_c9.2.2).getD 11 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_12_o9_d11 : dispatch part_12_c9.2.1 (optimized 6) (part_12_o9_n11).1 (part_12_o9_n11).2.1 (part_12_o9_n11).2.2 = false := by
  decide +kernel

def part_12_o9_n12 : W × W × List W := (pairs part_12_c9.2.2).getD 12 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_12_o9_d12 : dispatch part_12_c9.2.1 (optimized 6) (part_12_o9_n12).1 (part_12_o9_n12).2.1 (part_12_o9_n12).2.2 = false := by
  decide +kernel

def part_12_o9_n13 : W × W × List W := (pairs part_12_c9.2.2).getD 13 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_12_o9_d13 : dispatch part_12_c9.2.1 (optimized 6) (part_12_o9_n13).1 (part_12_o9_n13).2.1 (part_12_o9_n13).2.2 = false := by
  decide +kernel

def part_12_o9_n14 : W × W × List W := (pairs part_12_c9.2.2).getD 14 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_12_o9_d14 : dispatch part_12_c9.2.1 (optimized 6) (part_12_o9_n14).1 (part_12_o9_n14).2.1 (part_12_o9_n14).2.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem part_12_o9 : optimized 7 part_12_c9.2.1 part_12_c9.2.2 = false :=
  optimized_of_parts 6 part_12_c9.2.1 15 part_12_c9.2.2 (by decide +kernel) (by decide +kernel) (fun j hj => match j, hj with
    | 0, _ => part_12_o9_d0
    | 1, _ => part_12_o9_d1
    | 2, _ => part_12_o9_d2
    | 3, _ => part_12_o9_d3
    | 4, _ => part_12_o9_d4
    | 5, _ => part_12_o9_d5
    | 6, _ => part_12_o9_d6
    | 7, _ => part_12_o9_d7
    | 8, _ => part_12_o9_d8
    | 9, _ => part_12_o9_d9
    | 10, _ => part_12_o9_d10
    | 11, _ => part_12_o9_d11
    | 12, _ => part_12_o9_d12
    | 13, _ => part_12_o9_d13
    | 14, _ => part_12_o9_d14
    | j + 15, h => absurd h (by omega))

def part_12_c11 : Bool × ℕ × List W :=
  (cand 3 ((pairs inputs).getD 12 (0, 0, [])).1 ((pairs inputs).getD 12 (0, 0, [])).2.1 ((pairs inputs).getD 12 (0, 0, [])).2.2).getD 11 (false, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_12_o11 : optimized 7 part_12_c11.2.1 part_12_c11.2.2 = false := by
  decide +kernel

def part_12_c15 : Bool × ℕ × List W :=
  (cand 3 ((pairs inputs).getD 12 (0, 0, [])).1 ((pairs inputs).getD 12 (0, 0, [])).2.1 ((pairs inputs).getD 12 (0, 0, [])).2.2).getD 15 (false, 0, [])

def part_12_o15_n0 : W × W × List W := (pairs part_12_c15.2.2).getD 0 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_12_o15_d0 : dispatch part_12_c15.2.1 (optimized 6) (part_12_o15_n0).1 (part_12_o15_n0).2.1 (part_12_o15_n0).2.2 = false := by
  decide +kernel

def part_12_o15_n1 : W × W × List W := (pairs part_12_c15.2.2).getD 1 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_12_o15_d1 : dispatch part_12_c15.2.1 (optimized 6) (part_12_o15_n1).1 (part_12_o15_n1).2.1 (part_12_o15_n1).2.2 = false := by
  decide +kernel

def part_12_o15_n2 : W × W × List W := (pairs part_12_c15.2.2).getD 2 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_12_o15_d2 : dispatch part_12_c15.2.1 (optimized 6) (part_12_o15_n2).1 (part_12_o15_n2).2.1 (part_12_o15_n2).2.2 = false := by
  decide +kernel

def part_12_o15_n3 : W × W × List W := (pairs part_12_c15.2.2).getD 3 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_12_o15_d3 : dispatch part_12_c15.2.1 (optimized 6) (part_12_o15_n3).1 (part_12_o15_n3).2.1 (part_12_o15_n3).2.2 = false := by
  decide +kernel

def part_12_o15_n4 : W × W × List W := (pairs part_12_c15.2.2).getD 4 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_12_o15_d4 : dispatch part_12_c15.2.1 (optimized 6) (part_12_o15_n4).1 (part_12_o15_n4).2.1 (part_12_o15_n4).2.2 = false := by
  decide +kernel

def part_12_o15_n5 : W × W × List W := (pairs part_12_c15.2.2).getD 5 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_12_o15_d5 : dispatch part_12_c15.2.1 (optimized 6) (part_12_o15_n5).1 (part_12_o15_n5).2.1 (part_12_o15_n5).2.2 = false := by
  decide +kernel

def part_12_o15_n6 : W × W × List W := (pairs part_12_c15.2.2).getD 6 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_12_o15_d6 : dispatch part_12_c15.2.1 (optimized 6) (part_12_o15_n6).1 (part_12_o15_n6).2.1 (part_12_o15_n6).2.2 = false := by
  decide +kernel

def part_12_o15_n7 : W × W × List W := (pairs part_12_c15.2.2).getD 7 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_12_o15_d7 : dispatch part_12_c15.2.1 (optimized 6) (part_12_o15_n7).1 (part_12_o15_n7).2.1 (part_12_o15_n7).2.2 = false := by
  decide +kernel

def part_12_o15_n8 : W × W × List W := (pairs part_12_c15.2.2).getD 8 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_12_o15_d8 : dispatch part_12_c15.2.1 (optimized 6) (part_12_o15_n8).1 (part_12_o15_n8).2.1 (part_12_o15_n8).2.2 = false := by
  decide +kernel

def part_12_o15_n9 : W × W × List W := (pairs part_12_c15.2.2).getD 9 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_12_o15_d9 : dispatch part_12_c15.2.1 (optimized 6) (part_12_o15_n9).1 (part_12_o15_n9).2.1 (part_12_o15_n9).2.2 = false := by
  decide +kernel

def part_12_o15_n10 : W × W × List W := (pairs part_12_c15.2.2).getD 10 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_12_o15_d10 : dispatch part_12_c15.2.1 (optimized 6) (part_12_o15_n10).1 (part_12_o15_n10).2.1 (part_12_o15_n10).2.2 = false := by
  decide +kernel

def part_12_o15_n11 : W × W × List W := (pairs part_12_c15.2.2).getD 11 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_12_o15_d11 : dispatch part_12_c15.2.1 (optimized 6) (part_12_o15_n11).1 (part_12_o15_n11).2.1 (part_12_o15_n11).2.2 = false := by
  decide +kernel

def part_12_o15_n12 : W × W × List W := (pairs part_12_c15.2.2).getD 12 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_12_o15_d12 : dispatch part_12_c15.2.1 (optimized 6) (part_12_o15_n12).1 (part_12_o15_n12).2.1 (part_12_o15_n12).2.2 = false := by
  decide +kernel

def part_12_o15_n13 : W × W × List W := (pairs part_12_c15.2.2).getD 13 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_12_o15_d13 : dispatch part_12_c15.2.1 (optimized 6) (part_12_o15_n13).1 (part_12_o15_n13).2.1 (part_12_o15_n13).2.2 = false := by
  decide +kernel

def part_12_o15_n14 : W × W × List W := (pairs part_12_c15.2.2).getD 14 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_12_o15_d14 : dispatch part_12_c15.2.1 (optimized 6) (part_12_o15_n14).1 (part_12_o15_n14).2.1 (part_12_o15_n14).2.2 = false := by
  decide +kernel

def part_12_o15_n15 : W × W × List W := (pairs part_12_c15.2.2).getD 15 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_12_o15_d15 : dispatch part_12_c15.2.1 (optimized 6) (part_12_o15_n15).1 (part_12_o15_n15).2.1 (part_12_o15_n15).2.2 = false := by
  decide +kernel

def part_12_o15_n16 : W × W × List W := (pairs part_12_c15.2.2).getD 16 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_12_o15_d16 : dispatch part_12_c15.2.1 (optimized 6) (part_12_o15_n16).1 (part_12_o15_n16).2.1 (part_12_o15_n16).2.2 = false := by
  decide +kernel

def part_12_o15_n17 : W × W × List W := (pairs part_12_c15.2.2).getD 17 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_12_o15_d17 : dispatch part_12_c15.2.1 (optimized 6) (part_12_o15_n17).1 (part_12_o15_n17).2.1 (part_12_o15_n17).2.2 = false := by
  decide +kernel

def part_12_o15_n18 : W × W × List W := (pairs part_12_c15.2.2).getD 18 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_12_o15_d18 : dispatch part_12_c15.2.1 (optimized 6) (part_12_o15_n18).1 (part_12_o15_n18).2.1 (part_12_o15_n18).2.2 = false := by
  decide +kernel

def part_12_o15_n19 : W × W × List W := (pairs part_12_c15.2.2).getD 19 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_12_o15_d19 : dispatch part_12_c15.2.1 (optimized 6) (part_12_o15_n19).1 (part_12_o15_n19).2.1 (part_12_o15_n19).2.2 = false := by
  decide +kernel

def part_12_o15_n20 : W × W × List W := (pairs part_12_c15.2.2).getD 20 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_12_o15_d20 : dispatch part_12_c15.2.1 (optimized 6) (part_12_o15_n20).1 (part_12_o15_n20).2.1 (part_12_o15_n20).2.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem part_12_o15 : optimized 7 part_12_c15.2.1 part_12_c15.2.2 = false :=
  optimized_of_parts 6 part_12_c15.2.1 21 part_12_c15.2.2 (by decide +kernel) (by decide +kernel) (fun j hj => match j, hj with
    | 0, _ => part_12_o15_d0
    | 1, _ => part_12_o15_d1
    | 2, _ => part_12_o15_d2
    | 3, _ => part_12_o15_d3
    | 4, _ => part_12_o15_d4
    | 5, _ => part_12_o15_d5
    | 6, _ => part_12_o15_d6
    | 7, _ => part_12_o15_d7
    | 8, _ => part_12_o15_d8
    | 9, _ => part_12_o15_d9
    | 10, _ => part_12_o15_d10
    | 11, _ => part_12_o15_d11
    | 12, _ => part_12_o15_d12
    | 13, _ => part_12_o15_d13
    | 14, _ => part_12_o15_d14
    | 15, _ => part_12_o15_d15
    | 16, _ => part_12_o15_d16
    | 17, _ => part_12_o15_d17
    | 18, _ => part_12_o15_d18
    | 19, _ => part_12_o15_d19
    | 20, _ => part_12_o15_d20
    | j + 21, h => absurd h (by omega))

set_option maxRecDepth 32000 in
theorem part_12 : dispatch 3 (optimized 7) ((pairs inputs).getD 12 (0, 0, [])).1 ((pairs inputs).getD 12 (0, 0, [])).2.1 ((pairs inputs).getD 12 (0, 0, [])).2.2 = false :=
  cand_of_idx 3 (optimized 7) ((pairs inputs).getD 12 (0, 0, [])).1 ((pairs inputs).getD 12 (0, 0, [])).2.1 ((pairs inputs).getD 12 (0, 0, [])).2.2 (fun i hi => match i, hi with
    | 0, _ => fun hc => absurd hc (by decide +kernel)
    | 1, _ => fun _ => part_12_o1
    | 2, _ => fun hc => absurd hc (by decide +kernel)
    | 3, _ => fun _ => part_12_o3
    | 4, _ => fun hc => absurd hc (by decide +kernel)
    | 5, _ => fun hc => absurd hc (by decide +kernel)
    | 6, _ => fun hc => absurd hc (by decide +kernel)
    | 7, _ => fun _ => part_12_o7
    | 8, _ => fun hc => absurd hc (by decide +kernel)
    | 9, _ => fun _ => part_12_o9
    | 10, _ => fun hc => absurd hc (by decide +kernel)
    | 11, _ => fun _ => part_12_o11
    | 12, _ => fun hc => absurd hc (by decide +kernel)
    | 13, _ => fun hc => absurd hc (by decide +kernel)
    | 14, _ => fun hc => absurd hc (by decide +kernel)
    | 15, _ => fun _ => part_12_o15
    | i + 16, h => absurd h (by omega))

def part_13_c1 : Bool × ℕ × List W :=
  (cand 3 ((pairs inputs).getD 13 (0, 0, [])).1 ((pairs inputs).getD 13 (0, 0, [])).2.1 ((pairs inputs).getD 13 (0, 0, [])).2.2).getD 1 (false, 0, [])

def part_13_o1_n0 : W × W × List W := (pairs part_13_c1.2.2).getD 0 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_13_o1_d0 : dispatch part_13_c1.2.1 (optimized 6) (part_13_o1_n0).1 (part_13_o1_n0).2.1 (part_13_o1_n0).2.2 = false := by
  decide +kernel

def part_13_o1_n1 : W × W × List W := (pairs part_13_c1.2.2).getD 1 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_13_o1_d1 : dispatch part_13_c1.2.1 (optimized 6) (part_13_o1_n1).1 (part_13_o1_n1).2.1 (part_13_o1_n1).2.2 = false := by
  decide +kernel

def part_13_o1_n2 : W × W × List W := (pairs part_13_c1.2.2).getD 2 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_13_o1_d2 : dispatch part_13_c1.2.1 (optimized 6) (part_13_o1_n2).1 (part_13_o1_n2).2.1 (part_13_o1_n2).2.2 = false := by
  decide +kernel

def part_13_o1_n3 : W × W × List W := (pairs part_13_c1.2.2).getD 3 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_13_o1_d3 : dispatch part_13_c1.2.1 (optimized 6) (part_13_o1_n3).1 (part_13_o1_n3).2.1 (part_13_o1_n3).2.2 = false := by
  decide +kernel

def part_13_o1_n4 : W × W × List W := (pairs part_13_c1.2.2).getD 4 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_13_o1_d4 : dispatch part_13_c1.2.1 (optimized 6) (part_13_o1_n4).1 (part_13_o1_n4).2.1 (part_13_o1_n4).2.2 = false := by
  decide +kernel

def part_13_o1_n5 : W × W × List W := (pairs part_13_c1.2.2).getD 5 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_13_o1_d5 : dispatch part_13_c1.2.1 (optimized 6) (part_13_o1_n5).1 (part_13_o1_n5).2.1 (part_13_o1_n5).2.2 = false := by
  decide +kernel

def part_13_o1_n6 : W × W × List W := (pairs part_13_c1.2.2).getD 6 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_13_o1_d6 : dispatch part_13_c1.2.1 (optimized 6) (part_13_o1_n6).1 (part_13_o1_n6).2.1 (part_13_o1_n6).2.2 = false := by
  decide +kernel

def part_13_o1_n7 : W × W × List W := (pairs part_13_c1.2.2).getD 7 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_13_o1_d7 : dispatch part_13_c1.2.1 (optimized 6) (part_13_o1_n7).1 (part_13_o1_n7).2.1 (part_13_o1_n7).2.2 = false := by
  decide +kernel

def part_13_o1_n8 : W × W × List W := (pairs part_13_c1.2.2).getD 8 (0, 0, [])

def part_13_o1_d8_c0 : Bool × ℕ × List W :=
  (cand part_13_c1.2.1 (part_13_o1_n8).1 (part_13_o1_n8).2.1 (part_13_o1_n8).2.2).getD 0 (false, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_13_o1_d8_o0 : optimized 6 part_13_o1_d8_c0.2.1 part_13_o1_d8_c0.2.2 = false := by
  decide +kernel

def part_13_o1_d8_c1 : Bool × ℕ × List W :=
  (cand part_13_c1.2.1 (part_13_o1_n8).1 (part_13_o1_n8).2.1 (part_13_o1_n8).2.2).getD 1 (false, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_13_o1_d8_o1 : optimized 6 part_13_o1_d8_c1.2.1 part_13_o1_d8_c1.2.2 = false := by
  decide +kernel

def part_13_o1_d8_c2 : Bool × ℕ × List W :=
  (cand part_13_c1.2.1 (part_13_o1_n8).1 (part_13_o1_n8).2.1 (part_13_o1_n8).2.2).getD 2 (false, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_13_o1_d8_o2 : optimized 6 part_13_o1_d8_c2.2.1 part_13_o1_d8_c2.2.2 = false := by
  decide +kernel

def part_13_o1_d8_c3 : Bool × ℕ × List W :=
  (cand part_13_c1.2.1 (part_13_o1_n8).1 (part_13_o1_n8).2.1 (part_13_o1_n8).2.2).getD 3 (false, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_13_o1_d8_o3 : optimized 6 part_13_o1_d8_c3.2.1 part_13_o1_d8_c3.2.2 = false := by
  decide +kernel

def part_13_o1_d8_c7 : Bool × ℕ × List W :=
  (cand part_13_c1.2.1 (part_13_o1_n8).1 (part_13_o1_n8).2.1 (part_13_o1_n8).2.2).getD 7 (false, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_13_o1_d8_o7 : optimized 6 part_13_o1_d8_c7.2.1 part_13_o1_d8_c7.2.2 = false := by
  decide +kernel

def part_13_o1_d8_c9 : Bool × ℕ × List W :=
  (cand part_13_c1.2.1 (part_13_o1_n8).1 (part_13_o1_n8).2.1 (part_13_o1_n8).2.2).getD 9 (false, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_13_o1_d8_o9 : optimized 6 part_13_o1_d8_c9.2.1 part_13_o1_d8_c9.2.2 = false := by
  decide +kernel

def part_13_o1_d8_c11 : Bool × ℕ × List W :=
  (cand part_13_c1.2.1 (part_13_o1_n8).1 (part_13_o1_n8).2.1 (part_13_o1_n8).2.2).getD 11 (false, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_13_o1_d8_o11 : optimized 6 part_13_o1_d8_c11.2.1 part_13_o1_d8_c11.2.2 = false := by
  decide +kernel

def part_13_o1_d8_c14 : Bool × ℕ × List W :=
  (cand part_13_c1.2.1 (part_13_o1_n8).1 (part_13_o1_n8).2.1 (part_13_o1_n8).2.2).getD 14 (false, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_13_o1_d8_o14 : optimized 6 part_13_o1_d8_c14.2.1 part_13_o1_d8_c14.2.2 = false := by
  decide +kernel

def part_13_o1_d8_c15 : Bool × ℕ × List W :=
  (cand part_13_c1.2.1 (part_13_o1_n8).1 (part_13_o1_n8).2.1 (part_13_o1_n8).2.2).getD 15 (false, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_13_o1_d8_o15 : optimized 6 part_13_o1_d8_c15.2.1 part_13_o1_d8_c15.2.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem part_13_o1_d8 : dispatch part_13_c1.2.1 (optimized 6) (part_13_o1_n8).1 (part_13_o1_n8).2.1 (part_13_o1_n8).2.2 = false :=
  cand_of_idx part_13_c1.2.1 (optimized 6) (part_13_o1_n8).1 (part_13_o1_n8).2.1 (part_13_o1_n8).2.2 (fun i hi => match i, hi with
    | 0, _ => fun _ => part_13_o1_d8_o0
    | 1, _ => fun _ => part_13_o1_d8_o1
    | 2, _ => fun _ => part_13_o1_d8_o2
    | 3, _ => fun _ => part_13_o1_d8_o3
    | 4, _ => fun hc => absurd hc (by decide +kernel)
    | 5, _ => fun hc => absurd hc (by decide +kernel)
    | 6, _ => fun hc => absurd hc (by decide +kernel)
    | 7, _ => fun _ => part_13_o1_d8_o7
    | 8, _ => fun hc => absurd hc (by decide +kernel)
    | 9, _ => fun _ => part_13_o1_d8_o9
    | 10, _ => fun hc => absurd hc (by decide +kernel)
    | 11, _ => fun _ => part_13_o1_d8_o11
    | 12, _ => fun hc => absurd hc (by decide +kernel)
    | 13, _ => fun hc => absurd hc (by decide +kernel)
    | 14, _ => fun _ => part_13_o1_d8_o14
    | 15, _ => fun _ => part_13_o1_d8_o15
    | i + 16, h => absurd h (by omega))

def part_13_o1_n9 : W × W × List W := (pairs part_13_c1.2.2).getD 9 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_13_o1_d9 : dispatch part_13_c1.2.1 (optimized 6) (part_13_o1_n9).1 (part_13_o1_n9).2.1 (part_13_o1_n9).2.2 = false := by
  decide +kernel

def part_13_o1_n10 : W × W × List W := (pairs part_13_c1.2.2).getD 10 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_13_o1_d10 : dispatch part_13_c1.2.1 (optimized 6) (part_13_o1_n10).1 (part_13_o1_n10).2.1 (part_13_o1_n10).2.2 = false := by
  decide +kernel

def part_13_o1_n11 : W × W × List W := (pairs part_13_c1.2.2).getD 11 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_13_o1_d11 : dispatch part_13_c1.2.1 (optimized 6) (part_13_o1_n11).1 (part_13_o1_n11).2.1 (part_13_o1_n11).2.2 = false := by
  decide +kernel

def part_13_o1_n12 : W × W × List W := (pairs part_13_c1.2.2).getD 12 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_13_o1_d12 : dispatch part_13_c1.2.1 (optimized 6) (part_13_o1_n12).1 (part_13_o1_n12).2.1 (part_13_o1_n12).2.2 = false := by
  decide +kernel

def part_13_o1_n13 : W × W × List W := (pairs part_13_c1.2.2).getD 13 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_13_o1_d13 : dispatch part_13_c1.2.1 (optimized 6) (part_13_o1_n13).1 (part_13_o1_n13).2.1 (part_13_o1_n13).2.2 = false := by
  decide +kernel

def part_13_o1_n14 : W × W × List W := (pairs part_13_c1.2.2).getD 14 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_13_o1_d14 : dispatch part_13_c1.2.1 (optimized 6) (part_13_o1_n14).1 (part_13_o1_n14).2.1 (part_13_o1_n14).2.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem part_13_o1 : optimized 7 part_13_c1.2.1 part_13_c1.2.2 = false :=
  optimized_of_parts 6 part_13_c1.2.1 15 part_13_c1.2.2 (by decide +kernel) (by decide +kernel) (fun j hj => match j, hj with
    | 0, _ => part_13_o1_d0
    | 1, _ => part_13_o1_d1
    | 2, _ => part_13_o1_d2
    | 3, _ => part_13_o1_d3
    | 4, _ => part_13_o1_d4
    | 5, _ => part_13_o1_d5
    | 6, _ => part_13_o1_d6
    | 7, _ => part_13_o1_d7
    | 8, _ => part_13_o1_d8
    | 9, _ => part_13_o1_d9
    | 10, _ => part_13_o1_d10
    | 11, _ => part_13_o1_d11
    | 12, _ => part_13_o1_d12
    | 13, _ => part_13_o1_d13
    | 14, _ => part_13_o1_d14
    | j + 15, h => absurd h (by omega))

def part_13_c3 : Bool × ℕ × List W :=
  (cand 3 ((pairs inputs).getD 13 (0, 0, [])).1 ((pairs inputs).getD 13 (0, 0, [])).2.1 ((pairs inputs).getD 13 (0, 0, [])).2.2).getD 3 (false, 0, [])

def part_13_o3_n0 : W × W × List W := (pairs part_13_c3.2.2).getD 0 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_13_o3_d0 : dispatch part_13_c3.2.1 (optimized 6) (part_13_o3_n0).1 (part_13_o3_n0).2.1 (part_13_o3_n0).2.2 = false := by
  decide +kernel

def part_13_o3_n1 : W × W × List W := (pairs part_13_c3.2.2).getD 1 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_13_o3_d1 : dispatch part_13_c3.2.1 (optimized 6) (part_13_o3_n1).1 (part_13_o3_n1).2.1 (part_13_o3_n1).2.2 = false := by
  decide +kernel

def part_13_o3_n2 : W × W × List W := (pairs part_13_c3.2.2).getD 2 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_13_o3_d2 : dispatch part_13_c3.2.1 (optimized 6) (part_13_o3_n2).1 (part_13_o3_n2).2.1 (part_13_o3_n2).2.2 = false := by
  decide +kernel

def part_13_o3_n3 : W × W × List W := (pairs part_13_c3.2.2).getD 3 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_13_o3_d3 : dispatch part_13_c3.2.1 (optimized 6) (part_13_o3_n3).1 (part_13_o3_n3).2.1 (part_13_o3_n3).2.2 = false := by
  decide +kernel

def part_13_o3_n4 : W × W × List W := (pairs part_13_c3.2.2).getD 4 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_13_o3_d4 : dispatch part_13_c3.2.1 (optimized 6) (part_13_o3_n4).1 (part_13_o3_n4).2.1 (part_13_o3_n4).2.2 = false := by
  decide +kernel

def part_13_o3_n5 : W × W × List W := (pairs part_13_c3.2.2).getD 5 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_13_o3_d5 : dispatch part_13_c3.2.1 (optimized 6) (part_13_o3_n5).1 (part_13_o3_n5).2.1 (part_13_o3_n5).2.2 = false := by
  decide +kernel

def part_13_o3_n6 : W × W × List W := (pairs part_13_c3.2.2).getD 6 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_13_o3_d6 : dispatch part_13_c3.2.1 (optimized 6) (part_13_o3_n6).1 (part_13_o3_n6).2.1 (part_13_o3_n6).2.2 = false := by
  decide +kernel

def part_13_o3_n7 : W × W × List W := (pairs part_13_c3.2.2).getD 7 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_13_o3_d7 : dispatch part_13_c3.2.1 (optimized 6) (part_13_o3_n7).1 (part_13_o3_n7).2.1 (part_13_o3_n7).2.2 = false := by
  decide +kernel

def part_13_o3_n8 : W × W × List W := (pairs part_13_c3.2.2).getD 8 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_13_o3_d8 : dispatch part_13_c3.2.1 (optimized 6) (part_13_o3_n8).1 (part_13_o3_n8).2.1 (part_13_o3_n8).2.2 = false := by
  decide +kernel

def part_13_o3_n9 : W × W × List W := (pairs part_13_c3.2.2).getD 9 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_13_o3_d9 : dispatch part_13_c3.2.1 (optimized 6) (part_13_o3_n9).1 (part_13_o3_n9).2.1 (part_13_o3_n9).2.2 = false := by
  decide +kernel

def part_13_o3_n10 : W × W × List W := (pairs part_13_c3.2.2).getD 10 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_13_o3_d10 : dispatch part_13_c3.2.1 (optimized 6) (part_13_o3_n10).1 (part_13_o3_n10).2.1 (part_13_o3_n10).2.2 = false := by
  decide +kernel

def part_13_o3_n11 : W × W × List W := (pairs part_13_c3.2.2).getD 11 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_13_o3_d11 : dispatch part_13_c3.2.1 (optimized 6) (part_13_o3_n11).1 (part_13_o3_n11).2.1 (part_13_o3_n11).2.2 = false := by
  decide +kernel

def part_13_o3_n12 : W × W × List W := (pairs part_13_c3.2.2).getD 12 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_13_o3_d12 : dispatch part_13_c3.2.1 (optimized 6) (part_13_o3_n12).1 (part_13_o3_n12).2.1 (part_13_o3_n12).2.2 = false := by
  decide +kernel

def part_13_o3_n13 : W × W × List W := (pairs part_13_c3.2.2).getD 13 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_13_o3_d13 : dispatch part_13_c3.2.1 (optimized 6) (part_13_o3_n13).1 (part_13_o3_n13).2.1 (part_13_o3_n13).2.2 = false := by
  decide +kernel

def part_13_o3_n14 : W × W × List W := (pairs part_13_c3.2.2).getD 14 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_13_o3_d14 : dispatch part_13_c3.2.1 (optimized 6) (part_13_o3_n14).1 (part_13_o3_n14).2.1 (part_13_o3_n14).2.2 = false := by
  decide +kernel

def part_13_o3_n15 : W × W × List W := (pairs part_13_c3.2.2).getD 15 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_13_o3_d15 : dispatch part_13_c3.2.1 (optimized 6) (part_13_o3_n15).1 (part_13_o3_n15).2.1 (part_13_o3_n15).2.2 = false := by
  decide +kernel

def part_13_o3_n16 : W × W × List W := (pairs part_13_c3.2.2).getD 16 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_13_o3_d16 : dispatch part_13_c3.2.1 (optimized 6) (part_13_o3_n16).1 (part_13_o3_n16).2.1 (part_13_o3_n16).2.2 = false := by
  decide +kernel

def part_13_o3_n17 : W × W × List W := (pairs part_13_c3.2.2).getD 17 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_13_o3_d17 : dispatch part_13_c3.2.1 (optimized 6) (part_13_o3_n17).1 (part_13_o3_n17).2.1 (part_13_o3_n17).2.2 = false := by
  decide +kernel

def part_13_o3_n18 : W × W × List W := (pairs part_13_c3.2.2).getD 18 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_13_o3_d18 : dispatch part_13_c3.2.1 (optimized 6) (part_13_o3_n18).1 (part_13_o3_n18).2.1 (part_13_o3_n18).2.2 = false := by
  decide +kernel

def part_13_o3_n19 : W × W × List W := (pairs part_13_c3.2.2).getD 19 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_13_o3_d19 : dispatch part_13_c3.2.1 (optimized 6) (part_13_o3_n19).1 (part_13_o3_n19).2.1 (part_13_o3_n19).2.2 = false := by
  decide +kernel

def part_13_o3_n20 : W × W × List W := (pairs part_13_c3.2.2).getD 20 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_13_o3_d20 : dispatch part_13_c3.2.1 (optimized 6) (part_13_o3_n20).1 (part_13_o3_n20).2.1 (part_13_o3_n20).2.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem part_13_o3 : optimized 7 part_13_c3.2.1 part_13_c3.2.2 = false :=
  optimized_of_parts 6 part_13_c3.2.1 21 part_13_c3.2.2 (by decide +kernel) (by decide +kernel) (fun j hj => match j, hj with
    | 0, _ => part_13_o3_d0
    | 1, _ => part_13_o3_d1
    | 2, _ => part_13_o3_d2
    | 3, _ => part_13_o3_d3
    | 4, _ => part_13_o3_d4
    | 5, _ => part_13_o3_d5
    | 6, _ => part_13_o3_d6
    | 7, _ => part_13_o3_d7
    | 8, _ => part_13_o3_d8
    | 9, _ => part_13_o3_d9
    | 10, _ => part_13_o3_d10
    | 11, _ => part_13_o3_d11
    | 12, _ => part_13_o3_d12
    | 13, _ => part_13_o3_d13
    | 14, _ => part_13_o3_d14
    | 15, _ => part_13_o3_d15
    | 16, _ => part_13_o3_d16
    | 17, _ => part_13_o3_d17
    | 18, _ => part_13_o3_d18
    | 19, _ => part_13_o3_d19
    | 20, _ => part_13_o3_d20
    | j + 21, h => absurd h (by omega))

def part_13_c7 : Bool × ℕ × List W :=
  (cand 3 ((pairs inputs).getD 13 (0, 0, [])).1 ((pairs inputs).getD 13 (0, 0, [])).2.1 ((pairs inputs).getD 13 (0, 0, [])).2.2).getD 7 (false, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_13_o7 : optimized 7 part_13_c7.2.1 part_13_c7.2.2 = false := by
  decide +kernel

def part_13_c9 : Bool × ℕ × List W :=
  (cand 3 ((pairs inputs).getD 13 (0, 0, [])).1 ((pairs inputs).getD 13 (0, 0, [])).2.1 ((pairs inputs).getD 13 (0, 0, [])).2.2).getD 9 (false, 0, [])

def part_13_o9_n0 : W × W × List W := (pairs part_13_c9.2.2).getD 0 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_13_o9_d0 : dispatch part_13_c9.2.1 (optimized 6) (part_13_o9_n0).1 (part_13_o9_n0).2.1 (part_13_o9_n0).2.2 = false := by
  decide +kernel

def part_13_o9_n1 : W × W × List W := (pairs part_13_c9.2.2).getD 1 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_13_o9_d1 : dispatch part_13_c9.2.1 (optimized 6) (part_13_o9_n1).1 (part_13_o9_n1).2.1 (part_13_o9_n1).2.2 = false := by
  decide +kernel

def part_13_o9_n2 : W × W × List W := (pairs part_13_c9.2.2).getD 2 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_13_o9_d2 : dispatch part_13_c9.2.1 (optimized 6) (part_13_o9_n2).1 (part_13_o9_n2).2.1 (part_13_o9_n2).2.2 = false := by
  decide +kernel

def part_13_o9_n3 : W × W × List W := (pairs part_13_c9.2.2).getD 3 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_13_o9_d3 : dispatch part_13_c9.2.1 (optimized 6) (part_13_o9_n3).1 (part_13_o9_n3).2.1 (part_13_o9_n3).2.2 = false := by
  decide +kernel

def part_13_o9_n4 : W × W × List W := (pairs part_13_c9.2.2).getD 4 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_13_o9_d4 : dispatch part_13_c9.2.1 (optimized 6) (part_13_o9_n4).1 (part_13_o9_n4).2.1 (part_13_o9_n4).2.2 = false := by
  decide +kernel

def part_13_o9_n5 : W × W × List W := (pairs part_13_c9.2.2).getD 5 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_13_o9_d5 : dispatch part_13_c9.2.1 (optimized 6) (part_13_o9_n5).1 (part_13_o9_n5).2.1 (part_13_o9_n5).2.2 = false := by
  decide +kernel

def part_13_o9_n6 : W × W × List W := (pairs part_13_c9.2.2).getD 6 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_13_o9_d6 : dispatch part_13_c9.2.1 (optimized 6) (part_13_o9_n6).1 (part_13_o9_n6).2.1 (part_13_o9_n6).2.2 = false := by
  decide +kernel

def part_13_o9_n7 : W × W × List W := (pairs part_13_c9.2.2).getD 7 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_13_o9_d7 : dispatch part_13_c9.2.1 (optimized 6) (part_13_o9_n7).1 (part_13_o9_n7).2.1 (part_13_o9_n7).2.2 = false := by
  decide +kernel

def part_13_o9_n8 : W × W × List W := (pairs part_13_c9.2.2).getD 8 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_13_o9_d8 : dispatch part_13_c9.2.1 (optimized 6) (part_13_o9_n8).1 (part_13_o9_n8).2.1 (part_13_o9_n8).2.2 = false := by
  decide +kernel

def part_13_o9_n9 : W × W × List W := (pairs part_13_c9.2.2).getD 9 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_13_o9_d9 : dispatch part_13_c9.2.1 (optimized 6) (part_13_o9_n9).1 (part_13_o9_n9).2.1 (part_13_o9_n9).2.2 = false := by
  decide +kernel

def part_13_o9_n10 : W × W × List W := (pairs part_13_c9.2.2).getD 10 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_13_o9_d10 : dispatch part_13_c9.2.1 (optimized 6) (part_13_o9_n10).1 (part_13_o9_n10).2.1 (part_13_o9_n10).2.2 = false := by
  decide +kernel

def part_13_o9_n11 : W × W × List W := (pairs part_13_c9.2.2).getD 11 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_13_o9_d11 : dispatch part_13_c9.2.1 (optimized 6) (part_13_o9_n11).1 (part_13_o9_n11).2.1 (part_13_o9_n11).2.2 = false := by
  decide +kernel

def part_13_o9_n12 : W × W × List W := (pairs part_13_c9.2.2).getD 12 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_13_o9_d12 : dispatch part_13_c9.2.1 (optimized 6) (part_13_o9_n12).1 (part_13_o9_n12).2.1 (part_13_o9_n12).2.2 = false := by
  decide +kernel

def part_13_o9_n13 : W × W × List W := (pairs part_13_c9.2.2).getD 13 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_13_o9_d13 : dispatch part_13_c9.2.1 (optimized 6) (part_13_o9_n13).1 (part_13_o9_n13).2.1 (part_13_o9_n13).2.2 = false := by
  decide +kernel

def part_13_o9_n14 : W × W × List W := (pairs part_13_c9.2.2).getD 14 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_13_o9_d14 : dispatch part_13_c9.2.1 (optimized 6) (part_13_o9_n14).1 (part_13_o9_n14).2.1 (part_13_o9_n14).2.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem part_13_o9 : optimized 7 part_13_c9.2.1 part_13_c9.2.2 = false :=
  optimized_of_parts 6 part_13_c9.2.1 15 part_13_c9.2.2 (by decide +kernel) (by decide +kernel) (fun j hj => match j, hj with
    | 0, _ => part_13_o9_d0
    | 1, _ => part_13_o9_d1
    | 2, _ => part_13_o9_d2
    | 3, _ => part_13_o9_d3
    | 4, _ => part_13_o9_d4
    | 5, _ => part_13_o9_d5
    | 6, _ => part_13_o9_d6
    | 7, _ => part_13_o9_d7
    | 8, _ => part_13_o9_d8
    | 9, _ => part_13_o9_d9
    | 10, _ => part_13_o9_d10
    | 11, _ => part_13_o9_d11
    | 12, _ => part_13_o9_d12
    | 13, _ => part_13_o9_d13
    | 14, _ => part_13_o9_d14
    | j + 15, h => absurd h (by omega))

def part_13_c11 : Bool × ℕ × List W :=
  (cand 3 ((pairs inputs).getD 13 (0, 0, [])).1 ((pairs inputs).getD 13 (0, 0, [])).2.1 ((pairs inputs).getD 13 (0, 0, [])).2.2).getD 11 (false, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_13_o11 : optimized 7 part_13_c11.2.1 part_13_c11.2.2 = false := by
  decide +kernel

def part_13_c15 : Bool × ℕ × List W :=
  (cand 3 ((pairs inputs).getD 13 (0, 0, [])).1 ((pairs inputs).getD 13 (0, 0, [])).2.1 ((pairs inputs).getD 13 (0, 0, [])).2.2).getD 15 (false, 0, [])

def part_13_o15_n0 : W × W × List W := (pairs part_13_c15.2.2).getD 0 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_13_o15_d0 : dispatch part_13_c15.2.1 (optimized 6) (part_13_o15_n0).1 (part_13_o15_n0).2.1 (part_13_o15_n0).2.2 = false := by
  decide +kernel

def part_13_o15_n1 : W × W × List W := (pairs part_13_c15.2.2).getD 1 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_13_o15_d1 : dispatch part_13_c15.2.1 (optimized 6) (part_13_o15_n1).1 (part_13_o15_n1).2.1 (part_13_o15_n1).2.2 = false := by
  decide +kernel

def part_13_o15_n2 : W × W × List W := (pairs part_13_c15.2.2).getD 2 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_13_o15_d2 : dispatch part_13_c15.2.1 (optimized 6) (part_13_o15_n2).1 (part_13_o15_n2).2.1 (part_13_o15_n2).2.2 = false := by
  decide +kernel

def part_13_o15_n3 : W × W × List W := (pairs part_13_c15.2.2).getD 3 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_13_o15_d3 : dispatch part_13_c15.2.1 (optimized 6) (part_13_o15_n3).1 (part_13_o15_n3).2.1 (part_13_o15_n3).2.2 = false := by
  decide +kernel

def part_13_o15_n4 : W × W × List W := (pairs part_13_c15.2.2).getD 4 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_13_o15_d4 : dispatch part_13_c15.2.1 (optimized 6) (part_13_o15_n4).1 (part_13_o15_n4).2.1 (part_13_o15_n4).2.2 = false := by
  decide +kernel

def part_13_o15_n5 : W × W × List W := (pairs part_13_c15.2.2).getD 5 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_13_o15_d5 : dispatch part_13_c15.2.1 (optimized 6) (part_13_o15_n5).1 (part_13_o15_n5).2.1 (part_13_o15_n5).2.2 = false := by
  decide +kernel

def part_13_o15_n6 : W × W × List W := (pairs part_13_c15.2.2).getD 6 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_13_o15_d6 : dispatch part_13_c15.2.1 (optimized 6) (part_13_o15_n6).1 (part_13_o15_n6).2.1 (part_13_o15_n6).2.2 = false := by
  decide +kernel

def part_13_o15_n7 : W × W × List W := (pairs part_13_c15.2.2).getD 7 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_13_o15_d7 : dispatch part_13_c15.2.1 (optimized 6) (part_13_o15_n7).1 (part_13_o15_n7).2.1 (part_13_o15_n7).2.2 = false := by
  decide +kernel

def part_13_o15_n8 : W × W × List W := (pairs part_13_c15.2.2).getD 8 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_13_o15_d8 : dispatch part_13_c15.2.1 (optimized 6) (part_13_o15_n8).1 (part_13_o15_n8).2.1 (part_13_o15_n8).2.2 = false := by
  decide +kernel

def part_13_o15_n9 : W × W × List W := (pairs part_13_c15.2.2).getD 9 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_13_o15_d9 : dispatch part_13_c15.2.1 (optimized 6) (part_13_o15_n9).1 (part_13_o15_n9).2.1 (part_13_o15_n9).2.2 = false := by
  decide +kernel

def part_13_o15_n10 : W × W × List W := (pairs part_13_c15.2.2).getD 10 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_13_o15_d10 : dispatch part_13_c15.2.1 (optimized 6) (part_13_o15_n10).1 (part_13_o15_n10).2.1 (part_13_o15_n10).2.2 = false := by
  decide +kernel

def part_13_o15_n11 : W × W × List W := (pairs part_13_c15.2.2).getD 11 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_13_o15_d11 : dispatch part_13_c15.2.1 (optimized 6) (part_13_o15_n11).1 (part_13_o15_n11).2.1 (part_13_o15_n11).2.2 = false := by
  decide +kernel

def part_13_o15_n12 : W × W × List W := (pairs part_13_c15.2.2).getD 12 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_13_o15_d12 : dispatch part_13_c15.2.1 (optimized 6) (part_13_o15_n12).1 (part_13_o15_n12).2.1 (part_13_o15_n12).2.2 = false := by
  decide +kernel

def part_13_o15_n13 : W × W × List W := (pairs part_13_c15.2.2).getD 13 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_13_o15_d13 : dispatch part_13_c15.2.1 (optimized 6) (part_13_o15_n13).1 (part_13_o15_n13).2.1 (part_13_o15_n13).2.2 = false := by
  decide +kernel

def part_13_o15_n14 : W × W × List W := (pairs part_13_c15.2.2).getD 14 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_13_o15_d14 : dispatch part_13_c15.2.1 (optimized 6) (part_13_o15_n14).1 (part_13_o15_n14).2.1 (part_13_o15_n14).2.2 = false := by
  decide +kernel

def part_13_o15_n15 : W × W × List W := (pairs part_13_c15.2.2).getD 15 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_13_o15_d15 : dispatch part_13_c15.2.1 (optimized 6) (part_13_o15_n15).1 (part_13_o15_n15).2.1 (part_13_o15_n15).2.2 = false := by
  decide +kernel

def part_13_o15_n16 : W × W × List W := (pairs part_13_c15.2.2).getD 16 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_13_o15_d16 : dispatch part_13_c15.2.1 (optimized 6) (part_13_o15_n16).1 (part_13_o15_n16).2.1 (part_13_o15_n16).2.2 = false := by
  decide +kernel

def part_13_o15_n17 : W × W × List W := (pairs part_13_c15.2.2).getD 17 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_13_o15_d17 : dispatch part_13_c15.2.1 (optimized 6) (part_13_o15_n17).1 (part_13_o15_n17).2.1 (part_13_o15_n17).2.2 = false := by
  decide +kernel

def part_13_o15_n18 : W × W × List W := (pairs part_13_c15.2.2).getD 18 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_13_o15_d18 : dispatch part_13_c15.2.1 (optimized 6) (part_13_o15_n18).1 (part_13_o15_n18).2.1 (part_13_o15_n18).2.2 = false := by
  decide +kernel

def part_13_o15_n19 : W × W × List W := (pairs part_13_c15.2.2).getD 19 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_13_o15_d19 : dispatch part_13_c15.2.1 (optimized 6) (part_13_o15_n19).1 (part_13_o15_n19).2.1 (part_13_o15_n19).2.2 = false := by
  decide +kernel

def part_13_o15_n20 : W × W × List W := (pairs part_13_c15.2.2).getD 20 (0, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_13_o15_d20 : dispatch part_13_c15.2.1 (optimized 6) (part_13_o15_n20).1 (part_13_o15_n20).2.1 (part_13_o15_n20).2.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem part_13_o15 : optimized 7 part_13_c15.2.1 part_13_c15.2.2 = false :=
  optimized_of_parts 6 part_13_c15.2.1 21 part_13_c15.2.2 (by decide +kernel) (by decide +kernel) (fun j hj => match j, hj with
    | 0, _ => part_13_o15_d0
    | 1, _ => part_13_o15_d1
    | 2, _ => part_13_o15_d2
    | 3, _ => part_13_o15_d3
    | 4, _ => part_13_o15_d4
    | 5, _ => part_13_o15_d5
    | 6, _ => part_13_o15_d6
    | 7, _ => part_13_o15_d7
    | 8, _ => part_13_o15_d8
    | 9, _ => part_13_o15_d9
    | 10, _ => part_13_o15_d10
    | 11, _ => part_13_o15_d11
    | 12, _ => part_13_o15_d12
    | 13, _ => part_13_o15_d13
    | 14, _ => part_13_o15_d14
    | 15, _ => part_13_o15_d15
    | 16, _ => part_13_o15_d16
    | 17, _ => part_13_o15_d17
    | 18, _ => part_13_o15_d18
    | 19, _ => part_13_o15_d19
    | 20, _ => part_13_o15_d20
    | j + 21, h => absurd h (by omega))

set_option maxRecDepth 32000 in
theorem part_13 : dispatch 3 (optimized 7) ((pairs inputs).getD 13 (0, 0, [])).1 ((pairs inputs).getD 13 (0, 0, [])).2.1 ((pairs inputs).getD 13 (0, 0, [])).2.2 = false :=
  cand_of_idx 3 (optimized 7) ((pairs inputs).getD 13 (0, 0, [])).1 ((pairs inputs).getD 13 (0, 0, [])).2.1 ((pairs inputs).getD 13 (0, 0, [])).2.2 (fun i hi => match i, hi with
    | 0, _ => fun hc => absurd hc (by decide +kernel)
    | 1, _ => fun _ => part_13_o1
    | 2, _ => fun hc => absurd hc (by decide +kernel)
    | 3, _ => fun _ => part_13_o3
    | 4, _ => fun hc => absurd hc (by decide +kernel)
    | 5, _ => fun hc => absurd hc (by decide +kernel)
    | 6, _ => fun hc => absurd hc (by decide +kernel)
    | 7, _ => fun _ => part_13_o7
    | 8, _ => fun hc => absurd hc (by decide +kernel)
    | 9, _ => fun _ => part_13_o9
    | 10, _ => fun hc => absurd hc (by decide +kernel)
    | 11, _ => fun _ => part_13_o11
    | 12, _ => fun hc => absurd hc (by decide +kernel)
    | 13, _ => fun hc => absurd hc (by decide +kernel)
    | 14, _ => fun hc => absurd hc (by decide +kernel)
    | 15, _ => fun _ => part_13_o15
    | i + 16, h => absurd h (by omega))

def part_14_c3 : Bool × ℕ × List W :=
  (cand 3 ((pairs inputs).getD 14 (0, 0, [])).1 ((pairs inputs).getD 14 (0, 0, [])).2.1 ((pairs inputs).getD 14 (0, 0, [])).2.2).getD 3 (false, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_14_o3 : optimized 7 part_14_c3.2.1 part_14_c3.2.2 = false := by
  decide +kernel

def part_14_c7 : Bool × ℕ × List W :=
  (cand 3 ((pairs inputs).getD 14 (0, 0, [])).1 ((pairs inputs).getD 14 (0, 0, [])).2.1 ((pairs inputs).getD 14 (0, 0, [])).2.2).getD 7 (false, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_14_o7 : optimized 7 part_14_c7.2.1 part_14_c7.2.2 = false := by
  decide +kernel

def part_14_c11 : Bool × ℕ × List W :=
  (cand 3 ((pairs inputs).getD 14 (0, 0, [])).1 ((pairs inputs).getD 14 (0, 0, [])).2.1 ((pairs inputs).getD 14 (0, 0, [])).2.2).getD 11 (false, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_14_o11 : optimized 7 part_14_c11.2.1 part_14_c11.2.2 = false := by
  decide +kernel

def part_14_c15 : Bool × ℕ × List W :=
  (cand 3 ((pairs inputs).getD 14 (0, 0, [])).1 ((pairs inputs).getD 14 (0, 0, [])).2.1 ((pairs inputs).getD 14 (0, 0, [])).2.2).getD 15 (false, 0, [])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem part_14_o15 : optimized 7 part_14_c15.2.1 part_14_c15.2.2 = false := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem part_14 : dispatch 3 (optimized 7) ((pairs inputs).getD 14 (0, 0, [])).1 ((pairs inputs).getD 14 (0, 0, [])).2.1 ((pairs inputs).getD 14 (0, 0, [])).2.2 = false :=
  cand_of_idx 3 (optimized 7) ((pairs inputs).getD 14 (0, 0, [])).1 ((pairs inputs).getD 14 (0, 0, [])).2.1 ((pairs inputs).getD 14 (0, 0, [])).2.2 (fun i hi => match i, hi with
    | 0, _ => fun hc => absurd hc (by decide +kernel)
    | 1, _ => fun hc => absurd hc (by decide +kernel)
    | 2, _ => fun hc => absurd hc (by decide +kernel)
    | 3, _ => fun _ => part_14_o3
    | 4, _ => fun hc => absurd hc (by decide +kernel)
    | 5, _ => fun hc => absurd hc (by decide +kernel)
    | 6, _ => fun hc => absurd hc (by decide +kernel)
    | 7, _ => fun _ => part_14_o7
    | 8, _ => fun hc => absurd hc (by decide +kernel)
    | 9, _ => fun hc => absurd hc (by decide +kernel)
    | 10, _ => fun hc => absurd hc (by decide +kernel)
    | 11, _ => fun _ => part_14_o11
    | 12, _ => fun hc => absurd hc (by decide +kernel)
    | 13, _ => fun hc => absurd hc (by decide +kernel)
    | 14, _ => fun hc => absurd hc (by decide +kernel)
    | 15, _ => fun _ => part_14_o15
    | i + 16, h => absurd h (by omega))

theorem pairs_count : (pairs inputs).length = 15 := by decide +kernel

theorem parts : ∀ j : ℕ, j < 15 → dispatch 3 (optimized 7) ((pairs inputs).getD j (0, 0, [])).1
    ((pairs inputs).getD j (0, 0, [])).2.1 ((pairs inputs).getD j (0, 0, [])).2.2 = false
  | 0, _ => part_0
  | 1, _ => part_1
  | 2, _ => part_2
  | 3, _ => part_3
  | 4, _ => part_4
  | 5, _ => part_5
  | 6, _ => part_6
  | 7, _ => part_7
  | 8, _ => part_8
  | 9, _ => part_9
  | 10, _ => part_10
  | 11, _ => part_11
  | 12, _ => part_12
  | 13, _ => part_13
  | 14, _ => part_14
  | j + 15, h => absurd h (by omega)

set_option maxRecDepth 8000 in
theorem only_root : inputs.sublists.filter
    (fun ws => decide (ws.length ≤ 8 + 1) && (cuts ws == -1)) = [inputs] := by
  decide +kernel

theorem reject_small : search 8 inputs = false := by
  have hdone : (inputs == [goal] || inputs == [~~~goal]) = false := by decide +kernel
  have hopt : optimized (7 + 1) 3 inputs = false := by
    simp only [optimized, hdone, Bool.false_or]
    rw [List.any_eq_false]
    intro p hp
    obtain ⟨j, hj, hpj⟩ := List.getElem_of_mem hp
    have h := parts j (by rw [← pairs_count]; exact hj)
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some, hpj] at h
    obtain ⟨a, b, r⟩ := p
    exact fun hc => Bool.false_ne_true (h.symm.trans hc)
  rw [search, List.any_eq_false]
  intro ws hws hc
  cases hcond : (decide (ws.length ≤ 8 + 1) && (cuts ws == -1)) with
  | false =>
    rw [hcond, Bool.false_and] at hc
    exact Bool.false_ne_true hc
  | true =>
    have hroot : ws ∈ inputs.sublists.filter
        (fun ws => decide (ws.length ≤ 8 + 1) && (cuts ws == -1)) := List.mem_filter.mpr ⟨hws, hcond⟩
    rw [only_root, List.mem_singleton] at hroot
    subst hroot
    rw [hcond, Bool.true_and] at hc
    exact Bool.false_ne_true (hopt.symm.trans hc)

theorem no_small (t : W) (sign : t = goal ∨ t = ~~~goal)
    (run : build basicOps t 8 inputs.toFinset) : False :=
  Bool.noConfusion ((search_complete sign 8 inputs inputs_distinct run).symm.trans reject_small)

-- An AND/OR gate list of size 9; the output is the wire produced by the last gate.
def witness : List Gate := [⟨.or, [0, 1]⟩, ⟨.or, [0, 2]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [1, 8]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [2, 10]⟩, ⟨.and, [6, 11]⟩, ⟨.and, [7, 9]⟩, ⟨.or, [12, 13]⟩]

theorem witness_mono : ∀ g ∈ witness, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2 := by
  simp [witness]

theorem witness_size : witness.length = 9 := rfl

set_option maxHeartbeats 0 in
theorem witness_eval : ∀ x : Fin 6 → Bool, Circuit.eval ⟨witness, 14⟩ (List.ofFn x) = targetFun x := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem table_eq : ∀ x : Fin 6 → Bool,
    (18368193764639959272 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x) = targetFun x := by
  decide +kernel

theorem witness_fanin : PEqualNP.MetaComplexity.FanInTwo ⟨witness, 14⟩ := by
  unfold PEqualNP.MetaComplexity.FanInTwo
  intro g hg
  obtain ⟨hop, hlen⟩ := witness_mono g hg
  refine ⟨?_, hlen⟩
  rcases hop with h | h <;> simp [h]

theorem value_upper : PEqualNP.MetaComplexity.HasCircuitSize 6
    (fun x : Fin 6 → Bool => (18368193764639959272 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 :=
  ⟨⟨witness, 14⟩, witness_fanin, by decide, fun x => (witness_eval x).trans (table_eq x).symm⟩

theorem value_lower (t : ℕ) (h : PEqualNP.MetaComplexity.HasCircuitSize 6
    (fun x : Fin 6 → Bool => (18368193764639959272 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t) : 9 ≤ t := by
  obtain ⟨⟨gates, o⟩, hF, hs, hr⟩ := h
  have hF' : ∀ g ∈ gates, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧
      g.inputs.length ≤ 2 := hF
  have hg : ∀ g ∈ gates, legal g := by
    intro g hgm
    obtain ⟨hop, hlen⟩ := hF' g hgm
    unfold legal
    refine ⟨?_, hlen⟩
    exact hop
  have he : ∀ x : Fin 6 → Bool, Circuit.eval ⟨gates, o⟩ (List.ofFn x) = targetFun x :=
    fun x => (hr x).trans (table_eq x)
  have bound := bound_from_impossible 8 no_small gates o hg he
  have hle : binaryCost gates ≤ gates.length := by
    unfold binaryCost
    exact List.length_filter_le _ _
  have hsz : Circuit.size ⟨gates, o⟩ = gates.length := rfl
  omega

end PEqualNP.Outside.V_meta_77405__k9

theorem PEqualNP.Outside.V_meta_77405__k9 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18368193764639959272 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18368193764639959272 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 9 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_77405__k9.value_upper, PEqualNP.Outside.V_meta_77405__k9.value_lower⟩
