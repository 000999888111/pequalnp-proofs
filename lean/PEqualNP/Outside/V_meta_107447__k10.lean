import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_107447__k10_aux.Floor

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

abbrev W := BitVec 256

def ops (x y : W) : List W := [x &&& y, x ||| y, x &&& ~~~y, y &&& ~~~x]
def sep (x : W) : BitVec 128 := ((x >>> 128) ^^^ x).setWidth 128
def cuts (ws : List W) : BitVec 128 := ws.foldr (fun w v => sep w ||| v) 0
def goal : W := (-1 : BitVec 128) ++ (0 : BitVec 128)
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

def differs (i : Fin 128) (w : W) : Prop :=
  w.getLsbD (128+i.val) ≠ w.getLsbD i.val

theorem ops_differs (i : Fin 128) (a b : W) (z : W) (hz : z ∈ basicOps a b)
    (hd : differs i z) : differs i a ∨ differs i b := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  by_contra! fail
  obtain ⟨ha,hb⟩ := fail
  apply hd
  unfold differs at ha hb
  simp only [not_not] at ha hb
  have hi : 128+i.val < 256 := by omega
  have hi' : i.val < 256 := by omega
  rcases hz with rfl | rfl | rfl | rfl <;>
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, hi, hi', decide_true,
      Bool.true_and, ha, hb]

theorem cuts_spec (ws : List W) (i : Fin 128) :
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
  change (cuts ws)[j] = (BitVec.allOnes 128)[j]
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
  · change reachable av (BitVec.allOnes 256 &&& y)
    rw [BitVec.allOnes_and]; exact .inl hy
  rcases hy with rfl|rfl|⟨b,hb,eb⟩
  · rw [show x &&& (0 : W) = 0 from BitVec.and_zero]; exact .inl const
  · change reachable av (x &&& BitVec.allOnes 256)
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

private def bit (k : Fin 256) (z : W) : Bool := z[k.val]
private def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private theorem read_bit (w : List W) (i : ℕ) (k : Fin 256) :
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
theorem action_spec (w : List W) (g : Gate) (hg : legal g) (k : Fin 256) :
    step (w.map (bit k)) g = (w ++ [action w g]).map (bit k) := by
  obtain ⟨op,args⟩ := g
  obtain ⟨hop,cap⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change args.length ≤ 2 at cap
  rcases args with _|⟨i,_|⟨j,_|⟨u,tail⟩⟩⟩ <;> simp at cap
  all_goals have bit0 : (0 : W)[k.val] = false := by change (0#256)[k.val] = false; simp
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

set_option maxRecDepth 4000 in
theorem compile_pos (gs : List Gate) (out : ℕ) (hg : ∀ g ∈ gs, legal g)
    (w : List W) (av : Finset W) (hw : ∀ u ∈ w, holds av u)
    (he : ∀ k, (gs.foldl step (w.map (bit k))).getD out false = bit k (goal)) :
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
    have nextEval : ∀ k, (gs.foldl step ((w ++ [z]).map (bit k))).getD out false = bit k (goal) := by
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

end PEqualNP.Outside.V_meta_107447__k10_aux.Floor

namespace PEqualNP.Outside.V_meta_107447__k10_aux.Free
open PEqualNP.Outside.V_meta_107447__k10_aux.Floor
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def samples : List W := [
(0xffffffffff90deff#64 ++ 0xf0dbc86e945cef87#64 ++ 0xffffffffffb146f1#64 ++ 0x7059ca6a045cab87#64: BitVec 256),
(0x000000000053eb33#64 ++ 0x994a627e5c763d70#64 ++ 0x00000000000fff01#64 ++ 0x8c5a626e1c760c70#64: BitVec 256),
(0xffffffffffa0defe#64 ++ 0xf25bd5d7f48feccb#64 ++ 0xffffffffff82987e#64 ++ 0x005b85ddf00fe44b#64: BitVec 256),
(0xffffffffffbc14d4#64 ++ 0x2fb49cee237a52cf#64 ++ 0xffffffffffb41f80#64 ++ 0x0f9c1c2e235250c7#64: BitVec 256),
(0xffffffffffcc0068#64 ++ 0x4fa5096f8ba38f4f#64 ++ 0xffffffffffc8e000#64 ++ 0x0fe0084f89a30f0b#64: BitVec 256),
(0x000000000073ffff#64 ++ 0xf05bf797fcdfffb6#64 ++ 0x000000000070ffff#64 ++ 0xf0001f87d4caffa4#64: BitVec 256),
(0xffffffffffff2101#64 ++ 0x0fa43ff96bf313fd#64 ++ 0x00000000007f0000#64 ++ 0x000011f06ab113dc#64: BitVec 256)]

def probe (next : Nat → List W → Bool) (extra : Nat) (ws : List W) : Bool :=
  (ws == [goal] || ws == [~~~goal]) ||
    (pairs ws).any (fun (a,b,r) => dispatch extra next a b r)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem probe_complete {g : W} (hg : g = goal ∨ g = ~~~goal)
    {k extra : Nat} (ws : List W) (next : Nat → List W → Bool) (hn : ws.Nodup)
    (room : extra + ws.length = k + 2) (h : live basicOps g (k+1) ws.toFinset)
    (hnext : ∀ (w : List W) (e : Nat), w.Nodup → e+w.length=k+1 →
      live basicOps g k w.toFinset → next e w = true) : probe next extra ws = true := by
  rcases first_live h with done | ⟨a, ha, b, hb, hab, z, hz, hout, needed, hs, tail⟩
  · rcases hg with rfl | rfl <;> simp [probe, singleton_list hn done]
  · obtain ⟨r, hm, hp⟩ := pick_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab
    have go {a b : W} (perm : ws.Perm (a :: b :: r))
        (hset : ws.toFinset = insert a (insert b needed)) (hop : z ∈ basicOps a b) :
        dispatch extra next a b r = true := by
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
      apply dispatch_complete (k := k) (extra := extra) next hop hk (by omega) (by omega) (cuts_full hg hl)
      apply hnext _ _ hnd _ hl
      simp; omega
    simp only [probe, Bool.or_eq_true, List.any_eq_true]
    right
    rcases hm with direct | swap
    · exact ⟨(a, b, r), direct, go hp hs hz⟩
    · exact ⟨(b, a, r), swap, go (hp.trans (.swap _ _ _)) (by rw [hs, Finset.insert_comm]) (ops_swap a b ▸ hz)⟩

def front0 : List W := [
(0x0000000000000000#64 ++ 0x0900006800200040#64 ++ 0x00000000000f0000#64 ++ 0x0c5a606808340050#64: BitVec 256),
(0x000000000053eb33#64 ++ 0x994a627e5c763d70#64 ++ 0x00000000000fff01#64 ++ 0x8c5a626e1c760c70#64: BitVec 256),
(0x000000000073ffff#64 ++ 0xf05bf797fcdfffb6#64 ++ 0x000000000070ffff#64 ++ 0xf0001f87d4caffa4#64: BitVec 256),
(0xffffffffff90deff#64 ++ 0xf0dbc86e945cef87#64 ++ 0xffffffffffb146f1#64 ++ 0x7059ca6a045cab87#64: BitVec 256),
(0xffffffffffa0defe#64 ++ 0xf25bd5d7f48feccb#64 ++ 0xffffffffff82987e#64 ++ 0x005b85ddf00fe44b#64: BitVec 256),
(0xffffffffffbc14d4#64 ++ 0x2fb49cee237a52cf#64 ++ 0xffffffffffb41f80#64 ++ 0x0f9c1c2e235250c7#64: BitVec 256),
(0xffffffffffcc0068#64 ++ 0x4fa5096f8ba38f4f#64 ++ 0xffffffffffc8e000#64 ++ 0x0fe0084f89a30f0b#64: BitVec 256),
(0xffffffffffff2101#64 ++ 0x0fa43ff96bf313fd#64 ++ 0x00000000007f0000#64 ++ 0x000011f06ab113dc#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject0 : optimized 7 (8-front0.length) front0 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live0 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 7 front0.toFinset := by
  intro h
  have yes := optimized_complete hg 7 front0 (8-front0.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject0] at yes
  contradiction

def front1 : List W := [
(0x0000000000000068#64 ++ 0x4001000680008c02#64 ++ 0xffffffffff80e000#64 ++ 0x0fe0080f81020c03#64: BitVec 256),
(0x000000000053eb33#64 ++ 0x994a627e5c763d70#64 ++ 0x00000000000fff01#64 ++ 0x8c5a626e1c760c70#64: BitVec 256),
(0x000000000073ffff#64 ++ 0xf05bf797fcdfffb6#64 ++ 0x000000000070ffff#64 ++ 0xf0001f87d4caffa4#64: BitVec 256),
(0xffffffffff90deff#64 ++ 0xf0dbc86e945cef87#64 ++ 0xffffffffffb146f1#64 ++ 0x7059ca6a045cab87#64: BitVec 256),
(0xffffffffffa0defe#64 ++ 0xf25bd5d7f48feccb#64 ++ 0xffffffffff82987e#64 ++ 0x005b85ddf00fe44b#64: BitVec 256),
(0xffffffffffbc14d4#64 ++ 0x2fb49cee237a52cf#64 ++ 0xffffffffffb41f80#64 ++ 0x0f9c1c2e235250c7#64: BitVec 256),
(0xffffffffffcc0068#64 ++ 0x4fa5096f8ba38f4f#64 ++ 0xffffffffffc8e000#64 ++ 0x0fe0084f89a30f0b#64: BitVec 256),
(0xffffffffffff2101#64 ++ 0x0fa43ff96bf313fd#64 ++ 0x00000000007f0000#64 ++ 0x000011f06ab113dc#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject1 : optimized 7 (8-front1.length) front1 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live1 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 7 front1.toFinset := by
  intro h
  have yes := optimized_complete hg 7 front1 (8-front1.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject1] at yes
  contradiction

def front2 : List W := [
(0x00000000000014d4#64 ++ 0x2010800600084002#64 ++ 0xffffffffff801f80#64 ++ 0x0f9c0c0e01424003#64: BitVec 256),
(0x000000000053eb33#64 ++ 0x994a627e5c763d70#64 ++ 0x00000000000fff01#64 ++ 0x8c5a626e1c760c70#64: BitVec 256),
(0x000000000073ffff#64 ++ 0xf05bf797fcdfffb6#64 ++ 0x000000000070ffff#64 ++ 0xf0001f87d4caffa4#64: BitVec 256),
(0xffffffffff90deff#64 ++ 0xf0dbc86e945cef87#64 ++ 0xffffffffffb146f1#64 ++ 0x7059ca6a045cab87#64: BitVec 256),
(0xffffffffffa0defe#64 ++ 0xf25bd5d7f48feccb#64 ++ 0xffffffffff82987e#64 ++ 0x005b85ddf00fe44b#64: BitVec 256),
(0xffffffffffbc14d4#64 ++ 0x2fb49cee237a52cf#64 ++ 0xffffffffffb41f80#64 ++ 0x0f9c1c2e235250c7#64: BitVec 256),
(0xffffffffffcc0068#64 ++ 0x4fa5096f8ba38f4f#64 ++ 0xffffffffffc8e000#64 ++ 0x0fe0084f89a30f0b#64: BitVec 256),
(0xffffffffffff2101#64 ++ 0x0fa43ff96bf313fd#64 ++ 0x00000000007f0000#64 ++ 0x000011f06ab113dc#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject2 : optimized 7 (8-front2.length) front2 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live2 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 7 front2.toFinset := by
  intro h
  have yes := optimized_complete hg 7 front2 (8-front2.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject2] at yes
  contradiction

def front3 : List W := [
(0x000000000000ca2a#64 ++ 0xd04b4111d485ac00#64 ++ 0x000000000002807e#64 ++ 0x004381d1d00da408#64: BitVec 256),
(0x000000000053eb33#64 ++ 0x994a627e5c763d70#64 ++ 0x00000000000fff01#64 ++ 0x8c5a626e1c760c70#64: BitVec 256),
(0x000000000073ffff#64 ++ 0xf05bf797fcdfffb6#64 ++ 0x000000000070ffff#64 ++ 0xf0001f87d4caffa4#64: BitVec 256),
(0xffffffffff90deff#64 ++ 0xf0dbc86e945cef87#64 ++ 0xffffffffffb146f1#64 ++ 0x7059ca6a045cab87#64: BitVec 256),
(0xffffffffffa0defe#64 ++ 0xf25bd5d7f48feccb#64 ++ 0xffffffffff82987e#64 ++ 0x005b85ddf00fe44b#64: BitVec 256),
(0xffffffffffbc14d4#64 ++ 0x2fb49cee237a52cf#64 ++ 0xffffffffffb41f80#64 ++ 0x0f9c1c2e235250c7#64: BitVec 256),
(0xffffffffffcc0068#64 ++ 0x4fa5096f8ba38f4f#64 ++ 0xffffffffffc8e000#64 ++ 0x0fe0084f89a30f0b#64: BitVec 256),
(0xffffffffffff2101#64 ++ 0x0fa43ff96bf313fd#64 ++ 0x00000000007f0000#64 ++ 0x000011f06ab113dc#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject3 : optimized 7 (8-front3.length) front3 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live3 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 7 front3.toFinset := by
  intro h
  have yes := optimized_complete hg 7 front3 (8-front3.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject3] at yes
  contradiction

def front4 : List W := [
(0x000000000000ca2b#64 ++ 0xd04b40009404ad00#64 ++ 0x0000000000014071#64 ++ 0x7041c240040cab00#64: BitVec 256),
(0x000000000053eb33#64 ++ 0x994a627e5c763d70#64 ++ 0x00000000000fff01#64 ++ 0x8c5a626e1c760c70#64: BitVec 256),
(0x000000000073ffff#64 ++ 0xf05bf797fcdfffb6#64 ++ 0x000000000070ffff#64 ++ 0xf0001f87d4caffa4#64: BitVec 256),
(0xffffffffff90deff#64 ++ 0xf0dbc86e945cef87#64 ++ 0xffffffffffb146f1#64 ++ 0x7059ca6a045cab87#64: BitVec 256),
(0xffffffffffa0defe#64 ++ 0xf25bd5d7f48feccb#64 ++ 0xffffffffff82987e#64 ++ 0x005b85ddf00fe44b#64: BitVec 256),
(0xffffffffffbc14d4#64 ++ 0x2fb49cee237a52cf#64 ++ 0xffffffffffb41f80#64 ++ 0x0f9c1c2e235250c7#64: BitVec 256),
(0xffffffffffcc0068#64 ++ 0x4fa5096f8ba38f4f#64 ++ 0xffffffffffc8e000#64 ++ 0x0fe0084f89a30f0b#64: BitVec 256),
(0xffffffffffff2101#64 ++ 0x0fa43ff96bf313fd#64 ++ 0x00000000007f0000#64 ++ 0x000011f06ab113dc#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject4 : optimized 7 (8-front4.length) front4 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live4 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 7 front4.toFinset := by
  intro h
  have yes := optimized_complete hg 7 front4 (8-front4.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject4] at yes
  contradiction

def front5 : List W := [
(0x000000000000ca32#64 ++ 0x904a400614042c00#64 ++ 0x000000000000ff01#64 ++ 0x8c5a620e14460c20#64: BitVec 256),
(0x000000000053eb33#64 ++ 0x994a627e5c763d70#64 ++ 0x00000000000fff01#64 ++ 0x8c5a626e1c760c70#64: BitVec 256),
(0x000000000073ffff#64 ++ 0xf05bf797fcdfffb6#64 ++ 0x000000000070ffff#64 ++ 0xf0001f87d4caffa4#64: BitVec 256),
(0xffffffffff90deff#64 ++ 0xf0dbc86e945cef87#64 ++ 0xffffffffffb146f1#64 ++ 0x7059ca6a045cab87#64: BitVec 256),
(0xffffffffffa0defe#64 ++ 0xf25bd5d7f48feccb#64 ++ 0xffffffffff82987e#64 ++ 0x005b85ddf00fe44b#64: BitVec 256),
(0xffffffffffbc14d4#64 ++ 0x2fb49cee237a52cf#64 ++ 0xffffffffffb41f80#64 ++ 0x0f9c1c2e235250c7#64: BitVec 256),
(0xffffffffffcc0068#64 ++ 0x4fa5096f8ba38f4f#64 ++ 0xffffffffffc8e000#64 ++ 0x0fe0084f89a30f0b#64: BitVec 256),
(0xffffffffffff2101#64 ++ 0x0fa43ff96bf313fd#64 ++ 0x00000000007f0000#64 ++ 0x000011f06ab113dc#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject5 : optimized 7 (8-front5.length) front5 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live5 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 7 front5.toFinset := by
  intro h
  have yes := optimized_complete hg 7 front5 (8-front5.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject5] at yes
  contradiction

def front6 : List W := [
(0x000000000000ca32#64 ++ 0x904a405654062c40#64 ++ 0x0000000000029800#64 ++ 0x005a004c10060440#64: BitVec 256),
(0x000000000053eb33#64 ++ 0x994a627e5c763d70#64 ++ 0x00000000000fff01#64 ++ 0x8c5a626e1c760c70#64: BitVec 256),
(0x000000000073ffff#64 ++ 0xf05bf797fcdfffb6#64 ++ 0x000000000070ffff#64 ++ 0xf0001f87d4caffa4#64: BitVec 256),
(0xffffffffff90deff#64 ++ 0xf0dbc86e945cef87#64 ++ 0xffffffffffb146f1#64 ++ 0x7059ca6a045cab87#64: BitVec 256),
(0xffffffffffa0defe#64 ++ 0xf25bd5d7f48feccb#64 ++ 0xffffffffff82987e#64 ++ 0x005b85ddf00fe44b#64: BitVec 256),
(0xffffffffffbc14d4#64 ++ 0x2fb49cee237a52cf#64 ++ 0xffffffffffb41f80#64 ++ 0x0f9c1c2e235250c7#64: BitVec 256),
(0xffffffffffcc0068#64 ++ 0x4fa5096f8ba38f4f#64 ++ 0xffffffffffc8e000#64 ++ 0x0fe0084f89a30f0b#64: BitVec 256),
(0xffffffffffff2101#64 ++ 0x0fa43ff96bf313fd#64 ++ 0x00000000007f0000#64 ++ 0x000011f06ab113dc#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject6 : optimized 7 (8-front6.length) front6 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live6 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 7 front6.toFinset := by
  intro h
  have yes := optimized_complete hg 7 front6 (8-front6.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject6] at yes
  contradiction

def front7 : List W := [
(0x000000000000defe#64 ++ 0xf05bc006940cec02#64 ++ 0x000000000000ffff#64 ++ 0xf0000e07944aec20#64: BitVec 256),
(0x000000000053eb33#64 ++ 0x994a627e5c763d70#64 ++ 0x00000000000fff01#64 ++ 0x8c5a626e1c760c70#64: BitVec 256),
(0x000000000073ffff#64 ++ 0xf05bf797fcdfffb6#64 ++ 0x000000000070ffff#64 ++ 0xf0001f87d4caffa4#64: BitVec 256),
(0xffffffffff90deff#64 ++ 0xf0dbc86e945cef87#64 ++ 0xffffffffffb146f1#64 ++ 0x7059ca6a045cab87#64: BitVec 256),
(0xffffffffffa0defe#64 ++ 0xf25bd5d7f48feccb#64 ++ 0xffffffffff82987e#64 ++ 0x005b85ddf00fe44b#64: BitVec 256),
(0xffffffffffbc14d4#64 ++ 0x2fb49cee237a52cf#64 ++ 0xffffffffffb41f80#64 ++ 0x0f9c1c2e235250c7#64: BitVec 256),
(0xffffffffffcc0068#64 ++ 0x4fa5096f8ba38f4f#64 ++ 0xffffffffffc8e000#64 ++ 0x0fe0084f89a30f0b#64: BitVec 256),
(0xffffffffffff2101#64 ++ 0x0fa43ff96bf313fd#64 ++ 0x00000000007f0000#64 ++ 0x000011f06ab113dc#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject7 : optimized 7 (8-front7.length) front7 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live7 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 7 front7.toFinset := by
  intro h
  have yes := optimized_complete hg 7 front7 (8-front7.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject7] at yes
  contradiction

def front8 : List W := [
(0x000000000000defe#64 ++ 0xf05bc006940cec02#64 ++ 0xffffffffff8046f1#64 ++ 0x7059ca0a044ca803#64: BitVec 256),
(0x000000000053eb33#64 ++ 0x994a627e5c763d70#64 ++ 0x00000000000fff01#64 ++ 0x8c5a626e1c760c70#64: BitVec 256),
(0x000000000073ffff#64 ++ 0xf05bf797fcdfffb6#64 ++ 0x000000000070ffff#64 ++ 0xf0001f87d4caffa4#64: BitVec 256),
(0xffffffffff90deff#64 ++ 0xf0dbc86e945cef87#64 ++ 0xffffffffffb146f1#64 ++ 0x7059ca6a045cab87#64: BitVec 256),
(0xffffffffffa0defe#64 ++ 0xf25bd5d7f48feccb#64 ++ 0xffffffffff82987e#64 ++ 0x005b85ddf00fe44b#64: BitVec 256),
(0xffffffffffbc14d4#64 ++ 0x2fb49cee237a52cf#64 ++ 0xffffffffffb41f80#64 ++ 0x0f9c1c2e235250c7#64: BitVec 256),
(0xffffffffffcc0068#64 ++ 0x4fa5096f8ba38f4f#64 ++ 0xffffffffffc8e000#64 ++ 0x0fe0084f89a30f0b#64: BitVec 256),
(0xffffffffffff2101#64 ++ 0x0fa43ff96bf313fd#64 ++ 0x00000000007f0000#64 ++ 0x000011f06ab113dc#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject8 : optimized 7 (8-front8.length) front8 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live8 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 7 front8.toFinset := by
  intro h
  have yes := optimized_complete hg 7 front8 (8-front8.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject8] at yes
  contradiction

def front9 : List W := [
(0x000000000000defe#64 ++ 0xf05bc006940cec02#64 ++ 0xffffffffff8046f1#64 ++ 0x7059ca0a044ca803#64: BitVec 256),
(0x000000000053eb33#64 ++ 0x994a627e5c763d70#64 ++ 0x00000000000fff01#64 ++ 0x8c5a626e1c760c70#64: BitVec 256),
(0x000000000073ffff#64 ++ 0xf05bf797fcdfffb6#64 ++ 0x000000000070ffff#64 ++ 0xf0001f87d4caffa4#64: BitVec 256),
(0xffffffffffa0defe#64 ++ 0xf25bd5d7f48feccb#64 ++ 0xffffffffff82987e#64 ++ 0x005b85ddf00fe44b#64: BitVec 256),
(0xffffffffffbc14d4#64 ++ 0x2fb49cee237a52cf#64 ++ 0xffffffffffb41f80#64 ++ 0x0f9c1c2e235250c7#64: BitVec 256),
(0xffffffffffcc0068#64 ++ 0x4fa5096f8ba38f4f#64 ++ 0xffffffffffc8e000#64 ++ 0x0fe0084f89a30f0b#64: BitVec 256),
(0xffffffffffff2101#64 ++ 0x0fa43ff96bf313fd#64 ++ 0x00000000007f0000#64 ++ 0x000011f06ab113dc#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject9 : optimized 7 (8-front9.length) front9 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live9 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 7 front9.toFinset := by
  intro h
  have yes := optimized_complete hg 7 front9 (8-front9.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject9] at yes
  contradiction

def front10 : List W := [
(0x000000000000defe#64 ++ 0xf05bc006940cec02#64 ++ 0xffffffffff80987e#64 ++ 0x005b840d900ee403#64: BitVec 256),
(0x000000000053eb33#64 ++ 0x994a627e5c763d70#64 ++ 0x00000000000fff01#64 ++ 0x8c5a626e1c760c70#64: BitVec 256),
(0x000000000073ffff#64 ++ 0xf05bf797fcdfffb6#64 ++ 0x000000000070ffff#64 ++ 0xf0001f87d4caffa4#64: BitVec 256),
(0xffffffffff90deff#64 ++ 0xf0dbc86e945cef87#64 ++ 0xffffffffffb146f1#64 ++ 0x7059ca6a045cab87#64: BitVec 256),
(0xffffffffffa0defe#64 ++ 0xf25bd5d7f48feccb#64 ++ 0xffffffffff82987e#64 ++ 0x005b85ddf00fe44b#64: BitVec 256),
(0xffffffffffbc14d4#64 ++ 0x2fb49cee237a52cf#64 ++ 0xffffffffffb41f80#64 ++ 0x0f9c1c2e235250c7#64: BitVec 256),
(0xffffffffffcc0068#64 ++ 0x4fa5096f8ba38f4f#64 ++ 0xffffffffffc8e000#64 ++ 0x0fe0084f89a30f0b#64: BitVec 256),
(0xffffffffffff2101#64 ++ 0x0fa43ff96bf313fd#64 ++ 0x00000000007f0000#64 ++ 0x000011f06ab113dc#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject10 : optimized 7 (8-front10.length) front10 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live10 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 7 front10.toFinset := by
  intro h
  have yes := optimized_complete hg 7 front10 (8-front10.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject10] at yes
  contradiction

def front11 : List W := [
(0x0000000000100001#64 ++ 0x0080082800500304#64 ++ 0x0000000000314681#64 ++ 0x70004a2204500b84#64: BitVec 256),
(0x000000000053eb33#64 ++ 0x994a627e5c763d70#64 ++ 0x00000000000fff01#64 ++ 0x8c5a626e1c760c70#64: BitVec 256),
(0x000000000073ffff#64 ++ 0xf05bf797fcdfffb6#64 ++ 0x000000000070ffff#64 ++ 0xf0001f87d4caffa4#64: BitVec 256),
(0xffffffffff90deff#64 ++ 0xf0dbc86e945cef87#64 ++ 0xffffffffffb146f1#64 ++ 0x7059ca6a045cab87#64: BitVec 256),
(0xffffffffffa0defe#64 ++ 0xf25bd5d7f48feccb#64 ++ 0xffffffffff82987e#64 ++ 0x005b85ddf00fe44b#64: BitVec 256),
(0xffffffffffbc14d4#64 ++ 0x2fb49cee237a52cf#64 ++ 0xffffffffffb41f80#64 ++ 0x0f9c1c2e235250c7#64: BitVec 256),
(0xffffffffffcc0068#64 ++ 0x4fa5096f8ba38f4f#64 ++ 0xffffffffffc8e000#64 ++ 0x0fe0084f89a30f0b#64: BitVec 256),
(0xffffffffffff2101#64 ++ 0x0fa43ff96bf313fd#64 ++ 0x00000000007f0000#64 ++ 0x000011f06ab113dc#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject11 : optimized 7 (8-front11.length) front11 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live11 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 7 front11.toFinset := by
  intro h
  have yes := optimized_complete hg 7 front11 (8-front11.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject11] at yes
  contradiction

def front12 : List W := [
(0x0000000000100010#64 ++ 0x0900006e00721040#64 ++ 0x0000000000041f00#64 ++ 0x0c18002e00520040#64: BitVec 256),
(0x000000000053eb33#64 ++ 0x994a627e5c763d70#64 ++ 0x00000000000fff01#64 ++ 0x8c5a626e1c760c70#64: BitVec 256),
(0x000000000073ffff#64 ++ 0xf05bf797fcdfffb6#64 ++ 0x000000000070ffff#64 ++ 0xf0001f87d4caffa4#64: BitVec 256),
(0xffffffffff90deff#64 ++ 0xf0dbc86e945cef87#64 ++ 0xffffffffffb146f1#64 ++ 0x7059ca6a045cab87#64: BitVec 256),
(0xffffffffffa0defe#64 ++ 0xf25bd5d7f48feccb#64 ++ 0xffffffffff82987e#64 ++ 0x005b85ddf00fe44b#64: BitVec 256),
(0xffffffffffbc14d4#64 ++ 0x2fb49cee237a52cf#64 ++ 0xffffffffffb41f80#64 ++ 0x0f9c1c2e235250c7#64: BitVec 256),
(0xffffffffffcc0068#64 ++ 0x4fa5096f8ba38f4f#64 ++ 0xffffffffffc8e000#64 ++ 0x0fe0084f89a30f0b#64: BitVec 256),
(0xffffffffffff2101#64 ++ 0x0fa43ff96bf313fd#64 ++ 0x00000000007f0000#64 ++ 0x000011f06ab113dc#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject12 : optimized 7 (8-front12.length) front12 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live12 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 7 front12.toFinset := by
  intro h
  have yes := optimized_complete hg 7 front12 (8-front12.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject12] at yes
  contradiction

def front13 : List W := [
(0x000000000010ca33#64 ++ 0x904a406e14542d00#64 ++ 0x0000000000014601#64 ++ 0x0058426a04540800#64: BitVec 256),
(0x000000000053eb33#64 ++ 0x994a627e5c763d70#64 ++ 0x00000000000fff01#64 ++ 0x8c5a626e1c760c70#64: BitVec 256),
(0x000000000073ffff#64 ++ 0xf05bf797fcdfffb6#64 ++ 0x000000000070ffff#64 ++ 0xf0001f87d4caffa4#64: BitVec 256),
(0xffffffffff90deff#64 ++ 0xf0dbc86e945cef87#64 ++ 0xffffffffffb146f1#64 ++ 0x7059ca6a045cab87#64: BitVec 256),
(0xffffffffffa0defe#64 ++ 0xf25bd5d7f48feccb#64 ++ 0xffffffffff82987e#64 ++ 0x005b85ddf00fe44b#64: BitVec 256),
(0xffffffffffbc14d4#64 ++ 0x2fb49cee237a52cf#64 ++ 0xffffffffffb41f80#64 ++ 0x0f9c1c2e235250c7#64: BitVec 256),
(0xffffffffffcc0068#64 ++ 0x4fa5096f8ba38f4f#64 ++ 0xffffffffffc8e000#64 ++ 0x0fe0084f89a30f0b#64: BitVec 256),
(0xffffffffffff2101#64 ++ 0x0fa43ff96bf313fd#64 ++ 0x00000000007f0000#64 ++ 0x000011f06ab113dc#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject13 : optimized 7 (8-front13.length) front13 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live13 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 7 front13.toFinset := by
  intro h
  have yes := optimized_complete hg 7 front13 (8-front13.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject13] at yes
  contradiction

def front14 : List W := [
(0x000000000010de97#64 ++ 0xb05ac000145c6080#64 ++ 0x00000000003106f1#64 ++ 0x7019c220045ca084#64: BitVec 256),
(0x000000000053eb33#64 ++ 0x994a627e5c763d70#64 ++ 0x00000000000fff01#64 ++ 0x8c5a626e1c760c70#64: BitVec 256),
(0x000000000073ffff#64 ++ 0xf05bf797fcdfffb6#64 ++ 0x000000000070ffff#64 ++ 0xf0001f87d4caffa4#64: BitVec 256),
(0xffffffffff90deff#64 ++ 0xf0dbc86e945cef87#64 ++ 0xffffffffffb146f1#64 ++ 0x7059ca6a045cab87#64: BitVec 256),
(0xffffffffffa0defe#64 ++ 0xf25bd5d7f48feccb#64 ++ 0xffffffffff82987e#64 ++ 0x005b85ddf00fe44b#64: BitVec 256),
(0xffffffffffbc14d4#64 ++ 0x2fb49cee237a52cf#64 ++ 0xffffffffffb41f80#64 ++ 0x0f9c1c2e235250c7#64: BitVec 256),
(0xffffffffffcc0068#64 ++ 0x4fa5096f8ba38f4f#64 ++ 0xffffffffffc8e000#64 ++ 0x0fe0084f89a30f0b#64: BitVec 256),
(0xffffffffffff2101#64 ++ 0x0fa43ff96bf313fd#64 ++ 0x00000000007f0000#64 ++ 0x000011f06ab113dc#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject14 : optimized 7 (8-front14.length) front14 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live14 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 7 front14.toFinset := by
  intro h
  have yes := optimized_complete hg 7 front14 (8-front14.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject14] at yes
  contradiction

def front15 : List W := [
(0x000000000010deff#64 ++ 0xf05bc006945cef86#64 ++ 0x00000000003046f1#64 ++ 0x70000a020448ab84#64: BitVec 256),
(0x000000000053eb33#64 ++ 0x994a627e5c763d70#64 ++ 0x00000000000fff01#64 ++ 0x8c5a626e1c760c70#64: BitVec 256),
(0x000000000073ffff#64 ++ 0xf05bf797fcdfffb6#64 ++ 0x000000000070ffff#64 ++ 0xf0001f87d4caffa4#64: BitVec 256),
(0xffffffffff90deff#64 ++ 0xf0dbc86e945cef87#64 ++ 0xffffffffffb146f1#64 ++ 0x7059ca6a045cab87#64: BitVec 256),
(0xffffffffffa0defe#64 ++ 0xf25bd5d7f48feccb#64 ++ 0xffffffffff82987e#64 ++ 0x005b85ddf00fe44b#64: BitVec 256),
(0xffffffffffbc14d4#64 ++ 0x2fb49cee237a52cf#64 ++ 0xffffffffffb41f80#64 ++ 0x0f9c1c2e235250c7#64: BitVec 256),
(0xffffffffffcc0068#64 ++ 0x4fa5096f8ba38f4f#64 ++ 0xffffffffffc8e000#64 ++ 0x0fe0084f89a30f0b#64: BitVec 256),
(0xffffffffffff2101#64 ++ 0x0fa43ff96bf313fd#64 ++ 0x00000000007f0000#64 ++ 0x000011f06ab113dc#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject15 : optimized 7 (8-front15.length) front15 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live15 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 7 front15.toFinset := by
  intro h
  have yes := optimized_complete hg 7 front15 (8-front15.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject15] at yes
  contradiction

def front16 : List W := [
(0x000000000010deff#64 ++ 0xf05bc006945cef86#64 ++ 0x00000000003046f1#64 ++ 0x70000a020448ab84#64: BitVec 256),
(0x000000000053eb33#64 ++ 0x994a627e5c763d70#64 ++ 0x00000000000fff01#64 ++ 0x8c5a626e1c760c70#64: BitVec 256),
(0x000000000073ffff#64 ++ 0xf05bf797fcdfffb6#64 ++ 0x000000000070ffff#64 ++ 0xf0001f87d4caffa4#64: BitVec 256),
(0xffffffffffa0defe#64 ++ 0xf25bd5d7f48feccb#64 ++ 0xffffffffff82987e#64 ++ 0x005b85ddf00fe44b#64: BitVec 256),
(0xffffffffffbc14d4#64 ++ 0x2fb49cee237a52cf#64 ++ 0xffffffffffb41f80#64 ++ 0x0f9c1c2e235250c7#64: BitVec 256),
(0xffffffffffcc0068#64 ++ 0x4fa5096f8ba38f4f#64 ++ 0xffffffffffc8e000#64 ++ 0x0fe0084f89a30f0b#64: BitVec 256),
(0xffffffffffff2101#64 ++ 0x0fa43ff96bf313fd#64 ++ 0x00000000007f0000#64 ++ 0x000011f06ab113dc#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject16 : optimized 7 (8-front16.length) front16 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live16 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 7 front16.toFinset := by
  intro h
  have yes := optimized_complete hg 7 front16 (8-front16.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject16] at yes
  contradiction

def front17 : List W := [
(0x000000000013eb13#64 ++ 0x904a621054543030#64 ++ 0x0000000000071f01#64 ++ 0x801a622014540070#64: BitVec 256),
(0x000000000053eb33#64 ++ 0x994a627e5c763d70#64 ++ 0x00000000000fff01#64 ++ 0x8c5a626e1c760c70#64: BitVec 256),
(0x000000000073ffff#64 ++ 0xf05bf797fcdfffb6#64 ++ 0x000000000070ffff#64 ++ 0xf0001f87d4caffa4#64: BitVec 256),
(0xffffffffff90deff#64 ++ 0xf0dbc86e945cef87#64 ++ 0xffffffffffb146f1#64 ++ 0x7059ca6a045cab87#64: BitVec 256),
(0xffffffffffa0defe#64 ++ 0xf25bd5d7f48feccb#64 ++ 0xffffffffff82987e#64 ++ 0x005b85ddf00fe44b#64: BitVec 256),
(0xffffffffffbc14d4#64 ++ 0x2fb49cee237a52cf#64 ++ 0xffffffffffb41f80#64 ++ 0x0f9c1c2e235250c7#64: BitVec 256),
(0xffffffffffcc0068#64 ++ 0x4fa5096f8ba38f4f#64 ++ 0xffffffffffc8e000#64 ++ 0x0fe0084f89a30f0b#64: BitVec 256),
(0xffffffffffff2101#64 ++ 0x0fa43ff96bf313fd#64 ++ 0x00000000007f0000#64 ++ 0x000011f06ab113dc#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject17 : optimized 7 (8-front17.length) front17 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live17 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 7 front17.toFinset := by
  intro h
  have yes := optimized_complete hg 7 front17 (8-front17.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject17] at yes
  contradiction

def front18 : List W := [
(0x00000000001c0000#64 ++ 0x0da4082803701204#64 ++ 0x0000000000340780#64 ++ 0x0f84182203501084#64: BitVec 256),
(0x000000000053eb33#64 ++ 0x994a627e5c763d70#64 ++ 0x00000000000fff01#64 ++ 0x8c5a626e1c760c70#64: BitVec 256),
(0x000000000073ffff#64 ++ 0xf05bf797fcdfffb6#64 ++ 0x000000000070ffff#64 ++ 0xf0001f87d4caffa4#64: BitVec 256),
(0xffffffffff90deff#64 ++ 0xf0dbc86e945cef87#64 ++ 0xffffffffffb146f1#64 ++ 0x7059ca6a045cab87#64: BitVec 256),
(0xffffffffffa0defe#64 ++ 0xf25bd5d7f48feccb#64 ++ 0xffffffffff82987e#64 ++ 0x005b85ddf00fe44b#64: BitVec 256),
(0xffffffffffbc14d4#64 ++ 0x2fb49cee237a52cf#64 ++ 0xffffffffffb41f80#64 ++ 0x0f9c1c2e235250c7#64: BitVec 256),
(0xffffffffffcc0068#64 ++ 0x4fa5096f8ba38f4f#64 ++ 0xffffffffffc8e000#64 ++ 0x0fe0084f89a30f0b#64: BitVec 256),
(0xffffffffffff2101#64 ++ 0x0fa43ff96bf313fd#64 ++ 0x00000000007f0000#64 ++ 0x000011f06ab113dc#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject18 : optimized 7 (8-front18.length) front18 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live18 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 7 front18.toFinset := by
  intro h
  have yes := optimized_complete hg 7 front18 (8-front18.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject18] at yes
  contradiction

def front19 : List W := [
(0x0000000000200000#64 ++ 0x0200159160830048#64 ++ 0x000000000002980e#64 ++ 0x00020595f0034448#64: BitVec 256),
(0x000000000053eb33#64 ++ 0x994a627e5c763d70#64 ++ 0x00000000000fff01#64 ++ 0x8c5a626e1c760c70#64: BitVec 256),
(0x000000000073ffff#64 ++ 0xf05bf797fcdfffb6#64 ++ 0x000000000070ffff#64 ++ 0xf0001f87d4caffa4#64: BitVec 256),
(0xffffffffff90deff#64 ++ 0xf0dbc86e945cef87#64 ++ 0xffffffffffb146f1#64 ++ 0x7059ca6a045cab87#64: BitVec 256),
(0xffffffffffa0defe#64 ++ 0xf25bd5d7f48feccb#64 ++ 0xffffffffff82987e#64 ++ 0x005b85ddf00fe44b#64: BitVec 256),
(0xffffffffffbc14d4#64 ++ 0x2fb49cee237a52cf#64 ++ 0xffffffffffb41f80#64 ++ 0x0f9c1c2e235250c7#64: BitVec 256),
(0xffffffffffcc0068#64 ++ 0x4fa5096f8ba38f4f#64 ++ 0xffffffffffc8e000#64 ++ 0x0fe0084f89a30f0b#64: BitVec 256),
(0xffffffffffff2101#64 ++ 0x0fa43ff96bf313fd#64 ++ 0x00000000007f0000#64 ++ 0x000011f06ab113dc#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject19 : optimized 7 (8-front19.length) front19 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live19 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 7 front19.toFinset := by
  intro h
  have yes := optimized_complete hg 7 front19 (8-front19.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject19] at yes
  contradiction

def front20 : List W := [
(0x0000000000200000#64 ++ 0x0200159160830048#64 ++ 0x000000000002980e#64 ++ 0x00020595f0034448#64: BitVec 256),
(0x000000000053eb33#64 ++ 0x994a627e5c763d70#64 ++ 0x00000000000fff01#64 ++ 0x8c5a626e1c760c70#64: BitVec 256),
(0x000000000073ffff#64 ++ 0xf05bf797fcdfffb6#64 ++ 0x000000000070ffff#64 ++ 0xf0001f87d4caffa4#64: BitVec 256),
(0xffffffffffa0defe#64 ++ 0xf25bd5d7f48feccb#64 ++ 0xffffffffff82987e#64 ++ 0x005b85ddf00fe44b#64: BitVec 256),
(0xffffffffffbc14d4#64 ++ 0x2fb49cee237a52cf#64 ++ 0xffffffffffb41f80#64 ++ 0x0f9c1c2e235250c7#64: BitVec 256),
(0xffffffffffcc0068#64 ++ 0x4fa5096f8ba38f4f#64 ++ 0xffffffffffc8e000#64 ++ 0x0fe0084f89a30f0b#64: BitVec 256),
(0xffffffffffff2101#64 ++ 0x0fa43ff96bf313fd#64 ++ 0x00000000007f0000#64 ++ 0x000011f06ab113dc#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject20 : optimized 7 (8-front20.length) front20 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live20 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 7 front20.toFinset := by
  intro h
  have yes := optimized_complete hg 7 front20 (8-front20.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject20] at yes
  contradiction

def front21 : List W := [
(0x00000000002014cc#64 ++ 0x60119581a089c286#64 ++ 0x00000000007000fe#64 ++ 0x70001d81c088f384#64: BitVec 256),
(0x000000000053eb33#64 ++ 0x994a627e5c763d70#64 ++ 0x00000000000fff01#64 ++ 0x8c5a626e1c760c70#64: BitVec 256),
(0x000000000073ffff#64 ++ 0xf05bf797fcdfffb6#64 ++ 0x000000000070ffff#64 ++ 0xf0001f87d4caffa4#64: BitVec 256),
(0xffffffffff90deff#64 ++ 0xf0dbc86e945cef87#64 ++ 0xffffffffffb146f1#64 ++ 0x7059ca6a045cab87#64: BitVec 256),
(0xffffffffffa0defe#64 ++ 0xf25bd5d7f48feccb#64 ++ 0xffffffffff82987e#64 ++ 0x005b85ddf00fe44b#64: BitVec 256),
(0xffffffffffbc14d4#64 ++ 0x2fb49cee237a52cf#64 ++ 0xffffffffffb41f80#64 ++ 0x0f9c1c2e235250c7#64: BitVec 256),
(0xffffffffffcc0068#64 ++ 0x4fa5096f8ba38f4f#64 ++ 0xffffffffffc8e000#64 ++ 0x0fe0084f89a30f0b#64: BitVec 256),
(0xffffffffffff2101#64 ++ 0x0fa43ff96bf313fd#64 ++ 0x00000000007f0000#64 ++ 0x000011f06ab113dc#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject21 : optimized 7 (8-front21.length) front21 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live21 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 7 front21.toFinset := by
  intro h
  have yes := optimized_complete hg 7 front21 (8-front21.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject21] at yes
  contradiction

def front22 : List W := [
(0x00000000002014cc#64 ++ 0x60119581a089c286#64 ++ 0x00000000007000fe#64 ++ 0x70001d81c088f384#64: BitVec 256),
(0x000000000073ffff#64 ++ 0xf05bf797fcdfffb6#64 ++ 0x000000000070ffff#64 ++ 0xf0001f87d4caffa4#64: BitVec 256),
(0xffffffffff90deff#64 ++ 0xf0dbc86e945cef87#64 ++ 0xffffffffffb146f1#64 ++ 0x7059ca6a045cab87#64: BitVec 256),
(0xffffffffffa0defe#64 ++ 0xf25bd5d7f48feccb#64 ++ 0xffffffffff82987e#64 ++ 0x005b85ddf00fe44b#64: BitVec 256),
(0xffffffffffbc14d4#64 ++ 0x2fb49cee237a52cf#64 ++ 0xffffffffffb41f80#64 ++ 0x0f9c1c2e235250c7#64: BitVec 256),
(0xffffffffffcc0068#64 ++ 0x4fa5096f8ba38f4f#64 ++ 0xffffffffffc8e000#64 ++ 0x0fe0084f89a30f0b#64: BitVec 256),
(0xffffffffffff2101#64 ++ 0x0fa43ff96bf313fd#64 ++ 0x00000000007f0000#64 ++ 0x000011f06ab113dc#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject22 : optimized 7 (8-front22.length) front22 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live22 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 7 front22.toFinset := by
  intro h
  have yes := optimized_complete hg 7 front22 (8-front22.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject22] at yes
  contradiction

def front23 : List W := [
(0x000000000020de96#64 ++ 0xb05ad490740c6080#64 ++ 0x000000000002187e#64 ++ 0x001b8590700ce040#64: BitVec 256),
(0x000000000053eb33#64 ++ 0x994a627e5c763d70#64 ++ 0x00000000000fff01#64 ++ 0x8c5a626e1c760c70#64: BitVec 256),
(0x000000000073ffff#64 ++ 0xf05bf797fcdfffb6#64 ++ 0x000000000070ffff#64 ++ 0xf0001f87d4caffa4#64: BitVec 256),
(0xffffffffff90deff#64 ++ 0xf0dbc86e945cef87#64 ++ 0xffffffffffb146f1#64 ++ 0x7059ca6a045cab87#64: BitVec 256),
(0xffffffffffa0defe#64 ++ 0xf25bd5d7f48feccb#64 ++ 0xffffffffff82987e#64 ++ 0x005b85ddf00fe44b#64: BitVec 256),
(0xffffffffffbc14d4#64 ++ 0x2fb49cee237a52cf#64 ++ 0xffffffffffb41f80#64 ++ 0x0f9c1c2e235250c7#64: BitVec 256),
(0xffffffffffcc0068#64 ++ 0x4fa5096f8ba38f4f#64 ++ 0xffffffffffc8e000#64 ++ 0x0fe0084f89a30f0b#64: BitVec 256),
(0xffffffffffff2101#64 ++ 0x0fa43ff96bf313fd#64 ++ 0x00000000007f0000#64 ++ 0x000011f06ab113dc#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject23 : optimized 7 (8-front23.length) front23 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live23 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 7 front23.toFinset := by
  intro h
  have yes := optimized_complete hg 7 front23 (8-front23.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject23] at yes
  contradiction

def front24 : List W := [
(0x000000000020defe#64 ++ 0xf05bd597f48fec82#64 ++ 0x000000000000987e#64 ++ 0x00000585d00ae400#64: BitVec 256),
(0x000000000053eb33#64 ++ 0x994a627e5c763d70#64 ++ 0x00000000000fff01#64 ++ 0x8c5a626e1c760c70#64: BitVec 256),
(0x000000000073ffff#64 ++ 0xf05bf797fcdfffb6#64 ++ 0x000000000070ffff#64 ++ 0xf0001f87d4caffa4#64: BitVec 256),
(0xffffffffff90deff#64 ++ 0xf0dbc86e945cef87#64 ++ 0xffffffffffb146f1#64 ++ 0x7059ca6a045cab87#64: BitVec 256),
(0xffffffffffa0defe#64 ++ 0xf25bd5d7f48feccb#64 ++ 0xffffffffff82987e#64 ++ 0x005b85ddf00fe44b#64: BitVec 256),
(0xffffffffffbc14d4#64 ++ 0x2fb49cee237a52cf#64 ++ 0xffffffffffb41f80#64 ++ 0x0f9c1c2e235250c7#64: BitVec 256),
(0xffffffffffcc0068#64 ++ 0x4fa5096f8ba38f4f#64 ++ 0xffffffffffc8e000#64 ++ 0x0fe0084f89a30f0b#64: BitVec 256),
(0xffffffffffff2101#64 ++ 0x0fa43ff96bf313fd#64 ++ 0x00000000007f0000#64 ++ 0x000011f06ab113dc#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject24 : optimized 7 (8-front24.length) front24 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live24 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 7 front24.toFinset := by
  intro h
  have yes := optimized_complete hg 7 front24 (8-front24.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject24] at yes
  contradiction

def front25 : List W := [
(0x000000000020defe#64 ++ 0xf05bd597f48fec82#64 ++ 0x000000000000987e#64 ++ 0x00000585d00ae400#64: BitVec 256),
(0x000000000053eb33#64 ++ 0x994a627e5c763d70#64 ++ 0x00000000000fff01#64 ++ 0x8c5a626e1c760c70#64: BitVec 256),
(0x000000000073ffff#64 ++ 0xf05bf797fcdfffb6#64 ++ 0x000000000070ffff#64 ++ 0xf0001f87d4caffa4#64: BitVec 256),
(0xffffffffff90deff#64 ++ 0xf0dbc86e945cef87#64 ++ 0xffffffffffb146f1#64 ++ 0x7059ca6a045cab87#64: BitVec 256),
(0xffffffffffbc14d4#64 ++ 0x2fb49cee237a52cf#64 ++ 0xffffffffffb41f80#64 ++ 0x0f9c1c2e235250c7#64: BitVec 256),
(0xffffffffffcc0068#64 ++ 0x4fa5096f8ba38f4f#64 ++ 0xffffffffffc8e000#64 ++ 0x0fe0084f89a30f0b#64: BitVec 256),
(0xffffffffffff2101#64 ++ 0x0fa43ff96bf313fd#64 ++ 0x00000000007f0000#64 ++ 0x000011f06ab113dc#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject25 : optimized 7 (8-front25.length) front25 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live25 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 7 front25.toFinset := by
  intro h
  have yes := optimized_complete hg 7 front25 (8-front25.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject25] at yes
  contradiction

def front26 : List W := [
(0x00000000002c0000#64 ++ 0x0f24148023221048#64 ++ 0x0000000000041900#64 ++ 0x0f84140423025040#64: BitVec 256),
(0x000000000053eb33#64 ++ 0x994a627e5c763d70#64 ++ 0x00000000000fff01#64 ++ 0x8c5a626e1c760c70#64: BitVec 256),
(0x000000000073ffff#64 ++ 0xf05bf797fcdfffb6#64 ++ 0x000000000070ffff#64 ++ 0xf0001f87d4caffa4#64: BitVec 256),
(0xffffffffff90deff#64 ++ 0xf0dbc86e945cef87#64 ++ 0xffffffffffb146f1#64 ++ 0x7059ca6a045cab87#64: BitVec 256),
(0xffffffffffa0defe#64 ++ 0xf25bd5d7f48feccb#64 ++ 0xffffffffff82987e#64 ++ 0x005b85ddf00fe44b#64: BitVec 256),
(0xffffffffffbc14d4#64 ++ 0x2fb49cee237a52cf#64 ++ 0xffffffffffb41f80#64 ++ 0x0f9c1c2e235250c7#64: BitVec 256),
(0xffffffffffcc0068#64 ++ 0x4fa5096f8ba38f4f#64 ++ 0xffffffffffc8e000#64 ++ 0x0fe0084f89a30f0b#64: BitVec 256),
(0xffffffffffff2101#64 ++ 0x0fa43ff96bf313fd#64 ++ 0x00000000007f0000#64 ++ 0x000011f06ab113dc#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject26 : optimized 7 (8-front26.length) front26 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live26 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 7 front26.toFinset := by
  intro h
  have yes := optimized_complete hg 7 front26 (8-front26.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject26] at yes
  contradiction

def front27 : List W := [
(0x0000000000301494#64 ++ 0x2010948020585080#64 ++ 0x0000000000341f80#64 ++ 0x001c1420225050c4#64: BitVec 256),
(0x000000000053eb33#64 ++ 0x994a627e5c763d70#64 ++ 0x00000000000fff01#64 ++ 0x8c5a626e1c760c70#64: BitVec 256),
(0x000000000073ffff#64 ++ 0xf05bf797fcdfffb6#64 ++ 0x000000000070ffff#64 ++ 0xf0001f87d4caffa4#64: BitVec 256),
(0xffffffffff90deff#64 ++ 0xf0dbc86e945cef87#64 ++ 0xffffffffffb146f1#64 ++ 0x7059ca6a045cab87#64: BitVec 256),
(0xffffffffffa0defe#64 ++ 0xf25bd5d7f48feccb#64 ++ 0xffffffffff82987e#64 ++ 0x005b85ddf00fe44b#64: BitVec 256),
(0xffffffffffbc14d4#64 ++ 0x2fb49cee237a52cf#64 ++ 0xffffffffffb41f80#64 ++ 0x0f9c1c2e235250c7#64: BitVec 256),
(0xffffffffffcc0068#64 ++ 0x4fa5096f8ba38f4f#64 ++ 0xffffffffffc8e000#64 ++ 0x0fe0084f89a30f0b#64: BitVec 256),
(0xffffffffffff2101#64 ++ 0x0fa43ff96bf313fd#64 ++ 0x00000000007f0000#64 ++ 0x000011f06ab113dc#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject27 : optimized 7 (8-front27.length) front27 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live27 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 7 front27.toFinset := by
  intro h
  have yes := optimized_complete hg 7 front27 (8-front27.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject27] at yes
  contradiction

def front28 : List W := [
(0x00000000003014d4#64 ++ 0x20109486205a5286#64 ++ 0x0000000000301f80#64 ++ 0x00001c0600425084#64: BitVec 256),
(0x000000000053eb33#64 ++ 0x994a627e5c763d70#64 ++ 0x00000000000fff01#64 ++ 0x8c5a626e1c760c70#64: BitVec 256),
(0x000000000073ffff#64 ++ 0xf05bf797fcdfffb6#64 ++ 0x000000000070ffff#64 ++ 0xf0001f87d4caffa4#64: BitVec 256),
(0xffffffffff90deff#64 ++ 0xf0dbc86e945cef87#64 ++ 0xffffffffffb146f1#64 ++ 0x7059ca6a045cab87#64: BitVec 256),
(0xffffffffffa0defe#64 ++ 0xf25bd5d7f48feccb#64 ++ 0xffffffffff82987e#64 ++ 0x005b85ddf00fe44b#64: BitVec 256),
(0xffffffffffbc14d4#64 ++ 0x2fb49cee237a52cf#64 ++ 0xffffffffffb41f80#64 ++ 0x0f9c1c2e235250c7#64: BitVec 256),
(0xffffffffffcc0068#64 ++ 0x4fa5096f8ba38f4f#64 ++ 0xffffffffffc8e000#64 ++ 0x0fe0084f89a30f0b#64: BitVec 256),
(0xffffffffffff2101#64 ++ 0x0fa43ff96bf313fd#64 ++ 0x00000000007f0000#64 ++ 0x000011f06ab113dc#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject28 : optimized 7 (8-front28.length) front28 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live28 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 7 front28.toFinset := by
  intro h
  have yes := optimized_complete hg 7 front28 (8-front28.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject28] at yes
  contradiction

def front29 : List W := [
(0x0000000000332101#64 ++ 0x00003690605010b0#64 ++ 0x0000000000370000#64 ++ 0x000011b0621010d4#64: BitVec 256),
(0x000000000053eb33#64 ++ 0x994a627e5c763d70#64 ++ 0x00000000000fff01#64 ++ 0x8c5a626e1c760c70#64: BitVec 256),
(0x000000000073ffff#64 ++ 0xf05bf797fcdfffb6#64 ++ 0x000000000070ffff#64 ++ 0xf0001f87d4caffa4#64: BitVec 256),
(0xffffffffff90deff#64 ++ 0xf0dbc86e945cef87#64 ++ 0xffffffffffb146f1#64 ++ 0x7059ca6a045cab87#64: BitVec 256),
(0xffffffffffa0defe#64 ++ 0xf25bd5d7f48feccb#64 ++ 0xffffffffff82987e#64 ++ 0x005b85ddf00fe44b#64: BitVec 256),
(0xffffffffffbc14d4#64 ++ 0x2fb49cee237a52cf#64 ++ 0xffffffffffb41f80#64 ++ 0x0f9c1c2e235250c7#64: BitVec 256),
(0xffffffffffcc0068#64 ++ 0x4fa5096f8ba38f4f#64 ++ 0xffffffffffc8e000#64 ++ 0x0fe0084f89a30f0b#64: BitVec 256),
(0xffffffffffff2101#64 ++ 0x0fa43ff96bf313fd#64 ++ 0x00000000007f0000#64 ++ 0x000011f06ab113dc#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject29 : optimized 7 (8-front29.length) front29 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live29 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 7 front29.toFinset := by
  intro h
  have yes := optimized_complete hg 7 front29 (8-front29.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject29] at yes
  contradiction

def front30 : List W := [
(0x000000000033ff97#64 ++ 0xb05af690745c70b0#64 ++ 0x0000000000301fff#64 ++ 0xf00017805448f0a4#64: BitVec 256),
(0x000000000053eb33#64 ++ 0x994a627e5c763d70#64 ++ 0x00000000000fff01#64 ++ 0x8c5a626e1c760c70#64: BitVec 256),
(0x000000000073ffff#64 ++ 0xf05bf797fcdfffb6#64 ++ 0x000000000070ffff#64 ++ 0xf0001f87d4caffa4#64: BitVec 256),
(0xffffffffff90deff#64 ++ 0xf0dbc86e945cef87#64 ++ 0xffffffffffb146f1#64 ++ 0x7059ca6a045cab87#64: BitVec 256),
(0xffffffffffa0defe#64 ++ 0xf25bd5d7f48feccb#64 ++ 0xffffffffff82987e#64 ++ 0x005b85ddf00fe44b#64: BitVec 256),
(0xffffffffffbc14d4#64 ++ 0x2fb49cee237a52cf#64 ++ 0xffffffffffb41f80#64 ++ 0x0f9c1c2e235250c7#64: BitVec 256),
(0xffffffffffcc0068#64 ++ 0x4fa5096f8ba38f4f#64 ++ 0xffffffffffc8e000#64 ++ 0x0fe0084f89a30f0b#64: BitVec 256),
(0xffffffffffff2101#64 ++ 0x0fa43ff96bf313fd#64 ++ 0x00000000007f0000#64 ++ 0x000011f06ab113dc#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject30 : optimized 7 (8-front30.length) front30 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live30 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 7 front30.toFinset := by
  intro h
  have yes := optimized_complete hg 7 front30 (8-front30.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject30] at yes
  contradiction

def front31 : List W := [
(0x0000000000400020#64 ++ 0x0900006e08220d40#64 ++ 0x000000000008e000#64 ++ 0x0c40004e08220c00#64: BitVec 256),
(0x000000000053eb33#64 ++ 0x994a627e5c763d70#64 ++ 0x00000000000fff01#64 ++ 0x8c5a626e1c760c70#64: BitVec 256),
(0x000000000073ffff#64 ++ 0xf05bf797fcdfffb6#64 ++ 0x000000000070ffff#64 ++ 0xf0001f87d4caffa4#64: BitVec 256),
(0xffffffffff90deff#64 ++ 0xf0dbc86e945cef87#64 ++ 0xffffffffffb146f1#64 ++ 0x7059ca6a045cab87#64: BitVec 256),
(0xffffffffffa0defe#64 ++ 0xf25bd5d7f48feccb#64 ++ 0xffffffffff82987e#64 ++ 0x005b85ddf00fe44b#64: BitVec 256),
(0xffffffffffbc14d4#64 ++ 0x2fb49cee237a52cf#64 ++ 0xffffffffffb41f80#64 ++ 0x0f9c1c2e235250c7#64: BitVec 256),
(0xffffffffffcc0068#64 ++ 0x4fa5096f8ba38f4f#64 ++ 0xffffffffffc8e000#64 ++ 0x0fe0084f89a30f0b#64: BitVec 256),
(0xffffffffffff2101#64 ++ 0x0fa43ff96bf313fd#64 ++ 0x00000000007f0000#64 ++ 0x000011f06ab113dc#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject31 : optimized 7 (8-front31.length) front31 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live31 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 7 front31.toFinset := by
  intro h
  have yes := optimized_complete hg 7 front31 (8-front31.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject31] at yes
  contradiction

def front32 : List W := [
(0x0000000000400028#64 ++ 0x4001010188818d00#64 ++ 0x000000000048e000#64 ++ 0x0060004188a10f08#64: BitVec 256),
(0x000000000053eb33#64 ++ 0x994a627e5c763d70#64 ++ 0x00000000000fff01#64 ++ 0x8c5a626e1c760c70#64: BitVec 256),
(0x000000000073ffff#64 ++ 0xf05bf797fcdfffb6#64 ++ 0x000000000070ffff#64 ++ 0xf0001f87d4caffa4#64: BitVec 256),
(0xffffffffff90deff#64 ++ 0xf0dbc86e945cef87#64 ++ 0xffffffffffb146f1#64 ++ 0x7059ca6a045cab87#64: BitVec 256),
(0xffffffffffa0defe#64 ++ 0xf25bd5d7f48feccb#64 ++ 0xffffffffff82987e#64 ++ 0x005b85ddf00fe44b#64: BitVec 256),
(0xffffffffffbc14d4#64 ++ 0x2fb49cee237a52cf#64 ++ 0xffffffffffb41f80#64 ++ 0x0f9c1c2e235250c7#64: BitVec 256),
(0xffffffffffcc0068#64 ++ 0x4fa5096f8ba38f4f#64 ++ 0xffffffffffc8e000#64 ++ 0x0fe0084f89a30f0b#64: BitVec 256),
(0xffffffffffff2101#64 ++ 0x0fa43ff96bf313fd#64 ++ 0x00000000007f0000#64 ++ 0x000011f06ab113dc#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject32 : optimized 7 (8-front32.length) front32 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live32 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 7 front32.toFinset := by
  intro h
  have yes := optimized_complete hg 7 front32 (8-front32.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject32] at yes
  contradiction

def front33 : List W := [
(0x0000000000400068#64 ++ 0x4001010788838f06#64 ++ 0x000000000040e000#64 ++ 0x0000080780820f00#64: BitVec 256),
(0x000000000053eb33#64 ++ 0x994a627e5c763d70#64 ++ 0x00000000000fff01#64 ++ 0x8c5a626e1c760c70#64: BitVec 256),
(0x000000000073ffff#64 ++ 0xf05bf797fcdfffb6#64 ++ 0x000000000070ffff#64 ++ 0xf0001f87d4caffa4#64: BitVec 256),
(0xffffffffff90deff#64 ++ 0xf0dbc86e945cef87#64 ++ 0xffffffffffb146f1#64 ++ 0x7059ca6a045cab87#64: BitVec 256),
(0xffffffffffa0defe#64 ++ 0xf25bd5d7f48feccb#64 ++ 0xffffffffff82987e#64 ++ 0x005b85ddf00fe44b#64: BitVec 256),
(0xffffffffffbc14d4#64 ++ 0x2fb49cee237a52cf#64 ++ 0xffffffffffb41f80#64 ++ 0x0f9c1c2e235250c7#64: BitVec 256),
(0xffffffffffcc0068#64 ++ 0x4fa5096f8ba38f4f#64 ++ 0xffffffffffc8e000#64 ++ 0x0fe0084f89a30f0b#64: BitVec 256),
(0xffffffffffff2101#64 ++ 0x0fa43ff96bf313fd#64 ++ 0x00000000007f0000#64 ++ 0x000011f06ab113dc#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject33 : optimized 7 (8-front33.length) front33 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live33 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 7 front33.toFinset := by
  intro h
  have yes := optimized_complete hg 7 front33 (8-front33.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject33] at yes
  contradiction

def front34 : List W := [
(0x0000000000432100#64 ++ 0x0900221048221070#64 ++ 0x00000000000eb900#64 ++ 0x8c02200418220470#64: BitVec 256),
(0x000000000053eb33#64 ++ 0x994a627e5c763d70#64 ++ 0x00000000000fff01#64 ++ 0x8c5a626e1c760c70#64: BitVec 256),
(0x000000000073ffff#64 ++ 0xf05bf797fcdfffb6#64 ++ 0x000000000070ffff#64 ++ 0xf0001f87d4caffa4#64: BitVec 256),
(0xffffffffff90deff#64 ++ 0xf0dbc86e945cef87#64 ++ 0xffffffffffb146f1#64 ++ 0x7059ca6a045cab87#64: BitVec 256),
(0xffffffffffa0defe#64 ++ 0xf25bd5d7f48feccb#64 ++ 0xffffffffff82987e#64 ++ 0x005b85ddf00fe44b#64: BitVec 256),
(0xffffffffffbc14d4#64 ++ 0x2fb49cee237a52cf#64 ++ 0xffffffffffb41f80#64 ++ 0x0f9c1c2e235250c7#64: BitVec 256),
(0xffffffffffcc0068#64 ++ 0x4fa5096f8ba38f4f#64 ++ 0xffffffffffc8e000#64 ++ 0x0fe0084f89a30f0b#64: BitVec 256),
(0xffffffffffff2101#64 ++ 0x0fa43ff96bf313fd#64 ++ 0x00000000007f0000#64 ++ 0x000011f06ab113dc#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject34 : optimized 7 (8-front34.length) front34 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live34 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 7 front34.toFinset := by
  intro h
  have yes := optimized_complete hg 7 front34 (8-front34.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject34] at yes
  contradiction

def front35 : List W := [
(0x0000000000432101#64 ++ 0x0000231148810130#64 ++ 0x00000000004b0000#64 ++ 0x000001d048a10318#64: BitVec 256),
(0x000000000053eb33#64 ++ 0x994a627e5c763d70#64 ++ 0x00000000000fff01#64 ++ 0x8c5a626e1c760c70#64: BitVec 256),
(0x000000000073ffff#64 ++ 0xf05bf797fcdfffb6#64 ++ 0x000000000070ffff#64 ++ 0xf0001f87d4caffa4#64: BitVec 256),
(0xffffffffff90deff#64 ++ 0xf0dbc86e945cef87#64 ++ 0xffffffffffb146f1#64 ++ 0x7059ca6a045cab87#64: BitVec 256),
(0xffffffffffa0defe#64 ++ 0xf25bd5d7f48feccb#64 ++ 0xffffffffff82987e#64 ++ 0x005b85ddf00fe44b#64: BitVec 256),
(0xffffffffffbc14d4#64 ++ 0x2fb49cee237a52cf#64 ++ 0xffffffffffb41f80#64 ++ 0x0f9c1c2e235250c7#64: BitVec 256),
(0xffffffffffcc0068#64 ++ 0x4fa5096f8ba38f4f#64 ++ 0xffffffffffc8e000#64 ++ 0x0fe0084f89a30f0b#64: BitVec 256),
(0xffffffffffff2101#64 ++ 0x0fa43ff96bf313fd#64 ++ 0x00000000007f0000#64 ++ 0x000011f06ab113dc#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject35 : optimized 7 (8-front35.length) front35 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live35 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 7 front35.toFinset := by
  intro h
  have yes := optimized_complete hg 7 front35 (8-front35.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject35] at yes
  contradiction

def front36 : List W := [
(0x000000000043eb23#64 ++ 0x904a62105c042d30#64 ++ 0x00000000000be001#64 ++ 0x804262401c240c30#64: BitVec 256),
(0x000000000053eb33#64 ++ 0x994a627e5c763d70#64 ++ 0x00000000000fff01#64 ++ 0x8c5a626e1c760c70#64: BitVec 256),
(0x000000000073ffff#64 ++ 0xf05bf797fcdfffb6#64 ++ 0x000000000070ffff#64 ++ 0xf0001f87d4caffa4#64: BitVec 256),
(0xffffffffff90deff#64 ++ 0xf0dbc86e945cef87#64 ++ 0xffffffffffb146f1#64 ++ 0x7059ca6a045cab87#64: BitVec 256),
(0xffffffffffa0defe#64 ++ 0xf25bd5d7f48feccb#64 ++ 0xffffffffff82987e#64 ++ 0x005b85ddf00fe44b#64: BitVec 256),
(0xffffffffffbc14d4#64 ++ 0x2fb49cee237a52cf#64 ++ 0xffffffffffb41f80#64 ++ 0x0f9c1c2e235250c7#64: BitVec 256),
(0xffffffffffcc0068#64 ++ 0x4fa5096f8ba38f4f#64 ++ 0xffffffffffc8e000#64 ++ 0x0fe0084f89a30f0b#64: BitVec 256),
(0xffffffffffff2101#64 ++ 0x0fa43ff96bf313fd#64 ++ 0x00000000007f0000#64 ++ 0x000011f06ab113dc#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject36 : optimized 7 (8-front36.length) front36 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live36 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 7 front36.toFinset := by
  intro h
  have yes := optimized_complete hg 7 front36 (8-front36.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject36] at yes
  contradiction

def front37 : List W := [
(0x000000000043eb2b#64 ++ 0xd04b6311dc85ad30#64 ++ 0x000000000040e07f#64 ++ 0xf0000381d488af20#64: BitVec 256),
(0x000000000053eb33#64 ++ 0x994a627e5c763d70#64 ++ 0x00000000000fff01#64 ++ 0x8c5a626e1c760c70#64: BitVec 256),
(0x000000000073ffff#64 ++ 0xf05bf797fcdfffb6#64 ++ 0x000000000070ffff#64 ++ 0xf0001f87d4caffa4#64: BitVec 256),
(0xffffffffff90deff#64 ++ 0xf0dbc86e945cef87#64 ++ 0xffffffffffb146f1#64 ++ 0x7059ca6a045cab87#64: BitVec 256),
(0xffffffffffa0defe#64 ++ 0xf25bd5d7f48feccb#64 ++ 0xffffffffff82987e#64 ++ 0x005b85ddf00fe44b#64: BitVec 256),
(0xffffffffffbc14d4#64 ++ 0x2fb49cee237a52cf#64 ++ 0xffffffffffb41f80#64 ++ 0x0f9c1c2e235250c7#64: BitVec 256),
(0xffffffffffcc0068#64 ++ 0x4fa5096f8ba38f4f#64 ++ 0xffffffffffc8e000#64 ++ 0x0fe0084f89a30f0b#64: BitVec 256),
(0xffffffffffff2101#64 ++ 0x0fa43ff96bf313fd#64 ++ 0x00000000007f0000#64 ++ 0x000011f06ab113dc#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject37 : optimized 7 (8-front37.length) front37 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live37 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 7 front37.toFinset := by
  intro h
  have yes := optimized_complete hg 7 front37 (8-front37.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject37] at yes
  contradiction

def front38 : List W := [
(0x00000000004c0000#64 ++ 0x0da408280b200304#64 ++ 0x0000000000486000#64 ++ 0x0fa0080209a00b00#64: BitVec 256),
(0x000000000053eb33#64 ++ 0x994a627e5c763d70#64 ++ 0x00000000000fff01#64 ++ 0x8c5a626e1c760c70#64: BitVec 256),
(0x000000000073ffff#64 ++ 0xf05bf797fcdfffb6#64 ++ 0x000000000070ffff#64 ++ 0xf0001f87d4caffa4#64: BitVec 256),
(0xffffffffff90deff#64 ++ 0xf0dbc86e945cef87#64 ++ 0xffffffffffb146f1#64 ++ 0x7059ca6a045cab87#64: BitVec 256),
(0xffffffffffa0defe#64 ++ 0xf25bd5d7f48feccb#64 ++ 0xffffffffff82987e#64 ++ 0x005b85ddf00fe44b#64: BitVec 256),
(0xffffffffffbc14d4#64 ++ 0x2fb49cee237a52cf#64 ++ 0xffffffffffb41f80#64 ++ 0x0f9c1c2e235250c7#64: BitVec 256),
(0xffffffffffcc0068#64 ++ 0x4fa5096f8ba38f4f#64 ++ 0xffffffffffc8e000#64 ++ 0x0fe0084f89a30f0b#64: BitVec 256),
(0xffffffffffff2101#64 ++ 0x0fa43ff96bf313fd#64 ++ 0x00000000007f0000#64 ++ 0x000011f06ab113dc#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject38 : optimized 7 (8-front38.length) front38 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live38 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 7 front38.toFinset := by
  intro h
  have yes := optimized_complete hg 7 front38 (8-front38.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject38] at yes
  contradiction

def front39 : List W := [
(0x00000000004c0000#64 ++ 0x0f2401010ba30048#64 ++ 0x000000000048a000#64 ++ 0x0fa0000589a30408#64: BitVec 256),
(0x000000000053eb33#64 ++ 0x994a627e5c763d70#64 ++ 0x00000000000fff01#64 ++ 0x8c5a626e1c760c70#64: BitVec 256),
(0x000000000073ffff#64 ++ 0xf05bf797fcdfffb6#64 ++ 0x000000000070ffff#64 ++ 0xf0001f87d4caffa4#64: BitVec 256),
(0xffffffffff90deff#64 ++ 0xf0dbc86e945cef87#64 ++ 0xffffffffffb146f1#64 ++ 0x7059ca6a045cab87#64: BitVec 256),
(0xffffffffffa0defe#64 ++ 0xf25bd5d7f48feccb#64 ++ 0xffffffffff82987e#64 ++ 0x005b85ddf00fe44b#64: BitVec 256),
(0xffffffffffbc14d4#64 ++ 0x2fb49cee237a52cf#64 ++ 0xffffffffffb41f80#64 ++ 0x0f9c1c2e235250c7#64: BitVec 256),
(0xffffffffffcc0068#64 ++ 0x4fa5096f8ba38f4f#64 ++ 0xffffffffffc8e000#64 ++ 0x0fe0084f89a30f0b#64: BitVec 256),
(0xffffffffffff2101#64 ++ 0x0fa43ff96bf313fd#64 ++ 0x00000000007f0000#64 ++ 0x000011f06ab113dc#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject39 : optimized 7 (8-front39.length) front39 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live39 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 7 front39.toFinset := by
  intro h
  have yes := optimized_complete hg 7 front39 (8-front39.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject39] at yes
  contradiction

def front40 : List W := [
(0x0000000000532101#64 ++ 0x0000220008501334#64 ++ 0x0000000000706781#64 ++ 0xf0001a0204c01ba4#64: BitVec 256),
(0x000000000053eb33#64 ++ 0x994a627e5c763d70#64 ++ 0x00000000000fff01#64 ++ 0x8c5a626e1c760c70#64: BitVec 256),
(0x000000000073ffff#64 ++ 0xf05bf797fcdfffb6#64 ++ 0x000000000070ffff#64 ++ 0xf0001f87d4caffa4#64: BitVec 256),
(0xffffffffff90deff#64 ++ 0xf0dbc86e945cef87#64 ++ 0xffffffffffb146f1#64 ++ 0x7059ca6a045cab87#64: BitVec 256),
(0xffffffffffa0defe#64 ++ 0xf25bd5d7f48feccb#64 ++ 0xffffffffff82987e#64 ++ 0x005b85ddf00fe44b#64: BitVec 256),
(0xffffffffffbc14d4#64 ++ 0x2fb49cee237a52cf#64 ++ 0xffffffffffb41f80#64 ++ 0x0f9c1c2e235250c7#64: BitVec 256),
(0xffffffffffcc0068#64 ++ 0x4fa5096f8ba38f4f#64 ++ 0xffffffffffc8e000#64 ++ 0x0fe0084f89a30f0b#64: BitVec 256),
(0xffffffffffff2101#64 ++ 0x0fa43ff96bf313fd#64 ++ 0x00000000007f0000#64 ++ 0x000011f06ab113dc#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject40 : optimized 7 (8-front40.length) front40 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live40 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 7 front40.toFinset := by
  intro h
  have yes := optimized_complete hg 7 front40 (8-front40.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject40] at yes
  contradiction

def front41 : List W := [
(0x0000000000532101#64 ++ 0x0000220008501334#64 ++ 0x0000000000706781#64 ++ 0xf0001a0204c01ba4#64: BitVec 256),
(0x000000000053eb33#64 ++ 0x994a627e5c763d70#64 ++ 0x00000000000fff01#64 ++ 0x8c5a626e1c760c70#64: BitVec 256),
(0x000000000073ffff#64 ++ 0xf05bf797fcdfffb6#64 ++ 0x000000000070ffff#64 ++ 0xf0001f87d4caffa4#64: BitVec 256),
(0xffffffffff90deff#64 ++ 0xf0dbc86e945cef87#64 ++ 0xffffffffffb146f1#64 ++ 0x7059ca6a045cab87#64: BitVec 256),
(0xffffffffffbc14d4#64 ++ 0x2fb49cee237a52cf#64 ++ 0xffffffffffb41f80#64 ++ 0x0f9c1c2e235250c7#64: BitVec 256),
(0xffffffffffcc0068#64 ++ 0x4fa5096f8ba38f4f#64 ++ 0xffffffffffc8e000#64 ++ 0x0fe0084f89a30f0b#64: BitVec 256),
(0xffffffffffff2101#64 ++ 0x0fa43ff96bf313fd#64 ++ 0x00000000007f0000#64 ++ 0x000011f06ab113dc#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject41 : optimized 7 (8-front41.length) front41 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live41 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 7 front41.toFinset := by
  intro h
  have yes := optimized_complete hg 7 front41 (8-front41.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject41] at yes
  contradiction

def front42 : List W := [
(0x0000000000532101#64 ++ 0x0900222808701130#64 ++ 0x00000000000d6701#64 ++ 0x8c0062220c700830#64: BitVec 256),
(0x000000000053eb33#64 ++ 0x994a627e5c763d70#64 ++ 0x00000000000fff01#64 ++ 0x8c5a626e1c760c70#64: BitVec 256),
(0x000000000073ffff#64 ++ 0xf05bf797fcdfffb6#64 ++ 0x000000000070ffff#64 ++ 0xf0001f87d4caffa4#64: BitVec 256),
(0xffffffffff90deff#64 ++ 0xf0dbc86e945cef87#64 ++ 0xffffffffffb146f1#64 ++ 0x7059ca6a045cab87#64: BitVec 256),
(0xffffffffffa0defe#64 ++ 0xf25bd5d7f48feccb#64 ++ 0xffffffffff82987e#64 ++ 0x005b85ddf00fe44b#64: BitVec 256),
(0xffffffffffbc14d4#64 ++ 0x2fb49cee237a52cf#64 ++ 0xffffffffffb41f80#64 ++ 0x0f9c1c2e235250c7#64: BitVec 256),
(0xffffffffffcc0068#64 ++ 0x4fa5096f8ba38f4f#64 ++ 0xffffffffffc8e000#64 ++ 0x0fe0084f89a30f0b#64: BitVec 256),
(0xffffffffffff2101#64 ++ 0x0fa43ff96bf313fd#64 ++ 0x00000000007f0000#64 ++ 0x000011f06ab113dc#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject42 : optimized 7 (8-front42.length) front42 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live42 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 7 front42.toFinset := by
  intro h
  have yes := optimized_complete hg 7 front42 (8-front42.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject42] at yes
  contradiction

def front43 : List W := [
(0x0000000000532101#64 ++ 0x0900227848721170#64 ++ 0x00000000000f0000#64 ++ 0x0000006008300050#64: BitVec 256),
(0x000000000053eb33#64 ++ 0x994a627e5c763d70#64 ++ 0x00000000000fff01#64 ++ 0x8c5a626e1c760c70#64: BitVec 256),
(0x000000000073ffff#64 ++ 0xf05bf797fcdfffb6#64 ++ 0x000000000070ffff#64 ++ 0xf0001f87d4caffa4#64: BitVec 256),
(0xffffffffff90deff#64 ++ 0xf0dbc86e945cef87#64 ++ 0xffffffffffb146f1#64 ++ 0x7059ca6a045cab87#64: BitVec 256),
(0xffffffffffa0defe#64 ++ 0xf25bd5d7f48feccb#64 ++ 0xffffffffff82987e#64 ++ 0x005b85ddf00fe44b#64: BitVec 256),
(0xffffffffffbc14d4#64 ++ 0x2fb49cee237a52cf#64 ++ 0xffffffffffb41f80#64 ++ 0x0f9c1c2e235250c7#64: BitVec 256),
(0xffffffffffcc0068#64 ++ 0x4fa5096f8ba38f4f#64 ++ 0xffffffffffc8e000#64 ++ 0x0fe0084f89a30f0b#64: BitVec 256),
(0xffffffffffff2101#64 ++ 0x0fa43ff96bf313fd#64 ++ 0x00000000007f0000#64 ++ 0x000011f06ab113dc#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject43 : optimized 7 (8-front43.length) front43 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live43 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 7 front43.toFinset := by
  intro h
  have yes := optimized_complete hg 7 front43 (8-front43.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject43] at yes
  contradiction

def front44 : List W := [
(0x000000000053eb33#64 ++ 0x904a62165c563d30#64 ++ 0x000000000000ff01#64 ++ 0x8000020614420c20#64: BitVec 256),
(0x000000000053eb33#64 ++ 0x994a627e5c763d70#64 ++ 0x00000000000fff01#64 ++ 0x8c5a626e1c760c70#64: BitVec 256),
(0x000000000073ffff#64 ++ 0xf05bf797fcdfffb6#64 ++ 0x000000000070ffff#64 ++ 0xf0001f87d4caffa4#64: BitVec 256),
(0xffffffffff90deff#64 ++ 0xf0dbc86e945cef87#64 ++ 0xffffffffffb146f1#64 ++ 0x7059ca6a045cab87#64: BitVec 256),
(0xffffffffffa0defe#64 ++ 0xf25bd5d7f48feccb#64 ++ 0xffffffffff82987e#64 ++ 0x005b85ddf00fe44b#64: BitVec 256),
(0xffffffffffbc14d4#64 ++ 0x2fb49cee237a52cf#64 ++ 0xffffffffffb41f80#64 ++ 0x0f9c1c2e235250c7#64: BitVec 256),
(0xffffffffffcc0068#64 ++ 0x4fa5096f8ba38f4f#64 ++ 0xffffffffffc8e000#64 ++ 0x0fe0084f89a30f0b#64: BitVec 256),
(0xffffffffffff2101#64 ++ 0x0fa43ff96bf313fd#64 ++ 0x00000000007f0000#64 ++ 0x000011f06ab113dc#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject44 : optimized 7 (8-front44.length) front44 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live44 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 7 front44.toFinset := by
  intro h
  have yes := optimized_complete hg 7 front44 (8-front44.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject44] at yes
  contradiction

def front45 : List W := [
(0x000000000053eb33#64 ++ 0x904a62165c563d30#64 ++ 0x000000000000ff01#64 ++ 0x8000020614420c20#64: BitVec 256),
(0x000000000073ffff#64 ++ 0xf05bf797fcdfffb6#64 ++ 0x000000000070ffff#64 ++ 0xf0001f87d4caffa4#64: BitVec 256),
(0xffffffffff90deff#64 ++ 0xf0dbc86e945cef87#64 ++ 0xffffffffffb146f1#64 ++ 0x7059ca6a045cab87#64: BitVec 256),
(0xffffffffffa0defe#64 ++ 0xf25bd5d7f48feccb#64 ++ 0xffffffffff82987e#64 ++ 0x005b85ddf00fe44b#64: BitVec 256),
(0xffffffffffbc14d4#64 ++ 0x2fb49cee237a52cf#64 ++ 0xffffffffffb41f80#64 ++ 0x0f9c1c2e235250c7#64: BitVec 256),
(0xffffffffffcc0068#64 ++ 0x4fa5096f8ba38f4f#64 ++ 0xffffffffffc8e000#64 ++ 0x0fe0084f89a30f0b#64: BitVec 256),
(0xffffffffffff2101#64 ++ 0x0fa43ff96bf313fd#64 ++ 0x00000000007f0000#64 ++ 0x000011f06ab113dc#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject45 : optimized 7 (8-front45.length) front45 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live45 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 7 front45.toFinset := by
  intro h
  have yes := optimized_complete hg 7 front45 (8-front45.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject45] at yes
  contradiction

def front46 : List W := [
(0x000000000053eb33#64 ++ 0x994a627e5c763d70#64 ++ 0x00000000000fff01#64 ++ 0x8c5a626e1c760c70#64: BitVec 256),
(0x00000000005f2101#64 ++ 0x0da42a280b701334#64 ++ 0x00000000007d0000#64 ++ 0x000010200ab01394#64: BitVec 256),
(0x000000000073ffff#64 ++ 0xf05bf797fcdfffb6#64 ++ 0x000000000070ffff#64 ++ 0xf0001f87d4caffa4#64: BitVec 256),
(0xffffffffff90deff#64 ++ 0xf0dbc86e945cef87#64 ++ 0xffffffffffb146f1#64 ++ 0x7059ca6a045cab87#64: BitVec 256),
(0xffffffffffa0defe#64 ++ 0xf25bd5d7f48feccb#64 ++ 0xffffffffff82987e#64 ++ 0x005b85ddf00fe44b#64: BitVec 256),
(0xffffffffffbc14d4#64 ++ 0x2fb49cee237a52cf#64 ++ 0xffffffffffb41f80#64 ++ 0x0f9c1c2e235250c7#64: BitVec 256),
(0xffffffffffcc0068#64 ++ 0x4fa5096f8ba38f4f#64 ++ 0xffffffffffc8e000#64 ++ 0x0fe0084f89a30f0b#64: BitVec 256),
(0xffffffffffff2101#64 ++ 0x0fa43ff96bf313fd#64 ++ 0x00000000007f0000#64 ++ 0x000011f06ab113dc#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject46 : optimized 7 (8-front46.length) front46 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live46 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 7 front46.toFinset := by
  intro h
  have yes := optimized_complete hg 7 front46 (8-front46.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject46] at yes
  contradiction

def front47 : List W := [
(0x000000000053eb33#64 ++ 0x994a627e5c763d70#64 ++ 0x00000000000fff01#64 ++ 0x8c5a626e1c760c70#64: BitVec 256),
(0x0000000000632100#64 ++ 0x0000379168831030#64 ++ 0x000000000040b90e#64 ++ 0x80001585d0825420#64: BitVec 256),
(0x000000000073ffff#64 ++ 0xf05bf797fcdfffb6#64 ++ 0x000000000070ffff#64 ++ 0xf0001f87d4caffa4#64: BitVec 256),
(0xffffffffff90deff#64 ++ 0xf0dbc86e945cef87#64 ++ 0xffffffffffb146f1#64 ++ 0x7059ca6a045cab87#64: BitVec 256),
(0xffffffffffa0defe#64 ++ 0xf25bd5d7f48feccb#64 ++ 0xffffffffff82987e#64 ++ 0x005b85ddf00fe44b#64: BitVec 256),
(0xffffffffffbc14d4#64 ++ 0x2fb49cee237a52cf#64 ++ 0xffffffffffb41f80#64 ++ 0x0f9c1c2e235250c7#64: BitVec 256),
(0xffffffffffcc0068#64 ++ 0x4fa5096f8ba38f4f#64 ++ 0xffffffffffc8e000#64 ++ 0x0fe0084f89a30f0b#64: BitVec 256),
(0xffffffffffff2101#64 ++ 0x0fa43ff96bf313fd#64 ++ 0x00000000007f0000#64 ++ 0x000011f06ab113dc#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject47 : optimized 7 (8-front47.length) front47 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live47 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 7 front47.toFinset := by
  intro h
  have yes := optimized_complete hg 7 front47 (8-front47.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject47] at yes
  contradiction

def front48 : List W := [
(0x000000000053eb33#64 ++ 0x994a627e5c763d70#64 ++ 0x00000000000fff01#64 ++ 0x8c5a626e1c760c70#64: BitVec 256),
(0x0000000000632100#64 ++ 0x0000379168831030#64 ++ 0x000000000040b90e#64 ++ 0x80001585d0825420#64: BitVec 256),
(0x000000000073ffff#64 ++ 0xf05bf797fcdfffb6#64 ++ 0x000000000070ffff#64 ++ 0xf0001f87d4caffa4#64: BitVec 256),
(0xffffffffffa0defe#64 ++ 0xf25bd5d7f48feccb#64 ++ 0xffffffffff82987e#64 ++ 0x005b85ddf00fe44b#64: BitVec 256),
(0xffffffffffbc14d4#64 ++ 0x2fb49cee237a52cf#64 ++ 0xffffffffffb41f80#64 ++ 0x0f9c1c2e235250c7#64: BitVec 256),
(0xffffffffffcc0068#64 ++ 0x4fa5096f8ba38f4f#64 ++ 0xffffffffffc8e000#64 ++ 0x0fe0084f89a30f0b#64: BitVec 256),
(0xffffffffffff2101#64 ++ 0x0fa43ff96bf313fd#64 ++ 0x00000000007f0000#64 ++ 0x000011f06ab113dc#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject48 : optimized 7 (8-front48.length) front48 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live48 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 7 front48.toFinset := by
  intro h
  have yes := optimized_complete hg 7 front48 (8-front48.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject48] at yes
  contradiction

def front49 : List W := [
(0x000000000053eb33#64 ++ 0x994a627e5c763d70#64 ++ 0x00000000000fff01#64 ++ 0x8c5a626e1c760c70#64: BitVec 256),
(0x00000000006f2100#64 ++ 0x0f2437916ba31078#64 ++ 0x00000000004e0000#64 ++ 0x000011906aa11058#64: BitVec 256),
(0x000000000073ffff#64 ++ 0xf05bf797fcdfffb6#64 ++ 0x000000000070ffff#64 ++ 0xf0001f87d4caffa4#64: BitVec 256),
(0xffffffffff90deff#64 ++ 0xf0dbc86e945cef87#64 ++ 0xffffffffffb146f1#64 ++ 0x7059ca6a045cab87#64: BitVec 256),
(0xffffffffffa0defe#64 ++ 0xf25bd5d7f48feccb#64 ++ 0xffffffffff82987e#64 ++ 0x005b85ddf00fe44b#64: BitVec 256),
(0xffffffffffbc14d4#64 ++ 0x2fb49cee237a52cf#64 ++ 0xffffffffffb41f80#64 ++ 0x0f9c1c2e235250c7#64: BitVec 256),
(0xffffffffffcc0068#64 ++ 0x4fa5096f8ba38f4f#64 ++ 0xffffffffffc8e000#64 ++ 0x0fe0084f89a30f0b#64: BitVec 256),
(0xffffffffffff2101#64 ++ 0x0fa43ff96bf313fd#64 ++ 0x00000000007f0000#64 ++ 0x000011f06ab113dc#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject49 : optimized 7 (8-front49.length) front49 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live49 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 7 front49.toFinset := by
  intro h
  have yes := optimized_complete hg 7 front49 (8-front49.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject49] at yes
  contradiction

def front50 : List W := [
(0x000000000053eb33#64 ++ 0x994a627e5c763d70#64 ++ 0x00000000000fff01#64 ++ 0x8c5a626e1c760c70#64: BitVec 256),
(0x0000000000732101#64 ++ 0x0000379168d313b4#64 ++ 0x0000000000700000#64 ++ 0x0000118040801384#64: BitVec 256),
(0x000000000073ffff#64 ++ 0xf05bf797fcdfffb6#64 ++ 0x000000000070ffff#64 ++ 0xf0001f87d4caffa4#64: BitVec 256),
(0xffffffffff90deff#64 ++ 0xf0dbc86e945cef87#64 ++ 0xffffffffffb146f1#64 ++ 0x7059ca6a045cab87#64: BitVec 256),
(0xffffffffffa0defe#64 ++ 0xf25bd5d7f48feccb#64 ++ 0xffffffffff82987e#64 ++ 0x005b85ddf00fe44b#64: BitVec 256),
(0xffffffffffbc14d4#64 ++ 0x2fb49cee237a52cf#64 ++ 0xffffffffffb41f80#64 ++ 0x0f9c1c2e235250c7#64: BitVec 256),
(0xffffffffffcc0068#64 ++ 0x4fa5096f8ba38f4f#64 ++ 0xffffffffffc8e000#64 ++ 0x0fe0084f89a30f0b#64: BitVec 256),
(0xffffffffffff2101#64 ++ 0x0fa43ff96bf313fd#64 ++ 0x00000000007f0000#64 ++ 0x000011f06ab113dc#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject50 : optimized 7 (8-front50.length) front50 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live50 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 7 front50.toFinset := by
  intro h
  have yes := optimized_complete hg 7 front50 (8-front50.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject50] at yes
  contradiction

def front51 : List W := [
(0x000000000053eb33#64 ++ 0x994a627e5c763d70#64 ++ 0x00000000000fff01#64 ++ 0x8c5a626e1c760c70#64: BitVec 256),
(0x000000000073ffff#64 ++ 0xf05bf797fcdfffb6#64 ++ 0x000000000070ffff#64 ++ 0xf0001f87d4caffa4#64: BitVec 256),
(0x000000000073ffff#64 ++ 0xf95bf7fffcfffff6#64 ++ 0x00000000007fffff#64 ++ 0xfc5a7fefdcfefff4#64: BitVec 256),
(0xffffffffff90deff#64 ++ 0xf0dbc86e945cef87#64 ++ 0xffffffffffb146f1#64 ++ 0x7059ca6a045cab87#64: BitVec 256),
(0xffffffffffa0defe#64 ++ 0xf25bd5d7f48feccb#64 ++ 0xffffffffff82987e#64 ++ 0x005b85ddf00fe44b#64: BitVec 256),
(0xffffffffffbc14d4#64 ++ 0x2fb49cee237a52cf#64 ++ 0xffffffffffb41f80#64 ++ 0x0f9c1c2e235250c7#64: BitVec 256),
(0xffffffffffcc0068#64 ++ 0x4fa5096f8ba38f4f#64 ++ 0xffffffffffc8e000#64 ++ 0x0fe0084f89a30f0b#64: BitVec 256),
(0xffffffffffff2101#64 ++ 0x0fa43ff96bf313fd#64 ++ 0x00000000007f0000#64 ++ 0x000011f06ab113dc#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject51 : optimized 7 (8-front51.length) front51 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live51 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 7 front51.toFinset := by
  intro h
  have yes := optimized_complete hg 7 front51 (8-front51.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject51] at yes
  contradiction

def front52 : List W := [
(0x000000000053eb33#64 ++ 0x994a627e5c763d70#64 ++ 0x00000000000fff01#64 ++ 0x8c5a626e1c760c70#64: BitVec 256),
(0x000000000073ffff#64 ++ 0xf05bf797fcdfffb6#64 ++ 0x000000000070ffff#64 ++ 0xf0001f87d4caffa4#64: BitVec 256),
(0xffffffffff800000#64 ++ 0x0080086800000001#64 ++ 0xffffffffff810000#64 ++ 0x0059c06800140003#64: BitVec 256),
(0xffffffffff90deff#64 ++ 0xf0dbc86e945cef87#64 ++ 0xffffffffffb146f1#64 ++ 0x7059ca6a045cab87#64: BitVec 256),
(0xffffffffffa0defe#64 ++ 0xf25bd5d7f48feccb#64 ++ 0xffffffffff82987e#64 ++ 0x005b85ddf00fe44b#64: BitVec 256),
(0xffffffffffbc14d4#64 ++ 0x2fb49cee237a52cf#64 ++ 0xffffffffffb41f80#64 ++ 0x0f9c1c2e235250c7#64: BitVec 256),
(0xffffffffffcc0068#64 ++ 0x4fa5096f8ba38f4f#64 ++ 0xffffffffffc8e000#64 ++ 0x0fe0084f89a30f0b#64: BitVec 256),
(0xffffffffffff2101#64 ++ 0x0fa43ff96bf313fd#64 ++ 0x00000000007f0000#64 ++ 0x000011f06ab113dc#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject52 : optimized 7 (8-front52.length) front52 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live52 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 7 front52.toFinset := by
  intro h
  have yes := optimized_complete hg 7 front52 (8-front52.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject52] at yes
  contradiction

def front53 : List W := [
(0x000000000053eb33#64 ++ 0x994a627e5c763d70#64 ++ 0x00000000000fff01#64 ++ 0x8c5a626e1c760c70#64: BitVec 256),
(0x000000000073ffff#64 ++ 0xf05bf797fcdfffb6#64 ++ 0x000000000070ffff#64 ++ 0xf0001f87d4caffa4#64: BitVec 256),
(0xffffffffff800000#64 ++ 0x0200004000000049#64 ++ 0xffffffffff820000#64 ++ 0x005b80582005004b#64: BitVec 256),
(0xffffffffff90deff#64 ++ 0xf0dbc86e945cef87#64 ++ 0xffffffffffb146f1#64 ++ 0x7059ca6a045cab87#64: BitVec 256),
(0xffffffffffa0defe#64 ++ 0xf25bd5d7f48feccb#64 ++ 0xffffffffff82987e#64 ++ 0x005b85ddf00fe44b#64: BitVec 256),
(0xffffffffffbc14d4#64 ++ 0x2fb49cee237a52cf#64 ++ 0xffffffffffb41f80#64 ++ 0x0f9c1c2e235250c7#64: BitVec 256),
(0xffffffffffcc0068#64 ++ 0x4fa5096f8ba38f4f#64 ++ 0xffffffffffc8e000#64 ++ 0x0fe0084f89a30f0b#64: BitVec 256),
(0xffffffffffff2101#64 ++ 0x0fa43ff96bf313fd#64 ++ 0x00000000007f0000#64 ++ 0x000011f06ab113dc#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject53 : optimized 7 (8-front53.length) front53 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live53 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 7 front53.toFinset := by
  intro h
  have yes := optimized_complete hg 7 front53 (8-front53.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject53] at yes
  contradiction

def front54 : List W := [
(0x000000000053eb33#64 ++ 0x994a627e5c763d70#64 ++ 0x00000000000fff01#64 ++ 0x8c5a626e1c760c70#64: BitVec 256),
(0x000000000073ffff#64 ++ 0xf05bf797fcdfffb6#64 ++ 0x000000000070ffff#64 ++ 0xf0001f87d4caffa4#64: BitVec 256),
(0xffffffffff800068#64 ++ 0x4081086e80008f07#64 ++ 0xffffffffff804000#64 ++ 0x0040084a00000b03#64: BitVec 256),
(0xffffffffff90deff#64 ++ 0xf0dbc86e945cef87#64 ++ 0xffffffffffb146f1#64 ++ 0x7059ca6a045cab87#64: BitVec 256),
(0xffffffffffa0defe#64 ++ 0xf25bd5d7f48feccb#64 ++ 0xffffffffff82987e#64 ++ 0x005b85ddf00fe44b#64: BitVec 256),
(0xffffffffffbc14d4#64 ++ 0x2fb49cee237a52cf#64 ++ 0xffffffffffb41f80#64 ++ 0x0f9c1c2e235250c7#64: BitVec 256),
(0xffffffffffcc0068#64 ++ 0x4fa5096f8ba38f4f#64 ++ 0xffffffffffc8e000#64 ++ 0x0fe0084f89a30f0b#64: BitVec 256),
(0xffffffffffff2101#64 ++ 0x0fa43ff96bf313fd#64 ++ 0x00000000007f0000#64 ++ 0x000011f06ab113dc#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject54 : optimized 7 (8-front54.length) front54 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live54 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 7 front54.toFinset := by
  intro h
  have yes := optimized_complete hg 7 front54 (8-front54.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject54] at yes
  contradiction

def front55 : List W := [
(0x000000000053eb33#64 ++ 0x994a627e5c763d70#64 ++ 0x00000000000fff01#64 ++ 0x8c5a626e1c760c70#64: BitVec 256),
(0x000000000073ffff#64 ++ 0xf05bf797fcdfffb6#64 ++ 0x000000000070ffff#64 ++ 0xf0001f87d4caffa4#64: BitVec 256),
(0xffffffffff800068#64 ++ 0x4201014780838c4b#64 ++ 0xffffffffff808000#64 ++ 0x0040004d8003040b#64: BitVec 256),
(0xffffffffff90deff#64 ++ 0xf0dbc86e945cef87#64 ++ 0xffffffffffb146f1#64 ++ 0x7059ca6a045cab87#64: BitVec 256),
(0xffffffffffa0defe#64 ++ 0xf25bd5d7f48feccb#64 ++ 0xffffffffff82987e#64 ++ 0x005b85ddf00fe44b#64: BitVec 256),
(0xffffffffffbc14d4#64 ++ 0x2fb49cee237a52cf#64 ++ 0xffffffffffb41f80#64 ++ 0x0f9c1c2e235250c7#64: BitVec 256),
(0xffffffffffcc0068#64 ++ 0x4fa5096f8ba38f4f#64 ++ 0xffffffffffc8e000#64 ++ 0x0fe0084f89a30f0b#64: BitVec 256),
(0xffffffffffff2101#64 ++ 0x0fa43ff96bf313fd#64 ++ 0x00000000007f0000#64 ++ 0x000011f06ab113dc#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject55 : optimized 7 (8-front55.length) front55 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live55 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 7 front55.toFinset := by
  intro h
  have yes := optimized_complete hg 7 front55 (8-front55.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject55] at yes
  contradiction

def front56 : List W := [
(0x000000000053eb33#64 ++ 0x994a627e5c763d70#64 ++ 0x00000000000fff01#64 ++ 0x8c5a626e1c760c70#64: BitVec 256),
(0x000000000073ffff#64 ++ 0xf05bf797fcdfffb6#64 ++ 0x000000000070ffff#64 ++ 0xf0001f87d4caffa4#64: BitVec 256),
(0xffffffffff8014cc#64 ++ 0x609188008008c287#64 ++ 0xffffffffffb000f0#64 ++ 0x700188000008a387#64: BitVec 256),
(0xffffffffff90deff#64 ++ 0xf0dbc86e945cef87#64 ++ 0xffffffffffb146f1#64 ++ 0x7059ca6a045cab87#64: BitVec 256),
(0xffffffffffa0defe#64 ++ 0xf25bd5d7f48feccb#64 ++ 0xffffffffff82987e#64 ++ 0x005b85ddf00fe44b#64: BitVec 256),
(0xffffffffffbc14d4#64 ++ 0x2fb49cee237a52cf#64 ++ 0xffffffffffb41f80#64 ++ 0x0f9c1c2e235250c7#64: BitVec 256),
(0xffffffffffcc0068#64 ++ 0x4fa5096f8ba38f4f#64 ++ 0xffffffffffc8e000#64 ++ 0x0fe0084f89a30f0b#64: BitVec 256),
(0xffffffffffff2101#64 ++ 0x0fa43ff96bf313fd#64 ++ 0x00000000007f0000#64 ++ 0x000011f06ab113dc#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject56 : optimized 7 (8-front56.length) front56 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live56 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 7 front56.toFinset := by
  intro h
  have yes := optimized_complete hg 7 front56 (8-front56.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject56] at yes
  contradiction

def front57 : List W := [
(0x000000000053eb33#64 ++ 0x994a627e5c763d70#64 ++ 0x00000000000fff01#64 ++ 0x8c5a626e1c760c70#64: BitVec 256),
(0x000000000073ffff#64 ++ 0xf05bf797fcdfffb6#64 ++ 0x000000000070ffff#64 ++ 0xf0001f87d4caffa4#64: BitVec 256),
(0xffffffffff80defe#64 ++ 0xf05bc046940cec83#64 ++ 0xffffffffff800070#64 ++ 0x00598048000ca003#64: BitVec 256),
(0xffffffffff90deff#64 ++ 0xf0dbc86e945cef87#64 ++ 0xffffffffffb146f1#64 ++ 0x7059ca6a045cab87#64: BitVec 256),
(0xffffffffffa0defe#64 ++ 0xf25bd5d7f48feccb#64 ++ 0xffffffffff82987e#64 ++ 0x005b85ddf00fe44b#64: BitVec 256),
(0xffffffffffbc14d4#64 ++ 0x2fb49cee237a52cf#64 ++ 0xffffffffffb41f80#64 ++ 0x0f9c1c2e235250c7#64: BitVec 256),
(0xffffffffffcc0068#64 ++ 0x4fa5096f8ba38f4f#64 ++ 0xffffffffffc8e000#64 ++ 0x0fe0084f89a30f0b#64: BitVec 256),
(0xffffffffffff2101#64 ++ 0x0fa43ff96bf313fd#64 ++ 0x00000000007f0000#64 ++ 0x000011f06ab113dc#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject57 : optimized 7 (8-front57.length) front57 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live57 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 7 front57.toFinset := by
  intro h
  have yes := optimized_complete hg 7 front57 (8-front57.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject57] at yes
  contradiction

def front58 : List W := [
(0x000000000053eb33#64 ++ 0x994a627e5c763d70#64 ++ 0x00000000000fff01#64 ++ 0x8c5a626e1c760c70#64: BitVec 256),
(0x000000000073ffff#64 ++ 0xf05bf797fcdfffb6#64 ++ 0x000000000070ffff#64 ++ 0xf0001f87d4caffa4#64: BitVec 256),
(0xffffffffff80defe#64 ++ 0xf05bc046940cec83#64 ++ 0xffffffffff800070#64 ++ 0x00598048000ca003#64: BitVec 256),
(0xffffffffffa0defe#64 ++ 0xf25bd5d7f48feccb#64 ++ 0xffffffffff82987e#64 ++ 0x005b85ddf00fe44b#64: BitVec 256),
(0xffffffffffbc14d4#64 ++ 0x2fb49cee237a52cf#64 ++ 0xffffffffffb41f80#64 ++ 0x0f9c1c2e235250c7#64: BitVec 256),
(0xffffffffffcc0068#64 ++ 0x4fa5096f8ba38f4f#64 ++ 0xffffffffffc8e000#64 ++ 0x0fe0084f89a30f0b#64: BitVec 256),
(0xffffffffffff2101#64 ++ 0x0fa43ff96bf313fd#64 ++ 0x00000000007f0000#64 ++ 0x000011f06ab113dc#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject58 : optimized 7 (8-front58.length) front58 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live58 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 7 front58.toFinset := by
  intro h
  have yes := optimized_complete hg 7 front58 (8-front58.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject58] at yes
  contradiction

def front59 : List W := [
(0x000000000053eb33#64 ++ 0x994a627e5c763d70#64 ++ 0x00000000000fff01#64 ++ 0x8c5a626e1c760c70#64: BitVec 256),
(0x000000000073ffff#64 ++ 0xf05bf797fcdfffb6#64 ++ 0x000000000070ffff#64 ++ 0xf0001f87d4caffa4#64: BitVec 256),
(0xffffffffff8c0000#64 ++ 0x0fa4086803200049#64 ++ 0x00000000000f0000#64 ++ 0x000000702a310058#64: BitVec 256),
(0xffffffffff90deff#64 ++ 0xf0dbc86e945cef87#64 ++ 0xffffffffffb146f1#64 ++ 0x7059ca6a045cab87#64: BitVec 256),
(0xffffffffffa0defe#64 ++ 0xf25bd5d7f48feccb#64 ++ 0xffffffffff82987e#64 ++ 0x005b85ddf00fe44b#64: BitVec 256),
(0xffffffffffbc14d4#64 ++ 0x2fb49cee237a52cf#64 ++ 0xffffffffffb41f80#64 ++ 0x0f9c1c2e235250c7#64: BitVec 256),
(0xffffffffffcc0068#64 ++ 0x4fa5096f8ba38f4f#64 ++ 0xffffffffffc8e000#64 ++ 0x0fe0084f89a30f0b#64: BitVec 256),
(0xffffffffffff2101#64 ++ 0x0fa43ff96bf313fd#64 ++ 0x00000000007f0000#64 ++ 0x000011f06ab113dc#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject59 : optimized 7 (8-front59.length) front59 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live59 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 7 front59.toFinset := by
  intro h
  have yes := optimized_complete hg 7 front59 (8-front59.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject59] at yes
  contradiction

def front60 : List W := [
(0x000000000053eb33#64 ++ 0x994a627e5c763d70#64 ++ 0x00000000000fff01#64 ++ 0x8c5a626e1c760c70#64: BitVec 256),
(0x000000000073ffff#64 ++ 0xf05bf797fcdfffb6#64 ++ 0x000000000070ffff#64 ++ 0xf0001f87d4caffa4#64: BitVec 256),
(0xffffffffff8c0000#64 ++ 0x0fa4086803200049#64 ++ 0xffffffffff840000#64 ++ 0x0f9c002823100043#64: BitVec 256),
(0xffffffffff90deff#64 ++ 0xf0dbc86e945cef87#64 ++ 0xffffffffffb146f1#64 ++ 0x7059ca6a045cab87#64: BitVec 256),
(0xffffffffffa0defe#64 ++ 0xf25bd5d7f48feccb#64 ++ 0xffffffffff82987e#64 ++ 0x005b85ddf00fe44b#64: BitVec 256),
(0xffffffffffbc14d4#64 ++ 0x2fb49cee237a52cf#64 ++ 0xffffffffffb41f80#64 ++ 0x0f9c1c2e235250c7#64: BitVec 256),
(0xffffffffffcc0068#64 ++ 0x4fa5096f8ba38f4f#64 ++ 0xffffffffffc8e000#64 ++ 0x0fe0084f89a30f0b#64: BitVec 256),
(0xffffffffffff2101#64 ++ 0x0fa43ff96bf313fd#64 ++ 0x00000000007f0000#64 ++ 0x000011f06ab113dc#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject60 : optimized 7 (8-front60.length) front60 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live60 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 7 front60.toFinset := by
  intro h
  have yes := optimized_complete hg 7 front60 (8-front60.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject60] at yes
  contradiction

def front61 : List W := [
(0x000000000053eb33#64 ++ 0x994a627e5c763d70#64 ++ 0x00000000000fff01#64 ++ 0x8c5a626e1c760c70#64: BitVec 256),
(0x000000000073ffff#64 ++ 0xf05bf797fcdfffb6#64 ++ 0x000000000070ffff#64 ++ 0xf0001f87d4caffa4#64: BitVec 256),
(0xffffffffff8c0000#64 ++ 0x0fa4086803200049#64 ++ 0xffffffffff880000#64 ++ 0x0fe000480921000b#64: BitVec 256),
(0xffffffffff90deff#64 ++ 0xf0dbc86e945cef87#64 ++ 0xffffffffffb146f1#64 ++ 0x7059ca6a045cab87#64: BitVec 256),
(0xffffffffffa0defe#64 ++ 0xf25bd5d7f48feccb#64 ++ 0xffffffffff82987e#64 ++ 0x005b85ddf00fe44b#64: BitVec 256),
(0xffffffffffbc14d4#64 ++ 0x2fb49cee237a52cf#64 ++ 0xffffffffffb41f80#64 ++ 0x0f9c1c2e235250c7#64: BitVec 256),
(0xffffffffffcc0068#64 ++ 0x4fa5096f8ba38f4f#64 ++ 0xffffffffffc8e000#64 ++ 0x0fe0084f89a30f0b#64: BitVec 256),
(0xffffffffffff2101#64 ++ 0x0fa43ff96bf313fd#64 ++ 0x00000000007f0000#64 ++ 0x000011f06ab113dc#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject61 : optimized 7 (8-front61.length) front61 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live61 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 7 front61.toFinset := by
  intro h
  have yes := optimized_complete hg 7 front61 (8-front61.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject61] at yes
  contradiction

def front62 : List W := [
(0x000000000053eb33#64 ++ 0x994a627e5c763d70#64 ++ 0x00000000000fff01#64 ++ 0x8c5a626e1c760c70#64: BitVec 256),
(0x000000000073ffff#64 ++ 0xf05bf797fcdfffb6#64 ++ 0x000000000070ffff#64 ++ 0xf0001f87d4caffa4#64: BitVec 256),
(0xffffffffff8c0040#64 ++ 0x0fa4086e0322024f#64 ++ 0xffffffffff800000#64 ++ 0x0f80080e01020003#64: BitVec 256),
(0xffffffffff90deff#64 ++ 0xf0dbc86e945cef87#64 ++ 0xffffffffffb146f1#64 ++ 0x7059ca6a045cab87#64: BitVec 256),
(0xffffffffffa0defe#64 ++ 0xf25bd5d7f48feccb#64 ++ 0xffffffffff82987e#64 ++ 0x005b85ddf00fe44b#64: BitVec 256),
(0xffffffffffbc14d4#64 ++ 0x2fb49cee237a52cf#64 ++ 0xffffffffffb41f80#64 ++ 0x0f9c1c2e235250c7#64: BitVec 256),
(0xffffffffffcc0068#64 ++ 0x4fa5096f8ba38f4f#64 ++ 0xffffffffffc8e000#64 ++ 0x0fe0084f89a30f0b#64: BitVec 256),
(0xffffffffffff2101#64 ++ 0x0fa43ff96bf313fd#64 ++ 0x00000000007f0000#64 ++ 0x000011f06ab113dc#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject62 : optimized 7 (8-front62.length) front62 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live62 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 7 front62.toFinset := by
  intro h
  have yes := optimized_complete hg 7 front62 (8-front62.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject62] at yes
  contradiction

def front63 : List W := [
(0x000000000053eb33#64 ++ 0x994a627e5c763d70#64 ++ 0x00000000000fff01#64 ++ 0x8c5a626e1c760c70#64: BitVec 256),
(0x000000000073ffff#64 ++ 0xf05bf797fcdfffb6#64 ++ 0x000000000070ffff#64 ++ 0xf0001f87d4caffa4#64: BitVec 256),
(0xffffffffff8c0048#64 ++ 0x46a509018381820f#64 ++ 0xffffffffffc00000#64 ++ 0x03a008018181030b#64: BitVec 256),
(0xffffffffff90deff#64 ++ 0xf0dbc86e945cef87#64 ++ 0xffffffffffb146f1#64 ++ 0x7059ca6a045cab87#64: BitVec 256),
(0xffffffffffa0defe#64 ++ 0xf25bd5d7f48feccb#64 ++ 0xffffffffff82987e#64 ++ 0x005b85ddf00fe44b#64: BitVec 256),
(0xffffffffffbc14d4#64 ++ 0x2fb49cee237a52cf#64 ++ 0xffffffffffb41f80#64 ++ 0x0f9c1c2e235250c7#64: BitVec 256),
(0xffffffffffcc0068#64 ++ 0x4fa5096f8ba38f4f#64 ++ 0xffffffffffc8e000#64 ++ 0x0fe0084f89a30f0b#64: BitVec 256),
(0xffffffffffff2101#64 ++ 0x0fa43ff96bf313fd#64 ++ 0x00000000007f0000#64 ++ 0x000011f06ab113dc#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject63 : optimized 7 (8-front63.length) front63 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live63 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 7 front63.toFinset := by
  intro h
  have yes := optimized_complete hg 7 front63 (8-front63.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject63] at yes
  contradiction

def front64 : List W := [
(0x000000000053eb33#64 ++ 0x994a627e5c763d70#64 ++ 0x00000000000fff01#64 ++ 0x8c5a626e1c760c70#64: BitVec 256),
(0x000000000073ffff#64 ++ 0xf05bf797fcdfffb6#64 ++ 0x000000000070ffff#64 ++ 0xf0001f87d4caffa4#64: BitVec 256),
(0xffffffffff900001#64 ++ 0x0080086800500385#64 ++ 0x0000000000310000#64 ++ 0x0000006000100384#64: BitVec 256),
(0xffffffffff90deff#64 ++ 0xf0dbc86e945cef87#64 ++ 0xffffffffffb146f1#64 ++ 0x7059ca6a045cab87#64: BitVec 256),
(0xffffffffffa0defe#64 ++ 0xf25bd5d7f48feccb#64 ++ 0xffffffffff82987e#64 ++ 0x005b85ddf00fe44b#64: BitVec 256),
(0xffffffffffbc14d4#64 ++ 0x2fb49cee237a52cf#64 ++ 0xffffffffffb41f80#64 ++ 0x0f9c1c2e235250c7#64: BitVec 256),
(0xffffffffffcc0068#64 ++ 0x4fa5096f8ba38f4f#64 ++ 0xffffffffffc8e000#64 ++ 0x0fe0084f89a30f0b#64: BitVec 256),
(0xffffffffffff2101#64 ++ 0x0fa43ff96bf313fd#64 ++ 0x00000000007f0000#64 ++ 0x000011f06ab113dc#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject64 : optimized 7 (8-front64.length) front64 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live64 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 7 front64.toFinset := by
  intro h
  have yes := optimized_complete hg 7 front64 (8-front64.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject64] at yes
  contradiction

def front65 : List W := [
(0x000000000053eb33#64 ++ 0x994a627e5c763d70#64 ++ 0x00000000000fff01#64 ++ 0x8c5a626e1c760c70#64: BitVec 256),
(0x000000000073ffff#64 ++ 0xf05bf797fcdfffb6#64 ++ 0x000000000070ffff#64 ++ 0xf0001f87d4caffa4#64: BitVec 256),
(0xffffffffff9014d4#64 ++ 0x2090886e00584287#64 ++ 0xffffffffffb00680#64 ++ 0x0018082a00500087#64: BitVec 256),
(0xffffffffff90deff#64 ++ 0xf0dbc86e945cef87#64 ++ 0xffffffffffb146f1#64 ++ 0x7059ca6a045cab87#64: BitVec 256),
(0xffffffffffa0defe#64 ++ 0xf25bd5d7f48feccb#64 ++ 0xffffffffff82987e#64 ++ 0x005b85ddf00fe44b#64: BitVec 256),
(0xffffffffffbc14d4#64 ++ 0x2fb49cee237a52cf#64 ++ 0xffffffffffb41f80#64 ++ 0x0f9c1c2e235250c7#64: BitVec 256),
(0xffffffffffcc0068#64 ++ 0x4fa5096f8ba38f4f#64 ++ 0xffffffffffc8e000#64 ++ 0x0fe0084f89a30f0b#64: BitVec 256),
(0xffffffffffff2101#64 ++ 0x0fa43ff96bf313fd#64 ++ 0x00000000007f0000#64 ++ 0x000011f06ab113dc#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject65 : optimized 7 (8-front65.length) front65 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live65 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 7 front65.toFinset := by
  intro h
  have yes := optimized_complete hg 7 front65 (8-front65.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject65] at yes
  contradiction

def front66 : List W := [
(0x000000000053eb33#64 ++ 0x994a627e5c763d70#64 ++ 0x00000000000fff01#64 ++ 0x8c5a626e1c760c70#64: BitVec 256),
(0x000000000073ffff#64 ++ 0xf05bf797fcdfffb6#64 ++ 0x000000000070ffff#64 ++ 0xf0001f87d4caffa4#64: BitVec 256),
(0xffffffffff90deff#64 ++ 0xf0dbc86e945cef87#64 ++ 0xffffffffffb146f1#64 ++ 0x7059ca6a045cab87#64: BitVec 256),
(0xffffffffffa00000#64 ++ 0x020015d1608300c9#64 ++ 0x0000000000020000#64 ++ 0x000001d060010048#64: BitVec 256),
(0xffffffffffa0defe#64 ++ 0xf25bd5d7f48feccb#64 ++ 0xffffffffff82987e#64 ++ 0x005b85ddf00fe44b#64: BitVec 256),
(0xffffffffffbc14d4#64 ++ 0x2fb49cee237a52cf#64 ++ 0xffffffffffb41f80#64 ++ 0x0f9c1c2e235250c7#64: BitVec 256),
(0xffffffffffcc0068#64 ++ 0x4fa5096f8ba38f4f#64 ++ 0xffffffffffc8e000#64 ++ 0x0fe0084f89a30f0b#64: BitVec 256),
(0xffffffffffff2101#64 ++ 0x0fa43ff96bf313fd#64 ++ 0x00000000007f0000#64 ++ 0x000011f06ab113dc#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject66 : optimized 7 (8-front66.length) front66 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live66 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 7 front66.toFinset := by
  intro h
  have yes := optimized_complete hg 7 front66 (8-front66.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject66] at yes
  contradiction

def front67 : List W := [
(0x000000000053eb33#64 ++ 0x994a627e5c763d70#64 ++ 0x00000000000fff01#64 ++ 0x8c5a626e1c760c70#64: BitVec 256),
(0x000000000073ffff#64 ++ 0xf05bf797fcdfffb6#64 ++ 0x000000000070ffff#64 ++ 0xf0001f87d4caffa4#64: BitVec 256),
(0xffffffffff90deff#64 ++ 0xf0dbc86e945cef87#64 ++ 0xffffffffffb146f1#64 ++ 0x7059ca6a045cab87#64: BitVec 256),
(0xffffffffffa014cc#64 ++ 0x62119581a089c08b#64 ++ 0xffffffffff80007e#64 ++ 0x00018591e009e00b#64: BitVec 256),
(0xffffffffffa0defe#64 ++ 0xf25bd5d7f48feccb#64 ++ 0xffffffffff82987e#64 ++ 0x005b85ddf00fe44b#64: BitVec 256),
(0xffffffffffbc14d4#64 ++ 0x2fb49cee237a52cf#64 ++ 0xffffffffffb41f80#64 ++ 0x0f9c1c2e235250c7#64: BitVec 256),
(0xffffffffffcc0068#64 ++ 0x4fa5096f8ba38f4f#64 ++ 0xffffffffffc8e000#64 ++ 0x0fe0084f89a30f0b#64: BitVec 256),
(0xffffffffffff2101#64 ++ 0x0fa43ff96bf313fd#64 ++ 0x00000000007f0000#64 ++ 0x000011f06ab113dc#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject67 : optimized 7 (8-front67.length) front67 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live67 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 7 front67.toFinset := by
  intro h
  have yes := optimized_complete hg 7 front67 (8-front67.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject67] at yes
  contradiction

def front68 : List W := [
(0x000000000053eb33#64 ++ 0x994a627e5c763d70#64 ++ 0x00000000000fff01#64 ++ 0x8c5a626e1c760c70#64: BitVec 256),
(0x000000000073ffff#64 ++ 0xf05bf797fcdfffb6#64 ++ 0x000000000070ffff#64 ++ 0xf0001f87d4caffa4#64: BitVec 256),
(0xffffffffff90deff#64 ++ 0xf0dbc86e945cef87#64 ++ 0xffffffffffb146f1#64 ++ 0x7059ca6a045cab87#64: BitVec 256),
(0xffffffffffa014d4#64 ++ 0x221094c6200a40cb#64 ++ 0xffffffffff801800#64 ++ 0x0018040c20024043#64: BitVec 256),
(0xffffffffffa0defe#64 ++ 0xf25bd5d7f48feccb#64 ++ 0xffffffffff82987e#64 ++ 0x005b85ddf00fe44b#64: BitVec 256),
(0xffffffffffbc14d4#64 ++ 0x2fb49cee237a52cf#64 ++ 0xffffffffffb41f80#64 ++ 0x0f9c1c2e235250c7#64: BitVec 256),
(0xffffffffffcc0068#64 ++ 0x4fa5096f8ba38f4f#64 ++ 0xffffffffffc8e000#64 ++ 0x0fe0084f89a30f0b#64: BitVec 256),
(0xffffffffffff2101#64 ++ 0x0fa43ff96bf313fd#64 ++ 0x00000000007f0000#64 ++ 0x000011f06ab113dc#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject68 : optimized 7 (8-front68.length) front68 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live68 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 7 front68.toFinset := by
  intro h
  have yes := optimized_complete hg 7 front68 (8-front68.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject68] at yes
  contradiction

def front69 : List W := [
(0x000000000053eb33#64 ++ 0x994a627e5c763d70#64 ++ 0x00000000000fff01#64 ++ 0x8c5a626e1c760c70#64: BitVec 256),
(0x000000000073ffff#64 ++ 0xf05bf797fcdfffb6#64 ++ 0x000000000070ffff#64 ++ 0xf0001f87d4caffa4#64: BitVec 256),
(0xffffffffff90deff#64 ++ 0xf0dbc86e945cef87#64 ++ 0xffffffffffb146f1#64 ++ 0x7059ca6a045cab87#64: BitVec 256),
(0xffffffffffa0defe#64 ++ 0xf25bd5d7f48feccb#64 ++ 0xffffffffff82987e#64 ++ 0x005b85ddf00fe44b#64: BitVec 256),
(0xffffffffffac0000#64 ++ 0x06a41d812381028d#64 ++ 0x0000000000700000#64 ++ 0x000011906281138c#64: BitVec 256),
(0xffffffffffbc14d4#64 ++ 0x2fb49cee237a52cf#64 ++ 0xffffffffffb41f80#64 ++ 0x0f9c1c2e235250c7#64: BitVec 256),
(0xffffffffffcc0068#64 ++ 0x4fa5096f8ba38f4f#64 ++ 0xffffffffffc8e000#64 ++ 0x0fe0084f89a30f0b#64: BitVec 256),
(0xffffffffffff2101#64 ++ 0x0fa43ff96bf313fd#64 ++ 0x00000000007f0000#64 ++ 0x000011f06ab113dc#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject69 : optimized 7 (8-front69.length) front69 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live69 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 7 front69.toFinset := by
  intro h
  have yes := optimized_complete hg 7 front69 (8-front69.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject69] at yes
  contradiction

def front70 : List W := [
(0x000000000053eb33#64 ++ 0x994a627e5c763d70#64 ++ 0x00000000000fff01#64 ++ 0x8c5a626e1c760c70#64: BitVec 256),
(0x000000000073ffff#64 ++ 0xf05bf797fcdfffb6#64 ++ 0x000000000070ffff#64 ++ 0xf0001f87d4caffa4#64: BitVec 256),
(0xffffffffff90deff#64 ++ 0xf0dbc86e945cef87#64 ++ 0xffffffffffb146f1#64 ++ 0x7059ca6a045cab87#64: BitVec 256),
(0xffffffffffa0defe#64 ++ 0xf25bd5d7f48feccb#64 ++ 0xffffffffff82987e#64 ++ 0x005b85ddf00fe44b#64: BitVec 256),
(0xffffffffffac14c4#64 ++ 0x26b49c802308428f#64 ++ 0xffffffffffb00080#64 ++ 0x03841c0023005087#64: BitVec 256),
(0xffffffffffbc14d4#64 ++ 0x2fb49cee237a52cf#64 ++ 0xffffffffffb41f80#64 ++ 0x0f9c1c2e235250c7#64: BitVec 256),
(0xffffffffffcc0068#64 ++ 0x4fa5096f8ba38f4f#64 ++ 0xffffffffffc8e000#64 ++ 0x0fe0084f89a30f0b#64: BitVec 256),
(0xffffffffffff2101#64 ++ 0x0fa43ff96bf313fd#64 ++ 0x00000000007f0000#64 ++ 0x000011f06ab113dc#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject70 : optimized 7 (8-front70.length) front70 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live70 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 7 front70.toFinset := by
  intro h
  have yes := optimized_complete hg 7 front70 (8-front70.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject70] at yes
  contradiction

def front71 : List W := [
(0x000000000053eb33#64 ++ 0x994a627e5c763d70#64 ++ 0x00000000000fff01#64 ++ 0x8c5a626e1c760c70#64: BitVec 256),
(0x000000000073ffff#64 ++ 0xf05bf797fcdfffb6#64 ++ 0x000000000070ffff#64 ++ 0xf0001f87d4caffa4#64: BitVec 256),
(0xffffffffff90deff#64 ++ 0xf0dbc86e945cef87#64 ++ 0xffffffffffb146f1#64 ++ 0x7059ca6a045cab87#64: BitVec 256),
(0xffffffffffa0defe#64 ++ 0xf25bd5d7f48feccb#64 ++ 0xffffffffff82987e#64 ++ 0x005b85ddf00fe44b#64: BitVec 256),
(0xffffffffffb0deff#64 ++ 0xf2dbddfff4dfefcf#64 ++ 0xffffffffffb3deff#64 ++ 0x705bcffff45fefcf#64: BitVec 256),
(0xffffffffffbc14d4#64 ++ 0x2fb49cee237a52cf#64 ++ 0xffffffffffb41f80#64 ++ 0x0f9c1c2e235250c7#64: BitVec 256),
(0xffffffffffcc0068#64 ++ 0x4fa5096f8ba38f4f#64 ++ 0xffffffffffc8e000#64 ++ 0x0fe0084f89a30f0b#64: BitVec 256),
(0xffffffffffff2101#64 ++ 0x0fa43ff96bf313fd#64 ++ 0x00000000007f0000#64 ++ 0x000011f06ab113dc#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject71 : optimized 7 (8-front71.length) front71 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live71 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 7 front71.toFinset := by
  intro h
  have yes := optimized_complete hg 7 front71 (8-front71.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject71] at yes
  contradiction

def front72 : List W := [
(0x000000000053eb33#64 ++ 0x994a627e5c763d70#64 ++ 0x00000000000fff01#64 ++ 0x8c5a626e1c760c70#64: BitVec 256),
(0x000000000073ffff#64 ++ 0xf05bf797fcdfffb6#64 ++ 0x000000000070ffff#64 ++ 0xf0001f87d4caffa4#64: BitVec 256),
(0xffffffffff90deff#64 ++ 0xf0dbc86e945cef87#64 ++ 0xffffffffffb146f1#64 ++ 0x7059ca6a045cab87#64: BitVec 256),
(0xffffffffffa0defe#64 ++ 0xf25bd5d7f48feccb#64 ++ 0xffffffffff82987e#64 ++ 0x005b85ddf00fe44b#64: BitVec 256),
(0xffffffffffbc0000#64 ++ 0x0fa41ce8237212cd#64 ++ 0x0000000000340000#64 ++ 0x00001020221010c4#64: BitVec 256),
(0xffffffffffbc14d4#64 ++ 0x2fb49cee237a52cf#64 ++ 0xffffffffffb41f80#64 ++ 0x0f9c1c2e235250c7#64: BitVec 256),
(0xffffffffffcc0068#64 ++ 0x4fa5096f8ba38f4f#64 ++ 0xffffffffffc8e000#64 ++ 0x0fe0084f89a30f0b#64: BitVec 256),
(0xffffffffffff2101#64 ++ 0x0fa43ff96bf313fd#64 ++ 0x00000000007f0000#64 ++ 0x000011f06ab113dc#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject72 : optimized 7 (8-front72.length) front72 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live72 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 7 front72.toFinset := by
  intro h
  have yes := optimized_complete hg 7 front72 (8-front72.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject72] at yes
  contradiction

def front73 : List W := [
(0x000000000053eb33#64 ++ 0x994a627e5c763d70#64 ++ 0x00000000000fff01#64 ++ 0x8c5a626e1c760c70#64: BitVec 256),
(0x000000000073ffff#64 ++ 0xf05bf797fcdfffb6#64 ++ 0x000000000070ffff#64 ++ 0xf0001f87d4caffa4#64: BitVec 256),
(0xffffffffff90deff#64 ++ 0xf0dbc86e945cef87#64 ++ 0xffffffffffb146f1#64 ++ 0x7059ca6a045cab87#64: BitVec 256),
(0xffffffffffa0defe#64 ++ 0xf25bd5d7f48feccb#64 ++ 0xffffffffff82987e#64 ++ 0x005b85ddf00fe44b#64: BitVec 256),
(0xffffffffffbc14d4#64 ++ 0x2fb49cee237a52cf#64 ++ 0xffffffffffb41f80#64 ++ 0x0f9c1c2e235250c7#64: BitVec 256),
(0xffffffffffbcdefe#64 ++ 0xffffddfff7fffecf#64 ++ 0xffffffffffb69ffe#64 ++ 0x0fdf9dfff35ff4cf#64: BitVec 256),
(0xffffffffffcc0068#64 ++ 0x4fa5096f8ba38f4f#64 ++ 0xffffffffffc8e000#64 ++ 0x0fe0084f89a30f0b#64: BitVec 256),
(0xffffffffffff2101#64 ++ 0x0fa43ff96bf313fd#64 ++ 0x00000000007f0000#64 ++ 0x000011f06ab113dc#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject73 : optimized 7 (8-front73.length) front73 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live73 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 7 front73.toFinset := by
  intro h
  have yes := optimized_complete hg 7 front73 (8-front73.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject73] at yes
  contradiction

def front74 : List W := [
(0x000000000053eb33#64 ++ 0x994a627e5c763d70#64 ++ 0x00000000000fff01#64 ++ 0x8c5a626e1c760c70#64: BitVec 256),
(0x000000000073ffff#64 ++ 0xf05bf797fcdfffb6#64 ++ 0x000000000070ffff#64 ++ 0xf0001f87d4caffa4#64: BitVec 256),
(0xffffffffff90deff#64 ++ 0xf0dbc86e945cef87#64 ++ 0xffffffffffb146f1#64 ++ 0x7059ca6a045cab87#64: BitVec 256),
(0xffffffffffa0defe#64 ++ 0xf25bd5d7f48feccb#64 ++ 0xffffffffff82987e#64 ++ 0x005b85ddf00fe44b#64: BitVec 256),
(0xffffffffffbc14d4#64 ++ 0x2fb49cee237a52cf#64 ++ 0xffffffffffb41f80#64 ++ 0x0f9c1c2e235250c7#64: BitVec 256),
(0xffffffffffbcdeff#64 ++ 0xffffdceeb77effcf#64 ++ 0xffffffffffb55ff1#64 ++ 0x7fddde6e275efbc7#64: BitVec 256),
(0xffffffffffcc0068#64 ++ 0x4fa5096f8ba38f4f#64 ++ 0xffffffffffc8e000#64 ++ 0x0fe0084f89a30f0b#64: BitVec 256),
(0xffffffffffff2101#64 ++ 0x0fa43ff96bf313fd#64 ++ 0x00000000007f0000#64 ++ 0x000011f06ab113dc#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject74 : optimized 7 (8-front74.length) front74 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live74 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 7 front74.toFinset := by
  intro h
  have yes := optimized_complete hg 7 front74 (8-front74.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject74] at yes
  contradiction

def front75 : List W := [
(0x000000000053eb33#64 ++ 0x994a627e5c763d70#64 ++ 0x00000000000fff01#64 ++ 0x8c5a626e1c760c70#64: BitVec 256),
(0x000000000073ffff#64 ++ 0xf05bf797fcdfffb6#64 ++ 0x000000000070ffff#64 ++ 0xf0001f87d4caffa4#64: BitVec 256),
(0xffffffffff90deff#64 ++ 0xf0dbc86e945cef87#64 ++ 0xffffffffffb146f1#64 ++ 0x7059ca6a045cab87#64: BitVec 256),
(0xffffffffffa0defe#64 ++ 0xf25bd5d7f48feccb#64 ++ 0xffffffffff82987e#64 ++ 0x005b85ddf00fe44b#64: BitVec 256),
(0xffffffffffbc14d4#64 ++ 0x2fb49cee237a52cf#64 ++ 0xffffffffffb41f80#64 ++ 0x0f9c1c2e235250c7#64: BitVec 256),
(0xffffffffffcc0000#64 ++ 0x0fa409690ba3034d#64 ++ 0x0000000000480000#64 ++ 0x0000004008a10308#64: BitVec 256),
(0xffffffffffcc0068#64 ++ 0x4fa5096f8ba38f4f#64 ++ 0xffffffffffc8e000#64 ++ 0x0fe0084f89a30f0b#64: BitVec 256),
(0xffffffffffff2101#64 ++ 0x0fa43ff96bf313fd#64 ++ 0x00000000007f0000#64 ++ 0x000011f06ab113dc#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject75 : optimized 7 (8-front75.length) front75 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live75 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 7 front75.toFinset := by
  intro h
  have yes := optimized_complete hg 7 front75 (8-front75.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject75] at yes
  contradiction

def front76 : List W := [
(0x000000000053eb33#64 ++ 0x994a627e5c763d70#64 ++ 0x00000000000fff01#64 ++ 0x8c5a626e1c760c70#64: BitVec 256),
(0x000000000073ffff#64 ++ 0xf05bf797fcdfffb6#64 ++ 0x000000000070ffff#64 ++ 0xf0001f87d4caffa4#64: BitVec 256),
(0xffffffffff90deff#64 ++ 0xf0dbc86e945cef87#64 ++ 0xffffffffffb146f1#64 ++ 0x7059ca6a045cab87#64: BitVec 256),
(0xffffffffffa0defe#64 ++ 0xf25bd5d7f48feccb#64 ++ 0xffffffffff82987e#64 ++ 0x005b85ddf00fe44b#64: BitVec 256),
(0xffffffffffbc14d4#64 ++ 0x2fb49cee237a52cf#64 ++ 0xffffffffffb41f80#64 ++ 0x0f9c1c2e235250c7#64: BitVec 256),
(0xffffffffffcc0068#64 ++ 0x4fa5096f8ba38f4f#64 ++ 0xffffffffffc8e000#64 ++ 0x0fe0084f89a30f0b#64: BitVec 256),
(0xffffffffffd3ffff#64 ++ 0xf9dbea7edc7efff7#64 ++ 0xffffffffffbffff1#64 ++ 0xfc5bea6e1c7eaff7#64: BitVec 256),
(0xffffffffffff2101#64 ++ 0x0fa43ff96bf313fd#64 ++ 0x00000000007f0000#64 ++ 0x000011f06ab113dc#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject76 : optimized 7 (8-front76.length) front76 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live76 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 7 front76.toFinset := by
  intro h
  have yes := optimized_complete hg 7 front76 (8-front76.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject76] at yes
  contradiction

def front77 : List W := [
(0x000000000053eb33#64 ++ 0x994a627e5c763d70#64 ++ 0x00000000000fff01#64 ++ 0x8c5a626e1c760c70#64: BitVec 256),
(0x000000000073ffff#64 ++ 0xf05bf797fcdfffb6#64 ++ 0x000000000070ffff#64 ++ 0xf0001f87d4caffa4#64: BitVec 256),
(0xffffffffff90deff#64 ++ 0xf0dbc86e945cef87#64 ++ 0xffffffffffb146f1#64 ++ 0x7059ca6a045cab87#64: BitVec 256),
(0xffffffffffa0defe#64 ++ 0xf25bd5d7f48feccb#64 ++ 0xffffffffff82987e#64 ++ 0x005b85ddf00fe44b#64: BitVec 256),
(0xffffffffffbc14d4#64 ++ 0x2fb49cee237a52cf#64 ++ 0xffffffffffb41f80#64 ++ 0x0f9c1c2e235250c7#64: BitVec 256),
(0xffffffffffcc0068#64 ++ 0x4fa5096f8ba38f4f#64 ++ 0xffffffffffc8e000#64 ++ 0x0fe0084f89a30f0b#64: BitVec 256),
(0xffffffffffdcdeff#64 ++ 0xffffc96f9fffefcf#64 ++ 0xfffffffffff9e6f1#64 ++ 0x7ff9ca6f8dffaf8f#64: BitVec 256),
(0xffffffffffff2101#64 ++ 0x0fa43ff96bf313fd#64 ++ 0x00000000007f0000#64 ++ 0x000011f06ab113dc#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject77 : optimized 7 (8-front77.length) front77 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live77 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 7 front77.toFinset := by
  intro h
  have yes := optimized_complete hg 7 front77 (8-front77.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject77] at yes
  contradiction

def front78 : List W := [
(0x000000000053eb33#64 ++ 0x994a627e5c763d70#64 ++ 0x00000000000fff01#64 ++ 0x8c5a626e1c760c70#64: BitVec 256),
(0x000000000073ffff#64 ++ 0xf05bf797fcdfffb6#64 ++ 0x000000000070ffff#64 ++ 0xf0001f87d4caffa4#64: BitVec 256),
(0xffffffffff90deff#64 ++ 0xf0dbc86e945cef87#64 ++ 0xffffffffffb146f1#64 ++ 0x7059ca6a045cab87#64: BitVec 256),
(0xffffffffffa0defe#64 ++ 0xf25bd5d7f48feccb#64 ++ 0xffffffffff82987e#64 ++ 0x005b85ddf00fe44b#64: BitVec 256),
(0xffffffffffbc14d4#64 ++ 0x2fb49cee237a52cf#64 ++ 0xffffffffffb41f80#64 ++ 0x0f9c1c2e235250c7#64: BitVec 256),
(0xffffffffffcc0068#64 ++ 0x4fa5096f8ba38f4f#64 ++ 0xffffffffffc8e000#64 ++ 0x0fe0084f89a30f0b#64: BitVec 256),
(0xffffffffffdfeb7b#64 ++ 0xdfef6b7fdff7bf7f#64 ++ 0xffffffffffcfff01#64 ++ 0x8ffa6a6f9df70f7b#64: BitVec 256),
(0xffffffffffff2101#64 ++ 0x0fa43ff96bf313fd#64 ++ 0x00000000007f0000#64 ++ 0x000011f06ab113dc#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject78 : optimized 7 (8-front78.length) front78 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live78 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 7 front78.toFinset := by
  intro h
  have yes := optimized_complete hg 7 front78 (8-front78.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject78] at yes
  contradiction

def front79 : List W := [
(0x000000000053eb33#64 ++ 0x994a627e5c763d70#64 ++ 0x00000000000fff01#64 ++ 0x8c5a626e1c760c70#64: BitVec 256),
(0x000000000073ffff#64 ++ 0xf05bf797fcdfffb6#64 ++ 0x000000000070ffff#64 ++ 0xf0001f87d4caffa4#64: BitVec 256),
(0xffffffffff90deff#64 ++ 0xf0dbc86e945cef87#64 ++ 0xffffffffffb146f1#64 ++ 0x7059ca6a045cab87#64: BitVec 256),
(0xffffffffffa0defe#64 ++ 0xf25bd5d7f48feccb#64 ++ 0xffffffffff82987e#64 ++ 0x005b85ddf00fe44b#64: BitVec 256),
(0xffffffffffbc14d4#64 ++ 0x2fb49cee237a52cf#64 ++ 0xffffffffffb41f80#64 ++ 0x0f9c1c2e235250c7#64: BitVec 256),
(0xffffffffffcc0068#64 ++ 0x4fa5096f8ba38f4f#64 ++ 0xffffffffffc8e000#64 ++ 0x0fe0084f89a30f0b#64: BitVec 256),
(0xffffffffffecdefe#64 ++ 0xffffddffffafefcf#64 ++ 0xffffffffffcaf87e#64 ++ 0x0ffb8ddff9afef4b#64: BitVec 256),
(0xffffffffffff2101#64 ++ 0x0fa43ff96bf313fd#64 ++ 0x00000000007f0000#64 ++ 0x000011f06ab113dc#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject79 : optimized 7 (8-front79.length) front79 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live79 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 7 front79.toFinset := by
  intro h
  have yes := optimized_complete hg 7 front79 (8-front79.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject79] at yes
  contradiction

def front80 : List W := [
(0x000000000053eb33#64 ++ 0x994a627e5c763d70#64 ++ 0x00000000000fff01#64 ++ 0x8c5a626e1c760c70#64: BitVec 256),
(0x000000000073ffff#64 ++ 0xf05bf797fcdfffb6#64 ++ 0x000000000070ffff#64 ++ 0xf0001f87d4caffa4#64: BitVec 256),
(0xffffffffff90deff#64 ++ 0xf0dbc86e945cef87#64 ++ 0xffffffffffb146f1#64 ++ 0x7059ca6a045cab87#64: BitVec 256),
(0xffffffffffa0defe#64 ++ 0xf25bd5d7f48feccb#64 ++ 0xffffffffff82987e#64 ++ 0x005b85ddf00fe44b#64: BitVec 256),
(0xffffffffffbc14d4#64 ++ 0x2fb49cee237a52cf#64 ++ 0xffffffffffb41f80#64 ++ 0x0f9c1c2e235250c7#64: BitVec 256),
(0xffffffffffcc0068#64 ++ 0x4fa5096f8ba38f4f#64 ++ 0xffffffffffc8e000#64 ++ 0x0fe0084f89a30f0b#64: BitVec 256),
(0xfffffffffff3ffff#64 ++ 0xf0dbfffffcdfffb7#64 ++ 0xfffffffffff1ffff#64 ++ 0xf059dfefd4deffa7#64: BitVec 256),
(0xffffffffffff2101#64 ++ 0x0fa43ff96bf313fd#64 ++ 0x00000000007f0000#64 ++ 0x000011f06ab113dc#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject80 : optimized 7 (8-front80.length) front80 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live80 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 7 front80.toFinset := by
  intro h
  have yes := optimized_complete hg 7 front80 (8-front80.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject80] at yes
  contradiction

def front81 : List W := [
(0x000000000053eb33#64 ++ 0x994a627e5c763d70#64 ++ 0x00000000000fff01#64 ++ 0x8c5a626e1c760c70#64: BitVec 256),
(0x000000000073ffff#64 ++ 0xf05bf797fcdfffb6#64 ++ 0x000000000070ffff#64 ++ 0xf0001f87d4caffa4#64: BitVec 256),
(0xffffffffff90deff#64 ++ 0xf0dbc86e945cef87#64 ++ 0xffffffffffb146f1#64 ++ 0x7059ca6a045cab87#64: BitVec 256),
(0xffffffffffa0defe#64 ++ 0xf25bd5d7f48feccb#64 ++ 0xffffffffff82987e#64 ++ 0x005b85ddf00fe44b#64: BitVec 256),
(0xffffffffffbc14d4#64 ++ 0x2fb49cee237a52cf#64 ++ 0xffffffffffb41f80#64 ++ 0x0f9c1c2e235250c7#64: BitVec 256),
(0xffffffffffcc0068#64 ++ 0x4fa5096f8ba38f4f#64 ++ 0xffffffffffc8e000#64 ++ 0x0fe0084f89a30f0b#64: BitVec 256),
(0xfffffffffff3ffff#64 ++ 0xf25bf7d7fcdfffff#64 ++ 0xfffffffffff2ffff#64 ++ 0xf05b9fdff4cfffef#64: BitVec 256),
(0xffffffffffff2101#64 ++ 0x0fa43ff96bf313fd#64 ++ 0x00000000007f0000#64 ++ 0x000011f06ab113dc#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject81 : optimized 7 (8-front81.length) front81 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live81 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 7 front81.toFinset := by
  intro h
  have yes := optimized_complete hg 7 front81 (8-front81.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject81] at yes
  contradiction

def front82 : List W := [
(0x000000000053eb33#64 ++ 0x994a627e5c763d70#64 ++ 0x00000000000fff01#64 ++ 0x8c5a626e1c760c70#64: BitVec 256),
(0x000000000073ffff#64 ++ 0xf05bf797fcdfffb6#64 ++ 0x000000000070ffff#64 ++ 0xf0001f87d4caffa4#64: BitVec 256),
(0xffffffffff90deff#64 ++ 0xf0dbc86e945cef87#64 ++ 0xffffffffffb146f1#64 ++ 0x7059ca6a045cab87#64: BitVec 256),
(0xffffffffffa0defe#64 ++ 0xf25bd5d7f48feccb#64 ++ 0xffffffffff82987e#64 ++ 0x005b85ddf00fe44b#64: BitVec 256),
(0xffffffffffbc14d4#64 ++ 0x2fb49cee237a52cf#64 ++ 0xffffffffffb41f80#64 ++ 0x0f9c1c2e235250c7#64: BitVec 256),
(0xffffffffffcc0068#64 ++ 0x4fa5096f8ba38f4f#64 ++ 0xffffffffffc8e000#64 ++ 0x0fe0084f89a30f0b#64: BitVec 256),
(0xfffffffffff3ffff#64 ++ 0xfb5bf7fffcfffdfb#64 ++ 0xffffffffff8fff7f#64 ++ 0x8c5be7fffc7fec7b#64: BitVec 256),
(0xffffffffffff2101#64 ++ 0x0fa43ff96bf313fd#64 ++ 0x00000000007f0000#64 ++ 0x000011f06ab113dc#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject82 : optimized 7 (8-front82.length) front82 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live82 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 7 front82.toFinset := by
  intro h
  have yes := optimized_complete hg 7 front82 (8-front82.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject82] at yes
  contradiction

def front83 : List W := [
(0x000000000053eb33#64 ++ 0x994a627e5c763d70#64 ++ 0x00000000000fff01#64 ++ 0x8c5a626e1c760c70#64: BitVec 256),
(0x000000000073ffff#64 ++ 0xf05bf797fcdfffb6#64 ++ 0x000000000070ffff#64 ++ 0xf0001f87d4caffa4#64: BitVec 256),
(0xffffffffff90deff#64 ++ 0xf0dbc86e945cef87#64 ++ 0xffffffffffb146f1#64 ++ 0x7059ca6a045cab87#64: BitVec 256),
(0xffffffffffa0defe#64 ++ 0xf25bd5d7f48feccb#64 ++ 0xffffffffff82987e#64 ++ 0x005b85ddf00fe44b#64: BitVec 256),
(0xffffffffffbc14d4#64 ++ 0x2fb49cee237a52cf#64 ++ 0xffffffffffb41f80#64 ++ 0x0f9c1c2e235250c7#64: BitVec 256),
(0xffffffffffcc0068#64 ++ 0x4fa5096f8ba38f4f#64 ++ 0xffffffffffc8e000#64 ++ 0x0fe0084f89a30f0b#64: BitVec 256),
(0xfffffffffffc14fc#64 ++ 0x6fb59defabfbdfcf#64 ++ 0xfffffffffffcff80#64 ++ 0x0ffc1c6fabf35fcf#64: BitVec 256),
(0xffffffffffff2101#64 ++ 0x0fa43ff96bf313fd#64 ++ 0x00000000007f0000#64 ++ 0x000011f06ab113dc#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject83 : optimized 7 (8-front83.length) front83 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live83 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 7 front83.toFinset := by
  intro h
  have yes := optimized_complete hg 7 front83 (8-front83.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject83] at yes
  contradiction

def front84 : List W := [
(0x000000000053eb33#64 ++ 0x994a627e5c763d70#64 ++ 0x00000000000fff01#64 ++ 0x8c5a626e1c760c70#64: BitVec 256),
(0x000000000073ffff#64 ++ 0xf05bf797fcdfffb6#64 ++ 0x000000000070ffff#64 ++ 0xf0001f87d4caffa4#64: BitVec 256),
(0xffffffffff90deff#64 ++ 0xf0dbc86e945cef87#64 ++ 0xffffffffffb146f1#64 ++ 0x7059ca6a045cab87#64: BitVec 256),
(0xffffffffffa0defe#64 ++ 0xf25bd5d7f48feccb#64 ++ 0xffffffffff82987e#64 ++ 0x005b85ddf00fe44b#64: BitVec 256),
(0xffffffffffbc14d4#64 ++ 0x2fb49cee237a52cf#64 ++ 0xffffffffffb41f80#64 ++ 0x0f9c1c2e235250c7#64: BitVec 256),
(0xffffffffffcc0068#64 ++ 0x4fa5096f8ba38f4f#64 ++ 0xffffffffffc8e000#64 ++ 0x0fe0084f89a30f0b#64: BitVec 256),
(0xffffffffffff2101#64 ++ 0x0fa43ff96bf313fd#64 ++ 0x00000000007f0000#64 ++ 0x000011f06ab113dc#64: BitVec 256),
(0xffffffffffff2169#64 ++ 0x4fa53fffebf39fff#64 ++ 0xffffffffffffe000#64 ++ 0x0fe019ffebb31fdf#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject84 : optimized 7 (8-front84.length) front84 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live84 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 7 front84.toFinset := by
  intro h
  have yes := optimized_complete hg 7 front84 (8-front84.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject84] at yes
  contradiction

def front85 : List W := [
(0x000000000053eb33#64 ++ 0x994a627e5c763d70#64 ++ 0x00000000000fff01#64 ++ 0x8c5a626e1c760c70#64: BitVec 256),
(0x000000000073ffff#64 ++ 0xf05bf797fcdfffb6#64 ++ 0x000000000070ffff#64 ++ 0xf0001f87d4caffa4#64: BitVec 256),
(0xffffffffff90deff#64 ++ 0xf0dbc86e945cef87#64 ++ 0xffffffffffb146f1#64 ++ 0x7059ca6a045cab87#64: BitVec 256),
(0xffffffffffa0defe#64 ++ 0xf25bd5d7f48feccb#64 ++ 0xffffffffff82987e#64 ++ 0x005b85ddf00fe44b#64: BitVec 256),
(0xffffffffffbc14d4#64 ++ 0x2fb49cee237a52cf#64 ++ 0xffffffffffb41f80#64 ++ 0x0f9c1c2e235250c7#64: BitVec 256),
(0xffffffffffcc0068#64 ++ 0x4fa5096f8ba38f4f#64 ++ 0xffffffffffc8e000#64 ++ 0x0fe0084f89a30f0b#64: BitVec 256),
(0xffffffffffff2101#64 ++ 0x0fa43ff96bf313fd#64 ++ 0x00000000007f0000#64 ++ 0x000011f06ab113dc#64: BitVec 256),
(0xffffffffffff35d5#64 ++ 0x2fb4bfff6bfb53ff#64 ++ 0xffffffffffff1f80#64 ++ 0x0f9c1dfe6bf353df#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject85 : optimized 7 (8-front85.length) front85 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live85 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 7 front85.toFinset := by
  intro h
  have yes := optimized_complete hg 7 front85 (8-front85.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject85] at yes
  contradiction

def front86 : List W := [
(0x000000000053eb33#64 ++ 0x994a627e5c763d70#64 ++ 0x00000000000fff01#64 ++ 0x8c5a626e1c760c70#64: BitVec 256),
(0x000000000073ffff#64 ++ 0xf05bf797fcdfffb6#64 ++ 0x000000000070ffff#64 ++ 0xf0001f87d4caffa4#64: BitVec 256),
(0xffffffffff90deff#64 ++ 0xf0dbc86e945cef87#64 ++ 0xffffffffffb146f1#64 ++ 0x7059ca6a045cab87#64: BitVec 256),
(0xffffffffffa0defe#64 ++ 0xf25bd5d7f48feccb#64 ++ 0xffffffffff82987e#64 ++ 0x005b85ddf00fe44b#64: BitVec 256),
(0xffffffffffbc14d4#64 ++ 0x2fb49cee237a52cf#64 ++ 0xffffffffffb41f80#64 ++ 0x0f9c1c2e235250c7#64: BitVec 256),
(0xffffffffffcc0068#64 ++ 0x4fa5096f8ba38f4f#64 ++ 0xffffffffffc8e000#64 ++ 0x0fe0084f89a30f0b#64: BitVec 256),
(0xffffffffffff2101#64 ++ 0x0fa43ff96bf313fd#64 ++ 0x00000000007f0000#64 ++ 0x000011f06ab113dc#64: BitVec 256),
(0xffffffffffffeb33#64 ++ 0x9fee7fff7ff73ffd#64 ++ 0x00000000007fff01#64 ++ 0x8c5a73fe7ef71ffc#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject86 : optimized 7 (8-front86.length) front86 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live86 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 7 front86.toFinset := by
  intro h
  have yes := optimized_complete hg 7 front86 (8-front86.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject86] at yes
  contradiction

def front87 : List W := [
(0x000000000053eb33#64 ++ 0x994a627e5c763d70#64 ++ 0x00000000000fff01#64 ++ 0x8c5a626e1c760c70#64: BitVec 256),
(0x000000000073ffff#64 ++ 0xf05bf797fcdfffb6#64 ++ 0x000000000070ffff#64 ++ 0xf0001f87d4caffa4#64: BitVec 256),
(0xffffffffff90deff#64 ++ 0xf0dbc86e945cef87#64 ++ 0xffffffffffb146f1#64 ++ 0x7059ca6a045cab87#64: BitVec 256),
(0xffffffffffa0defe#64 ++ 0xf25bd5d7f48feccb#64 ++ 0xffffffffff82987e#64 ++ 0x005b85ddf00fe44b#64: BitVec 256),
(0xffffffffffbc14d4#64 ++ 0x2fb49cee237a52cf#64 ++ 0xffffffffffb41f80#64 ++ 0x0f9c1c2e235250c7#64: BitVec 256),
(0xffffffffffcc0068#64 ++ 0x4fa5096f8ba38f4f#64 ++ 0xffffffffffc8e000#64 ++ 0x0fe0084f89a30f0b#64: BitVec 256),
(0xffffffffffff2101#64 ++ 0x0fa43ff96bf313fd#64 ++ 0x00000000007f0000#64 ++ 0x000011f06ab113dc#64: BitVec 256),
(0xfffffffffffffff7#64 ++ 0xbffefefe7f7e7fff#64 ++ 0xffffffffffbfff81#64 ++ 0x8fde7e6e3f765cf7#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject87 : optimized 7 (8-front87.length) front87 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live87 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 7 front87.toFinset := by
  intro h
  have yes := optimized_complete hg 7 front87 (8-front87.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject87] at yes
  contradiction

def front88 : List W := [
(0x000000000053eb33#64 ++ 0x994a627e5c763d70#64 ++ 0x00000000000fff01#64 ++ 0x8c5a626e1c760c70#64: BitVec 256),
(0x000000000073ffff#64 ++ 0xf05bf797fcdfffb6#64 ++ 0x000000000070ffff#64 ++ 0xf0001f87d4caffa4#64: BitVec 256),
(0xffffffffff90deff#64 ++ 0xf0dbc86e945cef87#64 ++ 0xffffffffffb146f1#64 ++ 0x7059ca6a045cab87#64: BitVec 256),
(0xffffffffffa0defe#64 ++ 0xf25bd5d7f48feccb#64 ++ 0xffffffffff82987e#64 ++ 0x005b85ddf00fe44b#64: BitVec 256),
(0xffffffffffbc14d4#64 ++ 0x2fb49cee237a52cf#64 ++ 0xffffffffffb41f80#64 ++ 0x0f9c1c2e235250c7#64: BitVec 256),
(0xffffffffffcc0068#64 ++ 0x4fa5096f8ba38f4f#64 ++ 0xffffffffffc8e000#64 ++ 0x0fe0084f89a30f0b#64: BitVec 256),
(0xffffffffffff2101#64 ++ 0x0fa43ff96bf313fd#64 ++ 0x00000000007f0000#64 ++ 0x000011f06ab113dc#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xffffffffffffffff#64 ++ 0x00000000007fffff#64 ++ 0xf0001ff7fefbfffc#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject88 : optimized 7 (8-front88.length) front88 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live88 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 7 front88.toFinset := by
  intro h
  have yes := optimized_complete hg 7 front88 (8-front88.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject88] at yes
  contradiction

def front89 : List W := [
(0x000000000053eb33#64 ++ 0x994a627e5c763d70#64 ++ 0x00000000000fff01#64 ++ 0x8c5a626e1c760c70#64: BitVec 256),
(0x000000000073ffff#64 ++ 0xf05bf797fcdfffb6#64 ++ 0x000000000070ffff#64 ++ 0xf0001f87d4caffa4#64: BitVec 256),
(0xffffffffff90deff#64 ++ 0xf0dbc86e945cef87#64 ++ 0xffffffffffb146f1#64 ++ 0x7059ca6a045cab87#64: BitVec 256),
(0xffffffffffa0defe#64 ++ 0xf25bd5d7f48feccb#64 ++ 0xffffffffff82987e#64 ++ 0x005b85ddf00fe44b#64: BitVec 256),
(0xffffffffffbc14d4#64 ++ 0x2fb49cee237a52cf#64 ++ 0xffffffffffb41f80#64 ++ 0x0f9c1c2e235250c7#64: BitVec 256),
(0xffffffffffcc0068#64 ++ 0x4fa5096f8ba38f4f#64 ++ 0xffffffffffc8e000#64 ++ 0x0fe0084f89a30f0b#64: BitVec 256),
(0xffffffffffff2101#64 ++ 0x0fa43ff96bf313fd#64 ++ 0x00000000007f0000#64 ++ 0x000011f06ab113dc#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xffffffffffffffff#64 ++ 0xfffffffffff4ffff#64 ++ 0xff9c1faff7daffe7#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject89 : optimized 7 (8-front89.length) front89 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live89 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 7 front89.toFinset := by
  intro h
  have yes := optimized_complete hg 7 front89 (8-front89.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject89] at yes
  contradiction

def front90 : List W := [
(0x000000000053eb33#64 ++ 0x994a627e5c763d70#64 ++ 0x00000000000fff01#64 ++ 0x8c5a626e1c760c70#64: BitVec 256),
(0x000000000073ffff#64 ++ 0xf05bf797fcdfffb6#64 ++ 0x000000000070ffff#64 ++ 0xf0001f87d4caffa4#64: BitVec 256),
(0xffffffffff90deff#64 ++ 0xf0dbc86e945cef87#64 ++ 0xffffffffffb146f1#64 ++ 0x7059ca6a045cab87#64: BitVec 256),
(0xffffffffffa0defe#64 ++ 0xf25bd5d7f48feccb#64 ++ 0xffffffffff82987e#64 ++ 0x005b85ddf00fe44b#64: BitVec 256),
(0xffffffffffbc14d4#64 ++ 0x2fb49cee237a52cf#64 ++ 0xffffffffffb41f80#64 ++ 0x0f9c1c2e235250c7#64: BitVec 256),
(0xffffffffffcc0068#64 ++ 0x4fa5096f8ba38f4f#64 ++ 0xffffffffffc8e000#64 ++ 0x0fe0084f89a30f0b#64: BitVec 256),
(0xffffffffffff2101#64 ++ 0x0fa43ff96bf313fd#64 ++ 0x00000000007f0000#64 ++ 0x000011f06ab113dc#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xffffffffffffffff#64 ++ 0xfffffffffff8ffff#64 ++ 0xffe01fcfddebffaf#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject90 : optimized 7 (8-front90.length) front90 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live90 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 7 front90.toFinset := by
  intro h
  have yes := optimized_complete hg 7 front90 (8-front90.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject90] at yes
  contradiction

def front91 : List W := [
(0x000000000053eb33#64 ++ 0x994a627e5c763d70#64 ++ 0x00000000000fff01#64 ++ 0x8c5a626e1c760c70#64: BitVec 256),
(0x000000000073ffff#64 ++ 0xf05bf797fcdfffb6#64 ++ 0x000000000070ffff#64 ++ 0xf0001f87d4caffa4#64: BitVec 256),
(0xffffffffff90deff#64 ++ 0xf0dbc86e945cef87#64 ++ 0xffffffffffb146f1#64 ++ 0x7059ca6a045cab87#64: BitVec 256),
(0xffffffffffa0defe#64 ++ 0xf25bd5d7f48feccb#64 ++ 0xffffffffff82987e#64 ++ 0x005b85ddf00fe44b#64: BitVec 256),
(0xffffffffffbc14d4#64 ++ 0x2fb49cee237a52cf#64 ++ 0xffffffffffb41f80#64 ++ 0x0f9c1c2e235250c7#64: BitVec 256),
(0xffffffffffcc0068#64 ++ 0x4fa5096f8ba38f4f#64 ++ 0xffffffffffc8e000#64 ++ 0x0fe0084f89a30f0b#64: BitVec 256),
(0xffffffffffff2101#64 ++ 0x0fa43ff96bf313fd#64 ++ 0x00000000007f0000#64 ++ 0x000011f06ab113dc#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xffffffffffffffff#64 ++ 0xffffffffffff46f1#64 ++ 0x7059dbfa6efdbbdf#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject91 : optimized 7 (8-front91.length) front91 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live91 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 7 front91.toFinset := by
  intro h
  have yes := optimized_complete hg 7 front91 (8-front91.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject91] at yes
  contradiction

def front92 : List W := [
(0x000000000053eb33#64 ++ 0x994a627e5c763d70#64 ++ 0x00000000000fff01#64 ++ 0x8c5a626e1c760c70#64: BitVec 256),
(0x000000000073ffff#64 ++ 0xf05bf797fcdfffb6#64 ++ 0x000000000070ffff#64 ++ 0xf0001f87d4caffa4#64: BitVec 256),
(0xffffffffff90deff#64 ++ 0xf0dbc86e945cef87#64 ++ 0xffffffffffb146f1#64 ++ 0x7059ca6a045cab87#64: BitVec 256),
(0xffffffffffa0defe#64 ++ 0xf25bd5d7f48feccb#64 ++ 0xffffffffff82987e#64 ++ 0x005b85ddf00fe44b#64: BitVec 256),
(0xffffffffffbc14d4#64 ++ 0x2fb49cee237a52cf#64 ++ 0xffffffffffb41f80#64 ++ 0x0f9c1c2e235250c7#64: BitVec 256),
(0xffffffffffcc0068#64 ++ 0x4fa5096f8ba38f4f#64 ++ 0xffffffffffc8e000#64 ++ 0x0fe0084f89a30f0b#64: BitVec 256),
(0xffffffffffff2101#64 ++ 0x0fa43ff96bf313fd#64 ++ 0x00000000007f0000#64 ++ 0x000011f06ab113dc#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xffffffffffffffff#64 ++ 0xffffffffffff987e#64 ++ 0x005b95fdfabff7df#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject92 : optimized 7 (8-front92.length) front92 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live92 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 7 front92.toFinset := by
  intro h
  have yes := optimized_complete hg 7 front92 (8-front92.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject92] at yes
  contradiction

def front93 : List W := [
(0x000000000053eb33#64 ++ 0x994a627e5c763d70#64 ++ 0x00000000000fff01#64 ++ 0x8c5a626e1c760c70#64: BitVec 256),
(0x000000000073ffff#64 ++ 0xf05bf797fcdfffb6#64 ++ 0x000000000070ffff#64 ++ 0xf0001f87d4caffa4#64: BitVec 256),
(0xffffffffffa0defe#64 ++ 0xf25bd5d7f48feccb#64 ++ 0xffffffffff82987e#64 ++ 0x005b85ddf00fe44b#64: BitVec 256),
(0xffffffffffbc14d4#64 ++ 0x2fb49cee237a52cf#64 ++ 0xffffffffffb41f80#64 ++ 0x0f9c1c2e235250c7#64: BitVec 256),
(0xffffffffffcc0068#64 ++ 0x4fa5096f8ba38f4f#64 ++ 0xffffffffffc8e000#64 ++ 0x0fe0084f89a30f0b#64: BitVec 256),
(0xffffffffffff2101#64 ++ 0x0fa43ff96bf313fd#64 ++ 0x00000000007f0000#64 ++ 0x000011f06ab113dc#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xffffffffffffffff#64 ++ 0xffffffffffff46f1#64 ++ 0x7059dbfa6efdbbdf#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject93 : optimized 7 (8-front93.length) front93 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live93 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 7 front93.toFinset := by
  intro h
  have yes := optimized_complete hg 7 front93 (8-front93.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject93] at yes
  contradiction

def cache : List (List W) := [front0, front1, front2, front3, front4, front5, front6, front7, front8, front9, front10, front11, front12, front13, front14, front15, front16, front17, front18, front19, front20, front21, front22, front23, front24, front25, front26, front27, front28, front29, front30, front31, front32, front33, front34, front35, front36, front37, front38, front39, front40, front41, front42, front43, front44, front45, front46, front47, front48, front49, front50, front51, front52, front53, front54, front55, front56, front57, front58, front59, front60, front61, front62, front63, front64, front65, front66, front67, front68, front69, front70, front71, front72, front73, front74, front75, front76, front77, front78, front79, front80, front81, front82, front83, front84, front85, front86, front87, front88, front89, front90, front91, front92, front93]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cache_sound {g : W} (hg : g = goal ∨ g = ~~~goal)
    (ws : List W) (hm : ws ∈ cache) : ¬ live basicOps g 7 ws.toFinset := by
  simp only [cache,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact no_live0 hg
  · exact no_live1 hg
  · exact no_live2 hg
  · exact no_live3 hg
  · exact no_live4 hg
  · exact no_live5 hg
  · exact no_live6 hg
  · exact no_live7 hg
  · exact no_live8 hg
  · exact no_live9 hg
  · exact no_live10 hg
  · exact no_live11 hg
  · exact no_live12 hg
  · exact no_live13 hg
  · exact no_live14 hg
  · exact no_live15 hg
  · exact no_live16 hg
  · exact no_live17 hg
  · exact no_live18 hg
  · exact no_live19 hg
  · exact no_live20 hg
  · exact no_live21 hg
  · exact no_live22 hg
  · exact no_live23 hg
  · exact no_live24 hg
  · exact no_live25 hg
  · exact no_live26 hg
  · exact no_live27 hg
  · exact no_live28 hg
  · exact no_live29 hg
  · exact no_live30 hg
  · exact no_live31 hg
  · exact no_live32 hg
  · exact no_live33 hg
  · exact no_live34 hg
  · exact no_live35 hg
  · exact no_live36 hg
  · exact no_live37 hg
  · exact no_live38 hg
  · exact no_live39 hg
  · exact no_live40 hg
  · exact no_live41 hg
  · exact no_live42 hg
  · exact no_live43 hg
  · exact no_live44 hg
  · exact no_live45 hg
  · exact no_live46 hg
  · exact no_live47 hg
  · exact no_live48 hg
  · exact no_live49 hg
  · exact no_live50 hg
  · exact no_live51 hg
  · exact no_live52 hg
  · exact no_live53 hg
  · exact no_live54 hg
  · exact no_live55 hg
  · exact no_live56 hg
  · exact no_live57 hg
  · exact no_live58 hg
  · exact no_live59 hg
  · exact no_live60 hg
  · exact no_live61 hg
  · exact no_live62 hg
  · exact no_live63 hg
  · exact no_live64 hg
  · exact no_live65 hg
  · exact no_live66 hg
  · exact no_live67 hg
  · exact no_live68 hg
  · exact no_live69 hg
  · exact no_live70 hg
  · exact no_live71 hg
  · exact no_live72 hg
  · exact no_live73 hg
  · exact no_live74 hg
  · exact no_live75 hg
  · exact no_live76 hg
  · exact no_live77 hg
  · exact no_live78 hg
  · exact no_live79 hg
  · exact no_live80 hg
  · exact no_live81 hg
  · exact no_live82 hg
  · exact no_live83 hg
  · exact no_live84 hg
  · exact no_live85 hg
  · exact no_live86 hg
  · exact no_live87 hg
  · exact no_live88 hg
  · exact no_live89 hg
  · exact no_live90 hg
  · exact no_live91 hg
  · exact no_live92 hg
  · exact no_live93 hg

def next (_ : Nat) (ws : List W) : Bool :=
  if ws.Nodup then !(cache.any (fun front => decide (ws.toFinset = front.toFinset))) else false

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem next_complete {g : W} (hg : g = goal ∨ g = ~~~goal) (ws : List W)
    (e : Nat) (hn : ws.Nodup) (h : live basicOps g 7 ws.toFinset) : next e ws = true := by
  by_contra fail
  have bad : cache.any (fun front => decide (ws.toFinset = front.toFinset)) = true := by
    simpa [next, hn] using fail
  obtain ⟨front, hf, heq⟩ := List.any_eq_true.mp bad
  have eq : ws.toFinset = front.toFinset := of_decide_eq_true heq
  rw [eq] at h
  exact cache_sound hg front hf h

def certificateSearch (inputs : List W) : Bool := inputs.sublists.any fun ws =>
  decide (ws.length ≤ 9) && (cuts ws == -1) && probe next (9-ws.length) ws

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem certificate_complete {g : W} (hg : g = goal ∨ g = ~~~goal)
    (inputs : List W) (hn : inputs.Nodup) (h : build basicOps g 8 inputs.toFinset) :
    certificateSearch inputs = true := by
  classical
  obtain ⟨s, hs, hl⟩ := compress h
  let ws := inputs.filter (· ∈ s)
  have eq : ws.toFinset = s := by
    ext w
    simp only [ws, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
    exact fun hw => List.mem_toFinset.mp (hs hw)
  have hnd : ws.Nodup := hn.filter _
  have hl' : live basicOps g 8 ws.toFinset := eq.symm ▸ hl
  have sz := live_card hl'
  rw [List.toFinset_card_of_nodup hnd] at sz
  have hp : probe next (9-ws.length) ws = true :=
    probe_complete hg ws next hnd (by omega) hl' (fun w e hn _ h => next_complete hg w e hn h)
  exact List.any_eq_true.mpr ⟨ws, List.mem_sublists.mpr (List.filter_sublist ..), by
    simp [sz, cuts_full hg hl', hp]⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject : certificateSearch samples = false := by
  decide +kernel

namespace Concrete
def bit (k : Fin 256) (z : W) : Bool := z[k.val]
def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

end Concrete

def f (x : Fin 7 → Bool) : Bool :=
  (18445896131184427008 * 2 ^ 64 + 11574427513958432768 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x)

def adaptedInputs : List W := samples

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem adapted_sample : ∀ k : Fin 256,
    f (fun i => (adaptedInputs.getD i.val 0)[k.val]) = goal[k.val] := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem adapted_init : ∀ u ∈ adaptedInputs, holds samples.toFinset u := by
  intro u hu
  exact .inr (.inr ⟨u, List.mem_toFinset.mpr hu, .inl rfl⟩)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem binary_lower (gs : List Gate) (o : Nat) (hg : ∀ g ∈ gs, legal g)
    (he : ∀ x : Fin 7 → Bool, Circuit.eval ⟨gs,o⟩ (List.ofFn x) = f x) :
    8 < binaryCost gs := by
  by_contra! low
  have evaluate (k : Fin 256) :
      (gs.foldl Concrete.step (adaptedInputs.map (Concrete.bit k))).getD o false = Concrete.bit k goal := by
    let x (i : Fin 7) : Bool := Concrete.bit k (adaptedInputs.getD i.val 0)
    have same : List.ofFn x = adaptedInputs.map (Concrete.bit k) := by
      apply List.ext_getElem
      · rfl
      · intro i hi hj
        have hlt : i < adaptedInputs.length := hj
        simp only [List.getElem_ofFn, List.getElem_map, x, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hlt, Option.getD_some]
    change Circuit.eval ⟨gs,o⟩ (adaptedInputs.map (Concrete.bit k)) = Concrete.bit k goal
    rw [←same, he]
    exact adapted_sample k
  obtain ⟨t, ht, run⟩ := compile_pos gs o hg adaptedInputs samples.toFinset adapted_init evaluate
  have lift {a b : Nat} (h : a ≤ b) (hr : build basicOps t a samples.toFinset) :
      build basicOps t b samples.toFinset := by
    induction h with
    | refl => exact hr
    | step _ ih => exact Or.inl ih
  exact Bool.noConfusion (reject.symm.trans (certificate_complete ht samples (by decide +kernel) (lift low run)))

end PEqualNP.Outside.V_meta_107447__k10_aux.Free

namespace PEqualNP.Outside.V_meta_107447__k10_aux.Positive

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

abbrev W := BitVec 256

def ops (x y : W) : List W := [x &&& y, x ||| y]
def sep (x : W) : BitVec 128 := ((x >>> 128) ^^^ x).setWidth 128
def cuts (ws : List W) : BitVec 128 := ws.foldr (fun w v => sep w ||| v) 0
def goal : W := (-1 : BitVec 128) ++ (0 : BitVec 128)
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

def differs (i : Fin 128) (w : W) : Prop :=
  w.getLsbD (128+i.val) ≠ w.getLsbD i.val

theorem ops_differs (i : Fin 128) (a b : W) (z : W) (hz : z ∈ basicOps a b)
    (hd : differs i z) : differs i a ∨ differs i b := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  by_contra! fail
  obtain ⟨ha,hb⟩ := fail
  apply hd
  unfold differs at ha hb
  simp only [not_not] at ha hb
  have hi : 128+i.val < 256 := by omega
  have hi' : i.val < 256 := by omega
  rcases hz with rfl | rfl <;>
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, hi, hi', decide_true,
      Bool.true_and, ha, hb]

theorem cuts_spec (ws : List W) (i : Fin 128) :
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
  change (cuts ws)[j] = (BitVec.allOnes 128)[j]
  rw [BitVec.getElem_allOnes]
  simpa only [BitVec.getLsbD_eq_getElem hj] using hbit

theorem ops_swap (a b : W) : basicOps a b = basicOps b a := by
  ext z
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
  rw [BitVec.and_comm a b, BitVec.or_comm a b]
  try tauto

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
  | 0, _, ws => if ws.Nodup then (ws == [goal] || ws == [~~~goal]) else false
  | k + 1, extra, ws => if ws.Nodup then
      (ws == [goal] || ws == [~~~goal]) ||
      (pairs ws).any (fun (a,b,r) => dispatch extra (optimized k) a b r)
    else false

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
  | zero => rcases hg with rfl | rfl <;> simp [optimized, hn, singleton_list hn h]
  | succ k ih =>
    rcases first_live h with done | ⟨a, ha, b, hb, hab, z, hz, hout, needed, hs, tail⟩
    · rcases hg with rfl | rfl <;> simp [optimized, hn, singleton_list hn done]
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
      simp only [optimized, if_pos hn, Bool.or_eq_true, List.any_eq_true]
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
  z = 0 ∨ z = ~~~0 ∨ z ∈ av

theorem holds_insert {av : Finset W} {z a : W} (h : holds av z) : holds (insert a av) z := by
  rcases h with h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (Finset.mem_insert_of_mem h))

def reachable (av : Finset W) (z : W) : Prop :=
  holds av z ∨ ∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ w ∈ basicOps a b, holds (insert w av) z

theorem and_reach {av : Finset W} {x y : W} (hx : holds av x) (hy : holds av y) :
    reachable av (x &&& y) := by
  have oldx := hx
  rcases hx with rfl | rfl | ha
  · rw [show (0 : W) &&& y = 0 from BitVec.zero_and]; exact .inl (.inl rfl)
  · change reachable av (BitVec.allOnes 256 &&& y)
    rw [BitVec.allOnes_and]; exact .inl hy
  rcases hy with rfl | rfl | hb
  · rw [show x &&& (0 : W) = 0 from BitVec.and_zero]; exact .inl (.inl rfl)
  · change reachable av (x &&& BitVec.allOnes 256)
    rw [BitVec.and_allOnes]; exact .inl oldx
  by_cases eq : x = y
  · subst y; rw [BitVec.and_self]; exact .inl (.inr (.inr ha))
  · exact .inr ⟨x,ha,y,hb,eq,x &&& y,by simp [basicOps,ops],.inr (.inr (Finset.mem_insert_self ..))⟩

theorem or_reach {av : Finset W} {x y : W} (hx : holds av x) (hy : holds av y) :
    reachable av (x ||| y) := by
  have oldx := hx
  rcases hx with rfl | rfl | ha
  · rw [show (0 : W) ||| y = y from BitVec.zero_or]; exact .inl hy
  · change reachable av (BitVec.allOnes 256 ||| y)
    rw [BitVec.allOnes_or]; exact .inl (.inr (.inl rfl))
  rcases hy with rfl | rfl | hb
  · rw [show x ||| (0 : W) = x from BitVec.or_zero]; exact .inl oldx
  · change reachable av (x ||| BitVec.allOnes 256)
    rw [BitVec.or_allOnes]; exact .inl (.inr (.inl rfl))
  by_cases eq : x = y
  · subst y; rw [BitVec.or_self]; exact .inl (.inr (.inr ha))
  · exact .inr ⟨x,ha,y,hb,eq,x ||| y,by simp [basicOps,ops],.inr (.inr (Finset.mem_insert_self ..))⟩

private def bit (k : Fin 256) (z : W) : Bool := z[k.val]
private def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private theorem read_bit (w : List W) (i : ℕ) (k : Fin 256) :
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
theorem action_spec (w : List W) (g : Gate) (hg : legal g) (k : Fin 256) :
    step (w.map (bit k)) g = (w ++ [action w g]).map (bit k) := by
  obtain ⟨op,args⟩ := g
  obtain ⟨hop,cap⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change args.length ≤ 2 at cap
  rcases args with _|⟨i,_|⟨j,_|⟨u,tail⟩⟩⟩ <;> simp at cap
  all_goals have bit0 : (0 : W)[k.val] = false := by change (0#256)[k.val] = false; simp
  all_goals rcases hop with rfl|rfl|rfl <;>
    simp only [step, List.map_cons,List.map_nil,read_bit,List.map_append] <;>
    simp only [action, GateOp.eval, List.foldr_cons,List.foldr_nil,List.head?_cons,List.head?_nil,
      List.headD_cons,List.headD_nil,Option.map_some,Option.map_none,Option.getD_some,Option.getD_none,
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
    (g : Gate) (hg : legal g) (hn : g.op ≠ .not) : reachable av (action w g) := by
  obtain ⟨op,args⟩ := g
  obtain ⟨hop,cap⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change op ≠ .not at hn
  have kinds : op = .and ∨ op = .or := by
    rcases hop with h | h | h
    exact Or.inl h
    exact Or.inr h
    exact False.elim (hn h)
  change args.length ≤ 2 at cap
  rcases args with _|⟨i,_|⟨j,_|⟨u,tail⟩⟩⟩ <;> simp at cap
  all_goals rcases kinds with rfl|rfl <;> simp only [action,List.map_nil,List.map_cons,List.foldr_nil,List.foldr_cons,
    show ∀ x : W, x ||| (0 : W) = x from fun x => BitVec.or_zero,
    show ∀ x : W, x &&& ~~~0 = x from fun x => BitVec.and_allOnes]
  all_goals first
    | exact .inl (.inl rfl)
    | exact .inl (.inr (.inl rfl))
    | exact .inl (available_read hw _)
    | exact and_reach (available_read hw _) (available_read hw _)
    | exact or_reach (available_read hw _) (available_read hw _)

set_option maxRecDepth 4000 in
theorem compile_pos (gs : List Gate) (out : ℕ) (hg : ∀ g ∈ gs, legal g)
    (hn : ∀ g ∈ gs, g.op ≠ .not)
    (w : List W) (av : Finset W) (hw : ∀ u ∈ w, holds av u)
    (he : ∀ k, (gs.foldl step (w.map (bit k))).getD out false = bit k goal) :
    build basicOps goal gs.length av := by
  induction gs generalizing w av with
  | nil =>
    have hv : w.getD out 0 = goal := by
      apply BitVec.eq_of_getElem_eq
      intro i hi
      simpa only [List.foldl_nil, read_bit, bit] using he ⟨i,hi⟩
    have h := hv ▸ available_read hw out
    rcases h with zero|ones|mem
    · exact False.elim ((by decide : goal ≠ 0) zero)
    · exact False.elim ((by decide : goal ≠ ~~~0) ones)
    · exact mem
  | cons g gs ih =>
    let z := action w g
    have stepOK := action_spec w g (hg g (by simp))
    have nextEval : ∀ k, (gs.foldl step ((w ++ [z]).map (bit k))).getD out false = bit k goal := by
      intro k; simpa only [List.foldl_cons, stepOK] using he k
    have tail := ih (fun t ht => hg t (by simp [ht])) (fun t ht => hn t (by simp [ht])) (w ++ [z])
    have cont (A : Finset W) (hold : ∀ u ∈ w, holds A u) (new : holds A z) :=
      tail A (by
        intro u hu
        rcases List.mem_append.mp hu with hu|hu
        · exact hold u hu
        · exact (List.mem_singleton.mp hu) ▸ new) nextEval
    have stepClass := gate_reach w av hw g (hg g (by simp)) (hn g (by simp))
    change build basicOps goal (gs.length+1) av
    rcases stepClass with existing|⟨a,ha,b,hb,ne,new,op,rep⟩
    · exact Or.inl (cont av hw existing)
    · exact Or.inr ⟨a,ha,b,hb,ne,new,op,cont (insert new av) (fun u hu => holds_insert (hw u hu)) rep⟩
end PEqualNP.Outside.V_meta_107447__k10_aux.Positive

namespace PEqualNP.Outside.V_meta_107447__k10_aux.Lower
open PEqualNP.Outside.V_meta_107447__k10_aux.Positive
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def samples : List W := [
(0xfffffffb83a3041b#64 ++ 0x56b26393d7a9ed89#64 ++ 0xffffffff95afc61b#64 ++ 0xc6b282b3d799cd81#64: BitVec 256),
(0x00000001c35377c2#64 ++ 0xc1a5521ebc1d7b98#64 ++ 0x000000000b713fc8#64 ++ 0xd0a156c6bc193b88#64: BitVec 256),
(0x00000006a3fb9c39#64 ++ 0x3b1ae3c297b3fc6a#64 ++ 0x00000000a25f1829#64 ++ 0x3bd1f3caa1b3f42a#64: BitVec 256),
(0xfffffffb1c2ce87c#64 ++ 0xe4531fa3d15b155f#64 ++ 0xfffffffb0c6eec3e#64 ++ 0xc47233a3915a115b#64: BitVec 256),
(0xfffffffc3c8c206d#64 ++ 0x5ec9aef7d2f59b2d#64 ++ 0xfffffffc318e00ed#64 ++ 0x588deef753359a0d#64: BitVec 256),
(0x00000007e3f3df9b#64 ++ 0xffbef17e7faeeefa#64 ++ 0x00000007c1f0cf32#64 ++ 0x7f2e693d76a66cf8#64: BitVec 256),
(0xfffffffffc5cfbe7#64 ++ 0xeded9efdea5f13f7#64 ++ 0x00000007fe00f0c3#64 ++ 0xa7cf9c58ca4d0376#64: BitVec 256)]

def probe (next : Nat → List W → Bool) (extra : Nat) (ws : List W) : Bool :=
  (ws == [goal] || ws == [~~~goal]) ||
    (pairs ws).any (fun (a,b,r) => dispatch extra next a b r)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem probe_complete {g : W} (hg : g = goal ∨ g = ~~~goal)
    {k extra : Nat} (ws : List W) (next : Nat → List W → Bool) (hn : ws.Nodup)
    (room : extra + ws.length = k + 2) (h : live basicOps g (k+1) ws.toFinset)
    (hnext : ∀ (w : List W) (e : Nat), w.Nodup → e+w.length=k+1 →
      live basicOps g k w.toFinset → next e w = true) : probe next extra ws = true := by
  rcases first_live h with done | ⟨a, ha, b, hb, hab, z, hz, hout, needed, hs, tail⟩
  · rcases hg with rfl | rfl <;> simp [probe, singleton_list hn done]
  · obtain ⟨r, hm, hp⟩ := pick_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab
    have go {a b : W} (perm : ws.Perm (a :: b :: r))
        (hset : ws.toFinset = insert a (insert b needed)) (hop : z ∈ basicOps a b) :
        dispatch extra next a b r = true := by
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
      apply dispatch_complete (k := k) (extra := extra) next hop hk (by omega) (by omega) (cuts_full hg hl)
      apply hnext _ _ hnd _ hl
      simp; omega
    simp only [probe, Bool.or_eq_true, List.any_eq_true]
    right
    rcases hm with direct | swap
    · exact ⟨(a, b, r), direct, go hp hs hz⟩
    · exact ⟨(b, a, r), swap, go (hp.trans (.swap _ _ _)) (by rw [hs, Finset.insert_comm]) (ops_swap a b ▸ hz)⟩

def validChild (ws : List W) : Bool :=
  decide (ws.Nodup ∧ ws.length ≤ 8) && !(optimized 7 (8-ws.length) ws)

def splitKey (ws : List W) : Nat := (ws.foldr (fun w h => w.toNat % 127 + h) 0) % 127

def splitNext (cache : List (List W)) (_ : Nat) (ws : List W) : Bool :=
  if ws.Nodup then !(cache.any (fun front =>
    (splitKey ws == splitKey front) && decide (ws.toFinset = front.toFinset))) else false

theorem splitNext_complete (cache : List (List W)) (hc : cache.all validChild = true)
    {g : W} (hg : g = goal ∨ g = ~~~goal) (ws : List W)
    (e : Nat) (hn : ws.Nodup) (h : live basicOps g 7 ws.toFinset) :
    splitNext cache e ws = true := by
  by_contra fail
  have bad : cache.any (fun front =>
      (splitKey ws == splitKey front) && decide (ws.toFinset = front.toFinset)) = true := by
    simpa [splitNext,hn] using fail
  obtain ⟨front,hf,heq⟩ := List.any_eq_true.mp bad
  simp only [Bool.and_eq_true] at heq
  have eq : ws.toFinset = front.toFinset := of_decide_eq_true heq.2
  have cert := List.all_eq_true.mp hc front hf
  change (decide (front.Nodup ∧ front.length ≤ 8) && !(optimized 7 (8-front.length) front)) = true at cert
  simp only [Bool.and_eq_true,decide_eq_true_eq] at cert
  rw [eq] at h
  have yes := optimized_complete hg 7 front (8-front.length) cert.1.1 (by omega) h
  rw [yes] at cert
  exact Bool.noConfusion cert.2

def splitWord0 : W := (0x0000000000000000#64 ++ 0x4080001610040a08#64 ++ 0x0000000001000000#64 ++ 0x5000400410000808#64: W)
def splitWord1 : W := (0x0000000000002040#64 ++ 0x4081021690151b08#64 ++ 0x00000000010000c8#64 ++ 0x508146c610111a08#64: W)
def splitWord2 : W := (0x0000000000800009#64 ++ 0x1200228292a18808#64 ++ 0x00000000000e0009#64 ++ 0x0080828201118000#64: W)
def splitWord3 : W := (0x0000000000800009#64 ++ 0x5680201252a08808#64 ++ 0x0000000401800000#64 ++ 0x4000003152000800#64: W)
def splitWord4 : W := (0x0000000083030400#64 ++ 0x0000420294016808#64 ++ 0x0000000000010008#64 ++ 0x0080028280110000#64: W)
def splitWord5 : W := (0x0000000083531400#64 ++ 0x0100400214006808#64 ++ 0x0000000000500800#64 ++ 0x1000400020002008#64: W)
def splitWord6 : W := (0x0000000083531400#64 ++ 0x0100420294117808#64 ++ 0x0000000002511808#64 ++ 0x108152c2a0113008#64: W)
def splitWord7 : W := (0x0000000100004000#64 ++ 0xc000100210080018#64 ++ 0x0000000000600c00#64 ++ 0x4020000010000008#64: W)
def splitWord8 : W := (0x0000000100006040#64 ++ 0xc001120290191118#64 ++ 0x0000000008602c08#64 ++ 0xc020128290181108#64: W)
def splitWord9 : W := (0x0000000183030402#64 ++ 0x40a0401214086888#64 ++ 0x0000000001200600#64 ++ 0x4020000014000880#64: W)
def splitWord10 : W := (0x0000000183030402#64 ++ 0x40a0421294096988#64 ++ 0x0000000001210608#64 ++ 0xc0a0028294190980#64: W)
def splitWord11 : W := (0x00000001c0505382#64 ++ 0xc1a4101c280c0290#64 ++ 0x0000000000000000#64 ++ 0x0000000000000000#64: W)
def splitWord12 : W := (0x00000001c05073c2#64 ++ 0xc1a5121ca81d1390#64 ++ 0x000000000a0030c0#64 ++ 0x8081144088090300#64: W)
def splitWord13 : W := (0x00000001c3535782#64 ++ 0xc1a4501e3c0c6a98#64 ++ 0x0000000001700f00#64 ++ 0x5020400434002888#64: W)
def splitWord14 : W := (0x00000001c35377c2#64 ++ 0xc1a5521ebc1d7b98#64 ++ 0x000000000b2136c8#64 ++ 0xc0a116c29c190b80#64: W)
def splitWord15 : W := (0x00000001c35377c2#64 ++ 0xc1a5521ebc1d7b98#64 ++ 0x000000000b713fc8#64 ++ 0xd0a156c6bc193b88#64: W)
def splitWord16 : W := (0x0000000200200018#64 ++ 0x0012038291010408#64 ++ 0x00000000000e0008#64 ++ 0x0010028281100000#64: W)
def splitWord17 : W := (0x0000000200208818#64 ++ 0x201201021102044a#64 ++ 0x0000000000400820#64 ++ 0x0000210000020008#64: W)
def splitWord18 : W := (0x0000000200288838#64 ++ 0x201203829113144a#64 ++ 0x00000000004e0828#64 ++ 0x005033828112100a#64: W)
def splitWord19 : W := (0x0000000280000001#64 ++ 0x0000028082010000#64 ++ 0x0000000080000001#64 ++ 0x0280800080010000#64: W)
def splitWord20 : W := (0x0000000283a30419#64 ++ 0x1212610217a0ec08#64 ++ 0x0000000080000000#64 ++ 0x0200000000804400#64: W)
def splitWord21 : W := (0x0000000283a30419#64 ++ 0x1212638297a1ec08#64 ++ 0x00000000800f0009#64 ++ 0x029082828191c400#64: W)
def splitWord22 : W := (0x0000000300200018#64 ++ 0x4412010251080408#64 ++ 0x000000030020c412#64 ++ 0x4422002110000000#64: W)
def splitWord23 : W := (0x000000030020c818#64 ++ 0xe4121122510a045a#64 ++ 0x000000030060cc32#64 ++ 0x4422212110020058#64: W)
def splitWord24 : W := (0x0000000380000003#64 ++ 0x44a0001042080080#64 ++ 0x000000078000c002#64 ++ 0x0602001042000000#64: W)
def splitWord25 : W := (0x0000000383a3041b#64 ++ 0x56b2611257a8ec88#64 ++ 0x0000000781a0c612#64 ++ 0x4622003156804c80#64: W)
def splitWord26 : W := (0x00000003c3f377db#64 ++ 0xd3b7739ebfbdff98#64 ++ 0x000000008b7f3fc9#64 ++ 0xd2b1d6c6bd99ff88#64: W)
def splitWord27 : W := (0x00000003c3f377db#64 ++ 0xd7b7731effbdff98#64 ++ 0x000000078bf1ffda#64 ++ 0xd6a356f7fe997f88#64: W)
def splitWord28 : W := (0x0000000420800009#64 ++ 0x1a08a04212a08828#64 ++ 0x0000000000000020#64 ++ 0x1800600000200008#64: W)
def splitWord29 : W := (0x0000000420800009#64 ++ 0x5e88a07652a48a28#64 ++ 0x0000000401800020#64 ++ 0x580c683552240808#64: W)
def splitWord30 : W := (0x0000000420880029#64 ++ 0x1a08a2c292b19828#64 ++ 0x00000000200e0029#64 ++ 0x1881e2c201319008#64: W)
def splitWord31 : W := (0x00000006a0509801#64 ++ 0x2908804002020062#64 ++ 0x0000000080000000#64 ++ 0x2300000800000020#64: W)
def splitWord32 : W := (0x00000006a0589821#64 ++ 0x290882c082131062#64 ++ 0x00000000a2001001#64 ++ 0x23c1904880010022#64: W)
def splitWord33 : W := (0x00000006a3f39c19#64 ++ 0x3b1ae14217a2ec6a#64 ++ 0x0000000080500820#64 ++ 0x3b00610820a26428#64: W)
def splitWord34 : W := (0x00000006a3fb9c39#64 ++ 0x3b1ae3c297b3fc6a#64 ++ 0x00000000a20f1009#64 ++ 0x23d192ca8191c422#64: W)
def splitWord35 : W := (0x00000006a3fb9c39#64 ++ 0x3b1ae3c297b3fc6a#64 ++ 0x00000000a25f1829#64 ++ 0x3bd1f3caa1b3f42a#64: W)
def splitWord36 : W := (0x00000007a3fb9c3b#64 ++ 0x7fbae3d2d7bbfcea#64 ++ 0x00000007a3ffde3b#64 ++ 0x7ff3f3fbf7b3fcaa#64: W)
def splitWord37 : W := (0x00000007e050db83#64 ++ 0xedac907c6a0e02f2#64 ++ 0x00000007c000c002#64 ++ 0x270e081842040070#64: W)
def splitWord38 : W := (0x00000007e3f3df9b#64 ++ 0xffbef17e7faeeefa#64 ++ 0x00000007c1a0c612#64 ++ 0x672e083956844cf0#64: W)
def splitWord39 : W := (0x00000007e3f3df9b#64 ++ 0xffbef17e7faeeefa#64 ++ 0x00000007c1f0cf32#64 ++ 0x7f2e693d76a66cf8#64: W)
def splitWord40 : W := (0x00000007e3f3df9b#64 ++ 0xffbef3feffafeefa#64 ++ 0x00000007c1ffcf3b#64 ++ 0x7fbeebbff7b7ecf8#64: W)
def splitWord41 : W := (0x00000007e3f3ffdb#64 ++ 0xfbbff35ebfbffffa#64 ++ 0x000000008b713fe8#64 ++ 0xfba177cebcbb7fa8#64: W)
def splitWord42 : W := (0x00000007e3f3ffdb#64 ++ 0xffbff37effbffffa#64 ++ 0x00000007cbf1fffa#64 ++ 0xffaf7ffffebf7ff8#64: W)
def splitWord43 : W := (0x00000007e3fbdfbb#64 ++ 0xfbbef3debfbffefa#64 ++ 0x00000000a37f1f29#64 ++ 0x7bf1f3ceb5b3fcaa#64: W)
def splitWord44 : W := (0x00000007e3fbdfbb#64 ++ 0xffbef3feffbffefa#64 ++ 0x00000007e3ffdf3b#64 ++ 0x7ffffbfff7b7fcfa#64: W)
def splitWord45 : W := (0x00000007e3fbfffb#64 ++ 0xfbbff3debfbffffa#64 ++ 0x00000000ab7f3fe9#64 ++ 0xfbf1f7cebdbbffaa#64: W)
def splitWord46 : W := (0xfffffff800800009#64 ++ 0x56802293d2a18909#64 ++ 0xfffffffc118e0009#64 ++ 0x408082b353118801#64: W)
def splitWord47 : W := (0xfffffff81c0c206c#64 ++ 0x44410ea3d051110d#64 ++ 0xfffffff8000e002c#64 ++ 0x400022a311101009#64: W)
def splitWord48 : W := (0xfffffffb00200018#64 ++ 0x44120383d1090509#64 ++ 0xfffffffb042ec41a#64 ++ 0xc43202a391180101#64: W)
def splitWord49 : W := (0xfffffffb1c0ce864#64 ++ 0xe4411ea1c05b1157#64 ++ 0x000000030c00e002#64 ++ 0x8442100080480152#64: W)
def splitWord50 : W := (0xfffffffb1c2ce87c#64 ++ 0xe4531fa3d15b155f#64 ++ 0xfffffffb0c2ee41a#64 ++ 0xc47212a391580153#64: W)
def splitWord51 : W := (0xfffffffb1c2ce87c#64 ++ 0xe4531fa3d15b155f#64 ++ 0xfffffffb0c6eec3e#64 ++ 0xc47233a3915a115b#64: W)
def splitWord52 : W := (0xfffffffb80000003#64 ++ 0x44a00291c2090181#64 ++ 0x000000079400c003#64 ++ 0x86828010c2090100#64: W)
def splitWord53 : W := (0xfffffffb83a3041b#64 ++ 0x56b26393d7a9ed89#64 ++ 0xffffffff95afc61b#64 ++ 0xc6b282b3d799cd81#64: W)
def splitWord54 : W := (0xfffffffb9fafec7d#64 ++ 0xf6537fa3d7fbfd5f#64 ++ 0xfffffffb8c6fec3f#64 ++ 0xc6f2b3a391dbd55b#64: W)
def splitWord55 : W := (0xfffffffb9fafec7f#64 ++ 0xf6f37fb3d7fbfddf#64 ++ 0xffffffff8deeee3e#64 ++ 0xc67233b3d7da5ddb#64: W)
def splitWord56 : W := (0xfffffffb9fafec7f#64 ++ 0xf6f37fb3d7fbfddf#64 ++ 0xffffffff9defee3f#64 ++ 0xc6f2b3b3d7dbdddb#64: W)
def splitWord57 : W := (0xfffffffbc3f3579b#64 ++ 0xd7b6739fffadef99#64 ++ 0xffffffff95ffcf1b#64 ++ 0xd6b2c2b7f799ed89#64: W)
def splitWord58 : W := (0xfffffffbc3f377db#64 ++ 0xd7b7739fffbdff99#64 ++ 0xffffffff9fffffdb#64 ++ 0xd6b3d6f7ff99ff89#64: W)
def splitWord59 : W := (0xfffffffbdf7ffffe#64 ++ 0xe5f75fbffd5f7fdf#64 ++ 0xfffffffb0d7eef3e#64 ++ 0xd47273a7b55a39db#64: W)
def splitWord60 : W := (0xfffffffbdf7ffffe#64 ++ 0xe5f75fbffd5f7fdf#64 ++ 0xfffffffb0f7ffffe#64 ++ 0xd4f377e7bd5b3bdb#64: W)
def splitWord61 : W := (0xfffffffc3c0c2065#64 ++ 0x4cc98ef5c2551325#64 ++ 0x00000004300000c1#64 ++ 0x008d8c5042050204#64: W)
def splitWord62 : W := (0xfffffffc3c8c206d#64 ++ 0x5ec9aef7d2f59b2d#64 ++ 0xfffffffc318e00c9#64 ++ 0x408d8ef353158a05#64: W)
def splitWord63 : W := (0xfffffffc3c8c206d#64 ++ 0x5ec9aef7d2f59b2d#64 ++ 0xfffffffc318e00ed#64 ++ 0x588deef753359a0d#64: W)
def splitWord64 : W := (0xfffffffdffdf77ef#64 ++ 0xdfedfefffefdfbbd#64 ++ 0xfffffffc31fe0fed#64 ++ 0x58adeef77735ba8d#64: W)
def splitWord65 : W := (0xfffffffdffdf77ef#64 ++ 0xdfedfefffefdfbbd#64 ++ 0xfffffffc3bff3fed#64 ++ 0xd8adfef7ff3dbb8d#64: W)
def splitWord66 : W := (0xfffffffebfaf247d#64 ++ 0x5edbeff7d7f5ff2d#64 ++ 0xfffffffcb18f00ed#64 ++ 0x5a9deef7d3b5de0d#64: W)
def splitWord67 : W := (0xfffffffebfffbc7d#64 ++ 0x7fdbeff7d7f7ff6f#64 ++ 0xfffffffcb1de08ed#64 ++ 0x7b8defff73b7fe2d#64: W)
def splitWord68 : W := (0xfffffffebfffbc7d#64 ++ 0x7fdbeff7d7f7ff6f#64 ++ 0xfffffffcb3df18ed#64 ++ 0x7bddfffff3b7fe2f#64: W)
def splitWord69 : W := (0xffffffff3cace87d#64 ++ 0xfedbbff7d3ff9f7f#64 ++ 0xffffffff3deeecff#64 ++ 0xdcfffff7d37f9b5f#64: W)
def splitWord70 : W := (0xffffffffa3f39c1b#64 ++ 0x7fbae3d3d7abedeb#64 ++ 0xffffffff95ffce3b#64 ++ 0xffb2e3bbf7bbeda9#64: W)
def splitWord71 : W := (0xffffffffa3fb9c3b#64 ++ 0x7fbae3d3d7bbfdeb#64 ++ 0xffffffffb7ffde3b#64 ++ 0xfff3f3fbf7bbfdab#64: W)
def splitWord72 : W := (0xffffffffbfaf247f#64 ++ 0x5efbeff7d7fdffad#64 ++ 0xffffffffb1aec6ff#64 ++ 0x5eafeef757b5de8d#64: W)
def splitWord73 : W := (0xffffffffbfaf247f#64 ++ 0x5efbeff7d7fdffad#64 ++ 0xffffffffb5afc6ff#64 ++ 0xdebfeef7d7bddf8d#64: W)
def splitWord74 : W := (0xffffffffbffffc7d#64 ++ 0xff5bffe3d7fbfd7f#64 ++ 0xfffffffb8c7eec3e#64 ++ 0xff7273abb1fa757b#64: W)
def splitWord75 : W := (0xffffffffbffffc7d#64 ++ 0xff5bffe3d7fbfd7f#64 ++ 0xfffffffbae7ffc3f#64 ++ 0xfff3f3ebb1fbf57b#64: W)
def splitWord76 : W := (0xffffffffe3f3df9b#64 ++ 0xffbef3ffffafeffb#64 ++ 0xffffffffd5ffcf3b#64 ++ 0xffbeebbff7bfedf9#64: W)
def splitWord77 : W := (0xfffffffffc5cfbe7#64 ++ 0xeded9efdea5f13f7#64 ++ 0x00000007fe00f0c3#64 ++ 0xa7cf9c58ca4d0376#64: W)
def splitWord78 : W := (0xfffffffffc7cfbff#64 ++ 0xedff9ffffb5f17ff#64 ++ 0xfffffffffe6efcff#64 ++ 0xe7ffbffbdb5f137f#64: W)
def splitWord79 : W := (0xfffffffffcdcfbef#64 ++ 0xffedbefffaff9bff#64 ++ 0xffffffffff8ef0ef#64 ++ 0xffcffeffdb7d9b7f#64: W)
def splitWord80 : W := (0xffffffffff5fffe7#64 ++ 0xededdefffe5f7bff#64 ++ 0x00000007ff70ffc3#64 ++ 0xf7efdc5cfe4d2bfe#64: W)
def splitWord81 : W := (0xffffffffff5fffe7#64 ++ 0xededdefffe5f7bff#64 ++ 0x00000007ff71ffcb#64 ++ 0xf7efdedefe5d3bfe#64: W)
def splitWord82 : W := (0xffffffffffffffff#64 ++ 0xffffffffffffffff#64 ++ 0x00000007fe0ff0cb#64 ++ 0xa7df9edacbddc776#64: W)
def splitWord83 : W := (0xffffffffffffffff#64 ++ 0xffffffffffffffff#64 ++ 0x00000007fe50f8e3#64 ++ 0xbfcffd58eaef677e#64: W)
def splitWord84 : W := (0xffffffffffffffff#64 ++ 0xffffffffffffffff#64 ++ 0x00000007fe5ff8eb#64 ++ 0xbfdfffdaebfff77e#64: W)
def splitWord85 : W := (0xffffffffffffffff#64 ++ 0xffffffffffffffff#64 ++ 0x00000007ffa0f6d3#64 ++ 0xe7ef9c79decd4ff6#64: W)
def splitWord86 : W := (0xffffffffffffffff#64 ++ 0xffffffffffffffff#64 ++ 0x00000007fff0fff3#64 ++ 0xffeffd7dfeef6ffe#64: W)
def splitWord87 : W := (0xffffffffffffffff#64 ++ 0xffffffffffffffff#64 ++ 0xffffffffcdfeef3e#64 ++ 0xff7e7bbff7fe7dfb#64: W)
def splitWord88 : W := (0xffffffffffffffff#64 ++ 0xffffffffffffffff#64 ++ 0xfffffffff1fecfff#64 ++ 0x7fafefff77b7fefd#64: W)
def splitWord89 : W := (0xffffffffffffffff#64 ++ 0xffffffffffffffff#64 ++ 0xffffffffffaff6db#64 ++ 0xe7ff9efbdfddcff7#64: W)
def splitWord90 : W := (0xffffffffffffffff#64 ++ 0xffffffffffffffff#64 ++ 0xffffffffffaff6ff#64 ++ 0xfffffeffdffddfff#64: W)
def splitWord91 : W := (0xffffffffffffffff#64 ++ 0xffffffffffffffff#64 ++ 0xffffffffffeffeff#64 ++ 0xe7ffbffbdfdfdfff#64: W)
def splitWord92 : W := (0xffffffffffffffff#64 ++ 0xffffffffffffffff#64 ++ 0xfffffffffffffefb#64 ++ 0xfffffffbffffffff#64: W)
def splitWord93 : W := (0xffffffffffffffff#64 ++ 0xffffffffffffffff#64 ++ 0xffffffffffffffdb#64 ++ 0xf7ffdeffffddffff#64: W)
def splitWord94 : W := (0xffffffffffffffff#64 ++ 0xffffffffffffffff#64 ++ 0xfffffffffffffffb#64 ++ 0xffffffffffffefff#64: W)

def front0 : List W := [
(0x0000000000002040#64 ++ 0x4081021690151b08#64 ++ 0x00000000010000c8#64 ++ 0x508146c610111a08#64: BitVec 256),
(0x00000001c35377c2#64 ++ 0xc1a5521ebc1d7b98#64 ++ 0x000000000b713fc8#64 ++ 0xd0a156c6bc193b88#64: BitVec 256),
(0x00000006a3fb9c39#64 ++ 0x3b1ae3c297b3fc6a#64 ++ 0x00000000a25f1829#64 ++ 0x3bd1f3caa1b3f42a#64: BitVec 256),
(0x00000007e3f3df9b#64 ++ 0xffbef17e7faeeefa#64 ++ 0x00000007c1f0cf32#64 ++ 0x7f2e693d76a66cf8#64: BitVec 256),
(0xfffffffb1c2ce87c#64 ++ 0xe4531fa3d15b155f#64 ++ 0xfffffffb0c6eec3e#64 ++ 0xc47233a3915a115b#64: BitVec 256),
(0xfffffffb83a3041b#64 ++ 0x56b26393d7a9ed89#64 ++ 0xffffffff95afc61b#64 ++ 0xc6b282b3d799cd81#64: BitVec 256),
(0xfffffffc3c8c206d#64 ++ 0x5ec9aef7d2f59b2d#64 ++ 0xfffffffc318e00ed#64 ++ 0x588deef753359a0d#64: BitVec 256),
(0xfffffffffc5cfbe7#64 ++ 0xeded9efdea5f13f7#64 ++ 0x00000007fe00f0c3#64 ++ 0xa7cf9c58ca4d0376#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject0 : optimized 8 (9-front0.length) front0 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live0 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 8 front0.toFinset := by
  intro h
  have yes := optimized_complete hg 8 front0 (9-front0.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject0] at yes
  contradiction

def front1 : List W := [
(0x0000000083531400#64 ++ 0x0100420294117808#64 ++ 0x0000000002511808#64 ++ 0x108152c2a0113008#64: BitVec 256),
(0x00000001c35377c2#64 ++ 0xc1a5521ebc1d7b98#64 ++ 0x000000000b713fc8#64 ++ 0xd0a156c6bc193b88#64: BitVec 256),
(0x00000006a3fb9c39#64 ++ 0x3b1ae3c297b3fc6a#64 ++ 0x00000000a25f1829#64 ++ 0x3bd1f3caa1b3f42a#64: BitVec 256),
(0x00000007e3f3df9b#64 ++ 0xffbef17e7faeeefa#64 ++ 0x00000007c1f0cf32#64 ++ 0x7f2e693d76a66cf8#64: BitVec 256),
(0xfffffffb1c2ce87c#64 ++ 0xe4531fa3d15b155f#64 ++ 0xfffffffb0c6eec3e#64 ++ 0xc47233a3915a115b#64: BitVec 256),
(0xfffffffb83a3041b#64 ++ 0x56b26393d7a9ed89#64 ++ 0xffffffff95afc61b#64 ++ 0xc6b282b3d799cd81#64: BitVec 256),
(0xfffffffc3c8c206d#64 ++ 0x5ec9aef7d2f59b2d#64 ++ 0xfffffffc318e00ed#64 ++ 0x588deef753359a0d#64: BitVec 256),
(0xfffffffffc5cfbe7#64 ++ 0xeded9efdea5f13f7#64 ++ 0x00000007fe00f0c3#64 ++ 0xa7cf9c58ca4d0376#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject1 : optimized 8 (9-front1.length) front1 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live1 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 8 front1.toFinset := by
  intro h
  have yes := optimized_complete hg 8 front1 (9-front1.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject1] at yes
  contradiction

def front2 : List W := [
(0x0000000100006040#64 ++ 0xc001120290191118#64 ++ 0x0000000008602c08#64 ++ 0xc020128290181108#64: BitVec 256),
(0x00000001c35377c2#64 ++ 0xc1a5521ebc1d7b98#64 ++ 0x000000000b713fc8#64 ++ 0xd0a156c6bc193b88#64: BitVec 256),
(0x00000006a3fb9c39#64 ++ 0x3b1ae3c297b3fc6a#64 ++ 0x00000000a25f1829#64 ++ 0x3bd1f3caa1b3f42a#64: BitVec 256),
(0x00000007e3f3df9b#64 ++ 0xffbef17e7faeeefa#64 ++ 0x00000007c1f0cf32#64 ++ 0x7f2e693d76a66cf8#64: BitVec 256),
(0xfffffffb1c2ce87c#64 ++ 0xe4531fa3d15b155f#64 ++ 0xfffffffb0c6eec3e#64 ++ 0xc47233a3915a115b#64: BitVec 256),
(0xfffffffb83a3041b#64 ++ 0x56b26393d7a9ed89#64 ++ 0xffffffff95afc61b#64 ++ 0xc6b282b3d799cd81#64: BitVec 256),
(0xfffffffc3c8c206d#64 ++ 0x5ec9aef7d2f59b2d#64 ++ 0xfffffffc318e00ed#64 ++ 0x588deef753359a0d#64: BitVec 256),
(0xfffffffffc5cfbe7#64 ++ 0xeded9efdea5f13f7#64 ++ 0x00000007fe00f0c3#64 ++ 0xa7cf9c58ca4d0376#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject2 : optimized 8 (9-front2.length) front2 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live2 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 8 front2.toFinset := by
  intro h
  have yes := optimized_complete hg 8 front2 (9-front2.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject2] at yes
  contradiction

def front3 : List W := [
(0x0000000183030402#64 ++ 0x40a0421294096988#64 ++ 0x0000000001210608#64 ++ 0xc0a0028294190980#64: BitVec 256),
(0x00000001c35377c2#64 ++ 0xc1a5521ebc1d7b98#64 ++ 0x000000000b713fc8#64 ++ 0xd0a156c6bc193b88#64: BitVec 256),
(0x00000006a3fb9c39#64 ++ 0x3b1ae3c297b3fc6a#64 ++ 0x00000000a25f1829#64 ++ 0x3bd1f3caa1b3f42a#64: BitVec 256),
(0x00000007e3f3df9b#64 ++ 0xffbef17e7faeeefa#64 ++ 0x00000007c1f0cf32#64 ++ 0x7f2e693d76a66cf8#64: BitVec 256),
(0xfffffffb1c2ce87c#64 ++ 0xe4531fa3d15b155f#64 ++ 0xfffffffb0c6eec3e#64 ++ 0xc47233a3915a115b#64: BitVec 256),
(0xfffffffb83a3041b#64 ++ 0x56b26393d7a9ed89#64 ++ 0xffffffff95afc61b#64 ++ 0xc6b282b3d799cd81#64: BitVec 256),
(0xfffffffc3c8c206d#64 ++ 0x5ec9aef7d2f59b2d#64 ++ 0xfffffffc318e00ed#64 ++ 0x588deef753359a0d#64: BitVec 256),
(0xfffffffffc5cfbe7#64 ++ 0xeded9efdea5f13f7#64 ++ 0x00000007fe00f0c3#64 ++ 0xa7cf9c58ca4d0376#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject3 : optimized 8 (9-front3.length) front3 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live3 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 8 front3.toFinset := by
  intro h
  have yes := optimized_complete hg 8 front3 (9-front3.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject3] at yes
  contradiction

def front4 : List W := [
(0x00000001c05073c2#64 ++ 0xc1a5121ca81d1390#64 ++ 0x000000000a0030c0#64 ++ 0x8081144088090300#64: BitVec 256),
(0x00000001c35377c2#64 ++ 0xc1a5521ebc1d7b98#64 ++ 0x000000000b713fc8#64 ++ 0xd0a156c6bc193b88#64: BitVec 256),
(0x00000006a3fb9c39#64 ++ 0x3b1ae3c297b3fc6a#64 ++ 0x00000000a25f1829#64 ++ 0x3bd1f3caa1b3f42a#64: BitVec 256),
(0x00000007e3f3df9b#64 ++ 0xffbef17e7faeeefa#64 ++ 0x00000007c1f0cf32#64 ++ 0x7f2e693d76a66cf8#64: BitVec 256),
(0xfffffffb1c2ce87c#64 ++ 0xe4531fa3d15b155f#64 ++ 0xfffffffb0c6eec3e#64 ++ 0xc47233a3915a115b#64: BitVec 256),
(0xfffffffb83a3041b#64 ++ 0x56b26393d7a9ed89#64 ++ 0xffffffff95afc61b#64 ++ 0xc6b282b3d799cd81#64: BitVec 256),
(0xfffffffc3c8c206d#64 ++ 0x5ec9aef7d2f59b2d#64 ++ 0xfffffffc318e00ed#64 ++ 0x588deef753359a0d#64: BitVec 256),
(0xfffffffffc5cfbe7#64 ++ 0xeded9efdea5f13f7#64 ++ 0x00000007fe00f0c3#64 ++ 0xa7cf9c58ca4d0376#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject4 : optimized 8 (9-front4.length) front4 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live4 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 8 front4.toFinset := by
  intro h
  have yes := optimized_complete hg 8 front4 (9-front4.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject4] at yes
  contradiction

def front5 : List W := [
(0x00000001c3535782#64 ++ 0xc1a4501e3c0c6a98#64 ++ 0x0000000001700f00#64 ++ 0x5020400434002888#64: BitVec 256),
(0x00000001c35377c2#64 ++ 0xc1a5521ebc1d7b98#64 ++ 0x000000000b713fc8#64 ++ 0xd0a156c6bc193b88#64: BitVec 256),
(0x00000006a3fb9c39#64 ++ 0x3b1ae3c297b3fc6a#64 ++ 0x00000000a25f1829#64 ++ 0x3bd1f3caa1b3f42a#64: BitVec 256),
(0x00000007e3f3df9b#64 ++ 0xffbef17e7faeeefa#64 ++ 0x00000007c1f0cf32#64 ++ 0x7f2e693d76a66cf8#64: BitVec 256),
(0xfffffffb1c2ce87c#64 ++ 0xe4531fa3d15b155f#64 ++ 0xfffffffb0c6eec3e#64 ++ 0xc47233a3915a115b#64: BitVec 256),
(0xfffffffb83a3041b#64 ++ 0x56b26393d7a9ed89#64 ++ 0xffffffff95afc61b#64 ++ 0xc6b282b3d799cd81#64: BitVec 256),
(0xfffffffc3c8c206d#64 ++ 0x5ec9aef7d2f59b2d#64 ++ 0xfffffffc318e00ed#64 ++ 0x588deef753359a0d#64: BitVec 256),
(0xfffffffffc5cfbe7#64 ++ 0xeded9efdea5f13f7#64 ++ 0x00000007fe00f0c3#64 ++ 0xa7cf9c58ca4d0376#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject5 : optimized 8 (9-front5.length) front5 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live5 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 8 front5.toFinset := by
  intro h
  have yes := optimized_complete hg 8 front5 (9-front5.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject5] at yes
  contradiction

def front6 : List W := [
(0x00000001c3535782#64 ++ 0xc1a4501e3c0c6a98#64 ++ 0x0000000001700f00#64 ++ 0x5020400434002888#64: BitVec 256),
(0x00000006a3fb9c39#64 ++ 0x3b1ae3c297b3fc6a#64 ++ 0x00000000a25f1829#64 ++ 0x3bd1f3caa1b3f42a#64: BitVec 256),
(0x00000007e3f3df9b#64 ++ 0xffbef17e7faeeefa#64 ++ 0x00000007c1f0cf32#64 ++ 0x7f2e693d76a66cf8#64: BitVec 256),
(0xfffffffb1c2ce87c#64 ++ 0xe4531fa3d15b155f#64 ++ 0xfffffffb0c6eec3e#64 ++ 0xc47233a3915a115b#64: BitVec 256),
(0xfffffffb83a3041b#64 ++ 0x56b26393d7a9ed89#64 ++ 0xffffffff95afc61b#64 ++ 0xc6b282b3d799cd81#64: BitVec 256),
(0xfffffffc3c8c206d#64 ++ 0x5ec9aef7d2f59b2d#64 ++ 0xfffffffc318e00ed#64 ++ 0x588deef753359a0d#64: BitVec 256),
(0xfffffffffc5cfbe7#64 ++ 0xeded9efdea5f13f7#64 ++ 0x00000007fe00f0c3#64 ++ 0xa7cf9c58ca4d0376#64: BitVec 256)]

def child6_0 : List W := [splitWord0, splitWord13, splitWord35, splitWord39, splitWord51, splitWord53, splitWord63, splitWord77]
def child6_1 : List W := [splitWord5, splitWord13, splitWord35, splitWord39, splitWord51, splitWord53, splitWord63, splitWord77]
def child6_2 : List W := [splitWord7, splitWord13, splitWord35, splitWord39, splitWord51, splitWord53, splitWord63, splitWord77]
def child6_3 : List W := [splitWord9, splitWord13, splitWord35, splitWord39, splitWord51, splitWord53, splitWord63, splitWord77]
def child6_4 : List W := [splitWord11, splitWord13, splitWord35, splitWord39, splitWord51, splitWord53, splitWord63, splitWord77]
def child6_5 : List W := [splitWord13, splitWord18, splitWord35, splitWord39, splitWord51, splitWord53, splitWord63, splitWord77]
def child6_6 : List W := [splitWord13, splitWord21, splitWord35, splitWord39, splitWord51, splitWord53, splitWord63, splitWord77]
def child6_7 : List W := [splitWord13, splitWord21, splitWord35, splitWord39, splitWord51, splitWord63, splitWord77]
def child6_8 : List W := [splitWord13, splitWord23, splitWord35, splitWord39, splitWord51, splitWord53, splitWord63, splitWord77]
def child6_9 : List W := [splitWord13, splitWord25, splitWord35, splitWord39, splitWord51, splitWord53, splitWord63, splitWord77]
def child6_10 : List W := [splitWord13, splitWord25, splitWord35, splitWord39, splitWord51, splitWord63, splitWord77]
def child6_11 : List W := [splitWord13, splitWord29, splitWord35, splitWord39, splitWord51, splitWord53, splitWord63, splitWord77]
def child6_12 : List W := [splitWord13, splitWord30, splitWord35, splitWord39, splitWord51, splitWord53, splitWord63, splitWord77]
def child6_13 : List W := [splitWord13, splitWord32, splitWord35, splitWord39, splitWord51, splitWord53, splitWord63, splitWord77]
def child6_14 : List W := [splitWord13, splitWord33, splitWord35, splitWord39, splitWord51, splitWord53, splitWord63, splitWord77]
def child6_15 : List W := [splitWord13, splitWord33, splitWord35, splitWord51, splitWord53, splitWord63, splitWord77]
def child6_16 : List W := [splitWord13, splitWord33, splitWord39, splitWord51, splitWord53, splitWord63, splitWord77]
def child6_17 : List W := [splitWord13, splitWord33, splitWord51, splitWord53, splitWord63, splitWord77]
def child6_18 : List W := [splitWord13, splitWord35, splitWord37, splitWord39, splitWord51, splitWord53, splitWord63, splitWord77]
def child6_19 : List W := [splitWord13, splitWord35, splitWord39, splitWord43, splitWord51, splitWord53, splitWord63, splitWord77]
def child6_20 : List W := [splitWord13, splitWord35, splitWord39, splitWord44, splitWord51, splitWord53, splitWord63, splitWord77]
def child6_21 : List W := [splitWord13, splitWord35, splitWord39, splitWord46, splitWord51, splitWord53, splitWord63, splitWord77]
def child6_22 : List W := [splitWord13, splitWord35, splitWord39, splitWord47, splitWord51, splitWord53, splitWord63, splitWord77]
def child6_23 : List W := [splitWord13, splitWord35, splitWord39, splitWord48, splitWord51, splitWord53, splitWord63, splitWord77]
def child6_24 : List W := [splitWord13, splitWord35, splitWord39, splitWord49, splitWord51, splitWord53, splitWord63, splitWord77]
def child6_25 : List W := [splitWord13, splitWord35, splitWord39, splitWord51, splitWord52, splitWord53, splitWord63, splitWord77]
def child6_26 : List W := [splitWord13, splitWord35, splitWord39, splitWord51, splitWord53, splitWord56, splitWord63, splitWord77]
def child6_27 : List W := [splitWord13, splitWord35, splitWord39, splitWord51, splitWord53, splitWord57, splitWord63, splitWord77]
def child6_28 : List W := [splitWord13, splitWord35, splitWord39, splitWord51, splitWord53, splitWord59, splitWord63, splitWord77]
def child6_29 : List W := [splitWord13, splitWord35, splitWord39, splitWord51, splitWord53, splitWord61, splitWord63, splitWord77]
def child6_30 : List W := [splitWord13, splitWord35, splitWord39, splitWord51, splitWord53, splitWord63, splitWord64, splitWord77]
def child6_31 : List W := [splitWord13, splitWord35, splitWord39, splitWord51, splitWord53, splitWord63, splitWord68, splitWord77]
def child6_32 : List W := [splitWord13, splitWord35, splitWord39, splitWord51, splitWord53, splitWord63, splitWord69, splitWord77]
def child6_33 : List W := [splitWord13, splitWord35, splitWord39, splitWord51, splitWord53, splitWord63, splitWord71, splitWord77]
def child6_34 : List W := [splitWord13, splitWord35, splitWord39, splitWord51, splitWord53, splitWord63, splitWord73, splitWord77]
def child6_35 : List W := [splitWord13, splitWord35, splitWord39, splitWord51, splitWord53, splitWord63, splitWord75, splitWord77]
def child6_36 : List W := [splitWord13, splitWord35, splitWord39, splitWord51, splitWord53, splitWord63, splitWord76, splitWord77]
def child6_37 : List W := [splitWord13, splitWord35, splitWord39, splitWord51, splitWord53, splitWord63, splitWord77]
def child6_38 : List W := [splitWord13, splitWord35, splitWord39, splitWord51, splitWord53, splitWord63, splitWord77, splitWord78]
def child6_39 : List W := [splitWord13, splitWord35, splitWord39, splitWord51, splitWord53, splitWord63, splitWord77, splitWord79]
def child6_40 : List W := [splitWord13, splitWord35, splitWord39, splitWord51, splitWord53, splitWord63, splitWord77, splitWord80]
def child6_41 : List W := [splitWord13, splitWord35, splitWord39, splitWord51, splitWord53, splitWord63, splitWord77, splitWord84]
def child6_42 : List W := [splitWord13, splitWord35, splitWord39, splitWord51, splitWord53, splitWord63, splitWord77, splitWord86]
def child6_43 : List W := [splitWord13, splitWord35, splitWord39, splitWord51, splitWord53, splitWord63, splitWord77, splitWord87]
def child6_44 : List W := [splitWord13, splitWord35, splitWord39, splitWord51, splitWord53, splitWord63, splitWord77, splitWord88]
def child6_45 : List W := [splitWord13, splitWord35, splitWord39, splitWord51, splitWord53, splitWord63, splitWord77, splitWord89]
def child6_46 : List W := [splitWord13, splitWord35, splitWord39, splitWord51, splitWord53, splitWord64, splitWord77]
def child6_47 : List W := [splitWord13, splitWord35, splitWord39, splitWord51, splitWord63, splitWord77, splitWord89]
def child6_48 : List W := [splitWord13, splitWord35, splitWord39, splitWord53, splitWord59, splitWord63, splitWord77]
def childBatch6_0 : List (List W) := [child6_0, child6_1, child6_2, child6_3]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem childCert6_0 : childBatch6_0.all validChild = true := by decide +kernel
def childBatch6_1 : List (List W) := [child6_4, child6_5, child6_6, child6_7]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem childCert6_1 : childBatch6_1.all validChild = true := by decide +kernel
def childBatch6_2 : List (List W) := [child6_8, child6_9, child6_10, child6_11]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem childCert6_2 : childBatch6_2.all validChild = true := by decide +kernel
def childBatch6_3 : List (List W) := [child6_12, child6_13, child6_14, child6_15]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem childCert6_3 : childBatch6_3.all validChild = true := by decide +kernel
def childBatch6_4 : List (List W) := [child6_16, child6_17, child6_18, child6_19]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem childCert6_4 : childBatch6_4.all validChild = true := by decide +kernel
def childBatch6_5 : List (List W) := [child6_20, child6_21, child6_22, child6_23]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem childCert6_5 : childBatch6_5.all validChild = true := by decide +kernel
def childBatch6_6 : List (List W) := [child6_24, child6_25, child6_26, child6_27]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem childCert6_6 : childBatch6_6.all validChild = true := by decide +kernel
def childBatch6_7 : List (List W) := [child6_28, child6_29, child6_30, child6_31]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem childCert6_7 : childBatch6_7.all validChild = true := by decide +kernel
def childBatch6_8 : List (List W) := [child6_32, child6_33, child6_34, child6_35]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem childCert6_8 : childBatch6_8.all validChild = true := by decide +kernel
def childBatch6_9 : List (List W) := [child6_36, child6_37, child6_38, child6_39]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem childCert6_9 : childBatch6_9.all validChild = true := by decide +kernel
def childBatch6_10 : List (List W) := [child6_40, child6_41, child6_42, child6_43]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem childCert6_10 : childBatch6_10.all validChild = true := by decide +kernel
def childBatch6_11 : List (List W) := [child6_44, child6_45, child6_46, child6_47]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem childCert6_11 : childBatch6_11.all validChild = true := by decide +kernel
def childBatch6_12 : List (List W) := [child6_48]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem childCert6_12 : childBatch6_12.all validChild = true := by decide +kernel
def childCache6 : List (List W) := childBatch6_0 ++ childBatch6_1 ++ childBatch6_2 ++ childBatch6_3 ++ childBatch6_4 ++ childBatch6_5 ++ childBatch6_6 ++ childBatch6_7 ++ childBatch6_8 ++ childBatch6_9 ++ childBatch6_10 ++ childBatch6_11 ++ childBatch6_12
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem childCacheCert6 : childCache6.all validChild = true := by
  simp only [childCache6,List.all_append,childCert6_0, childCert6_1, childCert6_2, childCert6_3, childCert6_4, childCert6_5, childCert6_6, childCert6_7, childCert6_8, childCert6_9, childCert6_10, childCert6_11, childCert6_12,Bool.true_and]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject6 : probe (splitNext childCache6) (9-front6.length) front6 = false := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live6 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 8 front6.toFinset := by
  intro h
  have yes := probe_complete (k := 7) (extra := 9-front6.length) hg front6 (splitNext childCache6)
    (by decide +kernel) (by decide +kernel) h
    (fun w e hn _ hw => splitNext_complete childCache6 childCacheCert6 hg w e hn hw)
  rw [reject6] at yes
  contradiction

def front7 : List W := [
(0x00000001c35377c2#64 ++ 0xc1a5521ebc1d7b98#64 ++ 0x000000000b713fc8#64 ++ 0xd0a156c6bc193b88#64: BitVec 256),
(0x0000000200288838#64 ++ 0x201203829113144a#64 ++ 0x00000000004e0828#64 ++ 0x005033828112100a#64: BitVec 256),
(0x00000006a3fb9c39#64 ++ 0x3b1ae3c297b3fc6a#64 ++ 0x00000000a25f1829#64 ++ 0x3bd1f3caa1b3f42a#64: BitVec 256),
(0x00000007e3f3df9b#64 ++ 0xffbef17e7faeeefa#64 ++ 0x00000007c1f0cf32#64 ++ 0x7f2e693d76a66cf8#64: BitVec 256),
(0xfffffffb1c2ce87c#64 ++ 0xe4531fa3d15b155f#64 ++ 0xfffffffb0c6eec3e#64 ++ 0xc47233a3915a115b#64: BitVec 256),
(0xfffffffb83a3041b#64 ++ 0x56b26393d7a9ed89#64 ++ 0xffffffff95afc61b#64 ++ 0xc6b282b3d799cd81#64: BitVec 256),
(0xfffffffc3c8c206d#64 ++ 0x5ec9aef7d2f59b2d#64 ++ 0xfffffffc318e00ed#64 ++ 0x588deef753359a0d#64: BitVec 256),
(0xfffffffffc5cfbe7#64 ++ 0xeded9efdea5f13f7#64 ++ 0x00000007fe00f0c3#64 ++ 0xa7cf9c58ca4d0376#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject7 : optimized 8 (9-front7.length) front7 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live7 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 8 front7.toFinset := by
  intro h
  have yes := optimized_complete hg 8 front7 (9-front7.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject7] at yes
  contradiction

def front8 : List W := [
(0x00000001c35377c2#64 ++ 0xc1a5521ebc1d7b98#64 ++ 0x000000000b713fc8#64 ++ 0xd0a156c6bc193b88#64: BitVec 256),
(0x0000000283a30419#64 ++ 0x1212638297a1ec08#64 ++ 0x00000000800f0009#64 ++ 0x029082828191c400#64: BitVec 256),
(0x00000006a3fb9c39#64 ++ 0x3b1ae3c297b3fc6a#64 ++ 0x00000000a25f1829#64 ++ 0x3bd1f3caa1b3f42a#64: BitVec 256),
(0x00000007e3f3df9b#64 ++ 0xffbef17e7faeeefa#64 ++ 0x00000007c1f0cf32#64 ++ 0x7f2e693d76a66cf8#64: BitVec 256),
(0xfffffffb1c2ce87c#64 ++ 0xe4531fa3d15b155f#64 ++ 0xfffffffb0c6eec3e#64 ++ 0xc47233a3915a115b#64: BitVec 256),
(0xfffffffb83a3041b#64 ++ 0x56b26393d7a9ed89#64 ++ 0xffffffff95afc61b#64 ++ 0xc6b282b3d799cd81#64: BitVec 256),
(0xfffffffc3c8c206d#64 ++ 0x5ec9aef7d2f59b2d#64 ++ 0xfffffffc318e00ed#64 ++ 0x588deef753359a0d#64: BitVec 256),
(0xfffffffffc5cfbe7#64 ++ 0xeded9efdea5f13f7#64 ++ 0x00000007fe00f0c3#64 ++ 0xa7cf9c58ca4d0376#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject8 : optimized 8 (9-front8.length) front8 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live8 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 8 front8.toFinset := by
  intro h
  have yes := optimized_complete hg 8 front8 (9-front8.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject8] at yes
  contradiction

def front9 : List W := [
(0x00000001c35377c2#64 ++ 0xc1a5521ebc1d7b98#64 ++ 0x000000000b713fc8#64 ++ 0xd0a156c6bc193b88#64: BitVec 256),
(0x0000000283a30419#64 ++ 0x1212638297a1ec08#64 ++ 0x00000000800f0009#64 ++ 0x029082828191c400#64: BitVec 256),
(0x00000006a3fb9c39#64 ++ 0x3b1ae3c297b3fc6a#64 ++ 0x00000000a25f1829#64 ++ 0x3bd1f3caa1b3f42a#64: BitVec 256),
(0x00000007e3f3df9b#64 ++ 0xffbef17e7faeeefa#64 ++ 0x00000007c1f0cf32#64 ++ 0x7f2e693d76a66cf8#64: BitVec 256),
(0xfffffffb1c2ce87c#64 ++ 0xe4531fa3d15b155f#64 ++ 0xfffffffb0c6eec3e#64 ++ 0xc47233a3915a115b#64: BitVec 256),
(0xfffffffc3c8c206d#64 ++ 0x5ec9aef7d2f59b2d#64 ++ 0xfffffffc318e00ed#64 ++ 0x588deef753359a0d#64: BitVec 256),
(0xfffffffffc5cfbe7#64 ++ 0xeded9efdea5f13f7#64 ++ 0x00000007fe00f0c3#64 ++ 0xa7cf9c58ca4d0376#64: BitVec 256)]

def child9_0 : List W := [splitWord1, splitWord15, splitWord21, splitWord35, splitWord39, splitWord51, splitWord63, splitWord77]
def child9_1 : List W := [splitWord2, splitWord15, splitWord21, splitWord35, splitWord39, splitWord51, splitWord63, splitWord77]
def child9_2 : List W := [splitWord4, splitWord15, splitWord21, splitWord35, splitWord39, splitWord51, splitWord63, splitWord77]
def child9_3 : List W := [splitWord6, splitWord15, splitWord21, splitWord35, splitWord39, splitWord51, splitWord63, splitWord77]
def child9_4 : List W := [splitWord8, splitWord15, splitWord21, splitWord35, splitWord39, splitWord51, splitWord63, splitWord77]
def child9_5 : List W := [splitWord12, splitWord15, splitWord21, splitWord35, splitWord39, splitWord51, splitWord63, splitWord77]
def child9_6 : List W := [splitWord13, splitWord15, splitWord21, splitWord35, splitWord39, splitWord51, splitWord63, splitWord77]
def child9_7 : List W := [splitWord13, splitWord21, splitWord35, splitWord39, splitWord51, splitWord63, splitWord77]
def child9_8 : List W := [splitWord15, splitWord16, splitWord21, splitWord35, splitWord39, splitWord51, splitWord63, splitWord77]
def child9_9 : List W := [splitWord15, splitWord18, splitWord21, splitWord35, splitWord39, splitWord51, splitWord63, splitWord77]
def child9_10 : List W := [splitWord15, splitWord19, splitWord21, splitWord35, splitWord39, splitWord51, splitWord63, splitWord77]
def child9_11 : List W := [splitWord15, splitWord20, splitWord21, splitWord35, splitWord39, splitWord51, splitWord63, splitWord77]
def child9_12 : List W := [splitWord15, splitWord20, splitWord35, splitWord39, splitWord51, splitWord63, splitWord77]
def child9_13 : List W := [splitWord15, splitWord21, splitWord23, splitWord35, splitWord39, splitWord51, splitWord63, splitWord77]
def child9_14 : List W := [splitWord15, splitWord21, splitWord26, splitWord35, splitWord39, splitWord51, splitWord63, splitWord77]
def child9_15 : List W := [splitWord15, splitWord21, splitWord29, splitWord35, splitWord39, splitWord51, splitWord63, splitWord77]
def child9_16 : List W := [splitWord15, splitWord21, splitWord30, splitWord35, splitWord39, splitWord51, splitWord63, splitWord77]
def child9_17 : List W := [splitWord15, splitWord21, splitWord32, splitWord35, splitWord39, splitWord51, splitWord63, splitWord77]
def child9_18 : List W := [splitWord15, splitWord21, splitWord32, splitWord39, splitWord51, splitWord63, splitWord77]
def child9_19 : List W := [splitWord15, splitWord21, splitWord33, splitWord35, splitWord39, splitWord51, splitWord63, splitWord77]
def child9_20 : List W := [splitWord15, splitWord21, splitWord33, splitWord39, splitWord51, splitWord63, splitWord77]
def child9_21 : List W := [splitWord15, splitWord21, splitWord35, splitWord37, splitWord39, splitWord51, splitWord63, splitWord77]
def child9_22 : List W := [splitWord15, splitWord21, splitWord35, splitWord39, splitWord40, splitWord51, splitWord63, splitWord77]
def child9_23 : List W := [splitWord15, splitWord21, splitWord35, splitWord39, splitWord42, splitWord51, splitWord63, splitWord77]
def child9_24 : List W := [splitWord15, splitWord21, splitWord35, splitWord39, splitWord44, splitWord51, splitWord63, splitWord77]
def child9_25 : List W := [splitWord15, splitWord21, splitWord35, splitWord39, splitWord45, splitWord51, splitWord63, splitWord77]
def child9_26 : List W := [splitWord15, splitWord21, splitWord35, splitWord39, splitWord47, splitWord51, splitWord63, splitWord77]
def child9_27 : List W := [splitWord15, splitWord21, splitWord35, splitWord39, splitWord49, splitWord51, splitWord63, splitWord77]
def child9_28 : List W := [splitWord15, splitWord21, splitWord35, splitWord39, splitWord51, splitWord54, splitWord63, splitWord77]
def child9_29 : List W := [splitWord15, splitWord21, splitWord35, splitWord39, splitWord51, splitWord60, splitWord63, splitWord77]
def child9_30 : List W := [splitWord15, splitWord21, splitWord35, splitWord39, splitWord51, splitWord61, splitWord63, splitWord77]
def child9_31 : List W := [splitWord15, splitWord21, splitWord35, splitWord39, splitWord51, splitWord63, splitWord65, splitWord77]
def child9_32 : List W := [splitWord15, splitWord21, splitWord35, splitWord39, splitWord51, splitWord63, splitWord66, splitWord77]
def child9_33 : List W := [splitWord15, splitWord21, splitWord35, splitWord39, splitWord51, splitWord63, splitWord68, splitWord77]
def child9_34 : List W := [splitWord15, splitWord21, splitWord35, splitWord39, splitWord51, splitWord63, splitWord69, splitWord77]
def child9_35 : List W := [splitWord15, splitWord21, splitWord35, splitWord39, splitWord51, splitWord63, splitWord75, splitWord77]
def child9_36 : List W := [splitWord15, splitWord21, splitWord35, splitWord39, splitWord51, splitWord63, splitWord77]
def child9_37 : List W := [splitWord15, splitWord21, splitWord35, splitWord39, splitWord51, splitWord63, splitWord77, splitWord78]
def child9_38 : List W := [splitWord15, splitWord21, splitWord35, splitWord39, splitWord51, splitWord63, splitWord77, splitWord79]
def child9_39 : List W := [splitWord15, splitWord21, splitWord35, splitWord39, splitWord51, splitWord63, splitWord77, splitWord81]
def child9_40 : List W := [splitWord15, splitWord21, splitWord35, splitWord39, splitWord51, splitWord63, splitWord77, splitWord82]
def child9_41 : List W := [splitWord15, splitWord21, splitWord35, splitWord39, splitWord51, splitWord63, splitWord77, splitWord84]
def child9_42 : List W := [splitWord15, splitWord21, splitWord35, splitWord39, splitWord51, splitWord63, splitWord77, splitWord86]
def child9_43 : List W := [splitWord15, splitWord21, splitWord35, splitWord39, splitWord51, splitWord63, splitWord77, splitWord87]
def child9_44 : List W := [splitWord15, splitWord21, splitWord35, splitWord39, splitWord51, splitWord63, splitWord77, splitWord88]
def child9_45 : List W := [splitWord15, splitWord21, splitWord39, splitWord45, splitWord51, splitWord63, splitWord77]
def child9_46 : List W := [splitWord15, splitWord35, splitWord39, splitWord51, splitWord63, splitWord77, splitWord82]
def childBatch9_0 : List (List W) := [child9_0, child9_1, child9_2, child9_3]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem childCert9_0 : childBatch9_0.all validChild = true := by decide +kernel
def childBatch9_1 : List (List W) := [child9_4, child9_5, child9_6, child9_7]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem childCert9_1 : childBatch9_1.all validChild = true := by decide +kernel
def childBatch9_2 : List (List W) := [child9_8, child9_9, child9_10, child9_11]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem childCert9_2 : childBatch9_2.all validChild = true := by decide +kernel
def childBatch9_3 : List (List W) := [child9_12, child9_13, child9_14, child9_15]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem childCert9_3 : childBatch9_3.all validChild = true := by decide +kernel
def childBatch9_4 : List (List W) := [child9_16, child9_17, child9_18, child9_19]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem childCert9_4 : childBatch9_4.all validChild = true := by decide +kernel
def childBatch9_5 : List (List W) := [child9_20, child9_21, child9_22, child9_23]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem childCert9_5 : childBatch9_5.all validChild = true := by decide +kernel
def childBatch9_6 : List (List W) := [child9_24, child9_25, child9_26, child9_27]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem childCert9_6 : childBatch9_6.all validChild = true := by decide +kernel
def childBatch9_7 : List (List W) := [child9_28, child9_29, child9_30, child9_31]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem childCert9_7 : childBatch9_7.all validChild = true := by decide +kernel
def childBatch9_8 : List (List W) := [child9_32, child9_33, child9_34, child9_35]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem childCert9_8 : childBatch9_8.all validChild = true := by decide +kernel
def childBatch9_9 : List (List W) := [child9_36, child9_37, child9_38, child9_39]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem childCert9_9 : childBatch9_9.all validChild = true := by decide +kernel
def childBatch9_10 : List (List W) := [child9_40, child9_41, child9_42, child9_43]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem childCert9_10 : childBatch9_10.all validChild = true := by decide +kernel
def childBatch9_11 : List (List W) := [child9_44, child9_45, child9_46]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem childCert9_11 : childBatch9_11.all validChild = true := by decide +kernel
def childCache9 : List (List W) := childBatch9_0 ++ childBatch9_1 ++ childBatch9_2 ++ childBatch9_3 ++ childBatch9_4 ++ childBatch9_5 ++ childBatch9_6 ++ childBatch9_7 ++ childBatch9_8 ++ childBatch9_9 ++ childBatch9_10 ++ childBatch9_11
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem childCacheCert9 : childCache9.all validChild = true := by
  simp only [childCache9,List.all_append,childCert9_0, childCert9_1, childCert9_2, childCert9_3, childCert9_4, childCert9_5, childCert9_6, childCert9_7, childCert9_8, childCert9_9, childCert9_10, childCert9_11,Bool.true_and]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject9 : probe (splitNext childCache9) (9-front9.length) front9 = false := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live9 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 8 front9.toFinset := by
  intro h
  have yes := probe_complete (k := 7) (extra := 9-front9.length) hg front9 (splitNext childCache9)
    (by decide +kernel) (by decide +kernel) h
    (fun w e hn _ hw => splitNext_complete childCache9 childCacheCert9 hg w e hn hw)
  rw [reject9] at yes
  contradiction

def front10 : List W := [
(0x00000001c35377c2#64 ++ 0xc1a5521ebc1d7b98#64 ++ 0x000000000b713fc8#64 ++ 0xd0a156c6bc193b88#64: BitVec 256),
(0x000000030020c818#64 ++ 0xe4121122510a045a#64 ++ 0x000000030060cc32#64 ++ 0x4422212110020058#64: BitVec 256),
(0x00000006a3fb9c39#64 ++ 0x3b1ae3c297b3fc6a#64 ++ 0x00000000a25f1829#64 ++ 0x3bd1f3caa1b3f42a#64: BitVec 256),
(0x00000007e3f3df9b#64 ++ 0xffbef17e7faeeefa#64 ++ 0x00000007c1f0cf32#64 ++ 0x7f2e693d76a66cf8#64: BitVec 256),
(0xfffffffb1c2ce87c#64 ++ 0xe4531fa3d15b155f#64 ++ 0xfffffffb0c6eec3e#64 ++ 0xc47233a3915a115b#64: BitVec 256),
(0xfffffffb83a3041b#64 ++ 0x56b26393d7a9ed89#64 ++ 0xffffffff95afc61b#64 ++ 0xc6b282b3d799cd81#64: BitVec 256),
(0xfffffffc3c8c206d#64 ++ 0x5ec9aef7d2f59b2d#64 ++ 0xfffffffc318e00ed#64 ++ 0x588deef753359a0d#64: BitVec 256),
(0xfffffffffc5cfbe7#64 ++ 0xeded9efdea5f13f7#64 ++ 0x00000007fe00f0c3#64 ++ 0xa7cf9c58ca4d0376#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject10 : optimized 8 (9-front10.length) front10 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live10 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 8 front10.toFinset := by
  intro h
  have yes := optimized_complete hg 8 front10 (9-front10.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject10] at yes
  contradiction

def front11 : List W := [
(0x00000001c35377c2#64 ++ 0xc1a5521ebc1d7b98#64 ++ 0x000000000b713fc8#64 ++ 0xd0a156c6bc193b88#64: BitVec 256),
(0x0000000383a3041b#64 ++ 0x56b2611257a8ec88#64 ++ 0x0000000781a0c612#64 ++ 0x4622003156804c80#64: BitVec 256),
(0x00000006a3fb9c39#64 ++ 0x3b1ae3c297b3fc6a#64 ++ 0x00000000a25f1829#64 ++ 0x3bd1f3caa1b3f42a#64: BitVec 256),
(0x00000007e3f3df9b#64 ++ 0xffbef17e7faeeefa#64 ++ 0x00000007c1f0cf32#64 ++ 0x7f2e693d76a66cf8#64: BitVec 256),
(0xfffffffb1c2ce87c#64 ++ 0xe4531fa3d15b155f#64 ++ 0xfffffffb0c6eec3e#64 ++ 0xc47233a3915a115b#64: BitVec 256),
(0xfffffffb83a3041b#64 ++ 0x56b26393d7a9ed89#64 ++ 0xffffffff95afc61b#64 ++ 0xc6b282b3d799cd81#64: BitVec 256),
(0xfffffffc3c8c206d#64 ++ 0x5ec9aef7d2f59b2d#64 ++ 0xfffffffc318e00ed#64 ++ 0x588deef753359a0d#64: BitVec 256),
(0xfffffffffc5cfbe7#64 ++ 0xeded9efdea5f13f7#64 ++ 0x00000007fe00f0c3#64 ++ 0xa7cf9c58ca4d0376#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject11 : optimized 8 (9-front11.length) front11 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live11 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 8 front11.toFinset := by
  intro h
  have yes := optimized_complete hg 8 front11 (9-front11.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject11] at yes
  contradiction

def front12 : List W := [
(0x00000001c35377c2#64 ++ 0xc1a5521ebc1d7b98#64 ++ 0x000000000b713fc8#64 ++ 0xd0a156c6bc193b88#64: BitVec 256),
(0x0000000383a3041b#64 ++ 0x56b2611257a8ec88#64 ++ 0x0000000781a0c612#64 ++ 0x4622003156804c80#64: BitVec 256),
(0x00000006a3fb9c39#64 ++ 0x3b1ae3c297b3fc6a#64 ++ 0x00000000a25f1829#64 ++ 0x3bd1f3caa1b3f42a#64: BitVec 256),
(0x00000007e3f3df9b#64 ++ 0xffbef17e7faeeefa#64 ++ 0x00000007c1f0cf32#64 ++ 0x7f2e693d76a66cf8#64: BitVec 256),
(0xfffffffb1c2ce87c#64 ++ 0xe4531fa3d15b155f#64 ++ 0xfffffffb0c6eec3e#64 ++ 0xc47233a3915a115b#64: BitVec 256),
(0xfffffffc3c8c206d#64 ++ 0x5ec9aef7d2f59b2d#64 ++ 0xfffffffc318e00ed#64 ++ 0x588deef753359a0d#64: BitVec 256),
(0xfffffffffc5cfbe7#64 ++ 0xeded9efdea5f13f7#64 ++ 0x00000007fe00f0c3#64 ++ 0xa7cf9c58ca4d0376#64: BitVec 256)]

def child12_0 : List W := [splitWord1, splitWord15, splitWord25, splitWord35, splitWord39, splitWord51, splitWord63, splitWord77]
def child12_1 : List W := [splitWord3, splitWord15, splitWord25, splitWord35, splitWord39, splitWord51, splitWord63, splitWord77]
def child12_2 : List W := [splitWord6, splitWord15, splitWord25, splitWord35, splitWord39, splitWord51, splitWord63, splitWord77]
def child12_3 : List W := [splitWord8, splitWord15, splitWord25, splitWord35, splitWord39, splitWord51, splitWord63, splitWord77]
def child12_4 : List W := [splitWord9, splitWord15, splitWord25, splitWord35, splitWord39, splitWord51, splitWord63, splitWord77]
def child12_5 : List W := [splitWord12, splitWord15, splitWord25, splitWord35, splitWord39, splitWord51, splitWord63, splitWord77]
def child12_6 : List W := [splitWord13, splitWord15, splitWord25, splitWord35, splitWord39, splitWord51, splitWord63, splitWord77]
def child12_7 : List W := [splitWord13, splitWord25, splitWord35, splitWord39, splitWord51, splitWord63, splitWord77]
def child12_8 : List W := [splitWord15, splitWord18, splitWord25, splitWord35, splitWord39, splitWord51, splitWord63, splitWord77]
def child12_9 : List W := [splitWord15, splitWord20, splitWord25, splitWord35, splitWord39, splitWord51, splitWord63, splitWord77]
def child12_10 : List W := [splitWord15, splitWord20, splitWord35, splitWord39, splitWord51, splitWord63, splitWord77]
def child12_11 : List W := [splitWord15, splitWord22, splitWord25, splitWord35, splitWord39, splitWord51, splitWord63, splitWord77]
def child12_12 : List W := [splitWord15, splitWord23, splitWord25, splitWord35, splitWord39, splitWord51, splitWord63, splitWord77]
def child12_13 : List W := [splitWord15, splitWord24, splitWord25, splitWord35, splitWord39, splitWord51, splitWord63, splitWord77]
def child12_14 : List W := [splitWord15, splitWord25, splitWord27, splitWord35, splitWord39, splitWord51, splitWord63, splitWord77]
def child12_15 : List W := [splitWord15, splitWord25, splitWord29, splitWord35, splitWord39, splitWord51, splitWord63, splitWord77]
def child12_16 : List W := [splitWord15, splitWord25, splitWord30, splitWord35, splitWord39, splitWord51, splitWord63, splitWord77]
def child12_17 : List W := [splitWord15, splitWord25, splitWord32, splitWord35, splitWord39, splitWord51, splitWord63, splitWord77]
def child12_18 : List W := [splitWord15, splitWord25, splitWord33, splitWord35, splitWord39, splitWord51, splitWord63, splitWord77]
def child12_19 : List W := [splitWord15, splitWord25, splitWord33, splitWord39, splitWord51, splitWord63, splitWord77]
def child12_20 : List W := [splitWord15, splitWord25, splitWord35, splitWord36, splitWord39, splitWord51, splitWord63, splitWord77]
def child12_21 : List W := [splitWord15, splitWord25, splitWord35, splitWord37, splitWord39, splitWord51, splitWord63, splitWord77]
def child12_22 : List W := [splitWord15, splitWord25, splitWord35, splitWord37, splitWord51, splitWord63, splitWord77]
def child12_23 : List W := [splitWord15, splitWord25, splitWord35, splitWord39, splitWord42, splitWord51, splitWord63, splitWord77]
def child12_24 : List W := [splitWord15, splitWord25, splitWord35, splitWord39, splitWord44, splitWord51, splitWord63, splitWord77]
def child12_25 : List W := [splitWord15, splitWord25, splitWord35, splitWord39, splitWord45, splitWord51, splitWord63, splitWord77]
def child12_26 : List W := [splitWord15, splitWord25, splitWord35, splitWord39, splitWord47, splitWord51, splitWord63, splitWord77]
def child12_27 : List W := [splitWord15, splitWord25, splitWord35, splitWord39, splitWord49, splitWord51, splitWord63, splitWord77]
def child12_28 : List W := [splitWord15, splitWord25, splitWord35, splitWord39, splitWord51, splitWord55, splitWord63, splitWord77]
def child12_29 : List W := [splitWord15, splitWord25, splitWord35, splitWord39, splitWord51, splitWord60, splitWord63, splitWord77]
def child12_30 : List W := [splitWord15, splitWord25, splitWord35, splitWord39, splitWord51, splitWord61, splitWord63, splitWord77]
def child12_31 : List W := [splitWord15, splitWord25, splitWord35, splitWord39, splitWord51, splitWord63, splitWord65, splitWord77]
def child12_32 : List W := [splitWord15, splitWord25, splitWord35, splitWord39, splitWord51, splitWord63, splitWord68, splitWord77]
def child12_33 : List W := [splitWord15, splitWord25, splitWord35, splitWord39, splitWord51, splitWord63, splitWord69, splitWord77]
def child12_34 : List W := [splitWord15, splitWord25, splitWord35, splitWord39, splitWord51, splitWord63, splitWord72, splitWord77]
def child12_35 : List W := [splitWord15, splitWord25, splitWord35, splitWord39, splitWord51, splitWord63, splitWord75, splitWord77]
def child12_36 : List W := [splitWord15, splitWord25, splitWord35, splitWord39, splitWord51, splitWord63, splitWord77]
def child12_37 : List W := [splitWord15, splitWord25, splitWord35, splitWord39, splitWord51, splitWord63, splitWord77, splitWord78]
def child12_38 : List W := [splitWord15, splitWord25, splitWord35, splitWord39, splitWord51, splitWord63, splitWord77, splitWord79]
def child12_39 : List W := [splitWord15, splitWord25, splitWord35, splitWord39, splitWord51, splitWord63, splitWord77, splitWord81]
def child12_40 : List W := [splitWord15, splitWord25, splitWord35, splitWord39, splitWord51, splitWord63, splitWord77, splitWord84]
def child12_41 : List W := [splitWord15, splitWord25, splitWord35, splitWord39, splitWord51, splitWord63, splitWord77, splitWord85]
def child12_42 : List W := [splitWord15, splitWord25, splitWord35, splitWord39, splitWord51, splitWord63, splitWord77, splitWord86]
def child12_43 : List W := [splitWord15, splitWord25, splitWord35, splitWord39, splitWord51, splitWord63, splitWord77, splitWord87]
def child12_44 : List W := [splitWord15, splitWord25, splitWord35, splitWord39, splitWord51, splitWord63, splitWord77, splitWord88]
def child12_45 : List W := [splitWord15, splitWord35, splitWord39, splitWord51, splitWord63, splitWord77, splitWord85]
def childBatch12_0 : List (List W) := [child12_0, child12_1, child12_2, child12_3]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem childCert12_0 : childBatch12_0.all validChild = true := by decide +kernel
def childBatch12_1 : List (List W) := [child12_4, child12_5, child12_6, child12_7]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem childCert12_1 : childBatch12_1.all validChild = true := by decide +kernel
def childBatch12_2 : List (List W) := [child12_8, child12_9, child12_10, child12_11]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem childCert12_2 : childBatch12_2.all validChild = true := by decide +kernel
def childBatch12_3 : List (List W) := [child12_12, child12_13, child12_14, child12_15]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem childCert12_3 : childBatch12_3.all validChild = true := by decide +kernel
def childBatch12_4 : List (List W) := [child12_16, child12_17, child12_18, child12_19]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem childCert12_4 : childBatch12_4.all validChild = true := by decide +kernel
def childBatch12_5 : List (List W) := [child12_20, child12_21, child12_22, child12_23]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem childCert12_5 : childBatch12_5.all validChild = true := by decide +kernel
def childBatch12_6 : List (List W) := [child12_24, child12_25, child12_26, child12_27]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem childCert12_6 : childBatch12_6.all validChild = true := by decide +kernel
def childBatch12_7 : List (List W) := [child12_28, child12_29, child12_30, child12_31]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem childCert12_7 : childBatch12_7.all validChild = true := by decide +kernel
def childBatch12_8 : List (List W) := [child12_32, child12_33, child12_34, child12_35]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem childCert12_8 : childBatch12_8.all validChild = true := by decide +kernel
def childBatch12_9 : List (List W) := [child12_36, child12_37, child12_38, child12_39]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem childCert12_9 : childBatch12_9.all validChild = true := by decide +kernel
def childBatch12_10 : List (List W) := [child12_40, child12_41, child12_42, child12_43]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem childCert12_10 : childBatch12_10.all validChild = true := by decide +kernel
def childBatch12_11 : List (List W) := [child12_44, child12_45]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem childCert12_11 : childBatch12_11.all validChild = true := by decide +kernel
def childCache12 : List (List W) := childBatch12_0 ++ childBatch12_1 ++ childBatch12_2 ++ childBatch12_3 ++ childBatch12_4 ++ childBatch12_5 ++ childBatch12_6 ++ childBatch12_7 ++ childBatch12_8 ++ childBatch12_9 ++ childBatch12_10 ++ childBatch12_11
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem childCacheCert12 : childCache12.all validChild = true := by
  simp only [childCache12,List.all_append,childCert12_0, childCert12_1, childCert12_2, childCert12_3, childCert12_4, childCert12_5, childCert12_6, childCert12_7, childCert12_8, childCert12_9, childCert12_10, childCert12_11,Bool.true_and]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject12 : probe (splitNext childCache12) (9-front12.length) front12 = false := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live12 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 8 front12.toFinset := by
  intro h
  have yes := probe_complete (k := 7) (extra := 9-front12.length) hg front12 (splitNext childCache12)
    (by decide +kernel) (by decide +kernel) h
    (fun w e hn _ hw => splitNext_complete childCache12 childCacheCert12 hg w e hn hw)
  rw [reject12] at yes
  contradiction

def front13 : List W := [
(0x00000001c35377c2#64 ++ 0xc1a5521ebc1d7b98#64 ++ 0x000000000b713fc8#64 ++ 0xd0a156c6bc193b88#64: BitVec 256),
(0x0000000420800009#64 ++ 0x5e88a07652a48a28#64 ++ 0x0000000401800020#64 ++ 0x580c683552240808#64: BitVec 256),
(0x00000006a3fb9c39#64 ++ 0x3b1ae3c297b3fc6a#64 ++ 0x00000000a25f1829#64 ++ 0x3bd1f3caa1b3f42a#64: BitVec 256),
(0x00000007e3f3df9b#64 ++ 0xffbef17e7faeeefa#64 ++ 0x00000007c1f0cf32#64 ++ 0x7f2e693d76a66cf8#64: BitVec 256),
(0xfffffffb1c2ce87c#64 ++ 0xe4531fa3d15b155f#64 ++ 0xfffffffb0c6eec3e#64 ++ 0xc47233a3915a115b#64: BitVec 256),
(0xfffffffb83a3041b#64 ++ 0x56b26393d7a9ed89#64 ++ 0xffffffff95afc61b#64 ++ 0xc6b282b3d799cd81#64: BitVec 256),
(0xfffffffc3c8c206d#64 ++ 0x5ec9aef7d2f59b2d#64 ++ 0xfffffffc318e00ed#64 ++ 0x588deef753359a0d#64: BitVec 256),
(0xfffffffffc5cfbe7#64 ++ 0xeded9efdea5f13f7#64 ++ 0x00000007fe00f0c3#64 ++ 0xa7cf9c58ca4d0376#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject13 : optimized 8 (9-front13.length) front13 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live13 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 8 front13.toFinset := by
  intro h
  have yes := optimized_complete hg 8 front13 (9-front13.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject13] at yes
  contradiction

def front14 : List W := [
(0x00000001c35377c2#64 ++ 0xc1a5521ebc1d7b98#64 ++ 0x000000000b713fc8#64 ++ 0xd0a156c6bc193b88#64: BitVec 256),
(0x0000000420880029#64 ++ 0x1a08a2c292b19828#64 ++ 0x00000000200e0029#64 ++ 0x1881e2c201319008#64: BitVec 256),
(0x00000006a3fb9c39#64 ++ 0x3b1ae3c297b3fc6a#64 ++ 0x00000000a25f1829#64 ++ 0x3bd1f3caa1b3f42a#64: BitVec 256),
(0x00000007e3f3df9b#64 ++ 0xffbef17e7faeeefa#64 ++ 0x00000007c1f0cf32#64 ++ 0x7f2e693d76a66cf8#64: BitVec 256),
(0xfffffffb1c2ce87c#64 ++ 0xe4531fa3d15b155f#64 ++ 0xfffffffb0c6eec3e#64 ++ 0xc47233a3915a115b#64: BitVec 256),
(0xfffffffb83a3041b#64 ++ 0x56b26393d7a9ed89#64 ++ 0xffffffff95afc61b#64 ++ 0xc6b282b3d799cd81#64: BitVec 256),
(0xfffffffc3c8c206d#64 ++ 0x5ec9aef7d2f59b2d#64 ++ 0xfffffffc318e00ed#64 ++ 0x588deef753359a0d#64: BitVec 256),
(0xfffffffffc5cfbe7#64 ++ 0xeded9efdea5f13f7#64 ++ 0x00000007fe00f0c3#64 ++ 0xa7cf9c58ca4d0376#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject14 : optimized 8 (9-front14.length) front14 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live14 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 8 front14.toFinset := by
  intro h
  have yes := optimized_complete hg 8 front14 (9-front14.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject14] at yes
  contradiction

def front15 : List W := [
(0x00000001c35377c2#64 ++ 0xc1a5521ebc1d7b98#64 ++ 0x000000000b713fc8#64 ++ 0xd0a156c6bc193b88#64: BitVec 256),
(0x00000006a0589821#64 ++ 0x290882c082131062#64 ++ 0x00000000a2001001#64 ++ 0x23c1904880010022#64: BitVec 256),
(0x00000006a3fb9c39#64 ++ 0x3b1ae3c297b3fc6a#64 ++ 0x00000000a25f1829#64 ++ 0x3bd1f3caa1b3f42a#64: BitVec 256),
(0x00000007e3f3df9b#64 ++ 0xffbef17e7faeeefa#64 ++ 0x00000007c1f0cf32#64 ++ 0x7f2e693d76a66cf8#64: BitVec 256),
(0xfffffffb1c2ce87c#64 ++ 0xe4531fa3d15b155f#64 ++ 0xfffffffb0c6eec3e#64 ++ 0xc47233a3915a115b#64: BitVec 256),
(0xfffffffb83a3041b#64 ++ 0x56b26393d7a9ed89#64 ++ 0xffffffff95afc61b#64 ++ 0xc6b282b3d799cd81#64: BitVec 256),
(0xfffffffc3c8c206d#64 ++ 0x5ec9aef7d2f59b2d#64 ++ 0xfffffffc318e00ed#64 ++ 0x588deef753359a0d#64: BitVec 256),
(0xfffffffffc5cfbe7#64 ++ 0xeded9efdea5f13f7#64 ++ 0x00000007fe00f0c3#64 ++ 0xa7cf9c58ca4d0376#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject15 : optimized 8 (9-front15.length) front15 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live15 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 8 front15.toFinset := by
  intro h
  have yes := optimized_complete hg 8 front15 (9-front15.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject15] at yes
  contradiction

def front16 : List W := [
(0x00000001c35377c2#64 ++ 0xc1a5521ebc1d7b98#64 ++ 0x000000000b713fc8#64 ++ 0xd0a156c6bc193b88#64: BitVec 256),
(0x00000006a3f39c19#64 ++ 0x3b1ae14217a2ec6a#64 ++ 0x0000000080500820#64 ++ 0x3b00610820a26428#64: BitVec 256),
(0x00000006a3fb9c39#64 ++ 0x3b1ae3c297b3fc6a#64 ++ 0x00000000a25f1829#64 ++ 0x3bd1f3caa1b3f42a#64: BitVec 256),
(0x00000007e3f3df9b#64 ++ 0xffbef17e7faeeefa#64 ++ 0x00000007c1f0cf32#64 ++ 0x7f2e693d76a66cf8#64: BitVec 256),
(0xfffffffb1c2ce87c#64 ++ 0xe4531fa3d15b155f#64 ++ 0xfffffffb0c6eec3e#64 ++ 0xc47233a3915a115b#64: BitVec 256),
(0xfffffffb83a3041b#64 ++ 0x56b26393d7a9ed89#64 ++ 0xffffffff95afc61b#64 ++ 0xc6b282b3d799cd81#64: BitVec 256),
(0xfffffffc3c8c206d#64 ++ 0x5ec9aef7d2f59b2d#64 ++ 0xfffffffc318e00ed#64 ++ 0x588deef753359a0d#64: BitVec 256),
(0xfffffffffc5cfbe7#64 ++ 0xeded9efdea5f13f7#64 ++ 0x00000007fe00f0c3#64 ++ 0xa7cf9c58ca4d0376#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject16 : optimized 8 (9-front16.length) front16 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live16 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 8 front16.toFinset := by
  intro h
  have yes := optimized_complete hg 8 front16 (9-front16.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject16] at yes
  contradiction

def front17 : List W := [
(0x00000001c35377c2#64 ++ 0xc1a5521ebc1d7b98#64 ++ 0x000000000b713fc8#64 ++ 0xd0a156c6bc193b88#64: BitVec 256),
(0x00000006a3f39c19#64 ++ 0x3b1ae14217a2ec6a#64 ++ 0x0000000080500820#64 ++ 0x3b00610820a26428#64: BitVec 256),
(0x00000007e3f3df9b#64 ++ 0xffbef17e7faeeefa#64 ++ 0x00000007c1f0cf32#64 ++ 0x7f2e693d76a66cf8#64: BitVec 256),
(0xfffffffb1c2ce87c#64 ++ 0xe4531fa3d15b155f#64 ++ 0xfffffffb0c6eec3e#64 ++ 0xc47233a3915a115b#64: BitVec 256),
(0xfffffffb83a3041b#64 ++ 0x56b26393d7a9ed89#64 ++ 0xffffffff95afc61b#64 ++ 0xc6b282b3d799cd81#64: BitVec 256),
(0xfffffffc3c8c206d#64 ++ 0x5ec9aef7d2f59b2d#64 ++ 0xfffffffc318e00ed#64 ++ 0x588deef753359a0d#64: BitVec 256),
(0xfffffffffc5cfbe7#64 ++ 0xeded9efdea5f13f7#64 ++ 0x00000007fe00f0c3#64 ++ 0xa7cf9c58ca4d0376#64: BitVec 256)]

def child17_0 : List W := [splitWord1, splitWord15, splitWord33, splitWord39, splitWord51, splitWord53, splitWord63, splitWord77]
def child17_1 : List W := [splitWord5, splitWord15, splitWord33, splitWord39, splitWord51, splitWord53, splitWord63, splitWord77]
def child17_2 : List W := [splitWord8, splitWord15, splitWord33, splitWord39, splitWord51, splitWord53, splitWord63, splitWord77]
def child17_3 : List W := [splitWord10, splitWord15, splitWord33, splitWord39, splitWord51, splitWord53, splitWord63, splitWord77]
def child17_4 : List W := [splitWord12, splitWord15, splitWord33, splitWord39, splitWord51, splitWord53, splitWord63, splitWord77]
def child17_5 : List W := [splitWord13, splitWord15, splitWord33, splitWord39, splitWord51, splitWord53, splitWord63, splitWord77]
def child17_6 : List W := [splitWord13, splitWord15, splitWord33, splitWord51, splitWord53, splitWord63, splitWord77]
def child17_7 : List W := [splitWord13, splitWord33, splitWord39, splitWord51, splitWord53, splitWord63, splitWord77]
def child17_8 : List W := [splitWord13, splitWord33, splitWord51, splitWord53, splitWord63, splitWord77]
def child17_9 : List W := [splitWord15, splitWord17, splitWord33, splitWord39, splitWord51, splitWord53, splitWord63, splitWord77]
def child17_10 : List W := [splitWord15, splitWord20, splitWord33, splitWord39, splitWord51, splitWord53, splitWord63, splitWord77]
def child17_11 : List W := [splitWord15, splitWord20, splitWord33, splitWord39, splitWord51, splitWord63, splitWord77]
def child17_12 : List W := [splitWord15, splitWord23, splitWord33, splitWord39, splitWord51, splitWord53, splitWord63, splitWord77]
def child17_13 : List W := [splitWord15, splitWord25, splitWord33, splitWord39, splitWord51, splitWord53, splitWord63, splitWord77]
def child17_14 : List W := [splitWord15, splitWord25, splitWord33, splitWord39, splitWord51, splitWord63, splitWord77]
def child17_15 : List W := [splitWord15, splitWord28, splitWord33, splitWord39, splitWord51, splitWord53, splitWord63, splitWord77]
def child17_16 : List W := [splitWord15, splitWord29, splitWord33, splitWord39, splitWord51, splitWord53, splitWord63, splitWord77]
def child17_17 : List W := [splitWord15, splitWord31, splitWord33, splitWord39, splitWord51, splitWord53, splitWord63, splitWord77]
def child17_18 : List W := [splitWord15, splitWord33, splitWord37, splitWord39, splitWord51, splitWord53, splitWord63, splitWord77]
def child17_19 : List W := [splitWord15, splitWord33, splitWord37, splitWord51, splitWord53, splitWord63, splitWord77]
def child17_20 : List W := [splitWord15, splitWord33, splitWord39, splitWord41, splitWord51, splitWord53, splitWord63, splitWord77]
def child17_21 : List W := [splitWord15, splitWord33, splitWord39, splitWord42, splitWord51, splitWord53, splitWord63, splitWord77]
def child17_22 : List W := [splitWord15, splitWord33, splitWord39, splitWord46, splitWord51, splitWord53, splitWord63, splitWord77]
def child17_23 : List W := [splitWord15, splitWord33, splitWord39, splitWord47, splitWord51, splitWord53, splitWord63, splitWord77]
def child17_24 : List W := [splitWord15, splitWord33, splitWord39, splitWord48, splitWord51, splitWord53, splitWord63, splitWord77]
def child17_25 : List W := [splitWord15, splitWord33, splitWord39, splitWord49, splitWord51, splitWord53, splitWord63, splitWord77]
def child17_26 : List W := [splitWord15, splitWord33, splitWord39, splitWord51, splitWord52, splitWord53, splitWord63, splitWord77]
def child17_27 : List W := [splitWord15, splitWord33, splitWord39, splitWord51, splitWord53, splitWord56, splitWord63, splitWord77]
def child17_28 : List W := [splitWord15, splitWord33, splitWord39, splitWord51, splitWord53, splitWord58, splitWord63, splitWord77]
def child17_29 : List W := [splitWord15, splitWord33, splitWord39, splitWord51, splitWord53, splitWord60, splitWord63, splitWord77]
def child17_30 : List W := [splitWord15, splitWord33, splitWord39, splitWord51, splitWord53, splitWord61, splitWord63, splitWord77]
def child17_31 : List W := [splitWord15, splitWord33, splitWord39, splitWord51, splitWord53, splitWord63, splitWord65, splitWord77]
def child17_32 : List W := [splitWord15, splitWord33, splitWord39, splitWord51, splitWord53, splitWord63, splitWord67, splitWord77]
def child17_33 : List W := [splitWord15, splitWord33, splitWord39, splitWord51, splitWord53, splitWord63, splitWord69, splitWord77]
def child17_34 : List W := [splitWord15, splitWord33, splitWord39, splitWord51, splitWord53, splitWord63, splitWord70, splitWord77]
def child17_35 : List W := [splitWord15, splitWord33, splitWord39, splitWord51, splitWord53, splitWord63, splitWord73, splitWord77]
def child17_36 : List W := [splitWord15, splitWord33, splitWord39, splitWord51, splitWord53, splitWord63, splitWord74, splitWord77]
def child17_37 : List W := [splitWord15, splitWord33, splitWord39, splitWord51, splitWord53, splitWord63, splitWord76, splitWord77]
def child17_38 : List W := [splitWord15, splitWord33, splitWord39, splitWord51, splitWord53, splitWord63, splitWord77]
def child17_39 : List W := [splitWord15, splitWord33, splitWord39, splitWord51, splitWord53, splitWord63, splitWord77, splitWord78]
def child17_40 : List W := [splitWord15, splitWord33, splitWord39, splitWord51, splitWord53, splitWord63, splitWord77, splitWord79]
def child17_41 : List W := [splitWord15, splitWord33, splitWord39, splitWord51, splitWord53, splitWord63, splitWord77, splitWord81]
def child17_42 : List W := [splitWord15, splitWord33, splitWord39, splitWord51, splitWord53, splitWord63, splitWord77, splitWord83]
def child17_43 : List W := [splitWord15, splitWord33, splitWord39, splitWord51, splitWord53, splitWord63, splitWord77, splitWord86]
def child17_44 : List W := [splitWord15, splitWord33, splitWord39, splitWord51, splitWord53, splitWord63, splitWord77, splitWord87]
def child17_45 : List W := [splitWord15, splitWord33, splitWord39, splitWord51, splitWord53, splitWord63, splitWord77, splitWord88]
def child17_46 : List W := [splitWord15, splitWord33, splitWord39, splitWord51, splitWord53, splitWord63, splitWord77, splitWord89]
def child17_47 : List W := [splitWord15, splitWord33, splitWord39, splitWord51, splitWord63, splitWord77, splitWord89]
def childBatch17_0 : List (List W) := [child17_0, child17_1, child17_2, child17_3]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem childCert17_0 : childBatch17_0.all validChild = true := by decide +kernel
def childBatch17_1 : List (List W) := [child17_4, child17_5, child17_6, child17_7]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem childCert17_1 : childBatch17_1.all validChild = true := by decide +kernel
def childBatch17_2 : List (List W) := [child17_8, child17_9, child17_10, child17_11]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem childCert17_2 : childBatch17_2.all validChild = true := by decide +kernel
def childBatch17_3 : List (List W) := [child17_12, child17_13, child17_14, child17_15]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem childCert17_3 : childBatch17_3.all validChild = true := by decide +kernel
def childBatch17_4 : List (List W) := [child17_16, child17_17, child17_18, child17_19]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem childCert17_4 : childBatch17_4.all validChild = true := by decide +kernel
def childBatch17_5 : List (List W) := [child17_20, child17_21, child17_22, child17_23]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem childCert17_5 : childBatch17_5.all validChild = true := by decide +kernel
def childBatch17_6 : List (List W) := [child17_24, child17_25, child17_26, child17_27]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem childCert17_6 : childBatch17_6.all validChild = true := by decide +kernel
def childBatch17_7 : List (List W) := [child17_28, child17_29, child17_30, child17_31]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem childCert17_7 : childBatch17_7.all validChild = true := by decide +kernel
def childBatch17_8 : List (List W) := [child17_32, child17_33, child17_34, child17_35]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem childCert17_8 : childBatch17_8.all validChild = true := by decide +kernel
def childBatch17_9 : List (List W) := [child17_36, child17_37, child17_38, child17_39]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem childCert17_9 : childBatch17_9.all validChild = true := by decide +kernel
def childBatch17_10 : List (List W) := [child17_40, child17_41, child17_42, child17_43]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem childCert17_10 : childBatch17_10.all validChild = true := by decide +kernel
def childBatch17_11 : List (List W) := [child17_44, child17_45, child17_46, child17_47]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem childCert17_11 : childBatch17_11.all validChild = true := by decide +kernel
def childCache17 : List (List W) := childBatch17_0 ++ childBatch17_1 ++ childBatch17_2 ++ childBatch17_3 ++ childBatch17_4 ++ childBatch17_5 ++ childBatch17_6 ++ childBatch17_7 ++ childBatch17_8 ++ childBatch17_9 ++ childBatch17_10 ++ childBatch17_11
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem childCacheCert17 : childCache17.all validChild = true := by
  simp only [childCache17,List.all_append,childCert17_0, childCert17_1, childCert17_2, childCert17_3, childCert17_4, childCert17_5, childCert17_6, childCert17_7, childCert17_8, childCert17_9, childCert17_10, childCert17_11,Bool.true_and]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject17 : probe (splitNext childCache17) (9-front17.length) front17 = false := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live17 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 8 front17.toFinset := by
  intro h
  have yes := probe_complete (k := 7) (extra := 9-front17.length) hg front17 (splitNext childCache17)
    (by decide +kernel) (by decide +kernel) h
    (fun w e hn _ hw => splitNext_complete childCache17 childCacheCert17 hg w e hn hw)
  rw [reject17] at yes
  contradiction

def front18 : List W := [
(0x00000001c35377c2#64 ++ 0xc1a5521ebc1d7b98#64 ++ 0x000000000b713fc8#64 ++ 0xd0a156c6bc193b88#64: BitVec 256),
(0x00000006a3fb9c39#64 ++ 0x3b1ae3c297b3fc6a#64 ++ 0x00000000a25f1829#64 ++ 0x3bd1f3caa1b3f42a#64: BitVec 256),
(0x00000007e050db83#64 ++ 0xedac907c6a0e02f2#64 ++ 0x00000007c000c002#64 ++ 0x270e081842040070#64: BitVec 256),
(0x00000007e3f3df9b#64 ++ 0xffbef17e7faeeefa#64 ++ 0x00000007c1f0cf32#64 ++ 0x7f2e693d76a66cf8#64: BitVec 256),
(0xfffffffb1c2ce87c#64 ++ 0xe4531fa3d15b155f#64 ++ 0xfffffffb0c6eec3e#64 ++ 0xc47233a3915a115b#64: BitVec 256),
(0xfffffffb83a3041b#64 ++ 0x56b26393d7a9ed89#64 ++ 0xffffffff95afc61b#64 ++ 0xc6b282b3d799cd81#64: BitVec 256),
(0xfffffffc3c8c206d#64 ++ 0x5ec9aef7d2f59b2d#64 ++ 0xfffffffc318e00ed#64 ++ 0x588deef753359a0d#64: BitVec 256),
(0xfffffffffc5cfbe7#64 ++ 0xeded9efdea5f13f7#64 ++ 0x00000007fe00f0c3#64 ++ 0xa7cf9c58ca4d0376#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject18 : optimized 8 (9-front18.length) front18 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live18 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 8 front18.toFinset := by
  intro h
  have yes := optimized_complete hg 8 front18 (9-front18.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject18] at yes
  contradiction

def front19 : List W := [
(0x00000001c35377c2#64 ++ 0xc1a5521ebc1d7b98#64 ++ 0x000000000b713fc8#64 ++ 0xd0a156c6bc193b88#64: BitVec 256),
(0x00000006a3fb9c39#64 ++ 0x3b1ae3c297b3fc6a#64 ++ 0x00000000a25f1829#64 ++ 0x3bd1f3caa1b3f42a#64: BitVec 256),
(0x00000007e3f3df9b#64 ++ 0xffbef17e7faeeefa#64 ++ 0x00000007c1f0cf32#64 ++ 0x7f2e693d76a66cf8#64: BitVec 256),
(0x00000007e3f3ffdb#64 ++ 0xffbff37effbffffa#64 ++ 0x00000007cbf1fffa#64 ++ 0xffaf7ffffebf7ff8#64: BitVec 256),
(0xfffffffb1c2ce87c#64 ++ 0xe4531fa3d15b155f#64 ++ 0xfffffffb0c6eec3e#64 ++ 0xc47233a3915a115b#64: BitVec 256),
(0xfffffffb83a3041b#64 ++ 0x56b26393d7a9ed89#64 ++ 0xffffffff95afc61b#64 ++ 0xc6b282b3d799cd81#64: BitVec 256),
(0xfffffffc3c8c206d#64 ++ 0x5ec9aef7d2f59b2d#64 ++ 0xfffffffc318e00ed#64 ++ 0x588deef753359a0d#64: BitVec 256),
(0xfffffffffc5cfbe7#64 ++ 0xeded9efdea5f13f7#64 ++ 0x00000007fe00f0c3#64 ++ 0xa7cf9c58ca4d0376#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject19 : optimized 8 (9-front19.length) front19 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live19 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 8 front19.toFinset := by
  intro h
  have yes := optimized_complete hg 8 front19 (9-front19.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject19] at yes
  contradiction

def front20 : List W := [
(0x00000001c35377c2#64 ++ 0xc1a5521ebc1d7b98#64 ++ 0x000000000b713fc8#64 ++ 0xd0a156c6bc193b88#64: BitVec 256),
(0x00000006a3fb9c39#64 ++ 0x3b1ae3c297b3fc6a#64 ++ 0x00000000a25f1829#64 ++ 0x3bd1f3caa1b3f42a#64: BitVec 256),
(0x00000007e3f3df9b#64 ++ 0xffbef17e7faeeefa#64 ++ 0x00000007c1f0cf32#64 ++ 0x7f2e693d76a66cf8#64: BitVec 256),
(0x00000007e3fbdfbb#64 ++ 0xffbef3feffbffefa#64 ++ 0x00000007e3ffdf3b#64 ++ 0x7ffffbfff7b7fcfa#64: BitVec 256),
(0xfffffffb1c2ce87c#64 ++ 0xe4531fa3d15b155f#64 ++ 0xfffffffb0c6eec3e#64 ++ 0xc47233a3915a115b#64: BitVec 256),
(0xfffffffb83a3041b#64 ++ 0x56b26393d7a9ed89#64 ++ 0xffffffff95afc61b#64 ++ 0xc6b282b3d799cd81#64: BitVec 256),
(0xfffffffc3c8c206d#64 ++ 0x5ec9aef7d2f59b2d#64 ++ 0xfffffffc318e00ed#64 ++ 0x588deef753359a0d#64: BitVec 256),
(0xfffffffffc5cfbe7#64 ++ 0xeded9efdea5f13f7#64 ++ 0x00000007fe00f0c3#64 ++ 0xa7cf9c58ca4d0376#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject20 : optimized 8 (9-front20.length) front20 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live20 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 8 front20.toFinset := by
  intro h
  have yes := optimized_complete hg 8 front20 (9-front20.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject20] at yes
  contradiction

def front21 : List W := [
(0x00000001c35377c2#64 ++ 0xc1a5521ebc1d7b98#64 ++ 0x000000000b713fc8#64 ++ 0xd0a156c6bc193b88#64: BitVec 256),
(0x00000006a3fb9c39#64 ++ 0x3b1ae3c297b3fc6a#64 ++ 0x00000000a25f1829#64 ++ 0x3bd1f3caa1b3f42a#64: BitVec 256),
(0x00000007e3f3df9b#64 ++ 0xffbef17e7faeeefa#64 ++ 0x00000007c1f0cf32#64 ++ 0x7f2e693d76a66cf8#64: BitVec 256),
(0x00000007e3fbfffb#64 ++ 0xfbbff3debfbffffa#64 ++ 0x00000000ab7f3fe9#64 ++ 0xfbf1f7cebdbbffaa#64: BitVec 256),
(0xfffffffb1c2ce87c#64 ++ 0xe4531fa3d15b155f#64 ++ 0xfffffffb0c6eec3e#64 ++ 0xc47233a3915a115b#64: BitVec 256),
(0xfffffffb83a3041b#64 ++ 0x56b26393d7a9ed89#64 ++ 0xffffffff95afc61b#64 ++ 0xc6b282b3d799cd81#64: BitVec 256),
(0xfffffffc3c8c206d#64 ++ 0x5ec9aef7d2f59b2d#64 ++ 0xfffffffc318e00ed#64 ++ 0x588deef753359a0d#64: BitVec 256),
(0xfffffffffc5cfbe7#64 ++ 0xeded9efdea5f13f7#64 ++ 0x00000007fe00f0c3#64 ++ 0xa7cf9c58ca4d0376#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject21 : optimized 8 (9-front21.length) front21 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live21 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 8 front21.toFinset := by
  intro h
  have yes := optimized_complete hg 8 front21 (9-front21.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject21] at yes
  contradiction

def front22 : List W := [
(0x00000001c35377c2#64 ++ 0xc1a5521ebc1d7b98#64 ++ 0x000000000b713fc8#64 ++ 0xd0a156c6bc193b88#64: BitVec 256),
(0x00000006a3fb9c39#64 ++ 0x3b1ae3c297b3fc6a#64 ++ 0x00000000a25f1829#64 ++ 0x3bd1f3caa1b3f42a#64: BitVec 256),
(0x00000007e3f3df9b#64 ++ 0xffbef17e7faeeefa#64 ++ 0x00000007c1f0cf32#64 ++ 0x7f2e693d76a66cf8#64: BitVec 256),
(0xfffffff800800009#64 ++ 0x56802293d2a18909#64 ++ 0xfffffffc118e0009#64 ++ 0x408082b353118801#64: BitVec 256),
(0xfffffffb1c2ce87c#64 ++ 0xe4531fa3d15b155f#64 ++ 0xfffffffb0c6eec3e#64 ++ 0xc47233a3915a115b#64: BitVec 256),
(0xfffffffb83a3041b#64 ++ 0x56b26393d7a9ed89#64 ++ 0xffffffff95afc61b#64 ++ 0xc6b282b3d799cd81#64: BitVec 256),
(0xfffffffc3c8c206d#64 ++ 0x5ec9aef7d2f59b2d#64 ++ 0xfffffffc318e00ed#64 ++ 0x588deef753359a0d#64: BitVec 256),
(0xfffffffffc5cfbe7#64 ++ 0xeded9efdea5f13f7#64 ++ 0x00000007fe00f0c3#64 ++ 0xa7cf9c58ca4d0376#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject22 : optimized 8 (9-front22.length) front22 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live22 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 8 front22.toFinset := by
  intro h
  have yes := optimized_complete hg 8 front22 (9-front22.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject22] at yes
  contradiction

def front23 : List W := [
(0x00000001c35377c2#64 ++ 0xc1a5521ebc1d7b98#64 ++ 0x000000000b713fc8#64 ++ 0xd0a156c6bc193b88#64: BitVec 256),
(0x00000006a3fb9c39#64 ++ 0x3b1ae3c297b3fc6a#64 ++ 0x00000000a25f1829#64 ++ 0x3bd1f3caa1b3f42a#64: BitVec 256),
(0x00000007e3f3df9b#64 ++ 0xffbef17e7faeeefa#64 ++ 0x00000007c1f0cf32#64 ++ 0x7f2e693d76a66cf8#64: BitVec 256),
(0xfffffff81c0c206c#64 ++ 0x44410ea3d051110d#64 ++ 0xfffffff8000e002c#64 ++ 0x400022a311101009#64: BitVec 256),
(0xfffffffb1c2ce87c#64 ++ 0xe4531fa3d15b155f#64 ++ 0xfffffffb0c6eec3e#64 ++ 0xc47233a3915a115b#64: BitVec 256),
(0xfffffffb83a3041b#64 ++ 0x56b26393d7a9ed89#64 ++ 0xffffffff95afc61b#64 ++ 0xc6b282b3d799cd81#64: BitVec 256),
(0xfffffffc3c8c206d#64 ++ 0x5ec9aef7d2f59b2d#64 ++ 0xfffffffc318e00ed#64 ++ 0x588deef753359a0d#64: BitVec 256),
(0xfffffffffc5cfbe7#64 ++ 0xeded9efdea5f13f7#64 ++ 0x00000007fe00f0c3#64 ++ 0xa7cf9c58ca4d0376#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject23 : optimized 8 (9-front23.length) front23 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live23 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 8 front23.toFinset := by
  intro h
  have yes := optimized_complete hg 8 front23 (9-front23.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject23] at yes
  contradiction

def front24 : List W := [
(0x00000001c35377c2#64 ++ 0xc1a5521ebc1d7b98#64 ++ 0x000000000b713fc8#64 ++ 0xd0a156c6bc193b88#64: BitVec 256),
(0x00000006a3fb9c39#64 ++ 0x3b1ae3c297b3fc6a#64 ++ 0x00000000a25f1829#64 ++ 0x3bd1f3caa1b3f42a#64: BitVec 256),
(0x00000007e3f3df9b#64 ++ 0xffbef17e7faeeefa#64 ++ 0x00000007c1f0cf32#64 ++ 0x7f2e693d76a66cf8#64: BitVec 256),
(0xfffffffb00200018#64 ++ 0x44120383d1090509#64 ++ 0xfffffffb042ec41a#64 ++ 0xc43202a391180101#64: BitVec 256),
(0xfffffffb1c2ce87c#64 ++ 0xe4531fa3d15b155f#64 ++ 0xfffffffb0c6eec3e#64 ++ 0xc47233a3915a115b#64: BitVec 256),
(0xfffffffb83a3041b#64 ++ 0x56b26393d7a9ed89#64 ++ 0xffffffff95afc61b#64 ++ 0xc6b282b3d799cd81#64: BitVec 256),
(0xfffffffc3c8c206d#64 ++ 0x5ec9aef7d2f59b2d#64 ++ 0xfffffffc318e00ed#64 ++ 0x588deef753359a0d#64: BitVec 256),
(0xfffffffffc5cfbe7#64 ++ 0xeded9efdea5f13f7#64 ++ 0x00000007fe00f0c3#64 ++ 0xa7cf9c58ca4d0376#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject24 : optimized 8 (9-front24.length) front24 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live24 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 8 front24.toFinset := by
  intro h
  have yes := optimized_complete hg 8 front24 (9-front24.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject24] at yes
  contradiction

def front25 : List W := [
(0x00000001c35377c2#64 ++ 0xc1a5521ebc1d7b98#64 ++ 0x000000000b713fc8#64 ++ 0xd0a156c6bc193b88#64: BitVec 256),
(0x00000006a3fb9c39#64 ++ 0x3b1ae3c297b3fc6a#64 ++ 0x00000000a25f1829#64 ++ 0x3bd1f3caa1b3f42a#64: BitVec 256),
(0x00000007e3f3df9b#64 ++ 0xffbef17e7faeeefa#64 ++ 0x00000007c1f0cf32#64 ++ 0x7f2e693d76a66cf8#64: BitVec 256),
(0xfffffffb1c0ce864#64 ++ 0xe4411ea1c05b1157#64 ++ 0x000000030c00e002#64 ++ 0x8442100080480152#64: BitVec 256),
(0xfffffffb1c2ce87c#64 ++ 0xe4531fa3d15b155f#64 ++ 0xfffffffb0c6eec3e#64 ++ 0xc47233a3915a115b#64: BitVec 256),
(0xfffffffb83a3041b#64 ++ 0x56b26393d7a9ed89#64 ++ 0xffffffff95afc61b#64 ++ 0xc6b282b3d799cd81#64: BitVec 256),
(0xfffffffc3c8c206d#64 ++ 0x5ec9aef7d2f59b2d#64 ++ 0xfffffffc318e00ed#64 ++ 0x588deef753359a0d#64: BitVec 256),
(0xfffffffffc5cfbe7#64 ++ 0xeded9efdea5f13f7#64 ++ 0x00000007fe00f0c3#64 ++ 0xa7cf9c58ca4d0376#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject25 : optimized 8 (9-front25.length) front25 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live25 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 8 front25.toFinset := by
  intro h
  have yes := optimized_complete hg 8 front25 (9-front25.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject25] at yes
  contradiction

def front26 : List W := [
(0x00000001c35377c2#64 ++ 0xc1a5521ebc1d7b98#64 ++ 0x000000000b713fc8#64 ++ 0xd0a156c6bc193b88#64: BitVec 256),
(0x00000006a3fb9c39#64 ++ 0x3b1ae3c297b3fc6a#64 ++ 0x00000000a25f1829#64 ++ 0x3bd1f3caa1b3f42a#64: BitVec 256),
(0x00000007e3f3df9b#64 ++ 0xffbef17e7faeeefa#64 ++ 0x00000007c1f0cf32#64 ++ 0x7f2e693d76a66cf8#64: BitVec 256),
(0xfffffffb1c2ce87c#64 ++ 0xe4531fa3d15b155f#64 ++ 0xfffffffb0c6eec3e#64 ++ 0xc47233a3915a115b#64: BitVec 256),
(0xfffffffb80000003#64 ++ 0x44a00291c2090181#64 ++ 0x000000079400c003#64 ++ 0x86828010c2090100#64: BitVec 256),
(0xfffffffb83a3041b#64 ++ 0x56b26393d7a9ed89#64 ++ 0xffffffff95afc61b#64 ++ 0xc6b282b3d799cd81#64: BitVec 256),
(0xfffffffc3c8c206d#64 ++ 0x5ec9aef7d2f59b2d#64 ++ 0xfffffffc318e00ed#64 ++ 0x588deef753359a0d#64: BitVec 256),
(0xfffffffffc5cfbe7#64 ++ 0xeded9efdea5f13f7#64 ++ 0x00000007fe00f0c3#64 ++ 0xa7cf9c58ca4d0376#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject26 : optimized 8 (9-front26.length) front26 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live26 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 8 front26.toFinset := by
  intro h
  have yes := optimized_complete hg 8 front26 (9-front26.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject26] at yes
  contradiction

def front27 : List W := [
(0x00000001c35377c2#64 ++ 0xc1a5521ebc1d7b98#64 ++ 0x000000000b713fc8#64 ++ 0xd0a156c6bc193b88#64: BitVec 256),
(0x00000006a3fb9c39#64 ++ 0x3b1ae3c297b3fc6a#64 ++ 0x00000000a25f1829#64 ++ 0x3bd1f3caa1b3f42a#64: BitVec 256),
(0x00000007e3f3df9b#64 ++ 0xffbef17e7faeeefa#64 ++ 0x00000007c1f0cf32#64 ++ 0x7f2e693d76a66cf8#64: BitVec 256),
(0xfffffffb1c2ce87c#64 ++ 0xe4531fa3d15b155f#64 ++ 0xfffffffb0c6eec3e#64 ++ 0xc47233a3915a115b#64: BitVec 256),
(0xfffffffb83a3041b#64 ++ 0x56b26393d7a9ed89#64 ++ 0xffffffff95afc61b#64 ++ 0xc6b282b3d799cd81#64: BitVec 256),
(0xfffffffb9fafec7f#64 ++ 0xf6f37fb3d7fbfddf#64 ++ 0xffffffff9defee3f#64 ++ 0xc6f2b3b3d7dbdddb#64: BitVec 256),
(0xfffffffc3c8c206d#64 ++ 0x5ec9aef7d2f59b2d#64 ++ 0xfffffffc318e00ed#64 ++ 0x588deef753359a0d#64: BitVec 256),
(0xfffffffffc5cfbe7#64 ++ 0xeded9efdea5f13f7#64 ++ 0x00000007fe00f0c3#64 ++ 0xa7cf9c58ca4d0376#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject27 : optimized 8 (9-front27.length) front27 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live27 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 8 front27.toFinset := by
  intro h
  have yes := optimized_complete hg 8 front27 (9-front27.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject27] at yes
  contradiction

def front28 : List W := [
(0x00000001c35377c2#64 ++ 0xc1a5521ebc1d7b98#64 ++ 0x000000000b713fc8#64 ++ 0xd0a156c6bc193b88#64: BitVec 256),
(0x00000006a3fb9c39#64 ++ 0x3b1ae3c297b3fc6a#64 ++ 0x00000000a25f1829#64 ++ 0x3bd1f3caa1b3f42a#64: BitVec 256),
(0x00000007e3f3df9b#64 ++ 0xffbef17e7faeeefa#64 ++ 0x00000007c1f0cf32#64 ++ 0x7f2e693d76a66cf8#64: BitVec 256),
(0xfffffffb1c2ce87c#64 ++ 0xe4531fa3d15b155f#64 ++ 0xfffffffb0c6eec3e#64 ++ 0xc47233a3915a115b#64: BitVec 256),
(0xfffffffb83a3041b#64 ++ 0x56b26393d7a9ed89#64 ++ 0xffffffff95afc61b#64 ++ 0xc6b282b3d799cd81#64: BitVec 256),
(0xfffffffbc3f377db#64 ++ 0xd7b7739fffbdff99#64 ++ 0xffffffff9fffffdb#64 ++ 0xd6b3d6f7ff99ff89#64: BitVec 256),
(0xfffffffc3c8c206d#64 ++ 0x5ec9aef7d2f59b2d#64 ++ 0xfffffffc318e00ed#64 ++ 0x588deef753359a0d#64: BitVec 256),
(0xfffffffffc5cfbe7#64 ++ 0xeded9efdea5f13f7#64 ++ 0x00000007fe00f0c3#64 ++ 0xa7cf9c58ca4d0376#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject28 : optimized 8 (9-front28.length) front28 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live28 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 8 front28.toFinset := by
  intro h
  have yes := optimized_complete hg 8 front28 (9-front28.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject28] at yes
  contradiction

def front29 : List W := [
(0x00000001c35377c2#64 ++ 0xc1a5521ebc1d7b98#64 ++ 0x000000000b713fc8#64 ++ 0xd0a156c6bc193b88#64: BitVec 256),
(0x00000006a3fb9c39#64 ++ 0x3b1ae3c297b3fc6a#64 ++ 0x00000000a25f1829#64 ++ 0x3bd1f3caa1b3f42a#64: BitVec 256),
(0x00000007e3f3df9b#64 ++ 0xffbef17e7faeeefa#64 ++ 0x00000007c1f0cf32#64 ++ 0x7f2e693d76a66cf8#64: BitVec 256),
(0xfffffffb1c2ce87c#64 ++ 0xe4531fa3d15b155f#64 ++ 0xfffffffb0c6eec3e#64 ++ 0xc47233a3915a115b#64: BitVec 256),
(0xfffffffb83a3041b#64 ++ 0x56b26393d7a9ed89#64 ++ 0xffffffff95afc61b#64 ++ 0xc6b282b3d799cd81#64: BitVec 256),
(0xfffffffbdf7ffffe#64 ++ 0xe5f75fbffd5f7fdf#64 ++ 0xfffffffb0f7ffffe#64 ++ 0xd4f377e7bd5b3bdb#64: BitVec 256),
(0xfffffffc3c8c206d#64 ++ 0x5ec9aef7d2f59b2d#64 ++ 0xfffffffc318e00ed#64 ++ 0x588deef753359a0d#64: BitVec 256),
(0xfffffffffc5cfbe7#64 ++ 0xeded9efdea5f13f7#64 ++ 0x00000007fe00f0c3#64 ++ 0xa7cf9c58ca4d0376#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject29 : optimized 8 (9-front29.length) front29 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live29 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 8 front29.toFinset := by
  intro h
  have yes := optimized_complete hg 8 front29 (9-front29.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject29] at yes
  contradiction

def front30 : List W := [
(0x00000001c35377c2#64 ++ 0xc1a5521ebc1d7b98#64 ++ 0x000000000b713fc8#64 ++ 0xd0a156c6bc193b88#64: BitVec 256),
(0x00000006a3fb9c39#64 ++ 0x3b1ae3c297b3fc6a#64 ++ 0x00000000a25f1829#64 ++ 0x3bd1f3caa1b3f42a#64: BitVec 256),
(0x00000007e3f3df9b#64 ++ 0xffbef17e7faeeefa#64 ++ 0x00000007c1f0cf32#64 ++ 0x7f2e693d76a66cf8#64: BitVec 256),
(0xfffffffb1c2ce87c#64 ++ 0xe4531fa3d15b155f#64 ++ 0xfffffffb0c6eec3e#64 ++ 0xc47233a3915a115b#64: BitVec 256),
(0xfffffffb83a3041b#64 ++ 0x56b26393d7a9ed89#64 ++ 0xffffffff95afc61b#64 ++ 0xc6b282b3d799cd81#64: BitVec 256),
(0xfffffffc3c0c2065#64 ++ 0x4cc98ef5c2551325#64 ++ 0x00000004300000c1#64 ++ 0x008d8c5042050204#64: BitVec 256),
(0xfffffffc3c8c206d#64 ++ 0x5ec9aef7d2f59b2d#64 ++ 0xfffffffc318e00ed#64 ++ 0x588deef753359a0d#64: BitVec 256),
(0xfffffffffc5cfbe7#64 ++ 0xeded9efdea5f13f7#64 ++ 0x00000007fe00f0c3#64 ++ 0xa7cf9c58ca4d0376#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject30 : optimized 8 (9-front30.length) front30 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live30 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 8 front30.toFinset := by
  intro h
  have yes := optimized_complete hg 8 front30 (9-front30.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject30] at yes
  contradiction

def front31 : List W := [
(0x00000001c35377c2#64 ++ 0xc1a5521ebc1d7b98#64 ++ 0x000000000b713fc8#64 ++ 0xd0a156c6bc193b88#64: BitVec 256),
(0x00000006a3fb9c39#64 ++ 0x3b1ae3c297b3fc6a#64 ++ 0x00000000a25f1829#64 ++ 0x3bd1f3caa1b3f42a#64: BitVec 256),
(0x00000007e3f3df9b#64 ++ 0xffbef17e7faeeefa#64 ++ 0x00000007c1f0cf32#64 ++ 0x7f2e693d76a66cf8#64: BitVec 256),
(0xfffffffb1c2ce87c#64 ++ 0xe4531fa3d15b155f#64 ++ 0xfffffffb0c6eec3e#64 ++ 0xc47233a3915a115b#64: BitVec 256),
(0xfffffffb83a3041b#64 ++ 0x56b26393d7a9ed89#64 ++ 0xffffffff95afc61b#64 ++ 0xc6b282b3d799cd81#64: BitVec 256),
(0xfffffffc3c8c206d#64 ++ 0x5ec9aef7d2f59b2d#64 ++ 0xfffffffc318e00ed#64 ++ 0x588deef753359a0d#64: BitVec 256),
(0xfffffffdffdf77ef#64 ++ 0xdfedfefffefdfbbd#64 ++ 0xfffffffc3bff3fed#64 ++ 0xd8adfef7ff3dbb8d#64: BitVec 256),
(0xfffffffffc5cfbe7#64 ++ 0xeded9efdea5f13f7#64 ++ 0x00000007fe00f0c3#64 ++ 0xa7cf9c58ca4d0376#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject31 : optimized 8 (9-front31.length) front31 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live31 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 8 front31.toFinset := by
  intro h
  have yes := optimized_complete hg 8 front31 (9-front31.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject31] at yes
  contradiction

def front32 : List W := [
(0x00000001c35377c2#64 ++ 0xc1a5521ebc1d7b98#64 ++ 0x000000000b713fc8#64 ++ 0xd0a156c6bc193b88#64: BitVec 256),
(0x00000006a3fb9c39#64 ++ 0x3b1ae3c297b3fc6a#64 ++ 0x00000000a25f1829#64 ++ 0x3bd1f3caa1b3f42a#64: BitVec 256),
(0x00000007e3f3df9b#64 ++ 0xffbef17e7faeeefa#64 ++ 0x00000007c1f0cf32#64 ++ 0x7f2e693d76a66cf8#64: BitVec 256),
(0xfffffffb1c2ce87c#64 ++ 0xe4531fa3d15b155f#64 ++ 0xfffffffb0c6eec3e#64 ++ 0xc47233a3915a115b#64: BitVec 256),
(0xfffffffb83a3041b#64 ++ 0x56b26393d7a9ed89#64 ++ 0xffffffff95afc61b#64 ++ 0xc6b282b3d799cd81#64: BitVec 256),
(0xfffffffc3c8c206d#64 ++ 0x5ec9aef7d2f59b2d#64 ++ 0xfffffffc318e00ed#64 ++ 0x588deef753359a0d#64: BitVec 256),
(0xfffffffebfffbc7d#64 ++ 0x7fdbeff7d7f7ff6f#64 ++ 0xfffffffcb3df18ed#64 ++ 0x7bddfffff3b7fe2f#64: BitVec 256),
(0xfffffffffc5cfbe7#64 ++ 0xeded9efdea5f13f7#64 ++ 0x00000007fe00f0c3#64 ++ 0xa7cf9c58ca4d0376#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject32 : optimized 8 (9-front32.length) front32 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live32 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 8 front32.toFinset := by
  intro h
  have yes := optimized_complete hg 8 front32 (9-front32.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject32] at yes
  contradiction

def front33 : List W := [
(0x00000001c35377c2#64 ++ 0xc1a5521ebc1d7b98#64 ++ 0x000000000b713fc8#64 ++ 0xd0a156c6bc193b88#64: BitVec 256),
(0x00000006a3fb9c39#64 ++ 0x3b1ae3c297b3fc6a#64 ++ 0x00000000a25f1829#64 ++ 0x3bd1f3caa1b3f42a#64: BitVec 256),
(0x00000007e3f3df9b#64 ++ 0xffbef17e7faeeefa#64 ++ 0x00000007c1f0cf32#64 ++ 0x7f2e693d76a66cf8#64: BitVec 256),
(0xfffffffb1c2ce87c#64 ++ 0xe4531fa3d15b155f#64 ++ 0xfffffffb0c6eec3e#64 ++ 0xc47233a3915a115b#64: BitVec 256),
(0xfffffffb83a3041b#64 ++ 0x56b26393d7a9ed89#64 ++ 0xffffffff95afc61b#64 ++ 0xc6b282b3d799cd81#64: BitVec 256),
(0xfffffffc3c8c206d#64 ++ 0x5ec9aef7d2f59b2d#64 ++ 0xfffffffc318e00ed#64 ++ 0x588deef753359a0d#64: BitVec 256),
(0xffffffff3cace87d#64 ++ 0xfedbbff7d3ff9f7f#64 ++ 0xffffffff3deeecff#64 ++ 0xdcfffff7d37f9b5f#64: BitVec 256),
(0xfffffffffc5cfbe7#64 ++ 0xeded9efdea5f13f7#64 ++ 0x00000007fe00f0c3#64 ++ 0xa7cf9c58ca4d0376#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject33 : optimized 8 (9-front33.length) front33 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live33 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 8 front33.toFinset := by
  intro h
  have yes := optimized_complete hg 8 front33 (9-front33.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject33] at yes
  contradiction

def front34 : List W := [
(0x00000001c35377c2#64 ++ 0xc1a5521ebc1d7b98#64 ++ 0x000000000b713fc8#64 ++ 0xd0a156c6bc193b88#64: BitVec 256),
(0x00000006a3fb9c39#64 ++ 0x3b1ae3c297b3fc6a#64 ++ 0x00000000a25f1829#64 ++ 0x3bd1f3caa1b3f42a#64: BitVec 256),
(0x00000007e3f3df9b#64 ++ 0xffbef17e7faeeefa#64 ++ 0x00000007c1f0cf32#64 ++ 0x7f2e693d76a66cf8#64: BitVec 256),
(0xfffffffb1c2ce87c#64 ++ 0xe4531fa3d15b155f#64 ++ 0xfffffffb0c6eec3e#64 ++ 0xc47233a3915a115b#64: BitVec 256),
(0xfffffffb83a3041b#64 ++ 0x56b26393d7a9ed89#64 ++ 0xffffffff95afc61b#64 ++ 0xc6b282b3d799cd81#64: BitVec 256),
(0xfffffffc3c8c206d#64 ++ 0x5ec9aef7d2f59b2d#64 ++ 0xfffffffc318e00ed#64 ++ 0x588deef753359a0d#64: BitVec 256),
(0xffffffffa3fb9c3b#64 ++ 0x7fbae3d3d7bbfdeb#64 ++ 0xffffffffb7ffde3b#64 ++ 0xfff3f3fbf7bbfdab#64: BitVec 256),
(0xfffffffffc5cfbe7#64 ++ 0xeded9efdea5f13f7#64 ++ 0x00000007fe00f0c3#64 ++ 0xa7cf9c58ca4d0376#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject34 : optimized 8 (9-front34.length) front34 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live34 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 8 front34.toFinset := by
  intro h
  have yes := optimized_complete hg 8 front34 (9-front34.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject34] at yes
  contradiction

def front35 : List W := [
(0x00000001c35377c2#64 ++ 0xc1a5521ebc1d7b98#64 ++ 0x000000000b713fc8#64 ++ 0xd0a156c6bc193b88#64: BitVec 256),
(0x00000006a3fb9c39#64 ++ 0x3b1ae3c297b3fc6a#64 ++ 0x00000000a25f1829#64 ++ 0x3bd1f3caa1b3f42a#64: BitVec 256),
(0x00000007e3f3df9b#64 ++ 0xffbef17e7faeeefa#64 ++ 0x00000007c1f0cf32#64 ++ 0x7f2e693d76a66cf8#64: BitVec 256),
(0xfffffffb1c2ce87c#64 ++ 0xe4531fa3d15b155f#64 ++ 0xfffffffb0c6eec3e#64 ++ 0xc47233a3915a115b#64: BitVec 256),
(0xfffffffb83a3041b#64 ++ 0x56b26393d7a9ed89#64 ++ 0xffffffff95afc61b#64 ++ 0xc6b282b3d799cd81#64: BitVec 256),
(0xfffffffc3c8c206d#64 ++ 0x5ec9aef7d2f59b2d#64 ++ 0xfffffffc318e00ed#64 ++ 0x588deef753359a0d#64: BitVec 256),
(0xffffffffbfaf247f#64 ++ 0x5efbeff7d7fdffad#64 ++ 0xffffffffb5afc6ff#64 ++ 0xdebfeef7d7bddf8d#64: BitVec 256),
(0xfffffffffc5cfbe7#64 ++ 0xeded9efdea5f13f7#64 ++ 0x00000007fe00f0c3#64 ++ 0xa7cf9c58ca4d0376#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject35 : optimized 8 (9-front35.length) front35 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live35 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 8 front35.toFinset := by
  intro h
  have yes := optimized_complete hg 8 front35 (9-front35.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject35] at yes
  contradiction

def front36 : List W := [
(0x00000001c35377c2#64 ++ 0xc1a5521ebc1d7b98#64 ++ 0x000000000b713fc8#64 ++ 0xd0a156c6bc193b88#64: BitVec 256),
(0x00000006a3fb9c39#64 ++ 0x3b1ae3c297b3fc6a#64 ++ 0x00000000a25f1829#64 ++ 0x3bd1f3caa1b3f42a#64: BitVec 256),
(0x00000007e3f3df9b#64 ++ 0xffbef17e7faeeefa#64 ++ 0x00000007c1f0cf32#64 ++ 0x7f2e693d76a66cf8#64: BitVec 256),
(0xfffffffb1c2ce87c#64 ++ 0xe4531fa3d15b155f#64 ++ 0xfffffffb0c6eec3e#64 ++ 0xc47233a3915a115b#64: BitVec 256),
(0xfffffffb83a3041b#64 ++ 0x56b26393d7a9ed89#64 ++ 0xffffffff95afc61b#64 ++ 0xc6b282b3d799cd81#64: BitVec 256),
(0xfffffffc3c8c206d#64 ++ 0x5ec9aef7d2f59b2d#64 ++ 0xfffffffc318e00ed#64 ++ 0x588deef753359a0d#64: BitVec 256),
(0xffffffffbffffc7d#64 ++ 0xff5bffe3d7fbfd7f#64 ++ 0xfffffffbae7ffc3f#64 ++ 0xfff3f3ebb1fbf57b#64: BitVec 256),
(0xfffffffffc5cfbe7#64 ++ 0xeded9efdea5f13f7#64 ++ 0x00000007fe00f0c3#64 ++ 0xa7cf9c58ca4d0376#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject36 : optimized 8 (9-front36.length) front36 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live36 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 8 front36.toFinset := by
  intro h
  have yes := optimized_complete hg 8 front36 (9-front36.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject36] at yes
  contradiction

def front37 : List W := [
(0x00000001c35377c2#64 ++ 0xc1a5521ebc1d7b98#64 ++ 0x000000000b713fc8#64 ++ 0xd0a156c6bc193b88#64: BitVec 256),
(0x00000006a3fb9c39#64 ++ 0x3b1ae3c297b3fc6a#64 ++ 0x00000000a25f1829#64 ++ 0x3bd1f3caa1b3f42a#64: BitVec 256),
(0x00000007e3f3df9b#64 ++ 0xffbef17e7faeeefa#64 ++ 0x00000007c1f0cf32#64 ++ 0x7f2e693d76a66cf8#64: BitVec 256),
(0xfffffffb1c2ce87c#64 ++ 0xe4531fa3d15b155f#64 ++ 0xfffffffb0c6eec3e#64 ++ 0xc47233a3915a115b#64: BitVec 256),
(0xfffffffb83a3041b#64 ++ 0x56b26393d7a9ed89#64 ++ 0xffffffff95afc61b#64 ++ 0xc6b282b3d799cd81#64: BitVec 256),
(0xfffffffc3c8c206d#64 ++ 0x5ec9aef7d2f59b2d#64 ++ 0xfffffffc318e00ed#64 ++ 0x588deef753359a0d#64: BitVec 256),
(0xffffffffe3f3df9b#64 ++ 0xffbef3ffffafeffb#64 ++ 0xffffffffd5ffcf3b#64 ++ 0xffbeebbff7bfedf9#64: BitVec 256),
(0xfffffffffc5cfbe7#64 ++ 0xeded9efdea5f13f7#64 ++ 0x00000007fe00f0c3#64 ++ 0xa7cf9c58ca4d0376#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject37 : optimized 8 (9-front37.length) front37 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live37 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 8 front37.toFinset := by
  intro h
  have yes := optimized_complete hg 8 front37 (9-front37.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject37] at yes
  contradiction

def front38 : List W := [
(0x00000001c35377c2#64 ++ 0xc1a5521ebc1d7b98#64 ++ 0x000000000b713fc8#64 ++ 0xd0a156c6bc193b88#64: BitVec 256),
(0x00000006a3fb9c39#64 ++ 0x3b1ae3c297b3fc6a#64 ++ 0x00000000a25f1829#64 ++ 0x3bd1f3caa1b3f42a#64: BitVec 256),
(0x00000007e3f3df9b#64 ++ 0xffbef17e7faeeefa#64 ++ 0x00000007c1f0cf32#64 ++ 0x7f2e693d76a66cf8#64: BitVec 256),
(0xfffffffb1c2ce87c#64 ++ 0xe4531fa3d15b155f#64 ++ 0xfffffffb0c6eec3e#64 ++ 0xc47233a3915a115b#64: BitVec 256),
(0xfffffffb83a3041b#64 ++ 0x56b26393d7a9ed89#64 ++ 0xffffffff95afc61b#64 ++ 0xc6b282b3d799cd81#64: BitVec 256),
(0xfffffffc3c8c206d#64 ++ 0x5ec9aef7d2f59b2d#64 ++ 0xfffffffc318e00ed#64 ++ 0x588deef753359a0d#64: BitVec 256),
(0xfffffffffc5cfbe7#64 ++ 0xeded9efdea5f13f7#64 ++ 0x00000007fe00f0c3#64 ++ 0xa7cf9c58ca4d0376#64: BitVec 256),
(0xfffffffffc7cfbff#64 ++ 0xedff9ffffb5f17ff#64 ++ 0xfffffffffe6efcff#64 ++ 0xe7ffbffbdb5f137f#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject38 : optimized 8 (9-front38.length) front38 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live38 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 8 front38.toFinset := by
  intro h
  have yes := optimized_complete hg 8 front38 (9-front38.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject38] at yes
  contradiction

def front39 : List W := [
(0x00000001c35377c2#64 ++ 0xc1a5521ebc1d7b98#64 ++ 0x000000000b713fc8#64 ++ 0xd0a156c6bc193b88#64: BitVec 256),
(0x00000006a3fb9c39#64 ++ 0x3b1ae3c297b3fc6a#64 ++ 0x00000000a25f1829#64 ++ 0x3bd1f3caa1b3f42a#64: BitVec 256),
(0x00000007e3f3df9b#64 ++ 0xffbef17e7faeeefa#64 ++ 0x00000007c1f0cf32#64 ++ 0x7f2e693d76a66cf8#64: BitVec 256),
(0xfffffffb1c2ce87c#64 ++ 0xe4531fa3d15b155f#64 ++ 0xfffffffb0c6eec3e#64 ++ 0xc47233a3915a115b#64: BitVec 256),
(0xfffffffb83a3041b#64 ++ 0x56b26393d7a9ed89#64 ++ 0xffffffff95afc61b#64 ++ 0xc6b282b3d799cd81#64: BitVec 256),
(0xfffffffc3c8c206d#64 ++ 0x5ec9aef7d2f59b2d#64 ++ 0xfffffffc318e00ed#64 ++ 0x588deef753359a0d#64: BitVec 256),
(0xfffffffffc5cfbe7#64 ++ 0xeded9efdea5f13f7#64 ++ 0x00000007fe00f0c3#64 ++ 0xa7cf9c58ca4d0376#64: BitVec 256),
(0xfffffffffcdcfbef#64 ++ 0xffedbefffaff9bff#64 ++ 0xffffffffff8ef0ef#64 ++ 0xffcffeffdb7d9b7f#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject39 : optimized 8 (9-front39.length) front39 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live39 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 8 front39.toFinset := by
  intro h
  have yes := optimized_complete hg 8 front39 (9-front39.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject39] at yes
  contradiction

def front40 : List W := [
(0x00000001c35377c2#64 ++ 0xc1a5521ebc1d7b98#64 ++ 0x000000000b713fc8#64 ++ 0xd0a156c6bc193b88#64: BitVec 256),
(0x00000006a3fb9c39#64 ++ 0x3b1ae3c297b3fc6a#64 ++ 0x00000000a25f1829#64 ++ 0x3bd1f3caa1b3f42a#64: BitVec 256),
(0x00000007e3f3df9b#64 ++ 0xffbef17e7faeeefa#64 ++ 0x00000007c1f0cf32#64 ++ 0x7f2e693d76a66cf8#64: BitVec 256),
(0xfffffffb1c2ce87c#64 ++ 0xe4531fa3d15b155f#64 ++ 0xfffffffb0c6eec3e#64 ++ 0xc47233a3915a115b#64: BitVec 256),
(0xfffffffb83a3041b#64 ++ 0x56b26393d7a9ed89#64 ++ 0xffffffff95afc61b#64 ++ 0xc6b282b3d799cd81#64: BitVec 256),
(0xfffffffc3c8c206d#64 ++ 0x5ec9aef7d2f59b2d#64 ++ 0xfffffffc318e00ed#64 ++ 0x588deef753359a0d#64: BitVec 256),
(0xfffffffffc5cfbe7#64 ++ 0xeded9efdea5f13f7#64 ++ 0x00000007fe00f0c3#64 ++ 0xa7cf9c58ca4d0376#64: BitVec 256),
(0xffffffffff5fffe7#64 ++ 0xededdefffe5f7bff#64 ++ 0x00000007ff71ffcb#64 ++ 0xf7efdedefe5d3bfe#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject40 : optimized 8 (9-front40.length) front40 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live40 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 8 front40.toFinset := by
  intro h
  have yes := optimized_complete hg 8 front40 (9-front40.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject40] at yes
  contradiction

def front41 : List W := [
(0x00000001c35377c2#64 ++ 0xc1a5521ebc1d7b98#64 ++ 0x000000000b713fc8#64 ++ 0xd0a156c6bc193b88#64: BitVec 256),
(0x00000006a3fb9c39#64 ++ 0x3b1ae3c297b3fc6a#64 ++ 0x00000000a25f1829#64 ++ 0x3bd1f3caa1b3f42a#64: BitVec 256),
(0x00000007e3f3df9b#64 ++ 0xffbef17e7faeeefa#64 ++ 0x00000007c1f0cf32#64 ++ 0x7f2e693d76a66cf8#64: BitVec 256),
(0xfffffffb1c2ce87c#64 ++ 0xe4531fa3d15b155f#64 ++ 0xfffffffb0c6eec3e#64 ++ 0xc47233a3915a115b#64: BitVec 256),
(0xfffffffb83a3041b#64 ++ 0x56b26393d7a9ed89#64 ++ 0xffffffff95afc61b#64 ++ 0xc6b282b3d799cd81#64: BitVec 256),
(0xfffffffc3c8c206d#64 ++ 0x5ec9aef7d2f59b2d#64 ++ 0xfffffffc318e00ed#64 ++ 0x588deef753359a0d#64: BitVec 256),
(0xfffffffffc5cfbe7#64 ++ 0xeded9efdea5f13f7#64 ++ 0x00000007fe00f0c3#64 ++ 0xa7cf9c58ca4d0376#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xffffffffffffffff#64 ++ 0x00000007fe5ff8eb#64 ++ 0xbfdfffdaebfff77e#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject41 : optimized 8 (9-front41.length) front41 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live41 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 8 front41.toFinset := by
  intro h
  have yes := optimized_complete hg 8 front41 (9-front41.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject41] at yes
  contradiction

def front42 : List W := [
(0x00000001c35377c2#64 ++ 0xc1a5521ebc1d7b98#64 ++ 0x000000000b713fc8#64 ++ 0xd0a156c6bc193b88#64: BitVec 256),
(0x00000006a3fb9c39#64 ++ 0x3b1ae3c297b3fc6a#64 ++ 0x00000000a25f1829#64 ++ 0x3bd1f3caa1b3f42a#64: BitVec 256),
(0x00000007e3f3df9b#64 ++ 0xffbef17e7faeeefa#64 ++ 0x00000007c1f0cf32#64 ++ 0x7f2e693d76a66cf8#64: BitVec 256),
(0xfffffffb1c2ce87c#64 ++ 0xe4531fa3d15b155f#64 ++ 0xfffffffb0c6eec3e#64 ++ 0xc47233a3915a115b#64: BitVec 256),
(0xfffffffb83a3041b#64 ++ 0x56b26393d7a9ed89#64 ++ 0xffffffff95afc61b#64 ++ 0xc6b282b3d799cd81#64: BitVec 256),
(0xfffffffc3c8c206d#64 ++ 0x5ec9aef7d2f59b2d#64 ++ 0xfffffffc318e00ed#64 ++ 0x588deef753359a0d#64: BitVec 256),
(0xfffffffffc5cfbe7#64 ++ 0xeded9efdea5f13f7#64 ++ 0x00000007fe00f0c3#64 ++ 0xa7cf9c58ca4d0376#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xffffffffffffffff#64 ++ 0x00000007fff0fff3#64 ++ 0xffeffd7dfeef6ffe#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject42 : optimized 8 (9-front42.length) front42 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live42 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 8 front42.toFinset := by
  intro h
  have yes := optimized_complete hg 8 front42 (9-front42.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject42] at yes
  contradiction

def front43 : List W := [
(0x00000001c35377c2#64 ++ 0xc1a5521ebc1d7b98#64 ++ 0x000000000b713fc8#64 ++ 0xd0a156c6bc193b88#64: BitVec 256),
(0x00000006a3fb9c39#64 ++ 0x3b1ae3c297b3fc6a#64 ++ 0x00000000a25f1829#64 ++ 0x3bd1f3caa1b3f42a#64: BitVec 256),
(0x00000007e3f3df9b#64 ++ 0xffbef17e7faeeefa#64 ++ 0x00000007c1f0cf32#64 ++ 0x7f2e693d76a66cf8#64: BitVec 256),
(0xfffffffb1c2ce87c#64 ++ 0xe4531fa3d15b155f#64 ++ 0xfffffffb0c6eec3e#64 ++ 0xc47233a3915a115b#64: BitVec 256),
(0xfffffffb83a3041b#64 ++ 0x56b26393d7a9ed89#64 ++ 0xffffffff95afc61b#64 ++ 0xc6b282b3d799cd81#64: BitVec 256),
(0xfffffffc3c8c206d#64 ++ 0x5ec9aef7d2f59b2d#64 ++ 0xfffffffc318e00ed#64 ++ 0x588deef753359a0d#64: BitVec 256),
(0xfffffffffc5cfbe7#64 ++ 0xeded9efdea5f13f7#64 ++ 0x00000007fe00f0c3#64 ++ 0xa7cf9c58ca4d0376#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xffffffffffffffff#64 ++ 0xffffffffcdfeef3e#64 ++ 0xff7e7bbff7fe7dfb#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject43 : optimized 8 (9-front43.length) front43 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live43 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 8 front43.toFinset := by
  intro h
  have yes := optimized_complete hg 8 front43 (9-front43.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject43] at yes
  contradiction

def front44 : List W := [
(0x00000001c35377c2#64 ++ 0xc1a5521ebc1d7b98#64 ++ 0x000000000b713fc8#64 ++ 0xd0a156c6bc193b88#64: BitVec 256),
(0x00000006a3fb9c39#64 ++ 0x3b1ae3c297b3fc6a#64 ++ 0x00000000a25f1829#64 ++ 0x3bd1f3caa1b3f42a#64: BitVec 256),
(0x00000007e3f3df9b#64 ++ 0xffbef17e7faeeefa#64 ++ 0x00000007c1f0cf32#64 ++ 0x7f2e693d76a66cf8#64: BitVec 256),
(0xfffffffb1c2ce87c#64 ++ 0xe4531fa3d15b155f#64 ++ 0xfffffffb0c6eec3e#64 ++ 0xc47233a3915a115b#64: BitVec 256),
(0xfffffffb83a3041b#64 ++ 0x56b26393d7a9ed89#64 ++ 0xffffffff95afc61b#64 ++ 0xc6b282b3d799cd81#64: BitVec 256),
(0xfffffffc3c8c206d#64 ++ 0x5ec9aef7d2f59b2d#64 ++ 0xfffffffc318e00ed#64 ++ 0x588deef753359a0d#64: BitVec 256),
(0xfffffffffc5cfbe7#64 ++ 0xeded9efdea5f13f7#64 ++ 0x00000007fe00f0c3#64 ++ 0xa7cf9c58ca4d0376#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xffffffffffffffff#64 ++ 0xfffffffff1fecfff#64 ++ 0x7fafefff77b7fefd#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject44 : optimized 8 (9-front44.length) front44 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live44 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 8 front44.toFinset := by
  intro h
  have yes := optimized_complete hg 8 front44 (9-front44.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject44] at yes
  contradiction

def front45 : List W := [
(0x00000001c35377c2#64 ++ 0xc1a5521ebc1d7b98#64 ++ 0x000000000b713fc8#64 ++ 0xd0a156c6bc193b88#64: BitVec 256),
(0x00000006a3fb9c39#64 ++ 0x3b1ae3c297b3fc6a#64 ++ 0x00000000a25f1829#64 ++ 0x3bd1f3caa1b3f42a#64: BitVec 256),
(0x00000007e3f3df9b#64 ++ 0xffbef17e7faeeefa#64 ++ 0x00000007c1f0cf32#64 ++ 0x7f2e693d76a66cf8#64: BitVec 256),
(0xfffffffb1c2ce87c#64 ++ 0xe4531fa3d15b155f#64 ++ 0xfffffffb0c6eec3e#64 ++ 0xc47233a3915a115b#64: BitVec 256),
(0xfffffffb83a3041b#64 ++ 0x56b26393d7a9ed89#64 ++ 0xffffffff95afc61b#64 ++ 0xc6b282b3d799cd81#64: BitVec 256),
(0xfffffffc3c8c206d#64 ++ 0x5ec9aef7d2f59b2d#64 ++ 0xfffffffc318e00ed#64 ++ 0x588deef753359a0d#64: BitVec 256),
(0xfffffffffc5cfbe7#64 ++ 0xeded9efdea5f13f7#64 ++ 0x00000007fe00f0c3#64 ++ 0xa7cf9c58ca4d0376#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xffffffffffffffff#64 ++ 0xffffffffffaff6db#64 ++ 0xe7ff9efbdfddcff7#64: BitVec 256)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject45 : optimized 8 (9-front45.length) front45 = false := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live45 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 8 front45.toFinset := by
  intro h
  have yes := optimized_complete hg 8 front45 (9-front45.length)
    (by decide +kernel) (by decide +kernel) h
  rw [reject45] at yes
  contradiction

def front46 : List W := [
(0x00000001c35377c2#64 ++ 0xc1a5521ebc1d7b98#64 ++ 0x000000000b713fc8#64 ++ 0xd0a156c6bc193b88#64: BitVec 256),
(0x00000006a3fb9c39#64 ++ 0x3b1ae3c297b3fc6a#64 ++ 0x00000000a25f1829#64 ++ 0x3bd1f3caa1b3f42a#64: BitVec 256),
(0x00000007e3f3df9b#64 ++ 0xffbef17e7faeeefa#64 ++ 0x00000007c1f0cf32#64 ++ 0x7f2e693d76a66cf8#64: BitVec 256),
(0xfffffffb1c2ce87c#64 ++ 0xe4531fa3d15b155f#64 ++ 0xfffffffb0c6eec3e#64 ++ 0xc47233a3915a115b#64: BitVec 256),
(0xfffffffc3c8c206d#64 ++ 0x5ec9aef7d2f59b2d#64 ++ 0xfffffffc318e00ed#64 ++ 0x588deef753359a0d#64: BitVec 256),
(0xfffffffffc5cfbe7#64 ++ 0xeded9efdea5f13f7#64 ++ 0x00000007fe00f0c3#64 ++ 0xa7cf9c58ca4d0376#64: BitVec 256),
(0xffffffffffffffff#64 ++ 0xffffffffffffffff#64 ++ 0xffffffffffaff6db#64 ++ 0xe7ff9efbdfddcff7#64: BitVec 256)]

def child46_0 : List W := [splitWord1, splitWord15, splitWord35, splitWord39, splitWord51, splitWord63, splitWord77, splitWord89]
def child46_1 : List W := [splitWord6, splitWord15, splitWord35, splitWord39, splitWord51, splitWord63, splitWord77, splitWord89]
def child46_2 : List W := [splitWord8, splitWord15, splitWord35, splitWord39, splitWord51, splitWord63, splitWord77, splitWord89]
def child46_3 : List W := [splitWord12, splitWord15, splitWord35, splitWord39, splitWord51, splitWord63, splitWord77, splitWord89]
def child46_4 : List W := [splitWord13, splitWord15, splitWord35, splitWord39, splitWord51, splitWord63, splitWord77, splitWord89]
def child46_5 : List W := [splitWord13, splitWord35, splitWord39, splitWord51, splitWord63, splitWord77, splitWord89]
def child46_6 : List W := [splitWord14, splitWord15, splitWord35, splitWord39, splitWord51, splitWord63, splitWord77, splitWord89]
def child46_7 : List W := [splitWord14, splitWord35, splitWord39, splitWord51, splitWord63, splitWord77, splitWord89]
def child46_8 : List W := [splitWord15, splitWord18, splitWord35, splitWord39, splitWord51, splitWord63, splitWord77, splitWord89]
def child46_9 : List W := [splitWord15, splitWord23, splitWord35, splitWord39, splitWord51, splitWord63, splitWord77, splitWord89]
def child46_10 : List W := [splitWord15, splitWord29, splitWord35, splitWord39, splitWord51, splitWord63, splitWord77, splitWord89]
def child46_11 : List W := [splitWord15, splitWord30, splitWord35, splitWord39, splitWord51, splitWord63, splitWord77, splitWord89]
def child46_12 : List W := [splitWord15, splitWord32, splitWord35, splitWord39, splitWord51, splitWord63, splitWord77, splitWord89]
def child46_13 : List W := [splitWord15, splitWord33, splitWord35, splitWord39, splitWord51, splitWord63, splitWord77, splitWord89]
def child46_14 : List W := [splitWord15, splitWord33, splitWord39, splitWord51, splitWord63, splitWord77, splitWord89]
def child46_15 : List W := [splitWord15, splitWord34, splitWord35, splitWord39, splitWord51, splitWord63, splitWord77]
def child46_16 : List W := [splitWord15, splitWord34, splitWord35, splitWord39, splitWord51, splitWord63, splitWord77, splitWord89]
def child46_17 : List W := [splitWord15, splitWord34, splitWord39, splitWord51, splitWord63, splitWord77]
def child46_18 : List W := [splitWord15, splitWord34, splitWord39, splitWord51, splitWord63, splitWord77, splitWord89]
def child46_19 : List W := [splitWord15, splitWord35, splitWord37, splitWord39, splitWord51, splitWord63, splitWord77, splitWord89]
def child46_20 : List W := [splitWord15, splitWord35, splitWord38, splitWord39, splitWord51, splitWord63, splitWord77]
def child46_21 : List W := [splitWord15, splitWord35, splitWord38, splitWord39, splitWord51, splitWord63, splitWord77, splitWord89]
def child46_22 : List W := [splitWord15, splitWord35, splitWord38, splitWord51, splitWord63, splitWord77]
def child46_23 : List W := [splitWord15, splitWord35, splitWord38, splitWord51, splitWord63, splitWord77, splitWord89]
def child46_24 : List W := [splitWord15, splitWord35, splitWord39, splitWord42, splitWord51, splitWord63, splitWord77, splitWord89]
def child46_25 : List W := [splitWord15, splitWord35, splitWord39, splitWord44, splitWord51, splitWord63, splitWord77, splitWord89]
def child46_26 : List W := [splitWord15, splitWord35, splitWord39, splitWord45, splitWord51, splitWord63, splitWord77, splitWord89]
def child46_27 : List W := [splitWord15, splitWord35, splitWord39, splitWord47, splitWord51, splitWord63, splitWord77, splitWord89]
def child46_28 : List W := [splitWord15, splitWord35, splitWord39, splitWord49, splitWord51, splitWord63, splitWord77, splitWord89]
def child46_29 : List W := [splitWord15, splitWord35, splitWord39, splitWord50, splitWord51, splitWord63, splitWord77, splitWord89]
def child46_30 : List W := [splitWord15, splitWord35, splitWord39, splitWord50, splitWord63, splitWord77, splitWord89]
def child46_31 : List W := [splitWord15, splitWord35, splitWord39, splitWord51, splitWord60, splitWord63, splitWord77, splitWord89]
def child46_32 : List W := [splitWord15, splitWord35, splitWord39, splitWord51, splitWord61, splitWord63, splitWord77, splitWord89]
def child46_33 : List W := [splitWord15, splitWord35, splitWord39, splitWord51, splitWord62, splitWord63, splitWord77, splitWord89]
def child46_34 : List W := [splitWord15, splitWord35, splitWord39, splitWord51, splitWord62, splitWord77, splitWord89]
def child46_35 : List W := [splitWord15, splitWord35, splitWord39, splitWord51, splitWord63, splitWord65, splitWord77, splitWord89]
def child46_36 : List W := [splitWord15, splitWord35, splitWord39, splitWord51, splitWord63, splitWord68, splitWord77, splitWord89]
def child46_37 : List W := [splitWord15, splitWord35, splitWord39, splitWord51, splitWord63, splitWord69, splitWord77, splitWord89]
def child46_38 : List W := [splitWord15, splitWord35, splitWord39, splitWord51, splitWord63, splitWord75, splitWord77, splitWord89]
def child46_39 : List W := [splitWord15, splitWord35, splitWord39, splitWord51, splitWord63, splitWord77, splitWord78, splitWord89]
def child46_40 : List W := [splitWord15, splitWord35, splitWord39, splitWord51, splitWord63, splitWord77, splitWord79, splitWord89]
def child46_41 : List W := [splitWord15, splitWord35, splitWord39, splitWord51, splitWord63, splitWord77, splitWord81, splitWord89]
def child46_42 : List W := [splitWord15, splitWord35, splitWord39, splitWord51, splitWord63, splitWord77, splitWord84, splitWord89]
def child46_43 : List W := [splitWord15, splitWord35, splitWord39, splitWord51, splitWord63, splitWord77, splitWord86, splitWord89]
def child46_44 : List W := [splitWord15, splitWord35, splitWord39, splitWord51, splitWord63, splitWord77, splitWord87, splitWord89]
def child46_45 : List W := [splitWord15, splitWord35, splitWord39, splitWord51, splitWord63, splitWord77, splitWord88, splitWord89]
def child46_46 : List W := [splitWord15, splitWord35, splitWord39, splitWord51, splitWord63, splitWord77, splitWord89]
def child46_47 : List W := [splitWord15, splitWord35, splitWord39, splitWord51, splitWord63, splitWord77, splitWord89, splitWord90]
def child46_48 : List W := [splitWord15, splitWord35, splitWord39, splitWord51, splitWord63, splitWord77, splitWord89, splitWord91]
def child46_49 : List W := [splitWord15, splitWord35, splitWord39, splitWord51, splitWord63, splitWord77, splitWord89, splitWord92]
def child46_50 : List W := [splitWord15, splitWord35, splitWord39, splitWord51, splitWord63, splitWord77, splitWord89, splitWord93]
def child46_51 : List W := [splitWord15, splitWord35, splitWord39, splitWord51, splitWord63, splitWord77, splitWord89, splitWord94]
def childBatch46_0 : List (List W) := [child46_0, child46_1, child46_2, child46_3]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem childCert46_0 : childBatch46_0.all validChild = true := by decide +kernel
def childBatch46_1 : List (List W) := [child46_4, child46_5, child46_6, child46_7]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem childCert46_1 : childBatch46_1.all validChild = true := by decide +kernel
def childBatch46_2 : List (List W) := [child46_8, child46_9, child46_10, child46_11]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem childCert46_2 : childBatch46_2.all validChild = true := by decide +kernel
def childBatch46_3 : List (List W) := [child46_12, child46_13, child46_14, child46_15]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem childCert46_3 : childBatch46_3.all validChild = true := by decide +kernel
def childBatch46_4 : List (List W) := [child46_16, child46_17, child46_18, child46_19]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem childCert46_4 : childBatch46_4.all validChild = true := by decide +kernel
def childBatch46_5 : List (List W) := [child46_20, child46_21, child46_22, child46_23]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem childCert46_5 : childBatch46_5.all validChild = true := by decide +kernel
def childBatch46_6 : List (List W) := [child46_24, child46_25, child46_26, child46_27]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem childCert46_6 : childBatch46_6.all validChild = true := by decide +kernel
def childBatch46_7 : List (List W) := [child46_28, child46_29, child46_30, child46_31]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem childCert46_7 : childBatch46_7.all validChild = true := by decide +kernel
def childBatch46_8 : List (List W) := [child46_32, child46_33, child46_34, child46_35]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem childCert46_8 : childBatch46_8.all validChild = true := by decide +kernel
def childBatch46_9 : List (List W) := [child46_36, child46_37, child46_38, child46_39]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem childCert46_9 : childBatch46_9.all validChild = true := by decide +kernel
def childBatch46_10 : List (List W) := [child46_40, child46_41, child46_42, child46_43]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem childCert46_10 : childBatch46_10.all validChild = true := by decide +kernel
def childBatch46_11 : List (List W) := [child46_44, child46_45, child46_46, child46_47]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem childCert46_11 : childBatch46_11.all validChild = true := by decide +kernel
def childBatch46_12 : List (List W) := [child46_48, child46_49, child46_50, child46_51]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem childCert46_12 : childBatch46_12.all validChild = true := by decide +kernel
def childCache46 : List (List W) := childBatch46_0 ++ childBatch46_1 ++ childBatch46_2 ++ childBatch46_3 ++ childBatch46_4 ++ childBatch46_5 ++ childBatch46_6 ++ childBatch46_7 ++ childBatch46_8 ++ childBatch46_9 ++ childBatch46_10 ++ childBatch46_11 ++ childBatch46_12
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem childCacheCert46 : childCache46.all validChild = true := by
  simp only [childCache46,List.all_append,childCert46_0, childCert46_1, childCert46_2, childCert46_3, childCert46_4, childCert46_5, childCert46_6, childCert46_7, childCert46_8, childCert46_9, childCert46_10, childCert46_11, childCert46_12,Bool.true_and]
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject46 : probe (splitNext childCache46) (9-front46.length) front46 = false := by decide +kernel
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem no_live46 {g : W} (hg : g = goal ∨ g = ~~~goal) :
    ¬ live basicOps g 8 front46.toFinset := by
  intro h
  have yes := probe_complete (k := 7) (extra := 9-front46.length) hg front46 (splitNext childCache46)
    (by decide +kernel) (by decide +kernel) h
    (fun w e hn _ hw => splitNext_complete childCache46 childCacheCert46 hg w e hn hw)
  rw [reject46] at yes
  contradiction

def cache : List (List W) := [front0, front1, front2, front3, front4, front5, front6, front7, front8, front9, front10, front11, front12, front13, front14, front15, front16, front17, front18, front19, front20, front21, front22, front23, front24, front25, front26, front27, front28, front29, front30, front31, front32, front33, front34, front35, front36, front37, front38, front39, front40, front41, front42, front43, front44, front45, front46]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cache_sound {g : W} (hg : g = goal ∨ g = ~~~goal)
    (ws : List W) (hm : ws ∈ cache) : ¬ live basicOps g 8 ws.toFinset := by
  simp only [cache,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact no_live0 hg
  · exact no_live1 hg
  · exact no_live2 hg
  · exact no_live3 hg
  · exact no_live4 hg
  · exact no_live5 hg
  · exact no_live6 hg
  · exact no_live7 hg
  · exact no_live8 hg
  · exact no_live9 hg
  · exact no_live10 hg
  · exact no_live11 hg
  · exact no_live12 hg
  · exact no_live13 hg
  · exact no_live14 hg
  · exact no_live15 hg
  · exact no_live16 hg
  · exact no_live17 hg
  · exact no_live18 hg
  · exact no_live19 hg
  · exact no_live20 hg
  · exact no_live21 hg
  · exact no_live22 hg
  · exact no_live23 hg
  · exact no_live24 hg
  · exact no_live25 hg
  · exact no_live26 hg
  · exact no_live27 hg
  · exact no_live28 hg
  · exact no_live29 hg
  · exact no_live30 hg
  · exact no_live31 hg
  · exact no_live32 hg
  · exact no_live33 hg
  · exact no_live34 hg
  · exact no_live35 hg
  · exact no_live36 hg
  · exact no_live37 hg
  · exact no_live38 hg
  · exact no_live39 hg
  · exact no_live40 hg
  · exact no_live41 hg
  · exact no_live42 hg
  · exact no_live43 hg
  · exact no_live44 hg
  · exact no_live45 hg
  · exact no_live46 hg

def next (_ : Nat) (ws : List W) : Bool :=
  if ws.Nodup then !(cache.any (fun front => decide (ws.toFinset = front.toFinset))) else false

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem next_complete {g : W} (hg : g = goal ∨ g = ~~~goal) (ws : List W)
    (e : Nat) (hn : ws.Nodup) (h : live basicOps g 8 ws.toFinset) : next e ws = true := by
  by_contra fail
  have bad : cache.any (fun front => decide (ws.toFinset = front.toFinset)) = true := by
    simpa [next, hn] using fail
  obtain ⟨front, hf, heq⟩ := List.any_eq_true.mp bad
  have eq : ws.toFinset = front.toFinset := of_decide_eq_true heq
  rw [eq] at h
  exact cache_sound hg front hf h

def certificateSearch (inputs : List W) : Bool := inputs.sublists.any fun ws =>
  decide (ws.length ≤ 10) && (cuts ws == -1) && probe next (10-ws.length) ws

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem certificate_complete {g : W} (hg : g = goal ∨ g = ~~~goal)
    (inputs : List W) (hn : inputs.Nodup) (h : build basicOps g 9 inputs.toFinset) :
    certificateSearch inputs = true := by
  classical
  obtain ⟨s, hs, hl⟩ := compress h
  let ws := inputs.filter (· ∈ s)
  have eq : ws.toFinset = s := by
    ext w
    simp only [ws, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
    exact fun hw => List.mem_toFinset.mp (hs hw)
  have hnd : ws.Nodup := hn.filter _
  have hl' : live basicOps g 9 ws.toFinset := eq.symm ▸ hl
  have sz := live_card hl'
  rw [List.toFinset_card_of_nodup hnd] at sz
  have hp : probe next (10-ws.length) ws = true :=
    probe_complete hg ws next hnd (by omega) hl' (fun w e hn _ h => next_complete hg w e hn h)
  exact List.any_eq_true.mpr ⟨ws, List.mem_sublists.mpr (List.filter_sublist ..), by
    simp [sz, cuts_full hg hl', hp]⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject : certificateSearch samples = false := by
  decide +kernel

namespace Concrete
def bit (k : Fin 256) (z : W) : Bool := z[k.val]
def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

end Concrete

def f (x : Fin 7 → Bool) : Bool :=
  (18445896131184427008 * 2 ^ 64 + 11574427513958432768 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x)

def adaptedInputs : List W := samples

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem adapted_sample : ∀ k : Fin 256,
    f (fun i => (adaptedInputs.getD i.val 0)[k.val]) = goal[k.val] := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem adapted_init : ∀ u ∈ adaptedInputs, holds samples.toFinset u := by
  intro u hu
  exact .inr (.inr (List.mem_toFinset.mpr hu))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem positive_lower (gs : List Gate) (o : Nat) (hg : ∀ g ∈ gs, legal g) (hn : ∀ g ∈ gs, g.op ≠ .not)
    (he : ∀ x : Fin 7 → Bool, Circuit.eval ⟨gs,o⟩ (List.ofFn x) = f x) :
    9 < gs.length := by
  by_contra! low
  have evaluate (k : Fin 256) :
      (gs.foldl Concrete.step (adaptedInputs.map (Concrete.bit k))).getD o false = Concrete.bit k goal := by
    let x (i : Fin 7) : Bool := Concrete.bit k (adaptedInputs.getD i.val 0)
    have same : List.ofFn x = adaptedInputs.map (Concrete.bit k) := by
      apply List.ext_getElem
      · rfl
      · intro i hi hj
        have hlt : i < adaptedInputs.length := hj
        simp only [List.getElem_ofFn, List.getElem_map, x, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hlt, Option.getD_some]
    change Circuit.eval ⟨gs,o⟩ (adaptedInputs.map (Concrete.bit k)) = Concrete.bit k goal
    rw [←same, he]
    exact adapted_sample k
  have run := compile_pos gs o hg hn adaptedInputs samples.toFinset adapted_init evaluate
  have lift {a b : Nat} (h : a ≤ b) (hr : build basicOps goal a samples.toFinset) :
      build basicOps goal b samples.toFinset := by
    induction h with
    | refl => exact hr
    | step _ ih => exact Or.inl ih
  exact Bool.noConfusion (reject.symm.trans (certificate_complete (Or.inl rfl) samples (by decide +kernel) (lift low run)))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem lower (s : Nat) (h : HasCircuitSize 7 f s) : 10 ≤ s := by
  obtain ⟨C,fan,size,computes⟩ := h
  have binary := PEqualNP.Outside.V_meta_107447__k10_aux.Free.binary_lower C.gates C.output fan computes
  have le : PEqualNP.Outside.V_meta_107447__k10_aux.Floor.binaryCost C.gates ≤ C.gates.length := List.length_filter_le ..
  change C.gates.length ≤ s at size
  by_contra! small
  have eq : PEqualNP.Outside.V_meta_107447__k10_aux.Floor.binaryCost C.gates = C.gates.length := by omega
  have allBin : ∀ g ∈ C.gates, PEqualNP.Outside.V_meta_107447__k10_aux.Floor.isBinary g = true := List.length_filter_eq_length_iff.mp eq
  have noNot : ∀ g ∈ C.gates, g.op ≠ .not := by
    intro g hg same
    have bin := allBin g hg
    simp [PEqualNP.Outside.V_meta_107447__k10_aux.Floor.isBinary,same] at bin
  have positive := positive_lower C.gates C.output fan noNot computes
  omega
end PEqualNP.Outside.V_meta_107447__k10_aux.Lower

namespace PEqualNP.Outside.V_meta_107447__k10_aux.Upper
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def f (x : Fin 7 → Bool) : Bool := (18445896131184427008 * 2 ^ 64 + 11574427513958432768 : Nat).testBit (tableIndex x)
def c : Circuit := ⟨[
  ⟨.and, [0, 2]⟩,
  ⟨.or, [6, 7]⟩,
  ⟨.and, [5, 8]⟩,
  ⟨.or, [3, 4]⟩,
  ⟨.and, [2, 10]⟩,
  ⟨.or, [1, 11]⟩,
  ⟨.and, [9, 12]⟩,
  ⟨.and, [3, 6]⟩,
  ⟨.and, [4, 14]⟩,
  ⟨.or, [13, 15]⟩], 16⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem computes : ∀ x : Fin 7 → Bool, c.eval (List.ofFn x) = f x := by decide +kernel
theorem upper : HasCircuitSize 7 f 10 := by
  refine ⟨c,?_,by decide +kernel,computes⟩
  simp [c,FanInTwo]
end PEqualNP.Outside.V_meta_107447__k10_aux.Upper

theorem PEqualNP.Outside.V_meta_107447__k10 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (18445896131184427008 * 2 ^ 64 + 11574427513958432768 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (18445896131184427008 * 2 ^ 64 + 11574427513958432768 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_107447__k10_aux.Upper.upper,PEqualNP.Outside.V_meta_107447__k10_aux.Lower.lower⟩
