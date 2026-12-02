import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_127467__k13

theorem engine_credit_GanTu_V_meta_125680_k8_Apache2 : True := trivial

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


abbrev Z := ℕ × ℕ

def st (n : ℕ) (f : ℕ → Bool) : Bool := Nat.rec (motive := fun _ => Bool) (f 0) (fun m _ => f m) (Nat.succ n)
def bor (x y : Bool) : Bool := Bool.rec (motive := fun _ => Bool) y true x
def band (x y : Bool) : Bool := Bool.rec (motive := fun _ => Bool) false y x
def bnot (x : Bool) : Bool := Bool.rec (motive := fun _ => Bool) true false x
theorem st_eq (n : ℕ) (f : ℕ → Bool) : st n f = f n := rfl
theorem bor_eq (x y : Bool) : bor x y = (x || y) := by cases x <;> rfl
theorem band_eq (x y : Bool) : band x y = (x && y) := by cases x <;> rfl
theorem bnot_eq (x : Bool) : bnot x = !x := by cases x <;> rfl

def sepN (P x : ℕ) : ℕ := Nat.mod (Nat.xor (Nat.shiftRight x 128) x) P
def enc (w : W) : Z := (w.toNat, (sep w).toNat)
def cutsZ (zs : List Z) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun z _ ih => Nat.lor z.2 ih) zs
def isGoalZ (G M : ℕ) (zs : List Z) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun z t _ => List.rec (motive := fun _ => Bool) (bor (Nat.beq z.1 G) (Nat.beq z.1 M)) (fun _ _ _ => false) t) zs
def revApp (pre t : List Z) : List Z :=
  List.rec (motive := fun _ => List Z → List Z) (fun acc => acc) (fun x _ ih acc => ih (x :: acc)) pre t
def stL (l : List Z) (k : List Z → Bool) : Bool :=
  List.rec (motive := fun _ => Bool) (k []) (fun x t _ => k (x :: t)) l
def forceL (l : List Z) : (List Z → Bool) → Bool :=
  List.rec (motive := fun _ => (List Z → Bool) → Bool) (fun k => k [])
    (fun z _ ih k => st z.1 fun a => st z.2 fun b => ih (fun r => k ((a, b) :: r))) l
abbrev Z3 := Z × ℕ
def stripK (t : List Z3) : (List Z → Bool) → Bool :=
  List.rec (motive := fun _ => (List Z → Bool) → Bool) (fun k => k [])
    (fun p _ ih k => Prod.rec (motive := fun _ => Bool) (fun z _ => ih (fun r => k (z :: r))) p) t
def mkR (pre : List Z) (t : List Z3) (k : List Z → Bool) : Bool :=
  stripK t fun s => stL (revApp pre s) k
def sufFin (k : List Z3 → ℕ → Bool) (z : Z) (ts : List Z3) (c c' : ℕ) : Bool := k ((z, c) :: ts) c'
def sufStep (k : List Z3 → ℕ → Bool) (z : Z) (ts : List Z3) (c : ℕ) : Bool := st (Nat.lor z.2 c) (sufFin k z ts c)
def sufK (zs : List Z) : (List Z3 → ℕ → Bool) → Bool :=
  List.rec (motive := fun _ => (List Z3 → ℕ → Bool) → Bool) (fun k => k [] 0) (fun z _ ih k => ih (sufStep k z)) zs
def stepB (f : Z → List Z → List Z3 → ℕ → Bool) (t : List Z3) (ih : List Z → ℕ → Bool) (pre : List Z) (cp : ℕ)
    (zb : Z) (suf : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool) (ih (zb :: pre) (Nat.lor zb.2 cp)) true (f zb pre t (Nat.lor cp suf))
def loopB (f : Z → List Z → List Z3 → ℕ → Bool) (t : List Z3) (pre : List Z) (cp : ℕ) : Bool :=
  List.rec (motive := fun _ => List Z → ℕ → Bool) (fun _ _ => false)
    (fun b t ih pre cp => Prod.rec (motive := fun _ => Bool) (stepB f t ih pre cp) b) t pre cp
def stepA (f : Z → Z → List Z → List Z3 → ℕ → Bool) (t : List Z3) (ih : List Z → ℕ → Bool) (pre : List Z) (cp : ℕ)
    (za : Z) (_suf : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool) (ih (za :: pre) (Nat.lor za.2 cp)) true (loopB (f za) t pre cp)
def loopA (f : Z → Z → List Z → List Z3 → ℕ → Bool) (ws : List Z3) (pre : List Z) (cp : ℕ) : Bool :=
  List.rec (motive := fun _ => List Z → ℕ → Bool) (fun _ _ => false)
    (fun a t ih pre cp => Prod.rec (motive := fun _ => Bool) (stepA f t ih pre cp) a) ws pre cp
def tryZ (P M extra : ℕ) (next : ℕ → List Z → Bool) (base : ℕ) (a b : Z) (r : List Z) (w : ℕ) : Bool :=
  st (sepN P w) fun sw => st (Nat.lor sw base) fun v =>
    bor (band (Nat.beq v M) (next extra ((w, sw) :: r)))
      (bor (band (bnot (Nat.beq extra 0)) (st (Nat.sub extra 1) fun e =>
              bor (band (Nat.beq (Nat.lor v a.2) M) (next e ((w, sw) :: a :: r)))
                  (band (Nat.beq (Nat.lor v b.2) M) (next e ((w, sw) :: b :: r)))))
           (band (Nat.ble 2 extra) (band (Nat.beq (Nat.lor (Nat.lor v a.2) b.2) M)
              (st (Nat.sub extra 2) fun e => next e ((w, sw) :: a :: b :: r)))))
def tryR (P M extra : ℕ) (next : ℕ → List Z → Bool) (base : ℕ) (a b : Z) (pre : List Z) (t : List Z3) (w : ℕ) : Bool :=
  st (sepN P w) fun sw => st (Nat.lor sw base) fun v =>
    bor (band (Nat.beq v M) (mkR pre t fun r => next extra ((w, sw) :: r)))
      (bor (band (bnot (Nat.beq extra 0)) (st (Nat.sub extra 1) fun e =>
              bor (band (Nat.beq (Nat.lor v a.2) M) (mkR pre t fun r => next e ((w, sw) :: a :: r)))
                  (band (Nat.beq (Nat.lor v b.2) M) (mkR pre t fun r => next e ((w, sw) :: b :: r)))))
           (band (Nat.ble 2 extra) (band (Nat.beq (Nat.lor (Nat.lor v a.2) b.2) M)
              (st (Nat.sub extra 2) fun e => mkR pre t fun r => next e ((w, sw) :: a :: b :: r)))))
def dispB (P M F extra : ℕ) (next : ℕ → List Z → Bool) (base : ℕ) (a b : Z) (r : List Z) : Bool :=
  bor (st (Nat.land a.1 b.1) (tryZ P M extra next base a b r))
    (bor (st (Nat.lor a.1 b.1) (tryZ P M extra next base a b r))
      (bor (st (Nat.land a.1 (Nat.sub F b.1)) (tryZ P M extra next base a b r))
           (st (Nat.land b.1 (Nat.sub F a.1)) (tryZ P M extra next base a b r))))
def dispR (P M F extra : ℕ) (next : ℕ → List Z → Bool) (a b : Z) (base : ℕ) (pre : List Z) (t : List Z3) : Bool :=
  bor (st (Nat.land a.1 b.1) (tryR P M extra next base a b pre t))
    (bor (st (Nat.lor a.1 b.1) (tryR P M extra next base a b pre t))
      (bor (st (Nat.land a.1 (Nat.sub F b.1)) (tryR P M extra next base a b pre t))
           (st (Nat.land b.1 (Nat.sub F a.1)) (tryR P M extra next base a b pre t))))
def dispH (P M F extra : ℕ) (next : ℕ → List Z → Bool) (a b : Z) (base : ℕ) (pre : List Z) (t : List Z3) : Bool :=
  Bool.rec (motive := fun _ => Bool) (dispR P M F extra next a b base pre t)
    (mkR pre t fun r => dispB P M F extra next base a b r) (Nat.ble 2 extra)
def dispZ (P M F extra : ℕ) (next : ℕ → List Z → Bool) (a b : Z) (r : List Z) : Bool :=
  st (cutsZ r) fun base => dispB P M F extra next base a b r
def dispHf (P M F extra : ℕ) (next : ℕ → List Z → Bool) (a b : Z) (pre : List Z) (t : List Z3) (base : ℕ) : Bool :=
  dispH P M F extra next a b base pre t
def try0d (nx : List Z → Bool) (w sw : ℕ) (r : List Z) : Bool := nx ((w, sw) :: r)
def try0e (nx : List Z → Bool) (pre : List Z) (t : List Z3) (w sw : ℕ) : Bool := mkR pre t (try0d nx w sw)
def try0c (P : ℕ) (nx : List Z → Bool) (pre : List Z) (t : List Z3) (w : ℕ) : Bool :=
  st (sepN P w) (try0e nx pre t w)
def disp0 (P M F : ℕ) (nx : List Z → Bool) (a b : Z) (pre : List Z) (t : List Z3) (base : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) false (st (Nat.land b.1 (Nat.sub F a.1)) (try0c P nx pre t))
          (Nat.beq (Nat.lor (sepN P (Nat.land b.1 (Nat.sub F a.1))) base) M))
        true
        (Bool.rec (motive := fun _ => Bool) false (st (Nat.land a.1 (Nat.sub F b.1)) (try0c P nx pre t))
          (Nat.beq (Nat.lor (sepN P (Nat.land a.1 (Nat.sub F b.1))) base) M)))
      true
      (Bool.rec (motive := fun _ => Bool) false (st (Nat.lor a.1 b.1) (try0c P nx pre t))
        (Nat.beq (Nat.lor (sepN P (Nat.lor a.1 b.1)) base) M)))
    true
    (Bool.rec (motive := fun _ => Bool) false (st (Nat.land a.1 b.1) (try0c P nx pre t))
      (Nat.beq (Nat.lor (sepN P (Nat.land a.1 b.1)) base) M))
def fastK (P M F : ℕ) (nx : List Z → Bool) (ts : List Z3) (_c : ℕ) : Bool := loopA (disp0 P M F nx) ts [] 0
def genK (P M F extra : ℕ) (next : ℕ → List Z → Bool) (ts : List Z3) (_c : ℕ) : Bool :=
  loopA (dispHf P M F extra next) ts [] 0
def optimizedZ (P M F G k : ℕ) : ℕ → List Z → Bool :=
  Nat.rec (motive := fun _ => ℕ → List Z → Bool) (fun _ zs => isGoalZ G M zs)
    (fun _ ih extra zs => Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) (sufK zs (genK P M F extra ih)) (sufK zs (fastK P M F (ih 0)))
        (Nat.beq extra 0))
      true (isGoalZ G M zs)) k
def zipK (P : ℕ) (ws : List ℕ) : (List Z → Bool) → Bool :=
  List.rec (motive := fun _ => (List Z → Bool) → Bool) (fun k => k [])
    (fun w _ ih k => st w fun w' => st (sepN P w') fun s => ih (fun r => k ((w', s) :: r))) ws
def searchZ (n : ℕ) (inputs : List ℕ) : Bool :=
  st (Nat.pow 2 128) fun P => st (Nat.sub P 1) fun M => st (Nat.sub (Nat.pow 2 256) 1) fun F => st (Nat.mul M P) fun G =>
    zipK P inputs fun zs => zs.sublists.any fun s0 => forceL s0 fun s =>
      decide (s.length ≤ n + 1) && (Nat.beq (cutsZ s) M && st (n + 1 - s.length) fun e => optimizedZ P M F G n e s)

theorem revApp_eq (pre t : List Z) : revApp pre t = pre.reverse ++ t := by
  induction pre generalizing t with
  | nil => rfl
  | cons x pre ih => show revApp pre (x :: t) = _; rw [ih]; simp

theorem stL_eq (l : List Z) (k : List Z → Bool) : stL l k = k l := by
  cases l <;> rfl

theorem forceL_eq (l : List Z) (k : List Z → Bool) : forceL l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons z t ih =>
    show st z.1 (fun a => st z.2 fun b => forceL t (fun r => k ((a, b) :: r))) = _
    rw [st_eq, st_eq, ih]

def triples : List Z → List Z3
  | [] => []
  | z :: t => (z, cutsZ t) :: triples t

theorem strip_triples (t : List Z) : (triples t).map Prod.fst = t := by
  induction t with
  | nil => rfl
  | cons z t ih => simp [triples, ih]

theorem stripK_eq (t : List Z3) (k : List Z → Bool) : stripK t k = k (t.map Prod.fst) := by
  induction t generalizing k with
  | nil => rfl
  | cons p t ih =>
    obtain ⟨z, c⟩ := p
    show stripK t (fun r => k (z :: r)) = _
    rw [ih]; rfl

theorem mkR_eq (pre : List Z) (t : List Z3) (k : List Z → Bool) :
    mkR pre t k = k (pre.reverse ++ t.map Prod.fst) := by
  unfold mkR
  rw [stripK_eq, stL_eq, revApp_eq]

theorem rec_or (x y : Bool) : Bool.rec (motive := fun _ => Bool) y true x = (x || y) := by cases x <;> rfl
theorem rec_and (x y : Bool) : Bool.rec (motive := fun _ => Bool) false y x = (x && y) := by cases x <;> rfl

theorem sufK_eq (zs : List Z) (k : List Z3 → ℕ → Bool) : sufK zs k = k (triples zs) (cutsZ zs) := by
  induction zs generalizing k with
  | nil => rfl
  | cons z t ih =>
    show sufK t (sufStep k z) = _
    rw [ih]; rfl

theorem cutsZ_append (x y : List Z) : cutsZ (x ++ y) = Nat.lor (cutsZ x) (cutsZ y) := by
  induction x with
  | nil => show cutsZ y = Nat.lor 0 (cutsZ y); simp
  | cons z t ih =>
    show Nat.lor z.2 (cutsZ (t ++ y)) = Nat.lor (Nat.lor z.2 (cutsZ t)) (cutsZ y)
    rw [ih]; exact (Nat.lor_assoc _ _ _).symm

theorem cutsZ_reverse (x : List Z) : cutsZ x.reverse = cutsZ x := by
  induction x with
  | nil => rfl
  | cons z t ih =>
    rw [List.reverse_cons, cutsZ_append, ih]
    show Nat.lor (cutsZ t) (Nat.lor z.2 0) = Nat.lor z.2 (cutsZ t)
    rw [show Nat.lor z.2 0 = z.2 from Nat.or_zero _]; exact Nat.lor_comm _ _

theorem loopB_eq (f : Z → List Z → List Z3 → ℕ → Bool) (g : Z → ℕ → List Z → Bool)
    (hf : ∀ b pre t base, f b pre t base = g b base (pre.reverse ++ t.map Prod.fst)) (t pre : List Z) :
    loopB f (triples t) pre (cutsZ pre) =
      (singles t).any (fun p => g p.1 (cutsZ (pre.reverse ++ p.2)) (pre.reverse ++ p.2)) := by
  induction t generalizing pre with
  | nil => rfl
  | cons b t ih =>
    show Bool.rec (motive := fun _ => Bool) (loopB f (triples t) (b :: pre) (Nat.lor b.2 (cutsZ pre))) true
      (f b pre (triples t) (Nat.lor (cutsZ pre) (cutsZ t))) = _
    rw [rec_or, hf, strip_triples, show Nat.lor b.2 (cutsZ pre) = cutsZ (b :: pre) from rfl, ih,
      ← cutsZ_reverse pre, ← cutsZ_append]
    simp [singles, List.any_map, Function.comp_def]

theorem loopA_eq (f : Z → Z → List Z → List Z3 → ℕ → Bool) (g : Z → Z → ℕ → List Z → Bool)
    (hf : ∀ a b pre t base, f a b pre t base = g a b base (pre.reverse ++ t.map Prod.fst)) (ws pre : List Z) :
    loopA f (triples ws) pre (cutsZ pre) =
      (pairs ws).any (fun p => g p.1 p.2.1 (cutsZ (pre.reverse ++ p.2.2)) (pre.reverse ++ p.2.2)) := by
  induction ws generalizing pre with
  | nil => rfl
  | cons a t ih =>
    show Bool.rec (motive := fun _ => Bool) (loopA f (triples t) (a :: pre) (Nat.lor a.2 (cutsZ pre))) true
      (loopB (f a) (triples t) pre (cutsZ pre)) = _
    rw [rec_or, loopB_eq (f a) (g a) (hf a), show Nat.lor a.2 (cutsZ pre) = cutsZ (a :: pre) from rfl, ih]
    simp [pairs, List.any_map, List.any_append, Function.comp_def]

theorem tryR_eq (P M extra : ℕ) (next : ℕ → List Z → Bool) (base : ℕ) (a b : Z) (pre : List Z) (t : List Z3) (w : ℕ) :
    tryR P M extra next base a b pre t w = tryZ P M extra next base a b (pre.reverse ++ t.map Prod.fst) w := by
  unfold tryR tryZ
  simp only [mkR_eq]

theorem dispR_eq (P M F extra : ℕ) (next : ℕ → List Z → Bool) (a b : Z) (base : ℕ) (pre : List Z) (t : List Z3) :
    dispR P M F extra next a b base pre t = dispB P M F extra next base a b (pre.reverse ++ t.map Prod.fst) := by
  unfold dispR dispB
  simp only [st_eq, tryR_eq]

theorem dispH_eq (P M F extra : ℕ) (next : ℕ → List Z → Bool) (a b : Z) (base : ℕ) (pre : List Z) (t : List Z3) :
    dispH P M F extra next a b base pre t = dispB P M F extra next base a b (pre.reverse ++ t.map Prod.fst) := by
  unfold dispH
  cases Nat.ble 2 extra with
  | false => exact dispR_eq P M F extra next a b base pre t
  | true => exact mkR_eq pre t _

theorem tryZ_zero (P M : ℕ) (next : ℕ → List Z → Bool) (base : ℕ) (a b : Z) (r : List Z) (w : ℕ) :
    tryZ P M 0 next base a b r w = (Nat.beq (Nat.lor (sepN P w) base) M && next 0 ((w, sepN P w) :: r)) := by
  unfold tryZ
  simp only [st_eq, bor_eq, band_eq, bnot_eq]
  simp [show Nat.ble 2 0 = false from rfl]

theorem disp0_eq (P M F : ℕ) (next : ℕ → List Z → Bool) (a b : Z) (pre : List Z) (t : List Z3) (base : ℕ) :
    disp0 P M F (next 0) a b pre t base = dispB P M F 0 next base a b (pre.reverse ++ t.map Prod.fst) := by
  unfold disp0 dispB try0c try0e try0d
  simp only [st_eq, rec_or, rec_and, bor_eq, mkR_eq, tryZ_zero]

theorem optimizedZ_succ (P M F G k extra : ℕ) (zs : List Z) :
    optimizedZ P M F G (k + 1) extra zs =
      (isGoalZ G M zs || (pairs zs).any (fun p => dispZ P M F extra (optimizedZ P M F G k) p.1 p.2.1 p.2.2)) := by
  show Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) (sufK zs (genK P M F extra (optimizedZ P M F G k)))
        (sufK zs (fastK P M F (optimizedZ P M F G k 0))) (Nat.beq extra 0))
      true (isGoalZ G M zs) = _
  rw [rec_or]
  congr 1
  cases he : Nat.beq extra 0 with
  | true =>
    have e0 : extra = 0 := Nat.eq_of_beq_eq_true he
    subst e0
    show sufK zs (fastK P M F (optimizedZ P M F G k 0)) = _
    rw [sufK_eq]
    have h := loopA_eq (disp0 P M F (optimizedZ P M F G k 0))
      (fun a b base r => dispB P M F 0 (optimizedZ P M F G k) base a b r)
      (fun a b pre t base => disp0_eq P M F _ a b pre t base) zs []
    rw [show cutsZ ([] : List Z) = 0 from rfl] at h
    show loopA (disp0 P M F (optimizedZ P M F G k 0)) (triples zs) [] 0 = _
    rw [h]
    simp [dispZ, st_eq]
  | false =>
    show sufK zs (genK P M F extra (optimizedZ P M F G k)) = _
    rw [sufK_eq]
    have h := loopA_eq (dispHf P M F extra (optimizedZ P M F G k))
      (fun a b base r => dispB P M F extra (optimizedZ P M F G k) base a b r)
      (fun a b pre t base => dispH_eq P M F extra _ a b base pre t) zs []
    rw [show cutsZ ([] : List Z) = 0 from rfl] at h
    show loopA (dispHf P M F extra (optimizedZ P M F G k)) (triples zs) [] 0 = _
    rw [h]
    simp [dispZ, st_eq]

theorem singles_map {α β : Type} (g : α → β) (l : List α) :
    singles (l.map g) = (singles l).map (fun p => (g p.1, p.2.map g)) := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [singles, ih, Function.comp_def]

theorem pairs_map {α β : Type} (g : α → β) (l : List α) :
    pairs (l.map g) = (pairs l).map (fun p => (g p.1, g p.2.1, p.2.2.map g)) := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [pairs, ih, singles_map, Function.comp_def]

theorem sepN_enc (w : W) : sepN (2 ^ 128) w.toNat = (sep w).toNat := by
  show ((w.toNat >>> 128) ^^^ w.toNat) % 2 ^ 128 = _
  rw [Nat.xor_mod_two_pow]
  simp [sep]

theorem cutsZ_enc (ws : List W) : cutsZ (ws.map enc) = (cuts ws).toNat := by
  induction ws with
  | nil => rfl
  | cons w t ih =>
    show Nat.lor (sep w).toNat (cutsZ (t.map enc)) = _
    rw [ih]; simp [cuts]

theorem beq_full (x : BitVec 128) : Nat.beq x.toNat (2 ^ 128 - 1) = (x == -1) := by
  rw [Bool.eq_iff_iff]
  simp [← BitVec.toNat_inj]

theorem beq_word (x y : W) : Nat.beq x.toNat y.toNat = (x == y) := by
  rw [Bool.eq_iff_iff]
  simp [← BitVec.toNat_inj]

theorem isGoalZ_enc (ws : List W) :
    isGoalZ goal.toNat (~~~goal).toNat (ws.map enc) = (ws == [goal] || ws == [~~~goal]) := by
  cases ws with
  | nil => rfl
  | cons w t =>
    cases t with
    | nil =>
      show bor (Nat.beq w.toNat goal.toNat) (Nat.beq w.toNat (~~~goal).toNat) = _
      rw [bor_eq, beq_word, beq_word]; simp
    | cons u t => simp [isGoalZ]

theorem tryZ_enc (extra : ℕ) (nextN : ℕ → List Z → Bool) (next : ℕ → List W → Bool)
    (hn : ∀ e l, nextN e (l.map enc) = next e l) (a b w : W) (r : List W) :
    tryZ (2 ^ 128) (2 ^ 128 - 1) extra nextN (cuts r).toNat (enc a) (enc b) (r.map enc) w.toNat =
      (((sep w ||| cuts r == -1) && next extra (w :: r)) ||
      ((extra != 0) && (((sep w ||| cuts r ||| sep a == -1) && next (extra - 1) (w :: a :: r)) ||
                         ((sep w ||| cuts r ||| sep b == -1) && next (extra - 1) (w :: b :: r)))) ||
      ((extra ≥ 2) && (sep w ||| cuts r ||| sep a ||| sep b == -1) && next (extra - 2) (w :: a :: b :: r))) := by
  have e1 : ((w.toNat, (sep w).toNat) :: r.map enc) = (w :: r).map enc := rfl
  have e2 : ((w.toNat, (sep w).toNat) :: enc a :: r.map enc) = (w :: a :: r).map enc := rfl
  have e3 : ((w.toNat, (sep w).toNat) :: enc b :: r.map enc) = (w :: b :: r).map enc := rfl
  have e4 : ((w.toNat, (sep w).toNat) :: enc a :: enc b :: r.map enc) = (w :: a :: b :: r).map enc := rfl
  have o1 : Nat.lor (sep w).toNat (cuts r).toNat = (sep w ||| cuts r).toNat := by simp
  have o2 : Nat.lor (sep w ||| cuts r).toNat (enc a).2 = (sep w ||| cuts r ||| sep a).toNat := by simp [enc]
  have o3 : Nat.lor (sep w ||| cuts r).toNat (enc b).2 = (sep w ||| cuts r ||| sep b).toNat := by simp [enc]
  have o4 : Nat.lor (sep w ||| cuts r ||| sep a).toNat (enc b).2 = (sep w ||| cuts r ||| sep a ||| sep b).toNat := by simp [enc]
  unfold tryZ
  simp only [st_eq, bor_eq, band_eq, bnot_eq]
  rw [sepN_enc, o1, o2, o3, o4, e1, e2, e3, e4, hn, hn, hn, hn, beq_full, beq_full, beq_full, beq_full]
  have hb : ∀ m : ℕ, Nat.beq (m + 1) 0 = false := fun _ => rfl
  have hl1 : Nat.ble 2 1 = false := rfl
  have hl2 : ∀ m : ℕ, Nat.ble 2 (m + 1 + 1) = true := fun m => by simp [Nat.ble_eq]
  cases extra with
  | zero => simp
  | succ m => cases m <;> simp [hb, hl1, hl2, Bool.or_assoc]

theorem dispZ_enc (extra : ℕ) (nextN : ℕ → List Z → Bool) (next : ℕ → List W → Bool)
    (hn : ∀ e l, nextN e (l.map enc) = next e l) (a b : W) (r : List W) :
    dispZ (2 ^ 128) (2 ^ 128 - 1) (2 ^ 256 - 1) extra nextN (enc a) (enc b) (r.map enc) = dispatch extra next a b r := by
  have a1 : Nat.land (enc a).1 (enc b).1 = (a &&& b).toNat := by simp [enc]
  have a2 : Nat.lor (enc a).1 (enc b).1 = (a ||| b).toNat := by simp [enc]
  have a3 : Nat.land (enc a).1 (Nat.sub (2 ^ 256 - 1) (enc b).1) = (a &&& ~~~b).toNat := by simp [enc]
  have a4 : Nat.land (enc b).1 (Nat.sub (2 ^ 256 - 1) (enc a).1) = (b &&& ~~~a).toNat := by simp [enc]
  unfold dispZ dispB
  simp only [st_eq, bor_eq]
  rw [cutsZ_enc, a1, a2, a3, a4, tryZ_enc extra nextN next hn, tryZ_enc extra nextN next hn,
    tryZ_enc extra nextN next hn, tryZ_enc extra nextN next hn]
  simp [dispatch, ops, Bool.or_assoc, BitVec.or_comm]

theorem optimizedZ_enc (k : ℕ) : ∀ (extra : ℕ) (ws : List W),
    optimizedZ (2 ^ 128) (2 ^ 128 - 1) (2 ^ 256 - 1) goal.toNat k extra (ws.map enc) = optimized k extra ws := by
  have gm : (2 ^ 128 - 1 : ℕ) = (~~~goal).toNat := by decide +kernel
  induction k with
  | zero =>
    intro extra ws
    show isGoalZ goal.toNat (2 ^ 128 - 1) (ws.map enc) = _
    rw [gm, isGoalZ_enc]; simp [optimized]
  | succ k ih =>
    intro extra ws
    rw [optimizedZ_succ, gm, isGoalZ_enc, pairs_map, List.any_map, ← gm]
    simp only [optimized]
    congr 1
    apply congrArg (fun f => List.any (pairs ws) f)
    funext p
    obtain ⟨a, b, r⟩ := p
    simpa using dispZ_enc extra _ _ ih a b r

theorem zipK_eq (P : ℕ) (ws : List ℕ) (k : List Z → Bool) :
    zipK P ws k = k (ws.map fun w => (w, sepN P w)) := by
  induction ws generalizing k with
  | nil => rfl
  | cons w t ih =>
    show st w (fun w' => st (sepN P w') fun s => zipK P t (fun r => k ((w', s) :: r))) = _
    rw [st_eq, st_eq, ih]; rfl

theorem searchZ_enc (n : ℕ) (inputs : List W) : searchZ n (inputs.map BitVec.toNat) = search n inputs := by
  have gm : (Nat.mul (Nat.sub (Nat.pow 2 128) 1) (Nat.pow 2 128)) = goal.toNat := by decide +kernel
  have hz : ((inputs.map BitVec.toNat).map fun w => (w, sepN (2 ^ 128) w)) = inputs.map enc := by
    rw [List.map_map]; apply List.map_congr_left; intro w _
    show (w.toNat, sepN (2 ^ 128) w.toNat) = enc w
    rw [sepN_enc]; rfl
  unfold searchZ search
  simp only [st_eq]
  rw [zipK_eq, gm]
  show ((List.map (fun w => (w, sepN (2 ^ 128) w)) (List.map BitVec.toNat inputs)).sublists.any _) = _
  rw [hz, List.sublists_map, List.any_map]
  apply congrArg (fun f => List.any inputs.sublists f)
  funext s
  simp only [Function.comp, forceL_eq, List.length_map, cutsZ_enc]
  rw [show Nat.sub (Nat.pow 2 128) 1 = 2 ^ 128 - 1 from rfl, show Nat.sub (Nat.pow 2 256) 1 = 2 ^ 256 - 1 from rfl,
    show Nat.pow 2 128 = 2 ^ 128 from rfl, beq_full, optimizedZ_enc, Bool.and_assoc]

theorem search_of_fast (n : ℕ) (inputs : List W) (h : searchZ n (inputs.map BitVec.toNat) = false) :
    search n inputs = false := by
  rw [← searchZ_enc]; exact h

def cP : ℕ := Nat.pow 2 128
def cM : ℕ := Nat.sub cP 1
def cF : ℕ := Nat.sub (Nat.pow 2 256) 1
def cG : ℕ := Nat.mul cM cP

def eqL (x y : List Z) : Bool :=
  List.rec (motive := fun _ => List Z → Bool)
    (fun y => List.rec (motive := fun _ => Bool) true (fun _ _ _ => false) y)
    (fun a _ ih y => List.rec (motive := fun _ => Bool) false
      (fun b t _ => band (Nat.beq a.1 b.1) (band (Nat.beq a.2 b.2) (ih t))) y) x y
def lookup (e : ℕ) (zs : List Z) (memo : List (ℕ × List Z)) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun m _ ih => bor (band (Nat.beq m.1 e) (eqL m.2 zs)) ih) memo
def optimizedM (P M F G : ℕ) (memo : List (ℕ × List Z)) (cut k : ℕ) : ℕ → List Z → Bool :=
  Nat.rec (motive := fun _ => ℕ → List Z → Bool) (fun _ zs => isGoalZ G M zs)
    (fun j ih extra zs => Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) (sufK zs (genK P M F extra ih)) (sufK zs (fastK P M F (ih 0)))
          (Nat.beq extra 0))
        true (isGoalZ G M zs))
      false (band (Nat.beq j cut) (lookup extra zs memo))) k
def zipMemo (P : ℕ) (mw : List (ℕ × List ℕ)) : (List (ℕ × List Z) → Bool) → Bool :=
  List.rec (motive := fun _ => (List (ℕ × List Z) → Bool) → Bool) (fun k => k [])
    (fun m _ ih k => st m.1 fun e => zipK P m.2 fun zs => ih (fun r => k ((e, zs) :: r))) mw
def anyRec (f : ℕ × List Z → Bool) (l : List (ℕ × List Z)) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun m _ ih => bor (f m) ih) l
def runG (mw : List (ℕ × List ℕ)) (cut k : ℕ) (group : List (ℕ × List ℕ)) : Bool :=
  st cP fun P => st cM fun M => st cF fun F => st cG fun G =>
    zipMemo P mw fun memo => zipMemo P group fun grp =>
      anyRec (fun m => optimizedM P M F G memo cut k m.1 m.2) grp
def runS (mw : List (ℕ × List ℕ)) (cut n : ℕ) (inputs : List ℕ) : Bool :=
  st cP fun P => st cM fun M => st cF fun F => st cG fun G =>
    zipMemo P mw fun memo => zipK P inputs fun zs => zs.sublists.any fun s0 => forceL s0 fun s =>
      decide (s.length ≤ n + 1) && (Nat.beq (cutsZ s) M && st (n + 1 - s.length) fun e => optimizedM P M F G memo cut n e s)
def zl (ws : List ℕ) : List Z := ws.map fun w => (w, sepN cP w)
def Dead (k e : ℕ) (ws : List ℕ) : Prop := optimizedZ cP cM cF cG k e (zl ws) = false

theorem eqL_eq : ∀ (x y : List Z), eqL x y = true → x = y := by
  intro x
  induction x with
  | nil =>
    intro y h
    cases y with
    | nil => rfl
    | cons b t => exact absurd (show false = true from h) (by decide)
  | cons a s ih =>
    intro y h
    cases y with
    | nil => exact absurd (show false = true from h) (by decide)
    | cons b t =>
      have h' : band (Nat.beq a.1 b.1) (band (Nat.beq a.2 b.2) (eqL s t)) = true := h
      rw [band_eq, band_eq] at h'
      simp only [Bool.and_eq_true] at h'
      obtain ⟨h1, h2, h3⟩ := h'
      rw [ih t h3, Prod.ext (Nat.eq_of_beq_eq_true h1) (Nat.eq_of_beq_eq_true h2)]

theorem lookup_mem (e : ℕ) (zs : List Z) : ∀ memo : List (ℕ × List Z), lookup e zs memo = true → (e, zs) ∈ memo := by
  intro memo
  induction memo with
  | nil => intro h; exact absurd (show false = true from h) (by decide)
  | cons m t ih =>
    intro h
    have h' : bor (band (Nat.beq m.1 e) (eqL m.2 zs)) (lookup e zs t) = true := h
    rw [bor_eq, band_eq] at h'
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h'
    rcases h' with ⟨h1, h2⟩ | h3
    · have hme : m = (e, zs) := Prod.ext (Nat.eq_of_beq_eq_true h1) (eqL_eq _ _ h2)
      rw [hme]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h3)

theorem optimizedM_eq (P M F G : ℕ) (memo : List (ℕ × List Z)) (cut : ℕ)
    (hm : ∀ m ∈ memo, optimizedZ P M F G (cut + 1) m.1 m.2 = false) :
    ∀ (k e : ℕ) (zs : List Z), optimizedM P M F G memo cut k e zs = optimizedZ P M F G k e zs := by
  intro k
  induction k with
  | zero => intro e zs; rfl
  | succ j ih =>
    intro e zs
    have hfun : optimizedM P M F G memo cut j = optimizedZ P M F G j := funext fun e => funext fun zs => ih e zs
    show Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool)
          (Bool.rec (motive := fun _ => Bool) (sufK zs (genK P M F e (optimizedM P M F G memo cut j)))
            (sufK zs (fastK P M F (optimizedM P M F G memo cut j 0))) (Nat.beq e 0))
          true (isGoalZ G M zs))
        false (band (Nat.beq j cut) (lookup e zs memo)) = optimizedZ P M F G (j + 1) e zs
    rw [hfun]
    cases hc : band (Nat.beq j cut) (lookup e zs memo) with
    | false => rfl
    | true =>
      rw [band_eq] at hc
      simp only [Bool.and_eq_true] at hc
      have hj := Nat.eq_of_beq_eq_true hc.1
      have hd := hm _ (lookup_mem e zs memo hc.2)
      subst hj
      exact hd.symm

theorem zipMemo_eq (P : ℕ) (mw : List (ℕ × List ℕ)) (k : List (ℕ × List Z) → Bool) :
    zipMemo P mw k = k (mw.map fun m => (m.1, m.2.map fun w => (w, sepN P w))) := by
  induction mw generalizing k with
  | nil => rfl
  | cons m t ih =>
    show st m.1 (fun e => zipK P m.2 fun zs => zipMemo P t (fun r => k ((e, zs) :: r))) = _
    rw [st_eq, zipK_eq, ih]; rfl

theorem anyRec_false (f : ℕ × List Z → Bool) : ∀ l : List (ℕ × List Z), anyRec f l = false → ∀ m ∈ l, f m = false := by
  intro l
  induction l with
  | nil => intro _ m hm; cases hm
  | cons a t ih =>
    intro h m hm
    have h' : bor (f a) (anyRec f t) = false := h
    rw [bor_eq] at h'
    simp only [Bool.or_eq_false_iff] at h'
    rcases List.mem_cons.mp hm with rfl | ht
    · exact h'.1
    · exact ih h'.2 m ht

theorem memo_dead (mw : List (ℕ × List ℕ)) (k : ℕ) (hm : ∀ m ∈ mw, Dead k m.1 m.2) :
    ∀ x ∈ (mw.map fun m => (m.1, m.2.map fun w => (w, sepN cP w))), optimizedZ cP cM cF cG k x.1 x.2 = false := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  exact hm y hy

theorem dead_group (mw : List (ℕ × List ℕ)) (cut k : ℕ) (group : List (ℕ × List ℕ))
    (hm : ∀ m ∈ mw, Dead (cut + 1) m.1 m.2) (h : runG mw cut k group = false) : ∀ m ∈ group, Dead k m.1 m.2 := by
  unfold runG at h
  simp only [st_eq, zipMemo_eq] at h
  intro m hmem
  have hd := anyRec_false _ _ h (m.1, m.2.map fun w => (w, sepN cP w)) (List.mem_map.mpr ⟨m, hmem, rfl⟩)
  rw [optimizedM_eq _ _ _ _ _ _ (memo_dead mw (cut + 1) hm)] at hd
  exact hd

theorem searchZ_c (n : ℕ) (inputs : List ℕ) : searchZ n inputs = ((zl inputs).sublists.any fun s =>
    decide (s.length ≤ n + 1) && (Nat.beq (cutsZ s) cM && optimizedZ cP cM cF cG n (n + 1 - s.length) s)) := by
  unfold searchZ
  simp only [st_eq, zipK_eq, forceL_eq]
  rfl

theorem search_of_run (mw : List (ℕ × List ℕ)) (cut n : ℕ) (inputs : List ℕ)
    (hm : ∀ m ∈ mw, Dead (cut + 1) m.1 m.2) (h : runS mw cut n inputs = false) : searchZ n inputs = false := by
  rw [searchZ_c]
  unfold runS at h
  simp only [st_eq, zipMemo_eq, zipK_eq, forceL_eq, optimizedM_eq _ _ _ _ _ _ (memo_dead mw (cut + 1) hm)] at h
  exact h

theorem all_nil {p : ℕ × List ℕ → Prop} : ∀ m ∈ ([] : List (ℕ × List ℕ)), p m := by
  intro m hm; cases hm

theorem all_append {p : ℕ × List ℕ → Prop} {l1 l2 : List (ℕ × List ℕ)} (h1 : ∀ m ∈ l1, p m) (h2 : ∀ m ∈ l2, p m) :
    ∀ m ∈ l1 ++ l2, p m := by
  intro m hm
  rcases List.mem_append.mp hm with h | h
  · exact h1 m h
  · exact h2 m h


def tbl : ℕ := 12294977068351981781

def target (x : Fin 6 → Bool) : Bool :=
  Nat.testBit tbl (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

def evalF (w : List ((Fin 6 → Bool) → Bool)) (g : Gate) : (Fin 6 → Bool) → Bool :=
  fun x => g.op.eval (g.inputs.map fun i => (w.getD i (fun _ => false)) x)

def constOn (v : Fin 6) (c : Bool) (f : (Fin 6 → Bool) → Bool) : Prop :=
  ∃ b : Bool, ∀ x : Fin 6 → Bool, x v = c → f x = b

def noDep (v : Fin 6) (f : (Fin 6 → Bool) → Bool) : Prop :=
  ∀ x y : Fin 6 → Bool, (∀ j, j ≠ v → x j = y j) → f x = f y

def killedGate (v : Fin 6) (c : Bool) (wf : List ((Fin 6 → Bool) → Bool)) (g : Gate) : Prop :=
  isBinary g = true ∧ (g.inputs.length < 2 ∨ ∃ i ∈ g.inputs, constOn v c (wf.getD i (fun _ => false)))

noncomputable def killedCount (v : Fin 6) (c : Bool) : List ((Fin 6 → Bool) → Bool) → List Gate → ℕ
  | _, [] => 0
  | wf, g :: gs =>
    (@ite ℕ (killedGate v c wf g) (Classical.propDecidable _) 1 0) +
      killedCount v c (wf ++ [evalF wf g]) gs

theorem killedCount_cons_of_pos {v : Fin 6} {c : Bool} {wf : List ((Fin 6 → Bool) → Bool)} {g : Gate} {gs : List Gate}
    (h : killedGate v c wf g) :
    killedCount v c wf (g :: gs) = 1 + killedCount v c (wf ++ [evalF wf g]) gs := by
  dsimp only [killedCount]
  simp only [h, ite_true]

theorem killedCount_cons_of_neg {v : Fin 6} {c : Bool} {wf : List ((Fin 6 → Bool) → Bool)} {g : Gate} {gs : List Gate}
    (h : ¬ killedGate v c wf g) :
    killedCount v c wf (g :: gs) = killedCount v c (wf ++ [evalF wf g]) gs := by
  dsimp only [killedCount]
  simp only [h, ite_false, Nat.zero_add]

theorem killedCount_le_binaryCost (v : Fin 6) (c : Bool) :
    ∀ (wf : List ((Fin 6 → Bool) → Bool)) (gs : List Gate), killedCount v c wf gs ≤ binaryCost gs
  | _, [] => Nat.le_refl 0
  | wf, g :: gs => by
    by_cases hk : killedGate v c wf g
    · rw [killedCount_cons_of_pos hk]
      have hb : binaryCost (g :: gs) = binaryCost gs + 1 := by simp [binaryCost, hk.1]
      have ih := killedCount_le_binaryCost v c (wf ++ [evalF wf g]) gs
      omega
    · rw [killedCount_cons_of_neg hk]
      have ih := killedCount_le_binaryCost v c (wf ++ [evalF wf g]) gs
      have hle : binaryCost gs ≤ binaryCost (g :: gs) := by
        cases hbin : isBinary g <;> simp [binaryCost, hbin]
      omega

def agreeW (full : List W) (wf : List ((Fin 6 → Bool) → Bool)) (ww : List W) : Prop :=
  wf.length = ww.length ∧
  ∀ (i : ℕ) (k : Fin 256), (ww.getD i 0)[k.val] = (wf.getD i (fun _ => false)) (fun j : Fin 6 => (full.getD j.val 0)[k.val])

theorem agreeW_snoc {full : List W} {wf : List ((Fin 6 → Bool) → Bool)} {ww : List W}
    (hag : agreeW full wf ww) (g : Gate) (hg : legal g) :
    agreeW full (wf ++ [evalF wf g]) (ww ++ [action ww g]) := by
  refine ⟨by simp [hag.1], fun i k => ?_⟩
  by_cases hi : i < wf.length
  · have hiw : i < ww.length := hag.1 ▸ hi
    rw [List.getD_append _ _ _ _ hi, List.getD_append _ _ _ _ hiw]
    exact hag.2 i k
  · by_cases heq : i = wf.length
    · subst heq
      rw [List.getD_append_right _ _ _ _ (Nat.le_refl _), hag.1, List.getD_append_right _ _ _ _ (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getD_cons_zero]
      have hsp := action_spec ww g hg k
      have hlen : (ww.map (bit k)).length = ww.length := List.length_map _
      have hget := congrArg (fun l : List Bool => l.getD ww.length false) hsp
      rw [step, List.getD_append_right _ _ _ _ (by rw [hlen]), hlen, Nat.sub_self, List.getD_cons_zero] at hget
      rw [List.map_append, List.map_singleton, List.getD_append_right _ _ _ _ (by rw [hlen]), hlen, Nat.sub_self, List.getD_cons_zero] at hget
      change (action ww g)[k.val] = evalF wf g (fun j : Fin 6 => (full.getD j.val 0)[k.val])
      rw [← show bit k (action ww g) = (action ww g)[k.val] from rfl, ← hget]
      unfold evalF
      congr 1
      apply List.map_congr_left
      intro idx _
      rw [read_bit]
      exact hag.2 idx k
    · have hgt : (wf ++ [evalF wf g]).length ≤ i := by simp; omega
      have hgtw : (ww ++ [action ww g]).length ≤ i := by simp [← hag.1]; omega
      rw [List.getD_eq_default _ _ hgt, List.getD_eq_default _ _ hgtw]
      change (0#256)[k.val] = false
      simp

theorem w_not_zero_bit (j : ℕ) (hj : j < 256) : (~~~(0 : W))[j] = true := by
  rw [BitVec.getElem_not]
  change !(0#256)[j] = true
  simp

theorem constOn_word {v : Fin 6} {c : Bool} {full : List W} (hvc : full.getD v.val 0 = if c then ~~~0 else 0)
    {wf : List ((Fin 6 → Bool) → Bool)} {ww : List W} (hag : agreeW full wf ww)
    {i : ℕ} (hc : constOn v c (wf.getD i (fun _ => false))) :
    ww.getD i 0 = 0 ∨ ww.getD i 0 = ~~~0 := by
  obtain ⟨b, hb⟩ := hc
  have hbit : ∀ k : Fin 256, (ww.getD i 0)[k.val] = b := by
    intro k
    rw [hag.2 i k]
    apply hb
    rw [hvc]
    cases c
    · change (0#256)[k.val] = false; simp
    · exact w_not_zero_bit k.val k.isLt
  cases b
  · left
    apply BitVec.eq_of_getElem_eq
    intro j hj
    rw [hbit ⟨j, hj⟩]
    change false = (0#256)[j]; simp
  · right
    apply BitVec.eq_of_getElem_eq
    intro j hj
    rw [hbit ⟨j, hj⟩, w_not_zero_bit j hj]

theorem w_and_all1 (x : W) : x &&& ~~~(0 : W) = x := BitVec.and_allOnes
theorem w_all1_and (x : W) : ~~~(0 : W) &&& x = x := BitVec.allOnes_and
theorem w_or_all1 (x : W) : x ||| ~~~(0 : W) = ~~~(0 : W) := BitVec.or_allOnes
theorem w_all1_or (x : W) : ~~~(0 : W) ||| x = ~~~(0 : W) := BitVec.allOnes_or
theorem w_zero_and (x : W) : (0 : W) &&& x = 0 := BitVec.zero_and
theorem w_and_zero (x : W) : x &&& (0 : W) = 0 := BitVec.and_zero
theorem w_zero_or (x : W) : (0 : W) ||| x = x := BitVec.zero_or
theorem w_or_zero (x : W) : x ||| (0 : W) = x := BitVec.or_zero

set_option maxRecDepth 5000 in
theorem gate_killed_holds {v : Fin 6} {c : Bool} {full : List W} (hvc : full.getD v.val 0 = if c then ~~~0 else 0)
    {wf : List ((Fin 6 → Bool) → Bool)} {ww : List W} {av : Finset W}
    (hag : agreeW full wf ww) (hw : ∀ u ∈ ww, holds av u)
    (g : Gate) (hg : legal g) (hk : killedGate v c wf g) :
    holds av (action ww g) := by
  obtain ⟨op, args⟩ := g
  obtain ⟨hop, cap⟩ := hg
  obtain ⟨hbin, harg⟩ := hk
  change op = .and ∨ op = .or ∨ op = .not at hop
  change args.length ≤ 2 at cap
  rcases hop with rfl | rfl | rfl
  · rcases args with _ | ⟨i, _ | ⟨j, _ | ⟨u, t⟩⟩⟩
    · simp [action]; exact .inr (.inl rfl)
    · simp only [action, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, w_and_all1]
      exact available_read hw i
    · rcases harg with hlt | ⟨idx, hidx, hconst⟩
      · simp at hlt
      · simp only [action, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, w_and_all1]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hidx
        rcases hidx with rfl | rfl
        · rcases constOn_word hvc hag hconst with hz | ho
          · rw [hz, w_zero_and]; exact .inl rfl
          · rw [ho, w_all1_and]; exact available_read hw j
        · rcases constOn_word hvc hag hconst with hz | ho
          · rw [hz, w_and_zero]; exact .inl rfl
          · rw [ho, w_and_all1]; exact available_read hw i
    · simp at cap
  · rcases args with _ | ⟨i, _ | ⟨j, _ | ⟨u, t⟩⟩⟩
    · simp [action]; exact .inl rfl
    · simp only [action, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, w_or_zero]
      exact available_read hw i
    · rcases harg with hlt | ⟨idx, hidx, hconst⟩
      · simp at hlt
      · simp only [action, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, w_or_zero]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hidx
        rcases hidx with rfl | rfl
        · rcases constOn_word hvc hag hconst with hz | ho
          · rw [hz, w_zero_or]; exact available_read hw j
          · rw [ho, w_all1_or]; exact .inr (.inl rfl)
        · rcases constOn_word hvc hag hconst with hz | ho
          · rw [hz, w_or_zero]; exact available_read hw i
          · rw [ho, w_or_all1]; exact .inr (.inl rfl)
    · simp at cap
  · simp [isBinary] at hbin

set_option maxRecDepth 4000 in
theorem compile_saved (v : Fin 6) (c : Bool) (full : List W) (hvc : full.getD v.val 0 = if c then ~~~0 else 0)
    (gs : List Gate) (out : ℕ) (hg : ∀ g ∈ gs, legal g)
    (wf : List ((Fin 6 → Bool) → Bool)) (ww : List W) (av : Finset W)
    (hag : agreeW full wf ww) (hw : ∀ u ∈ ww, holds av u)
    (he : ∀ k, (gs.foldl step (ww.map (bit k))).getD out false = bit k (~~~goal)) :
    ∃ t, (t = goal ∨ t = ~~~goal) ∧ build basicOps t (binaryCost gs - killedCount v c wf gs) av := by
  induction gs generalizing wf ww av with
  | nil =>
    have hv : ww.getD out 0 = ~~~goal := by
      apply BitVec.eq_of_getElem_eq
      intro i hi
      simpa only [List.foldl_nil, read_bit, bit] using he ⟨i, hi⟩
    have h := hv ▸ available_read hw out
    rcases h with zero | ones | ⟨t, ht, eq | eq⟩
    · exact False.elim ((by decide : ~~~goal ≠ 0) zero)
    · exact False.elim ((by decide : ~~~goal ≠ ~~~0) ones)
    · exact ⟨t, .inr eq.symm, ht⟩
    · exact ⟨t, .inl (by simpa only [BitVec.not_not] using congrArg (fun w : W => ~~~w) eq.symm), ht⟩
  | cons g gs ih =>
    let z := action ww g
    let zf := evalF wf g
    have hlg := hg g (by simp)
    have stepOK := action_spec ww g hlg
    have nextEval : ∀ k, (gs.foldl step ((ww ++ [z]).map (bit k))).getD out false = bit k (~~~goal) := by
      intro k; simpa only [List.foldl_cons, stepOK] using he k
    have hag' := agreeW_snoc hag g hlg
    have tail := ih (fun t ht => hg t (by simp [ht])) (wf ++ [zf]) (ww ++ [z])
    have cont (A : Finset W) (hold : ∀ u ∈ ww, holds A u) (new : holds A z) :=
      tail A hag' (by
        intro u hu
        rcases List.mem_append.mp hu with hu | hu
        · exact hold u hu
        · exact (List.mem_singleton.mp hu) ▸ new) nextEval
    have stepClass := gate_reach ww av hw g hlg
    cases neg : isBinary g
    · have hnk : ¬ killedGate v c wf g := fun hk => by have h1 := hk.1; rw [neg] at h1; exact Bool.noConfusion h1
      rw [killedCount_cons_of_neg hnk]
      simp only [neg, Bool.false_eq_true, ite_false] at stepClass
      simpa [binaryCost, neg] using cont av hw stepClass
    · have len : binaryCost (g :: gs) = binaryCost gs + 1 := by simp [binaryCost, neg]
      by_cases hk : killedGate v c wf g
      · rw [killedCount_cons_of_pos hk, len]
        have hsub : binaryCost gs + 1 - (1 + killedCount v c (wf ++ [zf]) gs) = binaryCost gs - killedCount v c (wf ++ [zf]) gs := by omega
        rw [hsub]
        exact cont av hw (gate_killed_holds hvc hag hw g hlg hk)
      · rw [killedCount_cons_of_neg hk, len]
        have hle := killedCount_le_binaryCost v c (wf ++ [zf]) gs
        have hsub : binaryCost gs + 1 - killedCount v c (wf ++ [zf]) gs = (binaryCost gs - killedCount v c (wf ++ [zf]) gs) + 1 := by omega
        rw [hsub]
        simp only [neg, ite_true] at stepClass
        rcases stepClass with existing | ⟨a, ha, b, hb, ne, new, op, rep⟩
        · obtain ⟨t, ht, run⟩ := cont av hw existing
          exact ⟨t, ht, Or.inl run⟩
        · obtain ⟨t, ht, run⟩ := cont (insert new av) (fun u hu => holds_insert (hw u hu)) rep
          exact ⟨t, ht, Or.inr ⟨a, ha, b, hb, ne, new, op, run⟩⟩

theorem evalF_fold_eval (gs : List Gate) (wf : List ((Fin 6 → Bool) → Bool)) (x : Fin 6 → Bool) :
    (gs.foldl (fun w g => w ++ [evalF w g]) wf).map (fun f => f x) = gs.foldl step (wf.map (fun f => f x)) := by
  induction gs generalizing wf with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    rw [ih]
    congr 1
    simp only [List.map_append, List.map_singleton, step, evalF]
    congr 3
    apply List.map_congr_left
    intro i _
    by_cases hi : i < wf.length
    · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi]
    · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_none (Nat.le_of_not_gt hi)]

theorem getD_inv {P : ((Fin 6 → Bool) → Bool) → Prop} (hfalse : P (fun _ => false))
    {wf : List ((Fin 6 → Bool) → Bool)} (hw : ∀ f ∈ wf, P f) (i : ℕ) :
    P (wf.getD i (fun _ => false)) := by
  by_cases hi : i < wf.length
  · exact hw _ (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi])
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt hi)]; exact hfalse

theorem constOn_false_fn (v : Fin 6) (c : Bool) : constOn v c (fun _ => false) := ⟨false, fun _ _ => rfl⟩

theorem evalF_and2 (wf : List ((Fin 6 → Bool) → Bool)) (g : Gate) (hop : g.op = .and) (i j : ℕ) (hargs : g.inputs = [i, j]) (x : Fin 6 → Bool) :
    evalF wf g x = (wf.getD i (fun _ => false) x && wf.getD j (fun _ => false) x) := by
  simp only [evalF, hop, hargs, GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, Bool.and_true, id_eq]

theorem evalF_or2 (wf : List ((Fin 6 → Bool) → Bool)) (g : Gate) (hop : g.op = .or) (i j : ℕ) (hargs : g.inputs = [i, j]) (x : Fin 6 → Bool) :
    evalF wf g x = (wf.getD i (fun _ => false) x || wf.getD j (fun _ => false) x) := by
  simp only [evalF, hop, hargs, GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, Bool.or_false, id_eq]

theorem evalF_not_inv {v : Fin 6} {c : Bool} {wf : List ((Fin 6 → Bool) → Bool)}
    (hw : ∀ f ∈ wf, constOn v c f ∨ noDep v f) (g : Gate) (hop : g.op = .not) :
    constOn v c (evalF wf g) ∨ noDep v (evalF wf g) := by
  cases hargs : g.inputs with
  | nil => right; intro x y _; simp only [evalF, hop, hargs, GateOp.eval, List.map_nil]
  | cons i rest =>
    rcases getD_inv (Or.inl (constOn_false_fn v c)) hw i with ⟨b, hb⟩ | hnd
    · left; refine ⟨!b, fun x hx => ?_⟩
      simp only [evalF, hop, hargs, GateOp.eval, List.map_cons, List.headD_cons, hb x hx]
    · right; intro x y hxy
      simp only [evalF, hop, hargs, GateOp.eval, List.map_cons, List.headD_cons, hnd x y hxy]

theorem evalF_not_inv2 {v : Fin 6} {wf : List ((Fin 6 → Bool) → Bool)}
    (hw : ∀ f ∈ wf, (constOn v false f ∧ constOn v true f) ∨ noDep v f) (g : Gate) (hop : g.op = .not) :
    (constOn v false (evalF wf g) ∧ constOn v true (evalF wf g)) ∨ noDep v (evalF wf g) := by
  cases hargs : g.inputs with
  | nil => right; intro x y _; simp only [evalF, hop, hargs, GateOp.eval, List.map_nil]
  | cons i rest =>
    rcases getD_inv (Or.inl ⟨constOn_false_fn v false, constOn_false_fn v true⟩) hw i with ⟨⟨b0, hb0⟩, ⟨b1, hb1⟩⟩ | hnd
    · left; refine ⟨⟨!b0, fun x hx => ?_⟩, ⟨!b1, fun x hx => ?_⟩⟩
      · simp only [evalF, hop, hargs, GateOp.eval, List.map_cons, List.headD_cons, hb0 x hx]
      · simp only [evalF, hop, hargs, GateOp.eval, List.map_cons, List.headD_cons, hb1 x hx]
    · right; intro x y hxy
      simp only [evalF, hop, hargs, GateOp.eval, List.map_cons, List.headD_cons, hnd x y hxy]

theorem zero_killed_inv (v : Fin 6) (c : Bool) (gs : List Gate) (hg : ∀ g ∈ gs, legal g) :
    ∀ (wf : List ((Fin 6 → Bool) → Bool)),
      (∀ f ∈ wf, constOn v c f ∨ noDep v f) →
      killedCount v c wf gs = 0 →
      ∀ f ∈ gs.foldl (fun w g => w ++ [evalF w g]) wf, constOn v c f ∨ noDep v f := by
  induction gs with
  | nil => intro wf hw _; exact hw
  | cons g gs ih =>
    intro wf hw hkc
    have hlg := hg g (by simp)
    have hnk : ¬ killedGate v c wf g := by
      intro hk; rw [killedCount_cons_of_pos hk] at hkc; omega
    rw [killedCount_cons_of_neg hnk] at hkc
    have hnew : constOn v c (evalF wf g) ∨ noDep v (evalF wf g) := by
      rcases hlg.1 with hop | hop | hop
      · have hbin : isBinary g = true := by simp [isBinary, hop]
        have hlen : ¬ (g.inputs.length < 2) := fun hlt => hnk ⟨hbin, Or.inl hlt⟩
        have hcap := hlg.2
        cases hargs : g.inputs with
        | nil => rw [hargs] at hlen; simp at hlen
        | cons i r1 =>
          cases r1 with
          | nil => rw [hargs] at hlen; simp at hlen
          | cons j r2 =>
            cases r2 with
            | nil =>
              have hi_nc : ¬ constOn v c (wf.getD i (fun _ => false)) := fun hc => hnk ⟨hbin, Or.inr ⟨i, by simp [hargs], hc⟩⟩
              have hj_nc : ¬ constOn v c (wf.getD j (fun _ => false)) := fun hc => hnk ⟨hbin, Or.inr ⟨j, by simp [hargs], hc⟩⟩
              have hi_nd := (getD_inv (Or.inl (constOn_false_fn v c)) hw i).resolve_left hi_nc
              have hj_nd := (getD_inv (Or.inl (constOn_false_fn v c)) hw j).resolve_left hj_nc
              right; intro x y hxy; rw [evalF_and2 wf g hop i j hargs, evalF_and2 wf g hop i j hargs, hi_nd x y hxy, hj_nd x y hxy]
            | cons _ _ => rw [hargs] at hcap; simp at hcap
      · have hbin : isBinary g = true := by simp [isBinary, hop]
        have hlen : ¬ (g.inputs.length < 2) := fun hlt => hnk ⟨hbin, Or.inl hlt⟩
        have hcap := hlg.2
        cases hargs : g.inputs with
        | nil => rw [hargs] at hlen; simp at hlen
        | cons i r1 =>
          cases r1 with
          | nil => rw [hargs] at hlen; simp at hlen
          | cons j r2 =>
            cases r2 with
            | nil =>
              have hi_nc : ¬ constOn v c (wf.getD i (fun _ => false)) := fun hc => hnk ⟨hbin, Or.inr ⟨i, by simp [hargs], hc⟩⟩
              have hj_nc : ¬ constOn v c (wf.getD j (fun _ => false)) := fun hc => hnk ⟨hbin, Or.inr ⟨j, by simp [hargs], hc⟩⟩
              have hi_nd := (getD_inv (Or.inl (constOn_false_fn v c)) hw i).resolve_left hi_nc
              have hj_nd := (getD_inv (Or.inl (constOn_false_fn v c)) hw j).resolve_left hj_nc
              right; intro x y hxy; rw [evalF_or2 wf g hop i j hargs, evalF_or2 wf g hop i j hargs, hi_nd x y hxy, hj_nd x y hxy]
            | cons _ _ => rw [hargs] at hcap; simp at hcap
      · exact evalF_not_inv hw g hop
    apply ih (fun t ht => hg t (by simp [ht])) (wf ++ [evalF wf g]) _ hkc
    intro f hf
    rcases List.mem_append.mp hf with hf | hf
    · exact hw f hf
    · exact (List.mem_singleton.mp hf) ▸ hnew

theorem one_killed_of_out {v : Fin 6} {c : Bool} {gs : List Gate} {out : ℕ}
    (hg : ∀ g ∈ gs, legal g) {wf : List ((Fin 6 → Bool) → Bool)}
    (hw : ∀ f ∈ wf, constOn v c f ∨ noDep v f)
    (hnc : ¬ constOn v c ((gs.foldl (fun w g => w ++ [evalF w g]) wf).getD out (fun _ => false)))
    (hnd : ¬ noDep v ((gs.foldl (fun w g => w ++ [evalF w g]) wf).getD out (fun _ => false))) :
    1 ≤ killedCount v c wf gs := by
  by_contra hlt
  have h0 : killedCount v c wf gs = 0 := by omega
  have hall := zero_killed_inv v c gs hg wf hw h0
  rcases getD_inv (Or.inl (constOn_false_fn v c)) hall out with hc | hd
  · exact hnc hc
  · exact hnd hd

theorem two_killed_step {v : Fin 6} {wf : List ((Fin 6 → Bool) → Bool)}
    (hw : ∀ f ∈ wf, (constOn v false f ∧ constOn v true f) ∨ noDep v f)
    (g : Gate) (hlg : legal g) (hbin : isBinary g = true)
    (hk : killedGate v false wf g ∨ killedGate v true wf g) :
    ∃ c : Bool, killedGate v c wf g ∧ (constOn v c (evalF wf g) ∨ noDep v (evalF wf g)) := by
  have hw0 : ∀ f ∈ wf, constOn v false f ∨ noDep v f := fun f hf =>
    (hw f hf).elim (fun h => Or.inl h.1) Or.inr
  rcases hlg.1 with hop | hop | hop
  · cases hargs : g.inputs with
    | nil =>
      refine ⟨false, ⟨hbin, Or.inl (by simp [hargs])⟩, Or.inl ⟨true, fun _ _ => by simp only [evalF, hop, hargs, GateOp.eval, List.map_nil, List.all_nil]⟩⟩
    | cons i r1 =>
      cases r1 with
      | nil =>
        refine ⟨false, ⟨hbin, Or.inl (by simp [hargs])⟩, ?_⟩
        rcases getD_inv (Or.inl (constOn_false_fn v false)) hw0 i with ⟨b, hb⟩ | hnd
        · exact Or.inl ⟨b, fun x hx => by simp only [evalF, hop, hargs, GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, Bool.and_true, id_eq, hb x hx]⟩
        · exact Or.inr (fun x y hxy => by simp only [evalF, hop, hargs, GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, Bool.and_true, id_eq, hnd x y hxy])
      | cons j r2 =>
        cases r2 with
        | nil =>
          have hmem : (constOn v false (wf.getD i (fun _ => false)) ∧ constOn v true (wf.getD i (fun _ => false))) ∨
              (constOn v false (wf.getD j (fun _ => false)) ∧ constOn v true (wf.getD j (fun _ => false))) := by
            rcases hk with ⟨_, hlt | ⟨idx, hidx, hc⟩⟩ | ⟨_, hlt | ⟨idx, hidx, hc⟩⟩
            · rw [hargs] at hlt; simp at hlt
            · simp only [hargs, List.mem_cons, List.not_mem_nil, or_false] at hidx
              rcases hidx with rfl | rfl
              · left; rcases getD_inv (Or.inl ⟨constOn_false_fn v false, constOn_false_fn v true⟩) hw idx with h2 | hnd
                · exact h2
                · exact ⟨hc, by obtain ⟨b, hb⟩ := hc; exact ⟨b, fun x _ => by rw [hnd x (fun u => if u = v then false else x u) (fun u hu => by simp [hu])]; exact hb _ (by simp)⟩⟩
              · right; rcases getD_inv (Or.inl ⟨constOn_false_fn v false, constOn_false_fn v true⟩) hw idx with h2 | hnd
                · exact h2
                · exact ⟨hc, by obtain ⟨b, hb⟩ := hc; exact ⟨b, fun x _ => by rw [hnd x (fun u => if u = v then false else x u) (fun u hu => by simp [hu])]; exact hb _ (by simp)⟩⟩
            · rw [hargs] at hlt; simp at hlt
            · simp only [hargs, List.mem_cons, List.not_mem_nil, or_false] at hidx
              rcases hidx with rfl | rfl
              · left; rcases getD_inv (Or.inl ⟨constOn_false_fn v false, constOn_false_fn v true⟩) hw idx with h2 | hnd
                · exact h2
                · exact ⟨by obtain ⟨b, hb⟩ := hc; exact ⟨b, fun x _ => by rw [hnd x (fun u => if u = v then true else x u) (fun u hu => by simp [hu])]; exact hb _ (by simp)⟩, hc⟩
              · right; rcases getD_inv (Or.inl ⟨constOn_false_fn v false, constOn_false_fn v true⟩) hw idx with h2 | hnd
                · exact h2
                · exact ⟨by obtain ⟨b, hb⟩ := hc; exact ⟨b, fun x _ => by rw [hnd x (fun u => if u = v then true else x u) (fun u hu => by simp [hu])]; exact hb _ (by simp)⟩, hc⟩
          rcases hmem with ⟨⟨b0, hb0⟩, ⟨b1, hb1⟩⟩ | ⟨⟨b0, hb0⟩, ⟨b1, hb1⟩⟩
          · cases b0
            · refine ⟨false, ⟨hbin, Or.inr ⟨i, by simp [hargs], ⟨false, hb0⟩⟩⟩, Or.inl ⟨false, fun x hx => by rw [evalF_and2 wf g hop i j hargs, hb0 x hx]; rfl⟩⟩
            · cases b1
              · refine ⟨true, ⟨hbin, Or.inr ⟨i, by simp [hargs], ⟨false, hb1⟩⟩⟩, Or.inl ⟨false, fun x hx => by rw [evalF_and2 wf g hop i j hargs, hb1 x hx]; rfl⟩⟩
              · refine ⟨false, ⟨hbin, Or.inr ⟨i, by simp [hargs], ⟨true, hb0⟩⟩⟩, ?_⟩
                rcases getD_inv (Or.inl (constOn_false_fn v false)) hw0 j with ⟨bj, hbj⟩ | hnd
                · exact Or.inl ⟨bj, fun x hx => by rw [evalF_and2 wf g hop i j hargs, hb0 x hx, hbj x hx]; simp⟩
                · right; intro x y hxy
                  have hx : wf.getD i (fun _ => false) x = true := by cases hxv : x v; exact hb0 x hxv; exact hb1 x hxv
                  have hy : wf.getD i (fun _ => false) y = true := by cases hyv : y v; exact hb0 y hyv; exact hb1 y hyv
                  rw [evalF_and2 wf g hop i j hargs, evalF_and2 wf g hop i j hargs, hx, hy, hnd x y hxy]
          · cases b0
            · refine ⟨false, ⟨hbin, Or.inr ⟨j, by simp [hargs], ⟨false, hb0⟩⟩⟩, Or.inl ⟨false, fun x hx => by rw [evalF_and2 wf g hop i j hargs, hb0 x hx]; simp⟩⟩
            · cases b1
              · refine ⟨true, ⟨hbin, Or.inr ⟨j, by simp [hargs], ⟨false, hb1⟩⟩⟩, Or.inl ⟨false, fun x hx => by rw [evalF_and2 wf g hop i j hargs, hb1 x hx]; simp⟩⟩
              · refine ⟨false, ⟨hbin, Or.inr ⟨j, by simp [hargs], ⟨true, hb0⟩⟩⟩, ?_⟩
                rcases getD_inv (Or.inl (constOn_false_fn v false)) hw0 i with ⟨bi, hbi⟩ | hnd
                · exact Or.inl ⟨bi, fun x hx => by rw [evalF_and2 wf g hop i j hargs, hb0 x hx, hbi x hx]; simp⟩
                · right; intro x y hxy
                  have hx : wf.getD j (fun _ => false) x = true := by cases hxv : x v; exact hb0 x hxv; exact hb1 x hxv
                  have hy : wf.getD j (fun _ => false) y = true := by cases hyv : y v; exact hb0 y hyv; exact hb1 y hyv
                  rw [evalF_and2 wf g hop i j hargs, evalF_and2 wf g hop i j hargs, hx, hy, hnd x y hxy]
        | cons _ _ => have hc := hlg.2; rw [hargs] at hc; simp at hc
  · cases hargs : g.inputs with
    | nil =>
      refine ⟨false, ⟨hbin, Or.inl (by simp [hargs])⟩, Or.inl ⟨false, fun _ _ => by simp only [evalF, hop, hargs, GateOp.eval, List.map_nil, List.any_nil]⟩⟩
    | cons i r1 =>
      cases r1 with
      | nil =>
        refine ⟨false, ⟨hbin, Or.inl (by simp [hargs])⟩, ?_⟩
        rcases getD_inv (Or.inl (constOn_false_fn v false)) hw0 i with ⟨b, hb⟩ | hnd
        · exact Or.inl ⟨b, fun x hx => by simp only [evalF, hop, hargs, GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, Bool.or_false, id_eq, hb x hx]⟩
        · exact Or.inr (fun x y hxy => by simp only [evalF, hop, hargs, GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, Bool.or_false, id_eq, hnd x y hxy])
      | cons j r2 =>
        cases r2 with
        | nil =>
          have hmem : (constOn v false (wf.getD i (fun _ => false)) ∧ constOn v true (wf.getD i (fun _ => false))) ∨
              (constOn v false (wf.getD j (fun _ => false)) ∧ constOn v true (wf.getD j (fun _ => false))) := by
            rcases hk with ⟨_, hlt | ⟨idx, hidx, hc⟩⟩ | ⟨_, hlt | ⟨idx, hidx, hc⟩⟩
            · rw [hargs] at hlt; simp at hlt
            · simp only [hargs, List.mem_cons, List.not_mem_nil, or_false] at hidx
              rcases hidx with rfl | rfl
              · left; rcases getD_inv (Or.inl ⟨constOn_false_fn v false, constOn_false_fn v true⟩) hw idx with h2 | hnd
                · exact h2
                · exact ⟨hc, by obtain ⟨b, hb⟩ := hc; exact ⟨b, fun x _ => by rw [hnd x (fun u => if u = v then false else x u) (fun u hu => by simp [hu])]; exact hb _ (by simp)⟩⟩
              · right; rcases getD_inv (Or.inl ⟨constOn_false_fn v false, constOn_false_fn v true⟩) hw idx with h2 | hnd
                · exact h2
                · exact ⟨hc, by obtain ⟨b, hb⟩ := hc; exact ⟨b, fun x _ => by rw [hnd x (fun u => if u = v then false else x u) (fun u hu => by simp [hu])]; exact hb _ (by simp)⟩⟩
            · rw [hargs] at hlt; simp at hlt
            · simp only [hargs, List.mem_cons, List.not_mem_nil, or_false] at hidx
              rcases hidx with rfl | rfl
              · left; rcases getD_inv (Or.inl ⟨constOn_false_fn v false, constOn_false_fn v true⟩) hw idx with h2 | hnd
                · exact h2
                · exact ⟨by obtain ⟨b, hb⟩ := hc; exact ⟨b, fun x _ => by rw [hnd x (fun u => if u = v then true else x u) (fun u hu => by simp [hu])]; exact hb _ (by simp)⟩, hc⟩
              · right; rcases getD_inv (Or.inl ⟨constOn_false_fn v false, constOn_false_fn v true⟩) hw idx with h2 | hnd
                · exact h2
                · exact ⟨by obtain ⟨b, hb⟩ := hc; exact ⟨b, fun x _ => by rw [hnd x (fun u => if u = v then true else x u) (fun u hu => by simp [hu])]; exact hb _ (by simp)⟩, hc⟩
          rcases hmem with ⟨⟨b0, hb0⟩, ⟨b1, hb1⟩⟩ | ⟨⟨b0, hb0⟩, ⟨b1, hb1⟩⟩
          · cases b0
            · cases b1
              · refine ⟨false, ⟨hbin, Or.inr ⟨i, by simp [hargs], ⟨false, hb0⟩⟩⟩, ?_⟩
                rcases getD_inv (Or.inl (constOn_false_fn v false)) hw0 j with ⟨bj, hbj⟩ | hnd
                · exact Or.inl ⟨bj, fun x hx => by rw [evalF_or2 wf g hop i j hargs, hb0 x hx, hbj x hx]; simp⟩
                · right; intro x y hxy
                  have hx : wf.getD i (fun _ => false) x = false := by cases hxv : x v; exact hb0 x hxv; exact hb1 x hxv
                  have hy : wf.getD i (fun _ => false) y = false := by cases hyv : y v; exact hb0 y hyv; exact hb1 y hyv
                  rw [evalF_or2 wf g hop i j hargs, evalF_or2 wf g hop i j hargs, hx, hy, hnd x y hxy]
              · refine ⟨true, ⟨hbin, Or.inr ⟨i, by simp [hargs], ⟨true, hb1⟩⟩⟩, Or.inl ⟨true, fun x hx => by rw [evalF_or2 wf g hop i j hargs, hb1 x hx]; rfl⟩⟩
            · refine ⟨false, ⟨hbin, Or.inr ⟨i, by simp [hargs], ⟨true, hb0⟩⟩⟩, Or.inl ⟨true, fun x hx => by rw [evalF_or2 wf g hop i j hargs, hb0 x hx]; rfl⟩⟩
          · cases b0
            · cases b1
              · refine ⟨false, ⟨hbin, Or.inr ⟨j, by simp [hargs], ⟨false, hb0⟩⟩⟩, ?_⟩
                rcases getD_inv (Or.inl (constOn_false_fn v false)) hw0 i with ⟨bi, hbi⟩ | hnd
                · exact Or.inl ⟨bi, fun x hx => by rw [evalF_or2 wf g hop i j hargs, hb0 x hx, hbi x hx]; simp⟩
                · right; intro x y hxy
                  have hx : wf.getD j (fun _ => false) x = false := by cases hxv : x v; exact hb0 x hxv; exact hb1 x hxv
                  have hy : wf.getD j (fun _ => false) y = false := by cases hyv : y v; exact hb0 y hyv; exact hb1 y hyv
                  rw [evalF_or2 wf g hop i j hargs, evalF_or2 wf g hop i j hargs, hx, hy, hnd x y hxy]
              · refine ⟨true, ⟨hbin, Or.inr ⟨j, by simp [hargs], ⟨true, hb1⟩⟩⟩, Or.inl ⟨true, fun x hx => by rw [evalF_or2 wf g hop i j hargs, hb1 x hx]; simp⟩⟩
            · refine ⟨false, ⟨hbin, Or.inr ⟨j, by simp [hargs], ⟨true, hb0⟩⟩⟩, Or.inl ⟨true, fun x hx => by rw [evalF_or2 wf g hop i j hargs, hb0 x hx]; simp⟩⟩
        | cons _ _ => have hc := hlg.2; rw [hargs] at hc; simp at hc
  · simp [isBinary, hop] at hbin

theorem two_killed_of_out (v : Fin 6) (gs : List Gate) (out : ℕ) (hg : ∀ g ∈ gs, legal g) :
    ∀ (wf : List ((Fin 6 → Bool) → Bool)),
      (∀ f ∈ wf, (constOn v false f ∧ constOn v true f) ∨ noDep v f) →
      ¬ constOn v false ((gs.foldl (fun w g => w ++ [evalF w g]) wf).getD out (fun _ => false)) →
      ¬ constOn v true ((gs.foldl (fun w g => w ++ [evalF w g]) wf).getD out (fun _ => false)) →
      ¬ noDep v ((gs.foldl (fun w g => w ++ [evalF w g]) wf).getD out (fun _ => false)) →
      2 ≤ killedCount v false wf gs ∨ 2 ≤ killedCount v true wf gs := by
  induction gs with
  | nil =>
    intro wf hw hnc0 _ hnd
    rcases getD_inv (Or.inl ⟨constOn_false_fn v false, constOn_false_fn v true⟩) hw out with ⟨h0, _⟩ | hd
    · exact False.elim (hnc0 h0)
    · exact False.elim (hnd hd)
  | cons g gs ih =>
    intro wf hw hnc0 hnc1 hnd
    have hlg := hg g (by simp)
    have hg' : ∀ t ∈ gs, legal t := fun t ht => hg t (by simp [ht])
    cases hbin : isBinary g
    · have hop : g.op = .not := by rcases hlg.1 with h | h | h; simp [isBinary, h] at hbin; simp [isBinary, h] at hbin; exact h
      have hnk0 : ¬ killedGate v false wf g := fun hk => by have h1 := hk.1; rw [hbin] at h1; exact Bool.noConfusion h1
      have hnk1 : ¬ killedGate v true wf g := fun hk => by have h1 := hk.1; rw [hbin] at h1; exact Bool.noConfusion h1
      rw [killedCount_cons_of_neg hnk0, killedCount_cons_of_neg hnk1]
      apply ih hg' (wf ++ [evalF wf g]) _ hnc0 hnc1 hnd
      intro f hf
      rcases List.mem_append.mp hf with hf | hf
      · exact hw f hf
      · exact (List.mem_singleton.mp hf) ▸ evalF_not_inv2 hw g hop
    · by_cases hk : killedGate v false wf g ∨ killedGate v true wf g
      · obtain ⟨c, hkc, hnew⟩ := two_killed_step hw g hlg hbin hk
        have hwc : ∀ f ∈ wf ++ [evalF wf g], constOn v c f ∨ noDep v f := by
          intro f hf
          rcases List.mem_append.mp hf with hf | hf
          · exact (hw f hf).elim (fun h => Or.inl (by cases c; exact h.1; exact h.2)) Or.inr
          · exact (List.mem_singleton.mp hf) ▸ hnew
        have hncc : ¬ constOn v c ((gs.foldl (fun w g => w ++ [evalF w g]) (wf ++ [evalF wf g])).getD out (fun _ => false)) := by
          cases c; exact hnc0; exact hnc1
        have htail := one_killed_of_out hg' hwc hncc hnd
        have htot : 2 ≤ killedCount v c wf (g :: gs) := by rw [killedCount_cons_of_pos hkc]; omega
        cases c
        · exact Or.inl htot
        · exact Or.inr htot
      · have hnk0 : ¬ killedGate v false wf g := fun h => hk (Or.inl h)
        have hnk1 : ¬ killedGate v true wf g := fun h => hk (Or.inr h)
        rw [killedCount_cons_of_neg hnk0, killedCount_cons_of_neg hnk1]
        have hnew : noDep v (evalF wf g) := by
          rcases hlg.1 with hop | hop | hop
          · have hlen : ¬ (g.inputs.length < 2) := fun hlt => hnk0 ⟨hbin, Or.inl hlt⟩
            have hcap := hlg.2
            cases hargs : g.inputs with
            | nil => rw [hargs] at hlen; simp at hlen
            | cons i r1 =>
              cases r1 with
              | nil => rw [hargs] at hlen; simp at hlen
              | cons j r2 =>
                cases r2 with
                | nil =>
                  have hi_nd : noDep v (wf.getD i (fun _ => false)) :=
                    (getD_inv (Or.inl ⟨constOn_false_fn v false, constOn_false_fn v true⟩) hw i).resolve_left
                      (fun h => hnk0 ⟨hbin, Or.inr ⟨i, by simp [hargs], h.1⟩⟩)
                  have hj_nd : noDep v (wf.getD j (fun _ => false)) :=
                    (getD_inv (Or.inl ⟨constOn_false_fn v false, constOn_false_fn v true⟩) hw j).resolve_left
                      (fun h => hnk0 ⟨hbin, Or.inr ⟨j, by simp [hargs], h.1⟩⟩)
                  intro x y hxy; rw [evalF_and2 wf g hop i j hargs, evalF_and2 wf g hop i j hargs, hi_nd x y hxy, hj_nd x y hxy]
                | cons _ _ => rw [hargs] at hcap; simp at hcap
          · have hlen : ¬ (g.inputs.length < 2) := fun hlt => hnk0 ⟨hbin, Or.inl hlt⟩
            have hcap := hlg.2
            cases hargs : g.inputs with
            | nil => rw [hargs] at hlen; simp at hlen
            | cons i r1 =>
              cases r1 with
              | nil => rw [hargs] at hlen; simp at hlen
              | cons j r2 =>
                cases r2 with
                | nil =>
                  have hi_nd : noDep v (wf.getD i (fun _ => false)) :=
                    (getD_inv (Or.inl ⟨constOn_false_fn v false, constOn_false_fn v true⟩) hw i).resolve_left
                      (fun h => hnk0 ⟨hbin, Or.inr ⟨i, by simp [hargs], h.1⟩⟩)
                  have hj_nd : noDep v (wf.getD j (fun _ => false)) :=
                    (getD_inv (Or.inl ⟨constOn_false_fn v false, constOn_false_fn v true⟩) hw j).resolve_left
                      (fun h => hnk0 ⟨hbin, Or.inr ⟨j, by simp [hargs], h.1⟩⟩)
                  intro x y hxy; rw [evalF_or2 wf g hop i j hargs, evalF_or2 wf g hop i j hargs, hi_nd x y hxy, hj_nd x y hxy]
                | cons _ _ => rw [hargs] at hcap; simp at hcap
          · simp [isBinary, hop] at hbin
        apply ih hg' (wf ++ [evalF wf g]) _ hnc0 hnc1 hnd
        intro f hf
        rcases List.mem_append.mp hf with hf | hf
        · exact hw f hf
        · exact (List.mem_singleton.mp hf) ▸ Or.inr hnew

def initF : List ((Fin 6 → Bool) → Bool) := List.ofFn (fun i : Fin 6 => fun x => x i)

theorem initF_len : initF.length = 6 := by simp [initF]

theorem initF_inv (v : Fin 6) : ∀ f ∈ initF, (constOn v false f ∧ constOn v true f) ∨ noDep v f := by
  intro f hf
  simp only [initF, List.mem_ofFn] at hf
  obtain ⟨i, rfl⟩ := hf
  by_cases h : i = v
  · subst h; exact Or.inl ⟨⟨false, fun x hx => hx⟩, ⟨true, fun x hx => hx⟩⟩
  · exact Or.inr (fun x y hxy => hxy i h)

theorem initF_agree (full : List W) (hlen : full.length = 6) : agreeW full initF full := by
  refine ⟨by rw [initF_len, hlen], fun i k => ?_⟩
  by_cases hi : i < 6
  · have hif : i < full.length := hlen ▸ hi
    have hgetF : initF.getD i (fun _ => false) = fun x => x ⟨i, hi⟩ := by
      unfold initF
      simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hi, dite_true, Option.getD_some]
    rw [hgetF]
  · have hif : full.length ≤ i := by omega
    have hifF : initF.length ≤ i := by rw [initF_len]; omega
    rw [List.getD_eq_default _ _ hif, List.getD_eq_default _ _ hifF]
    change (0#256)[k.val] = false; simp

theorem bound_from_1ge (v : Fin 6) (c : Bool) (bsub : ℕ)
    (rowsC fullC : List W) (hfC : fullC.length = 6)
    (hvC : fullC.getD v.val 0 = if c then ~~~0 else 0)
    (hiC : ∀ u ∈ fullC, holds rowsC.toFinset u) (ndC : rowsC.Nodup)
    (rejC : search bsub rowsC = false)
    (sampC : ∀ k : Fin 256, target (fun i => (fullC.getD i.val 0)[k.val]) = (~~~goal)[k.val])
    (hncC : ¬ constOn v c target) (hnd : ¬ noDep v target)
    (gs : List Gate) (o : ℕ) (hg : ∀ g ∈ gs, legal g)
    (he : ∀ x : Fin 6 → Bool, Circuit.eval ⟨gs, o⟩ (List.ofFn x) = target x) :
    bsub + 1 < binaryCost gs := by
  by_contra! low
  have hout : (gs.foldl (fun w g => w ++ [evalF w g]) initF).getD o (fun _ => false) = target := by
    funext x
    have hmap := evalF_fold_eval gs initF x
    have hget := congrArg (fun l : List Bool => l.getD o false) hmap
    have hinit : initF.map (fun f => f x) = List.ofFn x := by simp [initF]
    rw [hinit] at hget
    have hlhs : ((gs.foldl (fun w g => w ++ [evalF w g]) initF).map (fun f => f x)).getD o false =
        ((gs.foldl (fun w g => w ++ [evalF w g]) initF).getD o (fun _ => false)) x := by
      by_cases ho : o < (gs.foldl (fun w g => w ++ [evalF w g]) initF).length
      · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem ho]
      · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_none (Nat.le_of_not_gt ho)]
    rw [hlhs] at hget
    exact hget.trans (he x)
  have hwc : ∀ f ∈ initF, constOn v c f ∨ noDep v f := fun f hf =>
    (initF_inv v f hf).elim (fun h => Or.inl (by cases c; exact h.1; exact h.2)) Or.inr
  have h1 := one_killed_of_out hg hwc (hout ▸ hncC) (hout ▸ hnd)
  have lift {a b : ℕ} {av : Finset W} {t : W} (h : a ≤ b) (hr : build basicOps t a av) : build basicOps t b av := by
    induction h with
    | refl => exact hr
    | step _ ih => exact Or.inl ih
  have evC (k : Fin 256) : (gs.foldl step (fullC.map (bit k))).getD o false = bit k (~~~goal) := by
    let x (i : Fin 6) : Bool := bit k (fullC.getD i.val 0)
    have same : List.ofFn x = fullC.map (bit k) := by
      apply List.ext_getElem
      · simp [hfC]
      · intro i hi hj
        have hlt : i < fullC.length := by simpa using hj
        simp only [List.getElem_ofFn, List.getElem_map, x, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    change Circuit.eval ⟨gs, o⟩ (fullC.map (bit k)) = bit k (~~~goal)
    rw [← same, he]; exact sampC k
  obtain ⟨t, ht, run⟩ := compile_saved v c fullC hvC gs o hg initF fullC rowsC.toFinset (initF_agree fullC hfC) hiC evC
  exact Bool.noConfusion (rejC.symm.trans (search_complete ht bsub rowsC ndC (lift (by omega) run)))

theorem bound_from_2ge (v : Fin 6) (bsub : ℕ)
    (rows0 full0 rows1 full1 : List W)
    (hf0 : full0.length = 6) (hf1 : full1.length = 6)
    (hv0 : full0.getD v.val 0 = 0) (hv1 : full1.getD v.val 0 = ~~~0)
    (hi0 : ∀ u ∈ full0, holds rows0.toFinset u) (hi1 : ∀ u ∈ full1, holds rows1.toFinset u)
    (nd0 : rows0.Nodup) (nd1 : rows1.Nodup)
    (rej0 : search bsub rows0 = false) (rej1 : search bsub rows1 = false)
    (samp0 : ∀ k : Fin 256, target (fun i => (full0.getD i.val 0)[k.val]) = (~~~goal)[k.val])
    (samp1 : ∀ k : Fin 256, target (fun i => (full1.getD i.val 0)[k.val]) = (~~~goal)[k.val])
    (hnc0 : ¬ constOn v false target) (hnc1 : ¬ constOn v true target) (hnd : ¬ noDep v target)
    (gs : List Gate) (o : ℕ) (hg : ∀ g ∈ gs, legal g)
    (he : ∀ x : Fin 6 → Bool, Circuit.eval ⟨gs, o⟩ (List.ofFn x) = target x) :
    bsub + 2 < binaryCost gs := by
  by_contra! low
  have hout : (gs.foldl (fun w g => w ++ [evalF w g]) initF).getD o (fun _ => false) = target := by
    funext x
    have hmap := evalF_fold_eval gs initF x
    have hget := congrArg (fun l : List Bool => l.getD o false) hmap
    have hinit : initF.map (fun f => f x) = List.ofFn x := by simp [initF]
    rw [hinit] at hget
    have hlhs : ((gs.foldl (fun w g => w ++ [evalF w g]) initF).map (fun f => f x)).getD o false =
        ((gs.foldl (fun w g => w ++ [evalF w g]) initF).getD o (fun _ => false)) x := by
      by_cases ho : o < (gs.foldl (fun w g => w ++ [evalF w g]) initF).length
      · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem ho]
      · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_none (Nat.le_of_not_gt ho)]
    rw [hlhs] at hget
    exact hget.trans (he x)
  have h2 := two_killed_of_out v gs o hg initF (initF_inv v) (hout ▸ hnc0) (hout ▸ hnc1) (hout ▸ hnd)
  have lift {a b : ℕ} {av : Finset W} {t : W} (h : a ≤ b) (hr : build basicOps t a av) : build basicOps t b av := by
    induction h with
    | refl => exact hr
    | step _ ih => exact Or.inl ih
  rcases h2 with hk0 | hk1
  · have ev0 (k : Fin 256) : (gs.foldl step (full0.map (bit k))).getD o false = bit k (~~~goal) := by
      let x (i : Fin 6) : Bool := bit k (full0.getD i.val 0)
      have same : List.ofFn x = full0.map (bit k) := by
        apply List.ext_getElem
        · simp [hf0]
        · intro i hi hj
          have hlt : i < full0.length := by simpa using hj
          simp only [List.getElem_ofFn, List.getElem_map, x, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
      change Circuit.eval ⟨gs, o⟩ (full0.map (bit k)) = bit k (~~~goal)
      rw [← same, he]; exact samp0 k
    obtain ⟨t, ht, run⟩ := compile_saved v false full0 (by simpa using hv0) gs o hg initF full0 rows0.toFinset (initF_agree full0 hf0) hi0 ev0
    exact Bool.noConfusion (rej0.symm.trans (search_complete ht bsub rows0 nd0 (lift (by omega) run)))
  · have ev1 (k : Fin 256) : (gs.foldl step (full1.map (bit k))).getD o false = bit k (~~~goal) := by
      let x (i : Fin 6) : Bool := bit k (full1.getD i.val 0)
      have same : List.ofFn x = full1.map (bit k) := by
        apply List.ext_getElem
        · simp [hf1]
        · intro i hi hj
          have hlt : i < full1.length := by simpa using hj
          simp only [List.getElem_ofFn, List.getElem_map, x, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
      change Circuit.eval ⟨gs, o⟩ (full1.map (bit k)) = bit k (~~~goal)
      rw [← same, he]; exact samp1 k
    obtain ⟨t, ht, run⟩ := compile_saved v true full1 (by simpa using hv1) gs o hg initF full1 rows1.toFinset (initF_agree full1 hf1) hi1 ev1
    exact Bool.noConfusion (rej1.symm.trans (search_complete ht bsub rows1 nd1 (lift (by omega) run)))

def witness : Circuit := ⟨[⟨.or, [5, 1]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [5, 3]⟩, ⟨.and, [1, 4]⟩, ⟨.and, [6, 0]⟩, ⟨.not, [0]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [8, 7]⟩, ⟨.not, [13]⟩, ⟨.or, [12, 14]⟩, ⟨.or, [11, 15]⟩, ⟨.and, [16, 17]⟩], 18⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem witness_ok : ∀ x : Fin 6 → Bool, Circuit.eval witness (List.ofFn x) = target x := by
  decide +kernel

theorem hnd : ¬ noDep ⟨2, by decide⟩ target := by
  intro hd
  have heq := hd (fun i => Nat.testBit 3 i.val) (fun i => Nat.testBit 7 i.val) (by decide)
  have hne : target (fun i => Nat.testBit 3 i.val) ≠ target (fun i => Nat.testBit 7 i.val) := by decide +kernel
  exact hne heq

def rows0 : List W := [(0x03d784d94cfac835#64 ++ 0xbc414f7233036fe0#64 ++ 0x7bcb8fe0b5c6cefd#64 ++ 0x96a51cb371ef66f4#64 : BitVec 256), (0x7c53fa1d155d94ea#64 ++ 0x46122ee56eaa3296#64 ++ 0x71ea0fe8d5cefef3#64 ++ 0x168789f36eae66b6#64 : BitVec 256), (0xb1a0632693275ac9#64 ++ 0x83ff909195cc443d#64 ++ 0x7bcb8fe0b5c6cefd#64 ++ 0x96a51cb371ef66f4#64 : BitVec 256), (0x4d3303fe7dd80b0e#64 ++ 0x57766411e9f078d8#64 ++ 0xfac5d55133d28a6c#64 ++ 0xb0757488f1f178d8#64 : BitVec 256), (0xac8cbdba2500f7da#64 ++ 0x1809746db0ff80e2#64 ++ 0x5b4b86e0b4448e5d#64 ++ 0x90211c0111ef00e0#64 : BitVec 256)]
def full0 : List W := [(0x03d784d94cfac835#64 ++ 0xbc414f7233036fe0#64 ++ 0x7bcb8fe0b5c6cefd#64 ++ 0x96a51cb371ef66f4#64 : BitVec 256), (0x7c53fa1d155d94ea#64 ++ 0x46122ee56eaa3296#64 ++ 0x71ea0fe8d5cefef3#64 ++ 0x168789f36eae66b6#64 : BitVec 256), (0 : W), (0xb1a0632693275ac9#64 ++ 0x83ff909195cc443d#64 ++ 0x7bcb8fe0b5c6cefd#64 ++ 0x96a51cb371ef66f4#64 : BitVec 256), (0x4d3303fe7dd80b0e#64 ++ 0x57766411e9f078d8#64 ++ 0xfac5d55133d28a6c#64 ++ 0xb0757488f1f178d8#64 : BitVec 256), (0xac8cbdba2500f7da#64 ++ 0x1809746db0ff80e2#64 ++ 0x5b4b86e0b4448e5d#64 ++ 0x90211c0111ef00e0#64 : BitVec 256)]
def x0_0 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x03d784d94cfac835) 64) 0xbc414f7233036fe0) 64) 0x7bcb8fe0b5c6cefd) 64) 0x96a51cb371ef66f4
def x0_1 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x7c53fa1d155d94ea) 64) 0x46122ee56eaa3296) 64) 0x71ea0fe8d5cefef3) 64) 0x168789f36eae66b6
def x0_2 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xb1a0632693275ac9) 64) 0x83ff909195cc443d) 64) 0x7bcb8fe0b5c6cefd) 64) 0x96a51cb371ef66f4
def x0_3 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x4d3303fe7dd80b0e) 64) 0x57766411e9f078d8) 64) 0xfac5d55133d28a6c) 64) 0xb0757488f1f178d8
def x0_4 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xac8cbdba2500f7da) 64) 0x1809746db0ff80e2) 64) 0x5b4b86e0b4448e5d) 64) 0x90211c0111ef00e0
def rows0N : List ℕ := [x0_0, x0_1, x0_2, x0_3, x0_4]

theorem rows0_nat : rows0.map BitVec.toNat = rows0N := by decide +kernel

def y0_0 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x0053801904588020) 64) 0x04000e6022022280) 64) 0x71ca0fe095c6cef1) 64) 0x168508b360ae66b4
def y0_1 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x7fd7fedd5dffdcff) 64) 0xfe536ff77fab7ff6) 64) 0x7beb8fe8f5cefeff) 64) 0x96a79df37fef66f6
def y0_2 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x038404c048a24815) 64) 0xb841411211014d60) 64) 0x0a0180002000000c) 64) 0x8020140011410040
def y0_3 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x7c007a04110514ca) 64) 0x421220854ca81016) 64) 0x0020000840083002) 64) 0x000281400e000002
def y0_4 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x0180000000224801) 64) 0x8041001011004420) 64) 0x7bcb8fe0b5c6cefd) 64) 0x96a51cb371ef66f4
def y0_5 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xb3f7e7ffdfffdafd) 64) 0xbfffdff3b7cf6ffd) 64) 0x7bcb8fe0b5c6cefd) 64) 0x96a51cb371ef66f4
def y0_6 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x025784d94cd88034) 64) 0x3c004f6222032bc0) 64) 0x0000000000000000) 64) 0x0000000000000000
def y0_7 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xb0206326930512c8) 64) 0x03be908184cc001d) 64) 0x0000000000000000) 64) 0x0000000000000000
def y0_8 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x011300d84cd80804) 64) 0x14404410210068c0) 64) 0x7ac1854031c28a6c) 64) 0x9025148071e160d0
def y0_9 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x4ff787ff7dfacb3f) 64) 0xff776f73fbf37ff8) 64) 0xfbcfdff1b7d6cefd) 64) 0xb6f57cbbf1ff7efc
def y0_10 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x02c484010022c031) 64) 0xa8010b6212030720) 64) 0x010a0aa084044491) 64) 0x06800833000e0624
def y0_11 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x4c2003263100030a) 64) 0x43362001c8f01018) 64) 0x8004501102100000) 64) 0x2050600880101808
def y0_12 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x008484980400c010) 64) 0x18014460300300e0) 64) 0x5b4b86e0b4448e5d) 64) 0x90211c0111ef00e0
def y0_13 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xafdfbdfb6dfaffff) 64) 0xbc497f7fb3ffefe2) 64) 0x7bcb8fe0b5c6cefd) 64) 0x96a51cb371ef66f4
def y0_14 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x0353004148fa0825) 64) 0xa4400b1203006f00) 64) 0x20800900018240a0) 64) 0x068400b260006614
def y0_15 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xac083922210037ca) 64) 0x0008300d80fc8002) 64) 0x0000000000000000) 64) 0x0000000000000000
def y0_16 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x30006204110510c8) 64) 0x0212008104880014) 64) 0x71ca0fe095c6cef1) 64) 0x168508b360ae66b4
def y0_17 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xfdf3fb3f977fdeeb) 64) 0xc7ffbef5ffee76bf) 64) 0x7beb8fe8f5cefeff) 64) 0x96a79df37fef66f6
def y0_18 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x4c53981904588422) 64) 0x44002e646a223282) 64) 0x0020000840083002) 64) 0x000281400e000002
def y0_19 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x81a0012282224a01) 64) 0x81ed901091444429) 64) 0x0a0180002000000c) 64) 0x8020140011410040
def y0_20 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x4c13021c1558000a) 64) 0x4612240168a03090) 64) 0x70c0054011c28a60) 64) 0x1005008060a06090
def y0_21 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x7d73fbff7ddd9fee) 64) 0x57766ef5effa7ade) 64) 0xfbefdff9f7defeff) 64) 0xb6f7fdfbffff7efe
def y0_22 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x3040f801000594e0) 64) 0x00000ae4060a0206) 64) 0x012a0aa8c40c7493) 64) 0x068289730e0e0626
def y0_23 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x012001e268800b04) 64) 0x1164401081504848) 64) 0x8a05d0112210000c) 64) 0xa070740891511848
def y0_24 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x2c00b818050094ca) 64) 0x0000246520aa0082) 64) 0x514a06e094448e51) 64) 0x1001080100ae00a0
def y0_25 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xfcdfffbf355df7fa) 64) 0x5e1b7eedfeffb2f6) 64) 0x7beb8fe8f5cefeff) 64) 0x96a79df37fef66f6
def y0_26 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x50534205105d0020) 64) 0x46120a804e003214) 64) 0x20a00908418a70a2) 64) 0x068681f26e006616
def y0_27 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x808c05a220006310) 64) 0x1809500890558060) 64) 0x0a0180002000000c) 64) 0x8020140011410040
def y0_28 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x0120032611000a08) 64) 0x0376001181c04018) 64) 0x7ac1854031c28a6c) 64) 0x9025148071e160d0
def y0_29 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xfdb363feffff5bcf) 64) 0xd7fff491fdfc7cfd) 64) 0xfbcfdff1b7d6cefd) 64) 0xb6f57cbbf1ff7efc
def y0_30 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xb0806000822750c1) 64) 0x80899080140c0425) 64) 0x010a0aa084044491) 64) 0x06800833000e0624
def y0_31 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x4c1300d86cd80106) 64) 0x54006400683038c0) 64) 0x8004501102100000) 64) 0x2050600880101808
def y0_32 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xa0802122010052c8) 64) 0x0009100190cc0020) 64) 0x5b4b86e0b4448e5d) 64) 0x90211c0111ef00e0
def y0_33 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xbdacffbeb727ffdb) 64) 0x9bfff4fdb5ffc4ff) 64) 0x7bcb8fe0b5c6cefd) 64) 0x96a51cb371ef66f4
def y0_34 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x1120420492270801) 64) 0x83f680900500441d) 64) 0x20800900018240a0) 64) 0x068400b260006614
def y0_35 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x0c0c9c982400a512) 64) 0x1800646c203380c2) 64) 0x0000000000000000) 64) 0x0000000000000000
def y0_36 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x0c0001ba2500030a) 64) 0x10006401a0f000c0) 64) 0x5a41844030408a4c) 64) 0x9021140011e100c0
def y0_37 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xedbfbffe7dd8ffde) 64) 0x5f7f747df9fff8fa) 64) 0xfbcfd7f1b7d68e7d) 64) 0xb0757c89f1ff78f8
def y0_38 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x4133024458d80804) 64) 0x4776001049007818) 64) 0xa084511103920020) 64) 0x20546088e0107818
def y0_39 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xa08cbc000000f4d0) 64) 0x0809106c100f8022) 64) 0x010a02a084040411) 64) 0x00000801000e0020

def g0_0 : List (ℕ × List ℕ) := [(2, [y0_0, x0_0, x0_1, x0_2, x0_3, x0_4]), (2, [y0_1, x0_0, x0_1, x0_2, x0_3, x0_4]), (2, [y0_2, x0_0, x0_1, x0_2, x0_3, x0_4])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d0_0 : ∀ m ∈ g0_0, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g0_0 all_nil (by decide +kernel)

def g0_1 : List (ℕ × List ℕ) := [(2, [y0_3, x0_0, x0_1, x0_2, x0_3, x0_4]), (2, [y0_4, x0_0, x0_2, x0_1, x0_3, x0_4]), (2, [y0_5, x0_0, x0_2, x0_1, x0_3, x0_4])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d0_1 : ∀ m ∈ g0_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g0_1 all_nil (by decide +kernel)

def g0_2 : List (ℕ × List ℕ) := [(2, [y0_6, x0_0, x0_2, x0_1, x0_3, x0_4]), (2, [y0_7, x0_0, x0_2, x0_1, x0_3, x0_4])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d0_2 : ∀ m ∈ g0_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g0_2 all_nil (by decide +kernel)

def g0_3 : List (ℕ × List ℕ) := [(2, [y0_8, x0_0, x0_3, x0_1, x0_2, x0_4]), (2, [y0_9, x0_0, x0_3, x0_1, x0_2, x0_4]), (2, [y0_10, x0_0, x0_3, x0_1, x0_2, x0_4])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d0_3 : ∀ m ∈ g0_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g0_3 all_nil (by decide +kernel)

def g0_4 : List (ℕ × List ℕ) := [(2, [y0_11, x0_0, x0_3, x0_1, x0_2, x0_4]), (2, [y0_12, x0_0, x0_4, x0_1, x0_2, x0_3]), (2, [y0_13, x0_0, x0_4, x0_1, x0_2, x0_3]), (2, [y0_14, x0_0, x0_4, x0_1, x0_2, x0_3])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d0_4 : ∀ m ∈ g0_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g0_4 all_nil (by decide +kernel)

def g0_5 : List (ℕ × List ℕ) := [(2, [y0_15, x0_0, x0_4, x0_1, x0_2, x0_3]), (2, [y0_16, x0_1, x0_2, x0_0, x0_3, x0_4])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d0_5 : ∀ m ∈ g0_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g0_5 all_nil (by decide +kernel)

def g0_6 : List (ℕ × List ℕ) := [(2, [y0_17, x0_1, x0_2, x0_0, x0_3, x0_4]), (2, [y0_18, x0_1, x0_2, x0_0, x0_3, x0_4]), (2, [y0_19, x0_1, x0_2, x0_0, x0_3, x0_4])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d0_6 : ∀ m ∈ g0_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g0_6 all_nil (by decide +kernel)

def g0_7 : List (ℕ × List ℕ) := [(2, [y0_20, x0_1, x0_3, x0_0, x0_2, x0_4]), (2, [y0_21, x0_1, x0_3, x0_0, x0_2, x0_4]), (2, [y0_22, x0_1, x0_3, x0_0, x0_2, x0_4])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d0_7 : ∀ m ∈ g0_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g0_7 all_nil (by decide +kernel)

def g0_8 : List (ℕ × List ℕ) := [(2, [y0_23, x0_1, x0_3, x0_0, x0_2, x0_4]), (2, [y0_24, x0_1, x0_4, x0_0, x0_2, x0_3]), (2, [y0_25, x0_1, x0_4, x0_0, x0_2, x0_3])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d0_8 : ∀ m ∈ g0_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g0_8 all_nil (by decide +kernel)

def g0_9 : List (ℕ × List ℕ) := [(2, [y0_26, x0_1, x0_4, x0_0, x0_2, x0_3]), (2, [y0_27, x0_1, x0_4, x0_0, x0_2, x0_3]), (2, [y0_28, x0_2, x0_3, x0_0, x0_1, x0_4]), (2, [y0_29, x0_2, x0_3, x0_0, x0_1, x0_4])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d0_9 : ∀ m ∈ g0_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g0_9 all_nil (by decide +kernel)

def g0_10 : List (ℕ × List ℕ) := [(2, [y0_30, x0_2, x0_3, x0_0, x0_1, x0_4]), (2, [y0_31, x0_2, x0_3, x0_0, x0_1, x0_4]), (2, [y0_32, x0_2, x0_4, x0_0, x0_1, x0_3])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d0_10 : ∀ m ∈ g0_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g0_10 all_nil (by decide +kernel)

def g0_11 : List (ℕ × List ℕ) := [(2, [y0_33, x0_2, x0_4, x0_0, x0_1, x0_3]), (2, [y0_34, x0_2, x0_4, x0_0, x0_1, x0_3])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d0_11 : ∀ m ∈ g0_11, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g0_11 all_nil (by decide +kernel)

def g0_12 : List (ℕ × List ℕ) := [(2, [y0_35, x0_2, x0_4, x0_0, x0_1, x0_3]), (2, [y0_36, x0_3, x0_4, x0_0, x0_1, x0_2])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d0_12 : ∀ m ∈ g0_12, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g0_12 all_nil (by decide +kernel)

def g0_13 : List (ℕ × List ℕ) := [(2, [y0_37, x0_3, x0_4, x0_0, x0_1, x0_2]), (2, [y0_38, x0_3, x0_4, x0_0, x0_1, x0_2]), (2, [y0_39, x0_3, x0_4, x0_0, x0_1, x0_2])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d0_13 : ∀ m ∈ g0_13, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g0_13 all_nil (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject0N : searchZ 8 rows0N = false :=
  search_of_run (g0_0 ++ (g0_1 ++ (g0_2 ++ (g0_3 ++ (g0_4 ++ (g0_5 ++ (g0_6 ++ (g0_7 ++ (g0_8 ++ (g0_9 ++ (g0_10 ++ (g0_11 ++ (g0_12 ++ (g0_13)))))))))))))) 6 8 rows0N (all_append d0_0 (all_append d0_1 (all_append d0_2 (all_append d0_3 (all_append d0_4 (all_append d0_5 (all_append d0_6 (all_append d0_7 (all_append d0_8 (all_append d0_9 (all_append d0_10 (all_append d0_11 (all_append d0_12 (d0_13)))))))))))))) (by decide +kernel)

theorem reject0 : search 8 rows0 = false :=
  search_of_fast 8 rows0 (by rw [rows0_nat]; exact reject0N)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem sample0_ok : ∀ k : Fin 256, target (fun i => (full0.getD i.val 0)[k.val]) = (~~~goal)[k.val] := by
  decide +kernel

theorem full0_holds : ∀ u ∈ full0, holds rows0.toFinset u := by
  intro u hu
  simp only [full0, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact .inl rfl
    | exact .inr (.inr ⟨_, List.mem_toFinset.mpr (by simp [rows0]), .inl rfl⟩)

def rows1 : List W := [(0x1cca0aa864195300#64 ++ 0xd10b08a50ed54024#64 ++ 0xc7f7ffe76edff81c#64 ++ 0xdf7bbfdeee957fec#64 : BitVec 256), (0xc13541550966ac60#64 ++ 0x0ea0d71a31202bca#64 ++ 0x6bf708c57ecf7c28#64 ++ 0xdfb5b67e37106bce#64 : BitVec 256), (0xfccce3d1f2365d98#64 ++ 0xbec9384ffa99f289#64 ++ 0x801361a742035818#64 ++ 0xc601ba4262917288#64 : BitVec 256), (0xd0240557c94088aa#64 ++ 0x8cd84755eb21bcd0#64 ++ 0x858ff7fe405ae89d#64 ++ 0x2d5a5bd5caa5bcf0#64 : BitVec 256), (0x2771d7220c877ef7#64 ++ 0x1936e352a49e3f12#64 ++ 0x8005eb2248c76014#64 ++ 0x1f19abc0e4953f00#64 : BitVec 256)]
def full1 : List W := [(0x1cca0aa864195300#64 ++ 0xd10b08a50ed54024#64 ++ 0xc7f7ffe76edff81c#64 ++ 0xdf7bbfdeee957fec#64 : BitVec 256), (0xc13541550966ac60#64 ++ 0x0ea0d71a31202bca#64 ++ 0x6bf708c57ecf7c28#64 ++ 0xdfb5b67e37106bce#64 : BitVec 256), (~~~(0 : W)), (0xfccce3d1f2365d98#64 ++ 0xbec9384ffa99f289#64 ++ 0x801361a742035818#64 ++ 0xc601ba4262917288#64 : BitVec 256), (0xd0240557c94088aa#64 ++ 0x8cd84755eb21bcd0#64 ++ 0x858ff7fe405ae89d#64 ++ 0x2d5a5bd5caa5bcf0#64 : BitVec 256), (0x2771d7220c877ef7#64 ++ 0x1936e352a49e3f12#64 ++ 0x8005eb2248c76014#64 ++ 0x1f19abc0e4953f00#64 : BitVec 256)]
def x1_0 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x1cca0aa864195300) 64) 0xd10b08a50ed54024) 64) 0xc7f7ffe76edff81c) 64) 0xdf7bbfdeee957fec
def x1_1 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xc13541550966ac60) 64) 0x0ea0d71a31202bca) 64) 0x6bf708c57ecf7c28) 64) 0xdfb5b67e37106bce
def x1_2 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xfccce3d1f2365d98) 64) 0xbec9384ffa99f289) 64) 0x801361a742035818) 64) 0xc601ba4262917288
def x1_3 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xd0240557c94088aa) 64) 0x8cd84755eb21bcd0) 64) 0x858ff7fe405ae89d) 64) 0x2d5a5bd5caa5bcf0
def x1_4 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x2771d7220c877ef7) 64) 0x1936e352a49e3f12) 64) 0x8005eb2248c76014) 64) 0x1f19abc0e4953f00
def rows1N : List ℕ := [x1_0, x1_1, x1_2, x1_3, x1_4]

theorem rows1_nat : rows1.map BitVec.toNat = rows1N := by decide +kernel

def y1_0 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x0000000000000000) 64) 0x0000000000000000) 64) 0x43f708c56ecf7808) 64) 0xdf31b65e26106bcc
def y1_1 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xddff4bfd6d7fff60) 64) 0xdfabdfbf3ff56bee) 64) 0xeff7ffe77edffc3c) 64) 0xdfffbffeff957fee
def y1_2 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x1cca0aa864195300) 64) 0xd10b08a50ed54024) 64) 0x8400f72200108014) 64) 0x004a0980c8851420
def y1_3 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xc13541550966ac60) 64) 0x0ea0d71a31202bca) 64) 0x2800000010000420) 64) 0x0084002011000002
def y1_4 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x1cc8028060105100) 64) 0x900908050a914000) 64) 0x801361a742035818) 64) 0xc601ba4262917288
def y1_5 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xfcceebf9f63f5f98) 64) 0xffcb38effeddf2ad) 64) 0xc7f7ffe76edff81c) 64) 0xdf7bbfdeee957fec
def y1_6 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x0002082804090200) 64) 0x410200a004440024) 64) 0x47e49e402cdca004) 64) 0x197a059c8c040d64
def y1_7 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xe004e15192260c98) 64) 0x2ec0304af008b289) 64) 0x0000000000000000) 64) 0x0000000000000000
def y1_8 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x1000000040000000) 64) 0x800800050a010000) 64) 0x8587f7e6405ae81c) 64) 0x0d5a1bd4ca853ce0
def y1_9 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xdcee0fffed59dbaa) 64) 0xdddb4ff5eff5fcf4) 64) 0xc7ffffff6edff89d) 64) 0xff7bffdfeeb5fffc
def y1_10 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x0cca0aa824195300) 64) 0x510308a004d44024) 64) 0x427008012e851000) 64) 0xd221a40a2410430c
def y1_11 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xc0240557894088aa) 64) 0x0cd04750e120bcd0) 64) 0x0008001800000081) 64) 0x2000400100208010
def y1_12 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x0440022004015200) 64) 0x1102000004940000) 64) 0x8005eb2248c76014) 64) 0x1f19abc0e4953f00
def y1_13 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x3ffbdfaa6c9f7ff7) 64) 0xd93febf7aedf7f36) 64) 0xc7f7ffe76edff81c) 64) 0xdf7bbfdeee957fec
def y1_14 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x188a088860180100) 64) 0xc00908a50a414024) 64) 0x47f214c526189808) 64) 0xc062141e0a0040ec
def y1_15 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x2331d50208862cf7) 64) 0x0834e352a00a3f12) 64) 0x0000000000000000) 64) 0x0000000000000000
def y1_16 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xc004415100260c00) 64) 0x0e80100a30002288) 64) 0x0013008542035808) 64) 0xc601b24222106288
def y1_17 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xfdfde3d5fb76fdf8) 64) 0xbee9ff5ffbb9fbcb) 64) 0xebf769e77ecf7c38) 64) 0xdfb5be7e77917bce
def y1_18 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x013100040940a060) 64) 0x0020c71001200942) 64) 0x6be408403ccc2420) 64) 0x19b4043c15000946
def y1_19 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x3cc8a280f2105198) 64) 0xb0492845ca99d001) 64) 0x8000612200000010) 64) 0x0000080040811000
def y1_20 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xc024015509408820) 64) 0x0c804710212028c0) 64) 0x018700c4404a6808) 64) 0x0d101254020028c0
def y1_21 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xd1354557c966acea) 64) 0x8ef8d75ffb21bfda) 64) 0xefffffff7edffcbd) 64) 0xffffffffffb5fffe
def y1_22 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x0111400000262440) 64) 0x0220900a1000030a) 64) 0x6a7008013e851420) 64) 0xd2a5a42a3510430e
def y1_23 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x10000402c000008a) 64) 0x80580045ca019410) 64) 0x8408f73a00108095) 64) 0x204a4981c8a59430
def y1_24 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x0131410008062c60) 64) 0x0820c31220002b02) 64) 0x0005080048c76000) 64) 0x1f11a24024102b00
def y1_25 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xe775d7770de7fef7) 64) 0x1fb6f75ab5be3fda) 64) 0xebf7ebe77ecf7c3c) 64) 0xdfbdbffef7957fce
def y1_26 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xc004005501608000) 64) 0x06801408112000c8) 64) 0x6bf200c536081c28) 64) 0xc0a4143e130040ce
def y1_27 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x2640962204815297) 64) 0x11162040849e1410) 64) 0x8000e32200000014) 64) 0x00080980c0851400
def y1_28 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xd0040151c0000888) 64) 0x8cc80045ea01b080) 64) 0x800361a640024818) 64) 0x04001a4042813080
def y1_29 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xfcece7d7fb76ddba) 64) 0xbed97f5ffbb9fed9) 64) 0x859ff7ff425bf89d) 64) 0xef5bfbd7eab5fef8
def y1_30 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x2cc8e28032365510) 64) 0x3201380a10984209) 64) 0x0010000102011000) 64) 0xc201a00220104208
def y1_31 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x0020040609408022) 64) 0x0010471001200c50) 64) 0x058c96580058a085) 64) 0x295a419588248c70
def y1_32 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x2440c30000065c90) 64) 0x18002042a0983200) 64) 0x8001612240034010) 64) 0x0601aa4060913200
def y1_33 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xfffdf7f3feb77fff) 64) 0xbffffb5ffe9fff9b) 64) 0x8017eba74ac7781c) 64) 0xdf19bbc2e6957f88
def y1_34 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xd88c20d1f2300108) 64) 0xa6c9180d5a01c089) 64) 0x0012008502001808) 64) 0xc000100202004088
def y1_35 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x033114220c812267) 64) 0x0136c31004060d12) 64) 0x00048a0008c42004) 64) 0x1918018084040d00
def y1_36 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x00200502080008a2) 64) 0x08104350a0003c10) 64) 0x8005e32240426014) 64) 0x0d180bc0c0853c00
def y1_37 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xf775d777cdc7feff) 64) 0x9dfee757efbfbfd2) 64) 0x858ffffe48dfe89d) 64) 0x3f5bfbd5eeb5bff0
def y1_38 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0xd0040055c1408008) 64) 0x84c804054b2180c0) 64) 0x058a14dc00188889) 64) 0x204250150a2080f0
def y1_39 : ℕ := Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (0x2751d22004877655) 64) 0x1126a002049e0302) 64) 0x0000080008850000) 64) 0x1201a00024100300

def g1_0 : List (ℕ × List ℕ) := [(2, [y1_0, x1_0, x1_1, x1_2, x1_3, x1_4]), (2, [y1_1, x1_0, x1_1, x1_2, x1_3, x1_4])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d1_0 : ∀ m ∈ g1_0, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g1_0 all_nil (by decide +kernel)

def g1_1 : List (ℕ × List ℕ) := [(2, [y1_2, x1_0, x1_1, x1_2, x1_3, x1_4]), (2, [y1_3, x1_0, x1_1, x1_2, x1_3, x1_4]), (2, [y1_4, x1_0, x1_2, x1_1, x1_3, x1_4]), (2, [y1_5, x1_0, x1_2, x1_1, x1_3, x1_4])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d1_1 : ∀ m ∈ g1_1, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g1_1 all_nil (by decide +kernel)

def g1_2 : List (ℕ × List ℕ) := [(2, [y1_6, x1_0, x1_2, x1_1, x1_3, x1_4]), (2, [y1_7, x1_0, x1_2, x1_1, x1_3, x1_4])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d1_2 : ∀ m ∈ g1_2, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g1_2 all_nil (by decide +kernel)

def g1_3 : List (ℕ × List ℕ) := [(2, [y1_8, x1_0, x1_3, x1_1, x1_2, x1_4]), (2, [y1_9, x1_0, x1_3, x1_1, x1_2, x1_4])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d1_3 : ∀ m ∈ g1_3, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g1_3 all_nil (by decide +kernel)

def g1_4 : List (ℕ × List ℕ) := [(2, [y1_10, x1_0, x1_3, x1_1, x1_2, x1_4]), (2, [y1_11, x1_0, x1_3, x1_1, x1_2, x1_4])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d1_4 : ∀ m ∈ g1_4, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g1_4 all_nil (by decide +kernel)

def g1_5 : List (ℕ × List ℕ) := [(2, [y1_12, x1_0, x1_4, x1_1, x1_2, x1_3]), (2, [y1_13, x1_0, x1_4, x1_1, x1_2, x1_3])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d1_5 : ∀ m ∈ g1_5, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g1_5 all_nil (by decide +kernel)

def g1_6 : List (ℕ × List ℕ) := [(2, [y1_14, x1_0, x1_4, x1_1, x1_2, x1_3]), (2, [y1_15, x1_0, x1_4, x1_1, x1_2, x1_3])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d1_6 : ∀ m ∈ g1_6, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g1_6 all_nil (by decide +kernel)

def g1_7 : List (ℕ × List ℕ) := [(2, [y1_16, x1_1, x1_2, x1_0, x1_3, x1_4]), (2, [y1_17, x1_1, x1_2, x1_0, x1_3, x1_4]), (2, [y1_18, x1_1, x1_2, x1_0, x1_3, x1_4])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d1_7 : ∀ m ∈ g1_7, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g1_7 all_nil (by decide +kernel)

def g1_8 : List (ℕ × List ℕ) := [(2, [y1_19, x1_1, x1_2, x1_0, x1_3, x1_4]), (2, [y1_20, x1_1, x1_3, x1_0, x1_2, x1_4]), (2, [y1_21, x1_1, x1_3, x1_0, x1_2, x1_4])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d1_8 : ∀ m ∈ g1_8, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g1_8 all_nil (by decide +kernel)

def g1_9 : List (ℕ × List ℕ) := [(2, [y1_22, x1_1, x1_3, x1_0, x1_2, x1_4]), (2, [y1_23, x1_1, x1_3, x1_0, x1_2, x1_4]), (2, [y1_24, x1_1, x1_4, x1_0, x1_2, x1_3])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d1_9 : ∀ m ∈ g1_9, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g1_9 all_nil (by decide +kernel)

def g1_10 : List (ℕ × List ℕ) := [(2, [y1_25, x1_1, x1_4, x1_0, x1_2, x1_3]), (2, [y1_26, x1_1, x1_4, x1_0, x1_2, x1_3])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d1_10 : ∀ m ∈ g1_10, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g1_10 all_nil (by decide +kernel)

def g1_11 : List (ℕ × List ℕ) := [(2, [y1_27, x1_1, x1_4, x1_0, x1_2, x1_3]), (2, [y1_28, x1_2, x1_3, x1_0, x1_1, x1_4]), (2, [y1_29, x1_2, x1_3, x1_0, x1_1, x1_4])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d1_11 : ∀ m ∈ g1_11, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g1_11 all_nil (by decide +kernel)

def g1_12 : List (ℕ × List ℕ) := [(2, [y1_30, x1_2, x1_3, x1_0, x1_1, x1_4]), (2, [y1_31, x1_2, x1_3, x1_0, x1_1, x1_4]), (2, [y1_32, x1_2, x1_4, x1_0, x1_1, x1_3])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d1_12 : ∀ m ∈ g1_12, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g1_12 all_nil (by decide +kernel)

def g1_13 : List (ℕ × List ℕ) := [(3, [y1_33, x1_4, x1_0, x1_1, x1_3])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d1_13 : ∀ m ∈ g1_13, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g1_13 all_nil (by decide +kernel)

def g1_14 : List (ℕ × List ℕ) := [(2, [y1_33, x1_2, x1_4, x1_0, x1_1, x1_3])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d1_14 : ∀ m ∈ g1_14, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g1_14 all_nil (by decide +kernel)

def g1_15 : List (ℕ × List ℕ) := [(3, [y1_34, x1_4, x1_0, x1_1, x1_3])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d1_15 : ∀ m ∈ g1_15, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g1_15 all_nil (by decide +kernel)

def g1_16 : List (ℕ × List ℕ) := [(2, [y1_34, x1_2, x1_4, x1_0, x1_1, x1_3])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d1_16 : ∀ m ∈ g1_16, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g1_16 all_nil (by decide +kernel)

def g1_17 : List (ℕ × List ℕ) := [(2, [y1_35, x1_2, x1_4, x1_0, x1_1, x1_3])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d1_17 : ∀ m ∈ g1_17, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g1_17 all_nil (by decide +kernel)

def g1_18 : List (ℕ × List ℕ) := [(2, [y1_36, x1_3, x1_4, x1_0, x1_1, x1_2]), (2, [y1_37, x1_3, x1_4, x1_0, x1_1, x1_2])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d1_18 : ∀ m ∈ g1_18, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g1_18 all_nil (by decide +kernel)

def g1_19 : List (ℕ × List ℕ) := [(2, [y1_38, x1_3, x1_4, x1_0, x1_1, x1_2]), (2, [y1_39, x1_3, x1_4, x1_0, x1_1, x1_2])]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem d1_19 : ∀ m ∈ g1_19, Dead 7 m.1 m.2 :=
  dead_group [] 0 7 g1_19 all_nil (by decide +kernel)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reject1N : searchZ 8 rows1N = false :=
  search_of_run (g1_0 ++ (g1_1 ++ (g1_2 ++ (g1_3 ++ (g1_4 ++ (g1_5 ++ (g1_6 ++ (g1_7 ++ (g1_8 ++ (g1_9 ++ (g1_10 ++ (g1_11 ++ (g1_12 ++ (g1_13 ++ (g1_14 ++ (g1_15 ++ (g1_16 ++ (g1_17 ++ (g1_18 ++ (g1_19)))))))))))))))))))) 6 8 rows1N (all_append d1_0 (all_append d1_1 (all_append d1_2 (all_append d1_3 (all_append d1_4 (all_append d1_5 (all_append d1_6 (all_append d1_7 (all_append d1_8 (all_append d1_9 (all_append d1_10 (all_append d1_11 (all_append d1_12 (all_append d1_13 (all_append d1_14 (all_append d1_15 (all_append d1_16 (all_append d1_17 (all_append d1_18 (d1_19)))))))))))))))))))) (by decide +kernel)

theorem reject1 : search 8 rows1 = false :=
  search_of_fast 8 rows1 (by rw [rows1_nat]; exact reject1N)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem sample1_ok : ∀ k : Fin 256, target (fun i => (full1.getD i.val 0)[k.val]) = (~~~goal)[k.val] := by
  decide +kernel

theorem full1_holds : ∀ u ∈ full1, holds rows1.toFinset u := by
  intro u hu
  simp only [full1, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact .inr (.inl rfl)
    | exact .inr (.inr ⟨_, List.mem_toFinset.mpr (by simp [rows1]), .inl rfl⟩)

theorem hnc0 : ¬ constOn ⟨2, by decide⟩ false target := by
  rintro ⟨b, hb⟩
  have h1 := hb (fun i => Nat.testBit 1 i.val) (by decide)
  have h2 := hb (fun i => Nat.testBit 0 i.val) (by decide)
  have hv1 : target (fun i => Nat.testBit 1 i.val) = false := by decide +kernel
  have hv2 : target (fun i => Nat.testBit 0 i.val) = true := by decide +kernel
  rw [hv1] at h1; rw [hv2] at h2; rw [← h1] at h2; exact Bool.noConfusion h2

theorem hnc1 : ¬ constOn ⟨2, by decide⟩ true target := by
  rintro ⟨b, hb⟩
  have h1 := hb (fun i => Nat.testBit 5 i.val) (by decide)
  have h2 := hb (fun i => Nat.testBit 4 i.val) (by decide)
  have hv1 : target (fun i => Nat.testBit 5 i.val) = false := by decide +kernel
  have hv2 : target (fun i => Nat.testBit 4 i.val) = true := by decide +kernel
  rw [hv1] at h1; rw [hv2] at h2; rw [← h1] at h2; exact Bool.noConfusion h2

def Below (w v : List Bool) : Prop :=
  w.length = v.length ∧ ∀ i, w.getD i false = true → v.getD i false = true

def plain (g : Gate) : Prop := g.op = GateOp.and ∨ g.op = GateOp.or

theorem below_snoc {w v : List Bool} (h : Below w v) {c e : Bool} (hc : c = true → e = true) :
    Below (w ++ [c]) (v ++ [e]) := by
  refine ⟨by simp [h.1], fun i hi => ?_⟩
  rcases Nat.lt_trichotomy i w.length with lt | eq | gt
  · rw [List.getD_append _ _ _ _ lt] at hi
    rw [List.getD_append _ _ _ _ (h.1 ▸ lt)]
    exact h.2 i hi
  · subst eq
    rw [List.getD_append_right _ _ _ _ (Nat.le_refl _)] at hi
    rw [h.1, List.getD_append_right _ _ _ _ (Nat.le_refl _)]
    simp only [Nat.sub_self, List.getD_cons_zero] at hi ⊢
    exact hc hi
  · rw [List.getD_eq_default _ _ (by simp; omega)] at hi
    exact absurd hi (by simp)

theorem below_step {w v : List Bool} (h : Below w v) (g : Gate) (hg : plain g) :
    Below (step w g) (step v g) := by
  apply below_snoc h
  rcases hg with e | e
  · rw [e]
    simp only [GateOp.eval, List.all_eq_true, List.mem_map, id]
    rintro all x ⟨j, hj, rfl⟩
    exact h.2 j (all _ ⟨j, hj, rfl⟩)
  · rw [e]
    simp only [GateOp.eval, List.any_eq_true, List.mem_map, id]
    rintro ⟨x, ⟨j, hj, rfl⟩, hx⟩
    exact ⟨_, ⟨j, hj, rfl⟩, h.2 j hx⟩

theorem below_fold (gs : List Gate) (hg : ∀ g ∈ gs, plain g) :
    ∀ {w v : List Bool}, Below w v → Below (gs.foldl step w) (gs.foldl step v) := by
  induction gs with
  | nil => intro w v h; exact h
  | cons g gs ih =>
    intro w v h
    exact ih (fun t ht => hg t (List.mem_cons_of_mem _ ht)) (below_step h g (hg g List.mem_cons_self))

theorem below_inputs {n : ℕ} (x y : Fin n → Bool) (hxy : ∀ j, x j = true → y j = true) :
    Below (List.ofFn x) (List.ofFn y) := by
  refine ⟨by simp, fun i hi => ?_⟩
  by_cases h : i < n
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, h, dite_true, Option.getD_some] at hi ⊢
    exact hxy _ hi
  · rw [List.getD_eq_default _ _ (by simp; omega)] at hi
    exact absurd hi (by simp)

theorem eval_fold (gs : List Gate) (o : ℕ) (x : List Bool) :
    Circuit.eval ⟨gs, o⟩ x = (gs.foldl step x).getD o false := rfl

theorem no_not {n : ℕ} (gs : List Gate) (o : ℕ) (hg : ∀ g ∈ gs, plain g)
    (x y : Fin n → Bool) (hxy : ∀ j, x j = true → y j = true)
    (hx : Circuit.eval ⟨gs, o⟩ (List.ofFn x) = true) : Circuit.eval ⟨gs, o⟩ (List.ofFn y) = true := by
  rw [eval_fold] at hx ⊢
  exact (below_fold gs hg (below_inputs x y hxy)).2 o hx

def reads (g : Gate) (w : List Bool) : Bool := (g.inputs.map fun i => w.getD i false).headD false

theorem reads_below (g : Gate) {w v : List Bool} (h : Below w v) (hr : reads g w = true) :
    reads g v = true := by
  unfold reads at hr ⊢
  cases hi : g.inputs with
  | nil => rw [hi] at hr; simp at hr
  | cons a rest =>
    rw [hi] at hr
    simp only [List.map_cons, List.headD_cons] at hr ⊢
    exact h.2 a hr

theorem one_drop {n : ℕ} (pre post : List Gate) (g : Gate) (o : ℕ) (hg : g.op = GateOp.not)
    (hpre : ∀ t ∈ pre, plain t) (hpost : ∀ t ∈ post, plain t)
    (x y : Fin n → Bool) (hxy : ∀ j, x j = true → y j = true)
    (hx : Circuit.eval ⟨pre ++ g :: post, o⟩ (List.ofFn x) = true)
    (hy : Circuit.eval ⟨pre ++ g :: post, o⟩ (List.ofFn y) = false) :
    reads g (pre.foldl step (List.ofFn x)) = false ∧ reads g (pre.foldl step (List.ofFn y)) = true := by
  have early := below_fold pre hpre (below_inputs x y hxy)
  rw [eval_fold, List.foldl_append, List.foldl_cons] at hx hy
  have shape (w : List Bool) : step w g = w ++ [!reads g w] := by
    simp only [step, hg, GateOp.eval, reads]
  rw [shape] at hx hy
  cases rx : reads g (pre.foldl step (List.ofFn x)) <;>
    cases ry : reads g (pre.foldl step (List.ofFn y))
  · rw [rx] at hx; rw [ry] at hy
    have late := below_fold post hpost (below_snoc early (c := !false) (e := !false) id)
    rw [late.2 o hx] at hy
    exact absurd hy (by simp)
  · exact ⟨rfl, rfl⟩
  · rw [reads_below g early rx] at ry
    exact absurd ry (by simp)
  · rw [rx] at hx; rw [ry] at hy
    have late := below_fold post hpost (below_snoc early (c := !true) (e := !true) id)
    rw [late.2 o hx] at hy
    exact absurd hy (by simp)

theorem two_drops {n : ℕ} (pre post : List Gate) (g : Gate) (o : ℕ) (hg : g.op = GateOp.not)
    (hpre : ∀ t ∈ pre, plain t) (hpost : ∀ t ∈ post, plain t)
    (x1 x2 x3 x4 : Fin n → Bool)
    (h12 : ∀ j, x1 j = true → x2 j = true) (h23 : ∀ j, x2 j = true → x3 j = true)
    (h34 : ∀ j, x3 j = true → x4 j = true)
    (e1 : Circuit.eval ⟨pre ++ g :: post, o⟩ (List.ofFn x1) = true)
    (e2 : Circuit.eval ⟨pre ++ g :: post, o⟩ (List.ofFn x2) = false)
    (e3 : Circuit.eval ⟨pre ++ g :: post, o⟩ (List.ofFn x3) = true)
    (e4 : Circuit.eval ⟨pre ++ g :: post, o⟩ (List.ofFn x4) = false) : False := by
  have a := (one_drop pre post g o hg hpre hpost x1 x2 h12 e1 e2).2
  have b := (one_drop pre post g o hg hpre hpost x3 x4 h34 e3 e4).1
  rw [reads_below g (below_fold pre hpre (below_inputs x2 x3 h23)) a] at b
  exact absurd b (by simp)

theorem split_not (gs : List Gate) (hl : ∀ g ∈ gs, legal g) :
    (∀ g ∈ gs, plain g) ∨
    (binaryCost gs + 1 ≤ gs.length ∧ ∃ pre g post, gs = pre ++ g :: post ∧ g.op = GateOp.not ∧
      (∀ t ∈ pre, plain t) ∧ (∀ t ∈ post, plain t)) ∨
    binaryCost gs + 2 ≤ gs.length := by
  induction gs with
  | nil => exact .inl (by simp)
  | cons a t ih =>
    have cap : binaryCost t ≤ t.length := List.length_filter_le _ _
    rcases (hl a List.mem_cons_self).1 with op | op | op
    all_goals have ih := ih (fun g hg => hl g (List.mem_cons_of_mem _ hg))
    · have cost : binaryCost (a :: t) = binaryCost t + 1 := by simp [binaryCost, isBinary, op]
      rcases ih with h0 | ⟨c, pre, g, post, e, hg, hpre, hpost⟩ | h2
      · exact .inl (by
          intro g hg
          rcases List.mem_cons.mp hg with rfl | hg
          · exact .inl op
          · exact h0 g hg)
      · refine .inr (.inl ⟨by rw [cost, List.length_cons]; omega, a :: pre, g, post, by rw [e]; rfl, hg, ?_, hpost⟩)
        intro u hu
        rcases List.mem_cons.mp hu with rfl | hu
        · exact .inl op
        · exact hpre u hu
      · exact .inr (.inr (by rw [cost, List.length_cons]; omega))
    · have cost : binaryCost (a :: t) = binaryCost t + 1 := by simp [binaryCost, isBinary, op]
      rcases ih with h0 | ⟨c, pre, g, post, e, hg, hpre, hpost⟩ | h2
      · exact .inl (by
          intro g hg
          rcases List.mem_cons.mp hg with rfl | hg
          · exact .inr op
          · exact h0 g hg)
      · refine .inr (.inl ⟨by rw [cost, List.length_cons]; omega, a :: pre, g, post, by rw [e]; rfl, hg, ?_, hpost⟩)
        intro u hu
        rcases List.mem_cons.mp hu with rfl | hu
        · exact .inr op
        · exact hpre u hu
      · exact .inr (.inr (by rw [cost, List.length_cons]; omega))
    · have cost : binaryCost (a :: t) = binaryCost t := by simp [binaryCost, isBinary, op]
      rcases ih with h0 | ⟨c, pre, g, post, e, hg, hpre, hpost⟩ | h2
      · exact .inr (.inl ⟨by rw [cost, List.length_cons]; omega, [], a, t, rfl, op, by simp, h0⟩)
      · exact .inr (.inr (by rw [cost, List.length_cons]; omega))
      · exact .inr (.inr (by rw [cost, List.length_cons]; omega))


def p1 : Fin 6 → Bool := fun i => Nat.testBit 0 i.val
theorem v1 : target p1 = true := by decide +kernel
def p2 : Fin 6 → Bool := fun i => Nat.testBit 1 i.val
theorem v2 : target p2 = false := by decide +kernel
def p3 : Fin 6 → Bool := fun i => Nat.testBit 21 i.val
theorem v3 : target p3 = true := by decide +kernel
def p4 : Fin 6 → Bool := fun i => Nat.testBit 29 i.val
theorem v4 : target p4 = false := by decide +kernel
theorem le12 : ∀ j, p1 j = true → p2 j = true := by decide
theorem le23 : ∀ j, p2 j = true → p3 j = true := by decide
theorem le34 : ∀ j, p3 j = true → p4 j = true := by decide

theorem checked : HasCircuitSize 6 target 13 ∧ ∀ t : ℕ, HasCircuitSize 6 target t → 13 ≤ t := by
  constructor
  · exact ⟨witness, by simp [FanInTwo, witness], by decide, witness_ok⟩
  · rintro s ⟨C, fits, size, computes⟩
    have low := bound_from_2ge ⟨2, by decide⟩ 8 rows0 full0 rows1 full1 rfl rfl (by decide) (by decide) full0_holds full1_holds (by decide) (by decide) reject0 reject1 sample0_ok sample1_ok hnc0 hnc1 hnd C.gates C.output fits computes
    have cap : binaryCost C.gates ≤ C.gates.length := List.length_filter_le _ _
    change C.gates.length ≤ s at size
    rcases split_not C.gates fits with h0 | ⟨-, pre, g, post, e, hg, hpre, hpost⟩ | h2
    · have e := no_not C.gates C.output h0 p1 p2 le12 ((computes p1).trans v1)
      exact (Bool.false_ne_true (v2.symm.trans ((computes p2).symm.trans e))).elim
    · have val (x : Fin 6 → Bool) : Circuit.eval ⟨pre ++ g :: post, C.output⟩ (List.ofFn x) = target x := by
        rw [← e]; exact computes x
      exact (two_drops pre post g C.output hg hpre hpost p1 p2 p3 p4 le12 le23 le34
        ((val p1).trans v1) ((val p2).trans v2) ((val p3).trans v3) ((val p4).trans v4)).elim
    · omega

end PEqualNP.Outside.V_meta_127467__k13

theorem PEqualNP.Outside.V_meta_127467__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12294977068351981781 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12294977068351981781 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  PEqualNP.Outside.V_meta_127467__k13.checked
