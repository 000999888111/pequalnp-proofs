import Mathlib
import PEqualNP.Defs

-- The signed circuit search is adapted from L_meta_15189.
namespace PEqualNP.Outside.V_meta_77124__k9_aux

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

abbrev W := BitVec 88

def ops (x y : W) : List W := [x &&& y, x ||| y, x &&& ~~~y, y &&& ~~~x]
def sep (x : W) : BitVec 44 := ((x >>> 44) ^^^ x).setWidth 44
def cuts (ws : List W) : BitVec 44 := ws.foldr (fun w v => sep w ||| v) 0
def goal : W := (-1 : BitVec 44) ++ (0 : BitVec 44)
def singles {α : Type} : List α → List (α × List α)
  | [] => []
  | a :: rest => (a, rest) :: (singles rest).map (fun (b, bs) => (b, a :: bs))

def pairs {α : Type} : List α → List (α × α × List α)
  | [] => []
  | a :: rest => (singles rest).map (fun (b, bs) => (a, b, bs)) ++
      (pairs rest).map (fun (b, c, bs) => (b, c, a :: bs))

set_option maxRecDepth 100000 in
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

set_option maxRecDepth 100000 in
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

def differs (i : Fin 44) (w : W) : Prop :=
  w.getLsbD (44+i.val) ≠ w.getLsbD i.val

set_option maxRecDepth 100000 in
theorem ops_differs (i : Fin 44) (a b : W) (z : W) (hz : z ∈ basicOps a b)
    (hd : differs i z) : differs i a ∨ differs i b := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  by_contra fail
  have ha : ¬ differs i a := fun h => fail (.inl h)
  have hb : ¬ differs i b := fun h => fail (.inr h)
  apply hd
  unfold differs at ha hb
  have ha' : a.getLsbD (44 + i.val) = a.getLsbD i.val := Classical.byContradiction ha
  have hb' : b.getLsbD (44 + i.val) = b.getLsbD i.val := Classical.byContradiction hb
  have hi : 44+i.val < 88 := by omega
  have hi' : i.val < 88 := by omega
  rcases hz with rfl | rfl | rfl | rfl <;>
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, hi, hi', decide_true,
      Bool.true_and, ha', hb']

set_option maxRecDepth 100000 in
theorem cuts_spec (ws : List W) (i : Fin 44) :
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
  change (cuts ws)[j] = (BitVec.allOnes 44)[j]
  rw [BitVec.getElem_allOnes]
  simpa only [BitVec.getLsbD_eq_getElem hj] using hbit

set_option maxRecDepth 100000 in
theorem ops_swap (a b : W) : basicOps a b = basicOps b a := by
  ext z
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
  rw [BitVec.and_comm a b, BitVec.or_comm a b]
  grind

def keepChoices (a b : W) (r : List W) : List (List W) := [r, a :: r, b :: r, a :: b :: r]

set_option maxRecDepth 100000 in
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

set_option maxRecDepth 100000 in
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

set_option maxRecDepth 100000 in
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

set_option maxRecDepth 100000 in
theorem holds_insert {av : Finset W} {z a : W} (h : holds av z) : holds (insert a av) z := by
  rcases h with h|h|⟨u,hu,he⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨u,Finset.mem_insert_of_mem hu,he⟩)

set_option maxRecDepth 100000 in
theorem holds_not {av : Finset W} {z : W} (h : holds av z) : holds av (~~~z) := by
  rcases h with rfl|rfl|⟨a,ha,he⟩
  · exact .inr (.inl rfl)
  · exact .inl BitVec.not_not
  · rcases he with he|he <;> rw [he]
    · exact .inr (.inr ⟨a, ha, .inr rfl⟩)
    · exact .inr (.inr ⟨a, ha, .inl BitVec.not_not⟩)

def reachable (av : Finset W) (z : W) : Prop :=
  holds av z ∨ ∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ w ∈ basicOps a b, holds (insert w av) z

set_option maxRecDepth 100000 in
theorem reachable_not {av : Finset W} {z : W} (h : reachable av z) : reachable av (~~~z) := by
  rcases h with h|⟨a,ha,b,hb,ne,w,hop,hw⟩
  · exact .inl (holds_not h)
  · exact .inr ⟨a,ha,b,hb,ne,w,hop,holds_not hw⟩

set_option maxRecDepth 100000 in
theorem and_reach {av : Finset W} {x y : W} (hx : holds av x) (hy : holds av y) :
    reachable av (x &&& y) := by
  have const : holds av (0 : W) := .inl rfl
  have oldx := hx
  rcases hx with rfl|rfl|⟨a,ha,ea⟩
  · rw [show (0 : W) &&& y = 0 from BitVec.zero_and]; exact .inl const
  · change reachable av (BitVec.allOnes 88 &&& y)
    rw [BitVec.allOnes_and]; exact .inl hy
  rcases hy with rfl|rfl|⟨b,hb,eb⟩
  · rw [show x &&& (0 : W) = 0 from BitVec.and_zero]; exact .inl const
  · change reachable av (x &&& BitVec.allOnes 88)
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

set_option maxRecDepth 100000 in
theorem or_reach {av : Finset W} {x y : W} (hx : holds av x) (hy : holds av y) :
    reachable av (x ||| y) := by
  simpa only [BitVec.not_and, BitVec.not_not] using reachable_not (and_reach (holds_not hx) (holds_not hy))

private def bit (k : Fin 88) (z : W) : Bool := z[k.val]
private def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

set_option maxRecDepth 100000 in
private theorem read_bit (w : List W) (i : ℕ) (k : Fin 88) :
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

set_option maxRecDepth 100000 in
theorem action_spec (w : List W) (g : Gate) (hg : legal g) (k : Fin 88) :
    step (w.map (bit k)) g = (w ++ [action w g]).map (bit k) := by
  obtain ⟨op,args⟩ := g
  obtain ⟨hop,cap⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change args.length ≤ 2 at cap
  rcases args with _|⟨i,_|⟨j,_|⟨u,tail⟩⟩⟩ <;> simp at cap
  all_goals have bit0 : (0 : W)[k.val] = false := by change ((0 : BitVec 88))[k.val] = false; simp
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

set_option maxRecDepth 100000 in
theorem available_read {av : Finset W} {w : List W} (hw : ∀ u ∈ w, holds av u) (i : ℕ) :
    holds av (w.getD i 0) := by
  by_cases h : i < w.length
  · exact hw _ (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h])
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt h)]
    exact .inl rfl

set_option maxRecDepth 100000 in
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

set_option maxRecDepth 100000 in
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

def Fk (x : Fin 6 → Bool) : Bool :=
  Nat.testBit 868614185943039 (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

theorem bound_from_search (inputs : List W) (width : inputs.length = 6)
    (nd : inputs.Nodup) (reject : search 7 inputs = false)
    (sample : ∀ k : Fin 88, Fk (fun i => (inputs.getD i.val 0)[k.val]) = (~~~goal)[k.val])
    (gs : List Gate) (o : ℕ) (hg : ∀ g ∈ gs, legal g)
    (he : ∀ x : Fin 6 → Bool, Circuit.eval ⟨gs, o⟩ (List.ofFn x) = Fk x) :
    7 < binaryCost gs := by
  by_contra hnot
  have low : binaryCost gs ≤ 7 := Nat.le_of_not_lt hnot
  have init : ∀ u ∈ inputs, holds inputs.toFinset u := by
    intro u hu
    exact .inr (.inr ⟨u, List.mem_toFinset.mpr hu, .inl rfl⟩)
  have evaluate (k : Fin 88) :
      (gs.foldl step (inputs.map (bit k))).getD o false = bit k (~~~goal) := by
    let x (i : Fin 6) : Bool := bit k (inputs.getD i.val 0)
    have same : List.ofFn x = inputs.map (bit k) := by
      apply List.ext_getElem
      · simp [width]
      · intro i hi hj
        have hlt : i < inputs.length := by simpa using hj
        simp only [List.getElem_ofFn, List.getElem_map, x, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hlt, Option.getD_some]
    change Circuit.eval ⟨gs, o⟩ (inputs.map (bit k)) = bit k (~~~goal)
    rw [← same, he]
    exact sample k
  obtain ⟨t, ht, run⟩ := compile gs o hg inputs inputs.toFinset init evaluate
  have lift {a c : ℕ} (h : a ≤ c) (hr : build basicOps t a inputs.toFinset) :
      build basicOps t c inputs.toFinset := by
    induction h with
    | refl => exact hr
    | step _ ih => exact Or.inl ih
  exact Bool.noConfusion (reject.symm.trans (search_complete ht 7 inputs nd (lift low run)))

-- Paired columns encode the 44 edges where the target changes value.
def rowsK : List W := [(15433754039639 * 2 ^ 44 + 15394025592151 : W), (2573699802746 * 2 ^ 44 + 31079163514 : W), (5197976274844 * 2 ^ 44 + 241584015260 : W), (10169764280351 * 2 ^ 44 + 273804687391 : W), (17474793242592 * 2 ^ 44 + 17317308661728 : W), (17592186044415 * 2 ^ 44 + 17592185520128 : W)]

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


def w0 : W := 15433754039639 * 2 ^ 44 + 15394025592151
def w1 : W := 2573699802746 * 2 ^ 44 + 31079163514
def w2 : W := 5197976274844 * 2 ^ 44 + 241584015260
def w3 : W := 10169764280351 * 2 ^ 44 + 273804687391
def w4 : W := 17474793242592 * 2 ^ 44 + 17317308661728
def w5 : W := 17592186044415 * 2 ^ 44 + 17592185520128
def s0 : State := (2, [w0, w1, w2, w3, w4, w5])
def w6 : W := 2204130100306 * 2 ^ 44 + 811877458
def s1 : State := (0, [w6, w0, w1, w2, w3, w4, w5])
def w7 : W := 15803323742079 * 2 ^ 44 + 15424292878207
def s2 : State := (0, [w7, w0, w1, w2, w3, w4, w5])
def w8 : W := 13229623939333 * 2 ^ 44 + 15393213714693
def s3 : State := (0, [w8, w0, w1, w2, w3, w4, w5])
def w9 : W := 369569702440 * 2 ^ 44 + 30267286056
def s4 : State := (0, [w9, w0, w1, w2, w3, w4, w5])
def w10 : W := 4433262216468 * 2 ^ 44 + 855966996
def s5 : State := (0, [w10, w0, w2, w1, w3, w4, w5])
def w11 : W := 16198468098015 * 2 ^ 44 + 15634753640415
def s6 : State := (0, [w11, w0, w2, w1, w3, w4, w5])
def w12 : W := 11000491823171 * 2 ^ 44 + 15393169625155
def s7 : State := (0, [w12, w0, w2, w1, w3, w4, w5])
def w13 : W := 764714058376 * 2 ^ 44 + 240728048264
def s8 : State := (0, [w13, w0, w2, w1, w3, w4, w5])
def w14 : W := 8836109651991 * 2 ^ 44 + 348183
def s9 : State := (1, [w14, w3, w1, w2, w4, w5])
def s10 : State := (0, [w14, w3, w1, w2, w4, w5])
def s11 : State := (0, [w3, w14, w1, w2, w4, w5])
def w15 : W := 1333654628360 * 2 ^ 44 + 273804339208
def s12 : State := (0, [w15, w14, w1, w2, w4, w5])
def s13 : State := (0, [w15, w3, w1, w2, w4, w5])
def w16 : W := 11405243676287 * 2 ^ 44 + 31079233151
def s14 : State := (0, [w16, w14, w3, w2, w4, w5])
def w17 : W := 2569134024296 * 2 ^ 44 + 31078884968
def s15 : State := (0, [w17, w14, w3, w2, w4, w5])
def w18 : W := 13999440648095 * 2 ^ 44 + 241584035743
def s16 : State := (0, [w18, w14, w3, w1, w4, w5])
def w19 : W := 5163330996104 * 2 ^ 44 + 241583687560
def s17 : State := (0, [w19, w14, w3, w1, w4, w5])
def w20 : W := 17514809524215 * 2 ^ 44 + 17317308661751
def s18 : State := (1, [w20, w3, w1, w2, w5])
def s19 : State := (0, [w20, w14, w3, w1, w2, w5])
def s20 : State := (0, [w20, w4, w3, w1, w2, w5])
def w21 : W := 40016281623 * 2 ^ 44 + 23
def s21 : State := (0, [w21, w4, w3, w1, w2, w5])
def w22 : W := 8678699872224 * 2 ^ 44 + 17317308313568
def s22 : State := (0, [w22, w14, w3, w1, w2, w5])
def w23 : W := 8836109651991 * 2 ^ 44 + 0
def s23 : State := (0, [w23, w5, w3, w1, w2, w4])
def w24 : W := 8756076392424 * 2 ^ 44 + 17592185520128
def s24 : State := (0, [w24, w5, w3, w1, w2, w4])
def w25 : W := 10169764280351 * 2 ^ 44 + 273804165120
def s25 : State := (0, [w25, w5, w14, w1, w2, w4])
def w26 : W := 7422421764064 * 2 ^ 44 + 17318381355008
def s26 : State := (0, [w26, w5, w14, w1, w2, w4])
def w27 : W := 2573699802746 * 2 ^ 44 + 31078744064
def s27 : State := (0, [w27, w5, w14, w3, w2, w4])
def w28 : W := 15018486241669 * 2 ^ 44 + 17561106776064
def s28 : State := (0, [w28, w5, w14, w3, w2, w4])
def w29 : W := 5197976274844 * 2 ^ 44 + 241583521792
def s29 : State := (0, [w29, w5, w14, w3, w1, w4])
def w30 : W := 12394209769571 * 2 ^ 44 + 17350601998336
def s30 : State := (0, [w30, w5, w14, w3, w1, w4])
def w31 : W := 17474793242592 * 2 ^ 44 + 17317308137472
def s31 : State := (0, [w31, w5, w14, w3, w1, w2])
def w32 : W := 117392801823 * 2 ^ 44 + 274877382656
def s32 : State := (0, [w32, w5, w14, w3, w1, w2])
def s33 : State := (0, [w14, w0, w3, w1, w2, w4, w5])
def w33 : W := 16767408667999 * 2 ^ 44 + 15667829931359
def s34 : State := (0, [w33, w0, w3, w1, w2, w4, w5])
def w34 : W := 6597644387648 * 2 ^ 44 + 15394025243968
def s35 : State := (0, [w34, w0, w3, w1, w2, w4, w5])
def s36 : State := (1, [w15, w3, w1, w2, w4, w5])
def s37 : State := (0, [w15, w0, w3, w1, w2, w4, w5])
def w35 : W := 15393737758016 * 2 ^ 44 + 15393163138368
def s38 : State := (0, [w35, w0, w4, w1, w2, w3, w5])
def w36 : W := 17514809524215 * 2 ^ 44 + 17318171115511
def s39 : State := (1, [w36, w4, w1, w2, w3, w5])
def s40 : State := (0, [w36, w0, w4, w1, w2, w3, w5])
def w37 : W := 40016281623 * 2 ^ 44 + 862453783
def s41 : State := (1, [w37, w4, w1, w2, w3, w5])
def s42 : State := (0, [w37, w0, w4, w1, w2, w3, w5])
def w38 : W := 2081055484576 * 2 ^ 44 + 1924145523360
def s43 : State := (0, [w38, w0, w4, w1, w2, w3, w5])
def w39 : W := 15433754039639 * 2 ^ 44 + 15394025242624
def s44 : State := (1, [w39, w5, w1, w2, w3, w4])
def s45 : State := (0, [w39, w0, w5, w1, w2, w3, w4])
def w40 : W := 17592186044415 * 2 ^ 44 + 17592185869655
def s46 : State := (0, [w40, w0, w5, w1, w2, w3, w4])
def w41 : W := 0 * 2 ^ 44 + 349527
def s47 : State := (0, [w41, w0, w5, w1, w2, w3, w4])
def w42 : W := 2158432004776 * 2 ^ 44 + 2198160277504
def s48 : State := (1, [w42, w5, w1, w2, w3, w4])
def s49 : State := (0, [w42, w0, w5, w1, w2, w3, w4])
def w43 : W := 78316439064 * 2 ^ 44 + 1007027736
def s50 : State := (0, [w43, w1, w2, w0, w3, w4, w5])
def w44 : W := 7693359638526 * 2 ^ 44 + 271656151038
def s51 : State := (0, [w44, w1, w2, w0, w3, w4, w5])
def w45 : W := 2495383363682 * 2 ^ 44 + 30072135778
def s52 : State := (0, [w45, w1, w2, w0, w3, w4, w5])
def w46 : W := 5119659835780 * 2 ^ 44 + 240576987524
def s53 : State := (0, [w46, w1, w2, w0, w3, w4, w5])
def w47 : W := 99122307098 * 2 ^ 44 + 30065188890
def s54 : State := (0, [w47, w1, w3, w0, w2, w4, w5])
def w48 : W := 12644341775999 * 2 ^ 44 + 274818662015
def s55 : State := (0, [w48, w1, w3, w0, w2, w4, w5])
def w49 : W := 2474577495648 * 2 ^ 44 + 1013974624
def s56 : State := (0, [w49, w1, w3, w0, w2, w4, w5])
def w50 : W := 10070641973253 * 2 ^ 44 + 243739498501
def s57 : State := (0, [w50, w1, w3, w0, w2, w4, w5])
def w51 : W := 2491757782624 * 2 ^ 44 + 419424
def s58 : State := (0, [w51, w1, w4, w0, w2, w3, w5])
def w52 : W := 17556735262714 * 2 ^ 44 + 17348387405818
def s59 : State := (0, [w52, w1, w4, w0, w2, w3, w5])
def w53 : W := 81942020122 * 2 ^ 44 + 31078744090
def s60 : State := (0, [w53, w1, w4, w0, w2, w3, w5])
def w54 : W := 14983035459968 * 2 ^ 44 + 17317308242304
def s61 : State := (0, [w54, w1, w4, w0, w2, w3, w5])
def s62 : State := (1, [w27, w5, w0, w2, w3, w4])
def s63 : State := (0, [w27, w1, w5, w0, w2, w3, w4])
def w55 : W := 17592186044415 * 2 ^ 44 + 17592185939578
def s64 : State := (0, [w55, w1, w5, w0, w2, w3, w4])
def w56 : W := 0 * 2 ^ 44 + 419450
def s65 : State := (0, [w56, w1, w5, w0, w2, w3, w4])
def s66 : State := (1, [w28, w5, w0, w2, w3, w4])
def s67 : State := (0, [w28, w1, w5, w0, w2, w3, w4])
def w57 : W := 249460916252 * 2 ^ 44 + 240518660124
def s68 : State := (0, [w57, w2, w3, w0, w1, w4, w5])
def w58 : W := 15118279638943 * 2 ^ 44 + 274870042527
def s69 : State := (0, [w58, w2, w3, w0, w1, w4, w5])
def w59 : W := 4948515358592 * 2 ^ 44 + 1065355136
def s70 : State := (0, [w59, w2, w3, w0, w1, w4, w5])
def w60 : W := 9920303364099 * 2 ^ 44 + 33286027267
def s71 : State := (0, [w60, w2, w3, w0, w1, w4, w5])
def w61 : W := 5085954803584 * 2 ^ 44 + 493440
def s72 : State := (0, [w61, w2, w4, w0, w1, w3, w5])
def w62 : W := 17586814713852 * 2 ^ 44 + 17558892183548
def s73 : State := (0, [w62, w2, w4, w0, w1, w3, w5])
def w63 : W := 112021471260 * 2 ^ 44 + 241583521820
def s74 : State := (0, [w63, w2, w4, w0, w1, w3, w5])
def w64 : W := 12388838439008 * 2 ^ 44 + 17317308168288
def s75 : State := (0, [w64, w2, w4, w0, w1, w3, w5])
def s76 : State := (1, [w29, w5, w0, w1, w3, w4])
def s77 : State := (0, [w29, w2, w5, w0, w1, w3, w4])
def w65 : W := 17592186044415 * 2 ^ 44 + 17592186013596
def s78 : State := (0, [w65, w2, w5, w0, w1, w3, w4])
def w66 : W := 0 * 2 ^ 44 + 493468
def s79 : State := (0, [w66, w2, w5, w0, w1, w3, w4])
def s80 : State := (1, [w30, w5, w0, w1, w3, w4])
def s81 : State := (0, [w30, w2, w5, w0, w1, w3, w4])
def w67 : W := 10052371478528 * 2 ^ 44 + 522240
def s82 : State := (0, [w67, w3, w4, w0, w1, w2, w5])
def w68 : W := 17592186044415 * 2 ^ 44 + 17591112826879
def s83 : State := (0, [w68, w3, w4, w0, w1, w2, w5])
def w69 : W := 117392801823 * 2 ^ 44 + 273804165151
def s84 : State := (0, [w69, w3, w4, w0, w1, w2, w5])
def w70 : W := 7422421764064 * 2 ^ 44 + 17317308139488
def s85 : State := (0, [w70, w3, w4, w0, w1, w2, w5])
def s86 : State := (1, [w25, w5, w0, w1, w2, w4])
def s87 : State := (0, [w25, w5, w0, w1, w2, w4])
def s88 : State := (0, [w5, w25, w0, w1, w2, w4])
def s89 : State := (0, [w26, w25, w0, w1, w2, w4])
def s90 : State := (0, [w26, w5, w0, w1, w2, w4])
def s91 : State := (0, [w23, w25, w5, w1, w2, w4])
def w71 : W := 1333654628360 * 2 ^ 44 + 273804165120
def s92 : State := (0, [w71, w25, w5, w1, w2, w4])
def s93 : State := (0, [w39, w5, w25, w1, w2, w4])
def s94 : State := (0, [w42, w5, w25, w1, w2, w4])
def s95 : State := (0, [w27, w5, w25, w0, w2, w4])
def s96 : State := (0, [w28, w5, w25, w0, w2, w4])
def s97 : State := (0, [w29, w5, w25, w0, w1, w4])
def s98 : State := (0, [w30, w5, w25, w0, w1, w4])
def s99 : State := (1, [w31, w25, w0, w1, w2])
def s100 : State := (0, [w31, w5, w25, w0, w1, w2])
def s101 : State := (0, [w31, w4, w25, w0, w1, w2])
def s102 : State := (0, [w32, w5, w25, w0, w1, w2])
def w72 : W := 0 * 2 ^ 44 + 524256
def s103 : State := (0, [w72, w4, w25, w0, w1, w2])
def s104 : State := (0, [w36, w4, w25, w5, w1, w2])
def s105 : State := (0, [w37, w4, w25, w5, w1, w2])
def s106 : State := (0, [w25, w3, w5, w0, w1, w2, w4])
def w73 : W := 17592186044415 * 2 ^ 44 + 17592186042399
def s107 : State := (0, [w73, w3, w5, w0, w1, w2, w4])
def w74 : W := 0 * 2 ^ 44 + 522271
def s108 : State := (0, [w74, w3, w5, w0, w1, w2, w4])
def s109 : State := (1, [w26, w5, w0, w1, w2, w4])
def s110 : State := (0, [w26, w3, w5, w0, w1, w2, w4])
def s111 : State := (1, [w31, w5, w0, w1, w2, w3])
def s112 : State := (0, [w31, w5, w0, w1, w2, w3])
def s113 : State := (0, [w5, w31, w0, w1, w2, w3])
def s114 : State := (0, [w32, w31, w0, w1, w2, w3])
def s115 : State := (0, [w32, w5, w0, w1, w2, w3])
def w75 : W := 17514809524215 * 2 ^ 44 + 17318170940759
def s116 : State := (0, [w75, w31, w5, w1, w2, w3])
def w76 : W := 40016281623 * 2 ^ 44 + 862803287
def s117 : State := (0, [w76, w31, w5, w1, w2, w3])
def s118 : State := (0, [w39, w5, w31, w1, w2, w3])
def s119 : State := (0, [w42, w5, w31, w1, w2, w3])
def s120 : State := (0, [w27, w5, w31, w0, w2, w3])
def s121 : State := (0, [w28, w5, w31, w0, w2, w3])
def s122 : State := (0, [w29, w5, w31, w0, w1, w3])
def s123 : State := (0, [w30, w5, w31, w0, w1, w3])
def s124 : State := (1, [w25, w31, w0, w1, w2])
def s125 : State := (0, [w25, w5, w31, w0, w1, w2])
def s126 : State := (0, [w25, w3, w31, w0, w1, w2])
def s127 : State := (0, [w26, w5, w31, w0, w1, w2])
def s128 : State := (0, [w74, w3, w31, w0, w1, w2])
def s129 : State := (0, [w14, w3, w31, w5, w1, w2])
def s130 : State := (0, [w15, w3, w31, w5, w1, w2])
def s131 : State := (0, [w31, w4, w5, w0, w1, w2, w3])
def w77 : W := 17592186044415 * 2 ^ 44 + 17592186044384
def s132 : State := (0, [w77, w4, w5, w0, w1, w2, w3])
def s133 : State := (0, [w72, w4, w5, w0, w1, w2, w3])
def s134 : State := (1, [w32, w5, w0, w1, w2, w3])
def s135 : State := (0, [w32, w4, w5, w0, w1, w2, w3])
theorem cut1 : optimized 6 s1.1 s1.2 = false := by
  decide +kernel
theorem cut2 : optimized 6 s2.1 s2.2 = false := by
  decide +kernel
theorem cut3 : optimized 6 s3.1 s3.2 = false := by
  decide +kernel
theorem cut4 : optimized 6 s4.1 s4.2 = false := by
  decide +kernel
theorem cut5 : optimized 6 s5.1 s5.2 = false := by
  decide +kernel
theorem cut6 : optimized 6 s6.1 s6.2 = false := by
  decide +kernel
theorem cut7 : optimized 6 s7.1 s7.2 = false := by
  decide +kernel
theorem cut8 : optimized 6 s8.1 s8.2 = false := by
  decide +kernel
theorem cut10 : optimized 5 s10.1 s10.2 = false := by
  decide +kernel
theorem cut11 : optimized 5 s11.1 s11.2 = false := by
  decide +kernel
theorem cut12 : optimized 5 s12.1 s12.2 = false := by
  decide +kernel
theorem cut13 : optimized 5 s13.1 s13.2 = false := by
  decide +kernel
theorem cut14 : optimized 5 s14.1 s14.2 = false := by
  decide +kernel
theorem cut15 : optimized 5 s15.1 s15.2 = false := by
  decide +kernel
theorem cut16 : optimized 5 s16.1 s16.2 = false := by
  decide +kernel
theorem cut17 : optimized 5 s17.1 s17.2 = false := by
  decide +kernel
theorem cut18 : optimized 5 s18.1 s18.2 = false := by
  decide +kernel
theorem cut19 : optimized 5 s19.1 s19.2 = false := by
  decide +kernel
theorem cut20 : optimized 5 s20.1 s20.2 = false := by
  decide +kernel
theorem cut21 : optimized 5 s21.1 s21.2 = false := by
  decide +kernel
theorem cut22 : optimized 5 s22.1 s22.2 = false := by
  decide +kernel
theorem cut23 : optimized 5 s23.1 s23.2 = false := by
  decide +kernel
theorem cut24 : optimized 5 s24.1 s24.2 = false := by
  decide +kernel
theorem cut25 : optimized 5 s25.1 s25.2 = false := by
  decide +kernel
theorem cut26 : optimized 5 s26.1 s26.2 = false := by
  decide +kernel
theorem cut27 : optimized 5 s27.1 s27.2 = false := by
  decide +kernel
theorem cut28 : optimized 5 s28.1 s28.2 = false := by
  decide +kernel
theorem cut29 : optimized 5 s29.1 s29.2 = false := by
  decide +kernel
theorem cut30 : optimized 5 s30.1 s30.2 = false := by
  decide +kernel
theorem cut31 : optimized 5 s31.1 s31.2 = false := by
  decide +kernel
theorem cut32 : optimized 5 s32.1 s32.2 = false := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem cut9 : optimized 6 s9.1 s9.2 = false := by
  apply reject_of_children (k := 5) (layer := [s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27, s28, s29, s30, s31, s32]) (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons, List.any_nil, Bool.false_or, cut10, cut11, cut12, cut13, cut14, cut15, cut16, cut17, cut18, cut19, cut20, cut21, cut22, cut23, cut24, cut25, cut26, cut27, cut28, cut29, cut30, cut31, cut32]
theorem cut33 : optimized 6 s33.1 s33.2 = false := by
  decide +kernel
theorem cut34 : optimized 6 s34.1 s34.2 = false := by
  decide +kernel
theorem cut35 : optimized 6 s35.1 s35.2 = false := by
  decide +kernel
theorem cut36 : optimized 6 s36.1 s36.2 = false := by
  decide +kernel
theorem cut37 : optimized 6 s37.1 s37.2 = false := by
  decide +kernel
theorem cut38 : optimized 6 s38.1 s38.2 = false := by
  decide +kernel
theorem cut39 : optimized 6 s39.1 s39.2 = false := by
  decide +kernel
theorem cut40 : optimized 6 s40.1 s40.2 = false := by
  decide +kernel
theorem cut41 : optimized 6 s41.1 s41.2 = false := by
  decide +kernel
theorem cut42 : optimized 6 s42.1 s42.2 = false := by
  decide +kernel
theorem cut43 : optimized 6 s43.1 s43.2 = false := by
  decide +kernel
theorem cut44 : optimized 6 s44.1 s44.2 = false := by
  decide +kernel
theorem cut45 : optimized 6 s45.1 s45.2 = false := by
  decide +kernel
theorem cut46 : optimized 6 s46.1 s46.2 = false := by
  decide +kernel
theorem cut47 : optimized 6 s47.1 s47.2 = false := by
  decide +kernel
theorem cut48 : optimized 6 s48.1 s48.2 = false := by
  decide +kernel
theorem cut49 : optimized 6 s49.1 s49.2 = false := by
  decide +kernel
theorem cut50 : optimized 6 s50.1 s50.2 = false := by
  decide +kernel
theorem cut51 : optimized 6 s51.1 s51.2 = false := by
  decide +kernel
theorem cut52 : optimized 6 s52.1 s52.2 = false := by
  decide +kernel
theorem cut53 : optimized 6 s53.1 s53.2 = false := by
  decide +kernel
theorem cut54 : optimized 6 s54.1 s54.2 = false := by
  decide +kernel
theorem cut55 : optimized 6 s55.1 s55.2 = false := by
  decide +kernel
theorem cut56 : optimized 6 s56.1 s56.2 = false := by
  decide +kernel
theorem cut57 : optimized 6 s57.1 s57.2 = false := by
  decide +kernel
theorem cut58 : optimized 6 s58.1 s58.2 = false := by
  decide +kernel
theorem cut59 : optimized 6 s59.1 s59.2 = false := by
  decide +kernel
theorem cut60 : optimized 6 s60.1 s60.2 = false := by
  decide +kernel
theorem cut61 : optimized 6 s61.1 s61.2 = false := by
  decide +kernel
theorem cut62 : optimized 6 s62.1 s62.2 = false := by
  decide +kernel
theorem cut63 : optimized 6 s63.1 s63.2 = false := by
  decide +kernel
theorem cut64 : optimized 6 s64.1 s64.2 = false := by
  decide +kernel
theorem cut65 : optimized 6 s65.1 s65.2 = false := by
  decide +kernel
theorem cut66 : optimized 6 s66.1 s66.2 = false := by
  decide +kernel
theorem cut67 : optimized 6 s67.1 s67.2 = false := by
  decide +kernel
theorem cut68 : optimized 6 s68.1 s68.2 = false := by
  decide +kernel
theorem cut69 : optimized 6 s69.1 s69.2 = false := by
  decide +kernel
theorem cut70 : optimized 6 s70.1 s70.2 = false := by
  decide +kernel
theorem cut71 : optimized 6 s71.1 s71.2 = false := by
  decide +kernel
theorem cut72 : optimized 6 s72.1 s72.2 = false := by
  decide +kernel
theorem cut73 : optimized 6 s73.1 s73.2 = false := by
  decide +kernel
theorem cut74 : optimized 6 s74.1 s74.2 = false := by
  decide +kernel
theorem cut75 : optimized 6 s75.1 s75.2 = false := by
  decide +kernel
theorem cut76 : optimized 6 s76.1 s76.2 = false := by
  decide +kernel
theorem cut77 : optimized 6 s77.1 s77.2 = false := by
  decide +kernel
theorem cut78 : optimized 6 s78.1 s78.2 = false := by
  decide +kernel
theorem cut79 : optimized 6 s79.1 s79.2 = false := by
  decide +kernel
theorem cut80 : optimized 6 s80.1 s80.2 = false := by
  decide +kernel
theorem cut81 : optimized 6 s81.1 s81.2 = false := by
  decide +kernel
theorem cut82 : optimized 6 s82.1 s82.2 = false := by
  decide +kernel
theorem cut83 : optimized 6 s83.1 s83.2 = false := by
  decide +kernel
theorem cut84 : optimized 6 s84.1 s84.2 = false := by
  decide +kernel
theorem cut85 : optimized 6 s85.1 s85.2 = false := by
  decide +kernel
theorem cut87 : optimized 5 s87.1 s87.2 = false := by
  decide +kernel
theorem cut88 : optimized 5 s88.1 s88.2 = false := by
  decide +kernel
theorem cut89 : optimized 5 s89.1 s89.2 = false := by
  decide +kernel
theorem cut90 : optimized 5 s90.1 s90.2 = false := by
  decide +kernel
theorem cut91 : optimized 5 s91.1 s91.2 = false := by
  decide +kernel
theorem cut92 : optimized 5 s92.1 s92.2 = false := by
  decide +kernel
theorem cut93 : optimized 5 s93.1 s93.2 = false := by
  decide +kernel
theorem cut94 : optimized 5 s94.1 s94.2 = false := by
  decide +kernel
theorem cut95 : optimized 5 s95.1 s95.2 = false := by
  decide +kernel
theorem cut96 : optimized 5 s96.1 s96.2 = false := by
  decide +kernel
theorem cut97 : optimized 5 s97.1 s97.2 = false := by
  decide +kernel
theorem cut98 : optimized 5 s98.1 s98.2 = false := by
  decide +kernel
theorem cut99 : optimized 5 s99.1 s99.2 = false := by
  decide +kernel
theorem cut100 : optimized 5 s100.1 s100.2 = false := by
  decide +kernel
theorem cut101 : optimized 5 s101.1 s101.2 = false := by
  decide +kernel
theorem cut102 : optimized 5 s102.1 s102.2 = false := by
  decide +kernel
theorem cut103 : optimized 5 s103.1 s103.2 = false := by
  decide +kernel
theorem cut104 : optimized 5 s104.1 s104.2 = false := by
  decide +kernel
theorem cut105 : optimized 5 s105.1 s105.2 = false := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem cut86 : optimized 6 s86.1 s86.2 = false := by
  apply reject_of_children (k := 5) (layer := [s87, s88, s89, s90, s91, s92, s93, s94, s95, s96, s97, s98, s99, s100, s101, s102, s103, s104, s105]) (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons, List.any_nil, Bool.false_or, cut87, cut88, cut89, cut90, cut91, cut92, cut93, cut94, cut95, cut96, cut97, cut98, cut99, cut100, cut101, cut102, cut103, cut104, cut105]
theorem cut106 : optimized 6 s106.1 s106.2 = false := by
  decide +kernel
theorem cut107 : optimized 6 s107.1 s107.2 = false := by
  decide +kernel
theorem cut108 : optimized 6 s108.1 s108.2 = false := by
  decide +kernel
theorem cut109 : optimized 6 s109.1 s109.2 = false := by
  decide +kernel
theorem cut110 : optimized 6 s110.1 s110.2 = false := by
  decide +kernel
theorem cut112 : optimized 5 s112.1 s112.2 = false := by
  decide +kernel
theorem cut113 : optimized 5 s113.1 s113.2 = false := by
  decide +kernel
theorem cut114 : optimized 5 s114.1 s114.2 = false := by
  decide +kernel
theorem cut115 : optimized 5 s115.1 s115.2 = false := by
  decide +kernel
theorem cut116 : optimized 5 s116.1 s116.2 = false := by
  decide +kernel
theorem cut117 : optimized 5 s117.1 s117.2 = false := by
  decide +kernel
theorem cut118 : optimized 5 s118.1 s118.2 = false := by
  decide +kernel
theorem cut119 : optimized 5 s119.1 s119.2 = false := by
  decide +kernel
theorem cut120 : optimized 5 s120.1 s120.2 = false := by
  decide +kernel
theorem cut121 : optimized 5 s121.1 s121.2 = false := by
  decide +kernel
theorem cut122 : optimized 5 s122.1 s122.2 = false := by
  decide +kernel
theorem cut123 : optimized 5 s123.1 s123.2 = false := by
  decide +kernel
theorem cut124 : optimized 5 s124.1 s124.2 = false := by
  decide +kernel
theorem cut125 : optimized 5 s125.1 s125.2 = false := by
  decide +kernel
theorem cut126 : optimized 5 s126.1 s126.2 = false := by
  decide +kernel
theorem cut127 : optimized 5 s127.1 s127.2 = false := by
  decide +kernel
theorem cut128 : optimized 5 s128.1 s128.2 = false := by
  decide +kernel
theorem cut129 : optimized 5 s129.1 s129.2 = false := by
  decide +kernel
theorem cut130 : optimized 5 s130.1 s130.2 = false := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem cut111 : optimized 6 s111.1 s111.2 = false := by
  apply reject_of_children (k := 5) (layer := [s112, s113, s114, s115, s116, s117, s118, s119, s120, s121, s122, s123, s124, s125, s126, s127, s128, s129, s130]) (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons, List.any_nil, Bool.false_or, cut112, cut113, cut114, cut115, cut116, cut117, cut118, cut119, cut120, cut121, cut122, cut123, cut124, cut125, cut126, cut127, cut128, cut129, cut130]
theorem cut131 : optimized 6 s131.1 s131.2 = false := by
  decide +kernel
theorem cut132 : optimized 6 s132.1 s132.2 = false := by
  decide +kernel
theorem cut133 : optimized 6 s133.1 s133.2 = false := by
  decide +kernel
theorem cut134 : optimized 6 s134.1 s134.2 = false := by
  decide +kernel
theorem cut135 : optimized 6 s135.1 s135.2 = false := by
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem cut0 : optimized 7 s0.1 s0.2 = false := by
  apply reject_of_children (k := 6) (layer := [s1, s2, s3, s4, s5, s6, s7, s8, s9, s33, s34, s35, s36, s37, s38, s39, s40, s41, s42, s43, s44, s45, s46, s47, s48, s49, s50, s51, s52, s53, s54, s55, s56, s57, s58, s59, s60, s61, s62, s63, s64, s65, s66, s67, s68, s69, s70, s71, s72, s73, s74, s75, s76, s77, s78, s79, s80, s81, s82, s83, s84, s85, s86, s106, s107, s108, s109, s110, s111, s131, s132, s133, s134, s135]) (by decide +kernel) (by decide +kernel)
  simp only [List.any_cons, List.any_nil, Bool.false_or, cut1, cut2, cut3, cut4, cut5, cut6, cut7, cut8, cut9, cut33, cut34, cut35, cut36, cut37, cut38, cut39, cut40, cut41, cut42, cut43, cut44, cut45, cut46, cut47, cut48, cut49, cut50, cut51, cut52, cut53, cut54, cut55, cut56, cut57, cut58, cut59, cut60, cut61, cut62, cut63, cut64, cut65, cut66, cut67, cut68, cut69, cut70, cut71, cut72, cut73, cut74, cut75, cut76, cut77, cut78, cut79, cut80, cut81, cut82, cut83, cut84, cut85, cut86, cut106, cut107, cut108, cut109, cut110, cut111, cut131, cut132, cut133, cut134, cut135]
theorem rejectK : search 7 rowsK = false := by
  unfold search
  rw [← List.any_filter]
  have filtered : rowsK.sublists.filter
      (fun ws => decide (ws.length ≤ 7+1) && (cuts ws == -1)) = [rowsK] := by decide +kernel
  rw [filtered]
  change (optimized 7 2 rowsK || false) = false
  exact (Bool.or_false _).trans cut0

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem boundK (gs : List Gate) (o : ℕ) (hg : ∀ g ∈ gs, legal g)
    (he : ∀ x : Fin 6 → Bool, Circuit.eval ⟨gs, o⟩ (List.ofFn x) = Fk x) : 7 < binaryCost gs :=
  bound_from_search rowsK rfl (by decide) rejectK (by decide +kernel) gs o hg he


def witness : Circuit :=
  ⟨[⟨.and, [2, 1]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [6, 0]⟩, ⟨.or, [7, 1]⟩, ⟨.and, [8, 3]⟩, ⟨.and, [9, 4]⟩, ⟨.or, [11, 10]⟩, ⟨.and, [12, 5]⟩, ⟨.not, [13]⟩], 14⟩

open PEqualNP.MetaComplexity

theorem upper : HasCircuitSize 6 Fk 9 := by
  refine ⟨witness, ?_, by decide, ?_⟩
  · simp [FanInTwo, witness]
  · decide +kernel

theorem tail_eval (g : Gate) (gs : List Gate) (o : ℕ) (w : List Bool) :
    (Circuit.mk (g::gs) o).eval w =
    (Circuit.mk gs o).eval (w ++ [g.op.eval (g.inputs.map (fun i => w.getD i false))]) := rfl
theorem get_le {l r : List Bool} (h : List.Forall₂ (·≤·) l r) (i : Nat) :
    l.getD i false ≤ r.getD i false := by
  induction h generalizing i with
  | nil => rfl
  | cons h _ ih => cases i <;> first | exact h | exact ih _

theorem eval_mono (gs : List Gate) (o : Nat) (ok : ∀ g ∈ gs, g.op=.and ∨ g.op=.or)
    (l r : List Bool) (w : List.Forall₂ (·≤·) l r) :
    (Circuit.mk gs o).eval l ≤ (Circuit.mk gs o).eval r := by
  induction gs generalizing l r with
  | nil => exact get_le w _
  | cons g gs ih =>
    rw [tail_eval,tail_eval]
    apply ih (fun _ hm => ok _ (by simp [hm]))
    apply List.rel_append w
    apply List.Forall₂.cons _ List.Forall₂.nil
    have portle := get_le w
    rcases ok g (by simp) with h|h
    · simp only [h,GateOp.eval,List.all_map,Function.comp_def,id_eq,Bool.le_iff_imp,
        List.all_eq_true]
      intro hy i hi
      exact (Bool.le_iff_imp.mp (portle i)) (hy i hi)
    · simp only [h,GateOp.eval,List.any_map,Function.comp_def,id_eq,Bool.le_iff_imp,
        List.any_eq_true]
      rintro ⟨i,hi,hy⟩
      exact ⟨i,hi,(Bool.le_iff_imp.mp (portle i)) hy⟩

theorem lower (t : ℕ) (h : HasCircuitSize 6 Fk t) : 9 ≤ t := by
  obtain ⟨⟨gs, o⟩, fits, size, computes⟩ := h
  have lb := boundK gs o (fun g hg => fits g hg) computes
  have cap : binaryCost gs ≤ gs.length := List.length_filter_le _ _
  have strict : binaryCost gs < gs.length := by
    by_contra! hh
    have eq : (gs.filter isBinary).length = gs.length := Nat.le_antisymm cap hh
    have binaries := List.length_filter_eq_length_iff.mp eq
    have positive (g : Gate) (hg : g ∈ gs) : g.op = .and ∨ g.op = .or := by
      have ops := (fits g hg).1
      change g.op = .and ∨ g.op = .or ∨ g.op = .not at ops
      rcases ops with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · have hb := binaries g hg
        simp [isBinary, h] at hb
    let lo : Fin 6 → Bool := fun _ => false
    let hi : Fin 6 → Bool := fun _ => true
    have ordered : List.Forall₂ (· ≤ ·) (List.ofFn lo) (List.ofFn hi) := by
      repeat' constructor
      all_goals decide
    have m := eval_mono gs o positive _ _ ordered
    rw [computes lo, computes hi] at m
    exact (show ¬ Fk lo ≤ Fk hi by decide +kernel) m
  change gs.length ≤ t at size
  omega

end PEqualNP.Outside.V_meta_77124__k9_aux

theorem PEqualNP.Outside.V_meta_77124__k9 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (868614185943039 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (868614185943039 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 9 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_77124__k9_aux.upper, PEqualNP.Outside.V_meta_77124__k9_aux.lower⟩
