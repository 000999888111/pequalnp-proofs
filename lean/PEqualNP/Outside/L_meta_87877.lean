import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_87877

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

abbrev W := BitVec 112
def ops (x y : W) : List W := [x &&& y, x ||| y, x &&& ~~~y, y &&& ~~~x]
def sep (x : W) : BitVec 56 := ((x >>> 56) ^^^ x).setWidth 56
def cuts (ws : List W) : BitVec 56 := ws.foldr (fun w v => sep w ||| v) 0
def goal : W := (-1 : BitVec 56) ++ (0 : BitVec 56)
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

def differs (i : Fin 56) (w : W) : Prop :=
  w.getLsbD (56+i.val) ≠ w.getLsbD i.val

theorem ops_differs (i : Fin 56) (a b : W) (z : W) (hz : z ∈ basicOps a b)
    (hd : differs i z) : differs i a ∨ differs i b := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  by_contra! fail
  obtain ⟨ha,hb⟩ := fail
  apply hd
  unfold differs at ha hb
  simp only [not_not] at ha hb
  have hi : 56+i.val < 112 := by omega
  have hi' : i.val < 112 := by omega
  rcases hz with rfl | rfl | rfl | rfl <;>
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, hi, hi', decide_true,
      Bool.true_and, ha, hb]

theorem cuts_spec (ws : List W) (i : Fin 56) :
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
  change (cuts ws)[j] = (BitVec.allOnes 56)[j]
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

def insertW (v : W) : List W → List W
  | [] => [v]
  | x :: xs => if v ≤ x then v :: x :: xs else x :: insertW v xs

def ordered (ws : List W) := ws.foldr insertW []

theorem insertW_perm (v : W) (ws : List W) : (insertW v ws).Perm (v :: ws) := by
  induction ws with
  | nil => exact .refl _
  | cons x xs ih =>
    simp only [insertW]
    split
    · exact .refl _
    · exact (ih.cons x).trans (.swap _ _ _)

theorem ordered_perm (ws : List W) : (ordered ws).Perm ws := by
  induction ws with
  | nil => exact .refl _
  | cons x xs ih => exact (insertW_perm x (ordered xs)).trans (ih.cons x)

def children (k : ℕ) (ws : List W) : List (List W) := (pairs ws).flatMap fun (a,b,r) =>
  (ops a b).flatMap fun z =>
    (keepChoices a b r).filterMap fun kept =>
      if kept.length ≤ k ∧ cuts (z :: kept) = -1 then some (ordered (z :: kept)) else none

def earlier : List W → List W → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: l, b :: r => if a = b then earlier l r else decide (a.toNat < b.toNat)

def containsKey (q : List W) : BinaryTree (List W) → Bool
  | .nil => false
  | .node a l r => if q = a then true else if earlier q a then containsKey q l else containsKey q r

def everyKey (f : List W → Bool) : BinaryTree (List W) → Bool
  | .nil => true
  | .node a l r => f a && everyKey f l && everyKey f r

theorem every_at {f : List W → Bool} {q : List W} (tr : BinaryTree (List W))
    (ha : everyKey f tr = true) (hm : containsKey q tr = true) : f q = true := by
  induction tr with
  | nil => contradiction
  | node a l r il ir =>
    simp only [everyKey,Bool.and_eq_true] at ha
    simp only [containsKey] at hm
    split at hm
    next e => simpa [e] using ha.1.1
    next e =>
      split at hm
      · exact il ha.1.2 hm
      · exact ir ha.2 hm

def Closed (k : Nat) (tr : BinaryTree (List W)) : Prop :=
  ∀ (g : W), g = goal ∨ g = ~~~goal → ∀ ws : List W,
    ws.Nodup → ws.length ≤ 9 → containsKey ws tr = true → ¬ live basicOps g k ws.toFinset

def doneTest (s : List W) : Bool := s == [goal] || s == [~~~goal]

theorem closed_nil (tr : BinaryTree (List W)) (hc : everyKey (fun q => !doneTest q) tr = true) :
    Closed 0 tr := by
  intro g hg ws hn hl hm h
  have hy := every_at tr hc hm
  have eq := singleton_list hn h
  rcases hg with rfl | rfl <;> simp [eq,doneTest] at hy

def rowOK (k : Nat) (tr : BinaryTree (List W)) (ws : List W) :=
  !doneTest ws && (children k ws).all (fun child => containsKey child tr)

theorem perm_set {u v : List W} (p : u.Perm v) : u.toFinset = v.toFinset := by
  ext a
  simpa only [List.mem_toFinset] using (p.mem_iff : a ∈ u ↔ a ∈ v)

theorem closed_next (k : Nat) (hk : k < 9) (tr next : BinaryTree (List W))
    (hnext : Closed k next) (hc : everyKey (rowOK k next) tr = true) :
    Closed (k+1) tr := by
  intro g hg ws hn hl hm h
  have hy := every_at tr hc hm
  simp only [rowOK,Bool.and_eq_true,List.all_eq_true] at hy
  rcases first_live h with done | ⟨a, ha, b, hb, hab, z, hz, hout, needed, hs, tail⟩
  · have eq := singleton_list hn done
    rcases hg with rfl | rfl <;> simp [eq,doneTest] at hy
  · obtain ⟨r, hm, hp⟩ := pick_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab
    have go {a b : W} (hp : ws.Perm (a :: b :: r)) (hmem : (a,b,r) ∈ pairs ws)
        (hset : ws.toFinset = insert a (insert b needed)) (hop : z ∈ basicOps a b) : False := by
      obtain ⟨kept, hkeep, hnk, hfin⟩ := recover_kept hp hn hset
      have hznew : z ∉ kept := by
        intro hu
        apply hout
        rw [hset]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hfin ▸ (List.mem_toFinset.mpr hu)))
      have hnd : (z :: kept).Nodup := List.nodup_cons.mpr ⟨hznew, hnk⟩
      have hraw : live basicOps g k (z :: kept).toFinset := by simpa [hfin] using tail
      have hc := live_card hraw
      rw [List.toFinset_card_of_nodup hnd, List.length_cons] at hc
      have hp' := ordered_perm (z :: kept)
      have mem : ordered (z :: kept) ∈ children k ws := by
        apply List.mem_flatMap.mpr
        refine ⟨(a,b,r),hmem,List.mem_flatMap.mpr ⟨z,List.mem_toFinset.mp hop,?_⟩⟩
        exact List.mem_filterMap.mpr ⟨kept,hkeep,by simp [show kept.length ≤ k by omega,cuts_full hg hraw]⟩
      have sz : (ordered (z :: kept)).length ≤ 9 := by rw [hp'.length_eq]; simp only [List.length_cons]; omega
      apply hnext g hg _ (hp'.nodup_iff.mpr hnd) sz (hy.2 _ mem)
      rwa [perm_set hp']
    rcases hm with direct | swap
    · exact go hp direct hs hz
    · exact go (hp.trans (.swap _ _ _)) swap (by rw [hs, Finset.insert_comm]) (ops_swap a b ▸ hz)

def startOK (n : Nat) (tr : BinaryTree (List W)) (ws : List W) : Bool :=
  !(decide (ws.length ≤ n+1) && (cuts ws == -1)) || containsKey (ordered ws) tr

theorem no_build (n : Nat) (tr : BinaryTree (List W)) (ins : List W) (nd : ins.Nodup)
    (small : ins.length ≤ 9) (hc : Closed n tr) (hi : ins.sublists.all (startOK n tr) = true)
    (g : W) (hg : g = goal ∨ g = ~~~goal) : ¬ build basicOps g n ins.toFinset := by
  intro hb
  classical
  obtain ⟨s,hs,hl⟩ := compress hb
  let ws := ins.filter (· ∈ s)
  have eq : ws.toFinset = s := by
    ext w
    simp only [ws,List.mem_toFinset,List.mem_filter,decide_eq_true_eq,and_iff_right_iff_imp]
    exact fun hw => List.mem_toFinset.mp (hs hw)
  have hnd := nd.filter (fun u => decide (u ∈ s))
  have hl' : live basicOps g n ws.toFinset := eq.symm ▸ hl
  have size := live_card hl'
  rw [List.toFinset_card_of_nodup (show ws.Nodup from hnd)] at size
  have sub : ws.Sublist ins := List.filter_sublist ..
  have key := List.all_eq_true.mp hi ws (List.mem_sublists.mpr sub)
  have perm := ordered_perm ws
  apply hc g hg (ordered ws) (perm.nodup_iff.mpr hnd) (by rw [perm.length_eq]; exact sub.length_le.trans small) ?_
  · rwa [perm_set perm]
  · simpa [startOK,size,cuts_full hg hl'] using key

open PEqualNP.CircuitLowerBounds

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
  · change reachable av (BitVec.allOnes 112 &&& y)
    rw [BitVec.allOnes_and]; exact .inl hy
  rcases hy with rfl|rfl|⟨b,hb,eb⟩
  · rw [show x &&& (0 : W) = 0 from BitVec.and_zero]; exact .inl const
  · change reachable av (x &&& BitVec.allOnes 112)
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

private def bit (k : Fin 112) (z : W) : Bool := z[k.val]
private def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private theorem read_bit (w : List W) (i : ℕ) (k : Fin 112) :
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

theorem evalAnd (xs : List Bool) : GateOp.and.eval xs = xs.all id := rfl
theorem evalOr (xs : List Bool) : GateOp.or.eval xs = xs.any id := rfl
theorem evalNot (xs : List Bool) : GateOp.not.eval xs = !(xs.headD false) := rfl

set_option maxRecDepth 5000 in
theorem action_spec (w : List W) (g : Gate) (hg : legal g) (k : Fin 112) :
    step (w.map (bit k)) g = (w ++ [action w g]).map (bit k) := by
  obtain ⟨op,args⟩ := g
  obtain ⟨hop,cap⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change args.length ≤ 2 at cap
  rcases args with _|⟨i,_|⟨j,_|⟨u,tail⟩⟩⟩ <;> try simp at cap
  all_goals have bit0 : (0 : W)[k.val] = false := by change (0#112)[k.val] = false; simp
  all_goals rcases hop with rfl|rfl|rfl <;>
    simp only [step, List.map_cons,List.map_nil,read_bit,List.map_append] <;>
    simp only [action, evalAnd, evalOr, evalNot, List.foldr_cons,List.foldr_nil,List.head?_cons,List.head?_nil,
      List.headD_cons,List.headD_nil,Option.map_some,Option.map_none,Option.getD_some,Option.getD_none,
      List.all_cons,List.all_nil,List.any_cons,List.any_nil,List.map_cons,List.map_nil,id_eq,
      Bool.and_true,Bool.or_false, bit,BitVec.getElem_and,BitVec.getElem_or,BitVec.getElem_not,
      BitVec.getElem_zero,bit0,Bool.not_false] <;> rfl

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
  rcases args with _|⟨i,_|⟨j,_|⟨u,tail⟩⟩⟩ <;> try simp at cap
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
    · exact ⟨t, .inr (by rw [eq, BitVec.not_not]), ht⟩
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
theorem bound_from_search (T n : ℕ) (ins : List W) (nd : ins.Nodup)
    (row : ∀ j : Fin 112, Nat.testBit T (∑ i : Fin 6, if (ins.getD i.val 0)[j.val] then 2^(i : ℕ) else 0) = goal[j.val])
    (width : ins.length = 6) (rejection : ∀ z, z = goal ∨ z = ~~~goal → ¬ build basicOps z n ins.toFinset)
    (gs : List Gate) (o : ℕ) (hg : ∀ g ∈ gs, legal g)
    (he : ∀ x : Fin 6 → Bool, Circuit.eval ⟨gs,o⟩ (List.ofFn x) =
      Nat.testBit T (∑ i : Fin 6, if x i then 2^(i : ℕ) else 0)) : n < binaryCost gs := by
  by_contra! low
  have init : ∀ u ∈ ins, holds ins.toFinset u := fun u hu =>
    .inr (.inr ⟨u,List.mem_toFinset.mpr hu,.inl rfl⟩)
  have evaluate (k : Fin 112) :
      (gs.foldl step (ins.map (bit k))).getD o false = bit k goal := by
    let x (i : Fin 6) : Bool := bit k (ins.getD i.val 0)
    have same : List.ofFn x = ins.map (bit k) := by
      apply List.ext_getElem
      · simp [width]
      · intro i hi hj
        have hlt : i < ins.length := by simpa using hj
        simp only [List.getElem_ofFn, List.getElem_map, x, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    change Circuit.eval ⟨gs,o⟩ (ins.map (bit k)) = bit k goal
    rw [← same, he]
    exact row k
  obtain ⟨t,ht,run⟩ := compile gs o hg ins ins.toFinset init evaluate
  have lift {a b : ℕ} (h : a ≤ b) (hr : build basicOps t a ins.toFinset) : build basicOps t b ins.toFinset := by
    induction h with
    | refl => exact hr
    | step _ ih => exact Or.inl ih
  exact rejection t ht (lift low run)

theorem replace (T m : ℕ) (ins : List W) (nd : ins.Nodup)
    (row : ∀ j : Fin 112, Nat.testBit T (∑ i : Fin 6, if (ins.getD i.val 0)[j.val] then 2^(i : ℕ) else 0) = goal[j.val])
    (width : ins.length = 6) (rejection : ∀ z, z = goal ∨ z = ~~~goal → ¬ build basicOps z (m-2) ins.toFinset)
    (upper : ∃ (gs : List Gate) (o : ℕ), (∀ g ∈ gs, (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2)
      ∧ gs.length = m ∧ ∀ x : Fin 6 → Bool, Circuit.eval ⟨gs,o⟩ (List.ofFn x) =
        Nat.testBit T (∑ i : Fin 6, if x i then 2^(i : ℕ) else 0))
    (gs : List Gate) (o : ℕ) (hg : ∀ g ∈ gs, legal g)
    (he : ∀ x : Fin 6 → Bool, Circuit.eval ⟨gs,o⟩ (List.ofFn x) =
      Nat.testBit T (∑ i : Fin 6, if x i then 2^(i : ℕ) else 0)) :
    ∃ (ds : List Gate) (p : ℕ), (∀ g ∈ ds, (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2)
      ∧ ds.length ≤ gs.length ∧ ∀ x : Fin 6 → Bool, Circuit.eval ⟨ds,p⟩ (List.ofFn x) =
        Nat.testBit T (∑ i : Fin 6, if x i then 2^(i : ℕ) else 0) := by
  by_cases present : ∃ g ∈ gs, g.op = .not
  · obtain ⟨g,hm,hn⟩ := present
    have cut : binaryCost gs < gs.length := (List.length_filter_lt_length_iff_exists (p := isBinary)).mpr ⟨g,hm,by simp [isBinary, hn]⟩
    have b := bound_from_search T (m-2) ins nd row width rejection gs o hg he
    obtain ⟨ds,p,ok,size,ev⟩ := upper
    exact ⟨ds,p,ok,by omega,ev⟩
  · refine ⟨gs,o,?_,le_rfl,he⟩
    intro g hm
    obtain ⟨hop,cap⟩ := hg g hm
    exact ⟨hop.elim Or.inl (fun h => h.elim Or.inr (fun eq => (present ⟨g,hm,eq⟩).elim)),cap⟩

def v0 : W := 0x3cf9ff1cfe3fc708d1ad18ac36c6
def v1 : W := 0xd31e31ff31c7ff920c30d63185b5
def v2 : W := 0xe3e7c1e3c1f8ff61a3c1a1c1686b
def v3 : W := 0xfc07fe03fe00f8f4077a03fa00d8
def v4 : W := 0xfff80003ffff00ff78000356db00
def v5 : W := 0xfffffffc000000fffed76c000000
def v6 : W := 0x2f19cffccfc707660b4ad5cb856d
def v7 : W := 0xffffffffffff00ff7e524756db00
def v8 : W := 0x3f801fc01ff0709f085b8057e27
def v9 : W := 0xdf1e3eff3fc73869726cb96d5ead
def v10 : W := 0x7fffc0000000086d76c000000
def v11 : W := 0x30f9f01cf03f00f3aff177f0edde
def v12 : W := 0x3fffe0001fff80b7f7a00acdbd8
def v13 : W := 0x3ffffff00012892bdb7f7
def v14 : W := 0xefe7cee3cff8389add9dce9db373
def v15 : W := 0x3ffffff00012891ed7eef
def v16 : W := 0x3ffc7ff00012893fb85fd
def v17 : W := 0x7c1e00000ff0083c1a081206b
def v18 : W := 0x1c1ffffc3e07009eded76e169300
def v19 : W := 0x1ff1c0000c70081ad18a824c6
def v20 : W := 0xc307ffff01c000f7aed76f52c900
def v21 : W := 0x2ce631fcce38ff6d7430d5675eb5
def v22 : W := 0x1fe03fe03ff80795a4bba23b68b3
def v23 : W := 0x1c1fc1e03e07ff9edbc1a297b36b
def v24 : W := 0x7fffc0000ff0083edb8a924ef
def v25 : W := 0xc301ff1f01c0c7f7a9ad1bfaedc6
def v26 : W := 0xc0fe011f003f3ffcd6d71b56361e
def v27 : W := 0x3e000e001f8000ad885cc05b323
def v28 : W := 0x7ffffffff000086d76f56db00
def v29 : W := 0x7fffc0000ff0085bddca924f7
def v30 : W := 0x3f80003ffff000b78000356db00
def v31 : W := 0x3f801fffe00f80bf9ad6ffa00d8
def v32 : W := 0x1018301c300700920c3056308594
def v33 : W := 0xffe7fe03fff8f8f5277a03fa48d8
def v34 : W := 0xffffffffffff00fffed76f56db00
def v35 : W := 0xfc07fffc000000f486d76c000000
def v36 : W := 0x3f801fc01fff80bf9ad6cacdbd8
def v37 : W := 0x3f801fc01ff070ad885dc05b727
def v38 : W := 0x3fffffc0000000bfed76c000000
def v39 : W := 0xfffffe03ffff00ff7e520356db00
def v40 : W := 0xfffffffffe0000fffed76f520000
def v41 : W := 0xfffffffc01ff00fffed76c04db00
def v42 : W := 0x1c183e1c3e07ff9e5d16ce97b36b
def v43 : W := 0x1c18301c3e07009e5c3056369794
def v44 : W := 0x1c07fe003e00f894077a02ba00d8
def v45 : W := 0x1018311c3007c700002010200484
def v46 : W := 0xe3e7c1e3c1f8ff00818180812063
def v47 : W := 0xfc07fe03fe00f890053802b800d0
def v48 : W := 0x1c183e1c3e07009a5c3c5e3c9794
def v49 : W := 0x1c183e1fc1f8ff9e5d16cdc1686b
def v50 : W := 0xfff83e1fffff00ff7c164f56db00
def v51 : W := 0xe3e00003ffff006120000356db00
def v52 : W := 0x1c1ffffc0000009eded76c000000
def v53 : W := 0x2ce7fffc0000006df6d76c000000
def v54 : W := 0x20e1c100c038c700818100802042
def v55 : W := 0xd31e31ff31c7ff000020902104a5
def v56 : W := 0xfc07fe03fe00f860036801e800c8
def v57 : W := 0x1c1fffffffff009eded76f56db00
def v58 : W := 0xffffffffc1f800fffed76d404800
def v59 : W := 0xfffffffc3e0700fffed76e169300
def v60 : W := 0xc31e01ff01c7ff020800d4018525
def v61 : W := 0xdf1e3fff3fc7ff960c3ad63b85b5
def v62 : W := 0x2ce1ce00ce38006df2c729465a00
def v63 : W := 0xe3e601e3c1f8ff61200081414821
def v64 : W := 0x2ce00003ffff006d70000356db00
def v65 : W := 0x2ce1ce0331c7ff6df2e7ba3185b5
def v66 : W := 0x2c07fe00ce00f864077a01ea00d8
def v67 : W := 0x2c01ce03fe00f864036a03fa00d8
def v68 : W := 0x2ce1ce00ce380069f3cd29cc7a4a
def v69 : W := 0xfffe31ffffff00ff7c104756db00
def v70 : W := 0x2ce1ce00ce38ff6df2e7b9675eb5
def v71 : W := 0xff1ffffffe00f8f60f7a47fa00d8
def v72 : W := 0xffffffff31c700fffed76e108100
def v73 : W := 0xd31ffffc000000928ed76c000000
def v74 : W := 0xfffffffcce3800fffed76d465a00
def v75 : W := 0xc3e601e301f8ff01a081a0016823
def v76 : W := 0xff1ffe03ffc7f8f60f7a03fa81d8
def v77 : W := 0xff1ffffc000000f60e5244000000
def v78 : W := 0xec07ce03ce00f864034a01ca0048
def v79 : W := 0xefe7cfe3cff8ff65a3cba1cb686b
def v80 : W := 0x3c07fe00fe00f800077a00a800d8
def v81 : W := 0x3c01fe03fe00f800012803fa00d8
def v82 : W := 0xc30600e0fe3fc7f72f7a74ac36c6
def v83 : W := 0xfc1ffe1ffe07f8f60f7a57fa85dc
def v84 : W := 0x3cf80000fe3fc708512810ac36c6
def v85 : W := 0xfffe00e3ffff00ff7e526756db00
def v86 : W := 0xe3e7fffc00000061a6d76c000000
def v87 : W := 0xe3e601e3c1f8ff61210081c1686b
def v88 : W := 0xcf060fe30fc0ff08500c880d1221
def v89 : W := 0xc30601e301c0ff00000080010021
def v90 : W := 0xf3fe31fff1fffff32c30d771cdb5
def v91 : W := 0x3cf9ff1cfe3fc708512810ac16c4
def v92 : W := 0x3cf9ff1cfe3fc70081a910a824c6
def v93 : W := 0x3cf9fe1cfe3f00f7affb77faedde
def v94 : W := 0x3f19fffcffc707f60f7ad7fb85fd
def v95 : W := 0xc3fe01fffe00f8ffffff6ffa00d8
def v96 : W := 0xc3e601e301f8ff01200080014821
def v97 : W := 0xc307ffffffff00f7aed76f56db00
def v98 : W := 0xc3fffe0301fff8ff7f7a03fedbd8
def v99 : W := 0xe3e00003c1f8ff61210081c1686b
def v100 : W := 0xd31e31ff31c700920c1046108100
def v101 : W := 0xd319ce0331c7ff928ae7ba3185b5
def v102 : W := 0xd00630033000f890043002300090
def v103 : W := 0xff1fffffffc7fff60f7ad7fb85fd
def v104 : W := 0xd31fffffffff00928ed76f56db00
def v105 : W := 0xe3e601e3c1f8ff00000080010021
def v106 : W := 0xe3e600e3c1f8ff612340a1c1686b
def v107 : W := 0xe3e03e1fc1f8ff612516cdc1686b
def v108 : W := 0xffffffffffff00ff7e564f56db00
def v109 : W := 0xfc07ffffffff00f486d76f56db00
def v110 : W := 0xe3e7c1e3c1f8ff61234081c14869
def v111 : W := 0xe3e7c003c1f8f861234001c04848
def v112 : W := 0xffe7ffe3fff8fff5a7fba3fb68fb
def v113 : W := 0xe3e601e3c1f8ff612240a1414829
def v114 : W := 0xfc0001fffe00f8f481ad6ffa00d8
def v115 : W := 0xffffffffffff00ff7c104756db00
def v116 : W := 0xfffffeffffff00ff7e566f56db00
def v117 : W := 0xffffffffffff00ff7e526756db00
def v118 : W := 0xfce7fe03fe38f8f4077a03fa00d8
def v119 : W := 0xfc07fffffe00f8f487ff6ffa00d8
def v120 : W := 0xfc07fffffe0000f486d76f520000
def v121 : W := 0xfffffe03fffff8ff7f7a03fedbd8
def v122 : W := 0xfce7fe03fe38f8f5277a03fa48d8
def v123 : W := 0xffe7fe03fe00f8f5277a03fa00d8
def v124 : W := 0xff1fffffffc700f60e5247528100
def v125 : W := 0xfffffffcfe3f00fffed76c041200
def v126 : W := 0xff07fe03ffc0f8f72f7a03fac9d8
def v127 : W := 0x3ff9fffc0000000bf8856c000000
def v128 : W := 0xfffffe03fffff8f72f7a03fac9d8
def v129 : W := 0xffe7fe03fff8f8f72f7a03fac9d8
def v130 : W := 0xd31fffff31c7ff928ef7fe3185b5
def v131 : W := 0xd31fffff31c700928ed76e108100
def v132 : W := 0xfffe31ffffffffff7c30d777dfb5
def v133 : W := 0x3cfffffc00000008d6d76c000000
def v134 : W := 0x3cfe00e0fe3fc708577a74ac36c6
def v135 : W := 0xf3fe31fff1ffff920c30d63185b5
def v136 : W := 0x3ff80000ffff000b78000004db00
def v137 : W := 0xc307fffc000000f7aed76c000000
def v138 : W := 0xffffffff000038fffed76f520018
def v139 : W := 0xfffe0003ffff38ff7e520356db18
def v140 : W := 0xffffffff01c000fffed76f52c900
def v141 : W := 0xff07fee3fe00f8f72f7a67fa00d8
def v142 : W := 0xc30600e301c0c7f72f7a77faedc6
def v143 : W := 0xfffffffc00000069f2c528000000
def v144 : W := 0xfff80003ffff0069700001445a00
def v145 : W := 0xfff80003ffff009a580002149300
def v146 : W := 0xec07ce03ce0038f4075a03da0058
def v147 : W := 0xec07ce03ce003890051802980050
def v148 : W := 0xfffffffc0000009adc954c000000
def v149 : W := 0xfc1fff1ffe07fff4077a13fa04dc
def v150 : W := 0x3cf80003ffff000850000356db00
def v151 : W := 0xfe3fc700012810ac36c6
def v152 : W := 0xc30600e3000038f72e5267520018
def v153 : W := 0xc30600e0000000f72e5264000000
def v154 : W := 0xff00012890a924ef
def v155 : W := 0xff000020902104b5
def v156 : W := 0xf800012800a800d8
def v157 : W := 0x3f801fc01ff000bf8856c04db00
def v158 : W := 0xc700012810a824c6
def v159 : W := 0xc30600e301c000f72e526752c900
def v160 : W := 0xff00012890a904fd
def v161 : W := 0xff0001008081206b
def v162 : W := 0x1c183e1c3e07009e5c164e169300
def v163 : W := 0xff00012890a924f7
def v164 : W := 0x3cf9ff1fffffff08d1ad9abdb7f7
def v165 : W := 0x3cf9ff1fffffff08d1ad99ed7eef
def v166 : W := 0x331c7ff000020923185b5
def v167 : W := 0xd31e31ffffffff920d38d6bdb7f7
def v168 : W := 0x2ce1ce000000006df2c728000000
def v169 : W := 0xfe3fff00012890ad36f7
def v170 : W := 0xfe3fff00012890ad36ef
def v171 : W := 0xffffc700012890adb7e7
def v172 : W := 0xffffc700012890ad7ee7
def v173 : W := 0xd31e31ffffc7ff920d38d7fb85fd
def v174 : W := 0x3c1f8ff00010081c1686b
def v175 : W := 0x1c183e1c0000009e5c164c000000
def v176 : W := 0x331c7ff00012892b9a5f7
def v177 : W := 0x331c7ff00012892b985fd
def v178 : W := 0xe3e7c1e3ffffff61a3e9b1ed7eef
def v179 : W := 0x3c1f8ff00012891e96cef
def v180 : W := 0x3fe00f800012803fa00d8
def v181 : W := 0xfc07fe03ffc7fff4077a93fb85fd
def v182 : W := 0xc3fe01fc000000fffed76c000000
def v183 : W := 0xd3fe31fc0000009bfc956c000000
def v184 : W := 0x3fe00ff00012893fb04fd
def v185 : W := 0x3ffc7ff00012892b985f5
def v186 : W := 0x3ffff000000000356db00
def v187 : W := 0x3ffffff00012890ad36e7
def v188 : W := 0xffffffffffffff69f3edb9ed7eef
def v189 : W := 0xffffffffffffff9addbddebdb7f7
def v190 : W := 0x3ffffff00012893fbedff
def v191 : W := 0x3ffffff00012893ffb7ff
def v192 : W := 0x3ffffff00012893ff7eff
def v193 : W := 0x3ffffff00012893fdffff
def v194 : W := 0x3ffffff00012893ffdffd
def v195 : W := 0x3f801fc0000000bf8856c000000
def v196 : W := 0x1ce000000000082c728000000
def v197 : W := 0xd318000331c7ff920820923185b5
def v198 : W := 0x1fc0000000080856c000000
def v199 : W := 0x1e0000007008081a0012023
def v200 : W := 0x11c00000700808518002406
def v201 : W := 0x3ffffff00012893fffff7
def v202 : W := 0xfc000003fe00f8f4012803fa00d8
def v203 : W := 0x1c1000000c700818100802042
def v204 : W := 0x1c0000000000083c12080204a
def v205 : W := 0x3e1c0000000004164c000000
def v206 : W := 0x1ce0000000000818d08882042
def v207 : W := 0xc300000301c000f728000352c900
def v208 : W := 0x1ff1c00000000808508000000
def v209 : W := 0x3cfffffcfe3fc708d7ff7cac36c6
def v210 : W := 0x3cf9ff1cfe3f0008d08508041200
def v211 : W := 0x3cf80000fe3f0008500000041200
def v212 : W := 0x3cfffffcfe3fff08d5bddcad36f7
def v213 : W := 0x3cfffffcfe3fff08d3edb8ad36ef
def v214 : W := 0xc306000301c038f72e520352c918
def v215 : W := 0x1ff1cfe3fc70081ad18ac36c6
def v216 : W := 0x1ff1c0000ff0081ad98a924f7
def v217 : W := 0x1ff1c0000ff0081ad98a924ef
def v218 : W := 0x1fffc0000000080856c000000
def v219 : W := 0x631fc0000ff000430d42104b5
def v220 : W := 0xd31fffff31c7ff928dbddeb9a5f7
def v221 : W := 0x2ce00000ce38006d700001465a00
def v222 : W := 0x600e000000000065264000000
def v223 : W := 0x1fffc0000c70081addca924e7
def v224 : W := 0x1fffc0000c70081adb8a924e7
def v225 : W := 0x631fc00000000041044000000
def v226 : W := 0x1c1800003e07009e580002169300
def v227 : W := 0x7c1e00000000082c120000000
def v228 : W := 0xe3e7ffffc1f8ff61a7d7edc1686b
def v229 : W := 0x7fe000000f800077a00a800d8
def v230 : W := 0x3f8000001ff000b78000004db00
def v231 : W := 0xe3e7ffffc1f8ff61a3edb9e96cef
def v232 : W := 0xe3e7c1e3c1f80061a2c121404800
def v233 : W := 0xe3e00003c1f80061200001404800
def v234 : W := 0x7f1fc0000ff0087f1f4a124ff
def v235 : W := 0x7c1e3c1f8ff0083c1a1c1686b
def v236 : W := 0x7c1e00000ff0083e9b0a924ef
def v237 : W := 0x7fe0000000000065200000000
def v238 : W := 0xe3f80003c1ff006b78000144db00
def v239 : W := 0xd3f8000331ff009b78000214db00
def v240 : W := 0xc3f8000301ff00ff78000356db00
def v241 : W := 0x3ffffff00012893ffffef
def v242 : W := 0x1c183e1c3e070008502c182c1684
def v243 : W := 0xc30600e301c038612240a1414829
def v244 : W := 0xf8011c003f0708d08518043606
def v245 : W := 0xc0060003000038f4065203520018
def v246 : W := 0x7fffc0000000084954c000000
def v247 : W := 0x7fffc00000000065244000000
def v248 : W := 0x7ffe00000ff0087fba0a920fb
def v249 : W := 0x7ff1c0000ff0087ff18a824de
def v250 : W := 0x7fffc0000000082c528000000
def v251 : W := 0x20e1c000c0380061a3c121c0684a
def v252 : W := 0x3e001e001f80701a081a0016823
def v253 : W := 0x1c003e003e000094043a023a0090
def v254 : W := 0x31801fc01c707020800d4018525
def v255 : W := 0x2c01ce00ce000064034a01ca0048
def v256 : W := 0x1c180003ffff009e58000356db00
def v257 : W := 0xfff9ff1fffffc7fff9ad1bfeffc6
def v258 : W := 0x2ce1ce00ce380008d18d088c3242
def v259 : W := 0xc30600e301c038920c10c6118131
def v260 : W := 0x3c01fe00fe00c000012800a800c0
def v261 : W := 0xfcffff1ffe3ffffcd7ff1bfe36de
def v262 : W := 0xc3000003ffff00f728000356db00
def v263 : W := 0xf3fff1fff1fffff3aff1f7f1edff
def v264 : W := 0xd3180003ffff009208000356db00
def v265 : W := 0xd318000331c70092080002108100
def v266 : W := 0xfc01ce03fe00f8f4036a03fa00d8
def v267 : W := 0xffffc1e3fffffffffbc1a3d7fb6b
def v268 : W := 0xfc000003fe0000f4000003520000
def v269 : W := 0xfc000003ffff00f400000356db00
def v270 : W := 0xfc01fe03fe00f8f4012803fa00d8
def v271 : W := 0xfff9ce03ffff00fffac72b56db00
def v272 : W := 0xfff801ffffff00fff8856f56db00
def v273 : W := 0xfff9ff1fffff00fff8850b56db00
def v274 : W := 0xfc07fee3fe00f8f4077a67fa00d8
def v275 : W := 0xffffc1e3ffff00fffac12356db00
def v276 : W := 0xfc07fffffe00f8f4077a47fa00d8
def v277 : W := 0xe3e7ffffc1f8ff61a3c5a9c1686b
def v278 : W := 0xe3e7cfe3c1f8ff61a3c7a9c1686b
def v279 : W := 0x7fffc00000065a6d76c000000
def v280 : W := 0xe007c003c000f860034001c00048
def v281 : W := 0x7fffc0000ff0086f7fc2104b5
def v282 : W := 0x7fffc0000c70087ff7ca824c6
def v283 : W := 0x7fffc0000380086d76c000018
def v284 : W := 0x7fffc000000968ed76c000000
def v285 : W := 0x7fffc0000ff0081ad98a924e7
def v286 : W := 0x7fffc0000f80087ff6ca800d8
def v287 : W := 0x7fffc0000ff0087fffca924ef
def v288 : W := 0x7fffc0000ff0087fdfca924ff
def v289 : W := 0x7fffc0000ff0087fbf4a924ff
def v290 : W := 0x7fffc0000ff0087d7ec81206b
def v291 : W := 0x7fffc0000ff0087ffdca924ff
def v292 : W := 0x7fffc0000ff0087ffb8a924ff
def v293 : W := 0xfff80000000000ff780000000000
def v294 : W := 0x7fffc0000ff0087fffca924f7
def v295 : W := 0xe7fffc00000009f6d76c000000
def v296 : W := 0xe0000000380009700000045a00
def v297 : W := 0x1ffffc0000000aded76c000000
def v298 : W := 0xe00003ffff000970000356db00
def v299 : W := 0xf80003ffff000850000356db00
def v300 : W := 0xf80000003f0008500000041200
def v301 : W := 0x3ff9fffcffffc709f1adb8ad7ee7
def v302 : W := 0x3ff9fffcffffc70ad9addcadb7e7
def v303 : W := 0xf9ff1c003fc708d1ad18ac36c6
def v304 : W := 0xf8011cfe3fc708d1ad18ac36c6
def v305 : W := 0xfffffffffe00f8ffffff6ffa00d8
def v306 : W := 0xf8011c01ff0708d0859805b727
def v307 : W := 0xf8011c01ff0708d08598057e27
def v308 : W := 0xf801fc003f0708d085dc053627
def v309 : W := 0xf801fc003f0708d085b8053627
def v310 : W := 0x307fffc00000003aed76c000000
def v311 : W := 0xfffffc00000008d6d76c000000
def v312 : W := 0x31ffffc000000028ed76c000000
def v313 : W := 0x3c01fe00fe0000f4077a03fa00d8
def v314 : W := 0xd3fe31ff31ffff9adcb5de35b7b7
def v315 : W := 0x3e00003ffff000120000356db00
def v316 : W := 0x3e0000001f80001200000004800
def v317 : W := 0x1c183e1c3e0700960c3a563a8594
def v318 : W := 0xe3ffc1ffc1ffff69f3c5b9c57e6f
def v319 : W := 0x3f801fc01ff0703a881f401ed27
def v320 : W := 0xfc07fe000000f8f4077a00a800d8
def v321 : W := 0x3f800000000000b780000000000
def v322 : W := 0x3e7fffc00000001a6d76c000000
def v323 : W := 0x3e001e001f80709f085a8057a23
def v324 : W := 0xc007fe030000f8f4077a03fa00d8
def v325 : W := 0xfc07fe00000000f4065200000000
def v326 : W := 0x3f80000ffff000b78000004db00
def v327 : W := 0xc0060003fe00f8f4077a03fa00d8
def v328 : W := 0x3f801fc01ff0708d08598053627
def v329 : W := 0x3f801fc01ff070bf885b805ff27
def v330 : W := 0x3f801fc01ff070b7800d405df25
def v331 : W := 0x3f801fc01ff070bf885ec05fb23
def v332 : W := 0x3f801fc01ff070bf885dc05ff27
def v333 : W := 0x3f801fc01ff070bf885fc057e27
def v334 : W := 0x3f801fc01ff070bf885fc05ff27
def v335 : W := 0x3f801fc01ff070bf885fc05df25
def v336 : W := 0x3f9fffc0000000bf8856c000000
def v337 : W := 0x3fffffc01ff000bfed76c04db00
def v338 : W := 0xc07fffc0000000cd6d76c000000
def v339 : W := 0xc07fe000e00f804077a00aa00d8
def v340 : W := 0xc000e000e000008500c080c1200
def v341 : W := 0x2ce1ce00ce380065a3cb21ca684a
def v342 : W := 0x1018301c3007009a5c3056349794
def v343 : W := 0xdf1e3fff3fc7ff9a5c3cde3d97b5
def v344 : W := 0xdf1e31ff3fc7ff9e5c30d63797b5
def v345 : W := 0x1018301c3007009a5c345e349794
def v346 : W := 0xffffffffffffff08d1ad98ad36e7
def v347 : W := 0x3f801fc01ff070bf885fc05b727
def v348 : W := 0x1c18301c3e07009a5c3056349794
def v349 : W := 0x1c07fe003e00f800077a00a800d8
def v350 : W := 0x131831fc31c707920c30d63185b5
def v351 : W := 0x101ffffc0000000086d76c000000
def v352 : W := 0x1019ff1c3007c70081ad18a824c6
def v353 : W := 0x10f8311c303fc708d0a518243686
def v354 : W := 0x101ffffc000000928ed76c000000
def v355 : W := 0xe3e001e3c1f80761a081a1416823
def v356 : W := 0x131831fc31c7c7020820d42185a5
def v357 : W := 0x1c07fffc0000009486d76c000000
def v358 : W := 0x1c07fe03fe00f894077a03fa00d8
def v359 : W := 0xfff8301fffff00ff7c305776df94
def v360 : W := 0x3cf9ff1cfe3fc79addbd5ebcb7d6
def v361 : W := 0x1c183e1c3e07009e5c3a563e9794
def v362 : W := 0x1c183e1c3e07009e5c365e369794
def v363 : W := 0x1c183e1c3e07009e5c3c5e3e9794
def v364 : W := 0xffffffffc1f8ffffffd7edc1686b
def v365 : W := 0xe3e7c1e000000061a2c120000000
def v366 : W := 0x1c183e1c3e07009e5c3e5e3e9794
def v367 : W := 0x1c19ff1c3e07c708d1ad18ac36c6
def v368 : W := 0x1c1ffffc00000008d6d76c000000
def v369 : W := 0x20e00003ffff006120000356db00
def v370 : W := 0x1ff80003ffff009f78000356db00
def v371 : W := 0x1ff800003fff009f78000216db00
def v372 : W := 0x20e00000c0380061200001404800
def v373 : W := 0x20e00000c0380000000000000000
def v374 : W := 0x1ffffffc0000009ffed76c000000
def v375 : W := 0x20e00003ffff000000000356db00
def v376 : W := 0x20e1c000c0380069f3c529c47a4a
def v377 : W := 0xefe7cfe3cff8ff69f3cda9cd7a6b
def v378 : W := 0x1c183e1c3e07009e5c3e5e3c9794
def v379 : W := 0xd31e31fc01c707920c10d4018525
def v380 : W := 0x20e7fffc0000000086d76c000000
def v381 : W := 0x23e1c1e0c1f80761a3c1a1c1686b
def v382 : W := 0x20e7fffc00000061a6d76c000000
def v383 : W := 0xd31801ff31c707920800d6118525
def v384 : W := 0x2c01ce03ce003864034a03da0058
def v385 : W := 0x2c01ce00ce00f864036a01ea00d8
def v386 : W := 0x2c01ce03fe00f800012803fa00d8
def v387 : W := 0x2c01ce03ce00f864034a01ca0048
def v388 : W := 0xd31e31fc000000920c1044000000
def v389 : W := 0xffffffff31c7fffffef7fe3185b5
def v390 : W := 0x2c07fe03fe00f864077a03fa00d8
def v391 : W := 0x2c07ce00ce003864075a01ca0058
def v392 : W := 0x2c07fe00ce00f800077a00a800d8
def v393 : W := 0x2c07ce00ce00f864034a01ca0048
def v394 : W := 0x2ce00000ce380008500000041200
def v395 : W := 0x2ce000000000006d700000000000
def v396 : W := 0x2c07fffc0000006486d76c000000
def v397 : W := 0xd31e31fc0000ff920c30d42104b5
def v398 : W := 0x2ce00003ffff000850000356db00
def v399 : W := 0x2ce1ce00ce38006df3cd29ce7a4a
def v400 : W := 0x3cf9ff1cfe3fc769f3ed39ec7ece
def v401 : W := 0x2ce1ce00ce38006df3c729c67a4a
def v402 : W := 0x2ce1ce00ce38006d734a01ce5a48
def v403 : W := 0x2ce1ce00ce38006df3cf29ce7a4a
def v404 : W := 0x2ce1ce00ce38006df3cf29cc7a4a
def v405 : W := 0x2ce7fffc00000008d6d76c000000
def v406 : W := 0x2ce7fffcce38006df6d76d465a00
def v407 : W := 0x3c000000fe000000000000000000
def v408 : W := 0x2ff80003ffff006f78000356db00
def v409 : W := 0x2ff80000cfff006f78000146db00
def v410 : W := 0x2ffffffc0000006ffed76c000000
def v411 : W := 0x30f9f11cf03fc70081a110a024c6
def v412 : W := 0x3cffff1cfe3fff08d7ff18ac36de
def v413 : W := 0x3c01fe0000000000000000000000
def v414 : W := 0x3cf9ff1ffe3fff08d1ad1bfe36de
def v415 : W := 0xfcffff1ffe3fff98d5bd1abc36d6
def v416 : W := 0xfcffff1ffe3fff68d3ed19ec36ce
def v417 : W := 0x3c01fe03fe00f8f4077a03fa00d8
def v418 : W := 0x3c01fe03fe00f800012801e800c8
def v419 : W := 0x3c01fe00fe00f800012800a800d8
def v420 : W := 0x3c01fe03fe00f800012802b800d0
def v421 : W := 0x3c01fe03fe00f864036a03fa00d8
def v422 : W := 0x3c01fe03fe00f894053a03fa00d8
def v423 : W := 0x3c07fe00fe00f800053800a800d0
def v424 : W := 0x3c07fe00fe00f800036800a800c8
def v425 : W := 0x3c01ff1cfe00c70081ad18a824c6
def v426 : W := 0x3c07fe00fe00f864077a01ea00d8
def v427 : W := 0x3c07fe00fe00f894077a02ba00d8
def v428 : W := 0x3c19ff1cfe07c700012810a804c4
def v429 : W := 0x3c07fffc0000000086d76c000000
def v430 : W := 0x3c07fe03fe00f800077a03fa00d8
def v431 : W := 0x3cf8000000000008500000000000
def v432 : W := 0x3cf9ff1fffffc708d1ad1bfeffc6
def v433 : W := 0x3ff9ff1cffffc70bf9ad18acffc6
def v434 : W := 0xfff9ff1fffffc79ad9ad1abcb7c6
def v435 : W := 0xfff9ff1fffffc769f1ad19ec7ec6
def v436 : W := 0x3cf80000ffff000850000004db00
def v437 : W := 0x3cf80000fe3f00ff78000356db00
def v438 : W := 0x3cf80000fe3f009e580002169300
def v439 : W := 0x3cf80000fe3f006d700001465a00
def v440 : W := 0x3cf80003ffff0008500002149300
def v441 : W := 0x3cf80003ffff0008500001445a00
def v442 : W := 0x3cf8311cfe3fc708502010241684
def v443 : W := 0x3cf80003ffff009e58000356db00
def v444 : W := 0x3cf80003ffff006d70000356db00
def v445 : W := 0x3cf80003ffff00ff78000356db00
def v446 : W := 0x3cf9fe1cfe3fc708d1ad18ac36c6
def v447 : W := 0x3cf9fe00fe3fc008512800ac12c0
def v448 : W := 0x3cf83e1cfe3f0008502c182c1684
def v449 : W := 0x3cf9ff1c00000008d08508000000
def v450 : W := 0x3c07fe00fe00f8f4077a03fa00d8
def v451 : W := 0x3cfffffc00000008d4954c000000
def v452 : W := 0x3cf9ff1cfe3f0708d08518043606
def v453 : W := 0xfffffffcfe3fc769f3ed38ac36c6
def v454 : W := 0x3ff9fffcfe3fc70bf9ad7cac36c6
def v455 : W := 0xfffffffcfe3fc7ffffff7cac36c6
def v456 : W := 0xfffffffcfe3fc79addbd5cac36c6
def v457 : W := 0xffffffffffffc7ffffff7ffeffc6
def v458 : W := 0x3cf9ff1cfe3fc708d0a518241684
def v459 : W := 0x3cf9ff1cfe3f0708d1ad18ac36c6
def v460 : W := 0x3cf9fffc00000008d0856c000000
def v461 : W := 0x3cf9ff1cfe3fc708d18508843242
def v462 : W := 0x3cfffffc00000008d2c528000000
def v463 : W := 0xc007fffc000000f486d76c000000
def v464 : W := 0x3cfffffcfe3f0008d6d76c041200
def v465 : W := 0x3cfffffc0000006df6d76c000000
def v466 : W := 0x3cfffffc000000fffed76c000000
def v467 : W := 0x3cfffffc0000009eded76c000000
def v468 : W := 0x3ff80000ffff000a580000049300
def v469 : W := 0x3ff80000ffff0009700000045a00
def v470 : W := 0x3f19fffcffc7c7020928d4a985e5
def v471 : W := 0x3ff80000ffff009f78000216db00
def v472 : W := 0xfffffffcffff00fffed76c04db00
def v473 : W := 0x3ff80000ffff006f78000146db00
def v474 : W := 0x3ff9fffc00000009f08528000000
def v475 : W := 0x3ff80003ffff000b78000356db00
def v476 : W := 0x3ff80000ffff00ff78000356db00
def v477 : W := 0x3ff9fffc0000000ad8854c000000
def v478 : W := 0x3ffffffc0000000bfed76c000000
def v479 : W := 0x3ff9fffc0000009ffc976c000000
def v480 : W := 0x3ff9fffc0000006ffac76c000000
def v481 : W := 0x3ff9fffcffff000bf8856c04db00
def v482 : W := 0x3ff9fffc000000fffed76c000000
def v483 : W := 0xc007ffff000038f486d76f520018
def v484 : W := 0xc00600030000f800000000000000
def v485 : W := 0xd3fe31ff31ffff93acb1f631edb7
def v486 : W := 0xf3fff1fff1ffff61a3e1b1e16cef
def v487 : W := 0xe3ffc1ffc1ffff63abc1f5c1ed6f
def v488 : W := 0xf3fff1fff1ffff928db1d6b1a5f7
def v489 : W := 0xc307fffc00000061a6d76c000000
def v490 : W := 0xc307c1e301c0ff0083c1a081206b
def v491 : W := 0xfffffffffffffff7affbf7fbedff
def v492 : W := 0xc307fffc0000000086d76c000000
def v493 : W := 0xc307c1e301c0ff61a3c1a1c1686b
def v494 : W := 0xc307fffc000000928ed76c000000
def v495 : W := 0xc31e01ff01c7ff920c10d6118535
def v496 : W := 0xc31e01ff01c7ff00000090010425
def v497 : W := 0xc31e31ff01c7ff020c30d42185b5
def v498 : W := 0xc31e01ff31c7ff920c30d63185b5
def v499 : W := 0xc31e01ff31c7ff020820d63185b5
def v500 : W := 0xc31e31ff01c7ff920c30d63185b5
def v501 : W := 0xfffe31ffffffff9a5c30d63597b5
def v502 : W := 0xc3f80003ffff00ff78000356db00
def v503 : W := 0xc3e601e3c1f8ff01a181a1c1686b
def v504 : W := 0xc3e601e301f8ff61a2c1a141682b
def v505 : W := 0xc3e7c1e301f8ff61a3c1a1c1686b
def v506 : W := 0xc3e7c1e301f8ff01a3c1a081686b
def v507 : W := 0xc3e601e3c1f8ff61a3c1a1c1686b
def v508 : W := 0xd007fffc0000009086d76c000000
def v509 : W := 0xff1fffffffc7ff920d38d6b985f5
def v510 : W := 0xc3fffffc000000fffed76c000000
def v511 : W := 0xd0fe311f303fff98d4b51a343696
def v512 : W := 0xd01e311f3007ff90043012300494
def v513 : W := 0xd01e301f3007f8920c3056308594
def v514 : W := 0xd31e300331c7f8920c3002308190
def v515 : W := 0xd31e01ff31c7ff920800d6118525
def v516 : W := 0xff1fffff31c7fff60e72d63185b5
def v517 : W := 0xffffffff31c7ff9adcb5de3185b5
def v518 : W := 0xfffffffffffffffffef7ff77dfb5
def v519 : W := 0xd31e31ff01c7ff920c10d4018525
def v520 : W := 0xd31e31ff3000f8920c3046300090
def v521 : W := 0xd3f80003ffff009b78000356db00
def v522 : W := 0xd31ff1ff31c7ff928ff1f6b1a5ff
def v523 : W := 0xd31e31ff31c7ff900430923104b5
def v524 : W := 0xd31e31ff31c7ff000020923185b5
def v525 : W := 0xd31e31ff31c7ff020820d42185a5
def v526 : W := 0xd31e31ff31c7ff000430d42104b5
def v527 : W := 0xd31e31ff31c7ff920c10c6118121
def v528 : W := 0xd31e31ff31c7ff920820923185a5
def v529 : W := 0xd31e31ff31c7ff920c30d42104a5
def v530 : W := 0xd31ffffc000000928c954c000000
def v531 : W := 0xd31ffffc000000920e5244000000
def v532 : W := 0xd31ffffc000000f7aed76c000000
def v533 : W := 0xdf1ffffc0000009eded76c000000
def v534 : W := 0xdc07fe033e00f894077a02ba00d8
def v535 : W := 0xd3fffffc0000009bfed76c000000
def v536 : W := 0xd3fe31ff31ffff9b7c30d635dfb5
def v537 : W := 0xdc07fe033e00f8f4077a03fa00d8
def v538 : W := 0xffe7ffe3fff8ff61a3e9a1e968eb
def v539 : W := 0xdf1ffffc000000fffed76c000000
def v540 : W := 0xe3e0000000000061200000000000
def v541 : W := 0xe007fffc0000006086d76c000000
def v542 : W := 0xe007c1e3c000ff6083c1a1c1206b
def v543 : W := 0xe3e7c1e3ffffff61a3c1a3d7fb6b
def v544 : W := 0xfffe01e3ffffffff78008357db21
def v545 : W := 0xc3e601e301f8ff00808180012023
def v546 : W := 0xe3e601e3c1f8ff61a081a1416823
def v547 : W := 0xe3e600e3c1f838612240a1414829
def v548 : W := 0xe3e00003c1f800f728000352c900
def v549 : W := 0xe3e00003ffff0061200001445a00
def v550 : W := 0xe3e00003ffff00f728000356db00
def v551 : W := 0xffffffffc1f8ff69f3c5a9c1686b
def v552 : W := 0xe3e7c0e3c1f8ff61a3c1a1c1686b
def v553 : W := 0xe3e7c1e301f8ff61a2c1a0016823
def v554 : W := 0xffffffffffffffffffd7efd7fb6b
def v555 : W := 0xe3e7c1e3c1f8ff0083c1a081206b
def v556 : W := 0xe3e7c1e3c1f8ff00818181c1686b
def v557 : W := 0xe3e7c1e3c1f8ff6083c181c1206b
def v558 : W := 0xe3e7c1e3c1f8ff01a181a0816863
def v559 : W := 0xe3e7c1e3c1f8ff61a18181c16863
def v560 : W := 0xefe00003cff800ff78000356db00
def v561 : W := 0xe3e7ffffc1f80061a6d76d404800
def v562 : W := 0xe3e7fffc00000061a2c528000000
def v563 : W := 0xe3e7c1e3c1f8ff61a3c1a0812063
def v564 : W := 0xe3e7c1e3c1f8ff61a2c1a1414821
def v565 : W := 0xe3e7fffc000000f7aed76c000000
def v566 : W := 0xe3fffffc0000006bfed76c000000
def v567 : W := 0xe3f80003ffff006b78000356db00
def v568 : W := 0xec07ce03ce003864034a01ca0048
def v569 : W := 0xec07ce03fe00f864036a03fa00d8
def v570 : W := 0xec07ce03ce00f860034801c80048
def v571 : W := 0xec07ce03ce00f8f4075a03da0058
def v572 : W := 0xec07fe03ce00f8f4077a03fa00d8
def v573 : W := 0xec07fe03ce00f864077a01ea00d8
def v574 : W := 0xec07ce03fe00f8f4077a03fa00d8
def v575 : W := 0xefe00003cff8006d700001465a00
def v576 : W := 0xf3f80003ffff00f328000356db00
def v577 : W := 0xefe7fffc0000006df6d76c000000
def v578 : W := 0xefe00003ffff00ff78000356db00
def v579 : W := 0xefe00003ffff006d70000356db00
def v580 : W := 0xf3f80003f1ff00f328000350c900
def v581 : W := 0xefe7fffc000000fffed76c000000
def v582 : W := 0xf3fffffc000000f3aed76c000000
def v583 : W := 0xfc07ce03fe00f8f4034a03da0048
def v584 : W := 0xfc060003fe0038f4065203520018
def v585 : W := 0xfc07ce03fe0038f4075a03da0058
def v586 : W := 0xfc07fe03fe00f860077a01e800d8
def v587 : W := 0xfc07fe03fe0000f4065203520000
def v588 : W := 0xfc07fe033e00f8f4067a023a0090
def v589 : W := 0xfc07fe00fe00f8f4077a00a800d8
def v590 : W := 0xfc07fe00ce00f8f4077a01ea00d8
def v591 : W := 0xfc07fe003e00f8f4077a02ba00d8
def v592 : W := 0xfc07fe033e0038f4067a037a0098
def v593 : W := 0xfc07fe03000038f4065203520018
def v594 : W := 0xfc07fe03ce00f8f4075a01ca0048
def v595 : W := 0xfc07fe03ce0038f4075a03da0058
def v596 : W := 0xfffffffffffff8ffffff6ffedbd8
def v597 : W := 0xfc07fe03fe0038f4065203520018
def v598 : W := 0xfc07fe03fe00f800012800a800c0
def v599 : W := 0xfc07fe03fe0038f4077a03fa00d8
def v600 : W := 0xfc07fe03fe00f860036803fa00d8
def v601 : W := 0xfc07fe03fe00f8f4053803fa00d0
def v602 : W := 0xfc07fe03fe00f890053803fa00d8
def v603 : W := 0xfc07fe03fe00f864036a01ea00c8
def v604 : W := 0xfc07fe03fe00f8f0077803f800d8
def v605 : W := 0xfc07fe03fe00f894053a02ba00d0
def v606 : W := 0xfc07fe03fe00f890077a02b800d8
def v607 : W := 0xfc07fe03fe00f8f4036803fa00c8
def v608 : W := 0xfc07fe03fe00f8f4077a01e800c8
def v609 : W := 0xfc07fe03fe00f8f4075203d20048
def v610 : W := 0xfc07fe03fe00f8f4067203720090
def v611 : W := 0xfc07ffe3fe00fff487fba3fb20fb
def v612 : W := 0xfc07ff1ffe00fff487ff1bfa24de
def v613 : W := 0xfc07fe03fe00f8f4077a02b800d0
def v614 : W := 0xfc07fffc000000f4065244000000
def v615 : W := 0xff1ffffc000000fe5e564c000000
def v616 : W := 0xfcf80003ffff00fc50000356db00
def v617 : W := 0xfce00003fe3800fd700003565a00
def v618 : W := 0xfc1ffffc000000feded76c000000
def v619 : W := 0xfce7fffc000000fdf6d76c000000
def v620 : W := 0xfce7fe03fe38f8fd777a03fe5ad8
def v621 : W := 0xfce00003ffff00fd70000356db00
def v622 : W := 0xfcf80003fe3f00fc500003561200
def v623 : W := 0xff1ffffc000000920c1044000000
def v624 : W := 0xff07fffc000000f7aed76c000000
def v625 : W := 0xfcfffffc000000fcd6d76c000000
def v626 : W := 0xfcfffe03fe3ff8fc577a03fe12d8
def v627 : W := 0xff1ffefc000000ff7e566c000000
def v628 : W := 0xff180003ffc7fff6092893fb85fd
def v629 : W := 0xff1ffffc000000f68ed76c000000
def v630 : W := 0xff1ffffc000000f72e5264000000
def v631 : W := 0xfff80000fe3f00ff780000041200
def v632 : W := 0xffe7fffc000000f5a6d76c000000
def v633 : W := 0xffe00003fff800f5200003524800
def v634 : W := 0xffe00003ffff00f520000356db00
def v635 : W := 0xfff800003e0700ff780002169300
def v636 : W := 0xfff8000001ff00ff78000004db00
def v637 : W := 0xfff80000ce3800ff780001465a00
def v638 : W := 0xfff80003fe0000ff780003520000
def v639 : W := 0xfff8000331c700ff780002108100
def v640 : W := 0xfff8000301c000ff78000352c900
def v641 : W := 0xfff80000ffff00ff78000004db00
def v642 : W := 0xfff80003c1f800ff780001404800
def v643 : W := 0xfff80003ffff0008500000041200
def v644 : W := 0xffffffffffff00fffed76d445a00
def v645 : W := 0xffffc1e3ffffff69f3c1a1c57a6b
def v646 : W := 0xfff9fffc000000fff8856c000000
def v647 : W := 0xfff80003ffff00f728000352c900
def v648 : W := 0xffffffffffff00fffed76e149300
def v649 : W := 0xfff80003ffff006d700001465a00
def v650 : W := 0xfff80003ffff006b78000144db00
def v651 : W := 0xfff80003ffff006970000356db00
def v652 : W := 0xfff80003ffff009b78000214db00
def v653 : W := 0xfff80003ffff009a58000356db00
def v654 : W := 0xfff80003ffff009e580002169300
def v655 : W := 0xfff80003ffffff69712891ed7eef
def v656 : W := 0xfff80003ffff00fe580003569300
def v657 : W := 0xfff80003ffff00fd700003565a00
def v658 : W := 0xfff80003ffff00fb78000354db00
def v659 : W := 0xfff80003ffff00ff780002149300
def v660 : W := 0xfff80003ffff00ff780001445a00
def v661 : W := 0xfff80003ffffffff792893ffffef
def v662 : W := 0xfff80003ffffffff792893ffdffd
def v663 : W := 0xfff80003ffffff9a592892bdb7f7
def v664 : W := 0xfff80003ffffffff792893fffff7
def v665 : W := 0xfffffffc0000009edc974c000000
def v666 : W := 0xfffffffc0000006bfac56c000000
def v667 : W := 0xfffffffc00000008d08508000000
def v668 : W := 0xfffffefc000000fffed76c000000
def v669 : W := 0xfff9ffffffff00fff8856f56db00
def v670 : W := 0xfffffffc00000069f6d76c000000
def v671 : W := 0xfffffffc0000009aded76c000000
def v672 : W := 0xfffffffc0000006df2c728000000
def v673 : W := 0xfffffffc0000009bfc956c000000
def v674 : W := 0xfffffffc000000fffac528000000
def v675 : W := 0xfffffffc000000fdf6d728000000
def v676 : W := 0xfffffffc000000fbfed56c000000
def v677 : W := 0xfffffffc000000f7aed364000000
def v678 : W := 0xfffffffc000000ff7e5244000000
def v679 : W := 0xfffffffc000000feded74c000000
def v680 : W := 0xfffffffc000000fffed76d404808
def v681 : W := 0xfffffffc000000fffc954c000000
def v682 : W := 0xfffffffc000000fffed76d420008
def v683 : W := 0xfffffffc3fff00fffed76e16db00
def v684 : W := 0xfffffffc003f00fffed76c041200
def v685 : W := 0xfffffffc000700fffed76c049300
def v686 : W := 0xfffffffc000000fffed76e128100
def v687 : W := 0xfffffffc000000fffed76e120010
def v688 : W := 0xfffffffc000000fffed76e108110
def v689 : W := 0xfffffffc0000c7fffed76c000000
def v690 : W := 0xfffffffc000038fffed76c000018
def v691 : W := 0xfffffffc003800fffed76c045a00
def v692 : W := 0xfffffffc003800fffed76c043202
def v693 : W := 0xfffffffc003800fffed76c006802
def v694 : W := 0xfffffffc003807fffed76c002002
def v695 : W := 0xfffffffc300700fffed76c000000
def v696 : W := 0xfffffffc01f800fffed76c004800
def v697 : W := 0xfffffffc01c700fffed76c008100
def v698 : W := 0xfffffffc01c000fffed76c00c900
def v699 : W := 0xfffffffc0e0000fffed76c061200
def v700 : W := 0xfffffffc3e0700fffed76c041200
def v701 : W := 0xfffffffc3e0000fffed76e120000
def v702 : W := 0xfffffffc300700fffed76e108100
def v703 : W := 0xfffffffcfe3f00fffed76f56db00
def v704 : W := 0xfffffffccfff00fffed76d46db00
def v705 : W := 0xfffffffcce0000fffed76d420000
def v706 : W := 0xfffffffcc03800fffed76d404800
def v707 : W := 0xfffffffcc03800fffed76c000000
def v708 : W := 0xfffffffcce3800fffed76c041200
def v709 : W := 0xfffffffcfe3f00fffed76d465a00
def v710 : W := 0xfffffffcfe0000fffed76c000000
def v711 : W := 0xfffffffcfe3f00fffed76e169300
def v712 : W := 0xffffffff000038fffed76d400008
def v713 : W := 0xffffffff000000fffed76f520000
def v714 : W := 0xffffffff000038fffed76e100010
def v715 : W := 0xffffffff01c000fffed76d404800
def v716 : W := 0xffffffff01c000fffed76c000000
def v717 : W := 0xffffffff0000f8fffed76c000000
def v718 : W := 0xffffffff01c000fffed76e108100
def v719 : W := 0xfffffffc000000fffed76d424800
def v720 : W := 0xffffffffffc700fffed76f528100
def v721 : W := 0xffffffffc1f800fffed76f52c900
def v722 : W := 0xffffffff31ff00fffed76e14db00
def v723 : W := 0xffffffff300000fffed76e100000
def v724 : W := 0xffffffff01ff00fffed76f56db00
def v725 : W := 0xffffffff01c038fffed76f52c918
def v726 : W := 0xffffffff31c700fffed76f52c900
def v727 : W := 0xffffffffc00000fffed76d400000
def v728 : W := 0xffffffff3fc700fffed76f56db00
def v729 : W := 0xffffffff3fc700fffed76e169300
def v730 : W := 0xfffffffffe0038fffed76f520018
def v731 : W := 0xffffffffcff800fffed76f56db00
def v732 : W := 0xffffffffcff800fffed76d465a00
def v733 : W := 0xffffffffc1ff00fffed76d44db00
def v734 : W := 0xfffffffff1ff00fffed76f50c900
def v735 : W := 0xfffffffffe3f00fffed76f561200
def v736 : W := 0xfffffffffe3800fffed76f565a00
def v737 : W := 0xfffffffffe0700fffed76f569300
def v738 : W := 0xffffffffffc000fffed76f52c900
def v739 : W := 0xfff80003ffff00ff7a402356db08
def v740 : W := 0xffffffffffff00fffc954f56db00
def v741 : W := 0xffffffffffff009adc954e149300
def v742 : W := 0xffffffffffff0069f2c529445a00
def v743 : W := 0xfffffffffff800fffed76f524800
def v744 : W := 0xffffffffffff00fffac52b56db00
def v745 : W := 0xffffffffffff38fffed76f56db18
def v746 : W := 0xfff80003ffff38ff78000356db18
def v747 : W := 0xfff80003ffff00ff7c104756db10
def v748 : W := 0xfff80003ffff00ff7a422356db00
def v749 : W := 0xfff80003ffff00ff7a420356db08
def v750 : W := 0xfff80003ffff00ff7c124756db00
def v751 : W := 0xfff80003ffff00ff7c120356db10
def v752 : W := 0xfff80003ffffffff78209377dfb5
def v753 : W := 0xfff80003fffff8ff792803fedbd8
def v754 : W := 0xfff80003ffffc7ff792813feffc6
def v755 : W := 0xfff80003ffffffff790083d7fb6b
def v756 : W := 0xfffe0003ffff38ff7a400356db08
def v757 : W := 0xfff83e03ffff00ff7c3a037edb90
def v758 : W := 0xfff8301fffff00ff7c104756db00
def v759 : W := 0xfff801ffffff00ff78004756db00
def v760 : W := 0xfff80103ffffc7ff78000356db00
def v761 : W := 0xfff800e3ffff00ff78006756db00
def v762 : W := 0xfff80e03ffff00ff78060b56db00
def v763 : W := 0xfff801ffffff07ff7800d757df25
def v764 : W := 0xfff8311fffffc7ff78201376df84
def v765 : W := 0xfff8311fffff00ff78000356db00
def v766 : W := 0xfff83e03ffff00ff7c120356db00
def v767 : W := 0xfff9ce03ffff00ff7a420356db00
def v768 : W := 0xfff83e1fffff00ff782c1b7edf84
def v769 : W := 0xfff83e1fffff00ff78040b56db00
def v770 : W := 0xfff83e1c000000ff7c164c000000
def v771 : W := 0xfff9fe03ffffc0ff792803fedbc0
def v772 : W := 0xfff9fe03ffff00ff78000356db00
def v773 : W := 0xfff9ce03ffff00ff7b4a03dedb48
def v774 : W := 0xfffe0003ffff00ff7e520356db00
def v775 : W := 0xfffe0003fffff8ff78000356db00
def v776 : W := 0xfffe0003ffff38ff7c100356db10
def v777 : W := 0xfffe00e3ffff00ff7c104756db00
def v778 : W := 0xfffe00e3ffff00ff7a402356db00
def v779 : W := 0xfffe00e0000000ff7e5264000000
def v780 : W := 0xfffe00e3ffff38ff7e526756db18
def v781 : W := 0xfffe00e3ffff38ff7c10c757db31
def v782 : W := 0xfffe00e3ffff38ff7a40a357db29
def v783 : W := 0xfffe01e3ffff00ff78000356db00
def v784 : W := 0xfffe31fc000000ff7c1044000000
def v785 : W := 0xfffe3003fffff8ff7c300376db90
def v786 : W := 0xfffe3003ffff00ff7c100356db00
def v787 : W := 0xfffe31ff31c7ffff7c30d63185b5
def v788 : W := 0xfff8001fffff00ff78044f56db00
def v789 : W := 0xfffffe00000000ff7e5200000000
def v790 : W := 0xfffe31ffffff00ff7e526756db00
def v791 : W := 0xffffc003ffff00ff7a400356db00
def v792 : W := 0xfffe3fffffff00ff7c164f56db00
def v793 : W := 0xfffe3effffff00ff7e566f56db00
def v794 : W := 0xffffc003fffff8ff7b4003d6db48
def v795 : W := 0xfffffe03fe00f8ff7f7a03fa00d8
def v796 : W := 0xfffffe03ffff38ff7e520356db18
def v797 : W := 0xfffffe1fffff00ff7e564f56db00
def v798 : W := 0xfffffee3ffff00ff7e526756db00
def v799 : W := 0xfc07fe03fe07f8f4077a13fa85dc
def v800 : W := 0xfc07fe03fe00f8f60f7a03fa81d8
def v801 : W := 0xfc07fe03fe00f8f5277a03fa48d8
def v802 : W := 0xffffffffffffffff7f7ad7ffdffd
def v803 : W := 0xfc07fe03fe00f8f5277a23fa48d8
def v804 : W := 0xfc07fe03fe00f8f5277a23fa00d8
def v805 : W := 0xfc07fe03fe00fff4077a13fa24de
def v806 : W := 0xfc07fe03fe00f8f60f7a47fa81d8
def v807 : W := 0xfc07fe03fe00f8f60f7a47fa00d8
def v808 : W := 0xfc07fe03fff8f8f4077a03fa48d8
def v809 : W := 0xfc07fe03fe38fff4077a03fa20da
def v810 : W := 0xfc07fe03fe38f8f4077a03fa68da
def v811 : W := 0xfc07fe03fe07fff4077a13fa04dc
def v812 : W := 0xfc07fe03ffc7f8f4077a03fa81d8
def v813 : W := 0xfc07fe03ffc0f8f4077a03fac9d8
def v814 : W := 0xfc07ff03fe00fff4077a03fa00d8
def v815 : W := 0xfc07fe1ffe00f8f4077a57fa04dc
def v816 : W := 0xfc07ff1ffe00fff4077a13fa04dc
def v817 : W := 0xff07fee3fe00f8f5277a23fa00d8
def v818 : W := 0xfc1ffe1ffe00f8f60f7a47fa00d8
def v819 : W := 0xfc1ffe03fe07f8f60f7a03fa81d8
def v820 : W := 0xfc1ffe03fe07f8f4077a03fa00d8
def v821 : W := 0xfc1ffe1ffe07f8f4077a13fa04dc
def v822 : W := 0xfc1fff1ffe00f8f4077a03fa00d8
def v823 : W := 0xfc1fff1ffe07fff60f7a57fa85dc
def v824 : W := 0xff07fe03ffc0f8f60f7a03fa81d8
def v825 : W := 0xff07fe03fe00f8f72f7a03fa00d8
def v826 : W := 0xff000003ffc000f728000352c900
def v827 : W := 0xff07fe03ffc0f8f5277a03fa48d8
def v828 : W := 0xff07fe03ffc0f8f4077a03fa00d8
def v829 : W := 0xff07fee0000000f72e5264000000
def v830 : W := 0xff07fee3ffc0f8f72f7a67fac9d8
def v831 : W := 0xff07fee3fe00f8f60f7a47fa00d8
def v832 : W := 0xff1ffe03fe00f8f60f7a03fa00d8
def v833 : W := 0xff180003ffc700f6080003528100
def v834 : W := 0xff07ffe3fe00f8f4077a03fa00d8
def v835 : W := 0xff1ffe1fffc7f8f60f7a57fa85dc
def v836 : W := 0xff1ffe03ffc7f8f72f7a03fac9d8
def v837 : W := 0xff1fff1fffc7fff60f7a13fa85dc
def v838 : W := 0xff1fffffffc7f8f60f7a47fa81d8
def v839 : W := 0xff1ffffffe07fff60f7a57fa04dc
def v840 : W := 0xff1ffffffe07f8f60f7a57fa85dc
def v841 : W := 0xe3e7c1e3c1f8ff65a3c3a1c3686b
def v842 : W := 0xe3e7c1e3c1f8ff65a3c3a1c1686b
def v843 : W := 0xe3e7c1e3c1f8ff65a3c1a1c3686b
def v844 : W := 0xe3e7c1e3cff8ff61a3c9a1cb686b
def v845 : W := 0xefe7c1e3cff8ff65a3c1a1c3686b
def v846 : W := 0xe3e7cfe3c1f8ff61a3cda9c9686b
def v847 : W := 0xe3e7cfe3c1f8ff61a3cba1c9686b
def v848 : W := 0xefe7cfe3cff8ff61a3c9a1c9686b
def v849 : W := 0xefe7cfe3c1f8ff65a3c3a1c1686b
def v850 : W := 0xd31e31ff31c7ff960c30d63385b5
def v851 : W := 0xffe7c1e3fff8ff61a3c1a1c1686b
def v852 : W := 0xf3fff1ffc1f8ff61a3c1a1c1686b
def v853 : W := 0xf3ffc1e3f1ffff61a3c1a1c1686b
def v854 : W := 0xffe7ffe3c1f8ff61a3c1a1c1686b
def v855 : W := 0xd31e31ff3fc7ff920c38d63b85b5
def v856 : W := 0xd31e31ff31c7ff960c32d63385b5
def v857 : W := 0xd31e31ff31c7ff960c32d63185b5
def v858 : W := 0xd31e3fff31c7ff920c3ad63985b5
def v859 : W := 0xff1fffff31c7ff920c30d63185b5
def v860 : W := 0xdf1e3fff3fc7ff920c38d63985b5
def v861 : W := 0xdf1e3fff31c7ff960c32d63185b5
def v862 : W := 0xdf1e31ff3fc7ff960c30d63385b5
def v863 : W := 0xff1e31ffffc7ff920c30d63185b5
def v864 : W := 0x3cf9ff1cfe3fff08d1ad18ac36de
def v865 : W := 0xc30600e301c038f72e52e753c939
def v866 : W := 0xc30600e301c038f72e52c753c939
def v867 : W := 0xc30600e301c038f72e52e753c931
def v868 : W := 0xc30600e301c038f72e52e753c929
def v869 : W := 0xfcffff1ffe3fff08d1ad18ac36c6
def v870 : W := 0xfffffffcfe3fc708d1ad18ac36c6
def v871 : W := 0xfff9ff1fffffc708d1ad18ac36c6
def v872 : W := 0xdc063e033e00f894043a023a0090
def v873 : W := 0xff1ffffffe00f8f72f7a67fa00d8
def v874 : W := 0x3f0700000010043606
def v875 : W := 0x96080002128100
def v876 : W := 0x64024201420008
def v877 : W := 0x0
def v878 : W := 0x61224021404808
def v879 : W := 0x920c1046108110
def v880 : W := 0x65224220000000
def v881 : W := 0x65200001424800
def v882 : W := 0x94041202120010
def v883 : W := 0x960c1244000000
def v884 : W := 0xc038c700010000802042
def v885 : W := 0x3007c700002010200484
def v886 : W := 0x1ff000000000004db00
def v887 : W := 0x1f80700000080016823
def v888 : W := 0x1c70700000090018525
def v889 : W := 0x30070000002012308594
def v890 : W := 0x3e0700000028102c1684
def v891 : W := 0x3e070000000002169300
def v892 : W := 0x3e0000000028023a0090
def v893 : W := 0xc0380000010001c0684a
def v894 : W := 0xfe3f0000000000041200
def v895 : W := 0xce3800000108008c3242
def v896 : W := 0xce380000000001465a00
def v897 : W := 0xce000000010801ca0048
def v898 : W := 0xfe00c000012800a800c0
def v899 : W := 0x300003800000003520018
def v900 : W := 0x33000f800002002300090
def v901 : W := 0x301c03800000082118131
def v902 : W := 0x301c03800000081414829
def v903 : W := 0x301c0000000000352c900
def v904 : W := 0x301c0ff00000080010021
def v905 : W := 0x331c70000000002108100
def v906 : W := 0x3c000f800010001c00048
def v907 : W := 0x3c1f80000000001404800
def v908 : W := 0x3fe000000000003520000
def v909 : W := 0x3fe3fff00012813fe36de
def v910 : W := 0x3fff8ff00012883fb68fb
def v911 : W := 0x3fffff800012803fedbd8
def v912 : W := 0x3ffffc700012813feffc6
def v913 : W := 0x3ffffff00010083d7fb6b
def v914 : W := 0x3ffffff0000209377dfb5
def v915 : W := 0x1fc000007000000d4010425
def v916 : W := 0x1000000c700000000000000
def v917 : W := 0x3e0000000000043a00280090
def v918 : W := 0x311c0000c700002010200484
def v919 : W := 0x301c00000000043054200494
def v920 : W := 0x3e1c00000000002c18280484
def v921 : W := 0x1ce0000000000034a00880048
def v922 : W := 0x1fe000000c000012800a800c0
def v923 : W := 0x3f1ffff00012093f1edff
def v924 : W := 0x630000000f800043000200090
def v925 : W := 0x6000000003800065200000018
def v926 : W := 0x600e0000038000410c4010031
def v927 : W := 0x600e0000038000240a0010029
def v928 : W := 0x601e00000ff00000080010021
def v929 : W := 0x7c0000000f800034000800048
def v930 : W := 0x631ff31c7ff000430d63185b5
def v931 : W := 0x7fe03fe00f800077a03fa00d8
def v932 : W := 0xe0000000000009f08528000000
def v933 : W := 0x7fffc0000ff00077ad4a904fd
def v934 : W := 0x1800000007000a580000049300
def v935 : W := 0x18001c00070008500418041604
def v936 : W := 0x18001c00070002080054008504
def v937 : W := 0x18001c0000000a58044c000000
def v938 : W := 0x18011c00070700000010000404
def v939 : W := 0xe0000000380008d08508043202
def v940 : W := 0xe0000000380001a08120006802
def v941 : W := 0xe0010000380700808100002002
def v942 : W := 0xf8011c00000008d08508000000
def v943 : W := 0x31801ff31c7ff020820d63185b5
def v944 : W := 0x30000e001c000012000a0014821
def v945 : W := 0x300000001c0000328000000c900
def v946 : W := 0x30000e000000003280064000000
def v947 : W := 0x318000001c70002080000008100
def v948 : W := 0x30001e001c00700000080010021
def v949 : W := 0x30000e001c000020800c4018121
def v950 : W := 0x31801fc00000002080044000000
def v951 : W := 0x3e001e000000001a08120000000
def v952 : W := 0x31e31fc01c7ff020c30d42185b5
def v953 : W := 0x3e7c1e001f8ff01a3c1a081686b
def v954 : W := 0x3e001e3c1f8ff01a181a1c1686b
def v955 : W := 0x3f801fc01f8070bf885ec016823
def v956 : W := 0x3f801e001ff070bf881a005fb23
def v957 : W := 0x3f8011c01ff070bf8851804ff06
def v958 : W := 0x3f801fc003f070bf8857c043606
def v959 : W := 0x3f801fc01c7070bf885fc018525
def v960 : W := 0xc000e000000000c500608000000
def v961 : W := 0xc0000000e00000c500000061200
def v962 : W := 0xc000e000e000004000a000a0000
def v963 : W := 0x1000300030000090043002300090
def v964 : W := 0x1018311c00000000000000000000
def v965 : W := 0x1018301c000000920c1044000000
def v966 : W := 0x1018000030070092080002108100
def v967 : W := 0x1018000030070000000000000000
def v968 : W := 0x1018301c30070000002010200484
def v969 : W := 0x1018301f31c7ff920c30d63185b5
def v970 : W := 0x1018311cfe3fc700012810ac36c6
def v971 : W := 0x1018311c3007c7920c3056308594
def v972 : W := 0x1018311f31c7ff000020923185b5
def v973 : W := 0x101e31fc3007ff920c30d63185b5
def v974 : W := 0x101e31fc3007ff000430d42104b5
def v975 : W := 0x1c003e0000000094041200000000
def v976 : W := 0x1c0000003e000094000002120000
def v977 : W := 0x1c003e003e000000002800280080
def v978 : W := 0x1c003e03fe00f894053a03fa00d8
def v979 : W := 0x1c1800003e070008500000041200
def v980 : W := 0x1c1800000000009e580000000000
def v981 : W := 0x1c183e1c00000008500408000000
def v982 : W := 0x1c183e003e07009e5c3a023e9390
def v983 : W := 0x1c183e1c3007009e5c365e308594
def v984 : W := 0x1c183e1c3e00009e5c3e4e3a0090
def v985 : W := 0x100030003000c000002000200080
def v986 : W := 0x1c183e1c3e07009e582c1a3e9784
def v987 : W := 0x1c183e1c3e07009c543e1a3e1694
def v988 : W := 0x1c183f1c3e07c708502c182c1684
def v989 : W := 0x1c183e1cfe3fc708512c18ac36c6
def v990 : W := 0x1c183e1c3e07009e5c3e5c2c1684
def v991 : W := 0x20e1c00000000061a2c120000000
def v992 : W := 0x1ff83ffc0000009ffc976c000000
def v993 : W := 0x1cf83f1c3e3f0708d0ad182c3686
def v994 : W := 0x2001c000c000c000010000800040
def v995 : W := 0x2001c000c0000060034001c00048
def v996 : W := 0x20e1c000c0380000818100802042
def v997 : W := 0x20e1c003c1f8ff61a3c1a1c1686b
def v998 : W := 0x20e1c103c1f8ff00818181c1686b
def v999 : W := 0x20e1c100c038c761a3c121c0684a
def v1000 : W := 0x20e1c100fe3fc70081a910ac36c6
def v1001 : W := 0x20e7c1e0c038ff61a3c1a1c1686b
def v1002 : W := 0x20e7c1e0c038ff0083c1a081206b
def v1003 : W := 0x20e1ff1cc038c70081ad18a824c6
def v1004 : W := 0x20f9c11cc03fc708d18518843646
def v1005 : W := 0x2c01ce0000000064024200000000
def v1006 : W := 0x2c000000ce000064000001420000
def v1007 : W := 0x23e1c1e0c1f8c701a181a0816863
def v1008 : W := 0x2c01ce00ce000000010800880040
def v1009 : W := 0x20e1c10000000000808100000000
def v1010 : W := 0x2ce1ce0000000008d08508000000
def v1011 : W := 0x2ce1c000ce38006df3c121c67a4a
def v1012 : W := 0x2ce1ce00ce00006df3cf29ca0048
def v1013 : W := 0x2ce1ce00c038006df3c729c0684a
def v1014 : W := 0x2ce1ce00ce38006cd3cf09ce324a
def v1015 : W := 0x2ce1ce00ce38006df3cf288c3242
def v1016 : W := 0x2ce1ce00ce38006df18d09ce7a42
def v1017 : W := 0x2ce1cf00ce38c708d18d088c3242
def v1018 : W := 0x2ce1ce00fe3fc708d1ad18ac36c6
def v1019 : W := 0x2ce1ff1cce38c708d1ad18ac36c6
def v1020 : W := 0x3c01fe00fe00c064036a01ea00c8
def v1021 : W := 0x2ff9cffc0000006ffac76c000000
def v1022 : W := 0x2cf9cf1cce3f0708d18d188c3646
def v1023 : W := 0x3c19fe1cfe07c008512c18ac16c4
def v1024 : W := 0x3c01fe00fe3fc700012810ac36c6
def v1025 : W := 0x3c01fe00fe00c094053a02ba00d0
def v1026 : W := 0x3ce1ff00fe38c70081a900a820c2
def v1027 : W := 0x3ce1fe00fe38c008d1ad08ac32c2
def v1028 : W := 0x3cf9ce00fe3f0008d18d088c3242
def v1029 : W := 0x3cf8011cfe3f0708d08518043606
def v1030 : W := 0x3cf9c100fe3fc708d18100843242
def v1031 : W := 0x3cf9fe1cfe3f0008d1ad18ac36c6
def v1032 : W := 0x3cf9fe1c000000fffed76c000000
def v1033 : W := 0x3cf9ff1c0000c708d1ad18a824c6
def v1034 : W := 0x3cf9ff1c0000006df2c728000000
def v1035 : W := 0x3cf9ff1c0000009edc974c000000
def v1036 : W := 0x3cf9ff1c3e070008d0ad182c1684
def v1037 : W := 0x3cf9ff1c3007c708d0a518200484
def v1038 : W := 0x3cf9ff1c003f0708d08518043606
def v1039 : W := 0x3cf9ff1cc038c708d18508802042
def v1040 : W := 0x3cf9ff1cfe3fc79cd5bf1abe36d6
def v1041 : W := 0x3cf9ff1cfe00c008d1ad08a800c0
def v1042 : W := 0x3cf9ff1cfe3fc76df3ef38ac36c6
def v1043 : W := 0x3cf9ff1cfe3fc76df1ad19ee7ec6
def v1044 : W := 0x3cf9ff1cfe3fc76cd3ef19ee36ce
def v1045 : W := 0x3cf9ff1cfe3fc79eddbf5cac36c6
def v1046 : W := 0x3cf9ff1cfe3fc79ed9ad1abeb7c6
def v1047 : W := 0xc0060000000000f4065200000000
def v1048 : W := 0xc0000003000000f4000003520000
def v1049 : W := 0xc006000300003890041002100010
def v1050 : W := 0xc006000300003860024001400008
def v1051 : W := 0x3cf9ff1cce380008d18d088c3242
def v1052 : W := 0xc300000301c00092080002108100
def v1053 : W := 0xc300000301c00000000000000000
def v1054 : W := 0xc3000000000000f7280000000000
def v1055 : W := 0xc300000301c00061200001404800
def v1056 : W := 0xc30600e0000000920c1044000000
def v1057 : W := 0xc30600e000000061224020000000
def v1058 : W := 0xc30600e301c03800000080010021
def v1059 : W := 0xc30600e301c038f72c10c753c931
def v1060 : W := 0xc30600e301c038f60e52c7538139
def v1061 : W := 0xc30600e301c038f52652a3534839
def v1062 : W := 0xc30600e301c038f32e50e751c939
def v1063 : W := 0xc30600e301c038f72a40a353c929
def v1064 : W := 0xc30600e301c038f72e52e6118131
def v1065 : W := 0xc30600e301c038f72e52e5414829
def v1066 : W := 0xc30600e331c7ff920c30d63185b5
def v1067 : W := 0xc31e01ff01c73f920c10d6118535
def v1068 : W := 0xc30601e301c0ff612240a1414829
def v1069 : W := 0xc30601e000000000000000000000
def v1070 : W := 0xc30631ff01c0ff920c30d63185b5
def v1071 : W := 0xc30601e3c1f8ff00010081c1686b
def v1072 : W := 0xc30601e331c7ff000020923185b5
def v1073 : W := 0xc30601e301c0ff920c10c6118131
def v1074 : W := 0xc30631ff01c0ff000430d42104b5
def v1075 : W := 0xc3e601e301f83f61a2c1a141682b
def v1076 : W := 0xd000000330000090000002100000
def v1077 : W := 0xd006300000000090041000000000
def v1078 : W := 0xd00630033000f8f4067203720098
def v1079 : W := 0xd0063003fe00f890053803fa00d8
def v1080 : W := 0xd006300331c7ff900430923185b5
def v1081 : W := 0xd00631ff3000ff900430d63104b5
def v1082 : W := 0xc30600e3c1f8ff612340a1c1686b
def v1083 : W := 0xd31e01e331c7ff92080082118121
def v1084 : W := 0xd318000000000092080000000000
def v1085 : W := 0xd30630e331c0f8920c30c63181b1
def v1086 : W := 0xd30631e331c0ff900430823100b1
def v1087 : W := 0xd318000331c700f728000352c900
def v1088 : W := 0xd318311f31c7c792082012308584
def v1089 : W := 0xd318301f31c700920c3056308594
def v1090 : W := 0xd31e00e331c738920c10c6118131
def v1091 : W := 0xd31e30ff31c738920c30d63185b5
def v1092 : W := 0xd31e31fc3007c7920c3054200484
def v1093 : W := 0xd31e31fc000000f72e5264000000
def v1094 : W := 0xd31e31fc300700920c3056308594
def v1095 : W := 0xd31e31ff01c0ff920c10c4010021
def v1096 : W := 0xd31e31ff01c038920c10c6118131
def v1097 : W := 0xd31e31fff1ffff920d30d7f1edff
def v1098 : W := 0xd31e31ff31c7fff72c30d773cdb5
def v1099 : W := 0xd31e31ff31c7fff60e72d77385bd
def v1100 : W := 0xd31e31ff31c7fff32e70f771cdbd
def v1101 : W := 0xd31e31ff31c7fff72e72f63185b5
def v1102 : W := 0xd31e31ffffffff920c30d777dfb5
def v1103 : W := 0xd31fffff31c7ff920f7ad6b985fd
def v1104 : W := 0xd3fe31ff31c7ff9bfcb5fe3185b5
def v1105 : W := 0xdf1800033fc7009e580002169300
def v1106 : W := 0xdc063e033e0038f4067a037a0098
def v1107 : W := 0xdf1800033fc700ff78000356db00
def v1108 : W := 0xdf1e3fff31c7ff9e5c36de3185b5
def v1109 : W := 0xdf1e3ffc0000009e5c164c000000
def v1110 : W := 0xdf1e3efc000000ff7e566c000000
def v1111 : W := 0xe007c00000000060024000000000
def v1112 : W := 0xe0000003c0000060000001400000
def v1113 : W := 0xe0e7c003c038f861a3c121c0684a
def v1114 : W := 0xe007c003c000f8f4075203d20058
def v1115 : W := 0xe007c003fe00f860036803fa00d8
def v1116 : W := 0xe007c003c1f8ff60034081c1686b
def v1117 : W := 0xe007fe03c000f860077a01e800d8
def v1118 : W := 0xe307c1e3c1c0ff60034081c10069
def v1119 : W := 0xe307c0e3c1c0f8612340a1c14869
def v1120 : W := 0xe0e7c103c038ff6083c101c0204a
def v1121 : W := 0xe3e1c103c1f8c761a18101c06842
def v1122 : W := 0xe3e1c003c1f80061a3c121c0684a
def v1123 : W := 0xe3e7c0e3c1f83861a3c1a1c1686b
def v1124 : W := 0xe3e7c1e3c1f8fff7afd3e5c1686b
def v1125 : W := 0xe3e7c1e3c000f861a3c121c00048
def v1126 : W := 0xe3e7c1e001f80761a2c1a0016823
def v1127 : W := 0xe3e7c1e0000000f7aed364000000
def v1128 : W := 0xe3e7c1e00000ff61a3c1a081206b
def v1129 : W := 0xe3e7c1e301c03861a2c1a1414829
def v1130 : W := 0xe3e7c1e0c038c761a3c120802042
def v1131 : W := 0xe3e7c1e0c0380061a3c121c0684a
def v1132 : W := 0xe3e7c1e301c0ff61a2c1a0010021
def v1133 : W := 0xe3e7c1e3c1f8fff5a7d3a3d3687b
def v1134 : W := 0xe3e7c1e3c1f8fff3afd1e7d1e97b
def v1135 : W := 0xe3e7c1e3c1f8fff7abc1a3d3e96b
def v1136 : W := 0xe3e7f1ffc1f8ff61a7f1f5e16cff
def v1137 : W := 0xe3e7c1e3fff8ff61a3e9a3fb68fb
def v1138 : W := 0xe3e7c1e3f1ffff61a3e1b3f1edff
def v1139 : W := 0xe3e7ffe3c1f8ff61a7fba1e968fb
def v1140 : W := 0xe3ffc1fc0000006bfac56c000000
def v1141 : W := 0xe3ffc1e3c1ffff6bfbc1a1c5fb6b
def v1142 : W := 0xe3ffc1ffc1f8ff6bfbc5edc1686b
def v1143 : W := 0xd007fe033000f890077a02b800d8
def v1144 : W := 0xf007f003f000f8f0077003f000d8
def v1145 : W := 0xefe7cee0000000fffed76c000000
def v1146 : W := 0xefe7c1e3cff8ff6df3c1a1c77a6b
def v1147 : W := 0xefe7cfe3c1f8ff6df3c7a9c1686b
def v1148 : W := 0xefe7cfe00000006df2c728000000
def v1149 : W := 0xf3ffc1e3f1fffff3abc1a3d1e96b
def v1150 : W := 0xf3e7f1e3f1f8fff1a7f1a3f168fb
def v1151 : W := 0xf31ff1fff1c7fff20f70d7f185fd
def v1152 : W := 0xf3fff1ffc1f8fff3afd1e5c1686b
def v1153 : W := 0xf3fff1ff31c7fff3aef1f63185b5
def v1154 : W := 0xf3fff1fc000000f3aed164000000
def v1155 : W := 0xfc000000000000f4000000000000
def v1156 : W := 0xfc01ce03fe0000f4034a03da0048
def v1157 : W := 0xfc003e03fe0000f4043a037a0090
def v1158 : W := 0xfc01fe03fe00c0f4012803fa00c0
def v1159 : W := 0xfc07c003fe00f8f4034003d20048
def v1160 : W := 0xfc063003fe00f8f4043003720090
def v1161 : W := 0xfc07fe03fe3ffff4077a13fe36de
def v1162 : W := 0xfc07fe03c000f8f4075201c00048
def v1163 : W := 0xfc07fe003e0000f4067a023a0090
def v1164 : W := 0xfc07fe00fe00c0f4077a00a800c0
def v1165 : W := 0xfc07fe00ce0000f4075a01ca0048
def v1166 : W := 0xfc07fe033000f8f4067202300090
def v1167 : W := 0xfc180003fe0700fe580003569300
def v1168 : W := 0xfc07fe03fffff8f4077a03fedbd8
def v1169 : W := 0xfc07fe03fff8fff4077a83fb68fb
def v1170 : W := 0xfc07fffffe00fff4077ad7fb04fd
def v1171 : W := 0xfc1ffe1ffe07f8fc577e1bfe16dc
def v1172 : W := 0xfc1ffe1ffe00f8fe5f7e4ffa00d8
def v1173 : W := 0xfc1ffe1c000000fe5e564c000000
def v1174 : W := 0xfc1ffe03fe07f8fe5f7a03fe93d8
def v1175 : W := 0xfce7fe00000000fdf6d728000000
def v1176 : W := 0xff07fee3ffc0f8f60f7ac7fb81f9
def v1177 : W := 0xfcffff1ffe00f8fcd7ff0bfa00d8
def v1178 : W := 0xfce7fe03fe38f8fcd7ff0bfe32da
def v1179 : W := 0xfce7fe03fe38f8f5a7fb23fa68da
def v1180 : W := 0xfce7ff03fe38fff487fb03fa20da
def v1181 : W := 0xfcffff1c000000fcd6d708000000
def v1182 : W := 0xfcf9ff1ffe3fc7fcd1ad1bfe36c6
def v1183 : W := 0xfcffff1cfe3fc7fcd7ff18ac36c6
def v1184 : W := 0xff07fee3ffc0f8f5277aa3fb48f9
def v1185 : W := 0xff1e31ffffc7fff60c30d77385b5
def v1186 : W := 0xff07ffe3ffc0fff4077a83fb00f9
def v1187 : W := 0xffe7c1e3fff8fff5a3c1a3d3686b
def v1188 : W := 0xffe7ffe3c1f8fff5a7d3a1c1686b
def v1189 : W := 0xffe7ffe0000000f5a6d320000000
def v1190 : W := 0xffe7ffe3fe00f8f5a7fb23fa00d8
def v1191 : W := 0xfff801e3ffff07fff881a357fb23
def v1192 : W := 0xfff8011fffff07fff8851b56ff06
def v1193 : W := 0xfff801fc000000fff8856c000000
def v1194 : W := 0xfff9c003ffff00fffbc123d6fb4a
def v1195 : W := 0xfce7fe03fe00f8fdf7ff2bfa00d8
def v1196 : W := 0xfff9ce03ffff00fff98d0bdefb42
def v1197 : W := 0xfff9ce00000000fffac728000000
def v1198 : W := 0xfff9ff1cfe3fc7fff9ad18ac36c6
def v1199 : W := 0xfff9ff1c000000fff88508000000
def v1200 : W := 0xffffc1e3c1f8fffffbc1a1c1686b
def v1201 : W := 0xffffc1e0000000fffac120000000
def v1202 : W := 0xfffff1fffffffffffff1f7f7ffff
def v1203 : W := 0xfffffffc3e0000fffeff6e3a0090
def v1204 : W := 0xfffffffc0000c7ffffff7ca824c6
def v1205 : W := 0xffffffe3fffffffffffba3fffbfb
def v1206 : W := 0xfffffffc01c707fffed7fc018525
def v1207 : W := 0xfffffffc0000ffffffd7ec81206b
def v1208 : W := 0xfffffffc0000fffffef7fc2104b5
def v1209 : W := 0xfffffffc0000f8ffffff6ca800d8
def v1210 : W := 0xfffffffc003f07fffed77c043606
def v1211 : W := 0xfffffffc300700fffef77e308594
def v1212 : W := 0xfffffffc01f807fffed7ec016823
def v1213 : W := 0xfffffffc3007c7fffef77c200484
def v1214 : W := 0xfffffffcce0000ffffdf6dca0048
def v1215 : W := 0xfffffffcc03800ffffd76dc0684a
def v1216 : W := 0xfffffffc3e0700fffeff7c2c1684
def v1217 : W := 0xfffffffcc038c7ffffd76c802042
def v1218 : W := 0xfffffffcfe00c0ffffff6ca800c0
def v1219 : W := 0xfffffffcce3800ffffdf6c8c3242
def v1220 : W := 0xffffffff01c038fffed7ed414829
def v1221 : W := 0xffffffff01c0fffffed7ec010021
def v1222 : W := 0xffffffff01c038fffed7ee118131
def v1223 : W := 0xffffffff3000f8fffef76e300090
def v1224 : W := 0xffffff1fffffffffffff1bfeffde
def v1225 : W := 0xfffffffffffffffbfffdfffdffff
def v1226 : W := 0xfffffffffe3fffffffff7ffe36de
def v1227 : W := 0xffffffffc000f8ffffd76dc00048
def v1228 : W := 0xfffffffff1fffffffff7fff1edff
def v1229 : W := 0xfffffffffff8ffffffffeffb68fb
def v1230 : W := 0xffffffffffc7fffffffffffb85fd
def v1231 : W := 0xfffffffffffffffffdbddffffff7
def v1232 : W := 0xfffffffffffffffedfffdfffb7ff
def v1233 : W := 0xfffffffffffffffdf7ffbbff7eff
def v1234 : W := 0xfffffffffffffffffbedbbffffef
def v1235 : W := 0xfffffffffffffffffffffded7eef
def v1236 : W := 0xfffffffffffffffffffffebdb7f7
def v1237 : W := 0xfff9c103ffffc7fff98103d6fb42

def ins6 : List W := [v0, v1, v2, v3, v4, v5]
theorem nd6 : ins6.Nodup := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem rows6 : ∀ j : Fin 112, Nat.testBit (3941133000 * 2 ^ 32 + 3941122176) (∑ i : Fin 6, if (ins6.getD i.val 0)[j.val] then 2^(i : ℕ) else 0) = goal[j.val] := by decide +kernel
def tree_0 : BinaryTree (List W) := .nil
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_0 : everyKey (fun q => !doneTest q) tree_0 = true := by decide +kernel
theorem closed_0 : Closed 0 tree_0 := closed_nil tree_0 ok_tree_0
def tree_1 : BinaryTree (List W) := .nil
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_1 : everyKey (rowOK 0 tree_0) tree_1 = true := by decide +kernel
theorem closed_1 : Closed 1 tree_1 := closed_next 0 (by decide) tree_1 tree_0 closed_0 ok_tree_1
def tree_2 : BinaryTree (List W) := .nil
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_2 : everyKey (rowOK 1 tree_1) tree_2 = true := by decide +kernel
theorem closed_2 : Closed 2 tree_2 := closed_next 1 (by decide) tree_2 tree_1 closed_1 ok_tree_2
def tree_3 : BinaryTree (List W) := (.node [v6,v0,v2,v7] .nil .nil)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_3 : everyKey (rowOK 2 tree_2) tree_3 = true := by decide +kernel
theorem closed_3 : Closed 3 tree_3 := closed_next 2 (by decide) tree_3 tree_2 closed_2 ok_tree_3
def tree_4ll : BinaryTree (List W) := (.node [v8,v1,v9,v4,v5] (.node [v10,v11,v0,v3,v4] (.node [v10,v12,v0,v1,v2] (.node [v13,v2,v14,v3,v4] (.node [v15,v1,v9,v3,v4] (.node [v16,v6,v0,v2,v4] .nil .nil) .nil) (.node [v17,v18,v0,v1,v3] (.node [v19,v20,v1,v2,v3] .nil .nil) .nil)) (.node [v10,v21,v0,v2,v3] (.node [v10,v22,v0,v1,v4] (.node [v10,v23,v0,v1,v3] .nil .nil) .nil) (.node [v10,v6,v0,v2,v4] .nil .nil))) (.node [v24,v1,v9,v3,v5] (.node [v10,v1,v9,v3,v4] (.node [v10,v25,v1,v2,v3] (.node [v10,v26,v1,v2,v4] .nil .nil) .nil) (.node [v10,v2,v14,v3,v4] .nil .nil)) (.node [v27,v2,v14,v4,v5] (.node [v28,v0,v1,v2,v3] (.node [v29,v2,v14,v3,v5] .nil .nil) .nil) (.node [v30,v31,v0,v1,v2] .nil .nil)))) (.node [v32,v0,v1,v33,v34] (.node [v12,v0,v1,v2,v35] (.node [v31,v0,v1,v2,v4] (.node [v36,v0,v1,v2,v4] (.node [v37,v2,v14,v4,v5] .nil .nil) .nil) (.node [v12,v38,v0,v1,v2] (.node [v31,v0,v1,v2,v39] .nil .nil) .nil)) (.node [v12,v0,v1,v2,v40] (.node [v12,v0,v1,v2,v41] (.node [v12,v0,v1,v2,v5] .nil .nil) .nil) (.node [v12,v0,v1,v2,v34] .nil .nil))) (.node [v42,v0,v1,v3,v4] (.node [v43,v21,v0,v3,v5] (.node [v44,v23,v0,v1,v5] (.node [v45,v46,v47,v4,v5] .nil .nil) .nil) (.node [v48,v14,v3,v4,v5] .nil .nil)) (.node [v49,v0,v1,v3,v50] (.node [v49,v0,v1,v3,v4] (.node [v49,v0,v1,v51,v3] .nil .nil) .nil) (.node [v23,v52,v0,v1,v3] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4ll : everyKey (rowOK 3 tree_3) tree_4ll = true := by decide +kernel
def tree_4lr : BinaryTree (List W) := (.node [v21,v53,v0,v2,v3] (.node [v54,v55,v56,v4,v5] (.node [v57,v0,v1,v2,v3] (.node [v23,v0,v1,v3,v58] (.node [v23,v0,v1,v3,v59] (.node [v23,v0,v1,v3,v5] .nil .nil) .nil) (.node [v23,v0,v1,v33,v5] (.node [v23,v0,v1,v3,v34] .nil .nil) .nil)) (.node [v22,v0,v1,v4,v34] (.node [v22,v0,v1,v4,v5] (.node [v22,v0,v60,v4,v5] .nil .nil) .nil) (.node [v22,v0,v61,v4,v5] .nil .nil))) (.node [v62,v0,v63,v3,v34] (.node [v64,v65,v0,v2,v3] (.node [v66,v21,v0,v2,v5] (.node [v67,v65,v0,v2,v4] .nil .nil) .nil) (.node [v68,v9,v3,v4,v5] .nil .nil)) (.node [v65,v0,v2,v3,v69] (.node [v65,v0,v2,v3,v4] (.node [v70,v0,v2,v3,v4] .nil .nil) .nil) (.node [v65,v0,v2,v71,v4] .nil .nil)))) (.node [v6,v0,v2,v4,v5] (.node [v21,v0,v2,v3,v72] (.node [v21,v0,v2,v3,v5] (.node [v21,v0,v63,v3,v5] (.node [v21,v0,v73,v2,v3] .nil .nil) .nil) (.node [v21,v0,v2,v3,v74] .nil .nil)) (.node [v6,v0,v75,v4,v5] (.node [v21,v0,v2,v76,v5] (.node [v21,v0,v2,v3,v34] .nil .nil) .nil) (.node [v6,v0,v2,v77,v4] .nil .nil))) (.node [v11,v0,v3,v4,v34] (.node [v11,v0,v78,v4,v5] (.node [v6,v0,v79,v4,v5] (.node [v6,v0,v2,v4,v34] .nil .nil) .nil) (.node [v11,v0,v3,v4,v5] .nil .nil)) (.node [v80,v25,v1,v2,v5] (.node [v81,v82,v1,v2,v4] (.node [v11,v0,v83,v4,v5] .nil .nil) .nil) (.node [v84,v1,v2,v3,v85] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4lr : everyKey (rowOK 3 tree_3) tree_4lr = true := by decide +kernel
def tree_4l : BinaryTree (List W) := .node [v23,v0,v1,v86,v3] tree_4ll tree_4lr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4l : everyKey (rowOK 3 tree_3) tree_4l = true := by
  change (_ && everyKey _ tree_4ll && everyKey _ tree_4lr) = true
  rw [ok_tree_4ll, ok_tree_4lr]
  decide +kernel
def tree_4rl : BinaryTree (List W) := (.node [v0,v1,v87,v3,v34] (.node [v0,v88,v3,v4,v5] (.node [v0,v89,v90,v3,v34] (.node [v91,v1,v2,v3,v34] (.node [v92,v89,v3,v4,v5] (.node [v93,v0,v3,v4,v5] .nil .nil) .nil) (.node [v0,v89,v1,v33,v34] (.node [v0,v94,v2,v4,v5] .nil .nil) .nil)) (.node [v0,v95,v1,v2,v4] (.node [v0,v96,v1,v3,v34] (.node [v0,v97,v1,v2,v3] .nil .nil) .nil) (.node [v0,v98,v1,v2,v5] .nil .nil))) (.node [v0,v1,v99,v3,v50] (.node [v0,v100,v63,v3,v34] (.node [v0,v101,v2,v3,v4] (.node [v0,v102,v2,v103,v7] .nil .nil) .nil) (.node [v0,v1,v104,v2,v3] .nil .nil)) (.node [v0,v1,v105,v3,v34] (.node [v0,v1,v106,v3,v34] (.node [v0,v1,v107,v3,v4] .nil .nil) .nil) (.node [v0,v1,v63,v3,v34] .nil .nil)))) (.node [v0,v1,v2,v3,v108] (.node [v0,v1,v2,v3,v109] (.node [v0,v1,v110,v3,v34] (.node [v0,v1,v111,v112,v34] (.node [v0,v1,v113,v3,v34] .nil .nil) .nil) (.node [v0,v1,v2,v114,v4] .nil .nil)) (.node [v0,v1,v2,v3,v7] (.node [v0,v1,v2,v3,v115] (.node [v0,v1,v2,v3,v116] .nil .nil) .nil) (.node [v0,v1,v2,v3,v117] .nil .nil))) (.node [v0,v1,v2,v71,v39] (.node [v0,v1,v2,v118,v34] (.node [v0,v1,v2,v119,v39] (.node [v0,v1,v2,v120,v121] .nil .nil) .nil) (.node [v0,v1,v2,v122,v34] .nil .nil)) (.node [v0,v1,v2,v123,v34] (.node [v0,v1,v2,v124,v121] (.node [v0,v1,v2,v71,v7] .nil .nil) .nil) (.node [v0,v1,v2,v33,v125] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4rl : everyKey (rowOK 3 tree_3) tree_4rl = true := by decide +kernel
def tree_4rr : BinaryTree (List W) := (.node [v25,v1,v2,v126,v5] (.node [v127,v26,v1,v2,v4] (.node [v0,v61,v2,v121,v34] (.node [v0,v1,v79,v121,v34] (.node [v0,v1,v2,v128,v34] (.node [v0,v1,v2,v129,v34] .nil .nil) .nil) (.node [v0,v130,v2,v3,v69] (.node [v0,v131,v2,v3,v132] .nil .nil) .nil)) (.node [v133,v25,v1,v2,v3] (.node [v134,v1,v2,v3,v4] (.node [v0,v2,v135,v3,v34] .nil .nil) .nil) (.node [v136,v26,v1,v2,v5] .nil .nil))) (.node [v25,v137,v1,v2,v3] (.node [v26,v1,v2,v4,v34] (.node [v26,v1,v2,v4,v138] (.node [v26,v1,v2,v4,v5] .nil .nil) .nil) (.node [v26,v1,v2,v139,v5] .nil .nil)) (.node [v25,v1,v2,v3,v140] (.node [v25,v1,v2,v3,v125] (.node [v25,v1,v2,v3,v5] .nil .nil) .nil) (.node [v25,v1,v2,v3,v34] .nil .nil)))) (.node [v1,v9,v3,v4,v34] (.node [v55,v9,v3,v4,v5] (.node [v82,v1,v2,v141,v4] (.node [v82,v1,v2,v3,v85] (.node [v82,v1,v2,v3,v4] .nil .nil) .nil) (.node [v142,v1,v2,v3,v4] .nil .nil)) (.node [v1,v9,v3,v4,v143] (.node [v1,v9,v3,v144,v5] (.node [v1,v9,v56,v4,v5] .nil .nil) .nil) (.node [v1,v9,v3,v4,v5] .nil .nil))) (.node [v2,v14,v3,v145,v5] (.node [v2,v146,v14,v4,v5] (.node [v2,v147,v14,v4,v5] (.node [v46,v14,v3,v4,v5] .nil .nil) .nil) (.node [v2,v14,v47,v4,v5] .nil .nil)) (.node [v2,v14,v3,v4,v34] (.node [v2,v14,v3,v4,v5] (.node [v2,v14,v3,v4,v148] .nil .nil) .nil) (.node [v2,v14,v149,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4rr : everyKey (rowOK 3 tree_3) tree_4rr = true := by decide +kernel
def tree_4r : BinaryTree (List W) := .node [v0,v1,v2,v33,v34] tree_4rl tree_4rr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4r : everyKey (rowOK 3 tree_3) tree_4r = true := by
  change (_ && everyKey _ tree_4rl && everyKey _ tree_4rr) = true
  rw [ok_tree_4rl, ok_tree_4rr]
  decide +kernel
def tree_4 : BinaryTree (List W) := .node [v150,v82,v1,v2,v3] tree_4l tree_4r
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4 : everyKey (rowOK 3 tree_3) tree_4 = true := by
  change (_ && everyKey _ tree_4l && everyKey _ tree_4r) = true
  rw [ok_tree_4l, ok_tree_4r]
  decide +kernel
theorem closed_4 : Closed 4 tree_4 := closed_next 3 (by decide) tree_4 tree_3 closed_3 ok_tree_4
def tree_5lllll : BinaryTree (List W) := (.node [v151,v152,v1,v2,v3,v4] (.node [v151,v150,v153,v1,v2,v3] (.node [v154,v24,v0,v1,v2,v3] (.node [v155,v62,v0,v2,v3,v4] (.node [v156,v157,v0,v1,v2,v4] (.node [v158,v159,v1,v2,v3,v4] .nil .nil) .nil) (.node [v160,v0,v1,v2,v3,v4] (.node [v161,v162,v0,v1,v3,v4] .nil .nil) .nil)) (.node [v163,v0,v1,v2,v3,v4] (.node [v163,v29,v0,v1,v2,v3] (.node [v154,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v151,v81,v153,v1,v2,v4] .nil .nil))) (.node [v151,v164,v1,v2,v3,v4] (.node [v151,v0,v1,v2,v141,v4] (.node [v151,v0,v1,v2,v3,v69] (.node [v151,v0,v1,v2,v3,v85] .nil .nil) .nil) (.node [v151,v165,v1,v2,v3,v4] (.node [v151,v0,v1,v2,v71,v4] .nil .nil) .nil)) (.node [v151,v153,v1,v2,v141,v4] (.node [v151,v153,v1,v2,v3,v85] (.node [v151,v153,v1,v2,v3,v4] .nil .nil) .nil) (.node [v151,v82,v1,v2,v3,v4] .nil .nil)))) (.node [v166,v0,v167,v2,v3,v4] (.node [v166,v168,v0,v2,v3,v4] (.node [v169,v0,v1,v2,v3,v4] (.node [v170,v0,v1,v2,v3,v4] (.node [v151,v159,v1,v2,v3,v4] .nil .nil) .nil) (.node [v171,v0,v1,v2,v3,v4] (.node [v172,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v166,v0,v1,v2,v3,v39] (.node [v166,v65,v0,v2,v3,v4] (.node [v166,v62,v0,v2,v3,v4] .nil .nil) .nil) (.node [v166,v0,v173,v2,v3,v4] .nil .nil))) (.node [v174,v162,v0,v1,v3,v4] (.node [v174,v175,v0,v1,v51,v3] (.node [v176,v0,v1,v2,v3,v4] (.node [v177,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v174,v175,v0,v1,v3,v50] (.node [v174,v175,v0,v1,v3,v4] .nil .nil) .nil)) (.node [v174,v0,v1,v178,v3,v4] (.node [v174,v0,v1,v2,v3,v50] (.node [v174,v49,v0,v1,v3,v4] .nil .nil) .nil) (.node [v179,v0,v1,v2,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lllll : everyKey (rowOK 4 tree_4) tree_5lllll = true := by decide +kernel
def tree_5llllr : BinaryTree (List W) := (.node [v15,v24,v0,v1,v2,v3] (.node [v16,v0,v102,v2,v103,v4] (.node [v180,v0,v1,v2,v181,v4] (.node [v180,v0,v182,v1,v2,v4] (.node [v180,v31,v0,v1,v2,v4] (.node [v180,v157,v0,v1,v2,v4] .nil .nil) .nil) (.node [v180,v0,v1,v2,v3,v69] (.node [v180,v0,v1,v183,v2,v4] .nil .nil) .nil)) (.node [v184,v0,v1,v2,v3,v4] (.node [v180,v0,v1,v2,v71,v4] (.node [v180,v0,v1,v2,v77,v4] .nil .nil) .nil) (.node [v185,v0,v1,v2,v3,v4] .nil .nil))) (.node [v186,v0,v1,v73,v2,v3] (.node [v186,v28,v0,v1,v2,v3] (.node [v186,v10,v0,v1,v2,v3] (.node [v16,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v186,v0,v137,v1,v2,v3] (.node [v186,v52,v0,v1,v2,v3] .nil .nil) .nil)) (.node [v186,v0,v1,v2,v33,v5] (.node [v186,v0,v1,v2,v3,v35] (.node [v186,v0,v1,v63,v3,v5] .nil .nil) .nil) (.node [v187,v0,v1,v2,v3,v4] .nil .nil)))) (.node [v13,v48,v0,v1,v3,v4] (.node [v15,v0,v1,v2,v3,v144] (.node [v15,v68,v0,v2,v3,v4] (.node [v15,v54,v1,v3,v4,v188] (.node [v15,v8,v0,v1,v2,v4] .nil .nil) .nil) (.node [v15,v0,v1,v2,v56,v4] (.node [v15,v0,v55,v2,v3,v4] .nil .nil) .nil)) (.node [v13,v37,v0,v1,v2,v4] (.node [v13,v29,v0,v1,v2,v3] (.node [v15,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v13,v45,v2,v3,v4,v189] .nil .nil))) (.node [v190,v0,v1,v2,v3,v4] (.node [v13,v0,v1,v2,v3,v145] (.node [v13,v0,v1,v2,v47,v4] (.node [v13,v0,v1,v46,v3,v4] .nil .nil) .nil) (.node [v13,v0,v1,v2,v3,v4] .nil .nil)) (.node [v191,v0,v1,v2,v3,v4] (.node [v192,v0,v1,v2,v3,v4] (.node [v193,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v194,v0,v1,v2,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llllr : everyKey (rowOK 4 tree_4) tree_5llllr = true := by decide +kernel
def tree_5llll : BinaryTree (List W) := .node [v180,v195,v0,v1,v2,v4] tree_5lllll tree_5llllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llll : everyKey (rowOK 4 tree_4) tree_5llll = true := by
  change (_ && everyKey _ tree_5lllll && everyKey _ tree_5llllr) = true
  rw [ok_tree_5lllll, ok_tree_5llllr]
  decide +kernel
def tree_5lllrl : BinaryTree (List W) := (.node [v19,v0,v1,v2,v3,v140] (.node [v196,v0,v197,v2,v3,v4] (.node [v198,v0,v1,v2,v3,v34] (.node [v199,v0,v1,v2,v3,v34] (.node [v200,v0,v1,v2,v3,v34] (.node [v201,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v198,v0,v1,v2,v3,v39] (.node [v198,v0,v1,v2,v202,v4] .nil .nil) .nil)) (.node [v203,v0,v1,v2,v3,v34] (.node [v204,v0,v1,v2,v3,v34] (.node [v205,v0,v1,v99,v3,v4] .nil .nil) .nil) (.node [v206,v0,v1,v2,v3,v34] .nil .nil))) (.node [v19,v10,v207,v1,v2,v3] (.node [v208,v0,v1,v2,v3,v85] (.node [v196,v0,v1,v2,v3,v34] (.node [v196,v0,v1,v2,v3,v69] .nil .nil) .nil) (.node [v208,v209,v1,v2,v3,v4] (.node [v208,v0,v1,v2,v3,v34] .nil .nil) .nil)) (.node [v19,v210,v1,v2,v3,v34] (.node [v19,v211,v1,v2,v3,v34] (.node [v19,v80,v207,v1,v2,v5] .nil .nil) .nil) (.node [v19,v0,v1,v2,v3,v41] .nil .nil)))) (.node [v19,v207,v1,v2,v3,v140] (.node [v19,v0,v1,v2,v33,v5] (.node [v19,v0,v1,v2,v3,v34] (.node [v19,v0,v1,v2,v3,v58] (.node [v19,v0,v1,v2,v3,v72] .nil .nil) .nil) (.node [v19,v0,v1,v2,v76,v5] (.node [v19,v0,v1,v2,v126,v5] .nil .nil) .nil)) (.node [v19,v212,v1,v2,v3,v5] (.node [v19,v213,v1,v2,v3,v5] (.node [v19,v133,v207,v1,v2,v3] .nil .nil) .nil) (.node [v19,v207,v1,v2,v3,v5] .nil .nil))) (.node [v19,v159,v1,v2,v3,v34] (.node [v19,v25,v1,v2,v3,v5] (.node [v19,v207,v1,v2,v126,v5] (.node [v19,v207,v1,v2,v3,v34] .nil .nil) .nil) (.node [v19,v159,v1,v2,v3,v5] (.node [v19,v214,v1,v2,v3,v5] .nil .nil) .nil)) (.node [v215,v0,v1,v2,v3,v34] (.node [v216,v0,v1,v2,v3,v5] (.node [v217,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v218,v0,v1,v2,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lllrl : everyKey (rowOK 4 tree_4) tree_5lllrl = true := by decide +kernel
def tree_5lllrr : BinaryTree (List W) := (.node [v17,v23,v0,v1,v3,v5] (.node [v219,v0,v220,v2,v3,v5] (.node [v219,v221,v0,v73,v2,v3] (.node [v222,v84,v1,v2,v3,v4] (.node [v223,v0,v1,v2,v3,v5] (.node [v224,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v219,v10,v221,v0,v2,v3] (.node [v225,v0,v130,v2,v3,v4] .nil .nil) .nil)) (.node [v219,v221,v0,v2,v3,v34] (.node [v219,v221,v0,v2,v3,v74] (.node [v219,v221,v0,v2,v3,v5] .nil .nil) .nil) (.node [v219,v21,v0,v2,v3,v5] .nil .nil))) (.node [v17,v226,v0,v1,v3,v5] (.node [v227,v0,v1,v228,v3,v4] (.node [v227,v0,v1,v2,v3,v34] (.node [v227,v0,v1,v2,v3,v50] .nil .nil) .nil) (.node [v17,v226,v0,v1,v86,v3] (.node [v17,v10,v226,v0,v1,v3] .nil .nil) .nil)) (.node [v17,v162,v0,v1,v3,v5] (.node [v17,v226,v0,v1,v3,v34] (.node [v17,v226,v0,v1,v3,v59] .nil .nil) .nil) (.node [v17,v162,v0,v1,v3,v34] .nil .nil)))) (.node [v229,v10,v230,v0,v1,v2] (.node [v17,v0,v1,v231,v3,v5] (.node [v17,v0,v1,v2,v3,v59] (.node [v17,v0,v1,v232,v3,v34] (.node [v17,v0,v1,v233,v3,v34] .nil .nil) .nil) (.node [v17,v0,v1,v2,v3,v34] (.node [v17,v0,v1,v2,v3,v125] .nil .nil) .nil)) (.node [v234,v0,v1,v2,v3,v34] (.node [v235,v0,v1,v2,v3,v34] (.node [v236,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v237,v0,v1,v2,v119,v4] .nil .nil))) (.node [v229,v12,v0,v1,v2,v5] (.node [v229,v230,v0,v1,v2,v41] (.node [v229,v230,v0,v1,v2,v5] (.node [v229,v230,v0,v1,v2,v35] .nil .nil) .nil) (.node [v229,v230,v0,v1,v2,v34] .nil .nil)) (.node [v229,v0,v1,v2,v238,v5] (.node [v229,v0,v1,v239,v2,v5] (.node [v229,v0,v240,v1,v2,v5] .nil .nil) .nil) (.node [v229,v0,v1,v79,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lllrr : everyKey (rowOK 4 tree_4) tree_5lllrr = true := by decide +kernel
def tree_5lllr : BinaryTree (List W) := .node [v218,v0,v1,v2,v3,v139] tree_5lllrl tree_5lllrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lllr : everyKey (rowOK 4 tree_4) tree_5lllr = true := by
  change (_ && everyKey _ tree_5lllrl && everyKey _ tree_5lllrr) = true
  rw [ok_tree_5lllrl, ok_tree_5lllrr]
  decide +kernel
def tree_5lll : BinaryTree (List W) := .node [v241,v0,v1,v2,v3,v4] tree_5llll tree_5lllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lll : everyKey (rowOK 4 tree_4) tree_5lll = true := by
  change (_ && everyKey _ tree_5llll && everyKey _ tree_5lllr) = true
  rw [ok_tree_5llll, ok_tree_5lllr]
  decide +kernel
def tree_5llrll : BinaryTree (List W) := (.node [v10,v242,v243,v1,v3,v4] (.node [v10,v244,v245,v1,v2,v4] (.node [v246,v29,v0,v1,v2,v3] (.node [v247,v0,v1,v2,v3,v4] (.node [v248,v0,v1,v2,v3,v34] (.node [v249,v0,v1,v2,v3,v34] .nil .nil) .nil) (.node [v250,v0,v1,v2,v3,v4] (.node [v250,v24,v0,v1,v2,v3] .nil .nil) .nil)) (.node [v10,v29,v0,v1,v2,v3] (.node [v10,v24,v0,v1,v2,v3] (.node [v246,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v10,v28,v0,v1,v2,v3] .nil .nil))) (.node [v10,v32,v251,v0,v3,v4] (.node [v10,v30,v0,v1,v2,v3] (.node [v10,v252,v253,v0,v1,v4] (.node [v10,v254,v255,v0,v2,v4] .nil .nil) .nil) (.node [v10,v37,v0,v1,v2,v4] (.node [v10,v8,v0,v1,v2,v4] .nil .nil) .nil)) (.node [v10,v256,v0,v1,v2,v3] (.node [v10,v44,v0,v1,v2,v4] (.node [v10,v45,v2,v3,v4,v189] .nil .nil) .nil) (.node [v10,v43,v0,v1,v3,v4] .nil .nil)))) (.node [v10,v211,v1,v2,v3,v257] (.node [v10,v258,v259,v2,v3,v4] (.node [v10,v67,v0,v1,v2,v4] (.node [v10,v54,v1,v3,v4,v188] (.node [v10,v48,v0,v1,v3,v4] .nil .nil) .nil) (.node [v10,v64,v0,v1,v2,v3] (.node [v10,v66,v0,v1,v2,v4] .nil .nil) .nil)) (.node [v10,v81,v0,v1,v2,v4] (.node [v10,v260,v1,v2,v261,v4] (.node [v10,v68,v0,v2,v3,v4] .nil .nil) .nil) (.node [v10,v80,v0,v1,v2,v4] .nil .nil))) (.node [v10,v0,v75,v1,v3,v4] (.node [v10,v0,v262,v1,v2,v3] (.node [v10,v0,v136,v1,v2,v3] (.node [v10,v150,v0,v1,v2,v3] .nil .nil) .nil) (.node [v10,v0,v60,v2,v3,v4] (.node [v10,v0,v89,v263,v3,v4] .nil .nil) .nil)) (.node [v10,v0,v264,v1,v2,v3] (.node [v10,v0,v265,v2,v3,v132] (.node [v10,v0,v102,v2,v103,v4] .nil .nil) .nil) (.node [v10,v0,v55,v2,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrll : everyKey (rowOK 4 tree_4) tree_5llrll = true := by decide +kernel
def tree_5llrlr : BinaryTree (List W) := (.node [v10,v0,v1,v2,v3,v139] (.node [v10,v0,v1,v2,v266,v4] (.node [v10,v0,v1,v46,v3,v4] (.node [v10,v0,v1,v106,v3,v4] (.node [v10,v0,v1,v51,v2,v3] (.node [v10,v0,v1,v233,v3,v267] .nil .nil) .nil) (.node [v10,v0,v1,v87,v3,v4] (.node [v10,v0,v1,v63,v3,v4] .nil .nil) .nil)) (.node [v10,v0,v1,v2,v268,v121] (.node [v10,v0,v1,v2,v78,v4] (.node [v10,v0,v1,v2,v146,v4] .nil .nil) .nil) (.node [v10,v0,v1,v2,v269,v3] .nil .nil))) (.node [v10,v0,v1,v2,v3,v4] (.node [v10,v0,v1,v2,v47,v4] (.node [v10,v0,v1,v2,v56,v4] (.node [v10,v0,v1,v2,v270,v4] .nil .nil) .nil) (.node [v10,v0,v1,v2,v3,v145] (.node [v10,v0,v1,v2,v3,v144] .nil .nil) .nil)) (.node [v10,v0,v1,v2,v3,v271] (.node [v10,v0,v1,v2,v3,v50] (.node [v10,v0,v1,v2,v3,v272] .nil .nil) .nil) (.node [v10,v0,v1,v2,v3,v273] .nil .nil)))) (.node [v10,v0,v1,v2,v141,v4] (.node [v10,v0,v1,v2,v274,v4] (.node [v10,v0,v1,v2,v3,v275] (.node [v10,v0,v1,v2,v3,v69] (.node [v10,v0,v1,v2,v3,v85] .nil .nil) .nil) (.node [v10,v0,v1,v2,v3,v34] (.node [v10,v0,v1,v2,v3,v39] .nil .nil) .nil)) (.node [v10,v0,v1,v2,v149,v4] (.node [v10,v0,v1,v2,v83,v4] (.node [v10,v0,v1,v2,v276,v4] .nil .nil) .nil) (.node [v10,v0,v1,v2,v126,v4] .nil .nil))) (.node [v10,v0,v1,v277,v3,v4] (.node [v10,v0,v1,v2,v33,v4] (.node [v10,v0,v1,v2,v71,v4] (.node [v10,v0,v1,v2,v76,v4] .nil .nil) .nil) (.node [v10,v0,v1,v278,v3,v4] .nil .nil)) (.node [v279,v0,v1,v2,v3,v145] (.node [v10,v0,v61,v2,v3,v4] (.node [v10,v0,v1,v79,v3,v4] .nil .nil) .nil) (.node [v279,v0,v1,v2,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrlr : everyKey (rowOK 4 tree_4) tree_5llrlr = true := by decide +kernel
def tree_5llrl : BinaryTree (List W) := .node [v10,v0,v1,v280,v112,v4] tree_5llrll tree_5llrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrl : everyKey (rowOK 4 tree_4) tree_5llrl = true := by
  change (_ && everyKey _ tree_5llrll && everyKey _ tree_5llrlr) = true
  rw [ok_tree_5llrll, ok_tree_5llrlr]
  decide +kernel
def tree_5llrrl : BinaryTree (List W) := (.node [v281,v0,v1,v2,v3,v34] (.node [v24,v0,v1,v2,v3,v143] (.node [v24,v8,v0,v1,v2,v5] (.node [v282,v0,v1,v2,v3,v34] (.node [v283,v0,v1,v2,v3,v4] (.node [v284,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v285,v0,v1,v2,v3,v5] (.node [v286,v0,v1,v2,v3,v34] .nil .nil) .nil)) (.node [v24,v0,v55,v2,v3,v5] (.node [v24,v68,v0,v2,v3,v5] (.node [v24,v54,v1,v3,v5,v188] .nil .nil) .nil) (.node [v24,v0,v1,v2,v56,v5] .nil .nil))) (.node [v29,v0,v1,v46,v3,v5] (.node [v29,v37,v0,v1,v2,v5] (.node [v24,v0,v1,v2,v3,v34] (.node [v24,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v29,v48,v0,v1,v3,v5] (.node [v29,v45,v2,v3,v5,v189] .nil .nil) .nil)) (.node [v29,v0,v1,v2,v3,v5] (.node [v29,v0,v1,v2,v3,v148] (.node [v29,v0,v1,v2,v47,v5] .nil .nil) .nil) (.node [v29,v0,v1,v2,v3,v34] .nil .nil)))) (.node [v28,v0,v1,v2,v3,v5] (.node [v287,v0,v1,v2,v3,v5] (.node [v288,v0,v1,v2,v3,v5] (.node [v289,v0,v1,v2,v3,v5] (.node [v290,v0,v1,v2,v3,v34] .nil .nil) .nil) (.node [v291,v0,v1,v2,v3,v5] (.node [v292,v0,v1,v2,v3,v5] .nil .nil) .nil)) (.node [v28,v0,v1,v2,v3,v293] (.node [v28,v0,v1,v2,v3] (.node [v294,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v28,v0,v1,v2,v3,v4] .nil .nil))) (.node [v295,v0,v1,v2,v3,v4] (.node [v296,v0,v1,v2,v3,v34] (.node [v297,v0,v1,v2,v3,v4] (.node [v28,v0,v1,v2,v3,v34] .nil .nil) .nil) (.node [v298,v0,v1,v2,v3,v5] (.node [v298,v0,v1,v2,v3,v77] .nil .nil) .nil)) (.node [v244,v0,v1,v2,v4,v138] (.node [v299,v0,v1,v2,v3,v5] (.node [v300,v0,v1,v2,v3,v34] .nil .nil) .nil) (.node [v244,v0,v1,v2,v139,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrrl : everyKey (rowOK 4 tree_4) tree_5llrrl = true := by decide +kernel
def tree_5llrrr : BinaryTree (List W) := (.node [v254,v255,v0,v2,v4,v34] (.node [v244,v152,v1,v2,v4,v5] (.node [v244,v245,v1,v2,v4,v138] (.node [v244,v301,v1,v2,v4,v5] (.node [v244,v127,v245,v1,v2,v4] (.node [v244,v136,v245,v1,v2,v5] .nil .nil) .nil) (.node [v244,v245,v1,v2,v4,v5] (.node [v244,v302,v1,v2,v4,v5] .nil .nil) .nil)) (.node [v244,v26,v1,v2,v4,v5] (.node [v244,v245,v1,v2,v139,v5] (.node [v244,v245,v1,v2,v4,v34] .nil .nil) .nil) (.node [v244,v214,v1,v2,v4,v5] .nil .nil))) (.node [v303,v0,v1,v2,v121,v5] (.node [v304,v0,v1,v2,v4,v305] (.node [v306,v0,v1,v2,v4,v5] (.node [v307,v0,v1,v2,v4,v5] .nil .nil) .nil) (.node [v308,v0,v1,v2,v4,v5] (.node [v309,v0,v1,v2,v4,v5] .nil .nil) .nil)) (.node [v254,v255,v0,v75,v4,v5] (.node [v310,v0,v1,v2,v3,v4] (.node [v311,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v254,v255,v0,v2,v4,v5] .nil .nil)))) (.node [v252,v253,v0,v1,v4,v34] (.node [v312,v0,v1,v2,v3,v4] (.node [v254,v313,v0,v2,v4,v5] (.node [v254,v6,v0,v2,v4,v5] (.node [v254,v255,v0,v79,v4,v5] .nil .nil) .nil) (.node [v254,v0,v314,v2,v4,v5] (.node [v254,v0,v75,v3,v4,v5] .nil .nil) .nil)) (.node [v252,v253,v0,v60,v4,v5] (.node [v315,v0,v1,v2,v3,v5] (.node [v316,v0,v1,v2,v3,v34] .nil .nil) .nil) (.node [v252,v253,v0,v1,v4,v5] .nil .nil))) (.node [v252,v0,v89,v103,v4,v5] (.node [v252,v22,v0,v1,v4,v5] (.node [v252,v317,v0,v1,v4,v5] (.node [v252,v253,v0,v61,v4,v5] .nil .nil) .nil) (.node [v252,v313,v0,v1,v4,v5] .nil .nil)) (.node [v252,v0,v1,v78,v4,v5] (.node [v252,v0,v1,v318,v4,v5] (.node [v252,v0,v60,v3,v4,v5] .nil .nil) .nil) (.node [v252,v0,v1,v79,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrrr : everyKey (rowOK 4 tree_4) tree_5llrrr = true := by decide +kernel
def tree_5llrr : BinaryTree (List W) := .node [v244,v0,v1,v2,v121,v34] tree_5llrrl tree_5llrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrr : everyKey (rowOK 4 tree_4) tree_5llrr = true := by
  change (_ && everyKey _ tree_5llrrl && everyKey _ tree_5llrrr) = true
  rw [ok_tree_5llrrl, ok_tree_5llrrr]
  decide +kernel
def tree_5llr : BinaryTree (List W) := .node [v284,v0,v1,v2,v3,v144] tree_5llrl tree_5llrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llr : everyKey (rowOK 4 tree_4) tree_5llr = true := by
  change (_ && everyKey _ tree_5llrl && everyKey _ tree_5llrr) = true
  rw [ok_tree_5llrl, ok_tree_5llrr]
  decide +kernel
def tree_5ll : BinaryTree (List W) := .node [v229,v0,v61,v2,v4,v5] tree_5lll tree_5llr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5ll : everyKey (rowOK 4 tree_4) tree_5ll = true := by
  change (_ && everyKey _ tree_5lll && everyKey _ tree_5llr) = true
  rw [ok_tree_5lll, ok_tree_5llr]
  decide +kernel
def tree_5lrlll : BinaryTree (List W) := (.node [v319,v0,v89,v3,v4,v5] (.node [v230,v0,v1,v2,v121,v34] (.node [v230,v0,v1,v2,v320,v5] (.node [v321,v0,v1,v2,v3,v34] (.node [v322,v0,v1,v2,v3,v4] (.node [v323,v0,v1,v2,v4,v5] .nil .nil) .nil) (.node [v230,v0,v324,v1,v2,v5] (.node [v230,v12,v0,v1,v2,v5] .nil .nil) .nil)) (.node [v230,v0,v1,v2,v3,v40] (.node [v230,v0,v1,v2,v3,v125] (.node [v230,v0,v1,v2,v3,v120] .nil .nil) .nil) (.node [v230,v0,v1,v2,v3,v34] .nil .nil))) (.node [v195,v31,v0,v1,v2,v4] (.node [v30,v0,v1,v2,v3,v35] (.node [v30,v0,v1,v2,v325,v305] (.node [v326,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v30,v0,v1,v2,v3,v34] (.node [v30,v0,v1,v2,v3,v5] .nil .nil) .nil)) (.node [v195,v0,v1,v2,v3,v39] (.node [v195,v0,v1,v2,v202,v4] (.node [v195,v0,v327,v1,v2,v4] .nil .nil) .nil) (.node [v157,v0,v1,v2,v121,v34] .nil .nil)))) (.node [v37,v0,v1,v46,v4,v5] (.node [v8,v0,v1,v2,v4,v143] (.node [v8,v68,v0,v2,v4,v5] (.node [v8,v54,v1,v4,v5,v188] (.node [v328,v0,v1,v2,v4,v5] .nil .nil) .nil) (.node [v8,v0,v1,v2,v144,v5] (.node [v8,v0,v55,v2,v4,v5] .nil .nil) .nil)) (.node [v37,v45,v2,v4,v5,v189] (.node [v8,v0,v1,v2,v4,v34] (.node [v8,v0,v1,v2,v4,v5] .nil .nil) .nil) (.node [v37,v48,v0,v1,v4,v5] .nil .nil))) (.node [v329,v0,v1,v2,v4,v5] (.node [v37,v0,v1,v2,v4,v5] (.node [v37,v0,v1,v2,v4,v148] (.node [v37,v0,v1,v2,v145,v5] .nil .nil) .nil) (.node [v330,v0,v1,v2,v3,v34] (.node [v37,v0,v1,v2,v4,v34] .nil .nil) .nil)) (.node [v331,v0,v1,v2,v4,v34] (.node [v331,v0,v1,v2,v4,v5] (.node [v332,v0,v1,v2,v4,v5] .nil .nil) .nil) (.node [v333,v0,v1,v2,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrlll : everyKey (rowOK 4 tree_4) tree_5lrlll = true := by decide +kernel
def tree_5lrllr : BinaryTree (List W) := (.node [v32,v251,v0,v3,v4,v5] (.node [v12,v0,v1,v2,v3,v5] (.node [v31,v0,v1,v2,v4] (.node [v334,v0,v1,v2,v4,v5] (.node [v335,v0,v1,v2,v4,v34] (.node [v335,v0,v1,v2,v4,v5] .nil .nil) .nil) (.node [v31,v0,v1,v2,v3,v4] (.node [v31,v0,v1,v2,v325,v4] .nil .nil) .nil)) (.node [v336,v0,v1,v2,v3,v4] (.node [v31,v0,v1,v2,v4,v305] (.node [v31,v0,v1,v2,v4,v5] .nil .nil) .nil) (.node [v12,v0,v1,v2,v268,v5] .nil .nil))) (.node [v337,v0,v1,v2,v3,v4] (.node [v12,v0,v1,v2,v5] (.node [v12,v0,v1,v2,v121,v5] (.node [v12,v0,v1,v2,v4,v5] .nil .nil) .nil) (.node [v38,v0,v1,v2,v3,v4] (.node [v38,v0,v1,v2,v268,v121] .nil .nil) .nil)) (.node [v338,v0,v1,v2,v3,v4] (.node [v339,v0,v1,v2,v4,v5] (.node [v340,v0,v89,v3,v4,v5] .nil .nil) .nil) (.node [v32,v251,v0,v78,v4,v5] .nil .nil)))) (.node [v45,v48,v3,v4,v5,v189] (.node [v32,v0,v1,v33,v4,v5] (.node [v32,v341,v0,v3,v4,v5] (.node [v32,v251,v0,v83,v4,v5] (.node [v32,v251,v0,v3,v4,v34] .nil .nil) .nil) (.node [v32,v0,v1,v233,v3,v34] (.node [v32,v11,v0,v3,v4,v5] .nil .nil) .nil)) (.node [v342,v0,v1,v3,v4,v5] (.node [v32,v0,v343,v3,v4,v5] (.node [v32,v0,v344,v3,v4,v5] .nil .nil) .nil) (.node [v345,v0,v1,v3,v4,v5] .nil .nil))) (.node [v45,v2,v47,v4,v5,v189] (.node [v45,v2,v146,v4,v5,v189] (.node [v45,v46,v3,v4,v5,v189] (.node [v45,v0,v46,v3,v4,v5] .nil .nil) .nil) (.node [v45,v2,v14,v3,v4,v5] .nil .nil)) (.node [v45,v2,v3,v4,v5,v346] (.node [v45,v2,v3,v4,v148,v189] (.node [v45,v2,v3,v145,v5,v189] .nil .nil) .nil) (.node [v45,v2,v3,v4,v5,v189] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrllr : everyKey (rowOK 4 tree_4) tree_5lrllr = true := by decide +kernel
def tree_5lrll : BinaryTree (List W) := .node [v347,v0,v1,v2,v4,v5] tree_5lrlll tree_5lrllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrll : everyKey (rowOK 4 tree_4) tree_5lrll = true := by
  change (_ && everyKey _ tree_5lrlll && everyKey _ tree_5lrllr) = true
  rw [ok_tree_5lrlll, ok_tree_5lrllr]
  decide +kernel
def tree_5lrlrl : BinaryTree (List W) := (.node [v348,v0,v1,v3,v4,v5] (.node [v349,v0,v1,v2,v4,v5] (.node [v350,v255,v0,v2,v4,v5] (.node [v351,v0,v1,v2,v3,v4] (.node [v352,v0,v1,v2,v3,v34] (.node [v45,v2,v149,v4,v5,v189] .nil .nil) .nil) (.node [v353,v245,v1,v2,v4,v5] (.node [v354,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v253,v0,v1,v355,v4,v5] (.node [v253,v22,v0,v1,v4,v5] (.node [v356,v255,v0,v2,v4,v5] .nil .nil) .nil) (.node [v253,v0,v1,v2,v121,v34] .nil .nil))) (.node [v44,v0,v1,v2,v4,v34] (.node [v44,v0,v1,v233,v267,v5] (.node [v44,v0,v1,v233,v2,v34] (.node [v44,v52,v0,v1,v2,v4] .nil .nil) .nil) (.node [v44,v0,v1,v2,v4,v58] (.node [v44,v0,v1,v2,v4,v5] .nil .nil) .nil)) (.node [v226,v23,v0,v1,v3,v5] (.node [v357,v0,v1,v2,v3,v4] (.node [v358,v0,v1,v2,v4,v5] .nil .nil) .nil) (.node [v226,v0,v1,v3,v359,v5] .nil .nil)))) (.node [v242,v1,v9,v3,v4,v5] (.node [v175,v0,v1,v99,v3,v4] (.node [v43,v0,v1,v3,v4,v34] (.node [v43,v0,v1,v3,v4,v5] (.node [v43,v0,v265,v3,v132,v5] .nil .nil) .nil) (.node [v175,v49,v0,v1,v3,v4] (.node [v43,v0,v1,v3,v132,v34] .nil .nil) .nil)) (.node [v242,v243,v1,v3,v4,v5] (.node [v242,v360,v1,v3,v4,v5] (.node [v242,v0,v55,v3,v4,v5] .nil .nil) .nil) (.node [v242,v243,v1,v3,v4,v34] .nil .nil))) (.node [v48,v0,v1,v3,v4,v34] (.node [v48,v0,v1,v3,v145,v5] (.node [v48,v0,v1,v47,v4,v5] (.node [v317,v251,v0,v3,v4,v5] .nil .nil) .nil) (.node [v48,v0,v1,v3,v4,v5] (.node [v48,v0,v1,v3,v4,v148] .nil .nil) .nil)) (.node [v361,v0,v1,v3,v4,v5] (.node [v362,v0,v1,v3,v4,v34] (.node [v362,v0,v1,v3,v4,v5] .nil .nil) .nil) (.node [v363,v0,v1,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrlrl : everyKey (rowOK 4 tree_4) tree_5lrlrl = true := by decide +kernel
def tree_5lrlrr : BinaryTree (List W) := (.node [v22,v0,v1,v280,v4,v5] (.node [v23,v0,v1,v3,v267,v5] (.node [v49,v0,v1,v3,v4,v364] (.node [v49,v0,v1,v2,v3,v4] (.node [v49,v0,v1,v365,v3,v4] (.node [v366,v0,v1,v3,v4,v5] .nil .nil) .nil) (.node [v49,v0,v1,v3,v4,v5] (.node [v49,v0,v1,v3,v4] .nil .nil) .nil)) (.node [v23,v0,v1,v2,v3,v5] (.node [v23,v0,v1,v233,v3,v5] (.node [v367,v0,v1,v2,v3,v34] .nil .nil) .nil) (.node [v23,v0,v1,v3,v4,v5] .nil .nil))) (.node [v52,v0,v1,v2,v3,v34] (.node [v52,v0,v1,v233,v3,v267] (.node [v368,v0,v1,v2,v3,v4] (.node [v23,v0,v1,v3,v5] .nil .nil) .nil) (.node [v52,v0,v1,v2,v3,v4] (.node [v52,v0,v1,v51,v2,v3] .nil .nil) .nil)) (.node [v18,v0,v1,v2,v3,v4] (.node [v18,v0,v1,v233,v2,v3] (.node [v52,v0,v1,v2,v33,v4] .nil .nil) .nil) (.node [v18,v0,v1,v2,v3,v34] .nil .nil)))) (.node [v369,v0,v1,v2,v3,v5] (.node [v370,v0,v1,v2,v3,v5] (.node [v22,v0,v1,v112,v4,v5] (.node [v22,v0,v1,v3,v4,v5] (.node [v22,v0,v1,v2,v4,v5] .nil .nil) .nil) (.node [v371,v0,v1,v2,v3,v34] (.node [v22,v0,v1,v4,v5] .nil .nil) .nil)) (.node [v372,v0,v1,v2,v3,v34] (.node [v373,v0,v1,v2,v3,v34] (.node [v374,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v375,v0,v1,v2,v3,v5] .nil .nil))) (.node [v376,v0,v2,v3,v4,v5] (.node [v251,v0,v2,v149,v4,v5] (.node [v251,v0,v2,v83,v4,v5] (.node [v251,v11,v0,v3,v4,v5] .nil .nil) .nil) (.node [v251,v0,v377,v3,v4,v5] .nil .nil)) (.node [v54,v55,v3,v4,v5,v188] (.node [v54,v0,v55,v3,v4,v5] (.node [v54,v68,v3,v4,v5,v188] .nil .nil) .nil) (.node [v54,v1,v9,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrlrr : everyKey (rowOK 4 tree_4) tree_5lrlrr = true := by decide +kernel
def tree_5lrlr : BinaryTree (List W) := .node [v378,v0,v1,v3,v4,v5] tree_5lrlrl tree_5lrlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrlr : everyKey (rowOK 4 tree_4) tree_5lrlr = true := by
  change (_ && everyKey _ tree_5lrlrl && everyKey _ tree_5lrlrr) = true
  rw [ok_tree_5lrlrl, ok_tree_5lrlrr]
  decide +kernel
def tree_5lrl : BinaryTree (List W) := .node [v45,v2,v3,v4,v34,v189] tree_5lrll tree_5lrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrl : everyKey (rowOK 4 tree_4) tree_5lrl = true := by
  change (_ && everyKey _ tree_5lrll && everyKey _ tree_5lrlr) = true
  rw [ok_tree_5lrll, ok_tree_5lrlr]
  decide +kernel
def tree_5lrrll : BinaryTree (List W) := (.node [v67,v0,v1,v2,v4,v5] (.node [v255,v0,v379,v2,v4,v5] (.node [v380,v0,v1,v2,v3,v4] (.node [v54,v1,v3,v4,v5,v346] (.node [v54,v1,v3,v4,v143,v188] (.node [v54,v1,v3,v144,v5,v188] .nil .nil) .nil) (.node [v54,v1,v3,v4,v34,v188] (.node [v54,v1,v3,v4,v5,v188] .nil .nil) .nil)) (.node [v255,v6,v0,v2,v4,v5] (.node [v381,v0,v2,v103,v4,v5] (.node [v382,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v255,v0,v383,v2,v4,v5] .nil .nil))) (.node [v384,v0,v1,v2,v4,v5] (.node [v255,v0,v1,v2,v121,v34] (.node [v255,v0,v1,v2,v139,v5] (.node [v255,v0,v1,v2,v4,v138] .nil .nil) .nil) (.node [v385,v0,v1,v2,v4,v34] (.node [v385,v0,v1,v2,v4,v5] .nil .nil) .nil)) (.node [v67,v64,v0,v1,v2,v5] (.node [v386,v0,v1,v2,v4,v5] (.node [v387,v0,v1,v2,v4,v5] .nil .nil) .nil) (.node [v67,v0,v388,v2,v4,v389] .nil .nil)))) (.node [v390,v0,v1,v2,v4,v5] (.node [v66,v53,v0,v1,v2,v4] (.node [v391,v0,v1,v2,v4,v5] (.node [v67,v0,v1,v2,v69,v5] (.node [v67,v0,v1,v2,v4,v34] .nil .nil) .nil) (.node [v392,v0,v1,v2,v4,v5] (.node [v393,v0,v1,v2,v4,v5] .nil .nil) .nil)) (.node [v66,v0,v1,v2,v4,v72] (.node [v66,v0,v1,v2,v4,v5] (.node [v66,v0,v265,v2,v132,v5] .nil .nil) .nil) (.node [v66,v0,v1,v2,v4,v34] .nil .nil))) (.node [v221,v0,v1,v131,v2,v3] (.node [v394,v0,v1,v2,v3,v34] (.node [v395,v0,v1,v2,v3,v34] (.node [v396,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v221,v0,v397,v2,v3,v5] (.node [v221,v21,v0,v2,v3,v5] .nil .nil) .nil)) (.node [v221,v0,v2,v3,v132,v34] (.node [v221,v0,v1,v2,v3,v34] (.node [v221,v0,v1,v2,v3,v72] .nil .nil) .nil) (.node [v398,v0,v1,v2,v3,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrll : everyKey (rowOK 4 tree_4) tree_5lrrll = true := by decide +kernel
def tree_5lrrlr : BinaryTree (List W) := (.node [v399,v0,v2,v3,v4,v5] (.node [v258,v259,v2,v3,v4,v34] (.node [v168,v0,v197,v2,v3,v4] (.node [v64,v0,v1,v2,v3,v34] (.node [v64,v0,v1,v2,v3,v5] (.node [v64,v0,v1,v73,v2,v3] .nil .nil) .nil) (.node [v168,v65,v0,v2,v3,v4] (.node [v64,v0,v1,v2,v71,v5] .nil .nil) .nil)) (.node [v258,v400,v2,v3,v4,v5] (.node [v258,v0,v46,v3,v4,v5] (.node [v168,v0,v1,v2,v3,v69] .nil .nil) .nil) (.node [v258,v259,v2,v3,v4,v5] .nil .nil))) (.node [v68,v0,v2,v3,v4,v34] (.node [v68,v0,v2,v3,v144,v5] (.node [v68,v0,v2,v56,v4,v5] (.node [v258,v2,v14,v3,v4,v5] .nil .nil) .nil) (.node [v68,v0,v2,v3,v4,v5] (.node [v68,v0,v2,v3,v4,v143] .nil .nil) .nil)) (.node [v401,v0,v2,v3,v4,v5] (.node [v62,v0,v2,v3,v132,v34] (.node [v402,v0,v1,v2,v3,v34] .nil .nil) .nil) (.node [v401,v0,v2,v3,v4,v34] .nil .nil)))) (.node [v21,v0,v2,v3,v132,v5] (.node [v65,v0,v2,v3,v4,v5] (.node [v65,v0,v388,v2,v3,v4] (.node [v403,v0,v2,v3,v4,v5] (.node [v404,v0,v2,v3,v4,v5] .nil .nil) .nil) (.node [v65,v0,v2,v3,v4] (.node [v65,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v21,v0,v1,v2,v3,v5] (.node [v21,v0,v265,v2,v3,v5] (.node [v65,v0,v2,v3,v4,v389] .nil .nil) .nil) (.node [v21,v0,v2,v3,v4,v5] .nil .nil))) (.node [v53,v0,v1,v2,v76,v4] (.node [v53,v0,v265,v2,v3,v132] (.node [v405,v0,v1,v2,v3,v4] (.node [v21,v0,v2,v3,v5] .nil .nil) .nil) (.node [v53,v0,v1,v2,v3,v4] .nil .nil)) (.node [v6,v0,v1,v2,v4,v5] (.node [v6,v0,v102,v2,v4,v5] (.node [v406,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v6,v0,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrlr : everyKey (rowOK 4 tree_4) tree_5lrrlr = true := by decide +kernel
def tree_5lrrl : BinaryTree (List W) := .node [v64,v0,v388,v2,v3,v389] tree_5lrrll tree_5lrrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrl : everyKey (rowOK 4 tree_4) tree_5lrrl = true := by
  change (_ && everyKey _ tree_5lrrll && everyKey _ tree_5lrrlr) = true
  rw [ok_tree_5lrrll, ok_tree_5lrrlr]
  decide +kernel
def tree_5lrrrl : BinaryTree (List W) := (.node [v260,v1,v2,v261,v4,v34] (.node [v407,v0,v1,v2,v121,v5] (.node [v11,v0,v1,v3,v4,v5] (.node [v408,v0,v1,v2,v3,v5] (.node [v409,v0,v1,v2,v3,v34] (.node [v6,v0,v2,v4,v5] .nil .nil) .nil) (.node [v11,v0,v89,v3,v4,v5] (.node [v410,v0,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v11,v0,v3,v4,v5] (.node [v11,v0,v263,v3,v4,v5] (.node [v11,v0,v2,v3,v4,v5] .nil .nil) .nil) (.node [v411,v0,v89,v3,v4,v5] .nil .nil))) (.node [v260,v412,v1,v2,v4,v5] (.node [v260,v0,v1,v2,v139,v5] (.node [v260,v0,v1,v2,v4,v138] (.node [v413,v0,v1,v2,v4,v305] .nil .nil) .nil) (.node [v260,v414,v1,v2,v4,v5] (.node [v260,v0,v1,v2,v121,v34] .nil .nil) .nil)) (.node [v260,v1,v2,v415,v4,v5] (.node [v260,v1,v2,v416,v4,v5] (.node [v260,v26,v1,v2,v4,v5] .nil .nil) .nil) (.node [v260,v1,v2,v261,v4,v5] .nil .nil)))) (.node [v417,v0,v1,v2,v4,v5] (.node [v81,v0,v1,v2,v4,v5] (.node [v418,v0,v1,v2,v4,v5] (.node [v419,v0,v1,v2,v4,v34] (.node [v419,v0,v1,v2,v4,v5] .nil .nil) .nil) (.node [v81,v150,v0,v1,v2,v5] (.node [v420,v0,v1,v2,v4,v5] .nil .nil) .nil)) (.node [v421,v0,v1,v2,v4,v5] (.node [v81,v0,v1,v2,v85,v5] (.node [v81,v0,v1,v2,v4,v34] .nil .nil) .nil) (.node [v422,v0,v1,v2,v4,v5] .nil .nil))) (.node [v80,v0,v1,v2,v4,v5] (.node [v423,v0,v1,v2,v4,v5] (.node [v424,v0,v1,v2,v4,v5] (.node [v425,v0,v1,v2,v3,v34] .nil .nil) .nil) (.node [v80,v0,v133,v1,v2,v4] .nil .nil)) (.node [v426,v0,v1,v2,v4,v5] (.node [v80,v0,v1,v2,v4,v34] (.node [v80,v0,v1,v2,v4,v140] .nil .nil) .nil) (.node [v427,v0,v1,v2,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrrl : everyKey (rowOK 4 tree_4) tree_5lrrrl = true := by decide +kernel
def tree_5lrrrr : BinaryTree (List W) := (.node [v211,v1,v2,v3,v257,v34] (.node [v211,v0,v1,v2,v126,v5] (.node [v211,v0,v1,v2,v3,v41] (.node [v428,v1,v2,v261,v4,v5] (.node [v429,v0,v1,v2,v3,v4] (.node [v430,v0,v1,v2,v4,v5] .nil .nil) .nil) (.node [v211,v0,v20,v1,v2,v3] (.node [v431,v0,v1,v2,v3,v34] .nil .nil) .nil)) (.node [v211,v0,v1,v2,v3,v58] (.node [v211,v0,v1,v2,v3,v72] (.node [v211,v0,v1,v2,v3,v140] .nil .nil) .nil) (.node [v211,v0,v1,v2,v3,v34] .nil .nil))) (.node [v211,v137,v1,v2,v3,v257] (.node [v211,v432,v1,v2,v3,v5] (.node [v211,v0,v1,v2,v33,v5] (.node [v211,v0,v1,v2,v76,v5] .nil .nil) .nil) (.node [v211,v25,v1,v2,v3,v5] (.node [v211,v433,v1,v2,v3,v5] .nil .nil) .nil)) (.node [v211,v1,v2,v3,v257,v5] (.node [v211,v1,v2,v3,v434,v5] (.node [v211,v1,v2,v3,v435,v5] .nil .nil) .nil) (.node [v211,v1,v2,v3,v257,v125] .nil .nil)))) (.node [v150,v0,v1,v2,v3,v34] (.node [v436,v0,v1,v2,v3,v5] (.node [v437,v0,v1,v2,v3,v34] (.node [v438,v0,v1,v2,v3,v34] (.node [v439,v0,v1,v2,v3,v34] .nil .nil) .nil) (.node [v84,v153,v1,v2,v3,v4] (.node [v84,v0,v1,v2,v3,v34] .nil .nil) .nil)) (.node [v150,v0,v137,v1,v2,v3] (.node [v440,v0,v1,v2,v3,v5] (.node [v441,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v150,v0,v1,v2,v3,v5] .nil .nil))) (.node [v442,v0,v1,v2,v3,v34] (.node [v443,v0,v1,v2,v3,v5] (.node [v444,v0,v1,v2,v3,v5] (.node [v150,v0,v1,v2,v141,v5] .nil .nil) .nil) (.node [v445,v0,v1,v2,v3,v5] .nil .nil)) (.node [v446,v1,v2,v3,v4,v5] (.node [v447,v0,v1,v2,v3,v34] (.node [v448,v0,v1,v2,v3,v34] .nil .nil) .nil) (.node [v449,v0,v1,v2,v3,v85] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrrr : everyKey (rowOK 4 tree_4) tree_5lrrrr = true := by decide +kernel
def tree_5lrrr : BinaryTree (List W) := .node [v450,v0,v1,v2,v4,v5] tree_5lrrrl tree_5lrrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrr : everyKey (rowOK 4 tree_4) tree_5lrrr = true := by
  change (_ && everyKey _ tree_5lrrrl && everyKey _ tree_5lrrrr) = true
  rw [ok_tree_5lrrrl, ok_tree_5lrrrr]
  decide +kernel
def tree_5lrr : BinaryTree (List W) := .node [v6,v0,v2,v103,v4,v5] tree_5lrrl tree_5lrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrr : everyKey (rowOK 4 tree_4) tree_5lrr = true := by
  change (_ && everyKey _ tree_5lrrl && everyKey _ tree_5lrrr) = true
  rw [ok_tree_5lrrl, ok_tree_5lrrr]
  decide +kernel
def tree_5lr : BinaryTree (List W) := .node [v54,v1,v56,v4,v5,v188] tree_5lrl tree_5lrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lr : everyKey (rowOK 4 tree_4) tree_5lr = true := by
  change (_ && everyKey _ tree_5lrl && everyKey _ tree_5lrr) = true
  rw [ok_tree_5lrl, ok_tree_5lrr]
  decide +kernel
def tree_5l : BinaryTree (List W) := .node [v252,v0,v61,v2,v4,v5] tree_5ll tree_5lr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5l : everyKey (rowOK 4 tree_4) tree_5l = true := by
  change (_ && everyKey _ tree_5ll && everyKey _ tree_5lr) = true
  rw [ok_tree_5ll, ok_tree_5lr]
  decide +kernel
def tree_5rllll : BinaryTree (List W) := (.node [v0,v451,v1,v2,v3,v4] (.node [v452,v1,v2,v3,v4,v5] (.node [v449,v1,v2,v3,v4,v453] (.node [v449,v209,v1,v2,v3,v4] (.node [v449,v0,v1,v2,v71,v4] (.node [v449,v0,v1,v2,v141,v4] .nil .nil) .nil) (.node [v449,v82,v1,v2,v3,v4] (.node [v449,v454,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v210,v1,v2,v3,v4,v455] (.node [v449,v1,v2,v3,v4,v455] (.node [v449,v1,v2,v3,v4,v456] .nil .nil) .nil) (.node [v210,v1,v2,v3,v4,v457] .nil .nil))) (.node [v458,v1,v2,v3,v4,v34] (.node [v92,v1,v2,v3,v4,v5] (.node [v459,v1,v2,v3,v4,v5] (.node [v452,v1,v2,v3,v4,v34] .nil .nil) .nil) (.node [v458,v1,v2,v3,v4,v5] (.node [v91,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v460,v1,v2,v3,v4] (.node [v461,v1,v2,v3,v4,v34] (.node [v461,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v462,v1,v2,v3,v4] .nil .nil)))) (.node [v0,v136,v463,v1,v2,v3] (.node [v0,v464,v1,v2,v3,v4] (.node [v0,v465,v1,v2,v3,v4] (.node [v0,v133,v1,v2,v126,v4] (.node [v0,v133,v1,v2,v3,v4] .nil .nil) .nil) (.node [v0,v466,v1,v2,v3,v4] (.node [v0,v467,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v0,v468,v1,v2,v3,v5] (.node [v0,v469,v1,v2,v3,v5] (.node [v0,v470,v1,v2,v4,v5] .nil .nil) .nil) (.node [v0,v136,v127,v1,v2,v3] .nil .nil))) (.node [v0,v471,v1,v2,v3,v5] (.node [v0,v136,v1,v2,v3,v138] (.node [v0,v136,v1,v2,v3,v472] (.node [v0,v136,v1,v2,v3,v5] .nil .nil) .nil) (.node [v0,v473,v1,v2,v3,v5] (.node [v0,v136,v1,v2,v3,v34] .nil .nil) .nil)) (.node [v0,v474,v1,v2,v3,v4] (.node [v0,v475,v1,v2,v3,v5] (.node [v0,v476,v1,v2,v3,v5] .nil .nil) .nil) (.node [v0,v477,v1,v2,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rllll : everyKey (rowOK 4 tree_4) tree_5rllll = true := by decide +kernel
def tree_5rlllr : BinaryTree (List W) := (.node [v0,v89,v263,v3,v4,v5] (.node [v0,v25,v1,v2,v3,v5] (.node [v0,v478,v1,v2,v3,v4] (.node [v0,v479,v1,v2,v3,v4] (.node [v0,v480,v1,v2,v3,v4] (.node [v0,v127,v1,v2,v3,v139] .nil .nil) .nil) (.node [v0,v481,v1,v2,v3,v4] (.node [v0,v482,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v0,v483,v1,v2,v3,v4] (.node [v0,v463,v1,v2,v3,v4] (.node [v0,v484,v2,v103,v4,v5] .nil .nil) .nil) (.node [v0,v26,v1,v2,v4,v5] .nil .nil))) (.node [v0,v89,v2,v149,v4,v5] (.node [v0,v89,v1,v33,v4,v5] (.node [v0,v89,v1,v233,v3,v34] (.node [v0,v82,v1,v2,v3,v4] .nil .nil) .nil) (.node [v0,v89,v2,v83,v4,v5] (.node [v0,v89,v485,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v89,v486,v3,v4,v5] (.node [v0,v89,v90,v3,v4,v5] (.node [v0,v89,v487,v3,v4,v5] .nil .nil) .nil) (.node [v0,v89,v488,v3,v4,v5] .nil .nil)))) (.node [v0,v20,v1,v2,v3,v34] (.node [v0,v489,v1,v2,v3,v4] (.node [v0,v490,v1,v2,v3,v34] (.node [v0,v89,v3,v4,v5,v491] (.node [v0,v89,v263,v3,v4,v34] .nil .nil) .nil) (.node [v0,v492,v1,v2,v3,v4] (.node [v0,v493,v1,v2,v3,v34] .nil .nil) .nil)) (.node [v0,v137,v1,v2,v3,v34] (.node [v0,v137,v1,v2,v3,v4] (.node [v0,v494,v1,v2,v3,v4] .nil .nil) .nil) (.node [v0,v20,v1,v2,v3,v4] .nil .nil))) (.node [v0,v495,v2,v3,v4,v5] (.node [v0,v60,v2,v3,v4,v34] (.node [v0,v60,v2,v3,v4,v5] (.node [v0,v496,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v60,v3,v112,v4,v5] .nil .nil)) (.node [v0,v497,v2,v3,v4,v5] (.node [v0,v498,v2,v3,v4,v5] (.node [v0,v499,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v500,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlllr : everyKey (rowOK 4 tree_4) tree_5rlllr = true := by decide +kernel
def tree_5rlll : BinaryTree (List W) := .node [v0,v127,v1,v2,v3,v4] tree_5rllll tree_5rlllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlll : everyKey (rowOK 4 tree_4) tree_5rlll = true := by
  change (_ && everyKey _ tree_5rllll && everyKey _ tree_5rlllr) = true
  rw [ok_tree_5rllll, ok_tree_5rlllr]
  decide +kernel
def tree_5rllrl : BinaryTree (List W) := (.node [v0,v265,v2,v3,v501,v5] (.node [v0,v502,v1,v2,v3,v5] (.node [v0,v503,v1,v3,v4,v5] (.node [v0,v75,v1,v3,v4,v34] (.node [v0,v75,v1,v3,v4,v5] (.node [v0,v96,v1,v3,v4,v5] .nil .nil) .nil) (.node [v0,v504,v1,v3,v4,v5] (.node [v0,v75,v3,v103,v4,v5] .nil .nil) .nil)) (.node [v0,v505,v1,v3,v4,v5] (.node [v0,v506,v1,v3,v4,v5] (.node [v0,v507,v1,v3,v4,v5] .nil .nil) .nil) (.node [v0,v240,v1,v2,v3,v34] .nil .nil))) (.node [v0,v508,v1,v2,v3,v4] (.node [v0,v102,v2,v509,v4,v5] (.node [v0,v102,v2,v77,v103,v4] (.node [v0,v510,v1,v2,v3,v4] .nil .nil) .nil) (.node [v0,v102,v2,v103,v4,v34] (.node [v0,v102,v2,v103,v4,v5] .nil .nil) .nil)) (.node [v0,v511,v1,v2,v4,v5] (.node [v0,v512,v2,v103,v4,v5] (.node [v0,v513,v2,v103,v4,v5] .nil .nil) .nil) (.node [v0,v265,v63,v3,v132,v5] .nil .nil)))) (.node [v0,v388,v2,v3,v4,v389] (.node [v0,v514,v2,v103,v4,v5] (.node [v0,v265,v2,v3,v132,v34] (.node [v0,v265,v2,v3,v132,v72] (.node [v0,v265,v2,v3,v132,v5] .nil .nil) .nil) (.node [v0,v515,v2,v3,v4,v5] (.node [v0,v265,v2,v76,v132,v5] .nil .nil) .nil)) (.node [v0,v388,v2,v3,v516,v4] (.node [v0,v388,v130,v2,v3,v4] (.node [v0,v388,v1,v2,v3,v39] .nil .nil) .nil) (.node [v0,v388,v2,v3,v4,v517] .nil .nil))) (.node [v0,v100,v2,v3,v4,v518] (.node [v0,v519,v2,v3,v4,v5] (.node [v0,v388,v2,v71,v4,v389] (.node [v0,v388,v2,v3,v69,v389] .nil .nil) .nil) (.node [v0,v100,v2,v3,v4,v389] (.node [v0,v520,v2,v103,v4,v5] .nil .nil) .nil)) (.node [v0,v55,v2,v56,v4,v5] (.node [v0,v100,v2,v3,v132,v34] (.node [v0,v100,v2,v3,v132,v5] .nil .nil) .nil) (.node [v0,v55,v2,v3,v144,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rllrl : everyKey (rowOK 4 tree_4) tree_5rllrl = true := by decide +kernel
def tree_5rllrr : BinaryTree (List W) := (.node [v0,v1,v521,v2,v3,v5] (.node [v0,v1,v522,v2,v3,v34] (.node [v0,v523,v2,v3,v4,v5] (.node [v0,v524,v2,v3,v4,v5] (.node [v0,v55,v2,v3,v4,v34] (.node [v0,v55,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v525,v2,v3,v4,v5] (.node [v0,v526,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v527,v2,v3,v4,v34] (.node [v0,v527,v2,v3,v4,v5] (.node [v0,v528,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v529,v2,v3,v4,v5] .nil .nil))) (.node [v0,v1,v131,v2,v3,v4] (.node [v0,v1,v73,v2,v3,v4] (.node [v0,v1,v530,v2,v3,v4] (.node [v0,v1,v531,v2,v3,v4] .nil .nil) .nil) (.node [v0,v1,v532,v2,v3,v4] (.node [v0,v1,v73,v2,v3,v34] .nil .nil) .nil)) (.node [v0,v1,v130,v2,v3,v34] (.node [v0,v1,v220,v2,v3,v34] (.node [v0,v1,v131,v2,v3,v34] .nil .nil) .nil) (.node [v0,v1,v239,v2,v3,v34] .nil .nil)))) (.node [v0,v1,v280,v112,v4,v34] (.node [v0,v1,v533,v2,v3,v4] (.node [v0,v1,v534,v2,v4,v5] (.node [v0,v1,v535,v2,v3,v4] (.node [v0,v1,v536,v2,v3,v34] .nil .nil) .nil) (.node [v0,v1,v9,v3,v4,v5] (.node [v0,v1,v537,v2,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v280,v538,v4,v5] (.node [v0,v1,v280,v79,v4,v5] (.node [v0,v1,v539,v2,v3,v4] .nil .nil) .nil) (.node [v0,v1,v280,v112,v4,v5] .nil .nil))) (.node [v0,v1,v233,v2,v3,v125] (.node [v0,v1,v540,v2,v3,v34] (.node [v0,v1,v541,v2,v3,v4] (.node [v0,v1,v542,v2,v3,v34] .nil .nil) .nil) (.node [v0,v1,v233,v2,v3,v59] .nil .nil)) (.node [v0,v1,v233,v543,v3,v5] (.node [v0,v1,v233,v2,v33,v34] (.node [v0,v1,v233,v2,v3,v34] .nil .nil) .nil) (.node [v0,v1,v233,v3,v544,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rllrr : everyKey (rowOK 4 tree_4) tree_5rllrr = true := by decide +kernel
def tree_5rllr : BinaryTree (List W) := .node [v0,v55,v2,v3,v4,v143] tree_5rllrl tree_5rllrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rllr : everyKey (rowOK 4 tree_4) tree_5rllr = true := by
  change (_ && everyKey _ tree_5rllrl && everyKey _ tree_5rllrr) = true
  rw [ok_tree_5rllrl, ok_tree_5rllrr]
  decide +kernel
def tree_5rll : BinaryTree (List W) := .node [v0,v545,v1,v3,v4,v5] tree_5rlll tree_5rllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rll : everyKey (rowOK 4 tree_4) tree_5rll = true := by
  change (_ && everyKey _ tree_5rlll && everyKey _ tree_5rllr) = true
  rw [ok_tree_5rlll, ok_tree_5rllr]
  decide +kernel
def tree_5rlrll : BinaryTree (List W) := (.node [v0,v1,v546,v3,v4,v5] (.node [v0,v1,v547,v2,v3,v34] (.node [v0,v1,v99,v2,v3,v34] (.node [v0,v1,v233,v3,v267,v34] (.node [v0,v1,v233,v3,v267,v58] (.node [v0,v1,v233,v3,v267,v5] .nil .nil) .nil) (.node [v0,v1,v548,v2,v3,v34] (.node [v0,v1,v233,v33,v267,v5] .nil .nil) .nil)) (.node [v0,v1,v51,v2,v3,v34] (.node [v0,v1,v51,v2,v3,v5] (.node [v0,v1,v549,v2,v3,v5] .nil .nil) .nil) (.node [v0,v1,v550,v2,v3,v5] .nil .nil))) (.node [v0,v1,v63,v3,v132,v34] (.node [v0,v1,v63,v2,v3,v34] (.node [v0,v1,v105,v3,v4,v5] (.node [v0,v1,v106,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v63,v3,v4,v34] (.node [v0,v1,v63,v3,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v87,v3,v4,v5] (.node [v0,v1,v63,v3,v34] (.node [v0,v1,v63,v3,v5,v34] .nil .nil) .nil) (.node [v0,v1,v113,v3,v4,v5] .nil .nil)))) (.node [v0,v1,v46,v47,v4,v5] (.node [v0,v1,v365,v3,v4,v551] (.node [v0,v1,v552,v3,v4,v5] (.node [v0,v1,v111,v112,v4,v5] (.node [v0,v1,v111,v2,v3,v34] .nil .nil) .nil) (.node [v0,v1,v365,v228,v3,v4] (.node [v0,v1,v365,v2,v3,v50] .nil .nil) .nil)) (.node [v0,v1,v232,v3,v4,v364] (.node [v0,v1,v553,v3,v4,v5] (.node [v0,v1,v365,v3,v4,v364] .nil .nil) .nil) (.node [v0,v1,v232,v3,v4,v554] .nil .nil))) (.node [v0,v1,v555,v3,v4,v5] (.node [v0,v1,v46,v3,v4,v5] (.node [v0,v1,v46,v3,v4,v148] (.node [v0,v1,v46,v3,v145,v5] .nil .nil) .nil) (.node [v0,v1,v556,v3,v4,v5] (.node [v0,v1,v46,v3,v4,v34] .nil .nil) .nil)) (.node [v0,v1,v110,v3,v4,v5] (.node [v0,v1,v557,v3,v4,v5] (.node [v0,v1,v558,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v559,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrll : everyKey (rowOK 4 tree_4) tree_5rlrll = true := by decide +kernel
def tree_5rlrlr : BinaryTree (List W) := (.node [v0,v1,v2,v560,v3,v34] (.node [v0,v1,v2,v146,v4,v5] (.node [v0,v1,v2,v561,v3,v4] (.node [v0,v1,v2,v562,v3,v4] (.node [v0,v1,v563,v3,v4,v5] (.node [v0,v1,v564,v3,v4,v34] .nil .nil) .nil) (.node [v0,v1,v2,v565,v3,v4] (.node [v0,v1,v2,v86,v3,v4] .nil .nil) .nil)) (.node [v0,v1,v2,v566,v3,v4] (.node [v0,v1,v2,v567,v3,v5] (.node [v0,v1,v2,v238,v3,v34] .nil .nil) .nil) (.node [v0,v1,v2,v568,v4,v5] .nil .nil))) (.node [v0,v1,v2,v569,v4,v5] (.node [v0,v1,v2,v78,v4,v5] (.node [v0,v1,v2,v570,v4,v5] (.node [v0,v1,v2,v146,v4,v34] .nil .nil) .nil) (.node [v0,v1,v2,v571,v4,v5] (.node [v0,v1,v2,v78,v4,v34] .nil .nil) .nil)) (.node [v0,v1,v2,v572,v4,v5] (.node [v0,v1,v2,v573,v4,v5] (.node [v0,v1,v2,v574,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v575,v3,v34] .nil .nil)))) (.node [v0,v1,v2,v268,v121,v34] (.node [v0,v1,v2,v576,v3,v5] (.node [v0,v1,v2,v577,v3,v4] (.node [v0,v1,v2,v578,v3,v5] (.node [v0,v1,v2,v579,v3,v5] .nil .nil) .nil) (.node [v0,v1,v2,v580,v3,v34] (.node [v0,v1,v2,v581,v3,v4] .nil .nil) .nil)) (.node [v0,v1,v2,v268,v121,v5] (.node [v0,v1,v2,v582,v3,v4] (.node [v0,v1,v2,v90,v3,v34] .nil .nil) .nil) (.node [v0,v1,v2,v268,v121,v40] .nil .nil))) (.node [v0,v1,v2,v583,v4,v5] (.node [v0,v1,v2,v584,v121,v5] (.node [v0,v1,v2,v270,v4,v5] (.node [v0,v1,v2,v266,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v585,v4,v5] .nil .nil)) (.node [v0,v1,v2,v325,v71,v4] (.node [v0,v1,v2,v325,v119,v4] (.node [v0,v1,v2,v325,v3,v69] .nil .nil) .nil) (.node [v0,v1,v2,v325,v4,v305] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrlr : everyKey (rowOK 4 tree_4) tree_5rlrlr = true := by decide +kernel
def tree_5rlrl : BinaryTree (List W) := .node [v0,v1,v564,v3,v4,v5] tree_5rlrll tree_5rlrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrl : everyKey (rowOK 4 tree_4) tree_5rlrl = true := by
  change (_ && everyKey _ tree_5rlrll && everyKey _ tree_5rlrlr) = true
  rw [ok_tree_5rlrll, ok_tree_5rlrlr]
  decide +kernel
def tree_5rlrrl : BinaryTree (List W) := (.node [v0,v1,v2,v586,v4,v5] (.node [v0,v1,v2,v587,v121,v5] (.node [v0,v1,v2,v588,v4,v5] (.node [v0,v1,v2,v589,v4,v5] (.node [v0,v1,v2,v590,v4,v5] (.node [v0,v1,v2,v591,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v592,v4,v5] (.node [v0,v1,v2,v593,v4,v305] .nil .nil) .nil)) (.node [v0,v1,v2,v587,v4,v305] (.node [v0,v1,v2,v594,v4,v5] (.node [v0,v1,v2,v595,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v587,v4,v596] .nil .nil))) (.node [v0,v1,v2,v56,v144,v5] (.node [v0,v1,v2,v597,v4,v34] (.node [v0,v1,v2,v597,v4,v5] (.node [v0,v1,v2,v587,v121,v34] .nil .nil) .nil) (.node [v0,v1,v2,v598,v4,v5] (.node [v0,v1,v2,v599,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v56,v4,v34] (.node [v0,v1,v2,v56,v4,v5] (.node [v0,v1,v2,v56,v4,v143] .nil .nil) .nil) (.node [v0,v1,v2,v600,v4,v5] .nil .nil)))) (.node [v0,v1,v2,v601,v4,v5] (.node [v0,v1,v2,v602,v4,v5] (.node [v0,v1,v2,v47,v4,v148] (.node [v0,v1,v2,v47,v145,v5] (.node [v0,v1,v2,v603,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v47,v4,v34] (.node [v0,v1,v2,v47,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v604,v4,v5] (.node [v0,v1,v2,v605,v4,v5] (.node [v0,v1,v2,v606,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v607,v4,v5] .nil .nil))) (.node [v0,v1,v2,v608,v4,v5] (.node [v0,v1,v2,v609,v4,v5] (.node [v0,v1,v2,v610,v4,v34] (.node [v0,v1,v2,v610,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v609,v4,v34] .nil .nil)) (.node [v0,v1,v2,v3,v611,v34] (.node [v0,v1,v2,v3,v612,v34] (.node [v0,v1,v2,v613,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v614,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrrl : everyKey (rowOK 4 tree_4) tree_5rlrrl = true := by decide +kernel
def tree_5rlrrr : BinaryTree (List W) := (.node [v0,v1,v2,v3,v615,v4] (.node [v0,v1,v2,v3,v616,v5] (.node [v0,v1,v2,v3,v617,v34] (.node [v0,v1,v2,v3,v120,v34] (.node [v0,v1,v2,v3,v120,v4] (.node [v0,v1,v2,v3,v35,v34] .nil .nil) .nil) (.node [v0,v1,v2,v3,v618,v4] (.node [v0,v1,v2,v3,v119,v34] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v619,v4] (.node [v0,v1,v2,v3,v620,v34] (.node [v0,v1,v2,v3,v621,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v622,v34] .nil .nil))) (.node [v0,v1,v2,v3,v623,v4] (.node [v0,v1,v2,v3,v624,v4] (.node [v0,v1,v2,v3,v625,v4] (.node [v0,v1,v2,v3,v626,v34] .nil .nil) .nil) (.node [v0,v1,v2,v3,v627,v4] (.node [v0,v1,v2,v3,v628,v4] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v629,v4] (.node [v0,v1,v2,v3,v77,v7] (.node [v0,v1,v2,v3,v77,v4] .nil .nil) .nil) (.node [v0,v1,v2,v3,v630,v4] .nil .nil)))) (.node [v0,v1,v2,v3,v631,v34] (.node [v0,v1,v2,v3,v632,v4] (.node [v0,v1,v2,v3,v633,v34] (.node [v0,v1,v2,v3,v103,v7] (.node [v0,v1,v2,v3,v124,v4] .nil .nil) .nil) (.node [v0,v1,v2,v3,v33,v34] (.node [v0,v1,v2,v3,v634,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v635,v34] (.node [v0,v1,v2,v3,v636,v34] (.node [v0,v1,v2,v3,v293,v34] .nil .nil) .nil) (.node [v0,v1,v2,v3,v637,v34] .nil .nil))) (.node [v0,v1,v2,v3,v638,v34] (.node [v0,v1,v2,v3,v639,v34] (.node [v0,v1,v2,v3,v640,v34] (.node [v0,v1,v2,v3,v641,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v642,v34] .nil .nil)) (.node [v0,v1,v2,v3,v144,v5] (.node [v0,v1,v2,v3,v144,v143] (.node [v0,v1,v2,v3,v643,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v144,v644] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrrr : everyKey (rowOK 4 tree_4) tree_5rlrrr = true := by decide +kernel
def tree_5rlrr : BinaryTree (List W) := .node [v0,v1,v2,v3,v35,v4] tree_5rlrrl tree_5rlrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrr : everyKey (rowOK 4 tree_4) tree_5rlrr = true := by
  change (_ && everyKey _ tree_5rlrrl && everyKey _ tree_5rlrrr) = true
  rw [ok_tree_5rlrrl, ok_tree_5rlrrr]
  decide +kernel
def tree_5rlr : BinaryTree (List W) := .node [v0,v1,v2,v325,v39,v305] tree_5rlrl tree_5rlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlr : everyKey (rowOK 4 tree_4) tree_5rlr = true := by
  change (_ && everyKey _ tree_5rlrl && everyKey _ tree_5rlrr) = true
  rw [ok_tree_5rlrl, ok_tree_5rlrr]
  decide +kernel
def tree_5rl : BinaryTree (List W) := .node [v0,v1,v233,v3,v645,v5] tree_5rll tree_5rlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rl : everyKey (rowOK 4 tree_4) tree_5rl = true := by
  change (_ && everyKey _ tree_5rll && everyKey _ tree_5rlr) = true
  rw [ok_tree_5rll, ok_tree_5rlr]
  decide +kernel
def tree_5rrlll : BinaryTree (List W) := (.node [v0,v1,v2,v3,v4,v646] (.node [v0,v1,v2,v3,v647,v5] (.node [v0,v1,v2,v3,v145,v648] (.node [v0,v1,v2,v3,v649,v5] (.node [v0,v1,v2,v3,v650,v5] (.node [v0,v1,v2,v3,v651,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v145,v5] (.node [v0,v1,v2,v3,v145,v148] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v652,v5] (.node [v0,v1,v2,v3,v653,v5] (.node [v0,v1,v2,v3,v145,v34] .nil .nil) .nil) (.node [v0,v1,v2,v3,v654,v5] .nil .nil))) (.node [v0,v1,v2,v3,v4,v655] (.node [v0,v1,v2,v3,v656,v5] (.node [v0,v1,v2,v3,v657,v5] (.node [v0,v1,v2,v3,v658,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v659,v5] (.node [v0,v1,v2,v3,v660,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v661] (.node [v0,v1,v2,v3,v4,v662] (.node [v0,v1,v2,v3,v4,v663] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v664] .nil .nil)))) (.node [v0,v1,v2,v3,v4,v665] (.node [v0,v1,v2,v3,v4,v666] (.node [v0,v1,v2,v3,v4,v667] (.node [v0,v1,v2,v3,v4,v668] (.node [v0,v1,v2,v3,v4,v669] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v670] (.node [v0,v1,v2,v3,v4,v143] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v671] (.node [v0,v1,v2,v3,v4,v148] (.node [v0,v1,v2,v3,v4,v672] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v673] .nil .nil))) (.node [v0,v1,v2,v3,v4,v674] (.node [v0,v1,v2,v3,v4,v675] (.node [v0,v1,v2,v3,v4,v676] (.node [v0,v1,v2,v3,v4,v677] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v678] (.node [v0,v1,v2,v3,v4,v679] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v680] (.node [v0,v1,v2,v3,v4,v5] (.node [v0,v1,v2,v3,v4,v681] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v682] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrlll : everyKey (rowOK 4 tree_4) tree_5rrlll = true := by decide +kernel
def tree_5rrllr : BinaryTree (List W) := (.node [v0,v1,v2,v3,v4,v683] (.node [v0,v1,v2,v3,v4,v684] (.node [v0,v1,v2,v3,v4,v685] (.node [v0,v1,v2,v3,v4,v686] (.node [v0,v1,v2,v3,v4,v687] (.node [v0,v1,v2,v3,v4,v688] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v689] (.node [v0,v1,v2,v3,v4,v690] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v691] (.node [v0,v1,v2,v3,v4,v692] (.node [v0,v1,v2,v3,v4,v693] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v694] .nil .nil))) (.node [v0,v1,v2,v3,v4,v695] (.node [v0,v1,v2,v3,v4,v696] (.node [v0,v1,v2,v3,v4,v697] (.node [v0,v1,v2,v3,v4,v698] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v699] (.node [v0,v1,v2,v3,v4,v41] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v700] (.node [v0,v1,v2,v3,v4,v701] (.node [v0,v1,v2,v3,v4,v702] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v59] .nil .nil)))) (.node [v0,v1,v2,v3,v4,v703] (.node [v0,v1,v2,v3,v4,v704] (.node [v0,v1,v2,v3,v4,v705] (.node [v0,v1,v2,v3,v4,v706] (.node [v0,v1,v2,v3,v4,v707] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v74] (.node [v0,v1,v2,v3,v4,v708] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v709] (.node [v0,v1,v2,v3,v4,v125] (.node [v0,v1,v2,v3,v4,v710] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v711] .nil .nil))) (.node [v0,v1,v2,v3,v4,v138] (.node [v0,v1,v2,v3,v4,v712] (.node [v0,v1,v2,v3,v4,v713] (.node [v0,v1,v2,v3,v4,v472] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v714] .nil .nil)) (.node [v0,v1,v2,v3,v4,v715] (.node [v0,v1,v2,v3,v4,v716] (.node [v0,v1,v2,v3,v4,v717] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v718] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrllr : everyKey (rowOK 4 tree_4) tree_5rrllr = true := by decide +kernel
def tree_5rrll : BinaryTree (List W) := .node [v0,v1,v2,v3,v4,v719] tree_5rrlll tree_5rrllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrll : everyKey (rowOK 4 tree_4) tree_5rrll = true := by
  change (_ && everyKey _ tree_5rrlll && everyKey _ tree_5rrllr) = true
  rw [ok_tree_5rrlll, ok_tree_5rrllr]
  decide +kernel
def tree_5rrlrl : BinaryTree (List W) := (.node [v0,v1,v2,v3,v4,v720] (.node [v0,v1,v2,v3,v4,v721] (.node [v0,v1,v2,v3,v4,v722] (.node [v0,v1,v2,v3,v4,v723] (.node [v0,v1,v2,v3,v4,v724] (.node [v0,v1,v2,v3,v4,v725] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v726] (.node [v0,v1,v2,v3,v4,v72] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v727] (.node [v0,v1,v2,v3,v4,v728] (.node [v0,v1,v2,v3,v4,v729] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v58] .nil .nil))) (.node [v0,v1,v2,v3,v4,v730] (.node [v0,v1,v2,v3,v4,v731] (.node [v0,v1,v2,v3,v4,v732] (.node [v0,v1,v2,v3,v4,v733] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v40] (.node [v0,v1,v2,v3,v4,v734] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v735] (.node [v0,v1,v2,v3,v4,v736] (.node [v0,v1,v2,v3,v4,v737] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v738] .nil .nil)))) (.node [v0,v1,v2,v3,v739,v5] (.node [v0,v1,v2,v3,v4,v740] (.node [v0,v1,v2,v3,v4,v741] (.node [v0,v1,v2,v3,v4,v742] (.node [v0,v1,v2,v3,v4,v743] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v744] (.node [v0,v1,v2,v3,v4,v7] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v4,v34] (.node [v0,v1,v2,v3,v4,v648] (.node [v0,v1,v2,v3,v4,v644] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v745] .nil .nil))) (.node [v0,v1,v2,v3,v746,v5] (.node [v0,v1,v2,v3,v747,v5] (.node [v0,v1,v2,v3,v748,v5] (.node [v0,v1,v2,v3,v749,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v750,v5] (.node [v0,v1,v2,v3,v751,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v752,v34] (.node [v0,v1,v2,v3,v753,v34] (.node [v0,v1,v2,v3,v754,v34] .nil .nil) .nil) (.node [v0,v1,v2,v3,v755,v34] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrlrl : everyKey (rowOK 4 tree_4) tree_5rrlrl = true := by decide +kernel
def tree_5rrlrr : BinaryTree (List W) := (.node [v0,v1,v2,v3,v756,v5] (.node [v0,v1,v2,v3,v757,v34] (.node [v0,v1,v2,v3,v758,v5] (.node [v0,v1,v2,v3,v759,v5] (.node [v0,v1,v2,v3,v760,v5] (.node [v0,v1,v2,v3,v761,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v762,v5] (.node [v0,v1,v2,v3,v763,v34] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v764,v34] (.node [v0,v1,v2,v3,v765,v5] (.node [v0,v1,v2,v3,v359,v34] .nil .nil) .nil) (.node [v0,v1,v2,v3,v766,v5] .nil .nil))) (.node [v0,v1,v2,v3,v767,v5] (.node [v0,v1,v2,v3,v768,v34] (.node [v0,v1,v2,v3,v769,v5] (.node [v0,v1,v2,v3,v770,v34] .nil .nil) .nil) (.node [v0,v1,v2,v3,v50,v34] (.node [v0,v1,v2,v3,v50,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v771,v34] (.node [v0,v1,v2,v3,v772,v5] (.node [v0,v1,v2,v3,v773,v34] .nil .nil) .nil) (.node [v0,v1,v2,v3,v774,v5] .nil .nil)))) (.node [v0,v1,v2,v3,v85,v34] (.node [v0,v1,v2,v3,v775,v5] (.node [v0,v1,v2,v3,v139,v138] (.node [v0,v1,v2,v3,v139,v5] (.node [v0,v1,v2,v3,v776,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v139,v745] (.node [v0,v1,v2,v3,v139,v34] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v777,v5] (.node [v0,v1,v2,v3,v778,v5] (.node [v0,v1,v2,v3,v779,v34] .nil .nil) .nil) (.node [v0,v1,v2,v3,v85,v5] .nil .nil))) (.node [v0,v1,v2,v3,v544,v34] (.node [v0,v1,v2,v3,v780,v5] (.node [v0,v1,v2,v3,v781,v34] (.node [v0,v1,v2,v3,v782,v34] .nil .nil) .nil) (.node [v0,v1,v2,v3,v783,v5] .nil .nil)) (.node [v0,v1,v2,v3,v784,v34] (.node [v0,v1,v2,v3,v785,v34] (.node [v0,v1,v2,v3,v786,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v787,v34] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrlrr : everyKey (rowOK 4 tree_4) tree_5rrlrr = true := by decide +kernel
def tree_5rrlr : BinaryTree (List W) := .node [v0,v1,v2,v3,v788,v5] tree_5rrlrl tree_5rrlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrlr : everyKey (rowOK 4 tree_4) tree_5rrlr = true := by
  change (_ && everyKey _ tree_5rrlrl && everyKey _ tree_5rrlrr) = true
  rw [ok_tree_5rrlrl, ok_tree_5rrlrr]
  decide +kernel
def tree_5rrl : BinaryTree (List W) := .node [v0,v1,v2,v3,v4,v140] tree_5rrll tree_5rrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrl : everyKey (rowOK 4 tree_4) tree_5rrl = true := by
  change (_ && everyKey _ tree_5rrll && everyKey _ tree_5rrlr) = true
  rw [ok_tree_5rrll, ok_tree_5rrlr]
  decide +kernel
def tree_5rrrll : BinaryTree (List W) := (.node [v0,v1,v2,v3,v5,v7] (.node [v0,v1,v2,v3,v789,v34] (.node [v0,v1,v2,v3,v132,v34] (.node [v0,v1,v2,v3,v790,v5] (.node [v0,v1,v2,v3,v69,v34] (.node [v0,v1,v2,v3,v69,v389] .nil .nil) .nil) (.node [v0,v1,v2,v3,v132,v72] (.node [v0,v1,v2,v3,v501,v34] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v791,v5] (.node [v0,v1,v2,v3,v792,v5] (.node [v0,v1,v2,v3,v793,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v794,v34] .nil .nil))) (.node [v0,v1,v2,v3,v121,v125] (.node [v0,v1,v2,v3,v39,v305] (.node [v0,v1,v2,v3,v39,v5] (.node [v0,v1,v2,v3,v795,v34] .nil .nil) .nil) (.node [v0,v1,v2,v3,v796,v5] (.node [v0,v1,v2,v3,v39,v34] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v797,v5] (.node [v0,v1,v2,v3,v121,v34] (.node [v0,v1,v2,v3,v121,v40] .nil .nil) .nil) (.node [v0,v1,v2,v3,v798,v5] .nil .nil)))) (.node [v0,v1,v2,v799,v4,v5] (.node [v0,v1,v2,v800,v4,v5] (.node [v0,v1,v2,v801,v4,v5] (.node [v0,v1,v2,v3,v34,v802] (.node [v0,v1,v2,v3,v7] .nil .nil) .nil) (.node [v0,v1,v2,v803,v4,v5] (.node [v0,v1,v2,v804,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v805,v4,v5] (.node [v0,v1,v2,v806,v4,v5] (.node [v0,v1,v2,v807,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v805,v4,v34] .nil .nil))) (.node [v0,v1,v2,v808,v4,v5] (.node [v0,v1,v2,v809,v4,v5] (.node [v0,v1,v2,v810,v4,v5] (.node [v0,v1,v2,v811,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v812,v4,v5] (.node [v0,v1,v2,v813,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v814,v4,v5] (.node [v0,v1,v2,v274,v4,v5] (.node [v0,v1,v2,v815,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v816,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrll : everyKey (rowOK 4 tree_4) tree_5rrrll = true := by decide +kernel
def tree_5rrrlr : BinaryTree (List W) := (.node [v0,v1,v2,v817,v4,v5] (.node [v0,v1,v2,v118,v4,v5] (.node [v0,v1,v2,v83,v4,v34] (.node [v0,v1,v2,v818,v4,v5] (.node [v0,v1,v2,v819,v4,v5] (.node [v0,v1,v2,v820,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v83,v4,v5] (.node [v0,v1,v2,v821,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v149,v4,v34] (.node [v0,v1,v2,v149,v4,v5] (.node [v0,v1,v2,v822,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v823,v4,v5] .nil .nil))) (.node [v0,v1,v2,v824,v4,v5] (.node [v0,v1,v2,v825,v4,v5] (.node [v0,v1,v2,v826,v121,v5] (.node [v0,v1,v2,v122,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v827,v4,v5] (.node [v0,v1,v2,v828,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v126,v4,v34] (.node [v0,v1,v2,v126,v4,v140] (.node [v0,v1,v2,v126,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v829,v4,v305] .nil .nil)))) (.node [v0,v1,v2,v76,v4,v72] (.node [v0,v1,v2,v830,v4,v34] (.node [v0,v1,v2,v141,v4,v34] (.node [v0,v1,v2,v141,v4,v5] (.node [v0,v1,v2,v831,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v830,v4,v5] (.node [v0,v1,v2,v141,v85,v5] .nil .nil) .nil)) (.node [v0,v1,v2,v832,v4,v5] (.node [v0,v1,v2,v833,v121,v5] (.node [v0,v1,v2,v834,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v76,v4,v5] .nil .nil))) (.node [v0,v1,v2,v77,v71,v4] (.node [v0,v1,v2,v835,v4,v5] (.node [v0,v1,v2,v836,v4,v5] (.node [v0,v1,v2,v76,v4,v34] .nil .nil) .nil) (.node [v0,v1,v2,v837,v4,v5] .nil .nil)) (.node [v0,v1,v2,v71,v4,v34] (.node [v0,v1,v2,v71,v4,v5] (.node [v0,v1,v2,v77,v4,v305] .nil .nil) .nil) (.node [v0,v1,v2,v71,v69,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrlr : everyKey (rowOK 4 tree_4) tree_5rrrlr = true := by decide +kernel
def tree_5rrrl : BinaryTree (List W) := .node [v0,v1,v2,v276,v4,v5] tree_5rrrll tree_5rrrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrl : everyKey (rowOK 4 tree_4) tree_5rrrl = true := by
  change (_ && everyKey _ tree_5rrrll && everyKey _ tree_5rrrlr) = true
  rw [ok_tree_5rrrll, ok_tree_5rrrlr]
  decide +kernel
def tree_5rrrrl : BinaryTree (List W) := (.node [v0,v1,v278,v3,v4,v5] (.node [v0,v1,v2,v33,v4,v58] (.node [v0,v1,v2,v103,v139,v5] (.node [v0,v1,v2,v838,v4,v5] (.node [v0,v1,v2,v839,v4,v5] (.node [v0,v1,v2,v840,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v103,v4,v138] (.node [v0,v1,v2,v838,v4,v34] .nil .nil) .nil)) (.node [v0,v1,v2,v123,v4,v5] (.node [v0,v1,v2,v633,v121,v5] (.node [v0,v1,v2,v103,v121,v34] .nil .nil) .nil) (.node [v0,v1,v2,v33,v4,v5] .nil .nil))) (.node [v0,v1,v2,v4,v128,v5] (.node [v0,v1,v2,v33,v34] (.node [v0,v1,v2,v33,v5,v34] (.node [v0,v1,v2,v33,v4,v34] .nil .nil) .nil) (.node [v0,v1,v2,v112,v121,v34] (.node [v0,v1,v2,v129,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v841,v3,v4,v5] (.node [v0,v1,v842,v3,v4,v5] (.node [v0,v1,v843,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v844,v3,v4,v5] .nil .nil)))) (.node [v0,v1,v79,v4,v121,v5] (.node [v0,v1,v845,v3,v4,v5] (.node [v0,v1,v277,v3,v4,v5] (.node [v0,v1,v846,v3,v4,v5] (.node [v0,v1,v847,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v78,v112,v4,v5] (.node [v0,v1,v78,v79,v4,v5] .nil .nil) .nil)) (.node [v0,v1,v79,v3,v4,v5] (.node [v0,v1,v848,v3,v4,v5] (.node [v0,v1,v849,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v79,v3,v4,v34] .nil .nil))) (.node [v0,v850,v2,v3,v4,v5] (.node [v0,v1,v3,v851,v4,v5] (.node [v0,v1,v852,v3,v4,v5] (.node [v0,v1,v853,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v3,v854,v4,v5] .nil .nil)) (.node [v0,v855,v2,v3,v4,v5] (.node [v0,v856,v2,v3,v4,v5] (.node [v0,v857,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v858,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrrl : everyKey (rowOK 4 tree_4) tree_5rrrrl = true := by decide +kernel
def tree_5rrrrr : BinaryTree (List W) := (.node [v153,v82,v1,v2,v3,v4] (.node [v0,v2,v3,v859,v4,v5] (.node [v0,v61,v2,v3,v4,v34] (.node [v0,v860,v2,v3,v4,v5] (.node [v0,v861,v2,v3,v4,v5] (.node [v0,v862,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v61,v2,v3,v4,v5] (.node [v0,v61,v280,v2,v4,v5] .nil .nil) .nil)) (.node [v0,v2,v135,v3,v4,v5] (.node [v0,v2,v14,v3,v4,v5] (.node [v0,v61,v2,v4,v121,v5] .nil .nil) .nil) (.node [v0,v2,v3,v863,v4,v5] .nil .nil))) (.node [v26,v1,v2,v4,v5] (.node [v245,v26,v1,v2,v4,v5] (.node [v864,v1,v2,v3,v4,v34] (.node [v864,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v26,v1,v2,v261,v4,v5] (.node [v26,v1,v2,v3,v4,v5] .nil .nil) .nil)) (.node [v25,v1,v2,v3,v257,v5] (.node [v25,v1,v2,v3,v4,v5] (.node [v207,v25,v1,v2,v3,v5] .nil .nil) .nil) (.node [v25,v1,v2,v3,v5] .nil .nil)))) (.node [v865,v1,v2,v3,v4,v5] (.node [v866,v1,v2,v3,v4,v5] (.node [v82,v1,v2,v3,v4,v455] (.node [v82,v1,v2,v3,v4,v5] (.node [v82,v1,v2,v3,v4] .nil .nil) .nil) (.node [v259,v2,v14,v3,v4,v5] (.node [v243,v1,v9,v3,v4,v5] .nil .nil) .nil)) (.node [v867,v1,v2,v3,v4,v5] (.node [v868,v1,v2,v3,v4,v34] (.node [v868,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v867,v1,v2,v3,v4,v34] .nil .nil))) (.node [v1,v2,v3,v869,v4,v5] (.node [v1,v9,v3,v4,v5,v188] (.node [v1,v9,v3,v4,v5] (.node [v1,v9,v2,v3,v4,v5] .nil .nil) .nil) (.node [v1,v2,v14,v3,v4,v5] .nil .nil)) (.node [v2,v14,v3,v4,v5] (.node [v1,v2,v3,v4,v5,v870] (.node [v1,v2,v3,v4,v871,v5] .nil .nil) .nil) (.node [v2,v14,v3,v4,v5,v189] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrrr : everyKey (rowOK 4 tree_4) tree_5rrrrr = true := by decide +kernel
def tree_5rrrr : BinaryTree (List W) := .node [v0,v872,v2,v103,v4,v5] tree_5rrrrl tree_5rrrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrr : everyKey (rowOK 4 tree_4) tree_5rrrr = true := by
  change (_ && everyKey _ tree_5rrrrl && everyKey _ tree_5rrrrr) = true
  rw [ok_tree_5rrrrl, ok_tree_5rrrrr]
  decide +kernel
def tree_5rrr : BinaryTree (List W) := .node [v0,v1,v2,v873,v4,v5] tree_5rrrl tree_5rrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrr : everyKey (rowOK 4 tree_4) tree_5rrr = true := by
  change (_ && everyKey _ tree_5rrrl && everyKey _ tree_5rrrr) = true
  rw [ok_tree_5rrrl, ok_tree_5rrrr]
  decide +kernel
def tree_5rr : BinaryTree (List W) := .node [v0,v1,v2,v3,v69,v5] tree_5rrl tree_5rrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rr : everyKey (rowOK 4 tree_4) tree_5rr = true := by
  change (_ && everyKey _ tree_5rrl && everyKey _ tree_5rrr) = true
  rw [ok_tree_5rrl, ok_tree_5rrr]
  decide +kernel
def tree_5r : BinaryTree (List W) := .node [v0,v1,v2,v3,v144,v34] tree_5rl tree_5rr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5r : everyKey (rowOK 4 tree_4) tree_5r = true := by
  change (_ && everyKey _ tree_5rl && everyKey _ tree_5rr) = true
  rw [ok_tree_5rl, ok_tree_5rr]
  decide +kernel
def tree_5 : BinaryTree (List W) := .node [v449,v0,v1,v2,v3,v69] tree_5l tree_5r
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5 : everyKey (rowOK 4 tree_4) tree_5 = true := by
  change (_ && everyKey _ tree_5l && everyKey _ tree_5r) = true
  rw [ok_tree_5l, ok_tree_5r]
  decide +kernel
theorem closed_5 : Closed 5 tree_5 := closed_next 4 (by decide) tree_5 tree_4 closed_4 ok_tree_5
def tree_6lllll : BinaryTree (List W) := (.node [v874,v0,v1,v2,v3,v4,v5] (.node [v875,v0,v1,v2,v3,v4,v5] (.node [v876,v0,v1,v2,v3,v4,v5] (.node [v877,v0,v1,v2,v3,v4,v34] (.node [v877,v0,v1,v2,v3,v4,v5] (.node [v877,v10,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v878,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v879,v0,v1,v2,v3,v4,v5] (.node [v880,v0,v1,v2,v3,v4,v5] (.node [v881,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v882,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v156,v0,v1,v2,v3,v4,v34] (.node [v158,v0,v1,v2,v3,v4,v34] (.node [v158,v0,v1,v2,v3,v4,v5] (.node [v883,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v156,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v161,v0,v1,v2,v3,v4,v5] (.node [v155,v0,v1,v2,v3,v4,v34] (.node [v155,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v161,v0,v1,v2,v3,v4,v34] .nil .nil)))) (.node [v884,v0,v1,v2,v3,v4,v5] (.node [v885,v0,v1,v2,v3,v4,v5] (.node [v886,v0,v1,v2,v3,v4,v5] (.node [v887,v0,v1,v2,v3,v4,v5] (.node [v888,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v889,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v890,v0,v1,v2,v3,v4,v5] (.node [v891,v0,v1,v2,v3,v4,v5] (.node [v892,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v893,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v894,v0,v1,v2,v3,v4,v5] (.node [v895,v0,v1,v2,v3,v4,v5] (.node [v896,v0,v1,v2,v3,v4,v5] (.node [v897,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v898,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v151,v10,v0,v1,v2,v3,v4] (.node [v151,v174,v0,v1,v2,v3,v4] (.node [v151,v166,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v151,v195,v0,v1,v2,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lllll : everyKey (rowOK 5 tree_5) tree_6lllll = true := by decide +kernel
def tree_6llllr : BinaryTree (List W) := (.node [v166,v168,v0,v2,v3,v4] (.node [v899,v0,v1,v2,v3,v4,v5] (.node [v151,v0,v1,v2,v3,v4,v455] (.node [v151,v0,v1,v365,v2,v3,v4] (.node [v151,v0,v388,v1,v2,v3,v4] (.node [v151,v0,v153,v1,v2,v3,v4] .nil .nil) .nil) (.node [v151,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v151,v153,v1,v2,v3,v4] (.node [v151,v0,v1,v2,v3,v4,v34] (.node [v151,v0,v1,v2,v3,v4,v305] .nil .nil) .nil) (.node [v151,v153,v1,v2,v3,v4,v5] .nil .nil))) (.node [v900,v0,v1,v2,v3,v4,v5] (.node [v901,v0,v1,v2,v3,v4,v5] (.node [v902,v0,v1,v2,v3,v4,v5] (.node [v903,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v904,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v166,v10,v0,v1,v2,v3,v4] (.node [v166,v180,v0,v1,v2,v3,v4] (.node [v905,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v166,v168,v0,v1,v2,v3,v4] .nil .nil)))) (.node [v174,v10,v0,v1,v2,v3,v4] (.node [v166,v0,v1,v2,v3,v4,v5] (.node [v166,v0,v388,v2,v3,v4,v5] (.node [v166,v449,v0,v1,v2,v3,v4] (.node [v166,v168,v0,v2,v3,v4,v5] .nil .nil) .nil) (.node [v166,v0,v1,v2,v325,v3,v4] .nil .nil)) (.node [v906,v0,v1,v2,v3,v4,v5] (.node [v166,v0,v1,v2,v3,v4,v34] (.node [v166,v0,v1,v2,v3,v4,v389] .nil .nil) .nil) (.node [v907,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v174,v0,v1,v365,v3,v4,v5] (.node [v174,v175,v0,v1,v3,v4,v5] (.node [v174,v175,v0,v1,v3,v4] (.node [v174,v175,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v174,v449,v0,v1,v2,v3,v4] .nil .nil)) (.node [v174,v0,v1,v2,v3,v4,v364] (.node [v174,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v174,v0,v1,v2,v3,v4,v34] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llllr : everyKey (rowOK 5 tree_5) tree_6llllr = true := by decide +kernel
def tree_6llll : BinaryTree (List W) := .node [v151,v449,v1,v2,v3,v4,v5] tree_6lllll tree_6llllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llll : everyKey (rowOK 5 tree_5) tree_6llll = true := by
  change (_ && everyKey _ tree_6lllll && everyKey _ tree_6llllr) = true
  rw [ok_tree_6lllll, ok_tree_6llllr]
  decide +kernel
def tree_6lllrl : BinaryTree (List W) := (.node [v186,v19,v0,v1,v2,v3,v5] (.node [v180,v0,v1,v2,v325,v4,v5] (.node [v180,v195,v0,v1,v2,v4] (.node [v180,v244,v0,v1,v2,v4,v5] (.node [v180,v10,v0,v1,v2,v3,v4] (.node [v908,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v180,v195,v0,v1,v2,v3,v4] .nil .nil)) (.node [v180,v260,v0,v1,v2,v4,v5] (.node [v180,v255,v0,v1,v2,v4,v5] (.node [v180,v195,v0,v1,v2,v4,v5] .nil .nil) .nil) (.node [v180,v0,v388,v1,v2,v3,v4] .nil .nil))) (.node [v909,v0,v1,v2,v3,v4,v5] (.node [v180,v0,v1,v2,v3,v4,v34] (.node [v180,v0,v1,v2,v3,v4,v305] (.node [v180,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v180,v0,v1,v2,v103,v4,v5] .nil .nil)) (.node [v16,v0,v1,v2,v3,v4,v5] (.node [v16,v0,v1,v2,v3,v4] (.node [v16,v0,v1,v2,v3,v103,v4] .nil .nil) .nil) (.node [v910,v0,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v186,v0,v1,v2,v3,v4,v5] (.node [v186,v230,v0,v1,v2,v3,v5] (.node [v186,v10,v0,v1,v2,v3,v4] (.node [v186,v10,v0,v1,v2,v3] (.node [v186,v17,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v186,v10,v0,v1,v2,v3,v5] .nil .nil)) (.node [v186,v0,v1,v233,v2,v3,v5] (.node [v186,v211,v0,v1,v2,v3,v5] (.node [v186,v221,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v186,v0,v1,v2,v3,v293,v5] .nil .nil))) (.node [v911,v0,v1,v2,v3,v4,v5] (.node [v186,v0,v1,v2,v3,v121,v5] (.node [v186,v0,v1,v2,v3,v132,v5] (.node [v186,v0,v1,v2,v3,v4,v34] .nil .nil) .nil) (.node [v912,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v913,v0,v1,v2,v3,v4,v5] (.node [v914,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v15,v0,v1,v2,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lllrl : everyKey (rowOK 5 tree_5) tree_6lllrl = true := by decide +kernel
def tree_6lllrr : BinaryTree (List W) := (.node [v206,v0,v1,v2,v3,v4,v5] (.node [v915,v0,v1,v2,v3,v4,v5] (.node [v916,v0,v1,v2,v3,v4,v5] (.node [v13,v0,v1,v2,v3,v4,v5] (.node [v13,v0,v1,v2,v3,v4] (.node [v15,v0,v1,v2,v3,v4,v188] .nil .nil) .nil) (.node [v13,v0,v1,v2,v3,v4,v189] .nil .nil)) (.node [v198,v10,v0,v1,v2,v3,v4] (.node [v199,v0,v1,v2,v3,v4,v5] (.node [v200,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v198,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v205,v10,v0,v1,v2,v3,v4] (.node [v917,v0,v1,v2,v3,v4,v5] (.node [v918,v0,v1,v2,v3,v4,v5] (.node [v919,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v920,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v203,v0,v1,v2,v3,v4,v5] (.node [v204,v0,v1,v2,v3,v4,v5] (.node [v205,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v921,v0,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v19,v211,v1,v2,v3,v4,v5] (.node [v208,v0,v1,v2,v3,v4,v5] (.node [v922,v0,v1,v2,v3,v4,v5] (.node [v196,v0,v1,v2,v3,v4,v5] (.node [v196,v10,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v208,v10,v0,v1,v2,v3,v4] .nil .nil)) (.node [v19,v10,v0,v1,v2,v3,v4] (.node [v19,v17,v0,v1,v2,v3,v5] (.node [v19,v219,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v19,v230,v0,v1,v2,v3,v5] .nil .nil))) (.node [v19,v0,v1,v2,v3,v4,v34] (.node [v19,v0,v1,v233,v2,v3,v5] (.node [v19,v0,v265,v1,v2,v3,v5] (.node [v19,v0,v207,v1,v2,v3,v5] .nil .nil) .nil) (.node [v19,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v19,v0,v1,v2,v3,v121,v5] (.node [v19,v0,v1,v2,v3,v257,v5] .nil .nil) (.node [v19,v0,v1,v2,v3,v5,v34] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lllrr : everyKey (rowOK 5 tree_5) tree_6lllrr = true := by decide +kernel
def tree_6lllr : BinaryTree (List W) := .node [v15,v0,v1,v2,v3,v4,v5] tree_6lllrl tree_6lllrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lllr : everyKey (rowOK 5 tree_5) tree_6lllr = true := by
  change (_ && everyKey _ tree_6lllrl && everyKey _ tree_6lllrr) = true
  rw [ok_tree_6lllrl, ok_tree_6lllrr]
  decide +kernel
def tree_6lll : BinaryTree (List W) := .node [v923,v0,v1,v2,v3,v4,v5] tree_6llll tree_6lllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lll : everyKey (rowOK 5 tree_5) tree_6lll = true := by
  change (_ && everyKey _ tree_6llll && everyKey _ tree_6lllr) = true
  rw [ok_tree_6llll, ok_tree_6lllr]
  decide +kernel
def tree_6llrll : BinaryTree (List W) := (.node [v219,v0,v1,v2,v3,v4,v34] (.node [v924,v0,v1,v2,v3,v4,v5] (.node [v222,v10,v0,v1,v2,v3,v4] (.node [v215,v0,v1,v2,v3,v4,v5] (.node [v19,v207,v1,v2,v3,v5] (.node [v19,v207,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v925,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v926,v0,v1,v2,v3,v4,v5] (.node [v927,v0,v1,v2,v3,v4,v5] (.node [v222,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v928,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v219,v221,v0,v2,v3,v4,v5] (.node [v219,v10,v0,v1,v2,v3,v4] (.node [v225,v0,v1,v2,v3,v4,v5] (.node [v225,v10,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v219,v221,v0,v1,v2,v3,v5] .nil .nil)) (.node [v219,v0,v265,v2,v3,v4,v5] (.node [v219,v211,v0,v1,v2,v3,v5] (.node [v219,v221,v0,v2,v3,v5] .nil .nil) .nil) (.node [v219,v0,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v17,v211,v0,v1,v2,v3,v5] (.node [v227,v0,v1,v2,v3,v4,v5] (.node [v929,v0,v1,v2,v3,v4,v5] (.node [v930,v0,v1,v2,v3,v4,v5] (.node [v219,v0,v1,v2,v3,v132,v5] .nil .nil) .nil) (.node [v227,v10,v0,v1,v2,v3,v4] .nil .nil)) (.node [v17,v226,v0,v1,v3,v4,v5] (.node [v17,v226,v0,v1,v2,v3,v5] (.node [v17,v10,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v17,v226,v0,v1,v3,v5] .nil .nil))) (.node [v17,v0,v1,v2,v3,v5,v34] (.node [v17,v0,v1,v2,v3,v4,v34] (.node [v17,v0,v1,v2,v3,v4,v5] (.node [v17,v0,v1,v233,v3,v4,v5] .nil .nil) .nil) (.node [v17,v0,v1,v2,v3,v267,v5] .nil .nil)) (.node [v234,v0,v1,v2,v3,v4,v5] (.node [v235,v0,v1,v2,v3,v4,v5] (.node [v17,v0,v1,v2,v3,v34] .nil .nil) .nil) (.node [v237,v10,v0,v1,v2,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llrll : everyKey (rowOK 5 tree_5) tree_6llrll = true := by decide +kernel
def tree_6llrlr : BinaryTree (List W) := (.node [v10,v254,v0,v1,v2,v3,v4] (.node [v229,v0,v1,v2,v3,v4,v5] (.node [v229,v230,v0,v1,v2,v5] (.node [v229,v230,v0,v1,v2,v3,v5] (.node [v229,v244,v0,v1,v2,v4,v5] (.node [v229,v10,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v229,v230,v0,v1,v2,v4,v5] .nil .nil)) (.node [v229,v260,v0,v1,v2,v4,v5] (.node [v229,v255,v0,v1,v2,v4,v5] (.node [v229,v253,v0,v1,v2,v4,v5] .nil .nil) .nil) (.node [v229,v0,v1,v2,v268,v4,v5] .nil .nil))) (.node [v931,v0,v1,v2,v3,v4,v5] (.node [v229,v0,v1,v2,v103,v4,v5] (.node [v229,v0,v1,v2,v3,v121,v5] (.node [v229,v0,v1,v2,v3,v4,v34] .nil .nil) .nil) (.node [v229,v0,v1,v2,v112,v4,v5] .nil .nil)) (.node [v10,v10,v0,v1,v2,v3,v4] (.node [v248,v0,v1,v2,v3,v4,v5] (.node [v249,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v10,v244,v0,v1,v2,v3,v4] .nil .nil)))) (.node [v10,v251,v0,v1,v2,v3,v4] (.node [v10,v45,v0,v1,v2,v3,v4] (.node [v10,v195,v0,v1,v2,v3,v4] (.node [v10,v230,v0,v1,v2,v3,v4] (.node [v10,v252,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v10,v32,v0,v1,v2,v3,v4] .nil .nil)) (.node [v10,v175,v0,v1,v2,v3,v4] (.node [v10,v226,v0,v1,v2,v3,v4] (.node [v10,v253,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v10,v242,v0,v1,v2,v3,v4] .nil .nil))) (.node [v10,v258,v0,v1,v2,v3,v4] (.node [v10,v221,v0,v1,v2,v3,v4] (.node [v10,v255,v0,v1,v2,v3,v4] (.node [v10,v54,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v10,v168,v0,v1,v2,v3,v4] .nil .nil)) (.node [v10,v211,v0,v1,v2,v3,v4] (.node [v10,v260,v0,v1,v2,v3,v4] .nil .nil) (.node [v10,v84,v0,v1,v2,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llrlr : everyKey (rowOK 5 tree_5) tree_6llrlr = true := by decide +kernel
def tree_6llrl : BinaryTree (List W) := .node [v237,v0,v1,v2,v3,v4,v5] tree_6llrll tree_6llrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llrl : everyKey (rowOK 5 tree_5) tree_6llrl = true := by
  change (_ && everyKey _ tree_6llrll && everyKey _ tree_6llrlr) = true
  rw [ok_tree_6llrll, ok_tree_6llrlr]
  decide +kernel
def tree_6llrrl : BinaryTree (List W) := (.node [v10,v0,v1,v2,v202,v3,v4] (.node [v10,v0,v197,v1,v2,v3,v4] (.node [v10,v0,v243,v1,v2,v3,v4] (.node [v10,v0,v207,v1,v2,v3,v4] (.node [v10,v0,v245,v1,v2,v3,v4] (.node [v10,v0,v209,v1,v2,v3,v4] .nil .nil) .nil) (.node [v10,v0,v153,v1,v2,v3,v4] .nil .nil)) (.node [v10,v0,v102,v1,v2,v3,v4] (.node [v10,v0,v89,v1,v2,v3,v4] (.node [v10,v0,v259,v1,v2,v3,v4] .nil .nil) .nil) (.node [v10,v0,v265,v1,v2,v3,v4] .nil .nil))) (.node [v10,v0,v1,v99,v2,v3,v4] (.node [v10,v0,v1,v280,v2,v3,v4] (.node [v10,v0,v1,v130,v2,v3,v4] (.node [v10,v0,v388,v1,v2,v3,v4] .nil .nil) .nil) (.node [v10,v0,v1,v233,v2,v3,v4] .nil .nil)) (.node [v10,v0,v1,v2,v263,v3,v4] (.node [v10,v0,v1,v2,v228,v3,v4] (.node [v10,v0,v1,v365,v2,v3,v4] .nil .nil) .nil) (.node [v10,v0,v1,v2,v268,v3,v4] .nil .nil)))) (.node [v10,v0,v1,v2,v3,v4,v132] (.node [v10,v0,v1,v2,v3,v112,v4] (.node [v10,v0,v1,v2,v3,v261,v4] (.node [v10,v0,v1,v2,v3,v119,v4] (.node [v10,v0,v1,v2,v325,v3,v4] .nil .nil) .nil) (.node [v10,v0,v1,v2,v3,v103,v4] .nil .nil)) (.node [v10,v0,v1,v2,v3,v4,v4] (.node [v10,v0,v1,v2,v3,v4] (.node [v10,v0,v1,v2,v3,v293,v4] .nil .nil) .nil) (.node [v10,v0,v1,v2,v3,v4,v257] .nil .nil))) (.node [v10,v0,v1,v2,v3,v4,v389] (.node [v10,v0,v1,v2,v3,v4,v5] (.node [v10,v0,v1,v2,v3,v4,v121] (.node [v10,v0,v1,v2,v3,v4,v267] .nil .nil) .nil) (.node [v10,v0,v1,v2,v3,v4,v455] .nil .nil)) (.node [v10,v0,v1,v2,v3,v4,v305] (.node [v10,v0,v1,v2,v3,v4,v364] .nil .nil) (.node [v10,v0,v1,v2,v3,v4,v34] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llrrl : everyKey (rowOK 5 tree_5) tree_6llrrl = true := by decide +kernel
def tree_6llrrr : BinaryTree (List W) := (.node [v932,v0,v1,v2,v3,v4,v5] (.node [v29,v0,v1,v2,v3,v4,v5] (.node [v286,v0,v1,v2,v3,v4,v5] (.node [v10,v0,v1,v2,v3,v34] (.node [v10,v0,v1,v2,v3,v5,v34] (.node [v10,v0,v1,v2,v3,v4,v189] .nil .nil) .nil) (.node [v282,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v24,v0,v1,v2,v3,v5] (.node [v24,v0,v1,v2,v3,v4,v5] (.node [v933,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v24,v0,v1,v2,v3,v5,v188] .nil .nil))) (.node [v934,v0,v1,v2,v3,v4,v5] (.node [v281,v0,v1,v2,v3,v4,v5] (.node [v29,v0,v1,v2,v3,v5,v189] (.node [v29,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v290,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v935,v0,v1,v2,v3,v4,v5] (.node [v936,v0,v1,v2,v3,v4,v5] (.node [v937,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v938,v0,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v244,v0,v245,v1,v2,v4,v5] (.node [v300,v0,v1,v2,v3,v4,v5] (.node [v296,v0,v1,v2,v3,v4,v5] (.node [v939,v0,v1,v2,v3,v4,v5] (.node [v940,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v941,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v244,v252,v0,v1,v2,v4,v5] (.node [v244,v254,v0,v1,v2,v4,v5] (.node [v942,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v244,v260,v1,v2,v3,v4,v5] .nil .nil))) (.node [v244,v0,v1,v2,v261,v4,v5] (.node [v244,v0,v1,v2,v3,v4,v5] (.node [v244,v0,v1,v280,v2,v4,v5] (.node [v244,v0,v102,v1,v2,v4,v5] .nil .nil) .nil) (.node [v244,v0,v1,v2,v3,v4,v34] .nil .nil)) (.node [v244,v0,v1,v2,v4,v5,v305] (.node [v244,v0,v1,v2,v4,v121,v5] .nil .nil) (.node [v244,v245,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llrrr : everyKey (rowOK 5 tree_5) tree_6llrrr = true := by decide +kernel
def tree_6llrr : BinaryTree (List W) := .node [v10,v0,v1,v2,v3,v4,v188] tree_6llrrl tree_6llrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llrr : everyKey (rowOK 5 tree_5) tree_6llrr = true := by
  change (_ && everyKey _ tree_6llrrl && everyKey _ tree_6llrrr) = true
  rw [ok_tree_6llrrl, ok_tree_6llrrr]
  decide +kernel
def tree_6llr : BinaryTree (List W) := .node [v10,v449,v0,v1,v2,v3,v4] tree_6llrl tree_6llrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llr : everyKey (rowOK 5 tree_5) tree_6llr = true := by
  change (_ && everyKey _ tree_6llrl && everyKey _ tree_6llrr) = true
  rw [ok_tree_6llrl, ok_tree_6llrr]
  decide +kernel
def tree_6ll : BinaryTree (List W) := .node [v19,v0,v1,v2,v3,v34] tree_6lll tree_6llr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6ll : everyKey (rowOK 5 tree_5) tree_6ll = true := by
  change (_ && everyKey _ tree_6lll && everyKey _ tree_6llr) = true
  rw [ok_tree_6lll, ok_tree_6llr]
  decide +kernel
def tree_6lrlll : BinaryTree (List W) := (.node [v943,v0,v1,v2,v3,v4,v5] (.node [v254,v251,v0,v2,v3,v4,v5] (.node [v944,v0,v1,v2,v3,v4,v5] (.node [v945,v0,v1,v2,v3,v4,v5] (.node [v303,v0,v1,v2,v3,v4,v5] (.node [v304,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v946,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v947,v0,v1,v2,v3,v4,v5] (.node [v948,v0,v1,v2,v3,v4,v5] (.node [v949,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v950,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v254,v0,v89,v2,v3,v4,v5] (.node [v254,v255,v0,v2,v4,v5] (.node [v254,v255,v0,v2,v3,v4,v5] (.node [v254,v255,v0,v1,v2,v4,v5] .nil .nil) .nil) (.node [v254,v260,v0,v1,v2,v4,v5] .nil .nil)) (.node [v254,v0,v1,v2,v3,v4,v34] (.node [v254,v0,v1,v2,v3,v4,v5] (.node [v254,v0,v102,v2,v3,v4,v5] .nil .nil) .nil) (.node [v254,v0,v1,v2,v103,v4,v5] .nil .nil)))) (.node [v252,v0,v89,v1,v3,v4,v5] (.node [v252,v253,v0,v1,v2,v4,v5] (.node [v951,v0,v1,v2,v3,v4,v5] (.node [v316,v0,v1,v2,v3,v4,v5] (.node [v952,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v252,v32,v0,v1,v3,v4,v5] .nil .nil)) (.node [v252,v255,v0,v1,v2,v4,v5] (.node [v252,v253,v0,v1,v4,v5] (.node [v252,v253,v0,v1,v3,v4,v5] .nil .nil) .nil) (.node [v252,v260,v0,v1,v2,v4,v5] .nil .nil))) (.node [v252,v0,v1,v2,v112,v4,v5] (.node [v252,v0,v1,v2,v3,v4,v34] (.node [v252,v0,v1,v2,v3,v4,v5] (.node [v252,v0,v1,v280,v3,v4,v5] .nil .nil) .nil) (.node [v252,v0,v1,v2,v103,v4,v5] .nil .nil)) (.node [v321,v0,v1,v2,v3,v4,v5] (.node [v953,v0,v1,v2,v3,v4,v5] (.node [v954,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v230,v211,v0,v1,v2,v3,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrlll : everyKey (rowOK 5 tree_5) tree_6lrlll = true := by decide +kernel
def tree_6lrllr : BinaryTree (List W) := (.node [v955,v0,v1,v2,v3,v4,v5] (.node [v30,v0,v1,v2,v3,v5] (.node [v230,v0,v1,v2,v3,v5,v34] (.node [v230,v0,v1,v2,v3,v4,v41] (.node [v230,v0,v1,v2,v3,v4,v5] (.node [v230,v0,v1,v2,v3,v35,v4] .nil .nil) .nil) (.node [v230,v0,v1,v2,v3,v4,v34] .nil .nil)) (.node [v30,v0,v1,v2,v325,v3,v5] (.node [v230,v0,v1,v2,v4,v121,v5] (.node [v230,v0,v1,v2,v3,v34] .nil .nil) .nil) (.node [v30,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v195,v0,v1,v2,v3,v4,v5] (.node [v195,v449,v0,v1,v2,v3,v4] (.node [v956,v0,v1,v2,v3,v4,v5] (.node [v957,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v195,v0,v1,v2,v325,v3,v4] .nil .nil)) (.node [v958,v0,v1,v2,v3,v4,v5] (.node [v195,v0,v1,v2,v4,v5,v305] (.node [v195,v0,v1,v2,v3,v4,v34] .nil .nil) .nil) (.node [v959,v0,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v330,v0,v1,v2,v3,v4,v5] (.node [v8,v0,v1,v2,v4,v5] (.node [v319,v0,v1,v2,v3,v4,v5] (.node [v157,v0,v1,v2,v3,v4,v34] (.node [v157,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v8,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v37,v0,v1,v2,v4,v5] (.node [v37,v0,v1,v2,v3,v4,v5] (.node [v8,v0,v1,v2,v4,v5,v188] .nil .nil) .nil) (.node [v37,v0,v1,v2,v4,v5,v189] .nil .nil))) (.node [v960,v0,v1,v2,v3,v4,v5] (.node [v38,v0,v1,v2,v3,v4,v5] (.node [v38,v0,v1,v2,v3,v4] (.node [v38,v0,v1,v2,v268,v3,v4] .nil .nil) .nil) (.node [v961,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v340,v0,v1,v2,v3,v4,v5] (.node [v962,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v963,v0,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrllr : everyKey (rowOK 5 tree_5) tree_6lrllr = true := by decide +kernel
def tree_6lrll : BinaryTree (List W) := .node [v230,v0,v1,v2,v268,v3,v5] tree_6lrlll tree_6lrllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrll : everyKey (rowOK 5 tree_5) tree_6lrll = true := by
  change (_ && everyKey _ tree_6lrlll && everyKey _ tree_6lrllr) = true
  rw [ok_tree_6lrlll, ok_tree_6lrllr]
  decide +kernel
def tree_6lrlrl : BinaryTree (List W) := (.node [v964,v0,v1,v2,v3,v4,v5] (.node [v32,v54,v0,v1,v3,v4,v5] (.node [v32,v226,v0,v1,v3,v4,v5] (.node [v965,v0,v1,v2,v3,v4,v5] (.node [v966,v0,v1,v2,v3,v4,v5] (.node [v967,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v968,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v32,v251,v0,v2,v3,v4,v5] (.node [v32,v251,v0,v1,v3,v4,v5] (.node [v32,v242,v0,v1,v3,v4,v5] .nil .nil) .nil) (.node [v32,v251,v0,v3,v4,v5] .nil .nil))) (.node [v32,v0,v1,v2,v3,v4,v34] (.node [v32,v0,v1,v2,v78,v4,v5] (.node [v32,v0,v1,v233,v3,v4,v5] (.node [v32,v0,v89,v2,v3,v4,v5] .nil .nil) .nil) (.node [v32,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v32,v0,v1,v3,v112,v4,v5] (.node [v32,v0,v1,v263,v3,v4,v5] (.node [v32,v0,v1,v2,v83,v4,v5] .nil .nil) .nil) (.node [v969,v0,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v45,v1,v2,v3,v4,v5,v189] (.node [v45,v0,v1,v2,v146,v4,v5] (.node [v45,v0,v259,v2,v3,v4,v5] (.node [v45,v258,v1,v2,v3,v4,v5] (.node [v45,v251,v0,v2,v3,v4,v5] .nil .nil) .nil) (.node [v45,v0,v89,v2,v3,v4,v5] .nil .nil)) (.node [v45,v0,v1,v2,v149,v4,v5] (.node [v45,v0,v1,v2,v3,v4,v34] (.node [v45,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v45,v0,v2,v3,v4,v5,v189] .nil .nil))) (.node [v352,v0,v1,v2,v3,v4,v5] (.node [v970,v0,v1,v2,v3,v4,v5] (.node [v971,v0,v1,v2,v3,v4,v5] (.node [v45,v2,v3,v4,v5,v189] .nil .nil) .nil) (.node [v972,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v973,v0,v1,v2,v3,v4,v5] (.node [v974,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v353,v0,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrlrl : everyKey (rowOK 5 tree_5) tree_6lrlrl = true := by decide +kernel
def tree_6lrlrr : BinaryTree (List W) := (.node [v226,v0,v1,v2,v86,v3,v4] (.node [v253,v0,v1,v3,v112,v4,v5] (.node [v253,v0,v60,v2,v3,v4,v5] (.node [v975,v0,v1,v2,v3,v4,v5] (.node [v976,v0,v1,v2,v3,v4,v5] (.node [v356,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v977,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v253,v0,v1,v2,v3,v4,v34] (.node [v253,v0,v1,v2,v3,v4,v5] (.node [v253,v0,v1,v280,v2,v4,v5] .nil .nil) .nil) (.node [v253,v0,v1,v2,v4,v121,v5] .nil .nil))) (.node [v44,v0,v1,v2,v4,v5] (.node [v44,v0,v1,v233,v2,v4,v5] (.node [v978,v0,v1,v2,v3,v4,v5] (.node [v253,v0,v61,v2,v3,v4,v5] .nil .nil) .nil) (.node [v44,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v226,v0,v89,v1,v3,v4,v5] (.node [v979,v0,v1,v2,v3,v4,v5] (.node [v980,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v226,v0,v1,v233,v2,v3,v5] .nil .nil)))) (.node [v981,v0,v1,v2,v3,v4,v5] (.node [v256,v0,v1,v2,v3,v4,v5] (.node [v226,v0,v1,v2,v3,v4,v34] (.node [v226,v0,v1,v2,v3,v4,v59] (.node [v226,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v226,v0,v1,v3,v4,v267,v5] .nil .nil)) (.node [v43,v0,v1,v3,v4,v5] (.node [v43,v0,v1,v3,v4,v132,v5] (.node [v43,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v982,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v175,v0,v1,v2,v3,v50,v5] (.node [v175,v0,v1,v2,v3,v4,v5] (.node [v175,v0,v1,v365,v2,v3,v4] (.node [v175,v0,v1,v51,v2,v3,v5] .nil .nil) .nil) (.node [v175,v0,v1,v2,v3,v4,v34] .nil .nil)) (.node [v983,v0,v1,v2,v3,v4,v5] (.node [v175,v0,v1,v3,v4,v5,v364] .nil .nil) (.node [v984,v0,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrlrr : everyKey (rowOK 5 tree_5) tree_6lrlrr = true := by decide +kernel
def tree_6lrlr : BinaryTree (List W) := .node [v350,v0,v1,v2,v3,v4,v5] tree_6lrlrl tree_6lrlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrlr : everyKey (rowOK 5 tree_5) tree_6lrlr = true := by
  change (_ && everyKey _ tree_6lrlrl && everyKey _ tree_6lrlrr) = true
  rw [ok_tree_6lrlrl, ok_tree_6lrlrr]
  decide +kernel
def tree_6lrl : BinaryTree (List W) := .node [v985,v0,v1,v2,v3,v4,v5] tree_6lrll tree_6lrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrl : everyKey (rowOK 5 tree_5) tree_6lrl = true := by
  change (_ && everyKey _ tree_6lrll && everyKey _ tree_6lrlr) = true
  rw [ok_tree_6lrll, ok_tree_6lrlr]
  decide +kernel
def tree_6lrrll : BinaryTree (List W) := (.node [v52,v0,v1,v233,v2,v3,v4] (.node [v48,v0,v1,v3,v4,v5] (.node [v242,v0,v1,v3,v4,v5,v188] (.node [v242,v0,v1,v2,v3,v4,v5] (.node [v242,v0,v89,v1,v3,v4,v5] (.node [v242,v0,v243,v1,v3,v4,v5] .nil .nil) .nil) (.node [v242,v0,v1,v2,v3,v4,v34] .nil .nil)) (.node [v317,v0,v1,v2,v3,v4,v5] (.node [v242,v243,v1,v3,v4,v5] (.node [v242,v243,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v48,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v162,v0,v1,v2,v3,v4,v34] (.node [v986,v0,v1,v2,v3,v4,v5] (.node [v987,v0,v1,v2,v3,v4,v5] (.node [v48,v0,v1,v3,v4,v5,v189] .nil .nil) .nil) (.node [v162,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v988,v0,v1,v2,v3,v4,v5] (.node [v989,v0,v1,v2,v3,v4,v5] (.node [v990,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v367,v0,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v991,v0,v1,v2,v3,v4,v5] (.node [v992,v0,v1,v2,v3,v4,v5] (.node [v993,v0,v1,v2,v3,v4,v5] (.node [v52,v0,v1,v2,v3,v4,v5] (.node [v52,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v371,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v373,v0,v1,v2,v3,v4,v5] (.node [v994,v0,v1,v2,v3,v4,v5] (.node [v995,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v372,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v251,v0,v1,v2,v3,v4,v34] (.node [v251,v0,v89,v1,v3,v4,v5] (.node [v251,v258,v0,v2,v3,v4,v5] (.node [v996,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v251,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v251,v0,v2,v3,v103,v4,v5] (.node [v251,v0,v2,v263,v3,v4,v5] .nil .nil) (.node [v997,v0,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrrll : everyKey (rowOK 5 tree_5) tree_6lrrll = true := by decide +kernel
def tree_6lrrlr : BinaryTree (List W) := (.node [v255,v0,v245,v1,v2,v4,v5] (.node [v998,v0,v1,v2,v3,v4,v5] (.node [v54,v0,v1,v3,v4,v5,v188] (.node [v54,v0,v1,v2,v3,v4,v5] (.node [v54,v0,v89,v1,v3,v4,v5] (.node [v54,v0,v243,v1,v3,v4,v5] .nil .nil) .nil) (.node [v54,v0,v1,v2,v3,v4,v34] .nil .nil)) (.node [v999,v0,v1,v2,v3,v4,v5] (.node [v54,v1,v3,v4,v5,v188] (.node [v54,v1,v2,v3,v4,v5,v188] .nil .nil) .nil) (.node [v1000,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v381,v0,v1,v2,v3,v4,v5] (.node [v1001,v0,v1,v2,v3,v4,v5] (.node [v1002,v0,v1,v2,v3,v4,v5] (.node [v1003,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v1004,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v1005,v0,v1,v2,v3,v4,v5] (.node [v1006,v0,v1,v2,v3,v4,v5] (.node [v1007,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v1008,v0,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v255,v0,v2,v3,v103,v4,v5] (.node [v255,v0,v1,v2,v3,v4,v34] (.node [v255,v0,v1,v280,v2,v4,v5] (.node [v255,v0,v102,v1,v2,v4,v5] (.node [v255,v0,v75,v1,v3,v4,v5] .nil .nil) .nil) (.node [v255,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v255,v0,v1,v2,v4,v5,v305] (.node [v255,v0,v1,v2,v4,v121,v5] (.node [v255,v0,v1,v2,v261,v4,v5] .nil .nil) .nil) (.node [v255,v0,v1,v79,v3,v4,v5] .nil .nil))) (.node [v66,v0,v1,v2,v3,v4,v5] (.node [v67,v0,v1,v2,v4,v5] (.node [v67,v0,v1,v2,v3,v4,v5] (.node [v67,v0,v388,v1,v2,v4,v5] .nil .nil) .nil) (.node [v66,v0,v265,v1,v2,v4,v5] .nil .nil)) (.node [v395,v0,v1,v2,v3,v4,v5] (.node [v66,v0,v1,v2,v4,v5] .nil .nil) (.node [v394,v0,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrrlr : everyKey (rowOK 5 tree_5) tree_6lrrlr = true := by decide +kernel
def tree_6lrrl : BinaryTree (List W) := .node [v1009,v0,v1,v2,v3,v4,v5] tree_6lrrll tree_6lrrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrrl : everyKey (rowOK 5 tree_5) tree_6lrrl = true := by
  change (_ && everyKey _ tree_6lrrll && everyKey _ tree_6lrrlr) = true
  rw [ok_tree_6lrrll, ok_tree_6lrrlr]
  decide +kernel
def tree_6lrrrl : BinaryTree (List W) := (.node [v258,v0,v89,v2,v3,v4,v5] (.node [v64,v0,v1,v2,v3,v5] (.node [v221,v0,v1,v2,v3,v5,v34] (.node [v221,v0,v1,v2,v3,v4,v74] (.node [v221,v0,v1,v2,v3,v4,v5] (.node [v221,v0,v1,v73,v2,v3,v4] .nil .nil) .nil) (.node [v221,v0,v1,v2,v3,v4,v34] .nil .nil)) (.node [v64,v0,v388,v1,v2,v3,v5] (.node [v221,v0,v2,v3,v4,v132,v5] (.node [v221,v0,v1,v2,v3,v34] .nil .nil) .nil) (.node [v64,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v168,v0,v1,v2,v3,v4,v34] (.node [v168,v0,v388,v1,v2,v3,v4] (.node [v1010,v0,v1,v2,v3,v4,v5] (.node [v1011,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v168,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v1012,v0,v1,v2,v3,v4,v5] (.node [v1013,v0,v1,v2,v3,v4,v5] (.node [v168,v0,v2,v3,v4,v5,v389] .nil .nil) .nil) (.node [v258,v0,v259,v2,v3,v4,v5] .nil .nil)))) (.node [v1014,v0,v1,v2,v3,v4,v5] (.node [v258,v259,v2,v3,v4,v5] (.node [v258,v0,v2,v3,v4,v5,v189] (.node [v258,v0,v1,v2,v3,v4,v34] (.node [v258,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v258,v259,v1,v2,v3,v4,v5] .nil .nil)) (.node [v68,v0,v2,v3,v4,v5] (.node [v68,v0,v1,v2,v3,v4,v5] (.node [v341,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v68,v0,v2,v3,v4,v5,v188] .nil .nil))) (.node [v1015,v0,v1,v2,v3,v4,v5] (.node [v62,v0,v1,v2,v3,v4,v5] (.node [v1016,v0,v1,v2,v3,v4,v5] (.node [v402,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v62,v0,v1,v2,v3,v4,v34] .nil .nil)) (.node [v1017,v0,v1,v2,v3,v4,v5] (.node [v1018,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v1019,v0,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrrrl : everyKey (rowOK 5 tree_5) tree_6lrrrl = true := by decide +kernel
def tree_6lrrrr : BinaryTree (List W) := (.node [v1020,v0,v1,v2,v3,v4,v5] (.node [v260,v0,v245,v1,v2,v4,v5] (.node [v1021,v0,v1,v2,v3,v4,v5] (.node [v1022,v0,v1,v2,v3,v4,v5] (.node [v53,v0,v1,v2,v3,v4,v5] (.node [v53,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v409,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v413,v0,v1,v2,v3,v4,v5] (.node [v407,v0,v1,v2,v3,v4,v5] (.node [v411,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v313,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v260,v0,v1,v2,v261,v4,v5] (.node [v260,v0,v1,v2,v3,v4,v5] (.node [v260,v0,v1,v280,v2,v4,v5] (.node [v260,v0,v102,v1,v2,v4,v5] .nil .nil) .nil) (.node [v260,v0,v1,v2,v3,v4,v34] .nil .nil)) (.node [v260,v1,v2,v3,v261,v4,v5] (.node [v260,v0,v1,v2,v4,v5,v305] (.node [v260,v0,v1,v2,v4,v121,v5] .nil .nil) .nil) (.node [v260,v1,v2,v261,v4,v5] .nil .nil)))) (.node [v1023,v0,v1,v2,v3,v4,v5] (.node [v81,v0,v1,v2,v4,v5] (.node [v81,v0,v153,v1,v2,v4,v5] (.node [v1024,v0,v1,v2,v3,v4,v5] (.node [v1025,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v81,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v80,v0,v1,v2,v3,v4,v5] (.node [v80,v0,v207,v1,v2,v4,v5] (.node [v425,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v80,v0,v1,v2,v4,v5] .nil .nil))) (.node [v211,v0,v207,v1,v2,v3,v5] (.node [v1026,v0,v1,v2,v3,v4,v5] (.node [v1027,v0,v1,v2,v3,v4,v5] (.node [v428,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v431,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v211,v0,v265,v1,v2,v3,v5] (.node [v211,v0,v137,v1,v2,v3,v4] .nil .nil) (.node [v211,v0,v1,v233,v2,v3,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrrrr : everyKey (rowOK 5 tree_5) tree_6lrrrr = true := by decide +kernel
def tree_6lrrr : BinaryTree (List W) := .node [v53,v0,v265,v1,v2,v3,v4] tree_6lrrrl tree_6lrrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrrr : everyKey (rowOK 5 tree_5) tree_6lrrr = true := by
  change (_ && everyKey _ tree_6lrrrl && everyKey _ tree_6lrrrr) = true
  rw [ok_tree_6lrrrl, ok_tree_6lrrrr]
  decide +kernel
def tree_6lrr : BinaryTree (List W) := .node [v221,v0,v265,v1,v2,v3,v5] tree_6lrrl tree_6lrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrr : everyKey (rowOK 5 tree_5) tree_6lrr = true := by
  change (_ && everyKey _ tree_6lrrl && everyKey _ tree_6lrrr) = true
  rw [ok_tree_6lrrl, ok_tree_6lrrr]
  decide +kernel
def tree_6lr : BinaryTree (List W) := .node [v242,v54,v1,v2,v3,v4,v5] tree_6lrl tree_6lrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lr : everyKey (rowOK 5 tree_5) tree_6lr = true := by
  change (_ && everyKey _ tree_6lrl && everyKey _ tree_6lrr) = true
  rw [ok_tree_6lrl, ok_tree_6lrr]
  decide +kernel
def tree_6l : BinaryTree (List W) := .node [v244,v245,v1,v2,v4,v5] tree_6ll tree_6lr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6l : everyKey (rowOK 5 tree_5) tree_6l = true := by
  change (_ && everyKey _ tree_6ll && everyKey _ tree_6lr) = true
  rw [ok_tree_6ll, ok_tree_6lr]
  decide +kernel
def tree_6rllll : BinaryTree (List W) := (.node [v1028,v0,v1,v2,v3,v4,v5] (.node [v438,v0,v1,v2,v3,v4,v5] (.node [v211,v0,v1,v2,v3,v5,v34] (.node [v211,v0,v1,v2,v3,v257,v5] (.node [v211,v0,v1,v2,v3,v4,v34] (.node [v211,v0,v1,v2,v3,v4,v125] .nil .nil) .nil) (.node [v211,v0,v1,v2,v3,v121,v5] .nil .nil)) (.node [v211,v1,v2,v3,v257,v5] (.node [v211,v1,v2,v3,v4,v257,v5] (.node [v211,v0,v1,v2,v3,v34] .nil .nil) .nil) (.node [v439,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v150,v0,v1,v2,v3,v5] (.node [v150,v0,v153,v1,v2,v3,v5] (.node [v84,v0,v1,v2,v3,v4,v5] (.node [v437,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v150,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v448,v0,v1,v2,v3,v4,v5] (.node [v442,v0,v1,v2,v3,v4,v5] (.node [v1029,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v1030,v0,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v449,v0,v1,v2,v3,v4,v34] (.node [v449,v0,v388,v1,v2,v3,v4] (.node [v1031,v0,v1,v2,v3,v4,v5] (.node [v1032,v0,v1,v2,v3,v4,v5] (.node [v447,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v449,v0,v153,v1,v2,v3,v4] .nil .nil)) (.node [v449,v0,v1,v2,v3,v4,v455] (.node [v449,v0,v1,v2,v3,v4,v5] (.node [v449,v0,v1,v365,v2,v3,v4] .nil .nil) .nil) (.node [v449,v0,v1,v2,v3,v4,v305] .nil .nil))) (.node [v1033,v0,v1,v2,v3,v4,v5] (.node [v1034,v0,v1,v2,v3,v4,v5] (.node [v449,v1,v2,v3,v4,v455] (.node [v449,v1,v2,v3,v4,v5,v455] .nil .nil) .nil) (.node [v1035,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v1036,v0,v1,v2,v3,v4,v5] (.node [v1037,v0,v1,v2,v3,v4,v5] (.node [v1038,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v1039,v0,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rllll : everyKey (rowOK 5 tree_5) tree_6rllll = true := by decide +kernel
def tree_6rlllr : BinaryTree (List W) := (.node [v0,v133,v1,v2,v3,v4,v5] (.node [v0,v1040,v1,v2,v3,v4,v5] (.node [v0,v400,v1,v2,v3,v4,v5] (.node [v210,v0,v1,v2,v3,v4,v34] (.node [v210,v0,v1,v2,v3,v4,v5] (.node [v1041,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v1042,v1,v2,v3,v4,v5] (.node [v0,v1043,v1,v2,v3,v4,v5] (.node [v0,v1044,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v360,v1,v2,v3,v4,v5] .nil .nil))) (.node [v0,v165,v1,v2,v3,v4,v5] (.node [v0,v414,v1,v2,v3,v4,v5] (.node [v0,v1045,v1,v2,v3,v4,v5] (.node [v0,v1046,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v432,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v133,v207,v1,v2,v3,v4] (.node [v0,v412,v1,v2,v3,v4,v5] (.node [v0,v164,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v133,v1,v2,v3,v4] .nil .nil)))) (.node [v0,v127,v1,v2,v3,v4,v5] (.node [v0,v136,v1,v2,v3,v4,v5] (.node [v0,v212,v1,v2,v3,v4,v5] (.node [v0,v213,v1,v2,v3,v4,v5] (.node [v0,v209,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v136,v245,v1,v2,v3,v5] .nil .nil)) (.node [v0,v127,v245,v1,v2,v3,v4] (.node [v0,v433,v1,v2,v3,v4,v5] (.node [v0,v136,v1,v2,v3,v5] .nil .nil) .nil) (.node [v0,v127,v1,v2,v3,v4] .nil .nil))) (.node [v0,v1047,v1,v2,v3,v4,v5] (.node [v0,v302,v1,v2,v3,v4,v5] (.node [v0,v301,v1,v2,v3,v4,v5] (.node [v0,v454,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1048,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v1049,v1,v2,v3,v4,v5] (.node [v0,v1050,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v245,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlllr : everyKey (rowOK 5 tree_5) tree_6rlllr = true := by decide +kernel
def tree_6rlll : BinaryTree (List W) := .node [v1051,v0,v1,v2,v3,v4,v5] tree_6rllll tree_6rlllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlll : everyKey (rowOK 5 tree_5) tree_6rlll = true := by
  change (_ && everyKey _ tree_6rllll && everyKey _ tree_6rlllr) = true
  rw [ok_tree_6rllll, ok_tree_6rlllr]
  decide +kernel
def tree_6rllrl : BinaryTree (List W) := (.node [v0,v153,v1,v2,v3,v4,v34] (.node [v0,v1052,v1,v2,v3,v4,v5] (.node [v0,v327,v1,v2,v3,v4,v5] (.node [v0,v245,v1,v2,v103,v4,v5] (.node [v0,v245,v1,v2,v3,v139,v5] (.node [v0,v245,v1,v2,v3,v4,v34] .nil .nil) .nil) (.node [v0,v484,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v1053,v1,v2,v3,v4,v5] (.node [v0,v1054,v1,v2,v3,v4,v5] (.node [v0,v324,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1055,v1,v2,v3,v4,v5] .nil .nil))) (.node [v0,v262,v1,v2,v3,v4,v5] (.node [v0,v207,v1,v2,v3,v4,v34] (.node [v0,v207,v1,v2,v3,v4,v140] (.node [v0,v207,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v207,v1,v2,v126,v4,v5] .nil .nil)) (.node [v0,v1056,v1,v2,v3,v4,v5] (.node [v0,v1057,v1,v2,v3,v4,v5] (.node [v0,v214,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v153,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v0,v259,v1,v2,v3,v4,v34] (.node [v0,v159,v1,v2,v3,v4,v34] (.node [v0,v152,v1,v2,v3,v4,v5] (.node [v0,v153,v1,v2,v141,v4,v5] (.node [v0,v153,v1,v2,v3,v85,v5] .nil .nil) .nil) (.node [v0,v159,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v243,v1,v2,v3,v4,v34] (.node [v0,v243,v1,v2,v3,v4,v5] (.node [v0,v1058,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v259,v1,v2,v3,v4,v5] .nil .nil))) (.node [v0,v1059,v1,v2,v3,v4,v5] (.node [v0,v1060,v1,v2,v3,v4,v5] (.node [v0,v1061,v1,v2,v3,v4,v5] (.node [v0,v1062,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1063,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v1064,v1,v2,v3,v4,v5] (.node [v0,v1065,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v1066,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rllrl : everyKey (rowOK 5 tree_5) tree_6rllrl = true := by decide +kernel
def tree_6rllrr : BinaryTree (List W) := (.node [v0,v1067,v1,v2,v3,v4,v5] (.node [v0,v1068,v1,v2,v3,v4,v5] (.node [v0,v89,v1,v263,v3,v4,v5] (.node [v0,v89,v1,v2,v3,v4,v5] (.node [v0,v89,v1,v233,v3,v4,v5] (.node [v0,v1069,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v89,v1,v2,v3,v4,v34] .nil .nil)) (.node [v0,v89,v2,v3,v103,v4,v5] (.node [v0,v89,v2,v263,v3,v4,v5] (.node [v0,v89,v1,v3,v112,v4,v5] .nil .nil) .nil) (.node [v0,v89,v263,v3,v4,v5] .nil .nil))) (.node [v0,v1070,v1,v2,v3,v4,v5] (.node [v0,v1071,v1,v2,v3,v4,v5] (.node [v0,v1072,v1,v2,v3,v4,v5] (.node [v0,v1073,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1074,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v137,v1,v2,v3,v4] (.node [v0,v493,v1,v2,v3,v4,v5] (.node [v0,v490,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v137,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v0,v102,v1,v2,v3,v4,v5] (.node [v0,v75,v1,v3,v4,v5] (.node [v0,v1075,v1,v2,v3,v4,v5] (.node [v0,v60,v2,v3,v4,v5] (.node [v0,v60,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v75,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v1076,v1,v2,v3,v4,v5] (.node [v0,v182,v1,v2,v3,v4,v5] (.node [v0,v240,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1077,v1,v2,v3,v4,v5] .nil .nil))) (.node [v0,v1078,v1,v2,v3,v4,v5] (.node [v0,v102,v2,v3,v103,v4,v5] (.node [v0,v102,v1,v2,v103,v4,v5] (.node [v0,v102,v1,v2,v3,v4,v34] .nil .nil) .nil) (.node [v0,v102,v2,v103,v4,v5] .nil .nil)) (.node [v0,v1079,v1,v2,v3,v4,v5] (.node [v0,v1080,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v1081,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rllrr : everyKey (rowOK 5 tree_5) tree_6rllrr = true := by decide +kernel
def tree_6rllr : BinaryTree (List W) := .node [v0,v1082,v1,v2,v3,v4,v5] tree_6rllrl tree_6rllrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rllr : everyKey (rowOK 5 tree_5) tree_6rllr = true := by
  change (_ && everyKey _ tree_6rllrl && everyKey _ tree_6rllrr) = true
  rw [ok_tree_6rllrl, ok_tree_6rllrr]
  decide +kernel
def tree_6rll : BinaryTree (List W) := .node [v0,v245,v1,v2,v3,v4,v138] tree_6rlll tree_6rllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rll : everyKey (rowOK 5 tree_5) tree_6rll = true := by
  change (_ && everyKey _ tree_6rlll && everyKey _ tree_6rllr) = true
  rw [ok_tree_6rlll, ok_tree_6rllr]
  decide +kernel
def tree_6rlrll : BinaryTree (List W) := (.node [v0,v1083,v1,v2,v3,v4,v5] (.node [v0,v265,v1,v2,v76,v4,v5] (.node [v0,v1084,v1,v2,v3,v4,v5] (.node [v0,v1085,v1,v2,v3,v4,v5] (.node [v0,v512,v1,v2,v3,v4,v5] (.node [v0,v513,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1086,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v265,v1,v2,v3,v4,v34] (.node [v0,v265,v1,v2,v3,v4,v72] (.node [v0,v265,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v265,v1,v2,v3,v132,v5] .nil .nil))) (.node [v0,v264,v1,v2,v3,v4,v5] (.node [v0,v1087,v1,v2,v3,v4,v5] (.node [v0,v265,v2,v3,v132,v5] (.node [v0,v265,v2,v3,v4,v132,v5] .nil .nil) .nil) (.node [v0,v197,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v1088,v1,v2,v3,v4,v5] (.node [v0,v1089,v1,v2,v3,v4,v5] (.node [v0,v383,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1090,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v0,v388,v2,v3,v4,v389] (.node [v0,v388,v1,v2,v3,v4,v389] (.node [v0,v388,v1,v2,v325,v3,v4] (.node [v0,v1091,v1,v2,v3,v4,v5] (.node [v0,v514,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v388,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v388,v1,v2,v71,v4,v5] (.node [v0,v388,v1,v2,v3,v69,v5] (.node [v0,v388,v1,v2,v3,v4,v34] .nil .nil) .nil) (.node [v0,v388,v2,v3,v4,v5,v389] .nil .nil))) (.node [v0,v1092,v1,v2,v3,v4,v5] (.node [v0,v379,v1,v2,v3,v4,v5] (.node [v0,v397,v1,v2,v3,v4,v5] (.node [v0,v1093,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1094,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v1095,v1,v2,v3,v4,v5] (.node [v0,v1096,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v520,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlrll : everyKey (rowOK 5 tree_5) tree_6rlrll = true := by decide +kernel
def tree_6rlrlr : BinaryTree (List W) := (.node [v0,v1,v239,v2,v3,v4,v5] (.node [v0,v1,v1097,v2,v3,v4,v5] (.node [v0,v1,v1,v2,v3,v4,v5] (.node [v0,v55,v2,v3,v4,v5] (.node [v0,v55,v1,v2,v3,v4,v5] (.node [v0,v100,v1,v2,v3,v4,v34] .nil .nil) .nil) (.node [v0,v55,v2,v3,v4,v5,v188] .nil .nil)) (.node [v0,v1,v1098,v2,v3,v4,v5] (.node [v0,v1,v1099,v2,v3,v4,v5] (.node [v0,v1,v1100,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v1101,v2,v3,v4,v5] .nil .nil))) (.node [v0,v1,v73,v2,v3,v4] (.node [v0,v1,v167,v2,v3,v4,v5] (.node [v0,v1,v1102,v2,v3,v4,v5] (.node [v0,v1,v173,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v522,v2,v3,v4,v5] .nil .nil)) (.node [v0,v1,v220,v2,v3,v4,v5] (.node [v0,v1,v1103,v2,v3,v4,v5] (.node [v0,v1,v73,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v130,v2,v3,v4,v5] .nil .nil)))) (.node [v0,v1,v344,v2,v3,v4,v5] (.node [v0,v1,v536,v2,v3,v4,v5] (.node [v0,v1,v485,v2,v3,v4,v5] (.node [v0,v1,v1104,v2,v3,v4,v5] (.node [v0,v1,v183,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v314,v2,v3,v4,v5] .nil .nil)) (.node [v0,v1,v1105,v2,v3,v4,v5] (.node [v0,v1,v872,v2,v3,v4,v5] (.node [v0,v1,v1106,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v1107,v2,v3,v4,v5] .nil .nil))) (.node [v0,v1,v343,v2,v3,v4,v5] (.node [v0,v1,v1108,v2,v3,v4,v5] (.node [v0,v1,v1109,v2,v3,v4,v5] (.node [v0,v1,v1110,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v61,v2,v3,v4,v5] .nil .nil)) (.node [v0,v1,v1111,v2,v3,v4,v5] (.node [v0,v1,v1112,v2,v3,v4,v5] .nil .nil) (.node [v0,v1,v280,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlrlr : everyKey (rowOK 5 tree_5) tree_6rlrlr = true := by decide +kernel
def tree_6rlrl : BinaryTree (List W) := .node [v0,v100,v1,v2,v3,v4,v5] tree_6rlrll tree_6rlrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlrl : everyKey (rowOK 5 tree_5) tree_6rlrl = true := by
  change (_ && everyKey _ tree_6rlrll && everyKey _ tree_6rlrlr) = true
  rw [ok_tree_6rlrll, ok_tree_6rlrlr]
  decide +kernel
def tree_6rlrrl : BinaryTree (List W) := (.node [v0,v1,v233,v2,v3,v34] (.node [v0,v1,v1113,v2,v3,v4,v5] (.node [v0,v1,v1114,v2,v3,v4,v5] (.node [v0,v1,v280,v3,v112,v4,v5] (.node [v0,v1,v280,v2,v112,v4,v5] (.node [v0,v1,v280,v2,v103,v4,v5] .nil .nil) .nil) (.node [v0,v1,v280,v112,v4,v5] .nil .nil)) (.node [v0,v1,v542,v2,v3,v4,v5] (.node [v0,v1,v1115,v2,v3,v4,v5] (.node [v0,v1,v1116,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v1117,v2,v3,v4,v5] .nil .nil))) (.node [v0,v1,v233,v2,v3,v4,v5] (.node [v0,v1,v1118,v2,v3,v4,v5] (.node [v0,v1,v1119,v2,v3,v4,v5] (.node [v0,v1,v1120,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v540,v2,v3,v4,v5] .nil .nil)) (.node [v0,v1,v233,v2,v3,v267,v5] (.node [v0,v1,v233,v2,v3,v4,v34] (.node [v0,v1,v233,v2,v3,v4,v58] .nil .nil) .nil) (.node [v0,v1,v233,v2,v3,v5,v34] .nil .nil)))) (.node [v0,v1,v1121,v2,v3,v4,v5] (.node [v0,v1,v99,v2,v3,v4,v5] (.node [v0,v1,v233,v3,v267,v5] (.node [v0,v1,v233,v3,v4,v267,v5] (.node [v0,v1,v233,v2,v33,v4,v5] .nil .nil) .nil) (.node [v0,v1,v548,v2,v3,v4,v5] .nil .nil)) (.node [v0,v1,v355,v2,v3,v4,v5] (.node [v0,v1,v51,v2,v3,v5] (.node [v0,v1,v51,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v1122,v2,v3,v4,v5] .nil .nil))) (.node [v0,v1,v111,v2,v3,v4,v5] (.node [v0,v1,v63,v3,v4,v132,v5] (.node [v0,v1,v63,v2,v3,v4,v5] (.node [v0,v1,v547,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v63,v3,v4,v5] .nil .nil)) (.node [v0,v1,v365,v2,v3,v4,v5] (.node [v0,v1,v1123,v2,v3,v4,v5] .nil .nil) (.node [v0,v1,v365,v2,v3,v4,v364] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlrrl : everyKey (rowOK 5 tree_5) tree_6rlrrl = true := by decide +kernel
def tree_6rlrrr : BinaryTree (List W) := (.node [v0,v1,v2,v1124,v3,v4,v5] (.node [v0,v1,v1125,v2,v3,v4,v5] (.node [v0,v1,v1126,v2,v3,v4,v5] (.node [v0,v1,v1127,v2,v3,v4,v5] (.node [v0,v1,v365,v3,v4,v364] (.node [v0,v1,v365,v3,v4,v5,v364] .nil .nil) .nil) (.node [v0,v1,v1128,v2,v3,v4,v5] .nil .nil)) (.node [v0,v1,v1129,v2,v3,v4,v5] (.node [v0,v1,v1130,v2,v3,v4,v5] (.node [v0,v1,v1131,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v1132,v2,v3,v4,v5] .nil .nil))) (.node [v0,v1,v46,v3,v4,v5,v189] (.node [v0,v1,v46,v2,v3,v4,v5] (.node [v0,v1,v232,v2,v3,v4,v34] (.node [v0,v1,v232,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v46,v3,v4,v5] .nil .nil)) (.node [v0,v1,v2,v1133,v3,v4,v5] (.node [v0,v1,v2,v1134,v3,v4,v5] (.node [v0,v1,v2,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v1135,v3,v4,v5] .nil .nil)))) (.node [v0,v1,v2,v228,v3,v4,v5] (.node [v0,v1,v2,v1136,v3,v4,v5] (.node [v0,v1,v2,v543,v3,v4,v5] (.node [v0,v1,v2,v1137,v3,v4,v5] (.node [v0,v1,v2,v1138,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v178,v3,v4,v5] .nil .nil)) (.node [v0,v1,v2,v86,v3,v4,v5] (.node [v0,v1,v2,v86,v3,v4] (.node [v0,v1,v2,v1139,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v231,v3,v4,v5] .nil .nil))) (.node [v0,v1,v2,v487,v3,v4,v5] (.node [v0,v1,v2,v1140,v3,v4,v5] (.node [v0,v1,v2,v1141,v3,v4,v5] (.node [v0,v1,v2,v238,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v1142,v3,v4,v5] .nil .nil)) (.node [v0,v1,v2,v146,v3,v4,v5] (.node [v0,v1,v2,v318,v3,v4,v5] .nil .nil) (.node [v0,v1,v2,v146,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlrrr : everyKey (rowOK 5 tree_5) tree_6rlrrr = true := by decide +kernel
def tree_6rlrr : BinaryTree (List W) := .node [v0,v1,v365,v2,v3,v4,v34] tree_6rlrrl tree_6rlrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlrr : everyKey (rowOK 5 tree_5) tree_6rlrr = true := by
  change (_ && everyKey _ tree_6rlrrl && everyKey _ tree_6rlrrr) = true
  rw [ok_tree_6rlrrl, ok_tree_6rlrrr]
  decide +kernel
def tree_6rlr : BinaryTree (List W) := .node [v0,v1,v280,v2,v3,v4,v34] tree_6rlrl tree_6rlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlr : everyKey (rowOK 5 tree_5) tree_6rlr = true := by
  change (_ && everyKey _ tree_6rlrl && everyKey _ tree_6rlrr) = true
  rw [ok_tree_6rlrl, ok_tree_6rlrr]
  decide +kernel
def tree_6rl : BinaryTree (List W) := .node [v0,v1143,v1,v2,v3,v4,v5] tree_6rll tree_6rlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rl : everyKey (rowOK 5 tree_5) tree_6rl = true := by
  change (_ && everyKey _ tree_6rll && everyKey _ tree_6rlr) = true
  rw [ok_tree_6rll, ok_tree_6rlr]
  decide +kernel
def tree_6rrlll : BinaryTree (List W) := (.node [v0,v1,v2,v488,v3,v4,v5] (.node [v0,v1,v2,v1144,v3,v4,v5] (.node [v0,v1,v2,v1145,v3,v4,v5] (.node [v0,v1,v2,v560,v3,v4,v5] (.node [v0,v1,v2,v575,v3,v4,v5] (.node [v0,v1,v2,v78,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v1146,v3,v4,v5] .nil .nil)) (.node [v0,v1,v2,v79,v3,v4,v5] (.node [v0,v1,v2,v1147,v3,v4,v5] (.node [v0,v1,v2,v1148,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v377,v3,v4,v5] .nil .nil))) (.node [v0,v1,v2,v1149,v3,v4,v5] (.node [v0,v1,v2,v580,v3,v4,v5] (.node [v0,v1,v2,v1150,v3,v4,v5] (.node [v0,v1,v2,v1151,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v90,v3,v4,v5] .nil .nil)) (.node [v0,v1,v2,v1152,v3,v4,v5] (.node [v0,v1,v2,v1153,v3,v4,v5] (.node [v0,v1,v2,v1154,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v486,v3,v4,v5] .nil .nil)))) (.node [v0,v1,v2,v202,v3,v4,v5] (.node [v0,v1,v2,v268,v3,v4,v40] (.node [v0,v1,v2,v1155,v3,v4,v5] (.node [v0,v1,v2,v263,v3,v4,v34] (.node [v0,v1,v2,v263,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v268,v3,v4,v5] .nil .nil)) (.node [v0,v1,v2,v268,v4,v121,v5] (.node [v0,v1,v2,v268,v3,v121,v5] (.node [v0,v1,v2,v268,v3,v4,v34] .nil .nil) .nil) (.node [v0,v1,v2,v268,v121,v5] .nil .nil))) (.node [v0,v1,v2,v584,v3,v4,v5] (.node [v0,v1,v2,v1156,v3,v4,v5] (.node [v0,v1,v2,v1157,v3,v4,v5] (.node [v0,v1,v2,v269,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v1158,v3,v4,v5] .nil .nil)) (.node [v0,v1,v2,v325,v3,v4,v5] (.node [v0,v1,v2,v1159,v3,v4,v5] (.node [v0,v1,v2,v1160,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v325,v3,v4,v305] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrlll : everyKey (rowOK 5 tree_5) tree_6rrlll = true := by decide +kernel
def tree_6rrllr : BinaryTree (List W) := (.node [v0,v1,v2,v3,v1161,v4,v5] (.node [v0,v1,v2,v1162,v3,v4,v5] (.node [v0,v1,v2,v1163,v3,v4,v5] (.node [v0,v1,v2,v325,v4,v305] (.node [v0,v1,v2,v325,v4,v5,v305] (.node [v0,v1,v2,v325,v3,v39,v5] .nil .nil) .nil) (.node [v0,v1,v2,v320,v3,v4,v5] .nil .nil)) (.node [v0,v1,v2,v593,v3,v4,v5] (.node [v0,v1,v2,v1164,v3,v4,v5] (.node [v0,v1,v2,v1165,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v1166,v3,v4,v5] .nil .nil))) (.node [v0,v1,v2,v56,v4,v5,v188] (.node [v0,v1,v2,v56,v3,v4,v5] (.node [v0,v1,v2,v587,v3,v4,v34] (.node [v0,v1,v2,v587,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v56,v4,v5] .nil .nil)) (.node [v0,v1,v2,v47,v4,v5,v189] (.node [v0,v1,v2,v47,v4,v5] (.node [v0,v1,v2,v47,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v3,v4,v5] .nil .nil)))) (.node [v0,v1,v2,v3,v1167,v4,v5] (.node [v0,v1,v2,v3,v611,v4,v5] (.node [v0,v1,v2,v3,v1168,v4,v5] (.node [v0,v1,v2,v3,v1169,v4,v5] (.node [v0,v1,v2,v3,v181,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v612,v4,v5] .nil .nil)) (.node [v0,v1,v2,v3,v119,v4,v5] (.node [v0,v1,v2,v3,v35,v4,v5] (.node [v0,v1,v2,v3,v35,v4] .nil .nil) .nil) (.node [v0,v1,v2,v3,v1170,v4,v5] .nil .nil))) (.node [v0,v1,v2,v3,v1171,v4,v5] (.node [v0,v1,v2,v3,v1172,v4,v5] (.node [v0,v1,v2,v3,v1173,v4,v5] (.node [v0,v1,v2,v3,v1174,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v83,v4,v5] .nil .nil)) (.node [v0,v1,v2,v3,v617,v4,v5] (.node [v0,v1,v2,v3,v149,v4,v5] .nil .nil) (.node [v0,v1,v2,v3,v1175,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrllr : everyKey (rowOK 5 tree_5) tree_6rrllr = true := by decide +kernel
def tree_6rrll : BinaryTree (List W) := .node [v0,v1,v2,v325,v3,v4,v34] tree_6rrlll tree_6rrllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrll : everyKey (rowOK 5 tree_5) tree_6rrll = true := by
  change (_ && everyKey _ tree_6rrlll && everyKey _ tree_6rrllr) = true
  rw [ok_tree_6rrlll, ok_tree_6rrllr]
  decide +kernel
def tree_6rrlrl : BinaryTree (List W) := (.node [v0,v1,v2,v3,v1176,v4,v5] (.node [v0,v1,v2,v3,v1177,v4,v5] (.node [v0,v1,v2,v3,v622,v4,v5] (.node [v0,v1,v2,v3,v620,v4,v5] (.node [v0,v1,v2,v3,v1178,v4,v5] (.node [v0,v1,v2,v3,v1179,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v1180,v4,v5] .nil .nil)) (.node [v0,v1,v2,v3,v1181,v4,v5] (.node [v0,v1,v2,v3,v626,v4,v5] (.node [v0,v1,v2,v3,v1182,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v1183,v4,v5] .nil .nil))) (.node [v0,v1,v2,v3,v826,v4,v5] (.node [v0,v1,v2,v3,v261,v4,v5] (.node [v0,v1,v2,v3,v415,v4,v5] (.node [v0,v1,v2,v3,v416,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v261,v4,v34] .nil .nil)) (.node [v0,v1,v2,v3,v141,v4,v5] (.node [v0,v1,v2,v3,v829,v4,v5] (.node [v0,v1,v2,v3,v126,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v1184,v4,v5] .nil .nil)))) (.node [v0,v1,v2,v3,v509,v4,v5] (.node [v0,v1,v2,v3,v77,v103,v4] (.node [v0,v1,v2,v3,v1185,v4,v5] (.node [v0,v1,v2,v3,v833,v4,v5] (.node [v0,v1,v2,v3,v1186,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v76,v4,v5] .nil .nil)) (.node [v0,v1,v2,v3,v516,v4,v5] (.node [v0,v1,v2,v3,v77,v4,v5] (.node [v0,v1,v2,v3,v77,v4] .nil .nil) .nil) (.node [v0,v1,v2,v3,v71,v4,v5] .nil .nil))) (.node [v0,v1,v2,v3,v33,v4,v5] (.node [v0,v1,v2,v3,v633,v4,v5] (.node [v0,v1,v2,v3,v103,v4,v34] (.node [v0,v1,v2,v3,v103,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v1187,v4,v5] .nil .nil)) (.node [v0,v1,v2,v3,v1188,v4,v5] (.node [v0,v1,v2,v3,v1189,v4,v5] .nil .nil) (.node [v0,v1,v2,v3,v1190,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrlrl : everyKey (rowOK 5 tree_5) tree_6rrlrl = true := by decide +kernel
def tree_6rrlrr : BinaryTree (List W) := (.node [v0,v1,v2,v3,v145,v5,v189] (.node [v0,v1,v2,v3,v631,v4,v5] (.node [v0,v1,v2,v3,v293,v5,v34] (.node [v0,v1,v2,v3,v293,v4,v5] (.node [v0,v1,v2,v3,v112,v4,v34] (.node [v0,v1,v2,v3,v112,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v293,v4,v34] .nil .nil)) (.node [v0,v1,v2,v3,v635,v4,v5] (.node [v0,v1,v2,v3,v636,v4,v5] (.node [v0,v1,v2,v3,v293,v34] .nil .nil) .nil) (.node [v0,v1,v2,v3,v637,v4,v5] .nil .nil))) (.node [v0,v1,v2,v3,v144,v4,v5] (.node [v0,v1,v2,v3,v642,v4,v5] (.node [v0,v1,v2,v3,v639,v4,v5] (.node [v0,v1,v2,v3,v640,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v638,v4,v5] .nil .nil)) (.node [v0,v1,v2,v3,v145,v4,v5] (.node [v0,v1,v2,v3,v144,v5,v188] (.node [v0,v1,v2,v3,v144,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v145,v5] .nil .nil)))) (.node [v0,v1,v2,v3,v4,v272,v5] (.node [v0,v1,v2,v3,v4,v752,v5] (.node [v0,v1,v2,v3,v4,v754,v5] (.node [v0,v1,v2,v3,v4,v4,v34] (.node [v0,v1,v2,v3,v4,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v753,v5] .nil .nil)) (.node [v0,v1,v2,v3,v4,v1191,v5] (.node [v0,v1,v2,v3,v4,v1192,v5] (.node [v0,v1,v2,v3,v4,v755,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1193,v5] .nil .nil))) (.node [v0,v1,v2,v3,v4,v770,v5] (.node [v0,v1,v2,v3,v4,v764,v5] (.node [v0,v1,v2,v3,v4,v359,v5] (.node [v0,v1,v2,v3,v4,v763,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v757,v5] .nil .nil)) (.node [v0,v1,v2,v3,v4,v50,v5] (.node [v0,v1,v2,v3,v4,v768,v5] .nil .nil) (.node [v0,v1,v2,v3,v4,v1194,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrlrr : everyKey (rowOK 5 tree_5) tree_6rrlrr = true := by decide +kernel
def tree_6rrlr : BinaryTree (List W) := .node [v0,v1,v2,v3,v538,v4,v5] tree_6rrlrl tree_6rrlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrlr : everyKey (rowOK 5 tree_5) tree_6rrlr = true := by
  change (_ && everyKey _ tree_6rrlrl && everyKey _ tree_6rrlrr) = true
  rw [ok_tree_6rrlrl, ok_tree_6rrlrr]
  decide +kernel
def tree_6rrl : BinaryTree (List W) := .node [v0,v1,v2,v3,v1195,v4,v5] tree_6rrll tree_6rrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrl : everyKey (rowOK 5 tree_5) tree_6rrl = true := by
  change (_ && everyKey _ tree_6rrll && everyKey _ tree_6rrlr) = true
  rw [ok_tree_6rrll, ok_tree_6rrlr]
  decide +kernel
def tree_6rrrll : BinaryTree (List W) := (.node [v0,v1,v2,v3,v4,v784,v5] (.node [v0,v1,v2,v3,v4,v434,v5] (.node [v0,v1,v2,v3,v4,v771,v5] (.node [v0,v1,v2,v3,v4,v1196,v5] (.node [v0,v1,v2,v3,v4,v773,v5] (.node [v0,v1,v2,v3,v4,v1197,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v271,v5] .nil .nil)) (.node [v0,v1,v2,v3,v4,v273,v5] (.node [v0,v1,v2,v3,v4,v1198,v5] (.node [v0,v1,v2,v3,v4,v1199,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v435,v5] .nil .nil))) (.node [v0,v1,v2,v3,v4,v85,v5] (.node [v0,v1,v2,v3,v4,v139,v5] (.node [v0,v1,v2,v3,v4,v257,v34] (.node [v0,v1,v2,v3,v4,v257,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v779,v5] .nil .nil)) (.node [v0,v1,v2,v3,v4,v544,v5] (.node [v0,v1,v2,v3,v4,v781,v5] (.node [v0,v1,v2,v3,v4,v782,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v785,v5] .nil .nil)))) (.node [v0,v1,v2,v3,v4,v645,v5] (.node [v0,v1,v2,v3,v4,v132,v34] (.node [v0,v1,v2,v3,v4,v501,v5] (.node [v0,v1,v2,v3,v4,v69,v5] (.node [v0,v1,v2,v3,v4,v787,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v132,v5] .nil .nil)) (.node [v0,v1,v2,v3,v4,v1200,v5] (.node [v0,v1,v2,v3,v4,v1201,v5] (.node [v0,v1,v2,v3,v4,v794,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v275,v5] .nil .nil))) (.node [v0,v1,v2,v3,v4,v795,v5] (.node [v0,v1,v2,v3,v4,v1202,v5] (.node [v0,v1,v2,v3,v4,v267,v34] (.node [v0,v1,v2,v3,v4,v267,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v789,v5] .nil .nil)) (.node [v0,v1,v2,v3,v4,v121,v5] (.node [v0,v1,v2,v3,v4,v39,v5] .nil .nil) (.node [v0,v1,v2,v3,v4,v121,v34] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrrll : everyKey (rowOK 5 tree_5) tree_6rrrll = true := by decide +kernel
def tree_6rrrlr : BinaryTree (List W) := (.node [v0,v1,v2,v3,v4,v5,v1203] (.node [v0,v1,v2,v3,v4,v5,v1204] (.node [v0,v1,v2,v3,v4,v148] (.node [v0,v1,v2,v3,v4,v143,v5] (.node [v0,v1,v2,v3,v4,v143] (.node [v0,v1,v2,v3,v4,v1205,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v143,v188] .nil .nil)) (.node [v0,v1,v2,v3,v4,v5] (.node [v0,v1,v2,v3,v4,v148,v189] (.node [v0,v1,v2,v3,v4,v148,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v5] .nil .nil))) (.node [v0,v1,v2,v3,v4,v5,v1206] (.node [v0,v1,v2,v3,v4,v5,v1207] (.node [v0,v1,v2,v3,v4,v5,v1208] (.node [v0,v1,v2,v3,v4,v5,v1209] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v1210] .nil .nil)) (.node [v0,v1,v2,v3,v4,v5,v1211] (.node [v0,v1,v2,v3,v4,v5,v41] (.node [v0,v1,v2,v3,v4,v5,v1212] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v1213] .nil .nil)))) (.node [v0,v1,v2,v3,v4,v5,v453] (.node [v0,v1,v2,v3,v4,v5,v1214] (.node [v0,v1,v2,v3,v4,v5,v1215] (.node [v0,v1,v2,v3,v4,v5,v1216] (.node [v0,v1,v2,v3,v4,v5,v59] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v1217] .nil .nil)) (.node [v0,v1,v2,v3,v4,v5,v1218] (.node [v0,v1,v2,v3,v4,v5,v1219] (.node [v0,v1,v2,v3,v4,v5,v74] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v125] .nil .nil))) (.node [v0,v1,v2,v3,v4,v5,v1220] (.node [v0,v1,v2,v3,v4,v5,v138] (.node [v0,v1,v2,v3,v4,v5,v455] (.node [v0,v1,v2,v3,v4,v5,v456] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v140] .nil .nil)) (.node [v0,v1,v2,v3,v4,v5,v1221] (.node [v0,v1,v2,v3,v4,v5,v1222] .nil .nil) (.node [v0,v1,v2,v3,v4,v5,v1223] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrrlr : everyKey (rowOK 5 tree_5) tree_6rrrlr = true := by decide +kernel
def tree_6rrrl : BinaryTree (List W) := .node [v0,v1,v2,v3,v4,v1224,v5] tree_6rrrll tree_6rrrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrrl : everyKey (rowOK 5 tree_5) tree_6rrrl = true := by
  change (_ && everyKey _ tree_6rrrll && everyKey _ tree_6rrrlr) = true
  rw [ok_tree_6rrrll, ok_tree_6rrrlr]
  decide +kernel
def tree_6rrrrl : BinaryTree (List W) := (.node [v0,v1,v2,v3,v4,v5,v1225] (.node [v0,v1,v2,v3,v4,v5,v1226] (.node [v0,v1,v2,v3,v4,v5,v551] (.node [v0,v1,v2,v3,v4,v5,v1227] (.node [v0,v1,v2,v3,v4,v5,v389] (.node [v0,v1,v2,v3,v4,v5,v517] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v58] .nil .nil)) (.node [v0,v1,v2,v3,v4,v5,v40] (.node [v0,v1,v2,v3,v4,v5,v1228] (.node [v0,v1,v2,v3,v4,v5,v364] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v305] .nil .nil))) (.node [v0,v1,v2,v3,v4,v5,v596] (.node [v0,v1,v2,v3,v4,v5,v34] (.node [v0,v1,v2,v3,v4,v5,v1229] (.node [v0,v1,v2,v3,v4,v5,v1230] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v457] .nil .nil)) (.node [v0,v1,v2,v3,v4,v5,v189] (.node [v0,v1,v2,v3,v4,v5,v188] (.node [v0,v1,v2,v3,v4,v5,v346] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v491] .nil .nil)))) (.node [v0,v1,v2,v3,v4,v41] (.node [v0,v1,v2,v3,v4,v5,v1231] (.node [v0,v1,v2,v3,v4,v5,v802] (.node [v0,v1,v2,v3,v4,v5,v1232] (.node [v0,v1,v2,v3,v4,v5,v1233] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v1234] .nil .nil)) (.node [v0,v1,v2,v3,v4,v5,v1235] (.node [v0,v1,v2,v3,v4,v5,v554] (.node [v0,v1,v2,v3,v4,v5,v518] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v1236] .nil .nil))) (.node [v0,v1,v2,v3,v4,v138] (.node [v0,v1,v2,v3,v4,v125] (.node [v0,v1,v2,v3,v4,v74] (.node [v0,v1,v2,v3,v4,v59] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v455,v34] .nil .nil)) (.node [v0,v1,v2,v3,v4,v72] (.node [v0,v1,v2,v3,v4,v140] .nil .nil) (.node [v0,v1,v2,v3,v4,v389,v34] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrrrl : everyKey (rowOK 5 tree_5) tree_6rrrrl = true := by decide +kernel
def tree_6rrrrr : BinaryTree (List W) := (.node [v0,v1,v2,v3,v121,v34] (.node [v0,v1,v2,v3,v4,v34,v518] (.node [v0,v1,v2,v3,v4,v34,v34] (.node [v0,v1,v2,v3,v4,v305,v34] (.node [v0,v1,v2,v3,v4,v40] (.node [v0,v1,v2,v3,v4,v364,v34] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v34] .nil .nil)) (.node [v0,v1,v2,v3,v4,v34,v188] (.node [v0,v1,v2,v3,v4,v34,v596] (.node [v0,v1,v2,v3,v4,v34,v457] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v34,v189] .nil .nil))) (.node [v0,v1,v2,v3,v69,v5] (.node [v0,v1,v2,v3,v139,v5] (.node [v0,v1,v2,v3,v50,v5] (.node [v0,v1,v2,v3,v4,v34,v554] .nil .nil) .nil) (.node [v0,v1,v2,v3,v85,v5] .nil .nil)) (.node [v0,v1,v2,v3,v39,v5] (.node [v0,v1,v2,v3,v132,v34] (.node [v0,v1,v2,v3,v132,v5,v34] .nil .nil) .nil) (.node [v0,v1,v2,v3,v121,v5,v34] .nil .nil)))) (.node [v0,v1,v2,v33,v4,v5] (.node [v0,v1,v2,v141,v4,v5] (.node [v0,v1,v2,v261,v103,v4,v5] (.node [v0,v1,v2,v149,v4,v5] (.node [v0,v1,v2,v83,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v126,v4,v5] .nil .nil)) (.node [v0,v1,v2,v103,v4,v121,v5] (.node [v0,v1,v2,v71,v4,v5] (.node [v0,v1,v2,v76,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v103,v4,v5,v305] .nil .nil))) (.node [v207,v1,v2,v3,v4,v257,v5] (.node [v0,v61,v2,v3,v4,v5] (.node [v0,v1,v79,v3,v4,v5] (.node [v0,v1,v2,v112,v4,v121,v5] .nil .nil) .nil) (.node [v245,v1,v2,v3,v261,v4,v5] .nil .nil)) (.node [v243,v1,v2,v3,v4,v5,v188] (.node [v153,v1,v2,v3,v4,v5,v455] .nil .nil) (.node [v259,v1,v2,v3,v4,v5,v189] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrrrr : everyKey (rowOK 5 tree_5) tree_6rrrrr = true := by decide +kernel
def tree_6rrrr : BinaryTree (List W) := .node [v0,v1,v2,v3,v4,v58] tree_6rrrrl tree_6rrrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrrr : everyKey (rowOK 5 tree_5) tree_6rrrr = true := by
  change (_ && everyKey _ tree_6rrrrl && everyKey _ tree_6rrrrr) = true
  rw [ok_tree_6rrrrl, ok_tree_6rrrrr]
  decide +kernel
def tree_6rrr : BinaryTree (List W) := .node [v0,v1,v2,v3,v4,v5,v72] tree_6rrrl tree_6rrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrr : everyKey (rowOK 5 tree_5) tree_6rrr = true := by
  change (_ && everyKey _ tree_6rrrl && everyKey _ tree_6rrrr) = true
  rw [ok_tree_6rrrl, ok_tree_6rrrr]
  decide +kernel
def tree_6rr : BinaryTree (List W) := .node [v0,v1,v2,v3,v4,v1237,v5] tree_6rrl tree_6rrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rr : everyKey (rowOK 5 tree_5) tree_6rr = true := by
  change (_ && everyKey _ tree_6rrl && everyKey _ tree_6rrr) = true
  rw [ok_tree_6rrl, ok_tree_6rrr]
  decide +kernel
def tree_6r : BinaryTree (List W) := .node [v0,v1,v2,v78,v3,v4,v5] tree_6rl tree_6rr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6r : everyKey (rowOK 5 tree_5) tree_6r = true := by
  change (_ && everyKey _ tree_6rl && everyKey _ tree_6rr) = true
  rw [ok_tree_6rl, ok_tree_6rr]
  decide +kernel
def tree_6 : BinaryTree (List W) := .node [v211,v0,v1,v2,v3,v4,v5] tree_6l tree_6r
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6 : everyKey (rowOK 5 tree_5) tree_6 = true := by
  change (_ && everyKey _ tree_6l && everyKey _ tree_6r) = true
  rw [ok_tree_6l, ok_tree_6r]
  decide +kernel
theorem closed_6 : Closed 6 tree_6 := closed_next 5 (by decide) tree_6 tree_5 closed_5 ok_tree_6
def tree_7l : BinaryTree (List W) := (.node [v195,v0,v1,v2,v3,v4,v5] (.node [v17,v0,v1,v2,v3,v4,v5] (.node [v180,v0,v1,v2,v3,v4,v5] (.node [v166,v0,v1,v2,v3,v4,v5] (.node [v151,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v174,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v19,v0,v1,v2,v3,v4,v5] (.node [v186,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v219,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v244,v0,v1,v2,v3,v4,v5] (.node [v10,v0,v1,v2,v3,v4] (.node [v229,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v10,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v252,v0,v1,v2,v3,v4,v5] (.node [v254,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v230,v0,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v54,v0,v1,v2,v3,v4,v5] (.node [v226,v0,v1,v2,v3,v4,v5] (.node [v45,v0,v1,v2,v3,v4,v5] (.node [v32,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v253,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v242,v0,v1,v2,v3,v4,v5] (.node [v175,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v251,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v258,v0,v1,v2,v3,v4,v5] (.node [v221,v0,v1,v2,v3,v4,v5] (.node [v255,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v168,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v211,v0,v1,v2,v3,v4,v5] (.node [v260,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v449,v0,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_7l : everyKey (rowOK 6 tree_6) tree_7l = true := by decide +kernel
def tree_7r : BinaryTree (List W) := (.node [v0,v1,v2,v3,v103,v4,v5] (.node [v0,v388,v1,v2,v3,v4,v5] (.node [v0,v259,v1,v2,v3,v4,v5] (.node [v0,v153,v1,v2,v3,v4,v5] (.node [v0,v207,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v243,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v102,v1,v2,v3,v4,v5] (.node [v0,v89,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v265,v1,v2,v3,v4,v5] .nil .nil))) (.node [v0,v1,v2,v263,v3,v4,v5] (.node [v0,v1,v233,v2,v3,v4,v5] (.node [v0,v1,v280,v2,v3,v4,v5] .nil .nil) (.node [v0,v1,v365,v2,v3,v4,v5] .nil .nil)) (.node [v0,v1,v2,v325,v3,v4,v5] (.node [v0,v1,v2,v268,v3,v4,v5] .nil .nil) (.node [v0,v1,v2,v3,v261,v4,v5] .nil .nil)))) (.node [v0,v1,v2,v3,v4,v5,v389] (.node [v0,v1,v2,v3,v4,v132,v5] (.node [v0,v1,v2,v3,v293,v4,v5] (.node [v0,v1,v2,v3,v112,v4,v5] .nil .nil) (.node [v0,v1,v2,v3,v4,v257,v5] .nil .nil)) (.node [v0,v1,v2,v3,v4,v121,v5] (.node [v0,v1,v2,v3,v4,v267,v5] .nil .nil) (.node [v0,v1,v2,v3,v4,v5,v455] .nil .nil))) (.node [v0,v1,v2,v3,v4,v5,v188] (.node [v0,v1,v2,v3,v4,v5,v305] (.node [v0,v1,v2,v3,v4,v5,v364] .nil .nil) (.node [v0,v1,v2,v3,v4,v5,v34] .nil .nil)) (.node [v0,v1,v2,v3,v4,v34] (.node [v0,v1,v2,v3,v4,v5,v189] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_7r : everyKey (rowOK 6 tree_6) tree_7r = true := by decide +kernel
def tree_7 : BinaryTree (List W) := .node [v0,v245,v1,v2,v3,v4,v5] tree_7l tree_7r
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_7 : everyKey (rowOK 6 tree_6) tree_7 = true := by
  change (_ && everyKey _ tree_7l && everyKey _ tree_7r) = true
  rw [ok_tree_7l, ok_tree_7r]
  decide +kernel
theorem closed_7 : Closed 7 tree_7 := closed_next 6 (by decide) tree_7 tree_6 closed_6 ok_tree_7
def tree_8 : BinaryTree (List W) := (.node [v0,v1,v2,v3,v4,v5] .nil .nil)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_8 : everyKey (rowOK 7 tree_7) tree_8 = true := by decide +kernel
theorem closed_8 : Closed 8 tree_8 := closed_next 7 (by decide) tree_8 tree_7 closed_7 ok_tree_8
theorem lower6 : ∀ z, z = goal ∨ z = ~~~goal → ¬ build basicOps z 8 ins6.toFinset := @no_build 8 tree_8 ins6 nd6 (by decide) closed_8 (by decide +kernel)
def gates6 : List Gate := [⟨.or, [0, 5]⟩, ⟨.and, [1, 2]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [8, 3]⟩, ⟨.and, [2, 4]⟩, ⟨.or, [10, 9]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [0, 12]⟩, ⟨.or, [13, 7]⟩, ⟨.and, [14, 11]⟩]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem upper6 : ∃ (gs : List Gate) (o : ℕ), (∀ g ∈ gs, (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2) ∧ gs.length = 10 ∧ ∀ x : Fin 6 → Bool, Circuit.eval ⟨gs,o⟩ (List.ofFn x) = Nat.testBit (3941133000 * 2 ^ 32 + 3941122176) (∑ i : Fin 6, if x i then 2^(i : ℕ) else 0) := by
  exact ⟨gates6, 15, by simp [gates6], rfl, by decide +kernel⟩

end PEqualNP.Outside.L_meta_87877

open PEqualNP.Outside.L_meta_87877 in
theorem PEqualNP.Outside.L_meta_87877 : (∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3941133000 * 2 ^ 32 + 3941122176) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3941133000 * 2 ^ 32 + 3941122176) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) := by
  intro s h
  obtain ⟨C, basis, size, computes⟩ := h
  obtain ⟨gates, output, mono, bound, correct⟩ :=
    replace (3941133000 * 2 ^ 32 + 3941122176) 10 ins6 nd6 rows6 rfl
      lower6 upper6 C.gates C.output basis computes
  exact ⟨⟨gates, output⟩, mono, bound.trans size, correct⟩
