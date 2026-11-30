import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_85353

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

def v0 : W := 0x63e38fffbf8e3823a30ddb3b8e38
def v1 : W := 0xbc3c71fc43ffff383861bc036db6
def v2 : W := 0xc03ffe1ffc0fffc016da16f40b6d
def v3 : W := 0xffc07fe07ff03fd7403f606ed01b
def v4 : W := 0xffff80007fffc0eeef80005db6c0
def v5 : W := 0xffffffff800000fdfdf6ed800000
def v6 : W := 0xffc071e07ff03f120021200ac012
def v7 : W := 0xffff8fffc3ffc029a904c9012480
def v8 : W := 0xffc071e07ff03fd64021204ed012
def v9 : W := 0x63e38fff80000021a104c9000000
def v10 : W := 0xbc3c000043ffc028280000012480
def v11 : W := 0xbc0071e043f03f10002120024012
def v12 : W := 0xfffc00007fffc02a28000009a480
def v13 : W := 0xfffff1fc7fffff3abb61bc1befb6
def v14 : W := 0xffff8ffffffff82bab0ddb3baeb8
def v15 : W := 0xffffffffc3ffc0fdfdf6ed812480
def v16 : W := 0x7fff80003f11106dff22493e
def v17 : W := 0xffc07fe07ff03f13002d602ac01a
def v18 : W := 0x3f8e38020209123b8e38
def v19 : W := 0x9c23f01fc07e07f4e332bb555e23
def v20 : W := 0x7c038fe3bff000f82ebbaaf766db
def v21 : W := 0x3fff81ff83ffc01756e5769adb76
def v22 : W := 0x3fc07e1f83f03f2ef95a16a9bdad
def v23 : W := 0x3fffe0000fff39afbf603366db
def v24 : W := 0x43fc0e1c3c0fc0ef785edc6dbdad
def v25 : W := 0x43c3f1fc3c003fd6d7e1bc5edb76
def v26 : W := 0xbc3c71e043ffff38282120036492
def v27 : W := 0xffc000007ff000c64000004c9000
def v28 : W := 0xfffc00007fffc0ee6800004db480
def v29 : W := 0x9c1c0fffc071f8cd4c8ddb6638f8
def v30 : W := 0x7ffff8020209127fbef8
def v31 : W := 0x7f8fff020209127f8f7d
def v32 : W := 0xa3dc71e04381c7e3b5d7cdcf8555
def v33 : W := 0xdfdffe03fc71c71b9b6c6738e38e
def v34 : W := 0x7ffe3f020209127fde3b
def v35 : W := 0x7ffc00003f11107ffc22493f
def v36 : W := 0x7fffff020209127edb7f
def v37 : W := 0x7fffff020209123befbe
def v38 : W := 0xc03ffe1ffc0fff00124816300b2c
def v39 : W := 0x3f801ffff03f2abdc98deed01b
def v40 : W := 0x3f801c000fc028bfc09c112fe4
def v41 : W := 0x7fffffffc0131276edddb6c0
def v42 : W := 0x63e38fffbf8e0023a304c9198600
def v43 : W := 0x7fff80003f11107f76a2493f
def v44 : W := 0x9c1c70004071c0dc5cf224c430c0
def v45 : W := 0x3f801f800fc028bb409f112fa4
def v46 : W := 0xffff80007fffc02aab000019a680
def v47 : W := 0x63e38fffbf803823a10dc92a8018
def v48 : W := 0x43c38e003c0000c7c79e407c9249
def v49 : W := 0x9c1c7000407007dc5cf224c45003
def v50 : W := 0x3fc001e003f0003ba925e90be492
def v51 : W := 0x202001fc038e3820200198030c30
def v52 : W := 0x43c38fffbc003803830ddb3a8a38
def v53 : W := 0xffffffff800000d554f664800000
def v54 : W := 0x43c38e03bc0000c7469e42fc9249
def v55 : W := 0x3fc001e07c0fff3deb2cfb740b6d
def v56 : W := 0x9c1c70004001c7dc5cf224c40145
def v57 : W := 0x63e38fffbc0e3821a30cdb300a28
def v58 : W := 0xbc3c71fc43ffff10106134024936
def v59 : W := 0x63e38fffbf8e3803020d523a8a38
def v60 : W := 0xffff80007fffc0c64680005c9240
def v61 : W := 0x43c38e03bc000003830c43388208
def v62 : W := 0x9c1c70007fffff1a1a69363befbe
def v63 : W := 0x40238e1fbc0e3800020812300a28
def v64 : W := 0xe3ffffffc001c7e1b5d6cdc40145
def v65 : W := 0x9c1c70004071c7d454f224c45147
def v66 : W := 0x403ffe1fbc0fff0016da16b00b6d
def v67 : W := 0x43c38e03c3ffffc5c59751836db6
def v68 : W := 0x63e38fffffffff23a30ddb3befbe
def v69 : W := 0x63e38fffbc000023a30ccb388208
def v70 : W := 0x63c00fe03f803803000d402a8018
def v71 : W := 0xffe3ffffc07007f5e136e9445003
def v72 : W := 0x43c3ffff800000d5d5f6ed800000
def v73 : W := 0x63e380003f8e0022a30000198600
def v74 : W := 0xffff8fffc071c0eded84c94430c0
def v75 : W := 0x7fff80003fffc02eef800019b6c0
def v76 : W := 0x7fc07fe03ff03f17403f602ad01b
def v77 : W := 0x803c701c400fff00104014000924
def v78 : W := 0xfc3fffffffffff383a69be336fbe
def v79 : W := 0xffff80007fffc0eeef800019a680
def v80 : W := 0xfffc7ffc7fffff3b386dfc2bedbe
def v81 : W := 0xc03ffe1ffc0fff0016c816b00b6c
def v82 : W := 0xc03ffe1ffc0fff00125a16b00b2d
def v83 : W := 0xc03ffe1ffc0fffc016da16b00b2c
def v84 : W := 0xffc07fe07ff03fd7403f602ac01a
def v85 : W := 0xffc07fe07ff03f13003f602ac01b
def v86 : W := 0xffc07fe07ff03f17402d602ad01a
def v87 : W := 0xffff80007fffc02aaf800019a6c0
def v88 : W := 0xffff80007fffc02eeb000019b680
def v89 : W := 0xffc07fe0407007d5403660445003
def v90 : W := 0x63e38fffbc000021a104c9000000
def v91 : W := 0x63e38fff800000e5e596c9800000
def v92 : W := 0xc03ffe1fc001c7c014d204c40145
def v93 : W := 0xbc3c71fc7fffff3a3a69be3befbe
def v94 : W := 0xc0007e007c003fc0001a00640009
def v95 : W := 0xffff800043ffc0eced8000012480
def v96 : W := 0xffff80004071c0eced80004430c0
def v97 : W := 0xfffc00007fffc0c64000004c9000
def v98 : W := 0xa3dc71e07c0fffe1b7dedff40b6d
def v99 : W := 0x9c23f01ffff03ff6e13ba96ed01b
def v100 : W := 0x9c1c0fffffffc0cf4e84c95db6c0
def v101 : W := 0xbc03f1e043f03f1087a120124252
def v102 : W := 0xffff8fff800000eded84c9000000
def v103 : W := 0xdfdffe03c3ffff19996575036db6
def v104 : W := 0xc03ffe1fc381c7c214d304cf8555
def v105 : W := 0xbc3c71e043ffff10002120024012
def v106 : W := 0xbc3c0e0043ffc029281e40212489
def v107 : W := 0xffff80004071f8eced89126638f8
def v108 : W := 0xffc07fe0407e07d5423672555e23
def v109 : W := 0xffc0001c7ff000c650409c4c9924
def v110 : W := 0xbc3c71fc7c71c73a3a68ae38e38e
def v111 : W := 0x63e38fffc0700721a104c9445003
def v112 : W := 0xffff8fffffffc0efef84c95db6c0
def v113 : W := 0xfffff1fc43ffff38b961bc036db6
def v114 : W := 0xfffff1fc7ffffffeffe1bc5ffff6
def v115 : W := 0xffff81fc7fffc0eeef80885db6c0
def v116 : W := 0xffffffffc3ffff39b965fd036db6
def v117 : W := 0x63e38fffc001c721a104c9440145
def v118 : W := 0x63ff8fff80000029bdc4cd800000
def v119 : W := 0x63e3ffff80000031b176ed800000
def v120 : W := 0x63e38fffc071c021a104c94430c0
def v121 : W := 0x7fe38fff8000003de924e9000000
def v122 : W := 0x9c1c70003f8e38de5efb36bb8e38
def v123 : W := 0xffffffffc071c0fdfdf6edc430c0
def v124 : W := 0xffe3ffff800000f5e136e9000000
def v125 : W := 0x9c1c70007fffffde5efb36bbefbe
def v126 : W := 0xe3ffffff800000e1b5d6cd800000
def v127 : W := 0xffffffffc07007fdfdf6edc45003
def v128 : W := 0xffffffffc001c7fdfdf6edc40145
def v129 : W := 0xffff8fff80000029a904c9000000
def v130 : W := 0xffffffffc071c7fdfdf6ed806186
def v131 : W := 0xffffffff80000039b964ed000000
def v132 : W := 0x3f8038020009002a8018
def v133 : W := 0x3c000002020802388208
def v134 : W := 0xe0000020012110e20
def v135 : W := 0xc4448000441040
def v136 : W := 0xc4401200441001
def v137 : W := 0xc0049200c40041
def v138 : W := 0x3800000912220838
def v139 : W := 0x38e3800000110030c30
def v140 : W := 0x38000020001000b8410
def v141 : W := 0x3c0e3800020812300a28
def v142 : W := 0x3c0038020209123a8a38
def v143 : W := 0xbc3c71fc4071c7383860ac006186
def v144 : W := 0xc03ffe1fff8fffc216db16ff8f7d
def v145 : W := 0x7e1f80003f00105a16a0092d
def v146 : W := 0x3fc0000003f0002ee9000009b480
def v147 : W := 0x3f8e38020209123a8a38
def v148 : W := 0x3f8e0002020000198600
def v149 : W := 0xffc07fe07ffe3fd7423f727fde3b
def v150 : W := 0xffff80007ffff8eeef89127fbef8
def v151 : W := 0xfff80003801000ddb220838
def v152 : W := 0x9c1c00004071c0cc4c80004430c0
def v153 : W := 0x71fc00003f101061bc024936
def v154 : W := 0x43c380003c0000c6c780005c9240
def v155 : W := 0x7fe000003f11003f6022401b
def v156 : W := 0x3f8000000fc028af80001126c0
def v157 : W := 0x3c001c000fc02838409c012da4
def v158 : W := 0x43c00e003c0000c7401e406c9009
def v159 : W := 0x23801f800e0020a3009b110e20
def v160 : W := 0x9c007000407007d4403220445003
def v161 : W := 0x63e38fff838e3821a105d9030c30
def v162 : W := 0x23c001e003800023a105c90b8410
def v163 : W := 0x801c70004001c7c014d204c40145
def v164 : W := 0xffffffffffffff3bbb6dff3befbe
def v165 : W := 0x3c0001e003f000382821a8036492
def v166 : W := 0x40038e03bc0000c0069a02f40249
def v167 : W := 0xe3ffffffff8fffe3b7dfdfff8f7d
def v168 : W := 0x9c1c70004071c718186024006186
def v169 : W := 0xffe3fffffffe3ff7e33ffb7fde3b
def v170 : W := 0xffff8ffffffff8efef8ddb7fbef8
def v171 : W := 0x63e38fff800e0021a304db110e20
def v172 : W := 0x63e38fff80003821a10ddb220838
def v173 : W := 0x63e38fff83800023a105c90b8410
def v174 : W := 0xfffc7ffc7fffffff787ffc6ffdbf
def v175 : W := 0xfc3ffffffffffff83efbbef76fff
def v176 : W := 0xffffffffffffffd756ff76fedb7f
def v177 : W := 0xc03f80007c0fc0c0068000540240
def v178 : W := 0xfffffe1fffffffeeffda16fdbfed
def v179 : W := 0xffffffe07fffffffefbf607ff6db
def v180 : W := 0x3f801f800fc00016c016900b64
def v181 : W := 0x3fc001e003f000174025600ad012
def v182 : W := 0x3f8e38020209127f9e39
def v183 : W := 0x63e38ffffffe3f23a30ddb7fde3b
def v184 : W := 0x63e38fffff8fff23a30ddb7f8f7d
def v185 : W := 0x63e38ffffffff823a30ddb7fbef8
def v186 : W := 0x9c1c7000000000dc5cf224800000
def v187 : W := 0x9c1c70004071c7dc5cf224806186
def v188 : W := 0x3f8e38020209127f8e79
def v189 : W := 0x3ffe38020209123bbeb8
def v190 : W := 0x3f8e3f020209123bcf3e
def v191 : W := 0x3f8e3f020209123b8f3d
def v192 : W := 0x3f8e3822a3099b3b8e38
def v193 : W := 0x3f8e38020209127f9e78
def v194 : W := 0x3f8e3f020209123bce3b
def v195 : W := 0x3f8ff8020209123baef8
def v196 : W := 0x3f8ff8020209123b8f7c
def v197 : W := 0x3f8ff8020209123bafbc
def v198 : W := 0x40700700000000445003
def v199 : W := 0x3ffe38020209123beeba
def v200 : W := 0x3ffe38020209123bde3a
def v201 : W := 0x4001c700000000440145
def v202 : W := 0x43ffff00000110036db6
def v203 : W := 0x43c38e03800000c5c59641800000
def v204 : W := 0x4071c0000000004430c0
def v205 : W := 0x7ff03f020009006ed01b
def v206 : W := 0x7f8ff8020209127f8e78
def v207 : W := 0x7c0fff00020812740b6d
def v208 : W := 0x3fc001e00000003de924e9000000
def v209 : W := 0xc03ffe1fffffffc216db16fedb7f
def v210 : W := 0x7f8e3f020209127f8e39
def v211 : W := 0x7f8fff020209127e8b7d
def v212 : W := 0x7f8fff020209123b8f3c
def v213 : W := 0x3f801f80000028bdc08d800000
def v214 : W := 0x7fffc0020200005db6c0
def v215 : W := 0x7ffe3f020209127eda3b
def v216 : W := 0x7ffe38020209127f9e38
def v217 : W := 0xffc07fe07fffffd7423f727edb7f
def v218 : W := 0x7ffe3f020209123bce3a
def v219 : W := 0x7fff800000111076ed800000
def v220 : W := 0x7ffff8020209123baeb8
def v221 : W := 0xe0000000001001e40200009
def v222 : W := 0x7fffff020209127fffbf
def v223 : W := 0x7fffff020209127fefff
def v224 : W := 0x7fffff020209127fdf7f
def v225 : W := 0x7fffff020209127fbffd
def v226 : W := 0x7fffff020209127ffefb
def v227 : W := 0x7fffff020209127fffff
def v228 : W := 0x7fffff020209127ffffe
def v229 : W := 0x1c0000000010409c000924
def v230 : W := 0x63e3ffffbf8e3f33b36dff3bcf3e
def v231 : W := 0xfff800000010004c9000000
def v232 : W := 0x9c1c00007fffc0ce4e80005db6c0
def v233 : W := 0xbc3c7ffc43ffff39387ffc236dbf
def v234 : W := 0xfffbf8e3803020ddb3b8e38
def v235 : W := 0xbc3c7fffc3ffff39386dff236dbe
def v236 : W := 0xc03ffffffc0fffd116ff76f64b7f
def v237 : W := 0x7ffc00003f11107f7422493f
def v238 : W := 0xffc07ffffff03fd7507f76eed93f
def v239 : W := 0xffc07ffc7ff03fd7507ffc6ed93f
def v240 : W := 0x7ffc00003f11106dfc22493e
def v241 : W := 0xbc3c00007fffc02a2a00005db6c0
def v242 : W := 0xbc3c000043ffc0ec6c80004534c0
def v243 : W := 0x7fff80003f11107ffea2493f
def v244 : W := 0x7fff80003f11107ffda2493f
def v245 : W := 0x7fff80003f11107fffa2493e
def v246 : W := 0x7fff80003f11107fff22493f
def v247 : W := 0x7fff80003f11107fffa2493f
def v248 : W := 0x63ff8fffbf8ff82bbb4ddf3bafbc
def v249 : W := 0x3800000000000878000100240
def v250 : W := 0xffff8000000000eced8000000000
def v251 : W := 0xffffffffffffc0fffff6edddb6c0
def v252 : W := 0x23801f80000020a10089000000
def v253 : W := 0x9c0070007ff03fd6403b206ed01b
def v254 : W := 0x23801fbf8e3822a3099b3b8e38
def v255 : W := 0xbc3ff1ffc3ffff38bb61bf136fb6
def v256 : W := 0xbc3ff1fc43ffff38bfe1bc136ff6
def v257 : W := 0x3f801c000fc028bb409c112fa4
def v258 : W := 0xffff801c7fffc0eeffc09c5dbfe4
def v259 : W := 0x3f801f800fc028bfc09e912fe4
def v260 : W := 0x3f801f800fc028bfc09d912fe4
def v261 : W := 0xffc07fe0000000d5403660000000
def v262 : W := 0x3f801f800fc028bfc09f912fa4
def v263 : W := 0x3f801f800fc028bfc09f112fe4
def v264 : W := 0x3f801f800fc028bfc09f912fe4
def v265 : W := 0x202001fc3f8e382222099a3b8e38
def v266 : W := 0x3ffe1ffc0fff0016da16f40b6d
def v267 : W := 0x202000003f8e38222209123b8e38
def v268 : W := 0x202001fc00000020200088000000
def v269 : W := 0x23c001e03f8e3823a30ddb3b8e38
def v270 : W := 0x7fe38fffbffe383bab2dfb3beeba
def v271 : W := 0x23c001e000000021a104c9000000
def v272 : W := 0x801c70007c0fffc016da16f40b6d
def v273 : W := 0x202001fc43ffff20200198036db6
def v274 : W := 0xbffc71fc43ffff3bb965fd0bedb6
def v275 : W := 0x3fc001e003f0003fe925e90bf492
def v276 : W := 0x3fc001e003f0003fe925e90be492
def v277 : W := 0xc03ffe1f800000c014d204800000
def v278 : W := 0xfffffffffc0ffffdfffefff40b6d
def v279 : W := 0x3fc07fe07ff03f17403f606ed01b
def v280 : W := 0x3fff80007fffc02eef80005db6c0
def v281 : W := 0x40000e003c003800000800200008
def v282 : W := 0x3fffffff8000003dfdf6ed800000
def v283 : W := 0x40038e03bc000000020802300208
def v284 : W := 0x402380003c0e0000020000100200
def v285 : W := 0xc3fffe1ffc0fffc756de56fc9b6d
def v286 : W := 0x40238e1f80000000000000000000
def v287 : W := 0xe3fffffffc0fffe1b7dedff40b6d
def v288 : W := 0x4023fe1fbc0e3f00125a16b00b2d
def v289 : W := 0xe3ffffffff8fff23b34ddf3b8f3c
def v290 : W := 0xe3ffffffff8fffc316df56fe8b7d
def v291 : W := 0x40238e1fbf8e38020209123b8e38
def v292 : W := 0x40238e1fbc0e3820a3089b310e28
def v293 : W := 0x40238fffbc0e3801020ddb320a38
def v294 : W := 0x43c380003c000002830000188200
def v295 : W := 0x403ffe1fbc0fffc016da16f40b6d
def v296 : W := 0x403f8e1fbc0ff80016c816b00b6c
def v297 : W := 0x43c00e003c000003000c40288008
def v298 : W := 0xffc3ffe07ff03fd7c7bf607ed25b
def v299 : W := 0xffc3ffe3fff03fd746bf62fed25b
def v300 : W := 0x43c38e003c0000c7469e407c9249
def v301 : W := 0xffff8e007fffc0efef9e407db6c9
def v302 : W := 0xbc3c000043ffff28280110036db6
def v303 : W := 0x9c1c700043ffff18186134036db6
def v304 : W := 0xbc3c700043ffc738386024016586
def v305 : W := 0x43c38e03bc0000c7c79e43b88208
def v306 : W := 0x43c38e03bc0000c7c79e42fc9249
def v307 : W := 0x43c38e03bc0000c7c79e41fc9249
def v308 : W := 0x43c38e03bc0000c7c79e437c9249
def v309 : W := 0x43c38e03bf8e3803830d533b8e38
def v310 : W := 0x43c38e03bc0000c7c79e43fc9249
def v311 : W := 0xbc3c71fc000000383860ac000000
def v312 : W := 0x43c38e0380000001810441000000
def v313 : W := 0x43c38fff800000018104c9000000
def v314 : W := 0xffffffffc3fffffdfdf7fd836db6
def v315 : W := 0x43c38fffbc000003830ccb388208
def v316 : W := 0x43c38fff800000c5c596c9800000
def v317 : W := 0x43c38fffbf8e3803830ddb3b8e38
def v318 : W := 0x43e38fffbc0e3823a30ddb3b8e38
def v319 : W := 0x43c3ffff800000119176ed800000
def v320 : W := 0x43e38e1fbc0e3803830c53388a28
def v321 : W := 0x43e38e1fbc0e0023a30cdb398e28
def v322 : W := 0x43e38fffbc0e3803830ddb3a8a38
def v323 : W := 0x43ffffff800000fdfdf6ed800000
def v324 : W := 0x60238fffbf8e382022099a330e38
def v325 : W := 0x63c00fe03f8e3803020d523b8e38
def v326 : W := 0x63c00fe000000001000440000000
def v327 : W := 0xffe3fffffff03ff7e13fe96ed01b
def v328 : W := 0xffe3fffffffe3f33a32dfb3bce3a
def v329 : W := 0xffe3fffffffe3fd7423f727eda3b
def v330 : W := 0x63c00fe03f803823a10dc92b8418
def v331 : W := 0x63e3800000000020a10000000000
def v332 : W := 0x63c38fe3bf803803830d433a8218
def v333 : W := 0x63c07fe03f803f13003f602ac01b
def v334 : W := 0x63c00fffbf803803000ddb2a8838
def v335 : W := 0x63c38fe3bf800023a30dcb3b8618
def v336 : W := 0x63c38fffbf803823a30ddb3b8e38
def v337 : W := 0x63c38fffbf803803830ddb3a8a38
def v338 : W := 0x63e00ffc3f8e3823200dd82b8c38
def v339 : W := 0x63c000003f800002000000088000
def v340 : W := 0x63e38e03bf8e0023a30c43398608
def v341 : W := 0x63e380003f8e3822a309123b8e38
def v342 : W := 0x63e381e03f8e0023a305c91b8610
def v343 : W := 0x63e3801fbf8e0022a3009b198e20
def v344 : W := 0x63e381fc3f8e3822a301981b8e30
def v345 : W := 0x63e38fff80000001000440000000
def v346 : W := 0x63e38fe03f8e3823a30d403b8618
def v347 : W := 0x63e38e1fbf8e3822a30812398e28
def v348 : W := 0xbc1c71e043ffff18186134036db6
def v349 : W := 0x9c1c71fc43ffff181861bc036db6
def v350 : W := 0xbc1c71e043ffff383861bc036db6
def v351 : W := 0xbfdc00007fffc0eeef80005db6c0
def v352 : W := 0xbfc071e07ff03fd7403f606ed01b
def v353 : W := 0xdfdf80007fffc0cecf80005db6c0
def v354 : W := 0x63e3ffffbf8e3f23b35fdfbb8f3d
def v355 : W := 0xffff8e1fffffc0eeef80005db6c0
def v356 : W := 0xffdc00007fffc0ce4e80005db6c0
def v357 : W := 0xffff801fffffc0eeef80895db6c0
def v358 : W := 0xbc3ff1ffc3ffff38b961bd036db6
def v359 : W := 0xffe3fffffff03fd7403f606ed01b
def v360 : W := 0xfc3fffffc3ffff383861bc036db6
def v361 : W := 0x63e38fffbf8e38e7e79fdbbb8e38
def v362 : W := 0x63e3ffffbf8e3833b37fffbb8e38
def v363 : W := 0x7fc00fe03ff03817402d602ad01a
def v364 : W := 0x63ff8fffbf8e382bbfcddfbb8e38
def v365 : W := 0x63e3ffffbf8e3f33a33ffb3bce3b
def v366 : W := 0x63ff80003f8fc02aaf800019a6c0
def v367 : W := 0x63ff8fffbf8ff82baf8ddb3baef8
def v368 : W := 0x63ff8fffbf8ff823b7cddfbb8f7c
def v369 : W := 0x7fe38fffbffe3837e32dfb3bde3a
def v370 : W := 0x7fe38fffbf8e383feb2dfb3b8e38
def v371 : W := 0x7fe380003ffe002eeb000019b680
def v372 : W := 0x7fe38fffbffe382feb0ddb3bbeb8
def v373 : W := 0x80007000400007c0001200440001
def v374 : W := 0x801c00004001c0c0048000440040
def v375 : W := 0xfffffffffff03ffffdffedeed01b
def v376 : W := 0x9c1c70004071c7dc5ce0244471c6
def v377 : W := 0x803ff01fc00fc7c016d216d40b65
def v378 : W := 0x803c701c400fffc014d214c40965
def v379 : W := 0x801c7e1fc001ffc014da16e4096d
def v380 : W := 0x9c000000407000c4400000441000
def v381 : W := 0x9c007fe040703fd5403f6066501b
def v382 : W := 0x9c1c70004071c7cc5cd204c431c5
def v383 : W := 0x9c1c70004071c7dc4cb2204470c3
def v384 : W := 0x9c1c70004071c7d81cf224c461c7
def v385 : W := 0x9c1c70004071c7dc587224447187
def v386 : W := 0xbfc071e043f007d74037604ed013
def v387 : W := 0xbc3c71fc43fffff83cf3bcc76df7
def v388 : W := 0xbc0071e043f03fd4403320465013
def v389 : W := 0x9c3f8000407fc0ecef80005536c0
def v390 : W := 0xbc3c71fc43fffffc7ce1bc477df6
def v391 : W := 0xbc3c71fc43fffffc7873bc477db7
def v392 : W := 0xc03ffe1fbc0e38c016da16b00a28
def v393 : W := 0xbfdc000043f1c0eeed80004db4c0
def v394 : W := 0xffc07fe03f8038d7403f602a8018
def v395 : W := 0xffe3ffffbf8e38f7e33ffb3b8e38
def v396 : W := 0xffff80003f8e00eeef8000198600
def v397 : W := 0xffffffffbf8038fffdffedaa8018
def v398 : W := 0xffff8fffbf8e38efef8ddb3b8e38
def v399 : W := 0xffffffffbc0000fffffeefb88208
def v400 : W := 0xffffffffbc0e38fdfffeffb00a28
def v401 : W := 0xffffffffbf8e383bbb6dff3b8e38
def v402 : W := 0xffffffffbf8e00fffff6ed998600
def v403 : W := 0xffffffffbf8e38ffffffffbb8e38
def v404 : W := 0xe3ffffffbf8e38e3b7dfdfbb8e38
def v405 : W := 0x63e38fffbc000023a304c9188200
def v406 : W := 0x63e38fff800000e1a596c9800000
def v407 : W := 0x63e38fff80000025e104c9000000
def v408 : W := 0x63e38fff80000021a584c9800000
def v409 : W := 0x63e38fff80000021a116c9800000
def v410 : W := 0x63e38fff80000021a104c9010400
def v411 : W := 0x63e38fff80000021b144cd800000
def v412 : W := 0x63e38fff80000029a904c9000000
def v413 : W := 0x63e38fff80000031a124e9000000
def v414 : W := 0x63e38fff800000e5e584c9000000
def v415 : W := 0x63e38fff800000e5e116c9000000
def v416 : W := 0x63e38fffbc000021a30ccb300208
def v417 : W := 0x63e38fff838e0021a104c9010400
def v418 : W := 0x63e38fffbc000023a10cc9288008
def v419 : W := 0x63e38fffbc0e0021a304c9100200
def v420 : W := 0x63e38fffbc003821a10cc9200008
def v421 : W := 0x63e38fffbc003823a30ddb3a8a38
def v422 : W := 0x63e38fffbc0e3801020c52300a28
def v423 : W := 0x63e38fffbc0e0023a30cdb398e28
def v424 : W := 0x63e38fffbc0e3823a30cdb388a28
def v425 : W := 0x63e38fffbc0e3821a30cdb310e28
def v426 : W := 0x63e38fffbc0e3821a30ddb320a38
def v427 : W := 0x63e38fffbf800023a30dcb3b8618
def v428 : W := 0x63e38fffbf800023a104c9088000
def v429 : W := 0x63e38fffbf803803000d402a8018
def v430 : W := 0x63e38fffbf803823a30dcb3a8218
def v431 : W := 0x63e38fffbf803823a10dc92b8418
def v432 : W := 0x63e38fffbf803823a10ddb2a8838
def v433 : W := 0x63e38fffbf8e0023a30ddb3b8e38
def v434 : W := 0x63e38fffbf8e0023a305c91b8610
def v435 : W := 0x63e38fffbf8e0023a304db198e20
def v436 : W := 0x63e38fffbf8e0023a30ccb398608
def v437 : W := 0x63e38fffbf8e3823a10dd92b8c38
def v438 : W := 0x63e38fffbf8e3803830d533a8a38
def v439 : W := 0x63e38fffbf8e3803020d523b8e38
def v440 : W := 0x63e38fffbf8e3803020ddb3a8a38
def v441 : W := 0x63e38fffbf8e3822a3099a3b8e38
def v442 : W := 0x63e38fffbf8e3821a30ddb330e38
def v443 : W := 0x63e38fffbf8e3823220dda3b8e38
def v444 : W := 0x63e38fffbf8e3823a30dc93b8618
def v445 : W := 0x63e38fffbf8e3823a30cdb398e28
def v446 : W := 0x63e38fffbf8e3823a305d91b8e30
def v447 : W := 0x63e38fffbf8e3823a30d523b8e38
def v448 : W := 0x63e3ffff80000021b156cd800000
def v449 : W := 0x63e38fffbf8e3823a30ddb3a8a38
def v450 : W := 0x63e3ffff80000031a136e9000000
def v451 : W := 0xffffffffffffffffffffffbbefbe
def v452 : W := 0x7fe38fff8000002de904c9000000
def v453 : W := 0x63ff8fff80000029b944cd000000
def v454 : W := 0x63ff8fff80000021b5c4cd800000
def v455 : W := 0x63e3ffff800000f5f5f6ed800000
def v456 : W := 0x63ff8fff80000029ad84c9000000
def v457 : W := 0x63ff8fff800000edfdd6cd800000
def v458 : W := 0x63ffffff80000039bdf6ed800000
def v459 : W := 0x7fc07fe03ff03fd7403f606ed01b
def v460 : W := 0x7fc3ffff800000fdfdf6ed800000
def v461 : W := 0x7fff8fff800000fdfdf6ed800000
def v462 : W := 0x7fe3ffff8000003df976ed800000
def v463 : W := 0x7fe38fff80000039a924e9000000
def v464 : W := 0x7fe38fff80000035e124e9000000
def v465 : W := 0x7fe38fff800000fdedb6e9800000
def v466 : W := 0x7fff80003fffc0eeef80005db6c0
def v467 : W := 0x7fff8fff8000003dfde4ed800000
def v468 : W := 0x801c70007f8fffc216db16ff8f7d
def v469 : W := 0xfc3fffffffffffd016fb36f64b7f
def v470 : W := 0x9c1c00007ffff8ce4e89127fbef8
def v471 : W := 0x9c0070007ffe3fd6423b327fde3b
def v472 : W := 0x9c1c70007fffffd656fb36fedb7f
def v473 : W := 0xfffc7fe07fffffff683f606ff49b
def v474 : W := 0xfffc71fc7ffffffe7861bc4ffdb6
def v475 : W := 0xfffc7ffc7fffffd7507f746ed93f
def v476 : W := 0xfffff1e07ffffffeefa1205ff6d2
def v477 : W := 0xbc3c00007ffff82a2a09123baeb8
def v478 : W := 0xbc3c71fc43ffff181861340269b6
def v479 : W := 0xbc3c71e043ffff382821a8036492
def v480 : W := 0xbc3c71e043ffff38282130036db6
def v481 : W := 0xbc3c71e043ffff38386124036596
def v482 : W := 0xbc3c71fc43ffc0383860ac012480
def v483 : W := 0xbc3c71fc43ffff10106134036db6
def v484 : W := 0xbc3c71fc43ffff101061bc024936
def v485 : W := 0xbc3c71fc43ffff38386134036db6
def v486 : W := 0xbc3c71fc43ffff382821b8036cb2
def v487 : W := 0xbc3c71fc43ffff303061bc034d36
def v488 : W := 0xbc3c71fc43ffff2838419c032db4
def v489 : W := 0xbc3c71fc43ffff383860bc012da4
def v490 : W := 0xbc3c71fc43ffff383861bc024936
def v491 : W := 0xbc3c71fc43ffff383861ac036492
def v492 : W := 0xbfc071e07ff03f17402d606ed01b
def v493 : W := 0xbffc00007fffc02eeb00005db6c0
def v494 : W := 0xfffffe1fffffffc656da16fc9b6d
def v495 : W := 0xfffffffffc0fffd556fe76f40b6d
def v496 : W := 0xc03ffe1ffc0fff00124816740b6d
def v497 : W := 0xc03ffe1ffc0fffc014da14e4092d
def v498 : W := 0xc03ffe1ffc0fffc0069a12740a69
def v499 : W := 0xc03ffe1ffc0fffc0125a16740b2d
def v500 : W := 0xc03ffe1ffc0fffc016d214d40b64
def v501 : W := 0xc03ffe1ffc0fffc016c816740b6c
def v502 : W := 0xc03ffe1ffc0fffc016da04f40249
def v503 : W := 0xe3e3ffff800000e1a116c9000000
def v504 : W := 0xc3ffffff800000d5d5f6ed800000
def v505 : W := 0xdfdfffff800000ddddf6ed800000
def v506 : W := 0xe3ffffff80000021b144cd000000
def v507 : W := 0xe3ff8fff800000e1a584c9000000
def v508 : W := 0xe3ffffff800000c114d644800000
def v509 : W := 0xe3ffffff800000e9bdd6cd800000
def v510 : W := 0xe3ffffff800000e5f5d6cd800000
def v511 : W := 0xe3ffffff800000f1b5f6ed800000
def v512 : W := 0xffffffe07fffffd746bf607ed25b
def v513 : W := 0x63e3ffff80000031b164ed000000
def v514 : W := 0xffc07fe07ff03fd3003f606ec01b
def v515 : W := 0xffc071e07ff03fd74025604ed012
def v516 : W := 0xffc071e07ff03fd64029206ed01b
def v517 : W := 0xffc071e07ff03fd64033204ed013
def v518 : W := 0xfffffffffff03fd754ff64eed01b
def v519 : W := 0xffc07fe07ff03f13002d606ed01b
def v520 : W := 0xffc07fe07ff03fc7401f406e9019
def v521 : W := 0xffe38fff800000e5e104c9000000
def v522 : W := 0xffc07fe07ff03fd7403e606c9009
def v523 : W := 0xffc07fe07ff03fd7402d606ed01a
def v524 : W := 0xffc07fe07ff03fd6403b206ed01b
def v525 : W := 0xffc07fe07ff03fd5403f6066401b
def v526 : W := 0xffc07fe07ff03fd74037604ed012
def v527 : W := 0xffc3ffff800000d5d5f6ed800000
def v528 : W := 0xffe3ffff800000f5e5b6e9800000
def v529 : W := 0xffe3ffff800000d5403660000000
def v530 : W := 0xffe3ffff80000031a124e9000000
def v531 : W := 0xffe3ffff800000fde936e9000000
def v532 : W := 0xffe3ffff800000f5f176ed800000
def v533 : W := 0xffff80007fffc0c64680005db6c0
def v534 : W := 0xfffc00007fffc0eee900004db480
def v535 : W := 0xfffc00007fffc0ee6a00005db6c0
def v536 : W := 0xfffc00007fffc0ee6c80004db4c0
def v537 : W := 0xffff80007fffc02aab00005db6c0
def v538 : W := 0xffff80007fffc0ecef80005526c0
def v539 : W := 0xffff80007fffc0e6e780005d9640
def v540 : W := 0xffff80007fffc0ce4e80005cb2c0
def v541 : W := 0xffff80007fffc0c6c780005c9240
def v542 : W := 0xffff80007fffc0eaaf80005da6c0
def v543 : W := 0xffff80007fffc0eeeb00005db680
def v544 : W := 0xffff80007fffc0ee6e80005db6c0
def v545 : W := 0xffff80007fffc0eeed80004db480
def v546 : W := 0xffff8fff800000eded96c9800000
def v547 : W := 0xffff80007fffc0eeef80005c9240
def v548 : W := 0xffff8fff800000fdeda4e9000000
def v549 : W := 0xffff8fff800000edfdc4cd800000
def v550 : W := 0xffffffff800000fdfdf664800000
def v551 : W := 0xffffffff800000edfdd6cd800000
def v552 : W := 0xffffffff80000039bde4ed800000
def v553 : W := 0xffffffff80000039b976ed800000
def v554 : W := 0xffffffff8000003df964ed000000
def v555 : W := 0xffffffff800000d5d5f665800000
def v556 : W := 0xffffffff800000d554f6ed800000
def v557 : W := 0xffffffff800000dd5cf664800000
def v558 : W := 0xffffffff800000fd7cf6ec800000
def v559 : W := 0xffffffff800000f9bdf6ed800000
def v560 : W := 0xffffffff800000f5f5f6ed800000
def v561 : W := 0xffffffff800000fcfdf2ac800000
def v562 : W := 0xffffffff800000fdf976ed000000
def v563 : W := 0xffffffff800000fdedb6e9000000
def v564 : W := 0xffffffff800000fdfde4ed000000
def v565 : W := 0xffffffff800007fdfdf6ed804106
def v566 : W := 0xffffffff800000fdfdf6edc41001
def v567 : W := 0xffffffff800000fdfdf6ed812480
def v568 : W := 0xffffffff800000fdfdf6ed810400
def v569 : W := 0xffffffff800000fdfdf6edc40041
def v570 : W := 0xffffffff800007fdfdf6ed800105
def v571 : W := 0xffffffff800000fdfdf6edc41040
def v572 : W := 0xffffffff800007fdfdf6ed804003
def v573 : W := 0xffffffff800fc0fdfdf6ed812480
def v574 : W := 0xffffffff8001c0fdfdf6ed8020c0
def v575 : W := 0xffffffff8001c0fdfdf6ed800144
def v576 : W := 0xffffffff8001c0fdfdf6ed802184
def v577 : W := 0xffffffff807000fdfdf6ed805002
def v578 : W := 0xffffffff807000fdfdf6ed803080
def v579 : W := 0xffffffff807000fdfdf6ed806082
def v580 : W := 0xffffffffc071c7fdfdf6edc45147
def v581 : W := 0xffffffffc07007fdfdf6ed804002
def v582 : W := 0xffffffffc001c7fdfdf6ed800104
def v583 : W := 0xffffffffc0003ffdfdf6ed800000
def v584 : W := 0xffffffffc00007fdfdf6edc40001
def v585 : W := 0xffffffff83f000fdfdf6ed812480
def v586 : W := 0xffffffffc001c0fdfdf6edc40040
def v587 : W := 0xffffffffc00fc0fdfdf6ed800000
def v588 : W := 0xffffffffc07000fdfdf6edc41000
def v589 : W := 0xffffffffc071c739b964ed006186
def v590 : W := 0xffffffffc071c0fdfdf6ed802080
def v591 : W := 0xffffffffc071c7d554f664c45147
def v592 : W := 0xffffffffc071c7fdfdf6edc431c5
def v593 : W := 0xffffffffc3ffc7fdfdf6ed816586
def v594 : W := 0xffffffffc071c7fdfdf6edc471c6
def v595 : W := 0xffffffffc071c7fdfdf6edc470c3
def v596 : W := 0xffffffffc071c7fdfdf6edc461c7
def v597 : W := 0xffffffffc071c7fdfdf6edc47187
def v598 : W := 0xffffffffc3f000fdfdf6ed800000
def v599 : W := 0xffffffffc3ffc0fdfdf6edc534c0
def v600 : W := 0xffff80007fffc0eeef92005db6c1
def v601 : W := 0xffff80007fffc0eeef80885db6c0
def v602 : W := 0xfffffffffc0000fdfdf6edc40000
def v603 : W := 0xffff80007fffc0eeef80895db6c0
def v604 : W := 0xffff80007fffc0eeef9200ddb6c1
def v605 : W := 0xffff80007fffc0eeef9200ddb6c0
def v606 : W := 0xffff8003ffffc0eeef8001ddb6c0
def v607 : W := 0xffffffff838e00fdfdf6ed810400
def v608 : W := 0xffc07fe07ff03fd744bf606ed05b
def v609 : W := 0xffff8003ffffc0eeef80035db6c0
def v610 : W := 0xffff8e03ffffc0eeef9200ddb6c0
def v611 : W := 0xfffff0007fffffeeef80005db6c0
def v612 : W := 0xfffff0007fffc7eeef92005db6c1
def v613 : W := 0xfffffe007fffc0eeef92005db6c0
def v614 : W := 0xffc07fe3fff03fd7403f62eed01b
def v615 : W := 0xffc07fe07ff03fd744bf60eed05b
def v616 : W := 0xffc07fe07ff03fd744bf60eed01b
def v617 : W := 0xffc07fe3fff03fd7403f61eed01b
def v618 : W := 0xffc3ffe3fff03fd744bf60eed01b
def v619 : W := 0xffc07fe3fff03fd7403f636ed01b
def v620 : W := 0xffdc7fe07ff1ffd744bf606ed05b
def v621 : W := 0xbc3c71fc43ffff38b961bd036db6
def v622 : W := 0xdc3ffe1ffc7fffc456da16f41b6d
def v623 : W := 0xc03ffe1ffc0fffc456da16f40b6d
def v624 : W := 0xffffffe07ff03fd744bf606ed01b
def v625 : W := 0xfffc7fe07fffffd7403f606ed01b
def v626 : W := 0xc03ffe1ffc0fffc456da16f41b6d
def v627 : W := 0xfffffe1ffc0fffc456da16f40b6d
def v628 : W := 0xfc3ffe1fffffffc016da16f40b6d
def v629 : W := 0xbc3c71fc43ffff38b961bc036db6
def v630 : W := 0xbc3c71ffc3ffff383861be836db6
def v631 : W := 0xbc3c71ffc3ffff383861bd836db6
def v632 : W := 0xbc3c71ffc3ffff383861bf036db6
def v633 : W := 0x63e38fffbffe3823a30ddb3bde3a
def v634 : W := 0x63e38fffbf8ff823a30ddb3b8f7c
def v635 : W := 0x63e38fffbf8e3f23a30ddb3bce3b
def v636 : W := 0x63e38fffbf8e3f23a30ddb3b8f3d
def v637 : W := 0x63e38fffbf8e382bab0ddb3baeb8
def v638 : W := 0x63e38fffbf8e3f23a30ddb3bcf3e
def v639 : W := 0x63e38fffbf8ff823a30ddb3bafbc
def v640 : W := 0x63e38fffbf8ff823a30ddb3baef8
def v641 : W := 0x63e38fffbffe3823a30ddb3bbeb8
def v642 : W := 0x63e38ffffffff823a30ddb3baeb8
def v643 : W := 0x63e38fffff8fff23a30ddb3b8f3c
def v644 : W := 0x63e38fffbffe3823a30ddb3beeba
def v645 : W := 0x63e38ffffffe3f23a30ddb3bce3a
def v646 : W := 0x63ff8fffbf8ff82bab0ddb3baeb8
def v647 : W := 0x7fe38fffbffe382bab0ddb3baeb8
def v648 : W := 0xdc3ffe1ffc7fffd456fa36f45b6f
def v649 : W := 0xdc3ffe1ffc0fffdc5efa36f40b6d
def v650 : W := 0xffdc7fe07ff03fdf5cff64eed01b
def v651 : W := 0xffdc7fe07ff1ffd754ff64eed15f
def v652 : W := 0xfffff0007fffc0fefff224ddb6c0
def v653 : W := 0x63e38fffbf8e382bab0ddb3b8e38
def v654 : W := 0x9c1c70004001c0dc5cf224c40040
def v655 : W := 0x9c1c7000000000dc5cf224c41001
def v656 : W := 0x9c1c7000000000dc5cf224c40041
def v657 : W := 0x9c1c7000000000dc5cf224c41040
def v658 : W := 0x9c1c7000400007dc5cf224c40001
def v659 : W := 0x9c1c7000407000dc5cf224c41000
def v660 : W := 0x9c1c70004001c7d454f224c40145
def v661 : W := 0x9c1c7000407007d454f224c45003
def v662 : W := 0x9c1c70004071c7dc5cf224c471c7
def v663 : W := 0x9c1c70004071c7dc5cf224c461c7
def v664 : W := 0x9c1c70004071c7dc5cf224c431c5
def v665 : W := 0x9c1c70004071c7dc5cf224c45147
def v666 : W := 0x9c1c70004071c7dc5cf224c47187
def v667 : W := 0x9c1c70004071c7dc5cf224c470c3
def v668 : W := 0x9c1c70004071c7dc5cf224c471c6
def v669 : W := 0xe3ff8fffff8ff823a30ddb3b8e38
def v670 : W := 0xbc3c01fc43fff828280198032cb0
def v671 : W := 0xe3e3ffffff8e3f23a30ddb3b8e38
def v672 : W := 0xffe38ffffffe3823a30ddb3b8e38
def v673 : W := 0xffff8fffbf8e382bab0ddb3b8e38
def v674 : W := 0xffff8fffffffff2bab0ddb3befbe
def v675 : W := 0xffff8003ffffc0eeef8002ddb6c0
def v676 : W := 0xfc000000010012da4
def v677 : W := 0x28280088012480
def v678 : W := 0x0
def v679 : W := 0x20a10089010400
def v680 : W := 0x28a90089000000
def v681 : W := 0x28a90000012480
def v682 : W := 0x3f0000081220092d
def v683 : W := 0xc4449200800000
def v684 : W := 0x3f00000110024936
def v685 : W := 0x3f0000090022401b
def v686 : W := 0x3f000020001000ad012
def v687 : W := 0xfc000020012100b64
def v688 : W := 0xfc0000200001126c0
def v689 : W := 0x3f00000000100036492
def v690 : W := 0x3f0000200000009b480
def v691 : W := 0x3c0000020200005c9240
def v692 : W := 0x3c0000020008006c9009
def v693 : W := 0x3c000000020802740249
def v694 : W := 0x43ffc000000000012480
def v695 : W := 0x400fff00000010000924
def v696 : W := 0x4071c700000000006186
def v697 : W := 0x43f03f00000100024012
def v698 : W := 0x7c0fc000020000540240
def v699 : W := 0x7c003f00000800640009
def v700 : W := 0x7ff000020000004c9000
def v701 : W := 0x7fffff00020912776fff
def v702 : W := 0x7fffff020208127dbfed
def v703 : W := 0x7fffff020201105ffff6
def v704 : W := 0x7fffff020009106ffdbf
def v705 : W := 0x7fffff020209007ff6db
def v706 : W := 0x1f8000000010408d800000
def v707 : W := 0x1f8000000000009b000820
def v708 : W := 0x1f80000000104016800924
def v709 : W := 0x1e0000000100021a8024012
def v710 : W := 0x1e0000000010005c9020010
def v711 : W := 0x1e0000000110024e9000000
def v712 : W := 0xe0380000001001641800000
def v713 : W := 0xe0380000000001a02a00009
def v714 : W := 0x1fc00003800000198020830
def v715 : W := 0xe0380000001000c43200008
def v716 : W := 0xfe000003801000d40220018
def v717 : W := 0xe1f80003800000812200828
def v718 : W := 0x71fc000000101060ac000000
def v719 : W := 0x700000000710003220004003
def v720 : W := 0x700000000010107224800000
def v721 : W := 0x700000000700105204800105
def v722 : W := 0x701c00003f00104014000924
def v723 : W := 0x700000000710106024004106
def v724 : W := 0x71e000003f10002120024012
def v725 : W := 0x1e000000011002560024012
def v726 : W := 0x7e0000003f00001a00200009
def v727 : W := 0x71fc43ffff101061bc036db6
def v728 : W := 0x7e1f80000000105204800000
def v729 : W := 0x7fe000000011003660000000
def v730 : W := 0x7e1ffc0fff00125a16f40b6d
def v731 : W := 0x7fe07ff03f13003f606ed01b
def v732 : W := 0x7fff80003811107fffa20838
def v733 : W := 0x7fff80003f01105fdfa2093d
def v734 : W := 0x20001c000e0020200098010c20
def v735 : W := 0x7fff80003f11107feda2401b
def v736 : W := 0x7fff80003f111077fd824936
def v737 : W := 0x7fff80003f11003ffb22483b
def v738 : W := 0x7fff80003f11107effa0092d
def v739 : W := 0x1c0000000000081cc004800000
def v740 : W := 0x3800380000000830003100200
def v741 : W := 0x3800380000000068002900240
def v742 : W := 0x3800380000000858001800000
def v743 : W := 0x1c00000001c0080c80000020c0
def v744 : W := 0x1c00000001c00014c004800144
def v745 : W := 0x1c00000001c008184004002184
def v746 : W := 0x23801f800e0000020012100a20
def v747 : W := 0x238000000e0020a30000110600
def v748 : W := 0x20001c000e3800000010000820
def v749 : W := 0x238fff800e3821a30ddb330e38
def v750 : W := 0x3c0000000fc028280000012480
def v751 : W := 0x7fff80003f10107bbea2493f
def v752 : W := 0x3c001c000fc000104014000924
def v753 : W := 0x3f8000000fc000068000100240
def v754 : W := 0x3c71fc000fff383861bc036db6
def v755 : W := 0x3c001c43ffff2838419c036db6
def v756 : W := 0x3f800000000028ad8000000000
def v757 : W := 0x3f80007fffc02aaf80005db6c0
def v758 : W := 0x3f801f8000000014c004800000
def v759 : W := 0x3f801f800e0028bfc09f910e20
def v760 : W := 0x1c0000000070000c480000003080
def v761 : W := 0x3f801f800fc028bfc09f900b64
def v762 : W := 0x3f801f800fc028af809b112ee0
def v763 : W := 0x3f801f800fc0283ec09e912fe4
def v764 : W := 0x3f801f800fc020b7c09f910f64
def v765 : W := 0x3f801f800fc028bfc016912fe4
def v766 : W := 0x3f801f800fc028bdc09d812da4
def v767 : W := 0x3f801f800fc028bfc08d9126c0
def v768 : W := 0x3c0000000000005c10441000000
def v769 : W := 0x3fffff80000039bdf6ed800000
def v770 : W := 0x3ffe1f800fff0016da16b00b6d
def v771 : W := 0x3f801ffc0fff0016c816f40b6d
def v772 : W := 0x3c0000000000003810441088000
def v773 : W := 0x3c0000000000007400440089000
def v774 : W := 0x3c0000000000006c10000089000
def v775 : W := 0x1c0000000000001c482020000000
def v776 : W := 0x20200000038e0020200000010400
def v777 : W := 0x200001e003800020200188030410
def v778 : W := 0x1c00000000700018082020006082
def v779 : W := 0x1c00000000700014402020005002
def v780 : W := 0x200001e003803800000100020010
def v781 : W := 0x20200fff838e3821200ddb230c38
def v782 : W := 0x23e381ff838e0023a305db1b8e30
def v783 : W := 0x23c0000003800022a10000098400
def v784 : W := 0x203c01fc038ff82838419c032db4
def v785 : W := 0x202381ff838e3820a3019b130e30
def v786 : W := 0x23c001e0038000030005400a8010
def v787 : W := 0x23c00fff83803823a10ddb2b8c38
def v788 : W := 0x23e001fc038e3823a105d90b8c30
def v789 : W := 0x3c0001e003f00010002120024012
def v790 : W := 0x3c0001e0000000382820a8000000
def v791 : W := 0x3c00000003f00028280000012480
def v792 : W := 0x3c2001fc03fe38382821b8036cb2
def v793 : W := 0x3c0001e043ffff382821b8036db6
def v794 : W := 0x3c0071fc03f03f383861bc036db6
def v795 : W := 0x3fc000000000002ce90000000000
def v796 : W := 0x3c3c01fc03ffc0383861bc036db6
def v797 : W := 0x3fc0000003f00006400000089000
def v798 : W := 0x3fc001e00380003fe925e90b8410
def v799 : W := 0x3fc001e000000015402460000000
def v800 : W := 0x3fc000007fffc02eeb00005db6c0
def v801 : W := 0x3fc001e003f0002fe905c90bb490
def v802 : W := 0x3fc001e003f00037e125e90bd412
def v803 : W := 0x3fc07fff8000003df976ed800000
def v804 : W := 0x3fc001e003f0003fe925600bf492
def v805 : W := 0x3fc001e003f0003f6825e80bf492
def v806 : W := 0x3fc001e003f0003ee921a80bf492
def v807 : W := 0x3fc001e003f0003de925e9036492
def v808 : W := 0x3fc001e003f0003fe924e909b480
def v809 : W := 0x3fc001e07ff03f17402d606ed01b
def v810 : W := 0x3fc001e003f0003fe925e90ad012
def v811 : W := 0x3fc07fe003f03f17403f602ad01b
def v812 : W := 0x400380003c0000c0068000540240
def v813 : W := 0x40000e003c0000c0001a00640009
def v814 : W := 0x3fff81ff8000003dfde4ed800000
def v815 : W := 0x3fff800003ffc02eef800019b6c0
def v816 : W := 0x40038e03800000c0049200800000
def v817 : W := 0x202071fc038e3f303061bc034d36
def v818 : W := 0x40038e03fc0fffc0069a12f40b6d
def v819 : W := 0x4003fe1fbc003fc016da16f40b6d
def v820 : W := 0x403f8e1fbc0fc0c016da16f40b6d
def v821 : W := 0x40238e1fbc0e38c0069a12f40a69
def v822 : W := 0x40238e1ffc0fff00020812740b6d
def v823 : W := 0x43c00e00000000c5401640000000
def v824 : W := 0x43c000003c0000c64000004c9000
def v825 : W := 0x43c38000000000c4c58000000000
def v826 : W := 0x43c00e007ff03fc7401f406ed01b
def v827 : W := 0x43c07fe03c003fd7403f606ed01b
def v828 : W := 0x43c380007fffc0c6c780005db6c0
def v829 : W := 0x43c38e03bc0000c3879e43fc8249
def v830 : W := 0x43c38e03bc0000c6c79a02fc9249
def v831 : W := 0x43c38e03bc0000c5c79e43f40249
def v832 : W := 0x43c38e03bc0000c7c79641dc9240
def v833 : W := 0x43c38e03bc0000c7c59e41ec9009
def v834 : W := 0x43c38e03bc0000c7c31e437c9209
def v835 : W := 0x43c38e03bc0000c7c78c437c9248
def v836 : W := 0x43ff8e1f800000edfdd6cd800000
def v837 : W := 0x43ff80003c0fc0eeef80005db6c0
def v838 : W := 0x63c00fe03f8038c7401f406e9019
def v839 : W := 0x63c00fe07ff03f03000d406ed01b
def v840 : W := 0x63e380003f8e00e6e780005d9640
def v841 : W := 0x63e380007fffc022a300005db6c0
def v842 : W := 0x3c001c0000002838408c000000
def v843 : W := 0x63e38fffbf8e38e7e31fdb7f9e39
def v844 : W := 0x63e38fffbf8e38e3a79fdbff8e79
def v845 : W := 0x63e38fffbf8e38e7e78ddb7f9e78
def v846 : W := 0x7fc380003ff000eeef80005db6c0
def v847 : W := 0x7fc00fe03ff000d7403f606ed01b
def v848 : W := 0x7fc38fe3800000fdedb6e9800000
def v849 : W := 0x801c7000000000c014d204800000
def v850 : W := 0x8000700040003f00000000000000
def v851 : W := 0x801c70004001c700104004000104
def v852 : W := 0x803c701c00000000104004000000
def v853 : W := 0x803c0000400fc000000000000000
def v854 : W := 0x9c1c0000000000cc4c8000000000
def v855 : W := 0x803c701c400fff2838409c012da4
def v856 : W := 0x803c71fc400fff101061bc024936
def v857 : W := 0x803c701c7c0fff00124816740b6d
def v858 : W := 0x803c701c43ffff00104114036db6
def v859 : W := 0x803c7e1fc00fff00105a16a0092d
def v860 : W := 0x9c007000000000d4403220000000
def v861 : W := 0x803ff01fc00fff0016c016900b64
def v862 : W := 0x9c00700040700710002020004002
def v863 : W := 0x9c1c700000000018186024000000
def v864 : W := 0x9c1c00004071c008080000002080
def v865 : W := 0xbc0071e043ffff10002130036db6
def v866 : W := 0xbc0071e000000010002020000000
def v867 : W := 0x9c3c701c407fff181860340069a6
def v868 : W := 0x9c1c7fff800000dd5cf6ed800000
def v869 : W := 0x9c1c71fc4071ff181861bc0269b6
def v870 : W := 0x9c3c701c407fc7383860bc016da6
def v871 : W := 0xa03c71fc438fff2030419c030d34
def v872 : W := 0x9c3ff01f800000fcfdf2ad800000
def v873 : W := 0xbc00000043f00000000000000000
def v874 : W := 0xbc0071e043f03f382821a8036492
def v875 : W := 0xbc1c71e043f1ff18186124026196
def v876 : W := 0xbc007fe043f03f11003f6022401b
def v877 : W := 0xbc0071fc43f03f101061bc024936
def v878 : W := 0xbc0071e07ff03f120029206ed01b
def v879 : W := 0xbc1c71e043f1c7383861ac036596
def v880 : W := 0xbc3c000000000028280000000000
def v881 : W := 0xbc2071fc43fe3f302021b8034c32
def v882 : W := 0xbc3c001c43ffc02838409c012da4
def v883 : W := 0xbc3c701c43ffff28384014012da4
def v884 : W := 0xbc3c71fc03f000383861ac036492
def v885 : W := 0xbc3c71fc000fc0383860bc012da4
def v886 : W := 0xbc3c71fc00003f383861bc024936
def v887 : W := 0xbc3c71fc000000fc7cf2ac800000
def v888 : W := 0xbc3c71fc038e38383861bc030c30
def v889 : W := 0xbc3c71fc400fff383860bc000924
def v890 : W := 0xbc3c71fc43f03f383861ac024012
def v891 : W := 0xbc3c71fc7fffff383a69be776fff
def v892 : W := 0xbc3c71fc43fffffc7cf3bc836db6
def v893 : W := 0xbc3c7fff800000393876ed800000
def v894 : W := 0xbc3c71fc7fffff3a3a61bc5ffff6
def v895 : W := 0xbc3c71fc7fffff3a3869bc6ffdbf
def v896 : W := 0xbc3c7fffc3ffff38387bbea36dbf
def v897 : W := 0xbc3c7fffc3ffff393877fd836db6
def v898 : W := 0xbc3c01e043ffc0382821a8036492
def v899 : W := 0xbffc000043ffc02ee9000009b480
def v900 : W := 0xbc3ff1ffc3ffff38bde1bd836db6
def v901 : W := 0xbc3ff1ffc3ffff383ee1be936ff6
def v902 : W := 0xbc3ff1ff80000038bde0ad800000
def v903 : W := 0xbfc071e043f03f174025600ad012
def v904 : W := 0xbfdc71e0000000fdfdf6ed800000
def v905 : W := 0xbffc71fc43ffff3f7865fc0bfdb6
def v906 : W := 0xbffc71fc43ffff3df965fd036db6
def v907 : W := 0xbffc71fc0000003df964ed000000
def v908 : W := 0xbffc71fc43ffff3ef961bc0bfdb6
def v909 : W := 0xc0007e00000000c0001200000000
def v910 : W := 0xc00000007c0000c0000000440000
def v911 : W := 0xc01ffe03fc01c7c016da06f4034d
def v912 : W := 0xc0007e1ffc003fc0105a16e4092d
def v913 : W := 0xc0007e007c0fffc0021a12740b6d
def v914 : W := 0xc0007e007ff03fc2001b006ed01b
def v915 : W := 0xc003fe03fc003fc0069a02f40249
def v916 : W := 0xc0007fe07c003fd1003f6066401b
def v917 : W := 0xc01c7e007c01ffc014da04e4014d
def v918 : W := 0xc03f8000000000c0048000000000
def v919 : W := 0xc03c7e1c7c0fffc0105a1464092d
def v920 : W := 0xc023fe1ffc0e3fc0021a12740a29
def v921 : W := 0xc03f8e1ffc0ff8c0068812740a68
def v922 : W := 0xc03f801ffc0fc0c016c016d40b64
def v923 : W := 0xc03f80007fffc0c20680005db6c0
def v924 : W := 0xc03f80007c0fffc0068812740b6d
def v925 : W := 0xc03f8e03fc0fc0c0069a02f40249
def v926 : W := 0xc03ff01c7c0fffc016c014540b64
def v927 : W := 0xc03ff0007c0fc7c016d204d40345
def v928 : W := 0xc03ffe007c0fffc0069a00740249
def v929 : W := 0xc03ffe1f800000e8bdd28d800000
def v930 : W := 0xc03ffe1f800fc0c016d216900b64
def v931 : W := 0xc03ffe1f80003fc014da16a0092d
def v932 : W := 0xc03ffe1fbc0000c016da06f40249
def v933 : W := 0xc03ffe1ffc0fffe0b7da9ff50f6d
def v934 : W := 0xc03ffe1ffc003fc014da04e40009
def v935 : W := 0xc03ffe1fc00fffc014d214800924
def v936 : W := 0xc03ffe1ffc0fc0c016d204d40240
def v937 : W := 0xc03ffe1fffffffc016db16f76fff
def v938 : W := 0xc03ffe1ffc0fffe8bfda9ff40b6d
def v939 : W := 0xc03ffe1ffc0fffe8bfda16f52fed
def v940 : W := 0xc03ffe1ffc0fffe83eda9ef52fed
def v941 : W := 0xc03ffe1fffffffc216da16fdbfed
def v942 : W := 0xc03fffff800000d114f6ed800000
def v943 : W := 0xc03f80007c0fc0e8af80005526c0
def v944 : W := 0xbc3f800043ffc028af80001126c0
def v945 : W := 0xdfdf80007c71c0cecf80005cb2c0
def v946 : W := 0xc3ff80007c0fc0c6c780005c9240
def v947 : W := 0xc03ffffffc0fffd116fefff40b6d
def v948 : W := 0xc03ffffffc0fffd016fbbef64b7f
def v949 : W := 0xc3c07e007c003fc7401e406c9009
def v950 : W := 0xc3fffe1ffc0fffc5d7de57f40b6d
def v951 : W := 0xc3fffe1ffc0fffc397de57fc8b6d
def v952 : W := 0xc3fffe1f800000c5d5d645800000
def v953 : W := 0xc3fffe1ffc0fffc6d7da16fc9b6d
def v954 : W := 0xdc3ffe1ffc7fffcc5eda16f43bed
def v955 : W := 0xdc3ffe1f800000dc5cf224800000
def v956 : W := 0xdc3f80007c7fc0cc4e80005432c0
def v957 : W := 0xdc007e007c703fd4403a2064500b
def v958 : W := 0xdc3ffe1ffc7fffd81efa36f46bef
def v959 : W := 0xdfc07e007c7007d7403e606cd00b
def v960 : W := 0xe3ff80007f8fc0e2a780005d8640
def v961 : W := 0xe3c07fe07f803fc3001f406e8019
def v962 : W := 0xe03fffffff8fffe036db9ef70f7d
def v963 : W := 0xdfdffe03800000ddddf665800000
def v964 : W := 0xe3e3ffffff8e3fe3a31fdb7f8e39
def v965 : W := 0xe3fffe1fff8fffe2b7da16fd8f6d
def v966 : W := 0xe3ff8fffff8ff8e3a78ddb7f8e78
def v967 : W := 0xfc007fe07ff03fd0003b2066401b
def v968 : W := 0xfc3c7ffc7ffffff8387bbc676dbf
def v969 : W := 0xffc00fe07ff038c7400d406e9018
def v970 : W := 0xfc3ffffffc0ffff83efabef40b6d
def v971 : W := 0xfc3fffff800000f83cf2ac800000
def v972 : W := 0xfc3ffe1fffffffe83eda16f52fed
def v973 : W := 0xfc3ff1fc7ffffff83ee1bc576ff6
def v974 : W := 0xfc3fffffc3fffff83cf3bc836db6
def v975 : W := 0xffc00000000000c4400000000000
def v976 : W := 0xffc000007ff03fc64009006ed01b
def v977 : W := 0xffc000007ff000eee900004db480
def v978 : W := 0xffc001e07ff000d74025604ed012
def v979 : W := 0xffc000007fffc0c64200005db6c0
def v980 : W := 0xffc00e007ff000c7401e406c9009
def v981 : W := 0xffc07e007ff03fc6401a006c9009
def v982 : W := 0xffc070007ff007d64032204cd003
def v983 : W := 0xffc07fe003f000d74037600ad012
def v984 : W := 0xffc07fe000003fd5403f6022401b
def v985 : W := 0xffc07fe0000000fde936e9000000
def v986 : W := 0xffc07fe03c0000d7403e606c9009
def v987 : W := 0xffc07fe043f03fd5403760024012
def v988 : W := 0xffc07fe07c003fd5403e60640009
def v989 : W := 0xfc3f80007fffc0e82e80005526c0
def v990 : W := 0xffc07fe07fffffd7403f706ffdbf
def v991 : W := 0xffc07fe07ff03ff7e13fe96fd41b
def v992 : W := 0xffc07fe07ff03fffe93fe96ed01b
def v993 : W := 0xffc07fe07ff03fffe93f606ff49b
def v994 : W := 0xffc07fe07ff03fff683fe86ff49b
def v995 : W := 0xffc07ffffff03fd7403ffb6ed83b
def v996 : W := 0xffc07fe07fffffd7423f607ff6db
def v997 : W := 0xffc07fff800000d55076ed800000
def v998 : W := 0xffc07ffffff03fd7507fedeed01b
def v999 : W := 0xffc380007ff000c6c780005c9240
def v1000 : W := 0xffdc7fe07ff1ffdf4cbf606ef0db
def v1001 : W := 0xffdc00007ff1c0ce4c80004cb0c0
def v1002 : W := 0xffc3ffe3fff03fd7c33f637ed21b
def v1003 : W := 0xffc3ffe3800000d5c5b661800000
def v1004 : W := 0xffc3ffe3fff03fd7c5bf61eed01b
def v1005 : W := 0xffdc7fe0000000dd5cf664800000
def v1006 : W := 0xffe3ffe07ffe3ff7e33f607fd61b
def v1007 : W := 0xffe380007ffe00e6e300005d9600
def v1008 : W := 0xffe07ffc7ffe3ff7603ff86fdc3b
def v1009 : W := 0xffdc7fe07ff1ffdf587f646ef19f
def v1010 : W := 0xffe38ffffffe38e7e30ddb7f9e38
def v1011 : W := 0xfffc7ffc000000fd7876ec000000
def v1012 : W := 0xfffc7ffc7ff03fff787fec6ed01b
def v1013 : W := 0xfffc7ffc43fffffd7877fc036db6
def v1014 : W := 0xffff80003c0000eeef80005c9240
def v1015 : W := 0xffff800003f000eeed800009b480
def v1016 : W := 0xffff8000000fc0ecef80001126c0
def v1017 : W := 0xffff80007c0fc0ecef8000540240
def v1018 : W := 0xffff80007ff000eeed80004c9000
def v1019 : W := 0xffff80007fffffeeef81105ffff6
def v1020 : W := 0xffc07fe07ff000d74036604c9000
def v1021 : W := 0xffff8fe07ffff8efef8d407fb6d8
def v1022 : W := 0xffff81e07fffc0ffefa4e95db6c0
def v1023 : W := 0xffff801fffffc0eeffc016ddbfe4
def v1024 : W := 0xffff801f800000ecfdc08d800000
def v1025 : W := 0xffff80007fffffeeef89007ff6db
def v1026 : W := 0xffff801fffffc0eeef809b5dbee0
def v1027 : W := 0xffff81e07fffc0efef85c95fb6d0
def v1028 : W := 0xffff81e0000000fdeda4e9000000
def v1029 : W := 0xffff801fffffc0eeffc08dddb6c0
def v1030 : W := 0xffff81e07fffc0feefa1a85ff6d2
def v1031 : W := 0xffff8e03ffffc0eeef9a02fdb6c9
def v1032 : W := 0xffff81fc7ffff8eeef81985fbef0
def v1033 : W := 0xffff81e07fffc0ffefa5605ff6d2
def v1034 : W := 0xffff8e03800000eded9641800000
def v1035 : W := 0xffff8e03ffffc0efef9641ddb6c0
def v1036 : W := 0xffff8e03ffffc0efef8c437db6c8
def v1037 : W := 0xffff8e1ffffff8eeef88127dbee8
def v1038 : W := 0xfffff000000000fcfdf224800000
def v1039 : W := 0xfffff0007fffc7feffe0245df7c6
def v1040 : W := 0xfffff0007fffc7feefb2205df6c3
def v1041 : W := 0xfffff0007fffc7eeffd204ddb7c5
def v1042 : W := 0xfffff01c7fffffeeffc0145dbfe4
def v1043 : W := 0xfffff1fc43fffffcfde1bc036db6
def v1044 : W := 0xfffff1fc000000fcfde0ac000000
def v1045 : W := 0xfffff1fc7fffc0feffe0ac5db6c0
def v1046 : W := 0xffffffe07fffc0ffefb6605db6c0
def v1047 : W := 0xfffffe1fffffc0eeffd204ddb6c0
def v1048 : W := 0xfffffe1f800000ecfdd204800000
def v1049 : W := 0xfffffe007fffffeeef9a007db6c9
def v1050 : W := 0xfffffe1ffc0fffecffda16f40b6d
def v1051 : W := 0xffffffe0000000fdedb660000000
def v1052 : W := 0xffffffe07ff03fffedbf606ed01b
def v1053 : W := 0xfffffffc7ffffffffffffc7fffff
def v1054 : W := 0xffffffff800fc0fdfff6ed9126c0
def v1055 : W := 0xffffffff80003ffdfdfeffa0092d
def v1056 : W := 0xffffffff800038fdfdffffa20838
def v1057 : W := 0xffffffff80003ffdfdf7fd824936
def v1058 : W := 0xffffffff800e00fdfff6ff910e20
def v1059 : W := 0xffffffff80003ffdfdffeda2401b
def v1060 : W := 0xffffffff800fc0fdfdf6fd812da4
def v1061 : W := 0xffffffff83f000fffdf6ed89b480
def v1062 : W := 0xffffffff838e38fdfdf7fd830c30
def v1063 : W := 0xffffffff838000fffdf7ed8b8410
def v1064 : W := 0xffffffff800fc0fdfff6ff900b64
def v1065 : W := 0xffffffff83f000fdfdf7ed836492
def v1066 : W := 0xffffffffbc0000fdfffeeff40249
def v1067 : W := 0xffffffff83f000fffdf7ed8ad012
def v1068 : W := 0xffffffffbc0000fffdfeedec9009
def v1069 : W := 0xffffffffc00ffffdfdf6fd800924
def v1070 : W := 0xffffffffc3f03ffdfdf7ed824012
def v1071 : W := 0xfffffffffc0fc0fdfff6edd40240
def v1072 : W := 0xfffffffffc003ffdfdfeede40009
def v1073 : W := 0xfffffffffffe3fffffffffffde3b
def v1074 : W := 0xfffffffffff000fffdf6edcc9000
def v1075 : W := 0xffffffffff8fffffffffffff8f7d
def v1076 : W := 0xfffffffffffff8ffffffffffbef8
def v1077 : W := 0xfffffffffffffffefffbbeffffff
def v1078 : W := 0xfffffffffffffffbbfffffffefff
def v1079 : W := 0xfffffffffffffff7f7ffffffdf7f
def v1080 : W := 0xffffffffffffffefffdfdfffbffd
def v1081 : W := 0xfffffffffffffffdfffffff76fff
def v1082 : W := 0xffffffffffffffffefbffb7ffefb
def v1083 : W := 0xffffffffffffffff7efffeffffff
def v1084 : W := 0xfffffffffffffffffb7fff7fffbf
def v1085 : W := 0xffffffffffffffffffffedfff6db
def v1086 : W := 0xfffffffffffffffffffefffdbfed
def v1087 : W := 0xfffffffffffffffffff7fddffff6
def v1088 : W := 0xffffffffffffffffffedff7ffffe
def v1089 : W := 0xffffffffffffffffffff76ffffff
def v1090 : W := 0xfffffffffffffffffffffffedb7f
def v1091 : W := 0xfffffffffffffffffdfffdeffdbf
def v1092 : W := 0xffffffffbc0000fffff6eddc9240
def v1093 : W := 0xffff80007fffffeeef88127dbfed
def v1094 : W := 0xc03ffffffc0fffc116dfdff60b7d

def ins6 : List W := [v0, v1, v2, v3, v4, v5]
theorem nd6 : ins6.Nodup := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem rows6 : ∀ j : Fin 112, Nat.testBit (4007717024 * 2 ^ 32 + 3972055040) (∑ i : Fin 6, if (ins6.getD i.val 0)[j.val] then 2^(i : ℕ) else 0) = goal[j.val] := by decide +kernel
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
def tree_2 : BinaryTree (List W) := (.node [v2,v6,v7] .nil .nil)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_2 : everyKey (rowOK 1 tree_1) tree_2 = true := by decide +kernel
theorem closed_2 : Closed 2 tree_2 := closed_next 1 (by decide) tree_2 tree_1 closed_1 ok_tree_2
def tree_3 : BinaryTree (List W) := (.node [v0,v2,v8,v7] (.node [v9,v10,v2,v6] (.node [v9,v11,v2,v12] .nil .nil) .nil) (.node [v2,v3,v7,v13] (.node [v2,v8,v14,v15] .nil .nil) .nil))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_3 : everyKey (rowOK 2 tree_2) tree_3 = true := by decide +kernel
theorem closed_3 : Closed 3 tree_3 := closed_next 2 (by decide) tree_3 tree_2 closed_2 ok_tree_3
def tree_4ll : BinaryTree (List W) := (.node [v16,v9,v1,v2,v17] (.node [v18,v19,v1,v2,v4] (.node [v18,v0,v20,v3,v4] (.node [v18,v21,v0,v1,v4] (.node [v18,v22,v0,v1,v3] (.node [v18,v23,v0,v1,v2] .nil .nil) .nil) (.node [v18,v24,v0,v2,v4] (.node [v18,v25,v0,v2,v3] .nil .nil) .nil)) (.node [v18,v0,v26,v2,v27] (.node [v18,v0,v10,v2,v8] (.node [v18,v0,v11,v2,v28] .nil .nil) .nil) (.node [v18,v29,v1,v2,v3] .nil .nil))) (.node [v30,v29,v1,v2,v3] (.node [v31,v32,v1,v3,v4] (.node [v18,v2,v33,v3,v4] (.node [v18,v32,v1,v3,v4] .nil .nil) .nil) (.node [v34,v19,v1,v2,v4] .nil .nil)) (.node [v35,v24,v0,v2,v5] (.node [v36,v21,v0,v1,v4] (.node [v37,v2,v33,v3,v4] .nil .nil) .nil) (.node [v16,v9,v1,v38,v3] .nil .nil)))) (.node [v39,v0,v1,v2,v4] (.node [v40,v25,v0,v2,v5] (.node [v41,v42,v1,v2,v3] (.node [v43,v21,v0,v1,v5] (.node [v16,v2,v33,v3,v5] .nil .nil) .nil) (.node [v41,v44,v1,v2,v3] (.node [v41,v0,v1,v2,v3] .nil .nil) .nil)) (.node [v45,v2,v33,v4,v5] (.node [v45,v9,v1,v2,v46] (.node [v45,v9,v1,v38,v4] .nil .nil) .nil) (.node [v39,v47,v1,v2,v4] .nil .nil))) (.node [v23,v0,v1,v2,v5] (.node [v23,v9,v0,v1,v2] (.node [v23,v48,v0,v2,v5] (.node [v39,v49,v1,v2,v4] .nil .nil) .nil) (.node [v23,v0,v26,v2,v5] .nil .nil)) (.node [v50,v9,v1,v17,v4] (.node [v51,v38,v3,v46,v5] (.node [v51,v38,v17,v4,v5] .nil .nil) .nil) (.node [v50,v9,v1,v3,v46] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4ll : everyKey (rowOK 3 tree_3) tree_4ll = true := by decide +kernel
def tree_4lr : BinaryTree (List W) := (.node [v52,v10,v2,v8,v5] (.node [v21,v0,v1,v4,v53] (.node [v21,v54,v0,v4,v5] (.node [v55,v56,v1,v3,v4] (.node [v55,v0,v1,v3,v4] (.node [v55,v57,v1,v3,v4] .nil .nil) .nil) (.node [v22,v0,v1,v3,v5] (.node [v22,v9,v0,v1,v3] .nil .nil) .nil)) (.node [v21,v0,v58,v4,v5] (.node [v21,v59,v1,v4,v5] (.node [v21,v9,v0,v1,v4] .nil .nil) .nil) (.node [v21,v0,v1,v60,v5] .nil .nil))) (.node [v61,v62,v2,v3,v4] (.node [v63,v1,v64,v3,v4] (.node [v21,v65,v1,v4,v5] (.node [v21,v0,v1,v4,v5] .nil .nil) .nil) (.node [v66,v9,v1,v3,v4] .nil .nil)) (.node [v67,v68,v2,v3,v4] (.node [v67,v0,v2,v3,v4] (.node [v67,v69,v2,v3,v4] .nil .nil) .nil) (.node [v52,v25,v2,v3,v5] .nil .nil)))) (.node [v70,v1,v2,v71,v4] (.node [v25,v2,v3,v14,v5] (.node [v25,v0,v2,v8,v5] (.node [v25,v9,v0,v2,v3] (.node [v25,v72,v0,v2,v3] .nil .nil) .nil) (.node [v25,v0,v2,v3,v15] (.node [v25,v0,v2,v3,v5] .nil .nil) .nil)) (.node [v24,v0,v2,v28,v5] (.node [v24,v9,v0,v2,v4] (.node [v72,v0,v10,v2,v8] .nil .nil) .nil) (.node [v24,v0,v2,v4,v5] .nil .nil))) (.node [v9,v0,v10,v2,v8] (.node [v9,v0,v20,v3,v4] (.node [v73,v1,v2,v3,v7] (.node [v73,v1,v2,v3,v74] .nil .nil) .nil) (.node [v9,v0,v11,v2,v28] .nil .nil)) (.node [v9,v75,v1,v2,v3] (.node [v9,v76,v1,v2,v4] (.node [v9,v0,v26,v2,v27] .nil .nil) .nil) (.node [v9,v77,v78,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4lr : everyKey (rowOK 3 tree_3) tree_4lr = true := by decide +kernel
def tree_4l : BinaryTree (List W) := .node [v50,v33,v3,v4,v5] tree_4ll tree_4lr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4l : everyKey (rowOK 3 tree_3) tree_4l = true := by
  change (_ && everyKey _ tree_4ll && everyKey _ tree_4lr) = true
  rw [ok_tree_4ll, ok_tree_4lr]
  decide +kernel
def tree_4rl : BinaryTree (List W) := (.node [v9,v1,v2,v3,v79] (.node [v9,v1,v2,v6,v4] (.node [v9,v1,v38,v3,v46] (.node [v9,v11,v2,v80,v4] (.node [v9,v32,v1,v3,v4] (.node [v9,v19,v1,v2,v4] .nil .nil) .nil) (.node [v9,v1,v38,v17,v4] (.node [v9,v10,v2,v3,v13] .nil .nil) .nil)) (.node [v9,v1,v81,v3,v4] (.node [v9,v1,v82,v3,v4] (.node [v9,v1,v38,v3,v4] .nil .nil) .nil) (.node [v9,v1,v83,v3,v4] .nil .nil))) (.node [v9,v1,v2,v84,v4] (.node [v9,v1,v2,v85,v4] (.node [v9,v1,v2,v17,v4] (.node [v9,v1,v2,v17,v46] .nil .nil) .nil) (.node [v9,v1,v2,v86,v4] .nil .nil)) (.node [v9,v1,v2,v3,v87] (.node [v9,v1,v2,v3,v46] (.node [v9,v1,v2,v3,v12] .nil .nil) .nil) (.node [v9,v1,v2,v3,v88] .nil .nil)))) (.node [v0,v20,v3,v4,v5] (.node [v47,v1,v2,v89,v4] (.node [v90,v1,v2,v3,v4] (.node [v91,v2,v33,v3,v4] (.node [v9,v2,v33,v3,v4] .nil .nil) .nil) (.node [v57,v1,v92,v3,v4] (.node [v69,v93,v2,v3,v4] .nil .nil) .nil)) (.node [v59,v58,v94,v4,v5] (.node [v42,v1,v2,v3,v95] (.node [v42,v1,v2,v3,v96] .nil .nil) .nil) (.node [v59,v1,v94,v60,v5] .nil .nil))) (.node [v0,v11,v2,v97,v5] (.node [v0,v98,v1,v3,v4] (.node [v0,v99,v1,v2,v4] (.node [v0,v100,v1,v2,v3] .nil .nil) .nil) (.node [v0,v11,v2,v12,v5] .nil .nil)) (.node [v0,v10,v2,v6,v5] (.node [v0,v101,v2,v4,v5] (.node [v0,v11,v2,v28,v5] .nil .nil) .nil) (.node [v0,v10,v2,v8,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4rl : everyKey (rowOK 3 tree_3) tree_4rl = true := by decide +kernel
def tree_4rr : BinaryTree (List W) := (.node [v29,v1,v2,v3,v102] (.node [v0,v2,v103,v3,v4] (.node [v0,v1,v104,v3,v4] (.node [v0,v26,v2,v27,v5] (.node [v0,v105,v2,v27,v5] (.node [v0,v106,v2,v3,v5] .nil .nil) .nil) (.node [v0,v1,v94,v60,v53] (.node [v0,v58,v94,v4,v53] .nil .nil) .nil)) (.node [v0,v1,v2,v3,v107] (.node [v0,v1,v2,v108,v4] (.node [v0,v1,v2,v109,v5] .nil .nil) .nil) (.node [v0,v110,v2,v3,v4] .nil .nil))) (.node [v111,v1,v2,v3,v4] (.node [v0,v2,v3,v112,v113] (.node [v0,v2,v3,v7,v114] (.node [v0,v2,v3,v115,v116] .nil .nil) .nil) (.node [v117,v1,v2,v3,v4] .nil .nil)) (.node [v118,v19,v1,v2,v4] (.node [v119,v29,v1,v2,v3] (.node [v120,v1,v2,v3,v4] .nil .nil) .nil) (.node [v121,v32,v1,v3,v4] .nil .nil)))) (.node [v10,v2,v8,v14,v5] (.node [v19,v1,v2,v4,v5] (.node [v122,v1,v2,v3,v4] (.node [v29,v1,v2,v3,v123] (.node [v29,v1,v2,v3,v5] .nil .nil) .nil) (.node [v19,v1,v2,v124,v4] (.node [v125,v1,v2,v3,v4] .nil .nil) .nil)) (.node [v32,v1,v3,v4,v5] (.node [v32,v1,v126,v3,v4] (.node [v19,v1,v2,v4,v127] .nil .nil) .nil) (.node [v32,v1,v3,v4,v128] .nil .nil))) (.node [v2,v33,v3,v46,v5] (.node [v38,v33,v3,v4,v5] (.node [v1,v2,v3,v46,v102] (.node [v1,v2,v3,v46,v129] .nil .nil) .nil) (.node [v2,v33,v17,v4,v5] .nil .nil)) (.node [v2,v33,v3,v4,v130] (.node [v2,v33,v3,v4,v5] (.node [v2,v33,v3,v4,v131] .nil .nil) .nil) (.node [v2,v3,v14,v114,v15] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4rr : everyKey (rowOK 3 tree_3) tree_4rr = true := by decide +kernel
def tree_4r : BinaryTree (List W) := .node [v0,v10,v2,v8,v15] tree_4rl tree_4rr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4r : everyKey (rowOK 3 tree_3) tree_4r = true := by
  change (_ && everyKey _ tree_4rl && everyKey _ tree_4rr) = true
  rw [ok_tree_4rl, ok_tree_4rr]
  decide +kernel
def tree_4 : BinaryTree (List W) := .node [v9,v29,v1,v2,v3] tree_4l tree_4r
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_4 : everyKey (rowOK 3 tree_3) tree_4 = true := by
  change (_ && everyKey _ tree_4l && everyKey _ tree_4r) = true
  rw [ok_tree_4l, ok_tree_4r]
  decide +kernel
theorem closed_4 : Closed 4 tree_4 := closed_next 3 (by decide) tree_4 tree_3 closed_3 ok_tree_4
def tree_5lllll : BinaryTree (List W) := (.node [v132,v47,v1,v2,v3,v4] (.node [v133,v69,v1,v2,v3,v4] (.node [v134,v0,v1,v2,v89,v4] (.node [v135,v9,v1,v2,v3,v4] (.node [v136,v9,v1,v2,v3,v4] (.node [v137,v9,v1,v2,v3,v4] .nil .nil) .nil) (.node [v138,v0,v1,v2,v3,v96] .nil .nil)) (.node [v139,v0,v93,v2,v3,v4] (.node [v140,v0,v1,v92,v3,v4] .nil .nil) (.node [v133,v9,v1,v2,v3,v4] .nil .nil))) (.node [v141,v9,v1,v2,v3,v4] (.node [v142,v52,v1,v2,v3,v4] (.node [v133,v0,v143,v2,v3,v4] .nil .nil) (.node [v142,v0,v1,v2,v3,v4] .nil .nil)) (.node [v141,v0,v1,v144,v3,v4] (.node [v141,v57,v1,v2,v3,v4] .nil .nil) (.node [v132,v9,v1,v2,v3,v4] .nil .nil)))) (.node [v18,v145,v146,v0,v1,v3] (.node [v147,v59,v1,v2,v3,v4] (.node [v148,v42,v1,v2,v3,v4] (.node [v148,v9,v1,v2,v3,v4] (.node [v132,v0,v1,v2,v149,v4] .nil .nil) .nil) (.node [v148,v0,v1,v2,v3,v150] .nil .nil)) (.node [v18,v151,v152,v1,v2,v3] (.node [v147,v0,v1,v2,v3,v4] .nil .nil) (.node [v18,v153,v154,v0,v2,v3] .nil .nil))) (.node [v18,v43,v0,v1,v2,v3] (.node [v18,v35,v0,v1,v2,v3] (.node [v18,v155,v156,v0,v1,v2] .nil .nil) (.node [v18,v16,v0,v1,v2,v3] .nil .nil)) (.node [v18,v157,v158,v0,v2,v4] (.node [v18,v159,v160,v1,v2,v4] .nil .nil) (.node [v18,v40,v0,v1,v2,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lllll : everyKey (rowOK 4 tree_4) tree_5lllll = true := by decide +kernel
def tree_5llllr : BinaryTree (List W) := (.node [v18,v161,v1,v2,v3,v4] (.node [v18,v54,v0,v2,v3,v4] (.node [v18,v50,v0,v1,v3,v4] (.node [v18,v162,v163,v1,v3,v4] (.node [v18,v51,v2,v3,v4,v164] (.node [v18,v45,v0,v1,v2,v4] .nil .nil) .nil) (.node [v18,v165,v166,v0,v3,v4] .nil .nil)) (.node [v18,v48,v0,v2,v3,v4] (.node [v18,v63,v1,v167,v3,v4] .nil .nil) (.node [v18,v61,v168,v2,v3,v4] .nil .nil))) (.node [v18,v9,v1,v2,v3,v4] (.node [v18,v70,v1,v2,v169,v4] (.node [v18,v52,v1,v2,v3,v4] .nil .nil) (.node [v18,v73,v1,v2,v3,v170] .nil .nil)) (.node [v18,v171,v1,v2,v3,v4] (.node [v18,v172,v1,v2,v3,v4] .nil .nil) (.node [v18,v173,v1,v2,v3,v4] .nil .nil)))) (.node [v18,v0,v26,v2,v3,v4] (.node [v18,v59,v1,v2,v3,v4] (.node [v18,v47,v1,v2,v3,v4] (.node [v18,v57,v1,v2,v3,v4] (.node [v18,v69,v1,v2,v3,v4] .nil .nil) .nil) (.node [v18,v42,v1,v2,v3,v4] .nil .nil)) (.node [v18,v0,v11,v2,v174,v4] (.node [v18,v0,v77,v175,v3,v4] .nil .nil) (.node [v18,v0,v10,v2,v3,v114] .nil .nil))) (.node [v18,v0,v1,v38,v3,v4] (.node [v18,v0,v1,v94,v4,v176] (.node [v18,v0,v58,v2,v3,v4] .nil .nil) (.node [v18,v0,v1,v177,v3,v178] .nil .nil)) (.node [v18,v0,v1,v2,v8,v4] (.node [v18,v0,v1,v2,v27,v179] .nil .nil) (.node [v18,v0,v1,v2,v17,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llllr : everyKey (rowOK 4 tree_4) tree_5llllr = true := by decide +kernel
def tree_5llll : BinaryTree (List W) := .node [v18,v180,v181,v0,v1,v4] tree_5lllll tree_5llllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llll : everyKey (rowOK 4 tree_4) tree_5llll = true := by
  change (_ && everyKey _ tree_5lllll && everyKey _ tree_5llllr) = true
  rw [ok_tree_5lllll, ok_tree_5llllr]
  decide +kernel
def tree_5lllrl : BinaryTree (List W) := (.node [v182,v0,v1,v2,v3,v4] (.node [v18,v122,v1,v2,v3,v4] (.node [v18,v183,v1,v2,v3,v4] (.node [v18,v0,v1,v2,v3,v4] (.node [v18,v0,v1,v2,v3,v60] (.node [v18,v0,v1,v2,v3,v46] .nil .nil) .nil) (.node [v18,v184,v1,v2,v3,v4] .nil .nil)) (.node [v18,v68,v1,v2,v3,v4] (.node [v18,v185,v1,v2,v3,v4] .nil .nil) (.node [v18,v186,v1,v2,v3,v4] .nil .nil))) (.node [v18,v65,v1,v2,v3,v4] (.node [v18,v49,v1,v2,v3,v4] (.node [v18,v56,v1,v2,v3,v4] .nil .nil) (.node [v18,v44,v1,v2,v3,v4] .nil .nil)) (.node [v18,v1,v2,v3,v4,v14] (.node [v18,v187,v1,v2,v3,v4] .nil .nil) (.node [v188,v0,v1,v2,v3,v4] .nil .nil)))) (.node [v189,v0,v1,v2,v3,v4] (.node [v190,v0,v1,v2,v3,v4] (.node [v191,v0,v1,v2,v3,v4] (.node [v192,v0,v1,v2,v3,v4] (.node [v193,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v194,v0,v1,v2,v3,v4] .nil .nil)) (.node [v195,v0,v1,v2,v3,v4] (.node [v196,v0,v1,v2,v3,v4] .nil .nil) (.node [v197,v0,v1,v2,v3,v4] .nil .nil))) (.node [v198,v9,v1,v2,v3,v4] (.node [v199,v0,v1,v2,v3,v4] (.node [v200,v0,v1,v2,v3,v4] .nil .nil) (.node [v201,v9,v1,v2,v3,v4] .nil .nil)) (.node [v202,v203,v69,v2,v3,v4] (.node [v204,v9,v1,v2,v3,v4] .nil .nil) (.node [v202,v203,v0,v2,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lllrl : everyKey (rowOK 4 tree_4) tree_5lllrl = true := by decide +kernel
def tree_5lllrr : BinaryTree (List W) := (.node [v205,v0,v1,v2,v149,v4] (.node [v206,v0,v1,v2,v3,v4] (.node [v207,v57,v1,v2,v3,v4] (.node [v207,v208,v0,v1,v3,v4] (.node [v202,v0,v93,v2,v3,v4] (.node [v202,v67,v0,v2,v3,v4] .nil .nil) .nil) (.node [v207,v55,v0,v1,v3,v4] .nil .nil)) (.node [v207,v0,v1,v209,v3,v4] (.node [v207,v0,v1,v144,v3,v4] .nil .nil) (.node [v210,v0,v1,v2,v3,v4] .nil .nil))) (.node [v31,v0,v1,v2,v3,v4] (.node [v211,v0,v1,v2,v3,v4] (.node [v212,v0,v1,v2,v3,v4] .nil .nil) (.node [v31,v63,v1,v167,v3,v4] .nil .nil)) (.node [v205,v39,v0,v1,v2,v4] (.node [v205,v213,v0,v1,v2,v4] .nil .nil) (.node [v205,v47,v1,v2,v3,v4] .nil .nil)))) (.node [v214,v41,v0,v1,v2,v3] (.node [v215,v0,v1,v2,v3,v4] (.node [v216,v0,v1,v2,v3,v4] (.node [v205,v0,v1,v2,v217,v4] .nil .nil) (.node [v218,v0,v1,v2,v3,v4] .nil .nil)) (.node [v34,v0,v1,v2,v3,v4] (.node [v34,v70,v1,v2,v169,v4] .nil .nil) (.node [v214,v219,v0,v1,v2,v3] .nil .nil))) (.node [v220,v1,v2,v3,v4,v14] (.node [v214,v0,v1,v2,v3,v150] (.node [v214,v42,v1,v2,v3,v4] .nil .nil) (.node [v220,v0,v1,v2,v3,v4] .nil .nil)) (.node [v30,v0,v1,v2,v3,v4] (.node [v30,v73,v1,v2,v3,v170] .nil .nil) (.node [v37,v16,v0,v1,v2,v3] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lllrr : everyKey (rowOK 4 tree_4) tree_5lllrr = true := by decide +kernel
def tree_5lllr : BinaryTree (List W) := .node [v202,v203,v68,v2,v3,v4] tree_5lllrl tree_5lllrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lllr : everyKey (rowOK 4 tree_4) tree_5lllr = true := by
  change (_ && everyKey _ tree_5lllrl && everyKey _ tree_5lllrr) = true
  rw [ok_tree_5lllrl, ok_tree_5lllrr]
  decide +kernel
def tree_5lll : BinaryTree (List W) := .node [v18,v0,v1,v2,v3,v28] tree_5llll tree_5lllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lll : everyKey (rowOK 4 tree_4) tree_5lll = true := by
  change (_ && everyKey _ tree_5llll && everyKey _ tree_5lllr) = true
  rw [ok_tree_5llll, ok_tree_5lllr]
  decide +kernel
def tree_5llrll : BinaryTree (List W) := (.node [v36,v65,v1,v2,v3,v4] (.node [v37,v186,v1,v2,v3,v4] (.node [v37,v0,v1,v2,v17,v4] (.node [v37,v9,v1,v2,v3,v4] (.node [v37,v50,v0,v1,v3,v4] (.node [v37,v51,v2,v3,v4,v164] .nil .nil) .nil) (.node [v37,v0,v1,v38,v3,v4] .nil .nil)) (.node [v37,v0,v1,v2,v3,v4] (.node [v37,v0,v1,v2,v3,v46] .nil .nil) (.node [v37,v68,v1,v2,v3,v4] .nil .nil))) (.node [v36,v0,v58,v2,v3,v4] (.node [v36,v54,v0,v2,v3,v4] (.node [v36,v43,v0,v1,v2,v3] .nil .nil) (.node [v36,v59,v1,v2,v3,v4] .nil .nil)) (.node [v36,v0,v1,v2,v3,v60] (.node [v36,v0,v1,v94,v4,v176] .nil .nil) (.node [v36,v0,v1,v2,v3,v4] .nil .nil)))) (.node [v221,v0,v10,v2,v3,v5] (.node [v222,v0,v1,v2,v3,v4] (.node [v223,v0,v1,v2,v3,v4] (.node [v224,v0,v1,v2,v3,v4] (.node [v225,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v226,v0,v1,v2,v3,v4] .nil .nil)) (.node [v227,v0,v1,v2,v3,v4] (.node [v228,v0,v1,v2,v3,v4] .nil .nil) (.node [v229,v0,v1,v2,v27,v5] .nil .nil))) (.node [v151,v230,v1,v2,v3,v5] (.node [v151,v9,v152,v1,v2,v3] (.node [v231,v0,v232,v1,v2,v3] .nil .nil) (.node [v151,v119,v152,v1,v2,v3] .nil .nil)) (.node [v151,v152,v1,v2,v3,v123] (.node [v151,v152,v1,v2,v3,v5] .nil .nil) (.node [v151,v29,v1,v2,v3,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrll : everyKey (rowOK 4 tree_4) tree_5llrll = true := by decide +kernel
def tree_5llrlr : BinaryTree (List W) := (.node [v155,v23,v0,v1,v2,v5] (.node [v153,v0,v233,v2,v3,v5] (.node [v153,v154,v0,v2,v3,v5] (.node [v234,v9,v1,v2,v3,v4] (.node [v151,v1,v2,v3,v14,v5] (.node [v151,v1,v2,v3,v46,v5] .nil .nil) .nil) (.node [v153,v154,v9,v0,v2,v3] .nil .nil)) (.node [v153,v73,v9,v1,v2,v3] (.node [v153,v25,v0,v2,v3,v5] .nil .nil) (.node [v153,v0,v1,v2,v8,v5] .nil .nil))) (.node [v145,v22,v0,v1,v3,v5] (.node [v145,v146,v9,v0,v1,v3] (.node [v153,v0,v235,v2,v3,v5] .nil .nil) (.node [v145,v146,v0,v1,v3,v5] .nil .nil)) (.node [v155,v156,v9,v0,v1,v2] (.node [v145,v0,v1,v236,v3,v5] .nil .nil) (.node [v155,v156,v0,v1,v2,v5] .nil .nil)))) (.node [v219,v41,v0,v1,v2,v3] (.node [v237,v0,v1,v2,v3,v5] (.node [v155,v0,v1,v2,v238,v5] (.node [v155,v0,v1,v2,v239,v5] (.node [v155,v0,v26,v2,v3,v5] .nil .nil) .nil) (.node [v240,v0,v1,v2,v3,v5] .nil .nil)) (.node [v35,v0,v11,v2,v174,v5] (.node [v35,v9,v0,v1,v2,v3] .nil .nil) (.node [v35,v0,v1,v2,v3,v5] .nil .nil))) (.node [v16,v51,v2,v3,v5,v164] (.node [v219,v0,v241,v1,v2,v3] (.node [v219,v0,v232,v1,v2,v3] .nil .nil) (.node [v16,v45,v0,v1,v2,v5] .nil .nil)) (.node [v16,v9,v0,v1,v2,v3] (.node [v16,v50,v0,v1,v3,v5] .nil .nil) (.node [v16,v9,v1,v2,v3,v164] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrlr : everyKey (rowOK 4 tree_4) tree_5llrlr = true := by decide +kernel
def tree_5llrl : BinaryTree (List W) := .node [v151,v242,v1,v2,v3,v5] tree_5llrll tree_5llrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrl : everyKey (rowOK 4 tree_4) tree_5llrl = true := by
  change (_ && everyKey _ tree_5llrll && everyKey _ tree_5llrlr) = true
  rw [ok_tree_5llrll, ok_tree_5llrlr]
  decide +kernel
def tree_5llrrl : BinaryTree (List W) := (.node [v41,v0,v1,v2,v3] (.node [v43,v0,v1,v2,v3,v53] (.node [v43,v9,v0,v1,v2,v3] (.node [v16,v0,v1,v2,v3,v5] (.node [v16,v0,v1,v2,v3,v131] (.node [v16,v0,v1,v2,v17,v5] .nil .nil) .nil) (.node [v43,v54,v0,v2,v3,v5] .nil .nil)) (.node [v43,v0,v58,v2,v3,v5] (.node [v43,v59,v1,v2,v3,v5] .nil .nil) (.node [v43,v0,v1,v94,v5,v176] .nil .nil))) (.node [v243,v0,v1,v2,v3,v5] (.node [v43,v65,v1,v2,v3,v5] (.node [v43,v0,v1,v2,v3,v5] .nil .nil) (.node [v244,v0,v1,v2,v3,v5] .nil .nil)) (.node [v245,v0,v1,v2,v3,v5] (.node [v246,v0,v1,v2,v3,v5] .nil .nil) (.node [v247,v0,v1,v2,v3,v5] .nil .nil)))) (.node [v159,v248,v1,v2,v4,v5] (.node [v249,v0,v11,v2,v4,v5] (.node [v41,v0,v1,v2,v3,v5] (.node [v41,v0,v1,v2,v3,v4] (.node [v41,v0,v1,v2,v3,v250] .nil .nil) .nil) (.node [v41,v0,v1,v2,v3,v251] .nil .nil)) (.node [v159,v9,v160,v1,v2,v4] (.node [v252,v0,v253,v1,v2,v4] .nil .nil) (.node [v159,v118,v160,v1,v2,v4] .nil .nil))) (.node [v254,v9,v1,v2,v3,v4] (.node [v159,v160,v1,v2,v4,v127] (.node [v159,v160,v1,v2,v4,v5] .nil .nil) (.node [v159,v19,v1,v2,v4,v5] .nil .nil)) (.node [v157,v158,v0,v2,v4,v5] (.node [v157,v158,v9,v0,v2,v4] .nil .nil) (.node [v157,v24,v0,v2,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrrl : everyKey (rowOK 4 tree_4) tree_5llrrl = true := by decide +kernel
def tree_5llrrr : BinaryTree (List W) := (.node [v45,v50,v0,v1,v4,v5] (.node [v40,v0,v10,v2,v114,v5] (.node [v156,v0,v26,v2,v4,v5] (.node [v157,v0,v255,v2,v4,v5] (.node [v157,v0,v256,v2,v4,v5] (.node [v157,v0,v1,v2,v28,v5] .nil .nil) .nil) (.node [v156,v23,v0,v1,v2,v5] .nil .nil)) (.node [v257,v0,v1,v2,v4,v5] (.node [v156,v0,v1,v2,v258,v5] .nil .nil) (.node [v40,v9,v0,v1,v2,v4] .nil .nil))) (.node [v180,v181,v9,v0,v1,v4] (.node [v213,v39,v0,v1,v2,v4] (.node [v40,v0,v1,v2,v4,v5] .nil .nil) (.node [v213,v0,v253,v1,v2,v4] .nil .nil)) (.node [v180,v21,v0,v1,v4,v5] (.node [v180,v181,v0,v1,v4,v5] .nil .nil) (.node [v45,v51,v2,v4,v5,v164] .nil .nil)))) (.node [v259,v0,v1,v2,v4,v5] (.node [v45,v0,v1,v2,v46,v5] (.node [v45,v9,v1,v2,v4,v164] (.node [v45,v9,v0,v1,v2,v4] .nil .nil) (.node [v45,v0,v1,v38,v4,v5] .nil .nil)) (.node [v45,v0,v1,v2,v4,v5] (.node [v45,v0,v1,v2,v4,v131] .nil .nil) (.node [v260,v0,v1,v2,v4,v5] .nil .nil))) (.node [v39,v0,v1,v2,v261,v4] (.node [v262,v0,v1,v2,v4,v5] (.node [v263,v0,v1,v2,v4,v5] .nil .nil) (.node [v264,v0,v1,v2,v4,v5] .nil .nil)) (.node [v39,v0,v1,v2,v4] (.node [v39,v0,v1,v2,v3,v4] .nil .nil) (.node [v39,v0,v1,v2,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrrr : everyKey (rowOK 4 tree_4) tree_5llrrr = true := by decide +kernel
def tree_5llrr : BinaryTree (List W) := .node [v157,v70,v9,v1,v2,v4] tree_5llrrl tree_5llrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llrr : everyKey (rowOK 4 tree_4) tree_5llrr = true := by
  change (_ && everyKey _ tree_5llrrl && everyKey _ tree_5llrrr) = true
  rw [ok_tree_5llrrl, ok_tree_5llrrr]
  decide +kernel
def tree_5llr : BinaryTree (List W) := .node [v16,v0,v1,v38,v3,v5] tree_5llrl tree_5llrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5llr : everyKey (rowOK 4 tree_4) tree_5llr = true := by
  change (_ && everyKey _ tree_5llrl && everyKey _ tree_5llrr) = true
  rw [ok_tree_5llrl, ok_tree_5llrr]
  decide +kernel
def tree_5ll : BinaryTree (List W) := .node [v37,v45,v0,v1,v2,v4] tree_5lll tree_5llr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5ll : everyKey (rowOK 4 tree_4) tree_5ll = true := by
  change (_ && everyKey _ tree_5lll && everyKey _ tree_5llr) = true
  rw [ok_tree_5lll, ok_tree_5llr]
  decide +kernel
def tree_5lrlll : BinaryTree (List W) := (.node [v265,v9,v1,v2,v3,v4] (.node [v51,v50,v3,v4,v5,v164] (.node [v23,v0,v1,v2,v179,v5] (.node [v23,v0,v1,v2,v3,v5] (.node [v23,v0,v1,v2,v27,v5] (.node [v266,v0,v1,v3,v4,v5] .nil .nil) .nil) (.node [v23,v0,v1,v2,v4,v5] .nil .nil)) (.node [v267,v0,v1,v2,v3,v4] (.node [v23,v0,v1,v2,v5] .nil .nil) (.node [v268,v0,v2,v3,v4,v116] .nil .nil))) (.node [v51,v2,v17,v4,v5,v164] (.node [v51,v38,v3,v4,v5,v164] (.node [v51,v9,v2,v3,v4,v164] .nil .nil) (.node [v51,v2,v33,v3,v4,v5] .nil .nil)) (.node [v51,v2,v3,v4,v131,v164] (.node [v51,v2,v3,v46,v5,v164] .nil .nil) (.node [v51,v2,v3,v4,v5,v164] .nil .nil)))) (.node [v269,v9,v1,v2,v3,v4] (.node [v162,v270,v1,v3,v4,v5] (.node [v162,v9,v163,v1,v3,v4] (.node [v271,v0,v272,v1,v3,v4] (.node [v273,v2,v3,v4,v5,v164] .nil .nil) .nil) (.node [v162,v121,v163,v1,v3,v4] .nil .nil)) (.node [v162,v163,v1,v3,v4,v128] (.node [v162,v163,v1,v3,v4,v5] .nil .nil) (.node [v162,v32,v1,v3,v4,v5] .nil .nil))) (.node [v165,v0,v20,v3,v4,v5] (.node [v165,v166,v0,v3,v4,v5] (.node [v165,v166,v9,v0,v3,v4] .nil .nil) (.node [v165,v63,v9,v1,v3,v4] .nil .nil)) (.node [v146,v22,v0,v1,v3,v5] (.node [v165,v0,v274,v3,v4,v5] .nil .nil) (.node [v208,v55,v0,v1,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrlll : everyKey (rowOK 4 tree_4) tree_5lrlll = true := by decide +kernel
def tree_5lrllr : BinaryTree (List W) := (.node [v22,v0,v1,v3,v4,v5] (.node [v275,v0,v1,v3,v4,v5] (.node [v50,v0,v1,v3,v46,v5] (.node [v50,v9,v1,v3,v4,v164] (.node [v50,v9,v0,v1,v3,v4] (.node [v181,v21,v0,v1,v4,v5] .nil .nil) .nil) (.node [v50,v0,v1,v17,v4,v5] .nil .nil)) (.node [v50,v0,v1,v3,v4,v5] (.node [v50,v0,v1,v3,v4,v131] .nil .nil) (.node [v276,v0,v1,v3,v4,v5] .nil .nil))) (.node [v55,v0,v1,v3,v4,v5] (.node [v55,v0,v1,v2,v3,v4] (.node [v55,v0,v1,v277,v3,v4] .nil .nil) (.node [v55,v0,v1,v3,v4] .nil .nil)) (.node [v22,v0,v1,v177,v3,v5] (.node [v55,v0,v1,v3,v4,v278] .nil .nil) (.node [v22,v0,v1,v2,v3,v5] .nil .nil)))) (.node [v21,v0,v1,v4,v5,v176] (.node [v21,v0,v1,v94,v4,v5] (.node [v279,v0,v1,v2,v4,v5] (.node [v22,v0,v1,v3,v5] (.node [v22,v0,v1,v3,v178,v5] .nil .nil) .nil) (.node [v280,v0,v1,v2,v3,v5] .nil .nil)) (.node [v21,v0,v1,v3,v4,v5] (.node [v21,v0,v1,v2,v4,v5] .nil .nil) (.node [v21,v0,v1,v4,v5] .nil .nil))) (.node [v166,v0,v20,v3,v4,v5] (.node [v281,v9,v1,v2,v3,v4] (.node [v282,v0,v1,v2,v3,v4] .nil .nil) (.node [v283,v9,v1,v2,v3,v4] .nil .nil)) (.node [v284,v9,v1,v2,v3,v4] (.node [v166,v0,v285,v3,v4,v5] .nil .nil) (.node [v286,v0,v1,v287,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrllr : everyKey (rowOK 4 tree_4) tree_5lrllr = true := by decide +kernel
def tree_5lrll : BinaryTree (List W) := .node [v208,v0,v272,v1,v3,v4] tree_5lrlll tree_5lrllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrll : everyKey (rowOK 4 tree_4) tree_5lrll = true := by
  change (_ && everyKey _ tree_5lrlll && everyKey _ tree_5lrllr) = true
  rw [ok_tree_5lrlll, ok_tree_5lrllr]
  decide +kernel
def tree_5lrlrl : BinaryTree (List W) := (.node [v288,v9,v1,v2,v3,v4] (.node [v63,v1,v126,v167,v3,v4] (.node [v63,v9,v1,v167,v3,v4] (.node [v63,v9,v1,v2,v3,v4] (.node [v63,v9,v77,v1,v3,v4] (.node [v63,v9,v272,v1,v3,v4] .nil .nil) .nil) (.node [v63,v9,v1,v287,v3,v4] .nil .nil)) (.node [v63,v32,v1,v3,v4,v5] (.node [v63,v118,v1,v2,v3,v4] .nil .nil) (.node [v63,v1,v2,v126,v3,v4] .nil .nil))) (.node [v63,v1,v167,v3,v4,v5] (.node [v63,v1,v289,v3,v4,v5] (.node [v63,v1,v287,v3,v4,v5] .nil .nil) (.node [v63,v1,v290,v3,v4,v5] .nil .nil)) (.node [v291,v9,v1,v2,v3,v4] (.node [v292,v9,v1,v2,v3,v4] .nil .nil) (.node [v293,v9,v1,v2,v3,v4] .nil .nil)))) (.node [v294,v9,v1,v2,v3,v4] (.node [v158,v24,v0,v2,v4,v5] (.node [v295,v0,v1,v3,v4,v5] (.node [v66,v0,v1,v3,v4,v5] (.node [v296,v9,v1,v2,v3,v4] .nil .nil) .nil) (.node [v297,v9,v1,v2,v3,v4] .nil .nil)) (.node [v158,v0,v2,v298,v4,v5] (.node [v158,v0,v2,v3,v28,v5] .nil .nil) (.node [v158,v0,v2,v299,v4,v5] .nil .nil))) (.node [v300,v0,v2,v3,v4,v5] (.node [v154,v0,v2,v8,v4,v5] (.node [v154,v25,v0,v2,v3,v5] .nil .nil) (.node [v154,v0,v2,v3,v301,v5] .nil .nil)) (.node [v48,v0,v2,v27,v179,v5] (.node [v48,v9,v0,v2,v3,v4] .nil .nil) (.node [v48,v0,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrlrl : everyKey (rowOK 4 tree_4) tree_5lrlrl = true := by decide +kernel
def tree_5lrlrr : BinaryTree (List W) := (.node [v61,v1,v2,v3,v4,v102] (.node [v61,v9,v2,v3,v4,v116] (.node [v203,v0,v302,v2,v3,v4] (.node [v203,v42,v1,v2,v3,v4] (.node [v203,v69,v1,v2,v3,v4] (.node [v203,v67,v0,v2,v3,v4] .nil .nil) .nil) (.node [v203,v0,v303,v2,v3,v4] .nil .nil)) (.node [v61,v9,v303,v2,v3,v4] (.node [v61,v9,v168,v2,v3,v4] .nil .nil) (.node [v61,v9,v1,v2,v3,v4] .nil .nil))) (.node [v61,v168,v2,v3,v4,v5] (.node [v61,v91,v168,v2,v3,v4] (.node [v61,v9,v2,v3,v4,v164] .nil .nil) (.node [v61,v91,v1,v2,v3,v4] .nil .nil)) (.node [v61,v303,v2,v3,v4,v5] (.node [v61,v168,v2,v3,v4,v130] .nil .nil) (.node [v61,v304,v2,v3,v4,v5] .nil .nil)))) (.node [v54,v65,v2,v3,v4,v5] (.node [v54,v0,v94,v4,v5,v176] (.node [v54,v9,v0,v2,v3,v4] (.node [v61,v2,v33,v3,v4,v5] .nil .nil) (.node [v54,v59,v2,v3,v4,v5] .nil .nil)) (.node [v54,v0,v2,v3,v4,v53] (.node [v54,v0,v2,v3,v60,v5] .nil .nil) (.node [v54,v0,v2,v3,v4,v5] .nil .nil))) (.node [v305,v9,v1,v2,v3,v4] (.node [v306,v0,v2,v3,v4,v5] (.node [v307,v0,v2,v3,v4,v5] .nil .nil) (.node [v308,v0,v2,v3,v4,v5] .nil .nil)) (.node [v309,v9,v1,v2,v3,v4] (.node [v310,v0,v2,v3,v4,v5] .nil .nil) (.node [v67,v0,v311,v2,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrlrr : everyKey (rowOK 4 tree_4) tree_5lrlrr = true := by decide +kernel
def tree_5lrlr : BinaryTree (List W) := .node [v312,v0,v303,v2,v3,v4] tree_5lrlrl tree_5lrlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrlr : everyKey (rowOK 4 tree_4) tree_5lrlr = true := by
  change (_ && everyKey _ tree_5lrlrl && everyKey _ tree_5lrlrr) = true
  rw [ok_tree_5lrlrl, ok_tree_5lrlrr]
  decide +kernel
def tree_5lrl : BinaryTree (List W) := .node [v63,v9,v163,v1,v3,v4] tree_5lrll tree_5lrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrl : everyKey (rowOK 4 tree_4) tree_5lrl = true := by
  change (_ && everyKey _ tree_5lrll && everyKey _ tree_5lrlr) = true
  rw [ok_tree_5lrll, ok_tree_5lrlr]
  decide +kernel
def tree_5lrrll : BinaryTree (List W) := (.node [v25,v0,v2,v3,v114,v5] (.node [v52,v9,v1,v2,v3,v4] (.node [v313,v0,v1,v2,v3,v4] (.node [v67,v0,v2,v3,v4,v314] (.node [v67,v0,v2,v3,v4,v5] (.node [v67,v0,v2,v3,v4] .nil .nil) .nil) (.node [v313,v52,v1,v2,v3,v4] .nil .nil)) (.node [v315,v1,v2,v3,v4,v5] (.node [v316,v0,v1,v2,v3,v4] .nil .nil) (.node [v52,v72,v1,v2,v3,v4] .nil .nil))) (.node [v317,v1,v2,v3,v4,v5] (.node [v52,v1,v2,v3,v4,v5] (.node [v52,v10,v2,v3,v114,v5] .nil .nil) (.node [v52,v1,v2,v3,v4,v15] .nil .nil)) (.node [v25,v0,v1,v2,v3,v5] (.node [v25,v0,v10,v2,v3,v5] .nil .nil) (.node [v25,v0,v2,v3,v4,v5] .nil .nil)))) (.node [v318,v1,v2,v3,v4,v5] (.node [v72,v1,v2,v3,v4,v14] (.node [v72,v0,v10,v2,v3,v114] (.node [v319,v0,v1,v2,v3,v4] (.node [v25,v0,v2,v3,v5] .nil .nil) .nil) (.node [v72,v0,v1,v2,v3,v4] .nil .nil)) (.node [v320,v9,v1,v2,v3,v4] (.node [v321,v9,v1,v2,v3,v4] .nil .nil) (.node [v322,v1,v2,v3,v4,v5] .nil .nil))) (.node [v24,v0,v2,v174,v4,v5] (.node [v24,v0,v1,v2,v4,v5] (.node [v24,v0,v11,v2,v4,v5] .nil .nil) (.node [v24,v0,v2,v3,v4,v5] .nil .nil)) (.node [v323,v0,v1,v2,v3,v4] (.node [v24,v0,v2,v4,v5] .nil .nil) (.node [v324,v9,v1,v2,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrll : everyKey (rowOK 4 tree_4) tree_5lrrll = true := by decide +kernel
def tree_5lrrlr : BinaryTree (List W) := (.node [v325,v9,v1,v2,v3,v4] (.node [v70,v19,v1,v2,v4,v5] (.node [v70,v9,v1,v2,v3,v4] (.node [v70,v9,v253,v1,v2,v4] (.node [v70,v9,v160,v1,v2,v4] (.node [v326,v0,v1,v2,v327,v4] .nil .nil) .nil) (.node [v70,v9,v11,v1,v2,v4] .nil .nil)) (.node [v70,v9,v1,v2,v169,v4] (.node [v70,v9,v1,v2,v327,v4] .nil .nil) (.node [v70,v121,v1,v2,v3,v4] .nil .nil))) (.node [v70,v1,v2,v328,v4,v5] (.node [v70,v1,v2,v124,v169,v4] (.node [v70,v1,v2,v3,v124,v4] .nil .nil) (.node [v70,v1,v2,v327,v4,v5] .nil .nil)) (.node [v70,v1,v2,v169,v4,v5] (.node [v70,v1,v2,v329,v4,v5] .nil .nil) (.node [v330,v9,v1,v2,v3,v4] .nil .nil)))) (.node [v331,v0,v1,v2,v3,v112] (.node [v332,v9,v1,v2,v3,v4] (.node [v333,v9,v1,v2,v3,v4] (.node [v334,v9,v1,v2,v3,v4] .nil .nil) (.node [v335,v9,v1,v2,v3,v4] .nil .nil)) (.node [v336,v1,v2,v3,v4,v5] (.node [v337,v1,v2,v3,v4,v5] .nil .nil) (.node [v338,v9,v1,v2,v3,v4] .nil .nil))) (.node [v73,v9,v1,v2,v3,v4] (.node [v73,v9,v232,v1,v2,v3] (.node [v73,v9,v152,v1,v2,v3] .nil .nil) (.node [v73,v9,v10,v1,v2,v3] .nil .nil)) (.node [v73,v9,v1,v2,v3,v170] (.node [v73,v9,v1,v2,v3,v112] .nil .nil) (.node [v73,v29,v1,v2,v3,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrlr : everyKey (rowOK 4 tree_4) tree_5lrrlr = true := by decide +kernel
def tree_5lrrl : BinaryTree (List W) := .node [v339,v9,v1,v2,v3,v4] tree_5lrrll tree_5lrrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrl : everyKey (rowOK 4 tree_4) tree_5lrrl = true := by
  change (_ && everyKey _ tree_5lrrll && everyKey _ tree_5lrrlr) = true
  rw [ok_tree_5lrrll, ok_tree_5lrrlr]
  decide +kernel
def tree_5lrrrl : BinaryTree (List W) := (.node [v9,v42,v1,v2,v3,v4] (.node [v340,v9,v1,v2,v3,v4] (.node [v341,v9,v1,v2,v3,v4] (.node [v73,v1,v2,v3,v14,v5] (.node [v73,v1,v2,v3,v112,v5] (.node [v73,v1,v2,v3,v102,v170] .nil .nil) .nil) (.node [v73,v1,v2,v3,v170,v5] .nil .nil)) (.node [v342,v9,v1,v2,v3,v4] (.node [v343,v9,v1,v2,v3,v4] .nil .nil) (.node [v344,v9,v1,v2,v3,v4] .nil .nil))) (.node [v345,v0,v1,v2,v3,v4] (.node [v346,v9,v1,v2,v3,v4] (.node [v347,v9,v1,v2,v3,v4] .nil .nil) (.node [v345,v59,v1,v2,v3,v4] .nil .nil)) (.node [v9,v57,v1,v2,v3,v4] (.node [v9,v69,v1,v2,v3,v4] .nil .nil) (.node [v9,v47,v1,v2,v3,v4] .nil .nil)))) (.node [v9,v0,v58,v2,v3,v4] (.node [v9,v0,v348,v2,v3,v4] (.node [v9,v0,v349,v2,v3,v4] (.node [v9,v0,v77,v175,v3,v4] (.node [v9,v59,v1,v2,v3,v4] .nil .nil) .nil) (.node [v9,v0,v11,v2,v174,v4] .nil .nil)) (.node [v9,v0,v10,v2,v3,v114] (.node [v9,v0,v350,v2,v3,v4] .nil .nil) (.node [v9,v0,v26,v2,v3,v4] .nil .nil))) (.node [v9,v0,v1,v177,v3,v178] (.node [v9,v0,v1,v351,v2,v3] (.node [v9,v0,v1,v352,v2,v4] .nil .nil) (.node [v9,v0,v1,v94,v4,v176] .nil .nil)) (.node [v9,v0,v1,v2,v353,v3] (.node [v9,v0,v1,v38,v3,v4] .nil .nil) (.node [v9,v0,v1,v2,v27,v179] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrrl : everyKey (rowOK 4 tree_4) tree_5lrrrl = true := by decide +kernel
def tree_5lrrrr : BinaryTree (List W) := (.node [v9,v354,v1,v2,v3,v4] (.node [v9,v0,v1,v2,v3,v355] (.node [v9,v0,v1,v2,v3,v60] (.node [v9,v0,v1,v2,v3,v28] (.node [v9,v0,v1,v2,v3,v356] (.node [v9,v0,v1,v2,v17,v4] .nil .nil) .nil) (.node [v9,v0,v1,v2,v3,v46] .nil .nil)) (.node [v9,v0,v1,v2,v3,v357] (.node [v9,v0,v1,v2,v3,v4] .nil .nil) (.node [v9,v0,v1,v2,v3,v115] .nil .nil))) (.node [v9,v0,v2,v3,v4,v113] (.node [v9,v0,v358,v2,v3,v4] (.node [v9,v0,v1,v2,v359,v4] .nil .nil) (.node [v9,v0,v2,v360,v3,v4] .nil .nil)) (.node [v9,v68,v1,v2,v3,v4] (.node [v9,v361,v1,v2,v3,v4] .nil .nil) (.node [v9,v362,v1,v2,v3,v4] .nil .nil)))) (.node [v9,v363,v1,v2,v3,v4] (.node [v9,v364,v1,v2,v3,v4] (.node [v9,v230,v1,v2,v3,v4] (.node [v9,v365,v1,v2,v3,v4] .nil .nil) (.node [v9,v366,v1,v2,v3,v4] .nil .nil)) (.node [v9,v367,v1,v2,v3,v4] (.node [v9,v368,v1,v2,v3,v4] .nil .nil) (.node [v9,v248,v1,v2,v3,v4] .nil .nil))) (.node [v9,v369,v1,v2,v3,v4] (.node [v9,v370,v1,v2,v3,v4] (.node [v9,v371,v1,v2,v3,v4] .nil .nil) (.node [v9,v372,v1,v2,v3,v4] .nil .nil)) (.node [v9,v373,v1,v2,v3,v4] (.node [v9,v270,v1,v2,v3,v4] .nil .nil) (.node [v9,v374,v1,v2,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrrr : everyKey (rowOK 4 tree_4) tree_5lrrrr = true := by decide +kernel
def tree_5lrrr : BinaryTree (List W) := .node [v9,v0,v1,v2,v8,v4] tree_5lrrrl tree_5lrrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrrr : everyKey (rowOK 4 tree_4) tree_5lrrr = true := by
  change (_ && everyKey _ tree_5lrrrl && everyKey _ tree_5lrrrr) = true
  rw [ok_tree_5lrrrl, ok_tree_5lrrrr]
  decide +kernel
def tree_5lrr : BinaryTree (List W) := .node [v73,v1,v2,v3,v4,v102] tree_5lrrl tree_5lrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lrr : everyKey (rowOK 4 tree_4) tree_5lrr = true := by
  change (_ && everyKey _ tree_5lrrl && everyKey _ tree_5lrrr) = true
  rw [ok_tree_5lrrl, ok_tree_5lrrr]
  decide +kernel
def tree_5lr : BinaryTree (List W) := .node [v67,v0,v1,v2,v3,v4] tree_5lrl tree_5lrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5lr : everyKey (rowOK 4 tree_4) tree_5lr = true := by
  change (_ && everyKey _ tree_5lrl && everyKey _ tree_5lrr) = true
  rw [ok_tree_5lrl, ok_tree_5lrr]
  decide +kernel
def tree_5l : BinaryTree (List W) := .node [v39,v0,v1,v2,v4,v375] tree_5ll tree_5lr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5l : everyKey (rowOK 4 tree_4) tree_5l = true := by
  change (_ && everyKey _ tree_5ll && everyKey _ tree_5lr) = true
  rw [ok_tree_5ll, ok_tree_5lr]
  decide +kernel
def tree_5rllll : BinaryTree (List W) := (.node [v9,v376,v1,v2,v3,v4] (.node [v9,v56,v1,v2,v3,v4] (.node [v9,v160,v1,v2,v3,v4] (.node [v9,v377,v1,v2,v3,v4] (.node [v9,v378,v1,v2,v3,v4] (.node [v9,v379,v1,v2,v3,v4] .nil .nil) .nil) (.node [v9,v380,v1,v2,v3,v4] .nil .nil)) (.node [v9,v152,v1,v2,v3,v4] (.node [v9,v381,v1,v2,v3,v4] .nil .nil) (.node [v9,v122,v1,v2,v3,v4] .nil .nil))) (.node [v9,v65,v1,v2,v3,v4] (.node [v9,v44,v1,v2,v3,v4] (.node [v9,v49,v1,v2,v3,v4] .nil .nil) (.node [v9,v382,v1,v2,v3,v4] .nil .nil)) (.node [v9,v383,v1,v2,v3,v4] (.node [v9,v384,v1,v2,v3,v4] .nil .nil) (.node [v9,v385,v1,v2,v3,v4] .nil .nil)))) (.node [v9,v1,v386,v2,v3,v4] (.node [v9,v1,v387,v2,v3,v4] (.node [v9,v388,v1,v2,v3,v4] (.node [v9,v389,v1,v2,v3,v4] (.node [v9,v62,v1,v2,v3,v4] .nil .nil) .nil) (.node [v9,v242,v1,v2,v3,v4] .nil .nil)) (.node [v9,v1,v390,v2,v3,v4] (.node [v9,v1,v391,v2,v3,v4] .nil .nil) (.node [v9,v1,v93,v2,v3,v4] .nil .nil))) (.node [v9,v1,v38,v2,v3,v4] (.node [v9,v1,v392,v2,v3,v4] (.node [v9,v1,v393,v2,v3,v4] .nil .nil) (.node [v9,v1,v92,v2,v3,v4] .nil .nil)) (.node [v9,v1,v38,v3,v4,v5] (.node [v9,v1,v38,v3,v4] .nil .nil) (.node [v9,v1,v38,v3,v4,v164] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rllll : everyKey (rowOK 4 tree_4) tree_5rllll = true := by decide +kernel
def tree_5rlllr : BinaryTree (List W) := (.node [v9,v1,v2,v3,v46,v4] (.node [v9,v1,v2,v17,v4,v164] (.node [v9,v1,v2,v89,v3,v4] (.node [v9,v1,v2,v78,v3,v4] (.node [v9,v1,v2,v289,v3,v4] (.node [v9,v1,v2,v64,v3,v4] .nil .nil) .nil) (.node [v9,v1,v2,v394,v3,v4] .nil .nil)) (.node [v9,v1,v2,v17,v4] (.node [v9,v1,v2,v17,v3,v4] .nil .nil) (.node [v9,v1,v2,v17,v4,v5] .nil .nil))) (.node [v9,v1,v2,v3,v80,v4] (.node [v9,v1,v2,v3,v71,v4] (.node [v9,v1,v2,v3,v395,v4] .nil .nil) (.node [v9,v1,v2,v3,v328,v4] .nil .nil)) (.node [v9,v1,v2,v3,v96,v4] (.node [v9,v1,v2,v3,v396,v4] .nil .nil) (.node [v9,v1,v2,v3,v46] .nil .nil)))) (.node [v9,v1,v2,v3,v4,v397] (.node [v9,v1,v2,v3,v4,v14] (.node [v9,v1,v2,v3,v4,v398] (.node [v9,v1,v2,v3,v46,v164] (.node [v9,v1,v2,v3,v46,v5] .nil .nil) .nil) (.node [v9,v1,v2,v3,v4,v74] .nil .nil)) (.node [v9,v1,v2,v3,v4,v399] (.node [v9,v1,v2,v3,v4,v13] .nil .nil) (.node [v9,v1,v2,v3,v4,v400] .nil .nil))) (.node [v9,v1,v2,v3,v4,v128] (.node [v9,v1,v2,v3,v4,v401] (.node [v9,v1,v2,v3,v4,v402] .nil .nil) (.node [v9,v1,v2,v3,v4,v403] .nil .nil)) (.node [v9,v1,v2,v3,v4,v123] (.node [v9,v1,v2,v3,v4,v127] .nil .nil) (.node [v9,v1,v2,v3,v4,v164] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlllr : everyKey (rowOK 4 tree_4) tree_5rlllr = true := by decide +kernel
def tree_5rlll : BinaryTree (List W) := .node [v9,v1,v2,v404,v3,v4] tree_5rllll tree_5rlllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlll : everyKey (rowOK 4 tree_4) tree_5rlll = true := by
  change (_ && everyKey _ tree_5rllll && everyKey _ tree_5rlllr) = true
  rw [ok_tree_5rllll, ok_tree_5rlllr]
  decide +kernel
def tree_5rllrl : BinaryTree (List W) := (.node [v405,v1,v2,v3,v4,v5] (.node [v406,v0,v1,v2,v3,v4] (.node [v407,v0,v1,v2,v3,v4] (.node [v408,v0,v1,v2,v3,v4] (.node [v409,v0,v1,v2,v3,v4] (.node [v410,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v411,v0,v1,v2,v3,v4] .nil .nil)) (.node [v412,v65,v1,v2,v3,v4] (.node [v412,v0,v1,v2,v3,v4] .nil .nil) (.node [v413,v0,v1,v2,v3,v4] .nil .nil))) (.node [v91,v1,v2,v3,v4,v164] (.node [v414,v0,v1,v2,v3,v4] (.node [v415,v0,v1,v2,v3,v4] .nil .nil) (.node [v91,v0,v1,v2,v3,v4] .nil .nil)) (.node [v416,v1,v2,v3,v4,v5] (.node [v417,v0,v1,v2,v3,v4] .nil .nil) (.node [v418,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v57,v1,v277,v3,v4,v278] (.node [v419,v1,v2,v3,v4,v5] (.node [v420,v1,v2,v3,v4,v5] (.node [v69,v1,v2,v3,v4,v314] (.node [v69,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v421,v1,v2,v3,v4,v5] .nil .nil)) (.node [v422,v1,v2,v3,v4,v5] (.node [v423,v1,v2,v3,v4,v5] .nil .nil) (.node [v57,v1,v277,v2,v3,v4] .nil .nil))) (.node [v424,v1,v2,v3,v4,v5] (.node [v425,v1,v2,v3,v4,v5] (.node [v57,v1,v2,v3,v4,v5] .nil .nil) (.node [v426,v1,v2,v3,v4,v5] .nil .nil)) (.node [v427,v1,v2,v3,v4,v5] (.node [v428,v1,v2,v3,v4,v5] .nil .nil) (.node [v429,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rllrl : everyKey (rowOK 4 tree_4) tree_5rllrl = true := by decide +kernel
def tree_5rllrr : BinaryTree (List W) := (.node [v59,v1,v2,v3,v4,v53] (.node [v42,v1,v2,v3,v4,v314] (.node [v430,v1,v2,v3,v4,v5] (.node [v431,v1,v2,v3,v4,v5] (.node [v47,v1,v2,v3,v4,v5] (.node [v47,v1,v2,v261,v4,v375] .nil .nil) .nil) (.node [v432,v1,v2,v3,v4,v5] .nil .nil)) (.node [v42,v1,v2,v3,v250,v251] (.node [v42,v1,v2,v3,v250,v4] .nil .nil) (.node [v42,v1,v2,v3,v4,v5] .nil .nil))) (.node [v433,v1,v2,v3,v4,v5] (.node [v434,v1,v2,v3,v4,v5] (.node [v435,v1,v2,v3,v4,v5] .nil .nil) (.node [v436,v1,v2,v3,v4,v5] .nil .nil)) (.node [v59,v1,v94,v4,v5,v176] (.node [v59,v58,v2,v3,v4,v5] .nil .nil) (.node [v59,v1,v2,v3,v60,v5] .nil .nil)))) (.node [v437,v1,v2,v3,v4,v5] (.node [v438,v1,v2,v3,v4,v5] (.node [v439,v1,v2,v3,v4,v5] (.node [v59,v1,v2,v3,v4,v5] .nil .nil) (.node [v440,v1,v2,v3,v4,v5] .nil .nil)) (.node [v441,v1,v2,v3,v4,v5] (.node [v442,v1,v2,v3,v4,v5] .nil .nil) (.node [v443,v1,v2,v3,v4,v5] .nil .nil))) (.node [v444,v1,v2,v3,v4,v5] (.node [v445,v1,v2,v3,v4,v5] (.node [v446,v1,v2,v3,v4,v5] .nil .nil) (.node [v447,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v448,v1,v2,v3,v4] (.node [v449,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v450,v1,v2,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rllrr : everyKey (rowOK 4 tree_4) tree_5rllrr = true := by decide +kernel
def tree_5rllr : BinaryTree (List W) := .node [v47,v1,v2,v261,v3,v4] tree_5rllrl tree_5rllrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rllr : everyKey (rowOK 4 tree_4) tree_5rllr = true := by
  change (_ && everyKey _ tree_5rllrl && everyKey _ tree_5rllrr) = true
  rw [ok_tree_5rllrl, ok_tree_5rllrr]
  decide +kernel
def tree_5rll : BinaryTree (List W) := .node [v9,v1,v2,v3,v4,v451] tree_5rlll tree_5rllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rll : everyKey (rowOK 4 tree_4) tree_5rll = true := by
  change (_ && everyKey _ tree_5rlll && everyKey _ tree_5rllr) = true
  rw [ok_tree_5rlll, ok_tree_5rllr]
  decide +kernel
def tree_5rlrll : BinaryTree (List W) := (.node [v0,v452,v1,v2,v3,v4] (.node [v0,v20,v77,v3,v4,v5] (.node [v0,v453,v1,v2,v3,v4] (.node [v0,v454,v1,v2,v3,v4] (.node [v0,v455,v1,v2,v3,v4] (.node [v0,v119,v1,v2,v3,v4] .nil .nil) .nil) (.node [v0,v456,v1,v2,v3,v4] .nil .nil)) (.node [v0,v457,v1,v2,v3,v4] (.node [v0,v118,v1,v2,v3,v4] .nil .nil) (.node [v0,v458,v1,v2,v3,v4] .nil .nil))) (.node [v0,v20,v3,v4,v5] (.node [v0,v20,v2,v3,v4,v5] (.node [v0,v20,v1,v3,v4,v5] .nil .nil) (.node [v0,v20,v175,v3,v4,v5] .nil .nil)) (.node [v0,v459,v1,v2,v4,v5] (.node [v0,v76,v1,v2,v4,v5] .nil .nil) (.node [v0,v460,v1,v2,v3,v4] .nil .nil)))) (.node [v0,v461,v1,v2,v3,v4] (.node [v0,v462,v1,v2,v3,v4] (.node [v0,v121,v1,v2,v3,v4] (.node [v0,v463,v1,v2,v3,v4] (.node [v0,v464,v1,v2,v3,v4] .nil .nil) .nil) (.node [v0,v465,v1,v2,v3,v4] .nil .nil)) (.node [v0,v466,v1,v2,v3,v5] (.node [v0,v75,v1,v2,v3,v5] .nil .nil) (.node [v0,v467,v1,v2,v3,v4] .nil .nil))) (.node [v0,v77,v175,v3,v4,v5] (.node [v0,v77,v78,v3,v4,v5] (.node [v0,v468,v1,v2,v3,v4] .nil .nil) (.node [v0,v77,v469,v3,v4,v5] .nil .nil)) (.node [v0,v470,v1,v2,v3,v4] (.node [v0,v471,v1,v2,v3,v4] .nil .nil) (.node [v0,v29,v1,v2,v3,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrll : everyKey (rowOK 4 tree_4) tree_5rlrll = true := by decide +kernel
def tree_5rlrlr : BinaryTree (List W) := (.node [v0,v348,v2,v3,v4,v5] (.node [v0,v11,v2,v28,v174,v5] (.node [v0,v32,v1,v3,v4,v5] (.node [v0,v349,v2,v3,v4,v5] (.node [v0,v472,v1,v2,v3,v4] (.node [v0,v62,v1,v2,v3,v4] .nil .nil) .nil) (.node [v0,v19,v1,v2,v4,v5] .nil .nil)) (.node [v0,v11,v1,v2,v28,v5] (.node [v0,v11,v10,v2,v27,v5] .nil .nil) (.node [v0,v11,v2,v3,v28,v5] .nil .nil))) (.node [v0,v11,v2,v473,v4,v5] (.node [v0,v11,v2,v28,v5] (.node [v0,v11,v2,v28,v4,v5] .nil .nil) (.node [v0,v11,v2,v474,v4,v5] .nil .nil)) (.node [v0,v11,v2,v475,v4,v5] (.node [v0,v11,v2,v80,v4,v5] .nil .nil) (.node [v0,v11,v2,v174,v4,v5] .nil .nil)))) (.node [v0,v10,v2,v3,v476,v5] (.node [v0,v10,v2,v8,v4,v5] (.node [v0,v10,v1,v2,v8,v5] (.node [v0,v350,v2,v3,v4,v5] .nil .nil) (.node [v0,v10,v2,v8,v3,v5] .nil .nil)) (.node [v0,v10,v2,v8,v5] (.node [v0,v10,v2,v8,v114,v5] .nil .nil) (.node [v0,v10,v2,v3,v474,v5] .nil .nil))) (.node [v0,v477,v1,v2,v3,v4] (.node [v0,v10,v2,v3,v114,v5] (.node [v0,v10,v2,v3,v13,v5] .nil .nil) (.node [v0,v10,v2,v3,v114,v15] .nil .nil)) (.node [v0,v26,v1,v2,v27,v5] (.node [v0,v105,v2,v3,v4,v5] .nil .nil) (.node [v0,v26,v2,v27,v3,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrlr : everyKey (rowOK 4 tree_4) tree_5rlrlr = true := by decide +kernel
def tree_5rlrl : BinaryTree (List W) := .node [v0,v122,v1,v2,v3,v4] tree_5rlrll tree_5rlrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrl : everyKey (rowOK 4 tree_4) tree_5rlrl = true := by
  change (_ && everyKey _ tree_5rlrll && everyKey _ tree_5rlrlr) = true
  rw [ok_tree_5rlrll, ok_tree_5rlrlr]
  decide +kernel
def tree_5rlrrl : BinaryTree (List W) := (.node [v0,v478,v2,v3,v4,v5] (.node [v0,v143,v2,v3,v4,v314] (.node [v0,v479,v2,v3,v4,v5] (.node [v0,v26,v2,v3,v4,v5] (.node [v0,v26,v2,v27,v5] (.node [v0,v26,v2,v27,v179,v5] .nil .nil) .nil) (.node [v0,v480,v2,v3,v4,v5] .nil .nil)) (.node [v0,v311,v2,v3,v4,v116] (.node [v0,v481,v2,v3,v4,v5] .nil .nil) (.node [v0,v311,v2,v3,v4,v314] .nil .nil))) (.node [v0,v58,v2,v3,v4,v53] (.node [v0,v58,v94,v4,v5,v176] (.node [v0,v482,v2,v3,v4,v314] .nil .nil) (.node [v0,v58,v2,v3,v60,v5] .nil .nil)) (.node [v0,v483,v2,v3,v4,v5] (.node [v0,v58,v2,v3,v4,v5] .nil .nil) (.node [v0,v484,v2,v3,v4,v5] .nil .nil)))) (.node [v0,v1,v352,v2,v4,v5] (.node [v0,v485,v2,v3,v4,v5] (.node [v0,v486,v2,v3,v4,v5] (.node [v0,v487,v2,v3,v4,v5] (.node [v0,v488,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v489,v2,v3,v4,v5] .nil .nil)) (.node [v0,v490,v2,v3,v4,v5] (.node [v0,v491,v2,v3,v4,v5] .nil .nil) (.node [v0,v1,v492,v2,v4,v5] .nil .nil))) (.node [v0,v1,v94,v4,v53,v176] (.node [v0,v1,v493,v2,v3,v5] (.node [v0,v1,v351,v2,v3,v5] .nil .nil) (.node [v0,v1,v94,v60,v5,v176] .nil .nil)) (.node [v0,v1,v177,v3,v494,v5] (.node [v0,v1,v94,v4,v5,v176] .nil .nil) (.node [v0,v1,v177,v3,v178,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrrl : everyKey (rowOK 4 tree_4) tree_5rlrrl = true := by decide +kernel
def tree_5rlrrr : BinaryTree (List W) := (.node [v0,v1,v83,v3,v4,v5] (.node [v0,v1,v82,v3,v4,v5] (.node [v0,v1,v38,v3,v46,v5] (.node [v0,v1,v92,v3,v4,v278] (.node [v0,v1,v277,v3,v4,v278] (.node [v0,v1,v277,v3,v4,v495] .nil .nil) .nil) (.node [v0,v1,v38,v17,v4,v5] .nil .nil)) (.node [v0,v1,v38,v3,v4,v5] (.node [v0,v1,v38,v3,v4,v131] .nil .nil) (.node [v0,v1,v496,v3,v4,v5] .nil .nil))) (.node [v0,v1,v497,v3,v4,v5] (.node [v0,v1,v498,v3,v4,v5] (.node [v0,v1,v81,v3,v4,v5] .nil .nil) (.node [v0,v1,v499,v3,v4,v5] .nil .nil)) (.node [v0,v1,v500,v3,v4,v5] (.node [v0,v1,v501,v3,v4,v5] .nil .nil) (.node [v0,v1,v502,v3,v4,v5] .nil .nil)))) (.node [v0,v1,v2,v126,v3,v4] (.node [v0,v1,v2,v503,v3,v4] (.node [v0,v1,v2,v353,v3,v5] (.node [v0,v1,v2,v504,v3,v4] .nil .nil) (.node [v0,v1,v2,v505,v3,v4] .nil .nil)) (.node [v0,v1,v2,v506,v3,v4] (.node [v0,v1,v2,v507,v3,v4] .nil .nil) (.node [v0,v1,v2,v508,v3,v4] .nil .nil))) (.node [v0,v1,v2,v64,v3,v4] (.node [v0,v1,v2,v509,v3,v4] (.node [v0,v1,v2,v510,v3,v4] .nil .nil) (.node [v0,v1,v2,v511,v3,v4] .nil .nil)) (.node [v0,v1,v2,v27,v476,v5] (.node [v0,v1,v2,v27,v473,v5] .nil .nil) (.node [v0,v1,v2,v27,v512,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrrr : everyKey (rowOK 4 tree_4) tree_5rlrrr = true := by decide +kernel
def tree_5rlrr : BinaryTree (List W) := .node [v0,v1,v277,v287,v3,v4] tree_5rlrrl tree_5rlrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlrr : everyKey (rowOK 4 tree_4) tree_5rlrr = true := by
  change (_ && everyKey _ tree_5rlrrl && everyKey _ tree_5rlrrr) = true
  rw [ok_tree_5rlrrl, ok_tree_5rlrrr]
  decide +kernel
def tree_5rlr : BinaryTree (List W) := .node [v0,v26,v2,v27,v4,v5] tree_5rlrl tree_5rlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rlr : everyKey (rowOK 4 tree_4) tree_5rlr = true := by
  change (_ && everyKey _ tree_5rlrl && everyKey _ tree_5rlrr) = true
  rw [ok_tree_5rlrl, ok_tree_5rlrr]
  decide +kernel
def tree_5rl : BinaryTree (List W) := .node [v0,v513,v1,v2,v3,v4] tree_5rll tree_5rlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rl : everyKey (rowOK 4 tree_4) tree_5rl = true := by
  change (_ && everyKey _ tree_5rll && everyKey _ tree_5rlr) = true
  rw [ok_tree_5rll, ok_tree_5rlr]
  decide +kernel
def tree_5rrlll : BinaryTree (List W) := (.node [v0,v1,v2,v514,v4,v5] (.node [v0,v1,v2,v89,v4,v375] (.node [v0,v1,v2,v515,v4,v5] (.node [v0,v1,v2,v516,v4,v5] (.node [v0,v1,v2,v8,v4,v5] (.node [v0,v1,v2,v6,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v517,v4,v5] .nil .nil)) (.node [v0,v1,v2,v261,v4,v518] (.node [v0,v1,v2,v261,v327,v4] .nil .nil) (.node [v0,v1,v2,v261,v4,v375] .nil .nil))) (.node [v0,v1,v2,v519,v4,v5] (.node [v0,v1,v2,v17,v4,v131] (.node [v0,v1,v2,v17,v46,v5] .nil .nil) (.node [v0,v1,v2,v17,v4,v5] .nil .nil)) (.node [v0,v1,v2,v86,v4,v5] (.node [v0,v1,v2,v85,v4,v5] .nil .nil) (.node [v0,v1,v2,v520,v4,v5] .nil .nil)))) (.node [v0,v1,v2,v3,v521,v4] (.node [v0,v1,v2,v522,v4,v5] (.node [v0,v1,v2,v523,v4,v5] (.node [v0,v1,v2,v524,v4,v5] (.node [v0,v1,v2,v525,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v526,v4,v5] .nil .nil)) (.node [v0,v1,v2,v3,v527,v4] (.node [v0,v1,v2,v84,v4,v5] .nil .nil) (.node [v0,v1,v2,v3,v356,v5] .nil .nil))) (.node [v0,v1,v2,v3,v528,v4] (.node [v0,v1,v2,v3,v529,v4] (.node [v0,v1,v2,v3,v530,v4] .nil .nil) (.node [v0,v1,v2,v3,v124,v4] .nil .nil)) (.node [v0,v1,v2,v3,v531,v4] (.node [v0,v1,v2,v3,v532,v4] .nil .nil) (.node [v0,v1,v2,v3,v71,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrlll : everyKey (rowOK 4 tree_4) tree_5rrlll = true := by decide +kernel
def tree_5rrllr : BinaryTree (List W) := (.node [v0,v1,v2,v3,v533,v5] (.node [v0,v1,v2,v3,v95,v251] (.node [v0,v1,v2,v3,v534,v5] (.node [v0,v1,v2,v3,v535,v5] (.node [v0,v1,v2,v3,v28,v5] (.node [v0,v1,v2,v3,v97,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v536,v5] .nil .nil)) (.node [v0,v1,v2,v3,v250,v251] (.node [v0,v1,v2,v3,v250,v112] .nil .nil) (.node [v0,v1,v2,v3,v96,v251] .nil .nil))) (.node [v0,v1,v2,v3,v87,v5] (.node [v0,v1,v2,v3,v46,v5] (.node [v0,v1,v2,v3,v46,v131] .nil .nil) (.node [v0,v1,v2,v3,v537,v5] .nil .nil)) (.node [v0,v1,v2,v3,v60,v53] (.node [v0,v1,v2,v3,v88,v5] .nil .nil) (.node [v0,v1,v2,v3,v60,v5] .nil .nil)))) (.node [v0,v1,v2,v3,v79,v5] (.node [v0,v1,v2,v3,v538,v5] (.node [v0,v1,v2,v3,v539,v5] (.node [v0,v1,v2,v3,v540,v5] (.node [v0,v1,v2,v3,v541,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v542,v5] .nil .nil)) (.node [v0,v1,v2,v3,v543,v5] (.node [v0,v1,v2,v3,v544,v5] .nil .nil) (.node [v0,v1,v2,v3,v545,v5] .nil .nil))) (.node [v0,v1,v2,v3,v4,v546] (.node [v0,v1,v2,v3,v4,v129] (.node [v0,v1,v2,v3,v547,v5] .nil .nil) (.node [v0,v1,v2,v3,v4,v102] .nil .nil)) (.node [v0,v1,v2,v3,v4,v548] (.node [v0,v1,v2,v3,v4,v549] .nil .nil) (.node [v0,v1,v2,v3,v4,v74] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrllr : everyKey (rowOK 4 tree_4) tree_5rrllr = true := by decide +kernel
def tree_5rrll : BinaryTree (List W) := .node [v0,v1,v2,v3,v12,v5] tree_5rrlll tree_5rrllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrll : everyKey (rowOK 4 tree_4) tree_5rrll = true := by
  change (_ && everyKey _ tree_5rrlll && everyKey _ tree_5rrllr) = true
  rw [ok_tree_5rrlll, ok_tree_5rrllr]
  decide +kernel
def tree_5rrlrl : BinaryTree (List W) := (.node [v0,v1,v2,v3,v4,v550] (.node [v0,v1,v2,v3,v4,v551] (.node [v0,v1,v2,v3,v4,v53] (.node [v0,v1,v2,v3,v4,v552] (.node [v0,v1,v2,v3,v4,v553] (.node [v0,v1,v2,v3,v4,v131] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v554] .nil .nil)) (.node [v0,v1,v2,v3,v4,v555] (.node [v0,v1,v2,v3,v4,v556] .nil .nil) (.node [v0,v1,v2,v3,v4,v557] .nil .nil))) (.node [v0,v1,v2,v3,v4,v558] (.node [v0,v1,v2,v3,v4,v559] (.node [v0,v1,v2,v3,v4,v560] .nil .nil) (.node [v0,v1,v2,v3,v4,v561] .nil .nil)) (.node [v0,v1,v2,v3,v4,v562] (.node [v0,v1,v2,v3,v4,v563] .nil .nil) (.node [v0,v1,v2,v3,v4,v564] .nil .nil)))) (.node [v0,v1,v2,v3,v4,v565] (.node [v0,v1,v2,v3,v4,v566] (.node [v0,v1,v2,v3,v4,v567] (.node [v0,v1,v2,v3,v4,v568] (.node [v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v569] .nil .nil)) (.node [v0,v1,v2,v3,v4,v570] (.node [v0,v1,v2,v3,v4,v571] .nil .nil) (.node [v0,v1,v2,v3,v4,v572] .nil .nil))) (.node [v0,v1,v2,v3,v4,v573] (.node [v0,v1,v2,v3,v4,v574] (.node [v0,v1,v2,v3,v4,v575] .nil .nil) (.node [v0,v1,v2,v3,v4,v576] .nil .nil)) (.node [v0,v1,v2,v3,v4,v577] (.node [v0,v1,v2,v3,v4,v578] .nil .nil) (.node [v0,v1,v2,v3,v4,v579] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrlrl : everyKey (rowOK 4 tree_4) tree_5rrlrl = true := by decide +kernel
def tree_5rrlrr : BinaryTree (List W) := (.node [v0,v1,v2,v3,v4,v580] (.node [v0,v1,v2,v3,v4,v581] (.node [v0,v1,v2,v3,v4,v582] (.node [v0,v1,v2,v3,v4,v583] (.node [v0,v1,v2,v3,v4,v584] (.node [v0,v1,v2,v3,v4,v585] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v586] .nil .nil)) (.node [v0,v1,v2,v3,v4,v587] (.node [v0,v1,v2,v3,v4,v128] .nil .nil) (.node [v0,v1,v2,v3,v4,v588] .nil .nil))) (.node [v0,v1,v2,v3,v4,v589] (.node [v0,v1,v2,v3,v4,v590] (.node [v0,v1,v2,v3,v4,v127] .nil .nil) (.node [v0,v1,v2,v3,v4,v123] .nil .nil)) (.node [v0,v1,v2,v3,v4,v130] (.node [v0,v1,v2,v3,v4,v591] .nil .nil) (.node [v0,v1,v2,v3,v4,v592] .nil .nil)))) (.node [v0,v1,v2,v3,v4,v593] (.node [v0,v1,v2,v3,v4,v594] (.node [v0,v1,v2,v3,v4,v595] (.node [v0,v1,v2,v3,v4,v596] .nil .nil) (.node [v0,v1,v2,v3,v4,v597] .nil .nil)) (.node [v0,v1,v2,v3,v4,v15] (.node [v0,v1,v2,v3,v4,v598] .nil .nil) (.node [v0,v1,v2,v3,v4,v599] .nil .nil))) (.node [v0,v1,v2,v3,v600,v5] (.node [v0,v1,v2,v3,v601,v5] (.node [v0,v1,v2,v3,v4,v602] .nil .nil) (.node [v0,v1,v2,v3,v603,v5] .nil .nil)) (.node [v0,v1,v2,v3,v604,v5] (.node [v0,v1,v2,v3,v605,v5] .nil .nil) (.node [v0,v1,v2,v3,v606,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrlrr : everyKey (rowOK 4 tree_4) tree_5rrlrr = true := by decide +kernel
def tree_5rrlr : BinaryTree (List W) := .node [v0,v1,v2,v3,v4,v607] tree_5rrlrl tree_5rrlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrlr : everyKey (rowOK 4 tree_4) tree_5rrlr = true := by
  change (_ && everyKey _ tree_5rrlrl && everyKey _ tree_5rrlrr) = true
  rw [ok_tree_5rrlrl, ok_tree_5rrlrr]
  decide +kernel
def tree_5rrl : BinaryTree (List W) := .node [v0,v1,v2,v3,v4,v7] tree_5rrll tree_5rrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrl : everyKey (rowOK 4 tree_4) tree_5rrl = true := by
  change (_ && everyKey _ tree_5rrll && everyKey _ tree_5rrlr) = true
  rw [ok_tree_5rrll, ok_tree_5rrlr]
  decide +kernel
def tree_5rrrll : BinaryTree (List W) := (.node [v0,v1,v2,v359,v4,v5] (.node [v0,v1,v2,v608,v4,v5] (.node [v0,v1,v2,v3,v355,v5] (.node [v0,v1,v2,v3,v115,v5] (.node [v0,v1,v2,v3,v357,v5] (.node [v0,v1,v2,v3,v609,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v610,v5] .nil .nil)) (.node [v0,v1,v2,v3,v611,v5] (.node [v0,v1,v2,v3,v612,v5] .nil .nil) (.node [v0,v1,v2,v3,v613,v5] .nil .nil))) (.node [v0,v1,v2,v614,v4,v5] (.node [v0,v1,v2,v615,v4,v5] (.node [v0,v1,v2,v616,v4,v5] .nil .nil) (.node [v0,v1,v2,v617,v4,v5] .nil .nil)) (.node [v0,v1,v2,v618,v4,v5] (.node [v0,v1,v2,v619,v4,v5] .nil .nil) (.node [v0,v1,v2,v620,v4,v5] .nil .nil)))) (.node [v0,v621,v2,v3,v4,v5] (.node [v0,v1,v622,v3,v4,v5] (.node [v0,v1,v623,v3,v4,v5] (.node [v0,v1,v2,v4,v624,v5] (.node [v0,v1,v2,v625,v4,v5] .nil .nil) .nil) (.node [v0,v1,v626,v3,v4,v5] .nil .nil)) (.node [v0,v1,v3,v4,v627,v5] (.node [v0,v1,v628,v3,v4,v5] .nil .nil) (.node [v0,v629,v2,v3,v4,v5] .nil .nil))) (.node [v0,v358,v2,v3,v4,v5] (.node [v0,v630,v2,v3,v4,v5] (.node [v0,v631,v2,v3,v4,v5] .nil .nil) (.node [v0,v632,v2,v3,v4,v5] .nil .nil)) (.node [v0,v2,v360,v3,v4,v5] (.node [v0,v2,v33,v3,v4,v5] .nil .nil) (.node [v0,v2,v3,v4,v113,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrll : everyKey (rowOK 4 tree_4) tree_5rrrll = true := by decide +kernel
def tree_5rrrlr : BinaryTree (List W) := (.node [v121,v160,v1,v2,v3,v4] (.node [v633,v1,v2,v3,v4,v5] (.node [v634,v1,v2,v3,v4,v5] (.node [v635,v1,v2,v3,v4,v5] (.node [v636,v1,v2,v3,v4,v5] (.node [v637,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v638,v1,v2,v3,v4,v5] .nil .nil)) (.node [v639,v1,v2,v3,v4,v5] (.node [v640,v1,v2,v3,v4,v5] .nil .nil) (.node [v641,v1,v2,v3,v4,v5] .nil .nil))) (.node [v642,v1,v2,v3,v4,v5] (.node [v643,v1,v2,v3,v4,v5] (.node [v644,v1,v2,v3,v4,v5] .nil .nil) (.node [v645,v1,v2,v3,v4,v5] .nil .nil)) (.node [v118,v163,v1,v2,v3,v4] (.node [v68,v1,v2,v3,v4,v5] .nil .nil) (.node [v646,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v160,v1,v2,v3,v124,v4] (.node [v163,v1,v2,v64,v3,v4] (.node [v163,v32,v1,v3,v4,v5] (.node [v647,v1,v2,v3,v4,v5] .nil .nil) (.node [v163,v1,v2,v126,v3,v4] .nil .nil)) (.node [v163,v1,v648,v3,v4,v5] (.node [v163,v1,v649,v3,v4,v5] .nil .nil) (.node [v160,v19,v1,v2,v4,v5] .nil .nil))) (.node [v152,v29,v1,v2,v3,v5] (.node [v160,v1,v2,v650,v4,v5] (.node [v160,v1,v2,v3,v71,v4] .nil .nil) (.node [v160,v1,v2,v651,v4,v5] .nil .nil)) (.node [v152,v1,v2,v3,v4,v74] (.node [v152,v1,v2,v3,v4,v102] .nil .nil) (.node [v152,v1,v2,v3,v652,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrlr : everyKey (rowOK 4 tree_4) tree_5rrrlr = true := by decide +kernel
def tree_5rrrl : BinaryTree (List W) := .node [v653,v1,v2,v3,v4,v5] tree_5rrrll tree_5rrrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrl : everyKey (rowOK 4 tree_4) tree_5rrrl = true := by
  change (_ && everyKey _ tree_5rrrll && everyKey _ tree_5rrrlr) = true
  rw [ok_tree_5rrrll, ok_tree_5rrrlr]
  decide +kernel
def tree_5rrrrl : BinaryTree (List W) := (.node [v654,v1,v2,v3,v4,v5] (.node [v186,v1,v2,v3,v4,v123] (.node [v186,v1,v2,v17,v4,v5] (.node [v186,v122,v1,v2,v3,v4] (.node [v29,v1,v2,v3,v5] (.node [v29,v1,v2,v3,v170,v5] .nil .nil) .nil) (.node [v186,v1,v38,v3,v4,v5] .nil .nil)) (.node [v186,v1,v2,v3,v4,v128] (.node [v186,v1,v2,v3,v46,v5] .nil .nil) (.node [v186,v1,v2,v3,v4,v127] .nil .nil))) (.node [v122,v1,v2,v3,v4] (.node [v655,v1,v2,v3,v4,v5] (.node [v656,v1,v2,v3,v4,v5] .nil .nil) (.node [v657,v1,v2,v3,v4,v5] .nil .nil)) (.node [v122,v1,v2,v3,v4,v403] (.node [v122,v1,v2,v3,v4,v5] .nil .nil) (.node [v658,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v49,v1,v2,v3,v4,v127] (.node [v659,v1,v2,v3,v4,v5] (.node [v56,v1,v2,v3,v4,v5] (.node [v56,v1,v277,v3,v4,v278] (.node [v660,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v56,v1,v2,v3,v4,v128] .nil .nil)) (.node [v49,v1,v2,v261,v4,v375] (.node [v661,v1,v2,v3,v4,v5] .nil .nil) (.node [v49,v1,v2,v3,v4,v5] .nil .nil))) (.node [v168,v2,v33,v3,v4,v5] (.node [v44,v1,v2,v3,v4,v5] (.node [v44,v1,v2,v3,v250,v251] .nil .nil) (.node [v44,v1,v2,v3,v4,v123] .nil .nil)) (.node [v65,v1,v94,v4,v5,v176] (.node [v65,v58,v2,v3,v4,v5] .nil .nil) (.node [v65,v1,v2,v3,v60,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrrl : everyKey (rowOK 4 tree_4) tree_5rrrrl = true := by decide +kernel
def tree_5rrrrr : BinaryTree (List W) := (.node [v10,v2,v3,v14,v114,v5] (.node [v662,v1,v2,v3,v4,v5] (.node [v663,v1,v2,v3,v4,v5] (.node [v664,v1,v2,v3,v4,v5] (.node [v65,v1,v2,v3,v4,v580] (.node [v65,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v665,v1,v2,v3,v4,v5] .nil .nil)) (.node [v666,v1,v2,v3,v4,v5] (.node [v667,v1,v2,v3,v4,v5] .nil .nil) (.node [v668,v1,v2,v3,v4,v5] .nil .nil))) (.node [v19,v1,v2,v4,v5] (.node [v19,v1,v2,v3,v4,v5] (.node [v62,v1,v2,v3,v4,v164] .nil .nil) (.node [v19,v1,v2,v169,v4,v5] .nil .nil)) (.node [v32,v1,v167,v3,v4,v5] (.node [v32,v1,v2,v3,v4,v5] .nil .nil) (.node [v32,v1,v3,v4,v5] .nil .nil)))) (.node [v1,v2,v3,v4,v129,v14] (.node [v1,v2,v669,v3,v4,v5] (.node [v1,v2,v33,v3,v4,v5] (.node [v670,v2,v3,v4,v5,v164] .nil .nil) (.node [v1,v2,v671,v3,v4,v5] .nil .nil)) (.node [v1,v2,v3,v46,v14,v5] (.node [v1,v2,v3,v672,v4,v5] .nil .nil) (.node [v1,v2,v3,v46,v170,v5] .nil .nil))) (.node [v1,v2,v3,v4,v14,v15] (.node [v1,v2,v3,v4,v673,v5] (.node [v1,v2,v3,v4,v102,v164] .nil .nil) (.node [v1,v2,v3,v4,v14,v5] .nil .nil)) (.node [v2,v33,v3,v4,v5] (.node [v1,v2,v3,v4,v674,v5] .nil .nil) (.node [v2,v33,v3,v4,v5,v164] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrrr : everyKey (rowOK 4 tree_4) tree_5rrrrr = true := by decide +kernel
def tree_5rrrr : BinaryTree (List W) := .node [v65,v1,v2,v3,v4,v53] tree_5rrrrl tree_5rrrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrrr : everyKey (rowOK 4 tree_4) tree_5rrrr = true := by
  change (_ && everyKey _ tree_5rrrrl && everyKey _ tree_5rrrrr) = true
  rw [ok_tree_5rrrrl, ok_tree_5rrrrr]
  decide +kernel
def tree_5rrr : BinaryTree (List W) := .node [v29,v1,v2,v3,v4,v5] tree_5rrrl tree_5rrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rrr : everyKey (rowOK 4 tree_4) tree_5rrr = true := by
  change (_ && everyKey _ tree_5rrrl && everyKey _ tree_5rrrr) = true
  rw [ok_tree_5rrrl, ok_tree_5rrrr]
  decide +kernel
def tree_5rr : BinaryTree (List W) := .node [v0,v1,v2,v3,v675,v5] tree_5rrl tree_5rrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5rr : everyKey (rowOK 4 tree_4) tree_5rr = true := by
  change (_ && everyKey _ tree_5rrl && everyKey _ tree_5rrr) = true
  rw [ok_tree_5rrl, ok_tree_5rrr]
  decide +kernel
def tree_5r : BinaryTree (List W) := .node [v0,v1,v2,v27,v179,v5] tree_5rl tree_5rr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5r : everyKey (rowOK 4 tree_4) tree_5r = true := by
  change (_ && everyKey _ tree_5rl && everyKey _ tree_5rr) = true
  rw [ok_tree_5rl, ok_tree_5rr]
  decide +kernel
def tree_5 : BinaryTree (List W) := .node [v9,v163,v1,v2,v3,v4] tree_5l tree_5r
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_5 : everyKey (rowOK 4 tree_4) tree_5 = true := by
  change (_ && everyKey _ tree_5l && everyKey _ tree_5r) = true
  rw [ok_tree_5l, ok_tree_5r]
  decide +kernel
theorem closed_5 : Closed 5 tree_5 := closed_next 4 (by decide) tree_5 tree_4 closed_4 ok_tree_5
def tree_6lllll : BinaryTree (List W) := (.node [v676,v0,v1,v2,v3,v4,v5] (.node [v135,v0,v1,v2,v3,v4,v5] (.node [v677,v0,v1,v2,v3,v4,v5] (.node [v678,v0,v1,v2,v3,v4,v5] (.node [v678,v9,v0,v1,v2,v3,v4] (.node [v678,v18,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v679,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v137,v0,v1,v2,v3,v4,v5] (.node [v680,v0,v1,v2,v3,v4,v5] (.node [v681,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v136,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v682,v0,v1,v2,v3,v4,v5] (.node [v138,v0,v1,v2,v3,v4,v5] (.node [v138,v18,v0,v1,v2,v3,v4] (.node [v683,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v684,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v134,v18,v0,v1,v2,v3,v4] (.node [v685,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v134,v0,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v686,v0,v1,v2,v3,v4,v5] (.node [v139,v18,v0,v1,v2,v3,v4] (.node [v140,v18,v0,v1,v2,v3,v4] (.node [v687,v0,v1,v2,v3,v4,v5] (.node [v688,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v140,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v689,v0,v1,v2,v3,v4,v5] (.node [v139,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v690,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v133,v0,v1,v2,v3,v4,v5] (.node [v691,v0,v1,v2,v3,v4,v5] (.node [v692,v0,v1,v2,v3,v4,v5] (.node [v693,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v133,v18,v0,v1,v2,v3,v4] .nil .nil)) (.node [v141,v0,v1,v2,v3,v4,v5] (.node [v141,v18,v0,v1,v2,v3,v4] .nil .nil) (.node [v132,v18,v0,v1,v2,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lllll : everyKey (rowOK 5 tree_5) tree_6lllll = true := by decide +kernel
def tree_6llllr : BinaryTree (List W) := (.node [v18,v162,v0,v1,v2,v3,v4] (.node [v18,v145,v0,v1,v2,v3,v4] (.node [v18,v207,v0,v1,v2,v3,v4] (.node [v18,v18,v0,v1,v2,v3,v4] (.node [v148,v0,v1,v2,v3,v4,v5] (.node [v148,v18,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v18,v202,v0,v1,v2,v3,v4] .nil .nil)) (.node [v18,v151,v0,v1,v2,v3,v4] (.node [v18,v214,v0,v1,v2,v3,v4] (.node [v18,v205,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v18,v153,v0,v1,v2,v3,v4] .nil .nil))) (.node [v18,v156,v0,v1,v2,v3,v4] (.node [v18,v159,v0,v1,v2,v3,v4] (.node [v18,v219,v0,v1,v2,v3,v4] (.node [v18,v155,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v18,v157,v0,v1,v2,v3,v4] .nil .nil)) (.node [v18,v180,v0,v1,v2,v3,v4] (.node [v18,v213,v0,v1,v2,v3,v4] .nil .nil) (.node [v18,v51,v0,v1,v2,v3,v4] .nil .nil)))) (.node [v18,v203,v0,v1,v2,v3,v4] (.node [v18,v166,v0,v1,v2,v3,v4] (.node [v18,v208,v0,v1,v2,v3,v4] (.node [v18,v146,v0,v1,v2,v3,v4] (.node [v18,v165,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v18,v181,v0,v1,v2,v3,v4] .nil .nil)) (.node [v18,v158,v0,v1,v2,v3,v4] (.node [v18,v63,v0,v1,v2,v3,v4] .nil .nil) (.node [v18,v154,v0,v1,v2,v3,v4] .nil .nil))) (.node [v18,v9,v1,v2,v3,v4] (.node [v18,v73,v0,v1,v2,v3,v4] (.node [v18,v70,v0,v1,v2,v3,v4] (.node [v18,v61,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v18,v9,v0,v1,v2,v3,v4] .nil .nil)) (.node [v18,v0,v0,v1,v2,v3,v4] (.node [v18,v9,v1,v2,v3,v4,v5] .nil .nil) (.node [v18,v0,v163,v1,v2,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llllr : everyKey (rowOK 5 tree_5) tree_6llllr = true := by decide +kernel
def tree_6llll : BinaryTree (List W) := .node [v132,v0,v1,v2,v3,v4,v5] tree_6lllll tree_6llllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llll : everyKey (rowOK 5 tree_5) tree_6llll = true := by
  change (_ && everyKey _ tree_6lllll && everyKey _ tree_6llllr) = true
  rw [ok_tree_6lllll, ok_tree_6llllr]
  decide +kernel
def tree_6lllrl : BinaryTree (List W) := (.node [v18,v0,v1,v2,v89,v3,v4] (.node [v18,v0,v1,v94,v2,v3,v4] (.node [v18,v0,v11,v1,v2,v3,v4] (.node [v18,v0,v186,v1,v2,v3,v4] (.node [v18,v0,v152,v1,v2,v3,v4] (.node [v18,v0,v160,v1,v2,v3,v4] .nil .nil) .nil) (.node [v18,v0,v168,v1,v2,v3,v4] .nil .nil)) (.node [v18,v0,v143,v1,v2,v3,v4] (.node [v18,v0,v311,v1,v2,v3,v4] (.node [v18,v0,v10,v1,v2,v3,v4] .nil .nil) .nil) (.node [v18,v0,v1,v93,v2,v3,v4] .nil .nil))) (.node [v18,v0,v1,v2,v167,v3,v4] (.node [v18,v0,v1,v92,v2,v3,v4] (.node [v18,v0,v1,v277,v2,v3,v4] (.node [v18,v0,v1,v177,v2,v3,v4] .nil .nil) .nil) (.node [v18,v0,v1,v2,v144,v3,v4] .nil .nil)) (.node [v18,v0,v1,v2,v27,v3,v4] (.node [v18,v0,v1,v2,v175,v3,v4] .nil .nil) (.node [v18,v0,v1,v2,v261,v3,v4] .nil .nil)))) (.node [v18,v0,v1,v2,v3,v4,v114] (.node [v18,v0,v1,v2,v3,v96,v4] (.node [v18,v0,v1,v2,v3,v174,v4] (.node [v18,v0,v1,v2,v3,v169,v4] (.node [v18,v0,v1,v2,v3,v149,v4] .nil .nil) .nil) (.node [v18,v0,v1,v2,v3,v250,v4] .nil .nil)) (.node [v18,v0,v1,v2,v3,v4,v150] (.node [v18,v0,v1,v2,v3,v4] .nil .nil) (.node [v18,v0,v1,v2,v3,v4,v170] .nil .nil))) (.node [v18,v0,v1,v2,v3,v4,v314] (.node [v18,v0,v1,v2,v3,v4,v5] (.node [v18,v0,v1,v2,v3,v4,v179] (.node [v18,v0,v1,v2,v3,v4,v178] .nil .nil) .nil) (.node [v18,v0,v1,v2,v3,v4,v403] .nil .nil)) (.node [v18,v0,v1,v2,v3,v4,v375] (.node [v18,v0,v1,v2,v3,v4,v278] .nil .nil) (.node [v18,v0,v1,v2,v3,v4,v251] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lllrl : everyKey (rowOK 5 tree_5) tree_6lllrl = true := by decide +kernel
def tree_6lllrr : BinaryTree (List W) := (.node [v202,v68,v1,v2,v3,v4,v5] (.node [v694,v0,v1,v2,v3,v4,v5] (.node [v695,v0,v1,v2,v3,v4,v5] (.node [v18,v186,v1,v2,v3,v4,v5] (.node [v18,v186,v1,v2,v3,v4] (.node [v18,v0,v1,v2,v3,v4,v176] .nil .nil) .nil) (.node [v201,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v696,v0,v1,v2,v3,v4,v5] (.node [v204,v0,v1,v2,v3,v4,v5] (.node [v198,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v697,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v202,v69,v1,v2,v3,v4,v5] (.node [v202,v203,v0,v2,v3,v4,v5] (.node [v202,v203,v0,v2,v3,v4] (.node [v202,v203,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v202,v9,v0,v1,v2,v3,v4] .nil .nil)) (.node [v202,v0,v1,v2,v3,v4,v5] (.node [v202,v0,v311,v2,v3,v4,v5] .nil .nil) (.node [v202,v0,v1,v2,v3,v4,v314] .nil .nil)))) (.node [v207,v0,v1,v2,v261,v3,v4] (.node [v207,v208,v0,v1,v3,v4] (.node [v207,v205,v0,v1,v2,v3,v4] (.node [v698,v0,v1,v2,v3,v4,v5] (.node [v699,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v207,v208,v0,v1,v2,v3,v4] .nil .nil)) (.node [v207,v9,v0,v1,v2,v3,v4] (.node [v207,v208,v0,v1,v3,v4,v5] .nil .nil) (.node [v207,v0,v1,v277,v3,v4,v5] .nil .nil))) (.node [v31,v0,v1,v2,v3,v4,v5] (.node [v31,v0,v1,v2,v167,v3,v4] (.node [v207,v0,v1,v2,v3,v4,v278] (.node [v207,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v31,v0,v1,v2,v3,v4] .nil .nil)) (.node [v205,v213,v0,v1,v2,v3,v4] (.node [v700,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v205,v213,v0,v1,v2,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lllrr : everyKey (rowOK 5 tree_5) tree_6lllrr = true := by decide +kernel
def tree_6lllr : BinaryTree (List W) := .node [v18,v0,v1,v2,v3,v4,v164] tree_6lllrl tree_6lllrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lllr : everyKey (rowOK 5 tree_5) tree_6lllr = true := by
  change (_ && everyKey _ tree_6lllrl && everyKey _ tree_6lllrr) = true
  rw [ok_tree_6lllrl, ok_tree_6lllrr]
  decide +kernel
def tree_6lll : BinaryTree (List W) := .node [v18,v0,v77,v1,v2,v3,v4] tree_6llll tree_6lllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lll : everyKey (rowOK 5 tree_5) tree_6lll = true := by
  change (_ && everyKey _ tree_6llll && everyKey _ tree_6lllr) = true
  rw [ok_tree_6llll, ok_tree_6lllr]
  decide +kernel
def tree_6llrll : BinaryTree (List W) := (.node [v701,v0,v1,v2,v3,v4,v5] (.node [v214,v219,v0,v1,v2,v3,v4] (.node [v205,v0,v1,v2,v3,v4,v375] (.node [v205,v0,v1,v2,v261,v4,v5] (.node [v205,v0,v1,v277,v2,v3,v4] (.node [v205,v9,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v205,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v34,v0,v1,v2,v3,v4,v5] (.node [v34,v0,v1,v2,v3,v4] (.node [v34,v0,v1,v2,v3,v169,v4] .nil .nil) .nil) (.node [v214,v219,v0,v1,v2,v3] .nil .nil))) (.node [v214,v0,v1,v2,v3,v4,v251] (.node [v214,v0,v1,v2,v3,v250,v5] (.node [v214,v9,v0,v1,v2,v3,v4] (.node [v214,v219,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v214,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v30,v0,v1,v2,v3,v4,v170] (.node [v30,v0,v1,v2,v3,v4] .nil .nil) (.node [v30,v0,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v36,v0,v1,v2,v3,v4,v5] (.node [v37,v0,v1,v2,v3,v4] (.node [v702,v0,v1,v2,v3,v4,v5] (.node [v703,v0,v1,v2,v3,v4,v5] (.node [v704,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v705,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v37,v0,v1,v2,v3,v4,v164] (.node [v37,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v36,v0,v1,v2,v3,v4] .nil .nil))) (.node [v706,v0,v1,v2,v3,v4,v5] (.node [v707,v0,v1,v2,v3,v4,v5] (.node [v229,v0,v1,v2,v3,v4,v5] (.node [v36,v0,v1,v2,v3,v4,v176] .nil .nil) .nil) (.node [v708,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v709,v0,v1,v2,v3,v4,v5] (.node [v710,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v711,v0,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llrll : everyKey (rowOK 5 tree_5) tree_6llrll = true := by decide +kernel
def tree_6llrlr : BinaryTree (List W) := (.node [v151,v152,v1,v2,v3,v5] (.node [v151,v153,v0,v1,v2,v3,v5] (.node [v712,v0,v1,v2,v3,v4,v5] (.node [v713,v0,v1,v2,v3,v4,v5] (.node [v221,v0,v1,v2,v3,v4,v5] (.node [v714,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v715,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v231,v9,v0,v1,v2,v3,v4] (.node [v716,v0,v1,v2,v3,v4,v5] (.node [v717,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v231,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v151,v0,v10,v1,v2,v3,v5] (.node [v151,v9,v0,v1,v2,v3,v4] (.node [v151,v73,v1,v2,v3,v4,v5] (.node [v151,v61,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v151,v0,v152,v1,v2,v3,v5] .nil .nil)) (.node [v151,v0,v1,v2,v3,v170,v5] (.node [v151,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v151,v152,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v718,v0,v1,v2,v3,v4,v5] (.node [v719,v0,v1,v2,v3,v4,v5] (.node [v720,v0,v1,v2,v3,v4,v5] (.node [v234,v0,v1,v2,v3,v4,v5] (.node [v151,v1,v2,v3,v4,v5,v164] .nil .nil) .nil) (.node [v721,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v722,v0,v1,v2,v3,v4,v5] (.node [v723,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v724,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v153,v73,v0,v1,v2,v3,v5] (.node [v153,v154,v0,v2,v3,v4,v5] (.node [v153,v154,v0,v1,v2,v3,v5] (.node [v153,v155,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v153,v154,v0,v2,v3,v5] .nil .nil)) (.node [v153,v0,v10,v2,v3,v4,v5] (.node [v153,v9,v0,v1,v2,v3,v4] .nil .nil) (.node [v153,v0,v1,v2,v27,v3,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llrlr : everyKey (rowOK 5 tree_5) tree_6llrlr = true := by decide +kernel
def tree_6llrl : BinaryTree (List W) := .node [v725,v0,v1,v2,v3,v4,v5] tree_6llrll tree_6llrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llrl : everyKey (rowOK 5 tree_5) tree_6llrl = true := by
  change (_ && everyKey _ tree_6llrll && everyKey _ tree_6llrlr) = true
  rw [ok_tree_6llrll, ok_tree_6llrlr]
  decide +kernel
def tree_6llrrl : BinaryTree (List W) := (.node [v155,v9,v0,v1,v2,v3,v4] (.node [v145,v0,v1,v177,v3,v4,v5] (.node [v145,v155,v0,v1,v2,v3,v5] (.node [v726,v0,v1,v2,v3,v4,v5] (.node [v727,v0,v1,v2,v3,v4,v5] (.node [v153,v0,v1,v2,v3,v114,v5] .nil .nil) .nil) (.node [v728,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v145,v146,v0,v1,v3,v5] (.node [v145,v146,v0,v1,v3,v4,v5] (.node [v145,v146,v0,v1,v2,v3,v5] .nil .nil) .nil) (.node [v145,v9,v0,v1,v2,v3,v4] .nil .nil))) (.node [v729,v0,v1,v2,v3,v4,v5] (.node [v145,v0,v1,v2,v3,v178,v5] (.node [v145,v0,v1,v2,v3,v4,v5] (.node [v145,v0,v1,v2,v27,v3,v5] .nil .nil) .nil) (.node [v730,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v155,v156,v0,v1,v2,v4,v5] (.node [v155,v156,v0,v1,v2,v3,v5] .nil .nil) (.node [v155,v156,v0,v1,v2,v5] .nil .nil)))) (.node [v35,v0,v1,v2,v3,v5] (.node [v155,v0,v1,v2,v3,v179,v5] (.node [v155,v0,v1,v2,v27,v4,v5] (.node [v155,v0,v1,v177,v2,v3,v5] (.node [v155,v0,v10,v1,v2,v3,v5] .nil .nil) .nil) (.node [v155,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v35,v0,v1,v2,v3,v174,v5] (.node [v731,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v35,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v219,v0,v1,v2,v3,v4,v314] (.node [v219,v0,v1,v2,v3,v250,v4] (.node [v219,v9,v0,v1,v2,v3,v4] (.node [v219,v203,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v219,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v732,v0,v1,v2,v3,v4,v5] (.node [v219,v0,v1,v2,v3,v5,v251] .nil .nil) (.node [v733,v0,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llrrl : everyKey (rowOK 5 tree_5) tree_6llrrl = true := by decide +kernel
def tree_6llrrr : BinaryTree (List W) := (.node [v734,v0,v1,v2,v3,v4,v5] (.node [v735,v0,v1,v2,v3,v4,v5] (.node [v736,v0,v1,v2,v3,v4,v5] (.node [v16,v0,v1,v2,v3,v5] (.node [v16,v0,v1,v2,v3,v4,v5] (.node [v737,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v16,v0,v1,v2,v3,v5,v164] .nil .nil)) (.node [v43,v0,v1,v2,v3,v5] (.node [v43,v0,v1,v2,v3,v4,v5] (.node [v738,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v43,v0,v1,v2,v3,v5,v176] .nil .nil))) (.node [v739,v0,v1,v2,v3,v4,v5] (.node [v740,v0,v1,v2,v3,v4,v5] (.node [v741,v0,v1,v2,v3,v4,v5] (.node [v249,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v742,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v743,v0,v1,v2,v3,v4,v5] (.node [v744,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v745,v0,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v159,v0,v160,v1,v2,v4,v5] (.node [v746,v0,v1,v2,v3,v4,v5] (.node [v252,v9,v0,v1,v2,v3,v4] (.node [v747,v0,v1,v2,v3,v4,v5] (.node [v748,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v252,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v159,v70,v1,v2,v3,v4,v5] (.node [v159,v157,v0,v1,v2,v4,v5] .nil .nil) (.node [v159,v9,v0,v1,v2,v3,v4] .nil .nil))) (.node [v159,v160,v1,v2,v4,v5] (.node [v159,v0,v1,v2,v169,v4,v5] (.node [v159,v0,v1,v2,v3,v4,v5] (.node [v159,v0,v11,v1,v2,v4,v5] .nil .nil) .nil) (.node [v159,v160,v1,v2,v3,v4,v5] .nil .nil)) (.node [v749,v0,v1,v2,v3,v4,v5] (.node [v254,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v750,v0,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llrrr : everyKey (rowOK 5 tree_5) tree_6llrrr = true := by decide +kernel
def tree_6llrr : BinaryTree (List W) := .node [v751,v0,v1,v2,v3,v4,v5] tree_6llrrl tree_6llrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llrr : everyKey (rowOK 5 tree_5) tree_6llrr = true := by
  change (_ && everyKey _ tree_6llrrl && everyKey _ tree_6llrrr) = true
  rw [ok_tree_6llrrl, ok_tree_6llrrr]
  decide +kernel
def tree_6llr : BinaryTree (List W) := .node [v153,v0,v1,v2,v3,v4,v5] tree_6llrl tree_6llrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6llr : everyKey (rowOK 5 tree_5) tree_6llr = true := by
  change (_ && everyKey _ tree_6llrl && everyKey _ tree_6llrr) = true
  rw [ok_tree_6llrl, ok_tree_6llrr]
  decide +kernel
def tree_6ll : BinaryTree (List W) := .node [v205,v213,v0,v1,v2,v4,v5] tree_6lll tree_6llr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6ll : everyKey (rowOK 5 tree_5) tree_6ll = true := by
  change (_ && everyKey _ tree_6lll && everyKey _ tree_6llr) = true
  rw [ok_tree_6lll, ok_tree_6llr]
  decide +kernel
def tree_6lrlll : BinaryTree (List W) := (.node [v156,v0,v1,v2,v3,v4,v5] (.node [v157,v0,v1,v2,v3,v4,v5] (.node [v157,v158,v0,v2,v4,v5] (.node [v157,v158,v0,v1,v2,v4,v5] (.node [v157,v156,v0,v1,v2,v4,v5] (.node [v752,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v157,v158,v0,v2,v3,v4,v5] .nil .nil)) (.node [v157,v0,v11,v2,v3,v4,v5] (.node [v157,v9,v0,v1,v2,v3,v4] (.node [v157,v70,v0,v1,v2,v4,v5] .nil .nil) .nil) (.node [v157,v0,v1,v2,v27,v4,v5] .nil .nil))) (.node [v753,v0,v1,v2,v3,v4,v5] (.node [v754,v0,v1,v2,v3,v4,v5] (.node [v755,v0,v1,v2,v3,v4,v5] (.node [v157,v0,v1,v2,v174,v4,v5] .nil .nil) .nil) (.node [v756,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v156,v0,v11,v1,v2,v4,v5] (.node [v156,v9,v0,v1,v2,v3,v4] .nil .nil) (.node [v156,v0,v1,v2,v27,v3,v5] .nil .nil)))) (.node [v213,v0,v1,v2,v3,v4,v5] (.node [v40,v0,v1,v2,v4,v5] (.node [v40,v0,v1,v2,v3,v4,v5] (.node [v757,v0,v1,v2,v3,v4,v5] (.node [v156,v0,v1,v2,v4,v179,v5] .nil .nil) .nil) (.node [v40,v0,v1,v2,v4,v114,v5] .nil .nil)) (.node [v213,v9,v0,v1,v2,v3,v4] (.node [v758,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v213,v0,v1,v2,v261,v3,v4] .nil .nil))) (.node [v180,v181,v0,v1,v4,v5] (.node [v180,v181,v0,v1,v2,v4,v5] (.node [v759,v0,v1,v2,v3,v4,v5] (.node [v213,v0,v1,v2,v4,v5,v375] .nil .nil) .nil) (.node [v180,v181,v0,v1,v3,v4,v5] .nil .nil)) (.node [v180,v0,v1,v94,v3,v4,v5] (.node [v180,v9,v0,v1,v2,v3,v4] .nil .nil) (.node [v180,v0,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrlll : everyKey (rowOK 5 tree_5) tree_6lrlll = true := by decide +kernel
def tree_6lrllr : BinaryTree (List W) := (.node [v760,v0,v1,v2,v3,v4,v5] (.node [v761,v0,v1,v2,v3,v4,v5] (.node [v45,v0,v1,v2,v4,v5] (.node [v762,v0,v1,v2,v3,v4,v5] (.node [v763,v0,v1,v2,v3,v4,v5] (.node [v764,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v45,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v765,v0,v1,v2,v3,v4,v5] (.node [v766,v0,v1,v2,v3,v4,v5] (.node [v45,v0,v1,v2,v4,v5,v164] .nil .nil) .nil) (.node [v767,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v768,v0,v1,v2,v3,v4,v5] (.node [v769,v0,v1,v2,v3,v4,v5] (.node [v770,v0,v1,v2,v3,v4,v5] (.node [v771,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v772,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v773,v0,v1,v2,v3,v4,v5] (.node [v774,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v775,v0,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v51,v9,v0,v1,v2,v3,v4] (.node [v776,v0,v1,v2,v3,v4,v5] (.node [v777,v0,v1,v2,v3,v4,v5] (.node [v778,v0,v1,v2,v3,v4,v5] (.node [v779,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v780,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v268,v0,v1,v2,v3,v4,v5] (.node [v268,v9,v0,v1,v2,v3,v4] .nil .nil) (.node [v51,v61,v1,v2,v3,v4,v5] .nil .nil))) (.node [v51,v2,v3,v4,v5,v164] (.node [v51,v0,v2,v3,v4,v5,v164] (.node [v51,v0,v1,v2,v3,v4,v5] (.node [v51,v0,v168,v2,v3,v4,v5] .nil .nil) .nil) (.node [v51,v1,v2,v3,v4,v5,v164] .nil .nil)) (.node [v273,v0,v1,v2,v3,v4,v5] (.node [v265,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v781,v0,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrllr : everyKey (rowOK 5 tree_5) tree_6lrllr = true := by decide +kernel
def tree_6lrll : BinaryTree (List W) := .node [v180,v0,v1,v2,v4,v5,v176] tree_6lrlll tree_6lrllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrll : everyKey (rowOK 5 tree_5) tree_6lrll = true := by
  change (_ && everyKey _ tree_6lrlll && everyKey _ tree_6lrllr) = true
  rw [ok_tree_6lrlll, ok_tree_6lrllr]
  decide +kernel
def tree_6lrlrl : BinaryTree (List W) := (.node [v782,v0,v1,v2,v3,v4,v5] (.node [v162,v0,v163,v1,v3,v4,v5] (.node [v271,v0,v1,v2,v3,v4,v5] (.node [v783,v0,v1,v2,v3,v4,v5] (.node [v784,v0,v1,v2,v3,v4,v5] (.node [v785,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v271,v9,v0,v1,v2,v3,v4] .nil .nil)) (.node [v162,v63,v1,v2,v3,v4,v5] (.node [v162,v165,v0,v1,v3,v4,v5] (.node [v786,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v162,v9,v0,v1,v2,v3,v4] .nil .nil))) (.node [v162,v163,v1,v3,v4,v5] (.node [v162,v0,v1,v167,v3,v4,v5] (.node [v162,v0,v1,v2,v3,v4,v5] (.node [v162,v0,v77,v1,v3,v4,v5] .nil .nil) .nil) (.node [v162,v163,v1,v2,v3,v4,v5] .nil .nil)) (.node [v787,v0,v1,v2,v3,v4,v5] (.node [v269,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v788,v0,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v165,v0,v77,v2,v3,v4,v5] (.node [v165,v166,v0,v2,v3,v4,v5] (.node [v789,v0,v1,v2,v3,v4,v5] (.node [v790,v0,v1,v2,v3,v4,v5] (.node [v791,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v165,v166,v0,v1,v3,v4,v5] .nil .nil)) (.node [v165,v63,v0,v1,v3,v4,v5] (.node [v165,v166,v0,v3,v4,v5] .nil .nil) (.node [v165,v9,v0,v1,v2,v3,v4] .nil .nil))) (.node [v792,v0,v1,v2,v3,v4,v5] (.node [v793,v0,v1,v2,v3,v4,v5] (.node [v165,v0,v1,v175,v3,v4,v5] (.node [v165,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v794,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v795,v0,v1,v2,v3,v4,v5] (.node [v796,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v797,v0,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrlrl : everyKey (rowOK 5 tree_5) tree_6lrlrl = true := by decide +kernel
def tree_6lrlrr : BinaryTree (List W) := (.node [v50,v0,v1,v3,v4,v5,v164] (.node [v798,v0,v1,v2,v3,v4,v5] (.node [v799,v0,v1,v2,v3,v4,v5] (.node [v146,v0,v1,v3,v4,v178,v5] (.node [v146,v0,v1,v2,v3,v4,v5] (.node [v146,v0,v1,v177,v2,v3,v5] .nil .nil) .nil) (.node [v800,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v208,v0,v1,v2,v3,v4,v5] (.node [v208,v0,v1,v277,v2,v3,v4] (.node [v208,v9,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v208,v0,v1,v3,v4,v5,v278] .nil .nil))) (.node [v801,v0,v1,v2,v3,v4,v5] (.node [v181,v0,v1,v2,v3,v4,v5] (.node [v181,v0,v1,v94,v2,v4,v5] (.node [v181,v9,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v181,v0,v1,v3,v4,v5,v176] .nil .nil)) (.node [v50,v0,v1,v2,v3,v4,v5] (.node [v802,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v50,v0,v1,v3,v4,v5] .nil .nil)))) (.node [v803,v0,v1,v2,v3,v4,v5] (.node [v804,v0,v1,v2,v3,v4,v5] (.node [v805,v0,v1,v2,v3,v4,v5] (.node [v806,v0,v1,v2,v3,v4,v5] (.node [v807,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v808,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v809,v0,v1,v2,v3,v4,v5] (.node [v810,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v811,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v812,v0,v1,v2,v3,v4,v5] (.node [v813,v0,v1,v2,v3,v4,v5] (.node [v814,v0,v1,v2,v3,v4,v5] (.node [v815,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v281,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v283,v0,v1,v2,v3,v4,v5] (.node [v816,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v166,v158,v0,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrlrr : everyKey (rowOK 5 tree_5) tree_6lrlrr = true := by decide +kernel
def tree_6lrlr : BinaryTree (List W) := .node [v146,v9,v0,v1,v2,v3,v4] tree_6lrlrl tree_6lrlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrlr : everyKey (rowOK 5 tree_5) tree_6lrlr = true := by
  change (_ && everyKey _ tree_6lrlrl && everyKey _ tree_6lrlrr) = true
  rw [ok_tree_6lrlrl, ok_tree_6lrlrr]
  decide +kernel
def tree_6lrl : BinaryTree (List W) := .node [v817,v0,v1,v2,v3,v4,v5] tree_6lrll tree_6lrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrl : everyKey (rowOK 5 tree_5) tree_6lrl = true := by
  change (_ && everyKey _ tree_6lrll && everyKey _ tree_6lrlr) = true
  rw [ok_tree_6lrll, ok_tree_6lrlr]
  decide +kernel
def tree_6lrrll : BinaryTree (List W) := (.node [v63,v186,v1,v2,v3,v4,v5] (.node [v63,v70,v1,v2,v3,v4,v5] (.node [v818,v0,v1,v2,v3,v4,v5] (.node [v166,v0,v1,v2,v3,v4,v5] (.node [v166,v0,v11,v2,v3,v4,v5] (.node [v166,v0,v77,v1,v3,v4,v5] .nil .nil) .nil) (.node [v166,v0,v2,v175,v3,v4,v5] .nil .nil)) (.node [v286,v9,v0,v1,v2,v3,v4] (.node [v284,v0,v1,v2,v3,v4,v5] (.node [v819,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v286,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v63,v0,v77,v1,v3,v4,v5] (.node [v63,v9,v1,v2,v3,v4,v5] (.node [v63,v9,v1,v2,v3,v4] (.node [v63,v9,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v63,v0,v163,v1,v3,v4,v5] .nil .nil)) (.node [v63,v0,v1,v167,v3,v4,v5] (.node [v63,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v63,v160,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v820,v0,v1,v2,v3,v4,v5] (.node [v291,v0,v1,v2,v3,v4,v5] (.node [v292,v0,v1,v2,v3,v4,v5] (.node [v63,v1,v167,v3,v4,v5] (.node [v63,v1,v2,v167,v3,v4,v5] .nil .nil) .nil) (.node [v821,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v293,v0,v1,v2,v3,v4,v5] (.node [v822,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v288,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v158,v154,v0,v2,v3,v4,v5] (.node [v823,v0,v1,v2,v3,v4,v5] (.node [v824,v0,v1,v2,v3,v4,v5] (.node [v296,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v297,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v158,v0,v77,v2,v3,v4,v5] (.node [v158,v9,v0,v1,v2,v3,v4] .nil .nil) (.node [v158,v0,v11,v1,v2,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrrll : everyKey (rowOK 5 tree_5) tree_6lrrll = true := by decide +kernel
def tree_6lrrlr : BinaryTree (List W) := (.node [v203,v0,v311,v1,v2,v3,v4] (.node [v154,v0,v1,v2,v3,v4,v5] (.node [v825,v0,v1,v2,v3,v4,v5] (.node [v826,v0,v1,v2,v3,v4,v5] (.node [v158,v0,v2,v3,v174,v4,v5] (.node [v158,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v827,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v154,v0,v11,v2,v3,v4,v5] (.node [v154,v9,v0,v1,v2,v3,v4] (.node [v294,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v154,v0,v10,v1,v2,v3,v5] .nil .nil))) (.node [v48,v0,v2,v3,v4,v5] (.node [v48,v0,v1,v2,v3,v4,v5] (.node [v828,v0,v1,v2,v3,v4,v5] (.node [v154,v0,v2,v3,v4,v114,v5] .nil .nil) .nil) (.node [v48,v0,v2,v3,v4,v179,v5] .nil .nil)) (.node [v312,v0,v1,v2,v3,v4,v5] (.node [v312,v9,v0,v1,v2,v3,v4] .nil .nil) (.node [v203,v9,v0,v1,v2,v3,v4] .nil .nil)))) (.node [v61,v0,v2,v3,v4,v5,v164] (.node [v61,v9,v1,v2,v3,v4] (.node [v203,v0,v2,v3,v4,v5,v314] (.node [v203,v0,v1,v2,v3,v4,v251] (.node [v203,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v61,v9,v0,v1,v2,v3,v4] .nil .nil)) (.node [v61,v0,v168,v2,v3,v4,v5] (.node [v61,v9,v1,v2,v3,v4,v5] .nil .nil) (.node [v61,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v829,v0,v1,v2,v3,v4,v5] (.node [v61,v168,v2,v3,v4,v5] (.node [v61,v168,v1,v2,v3,v4,v5] (.node [v61,v186,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v61,v1,v2,v3,v4,v170,v5] .nil .nil)) (.node [v830,v0,v1,v2,v3,v4,v5] (.node [v831,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v54,v0,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrrlr : everyKey (rowOK 5 tree_5) tree_6lrrlr = true := by decide +kernel
def tree_6lrrl : BinaryTree (List W) := .node [v158,v0,v10,v2,v3,v4,v5] tree_6lrrll tree_6lrrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrrl : everyKey (rowOK 5 tree_5) tree_6lrrl = true := by
  change (_ && everyKey _ tree_6lrrll && everyKey _ tree_6lrrlr) = true
  rw [ok_tree_6lrrll, ok_tree_6lrrlr]
  decide +kernel
def tree_6lrrrl : BinaryTree (List W) := (.node [v339,v0,v1,v2,v3,v4,v5] (.node [v52,v1,v2,v3,v4,v5] (.node [v832,v0,v1,v2,v3,v4,v5] (.node [v833,v0,v1,v2,v3,v4,v5] (.node [v834,v0,v1,v2,v3,v4,v5] (.node [v54,v0,v2,v3,v4,v5,v176] .nil .nil) .nil) (.node [v835,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v52,v0,v1,v2,v3,v4,v5] (.node [v309,v0,v1,v2,v3,v4,v5] (.node [v305,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v52,v10,v1,v2,v3,v4,v5] .nil .nil))) (.node [v320,v0,v1,v2,v3,v4,v5] (.node [v72,v0,v1,v2,v3,v4,v5] (.node [v72,v0,v1,v2,v3,v4] (.node [v72,v0,v10,v1,v2,v3,v4] .nil .nil) .nil) (.node [v321,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v836,v0,v1,v2,v3,v4,v5] (.node [v837,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v324,v0,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v70,v0,v1,v2,v169,v4,v5] (.node [v70,v9,v1,v2,v3,v4,v5] (.node [v70,v9,v0,v1,v2,v3,v4] (.node [v326,v0,v1,v2,v3,v4,v5] (.node [v326,v9,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v70,v9,v1,v2,v3,v4] .nil .nil)) (.node [v70,v0,v11,v1,v2,v4,v5] (.node [v70,v0,v160,v1,v2,v4,v5] .nil .nil) (.node [v70,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v330,v0,v1,v2,v3,v4,v5] (.node [v70,v1,v2,v3,v169,v4,v5] (.node [v70,v186,v1,v2,v3,v4,v5] (.node [v70,v163,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v70,v1,v2,v169,v4,v5] .nil .nil)) (.node [v325,v0,v1,v2,v3,v4,v5] (.node [v838,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v839,v0,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrrrl : everyKey (rowOK 5 tree_5) tree_6lrrrl = true := by decide +kernel
def tree_6lrrrr : BinaryTree (List W) := (.node [v341,v0,v1,v2,v3,v4,v5] (.node [v73,v9,v1,v2,v3,v4,v5] (.node [v331,v9,v0,v1,v2,v3,v4] (.node [v332,v0,v1,v2,v3,v4,v5] (.node [v335,v0,v1,v2,v3,v4,v5] (.node [v333,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v338,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v73,v9,v0,v1,v2,v3,v4] (.node [v331,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v73,v9,v1,v2,v3,v4] .nil .nil))) (.node [v73,v186,v1,v2,v3,v4,v5] (.node [v73,v0,v1,v2,v3,v4,v5] (.node [v73,v0,v10,v1,v2,v3,v5] (.node [v73,v0,v152,v1,v2,v3,v5] .nil .nil) .nil) (.node [v73,v0,v1,v2,v3,v170,v5] .nil .nil)) (.node [v73,v1,v2,v3,v170,v5] (.node [v73,v1,v2,v3,v4,v170,v5] .nil .nil) (.node [v840,v0,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v9,v0,v0,v1,v2,v3,v4] (.node [v340,v0,v1,v2,v3,v4,v5] (.node [v342,v0,v1,v2,v3,v4,v5] (.node [v343,v0,v1,v2,v3,v4,v5] (.node [v841,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v344,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v346,v0,v1,v2,v3,v4,v5] (.node [v347,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v9,v9,v0,v1,v2,v3,v4] .nil .nil))) (.node [v9,v0,v253,v1,v2,v3,v4] (.node [v9,v0,v77,v1,v2,v3,v4] (.node [v9,v0,v272,v1,v2,v3,v4] (.node [v9,v0,v163,v1,v2,v3,v4] .nil .nil) .nil) (.node [v9,v0,v160,v1,v2,v3,v4] .nil .nil)) (.node [v9,v0,v232,v1,v2,v3,v4] (.node [v9,v0,v152,v1,v2,v3,v4] .nil .nil) (.node [v9,v0,v186,v1,v2,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrrrr : everyKey (rowOK 5 tree_5) tree_6lrrrr = true := by decide +kernel
def tree_6lrrr : BinaryTree (List W) := .node [v334,v0,v1,v2,v3,v4,v5] tree_6lrrrl tree_6lrrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrrr : everyKey (rowOK 5 tree_5) tree_6lrrr = true := by
  change (_ && everyKey _ tree_6lrrrl && everyKey _ tree_6lrrrr) = true
  rw [ok_tree_6lrrrl, ok_tree_6lrrrr]
  decide +kernel
def tree_6lrr : BinaryTree (List W) := .node [v54,v0,v2,v3,v4,v5] tree_6lrrl tree_6lrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lrr : everyKey (rowOK 5 tree_5) tree_6lrr = true := by
  change (_ && everyKey _ tree_6lrrl && everyKey _ tree_6lrrr) = true
  rw [ok_tree_6lrrl, ok_tree_6lrrr]
  decide +kernel
def tree_6lr : BinaryTree (List W) := .node [v166,v9,v0,v1,v2,v3,v4] tree_6lrl tree_6lrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6lr : everyKey (rowOK 5 tree_5) tree_6lr = true := by
  change (_ && everyKey _ tree_6lrl && everyKey _ tree_6lrr) = true
  rw [ok_tree_6lrl, ok_tree_6lrr]
  decide +kernel
def tree_6l : BinaryTree (List W) := .node [v842,v0,v1,v2,v3,v4,v5] tree_6ll tree_6lr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6l : everyKey (rowOK 5 tree_5) tree_6l = true := by
  change (_ && everyKey _ tree_6ll && everyKey _ tree_6lr) = true
  rw [ok_tree_6ll, ok_tree_6lr]
  decide +kernel
def tree_6rllll : BinaryTree (List W) := (.node [v9,v0,v1,v2,v3,v4,v170] (.node [v9,v0,v1,v2,v175,v3,v4] (.node [v9,v0,v1,v94,v2,v3,v4] (.node [v9,v0,v10,v1,v2,v3,v4] (.node [v9,v0,v11,v1,v2,v3,v4] (.node [v9,v0,v303,v1,v2,v3,v4] .nil .nil) .nil) (.node [v9,v0,v311,v1,v2,v3,v4] .nil .nil)) (.node [v9,v0,v1,v2,v287,v3,v4] (.node [v9,v0,v1,v277,v2,v3,v4] (.node [v9,v0,v1,v177,v2,v3,v4] .nil .nil) .nil) (.node [v9,v0,v1,v2,v167,v3,v4] .nil .nil))) (.node [v9,v0,v1,v2,v3,v174,v4] (.node [v9,v0,v1,v2,v3,v327,v4] (.node [v9,v0,v1,v2,v261,v3,v4] (.node [v9,v0,v1,v2,v27,v3,v4] .nil .nil) .nil) (.node [v9,v0,v1,v2,v3,v169,v4] .nil .nil)) (.node [v9,v0,v1,v2,v3,v4] (.node [v9,v0,v1,v2,v3,v250,v4] .nil .nil) (.node [v9,v0,v1,v2,v3,v4,v112] .nil .nil)))) (.node [v9,v0,v1,v2,v3,v4,v375] (.node [v9,v0,v1,v2,v3,v4,v403] (.node [v9,v0,v1,v2,v3,v4,v179] (.node [v9,v0,v1,v2,v3,v4,v178] (.node [v9,v0,v1,v2,v3,v4,v114] .nil .nil) .nil) (.node [v9,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v9,v0,v1,v2,v3,v4,v314] (.node [v9,v0,v1,v2,v3,v4,v116] .nil .nil) (.node [v9,v0,v1,v2,v3,v4,v278] .nil .nil))) (.node [v9,v163,v1,v2,v3,v4,v5] (.node [v9,v0,v1,v2,v3,v4,v176] (.node [v9,v0,v1,v2,v3,v4,v164] (.node [v9,v0,v1,v2,v3,v4,v251] .nil .nil) .nil) (.node [v9,v163,v1,v2,v3,v4] .nil .nil)) (.node [v9,v160,v1,v2,v3,v4,v5] (.node [v9,v160,v1,v2,v3,v4] .nil .nil) (.node [v9,v152,v1,v2,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rllll : everyKey (rowOK 5 tree_5) tree_6rllll = true := by decide +kernel
def tree_6rlllr : BinaryTree (List W) := (.node [v47,v1,v2,v3,v4,v5,v375] (.node [v173,v0,v1,v2,v3,v4,v5] (.node [v91,v0,v168,v1,v2,v3,v4] (.node [v9,v1,v2,v3,v4,v403] (.node [v9,v1,v2,v3,v4,v5,v164] (.node [v9,v1,v2,v3,v4,v5,v403] .nil .nil) .nil) (.node [v9,v1,v2,v3,v4,v164] .nil .nil)) (.node [v172,v0,v1,v2,v3,v4,v5] (.node [v91,v0,v1,v2,v3,v4,v5] (.node [v91,v0,v1,v2,v3,v4] .nil .nil) .nil) (.node [v171,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v57,v1,v2,v3,v4,v5] (.node [v69,v1,v2,v3,v4,v5] (.node [v69,v0,v1,v2,v3,v4,v5] (.node [v161,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v57,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v47,v0,v1,v2,v3,v4,v5] (.node [v57,v1,v2,v3,v4,v5,v278] .nil .nil) (.node [v47,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v0,v843,v1,v2,v3,v4,v5] (.node [v59,v1,v2,v3,v4,v5] (.node [v42,v1,v2,v3,v4,v5,v251] (.node [v42,v1,v2,v3,v4,v5] (.node [v42,v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v59,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v0,v1,v2,v3,v4,v5] (.node [v59,v1,v2,v3,v4,v5,v176] .nil .nil) (.node [v0,v844,v1,v2,v3,v4,v5] .nil .nil))) (.node [v0,v185,v1,v2,v3,v4,v5] (.node [v0,v184,v1,v2,v3,v4,v5] (.node [v0,v361,v1,v2,v3,v4,v5] (.node [v0,v845,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v183,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v119,v152,v1,v2,v3,v4] (.node [v0,v68,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v119,v1,v2,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlllr : everyKey (rowOK 5 tree_5) tree_6rlllr = true := by decide +kernel
def tree_6rlll : BinaryTree (List W) := .node [v9,v152,v1,v2,v3,v4,v5] tree_6rllll tree_6rlllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlll : everyKey (rowOK 5 tree_5) tree_6rlll = true := by
  change (_ && everyKey _ tree_6rllll && everyKey _ tree_6rlllr) = true
  rw [ok_tree_6rllll, ok_tree_6rlllr]
  decide +kernel
def tree_6rllrl : BinaryTree (List W) := (.node [v0,v121,v1,v2,v3,v4] (.node [v0,v368,v1,v2,v3,v4,v5] (.node [v0,v366,v1,v2,v3,v4,v5] (.node [v0,v365,v1,v2,v3,v4,v5] (.node [v0,v354,v1,v2,v3,v4,v5] (.node [v0,v362,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v230,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v118,v1,v2,v3,v4,v5] (.node [v0,v118,v1,v2,v3,v4] (.node [v0,v118,v160,v1,v2,v3,v4] .nil .nil) .nil) (.node [v0,v364,v1,v2,v3,v4,v5] .nil .nil))) (.node [v0,v846,v1,v2,v3,v4,v5] (.node [v0,v847,v1,v2,v3,v4,v5] (.node [v0,v248,v1,v2,v3,v4,v5] (.node [v0,v367,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v363,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v371,v1,v2,v3,v4,v5] (.node [v0,v848,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v121,v163,v1,v2,v3,v4] .nil .nil)))) (.node [v0,v849,v1,v2,v3,v4,v5] (.node [v0,v270,v1,v2,v3,v4,v5] (.node [v0,v372,v1,v2,v3,v4,v5] (.node [v0,v370,v1,v2,v3,v4,v5] (.node [v0,v121,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v369,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v850,v1,v2,v3,v4,v5] (.node [v0,v373,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v374,v1,v2,v3,v4,v5] .nil .nil))) (.node [v0,v379,v1,v2,v3,v4,v5] (.node [v0,v163,v1,v2,v3,v4,v128] (.node [v0,v163,v1,v2,v3,v4,v5] (.node [v0,v851,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v272,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v852,v1,v2,v3,v4,v5] (.node [v0,v853,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v77,v11,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rllrl : everyKey (rowOK 5 tree_5) tree_6rllrl = true := by decide +kernel
def tree_6rllrr : BinaryTree (List W) := (.node [v0,v854,v1,v2,v3,v4,v5] (.node [v0,v377,v1,v2,v3,v4,v5] (.node [v0,v378,v1,v2,v3,v4,v5] (.node [v0,v77,v175,v3,v4,v5] (.node [v0,v77,v2,v175,v3,v4,v5] (.node [v0,v77,v1,v175,v3,v4,v5] .nil .nil) .nil) (.node [v0,v855,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v856,v1,v2,v3,v4,v5] (.node [v0,v857,v1,v2,v3,v4,v5] (.node [v0,v858,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v859,v1,v2,v3,v4,v5] .nil .nil))) (.node [v0,v160,v1,v2,v3,v4,v5] (.node [v0,v860,v1,v2,v3,v4,v5] (.node [v0,v380,v1,v2,v3,v4,v5] (.node [v0,v861,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v862,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v253,v1,v2,v3,v4,v5] (.node [v0,v160,v1,v2,v3,v4,v127] .nil .nil) (.node [v0,v381,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v0,v44,v1,v2,v3,v4,v5] (.node [v0,v863,v1,v2,v3,v4,v5] (.node [v0,v152,v1,v2,v3,v4,v123] (.node [v0,v152,v1,v2,v3,v4,v5] (.node [v0,v864,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v232,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v56,v1,v2,v3,v4,v5] (.node [v0,v186,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v49,v1,v2,v3,v4,v5] .nil .nil))) (.node [v0,v384,v1,v2,v3,v4,v5] (.node [v0,v382,v1,v2,v3,v4,v5] (.node [v0,v168,v1,v2,v3,v4,v130] (.node [v0,v168,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v65,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v385,v1,v2,v3,v4,v5] (.node [v0,v383,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v376,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rllrr : everyKey (rowOK 5 tree_5) tree_6rllrr = true := by decide +kernel
def tree_6rllr : BinaryTree (List W) := .node [v0,v77,v1,v2,v3,v4,v5] tree_6rllrl tree_6rllrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rllr : everyKey (rowOK 5 tree_5) tree_6rllr = true := by
  change (_ && everyKey _ tree_6rllrl && everyKey _ tree_6rllrr) = true
  rw [ok_tree_6rllrl, ok_tree_6rllrr]
  decide +kernel
def tree_6rll : BinaryTree (List W) := .node [v0,v119,v1,v2,v3,v4,v5] tree_6rlll tree_6rllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rll : everyKey (rowOK 5 tree_5) tree_6rll = true := by
  change (_ && everyKey _ tree_6rlll && everyKey _ tree_6rllr) = true
  rw [ok_tree_6rlll, ok_tree_6rllr]
  decide +kernel
def tree_6rlrll : BinaryTree (List W) := (.node [v0,v865,v1,v2,v3,v4,v5] (.node [v0,v866,v1,v2,v3,v4,v5] (.node [v0,v867,v1,v2,v3,v4,v5] (.node [v0,v868,v1,v2,v3,v4,v5] (.node [v0,v869,v1,v2,v3,v4,v5] (.node [v0,v303,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v870,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v871,v1,v2,v3,v4,v5] (.node [v0,v872,v1,v2,v3,v4,v5] (.node [v0,v389,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v873,v1,v2,v3,v4,v5] .nil .nil))) (.node [v0,v11,v2,v3,v174,v4,v5] (.node [v0,v11,v1,v2,v3,v4,v5] (.node [v0,v11,v1,v2,v27,v4,v5] (.node [v0,v11,v10,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v11,v1,v2,v174,v4,v5] .nil .nil)) (.node [v0,v874,v1,v2,v3,v4,v5] (.node [v0,v11,v2,v174,v4,v5] .nil .nil) (.node [v0,v388,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v0,v10,v1,v2,v3,v4,v5] (.node [v0,v875,v1,v2,v3,v4,v5] (.node [v0,v876,v1,v2,v3,v4,v5] (.node [v0,v877,v1,v2,v3,v4,v5] (.node [v0,v878,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v879,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v880,v1,v2,v3,v4,v5] (.node [v0,v881,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v10,v1,v2,v27,v3,v5] .nil .nil))) (.node [v0,v242,v1,v2,v3,v4,v5] (.node [v0,v10,v2,v3,v4,v114,v5] (.node [v0,v10,v1,v2,v3,v114,v5] (.node [v0,v10,v1,v2,v3,v4,v15] .nil .nil) .nil) (.node [v0,v10,v2,v3,v114,v5] .nil .nil)) (.node [v0,v241,v1,v2,v3,v4,v5] (.node [v0,v302,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v882,v1,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlrll : everyKey (rowOK 5 tree_5) tree_6rlrll = true := by decide +kernel
def tree_6rlrlr : BinaryTree (List W) := (.node [v0,v482,v1,v2,v3,v4,v5] (.node [v0,v311,v2,v3,v4,v314] (.node [v0,v26,v2,v3,v4,v179,v5] (.node [v0,v883,v1,v2,v3,v4,v5] (.node [v0,v304,v1,v2,v3,v4,v5] (.node [v0,v670,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v26,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v311,v1,v2,v3,v4,v314] (.node [v0,v311,v1,v2,v3,v4,v5] (.node [v0,v26,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v311,v2,v3,v4,v5,v314] .nil .nil))) (.node [v0,v884,v1,v2,v3,v4,v5] (.node [v0,v885,v1,v2,v3,v4,v5] (.node [v0,v886,v1,v2,v3,v4,v5] (.node [v0,v887,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v888,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v143,v1,v2,v3,v4,v5] (.node [v0,v889,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v890,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v0,v1,v891,v2,v3,v4,v5] (.node [v0,v1,v387,v2,v3,v4,v5] (.node [v0,v58,v2,v3,v4,v5,v176] (.node [v0,v58,v2,v3,v4,v5] (.node [v0,v58,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v1,v390,v2,v3,v4,v5] (.node [v0,v1,v391,v2,v3,v4,v5] .nil .nil) (.node [v0,v1,v892,v2,v3,v4,v5] .nil .nil))) (.node [v0,v1,v893,v2,v3,v4,v5] (.node [v0,v1,v93,v2,v3,v4,v5] (.node [v0,v1,v894,v2,v3,v4,v5] (.node [v0,v1,v895,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v233,v2,v3,v4,v5] .nil .nil)) (.node [v0,v1,v235,v2,v3,v4,v5] (.node [v0,v1,v896,v2,v3,v4,v5] .nil .nil) (.node [v0,v1,v897,v2,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlrlr : everyKey (rowOK 5 tree_5) tree_6rlrlr = true := by decide +kernel
def tree_6rlrl : BinaryTree (List W) := .node [v0,v898,v1,v2,v3,v4,v5] tree_6rlrll tree_6rlrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlrl : everyKey (rowOK 5 tree_5) tree_6rlrl = true := by
  change (_ && everyKey _ tree_6rlrll && everyKey _ tree_6rlrlr) = true
  rw [ok_tree_6rlrll, ok_tree_6rlrlr]
  decide +kernel
def tree_6rlrrl : BinaryTree (List W) := (.node [v0,v1,v94,v2,v4,v5,v176] (.node [v0,v1,v899,v2,v3,v4,v5] (.node [v0,v1,v900,v2,v3,v4,v5] (.node [v0,v1,v901,v2,v3,v4,v5] (.node [v0,v1,v902,v2,v3,v4,v5] (.node [v0,v1,v256,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v255,v2,v3,v4,v5] .nil .nil)) (.node [v0,v1,v393,v2,v3,v4,v5] (.node [v0,v1,v903,v2,v3,v4,v5] (.node [v0,v1,v386,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v904,v2,v3,v4,v5] .nil .nil))) (.node [v0,v1,v905,v2,v3,v4,v5] (.node [v0,v1,v906,v2,v3,v4,v5] (.node [v0,v1,v274,v2,v3,v4,v5] (.node [v0,v1,v907,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v908,v2,v3,v4,v5] .nil .nil)) (.node [v0,v1,v909,v2,v3,v4,v5] (.node [v0,v1,v910,v2,v3,v4,v5] .nil .nil) (.node [v0,v1,v94,v2,v3,v4,v5] .nil .nil)))) (.node [v0,v1,v911,v2,v3,v4,v5] (.node [v0,v1,v912,v2,v3,v4,v5] (.node [v0,v1,v913,v2,v3,v4,v5] (.node [v0,v1,v94,v4,v5,v176] (.node [v0,v1,v94,v3,v4,v5,v176] .nil .nil) .nil) (.node [v0,v1,v914,v2,v3,v4,v5] .nil .nil)) (.node [v0,v1,v915,v2,v3,v4,v5] (.node [v0,v1,v916,v2,v3,v4,v5] .nil .nil) (.node [v0,v1,v917,v2,v3,v4,v5] .nil .nil))) (.node [v0,v1,v177,v2,v3,v4,v5] (.node [v0,v1,v918,v2,v3,v4,v5] (.node [v0,v1,v919,v2,v3,v4,v5] (.node [v0,v1,v920,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v177,v2,v27,v3,v5] .nil .nil)) (.node [v0,v1,v177,v3,v4,v178,v5] (.node [v0,v1,v177,v2,v3,v178,v5] .nil .nil) (.node [v0,v1,v177,v3,v178,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlrrl : everyKey (rowOK 5 tree_5) tree_6rlrrl = true := by decide +kernel
def tree_6rlrrr : BinaryTree (List W) := (.node [v0,v1,v392,v2,v3,v4,v5] (.node [v0,v1,v277,v2,v261,v3,v4] (.node [v0,v1,v921,v2,v3,v4,v5] (.node [v0,v1,v922,v2,v3,v4,v5] (.node [v0,v1,v923,v2,v3,v4,v5] (.node [v0,v1,v924,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v925,v2,v3,v4,v5] .nil .nil)) (.node [v0,v1,v926,v2,v3,v4,v5] (.node [v0,v1,v927,v2,v3,v4,v5] .nil .nil) (.node [v0,v1,v928,v2,v3,v4,v5] .nil .nil))) (.node [v0,v1,v929,v2,v3,v4,v5] (.node [v0,v1,v277,v3,v4,v5,v278] (.node [v0,v1,v277,v2,v3,v4,v278] (.node [v0,v1,v277,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v277,v3,v4,v278] .nil .nil)) (.node [v0,v1,v930,v2,v3,v4,v5] (.node [v0,v1,v931,v2,v3,v4,v5] .nil .nil) (.node [v0,v1,v932,v2,v3,v4,v5] .nil .nil)))) (.node [v0,v1,v2,v933,v3,v4,v5] (.node [v0,v1,v38,v2,v3,v4,v5] (.node [v0,v1,v934,v2,v3,v4,v5] (.node [v0,v1,v935,v2,v3,v4,v5] (.node [v0,v1,v92,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v936,v2,v3,v4,v5] .nil .nil)) (.node [v0,v1,v38,v3,v4,v5,v164] (.node [v0,v1,v38,v3,v4,v5] .nil .nil) (.node [v0,v1,v2,v2,v3,v4,v5] .nil .nil))) (.node [v0,v1,v2,v937,v3,v4,v5] (.node [v0,v1,v2,v938,v3,v4,v5] (.node [v0,v1,v2,v939,v3,v4,v5] (.node [v0,v1,v2,v940,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v144,v3,v4,v5] .nil .nil)) (.node [v0,v1,v2,v209,v3,v4,v5] (.node [v0,v1,v2,v941,v3,v4,v5] .nil .nil) (.node [v0,v1,v2,v942,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlrrr : everyKey (rowOK 5 tree_5) tree_6rlrrr = true := by decide +kernel
def tree_6rlrr : BinaryTree (List W) := .node [v0,v1,v943,v2,v3,v4,v5] tree_6rlrrl tree_6rlrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlrr : everyKey (rowOK 5 tree_5) tree_6rlrr = true := by
  change (_ && everyKey _ tree_6rlrrl && everyKey _ tree_6rlrrr) = true
  rw [ok_tree_6rlrrl, ok_tree_6rlrrr]
  decide +kernel
def tree_6rlr : BinaryTree (List W) := .node [v0,v1,v944,v2,v3,v4,v5] tree_6rlrl tree_6rlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rlr : everyKey (rowOK 5 tree_5) tree_6rlr = true := by
  change (_ && everyKey _ tree_6rlrl && everyKey _ tree_6rlrr) = true
  rw [ok_tree_6rlrl, ok_tree_6rlrr]
  decide +kernel
def tree_6rl : BinaryTree (List W) := .node [v0,v187,v1,v2,v3,v4,v5] tree_6rll tree_6rlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rl : everyKey (rowOK 5 tree_5) tree_6rl = true := by
  change (_ && everyKey _ tree_6rll && everyKey _ tree_6rlr) = true
  rw [ok_tree_6rll, ok_tree_6rlr]
  decide +kernel
def tree_6rrlll : BinaryTree (List W) := (.node [v0,v1,v2,v945,v3,v4,v5] (.node [v0,v1,v2,v285,v3,v4,v5] (.node [v0,v1,v2,v946,v3,v4,v5] (.node [v0,v1,v2,v236,v3,v4,v5] (.node [v0,v1,v2,v947,v3,v4,v5] (.node [v0,v1,v2,v948,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v949,v3,v4,v5] .nil .nil)) (.node [v0,v1,v2,v950,v3,v4,v5] (.node [v0,v1,v2,v951,v3,v4,v5] (.node [v0,v1,v2,v952,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v953,v3,v4,v5] .nil .nil))) (.node [v0,v1,v2,v954,v3,v4,v5] (.node [v0,v1,v2,v955,v3,v4,v5] (.node [v0,v1,v2,v956,v3,v4,v5] (.node [v0,v1,v2,v957,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v649,v3,v4,v5] .nil .nil)) (.node [v0,v1,v2,v958,v3,v4,v5] (.node [v0,v1,v2,v648,v3,v4,v5] .nil .nil) (.node [v0,v1,v2,v959,v3,v4,v5] .nil .nil)))) (.node [v0,v1,v2,v126,v3,v4] (.node [v0,v1,v2,v960,v3,v4,v5] (.node [v0,v1,v2,v961,v3,v4,v5] (.node [v0,v1,v2,v962,v3,v4,v5] (.node [v0,v1,v2,v963,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v964,v3,v4,v5] .nil .nil)) (.node [v0,v1,v2,v965,v3,v4,v5] (.node [v0,v1,v2,v966,v3,v4,v5] .nil .nil) (.node [v0,v1,v2,v126,v167,v3,v4] .nil .nil))) (.node [v0,v1,v2,v290,v3,v4,v5] (.node [v0,v1,v2,v287,v3,v4,v5] (.node [v0,v1,v2,v404,v3,v4,v5] (.node [v0,v1,v2,v126,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v289,v3,v4,v5] .nil .nil)) (.node [v0,v1,v2,v967,v3,v4,v5] (.node [v0,v1,v2,v167,v3,v4,v5] .nil .nil) (.node [v0,v1,v2,v968,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrlll : everyKey (rowOK 5 tree_5) tree_6rrlll = true := by decide +kernel
def tree_6rrllr : BinaryTree (List W) := (.node [v0,v1,v2,v969,v3,v4,v5] (.node [v0,v1,v2,v27,v3,v4,v5] (.node [v0,v1,v2,v970,v3,v4,v5] (.node [v0,v1,v2,v971,v3,v4,v5] (.node [v0,v1,v2,v972,v3,v4,v5] (.node [v0,v1,v2,v973,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v974,v3,v4,v5] .nil .nil)) (.node [v0,v1,v2,v175,v3,v4,v5] (.node [v0,v1,v2,v469,v3,v4,v5] (.node [v0,v1,v2,v78,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v975,v3,v4,v5] .nil .nil))) (.node [v0,v1,v2,v976,v3,v4,v5] (.node [v0,v1,v2,v27,v179,v5] (.node [v0,v1,v2,v27,v4,v179,v5] (.node [v0,v1,v2,v27,v3,v179,v5] .nil .nil) .nil) (.node [v0,v1,v2,v977,v3,v4,v5] .nil .nil)) (.node [v0,v1,v2,v978,v3,v4,v5] (.node [v0,v1,v2,v979,v3,v4,v5] .nil .nil) (.node [v0,v1,v2,v980,v3,v4,v5] .nil .nil)))) (.node [v0,v1,v2,v261,v4,v375] (.node [v0,v1,v2,v981,v3,v4,v5] (.node [v0,v1,v2,v8,v4,v114,v5] (.node [v0,v1,v2,v8,v3,v4,v5] (.node [v0,v1,v2,v982,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v8,v4,v5] .nil .nil)) (.node [v0,v1,v2,v261,v3,v4,v375] (.node [v0,v1,v2,v261,v3,v4,v5] .nil .nil) (.node [v0,v1,v2,v261,v4,v5,v375] .nil .nil))) (.node [v0,v1,v2,v394,v3,v4,v5] (.node [v0,v1,v2,v983,v3,v4,v5] (.node [v0,v1,v2,v984,v3,v4,v5] (.node [v0,v1,v2,v985,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v986,v3,v4,v5] .nil .nil)) (.node [v0,v1,v2,v987,v3,v4,v5] (.node [v0,v1,v2,v89,v3,v4,v5] .nil .nil) (.node [v0,v1,v2,v988,v3,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrllr : everyKey (rowOK 5 tree_5) tree_6rrllr = true := by decide +kernel
def tree_6rrll : BinaryTree (List W) := .node [v0,v1,v2,v989,v3,v4,v5] tree_6rrlll tree_6rrllr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrll : everyKey (rowOK 5 tree_5) tree_6rrll = true := by
  change (_ && everyKey _ tree_6rrlll && everyKey _ tree_6rrllr) = true
  rw [ok_tree_6rrlll, ok_tree_6rrllr]
  decide +kernel
def tree_6rrlrl : BinaryTree (List W) := (.node [v0,v1,v2,v3,v298,v4,v5] (.node [v0,v1,v2,v3,v990,v4,v5] (.node [v0,v1,v2,v3,v991,v4,v5] (.node [v0,v1,v2,v17,v4,v5,v164] (.node [v0,v1,v2,v17,v4,v5] (.node [v0,v1,v2,v17,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v3,v4,v5] .nil .nil)) (.node [v0,v1,v2,v3,v992,v4,v5] (.node [v0,v1,v2,v3,v993,v4,v5] (.node [v0,v1,v2,v3,v994,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v149,v4,v5] .nil .nil))) (.node [v0,v1,v2,v3,v995,v4,v5] (.node [v0,v1,v2,v3,v239,v4,v5] (.node [v0,v1,v2,v3,v217,v4,v5] (.node [v0,v1,v2,v3,v996,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v997,v4,v5] .nil .nil)) (.node [v0,v1,v2,v3,v998,v4,v5] (.node [v0,v1,v2,v3,v238,v4,v5] .nil .nil) (.node [v0,v1,v2,v3,v999,v4,v5] .nil .nil)))) (.node [v0,v1,v2,v3,v1000,v4,v5] (.node [v0,v1,v2,v3,v1001,v4,v5] (.node [v0,v1,v2,v3,v1002,v4,v5] (.node [v0,v1,v2,v3,v299,v4,v5] (.node [v0,v1,v2,v3,v1003,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v1004,v4,v5] .nil .nil)) (.node [v0,v1,v2,v3,v650,v4,v5] (.node [v0,v1,v2,v3,v1005,v4,v5] .nil .nil) (.node [v0,v1,v2,v3,v651,v4,v5] .nil .nil))) (.node [v0,v1,v2,v3,v1006,v4,v5] (.node [v0,v1,v2,v3,v1007,v4,v5] (.node [v0,v1,v2,v3,v1008,v4,v5] (.node [v0,v1,v2,v3,v1009,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v1010,v4,v5] .nil .nil)) (.node [v0,v1,v2,v3,v124,v4] (.node [v0,v1,v2,v3,v124,v169,v4] .nil .nil) (.node [v0,v1,v2,v3,v124,v4,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrlrl : everyKey (rowOK 5 tree_5) tree_6rrlrl = true := by decide +kernel
def tree_6rrlrr : BinaryTree (List W) := (.node [v0,v1,v2,v3,v250,v251] (.node [v0,v1,v2,v3,v1011,v4,v5] (.node [v0,v1,v2,v3,v28,v174,v5] (.node [v0,v1,v2,v3,v329,v4,v5] (.node [v0,v1,v2,v3,v328,v4,v5] (.node [v0,v1,v2,v3,v327,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v169,v4,v5] .nil .nil)) (.node [v0,v1,v2,v3,v474,v4,v5] (.node [v0,v1,v2,v3,v28,v5] (.node [v0,v1,v2,v3,v28,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v473,v4,v5] .nil .nil))) (.node [v0,v1,v2,v3,v174,v4,v5] (.node [v0,v1,v2,v3,v80,v4,v5] (.node [v0,v1,v2,v3,v1012,v4,v5] (.node [v0,v1,v2,v3,v1013,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v475,v4,v5] .nil .nil)) (.node [v0,v1,v2,v3,v250,v4,v251] (.node [v0,v1,v2,v3,v250,v4,v5] .nil .nil) (.node [v0,v1,v2,v3,v250,v5,v251] .nil .nil)))) (.node [v0,v1,v2,v3,v46,v4,v5] (.node [v0,v1,v2,v3,v96,v4,v5] (.node [v0,v1,v2,v3,v1014,v4,v5] (.node [v0,v1,v2,v3,v1015,v4,v5] (.node [v0,v1,v2,v3,v1016,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v396,v4,v5] .nil .nil)) (.node [v0,v1,v2,v3,v1017,v4,v5] (.node [v0,v1,v2,v3,v95,v4,v5] .nil .nil) (.node [v0,v1,v2,v3,v1018,v4,v5] .nil .nil))) (.node [v0,v1,v2,v3,v60,v5,v176] (.node [v0,v1,v2,v3,v60,v4,v5] (.node [v0,v1,v2,v3,v46,v5,v164] (.node [v0,v1,v2,v3,v46,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v60,v5] .nil .nil)) (.node [v0,v1,v2,v3,v4,v150,v5] (.node [v0,v1,v2,v3,v4,v4,v5] .nil .nil) (.node [v0,v1,v2,v3,v4,v1019,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrlrr : everyKey (rowOK 5 tree_5) tree_6rrlrr = true := by decide +kernel
def tree_6rrlr : BinaryTree (List W) := .node [v0,v1,v2,v3,v395,v4,v5] tree_6rrlrl tree_6rrlrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrlr : everyKey (rowOK 5 tree_5) tree_6rrlr = true := by
  change (_ && everyKey _ tree_6rrlrl && everyKey _ tree_6rrlrr) = true
  rw [ok_tree_6rrlrl, ok_tree_6rrlrr]
  decide +kernel
def tree_6rrl : BinaryTree (List W) := .node [v0,v1,v2,v1020,v3,v4,v5] tree_6rrll tree_6rrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrl : everyKey (rowOK 5 tree_5) tree_6rrl = true := by
  change (_ && everyKey _ tree_6rrll && everyKey _ tree_6rrlr) = true
  rw [ok_tree_6rrll, ok_tree_6rrlr]
  decide +kernel
def tree_6rrrll : BinaryTree (List W) := (.node [v0,v1,v2,v3,v4,v1021,v5] (.node [v0,v1,v2,v3,v4,v1022,v5] (.node [v0,v1,v2,v3,v4,v1023,v5] (.node [v0,v1,v2,v3,v4,v1024,v5] (.node [v0,v1,v2,v3,v4,v258,v5] (.node [v0,v1,v2,v3,v4,v1025,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1026,v5] .nil .nil)) (.node [v0,v1,v2,v3,v4,v1027,v5] (.node [v0,v1,v2,v3,v4,v1028,v5] (.node [v0,v1,v2,v3,v4,v1029,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1030,v5] .nil .nil))) (.node [v0,v1,v2,v3,v4,v1031,v5] (.node [v0,v1,v2,v3,v4,v301,v5] (.node [v0,v1,v2,v3,v4,v1032,v5] (.node [v0,v1,v2,v3,v4,v1033,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1034,v5] .nil .nil)) (.node [v0,v1,v2,v3,v4,v1035,v5] (.node [v0,v1,v2,v3,v4,v1036,v5] .nil .nil) (.node [v0,v1,v2,v3,v4,v1037,v5] .nil .nil)))) (.node [v0,v1,v2,v3,v4,v652,v5] (.node [v0,v1,v2,v3,v4,v112,v5] (.node [v0,v1,v2,v3,v4,v102,v5] (.node [v0,v1,v2,v3,v4,v102,v170] (.node [v0,v1,v2,v3,v4,v102] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v398,v5] .nil .nil)) (.node [v0,v1,v2,v3,v4,v170,v5] (.node [v0,v1,v2,v3,v4,v14,v5] .nil .nil) (.node [v0,v1,v2,v3,v4,v1038,v5] .nil .nil))) (.node [v0,v1,v2,v3,v4,v476,v5] (.node [v0,v1,v2,v3,v4,v1039,v5] (.node [v0,v1,v2,v3,v4,v1040,v5] (.node [v0,v1,v2,v3,v4,v1041,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1042,v5] .nil .nil)) (.node [v0,v1,v2,v3,v4,v1043,v5] (.node [v0,v1,v2,v3,v4,v1044,v5] .nil .nil) (.node [v0,v1,v2,v3,v4,v1045,v5] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrrll : everyKey (rowOK 5 tree_5) tree_6rrrll = true := by decide +kernel
def tree_6rrrlr : BinaryTree (List W) := (.node [v0,v1,v2,v3,v4,v53,v176] (.node [v0,v1,v2,v3,v4,v1046,v5] (.node [v0,v1,v2,v3,v4,v1047,v5] (.node [v0,v1,v2,v3,v4,v1048,v5] (.node [v0,v1,v2,v3,v4,v1049,v5] (.node [v0,v1,v2,v3,v4,v114,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1050,v5] .nil .nil)) (.node [v0,v1,v2,v3,v4,v1051,v5] (.node [v0,v1,v2,v3,v4,v178,v5] (.node [v0,v1,v2,v3,v4,v494,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v1052,v5] .nil .nil))) (.node [v0,v1,v2,v3,v4,v131,v5] (.node [v0,v1,v2,v3,v4,v1053,v5] (.node [v0,v1,v2,v3,v4,v179,v5] (.node [v0,v1,v2,v3,v4,v512,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v131] .nil .nil)) (.node [v0,v1,v2,v3,v4,v53] (.node [v0,v1,v2,v3,v4,v131,v164] .nil .nil) (.node [v0,v1,v2,v3,v4,v53,v5] .nil .nil)))) (.node [v0,v1,v2,v3,v4,v5,v1054] (.node [v0,v1,v2,v3,v4,v5,v1055] (.node [v0,v1,v2,v3,v4,v5,v1056] (.node [v0,v1,v2,v3,v4,v5,v5] (.node [v0,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v1057] .nil .nil)) (.node [v0,v1,v2,v3,v4,v5,v1058] (.node [v0,v1,v2,v3,v4,v5,v1059] .nil .nil) (.node [v0,v1,v2,v3,v4,v5,v1060] .nil .nil))) (.node [v0,v1,v2,v3,v4,v5,v1061] (.node [v0,v1,v2,v3,v4,v5,v1062] (.node [v0,v1,v2,v3,v4,v5,v1063] (.node [v0,v1,v2,v3,v4,v5,v1064] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v1065] .nil .nil)) (.node [v0,v1,v2,v3,v4,v5,v1066] (.node [v0,v1,v2,v3,v4,v5,v1067] .nil .nil) (.node [v0,v1,v2,v3,v4,v5,v1068] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrrlr : everyKey (rowOK 5 tree_5) tree_6rrrlr = true := by decide +kernel
def tree_6rrrl : BinaryTree (List W) := .node [v0,v1,v2,v3,v4,v13,v5] tree_6rrrll tree_6rrrlr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrrl : everyKey (rowOK 5 tree_5) tree_6rrrl = true := by
  change (_ && everyKey _ tree_6rrrll && everyKey _ tree_6rrrlr) = true
  rw [ok_tree_6rrrll, ok_tree_6rrrlr]
  decide +kernel
def tree_6rrrrl : BinaryTree (List W) := (.node [v0,v1,v2,v3,v4,v5,v278] (.node [v0,v1,v2,v3,v4,v5,v123] (.node [v0,v1,v2,v3,v4,v5,v401] (.node [v0,v1,v2,v3,v4,v5,v397] (.node [v0,v1,v2,v3,v4,v5,v400] (.node [v0,v1,v2,v3,v4,v5,v399] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v402] .nil .nil)) (.node [v0,v1,v2,v3,v4,v5,v1069] (.node [v0,v1,v2,v3,v4,v5,v128] (.node [v0,v1,v2,v3,v4,v5,v403] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v127] .nil .nil))) (.node [v0,v1,v2,v3,v4,v5,v314] (.node [v0,v1,v2,v3,v4,v5,v15] (.node [v0,v1,v2,v3,v4,v5,v1070] (.node [v0,v1,v2,v3,v4,v5,v130] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v116] .nil .nil)) (.node [v0,v1,v2,v3,v4,v5,v1071] (.node [v0,v1,v2,v3,v4,v5,v1072] .nil .nil) (.node [v0,v1,v2,v3,v4,v5,v495] .nil .nil)))) (.node [v0,v1,v2,v3,v4,v5,v176] (.node [v0,v1,v2,v3,v4,v5,v1073] (.node [v0,v1,v2,v3,v4,v5,v518] (.node [v0,v1,v2,v3,v4,v5,v1074] (.node [v0,v1,v2,v3,v4,v5,v1075] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v375] .nil .nil)) (.node [v0,v1,v2,v3,v4,v5,v1076] (.node [v0,v1,v2,v3,v4,v5,v251] .nil .nil) (.node [v0,v1,v2,v3,v4,v5,v164] .nil .nil))) (.node [v0,v1,v2,v3,v4,v5,v1077] (.node [v0,v1,v2,v3,v4,v5,v1078] (.node [v0,v1,v2,v3,v4,v5,v1079] (.node [v0,v1,v2,v3,v4,v5,v1080] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v1081] .nil .nil)) (.node [v0,v1,v2,v3,v4,v5,v1082] (.node [v0,v1,v2,v3,v4,v5,v1083] .nil .nil) (.node [v0,v1,v2,v3,v4,v5,v1084] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrrrl : everyKey (rowOK 5 tree_5) tree_6rrrrl = true := by decide +kernel
def tree_6rrrrr : BinaryTree (List W) := (.node [v160,v186,v1,v2,v3,v4,v5] (.node [v0,v1,v2,v3,v4,v127] (.node [v0,v1,v2,v3,v4,v5,v1085] (.node [v0,v1,v2,v3,v4,v5,v1086] (.node [v0,v1,v2,v3,v4,v5,v1087] (.node [v0,v1,v2,v3,v4,v5,v1088] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v5,v1089] .nil .nil)) (.node [v0,v1,v2,v3,v4,v5,v1090] (.node [v0,v1,v2,v3,v4,v5,v451] .nil .nil) (.node [v0,v1,v2,v3,v4,v128] .nil .nil))) (.node [v68,v1,v2,v3,v4,v5] (.node [v0,v1,v2,v3,v4,v15] (.node [v0,v1,v2,v3,v4,v130] (.node [v0,v1,v2,v3,v4,v123] .nil .nil) .nil) (.node [v0,v1,v2,v3,v4,v314,v251] .nil .nil)) (.node [v163,v186,v1,v2,v3,v4,v5] (.node [v163,v160,v1,v2,v3,v4,v5] .nil .nil) (.node [v163,v1,v2,v167,v3,v4,v5] .nil .nil)))) (.node [v49,v1,v2,v3,v4,v5,v375] (.node [v186,v1,v2,v3,v4,v5,v164] (.node [v152,v1,v2,v3,v4,v170,v5] (.node [v152,v186,v1,v2,v3,v4,v5] (.node [v160,v1,v2,v3,v169,v4,v5] .nil .nil) .nil) (.node [v186,v1,v2,v3,v4,v5,v403] .nil .nil)) (.node [v56,v1,v2,v3,v4,v5,v278] (.node [v56,v1,v2,v3,v4,v5] .nil .nil) (.node [v49,v1,v2,v3,v4,v5] .nil .nil))) (.node [v65,v1,v2,v3,v4,v5,v176] (.node [v168,v1,v2,v3,v4,v5,v164] (.node [v44,v1,v2,v3,v4,v5,v251] (.node [v44,v1,v2,v3,v4,v5] .nil .nil) .nil) (.node [v65,v1,v2,v3,v4,v5] .nil .nil)) (.node [v1,v2,v3,v4,v14,v5] (.node [v10,v1,v2,v3,v4,v14,v5] .nil .nil) (.node [v1,v2,v3,v4,v170,v5,v164] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrrrr : everyKey (rowOK 5 tree_5) tree_6rrrrr = true := by decide +kernel
def tree_6rrrr : BinaryTree (List W) := .node [v0,v1,v2,v3,v4,v5,v1091] tree_6rrrrl tree_6rrrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrrr : everyKey (rowOK 5 tree_5) tree_6rrrr = true := by
  change (_ && everyKey _ tree_6rrrrl && everyKey _ tree_6rrrrr) = true
  rw [ok_tree_6rrrrl, ok_tree_6rrrrr]
  decide +kernel
def tree_6rrr : BinaryTree (List W) := .node [v0,v1,v2,v3,v4,v5,v1092] tree_6rrrl tree_6rrrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rrr : everyKey (rowOK 5 tree_5) tree_6rrr = true := by
  change (_ && everyKey _ tree_6rrrl && everyKey _ tree_6rrrr) = true
  rw [ok_tree_6rrrl, ok_tree_6rrrr]
  decide +kernel
def tree_6rr : BinaryTree (List W) := .node [v0,v1,v2,v3,v4,v1093,v5] tree_6rrl tree_6rrr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6rr : everyKey (rowOK 5 tree_5) tree_6rr = true := by
  change (_ && everyKey _ tree_6rrl && everyKey _ tree_6rrr) = true
  rw [ok_tree_6rrl, ok_tree_6rrr]
  decide +kernel
def tree_6r : BinaryTree (List W) := .node [v0,v1,v2,v1094,v3,v4,v5] tree_6rl tree_6rr
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6r : everyKey (rowOK 5 tree_5) tree_6r = true := by
  change (_ && everyKey _ tree_6rl && everyKey _ tree_6rr) = true
  rw [ok_tree_6rl, ok_tree_6rr]
  decide +kernel
def tree_6 : BinaryTree (List W) := .node [v9,v0,v168,v1,v2,v3,v4] tree_6l tree_6r
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_6 : everyKey (rowOK 5 tree_5) tree_6 = true := by
  change (_ && everyKey _ tree_6l && everyKey _ tree_6r) = true
  rw [ok_tree_6l, ok_tree_6r]
  decide +kernel
theorem closed_6 : Closed 6 tree_6 := closed_next 5 (by decide) tree_6 tree_5 closed_5 ok_tree_6
def tree_7l : BinaryTree (List W) := (.node [v180,v0,v1,v2,v3,v4,v5] (.node [v153,v0,v1,v2,v3,v4,v5] (.node [v207,v0,v1,v2,v3,v4,v5] (.node [v18,v0,v1,v2,v3,v4,v5] (.node [v18,v0,v1,v2,v3,v4] .nil .nil) (.node [v202,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v214,v0,v1,v2,v3,v4,v5] (.node [v205,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v151,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v159,v0,v1,v2,v3,v4,v5] (.node [v155,v0,v1,v2,v3,v4,v5] (.node [v145,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v219,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v156,v0,v1,v2,v3,v4,v5] (.node [v157,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v213,v0,v1,v2,v3,v4,v5] .nil .nil)))) (.node [v63,v0,v1,v2,v3,v4,v5] (.node [v146,v0,v1,v2,v3,v4,v5] (.node [v162,v0,v1,v2,v3,v4,v5] (.node [v51,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v165,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v181,v0,v1,v2,v3,v4,v5] (.node [v208,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v166,v0,v1,v2,v3,v4,v5] .nil .nil))) (.node [v61,v0,v1,v2,v3,v4,v5] (.node [v154,v0,v1,v2,v3,v4,v5] (.node [v158,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v203,v0,v1,v2,v3,v4,v5] .nil .nil)) (.node [v73,v0,v1,v2,v3,v4,v5] (.node [v70,v0,v1,v2,v3,v4,v5] .nil .nil) (.node [v9,v0,v1,v2,v3,v4] .nil .nil)))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_7l : everyKey (rowOK 6 tree_6) tree_7l = true := by decide +kernel
def tree_7r : BinaryTree (List W) := (.node [v0,v1,v2,v261,v3,v4,v5] (.node [v0,v10,v1,v2,v3,v4,v5] (.node [v0,v152,v1,v2,v3,v4,v5] (.node [v0,v77,v1,v2,v3,v4,v5] (.node [v0,v163,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v160,v1,v2,v3,v4,v5] .nil .nil)) (.node [v0,v168,v1,v2,v3,v4,v5] (.node [v0,v186,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v11,v1,v2,v3,v4,v5] .nil .nil))) (.node [v0,v1,v277,v2,v3,v4,v5] (.node [v0,v1,v94,v2,v3,v4,v5] (.node [v0,v311,v1,v2,v3,v4,v5] .nil .nil) (.node [v0,v1,v177,v2,v3,v4,v5] .nil .nil)) (.node [v0,v1,v2,v175,v3,v4,v5] (.node [v0,v1,v2,v167,v3,v4,v5] .nil .nil) (.node [v0,v1,v2,v27,v3,v4,v5] .nil .nil)))) (.node [v0,v1,v2,v3,v4,v5,v403] (.node [v0,v1,v2,v3,v4,v170,v5] (.node [v0,v1,v2,v3,v174,v4,v5] (.node [v0,v1,v2,v3,v169,v4,v5] .nil .nil) (.node [v0,v1,v2,v3,v250,v4,v5] .nil .nil)) (.node [v0,v1,v2,v3,v4,v178,v5] (.node [v0,v1,v2,v3,v4,v114,v5] .nil .nil) (.node [v0,v1,v2,v3,v4,v179,v5] .nil .nil))) (.node [v0,v1,v2,v3,v4,v5,v251] (.node [v0,v1,v2,v3,v4,v5,v278] (.node [v0,v1,v2,v3,v4,v5,v314] .nil .nil) (.node [v0,v1,v2,v3,v4,v5,v375] .nil .nil)) (.node [v0,v1,v2,v3,v4,v5,v176] (.node [v0,v1,v2,v3,v4,v5,v164] .nil .nil) .nil))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem ok_tree_7r : everyKey (rowOK 6 tree_6) tree_7r = true := by decide +kernel
def tree_7 : BinaryTree (List W) := .node [v9,v0,v1,v2,v3,v4,v5] tree_7l tree_7r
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
def gates6 : List Gate := [⟨.and, [0, 4]⟩, ⟨.or, [6, 1]⟩, ⟨.and, [0, 5]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [10, 2]⟩, ⟨.or, [10, 2]⟩, ⟨.and, [7, 12]⟩, ⟨.and, [13, 3]⟩, ⟨.or, [11, 14]⟩]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem upper6 : ∃ (gs : List Gate) (o : ℕ), (∀ g ∈ gs, (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2) ∧ gs.length = 10 ∧ ∀ x : Fin 6 → Bool, Circuit.eval ⟨gs,o⟩ (List.ofFn x) = Nat.testBit (4007717024 * 2 ^ 32 + 3972055040) (∑ i : Fin 6, if x i then 2^(i : ℕ) else 0) := by
  exact ⟨gates6, 15, by simp [gates6], rfl, by decide +kernel⟩

end PEqualNP.Outside.L_meta_85353

open PEqualNP.Outside.L_meta_85353 in
theorem PEqualNP.Outside.L_meta_85353 : (∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4007717024 * 2 ^ 32 + 3972055040) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4007717024 * 2 ^ 32 + 3972055040) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) := by
  intro s h
  obtain ⟨C, basis, size, computes⟩ := h
  obtain ⟨gates, output, mono, bound, correct⟩ :=
    replace (4007717024 * 2 ^ 32 + 3972055040) 10 ins6 nd6 rows6 rfl
      lower6 upper6 C.gates C.output basis computes
  exact ⟨⟨gates, output⟩, mono, bound.trans size, correct⟩
