import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_88511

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

abbrev W := BitVec 128

def ops (x y : W) : List W := [x &&& y, x ||| y, x &&& ~~~y, y &&& ~~~x]
def sep (x : W) : BitVec 64 := ((x >>> 64) ^^^ x).setWidth 64
def cuts (ws : List W) : BitVec 64 := ws.foldr (fun w v => sep w ||| v) 0
def goal : W := (-1 : BitVec 64) ++ (0 : BitVec 64)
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

def differs (i : Fin 64) (w : W) : Prop :=
  w.getLsbD (64+i.val) ≠ w.getLsbD i.val

theorem ops_differs (i : Fin 64) (a b : W) (z : W) (hz : z ∈ basicOps a b)
    (hd : differs i z) : differs i a ∨ differs i b := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  by_contra! fail
  obtain ⟨ha,hb⟩ := fail
  apply hd
  unfold differs at ha hb
  simp only [not_not] at ha hb
  have hi : 64+i.val < 128 := by omega
  have hi' : i.val < 128 := by omega
  rcases hz with rfl | rfl | rfl | rfl <;>
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, hi, hi', decide_true,
      Bool.true_and, ha, hb]

theorem cuts_spec (ws : List W) (i : Fin 64) :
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
  change (cuts ws)[j] = (BitVec.allOnes 64)[j]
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

def insertW (x : W) : List W → List W
  | [] => [x]
  | y :: ys => if x.toNat ≤ y.toNat then x :: y :: ys else y :: insertW x ys

def canon : List W → List W
  | [] => []
  | x :: xs => insertW x (canon xs)

theorem insertW_perm (x : W) : ∀ l : List W, (insertW x l).Perm (x :: l)
  | [] => List.Perm.refl _
  | y :: ys => by
    unfold insertW
    split
    · exact List.Perm.refl _
    · exact ((insertW_perm x ys).cons y).trans (List.Perm.swap _ _ _)

theorem canon_perm : ∀ l : List W, (canon l).Perm l
  | [] => List.Perm.refl _
  | x :: xs => (insertW_perm x (canon xs)).trans ((canon_perm xs).cons x)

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
    (pairs ws).any (fun (a, b, r) => dispatch extra (fun e l => optimized k e (canon l)) a b r)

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
          dispatch extra (fun e l => optimized k e (canon l)) a b r = true := by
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
        have hcn : (canon (z :: kept)).Perm (z :: kept) := canon_perm _
        apply dispatch_complete (k := k) (extra := extra) (fun e l => optimized k e (canon l)) hop hk (by omega) (by omega) (cuts_full hg hl)
        refine ih _ _ (hcn.nodup_iff.mpr hnd) ?_ (by rw [List.toFinset_eq_of_perm _ _ hcn]; exact hl)
        rw [hcn.length_eq]; simp; omega
      simp only [optimized, Bool.or_eq_true, List.any_eq_true]
      right
      rcases hm with direct | swap
      · exact ⟨(a, b, r), direct, go hp hs hz⟩
      · exact ⟨(b, a, r), swap, go (hp.trans (.swap _ _ _)) (by rw [hs, Finset.insert_comm]) (ops_swap a b ▸ hz)⟩

def search (n : ℕ) (inputs : List W) : Bool :=
  inputs.sublists.any fun ws =>
    decide (ws.length ≤ n+1) && (cuts ws == -1) && optimized n (n+1-ws.length) (canon ws)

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
  have hcn : (canon ws).Perm ws := canon_perm ws
  have hopt : optimized n (n+1-ws.length) (canon ws) = true :=
    optimized_complete hg n (canon ws) _ (hcn.nodup_iff.mpr hnd) (by rw [hcn.length_eq]; omega) (by rw [List.toFinset_eq_of_perm _ _ hcn]; exact hl')
  exact List.any_eq_true.mpr ⟨ws,List.mem_sublists.mpr (List.filter_sublist ..),
    by simp [sz, cuts_full hg hl', hopt]⟩

def kidsOf (extra : ℕ) (a b : W) (r : List W) (w : W) : List (ℕ × List W) :=
  let v := sep w ||| cuts r
  (if v == -1 then [(extra, canon (w :: r))] else []) ++
  (if extra != 0 && (v ||| sep a == -1) then [(extra - 1, canon (w :: a :: r))] else []) ++
  (if extra != 0 && (v ||| sep b == -1) then [(extra - 1, canon (w :: b :: r))] else []) ++
  (if extra ≥ 2 && (v ||| sep a ||| sep b == -1) then [(extra - 2, canon (w :: a :: b :: r))] else [])

def children (c : ℕ × List W) : List (ℕ × List W) :=
  (pairs c.2).flatMap fun p => (ops p.1 p.2.1).flatMap fun w => kidsOf c.1 p.1 p.2.1 p.2.2 w

def goalFree (ws : List W) : Bool := !(ws == [goal] || ws == [~~~goal])

theorem dispatch_false {extra k : ℕ} {a b : W} {r : List W}
    (h : ∀ w ∈ ops a b, ∀ c ∈ kidsOf extra a b r w, optimized k c.1 c.2 = false) :
    dispatch extra (fun e l => optimized k e (canon l)) a b r = false := by
  unfold dispatch
  rw [List.any_eq_false]
  intro w hw hcon
  have h1 := h w hw
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne] at hcon
  rcases hcon with (⟨hv, hn⟩ | ⟨hx, (⟨hv, hn⟩ | ⟨hv, hn⟩)⟩) | ⟨⟨hx, hv⟩, hn⟩
  · have := h1 (extra, canon (w :: r)) (by simp [kidsOf, hv])
    simp_all
  · have := h1 (extra - 1, canon (w :: a :: r)) (by simp [kidsOf, hv, hx])
    simp_all
  · have := h1 (extra - 1, canon (w :: b :: r)) (by simp [kidsOf, hv, hx])
    simp_all
  · have := h1 (extra - 2, canon (w :: a :: b :: r)) (by simp [kidsOf, hv, hx])
    simp_all

theorem opt_false {k e : ℕ} {ws : List W} (hg : goalFree ws = true)
    (h : ∀ c ∈ children (e, ws), optimized k c.1 c.2 = false) :
    optimized (k + 1) e ws = false := by
  unfold optimized
  rw [Bool.or_eq_false_iff]
  refine ⟨by simpa [goalFree] using hg, ?_⟩
  rw [List.any_eq_false]
  rintro ⟨a, b, r⟩ hx hcon
  have key := dispatch_false (extra := e) (k := k) (a := a) (b := b) (r := r)
    (fun w hw c hc => h c (List.mem_flatMap.mpr ⟨(a, b, r), hx, List.mem_flatMap.mpr ⟨w, hw, hc⟩⟩))
  simp_all

def FalseAt (k : ℕ) (L : List (ℕ × List W)) : Prop := ∀ c ∈ L, optimized k c.1 c.2 = false

theorem falseAt_expand {k : ℕ} {L : List (ℕ × List W)}
    (hg : ∀ c ∈ L, goalFree c.2 = true) (h : FalseAt k (L.flatMap children)) : FalseAt (k + 1) L := by
  intro c hc
  exact opt_false (hg c hc) (fun c' hc' => h c' (List.mem_flatMap.mpr ⟨c, hc, hc'⟩))

def expandN : ℕ → List (ℕ × List W) → List (ℕ × List W)
  | 0, L => L
  | d + 1, L => expandN d (L.flatMap children)

def allGoalFree : ℕ → List (ℕ × List W) → Bool
  | 0, _ => true
  | d + 1, L => L.all (fun c => goalFree c.2) && allGoalFree d (L.flatMap children)

theorem falseAt_expandN : ∀ (d : ℕ) {j : ℕ} {L : List (ℕ × List W)},
    allGoalFree d L = true → FalseAt j (expandN d L) → FalseAt (j + d) L
  | 0, _, _, _, h => h
  | d + 1, j, L, hg, h => by
    simp only [allGoalFree, Bool.and_eq_true, List.all_eq_true] at hg
    exact falseAt_expand hg.1 (falseAt_expandN d hg.2 h)

def level0 (n : ℕ) (inputs : List W) : List (ℕ × List W) :=
  (inputs.sublists.filter (fun ws => decide (ws.length ≤ n + 1) && (cuts ws == -1))).map
    (fun ws => (n + 1 - ws.length, canon ws))

theorem search_of_false {n : ℕ} {inputs : List W} (h : FalseAt n (level0 n inputs)) :
    search n inputs = false := by
  unfold search
  rw [List.any_eq_false]
  intro ws hws hcon
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcon
  obtain ⟨⟨hl, hc⟩, ho⟩ := hcon
  have hmem : (n + 1 - ws.length, canon ws) ∈ level0 n inputs := by
    simp only [level0, List.mem_map, List.mem_filter]
    exact ⟨ws, ⟨hws, by simp [hl, hc]⟩, rfl⟩
  have := h _ hmem
  simp_all

theorem search_false_of_chunks {n d j : ℕ} {inputs : List W} (hj : j + d = n)
    (hg : allGoalFree d (level0 n inputs) = true)
    (hl : FalseAt j (expandN d (level0 n inputs))) : search n inputs = false := by
  subst hj
  exact search_of_false (falseAt_expandN d hg hl)

def chunkOK (j : ℕ) (L : List (ℕ × List W)) : Bool := L.all fun c => !optimized j c.1 c.2

theorem falseAt_of_chunkOK {j : ℕ} {L : List (ℕ × List W)} (h : chunkOK j L = true) : FalseAt j L := by
  intro c hc
  have := List.all_eq_true.mp h c hc
  simpa using this

def hashW (acc : ℕ) (w : W) : ℕ := (acc * 31 + w.toNat) % 1000003

def hashS (nb : ℕ) (c : ℕ × List W) : ℕ := (c.2.foldl hashW c.1) % nb

def inB (bk : List (List (ℕ × List W))) (c : ℕ × List W) : Bool :=
  (bk.getD (hashS bk.length c) []).any fun x => decide (x = c)

theorem inB_mem {bk : List (List (ℕ × List W))} {c : ℕ × List W} (h : inB bk c = true) :
    c ∈ bk.flatten := by
  unfold inB at h
  rw [List.any_eq_true] at h
  obtain ⟨x, hx, hxc⟩ := h
  have hxc' : x = c := of_decide_eq_true hxc
  subst hxc'
  rw [List.mem_flatten]
  by_cases hi : hashS bk.length x < bk.length
  · exact ⟨bk.getD (hashS bk.length x) [], by simp [List.getD_eq_getElem?_getD, hi], hx⟩
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.mp hi)] at hx

def windowsF (j : ℕ) (L : List (List (ℕ × List W))) (a : ℕ) : List ℕ → Bool
  | [] => (L.drop a).isEmpty
  | s :: rest => chunkOK j ((L.drop a).take s).flatten && windowsF j L (a + s) rest

theorem falseAt_of_windowsF {j : ℕ} {L : List (List (ℕ × List W))} :
    ∀ (sizes : List ℕ) (a : ℕ), windowsF j L a sizes = true → FalseAt j (L.drop a).flatten
  | [], a, h => by
    intro c hc
    simp only [windowsF, List.isEmpty_iff] at h
    rw [h] at hc
    simp at hc
  | s :: rest, a, h => by
    simp only [windowsF, Bool.and_eq_true] at h
    have h1 := falseAt_of_chunkOK h.1
    have h2 := falseAt_of_windowsF rest (a + s) h.2
    intro c hc
    have split : L.drop a = (L.drop a).take s ++ L.drop (a + s) := by
      rw [← List.drop_drop, List.take_append_drop]
    rw [split, List.flatten_append] at hc
    rcases List.mem_append.mp hc with hc | hc
    · exact h1 c hc
    · exact h2 c hc

theorem windowsF_cons {j : ℕ} {L : List (List (ℕ × List W))} {a s : ℕ} {rest : List ℕ}
    (h1 : chunkOK j ((L.drop a).take s).flatten = true)
    (h2 : windowsF j L (a + s) rest = true) : windowsF j L a (s :: rest) = true := by
  simp [windowsF, h1, h2]

theorem windowsF_nil {j : ℕ} {L : List (List (ℕ × List W))} {a : ℕ} (h : (L.drop a).isEmpty = true) :
    windowsF j L a [] = true := h

theorem dispatch_mono {extra : ℕ} {n1 n2 : ℕ → List W → Bool} (a b : W) (r : List W)
    (h : ∀ e l, n2 e l = true → n1 e l = true) :
    dispatch extra n2 a b r = true → dispatch extra n1 a b r = true := by
  unfold dispatch
  simp only [List.any_eq_true]
  rintro ⟨w, hw, hx⟩
  refine ⟨w, hw, ?_⟩
  simp only [Bool.or_eq_true, Bool.and_eq_true] at hx ⊢
  rcases hx with (⟨hv, hn⟩ | ⟨hx1, (⟨hv, hn⟩ | ⟨hv, hn⟩)⟩) | ⟨⟨hx1, hv⟩, hn⟩
  · exact Or.inl (Or.inl ⟨hv, h _ _ hn⟩)
  · exact Or.inl (Or.inr ⟨hx1, Or.inl ⟨hv, h _ _ hn⟩⟩)
  · exact Or.inl (Or.inr ⟨hx1, Or.inr ⟨hv, h _ _ hn⟩⟩)
  · exact Or.inr ⟨⟨hx1, hv⟩, h _ _ hn⟩

def optB (S : ℕ × List W → Bool) : ℕ → ℕ → List W → Bool
  | 0, e, ws => S (e, ws)
  | k + 1, e, ws => (ws == [goal] || ws == [~~~goal]) ||
    (pairs ws).any (fun (a, b, r) => dispatch e (fun e' l => optB S k e' (canon l)) a b r)

theorem optB_sound (S : ℕ × List W → Bool) (J : ℕ)
    (hS : ∀ c, S c = false → optimized J c.1 c.2 = false) :
    ∀ (k e : ℕ) (ws : List W), optB S k e ws = false → optimized (J + k) e ws = false
  | 0, e, ws, h => hS (e, ws) h
  | k + 1, e, ws, h => by
    have ih := optB_sound S J hS k
    unfold optB at h
    rw [Bool.or_eq_false_iff] at h
    show optimized ((J + k) + 1) e ws = false
    unfold optimized
    rw [Bool.or_eq_false_iff]
    refine ⟨h.1, ?_⟩
    have h2 := h.2
    rw [List.any_eq_false] at h2 ⊢
    rintro ⟨a, b, r⟩ hp hcon
    apply h2 (a, b, r) hp
    refine dispatch_mono a b r ?_ hcon
    intro e' l hl
    by_contra hne
    have hf : optB S k e' (canon l) = false := by simpa using hne
    have := ih e' (canon l) hf
    simp_all

def chunkB (S : ℕ × List W → Bool) (d : ℕ) (L : List (ℕ × List W)) : Bool :=
  L.all fun c => !optB S d c.1 c.2

def windowsG (f : List (ℕ × List W) → Bool) (L : List (ℕ × List W)) (a : ℕ) : List ℕ → Bool
  | [] => (L.drop a).isEmpty
  | s :: rest => f ((L.drop a).take s) && windowsG f L (a + s) rest

theorem windowsG_sound {f : List (ℕ × List W) → Bool} {P : ℕ × List W → Prop}
    (hf : ∀ X, f X = true → ∀ c ∈ X, P c) {L : List (ℕ × List W)} :
    ∀ (sizes : List ℕ) (a : ℕ), windowsG f L a sizes = true → ∀ c ∈ L.drop a, P c
  | [], a, h => by
    intro c hc
    simp only [windowsG, List.isEmpty_iff] at h
    rw [h] at hc
    simp at hc
  | s :: rest, a, h => by
    simp only [windowsG, Bool.and_eq_true] at h
    have h1 := hf _ h.1
    have h2 := windowsG_sound hf rest (a + s) h.2
    intro c hc
    have split : L.drop a = (L.drop a).take s ++ L.drop (a + s) := by
      rw [← List.drop_drop, List.take_append_drop]
    rw [split] at hc
    rcases List.mem_append.mp hc with hc | hc
    · exact h1 c hc
    · exact h2 c hc

theorem windowsG_cons {f : List (ℕ × List W) → Bool} {L : List (ℕ × List W)} {a s : ℕ} {rest : List ℕ}
    (h1 : f ((L.drop a).take s) = true) (h2 : windowsG f L (a + s) rest = true) :
    windowsG f L a (s :: rest) = true := by
  simp [windowsG, h1, h2]

theorem windowsG_nil {f : List (ℕ × List W) → Bool} {L : List (ℕ × List W)} {a : ℕ}
    (h : (L.drop a).isEmpty = true) : windowsG f L a [] = true := h

theorem search_false_B {n dp J d : ℕ} {inputs : List W} {bk : List (List (ℕ × List W))} {sa sb : List ℕ}
    (hj : J + d + dp = n)
    (hg : allGoalFree dp (level0 n inputs) = true)
    (hB : windowsF J bk 0 sb = true)
    (hA : windowsG (chunkB (fun c => !inB bk c) d) (expandN dp (level0 n inputs)) 0 sa = true) :
    search n inputs = false := by
  have hBF : FalseAt J bk.flatten := by
    have := falseAt_of_windowsF sb 0 hB
    simpa using this
  have hS : ∀ c, (fun c => !inB bk c) c = false → optimized J c.1 c.2 = false := by
    intro c hc
    have hin : inB bk c = true := by simpa using hc
    exact hBF c (inB_mem hin)
  have hP : ∀ c ∈ (expandN dp (level0 n inputs)).drop 0, optB (fun c => !inB bk c) d c.1 c.2 = false := by
    refine windowsG_sound (P := fun c => optB (fun c => !inB bk c) d c.1 c.2 = false) ?_ sa 0 hA
    intro X hX c hc
    have := List.all_eq_true.mp hX c hc
    simpa using this
  have hF : FalseAt (J + d) (expandN dp (level0 n inputs)) := by
    intro c hc
    exact optB_sound _ J hS d c.1 c.2 (hP c (by simpa using hc))
  exact search_false_of_chunks (j := J + d) (d := dp) hj hg hF

theorem getD_mem_or_nil {α : Type} (l : List (List α)) (i : ℕ) :
    l.getD i [] ∈ l ∨ l.getD i [] = [] := by
  by_cases hi : i < l.length
  · left
    simp [List.getD_eq_getElem?_getD, hi]
  · right
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.mp hi)]

def inB2 (g nb : ℕ) (bk2 : List (List (List (ℕ × List W)))) (c : ℕ × List W) : Bool :=
  ((bk2.getD (hashS nb c / g) []).getD (hashS nb c % g) []).any fun x => decide (x = c)

theorem inB2_mem {g nb : ℕ} {bk2 : List (List (List (ℕ × List W)))} {c : ℕ × List W}
    (h : inB2 g nb bk2 c = true) : c ∈ bk2.flatten.flatten := by
  unfold inB2 at h
  rw [List.any_eq_true] at h
  obtain ⟨x, hx, hxc⟩ := h
  have hxc' : x = c := of_decide_eq_true hxc
  subst hxc'
  have hG := getD_mem_or_nil bk2 (hashS nb x / g)
  have hB := getD_mem_or_nil (bk2.getD (hashS nb x / g) []) (hashS nb x % g)
  rw [List.mem_flatten]
  rcases hB with hB | hB
  · rcases hG with hG | hG
    · exact ⟨_, List.mem_flatten.mpr ⟨_, hG, hB⟩, hx⟩
    · rw [hG] at hB
      simp at hB
  · rw [hB] at hx
    simp at hx

theorem search_false_B2 {n dp J d g nb : ℕ} {inputs : List W} {bk2 : List (List (List (ℕ × List W)))} {sa sb : List ℕ}
    (hj : J + d + dp = n)
    (hg : allGoalFree dp (level0 n inputs) = true)
    (hB : windowsF J bk2.flatten 0 sb = true)
    (hA : windowsG (chunkB (fun c => !inB2 g nb bk2 c) d) (expandN dp (level0 n inputs)) 0 sa = true) :
    search n inputs = false := by
  have hBF : FalseAt J bk2.flatten.flatten := by
    have := falseAt_of_windowsF sb 0 hB
    simpa using this
  have hS : ∀ c, (fun c => !inB2 g nb bk2 c) c = false → optimized J c.1 c.2 = false := by
    intro c hc
    have hin : inB2 g nb bk2 c = true := by simpa using hc
    exact hBF c (inB2_mem hin)
  have hP : ∀ c ∈ (expandN dp (level0 n inputs)).drop 0, optB (fun c => !inB2 g nb bk2 c) d c.1 c.2 = false := by
    refine windowsG_sound (P := fun c => optB (fun c => !inB2 g nb bk2 c) d c.1 c.2 = false) ?_ sa 0 hA
    intro X hX c hc
    have := List.all_eq_true.mp hX c hc
    simpa using this
  have hF : FalseAt (J + d) (expandN dp (level0 n inputs)) := by
    intro c hc
    exact optB_sound _ J hS d c.1 c.2 (hP c (by simpa using hc))
  exact search_false_of_chunks (j := J + d) (d := dp) hj hg hF

theorem search_false_C2 {n dp J d g1 nb1 g2 nb2 : ℕ} {inputs : List W}
    {bkA bkB : List (List (List (ℕ × List W)))} {sa sb sc : List ℕ}
    (hj : J + 1 + d + dp = n)
    (hg : allGoalFree dp (level0 n inputs) = true)
    (hC : windowsF J bkB.flatten 0 sc = true)
    (hB : windowsG (chunkB (fun c => !inB2 g2 nb2 bkB c) 1) bkA.flatten.flatten 0 sb = true)
    (hA : windowsG (chunkB (fun c => !inB2 g1 nb1 bkA c) d) (expandN dp (level0 n inputs)) 0 sa = true) :
    search n inputs = false := by
  have hCF : FalseAt J bkB.flatten.flatten := by
    have := falseAt_of_windowsF sc 0 hC
    simpa using this
  have hS2 : ∀ c, (fun c => !inB2 g2 nb2 bkB c) c = false → optimized J c.1 c.2 = false := by
    intro c hc
    have hin : inB2 g2 nb2 bkB c = true := by simpa using hc
    exact hCF c (inB2_mem hin)
  have hP2 : ∀ c ∈ bkA.flatten.flatten, optimized (J + 1) c.1 c.2 = false := by
    have h1 : ∀ c ∈ (bkA.flatten.flatten).drop 0, optB (fun c => !inB2 g2 nb2 bkB c) 1 c.1 c.2 = false := by
      refine windowsG_sound (P := fun c => optB (fun c => !inB2 g2 nb2 bkB c) 1 c.1 c.2 = false) ?_ sb 0 hB
      intro X hX c hc
      have := List.all_eq_true.mp hX c hc
      simpa using this
    intro c hc
    exact optB_sound _ J hS2 1 c.1 c.2 (h1 c (by simpa using hc))
  have hS1 : ∀ c, (fun c => !inB2 g1 nb1 bkA c) c = false → optimized (J + 1) c.1 c.2 = false := by
    intro c hc
    have hin : inB2 g1 nb1 bkA c = true := by simpa using hc
    exact hP2 c (inB2_mem hin)
  have hP : ∀ c ∈ (expandN dp (level0 n inputs)).drop 0, optB (fun c => !inB2 g1 nb1 bkA c) d c.1 c.2 = false := by
    refine windowsG_sound (P := fun c => optB (fun c => !inB2 g1 nb1 bkA c) d c.1 c.2 = false) ?_ sa 0 hA
    intro X hX c hc
    have := List.all_eq_true.mp hX c hc
    simpa using this
  have hF : FalseAt (J + 1 + d) (expandN dp (level0 n inputs)) := by
    intro c hc
    exact optB_sound _ (J + 1) hS1 d c.1 c.2 (hP c (by simpa using hc))
  exact search_false_of_chunks (j := J + 1 + d) (d := dp) hj hg hF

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
  · change reachable av (BitVec.allOnes 128 &&& y)
    rw [BitVec.allOnes_and]; exact .inl hy
  rcases hy with rfl|rfl|⟨b,hb,eb⟩
  · rw [show x &&& (0 : W) = 0 from BitVec.and_zero]; exact .inl const
  · change reachable av (x &&& BitVec.allOnes 128)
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

private def bit (k : Fin 128) (z : W) : Bool := z[k.val]
private def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private theorem read_bit (w : List W) (i : ℕ) (k : Fin 128) :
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
theorem action_spec (w : List W) (g : Gate) (hg : legal g) (k : Fin 128) :
    step (w.map (bit k)) g = (w ++ [action w g]).map (bit k) := by
  obtain ⟨op,args⟩ := g
  obtain ⟨hop,cap⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change args.length ≤ 2 at cap
  rcases args with _|⟨i,_|⟨j,_|⟨u,tail⟩⟩⟩ <;> simp at cap
  all_goals have bit0 : (0 : W)[k.val] = false := by change (0#128)[k.val] = false; simp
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

def target (x : Fin 6 → Bool) : Bool :=
  Nat.testBit (4008241888 * 2 ^ 32 + 4008222880) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

theorem bound_from_search (inputs : List W) (width : inputs.length = 6)
    (nd : inputs.Nodup) (reject : search 8 inputs = false)
    (sample : ∀ k : Fin 128,
      target (fun i => (inputs.getD i.val 0)[k.val]) = (~~~goal)[k.val])
    (gs : List Gate) (o : ℕ) (hg : ∀ g ∈ gs, legal g)
    (he : ∀ x : Fin 6 → Bool, Circuit.eval ⟨gs,o⟩ (List.ofFn x) = target x) :
    8 < binaryCost gs := by
  by_contra! low
  have init : ∀ u ∈ inputs, holds inputs.toFinset u := by
    intro u hu
    exact .inr (.inr ⟨u, List.mem_toFinset.mpr hu, .inl rfl⟩)
  have evaluate (k : Fin 128) :
      (gs.foldl step (inputs.map (bit k))).getD o false = bit k (~~~goal) := by
    let x (i : Fin 6) : Bool := bit k (inputs.getD i.val 0)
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
  [(0x80022c1b84430b55#64 ++ 0xdf467c7f8cc71fff#64 : BitVec 128),
   (0x011895b8b15865cc#64 ++ 0x7fb99fb8f378e7cc#64 : BitVec 128),
   (0x04c142c05b80b0aa#64 ++ 0xefc1e3c0ff80f8ff#64 : BitVec 128),
   (0x08ec03ed03ed00f0#64 ++ 0x7cfe03ff03ff00f0#64 : BitVec 128),
   (0x12f7f80002b6de00#64 ++ 0x77fffc0003ffff00#64 : BitVec 128),
   (0x22ffff76ec000000#64 ++ 0x7afffffffc000000#64 : BitVec 128)]

def witness : Circuit :=
  ⟨[⟨.and, [0, 2]⟩, ⟨.and, [0, 3]⟩, ⟨.or, [0, 3]⟩, ⟨.and, [8, 4]⟩, ⟨.or, [2, 9]⟩, ⟨.and, [1, 10]⟩, ⟨.or, [7, 11]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [12, 13]⟩, ⟨.or, [6, 14]⟩], 15⟩

def mkw (a b : BitVec 64) : W := a ++ b

def z0 : W := mkw 0x011895b8b15865cc 0x7fb99fb8f378e7cc

def z1 : W := mkw 0x04c142c05b80b0aa 0xefc1e3c0ff80f8ff

def z2 : W := mkw 0x08ec012d02ed0050 0x74fe003f03ff0000

def z3 : W := mkw 0x12f7f80002b6de00 0x77fffc0003ffff00

def z4 : W := mkw 0x22ffff76ec000000 0x7afffffffc000000

def z5 : W := mkw 0x80022c1b84430b55 0xdf467c7f8cc71fff

def z6 : W := mkw 0x08ec03ed03ed00f0 0x7cfe03ff03ff00f0

def z7 : W := mkw 0x1a3eb92d007f4e50 0x103e1c3f007f0700

def z8 : W := mkw 0x05d9d7f8fbd8f5ee 0xfff9fff8fff8ffff

def z9 : W := mkw 0x20080776ec000000 0x080003fffc000000

def z10 : W := mkw 0x800a2dbb854b0bd5 0xfffe7fff8fff1fff

def z11 : W := mkw 0x000801a8014800c0 0x7cb803b8037800c0

def z12 : W := mkw 0x09fc97fdb3fd65fc 0x7fff9ffff3ffe7fc

def z13 : W := mkw 0x08ec03ed03ed00f0 0x30be03bf037f0000

def z14 : W := mkw 0x80022c1284020b05 0x83007c008c001f0f

def z15 : W := mkw 0x010805b8b14821cc 0x080003b8f00000cc

def z16 : W := mkw 0x13fffdb8b3feffcc 0x7fffffb8f3ffffcc

def z17 : W := mkw 0x8000000304010011 0x800000470c000033

def z18 : W := mkw 0x1afffbed03ffdef0 0x7fffffff03fffff0

def z19 : W := mkw 0x32ffff76eeb6de00 0x7fffffffffffff00

def z20 : W := mkw 0x20ec0776ec000000 0x78fe03fffc000000

def z21 : W := mkw 0x00ec036400000000 0x78fe03ff00000000

def z22 : W := mkw 0x80022c1b84430b55 0x57467c3f00c71f00

def z23 : W := mkw 0x26d3fed2ff80b0aa 0xefc1ffc0ff80f8ff

def z24 : W := mkw 0x04c142c04b8090a2 0xecc063c00f8018f3

def z25 : W := mkw 0x0000041880400144 0x5f001c38804007cc

def z26 : W := mkw 0x811abdbbb55b6fdd 0xffffffffffffffff

def z27 : W := mkw 0x22fffff6ef8000a0 0x7effffffff8000f0

def z28 : W := mkw 0x1000000000364e00 0x00000000007f0700

def z29 : W := mkw 0x0008036400000000 0x080003ff00000000

def z30 : W := mkw 0x0ced43ed5bedb0fa 0xffffe3fffffff8ff

def z31 : W := mkw 0x200002464c000000 0x000000470c000000

def z32 : W := mkw 0x082c012d006d0050 0x103e003f007f0000

def z33 : W := mkw 0x04c142c05b80b0aa 0x6f818380f300e0cc

def z34 : W := mkw 0x04e542c05ba4b0aa 0xffffe3c0fffff8ff

def z35 : W := mkw 0x0000000900410050 0x5c46007f00c700f0

def z36 : W := mkw 0x1213f8000012de00 0x0301fc000000ff00

def z37 : W := mkw 0x22ef6f76ec000000 0x084663fffc000000

def z38 : W := mkw 0x040002c0590020aa 0x880003c0fc0000ff

def z39 : W := mkw 0xa23ebd3fa4430b55 0xdf7e7c7f8cc71fff

def z40 : W := mkw 0x12f7f80902f7de50 0x7ffffc7f03fffff0

def z41 : W := mkw 0x01109410a0104504 0x00001c0000000700

def z42 : W := mkw 0x04d1d2c05b90f4aa 0xfff9ffc0fff8ffff

def z43 : W := mkw 0x00189530a0000000 0x7ab99fb8f0000000

def z44 : W := mkw 0x23fffffefd5865cc 0x7fffffffff78e7cc

def z45 : W := mkw 0x00c0000002800000 0x64c0000003800000

def z46 : W := mkw 0x040140005800b00a 0x8301e000fc00f80f

def z47 : W := mkw 0x0024000000240000 0x103e0000007f0000

def z48 : W := mkw 0x2213fc12ec000000 0x0201fc00fc000000

def z49 : W := mkw 0x0000000000000000 0xcf4060408c8018ff

def z50 : W := mkw 0x22ffff76ec000000 0xfffffffffc8018ff

def z51 : W := mkw 0x04c142c05b80b0aa 0x208183807300e000

def z52 : W := mkw 0x0ced43ed5bedb0fa 0x7cff83ff73ffe0f0

def z53 : W := mkw 0x00c1400002809000 0x67c1e0000380f800

def z54 : W := mkw 0x22ffff76ee809000 0x7fffffffff80f800

def z55 : W := mkw 0x84c36a434e839a33 0x804660470c871833

def z56 : W := mkw 0x01109088115865cc 0x77b99c000378e7cc

def z57 : W := mkw 0x8002280b04430a51 0xdc46607f0cc718f3

def z58 : W := mkw 0x0100008011186488 0x000000000338e000

def z59 : W := mkw 0x2effffffffedb0fa 0xfffffffffffff8ff

def z60 : W := mkw 0x26ffff76fc00b00a 0xfbfffffffc00f80f

def z61 : W := mkw 0x16f7fac05bb6feaa 0xffffffc0ffffffff

def z62 : W := mkw 0x92f7fc1b86f7df55 0xfffffc7f8fffffff

def z63 : W := mkw 0x00189530a0104400 0x7fb99fb8f378e700

def z64 : W := mkw 0x08000009006d0050 0x00000000007f0000

def z65 : W := mkw 0x80022c1284020b05 0xd7467c008cc71f0f

def z66 : W := mkw 0x8000000900430b55 0xdd46007f00c71fff

def z67 : W := mkw 0x84c36ed2df82bbaf 0xefc1ffc0ff80ffff

def z68 : W := mkw 0x0000008011002088 0x208183807300e000

def z69 : W := mkw 0x00022c1880420b44 0x5f467c3880c71fcc

def z70 : W := mkw 0x811abd3ba45b4f55 0x103e1c3f007f0700

def z71 : W := mkw 0x0012b80000124e00 0x77fffc0003ffff00

def z72 : W := mkw 0x00c002c903c100f0 0x7cc603ff03c700f0

def z73 : W := mkw 0x9236bc1b84774f55 0xdf7e7c7f8cff1fff

def z74 : W := mkw 0x22ffff76ec000000 0x30bf9fbf70000000

def z75 : W := mkw 0x22fffff6fd002088 0x7fffffffff00e0cc

def z76 : W := mkw 0x00ed436448000000 0x7affe3fffc000000

def z77 : W := mkw 0x82f7fc1b84430b55 0xfffffc7f8cc71fff

def z78 : W := mkw 0x3213fc12ec12de00 0x0301fc00fc00ff00

def z79 : W := mkw 0x0000000000000000 0x57001c0000400700

def z80 : W := mkw 0x22f7fa464c000000 0x72fffc470c000000

def z81 : W := mkw 0x05c142c85bd8f5ee 0xefc1e3c0fff8ffff

def z82 : W := mkw 0x223ebd36a4000000 0x103e1c3f00000000

def z83 : W := mkw 0x040002c05b80b0aa 0x8d0003c0ff80f8ff

def z84 : W := mkw 0x16e76ac05ba6baaa 0xefc7e3c0ff87f8ff

def z85 : W := mkw 0x80022c1b84430b55 0x93067c3f8c471f0f

def z86 : W := mkw 0x1236b80000364e00 0x103e1c00007f0700

def z87 : W := mkw 0x12f7f80002b6de00 0x30bf9c00037fe700

def z88 : W := mkw 0x22fdd36468000000 0x20b9838070000000

def z89 : W := mkw 0x26fffff6ff80b0aa 0xffffffffff80f8ff

def z90 : W := mkw 0x011895b0b118658c 0x23b99f80f338e70c

def z91 : W := mkw 0x0002280000020a00 0x57467c0000c71f00

def z92 : W := mkw 0x22fdd776ec000000 0x28b983fffc000000

def z93 : W := mkw 0x1002280002b6de00 0x57467c0003ffff00

def z94 : W := mkw 0x01189538a0584544 0x10381c3800780700

def z95 : W := mkw 0x011895b9b15965dc 0x7fff9ffff3ffe7fc

def z96 : W := mkw 0x0010900000104400 0x77b99c000378e700

def z97 : W := mkw 0x8000041b84410155 0x8800007f8c0000ff

def z98 : W := mkw 0xa2ffff7fec430b55 0xfffffffffcc71fff

def z99 : W := mkw 0x08ec03e403ac00a0 0x20b8038003380000

def z100 : W := mkw 0x0010900000104400 0x03019c000000e700

def z101 : W := mkw 0x1313fc10b012ff0c 0x0301fc00f000ff0c

def z102 : W := mkw 0x16e76a404aa69a22 0x804660400c871833

def z103 : W := mkw 0x010000001010650c 0x010000000000e70c

def z104 : W := mkw 0xa2e76e5fcc430b55 0xdf467c7f8cc71fff

def z105 : W := mkw 0x011891a031186488 0x20b983807338e000

def z106 : W := mkw 0x8002280304030a11 0x804660470c871833

def z107 : W := mkw 0x84c36edbdfc3bbff 0xffc7ffffffc7ffff

def z108 : W := mkw 0x04c142c05b80b0aa 0x854060400f80f8ff

def z109 : W := mkw 0x00c36e52cc000000 0x7ac7fffffc000000

def z110 : W := mkw 0x8002280900430b55 0xd7467c0000c71fff

def z111 : W := mkw 0x02fffd30a0000000 0x7affffb8f0000000

def z112 : W := mkw 0x12e7680002a69a00 0x0046600000871800

def z113 : W := mkw 0x84022c9b97c3bbff 0xdf467c7f8fc7ffff

def z114 : W := mkw 0x0008012800480040 0x1038003800780000

def z115 : W := mkw 0x0000000000000000 0x4740600000801800

def z116 : W := mkw 0x011891a031186488 0x6fb98380f338e0cc

def z117 : W := mkw 0x13f7fc10b2b6ff0c 0x77fffc00f3ffff0c

def z118 : W := mkw 0x01109410b010650c 0x03019c00f000e70c

def z119 : W := mkw 0x12e5400002a49000 0x0000000000000000

def z120 : W := mkw 0x00c1424048000000 0x6ac1e3c0fc000000

def z121 : W := mkw 0x0800008903ed00f0 0x0400000003ff00f0

def z122 : W := mkw 0x1100008813feffcc 0x0500000003ffffcc

def z123 : W := mkw 0x84036c12dc02bb0f 0x8301fc00fc00ff0f

def z124 : W := mkw 0x00e4000002a40000 0x74fe000003ff0000

def z125 : W := mkw 0x13fffd38a2fedf44 0x77fffc3803ffff00

def z126 : W := mkw 0x01fc97fcb15865cc 0x7fff9ffff378e7cc

def z127 : W := mkw 0x111895b8b3feffcc 0x7fb99fb8f3ffffcc

def z128 : W := mkw 0x88ec07ff87ed01f5 0xfcfe03ff8fff00ff

def z129 : W := mkw 0x04c142404a809022 0x804060400c801833

def z130 : W := mkw 0x0ced43ed4bed90f2 0xfcfe63ff0fff18f3

def z131 : W := mkw 0x0000000000000000 0x74b8000003780000

def z132 : W := mkw 0x89febfffb7ff6ffd 0xffffffffffffffff

def z133 : W := mkw 0x22e76a464c000000 0x004660470c000000

def z134 : W := mkw 0x223ffd36ec000000 0x123ffc3ffc000000

def z135 : W := mkw 0x0010908011106488 0x7fb99f80f378e7cc

def z136 : W := mkw 0x082c01ad03ed00f0 0x143e003f03ff00f0

def z137 : W := mkw 0x080803ed03ed00f0 0x0c0003ff03ff00f0

def z138 : W := mkw 0x00c1424048000000 0x004060400c000000

def z139 : W := mkw 0x01000088115865cc 0x050000000378e7cc

def z140 : W := mkw 0x80022c1b84430b55 0x10061c3f00470700

def z141 : W := mkw 0x00fc9774a0000000 0x7aff9ffff0000000

def z142 : W := mkw 0x20c94776ec000000 0x6ac1e3fffc000000

def z143 : W := mkw 0x26fffff6ff80b0aa 0x7affffffff00e000

def z144 : W := mkw 0x04c142c95bc1b0fa 0xffc7e3ffffc7f8ff

def z145 : W := mkw 0x323ebd36a4364e00 0x103e1c3f007f0700

def z146 : W := mkw 0x080801a903ed00f0 0x7cb803b803ff00f0

def z147 : W := mkw 0x88ee2fff87ef0bf5 0xfffe7fff8fff1fff

def z148 : W := mkw 0x08ed43ed4bed00f0 0x7effe3ffffff00f0

def z149 : W := mkw 0x08e4024502a50030 0x0046004700870030

def z150 : W := mkw 0x80ee2f7f84430b55 0xfffe7fff8cc71fff

def z151 : W := mkw 0x20000412ec000000 0x00000000fc000000

def z152 : W := mkw 0x04c943e85bc8b0ea 0xfff9e3f8fff8f8ff

def z153 : W := mkw 0x0100000800584544 0x0000000000780700

def z154 : W := mkw 0x00c002c0138020a8 0x6fc183c0f380e0fc

def z155 : W := mkw 0x2a3ebd3fa46d0050 0x103e1c3f007f0000

def z156 : W := mkw 0x04c142c05b80b0aa 0x6ac1e3c0ff00e000

def z157 : W := mkw 0x32e76a464ea69a00 0x004660470c871800

def z158 : W := mkw 0x0010900000000000 0x72b99c0000000000

def z159 : W := mkw 0x80022c1b84430b55 0x8846607f8c8718ff

def z160 : W := mkw 0x00e5400002a49000 0x77ffe00003fff800

def z161 : W := mkw 0x04c142c05b80b0aa 0x67c1e3807380f800

def z162 : W := mkw 0x88ee2bef07ef0af1 0xfcfe63ff0fff18f3

def z163 : W := mkw 0x12f7fa404ab6de00 0x7fffffc0ffffff00

def z164 : W := mkw 0x08ec03ed014900f0 0x78fe03ff000000f0

def z165 : W := mkw 0x00f4900002b44400 0x77ff9c0003ffe700

def z166 : W := mkw 0x080803ed014900f0 0x080003ff000000f0

def z167 : W := mkw 0x8000041b84410155 0xcf40607f8c8018ff

def z168 : W := mkw 0xaaffffffefef0bf5 0xffffffffffff1fff

def z169 : W := mkw 0x0010941880504544 0x7fb99c388378e7cc

def z170 : W := mkw 0x0900008913fd65fc 0x0500000003ffe7fc

def z171 : W := mkw 0x92e76c1b86e79b55 0xdf467c7f8cc71fff

def z172 : W := mkw 0x0cec03ed5bed20fa 0xfcfe03ffffff00ff

def z173 : W := mkw 0x0000000000000000 0x4a4060408c000000

def z174 : W := mkw 0x082c012d006d0050 0x5c7e007f00ff00f0

def z175 : W := mkw 0x2ae76a474ea50030 0x004660470c870030

def z176 : W := mkw 0x0000000000000000 0x830060008c00180f

def z177 : W := mkw 0x84022edbdd432bff 0xdf467ffffcc71fff

def z178 : W := mkw 0x12f7f80002b6de00 0x20ffe00003bff800

def z179 : W := mkw 0x22ffff76eea40000 0x7effffffffff0000

def z180 : W := mkw 0x0000041880400144 0xdf407c788cc01fff

def z181 : W := mkw 0x223ebd36a4000000 0x7abf9fbff0000000

def z182 : W := mkw 0x0000008011002088 0x6f818380f300e0cc

def z183 : W := mkw 0x000801a9014900d0 0x7cfe03ff03ff00f0

def z184 : W := mkw 0x02f7f80002809000 0x77fffc000380f800

def z185 : W := mkw 0x33fffffefffeffcc 0x7fffffffffffffcc

def z186 : W := mkw 0x12f7f80002b4d400 0x72fffc000338e000

def z187 : W := mkw 0x051897f8f95865ee 0xffb99ff8ff78e7ff

def z188 : W := mkw 0x22fdd36468000000 0x78ff83ff70000000

def z189 : W := mkw 0x32ffff76ec364e00 0x7afffffffc7f0700

def z190 : W := mkw 0x12f5d00002b4d400 0x67f9e00003b8f800

def z191 : W := mkw 0x0002280000020a00 0x03007c0000001f00

def z192 : W := mkw 0x04c142405a80b02a 0x8341e040fc80f83f

def z193 : W := mkw 0x2212bc12a4000000 0x00001c0000000000

def z194 : W := mkw 0x2008036468000000 0x0000038070000000

def z195 : W := mkw 0x00e402c003a400a0 0x7cfe03c003ff00f0

def z196 : W := mkw 0x22ffff76ec000000 0x22b9ff80fc000000

def z197 : W := mkw 0x88ec03ed03ef0bf5 0xfdfe03ff03ff1fff

def z198 : W := mkw 0x09fc93ed33fd64f8 0x7cff83ff73ffe0f0

def z199 : W := mkw 0x01109490b110658c 0x6f819f80f300e7cc

def z200 : W := mkw 0x02f7fa4048000000 0x7affffc0fc000000

def z201 : W := mkw 0x80022c1b84410155 0xda467c7f8c0000ff

def z202 : W := mkw 0x040000801380b0aa 0x000000000300e000

def z203 : W := mkw 0x01109410b010650c 0x77b99c00f378e70c

def z204 : W := mkw 0x08ec03ed13ed20f8 0x7fff83fff3ffe0fc

def z205 : W := mkw 0x223ebd36a4000000 0x5a7e7c7f8c000000

def z206 : W := mkw 0x1af7fa4502b7de30 0x77fffc4703ffff30

def z207 : W := mkw 0x051895b8b3d8f5ee 0xffb99fb8f3f8ffff

def z208 : W := mkw 0x80022c1b84430b55 0x95061c3f00c71fff

def z209 : W := mkw 0x0ce542c55ba5b0ba 0xefc7e3c7ff87f8ff

def z210 : W := mkw 0x84c36ac35f83babb 0xefc7e3c7ff87f8ff

def z211 : W := mkw 0x00c1400000000000 0x62c1e00000000000

def z212 : W := mkw 0x080803e4010800a0 0x0000038000000000

def z213 : W := mkw 0x22fffb6468000000 0x72ffff8070000000

def z214 : W := mkw 0x00022c1284000000 0x5a467c7f8c000000

def z215 : W := mkw 0x80022c1a84420b45 0xdf007c388c401fcf

def z216 : W := mkw 0x88022c9b87ef0bf5 0xdf467c7f8fff1fff

def z217 : W := mkw 0x8000000900430b55 0x8500000000c71fff

def z218 : W := mkw 0x040000801380b0aa 0x850000000380f8ff

def z219 : W := mkw 0x32ffff76ec12de00 0x7bfffffffc00ff00

def z220 : W := mkw 0x0000041284000000 0x0800007f8c000000

def z221 : W := mkw 0x040002c0590020aa 0x0000038070000000

def z222 : W := mkw 0x12f5d00002b4d400 0x20b980000338e000

def z223 : W := mkw 0x0002280000020a00 0x10061c0000470700

def z224 : W := mkw 0x00ec036d00410050 0x7cfe03ff00c700f0

def z225 : W := mkw 0x32ffff76eea69a00 0x7afffffffc871800

def z226 : W := mkw 0x0c0803ed594920fa 0x880003fffc0000ff

def z227 : W := mkw 0x131bfdb8b15affcc 0x7fb9ffb8f378ffcc

def z228 : W := mkw 0x03fffdb8b15865cc 0x7fffffb8f378e7cc

def z229 : W := mkw 0x00000080038000a0 0x04000000038000f0

def z230 : W := mkw 0xa2ffff76ec020b05 0xfbfffffffc001f0f

def z231 : W := mkw 0x2226280604000000 0x0006000700000000

def z232 : W := mkw 0x1800008903ffdef0 0x0500000003fffff0

def z233 : W := mkw 0x26ffff76ee809022 0xfafffffffc801833

def z234 : W := mkw 0x0000041980410154 0x5f461c7f80c707fc

def z235 : W := mkw 0x8112bc12b4126f0d 0x8301fc00fc00ff0f

def z236 : W := mkw 0x12f6b80002b64e00 0x74fe1c0003ff0700

def z237 : W := mkw 0x221bff76ec000000 0x0a01fffffc000000

def z238 : W := mkw 0x2afffff6efac00a0 0x7affffffff380000

def z239 : W := mkw 0x06f7fac05b80b0aa 0xffffffc0ff80f8ff

def z240 : W := mkw 0x00022c1284020a00 0x5f467c7f8cc71f00

def z241 : W := mkw 0x12f7f80002b6de00 0xfffffc408fffffff

def z242 : W := mkw 0x32fdd3646ab4d400 0x20b983807338e000

def z243 : W := mkw 0x0000000000020a00 0x0500000000c71f00

def z244 : W := mkw 0x001895b0b1002088 0x7fb99fb8f300e0cc

def z245 : W := mkw 0x13fdd5b8b3fcf5cc 0x7fb99fb8f378e7cc

def z246 : W := mkw 0x1236b80000364e00 0x577e7c0000ff1f00

def z247 : W := mkw 0x08ee2fff87ed00f0 0x7efe7fff8fff00f0

def z248 : W := mkw 0x133ebd38a07e4f44 0x103e1c38007f0700

def z249 : W := mkw 0x16f5d2c05bb4f4aa 0x20b983807338e000

def z250 : W := mkw 0x0236b80000000000 0x103e1c0000000000

def z251 : W := mkw 0x010805b8b14821cc 0x5f001fb8f04007cc

def z252 : W := mkw 0x0002280000020a00 0x0046600000871800

def z253 : W := mkw 0x200a2f76ec000000 0x5a467ffffc000000

def z254 : W := mkw 0x8000041980430b55 0xdf001c3880c71fff

def z255 : W := mkw 0x2afebfffa7ed00f0 0x7cfe1fff03ff00f0

def z256 : W := mkw 0x00c1424048000000 0xefc1e3c0fc8018ff

def z257 : W := mkw 0x01080538a0480144 0x0000003800000000

def z258 : W := mkw 0x00e4024400000000 0x0046004700000000

def z259 : W := mkw 0x000002c0010000a0 0x080003c0000000f0

def z260 : W := mkw 0x040142c05900b0aa 0x8b01e3c0fc00f8ff

def z261 : W := mkw 0x1af7f88903ffdef0 0x77fffc0003fffff0

def z262 : W := mkw 0x002c012400000000 0x103e003f00000000

def z263 : W := mkw 0x011895b8b15865cc 0x0b019fb8f000e7cc

def z264 : W := mkw 0x9000000902f7df55 0x8500000003ffffff

def z265 : W := mkw 0x0000000000104400 0x050000000378e700

def z266 : W := mkw 0x810a2dbbb54b2bdd 0xdf467ffffcc71fff

def z267 : W := mkw 0x1236b80002b6de00 0x153e1c0003ffff00

def z268 : W := mkw 0x223c912420000000 0x0038000000000000

def z269 : W := mkw 0x040000801380b0aa 0xcf4060408f80f8ff

def z270 : W := mkw 0x2affffffefed00f0 0x7effffffffff00f0

def z271 : W := mkw 0x1000000002b4d400 0x000000000338e000

def z272 : W := mkw 0x08ec036d02ed0070 0x107e007f00ff0030

def z273 : W := mkw 0x0000000900410050 0x0800007f000000f0

def z274 : W := mkw 0x0000041880400144 0x10001c3800400700

def z275 : W := mkw 0x08c002c903ed00f0 0x6cc003c003ff00f0

def z276 : W := mkw 0x040140805b80b0aa 0x8701e000ff80f8ff

def z277 : W := mkw 0x00ec036402a40000 0x7cfe03ff03ff0000

def z278 : W := mkw 0x00c803e803c800e0 0x7cf803f803f800f0

def z279 : W := mkw 0x08e4024402a40020 0x0000000000000000

def z280 : W := mkw 0x80022c1284020b05 0xcf407c408c801fff

def z281 : W := mkw 0x1236b80000364e00 0x77bf9c00037fe700

def z282 : W := mkw 0x14c142c05bb6feaa 0xefc1e3c0ffffffff

def z283 : W := mkw 0x0ce542454aa59032 0x804660470c871833

def z284 : W := mkw 0x80022c1b84430b55 0x5c461c7f00c707f0

def z285 : W := mkw 0x00022c1284000000 0xdf467c7f8c8018ff

def z286 : W := mkw 0x001895b8a14800c0 0x7eb99fb8f37800c0

def z287 : W := mkw 0x22ffff76ec104400 0x7fffffffff78e700

def z288 : W := mkw 0x0000008011002088 0xefc1e3c0ff80f8ff

def z289 : W := mkw 0x12d3f8000292de00 0x67c1fc000380ff00

def z290 : W := mkw 0x011895b8b15865cc 0x30b99fb87378e700

def z291 : W := mkw 0x010805b8b14821cc 0x7cb803b8f37800cc

def z292 : W := mkw 0x08ec03ed03ed00f0 0x24b8038003ff00f0

def z293 : W := mkw 0x00c002c0038000a0 0xefc063c08f8018ff

def z294 : W := mkw 0x0000000000000000 0x4f000000800000cc

def z295 : W := mkw 0x1213f8000012de00 0x77b9fc000378ff00

def z296 : W := mkw 0x02f7f80000000000 0x72fffc0000000000

def z297 : W := mkw 0x040002c0590020aa 0xcf4063c0fc8018ff

def z298 : W := mkw 0xa008077fec410155 0x880003fffc0000ff

def z299 : W := mkw 0x8000000000020b05 0x8100000000001f0f

def z300 : W := mkw 0x08e4008903ed00f0 0x74fe000003ff00f0

def z301 : W := mkw 0x17fffff8fbfeffee 0xfffffff8ffffffff

def z302 : W := mkw 0x0000000000000000 0x0000000000000000

def z303 : W := mkw 0x22f7fe56ec000000 0x0247fc47fc000000

def z304 : W := mkw 0x92f7f80306b7de11 0xf7fffc470fffff33

def z305 : W := mkw 0x27fffffeffd8f5ee 0xfffffffffff8ffff

def z306 : W := mkw 0x88e62e5f86e70b75 0xdf467c7f8cc71fff

def z307 : W := mkw 0x2aef6bef4fed00f0 0x7cfe63ff0fff00f0

def z308 : W := mkw 0x18ec03ed03ffdef0 0x7dfe03ff03fffff0

def z309 : W := mkw 0x08ec03e403ac00a0 0x74fe038003ff0000

def z310 : W := mkw 0x04c36ed2df80b0aa 0xffc7ffffff80f8ff

def z311 : W := mkw 0x050807f8f94821ee 0x880003f8fc0000ff

def z312 : W := mkw 0x12e7680002a69a00 0x74fe600003ff1800

def z313 : W := mkw 0x00e6280002a60a00 0x77fe7c0003ff1f00

def z314 : W := mkw 0x85dbfffbffdbffff 0xffffffffffffffff

def z315 : W := mkw 0x0000024048000000 0x080003c0fc000000

def z316 : W := mkw 0x00c3680002829a00 0x77c7fc0003c7ff00

def z317 : W := mkw 0x01189538a0584544 0x5f381c38807807cc

def z318 : W := mkw 0x08ec03ed03ed00f0 0x084603ff008700f0

def z319 : W := mkw 0x81000089115b6fdd 0x8500000003ffffff

def z320 : W := mkw 0x04c142c05b80b0aa 0xa381e380ff00f80f

def z321 : W := mkw 0x011895b8b14821cc 0x7ab99fb8f00000cc

def z322 : W := mkw 0x2afdd3ed6bed00f0 0x7cff83ff73ff00f0

def z323 : W := mkw 0x0c00008913edb0fa 0x8500000003fff8ff

def z324 : W := mkw 0x26fffff6fd0020aa 0xfafffffffc0000ff

def z325 : W := mkw 0x00189538a0400144 0x7fb99fb8f04007cc

def z326 : W := mkw 0x00080530a0000000 0x080003b8f0000000

def z327 : W := mkw 0x082c03ed016d00f0 0x183e03ff007f00f0

def z328 : W := mkw 0x84c142c95bc3bbff 0xefc1e3c0ffc7ffff

def z329 : W := mkw 0x12f7fac003b6dea0 0x7fffffc003fffff0

def z330 : W := mkw 0x9213fc1b8453df55 0xdf47fc7f8cc7ffff

def z331 : W := mkw 0x811abd3ba45b4f55 0xdf7e7c7f8cff1fff

def z332 : W := mkw 0x091897fdb15965fc 0x7fb99ffff378e7fc

def z333 : W := mkw 0x0800008903ed00f0 0x5c46007f03ff00f0

def z334 : W := mkw 0x0010900000104400 0x20b980000338e000

def z335 : W := mkw 0x04c142404a809022 0xeac1e3c0fc801833

def z336 : W := mkw 0x8400008913c3bbff 0x8500000003c7ffff

def z337 : W := mkw 0x12f7f80002b6de00 0x23b9fc000338ff00

def z338 : W := mkw 0x2213fc12ec000000 0x5a47fc7ffc000000

def z339 : W := mkw 0x02f7f80000020a00 0x77fffc0000c71f00

def z340 : W := mkw 0x8000000100030a11 0x8000000000871833

def z341 : W := mkw 0x22ffff76ec000000 0x107e7c7f0c000000

def z342 : W := mkw 0x09ec07fdb3ed21fc 0x7cfe03fff3ff00fc

def z343 : W := mkw 0x00022c1284000000 0x02007c008c000000

def z344 : W := mkw 0x08ee2bed03ef0af0 0x7ffe7fff03ff1ff0

def z345 : W := mkw 0x80022c9b95432bdd 0xffc7ffffffc7ffff

def z346 : W := mkw 0x8002280b04430b55 0x854660470cc71fff

def z347 : W := mkw 0x23fffff6fd186488 0x7affffffff38e000

def z348 : W := mkw 0x00c142c0038090a0 0x6fc1e3c00380f8f0

def z349 : W := mkw 0x0000000000000000 0x804060400c801833

def z350 : W := mkw 0x22febf76a4000000 0x78fe1fff00000000

def z351 : W := mkw 0x090807fdb14921fc 0x080003fff00000fc

def z352 : W := mkw 0x011895b8b15865cc 0xfff9fff8fff8ffff

def z353 : W := mkw 0x10e4000002b6de00 0x75fe000003ffff00

def z354 : W := mkw 0x22ffff76ec020a00 0x7ffffffffcc71f00

def z355 : W := mkw 0x0000008001000080 0x6c800380030000c0

def z356 : W := mkw 0x1010900002b6de00 0x77b99c0003ffff00

def z357 : W := mkw 0x80022c1b84430b55 0x5a467c7f8c470700

def z358 : W := mkw 0x08ec03ed03ed00f0 0xfffe63ff8fff18ff

def z359 : W := mkw 0x04c36ac05b82baaa 0xffc7ffc0ffc7ffff

def z360 : W := mkw 0x1bfffffdb3fffffc 0x7ffffffff3fffffc

def z361 : W := mkw 0x26fdd3e47b80b0aa 0xeff9e3c0ff80f8ff

def z362 : W := mkw 0x00c1400002809000 0x0040600000801800

def z363 : W := mkw 0x08ec03ed03ed00f0 0x28b803ff033800f0

def z364 : W := mkw 0xa213fc12ec020b05 0x8301fc00fc001f0f

def z365 : W := mkw 0x23fdd7fcf95865cc 0x7fb99fb8f378e7cc

def z366 : W := mkw 0x2affff7fec6d0050 0x7afffffffc7f0000

def z367 : W := mkw 0x0afffbed03ed00f0 0x7effffff03ff00f0

def z368 : W := mkw 0x233ebd3ea4584544 0x103e1c3f00780700

def z369 : W := mkw 0x12f7f80002a69a00 0x72fffc0000871800

def z370 : W := mkw 0x093c95bdb17d65dc 0x7fbf9fbff37fe7cc

def z371 : W := mkw 0x1613f8005812fe0a 0x8301fc00fc00ff0f

def z372 : W := mkw 0x16f7fac05bb6feaa 0x77ffff8073ffff00

def z373 : W := mkw 0x04c002c01380b0aa 0xedc003c00380f8ff

def z374 : W := mkw 0x09fc97fcb3fc65ec 0x7fb99fb8f378e7cc

def z375 : W := mkw 0x011891a8315864c8 0x7cb983b87378e0c0

def z376 : W := mkw 0x810805bbb54921dd 0x880003fffc0000ff

def z377 : W := mkw 0x04c142c05b80b0aa 0xa88183c0ff00e0ff

def z378 : W := mkw 0x000801a8014800c0 0x080003b8000000c0

def z379 : W := mkw 0x12f5d00002b4d400 0x74ff800003ffe000

def z380 : W := mkw 0x0400000002809022 0x8000000000801833

def z381 : W := mkw 0x08ed43ed03ed90f0 0x7fffe3ff03fff8f0

def z382 : W := mkw 0x16d3fac05b92feaa 0xefc1ffc0ff80ffff

def z383 : W := mkw 0x04c142c05b80b0aa 0xa58183807380f8ff

def z384 : W := mkw 0x08ec03e403ac00a0 0x78fe03ff03380000

def z385 : W := mkw 0x0000000900410050 0xdf46607f8cc718ff

def z386 : W := mkw 0x1000000002b6de00 0x0500000003ffff00

def z387 : W := mkw 0x8000000900430b55 0xcf4060408cc71fff

def z388 : W := mkw 0x00022c1a84400144 0x5f467c7f8c4007cc

def z389 : W := mkw 0x08000089014900f0 0x00000000000000f0

def z390 : W := mkw 0x211897fefd5865cc 0x7fb99fffff78e7cc

def z391 : W := mkw 0x00e4000902e50050 0x7cfe007f03ff00f0

def z392 : W := mkw 0x082c01ad016d00d0 0x7cbe03bf037f00c0

def z393 : W := mkw 0x84036c1bdc43bb5f 0xdf47fc7ffcc7ffff

def z394 : W := mkw 0x0000000000000000 0x5846007f00000000

def z395 : W := mkw 0x011891a031186488 0x77b99f807378e700

def z396 : W := mkw 0x1203680000029a00 0x0000600000001800

def z397 : W := mkw 0x13f7f88813feffcc 0x77fffc0003ffffcc

def z398 : W := mkw 0x0000000002a40000 0x0400000003ff0000

def z399 : W := mkw 0x210807fefd4821cc 0x080003fffc0000cc

def z400 : W := mkw 0x04c002c05b8020aa 0xecc003c0ff8000ff

def z401 : W := mkw 0x04c142c05b80b0aa 0x6cc183c07380e0f0

def z402 : W := mkw 0x22fffb666c000000 0x20ffe3c77c000000

def z403 : W := mkw 0x0002280900430a50 0x5f467c7f00c71ff0

def z404 : W := mkw 0x011891a8315865cc 0x25b983807378e7cc

def z405 : W := mkw 0x221bfd32ec000000 0x7ab9ffb8fc000000

def z406 : W := mkw 0x0000000100010010 0x0046004700870030

def z407 : W := mkw 0x0824000500250010 0x0006000700070000

def z408 : W := mkw 0x8000041b84410155 0x0000003f00000000

def z409 : W := mkw 0x20189776ec000000 0x7ab99ffffc000000

def z410 : W := mkw 0xb2ffff7feef7df55 0xffffffffffffffff

def z411 : W := mkw 0xa2e76a474c030a11 0x804660470c871833

def z412 : W := mkw 0x01d9d5b8b3d8f5cc 0x7ff9ffb8f3f8ffcc

def z413 : W := mkw 0x811895bbb55965dd 0xffb99fffff78e7ff

def z414 : W := mkw 0x001abd32a4000000 0x7afffffffc000000

def z415 : W := mkw 0x082c0124002c0000 0x0038000000380000

def z416 : W := mkw 0x010801a031082088 0x0000038070000000

def z417 : W := mkw 0x00c002c0038000a0 0x6cc003c0038000f0

def z418 : W := mkw 0x1234900000344400 0x0038000000380000

def z419 : W := mkw 0x8002280304030a11 0xd7467c470cc71f33

def z420 : W := mkw 0x08ec03ec03ec00e0 0x7cb803b8037800c0

def z421 : W := mkw 0x22d3fe52ec000000 0x6ac1ffc0fc000000

def z422 : W := mkw 0x26fdd3e47b80b0aa 0x20b983807300e000

def z423 : W := mkw 0x08fc97fda3ed00f0 0x7eff9ffff3ff00f0

def z424 : W := mkw 0x00ec03e4038000a0 0x7cfe03ff038000f0

def z425 : W := mkw 0x80e62c1b86e70b55 0xfffe7c7f8fff1fff

def z426 : W := mkw 0x010805b8b15865cc 0x0d0003b8f378e7cc

def z427 : W := mkw 0x08ec036d006d0050 0x78fe03ff007f0000

def z428 : W := mkw 0x8000041284000105 0x800000008c00000f

def z429 : W := mkw 0x08ec03e503ad00b0 0x20fe03c703bf0030

def z430 : W := mkw 0x80c22edb87c30bf5 0xffc67fff8fc71fff

def z431 : W := mkw 0x1212b80000124e00 0x00001c0000000700

def z432 : W := mkw 0x880807ff854901f5 0x880003ff8c0000ff

def z433 : W := mkw 0x22fdd774e8000000 0x7ab99fb8f0000000

def z434 : W := mkw 0x01109418b050654c 0x5f019c38f040e7cc

def z435 : W := mkw 0x92f7f80902f7df55 0xf7fffc0003ffffff

def z436 : W := mkw 0x04c142404a809022 0x0000000000000000

def z437 : W := mkw 0x0000000900410050 0x1006003f00470000

def z438 : W := mkw 0x13fdd1a033bcf488 0x20b983807338e000

def z439 : W := mkw 0x0000000000000000 0x678180000300e000

def z440 : W := mkw 0x1afff92d02ffde50 0x77fffc3f03ffff00

def z441 : W := mkw 0x92f7fc1286b6df05 0xf7fffc008fffff0f

def z442 : W := mkw 0x12e7680002b6de00 0x0546600003ffff00

def z443 : W := mkw 0x00e4000000000000 0x70fe000000000000

def z444 : W := mkw 0x0ced43e45bacb0aa 0xeff9e3c0ffb8f8ff

def z445 : W := mkw 0x0511d410f810f50e 0x8301fc00fc00ff0f

def z446 : W := mkw 0x04c142c05b80b0aa 0xa0c1e3c07f80f833

def z447 : W := mkw 0x1213f80002b6de00 0x0701fc0003ffff00

def z448 : W := mkw 0x02f5d00000000000 0x20b9800000000000

def z449 : W := mkw 0x8000041b84430b55 0x8d00007f8cc71fff

def z450 : W := mkw 0x36fffff6ffb6feaa 0xffffffffffffffff

def z451 : W := mkw 0x92e7680306a79a11 0x804660470c871833

def z452 : W := mkw 0x22e76e56cc000000 0x5a467c7f8c000000

def z453 : W := mkw 0x12fffd30a2b6de00 0x7fffffb8f3ffff00

def z454 : W := mkw 0x08ec036502a50030 0x78fe03ff00870030

def z455 : W := mkw 0x0000000000000000 0x4c400040008000f0

def z456 : W := mkw 0x0dfdd7fdfbfdf5fe 0xffffffffffffffff

def z457 : W := mkw 0x0401400048009002 0x800060000c001803

def z458 : W := mkw 0x08e402cd03ed00f0 0x0446004703ff00f0

def z459 : W := mkw 0x0000000000000000 0x85000000008018ff

def z460 : W := mkw 0x04ed43e45b80b0aa 0xffffe3ffff80f8ff

def z461 : W := mkw 0x02f7f80002a40000 0x76fffc0003ff0000

def z462 : W := mkw 0x80022c1b84430b55 0x5f061c3f804707cc

def z463 : W := mkw 0x0000041880400144 0x08000038800000cc

def z464 : W := mkw 0x9213fc128412df05 0x8301fc008c00ff0f

def z465 : W := mkw 0x0118912020184400 0x0038000000380000

def z466 : W := mkw 0x8002280204020a01 0x800060000c001803

def z467 : W := mkw 0x840006dbdd4121ff 0x880003fffc0000ff

def z468 : W := mkw 0x84c36e5bcec39b77 0xdf467c7f8cc71fff

def z469 : W := mkw 0x04c142404a809022 0xe7c1e0400f80f833

def z470 : W := mkw 0x0018912020000000 0x20b9838070000000

def z471 : W := mkw 0x00c142c059002088 0x6fc1e3c0ff00e0cc

def z472 : W := mkw 0x12f7fc1882f6df44 0x7ffffc3883ffffcc

def z473 : W := mkw 0x8000000900410155 0x80000000000000ff

def z474 : W := mkw 0x12f7f80002b6de00 0x107e7c0000ff1f00

def z475 : W := mkw 0x8002280304030a11 0xcf4660478c8718ff

def z476 : W := mkw 0x1213f8000012de00 0x5747fc0000c7ff00

def z477 : W := mkw 0x011895b8b15865cc 0x28b983b8f338e0cc

def z478 : W := mkw 0x84c146dbdfc1b1ff 0xefc1e3ffff80f8ff

def z479 : W := mkw 0x0010900000104400 0x10381c0000780700

def z480 : W := mkw 0x0cc943ed5bc9b0fa 0xefc1e3ffff80f8ff

def z481 : W := mkw 0x80022c1384030b15 0x83467c478c871f3f

def z482 : W := mkw 0x00ec01a803ec00c0 0x7cfe03b803ff00c0

def z483 : W := mkw 0x22ffff7eec400144 0x7ffffffffc4007cc

def z484 : W := mkw 0x01d897f8b3d865ec 0x7ff99ff8f3f8e7fc

def z485 : W := mkw 0x01000088115865cc 0x6f818380f378e7cc

def z486 : W := mkw 0x000805b8814801c4 0x7fb81fb8837807cc

def z487 : W := mkw 0x04c142404a809022 0xcf4060408c8018ff

def z488 : W := mkw 0x80022c1b84430b55 0x98061c7f8c4707ff

def z489 : W := mkw 0x000801a8114820c8 0x7fb983b8f378e0cc

def z490 : W := mkw 0x1400008013b6feaa 0x8500000003ffffff

def z491 : W := mkw 0x32ffff76eeb4d400 0x7affffffff38e000

def z492 : W := mkw 0x00c0024002800020 0x0040004000800030

def z493 : W := mkw 0x8000041b84410155 0xdf001c7f8c4007ff

def z494 : W := mkw 0x0000008011002088 0x050000000300e0cc

def z495 : W := mkw 0x09ec03ed13fd65fc 0x7dfe03ff03ffe7fc

def z496 : W := mkw 0x08e4024d02e50070 0x5c46007f00c700f0

def z497 : W := mkw 0x00109410a0000000 0x02019c00f0000000

def z498 : W := mkw 0x01000410b000210c 0x00000000f000000c

def z499 : W := mkw 0x0000000000000000 0x880000408c0000ff

def z500 : W := mkw 0x26e76a464e809022 0x804660470c801833

def z501 : W := mkw 0x80022c1b84430b55 0x87007c008cc71fff

def z502 : W := mkw 0x811895b9b15b6fdd 0xffb99fb8f3ffffff

def z503 : W := mkw 0x1afdd3ed03fdd4f0 0x7cff83ff03ffe0f0

def z504 : W := mkw 0x011895b0b1186488 0x7ab99fb8f338e000

def z505 : W := mkw 0x2afdd3e46bac00a0 0x20b9838073380000

def z506 : W := mkw 0x12e7680002a69a00 0x67c7e0000387f800

def z507 : W := mkw 0x1237f8000036de00 0x133ffc00007fff00

def z508 : W := mkw 0x2313fc12fc10650c 0x0301fc00fc00e70c

def z509 : W := mkw 0x22e5424448000000 0x0000000000000000

def z510 : W := mkw 0x00ee2f7684000000 0x7afe7fff8c000000

def z511 : W := mkw 0x12f7fc1286b6de00 0x7ffffc7f8fffff00

def z512 : W := mkw 0x22e76a464c000000 0x6ac7e3c7fc000000

def z513 : W := mkw 0x040000801380b0aa 0xef818380f380f8ff

def z514 : W := mkw 0x12f5d00002b4d400 0x77b99c000378e700

def z515 : W := mkw 0x22ffff7fec410050 0x7efffffffcc700f0

def z516 : W := mkw 0x8800008903ef0bf5 0x8500000003ff1fff

def z517 : W := mkw 0x223ebf76ec000000 0x183e1ffffc000000

def z518 : W := mkw 0x12f7f8000012de00 0x73fffc000000ff00

def z519 : W := mkw 0x0800024500010030 0x0000004700000030

def z520 : W := mkw 0x04c142405800b00a 0xebc1e3c0fc00f80f

def z521 : W := mkw 0x00c1424048000000 0x2081838070000000

def z522 : W := mkw 0x32f7fc12eeb6de00 0x77fffc00ffffff00

def z523 : W := mkw 0x0500008813d8f5ee 0x8500000003f8ffff

def z524 : W := mkw 0x16f7fa404ab6de22 0xf7fffc400fffff33

def z525 : W := mkw 0x0000000800400040 0x5c000038004000c0

def z526 : W := mkw 0x20080536a4000000 0x0000003f00000000

def z527 : W := mkw 0x00000088014800c0 0x04000000037800c0

def z528 : W := mkw 0x9affffff87ffdff5 0xffffffff8fffffff

def z529 : W := mkw 0x011895b8a15845c4 0x7cb81fb8037807c0

def z530 : W := mkw 0x04c140005a80b00a 0xe7c1e000ff80f80f

def z531 : W := mkw 0x01189530b010650c 0x7bb99fb8f000e70c

def z532 : W := mkw 0x0400024048000022 0x800000400c000033

def z533 : W := mkw 0x04c140801380b0aa 0xe7c1e0000380f8ff

def z534 : W := mkw 0x00022c1b84410050 0x5e467c7f8cc700f0

def z535 : W := mkw 0x02e7680000000000 0x0046600000000000

def z536 : W := mkw 0x22fdd36468000000 0x6af9e3c0fc000000

def z537 : W := mkw 0x00022c1284000000 0x10061c3f00000000

def z538 : W := mkw 0x9236bc1b84774f55 0x103e1c3f007f0700

def z539 : W := mkw 0x011abdbab55865cc 0x7fffffffff78e7cc

def z540 : W := mkw 0x00d1d0000290d400 0x77f9fc0003f8ff00

def z541 : W := mkw 0x13fff9a033befe88 0x77ffff8073ffff00

def z542 : W := mkw 0x16f7f8005ab6fe0a 0xf7fffc00ffffff0f

def z543 : W := mkw 0x22fffd36a4000000 0x72fffc3f00000000

def z544 : W := mkw 0x0000000000000000 0x6a818380f0000000

def z545 : W := mkw 0x1226280000260a00 0x0006000000070000

def z546 : W := mkw 0x00c002c0038000a0 0x2080038003000000

def z547 : W := mkw 0x05d9d7f8fbd8f5ee 0x7fb99fb8f378e7cc

def z548 : W := mkw 0x00c142404a809000 0x6fc1e3c0ff80f800

def z549 : W := mkw 0x04c142c0590020aa 0xeac1e3c0fc0000ff

def z550 : W := mkw 0x16f5d2c05bb4f4aa 0xeff9e3c0ffb8f8ff

def z551 : W := mkw 0x00d9d770e8000000 0x7af9fff8fc000000

def z552 : W := mkw 0x01000088114821cc 0x00000000000000cc

def z553 : W := mkw 0x233ebdbeb55865cc 0x7fbf9fbff378e7cc

def z554 : W := mkw 0x92f7fc1b86f7df55 0x77fffc3f03ffff00

def z555 : W := mkw 0x2211d00068000000 0x0001800070000000

def z556 : W := mkw 0x1aef6bed03ef9af0 0x7cfe63ff03ff18f0

def z557 : W := mkw 0x0000000800400144 0x05000000004007cc

def z558 : W := mkw 0xa6ffffffffc3bbff 0xffffffffffc7ffff

def z559 : W := mkw 0x1afdd3e403bcd4a0 0x20b983800338e000

def z560 : W := mkw 0x8012bc1b84534f55 0xfffffc7f8fffffff

def z561 : W := mkw 0x1afebbed03ff4ef0 0x7cfe1fff03ff07f0

def z562 : W := mkw 0x0cec03ed13edb0fa 0xfdfe03ff03fff8ff

def z563 : W := mkw 0x001891a8015844c0 0x7fb99fb80378e7c0

def z564 : W := mkw 0x01d9d7f8f95865cc 0x7ff9fff8ff78e7cc

def z565 : W := mkw 0x010801a8115865cc 0x7db803b80378e7cc

def z566 : W := mkw 0x01189538a0584544 0x7ab99fb8f0780700

def z567 : W := mkw 0x2affff77eea50030 0x7afffffffc870030

def z568 : W := mkw 0x32f7fa464eb6de00 0x77fffc470fffff00

def z569 : W := mkw 0x80022c1284020b05 0x00001c0000000700

def z570 : W := mkw 0x040000001000b00a 0x810000000000f80f

def z571 : W := mkw 0x093c953da07d4554 0x103e1c3f007f0700

def z572 : W := mkw 0x08fc93ed03fd44f0 0x7fff9fff03ffe7f0

def z573 : W := mkw 0x96f7fedbdff7ffff 0xffffffffffffffff

def z574 : W := mkw 0x882e2d3f846f0b55 0x103e1c3f007f0700

def z575 : W := mkw 0x811abdbab55a6fcd 0xffb9ffb8ff78ffcf

def z576 : W := mkw 0x00c1400002809000 0xefc1e0408f80f8ff

def z577 : W := mkw 0x08e402c503a500b0 0x6cc603c7038700f0

def z578 : W := mkw 0x0110900030106408 0x000180007000e000

def z579 : W := mkw 0x0000000002809000 0x050000000380f800

def z580 : W := mkw 0x2affffffed4900f0 0x7afffffffc0000f0

def z581 : W := mkw 0x00189530a0000000 0x10381c3800000000

def z582 : W := mkw 0x0519d5b8f958f5ce 0xffb9ffb8ff78ffcf

def z583 : W := mkw 0x811abdbbb55b6fdd 0x7fbf9fbff37fe7cc

def z584 : W := mkw 0x88e62a4706a70a31 0x804660470c871833

def z585 : W := mkw 0x8112bc1bb4536f5d 0xdf47fc7ffcc7ffff

def z586 : W := mkw 0x0001400048000000 0x0201e000fc000000

def z587 : W := mkw 0x010805b8b14821cc 0x6f8183b8f300e0cc

def z588 : W := mkw 0x08ec03e403ac00a0 0x6cf803c003b800f0

def z589 : W := mkw 0x80022c1b84430b55 0x90467c7f0cc71f33

def z590 : W := mkw 0x05d1d6d0fb90f5ae 0xefc1ffc0ff80ffff

def z591 : W := mkw 0x240807f6fd0020aa 0x880003fffc0000ff

def z592 : W := mkw 0x0800008003ac00a0 0x0000000003380000

def z593 : W := mkw 0x02f7fc1284000000 0x7afffc7f8c000000

def z594 : W := mkw 0xa2ffff77ec030a11 0xfafffffffc871833

def z595 : W := mkw 0x01000498915865cc 0x5f001c388378e7cc

def z596 : W := mkw 0xa2ffff7fec430b55 0x7afffffffc470700

def z597 : W := mkw 0x01109498b15865cc 0x07019c00f378e7cc

def z598 : W := mkw 0x0cc142c95bedb0fa 0xefc1e3c0fffff8ff

def z599 : W := mkw 0x00c0024000000000 0x68c003c000000000

def z600 : W := mkw 0x1efffbed5bfffefa 0xffffffffffffffff

def z601 : W := mkw 0x8cef6fffdfefbbff 0xffffffffffffffff

def z602 : W := mkw 0x0ced43e45bacb0aa 0x20b983807338e000

def z603 : W := mkw 0x040000005800200a 0x80000000fc00000f

def z604 : W := mkw 0x040140005800b00a 0x000180007000e000

def z605 : W := mkw 0x00000498914021cc 0x7f819fb8f340e7cc

def z606 : W := mkw 0x040140805900b08a 0xef81e380ff00f8cf

def z607 : W := mkw 0x23fdd3e479186488 0x20b983807338e000

def z608 : W := mkw 0x04000080110020aa 0x80000000000000ff

def z609 : W := mkw 0x100000000012de00 0x010000000000ff00

def z610 : W := mkw 0x0002280000000000 0x52467c0000000000

def z611 : W := mkw 0x08e4024502a50030 0x74fe004703ff0030

def z612 : W := mkw 0x32fffb646ab6de00 0x77ffff8073ffff00

def z613 : W := mkw 0x0000008011002088 0x08000380f00000cc

def z614 : W := mkw 0x80022c1b84430b55 0x8b007c7f8c001fff

def z615 : W := mkw 0x080803ed014900f0 0x5c4603ff00c700f0

def z616 : W := mkw 0x09fc97fda3fd45f4 0x7cfe1fff03ff07f0

def z617 : W := mkw 0x882e2d3f846f0b55 0xdf7e7c7f8cff1fff

def z618 : W := mkw 0x8000000900430b55 0x0000000000470700

def z619 : W := mkw 0xa213fc1bec430b55 0xdf47fc7ffcc71fff

def z620 : W := mkw 0x1ae76a4502a79a30 0x0046604700871830

def z621 : W := mkw 0xa3fffffffd5b6fdd 0xffffffffffffffff

def z622 : W := mkw 0x880a2fff854b0bf5 0xdf467fff8cc71fff

def z623 : W := mkw 0x1000000002a69a00 0x0000000000871800

def z624 : W := mkw 0xa2ffff7fec410155 0xfafffffffc0000ff

def z625 : W := mkw 0x011895b8b15865cc 0x18381fb8f07807cc

def z626 : W := mkw 0x24c947f6ff80b0aa 0xefc1e3ffff80f8ff

def z627 : W := mkw 0x0002280000020a00 0xdf467c408cc71fff

def z628 : W := mkw 0x01189538a0584544 0x77b99c380378e700

def z629 : W := mkw 0x90022c1b86f7df55 0xdf467c7f8fffffff

def z630 : W := mkw 0x2bfffffffffd65fc 0x7fffffffffffe7fc

def z631 : W := mkw 0x23ffff76fc10650c 0x7bfffffffc00e70c

def z632 : W := mkw 0x12e7680002a69a00 0x57467c0000c71f00

def z633 : W := mkw 0x80c36c1b86c39b55 0xffc7fc7f8fc7ffff

def z634 : W := mkw 0x1211d0000010d400 0x000180000000e000

def z635 : W := mkw 0x133ebdb8b17e6fcc 0x7fbf9fb8f37fe7cc

def z636 : W := mkw 0x2613fc12fc00b00a 0x8301fc00fc00f80f

def z637 : W := mkw 0x0008012000000000 0x78b803b800000000

def z638 : W := mkw 0x04c142c05b80b0aa 0x884063c0fc8018ff

def z639 : W := mkw 0xa00a2f7fec430b55 0xdf467ffffcc71fff

def z640 : W := mkw 0x000801a001080080 0x20b8038003380000

def z641 : W := mkw 0x04d9d7f0fb80b0aa 0xfff9fff8ff80f8ff

def z642 : W := mkw 0x02f7f80000104400 0x77fffc000378e700

def z643 : W := mkw 0x231bfdbafd5865cc 0x7fb9ffb8ff78e7cc

def z644 : W := mkw 0x801abd3ba4430b55 0xfffffffffcc71fff

def z645 : W := mkw 0x0808012d00490050 0x0000003f00000000

def z646 : W := mkw 0x02fffb6400000000 0x7affffff00000000

def z647 : W := mkw 0x08c803ed03c900f0 0x6cc003ff038000f0

def z648 : W := mkw 0x3affffffefffdef0 0x7ffffffffffffff0

def z649 : W := mkw 0x0000000000000000 0x5446000000c70000

def z650 : W := mkw 0x080803ed014900f0 0x7cb803ff037800f0

def z651 : W := mkw 0x12f7f80000364e00 0x72fffc00007f0700

def z652 : W := mkw 0x28ec07ffefed00f0 0x7cfe03ffffff00f0

def z653 : W := mkw 0x05c947f8fbc8b1ee 0xefc1e3f8ff80f8ff

def z654 : W := mkw 0x220368024c000000 0x000060000c000000

def z655 : W := mkw 0x040140005800b00a 0xcf41e040fc80f8ff

def z656 : W := mkw 0x93fffdbbb7ffffdd 0xffffffffffffffff

def z657 : W := mkw 0x0000041080000000 0x5a001c3880000000

def z658 : W := mkw 0x00e4000002a40000 0x20b8000003380000

def z659 : W := mkw 0x12fffb6402b6de00 0x7fffffff03ffff00

def z660 : W := mkw 0x00c1400002809000 0x208180000300e000

def z661 : W := mkw 0x81022c9b955b6fdd 0xdf467c7f8fffffff

def z662 : W := mkw 0x1afffbe403bedea0 0x77ffff8003ffff00

def z663 : W := mkw 0x22fffffeed4800c0 0x7effffffff7800c0

def z664 : W := mkw 0x0800000102a50030 0x0000000000870030

def z665 : W := mkw 0x32fffd36a6b6de00 0x77fffc3f03ffff00

def z666 : W := mkw 0x12f7f80002b6de00 0x0347fc000087ff00

def z667 : W := mkw 0x040002c0590020aa 0xef8183c0ff00e0ff

def z668 : W := mkw 0x80c36e5bcc430b55 0xffc7fffffcc71fff

def z669 : W := mkw 0x12f5d00002b6de00 0x25b9800003ffff00

def z670 : W := mkw 0x00c140801380b088 0x6fc1e380f380f8cc

def z671 : W := mkw 0x011895b8b15865cc 0x15381c380378e7cc

def z672 : W := mkw 0x09fc93e433bc64a8 0x20b983807338e000

def z673 : W := mkw 0x16f7f88013b6feaa 0xf7fffc0003ffffff

def z674 : W := mkw 0x00ec036400000000 0x20b8038000000000

def z675 : W := mkw 0x280807ffed4900f0 0x080003fffc0000f0

def z676 : W := mkw 0x80022c1284020b05 0xdb467c7f8c001f0f

def z677 : W := mkw 0x011abdb8b15a6fcc 0x7fffffb8f3ffffcc

def z678 : W := mkw 0x05d9d3e07b98f4aa 0xeff9e3c0ffb8f8ff

def z679 : W := mkw 0x05d9d3e07b98f4aa 0x20b983807338e000

def z680 : W := mkw 0x26e76ac65f80b0aa 0xefc7e3c7ff80f8ff

def z681 : W := mkw 0x00e4000002a40000 0x0046000000870000

def z682 : W := mkw 0x10c1400002b6de00 0x67c1e00003ffff00

def z683 : W := mkw 0x0213f80000000000 0x0201fc0000000000

def z684 : W := mkw 0x0000041080000104 0x03001c008000070c

def z685 : W := mkw 0x00c142c04b8000a0 0x6ec1e3c0ff8000f0

def z686 : W := mkw 0x091895b9b3fd65fc 0x7fb99fb8f3ffe7fc

def z687 : W := mkw 0x0000000010002008 0x03018000f000e00c

def z688 : W := mkw 0x8002280304030a11 0x0006000700070000

def z689 : W := mkw 0x08ec07fd83ed01f4 0x7ffe1fff83ff07fc

def z690 : W := mkw 0x8000041b84410155 0xdc46007f8cc700ff

def z691 : W := mkw 0xa23ebd3fa4430b55 0x103e1c3f00470700

def z692 : W := mkw 0x23fffffefd4821cc 0x7afffffffc0000cc

def z693 : W := mkw 0x00ec03ec014800c0 0x7cfe03ff037800c0

def z694 : W := mkw 0x88ee2fff87ef0bf5 0x7cfe1fff03ff07f0

def z695 : W := mkw 0x12f7f88013b6fe88 0x7fffff80f3ffffcc

def z696 : W := mkw 0x0001400000009000 0x0301e0000000f800

def z697 : W := mkw 0x0002280204000000 0x004660470c000000

def z698 : W := mkw 0x0000000900410050 0x0400000000c700f0

def z699 : W := mkw 0x23ffff7eec584544 0x7afffffffc780700

def z700 : W := mkw 0x12fff9a803fedec0 0x7fffffb803ffffc0

def z701 : W := mkw 0x04c146d8dbc0b1ee 0xffc1fff8ffc0ffff

def z702 : W := mkw 0x01189538b058654c 0x13399c38f078e70c

def z703 : W := mkw 0x01fc95b8b3fc65cc 0x7fff9fb8f3ffe7cc

def z704 : W := mkw 0x22ef6b664c000000 0x78fe63ff0c000000

def z705 : W := mkw 0x80022c1384030a11 0xda467c7f8c871833

def z706 : W := mkw 0x22f7fc12ec000000 0x72fffc00fc000000

def z707 : W := mkw 0x00e402c903e500f0 0x7cfe03ff03ff00f0

def z708 : W := mkw 0x8400008911432bff 0x8500000000c71fff

def z709 : W := mkw 0x3212bc12a4124e00 0x00001c0000000700

def z710 : W := mkw 0x13ef6db8b3eebbcc 0x084663b8f08718cc

def z711 : W := mkw 0x223ebf76ec000000 0x103e1fbf70000000

def z712 : W := mkw 0x32fffd36a6b6de00 0x7fffffbff3ffff00

def z713 : W := mkw 0x22ffff76ec000000 0xfafffffffc0000ff

def z714 : W := mkw 0x2008036468000000 0x080003ff70000000

def z715 : W := mkw 0x16e542c05ba4b0aa 0xefc1e3c0ff80f8ff

def z716 : W := mkw 0x00ef6f76cc000000 0x7afffffffc000000

def z717 : W := mkw 0x8c00008913efbbff 0x8500000003ffffff

def z718 : W := mkw 0x00ec012402a40000 0x74fe003f03ff0000

def z719 : W := mkw 0x082c03ed016d00f0 0x5c7e03ff00ff00f0

def z720 : W := mkw 0x22d3fe52ec000000 0x7ac7fffffc000000

def z721 : W := mkw 0x84c3688913c3bbff 0xf7c7fc0003c7ffff

def z722 : W := mkw 0x20ec0776ec000000 0x084603fffc000000

def z723 : W := mkw 0x32ffff76eeb4d400 0x7fffffffff78e700

def z724 : W := mkw 0x1213fc128412de00 0x0301fc008c00ff00

def z725 : W := mkw 0x22fdd776ec000000 0x20b983bf70000000

def z726 : W := mkw 0x811895bbb55965dd 0xfff9fffffff8ffff

def z727 : W := mkw 0x011895b8b15865cc 0x7ff9fff8ff78e7cc

def z728 : W := mkw 0x0cec03ed5bed20fa 0xffff83ffffffe0ff

def z729 : W := mkw 0x811895bbb55965dd 0x7fb99fbff378e7cc

def z730 : W := mkw 0x00080532a4000000 0x080003fffc000000

def z731 : W := mkw 0x20080536a4000000 0x080003bff0000000

def z732 : W := mkw 0x2aed43ed4bed00f0 0x7cfe03ff03ff00f0

def z733 : W := mkw 0x080801a903ed00f0 0x7cfe03ff03ff00f0

def z734 : W := mkw 0x32ffff76ec364e00 0x7fffffffff7fe700

def z735 : W := mkw 0x09f49655b2b5653c 0x03479c47f087e73c

def z736 : W := mkw 0x082c012d006d0050 0x5c3e003f007f00c0

def z737 : W := mkw 0x04e542c05ba4b0aa 0xefc7e3c0ff87f8ff

def z738 : W := mkw 0x22e76e56cc000000 0x7ac7fffffc000000

def z739 : W := mkw 0x002c012400240000 0x103e003f007f0000

def z740 : W := mkw 0x88ee2ff687ae0ba5 0xa3b87f808f381f0f

def z741 : W := mkw 0x082c01ad016d00f0 0x103e003f007f00f0

def z742 : W := mkw 0x00189532a4000000 0x7ab99ffffc000000

def z743 : W := mkw 0x011895b8b15865cc 0xffb99ff8ff78e7ff

def z744 : W := mkw 0x001895b0b1106488 0x7fb99fb8f378e7cc

def z745 : W := mkw 0x32f7f80606b6de00 0x77fffc0703ffff00

def z746 : W := mkw 0x082c036d006d0050 0x183e03ff007f0000

def z747 : W := mkw 0x011895b8b15865cc 0x7ff9ffb8f3f8ffcc

def z748 : W := mkw 0x84c36edbdfc3bbff 0x30879fbf7347e700

def z749 : W := mkw 0x00c1424048000000 0x7ac7e3fffc000000

def z750 : W := mkw 0x08ec03ed03ed00f0 0x147e007f03ff00f0

def z751 : W := mkw 0x0d00008913fdf5fe 0x8500000003ffffff

def z752 : W := mkw 0x08ed436d486d0050 0x7affe3fffc7f0000

def z753 : W := mkw 0x32ffff76eeb6de00 0x77ffffbf73ffff00

def z754 : W := mkw 0x32ffff76eeb6de00 0xffffffffffffffff

def z755 : W := mkw 0x011891a8315865cc 0x77b99f807378e7cc

def z756 : W := mkw 0x08ec036502a50030 0x7cfe03ff03ff0030

def z757 : W := mkw 0x0400008913c1b0fa 0x8500000003c7f8ff

def z758 : W := mkw 0x22ffff76ee800000 0x7effffffff800000

def z759 : W := mkw 0x011895b9b15965dc 0xffffffffffffffff

def z760 : W := mkw 0x22ffff76ec000000 0xfbfffffffc00180f

def z761 : W := mkw 0x091895bdb15965dc 0x7fb99fbff378e7cc

def z762 : W := mkw 0x08ed43ed4bed00f0 0xffffe3ffffff18ff

def z763 : W := mkw 0x051895b8b15865ee 0xffb99fb8f378e7ff

def z764 : W := mkw 0x32ffff76eeb4d400 0x7effffffffffe000

def z765 : W := mkw 0x22fdd36468000000 0x28b983ff70000000

def z766 : W := mkw 0x08ec03ed03ed00f0 0x74fe03bf03ff0000

def z767 : W := mkw 0x08e4024d02e50070 0x7cfe007f03ff00f0

def z768 : W := mkw 0x011895b8b15865cc 0xffb99fb8f3f8ffff

def z769 : W := mkw 0x08ec036d02ed0070 0x103e003f007f0000

def z770 : W := mkw 0x0c2d412d586db05a 0x933fe03ffc7ff80f

def z771 : W := mkw 0x1236b80002b6de00 0x577e7c0003ffff00

def z772 : W := mkw 0x04c142c05b80b0aa 0xffc7e3c0ffc7f8ff

def z773 : W := mkw 0x2a13fc9befed00f0 0x0601fc00ffff00f0

def z774 : W := mkw 0x20ec036468000000 0x78fe03ff70000000

def z775 : W := mkw 0x20080776ec000000 0x880003fffc0000ff

def z776 : W := mkw 0x810805b9b14921dd 0x880003b8f00000ff

def z777 : W := mkw 0x02f7fe52cc000000 0x7afffffffc000000

def z778 : W := mkw 0x263ebdb6b780b0aa 0x953e1c3f0380f8ff

def z779 : W := mkw 0x010805b9b14921dc 0x080003fff00000fc

def z780 : W := mkw 0x1636bac059366eaa 0x983e1fc0fc7f07ff

def z781 : W := mkw 0x36ffff76eea69a22 0xfafffffffc871833

def z782 : W := mkw 0x200a2f76ec000000 0x18061ffffc000000

def z783 : W := mkw 0x003c9534a0000000 0x7abf9fbff0000000

def z784 : W := mkw 0x08ec03ed03ed00f0 0x38be03ff037f00f0

def z785 : W := mkw 0x08ec036d006d0050 0x107e007f007f0000

def z786 : W := mkw 0x32fffb646ab6de00 0x7fffffff73ffff00

def z787 : W := mkw 0x011895b0b1186488 0x7fb99fb8f378e700

def z788 : W := mkw 0x08ec03ed13ed20f8 0x7cff83ff73ffe0f0

def z789 : W := mkw 0x00ed43644aa49000 0x7fffe3fffffff800

def z790 : W := mkw 0x0ce5408913edb0fa 0xf7ffe00003fff8ff

def z791 : W := mkw 0x0010900000124e00 0x77b99c0003ffff00

def z792 : W := mkw 0x32ef6f76eea69a00 0x084663fffc871800

def z793 : W := mkw 0x20c94776ec000000 0x288183fffc000000

def z794 : W := mkw 0x0cc142c05bacb0aa 0xefc1e3c0ffb8f8ff

def z795 : W := mkw 0x12fffb644ab6de00 0x7fffffffffffff00

def z796 : W := mkw 0x200a2f76ec020a00 0x5f467ffffcc71f00

def z797 : W := mkw 0x0ced43ed5bed20fa 0xfeffe3ffffff00ff

def z798 : W := mkw 0x08ed43ed03ed00f0 0x7effe3ff03ff00f0

def z799 : W := mkw 0x082c03ed03ed00f0 0x1c3e03ff03ff00f0

def z800 : W := mkw 0x20c94776ee809000 0x6fc1e3ffff80f800

def z801 : W := mkw 0x0010900000104400 0x7fb99f80f378e700

def z802 : W := mkw 0x0018912020104400 0x77b99f807378e700

def z803 : W := mkw 0x22ffff76ee800020 0x7afffffffc800030

def z804 : W := mkw 0x16f7f8004ab6de02 0xf7fffc000fffff03

def z805 : W := mkw 0x0010900000104400 0x77ff9c0003ffe700

def z806 : W := mkw 0x22ffff76eea40000 0x7afffffffc870000

def z807 : W := mkw 0x32ffff76eeb6de00 0x7affffffff7fe700

def z808 : W := mkw 0x04c142c05b80b0aa 0x8b41e3c0fc80f8ff

def z809 : W := mkw 0x00ec01a903ed00d0 0x7cfe03ff03ff00f0

def z810 : W := mkw 0x08ec03ed13ed20f8 0x7dfe03ff03ffe0fc

def z811 : W := mkw 0x0c000089114920fa 0x80000000000000ff

def z812 : W := mkw 0x23e76ace5d5865cc 0x054660470f78e7cc

def z813 : W := mkw 0x0008012900490050 0x103e003f007f0000

def z814 : W := mkw 0x00022c1284020a00 0xdf467c7f8cc71fff

def z815 : W := mkw 0x323ebd36a4364e00 0x7fbf9fbff37fe700

def z816 : W := mkw 0x0012b80000124e00 0x77bf9c00037fe700

def z817 : W := mkw 0x8ce76a474ea79a33 0x804660470c871833

def z818 : W := mkw 0x082c01ad016d00d0 0x7cfe03ff03ff00f0

def z819 : W := mkw 0x00022e52cc000000 0x5a467ffffc000000

def z820 : W := mkw 0x040140805900b08a 0xefc1e3c0ff80f8ff

def z821 : W := mkw 0x04022c929780b0aa 0xdf467c7f8f80f8ff

def z822 : W := mkw 0x011895b8b15865cc 0x7fff9fb8f3ffe7cc

def z823 : W := mkw 0x08ec03ed03ed00f0 0x7fff83ff03ffe0f0

def z824 : W := mkw 0x08ec03ed4bed00f0 0x7cfe03ffffff00f0

def z825 : W := mkw 0x323ebf76ec364e00 0x183e1ffffc7f0700

def z826 : W := mkw 0x16f7f80002b6de22 0xf7fffc0003ffff33

def z827 : W := mkw 0x893ebd3fa47f4f55 0x103e1c3f007f0700

def z828 : W := mkw 0x22ffff76ec000000 0x38bf9ffffc000000

def z829 : W := mkw 0x22fdd36468000000 0x30bf83bf70000000

def z830 : W := mkw 0x011895bab55865cc 0x7fb99fffff78e7cc

def z831 : W := mkw 0x011895b8b15865cc 0x2bb99fb8f338e7cc

def z832 : W := mkw 0xa2fdd36d68430b55 0xa5b9838070c71fff

def z833 : W := mkw 0x22ffff76ee809000 0xffffffffff80f8ff

def z834 : W := mkw 0x08ed43ed4bed90f0 0x7fffe3fffffff8f0

def z835 : W := mkw 0x22fffb666c000000 0x78ffe3ff7c000000

def z836 : W := mkw 0x090805bdb14921dc 0x080003bff00000cc

def z837 : W := mkw 0x1a1bfbed015bdef0 0x0b01ffff0000fff0

def z838 : W := mkw 0x011891a8315864c8 0x7fb99fb87378e7c0

def z839 : W := mkw 0x1c00008913fffefa 0x8500000003ffffff

def z840 : W := mkw 0x80022c1b84430b55 0xffc7fc7f8fc7ffff

def z841 : W := mkw 0x040142c05900b0aa 0xcf41e3c0fc80f8ff

def z842 : W := mkw 0x090805b9b14921fc 0x080003b8f00000fc

def z843 : W := mkw 0x04e542c05ba4b0aa 0xeff9e3c0ffb8f8ff

def z844 : W := mkw 0x12f7fa404ab6de00 0xffffffc0ffffffff

def z845 : W := mkw 0x08ec036d02ed0070 0x74fe007f03ff0030

def z846 : W := mkw 0x26ffff76ee809022 0xfffffffffc8018ff

def z847 : W := mkw 0x0cec03ed5bedb0fa 0xfdfe03fffffff8ff

def z848 : W := mkw 0x85d3fed2ff92ffaf 0xefc1ffc0ff80ffff

def z849 : W := mkw 0x8c0807ffdd4921ff 0x880003fffc0000ff

def z850 : W := mkw 0x00ec03e403a400a0 0x7cfe03ff03ff00f0

def z851 : W := mkw 0x9212bc1284124f05 0x83007c008c001f0f

def z852 : W := mkw 0x00c36e52ce829a00 0x7fc7ffffffc7ff00

def z853 : W := mkw 0x00e5400902e59050 0xffffe07f8ffff8ff

def z854 : W := mkw 0x000805b8914821cc 0x7fb99fb8f378e7cc

def z855 : W := mkw 0x001895b8a15844c0 0x7fb99fb8f378e7c0

def z856 : W := mkw 0x082c01ad116d20d8 0x7fbf83bff37fe0cc

def z857 : W := mkw 0x1237f8000036de00 0x77bffc00037fff00

def z858 : W := mkw 0x082c01ad016d00d0 0x183e03bf007f00c0

def z859 : W := mkw 0x0ced43ed4bed90f2 0x7cfe03ff03ff00f0

def z860 : W := mkw 0x0ced436d4aed9072 0x907e607f0cff1833

def z861 : W := mkw 0x08ec03ed03ed00f0 0xfdfe03ff03ff18ff

def z862 : W := mkw 0x12f7f80002b6de00 0x30fffc0003ffff00

def z863 : W := mkw 0x22ffff76ec000000 0x78ff9fff70000000

def z864 : W := mkw 0x000801a9014900d0 0x7cbe03bf037f00c0

def z865 : W := mkw 0x12f5d00002b6de00 0x77b99c0003ffff00

def z866 : W := mkw 0x12f7f80002b6de00 0x7ffffc408fffff00

def z867 : W := mkw 0x09000089115965fc 0x050000000378e7fc

def z868 : W := mkw 0x04c142c05b80b0aa 0xfff9e3c0fff8f8ff

def z869 : W := mkw 0x04e542c95be5b0fa 0xffffe3fffffff8ff

def z870 : W := mkw 0x0ced43ed5bedb0fa 0x7effe3ffffffe0f0

def z871 : W := mkw 0x08ec03ed13ed20f8 0xffffe3fffffff8ff

def z872 : W := mkw 0x011895b8b15865cc 0x38b99fb8f378e7cc

def z873 : W := mkw 0x3313fc12fc12ff0c 0x0301fc00fc00ff0c

def z874 : W := mkw 0x02fffd32a4000000 0x7afffffffc000000

def z875 : W := mkw 0x00ec0774a0000000 0x78fe03fff0000000

def z876 : W := mkw 0x32ffff76ec364e00 0x7ffffffffcff1f00

def z877 : W := mkw 0x811895bbb55965dd 0xffff9fffffffe7ff

def z878 : W := mkw 0x22ffff76ee809000 0x7affffffff00e000

def z879 : W := mkw 0x08ec03ed03ed01f4 0x7dfe03ff03ff07fc

def z880 : W := mkw 0x22ffff76ec000000 0x30ffffff7c000000

def z881 : W := mkw 0x32f7f8024eb6de00 0x77fffc000fffff00

def z882 : W := mkw 0x32ffff76ec029a00 0x7afffffffc001800

def z883 : W := mkw 0x1236b80000364e00 0x30bf9c00037fe700

def z884 : W := mkw 0x30080776eeb6de00 0x0d0003ffffffff00

def z885 : W := mkw 0x0008012900490050 0x5c7e007f00ff00f0

def z886 : W := mkw 0x12f6b80002b64e00 0x77ff9c0003ffe700

def z887 : W := mkw 0x09ec03ed13ed21fc 0x7cfe03ff03ff00fc

def z888 : W := mkw 0x26ffff76ec000022 0xfafffffffc000033

def z889 : W := mkw 0x0cec03ed13ed20fa 0xfcfe03ff03ff00ff

def z890 : W := mkw 0x12f7f80002b6de00 0xf7fffc400fffff33

def z891 : W := mkw 0x223ebd36a4000000 0x30bf9fbf70000000

def z892 : W := mkw 0x05d9d778ead8d566 0x90787c780cf81f33

def z893 : W := mkw 0x080803ed014900f0 0x7cfe03ff03ff00f0

def z894 : W := mkw 0x9400008913f7ffff 0x8500000003ffffff

def z895 : W := mkw 0x08ec012d006d0050 0x70fe003f007f0000

def z896 : W := mkw 0xb213fc12ec12df05 0x8301fc00fc00ff0f

def z897 : W := mkw 0x22ffff76ee829a00 0x7fffffffffc7ff00

def z898 : W := mkw 0x0ced43ed5bedb0fa 0xfcfe63ffffff18ff

def z899 : W := mkw 0x0c00008913ed20fa 0x8400000003ff00ff

def z900 : W := mkw 0x0ced43ed13edb0fa 0xffffe3ff03fff8ff

def z901 : W := mkw 0x3213fc12ec124e00 0x0201fc00fc000700

def z902 : W := mkw 0x3ae76a474ea79a30 0x004660470c871830

def z903 : W := mkw 0x22ffff76ec000000 0x7efffffffc8000f0

def z904 : W := mkw 0x01189530b010650c 0x7fb99fb8f378e70c

def z905 : W := mkw 0x082c01ad03ed00f0 0x7cbe03bf03ff00f0

def z906 : W := mkw 0x082c012d006d0050 0x547e003f00ff0000

def z907 : W := mkw 0x040002c0590020aa 0xefc1e3c0ff80f8ff

def z908 : W := mkw 0x12f7f80002b6de00 0x72fffc00037fe700

def z909 : W := mkw 0x81000089115965dd 0x850000000378e7ff

def z910 : W := mkw 0x8112bc12a4124f05 0x00001c0000000700

def z911 : W := mkw 0x00ec03ed014900d0 0x7cfe03ff03ff00f0

def z912 : W := mkw 0x96e76a434ea79a33 0x804660470c871833

def z913 : W := mkw 0x0ced43ed4bed90f2 0xfeffe3ffffff18f3

def z914 : W := mkw 0x8500008913dbffff 0x8500000003ffffff

def z915 : W := mkw 0x040140805b80b0aa 0xef81e380ff80f8ff

def z916 : W := mkw 0x12f7f80002b6de00 0x7fffff80f3ffff00

def z917 : W := mkw 0x81000089114921dd 0x80000000000000ff

def z918 : W := mkw 0xa10807fffd4921dd 0x880003fffc0000ff

def z919 : W := mkw 0x36ffff76eeb6de22 0xffffffffffffff33

def z920 : W := mkw 0x12e76a404aa69a00 0x004660400c871800

def z921 : W := mkw 0x933ebd3ba47f4f55 0x103e1c3f007f0700

def z922 : W := mkw 0x08ec03ed03ed90f0 0x7dfe03ff03fff8f0

def z923 : W := mkw 0x1af7fa4402b6de20 0x77fffc0003ffff00

def z924 : W := mkw 0x8112b889115b6fdd 0xf7fffc0003ffffff

def z925 : W := mkw 0x082c012d006d0050 0x183e007f007f00f0

def z926 : W := mkw 0x811ab9a3351b6e99 0xa0ffe3c77fbff833

def z927 : W := mkw 0x32ffff76ec344400 0x7afffffffc380000

def z928 : W := mkw 0x24c94776ee809022 0x884063fffc801833

def z929 : W := mkw 0x0ced43ed4bed90f2 0xfffe63ff8fff18ff

def z930 : W := mkw 0x12f7f80002b6de00 0x7ffffc4003fffff0

def z931 : W := mkw 0x221bfd32ec000000 0x7afffffffc000000

def z932 : W := mkw 0x92f5d41b86f5d555 0xa8b9807f8f38e0ff

def z933 : W := mkw 0x24080776ec000022 0x880003fffc000033

def z934 : W := mkw 0x1012b80002b6de00 0x77fffc0003ffff00

def z935 : W := mkw 0x082c012d006d0050 0x78be03bf007f0000

def z936 : W := mkw 0x00189774a0000000 0x7ab99ffff0000000

def z937 : W := mkw 0x22ffff76ec000000 0x7ffffffffc801800

def z938 : W := mkw 0x08ec01ad03ed00f0 0x74fe003f03ff00f0

def z939 : W := mkw 0xa0080776ec000105 0x880003fffc00000f

def z940 : W := mkw 0x22ffff76eeb44400 0x7fffffffffffe700

def z941 : W := mkw 0x011895b0b118658c 0x6fb99f80f338e7cc

def z942 : W := mkw 0x12f7fe52ceb6de00 0x7fffffffffffff00

def z943 : W := mkw 0x08ec036d02ed0050 0x7cfe03ff03ff0000

def z944 : W := mkw 0x81000089114b2bdd 0x8500000000c71fff

def z945 : W := mkw 0x0c2c01ad13edb0fa 0x953e003f03fff8ff

def z946 : W := mkw 0x1ee76a454aa79a32 0x804660470c871833

def z947 : W := mkw 0x8400008913c1b1ff 0x850000000380f8ff

def z948 : W := mkw 0x08ec03ed03ed00f0 0x30fe03ff03ff0030

def z949 : W := mkw 0x12f7f80002b6de00 0x74ff9c0003ffe700

def z950 : W := mkw 0x011895b9b15965dc 0x7fbf9fbff37fe7cc

def z951 : W := mkw 0x1213f8000012de00 0x77fffc0003ffff00

def z952 : W := mkw 0x22ef6b664c000000 0x7affe3fffc000000

def z953 : W := mkw 0xb2ffff76ec12df05 0xfbfffffffc00ff0f

def z954 : W := mkw 0x0cec03ed13edb0fa 0x7cfe03ff03ffe0f0

def z955 : W := mkw 0x00ec036400240000 0x78fe03ff007f0000

def z956 : W := mkw 0x32f7fa444ab6de00 0x77fffc0003ffff00

def z957 : W := mkw 0x04c142c05b80b0aa 0xffc1ffc0ffc0ffff

def z958 : W := mkw 0x01000089115965dc 0x0500000003ffe7fc

def z959 : W := mkw 0x10e6280002b6de00 0x77fe7c0003ffff00

def z960 : W := mkw 0x00ec036d02e50050 0x7cfe03ff03ff00f0

def z961 : W := mkw 0x08ec012d02ed0050 0x30be003f037f0000

def z962 : W := mkw 0x00ec03ec03ec00c0 0x7cfe03ff03ff00c0

def z963 : W := mkw 0x00189538a0504544 0x7fb99fb8f378e7cc

def z964 : W := mkw 0x26ffff76ee809022 0x7afffffffc000000

def z965 : W := mkw 0x12fffd32a6b6de00 0x7fffffffffffff00

def z966 : W := mkw 0x223ebf76ec000000 0x5a7e7ffffc000000

def z967 : W := mkw 0x011895b8b15865cc 0x27b99f80f378e7cc

def z968 : W := mkw 0x1236b80002b6de00 0x103e1c00037fe700

def z969 : W := mkw 0x810805bbb54921dd 0x080003bff00000cc

def z970 : W := mkw 0x20080776ec000000 0xcf4063fffc8018ff

def z971 : W := mkw 0x082c012d02ed0050 0x143e003f03ff0000

def z972 : W := mkw 0x0800008913ed20f8 0x0500000003ffe0fc

def z973 : W := mkw 0x00189530a0000000 0x7aff9ffff0000000

def z974 : W := mkw 0x08ed43ed03ed90f0 0x7cfe63ff03ff18f0

def z975 : W := mkw 0x00e4000002a40000 0x7cfe007f03ff0000

def z976 : W := mkw 0x0c00008913edb0fa 0x0400000003ffe0f0

def z977 : W := mkw 0x290807fffd4921fc 0x080003fffc0000fc

def z978 : W := mkw 0x00fdd774e8000000 0x7afffffffc000000

def z979 : W := mkw 0x12f7fa4002b6de00 0x7fffffc003ffff00

def z980 : W := mkw 0x9613fc12dc12ff0f 0x8301fc00fc00ff0f

def z981 : W := mkw 0x082c03ed016d00f0 0x7cbe03ff037f00f0

def z982 : W := mkw 0x32e76a444aa69a00 0x0046600000871800

def z983 : W := mkw 0x12f7f8004ab6de00 0x77fffc00ffffff00

def z984 : W := mkw 0x00ed436448000000 0x78ff83ff70000000

def z985 : W := mkw 0x00c142c059002088 0xefc1e3c0ff80f8ff

def z986 : W := mkw 0x26ffff76ee809022 0xffffffffff80f833

def z987 : W := mkw 0x00ec036448000000 0x78fe03fffc000000

def z988 : W := mkw 0x16f7fa404ab6de22 0x77fffc0003ffff00

def z989 : W := mkw 0x011895b8b15865cc 0x77b99fb87378e700

def z990 : W := mkw 0x2affff76eea40020 0x7afffffffc000000

def z991 : W := mkw 0x32fdd3646ab4d400 0x7cff83ff73ffe000

def z992 : W := mkw 0x26e542c45b80b0aa 0xefc1e3c0ff80f8ff

def z993 : W := mkw 0x001abd32a4000000 0x7abf9fbff0000000

def z994 : W := mkw 0x08ed43ed4bed00f0 0x7cfe63ff0fff00f0

def z995 : W := mkw 0x0cec03ed03ed90f2 0xfcfe03ff03ff18f3

def z996 : W := mkw 0x92d3fc128692df05 0xefc1fc408f80ffff

def z997 : W := mkw 0x36e76a464ea69a22 0x804660470c871833

def z998 : W := mkw 0x22ffff76ec020a00 0x7afffffffc871800

def z999 : W := mkw 0x001abd32a4124e00 0x7fffffffffffff00

def z1000 : W := mkw 0x011895b8b15865cc 0xffb9ffb8ff78ffcf

def z1001 : W := mkw 0x00c142404a809000 0xefc1e3c0ff80f8ff

def z1002 : W := mkw 0x08ec03ed03ed00f0 0x7efe63ff8fff00f0

def z1003 : W := mkw 0xa2ffff76ec000105 0xfafffffffc00000f

def z1004 : W := mkw 0xa00a2f76ec020b05 0x8b007ffffc001f0f

def z1005 : W := mkw 0x0002280900430a50 0xdf467c7f8cc71fff

def z1006 : W := mkw 0x20080776ec000000 0x4a4063fffc000000

def z1007 : W := mkw 0x011895b9b15965dc 0x7fb99fb8f3ffe7fc

def z1008 : W := mkw 0x32f7f8006ab6de00 0x77fffc0073ffff00

def z1009 : W := mkw 0x00c803e903c900f0 0x7cfe03ff03ff00f0

def z1010 : W := mkw 0x00f6b80002b64e00 0x77fffc0003ffff00

def z1011 : W := mkw 0x32ffff76ec12de00 0x7fffffffff78ff00

def z1012 : W := mkw 0x08ec036d006d0050 0x30be03bf007f0000

def z1013 : W := mkw 0x8112bc12a4124f05 0x83007c008c001f0f

def z1014 : W := mkw 0x04e542c05b80b0aa 0xffffe3c0ff80f8ff

def z1015 : W := mkw 0xb23ebd3fa4774f55 0x103e1c3f007f0700

def z1016 : W := mkw 0x22ffff76ec000000 0xfafffffffc801833

def z1017 : W := mkw 0x221bff76ec000000 0x7ab9fffffc000000

def z1018 : W := mkw 0x36f7fa464eb6de22 0xf7fffc470fffff33

def z1019 : W := mkw 0x20080776ec000000 0x000003bf70000000

def z1020 : W := mkw 0x011895b0b118658c 0x20b99f807338e700

def z1021 : W := mkw 0x08e4008903ed00f0 0x7cfe007f03ff00f0

def z1022 : W := mkw 0x08ec03ed03ed00f0 0x7ffe1fff03ff07f0

def z1023 : W := mkw 0x32ffff76eeb4d400 0x7fffffffffb8f800

def z1024 : W := mkw 0x32ffff76eeb6de00 0x7afffffffcff1f00

def z1025 : W := mkw 0x08ec036d02ed0070 0x5c7e007f00ff00f0

def z1026 : W := mkw 0x0d0807fdf94921fe 0x880003fffc0000ff

def z1027 : W := mkw 0x04c142c05b80b0aa 0xa8c1e3c0ff80f8ff

def z1028 : W := mkw 0x12f7f80002b6de00 0x33bffc00037fff00

def z1029 : W := mkw 0x01189538a0584544 0x7fb99fb8f378e700

def z1030 : W := mkw 0x0cec03ed13edb0fa 0xfffe63ff8ffff8ff

def z1031 : W := mkw 0x04c142c05b80b0aa 0xab81e3c0ff00f8ff

def z1032 : W := mkw 0x0ced43ed5bedb0fa 0xfcff83ffffffe0ff

def z1033 : W := mkw 0x09000089117d65dc 0x05000000037fe7cc

def z1034 : W := mkw 0xa33ebd3fa45b4f55 0x103e1c3f007f0700

def z1035 : W := mkw 0x08ed43ed03ed90f0 0x7cff83ff03ffe0f0

def z1036 : W := mkw 0xa2ffff76ec020b05 0xfffffffffcc71f0f

def z1037 : W := mkw 0x08ec01ad03ed00d0 0x7cfe03bf03ff00c0

def z1038 : W := mkw 0x12ffff74a2b6de00 0x7ffffffff3ffff00

def z1039 : W := mkw 0x8112bc92b5126f8d 0xefc1ffc0ff80ffff

def z1040 : W := mkw 0x32ffff76ec124e00 0x7afffffffc000700

def z1041 : W := mkw 0x96f7f88913f7ffff 0xf7fffc0003ffffff

def z1042 : W := mkw 0x12f7f80002b6de00 0x77bf9c00037fe700

def z1043 : W := mkw 0x88ec03ed03ed01f5 0xfcfe03ff03ff00ff

def z1044 : W := mkw 0x32ffff76eea69a00 0x7effffffffff1800

def z1045 : W := mkw 0x3213fc12a412de00 0x0301fc000000ff00

def z1046 : W := mkw 0x0010900002b44400 0x77b99c0003ffe700

def z1047 : W := mkw 0x000801a9114920d8 0xffffe3fffffff8ff

def z1048 : W := mkw 0x0034900000344400 0x77bf9c00037fe700

def z1049 : W := mkw 0x22fdd776ec000000 0x6af9e3fffc000000

def z1050 : W := mkw 0x22ffff76ec020a00 0x7bfffffffc001f00

def z1051 : W := mkw 0x12f7fa404ab6de00 0x77fffc400fffff00

def z1052 : W := mkw 0x20189776ec104400 0x7fb99fffff78e700

def z1053 : W := mkw 0x32ffff76ec36de00 0x7bfffffffc7fff00

def z1054 : W := mkw 0x00080774a0000000 0x080003fff0000000

def z1055 : W := mkw 0x08ed412d02ed9050 0x77ffe03f03fff800

def z1056 : W := mkw 0x08ec03ed03ed00f0 0x34be03bf03ff00f0

def z1057 : W := mkw 0xa313fc12fc126f0d 0x8301fc00fc00ff0f

def z1058 : W := mkw 0x040142c05900b0aa 0xef81e3c0ff00f8ff

def z1059 : W := mkw 0x011895b8b15865cc 0x35b99fb87378e7cc

def z1060 : W := mkw 0x12f7f80002b6de00 0x35bf9c0003ffff00

def z1061 : W := mkw 0x082c01ad016d00d0 0x143e003f037f00c0

def z1062 : W := mkw 0x32fdd776eeb4d400 0x28b983ffff38e000

def z1063 : W := mkw 0xa2ffff76ec020b05 0x7afffffffc000700

def z1064 : W := mkw 0x28ec03ed6bed00f0 0x7cfe03ff73ff00f0

def z1065 : W := mkw 0x80022c1b84430b55 0xffc7fffffcc71fff

def z1066 : W := mkw 0x8000008911432bdd 0x8500000003c7ffff

def z1067 : W := mkw 0x22ffff76ec124e00 0x7fffffffffffff00

def z1068 : W := mkw 0x04c142405800b00a 0xefc1e3c0fc80f8ff

def z1069 : W := mkw 0x082c012d006d0050 0x107e007f00ff0030

def z1070 : W := mkw 0x16f7fa404ab6de22 0xffffffc0ffffff33

def z1071 : W := mkw 0x1bf7f88913fffffc 0x77fffc0003fffffc

def z1072 : W := mkw 0x00fc936420000000 0x78ff83ff70000000

def z1073 : W := mkw 0x0ced43ed5bedb0fa 0x7fff83fff3ffe0fc

def z1074 : W := mkw 0x811895bab55865cd 0xffb99fb8ff78e7cf

def z1075 : W := mkw 0x32ffff76eeb6de00 0x7affffffffbff800

def z1076 : W := mkw 0x0dfdd3e47bbcf4aa 0x20b983807338e000

def z1077 : W := mkw 0xa2ffff76ec020b05 0xfffffffffc801fff

def z1078 : W := mkw 0x0010908011106488 0x77b99f807378e700

def z1079 : W := mkw 0x200a2f76ec000000 0x0a007ffffc000000

def z1080 : W := mkw 0x22ffff76ee809000 0x7afffffffc801800

def z1081 : W := mkw 0x223fff76ec000000 0x1a3ffffffc000000

def z1082 : W := mkw 0x011895b0b118658c 0x7bb99fb8f338e70c

def z1083 : W := mkw 0x811895b9b15965dd 0xffb99fb8f378e7ff

def z1084 : W := mkw 0x80022c1b84430b55 0xfffe7c7f8fff1fff

def z1085 : W := mkw 0x0ced43ed5bedb0fa 0xfdfe63ff0ffff8ff

def z1086 : W := mkw 0x0cec03ed4bed00f2 0xfcfe03ff0fff00f3

def z1087 : W := mkw 0x00f5d00002b4d400 0x77fffc0003ffff00

def z1088 : W := mkw 0x011895b8b15865cc 0x33b99fb8f378e70c

def z1089 : W := mkw 0x08ec03ed03ed00f0 0xfcfe03ff8fff00ff

def z1090 : W := mkw 0x12f7f80002b6de00 0xf7fffc008fffff0f

def z1091 : W := mkw 0x082c012d006d0050 0xdf7e607f8cff18ff

def z1092 : W := mkw 0x211895beb55865cc 0x7fb99fbff378e7cc

def z1093 : W := mkw 0x12f7fa404ab6de00 0x77ffff8073ffff00

def z1094 : W := mkw 0x09f4908913fd65fc 0x77ff9c0003ffe7fc

def z1095 : W := mkw 0x0ced43ed4bed90f2 0xffffe3ff0ffff8f3

def z1096 : W := mkw 0x08ec012d02ed0050 0x7cfe007f03ff00f0

def z1097 : W := mkw 0x9100008913ffffdd 0x8500000003ffffff

def z1098 : W := mkw 0x0024000900650050 0x103e003f007f0000

def z1099 : W := mkw 0x08ed43ed03ed90f0 0xffffe3ff8ffff8ff

def z1100 : W := mkw 0x32ffff76ec10d400 0x7afffffffc00e000

def z1101 : W := mkw 0x00000652cc000000 0x080003fffc000000

def z1102 : W := mkw 0x0008036448000000 0x080003fffc000000

def z1103 : W := mkw 0x0c00008913c9b0fa 0x850000000380f8ff

def z1104 : W := mkw 0x082c01ad03ed00f0 0x103e003f037f0000

def z1105 : W := mkw 0x08ec03ed016d00d0 0x7cfe03ff037f00c0

def z1106 : W := mkw 0x12f7f80000364e00 0x77fffc00037fe700

def z1107 : W := mkw 0x04e542c45b80b0aa 0xefc7e3c7ff80f8ff

def z1108 : W := mkw 0x221bff76ec000000 0x5a47fffffc000000

def z1109 : W := mkw 0x01109490b110658c 0x7fb99f80f378e7cc

def z1110 : W := mkw 0x0cec03ed5bed20fa 0x7cfe03ff73ff00f0

def z1111 : W := mkw 0x220b6f76ec000000 0x080063fffc000000

def z1112 : W := mkw 0x22ffff76ec000104 0x7bfffffffc00070c

def z1113 : W := mkw 0x011895b8b15865cc 0x7fff9ffff378e7cc

def z1114 : W := mkw 0x22ef6f76ec000000 0x5a467ffffc000000

def z1115 : W := mkw 0x22ffff76ec009000 0x7bfffffffc00f800

def z1116 : W := mkw 0x23ffff76ec104504 0x7afffffffc000700

def z1117 : W := mkw 0x00e4000902e50050 0x74fe003f03ff0000

def z1118 : W := mkw 0x223c9776ec000000 0x083803fffc000000

def z1119 : W := mkw 0x08ec03e403ac00a0 0x7cfe03ff03ff0000

def z1120 : W := mkw 0x08ec03ed03ed00f0 0x187e03ff00ff00f0

def z1121 : W := mkw 0x00ec036400000000 0x7aff83fff0000000

def z1122 : W := mkw 0x22ffff76ec104400 0x7afffffffc780700

def z1123 : W := mkw 0x20189536a4000000 0x7ab99fbff0000000

def z1124 : W := mkw 0x1237f80002b6de00 0x173ffc0003ffff00

def z1125 : W := mkw 0x1900008913fffffc 0x0500000003fffffc

def z1126 : W := mkw 0x00e7680002a69a00 0x77fffc0003ffff00

def z1127 : W := mkw 0x22ffff76ec000000 0x2ab9fffffc000000

def z1128 : W := mkw 0x09000089114921fc 0x00000000000000fc

def z1129 : W := mkw 0x201abf76ec000000 0x7afffffffc000000

def z1130 : W := mkw 0x32ffff76ec12de00 0x7ffffffffcc7ff00

def z1131 : W := mkw 0x9213fc128412df05 0x0301fc000000ff00

def z1132 : W := mkw 0x32ffff76eeb6de00 0x7bffffffff38ff00

def z1133 : W := mkw 0x22dbff76ec000000 0x6ac1fffffc000000

def z1134 : W := mkw 0x20ee2f76ec000000 0x7afe7ffffc000000

def z1135 : W := mkw 0x20d9d776ec000000 0x7af9fffffc000000

def z1136 : W := mkw 0x12f7f80002b6de00 0x7ffffc0083ffffcc

def z1137 : W := mkw 0x8012bc1284124f05 0x8301fc008c00ff0f

def z1138 : W := mkw 0x20094776ec000000 0x0a01e3fffc000000

def z1139 : W := mkw 0x1efdd3e45bbcf4aa 0x20b983807338e000

def z1140 : W := mkw 0x20080776ec000000 0x5a001ffffc000000

def z1141 : W := mkw 0x12f7f80002b6de00 0x157e7c0003ffff00

def z1142 : W := mkw 0x32d3fe52ee92de00 0x6fc1ffc0ff80ff00

def z1143 : W := mkw 0x04c142c05b80b0aa 0xa781e380ff80f8ff

def z1144 : W := mkw 0x22ffff76ec000000 0x7effffffff780000

def z1145 : W := mkw 0x22ed4776ec000000 0x080003fffc000000

def z1146 : W := mkw 0x08ec03ed03ed00f0 0x7ffe03ff83ff00fc

def z1147 : W := mkw 0x011891a031186488 0x7fb99f80f378e7cc

def z1148 : W := mkw 0x12f7fa4002b6de20 0x77fffc4003ffff30

def z1149 : W := mkw 0x082c012d006d0050 0x74be003f037f0000

def z1150 : W := mkw 0x02f7f80000124e00 0x77fffc0003ffff00

def z1151 : W := mkw 0x08ec03e503ad00b0 0x78fe03ff03bf0030

def z1152 : W := mkw 0x8513fc12fc12ff0f 0x8301fc00fc00ff0f

def z1153 : W := mkw 0x09ec03ed33ed20f8 0x7cfe03ff73ff00f0

def z1154 : W := mkw 0x22fdd36468000000 0x7affe3fffc000000

def z1155 : W := mkw 0x221abf76ec000000 0x08001ffffc000000

def z1156 : W := mkw 0x0ced43ed5bedb0fa 0xfcffe3ff7ffff8f3

def z1157 : W := mkw 0x3613fc12fc12fe0a 0x8301fc00fc00ff0f

def z1158 : W := mkw 0x22ffff76ec000000 0x7ffffffffc0000cc

def z1159 : W := mkw 0x32ffff76eeb6de00 0x30bf9fbf737fe700

def z1160 : W := mkw 0x223ffd36ec000000 0x7abfffbffc000000

def z1161 : W := mkw 0x082c012d02ed0070 0x103e003f00ff0030

def z1162 : W := mkw 0x08ec03ed03ed00f0 0x78fe03ff037f0000

def z1163 : W := mkw 0x08ec036d006d0050 0x7cfe03ff00ff00f0

def z1164 : W := mkw 0x22ef6f76ec000000 0x78fe63fffc000000

def z1165 : W := mkw 0x01109088115865cc 0x7fb99f80f378e7cc

def z1166 : W := mkw 0x10f4900002b6de00 0x77ff9c0003ffff00

def z1167 : W := mkw 0x12f7f80206b6de00 0x77fffc470fffff00

def z1168 : W := mkw 0x011895b8b15865cc 0x7ff99ff8f3f8e7fc

def z1169 : W := mkw 0x12f7f80002b6de00 0xf7fffc0003ffffff

def z1170 : W := mkw 0x1236b80000364e00 0x153e1c00037fe700

def z1171 : W := mkw 0x22ffff76ec240000 0x7afffffffc7f0000

def z1172 : W := mkw 0x082c03ed016d00f0 0x103e03bf007f0000

def z1173 : W := mkw 0x36d3fed2ff92feaa 0xefc1ffc0ff80ffff

def z1174 : W := mkw 0x890807ffb54921fd 0x880003fffc0000ff

def z1175 : W := mkw 0x32ffff76ec260a00 0x7afffffffc070000

def z1176 : W := mkw 0x10d1d00002b6de00 0x77f9fc0003ffff00

def z1177 : W := mkw 0x02f7f80002b44400 0x77fffc0003ffe700

def z1178 : W := mkw 0x80c1424948430b55 0xefc1e3c0fcc71fff

def z1179 : W := mkw 0x22fdd774e8000000 0x7aff9ffff0000000

def z1180 : W := mkw 0x26ffff76ec009002 0xfafffffffc001803

def z1181 : W := mkw 0x223ebf76ec000000 0x7abf9ffffc000000

def z1182 : W := mkw 0x00c002c0138020a8 0xefc1e3c0ff80f8ff

def z1183 : W := mkw 0x040142c05b80b0aa 0x8f01e3c0ff80f8ff

def z1184 : W := mkw 0x02ffff74a0000000 0x7afffffff0000000

def z1185 : W := mkw 0x0024000900650050 0x5c7e007f00ff00f0

def z1186 : W := mkw 0x011891a031186488 0x23b99f807338e700

def z1187 : W := mkw 0x02fffb6448000000 0x7afffffffc000000

def z1188 : W := mkw 0x091895b9b15965fc 0x7fb99fb8f378e7fc

def z1189 : W := mkw 0x36fdd3e47bb4f4aa 0x20b983807338e000

def z1190 : W := mkw 0x04c142c05ba4b0aa 0xefc1e3c0fffff8ff

def z1191 : W := mkw 0x22fdd776ec000000 0x7ab99ffffc000000

def z1192 : W := mkw 0x850807fbfd4921ff 0x880003fffc0000ff

def z1193 : W := mkw 0x0ced43ed5bedb0fa 0x30bf83bf737fe000

def z1194 : W := mkw 0x22ffff76ec000000 0x7abf9fbff0000000

def z1195 : W := mkw 0x00c140801380b088 0xefc1e3c0ff80f8ff

def z1196 : W := mkw 0xa2ffff76ec020a01 0xfafffffffc001803

def z1197 : W := mkw 0x32ffff76eea49000 0x7afffffffc000000

def z1198 : W := mkw 0x20ed4776ec000000 0x7affe3fffc000000

def z1199 : W := mkw 0x00dbff72ec000000 0x7afffffffc000000

def z1200 : W := mkw 0x20080776ec000000 0x78b803fffc000000

def z1201 : W := mkw 0x22ffff76ec000000 0x187e7ffffc000000

def z1202 : W := mkw 0x22ffff76ec104400 0x7affffffff38e000

def z1203 : W := mkw 0x082c012d006d0050 0x143e003f00ff00f0

def z1204 : W := mkw 0x08ec03ed13ed20f8 0x7cfe03fff3ff00fc

def z1205 : W := mkw 0x223ebd36a4000000 0x7afffffffc000000

def z1206 : W := mkw 0x00c14652cc000000 0x6ac1e3fffc000000

def z1207 : W := mkw 0x1010900000364e00 0x77b99c00037fe700

def z1208 : W := mkw 0x22febf76ec000000 0x78fe1ffffc000000

def z1209 : W := mkw 0x32ffff76ee92de00 0x7fffffffff80ff00

def z1210 : W := mkw 0x08ec03ed03ed00f0 0x7cbe03bf037f00c0

def z1211 : W := mkw 0x222e2f76ec000000 0x080603fffc000000

def z1212 : W := mkw 0x22ef6f76ec000000 0x6ac7e3fffc000000

def z1213 : W := mkw 0x1236b80002b6de00 0x77bf9c0003ffff00

def z1214 : W := mkw 0x2219d776ec000000 0x080183fffc000000

def z1215 : W := mkw 0x0ced43ed5bedb0fa 0x7fffe3ff73fff8f0

def z1216 : W := mkw 0x22fffd36a4000000 0x7affffbff0000000

def z1217 : W := mkw 0x22ffff76ec000000 0x32bfffbffc000000

def z1218 : W := mkw 0x08ed43ed13edb0f8 0x7fffe3fff3fff8fc

def z1219 : W := mkw 0x08ec03ed03ed00f0 0x7eff83fff3ff00f0

def z1220 : W := mkw 0x1213f80002b6de00 0x77b9fc0003ffff00

def z1221 : W := mkw 0x0000041980410154 0xdf467c7f8cc71fff

def z1222 : W := mkw 0x04ed43e45ba4b0aa 0xffffe3fffffff8ff

def z1223 : W := mkw 0x08ec036d02ed0070 0x78fe03ff00ff0030

def z1224 : W := mkw 0x32ffff76eea69a00 0x7ffffffffcc71f00

def z1225 : W := mkw 0x20080776ec000000 0x584603fffc000000

def z1226 : W := mkw 0x0900008913ed21fc 0x0400000003ff00fc

def z1227 : W := mkw 0x0c2c03ed596d20fa 0x983e03fffc7f00ff

def z1228 : W := mkw 0x04c142c05b80b0aa 0xffc7e3ffff80f8ff

def z1229 : W := mkw 0x22ffff76eea60a00 0x7fffffffffff1f00

def z1230 : W := mkw 0x20189776ec000000 0x18381ffffc000000

def z1231 : W := mkw 0x0000000900410050 0x7cfe007f03ff00f0

def z1232 : W := mkw 0x011891a031186488 0x30b99f807378e700

def z1233 : W := mkw 0x81000089115b6fdd 0x05000000037fe7cc

def z1234 : W := mkw 0x08ec03ed03ed00f0 0xfcfe63ff0fff18f3

def z1235 : W := mkw 0x0900008913fd64f8 0x0400000003ffe0f0

def z1236 : W := mkw 0x082c012d006d0050 0x587e007f007f0000

def z1237 : W := mkw 0x321bff76ec12de00 0x0b01fffffc00ff00

def z1238 : W := mkw 0xb2e76a474ea79a11 0x804660470c871833

def z1239 : W := mkw 0x20080776ec000000 0x6a8183fffc000000

def z1240 : W := mkw 0x20ec0776ec000000 0x28b803fffc000000

def z1241 : W := mkw 0x80022c1b84430b55 0x98467c7f8cc71fff

def z1242 : W := mkw 0x22ffff76ee90d400 0x7ffffffffff8ff00

def z1243 : W := mkw 0x00d3f8000292de00 0x77fffc0003ffff00

def z1244 : W := mkw 0x22ffff76ec000000 0x0a47fffffc000000

def z1245 : W := mkw 0x20ec0776eea40000 0x7cfe03ffffff0000

def z1246 : W := mkw 0x80022c1b84430b55 0x95467c7f0cc71fff

def z1247 : W := mkw 0x9313fc12b412ff0d 0x8301fc00fc00ff0f

def z1248 : W := mkw 0x200a2f76ec000000 0x084663fffc000000

def z1249 : W := mkw 0x011895b9b15965dc 0x7fb99ffff378e7fc

def z1250 : W := mkw 0x22ffff76ec000000 0x7ffffffffc400700

def z1251 : W := mkw 0x22ffff76ec000000 0x72ffffbf70000000

def z1252 : W := mkw 0x80022c1b84430b55 0x8b467c7f8c871fff

def z1253 : W := mkw 0x12f7fa4402b6de00 0x77fffc4703ffff00

def z1254 : W := mkw 0x20c94776ec000000 0x084063fffc000000

def z1255 : W := mkw 0x082c036d006d0070 0x103e007f007f0030

def z1256 : W := mkw 0x040000801380b0aa 0xefc1e3c0ff80f8ff

def z1257 : W := mkw 0x9212bc1284124f05 0x00001c0000000700

def z1258 : W := mkw 0x12f5d00002b4d400 0x77ff9c0003ffe700

def z1259 : W := mkw 0x20c80776ec000000 0x68c003fffc000000

def z1260 : W := mkw 0x202c0776ec000000 0x183e03fffc000000

def z1261 : W := mkw 0x2affff76ec2c0000 0x7afffffffc380000

def z1262 : W := mkw 0x00109498915065cc 0x7fb99fb8f378e7cc

def z1263 : W := mkw 0x22fdd776ec000000 0x78ff83fffc000000

def z1264 : W := mkw 0x20189776ec000000 0x0a019ffffc000000

def z1265 : W := mkw 0x082c01ad016d00d0 0x30be03bf037f0000

def z1266 : W := mkw 0x12f7f80002b6de00 0x27b9fc0003ffff00

def z1267 : W := mkw 0x32ffff76eeb6de00 0x7bfffffffc87ff00

def z1268 : W := mkw 0x93f7f88913ffffdd 0xf7fffc0003ffffff

def z1269 : W := mkw 0x8112bc12b4126f0d 0x03019c00f000e70c

def z1270 : W := mkw 0x96d3fed2df92ffaf 0xefc1ffc0ff80ffff

def z1271 : W := mkw 0x22ffff76ec020a00 0xfffffffffcc71fff

def z1272 : W := mkw 0x00c9436448000000 0x6ac1e3fffc000000

def z1273 : W := mkw 0x23ffff76ec184400 0x7afffffffc380000

def z1274 : W := mkw 0x011895b8b15865cc 0x7cb99fb87378e7c0

def z1275 : W := mkw 0x082c01ad03ed00f0 0x5c7e007f03ff00f0

def z1276 : W := mkw 0x001891a8115864c8 0x7fb99fb8f378e7cc

def z1277 : W := mkw 0x22ffff76ec000000 0x7efffffffcc70000

def z1278 : W := mkw 0x22fffb6468000000 0x7affffff70000000

def z1279 : W := mkw 0x0cec03ed5bed20fa 0xfffe63ffffff18ff

def z1280 : W := mkw 0x92f7f80206b6de01 0xf7fffc000fffff03

def z1281 : W := mkw 0x8900008913ff6ffd 0x8500000003ffffff

def z1282 : W := mkw 0x08ec03ed03ed00f0 0x7ffe63ff03ff18f0

def z1283 : W := mkw 0x22ffff76eea40000 0x7affffffff380000

def z1284 : W := mkw 0x22ffff76ec000000 0x28ffe3fffc000000

def z1285 : W := mkw 0x32ffff76eea69a00 0x7fffffffff87f800

def z1286 : W := mkw 0x04c943e95bc9b0fa 0xffffe3fffffff8ff

def z1287 : W := mkw 0x08ec03ed03ed00f0 0x28fe03ff03bf00f0

def z1288 : W := mkw 0x08ed43ed4bed00f0 0x7cff83ff73ff00f0

def z1289 : W := mkw 0x04c142c05900b0aa 0xebc1e3c0fc00f8ff

def z1290 : W := mkw 0x1236b80000364e00 0x77fffc0003ffff00

def z1291 : W := mkw 0xb2ffff76eeb6df05 0xffffffffffffff0f

def z1292 : W := mkw 0x32f7fa464eb6de00 0x7fffffc7ffffff00

def z1293 : W := mkw 0x00febf76a4000000 0x7afffffffc000000

def z1294 : W := mkw 0x22ffff76ec104400 0x7bfffffffc00e700

def z1295 : W := mkw 0x32ffff76eeb64e00 0x7effffffffff0700

def z1296 : W := mkw 0x223ebd36a4000000 0x183e1fbff0000000

def z1297 : W := mkw 0x84000089114121ff 0x80000000000000ff

def z1298 : W := mkw 0x00fc9774a2b44400 0x7fff9ffff3ffe700

def z1299 : W := mkw 0x22ffff76eea49000 0x7ffffffffffff800

def z1300 : W := mkw 0x20cb6f76ec000000 0x7ac7fffffc000000

def z1301 : W := mkw 0x000a2d32a4000000 0x5a467ffffc000000

def z1302 : W := mkw 0x011895b8b15865cc 0x7ab99fb8f378e700

def z1303 : W := mkw 0x12f7f80002b6de00 0x7ffffc7f03ffff00

def z1304 : W := mkw 0x08ec012d02ed0050 0x107e003f00ff0000

def z1305 : W := mkw 0x1ef7f88913fffefa 0xf7fffc0003ffffff

def z1306 : W := mkw 0x12f6b80002b6de00 0x75fe1c0003ffff00

def z1307 : W := mkw 0x20189776ec000000 0x28b983fffc000000

def z1308 : W := mkw 0x0ced43ed5bedb0fa 0xfdff83ff73fff8ff

def z1309 : W := mkw 0x22febf76a4000000 0x7aff9ffff0000000

def z1310 : W := mkw 0x20fc9776ec000000 0x7aff9ffffc000000

def z1311 : W := mkw 0x1aed43ed03ed90f0 0x7cfe03ff03ff00f0

def z1312 : W := mkw 0x22ffff76ec000000 0x7fffffffff00e000

def z1313 : W := mkw 0x22ffff76ec020a00 0x7afffffffc470700

def z1314 : W := mkw 0x011895b0b118658c 0x77b99f80f378e70c

def z1315 : W := mkw 0x0ce542c45ba4b0aa 0xefc1e3c0ff80f8ff

def z1316 : W := mkw 0x16e76a404aa69a22 0x0046600000871800

def z1317 : W := mkw 0x1010900002b6de00 0x15381c0003ffff00

def z1318 : W := mkw 0x08ed43ed5bed20f8 0x7fffe3ffffffe0fc

def z1319 : W := mkw 0x0cec03ed13edb0fa 0xffff83fff3fff8ff

def z1320 : W := mkw 0x16f7fa404ab6de22 0xfffffc408fffffff

def z1321 : W := mkw 0x00022c1284000000 0x7ac7fffffc000000

def z1322 : W := mkw 0x08ec03ed016d00f0 0x78fe03ff007f00f0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkA : List (List (List (ℕ × List W))) :=
  [[[(1,[z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z6,z3,z7,z4,z5])],[(0,[z0,z1,z8,z6,z3,z9,z5]),(0,[z0,z1,z6,z3,z4,z5,z10]),(1,[z11,z1,z12,z3,z4,z5]),(0,[z0,z1,z13,z6,z3,z4,z5])],[(0,[z11,z0,z1,z3,z4,z14,z5]),(0,[z15,z0,z1,z6,z16,z4,z5]),(0,[z0,z1,z6,z3,z4,z17,z5]),(0,[z0,z1,z6,z3,z18,z19,z5]),(1,[z0,z1,z6,z3,z20,z5]),(0,[z21,z0,z1,z6,z3,z9,z5])],[(0,[z0,z1,z6,z3,z4,z22,z5]),(0,[z0,z1,z6,z3,z4,z23,z5])],[(0,[z0,z24,z1,z6,z3,z4,z5]),(0,[z0,z1,z6,z3,z4,z5,z5]),(0,[z25,z1,z6,z3,z4,z5,z26]),(0,[z0,z1,z6,z3,z4,z27,z5]),(0,[z0,z1,z6,z28,z3,z4,z5]),(0,[z29,z0,z1,z6,z3,z9,z5])],[(0,[z11,z0,z1,z30,z3,z4,z5]),(0,[z0,z1,z6,z3,z31,z4,z5]),(0,[z25,z0,z1,z32,z3,z4,z5]),(0,[z0,z33,z1,z6,z3,z4,z5]),(0,[z0,z1,z34,z6,z3,z4,z5]),(0,[z35,z0,z1,z36,z3,z4,z5])],[(0,[z0,z1,z6,z3,z37,z4,z5]),(0,[z0,z38,z1,z2,z3,z4,z5]),(0,[z0,z1,z6,z3,z4,z5,z39]),(0,[z0,z1,z6,z3,z40,z4,z5])],[(0,[z41,z0,z1,z6,z3,z4,z5]),(0,[z0,z1,z42,z6,z3,z4,z5]),(0,[z43,z0,z1,z6,z3,z44,z5]),(0,[z45,z0,z1,z6,z3,z4,z5]),(0,[z0,z46,z1,z6,z3,z19,z5]),(0,[z47,z0,z1,z6,z3,z4,z5]),(0,[z0,z1,z32,z3,z48,z4,z5]),(0,[z49,z0,z1,z6,z3,z50,z5]),(0,[z0,z51,z1,z52,z3,z4,z5])]],
   [[(0,[z53,z0,z1,z6,z3,z54,z5]),(0,[z0,z1,z6,z3,z4,z5,z55]),(0,[z56,z0,z1,z6,z3,z4,z5])],[(0,[z0,z1,z6,z3,z4,z57,z5]),(0,[z58,z0,z1,z6,z3,z4,z5]),(0,[z0,z1,z6,z3,z4,z59,z5]),(0,[z0,z1,z6,z3,z4,z60,z5]),(0,[z0,z1,z6,z61,z4,z5,z62]),(0,[z63,z0,z1,z6,z3,z19,z5])],[(0,[z11,z0,z1,z12,z3,z4,z5]),(0,[z0,z1,z64,z32,z3,z4,z5]),(0,[z0,z1,z6,z3,z4,z65,z5]),(0,[z0,z1,z6,z3,z4,z66,z5]),(0,[z0,z1,z6,z3,z4,z5,z67])],[(0,[z68,z0,z1,z6,z3,z4,z5]),(0,[z69,z0,z1,z6,z3,z4,z5]),(0,[z0,z6,z3,z4,z5,z70,z26]),(0,[z71,z0,z1,z6,z4,z5,z26]),(0,[z72,z0,z1,z6,z3,z4,z5])],[(0,[z0,z1,z6,z3,z4,z5,z73]),(0,[z0,z1,z6,z3,z74,z4,z5]),(0,[z35,z0,z1,z6,z3,z9,z5])],[(0,[z0,z1,z6,z3,z4,z75,z5]),(0,[z76,z0,z1,z6,z3,z4,z5]),(0,[z0,z1,z6,z3,z4,z5,z77]),(1,[z0,z1,z3,z78,z19,z5])],[(0,[z79,z0,z1,z6,z3,z4,z5]),(0,[z0,z1,z6,z3,z80,z4,z5]),(0,[z0,z1,z81,z6,z3,z4,z5]),(0,[z0,z1,z30,z3,z82,z4,z5]),(0,[z0,z1,z6,z3,z20,z4,z5]),(0,[z0,z83,z1,z6,z3,z4,z5])],[(0,[z0,z1,z6,z3,z84,z4,z5]),(0,[z0,z1,z6,z3,z4,z85,z5]),(1,[z0,z38,z6,z86,z4,z5]),(1,[z0,z1,z6,z87,z4,z5])]],
   [[(0,[z0,z1,z6,z3,z88,z89,z5]),(0,[z35,z90,z1,z6,z3,z4,z5]),(0,[z91,z0,z1,z6,z3,z92,z5]),(0,[z0,z1,z6,z93,z3,z4,z5])],[(0,[z49,z94,z0,z6,z3,z4,z5]),(0,[z0,z1,z6,z36,z3,z19,z5]),(0,[z35,z95,z1,z6,z3,z4,z5])],[(0,[z96,z0,z1,z6,z4,z97,z5]),(0,[z0,z1,z30,z3,z4,z5,z98]),(0,[z0,z1,z32,z99,z3,z4,z5])],[(0,[z100,z0,z1,z6,z3,z4,z5]),(0,[z0,z1,z6,z3,z101,z4,z5]),(0,[z25,z0,z1,z6,z3,z4,z5]),(1,[z1,z6,z3,z102,z4,z5])],[(0,[z103,z0,z1,z6,z3,z4,z5]),(0,[z0,z1,z6,z3,z4,z5,z104]),(1,[z105,z1,z6,z3,z4,z106]),(1,[z49,z0,z6,z3,z4,z107])],[(0,[z0,z108,z1,z6,z3,z4,z5]),(0,[z105,z0,z1,z6,z3,z4,z26]),(0,[z76,z0,z1,z30,z3,z4,z5]),(0,[z0,z46,z1,z6,z3,z9,z5]),(0,[z0,z6,z3,z82,z4,z89,z5]),(0,[z109,z0,z1,z6,z3,z5,z107]),(0,[z0,z1,z6,z3,z9,z110,z5]),(0,[z91,z0,z1,z6,z4,z5,z62])],[(0,[z0,z111,z1,z6,z3,z4,z5]),(0,[z0,z1,z6,z112,z3,z19,z5]),(1,[z43,z1,z6,z3,z44,z5]),(0,[z0,z1,z32,z3,z9,z4,z5]),(0,[z0,z1,z6,z3,z4,z5,z113]),(0,[z0,z1,z6,z4,z97,z5,z62])],[(0,[z0,z0,z1,z6,z3,z4,z5]),(0,[z114,z0,z1,z32,z3,z4,z5]),(0,[z115,z0,z1,z6,z3,z4,z5]),(0,[z116,z0,z1,z6,z3,z4,z5])]],
   [[(0,[z0,z1,z6,z3,z117,z4,z5]),(0,[z118,z1,z6,z3,z4,z5,z26]),(0,[z0,z1,z6,z119,z3,z4,z5]),(0,[z0,z1,z64,z6,z3,z4,z5]),(0,[z120,z0,z1,z121,z6,z3,z5]),(0,[z0,z1,z6,z3,z89,z19,z5])],[(0,[z96,z105,z1,z6,z3,z4,z5]),(0,[z0,z1,z6,z122,z3,z4,z5]),(0,[z0,z1,z6,z3,z4,z5,z123]),(1,[z0,z34,z6,z3,z4,z5]),(0,[z35,z124,z0,z1,z3,z4,z5])],[(0,[z0,z1,z6,z3,z125,z4,z5]),(0,[z0,z126,z1,z6,z3,z4,z5]),(0,[z0,z1,z6,z127,z3,z4,z5]),(0,[z0,z1,z6,z3,z4,z5,z128])],[(0,[z0,z129,z1,z130,z3,z4,z5]),(0,[z131,z0,z1,z6,z3,z4,z5]),(0,[z0,z1,z6,z3,z4,z5,z132]),(0,[z25,z0,z1,z30,z3,z4,z5])],[(0,[z96,z0,z1,z6,z61,z4,z5]),(0,[z0,z1,z6,z3,z133,z19,z5]),(0,[z0,z1,z6,z3,z134,z4,z5]),(0,[z135,z0,z1,z6,z3,z4,z5]),(0,[z120,z0,z1,z136,z3,z4,z5]),(0,[z0,z1,z137,z6,z3,z4,z5])],[(0,[z138,z0,z1,z6,z3,z4,z5]),(0,[z139,z1,z6,z3,z133,z4,z5]),(0,[z49,z0,z1,z6,z3,z4,z140])],[(0,[z0,z1,z12,z30,z3,z4,z5]),(0,[z141,z0,z1,z6,z12,z3,z5]),(0,[z0,z46,z6,z3,z61,z4,z5]),(0,[z49,z0,z1,z32,z3,z4,z5]),(0,[z0,z1,z6,z3,z142,z4,z5]),(0,[z0,z1,z6,z3,z4,z143,z5]),(0,[z0,z1,z144,z6,z3,z4,z5]),(0,[z0,z1,z6,z3,z145,z19,z5]),(0,[z0,z1,z6,z3,z4,z110,z5])],[(0,[z0,z1,z146,z6,z3,z4,z5]),(0,[z0,z1,z32,z3,z4,z5,z147]),(1,[z0,z1,z148,z3,z4,z5]),(0,[z0,z1,z6,z36,z3,z9,z5])]],
   [[(0,[z0,z1,z32,z149,z3,z4,z5]),(0,[z0,z6,z30,z3,z61,z4,z5]),(0,[z0,z1,z6,z3,z4,z5,z150]),(0,[z0,z1,z6,z3,z9,z48,z5]),(0,[z0,z1,z6,z3,z151,z9,z5])],[(0,[z0,z1,z152,z6,z3,z4,z5])],[(0,[z153,z0,z1,z6,z3,z4,z5]),(0,[z154,z0,z1,z6,z3,z4,z5]),(0,[z0,z1,z30,z3,z4,z5,z107]),(0,[z0,z1,z6,z3,z4,z155,z5]),(0,[z0,z156,z1,z6,z3,z4,z5])],[(0,[z0,z1,z136,z6,z3,z4,z5]),(0,[z0,z1,z6,z3,z157,z19,z5])],[(0,[z158,z0,z1,z6,z3,z4,z5]),(0,[z0,z1,z6,z3,z4,z159,z5]),(0,[z160,z0,z1,z6,z3,z4,z5]),(0,[z0,z161,z1,z6,z3,z4,z5])],[(0,[z114,z0,z1,z6,z3,z4,z5]),(0,[z15,z0,z1,z6,z112,z4,z5]),(0,[z0,z1,z6,z3,z4,z5,z162]),(1,[z53,z0,z6,z61,z4,z5]),(0,[z120,z0,z1,z6,z163,z4,z5]),(0,[z0,z1,z164,z6,z3,z4,z5])],[(0,[z165,z0,z1,z6,z12,z4,z5]),(0,[z15,z0,z1,z166,z6,z4,z5]),(1,[z0,z46,z32,z3,z4,z5]),(0,[z0,z1,z32,z3,z4,z140,z5]),(0,[z0,z1,z6,z3,z4,z167,z5]),(0,[z0,z1,z6,z3,z4,z5,z168]),(0,[z169,z0,z1,z6,z3,z4,z5])],[(0,[z0,z1,z6,z170,z12,z3,z5]),(0,[z0,z1,z6,z3,z4,z5,z171]),(1,[z0,z1,z172,z3,z4,z5]),(0,[z49,z0,z1,z6,z3,z4,z107])]],
   [[(0,[z173,z0,z1,z6,z3,z4,z5]),(0,[z0,z1,z174,z6,z3,z4,z5]),(0,[z124,z0,z34,z6,z3,z4,z5]),(0,[z0,z1,z6,z3,z4,z175,z5])],[(0,[z15,z1,z6,z112,z3,z4,z5]),(0,[z176,z0,z1,z6,z3,z4,z5]),(0,[z0,z1,z6,z3,z4,z5,z177]),(0,[z0,z1,z3,z4,z14,z5,z147])],[(0,[z0,z1,z6,z178,z3,z4,z5]),(0,[z0,z1,z32,z3,z4,z106,z5])],[(0,[z0,z1,z6,z3,z4,z179,z5]),(0,[z124,z0,z1,z3,z48,z4,z5])],[(0,[z180,z0,z1,z6,z3,z4,z5]),(0,[z0,z129,z1,z6,z3,z181,z5]),(0,[z160,z0,z1,z30,z3,z4,z5]),(0,[z0,z1,z30,z3,z4,z59,z5]),(0,[z0,z1,z6,z3,z163,z4,z5]),(0,[z49,z0,z1,z6,z3,z4,z5])],[(0,[z182,z0,z1,z6,z3,z19,z5]),(0,[z183,z0,z1,z6,z3,z4,z5]),(0,[z0,z38,z1,z172,z3,z4,z5]),(0,[z0,z184,z1,z6,z3,z4,z5]),(0,[z49,z0,z51,z6,z3,z4,z5]),(0,[z21,z0,z1,z6,z3,z5,z98])],[(1,[z0,z1,z6,z170,z3,z5]),(0,[z0,z1,z6,z3,z19,z185,z5]),(0,[z0,z1,z6,z186,z3,z4,z5])],[(0,[z0,z1,z187,z6,z3,z4,z5]),(1,[z0,z1,z6,z3,z188,z5])]],
   [[(0,[z11,z118,z1,z6,z3,z4,z5]),(1,[z0,z1,z6,z3,z189,z5]),(0,[z0,z1,z6,z190,z3,z4,z5]),(0,[z191,z0,z1,z6,z3,z4,z5]),(0,[z0,z1,z6,z3,z78,z19,z5])],[(0,[z0,z192,z1,z6,z3,z4,z5]),(0,[z0,z1,z30,z3,z193,z4,z5]),(0,[z0,z51,z1,z6,z3,z4,z140]),(0,[z0,z1,z6,z3,z194,z4,z5])],[(0,[z11,z0,z1,z32,z3,z4,z5]),(0,[z0,z51,z1,z32,z3,z4,z5]),(0,[z0,z1,z6,z3,z4,z50,z5])],[(0,[z43,z0,z1,z6,z3,z4,z5]),(0,[z195,z0,z1,z6,z3,z4,z5]),(1,[z0,z1,z52,z3,z4,z5]),(0,[z0,z1,z6,z3,z196,z4,z5]),(0,[z91,z0,z1,z6,z3,z4,z97]),(0,[z0,z1,z6,z3,z4,z5,z197])],[(0,[z0,z1,z6,z198,z3,z4,z5]),(0,[z49,z0,z1,z30,z3,z4,z5]),(0,[z199,z0,z1,z32,z3,z4,z5]),(0,[z0,z200,z1,z6,z3,z4,z5]),(0,[z0,z1,z6,z3,z4,z201,z5])],[(0,[z43,z21,z0,z1,z6,z3,z5]),(0,[z0,z202,z1,z6,z3,z4,z5]),(0,[z203,z0,z1,z6,z3,z4,z5]),(0,[z35,z0,z1,z6,z3,z4,z147])],[(1,[z0,z1,z204,z3,z4,z5]),(0,[z96,z0,z1,z6,z3,z37,z5]),(0,[z0,z1,z32,z3,z4,z44,z5]),(1,[z71,z0,z1,z6,z4,z5]),(0,[z0,z1,z6,z3,z205,z4,z5])],[]],
   [[(0,[z0,z1,z6,z3,z206,z4,z5]),(0,[z120,z0,z1,z32,z3,z4,z5]),(0,[z0,z1,z207,z6,z3,z4,z5])],[(0,[z0,z1,z6,z3,z4,z208,z5])],[(0,[z0,z1,z6,z209,z3,z4,z5]),(0,[z0,z1,z6,z3,z4,z5,z210]),(0,[z0,z38,z46,z6,z3,z4,z5]),(0,[z211,z0,z1,z6,z3,z4,z5]),(0,[z0,z1,z212,z6,z3,z4,z5]),(0,[z0,z1,z6,z3,z213,z4,z5]),(0,[z214,z0,z1,z6,z3,z4,z98])],[(0,[z182,z0,z1,z6,z3,z9,z5]),(0,[z0,z1,z6,z3,z4,z215,z5]),(0,[z0,z51,z1,z6,z3,z4,z107]),(0,[z0,z1,z6,z3,z4,z5,z216]),(0,[z0,z1,z99,z6,z3,z4,z5])],[(0,[z49,z182,z0,z6,z3,z4,z5]),(0,[z0,z129,z1,z6,z3,z19,z5]),(0,[z0,z1,z6,z3,z217,z5,z98])],[(0,[z96,z0,z1,z6,z3,z19,z5]),(0,[z0,z218,z1,z121,z6,z3,z5]),(0,[z0,z1,z6,z36,z3,z219,z5]),(0,[z220,z0,z1,z6,z3,z9,z5])],[(0,[z165,z0,z1,z6,z3,z4,z5]),(0,[z0,z221,z1,z6,z3,z4,z5]),(0,[z0,z1,z6,z222,z3,z4,z97])],[(0,[z223,z0,z1,z6,z3,z4,z5]),(0,[z0,z1,z6,z3,z48,z4,z5]),(0,[z21,z0,z1,z6,z3,z88,z5]),(0,[z224,z0,z1,z6,z3,z4,z5])]],
   [[(0,[z11,z0,z1,z6,z3,z4,z5]),(1,[z96,z1,z6,z16,z4,z5]),(0,[z0,z1,z6,z3,z4,z225,z5]),(0,[z0,z1,z226,z30,z3,z4,z5]),(0,[z0,z51,z1,z6,z3,z4,z5]),(1,[z0,z1,z6,z3,z179,z5]),(0,[z0,z1,z6,z3,z227,z4,z5]),(0,[z0,z1,z99,z3,z4,z14,z5]),(0,[z0,z228,z1,z6,z3,z4,z5])],[(0,[z229,z0,z1,z6,z3,z4,z5]),(0,[z214,z0,z1,z32,z3,z4,z5]),(0,[z0,z1,z6,z3,z14,z5,z230])],[(0,[z0,z1,z6,z3,z231,z4,z5]),(0,[z199,z0,z1,z6,z3,z4,z5]),(0,[z0,z1,z6,z148,z3,z4,z5]),(0,[z0,z1,z6,z3,z232,z4,z5])],[(0,[z1,z8,z6,z3,z4,z5,z26]),(0,[z0,z1,z6,z3,z4,z233,z5]),(0,[z234,z0,z1,z6,z3,z4,z5]),(1,[z0,z1,z3,z4,z5,z235]),(0,[z0,z1,z99,z30,z3,z4,z5]),(0,[z0,z1,z6,z236,z3,z4,z5]),(1,[z0,z1,z6,z3,z237,z5]),(0,[z0,z1,z121,z6,z3,z19,z5]),(0,[z0,z1,z6,z3,z4,z238,z5]),(0,[z0,z1,z239,z6,z3,z4,z5]),(0,[z0,z1,z6,z9,z4,z19,z5]),(0,[z240,z0,z1,z6,z3,z4,z5])],[(0,[z129,z1,z8,z6,z3,z4,z5]),(0,[z49,z0,z1,z6,z241,z4,z5]),(0,[z0,z1,z6,z3,z242,z19,z5]),(0,[z243,z0,z1,z6,z3,z4,z5])],[(0,[z244,z0,z1,z6,z3,z4,z5]),(0,[z0,z1,z6,z3,z245,z4,z5])],[(0,[z105,z0,z1,z32,z3,z4,z5]),(0,[z120,z0,z1,z6,z3,z4,z5]),(0,[z0,z1,z6,z246,z3,z4,z5]),(0,[z0,z51,z6,z3,z4,z140,z5]),(0,[z0,z1,z6,z247,z3,z4,z5]),(1,[z0,z1,z6,z3,z88,z217])],[(0,[z94,z1,z6,z3,z4,z5,z26]),(0,[z96,z0,z1,z6,z4,z19,z5]),(0,[z0,z1,z6,z3,z248,z4,z5]),(0,[z43,z0,z1,z6,z3,z217,z5]),(0,[z0,z1,z6,z3,z249,z4,z5]),(0,[z0,z250,z1,z6,z3,z4,z5]),(1,[z0,z1,z6,z3,z50,z5]),(0,[z251,z0,z1,z6,z3,z4,z5])]],
   [[(0,[z252,z0,z1,z6,z3,z4,z5]),(0,[z0,z51,z1,z30,z3,z4,z5]),(0,[z120,z21,z0,z1,z6,z3,z5]),(0,[z0,z1,z6,z36,z3,z20,z5])],[(0,[z139,z0,z1,z121,z6,z3,z5]),(0,[z0,z1,z32,z32,z3,z4,z5]),(0,[z0,z1,z32,z3,z4,z97,z5]),(1,[z0,z1,z6,z3,z253,z5])],[(0,[z0,z129,z1,z6,z3,z9,z5]),(0,[z0,z1,z6,z3,z4,z254,z5]),(0,[z0,z1,z1,z32,z3,z4,z5]),(0,[z0,z1,z6,z3,z4,z255,z5]),(0,[z0,z1,z6,z3,z82,z19,z5]),(1,[z0,z1,z121,z3,z48,z5]),(0,[z1,z6,z3,z4,z157,z19,z5]),(0,[z256,z0,z1,z6,z3,z4,z5])],[(0,[z257,z0,z1,z6,z3,z4,z5]),(0,[z258,z0,z1,z6,z3,z4,z5]),(0,[z96,z0,z1,z6,z3,z9,z5]),(0,[z259,z0,z1,z6,z3,z4,z5]),(1,[z0,z1,z6,z163,z4,z5]),(0,[z124,z0,z260,z6,z3,z4,z5]),(0,[z0,z1,z6,z3,z261,z4,z5])],[(0,[z262,z0,z1,z32,z3,z4,z5]),(0,[z263,z0,z1,z6,z3,z4,z5]),(0,[z0,z260,z1,z6,z3,z4,z5]),(0,[z0,z1,z6,z3,z4,z5,z264])],[(0,[z182,z0,z8,z6,z3,z4,z5]),(0,[z0,z1,z6,z3,z3,z4,z5]),(0,[z265,z0,z1,z6,z3,z4,z5]),(0,[z96,z124,z0,z1,z6,z4,z5]),(0,[z0,z1,z6,z3,z4,z5,z266]),(0,[z0,z1,z6,z267,z3,z4,z5]),(0,[z0,z1,z6,z3,z268,z4,z5]),(0,[z0,z1,z6,z3,z4,z242,z5]),(0,[z0,z269,z1,z6,z3,z4,z5])],[(0,[z96,z0,z1,z6,z86,z4,z5]),(0,[z120,z0,z1,z30,z3,z4,z5]),(0,[z0,z1,z6,z3,z9,z270,z5]),(0,[z0,z1,z6,z3,z9,z5,z147]),(0,[z0,z1,z6,z3,z9,z4,z5]),(0,[z0,z1,z6,z271,z3,z4,z5])],[(1,[z0,z1,z272,z3,z4,z5]),(0,[z43,z0,z1,z6,z3,z19,z5]),(0,[z124,z0,z1,z6,z3,z179,z5]),(0,[z273,z0,z1,z6,z3,z4,z5]),(0,[z214,z0,z1,z6,z3,z4,z5])]],
   [[(0,[z274,z0,z1,z6,z3,z4,z5]),(0,[z0,z1,z275,z6,z3,z4,z5]),(0,[z0,z276,z1,z6,z3,z4,z5]),(1,[z277,z0,z1,z3,z19,z5])],[(0,[z278,z0,z1,z6,z3,z4,z5]),(0,[z0,z1,z279,z6,z3,z4,z5]),(0,[z0,z1,z6,z3,z193,z4,z5]),(0,[z0,z1,z32,z3,z4,z280,z5]),(0,[z0,z1,z6,z3,z89,z5,z98]),(0,[z0,z1,z121,z6,z3,z9,z5])],[(0,[z0,z1,z6,z281,z3,z4,z5]),(0,[z0,z1,z6,z3,z4,z5,z70]),(0,[z214,z120,z0,z1,z6,z3,z5]),(0,[z124,z0,z1,z6,z3,z237,z5]),(0,[z0,z1,z6,z3,z282,z4,z5])],[(0,[z0,z1,z6,z283,z3,z4,z5]),(1,[z76,z0,z1,z6,z3,z5]),(0,[z0,z1,z6,z3,z4,z284,z5]),(0,[z0,z1,z32,z3,z61,z4,z5]),(0,[z0,z1,z32,z222,z3,z4,z5]),(0,[z285,z0,z1,z6,z3,z4,z5]),(0,[z286,z0,z1,z6,z3,z4,z5]),(1,[z35,z0,z1,z3,z4,z147])],[(0,[z96,z0,z1,z6,z3,z287,z5]),(0,[z105,z0,z1,z6,z3,z4,z5]),(0,[z288,z0,z6,z3,z4,z5,z26]),(0,[z0,z1,z3,z4,z5,z235,z26]),(0,[z0,z1,z6,z289,z3,z4,z5]),(0,[z290,z0,z1,z6,z3,z4,z5]),(0,[z291,z0,z1,z6,z3,z4,z5]),(0,[z0,z1,z292,z6,z3,z4,z5])],[(1,[z0,z1,z6,z3,z225,z5]),(0,[z43,z0,z1,z6,z3,z133,z5]),(0,[z0,z1,z6,z3,z9,z140,z5]),(0,[z293,z0,z1,z6,z3,z4,z5])],[(0,[z294,z0,z1,z6,z3,z4,z5]),(0,[z0,z1,z6,z295,z3,z4,z5]),(0,[z0,z296,z1,z30,z3,z4,z5]),(0,[z0,z1,z6,z52,z3,z4,z5]),(0,[z0,z297,z1,z6,z3,z4,z5]),(0,[z0,z1,z6,z3,z4,z5,z298])],[(0,[z96,z0,z1,z6,z16,z4,z5]),(0,[z0,z1,z6,z3,z4,z185,z5]),(0,[z0,z1,z6,z3,z4,z4,z5]),(0,[z0,z1,z32,z6,z3,z4,z5]),(0,[z214,z0,z1,z30,z3,z4,z5]),(0,[z0,z1,z6,z3,z4,z270,z5]),(0,[z0,z1,z6,z3,z4,z299,z5]),(0,[z0,z1,z6,z3,z4,z5,z147]),(0,[z0,z1,z99,z6,z3,z19,z5]),(0,[z0,z1,z300,z6,z3,z4,z5])]],
   [[(0,[z0,z1,z1,z6,z3,z4,z5]),(0,[z0,z1,z6,z3,z301,z4,z5]),(1,[z0,z1,z6,z3,z233,z5]),(0,[z302,z0,z1,z30,z3,z4,z5])],[(0,[z0,z1,z6,z204,z3,z4,z5]),(0,[z0,z1,z6,z3,z303,z4,z5]),(0,[z0,z1,z6,z3,z9,z106,z5]),(0,[z0,z1,z6,z3,z4,z5,z304]),(0,[z0,z1,z6,z3,z88,z4,z98])],[(0,[z0,z1,z6,z3,z4,z305,z5]),(0,[z0,z1,z6,z3,z4,z5,z306]),(0,[z0,z1,z6,z3,z4,z307,z5]),(0,[z262,z0,z1,z6,z3,z4,z5]),(0,[z120,z0,z1,z6,z3,z217,z5]),(0,[z35,z0,z1,z99,z3,z4,z5]),(0,[z0,z1,z6,z3,z308,z4,z5]),(0,[z0,z1,z309,z6,z3,z4,z5]),(0,[z0,z1,z310,z6,z3,z4,z5])],[(0,[z0,z1,z311,z6,z3,z4,z5]),(0,[z0,z1,z6,z312,z3,z4,z5]),(0,[z21,z139,z0,z1,z6,z3,z5]),(0,[z313,z0,z1,z6,z3,z4,z5]),(0,[z0,z1,z6,z3,z194,z9,z5])],[(0,[z0,z1,z6,z3,z4,z5,z314]),(0,[z11,z0,z1,z6,z3,z19,z5]),(0,[z118,z0,z1,z32,z3,z4,z5]),(0,[z105,z0,z1,z30,z3,z4,z5]),(0,[z0,z1,z32,z3,z4,z14,z5]),(0,[z315,z0,z1,z6,z3,z4,z5]),(0,[z316,z0,z1,z6,z3,z4,z5]),(0,[z317,z0,z1,z6,z3,z4,z5])],[(0,[z94,z0,z129,z6,z3,z4,z5]),(0,[z0,z1,z318,z6,z3,z4,z5]),(0,[z0,z1,z6,z112,z3,z225,z5]),(0,[z43,z0,z1,z6,z3,z9,z5]),(0,[z0,z1,z6,z3,z4,z5,z319]),(0,[z0,z218,z1,z32,z3,z4,z5]),(0,[z0,z320,z1,z6,z3,z4,z5]),(0,[z321,z0,z1,z6,z3,z4,z5]),(0,[z0,z1,z6,z3,z4,z322,z5])],[(1,[z0,z1,z32,z3,z4,z5]),(1,[z0,z1,z323,z30,z3,z5]),(0,[z0,z1,z6,z3,z4,z324,z5]),(0,[z0,z1,z6,z3,z4,z189,z5]),(1,[z0,z1,z6,z3,z74,z5]),(0,[z0,z1,z6,z3,z4,z140,z5]),(1,[z0,z51,z6,z3,z4,z140]),(0,[z91,z0,z1,z6,z3,z4,z62]),(0,[z325,z0,z1,z6,z3,z4,z5])],[(0,[z326,z0,z1,z6,z3,z4,z5]),(0,[z0,z1,z32,z30,z3,z4,z5]),(0,[z0,z1,z32,z289,z3,z4,z5]),(0,[z0,z1,z327,z6,z3,z4,z5]),(0,[z240,z0,z1,z6,z3,z19,z5]),(0,[z0,z1,z6,z3,z4,z5,z328])]],
   [[(0,[z0,z1,z6,z3,z329,z4,z5]),(0,[z0,z1,z1,z30,z3,z4,z5]),(0,[z0,z1,z6,z3,z4,z5,z330])],[(0,[z0,z1,z6,z3,z4,z5,z331]),(1,[z76,z0,z1,z30,z3,z5]),(0,[z49,z0,z1,z6,z3,z74,z5])],[(0,[z0,z1,z6,z3,z4,z106,z5]),(0,[z0,z1,z30,z3,z48,z4,z5]),(0,[z0,z1,z32,z3,z4,z270,z5]),(0,[z0,z1,z6,z332,z3,z4,z5]),(0,[z0,z1,z333,z6,z3,z4,z5])],[(0,[z334,z0,z1,z6,z3,z4,z5]),(0,[z0,z335,z1,z6,z3,z4,z5]),(0,[z183,z0,z1,z3,z4,z5,z26]),(0,[z0,z1,z6,z3,z5,z336,z107]),(0,[z0,z1,z6,z337,z3,z4,z5]),(0,[z0,z1,z6,z3,z338,z4,z5])],[(0,[z0,z1,z32,z12,z3,z4,z5]),(0,[z0,z38,z1,z32,z3,z4,z5]),(0,[z0,z339,z1,z6,z3,z4,z5])],[(0,[z0,z1,z6,z3,z9,z44,z5]),(0,[z0,z1,z6,z3,z4,z340,z5]),(0,[z0,z1,z6,z86,z3,z189,z5]),(0,[z0,z1,z6,z3,z241,z4,z5]),(0,[z0,z1,z99,z6,z3,z9,z5])],[(0,[z0,z1,z6,z3,z341,z4,z5]),(1,[z0,z6,z3,z4,z5,z70]),(0,[z0,z1,z6,z3,z4,z5,z235])],[(0,[z0,z1,z272,z6,z3,z4,z5]),(0,[z129,z1,z6,z112,z3,z4,z5]),(0,[z0,z1,z6,z342,z3,z4,z5]),(0,[z49,z290,z1,z6,z3,z4,z5]),(0,[z21,z0,z1,z6,z3,z48,z5]),(0,[z343,z0,z1,z6,z3,z4,z5]),(0,[z0,z1,z6,z344,z3,z4,z5])]],
   [[(0,[z0,z1,z6,z3,z4,z5,z345]),(0,[z0,z1,z6,z3,z4,z346,z5]),(0,[z0,z1,z6,z3,z4,z347,z5]),(0,[z348,z0,z1,z6,z3,z4,z5]),(0,[z0,z1,z6,z222,z3,z253,z5])],[(0,[z349,z0,z1,z6,z3,z4,z5]),(0,[z139,z0,z1,z32,z3,z4,z5]),(0,[z0,z1,z6,z3,z350,z4,z5]),(0,[z0,z1,z32,z86,z3,z4,z5]),(0,[z0,z1,z6,z222,z3,z4,z62])],[(0,[z118,z0,z1,z6,z3,z4,z5]),(0,[z11,z0,z1,z6,z3,z9,z5]),(1,[z0,z1,z6,z351,z4,z5]),(1,[z25,z1,z6,z3,z4,z26]),(0,[z0,z352,z1,z6,z3,z4,z5]),(0,[z0,z1,z6,z353,z3,z4,z5]),(0,[z0,z1,z6,z3,z4,z354,z5])],[(0,[z355,z0,z1,z6,z3,z4,z5]),(0,[z0,z1,z32,z3,z18,z4,z5]),(0,[z0,z218,z1,z6,z3,z4,z5])],[(1,[z0,z1,z6,z3,z4,z5]),(0,[z182,z96,z1,z6,z3,z4,z5]),(0,[z0,z1,z6,z356,z3,z4,z5]),(0,[z1,z6,z3,z4,z106,z5,z26]),(0,[z0,z1,z6,z3,z4,z357,z5])],[(0,[z124,z0,z1,z32,z3,z4,z5]),(0,[z49,z0,z1,z358,z3,z4,z5]),(0,[z109,z0,z1,z6,z3,z4,z5]),(0,[z0,z1,z359,z6,z3,z4,z5])],[(0,[z0,z1,z6,z3,z360,z4,z5]),(0,[z0,z1,z6,z3,z4,z44,z5]),(0,[z0,z1,z6,z3,z4,z361,z5])],[(0,[z1,z149,z6,z12,z3,z4,z5]),(0,[z118,z0,z1,z3,z4,z14,z5])]],
   [[(0,[z362,z0,z1,z6,z3,z4,z5]),(0,[z120,z0,z1,z6,z3,z9,z5]),(0,[z0,z1,z363,z6,z3,z4,z5])],[(0,[z96,z43,z1,z6,z3,z4,z5]),(0,[z0,z1,z30,z3,z9,z4,z5]),(0,[z0,z1,z6,z3,z19,z5,z147]),(0,[z0,z1,z6,z3,z4,z5,z364]),(0,[z0,z1,z6,z3,z4,z365,z5])],[(0,[z118,z0,z1,z30,z3,z4,z5]),(0,[z25,z0,z1,z6,z3,z19,z5]),(1,[z0,z1,z6,z3,z5,z319]),(0,[z0,z1,z283,z30,z3,z4,z5]),(0,[z0,z1,z32,z3,z4,z366,z5]),(0,[z0,z38,z1,z6,z3,z4,z5]),(0,[z0,z1,z6,z367,z3,z4,z5]),(0,[z0,z1,z6,z3,z31,z9,z5])],[(0,[z0,z1,z6,z3,z4,z368,z5]),(0,[z0,z1,z6,z369,z3,z4,z5]),(0,[z0,z1,z6,z3,z5,z319,z26]),(1,[z0,z32,z30,z3,z4,z5]),(0,[z0,z218,z1,z30,z3,z4,z5]),(0,[z0,z1,z32,z370,z3,z4,z5]),(0,[z0,z1,z6,z3,z371,z4,z5]),(0,[z0,z1,z6,z3,z372,z4,z5]),(0,[z0,z373,z1,z6,z3,z4,z5]),(0,[z0,z1,z6,z374,z3,z4,z5]),(0,[z375,z0,z1,z6,z3,z4,z5])],[(0,[z0,z1,z6,z4,z5,z376,z26]),(1,[z0,z1,z30,z3,z4,z5]),(0,[z214,z0,z218,z1,z6,z3,z5]),(0,[z0,z377,z1,z6,z3,z4,z5])],[(0,[z378,z0,z1,z6,z3,z4,z5]),(0,[z53,z0,z1,z30,z3,z4,z5]),(0,[z0,z1,z6,z86,z222,z4,z5]),(0,[z0,z1,z6,z379,z3,z4,z5]),(0,[z56,z0,z1,z6,z3,z9,z5])],[(0,[z0,z380,z1,z6,z3,z4,z5]),(0,[z0,z1,z32,z3,z4,z217,z5]),(1,[z0,z1,z381,z3,z4,z5]),(0,[z120,z0,z1,z6,z267,z4,z5]),(0,[z124,z0,z1,z6,z36,z4,z5]),(0,[z0,z1,z6,z3,z382,z4,z5]),(0,[z0,z383,z1,z6,z3,z4,z5]),(0,[z0,z1,z384,z6,z3,z4,z5])],[(0,[z118,z0,z1,z12,z3,z4,z5]),(0,[z139,z0,z1,z6,z3,z4,z5])]],
   [[(0,[z385,z0,z1,z6,z3,z4,z5]),(0,[z0,z1,z32,z386,z3,z4,z5]),(0,[z0,z1,z6,z3,z19,z140,z5]),(1,[z1,z6,z3,z157,z19,z5]),(0,[z0,z1,z6,z3,z9,z97,z5])],[(1,[z96,z0,z1,z6,z19,z5]),(0,[z0,z1,z32,z3,z88,z4,z5]),(0,[z0,z1,z6,z3,z4,z387,z5]),(0,[z214,z0,z1,z6,z3,z9,z5])],[(0,[z96,z0,z1,z6,z112,z4,z5]),(0,[z388,z0,z1,z6,z3,z4,z5]),(0,[z0,z38,z1,z30,z3,z4,z5]),(0,[z0,z1,z30,z3,z4,z270,z5]),(0,[z0,z1,z30,z3,z4,z5,z147]),(0,[z0,z1,z32,z36,z3,z4,z5]),(0,[z0,z1,z389,z6,z3,z4,z5]),(0,[z0,z1,z6,z3,z9,z390,z5]),(0,[z391,z0,z1,z6,z3,z4,z5])],[(1,[z0,z1,z392,z3,z4,z5]),(0,[z96,z0,z1,z166,z6,z4,z5]),(0,[z15,z0,z1,z32,z3,z4,z5]),(0,[z0,z1,z6,z3,z4,z5,z393]),(0,[z124,z0,z1,z6,z3,z4,z5]),(0,[z394,z0,z1,z6,z3,z4,z5])],[(0,[z0,z1,z6,z3,z19,z106,z5]),(0,[z0,z1,z36,z3,z48,z4,z5]),(0,[z0,z1,z121,z6,z3,z5,z98]),(0,[z395,z1,z6,z3,z4,z97,z5])],[(0,[z0,z1,z6,z396,z3,z4,z5]),(0,[z0,z1,z6,z3,z397,z4,z5]),(0,[z398,z0,z1,z6,z3,z4,z5])],[(0,[z0,z1,z6,z3,z399,z4,z5]),(0,[z105,z0,z1,z6,z3,z9,z5]),(0,[z0,z1,z32,z3,z4,z19,z5]),(0,[z0,z400,z1,z6,z3,z4,z5]),(0,[z0,z401,z1,z6,z3,z4,z5])],[(0,[z0,z1,z32,z112,z3,z4,z5]),(0,[z139,z0,z1,z30,z3,z4,z5]),(0,[z0,z1,z6,z3,z402,z4,z5]),(0,[z0,z218,z1,z6,z3,z217,z5]),(0,[z49,z352,z1,z6,z3,z4,z5]),(0,[z403,z0,z1,z6,z3,z4,z5]),(1,[z0,z1,z6,z3,z354,z5]),(0,[z404,z0,z1,z6,z3,z4,z5])]],
   [[(0,[z0,z1,z6,z3,z405,z4,z5]),(0,[z406,z0,z1,z6,z3,z4,z5]),(0,[z15,z0,z1,z6,z386,z4,z5]),(0,[z214,z43,z0,z1,z6,z3,z5]),(0,[z25,z0,z1,z6,z3,z4,z106]),(0,[z25,z0,z1,z6,z3,z9,z5]),(0,[z385,z0,z1,z30,z3,z4,z5]),(0,[z0,z1,z407,z32,z3,z4,z5]),(0,[z0,z1,z6,z3,z4,z408,z5]),(0,[z124,z0,z1,z3,z4,z14,z5]),(0,[z35,z0,z1,z6,z3,z4,z14])],[(1,[z0,z1,z6,z281,z4,z5]),(1,[z0,z1,z6,z3,z37,z5]),(1,[z0,z1,z6,z3,z409,z5]),(1,[z183,z0,z1,z3,z4,z5]),(0,[z0,z1,z30,z86,z3,z4,z5]),(0,[z0,z1,z30,z3,z4,z140,z5]),(0,[z0,z1,z6,z323,z30,z3,z5]),(0,[z0,z1,z6,z3,z4,z5,z410]),(0,[z0,z1,z300,z6,z3,z9,z5]),(0,[z0,z1,z6,z3,z4,z97,z5]),(0,[z0,z1,z6,z3,z4,z5,z411])],[(0,[z0,z412,z1,z6,z3,z4,z5]),(1,[z0,z1,z99,z3,z4,z14]),(0,[z0,z1,z6,z3,z4,z5,z413])],[(1,[z414,z0,z1,z6,z3,z5]),(0,[z124,z0,z1,z30,z3,z4,z5]),(0,[z0,z1,z415,z32,z3,z4,z5]),(0,[z0,z296,z1,z32,z3,z4,z5]),(0,[z0,z1,z6,z3,z82,z5,z98])],[(0,[z96,z1,z6,z3,z133,z4,z5]),(0,[z416,z0,z1,z6,z3,z4,z5]),(0,[z417,z0,z1,z30,z3,z4,z5]),(0,[z0,z1,z6,z418,z3,z4,z5]),(1,[z0,z1,z6,z241,z4,z5])],[(0,[z35,z11,z0,z1,z3,z4,z5]),(0,[z0,z1,z6,z3,z4,z419,z5]),(0,[z0,z1,z32,z3,z133,z4,z5]),(0,[z0,z1,z30,z3,z4,z106,z5]),(0,[z0,z1,z420,z6,z3,z4,z5]),(0,[z302,z0,z1,z32,z3,z4,z5]),(0,[z0,z1,z32,z3,z421,z4,z5]),(1,[z0,z1,z136,z3,z4,z5]),(0,[z0,z1,z6,z3,z4,z422,z5]),(0,[z0,z1,z6,z3,z19,z217,z5])],[(0,[z0,z1,z8,z32,z3,z4,z5]),(0,[z118,z0,z1,z6,z3,z19,z5]),(0,[z0,z1,z6,z423,z3,z4,z5]),(0,[z424,z0,z1,z6,z3,z4,z5]),(0,[z0,z1,z6,z3,z4,z5,z425]),(0,[z426,z0,z1,z6,z3,z4,z5])],[(0,[z417,z0,z46,z6,z3,z4,z5]),(0,[z21,z0,z1,z32,z3,z4,z5]),(0,[z0,z218,z1,z427,z3,z4,z5]),(0,[z0,z1,z6,z3,z4,z428,z5])]],
   [[(0,[z0,z1,z429,z6,z3,z4,z5]),(0,[z0,z1,z6,z3,z4,z5,z430]),(0,[z0,z1,z30,z431,z3,z4,z5]),(1,[z0,z1,z32,z3,z9,z5]),(1,[z0,z1,z427,z3,z4,z5]),(1,[z0,z218,z6,z3,z82,z5]),(0,[z0,z1,z6,z3,z4,z5,z432]),(0,[z0,z296,z1,z6,z386,z4,z5])],[(0,[z15,z0,z1,z6,z3,z4,z5]),(0,[z0,z1,z6,z3,z433,z4,z5]),(0,[z0,z1,z6,z3,z4,z280,z5]),(0,[z0,z1,z6,z3,z4,z5,z336]),(0,[z0,z95,z1,z6,z3,z4,z5]),(0,[z434,z0,z1,z6,z3,z4,z5]),(1,[z0,z1,z6,z9,z19,z5]),(0,[z0,z1,z6,z3,z4,z5,z435])],[(0,[z0,z436,z1,z6,z3,z4,z5]),(0,[z43,z1,z6,z3,z4,z44,z5]),(0,[z391,z0,z1,z3,z4,z5,z62])],[(0,[z94,z0,z1,z32,z3,z4,z5]),(0,[z139,z0,z1,z6,z3,z217,z5]),(0,[z0,z1,z6,z3,z61,z4,z5]),(0,[z49,z0,z1,z6,z3,z19,z5]),(0,[z0,z1,z6,z3,z9,z14,z5]),(0,[z0,z1,z6,z222,z3,z4,z5])],[(0,[z96,z1,z6,z3,z4,z5,z26]),(0,[z63,z1,z6,z3,z4,z19,z5])],[(0,[z96,z1,z6,z3,z16,z4,z5]),(0,[z0,z1,z32,z3,z4,z5,z26]),(0,[z0,z6,z86,z3,z61,z4,z5]),(0,[z0,z1,z6,z172,z3,z4,z5]),(0,[z0,z1,z6,z3,z19,z19,z5]),(1,[z0,z1,z6,z386,z9,z5])],[(0,[z182,z1,z8,z6,z3,z4,z5]),(0,[z0,z1,z407,z6,z3,z4,z5]),(0,[z0,z1,z32,z3,z16,z4,z5]),(0,[z139,z0,z1,z6,z3,z44,z5]),(0,[z0,z1,z30,z3,z4,z217,z5]),(0,[z437,z0,z1,z32,z3,z4,z5]),(0,[z0,z1,z121,z6,z3,z88,z5]),(0,[z0,z1,z99,z6,z3,z4,z147])],[(0,[z0,z1,z6,z6,z3,z4,z5]),(0,[z0,z1,z6,z3,z438,z4,z5]),(0,[z124,z0,z1,z3,z18,z4,z5]),(1,[z63,z1,z6,z3,z4,z5])]],
   [[(0,[z439,z0,z1,z6,z3,z4,z5]),(1,[z0,z1,z30,z3,z19,z5]),(0,[z0,z1,z6,z3,z440,z4,z5]),(1,[z120,z0,z6,z3,z89,z5]),(0,[z0,z1,z6,z3,z4,z5,z441])],[(0,[z15,z0,z1,z30,z3,z4,z5]),(0,[z0,z1,z6,z442,z3,z4,z5]),(0,[z0,z1,z30,z3,z4,z44,z5]),(0,[z25,z105,z1,z6,z3,z4,z5]),(0,[z0,z1,z30,z3,z88,z4,z5]),(0,[z0,z1,z415,z6,z3,z4,z5]),(0,[z443,z0,z1,z6,z3,z4,z5]),(0,[z0,z296,z1,z6,z3,z4,z5]),(1,[z0,z1,z3,z4,z78,z5])],[(0,[z43,z0,z1,z6,z3,z89,z5]),(0,[z0,z1,z6,z444,z3,z4,z5])],[(0,[z302,z0,z1,z6,z3,z4,z5]),(0,[z0,z1,z445,z6,z3,z4,z5]),(0,[z139,z0,z1,z6,z3,z19,z5]),(0,[z0,z446,z1,z6,z3,z4,z5]),(0,[z71,z0,z1,z6,z3,z4,z5]),(0,[z0,z1,z6,z447,z3,z4,z5]),(0,[z0,z448,z1,z6,z3,z4,z5]),(0,[z91,z0,z1,z6,z3,z354,z5])],[(0,[z0,z1,z8,z6,z3,z4,z5]),(0,[z118,z0,z1,z6,z3,z9,z5]),(0,[z1,z6,z3,z133,z4,z44,z5]),(0,[z0,z1,z121,z3,z48,z4,z5]),(0,[z0,z1,z6,z3,z4,z14,z5]),(0,[z0,z1,z6,z3,z4,z449,z5]),(0,[z0,z1,z6,z3,z19,z450,z5]),(0,[z0,z1,z6,z3,z4,z5,z451])],[(0,[z0,z1,z6,z3,z452,z4,z5]),(0,[z0,z218,z1,z6,z3,z9,z5]),(0,[z0,z1,z6,z3,z82,z88,z5]),(0,[z21,z0,z1,z6,z3,z4,z5])],[(0,[z182,z94,z1,z6,z3,z4,z5]),(0,[z0,z1,z6,z3,z453,z4,z5]),(0,[z0,z1,z454,z6,z3,z4,z5]),(0,[z455,z0,z1,z6,z3,z4,z5]),(1,[z0,z1,z6,z3,z142,z5]),(1,[z0,z1,z6,z3,z9,z5]),(0,[z0,z1,z389,z6,z3,z19,z5])],[(0,[z0,z1,z6,z456,z3,z4,z5]),(0,[z0,z457,z1,z6,z3,z4,z5]),(0,[z0,z1,z458,z6,z3,z4,z5]),(0,[z0,z1,z6,z30,z3,z4,z5]),(0,[z459,z0,z1,z6,z3,z4,z5]),(0,[z0,z1,z6,z3,z237,z4,z5]),(0,[z29,z0,z1,z6,z3,z4,z5]),(0,[z0,z1,z460,z6,z3,z4,z5]),(0,[z0,z461,z1,z6,z3,z4,z5]),(0,[z91,z0,z1,z6,z222,z4,z5])]],
   [[(0,[z0,z1,z6,z3,z4,z462,z5]),(0,[z463,z0,z1,z6,z3,z4,z5]),(1,[z0,z1,z3,z4,z5,z464])],[(0,[z94,z0,z1,z6,z3,z4,z5]),(0,[z465,z0,z1,z6,z3,z4,z5]),(0,[z0,z1,z6,z3,z4,z466,z5]),(0,[z49,z0,z1,z6,z3,z9,z5]),(0,[z0,z1,z6,z3,z4,z5,z467])],[(0,[z414,z0,z1,z6,z3,z4,z5]),(0,[z0,z46,z1,z32,z3,z4,z5]),(1,[z90,z1,z6,z3,z4,z5])],[(1,[z182,z8,z6,z3,z4,z5]),(0,[z0,z1,z6,z3,z4,z5,z468]),(0,[z0,z469,z1,z6,z3,z4,z5]),(0,[z470,z0,z1,z6,z3,z4,z5]),(0,[z471,z0,z1,z6,z3,z4,z5]),(0,[z0,z1,z6,z3,z472,z4,z5]),(0,[z0,z1,z32,z3,z440,z4,z5]),(0,[z0,z1,z6,z3,z19,z97,z5]),(0,[z0,z1,z6,z3,z19,z5,z410]),(0,[z0,z1,z6,z3,z4,z473,z5])],[(0,[z0,z1,z6,z474,z3,z4,z5]),(0,[z0,z1,z8,z30,z3,z4,z5]),(0,[z0,z1,z6,z3,z4,z475,z5]),(0,[z0,z1,z6,z12,z3,z4,z5]),(0,[z0,z32,z6,z30,z3,z4,z5]),(0,[z0,z38,z1,z6,z3,z9,z5]),(0,[z0,z1,z6,z476,z3,z4,z5]),(0,[z477,z0,z1,z6,z3,z4,z5]),(0,[z0,z1,z6,z3,z4,z5,z478])],[(0,[z21,z0,z1,z30,z3,z4,z5])],[(0,[z479,z0,z1,z6,z3,z4,z5]),(0,[z0,z1,z149,z6,z3,z4,z5]),(1,[z0,z1,z30,z3,z9,z5]),(0,[z76,z0,z1,z6,z30,z3,z5]),(1,[z0,z1,z6,z3,z5,z336]),(0,[z0,z1,z6,z480,z3,z4,z5]),(0,[z0,z1,z6,z3,z48,z19,z5])],[(0,[z94,z0,z6,z3,z4,z140,z5]),(0,[z105,z1,z6,z3,z4,z106,z5]),(0,[z0,z38,z1,z6,z86,z4,z5]),(0,[z0,z51,z1,z6,z3,z19,z5])]],
   [[(0,[z0,z1,z6,z3,z4,z481,z5]),(0,[z482,z0,z1,z6,z3,z4,z5]),(0,[z0,z1,z6,z3,z4,z483,z5]),(0,[z0,z484,z1,z6,z3,z4,z5]),(0,[z485,z0,z1,z6,z3,z4,z5]),(0,[z21,z0,z1,z3,z4,z270,z5])],[(0,[z94,z0,z1,z30,z3,z4,z5]),(0,[z139,z0,z1,z6,z3,z9,z5]),(0,[z0,z1,z6,z86,z3,z4,z5]),(0,[z486,z0,z1,z6,z3,z4,z5])],[(0,[z94,z129,z1,z6,z3,z4,z5]),(0,[z0,z487,z1,z6,z3,z4,z5]),(0,[z53,z0,z1,z32,z3,z4,z5]),(0,[z0,z1,z6,z3,z4,z488,z5])],[(0,[z489,z0,z1,z6,z3,z4,z5]),(0,[z0,z1,z6,z3,z490,z4,z5]),(0,[z0,z1,z6,z3,z18,z4,z5]),(0,[z0,z1,z6,z3,z4,z491,z5])],[(0,[z492,z0,z1,z6,z3,z4,z5]),(0,[z0,z1,z6,z3,z4,z493,z5]),(0,[z0,z1,z30,z3,z4,z97,z5]),(0,[z0,z1,z166,z32,z3,z4,z5])],[(0,[z494,z0,z1,z6,z3,z4,z5]),(0,[z118,z105,z1,z6,z3,z4,z5]),(0,[z0,z1,z6,z495,z3,z4,z5]),(0,[z0,z1,z496,z6,z3,z4,z5]),(0,[z120,z0,z1,z6,z3,z89,z5]),(0,[z120,z0,z1,z6,z3,z19,z5]),(0,[z0,z1,z6,z3,z4,z157,z5]),(0,[z0,z1,z6,z3,z9,z217,z5]),(1,[z214,z0,z1,z6,z3,z98])],[(0,[z497,z0,z1,z6,z3,z4,z5]),(0,[z0,z1,z149,z30,z3,z4,z5]),(0,[z0,z1,z30,z3,z16,z4,z5])],[(0,[z498,z0,z1,z6,z3,z4,z5]),(1,[z0,z38,z30,z3,z4,z5]),(0,[z35,z0,z1,z30,z3,z4,z5]),(1,[z290,z1,z6,z3,z4,z5])]],
   [[(0,[z124,z15,z0,z1,z6,z4,z5]),(0,[z0,z46,z1,z6,z3,z4,z5]),(0,[z0,z1,z6,z431,z3,z4,z5]),(0,[z499,z0,z1,z6,z3,z4,z5]),(0,[z0,z1,z6,z3,z4,z500,z5]),(0,[z0,z1,z6,z87,z3,z4,z5]),(0,[z0,z1,z6,z3,z4,z501,z5]),(0,[z0,z1,z6,z3,z4,z5,z502])],[(0,[z49,z0,z1,z13,z3,z4,z5]),(0,[z0,z1,z6,z3,z503,z4,z5]),(0,[z504,z0,z1,z6,z3,z4,z5])],[(1,[z0,z1,z130,z3,z4,z5]),(0,[z0,z1,z32,z3,z4,z5,z62]),(0,[z0,z1,z6,z3,z4,z366,z5]),(0,[z0,z1,z6,z3,z4,z505,z5]),(0,[z35,z0,z1,z3,z4,z5,z147])],[(0,[z0,z1,z6,z506,z3,z4,z5]),(0,[z43,z0,z1,z6,z3,z82,z5]),(0,[z0,z1,z6,z507,z3,z4,z5]),(0,[z489,z0,z1,z30,z3,z4,z5]),(0,[z0,z1,z6,z370,z3,z4,z5]),(0,[z53,z0,z1,z6,z61,z4,z5]),(1,[z63,z1,z6,z3,z19,z5])],[(0,[z0,z1,z6,z3,z4,z508,z5]),(0,[z0,z1,z6,z3,z509,z4,z5]),(0,[z510,z0,z1,z6,z3,z4,z5]),(0,[z0,z1,z6,z3,z3,z19,z5]),(1,[z391,z0,z1,z3,z4,z5])],[(1,[z0,z1,z358,z3,z4,z5]),(0,[z0,z51,z1,z6,z3,z9,z5]),(0,[z0,z1,z166,z6,z36,z4,z5]),(0,[z0,z296,z1,z6,z3,z19,z5]),(0,[z0,z1,z6,z3,z9,z19,z5]),(0,[z0,z1,z6,z3,z511,z4,z5])],[(0,[z0,z1,z6,z3,z512,z4,z5]),(0,[z0,z513,z1,z6,z3,z4,z5]),(0,[z0,z1,z6,z514,z3,z4,z5]),(0,[z0,z1,z30,z3,z61,z4,z5]),(0,[z0,z1,z30,z222,z3,z4,z5]),(0,[z0,z1,z6,z3,z4,z515,z5]),(0,[z0,z1,z6,z3,z4,z5,z516]),(0,[z0,z1,z6,z3,z19,z14,z5]),(0,[z214,z0,z1,z6,z3,z19,z5]),(0,[z0,z1,z6,z3,z4,z217,z5])],[(0,[z0,z1,z6,z226,z3,z4,z5]),(1,[z0,z1,z6,z3,z517,z5]),(0,[z0,z1,z6,z518,z3,z4,z5]),(0,[z302,z0,z1,z6,z3,z19,z5])]],
   [[(0,[z0,z1,z519,z6,z3,z4,z5]),(0,[z0,z46,z1,z30,z3,z4,z5]),(0,[z53,z0,z1,z6,z3,z4,z5]),(0,[z53,z0,z1,z6,z3,z517,z5]),(0,[z0,z38,z1,z6,z61,z4,z5]),(0,[z0,z520,z1,z6,z3,z4,z5]),(0,[z0,z1,z6,z386,z3,z4,z5])],[(0,[z182,z1,z6,z112,z3,z4,z5]),(0,[z417,z0,z1,z32,z3,z4,z5]),(0,[z0,z38,z6,z30,z3,z4,z5]),(0,[z521,z0,z1,z6,z3,z4,z5]),(0,[z0,z1,z6,z3,z4,z522,z5]),(0,[z0,z1,z6,z386,z9,z4,z5]),(0,[z0,z1,z6,z3,z88,z4,z5])],[(0,[z0,z1,z523,z6,z3,z4,z5]),(0,[z0,z129,z1,z6,z524,z4,z5]),(0,[z525,z0,z1,z6,z3,z4,z5]),(0,[z0,z1,z6,z3,z526,z4,z5]),(0,[z0,z1,z166,z6,z3,z4,z5]),(0,[z0,z1,z6,z36,z3,z4,z5])],[(0,[z527,z0,z1,z6,z3,z4,z5]),(0,[z0,z1,z6,z3,z9,z133,z5]),(0,[z105,z0,z1,z6,z3,z19,z5]),(0,[z0,z1,z6,z30,z3,z19,z5]),(0,[z0,z1,z32,z3,z82,z4,z5]),(0,[z0,z1,z6,z3,z4,z5,z528]),(0,[z0,z1,z6,z3,z4,z5,z230]),(0,[z1,z6,z3,z4,z97,z5,z413])],[(0,[z0,z1,z6,z351,z12,z4,z5]),(0,[z91,z96,z0,z1,z6,z4,z5]),(1,[z0,z1,z6,z356,z4,z5]),(1,[z0,z1,z6,z323,z3,z5]),(0,[z529,z0,z1,z6,z3,z4,z5]),(0,[z0,z530,z1,z6,z3,z4,z5]),(0,[z531,z0,z1,z6,z3,z4,z5]),(0,[z0,z1,z6,z3,z4,z78,z5])],[(0,[z0,z532,z1,z6,z3,z4,z5]),(0,[z91,z0,z1,z32,z3,z4,z5]),(0,[z0,z1,z6,z3,z61,z9,z5]),(0,[z0,z51,z1,z174,z3,z4,z5]),(0,[z0,z1,z6,z3,z19,z473,z5]),(0,[z0,z533,z1,z6,z3,z4,z5])],[(0,[z0,z1,z6,z3,z44,z19,z5]),(1,[z139,z1,z6,z3,z133,z5]),(0,[z0,z1,z32,z6,z3,z19,z5]),(0,[z0,z1,z6,z3,z270,z19,z5]),(0,[z534,z0,z1,z6,z3,z4,z5]),(0,[z0,z1,z121,z6,z3,z48,z5]),(0,[z0,z1,z6,z3,z4,z19,z5]),(0,[z214,z0,z1,z6,z3,z88,z5])],[(0,[z0,z1,z6,z112,z3,z4,z5]),(0,[z0,z1,z30,z3,z4,z14,z5]),(0,[z0,z1,z32,z3,z4,z5,z98]),(0,[z0,z296,z1,z6,z4,z19,z5]),(0,[z0,z1,z3,z4,z78,z19,z5])]],
   [[(0,[z96,z15,z1,z6,z3,z4,z5]),(0,[z0,z535,z1,z6,z3,z4,z5]),(0,[z21,z0,z1,z36,z3,z4,z5]),(1,[z0,z1,z6,z3,z491,z5])],[(1,[z417,z0,z30,z3,z4,z5]),(0,[z0,z6,z3,z4,z140,z5,z107]),(0,[z0,z1,z6,z3,z536,z4,z5]),(0,[z0,z1,z6,z3,z19,z5,z62]),(1,[z0,z1,z6,z3,z92,z5])],[(0,[z0,z1,z149,z6,z3,z19,z5]),(0,[z0,z1,z30,z456,z3,z4,z5]),(0,[z0,z1,z30,z30,z3,z4,z5]),(0,[z0,z1,z166,z30,z3,z4,z5]),(0,[z53,z0,z1,z381,z3,z4,z5]),(0,[z21,z0,z218,z1,z6,z3,z5]),(0,[z537,z0,z1,z6,z3,z4,z5]),(0,[z0,z1,z6,z3,z3,z9,z5]),(0,[z0,z1,z6,z3,z4,z5,z538]),(0,[z0,z539,z1,z6,z3,z4,z5])],[(0,[z540,z0,z1,z6,z3,z4,z5]),(1,[z0,z1,z6,z3,z181,z5]),(0,[z0,z1,z6,z3,z541,z4,z5]),(0,[z0,z1,z6,z3,z542,z4,z5]),(0,[z0,z1,z6,z3,z543,z4,z5]),(0,[z0,z38,z6,z86,z3,z4,z5]),(0,[z0,z296,z1,z6,z3,z9,z5]),(0,[z0,z1,z6,z3,z9,z9,z5]),(0,[z0,z1,z6,z3,z4,z5,z464])],[(0,[z544,z0,z1,z6,z3,z4,z5]),(0,[z0,z1,z6,z545,z3,z4,z5]),(0,[z0,z1,z6,z3,z9,z5,z26]),(0,[z546,z0,z1,z6,z3,z4,z5]),(0,[z0,z1,z547,z6,z3,z4,z5]),(0,[z548,z0,z1,z6,z3,z4,z5]),(0,[z0,z549,z1,z6,z3,z4,z5]),(0,[z0,z1,z6,z3,z550,z4,z5])],[(0,[z551,z0,z1,z6,z3,z4,z5]),(0,[z552,z0,z1,z6,z3,z4,z5]),(0,[z15,z0,z1,z6,z4,z97,z5]),(0,[z0,z1,z6,z3,z133,z4,z5]),(0,[z0,z1,z6,z3,z4,z5,z376]),(1,[z0,z1,z32,z3,z19,z5]),(0,[z0,z1,z6,z3,z421,z4,z5]),(0,[z0,z1,z6,z3,z4,z450,z5]),(0,[z0,z1,z6,z86,z3,z19,z5]),(0,[z0,z1,z6,z3,z4,z553,z5]),(0,[z0,z1,z6,z3,z4,z5,z554]),(0,[z0,z1,z6,z3,z555,z4,z5]),(0,[z302,z0,z1,z6,z3,z9,z5])],[(0,[z0,z1,z6,z3,z556,z4,z5]),(0,[z557,z0,z1,z6,z3,z4,z5]),(0,[z0,z1,z6,z3,z102,z4,z5]),(0,[z120,z0,z1,z6,z3,z82,z5]),(0,[z0,z1,z6,z3,z4,z5,z558]),(0,[z0,z1,z6,z3,z559,z4,z5])],[(0,[z0,z1,z6,z3,z4,z5,z560]),(0,[z417,z0,z1,z6,z3,z4,z5]),(1,[z352,z1,z6,z3,z4,z5]),(0,[z0,z1,z6,z222,z4,z97,z5])]],
   [[(0,[z182,z0,z1,z32,z3,z4,z5]),(0,[z0,z1,z6,z3,z561,z4,z5]),(0,[z0,z218,z1,z562,z3,z4,z5]),(0,[z563,z0,z1,z6,z3,z4,z5])],[(0,[z105,z0,z1,z6,z3,z4,z106]),(0,[z0,z1,z6,z30,z3,z9,z5]),(0,[z0,z1,z32,z3,z4,z89,z5]),(0,[z0,z564,z1,z6,z3,z4,z5]),(1,[z0,z1,z562,z3,z4,z5]),(0,[z565,z0,z1,z6,z3,z4,z5])],[(0,[z0,z1,z392,z6,z3,z4,z5]),(0,[z43,z0,z1,z121,z6,z3,z5]),(1,[z0,z30,z3,z61,z4,z5]),(0,[z0,z1,z30,z3,z4,z5,z62]),(0,[z566,z0,z1,z6,z3,z4,z5]),(0,[z277,z0,z1,z6,z3,z4,z5]),(0,[z214,z0,z1,z6,z3,z4,z217])],[(0,[z94,z0,z1,z6,z3,z9,z5]),(0,[z0,z1,z6,z3,z4,z567,z5]),(0,[z0,z1,z6,z3,z4,z568,z5]),(0,[z0,z1,z30,z3,z4,z569,z5]),(0,[z0,z570,z1,z6,z3,z4,z5]),(0,[z0,z1,z427,z6,z3,z4,z5]),(0,[z91,z0,z1,z6,z3,z4,z5])],[(0,[z0,z1,z6,z571,z3,z4,z5]),(0,[z0,z1,z6,z572,z3,z4,z5]),(0,[z0,z1,z32,z6,z3,z9,z5]),(1,[z0,z1,z6,z3,z54,z5]),(0,[z0,z1,z6,z3,z4,z5,z573]),(0,[z0,z1,z6,z3,z4,z5,z574]),(0,[z0,z1,z6,z3,z4,z5,z575])],[(0,[z11,z1,z6,z12,z3,z4,z5]),(0,[z0,z1,z6,z3,z4,z5,z26]),(0,[z414,z0,z1,z6,z3,z5,z26]),(1,[z109,z0,z1,z6,z3,z5]),(0,[z0,z1,z166,z6,z18,z4,z5]),(0,[z576,z0,z1,z6,z3,z4,z5]),(0,[z0,z1,z6,z3,z88,z217,z5])],[(0,[z0,z1,z577,z6,z3,z4,z5]),(0,[z11,z0,z1,z149,z3,z4,z5]),(0,[z0,z1,z6,z12,z3,z9,z5]),(0,[z578,z0,z1,z6,z3,z4,z5]),(0,[z0,z1,z6,z3,z16,z4,z5]),(0,[z0,z1,z30,z3,z18,z4,z5]),(0,[z579,z0,z1,z6,z3,z4,z5]),(1,[z0,z1,z6,z61,z19,z5]),(0,[z0,z1,z6,z3,z9,z82,z5]),(0,[z0,z1,z6,z3,z4,z580,z5]),(0,[z0,z1,z6,z3,z19,z5,z98])],[(0,[z581,z0,z1,z6,z3,z4,z5]),(0,[z15,z0,z1,z6,z61,z4,z5]),(0,[z0,z1,z582,z6,z3,z4,z5]),(0,[z0,z1,z32,z3,z4,z5,z107]),(1,[z135,z1,z6,z3,z4,z5]),(0,[z0,z1,z6,z86,z4,z19,z5]),(0,[z0,z1,z6,z3,z4,z5,z583]),(0,[z0,z1,z6,z3,z4,z5,z584])]],
   [[(0,[z0,z1,z6,z3,z4,z5,z585]),(0,[z0,z1,z149,z6,z3,z9,z5]),(0,[z586,z0,z1,z6,z3,z4,z5]),(1,[z0,z1,z6,z3,z5,z230])],[(0,[z0,z129,z1,z6,z3,z233,z5]),(0,[z0,z1,z6,z222,z61,z4,z5]),(0,[z587,z0,z1,z6,z3,z4,z5]),(0,[z0,z1,z588,z6,z3,z4,z5]),(0,[z315,z0,z1,z6,z3,z9,z5])],[(0,[z0,z1,z6,z3,z4,z589,z5]),(1,[z0,z1,z327,z3,z4,z5]),(0,[z0,z1,z6,z3,z517,z4,z5]),(0,[z0,z1,z2,z6,z3,z4,z5]),(0,[z0,z218,z1,z6,z3,z89,z5]),(0,[z0,z218,z1,z6,z3,z19,z5])],[(0,[z0,z1,z590,z6,z3,z4,z5]),(0,[z91,z0,z1,z30,z3,z4,z5]),(0,[z53,z0,z1,z327,z3,z4,z5]),(0,[z0,z1,z6,z86,z3,z142,z5]),(0,[z0,z1,z6,z86,z3,z9,z5]),(0,[z0,z1,z6,z3,z4,z591,z5]),(0,[z0,z1,z592,z6,z3,z4,z5]),(1,[z0,z1,z6,z3,z19,z5]),(0,[z0,z593,z1,z6,z3,z4,z5])],[(0,[z0,z1,z6,z351,z3,z4,z5]),(0,[z0,z1,z6,z112,z3,z409,z5]),(0,[z0,z1,z6,z3,z4,z5,z594]),(0,[z41,z0,z1,z30,z3,z4,z5]),(0,[z53,z0,z1,z6,z3,z19,z5]),(1,[z0,z1,z166,z36,z4,z5]),(0,[z0,z1,z6,z386,z3,z19,z5]),(0,[z326,z0,z1,z6,z3,z9,z5]),(0,[z595,z0,z1,z6,z3,z4,z5])],[(0,[z0,z1,z6,z130,z3,z4,z5]),(0,[z0,z1,z6,z3,z4,z287,z5]),(0,[z0,z1,z6,z3,z4,z5,z596]),(0,[z0,z1,z6,z3,z18,z9,z5]),(0,[z597,z0,z1,z6,z3,z4,z5]),(0,[z0,z1,z6,z598,z3,z4,z5]),(0,[z0,z1,z6,z3,z88,z19,z5])],[(0,[z182,z0,z1,z6,z3,z4,z5]),(0,[z599,z0,z1,z6,z3,z4,z5]),(0,[z0,z1,z6,z3,z600,z4,z5]),(0,[z0,z1,z6,z3,z4,z5,z601]),(0,[z0,z1,z6,z602,z3,z4,z5]),(0,[z0,z603,z1,z6,z3,z4,z5]),(0,[z0,z604,z1,z6,z3,z4,z5]),(0,[z605,z0,z1,z6,z3,z4,z5]),(0,[z0,z1,z166,z6,z3,z19,z5]),(0,[z0,z1,z6,z3,z92,z4,z5])],[(0,[z0,z129,z1,z32,z3,z4,z5]),(0,[z0,z606,z1,z6,z3,z4,z5]),(0,[z0,z1,z6,z3,z4,z607,z5]),(1,[z288,z0,z6,z3,z4,z5]),(0,[z0,z608,z1,z6,z3,z4,z5]),(0,[z49,z0,z1,z6,z87,z4,z5]),(0,[z0,z1,z6,z609,z3,z4,z5]),(0,[z0,z1,z6,z3,z188,z14,z5]),(0,[z610,z0,z1,z6,z3,z4,z5]),(0,[z395,z0,z1,z6,z3,z4,z5])]],
   [[(0,[z96,z0,z1,z32,z3,z4,z5]),(0,[z0,z1,z611,z6,z3,z4,z5]),(0,[z0,z1,z6,z358,z3,z4,z5]),(0,[z220,z0,z1,z6,z3,z4,z5]),(0,[z0,z1,z6,z3,z4,z612,z5])],[(0,[z613,z0,z1,z6,z3,z4,z5]),(0,[z105,z1,z8,z6,z3,z4,z5]),(0,[z0,z38,z1,z6,z3,z19,z5]),(0,[z0,z1,z6,z3,z4,z614,z5]),(0,[z124,z0,z1,z6,z18,z4,z5]),(0,[z0,z1,z36,z3,z4,z14,z5]),(0,[z0,z1,z615,z6,z3,z4,z5])],[(0,[z0,z1,z6,z616,z3,z4,z5]),(0,[z214,z139,z0,z1,z6,z3,z5])],[(0,[z43,z1,z6,z112,z3,z4,z5]),(0,[z0,z1,z30,z386,z3,z4,z5]),(0,[z0,z1,z6,z3,z4,z5,z617]),(0,[z135,z1,z6,z3,z61,z4,z5]),(0,[z0,z1,z6,z3,z4,z618,z5]),(0,[z49,z0,z6,z3,z4,z5,z107]),(0,[z0,z1,z6,z3,z4,z5,z619])],[(0,[z182,z0,z6,z3,z4,z140,z5]),(0,[z25,z0,z1,z6,z3,z4,z26]),(0,[z35,z0,z1,z32,z3,z4,z5]),(0,[z0,z1,z6,z3,z620,z4,z5]),(0,[z0,z1,z3,z4,z5,z464,z62])],[(0,[z182,z0,z129,z6,z3,z4,z5]),(0,[z94,z0,z8,z6,z3,z4,z5]),(0,[z96,z0,z1,z6,z386,z4,z5]),(0,[z43,z139,z1,z6,z3,z4,z5]),(0,[z0,z1,z6,z3,z4,z5,z621]),(0,[z0,z1,z30,z36,z3,z4,z5]),(0,[z0,z1,z6,z3,z4,z5,z622]),(0,[z0,z1,z166,z36,z3,z4,z5]),(0,[z0,z1,z6,z3,z188,z4,z5])],[(0,[z182,z0,z1,z30,z3,z4,z5]),(0,[z0,z1,z6,z623,z3,z4,z5]),(0,[z139,z0,z1,z6,z3,z89,z5]),(0,[z0,z1,z121,z32,z3,z4,z5]),(0,[z0,z1,z6,z3,z19,z5,z107]),(0,[z0,z1,z6,z3,z4,z145,z5]),(0,[z0,z1,z6,z3,z4,z5,z624])],[(0,[z625,z0,z1,z6,z3,z4,z5]),(0,[z0,z1,z6,z3,z9,z626,z5]),(0,[z0,z1,z6,z222,z3,z491,z5]),(0,[z0,z1,z6,z3,z253,z4,z5]),(1,[z1,z6,z3,z4,z5,z413])]],
   [[(0,[z627,z0,z1,z6,z3,z4,z5]),(0,[z21,z0,z1,z6,z3,z270,z5]),(0,[z548,z0,z1,z6,z3,z19,z5])],[(0,[z105,z94,z1,z6,z3,z4,z5]),(0,[z105,z1,z6,z12,z3,z4,z5]),(0,[z0,z1,z30,z3,z4,z89,z5]),(0,[z0,z1,z30,z3,z4,z19,z5]),(0,[z628,z0,z1,z6,z3,z4,z5]),(0,[z0,z1,z99,z6,z3,z4,z14]),(1,[z0,z296,z1,z6,z19,z5]),(0,[z552,z0,z1,z6,z3,z19,z5]),(0,[z0,z1,z6,z3,z4,z5,z629]),(0,[z0,z1,z6,z3,z9,z5,z62])],[(0,[z0,z1,z6,z3,z4,z630,z5]),(0,[z0,z1,z6,z3,z4,z631,z5]),(0,[z0,z1,z30,z112,z3,z4,z5]),(0,[z0,z1,z6,z632,z3,z4,z5]),(0,[z0,z1,z6,z3,z4,z5,z633]),(0,[z53,z0,z1,z6,z3,z9,z5]),(0,[z124,z0,z1,z6,z3,z19,z5]),(0,[z0,z1,z6,z634,z3,z4,z5]),(0,[z0,z1,z6,z386,z3,z9,z5])],[(0,[z182,z0,z1,z204,z3,z4,z5]),(0,[z417,z0,z1,z6,z3,z19,z5]),(0,[z0,z1,z6,z3,z635,z4,z5]),(0,[z0,z1,z6,z3,z4,z636,z5])],[(0,[z0,z1,z6,z3,z181,z4,z5]),(0,[z139,z0,z1,z6,z3,z133,z5]),(0,[z0,z1,z6,z356,z133,z4,z5]),(1,[z0,z1,z6,z4,z5,z376]),(0,[z0,z1,z323,z30,z3,z4,z5]),(0,[z0,z1,z6,z381,z3,z4,z5]),(0,[z0,z1,z166,z6,z3,z9,z5]),(0,[z0,z1,z6,z3,z526,z9,z5])],[(0,[z0,z129,z1,z6,z3,z4,z5]),(0,[z637,z0,z1,z6,z3,z4,z5]),(0,[z0,z638,z1,z6,z3,z4,z5]),(0,[z53,z0,z1,z6,z86,z4,z5]),(0,[z0,z1,z6,z61,z4,z19,z5]),(0,[z0,z1,z6,z386,z86,z4,z5]),(0,[z0,z1,z6,z3,z9,z5,z639])],[(0,[z640,z0,z1,z6,z3,z4,z5]),(0,[z96,z0,z1,z6,z3,z4,z5]),(0,[z0,z1,z641,z6,z3,z4,z5]),(0,[z0,z642,z1,z6,z3,z4,z5]),(0,[z0,z1,z32,z3,z4,z5,z617]),(0,[z0,z1,z6,z3,z4,z643,z5]),(1,[z95,z1,z6,z3,z4,z5]),(0,[z277,z0,z1,z6,z3,z19,z5])],[(0,[z0,z1,z6,z3,z524,z4,z5]),(0,[z0,z1,z6,z3,z4,z5,z644]),(0,[z0,z1,z6,z3,z19,z5,z26]),(0,[z0,z1,z645,z32,z3,z4,z5]),(0,[z437,z0,z1,z6,z3,z4,z5]),(1,[z0,z1,z6,z267,z4,z5]),(0,[z0,z646,z1,z6,z3,z4,z5]),(0,[z91,z0,z1,z6,z3,z19,z5]),(0,[z0,z533,z1,z6,z3,z9,z5])]],
   [[(0,[z0,z1,z30,z3,z133,z4,z5]),(0,[z124,z0,z1,z166,z3,z4,z5]),(0,[z0,z1,z36,z3,z18,z4,z5]),(0,[z0,z1,z6,z3,z4,z626,z5])],[(0,[z0,z1,z6,z112,z3,z9,z5]),(1,[z0,z1,z174,z3,z4,z5]),(0,[z0,z1,z6,z3,z88,z4,z217])],[(1,[z118,z1,z149,z3,z4,z5]),(1,[z0,z1,z6,z3,z287,z5]),(0,[z0,z1,z6,z3,z16,z19,z5]),(1,[z15,z1,z6,z112,z4,z5]),(0,[z0,z1,z6,z3,z409,z4,z5]),(0,[z43,z0,z1,z32,z3,z4,z5]),(1,[z0,z1,z6,z4,z568,z5]),(0,[z0,z1,z647,z6,z3,z4,z5]),(0,[z0,z1,z6,z3,z4,z648,z5]),(0,[z0,z1,z6,z3,z4,z219,z5]),(0,[z35,z0,z1,z6,z3,z4,z5]),(0,[z0,z1,z6,z3,z390,z4,z5]),(0,[z0,z1,z6,z3,z4,z5,z62]),(1,[z395,z1,z6,z3,z4,z5])],[(1,[z141,z0,z1,z6,z3,z5]),(0,[z0,z1,z6,z3,z4,z569,z5]),(0,[z53,z0,z38,z6,z3,z4,z5]),(0,[z53,z0,z6,z3,z61,z4,z5]),(0,[z1,z6,z3,z102,z61,z4,z5]),(0,[z0,z218,z1,z6,z3,z82,z5]),(0,[z649,z0,z1,z6,z3,z4,z5])],[(0,[z0,z1,z650,z6,z3,z4,z5]),(0,[z0,z1,z6,z562,z3,z4,z5]),(0,[z0,z1,z6,z651,z3,z4,z5]),(0,[z21,z0,z1,z121,z3,z4,z5]),(0,[z0,z1,z121,z6,z3,z4,z5]),(0,[z0,z1,z121,z6,z3,z270,z5]),(0,[z0,z1,z6,z3,z9,z652,z5])],[(0,[z0,z129,z1,z30,z3,z4,z5]),(0,[z0,z1,z653,z6,z3,z4,z5])],[(0,[z0,z1,z6,z3,z654,z4,z5]),(0,[z96,z0,z1,z30,z3,z4,z5]),(0,[z1,z6,z112,z3,z133,z4,z5]),(0,[z0,z655,z1,z6,z3,z4,z5]),(0,[z0,z1,z6,z3,z4,z5,z639]),(0,[z0,z1,z6,z3,z9,z5,z98]),(1,[z91,z0,z1,z6,z4,z62])],[(0,[z96,z129,z1,z6,z3,z4,z5]),(0,[z288,z0,z1,z6,z3,z4,z5]),(0,[z120,z0,z6,z3,z4,z89,z5]),(0,[z214,z0,z1,z6,z3,z5,z98])]],
   [[(0,[z0,z1,z6,z3,z4,z5,z656]),(0,[z15,z0,z1,z6,z3,z19,z5]),(0,[z657,z0,z1,z6,z3,z4,z5]),(0,[z0,z1,z30,z3,z4,z5,z26]),(0,[z658,z0,z1,z6,z3,z4,z5]),(0,[z124,z0,z1,z6,z3,z9,z5]),(0,[z0,z1,z6,z3,z659,z4,z5])],[(0,[z417,z0,z1,z6,z3,z9,z5]),(0,[z660,z0,z1,z6,z3,z4,z5]),(1,[z0,z1,z13,z3,z4,z5]),(0,[z277,z0,z1,z3,z4,z19,z5])],[(0,[z0,z1,z6,z3,z4,z5,z661]),(0,[z0,z46,z32,z6,z3,z4,z5]),(0,[z0,z1,z6,z3,z61,z19,z5]),(0,[z120,z0,z218,z6,z3,z4,z5]),(0,[z0,z1,z3,z48,z4,z270,z5]),(0,[z0,z1,z6,z3,z662,z4,z5]),(0,[z0,z1,z6,z222,z3,z19,z5])],[(0,[z0,z1,z6,z3,z4,z663,z5]),(0,[z141,z0,z1,z6,z3,z4,z5]),(0,[z0,z1,z664,z6,z3,z4,z5]),(0,[z0,z1,z6,z3,z82,z4,z5]),(0,[z0,z1,z6,z3,z4,z665,z5]),(1,[z21,z0,z1,z3,z270,z5]),(0,[z0,z608,z1,z6,z3,z19,z5])],[(0,[z0,z129,z1,z392,z3,z4,z5]),(0,[z0,z1,z6,z666,z3,z4,z5]),(0,[z1,z6,z12,z3,z4,z5,z26]),(0,[z0,z1,z6,z133,z4,z568,z5]),(0,[z0,z1,z121,z30,z3,z4,z5])],[(0,[z35,z118,z0,z1,z3,z4,z5]),(0,[z0,z667,z1,z6,z3,z4,z5]),(0,[z0,z1,z645,z6,z3,z4,z5]),(0,[z0,z1,z6,z3,z4,z5,z668]),(0,[z63,z0,z1,z6,z3,z4,z5]),(0,[z91,z0,z1,z6,z3,z9,z5]),(0,[z0,z1,z6,z3,z4,z652,z5]),(0,[z0,z1,z6,z669,z3,z4,z5])],[(0,[z670,z0,z1,z6,z3,z4,z5]),(0,[z1,z6,z112,z3,z4,z5,z26]),(0,[z0,z1,z6,z386,z61,z4,z5]),(0,[z671,z0,z1,z6,z3,z4,z5])],[(0,[z0,z1,z6,z672,z3,z4,z5]),(0,[z1,z6,z112,z3,z16,z4,z5]),(0,[z139,z0,z1,z6,z3,z82,z5]),(0,[z0,z1,z6,z3,z673,z4,z5]),(0,[z0,z1,z6,z3,z4,z5,z98])]],
   [[(0,[z118,z0,z1,z149,z3,z4,z5]),(0,[z0,z1,z6,z3,z16,z9,z5]),(0,[z91,z15,z0,z1,z6,z4,z5]),(0,[z0,z1,z6,z323,z3,z4,z5]),(0,[z0,z1,z6,z3,z9,z89,z5]),(0,[z674,z0,z1,z6,z3,z4,z5]),(0,[z0,z1,z6,z3,z4,z675,z5]),(0,[z0,z1,z6,z3,z4,z676,z5]),(0,[z0,z677,z1,z6,z3,z4,z5])],[(0,[z118,z1,z149,z6,z3,z4,z5]),(0,[z0,z1,z678,z6,z3,z4,z5]),(0,[z0,z1,z30,z3,z600,z4,z5]),(0,[z0,z1,z30,z3,z4,z5,z601]),(1,[z277,z0,z1,z3,z4,z5])],[(0,[z0,z1,z679,z6,z3,z4,z5]),(0,[z0,z129,z1,z6,z281,z4,z5]),(0,[z15,z0,z1,z6,z4,z19,z5]),(0,[z0,z1,z6,z3,z4,z680,z5]),(0,[z0,z1,z6,z3,z4,z54,z5])],[(0,[z0,z1,z8,z6,z3,z19,z5]),(0,[z681,z0,z1,z6,z3,z4,z5]),(0,[z0,z1,z6,z86,z4,z5,z62]),(0,[z0,z1,z6,z682,z3,z4,z5]),(0,[z0,z683,z1,z6,z3,z4,z5]),(1,[z0,z1,z6,z222,z4,z97])],[(0,[z182,z0,z1,z272,z3,z4,z5]),(0,[z0,z1,z6,z170,z3,z4,z5]),(0,[z684,z0,z1,z6,z3,z4,z5]),(0,[z105,z1,z6,z112,z3,z4,z5]),(0,[z21,z0,z1,z6,z3,z19,z5]),(0,[z685,z0,z1,z6,z3,z4,z5])],[(0,[z0,z1,z602,z30,z3,z4,z5]),(0,[z0,z1,z6,z686,z3,z4,z5])],[(0,[z687,z0,z1,z6,z3,z4,z5]),(0,[z0,z1,z6,z3,z4,z688,z5]),(0,[z15,z0,z1,z6,z3,z9,z5]),(0,[z0,z1,z6,z3,z9,z5,z107]),(0,[z0,z1,z6,z3,z151,z4,z5])],[(0,[z0,z1,z6,z689,z3,z4,z5]),(1,[z0,z1,z6,z3,z219,z5]),(0,[z0,z1,z6,z3,z4,z690,z5]),(0,[z0,z1,z6,z3,z4,z5,z691])]],
   [[(1,[z94,z129,z6,z3,z4,z5]),(0,[z94,z0,z1,z6,z3,z19,z5]),(0,[z0,z1,z6,z3,z4,z692,z5]),(1,[z15,z0,z1,z6,z19,z5]),(0,[z43,z0,z1,z30,z3,z4,z5]),(0,[z693,z0,z1,z6,z3,z4,z5]),(1,[z0,z1,z6,z86,z19,z5]),(0,[z0,z1,z6,z3,z4,z5,z694]),(0,[z90,z0,z1,z6,z3,z4,z5]),(0,[z0,z1,z6,z222,z3,z9,z5]),(0,[z0,z1,z6,z3,z9,z88,z5])],[(0,[z0,z1,z6,z3,z695,z4,z5]),(0,[z15,z0,z1,z6,z86,z4,z5]),(0,[z696,z0,z1,z6,z3,z4,z5]),(0,[z47,z0,z1,z32,z3,z4,z5]),(0,[z120,z0,z1,z148,z3,z4,z5]),(0,[z0,z1,z6,z3,z4,z89,z5]),(1,[z0,z260,z6,z3,z4,z5]),(1,[z124,z0,z1,z18,z4,z5])],[(0,[z697,z0,z1,z6,z3,z4,z5]),(0,[z124,z21,z0,z1,z3,z4,z5]),(0,[z698,z0,z1,z6,z3,z4,z5]),(1,[z1,z6,z3,z4,z157,z5])],[(0,[z0,z1,z6,z3,z4,z699,z5]),(0,[z0,z1,z6,z3,z700,z4,z5]),(0,[z0,z1,z6,z12,z3,z19,z5]),(0,[z0,z1,z701,z6,z3,z4,z5])],[(0,[z702,z0,z1,z6,z3,z4,z5]),(0,[z0,z703,z1,z6,z3,z4,z5]),(0,[z0,z1,z6,z3,z19,z648,z5])],[],[(1,[z0,z1,z6,z524,z4,z5]),(0,[z0,z1,z6,z3,z704,z4,z5]),(0,[z0,z1,z6,z3,z4,z705,z5]),(0,[z417,z0,z6,z30,z3,z4,z5]),(0,[z0,z218,z6,z3,z82,z4,z5]),(0,[z35,z0,z1,z6,z3,z19,z5])],[(1,[z165,z0,z1,z6,z4,z5]),(0,[z0,z1,z6,z3,z4,z5,z107]),(0,[z0,z1,z6,z3,z706,z4,z5])]]]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkB : List (List (List (ℕ × List W))) :=
  [[[(0,[z15,z1,z6,z157,z19,z5]),(0,[z707,z0,z1,z3,z4,z5])],[(0,[z135,z30,z3,z61,z4,z5]),(0,[z1,z30,z3,z4,z157,z5]),(0,[z0,z1,z6,z3,z5,z708])],[(0,[z165,z0,z1,z6,z170,z5]),(0,[z0,z1,z3,z709,z19,z5]),(0,[z352,z1,z6,z3,z19,z5])],[(0,[z94,z487,z6,z3,z4,z5]),(0,[z96,z1,z6,z710,z4,z5]),(0,[z96,z1,z6,z4,z157,z5]),(0,[z288,z71,z0,z6,z4,z5]),(0,[z0,z1,z6,z3,z711,z5])],[(0,[z96,z129,z1,z6,z19,z5]),(0,[z0,z1,z6,z3,z712,z5]),(0,[z0,z1,z32,z170,z3,z5]),(0,[z0,z1,z6,z3,z713,z5]),(0,[z0,z1,z6,z3,z714,z5])],[(0,[z1,z6,z112,z710,z4,z5]),(0,[z0,z6,z3,z715,z4,z5]),(0,[z0,z34,z30,z3,z4,z5]),(0,[z0,z30,z3,z61,z19,z5])],[(0,[z94,z129,z6,z3,z9,z5]),(0,[z0,z1,z6,z453,z9,z5])],[(0,[z141,z0,z1,z32,z3,z5]),(0,[z0,z42,z30,z3,z4,z5]),(0,[z716,z0,z1,z6,z3,z5]),(0,[z124,z0,z1,z18,z9,z5])],[(0,[z0,z1,z6,z3,z5,z717]),(0,[z718,z0,z1,z3,z4,z5])],[(0,[z105,z1,z6,z3,z4,z475]),(0,[z118,z1,z149,z3,z4,z5]),(0,[z0,z30,z386,z61,z4,z5]),(0,[z0,z1,z719,z3,z4,z5])],[(0,[z0,z1,z6,z474,z19,z5]),(0,[z417,z0,z30,z3,z9,z5])],[(0,[z540,z0,z1,z6,z19,z5]),(0,[z0,z108,z6,z3,z82,z5]),(0,[z0,z1,z6,z3,z720,z5]),(0,[z0,z1,z6,z3,z5,z721]),(0,[z277,z0,z608,z1,z3,z5])],[(0,[z0,z1,z6,z3,z722,z5]),(0,[z0,z1,z6,z3,z723,z5]),(0,[z0,z1,z6,z86,z491,z5]),(0,[z0,z1,z6,z186,z19,z5]),(0,[z0,z1,z724,z3,z4,z5])],[(0,[z94,z352,z6,z3,z4,z5]),(0,[z0,z30,z3,z4,z680,z5]),(0,[z0,z1,z327,z3,z19,z5]),(0,[z0,z1,z6,z3,z725,z5]),(0,[z1,z6,z3,z4,z5,z726]),(0,[z727,z1,z6,z3,z4,z5])],[(0,[z0,z1,z6,z673,z19,z5])],[(0,[z0,z1,z728,z3,z4,z5]),(0,[z1,z6,z3,z4,z5,z729]),(0,[z0,z1,z6,z591,z19,z5]),(0,[z0,z1,z166,z36,z19,z5])]],
   [[(0,[z158,z0,z1,z6,z19,z5]),(0,[z730,z0,z1,z6,z5,z376]),(0,[z0,z1,z13,z3,z4,z5]),(0,[z0,z1,z30,z3,z5,z717]),(0,[z0,z83,z30,z3,z4,z5]),(0,[z352,z1,z6,z3,z9,z5]),(0,[z49,z0,z6,z241,z4,z107])],[(0,[z25,z6,z3,z4,z70,z26]),(0,[z0,z34,z3,z18,z4,z5])],[(0,[z0,z1,z6,z3,z731,z5]),(0,[z0,z1,z6,z170,z3,z5]),(0,[z0,z1,z3,z4,z732,z5]),(0,[z288,z0,z6,z3,z19,z5])],[(0,[z0,z1,z733,z3,z4,z5]),(0,[z0,z30,z3,z61,z9,z5])],[(0,[z0,z1,z6,z281,z734,z5]),(0,[z63,z1,z3,z78,z19,z5])],[(0,[z716,z0,z1,z30,z3,z5]),(0,[z0,z1,z6,z659,z9,z5])],[(0,[z118,z1,z735,z3,z4,z5]),(0,[z0,z1,z736,z3,z4,z5]),(0,[z0,z1,z99,z3,z4,z280]),(0,[z49,z0,z6,z3,z336,z107])],[(0,[z0,z737,z6,z3,z4,z5]),(0,[z1,z6,z710,z16,z4,z5]),(0,[z0,z1,z52,z3,z4,z5])],[(0,[z0,z1,z6,z3,z738,z5]),(0,[z739,z0,z1,z3,z19,z5]),(0,[z0,z1,z6,z86,z54,z5]),(0,[z35,z0,z1,z3,z4,z740]),(0,[z63,z277,z0,z1,z3,z5]),(0,[z0,z1,z741,z3,z4,z5]),(0,[z742,z1,z6,z3,z5,z413])],[(0,[z0,z1,z4,z5,z376,z235]),(0,[z0,z1,z32,z3,z237,z5])],[(0,[z0,z192,z32,z3,z4,z5]),(0,[z71,z0,z1,z6,z4,z5]),(0,[z262,z0,z1,z3,z366,z5]),(0,[z743,z1,z6,z3,z4,z5]),(0,[z744,z1,z6,z3,z19,z5])],[(0,[z0,z1,z6,z4,z745,z5]),(0,[z0,z30,z3,z7,z4,z5]),(0,[z0,z1,z327,z3,z9,z5]),(0,[z0,z1,z746,z3,z4,z5])],[(0,[z747,z1,z6,z3,z4,z5]),(1,[z0,z6,z3,z4,z748]),(0,[z749,z0,z1,z6,z3,z5])],[(0,[z0,z1,z750,z3,z4,z5]),(0,[z0,z1,z32,z3,z50,z5]),(0,[z0,z38,z6,z86,z142,z5]),(0,[z21,z0,z1,z6,z163,z5]),(0,[z0,z1,z166,z36,z9,z5])],[(0,[z0,z1,z6,z3,z219,z5])],[(0,[z0,z1,z6,z751,z3,z5]),(0,[z257,z0,z1,z6,z19,z5]),(0,[z0,z1,z752,z3,z4,z5]),(0,[z76,z0,z1,z121,z3,z5]),(0,[z0,z1,z32,z3,z253,z5]),(0,[z0,z1,z6,z3,z753,z5])]],
   [[(0,[z0,z1,z130,z524,z4,z5]),(0,[z288,z0,z6,z3,z9,z5]),(0,[z0,z1,z6,z3,z754,z5]),(0,[z755,z1,z6,z3,z4,z5])],[(0,[z95,z1,z6,z3,z19,z5])],[(0,[z0,z1,z756,z3,z4,z5]),(0,[z124,z0,z1,z659,z4,z5]),(0,[z0,z757,z1,z6,z3,z5])],[(0,[z165,z0,z1,z32,z4,z5]),(0,[z96,z1,z6,z4,z5,z413]),(0,[z0,z1,z6,z3,z758,z5]),(0,[z759,z1,z6,z3,z4,z5]),(0,[z0,z1,z6,z222,z491,z97])],[(0,[z35,z0,z1,z3,z4,z10]),(0,[z414,z0,z6,z3,z5,z70]),(0,[z0,z30,z61,z4,z5,z62]),(0,[z0,z1,z6,z3,z760,z5]),(0,[z1,z32,z761,z3,z4,z5]),(0,[z0,z1,z762,z3,z4,z5])],[(0,[z479,z0,z1,z6,z19,z5]),(0,[z118,z1,z149,z3,z19,z5]),(0,[z395,z1,z6,z3,z19,z5])],[(0,[z1,z763,z6,z3,z4,z5]),(0,[z120,z0,z310,z6,z3,z5]),(0,[z0,z1,z6,z3,z764,z5])],[(0,[z0,z1,z30,z751,z3,z5]),(0,[z352,z1,z358,z3,z4,z5]),(0,[z0,z1,z6,z3,z237,z5]),(0,[z0,z1,z6,z3,z765,z5])],[(0,[z71,z0,z1,z30,z4,z5]),(0,[z0,z1,z766,z3,z4,z5]),(0,[z0,z1,z6,z87,z74,z5])],[(0,[z0,z1,z6,z295,z19,z5]),(0,[z0,z1,z767,z3,z4,z5]),(0,[z0,z1,z6,z442,z9,z5]),(0,[z768,z1,z6,z3,z4,z5]),(0,[z91,z0,z1,z6,z19,z62])],[(0,[z96,z0,z1,z6,z225,z5]),(0,[z288,z0,z769,z3,z4,z5]),(1,[z0,z770,z3,z4,z5])],[(0,[z94,z129,z6,z3,z181,z5]),(0,[z0,z1,z32,z3,z225,z5]),(0,[z759,z1,z30,z3,z4,z5]),(0,[z0,z1,z6,z771,z4,z5]),(0,[z0,z1,z6,z3,z50,z5]),(0,[z0,z1,z300,z3,z48,z5])],[(0,[z0,z6,z30,z61,z19,z5]),(0,[z0,z1,z13,z3,z19,z5]),(0,[z0,z772,z6,z3,z4,z5])],[(0,[z49,z0,z6,z3,z74,z107]),(0,[z0,z1,z3,z4,z773,z5]),(0,[z0,z1,z6,z3,z774,z5])],[(0,[z0,z1,z6,z3,z775,z5]),(0,[z0,z1,z6,z4,z5,z776])],[(0,[z25,z183,z1,z3,z4,z26]),(0,[z0,z1,z30,z3,z237,z5]),(0,[z0,z777,z1,z6,z3,z5]),(0,[z120,z0,z6,z3,z778,z5]),(0,[z95,z1,z6,z3,z9,z5]),(0,[z779,z0,z1,z6,z4,z5])]],
   [[(0,[z56,z1,z6,z3,z133,z5]),(0,[z35,z90,z1,z3,z4,z147])],[(0,[z43,z1,z6,z3,z157,z5]),(0,[z0,z38,z6,z780,z4,z5])],[(0,[z0,z1,z6,z3,z781,z5])],[(0,[z118,z1,z149,z3,z9,z5]),(0,[z0,z638,z30,z3,z4,z5]),(0,[z0,z1,z30,z3,z50,z5]),(0,[z395,z1,z6,z3,z9,z5])],[(0,[z0,z1,z741,z3,z19,z5]),(0,[z0,z1,z3,z78,z19,z5])],[(0,[z0,z1,z30,z3,z253,z5]),(0,[z0,z1,z6,z3,z782,z5])],[(0,[z0,z1,z6,z86,z287,z5]),(0,[z783,z0,z1,z6,z3,z5]),(0,[z0,z6,z86,z61,z19,z5]),(0,[z0,z1,z6,z222,z19,z97])],[(0,[z91,z0,z1,z6,z9,z62])],[(0,[z182,z352,z6,z3,z4,z5]),(0,[z0,z1,z784,z3,z4,z5])],[(0,[z489,z1,z12,z3,z4,z5]),(0,[z0,z1,z6,z3,z225,z5]),(0,[z0,z1,z785,z3,z4,z5]),(0,[z0,z1,z6,z3,z786,z5]),(0,[z787,z1,z6,z3,z4,z5])],[(0,[z0,z1,z788,z3,z4,z5]),(0,[z96,z0,z34,z6,z4,z5]),(1,[z789,z0,z1,z3,z5]),(0,[z0,z1,z6,z790,z3,z5]),(0,[z0,z1,z13,z3,z9,z5])],[(0,[z94,z129,z6,z3,z19,z5])],[(0,[z0,z1,z6,z3,z4,z748]),(0,[z124,z0,z1,z18,z19,z5])],[(0,[z96,z1,z6,z3,z181,z5]),(0,[z0,z30,z3,z4,z155,z5]),(0,[z76,z0,z1,z36,z3,z5]),(0,[z0,z1,z6,z142,z19,z5]),(0,[z0,z51,z6,z3,z4,z748]),(0,[z0,z1,z6,z93,z9,z5])],[(0,[z791,z0,z1,z6,z4,z5])],[(0,[z96,z0,z1,z6,z792,z5]),(0,[z15,z1,z6,z710,z4,z5]),(0,[z0,z1,z6,z3,z793,z5]),(0,[z0,z6,z794,z3,z4,z5])]],
   [[(0,[z25,z1,z32,z3,z4,z26]),(0,[z0,z1,z6,z3,z795,z5]),(0,[z124,z0,z1,z40,z4,z5]),(0,[z0,z1,z6,z3,z796,z5]),(0,[z0,z1,z797,z3,z4,z5])],[(0,[z0,z1,z30,z3,z225,z5]),(0,[z0,z1,z3,z19,z5,z235]),(0,[z0,z1,z6,z682,z9,z5]),(0,[z0,z1,z52,z3,z9,z5])],[(0,[z0,z1,z798,z3,z4,z5]),(0,[z0,z1,z799,z3,z4,z5]),(0,[z0,z1,z6,z86,z800,z5]),(0,[z801,z1,z6,z163,z4,z5]),(0,[z0,z184,z1,z6,z19,z5]),(0,[z0,z6,z3,z4,z140,z748]),(0,[z1,z763,z6,z3,z19,z5])],[(0,[z0,z239,z30,z3,z4,z5]),(0,[z0,z1,z3,z773,z270,z5]),(0,[z802,z1,z6,z3,z4,z5])],[(0,[z0,z1,z6,z3,z803,z5]),(0,[z0,z1,z6,z804,z4,z5]),(0,[z71,z0,z1,z6,z9,z5]),(0,[z805,z0,z1,z6,z4,z5]),(0,[z0,z1,z6,z222,z9,z97])],[(0,[z0,z1,z6,z3,z806,z5]),(0,[z0,z1,z6,z3,z807,z5]),(0,[z56,z1,z6,z3,z31,z5])],[(0,[z0,z1,z170,z30,z3,z5]),(0,[z0,z1,z148,z3,z4,z5]),(0,[z0,z1,z166,z36,z20,z5]),(0,[z0,z1,z3,z4,z14,z740])],[(0,[z0,z808,z6,z3,z4,z5]),(0,[z809,z0,z1,z3,z4,z5])],[(0,[z96,z0,z1,z6,z189,z5]),(0,[z0,z1,z30,z3,z795,z5]),(0,[z1,z6,z157,z568,z19,z5])],[(0,[z0,z1,z810,z3,z4,z5]),(0,[z0,z1,z811,z30,z3,z5]),(0,[z0,z1,z32,z3,z189,z5]),(0,[z0,z1,z327,z3,z54,z5])],[(0,[z25,z71,z1,z6,z4,z26]),(0,[z0,z1,z770,z3,z4,z5]),(0,[z30,z3,z102,z61,z4,z5])],[(0,[z0,z1,z392,z3,z233,z5]),(0,[z165,z1,z6,z4,z5,z26]),(0,[z0,z144,z32,z3,z4,z5]),(0,[z290,z1,z13,z3,z4,z5])],[(1,[z1,z6,z3,z812,z5]),(0,[z813,z0,z1,z3,z4,z5]),(0,[z0,z296,z1,z78,z19,z5])],[(0,[z0,z46,z32,z3,z4,z5]),(0,[z814,z0,z1,z6,z3,z19])],[(0,[z0,z1,z6,z3,z815,z5]),(0,[z0,z152,z32,z3,z4,z5]),(0,[z0,z1,z6,z3,z792,z5]),(0,[z25,z1,z6,z3,z4,z26]),(0,[z0,z1,z172,z3,z4,z5]),(0,[z816,z0,z1,z6,z4,z5]),(0,[z277,z1,z3,z157,z19,z5])],[(0,[z1,z6,z3,z4,z812,z5]),(0,[z1,z6,z3,z4,z5,z817])]],
   [[],[(0,[z0,z1,z818,z3,z4,z5]),(0,[z819,z0,z1,z6,z3,z5])],[(0,[z0,z820,z6,z3,z4,z5]),(0,[z0,z1,z6,z811,z3,z5]),(0,[z0,z38,z6,z86,z19,z5])],[(0,[z0,z1,z121,z148,z3,z5]),(0,[z120,z0,z6,z163,z89,z5]),(0,[z0,z821,z1,z6,z3,z5]),(0,[z822,z1,z6,z3,z4,z5])],[(0,[z0,z1,z823,z3,z4,z5]),(0,[z96,z0,z1,z6,z354,z5]),(0,[z813,z0,z3,z4,z5,z70]),(0,[z385,z0,z1,z3,z4,z147]),(0,[z0,z1,z323,z562,z3,z5]),(0,[z0,z1,z824,z3,z4,z5])],[(0,[z0,z46,z770,z3,z4,z5]),(0,[z0,z1,z32,z3,z354,z5]),(0,[z787,z1,z6,z3,z19,z5])],[(0,[z25,z1,z30,z3,z4,z26]),(0,[z76,z0,z38,z30,z3,z5]),(0,[z1,z6,z3,z102,z19,z5])],[(0,[z0,z1,z32,z281,z4,z5]),(0,[z183,z1,z12,z3,z4,z5]),(0,[z0,z1,z6,z206,z19,z5]),(0,[z0,z1,z32,z3,z409,z5]),(0,[z0,z1,z6,z3,z189,z5]),(0,[z0,z1,z6,z3,z825,z5])],[(0,[z0,z1,z30,z3,z4,z5]),(0,[z0,z1,z6,z826,z4,z5]),(0,[z0,z6,z3,z4,z5,z827]),(0,[z0,z1,z6,z3,z828,z5])],[],[(0,[z76,z0,z1,z431,z3,z5]),(0,[z21,z0,z1,z323,z3,z5]),(0,[z0,z1,z32,z3,z829,z5]),(0,[z21,z0,z1,z3,z219,z5]),(0,[z830,z1,z6,z3,z4,z5]),(0,[z91,z0,z1,z6,z92,z62])],[(0,[z0,z1,z6,z695,z19,z5]),(0,[z831,z1,z6,z3,z4,z5]),(0,[z0,z1,z6,z3,z5,z832])],[(0,[z165,z105,z1,z6,z4,z5]),(0,[z96,z1,z6,z541,z4,z5]),(0,[z1,z6,z761,z3,z4,z5]),(0,[z0,z34,z6,z3,z19,z5]),(0,[z1,z6,z3,z157,z19,z5]),(0,[z0,z1,z6,z3,z833,z5])],[],[(0,[z0,z1,z834,z3,z4,z5])],[(0,[z0,z1,z6,z3,z835,z5]),(0,[z15,z1,z6,z4,z5,z413]),(0,[z0,z1,z30,z3,z189,z5]),(0,[z0,z1,z32,z836,z4,z5]),(0,[z0,z1,z32,z3,z88,z217]),(0,[z0,z1,z3,z837,z4,z5])]],
   [[(0,[z0,z38,z6,z86,z9,z5]),(0,[z838,z1,z6,z3,z4,z5])],[(0,[z0,z1,z3,z9,z5,z235]),(0,[z0,z1,z6,z3,z839,z5])],[(0,[z0,z1,z148,z3,z19,z5]),(0,[z0,z1,z6,z19,z5,z432])],[(0,[z0,z1,z6,z3,z4,z840]),(0,[z0,z841,z6,z3,z4,z5]),(0,[z0,z1,z6,z842,z4,z5]),(0,[z0,z1,z6,z3,z354,z5])],[(0,[z96,z1,z6,z4,z568,z5]),(0,[z1,z6,z3,z102,z9,z5]),(0,[z0,z843,z6,z3,z4,z5]),(0,[z63,z1,z389,z6,z3,z5]),(0,[z0,z1,z6,z844,z4,z5])],[(0,[z0,z1,z6,z710,z4,z5]),(0,[z63,z1,z32,z3,z4,z5])],[(0,[z0,z1,z845,z3,z4,z5]),(0,[z15,z0,z1,z6,z225,z5]),(0,[z1,z6,z112,z4,z568,z5]),(0,[z0,z1,z6,z3,z846,z5]),(0,[z76,z0,z1,z3,z59,z5]),(0,[z0,z1,z3,z4,z740,z147]),(0,[z0,z1,z847,z3,z4,z5])],[(0,[z414,z0,z1,z6,z3,z5]),(0,[z0,z1,z3,z4,z5,z848]),(0,[z1,z32,z3,z157,z19,z5])],[(0,[z0,z1,z6,z37,z19,z5]),(0,[z0,z30,z3,z4,z5,z67]),(0,[z76,z0,z1,z148,z3,z5]),(0,[z0,z1,z6,z3,z829,z5]),(0,[z0,z1,z6,z40,z19,z5])],[(0,[z0,z1,z136,z3,z4,z5]),(0,[z0,z1,z30,z3,z839,z5]),(0,[z0,z1,z6,z4,z5,z849]),(0,[z0,z46,z32,z3,z19,z5]),(0,[z850,z0,z1,z3,z4,z5]),(0,[z0,z1,z3,z4,z5,z851]),(0,[z852,z0,z1,z6,z3,z5])],[(0,[z0,z1,z3,z4,z5,z235]),(0,[z853,z0,z1,z3,z4,z5]),(0,[z0,z34,z6,z3,z9,z5]),(0,[z0,z461,z1,z6,z19,z5]),(0,[z0,z1,z6,z261,z19,z5]),(0,[z0,z1,z6,z518,z19,z5])],[(0,[z1,z735,z12,z3,z4,z5]),(0,[z96,z0,z1,z30,z19,z5]),(0,[z15,z0,z1,z78,z19,z5]),(0,[z183,z0,z1,z3,z5,z319]),(0,[z854,z1,z30,z3,z4,z5]),(0,[z0,z1,z30,z3,z354,z5]),(0,[z855,z1,z6,z3,z4,z5]),(0,[z0,z1,z6,z675,z19,z5])],[(0,[z0,z1,z856,z3,z4,z5]),(0,[z0,z1,z6,z170,z351,z5]),(0,[z0,z1,z427,z3,z4,z5]),(0,[z0,z1,z32,z3,z142,z5]),(0,[z0,z1,z358,z3,z50,z5]),(0,[z0,z1,z99,z3,z188,z14])],[(0,[z0,z1,z30,z281,z4,z5]),(0,[z0,z1,z30,z3,z409,z5]),(0,[z0,z30,z3,z4,z5,z70]),(0,[z0,z1,z6,z836,z4,z5]),(0,[z277,z0,z1,z3,z5,z98]),(0,[z0,z1,z6,z3,z88,z217])],[(0,[z94,z129,z6,z524,z4,z5]),(0,[z0,z1,z6,z857,z4,z5]),(0,[z0,z1,z6,z5,z319,z376])],[(0,[z0,z1,z858,z3,z4,z5])]],
   [[(0,[z0,z1,z859,z3,z4,z5]),(0,[z11,z1,z170,z12,z3,z5]),(0,[z0,z1,z148,z3,z9,z5]),(0,[z0,z1,z6,z3,z253,z5])],[(0,[z182,z8,z32,z3,z4,z5]),(0,[z0,z1,z860,z3,z4,z5]),(0,[z160,z76,z0,z1,z3,z5]),(0,[z0,z1,z30,z4,z5,z849]),(0,[z0,z1,z6,z386,z142,z5]),(0,[z0,z1,z861,z3,z4,z5]),(0,[z0,z1,z121,z3,z48,z5]),(0,[z0,z1,z121,z3,z773,z5])],[(0,[z0,z1,z6,z862,z4,z5]),(0,[z0,z642,z1,z6,z19,z5]),(0,[z1,z6,z3,z133,z812,z5])],[(0,[z63,z1,z6,z3,z4,z5]),(0,[z25,z1,z6,z3,z319,z26]),(0,[z0,z1,z6,z3,z863,z5]),(0,[z0,z218,z6,z3,z145,z5]),(0,[z864,z0,z1,z3,z4,z5])],[(0,[z0,z1,z6,z865,z4,z5]),(0,[z0,z218,z30,z3,z82,z5]),(0,[z277,z0,z218,z1,z3,z5]),(0,[z0,z1,z6,z353,z9,z5])],[(0,[z118,z1,z3,z4,z5,z575]),(0,[z0,z606,z32,z3,z4,z5]),(0,[z414,z0,z1,z30,z3,z5]),(0,[z183,z414,z0,z1,z3,z5]),(0,[z0,z1,z30,z3,z88,z217]),(0,[z0,z250,z1,z6,z19,z5])],[(0,[z0,z1,z148,z267,z4,z5]),(0,[z0,z1,z6,z866,z4,z5]),(0,[z0,z1,z6,z3,z217,z113]),(0,[z0,z1,z52,z3,z19,z5])],[(0,[z76,z0,z1,z32,z3,z5]),(0,[z0,z46,z32,z3,z9,z5]),(0,[z240,z63,z1,z6,z3,z5])],[(0,[z25,z1,z6,z3,z9,z26]),(0,[z0,z1,z172,z3,z9,z5]),(0,[z0,z1,z6,z867,z3,z5])],[(0,[z0,z868,z6,z3,z4,z5]),(0,[z0,z1,z121,z495,z3,z5]),(0,[z71,z0,z1,z6,z19,z5]),(0,[z53,z0,z6,z780,z4,z5])],[(0,[z0,z1,z130,z3,z233,z5]),(0,[z96,z1,z6,z133,z19,z5]),(0,[z0,z770,z30,z3,z4,z5]),(0,[z0,z1,z6,z3,z142,z5]),(0,[z0,z1,z869,z3,z4,z5]),(0,[z0,z1,z870,z3,z4,z5])],[(0,[z0,z1,z871,z3,z4,z5]),(0,[z63,z1,z30,z3,z4,z5]),(0,[z872,z1,z6,z3,z4,z5]),(0,[z0,z1,z3,z19,z873,z5])],[],[(0,[z0,z874,z1,z6,z3,z5]),(0,[z56,z0,z1,z6,z19,z5])],[(0,[z875,z0,z1,z6,z3,z5]),(0,[z0,z549,z6,z86,z4,z5]),(0,[z0,z1,z6,z3,z876,z5]),(0,[z63,z1,z6,z3,z157,z5]),(0,[z0,z1,z9,z78,z19,z5]),(0,[z0,z1,z824,z3,z9,z5]),(0,[z0,z1,z6,z3,z194,z110])],[(0,[z182,z8,z6,z3,z4,z5]),(0,[z1,z6,z3,z4,z5,z877]),(0,[z277,z0,z1,z3,z88,z5])]],
   [[(0,[z96,z1,z6,z524,z4,z5]),(0,[z0,z6,z61,z145,z19,z5]),(0,[z576,z0,z6,z61,z4,z5]),(0,[z214,z0,z1,z6,z3,z639])],[(0,[z0,z1,z6,z3,z878,z5]),(0,[z0,z1,z756,z3,z19,z5])],[(0,[z1,z6,z112,z3,z181,z5]),(0,[z15,z1,z6,z4,z157,z5]),(0,[z0,z1,z879,z3,z4,z5]),(0,[z0,z1,z30,z3,z142,z5]),(0,[z685,z0,z30,z3,z4,z5])],[(0,[z0,z1,z6,z3,z880,z5]),(0,[z139,z1,z6,z3,z157,z5])],[(0,[z15,z0,z1,z6,z189,z5]),(0,[z0,z32,z323,z30,z3,z5]),(0,[z35,z95,z1,z3,z4,z147])],[(0,[z0,z1,z32,z3,z4,z5]),(0,[z0,z1,z6,z4,z881,z5]),(0,[z0,z1,z32,z3,z517,z5])],[],[(0,[z182,z8,z30,z3,z4,z5]),(0,[z94,z6,z3,z4,z5,z583]),(0,[z0,z1,z6,z3,z882,z5]),(0,[z0,z1,z6,z883,z4,z5]),(0,[z0,z1,z6,z884,z19,z5]),(0,[z277,z552,z0,z1,z3,z5]),(0,[z855,z1,z6,z3,z19,z5])],[(0,[z0,z218,z427,z3,z82,z5]),(0,[z0,z1,z746,z3,z9,z5])],[(0,[z352,z1,z6,z87,z4,z5]),(0,[z214,z0,z1,z6,z3,z98])],[(0,[z885,z0,z1,z3,z4,z5]),(0,[z0,z1,z6,z886,z4,z5])],[(0,[z0,z1,z887,z3,z4,z5]),(0,[z0,z1,z415,z3,z4,z280])],[(0,[z0,z1,z6,z3,z888,z5]),(0,[z139,z1,z32,z3,z133,z5])],[(0,[z0,z1,z6,z3,z217,z661]),(0,[z0,z1,z889,z3,z4,z5]),(0,[z755,z1,z6,z3,z9,z5])],[(0,[z96,z677,z1,z6,z4,z5])],[(0,[z0,z1,z6,z890,z4,z5]),(0,[z0,z1,z6,z3,z891,z5])]],
   [[(0,[z15,z0,z1,z6,z354,z5]),(0,[z391,z0,z1,z3,z4,z5])],[(0,[z0,z1,z32,z3,z181,z5]),(0,[z0,z30,z3,z382,z4,z5]),(0,[z0,z1,z6,z3,z88,z501])],[(1,[z0,z30,z61,z19,z5]),(0,[z0,z6,z3,z4,z748,z107])],[(0,[z0,z1,z6,z3,z4,z5]),(0,[z0,z892,z6,z3,z4,z5]),(0,[z0,z1,z893,z3,z4,z5]),(0,[z0,z1,z6,z3,z517,z5]),(0,[z0,z1,z6,z3,z5,z894]),(0,[z0,z1,z136,z3,z9,z5]),(0,[z0,z1,z895,z3,z4,z5]),(0,[z0,z1,z3,z4,z5,z896])],[(0,[z0,z1,z6,z3,z897,z5])],[(0,[z0,z32,z444,z3,z4,z5])],[(0,[z0,z1,z427,z3,z9,z5]),(0,[z0,z1,z3,z19,z5,z464])],[(0,[z0,z1,z898,z3,z4,z5]),(0,[z63,z1,z30,z3,z19,z5]),(0,[z214,z0,z1,z30,z3,z98]),(0,[z124,z76,z0,z1,z3,z5]),(0,[z0,z1,z6,z899,z3,z5]),(0,[z0,z1,z900,z3,z4,z5])],[(0,[z0,z1,z3,z901,z189,z5]),(0,[z1,z6,z3,z4,z902,z5])],[],[(0,[z0,z1,z32,z3,z37,z5]),(0,[z139,z1,z6,z3,z133,z5]),(0,[z0,z1,z6,z3,z903,z5])],[(0,[z0,z1,z30,z3,z517,z5]),(0,[z904,z1,z6,z3,z4,z5])],[(0,[z0,z1,z905,z3,z4,z5]),(0,[z43,z1,z6,z3,z287,z5])],[(0,[z0,z310,z30,z3,z4,z5]),(0,[z0,z1,z381,z3,z4,z5]),(0,[z0,z1,z381,z3,z517,z5]),(0,[z0,z1,z6,z241,z74,z5]),(0,[z0,z1,z906,z3,z4,z5])],[(0,[z1,z6,z735,z3,z4,z5]),(0,[z1,z6,z3,z4,z493,z26]),(0,[z0,z907,z6,z3,z4,z5]),(0,[z0,z1,z6,z908,z4,z5]),(0,[z0,z1,z6,z3,z5,z909])],[(0,[z0,z1,z6,z3,z181,z5]),(0,[z0,z1,z6,z386,z37,z5]),(0,[z240,z0,z1,z6,z3,z98])]],
   [[(0,[z96,z0,z1,z6,z19,z5]),(0,[z0,z1,z3,z4,z5,z910]),(0,[z0,z1,z166,z289,z4,z5]),(0,[z0,z1,z6,z3,z242,z473]),(0,[z0,z1,z6,z3,z832,z98])],[(0,[z911,z0,z1,z3,z4,z5]),(0,[z0,z1,z32,z3,z19,z5]),(0,[z0,z218,z32,z3,z82,z5]),(0,[z1,z6,z3,z4,z5,z912]),(0,[z0,z1,z6,z3,z88,z110])],[(0,[z0,z1,z913,z3,z4,z5]),(0,[z139,z1,z30,z3,z133,z5]),(0,[z0,z1,z32,z9,z19,z5])],[(0,[z0,z1,z6,z3,z5,z914]),(0,[z0,z915,z6,z3,z4,z5]),(0,[z277,z0,z1,z3,z648,z5])],[(0,[z0,z1,z6,z524,z731,z5]),(0,[z0,z1,z3,z4,z873,z5]),(0,[z0,z1,z30,z3,z491,z5]),(0,[z277,z0,z1,z86,z19,z5]),(0,[z214,z63,z1,z6,z3,z5])],[(0,[z0,z1,z6,z916,z4,z5]),(0,[z0,z1,z6,z3,z5,z917]),(0,[z0,z1,z562,z3,z4,z5])],[(0,[z854,z1,z6,z3,z4,z5]),(0,[z0,z1,z32,z386,z9,z5]),(0,[z0,z1,z6,z19,z5,z435])],[(0,[z0,z1,z30,z3,z181,z5]),(0,[z91,z0,z1,z6,z4,z560]),(0,[z0,z1,z6,z4,z5,z918])],[(0,[z0,z1,z6,z281,z4,z5]),(0,[z0,z1,z6,z3,z919,z5]),(0,[z0,z1,z6,z3,z37,z5]),(0,[z0,z1,z6,z3,z409,z5])],[(0,[z182,z8,z6,z3,z9,z5]),(0,[z0,z1,z121,z3,z421,z5]),(0,[z1,z6,z920,z163,z4,z5]),(0,[z290,z1,z6,z3,z50,z5]),(0,[z0,z1,z889,z3,z19,z5])],[(0,[z0,z6,z3,z4,z5,z921]),(0,[z53,z0,z327,z61,z4,z5])],[(0,[z0,z30,z3,z440,z4,z5]),(0,[z0,z1,z922,z3,z4,z5])],[],[(0,[z1,z149,z735,z3,z4,z5]),(0,[z0,z1,z6,z923,z4,z5]),(0,[z25,z1,z6,z3,z19,z26]),(0,[z0,z1,z6,z3,z5,z924]),(0,[z1,z6,z4,z5,z376,z413]),(0,[z0,z1,z172,z3,z19,z5]),(0,[z0,z1,z3,z19,z5,z896]),(0,[z0,z1,z925,z3,z4,z5])],[(0,[z1,z6,z3,z4,z5,z926]),(0,[z0,z1,z6,z3,z927,z5])],[(0,[z0,z1,z6,z3,z19,z5]),(0,[z0,z1,z6,z3,z928,z5]),(0,[z15,z1,z6,z112,z225,z5]),(0,[z0,z1,z32,z3,z9,z5]),(0,[z0,z218,z6,z3,z82,z5])]],
   [[(0,[z0,z1,z30,z3,z37,z5]),(0,[z0,z1,z6,z9,z19,z5])],[(0,[z0,z1,z311,z6,z19,z5]),(0,[z0,z1,z929,z3,z4,z5]),(0,[z63,z1,z6,z61,z4,z5]),(0,[z124,z0,z1,z18,z179,z5])],[(0,[z183,z95,z1,z3,z4,z5]),(0,[z1,z6,z3,z19,z902,z5])],[(0,[z0,z1,z6,z930,z4,z5]),(0,[z135,z1,z30,z3,z4,z5]),(0,[z0,z1,z13,z87,z4,z5])],[(0,[z0,z1,z6,z281,z181,z5]),(0,[z0,z1,z6,z3,z931,z5]),(0,[z0,z1,z6,z386,z9,z5])],[(0,[z0,z46,z6,z61,z19,z5]),(0,[z0,z1,z32,z267,z4,z5]),(0,[z0,z1,z6,z222,z4,z932])],[(0,[z1,z6,z102,z524,z4,z5]),(0,[z0,z1,z6,z3,z933,z5]),(0,[z0,z335,z6,z3,z89,z5]),(0,[z0,z1,z36,z4,z5,z441]),(0,[z0,z1,z3,z4,z5,z740]),(0,[z0,z1,z3,z9,z5,z464])],[(0,[z0,z1,z6,z934,z4,z5]),(0,[z0,z1,z30,z3,z19,z5]),(0,[z109,z0,z1,z30,z3,z5]),(0,[z63,z1,z6,z3,z473,z5])],[(0,[z0,z1,z166,z342,z4,z5]),(0,[z0,z1,z935,z3,z4,z5]),(0,[z0,z1,z32,z4,z568,z5]),(0,[z0,z1,z30,z9,z19,z5]),(0,[z49,z0,z13,z3,z4,z107])],[(0,[z15,z0,z34,z6,z4,z5]),(0,[z936,z0,z1,z6,z3,z5]),(0,[z0,z1,z6,z3,z242,z217])],[(0,[z288,z94,z6,z3,z4,z5]),(0,[z293,z0,z30,z3,z4,z5]),(0,[z0,z1,z6,z3,z937,z5]),(0,[z0,z1,z938,z3,z4,z5]),(0,[z0,z1,z6,z3,z5,z939])],[(0,[z0,z1,z6,z3,z940,z5]),(0,[z25,z1,z6,z3,z4,z926])],[(0,[z214,z0,z1,z6,z3,z644]),(0,[z0,z1,z30,z386,z9,z5]),(0,[z941,z1,z32,z3,z4,z5]),(0,[z0,z1,z6,z3,z942,z5])],[(0,[z0,z1,z6,z3,z9,z5]),(0,[z0,z1,z6,z9,z568,z5]),(0,[z0,z1,z943,z3,z4,z5]),(0,[z0,z296,z1,z6,z19,z5]),(0,[z0,z1,z834,z3,z19,z5])],[(0,[z0,z1,z6,z3,z5,z944]),(0,[z0,z1,z945,z3,z4,z5]),(0,[z1,z6,z3,z946,z4,z5]),(0,[z0,z1,z6,z3,z5,z947])],[(0,[z0,z1,z948,z3,z4,z5]),(0,[z285,z0,z1,z6,z3,z98]),(0,[z0,z1,z3,z4,z5,z464])]],
   [[(0,[z290,z1,z32,z3,z4,z5]),(0,[z0,z1,z6,z337,z19,z5])],[(0,[z0,z1,z6,z949,z4,z5]),(0,[z1,z6,z102,z61,z19,z5]),(0,[z0,z218,z562,z3,z82,z5]),(0,[z0,z1,z300,z3,z151,z5]),(0,[z91,z0,z1,z4,z464,z62])],[(0,[z0,z1,z6,z329,z19,z5]),(0,[z950,z1,z32,z3,z4,z5])],[(0,[z0,z1,z6,z951,z4,z5]),(0,[z0,z1,z6,z267,z4,z5])],[(0,[z0,z1,z6,z3,z952,z5]),(0,[z0,z1,z6,z281,z19,z5]),(0,[z63,z1,z32,z3,z19,z5])],[(0,[z1,z6,z112,z524,z4,z5]),(0,[z0,z1,z174,z3,z4,z5]),(0,[z0,z1,z30,z3,z9,z5]),(0,[z0,z1,z64,z3,z421,z5])],[(0,[z0,z1,z6,z4,z568,z5]),(0,[z0,z1,z323,z3,z48,z5]),(0,[z1,z32,z3,z4,z5,z413]),(0,[z0,z1,z3,z5,z464,z953])],[(0,[z141,z0,z1,z6,z3,z5]),(0,[z0,z1,z769,z3,z4,z5]),(0,[z91,z0,z1,z32,z4,z62]),(0,[z0,z1,z381,z3,z9,z5]),(0,[z0,z1,z954,z3,z4,z5]),(0,[z830,z1,z6,z3,z9,z5])],[(0,[z94,z129,z6,z3,z233,z5]),(0,[z955,z0,z1,z3,z189,z5]),(0,[z0,z1,z136,z3,z19,z5]),(0,[z21,z0,z34,z3,z4,z5]),(0,[z850,z0,z1,z3,z19,z5])],[(0,[z0,z1,z6,z4,z956,z5])],[(0,[z417,z0,z323,z30,z3,z5]),(0,[z0,z2,z30,z3,z4,z5]),(0,[z941,z1,z6,z3,z4,z5]),(0,[z0,z38,z2,z86,z4,z5]),(0,[z214,z0,z1,z6,z3,z668]),(0,[z63,z1,z6,z3,z217,z5])],[(0,[z0,z957,z6,z3,z4,z5]),(0,[z0,z1,z30,z267,z4,z5]),(0,[z385,z0,z1,z3,z4,z601]),(0,[z0,z296,z1,z30,z19,z5]),(0,[z0,z1,z427,z3,z19,z5]),(0,[z958,z95,z1,z6,z3,z5]),(0,[z277,z0,z1,z3,z242,z5])],[(0,[z96,z15,z1,z6,z19,z5]),(0,[z0,z1,z30,z3,z952,z5]),(0,[z0,z1,z6,z959,z4,z5]),(0,[z960,z0,z1,z3,z4,z5]),(0,[z0,z1,z961,z3,z4,z5])],[(0,[z962,z0,z1,z3,z4,z5]),(0,[z0,z1,z6,z4,z97,z266]),(0,[z0,z1,z32,z356,z4,z5]),(0,[z63,z1,z6,z61,z19,z5]),(0,[z963,z1,z6,z3,z4,z5])],[(0,[z290,z1,z6,z3,z4,z5]),(0,[z0,z1,z6,z3,z964,z5]),(0,[z0,z1,z30,z3,z287,z5]),(0,[z0,z1,z30,z4,z568,z5]),(0,[z0,z1,z6,z3,z965,z5]),(0,[z0,z38,z30,z3,z4,z5]),(0,[z0,z1,z602,z3,z4,z569]),(0,[z0,z1,z6,z3,z966,z5]),(0,[z967,z1,z6,z3,z4,z5]),(0,[z91,z391,z0,z1,z4,z62]),(0,[z742,z0,z1,z6,z3,z5]),(0,[z0,z1,z6,z968,z4,z5])],[(0,[z15,z1,z6,z332,z4,z5]),(0,[z21,z0,z1,z3,z270,z5])]],
   [[(0,[z0,z32,z598,z3,z4,z5]),(0,[z950,z1,z6,z3,z4,z5]),(0,[z0,z38,z381,z3,z4,z5]),(0,[z49,z352,z6,z3,z4,z107]),(0,[z277,z1,z3,z4,z157,z5]),(0,[z0,z1,z6,z386,z884,z5])],[(0,[z0,z1,z32,z3,z491,z5]),(0,[z0,z200,z1,z6,z19,z5]),(0,[z49,z290,z6,z3,z4,z107]),(0,[z0,z1,z6,z4,z5,z969]),(0,[z0,z34,z6,z3,z179,z5]),(0,[z0,z1,z6,z4,z932,z62])],[(0,[z0,z1,z6,z281,z9,z5]),(0,[z0,z1,z32,z3,z92,z5]),(0,[z63,z1,z6,z3,z19,z5])],[(0,[z0,z1,z351,z30,z4,z5]),(0,[z49,z0,z6,z3,z50,z107]),(0,[z0,z1,z6,z3,z970,z5]),(0,[z63,z1,z6,z9,z19,z5])],[(0,[z1,z892,z6,z3,z4,z5]),(0,[z0,z1,z358,z3,z4,z5]),(0,[z0,z1,z3,z48,z179,z5]),(0,[z0,z1,z6,z3,z676,z98])],[(0,[z141,z0,z1,z30,z3,z5]),(0,[z183,z0,z1,z4,z5,z376]),(0,[z0,z1,z3,z5,z319,z235]),(0,[z1,z6,z3,z9,z157,z5]),(0,[z1,z6,z3,z19,z5,z413])],[(0,[z1,z6,z4,z157,z568,z5]),(0,[z290,z1,z30,z3,z4,z5]),(0,[z0,z1,z971,z3,z4,z5])],[(0,[z0,z30,z3,z550,z4,z5])],[(0,[z0,z1,z972,z6,z3,z5]),(0,[z63,z1,z6,z3,z133,z5]),(0,[z25,z1,z3,z4,z235,z26]),(0,[z0,z1,z32,z3,z20,z5]),(0,[z352,z1,z6,z3,z74,z5]),(0,[z973,z95,z1,z6,z3,z5])],[(0,[z0,z1,z6,z3,z884,z5]),(0,[z63,z1,z6,z3,z450,z5])],[(0,[z0,z1,z6,z542,z19,z5]),(0,[z0,z1,z6,z61,z491,z5]),(0,[z0,z1,z6,z9,z884,z5])],[(0,[z0,z1,z6,z356,z4,z5]),(0,[z0,z655,z32,z3,z4,z5])],[(0,[z0,z1,z974,z3,z4,z5]),(0,[z15,z0,z1,z6,z19,z5]),(0,[z0,z1,z136,z267,z4,z5]),(1,[z0,z1,z3,z4,z740]),(0,[z975,z0,z1,z3,z4,z5])],[(0,[z0,z1,z32,z3,z54,z5]),(0,[z0,z1,z976,z52,z3,z5])],[(0,[z182,z8,z6,z3,z19,z5]),(0,[z1,z6,z3,z710,z4,z5]),(0,[z1,z6,z3,z4,z157,z5])],[(0,[z0,z1,z6,z4,z977,z5]),(0,[z1,z6,z3,z133,z225,z5]),(0,[z0,z1,z6,z397,z19,z5]),(0,[z0,z30,z3,z4,z5,z574]),(0,[z0,z1,z32,z61,z19,z5]),(0,[z1,z3,z4,z78,z157,z5]),(0,[z0,z1,z6,z3,z491,z5])]],
   [[(0,[z978,z0,z1,z6,z3,z5]),(0,[z0,z1,z6,z399,z19,z5]),(0,[z0,z1,z6,z979,z4,z5]),(0,[z135,z1,z32,z3,z4,z5]),(0,[z0,z1,z3,z4,z5,z980]),(0,[z0,z1,z6,z3,z92,z5]),(0,[z63,z296,z1,z6,z19,z5]),(0,[z63,z1,z6,z3,z9,z5])],[(0,[z0,z1,z981,z3,z4,z5]),(0,[z0,z1,z6,z3,z4,z932]),(0,[z1,z6,z3,z4,z982,z5])],[(0,[z139,z1,z6,z356,z133,z5]),(0,[z0,z1,z6,z983,z4,z5]),(0,[z0,z1,z148,z163,z4,z5]),(0,[z984,z0,z1,z52,z3,z5]),(0,[z0,z1,z6,z626,z19,z5])],[(0,[z985,z0,z6,z3,z4,z5]),(0,[z0,z1,z30,z356,z4,z5]),(0,[z0,z1,z6,z4,z884,z5])],[(0,[z0,z1,z6,z3,z986,z5]),(0,[z160,z0,z6,z61,z4,z5]),(0,[z0,z1,z938,z3,z9,z5])],[(0,[z11,z1,z12,z3,z4,z5]),(1,[z1,z6,z710,z4,z5]),(0,[z43,z0,z1,z6,z568,z5]),(0,[z135,z1,z6,z386,z4,z5]),(0,[z987,z0,z1,z6,z3,z5])],[(0,[z0,z1,z6,z988,z4,z5]),(0,[z989,z1,z6,z3,z4,z5]),(0,[z0,z1,z6,z3,z20,z5])],[(0,[z0,z1,z6,z3,z990,z5]),(0,[z0,z6,z3,z778,z89,z5])],[(0,[z0,z1,z30,z3,z92,z5]),(0,[z0,z6,z3,z4,z5,z748])],[(0,[z63,z1,z6,z3,z287,z5]),(0,[z1,z32,z3,z4,z157,z5]),(0,[z0,z1,z6,z3,z991,z5]),(0,[z1,z6,z9,z157,z19,z5])],[(0,[z0,z1,z30,z524,z4,z5]),(0,[z15,z0,z1,z30,z19,z5]),(0,[z0,z38,z30,z3,z19,z5]),(0,[z49,z0,z32,z3,z4,z107]),(0,[z290,z1,z6,z3,z19,z5]),(0,[z0,z1,z887,z3,z19,z5])],[(0,[z94,z129,z392,z3,z4,z5]),(0,[z0,z6,z3,z4,z992,z5]),(0,[z0,z1,z6,z3,z54,z5]),(0,[z63,z1,z6,z3,z82,z5])],[(0,[z160,z0,z30,z61,z4,z5]),(0,[z109,z0,z1,z6,z3,z5])],[(0,[z0,z1,z6,z61,z19,z5]),(0,[z0,z1,z6,z267,z142,z5]),(0,[z0,z1,z121,z6,z163,z5]),(0,[z0,z1,z6,z267,z9,z5]),(0,[z993,z0,z1,z6,z3,z5])],[(0,[z135,z1,z6,z3,z4,z5]),(0,[z21,z0,z1,z423,z3,z5]),(0,[z978,z0,z1,z30,z3,z5]),(0,[z0,z1,z30,z3,z20,z5])],[(0,[z0,z1,z994,z3,z4,z5]),(0,[z0,z1,z995,z3,z4,z5]),(0,[z0,z46,z2,z3,z4,z5]),(0,[z0,z1,z3,z4,z5,z996]),(0,[z548,z0,z6,z61,z4,z5]),(0,[z391,z0,z1,z3,z19,z5])]],
   [[(0,[z0,z1,z6,z356,z37,z5]),(0,[z0,z1,z3,z4,z901,z5]),(0,[z0,z1,z358,z3,z19,z5])],[(0,[z154,z0,z30,z3,z4,z5]),(0,[z165,z0,z1,z30,z4,z5]),(0,[z63,z277,z1,z6,z3,z5]),(0,[z1,z6,z3,z19,z997,z5])],[(0,[z182,z42,z6,z3,z4,z5]),(0,[z96,z414,z1,z6,z3,z5]),(0,[z63,z1,z6,z3,z145,z5])],[(0,[z414,z1,z6,z112,z3,z5]),(0,[z0,z667,z30,z3,z4,z5]),(0,[z0,z1,z6,z3,z998,z5]),(0,[z0,z1,z30,z3,z54,z5])],[(0,[z139,z0,z1,z6,z568,z5]),(0,[z999,z0,z1,z6,z3,z5]),(0,[z1000,z1,z6,z3,z4,z5])],[(0,[z730,z0,z1,z6,z3,z5]),(0,[z0,z1,z30,z61,z19,z5]),(0,[z0,z1,z381,z3,z54,z5]),(0,[z1001,z0,z6,z3,z4,z5]),(0,[z1,z6,z3,z9,z5,z413])],[(0,[z35,z0,z1,z3,z4,z617]),(0,[z0,z1,z1002,z3,z4,z5]),(0,[z548,z277,z0,z1,z3,z5])],[(0,[z0,z533,z6,z3,z82,z5]),(0,[z0,z260,z6,z3,z237,z5]),(0,[z0,z1,z6,z3,z5,z1003]),(0,[z313,z0,z1,z6,z19,z5]),(0,[z0,z1,z6,z3,z5,z1004])],[(0,[z0,z30,z61,z4,z19,z5]),(0,[z0,z38,z30,z3,z9,z5]),(0,[z1005,z0,z1,z30,z3,z4]),(0,[z290,z1,z6,z3,z9,z5]),(0,[z0,z1,z6,z3,z1006,z5])],[(0,[z0,z6,z4,z5,z376,z70])],[(0,[z904,z1,z6,z3,z19,z5])],[(0,[z0,z1,z32,z3,z287,z5]),(0,[z15,z1,z32,z112,z4,z5]),(0,[z437,z0,z1,z3,z4,z617]),(0,[z1007,z1,z6,z3,z4,z5]),(0,[z0,z1,z6,z4,z1008,z5])],[(0,[z1009,z0,z1,z3,z4,z5]),(0,[z1010,z0,z1,z6,z4,z5]),(0,[z0,z513,z30,z3,z4,z5]),(0,[z288,z0,z6,z3,z5,z319]),(0,[z199,z1,z407,z3,z4,z5]),(0,[z0,z1,z381,z3,z19,z5]),(0,[z0,z218,z6,z3,z5,z328]),(0,[z214,z0,z1,z6,z3,z832])],[(0,[z11,z1,z351,z12,z4,z5]),(0,[z0,z1,z6,z3,z1011,z5]),(0,[z0,z6,z3,z82,z778,z5]),(0,[z0,z1,z6,z447,z9,z5]),(0,[z0,z339,z1,z6,z19,z5]),(0,[z391,z0,z1,z3,z9,z5]),(0,[z0,z1,z1012,z3,z4,z5])],[(0,[z1,z6,z3,z4,z5,z413]),(0,[z0,z6,z780,z61,z4,z5]),(0,[z627,z0,z1,z6,z4,z62]),(0,[z352,z1,z6,z241,z4,z5]),(0,[z0,z1,z358,z3,z9,z5])],[(0,[z0,z1,z3,z4,z5,z1013]),(0,[z326,z0,z1,z6,z19,z5])]],
   [[(0,[z105,z1,z30,z3,z4,z106]),(0,[z49,z0,z30,z3,z4,z107]),(0,[z0,z1014,z6,z3,z4,z5]),(1,[z0,z1,z3,z773,z5]),(0,[z0,z6,z3,z4,z5,z1015])],[(0,[z0,z1,z6,z3,z1016,z5]),(0,[z0,z1,z6,z3,z1017,z5])],[(0,[z43,z1,z30,z3,z44,z5]),(0,[z0,z1,z6,z4,z1018,z5]),(0,[z0,z1,z13,z3,z74,z5]),(0,[z0,z1,z6,z241,z1019,z5]),(0,[z0,z34,z3,z4,z14,z5])],[],[(0,[z118,z1,z283,z3,z4,z5]),(0,[z0,z1,z6,z61,z287,z5]),(0,[z0,z6,z86,z780,z4,z5]),(0,[z955,z0,z1,z3,z4,z5]),(0,[z0,z1,z562,z3,z19,z5]),(0,[z0,z1,z900,z3,z9,z5])],[(0,[z96,z277,z0,z1,z4,z5]),(0,[z0,z1,z6,z356,z9,z5]),(0,[z1020,z1,z6,z3,z4,z5]),(0,[z0,z1,z1021,z3,z4,z5])],[(0,[z0,z1,z1022,z3,z4,z5]),(0,[z0,z1,z6,z3,z1023,z5]),(0,[z0,z1,z166,z837,z4,z5])],[(0,[z0,z1,z6,z3,z1024,z5]),(0,[z0,z1,z1025,z3,z4,z5]),(0,[z0,z1,z30,z1026,z4,z5])],[(0,[z0,z1027,z6,z3,z4,z5]),(0,[z0,z1,z6,z1028,z4,z5]),(0,[z789,z0,z1,z6,z3,z5]),(0,[z1029,z1,z6,z3,z4,z5]),(0,[z0,z1,z1030,z3,z4,z5])],[(0,[z0,z1,z6,z3,z287,z5]),(0,[z15,z1,z6,z112,z4,z5]),(0,[z288,z25,z6,z3,z4,z26]),(0,[z0,z51,z52,z3,z4,z140]),(0,[z1,z6,z3,z5,z909,z413])],[(0,[z135,z1,z6,z3,z19,z5])],[(0,[z288,z414,z0,z6,z3,z5])],[(0,[z326,z0,z1,z6,z568,z5]),(0,[z0,z38,z30,z61,z4,z5])],[(0,[z0,z571,z30,z3,z4,z5]),(0,[z1020,z1,z30,z3,z4,z5]),(0,[z0,z1031,z6,z3,z4,z5])],[(0,[z182,z96,z1,z6,z19,z5]),(0,[z0,z218,z6,z3,z778,z5]),(0,[z0,z1,z1032,z3,z4,z5])],[(0,[z0,z1,z6,z236,z19,z5]),(0,[z0,z1,z32,z1033,z3,z5]),(0,[z290,z1,z358,z3,z4,z5]),(1,[z0,z1,z6,z3,z832])]],
   [[(0,[z129,z6,z3,z84,z4,z5]),(0,[z0,z6,z3,z4,z5,z1034]),(0,[z0,z1,z1035,z3,z4,z5]),(0,[z0,z1,z6,z3,z5,z1036])],[(0,[z0,z1,z1037,z3,z4,z5]),(0,[z15,z1,z30,z112,z4,z5]),(0,[z139,z1,z6,z133,z568,z5]),(0,[z0,z1,z6,z87,z50,z5]),(0,[z1001,z0,z6,z3,z19,z5])],[(0,[z0,z1,z6,z3,z1038,z5]),(0,[z0,z30,z3,z4,z5,z691]),(0,[z0,z260,z32,z3,z4,z5]),(0,[z0,z1,z562,z3,z9,z5])],[(1,[z892,z6,z3,z4,z5]),(0,[z0,z1,z3,z4,z5,z1039]),(0,[z0,z1,z6,z3,z1040,z5]),(0,[z0,z1,z6,z3,z5,z1041])],[(0,[z0,z1,z6,z1042,z4,z5]),(0,[z135,z1,z6,z4,z19,z5])],[(0,[z96,z0,z1,z6,z179,z5]),(0,[z0,z1,z6,z3,z800,z5]),(0,[z63,z1,z6,z3,z89,z5]),(0,[z0,z1,z3,z48,z773,z5]),(0,[z0,z1,z6,z3,z88,z832])],[(0,[z789,z0,z1,z30,z3,z5]),(0,[z0,z549,z30,z3,z4,z5]),(0,[z0,z1,z32,z3,z179,z5]),(0,[z0,z1,z3,z19,z5,z1043])],[(0,[z0,z1,z32,z524,z4,z5]),(0,[z71,z0,z1,z32,z4,z5]),(0,[z548,z0,z6,z3,z450,z5])],[(0,[z94,z892,z6,z3,z4,z5]),(0,[z0,z1,z6,z3,z1044,z5]),(0,[z135,z1,z6,z3,z9,z5]),(0,[z0,z1,z3,z4,z1045,z5]),(0,[z277,z0,z1,z3,z4,z5]),(0,[z277,z0,z1,z3,z270,z5]),(0,[z1046,z0,z1,z6,z4,z5])],[(0,[z0,z276,z32,z3,z4,z5])],[(0,[z94,z129,z130,z3,z4,z5]),(0,[z1047,z0,z1,z3,z4,z5]),(0,[z1,z30,z3,z102,z4,z5]),(0,[z1,z6,z3,z4,z997,z5]),(0,[z0,z6,z3,z19,z5,z1015])],[(0,[z0,z1,z30,z3,z1040,z5]),(0,[z1048,z0,z1,z32,z4,z5]),(0,[z0,z1,z6,z3,z1049,z5]),(0,[z0,z1,z389,z3,z78,z5])],[(0,[z96,z1,z6,z102,z4,z5]),(0,[z0,z3,z4,z5,z235,z70]),(0,[z0,z1,z6,z3,z1050,z5]),(0,[z0,z1,z943,z3,z19,z5])],[(0,[z0,z1,z6,z1051,z4,z5]),(0,[z0,z1,z6,z1033,z3,z5]),(0,[z0,z1,z6,z511,z9,z5])],[(0,[z0,z1,z6,z3,z1052,z5]),(0,[z15,z1,z6,z112,z409,z5]),(0,[z0,z30,z3,z4,z23,z5])],[(0,[z0,z1,z6,z3,z1053,z5])]],
   [[(0,[z71,z0,z1,z6,z5,z319]),(0,[z0,z260,z6,z3,z4,z5]),(0,[z0,z381,z3,z61,z4,z5]),(0,[z35,z0,z34,z3,z4,z5])],[(0,[z0,z1,z32,z163,z4,z5]),(0,[z0,z533,z6,z3,z526,z5])],[(0,[z21,z0,z1,z3,z366,z5]),(0,[z0,z1,z6,z267,z19,z5])],[(0,[z1054,z0,z1,z6,z3,z5]),(0,[z288,z0,z6,z4,z5,z376])],[(0,[z0,z1055,z30,z3,z4,z5]),(0,[z0,z1,z1056,z3,z4,z5]),(0,[z0,z1,z174,z3,z19,z5]),(0,[z0,z1,z6,z3,z179,z5])],[(0,[z0,z1,z6,z524,z4,z5]),(0,[z11,z165,z1,z12,z4,z5]),(0,[z15,z1,z6,z112,z19,z5]),(0,[z0,z1,z3,z4,z5,z1057])],[(0,[z0,z1,z735,z3,z4,z5]),(0,[z165,z0,z1,z6,z4,z5]),(0,[z0,z38,z6,z236,z4,z5])],[(0,[z0,z1,z2,z3,z4,z5]),(0,[z120,z0,z148,z3,z89,z5])],[(0,[z0,z260,z30,z3,z4,z5]),(0,[z0,z1,z32,z87,z4,z5]),(0,[z0,z1,z6,z9,z665,z5]),(0,[z0,z1,z13,z241,z4,z5])],[(0,[z0,z1058,z6,z3,z4,z5]),(0,[z0,z1,z6,z61,z54,z5])],[(0,[z11,z141,z1,z12,z3,z5]),(0,[z0,z30,z3,z84,z4,z5]),(0,[z0,z401,z30,z3,z4,z5]),(0,[z0,z296,z1,z6,z884,z5])],[(0,[z1059,z1,z6,z3,z4,z5]),(0,[z0,z1,z6,z1060,z4,z5]),(0,[z0,z1,z6,z87,z807,z5]),(0,[z960,z0,z1,z3,z19,z5])],[(0,[z96,z1,z30,z16,z4,z5]),(0,[z0,z1,z1061,z3,z4,z5]),(0,[z0,z1,z30,z3,z179,z5]),(0,[z21,z0,z1,z3,z78,z5]),(0,[z962,z0,z1,z3,z19,z5]),(0,[z0,z1,z6,z3,z1062,z5]),(0,[z963,z1,z6,z3,z19,z5])],[(0,[z105,z1,z32,z3,z4,z106]),(0,[z0,z1,z602,z3,z4,z14]),(0,[z1005,z0,z1,z6,z3,z4]),(0,[z0,z1,z6,z3,z5,z1063])],[(0,[z0,z1,z32,z3,z233,z5]),(0,[z71,z414,z0,z1,z6,z5]),(0,[z0,z1,z6,z514,z19,z5])],[(0,[z96,z703,z1,z6,z4,z5]),(0,[z43,z1,z32,z3,z44,z5]),(0,[z0,z1,z6,z163,z4,z5]),(0,[z0,z1,z3,z9,z1064,z5]),(0,[z0,z1,z1021,z3,z9,z5])]],
   [[],[(0,[z0,z1,z1055,z3,z4,z5]),(0,[z0,z1,z790,z30,z3,z5]),(0,[z0,z297,z6,z86,z4,z5]),(0,[z0,z608,z6,z3,z145,z5]),(0,[z240,z0,z1,z6,z3,z410])],[(0,[z0,z1,z6,z3,z4,z1065]),(0,[z0,z1,z174,z3,z9,z5])],[(0,[z0,z1,z6,z3,z1066,z5]),(0,[z15,z1,z6,z112,z9,z5]),(0,[z71,z0,z1,z6,z1067,z5]),(0,[z0,z1068,z6,z3,z4,z5])],[(0,[z0,z1,z1069,z3,z4,z5]),(0,[z0,z323,z30,z3,z61,z5]),(0,[z0,z51,z32,z3,z4,z140]),(0,[z0,z1,z6,z976,z3,z5]),(0,[z277,z0,z1,z3,z19,z5]),(0,[z0,z1,z6,z669,z9,z5])],[(0,[z0,z1,z30,z3,z5,z1063]),(0,[z277,z0,z1,z9,z19,z5])],[(0,[z0,z1,z6,z87,z4,z5])],[(0,[z96,z1,z6,z453,z4,z5]),(0,[z0,z1,z6,z1070,z4,z5]),(0,[z0,z1,z30,z163,z4,z5])],[(0,[z0,z1,z6,z241,z754,z5]),(0,[z0,z1,z3,z4,z1064,z5])],[(0,[z0,z1,z6,z3,z1071,z5]),(0,[z0,z1,z6,z246,z19,z5]),(0,[z779,z95,z1,z6,z4,z5])],[(0,[z0,z1,z6,z356,z19,z5]),(0,[z1072,z0,z1,z6,z3,z5]),(0,[z0,z1,z1073,z3,z4,z5])],[(0,[z105,z1,z6,z3,z4,z106]),(0,[z49,z0,z6,z3,z4,z107]),(0,[z124,z0,z260,z18,z4,z5]),(0,[z1,z6,z3,z4,z5,z1074]),(0,[z0,z1,z166,z36,z219,z5])],[(0,[z0,z1,z6,z3,z233,z5]),(0,[z0,z260,z6,z3,z19,z5]),(1,[z0,z1,z837,z4,z5])],[(0,[z0,z32,z209,z3,z4,z5]),(0,[z43,z1,z6,z3,z44,z5])],[(0,[z0,z1,z30,z87,z4,z5]),(0,[z53,z0,z32,z61,z4,z5])],[(0,[z0,z1,z6,z3,z1075,z5]),(0,[z76,z0,z1,z323,z3,z5]),(0,[z0,z1,z239,z6,z19,z5]),(0,[z0,z1,z3,z4,z5,z1043])]],
   [[(0,[z11,z95,z1,z3,z4,z5]),(0,[z0,z1,z32,z351,z4,z5])],[(0,[z0,z1,z6,z1076,z3,z4]),(0,[z0,z1,z6,z524,z19,z5]),(0,[z0,z6,z3,z9,z5,z70]),(0,[z0,z1,z32,z3,z5,z1077]),(0,[z1078,z1,z6,z3,z4,z5]),(0,[z0,z1,z6,z3,z4,z740]),(0,[z0,z1,z6,z3,z1079,z5])],[(0,[z0,z1,z6,z1026,z4,z5]),(0,[z0,z1,z323,z30,z3,z5]),(0,[z0,z51,z6,z3,z4,z140]),(0,[z277,z0,z1,z3,z9,z5]),(0,[z277,z0,z1,z3,z5,z410])],[(0,[z182,z892,z6,z3,z4,z5]),(0,[z0,z1,z6,z3,z1080,z5]),(0,[z0,z1,z6,z3,z1081,z5]),(0,[z0,z1,z2,z3,z19,z5]),(0,[z0,z1,z6,z241,z50,z5]),(0,[z1082,z1,z6,z3,z4,z5]),(0,[z1,z6,z3,z19,z5,z1083])],[(0,[z0,z1,z30,z3,z233,z5]),(0,[z0,z1,z6,z3,z4,z1084]),(0,[z11,z1,z12,z3,z19,z5]),(0,[z0,z1,z1085,z3,z4,z5]),(0,[z63,z21,z1,z6,z3,z5])],[(0,[z0,z1,z1086,z3,z4,z5]),(0,[z76,z0,z1,z30,z3,z5]),(0,[z0,z1,z86,z78,z19,z5]),(0,[z63,z1,z121,z6,z3,z5])],[(0,[z1087,z0,z1,z6,z4,z5]),(0,[z0,z1,z837,z18,z4,z5])],[(0,[z1088,z1,z6,z3,z4,z5]),(0,[z0,z1,z1089,z3,z4,z5]),(0,[z1,z3,z78,z157,z19,z5])],[(0,[z0,z1,z32,z3,z5,z319]),(0,[z0,z1,z6,z1090,z4,z5]),(0,[z0,z1,z32,z3,z188,z5]),(0,[z135,z1,z6,z61,z19,z5]),(0,[z0,z1,z136,z163,z4,z5]),(0,[z0,z269,z6,z3,z82,z5])],[(0,[z182,z8,z204,z3,z4,z5]),(0,[z0,z1,z30,z1076,z3,z4]),(0,[z0,z1,z1091,z3,z4,z5])],[(0,[z0,z51,z30,z3,z4,z140]),(1,[z0,z6,z3,z778,z5]),(0,[z0,z260,z6,z3,z9,z5])],[(0,[z1,z6,z3,z9,z1092,z5])],[(0,[z53,z0,z6,z61,z4,z5]),(0,[z53,z0,z6,z61,z517,z5]),(0,[z0,z1,z6,z1093,z4,z5])],[(0,[z395,z1,z6,z222,z4,z97])],[(0,[z165,z0,z1,z6,z940,z5]),(0,[z548,z0,z6,z61,z19,z5])],[(0,[z0,z1,z6,z524,z9,z5]),(0,[z0,z1,z6,z1094,z3,z5]),(0,[z0,z1,z1095,z3,z4,z5]),(0,[z0,z1,z6,z3,z5,z1077]),(0,[z0,z1,z1096,z3,z4,z5])]],
   [[(0,[z165,z0,z1,z6,z9,z5]),(0,[z0,z1,z6,z3,z5,z1097]),(0,[z1,z6,z3,z812,z44,z5]),(0,[z1098,z0,z1,z3,z4,z5]),(0,[z0,z1,z6,z3,z5,z953])],[(0,[z0,z1,z6,z281,z233,z5]),(0,[z96,z0,z30,z61,z4,z5]),(0,[z15,z0,z1,z6,z179,z5]),(0,[z63,z15,z1,z6,z19,z5]),(0,[z0,z1,z2,z3,z9,z5]),(0,[z0,z1,z1099,z3,z4,z5])],[(0,[z11,z1,z12,z3,z9,z5]),(0,[z288,z96,z6,z3,z4,z5]),(0,[z43,z1,z6,z3,z390,z5]),(0,[z25,z414,z1,z6,z3,z26]),(0,[z0,z1,z6,z87,z19,z5]),(0,[z0,z1,z6,z3,z1100,z5])],[(0,[z256,z0,z30,z3,z4,z5]),(0,[z987,z0,z1,z172,z3,z5]),(0,[z548,z0,z6,z3,z89,z5]),(0,[z1101,z0,z1,z6,z3,z5])],[(0,[z25,z1,z6,z4,z376,z26]),(0,[z1087,z0,z1,z30,z4,z5]),(0,[z53,z0,z30,z61,z4,z5]),(0,[z315,z0,z6,z3,z626,z5])],[(0,[z0,z32,z3,z4,z5,z70]),(0,[z0,z1,z6,z5,z917,z376]),(0,[z1102,z0,z1,z30,z3,z5]),(0,[z0,z1,z6,z1103,z3,z5]),(0,[z0,z1,z6,z4,z5,z932]),(0,[z0,z1,z1104,z3,z4,z5])],[(0,[z0,z1,z1105,z3,z4,z5]),(0,[z0,z1,z6,z1106,z4,z5]),(0,[z0,z1107,z6,z3,z4,z5]),(0,[z0,z1,z6,z3,z5,z319]),(0,[z53,z0,z381,z61,z4,z5]),(0,[z0,z1,z6,z3,z1108,z5]),(0,[z0,z1,z6,z3,z188,z5])],[(0,[z105,z1,z6,z3,z19,z106]),(0,[z1109,z1,z32,z3,z4,z5]),(0,[z0,z1,z1110,z3,z4,z5]),(0,[z49,z0,z6,z3,z19,z107])],[],[(0,[z129,z892,z6,z3,z4,z5]),(0,[z0,z1,z6,z3,z1111,z5]),(0,[z105,z1,z6,z3,z4,z57]),(0,[z96,z1,z32,z16,z4,z5]),(0,[z0,z1,z6,z163,z9,z5])],[(0,[z0,z1,z6,z3,z1112,z5]),(0,[z0,z1,z32,z241,z4,z5]),(0,[z120,z277,z0,z1,z3,z5]),(0,[z0,z1,z6,z3,z88,z387]),(0,[z1113,z1,z6,z3,z4,z5])],[(0,[z0,z1,z6,z3,z1114,z5]),(0,[z0,z1,z6,z3,z1115,z5]),(0,[z135,z53,z6,z61,z4,z5]),(0,[z0,z1,z61,z78,z19,z5]),(0,[z984,z0,z1,z6,z3,z5])],[(0,[z0,z1,z6,z3,z1116,z5]),(0,[z0,z1,z3,z4,z14,z585]),(0,[z1117,z0,z1,z3,z4,z5])],[(0,[z0,z1,z204,z3,z4,z5]),(0,[z0,z1,z653,z6,z19,z5]),(0,[z0,z377,z30,z3,z4,z5]),(0,[z135,z0,z1,z6,z19,z5])],[(0,[z96,z1,z6,z4,z5,z376]),(0,[z0,z1,z30,z3,z5,z319]),(0,[z0,z1,z30,z3,z188,z5]),(0,[z0,z1,z6,z3,z1118,z5]),(0,[z0,z1,z1119,z3,z4,z5])],[(0,[z0,z1,z392,z3,z4,z5]),(0,[z43,z1,z6,z3,z812,z5])]],
   [[(0,[z0,z1,z1120,z3,z4,z5]),(0,[z277,z15,z0,z1,z4,z5]),(0,[z1,z6,z112,z4,z5,z376]),(0,[z120,z0,z460,z6,z3,z5]),(0,[z0,z1,z6,z87,z9,z5]),(0,[z0,z1,z3,z78,z219,z5])],[(0,[z1121,z0,z1,z6,z3,z5]),(0,[z0,z1,z6,z3,z1122,z5]),(0,[z1,z6,z3,z102,z1123,z5])],[(0,[z182,z8,z272,z3,z4,z5]),(0,[z0,z1,z6,z1124,z4,z5]),(0,[z0,z34,z166,z3,z4,z5])],[(0,[z0,z1,z6,z3,z1125,z5]),(0,[z96,z63,z1,z6,z19,z5]),(0,[z0,z3,z4,z5,z910,z70]),(0,[z1126,z0,z1,z30,z4,z5]),(0,[z801,z1,z6,z3,z4,z5]),(0,[z352,z1,z13,z3,z4,z5])],[(0,[z141,z0,z1,z6,z351,z5]),(0,[z96,z277,z0,z1,z19,z5]),(0,[z0,z6,z3,z19,z5,z70]),(0,[z0,z1,z30,z3,z1116,z5]),(0,[z0,z1,z6,z3,z1127,z5])],[(0,[z183,z0,z1,z3,z4,z5]),(0,[z0,z1,z6,z1128,z3,z5]),(0,[z0,z1,z6,z3,z1129,z5]),(0,[z105,z1,z6,z3,z9,z106]),(0,[z1109,z1,z6,z3,z4,z5]),(0,[z49,z0,z6,z3,z9,z107]),(0,[z0,z1,z6,z3,z773,z5]),(0,[z21,z0,z1,z3,z652,z5]),(0,[z0,z1,z6,z3,z1130,z5])],[(0,[z120,z0,z32,z3,z89,z5]),(0,[z0,z1,z3,z4,z5,z1131])],[(0,[z96,z1,z6,z16,z4,z5]),(0,[z1029,z1,z6,z3,z19,z5])],[(0,[z118,z1,z496,z3,z4,z5]),(0,[z0,z373,z30,z3,z4,z5]),(0,[z53,z0,z6,z61,z19,z5]),(0,[z0,z1,z6,z241,z4,z5]),(0,[z0,z1,z6,z3,z1132,z5])],[(0,[z0,z1,z6,z3,z1067,z5]),(0,[z0,z1,z32,z3,z1133,z5]),(0,[z214,z0,z1,z6,z163,z5]),(0,[z0,z6,z3,z4,z778,z5])],[(0,[z0,z1,z6,z3,z778,z5]),(0,[z0,z1,z6,z3,z1134,z5])],[(0,[z0,z1,z6,z3,z1135,z5]),(0,[z11,z1,z735,z3,z4,z5])],[(0,[z0,z1,z6,z1136,z4,z5]),(0,[z1,z6,z3,z4,z926,z26]),(0,[z426,z0,z1,z6,z19,z5]),(0,[z1,z6,z3,z4,z5,z1083])],[(0,[z0,z1,z3,z4,z5,z1137]),(0,[z183,z0,z3,z4,z5,z70]),(0,[z183,z71,z0,z1,z4,z5]),(0,[z0,z30,z3,z282,z4,z5]),(0,[z0,z359,z30,z3,z4,z5]),(0,[z0,z1,z6,z3,z1138,z5])],[(0,[z0,z1,z30,z3,z1139,z4]),(0,[z63,z277,z1,z3,z4,z5])],[(0,[z0,z1,z972,z204,z3,z5]),(0,[z0,z1,z6,z792,z19,z5])]],
   [[(0,[z0,z1,z6,z80,z19,z5]),(0,[z0,z1,z6,z3,z1140,z5]),(0,[z0,z1,z30,z241,z4,z5])],[(0,[z0,z1,z6,z1141,z4,z5]),(0,[z0,z1,z3,z1142,z19,z5]),(0,[z290,z1,z6,z87,z4,z5]),(0,[z0,z1143,z6,z3,z4,z5])],[(0,[z0,z1,z6,z3,z1144,z5]),(0,[z71,z0,z1,z6,z1145,z5]),(0,[z1,z30,z3,z4,z5,z817]),(0,[z277,z0,z1,z61,z19,z5]),(0,[z21,z0,z1,z562,z3,z5])],[(0,[z0,z1,z1146,z3,z4,z5]),(0,[z1147,z1,z6,z3,z4,z5]),(0,[z63,z1,z6,z3,z185,z5]),(0,[z0,z1,z6,z19,z5,z298])],[(0,[z0,z1,z6,z1148,z4,z5]),(0,[z0,z1,z392,z281,z4,z5]),(0,[z0,z1,z6,z524,z181,z5]),(0,[z183,z118,z1,z3,z4,z5]),(0,[z0,z1,z32,z3,z5,z336]),(0,[z120,z0,z6,z3,z89,z5])],[(0,[z0,z1,z1149,z3,z4,z5]),(0,[z0,z1150,z1,z6,z4,z5]),(0,[z0,z1,z1151,z3,z4,z5]),(0,[z277,z0,z1,z3,z78,z5])],[(0,[z0,z1,z272,z3,z4,z5]),(0,[z0,z1,z3,z4,z5,z1152]),(0,[z0,z1,z1153,z3,z4,z5]),(0,[z0,z1,z6,z19,z5,z304]),(0,[z0,z1,z323,z3,z193,z5]),(0,[z0,z1,z6,z3,z1154,z5]),(0,[z783,z0,z1,z32,z3,z5]),(0,[z53,z0,z6,z61,z9,z5]),(0,[z0,z1,z3,z774,z5,z464]),(0,[z1,z6,z222,z4,z97,z413])],[(0,[z0,z469,z6,z61,z4,z5]),(0,[z43,z126,z1,z6,z3,z5]),(0,[z489,z1,z456,z3,z4,z5]),(0,[z348,z0,z30,z3,z4,z5]),(0,[z0,z1,z6,z3,z1155,z5]),(0,[z0,z1,z32,z3,z74,z5]),(0,[z0,z1,z645,z289,z4,z5]),(0,[z0,z1,z6,z3,z1133,z5]),(0,[z0,z1,z358,z87,z4,z5])],[(0,[z0,z1,z1156,z3,z4,z5]),(0,[z195,z0,z30,z3,z4,z5])],[(0,[z0,z1,z204,z3,z19,z5]),(0,[z0,z1,z36,z3,z188,z5]),(0,[z0,z1,z3,z19,z1157,z5]),(0,[z326,z1,z6,z3,z390,z5])],[(0,[z0,z1,z6,z3,z1158,z5]),(0,[z76,z0,z1,z6,z3,z5]),(0,[z0,z1,z6,z3,z1159,z5]),(0,[z35,z0,z1,z3,z4,z147])],[(0,[z0,z30,z3,z329,z4,z5])],[(0,[z96,z1,z6,z16,z37,z5]),(0,[z96,z1,z6,z635,z4,z5]),(0,[z76,z0,z32,z30,z3,z5]),(0,[z120,z0,z30,z3,z89,z5]),(0,[z49,z0,z358,z3,z4,z107])],[(0,[z0,z1,z6,z524,z919,z5]),(0,[z1054,z0,z1,z6,z351,z5]),(0,[z0,z530,z32,z3,z4,z5]),(0,[z91,z0,z1,z6,z4,z932])],[(0,[z0,z1,z6,z3,z1160,z5]),(0,[z0,z1,z6,z3,z4,z926]),(0,[z0,z1,z30,z3,z1154,z5]),(0,[z352,z1,z6,z3,z50,z5]),(0,[z958,z0,z1,z6,z3,z5])],[(0,[z0,z1,z1161,z3,z4,z5]),(0,[z0,z1,z30,z3,z1155,z5]),(0,[z1,z30,z3,z157,z19,z5]),(0,[z53,z6,z102,z61,z4,z5]),(0,[z0,z1,z1162,z3,z4,z5])]],
   [[(0,[z96,z1,z6,z19,z5,z26]),(0,[z0,z1,z3,z4,z1142,z5]),(0,[z0,z1,z1163,z3,z4,z5])],[(0,[z105,z1,z6,z3,z4,z159]),(0,[z96,z1,z6,z157,z19,z5]),(0,[z0,z6,z770,z3,z4,z5])],[(0,[z0,z1,z6,z3,z1164,z5]),(0,[z414,z0,z1,z6,z5,z376]),(0,[z0,z1,z6,z3,z5,z336]),(0,[z220,z0,z1,z6,z3,z639])],[(0,[z96,z1,z6,z16,z19,z5]),(0,[z1165,z1,z6,z3,z4,z5]),(0,[z0,z1,z6,z800,z19,z5]),(0,[z21,z0,z1,z148,z3,z5])],[(0,[z0,z1,z6,z1166,z4,z5])],[(0,[z165,z0,z1,z6,z19,z5]),(0,[z0,z1,z6,z1167,z4,z5]),(0,[z1168,z1,z6,z3,z4,z5]),(0,[z789,z0,z1,z3,z4,z5]),(0,[z0,z1,z6,z3,z74,z5]),(0,[z0,z1,z6,z1169,z4,z5])],[(0,[z0,z1,z6,z1170,z4,z5]),(0,[z139,z1,z6,z3,z500,z5]),(0,[z139,z1,z6,z3,z5,z502]),(0,[z90,z1,z30,z3,z4,z5]),(0,[z0,z1,z32,z3,z1171,z5]),(0,[z214,z0,z1,z32,z3,z98]),(0,[z0,z1,z6,z163,z217,z5]),(0,[z0,z1,z1172,z3,z4,z5])],[(0,[z0,z1,z204,z3,z9,z5]),(0,[z0,z24,z30,z3,z4,z5]),(0,[z0,z1,z42,z6,z19,z5]),(0,[z0,z1,z3,z4,z1173,z5])],[(0,[z0,z1,z6,z4,z5,z1174]),(0,[z43,z277,z0,z1,z3,z5])],[(0,[z0,z1,z6,z3,z1175,z5]),(0,[z0,z1,z6,z1176,z4,z5]),(0,[z0,z1177,z1,z6,z4,z5]),(0,[z0,z1,z6,z3,z5,z1178])],[(0,[z0,z1,z6,z3,z1179,z5]),(0,[z0,z1,z6,z568,z19,z5]),(0,[z63,z1,z6,z3,z44,z5]),(0,[z0,z1,z30,z3,z5,z336]),(0,[z1102,z0,z1,z6,z3,z5]),(0,[z0,z1,z899,z172,z3,z5]),(0,[z63,z277,z1,z3,z19,z5])],[(0,[z0,z1,z6,z3,z1180,z5]),(0,[z973,z0,z1,z6,z3,z5])],[(0,[z43,z1,z6,z3,z553,z5]),(0,[z0,z32,z770,z3,z4,z5])],[(0,[z0,z6,z3,z4,z5,z70]),(0,[z0,z1,z6,z3,z1181,z5]),(0,[z1182,z0,z6,z3,z4,z5]),(0,[z0,z1,z30,z3,z74,z5]),(0,[z120,z0,z136,z3,z89,z5]),(0,[z0,z1183,z6,z3,z4,z5]),(0,[z124,z0,z1,z3,z188,z5])],[(0,[z0,z1,z130,z3,z4,z5]),(0,[z0,z1184,z1,z6,z3,z5]),(0,[z0,z1,z6,z163,z19,z5]),(0,[z1185,z0,z1,z3,z4,z5]),(0,[z1186,z1,z6,z3,z4,z5])],[(0,[z183,z0,z1,z3,z9,z5]),(0,[z417,z0,z770,z3,z4,z5]),(0,[z0,z1187,z1,z6,z3,z5]),(0,[z1,z6,z1188,z3,z4,z5])]],
   [[(0,[z0,z1,z6,z3,z4,z1189]),(0,[z0,z1190,z6,z3,z4,z5])],[(0,[z0,z1,z6,z351,z4,z5]),(0,[z96,z1,z6,z16,z9,z5]),(0,[z139,z1,z6,z686,z3,z5]),(0,[z259,z0,z30,z3,z4,z5]),(0,[z1,z6,z3,z1092,z4,z5]),(0,[z805,z95,z1,z6,z4,z5])],[(0,[z0,z1,z272,z3,z19,z5])],[(0,[z0,z1,z6,z3,z1191,z5])],[(0,[z0,z1,z6,z4,z5,z1192]),(0,[z0,z1,z1193,z3,z4,z5]),(0,[z0,z1,z6,z3,z1171,z5])],[(0,[z0,z1,z6,z3,z1194,z5]),(0,[z165,z141,z0,z1,z6,z5]),(0,[z1195,z0,z6,z3,z4,z5])],[(0,[z0,z1,z6,z3,z5,z1196]),(0,[z0,z1,z6,z3,z1197,z5]),(0,[z0,z1,z6,z3,z1198,z5]),(0,[z35,z0,z1,z3,z19,z147])],[(0,[z1199,z0,z1,z6,z3,z5]),(0,[z0,z1,z6,z3,z1200,z5])],[(0,[z1126,z0,z1,z6,z4,z5]),(0,[z63,z1,z3,z4,z78,z5])],[(0,[z0,z1,z6,z3,z1201,z5]),(0,[z0,z1,z6,z3,z1202,z5]),(0,[z0,z1,z1203,z3,z4,z5])],[(0,[z96,z1,z6,z695,z4,z5]),(0,[z0,z32,z30,z3,z4,z5]),(0,[z587,z0,z1,z6,z19,z5])],[(0,[z0,z638,z6,z86,z4,z5]),(0,[z15,z1,z6,z102,z4,z5]),(1,[z0,z6,z780,z4,z5]),(0,[z0,z1,z6,z87,z1006,z5])],[(0,[z0,z1,z1204,z3,z4,z5])],[(0,[z0,z1,z6,z3,z1205,z5]),(0,[z96,z0,z1,z32,z19,z5]),(0,[z417,z0,z30,z3,z4,z5]),(0,[z0,z1187,z1,z30,z3,z5]),(0,[z1206,z0,z1,z6,z3,z5])],[(0,[z0,z1,z30,z3,z1198,z5]),(0,[z120,z0,z6,z3,z626,z5]),(0,[z0,z1,z6,z1207,z4,z5])],[]],
   [[(0,[z0,z1,z272,z3,z9,z5]),(0,[z0,z1,z3,z4,z709,z5]),(0,[z0,z1,z6,z3,z1208,z5]),(0,[z0,z1,z32,z3,z1209,z5]),(0,[z63,z1,z6,z86,z4,z5]),(0,[z296,z1,z6,z157,z19,z5])],[(0,[z180,z1,z6,z3,z4,z26]),(0,[z0,z1,z1210,z3,z4,z5]),(0,[z789,z0,z1,z3,z19,z5]),(0,[z0,z32,z480,z3,z4,z5]),(0,[z0,z51,z6,z3,z19,z140]),(0,[z0,z1,z6,z837,z4,z5]),(0,[z21,z0,z1,z3,z773,z5]),(0,[z0,z1,z3,z19,z1173,z5])],[(0,[z0,z1,z6,z3,z1211,z5]),(0,[z0,z1,z6,z3,z1212,z5]),(0,[z0,z1,z6,z1213,z4,z5]),(0,[z0,z1,z3,z4,z1157,z5]),(0,[z814,z0,z1,z6,z3,z4])],[(0,[z0,z1,z130,z281,z4,z5]),(0,[z21,z0,z1,z3,z179,z5]),(0,[z0,z1,z6,z3,z1214,z5])],[(0,[z49,z0,z6,z3,z4,z345]),(0,[z124,z0,z1,z572,z4,z5]),(0,[z53,z0,z6,z61,z54,z5]),(0,[z35,z0,z1,z3,z9,z147]),(0,[z0,z1,z1215,z3,z4,z5])],[(0,[z0,z1,z6,z3,z1216,z5]),(0,[z0,z1,z6,z3,z1217,z5])],[(1,[z1,z735,z3,z4,z5]),(0,[z0,z1,z1218,z3,z4,z5]),(0,[z0,z30,z3,z61,z4,z5])],[(0,[z0,z1,z1219,z3,z4,z5]),(0,[z0,z1,z6,z1220,z4,z5]),(0,[z414,z0,z1,z32,z3,z5]),(0,[z0,z38,z1055,z3,z4,z5]),(0,[z0,z1,z6,z163,z82,z5])],[(0,[z1221,z0,z1,z6,z3,z4]),(0,[z118,z95,z1,z3,z4,z5]),(0,[z0,z1,z6,z3,z1145,z5]),(0,[z0,z1,z13,z3,z50,z5]),(0,[z0,z1,z1222,z3,z4,z5])],[(0,[z0,z1,z1223,z3,z4,z5]),(0,[z0,z1,z6,z3,z1224,z5]),(0,[z0,z1,z6,z3,z1139,z4]),(0,[z277,z0,z1,z3,z179,z5]),(0,[z35,z0,z1,z3,z4,z425]),(0,[z0,z1,z99,z3,z4,z14]),(0,[z0,z1,z6,z3,z1225,z5])],[(0,[z0,z1,z6,z1226,z3,z5]),(0,[z256,z0,z6,z3,z89,z5])],[(0,[z352,z1,z30,z3,z4,z5]),(0,[z0,z1,z6,z9,z522,z5]),(0,[z1,z6,z1188,z3,z19,z5])],[(0,[z0,z1,z1227,z3,z4,z5]),(0,[z0,z1,z6,z651,z19,z5]),(0,[z0,z1228,z6,z3,z4,z5])],[(0,[z0,z1,z6,z351,z19,z5]),(0,[z0,z34,z3,z48,z4,z5]),(0,[z0,z1,z6,z3,z1229,z5]),(0,[z1165,z1,z6,z3,z9,z5])],[(0,[z0,z1,z6,z3,z1230,z5]),(0,[z0,z1,z392,z3,z181,z5]),(0,[z1231,z0,z1,z3,z4,z5]),(0,[z96,z43,z1,z6,z19,z5]),(0,[z0,z1,z327,z3,z4,z5]),(0,[z0,z1,z226,z36,z4,z5]),(0,[z0,z1,z6,z3,z1209,z5]),(0,[z1232,z1,z6,z3,z4,z5]),(0,[z0,z1,z6,z3,z4,z832])],[(0,[z1,z6,z3,z133,z287,z5]),(0,[z96,z1,z6,z127,z4,z5]),(0,[z0,z51,z6,z3,z9,z140]),(0,[z0,z1,z3,z9,z78,z5])]],
   [[(0,[z41,z1,z283,z3,z4,z5]),(0,[z1,z6,z86,z157,z19,z5]),(0,[z0,z1,z6,z3,z5,z1233]),(0,[z0,z1,z166,z36,z4,z5])],[(0,[z0,z1,z1234,z3,z4,z5]),(0,[z139,z1,z6,z3,z812,z5]),(0,[z0,z1,z6,z1235,z3,z5]),(0,[z0,z1,z3,z4,z14,z330]),(0,[z0,z1,z1236,z3,z4,z5])],[(0,[z0,z1,z32,z4,z5,z376]),(0,[z0,z1,z6,z3,z1237,z5])],[(0,[z90,z1,z32,z3,z4,z5])],[(0,[z76,z0,z1,z3,z270,z5]),(0,[z0,z1,z30,z3,z5,z230]),(0,[z95,z1,z32,z3,z4,z5]),(0,[z0,z320,z32,z3,z4,z5]),(0,[z0,z260,z2,z3,z4,z5]),(0,[z124,z0,z1,z18,z237,z5]),(0,[z1,z6,z3,z4,z5,z1238]),(1,[z0,z1,z6,z4,z932]),(0,[z0,z1,z6,z222,z253,z97])],[(0,[z1121,z0,z1,z204,z3,z5])],[(0,[z1221,z0,z1,z30,z3,z4]),(0,[z0,z32,z30,z3,z19,z5])],[(0,[z0,z1,z6,z3,z1239,z5]),(0,[z0,z1,z6,z9,z5,z376]),(0,[z160,z0,z1,z18,z4,z5]),(0,[z0,z51,z174,z3,z4,z140]),(0,[z0,z1,z6,z3,z1240,z5])],[(0,[z0,z1,z6,z3,z4,z1241]),(0,[z0,z1,z130,z3,z9,z5]),(0,[z417,z76,z0,z30,z3,z5]),(0,[z0,z38,z323,z30,z3,z5]),(0,[z395,z1,z32,z3,z4,z5]),(0,[z0,z1,z3,z4,z78,z5])],[(0,[z0,z1,z6,z3,z1242,z5]),(0,[z1243,z0,z1,z6,z4,z5]),(0,[z0,z1,z6,z3,z1244,z5]),(0,[z105,z1,z6,z3,z4,z926]),(0,[z0,z226,z30,z61,z4,z5]),(0,[z0,z520,z32,z3,z4,z5]),(0,[z0,z1,z121,z3,z5,z364])],[(0,[z0,z296,z1,z32,z19,z5]),(0,[z0,z1,z6,z3,z1123,z5]),(0,[z0,z1,z6,z3,z1245,z5])],[(0,[z0,z1,z6,z3,z4,z1246]),(0,[z0,z1,z6,z351,z9,z5])],[(0,[z0,z1,z3,z4,z5,z1247])],[(0,[z0,z1,z6,z3,z1248,z5]),(0,[z0,z1,z1119,z3,z19,z5])],[(0,[z0,z1,z392,z3,z19,z5]),(0,[z47,z0,z1,z440,z4,z5])],[(0,[z0,z1,z6,z1128,z351,z5]),(0,[z277,z15,z0,z1,z19,z5]),(0,[z0,z1,z6,z507,z19,z5]),(0,[z0,z383,z30,z3,z4,z5]),(0,[z1,z32,z3,z102,z4,z5]),(0,[z1249,z1,z6,z3,z4,z5])]],
   [[(0,[z234,z1,z6,z3,z4,z26]),(0,[z0,z1,z6,z3,z1250,z5]),(0,[z0,z1,z6,z4,z5,z376]),(0,[z0,z1,z6,z3,z1251,z5]),(0,[z290,z1,z6,z3,z74,z5])],[(0,[z0,z1,z6,z3,z4,z1252]),(0,[z90,z1,z6,z3,z4,z5]),(0,[z0,z1,z6,z1253,z4,z5]),(0,[z0,z1,z6,z222,z4,z167])],[(0,[z95,z1,z6,z3,z4,z5]),(0,[z326,z63,z1,z6,z19,z5]),(0,[z0,z1,z6,z3,z217,z832])],[(0,[z0,z1,z6,z3,z1254,z5])],[(0,[z0,z1,z1255,z3,z4,z5]),(0,[z183,z0,z1,z3,z19,z5]),(0,[z0,z32,z30,z3,z9,z5]),(0,[z0,z460,z32,z3,z4,z5]),(0,[z0,z1,z36,z837,z4,z5]),(0,[z0,z1,z1222,z3,z19,z5])],[(0,[z0,z1256,z6,z3,z4,z5]),(0,[z0,z1,z99,z3,z19,z14])],[(0,[z395,z1,z6,z3,z4,z5]),(0,[z1,z6,z61,z157,z19,z5]),(0,[z0,z1,z358,z3,z74,z5])],[(0,[z0,z1,z3,z4,z5,z1257]),(0,[z0,z1,z6,z241,z19,z5]),(0,[z29,z0,z1,z3,z652,z5])],[(0,[z0,z1,z6,z1258,z4,z5]),(0,[z0,z1,z30,z4,z5,z376])],[(0,[z1,z6,z3,z4,z106,z926]),(0,[z0,z297,z30,z3,z4,z5]),(0,[z0,z1,z32,z222,z4,z97])],[(0,[z0,z1,z6,z3,z1259,z5]),(0,[z95,z1,z30,z3,z4,z5]),(0,[z124,z0,z1,z440,z4,z5]),(0,[z1,z6,z920,z3,z4,z5]),(0,[z0,z1,z6,z9,z612,z5]),(0,[z91,z0,z1,z6,z4,z62])],[(0,[z0,z590,z30,z3,z4,z5]),(0,[z0,z1,z226,z431,z4,z5]),(0,[z0,z1,z32,z3,z1260,z5]),(0,[z0,z1,z32,z3,z1261,z5]),(0,[z1262,z1,z6,z3,z4,z5])],[(0,[z0,z1,z392,z3,z9,z5]),(0,[z43,z1,z6,z3,z225,z5]),(0,[z0,z1,z6,z3,z812,z5]),(0,[z0,z1,z6,z3,z1263,z5])],[(0,[z288,z0,z3,z4,z5,z235]),(0,[z0,z1,z32,z323,z3,z5]),(0,[z114,z1,z370,z3,z4,z5]),(0,[z0,z1,z32,z3,z219,z5])],[(0,[z94,z129,z32,z3,z4,z5]),(0,[z0,z1,z6,z524,z233,z5]),(0,[z0,z1,z6,z3,z1264,z5]),(0,[z288,z352,z6,z3,z4,z5]),(0,[z0,z1,z1265,z3,z4,z5]),(0,[z395,z1,z30,z3,z4,z5]),(0,[z0,z1,z32,z86,z19,z5]),(0,[z0,z1,z3,z48,z219,z5]),(0,[z1,z6,z3,z19,z5,z1238])],[(0,[z0,z1,z6,z1266,z4,z5])]],
   [[(0,[z0,z1,z6,z3,z1267,z5]),(0,[z15,z0,z30,z61,z4,z5]),(0,[z0,z1,z6,z3,z5,z1268]),(0,[z49,z109,z0,z6,z3,z107])],[(0,[z0,z1,z6,z526,z19,z5]),(0,[z0,z1,z6,z163,z89,z5]),(0,[z0,z1,z6,z163,z526,z5]),(0,[z0,z1,z3,z4,z5,z1269]),(0,[z0,z1,z3,z4,z5,z1270])],[(0,[z288,z8,z6,z3,z4,z5]),(0,[z0,z1,z6,z4,z97,z932])],[(0,[z0,z1,z99,z3,z9,z14])],[(0,[z0,z1,z6,z3,z1271,z5]),(0,[z0,z34,z6,z3,z237,z5]),(0,[z1272,z0,z1,z6,z3,z5])],[(0,[z0,z1,z6,z3,z1273,z5]),(0,[z0,z1,z6,z241,z9,z5]),(0,[z0,z1,z6,z372,z19,z5]),(0,[z21,z0,z1,z3,z322,z5])],[(0,[z96,z105,z1,z6,z19,z5]),(0,[z124,z0,z34,z18,z4,z5])],[(0,[z1274,z1,z6,z3,z4,z5]),(0,[z0,z1,z36,z4,z522,z5]),(0,[z0,z1,z6,z222,z4,z97])],[(0,[z0,z1,z6,z281,z1254,z5]),(0,[z91,z0,z1,z30,z4,z62]),(0,[z352,z1,z32,z3,z4,z5]),(0,[z0,z1,z1275,z3,z4,z5]),(0,[z124,z0,z1,z837,z4,z5])],[(0,[z15,z0,z1,z32,z19,z5]),(0,[z43,z539,z1,z6,z3,z5]),(0,[z1276,z1,z6,z3,z4,z5]),(0,[z0,z1,z6,z3,z1260,z5]),(0,[z0,z1,z6,z3,z1261,z5]),(0,[z1,z6,z3,z102,z781,z5])],[(0,[z0,z1,z6,z19,z5,z376]),(0,[z0,z1,z6,z3,z1277,z5]),(0,[z0,z1,z6,z3,z1278,z5])],[(0,[z76,z0,z30,z3,z61,z5]),(0,[z0,z1,z6,z323,z3,z5]),(0,[z1048,z0,z1,z6,z4,z5]),(0,[z0,z1,z1279,z3,z4,z5])],[(0,[z94,z129,z6,z3,z4,z5]),(0,[z0,z1,z6,z4,z5,z1280]),(0,[z0,z1,z6,z86,z19,z5])],[(0,[z0,z1,z130,z3,z181,z5]),(0,[z0,z1,z6,z3,z5,z1281]),(0,[z96,z1,z6,z16,z287,z5]),(0,[z0,z1,z1282,z3,z4,z5]),(0,[z124,z0,z1,z18,z4,z5]),(0,[z0,z1,z6,z3,z1283,z5]),(0,[z90,z1,z6,z3,z19,z5]),(0,[z91,z0,z1,z6,z354,z62])],[(0,[z288,z0,z871,z3,z4,z5]),(0,[z1,z30,z3,z4,z5,z413]),(0,[z49,z0,z6,z87,z4,z107])],[(0,[z0,z1,z6,z369,z19,z5]),(0,[z0,z1,z30,z222,z4,z97])]],
   [[(0,[z0,z1,z6,z3,z1284,z5])],[(0,[z0,z1,z6,z3,z1285,z5]),(0,[z1276,z1,z30,z3,z4,z5]),(0,[z1,z30,z3,z946,z4,z5]),(0,[z0,z1,z32,z3,z5,z230])],[(0,[z0,z1,z1286,z3,z4,z5]),(0,[z160,z0,z1,z600,z4,z5])],[(0,[z0,z1,z1287,z3,z4,z5]),(0,[z0,z1,z30,z3,z219,z5]),(0,[z0,z1,z1288,z3,z4,z5]),(0,[z0,z1289,z6,z3,z4,z5])],[(0,[z94,z129,z30,z3,z4,z5]),(0,[z0,z1,z6,z1290,z4,z5]),(0,[z0,z30,z222,z61,z4,z5]),(0,[z0,z1,z30,z86,z19,z5])],[(0,[z892,z8,z6,z3,z4,z5]),(0,[z0,z38,z32,z86,z4,z5]),(0,[z0,z1,z6,z3,z5,z1291])],[(0,[z352,z1,z6,z3,z4,z5]),(0,[z0,z1,z6,z4,z1292,z5]),(0,[z1293,z0,z1,z6,z3,z5]),(0,[z1,z6,z3,z157,z225,z5]),(0,[z290,z1,z6,z241,z4,z5])],[(0,[z0,z1,z6,z3,z1294,z5]),(0,[z0,z1,z6,z3,z1295,z5]),(0,[z120,z0,z6,z267,z89,z5])],[(0,[z0,z1,z6,z3,z1296,z5]),(0,[z288,z0,z32,z3,z4,z5]),(0,[z288,z183,z0,z3,z4,z5]),(0,[z0,z1,z6,z3,z5,z1297])],[(0,[z71,z0,z6,z4,z5,z70]),(0,[z109,z0,z1,z32,z3,z5]),(0,[z49,z0,z6,z3,z4,z748]),(1,[z63,z277,z1,z3,z5])],[(0,[z0,z1,z6,z3,z1019,z5]),(0,[z277,z0,z1,z3,z48,z5])],[(0,[z1298,z0,z1,z6,z3,z5]),(0,[z0,z218,z6,z598,z3,z5]),(0,[z90,z1,z6,z3,z9,z5])],[(0,[z165,z0,z1,z6,z1111,z5]),(0,[z96,z0,z1,z78,z19,z5]),(0,[z0,z1,z6,z3,z1299,z5]),(0,[z0,z1,z358,z241,z4,z5]),(0,[z277,z0,z296,z1,z19,z5])],[(0,[z0,z1,z130,z3,z19,z5]),(0,[z199,z1,z149,z3,z4,z5]),(0,[z0,z645,z30,z3,z4,z5])],[],[(0,[z0,z34,z32,z3,z4,z5]),(0,[z0,z1,z6,z3,z5,z230]),(1,[z0,z1,z6,z884,z5]),(0,[z0,z1,z6,z3,z19,z1189])]],
   [[],[(0,[z94,z129,z6,z281,z4,z5]),(0,[z0,z1,z392,z524,z4,z5]),(0,[z0,z1,z327,z3,z517,z5]),(0,[z0,z38,z172,z86,z4,z5])],[(0,[z0,z1,z6,z3,z1300,z5])],[(0,[z1301,z0,z1,z6,z3,z5]),(0,[z414,z0,z1,z3,z5,z235]),(0,[z0,z38,z6,z86,z4,z5]),(0,[z0,z6,z3,z780,z4,z5]),(0,[z1302,z1,z6,z3,z4,z5]),(0,[z0,z1,z6,z1303,z4,z5]),(0,[z552,z1,z6,z3,z157,z5])],[(0,[z11,z1,z370,z3,z4,z5]),(0,[z0,z1,z1304,z3,z4,z5]),(0,[z0,z1,z30,z3,z1299,z5]),(0,[z0,z1,z6,z3,z1305,z5]),(0,[z0,z1,z6,z1306,z4,z5]),(0,[z0,z260,z6,z3,z179,z5])],[(0,[z288,z6,z112,z3,z4,z5]),(0,[z0,z1,z6,z3,z1307,z5]),(1,[z135,z1,z6,z19,z5]),(0,[z0,z1,z1308,z3,z4,z5])],[(0,[z288,z0,z6,z3,z4,z5]),(0,[z0,z6,z3,z4,z140,z331]),(0,[z0,z34,z645,z3,z4,z5])],[(0,[z1,z6,z3,z102,z4,z5]),(0,[z0,z1,z6,z3,z1309,z5]),(0,[z0,z1,z6,z3,z1310,z5]),(0,[z0,z1,z3,z1311,z4,z5]),(0,[z0,z1,z99,z3,z14,z230])],[(0,[z0,z1,z6,z3,z1312,z5]),(0,[z0,z6,z3,z5,z319,z70])],[(0,[z277,z139,z0,z1,z3,z5]),(0,[z0,z1,z6,z3,z1313,z5]),(0,[z1314,z1,z6,z3,z4,z5])],[(0,[z0,z38,z6,z86,z189,z5])],[(0,[z0,z6,z1315,z3,z4,z5]),(0,[z71,z0,z1,z4,z5,z235]),(0,[z0,z38,z30,z86,z4,z5]),(0,[z1,z6,z3,z1316,z4,z5])],[(0,[z0,z1,z6,z1317,z4,z5]),(0,[z0,z1,z1318,z3,z4,z5]),(0,[z0,z1,z1319,z3,z4,z5]),(0,[z417,z0,z30,z3,z19,z5]),(0,[z0,z1,z30,z3,z1305,z5]),(0,[z739,z0,z1,z3,z4,z5]),(0,[z0,z1,z121,z3,z78,z5]),(0,[z0,z1,z99,z3,z4,z740])],[(0,[z0,z34,z6,z3,z4,z5]),(0,[z0,z1,z32,z3,z720,z5])],[(1,[z1,z6,z3,z4,z926]),(0,[z288,z0,z30,z3,z4,z5]),(0,[z0,z1,z6,z1320,z4,z5]),(0,[z0,z400,z30,z3,z4,z5]),(0,[z0,z1,z6,z780,z4,z5]),(0,[z744,z1,z6,z3,z4,z5])],[(0,[z1321,z0,z1,z6,z3,z5]),(0,[z0,z1,z6,z3,z734,z5]),(0,[z0,z1,z1322,z3,z4,z5]),(0,[z63,z1,z6,z86,z19,z5]),(0,[z0,z1,z121,z562,z3,z5])]]]

def SA : ℕ × List W → Bool := fun c => !inB2 8 256 bkA c

def SB : ℕ × List W → Bool := fun c => !inB2 16 512 bkB c

def parents : List (ℕ × List W) := expandN 0 (level0 8 rows)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem gf : allGoalFree 0 (level0 8 rows) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pa0 : chunkB SA 2 ((parents.drop 0).take 1) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem paend : ((parents.drop 1)).isEmpty = true := by
  decide +kernel

theorem windowsA : windowsG (chunkB SA 2) parents 0 [1] = true :=
  windowsG_cons pa0 (windowsG_nil paend)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb0 : chunkB SB 1 ((bkA.flatten.flatten.drop 0).take 503) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb1 : chunkB SB 1 ((bkA.flatten.flatten.drop 503).take 494) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb2 : chunkB SB 1 ((bkA.flatten.flatten.drop 997).take 433) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pbend : ((bkA.flatten.flatten.drop 1430)).isEmpty = true := by
  decide +kernel

theorem windowsB : windowsG (chunkB SB 1) bkA.flatten.flatten 0 [503, 494, 433] = true :=
  windowsG_cons pb0 (windowsG_cons pb1 (windowsG_cons pb2 (windowsG_nil pbend)))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc0 : chunkOK 5 ((bkB.flatten.drop 0).take 127).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc1 : chunkOK 5 ((bkB.flatten.drop 127).take 126).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc2 : chunkOK 5 ((bkB.flatten.drop 253).take 125).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc3 : chunkOK 5 ((bkB.flatten.drop 378).take 125).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc4 : chunkOK 5 ((bkB.flatten.drop 503).take 9).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pcend : ((bkB.flatten.drop 512)).isEmpty = true := by
  decide +kernel

theorem windowsC : windowsF 5 bkB.flatten 0 [127, 126, 125, 125, 9] = true :=
  windowsF_cons pc0 (windowsF_cons pc1 (windowsF_cons pc2 (windowsF_cons pc3 (windowsF_cons pc4 (windowsF_nil pcend)))))

theorem reject : search 8 rows = false :=
  search_false_C2 (dp := 0) (J := 5) (d := 2) (g1 := 8) (nb1 := 256) (g2 := 16) (nb2 := 512) (by norm_num) gf windowsC windowsB windowsA

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem witness_ok : ∀ x : Fin 6 → Bool, Circuit.eval witness (List.ofFn x) = target x := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem sample_ok : ∀ k : Fin 128, target (fun i => (rows.getD i.val 0)[k.val]) = (~~~goal)[k.val] := by
  decide +kernel

theorem solve (s : ℕ) (hs : HasCircuitSize 6 target s) :
    ∃ C : Circuit, Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = target x := by
  obtain ⟨C, fits, size, computes⟩ := hs
  by_cases hasNot : ∃ g ∈ C.gates, g.op = GateOp.not
  · obtain ⟨g, mem, op⟩ := hasNot
    have short : binaryCost C.gates < C.size :=
      (List.length_filter_lt_length_iff_exists (p := isBinary)).mpr
        ⟨g, mem, by simp [isBinary, op]⟩
    have bound := bound_from_search rows rfl (by decide) reject sample_ok C.gates C.output fits computes
    refine ⟨witness, by simp [Monotone2, witness], ?_, witness_ok⟩
    change 10 ≤ s
    omega
  · refine ⟨C, ?_, size, computes⟩
    intro g mem
    obtain ⟨op, cap⟩ := fits g mem
    change g.op = .and ∨ g.op = .or ∨ g.op = .not at op
    exact ⟨op.elim Or.inl (fun h => h.elim Or.inr (fun eq => (hasNot ⟨g, mem, eq⟩).elim)), cap⟩

end PEqualNP.Outside.L_meta_88511

theorem PEqualNP.Outside.L_meta_88511 :
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4008241888 * 2 ^ 32 + 4008222880) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4008241888 * 2 ^ 32 + 4008222880) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_88511.solve