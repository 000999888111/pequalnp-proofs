import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_88529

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
  Nat.testBit (4008372936 * 2 ^ 32 + 4003523072) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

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
  [(0x40002b1386216e15#64 ++ 0xef447f3f8e63fe3f#64 : BitVec 128),
   (0x01199848baace2cc#64 ++ 0x3fbb98c9ffbce3cc#64 : BitVec 128),
   (0x02c2e0b1d1c0b770#64 ++ 0x37c3e0f1f1c0fff0#64 : BitVec 128),
   (0x88ec00ec015601aa#64 ++ 0xfbfc00fe01ff03ff#64 : BitVec 128),
   (0x04f7dd0001fbd800#64 ++ 0x3dffff0001fffc00#64 : BitVec 128),
   (0x10ff76ff6c000000#64 ++ 0x3efffffffe000000#64 : BitVec 128)]

def witness : Circuit :=
  ⟨[⟨.and, [3, 4]⟩, ⟨.or, [0, 6]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [0, 8]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [1, 10]⟩, ⟨.or, [9, 11]⟩, ⟨.and, [7, 10]⟩, ⟨.or, [2, 13]⟩, ⟨.and, [12, 14]⟩], 15⟩

def mkw (a b : BitVec 64) : W := a ++ b

def z0 : W := mkw 0x0000201180002610 0x274060318040fe30

def z1 : W := mkw 0x000080009080a240 0x378380c1f180e3c0

def z2 : W := mkw 0x01199848baace2cc 0x3fbb98c9ffbce3cc

def z3 : W := mkw 0x04f7dd0001fbd800 0x3dffff0001fffc00

def z4 : W := mkw 0x10ff76ff6c000000 0x3efffffffe000000

def z5 : W := mkw 0x40002b1386216e15 0xef447f3f8e63fe3f

def z6 : W := mkw 0x88ec00ec015601aa 0xfbfc00fe01ff03ff

def z7 : W := mkw 0x02c2e0b1d1c0b770 0x37c3e0f1f1c0fff0

def z8 : W := mkw 0x05ffdd48bbfffacc 0x3fffffc9ffffffcc

def z9 : W := mkw 0x4119bb5bbeadeedd 0xffffffffffffffff

def z10 : W := mkw 0x01080048ba0422cc 0x020000c9fe0003cc

def z11 : W := mkw 0x101376136c000000 0x0403ff01fe000000

def z12 : W := mkw 0x0019104828000000 0x3ebb98c9fe000000

def z13 : W := mkw 0x4000090082216e15 0xc10000000063fe3f

def z14 : W := mkw 0x0008004800040088 0x3bb800c801bc03cc

def z15 : W := mkw 0x10e666b744000000 0x0044673600000000

def z16 : W := mkw 0x10ff564e2c000000 0x3cffff0e0e000000

def z17 : W := mkw 0x0200800011c09160 0x00000000018001c0

def z18 : W := mkw 0x10ff54ec68000000 0x10bb80c070000000

def z19 : W := mkw 0x89199848bbfee3ee 0xffbb98c9ffffe3ff

def z20 : W := mkw 0x89fd90ec39de81ea 0xfbff80fe71ff03ff

def z21 : W := mkw 0x0413dd0000a9d800 0x0403ff000000fc00

def z22 : W := mkw 0x06f7fdb1d1fbff70 0x3ffffff1f1fffff0

def z23 : W := mkw 0x12e666b745401530 0x0044673600401c30

def z24 : W := mkw 0x88080048015601aa 0xfbb800c801ff03ff

def z25 : W := mkw 0x10ff76ff6c040088 0x3fffffffffbc03cc

def z26 : W := mkw 0x8cf7dda401fbd922 0xfdffff3601fffc33

def z27 : W := mkw 0x00c0000001400000 0x31c0000001c00000

def z28 : W := mkw 0x8cfd1dec017f49aa 0xfbfc1ffe01ff03ff

def z29 : W := mkw 0x8ae660b541521532 0xc044603600431c33

def z30 : W := mkw 0x14fff6ff6dda9000 0x3effffffff9c0000

def z31 : W := mkw 0x0413d40000889000 0x0003800000000000

def z32 : W := mkw 0x02c2c0a0d1c0b770 0x118380c071c0fff0

def z33 : W := mkw 0x04f7550001531800 0x3cffff0000431c00

def z34 : W := mkw 0x00c260b140000000 0x36c3e0f1f0000000

def z35 : W := mkw 0x01080048ba0422cc 0x3bb800c9ffbc03cc

def z36 : W := mkw 0x0000000000000000 0xeb44003e0063023f

def z37 : W := mkw 0x04f7dd0001fbd800 0xffffff3e01fffe3f

def z38 : W := mkw 0x0424050000130800 0x0004070000030000

def z39 : W := mkw 0x011918482a2c408c 0x083818080e3c000c

def z40 : W := mkw 0x02c260b141401530 0x0040603000401c30

def z41 : W := mkw 0x01199048388c80c8 0x10bb80c0719c01c0

def z42 : W := mkw 0x0000201100000000 0x2640603180000000

def z43 : W := mkw 0x40002b1386216e15 0x04007f018e00fc00

def z44 : W := mkw 0x98ff76ff6d5601aa 0xffffffffffff03ff

def z45 : W := mkw 0x8aeee0fdd1d6b7fa 0xffffe0fff1ffffff

def z46 : W := mkw 0x04d3dd0001e9d800 0x35c3ff0001c0fc00

def z47 : W := mkw 0x02c2e2b3d5c0b770 0x3fc7ffffffc0fff0

def z48 : W := mkw 0x88ec00ec015601aa 0x10b800c0019c01c0

def z49 : W := mkw 0x0000090000214800 0x2d447f000063fc00

def z50 : W := mkw 0x01199048ba8ca2cc 0x12bb80c9ff9c03cc

def z51 : W := mkw 0x4413ff1386a9fe15 0x0403ff018e00fc00

def z52 : W := mkw 0x50ff7fffee216e15 0x3efffffffe00fc00

def z53 : W := mkw 0x00002a1386206204 0x2f447f3f8e20e20c

def z54 : W := mkw 0x0100880092a8e244 0x000000000000e000

def z55 : W := mkw 0x02c2c0a051c09160 0x108380c0718001c0

def z56 : W := mkw 0x40000b0206214805 0xc8041f0e0e23000f

def z57 : W := mkw 0x0011100000000000 0x3cbb980000000000

def z58 : W := mkw 0x04000900003b4800 0x00000000003f0000

def z59 : W := mkw 0x100822ff6c000000 0x2e447ffffe000000

def z60 : W := mkw 0x10d376b36c000000 0x36c3fff1fe000000

def z61 : W := mkw 0x882c004c0016008a 0xc83c000e003f000f

def z62 : W := mkw 0x04ffdd4829fbd800 0x3fffffc9fffffc00

def z63 : W := mkw 0x0600890091fbff70 0x0100000001fffff0

def z64 : W := mkw 0x882c004c0016008a 0x00380000001c0000

def z65 : W := mkw 0x00e4000001520000 0x0044000000430000

def z66 : W := mkw 0x0100880092ace2cc 0x0100000001bce3cc

def z67 : W := mkw 0x0400890001fbd800 0x0100000001fffc00

def z68 : W := mkw 0x02c2c0a0d1c0b360 0x378380c1f180e3c0

def z69 : W := mkw 0x89fd98ecbbfee3ee 0xffff98ffffffe3ff

def z70 : W := mkw 0x4202eb13d6a1fe55 0xef47ff3ffe63fe3f

def z71 : W := mkw 0x0000000000000000 0x2c447f0000000000

def z72 : W := mkw 0x0000221304000000 0x2e447f3f8e000000

def z73 : W := mkw 0x50ff7fffee216e15 0xfffffffffe63fe3f

def z74 : W := mkw 0x88ec80ec91d6a3ea 0xffff80fff1ffe3ff

def z75 : W := mkw 0x44e66f1387737e15 0xef447f3f8e63fe3f

def z76 : W := mkw 0x0011980090a8e240 0x3fbb98c1f1bce3c0

def z77 : W := mkw 0x40000b0286216a05 0xef041f0f8e23e20f

def z78 : W := mkw 0x890800ecba0423ee 0xc20000fffe0003ff

def z79 : W := mkw 0x04f7d40001da9000 0x10bb8000019c0000

def z80 : W := mkw 0x04359d0000bbc800 0x3dbf9f0001bfe000

def z81 : W := mkw 0x0200800091c0b770 0x378380c1f1c0fff0

def z82 : W := mkw 0x02c2e0b1d1c0b770 0x0443e031f040fc30

def z83 : W := mkw 0x03dbd8e8fbecf3ec 0x3fbb98c9ffbce3cc

def z84 : W := mkw 0x0000a0119080a650 0x37c3e0f1f1c0fff0

def z85 : W := mkw 0x14e667b745531800 0x0044673600431c00

def z86 : W := mkw 0x8cffddec01ffd9aa 0xfffffffe01ffffff

def z87 : W := mkw 0x0413dd0000a9d800 0x3dbbff0001bcfc00

def z88 : W := mkw 0x88e400a401520122 0xc044003600430033

def z89 : W := mkw 0x011918482a2c408c 0x3ebb98c9fe3c000c

def z90 : W := mkw 0x41199b4abeadeacd 0xffbf9fcfffbfe3cf

def z91 : W := mkw 0x40000b0206214805 0xeb441f3e0e63023f

def z92 : W := mkw 0x03dbf8f9fbecf7fc 0x3ffbf8f9fffcfffc

def z93 : W := mkw 0x4100890092adeedd 0xc100000001ffffff

def z94 : W := mkw 0x0202e011d080b650 0x0403e001f000fc00

def z95 : W := mkw 0x42c2ebb3d7e1ff75 0xffc7ffffffe3ffff

def z96 : W := mkw 0x98e666b745520122 0xc044673600430033

def z97 : W := mkw 0x0011980000a8c000 0x3dbb980001bce000

def z98 : W := mkw 0x88ec00ec015601aa 0xc24400fe004303ff

def z99 : W := mkw 0x880000a400000122 0xc000003600000033

def z100 : W := mkw 0x0000000000000000 0x2e0018098e000000

def z101 : W := mkw 0x00e4000001520000 0x39fc000001ff0000

def z102 : W := mkw 0x0000221304000000 0x04007f018e000000

def z103 : W := mkw 0x50137f13ee216e15 0xef47ff3ffe63fe3f

def z104 : W := mkw 0x01119800baa8e244 0x04039801fe00e000

def z105 : W := mkw 0x120822fffc002770 0x020000fffe0003f0

def z106 : W := mkw 0x4000221386002615 0xee447f3f8e00023f

def z107 : W := mkw 0x04f7dd0001fbd800 0x14bbff00019cfc00

def z108 : W := mkw 0x42c263b345411d31 0xc044673600431c33

def z109 : W := mkw 0x12d3f6b3fdc0b770 0x37c3fff1ffc0fff0

def z110 : W := mkw 0x88000000015601aa 0xc100000001ff03ff

def z111 : W := mkw 0x40193b5bae216e15 0xfffffffffe63fe3f

def z112 : W := mkw 0x44f7ff1387fbfe15 0xffffff3f8ffffe3f

def z113 : W := mkw 0x4400ab1387fbfe15 0xef447f3f8ffffe3f

def z114 : W := mkw 0x01199948baadeacc 0x3fffffc9ffffffcc

def z115 : W := mkw 0x98ff76ff6d5601aa 0x3effffffff9c01c0

def z116 : W := mkw 0x0019325b2c000000 0x3efffffffe000000

def z117 : W := mkw 0x4400890083fbfe15 0xc100000001fffe3f

def z118 : W := mkw 0x50ff76ffee002615 0xfefffffffe00023f

def z119 : W := mkw 0x41199948baadeedd 0xffbb98c9ffffffff

def z120 : W := mkw 0x00ec00ec00000000 0x3afc00fe00000000

def z121 : W := mkw 0x0002601140000000 0x0403e001f0000000

def z122 : W := mkw 0x00fd10ec28000000 0x3eff98fffe000000

def z123 : W := mkw 0x02c2e0b1d080b650 0x36c3e0f1f000fc00

def z124 : W := mkw 0x8aee60fd415615ba 0xfbfc60fe01ff1fff

def z125 : W := mkw 0x12e6e6b7d5c0b770 0x37c7e7f7f1c0fff0

def z126 : W := mkw 0x4000231304010c11 0xeb44673e00631e3f

def z127 : W := mkw 0x01191848ba2c62cc 0x0a3818c9fe3c03cc

def z128 : W := mkw 0x020020b1d0002770 0x020000f1f00003f0

def z129 : W := mkw 0x4000221386002615 0xc200003f8e00023f

def z130 : W := mkw 0x4000090082216e15 0xef0018098e63fe3f

def z131 : W := mkw 0x40000b0286216e15 0xc9041f0e0e63fe3f

def z132 : W := mkw 0x020080009080b650 0x000000000000fc00

def z133 : W := mkw 0x04f7fd1181fbfe10 0x3fffff3181fffe30

def z134 : W := mkw 0x0411990001fbd800 0x3dbb980001fffc00

def z135 : W := mkw 0x880800ec000401aa 0xc20000fe000003ff

def z136 : W := mkw 0x98ff76ff6c0401aa 0xfefffffffe0003ff

def z137 : W := mkw 0x882c00ec001601aa 0xca3c00fe003f03ff

def z138 : W := mkw 0xccffffff87ffffbf 0xffffffff8fffffff

def z139 : W := mkw 0x0000000000000000 0x2a44003e00000000

def z140 : W := mkw 0x10ee66ff44000000 0x3afc67fe00000000

def z141 : W := mkw 0x0002c00000809000 0x0403e0000000fc00

def z142 : W := mkw 0x0200800091c0b770 0x0100000001c0fff0

def z143 : W := mkw 0x101116022c000000 0x00001f000e000000

def z144 : W := mkw 0x88e40000015601aa 0xf9fc000001ff03ff

def z145 : W := mkw 0x0008004800040088 0xfbfc00fe01ff03ff

def z146 : W := mkw 0x50ff77ff6c010c11 0xfefffffffe431c33

def z147 : W := mkw 0x00c2c0a001c09120 0x37c3e0f001c0fff0

def z148 : W := mkw 0x02c2e0b1d1c0b770 0xffc7e0fff1e3ffff

def z149 : W := mkw 0x053d1d482a3f488c 0x083c1f080e3f000c

def z150 : W := mkw 0x11fffefffeace2cc 0x3fffffffffbce3cc

def z151 : W := mkw 0x12fff4fdf9c0b770 0x37fbe0f1f1c0fff0

def z152 : W := mkw 0x12fff6fffdc0b770 0x3fffffffffc0fff0

def z153 : W := mkw 0x50ff7fff6e214805 0xfefffffffe23000f

def z154 : W := mkw 0x00c2e0b141c09000 0x37c3e0f1f1c0fc00

def z155 : W := mkw 0x01199848baace2cc 0x060398c9fe00e3cc

def z156 : W := mkw 0x880000000016008a 0xc0000000003f000f

def z157 : W := mkw 0x04f7dda001fbd920 0x3ffffff001fffff0

def z158 : W := mkw 0x0000090000214800 0x010000000063fc00

def z159 : W := mkw 0x00e4000001520000 0xfbfc003e01ff023f

def z160 : W := mkw 0x051bdd48baadfacc 0x3fbbffc9ffbcffcc

def z161 : W := mkw 0x0000000000000000 0x0000000000000000

def z162 : W := mkw 0x00f5980001fac000 0x3dff980001ffe000

def z163 : W := mkw 0x101b765b6c000000 0x3ebbffc9fe000000

def z164 : W := mkw 0x00c000a001400120 0x33c000f001c003f0

def z165 : W := mkw 0x00f7540000000000 0x3cffff0000000000

def z166 : W := mkw 0x0013540000000000 0x0403ff0000000000

def z167 : W := mkw 0x893d184c2a3e408e 0xc83c180e0e3f000f

def z168 : W := mkw 0x880800ec015601aa 0xc30000fe01ff03ff

def z169 : W := mkw 0x100822ff6c000000 0x020000fffe000000

def z170 : W := mkw 0x10f776136c000000 0x3cffff01fe000000

def z171 : W := mkw 0x0000000000000000 0xc10000000063023f

def z172 : W := mkw 0x12ff76ff6d401530 0x3efffffffe401c30

def z173 : W := mkw 0x01199848baace2cc 0xffff98ffffffe3ff

def z174 : W := mkw 0x03199848bbecf7fc 0x3fbb98c9fffcfffc

def z175 : W := mkw 0x06e665b141531d30 0x0044673000431c30

def z176 : W := mkw 0x04f75d00017b5800 0x087c7f00007f1c00

def z177 : W := mkw 0x44f7ff1305fbdc11 0xfdffff3601fffc33

def z178 : W := mkw 0x14ffffff6dfbd800 0x3ffffffffffffc00

def z179 : W := mkw 0x88000000015601aa 0x00000000019c01c0

def z180 : W := mkw 0x04e6c50001d39800 0x35c7e70001c3fc00

def z181 : W := mkw 0x4000231304010c11 0xee447f3f8e431c33

def z182 : W := mkw 0x40002b1386216e15 0x27407f318e40fe30

def z183 : W := mkw 0x9cffffff6dffd9aa 0xffffffffffffffff

def z184 : W := mkw 0x44f7ff1387fbfe15 0x3dffff018ffffc00

def z185 : W := mkw 0x05ffd44839de90c8 0x10bb80c0719c01c0

def z186 : W := mkw 0x101932ff6c000000 0x3ebb98fffe000000

def z187 : W := mkw 0x98ff76ff6d520122 0xfefffffffe430033

def z188 : W := mkw 0x01dbf8f9faace2cc 0x3ffbf8f9ffbce3cc

def z189 : W := mkw 0x0000000001520000 0x0100000001ff0000

def z190 : W := mkw 0x04351d00003b4800 0x083c1f00003f0000

def z191 : W := mkw 0x8aeec0ec51d691ea 0x10bb80c0719c01c0

def z192 : W := mkw 0x42c2e2b3d7c0b775 0xf7c3e0ffffc0ffff

def z193 : W := mkw 0x00f7540001520000 0x3dffff0001ff0000

def z194 : W := mkw 0x05f7dd0093fffacc 0x3dffff0001ffffcc

def z195 : W := mkw 0x0202e0b1d080b770 0x0603e0f1f000fff0

def z196 : W := mkw 0x101376136c000000 0x2e47ff3ffe000000

def z197 : W := mkw 0x00c2c00001c09000 0x35c3e00001c0fc00

def z198 : W := mkw 0x89fd18ec2b7e41ae 0xfbfc18fe0fff03ff

def z199 : W := mkw 0x4000231304010c11 0xc044673600431c33

def z200 : W := mkw 0x0108884892ace2cc 0x3bb800c801bce3cc

def z201 : W := mkw 0x8824000400120002 0xc004000600030003

def z202 : W := mkw 0x0202601140001410 0x0000600000001c00

def z203 : W := mkw 0x06e6e5b1d1d3bf70 0x37c7e7f1f1c3fff0

def z204 : W := mkw 0x00e400a400000000 0x0044003600000000

def z205 : W := mkw 0x0000000000000000 0x338000c0018003c0

def z206 : W := mkw 0x0000090000214800 0x04007f000000fc00

def z207 : W := mkw 0x00191848aa206204 0x3fbb98c9fe20e20c

def z208 : W := mkw 0xc82c0b4e0637488f 0xc83c1f0e0e3f000f

def z209 : W := mkw 0x00e400a001520120 0x3bfc00f001ff03f0

def z210 : W := mkw 0x14ffdf4e2dfbd800 0x3dffff0e0ffffc00

def z211 : W := mkw 0x01199848baace2cc 0x14bb98c1ff9ce1c0

def z212 : W := mkw 0x04351400001a0000 0x00380000001c0000

def z213 : W := mkw 0x50137f13ee216e15 0x0403ff01fe00fc00

def z214 : W := mkw 0x06f7fd11d1fbfe50 0x3dffff01f1fffc00

def z215 : W := mkw 0x4111bb13bea9ee55 0x0403ff01fe00fc00

def z216 : W := mkw 0x0202c00050809040 0x0003800070000000

def z217 : W := mkw 0x00c2c00091c0b240 0x37c3e0c1f1c0ffc0

def z218 : W := mkw 0x00c000a000000000 0x32c000f000000000

def z219 : W := mkw 0x000080009080a240 0x04038001f000e000

def z220 : W := mkw 0x02c2e0b151c09570 0x10c3e0f071c01df0

def z221 : W := mkw 0x10ff7effee206204 0x3ffffffffe20e20c

def z222 : W := mkw 0x00c080a091c0a360 0x37c380f1f1c0e3f0

def z223 : W := mkw 0x00c262b344000000 0x3ec7fffffe000000

def z224 : W := mkw 0x11ffd4ec788c80c8 0x10bb80c0719c01c0

def z225 : W := mkw 0x99fffefffffee3ee 0xffffffffffffe3ff

def z226 : W := mkw 0xc8ec0bee077749af 0xfbfc1ffe0fff03ff

def z227 : W := mkw 0x8cffd4ec01de91aa 0xfbff80fe01ff03ff

def z228 : W := mkw 0x89ec00ecbb5623ee 0xfbfc00ffffff03ff

def z229 : W := mkw 0x88ec08ec837663ae 0xfffc18ff8fffe3ff

def z230 : W := mkw 0x06f7dda051fbd960 0x3dffffc071fffdc0

def z231 : W := mkw 0x41193b5bae2d6e9d 0xef7c7f3f8e7ffe3f

def z232 : W := mkw 0x04ffdd4801ffd888 0x3fffffc801ffffcc

def z233 : W := mkw 0x88ee60fd415601aa 0xffffe0fff1ff03ff

def z234 : W := mkw 0x98ff54ec695601aa 0x10bb80c0719c01c0

def z235 : W := mkw 0x0011180000284000 0x08381800003c0000

def z236 : W := mkw 0x0011900000888000 0x10bb8000019c0000

def z237 : W := mkw 0x41082b5bbe256edd 0xef447ffffe63ffff

def z238 : W := mkw 0x103d164e2c000000 0x083c1f0e0e000000

def z239 : W := mkw 0x04359d0001fbd800 0x093c1f0001fffc00

def z240 : W := mkw 0x0111900038888040 0x0003800070000000

def z241 : W := mkw 0x42c2ebb3d7e1ff75 0x37c3fff1ffc0fff0

def z242 : W := mkw 0x1024060604000000 0x0004070600000000

def z243 : W := mkw 0x0000090082216a04 0x2f447f098e63fe0c

def z244 : W := mkw 0x9afff6fffdd6b7fa 0xffffffffffffffff

def z245 : W := mkw 0x88e400a4015601aa 0xc144003601ff03ff

def z246 : W := mkw 0x0000800001c09000 0x0100000001c0fc00

def z247 : W := mkw 0x00f7d40001c09000 0x3dffff0001c0fc00

def z248 : W := mkw 0x00c260b141400120 0x37c3e0f1f1c003f0

def z249 : W := mkw 0xc80822ff860427bf 0xc20000ff8e0003ff

def z250 : W := mkw 0x04e6440001521000 0x0000000000000000

def z251 : W := mkw 0x40002a1386206615 0xef00183f8e20e23f

def z252 : W := mkw 0x52ffffffffe1ff75 0xffffffffffe3ffff

def z253 : W := mkw 0x0000000000000000 0xc200003e0000023f

def z254 : W := mkw 0x01191048280c0088 0x00380000001c0000

def z255 : W := mkw 0x88ec00ec015601aa 0xd8bc00ce01bf01cf

def z256 : W := mkw 0x01199048388c80c8 0x3ebb98c9ff9c01c0

def z257 : W := mkw 0x4000231384012e11 0xe74467378043fe33

def z258 : W := mkw 0x88fd98ec01fec1aa 0xffff98fe01ffe3ff

def z259 : W := mkw 0x0000080082206204 0x010000000020e20c

def z260 : W := mkw 0x44f7df0207fbd805 0xfdffff0e0ffffc0f

def z261 : W := mkw 0xc8ec2bff87776fbf 0xfffc7fff8fffffff

def z262 : W := mkw 0x0000221304000000 0x0044673600000000

def z263 : W := mkw 0x04f7dd0001fbd800 0x18bf9f0001bf0000

def z264 : W := mkw 0x02c2e0b1d1c0b770 0x0140603001c0fff0

def z265 : W := mkw 0x0000880092a0e244 0x3f8398c9ffa0e3cc

def z266 : W := mkw 0x0500890093fffacc 0x0100000001ffffcc

def z267 : W := mkw 0x10ff76ff6c000000 0xfffffffffe63023f

def z268 : W := mkw 0x11ff7eff6e2c408c 0x3efffffffe3c000c

def z269 : W := mkw 0x50e66fb7c6216e15 0xef447f3f8e63fe3f

def z270 : W := mkw 0x4108225bbe0426dd 0xc20000fffe0003ff

def z271 : W := mkw 0xc8e42bb787736f37 0xef447f3f8e63fe3f

def z272 : W := mkw 0x42c2e9b1d3e1ff75 0xf7c3e0f1f1e3ffff

def z273 : W := mkw 0xc8ec09ec83776fbf 0xfbfc00fe01ffffff

def z274 : W := mkw 0x0300880093ecf7fc 0x0100000001fcfffc

def z275 : W := mkw 0x1002661344000000 0x0000670000000000

def z276 : W := mkw 0x00e4000000000000 0x38fc000000000000

def z277 : W := mkw 0x88ec00ec01520122 0xfafc00fe00430033

def z278 : W := mkw 0x8ae6e0b5d1d2b772 0xf7c7e0f7f1c3fff3

def z279 : W := mkw 0x14ff7fff6c3b4800 0x3efffffffe3f0000

def z280 : W := mkw 0x000808488224628c 0x3fb818c98fbce3cc

def z281 : W := mkw 0x04e6450001531800 0x0044670000431c00

def z282 : W := mkw 0x04f7dc0001fad000 0x3dbb980001bce000

def z283 : W := mkw 0x0000221304000000 0x0200003f8e000000

def z284 : W := mkw 0x10ff7fff6c214800 0x3ffffffffe63fc00

def z285 : W := mkw 0x00ec00ec00000000 0xfbfc00fe0063023f

def z286 : W := mkw 0x4000090082216e15 0xeb44003e0063fe3f

def z287 : W := mkw 0x04f7dd0083fbfa04 0x3fffff098ffffe0c

def z288 : W := mkw 0x01088048ba84a2cc 0x378380c9ff80e3cc

def z289 : W := mkw 0x00f7761304000000 0x3effff3f8e000000

def z290 : W := mkw 0x01080848ba2462cc 0x2f0018c9fe20e3cc

def z291 : W := mkw 0x1013540068000000 0x0003800070000000

def z292 : W := mkw 0x0000201100000410 0x0040603000401c30

def z293 : W := mkw 0x04e6cd0001fbd800 0x0144670001fffc00

def z294 : W := mkw 0x04f7d50001db9800 0x10ffe70001df1c00

def z295 : W := mkw 0x12ffd4ec79c09160 0x10bb80c0718001c0

def z296 : W := mkw 0x88ec09ec017749aa 0xfffc7ffe01ffffff

def z297 : W := mkw 0x40c2eb1387e1fe15 0xffc7ff3f8fe3fe3f

def z298 : W := mkw 0x41191b4a2e2d488d 0xc83c1f0e0e3f000f

def z299 : W := mkw 0x503d1f4e2e214805 0xc83c1f0e0e23000f

def z300 : W := mkw 0x0011990000a9c800 0x3dffff0001fffc00

def z301 : W := mkw 0x00ec00ec01520000 0x3bfc00fe01ff0000

def z302 : W := mkw 0x45ffff5bbffffedd 0xffffffffffffffff

def z303 : W := mkw 0x0000080082206204 0x2f0018098e20e20c

def z304 : W := mkw 0x00c2c00001c09000 0x1083800001800000

def z305 : W := mkw 0x0000020204000000 0x08041f0e0e000000

def z306 : W := mkw 0x103d365f2c000000 0x2e7c7f3f8e000000

def z307 : W := mkw 0x011918482a2c408c 0x3bb818c80fbc03cc

def z308 : W := mkw 0x4413ff1386a9fe15 0xef47ff3f8e63fe3f

def z309 : W := mkw 0x88fd10ec295601aa 0xffff98ffffff03ff

def z310 : W := mkw 0x8efffdfdd1fffffa 0xfffffffff1ffffff

def z311 : W := mkw 0x10ca62ff6c000000 0x36c3e0fffe000000

def z312 : W := mkw 0x04f7d40001da9000 0x35fbe00001dcfc00

def z313 : W := mkw 0x01fd9848bbfee2cc 0x3fff98c9ffffe3cc

def z314 : W := mkw 0x4000231386012e15 0xc244673f8e431e3f

def z315 : W := mkw 0x0313f811faa8f654 0x0403f801fe00fc00

def z316 : W := mkw 0x0402450000011800 0x0000670000001c00

def z317 : W := mkw 0x882c004c0016008a 0xeb7c003e007f023f

def z318 : W := mkw 0x40000b0206214805 0x00001f000e000000

def z319 : W := mkw 0x02c2e0b1d1c0b770 0x1483e0c1f180fdc0

def z320 : W := mkw 0x04351d00003b4800 0x2d7c7f00007ffc00

def z321 : W := mkw 0x44f7dd0083fbfe15 0xfdffff0001fffe3f

def z322 : W := mkw 0x0000000000000000 0x2b0000080020020c

def z323 : W := mkw 0x40082b5b86256e9d 0xfffc7fff8fffffff

def z324 : W := mkw 0xd8ff7fffef776fbf 0xffffffffffffffff

def z325 : W := mkw 0x01008000108c80c8 0x00000000019c01c0

def z326 : W := mkw 0x44353f13863b6e15 0xef7c7f3f8e7ffe3f

def z327 : W := mkw 0x01199848baace2cc 0x0c3b9809fe3ce00c

def z328 : W := mkw 0x02c2c0a051c09160 0x35c3e0c071c0fdc0

def z329 : W := mkw 0x0119ba5bbeace2cc 0x3fffffffffbce3cc

def z330 : W := mkw 0x8808004c0004008a 0xc000000e0000000f

def z331 : W := mkw 0x8cffdd4c01ffd88a 0xfdffff0e01fffc0f

def z332 : W := mkw 0x8cec89ec01ffd9aa 0xfbfc00fe01ffffff

def z333 : W := mkw 0x10fffeff6ca8c000 0x3fffffffffbce000

def z334 : W := mkw 0x88c000a0015601aa 0xf3c000f001ff03ff

def z335 : W := mkw 0x0019104828040088 0x3fbb98c9ffbc03cc

def z336 : W := mkw 0x10f776b76c000000 0x0447ff37fe000000

def z337 : W := mkw 0x04f7dd0000a9d800 0x3cffff000000fc00

def z338 : W := mkw 0x1413ff136ca9d800 0x0403ff01fe00fc00

def z339 : W := mkw 0x103d164e2c000000 0x3ebf9fcffe000000

def z340 : W := mkw 0x4000231304010c11 0x0000670000001c00

def z341 : W := mkw 0x0000000001400120 0x0100000001c003f0

def z342 : W := mkw 0x980822ff6c0401aa 0xc20000fffe0003ff

def z343 : W := mkw 0x04f7dd0091fbfa40 0x3fffffc1f1ffffc0

def z344 : W := mkw 0x0000090000214800 0x08041f0000230000

def z345 : W := mkw 0x40002b1306214805 0xee447f3f8e23000f

def z346 : W := mkw 0x0000000000000000 0xc804000e0023000f

def z347 : W := mkw 0x00c000a001400120 0xfbc400fe01e303ff

def z348 : W := mkw 0x00ec22ff04000000 0x3efc7fff8e000000

def z349 : W := mkw 0x020020b140000530 0x0000003000000030

def z350 : W := mkw 0x0613fd11d0a9fe50 0x0403ff01f000fc00

def z351 : W := mkw 0x05ffdc48bbfef2cc 0x3fbb98c9ffbce3cc

def z352 : W := mkw 0x00c000a001400120 0x0040003000400030

def z353 : W := mkw 0x42c2e3b3d5c1bf71 0xf7c7e7f7f1c3fff3

def z354 : W := mkw 0x10ff54ec68000000 0x3ebb98c9fe000000

def z355 : W := mkw 0x10ff56ee6c000000 0x18bf9fce7e000000

def z356 : W := mkw 0x04f51d00017b4800 0x39fc1f0001ff0000

def z357 : W := mkw 0x89fd98ecbbfee3ee 0x3fbb98c9ffbce3cc

def z358 : W := mkw 0x103f765f6c000000 0x0c3fff0ffe000000

def z359 : W := mkw 0x02c2e011d1c0b650 0x35c3e001f1c0fc00

def z360 : W := mkw 0x0000000000000000 0x39b8000001bc0000

def z361 : W := mkw 0x0000080082206204 0xef44183f8e63e23f

def z362 : W := mkw 0x00ee60fd40000000 0x3effe0fff0000000

def z363 : W := mkw 0x88e400a401520122 0xf3c400f601c303f3

def z364 : W := mkw 0x00c2e01181c0b610 0x37c3e03181c0fe30

def z365 : W := mkw 0xc8e423b705530d33 0xc044673600431c33

def z366 : W := mkw 0x42c26bb3c7617f35 0xef447f3f8e63fe3f

def z367 : W := mkw 0xc8ec22ff875627bf 0xfbfc00ff8fff03ff

def z368 : W := mkw 0x06d3fdb1d1e9ff70 0x37c3fff1f1c0fff0

def z369 : W := mkw 0x88e400a401520122 0x0000000000000000

def z370 : W := mkw 0x893d984cbabee2ce 0xffbf98cfffbfe3cf

def z371 : W := mkw 0x0400890000a9d800 0x000000000000fc00

def z372 : W := mkw 0x06f7f4b1d1dab770 0x37fbe0f1f1dcfff0

def z373 : W := mkw 0x8ce645a401531922 0xc044673600431c33

def z374 : W := mkw 0x01dbd848bbecf2cc 0x3ffbf8c9fffcffcc

def z375 : W := mkw 0x06f7dd0091fbff70 0x3dffff0001fffff0

def z376 : W := mkw 0x88ff54ec015601aa 0xfffffffe01ff03ff

def z377 : W := mkw 0x10ec22ff6c000000 0x3afc00fffe000000

def z378 : W := mkw 0x0000800000808000 0x358380000180e000

def z379 : W := mkw 0x0000080000204000 0x2d0018000020e000

def z380 : W := mkw 0x1113fe13fea8e244 0x0403ff01fe00e000

def z381 : W := mkw 0x020000a050000160 0x000000c0700001c0

def z382 : W := mkw 0x0200a01191c0b770 0x2740603181c0fff0

def z383 : W := mkw 0x880800ec000401aa 0x000000c0000001c0

def z384 : W := mkw 0x4000030204010801 0xc004070600030003

def z385 : W := mkw 0x02002011d0002650 0x00000001f0000000

def z386 : W := mkw 0x0024000000120000 0x083c0000003f0000

def z387 : W := mkw 0x000800ec00000000 0x020000fe00000000

def z388 : W := mkw 0x88ec22ff055601aa 0xfffc7fff8fff03ff

def z389 : W := mkw 0x113d1e4e2e2c408c 0x083c1f0e0e3c000c

def z390 : W := mkw 0x00ff54ec00000000 0x3efffffe00000000

def z391 : W := mkw 0x88000000015601aa 0xeb44003e01ff03ff

def z392 : W := mkw 0x8800000001520122 0xc000000000430033

def z393 : W := mkw 0x00e4000001520000 0x10b80000019c0000

def z394 : W := mkw 0x04f7dd0001fbd800 0x0447ff000043fc00

def z395 : W := mkw 0x4200ab1397e1ff75 0xef447f3f8fe3ffff

def z396 : W := mkw 0x143d1f4e2c3b4800 0x083c1f0e0e3f0000

def z397 : W := mkw 0x01199848baace2cc 0x11bb80c071bce3cc

def z398 : W := mkw 0x0000291180216e10 0x2f447f318063fe30

def z399 : W := mkw 0x4200890093e1ff75 0xc100000001e3ffff

def z400 : W := mkw 0x000080009080a240 0x010000000180e3c0

def z401 : W := mkw 0x100022b744000000 0x0000003600000000

def z402 : W := mkw 0x88e400a401520122 0xf9fc003601ff0033

def z403 : W := mkw 0x8a0820fdd00427fa 0xc20000fff00003ff

def z404 : W := mkw 0x0000201180002610 0xef44603f8063fe3f

def z405 : W := mkw 0x0413dd0001fbd800 0x0503ff0001fffc00

def z406 : W := mkw 0x8ac2e0b1d1d6b7fa 0xf7c3e0f1f1ffffff

def z407 : W := mkw 0x4000221386002615 0xe740603f8e40fe3f

def z408 : W := mkw 0x00ec00ec00040088 0x3bfc00fe01bc03cc

def z409 : W := mkw 0x05199948bbfffacc 0x3fbb98c9ffffffcc

def z410 : W := mkw 0x010800482a04008c 0x000000080e00000c

def z411 : W := mkw 0x0000010000010800 0x0044670000431c00

def z412 : W := mkw 0x88ec004c0156008a 0xf9fc000e01ff000f

def z413 : W := mkw 0x8bfff8fdfbfef7fe 0xfffff8ffffffffff

def z414 : W := mkw 0x4111bb13bea9ee55 0xef47ff3ffe63fe3f

def z415 : W := mkw 0x01fd98ecbaace2cc 0x3fff98ffffbce3cc

def z416 : W := mkw 0x01088848baace2cc 0x030000c9ffbce3cc

def z417 : W := mkw 0xc8ec23ff05570dbb 0xfbfc67fe01ff1fff

def z418 : W := mkw 0x88ec20fd815627ba 0xfffc60ff81ffffff

def z419 : W := mkw 0x88eec0ec01d691aa 0xffffe0fe01ffffff

def z420 : W := mkw 0x40002b1386216e15 0xc300003f8e63fe3f

def z421 : W := mkw 0x10ff76ff6d520000 0x3fffffffffff0000

def z422 : W := mkw 0x10ff76ff6c000000 0x087c7f3e0e000000

def z423 : W := mkw 0x8cee45ec015719aa 0xfbfc67fe01ff1fff

def z424 : W := mkw 0x0011980000a8c000 0x040398000000e000

def z425 : W := mkw 0x04f7d40001da9000 0x39ff800001ff0000

def z426 : W := mkw 0x89fd90ec39de81ea 0x10bb80c0719c01c0

def z427 : W := mkw 0x002c004c00000000 0x083c000e00000000

def z428 : W := mkw 0x14ffffff6ca9d800 0x3efffffffe00fc00

def z429 : W := mkw 0x00ec00ec01400120 0x3bfc00fe01c003f0

def z430 : W := mkw 0x10fd16ee2c000000 0x3afc1ffe0e000000

def z431 : W := mkw 0x02c240a041401120 0x0000000000000000

def z432 : W := mkw 0x88ec00ec015601aa 0x33f800f001dc03f0

def z433 : W := mkw 0x00f7540000000000 0x10bb800000000000

def z434 : W := mkw 0xcaeeebffd7f7ffff 0xffffffffffffffff

def z435 : W := mkw 0x07fffdf9fbfffffc 0x3ffffff9fffffffc

def z436 : W := mkw 0x00e6440000000000 0x0044670000000000

def z437 : W := mkw 0x113d9e4ebeace2cc 0x3fbf9fcfffbce3cc

def z438 : W := mkw 0x0119b859baace6dc 0x3ffbf8f9fffcfffc

def z439 : W := mkw 0x10ff76ff6c000000 0x14bbffc1fe000000

def z440 : W := mkw 0x10fff6fffc80a240 0x3fffffffff80e3c0

def z441 : W := mkw 0x0008004800000000 0x3ab800c800000000

def z442 : W := mkw 0x51fffffffeadeedd 0xffffffffffffffff

def z443 : W := mkw 0x111bfe5bfeace2cc 0x3fbbffc9ffbce3cc

def z444 : W := mkw 0x88ec00ec015601aa 0xd0fc00f601df01f3

def z445 : W := mkw 0x88ec00ec000401aa 0xfafc00fe000003ff

def z446 : W := mkw 0x8cffddec01ffd9aa 0x3dffffc001fffdc0

def z447 : W := mkw 0x100800ec68000000 0x000000c070000000

def z448 : W := mkw 0x02c2e9b1d1e1ff70 0x3fc7fff1f1e3fff0

def z449 : W := mkw 0x8900880093fee3ee 0xc100000001ffe3ff

def z450 : W := mkw 0x101b76ff6c000000 0x0603fffffe000000

def z451 : W := mkw 0x00ff544828000000 0x3effffc9fe000000

def z452 : W := mkw 0x10ff76ff6c000000 0x10ffe7f670000000

def z453 : W := mkw 0x10ff74fd68000000 0x36fbe0f1f0000000

def z454 : W := mkw 0x40f77f1386216e15 0xffffff3f8e63fe3f

def z455 : W := mkw 0x88ec00ec015601aa 0x39fc00c001ff01c0

def z456 : W := mkw 0x4000090082216e15 0x000000000000fc00

def z457 : W := mkw 0x05ffdd482bffd88c 0x3dffff080ffffc0c

def z458 : W := mkw 0x02c260b1d1403770 0x024060f1f0401ff0

def z459 : W := mkw 0x011998482aacc08c 0x3dbb98080fbce00c

def z460 : W := mkw 0x000000a000000120 0x020000f0000003f0

def z461 : W := mkw 0x40c26bb3c6216e15 0xffc7fffffe63fe3f

def z462 : W := mkw 0x01119800baa8e244 0x378398c1ff80e3c0

def z463 : W := mkw 0x000020b140000000 0x020000f1f0000000

def z464 : W := mkw 0x14ffddec69fbd800 0x3dffffc071fffc00

def z465 : W := mkw 0x0000000000040088 0x0100000001bc03cc

def z466 : W := mkw 0x00f774b140000000 0x3efffff1f0000000

def z467 : W := mkw 0x88c800ec014401aa 0xf3c000fe01c003ff

def z468 : W := mkw 0x0437dd0000bbd800 0x0c3fff00003ffc00

def z469 : W := mkw 0x0400890001fbd800 0x2d447f0001fffc00

def z470 : W := mkw 0x8a00800091d6b7fa 0xc100000001ffffff

def z471 : W := mkw 0x15fffffffffffacc 0x3fffffffffffffcc

def z472 : W := mkw 0x40e42b1387736e15 0xfffc7f3f8ffffe3f

def z473 : W := mkw 0x100022136c000000 0x00000001fe000000

def z474 : W := mkw 0x14ffd4ec69da9000 0x10bb80c0719c0000

def z475 : W := mkw 0x020020b1d0002770 0x274060f1f040fff0

def z476 : W := mkw 0x4011bb1386a9ee15 0xffffff3f8ffffe3f

def z477 : W := mkw 0x00ec004801560088 0x3bfc00c801ff03cc

def z478 : W := mkw 0x02c2e0b141c09530 0x35c3e03001c0fc30

def z479 : W := mkw 0x00c2e0b1d080a240 0x37c3e0f1f180e3c0

def z480 : W := mkw 0x1008024e2c000000 0x0000000e0e000000

def z481 : W := mkw 0x4000ab1396a1ee55 0xffc7ffffffe3ffff

def z482 : W := mkw 0x40ec2bff86216e15 0xfffc7fff8e63fe3f

def z483 : W := mkw 0x0000000080002200 0x270000018000e200

def z484 : W := mkw 0x11fff6ff7c8c80c8 0x3effffffff9c01c0

def z485 : W := mkw 0x00ec00ec00000000 0x10b800c000000000

def z486 : W := mkw 0x40002b1304214c11 0xed447f360063fc33

def z487 : W := mkw 0x880800ec000401aa 0xfbb800fe01bc03ff

def z488 : W := mkw 0x8aeee0fdd1d6b7fa 0x37fbe0f1f1dcfff0

def z489 : W := mkw 0x10ee66ff6c000000 0x024467fffe000000

def z490 : W := mkw 0x983d164e2c16008a 0xc83c1f0e0e3f000f

def z491 : W := mkw 0x14f7ff136dfbd800 0x3dffff01fffffc00

def z492 : W := mkw 0x03dbd0e879cc91e8 0x10bb80c0719c01c0

def z493 : W := mkw 0x0000880000a8c000 0x0100000001bce000

def z494 : W := mkw 0x40000b0206214805 0xed447f0e0e63fc0f

def z495 : W := mkw 0x02c080a091c0b770 0x33c000f001c0fff0

def z496 : W := mkw 0x00f7dc0000a8c000 0x3dffff0001bce000

def z497 : W := mkw 0x8aec20fdd15627fa 0xfbfc00fff1ff03ff

def z498 : W := mkw 0x00002b1304214800 0x2f447f3f8e63fc00

def z499 : W := mkw 0x891998ecbaace3ee 0xffbb98ffffbce3ff

def z500 : W := mkw 0x0202e011d080b650 0x2743e031f040fe30

def z501 : W := mkw 0x01d998e8bbece3ec 0x3ffb98f9fffce3fc

def z502 : W := mkw 0xc82c2b5f86376e9f 0xef7c7f3f8e7ffe3f

def z503 : W := mkw 0x0000000082002204 0x020000098e00020c

def z504 : W := mkw 0x8aeec0ec51d691ea 0xfbff80fe71ff03ff

def z505 : W := mkw 0x4000221304000411 0xc000003600000033

def z506 : W := mkw 0x02c260b141401530 0x36c3e0f1f0401c30

def z507 : W := mkw 0x00199048b880a240 0x3fbb98c9ff80e3c0

def z508 : W := mkw 0x05ffdd4839ffd8c8 0x3dffffc071fffdc0

def z509 : W := mkw 0x4000090082216e15 0xed447f000063fe3f

def z510 : W := mkw 0x4000020206000005 0xc000000e0e00000f

def z511 : W := mkw 0x02c2c00091c0b770 0x35c3e00001c0fff0

def z512 : W := mkw 0x0000000000000000 0x368380c1f0000000

def z513 : W := mkw 0x00c2c90001e1d800 0x3dc7ff0001e3fc00

def z514 : W := mkw 0x0000221384002610 0x2f447f3f8e40fe30

def z515 : W := mkw 0x4000000082002615 0xc00000000000023f

def z516 : W := mkw 0x0019104828000000 0x10bb80c070000000

def z517 : W := mkw 0x40002b1386216e15 0xcc047f0f8e23fc0f

def z518 : W := mkw 0x12ff76fffc002770 0x3efffffffe0003f0

def z519 : W := mkw 0x02e6e0b1d1d2b770 0x3fffe0f1f1fffff0

def z520 : W := mkw 0x04f7ff1305fbd800 0x3fffff3f8ffffc00

def z521 : W := mkw 0xc800090083776fbf 0xc100000001ffffff

def z522 : W := mkw 0x00c2400001401000 0x0040600000401c00

def z523 : W := mkw 0x03d3f8b1fbe8f774 0x37c3f8f1ffc0fff0

def z524 : W := mkw 0x0202e011d080b650 0x3783e0c1f180ffc0

def z525 : W := mkw 0x40002b1306214c15 0xc8447f3e0e631c3f

def z526 : W := mkw 0x43dbfbfbffedfffd 0xffffffffffffffff

def z527 : W := mkw 0x02c260b1d0002770 0x36c3e0f1f00003f0

def z528 : W := mkw 0x030820f9fa0427fc 0x020000f9fe0003fc

def z529 : W := mkw 0x00c240a040000000 0x108380c070000000

def z530 : W := mkw 0x10e644a440000000 0x0000000000000000

def z531 : W := mkw 0x02c2e8b1d3e0f774 0x3fc3f8f9ffe0fffc

def z532 : W := mkw 0x0200000090002770 0x00000000000003f0

def z533 : W := mkw 0x0100880092ace2cc 0x378380c1f1bce3cc

def z534 : W := mkw 0x0035140000000000 0x083c1f0000000000

def z535 : W := mkw 0x88ec00ec0016008a 0xfafc00fe003f000f

def z536 : W := mkw 0x12fff6ff7dc09160 0x3effffffff8001c0

def z537 : W := mkw 0x98ff54ec695601aa 0xfbff80fe71ff03ff

def z538 : W := mkw 0x01000000ba002244 0x00000001fe000000

def z539 : W := mkw 0x00c000a001400120 0x108000c0018001c0

def z540 : W := mkw 0x44e6671305531c11 0xc044673600431c33

def z541 : W := mkw 0x4000221386002615 0xeb44003f8e63023f

def z542 : W := mkw 0x10ff54ec68000000 0x3aff80fe70000000

def z543 : W := mkw 0x0000080002204004 0x080018080e20000c

def z544 : W := mkw 0x0008004828000000 0x020000c9fe000000

def z545 : W := mkw 0x01000000920422cc 0x00000000000003cc

def z546 : W := mkw 0x88e400a401520122 0xeb44003e0063023f

def z547 : W := mkw 0x103d36ff6c000000 0x0a3c1ffffe000000

def z548 : W := mkw 0x98ec22ff6d5601aa 0xfbfc00ffffff03ff

def z549 : W := mkw 0x05f7dd00bbfbfa44 0x3dffff01fffffc00

def z550 : W := mkw 0x4119ba5bbeace6dd 0xffbb98ffffbce3ff

def z551 : W := mkw 0x882c004c0016008a 0xfbbc00ce01bf03cf

def z552 : W := mkw 0x0000080082206204 0x040018018e00e000

def z553 : W := mkw 0x42002bb3d6216f75 0xef447ffffe63ffff

def z554 : W := mkw 0x10ff76ffec002610 0x3ffffffffe40fe30

def z555 : W := mkw 0x40c02bb387616f35 0xffc47fff8fe3ffff

def z556 : W := mkw 0x00e6c00001d29000 0x3dffe00001fffc00

def z557 : W := mkw 0x88ec00ec015601aa 0x3afc00fe019c01c0

def z558 : W := mkw 0x02d3f8b1d1e8f770 0x3ffbf8f1f1fcfff0

def z559 : W := mkw 0x11ff76fffe0422cc 0x3efffffffe0003cc

def z560 : W := mkw 0x0008004800040088 0x020000c8000003cc

def z561 : W := mkw 0x03c2e8b1d3ecf7fc 0x37c3e0f1f1fcfffc

def z562 : W := mkw 0x06f7d4a051da9160 0x10bb80c0719c01c0

def z563 : W := mkw 0x10ff76ff6d400120 0x3fffffffffc003f0

def z564 : W := mkw 0x0011980082a8e204 0x3fbb98098fbce20c

def z565 : W := mkw 0x880800ec000401aa 0xeb4400fe006303ff

def z566 : W := mkw 0x0319b8f9faace7fc 0x3fbb98f9ffbce3fc

def z567 : W := mkw 0x8cffd4ec01de91aa 0x10bb80c0019c01c0

def z568 : W := mkw 0x01119800baa8e244 0x2f039809fe20e20c

def z569 : W := mkw 0x04e64d0001735800 0x2d447f000063fc00

def z570 : W := mkw 0x10fff6ff6dc09000 0x3fffffffffc0fc00

def z571 : W := mkw 0x1213f613fc80b650 0x0403ff01fe00fc00

def z572 : W := mkw 0x4202eb13d6a1fe55 0x0403ff01fe00fc00

def z573 : W := mkw 0x4119bb5bbeadeedd 0x3fbbffc9ffbcffcc

def z574 : W := mkw 0x4000010000010c11 0xc000000000431c33

def z575 : W := mkw 0x4100ab1396adeedd 0xef447f3f8fffffff

def z576 : W := mkw 0x10ff76ff6c000000 0x12bb80fffe000000

def z577 : W := mkw 0x04ffddec01fbd800 0x3ffffffe01fffc00

def z578 : W := mkw 0x011118002a284004 0x000018000e000000

def z579 : W := mkw 0x01191848aa2c628c 0x2f3818098e3ce20c

def z580 : W := mkw 0x06c2e9b1d1fbff70 0x37c3e0f1f1fffff0

def z581 : W := mkw 0x8c00890001ffd9aa 0xc100000001ffffff

def z582 : W := mkw 0x0413dd0000a9d800 0x2d47ff000063fc00

def z583 : W := mkw 0x98ff76ff6c16008a 0xfefffffffe3f000f

def z584 : W := mkw 0x0000800010808040 0x108380c0718001c0

def z585 : W := mkw 0x14f7ffb745fbd800 0x3dffff3601fffc00

def z586 : W := mkw 0x000880489084a2c8 0x3fbb80c9f1bce3cc

def z587 : W := mkw 0x420022b3d6002775 0xc20000fffe0003ff

def z588 : W := mkw 0x04f7d40001da9000 0x3cffff00019c0000

def z589 : W := mkw 0x00d3d80001e8d000 0x3dfbf80001fcfc00

def z590 : W := mkw 0x0200a0b1d1c0b770 0x030000f1f1c0fff0

def z591 : W := mkw 0x00c260b1c0002610 0x37c3e0f1f040fe30

def z592 : W := mkw 0x0011100028000000 0x04039801fe000000

def z593 : W := mkw 0x04e4890001fbd800 0x39fc000001fffc00

def z594 : W := mkw 0x8cf7dd0001ffd9aa 0xfdffff0001ffffff

def z595 : W := mkw 0x503d3f5fae216e15 0xef7c7f3f8e63fe3f

def z596 : W := mkw 0x00c260b140000000 0x0040603000000000

def z597 : W := mkw 0x0008004800040088 0x10b800c0019c01c0

def z598 : W := mkw 0x0000201180002610 0x040060018000fc00

def z599 : W := mkw 0x50082bffee216e15 0xef447ffffe63fe3f

def z600 : W := mkw 0x00c020b181402730 0x37c060f181c0fff0

def z601 : W := mkw 0x00e4090001734800 0x3dfc7f0001fffc00

def z602 : W := mkw 0x13fffeffffecf7fc 0x3ffffffffffcfffc

def z603 : W := mkw 0x01080048380400c8 0x000000c0700001c0

def z604 : W := mkw 0x40002b1386216e15 0xc14467360063fe3f

def z605 : W := mkw 0x0000000000000000 0x254060000040fc00

def z606 : W := mkw 0x4000291182216e15 0xe74060318063fe3f

def z607 : W := mkw 0x01119800baa8e244 0x3dbb9801ffbce000

def z608 : W := mkw 0x0000281182206614 0x2f4078398e60fe3c

def z609 : W := mkw 0x12cae2fffdc0b770 0x37c3e0ffffc0fff0

def z610 : W := mkw 0x88ec00ec015601aa 0xd1b800c001ff03ff

def z611 : W := mkw 0x01199048388c80c8 0x3bbb80c871bc03cc

def z612 : W := mkw 0x0400010001531800 0x0000000000431c00

def z613 : W := mkw 0xc8082bff86256fbf 0xef447fff8e63ffff

def z614 : W := mkw 0xc8002b1387776fbf 0xef447f3f8fffffff

def z615 : W := mkw 0x16fffffffdfbff70 0x3ffffffffffffff0

def z616 : W := mkw 0x0019984828a8c000 0x3fbb98c9ffbce000

def z617 : W := mkw 0x0111980092ace2cc 0x3dbb980001bce3cc

def z618 : W := mkw 0x01199048b88ca2c8 0x37bb80c1f19ce3c0

def z619 : W := mkw 0x46f7ffb3d7fbff75 0xffffffffffffffff

def z620 : W := mkw 0x98ee66ff455601aa 0xfbfc67fe01ff03ff

def z621 : W := mkw 0x0019984800acc088 0x3fbb98c801bce3cc

def z622 : W := mkw 0x04f7dd0001fbd800 0x11bb800001fffc00

def z623 : W := mkw 0x01ffdc48baace2cc 0x3fffffc9ffbce3cc

def z624 : W := mkw 0x11ffdcecfaace2cc 0x3fbb98c9ffbce3cc

def z625 : W := mkw 0x0019104828000000 0x083818080e000000

def z626 : W := mkw 0x0400800001da9000 0x00000000019c0000

def z627 : W := mkw 0x1119bafffeace2cc 0x3fbb98ffffbce3cc

def z628 : W := mkw 0x03cae0f9fbc4b7fc 0x37c3e0f9ffc0fffc

def z629 : W := mkw 0x02dbf0f9f9c0b770 0x3ffbf8f9ffc0fff0

def z630 : W := mkw 0x500822ffee002615 0xc20000fffe00023f

def z631 : W := mkw 0x11fffefffea8e244 0x3efffffffe00e000

def z632 : W := mkw 0x103d144c28000000 0x0038000000000000

def z633 : W := mkw 0x8acae0fdd1c4b7fa 0xf7c3e0fff1c0ffff

def z634 : W := mkw 0x0100880092ace2cc 0x2f0018098fbce3cc

def z635 : W := mkw 0x10f776b744000000 0x3cffff3600000000

def z636 : W := mkw 0x04e6450001531800 0x39fc670001ff1c00

def z637 : W := mkw 0x40002b1386216e15 0xca041f3f8e23023f

def z638 : W := mkw 0x40002b1386216e15 0xc4447f378e43fc33

def z639 : W := mkw 0x0000090000214800 0xef447f3e0063fe3f

def z640 : W := mkw 0x110822fffe0422cc 0x020000fffe0003cc

def z641 : W := mkw 0x02c260b141401530 0x33c060f001c01ff0

def z642 : W := mkw 0x0000201180002610 0x0200003180000230

def z643 : W := mkw 0x02c020b1d1402770 0x33c000f1f1c003f0

def z644 : W := mkw 0x88ec00ec015601aa 0xc87c003e007f003f

def z645 : W := mkw 0x03dbf0f9f9ccb7f8 0x37fbe0f1f1dcfff0

def z646 : W := mkw 0x01199848baace2cc 0x093818080fbce3cc

def z647 : W := mkw 0x0000000000000000 0x2340003000400230

def z648 : W := mkw 0x02c2e0b1d1c0b770 0x128380f1f18003f0

def z649 : W := mkw 0x40002b1386216e15 0xc5007f018e63fe3f

def z650 : W := mkw 0x00c2400000000000 0x34c3e00000000000

def z651 : W := mkw 0x44351f02063b4805 0xc83c1f0e0e3f000f

def z652 : W := mkw 0x00f75d0000214800 0x3dffff000063fc00

def z653 : W := mkw 0x031bf859faacf6dc 0x3fbbf8c9ffbcffcc

def z654 : W := mkw 0x02cae0f9d1c4b7f8 0x3ffbe0f9f1fcfffc

def z655 : W := mkw 0x04111d0000294800 0x00001f0000000000

def z656 : W := mkw 0x40002b1386216e15 0xc6007f3f8e00fe3f

def z657 : W := mkw 0x01000800022c408c 0x00000000003c000c

def z658 : W := mkw 0x54ffffffeffbfe15 0xfffffffffffffe3f

def z659 : W := mkw 0x02c2c0a051c09160 0x33c380f071c003f0

def z660 : W := mkw 0x053d9d48babfeacc 0x3fbf9fc9ffbfe3cc

def z661 : W := mkw 0x0119984838acc0c8 0x3dbb98c071bce1c0

def z662 : W := mkw 0x882c004c015601aa 0xc93c000e01ff03ff

def z663 : W := mkw 0x89ec88ec93fee3ee 0xfbfc00fe01ffe3ff

def z664 : W := mkw 0xc9fdbbffbfffefff 0xffffffffffffffff

def z665 : W := mkw 0x04f7fdb141fbd800 0x3ffffff1f1fffc00

def z666 : W := mkw 0x0200a0b1d080a770 0x378380f1f180e3f0

def z667 : W := mkw 0x01191048ba0422cc 0x3ebb98c9fe0003cc

def z668 : W := mkw 0x0000000000000000 0xc044003600430033

def z669 : W := mkw 0x0000000080002610 0x010000000040fe30

def z670 : W := mkw 0x12fff6fffc80b650 0x3efffffffe00fc00

def z671 : W := mkw 0x0000221304000000 0xef447f3f8e63023f

def z672 : W := mkw 0x8dffddecbbfffbee 0xffffffffffffffff

def z673 : W := mkw 0x10e666b744000000 0x2e447f3f8e000000

def z674 : W := mkw 0x04c2c90001fbd800 0x35c3e00001fffc00

def z675 : W := mkw 0x011998483aacc0cc 0x18bb98c87fbc01cc

def z676 : W := mkw 0x0202e011d1c0b770 0x0503e001f1c0fff0

def z677 : W := mkw 0x0200000001401530 0x0000000000401c30

def z678 : W := mkw 0x0513dd00baa9fa44 0x0403ff01fe00fc00

def z679 : W := mkw 0x8aec80ec91d6b7fa 0xfbfc00fe01ffffff

def z680 : W := mkw 0x98fd16ee2d5601aa 0xfbfc1ffe0fff03ff

def z681 : W := mkw 0x14ff77ff6d531800 0x3efffffffe431c00

def z682 : W := mkw 0x50e667b744010c11 0xc044673600431c33

def z683 : W := mkw 0x06f7fdb141fbdd30 0x3dffff3001fffc30

def z684 : W := mkw 0x10ff54ec68000000 0x3cffffc070000000

def z685 : W := mkw 0x01199848baa8e244 0x3ebb98c9fe00e000

def z686 : W := mkw 0x0008004800040088 0x08380008003c000c

def z687 : W := mkw 0x0000000090002240 0x020000c1f00003c0

def z688 : W := mkw 0x00c800e8014401a8 0x3bf800f801fc03fc

def z689 : W := mkw 0x40002b1386216e15 0x2d447f018e63fc00

def z690 : W := mkw 0x10e666b744000000 0x36c7e7f7f0000000

def z691 : W := mkw 0x88ec00ec015601aa 0xd2b800fe019c03ff

def z692 : W := mkw 0x02c260b1c1403730 0x274060318040fe30

def z693 : W := mkw 0x00db70f968000000 0x3efbf8f9fe000000

def z694 : W := mkw 0x8c3d1d4c003f488a 0xc83c1f0e003f000f

def z695 : W := mkw 0x40002b1386216e15 0x2e447f3f8e00fc00

def z696 : W := mkw 0x88ec00ec015601aa 0x3bb800c801bc03cc

def z697 : W := mkw 0x04f75d00003b4800 0x3cffff00003f0000

def z698 : W := mkw 0x02eee0fdd1c0b770 0x3fffe0fff1c0fff0

def z699 : W := mkw 0x4000090002214805 0xc00000000023000f

def z700 : W := mkw 0x02f7f4b1d1c0b770 0x3ffffff1f1c0fff0

def z701 : W := mkw 0x01119800baace2cc 0x05039801ffbce3cc

def z702 : W := mkw 0x40002b1386216e15 0x2f007f098e20fe0c

def z703 : W := mkw 0x88000000000401aa 0xc0000000000003ff

def z704 : W := mkw 0x4000221386002615 0x000000018e000000

def z705 : W := mkw 0x02c2e0b151c09160 0x36c3e0f1f18001c0

def z706 : W := mkw 0x0000000000000000 0x2944000000630000

def z707 : W := mkw 0x02c2c0a0d1c0b360 0x37c3e0c1f1c0ffc0

def z708 : W := mkw 0x02c2e0b1d1c0b770 0x3fc3e0f9f1e0fffc

def z709 : W := mkw 0x4119b35b3c8d8cd9 0xd0ffe7f671df1df3

def z710 : W := mkw 0x123d964ebdc0b770 0x093c1f0e0fc0fff0

def z711 : W := mkw 0x9aff76ff6d5615ba 0xffffffffffff1fff

def z712 : W := mkw 0x02c2c0a051c09160 0x118380c071c0fdc0

def z713 : W := mkw 0x02c2c0a0d1c0b770 0x108380c07180fdc0

def z714 : W := mkw 0x04e6cd0001fbd800 0x39fc670001fffc00

def z715 : W := mkw 0x41199948baadeedd 0xffffffc9ffffffff

def z716 : W := mkw 0x88ec00ec015601aa 0xd1fc00f601ff03ff

def z717 : W := mkw 0x00ec00ec00040088 0xfbfc00fe01ff03ff

def z718 : W := mkw 0x011918482a2c408c 0x3fbb98c9ffbc03cc

def z719 : W := mkw 0x05ec894893fffacc 0x3bfc00c801ffffcc

def z720 : W := mkw 0x00f776b344000000 0x3efffffffe000000

def z721 : W := mkw 0x981376136d5601aa 0xc503ff01ffff03ff

def z722 : W := mkw 0x01199848baace2cc 0x3ffb98f9fffce3fc

def z723 : W := mkw 0x101376136c000000 0x0603ff3ffe000000

def z724 : W := mkw 0xd83d1f4e2e37488f 0xc83c1f0e0e3f000f

def z725 : W := mkw 0x03db78f96b6c55bc 0x087878380e7c1c3c

def z726 : W := mkw 0x10d376136c000000 0x34c3ff01fe000000

def z727 : W := mkw 0x14ff76ff6c1a0000 0x3efffffffe1c0000

def z728 : W := mkw 0x10ff76ff6c000000 0x16bbfffffe000000

def z729 : W := mkw 0x882c004c0016008a 0xfbfc00fe01ff03ff

def z730 : W := mkw 0x4008225b8604269d 0xc20000ff8e0003ff

def z731 : W := mkw 0x10ff76ff6c000000 0x3ffffffffe40fc00

def z732 : W := mkw 0x411919482a2d488d 0xc83818080e3f000f

def z733 : W := mkw 0x88080048015601aa 0xfbfc00fe01ff03ff

def z734 : W := mkw 0x0202e011d080b650 0x1483e0c1f180fdc0

def z735 : W := mkw 0x001132132c000000 0x2e47ff3ffe000000

def z736 : W := mkw 0x01191048ba0422cc 0x3fbb98c9ffbc03cc

def z737 : W := mkw 0x882c00ec001601aa 0xfbbc00fe01bf03ff

def z738 : W := mkw 0x04359d0000bbc800 0x3dffff0001fffc00

def z739 : W := mkw 0x00c2e0b1d080a650 0x37c3e0f1f1c0fff0

def z740 : W := mkw 0x053d1d48283f4888 0x083c1f00003f0000

def z741 : W := mkw 0x0019984828acc088 0x3fbb98c9ffbce3cc

def z742 : W := mkw 0x00f7dc0001e8d000 0x3dffff0001fcfc00

def z743 : W := mkw 0xca0822ffd60427ff 0xc20000fffe0003ff

def z744 : W := mkw 0x42c2cba257e1d965 0xd8879fce7fa301cf

def z745 : W := mkw 0x00c260b1c1402730 0x37c3e0f1f1c0fff0

def z746 : W := mkw 0x05ee4548bb573acc 0x024467c9fe431fcc

def z747 : W := mkw 0x02c2e0b1d1c0b770 0x11c3e0f071c0fff0

def z748 : W := mkw 0x0002621344000000 0x0403ff01fe000000

def z749 : W := mkw 0x02c2e0b1d1d2b770 0x37c3e0f1f1fffff0

def z750 : W := mkw 0x9affd4ec79d691ea 0x10bb80c0719c01c0

def z751 : W := mkw 0x06f7dda051fbd960 0x3ffffff071fffff0

def z752 : W := mkw 0x10ff76ff6c000410 0x3efffffffe401c30

def z753 : W := mkw 0x8c1bddec00add9aa 0xc603fffe0000ffff

def z754 : W := mkw 0x04f7dd0001fbd800 0x11ffe70001fffc00

def z755 : W := mkw 0x88ee40ec415601aa 0xfbff80fe71ff03ff

def z756 : W := mkw 0x02c2e0b151c09160 0x37c3e0f1f1c0fdc0

def z757 : W := mkw 0x8aee40ec415611aa 0xfbfc00fe01ff03ff

def z758 : W := mkw 0x98ff76ff6d5601aa 0x3fffffffffdc03f0

def z759 : W := mkw 0x12d376b36d401530 0x0443ff31fe401c30

def z760 : W := mkw 0x11e6eeb7d6ace2cc 0x0144673601bce3cc

def z761 : W := mkw 0x00db72fb6c000000 0x3efffffffe000000

def z762 : W := mkw 0x10ff76ff6c040088 0x3effffffff9c01c0

def z763 : W := mkw 0x10f776b76c000000 0x36c7fff7fe000000

def z764 : W := mkw 0x00199048b884a2c8 0x3fbb98c9ffbce3cc

def z765 : W := mkw 0x02c2e0b1d1c0b770 0x3fc3f8f9ffc0fff0

def z766 : W := mkw 0x42c2e2b3d7c0b775 0x37c3e0f1ffc0fff0

def z767 : W := mkw 0x101376136c000000 0x3cbbff01fe000000

def z768 : W := mkw 0x1408abff6dfbd800 0x030000fffffffc00

def z769 : W := mkw 0x02e6e0b1d1d2b770 0xffffe0fff1ffffff

def z770 : W := mkw 0x000080009080a650 0x378380c1f1c0fff0

def z771 : W := mkw 0x50ff5decea216e15 0xd1bb80c07063fe3f

def z772 : W := mkw 0x12ff76ff6c000530 0x3efffffffe000030

def z773 : W := mkw 0x00d3d90001e9d800 0x3dffff0001fffc00

def z774 : W := mkw 0x0500890092a9fa44 0x000000000000fc00

def z775 : W := mkw 0x89f598a4bbfae366 0xc4479837fe43e033

def z776 : W := mkw 0x02c2c0a051c09160 0x37c3e0f071c0fff0

def z777 : W := mkw 0x88ec00ec015601aa 0xc97c003e01ff03ff

def z778 : W := mkw 0x4300890093edfffd 0xc100000001ffffff

def z779 : W := mkw 0x103f765f6c000000 0x2e7fff3ffe000000

def z780 : W := mkw 0x8a2ee05dd096b6da 0xcc3fe00ff03ffc0f

def z781 : W := mkw 0x10ff76ff6d4401a8 0x3ffffffffffc03fc

def z782 : W := mkw 0x12ff76ff6d401530 0x3fffffffffc01ff0

def z783 : W := mkw 0x04f7dd0001fbd800 0x3fffff0801fffe0c

def z784 : W := mkw 0x10f776136d520000 0x3dffff01ffff0000

def z785 : W := mkw 0x04f7dd0029fbd800 0x3dffff01fffffc00

def z786 : W := mkw 0x5113ff13fea9ee55 0x0403ff01fe00fc00

def z787 : W := mkw 0x44f7f61387dab615 0xd2bb803f8f9c023f

def z788 : W := mkw 0xc90822ffbe0427ff 0xc20000fffe0003ff

def z789 : W := mkw 0x981b76ff6c0401aa 0xc603fffffe0003ff

def z790 : W := mkw 0xc900890093ffefff 0xc100000001ffffff

def z791 : W := mkw 0x00f7540028000000 0x3cffff01fe000000

def z792 : W := mkw 0x011998483aacc0cc 0x3ebb98c9ffbc01cc

def z793 : W := mkw 0x0202e0b1d080b770 0x2743e0f1f040fff0

def z794 : W := mkw 0x103f765f6c000000 0x3ebfffcffe000000

def z795 : W := mkw 0x101b765b6c000000 0x0603ffc9fe000000

def z796 : W := mkw 0x98ff76ff6d5601aa 0xfeffffffffdf01f3

def z797 : W := mkw 0x00c2c00011c09040 0x35c3e0c071c0fdc0

def z798 : W := mkw 0x0437dd0000bbd800 0x2d7fff00007ffc00

def z799 : W := mkw 0x10ff76ff6d400120 0xffffffffffe303ff

def z800 : W := mkw 0x0019124a2c000000 0x3ebf9fcffe000000

def z801 : W := mkw 0x10ff76ff6d520000 0xffffffffffff023f

def z802 : W := mkw 0x0413dd0001fbd800 0x3dbbff0001fffc00

def z803 : W := mkw 0x0011980092a8e244 0x3fbb98c9ffbce3cc

def z804 : W := mkw 0xd8e667b745530d33 0xc044673600431c33

def z805 : W := mkw 0x00ee62ff44000000 0x3efffffffe000000

def z806 : W := mkw 0x02c080a091c0b770 0x37c380f1f1c0fff0

def z807 : W := mkw 0x0019104828000000 0x3effffc9fe000000

def z808 : W := mkw 0x02c2e0b1d1c0b770 0x3fc7e0f1f1e3fff0

def z809 : W := mkw 0x4108225bbe0426dd 0x020000c9fe0003cc

def z810 : W := mkw 0xc8ec2bff87776fbf 0x14b87fc18f9cfdc0

def z811 : W := mkw 0x02c2e2b3d5c0b770 0x37c7e7f7f1c0fff0

def z812 : W := mkw 0x8d00890093fffbee 0xc100000001ffffff

def z813 : W := mkw 0x8919984cbaace2ce 0xffbb98cfffbce3cf

def z814 : W := mkw 0x0500890092bfeacc 0x0100000001bfe3cc

def z815 : W := mkw 0x101376136c000000 0x2e03ff09fe000000

def z816 : W := mkw 0x9ce667b745531922 0xc044673600431c33

def z817 : W := mkw 0x02e6e0b1d1d2b770 0x37fbe0f1f1dcfff0

def z818 : W := mkw 0x04f7dd0001fbd800 0x3cffff00019cfc00

def z819 : W := mkw 0x01199948baadeacc 0x3fbf9fc9ffbfe3cc

def z820 : W := mkw 0x02c2c0a0d1c0b770 0x33c380f071c0fff0

def z821 : W := mkw 0x0411990001fbd800 0x3dffff0001fffc00

def z822 : W := mkw 0x101b765b6c000000 0x3efffffffe000000

def z823 : W := mkw 0x0100890092adeacc 0x0100000001ffffcc

def z824 : W := mkw 0x020080009080b650 0x378380c1f180ffc0

def z825 : W := mkw 0x98ff76ff6d520122 0xffffffffffc303f3

def z826 : W := mkw 0x0437dd0001fbd800 0x0d3fff0001fffc00

def z827 : W := mkw 0x4313fb13fea9fe55 0x0403ff01fe00fc00

def z828 : W := mkw 0x8ae6e0b5d1d2b772 0x37c3e0f1f1c0fff0

def z829 : W := mkw 0x88ec00ec015601aa 0xfffc60fe01ffffff

def z830 : W := mkw 0x40e4221387522615 0xfbfc003f8fff023f

def z831 : W := mkw 0x98f776b76d520122 0xc447ff37fe430033

def z832 : W := mkw 0x0002621344000000 0x2e47ff3ffe000000

def z833 : W := mkw 0x03199848baacf6dc 0x3fbb98c9ffbcffcc

def z834 : W := mkw 0x9ae666b745521532 0xc044673600431c33

def z835 : W := mkw 0x0202e011d080b650 0x0603e0c1f000ffc0

def z836 : W := mkw 0x10f776b76c000000 0x0403ff01fe000000

def z837 : W := mkw 0x0000a0119080a650 0x3783e0c1f180ffc0

def z838 : W := mkw 0x10ff76ff6c000000 0xfefffffffe430033

def z839 : W := mkw 0x98ec00ec695601aa 0xfbfc00fe71ff03ff

def z840 : W := mkw 0x04f7dd0001fbd800 0x3fffff3e01fffc00

def z841 : W := mkw 0x0011990000a9c800 0x3dbbff0001bcfc00

def z842 : W := mkw 0x0700890093fffffc 0x0100000001fffffc

def z843 : W := mkw 0x04f7d40001da9000 0x3dffff0001dcfc00

def z844 : W := mkw 0x10ff76ff6c000000 0x14fffff7fe000000

def z845 : W := mkw 0x0202e0b1d1c0b770 0x0703e0f1f1c0fff0

def z846 : W := mkw 0x98ff76ff6d5601aa 0xfeffffffff9c03ff

def z847 : W := mkw 0x10ff54ec68000000 0x3effffc9fe000000

def z848 : W := mkw 0x4200890092a1fe55 0x000000000000fc00

def z849 : W := mkw 0x50ff76ff6c000411 0xfefffffffe000033

def z850 : W := mkw 0x14ff76ff6d521000 0x3efffffffe000000

def z851 : W := mkw 0x02c2e2b3d5c0b770 0x37c3fff1ffc0fff0

def z852 : W := mkw 0x153d1f4e2e3f488c 0x083c1f0e0e3f000c

def z853 : W := mkw 0x101932ff6c000000 0x3efffffffe000000

def z854 : W := mkw 0xc93d1b4e2e3f488f 0xc83c1f0e0e3f000f

def z855 : W := mkw 0x0500890092adfacc 0x0100000001bcffcc

def z856 : W := mkw 0x121376136c001410 0x0403ff01fe001c00

def z857 : W := mkw 0x98ff76ff6d5601aa 0xfefffffffe4303ff

def z858 : W := mkw 0x880800ec000401aa 0xfbfc00fe01ff03ff

def z859 : W := mkw 0x983f765f6c16008a 0xcc3fff0ffe3f000f

def z860 : W := mkw 0x10d376b36c000000 0x0443ff31fe000000

def z861 : W := mkw 0x10f776b76c000000 0x3cffff37fe000000

def z862 : W := mkw 0x06353db1d03b6f70 0x0a3c1ff1f03f03f0

def z863 : W := mkw 0x06f7dd0011fbd960 0x3dffff0001fffdc0

def z864 : W := mkw 0x04f7dd0001fbd800 0x3fffffc1f1fffc00

def z865 : W := mkw 0x10ff76ff6d401000 0x3efffffffe401c00

def z866 : W := mkw 0x0202e0b1d080b770 0x3783e0f1f180fff0

def z867 : W := mkw 0x00c2e0b1d1c0b240 0x37c3e0f1f1c0ffc0

def z868 : W := mkw 0x01199048b88ca2c8 0x3fbb98c9ff9ce3c0

def z869 : W := mkw 0x4200890092a1fe55 0xc10000000063fe3f

def z870 : W := mkw 0x02c2e0b1d1c0b770 0xf7c3e0fff1c0ffff

def z871 : W := mkw 0x01199848baace2cc 0x1cbb98c9ffbce1cc

def z872 : W := mkw 0x8ac2e0b1d1d2b772 0xf7c3e0f1f1c3fff3

def z873 : W := mkw 0x02c2e0b1d080b650 0x37c3e0f1f180ffc0

def z874 : W := mkw 0x00f5990001fbc800 0x3dffff0001fffc00

def z875 : W := mkw 0x10d376b36c000000 0x1483ffc1fe000000

def z876 : W := mkw 0x12c2e6b3d5c0b770 0x37c3e7f1f1c0fff0

def z877 : W := mkw 0x00c2e0b141c09120 0x37c3e0f1f1c0fff0

def z878 : W := mkw 0x10ff76ff6c000000 0x3fffffffff8003c0

def z879 : W := mkw 0x40002b1386216e15 0xcc447f3f8e63fc3f

def z880 : W := mkw 0x46e667b345531d31 0xc044673600431c33

def z881 : W := mkw 0x430822fbfe0427fd 0xc20000fffe0003ff

def z882 : W := mkw 0x10ff76ff6c000000 0x0647fffffe000000

def z883 : W := mkw 0x0413dd0000a9d800 0x14bbff00019cfc00

def z884 : W := mkw 0x103d164e2c000000 0x0c3f9f0ffe000000

def z885 : W := mkw 0x10ff76ff6d400000 0x3fffffffffc00000

def z886 : W := mkw 0x00e6c90001f3d800 0x3dffff0001fffc00

def z887 : W := mkw 0x04e64d0001735800 0x3dfc7f0001fffc00

def z888 : W := mkw 0x01199048388c80c8 0x14bb98c1ff9c01c0

def z889 : W := mkw 0x101b765b6c000000 0x0c3bff09fe000000

def z890 : W := mkw 0x88ee44ec015601aa 0xfbfc67fe01ff03ff

def z891 : W := mkw 0x98ff76ff6c1601aa 0xfefffffffe3f03ff

def z892 : W := mkw 0x42c2e2b3d7c0b775 0xffc7ffffffc0ffff

def z893 : W := mkw 0x880809ec002549aa 0xef447ffe0063ffff

def z894 : W := mkw 0x98ff76ff6d5601aa 0x3fffffffffff01c0

def z895 : W := mkw 0x42002b13d6216e55 0xef447f3ffe63fe3f

def z896 : W := mkw 0x0413dd0000a9d800 0x0c3bff00003cfc00

def z897 : W := mkw 0x40000b0206214805 0xef447f3e0e63fe3f

def z898 : W := mkw 0x04f7dda001fbd800 0x3ffffff001fffc00

def z899 : W := mkw 0x4100890092adeacd 0xc100000001bfe3cf

def z900 : W := mkw 0x01199848baace2cc 0x3dbb98c1ffbce1c0

def z901 : W := mkw 0x02e6e4b1d1c0b770 0x37c7e7f1f1c0fff0

def z902 : W := mkw 0x01199848baace2cc 0x1abb98c9ffbc03cc

def z903 : W := mkw 0x10ff76ff6d520120 0x3fffffffffff03f0

def z904 : W := mkw 0x00f7d40001d29000 0x3dffff0001fffc00

def z905 : W := mkw 0x0000800091c0b240 0x378380c1f1c0ffc0

def z906 : W := mkw 0x8cf7dda401fbd922 0xfffffff601fffff3

def z907 : W := mkw 0x06e6e4b1d1d2b770 0x37c3e0f1f1c0fff0

def z908 : W := mkw 0x04f7dd0001fbd800 0x0c7fff00007ffc00

def z909 : W := mkw 0x04f51d00017b4800 0x3dfc7f0001fffc00

def z910 : W := mkw 0x00ec004801560088 0xfbfc00fe01ff03ff

def z911 : W := mkw 0x10ff76ff6c040088 0xffffffffffff03ff

def z912 : W := mkw 0x41199948baadeacd 0xffbb98c9ffbfe3cf

def z913 : W := mkw 0x04f7dd0001fbd800 0x15bbff0001fffc00

def z914 : W := mkw 0x103f76ff6c000000 0x0e3ffffffe000000

def z915 : W := mkw 0x98ff76ff6c04008a 0xfefffffffe00000f

def z916 : W := mkw 0x101376136c000000 0x2c47ff01fe000000

def z917 : W := mkw 0x4108894892adeedd 0xfbfc00fe01ffffff

def z918 : W := mkw 0x10ff76ff6c000000 0x3cffffc1fe000000

def z919 : W := mkw 0x04f7dd0001fbd800 0xfdffff0001fffe3f

def z920 : W := mkw 0x9ae6e6b7d5d2b772 0xf7c7e7f7f1c3fff3

def z921 : W := mkw 0x98ff76ff6d520122 0xffffffffffff0033

def z922 : W := mkw 0x130822fffe0427fc 0x020000fffe0003fc

def z923 : W := mkw 0x10ff76ff6c040088 0x3efffffffe3c000c

def z924 : W := mkw 0x8dffd4ec39de91ea 0x10bb80c0719c01c0

def z925 : W := mkw 0x04f7dd0000a9d800 0x3dffff0001bcfc00

def z926 : W := mkw 0x88ee62ff455601aa 0xffffffffffff03ff

def z927 : W := mkw 0x40002b1396216e55 0xef447ffffe63ffff

def z928 : W := mkw 0x10ff76ff6c000000 0x3ffffffffe630000

def z929 : W := mkw 0x10f776136c000000 0x14bbff01fe000000

def z930 : W := mkw 0x02c2e0b1d1c0b770 0x1583e0c1f1c0fff0

def z931 : W := mkw 0x10ff76ff6c000000 0x3ffffffffe400230

def z932 : W := mkw 0x41199948baadeedd 0x3fbb98c9ffbcffcc

def z933 : W := mkw 0x103776176c000000 0x0407ff07fe000000

def z934 : W := mkw 0x02e6e0b1d1d2b770 0x37c7e0f1f1c3fff0

def z935 : W := mkw 0x98ff76ff6d5601aa 0x3fffffffffbc03cc

def z936 : W := mkw 0x051919482a3f488c 0x083818080e3f000c

def z937 : W := mkw 0x00f75d0001734800 0x3dffff0001fffc00

def z938 : W := mkw 0x8ae6e0b5d1d2b772 0xffffe0f7f1fffff3

def z939 : W := mkw 0x01199948baadeacc 0x3fbb98c9ffffffcc

def z940 : W := mkw 0x0019104828040088 0x3ebb98c9ff9c01c0

def z941 : W := mkw 0x98ff76ff6d5601aa 0xfefffffffe7f003f

def z942 : W := mkw 0x00c2c0a091c0b360 0x37c3e0f1f1c0fff0

def z943 : W := mkw 0x10ff76ff6d520000 0x3efffffffe430000

def z944 : W := mkw 0x98ff76ff6c16008a 0x3efffffffe1c0000

def z945 : W := mkw 0x10d376b36d400120 0x37c3fff1ffc003f0

def z946 : W := mkw 0x000080009080a240 0x37c3e0c1f1c0ffc0

def z947 : W := mkw 0x14f7dda441fbd800 0x3dffff0001fffc00

def z948 : W := mkw 0x01199048ba8ca2cc 0x3bbb80c9ffbc03cc

def z949 : W := mkw 0x001b544828000000 0x3ebbffc9fe000000

def z950 : W := mkw 0x01199048388c80c8 0x3fbb98c9ffbc03cc

def z951 : W := mkw 0x00c262b344000000 0x36c3fff1fe000000

def z952 : W := mkw 0x04f75d00017b5800 0x2d7c7f00007ffc00

def z953 : W := mkw 0xcae663b745531d33 0xc044673600431c33

def z954 : W := mkw 0x8cf7dda401fbd922 0x3dffff0001fffc00

def z955 : W := mkw 0x01199848baace2cc 0xffbb98ffffbce3ff

def z956 : W := mkw 0x11ff76ff6c0c0088 0x3efffffffe1c0000

def z957 : W := mkw 0x0437dd0000bbd800 0x3dbfff0001bffc00

def z958 : W := mkw 0x101376136c000000 0x0447ff37fe000000

def z959 : W := mkw 0x01199848baace6dc 0x3fbb98c9fffcfffc

def z960 : W := mkw 0x40002b1386216e15 0xffc47fff8fe3ffff

def z961 : W := mkw 0x0119984838acc0c8 0x3fbb98c9ffbce1c0

def z962 : W := mkw 0x01199048ba8ca2cc 0x10bb80c1ff9c01c0

def z963 : W := mkw 0x98ff76ff6d520122 0x3efffffffe000000

def z964 : W := mkw 0x01199848baace2cc 0x16bb98c9ff9ce3cc

def z965 : W := mkw 0x88ec00ec295601aa 0xfbfc00ffffff03ff

def z966 : W := mkw 0x04f7dd0001fbd800 0xfdffff3601fffc33

def z967 : W := mkw 0x01199948baadeacc 0x3fbbffc9ffbcffcc

def z968 : W := mkw 0x8dec89ec93fffbee 0xfbfc00fe01ffffff

def z969 : W := mkw 0x02c2e0b1d1c0b770 0x35c3e0c1f1c0fdc0

def z970 : W := mkw 0x4000890092a1ee55 0xc100000001e3ffff

def z971 : W := mkw 0x98ff76ff6d520122 0xfffffffffe63023f

def z972 : W := mkw 0x98e666b745520122 0x0044673600000000

def z973 : W := mkw 0x4600890093fbff75 0xc100000001ffffff

def z974 : W := mkw 0x98ff76ff6d5601aa 0xfeffffffffbf01cf

def z975 : W := mkw 0x04f7dda001fbd920 0x3dffffc001fffdc0

def z976 : W := mkw 0x01199848baace2cc 0x3fff98c9ffffe3cc

def z977 : W := mkw 0x4100890092adeedd 0x0100000001bcffcc

def z978 : W := mkw 0x00ff765b2c000000 0x3efffffffe000000

def z979 : W := mkw 0x04f7dd0001fbd920 0x3dffff0001fffff0

def z980 : W := mkw 0x9c3d1f4e2c3f488a 0xc83c1f0e0e3f000f

def z981 : W := mkw 0x0000221304000000 0x3ec7fffffe000000

def z982 : W := mkw 0x00002b1304214800 0xef447f3f8e63fe3f

def z983 : W := mkw 0x10ff765f6c000000 0x3cffff0ffe000000

def z984 : W := mkw 0x10e666b744000000 0x3ec7fffffe000000

def z985 : W := mkw 0x103d365f2c000000 0x3efffffffe000000

def z986 : W := mkw 0x01199848baace2cc 0x37bb98c1ff9ce3c0

def z987 : W := mkw 0x04f7dda001fbd920 0x3dffff3001fffc30

def z988 : W := mkw 0x88e40000015601aa 0xfbfc003e01ff03ff

def z989 : W := mkw 0x98ff76ff6c0401aa 0x3efffffffe0001c0

def z990 : W := mkw 0x02c2e2b3d5c0b770 0xffc7ffffffe3ffff

def z991 : W := mkw 0x04e6c50001d39800 0x3dffe70001fffc00

def z992 : W := mkw 0x02c2e2b3d5c0b770 0x37c3e0ffffc0fff0

def z993 : W := mkw 0x02c2e0b1d1c0b770 0x0643e0f1f040fff0

def z994 : W := mkw 0x02c2c00091c0b770 0x37c3e0c1f1c0fff0

def z995 : W := mkw 0x101b76ff6c000000 0x0403ffc1fe000000

def z996 : W := mkw 0x04f7dd0001fbd800 0x3fffff098ffffc00

def z997 : W := mkw 0x02c2e0b1d1c0b770 0x3783e0c1f180ffc0

def z998 : W := mkw 0xcaec89ec93f7ffff 0xfbfc00fe01ffffff

def z999 : W := mkw 0x011919482a2d488c 0x083c1f080e3f000c

def z1000 : W := mkw 0x04f7dd0003fbd804 0x3dffff080ffffc0c

def z1001 : W := mkw 0x10ff76ff6c000000 0x1cbfffcffe000000

def z1002 : W := mkw 0x01199848baace2cc 0x3fffffc9ffbce3cc

def z1003 : W := mkw 0x02e6e0b1d1c0b770 0x3fffe0f1f1c0fff0

def z1004 : W := mkw 0x12ff76ff6d401120 0x3efffffffe000000

def z1005 : W := mkw 0x04f7dda001fbd920 0xfffffffe01ffffff

def z1006 : W := mkw 0x88ff54ec295601aa 0xffffffffffff03ff

def z1007 : W := mkw 0x10ff76ff6c000000 0x36fbfff1fe000000

def z1008 : W := mkw 0x4200890093e1ff75 0x0100000001c0fff0

def z1009 : W := mkw 0x42c2e2b3d7c0b775 0xffc7e0ffffe3ffff

def z1010 : W := mkw 0x40002b1386216e15 0xffc7fffffe63fe3f

def z1011 : W := mkw 0x12e6e4b5d1c0b770 0x37c3e0f1f1c0fff0

def z1012 : W := mkw 0x882c00ec015601aa 0xcb3c00fe01ff03ff

def z1013 : W := mkw 0x88ec00ec015601aa 0xdabc00fe01bf03ff

def z1014 : W := mkw 0x06f7dda041fbd920 0x3dffff0001fffc00

def z1015 : W := mkw 0x0413dd0000a9d800 0x3dffff0001fffc00

def z1016 : W := mkw 0x04f7dd0001fbd800 0x35fbff0001dcfc00

def z1017 : W := mkw 0x00191848aa24628c 0x3fbb98c9ffbce3cc

def z1018 : W := mkw 0x04f7dd0001fbd800 0x3fffffc001ffffc0

def z1019 : W := mkw 0x02c2e0b1d080b770 0x36c3e0f1f000fff0

def z1020 : W := mkw 0x88fd32ff2d5601aa 0xffffffffffff03ff

def z1021 : W := mkw 0x01199048ba8ca2cc 0x37bb80c9ff9ce3cc

def z1022 : W := mkw 0x10db76ff6c000000 0x36c3fffffe000000

def z1023 : W := mkw 0x04f7dd0001fbd800 0x14ffff0001dffc00

def z1024 : W := mkw 0x0008884892a4e2cc 0x3fbb98c9ffbce3cc

def z1025 : W := mkw 0x0011190000294800 0x2d7c7f00007ffc00

def z1026 : W := mkw 0x02c2e0b151c09570 0x35c3e0f071c0fdf0

def z1027 : W := mkw 0x101376136c000000 0x3683ffc1fe000000

def z1028 : W := mkw 0x10ff76ff6d560088 0x3fffffffffff03cc

def z1029 : W := mkw 0x14f7dd0069fbd800 0x3dffff0071fffc00

def z1030 : W := mkw 0x02c2e0b1d1c0b770 0xf7c3e0f1f1e3ffff

def z1031 : W := mkw 0x8cf7dd0001fbd922 0xfdffff0001fffc33

def z1032 : W := mkw 0x41199948baadeedd 0xffff98ffffffffff

def z1033 : W := mkw 0x04f7dd0001fbd800 0x3fffff3001fffe30

def z1034 : W := mkw 0x10f776b76c000000 0x2e47ff3ffe000000

def z1035 : W := mkw 0x01199048388c80c8 0x12bb80c9ff9c01c0

def z1036 : W := mkw 0x01199848baace2cc 0x15bb98c1ffbce3cc

def z1037 : W := mkw 0x10ff564e2c000000 0x3effffcffe000000

def z1038 : W := mkw 0x02c2e0b1d1c0b770 0x14c3e0f1f1c0fdf0

def z1039 : W := mkw 0x40002b1306214c15 0xed447f3e0e63fc3f

def z1040 : W := mkw 0x05199948baadfacc 0x3fbb98c9ffbcffcc

def z1041 : W := mkw 0x04e4890001fbd800 0x3dfc7f0001fffc00

def z1042 : W := mkw 0x00ff74f968000000 0x3efffff9fe000000

def z1043 : W := mkw 0x00c262b345400120 0xffc7ffffffe303ff

def z1044 : W := mkw 0xc808225f8604269f 0xc200003f8e00023f

def z1045 : W := mkw 0x04f7dd0011fbd840 0x3dffffc071fffdc0

def z1046 : W := mkw 0x0202e011d080b650 0x37c3e0f1f1c0fff0

def z1047 : W := mkw 0x40002b1386216e15 0xc9447f3e0e63fe3f

def z1048 : W := mkw 0x40002b1386216e15 0xfffc7f3f8ffffe3f

def z1049 : W := mkw 0x10ff76ff6c000000 0x3ffffffffe20020c

def z1050 : W := mkw 0x10ff76ff6c120000 0x3efffffffe3f0000

def z1051 : W := mkw 0x9cffd4ec69de91aa 0x10bb80c0719c01c0

def z1052 : W := mkw 0x0200a0b1d1c0b770 0x378380f1f1c0fff0

def z1053 : W := mkw 0x101b76ff6c000000 0x3ebbfffffe000000

def z1054 : W := mkw 0x8cf7dda401fbd922 0xffffff3e01fffe3f

def z1055 : W := mkw 0x04f7dd0000bbd800 0x3cffff00003ffc00

def z1056 : W := mkw 0x983d164e2c16008a 0xffbf9fcfffbf03cf

def z1057 : W := mkw 0x88ee40ec015601aa 0xffffe0fe01ff03ff

def z1058 : W := mkw 0x02c260b1d0002770 0x37c3e0f1f040fff0

def z1059 : W := mkw 0xd80822ffee0427bf 0xc20000fffe0003ff

def z1060 : W := mkw 0x12ff76ff6c001410 0x3efffffffe001c00

def z1061 : W := mkw 0x0200a0b1d080a770 0x37c3e0f1f1c0fff0

def z1062 : W := mkw 0x10ff76ff6c000120 0x3efffffffe0003f0

def z1063 : W := mkw 0x12c2e2b7d5c0b770 0x37c3e0f7f1c0fff0

def z1064 : W := mkw 0x98fd16ee2d5601aa 0xffff9fffffff03ff

def z1065 : W := mkw 0x40002b1386216e15 0xc6447f3f8e43fe3f

def z1066 : W := mkw 0x103f765f6c000000 0x043bff01fe000000

def z1067 : W := mkw 0x513d1f4e2e2d488d 0xc83c1f0e0e3f000f

def z1068 : W := mkw 0x4613ff13d6a9fe55 0x0403ff01fe00fc00

def z1069 : W := mkw 0x101376b76c000000 0x0403ff37fe000000

def z1070 : W := mkw 0x10f776b36c000000 0x3efffff1fe000000

def z1071 : W := mkw 0x02c2e0b1d1c0b770 0x1683e0f1f180fff0

def z1072 : W := mkw 0x41191b4a2e2d488d 0x08381f080e3c000c

def z1073 : W := mkw 0x04f7dd0001fbd800 0x097c7f0001fffc00

def z1074 : W := mkw 0x0200800091c0b770 0x118380c071c0fff0

def z1075 : W := mkw 0x04f7dd0001fbd800 0x3dbbff0001bcfc00

def z1076 : W := mkw 0x10ff76ff6c000000 0xfefffffffe23000f

def z1077 : W := mkw 0x05199d48baadeacc 0x3fbb9fc9ffbce3cc

def z1078 : W := mkw 0x10ff765b6c000000 0x3effffc9fe000000

def z1079 : W := mkw 0x88e400a4015601aa 0xf9fc003601ff03ff

def z1080 : W := mkw 0x101b765f6c000000 0x0403ff0ffe000000

def z1081 : W := mkw 0x04f7dda041fbd800 0x3dffffc071fffc00

def z1082 : W := mkw 0x06f7dd0051fbd840 0x3dffff0071fffc00

def z1083 : W := mkw 0x10d376b36c000000 0x3ec7fffffe000000

def z1084 : W := mkw 0x10ff76ff6c000000 0xfefffffffe00023f

def z1085 : W := mkw 0x003d144828000000 0x3ebf9fc9fe000000

def z1086 : W := mkw 0xc9ec89ec93ffefff 0xfbfc00fe01ffffff

def z1087 : W := mkw 0x02c2e0b1d1c0b770 0xf7c7e0f7f1c3fff3

def z1088 : W := mkw 0x98ff76ff6d4401aa 0xffffffffffc003ff

def z1089 : W := mkw 0x0019325b2c000000 0x3ebbffc9fe000000

def z1090 : W := mkw 0x103d36ff6c000000 0x3ebf9ffffe000000

def z1091 : W := mkw 0x00199848b8a8e240 0x3fbb98c9ffbce3c0

def z1092 : W := mkw 0x01199848baace2cc 0xffbf98cfffbfe3cf

def z1093 : W := mkw 0x02c2c0a0d1c0b770 0x378380c1f1c0fff0

def z1094 : W := mkw 0x98ff76ff6c16008a 0xfffffffffe7f023f

def z1095 : W := mkw 0x02c2c0a051c09160 0x1483e0c07180fdc0

def z1096 : W := mkw 0x01119800baa8e244 0x3fbb98c1ffbce3c0

def z1097 : W := mkw 0x10f776136c000000 0x0447ff01fe000000

def z1098 : W := mkw 0x001132132c000000 0x0403ff01fe000000

def z1099 : W := mkw 0x00ff544829560088 0x3fffffc9ffff03cc

def z1100 : W := mkw 0x0200a01191c0b770 0x37c3e0f1f1c0fff0

def z1101 : W := mkw 0x00f7dd0000a9c800 0x3dffff0001fffc00

def z1102 : W := mkw 0x44f7dd0003fbd805 0xfdffff0001fffc0f

def z1103 : W := mkw 0x01199848baace2cc 0x13bb80c9ffbce3cc

def z1104 : W := mkw 0x1019164a2c000000 0x3ebb9fc9fe000000

def z1105 : W := mkw 0x02c2e0b1d1c0b770 0x36c3e0f1f180fdc0

def z1106 : W := mkw 0x4100890092a9ee55 0x000000000000fc00

def z1107 : W := mkw 0x0202e0b1d080b770 0x0403e0c1f000fdc0

def z1108 : W := mkw 0x101b765b6c000000 0x14bbffc1fe000000

def z1109 : W := mkw 0x0500890093fbfa44 0x0100000001fffc00

def z1110 : W := mkw 0x4500890093fffedd 0xc100000001ffffff

def z1111 : W := mkw 0x4513ff13bea9fe55 0x0403ff01fe00fc00

def z1112 : W := mkw 0x88ec00ec015601aa 0xd3b800fe01ff03ff

def z1113 : W := mkw 0x42c2e2b3d5c0b771 0xf7c3e0f7f1c0fff3

def z1114 : W := mkw 0x10ff76ff6c000000 0x0c7fff3ffe000000

def z1115 : W := mkw 0x10ff76ff6c000000 0x3fffffffffbc0000

def z1116 : W := mkw 0x02c2e0b1d3c0b774 0x37c3e0f9ffc0fffc

def z1117 : W := mkw 0x9aff76ff6d521532 0xfefffffffe431c33

def z1118 : W := mkw 0x01199848baace2cc 0x3fff98ffffbce3cc

def z1119 : W := mkw 0x04d3dd0001e9d800 0x3dfbff0001fcfc00

def z1120 : W := mkw 0x98ff76ff6c16008a 0xffffffffffbf03cf

def z1121 : W := mkw 0x05f7dd0039fbd840 0x3dffff0071fffc00

def z1122 : W := mkw 0x0002c0009080b240 0x3783e0c1f180ffc0

def z1123 : W := mkw 0x101116022c000000 0x04039f01fe000000

def z1124 : W := mkw 0x103776136c000000 0x0c3fff01fe000000

def z1125 : W := mkw 0x882c004c015601aa 0xeb7c003e01ff03ff

def z1126 : W := mkw 0x12e6e6b7d5c0b770 0x3fc7ffffffc0fff0

def z1127 : W := mkw 0x10ff56ee6c000000 0x3ebf9fcffe000000

def z1128 : W := mkw 0x98ff76ff6c0401aa 0xffffffffffbc03ff

def z1129 : W := mkw 0x510822fffe0426dd 0xc20000fffe0003ff

def z1130 : W := mkw 0x10ca62ff6c000000 0x3ec7fffffe000000

def z1131 : W := mkw 0x02c2c0a0d1c0b770 0x35c3e0c071c0fff0

def z1132 : W := mkw 0x9a0822fffc0427fa 0xc20000fffe0003ff

def z1133 : W := mkw 0x98ff76ff6d5601aa 0x14bbffc1ff9c01c0

def z1134 : W := mkw 0x04f75d00003b4800 0x3dffff00007ffc00

def z1135 : W := mkw 0x4100890092a9ee55 0xc10000000063fe3f

def z1136 : W := mkw 0x101376136c000000 0x0c07ff0ffe000000

def z1137 : W := mkw 0x10ff76ff6d400120 0x3effffffff8001c0

def z1138 : W := mkw 0x10ff76ff6d520000 0x3effffffff9c0000

def z1139 : W := mkw 0x98ff76ff6c0401aa 0xfffffffffe6303ff

def z1140 : W := mkw 0x00c2e01191c0b650 0x37c3e0f1f1c0fff0

def z1141 : W := mkw 0x01199848baace2cc 0x3ffbf8c9fffcffcc

def z1142 : W := mkw 0x101376136c000000 0x2643ff31fe000000

def z1143 : W := mkw 0x8d3d1d4c2a3f488e 0xc83c1f0e0e3f000f

def z1144 : W := mkw 0x02e6e0b5d1c0b770 0x37c7e0f7f1c0fff0

def z1145 : W := mkw 0x04f7dda401fbd800 0x3dffff3601fffc00

def z1146 : W := mkw 0x05191d482a2d488c 0x08381f080e3c000c

def z1147 : W := mkw 0x02c2e0b1d1c0b770 0x3fc7e0fff1c0fff0

def z1148 : W := mkw 0x88ec00ec015601aa 0xffff80fff1ff03ff

def z1149 : W := mkw 0x0019325b2c040088 0xffffffffffff03ff

def z1150 : W := mkw 0x10f776136c000000 0x3effff3ffe000000

def z1151 : W := mkw 0x10ff76ff6c000000 0x1abf9ffffe000000

def z1152 : W := mkw 0x0024090000334800 0x2d7c7f00007ffc00

def z1153 : W := mkw 0x101376136c000000 0xef47ff3ffe63023f

def z1154 : W := mkw 0x98ff76ff6c120002 0xfefffffffe030003

def z1155 : W := mkw 0x0013540028000000 0x0403ff01fe000000

def z1156 : W := mkw 0x88ec00ec015601aa 0xfffc18ff8fff03ff

def z1157 : W := mkw 0x101376b36c000000 0x0603fff1fe000000

def z1158 : W := mkw 0x42c2e0b1d3c0b775 0xf7c3e0f1f1c0ffff

def z1159 : W := mkw 0x98ff76ff6c000122 0xfefffffffe000033

def z1160 : W := mkw 0x00c0a0b191c0a770 0x37c3e0f1f1c0fff0

def z1161 : W := mkw 0x4108225bae04269d 0xc200003f8e00023f

def z1162 : W := mkw 0x453d1f4a2e3f488d 0xc83c1f0e0e3f000f

def z1163 : W := mkw 0x0437dd0000bbd800 0x043bff00001cfc00

def z1164 : W := mkw 0x8cee44ec015611aa 0xfbfc00fe01ff03ff

def z1165 : W := mkw 0x16e667b745531d30 0x0044673600431c30

def z1166 : W := mkw 0x06c2e0b1d1dab770 0x37c3e0f1f1dcfff0

def z1167 : W := mkw 0x0000221384002610 0xef447f3f8e63fe3f

def z1168 : W := mkw 0x41199848baace6dd 0xffbb98c9ffbce3ff

def z1169 : W := mkw 0x02c2e0b1d1c0b770 0x3ffbe0f1f1fcfff0

def z1170 : W := mkw 0x0202e011d1c0b770 0x3783e0c1f1c0fff0

def z1171 : W := mkw 0x10ff76ff6c000000 0x3ebbffc9fe000000

def z1172 : W := mkw 0x0000090000214800 0x3dfc7f0001fffc00

def z1173 : W := mkw 0x98ff76ff6d56008a 0xffffffffffff000f

def z1174 : W := mkw 0x04351d00003b4800 0x0c3c7f00003ffc00

def z1175 : W := mkw 0x10ff76ff6c040088 0x3efffffffe0003cc

def z1176 : W := mkw 0x00c800e8014401a8 0xfbfc00fe01ff03ff

def z1177 : W := mkw 0x01199048ba8ca2cc 0x3ebb98c9ff9c03cc

def z1178 : W := mkw 0x04f7d50001db9800 0x35ffe70001dffc00

def z1179 : W := mkw 0x8ac2e0b5d1c0b772 0xf7c3e0f7f1c0fff3

def z1180 : W := mkw 0x05f7dd002bfbd804 0x3dffff000ffffc00

def z1181 : W := mkw 0x8ae6e0b5d1d2b772 0xffc7e0fff1e3ffff

def z1182 : W := mkw 0x02c2e0b1d1c0b770 0x3fc7fff1f1c0fff0

def z1183 : W := mkw 0x88ec00ec015601aa 0xfffc7ffe01ff03ff

def z1184 : W := mkw 0x01199948baadeacc 0xffffffffffffffff

def z1185 : W := mkw 0x02c2e011d1c0b650 0x37c3e0c1f1c0ffc0

def z1186 : W := mkw 0x04359d0001fbd800 0x2d7c7f0001fffc00

def z1187 : W := mkw 0x10ff76ff6d400120 0x3efffffffe400030

def z1188 : W := mkw 0x0000090082216a04 0xef447f3f8e63fe3f

def z1189 : W := mkw 0x01199848baace2cc 0xffbb98c9ffffe3ff

def z1190 : W := mkw 0x02c2e0b1d1c0b770 0x138380f1f1c0fff0

def z1191 : W := mkw 0x10fd16ee2c000000 0x3eff9ffffe000000

def z1192 : W := mkw 0x880800ec015601aa 0xfbb800fe01ff03ff

def z1193 : W := mkw 0x01199848baace2cc 0x3ebb98c9ff9ce1c0

def z1194 : W := mkw 0x10db76fb6c000000 0x3efbfff9fe000000

def z1195 : W := mkw 0xca00890093f7ffff 0xc100000001ffffff

def z1196 : W := mkw 0x00ff54ec28000000 0x3efffffffe000000

def z1197 : W := mkw 0x98ee44ec415601aa 0xfbfc00fe01ff03ff

def z1198 : W := mkw 0x00fd32ff2c000000 0x3efffffffe000000

def z1199 : W := mkw 0x00e400a001520120 0xfbfc00fe01ff03ff

def z1200 : W := mkw 0x04f7dd0001fbd800 0x1cbfff0001bffc00

def z1201 : W := mkw 0x101b76ff6c000000 0x2e47fffffe000000

def z1202 : W := mkw 0x8cf7dd0401fbd802 0xfdffff0601fffc03

def z1203 : W := mkw 0x42c089a093e1ff75 0xfbc400fe01e3ffff

def z1204 : W := mkw 0x101b765b6c040088 0x3fbbffc9ffbc03cc

def z1205 : W := mkw 0x01088048ba84a2cc 0x3fbb80c9ffbce3cc

def z1206 : W := mkw 0x88ee40ec015611aa 0xfbfc60fe01ff1fff

def z1207 : W := mkw 0x04f7dd0001fbd800 0xfdffff0e01fffc0f

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkA : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z1,z2,z3,z4,z5,z6]),(0,[z7,z3,z8,z4,z5,z9,z6]),(0,[z10,z2,z7,z3,z11,z5,z6]),(0,[z12,z2,z7,z3,z13,z5,z6]),(0,[z14,z7,z3,z15,z4,z5,z6]),(0,[z2,z7,z3,z16,z4,z5,z6]),(0,[z2,z17,z7,z3,z4,z5,z6]),(1,[z2,z7,z3,z18,z13,z6]),(0,[z2,z7,z3,z4,z5,z6,z19])],[(0,[z2,z7,z3,z4,z5,z6,z20]),(0,[z2,z7,z21,z22,z4,z5,z6]),(0,[z2,z7,z3,z4,z23,z5,z6])],[(0,[z2,z7,z3,z4,z5,z24,z6]),(0,[z14,z2,z7,z3,z25,z5,z6]),(0,[z2,z7,z3,z4,z5,z6,z26]),(0,[z27,z2,z7,z3,z4,z5,z6]),(0,[z2,z7,z3,z4,z5,z6,z28]),(0,[z2,z7,z3,z4,z5,z6,z29]),(0,[z2,z7,z3,z4,z30,z5,z6]),(0,[z2,z7,z31,z3,z4,z5,z6]),(0,[z2,z32,z7,z3,z4,z5,z6])],[(0,[z2,z7,z33,z3,z4,z5,z6]),(0,[z34,z2,z7,z3,z11,z5,z6]),(0,[z35,z2,z7,z3,z4,z5,z6]),(0,[z2,z7,z3,z11,z18,z5,z6])],[(0,[z36,z2,z7,z37,z4,z5,z6])],[(0,[z2,z7,z38,z3,z4,z5,z6]),(0,[z39,z40,z7,z3,z4,z5,z6]),(0,[z41,z2,z7,z3,z4,z9,z6]),(0,[z42,z2,z7,z3,z4,z5,z6]),(0,[z2,z7,z3,z43,z5,z6,z44])],[(0,[z2,z3,z22,z4,z5,z6,z45]),(0,[z2,z7,z46,z3,z4,z5,z6]),(0,[z2,z7,z47,z3,z4,z5,z6]),(0,[z2,z7,z3,z4,z43,z48,z6])],[(0,[z49,z50,z7,z3,z4,z5,z6]),(0,[z2,z7,z3,z4,z5,z51,z6]),(0,[z2,z7,z3,z4,z5,z52,z6])]],
   [[(0,[z53,z2,z7,z3,z4,z5,z6]),(0,[z54,z2,z7,z3,z4,z5,z6]),(0,[z2,z55,z3,z4,z56,z5,z6]),(0,[z2,z7,z21,z3,z4,z5,z6])],[(0,[z57,z2,z7,z3,z4,z5,z6]),(0,[z2,z7,z58,z3,z4,z5,z6]),(0,[z2,z7,z3,z59,z4,z5,z6])],[(0,[z2,z7,z3,z60,z5,z61,z6])],[(0,[z2,z7,z3,z62,z4,z5,z6]),(0,[z2,z7,z3,z63,z4,z5,z6]),(0,[z2,z7,z3,z4,z5,z64,z6])],[(0,[z65,z2,z7,z3,z4,z5,z6]),(0,[z66,z2,z7,z67,z3,z5,z6]),(0,[z2,z68,z7,z3,z4,z5,z6]),(0,[z2,z7,z3,z4,z5,z6,z6]),(0,[z14,z7,z3,z4,z5,z6,z69]),(0,[z2,z7,z3,z4,z5,z70,z6]),(0,[z71,z2,z7,z3,z4,z5,z6]),(0,[z2,z7,z21,z3,z5,z6,z44]),(0,[z72,z2,z7,z3,z5,z73,z6]),(0,[z54,z2,z7,z3,z5,z6,z44])],[(0,[z2,z7,z3,z4,z5,z6,z74]),(0,[z2,z7,z3,z4,z5,z75,z6]),(0,[z12,z2,z7,z3,z11,z5,z6]),(0,[z76,z2,z7,z3,z4,z5,z6])],[(0,[z2,z7,z3,z4,z77,z5,z6]),(0,[z7,z3,z4,z5,z9,z6,z69]),(0,[z2,z7,z3,z4,z5,z6,z78]),(0,[z2,z7,z79,z3,z4,z5,z6]),(0,[z72,z2,z7,z3,z4,z5,z6])],[(0,[z2,z7,z80,z3,z4,z5,z6]),(1,[z2,z81,z3,z4,z5,z6]),(0,[z2,z82,z7,z3,z4,z5,z6]),(0,[z2,z7,z83,z3,z4,z5,z6]),(0,[z72,z2,z7,z3,z4,z13,z6])]],
   [[(1,[z84,z2,z3,z4,z5,z6]),(0,[z2,z7,z3,z4,z85,z5,z6]),(0,[z2,z7,z3,z11,z5,z6,z86])],[(0,[z66,z2,z7,z3,z4,z5,z6]),(0,[z2,z7,z87,z4,z5,z88,z6]),(0,[z89,z2,z7,z3,z4,z5,z6]),(0,[z2,z7,z3,z4,z5,z90,z6]),(0,[z2,z7,z3,z4,z91,z5,z6])],[(0,[z2,z7,z92,z3,z11,z5,z6]),(1,[z2,z7,z3,z5,z93,z6]),(0,[z2,z94,z3,z4,z5,z95,z6]),(0,[z2,z7,z79,z3,z5,z6,z44]),(0,[z72,z2,z7,z3,z5,z6,z44]),(1,[z7,z3,z5,z6,z96,z44])],[(0,[z97,z10,z7,z3,z4,z5,z6]),(0,[z2,z7,z3,z4,z5,z98,z6]),(0,[z2,z7,z3,z4,z5,z99,z6]),(0,[z100,z2,z7,z3,z4,z5,z6]),(0,[z49,z101,z2,z7,z4,z5,z6]),(1,[z2,z47,z3,z4,z5,z6]),(0,[z102,z2,z7,z3,z11,z5,z6]),(0,[z2,z7,z3,z11,z5,z103,z6]),(0,[z2,z7,z3,z11,z5,z48,z6])],[(0,[z39,z2,z94,z3,z4,z5,z6]),(0,[z104,z2,z7,z3,z4,z5,z69]),(0,[z2,z7,z3,z4,z105,z5,z6]),(0,[z2,z7,z3,z11,z5,z95,z6]),(0,[z2,z7,z3,z4,z106,z5,z6]),(0,[z2,z7,z107,z3,z4,z5,z6])],[(0,[z66,z2,z7,z3,z5,z6,z44]),(1,[z14,z7,z3,z4,z5,z69]),(0,[z2,z7,z3,z4,z5,z108,z6]),(0,[z2,z7,z3,z4,z5,z73,z6]),(0,[z2,z7,z3,z4,z109,z5,z6]),(0,[z2,z7,z3,z11,z4,z5,z110]),(0,[z2,z7,z3,z4,z43,z5,z48])],[(0,[z1,z7,z92,z3,z4,z5,z6]),(0,[z10,z2,z7,z4,z5,z6,z86]),(0,[z2,z7,z3,z4,z5,z111,z6]),(0,[z2,z7,z3,z5,z112,z6,z44])],[(0,[z2,z7,z3,z4,z4,z5,z6]),(0,[z2,z7,z3,z4,z5,z113,z6]),(0,[z49,z114,z7,z3,z4,z5,z6]),(0,[z2,z7,z3,z4,z5,z6,z115])]],
   [[(1,[z116,z2,z7,z3,z5,z6]),(0,[z2,z7,z3,z4,z5,z117,z6]),(0,[z2,z7,z3,z4,z5,z118,z6]),(0,[z101,z2,z7,z4,z5,z6,z86]),(1,[z7,z3,z4,z5,z119,z6]),(1,[z120,z2,z7,z3,z5,z44]),(0,[z121,z2,z7,z3,z11,z5,z6])],[(0,[z122,z2,z7,z3,z4,z5,z6]),(0,[z2,z94,z3,z22,z4,z5,z6]),(0,[z101,z2,z7,z21,z4,z5,z6]),(0,[z2,z123,z7,z3,z4,z5,z6])],[(0,[z2,z7,z3,z4,z5,z6,z124]),(0,[z2,z7,z3,z4,z125,z5,z6]),(0,[z2,z7,z3,z4,z126,z5,z6]),(0,[z127,z2,z7,z3,z4,z5,z6]),(0,[z2,z128,z7,z22,z4,z5,z6]),(0,[z50,z2,z7,z3,z4,z5,z6]),(0,[z2,z7,z79,z3,z4,z129,z6])],[(0,[z1,z2,z7,z3,z4,z5,z6]),(0,[z2,z7,z3,z4,z130,z5,z6]),(0,[z2,z7,z3,z4,z131,z5,z6]),(0,[z2,z132,z7,z3,z4,z5,z6]),(0,[z2,z7,z3,z133,z4,z5,z6]),(0,[z2,z7,z3,z4,z5,z6,z44])],[(0,[z2,z7,z134,z3,z4,z5,z6]),(0,[z2,z7,z3,z5,z135,z6,z136])],[(0,[z2,z7,z3,z4,z5,z137,z6]),(0,[z2,z7,z3,z4,z5,z6,z138]),(0,[z139,z2,z7,z3,z4,z5,z6])],[(0,[z2,z7,z3,z140,z4,z5,z6]),(0,[z141,z2,z7,z3,z4,z5,z6]),(0,[z2,z142,z55,z3,z4,z5,z6]),(0,[z2,z7,z3,z143,z4,z5,z6]),(0,[z2,z7,z3,z4,z5,z144,z6])],[(0,[z1,z2,z7,z3,z5,z6,z44]),(1,[z145,z2,z7,z3,z4,z5]),(0,[z2,z7,z3,z4,z5,z146,z6]),(0,[z147,z2,z7,z3,z4,z5,z6]),(0,[z2,z132,z7,z3,z5,z6,z44]),(0,[z36,z2,z148,z3,z4,z5,z6])]],
   [[(0,[z1,z2,z3,z4,z5,z6,z45]),(0,[z2,z7,z3,z149,z4,z5,z6]),(0,[z12,z2,z7,z3,z150,z5,z6]),(1,[z2,z7,z87,z4,z5,z6]),(0,[z2,z7,z3,z4,z151,z5,z6])],[(0,[z2,z128,z7,z3,z4,z5,z6]),(0,[z2,z3,z4,z152,z5,z95,z6]),(0,[z2,z7,z3,z4,z5,z153,z6]),(0,[z154,z2,z7,z3,z4,z5,z6]),(0,[z155,z2,z7,z3,z4,z5,z6])],[(0,[z2,z7,z3,z4,z5,z156,z6]),(0,[z2,z7,z3,z157,z4,z5,z6]),(0,[z2,z94,z3,z4,z5,z61,z6]),(0,[z158,z2,z7,z3,z4,z5,z6]),(0,[z159,z2,z7,z3,z4,z5,z6]),(0,[z2,z7,z3,z160,z4,z5,z6]),(0,[z161,z2,z7,z3,z11,z5,z6])],[(0,[z162,z2,z7,z3,z4,z5,z6]),(0,[z2,z7,z3,z163,z4,z5,z6]),(0,[z0,z2,z55,z3,z4,z5,z6]),(0,[z164,z2,z7,z3,z11,z5,z6]),(0,[z165,z2,z7,z3,z11,z5,z6]),(0,[z2,z7,z21,z4,z5,z135,z6]),(0,[z166,z2,z7,z3,z11,z5,z6]),(1,[z2,z7,z3,z5,z6,z115])],[(0,[z2,z7,z3,z4,z5,z6,z167]),(0,[z2,z7,z3,z4,z5,z168,z6]),(1,[z2,z7,z67,z169,z5,z6]),(0,[z49,z2,z7,z79,z4,z5,z6]),(0,[z2,z7,z3,z170,z4,z5,z6]),(0,[z171,z2,z7,z3,z4,z5,z6]),(1,[z2,z7,z107,z4,z5,z6])],[(0,[z2,z7,z3,z4,z172,z5,z6]),(0,[z14,z12,z7,z3,z4,z5,z6]),(0,[z2,z7,z3,z11,z5,z9,z6]),(0,[z2,z128,z7,z3,z5,z6,z44]),(0,[z2,z7,z79,z3,z4,z112,z6]),(0,[z36,z173,z7,z3,z4,z5,z6])],[(0,[z2,z128,z3,z4,z5,z6,z45]),(0,[z2,z7,z174,z3,z4,z5,z6]),(0,[z2,z142,z7,z3,z13,z5,z6]),(0,[z2,z7,z4,z5,z112,z6,z86])],[(1,[z2,z3,z4,z125,z5,z6]),(0,[z2,z7,z3,z175,z4,z5,z6]),(1,[z0,z2,z3,z4,z95,z6])]],
   [[(0,[z2,z7,z176,z3,z4,z5,z6]),(0,[z10,z2,z7,z3,z4,z5,z6]),(0,[z2,z7,z3,z4,z5,z177,z6]),(0,[z165,z2,z7,z3,z178,z5,z6]),(0,[z2,z7,z3,z4,z5,z179,z6]),(0,[z7,z3,z4,z13,z5,z119,z6])],[(0,[z2,z7,z180,z3,z4,z5,z6]),(0,[z2,z7,z3,z4,z181,z5,z6]),(0,[z7,z3,z15,z4,z5,z9,z6]),(0,[z2,z7,z3,z4,z182,z5,z6]),(0,[z2,z7,z3,z5,z6,z44,z183]),(0,[z2,z7,z3,z4,z5,z184,z6])],[(0,[z2,z7,z3,z185,z4,z5,z6]),(0,[z2,z7,z3,z186,z4,z5,z6]),(0,[z2,z7,z3,z4,z5,z6,z187]),(0,[z2,z188,z7,z3,z4,z5,z6]),(0,[z189,z2,z7,z3,z4,z5,z6]),(0,[z101,z2,z7,z3,z4,z5,z6]),(1,[z2,z7,z21,z4,z5,z135])],[(0,[z2,z81,z7,z3,z4,z5,z6]),(0,[z2,z7,z190,z4,z129,z5,z6]),(0,[z34,z2,z7,z3,z4,z5,z6]),(0,[z2,z7,z3,z4,z5,z6,z191]),(0,[z2,z7,z3,z4,z5,z192,z6]),(0,[z193,z2,z7,z3,z4,z5,z6])],[(0,[z10,z2,z7,z3,z5,z6,z44]),(0,[z2,z7,z3,z194,z4,z5,z6]),(0,[z101,z2,z195,z3,z4,z5,z6]),(0,[z2,z7,z3,z196,z5,z48,z6])],[(0,[z1,z197,z2,z3,z4,z5,z6]),(0,[z2,z7,z3,z4,z5,z6,z198]),(1,[z2,z3,z149,z4,z5,z6]),(0,[z41,z7,z3,z4,z199,z5,z6]),(0,[z2,z55,z3,z4,z152,z5,z6]),(0,[z200,z2,z7,z3,z11,z5,z6])],[(0,[z2,z7,z3,z4,z5,z201,z6]),(0,[z2,z202,z7,z3,z4,z5,z6]),(0,[z2,z7,z3,z203,z4,z5,z6]),(0,[z204,z2,z7,z3,z4,z5,z6]),(0,[z101,z2,z7,z3,z5,z6,z44])],[(0,[z205,z2,z7,z3,z4,z5,z6]),(0,[z34,z2,z7,z3,z5,z6,z44]),(0,[z206,z2,z7,z3,z4,z5,z6]),(0,[z207,z2,z7,z3,z4,z5,z6]),(0,[z193,z2,z7,z3,z5,z6,z44]),(0,[z2,z7,z3,z4,z5,z6,z208])]],
   [[(0,[z12,z2,z7,z67,z3,z5,z6]),(1,[z66,z7,z3,z15,z5,z6]),(0,[z66,z2,z7,z3,z15,z5,z6]),(0,[z209,z2,z7,z3,z4,z5,z6]),(0,[z2,z7,z3,z4,z210,z5,z6]),(0,[z211,z2,z7,z3,z4,z5,z6])],[(1,[z2,z7,z3,z172,z5,z6]),(0,[z2,z7,z212,z3,z4,z5,z6]),(0,[z2,z7,z3,z4,z5,z213,z6])],[(0,[z2,z7,z3,z214,z4,z5,z6])],[(0,[z2,z7,z3,z4,z5,z215,z6]),(0,[z2,z142,z7,z3,z11,z5,z6])],[(0,[z40,z7,z92,z3,z4,z5,z6]),(0,[z2,z216,z7,z3,z4,z5,z6])],[(1,[z217,z2,z3,z4,z5,z6]),(0,[z218,z2,z7,z3,z4,z5,z6]),(0,[z2,z7,z3,z11,z13,z5,z6])],[(0,[z219,z2,z7,z3,z4,z5,z6]),(1,[z2,z7,z3,z5,z6,z187]),(0,[z2,z7,z3,z4,z5,z110,z6])],[(0,[z66,z7,z3,z15,z4,z5,z6]),(0,[z2,z220,z7,z3,z4,z5,z6]),(0,[z2,z7,z3,z4,z221,z5,z6]),(0,[z222,z2,z7,z3,z4,z5,z6]),(1,[z223,z2,z7,z3,z5,z6]),(0,[z2,z7,z3,z4,z178,z5,z6])]],
   [[(0,[z12,z165,z2,z7,z3,z5,z6]),(0,[z2,z7,z3,z4,z224,z5,z6]),(0,[z2,z7,z3,z4,z5,z6,z225]),(0,[z0,z2,z7,z3,z11,z5,z6]),(0,[z2,z7,z3,z4,z5,z6,z226]),(0,[z2,z7,z3,z4,z5,z6,z227]),(1,[z2,z3,z4,z5,z192,z6])],[(0,[z1,z2,z3,z4,z56,z5,z6]),(0,[z97,z2,z7,z3,z11,z5,z6]),(0,[z2,z7,z3,z4,z5,z6,z228]),(0,[z2,z7,z3,z4,z5,z6,z229]),(0,[z2,z7,z3,z4,z5,z215,z9]),(0,[z2,z7,z3,z230,z4,z5,z6])],[(0,[z2,z7,z92,z3,z4,z5,z6]),(0,[z2,z7,z3,z4,z5,z231,z6]),(0,[z2,z7,z3,z232,z4,z5,z6]),(0,[z2,z7,z3,z4,z5,z6,z233])],[(0,[z102,z2,z7,z3,z4,z5,z6]),(0,[z2,z7,z3,z4,z5,z6,z234])],[(0,[z235,z2,z7,z3,z4,z5,z6]),(0,[z236,z2,z7,z3,z4,z5,z6]),(0,[z2,z7,z3,z4,z5,z237,z6]),(0,[z66,z2,z7,z3,z238,z5,z6]),(0,[z2,z55,z190,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z61,z6,z45])],[(0,[z2,z7,z239,z3,z4,z5,z6]),(0,[z2,z7,z3,z11,z5,z135,z6])],[(0,[z2,z7,z92,z3,z5,z6,z44]),(0,[z240,z2,z7,z3,z4,z5,z6]),(0,[z197,z2,z3,z4,z5,z95,z6]),(0,[z2,z7,z148,z3,z4,z5,z6]),(0,[z2,z7,z3,z4,z5,z241,z6])],[(0,[z2,z2,z7,z3,z4,z5,z6]),(0,[z1,z2,z92,z3,z4,z5,z6]),(0,[z2,z7,z3,z242,z4,z5,z6]),(0,[z243,z2,z7,z3,z4,z5,z6]),(0,[z2,z7,z3,z4,z25,z5,z6]),(0,[z14,z2,z7,z3,z4,z5,z69]),(0,[z2,z7,z3,z4,z5,z6,z244])]],
   [[(0,[z2,z7,z3,z8,z11,z5,z6]),(0,[z2,z7,z3,z4,z5,z245,z6]),(0,[z246,z2,z7,z3,z4,z5,z6])],[(0,[z247,z2,z7,z3,z4,z5,z6]),(1,[z164,z2,z3,z4,z5,z45]),(0,[z248,z2,z7,z3,z4,z5,z6]),(0,[z2,z7,z3,z4,z5,z6,z249])],[(0,[z2,z7,z250,z3,z4,z5,z6]),(0,[z2,z7,z3,z4,z251,z5,z6]),(0,[z104,z7,z3,z4,z5,z9,z6]),(0,[z2,z7,z3,z4,z5,z252,z6]),(0,[z253,z2,z7,z3,z4,z5,z6]),(0,[z2,z7,z3,z11,z11,z5,z6])],[(0,[z254,z2,z7,z3,z4,z5,z6]),(0,[z2,z7,z3,z11,z199,z5,z6]),(0,[z2,z142,z7,z3,z238,z5,z6]),(0,[z2,z7,z3,z4,z5,z255,z6]),(1,[z256,z7,z3,z4,z5,z6])],[(0,[z2,z7,z3,z4,z257,z5,z6]),(0,[z2,z7,z3,z4,z5,z6,z258]),(0,[z259,z2,z7,z3,z4,z5,z6]),(0,[z2,z7,z3,z4,z5,z260,z6]),(0,[z72,z2,z32,z3,z4,z5,z6]),(0,[z2,z7,z3,z11,z5,z6,z261])],[(0,[z262,z2,z7,z3,z4,z5,z6]),(0,[z104,z41,z7,z3,z4,z5,z6]),(0,[z197,z2,z3,z22,z4,z5,z6]),(0,[z2,z7,z263,z3,z4,z5,z6]),(0,[z256,z2,z7,z3,z4,z5,z6]),(0,[z248,z2,z7,z3,z5,z6,z44])],[(1,[z1,z92,z3,z4,z5,z6]),(0,[z39,z2,z7,z3,z11,z5,z6]),(0,[z2,z264,z7,z3,z4,z5,z6]),(0,[z265,z2,z7,z3,z4,z5,z6]),(1,[z101,z2,z7,z4,z5,z86])],[(1,[z2,z7,z3,z266,z5,z6]),(0,[z36,z2,z7,z3,z267,z5,z6])]],
   [[(0,[z2,z7,z3,z4,z268,z5,z6]),(0,[z72,z66,z2,z7,z3,z5,z6]),(0,[z2,z7,z3,z4,z5,z269,z6]),(0,[z2,z7,z3,z4,z5,z270,z6]),(0,[z2,z7,z3,z4,z5,z6,z271]),(0,[z2,z7,z3,z4,z5,z272,z6]),(0,[z2,z7,z3,z4,z5,z6,z273])],[(0,[z2,z7,z274,z3,z4,z5,z6]),(0,[z2,z7,z3,z4,z5,z5,z6]),(1,[z2,z7,z3,z4,z5,z215]),(0,[z2,z7,z3,z275,z11,z5,z6])],[(0,[z161,z2,z7,z3,z4,z5,z6]),(0,[z276,z2,z7,z3,z4,z5,z6]),(0,[z120,z2,z7,z3,z11,z5,z6])],[(0,[z2,z7,z3,z4,z5,z277,z6]),(1,[z2,z7,z3,z25,z5,z6]),(0,[z2,z7,z3,z4,z5,z6,z278]),(0,[z2,z7,z3,z4,z279,z5,z6]),(0,[z164,z2,z7,z3,z4,z5,z6]),(0,[z165,z2,z7,z3,z4,z5,z6]),(0,[z166,z2,z7,z3,z4,z5,z6]),(0,[z2,z7,z3,z5,z73,z6,z44]),(1,[z2,z148,z3,z4,z5,z6]),(0,[z280,z2,z7,z3,z4,z5,z6])],[(1,[z10,z7,z281,z4,z5,z6]),(0,[z2,z7,z282,z3,z4,z5,z6]),(0,[z283,z2,z7,z3,z4,z5,z6]),(0,[z2,z7,z3,z4,z284,z5,z6]),(0,[z285,z2,z7,z3,z4,z5,z6]),(0,[z2,z7,z3,z4,z286,z5,z6])],[(0,[z2,z7,z3,z287,z4,z5,z6]),(0,[z288,z2,z7,z3,z4,z5,z6]),(0,[z289,z2,z7,z3,z4,z5,z6]),(0,[z290,z2,z7,z3,z4,z5,z6]),(0,[z2,z7,z3,z291,z4,z5,z6]),(1,[z2,z7,z3,z11,z5,z44])],[(0,[z292,z2,z7,z3,z4,z5,z6]),(0,[z2,z7,z293,z3,z4,z5,z6]),(0,[z2,z7,z294,z3,z4,z5,z6]),(0,[z2,z7,z3,z4,z295,z5,z6]),(0,[z2,z7,z3,z4,z5,z6,z296]),(0,[z161,z2,z7,z3,z5,z6,z44])],[(0,[z97,z2,z7,z4,z5,z6,z86]),(0,[z2,z7,z3,z4,z5,z297,z6]),(0,[z2,z3,z238,z4,z152,z5,z6]),(0,[z164,z2,z7,z3,z5,z6,z44]),(0,[z165,z2,z7,z3,z5,z6,z44]),(0,[z2,z7,z3,z4,z129,z5,z6])]],
   [[(0,[z2,z3,z4,z5,z298,z9,z6]),(0,[z164,z2,z3,z4,z5,z6,z45]),(0,[z2,z3,z4,z129,z5,z192,z6]),(0,[z2,z7,z3,z4,z5,z299,z6])],[(1,[z300,z2,z7,z4,z5,z6])],[(1,[z39,z40,z3,z4,z5,z6]),(0,[z301,z2,z7,z3,z4,z5,z6])],[(0,[z2,z7,z3,z4,z5,z302,z6]),(0,[z303,z2,z7,z3,z4,z9,z6]),(0,[z304,z2,z7,z3,z4,z5,z6]),(0,[z305,z2,z7,z3,z4,z5,z6]),(0,[z2,z7,z3,z306,z4,z5,z6]),(0,[z307,z2,z7,z3,z4,z5,z6]),(0,[z2,z7,z3,z4,z5,z308,z6])],[(0,[z12,z2,z7,z3,z15,z5,z6]),(0,[z2,z7,z3,z4,z5,z6,z309]),(0,[z2,z7,z3,z4,z5,z6,z310]),(0,[z2,z55,z7,z230,z4,z5,z6])],[(0,[z2,z7,z3,z11,z150,z5,z6]),(0,[z84,z2,z3,z4,z5,z9,z6]),(0,[z2,z7,z3,z311,z4,z5,z6]),(0,[z2,z7,z312,z3,z4,z5,z6]),(0,[z2,z313,z7,z3,z4,z5,z6])],[(0,[z2,z7,z3,z4,z314,z5,z6]),(0,[z34,z2,z7,z3,z238,z5,z6])],[(0,[z2,z7,z315,z3,z4,z5,z6]),(0,[z2,z7,z316,z3,z4,z5,z6]),(0,[z2,z7,z3,z4,z5,z317,z6]),(0,[z2,z7,z3,z4,z318,z5,z6]),(0,[z36,z2,z319,z3,z4,z5,z6])]],
   [[(1,[z2,z3,z4,z5,z6,z278]),(1,[z2,z7,z320,z4,z5,z6]),(0,[z2,z7,z3,z4,z5,z321,z6])],[(0,[z2,z7,z7,z3,z4,z5,z6]),(0,[z49,z97,z2,z7,z4,z5,z6]),(1,[z12,z7,z3,z150,z5,z6]),(0,[z7,z3,z15,z4,z150,z5,z6]),(0,[z322,z2,z7,z3,z4,z5,z6]),(0,[z2,z7,z3,z4,z5,z323,z6]),(0,[z2,z7,z3,z5,z6,z45,z44]),(0,[z2,z195,z7,z3,z4,z5,z6]),(1,[z2,z32,z3,z4,z5,z6]),(0,[z2,z7,z3,z5,z6,z44,z324])],[(0,[z10,z2,z7,z21,z4,z5,z6]),(0,[z2,z7,z281,z3,z11,z5,z6]),(0,[z325,z2,z7,z3,z4,z5,z6]),(0,[z2,z7,z3,z4,z5,z326,z6]),(0,[z327,z2,z7,z3,z4,z5,z6]),(0,[z2,z328,z3,z4,z129,z5,z6]),(0,[z2,z329,z7,z3,z4,z5,z6])],[(0,[z2,z7,z3,z4,z5,z330,z6]),(0,[z2,z142,z7,z3,z4,z5,z6]),(0,[z2,z7,z3,z4,z5,z6,z331]),(0,[z2,z7,z3,z4,z5,z6,z332])],[(0,[z10,z2,z7,z281,z4,z5,z6]),(1,[z72,z2,z7,z3,z73,z6])],[(0,[z2,z7,z3,z4,z333,z5,z6]),(0,[z303,z7,z3,z4,z5,z9,z6]),(0,[z2,z7,z3,z22,z11,z5,z6]),(0,[z2,z7,z3,z4,z5,z334,z6]),(0,[z335,z7,z3,z4,z5,z6,z44]),(1,[z2,z7,z3,z4,z43,z48])],[(0,[z1,z2,z3,z4,z152,z5,z6]),(0,[z2,z7,z3,z336,z4,z5,z6]),(0,[z2,z7,z4,z5,z88,z6,z26]),(0,[z2,z7,z3,z4,z5,z6,z45]),(0,[z2,z7,z337,z3,z4,z5,z6])],[(0,[z2,z7,z3,z238,z4,z5,z6]),(0,[z2,z142,z7,z3,z5,z6,z44]),(0,[z2,z7,z3,z4,z338,z5,z6]),(0,[z2,z7,z3,z11,z5,z6,z6])]],
   [[(0,[z2,z40,z7,z3,z339,z5,z6]),(0,[z12,z2,z7,z3,z238,z5,z6]),(0,[z303,z41,z7,z3,z4,z5,z6]),(0,[z2,z7,z3,z4,z340,z5,z6]),(0,[z341,z2,z7,z3,z4,z5,z6]),(0,[z0,z2,z7,z3,z4,z5,z6]),(0,[z2,z7,z3,z56,z5,z6,z44]),(0,[z2,z7,z3,z4,z5,z112,z6]),(0,[z2,z7,z3,z5,z6,z342,z44]),(0,[z2,z319,z7,z3,z4,z5,z6])],[(0,[z2,z7,z3,z343,z4,z5,z6]),(0,[z97,z2,z7,z3,z4,z5,z6]),(0,[z2,z7,z87,z3,z4,z5,z6]),(0,[z344,z2,z7,z3,z4,z5,z6])],[(0,[z2,z7,z3,z4,z345,z5,z6]),(0,[z2,z55,z7,z3,z4,z95,z6]),(0,[z346,z2,z7,z3,z4,z5,z6]),(0,[z7,z3,z4,z5,z6,z96,z44])],[(0,[z197,z2,z7,z190,z4,z5,z6]),(0,[z2,z7,z3,z238,z5,z6,z44]),(0,[z347,z2,z7,z3,z4,z5,z6]),(0,[z348,z2,z7,z3,z4,z5,z6])],[(0,[z2,z349,z7,z3,z4,z5,z6]),(0,[z2,z7,z3,z350,z4,z5,z6]),(0,[z0,z2,z7,z3,z5,z6,z44]),(0,[z2,z7,z3,z351,z4,z5,z6]),(0,[z2,z328,z7,z3,z4,z5,z6])],[(0,[z1,z2,z142,z3,z4,z5,z6]),(0,[z97,z2,z7,z3,z5,z6,z44]),(0,[z2,z7,z3,z15,z4,z5,z6]),(1,[z2,z7,z3,z196,z5,z6])],[(1,[z2,z7,z3,z4,z5,z6]),(0,[z352,z2,z7,z3,z4,z5,z6]),(0,[z12,z66,z7,z3,z4,z5,z6]),(0,[z2,z7,z3,z4,z5,z353,z6]),(0,[z2,z7,z3,z354,z4,z5,z6]),(0,[z2,z7,z3,z355,z4,z5,z6]),(0,[z2,z7,z356,z3,z4,z5,z6]),(0,[z2,z7,z3,z4,z5,z6,z357])],[(0,[z164,z2,z7,z3,z358,z5,z6]),(0,[z2,z359,z7,z3,z4,z5,z6]),(0,[z2,z7,z3,z4,z267,z5,z6])]],
   [[(0,[z360,z2,z7,z3,z4,z5,z6]),(0,[z2,z7,z3,z8,z4,z5,z6]),(0,[z41,z2,z7,z3,z4,z199,z6]),(0,[z361,z2,z7,z3,z4,z5,z6]),(0,[z362,z2,z7,z3,z4,z5,z6]),(1,[z2,z195,z3,z4,z5,z6]),(0,[z2,z7,z3,z11,z5,z73,z6]),(0,[z2,z7,z3,z11,z109,z5,z6])],[(0,[z2,z7,z3,z4,z5,z363,z6]),(0,[z2,z7,z3,z15,z5,z6,z44]),(0,[z364,z2,z7,z3,z4,z5,z6]),(0,[z2,z7,z3,z18,z13,z5,z6]),(0,[z2,z7,z3,z4,z5,z6,z365])],[(0,[z2,z7,z22,z4,z5,z6,z86]),(0,[z2,z7,z3,z4,z5,z6,z183]),(0,[z2,z7,z3,z11,z4,z5,z6]),(1,[z2,z7,z3,z5,z6,z44])],[(0,[z10,z7,z281,z3,z4,z5,z6])],[(0,[z2,z7,z3,z4,z5,z366,z6]),(0,[z2,z7,z3,z8,z5,z6,z44]),(1,[z2,z55,z3,z4,z56,z6]),(0,[z165,z2,z7,z3,z169,z5,z6]),(0,[z2,z7,z3,z4,z5,z6,z367]),(0,[z2,z7,z3,z368,z4,z5,z6])],[(0,[z1,z2,z190,z3,z4,z5,z6]),(0,[z2,z7,z3,z4,z5,z369,z6]),(0,[z2,z94,z55,z3,z4,z5,z6]),(0,[z2,z7,z3,z4,z5,z6,z370]),(0,[z2,z7,z371,z3,z4,z5,z6]),(0,[z2,z7,z3,z372,z4,z5,z6]),(0,[z2,z7,z3,z4,z5,z6,z373]),(0,[z2,z173,z7,z3,z4,z5,z6]),(1,[z211,z7,z3,z4,z5,z6])],[(0,[z39,z2,z7,z3,z4,z5,z6]),(0,[z2,z374,z7,z3,z4,z5,z6]),(0,[z34,z2,z3,z4,z152,z5,z6]),(0,[z2,z7,z3,z375,z4,z5,z6]),(0,[z2,z7,z3,z4,z5,z6,z376]),(0,[z2,z7,z3,z377,z4,z5,z6]),(0,[z2,z7,z3,z11,z5,z6,z44])],[(0,[z378,z2,z7,z3,z4,z5,z6]),(0,[z379,z2,z7,z3,z4,z5,z6]),(0,[z2,z7,z3,z4,z380,z5,z6]),(1,[z2,z7,z3,z336,z5,z6]),(0,[z2,z381,z7,z3,z4,z5,z6]),(0,[z2,z3,z4,z56,z5,z95,z6]),(0,[z2,z382,z7,z3,z4,z5,z6])]],
   [[(0,[z2,z55,z7,z3,z4,z56,z6]),(0,[z2,z7,z3,z4,z5,z383,z6]),(1,[z2,z328,z3,z4,z5,z6])],[(0,[z2,z7,z3,z275,z4,z5,z6]),(0,[z2,z7,z3,z4,z5,z6,z69]),(1,[z197,z2,z22,z4,z5,z6]),(0,[z49,z2,z7,z190,z4,z5,z6]),(0,[z2,z7,z371,z3,z5,z6,z44])],[(0,[z2,z7,z3,z4,z384,z5,z6]),(0,[z39,z2,z7,z3,z5,z6,z44]),(0,[z2,z385,z7,z3,z4,z5,z6]),(0,[z386,z2,z7,z3,z4,z5,z6]),(0,[z387,z2,z7,z3,z4,z5,z6]),(0,[z2,z7,z3,z4,z5,z6,z388]),(0,[z120,z2,z7,z3,z4,z5,z6])],[(0,[z39,z2,z3,z4,z5,z6,z45]),(0,[z2,z7,z3,z4,z389,z5,z6]),(0,[z116,z2,z7,z3,z4,z5,z6]),(0,[z2,z7,z67,z3,z11,z5,z6]),(0,[z390,z2,z7,z3,z4,z5,z6]),(1,[z2,z7,z37,z4,z5,z6])],[(0,[z2,z7,z3,z4,z5,z391,z6]),(0,[z2,z7,z3,z4,z43,z5,z261])],[(0,[z12,z7,z3,z4,z5,z88,z6]),(0,[z2,z7,z3,z4,z5,z392,z6]),(0,[z49,z2,z7,z4,z5,z112,z6]),(0,[z393,z2,z7,z3,z4,z5,z6])],[(0,[z2,z7,z394,z3,z4,z5,z6]),(0,[z2,z7,z3,z4,z5,z395,z6]),(0,[z2,z7,z3,z4,z396,z5,z6]),(0,[z397,z2,z7,z3,z4,z5,z6]),(0,[z120,z2,z7,z3,z5,z6,z44])],[(0,[z398,z2,z7,z3,z4,z5,z6]),(0,[z2,z7,z3,z4,z56,z5,z6]),(0,[z223,z2,z7,z3,z4,z5,z6]),(0,[z2,z7,z3,z4,z5,z399,z6])]],
   [[(0,[z400,z2,z7,z3,z4,z5,z6]),(0,[z2,z7,z3,z401,z4,z5,z6]),(0,[z2,z7,z3,z4,z5,z402,z6]),(0,[z12,z2,z7,z3,z4,z5,z6]),(0,[z145,z2,z7,z3,z4,z5,z6]),(0,[z2,z7,z3,z4,z5,z6,z403]),(0,[z404,z2,z7,z3,z4,z5,z6])],[(0,[z49,z2,z7,z3,z11,z5,z6]),(0,[z2,z7,z405,z3,z4,z5,z6]),(0,[z2,z7,z3,z4,z5,z6,z406])],[(0,[z2,z81,z3,z15,z4,z5,z6]),(0,[z2,z7,z3,z4,z407,z5,z6]),(0,[z2,z7,z3,z5,z110,z6,z44])],[(0,[z408,z2,z7,z3,z4,z5,z6]),(0,[z2,z7,z3,z409,z4,z5,z6])],[(0,[z410,z2,z7,z3,z4,z5,z6]),(0,[z411,z2,z7,z3,z4,z5,z6]),(0,[z12,z2,z7,z3,z5,z6,z44])],[(0,[z2,z7,z3,z4,z5,z412,z6]),(0,[z2,z7,z3,z4,z5,z103,z6]),(0,[z36,z2,z7,z3,z4,z5,z48])],[(0,[z145,z2,z7,z3,z4,z5,z9])],[(0,[z2,z7,z3,z4,z5,z6,z413]),(0,[z2,z7,z3,z4,z5,z88,z6]),(0,[z2,z7,z3,z4,z5,z414,z6]),(0,[z2,z415,z7,z3,z4,z5,z6])]],
   [[(1,[z104,z7,z3,z4,z5,z88]),(0,[z416,z2,z7,z3,z4,z5,z6])],[(0,[z2,z7,z3,z4,z5,z6,z417]),(0,[z120,z2,z7,z3,z4,z5,z44]),(0,[z335,z2,z7,z3,z4,z5,z6])],[(0,[z2,z7,z281,z3,z4,z5,z6]),(0,[z217,z2,z7,z3,z4,z5,z6]),(0,[z2,z7,z3,z4,z5,z6,z418]),(1,[z2,z7,z3,z358,z5,z6]),(0,[z2,z94,z7,z3,z11,z5,z6])],[(0,[z2,z7,z190,z3,z11,z5,z6]),(0,[z121,z2,z7,z3,z4,z5,z6]),(1,[z2,z7,z3,z5,z399,z6]),(0,[z2,z7,z3,z196,z4,z5,z6])],[(0,[z49,z10,z2,z7,z4,z5,z6]),(0,[z2,z7,z3,z5,z9,z6,z44]),(0,[z2,z7,z3,z4,z5,z6,z419]),(0,[z2,z7,z3,z4,z420,z5,z6]),(0,[z2,z7,z3,z4,z421,z5,z6])],[(0,[z2,z7,z3,z422,z4,z5,z6]),(0,[z2,z7,z3,z4,z5,z6,z423]),(0,[z165,z66,z2,z7,z3,z5,z6]),(0,[z335,z2,z7,z3,z5,z6,z44])],[(0,[z424,z2,z7,z3,z4,z5,z6]),(1,[z97,z7,z8,z4,z5,z6]),(0,[z2,z7,z281,z3,z5,z6,z44]),(0,[z2,z7,z425,z3,z4,z5,z6])],[(0,[z2,z7,z3,z4,z5,z6,z426]),(0,[z104,z2,z7,z3,z11,z5,z6]),(0,[z427,z2,z7,z3,z4,z5,z6]),(0,[z2,z7,z3,z4,z428,z5,z6])]],
   [[(0,[z429,z2,z7,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z95,z6,z45]),(0,[z2,z7,z3,z430,z4,z5,z6])],[(0,[z2,z431,z7,z3,z4,z5,z6]),(0,[z2,z7,z3,z11,z15,z5,z6]),(0,[z2,z7,z3,z4,z5,z432,z6]),(0,[z433,z2,z7,z3,z4,z5,z6]),(1,[z50,z7,z3,z4,z5,z6])],[(0,[z1,z2,z40,z3,z4,z5,z6]),(0,[z97,z7,z3,z8,z4,z5,z6]),(0,[z2,z7,z3,z4,z5,z6,z434]),(0,[z2,z7,z3,z11,z178,z5,z6]),(0,[z2,z7,z4,z129,z5,z112,z6])],[(0,[z2,z7,z3,z163,z5,z88,z6]),(0,[z2,z190,z3,z22,z4,z5,z6]),(0,[z2,z7,z21,z79,z4,z5,z6])],[(0,[z2,z7,z3,z435,z4,z5,z6]),(0,[z39,z2,z3,z4,z56,z5,z6]),(0,[z2,z7,z3,z3,z4,z5,z6]),(0,[z436,z2,z7,z3,z4,z5,z6]),(0,[z2,z7,z3,z4,z437,z5,z6]),(0,[z2,z438,z7,z3,z4,z5,z6]),(0,[z2,z7,z3,z169,z11,z5,z6])],[(0,[z36,z2,z7,z3,z439,z5,z6])],[(0,[z2,z7,z3,z4,z440,z5,z6]),(0,[z441,z2,z7,z3,z4,z5,z6]),(0,[z2,z7,z3,z4,z5,z442,z6]),(0,[z2,z7,z3,z4,z5,z61,z6]),(0,[z2,z7,z79,z4,z129,z5,z6]),(0,[z2,z7,z3,z4,z5,z6,z342]),(0,[z2,z7,z3,z4,z443,z5,z6])],[(0,[z2,z7,z3,z4,z5,z444,z6]),(0,[z2,z7,z3,z4,z5,z9,z6]),(0,[z2,z7,z3,z4,z5,z445,z6]),(0,[z2,z7,z3,z4,z43,z5,z6]),(0,[z2,z7,z3,z4,z5,z6,z446])]],
   [[(0,[z2,z7,z3,z5,z61,z6,z44]),(0,[z2,z7,z3,z447,z4,z5,z6]),(0,[z2,z7,z448,z3,z4,z5,z6])],[(0,[z217,z2,z3,z8,z4,z5,z6]),(0,[z2,z7,z3,z4,z5,z6,z449]),(0,[z72,z34,z2,z7,z3,z5,z6]),(1,[z2,z7,z3,z450,z5,z6])],[(0,[z39,z2,z92,z3,z4,z5,z6]),(1,[z451,z2,z7,z3,z5,z6]),(0,[z2,z7,z3,z452,z4,z5,z6]),(1,[z303,z7,z3,z4,z9,z6]),(0,[z2,z7,z3,z453,z4,z5,z6]),(0,[z2,z7,z3,z4,z5,z454,z6]),(0,[z2,z7,z3,z4,z5,z455,z6]),(0,[z2,z7,z3,z4,z456,z5,z6])],[(0,[z2,z7,z3,z457,z4,z5,z6]),(0,[z2,z458,z7,z3,z4,z5,z6]),(0,[z97,z2,z7,z21,z4,z5,z6]),(0,[z300,z2,z7,z3,z4,z5,z6]),(0,[z7,z3,z4,z5,z88,z6,z69]),(0,[z459,z2,z7,z3,z4,z5,z6]),(0,[z460,z2,z7,z3,z4,z5,z6]),(0,[z2,z7,z3,z60,z4,z5,z6])],[(0,[z2,z7,z3,z4,z5,z461,z6]),(0,[z462,z2,z7,z3,z4,z5,z6]),(0,[z2,z7,z3,z129,z5,z6,z44]),(0,[z2,z7,z3,z4,z5,z6,z136]),(1,[z173,z7,z3,z4,z5,z6]),(0,[z2,z7,z4,z5,z6,z249,z261])],[(0,[z97,z2,z7,z281,z4,z5,z6]),(0,[z463,z2,z7,z3,z4,z5,z6]),(0,[z2,z7,z21,z190,z4,z5,z6]),(0,[z2,z7,z3,z11,z238,z5,z6]),(0,[z2,z7,z3,z4,z464,z5,z6])],[(0,[z465,z2,z7,z3,z4,z5,z6]),(0,[z66,z2,z7,z3,z152,z5,z6]),(0,[z300,z2,z7,z4,z5,z9,z6]),(0,[z466,z2,z7,z3,z4,z5,z6]),(0,[z2,z7,z3,z4,z5,z467,z6]),(0,[z164,z2,z7,z468,z4,z5,z6])],[(0,[z41,z2,z7,z3,z11,z5,z6]),(0,[z101,z2,z7,z3,z421,z5,z6]),(0,[z2,z7,z469,z3,z4,z5,z6])]],
   [[(0,[z1,z39,z7,z3,z4,z5,z6]),(1,[z2,z142,z3,z238,z5,z6]),(0,[z2,z7,z3,z4,z5,z6,z470]),(0,[z101,z2,z7,z3,z450,z5,z6]),(0,[z200,z2,z7,z3,z4,z5,z6])],[(0,[z2,z7,z3,z4,z471,z5,z6]),(0,[z197,z2,z55,z3,z4,z5,z6]),(0,[z2,z7,z190,z4,z5,z6,z86]),(0,[z2,z7,z3,z5,z95,z6,z44]),(1,[z114,z7,z3,z4,z5,z6]),(0,[z2,z7,z3,z4,z5,z472,z6]),(0,[z2,z7,z3,z473,z11,z5,z6]),(0,[z2,z7,z3,z37,z4,z5,z6])],[(0,[z2,z7,z3,z4,z5,z6,z324])],[(0,[z2,z7,z67,z3,z4,z5,z6]),(0,[z2,z7,z3,z4,z474,z5,z6]),(0,[z2,z475,z7,z3,z4,z5,z6])],[(0,[z2,z7,z3,z4,z5,z476,z6]),(0,[z477,z2,z7,z3,z4,z5,z6]),(0,[z2,z478,z7,z3,z4,z5,z6]),(0,[z479,z2,z7,z3,z4,z5,z6]),(0,[z2,z7,z3,z4,z152,z5,z6])],[(0,[z2,z7,z3,z480,z4,z5,z6]),(0,[z164,z2,z7,z3,z4,z5,z45])],[(0,[z2,z7,z3,z4,z5,z481,z6]),(0,[z164,z2,z7,z157,z4,z5,z6]),(0,[z2,z7,z3,z4,z5,z482,z6])],[(0,[z483,z2,z7,z3,z4,z5,z6]),(0,[z2,z7,z3,z4,z484,z5,z6]),(0,[z2,z7,z67,z3,z5,z6,z44]),(0,[z485,z2,z7,z3,z4,z5,z6]),(0,[z2,z7,z3,z18,z4,z13,z6]),(0,[z2,z7,z3,z11,z286,z5,z6]),(0,[z36,z2,z7,z3,z4,z6,z261])]],
   [[(0,[z2,z7,z3,z4,z486,z5,z6]),(0,[z2,z7,z3,z4,z5,z487,z6]),(0,[z2,z7,z3,z450,z4,z5,z6]),(1,[z2,z7,z3,z5,z6,z136]),(0,[z2,z7,z3,z4,z5,z6,z488])],[(0,[z2,z40,z7,z3,z172,z5,z6]),(0,[z2,z7,z3,z489,z4,z5,z6]),(0,[z2,z94,z7,z3,z4,z5,z61]),(0,[z49,z2,z7,z3,z4,z5,z6]),(0,[z2,z7,z3,z4,z5,z6,z490]),(0,[z2,z7,z3,z4,z491,z5,z6])],[(0,[z2,z7,z492,z3,z4,z5,z6]),(0,[z493,z2,z7,z3,z4,z5,z6]),(0,[z303,z2,z7,z3,z11,z5,z6]),(0,[z2,z3,z4,z5,z88,z6,z278]),(0,[z2,z7,z3,z4,z494,z5,z6]),(0,[z2,z7,z3,z11,z129,z5,z6]),(0,[z2,z495,z7,z3,z11,z5,z6])],[(0,[z496,z2,z7,z3,z4,z5,z6]),(0,[z2,z7,z3,z4,z5,z6,z497]),(0,[z498,z2,z7,z3,z4,z5,z6]),(0,[z2,z7,z79,z3,z11,z5,z6]),(0,[z2,z7,z3,z4,z5,z6,z499]),(0,[z2,z7,z3,z5,z135,z6,z44]),(0,[z2,z500,z7,z3,z4,z5,z6])],[(0,[z2,z142,z3,z238,z4,z5,z6]),(0,[z2,z501,z7,z3,z4,z5,z6]),(0,[z2,z7,z3,z4,z5,z6,z502])],[(0,[z503,z2,z7,z3,z4,z5,z6]),(0,[z72,z12,z2,z7,z3,z5,z6]),(1,[z41,z7,z3,z4,z199,z6]),(0,[z2,z7,z3,z4,z5,z6,z504]),(0,[z2,z7,z3,z456,z5,z6,z44])],[(0,[z2,z7,z3,z4,z505,z5,z6]),(0,[z2,z506,z7,z3,z4,z5,z6]),(0,[z2,z3,z15,z4,z125,z5,z6]),(0,[z507,z2,z7,z3,z4,z5,z6]),(1,[z2,z7,z3,z11,z5,z110])],[(0,[z2,z7,z3,z508,z4,z5,z6]),(0,[z2,z7,z3,z4,z509,z5,z6]),(0,[z2,z7,z3,z4,z5,z135,z6]),(0,[z72,z2,z7,z3,z18,z5,z6])]],
   [[(0,[z451,z2,z7,z3,z8,z5,z6]),(0,[z10,z2,z7,z4,z129,z5,z6]),(0,[z2,z7,z3,z4,z510,z5,z6])],[(0,[z2,z7,z4,z5,z270,z9,z6]),(0,[z2,z511,z7,z3,z4,z5,z6])],[(0,[z512,z2,z7,z3,z4,z5,z6]),(0,[z513,z2,z7,z3,z4,z5,z6]),(0,[z2,z94,z7,z3,z4,z5,z6]),(0,[z101,z2,z7,z4,z129,z5,z6])],[(0,[z2,z7,z190,z3,z4,z5,z6]),(0,[z36,z2,z7,z3,z4,z43,z6])],[(0,[z514,z2,z7,z3,z4,z5,z6])],[(0,[z2,z7,z3,z4,z199,z5,z6]),(0,[z36,z104,z2,z7,z3,z4,z5]),(0,[z2,z7,z3,z4,z515,z5,z6]),(0,[z2,z7,z3,z18,z4,z73,z6])],[(0,[z2,z40,z7,z3,z11,z5,z6]),(0,[z197,z2,z7,z3,z11,z5,z6]),(0,[z2,z128,z7,z190,z4,z5,z6]),(0,[z2,z94,z7,z3,z5,z6,z44])],[(0,[z516,z2,z7,z3,z4,z5,z6]),(0,[z104,z2,z7,z3,z4,z5,z6]),(0,[z2,z7,z190,z3,z5,z6,z44]),(0,[z2,z7,z3,z4,z517,z5,z6])]],
   [[(0,[z2,z7,z3,z4,z518,z5,z6]),(0,[z34,z2,z7,z3,z152,z5,z6]),(0,[z101,z2,z519,z3,z4,z5,z6]),(0,[z2,z7,z3,z520,z4,z5,z6]),(0,[z2,z7,z3,z5,z6,z44,z261]),(0,[z2,z7,z3,z4,z5,z6,z521])],[(0,[z39,z2,z3,z4,z152,z5,z6]),(0,[z522,z2,z7,z3,z4,z5,z6]),(0,[z2,z7,z523,z3,z4,z5,z6]),(0,[z2,z524,z7,z3,z4,z5,z6]),(1,[z2,z7,z468,z4,z5,z6]),(0,[z2,z7,z3,z11,z5,z6,z45])],[(0,[z2,z7,z3,z4,z525,z5,z6]),(0,[z2,z7,z3,z4,z5,z526,z6]),(0,[z14,z2,z7,z3,z11,z5,z6]),(0,[z197,z2,z128,z3,z4,z5,z6]),(0,[z2,z527,z7,z3,z4,z5,z6]),(1,[z2,z7,z79,z4,z129,z6])],[(0,[z2,z7,z528,z3,z4,z5,z6]),(0,[z14,z2,z7,z3,z4,z43,z5]),(0,[z104,z2,z7,z3,z5,z6,z44]),(0,[z529,z2,z7,z3,z4,z5,z6]),(0,[z165,z2,z7,z4,z178,z5,z6]),(0,[z2,z7,z4,z5,z135,z6,z86]),(0,[z2,z7,z3,z143,z11,z5,z6])],[(0,[z2,z7,z3,z530,z4,z5,z6]),(0,[z2,z7,z531,z3,z4,z5,z6]),(0,[z2,z532,z7,z3,z4,z5,z6]),(0,[z533,z2,z7,z3,z4,z5,z6]),(0,[z2,z7,z3,z169,z4,z5,z6]),(0,[z2,z7,z169,z4,z178,z5,z6]),(0,[z2,z7,z3,z170,z5,z135,z6])],[(0,[z534,z2,z7,z3,z4,z5,z6]),(0,[z2,z7,z3,z4,z5,z535,z6]),(0,[z2,z7,z3,z4,z536,z5,z6]),(0,[z2,z114,z7,z3,z4,z5,z6]),(0,[z2,z7,z3,z4,z5,z6,z537]),(0,[z36,z2,z7,z107,z4,z5,z6])],[(0,[z538,z2,z7,z3,z4,z5,z6]),(0,[z303,z2,z7,z3,z4,z199,z6]),(0,[z2,z128,z190,z3,z4,z5,z6]),(0,[z539,z2,z7,z3,z4,z5,z6]),(0,[z2,z7,z3,z4,z5,z540,z6]),(0,[z2,z7,z3,z4,z541,z5,z6]),(1,[z2,z7,z3,z267,z5,z6])],[(0,[z2,z7,z3,z266,z8,z5,z6]),(0,[z2,z7,z3,z542,z4,z5,z6])]],
   [[(0,[z543,z2,z7,z3,z4,z5,z6]),(0,[z39,z2,z142,z3,z4,z5,z6]),(0,[z34,z2,z142,z3,z4,z5,z6]),(0,[z2,z7,z3,z169,z5,z6,z44])],[(0,[z544,z2,z7,z3,z4,z5,z6]),(0,[z545,z2,z7,z3,z4,z5,z6]),(0,[z2,z7,z3,z4,z5,z546,z6]),(0,[z2,z7,z3,z547,z4,z5,z6]),(1,[z2,z7,z157,z4,z5,z6]),(0,[z2,z7,z3,z4,z5,z6,z548]),(0,[z2,z7,z21,z3,z4,z5,z86])],[(0,[z451,z2,z7,z3,z4,z5,z6]),(0,[z12,z2,z7,z3,z152,z5,z6]),(0,[z2,z7,z3,z549,z4,z5,z6]),(0,[z2,z7,z3,z4,z5,z550,z6])],[(0,[z2,z7,z3,z4,z5,z551,z6]),(0,[z10,z7,z3,z4,z5,z9,z6]),(0,[z552,z2,z7,z3,z4,z5,z6]),(0,[z2,z7,z3,z4,z5,z553,z6]),(0,[z2,z7,z3,z4,z554,z5,z6]),(0,[z2,z7,z3,z4,z5,z555,z6]),(0,[z556,z2,z7,z3,z4,z5,z6]),(0,[z2,z7,z67,z3,z178,z5,z6]),(0,[z72,z2,z47,z3,z4,z5,z6]),(0,[z2,z7,z3,z4,z5,z557,z6]),(0,[z2,z7,z3,z4,z5,z6,z96])],[(0,[z2,z7,z558,z3,z4,z5,z6]),(0,[z2,z7,z3,z4,z559,z5,z6]),(0,[z560,z2,z7,z3,z4,z5,z6]),(0,[z2,z7,z561,z3,z4,z5,z6]),(0,[z2,z7,z3,z562,z4,z5,z6]),(0,[z164,z2,z7,z3,z563,z5,z6]),(0,[z49,z2,z7,z4,z5,z135,z6]),(0,[z564,z2,z7,z3,z4,z5,z6]),(0,[z2,z7,z3,z4,z5,z565,z6]),(0,[z101,z2,z7,z3,z4,z5,z135]),(0,[z2,z7,z3,z11,z4,z5,z44])],[(0,[z2,z3,z149,z8,z4,z5,z6]),(0,[z2,z7,z566,z3,z4,z5,z6]),(0,[z2,z7,z3,z4,z5,z6,z86])],[(0,[z10,z41,z7,z3,z4,z5,z6]),(0,[z2,z7,z3,z4,z5,z6,z567]),(0,[z568,z2,z7,z3,z4,z5,z6])],[(0,[z2,z7,z3,z4,z150,z5,z6]),(0,[z41,z2,z7,z3,z4,z5,z6]),(0,[z101,z2,z7,z3,z11,z5,z6])]],
   [[(0,[z39,z2,z190,z3,z4,z5,z6]),(0,[z2,z7,z3,z4,z5,z298,z6]),(0,[z2,z7,z569,z3,z4,z5,z6]),(0,[z2,z7,z3,z4,z570,z5,z6]),(0,[z2,z7,z3,z4,z571,z5,z6]),(0,[z72,z2,z142,z7,z3,z5,z6]),(0,[z2,z7,z3,z4,z5,z572,z6]),(1,[z2,z94,z3,z4,z5,z61]),(0,[z2,z7,z3,z4,z5,z48,z6]),(0,[z2,z7,z3,z4,z5,z573,z6])],[(0,[z1,z2,z94,z3,z4,z5,z6]),(0,[z0,z39,z2,z3,z4,z5,z6]),(0,[z10,z2,z7,z8,z4,z5,z6]),(0,[z2,z7,z3,z4,z5,z95,z6]),(0,[z2,z7,z3,z473,z4,z5,z6])],[(0,[z2,z7,z3,z4,z574,z5,z6]),(0,[z2,z7,z3,z4,z5,z575,z6]),(0,[z7,z3,z4,z199,z5,z9,z6]),(0,[z14,z2,z7,z3,z4,z5,z88]),(0,[z2,z55,z7,z3,z11,z5,z6]),(0,[z2,z7,z3,z576,z4,z5,z6]),(0,[z2,z7,z3,z577,z4,z5,z6])],[(0,[z578,z2,z7,z3,z4,z5,z6]),(0,[z2,z7,z3,z4,z5,z93,z6]),(0,[z41,z2,z7,z3,z5,z6,z44]),(1,[z34,z2,z3,z152,z5,z6]),(0,[z2,z142,z3,z4,z5,z95,z6]),(0,[z579,z2,z7,z3,z4,z5,z6]),(0,[z2,z7,z3,z580,z4,z5,z6]),(0,[z2,z7,z67,z169,z4,z5,z6]),(0,[z2,z7,z3,z4,z5,z6,z581]),(0,[z2,z7,z582,z3,z4,z5,z6])],[(0,[z2,z7,z3,z11,z5,z6,z69])],[(0,[z36,z14,z2,z7,z3,z4,z5]),(0,[z2,z7,z3,z4,z5,z6,z583])],[(0,[z584,z2,z7,z3,z4,z5,z6]),(0,[z2,z7,z3,z4,z585,z5,z6]),(0,[z2,z7,z3,z5,z88,z6,z44]),(0,[z586,z2,z7,z3,z4,z5,z6]),(1,[z2,z319,z3,z4,z5,z6])],[(0,[z2,z128,z94,z3,z4,z5,z6]),(0,[z2,z190,z3,z4,z5,z95,z6]),(0,[z2,z7,z3,z4,z5,z587,z6]),(0,[z2,z7,z588,z3,z4,z5,z6]),(1,[z36,z2,z7,z3,z4,z261])]],
   [[(0,[z589,z2,z7,z3,z4,z5,z6]),(0,[z12,z7,z3,z4,z5,z9,z6]),(0,[z2,z7,z3,z22,z4,z5,z6]),(0,[z0,z2,z3,z4,z5,z95,z6]),(0,[z2,z590,z7,z3,z4,z5,z6]),(0,[z2,z7,z3,z4,z48,z6,z261])],[(0,[z2,z7,z3,z266,z4,z5,z6]),(0,[z14,z104,z7,z3,z4,z5,z6]),(0,[z591,z2,z7,z3,z4,z5,z6]),(0,[z592,z2,z7,z3,z11,z5,z6]),(0,[z2,z7,z593,z3,z11,z5,z6]),(0,[z2,z7,z3,z4,z5,z6,z594])],[(0,[z303,z2,z7,z3,z4,z5,z6]),(1,[z2,z524,z3,z4,z5,z6]),(0,[z2,z7,z3,z4,z5,z595,z6]),(0,[z2,z7,z3,z11,z56,z5,z6]),(0,[z2,z495,z7,z3,z4,z5,z6])],[(0,[z596,z2,z7,z3,z4,z5,z6]),(0,[z12,z41,z7,z3,z4,z5,z6]),(0,[z597,z2,z7,z3,z4,z5,z6]),(0,[z104,z2,z7,z3,z4,z43,z5]),(0,[z598,z2,z7,z3,z4,z5,z6]),(0,[z2,z7,z3,z4,z563,z5,z6])],[(0,[z2,z7,z3,z22,z5,z6,z44]),(0,[z2,z7,z3,z4,z5,z599,z6]),(0,[z2,z7,z3,z11,z5,z110,z6]),(0,[z600,z2,z7,z3,z4,z5,z6]),(0,[z601,z2,z7,z3,z4,z5,z6])],[(0,[z2,z7,z3,z4,z602,z5,z6]),(0,[z603,z2,z7,z3,z4,z5,z6]),(0,[z2,z7,z3,z4,z604,z5,z6]),(1,[z2,z3,z4,z5,z298,z6]),(0,[z605,z2,z7,z3,z4,z5,z6]),(0,[z2,z7,z3,z4,z606,z5,z6]),(0,[z607,z2,z7,z3,z4,z5,z6]),(0,[z2,z7,z3,z5,z6,z234,z44])],[(0,[z608,z2,z7,z3,z4,z5,z6]),(0,[z2,z7,z3,z150,z5,z6,z44]),(0,[z303,z2,z7,z3,z5,z6,z44]),(0,[z2,z7,z3,z4,z609,z5,z6]),(0,[z2,z7,z3,z5,z6,z86,z44]),(0,[z2,z7,z3,z4,z5,z610,z6]),(0,[z611,z2,z7,z3,z4,z5,z6])],[(0,[z2,z7,z612,z3,z4,z5,z6]),(0,[z197,z2,z7,z22,z4,z5,z6]),(1,[z2,z128,z190,z4,z5,z6]),(0,[z2,z7,z3,z152,z5,z6,z44]),(0,[z2,z7,z3,z4,z5,z6,z613]),(0,[z36,z2,z7,z3,z11,z5,z6]),(0,[z2,z7,z3,z4,z5,z6,z614])]],
   [[(0,[z2,z7,z3,z4,z615,z5,z6]),(1,[z2,z7,z230,z4,z5,z6]),(0,[z616,z2,z7,z3,z4,z5,z6]),(0,[z617,z2,z7,z3,z4,z5,z6]),(1,[z2,z7,z3,z170,z5,z6])],[(0,[z618,z2,z7,z3,z4,z5,z6]),(0,[z2,z7,z468,z3,z4,z5,z6]),(1,[z2,z7,z3,z5,z6,z583]),(0,[z2,z7,z4,z129,z5,z135,z6])],[(0,[z2,z7,z3,z11,z5,z88,z6]),(0,[z2,z7,z3,z4,z5,z619,z6])],[(0,[z2,z7,z3,z4,z5,z6,z620]),(1,[z2,z7,z3,z421,z5,z6]),(0,[z621,z2,z7,z3,z4,z5,z6]),(0,[z2,z7,z622,z3,z4,z5,z6])],[(0,[z2,z623,z7,z3,z4,z5,z6]),(0,[z2,z7,z3,z4,z624,z5,z6])],[(0,[z625,z2,z7,z3,z4,z5,z6]),(0,[z2,z7,z3,z5,z88,z6,z187]),(0,[z2,z7,z3,z13,z5,z73,z6])],[(0,[z2,z40,z7,z3,z4,z5,z6]),(0,[z7,z3,z15,z4,z5,z88,z6]),(0,[z197,z2,z7,z3,z4,z5,z6]),(0,[z2,z7,z626,z3,z4,z5,z6]),(0,[z2,z7,z3,z4,z627,z5,z6])],[(0,[z2,z7,z628,z3,z4,z5,z6]),(0,[z2,z7,z629,z3,z4,z5,z6]),(0,[z2,z7,z3,z199,z5,z6,z44]),(0,[z2,z524,z3,z4,z5,z88,z6]),(1,[z2,z7,z3,z563,z5,z6]),(0,[z2,z7,z3,z178,z5,z6,z44])]],
   [[(0,[z0,z2,z7,z3,z4,z95,z6]),(0,[z2,z7,z3,z4,z5,z630,z6]),(1,[z2,z7,z4,z5,z6,z249])],[],[(0,[z2,z40,z7,z3,z5,z6,z44]),(0,[z14,z2,z7,z3,z4,z5,z6]),(0,[z2,z7,z3,z4,z631,z5,z6]),(0,[z104,z2,z7,z3,z4,z5,z88]),(0,[z197,z2,z7,z3,z5,z6,z44]),(0,[z2,z7,z3,z632,z4,z5,z6]),(0,[z2,z7,z3,z4,z5,z6,z633]),(0,[z72,z2,z7,z3,z4,z73,z6]),(0,[z634,z2,z7,z3,z4,z5,z6]),(0,[z120,z2,z7,z3,z4,z5,z110]),(0,[z2,z7,z3,z5,z6,z44,z44])],[(0,[z2,z7,z3,z635,z4,z5,z6]),(0,[z2,z7,z636,z3,z4,z5,z6]),(0,[z2,z7,z3,z4,z637,z5,z6]),(0,[z101,z2,z7,z3,z4,z5,z86]),(0,[z2,z7,z3,z13,z5,z6,z44])],[(0,[z66,z2,z7,z3,z13,z5,z6]),(0,[z84,z2,z7,z3,z4,z5,z6]),(0,[z2,z7,z3,z4,z638,z5,z6]),(1,[z2,z7,z4,z5,z6,z26]),(0,[z2,z55,z7,z320,z4,z5,z6]),(0,[z2,z7,z21,z4,z5,z112,z6]),(0,[z639,z2,z7,z3,z4,z5,z6]),(0,[z36,z2,z7,z3,z4,z5,z261])],[(0,[z39,z2,z40,z3,z4,z5,z6]),(0,[z2,z7,z3,z4,z640,z5,z6]),(0,[z2,z641,z7,z3,z4,z5,z6]),(0,[z49,z2,z7,z22,z4,z5,z6]),(0,[z642,z2,z7,z3,z4,z5,z6]),(0,[z2,z7,z21,z3,z4,z5,z135])],[(0,[z14,z2,z7,z3,z5,z6,z44]),(0,[z223,z2,z7,z3,z5,z95,z6]),(0,[z2,z643,z7,z3,z4,z5,z6])],[(0,[z2,z7,z3,z4,z5,z644,z6]),(1,[z2,z7,z4,z5,z270,z6]),(0,[z2,z7,z645,z3,z4,z5,z6]),(0,[z646,z2,z7,z3,z4,z5,z6]),(0,[z647,z2,z7,z3,z4,z5,z6]),(1,[z2,z7,z3,z60,z5,z6]),(0,[z2,z648,z7,z3,z4,z5,z6]),(0,[z2,z7,z519,z3,z4,z5,z6]),(0,[z2,z7,z3,z4,z649,z5,z6])]],
   [[(0,[z7,z281,z3,z8,z4,z5,z6]),(0,[z650,z2,z7,z3,z4,z5,z6]),(0,[z2,z142,z7,z3,z152,z5,z6]),(0,[z2,z7,z3,z4,z5,z651,z6]),(0,[z2,z7,z21,z3,z11,z5,z6]),(0,[z652,z2,z7,z3,z4,z5,z6])],[(0,[z97,z2,z7,z4,z129,z5,z6]),(0,[z2,z7,z653,z3,z4,z5,z6]),(0,[z2,z7,z3,z11,z5,z61,z6]),(0,[z2,z7,z3,z18,z4,z5,z6]),(0,[z2,z7,z3,z11,z443,z5,z6]),(1,[z601,z2,z7,z4,z5,z6])],[(0,[z2,z7,z654,z3,z4,z5,z6]),(0,[z2,z7,z655,z3,z4,z5,z6]),(0,[z2,z7,z3,z4,z656,z5,z6]),(0,[z2,z7,z3,z4,z13,z5,z6]),(1,[z7,z3,z4,z5,z6,z96]),(0,[z2,z7,z3,z291,z11,z5,z6]),(0,[z2,z7,z3,z11,z43,z5,z6])],[(0,[z657,z2,z7,z3,z4,z5,z6]),(0,[z14,z2,z7,z3,z336,z5,z6]),(0,[z2,z7,z3,z4,z5,z658,z6]),(0,[z2,z659,z7,z3,z4,z5,z6])],[(0,[z2,z7,z3,z660,z4,z5,z6]),(0,[z661,z2,z7,z3,z4,z5,z6]),(1,[z335,z7,z3,z4,z5,z6]),(0,[z2,z7,z3,z5,z48,z6,z115])],[(0,[z41,z7,z3,z15,z4,z5,z6]),(0,[z2,z7,z3,z4,z5,z662,z6]),(0,[z2,z7,z3,z18,z5,z6,z44]),(0,[z2,z7,z3,z5,z6,z6,z44])],[(0,[z2,z7,z3,z4,z5,z6,z663]),(0,[z2,z7,z3,z4,z5,z6,z664]),(0,[z2,z7,z3,z665,z4,z5,z6]),(0,[z0,z2,z7,z3,z4,z56,z6]),(0,[z72,z2,z7,z3,z11,z5,z6])],[(0,[z2,z666,z7,z3,z4,z5,z6]),(0,[z667,z2,z7,z3,z4,z5,z6])]],
   [[(0,[z41,z7,z3,z8,z4,z5,z6]),(0,[z668,z2,z7,z3,z4,z5,z6]),(0,[z669,z2,z7,z3,z4,z5,z6]),(0,[z2,z7,z3,z4,z670,z5,z6]),(0,[z165,z2,z7,z67,z4,z5,z6]),(1,[z165,z2,z7,z178,z5,z6]),(0,[z49,z2,z7,z3,z5,z6,z44]),(0,[z256,z7,z3,z4,z13,z5,z6]),(1,[z335,z7,z3,z5,z6,z44]),(0,[z2,z7,z3,z5,z48,z6,z44]),(0,[z671,z2,z7,z3,z4,z5,z6])],[(0,[z66,z2,z7,z3,z11,z5,z6]),(0,[z2,z7,z3,z5,z93,z9,z6])],[(0,[z2,z7,z3,z4,z5,z6,z672]),(0,[z2,z7,z3,z673,z4,z5,z6]),(0,[z2,z7,z674,z3,z4,z5,z6]),(0,[z675,z2,z7,z3,z4,z5,z6]),(0,[z2,z55,z7,z3,z4,z5,z6]),(0,[z2,z676,z7,z3,z4,z5,z6])],[(0,[z2,z677,z7,z3,z4,z5,z6]),(0,[z116,z2,z7,z3,z5,z9,z6]),(0,[z2,z7,z3,z5,z6,z96,z44])],[(0,[z2,z7,z3,z678,z4,z5,z6]),(1,[z2,z519,z3,z4,z5,z6]),(0,[z671,z2,z7,z3,z5,z6,z44])],[(0,[z2,z7,z3,z4,z5,z6,z679]),(0,[z2,z7,z3,z4,z5,z6,z680])],[(0,[z2,z7,z3,z5,z399,z95,z6]),(0,[z2,z55,z7,z3,z5,z6,z44]),(0,[z2,z7,z3,z358,z4,z5,z6]),(0,[z601,z2,z7,z4,z5,z6,z261])],[(0,[z104,z7,z3,z4,z5,z88,z6]),(0,[z2,z7,z3,z11,z152,z5,z6]),(0,[z2,z55,z3,z4,z5,z6,z45])]],
   [[(1,[z2,z7,z3,z339,z5,z6]),(0,[z49,z2,z7,z3,z4,z129,z6])],[(0,[z2,z7,z3,z339,z4,z5,z6]),(0,[z2,z7,z3,z4,z681,z5,z6]),(0,[z592,z2,z7,z3,z4,z5,z6]),(0,[z41,z7,z3,z4,z5,z6,z69]),(0,[z164,z2,z94,z3,z4,z5,z6]),(0,[z2,z7,z3,z4,z5,z682,z6]),(0,[z2,z7,z3,z4,z5,z119,z6]),(0,[z2,z7,z593,z3,z4,z5,z6]),(0,[z2,z7,z3,z4,z5,z6,z261])],[(1,[z2,z7,z3,z163,z5,z6]),(0,[z2,z7,z320,z3,z4,z5,z6])],[(0,[z1,z2,z7,z3,z11,z5,z6]),(0,[z2,z7,z3,z683,z4,z5,z6]),(0,[z2,z7,z3,z684,z4,z5,z6]),(0,[z685,z2,z7,z3,z4,z5,z6])],[(0,[z197,z39,z2,z3,z4,z5,z6]),(0,[z2,z7,z3,z11,z491,z5,z6])],[(0,[z686,z2,z7,z3,z4,z5,z6]),(0,[z2,z7,z3,z5,z6,z69,z44]),(0,[z2,z7,z3,z5,z6,z490,z44])],[(0,[z687,z2,z7,z3,z4,z5,z6]),(0,[z688,z2,z7,z3,z4,z5,z6]),(0,[z34,z2,z7,z3,z13,z5,z6]),(0,[z2,z7,z3,z11,z5,z112,z6]),(0,[z2,z7,z3,z4,z689,z5,z6])],[(0,[z2,z7,z3,z690,z4,z5,z6]),(0,[z2,z7,z3,z5,z61,z6,z583]),(0,[z2,z7,z3,z4,z5,z691,z6]),(1,[z49,z2,z7,z4,z112,z6]),(0,[z2,z7,z3,z5,z6,z44,z225]),(0,[z36,z2,z7,z3,z4,z5,z6])]],
   [[(0,[z12,z7,z3,z4,z150,z5,z6]),(0,[z2,z692,z7,z3,z4,z5,z6])],[(0,[z693,z2,z7,z3,z4,z5,z6]),(0,[z2,z128,z7,z3,z11,z5,z6]),(0,[z2,z7,z3,z4,z5,z6,z694]),(0,[z2,z7,z3,z4,z695,z5,z6])],[(0,[z97,z2,z7,z8,z4,z5,z6]),(0,[z2,z7,z3,z4,z5,z696,z6]),(0,[z2,z7,z697,z3,z4,z5,z6]),(0,[z2,z7,z698,z3,z4,z5,z6])],[(0,[z2,z7,z3,z4,z699,z5,z6]),(0,[z2,z7,z700,z3,z4,z5,z6]),(0,[z49,z2,z7,z3,z4,z112,z6]),(0,[z701,z2,z7,z3,z4,z5,z6]),(1,[z2,z7,z3,z11,z5,z6]),(0,[z36,z2,z7,z3,z5,z6,z44])],[(0,[z66,z2,z7,z3,z150,z5,z6]),(0,[z2,z7,z3,z4,z702,z5,z6]),(0,[z2,z7,z22,z4,z129,z5,z6]),(0,[z2,z94,z7,z3,z4,z5,z45]),(0,[z2,z7,z3,z4,z5,z703,z6]),(0,[z2,z7,z79,z4,z5,z6,z86]),(0,[z2,z7,z3,z4,z704,z5,z6]),(1,[z2,z7,z3,z439,z5,z6])],[],[(0,[z2,z705,z7,z3,z4,z5,z6]),(0,[z2,z7,z3,z5,z6,z44,z244]),(0,[z36,z211,z7,z3,z4,z5,z6]),(0,[z2,z7,z3,z439,z4,z5,z6])],[(0,[z164,z2,z7,z3,z4,z5,z61]),(0,[z2,z7,z67,z3,z169,z5,z6]),(0,[z706,z2,z7,z3,z4,z5,z6])]]]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkB : List (List (List (ℕ × List W))) :=
  [[[(0,[z2,z707,z3,z4,z5,z6]),(0,[z2,z7,z4,z129,z237,z6]),(0,[z66,z81,z3,z15,z5,z6]),(0,[z2,z708,z3,z4,z5,z6]),(1,[z7,z3,z4,z709,z6]),(0,[z2,z3,z238,z710,z5,z6]),(0,[z2,z7,z3,z11,z5,z391])],[(0,[z2,z7,z3,z5,z6,z711]),(0,[z2,z7,z3,z5,z423,z44]),(0,[z2,z142,z3,z710,z5,z6]),(0,[z2,z328,z230,z4,z5,z6]),(0,[z301,z2,z7,z3,z5,z44]),(0,[z2,z712,z3,z4,z5,z6]),(0,[z2,z519,z4,z5,z6,z86]),(0,[z2,z713,z3,z5,z6,z44]),(0,[z2,z7,z714,z11,z5,z6])],[(0,[z1,z92,z3,z11,z5,z6]),(0,[z104,z7,z3,z5,z88,z187]),(0,[z72,z2,z7,z3,z461,z6]),(0,[z2,z7,z3,z571,z5,z44]),(0,[z7,z3,z4,z5,z715,z6]),(0,[z101,z2,z7,z11,z5,z86])],[(0,[z39,z40,z3,z339,z5,z6]),(0,[z2,z7,z3,z4,z5,z716]),(0,[z717,z2,z7,z3,z4,z5]),(0,[z2,z7,z3,z11,z5,z680]),(0,[z718,z7,z3,z5,z6,z44])],[(0,[z2,z7,z87,z4,z5,z6]),(0,[z2,z7,z3,z719,z5,z6]),(0,[z300,z116,z2,z7,z5,z6]),(0,[z2,z524,z3,z5,z6,z187]),(0,[z720,z2,z7,z3,z5,z6]),(0,[z2,z7,z3,z4,z5,z721])],[(0,[z2,z3,z266,z149,z5,z6]),(0,[z2,z7,z3,z11,z5,z215]),(0,[z7,z3,z5,z6,z96,z187]),(0,[z722,z7,z3,z4,z5,z6]),(0,[z2,z7,z3,z723,z5,z6]),(0,[z2,z3,z4,z5,z6,z724]),(0,[z36,z2,z319,z3,z4,z261])],[(0,[z725,z92,z3,z4,z5,z6]),(0,[z2,z7,z4,z5,z270,z6]),(0,[z41,z7,z3,z4,z126,z6]),(0,[z2,z7,z3,z726,z5,z6]),(0,[z2,z7,z3,z727,z5,z6]),(0,[z2,z7,z3,z728,z5,z6])],[(0,[z2,z7,z3,z4,z5,z729]),(0,[z2,z7,z4,z5,z730,z6]),(0,[z2,z7,z3,z731,z5,z6]),(0,[z3,z4,z5,z732,z119,z6]),(0,[z2,z7,z3,z13,z6,z234]),(0,[z2,z7,z371,z5,z6,z342]),(0,[z2,z3,z5,z6,z44,z724]),(0,[z2,z148,z3,z11,z5,z6])]],
   [[(0,[z2,z7,z3,z4,z5,z733]),(0,[z2,z734,z3,z4,z5,z6]),(0,[z735,z2,z7,z3,z5,z6]),(0,[z2,z7,z87,z5,z6,z44]),(0,[z736,z7,z3,z4,z5,z6]),(0,[z2,z7,z107,z4,z5,z6]),(0,[z72,z2,z47,z3,z73,z6]),(0,[z2,z148,z3,z439,z5,z6])],[(0,[z2,z7,z3,z4,z5,z737]),(0,[z451,z41,z7,z3,z5,z6]),(0,[z66,z2,z47,z3,z5,z6]),(0,[z197,z2,z230,z4,z5,z6])],[(0,[z2,z7,z738,z4,z5,z6]),(0,[z12,z7,z3,z437,z5,z6]),(0,[z739,z2,z3,z4,z5,z6]),(0,[z2,z3,z740,z4,z5,z6]),(0,[z741,z7,z3,z4,z5,z6])],[(0,[z742,z2,z7,z4,z5,z6]),(0,[z2,z3,z4,z125,z5,z6]),(0,[z2,z3,z5,z93,z298,z6]),(0,[z104,z524,z3,z4,z5,z88]),(0,[z2,z7,z4,z5,z6,z743]),(0,[z2,z55,z3,z4,z744,z6]),(0,[z745,z2,z3,z4,z5,z6])],[(0,[z10,z7,z746,z4,z5,z6]),(0,[z2,z747,z3,z4,z5,z6]),(0,[z12,z7,z3,z443,z5,z6]),(0,[z748,z2,z7,z3,z5,z6]),(0,[z2,z749,z3,z4,z5,z6]),(0,[z2,z7,z3,z6,z44,z750]),(0,[z736,z7,z3,z5,z6,z44]),(0,[z2,z7,z107,z5,z6,z44]),(0,[z2,z7,z751,z4,z5,z6])],[(0,[z2,z7,z3,z752,z5,z6]),(0,[z300,z2,z7,z11,z5,z6]),(0,[z2,z7,z4,z5,z6,z753])],[(0,[z39,z40,z3,z11,z5,z6]),(0,[z97,z451,z7,z8,z5,z6]),(0,[z2,z7,z754,z4,z5,z6]),(0,[z2,z4,z5,z270,z298,z6]),(0,[z2,z7,z3,z4,z5,z755]),(0,[z2,z756,z3,z4,z5,z6]),(0,[z2,z7,z21,z4,z5,z135]),(0,[z741,z7,z3,z5,z6,z44]),(0,[z173,z7,z3,z439,z5,z6])],[(0,[z2,z7,z3,z4,z5,z757]),(0,[z745,z2,z3,z5,z6,z44]),(0,[z211,z7,z107,z4,z5,z6])]],
   [[(0,[z2,z7,z3,z5,z6,z758])],[(0,[z2,z7,z3,z759,z5,z6]),(0,[z2,z7,z3,z760,z5,z6]),(0,[z84,z145,z2,z3,z4,z5]),(0,[z2,z87,z4,z5,z6,z278])],[(0,[z761,z2,z7,z3,z5,z6]),(0,[z66,z7,z3,z5,z119,z6]),(0,[z116,z2,z7,z5,z270,z6]),(0,[z2,z7,z3,z762,z5,z6]),(0,[z41,z7,z3,z4,z709,z6])],[(0,[z2,z7,z3,z763,z5,z6]),(0,[z2,z7,z11,z5,z6,z26]),(0,[z2,z519,z3,z4,z5,z6]),(0,[z764,z7,z3,z4,z5,z6])],[(0,[z2,z765,z3,z4,z5,z6]),(0,[z2,z7,z3,z5,z444,z44]),(0,[z2,z7,z320,z11,z5,z6]),(0,[z2,z7,z3,z5,z445,z44]),(0,[z49,z2,z7,z4,z472,z6]),(0,[z2,z3,z4,z5,z766,z6])],[(0,[z1,z438,z3,z4,z5,z6]),(0,[z2,z7,z3,z767,z5,z6])],[(0,[z145,z2,z3,z4,z5,z298]),(0,[z2,z7,z4,z768,z5,z6]),(0,[z2,z769,z3,z4,z5,z6]),(0,[z770,z3,z4,z5,z119,z6])],[(0,[z2,z7,z3,z339,z5,z6]),(0,[z2,z7,z87,z5,z6,z187]),(0,[z2,z519,z3,z5,z6,z44]),(0,[z2,z7,z3,z4,z771,z6])]],
   [[(0,[z2,z7,z3,z772,z5,z6]),(0,[z49,z2,z7,z4,z326,z6]),(0,[z2,z7,z3,z5,z679,z44]),(0,[z36,z2,z7,z3,z11,z261])],[(0,[z217,z2,z3,z4,z5,z6]),(0,[z773,z2,z7,z4,z5,z6]),(0,[z2,z7,z3,z774,z5,z6]),(0,[z2,z55,z3,z4,z345,z6]),(0,[z7,z3,z11,z5,z6,z96])],[(0,[z84,z2,z3,z4,z5,z215])],[(1,[z7,z3,z4,z5,z775]),(0,[z2,z776,z3,z4,z5,z6]),(0,[z2,z7,z3,z771,z73,z6]),(0,[z173,z319,z3,z4,z5,z6])],[(0,[z2,z7,z3,z4,z5,z777]),(0,[z2,z7,z3,z5,z778,z6]),(0,[z7,z3,z15,z5,z93,z6]),(0,[z300,z2,z4,z5,z298,z6]),(0,[z2,z7,z3,z5,z93,z215]),(0,[z209,z2,z7,z4,z5,z86]),(0,[z2,z7,z3,z779,z5,z6]),(0,[z164,z2,z3,z4,z5,z780])],[(0,[z2,z7,z3,z781,z5,z6]),(0,[z217,z2,z3,z5,z6,z44]),(0,[z2,z7,z5,z93,z270,z6]),(0,[z145,z2,z7,z3,z5,z44])],[(0,[z2,z7,z3,z782,z5,z6]),(0,[z104,z7,z87,z4,z5,z88]),(0,[z49,z2,z7,z4,z112,z6])],[(0,[z2,z7,z783,z4,z5,z6]),(0,[z770,z2,z3,z4,z5,z6])]],
   [[(0,[z303,z7,z3,z4,z215,z9]),(0,[z34,z2,z3,z109,z5,z6]),(0,[z2,z94,z3,z5,z61,z583]),(0,[z49,z2,z519,z4,z5,z6])],[(0,[z2,z3,z5,z298,z6,z44]),(0,[z14,z7,z3,z25,z5,z69]),(0,[z2,z7,z3,z784,z5,z6])],[(0,[z2,z7,z3,z11,z5,z6]),(0,[z2,z7,z785,z4,z5,z6]),(0,[z2,z7,z3,z4,z5,z786]),(0,[z66,z7,z3,z23,z5,z6]),(0,[z116,z2,z7,z3,z5,z215]),(0,[z2,z7,z3,z5,z332,z44]),(1,[z2,z7,z4,z787,z6]),(0,[z2,z7,z3,z18,z286,z6])],[(0,[z2,z7,z4,z5,z6,z788]),(0,[z2,z7,z3,z5,z6,z789]),(0,[z2,z7,z3,z5,z110,z721])],[(0,[z2,z7,z3,z5,z6,z790]),(0,[z791,z2,z7,z3,z5,z6]),(0,[z792,z7,z3,z4,z5,z6])],[(0,[z2,z7,z3,z5,z487,z44]),(0,[z164,z2,z3,z4,z5,z45]),(0,[z2,z793,z3,z4,z5,z6])],[(0,[z2,z7,z3,z794,z5,z6]),(0,[z2,z7,z3,z795,z5,z6]),(0,[z2,z7,z3,z5,z6,z796]),(0,[z797,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z407,z95,z6]),(0,[z2,z7,z798,z4,z5,z6])],[(0,[z256,z7,z3,z4,z5,z6]),(0,[z145,z7,z3,z4,z5,z69]),(0,[z2,z7,z3,z799,z5,z6]),(0,[z800,z2,z7,z3,z5,z6]),(0,[z2,z7,z3,z801,z5,z6])]],
   [[(0,[z2,z7,z3,z5,z228,z44]),(0,[z2,z7,z802,z4,z5,z6]),(0,[z2,z7,z3,z5,z229,z44]),(0,[z803,z7,z3,z4,z5,z6]),(0,[z2,z7,z67,z768,z5,z6]),(0,[z7,z3,z5,z6,z44,z804])],[(0,[z2,z7,z714,z4,z5,z6]),(0,[z104,z173,z7,z3,z4,z5]),(0,[z2,z7,z4,z787,z112,z6]),(0,[z211,z7,z3,z11,z5,z6])],[(0,[z1,z92,z3,z4,z5,z6]),(0,[z10,z7,z4,z5,z550,z6]),(0,[z805,z2,z7,z3,z5,z6]),(0,[z49,z2,z7,z4,z787,z6]),(0,[z2,z7,z4,z5,z787,z6]),(0,[z2,z806,z3,z11,z5,z6])],[(0,[z0,z2,z3,z4,z481,z6]),(0,[z300,z10,z7,z4,z5,z6]),(0,[z807,z2,z7,z3,z5,z6]),(0,[z256,z7,z3,z5,z6,z44])],[(0,[z2,z3,z149,z11,z5,z6]),(0,[z2,z808,z3,z4,z5,z6]),(0,[z2,z328,z3,z11,z5,z6]),(0,[z2,z7,z593,z473,z5,z6]),(0,[z2,z7,z4,z5,z809,z6]),(0,[z2,z7,z3,z4,z48,z810])],[(0,[z2,z811,z3,z4,z5,z6]),(0,[z7,z3,z4,z199,z709,z6]),(0,[z197,z2,z22,z11,z5,z6]),(0,[z2,z7,z3,z5,z296,z44])],[(0,[z1,z92,z3,z5,z6,z44]),(0,[z2,z7,z3,z5,z6,z812]),(0,[z7,z3,z4,z5,z6,z813]),(0,[z2,z7,z3,z814,z5,z6]),(0,[z2,z7,z3,z11,z5,z144]),(0,[z592,z7,z3,z443,z5,z6])],[(0,[z10,z7,z569,z4,z5,z6]),(0,[z408,z2,z7,z3,z5,z44]),(0,[z2,z7,z3,z815,z5,z6]),(0,[z2,z495,z3,z143,z5,z6]),(0,[z2,z7,z37,z11,z5,z6])]],
   [[(0,[z7,z3,z4,z5,z6,z816]),(0,[z2,z7,z4,z129,z787,z6]),(0,[z2,z148,z107,z4,z5,z6])],[(0,[z197,z2,z343,z4,z5,z6]),(0,[z2,z817,z3,z4,z5,z6]),(0,[z2,z7,z818,z4,z5,z6]),(0,[z2,z7,z3,z11,z5,z44]),(0,[z36,z2,z7,z3,z4,z810])],[(0,[z819,z7,z3,z4,z5,z6]),(0,[z2,z820,z3,z11,z5,z6])],[(0,[z2,z7,z821,z4,z5,z6]),(0,[z2,z7,z3,z822,z5,z6]),(0,[z823,z114,z7,z3,z5,z6]),(0,[z2,z7,z79,z4,z787,z6]),(0,[z824,z3,z5,z6,z96,z44])],[(0,[z2,z7,z3,z5,z6,z825]),(0,[z2,z7,z826,z4,z5,z6])],[(0,[z2,z7,z3,z4,z5,z827]),(0,[z300,z2,z7,z4,z5,z6]),(0,[z2,z3,z4,z5,z6,z828]),(0,[z2,z7,z3,z4,z5,z829]),(0,[z2,z7,z4,z5,z830,z6])],[(0,[z39,z40,z3,z4,z5,z6]),(0,[z2,z7,z3,z5,z6,z831]),(0,[z832,z2,z7,z3,z5,z6]),(0,[z165,z2,z7,z491,z5,z6]),(0,[z173,z7,z107,z4,z5,z6])],[(0,[z84,z2,z3,z4,z5,z6]),(0,[z7,z3,z15,z760,z5,z6]),(0,[z7,z833,z3,z4,z5,z6])]],
   [[(0,[z165,z2,z7,z62,z5,z6]),(0,[z223,z2,z3,z152,z5,z6]),(0,[z2,z3,z4,z5,z744,z6]),(0,[z7,z3,z5,z6,z44,z834])],[(0,[z2,z835,z3,z4,z5,z6]),(0,[z12,z7,z3,z5,z6,z96]),(0,[z300,z2,z7,z5,z6,z44]),(0,[z2,z7,z3,z836,z5,z6]),(0,[z2,z94,z3,z4,z5,z780]),(0,[z837,z2,z3,z4,z5,z6])],[(0,[z39,z40,z3,z5,z6,z44]),(0,[z2,z7,z3,z838,z5,z6]),(0,[z2,z7,z3,z4,z5,z839]),(0,[z2,z7,z840,z4,z5,z6]),(0,[z841,z2,z7,z4,z5,z6])],[(0,[z84,z2,z3,z5,z6,z44]),(0,[z2,z3,z4,z5,z732,z6]),(0,[z7,z833,z3,z5,z6,z44])],[(0,[z2,z7,z3,z842,z5,z6]),(0,[z104,z7,z3,z11,z5,z88]),(0,[z2,z7,z320,z4,z5,z6]),(0,[z429,z2,z7,z3,z5,z44]),(0,[z2,z7,z843,z4,z5,z6]),(0,[z285,z2,z7,z3,z5,z44])],[(0,[z217,z2,z3,z266,z5,z6]),(0,[z66,z7,z3,z409,z5,z6]),(0,[z2,z7,z3,z844,z5,z6]),(0,[z2,z7,z3,z11,z5,z334]),(0,[z671,z2,z7,z3,z73,z6]),(0,[z2,z319,z3,z267,z5,z6])],[(0,[z2,z845,z3,z4,z5,z6]),(0,[z2,z7,z3,z5,z6,z846]),(0,[z639,z2,z7,z4,z112,z6])],[(0,[z2,z7,z3,z847,z5,z6]),(0,[z116,z2,z7,z3,z5,z6]),(0,[z2,z7,z3,z5,z848,z6]),(0,[z2,z55,z3,z56,z6,z44]),(0,[z120,z2,z7,z3,z5,z44])]],
   [[(0,[z2,z7,z3,z5,z849,z6]),(0,[z2,z7,z3,z850,z5,z6]),(0,[z2,z7,z320,z5,z6,z44]),(0,[z2,z7,z3,z5,z557,z44]),(0,[z2,z851,z3,z11,z5,z6])],[(0,[z2,z3,z4,z852,z5,z6]),(0,[z2,z7,z3,z853,z5,z6]),(0,[z2,z3,z4,z5,z6,z854]),(0,[z14,z173,z7,z3,z4,z5]),(0,[z2,z3,z5,z192,z6,z44]),(0,[z2,z7,z3,z855,z5,z6]),(0,[z72,z2,z7,z3,z771,z6])],[(0,[z2,z7,z3,z856,z5,z6]),(0,[z97,z7,z8,z11,z5,z6]),(0,[z97,z114,z7,z4,z5,z6]),(0,[z2,z7,z5,z270,z6,z44]),(0,[z2,z7,z3,z13,z395,z6]),(1,[z2,z7,z4,z5,z753])],[(0,[z2,z7,z3,z5,z6,z857]),(0,[z2,z7,z562,z4,z129,z6]),(0,[z2,z94,z157,z4,z5,z6]),(0,[z335,z7,z3,z456,z5,z6])],[(0,[z39,z40,z3,z172,z5,z6]),(0,[z2,z7,z3,z4,z5,z858]),(0,[z36,z2,z7,z107,z4,z261]),(0,[z2,z7,z3,z43,z48,z115])],[(0,[z14,z7,z3,z336,z5,z69]),(0,[z2,z7,z3,z5,z6,z859]),(0,[z50,z7,z3,z11,z5,z6]),(0,[z2,z519,z21,z4,z5,z6])],[(0,[z2,z7,z3,z860,z5,z6]),(0,[z2,z7,z3,z861,z5,z6]),(0,[z145,z2,z7,z3,z4,z5]),(0,[z2,z3,z862,z4,z5,z6]),(0,[z2,z7,z863,z4,z5,z6]),(0,[z2,z3,z4,z5,z6,z780])],[(0,[z2,z7,z864,z4,z5,z6]),(0,[z2,z7,z3,z865,z5,z6]),(0,[z2,z866,z3,z4,z5,z6]),(0,[z66,z3,z15,z125,z5,z6]),(0,[z2,z3,z11,z5,z298,z6]),(0,[z147,z2,z22,z4,z5,z6])]],
   [[(0,[z41,z7,z3,z199,z6,z44]),(0,[z2,z7,z3,z4,z744,z6]),(0,[z2,z7,z3,z43,z48,z44])],[(0,[z867,z2,z3,z4,z5,z6]),(0,[z2,z190,z230,z4,z5,z6]),(0,[z2,z230,z4,z5,z6,z45]),(0,[z2,z7,z468,z563,z5,z6]),(0,[z159,z2,z7,z3,z5,z44]),(0,[z2,z7,z3,z5,z51,z44]),(0,[z2,z7,z3,z5,z771,z6]),(0,[z335,z120,z7,z3,z5,z44])],[(0,[z2,z7,z3,z4,z5,z6]),(0,[z2,z7,z3,z5,z6,z115])],[(0,[z10,z7,z281,z11,z5,z6]),(0,[z2,z7,z67,z169,z5,z6])],[],[(0,[z2,z328,z22,z4,z5,z6]),(0,[z335,z7,z3,z152,z5,z6]),(0,[z868,z7,z3,z4,z5,z6]),(0,[z2,z7,z3,z5,z869,z6]),(0,[z2,z870,z3,z4,z5,z6])],[(0,[z2,z7,z3,z5,z6,z44]),(0,[z303,z7,z3,z11,z9,z6]),(0,[z0,z2,z3,z4,z95,z6]),(0,[z2,z7,z768,z178,z5,z6])],[(0,[z871,z7,z3,z4,z5,z6]),(0,[z36,z211,z7,z3,z4,z261])]],
   [[(0,[z2,z3,z4,z5,z6,z872]),(0,[z2,z873,z3,z4,z5,z6]),(0,[z874,z2,z7,z4,z5,z6]),(0,[z2,z7,z3,z11,z5,z233]),(0,[z2,z7,z3,z875,z5,z6]),(0,[z173,z7,z3,z11,z5,z6])],[(0,[z7,z3,z4,z5,z88,z620]),(0,[z211,z7,z3,z4,z5,z6]),(0,[z2,z7,z157,z563,z5,z6]),(0,[z2,z3,z11,z876,z5,z6])],[(0,[z34,z2,z47,z3,z5,z6]),(0,[z877,z2,z3,z4,z5,z6]),(0,[z335,z7,z3,z5,z6,z490]),(0,[z2,z7,z11,z5,z6,z249])],[(0,[z2,z7,z3,z878,z5,z6]),(0,[z2,z7,z3,z4,z879,z6]),(0,[z7,z3,z4,z5,z880,z6])],[(0,[z2,z3,z149,z4,z5,z6]),(0,[z2,z328,z3,z4,z5,z6]),(0,[z2,z7,z3,z4,z6,z750]),(0,[z2,z7,z3,z5,z504,z44]),(0,[z36,z2,z148,z3,z4,z261])],[(0,[z2,z7,z4,z5,z881,z6]),(0,[z84,z300,z2,z4,z5,z6]),(0,[z197,z2,z22,z4,z5,z6]),(0,[z211,z7,z3,z5,z6,z44]),(1,[z2,z7,z3,z4,z810]),(0,[z2,z7,z3,z4,z810,z261])],[(0,[z7,z3,z5,z93,z119,z6]),(0,[z877,z2,z3,z5,z6,z44])],[(0,[z2,z7,z3,z882,z5,z6]),(0,[z66,z7,z3,z15,z5,z6]),(0,[z2,z7,z883,z4,z5,z6]),(0,[z2,z7,z3,z884,z5,z6]),(0,[z2,z7,z3,z885,z5,z6]),(0,[z886,z2,z7,z4,z5,z6]),(0,[z2,z7,z37,z4,z5,z6])]],
   [[(0,[z2,z7,z3,z172,z5,z6]),(0,[z2,z3,z149,z5,z6,z44]),(0,[z2,z7,z887,z4,z5,z6]),(0,[z2,z328,z3,z5,z6,z44]),(0,[z2,z32,z3,z11,z5,z6]),(0,[z888,z7,z3,z11,z5,z6]),(0,[z2,z7,z107,z267,z5,z6])],[(0,[z2,z7,z3,z889,z5,z6]),(0,[z451,z2,z3,z149,z5,z6]),(0,[z2,z7,z3,z4,z5,z890]),(0,[z2,z7,z11,z5,z270,z6]),(0,[z2,z7,z3,z5,z6,z891]),(0,[z197,z2,z22,z5,z6,z44]),(0,[z2,z3,z4,z5,z892,z6]),(0,[z2,z7,z4,z5,z893,z6])],[(0,[z39,z725,z3,z4,z5,z6]),(0,[z49,z2,z7,z4,z476,z6]),(0,[z2,z7,z746,z4,z5,z6]),(0,[z2,z94,z230,z4,z5,z6]),(0,[z2,z7,z3,z5,z6,z894]),(0,[z2,z820,z3,z4,z5,z6]),(0,[z764,z7,z3,z5,z6,z44]),(0,[z36,z601,z2,z7,z4,z261])],[(0,[z300,z2,z7,z4,z5,z215]),(0,[z2,z7,z37,z5,z6,z44])],[(0,[z12,z7,z3,z760,z5,z6]),(0,[z2,z7,z3,z4,z895,z6]),(0,[z2,z55,z3,z4,z91,z6]),(0,[z2,z7,z3,z11,z43,z48])],[(0,[z2,z7,z896,z4,z5,z6]),(0,[z2,z7,z3,z5,z6,z187]),(0,[z2,z7,z3,z4,z897,z6]),(0,[z2,z7,z898,z4,z5,z6]),(0,[z2,z7,z3,z5,z899,z6]),(0,[z900,z7,z3,z4,z5,z6])],[(0,[z2,z901,z3,z4,z5,z6]),(0,[z902,z7,z3,z4,z5,z6]),(0,[z2,z7,z3,z903,z5,z6]),(0,[z223,z2,z7,z3,z5,z6]),(0,[z904,z2,z7,z4,z5,z6]),(0,[z905,z2,z3,z4,z5,z6]),(0,[z2,z7,z67,z5,z6,z342]),(0,[z49,z114,z7,z4,z112,z6]),(0,[z2,z7,z21,z5,z135,z44]),(0,[z211,z7,z37,z4,z5,z6])],[(0,[z2,z7,z4,z5,z6,z906]),(0,[z2,z3,z907,z4,z5,z6]),(0,[z2,z7,z3,z5,z137,z44]),(0,[z2,z3,z4,z5,z192,z6]),(0,[z7,z3,z18,z13,z119,z6])]],
   [[(0,[z2,z7,z908,z4,z5,z6]),(0,[z12,z7,z3,z484,z5,z6]),(0,[z2,z7,z909,z4,z5,z6]),(0,[z2,z94,z3,z60,z5,z61])],[(1,[z725,z3,z4,z5,z6]),(0,[z910,z2,z7,z3,z4,z5]),(0,[z303,z84,z3,z4,z9,z6]),(0,[z145,z2,z7,z3,z5,z93]),(0,[z41,z7,z3,z11,z199,z6]),(0,[z2,z142,z3,z5,z6,z490]),(0,[z7,z3,z5,z119,z6,z44])],[(0,[z303,z7,z3,z4,z709,z6]),(0,[z2,z7,z3,z911,z5,z6]),(0,[z0,z2,z3,z95,z6,z44]),(0,[z904,z2,z7,z5,z6,z44])],[(0,[z7,z3,z4,z5,z912,z6])],[(0,[z2,z7,z3,z5,z644,z44]),(0,[z303,z7,z3,z9,z6,z44]),(0,[z104,z7,z3,z4,z5,z88]),(0,[z7,z3,z4,z5,z6,z775]),(0,[z2,z7,z913,z4,z5,z6]),(0,[z2,z7,z3,z291,z286,z6])],[(0,[z41,z7,z3,z4,z486,z6]),(0,[z104,z7,z4,z5,z88,z26]),(0,[z2,z22,z4,z5,z6,z419]),(0,[z2,z190,z862,z4,z5,z6])],[(0,[z2,z7,z3,z914,z5,z6]),(0,[z2,z7,z3,z5,z6,z915]),(0,[z2,z3,z4,z56,z744,z6]),(0,[z2,z7,z3,z916,z5,z6])],[(0,[z1,z374,z3,z4,z5,z6]),(0,[z97,z7,z160,z4,z5,z6]),(0,[z2,z7,z3,z5,z917,z6]),(0,[z2,z524,z4,z5,z6,z26]),(0,[z2,z7,z3,z918,z5,z6]),(0,[z2,z195,z3,z11,z5,z6]),(0,[z2,z7,z919,z4,z5,z6]),(0,[z2,z3,z5,z6,z44,z920])]],
   [[(0,[z2,z7,z3,z5,z6,z921]),(0,[z2,z128,z356,z4,z5,z6]),(0,[z2,z3,z4,z744,z95,z6]),(0,[z2,z851,z3,z4,z5,z6])],[(0,[z2,z7,z4,z922,z5,z6]),(0,[z2,z7,z3,z923,z5,z6]),(0,[z2,z7,z3,z4,z6,z924]),(0,[z2,z7,z925,z4,z5,z6]),(0,[z2,z7,z3,z5,z6,z926]),(0,[z7,z3,z4,z5,z6,z804]),(0,[z2,z7,z3,z4,z43,z810])],[(0,[z2,z7,z3,z11,z5,z309])],[(0,[z2,z55,z3,z11,z56,z6]),(0,[z807,z114,z7,z3,z5,z6])],[(0,[z335,z7,z3,z5,z6,z96]),(0,[z335,z7,z371,z3,z5,z6])],[(0,[z2,z7,z3,z4,z927,z6]),(0,[z2,z3,z690,z152,z5,z6]),(0,[z50,z7,z3,z4,z5,z6]),(0,[z10,z114,z7,z4,z5,z6]),(1,[z2,z3,z4,z744,z6]),(0,[z2,z7,z468,z11,z5,z6]),(0,[z2,z7,z3,z928,z5,z6]),(0,[z101,z2,z7,z4,z5,z86])],[(0,[z2,z7,z3,z266,z5,z6]),(0,[z145,z12,z7,z3,z4,z5])],[(0,[z145,z173,z7,z3,z4,z5]),(0,[z2,z7,z3,z11,z5,z662])]],
   [[(0,[z335,z7,z3,z150,z5,z6]),(0,[z2,z7,z3,z4,z5,z215]),(0,[z209,z2,z3,z4,z5,z45]),(0,[z2,z7,z3,z929,z5,z6]),(0,[z2,z930,z3,z4,z5,z6])],[(0,[z7,z3,z4,z709,z9,z6]),(0,[z2,z7,z3,z931,z5,z6]),(0,[z50,z7,z3,z5,z6,z44]),(0,[z7,z3,z5,z932,z6,z44])],[(0,[z2,z7,z3,z5,z74,z44]),(0,[z2,z7,z3,z933,z5,z6]),(0,[z2,z934,z3,z4,z5,z6]),(0,[z2,z7,z3,z25,z5,z6]),(0,[z84,z116,z2,z3,z5,z6]),(0,[z2,z7,z3,z5,z6,z935]),(0,[z2,z148,z3,z4,z5,z6])],[(0,[z10,z7,z281,z4,z5,z6]),(0,[z2,z3,z936,z4,z5,z6])],[(0,[z40,z725,z3,z4,z5,z6]),(0,[z145,z2,z7,z3,z911,z5])],[(0,[z2,z7,z3,z5,z215,z44]),(0,[z2,z7,z157,z11,z5,z6]),(0,[z937,z2,z7,z4,z5,z6])],[(0,[z39,z2,z3,z172,z5,z6]),(0,[z451,z2,z7,z3,z5,z6]),(0,[z2,z3,z4,z5,z6,z938]),(0,[z939,z7,z3,z4,z5,z6]),(0,[z2,z148,z3,z5,z6,z44]),(0,[z940,z7,z3,z5,z6,z115]),(0,[z940,z7,z3,z4,z5,z6])],[(0,[z2,z7,z3,z5,z6,z941]),(0,[z942,z2,z3,z4,z5,z6]),(0,[z10,z7,z281,z5,z6,z44]),(0,[z2,z7,z3,z943,z5,z6]),(0,[z104,z7,z3,z4,z5,z573]),(0,[z2,z7,z3,z5,z6,z944]),(0,[z2,z7,z3,z945,z5,z6])]],
   [[(0,[z173,z7,z3,z4,z5,z6]),(0,[z946,z2,z3,z4,z5,z6]),(0,[z2,z7,z21,z170,z5,z135]),(0,[z2,z7,z3,z4,z6,z810])],[(0,[z2,z7,z4,z947,z5,z6]),(0,[z7,z3,z4,z5,z6,z834]),(0,[z948,z7,z3,z4,z5,z6]),(0,[z949,z2,z7,z3,z5,z6]),(0,[z950,z7,z3,z4,z5,z6]),(0,[z671,z335,z7,z3,z5,z6]),(0,[z937,z2,z7,z5,z6,z44]),(0,[z211,z148,z3,z4,z5,z6])],[],[(0,[z951,z2,z7,z3,z5,z6])],[(0,[z2,z7,z952,z4,z5,z6]),(0,[z12,z2,z3,z125,z5,z6]),(0,[z2,z7,z3,z4,z709,z6]),(0,[z404,z2,z3,z4,z95,z6]),(0,[z7,z3,z4,z5,z6,z953]),(0,[z2,z94,z3,z11,z5,z61]),(0,[z2,z7,z3,z5,z691,z44]),(0,[z173,z7,z3,z5,z6,z44])],[(0,[z97,z149,z8,z4,z5,z6]),(0,[z2,z7,z4,z5,z6,z954]),(0,[z2,z524,z3,z163,z5,z6]),(0,[z955,z7,z3,z4,z5,z6]),(0,[z950,z7,z3,z5,z6,z44])],[(0,[z145,z2,z7,z4,z5,z270]),(0,[z2,z7,z3,z11,z5,z168])],[(0,[z2,z3,z4,z5,z6,z278]),(0,[z2,z7,z3,z956,z5,z6]),(0,[z39,z3,z4,z5,z90,z6]),(0,[z2,z7,z957,z4,z5,z6]),(0,[z41,z7,z3,z4,z604,z6]),(0,[z303,z300,z7,z4,z9,z6]),(0,[z2,z7,z3,z958,z5,z6]),(0,[z959,z7,z3,z4,z5,z6]),(0,[z2,z148,z37,z4,z5,z6])]],
   [[(0,[z2,z7,z3,z4,z960,z6]),(0,[z12,z7,z3,z150,z5,z6]),(0,[z116,z2,z3,z5,z298,z6]),(0,[z2,z32,z3,z4,z5,z6]),(0,[z961,z7,z3,z4,z5,z6]),(0,[z2,z519,z3,z421,z5,z6]),(0,[z962,z7,z3,z4,z5,z6]),(0,[z888,z7,z3,z4,z5,z6])],[(0,[z2,z7,z3,z5,z6,z963]),(0,[z964,z7,z3,z4,z5,z6]),(0,[z2,z519,z3,z450,z5,z6])],[(0,[z2,z7,z3,z4,z5,z965]),(0,[z2,z7,z966,z4,z5,z6]),(0,[z2,z4,z5,z6,z278,z26]),(0,[z967,z7,z3,z4,z5,z6]),(0,[z2,z319,z3,z11,z5,z6])],[(0,[z2,z7,z3,z5,z6,z968]),(0,[z7,z3,z15,z5,z6,z187]),(0,[z2,z969,z3,z4,z5,z6]),(0,[z72,z2,z7,z3,z73,z6]),(0,[z2,z319,z3,z439,z5,z6])],[(0,[z2,z7,z3,z5,z970,z6]),(0,[z72,z2,z7,z3,z111,z6]),(0,[z12,z7,z3,z5,z93,z6]),(0,[z164,z2,z3,z358,z5,z45]),(0,[z2,z7,z3,z11,z5,z376]),(0,[z2,z32,z3,z5,z6,z44]),(0,[z2,z7,z3,z4,z43,z48])],[(0,[z303,z3,z4,z298,z9,z6]),(0,[z2,z7,z3,z5,z6,z971]),(0,[z2,z862,z22,z4,z5,z6]),(0,[z2,z55,z320,z4,z56,z6]),(0,[z173,z7,z37,z4,z5,z6]),(0,[z7,z3,z5,z6,z972,z115])],[(0,[z7,z3,z4,z5,z709,z6]),(0,[z2,z7,z3,z5,z973,z6]),(0,[z101,z2,z519,z4,z5,z86])],[]],
   [[(0,[z2,z7,z3,z5,z6,z974]),(0,[z2,z7,z975,z4,z5,z6]),(0,[z2,z3,z4,z5,z780,z45]),(0,[z976,z7,z3,z4,z5,z6]),(0,[z2,z7,z3,z11,z5,z388])],[(0,[z41,z7,z3,z4,z199,z6]),(0,[z2,z7,z3,z5,z977,z6])],[(0,[z978,z2,z7,z3,z5,z6]),(0,[z2,z7,z979,z4,z5,z6]),(0,[z2,z7,z3,z11,z5,z110]),(0,[z248,z2,z3,z5,z6,z244]),(0,[z2,z3,z5,z6,z44,z980])],[(0,[z981,z2,z7,z3,z5,z6]),(0,[z2,z3,z163,z5,z6,z278]),(0,[z2,z128,z190,z11,z5,z6]),(0,[z2,z7,z3,z768,z5,z6]),(0,[z982,z2,z7,z3,z4,z6])],[(0,[z2,z7,z230,z11,z5,z6]),(0,[z2,z7,z3,z196,z5,z6])],[(0,[z2,z7,z3,z5,z277,z44]),(0,[z2,z7,z3,z983,z5,z6]),(0,[z159,z2,z7,z4,z5,z86]),(0,[z982,z2,z7,z3,z6,z44])],[(0,[z2,z7,z3,z984,z5,z6]),(0,[z2,z7,z3,z13,z575,z6]),(0,[z2,z94,z3,z4,z5,z412]),(0,[z164,z2,z3,z5,z45,z44]),(0,[z193,z2,z7,z178,z5,z6])],[(0,[z2,z7,z3,z985,z5,z6]),(0,[z2,z195,z3,z4,z5,z6]),(0,[z986,z7,z3,z4,z5,z6]),(0,[z72,z2,z32,z3,z73,z6])]],
   [[(0,[z2,z7,z987,z4,z5,z6]),(0,[z2,z648,z190,z4,z5,z6]),(0,[z2,z7,z3,z4,z5,z988]),(0,[z2,z7,z3,z5,z6,z989]),(0,[z2,z990,z3,z4,z5,z6])],[(0,[z2,z7,z991,z4,z5,z6]),(0,[z2,z992,z3,z4,z5,z6]),(1,[z2,z7,z3,z5,z721])],[(0,[z2,z993,z3,z4,z5,z6]),(0,[z2,z994,z3,z4,z5,z6]),(0,[z2,z7,z3,z995,z5,z6]),(0,[z7,z3,z11,z5,z119,z6])],[(0,[z2,z7,z996,z4,z5,z6]),(0,[z12,z329,z7,z3,z5,z6]),(0,[z303,z145,z7,z3,z4,z9]),(0,[z2,z997,z3,z4,z5,z6]),(0,[z2,z55,z3,z4,z56,z6]),(0,[z2,z7,z3,z5,z6,z998]),(0,[z2,z7,z3,z4,z5,z780]),(0,[z335,z165,z7,z3,z5,z6]),(0,[z999,z2,z3,z4,z5,z6]),(0,[z2,z519,z4,z129,z5,z6]),(0,[z2,z7,z4,z129,z6,z613]),(0,[z2,z195,z3,z5,z6,z44]),(0,[z335,z7,z3,z13,z5,z6])],[(0,[z2,z7,z1000,z4,z5,z6]),(0,[z12,z623,z7,z3,z5,z6]),(0,[z2,z7,z3,z1001,z5,z6]),(0,[z1002,z7,z3,z4,z5,z6]),(0,[z2,z1003,z3,z4,z5,z6]),(0,[z2,z7,z21,z5,z135,z136]),(0,[z2,z990,z3,z5,z6,z44])],[(0,[z39,z3,z660,z4,z5,z6]),(0,[z2,z7,z3,z1004,z5,z6]),(1,[z7,z3,z760,z5,z6]),(0,[z2,z806,z3,z4,z5,z6]),(0,[z2,z7,z1005,z4,z5,z6])],[(0,[z2,z7,z3,z5,z6,z1006]),(0,[z2,z7,z3,z336,z5,z6]),(0,[z347,z2,z3,z4,z5,z45]),(0,[z2,z7,z3,z1007,z5,z6]),(0,[z2,z7,z3,z5,z1008,z6])],[(0,[z2,z3,z4,z5,z1009,z6])]],
   [[(0,[z2,z7,z3,z4,z1010,z6]),(0,[z217,z451,z2,z3,z5,z6]),(0,[z7,z3,z15,z25,z5,z6]),(0,[z2,z3,z4,z1011,z5,z6]),(0,[z2,z7,z3,z4,z5,z1012]),(0,[z2,z7,z3,z4,z5,z1013]),(0,[z141,z2,z22,z4,z5,z6]),(0,[z114,z7,z3,z11,z5,z6]),(0,[z101,z2,z7,z450,z5,z86])],[(0,[z1,z725,z3,z4,z5,z6]),(0,[z2,z7,z1014,z4,z5,z6]),(0,[z2,z7,z1015,z4,z5,z6]),(0,[z2,z7,z1016,z4,z5,z6]),(0,[z1017,z7,z3,z4,z5,z6])],[(0,[z2,z7,z1018,z4,z5,z6]),(0,[z2,z7,z3,z267,z5,z6])],[(0,[z2,z1019,z3,z4,z5,z6])],[(0,[z2,z3,z4,z56,z231,z6]),(0,[z303,z116,z7,z3,z9,z6]),(0,[z2,z7,z3,z5,z6,z1020]),(0,[z1021,z7,z3,z4,z5,z6]),(0,[z2,z7,z3,z1022,z5,z6])],[(0,[z7,z281,z746,z4,z5,z6]),(0,[z2,z506,z3,z152,z5,z6]),(0,[z2,z7,z1023,z4,z5,z6]),(0,[z2,z7,z157,z4,z5,z6]),(0,[z1024,z7,z3,z4,z5,z6]),(0,[z2,z7,z21,z4,z5,z565]),(0,[z1017,z7,z3,z5,z6,z44]),(0,[z601,z2,z7,z11,z5,z6])],[(0,[z1025,z2,z7,z4,z5,z6]),(0,[z2,z1026,z3,z4,z5,z6]),(0,[z2,z7,z3,z4,z43,z414]),(0,[z2,z7,z107,z439,z5,z6])],[(0,[z2,z7,z3,z1027,z5,z6]),(0,[z2,z7,z3,z1028,z5,z6])]],
   [[(0,[z2,z3,z125,z5,z6,z44]),(0,[z556,z2,z22,z4,z5,z6]),(0,[z646,z2,z3,z152,z5,z6]),(0,[z0,z223,z2,z3,z95,z6]),(0,[z2,z7,z4,z1029,z5,z6]),(0,[z2,z1030,z3,z4,z5,z6]),(0,[z335,z7,z3,z11,z5,z6]),(0,[z3,z5,z6,z96,z44,z920]),(0,[z173,z148,z3,z4,z5,z6])],[(0,[z2,z7,z4,z5,z6,z1031]),(0,[z2,z3,z11,z125,z5,z6]),(0,[z2,z7,z157,z5,z6,z44]),(0,[z7,z3,z4,z5,z1032,z6]),(0,[z211,z7,z3,z267,z5,z6])],[(0,[z2,z7,z1033,z4,z5,z6])],[(0,[z2,z190,z457,z4,z5,z6]),(0,[z2,z7,z3,z1034,z5,z6]),(0,[z2,z94,z3,z4,z5,z317]),(0,[z1035,z7,z3,z4,z5,z6]),(0,[z1036,z7,z3,z4,z5,z6])],[(0,[z2,z7,z3,z1037,z5,z6]),(0,[z2,z7,z4,z5,z402,z86]),(0,[z2,z1038,z3,z4,z5,z6]),(0,[z2,z79,z4,z129,z192,z6])],[(0,[z2,z7,z3,z4,z1039,z6]),(0,[z7,z3,z1040,z4,z5,z6]),(0,[z2,z7,z1041,z11,z5,z6])],[(0,[z1042,z2,z7,z3,z5,z6]),(0,[z303,z7,z4,z270,z9,z6]),(0,[z223,z2,z142,z3,z5,z6]),(0,[z1043,z2,z7,z3,z5,z6])],[(0,[z97,z217,z8,z4,z5,z6]),(0,[z7,z3,z746,z4,z5,z6]),(0,[z2,z7,z67,z194,z5,z6]),(0,[z34,z2,z3,z152,z5,z6]),(0,[z2,z7,z4,z5,z6,z1044]),(0,[z120,z2,z7,z3,z5,z721]),(0,[z2,z7,z37,z267,z5,z6])]],
   [[(0,[z2,z7,z1045,z4,z5,z6]),(0,[z12,z7,z3,z5,z6,z187]),(0,[z2,z1046,z3,z4,z5,z6]),(0,[z14,z7,z3,z5,z69,z44]),(0,[z2,z7,z4,z5,z135,z753]),(0,[z2,z3,z4,z5,z6,z920])],[(0,[z2,z7,z3,z4,z1047,z6]),(0,[z2,z7,z3,z4,z1048,z6]),(0,[z12,z2,z47,z3,z5,z6]),(0,[z2,z7,z3,z358,z5,z6]),(0,[z101,z2,z7,z5,z86,z44]),(0,[z54,z7,z3,z5,z6,z96]),(0,[z7,z3,z1040,z5,z6,z44])],[(0,[z2,z7,z3,z1049,z5,z6]),(0,[z2,z7,z3,z1050,z5,z6]),(0,[z2,z7,z3,z5,z399,z6]),(0,[z2,z142,z3,z306,z5,z6]),(0,[z2,z7,z3,z6,z44,z1051])],[(0,[z2,z1052,z3,z4,z5,z6]),(0,[z2,z7,z3,z1053,z5,z6]),(0,[z2,z7,z4,z5,z6,z1054]),(0,[z2,z524,z87,z4,z5,z6]),(0,[z2,z7,z1055,z4,z5,z6]),(0,[z2,z319,z107,z4,z5,z6]),(0,[z36,z2,z7,z3,z4,z261])],[(0,[z2,z7,z3,z5,z6,z1056]),(0,[z2,z7,z3,z4,z5,z1057]),(0,[z2,z1058,z3,z4,z5,z6]),(0,[z2,z7,z3,z11,z5,z610]),(0,[z2,z7,z4,z5,z6,z1059])],[(0,[z2,z7,z3,z1060,z5,z6]),(0,[z97,z7,z8,z4,z5,z6])],[(0,[z2,z1061,z3,z4,z5,z6]),(0,[z2,z7,z3,z1062,z5,z6]),(0,[z2,z7,z5,z6,z44,z1059])],[(0,[z2,z3,z4,z1063,z5,z6]),(0,[z7,z3,z4,z130,z9,z6]),(0,[z2,z55,z3,z4,z637,z6]),(0,[z335,z7,z3,z11,z5,z44])]],
   [[(0,[z2,z7,z3,z5,z6,z1064]),(0,[z2,z7,z3,z4,z1065,z6]),(0,[z84,z2,z4,z5,z270,z6]),(0,[z823,z2,z7,z3,z5,z6]),(0,[z2,z7,z3,z4,z787,z6]),(0,[z2,z7,z3,z18,z771,z6]),(0,[z36,z2,z7,z3,z439,z261])],[(0,[z97,z7,z8,z5,z6,z44]),(0,[z2,z7,z3,z11,z5,z24]),(0,[z2,z643,z190,z4,z5,z6]),(0,[z2,z7,z79,z11,z129,z6]),(0,[z121,z2,z3,z109,z5,z6])],[(0,[z39,z3,z4,z23,z5,z6]),(0,[z12,z7,z3,z5,z119,z6]),(0,[z2,z7,z3,z1066,z5,z6]),(0,[z2,z3,z11,z5,z192,z6])],[(0,[z39,z3,z4,z5,z6,z29]),(0,[z2,z3,z4,z5,z1067,z6]),(0,[z145,z2,z7,z3,z11,z5]),(0,[z2,z7,z3,z4,z5,z1068]),(0,[z164,z2,z468,z4,z5,z45]),(0,[z2,z7,z169,z768,z5,z6]),(0,[z2,z7,z3,z5,z44,z273])],[(0,[z2,z7,z3,z1069,z5,z6]),(0,[z2,z7,z230,z4,z5,z6]),(0,[z2,z7,z3,z1070,z5,z6]),(0,[z2,z7,z3,z170,z5,z6]),(0,[z2,z1071,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z1072,z6])],[(0,[z1,z2,z3,z172,z5,z6]),(0,[z2,z7,z1073,z4,z5,z6]),(0,[z145,z300,z2,z7,z4,z5]),(0,[z2,z1074,z3,z4,z5,z6]),(0,[z2,z7,z1075,z4,z5,z6]),(0,[z2,z7,z5,z6,z26,z44]),(0,[z2,z7,z3,z4,z5,z810])],[(0,[z2,z495,z3,z238,z5,z6]),(0,[z2,z7,z3,z1076,z5,z6]),(0,[z2,z7,z3,z5,z213,z44]),(0,[z2,z7,z3,z5,z6,z721])],[(0,[z7,z3,z1077,z4,z5,z6]),(0,[z2,z7,z3,z710,z5,z6]),(0,[z0,z2,z3,z399,z95,z6]),(0,[z2,z7,z3,z421,z5,z6]),(0,[z2,z7,z3,z456,z6,z234]),(0,[z2,z319,z37,z4,z5,z6])]],
   [[(0,[z2,z7,z3,z1078,z5,z6]),(0,[z2,z7,z3,z4,z5,z1079]),(0,[z300,z114,z7,z4,z5,z6]),(0,[z2,z7,z3,z1080,z5,z6]),(0,[z2,z7,z1081,z4,z5,z6]),(0,[z2,z3,z4,z710,z5,z6]),(1,[z2,z3,z4,z5,z780]),(0,[z2,z7,z3,z450,z5,z6]),(0,[z946,z114,z3,z4,z5,z6]),(0,[z101,z2,z195,z4,z5,z86])],[(0,[z303,z7,z3,z4,z9,z6]),(0,[z2,z7,z1082,z4,z5,z6]),(0,[z2,z94,z3,z5,z61,z44])],[(0,[z2,z7,z3,z5,z402,z44]),(0,[z2,z7,z3,z1083,z5,z6]),(0,[z2,z7,z3,z1084,z5,z6])],[(0,[z1085,z2,z7,z3,z5,z6]),(0,[z164,z2,z157,z4,z5,z45])],[(0,[z512,z2,z3,z152,z5,z6]),(0,[z145,z104,z7,z3,z4,z5]),(0,[z2,z7,z3,z5,z6,z1086]),(0,[z2,z1087,z3,z4,z5,z6]),(0,[z2,z7,z3,z5,z6,z1088]),(0,[z2,z7,z4,z5,z6,z249]),(0,[z1089,z2,z7,z3,z5,z6])],[(0,[z2,z7,z3,z1090,z5,z6]),(0,[z12,z7,z3,z25,z5,z6]),(0,[z1091,z7,z3,z4,z5,z6]),(0,[z1092,z7,z3,z4,z5,z6])],[(0,[z2,z1093,z3,z4,z5,z6]),(0,[z2,z7,z3,z5,z6,z1094]),(0,[z2,z1095,z3,z4,z5,z6]),(0,[z2,z7,z5,z6,z44,z249])],[(0,[z1096,z7,z3,z4,z5,z6]),(0,[z2,z142,z3,z238,z5,z6]),(0,[z2,z7,z21,z4,z5,z753]),(0,[z72,z335,z7,z3,z5,z6])]],
   [[(0,[z114,z7,z3,z4,z5,z6]),(0,[z2,z7,z4,z5,z6,z26]),(0,[z824,z3,z4,z5,z6,z96])],[(0,[z2,z7,z3,z1097,z5,z6]),(0,[z1098,z2,z7,z3,z5,z215]),(0,[z256,z7,z3,z18,z13,z6]),(0,[z335,z193,z7,z3,z5,z6]),(0,[z193,z2,z7,z5,z6,z183]),(0,[z200,z7,z3,z275,z5,z6]),(0,[z102,z2,z7,z3,z103,z6])],[(0,[z1099,z2,z7,z3,z5,z6]),(0,[z2,z1100,z3,z4,z5,z6]),(0,[z2,z7,z593,z169,z5,z6]),(0,[z7,z3,z11,z5,z96,z44]),(0,[z671,z2,z7,z3,z6,z324]),(0,[z2,z148,z3,z267,z5,z6])],[(0,[z1101,z2,z7,z4,z5,z6]),(0,[z2,z7,z3,z5,z419,z44]),(0,[z2,z7,z3,z60,z5,z6]),(0,[z335,z7,z67,z3,z5,z6])],[(0,[z2,z7,z5,z6,z26,z187]),(0,[z2,z142,z47,z3,z5,z6]),(0,[z114,z7,z3,z5,z6,z44])],[(0,[z2,z142,z3,z5,z272,z6]),(0,[z601,z2,z7,z4,z5,z6]),(0,[z2,z7,z4,z5,z135,z367])],[(0,[z7,z3,z4,z5,z6,z96]),(0,[z2,z7,z4,z5,z1102,z6]),(0,[z1103,z7,z3,z4,z5,z6]),(0,[z2,z7,z3,z196,z43,z48])],[(0,[z2,z7,z3,z1104,z5,z6]),(0,[z2,z7,z3,z5,z6,z136]),(0,[z2,z1105,z3,z4,z5,z6])]],
   [[(0,[z335,z7,z3,z4,z5,z6]),(0,[z2,z7,z3,z5,z1106,z6]),(0,[z2,z3,z4,z5,z61,z780]),(0,[z2,z1107,z3,z4,z5,z6]),(0,[z173,z7,z3,z267,z5,z6])],[(0,[z303,z7,z3,z93,z9,z6]),(0,[z2,z7,z3,z1108,z5,z6]),(0,[z2,z7,z3,z1109,z5,z6]),(0,[z104,z7,z3,z4,z5,z775]),(0,[z2,z524,z3,z11,z5,z6]),(0,[z601,z2,z7,z5,z6,z44])],[(0,[z2,z7,z3,z5,z1110,z6])],[(0,[z2,z7,z3,z4,z5,z1111]),(0,[z7,z3,z760,z150,z5,z6]),(0,[z2,z81,z3,z11,z5,z6]),(0,[z2,z7,z3,z4,z5,z1112]),(0,[z2,z3,z4,z5,z6,z980]),(0,[z2,z7,z3,z11,z5,z537])],[(0,[z2,z3,z4,z5,z1113,z6]),(0,[z84,z2,z3,z11,z5,z6]),(0,[z2,z7,z163,z5,z6,z26]),(0,[z2,z3,z710,z152,z5,z6]),(0,[z165,z2,z7,z178,z5,z6]),(0,[z335,z7,z3,z5,z6,z44])],[(0,[z2,z7,z3,z1114,z5,z6]),(0,[z2,z7,z3,z1115,z5,z6]),(0,[z2,z1116,z3,z4,z5,z6]),(0,[z2,z7,z3,z5,z6,z1117]),(0,[z49,z2,z7,z112,z6,z44]),(0,[z1118,z7,z3,z4,z5,z6]),(0,[z2,z7,z1041,z4,z5,z6])],[],[(0,[z2,z7,z1119,z4,z5,z6]),(0,[z2,z7,z3,z5,z6,z1120]),(0,[z2,z7,z1121,z4,z5,z6]),(0,[z2,z7,z3,z11,z5,z548]),(0,[z1122,z2,z3,z4,z5,z6]),(0,[z2,z47,z3,z11,z5,z6])]],
   [[(0,[z2,z7,z3,z1123,z5,z6]),(0,[z2,z7,z862,z4,z5,z6]),(0,[z2,z7,z3,z1124,z5,z6]),(0,[z2,z7,z3,z4,z5,z1125]),(0,[z2,z7,z3,z4,z5,z753])],[(0,[z1,z653,z3,z4,z5,z6]),(0,[z7,z746,z8,z4,z5,z6]),(0,[z2,z3,z4,z1126,z5,z6]),(0,[z14,z7,z3,z11,z5,z69])],[(0,[z2,z7,z3,z1127,z5,z6]),(0,[z2,z7,z3,z5,z6,z1128]),(0,[z2,z7,z4,z5,z1129,z6]),(0,[z2,z3,z11,z5,z6,z278]),(0,[z34,z2,z3,z710,z5,z6]),(0,[z7,z3,z4,z5,z932,z6])],[(0,[z1,z174,z3,z4,z5,z6]),(0,[z2,z264,z3,z238,z5,z6]),(0,[z104,z7,z3,z4,z5,z546]),(0,[z2,z7,z87,z163,z5,z6]),(0,[z2,z7,z3,z1130,z5,z6]),(0,[z2,z1131,z3,z4,z5,z6]),(0,[z999,z114,z3,z4,z5,z6])],[(0,[z2,z7,z4,z5,z6,z1132]),(0,[z0,z2,z3,z4,z744,z6]),(0,[z2,z7,z3,z5,z6,z1133]),(0,[z36,z173,z7,z3,z4,z261])],[(0,[z145,z2,z7,z3,z836,z5]),(0,[z2,z7,z1134,z4,z5,z6])],[(0,[z2,z7,z3,z163,z5,z6]),(0,[z145,z7,z3,z15,z4,z5]),(0,[z2,z7,z3,z5,z1135,z6]),(0,[z2,z7,z3,z1136,z5,z6]),(0,[z2,z7,z5,z6,z44,z1132]),(0,[z36,z2,z7,z3,z44,z261])],[(0,[z2,z3,z4,z5,z215,z298]),(0,[z36,z2,z7,z3,z4,z323]),(0,[z7,z3,z4,z5,z88,z775]),(0,[z2,z190,z4,z5,z587,z6]),(0,[z2,z7,z3,z1137,z5,z6]),(0,[z2,z7,z3,z1138,z5,z6]),(0,[z2,z7,z3,z5,z6,z1139]),(0,[z2,z7,z79,z129,z6,z44])]],
   [[(0,[z1140,z2,z3,z4,z5,z6]),(0,[z1141,z7,z3,z4,z5,z6]),(0,[z2,z7,z468,z4,z5,z6]),(0,[z2,z7,z3,z1142,z5,z6])],[(0,[z2,z3,z4,z5,z6,z1143]),(0,[z2,z1144,z3,z4,z5,z6]),(0,[z2,z7,z1145,z4,z5,z6]),(0,[z164,z2,z3,z563,z5,z45]),(0,[z2,z7,z79,z4,z129,z6]),(0,[z2,z3,z1146,z4,z5,z6]),(0,[z2,z1147,z3,z4,z5,z6])],[(0,[z2,z7,z3,z4,z5,z1148]),(0,[z1149,z2,z7,z3,z5,z6]),(0,[z2,z7,z3,z4,z5,z775]),(0,[z2,z7,z3,z1150,z5,z6]),(0,[z101,z2,z7,z421,z5,z86])],[],[(0,[z2,z7,z21,z4,z5,z98]),(0,[z14,z7,z3,z4,z5,z309]),(0,[z66,z2,z3,z125,z5,z6]),(0,[z66,z7,z3,z5,z6,z96]),(0,[z2,z7,z87,z11,z5,z6]),(0,[z2,z7,z3,z1151,z5,z6]),(1,[z2,z3,z710,z5,z6]),(0,[z2,z7,z3,z5,z317,z44]),(0,[z2,z7,z468,z5,z6,z44]),(0,[z1152,z2,z7,z4,z5,z6]),(0,[z2,z7,z3,z1153,z5,z6]),(0,[z2,z7,z3,z11,z5,z721])],[(0,[z2,z725,z3,z4,z5,z6]),(0,[z10,z7,z4,z5,z6,z373])],[(0,[z2,z7,z3,z5,z6,z1154]),(1,[z7,z746,z4,z5,z6]),(0,[z1155,z2,z7,z3,z5,z6]),(0,[z2,z7,z3,z4,z5,z1156]),(0,[z1098,z2,z7,z3,z5,z6])],[(0,[z2,z7,z3,z1157,z5,z6]),(0,[z514,z2,z3,z4,z95,z6])]],
   [[(0,[z300,z7,z8,z4,z5,z6]),(0,[z2,z3,z4,z5,z1158,z6]),(0,[z49,z50,z7,z4,z112,z6]),(0,[z2,z7,z3,z439,z5,z6]),(0,[z2,z7,z107,z11,z5,z6])],[(0,[z97,z7,z746,z4,z5,z6]),(0,[z2,z7,z3,z5,z6,z1159]),(0,[z300,z2,z7,z5,z93,z6]),(0,[z1160,z2,z3,z4,z5,z6]),(0,[z14,z7,z3,z4,z5,z775]),(0,[z104,z3,z4,z5,z88,z278]),(0,[z2,z328,z190,z4,z5,z6])],[(0,[z197,z2,z862,z4,z5,z6]),(0,[z2,z7,z3,z13,z771,z6])],[(0,[z2,z7,z4,z5,z1161,z6]),(0,[z84,z2,z3,z5,z93,z6]),(0,[z0,z2,z3,z11,z95,z6]),(0,[z223,z2,z47,z3,z5,z6]),(0,[z2,z328,z79,z4,z129,z6])],[(0,[z2,z3,z4,z5,z1162,z6]),(0,[z2,z7,z1163,z4,z5,z6]),(0,[z2,z7,z3,z338,z5,z44]),(0,[z2,z7,z3,z18,z13,z6])],[(0,[z451,z7,z3,z5,z9,z6])],[(0,[z2,z7,z21,z11,z5,z135])],[(0,[z335,z7,z3,z15,z5,z6]),(0,[z361,z7,z3,z4,z9,z6]),(0,[z248,z2,z3,z152,z5,z6]),(0,[z2,z94,z3,z4,z5,z61]),(1,[z2,z7,z3,z771,z6]),(0,[z211,z7,z3,z439,z5,z6])]],
   [[(0,[z2,z7,z3,z4,z5,z1164])],[(0,[z7,z3,z4,z760,z5,z6]),(0,[z2,z7,z3,z11,z5,z620]),(0,[z2,z7,z4,z5,z270,z215]),(0,[z7,z3,z4,z1165,z5,z6]),(0,[z2,z3,z1166,z4,z5,z6]),(0,[z335,z7,z3,z5,z6,z225])],[(0,[z2,z3,z5,z6,z278,z44]),(0,[z1167,z2,z7,z3,z4,z6]),(0,[z7,z3,z4,z5,z1168,z6]),(0,[z7,z3,z4,z5,z6,z972])],[(0,[z2,z94,z3,z4,z5,z644]),(0,[z2,z1169,z3,z4,z5,z6]),(0,[z2,z1170,z3,z4,z5,z6]),(0,[z2,z519,z3,z11,z5,z6]),(0,[z72,z2,z7,z3,z103,z6])],[(0,[z243,z7,z3,z4,z9,z6]),(0,[z1167,z2,z7,z3,z6,z44])],[(0,[z2,z7,z3,z1171,z5,z6]),(0,[z1172,z2,z7,z4,z5,z6]),(0,[z2,z7,z3,z5,z6,z1173]),(0,[z2,z319,z3,z4,z5,z6]),(0,[z165,z2,z7,z768,z5,z6]),(0,[z2,z7,z37,z439,z5,z6])],[(0,[z2,z7,z3,z5,z1106,z215]),(0,[z2,z157,z4,z5,z6,z45]),(0,[z2,z7,z79,z4,z541,z6]),(0,[z120,z7,z3,z5,z96,z44]),(0,[z36,z2,z7,z4,z249,z261]),(0,[z2,z7,z1174,z4,z5,z6])],[(0,[z2,z3,z4,z5,z363,z45]),(0,[z2,z7,z3,z1175,z5,z6]),(0,[z2,z128,z862,z4,z5,z6]),(0,[z7,z3,z5,z6,z44,z816])]],
   [[(0,[z1176,z2,z7,z3,z4,z5]),(0,[z335,z7,z3,z25,z5,z6]),(0,[z104,z7,z3,z163,z5,z88]),(0,[z335,z7,z3,z5,z6,z244]),(0,[z166,z2,z7,z491,z5,z6])],[(0,[z2,z524,z3,z4,z5,z6]),(0,[z217,z2,z3,z11,z5,z6]),(0,[z1177,z7,z3,z4,z5,z6]),(0,[z2,z319,z3,z5,z6,z44])],[(0,[z2,z142,z3,z422,z5,z6]),(0,[z2,z7,z1178,z4,z5,z6]),(0,[z2,z3,z4,z5,z6,z1179]),(0,[z200,z7,z3,z15,z5,z6]),(0,[z2,z7,z3,z4,z6,z1051])],[(0,[z2,z81,z3,z4,z5,z6]),(0,[z2,z7,z1180,z4,z5,z6]),(0,[z2,z3,z4,z5,z6,z1181]),(0,[z104,z7,z3,z5,z88,z44]),(0,[z335,z7,z3,z238,z5,z6]),(0,[z2,z1182,z3,z4,z5,z6]),(0,[z2,z7,z3,z4,z5,z1183]),(0,[z1184,z7,z3,z4,z5,z6]),(0,[z2,z7,z3,z5,z721,z44]),(0,[z2,z7,z11,z1029,z5,z6])],[(0,[z2,z3,z4,z5,z298,z6]),(0,[z2,z1185,z3,z4,z5,z6]),(0,[z2,z7,z3,z380,z5,z44]),(0,[z2,z7,z1186,z4,z5,z6]),(0,[z2,z7,z468,z358,z5,z6]),(0,[z7,z3,z11,z5,z1032,z6]),(0,[z211,z319,z3,z4,z5,z6])],[(0,[z2,z7,z3,z1187,z5,z6]),(0,[z1188,z2,z7,z3,z4,z6]),(0,[z2,z524,z3,z5,z6,z44]),(1,[z2,z862,z4,z5,z6]),(0,[z1189,z7,z3,z4,z5,z6])],[(0,[z2,z7,z3,z5,z93,z6]),(0,[z2,z128,z190,z4,z5,z6]),(0,[z49,z2,z7,z11,z112,z6]),(0,[z7,z3,z5,z6,z96,z44])],[(0,[z7,z725,z3,z4,z5,z6]),(0,[z2,z81,z3,z5,z6,z44]),(0,[z145,z116,z2,z7,z3,z5]),(0,[z2,z47,z3,z4,z5,z6]),(0,[z2,z7,z3,z5,z535,z44]),(0,[z2,z1190,z3,z4,z5,z6])]],
   [[(0,[z2,z7,z3,z1191,z5,z6]),(0,[z2,z7,z3,z4,z5,z1192]),(0,[z2,z7,z21,z4,z5,z467]),(0,[z2,z7,z3,z5,z6,z583]),(0,[z1193,z7,z3,z4,z5,z6])],[(0,[z14,z7,z3,z4,z5,z69]),(0,[z2,z3,z5,z6,z278,z187]),(0,[z2,z824,z3,z4,z5,z6])],[(0,[z2,z7,z3,z1194,z5,z6]),(0,[z2,z128,z190,z5,z6,z44]),(0,[z2,z7,z785,z11,z5,z6])],[(0,[z2,z7,z3,z11,z5,z245]),(0,[z2,z7,z3,z5,z6,z1195]),(0,[z2,z7,z230,z5,z6,z44]),(0,[z2,z47,z3,z5,z6,z44]),(0,[z3,z4,z5,z6,z96,z920])],[(0,[z97,z7,z266,z8,z5,z6]),(0,[z1196,z2,z7,z3,z5,z6]),(0,[z7,z3,z4,z5,z119,z6]),(0,[z2,z7,z3,z5,z663,z44]),(0,[z2,z7,z3,z4,z5,z1197]),(0,[z1198,z2,z7,z3,z5,z6]),(0,[z1199,z2,z7,z3,z4,z5]),(0,[z2,z7,z1200,z4,z5,z6]),(0,[z2,z7,z157,z358,z5,z6]),(0,[z2,z7,z3,z1201,z5,z6]),(0,[z2,z195,z3,z421,z5,z6]),(0,[z36,z2,z7,z3,z267,z261])],[(0,[z2,z7,z4,z5,z6,z1202]),(0,[z2,z7,z3,z5,z1203,z6]),(0,[z2,z55,z230,z4,z56,z6]),(0,[z164,z2,z3,z11,z5,z45]),(1,[z2,z7,z768,z5,z6]),(0,[z2,z195,z3,z450,z5,z6]),(0,[z2,z824,z3,z5,z6,z44]),(0,[z2,z713,z3,z4,z5,z6])],[(0,[z2,z3,z4,z876,z5,z6]),(0,[z2,z7,z3,z1204,z5,z6]),(0,[z1205,z7,z3,z4,z5,z6]),(0,[z2,z7,z3,z563,z5,z6]),(0,[z101,z2,z7,z4,z5,z296]),(0,[z2,z132,z3,z5,z6,z490]),(0,[z36,z2,z7,z37,z4,z261])],[(0,[z2,z7,z3,z4,z5,z1206]),(0,[z66,z7,z3,z760,z5,z6]),(0,[z7,z3,z4,z5,z775,z69]),(0,[z718,z7,z3,z4,z5,z6]),(0,[z2,z7,z1207,z4,z5,z6]),(0,[z101,z2,z7,z4,z5,z753]),(0,[z2,z7,z4,z5,z753,z86]),(0,[z256,z7,z3,z11,z5,z6])]]]

def SA : ℕ × List W → Bool := fun c => !inB2 8 256 bkA c

def SB : ℕ × List W → Bool := fun c => !inB2 8 256 bkB c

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
theorem pb0 : chunkB SB 1 ((bkA.flatten.flatten.drop 0).take 530) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb1 : chunkB SB 1 ((bkA.flatten.flatten.drop 530).take 531) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb2 : chunkB SB 1 ((bkA.flatten.flatten.drop 1061).take 169) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pbend : ((bkA.flatten.flatten.drop 1230)).isEmpty = true := by
  decide +kernel

theorem windowsB : windowsG (chunkB SB 1) bkA.flatten.flatten 0 [530, 531, 169] = true :=
  windowsG_cons pb0 (windowsG_cons pb1 (windowsG_cons pb2 (windowsG_nil pbend)))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc0 : chunkOK 5 ((bkB.flatten.drop 0).take 114).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc1 : chunkOK 5 ((bkB.flatten.drop 114).take 119).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc2 : chunkOK 5 ((bkB.flatten.drop 233).take 23).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pcend : ((bkB.flatten.drop 256)).isEmpty = true := by
  decide +kernel

theorem windowsC : windowsF 5 bkB.flatten 0 [114, 119, 23] = true :=
  windowsF_cons pc0 (windowsF_cons pc1 (windowsF_cons pc2 (windowsF_nil pcend)))

theorem reject : search 8 rows = false :=
  search_false_C2 (dp := 0) (J := 5) (d := 2) (g1 := 8) (nb1 := 256) (g2 := 8) (nb2 := 256) (by norm_num) gf windowsC windowsB windowsA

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

end PEqualNP.Outside.L_meta_88529

theorem PEqualNP.Outside.L_meta_88529 :
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4008372936 * 2 ^ 32 + 4003523072) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4008372936 * 2 ^ 32 + 4003523072) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_88529.solve