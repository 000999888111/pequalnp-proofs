import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_88563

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
  Nat.testBit (4277071598 * 2 ^ 32 + 4205488808) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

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
  [(0xa004000000800425#64 ++ 0xfffa04924981ffff#64 : BitVec 128),
   (0x43f8092492715292#64 ++ 0x6ff61b6db6715293#64 : BitVec 128),
   (0x0550638e38366318#64 ++ 0x9aafe38e387e631c#64 : BitVec 128),
   (0x0a60bc0fc05b83c0#64 ++ 0x199ffc0fc07f83e0#64 : BitVec 128),
   (0x1380dff0006df800#64 ++ 0x187ffff0007ffc00#64 : BitVec 128),
   (0x1c00f6db6d000000#64 ++ 0x07feffffff800000#64 : BitVec 128)]

def witness : Circuit :=
  ⟨[⟨.or, [0, 1]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [6, 5]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [0, 9]⟩, ⟨.and, [10, 4]⟩, ⟨.or, [8, 11]⟩, ⟨.or, [7, 3]⟩, ⟨.and, [0, 13]⟩, ⟨.or, [14, 12]⟩], 15⟩

def mkw (a b : BitVec 64) : W := a ++ b

def z0 : W := mkw 0x0550638e38366318 0x9aafe38e387e631c

def z1 : W := mkw 0x0a60bc0fc05b83c0 0x199ffc0fc07f83e0

def z2 : W := mkw 0x1380dff0006df800 0x187ffff0007ffc00

def z3 : W := mkw 0x1ae0bc7fc05b9bc0 0x19dffc7fc07f9fe0

def z4 : W := mkw 0x1c00f6db6d000000 0x07feffffff800000

def z5 : W := mkw 0x43f8092492715292 0x6ff61b6db6715293

def z6 : W := mkw 0xa004000000800425 0xfffa04924981ffff

def z7 : W := mkw 0x15d063fe38367b18 0x9aefe3fe387e7f1c

def z8 : W := mkw 0x5398dff0126df812 0x7e7ffff0367ffc13

def z9 : W := mkw 0x0000000000000000 0x828000020800031c

def z10 : W := mkw 0x0860200fc01203c0 0x0180000fc00003e0

def z11 : W := mkw 0x118043f000247800 0x006003f000007c00

def z12 : W := mkw 0x0800b40b400a8140 0x1009e402400e8160

def z13 : W := mkw 0x1e60fedfed5b83c0 0x1fffffffffff83e0

def z14 : W := mkw 0x1000d6d0000ca800 0x1009e490000eac00

def z15 : W := mkw 0x53f8dff4927dfa92 0x7ffffffdb67ffe93

def z16 : W := mkw 0xa004000000800425 0x6ff204104181def3

def z17 : W := mkw 0x0150210e10366318 0x988fe00e007e631c

def z18 : W := mkw 0x140042d02d000000 0x066003f03f800000

def z19 : W := mkw 0xbc04f6db6d800425 0xfffeffffff81ffff

def z20 : W := mkw 0xb384dff000edfc25 0xfffffff249ffffff

def z21 : W := mkw 0x1f80fffb6d6df800 0x187ffffdb67ffc00

def z22 : W := mkw 0x1f70ffdffd7fe3d8 0x9fffffffffffe3fc

def z23 : W := mkw 0x0400628a28062108 0x9009e082080e210c

def z24 : W := mkw 0xa554638e38b6673d 0xffffe79e79ffffff

def z25 : W := mkw 0x12809c7000499800 0x187a1cf00001fc00

def z26 : W := mkw 0x02009c0000498000 0x181ffc00007f8000

def z27 : W := mkw 0x4bf8bd2fd27bd3d2 0x7fffff6ff67fd3f3

def z28 : W := mkw 0x0380092000615000 0x08761b6000715000

def z29 : W := mkw 0x0040200e00120300 0x188fe00e007e0300

def z30 : W := mkw 0x0f70ff8ff87fe3d8 0x9bbfff8ff87fe3fc

def z31 : W := mkw 0xa454200e3892073d 0xfffa049e7981ffff

def z32 : W := mkw 0x1100d7d000246000 0x187ffff0007e6000

def z33 : W := mkw 0x5aa89c71c7411082 0x65501c71c7811083

def z34 : W := mkw 0x0050000410100210 0x0280000c30000210

def z35 : W := mkw 0x0200080000410000 0x0816180000710000

def z36 : W := mkw 0x0440628e28162308 0x988fe08e087e230c

def z37 : W := mkw 0x0a60bc0fc05b83c0 0x1805f80d807f83e0

def z38 : W := mkw 0x0000000000000000 0x6ff2000000015293

def z39 : W := mkw 0xe3fc092492f156b7 0xfffe1ffffff1ffff

def z40 : W := mkw 0x0100438000246000 0x187fe790007ffc00

def z41 : W := mkw 0xa004000000800425 0xe660009009807c1f

def z42 : W := mkw 0x0260080480510280 0x0ff61b6db6710280

def z43 : W := mkw 0xa864200fc09207e5 0xe780000fc98003ff

def z44 : W := mkw 0xaa64bc0fc0db87e5 0xfffffc9fc9ffffff

def z45 : W := mkw 0xe3fc092492f156b7 0xf80000000071ffff

def z46 : W := mkw 0x0150010410366318 0x00010000007e0000

def z47 : W := mkw 0x0150010410304210 0x0aa6030c30704210

def z48 : W := mkw 0x0000000000000000 0x181a040000018000

def z49 : W := mkw 0x0000000000000000 0x19fa04924001ffe0

def z50 : W := mkw 0x118043f000247800 0x0000036000000000

def z51 : W := mkw 0xa004000000800425 0x900804924980ad6c

def z52 : W := mkw 0xa004000000800425 0xf80000000001ffff

def z53 : W := mkw 0xa004000000800425 0x65000000418000e3

def z54 : W := mkw 0x1d50f7df7d366318 0x9ffffffffffe631c

def z55 : W := mkw 0x0150010410304210 0x6ff6030c30715293

def z56 : W := mkw 0xb804945145800425 0x65501c71c7819ce3

def z57 : W := mkw 0x0000200a00020100 0x1009e002000e0100

def z58 : W := mkw 0x43b8092092615092 0x67701b61b6015093

def z59 : W := mkw 0x1400f6da280ea908 0x9009e492080ead0c

def z60 : W := mkw 0x1380dff0006df800 0x0065fbf0007e7c00

def z61 : W := mkw 0x1c00f6db6d000000 0x0004fb6db6000000

def z62 : W := mkw 0x43f8092492715292 0x6d50186186715293

def z63 : W := mkw 0x03804ba000657000 0x187ffbe0007f7000

def z64 : W := mkw 0x42a8082082411082 0x6550186186011083

def z65 : W := mkw 0x4ae8bc2fc25b93c2 0x7ddffc6fc67f93e3

def z66 : W := mkw 0x4398092012615012 0x6e761b6036715013

def z67 : W := mkw 0x0550638e38366318 0x9bbfe78e787fe3fc

def z68 : W := mkw 0x17d0fffe387ffb18 0x9aaffbee387e631c

def z69 : W := mkw 0x43f8092492715292 0x00041b6db6700000

def z70 : W := mkw 0x0000000000000000 0x199a0402400183e0

def z71 : W := mkw 0x0550638e38366318 0x0005e30c307e0000

def z72 : W := mkw 0x42f8082492511292 0x67d0186db6011293

def z73 : W := mkw 0x43f809249277739a 0xf8010000007f739f

def z74 : W := mkw 0x13804bf0006df800 0x186103f0007ffc00

def z75 : W := mkw 0x0000000000000000 0x07f61b6db6000000

def z76 : W := mkw 0x0550638e38366318 0x9809e082087e631c

def z77 : W := mkw 0x0000000000000000 0x6ffa049249815293

def z78 : W := mkw 0x0510438038246018 0x822003803800601c

def z79 : W := mkw 0x0150010410366318 0x98010000007e631c

def z80 : W := mkw 0x47f86baeba77739a 0xfffffbefbe7f739f

def z81 : W := mkw 0x03e0092480715280 0x09f61b6d80715280

def z82 : W := mkw 0xf3fcdff492fdfeb7 0xffffffffffffffff

def z83 : W := mkw 0x1380dff0006df800 0x0005fb60007e0000

def z84 : W := mkw 0xa004000000800425 0xe7800002498003ff

def z85 : W := mkw 0x0000000000000000 0x9aaa00820800631c

def z86 : W := mkw 0x0100438000246000 0x182fe380007e6000

def z87 : W := mkw 0x0e60fe8fe85fa3c8 0x999ffc8fc87fa3ec

def z88 : W := mkw 0xa264080480db87e5 0xfffb049249ffffff

def z89 : W := mkw 0x0550638e38366318 0x8225e38c387e601c

def z90 : W := mkw 0xa554638e38b6673d 0xfeefe39e39fe7f1f

def z91 : W := mkw 0xa004000000800425 0xfffe1fffff81ffff

def z92 : W := mkw 0x1380dff0006df800 0x0877fb60007f5000

def z93 : W := mkw 0x1380dff0006df800 0x9afffff2087fff1c

def z94 : W := mkw 0x1be0ffffc07ffbc0 0x19ffffffc07fffe0

def z95 : W := mkw 0x17d0fffe387ffb18 0x9afffffe387fff1c

def z96 : W := mkw 0xbc04f6db6d800425 0x67feffffff819ce3

def z97 : W := mkw 0x1c00f6db6d0ca800 0x1009e492498eac00

def z98 : W := mkw 0xa004000000800425 0x900000000000ad6c

def z99 : W := mkw 0x0000000000000000 0x0000000000000000

def z100 : W := mkw 0x4198012012205012 0x6ff2036036015293

def z101 : W := mkw 0x52a89c7082499882 0x65501c7186019c83

def z102 : W := mkw 0x0510438038246018 0x9a2fe380387e601c

def z103 : W := mkw 0x03800920006df800 0x18010000007ffc00

def z104 : W := mkw 0x0800b40b40000000 0x019efc0fc0000000

def z105 : W := mkw 0x0a60bc0fc05b83c0 0x0005f80d807e0000

def z106 : W := mkw 0x1380dff0006df800 0x1809e490007ffc00

def z107 : W := mkw 0x0000000000000000 0x00041b6db6000000

def z108 : W := mkw 0x0100010000204000 0x0826030000704000

def z109 : W := mkw 0x0a209c01c04980c0 0x199a1c03c00183e0

def z110 : W := mkw 0x0380092000615000 0x00041b6000700000

def z111 : W := mkw 0x0000000000000000 0x6ff61b6db6015293

def z112 : W := mkw 0x43f8092492715292 0x6800000000715293

def z113 : W := mkw 0x1000d6d000000000 0x007efff000000000

def z114 : W := mkw 0x1f80fffb6d6df800 0x1ffffffffffffc00

def z115 : W := mkw 0x1800945145000000 0x05501c71c7800000

def z116 : W := mkw 0x1b80dff1456df800 0x1d7ffff1c7fffc00

def z117 : W := mkw 0xa514438038a4643d 0xe660039039807c1f

def z118 : W := mkw 0x0000000000000000 0x07fa049249800000

def z119 : W := mkw 0x0550638e38366318 0x02afe38e387e0000

def z120 : W := mkw 0x1380dff0006df800 0x7ffffff0007ffe93

def z121 : W := mkw 0x1800b45b45000000 0x05defc7fc7800000

def z122 : W := mkw 0x0000000000000000 0x0550186186000000

def z123 : W := mkw 0xa004000000800425 0xf55804924981bdef

def z124 : W := mkw 0x4078000492100292 0x6780000db6000293

def z125 : W := mkw 0x4578638eba36639a 0xffafe38fbe7e639f

def z126 : W := mkw 0x0a209c01c04980c0 0x01101c01c00180e0

def z127 : W := mkw 0x118043f000247800 0x186fe3f0007e7c00

def z128 : W := mkw 0x0260280e805b83c0 0x188fe00e007f83e0

def z129 : W := mkw 0x1100d7d0002ce800 0x182fe790007eec00

def z130 : W := mkw 0x43f80924927dfa92 0x7ff71b6db67ffe93

def z131 : W := mkw 0x0840b40f40120300 0x199ffc0fc07e0300

def z132 : W := mkw 0x0150438410366318 0x982fe380007e631c

def z133 : W := mkw 0x0550638e38366318 0x9fffe79e79fe631c

def z134 : W := mkw 0x43f8092492715292 0x6ffe1ffffff15293

def z135 : W := mkw 0x57f8fffeba7ffb9a 0xffffffffbe7fff9f

def z136 : W := mkw 0x13809d700069d800 0x08761f700071dc00

def z137 : W := mkw 0x0000000000000000 0x7ffa04900001fe93

def z138 : W := mkw 0x0a60bc0fc05b83c0 0x100dfc0fc07e8160

def z139 : W := mkw 0x4198012012205012 0x6660036036005013

def z140 : W := mkw 0xbc04f6db6d800425 0xe7feffffff807c1f

def z141 : W := mkw 0x0000000000000000 0x007a049000000000

def z142 : W := mkw 0x1380dff0006df800 0x1805fb60007ffc00

def z143 : W := mkw 0xac04200b6d800425 0xe780000fff8003ff

def z144 : W := mkw 0x1ba0dff1c06df8c0 0x197ffff1c07ffce0

def z145 : W := mkw 0xa264080480db87e5 0xf8010000007fffff

def z146 : W := mkw 0x0400628a28000000 0x02aee38e38000000

def z147 : W := mkw 0x1380dff0006df800 0x00701ff00001fc00

def z148 : W := mkw 0x42a8082082411082 0x67f61b6db6011083

def z149 : W := mkw 0x0860b40fc01a83c0 0x1189e40fc00e83e0

def z150 : W := mkw 0x53f8dff4927dfa92 0x6ff7fb6db67f5293

def z151 : W := mkw 0x0150010410304210 0x0004030c30700000

def z152 : W := mkw 0xe7fc6baebaf777bf 0xffffffffffffffff

def z153 : W := mkw 0x1c00f6db6d000000 0x0008e49249800000

def z154 : W := mkw 0x5ff8ffffff715292 0x6ffefffffff15293

def z155 : W := mkw 0x1d50f7df7d366318 0x9aaffbefbe7e631c

def z156 : W := mkw 0x0550638e38366318 0x0aa7e30c307e4210

def z157 : W := mkw 0xa514438038a4643d 0xfffa07927981ffff

def z158 : W := mkw 0x12809c7000499800 0x00501c7000019c00

def z159 : W := mkw 0x43f809249277739a 0xfff71b6db67f739f

def z160 : W := mkw 0x0510638a38266118 0x9229e382380e611c

def z161 : W := mkw 0x1380dff0006df800 0x007ffff0007e0000

def z162 : W := mkw 0x47f86baeba77739a 0x9aaffbefbe7e631c

def z163 : W := mkw 0x03804ba0006df800 0x182fe380007ffc00

def z164 : W := mkw 0x0000000000000000 0x0660009009800000

def z165 : W := mkw 0x1000d6d0000ca800 0x187be490000ffc00

def z166 : W := mkw 0x12809c7000499800 0x185ffc70007f9c00

def z167 : W := mkw 0x02600804805b83c0 0x18010000007f83e0

def z168 : W := mkw 0x0000000000000000 0x0008049249800000

def z169 : W := mkw 0x0550638e38366318 0x9805e30c307e631c

def z170 : W := mkw 0x1380dff0006df800 0x1ffffff249fffc00

def z171 : W := mkw 0x140062da2d000000 0x06eee3fe3f800000

def z172 : W := mkw 0x459843a03a24701a 0xe66003e03e00701f

def z173 : W := mkw 0x0380092000615000 0x0800000000715000

def z174 : W := mkw 0x0450200e38120318 0x8280000e3800031c

def z175 : W := mkw 0x0b70bd0fd07bc3d0 0x1bbfff0ff07fc3f0

def z176 : W := mkw 0x0400628a28000000 0x07fefbefbe000000

def z177 : W := mkw 0x0000000000000000 0xfffa00820801739f

def z178 : W := mkw 0x0260080480510280 0x0996180d80710280

def z179 : W := mkw 0x140042d02d000000 0x07fa07f27f800000

def z180 : W := mkw 0x4078000492100292 0x67f61b6db6000293

def z181 : W := mkw 0x0100438000246000 0x0020038000006000

def z182 : W := mkw 0x4bf89d25d279d2d2 0x6ff61f6df671d2f3

def z183 : W := mkw 0x1800945145000000 0x0000041041800000

def z184 : W := mkw 0x4bf8bd2fd2715292 0x6ffeff6ff6715293

def z185 : W := mkw 0x1c00f6db6d000000 0x0668e7f27f800000

def z186 : W := mkw 0x0c00200b6d000000 0x0780000fff800000

def z187 : W := mkw 0x0d50638f7d366318 0x9fafe38ffffe631c

def z188 : W := mkw 0x0550638e38366318 0x8285e30e387e031c

def z189 : W := mkw 0x0110010010204010 0x0220030030004010

def z190 : W := mkw 0xa004000000800425 0xfe7a04900981fc1f

def z191 : W := mkw 0x1000d6d000000000 0x0008e49000000000

def z192 : W := mkw 0x00000000000ca800 0x10010000000eac00

def z193 : W := mkw 0x0400428028000000 0x0220038038000000

def z194 : W := mkw 0xa264080480d106a5 0xfffe1c9fc9f1ffff

def z195 : W := mkw 0xaa249c01c0c984e5 0x65501c11c1819ce3

def z196 : W := mkw 0x0550638e38366318 0x9affe79e387fff1c

def z197 : W := mkw 0xa004000000800425 0xf78804924980afff

def z198 : W := mkw 0x02600804805b83c0 0x1997180d807f83e0

def z199 : W := mkw 0x1c50f6df7d120318 0x87feffffff80031c

def z200 : W := mkw 0xa154010410b04635 0xfffe079e79f1ffff

def z201 : W := mkw 0x0a60280fc05b83c0 0x1981000fc07f83e0

def z202 : W := mkw 0x0000000000000000 0x01100400400180e0

def z203 : W := mkw 0x03809d200069d000 0x187fff60007fd000

def z204 : W := mkw 0x1380dff0006df800 0x19fffff2407fffe0

def z205 : W := mkw 0x1aa09c71c04998c0 0x01501c71c0019ce0

def z206 : W := mkw 0x1550f7de38366318 0x9afffffe387e631c

def z207 : W := mkw 0x0800b40b40000000 0x199efc0fc00183e0

def z208 : W := mkw 0x4bf8bd2fd27bd3d2 0x199fff6ff67f83e0

def z209 : W := mkw 0x43f8092492715292 0x6aa6030c30715293

def z210 : W := mkw 0xb384dff000edfc25 0xfe7ffff009fffc1f

def z211 : W := mkw 0x4078000492100292 0x6000000000000293

def z212 : W := mkw 0x0000000000000000 0x1ffa0492498183e0

def z213 : W := mkw 0x1c00f6db6d000000 0x1ffeffffff8183e0

def z214 : W := mkw 0xa004000000800425 0x6550041041819ce3

def z215 : W := mkw 0x1c00f6db6d000000 0x0558fcf3cf800000

def z216 : W := mkw 0xa004000000800425 0x8000009009802c0c

def z217 : W := mkw 0x43f8092492715292 0x7ffe1f6ff671d3f3

def z218 : W := mkw 0x0000000000000000 0x100804900000ac00

def z219 : W := mkw 0xb384dff000edfc25 0x987ffff249fffd6c

def z220 : W := mkw 0x1080007000001800 0x0040007000001c00

def z221 : W := mkw 0x03809d20006df800 0x181ffc00007ffc00

def z222 : W := mkw 0x4198012012205012 0x6000000000005013

def z223 : W := mkw 0x4078000492100292 0x6ff2000db6015293

def z224 : W := mkw 0x1c00f6db6d000000 0x6ffeffffff815293

def z225 : W := mkw 0x1c00f6db6d000000 0x07f6fb6db6000000

def z226 : W := mkw 0x0c00b40b6d000000 0x079efc0fff800000

def z227 : W := mkw 0xa004000000800425 0xfeea009209807f1f

def z228 : W := mkw 0x0000000000000000 0x182a008000006000

def z229 : W := mkw 0x0450200e38120318 0x9a8fe00e387e031c

def z230 : W := mkw 0x1a60fedfc05b83c0 0x19ffffffc07f83e0

def z231 : W := mkw 0x1800f6db400ea940 0x1009e492400ead60

def z232 : W := mkw 0x1550f7de383eeb18 0x9aafe79e387eef1c

def z233 : W := mkw 0x08200001c00000c0 0x01000001c00000e0

def z234 : W := mkw 0x0000000000000000 0x0196180d80000000

def z235 : W := mkw 0x0400200a28000000 0x0280000e38000000

def z236 : W := mkw 0x0000000000000000 0x02aa008208000000

def z237 : W := mkw 0x0260280e80530380 0x199ff80f807f0380

def z238 : W := mkw 0x1c00f6db6d000000 0x000cffffff800000

def z239 : W := mkw 0x13c0fffe007ffb00 0x18fffffe007fff00

def z240 : W := mkw 0x02009c0000498000 0x00101c0000018000

def z241 : W := mkw 0x0040000400100200 0x0886000c00700200

def z242 : W := mkw 0x0000000000000000 0x187a04900001fc00

def z243 : W := mkw 0x4278080492510292 0x6f96180db6710293

def z244 : W := mkw 0x1000d6d000000000 0x07fefffdb6000000

def z245 : W := mkw 0x1c00f6db6d000000 0x0784fb6fff800000

def z246 : W := mkw 0x0100438000246000 0x9aafe382087e631c

def z247 : W := mkw 0x0000000000000000 0x900800820800210c

def z248 : W := mkw 0x0840b40f401a8340 0x188fe40e407e8360

def z249 : W := mkw 0xa804b40b408a8565 0xfffbe492498fffff

def z250 : W := mkw 0x0400628a28062108 0x9aabe082080e631c

def z251 : W := mkw 0x140042d02d000000 0x0000009009800000

def z252 : W := mkw 0xe07c0004929006b7 0xfffa049fff81ffff

def z253 : W := mkw 0x4088002002001002 0x6440006006001003

def z254 : W := mkw 0xa454200e3892073d 0xe780000e798003ff

def z255 : W := mkw 0x0f70ff8ff87fe3d8 0x199fff0ff07f83e0

def z256 : W := mkw 0x43f89d249279d292 0x7fffff6db67fd293

def z257 : W := mkw 0x1380dff0006df800 0x1ffffffdb67ffc00

def z258 : W := mkw 0xa004000000800425 0xe0000000000003ff

def z259 : W := mkw 0x0a00bc0b404b8140 0x181ffc02407f8160

def z260 : W := mkw 0xe3fc092492f156b7 0xfffa049249f1ffff

def z261 : W := mkw 0x43f8092492715292 0x07f61b6db6700000

def z262 : W := mkw 0xe2ac082082c114a7 0x65501c71c7819ce3

def z263 : W := mkw 0x1c00f6db6d000000 0x0664fbfdbf800000

def z264 : W := mkw 0x0a00bc0b40498000 0x199ffc0fc07f8000

def z265 : W := mkw 0x1c00f6db6d000000 0x0788e49fff800000

def z266 : W := mkw 0x1800945145000000 0x07fa1cf3cf800000

def z267 : W := mkw 0x1a60fedfc05fabc0 0x199ffc9fc07fafe0

def z268 : W := mkw 0xbc04f6db6d800425 0x9008e4924980ad6c

def z269 : W := mkw 0x0860200fc01203c0 0x198fe00fc07e03e0

def z270 : W := mkw 0x0c50200f7d120318 0x8780000fff80031c

def z271 : W := mkw 0x53a8dff0826df882 0x7d7ffff1867ffc83

def z272 : W := mkw 0x07706b8eb87fe3d8 0x9aafe38e387fe3fc

def z273 : W := mkw 0xb004d6d000800425 0xfffefff24981ffff

def z274 : W := mkw 0x43f80924927bd3d2 0x7ff71b6db67fd3f3

def z275 : W := mkw 0x159043f038247818 0x826003f038007c1c

def z276 : W := mkw 0x02009c0000498000 0x187ffc90007ffc00

def z277 : W := mkw 0x0450628e38162318 0x9289e08e380e231c

def z278 : W := mkw 0x0040200e00120300 0x0080000e00000300

def z279 : W := mkw 0x13809d70006df800 0x18511c70007ffc00

def z280 : W := mkw 0xfffcfffffff156b7 0xfffefffffff1ffff

def z281 : W := mkw 0xa004000000800425 0xfff200000001ffff

def z282 : W := mkw 0x1780dff02d6df800 0x1e7ffff03ffffc00

def z283 : W := mkw 0xa004000000800425 0x987a04924981fd6c

def z284 : W := mkw 0x53f8dff4927dfa92 0x787ffff0007ffe93

def z285 : W := mkw 0x03d0092410715210 0x0af61b6c30715210

def z286 : W := mkw 0x0a60bc0fc05b83c0 0x181ffc0d807f8000

def z287 : W := mkw 0x0550638e38366318 0x9ffffbefbe7e631c

def z288 : W := mkw 0xa404628a28800425 0xfffee79e7981ffff

def z289 : W := mkw 0x0a60bc0fc05b83c0 0x1ffffc9fc9ff83e0

def z290 : W := mkw 0x0000000000000000 0x188a000200000300

def z291 : W := mkw 0x0800940140000000 0x01101c01c0000000

def z292 : W := mkw 0x43f8092492715292 0x09961b6db6710280

def z293 : W := mkw 0x43f8092492715292 0x66641b6db6705013

def z294 : W := mkw 0x0000000000000000 0x0780000db6000000

def z295 : W := mkw 0x0a60bc0fc05b83c0 0x0185f80fc07e03e0

def z296 : W := mkw 0x4aa89c21c24990c2 0x65501c61c60190e3

def z297 : W := mkw 0x0550438438346218 0x8aa6038c3870621c

def z298 : W := mkw 0x1c00f6db6d062108 0x97ffffffff8e210c

def z299 : W := mkw 0x1000d6d000000000 0x0004fb6000000000

def z300 : W := mkw 0x0400628a28000000 0x9aaee38e3800631c

def z301 : W := mkw 0xb2849c7000c99c25 0xfffa1cf24981ffff

def z302 : W := mkw 0x43f8092492715292 0xfffe1befbe71739f

def z303 : W := mkw 0x0a60bc0fc05b83c0 0x1809e402407f83e0

def z304 : W := mkw 0x0370090490714290 0x0bb61b0db0714290

def z305 : W := mkw 0x0a60bc0fc05b83c0 0x01901c0fc00183e0

def z306 : W := mkw 0xa004000000800425 0x7d7a04904181fce3

def z307 : W := mkw 0x5ff8ffffff77739a 0xffffffffffff739f

def z308 : W := mkw 0x1d50f7df7d366318 0x0005fb6db67e0000

def z309 : W := mkw 0x0500638a28266108 0x982fe382087e610c

def z310 : W := mkw 0x0e70bc0ff85b83d8 0x9b9ffc0ff87f83fc

def z311 : W := mkw 0x0a20bc0bc04980c0 0x019efc0fc00180e0

def z312 : W := mkw 0xa804b40b40800425 0xfffefc9fc981ffff

def z313 : W := mkw 0x040000002d000000 0x060000003f800000

def z314 : W := mkw 0xa004000000800425 0xf80804924981ffff

def z315 : W := mkw 0x0000000000000000 0x6800000000015293

def z316 : W := mkw 0x43f8092492715292 0x68761b6000715293

def z317 : W := mkw 0x1c00f6db6d0a8140 0x17ffffffff8e8160

def z318 : W := mkw 0x0000000000000000 0x6550000000011083

def z319 : W := mkw 0x0040200e00120300 0x9aafe08e087e631c

def z320 : W := mkw 0x0550638e38366318 0x182fe38c307e6000

def z321 : W := mkw 0x1180d7f000247800 0x007efff000007c00

def z322 : W := mkw 0x0860200fc01203c0 0x199a040fc00183e0

def z323 : W := mkw 0x0000000000000000 0x07fe1fffff800000

def z324 : W := mkw 0xa004000000800425 0x9aaa04924980ef7c

def z325 : W := mkw 0xb40442d02d800425 0xfffa07f27f81ffff

def z326 : W := mkw 0x4078000492100292 0x0000000db6000000

def z327 : W := mkw 0x559843f03f205012 0x666003f03f805013

def z328 : W := mkw 0xbe64fedfeddb87e5 0xffffffffffffffff

def z329 : W := mkw 0x0be0bd2fc07ffbc0 0x199ffc0fc07fffe0

def z330 : W := mkw 0x02609c0480598280 0x199ffc0d807f8280

def z331 : W := mkw 0xa004000000800425 0x7dda041241819fe3

def z332 : W := mkw 0x0f70ff8ff87fe3d8 0x0005fb0db07e0000

def z333 : W := mkw 0x1800945145000000 0x0000186186000000

def z334 : W := mkw 0x5bf8ffffd27ffbd2 0x7ffffffff67ffff3

def z335 : W := mkw 0x0550638e38366318 0x900de38e387e210c

def z336 : W := mkw 0x0000000000000000 0x9afa04920801ff1c

def z337 : W := mkw 0xe3fc092492f156b7 0x6ff61f7df7f1def3

def z338 : W := mkw 0x43f80924927dfa92 0x78010000007ffe93

def z339 : W := mkw 0x0a209c01c04980c0 0x191ffc01c07f80e0

def z340 : W := mkw 0x47f86baeba715292 0x6ffefbefbe715293

def z341 : W := mkw 0x5ff8ffffff7dfa92 0x7ffffffffffffe93

def z342 : W := mkw 0x0100010000246000 0x18010000007e6000

def z343 : W := mkw 0x0a60bc0fc05b83c0 0x0115fc0dc07f80e0

def z344 : W := mkw 0x1380dff0006df800 0x100dfff0007eac00

def z345 : W := mkw 0x0c70200ff81203d8 0x8380000ff80003fc

def z346 : W := mkw 0x1c0062db6d000000 0x07e003ffff800000

def z347 : W := mkw 0x0a60bc0fc05b83c0 0x19fffc9fc07fffe0

def z348 : W := mkw 0x0000000000000000 0x6660000000005013

def z349 : W := mkw 0x0000000000000000 0x1ffa04924981fc00

def z350 : W := mkw 0xa004000000800425 0xe7fa0492498003ff

def z351 : W := mkw 0x0a60bc0fc05b83c0 0x1fffff6ff67f83e0

def z352 : W := mkw 0xb804945145800425 0xfffa1cf3cf81ffff

def z353 : W := mkw 0x5d98f7fb7f205012 0x67feffffff805013

def z354 : W := mkw 0xb004d6d0008cac25 0x9009e492498ead6c

def z355 : W := mkw 0x0150010410304210 0x0800000000704210

def z356 : W := mkw 0xa004000000800425 0xeff2009009817e9f

def z357 : W := mkw 0x07d06bae387ffb18 0x9aafe38e387fff1c

def z358 : W := mkw 0x4028000082000082 0x6500000186000083

def z359 : W := mkw 0x0b70bd0fd07fe3d8 0x999ffc0fc07fe3fc

def z360 : W := mkw 0x43f8092492715292 0x67841b6db6700293

def z361 : W := mkw 0xb40442d02d800425 0xe66003f03f807c1f

def z362 : W := mkw 0x17d0fffe387ffb18 0x187ffffc307ffc00

def z363 : W := mkw 0x03800920006df800 0x18771b60007ffc00

def z364 : W := mkw 0x0040200e00120300 0x199fe40e407f83e0

def z365 : W := mkw 0x1200ded0004da800 0x181ffc90007fac00

def z366 : W := mkw 0xac04200b6d800425 0xfffa049fff81ffff

def z367 : W := mkw 0x1c00f6db6d0ca800 0x17ffffffff8eac00

def z368 : W := mkw 0x1280def0004db800 0x1059fcf0000fbc00

def z369 : W := mkw 0x43f8092492715292 0x0aa61b6db6704210

def z370 : W := mkw 0x1d80f7fb6d247800 0x07feffffff807c00

def z371 : W := mkw 0x13d0dff4107ffb18 0x987ffff0007fff1c

def z372 : W := mkw 0x0400628a28062108 0x0001e000000e0000

def z373 : W := mkw 0xa154010410b6673d 0xf8010000007fffff

def z374 : W := mkw 0x0000000000000000 0x01800002400003e0

def z375 : W := mkw 0x1e60fedfed510280 0x0ffefffffff10280

def z376 : W := mkw 0xb18443f000a47c25 0xe66003f009807c1f

def z377 : W := mkw 0x43f8092492715292 0x0000000000700000

def z378 : W := mkw 0x0550638e38366318 0x188fe30e307e0300

def z379 : W := mkw 0x140042d02d000000 0x07f61bfdbf800000

def z380 : W := mkw 0x4bf8bd2fd27bd3d2 0x6ff7fb6db67f5293

def z381 : W := mkw 0x0000000000000000 0x7ffa04024001d3f3

def z382 : W := mkw 0x43f8092492715292 0x7ffe1ffdb671fe93

def z383 : W := mkw 0x1d50f7df7d366318 0x07fffffffffe0000

def z384 : W := mkw 0x1f80fffb6d615000 0x0ffefffffff15000

def z385 : W := mkw 0x0380092000615000 0x187e1ff00071fc00

def z386 : W := mkw 0xb18443f000a47c25 0xfffa07f24981ffff

def z387 : W := mkw 0x1000d6d000000000 0x07fefff249800000

def z388 : W := mkw 0x0040000400120300 0x18010000007e0300

def z389 : W := mkw 0xbbe4ffffc0ffffe5 0xffffffffc9ffffff

def z390 : W := mkw 0x12809c7000499800 0x0000186000000000

def z391 : W := mkw 0x1c00f6db6d000000 0x9ffeffffff80631c

def z392 : W := mkw 0x0200080000498000 0x18010000007f8000

def z393 : W := mkw 0x1c00f6db6d000000 0x007efffdb6000000

def z394 : W := mkw 0xa554638e38b6673d 0xfaafe38e387fffff

def z395 : W := mkw 0xa404628a2886252d 0x9009e492498ead6c

def z396 : W := mkw 0x1c00f6db6d000000 0x019eff6ff6000000

def z397 : W := mkw 0x1e60fedfed5b83c0 0x0005fb6db67e0000

def z398 : W := mkw 0x53f8dff492715292 0x6ffefffdb6715293

def z399 : W := mkw 0x02609c04805b83c0 0x181ffc00007f83e0

def z400 : W := mkw 0x02009c0000498000 0x199ffc02407f83e0

def z401 : W := mkw 0x53f8dff4927dfa92 0x187ffffdb67ffc00

def z402 : W := mkw 0x0800b40b40000000 0x07feff6ff6000000

def z403 : W := mkw 0xa004000000800425 0xfd5004104181ffff

def z404 : W := mkw 0x0d70638ff83663d8 0x9bafe38ff87e63fc

def z405 : W := mkw 0x100042d000042800 0x0000009000002c00

def z406 : W := mkw 0xa004000000800425 0x97fa04924980ad6c

def z407 : W := mkw 0x0e60bc0fed5b83c0 0x1f9ffc0fffff83e0

def z408 : W := mkw 0x1a60bc5fc55b83c0 0x1ddffc7fc7ff83e0

def z409 : W := mkw 0x1c00f6db6d000000 0x0000e00000000000

def z410 : W := mkw 0x0a60bc0fc05b83c0 0x188ff80f807e0300

def z411 : W := mkw 0x0c00200b6d000000 0x0000000db6000000

def z412 : W := mkw 0x1f80fffb6d6df800 0x187ffff249fffc00

def z413 : W := mkw 0x4bf8bd2fd27bd3d2 0x0005fb6db67e0000

def z414 : W := mkw 0x1d00f7db6d246000 0x1ffffffffffe6000

def z415 : W := mkw 0xb384dff000edfc25 0x7d7ffff041fffce3

def z416 : W := mkw 0x1380dff0006df800 0x0055ff70007f9c00

def z417 : W := mkw 0x0800b40b40000000 0x0008e40240000000

def z418 : W := mkw 0x1f80fffb6d6df800 0x0005fb6db67e0000

def z419 : W := mkw 0x1c00f6db6d000000 0x1ffeffffff81fc00

def z420 : W := mkw 0x43f8092492715292 0x08761b6db6715000

def z421 : W := mkw 0x1790dff0386df818 0x9a7ffff0387ffc1c

def z422 : W := mkw 0x0000940000000000 0x001efc0000000000

def z423 : W := mkw 0x1a809c7145499800 0x05501c71c7819c00

def z424 : W := mkw 0x0150438410346210 0x1aafe38c307e6210

def z425 : W := mkw 0x0000428000000000 0x002ee38000000000

def z426 : W := mkw 0x0400628a28000000 0x0004e30c30000000

def z427 : W := mkw 0xa004000000800425 0x6000000000019ce3

def z428 : W := mkw 0xa554638e38b6673d 0xffafe38e79fe63ff

def z429 : W := mkw 0x1c00f6db6d0a8140 0x1009e492498e8160

def z430 : W := mkw 0x0000000000000000 0x1008040240008160

def z431 : W := mkw 0x1c00b45b6d000000 0x07d01c7fff800000

def z432 : W := mkw 0x0d50f78f78366318 0x9bbfff8ff87e631c

def z433 : W := mkw 0x43f8092492715292 0x6996180d80715293

def z434 : W := mkw 0x0000000000000000 0x00761b6000000000

def z435 : W := mkw 0x47f8292eba73539a 0xeff61b6fbe71539f

def z436 : W := mkw 0xa004000000800425 0xf87a04900001ffff

def z437 : W := mkw 0xa384092000e15425 0xfffe1ff249f1ffff

def z438 : W := mkw 0xa004000000800425 0xe7d0041249819fff

def z439 : W := mkw 0x43f8092492715292 0x6ff2000000715293

def z440 : W := mkw 0x1800d6d145000000 0x057efff1c7800000

def z441 : W := mkw 0x1380dff0006df800 0x182ffbe0007e6000

def z442 : W := mkw 0x43f80924927bd3d2 0x78010000007fd3f3

def z443 : W := mkw 0xa004000000800425 0xe7e0009249807fff

def z444 : W := mkw 0x5ff8ffffff715292 0x6ff6fb6db6715293

def z445 : W := mkw 0x0e60fe8fe85b83c0 0x1bbfff8ff87f83e0

def z446 : W := mkw 0x03700904907fe3d8 0x98010000007fe3fc

def z447 : W := mkw 0xa004000000800425 0xf99a04024001ffff

def z448 : W := mkw 0x1be0ffffc07ffbc0 0x187ffffd807ffc00

def z449 : W := mkw 0x0380092000615000 0x0ff61b6db6715000

def z450 : W := mkw 0x03d00924107ffb18 0x98010000007fff1c

def z451 : W := mkw 0x1800945145000000 0x07f61f7df7800000

def z452 : W := mkw 0x0260080480510280 0x6ff6180d80715293

def z453 : W := mkw 0x0550210e38324318 0x8aa6030e3870431c

def z454 : W := mkw 0x0a60bc0fc05b83c0 0x7ffffc0fc07fd3f3

def z455 : W := mkw 0x43a8092082615082 0x6d761b6186715083

def z456 : W := mkw 0x0a609c05c05b83c0 0x19111c01c07f83e0

def z457 : W := mkw 0x0800b40b400a8140 0x0001e000000e0000

def z458 : W := mkw 0x1000d6d0000ca800 0x0001e000000e0000

def z459 : W := mkw 0xaa64bc0fc0db87e5 0xf99ffc0fc07fffff

def z460 : W := mkw 0x0000200a00000000 0x008ee00e00000000

def z461 : W := mkw 0x42e8082482511282 0x6dd6186d86711283

def z462 : W := mkw 0x0000000000000000 0x0050041000019c00

def z463 : W := mkw 0xa004000000800425 0xff9a0402498183ff

def z464 : W := mkw 0xa004000000800425 0xf66804924980fd7f

def z465 : W := mkw 0x155063de3d366318 0x9eefe3fe3ffe631c

def z466 : W := mkw 0x1e60fedfed5b83c0 0x07fffffffffe0000

def z467 : W := mkw 0x4bf8bd2fd27bd3d2 0x799ffc0fc07fd3f3

def z468 : W := mkw 0xa554638e38b6673d 0x9aafe79e79feef7c

def z469 : W := mkw 0x0280082000411000 0x0050186000011000

def z470 : W := mkw 0xa004000000800425 0xffaa0082498063ff

def z471 : W := mkw 0x0000000000000000 0x0872000000015000

def z472 : W := mkw 0x43f8092492715292 0x68041b6db6715293

def z473 : W := mkw 0xe2ac082082c114a7 0xfffa1cf3cf81ffff

def z474 : W := mkw 0x0a60bc0fc0510280 0x099efc0fc0710280

def z475 : W := mkw 0x4ff8ffaffa7ff3da 0xffffffeffe7ff3ff

def z476 : W := mkw 0x0110010010246018 0x800000000000601c

def z477 : W := mkw 0x47f86baeba77739a 0x0005fb6db67e0000

def z478 : W := mkw 0x4a78bc0fd25b83d2 0x7f9ffc0ff67f83f3

def z479 : W := mkw 0xaa249c01c0c984e5 0xfffa1c93c981ffff

def z480 : W := mkw 0xe19c012012a05437 0xfffa07f27f81ffff

def z481 : W := mkw 0x1c00f6db6d000000 0x007efff249800000

def z482 : W := mkw 0x5ff8ffffff715292 0x0004fb6db6700000

def z483 : W := mkw 0xbc04f6db6d800425 0x97feffffff80ad6c

def z484 : W := mkw 0x0400428028042008 0x800000800800200c

def z485 : W := mkw 0x1000945000088800 0x0000041000008c00

def z486 : W := mkw 0x1780fffa286ff908 0x987ffff2087ffd0c

def z487 : W := mkw 0x0750ff8e387fe318 0x9abfff8e387fe31c

def z488 : W := mkw 0xebfcbd2fd2fbd7f7 0xffffffffffffffff

def z489 : W := mkw 0x0410000038000018 0x820000003800001c

def z490 : W := mkw 0x13e0dff4807ffbc0 0x187ffff0007fffe0

def z491 : W := mkw 0x0550638e38366318 0xffffe38e387f739f

def z492 : W := mkw 0x0be0bd2fc07bd3c0 0x19ffff6fc07fd3e0

def z493 : W := mkw 0xb384dff000edfc25 0xf87ffff0007fffff

def z494 : W := mkw 0x118043f000247800 0x187a07f00001fc00

def z495 : W := mkw 0x1f80fffb6d6df800 0x07fffffffffe0000

def z496 : W := mkw 0x0c00200b6d000000 0x07fa049fff800000

def z497 : W := mkw 0x0150010410366318 0x9aa7030c307e631c

def z498 : W := mkw 0x1000d6d0000ca800 0x107ffff0000eac00

def z499 : W := mkw 0x0220080080410080 0x0110180180010080

def z500 : W := mkw 0x0550638e38366318 0x82a0038e3800631c

def z501 : W := mkw 0xa004000000800425 0xe60000000980001f

def z502 : W := mkw 0xa864200fc09207e5 0xfffa049fc981ffff

def z503 : W := mkw 0x47f84ba4ba75729a 0xeff61bedbe71729f

def z504 : W := mkw 0x17d0fffe387ffb18 0x0005fb6c307e0000

def z505 : W := mkw 0x0180012000205000 0x0060036000005000

def z506 : W := mkw 0x0260080480510280 0x0800000000710280

def z507 : W := mkw 0x45d863ae3a36731a 0xfeefe3ee3e7e731f

def z508 : W := mkw 0xe3fc092492f156b7 0xeff61bfdbff17e9f

def z509 : W := mkw 0xa154010410b6673d 0xfffb049249ffffff

def z510 : W := mkw 0x0510438038246018 0x9aaa03823800631c

def z511 : W := mkw 0x1c00f6db6d000000 0x07fae49249800000

def z512 : W := mkw 0x03800920006df800 0x00010000007e0000

def z513 : W := mkw 0xa004000000800425 0x67fa049249819ce3

def z514 : W := mkw 0x1c00f6db6d000000 0x0554ff7df7800000

def z515 : W := mkw 0x1a209c51c54980c0 0x05501c71c78180e0

def z516 : W := mkw 0x0000000000062108 0x90010000000e210c

def z517 : W := mkw 0xe19c012012a05437 0xe66003f03f807c1f

def z518 : W := mkw 0x0a60bc0fc05b83c0 0x0997f80d807f0280

def z519 : W := mkw 0x0000000000000000 0x180000000001fc00

def z520 : W := mkw 0x1c00f6db6d000000 0x02aee79e79800000

def z521 : W := mkw 0x53f84bf492757a92 0x6ff61bfdb6717e93

def z522 : W := mkw 0x1380dff000615000 0x087efff000715000

def z523 : W := mkw 0x1d50f7df7d366318 0x9aafe79e79fe631c

def z524 : W := mkw 0x0050000410120318 0x800000000000031c

def z525 : W := mkw 0xa004000000800425 0x6440001001801c03

def z526 : W := mkw 0x0a209c01c04980c0 0x0000180180000000

def z527 : W := mkw 0x1200ded000498000 0x187ffff0007f8000

def z528 : W := mkw 0x0450200e38120318 0x9aaa008e3800631c

def z529 : W := mkw 0x1be0ffffc07ffbc0 0x199fff6fc07f83e0

def z530 : W := mkw 0x0100438000246000 0x0005e300007e0000

def z531 : W := mkw 0x41f8012492305292 0x67e0036db6005293

def z532 : W := mkw 0x41d8012412305212 0x6ee6036c36705213

def z533 : W := mkw 0xb004d6d0008cac25 0xfffbe492498fffff

def z534 : W := mkw 0x0500638a28246000 0x1aafe38e387e6000

def z535 : W := mkw 0x0300df80006de000 0x183fff80007fe000

def z536 : W := mkw 0x1180d7f0002cf800 0x1069e7f0000efc00

def z537 : W := mkw 0xa004000000800425 0xfe6000900981ffff

def z538 : W := mkw 0x1c00f6db6d000000 0x019efc9fc9800000

def z539 : W := mkw 0x0c00200b6d000000 0x0000000249800000

def z540 : W := mkw 0x0c00f68b680ea148 0x9009e482480ea16c

def z541 : W := mkw 0x0550638e38304210 0x0aaee38e38704210

def z542 : W := mkw 0x13e0dff4807dfa80 0x19fffffd807ffe80

def z543 : W := mkw 0x13804bf000657800 0x08761bf000717c00

def z544 : W := mkw 0x0040200e00120300 0x0005e00c007e0000

def z545 : W := mkw 0x0000000000000000 0x18000000000183e0

def z546 : W := mkw 0x0000000000000000 0x02a6030c30000000

def z547 : W := mkw 0x1400d6d02d000000 0x067efff03f800000

def z548 : W := mkw 0x100042d000000000 0x006003f000000000

def z549 : W := mkw 0x4878200fd21203d2 0x6780000ff60003f3

def z550 : W := mkw 0xa004000000800425 0xff8000024981ffff

def z551 : W := mkw 0x0800940140088040 0x0000040040008060

def z552 : W := mkw 0x0000000000000000 0x9ffa04924980631c

def z553 : W := mkw 0x4478200eba12039a 0xe780000fbe00039f

def z554 : W := mkw 0x0000000000000000 0x180fe000007e0000

def z555 : W := mkw 0x42a8082082411082 0x6000000000011083

def z556 : W := mkw 0x00000000000a8140 0x10010000000e8160

def z557 : W := mkw 0xa384092000edfc25 0xf8010000007fffff

def z558 : W := mkw 0x5ff8ffffff715292 0x07fefffffff00000

def z559 : W := mkw 0x0400628a28000000 0x0008e08208000000

def z560 : W := mkw 0x151043d03d246018 0x866003f03f80601c

def z561 : W := mkw 0x0000000000000000 0x07f2000000000000

def z562 : W := mkw 0x1400f6da28000000 0x02fefffe38000000

def z563 : W := mkw 0x0140638e00366300 0x18afe38e007e6300

def z564 : W := mkw 0x0f70ff8ff87fe3d8 0x9aaffb8fb87e631c

def z565 : W := mkw 0xa404628a2886252d 0xfffbe492498fffff

def z566 : W := mkw 0x0150210e10324310 0x1aafe30e307e4310

def z567 : W := mkw 0x0000000000000000 0x6780000000000293

def z568 : W := mkw 0xa004000000800425 0xe77004904981fcff

def z569 : W := mkw 0x0440628e28120300 0x1aafe38e387e0300

def z570 : W := mkw 0x4198012012205012 0x67f61b6db6005013

def z571 : W := mkw 0x1ff0fffff87ffbd8 0x9bfffffff87ffffc

def z572 : W := mkw 0x0a60bc0fc05b83c0 0x9bbffc8fc87fe3fc

def z573 : W := mkw 0x0800b40b40000000 0x0004f80d80000000

def z574 : W := mkw 0x1b80fffb406ff940 0x187ffff2407ffd60

def z575 : W := mkw 0xa2049c0000c98425 0xfffffc9249ffffff

def z576 : W := mkw 0x0000000000000000 0x0780000249800000

def z577 : W := mkw 0x0c00200b6d000000 0x07f61b6fff800000

def z578 : W := mkw 0x1000005005000000 0x0440007007800000

def z579 : W := mkw 0x1be0ffffc07ffbc0 0x0005fb6d807e0000

def z580 : W := mkw 0xe3fc092492f156b7 0xfff61b6db671ffff

def z581 : W := mkw 0xa004000000800425 0xfaaa00820801ffff

def z582 : W := mkw 0x43f8092492715292 0x65541b6db6711083

def z583 : W := mkw 0x4bf8292fd27353d2 0x6ff61b6ff67153f3

def z584 : W := mkw 0x158043f02d247800 0x066003f03f807c00

def z585 : W := mkw 0xa044200e00920725 0xffffe49e49ffffff

def z586 : W := mkw 0x1780fffa286df800 0x1afffffe387ffc00

def z587 : W := mkw 0x0550438438366318 0x9a210380387e631c

def z588 : W := mkw 0x4ff8292fff715292 0x6ff61b6ffff15293

def z589 : W := mkw 0x0150010410304210 0x0ff61b6db6704210

def z590 : W := mkw 0x47f86baeba77739a 0x6ff7fb6db67f5293

def z591 : W := mkw 0x0000428000042000 0x1009e080000e2000

def z592 : W := mkw 0x0a20bc0bc04b81c0 0x1119fc03c00f81e0

def z593 : W := mkw 0x03e00924807ffbc0 0x18010000007fffe0

def z594 : W := mkw 0x5ff8ffffff7bd3d2 0x7fffffffffffd3f3

def z595 : W := mkw 0x0060000480100280 0x0180000d80000280

def z596 : W := mkw 0xa004000000800425 0x0000041041808c60

def z597 : W := mkw 0x0240bc0e005b8300 0x189ffc0e007f8300

def z598 : W := mkw 0x0a609c05c05982c0 0x09961c0dc07182e0

def z599 : W := mkw 0x42a8082082411082 0x6ff2186186015293

def z600 : W := mkw 0x1800f6db40000000 0x01feffffc0000000

def z601 : W := mkw 0x07706b8eb8776398 0x9bbffb8fb87f639c

def z602 : W := mkw 0x1c40f6df6d120300 0x1ffffffffffe0300

def z603 : W := mkw 0x0510438038246018 0x0000030030000000

def z604 : W := mkw 0x1d10f7db7d246018 0x87feffffff80601c

def z605 : W := mkw 0x57f84bf4bf715292 0x6ff61bfdbff15293

def z606 : W := mkw 0x1e60fedfed5b83c0 0x199ffc9fc9ff83e0

def z607 : W := mkw 0x0800b40b400a8140 0x119ffc0fc00e8160

def z608 : W := mkw 0x1e80fefb6d499800 0x07feffffff819c00

def z609 : W := mkw 0x07d06bae38777318 0x9afffbee387f731c

def z610 : W := mkw 0x1c60f6dfed1203c0 0x07feffffff8003e0

def z611 : W := mkw 0x0550210e38366318 0x9a81000e387e631c

def z612 : W := mkw 0x0150010410366318 0x9aab0082087e631c

def z613 : W := mkw 0x0400200a28020108 0x800000020800010c

def z614 : W := mkw 0x4178010492304292 0x6fa6030db6704293

def z615 : W := mkw 0x0180012000247800 0x0000000000007c00

def z616 : W := mkw 0xb7d4fffe38ffff3d 0xfffffffe79ffffff

def z617 : W := mkw 0xa004000000800425 0xe000000000007c1f

def z618 : W := mkw 0x1b80fffb406df800 0x19ffffffc07ffc00

def z619 : W := mkw 0x1e60fedfed5b83c0 0x199fff6ff67f83e0

def z620 : W := mkw 0x0450200e38120318 0x0000000c30000000

def z621 : W := mkw 0x0800200b40020140 0x0000000240000160

def z622 : W := mkw 0x0000000000000000 0x0660036036000000

def z623 : W := mkw 0x43f8292e92735392 0x7ffffb6fb67f5393

def z624 : W := mkw 0xaf74ff8ff8ffe7fd 0xffffff9ff9ffffff

def z625 : W := mkw 0x13d0dff4107dfa10 0x1afffffc307ffe10

def z626 : W := mkw 0xaa64bc0fc0db87e5 0x7ddffc1fc1ff9fe3

def z627 : W := mkw 0x1fe0ffffed7ffbc0 0x1fffffffffffffe0

def z628 : W := mkw 0x5bf89d75d7715292 0x6ff61f7df7f15293

def z629 : W := mkw 0x5ea8fefbef411082 0x67feffffff811083

def z630 : W := mkw 0x1c00f6db6d000000 0x02aefbefbe000000

def z631 : W := mkw 0xa004000000800425 0x999a04924981afec

def z632 : W := mkw 0x0800b40b40000000 0x07fefc9fc9800000

def z633 : W := mkw 0xb2849c7000c99c25 0x65501c7041819ce3

def z634 : W := mkw 0x0b60ff8fc07fe3c0 0x19bfff8fc07fe3e0

def z635 : W := mkw 0x1d50f7df7d304210 0x0ffefffffff04210

def z636 : W := mkw 0x1000d6d000000000 0x187efff00001fc00

def z637 : W := mkw 0x0800000145000000 0x05000001c7800000

def z638 : W := mkw 0x0c00f68b68000000 0x03beff8ff8000000

def z639 : W := mkw 0xa104438000a46425 0xffffe79249ffffff

def z640 : W := mkw 0x0260080480510280 0x0004180d80700000

def z641 : W := mkw 0x4018000012000012 0x6600000036000013

def z642 : W := mkw 0x0800200b40000000 0x0180000fc0000000

def z643 : W := mkw 0x43f8092492715292 0x6f80000db6715293

def z644 : W := mkw 0xbc04f6db6d800425 0xfffae4924981ffff

def z645 : W := mkw 0x0d50f78f783ee358 0x9aafe78e787ee37c

def z646 : W := mkw 0x5c78f6dfff100292 0x67feffffff800293

def z647 : W := mkw 0x47f86baeba77739a 0xfaafe38e387f739f

def z648 : W := mkw 0x0c60200fed1203c0 0x0780000fff8003e0

def z649 : W := mkw 0x0510638a38246018 0x82aee38e3800601c

def z650 : W := mkw 0x02600804805b83c0 0x00010000007e0000

def z651 : W := mkw 0xaa64bc0fc0db87e5 0x999ffc9fc9ffafec

def z652 : W := mkw 0x519843f012247812 0x666003f036007c13

def z653 : W := mkw 0x1e00fedb6d498000 0x1fffffffffff8000

def z654 : W := mkw 0x02009c0000498000 0x0005f800007e0000

def z655 : W := mkw 0x00600004801203c0 0x00000000000003e0

def z656 : W := mkw 0x0860b40fc01203c0 0x019efc0fc00003e0

def z657 : W := mkw 0x02200800804980c0 0x00000000000180e0

def z658 : W := mkw 0x53f8dff4927dfa92 0x0005fb6db67e0000

def z659 : W := mkw 0x0280082000499800 0x0000000000019c00

def z660 : W := mkw 0x53f89d749279da92 0x6ff61f7db671de93

def z661 : W := mkw 0xbd54f7df7db6673d 0xffffffffffffffff

def z662 : W := mkw 0x0000000000000000 0x0550041041800000

def z663 : W := mkw 0x0000940000088000 0x1009e400000e8000

def z664 : W := mkw 0x0000000000000000 0x822000800800601c

def z665 : W := mkw 0x1e20fedbed4980c0 0x07feffffff8180e0

def z666 : W := mkw 0x0860200fc01203c0 0x0000000d80000000

def z667 : W := mkw 0xa804b40b408a8565 0x9009e492498ead6c

def z668 : W := mkw 0x0150010410304210 0x9aae038e3870631c

def z669 : W := mkw 0x1fd0ffff7d7ffb18 0x9fffffffffffff1c

def z670 : W := mkw 0xe07c0004929006b7 0xe780000fff8003ff

def z671 : W := mkw 0x1000945000000000 0x00501c7000000000

def z672 : W := mkw 0xa004000000800425 0xeff20002498153ff

def z673 : W := mkw 0x0000000000000000 0x0992000000010280

def z674 : W := mkw 0xa384092000edfc25 0xfffb049249ffffff

def z675 : W := mkw 0x0260080480510280 0x199e1c0fc07183e0

def z676 : W := mkw 0x1c00f6db6d062108 0x9009e492498e210c

def z677 : W := mkw 0x02600804805b83c0 0x199b0402407f83e0

def z678 : W := mkw 0x1c00d6d16d000000 0x07701ff1ff800000

def z679 : W := mkw 0x0a60280fc05303c0 0x0996180fc07103e0

def z680 : W := mkw 0x0400628a28062108 0x92afe38e380e210c

def z681 : W := mkw 0x4198012012205012 0x0000036036000000

def z682 : W := mkw 0x42a8082082411082 0x0000186186000000

def z683 : W := mkw 0x0400628a28000000 0x07fee79e79800000

def z684 : W := mkw 0x43f8092492715292 0x6e60036036715293

def z685 : W := mkw 0xbf84fffb6dedfc25 0xffffffffffffffff

def z686 : W := mkw 0x0800b40b400a8140 0x199be402400f83e0

def z687 : W := mkw 0x0000000000000000 0x9bba04824801e3fc

def z688 : W := mkw 0x43f84ba492757292 0x7ffffbedb67f7293

def z689 : W := mkw 0x0450628e38120318 0x82aee38e3800031c

def z690 : W := mkw 0x0c00628b6d000000 0x07aee38fff800000

def z691 : W := mkw 0x1280def000499800 0x007efff000019c00

def z692 : W := mkw 0x1380dff0006df800 0x181fff60007f8000

def z693 : W := mkw 0xbc04f6db6d800425 0xe7feffffff8003ff

def z694 : W := mkw 0x0000000000000000 0x0aa2000000004210

def z695 : W := mkw 0x0000000000000000 0x0060009000007c00

def z696 : W := mkw 0x140042d02d000000 0x0000036036000000

def z697 : W := mkw 0x0a60bc0fc05b83c0 0x019ffc0fc07e0000

def z698 : W := mkw 0x4c78200fff100292 0x6780000fff800293

def z699 : W := mkw 0xa004000000800425 0xe7fa049249807c1f

def z700 : W := mkw 0xe3fc092492f156b7 0xeff61b6ffff153ff

def z701 : W := mkw 0x03800920006df800 0x187b0490007ffc00

def z702 : W := mkw 0x0000000000000000 0x980000000000631c

def z703 : W := mkw 0xa004000000800425 0x800000024980016c

def z704 : W := mkw 0x0380092000615000 0x6ff61b6000715293

def z705 : W := mkw 0x0000000000000000 0x019a040240000000

def z706 : W := mkw 0xaa64bc0fc0db87e5 0xff9ffc0fc9ff83ff

def z707 : W := mkw 0x43f8092492715292 0x7ff61b6db671d3f3

def z708 : W := mkw 0x1b80dff1456df800 0x187ffff1867ffc00

def z709 : W := mkw 0x0440628e28162308 0x9809e082087e230c

def z710 : W := mkw 0x43f8092492715292 0x6ffa049249f15293

def z711 : W := mkw 0x1c00f6db6d000000 0x17feffffff808160

def z712 : W := mkw 0x03804ba0006df800 0x1809e080007ffc00

def z713 : W := mkw 0x4078000492100292 0x6ff61b6db6015293

def z714 : W := mkw 0x1c00d6d16d000000 0x07f61ffdff800000

def z715 : W := mkw 0x43f8092492715292 0xfffe1fffbe71ff9f

def z716 : W := mkw 0x43f80924927ff3da 0xfff71b6db67ff3ff

def z717 : W := mkw 0x0440628e28162308 0x9aafe38e387e230c

def z718 : W := mkw 0x0550638e38366318 0x982fe382087e631c

def z719 : W := mkw 0x4a68bc0fc25b83c2 0x7d9ffc0fc67f83e3

def z720 : W := mkw 0xb18443f000a47c25 0xe06003f000007c1f

def z721 : W := mkw 0x4278080492510292 0x6ff61b6db6710293

def z722 : W := mkw 0x03809d200069d000 0x187ffff0007ffc00

def z723 : W := mkw 0x0550638e38366318 0x9fafe38fbe7e631c

def z724 : W := mkw 0x1c00f6db6d000000 0x055cffffff800000

def z725 : W := mkw 0x0860b40fc01203c0 0x199ffc0fc07e03e0

def z726 : W := mkw 0x1c00f6db6d000000 0x066cffffff800000

def z727 : W := mkw 0x0550638e38366318 0x9009e082087e210c

def z728 : W := mkw 0xa004000000800425 0xf87a04924981ffff

def z729 : W := mkw 0x0c00200b6d000000 0x07fe1fffff800000

def z730 : W := mkw 0x0a60bc0fc05b83c0 0x7f9ffc0fc07f83f3

def z731 : W := mkw 0x5ff8ffffff715292 0x6808e49249f15293

def z732 : W := mkw 0xb384dff000edfc25 0xe785fb6249fe03ff

def z733 : W := mkw 0x0a60bc0fc05b83c0 0x0195fc0fc07f83e0

def z734 : W := mkw 0x0510638a38246018 0x9aafe38e387e601c

def z735 : W := mkw 0x43f8092492715292 0x67f61b6db6705013

def z736 : W := mkw 0x0f80292b6d6df800 0x1f81000ffffffc00

def z737 : W := mkw 0x0e60bc0fed5b83c0 0x1ffffc9fffff83e0

def z738 : W := mkw 0xaa249c01c0c984e5 0x65101c01c18180e3

def z739 : W := mkw 0x02609c04805b83c0 0x1805f800007f83e0

def z740 : W := mkw 0x46a86aaaaa47318a 0xf559f8e38e0f318f

def z741 : W := mkw 0x15d063fe38367b18 0x9affe7fe387fff1c

def z742 : W := mkw 0x0500638a28266108 0x9809e082087e610c

def z743 : W := mkw 0x0840200f40120340 0x188fe00e407e0360

def z744 : W := mkw 0x4178010492304292 0x6ff61b6db6704293

def z745 : W := mkw 0x43f8092492715292 0x6dd61b6db6711283

def z746 : W := mkw 0xe47c200eba9207bf 0xe780000fff8003ff

def z747 : W := mkw 0x1b80dff1456df800 0x1ffffffdf7fffc00

def z748 : W := mkw 0x1c00f6db6d000000 0x87feffffff80601c

def z749 : W := mkw 0x1ae0bc7fc05b9bc0 0x01d01c7fc0019fe0

def z750 : W := mkw 0x1380dff0006df800 0x1afffff0007ffe10

def z751 : W := mkw 0xaa64bc0fc0db87e5 0xe665f89d89fe7c1f

def z752 : W := mkw 0x1c00f6db6d000000 0x07f01fffff800000

def z753 : W := mkw 0x0100438000246000 0x182fe380007ffc00

def z754 : W := mkw 0x43f8092492715292 0x67d41b6db6711293

def z755 : W := mkw 0x1000d6d000000000 0x07feffffff800000

def z756 : W := mkw 0x1200ded000498000 0x187ffff0007ffc00

def z757 : W := mkw 0x1c00f6db6d000000 0x0504fb6df7800000

def z758 : W := mkw 0x0e60bc0fe85b83c8 0x999ffc0fc87f83ec

def z759 : W := mkw 0x1800d6d145000000 0x07fefffdf7800000

def z760 : W := mkw 0x0040200e00120300 0x988fe00e007e631c

def z761 : W := mkw 0x1180d7f000247800 0x187ffff0007e7c00

def z762 : W := mkw 0x0150438410366318 0x9aafe382087e631c

def z763 : W := mkw 0x43f8092492715292 0x6d761b6db6715083

def z764 : W := mkw 0x0550638e38366318 0x9a85e30e387e631c

def z765 : W := mkw 0x5ae8bc7fc25b9bc2 0x7ddffc7fc67f9fe3

def z766 : W := mkw 0xe3fc092492f156b7 0xe800000000717e9f

def z767 : W := mkw 0x0550638e38366318 0x8aa7e38c387e621c

def z768 : W := mkw 0x43f8092492715292 0x7ffe1ffffff1d3f3

def z769 : W := mkw 0x4998b52b522ad152 0x7669e762760ed173

def z770 : W := mkw 0x0550638e38366318 0x9a8fe30e387e031c

def z771 : W := mkw 0x5398dff0126df812 0x7ffffffdb67ffc13

def z772 : W := mkw 0x0a60bc0fc05b83c0 0x199ffc9fc07fafe0

def z773 : W := mkw 0x0550638e38366318 0x980de38e387e631c

def z774 : W := mkw 0x0100438000246000 0x9a2fe380087e601c

def z775 : W := mkw 0x1c00f6db6d000000 0xfffeffffff81739f

def z776 : W := mkw 0x1c00f6db6d000000 0x007effffff800000

def z777 : W := mkw 0xe3fc092492f156b7 0x900c1ffffff0ad6c

def z778 : W := mkw 0xe3fc092492f777bf 0xf8010000007fffff

def z779 : W := mkw 0x1380dff0006df800 0x1869e7f0007ffc00

def z780 : W := mkw 0x1c00f6db6d000000 0x07f6fbfdbf800000

def z781 : W := mkw 0x0550638e38366318 0xffffe79e387fff9f

def z782 : W := mkw 0x1390dff0106df818 0x987ffff0007ffc1c

def z783 : W := mkw 0x0510438038246018 0x8225e380387e601c

def z784 : W := mkw 0xac54200f7d92073d 0xe780000fff8003ff

def z785 : W := mkw 0x0150438410346210 0x9aafe38e387e631c

def z786 : W := mkw 0x0150438410366318 0x9809e080007e631c

def z787 : W := mkw 0x43f809249273539a 0xeff61b6db671539f

def z788 : W := mkw 0xaa249c01c0c984e5 0x01101c11c1818ce0

def z789 : W := mkw 0x43f8092492715292 0x6fa61b6db6704293

def z790 : W := mkw 0x0a60bc0fc05b83c0 0x1915fc0dc07f83e0

def z791 : W := mkw 0x0150210e10366318 0x9aafe08e087e631c

def z792 : W := mkw 0xbc04f6db6d8cac25 0x9009e492498ead6c

def z793 : W := mkw 0x0a60bc0fc05b83c0 0x19bffc8fc07fe3e0

def z794 : W := mkw 0x0a209c01c04980c0 0x0115fc01c07f80e0

def z795 : W := mkw 0x1380dff0006df800 0x182ffbe0007ffc00

def z796 : W := mkw 0xa554638e38b6673d 0x6555e71c71ff9ce3

def z797 : W := mkw 0x0440628e28162308 0x900de08e087e210c

def z798 : W := mkw 0xb58443f02da47c25 0xe66003f03f807c1f

def z799 : W := mkw 0x02009c0000498000 0x181ffc90007fac00

def z800 : W := mkw 0x0a60bc0fc05b83c0 0x111dfc0fc07f81e0

def z801 : W := mkw 0x19e063ffc0367bc0 0x01e003ffc0007fe0

def z802 : W := mkw 0x45d863ae3a36731a 0xffffe3ee3e7f739f

def z803 : W := mkw 0x4578638eba36639a 0xfffffbefbe7e639f

def z804 : W := mkw 0x0550638e38366318 0x82afe38e387e601c

def z805 : W := mkw 0x1380dff0006df800 0x187ffffdb67ffc00

def z806 : W := mkw 0x0a60bc0fc55b83c0 0x1d9ffc0fc7ff83e0

def z807 : W := mkw 0x43f8092492715292 0x6ff61bfdb6717e93

def z808 : W := mkw 0x43f8092492715292 0x6ffe1ffdb6715293

def z809 : W := mkw 0x0550638e38366318 0x9fffe38e387e631c

def z810 : W := mkw 0x43f80924927bd3d2 0x7fff1f6ff67fd3f3

def z811 : W := mkw 0x45f863aeba36739a 0xffefe3efbe7e739f

def z812 : W := mkw 0x1c00f6db6d000000 0x07d4ff7fff800000

def z813 : W := mkw 0x1c00f6db6d000000 0x0004ff7df7800000

def z814 : W := mkw 0xbc04f6db6d800425 0xf804fb6db601ffff

def z815 : W := mkw 0x16d0bc7e385b9b18 0x82d01c7e38019f1c

def z816 : W := mkw 0x1c00f6db6d020108 0x87feffffff80010c

def z817 : W := mkw 0x0550638e38366318 0xffffe78e787ff3ff

def z818 : W := mkw 0x1780dff02d6df800 0x1ffffffdbffffc00

def z819 : W := mkw 0x1380dff0006df800 0x1801e000007ffc00

def z820 : W := mkw 0x0000000000000000 0x199fe402407f83e0

def z821 : W := mkw 0x0860200fc01203c0 0x199fe40fc07f83e0

def z822 : W := mkw 0x1380dff0006df800 0x1d7ffff041fffc00

def z823 : W := mkw 0x5078d6d4921caa92 0x7789e49db60eae93

def z824 : W := mkw 0x0a60bc0fc05b83c0 0x9ffffc9fc9ffe3fc

def z825 : W := mkw 0x0a60bc0fc05b83c0 0x1fffffffffff83e0

def z826 : W := mkw 0x43f8092492715292 0x6ff61b6ffff15293

def z827 : W := mkw 0x02809c2000499800 0x181ffc00007f9c00

def z828 : W := mkw 0x1950955555366318 0x9d511c71c7fe631c

def z829 : W := mkw 0x1c00f6db6d000000 0x07f6fb6fff800000

def z830 : W := mkw 0x43f8092492735392 0x7ff71b6db67f5393

def z831 : W := mkw 0x0440628e28120300 0x9aafe38e387e631c

def z832 : W := mkw 0x0150210e10366318 0x9809e002007e631c

def z833 : W := mkw 0x43a8092082615082 0x6ff61b6db6715083

def z834 : W := mkw 0x1380dff0006df800 0x7e7ffff0007ffc13

def z835 : W := mkw 0x0550638e38366318 0x9bbffb8fb87e631c

def z836 : W := mkw 0x1380dff0006df800 0x0075fff0007ffc00

def z837 : W := mkw 0x1300dfd0006de800 0x183fff90007fec00

def z838 : W := mkw 0xb2849c7000c99c25 0x64501c7001819c03

def z839 : W := mkw 0x43f809249277739a 0x6ff71b6db67f5293

def z840 : W := mkw 0x1c00f6db6d000000 0x079eff6fff800000

def z841 : W := mkw 0x0040200e00120300 0x9a8fe00e087e031c

def z842 : W := mkw 0x0260280e80530380 0x199ffc0fc07f83e0

def z843 : W := mkw 0x0550638e38366318 0x9abfe78e387fe31c

def z844 : W := mkw 0x0d50638f7d366318 0x9aafe38fbe7e631c

def z845 : W := mkw 0x0550638e38366318 0xfffffbefbe7f739f

def z846 : W := mkw 0x42a8082082411082 0x65541b6db6011083

def z847 : W := mkw 0x0550638e38366318 0x982fe38e387e610c

def z848 : W := mkw 0x0550638e38366318 0x8aa7e30e387e431c

def z849 : W := mkw 0x140042d02d000000 0x07fe1fffff800000

def z850 : W := mkw 0xb18443f000a47c25 0x806003f009807c0c

def z851 : W := mkw 0x0a60bc0fc05b83c0 0x1bbfff0ff07f83e0

def z852 : W := mkw 0x0450200e38120318 0x8285e00e387e031c

def z853 : W := mkw 0x1c00f6db6d000000 0x078cffffff800000

def z854 : W := mkw 0x0a60bc0fc05b83c0 0x1005f80d807e8160

def z855 : W := mkw 0xb18443f000a47c25 0x646003f001807c03

def z856 : W := mkw 0x0c00200b6d000000 0x07841b6fff800000

def z857 : W := mkw 0x02209c00804980c0 0x181ffc00007f80e0

def z858 : W := mkw 0x0a60bc0fc05b83c0 0xfffffc8fc87ff3ff

def z859 : W := mkw 0x0000000000000000 0x07f61b6fff800000

def z860 : W := mkw 0x02009c0000498000 0x191ffc00407f80e0

def z861 : W := mkw 0x0000000000000000 0x187fe490007ffc00

def z862 : W := mkw 0x0550638e38366318 0x9bbfe38e387f639c

def z863 : W := mkw 0x1380dff0006df800 0x007ffff0007e7c00

def z864 : W := mkw 0x0a60bc0fc05b83c0 0x019ffc0fc07f80e0

def z865 : W := mkw 0x1380dff0006df800 0x0005ff70007e8c00

def z866 : W := mkw 0x53a8dff0826df882 0x187ffff1867ffc00

def z867 : W := mkw 0x0a60bc0fc05b83c0 0x199be402407f83e0

def z868 : W := mkw 0x1380dff0006df800 0x987ffff2087ffd0c

def z869 : W := mkw 0x0860200fc01203c0 0x0185e00fc07e03e0

def z870 : W := mkw 0x0510638a38266118 0x9a2fe382387e611c

def z871 : W := mkw 0x1780dff02d6df800 0x187ffff0367ffc00

def z872 : W := mkw 0xa104438000a46425 0x7d7fe79041fffce3

def z873 : W := mkw 0x42e8082482511282 0x6ff61b6db6711283

def z874 : W := mkw 0x1ae0bc7fc05b9bc0 0x199ffc6fc07f83e0

def z875 : W := mkw 0x1a60bc5fc55b83c0 0x199ffc6fc67f83e0

def z876 : W := mkw 0x0550638e38366318 0xfeefe38e387e731f

def z877 : W := mkw 0x0550638e38366318 0x9aafe79e79fe631c

def z878 : W := mkw 0x1380dff0006df800 0x9ffffff249ffff1c

def z879 : W := mkw 0xe59c43a03aa4743f 0xe66003f03f807c1f

def z880 : W := mkw 0x0800b40b40000000 0x07feffffff800000

def z881 : W := mkw 0x0040200e001a8340 0x188fe00e007e8360

def z882 : W := mkw 0x1380dff0006df800 0x1855ff70007ffc00

def z883 : W := mkw 0x42a8082082411082 0x6ff61b6db6015293

def z884 : W := mkw 0x1c00f6db6d000000 0x0ffeffffff815000

def z885 : W := mkw 0x1380dff0006df800 0x1ffffff0007ffc00

def z886 : W := mkw 0x1f80dff16d6df800 0x1f7ffff1fffffc00

def z887 : W := mkw 0xbaa49c71c0c99ce5 0x65501c71c1819ce3

def z888 : W := mkw 0x0550210e38366318 0x9a8fe00e387e631c

def z889 : W := mkw 0xe3fc092492fbd7f7 0xf8010000007fffff

def z890 : W := mkw 0x02009c0000498000 0x181ffc02407f8160

def z891 : W := mkw 0x0a60bc0fc05b83c0 0x9bfffc9fc87ffffc

def z892 : W := mkw 0xa454200e3892073d 0x8280000e7980037c

def z893 : W := mkw 0x0a60bc0fc05b83c0 0x188fe40e407f83e0

def z894 : W := mkw 0x1c00f6db6d000000 0x0604fb6dbf800000

def z895 : W := mkw 0x1380dff0006df800 0x1e7ffff0367ffc00

def z896 : W := mkw 0x0a60bc0fc05b83c0 0x799ffc0fc07fd3f3

def z897 : W := mkw 0x43f8092492715292 0x64441b6db6701003

def z898 : W := mkw 0x0000000000000000 0x67f61b6db6005013

def z899 : W := mkw 0x4a78bc0fd25b83d2 0x7ffffc0ff67fd3f3

def z900 : W := mkw 0x140042d02d000000 0x06641bfdbf800000

def z901 : W := mkw 0xbc04f6db6d800425 0x8008e4924980016c

def z902 : W := mkw 0x43f8092492757a92 0x6ff61b6db6717e93

def z903 : W := mkw 0xac64200fed9207e5 0xe780000fff8003ff

def z904 : W := mkw 0x0000000000000000 0x67f61b6db6000293

def z905 : W := mkw 0x1780dff0286df800 0x1a7ffff0387ffc00

def z906 : W := mkw 0x0a60bc0fc05b83c0 0x1919fc03c07f83e0

def z907 : W := mkw 0x16604ad4ad5b83c0 0x1e6103f03fff83e0

def z908 : W := mkw 0x0100438000266108 0x982fe380007e610c

def z909 : W := mkw 0xb51443d03da4643d 0xe66003f03f807c1f

def z910 : W := mkw 0x03809d20006df800 0x1805f800007ffc00

def z911 : W := mkw 0x0d50638f7d366318 0x9fffe79ffffe631c

def z912 : W := mkw 0x1380dff0006df800 0x181ffc90007ffc00

def z913 : W := mkw 0x1c00f6db6d000000 0x019effffff800000

def z914 : W := mkw 0x0a60bc0fc05b83c0 0x199ffc0fc07fffe0

def z915 : W := mkw 0x0a60bc0fc05b83c0 0x1985f80fc07f83e0

def z916 : W := mkw 0xa864200fc09207e5 0xe180000fc00003ff

def z917 : W := mkw 0x1c00f6db6d0ea908 0x97ffffffff8ead0c

def z918 : W := mkw 0x43f809249279da92 0x6ff61b6db671de93

def z919 : W := mkw 0x0570638eb8366398 0x9bafe38fb87e639c

def z920 : W := mkw 0x43f8092492715292 0x6f841b6db6715293

def z921 : W := mkw 0x12009c5000498800 0x181ffc10007f8c00

def z922 : W := mkw 0x1ae0bc7fc05b9bc0 0x19fffcffc07fffe0

def z923 : W := mkw 0x118043f000247800 0x187fe7f0007ffc00

def z924 : W := mkw 0x0000000000000000 0x07f61f7df7800000

def z925 : W := mkw 0x0550638e38366318 0x9aafe38e387fff1c

def z926 : W := mkw 0x4578638eba36639a 0xffffe38fbe7f739f

def z927 : W := mkw 0x45d863ae3a36731a 0xfaafe38e387e731f

def z928 : W := mkw 0x0a60bc0fc05b83c0 0x180dfc0fc07f83e0

def z929 : W := mkw 0x0c00628b6d000000 0x07fefbefff800000

def z930 : W := mkw 0x5ba8dff1c76df882 0x7d7ffff1c7fffc83

def z931 : W := mkw 0x0550638e38366318 0x9801e000007e631c

def z932 : W := mkw 0x0550638e38366318 0x928de38e387e231c

def z933 : W := mkw 0x1380dff0006df800 0x7ffffff249fffe93

def z934 : W := mkw 0x1380dff0006df800 0x7ffffff2407ffff3

def z935 : W := mkw 0x43f8092492715292 0x6ee61b6db6705213

def z936 : W := mkw 0x0800b40b400a8140 0x180fe402407e8160

def z937 : W := mkw 0x1c00f6db6d000000 0x1ffeffffff800300

def z938 : W := mkw 0x118043f000247800 0x19fa07f24001ffe0

def z939 : W := mkw 0x02609c0480598280 0x199ffc0fc07f83e0

def z940 : W := mkw 0xa454200e3892073d 0xe280000e380003ff

def z941 : W := mkw 0x1c00f6db6d000000 0x07e4fbffff800000

def z942 : W := mkw 0xa864200fc09207e5 0x8180000fc98003ec

def z943 : W := mkw 0x1200ded0004da800 0x1809e490007fac00

def z944 : W := mkw 0x1c00f6db6d0a8140 0x1fffffffff8f83e0

def z945 : W := mkw 0xa864200fc09207e5 0x6580000fc18003e3

def z946 : W := mkw 0x155063de3d366318 0x9aafe39e39fe631c

def z947 : W := mkw 0x0100438000246000 0x186fe390007e7c00

def z948 : W := mkw 0x1c00f6db6d0ca800 0x07ffffffff8e0000

def z949 : W := mkw 0x0e60bc0fe85b83c0 0x1b9ffc0ff87f83e0

def z950 : W := mkw 0x0a60bc0fc05b83c0 0x0997fc0dc07f82e0

def z951 : W := mkw 0x45d863ae3a36731a 0xfffffbefbe7e731f

def z952 : W := mkw 0x1c00f6db6d000000 0x07feffffff819c00

def z953 : W := mkw 0x0000000000000000 0x67f61b6db6011083

def z954 : W := mkw 0x0a00bc0b404b8140 0x199ffc02407f83e0

def z955 : W := mkw 0x1100d7d0002ce800 0x1809e490007eec00

def z956 : W := mkw 0x1100d7d000246000 0x187ffff0007ffc00

def z957 : W := mkw 0x0150010410304210 0x6ff61b6db6715293

def z958 : W := mkw 0x1c00f6db6d000000 0x0004fbfdbf800000

def z959 : W := mkw 0x0a60bc0fc05b83c0 0x181ffc0fc07f8160

def z960 : W := mkw 0x1c00f6db6d000000 0x07aefbefff800000

def z961 : W := mkw 0x1ae0bc7fc55b9bc0 0x1ddffc7fc7ff9fe0

def z962 : W := mkw 0x43f8092492715292 0xfff61b6db671739f

def z963 : W := mkw 0x4a78bc0fd25b83d2 0x7fffff6ff67f83f3

def z964 : W := mkw 0x43f80924927353d2 0x6ff61b6db67153f3

def z965 : W := mkw 0x5798dff03a6df81a 0xfe7ffff03e7ffc1f

def z966 : W := mkw 0x5ba8dff1c26df8c2 0x7d7ffff1c67ffce3

def z967 : W := mkw 0x1c00f6db6d088800 0x07feffffff808c00

def z968 : W := mkw 0x0a60bc0fc05b83c0 0x1ddffc6fc67f83e0

def z969 : W := mkw 0xa004000000800425 0xfaaa04924981ffff

def z970 : W := mkw 0x43f809249275729a 0xeff61b6db671729f

def z971 : W := mkw 0x0500438028246008 0x982fe380087e600c

def z972 : W := mkw 0x5ae8bc7fc75b93c2 0x7ddffc7fc7ff93e3

def z973 : W := mkw 0x1380dff0006df800 0x182ffff0007eec00

def z974 : W := mkw 0xe3fc092492f156b7 0x680000000071def3

def z975 : W := mkw 0x1c00f6db6d0ca800 0x1fffffffff8ffc00

def z976 : W := mkw 0x0ae0bc2fc05b9bc0 0x199ffc0fc07f9fe0

def z977 : W := mkw 0x03809d20006df800 0x1809e400007ffc00

def z978 : W := mkw 0x0a60bc0fc05b83c0 0x198ff80fc07e03e0

def z979 : W := mkw 0x0840b40f401a8340 0x1809e402407e8360

def z980 : W := mkw 0x4018000012000012 0x67f61b6db6000013

def z981 : W := mkw 0x43f8092492715292 0x6e641b6db6715293

def z982 : W := mkw 0x0550638e38366318 0x8005e38c387e200c

def z983 : W := mkw 0x1000005005000000 0x07f61b7db7800000

def z984 : W := mkw 0x0840b40f401a8340 0x199ffc0fc07e8360

def z985 : W := mkw 0x02600804805b83c0 0x180fe000007f83e0

def z986 : W := mkw 0x43f8092492715292 0x67e41b6db6705293

def z987 : W := mkw 0x1380dff0056df800 0x1c7ffff007fffc00

def z988 : W := mkw 0x0550638e38366318 0x92afe38e387e210c

def z989 : W := mkw 0x0f30df81f86de0d8 0x83301f81f801e0fc

def z990 : W := mkw 0x1c00f6db6d000000 0x1ffeffffff81ffe0

def z991 : W := mkw 0x1c00f6db6d000000 0x0004fb6fff800000

def z992 : W := mkw 0xf2ac9c7082c99ca7 0x65501c71c7819ce3

def z993 : W := mkw 0x0d50638f7d366318 0x9ffffbeffffe631c

def z994 : W := mkw 0x0550638e38366318 0x9a29e382387e631c

def z995 : W := mkw 0x1780dff02d6df800 0x187ffff009fffc00

def z996 : W := mkw 0x0260280e805b83c0 0x1805e00c007f83e0

def z997 : W := mkw 0x1100d7d0002ce800 0x100de790007eac00

def z998 : W := mkw 0x0a60bc0fc05b83c0 0x0005f80fc07e0160

def z999 : W := mkw 0x0510438038246018 0x9aafe382387e631c

def z1000 : W := mkw 0x0550638e38366318 0x82afe38e387e031c

def z1001 : W := mkw 0x0100438000246000 0x982fe380007e631c

def z1002 : W := mkw 0x0450200e38120318 0x9afa049e3801ff1c

def z1003 : W := mkw 0x4ae8bc2fc25b93c2 0x199ffc6fc67f83e0

def z1004 : W := mkw 0x5398dff0126df812 0x187ffff0367ffc00

def z1005 : W := mkw 0x1380dff0006df800 0x107ffff0007eac00

def z1006 : W := mkw 0x43f8092492757292 0x7ff71b6db67f7293

def z1007 : W := mkw 0x0a60bc0fc05b83c0 0x9b9ffc0fc87f83fc

def z1008 : W := mkw 0x1380dff0006df800 0x19fffff2407ffc00

def z1009 : W := mkw 0x1c00f6db6d000000 0x02aeffffff800000

def z1010 : W := mkw 0x1c00f6db6d000000 0x0774fffdff800000

def z1011 : W := mkw 0x0510438038246018 0x9bba07827801e3fc

def z1012 : W := mkw 0x43f8092492715292 0x7ffe1bedb6717293

def z1013 : W := mkw 0x12809c7000499800 0x0055fc70007f9c00

def z1014 : W := mkw 0x55d863fe3a367b1a 0xfeefe3fe3e7e7f1f

def z1015 : W := mkw 0x0550638e38366318 0xfaafe38e387f739f

def z1016 : W := mkw 0x140062da2d000000 0x07fefbffbf800000

def z1017 : W := mkw 0x43f809249279d292 0x7ff71b6db67fd293

def z1018 : W := mkw 0x1380dff0006df800 0x1e7ffff009fffc00

def z1019 : W := mkw 0x0400628a28000000 0x07feffffff800000

def z1020 : W := mkw 0x0150210e10324310 0x9aafe38e387e631c

def z1021 : W := mkw 0x0550638e38366318 0x9affe79e387e631c

def z1022 : W := mkw 0x0e70bc0ff85b83d8 0x83901c0ff80183fc

def z1023 : W := mkw 0x0a60bc0fc05b83c0 0x191ffc0dc07f80e0

def z1024 : W := mkw 0x0440200e28120308 0x988fe00e087e030c

def z1025 : W := mkw 0x43f8092492715292 0xfffe1ffffff1739f

def z1026 : W := mkw 0xa004000000800425 0xf99a04924981ffff

def z1027 : W := mkw 0x43f8092492715292 0x6ff61f7db671de93

def z1028 : W := mkw 0x1c00f6db6d042800 0x07feffffff802c00

def z1029 : W := mkw 0x0550638e38366318 0x9a2fe38c387e601c

def z1030 : W := mkw 0x02009c0000498000 0x181ffc00007f83e0

def z1031 : W := mkw 0x0550638e38366318 0x9fffe79e79ffff1c

def z1032 : W := mkw 0x1380dff0006df800 0x0045fb70007e1c00

def z1033 : W := mkw 0x0e70bc0ff85b83d8 0x199ffc0ff07f83e0

def z1034 : W := mkw 0x03804ba0006df800 0x187ffbe0007ffc00

def z1035 : W := mkw 0x155063de3d366318 0x9ffffbffbffe631c

def z1036 : W := mkw 0xba849c7145c99c25 0x65501c71c7819ce3

def z1037 : W := mkw 0x03804ba0006df800 0x1805e300007ffc00

def z1038 : W := mkw 0x5398dff0126df812 0x787ffff0007ffc13

def z1039 : W := mkw 0x1100d7d0002ce800 0x187ffff0007eec00

def z1040 : W := mkw 0x0550638e38366318 0x8005e30e387e010c

def z1041 : W := mkw 0x43f8092492715292 0x60041b6db6711083

def z1042 : W := mkw 0x0550638e38366318 0x9bffe79e787ffffc

def z1043 : W := mkw 0x0d70638ff83663d8 0x83a0038ff80063fc

def z1044 : W := mkw 0x0550638e38366318 0x9bbfe78e787e631c

def z1045 : W := mkw 0x0240bc0e005b8300 0x199ffc0e407f83e0

def z1046 : W := mkw 0x03809d20006df800 0x187fff60007ffc00

def z1047 : W := mkw 0x53b8dff0926df892 0x7f7ffff1b67ffc93

def z1048 : W := mkw 0x43f8092492715292 0x6ffe1befbe715293

def z1049 : W := mkw 0x0000000000000000 0x9aafe082087e631c

def z1050 : W := mkw 0xa004000000800425 0xffffe49249ffffff

def z1051 : W := mkw 0x1c00f6db6d000000 0x97feffffff80210c

def z1052 : W := mkw 0x43f80924927dfa92 0x7fff1ffdb67ffe93

def z1053 : W := mkw 0x1280def000499800 0x187ffff0007f9c00

def z1054 : W := mkw 0x0d50638f78366358 0x9aafe38e787e637c

def z1055 : W := mkw 0x43f8092492715292 0x6d541b6db6715293

def z1056 : W := mkw 0x03804ba000657000 0x187ffff0007ffc00

def z1057 : W := mkw 0x0a60bc0fc05b83c0 0x0105f80dc07e00e0

def z1058 : W := mkw 0xa514438038a4643d 0xe220038038007c1f

def z1059 : W := mkw 0x1c00f6db6d000000 0x9ffeffffff81ff1c

def z1060 : W := mkw 0x4558638e3a36631a 0xfeafe38e3e7e631f

def z1061 : W := mkw 0x1c00f6db6d000000 0x07feffffff8003e0

def z1062 : W := mkw 0x0380dfa0006df800 0x183fff80007ffc00

def z1063 : W := mkw 0x0ae0bc2fc05b93c0 0x19dffc6fc07f93e0

def z1064 : W := mkw 0x15d063fe38367b18 0x82e003fe38007f1c

def z1065 : W := mkw 0x0a60280fc05b83c0 0x198fe00fc07f83e0

def z1066 : W := mkw 0x155063de38366318 0x9aefe3fe387e631c

def z1067 : W := mkw 0x1380dff0006df800 0x0005fb60007e7c00

def z1068 : W := mkw 0xa2049c0000c98425 0xff9ffc0249ff83ff

def z1069 : W := mkw 0x1a60bc5fc55b83c0 0x1fffff7ff7ff83e0

def z1070 : W := mkw 0x4578638eba36639a 0xfaafe38e387e639f

def z1071 : W := mkw 0x0140638e00366300 0x9aafe38e087e631c

def z1072 : W := mkw 0x1c00f6db6d042008 0x87feffffff80200c

def z1073 : W := mkw 0x43f8092492715292 0x6aa61b6db6715293

def z1074 : W := mkw 0x1c00f6db6d000000 0x1ffeffffff818000

def z1075 : W := mkw 0x0110438010246018 0x982fe380007e601c

def z1076 : W := mkw 0x0a60bc0fc05b83c0 0x1009e402407e8160

def z1077 : W := mkw 0x0400628a28062108 0x980fe082087e210c

def z1078 : W := mkw 0x0260080480510280 0x6ff61b6db6715293

def z1079 : W := mkw 0x0550638e38366318 0x82a5e38e387e631c

def z1080 : W := mkw 0x43f8092492715292 0xfffe1feffe71f3ff

def z1081 : W := mkw 0x0a70bc0fd05b83d8 0x999ffc0fc07f83fc

def z1082 : W := mkw 0x0a60bc0fc05b83c0 0x1ffffc9fc9ffffe0

def z1083 : W := mkw 0x0150210e10366318 0x9aafe30e307e631c

def z1084 : W := mkw 0x1380dff0006df800 0x180dfff0007ffc00

def z1085 : W := mkw 0x5798dff03f6df812 0x7e7ffff03ffffc13

def z1086 : W := mkw 0x0a60bc0fc05b83c0 0x119ffc0fc07e8160

def z1087 : W := mkw 0x1380dff0006df800 0x0877ff70007fdc00

def z1088 : W := mkw 0x12809c7000499800 0x9afa1cf20801ff1c

def z1089 : W := mkw 0x0550638e38366318 0x9aefe39e387e7f1c

def z1090 : W := mkw 0x0d70638ff83663d8 0x9aafe38fb87e631c

def z1091 : W := mkw 0x1e60bc5fed5b83c0 0x1fdffc7fffff83e0

def z1092 : W := mkw 0x43f8092492715292 0xeff61b6fbe71539f

def z1093 : W := mkw 0x0260280e805b83c0 0x1809e002007f83e0

def z1094 : W := mkw 0x0040200e00120300 0x188fe00e007f83e0

def z1095 : W := mkw 0x01004380002ce800 0x182fe380007eec00

def z1096 : W := mkw 0x0a60280fc05303c0 0x199ff80fc07f03e0

def z1097 : W := mkw 0xf19c43f012a47c37 0xe66003f03f807c1f

def z1098 : W := mkw 0x0a609c05c05982c0 0x199ffc0dc07f82e0

def z1099 : W := mkw 0x0a00bc0b404b8140 0x1809e402407f8160

def z1100 : W := mkw 0x0a60bc0fc05b83c0 0x7fffff6ff67fd3f3

def z1101 : W := mkw 0x0a20bc0bc04980c0 0x199ffc0fc07f80e0

def z1102 : W := mkw 0xa104438000a46425 0xffafe38249fe63ff

def z1103 : W := mkw 0x4e78bc0ffa5b83da 0xff9ffc0ffe7f83ff

def z1104 : W := mkw 0x1380dff0006df800 0x1ffffff249ffffe0

def z1105 : W := mkw 0x43f8092492715292 0x7ffe1ffff671fff3

def z1106 : W := mkw 0x1c00f6db6d0a8140 0x07ffffffff8e0000

def z1107 : W := mkw 0x0a60bc0fc05b83c0 0x999ffc8fc87fa3ec

def z1108 : W := mkw 0x0150438410366318 0x9805e300007e631c

def z1109 : W := mkw 0x13809d700069d800 0x187fff70007fdc00

def z1110 : W := mkw 0x1380dff0006df800 0x1865fbf0007ffc00

def z1111 : W := mkw 0x4088002002001002 0x67f61b6db6001003

def z1112 : W := mkw 0x1380dff0006df800 0x105dfff0007fbc00

def z1113 : W := mkw 0x12809c7000499800 0x187ffcf0007ffc00

def z1114 : W := mkw 0xb2849c7000c99c25 0x00501c7041819c60

def z1115 : W := mkw 0xa044200e00920725 0xfeefe09e09fe7f1f

def z1116 : W := mkw 0x43f8092492715292 0x67f61b6db6711083

def z1117 : W := mkw 0x0c00b40b6d000000 0x07feff6fff800000

def z1118 : W := mkw 0x1380dff0006df800 0x787ffff0007ffe93

def z1119 : W := mkw 0x1c00f6db6d000000 0x05deff7ff7800000

def z1120 : W := mkw 0x0550638e38366318 0xffffe79e79ff739f

def z1121 : W := mkw 0x0550638e38366318 0x9ffffffffffe631c

def z1122 : W := mkw 0x0100438000246000 0x182fe790007eec00

def z1123 : W := mkw 0x43f8092492715292 0x6ff61bfdbff15293

def z1124 : W := mkw 0xbc04f6db6d800425 0x8008e49249802c0c

def z1125 : W := mkw 0x0800000145000000 0x07f61b6df7800000

def z1126 : W := mkw 0x02609c04805b83c0 0x199ffc02407f83e0

def z1127 : W := mkw 0x1380dff0006df800 0x197ffff0407ffce0

def z1128 : W := mkw 0x1b80dff1456df800 0x187ffff041fffc00

def z1129 : W := mkw 0x0050200e10120318 0x988fe00e007e031c

def z1130 : W := mkw 0x43f80924927ffb9a 0xfff71b6db67fff9f

def z1131 : W := mkw 0x1c00f6db6d000000 0x87feffffff80031c

def z1132 : W := mkw 0x0d70638ff83663d8 0x9bbfe78ff87fe3fc

def z1133 : W := mkw 0x1380dff0006df800 0x186ffbf0007e7c00

def z1134 : W := mkw 0xa004000000800425 0xfe6804924981ffff

def z1135 : W := mkw 0x0260bc0e805b83c0 0x189ffc0e007f83e0

def z1136 : W := mkw 0x03800920006df800 0x180fe000007ffc00

def z1137 : W := mkw 0xbc04f6db6d86252d 0x9009e492498ead6c

def z1138 : W := mkw 0x155063de38366b18 0x9aafe39e387e6f1c

def z1139 : W := mkw 0x0e60bc0fed5b83c0 0x1fffff6fffff83e0

def z1140 : W := mkw 0x4a78bc0fd25b83d2 0x199ffc0ff67f83e0

def z1141 : W := mkw 0x1380dff0006df800 0x1d7ffff1867ffc00

def z1142 : W := mkw 0x03809d20006df800 0x187ffc90007ffc00

def z1143 : W := mkw 0x1380dff0006df800 0x182fe790007ffc00

def z1144 : W := mkw 0x0a60bc0fc05b83c0 0x1997f80d807f83e0

def z1145 : W := mkw 0x0550638e38366318 0x8005e30c307e601c

def z1146 : W := mkw 0xa514438038a4643d 0xe62003803980601f

def z1147 : W := mkw 0x0a60bc0fc05b83c0 0x118dfc0fc07e83e0

def z1148 : W := mkw 0x0d50638f78366318 0x9bafe38ff87e631c

def z1149 : W := mkw 0x43f8092492715292 0x6ffe1f6ff6715293

def z1150 : W := mkw 0xa004000000800425 0xe7f004924981ffff

def z1151 : W := mkw 0x0a60bc0fc05b83c0 0x1bbffc8fc87f83e0

def z1152 : W := mkw 0x0540638e28366308 0x98afe38e087e630c

def z1153 : W := mkw 0x1c00f6db6d000000 0x07feffffff807c00

def z1154 : W := mkw 0x0a60bc0fc05b83c0 0x181ffc0d807f83e0

def z1155 : W := mkw 0x0550638e38366318 0x988fe08e087e631c

def z1156 : W := mkw 0x0a60bc0fc05b83c0 0x1ffffc0fc07f83e0

def z1157 : W := mkw 0x0a60bc0fc05b83c0 0x7ffffc9fc9ffd3f3

def z1158 : W := mkw 0x0d50638f7d366318 0x9aafe38e79fe631c

def z1159 : W := mkw 0x1380dff0006df800 0x987ffff0007fff1c

def z1160 : W := mkw 0x1380dff0006df800 0x19fffff0007ffe80

def z1161 : W := mkw 0xb2849c7000c99c25 0x60501c7000019ce3

def z1162 : W := mkw 0x1c00f6db6d000000 0x67feffffff800293

def z1163 : W := mkw 0x1c00f6db6d000000 0x0444fb7db7800000

def z1164 : W := mkw 0xa004000000800425 0xfffa049fff81ffff

def z1165 : W := mkw 0x0550638e38366318 0xffafe38e387e639f

def z1166 : W := mkw 0x0a60bc0fc05b83c0 0x1989e40fc07f83e0

def z1167 : W := mkw 0x0260280e805b83c0 0x199ff80f807f83e0

def z1168 : W := mkw 0x1400d6d02d000000 0x07fefffdbf800000

def z1169 : W := mkw 0x0550638e38366318 0x988fe38e387e230c

def z1170 : W := mkw 0x1380dff0006df800 0x18fffff2007fff00

def z1171 : W := mkw 0x4198012012205012 0x6ff61b6db6015293

def z1172 : W := mkw 0x1380dff0006df800 0x9bfffff2487ffffc

def z1173 : W := mkw 0x0500638a28266108 0x9aafe382087e631c

def z1174 : W := mkw 0x1380dff0006df800 0x9a7ffff0087ffc1c

def z1175 : W := mkw 0x1380dff0006df800 0x1afffffc307ffc00

def z1176 : W := mkw 0xe87c200fd29207f7 0xe780000fff8003ff

def z1177 : W := mkw 0x1c00f6db6d020140 0x07feffffff800160

def z1178 : W := mkw 0x1380dff0006df800 0x0005fbf0007e2c00

def z1179 : W := mkw 0x0a00bc0b404b8140 0x199ffc0fc07f8160

def z1180 : W := mkw 0x0150438410366318 0x9aafe38c307e631c

def z1181 : W := mkw 0x0e60bc0fed5b83c0 0x199ffc0fc9ff83e0

def z1182 : W := mkw 0xe3fc092492fdfeb7 0xf8010000007fffff

def z1183 : W := mkw 0xa044200e00920725 0xe780000e498003ff

def z1184 : W := mkw 0x0840b40f40120300 0x199ffc0fc07f83e0

def z1185 : W := mkw 0x1c00f6db6d000000 0x7ffeffffff81d3f3

def z1186 : W := mkw 0x43f8092492715292 0x7ffe1ffffff1fe93

def z1187 : W := mkw 0x1c00f6db6d000000 0x7ffeffffff81fe93

def z1188 : W := mkw 0x0450628e38120318 0x9aafe38e387e031c

def z1189 : W := mkw 0x1200ded0004da800 0x100dfc90007eac00

def z1190 : W := mkw 0x0840b40f401a8340 0x100de40e407e8160

def z1191 : W := mkw 0x1ba0dff1c56df8c0 0x1d7ffff1c7fffce0

def z1192 : W := mkw 0x1790dff03d6df818 0x9e7ffff03ffffc1c

def z1193 : W := mkw 0x1780dff0286df808 0x987ffff0087ffc0c

def z1194 : W := mkw 0x53a8dff0826df882 0x7ffffff1867ffe93

def z1195 : W := mkw 0x0a60bc0fc05b83c0 0x1f9ffc0fc9ff83e0

def z1196 : W := mkw 0x0a60bc0fc05b83c0 0x0997f80fc07f03e0

def z1197 : W := mkw 0xa104438000a46425 0xe660039009807c1f

def z1198 : W := mkw 0x4ae8bc2fc25b93c2 0x7fffff6ff67f93e3

def z1199 : W := mkw 0x1200ded0004da800 0x187ffff0007fac00

def z1200 : W := mkw 0x02009c0000498000 0x181ffc00007ffc00

def z1201 : W := mkw 0x1c00f6db6d000000 0x07feffffff8180e0

def z1202 : W := mkw 0x1380dff0006df800 0x1005fb60007eac00

def z1203 : W := mkw 0x43f8092492715292 0x60041b6db6700293

def z1204 : W := mkw 0xa514438038a4643d 0x8220039039806c1c

def z1205 : W := mkw 0xa004000000800425 0xfffa1cf3cf81ffff

def z1206 : W := mkw 0x0550638e38366318 0x9aafe38e387fe3fc

def z1207 : W := mkw 0x1c00f6db6d000000 0x1ffffffffffe0000

def z1208 : W := mkw 0x1380dff0006df800 0x1009e490007eac00

def z1209 : W := mkw 0x4198012012205012 0x66641b6db6005013

def z1210 : W := mkw 0x1100d7d0002ce800 0x187fe790007ffc00

def z1211 : W := mkw 0x0150010410366318 0x980fe000007e631c

def z1212 : W := mkw 0x43f8092492715292 0x7ffe1f6db671d293

def z1213 : W := mkw 0x43f8092492715292 0x7ff61b6db671fe93

def z1214 : W := mkw 0xbc04f6db6d800425 0x0008e49249808c60

def z1215 : W := mkw 0x43f8092492715292 0x6f961b6db6710293

def z1216 : W := mkw 0x43b8092092615092 0x67f61b6db6015093

def z1217 : W := mkw 0x02009c00004da800 0x181ffc00007fac00

def z1218 : W := mkw 0x0550638e38366318 0x9aa7e30c307e631c

def z1219 : W := mkw 0x43f8092492715292 0x6ff61f7df7f15293

def z1220 : W := mkw 0x13a0dff0806df8c0 0x187ffff0007ffce0

def z1221 : W := mkw 0x1390dff0106df810 0x1a7ffff0307ffc10

def z1222 : W := mkw 0x1c00f6db6d0ea148 0x97ffffffff8ea16c

def z1223 : W := mkw 0x4e78bc0fff5b83d2 0x7f9ffc0fffff83f3

def z1224 : W := mkw 0xbc04f6db6d8a8565 0x9009e492498ead6c

def z1225 : W := mkw 0x0550638e38366318 0x922de38e387e611c

def z1226 : W := mkw 0x1800945145000000 0x05541f7df7800000

def z1227 : W := mkw 0x0150210e10366318 0x9805e00c007e631c

def z1228 : W := mkw 0x1380dff0006df800 0x187ffff249fffc00

def z1229 : W := mkw 0x1380dff0006df800 0x187ffff2407ffd60

def z1230 : W := mkw 0x45d863ae3a36731a 0x9aafe3ee3e7e631c

def z1231 : W := mkw 0x0550638e38366318 0x982fe38c307e631c

def z1232 : W := mkw 0x43f809249279d2d2 0x6ff61b6db671d2f3

def z1233 : W := mkw 0x0a60bc0fc05b83c0 0x19ffff6fc07f83e0

def z1234 : W := mkw 0x1380dff0006df800 0x7ffffffdb67ffe93

def z1235 : W := mkw 0x1380dff0006df800 0x7d7ffff0007ffc83

def z1236 : W := mkw 0xa004000000800425 0xfffe1c9fc981ffff

def z1237 : W := mkw 0x0100438000246000 0x982fe382087e610c

def z1238 : W := mkw 0x1790dff0386df818 0x187ffff0307ffc00

def z1239 : W := mkw 0x1000d6d0000ca800 0x180fe490007eac00

def z1240 : W := mkw 0x040000002d000000 0x07f61b6dbf800000

def z1241 : W := mkw 0x1d5063df7d366318 0x9fefe3fffffe631c

def z1242 : W := mkw 0x0550438438346218 0x9aafe38c387e621c

def z1243 : W := mkw 0x1b80dff1456df800 0x1ffffff3cffffc00

def z1244 : W := mkw 0x1380dff0006df800 0x1ffffffffffffc00

def z1245 : W := mkw 0x1b80dff1406df840 0x187ffff0407ffc60

def z1246 : W := mkw 0x43f8092492715292 0x69961b6db6715293

def z1247 : W := mkw 0x0a40bc0f405b8340 0x189ffc0e407f8360

def z1248 : W := mkw 0x43f80924927bd3d2 0x6ff71b6db67f5293

def z1249 : W := mkw 0x0a209c01c04980c0 0x9bba1c83c801e3fc

def z1250 : W := mkw 0x0a70bc0fd05b83d0 0x1b9ffc0ff07f83f0

def z1251 : W := mkw 0x0e70bc0ff85b83d8 0x9bbffc8ff87fe3fc

def z1252 : W := mkw 0x42f8082492511292 0x67f61b6db6011293

def z1253 : W := mkw 0x43f8092492715292 0x66041b6db6700013

def z1254 : W := mkw 0x13a0dff0806df880 0x197ffff1807ffc80

def z1255 : W := mkw 0x4028000082000082 0x67f61b6db6000083

def z1256 : W := mkw 0x0e70bc0ffd5b83d8 0x9f9ffc0fffff83fc

def z1257 : W := mkw 0xa044200e00920725 0x7ddfe41e41ff9fe3

def z1258 : W := mkw 0x0a60bc0fc05b83c0 0x188ff80f807f83e0

def z1259 : W := mkw 0x0a609c05c05b83c0 0x191ffc01c07f83e0

def z1260 : W := mkw 0x4398092012615012 0x6ff61b6db6715013

def z1261 : W := mkw 0x0550638e38366318 0x9aabe082087e631c

def z1262 : W := mkw 0x43f809249277739a 0xffff1befbe7f739f

def z1263 : W := mkw 0x4a78bc0fd25b83d2 0x799ffc0fc07f83f3

def z1264 : W := mkw 0x1c00f6db6d0ea940 0x17ffffffff8ead60

def z1265 : W := mkw 0x0550638e38366318 0x9aafe79e387eef1c

def z1266 : W := mkw 0x53a8dff0826df882 0x7ffffffdb67ffc83

def z1267 : W := mkw 0x1c00f6db6d020100 0x17ffffffff8e0100

def z1268 : W := mkw 0x0a20bc0bc04b81c0 0x191ffc03c07f81e0

def z1269 : W := mkw 0xe3fc092492f156b7 0xe8000000007153ff

def z1270 : W := mkw 0x0040200e00120300 0x188fe40e407e8360

def z1271 : W := mkw 0x1c00f6db6d088040 0x07feffffff808060

def z1272 : W := mkw 0x41f8012492305292 0x67f61b6db6005293

def z1273 : W := mkw 0xa004000000800425 0xfffa07f27f81ffff

def z1274 : W := mkw 0xa004000000800425 0xfff61b6db601ffff

def z1275 : W := mkw 0x02009c0000498000 0x185ffc10007f9c00

def z1276 : W := mkw 0x05d063ae38367318 0x9aefe3ee387e731c

def z1277 : W := mkw 0x1380dff0006df800 0x1afffff2087ffc00

def z1278 : W := mkw 0x0a60bc0fc05b83c0 0x19fffc9fc07f83e0

def z1279 : W := mkw 0x1c00f6db6d000000 0x1ffeffffff806000

def z1280 : W := mkw 0x1380dff0006df800 0xfffffff2087fff9f

def z1281 : W := mkw 0x43f8092492715292 0x67f61b6db6700293

def z1282 : W := mkw 0xb59443f038a47c3d 0xe66003f039807c1f

def z1283 : W := mkw 0xa004000000800425 0xfd5804924981ffff

def z1284 : W := mkw 0xeaac9c21c2c994e7 0x65501c71c7819ce3

def z1285 : W := mkw 0x0060200e801203c0 0x188fe00e007e03e0

def z1286 : W := mkw 0x1b80dff1406df800 0x197ffff1c07ffc00

def z1287 : W := mkw 0x0a60bc0fc05b83c0 0x188ffc0fc07e8360

def z1288 : W := mkw 0x1790dff0386df818 0x9afffff2387fff1c

def z1289 : W := mkw 0x43f80924927ffbd2 0x7ff71b6db67ffff3

def z1290 : W := mkw 0x0550638e3d366318 0x9eafe38e3ffe631c

def z1291 : W := mkw 0x1380dff0006df800 0x106dfff0007efc00

def z1292 : W := mkw 0x0550638e38366318 0x9a25e38c387e631c

def z1293 : W := mkw 0x0e60bc0fed5b83c0 0x199ffc0ff67f83e0

def z1294 : W := mkw 0x0040200e00120300 0x198fe00e407e03e0

def z1295 : W := mkw 0x1c0062db6d000000 0x07f61bffff800000

def z1296 : W := mkw 0x15d063fe38367b18 0x9aafe3ee387e631c

def z1297 : W := mkw 0x43f8092492715292 0x60041b6db6705013

def z1298 : W := mkw 0x155063de3d366318 0x9aafe3ee3e7e631c

def z1299 : W := mkw 0x0500638a28266108 0x9aafe38e387e610c

def z1300 : W := mkw 0x0500638a28246000 0x9aafe38e387e631c

def z1301 : W := mkw 0x0a60bc0fc05b83c0 0x0005f80d807e03e0

def z1302 : W := mkw 0x55d863fe3f36731a 0xfeefe3fe3ffe731f

def z1303 : W := mkw 0x0040200e00162308 0x988fe00e007e230c

def z1304 : W := mkw 0x1c00f6db6d062108 0x07ffffffff8e0000

def z1305 : W := mkw 0x1380dff0006df800 0x187ffff0007fffe0

def z1306 : W := mkw 0x0550638e38366318 0x9eefe3ee3e7e631c

def z1307 : W := mkw 0x1c00b45b6d000000 0x07f61f7fff800000

def z1308 : W := mkw 0x1c00f6db6d000000 0x057efffdf7800000

def z1309 : W := mkw 0x0550638e38366318 0x9aafe78e787ee37c

def z1310 : W := mkw 0x02609c04805b83c0 0x1809e400007f83e0

def z1311 : W := mkw 0x0a60bc0fc05b83c0 0x1f9ffc0ff67f83e0

def z1312 : W := mkw 0xa2049c0000c98425 0x65501c1041819ce3

def z1313 : W := mkw 0x1380dff0006df800 0x181fff60007ffc00

def z1314 : W := mkw 0xa004000000800425 0xfffe079e7981ffff

def z1315 : W := mkw 0x1a60bc5fc55b83c0 0x1ffffcffcfff83e0

def z1316 : W := mkw 0x018043a000247800 0x182fe380007e7c00

def z1317 : W := mkw 0x155063de3d366318 0x9fffe7fe7ffe631c

def z1318 : W := mkw 0x43f8092492715292 0x7ffe1b6fb6715393

def z1319 : W := mkw 0x5388dff0026df802 0x7c7ffff0067ffc03

def z1320 : W := mkw 0x4af8bc2fd25b93d2 0x7fdffc6ff67f93f3

def z1321 : W := mkw 0x43f8092492715292 0x68761b6db6715293

def z1322 : W := mkw 0x0550638e38366318 0x8205e30c387e001c

def z1323 : W := mkw 0x1c00f6db6d000000 0x9ffeffffff81e3fc

def z1324 : W := mkw 0x4ae8bc2fc25b93c2 0x799ffc0fc07f93e3

def z1325 : W := mkw 0xba249c51c5c984e5 0x65501c71c7819ce3

def z1326 : W := mkw 0x1380dff0006df800 0x007ffff0007f9c00

def z1327 : W := mkw 0x0a60bc0fc05b83c0 0x199ffc9fc9ff83e0

def z1328 : W := mkw 0x0a009c0140498040 0x181ffc00407f8060

def z1329 : W := mkw 0x0550638e38366318 0x9fffe79e79ffe3fc

def z1330 : W := mkw 0x0550638e38366318 0x9aaffbefbe7e631c

def z1331 : W := mkw 0x53a8dff0826df882 0x787ffff0007ffc83

def z1332 : W := mkw 0x0040200e00120300 0x988fe08e087e230c

def z1333 : W := mkw 0x41d8012412305212 0x6ff61b6db6705213

def z1334 : W := mkw 0x0000000000000000 0x07f61bfdbf800000

def z1335 : W := mkw 0x43f8092492715292 0x7ffffb6db67f5293

def z1336 : W := mkw 0x43f8092492715292 0x67f01b6db6015293

def z1337 : W := mkw 0x0a60bc0fc05b83c0 0x1ddffc1fc1ff83e0

def z1338 : W := mkw 0x0550638e38366318 0x9a89e08e387e631c

def z1339 : W := mkw 0x1ba0dff1c06df8c0 0x01701ff1c001fce0

def z1340 : W := mkw 0x5398dff0126df812 0x7ffffff0367ffe93

def z1341 : W := mkw 0xa454200e3892073d 0xe680000e3980031f

def z1342 : W := mkw 0x1a60bc5fc55b83c0 0x199ffc1fc1ff83e0

def z1343 : W := mkw 0x02009c00004b8140 0x181ffc00007f8160

def z1344 : W := mkw 0x4578638eba36639a 0x9aafe38fbe7e631c

def z1345 : W := mkw 0x0d70638ffd3663d8 0x9fafe38ffffe63fc

def z1346 : W := mkw 0x4078000492100292 0x67841b6db6000293

def z1347 : W := mkw 0x1180d7f0002cf800 0x186fe7f0007efc00

def z1348 : W := mkw 0x1c00f6db6d000000 0x06eefbffbf800000

def z1349 : W := mkw 0x0440628e28162308 0x9aafe08e087e631c

def z1350 : W := mkw 0x0a60bc0fc05b83c0 0x181ffc02407f83e0

def z1351 : W := mkw 0x0550638e38366318 0x988fe30e307e631c

def z1352 : W := mkw 0x1800b45b45000000 0x07feff7ff7800000

def z1353 : W := mkw 0xa004000000800425 0xfffe1ff24981ffff

def z1354 : W := mkw 0x0a60bc0fc05b83c0 0x7ffffc9fc07ffff3

def z1355 : W := mkw 0x0a60bc0fc05b83c0 0x0005f80d807f80e0

def z1356 : W := mkw 0x0a60bc0fc05b83c0 0x7ddffc0fc07f93e3

def z1357 : W := mkw 0x1c00f6db6d000000 0x17feffffff80ac00

def z1358 : W := mkw 0x1790dff0386df818 0x82701ff03801fc1c

def z1359 : W := mkw 0x0a209c01c04980c0 0x199ffc03c07f83e0

def z1360 : W := mkw 0x0860200fc01203c0 0x19fa049fc001ffe0

def z1361 : W := mkw 0x1c00f6db6d000000 0x67feffffff805013

def z1362 : W := mkw 0x0a60bc0fc05b83c0 0x1801e000007f83e0

def z1363 : W := mkw 0x0380092000615000 0x6ff61b6db6715293

def z1364 : W := mkw 0x1380dff0006df800 0x185fff70007f9c00

def z1365 : W := mkw 0x0150638e10366318 0x98afe38e007e631c

def z1366 : W := mkw 0x05d063ae38367b18 0x9aafe38e387e7f1c

def z1367 : W := mkw 0x0450628e38162318 0x9a8fe08e387e231c

def z1368 : W := mkw 0x1280def0004db800 0x185ffcf0007fbc00

def z1369 : W := mkw 0x1c00f6db6d000000 0x0ffeffffff804210

def z1370 : W := mkw 0x03804ba0006df800 0x187fe790007ffc00

def z1371 : W := mkw 0x43f8092492715292 0x6e761b6db6715013

def z1372 : W := mkw 0x0500638a28266108 0x900de382087e210c

def z1373 : W := mkw 0x1c00f6db6d088000 0x17ffffffff8e8000

def z1374 : W := mkw 0x1a60bc5fc05b83c0 0x19dffc7fc07f83e0

def z1375 : W := mkw 0x0550638e38366318 0x9eefe39e39fe631c

def z1376 : W := mkw 0x13804bf0006df800 0x186fe3f0007ffc00

def z1377 : W := mkw 0x0550438438366318 0x9a2fe380387e631c

def z1378 : W := mkw 0xac74200ff89207fd 0xe780000ff98003ff

def z1379 : W := mkw 0x0a60bc0fc05b83c0 0x0005fc0dc07e8060

def z1380 : W := mkw 0x1380dff0006df800 0x1859fcf0007ffc00

def z1381 : W := mkw 0x0260280e805b83c0 0x199fe40e407f83e0

def z1382 : W := mkw 0x15d063fe3d367b18 0x9eefe3fe3ffe7f1c

def z1383 : W := mkw 0x0a00bc0b404b8140 0x100dfc02407e8160

def z1384 : W := mkw 0x0a60bc0fc05b83c0 0x999ffc0fc07fe3fc

def z1385 : W := mkw 0x0a60bc0fc05b83c0 0x199fff6ff67f83e0

def z1386 : W := mkw 0xaa249c01c0c984e5 0x61101c01c0019ce3

def z1387 : W := mkw 0x43f8092492715292 0x6ff61b6ff67153f3

def z1388 : W := mkw 0x4ae8bc2fc25b93c2 0x7ffffc6fc67fd3f3

def z1389 : W := mkw 0x43f8092492715292 0x6ff61f6df671d2f3

def z1390 : W := mkw 0x1ba0dff1c06df8c0 0x19fffff3c07fffe0

def z1391 : W := mkw 0x0450200e38120318 0x9aafe08e387e631c

def z1392 : W := mkw 0x02609c04805b83c0 0x199ffc0d807f83e0

def z1393 : W := mkw 0x0a60bc0fc05b83c0 0x19dffc1fc07f9fe0

def z1394 : W := mkw 0x1ba0dff1c06df8c0 0x187ffff1807ffc00

def z1395 : W := mkw 0x0550638e38366318 0x9affe38e387f731c

def z1396 : W := mkw 0x1c00f6db6d000000 0x07f6ff7df7800000

def z1397 : W := mkw 0x0840b40f401a8340 0x199fe40e407f83e0

def z1398 : W := mkw 0xa004000000800425 0x97fe1fffff80ad6c

def z1399 : W := mkw 0x43f8092492715292 0x65041b6db6700083

def z1400 : W := mkw 0x1780dff02d6df800 0x1ffffff27ffffc00

def z1401 : W := mkw 0x0550638e38366318 0x9fafe38e79fe631c

def z1402 : W := mkw 0x4d78638fff36639a 0xffafe38ffffe639f

def z1403 : W := mkw 0x0a00bc0b40498000 0x199ffc0fc07f83e0

def z1404 : W := mkw 0x1c00f6db6d000000 0x67feffffff811083

def z1405 : W := mkw 0x0550638e38366318 0x9afffbee387e631c

def z1406 : W := mkw 0x0a60bc0fc05b83c0 0x19fffc0fc07fd3e0

def z1407 : W := mkw 0x1c00f6db6d000000 0x6ffae49249815293

def z1408 : W := mkw 0x118043f000247800 0x0065e3f0007e7c00

def z1409 : W := mkw 0x110043d000246800 0x182fe390007e6c00

def z1410 : W := mkw 0x0570638eb83663d8 0x9aafe38e387e63fc

def z1411 : W := mkw 0x1380dff0006df800 0x0877fbf0007f7c00

def z1412 : W := mkw 0x1800945145000000 0x07fe1fffff800000

def z1413 : W := mkw 0x1c00f6db6d062108 0x9fffffffff8e631c

def z1414 : W := mkw 0xa2049c0000c98425 0xfe7ffc9009fffc1f

def z1415 : W := mkw 0x0550638e38366318 0x9bafe38e787e63fc

def z1416 : W := mkw 0x1c00f6db6d000000 0x0ffeffffff810280

def z1417 : W := mkw 0x1200ded0004da800 0x187ffc90007ffc00

def z1418 : W := mkw 0x0550638e38366318 0x9005e30c307e210c

def z1419 : W := mkw 0xa004000000800425 0xff8804924981ffff

def z1420 : W := mkw 0x1c00f6db6d000000 0x067efffdbf800000

def z1421 : W := mkw 0x43f8092492715292 0x67741b6db6715093

def z1422 : W := mkw 0x0300df80006de000 0x187fff90007ffc00

def z1423 : W := mkw 0x43f80924927dfa92 0x6ff71b6db67f5293

def z1424 : W := mkw 0x1380dff0006df800 0x181ffff0007fac00

def z1425 : W := mkw 0x13809d70006df800 0x185ffc70007ffc00

def z1426 : W := mkw 0x43f8092492715292 0xeff61bedbe71729f

def z1427 : W := mkw 0x0a60bc0fc05b83c0 0x1bbffc0fc07fc3f0

def z1428 : W := mkw 0x0550638e38366318 0x8005e30c307e031c

def z1429 : W := mkw 0x1380dff0006df800 0x1877fb60007ffc00

def z1430 : W := mkw 0x0860b40fc01a83c0 0x198fe40fc07e83e0

def z1431 : W := mkw 0x1c00f6db6d042000 0x17ffffffff8e2000

def z1432 : W := mkw 0x13804bf000657800 0x187ffbf0007f7c00

def z1433 : W := mkw 0x1380dff0006df800 0x0005fb60007f9c00

def z1434 : W := mkw 0x1380dff0006df800 0x19fffffd807ffc00

def z1435 : W := mkw 0x4d78638ffa3663da 0xffafe38ffe7e63ff

def z1436 : W := mkw 0x0a60bc0fc05b83c0 0x019ffc0fc07e03e0

def z1437 : W := mkw 0x0550210e38324318 0x9aafe30e387e431c

def z1438 : W := mkw 0x1380dff0006df800 0x187be490007ffc00

def z1439 : W := mkw 0x1a60bc5fc05b8bc0 0x199ffc1fc07f8fe0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkA : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z1,z2,z3,z4,z5,z6]),(1,[z1,z2,z7,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z8,z6])],[(0,[z9,z0,z1,z2,z4,z5,z6]),(0,[z0,z10,z1,z11,z4,z5,z6]),(0,[z0,z12,z2,z4,z13,z5,z6]),(0,[z0,z1,z14,z2,z4,z15,z6])],[(0,[z0,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z16,z6]),(1,[z17,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z18,z5,z6,z19]),(0,[z0,z1,z2,z4,z5,z6,z20])],[(0,[z0,z1,z2,z4,z21,z5,z6])],[(0,[z0,z1,z2,z4,z22,z5,z6]),(0,[z23,z1,z2,z4,z5,z6,z24]),(0,[z0,z1,z25,z2,z4,z5,z6]),(0,[z26,z0,z2,z4,z5,z27,z6]),(0,[z28,z0,z1,z4,z5,z15,z6])],[(1,[z29,z30,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z31]),(0,[z0,z1,z32,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z33,z6])],[(0,[z34,z0,z1,z2,z4,z5,z6]),(0,[z35,z0,z1,z2,z4,z5,z6]),(1,[z36,z1,z2,z4,z5,z6]),(0,[z0,z37,z1,z2,z4,z5,z6]),(0,[z38,z0,z1,z2,z4,z6,z39])],[(0,[z40,z0,z1,z2,z4,z5,z6]),(0,[z26,z0,z2,z4,z5,z41,z6]),(0,[z42,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z4,z5,z6,z43,z44]),(0,[z0,z1,z2,z4,z5,z6,z45])]],
   [[(0,[z46,z0,z1,z2,z4,z5,z6]),(0,[z47,z0,z1,z2,z4,z5,z6]),(0,[z48,z0,z1,z2,z4,z5,z6]),(0,[z49,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z50,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z51,z52])],[(0,[z0,z1,z2,z4,z5,z53,z6]),(0,[z23,z1,z2,z4,z54,z5,z6]),(0,[z55,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z56])],[(0,[z57,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z58,z5,z6]),(0,[z0,z1,z2,z59,z4,z5,z6]),(0,[z0,z1,z60,z2,z4,z5,z6]),(0,[z0,z1,z2,z61,z4,z5,z19])],[(0,[z0,z1,z2,z4,z62,z5,z6]),(0,[z63,z0,z1,z2,z4,z5,z6]),(0,[z0,z2,z4,z64,z5,z65,z6]),(0,[z0,z1,z2,z4,z66,z5,z6]),(1,[z67,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z68,z4,z5,z6]),(0,[z38,z0,z1,z2,z4,z69,z6])],[(0,[z70,z29,z0,z2,z4,z5,z6]),(0,[z71,z1,z30,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z72,z5,z6]),(0,[z0,z1,z2,z4,z5,z73,z6]),(0,[z26,z0,z1,z4,z5,z15,z6]),(0,[z0,z1,z74,z2,z4,z5,z6]),(0,[z75,z76,z1,z2,z4,z5,z6]),(0,[z77,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z52,z6])],[(0,[z78,z0,z12,z2,z4,z5,z6]),(0,[z79,z0,z1,z2,z54,z5,z6]),(0,[z1,z2,z4,z64,z5,z80,z6]),(0,[z81,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z82]),(0,[z0,z1,z83,z2,z4,z5,z84])],[(0,[z85,z86,z1,z2,z4,z5,z6]),(0,[z0,z1,z87,z2,z4,z5,z6]),(0,[z26,z0,z1,z14,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z88]),(0,[z89,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z90]),(0,[z75,z0,z1,z2,z4,z5,z91]),(0,[z0,z1,z92,z2,z4,z5,z6])],[(0,[z0,z1,z2,z93,z4,z5,z6]),(0,[z26,z0,z2,z94,z4,z5,z6])]],
   [[(0,[z86,z1,z2,z95,z4,z5,z6]),(0,[z79,z71,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z96]),(0,[z0,z1,z11,z4,z5,z6,z20]),(0,[z0,z1,z2,z18,z61,z5,z6]),(0,[z0,z1,z2,z4,z97,z5,z6]),(0,[z0,z1,z2,z4,z5,z98,z6])],[(0,[z99,z0,z1,z2,z4,z5,z6]),(0,[z1,z2,z95,z4,z5,z6,z24]),(0,[z0,z1,z2,z4,z100,z5,z6]),(0,[z0,z1,z2,z4,z5,z101,z6])],[(0,[z29,z0,z2,z4,z5,z27,z6]),(0,[z102,z0,z1,z2,z4,z5,z6]),(0,[z103,z0,z10,z1,z4,z5,z6]),(0,[z0,z104,z1,z2,z4,z5,z6]),(0,[z0,z105,z2,z4,z5,z27,z6]),(0,[z75,z0,z1,z106,z4,z5,z6]),(0,[z107,z0,z1,z2,z4,z5,z6])],[(0,[z108,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z64,z5,z6]),(0,[z0,z109,z1,z2,z4,z5,z6]),(0,[z110,z0,z1,z2,z4,z5,z6]),(1,[z111,z0,z1,z2,z4,z6])],[(0,[z0,z1,z1,z2,z4,z5,z6]),(0,[z0,z1,z94,z4,z5,z6,z20]),(0,[z0,z1,z2,z13,z112,z5,z6]),(0,[z0,z1,z113,z4,z114,z5,z6])],[(0,[z29,z0,z2,z4,z5,z41,z6]),(0,[z79,z1,z2,z115,z4,z5,z6]),(1,[z0,z1,z116,z4,z5,z6]),(0,[z0,z2,z4,z5,z6,z117,z24]),(0,[z40,z0,z1,z4,z5,z6,z24]),(0,[z0,z105,z2,z4,z5,z41,z6]),(0,[z118,z0,z1,z2,z4,z5,z19]),(0,[z119,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z120,z4,z5,z6])],[(0,[z0,z1,z2,z121,z4,z5,z6]),(0,[z122,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z123,z6]),(0,[z1,z2,z4,z124,z5,z125,z6])],[(0,[z0,z126,z1,z127,z4,z5,z6]),(1,[z128,z0,z2,z4,z5,z6]),(0,[z0,z1,z129,z4,z64,z5,z6]),(1,[z0,z1,z2,z4,z130,z6])]],
   [[(0,[z0,z131,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z7,z4,z5,z6]),(0,[z0,z12,z2,z4,z5,z6,z44]),(1,[z132,z1,z2,z4,z5,z6]),(0,[z0,z1,z4,z5,z15,z6,z20]),(0,[z118,z133,z1,z2,z4,z5,z6]),(1,[z0,z1,z2,z4,z134,z6])],[(0,[z0,z1,z2,z4,z5,z135,z6]),(1,[z0,z2,z3,z4,z5,z6]),(0,[z0,z1,z136,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z13,z5,z6]),(0,[z0,z1,z113,z2,z114,z5,z6]),(0,[z0,z1,z83,z4,z114,z5,z6]),(0,[z137,z0,z1,z2,z4,z5,z6]),(1,[z0,z1,z83,z4,z5,z84]),(0,[z0,z138,z1,z2,z4,z5,z6])],[(0,[z86,z23,z1,z2,z4,z5,z6]),(0,[z0,z12,z2,z4,z139,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z140]),(0,[z141,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z15,z6]),(0,[z118,z0,z1,z142,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z143])],[(0,[z0,z126,z1,z144,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z145])],[(0,[z146,z1,z2,z4,z54,z5,z6]),(0,[z0,z10,z105,z2,z4,z5,z6])],[(0,[z0,z1,z147,z2,z4,z5,z6]),(0,[z79,z0,z1,z2,z4,z148,z6]),(0,[z0,z1,z2,z4,z64,z6,z39]),(0,[z0,z149,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z150,z6]),(0,[z0,z1,z2,z4,z69,z5,z51])],[(0,[z0,z30,z2,z4,z5,z6,z44]),(0,[z151,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z152]),(0,[z0,z1,z2,z153,z4,z154,z6]),(0,[z0,z1,z2,z4,z155,z5,z6]),(0,[z156,z0,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z6,z157]),(0,[z78,z1,z2,z4,z5,z6,z24]),(0,[z1,z158,z2,z4,z5,z80,z6]),(0,[z0,z1,z2,z4,z5,z159,z6]),(0,[z160,z0,z1,z2,z4,z5,z6]),(0,[z70,z0,z1,z2,z4,z5,z44]),(0,[z38,z0,z1,z2,z153,z4,z6]),(0,[z0,z1,z161,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z162,z6])]],
   [[(0,[z0,z1,z2,z54,z112,z5,z6]),(0,[z163,z0,z1,z2,z4,z5,z6]),(0,[z164,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z165,z2,z4,z5,z6])],[(0,[z0,z1,z166,z2,z4,z5,z6]),(0,[z0,z2,z4,z13,z5,z6,z44]),(0,[z167,z0,z2,z4,z5,z6,z44]),(0,[z132,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z153,z4,z124,z6]),(0,[z168,z0,z1,z2,z4,z5,z6]),(0,[z169,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z170,z4,z5,z6])],[(0,[z0,z1,z2,z171,z4,z5,z6]),(0,[z1,z2,z4,z54,z5,z80,z6]),(0,[z0,z1,z2,z4,z5,z172,z6]),(0,[z85,z0,z1,z2,z4,z5,z6]),(0,[z173,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z69,z51,z6])],[(0,[z86,z174,z1,z2,z4,z5,z6]),(0,[z0,z1,z175,z2,z4,z5,z6]),(0,[z176,z0,z1,z2,z4,z5,z6]),(0,[z177,z0,z1,z2,z4,z5,z6]),(0,[z178,z0,z12,z2,z4,z5,z6]),(0,[z0,z1,z2,z179,z4,z5,z6]),(0,[z103,z0,z1,z2,z4,z180,z6])],[(0,[z181,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z182,z6]),(0,[z0,z1,z2,z183,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z184,z6]),(0,[z0,z1,z2,z185,z4,z5,z6]),(0,[z1,z186,z187,z2,z4,z5,z6]),(0,[z0,z1,z186,z2,z5,z6,z19]),(0,[z188,z0,z1,z2,z4,z5,z6]),(0,[z38,z0,z1,z120,z4,z5,z6])],[(0,[z189,z0,z1,z2,z4,z5,z6]),(0,[z118,z0,z37,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z190,z6]),(0,[z0,z1,z191,z2,z4,z5,z6]),(0,[z192,z0,z1,z2,z4,z5,z6])],[(0,[z193,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z194]),(1,[z1,z2,z4,z5,z6,z195]),(1,[z196,z1,z2,z4,z5,z6])]],
   [[(0,[z0,z1,z2,z4,z5,z197,z6]),(0,[z198,z0,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z199,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z200]),(0,[z71,z1,z2,z4,z5,z80,z6]),(0,[z0,z201,z1,z2,z4,z5,z6]),(0,[z28,z0,z1,z2,z4,z15,z6])],[(0,[z202,z0,z1,z2,z4,z5,z6]),(0,[z167,z0,z1,z2,z18,z5,z6]),(0,[z203,z0,z1,z2,z4,z5,z6]),(1,[z0,z1,z204,z4,z5,z6]),(0,[z0,z1,z2,z4,z124,z69,z6])],[(0,[z0,z126,z11,z2,z4,z5,z6]),(0,[z0,z1,z2,z205,z4,z5,z6]),(0,[z0,z1,z2,z206,z4,z5,z6]),(0,[z0,z1,z14,z4,z114,z5,z6]),(0,[z0,z207,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z208,z6])],[(0,[z126,z1,z30,z2,z4,z5,z6]),(0,[z79,z146,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z209,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z210]),(0,[z0,z1,z2,z4,z211,z5,z6])],[(1,[z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z117]),(0,[z212,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z213,z5,z6]),(0,[z103,z0,z1,z83,z4,z5,z6])],[(0,[z86,z1,z2,z4,z5,z214,z6]),(0,[z0,z1,z2,z215,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z216,z6]),(0,[z70,z0,z1,z2,z4,z217,z6]),(0,[z218,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z219])],[(0,[z78,z0,z30,z2,z4,z5,z6]),(0,[z0,z1,z220,z2,z4,z5,z6]),(0,[z47,z0,z1,z2,z4,z64,z6]),(0,[z0,z1,z2,z4,z5,z6,z6]),(0,[z17,z0,z1,z2,z4,z5,z6]),(1,[z221,z0,z1,z4,z5,z6])]],
   [[(0,[z29,z1,z2,z95,z4,z5,z6]),(0,[z0,z1,z2,z4,z222,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z44]),(0,[z0,z1,z2,z4,z223,z5,z6]),(0,[z0,z1,z2,z4,z224,z5,z6]),(0,[z0,z1,z2,z225,z4,z5,z6])],[(0,[z0,z1,z226,z2,z4,z5,z6]),(0,[z36,z0,z1,z2,z4,z5,z6]),(0,[z103,z0,z1,z186,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z227,z6]),(0,[z228,z0,z1,z2,z4,z5,z6]),(0,[z229,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z139,z5,z6]),(0,[z0,z1,z2,z230,z4,z5,z6]),(0,[z75,z0,z1,z2,z4,z51,z6])],[(0,[z0,z1,z2,z231,z4,z5,z6]),(0,[z178,z0,z1,z2,z4,z27,z6]),(0,[z0,z1,z2,z232,z4,z5,z6])],[(0,[z85,z29,z1,z2,z4,z5,z6]),(0,[z0,z233,z1,z2,z4,z5,z6]),(0,[z71,z0,z1,z2,z4,z5,z6]),(0,[z234,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z61,z13,z5,z6])],[(0,[z235,z0,z1,z2,z4,z5,z6]),(0,[z236,z0,z1,z2,z4,z5,z6]),(0,[z237,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z238,z4,z5,z6])],[(0,[z0,z1,z2,z239,z4,z5,z6]),(0,[z240,z0,z1,z2,z4,z5,z6])],[(0,[z241,z0,z1,z2,z4,z5,z6]),(0,[z242,z26,z0,z1,z4,z5,z6]),(0,[z0,z1,z83,z94,z4,z5,z6]),(0,[z0,z1,z2,z4,z243,z5,z6]),(0,[z0,z1,z244,z2,z4,z5,z6]),(0,[z242,z188,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z245,z4,z5,z6]),(0,[z246,z1,z2,z4,z5,z6,z20])]],
   [[(0,[z247,z0,z1,z2,z4,z5,z6]),(1,[z0,z248,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z249]),(0,[z0,z2,z4,z5,z41,z6,z44]),(1,[z103,z0,z1,z186,z5,z6]),(0,[z250,z0,z1,z2,z4,z5,z6])],[],[(0,[z29,z23,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z251,z4,z5,z6]),(0,[z70,z0,z2,z4,z5,z6,z44]),(0,[z0,z1,z2,z4,z5,z6,z252]),(0,[z242,z0,z1,z2,z245,z5,z6])],[(0,[z0,z1,z2,z4,z253,z5,z6]),(1,[z0,z1,z4,z5,z6,z254]),(0,[z0,z1,z255,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z256,z6]),(0,[z0,z1,z2,z18,z112,z5,z6]),(0,[z0,z1,z4,z114,z5,z6,z20]),(1,[z0,z1,z257,z4,z5,z6]),(1,[z75,z0,z1,z2,z154,z6])],[(0,[z174,z0,z1,z4,z5,z15,z6]),(0,[z0,z1,z2,z4,z139,z6,z39]),(0,[z0,z1,z2,z5,z52,z6,z19])],[(0,[z0,z158,z2,z3,z4,z5,z6]),(0,[z85,z71,z1,z2,z4,z5,z6]),(1,[z0,z1,z2,z4,z217,z6]),(0,[z0,z1,z2,z4,z5,z258,z6]),(0,[z0,z259,z2,z4,z124,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z260]),(0,[z0,z1,z2,z4,z261,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z262])],[(0,[z0,z1,z2,z144,z4,z5,z6]),(0,[z174,z0,z1,z14,z4,z5,z6]),(0,[z0,z1,z115,z116,z4,z5,z6]),(0,[z70,z0,z1,z2,z263,z5,z6]),(0,[z0,z264,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z265,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z51,z6])],[(0,[z174,z1,z2,z4,z5,z6,z24]),(1,[z0,z10,z11,z4,z5,z6]),(0,[z242,z0,z1,z2,z4,z5,z20])]],
   [[(0,[z0,z1,z2,z266,z4,z5,z6]),(1,[z0,z1,z4,z5,z8,z6]),(0,[z0,z1,z186,z113,z2,z5,z6]),(0,[z0,z1,z2,z267,z4,z5,z6]),(0,[z0,z1,z2,z5,z154,z6,z19]),(1,[z0,z1,z2,z4,z6,z268])],[(0,[z0,z269,z158,z2,z4,z5,z6]),(0,[z0,z1,z270,z2,z4,z5,z6]),(1,[z0,z1,z4,z5,z271,z6]),(0,[z0,z272,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z139,z69,z6]),(0,[z0,z1,z2,z4,z5,z6,z273]),(0,[z0,z1,z2,z4,z69,z15,z6])],[(1,[z0,z1,z2,z4,z274,z6]),(0,[z118,z0,z1,z170,z4,z5,z6])],[(1,[z78,z126,z2,z4,z5,z6]),(0,[z0,z1,z2,z275,z4,z5,z6]),(0,[z0,z104,z1,z2,z13,z5,z6]),(0,[z276,z0,z1,z2,z4,z5,z6]),(0,[z277,z0,z1,z2,z4,z5,z6])],[(0,[z278,z0,z1,z2,z4,z5,z6]),(0,[z242,z86,z0,z1,z4,z5,z6]),(0,[z0,z1,z279,z2,z4,z5,z6]),(0,[z0,z248,z2,z4,z64,z5,z6]),(0,[z85,z0,z1,z93,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z280]),(0,[z0,z1,z2,z4,z5,z281,z6])],[(0,[z0,z1,z127,z2,z4,z5,z6]),(0,[z86,z1,z2,z4,z54,z5,z6]),(0,[z146,z0,z1,z2,z115,z5,z6]),(0,[z0,z248,z1,z2,z4,z5,z6]),(0,[z0,z1,z4,z64,z5,z271,z6]),(0,[z1,z2,z4,z5,z214,z6,z24]),(1,[z0,z1,z282,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z283,z6]),(0,[z0,z1,z2,z4,z5,z284,z6]),(0,[z0,z1,z2,z4,z5,z51,z19])],[(0,[z285,z0,z1,z2,z4,z5,z6]),(1,[z0,z2,z4,z5,z6,z117]),(0,[z0,z286,z1,z2,z4,z5,z6]),(0,[z75,z287,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z6,z288]),(0,[z0,z1,z2,z115,z61,z5,z6]),(1,[z0,z1,z2,z153,z112,z6]),(0,[z118,z0,z289,z2,z4,z5,z6])]],
   [[(0,[z290,z0,z1,z2,z4,z5,z6]),(0,[z0,z291,z1,z2,z4,z5,z6]),(0,[z167,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z292,z5,z6])],[(0,[z126,z1,z2,z4,z5,z80,z6]),(0,[z86,z0,z1,z4,z114,z5,z6])],[(1,[z0,z1,z2,z4,z293,z6]),(0,[z294,z0,z1,z2,z4,z5,z6]),(1,[z0,z295,z2,z4,z5,z6])],[(0,[z0,z2,z18,z4,z13,z5,z6]),(0,[z0,z1,z2,z4,z5,z296,z6])],[(0,[z297,z0,z1,z2,z4,z5,z6]),(0,[z103,z0,z1,z4,z5,z6,z20])],[(1,[z0,z1,z2,z298,z5,z6]),(0,[z1,z11,z2,z7,z4,z5,z6]),(1,[z0,z1,z2,z263,z5,z6]),(0,[z0,z1,z299,z2,z4,z5,z6])],[(0,[z29,z1,z2,z4,z5,z214,z6]),(0,[z23,z0,z1,z2,z4,z5,z6]),(0,[z300,z0,z1,z2,z4,z5,z6]),(1,[z38,z0,z1,z2,z4,z39])],[(0,[z78,z0,z126,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z301]),(1,[z0,z1,z93,z4,z5,z6]),(0,[z85,z0,z1,z2,z4,z302,z6]),(0,[z75,z0,z303,z2,z4,z5,z6]),(0,[z0,z133,z1,z2,z4,z5,z6])]],
   [[(0,[z29,z167,z0,z2,z4,z5,z6]),(0,[z304,z0,z1,z2,z4,z5,z6]),(0,[z0,z305,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z306,z6]),(0,[z0,z1,z2,z4,z5,z307,z6]),(0,[z0,z1,z2,z4,z308,z5,z6]),(0,[z0,z1,z18,z282,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z43]),(0,[z309,z0,z1,z2,z4,z5,z6])],[(0,[z174,z126,z1,z2,z4,z5,z6]),(0,[z0,z1,z310,z2,z4,z5,z6]),(0,[z0,z311,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z80,z6,z39]),(0,[z0,z1,z2,z4,z5,z6,z312]),(0,[z28,z0,z1,z2,z4,z5,z6]),(0,[z75,z0,z1,z2,z4,z15,z6])],[(0,[z126,z1,z2,z4,z54,z5,z6]),(0,[z313,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z186,z4,z114,z5,z6]),(0,[z75,z0,z1,z2,z4,z5,z314]),(0,[z315,z0,z1,z2,z4,z5,z6])],[(0,[z0,z1,z4,z114,z5,z15,z6]),(0,[z0,z1,z2,z4,z316,z5,z6])],[(0,[z167,z78,z0,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z317,z5,z6]),(1,[z0,z12,z2,z4,z139,z6])],[(1,[z0,z1,z2,z4,z148,z6]),(0,[z47,z23,z1,z2,z4,z5,z6]),(0,[z318,z0,z1,z2,z4,z5,z6]),(1,[z319,z1,z2,z4,z5,z6]),(0,[z0,z1,z113,z2,z4,z5,z6]),(0,[z0,z1,z83,z4,z5,z84,z6]),(0,[z320,z0,z1,z2,z4,z5,z6]),(1,[z0,z1,z120,z4,z5,z6])],[(0,[z0,z1,z321,z2,z4,z5,z6]),(0,[z0,z322,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z69,z112,z6]),(1,[z323,z0,z1,z2,z5,z6])],[(0,[z0,z1,z2,z153,z4,z64,z6]),(0,[z0,z1,z2,z4,z5,z324,z6]),(0,[z0,z1,z2,z4,z5,z6,z325]),(0,[z0,z1,z187,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z326,z5,z6]),(0,[z0,z1,z2,z4,z5,z327,z6])]],
   [[(0,[z0,z1,z2,z4,z5,z6,z328]),(0,[z0,z1,z329,z2,z4,z5,z6]),(0,[z330,z0,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z331,z6])],[(0,[z0,z1,z332,z2,z4,z5,z6]),(1,[z0,z1,z2,z4,z302,z6]),(1,[z178,z0,z2,z4,z27,z6]),(0,[z0,z1,z83,z2,z4,z5,z6])],[(0,[z0,z1,z2,z333,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z334,z6]),(0,[z17,z1,z2,z18,z4,z5,z6]),(0,[z75,z0,z1,z2,z18,z5,z6]),(0,[z335,z0,z1,z2,z4,z5,z6])],[(0,[z336,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z337]),(1,[z0,z1,z2,z4,z180,z6]),(0,[z0,z1,z2,z4,z5,z338,z6]),(1,[z169,z1,z2,z4,z5,z6]),(0,[z38,z0,z1,z2,z4,z5,z39])],[(1,[z0,z339,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z340,z6]),(0,[z167,z0,z1,z2,z4,z274,z6]),(0,[z0,z1,z2,z4,z5,z341,z6]),(0,[z0,z1,z14,z2,z4,z124,z6]),(1,[z242,z0,z1,z4,z5,z20])],[(0,[z342,z0,z1,z2,z4,z5,z6]),(0,[z174,z1,z158,z2,z4,z5,z6]),(0,[z85,z0,z343,z2,z4,z5,z6]),(0,[z0,z10,z11,z2,z4,z5,z6]),(0,[z0,z12,z105,z2,z4,z5,z6]),(0,[z70,z0,z1,z204,z4,z5,z6]),(0,[z0,z1,z2,z4,z124,z5,z6]),(0,[z38,z0,z1,z344,z4,z5,z6])],[(0,[z0,z1,z345,z2,z4,z5,z6]),(1,[z79,z1,z2,z115,z5,z6]),(0,[z0,z1,z2,z153,z4,z80,z6]),(0,[z23,z1,z2,z4,z64,z5,z6]),(0,[z0,z1,z2,z346,z4,z5,z6]),(0,[z242,z0,z347,z2,z4,z5,z6])]],
   [[(0,[z29,z78,z1,z2,z4,z5,z6]),(0,[z29,z0,z2,z94,z4,z5,z6]),(0,[z0,z105,z2,z94,z4,z5,z6]),(0,[z0,z1,z2,z4,z69,z27,z6]),(0,[z348,z0,z1,z2,z4,z5,z6]),(0,[z349,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z350,z6]),(0,[z75,z0,z351,z2,z4,z5,z6])],[(0,[z146,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z352]),(0,[z36,z1,z2,z4,z139,z5,z6]),(0,[z0,z1,z2,z4,z5,z353,z6]),(0,[z70,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z354])],[(0,[z86,z1,z30,z2,z4,z5,z6]),(0,[z26,z0,z30,z2,z4,z5,z6]),(0,[z355,z0,z1,z2,z4,z5,z6]),(0,[z167,z0,z2,z18,z4,z5,z6]),(0,[z221,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z356,z6]),(0,[z242,z0,z1,z2,z4,z5,z84])],[(1,[z0,z1,z166,z4,z5,z6]),(0,[z0,z11,z2,z4,z13,z5,z6])],[(1,[z102,z1,z2,z4,z5,z6]),(0,[z0,z357,z1,z2,z4,z5,z6]),(0,[z103,z0,z1,z4,z5,z15,z6])],[(0,[z0,z1,z2,z4,z358,z5,z6]),(0,[z0,z1,z2,z115,z4,z5,z6]),(0,[z0,z1,z359,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z125,z6]),(1,[z309,z1,z2,z4,z5,z6]),(0,[z242,z0,z1,z2,z4,z360,z6]),(0,[z0,z1,z2,z4,z5,z6,z361])],[(0,[z0,z1,z2,z362,z4,z5,z6]),(0,[z103,z0,z1,z14,z4,z5,z6]),(0,[z363,z0,z1,z2,z4,z5,z6])],[(0,[z86,z0,z1,z94,z4,z5,z6]),(0,[z174,z0,z1,z95,z4,z5,z6]),(0,[z364,z0,z2,z4,z5,z6,z24]),(0,[z167,z0,z105,z2,z4,z5,z6]),(0,[z0,z1,z365,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z366]),(0,[z0,z1,z14,z2,z367,z5,z6])]],
   [[(0,[z86,z0,z1,z95,z4,z5,z6]),(0,[z79,z1,z2,z4,z5,z6,z24]),(0,[z0,z1,z368,z2,z4,z5,z6]),(0,[z85,z0,z1,z2,z4,z5,z24]),(0,[z0,z1,z2,z4,z124,z6,z39])],[(0,[z78,z0,z1,z2,z4,z5,z6]),(1,[z0,z343,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z369,z5,z6]),(0,[z0,z1,z2,z4,z370,z5,z6]),(0,[z309,z1,z2,z4,z124,z5,z6]),(0,[z0,z1,z2,z4,z69,z5,z6])],[(1,[z0,z310,z2,z4,z5,z6]),(0,[z0,z1,z2,z371,z4,z5,z6]),(0,[z372,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z373]),(0,[z374,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z375,z5,z6]),(0,[z0,z2,z4,z5,z6,z376,z20]),(0,[z0,z1,z2,z4,z377,z5,z6])],[(0,[z378,z0,z1,z2,z4,z5,z6]),(1,[z0,z1,z2,z367,z5,z6]),(0,[z38,z0,z1,z2,z238,z5,z6])],[(0,[z0,z12,z1,z2,z379,z5,z6]),(0,[z0,z1,z2,z4,z5,z380,z6]),(0,[z0,z1,z14,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z52,z39])],[(0,[z70,z78,z0,z2,z4,z5,z6]),(0,[z0,z10,z1,z4,z5,z15,z6]),(0,[z0,z2,z4,z13,z5,z27,z6]),(0,[z167,z0,z2,z4,z5,z27,z6]),(0,[z381,z0,z1,z2,z4,z5,z6]),(1,[z0,z1,z2,z4,z382,z6]),(0,[z0,z1,z2,z4,z5,z19,z39]),(0,[z38,z0,z138,z2,z4,z5,z6])],[(0,[z78,z0,z2,z4,z13,z5,z6]),(0,[z23,z0,z1,z2,z298,z5,z6]),(0,[z0,z1,z2,z4,z383,z5,z6]),(0,[z0,z1,z2,z4,z384,z5,z6]),(0,[z385,z0,z1,z2,z4,z5,z6])],[(0,[z0,z10,z1,z14,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z386]),(0,[z70,z0,z1,z2,z4,z5,z41]),(0,[z0,z1,z2,z4,z5,z130,z6]),(0,[z132,z1,z186,z2,z4,z5,z6]),(0,[z0,z1,z387,z2,z4,z5,z6])]],
   [[(0,[z388,z0,z1,z2,z4,z5,z6]),(0,[z0,z105,z30,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z389]),(0,[z75,z0,z1,z2,z4,z27,z6]),(0,[z0,z1,z2,z153,z4,z139,z6]),(0,[z0,z1,z2,z4,z5,z134,z6])],[(0,[z0,z1,z390,z2,z4,z5,z6]),(0,[z85,z0,z1,z2,z391,z5,z6]),(0,[z392,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z18,z4,z5,z6]),(0,[z0,z1,z2,z393,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z394])],[(0,[z0,z1,z2,z115,z112,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z395]),(1,[z167,z0,z2,z18,z5,z6]),(0,[z0,z1,z2,z396,z4,z5,z6])],[(0,[z0,z1,z2,z4,z397,z5,z6]),(0,[z0,z1,z2,z4,z5,z398,z6]),(0,[z399,z0,z1,z2,z4,z5,z6]),(1,[z400,z0,z2,z4,z5,z6]),(0,[z323,z0,z1,z2,z5,z6,z39]),(0,[z0,z1,z2,z4,z5,z401,z6])],[(0,[z0,z402,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z403,z6]),(0,[z23,z0,z1,z2,z4,z64,z6]),(0,[z0,z1,z404,z2,z4,z5,z6]),(0,[z0,z1,z405,z2,z4,z5,z6]),(0,[z0,z1,z186,z2,z61,z5,z6]),(1,[z0,z1,z2,z224,z5,z6])],[(0,[z0,z1,z2,z4,z5,z406,z6])],[(0,[z78,z0,z10,z2,z4,z5,z6]),(0,[z86,z0,z1,z158,z4,z5,z6]),(0,[z70,z0,z1,z60,z4,z5,z6]),(0,[z0,z186,z407,z2,z4,z5,z6])]],
   [[(0,[z0,z1,z2,z408,z4,z5,z6]),(0,[z0,z1,z2,z409,z4,z5,z6])],[(0,[z103,z174,z0,z1,z4,z5,z6]),(0,[z146,z0,z1,z2,z54,z5,z6]),(0,[z0,z410,z1,z2,z4,z5,z6]),(0,[z167,z0,z1,z2,z13,z5,z6]),(0,[z0,z1,z411,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z19])],[(0,[z79,z126,z1,z2,z4,z5,z6]),(0,[z26,z0,z1,z95,z4,z5,z6]),(0,[z47,z0,z1,z2,z4,z80,z6]),(0,[z246,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z412,z5,z6]),(1,[z133,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z413,z6]),(1,[z399,z0,z2,z4,z5,z6]),(0,[z0,z1,z106,z2,z4,z5,z6]),(1,[z118,z0,z1,z2,z5,z19])],[(0,[z0,z1,z2,z4,z414,z5,z6]),(1,[z0,z1,z2,z391,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z415]),(0,[z0,z1,z2,z4,z5,z27,z6]),(1,[z0,z1,z142,z4,z5,z6])],[(0,[z0,z1,z416,z2,z4,z5,z6]),(0,[z0,z417,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z418,z5,z6]),(0,[z242,z0,z1,z2,z419,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z376]),(1,[z76,z1,z2,z4,z5,z6]),(0,[z75,z38,z0,z1,z2,z4,z6])],[(0,[z70,z0,z1,z2,z4,z293,z6]),(0,[z0,z1,z2,z4,z420,z5,z6])],[(1,[z0,z1,z421,z4,z5,z6]),(0,[z86,z1,z2,z4,z5,z80,z6]),(0,[z422,z0,z1,z2,z4,z5,z6]),(0,[z178,z0,z1,z2,z4,z5,z6]),(0,[z0,z12,z1,z2,z4,z139,z6]),(0,[z0,z1,z2,z4,z5,z41,z6]),(0,[z0,z1,z2,z423,z4,z5,z6]),(0,[z424,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z4,z124,z5,z15,z6]),(0,[z0,z303,z1,z2,z4,z5,z6]),(1,[z0,z1,z2,z4,z5,z91])]],
   [[(0,[z425,z0,z1,z2,z4,z5,z6]),(0,[z426,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z427,z6]),(0,[z70,z0,z105,z2,z4,z5,z6]),(0,[z75,z0,z1,z2,z114,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z428]),(0,[z0,z1,z2,z112,z5,z154,z6])],[(0,[z0,z1,z2,z4,z429,z5,z6]),(0,[z0,z1,z14,z4,z5,z6,z20])],[(0,[z29,z1,z30,z2,z4,z5,z6]),(0,[z26,z0,z126,z2,z4,z5,z6]),(0,[z128,z0,z1,z2,z4,z5,z6]),(1,[z26,z0,z94,z4,z5,z6]),(0,[z430,z0,z1,z2,z4,z5,z6]),(1,[z1,z187,z2,z4,z5,z6])],[(0,[z0,z1,z2,z431,z4,z5,z6]),(0,[z26,z0,z12,z2,z4,z5,z6]),(0,[z0,z1,z432,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z433,z5,z6]),(0,[z434,z0,z1,z2,z4,z5,z6]),(1,[z0,z1,z106,z4,z5,z6]),(0,[z38,z335,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z435,z6]),(0,[z319,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z114,z5,z6,z19]),(0,[z0,z1,z2,z61,z114,z5,z6]),(0,[z0,z1,z2,z4,z5,z436,z6]),(0,[z0,z1,z2,z4,z5,z6,z437])],[(0,[z0,z1,z2,z4,z5,z438,z6]),(0,[z79,z23,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z5,z6]),(0,[z28,z0,z1,z2,z4,z124,z6])],[(0,[z29,z174,z1,z2,z4,z5,z6]),(1,[z0,z1,z60,z4,z5,z6]),(1,[z246,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z439,z5,z6])],[(0,[z0,z126,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z440,z4,z5,z6]),(0,[z79,z1,z158,z2,z4,z5,z6]),(0,[z85,z0,z1,z2,z4,z5,z214]),(0,[z0,z1,z441,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z442,z6]),(1,[z0,z37,z2,z4,z5,z6]),(0,[z38,z0,z1,z2,z224,z5,z6])]],
   [[(0,[z0,z1,z2,z95,z4,z5,z6]),(0,[z0,z343,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z443,z6]),(0,[z0,z1,z2,z4,z5,z444,z6])],[(0,[z26,z0,z1,z158,z4,z5,z6]),(0,[z0,z1,z445,z2,z4,z5,z6]),(0,[z323,z0,z1,z2,z4,z5,z6])],[(0,[z446,z0,z1,z2,z4,z5,z6]),(0,[z86,z0,z1,z2,z4,z5,z6]),(1,[z229,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z447,z6]),(0,[z0,z1,z2,z448,z4,z5,z6]),(0,[z449,z0,z1,z2,z4,z5,z6]),(0,[z75,z0,z1,z2,z5,z154,z6]),(0,[z0,z1,z2,z61,z4,z5,z52])],[(0,[z450,z0,z1,z2,z4,z5,z6]),(0,[z174,z0,z1,z4,z114,z5,z6]),(1,[z0,z1,z2,z451,z5,z6]),(1,[z276,z0,z1,z4,z5,z6]),(0,[z452,z0,z1,z2,z4,z5,z6]),(0,[z453,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z4,z5,z84,z6,z20]),(0,[z38,z0,z454,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z455,z5,z6]),(0,[z0,z1,z2,z5,z6,z45,z39])],[(0,[z0,z456,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z148,z5,z6]),(0,[z0,z457,z1,z2,z4,z5,z6]),(0,[z0,z1,z458,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z459])],[(0,[z460,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z461,z5,z6]),(0,[z86,z0,z1,z11,z4,z5,z6]),(0,[z0,z339,z1,z2,z4,z5,z6]),(0,[z462,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z61,z5,z154,z6])],[(0,[z79,z0,z1,z2,z4,z159,z6]),(0,[z0,z1,z2,z4,z5,z463,z6]),(0,[z0,z1,z2,z4,z5,z464,z6]),(1,[z0,z1,z344,z4,z5,z6]),(1,[z0,z1,z2,z5,z6,z45]),(0,[z0,z1,z2,z4,z5,z6,z39])]],
   [[(0,[z29,z0,z126,z2,z4,z5,z6]),(0,[z128,z0,z2,z115,z4,z5,z6]),(0,[z0,z1,z2,z465,z4,z5,z6]),(1,[z0,z1,z14,z4,z124,z6]),(1,[z1,z2,z4,z5,z125,z6])],[(0,[z29,z0,z12,z2,z4,z5,z6]),(0,[z1,z30,z2,z4,z5,z6,z24]),(1,[z0,z2,z408,z4,z5,z6]),(0,[z0,z1,z2,z4,z466,z5,z6]),(0,[z0,z1,z2,z4,z5,z467,z6]),(0,[z0,z1,z2,z4,z5,z6,z468])],[(0,[z469,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z470,z6]),(0,[z0,z1,z2,z116,z4,z5,z6]),(0,[z471,z0,z1,z2,z4,z5,z6])],[(0,[z0,z1,z186,z2,z4,z5,z6]),(0,[z118,z0,z1,z2,z4,z472,z6])],[(0,[z0,z1,z158,z2,z4,z5,z6]),(1,[z47,z1,z2,z4,z80,z6])],[(0,[z0,z1,z2,z4,z5,z6,z473]),(0,[z85,z1,z2,z4,z5,z6,z24]),(0,[z0,z1,z2,z4,z5,z217,z6]),(0,[z0,z474,z1,z2,z4,z5,z6]),(0,[z118,z0,z1,z2,z4,z5,z52])],[(0,[z0,z1,z2,z4,z5,z475,z6]),(0,[z476,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z477,z6]),(0,[z0,z2,z4,z124,z5,z478,z6]),(1,[z0,z2,z4,z5,z6,z376])],[(0,[z0,z1,z2,z4,z5,z6,z479]),(0,[z0,z1,z2,z4,z5,z6,z480]),(0,[z0,z1,z2,z481,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z482,z6]),(0,[z0,z1,z2,z4,z5,z6,z483])]],
   [[(0,[z484,z0,z1,z2,z4,z5,z6]),(0,[z0,z10,z1,z95,z4,z5,z6]),(0,[z0,z1,z485,z2,z4,z5,z6]),(0,[z0,z1,z2,z486,z4,z5,z6]),(0,[z0,z487,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z488]),(0,[z0,z1,z2,z4,z5,z6,z268])],[(0,[z489,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z490,z4,z5,z6]),(1,[z491,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z274,z6]),(0,[z0,z1,z492,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z69,z154,z6]),(0,[z0,z1,z2,z4,z5,z6,z493])],[(0,[z0,z1,z494,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z495,z5,z6]),(0,[z0,z1,z496,z2,z4,z5,z6]),(0,[z497,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z498,z2,z4,z5,z6])],[(0,[z499,z0,z1,z2,z4,z5,z6]),(0,[z500,z0,z1,z2,z4,z5,z6]),(0,[z26,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z501,z6]),(1,[z0,z1,z2,z238,z5,z6])],[(0,[z0,z1,z2,z4,z5,z6,z502]),(1,[z0,z1,z2,z379,z5,z6]),(1,[z0,z105,z2,z4,z5,z41])],[(0,[z26,z0,z1,z4,z114,z5,z6]),(1,[z0,z138,z2,z4,z5,z6])],[(0,[z29,z1,z2,z4,z5,z80,z6]),(0,[z0,z1,z2,z4,z5,z503,z6]),(0,[z0,z1,z2,z504,z4,z5,z6]),(0,[z505,z0,z1,z2,z4,z5,z6]),(0,[z506,z0,z1,z2,z4,z5,z6]),(1,[z1,z2,z4,z5,z507,z6]),(0,[z0,z1,z2,z4,z5,z6,z508]),(0,[z76,z0,z1,z2,z4,z5,z6]),(0,[z118,z0,z1,z2,z5,z6,z19])]],
   [[(0,[z0,z1,z2,z4,z5,z6,z509]),(0,[z75,z0,z1,z2,z115,z5,z6]),(1,[z1,z404,z2,z4,z5,z6]),(0,[z0,z12,z11,z2,z4,z5,z6]),(0,[z510,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z186,z2,z112,z5,z6]),(0,[z400,z0,z2,z4,z5,z6,z20]),(0,[z0,z1,z2,z511,z4,z5,z6])],[(0,[z86,z103,z0,z1,z4,z5,z6]),(0,[z26,z0,z2,z4,z13,z5,z6]),(0,[z167,z0,z104,z2,z4,z5,z6]),(1,[z89,z1,z2,z4,z5,z6])],[(0,[z512,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z142,z2,z4,z5,z6])],[(0,[z0,z126,z2,z4,z5,z6,z44]),(0,[z0,z1,z2,z4,z5,z513,z6]),(0,[z85,z0,z1,z2,z514,z5,z6]),(0,[z0,z1,z2,z515,z4,z5,z6]),(0,[z0,z1,z4,z139,z5,z8,z6]),(0,[z0,z1,z454,z2,z4,z5,z6])],[(0,[z516,z0,z1,z2,z4,z5,z6]),(0,[z178,z0,z2,z4,z5,z27,z6]),(1,[z0,z1,z170,z4,z5,z6])],[(0,[z0,z1,z2,z4,z4,z5,z6]),(0,[z0,z1,z14,z83,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z517]),(0,[z0,z518,z1,z2,z4,z5,z6])],[(0,[z0,z30,z11,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z214,z6]),(0,[z0,z1,z2,z4,z293,z5,z6]),(0,[z519,z0,z1,z2,z4,z5,z6]),(1,[z0,z2,z4,z5,z478,z6]),(0,[z0,z1,z2,z153,z4,z51,z6])],[(0,[z85,z126,z1,z2,z4,z5,z6]),(0,[z79,z1,z2,z4,z5,z80,z6]),(0,[z0,z1,z2,z520,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z521,z6]),(0,[z0,z1,z522,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z523,z5,z6]),(0,[z0,z1,z2,z4,z6,z268,z19])]],
   [[(0,[z29,z1,z2,z4,z54,z5,z6]),(0,[z524,z0,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z525,z6]),(0,[z0,z526,z1,z2,z4,z5,z6]),(0,[z174,z0,z1,z94,z4,z5,z6]),(0,[z0,z1,z527,z2,z4,z5,z6]),(0,[z242,z196,z1,z2,z4,z5,z6]),(0,[z75,z0,z1,z2,z4,z112,z6]),(1,[z0,z289,z2,z4,z5,z6])],[(0,[z0,z1,z2,z2,z4,z5,z6]),(0,[z26,z0,z10,z2,z4,z5,z6]),(0,[z0,z105,z1,z2,z4,z5,z6]),(0,[z528,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z529,z4,z5,z6]),(0,[z75,z0,z1,z2,z4,z154,z6])],[(0,[z0,z12,z1,z2,z317,z5,z6]),(0,[z0,z105,z1,z2,z4,z5,z44]),(0,[z38,z491,z1,z2,z4,z5,z6])],[(0,[z530,z0,z1,z2,z4,z5,z6]),(0,[z23,z0,z1,z2,z451,z5,z6]),(0,[z23,z71,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z531,z5,z6]),(0,[z0,z1,z2,z4,z114,z5,z6])],[(0,[z0,z1,z2,z4,z532,z5,z6]),(0,[z1,z2,z18,z465,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z533]),(0,[z75,z0,z1,z2,z4,z124,z6]),(0,[z118,z0,z1,z2,z61,z5,z6])],[(0,[z0,z1,z129,z2,z4,z5,z6]),(1,[z0,z1,z2,z514,z5,z6]),(0,[z534,z0,z1,z2,z4,z5,z6]),(1,[z28,z0,z1,z4,z15,z6]),(0,[z111,z0,z1,z2,z4,z6,z19])],[(0,[z29,z0,z2,z4,z13,z5,z6]),(0,[z535,z0,z1,z2,z4,z5,z6]),(0,[z0,z105,z2,z4,z13,z5,z6]),(0,[z0,z1,z536,z2,z4,z5,z6]),(0,[z242,z0,z1,z2,z4,z5,z6])]],
   [[(0,[z1,z30,z158,z2,z4,z5,z6]),(0,[z1,z158,z2,z95,z4,z5,z6]),(0,[z38,z0,z1,z2,z4,z5,z51])],[(0,[z0,z1,z2,z4,z5,z537,z6]),(0,[z0,z1,z2,z538,z4,z5,z6]),(0,[z0,z1,z539,z2,z4,z5,z6]),(0,[z75,z0,z1,z186,z2,z5,z6]),(0,[z0,z491,z1,z2,z4,z5,z6])],[(0,[z0,z1,z540,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z302,z6]),(0,[z319,z1,z2,z4,z5,z6,z44]),(0,[z0,z1,z2,z4,z112,z5,z6]),(0,[z541,z0,z1,z2,z4,z5,z6])],[(0,[z29,z0,z30,z2,z4,z5,z6]),(1,[z174,z1,z158,z4,z5,z6]),(0,[z26,z103,z0,z1,z4,z5,z6]),(0,[z0,z1,z2,z542,z4,z5,z6]),(0,[z0,z1,z543,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z360,z5,z6])],[(0,[z85,z1,z158,z2,z4,z5,z6]),(1,[z335,z1,z2,z4,z5,z6])],[(1,[z0,z1,z2,z213,z5,z6]),(1,[z188,z1,z2,z4,z5,z6])],[(0,[z544,z0,z1,z2,z4,z5,z6]),(1,[z364,z0,z2,z4,z5,z6]),(0,[z545,z0,z1,z2,z4,z5,z6]),(1,[z70,z0,z2,z4,z5,z44]),(0,[z0,z1,z2,z4,z419,z5,z6]),(0,[z0,z1,z2,z4,z5,z154,z6]),(0,[z118,z0,z1,z2,z4,z134,z6])],[(0,[z546,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z547,z4,z5,z6]),(0,[z0,z1,z548,z2,z4,z5,z6]),(1,[z0,z104,z2,z13,z5,z6]),(0,[z0,z1,z2,z4,z5,z549,z6]),(0,[z0,z1,z2,z4,z5,z507,z6]),(0,[z0,z1,z2,z4,z5,z550,z6]),(1,[z287,z1,z2,z4,z5,z6])]],
   [[(0,[z0,z551,z1,z2,z4,z5,z6]),(0,[z552,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z553,z6]),(0,[z0,z1,z2,z4,z5,z6,z24]),(0,[z0,z1,z2,z4,z5,z6,z254]),(0,[z0,z1,z11,z2,z4,z5,z6]),(0,[z103,z0,z1,z2,z114,z5,z6]),(1,[z0,z1,z2,z245,z5,z6]),(0,[z0,z1,z351,z2,z4,z5,z6])],[(0,[z174,z0,z1,z158,z4,z5,z6]),(0,[z1,z2,z4,z5,z80,z6,z24]),(0,[z0,z1,z4,z5,z6,z254,z24])],[(0,[z554,z0,z1,z2,z4,z5,z6]),(0,[z71,z1,z2,z95,z4,z5,z6]),(0,[z0,z1,z2,z4,z555,z5,z6]),(0,[z47,z1,z2,z4,z5,z80,z6]),(0,[z556,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z557]),(0,[z111,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z558,z6])],[(0,[z78,z0,z1,z421,z4,z5,z6]),(0,[z559,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z560,z4,z5,z6]),(1,[z1,z2,z465,z4,z5,z6]),(0,[z0,z295,z1,z2,z4,z5,z6]),(0,[z561,z0,z1,z2,z4,z5,z6])],[(1,[z40,z0,z1,z4,z5,z6]),(0,[z26,z0,z1,z94,z4,z5,z6]),(0,[z0,z10,z1,z4,z114,z5,z6]),(0,[z75,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z112,z6,z39]),(1,[z0,z454,z2,z4,z5,z6])],[(1,[z0,z1,z127,z4,z5,z6]),(0,[z0,z1,z2,z562,z4,z5,z6]),(0,[z0,z1,z2,z4,z54,z5,z6]),(0,[z71,z0,z1,z2,z4,z5,z24]),(0,[z563,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z564,z2,z4,z5,z6]),(0,[z0,z1,z2,z114,z112,z5,z6])],[(0,[z0,z1,z2,z4,z5,z6,z565]),(0,[z0,z1,z2,z4,z5,z271,z6]),(0,[z566,z0,z1,z2,z4,z5,z6]),(0,[z567,z0,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z568,z6]),(1,[z146,z1,z2,z54,z5,z6]),(0,[z178,z0,z1,z2,z4,z139,z6])]],
   [[(0,[z23,z0,z1,z2,z4,z80,z6]),(0,[z569,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z570,z5,z6]),(1,[z0,z303,z2,z4,z5,z6]),(0,[z75,z118,z0,z1,z2,z5,z6]),(0,[z0,z1,z2,z61,z4,z5,z6])],[(0,[z0,z1,z2,z4,z571,z5,z6]),(1,[z0,z1,z144,z4,z5,z6]),(0,[z0,z269,z1,z2,z4,z5,z6]),(0,[z85,z0,z572,z2,z4,z5,z6]),(0,[z0,z573,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z574,z4,z5,z6]),(0,[z0,z1,z2,z153,z5,z6,z19])],[(0,[z0,z1,z2,z4,z5,z6,z575]),(0,[z70,z0,z11,z2,z4,z5,z6]),(0,[z0,z1,z2,z282,z4,z5,z6]),(0,[z576,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z577,z2,z4,z5,z6])],[(0,[z0,z1,z578,z2,z4,z5,z6]),(0,[z364,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z579,z4,z5,z6]),(0,[z0,z2,z4,z139,z5,z27,z6]),(0,[z0,z2,z4,z5,z27,z6,z44]),(0,[z28,z0,z1,z14,z4,z5,z6]),(1,[z0,z1,z2,z4,z5,z314]),(0,[z0,z1,z2,z4,z5,z6,z580])],[(0,[z0,z1,z347,z2,z4,z5,z6]),(0,[z242,z0,z1,z4,z5,z6,z20]),(0,[z0,z1,z2,z4,z5,z6,z91])],[(0,[z0,z1,z2,z4,z298,z5,z6]),(0,[z0,z1,z2,z153,z4,z15,z6]),(0,[z0,z1,z2,z4,z5,z382,z6])],[(0,[z174,z0,z310,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z581,z6]),(0,[z85,z0,z1,z2,z4,z582,z6]),(0,[z0,z1,z2,z4,z5,z583,z6]),(0,[z0,z11,z2,z4,z5,z27,z6]),(0,[z0,z1,z2,z584,z4,z5,z6])],[(0,[z78,z71,z1,z2,z4,z5,z6]),(0,[z174,z0,z1,z4,z5,z84,z6]),(1,[z0,z1,z2,z4,z159,z6])]],
   [[(0,[z0,z1,z2,z4,z5,z6,z585]),(0,[z86,z0,z1,z4,z5,z84,z6]),(1,[z0,z269,z2,z4,z5,z6]),(0,[z0,z1,z2,z586,z4,z5,z6]),(0,[z0,z2,z115,z408,z4,z5,z6]),(0,[z0,z1,z2,z4,z582,z5,z6]),(0,[z587,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z588,z6])],[(0,[z0,z11,z2,z4,z5,z41,z6]),(0,[z276,z0,z1,z4,z5,z6,z44]),(0,[z0,z1,z2,z4,z69,z5,z39])],[(0,[z589,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z514,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z590,z6]),(0,[z0,z1,z2,z94,z4,z5,z6]),(0,[z102,z10,z1,z2,z4,z5,z6]),(0,[z0,z1,z83,z4,z5,z15,z6]),(0,[z75,z0,z1,z257,z4,z5,z6])],[(0,[z591,z0,z1,z2,z4,z5,z6]),(0,[z0,z592,z1,z2,z4,z5,z6]),(0,[z593,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z594,z6]),(0,[z118,z0,z1,z2,z4,z5,z6])],[(0,[z174,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z95,z4,z5,z6,z20]),(1,[z0,z572,z2,z4,z5,z6]),(1,[z0,z1,z577,z2,z5,z6]),(1,[z0,z259,z2,z4,z5,z6]),(0,[z242,z0,z295,z2,z4,z5,z6])],[(0,[z0,z1,z158,z83,z4,z5,z6]),(0,[z595,z0,z1,z2,z4,z5,z6]),(0,[z242,z0,z10,z1,z4,z5,z6])],[(0,[z1,z158,z2,z4,z5,z214,z6]),(0,[z0,z1,z2,z4,z5,z596,z6]),(0,[z0,z1,z2,z4,z27,z6,z39])],[(0,[z597,z0,z1,z2,z4,z5,z6]),(0,[z0,z287,z1,z2,z4,z5,z6])]],
   [[(0,[z174,z0,z1,z11,z4,z5,z6]),(0,[z0,z598,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z599,z5,z6]),(0,[z0,z1,z2,z600,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z478,z6])],[(0,[z78,z0,z2,z4,z5,z27,z6]),(1,[z0,z1,z2,z4,z582,z6]),(0,[z0,z11,z2,z94,z4,z5,z6]),(0,[z0,z601,z1,z2,z4,z5,z6]),(1,[z0,z351,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z602,z5,z6]),(0,[z603,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z51,z6,z39])],[(0,[z0,z1,z2,z4,z604,z5,z6]),(0,[z23,z126,z1,z2,z4,z5,z6]),(1,[z0,z1,z4,z5,z6,z43]),(0,[z0,z1,z289,z2,z4,z5,z6])],[(0,[z78,z0,z2,z4,z5,z41,z6]),(0,[z75,z0,z1,z2,z54,z5,z6]),(0,[z0,z104,z2,z4,z13,z5,z6]),(0,[z0,z1,z2,z4,z5,z605,z6]),(0,[z0,z1,z2,z4,z154,z6,z39]),(0,[z0,z1,z2,z4,z606,z5,z6]),(0,[z0,z607,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z608,z5,z6]),(0,[z10,z1,z404,z2,z4,z5,z6]),(0,[z70,z89,z1,z2,z4,z5,z6]),(0,[z0,z609,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z610,z5,z6]),(0,[z0,z10,z2,z4,z5,z6,z44]),(0,[z611,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z112,z5,z52,z6]),(0,[z612,z0,z1,z2,z4,z5,z6])],[(0,[z613,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z614,z5,z6]),(0,[z615,z0,z1,z2,z4,z5,z6])]],
   [[(0,[z86,z79,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z616]),(0,[z0,z1,z2,z61,z54,z5,z6]),(1,[z0,z1,z129,z4,z5,z6]),(0,[z85,z0,z1,z416,z4,z5,z6]),(0,[z71,z1,z2,z4,z5,z214,z6]),(1,[z0,z1,z2,z4,z570,z6]),(0,[z0,z1,z407,z2,z4,z5,z6]),(0,[z118,z0,z1,z2,z112,z5,z6])],[(0,[z79,z0,z1,z2,z115,z5,z6]),(0,[z70,z26,z0,z2,z4,z5,z6]),(1,[z0,z1,z2,z61,z5,z52])],[(0,[z0,z1,z30,z2,z4,z5,z6]),(0,[z126,z1,z2,z95,z4,z5,z6]),(0,[z26,z0,z1,z4,z5,z84,z6]),(0,[z0,z10,z1,z94,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z617,z6]),(0,[z0,z1,z2,z153,z4,z112,z6])],[(0,[z163,z0,z1,z115,z4,z5,z6]),(0,[z0,z1,z2,z4,z69,z80,z6]),(0,[z0,z1,z2,z618,z4,z5,z6]),(0,[z0,z1,z2,z13,z5,z6,z19]),(0,[z0,z1,z2,z4,z619,z5,z6])],[(0,[z78,z0,z2,z94,z4,z5,z6]),(0,[z620,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z451,z4,z5,z6]),(0,[z71,z0,z1,z2,z4,z5,z214]),(0,[z0,z621,z1,z2,z4,z5,z6]),(0,[z622,z0,z1,z2,z4,z5,z6]),(1,[z0,z1,z2,z317,z5,z6])],[(0,[z0,z1,z2,z4,z5,z623,z6]),(0,[z0,z1,z2,z4,z5,z6,z624]),(0,[z0,z1,z2,z625,z4,z5,z6]),(1,[z85,z1,z2,z4,z5,z24]),(0,[z0,z1,z2,z4,z5,z6,z626]),(0,[z0,z1,z2,z4,z627,z5,z6]),(0,[z0,z1,z14,z4,z124,z5,z6]),(1,[z0,z347,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z628,z6]),(0,[z0,z1,z2,z4,z5,z629,z6]),(0,[z0,z1,z2,z630,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z631,z6]),(0,[z103,z0,z1,z2,z4,z130,z6])],[(0,[z0,z1,z2,z4,z64,z69,z6]),(0,[z0,z632,z1,z2,z4,z5,z6]),(1,[z1,z2,z4,z5,z6,z633])]],
   [[(0,[z0,z1,z634,z2,z4,z5,z6]),(0,[z23,z1,z158,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z635,z5,z6]),(0,[z0,z1,z2,z4,z5,z65,z6]),(0,[z0,z67,z1,z2,z4,z5,z6]),(0,[z75,z0,z1,z2,z5,z52,z6]),(0,[z0,z1,z636,z2,z4,z5,z6])],[(0,[z0,z637,z1,z2,z4,z5,z6]),(1,[z163,z0,z1,z4,z5,z6])],[(0,[z0,z1,z638,z2,z4,z5,z6]),(0,[z78,z0,z1,z166,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z639])],[(0,[z1,z2,z4,z54,z5,z6,z24]),(0,[z75,z0,z1,z2,z4,z64,z6]),(1,[z0,z1,z416,z4,z5,z6]),(0,[z26,z0,z1,z11,z4,z5,z6]),(0,[z640,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z367,z5,z6]),(1,[z0,z1,z2,z4,z360,z6])],[(1,[z23,z1,z2,z4,z64,z6]),(0,[z0,z1,z2,z4,z641,z5,z6]),(0,[z0,z642,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z153,z4,z27,z6]),(0,[z1,z2,z4,z5,z6,z195,z44]),(0,[z0,z1,z2,z4,z643,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z644]),(0,[z0,z1,z2,z61,z5,z52,z6])],[(0,[z1,z158,z2,z4,z54,z5,z6]),(0,[z0,z1,z645,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z646,z6]),(0,[z0,z1,z2,z4,z5,z647,z6])],[(0,[z0,z2,z94,z4,z5,z6,z44]),(0,[z0,z1,z648,z2,z4,z5,z6]),(0,[z649,z0,z1,z2,z4,z5,z6]),(0,[z650,z0,z1,z2,z4,z5,z6]),(0,[z221,z0,z1,z18,z4,z5,z6]),(1,[z0,z1,z365,z4,z5,z6]),(1,[z0,z1,z113,z114,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z651])],[(0,[z174,z71,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z54,z5,z6,z19]),(0,[z0,z1,z2,z4,z5,z652,z6])]],
   [[(0,[z0,z1,z2,z4,z653,z5,z6]),(0,[z654,z0,z1,z2,z4,z5,z6]),(0,[z655,z0,z1,z2,z4,z5,z6]),(0,[z229,z1,z11,z2,z4,z5,z6]),(0,[z0,z656,z1,z2,z4,z5,z6]),(0,[z242,z0,z1,z83,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z84,z6])],[(0,[z657,z0,z1,z2,z4,z5,z6]),(0,[z0,z126,z105,z2,z4,z5,z6]),(0,[z1,z2,z4,z139,z5,z507,z6]),(0,[z70,z0,z1,z2,z213,z5,z6]),(0,[z103,z0,z1,z113,z4,z5,z6]),(0,[z103,z0,z1,z186,z2,z5,z6]),(0,[z0,z1,z2,z4,z5,z658,z6]),(0,[z75,z0,z1,z2,z153,z5,z6])],[(0,[z0,z10,z1,z158,z4,z5,z6]),(0,[z659,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z660,z6]),(0,[z0,z1,z2,z4,z5,z6,z661]),(0,[z662,z0,z1,z2,z4,z5,z6]),(0,[z663,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z204,z4,z5,z6]),(0,[z0,z1,z83,z2,z4,z5,z20])],[(0,[z664,z0,z1,z2,z4,z5,z6]),(0,[z75,z0,z1,z2,z4,z80,z6]),(0,[z1,z2,z4,z5,z6,z633,z20])],[(0,[z0,z1,z2,z4,z665,z5,z6]),(0,[z0,z1,z158,z4,z5,z6,z20]),(0,[z0,z666,z1,z2,z4,z5,z6]),(0,[z167,z0,z11,z2,z4,z5,z6]),(0,[z167,z0,z12,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z667]),(0,[z0,z1,z577,z14,z2,z5,z6]),(0,[z668,z0,z1,z2,z4,z5,z6])],[(0,[z29,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z669,z5,z6]),(0,[z75,z0,z1,z2,z13,z5,z6]),(0,[z0,z1,z2,z153,z4,z5,z6]),(0,[z0,z1,z2,z61,z153,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z670])],[(0,[z78,z126,z1,z2,z4,z5,z6])],[(0,[z0,z1,z671,z2,z4,z5,z6]),(0,[z71,z1,z2,z4,z54,z5,z6]),(0,[z0,z1,z365,z4,z139,z5,z6]),(0,[z0,z1,z2,z4,z5,z672,z6]),(0,[z242,z0,z1,z2,z4,z382,z6])]],
   [[(1,[z71,z1,z2,z4,z5,z214]),(0,[z673,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z674]),(0,[z675,z0,z1,z2,z4,z5,z6]),(1,[z0,z1,z2,z4,z69,z51])],[(0,[z242,z174,z0,z1,z4,z5,z6]),(0,[z0,z1,z11,z83,z4,z5,z6]),(1,[z0,z407,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z676,z5,z6]),(0,[z0,z1,z2,z379,z4,z5,z6]),(0,[z399,z0,z186,z2,z4,z5,z6])],[(0,[z167,z0,z1,z2,z4,z570,z6]),(0,[z0,z12,z1,z2,z4,z27,z6]),(0,[z0,z1,z2,z263,z4,z5,z6]),(0,[z0,z259,z1,z2,z4,z5,z6]),(0,[z677,z0,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z678,z4,z5,z6]),(0,[z0,z1,z2,z4,z391,z5,z6]),(0,[z0,z104,z1,z2,z18,z5,z6]),(0,[z103,z0,z1,z2,z4,z5,z6]),(0,[z0,z679,z1,z2,z4,z5,z6]),(0,[z680,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z472,z5,z6])],[(0,[z0,z1,z83,z95,z4,z5,z6]),(0,[z79,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z681,z5,z6]),(0,[z0,z1,z2,z4,z15,z6,z39]),(0,[z400,z0,z1,z2,z4,z5,z6]),(1,[z0,z1,z2,z4,z472,z6])],[(0,[z0,z1,z2,z115,z5,z6,z19]),(0,[z0,z1,z572,z2,z4,z5,z6]),(0,[z0,z1,z344,z2,z4,z5,z6])],[(1,[z86,z1,z95,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z80,z6]),(0,[z0,z1,z2,z4,z682,z5,z6]),(0,[z683,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z684,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z685]),(0,[z0,z1,z2,z4,z5,z6,z633]),(0,[z0,z1,z2,z4,z5,z314,z6]),(0,[z0,z686,z1,z2,z4,z5,z6])]],
   [[(0,[z29,z79,z1,z2,z4,z5,z6]),(0,[z687,z0,z1,z2,z4,z5,z6]),(0,[z126,z1,z2,z4,z5,z214,z6]),(0,[z0,z1,z2,z4,z5,z688,z6]),(0,[z1,z2,z115,z4,z54,z5,z6]),(0,[z0,z10,z1,z4,z5,z84,z6]),(0,[z689,z0,z1,z2,z4,z5,z6])],[(0,[z0,z1,z690,z2,z4,z5,z6]),(1,[z0,z2,z4,z5,z65,z6])],[(0,[z86,z0,z1,z4,z5,z15,z6]),(0,[z0,z1,z691,z2,z4,z5,z6]),(0,[z0,z1,z692,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z693]),(0,[z0,z1,z2,z153,z112,z5,z6]),(0,[z118,z169,z1,z2,z4,z5,z6])],[(0,[z29,z0,z10,z2,z4,z5,z6]),(0,[z78,z1,z158,z2,z4,z5,z6]),(0,[z694,z0,z1,z2,z4,z5,z6]),(0,[z695,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z696,z4,z5,z6]),(0,[z0,z105,z1,z2,z4,z5,z41]),(1,[z0,z1,z2,z419,z5,z6]),(0,[z0,z1,z2,z257,z4,z5,z6]),(0,[z0,z697,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z421,z4,z5,z6]),(0,[z86,z0,z1,z14,z4,z5,z6]),(0,[z174,z0,z339,z2,z4,z5,z6]),(0,[z0,z12,z1,z2,z4,z5,z6]),(0,[z75,z0,z1,z2,z4,z139,z6]),(0,[z70,z67,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z195]),(0,[z0,z196,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z698,z6]),(0,[z38,z0,z1,z2,z4,z5,z6])],[(0,[z86,z78,z1,z2,z4,z5,z6]),(0,[z0,z10,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z699,z6]),(0,[z0,z1,z2,z4,z5,z6,z700]),(0,[z701,z0,z1,z2,z4,z5,z6])],[(0,[z702,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z703,z6]),(0,[z704,z0,z1,z2,z4,z5,z6])],[(0,[z26,z167,z0,z2,z4,z5,z6]),(0,[z705,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z180,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z706])]]]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkB : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z1,z2,z4,z707,z6]),(0,[z198,z0,z2,z4,z27,z6])],[(0,[z0,z1,z708,z4,z5,z6]),(0,[z709,z1,z2,z4,z570,z6]),(0,[z0,z347,z2,z4,z382,z6]),(0,[z0,z1,z2,z5,z710,z6])],[(0,[z76,z1,z2,z451,z5,z6]),(0,[z0,z1,z2,z514,z302,z6]),(0,[z0,z1,z2,z711,z5,z6]),(0,[z0,z454,z344,z4,z5,z6])],[(0,[z712,z0,z1,z451,z5,z6]),(0,[z0,z1,z2,z4,z713,z6]),(0,[z75,z0,z1,z2,z327,z6])],[(0,[z1,z421,z4,z5,z6,z24]),(0,[z0,z2,z4,z69,z65,z6]),(0,[z85,z1,z2,z4,z5,z24]),(0,[z0,z1,z2,z379,z139,z6]),(0,[z196,z1,z2,z4,z360,z6])],[(0,[z0,z1,z2,z714,z5,z6]),(0,[z0,z1,z2,z4,z715,z6]),(0,[z309,z2,z4,z5,z478,z6])],[(0,[z0,z1,z2,z4,z716,z6]),(0,[z71,z1,z2,z4,z5,z513]),(0,[z500,z0,z94,z4,z5,z6]),(0,[z717,z1,z2,z4,z5,z6]),(0,[z0,z351,z257,z4,z5,z6])],[(0,[z718,z1,z2,z4,z5,z6]),(0,[z335,z1,z2,z238,z5,z6])],[(0,[z30,z2,z4,z5,z6,z585]),(0,[z163,z0,z1,z4,z5,z6]),(0,[z0,z2,z4,z5,z719,z6]),(0,[z103,z1,z186,z187,z5,z6]),(0,[z169,z1,z2,z4,z472,z6]),(0,[z0,z2,z4,z5,z6,z720])],[(0,[z71,z1,z2,z4,z159,z6]),(0,[z0,z1,z2,z4,z721,z6]),(0,[z722,z0,z1,z4,z5,z6]),(0,[z399,z187,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z134,z52])],[(0,[z174,z339,z158,z4,z5,z6]),(0,[z40,z1,z4,z54,z5,z6]),(0,[z79,z163,z1,z115,z5,z6]),(0,[z26,z0,z205,z4,z5,z6]),(0,[z0,z686,z2,z4,z139,z6]),(0,[z723,z1,z2,z4,z5,z6]),(0,[z400,z0,z4,z5,z15,z6])],[(0,[z85,z1,z127,z4,z5,z6]),(0,[z196,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z724,z5,z6])],[(0,[z86,z196,z1,z4,z5,z6]),(0,[z0,z725,z2,z4,z5,z6]),(0,[z23,z1,z2,z4,z148,z6]),(0,[z0,z1,z2,z726,z5,z6]),(0,[z727,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z261,z51])],[(0,[z0,z10,z494,z4,z5,z6]),(0,[z0,z11,z2,z4,z274,z6]),(0,[z75,z0,z1,z2,z353,z6]),(0,[z89,z1,z2,z213,z5,z6])],[(0,[z1,z2,z4,z148,z80,z6]),(0,[z71,z572,z2,z4,z5,z6]),(0,[z0,z1,z83,z4,z5,z350])],[(0,[z29,z10,z95,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z728]),(0,[z0,z1,z577,z106,z5,z6]),(0,[z0,z1,z729,z2,z5,z6]),(0,[z0,z730,z2,z4,z5,z6]),(0,[z0,z1,z2,z5,z731,z6])]],
   [[(1,[z0,z1,z4,z5,z732])],[(0,[z0,z733,z2,z4,z5,z6]),(0,[z174,z1,z4,z5,z101,z6]),(0,[z734,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z735,z6]),(0,[z36,z12,z2,z4,z139,z6]),(0,[z0,z1,z736,z2,z5,z6]),(0,[z0,z737,z2,z4,z5,z6]),(0,[z1,z2,z4,z5,z6,z738])],[(0,[z70,z0,z166,z4,z5,z6]),(0,[z0,z1,z83,z4,z5,z470]),(0,[z26,z0,z231,z4,z5,z6]),(0,[z323,z0,z1,z2,z15,z6]),(0,[z739,z0,z2,z4,z5,z6])],[(0,[z1,z158,z2,z4,z302,z6]),(0,[z1,z2,z4,z740,z80,z6]),(0,[z40,z0,z4,z5,z6,z117]),(0,[z221,z0,z1,z4,z5,z6]),(0,[z1,z2,z741,z4,z5,z6])],[(0,[z85,z1,z2,z4,z5,z585]),(0,[z29,z0,z2,z4,z274,z6]),(0,[z86,z1,z4,z571,z5,z6]),(0,[z612,z1,z2,z115,z5,z6]),(0,[z0,z94,z4,z5,z6,z575]),(0,[z242,z188,z1,z4,z5,z20])],[(0,[z0,z572,z93,z4,z5,z6]),(0,[z75,z0,z1,z114,z15,z6]),(0,[z742,z1,z2,z4,z180,z6]),(0,[z0,z743,z2,z4,z5,z6])],[],[(0,[z0,z1,z2,z4,z744,z6])],[(0,[z0,z339,z144,z4,z5,z6]),(0,[z174,z1,z7,z4,z5,z6]),(0,[z0,z1,z2,z4,z80,z91])],[(0,[z0,z207,z2,z13,z5,z6]),(0,[z70,z89,z2,z4,z5,z44]),(0,[z111,z0,z1,z186,z2,z6])],[(0,[z105,z404,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z745,z6]),(0,[z0,z1,z4,z5,z6,z746]),(0,[z319,z572,z2,z4,z5,z6]),(0,[z364,z40,z0,z4,z5,z6])],[(0,[z0,z248,z2,z4,z5,z6]),(0,[z71,z1,z2,z4,z5,z331]),(0,[z103,z0,z1,z186,z5,z6]),(0,[z196,z1,z2,z419,z5,z6]),(0,[z0,z1,z4,z5,z6,z732])],[(0,[z29,z87,z2,z4,z5,z6]),(0,[z1,z2,z4,z5,z214,z479]),(0,[z26,z0,z144,z4,z5,z6]),(0,[z86,z1,z2,z298,z5,z6]),(0,[z0,z1,z451,z747,z5,z6]),(0,[z133,z289,z2,z4,z5,z6])],[(0,[z0,z1,z2,z748,z5,z6]),(0,[z0,z1,z749,z4,z5,z6]),(0,[z0,z1,z116,z61,z5,z6]),(0,[z0,z1,z750,z4,z5,z6]),(0,[z0,z1,z204,z4,z217,z6]),(0,[z0,z1,z2,z154,z19,z39])],[(0,[z78,z269,z2,z4,z5,z6]),(0,[z79,z1,z2,z431,z5,z6]),(0,[z26,z0,z267,z4,z5,z6]),(0,[z0,z2,z213,z5,z6,z44]),(0,[z0,z289,z142,z4,z5,z6])]],
   [[(0,[z572,z2,z4,z5,z6,z24]),(0,[z0,z1,z2,z4,z5,z751]),(0,[z0,z1,z2,z4,z224,z39])],[(0,[z0,z1,z2,z4,z217,z6]),(0,[z0,z1,z2,z61,z134,z6])],[(0,[z0,z1,z2,z752,z5,z6]),(0,[z753,z0,z1,z4,z5,z6])],[(0,[z0,z1,z2,z4,z754,z6]),(0,[z0,z1,z636,z114,z5,z6])],[(0,[z23,z1,z2,z4,z599,z6]),(0,[z229,z2,z94,z4,z5,z6]),(0,[z242,z102,z1,z4,z5,z6])],[(0,[z0,z1,z4,z5,z271,z6]),(0,[z0,z1,z4,z5,z84,z31]),(0,[z0,z1,z4,z8,z6,z39]),(0,[z1,z4,z5,z6,z43,z195]),(0,[z0,z1,z755,z2,z5,z6]),(0,[z0,z14,z4,z124,z478,z6])],[(0,[z128,z0,z116,z4,z5,z6]),(0,[z85,z1,z93,z4,z5,z24]),(0,[z0,z1,z756,z4,z5,z6])],[(0,[z1,z2,z7,z4,z5,z6]),(0,[z0,z1,z2,z757,z5,z6]),(0,[z0,z758,z2,z4,z5,z6]),(0,[z0,z1,z2,z759,z5,z6]),(0,[z55,z1,z2,z4,z80,z6]),(0,[z0,z303,z2,z4,z139,z6]),(0,[z760,z1,z2,z4,z5,z6])],[(0,[z0,z1,z761,z4,z5,z6]),(0,[z17,z167,z2,z18,z5,z6]),(0,[z762,z1,z2,z4,z5,z6])],[(0,[z0,z2,z4,z5,z41,z157]),(0,[z86,z0,z1,z4,z382,z6]),(0,[z0,z1,z2,z4,z763,z6]),(0,[z0,z1,z282,z4,z5,z6]),(0,[z764,z1,z2,z4,z5,z6]),(0,[z0,z2,z4,z5,z765,z6])],[(0,[z0,z2,z4,z5,z6,z117]),(0,[z70,z0,z4,z5,z43,z44]),(0,[z0,z1,z2,z5,z6,z766])],[(0,[z126,z1,z421,z4,z5,z6]),(0,[z174,z1,z205,z4,z5,z6]),(0,[z0,z4,z5,z6,z254,z117])],[(0,[z687,z29,z2,z4,z5,z6]),(0,[z70,z0,z2,z4,z5,z575])],[(0,[z767,z1,z2,z4,z5,z6]),(0,[z118,z0,z1,z142,z5,z19])],[(0,[z1,z2,z4,z532,z80,z6]),(0,[z0,z1,z2,z4,z768,z6]),(0,[z75,z0,z1,z120,z4,z6]),(0,[z38,z0,z1,z2,z224,z39])],[(0,[z0,z12,z2,z4,z769,z6]),(0,[z491,z1,z2,z238,z5,z6])]],
   [[(0,[z126,z1,z2,z4,z159,z6]),(0,[z770,z1,z2,z4,z5,z6]),(0,[z0,z1,z4,z570,z771,z6]),(0,[z0,z772,z2,z4,z5,z6]),(0,[z773,z1,z2,z4,z5,z6])],[(0,[z23,z1,z127,z4,z5,z6])],[(0,[z174,z269,z158,z4,z5,z6]),(0,[z0,z408,z116,z4,z5,z6]),(0,[z774,z1,z2,z4,z5,z6])],[(0,[z0,z37,z2,z4,z472,z6])],[(0,[z0,z1,z2,z775,z5,z6]),(0,[z0,z1,z2,z776,z5,z6]),(0,[z0,z1,z2,z4,z69,z777])],[(0,[z0,z1,z2,z5,z6,z778]),(0,[z0,z2,z153,z4,z478,z6])],[(0,[z0,z1,z779,z4,z5,z6]),(0,[z167,z0,z2,z179,z5,z6]),(0,[z0,z1,z282,z112,z5,z6]),(0,[z0,z1,z2,z780,z5,z6]),(0,[z781,z1,z2,z4,z5,z6]),(0,[z118,z111,z0,z1,z2,z19])],[(0,[z0,z1,z782,z4,z5,z6]),(0,[z0,z1,z416,z4,z302,z6]),(0,[z400,z103,z0,z4,z5,z6]),(0,[z783,z1,z2,z4,z5,z6])],[(0,[z0,z1,z4,z5,z6,z784]),(0,[z26,z0,z2,z317,z5,z6]),(0,[z0,z573,z2,z13,z5,z6]),(0,[z785,z1,z2,z4,z5,z6]),(0,[z786,z1,z577,z2,z5,z6])],[(0,[z0,z1,z2,z4,z787,z6]),(0,[z0,z303,z2,z4,z5,z91])],[(0,[z78,z305,z2,z4,z5,z6]),(0,[z500,z1,z158,z4,z5,z6]),(0,[z23,z1,z2,z4,z740,z6]),(0,[z1,z187,z2,z5,z6,z19]),(0,[z242,z0,z1,z4,z360,z20]),(0,[z76,z1,z2,z4,z5,z314]),(0,[z1,z2,z4,z5,z6,z788])],[(0,[z0,z1,z2,z4,z789,z6]),(0,[z0,z790,z2,z4,z5,z6]),(0,[z0,z10,z584,z4,z5,z6]),(0,[z791,z1,z2,z4,z5,z6]),(0,[z0,z2,z4,z5,z6,z751])],[(0,[z71,z1,z2,z4,z5,z16])],[(0,[z126,z2,z560,z4,z5,z6]),(0,[z0,z11,z2,z213,z5,z6]),(0,[z0,z1,z2,z4,z6,z792]),(0,[z0,z347,z83,z4,z5,z6]),(0,[z0,z303,z106,z4,z5,z6])],[(0,[z128,z0,z2,z4,z5,z6]),(0,[z0,z793,z2,z4,z5,z6]),(0,[z319,z2,z4,z13,z5,z6]),(0,[z178,z0,z2,z4,z27,z6]),(0,[z0,z1,z2,z4,z69,z406])],[(0,[z0,z2,z4,z461,z27,z6]),(0,[z132,z1,z2,z4,z5,z6])]],
   [[(0,[z86,z1,z4,z669,z5,z6]),(0,[z169,z1,z2,z4,z5,z6]),(0,[z85,z343,z2,z4,z5,z24]),(0,[z0,z10,z1,z419,z5,z6]),(0,[z0,z105,z2,z4,z217,z6]),(0,[z133,z1,z2,z61,z5,z6])],[(0,[z0,z1,z2,z263,z217,z6]),(0,[z0,z1,z387,z114,z5,z6]),(0,[z0,z794,z2,z4,z5,z6]),(0,[z0,z1,z2,z153,z51,z19])],[(0,[z319,z30,z2,z4,z5,z6]),(0,[z0,z1,z795,z4,z5,z6]),(0,[z151,z1,z2,z4,z80,z6]),(0,[z0,z572,z2,z391,z5,z6]),(0,[z0,z1,z2,z4,z5,z796]),(0,[z797,z1,z2,z4,z5,z6]),(0,[z0,z2,z4,z5,z6,z798]),(0,[z799,z0,z1,z4,z5,z6])],[(0,[z29,z1,z2,z298,z5,z6]),(0,[z0,z800,z2,z4,z5,z6]),(0,[z0,z10,z801,z4,z5,z6]),(0,[z1,z2,z4,z5,z802,z6]),(0,[z1,z2,z4,z180,z803,z6])],[(0,[z242,z0,z1,z4,z5,z575]),(0,[z804,z1,z2,z4,z5,z6]),(0,[z0,z1,z805,z4,z5,z6])],[(0,[z0,z806,z2,z4,z5,z6]),(0,[z174,z269,z2,z4,z5,z6]),(0,[z0,z2,z153,z4,z65,z6]),(0,[z0,z1,z2,z4,z807,z6]),(0,[z1,z2,z4,z507,z6,z39]),(0,[z0,z1,z2,z4,z808,z6]),(0,[z0,z1,z577,z2,z15,z6]),(0,[z809,z1,z2,z4,z5,z6]),(0,[z38,z0,z1,z2,z45,z39])],[(0,[z0,z2,z317,z5,z6,z44]),(0,[z0,z1,z2,z4,z134,z19])],[(0,[z0,z1,z2,z4,z810,z6])],[(0,[z67,z1,z60,z4,z5,z6])],[(0,[z1,z2,z4,z5,z811,z6]),(0,[z0,z1,z186,z736,z5,z6]),(0,[z75,z0,z407,z2,z5,z6])],[(0,[z0,z1,z2,z812,z5,z6]),(0,[z0,z1,z2,z813,z5,z6]),(0,[z102,z1,z4,z114,z5,z6]),(0,[z0,z1,z4,z66,z15,z6]),(0,[z0,z351,z2,z4,z5,z91]),(0,[z0,z1,z2,z61,z5,z814])],[(0,[z1,z815,z95,z4,z5,z6]),(0,[z0,z1,z2,z816,z5,z6]),(0,[z0,z1,z2,z676,z112,z6]),(0,[z817,z1,z2,z4,z5,z6]),(0,[z0,z1,z379,z818,z5,z6]),(0,[z323,z38,z0,z1,z2,z39]),(0,[z0,z1,z819,z4,z5,z6])],[(0,[z820,z0,z2,z4,z5,z6]),(0,[z86,z1,z2,z391,z5,z6]),(0,[z0,z821,z2,z4,z5,z6]),(0,[z0,z1,z822,z4,z5,z6]),(0,[z23,z1,z129,z4,z5,z6]),(0,[z75,z0,z1,z2,z341,z6]),(0,[z0,z1,z14,z4,z823,z6]),(1,[z0,z1,z2,z4,z777])],[(0,[z0,z824,z2,z4,z5,z6]),(0,[z0,z1,z367,z5,z6,z20]),(0,[z0,z825,z2,z4,z5,z6])],[(0,[z0,z310,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z826,z6]),(0,[z0,z351,z106,z4,z5,z6])],[(0,[z86,z1,z421,z4,z5,z6]),(0,[z827,z0,z1,z4,z5,z6]),(0,[z0,z10,z347,z4,z5,z6])]],
   [[(0,[z0,z30,z166,z4,z5,z6]),(0,[z1,z127,z4,z5,z214,z6]),(0,[z0,z1,z2,z828,z5,z6]),(0,[z221,z1,z465,z4,z5,z6]),(0,[z0,z1,z2,z829,z5,z6]),(0,[z0,z1,z170,z4,z472,z6]),(0,[z0,z1,z2,z224,z5,z51])],[(0,[z0,z1,z2,z4,z830,z6]),(0,[z552,z1,z2,z4,z5,z24]),(0,[z26,z404,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z382,z6])],[(0,[z831,z1,z2,z4,z5,z6]),(0,[z832,z1,z2,z4,z5,z6]),(0,[z242,z0,z1,z419,z5,z20])],[(0,[z0,z1,z2,z4,z833,z6]),(0,[z85,z1,z2,z391,z5,z24]),(0,[z70,z229,z2,z4,z5,z6]),(0,[z0,z1,z834,z4,z5,z6])],[],[(0,[z229,z12,z2,z4,z5,z6]),(0,[z835,z1,z2,z4,z5,z6]),(0,[z111,z727,z1,z2,z4,z6])],[(0,[z0,z1,z836,z4,z5,z6]),(0,[z0,z1,z837,z4,z5,z6]),(0,[z167,z0,z2,z18,z5,z6]),(0,[z246,z400,z2,z4,z5,z6]),(1,[z0,z1,z2,z5,z814])],[(0,[z246,z1,z158,z4,z5,z6]),(0,[z0,z2,z408,z61,z5,z6]),(0,[z0,z303,z2,z379,z5,z6]),(0,[z1,z2,z4,z5,z6,z838])],[(0,[z1,z2,z4,z614,z80,z6]),(0,[z0,z1,z2,z4,z839,z6]),(0,[z1,z2,z391,z5,z6,z24]),(0,[z103,z102,z1,z4,z5,z6]),(0,[z0,z1,z2,z840,z5,z6]),(0,[z1,z2,z4,z69,z125,z6]),(0,[z841,z1,z2,z4,z5,z6])],[(0,[z842,z0,z2,z4,z5,z6]),(0,[z843,z1,z2,z4,z5,z6]),(0,[z400,z0,z4,z114,z5,z6]),(0,[z1,z844,z2,z4,z5,z6]),(0,[z845,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z846,z6])],[(0,[z847,z1,z2,z4,z5,z6])],[(0,[z364,z79,z2,z4,z5,z6]),(0,[z848,z1,z2,z4,z5,z6]),(0,[z0,z1,z83,z419,z5,z6])],[(0,[z0,z1,z83,z4,z5,z463]),(0,[z0,z1,z2,z849,z5,z6]),(0,[z0,z1,z2,z153,z731,z6]),(0,[z0,z1,z170,z5,z6,z19]),(0,[z0,z2,z4,z5,z6,z850])],[(0,[z544,z30,z2,z4,z5,z6]),(0,[z78,z0,z204,z4,z5,z6]),(0,[z86,z1,z59,z4,z5,z6]),(0,[z0,z851,z2,z4,z5,z6]),(0,[z71,z1,z2,z4,z5,z796]),(0,[z852,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z853,z5,z6]),(0,[z0,z854,z2,z4,z5,z6])],[(0,[z0,z2,z4,z5,z6,z855]),(0,[z118,z0,z1,z2,z268,z19]),(0,[z0,z1,z856,z2,z5,z6])],[(0,[z126,z2,z4,z5,z6,z626]),(0,[z857,z0,z2,z4,z5,z6]),(0,[z0,z858,z2,z4,z5,z6]),(0,[z859,z0,z1,z2,z5,z6]),(0,[z0,z1,z2,z4,z51,z91])]],
   [[(0,[z0,z345,z11,z4,z5,z6]),(1,[z0,z1,z2,z731,z6])],[(0,[z0,z339,z94,z4,z5,z6]),(0,[z242,z0,z347,z4,z5,z20])],[(0,[z319,z126,z2,z4,z5,z6]),(0,[z86,z1,z93,z4,z5,z6]),(0,[z0,z339,z95,z4,z5,z6]),(0,[z0,z1,z4,z5,z6,z254]),(0,[z269,z2,z4,z5,z214,z6]),(0,[z860,z0,z2,z4,z5,z6]),(0,[z404,z11,z2,z4,z5,z6]),(0,[z276,z0,z12,z4,z5,z6]),(0,[z0,z1,z2,z419,z382,z6])],[(0,[z554,z30,z2,z4,z5,z6]),(0,[z0,z1,z14,z4,z531,z6]),(0,[z0,z2,z4,z27,z6,z194]),(0,[z196,z1,z4,z5,z6,z20])],[(0,[z861,z0,z1,z4,z5,z6]),(0,[z242,z0,z1,z4,z5,z639]),(0,[z174,z0,z1,z419,z5,z6]),(0,[z862,z1,z2,z4,z5,z6])],[(0,[z0,z1,z863,z4,z5,z6]),(0,[z0,z2,z4,z769,z27,z6]),(0,[z0,z259,z14,z4,z5,z6])],[(0,[z1,z187,z2,z4,z5,z6]),(0,[z0,z864,z2,z4,z5,z6]),(0,[z0,z1,z865,z4,z5,z6]),(0,[z0,z1,z4,z5,z866,z6]),(0,[z0,z2,z4,z139,z769,z6])],[(0,[z23,z1,z2,z4,z72,z6]),(0,[z0,z1,z4,z5,z8,z6]),(0,[z188,z1,z2,z245,z5,z6])],[(0,[z0,z867,z2,z4,z5,z6]),(0,[z323,z0,z1,z2,z134,z6])],[(1,[z1,z815,z4,z5,z6]),(0,[z111,z0,z1,z2,z54,z6]),(0,[z0,z1,z868,z4,z5,z6]),(0,[z0,z869,z2,z4,z5,z6]),(0,[z870,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z274,z6]),(0,[z167,z0,z18,z282,z5,z6]),(0,[z0,z1,z871,z4,z5,z6]),(0,[z0,z1,z2,z97,z112,z6]),(0,[z242,z400,z0,z4,z5,z20])],[(0,[z78,z126,z2,z4,z5,z6]),(0,[z246,z1,z2,z4,z5,z6]),(0,[z0,z1,z60,z4,z5,z6]),(0,[z0,z1,z2,z114,z5,z91]),(0,[z323,z0,z1,z2,z112,z6])],[(0,[z1,z2,z4,z5,z6,z872]),(0,[z86,z1,z7,z4,z5,z6]),(0,[z196,z295,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z873,z6]),(0,[z0,z2,z874,z4,z5,z6]),(0,[z0,z2,z875,z4,z5,z6]),(0,[z246,z1,z4,z114,z5,z6]),(0,[z118,z0,z1,z2,z5,z814])],[(0,[z0,z10,z1,z367,z5,z6]),(0,[z876,z1,z2,z4,z5,z6]),(0,[z877,z1,z2,z4,z5,z6])],[(0,[z29,z345,z2,z4,z5,z6]),(0,[z0,z1,z878,z4,z5,z6]),(0,[z0,z2,z4,z5,z6,z879]),(0,[z0,z880,z1,z2,z5,z6]),(0,[z0,z12,z365,z4,z5,z6]),(0,[z0,z1,z106,z114,z5,z6]),(0,[z0,z1,z2,z153,z112,z6]),(0,[z169,z1,z2,z4,z134,z6])],[(0,[z1,z2,z4,z5,z6,z796]),(0,[z276,z0,z1,z4,z5,z6])]],
   [[(0,[z0,z126,z166,z4,z5,z6]),(0,[z1,z2,z115,z828,z5,z6]),(0,[z177,z1,z2,z4,z5,z24]),(0,[z49,z0,z2,z4,z5,z44]),(0,[z881,z0,z2,z4,z5,z6])],[(0,[z26,z126,z95,z4,z5,z6])],[(0,[z29,z1,z2,z391,z5,z6]),(0,[z0,z1,z882,z4,z5,z6]),(0,[z163,z1,z4,z54,z5,z6]),(0,[z0,z1,z2,z4,z883,z6]),(0,[z221,z0,z4,z13,z5,z6]),(0,[z0,z1,z2,z884,z5,z6]),(0,[z0,z1,z885,z4,z5,z6]),(0,[z0,z1,z2,z134,z6,z19])],[(0,[z0,z1,z4,z886,z5,z6]),(0,[z174,z0,z347,z4,z5,z6]),(0,[z552,z0,z1,z2,z5,z19]),(0,[z1,z2,z4,z5,z6,z887]),(0,[z1,z2,z465,z5,z6,z19]),(0,[z1,z187,z2,z112,z5,z6]),(0,[z0,z1,z344,z4,z5,z6]),(0,[z0,z1,z2,z5,z6,z45])],[(0,[z29,z359,z2,z4,z5,z6]),(0,[z300,z1,z2,z54,z5,z6]),(0,[z75,z0,z1,z2,z588,z6]),(0,[z287,z1,z2,z4,z5,z314]),(0,[z0,z1,z2,z5,z154,z91])],[(0,[z174,z1,z815,z4,z5,z6]),(0,[z888,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z5,z6,z889]),(0,[z0,z1,z2,z154,z6,z91]),(0,[z890,z0,z2,z4,z5,z6])],[(0,[z0,z891,z2,z4,z5,z6]),(0,[z0,z1,z4,z5,z6,z892])],[(0,[z0,z893,z2,z4,z5,z6]),(0,[z75,z0,z1,z2,z594,z6]),(0,[z67,z1,z2,z213,z5,z6])],[(0,[z126,z572,z2,z4,z5,z6]),(0,[z102,z1,z158,z4,z5,z6]),(0,[z0,z1,z2,z894,z5,z6]),(0,[z0,z1,z2,z379,z27,z6]),(0,[z0,z1,z186,z2,z180,z6])],[(0,[z0,z1,z2,z514,z582,z6]),(0,[z26,z593,z0,z4,z5,z6]),(0,[z0,z1,z895,z4,z5,z6]),(0,[z0,z896,z2,z4,z5,z6])],[(0,[z0,z2,z4,z5,z6,z376]),(0,[z0,z1,z577,z14,z124,z6])],[(0,[z554,z1,z95,z4,z5,z6]),(0,[z0,z1,z2,z4,z897,z6])],[(0,[z0,z1,z2,z4,z148,z6]),(0,[z898,z0,z1,z2,z4,z6]),(0,[z0,z1,z120,z4,z5,z6]),(0,[z0,z2,z4,z5,z899,z6]),(0,[z38,z0,z1,z120,z4,z39]),(0,[z0,z1,z2,z900,z5,z6])],[(0,[z78,z67,z2,z4,z5,z6]),(0,[z0,z2,z4,z478,z6,z39]),(0,[z323,z0,z1,z2,z5,z6])],[(0,[z0,z1,z2,z4,z6,z901]),(0,[z77,z0,z1,z2,z4,z39])],[(0,[z0,z1,z2,z4,z902,z6]),(0,[z0,z1,z4,z5,z6,z903]),(0,[z0,z1,z419,z5,z6,z20]),(0,[z904,z0,z1,z2,z4,z6]),(0,[z0,z1,z2,z4,z51,z644])]],
   [[(0,[z0,z1,z905,z4,z5,z6]),(0,[z174,z158,z3,z4,z5,z6]),(0,[z174,z1,z4,z5,z6,z428])],[(0,[z0,z906,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z302,z6]),(0,[z0,z2,z18,z907,z5,z6]),(0,[z0,z105,z2,z4,z5,z41]),(0,[z908,z1,z2,z4,z5,z6])],[(0,[z0,z2,z4,z5,z6,z909]),(0,[z0,z138,z2,z4,z5,z6]),(0,[z0,z105,z2,z4,z5,z751])],[(0,[z26,z0,z1,z4,z130,z6]),(0,[z0,z105,z2,z4,z5,z356]),(0,[z910,z0,z1,z4,z5,z6]),(0,[z0,z1,z2,z4,z180,z6]),(0,[z1,z911,z2,z4,z5,z6])],[(0,[z1,z404,z2,z4,z5,z6]),(0,[z1,z2,z815,z4,z5,z6]),(0,[z242,z0,z1,z4,z5,z20])],[(0,[z89,z1,z2,z4,z5,z6]),(0,[z0,z1,z912,z4,z5,z6]),(0,[z0,z1,z2,z913,z5,z6]),(0,[z0,z914,z2,z4,z5,z6])],[(0,[z40,z78,z1,z4,z5,z6]),(0,[z86,z1,z232,z4,z5,z6]),(0,[z102,z1,z4,z5,z84,z6]),(0,[z0,z1,z120,z4,z6,z39])],[(0,[z29,z0,z2,z213,z5,z6]),(0,[z400,z0,z158,z4,z5,z6]),(0,[z146,z1,z2,z828,z5,z6]),(0,[z0,z1,z60,z4,z293,z6])],[(0,[z29,z1,z93,z4,z5,z6]),(0,[z0,z339,z11,z4,z5,z6]),(0,[z0,z3,z4,z5,z6,z20]),(0,[z0,z105,z2,z4,z274,z6]),(0,[z0,z1,z2,z18,z5,z91]),(0,[z0,z915,z2,z4,z5,z6]),(0,[z0,z1,z170,z4,z5,z6]),(0,[z103,z0,z186,z407,z5,z6]),(0,[z0,z1,z83,z367,z5,z6]),(0,[z0,z1,z4,z5,z6,z916])],[(0,[z0,z1,z2,z917,z5,z6]),(0,[z0,z1,z2,z4,z918,z6])],[(0,[z0,z1,z2,z115,z5,z91]),(0,[z75,z0,z1,z2,z629,z6]),(0,[z919,z1,z2,z4,z5,z6]),(0,[z319,z10,z2,z4,z5,z6]),(0,[z0,z1,z60,z263,z5,z6]),(0,[z0,z1,z2,z4,z920,z6])],[(0,[z102,z1,z2,z4,z5,z6]),(0,[z276,z0,z30,z4,z5,z6]),(0,[z0,z1,z416,z514,z5,z6]),(0,[z0,z1,z2,z4,z769,z6])],[(0,[z309,z1,z2,z4,z5,z6]),(0,[z0,z1,z921,z4,z5,z6]),(0,[z0,z2,z922,z4,z5,z6]),(0,[z491,z1,z2,z4,z69,z6])],[(0,[z79,z1,z2,z678,z5,z6]),(0,[z0,z166,z4,z13,z5,z6]),(0,[z0,z1,z923,z4,z5,z6]),(0,[z924,z0,z1,z2,z5,z6]),(1,[z0,z2,z907,z5,z6]),(0,[z925,z1,z2,z4,z5,z6]),(0,[z1,z2,z4,z5,z926,z6])],[(0,[z0,z1,z4,z124,z823,z6])],[(0,[z1,z2,z4,z5,z927,z6]),(0,[z276,z0,z347,z4,z5,z6]),(0,[z0,z1,z2,z4,z69,z283])]],
   [[(0,[z0,z928,z2,z4,z5,z6])],[(0,[z0,z1,z929,z2,z5,z6]),(0,[z167,z221,z0,z18,z5,z6]),(0,[z75,z0,z1,z2,z646,z6]),(0,[z0,z1,z4,z5,z930,z6]),(0,[z0,z1,z2,z225,z5,z52]),(0,[z323,z931,z1,z2,z5,z6])],[(0,[z0,z303,z2,z4,z570,z6]),(0,[z28,z0,z1,z4,z15,z6]),(0,[z932,z1,z2,z4,z5,z6]),(0,[z0,z1,z4,z5,z84,z732]),(0,[z0,z1,z933,z4,z5,z6])],[(0,[z364,z2,z4,z5,z214,z6]),(0,[z67,z11,z2,z4,z5,z6]),(0,[z0,z1,z934,z4,z5,z6])],[(0,[z0,z1,z2,z4,z935,z6]),(0,[z0,z1,z2,z54,z148,z6]),(0,[z1,z83,z7,z4,z5,z6])],[(0,[z0,z936,z2,z4,z5,z6]),(0,[z449,z0,z1,z4,z15,z6]),(0,[z400,z0,z4,z5,z84,z6]),(0,[z0,z1,z170,z112,z5,z6])],[(0,[z0,z1,z2,z937,z5,z6]),(0,[z269,z30,z2,z4,z5,z6]),(0,[z0,z938,z2,z4,z5,z6]),(0,[z939,z0,z2,z4,z5,z6]),(0,[z196,z1,z2,z245,z5,z6]),(0,[z0,z1,z4,z5,z6,z940])],[(0,[z86,z1,z2,z4,z159,z6]),(0,[z79,z2,z115,z408,z5,z6]),(0,[z400,z0,z204,z4,z5,z6]),(0,[z0,z1,z2,z4,z124,z91]),(0,[z0,z1,z2,z4,z5,z732])],[(0,[z0,z10,z166,z4,z5,z6]),(0,[z0,z1,z2,z941,z5,z6])],[(0,[z26,z0,z2,z4,z217,z6]),(0,[z0,z1,z2,z213,z5,z6]),(0,[z0,z37,z2,z4,z134,z6]),(0,[z0,z1,z4,z5,z6,z942])],[(0,[z400,z0,z2,z4,z5,z6]),(0,[z0,z1,z943,z4,z570,z6]),(0,[z0,z1,z2,z944,z5,z6])],[(0,[z78,z2,z205,z4,z5,z6]),(0,[z0,z1,z4,z5,z6,z945]),(0,[z1,z2,z946,z4,z5,z6]),(0,[z0,z303,z2,z4,z27,z6]),(0,[z947,z0,z1,z4,z5,z6]),(0,[z0,z1,z106,z4,z124,z6])],[(0,[z86,z78,z94,z4,z5,z6]),(0,[z71,z1,z2,z4,z302,z6]),(0,[z0,z1,z736,z4,z5,z6]),(0,[z0,z1,z2,z224,z5,z6])],[(0,[z102,z10,z11,z4,z5,z6]),(0,[z0,z1,z2,z4,z27,z91])],[(1,[z0,z801,z4,z5,z6]),(0,[z0,z1,z2,z18,z570,z6])],[(0,[z1,z2,z465,z4,z5,z6]),(0,[z0,z1,z2,z948,z5,z6]),(0,[z0,z1,z2,z112,z6,z580])]],
   [[(0,[z78,z126,z166,z4,z5,z6]),(0,[z0,z454,z2,z4,z5,z6]),(0,[z0,z1,z2,z5,z814,z19])],[(0,[z0,z1,z127,z4,z5,z6]),(0,[z1,z127,z4,z5,z80,z6]),(0,[z0,z949,z2,z4,z5,z6]),(0,[z0,z950,z2,z4,z5,z6]),(0,[z1,z2,z4,z5,z951,z6]),(0,[z319,z2,z4,z5,z27,z6]),(0,[z137,z0,z1,z2,z4,z39])],[(0,[z0,z1,z2,z952,z5,z6]),(0,[z953,z0,z1,z2,z4,z6]),(0,[z0,z954,z2,z4,z5,z6])],[(0,[z0,z1,z955,z4,z148,z6]),(0,[z85,z572,z2,z4,z5,z24]),(0,[z0,z1,z93,z4,z302,z6])],[(0,[z126,z2,z4,z5,z172,z6]),(0,[z76,z1,z2,z4,z5,z6]),(0,[z319,z2,z4,z5,z41,z6])],[(0,[z0,z1,z956,z4,z5,z6]),(0,[z957,z0,z1,z2,z4,z6]),(0,[z712,z0,z1,z4,z5,z6]),(0,[z0,z1,z2,z958,z5,z6]),(0,[z89,z1,z2,z263,z5,z6]),(0,[z0,z959,z2,z4,z5,z6])],[(0,[z0,z1,z2,z960,z5,z6]),(0,[z0,z2,z961,z4,z5,z6]),(0,[z0,z1,z2,z153,z439,z6]),(0,[z0,z1,z2,z224,z6,z39])],[(0,[z0,z1,z2,z4,z962,z6]),(0,[z75,z0,z289,z2,z5,z6])],[(0,[z0,z2,z4,z180,z963,z6]),(0,[z0,z1,z186,z106,z5,z6]),(0,[z246,z1,z4,z5,z84,z6]),(0,[z0,z1,z120,z238,z5,z6])],[(0,[z26,z0,z94,z4,z5,z6]),(0,[z49,z26,z0,z4,z5,z6])],[(0,[z364,z23,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z964,z6]),(0,[z1,z2,z4,z69,z507,z6]),(0,[z70,z0,z2,z4,z217,z44]),(0,[z118,z0,z1,z2,z5,z91]),(0,[z118,z169,z1,z2,z5,z19]),(0,[z0,z454,z2,z4,z6,z39])],[(0,[z0,z1,z4,z5,z965,z6]),(0,[z0,z1,z4,z5,z966,z6]),(0,[z242,z1,z4,z5,z633,z20])],[(0,[z71,z310,z2,z4,z5,z6]),(0,[z0,z1,z2,z967,z5,z6]),(0,[z0,z968,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z969]),(0,[z1,z2,z465,z112,z5,z6])],[],[(0,[z0,z1,z2,z4,z970,z6]),(0,[z79,z1,z2,z115,z148,z6]),(0,[z0,z1,z416,z4,z582,z6]),(0,[z85,z364,z2,z4,z5,z6]),(0,[z0,z37,z2,z4,z5,z6]),(0,[z971,z1,z2,z4,z5,z6]),(0,[z323,z0,z1,z2,z154,z6])],[(0,[z0,z2,z4,z5,z972,z6])]],
   [[(0,[z0,z1,z973,z4,z5,z6]),(0,[z0,z1,z2,z5,z6,z974]),(0,[z0,z1,z577,z2,z5,z6]),(0,[z75,z1,z2,z4,z125,z6]),(0,[z0,z1,z2,z975,z5,z6])],[(0,[z229,z1,z2,z4,z5,z6]),(0,[z78,z0,z144,z4,z5,z6]),(0,[z0,z976,z2,z4,z5,z6]),(0,[z977,z0,z1,z4,z5,z6]),(0,[z0,z295,z2,z4,z382,z6]),(0,[z75,z0,z1,z2,z33,z6])],[(0,[z0,z1,z2,z451,z5,z6]),(0,[z75,z0,z1,z4,z271,z6]),(0,[z111,z0,z1,z2,z114,z6]),(0,[z0,z1,z14,z4,z180,z6]),(0,[z0,z1,z14,z367,z124,z6]),(0,[z1,z2,z4,z125,z6,z39]),(0,[z76,z1,z257,z4,z5,z6]),(0,[z0,z289,z2,z61,z5,z6])],[(0,[z269,z2,z4,z5,z80,z6]),(0,[z0,z4,z5,z65,z271,z6]),(0,[z0,z1,z114,z5,z6,z273])],[(0,[z0,z978,z2,z4,z5,z6]),(0,[z0,z979,z2,z4,z148,z6]),(0,[z0,z1,z2,z4,z980,z6]),(0,[z0,z1,z2,z4,z981,z6]),(0,[z982,z1,z2,z4,z5,z6]),(0,[z75,z0,z2,z4,z478,z6]),(0,[z75,z0,z1,z2,z51,z52]),(0,[z931,z1,z2,z4,z5,z6])],[(0,[z0,z1,z983,z2,z5,z6])],[(0,[z0,z984,z2,z4,z5,z6]),(0,[z0,z2,z4,z217,z6,z44]),(0,[z0,z1,z170,z4,z134,z6])],[(0,[z86,z0,z1,z419,z5,z6]),(0,[z0,z1,z4,z5,z6,z43]),(0,[z0,z407,z2,z61,z5,z6]),(0,[z0,z1,z14,z4,z124,z6])],[(0,[z29,z1,z421,z4,z5,z6]),(0,[z985,z0,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z986,z6]),(0,[z0,z2,z4,z5,z769,z6])],[(0,[z0,z1,z987,z4,z5,z6]),(0,[z1,z93,z4,z5,z6,z24]),(0,[z0,z347,z2,z4,z360,z6])],[(0,[z1,z95,z4,z5,z6,z639]),(0,[z1,z2,z4,z64,z740,z6]),(0,[z212,z0,z1,z2,z5,z19]),(0,[z309,z1,z14,z4,z5,z6])],[(0,[z78,z126,z421,z4,z5,z6]),(0,[z76,z1,z2,z54,z5,z6]),(0,[z26,z196,z1,z4,z5,z6]),(0,[z0,z2,z4,z5,z41,z386]),(0,[z988,z1,z2,z4,z5,z6]),(0,[z169,z289,z2,z4,z5,z6])],[(0,[z0,z989,z2,z4,z5,z6]),(0,[z29,z1,z2,z4,z159,z6]),(0,[z86,z1,z371,z4,z5,z6]),(0,[z0,z343,z2,z4,z302,z6]),(0,[z0,z1,z4,z5,z84,z502]),(0,[z323,z0,z1,z2,z139,z6]),(0,[z103,z0,z1,z577,z5,z6])],[(0,[z0,z1,z14,z4,z223,z6])],[(0,[z0,z1,z2,z990,z5,z6]),(0,[z0,z1,z2,z991,z5,z6]),(0,[z1,z2,z4,z5,z6,z992]),(0,[z1,z577,z993,z2,z5,z6])]],
   [[(0,[z994,z1,z2,z4,z5,z6]),(0,[z132,z407,z2,z4,z5,z6])],[(0,[z167,z2,z18,z465,z5,z6]),(0,[z0,z1,z995,z4,z5,z6]),(0,[z178,z0,z2,z4,z769,z6]),(0,[z75,z0,z1,z106,z154,z6])],[(0,[z1,z127,z7,z4,z5,z6]),(0,[z996,z0,z2,z4,z5,z6]),(0,[z0,z1,z997,z4,z5,z6]),(0,[z832,z1,z2,z379,z5,z6]),(0,[z0,z998,z2,z4,z5,z6])],[(0,[z1,z158,z2,z298,z5,z6]),(0,[z999,z1,z2,z4,z5,z6]),(0,[z229,z10,z11,z4,z5,z6])],[(0,[z1,z2,z54,z5,z6,z288]),(0,[z75,z0,z2,z4,z65,z6]),(0,[z1000,z1,z2,z4,z5,z6]),(0,[z1001,z1,z2,z4,z5,z6])],[(0,[z1002,z0,z1,z4,z5,z6]),(0,[z0,z2,z4,z5,z1003,z6]),(0,[z0,z1,z4,z5,z1004,z6]),(0,[z89,z1,z204,z4,z5,z6]),(1,[z0,z1,z2,z154,z91]),(0,[z0,z1,z1005,z4,z5,z6])],[(0,[z29,z174,z94,z4,z5,z6]),(0,[z0,z1,z2,z4,z1006,z6]),(0,[z86,z0,z347,z4,z5,z6]),(0,[z0,z1007,z2,z4,z5,z6])],[(0,[z364,z30,z2,z4,z5,z6]),(0,[z381,z0,z2,z4,z5,z44])],[(0,[z86,z1,z815,z4,z5,z6]),(0,[z0,z1,z1008,z4,z5,z6])],[(0,[z0,z1,z2,z1009,z5,z6]),(0,[z0,z303,z2,z18,z5,z6])],[(0,[z0,z1,z2,z1010,z5,z6]),(0,[z1011,z0,z2,z4,z5,z6]),(0,[z0,z1,z365,z4,z5,z6])],[(0,[z0,z305,z11,z4,z5,z6]),(0,[z111,z0,z1,z2,z52,z6])],[(0,[z79,z128,z2,z4,z5,z6]),(0,[z1,z14,z4,z124,z125,z6])],[(0,[z0,z1,z2,z4,z1012,z6]),(0,[z40,z174,z1,z4,z5,z6]),(0,[z0,z1,z116,z5,z6,z19]),(0,[z0,z1,z2,z4,z64,z91]),(0,[z0,z2,z4,z5,z478,z6])],[(0,[z276,z0,z4,z13,z5,z6])],[(0,[z1,z989,z2,z4,z5,z6]),(0,[z246,z1,z93,z4,z5,z6]),(1,[z1,z2,z4,z5,z796]),(0,[z0,z1,z1013,z4,z5,z6]),(0,[z1,z2,z4,z5,z1014,z6]),(0,[z323,z0,z1,z2,z5,z91]),(0,[z1015,z1,z2,z4,z5,z6])]],
   [[(0,[z29,z2,z4,z571,z5,z6]),(0,[z0,z1,z2,z1016,z5,z6]),(0,[z0,z1,z2,z391,z302,z6]),(0,[z0,z1,z2,z4,z1017,z6])],[(0,[z0,z1,z1018,z4,z5,z6])],[(0,[z426,z1,z2,z54,z5,z6]),(0,[z1019,z0,z1,z2,z5,z6]),(0,[z1020,z1,z2,z4,z5,z6]),(0,[z1021,z1,z2,z4,z5,z6]),(0,[z0,z347,z2,z419,z5,z6]),(0,[z169,z1,z142,z4,z5,z6])],[(0,[z1,z1022,z2,z4,z5,z6]),(0,[z126,z310,z2,z4,z5,z6]),(0,[z0,z1023,z2,z4,z5,z6]),(0,[z23,z248,z2,z4,z64,z6]),(0,[z0,z1,z2,z153,z5,z91])],[(0,[z174,z310,z158,z4,z5,z6]),(0,[z174,z0,z1,z367,z5,z6]),(0,[z1024,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z514,z5,z6]),(0,[z0,z1,z2,z4,z1025,z6]),(0,[z133,z1,z170,z4,z5,z6]),(0,[z118,z0,z289,z2,z5,z19])],[(0,[z0,z1,z2,z4,z5,z1026])],[],[(0,[z0,z1,z2,z4,z1027,z6]),(0,[z0,z1,z2,z1028,z5,z6]),(0,[z0,z1,z2,z419,z360,z6])],[(0,[z26,z0,z1,z4,z382,z6]),(0,[z1029,z1,z2,z4,z5,z6]),(0,[z0,z11,z801,z4,z5,z6]),(0,[z0,z1,z204,z213,z5,z6]),(0,[z0,z1,z106,z4,z180,z6]),(0,[z0,z1,z2,z4,z472,z6]),(0,[z1030,z0,z2,z4,z5,z6])],[(0,[z404,z2,z4,z5,z6,z44]),(0,[z0,z1,z2,z429,z112,z6]),(0,[z1031,z1,z2,z4,z5,z6]),(0,[z0,z1,z4,z382,z6,z20]),(0,[z242,z246,z1,z4,z5,z6]),(0,[z75,z0,z1,z170,z5,z6])],[(0,[z0,z1,z1032,z4,z5,z6]),(0,[z86,z1,z95,z4,z5,z6]),(0,[z10,z11,z7,z4,z5,z6])],[(0,[z0,z1033,z2,z4,z5,z6]),(0,[z1034,z0,z1,z4,z5,z6]),(0,[z1,z2,z1035,z4,z5,z6]),(0,[z1,z2,z4,z5,z6,z1036]),(0,[z786,z1,z2,z4,z5,z6]),(0,[z246,z1,z14,z4,z5,z6]),(0,[z1,z2,z153,z4,z125,z6]),(0,[z0,z1,z2,z245,z382,z6])],[(0,[z364,z0,z2,z4,z5,z6]),(0,[z0,z2,z4,z5,z65,z6]),(0,[z102,z1,z421,z4,z5,z6]),(1,[z1,z2,z828,z5,z6]),(0,[z1037,z0,z1,z4,z5,z6]),(0,[z0,z1,z4,z5,z1038,z6])],[(0,[z287,z1,z2,z4,z5,z6]),(0,[z0,z104,z2,z13,z5,z6])],[(0,[z86,z572,z2,z4,z5,z6]),(0,[z26,z0,z3,z4,z5,z6])]],
   [[],[(0,[z26,z0,z2,z4,z274,z6])],[(0,[z1,z2,z828,z4,z5,z6]),(0,[z0,z1,z1039,z4,z5,z6]),(0,[z47,z1,z2,z4,z740,z6]),(0,[z1040,z1,z2,z4,z5,z6]),(0,[z0,z1,z344,z238,z5,z6])],[(0,[z0,z1,z2,z4,z1041,z6]),(0,[z79,z163,z1,z4,z5,z6]),(0,[z42,z0,z2,z4,z27,z6]),(0,[z491,z1,z2,z153,z4,z6])],[(0,[z86,z0,z1,z367,z5,z6]),(0,[z364,z2,z4,z5,z80,z6]),(0,[z1042,z1,z2,z4,z5,z6]),(0,[z381,z0,z1,z2,z4,z39])],[(0,[z0,z1043,z2,z4,z5,z6]),(0,[z78,z404,z2,z4,z5,z6]),(0,[z17,z221,z1,z4,z5,z6]),(0,[z89,z1,z2,z4,z293,z6])],[(0,[z17,z1,z2,z4,z5,z6]),(0,[z1,z2,z4,z5,z214,z796]),(0,[z1044,z1,z2,z4,z5,z6]),(0,[z742,z1,z2,z4,z5,z6])],[(0,[z1,z2,z4,z159,z6,z24]),(0,[z319,z276,z1,z4,z5,z6])],[(0,[z1045,z0,z2,z4,z5,z6]),(0,[z0,z2,z4,z243,z27,z6]),(0,[z1046,z0,z1,z4,z5,z6]),(0,[z491,z1,z120,z4,z5,z6])],[(0,[z29,z30,z2,z4,z5,z6])],[(0,[z0,z1,z4,z5,z1047,z6]),(0,[z0,z1,z2,z4,z5,z314])],[(0,[z85,z1,z2,z4,z5,z639]),(0,[z0,z1,z2,z4,z1048,z6]),(0,[z1049,z1,z2,z4,z5,z6]),(0,[z70,z0,z2,z4,z5,z751])],[(0,[z0,z1,z2,z4,z5,z1050]),(0,[z0,z1,z2,z1051,z5,z6]),(0,[z167,z0,z2,z346,z5,z6]),(0,[z287,z1,z257,z4,z5,z6]),(0,[z118,z111,z0,z1,z2,z6]),(0,[z0,z1,z2,z4,z1052,z6])],[(0,[z0,z1,z1053,z4,z5,z6]),(0,[z0,z1,z2,z4,z740,z6]),(0,[z1,z1054,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z1055,z6]),(0,[z111,z0,z1,z2,z4,z51])],[(0,[z67,z1,z2,z4,z5,z6]),(0,[z323,z0,z1,z2,z80,z6]),(0,[z1056,z0,z1,z4,z5,z6]),(0,[z319,z2,z94,z4,z5,z6])]],
   [[(0,[z0,z166,z4,z5,z27,z6]),(0,[z0,z1057,z2,z4,z5,z6]),(0,[z0,z2,z4,z5,z6,z1058])],[(0,[z336,z0,z1,z4,z5,z20]),(0,[z0,z1,z2,z1059,z5,z6]),(0,[z1,z2,z4,z5,z1060,z6]),(0,[z0,z1,z2,z1061,z5,z6]),(0,[z0,z12,z365,z4,z139,z6]),(0,[z242,z0,z4,z5,z376,z20]),(0,[z0,z138,z2,z238,z5,z6])],[(0,[z1062,z0,z1,z4,z5,z6]),(0,[z1,z158,z2,z391,z5,z6]),(0,[z0,z1063,z2,z4,z5,z6])],[(0,[z687,z0,z2,z4,z5,z44]),(0,[z0,z166,z4,z5,z41,z6]),(0,[z0,z1,z1064,z4,z5,z6]),(0,[z40,z1,z4,z5,z214,z6]),(0,[z70,z0,z60,z4,z5,z44])],[(0,[z0,z339,z4,z5,z15,z6]),(0,[z0,z1065,z2,z4,z5,z6]),(0,[z75,z0,z1,z4,z8,z6])],[(0,[z0,z1,z440,z114,z5,z6]),(0,[z0,z11,z204,z4,z5,z6]),(0,[z0,z1,z4,z5,z771,z6])],[(0,[z510,z126,z2,z4,z5,z6]),(0,[z1,z2,z1066,z4,z5,z6]),(0,[z76,z1,z2,z4,z5,z91])],[(0,[z0,z1,z93,z514,z5,z6]),(0,[z0,z1,z1067,z4,z5,z6])],[(0,[z0,z1,z2,z4,z582,z6]),(0,[z0,z1,z4,z5,z6,z1068]),(0,[z0,z1,z257,z4,z5,z314]),(0,[z75,z0,z1,z2,z154,z314])],[(0,[z0,z1,z2,z4,z69,z324]),(0,[z0,z1,z2,z213,z293,z6]),(0,[z349,z0,z1,z4,z5,z20])],[(0,[z79,z269,z2,z4,z5,z6]),(0,[z1,z2,z828,z54,z5,z6]),(0,[z0,z2,z451,z1069,z5,z6]),(0,[z364,z67,z2,z4,z5,z6]),(0,[z1,z2,z4,z5,z1070,z6]),(0,[z76,z1,z106,z4,z5,z6]),(0,[z335,z1,z344,z4,z5,z6])],[(0,[z0,z166,z94,z4,z5,z6]),(0,[z1071,z1,z2,z4,z5,z6]),(0,[z0,z105,z2,z213,z5,z6]),(0,[z133,z37,z2,z4,z5,z6])],[(0,[z29,z0,z204,z4,z5,z6]),(0,[z0,z1,z2,z1072,z5,z6]),(0,[z0,z1,z2,z4,z1073,z6]),(0,[z0,z1,z2,z1074,z5,z6]),(0,[z1075,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z224,z5,z39])],[(0,[z0,z2,z3,z4,z5,z6]),(0,[z102,z1,z14,z4,z5,z6]),(0,[z36,z1,z4,z5,z8,z6]),(0,[z0,z37,z142,z4,z5,z6]),(0,[z111,z0,z1076,z2,z4,z6])],[(0,[z78,z126,z144,z4,z5,z6]),(0,[z336,z1,z2,z4,z5,z24])],[(0,[z0,z1,z129,z4,z5,z6]),(0,[z1077,z1,z2,z4,z5,z6]),(0,[z1078,z0,z1,z2,z4,z6])]],
   [[(0,[z1,z2,z4,z5,z796,z24]),(0,[z1079,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z61,z5,z52])],[(0,[z0,z1,z2,z4,z1080,z6]),(0,[z0,z1081,z2,z4,z5,z6]),(0,[z0,z2,z907,z13,z5,z6]),(0,[z167,z0,z2,z18,z570,z6]),(0,[z0,z1082,z2,z4,z5,z6])],[(0,[z1083,z1,z2,z4,z5,z6]),(0,[z75,z1,z2,z4,z507,z6]),(0,[z0,z1,z1084,z4,z5,z6]),(0,[z0,z1,z4,z5,z1085,z6])],[(0,[z1,z2,z451,z54,z5,z6]),(0,[z0,z1,z4,z823,z15,z6]),(0,[z0,z1086,z2,z4,z5,z6]),(0,[z335,z1,z120,z4,z5,z6])],[(0,[z0,z1,z1087,z4,z5,z6]),(0,[z0,z347,z2,z4,z5,z6]),(0,[z2,z4,z5,z125,z478,z6]),(0,[z0,z289,z170,z4,z5,z6])],[(0,[z29,z572,z2,z4,z5,z6]),(0,[z0,z1,z2,z112,z52,z39])],[(0,[z126,z1,z2,z4,z302,z6]),(0,[z1,z1088,z2,z4,z5,z6]),(0,[z1,z2,z4,z5,z6,z633]),(0,[z85,z40,z1,z4,z5,z24]),(0,[z40,z196,z1,z4,z5,z6]),(0,[z1089,z1,z2,z4,z5,z6]),(0,[z0,z322,z11,z4,z5,z6]),(0,[z103,z0,z1,z186,z130,z6])],[(0,[z1,z1090,z2,z4,z5,z6])],[(0,[z0,z2,z4,z1091,z5,z6]),(0,[z0,z1,z2,z4,z1092,z6]),(0,[z1,z158,z93,z4,z5,z6]),(0,[z0,z1,z2,z153,z73,z6]),(0,[z1093,z0,z2,z451,z5,z6]),(0,[z701,z0,z1,z186,z5,z6]),(0,[z1094,z0,z2,z4,z5,z6]),(0,[z491,z1,z2,z224,z5,z6])],[(0,[z1095,z0,z1,z4,z5,z6]),(0,[z335,z138,z2,z4,z5,z6])],[(0,[z0,z1,z416,z4,z5,z6]),(0,[z0,z1096,z2,z4,z5,z6]),(0,[z1,z129,z4,z5,z80,z6]),(0,[z0,z1,z2,z4,z360,z6]),(0,[z0,z2,z4,z5,z6,z1097])],[(0,[z1,z2,z4,z5,z6,z195]),(0,[z0,z1098,z2,z4,z5,z6]),(0,[z128,z2,z4,z54,z5,z6]),(0,[z0,z1,z282,z61,z5,z6]),(0,[z67,z2,z4,z5,z6,z44]),(0,[z0,z1099,z2,z4,z180,z6]),(0,[z111,z0,z1100,z2,z4,z6])],[(0,[z86,z450,z1,z4,z5,z6]),(0,[z85,z2,z4,z5,z117,z24]),(0,[z1,z2,z4,z5,z803,z6]),(0,[z400,z0,z14,z4,z5,z6])],[(0,[z654,z0,z94,z4,z5,z6]),(0,[z0,z1,z113,z114,z5,z6])],[],[(0,[z78,z0,z2,z317,z5,z6]),(0,[z528,z1,z158,z4,z5,z6]),(0,[z36,z2,z4,z5,z27,z6]),(0,[z67,z1,z2,z263,z5,z6]),(0,[z242,z0,z1,z245,z5,z20]),(0,[z0,z454,z2,z238,z5,z6])]],
   [[(0,[z0,z1101,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z4,z5,z6,z1102]),(0,[z0,z2,z4,z5,z1103,z6]),(0,[z0,z343,z2,z514,z5,z6]),(0,[z26,z0,z2,z213,z5,z6]),(0,[z0,z1,z1104,z4,z5,z6])],[(0,[z0,z1,z2,z4,z1105,z6]),(0,[z0,z1,z818,z4,z5,z6]),(0,[z0,z1,z2,z1106,z5,z6]),(0,[z0,z1,z2,z4,z6,z777])],[(0,[z554,z0,z94,z4,z5,z6]),(0,[z29,z2,z4,z22,z5,z6]),(0,[z78,z2,z515,z4,z5,z6]),(0,[z0,z1107,z2,z4,z5,z6])],[(0,[z78,z1,z127,z4,z5,z6]),(0,[z0,z105,z2,z4,z5,z699]),(0,[z1108,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z153,z338,z6])],[(0,[z0,z1,z1109,z4,z5,z6]),(0,[z85,z269,z2,z4,z5,z6]),(0,[z76,z1,z2,z4,z80,z6]),(0,[z0,z1,z1110,z4,z5,z6])],[(0,[z29,z446,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z1111,z6]),(0,[z0,z1,z1112,z4,z5,z6]),(0,[z71,z1,z2,z4,z5,z214])],[(0,[z0,z303,z2,z13,z5,z6]),(0,[z276,z1,z4,z5,z6,z195])],[(0,[z0,z1,z1113,z4,z5,z6]),(0,[z0,z10,z1,z4,z130,z6]),(0,[z0,z347,z4,z5,z6,z20]),(0,[z75,z77,z0,z1,z2,z6])],[(0,[z0,z1,z93,z4,z582,z6]),(0,[z0,z1,z2,z13,z5,z91]),(0,[z1,z2,z4,z5,z6,z1114])],[(0,[z0,z2,z4,z5,z6,z1115]),(0,[z0,z1,z2,z4,z1116,z6]),(0,[z0,z1,z1117,z2,z5,z6]),(0,[z0,z12,z2,z4,z100,z6]),(0,[z0,z1,z244,z114,z5,z6]),(0,[z0,z1,z1118,z4,z5,z6]),(0,[z323,z0,z1,z819,z5,z6])],[(0,[z29,z67,z2,z4,z5,z6]),(0,[z0,z1,z2,z1119,z5,z6]),(0,[z188,z1,z2,z4,z382,z6]),(0,[z1120,z1,z2,z4,z5,z6]),(0,[z323,z1121,z1,z2,z5,z6]),(0,[z1122,z0,z1,z4,z5,z6])],[],[(0,[z0,z1,z2,z4,z1123,z6]),(0,[z0,z1,z2,z4,z6,z1124]),(0,[z323,z0,z825,z2,z5,z6])],[]],
   [[(0,[z0,z1125,z1,z2,z5,z6]),(0,[z1,z690,z2,z54,z5,z6]),(0,[z0,z572,z2,z4,z302,z6]),(0,[z319,z12,z2,z4,z5,z6]),(0,[z1126,z0,z2,z4,z5,z6])],[(0,[z0,z1,z1127,z4,z5,z6]),(0,[z0,z1,z1128,z4,z5,z6]),(0,[z977,z0,z1,z379,z5,z6])],[(0,[z70,z0,z2,z213,z5,z44]),(0,[z319,z1,z4,z5,z6,z43]),(0,[z1129,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z419,z5,z6]),(0,[z491,z1,z344,z4,z5,z6])],[(0,[z40,z1,z30,z4,z5,z6]),(0,[z0,z1,z2,z4,z1130,z6]),(0,[z0,z1,z2,z1131,z5,z6]),(0,[z103,z0,z1,z736,z5,z6]),(0,[z335,z1,z2,z224,z5,z6])],[(0,[z0,z1,z2,z451,z80,z6]),(0,[z1,z1132,z2,z4,z5,z6])],[(0,[z0,z1,z1133,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z1134]),(0,[z0,z1,z2,z4,z5,z777])],[(0,[z133,z1,z2,z4,z472,z6]),(0,[z0,z1,z2,z5,z134,z19])],[(0,[z0,z295,z2,z4,z360,z6]),(0,[z111,z0,z1,z2,z153,z6]),(0,[z335,z454,z2,z4,z5,z6])],[(0,[z1135,z0,z2,z4,z5,z6]),(0,[z349,z0,z1,z2,z5,z19])],[(0,[z1136,z0,z1,z4,z5,z6]),(0,[z0,z1,z2,z4,z6,z1137]),(0,[z196,z10,z1,z4,z5,z6]),(0,[z1,z2,z1138,z4,z5,z6]),(0,[z38,z0,z1,z2,z4,z777])],[],[(0,[z0,z204,z4,z5,z6,z44]),(0,[z0,z577,z1139,z2,z5,z6]),(0,[z309,z259,z2,z4,z5,z6]),(0,[z0,z2,z4,z5,z1140,z6])],[(0,[z0,z1,z1141,z4,z5,z6]),(0,[z1142,z0,z1,z4,z5,z6])],[(0,[z78,z0,z2,z4,z217,z6]),(0,[z176,z1,z2,z54,z5,z6]),(0,[z1,z2,z4,z5,z740,z6])],[(0,[z0,z12,z166,z4,z5,z6]),(0,[z0,z1,z1143,z4,z5,z6]),(0,[z1,z2,z153,z4,z507,z6]),(0,[z0,z2,z4,z5,z963,z6])],[(0,[z0,z1,z747,z4,z5,z6]),(0,[z67,z1,z204,z4,z5,z6]),(0,[z187,z407,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z731,z6]),(0,[z0,z1144,z2,z4,z5,z6])]],
   [[(0,[z78,z989,z2,z4,z5,z6]),(0,[z0,z248,z4,z5,z271,z6]),(0,[z0,z1,z2,z13,z570,z6]),(0,[z1145,z1,z2,z4,z5,z6]),(0,[z111,z0,z1,z2,z18,z6]),(0,[z0,z2,z4,z5,z6,z1146]),(0,[z287,z1,z2,z4,z5,z91]),(0,[z0,z1,z2,z153,z224,z6])],[(0,[z310,z158,z2,z4,z5,z6]),(0,[z269,z404,z2,z4,z5,z6]),(0,[z0,z1,z2,z298,z5,z6]),(0,[z85,z1,z2,z4,z302,z24]),(0,[z26,z0,z329,z4,z5,z6]),(0,[z0,z1,z2,z263,z5,z6]),(0,[z276,z0,z4,z5,z27,z6]),(0,[z323,z0,z1,z2,z27,z6]),(0,[z0,z1147,z2,z4,z5,z6]),(0,[z491,z138,z2,z4,z5,z6])],[(0,[z1,z127,z95,z4,z5,z6]),(0,[z1,z1148,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z1149,z6]),(0,[z70,z2,z4,z5,z195,z44]),(0,[z133,z1,z2,z5,z6,z19])],[(0,[z0,z1,z2,z4,z5,z1150]),(0,[z500,z126,z2,z4,z5,z6]),(0,[z0,z1151,z2,z4,z5,z6]),(0,[z399,z103,z0,z186,z5,z6])],[(0,[z0,z343,z2,z4,z582,z6]),(0,[z1152,z1,z2,z4,z5,z6]),(0,[z276,z0,z4,z5,z41,z6]),(0,[z0,z1,z83,z4,z130,z6]),(0,[z287,z1,z106,z4,z5,z6])],[(0,[z0,z1,z801,z4,z5,z6])],[(0,[z323,z0,z1,z2,z51,z6])],[(0,[z248,z2,z4,z5,z80,z6]),(0,[z10,z1,z7,z4,z5,z6]),(0,[z0,z11,z4,z5,z6,z210]),(0,[z0,z1,z2,z1153,z5,z6]),(0,[z0,z1154,z2,z4,z5,z6]),(0,[z242,z0,z1,z4,z5,z732]),(0,[z76,z303,z2,z4,z5,z6])],[(0,[z1,z158,z421,z4,z5,z6]),(0,[z1155,z1,z2,z4,z5,z6]),(0,[z0,z12,z2,z4,z139,z6]),(0,[z0,z1156,z2,z4,z5,z6]),(0,[z0,z1157,z2,z4,z5,z6])],[(0,[z1,z1158,z2,z4,z5,z6])],[(0,[z174,z1,z127,z4,z5,z6]),(0,[z86,z310,z2,z4,z5,z6]),(0,[z0,z1,z1159,z4,z5,z6]),(0,[z26,z0,z4,z5,z334,z6]),(0,[z0,z1,z1160,z4,z5,z6]),(0,[z111,z0,z1,z2,z4,z6]),(0,[z1,z2,z4,z5,z6,z1161])],[(0,[z0,z1,z2,z4,z15,z91]),(0,[z0,z1,z2,z1162,z5,z6])],[(0,[z0,z1,z2,z1163,z5,z6]),(0,[z0,z1,z116,z4,z5,z6]),(0,[z23,z269,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z1164]),(0,[z1165,z1,z2,z4,z5,z6]),(0,[z0,z1,z4,z5,z732,z20]),(0,[z0,z1,z2,z112,z731,z6])],[(0,[z305,z1,z95,z4,z5,z6]),(0,[z1,z270,z158,z4,z5,z6]),(0,[z1,z158,z2,z4,z159,z6]),(0,[z0,z1166,z2,z4,z5,z6]),(0,[z132,z399,z2,z4,z5,z6]),(0,[z38,z0,z1,z2,z238,z39])],[(0,[z497,z1,z2,z4,z80,z6])],[(0,[z1167,z0,z2,z4,z5,z6]),(0,[z0,z1,z2,z1168,z5,z6]),(0,[z399,z103,z0,z4,z5,z6]),(0,[z0,z1,z106,z4,z15,z6]),(0,[z0,z295,z2,z419,z5,z6]),(0,[z0,z1,z2,z4,z134,z6])]],
   [[(0,[z1,z365,z4,z5,z507,z6]),(0,[z1169,z1,z2,z4,z5,z6]),(0,[z0,z1,z83,z4,z5,z84]),(0,[z0,z1,z106,z4,z5,z314])],[(0,[z0,z1,z1170,z4,z5,z6]),(0,[z128,z163,z0,z4,z5,z6]),(0,[z250,z1,z2,z4,z64,z6])],[(0,[z126,z989,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z1171,z6])],[(0,[z0,z1,z1172,z4,z5,z6]),(0,[z0,z339,z4,z114,z5,z6]),(0,[z79,z1,z2,z115,z5,z6]),(0,[z23,z1,z4,z64,z271,z6]),(0,[z640,z0,z2,z4,z27,z6]),(0,[z1173,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z5,z52,z260])],[(0,[z269,z2,z95,z4,z5,z6]),(0,[z40,z1,z4,z5,z80,z6]),(0,[z196,z1,z83,z4,z5,z6])],[(0,[z589,z1,z2,z4,z80,z6])],[(0,[z0,z1,z1174,z4,z5,z6]),(0,[z0,z343,z416,z4,z5,z6]),(0,[z17,z167,z2,z4,z5,z6])],[(0,[z0,z1,z1175,z4,z5,z6]),(0,[z0,z1,z2,z391,z582,z6]),(0,[z246,z1,z94,z4,z5,z6]),(0,[z0,z1,z4,z5,z6,z1176]),(0,[z0,z1,z2,z114,z180,z6]),(0,[z323,z0,z1,z2,z5,z52])],[(0,[z246,z1,z95,z4,z5,z6]),(0,[z1,z187,z2,z61,z5,z6]),(0,[z76,z351,z2,z4,z5,z6]),(0,[z0,z1,z120,z4,z69,z6])],[(0,[z1,z2,z171,z54,z5,z6]),(0,[z0,z11,z144,z4,z5,z6]),(0,[z0,z1,z14,z4,z72,z6]),(0,[z0,z2,z408,z5,z6,z19]),(0,[z0,z1,z116,z112,z5,z6]),(0,[z0,z1,z2,z1177,z5,z6]),(0,[z0,z1,z1178,z4,z5,z6]),(0,[z0,z1179,z2,z4,z5,z6]),(0,[z1180,z1,z2,z4,z5,z6]),(0,[z0,z1181,z2,z4,z5,z6]),(0,[z0,z1,z2,z5,z6,z1182])],[(0,[z0,z1,z4,z5,z6,z1183]),(1,[z989,z2,z4,z5,z6]),(0,[z989,z30,z2,z4,z5,z6]),(0,[z0,z1184,z2,z4,z5,z6]),(0,[z0,z1,z2,z1185,z5,z6])],[(0,[z0,z1,z4,z69,z8,z6]),(0,[z0,z1,z2,z4,z1186,z6]),(0,[z103,z0,z1,z186,z180,z6]),(0,[z196,z1,z2,z4,z382,z6]),(0,[z118,z0,z1,z170,z5,z19])],[(0,[z0,z1,z4,z69,z271,z6]),(0,[z0,z1,z2,z1187,z5,z6]),(0,[z0,z347,z2,z245,z5,z6]),(0,[z0,z1,z2,z112,z134,z6])],[(0,[z1188,z1,z2,z4,z5,z6]),(0,[z0,z1,z1189,z4,z5,z6]),(0,[z0,z1,z736,z113,z5,z6]),(0,[z107,z0,z1,z2,z154,z6])],[(0,[z0,z1190,z2,z4,z5,z6]),(0,[z0,z1,z1191,z4,z5,z6]),(0,[z276,z167,z0,z4,z5,z6])],[(0,[z0,z1,z1192,z4,z5,z6]),(0,[z67,z1,z2,z4,z293,z6]),(0,[z0,z1,z2,z367,z5,z6]),(0,[z75,z0,z1,z2,z731,z6]),(0,[z491,z454,z2,z4,z5,z6])]],
   [[(0,[z29,z0,z144,z4,z5,z6]),(0,[z0,z1,z1193,z4,z5,z6]),(0,[z0,z1,z4,z5,z1194,z6]),(0,[z0,z1,z2,z153,z6,z483])],[(0,[z0,z1,z204,z4,z5,z6]),(0,[z67,z105,z2,z4,z5,z6]),(0,[z0,z1195,z2,z4,z5,z6]),(0,[z0,z1196,z2,z4,z5,z6]),(1,[z0,z1,z2,z224,z39])],[(0,[z49,z0,z1,z4,z5,z20])],[(1,[z0,z1,z4,z823,z6]),(0,[z259,z2,z4,z5,z125,z6])],[(0,[z336,z86,z1,z4,z5,z6])],[(0,[z0,z2,z4,z5,z6,z1197]),(0,[z310,z2,z4,z5,z6,z24]),(0,[z0,z1,z165,z4,z124,z6]),(0,[z0,z289,z2,z4,z472,z6])],[(0,[z29,z272,z2,z4,z5,z6]),(0,[z0,z2,z4,z148,z1198,z6]),(0,[z0,z1,z1199,z4,z5,z6]),(0,[z709,z1,z2,z4,z5,z6]),(0,[z0,z259,z14,z4,z124,z6]),(0,[z75,z0,z351,z2,z154,z6]),(0,[z1200,z0,z1,z4,z5,z6])],[(0,[z0,z1,z2,z1201,z5,z6]),(0,[z0,z1,z1202,z4,z5,z6])],[],[(0,[z0,z1,z416,z391,z5,z6]),(0,[z0,z1,z2,z4,z1203,z6]),(0,[z0,z2,z4,z5,z6,z1204])],[(0,[z75,z1,z2,z54,z80,z6]),(0,[z0,z632,z2,z13,z5,z6])],[(0,[z1,z345,z158,z4,z5,z6]),(0,[z79,z1,z2,z828,z5,z6]),(0,[z0,z1,z2,z4,z5,z1205]),(0,[z12,z2,z4,z139,z507,z6]),(0,[z75,z133,z1,z2,z5,z6])],[(0,[z86,z1,z4,z5,z53,z6]),(0,[z0,z10,z4,z5,z652,z6]),(0,[z0,z1,z299,z114,z5,z6]),(0,[z0,z1,z120,z153,z4,z6])],[(0,[z30,z147,z2,z4,z5,z6]),(0,[z103,z0,z1,z346,z5,z6]),(0,[z1206,z1,z2,z4,z5,z6]),(0,[z132,z103,z1,z4,z5,z6])],[(0,[z0,z1,z2,z1207,z5,z6]),(0,[z26,z1,z7,z4,z5,z6]),(0,[z0,z1,z1208,z4,z5,z6])],[(0,[z0,z226,z2,z13,z5,z6]),(0,[z75,z0,z1,z2,z134,z6]),(0,[z0,z1,z2,z4,z1209,z6])]],
   [[(0,[z29,z310,z2,z4,z5,z6]),(0,[z0,z1,z2,z391,z5,z6]),(0,[z0,z1,z2,z115,z148,z6]),(0,[z0,z1,z1210,z4,z5,z6]),(0,[z1211,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z1212,z6]),(0,[z0,z1,z736,z114,z5,z6]),(0,[z0,z1,z2,z4,z1213,z6]),(0,[z315,z0,z1,z2,z4,z39]),(0,[z0,z1100,z2,z4,z5,z6]),(0,[z38,z0,z1,z344,z4,z39])],[(0,[z174,z1,z147,z4,z5,z6]),(0,[z40,z79,z1,z4,z5,z6]),(0,[z111,z0,z1,z2,z115,z6]),(0,[z0,z1,z2,z4,z6,z1214]),(0,[z399,z0,z4,z114,z5,z6]),(0,[z0,z289,z2,z5,z6,z19])],[(0,[z0,z1,z2,z4,z1215,z6]),(0,[z0,z1,z257,z4,z5,z6]),(0,[z75,z0,z1,z2,z154,z6])],[(0,[z0,z2,z379,z13,z5,z6]),(0,[z0,z259,z4,z5,z15,z6])],[(0,[z0,z1,z2,z4,z1216,z6]),(0,[z23,z1,z2,z4,z58,z6]),(0,[z0,z11,z2,z317,z5,z6]),(0,[z0,z1,z4,z130,z6,z20]),(0,[z1217,z0,z1,z4,z5,z6]),(0,[z1218,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z1219,z6])],[(0,[z0,z1,z1220,z4,z5,z6]),(0,[z0,z10,z11,z4,z5,z6]),(0,[z1,z4,z5,z507,z8,z6]),(0,[z137,z0,z1,z4,z5,z20])],[(0,[z0,z1,z1221,z4,z5,z6]),(0,[z1,z127,z4,z54,z5,z6]),(0,[z0,z1,z2,z907,z5,z6]),(0,[z38,z0,z1,z2,z4,z91]),(0,[z0,z1,z2,z4,z6,z268])],[(0,[z0,z1,z2,z1222,z5,z6]),(0,[z242,z0,z339,z4,z5,z6]),(0,[z102,z1,z94,z4,z5,z6]),(0,[z0,z2,z4,z5,z1223,z6]),(0,[z0,z1,z2,z4,z5,z814]),(0,[z0,z1,z2,z224,z69,z6])],[(0,[z102,z1,z95,z4,z5,z6]),(0,[z680,z1,z2,z54,z5,z6]),(0,[z23,z1,z2,z451,z64,z6]),(0,[z85,z1,z2,z4,z5,z796]),(0,[z0,z1,z2,z4,z6,z1224]),(0,[z1225,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z1226,z5,z6])],[(0,[z0,z83,z3,z4,z5,z6]),(0,[z1227,z1,z2,z4,z5,z6]),(0,[z242,z246,z1,z4,z5,z20]),(0,[z0,z1,z1228,z4,z5,z6]),(0,[z0,z1,z2,z61,z5,z281]),(0,[z0,z1,z170,z61,z5,z6]),(0,[z118,z0,z1,z2,z472,z19])],[(0,[z452,z0,z2,z4,z27,z6]),(0,[z0,z1,z1229,z4,z5,z6]),(0,[z1,z2,z4,z5,z1230,z6]),(0,[z1231,z1,z2,z4,z5,z6]),(0,[z133,z1,z2,z112,z5,z6]),(0,[z0,z1,z142,z4,z472,z6])],[(0,[z0,z1,z2,z4,z1232,z6]),(0,[z86,z1,z4,z5,z135,z6]),(0,[z0,z1233,z2,z4,z5,z6]),(0,[z0,z1,z1234,z4,z5,z6])],[(0,[z86,z1,z2,z4,z302,z6])],[(0,[z1,z158,z815,z4,z5,z6]),(0,[z246,z1,z11,z4,z5,z6]),(0,[z0,z1,z204,z4,z293,z6]),(0,[z1,z993,z2,z4,z5,z6]),(0,[z323,z0,z1,z2,z124,z6]),(0,[z2,z4,z5,z6,z376,z633])],[(0,[z0,z1,z1235,z4,z5,z6]),(0,[z0,z10,z1,z4,z382,z6]),(0,[z0,z1,z2,z4,z5,z1236])]],
   [[(0,[z0,z105,z204,z4,z5,z6]),(0,[z1237,z1,z2,z4,z5,z6])],[(0,[z0,z1,z1238,z4,z5,z6]),(0,[z0,z339,z158,z4,z5,z6]),(0,[z0,z295,z2,z4,z5,z6]),(0,[z10,z404,z11,z4,z5,z6]),(0,[z0,z1,z2,z4,z293,z6]),(0,[z0,z1,z204,z263,z5,z6]),(0,[z287,z303,z2,z4,z5,z6])],[],[(0,[z0,z1,z1239,z4,z5,z6]),(0,[z23,z1,z129,z4,z64,z6]),(0,[z1240,z0,z1,z2,z5,z6])],[(0,[z0,z166,z3,z4,z5,z6]),(0,[z1,z2,z4,z5,z125,z6]),(0,[z0,z572,z2,z514,z5,z6]),(0,[z0,z10,z4,z5,z6,z706]),(0,[z704,z0,z1,z4,z15,z6])],[(0,[z70,z0,z2,z4,z5,z585]),(0,[z0,z2,z408,z4,z5,z6]),(0,[z78,z0,z2,z4,z274,z6]),(0,[z364,z2,z95,z4,z5,z6]),(0,[z1,z158,z4,z5,z6,z415]),(0,[z0,z10,z3,z4,z5,z6]),(0,[z111,z0,z1,z2,z154,z6]),(0,[z38,z0,z1,z2,z4,z39])],[(0,[z0,z1,z93,z4,z5,z6]),(0,[z1,z2,z4,z1241,z5,z6]),(0,[z1242,z1,z2,z4,z5,z6]),(0,[z1,z7,z4,z5,z6,z20])],[(0,[z229,z30,z2,z4,z5,z6]),(0,[z400,z0,z94,z4,z5,z6]),(1,[z0,z1,z2,z134,z19])],[(0,[z0,z12,z2,z4,z58,z6]),(0,[z400,z0,z95,z4,z5,z6]),(0,[z0,z1,z1243,z4,z5,z6]),(0,[z26,z0,z490,z4,z5,z6]),(0,[z0,z1,z1244,z4,z5,z6])],[(0,[z1,z30,z127,z4,z5,z6]),(0,[z0,z1,z1245,z4,z5,z6]),(0,[z269,z2,z4,z54,z5,z6]),(0,[z0,z1,z2,z4,z1246,z6])],[(0,[z0,z1247,z2,z4,z5,z6]),(1,[z1,z2,z4,z740,z6]),(0,[z0,z1,z2,z4,z1248,z6]),(0,[z0,z1,z60,z4,z217,z6])],[(0,[z1249,z1,z2,z4,z5,z6]),(0,[z0,z1250,z2,z4,z5,z6]),(0,[z0,z1,z955,z4,z5,z6]),(0,[z85,z1,z4,z5,z254,z24]),(0,[z26,z0,z4,z5,z501,z6]),(0,[z0,z1251,z2,z4,z5,z6]),(0,[z111,z0,z1,z1208,z4,z6]),(0,[z323,z0,z1,z1244,z5,z6])],[(0,[z319,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z1252,z6]),(0,[z85,z40,z1,z4,z5,z6]),(0,[z0,z303,z2,z4,z5,z314])],[(0,[z78,z2,z4,z5,z6,z90])],[(0,[z0,z339,z4,z5,z84,z6]),(0,[z276,z0,z94,z4,z5,z6]),(0,[z0,z1,z2,z4,z1253,z6])]],
   [[(0,[z364,z78,z2,z4,z5,z6]),(0,[z0,z1,z1254,z4,z5,z6]),(0,[z174,z0,z1,z4,z130,z6]),(0,[z0,z1,z2,z238,z5,z6])],[(0,[z0,z1,z2,z379,z5,z6]),(0,[z1,z2,z465,z61,z5,z6]),(0,[z242,z0,z1,z4,z382,z20])],[(0,[z0,z1,z2,z4,z1255,z6]),(0,[z0,z1256,z2,z4,z5,z6]),(0,[z0,z2,z408,z112,z5,z6]),(0,[z0,z402,z2,z13,z5,z6]),(0,[z287,z351,z2,z4,z5,z6])],[(0,[z1,z2,z298,z5,z6,z24]),(0,[z0,z1,z2,z153,z442,z6]),(0,[z70,z276,z0,z4,z5,z6])],[(0,[z0,z339,z2,z4,z5,z6]),(0,[z1,z2,z4,z5,z6,z1257]),(0,[z29,z404,z2,z4,z5,z6]),(0,[z0,z1258,z2,z4,z5,z6]),(0,[z70,z276,z0,z4,z5,z44]),(0,[z38,z335,z1,z2,z4,z39])],[(0,[z0,z1259,z2,z4,z5,z6]),(0,[z85,z1,z2,z514,z5,z24]),(0,[z0,z1,z2,z4,z1260,z6]),(1,[z0,z1,z736,z5,z6]),(0,[z1261,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z1262,z6])],[(0,[z0,z105,z2,z4,z5,z227]),(0,[z0,z2,z4,z5,z1263,z6]),(0,[z75,z76,z1,z2,z154,z6])],[(0,[z0,z2,z121,z13,z5,z6]),(0,[z0,z1,z2,z1264,z5,z6]),(0,[z1265,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z777,z39])],[(0,[z0,z1,z4,z455,z15,z6]),(0,[z0,z1,z4,z148,z1266,z6]),(0,[z76,z1,z2,z115,z5,z6])],[(0,[z0,z1,z2,z1267,z5,z6]),(1,[z0,z2,z4,z5,z751])],[(0,[z0,z1,z166,z4,z5,z6]),(0,[z0,z1268,z2,z4,z5,z6]),(0,[z75,z0,z1,z2,z628,z6]),(0,[z0,z1,z83,z4,z382,z6]),(0,[z0,z1,z2,z5,z6,z1269]),(0,[z75,z0,z454,z2,z4,z6]),(0,[z1270,z0,z2,z4,z5,z6])],[(0,[z0,z1,z2,z1271,z5,z6]),(0,[z0,z1,z2,z4,z1272,z6]),(0,[z0,z1,z2,z4,z5,z1273]),(0,[z0,z2,z4,z5,z41,z751]),(0,[z0,z1,z2,z5,z1274,z6])],[(0,[z0,z979,z2,z4,z5,z6]),(0,[z188,z347,z2,z4,z5,z6]),(0,[z111,z0,z1,z2,z4,z91]),(0,[z133,z1,z2,z4,z134,z6]),(0,[z0,z1,z2,z5,z52,z814])],[(0,[z168,z0,z1,z2,z5,z19]),(0,[z118,z0,z1,z2,z134,z19])],[(0,[z86,z357,z1,z4,z5,z6]),(0,[z1275,z0,z1,z4,z5,z6]),(0,[z1276,z1,z2,z4,z5,z6]),(0,[z36,z12,z2,z4,z5,z6]),(0,[z0,z351,z2,z4,z5,z314]),(0,[z0,z1,z142,z4,z134,z6])],[(0,[z71,z1,z2,z298,z5,z6]),(0,[z102,z1,z11,z4,z5,z6]),(0,[z110,z0,z1,z4,z15,z6])]],
   [[(0,[z0,z343,z2,z4,z5,z6]),(0,[z86,z0,z1,z4,z130,z6]),(0,[z0,z1,z1277,z4,z5,z6]),(0,[z0,z1278,z2,z4,z5,z6])],[(0,[z0,z1,z2,z1279,z5,z6]),(0,[z0,z2,z4,z5,z1198,z6]),(0,[z0,z1,z1280,z4,z5,z6]),(0,[z0,z2,z4,z65,z6,z39]),(0,[z71,z1,z93,z4,z5,z6]),(0,[z0,z1,z2,z263,z293,z6]),(0,[z0,z1,z2,z4,z1281,z6]),(0,[z103,z0,z1,z496,z5,z6])],[(0,[z0,z2,z4,z5,z6,z1282]),(0,[z0,z1,z2,z4,z5,z1283]),(0,[z1,z2,z4,z5,z6,z1284]),(0,[z1285,z0,z2,z4,z5,z6]),(0,[z188,z1,z2,z4,z360,z6])],[(0,[z29,z1,z2,z4,z302,z6]),(0,[z0,z1,z1286,z4,z5,z6]),(0,[z75,z0,z2,z408,z5,z6]),(0,[z0,z1287,z2,z4,z5,z6]),(0,[z0,z1,z2,z61,z5,z447]),(0,[z0,z1,z1288,z4,z5,z6]),(0,[z0,z1,z2,z4,z112,z91])],[(0,[z0,z1,z2,z4,z1289,z6]),(0,[z1290,z1,z2,z4,z5,z6]),(0,[z0,z1,z1291,z4,z5,z6]),(0,[z132,z103,z1,z186,z5,z6]),(0,[z0,z1,z4,z15,z6,z437]),(0,[z75,z0,z1,z257,z154,z6]),(0,[z0,z1,z2,z731,z154,z6])],[(0,[z0,z12,z2,z4,z531,z6]),(0,[z1292,z1,z2,z4,z5,z6]),(0,[z89,z1,z2,z4,z217,z6]),(0,[z0,z1293,z2,z4,z5,z6]),(0,[z0,z1,z2,z245,z360,z6]),(0,[z1294,z0,z2,z4,z5,z6])],[(0,[z86,z1,z275,z4,z5,z6]),(0,[z0,z1,z2,z1295,z5,z6]),(0,[z1,z2,z1296,z4,z5,z6]),(0,[z0,z607,z2,z13,z5,z6]),(0,[z0,z1,z2,z4,z1297,z6]),(0,[z1,z2,z1298,z4,z5,z6]),(0,[z1299,z1,z2,z4,z5,z6]),(0,[z1300,z1,z2,z4,z5,z6]),(0,[z111,z0,z1,z1234,z4,z6])],[(0,[z229,z126,z2,z4,z5,z6]),(0,[z174,z1,z158,z4,z5,z6]),(0,[z0,z572,z2,z4,z582,z6]),(0,[z0,z1301,z2,z4,z5,z6]),(0,[z75,z287,z1,z2,z154,z6]),(0,[z75,z491,z1,z2,z4,z6])],[(0,[z335,z1,z2,z4,z5,z6]),(0,[z75,z1,z187,z2,z5,z6]),(0,[z1,z2,z4,z5,z1302,z6]),(0,[z1303,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z1304,z5,z6])],[(0,[z276,z0,z126,z4,z5,z6]),(0,[z0,z1,z1305,z4,z5,z6]),(0,[z1306,z1,z2,z4,z5,z6]),(0,[z70,z0,z2,z4,z5,z44]),(0,[z242,z0,z295,z4,z5,z20]),(0,[z169,z37,z2,z4,z5,z6]),(0,[z111,z0,z1,z2,z4,z39])],[(0,[z0,z1,z186,z2,z5,z91])],[(0,[z0,z1,z2,z1307,z5,z6]),(0,[z103,z0,z339,z4,z5,z6]),(0,[z0,z1,z2,z1308,z5,z6]),(0,[z75,z1,z2,z465,z5,z6]),(0,[z1309,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z245,z5,z6]),(0,[z1310,z0,z577,z2,z5,z6])],[(0,[z0,z105,z2,z4,z5,z190]),(0,[z0,z1311,z2,z4,z5,z6])],[(0,[z177,z0,z1,z2,z4,z39]),(0,[z1,z2,z4,z5,z6,z1312]),(0,[z400,z0,z11,z4,z5,z6]),(0,[z0,z1,z1313,z4,z5,z6]),(0,[z75,z0,z303,z2,z154,z6])],[(0,[z0,z1,z2,z4,z5,z1314]),(0,[z0,z2,z1315,z4,z5,z6]),(0,[z1316,z0,z1,z4,z5,z6])]],
   [[(0,[z26,z0,z4,z571,z5,z6]),(0,[z26,z0,z574,z4,z5,z6]),(0,[z1,z2,z1317,z4,z5,z6])],[(0,[z0,z1,z2,z4,z1318,z6]),(0,[z133,z1,z2,z4,z5,z6]),(0,[z400,z2,z4,z5,z6,z633])],[(0,[z167,z0,z2,z678,z5,z6]),(0,[z0,z1,z4,z5,z1319,z6]),(0,[z0,z2,z4,z5,z1320,z6]),(0,[z399,z0,z2,z4,z5,z6]),(0,[z118,z0,z1,z2,z5,z19]),(0,[z38,z491,z1,z2,z4,z39])],[(0,[z26,z30,z158,z4,z5,z6]),(0,[z146,z1,z2,z54,z5,z6]),(0,[z0,z12,z2,z4,z570,z6]),(0,[z36,z1,z365,z4,z5,z6]),(0,[z0,z1,z142,z4,z5,z6]),(0,[z0,z1,z2,z4,z1321,z6])],[(0,[z75,z0,z1,z116,z5,z6]),(0,[z323,z0,z1,z2,z64,z6]),(0,[z1322,z1,z2,z4,z5,z6]),(0,[z111,z0,z1,z2,z13,z6])],[(0,[z0,z1,z144,z4,z5,z6]),(0,[z29,z2,z4,z5,z475,z6])],[(0,[z0,z1,z421,z4,z5,z6]),(0,[z0,z1,z2,z1323,z5,z6]),(0,[z530,z1,z95,z4,z5,z6]),(0,[z0,z2,z4,z5,z1324,z6]),(0,[z0,z1,z4,z271,z6,z39]),(0,[z1,z2,z4,z5,z6,z1325]),(0,[z0,z1,z2,z4,z5,z91])],[(0,[z677,z0,z2,z18,z5,z6]),(0,[z242,z196,z1,z4,z5,z20])],[(0,[z0,z2,z1069,z4,z5,z6]),(0,[z85,z1,z2,z4,z582,z24]),(0,[z0,z12,z2,z379,z139,z6]),(0,[z75,z0,z1,z2,z698,z6])],[(0,[z0,z1,z1326,z4,z5,z6]),(0,[z0,z572,z416,z4,z5,z6]),(0,[z0,z1,z2,z213,z217,z6]),(0,[z0,z407,z2,z5,z6,z19]),(0,[z0,z1327,z2,z4,z5,z6])],[(0,[z364,z2,z4,z54,z5,z6]),(0,[z0,z1328,z2,z4,z5,z6]),(0,[z1093,z0,z2,z4,z5,z6]),(0,[z26,z0,z1,z419,z5,z6]),(0,[z212,z0,z2,z4,z5,z44]),(0,[z1329,z1,z2,z4,z5,z6]),(0,[z0,z1,z106,z4,z5,z6]),(0,[z188,z1,z2,z419,z5,z6]),(0,[z1330,z1,z2,z4,z5,z6]),(0,[z0,z138,z120,z4,z5,z6])],[(0,[z0,z1,z2,z4,z159,z6]),(0,[z0,z1,z4,z5,z1331,z6]),(0,[z1332,z1,z2,z4,z5,z6])],[(0,[z0,z269,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z1333,z6]),(0,[z23,z248,z2,z4,z5,z6]),(0,[z1334,z0,z1,z2,z5,z6])],[(0,[z26,z0,z801,z4,z5,z6]),(0,[z675,z0,z2,z4,z27,z6]),(0,[z118,z0,z37,z2,z5,z19])],[(0,[z0,z1,z2,z4,z1335,z6]),(0,[z0,z1,z2,z4,z1336,z6]),(0,[z29,z0,z2,z317,z5,z6]),(0,[z0,z1337,z2,z4,z5,z6]),(0,[z167,z0,z2,z18,z274,z6]),(0,[z1338,z1,z2,z4,z5,z6])],[(0,[z0,z2,z1339,z4,z5,z6]),(0,[z167,z221,z0,z4,z5,z6]),(0,[z0,z1,z4,z5,z1340,z6]),(0,[z0,z1,z2,z5,z6,z814]),(0,[z0,z454,z2,z4,z69,z6])]],
   [[(0,[z79,z128,z2,z115,z5,z6]),(0,[z40,z23,z1,z4,z5,z6]),(0,[z0,z2,z13,z5,z6,z312])],[(0,[z1,z158,z4,z5,z553,z6]),(1,[z0,z2,z4,z769,z6]),(0,[z0,z2,z4,z69,z478,z6])],[(0,[z0,z144,z4,z5,z6,z44]),(0,[z0,z343,z93,z4,z5,z6])],[(0,[z0,z1,z4,z5,z6,z1341])],[(0,[z0,z2,z1342,z4,z5,z6]),(0,[z0,z2,z4,z570,z27,z6]),(0,[z0,z1,z257,z4,z5,z91]),(0,[z75,z0,z1,z2,z154,z91]),(0,[z1343,z0,z2,z4,z5,z6])],[(0,[z70,z319,z2,z4,z5,z6]),(0,[z0,z1,z4,z5,z823,z6]),(0,[z1,z2,z4,z5,z1344,z6]),(0,[z77,z0,z1,z2,z5,z19])],[(0,[z126,z1,z2,z298,z5,z6]),(0,[z276,z0,z10,z4,z5,z6]),(0,[z229,z2,z4,z13,z5,z6]),(0,[z70,z319,z2,z4,z5,z44])],[(0,[z169,z1,z170,z4,z5,z6])],[(0,[z29,z2,z4,z5,z525,z6]),(0,[z0,z10,z275,z4,z5,z6]),(0,[z23,z2,z4,z64,z65,z6]),(0,[z1,z1345,z2,z4,z5,z6]),(0,[z0,z12,z4,z139,z8,z6]),(0,[z0,z1,z83,z4,z5,z672])],[(0,[z174,z196,z1,z4,z5,z6]),(0,[z26,z0,z347,z4,z5,z6]),(0,[z0,z1,z2,z4,z1346,z6])],[(0,[z0,z1,z1347,z4,z5,z6]),(0,[z85,z1,z416,z4,z5,z24]),(0,[z70,z0,z2,z263,z5,z44])],[(0,[z78,z2,z4,z5,z296,z6]),(0,[z0,z1,z2,z1348,z5,z6]),(0,[z47,z1,z2,z4,z80,z6]),(0,[z1349,z1,z2,z4,z5,z6]),(0,[z0,z1350,z2,z4,z5,z6]),(0,[z196,z347,z2,z4,z5,z6]),(0,[z0,z289,z2,z4,z134,z6])],[(0,[z26,z0,z4,z627,z5,z6]),(0,[z1351,z1,z2,z4,z5,z6]),(0,[z0,z1,z577,z114,z5,z6])],[(0,[z79,z1,z2,z451,z5,z6])],[(0,[z0,z1,z2,z1352,z5,z6]),(0,[z0,z1,z2,z54,z5,z91]),(0,[z71,z1,z2,z391,z5,z6]),(0,[z0,z1,z2,z4,z5,z1353]),(0,[z385,z0,z1,z4,z15,z6])],[(0,[z79,z1,z115,z116,z5,z6]),(0,[z229,z10,z2,z4,z5,z6]),(0,[z0,z1354,z2,z4,z5,z6])]],
   [[(0,[z0,z1355,z2,z4,z5,z6]),(0,[z491,z1,z2,z4,z5,z6]),(0,[z0,z1356,z2,z4,z5,z6]),(0,[z0,z104,z2,z907,z5,z6]),(0,[z0,z1,z2,z317,z5,z6])],[(0,[z29,z540,z2,z4,z5,z6]),(0,[z71,z1,z421,z4,z5,z6]),(0,[z0,z1,z2,z1357,z5,z6])],[(0,[z1,z2,z1358,z4,z5,z6]),(0,[z0,z1359,z2,z4,z5,z6]),(0,[z174,z1,z423,z4,z5,z6]),(0,[z79,z1,z2,z266,z5,z6]),(0,[z0,z1360,z1,z4,z5,z6]),(0,[z0,z11,z4,z5,z549,z6]),(0,[z0,z1,z2,z1361,z5,z6]),(0,[z0,z1362,z2,z4,z5,z6])],[(0,[z0,z1,z4,z5,z1266,z6]),(0,[z75,z0,z1,z2,z605,z6]),(0,[z1363,z0,z1,z2,z4,z6]),(0,[z0,z454,z2,z153,z4,z6])],[(0,[z0,z105,z144,z4,z5,z6]),(0,[z0,z1,z120,z224,z5,z6])],[(0,[z0,z1,z1364,z4,z5,z6]),(0,[z126,z2,z275,z4,z5,z6]),(0,[z0,z1,z93,z391,z5,z6]),(0,[z1365,z1,z2,z4,z5,z6]),(0,[z0,z11,z2,z4,z217,z6])],[(0,[z1,z2,z4,z5,z507,z6]),(0,[z163,z0,z408,z4,z5,z6]),(0,[z28,z0,z1,z4,z823,z6])],[(0,[z86,z30,z11,z4,z5,z6]),(0,[z364,z174,z2,z4,z5,z6]),(0,[z0,z248,z129,z4,z5,z6]),(0,[z1366,z1,z2,z4,z5,z6]),(0,[z1367,z1,z2,z4,z5,z6]),(0,[z323,z0,z1,z2,z5,z19])],[(0,[z0,z1,z1368,z4,z5,z6]),(0,[z23,z1,z2,z4,z64,z6]),(0,[z0,z1,z2,z1369,z5,z6]),(0,[z0,z454,z120,z4,z5,z6])],[(0,[z1370,z0,z1,z4,z5,z6]),(0,[z26,z0,z204,z4,z5,z6]),(0,[z0,z1,z2,z4,z1371,z6])],[(0,[z167,z0,z2,z907,z5,z6]),(0,[z1,z465,z282,z4,z5,z6]),(0,[z1372,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z5,z52,z91]),(0,[z491,z1,z2,z4,z6,z39]),(0,[z0,z138,z2,z224,z5,z6])],[(0,[z76,z1,z2,z4,z64,z6]),(0,[z0,z1,z2,z1373,z5,z6]),(0,[z0,z2,z801,z4,z5,z6]),(0,[z246,z103,z1,z4,z5,z6])],[(0,[z29,z0,z2,z4,z217,z6]),(0,[z0,z2,z1374,z4,z5,z6]),(0,[z76,z1,z2,z4,z148,z6]),(0,[z1375,z1,z2,z4,z5,z6]),(0,[z118,z133,z1,z2,z5,z19])],[(0,[z0,z1,z1376,z4,z5,z6])],[(0,[z1377,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z61,z5,z436])],[(0,[z29,z989,z2,z4,z5,z6]),(0,[z0,z1,z4,z5,z6,z1378]),(0,[z0,z1379,z2,z4,z5,z6]),(0,[z0,z1,z153,z4,z8,z6]),(0,[z38,z0,z138,z2,z4,z39])]],
   [[(0,[z0,z1,z1380,z4,z5,z6]),(0,[z1381,z0,z2,z4,z5,z6]),(0,[z0,z1,z153,z4,z271,z6]),(0,[z0,z2,z907,z4,z5,z6]),(0,[z0,z289,z2,z4,z5,z6]),(0,[z1,z2,z1382,z4,z5,z6]),(0,[z0,z1383,z2,z4,z5,z6]),(0,[z0,z1,z83,z4,z5,z732])],[(0,[z0,z1384,z2,z4,z5,z6]),(0,[z0,z1385,z2,z4,z5,z6]),(0,[z1,z2,z4,z5,z6,z1386])],[(0,[z0,z1,z2,z4,z1387,z6])],[(0,[z0,z2,z4,z5,z1388,z6]),(0,[z246,z2,z4,z5,z6,z376])],[(0,[z0,z1,z2,z4,z1389,z6]),(0,[z75,z0,z2,z13,z27,z6]),(0,[z0,z1,z2,z4,z69,z51])],[(0,[z40,z1,z95,z4,z5,z6]),(0,[z1,z2,z4,z5,z214,z301]),(0,[z0,z1,z1390,z4,z5,z6]),(0,[z0,z407,z2,z4,z5,z6]),(0,[z1391,z1,z2,z4,z5,z6]),(0,[z1392,z0,z2,z4,z5,z6])],[(0,[z0,z10,z147,z4,z5,z6]),(0,[z174,z0,z1,z4,z382,z6]),(0,[z229,z2,z4,z5,z27,z6]),(0,[z0,z1,z2,z4,z69,z631])],[(0,[z0,z1393,z2,z4,z5,z6]),(0,[z26,z0,z1,z367,z5,z6]),(0,[z0,z1,z2,z4,z154,z91])],[(0,[z0,z1,z1394,z4,z5,z6]),(0,[z1,z2,z4,z302,z6,z24]),(0,[z1,z2,z379,z1035,z5,z6]),(0,[z1395,z1,z2,z4,z5,z6]),(0,[z38,z0,z454,z2,z4,z39])],[(0,[z0,z1,z2,z451,z64,z6]),(0,[z229,z2,z4,z5,z41,z6]),(0,[z242,z400,z0,z4,z5,z6]),(0,[z0,z1076,z2,z4,z5,z6])],[(0,[z70,z0,z204,z4,z5,z44]),(0,[z0,z1,z2,z4,z823,z6]),(0,[z246,z1,z4,z5,z15,z6])],[(0,[z0,z1,z2,z1396,z5,z6])],[(0,[z188,z1,z2,z4,z5,z6]),(0,[z0,z1,z815,z4,z5,z6]),(0,[z174,z0,z3,z4,z5,z6]),(0,[z0,z2,z4,z274,z6,z44]),(0,[z1,z2,z4,z570,z951,z6]),(0,[z319,z167,z2,z4,z5,z6]),(0,[z0,z1099,z2,z4,z5,z6]),(0,[z111,z845,z1,z2,z4,z6])],[(0,[z79,z1,z2,z115,z159,z6]),(0,[z0,z1397,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z1398,z6]),(0,[z0,z289,z2,z112,z5,z6])],[(0,[z89,z1,z60,z4,z5,z6]),(0,[z0,z1,z2,z4,z51,z777])],[(0,[z0,z1,z2,z4,z1399,z6]),(0,[z0,z343,z2,z391,z5,z6]),(0,[z0,z105,z2,z317,z5,z6])]],
   [[(0,[z0,z1,z1400,z4,z5,z6]),(0,[z1401,z1,z2,z4,z5,z6]),(0,[z75,z0,z1,z2,z224,z6]),(0,[z1,z2,z4,z5,z1402,z6])],[(0,[z174,z1,z25,z4,z5,z6]),(0,[z0,z129,z4,z5,z65,z6])],[(0,[z687,z1,z2,z4,z5,z24]),(0,[z0,z1,z547,z114,z5,z6]),(0,[z0,z1403,z2,z4,z5,z6]),(0,[z0,z407,z2,z112,z5,z6]),(0,[z0,z37,z170,z4,z5,z6])],[(0,[z40,z0,z1,z4,z5,z6])],[(0,[z668,z1,z2,z4,z80,z6]),(0,[z167,z0,z2,z379,z5,z6]),(0,[z0,z1,z577,z2,z124,z6]),(0,[z0,z138,z344,z4,z5,z6])],[(0,[z126,z1,z2,z391,z5,z6]),(0,[z0,z1,z2,z1404,z5,z6]),(0,[z1405,z1,z2,z4,z5,z6]),(0,[z0,z1406,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z1407,z6])],[(0,[z0,z1,z1408,z4,z5,z6]),(0,[z0,z1,z1409,z4,z5,z6]),(0,[z0,z1,z2,z4,z139,z91])],[(0,[z0,z801,z94,z4,z5,z6]),(0,[z1410,z1,z2,z4,z5,z6]),(0,[z0,z648,z11,z4,z5,z6]),(0,[z0,z303,z2,z4,z5,z6]),(0,[z0,z12,z2,z317,z139,z6]),(0,[z0,z1,z1411,z4,z5,z6])],[(0,[z78,z0,z2,z213,z5,z6]),(0,[z103,z0,z1,z431,z5,z6]),(0,[z23,z1,z2,z298,z64,z6]),(0,[z0,z1,z2,z1412,z5,z6]),(0,[z0,z454,z2,z224,z5,z6]),(0,[z0,z1,z2,z1413,z5,z6])],[(0,[z71,z1,z2,z4,z5,z306]),(0,[z26,z67,z2,z4,z5,z6]),(0,[z0,z2,z4,z5,z6,z1414])],[(0,[z36,z1,z2,z4,z5,z6]),(0,[z1415,z1,z2,z4,z5,z6]),(0,[z75,z0,z1,z282,z5,z6])],[(0,[z78,z109,z2,z4,z5,z6]),(0,[z86,z1,z486,z4,z5,z6]),(0,[z364,z0,z4,z5,z6,z254]),(0,[z167,z229,z2,z4,z5,z6]),(0,[z17,z2,z4,z13,z5,z6]),(0,[z0,z1,z2,z1416,z5,z6]),(0,[z0,z1,z1417,z4,z5,z6]),(0,[z1418,z1,z2,z4,z5,z6]),(0,[z323,z38,z0,z1,z2,z6])],[(0,[z86,z0,z3,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z1419])],[(0,[z167,z0,z166,z4,z5,z6]),(0,[z0,z1,z2,z1420,z5,z6]),(0,[z0,z1139,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z1421,z6]),(0,[z1422,z0,z1,z4,z5,z6]),(0,[z229,z310,z2,z4,z5,z6])],[(0,[z79,z1,z127,z4,z5,z6]),(0,[z0,z1,z2,z61,z5,z581]),(0,[z0,z1,z943,z4,z5,z6]),(0,[z0,z1,z2,z4,z1423,z6]),(0,[z309,z1,z14,z4,z124,z6])]],
   [[(0,[z683,z1,z2,z54,z5,z6]),(0,[z0,z1,z1424,z4,z5,z6]),(0,[z133,z1,z142,z4,z5,z6])],[(0,[z0,z1,z1425,z4,z5,z6]),(0,[z0,z1,z2,z4,z1426,z6]),(0,[z0,z1427,z2,z4,z5,z6]),(0,[z0,z1,z498,z114,z5,z6]),(0,[z323,z0,z1362,z2,z5,z6])],[(0,[z0,z1,z60,z213,z5,z6])],[(0,[z0,z572,z2,z4,z5,z6]),(0,[z0,z259,z2,z4,z5,z6]),(0,[z0,z365,z4,z5,z27,z6]),(0,[z1428,z1,z2,z4,z5,z6]),(0,[z111,z0,z1,z2,z224,z6])],[(0,[z29,z645,z2,z4,z5,z6]),(0,[z85,z364,z2,z4,z5,z24]),(0,[z363,z0,z1,z4,z15,z6])],[(0,[z0,z303,z257,z4,z5,z6]),(0,[z0,z1,z1429,z4,z5,z6])],[(0,[z0,z339,z14,z4,z5,z6]),(0,[z0,z1430,z2,z4,z5,z6])],[(0,[z0,z1,z2,z1431,z5,z6]),(0,[z1121,z1,z2,z4,z5,z6])],[(0,[z0,z1,z1432,z4,z5,z6]),(0,[z0,z1,z1433,z4,z5,z6]),(0,[z0,z351,z2,z4,z5,z6])],[(0,[z188,z295,z2,z4,z5,z6])],[(0,[z78,z126,z127,z4,z5,z6]),(0,[z1,z2,z4,z80,z6,z200]),(0,[z0,z1,z1434,z4,z5,z6]),(0,[z1,z2,z4,z5,z1435,z6]),(0,[z70,z67,z2,z4,z5,z44]),(0,[z70,z0,z2,z4,z293,z44]),(0,[z0,z1436,z2,z4,z5,z6])],[(0,[z126,z1,z93,z4,z5,z6]),(0,[z102,z1,z4,z5,z15,z6]),(0,[z1437,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z130,z6]),(0,[z0,z1,z4,z180,z15,z6])],[(0,[z572,z158,z2,z4,z5,z6]),(0,[z75,z0,z1,z2,z307,z6]),(0,[z309,z1,z4,z5,z15,z6]),(0,[z0,z295,z2,z245,z5,z6]),(0,[z0,z1,z106,z4,z5,z91]),(0,[z0,z1,z1438,z4,z5,z6])],[(0,[z0,z1,z282,z5,z6,z19]),(0,[z1310,z0,z2,z4,z5,z6])],[(0,[z17,z1,z282,z4,z5,z6]),(0,[z0,z2,z4,z5,z751,z44]),(0,[z132,z1,z4,z114,z5,z6]),(0,[z0,z1,z344,z224,z5,z6])],[(0,[z0,z2,z1439,z4,z5,z6]),(0,[z0,z1,z2,z4,z570,z6]),(0,[z67,z1,z2,z4,z217,z6]),(0,[z75,z0,z1,z2,z98,z6]),(0,[z0,z1,z2,z511,z112,z6])]]]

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
theorem pb0 : chunkB SB 1 ((bkA.flatten.flatten.drop 0).take 494) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb1 : chunkB SB 1 ((bkA.flatten.flatten.drop 494).take 504) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb2 : chunkB SB 1 ((bkA.flatten.flatten.drop 998).take 308) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pbend : ((bkA.flatten.flatten.drop 1306)).isEmpty = true := by
  decide +kernel

theorem windowsB : windowsG (chunkB SB 1) bkA.flatten.flatten 0 [494, 504, 308] = true :=
  windowsG_cons pb0 (windowsG_cons pb1 (windowsG_cons pb2 (windowsG_nil pbend)))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc0 : chunkOK 5 ((bkB.flatten.drop 0).take 112).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc1 : chunkOK 5 ((bkB.flatten.drop 112).take 116).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc2 : chunkOK 5 ((bkB.flatten.drop 228).take 120).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc3 : chunkOK 5 ((bkB.flatten.drop 348).take 106).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc4 : chunkOK 5 ((bkB.flatten.drop 454).take 58).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pcend : ((bkB.flatten.drop 512)).isEmpty = true := by
  decide +kernel

theorem windowsC : windowsF 5 bkB.flatten 0 [112, 116, 120, 106, 58] = true :=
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

end PEqualNP.Outside.L_meta_88563

theorem PEqualNP.Outside.L_meta_88563 :
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4277071598 * 2 ^ 32 + 4205488808) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4277071598 * 2 ^ 32 + 4205488808) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_88563.solve