import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_88527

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
  Nat.testBit (4008372928 * 2 ^ 32 + 4006144512) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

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
  [(0x80006b15e0870e15#64 ++ 0xdf44ff3fe18f1e3f#64 : BitVec 128),
   (0x0119184c6c3176cc#64 ++ 0x7fbb18ccfe73ffcc#64 : BitVec 128),
   (0x04c2e0b0b783a370#64 ++ 0x6ec3e0f0ff83e3f0#64 : BitVec 128),
   (0x08ec00ea035801aa#64 ++ 0xfdfc00ff03fc03ff#64 : BitVec 128),
   (0x12f7b50003eed800#64 ++ 0x77ffff0003fffc00#64 : BitVec 128),
   (0x22ffdeffd8000000#64 ++ 0x7afffffffc000000#64 : BitVec 128)]

def witness : Circuit :=
  ⟨[⟨.and, [0, 4]⟩, ⟨.or, [6, 3]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [0, 8]⟩, ⟨.or, [8, 7]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [9, 12]⟩, ⟨.or, [11, 13]⟩, ⟨.and, [14, 10]⟩], 15⟩

def mkw (a b : BitVec 64) : W := a ++ b

def z0 : W := mkw 0x0000000024012240 0x6e8300c0fe03e3c0

def z1 : W := mkw 0x0119184c6c3176cc 0x7fbb18ccfe73ffcc

def z2 : W := mkw 0x08ec00ea035801aa 0x917c003f01fc003f

def z3 : W := mkw 0x08ec00ea035801aa 0xfdfc00ff03fc03ff

def z4 : W := mkw 0x12f7b50003eed800 0x77ffff0003fffc00

def z5 : W := mkw 0x22ffdeffd8000000 0x7afffffffc000000

def z6 : W := mkw 0x80006b15e0870e15 0xdf44ff3fe18f1e3f

def z7 : W := mkw 0x04c2e0b093828130 0x0040e03001800030

def z8 : W := mkw 0x04c2e0b0b783a370 0x6ec3e0f0ff83e3f0

def z9 : W := mkw 0x00c000a027012360 0x6ec300f0ff83e3f0

def z10 : W := mkw 0x0ce6e0b2b7cba372 0xeec7e0f3ff8fe3f3

def z11 : W := mkw 0x00c2a0002783a240 0x6ec3e0c0ff83e3c0

def z12 : W := mkw 0x13ffbd4c6ffffecc 0x7fffffccffffffcc

def z13 : W := mkw 0x1213b50000a6d800 0x0203ff000003fc00

def z14 : W := mkw 0x16f7f5b0b7effb70 0x7ffffff0fffffff0

def z15 : W := mkw 0x08ec004a0358008a 0xf5fc000f03fc000f

def z16 : W := mkw 0x81191b4d6c357ecd 0xffbf1fcffe7fffcf

def z17 : W := mkw 0x0000000000000000 0x668300000203e000

def z18 : W := mkw 0x011118046c217644 0x02031800fc03fc00

def z19 : W := mkw 0x0119184c4830548c 0x1138180c00701c0c

def z20 : W := mkw 0x88ec6bffe3df0fbf 0xfffcffffe3ff1fff

def z21 : W := mkw 0x00c2c0b090000000 0x6ac3e0f0fc000000

def z22 : W := mkw 0x8000210020870e15 0x85000000018f1e3f

def z23 : W := mkw 0x0000080440000404 0x1100180c00001c0c

def z24 : W := mkw 0x00c2a00003828000 0x66c3e0000383e000

def z25 : W := mkw 0x093d184e4878548e 0x913c180f007c1c0f

def z26 : W := mkw 0x09fd18ee6f7977ee 0xffff18ffffffffff

def z27 : W := mkw 0x0000080460010604 0x5f00180ce0031e0c

def z28 : W := mkw 0x84c2ebb5f787af75 0xffc7ffffff8fffff

def z29 : W := mkw 0x02f7940000000000 0x72ffff0000000000

def z30 : W := mkw 0x32ffffffdbeed800 0x7ffffffffffffc00

def z31 : W := mkw 0xa23d1f4f48040c05 0x913c1f0f000c1c0f

def z32 : W := mkw 0x80006b15e0870e15 0x0200ff00e0031c00

def z33 : W := mkw 0x81197b5decb77edd 0xffffffffffffffff

def z34 : W := mkw 0x00e4000003480000 0x20b8000002700000

def z35 : W := mkw 0x2aff94ea1b5801aa 0xfdff00ff1ffc03ff

def z36 : W := mkw 0x80006b15c0860c15 0x9144ff3f018c1c3f

def z37 : W := mkw 0x0011100000205000 0x77bb18000273fc00

def z38 : W := mkw 0x01000000241126cc 0x00000000000003cc

def z39 : W := mkw 0x22f7d6b390000000 0x72ffff3300000000

def z40 : W := mkw 0x08e400a2035801aa 0x8544003303fc03ff

def z41 : W := mkw 0x80c06bb5e3870f35 0xffc4ffffe38f1fff

def z42 : W := mkw 0x0108084c6c1126cc 0x080000ccfc0003cc

def z43 : W := mkw 0x0002a00000828000 0x0203e0000003e000

def z44 : W := mkw 0x12ffb54803fed888 0x7fffffcc03ffffcc

def z45 : W := mkw 0x80006b15e0870e15 0x9304ff0fe00f1c0f

def z46 : W := mkw 0x00080048241122c8 0x7fbb00ccfe73e3cc

def z47 : W := mkw 0x0ce6e0b293ca8132 0x8044e033018c0033

def z48 : W := mkw 0x80000b0540040c05 0x91041f0f000c1c0f

def z49 : W := mkw 0x88084affe01107bf 0x880000ffe00003ff

def z50 : W := mkw 0x04c280a01700a160 0x6cc300f01f80e3f0

def z51 : W := mkw 0x0000000024012240 0x040000000203e3c0

def z52 : W := mkw 0x0000200000820000 0x4640e00001830000

def z53 : W := mkw 0x22f7de15d8000000 0x72ffff00fc000000

def z54 : W := mkw 0x04eee0fab783a370 0x7effe0ffff83e3f0

def z55 : W := mkw 0x23ffdeffd830548c 0x7bfffffffc701c0c

def z56 : W := mkw 0x08e400a203480122 0x80440033018c0033

def z57 : W := mkw 0x0000000000000000 0x55440000018c0000

def z58 : W := mkw 0x00c2a0a003828120 0x6ec3e0f00383e3f0

def z59 : W := mkw 0x2affdeffdb5801aa 0xfffffffffffc03ff

def z60 : W := mkw 0x23ffdefffc3176cc 0x7ffffffffe73ffcc

def z61 : W := mkw 0x01111000243176cc 0x77bb18000273ffcc

def z62 : W := mkw 0x80006311a0870a11 0xce44e733e18f0233

def z63 : W := mkw 0x840021002787af75 0x85000000038fffff

def z64 : W := mkw 0x0019184c48000000 0x7abb18ccfc000000

def z65 : W := mkw 0x2213de15d8000000 0x0203ff00fc000000

def z66 : W := mkw 0x011910480c3070c8 0x20bb00c01e70e1c0

def z67 : W := mkw 0x04c280a03701a360 0x6e8300c0fe03e3c0

def z68 : W := mkw 0x16e6e5b093ce8930 0x0044e730018c0030

def z69 : W := mkw 0x00006010a0830210 0x4e40e030e1830230

def z70 : W := mkw 0x12ffb5ea03eed800 0x7fffffff03fffc00

def z71 : W := mkw 0x0119184c6c1126cc 0x7abb18ccfc0003cc

def z72 : W := mkw 0x8000030100040801 0x80040703000c0003

def z73 : W := mkw 0x12ffbd4c4beed800 0x7fffffccfffffc00

def z74 : W := mkw 0x0000080440000000 0x5a00180ce0000000

def z75 : W := mkw 0x040040b0b4012370 0x080000f0fc0003f0

def z76 : W := mkw 0x0402e010b483a250 0x0203e000fc03e000

def z77 : W := mkw 0x011118046c3176cc 0x07031800fe73ffcc

def z78 : W := mkw 0x92f7ff15e3efde15 0xffffff3fe3fffe3f

def z79 : W := mkw 0x05dbf8fcffb3f7fc 0x7ffbf8fcfff3fffc

def z80 : W := mkw 0x20084affd8000000 0x080000fffc000000

def z81 : W := mkw 0x22e6c6b390000000 0x6ac7e7f3fc000000

def z82 : W := mkw 0x21084afffc1126cc 0x080000fffc0003cc

def z83 : W := mkw 0x00c000a000000000 0x68c000f000000000

def z84 : W := mkw 0x223d1e4f48000000 0x103c1f0f00000000

def z85 : W := mkw 0x20ec4affd8000000 0x78fc00fffc000000

def z86 : W := mkw 0x12f794000368d000 0x20bb00000270e000

def z87 : W := mkw 0x32ffdeffdb68d000 0x7afffffffe70e000

def z88 : W := mkw 0x88e46bb7e3cf0f37 0xdf44ff3fe18f1e3f

def z89 : W := mkw 0x92e6ef15e3cf8e15 0xdf44ff3fe18f1e3f

def z90 : W := mkw 0x0019184c6c012240 0x7ebb18ccfe03e3c0

def z91 : W := mkw 0x84c2ebb5f787af75 0x6ec3fff0ff83fff0

def z92 : W := mkw 0x040020002783a370 0x6e8300c0ff83e3f0

def z93 : W := mkw 0x22e6c6b390000000 0x0044e73300000000

def z94 : W := mkw 0xa2ffffffd8860811 0xfafffffffd8c0033

def z95 : W := mkw 0x2213940018000000 0x000300001c000000

def z96 : W := mkw 0x1000210003eed800 0x0500000003fffc00

def z97 : W := mkw 0x04c2c0b09700a160 0x6ac3e0f0fe00e1c0

def z98 : W := mkw 0x0000210000860800 0x5744ff00018f1c00

def z99 : W := mkw 0x2bffdeffff7977ee 0xffffffffffffffff

def z100 : W := mkw 0x0cec20ea27dba3fa 0xfdfc00ff03ffe3ff

def z101 : W := mkw 0x040020002783a370 0x040000000383e3f0

def z102 : W := mkw 0x0008004800100088 0x7db800cc027003cc

def z103 : W := mkw 0x81191b4d48345c8d 0x913c1f0f007c1c0f

def z104 : W := mkw 0x1400210027effb70 0x0500000003fffff0

def z105 : W := mkw 0x8402eb15f487ae55 0x0203ff00fc03fc00

def z106 : W := mkw 0x12e6a50003ce8800 0x0044e700018c0000

def z107 : W := mkw 0x80006b15e4872e55 0xffc7ffffff8fffff

def z108 : W := mkw 0x26ffdeffdf00a160 0x7afffffffe00e1c0

def z109 : W := mkw 0x01fd18ee6c3176cc 0x7fff18fffe73ffcc

def z110 : W := mkw 0x00004a15c0000000 0x0800003fe0000000

def z111 : W := mkw 0x22ff94ea18000000 0x20bb00c01c000000

def z112 : W := mkw 0x02e6840000000000 0x0044e70000000000

def z113 : W := mkw 0x040280001400a040 0x000300001c00e000

def z114 : W := mkw 0x121394000020d000 0x000300000000e000

def z115 : W := mkw 0x08ec00ea035801aa 0x78fc00ff027001c0

def z116 : W := mkw 0x22eeceffd8000000 0x0844e7fffc000000

def z117 : W := mkw 0x80004a15e0010615 0x8800003fe000023f

def z118 : W := mkw 0x88ec21ea23df0fbf 0xfdfc00ff03ff1fff

def z119 : W := mkw 0x1235350003eed800 0x153c1f0003fffc00

def z120 : W := mkw 0x00c2cab5d0000000 0x7ac7fffffc000000

def z121 : W := mkw 0x0000000000000000 0xdd44003f018c023f

def z122 : W := mkw 0x88e463b383ce0933 0x8044e733018c0033

def z123 : W := mkw 0x92e6e71183ce8811 0x8044e733018c0033

def z124 : W := mkw 0x221bde5dd8000000 0x7abbffccfc000000

def z125 : W := mkw 0x05c2e0b0b7b3f7fc 0x6fc3e0f0fff3fffc

def z126 : W := mkw 0x22ff9cee58000000 0x7abb18ccfc000000

def z127 : W := mkw 0x082c004a0058008a 0x913c000f007c000f

def z128 : W := mkw 0x0ceee0fab7dba3fa 0xffffe0ffffffe3ff

def z129 : W := mkw 0x00eec0fa90000000 0x7affe0fffc000000

def z130 : W := mkw 0x00000a0540000000 0x10041f0f00000000

def z131 : W := mkw 0x2affdeffdb5801aa 0x7afffffffe7001c0

def z132 : W := mkw 0x16f7f510b7effa50 0x77ffff00fffffc00

def z133 : W := mkw 0x8000010000040c05 0x81000000000c1c0f

def z134 : W := mkw 0x10e4210003eed800 0x75fc000003fffc00

def z135 : W := mkw 0x00e4000003480000 0xfdfc003f03fc023f

def z136 : W := mkw 0x0011100024217240 0x7fbb18c0fe73ffc0

def z137 : W := mkw 0x04d3f0b0b7a3f370 0x7ffbf8f0fff3fff0

def z138 : W := mkw 0x88ec4affe35907bf 0xfdfc00ffe3fc03ff

def z139 : W := mkw 0x92f7f71183eed811 0xf7ffff3303fffc33

def z140 : W := mkw 0xa2fffffff8870e15 0xfffffffffd8f1e3f

def z141 : W := mkw 0x223fde5fd8000000 0x123fff0ffc000000

def z142 : W := mkw 0x00c2c0b093000120 0x6ec3e0f0ff8003f0

def z143 : W := mkw 0x1000210000a6d800 0x000000000003fc00

def z144 : W := mkw 0x88006b15e3df0fbf 0xdf44ff3fe3ff1fff

def z145 : W := mkw 0x12f7b50003eed800 0x25bb000003fffc00

def z146 : W := mkw 0x02f7b50000860800 0x77ffff00018f1c00

def z147 : W := mkw 0x051958fcfc3177fc 0x7fbb18fcfe73fffc

def z148 : W := mkw 0x80e46b15e3cf0e15 0xfffcff3fe3ff1e3f

def z149 : W := mkw 0x040060b0b783a370 0x0c0000f0ff83e3f0

def z150 : W := mkw 0x04c2c0b0b701a370 0x288300f0fe00e3f0

def z151 : W := mkw 0x0000000004002040 0x208300c01e00e1c0

def z152 : W := mkw 0x01d918ec6f3177ec 0x7ffb18fcfff3fffc

def z153 : W := mkw 0x0002c01090000000 0x0203e000fc000000

def z154 : W := mkw 0x10000100006c5800 0x01000000007c1c00

def z155 : W := mkw 0x00e4000003480000 0x75fc000003fc0000

def z156 : W := mkw 0x1affb5ea03fed9aa 0xffffffff03ffffff

def z157 : W := mkw 0x0aff94ea035801aa 0xffffffff03fc03ff

def z158 : W := mkw 0x04c2e1b0b787ab70 0x7fc7fff0ff8ffff0

def z159 : W := mkw 0x1affb54a03fed88a 0xf7ffff0f03fffc0f

def z160 : W := mkw 0x04c280a01700a160 0x208300c01e00e1c0

def z161 : W := mkw 0x8000421180000011 0x8000003300000033

def z162 : W := mkw 0x04c2e0b0b3838330 0x4e40e030e1830230

def z163 : W := mkw 0x32ffdfffd86c5800 0x7bfffffffc7c1c00

def z164 : W := mkw 0x08000000035801aa 0x8500000003fc03ff

def z165 : W := mkw 0x00c000a003000120 0x6cc000f0038003f0

def z166 : W := mkw 0x20195affd8000000 0x7abb18fffc000000

def z167 : W := mkw 0x22ffdeffdb000120 0x7effffffff8003f0

def z168 : W := mkw 0x8119394c6cb77edd 0xffbb18ccffffffff

def z169 : W := mkw 0x8000631180860811 0x8044e733018c0033

def z170 : W := mkw 0x81084a5dec1126dd 0x880000fffc0003ff

def z171 : W := mkw 0x2613fe15fc83a250 0x0203ff00fc03e000

def z172 : W := mkw 0x26fffeffff83a370 0x7effffffff83e3f0

def z173 : W := mkw 0x2affdeffdb480122 0xfafffffffd8c0033

def z174 : W := mkw 0x0008004800100088 0xfdfc00ff03fc03ff

def z175 : W := mkw 0x22111e0548000000 0x00001f0000000000

def z176 : W := mkw 0x04c020a02783a370 0x6cc000f00383e3f0

def z177 : W := mkw 0x12351500006c5800 0x113c1f00007c1c00

def z178 : W := mkw 0x08ec00ea035801aa 0x20b800c0027001c0

def z179 : W := mkw 0x09fd18ee6f7977ee 0x7fbb18ccfe73ffcc

def z180 : W := mkw 0x17fffdfcfffffffc 0x7ffffffcfffffffc

def z181 : W := mkw 0x08e400a203480122 0x0000000000000000

def z182 : W := mkw 0x0402e0b0b483a370 0x0a03e0f0fc03e3f0

def z183 : W := mkw 0x0000210000860800 0xdf44ff3f018f1e3f

def z184 : W := mkw 0x091918ee6c3177ee 0xffbb18fffe73ffff

def z185 : W := mkw 0x12f7b50003eed800 0x22bbff000273fc00

def z186 : W := mkw 0x323d1f4f486c5800 0x113c1f0f007c1c00

def z187 : W := mkw 0x23ff9cee7c3176cc 0x7fbb18ccfe73ffcc

def z188 : W := mkw 0x22d3deb5d8000000 0x6ac3fff0fc000000

def z189 : W := mkw 0x26ffdefffc012370 0x7afffffffc0003f0

def z190 : W := mkw 0x8100210024b77edd 0x8500000003ffffff

def z191 : W := mkw 0x00ec00ea03480000 0x7dfc00ff03fc0000

def z192 : W := mkw 0x81195a5dec3176dd 0xffbb18fffe73ffff

def z193 : W := mkw 0x12f7b50003eed800 0x117cff0001fc1c00

def z194 : W := mkw 0x16e6e5b0b7cfab70 0x6ec7e7f0ff8fe3f0

def z195 : W := mkw 0x01000000243176cc 0x050000000273ffcc

def z196 : W := mkw 0x00004a15c0000000 0x5a44ff3fe0000000

def z197 : W := mkw 0x080800ea001001aa 0x880000ff000003ff

def z198 : W := mkw 0x0cec40fab75923fa 0xfdfc00fffffc03ff

def z199 : W := mkw 0x05cae8fcff93a7fc 0x6ec3e0fcff83e3fc

def z200 : W := mkw 0x00004010a0010210 0x08000030e0000230

def z201 : W := mkw 0xa6ffffffff87af75 0xffffffffff8fffff

def z202 : W := mkw 0x0513f814fca3f654 0x0203f800fc03fc00

def z203 : W := mkw 0x00195a5dc8000000 0x7afffffffc000000

def z204 : W := mkw 0x80004b15c0040c05 0xdb44ff3fe00c1c0f

def z205 : W := mkw 0x0119184c6831568c 0x5f38180ce0731e0c

def z206 : W := mkw 0x9affffffe3ffdfbf 0xffffffffe3ffffff

def z207 : W := mkw 0x00ec00ea00000000 0x78fc00ff00000000

def z208 : W := mkw 0x00006010a4832250 0x6ec3e0f0ff83e3f0

def z209 : W := mkw 0x20080a4f48000000 0x0000000f00000000

def z210 : W := mkw 0x05db98ec7f31f7ec 0x7fbb18ccfe73ffcc

def z211 : W := mkw 0x040040b0b4012370 0x6e8300f0fe03e3f0

def z212 : W := mkw 0x08ec00ea035801aa 0x7db800cc027003cc

def z213 : W := mkw 0x12f7b50003ce8800 0x72ffff00018c0000

def z214 : W := mkw 0x81197b5decb77edd 0x7fbbffccfe73ffcc

def z215 : W := mkw 0x22ffdefffc012240 0x7efffffffe03e3c0

def z216 : W := mkw 0x8000290460870e15 0xdf00180ce18f1e3f

def z217 : W := mkw 0x20cacaffd8000000 0x6ac3e0fffc000000

def z218 : W := mkw 0x9213ff15e0a7de15 0xdf47ff3fe18ffe3f

def z219 : W := mkw 0x002c004a00000000 0x103c000f00000000

def z220 : W := mkw 0x0000000003480000 0x0500000003fc0000

def z221 : W := mkw 0x12f7b5a003eed920 0x7ffffff003fffff0

def z222 : W := mkw 0x22ffdeffdb480000 0x7ffffffffffc0000

def z223 : W := mkw 0x02f7940003480000 0x77ffff0003fc0000

def z224 : W := mkw 0x04c2e0b0b783a370 0x0840e0f0fd8003f0

def z225 : W := mkw 0x0119184c6c3176cc 0x22bb18c0fe73fdc0

def z226 : W := mkw 0x051bf85cfcb3f6dc 0x7fbbf8ccfe73ffcc

def z227 : W := mkw 0x00006010a0830210 0x0200e000e0030000

def z228 : W := mkw 0x12f7b50003eed800 0x0247ff00018ffc00

def z229 : W := mkw 0x84004ab5f4012775 0x880000fffc0003ff

def z230 : W := mkw 0x0000000000000000 0x0000000000000000

def z231 : W := mkw 0x04c2a0a01782a160 0x66c3e0c01f83e1c0

def z232 : W := mkw 0x1213b50000a6d800 0x77bbff000273fc00

def z233 : W := mkw 0x0000290460870e04 0x5f44ff0ce18f1e0c

def z234 : W := mkw 0x12e6a50003ce8800 0x66c7e700038fe000

def z235 : W := mkw 0x0213940000000000 0x0203ff0000000000

def z236 : W := mkw 0x04c2e0b0b783a370 0x0243e030fd83e030

def z237 : W := mkw 0xa2ffdfffd8040c05 0xfbfffffffc0c1c0f

def z238 : W := mkw 0x00e4000003480000 0x00440000018c0000

def z239 : W := mkw 0x04c2e0b0b783a370 0x0440e0300383e3f0

def z240 : W := mkw 0x13ffb5480ffef8c8 0x77ffffc01ffffdc0

def z241 : W := mkw 0x8000210020870e15 0x0000000000031c00

def z242 : W := mkw 0x32f7ff15dbeed800 0x77ffff00fffffc00

def z243 : W := mkw 0x8000210020870e15 0xdd44003f018f1e3f

def z244 : W := mkw 0x2213de15d8000000 0x5a47ff3ffc000000

def z245 : W := mkw 0x80c2ebb5f0870e15 0xffc7fffffd8f1e3f

def z246 : W := mkw 0x16f7f4b0b7ebf370 0x6efbe0f0fff3e3f0

def z247 : W := mkw 0x0000000020010200 0x4e000000e0030200

def z248 : W := mkw 0x133d1d4c487c5c8c 0x113c1f0c007c1c0c

def z249 : W := mkw 0x1100210027fffecc 0x0500000003ffffcc

def z250 : W := mkw 0x0011100000205000 0x1138180000701c00

def z251 : W := mkw 0x32e6e7b393ce8800 0x0044e733018c0000

def z252 : W := mkw 0x26fff4fabf83a370 0x6efbe0f0ff83e3f0

def z253 : W := mkw 0x22ffdeffd8000000 0x107cff3f00000000

def z254 : W := mkw 0x00f5100003685000 0x77ff180003fffc00

def z255 : W := mkw 0x80006b15e0870e15 0x8700ff00e18f1e3f

def z256 : W := mkw 0x2aff94ea1b5801aa 0x20bb00c01e7001c0

def z257 : W := mkw 0x08ec00ea035801aa 0x884400ff018c03ff

def z258 : W := mkw 0x80197b5de8870e15 0xfffffffffd8f1e3f

def z259 : W := mkw 0x09fd10ea0f7871ea 0xfdff00ff1ffce3ff

def z260 : W := mkw 0x3affffffdbfed9aa 0xffffffffffffffff

def z261 : W := mkw 0x14c2e1b0b7effb70 0x6fc3e0f0fffffff0

def z262 : W := mkw 0x80117b15e0a75e15 0xffffff3fe3fffe3f

def z263 : W := mkw 0x08000000035801aa 0xdd44003f03fc03ff

def z264 : W := mkw 0x08e400a203480122 0xf5fc003303fc0033

def z265 : W := mkw 0x0019104808000000 0x20bb00c01c000000

def z266 : W := mkw 0x12f7f510a3efda10 0x7fffff30e3fffe30

def z267 : W := mkw 0x84c2e3b193868931 0x8044e733018c0033

def z268 : W := mkw 0x00c2a00003828000 0x0040e00001800000

def z269 : W := mkw 0x80006b15e0870e15 0x5f00ff0ce0031e0c

def z270 : W := mkw 0x0c00200027dba3fa 0x8500000003ffe3ff

def z271 : W := mkw 0x0000000000000000 0x5244ff0000000000

def z272 : W := mkw 0x1119394c6ffffecc 0x7fbb18ccffffffcc

def z273 : W := mkw 0x00ec004803580088 0x7dfc00cc03fc03cc

def z274 : W := mkw 0x08fd18ee4b5801aa 0xffff18fffffc03ff

def z275 : W := mkw 0x0008004800100088 0x20b800c0027001c0

def z276 : W := mkw 0x0011310000a65800 0x77ffff0003fffc00

def z277 : W := mkw 0x01195a5dec3176cc 0x7ffffffffe73ffcc

def z278 : W := mkw 0x80000b0540040c05 0x00001f0000001c00

def z279 : W := mkw 0x28ec4affdb5801aa 0xfdfc00fffffc03ff

def z280 : W := mkw 0x04c280a013008120 0x0000000000000000

def z281 : W := mkw 0xa0086bfff8870e15 0xdf44fffffd8f1e3f

def z282 : W := mkw 0x00d3b00003a2d000 0x77fbf80003f3fc00

def z283 : W := mkw 0x0000000000000000 0x5d00000c0000020c

def z284 : W := mkw 0x08ec00ea035801aa 0xa0fc00f303fc01f3

def z285 : W := mkw 0x00006010a0830210 0xdf44e03fe18f023f

def z286 : W := mkw 0x0108084c4810048c 0x0000000c0000000c

def z287 : W := mkw 0x0000421180000000 0x0044e73300000000

def z288 : W := mkw 0x0402e010b483a250 0x6e83e0c0fe03e3c0

def z289 : W := mkw 0x01080048243176cc 0x7db800cc0273ffcc

def z290 : W := mkw 0x00c2e010a3838210 0x6ec3e030e383e230

def z291 : W := mkw 0x89fd7bffefff7fff 0xffffffffffffffff

def z292 : W := mkw 0x22ffdeffd8205000 0x7ffffffffe73fc00

def z293 : W := mkw 0x02ff9c4c48000000 0x7affffccfc000000

def z294 : W := mkw 0x93ffff5deffffedd 0xffffffffffffffff

def z295 : W := mkw 0x0119184c6c3176cc 0x193818ccfc701fcc

def z296 : W := mkw 0x2affdeffd81001aa 0xfafffffffc0003ff

def z297 : W := mkw 0x3213ff15d8a6d800 0x0203ff00fc03fc00

def z298 : W := mkw 0x08eec0fa935801aa 0xffffe0fffffc03ff

def z299 : W := mkw 0x1af7b5a203eed922 0xf7ffff3303fffc33

def z300 : W := mkw 0x08fd10ea037851aa 0xffff18ff03ffffff

def z301 : W := mkw 0x12f7f5b093eed800 0x7ffffff0fffffc00

def z302 : W := mkw 0x1211150000245800 0x00001f0000001c00

def z303 : W := mkw 0x80006b15e0870e15 0x5a44ff3fe0031c00

def z304 : W := mkw 0x0000000000000000 0x80440033018c0033

def z305 : W := mkw 0x0119184c4830548c 0x77bb180c0273fc0c

def z306 : W := mkw 0x00004a15c0000000 0x0200ff00e0000000

def z307 : W := mkw 0xa0084afff8010615 0x880000fffc00023f

def z308 : W := mkw 0x05d3f8b4ffa3f774 0x6ec3f8f0ff83fff0

def z309 : W := mkw 0x080000000058008a 0x81000000007c000f

def z310 : W := mkw 0x84006b15e787af75 0xdf44ff3fe38fffff

def z311 : W := mkw 0x22ffdefff8010604 0x7ffffffffc031e0c

def z312 : W := mkw 0x131bbd4c6cb7fecc 0x7fbbffccfe73ffcc

def z313 : W := mkw 0x0011100000205000 0x20bb00000270e000

def z314 : W := mkw 0x09fd10ea0f7871ea 0x20bb00c01e70e1c0

def z315 : W := mkw 0x23ffdefffc217644 0x7afffffffc03fc00

def z316 : W := mkw 0x33fffffffffffecc 0x7fffffffffffffcc

def z317 : W := mkw 0x221bdeffd8000000 0x0a03fffffc000000

def z318 : W := mkw 0x02ff94ea00000000 0x7affffff00000000

def z319 : W := mkw 0x0000000000000000 0x6a8300c0fc000000

def z320 : W := mkw 0x00c2c0b0b4012240 0x6ec3e0f0fe03e3c0

def z321 : W := mkw 0x1237b50000eed800 0x133fff00007ffc00

def z322 : W := mkw 0x2efffeffffdba3fa 0xffffffffffffe3ff

def z323 : W := mkw 0x0024000000480000 0x113c0000007c0000

def z324 : W := mkw 0x04c2e010b783a250 0x66c3e000ff83e000

def z325 : W := mkw 0x88ec0bef435c0daf 0xfdfc1fff03fc1fff

def z326 : W := mkw 0x00004a15c0000000 0xdf44ff3fe18c023f

def z327 : W := mkw 0x0108084c6c1126cc 0x5f0018ccfc031fcc

def z328 : W := mkw 0x1efff5fab7fffbfa 0xffffffffffffffff

def z329 : W := mkw 0x80006110a0870e15 0xcf40e030e18f1e3f

def z330 : W := mkw 0x00e400a003480120 0x7dfc00f003fc03f0

def z331 : W := mkw 0x00c2e0b093828000 0x6ec3e0f0ff83e000

def z332 : W := mkw 0x09fd18ee4b7855ae 0xfdfc18ff03fc1fff

def z333 : W := mkw 0x080800ea001001aa 0x000000c0000001c0

def z334 : W := mkw 0x882c0b4f405c0c8f 0x913c1f0f007c1c0f

def z335 : W := mkw 0x1000210003eed800 0x5744ff0003fffc00

def z336 : W := mkw 0x0000000024012240 0x080000c0fc0003c0

def z337 : W := mkw 0x0800000003480122 0x80000000018c0033

def z338 : W := mkw 0x96f7ffb5f7efff75 0xffffffffffffffff

def z339 : W := mkw 0x0000000000000000 0x9104000f000c000f

def z340 : W := mkw 0x80002b0560870e15 0x95041f0f018f1e3f

def z341 : W := mkw 0x0019184c48100088 0x7fbb18ccfe7003cc

def z342 : W := mkw 0x92357f15e0ef5e15 0xdf7cff3fe1ff1e3f

def z343 : W := mkw 0x12f79500036cd800 0x31bf1f00027cfc00

def z344 : W := mkw 0x16f7f5b093eed930 0x77ffff3003fffc30

def z345 : W := mkw 0x12f7bd0463efde04 0x7fffff0ce3fffe0c

def z346 : W := mkw 0x00c2800003008000 0x208300000200e000

def z347 : W := mkw 0x1213b50003eed800 0x0703ff0003fffc00

def z348 : W := mkw 0x0011180448000000 0x02031800fc000000

def z349 : W := mkw 0x12f7b50003eed800 0xffffff3f03fffe3f

def z350 : W := mkw 0x00c2c0b090000000 0x0040e03000000000

def z351 : W := mkw 0x090808ee6c1127ee 0x880000fffc0003ff

def z352 : W := mkw 0x2202c61190000000 0x0000e70000000000

def z353 : W := mkw 0x13ff94480f78f0c8 0x20bb00c01e70e1c0

def z354 : W := mkw 0x26e6e6b393828130 0x0044e73301800030

def z355 : W := mkw 0x0000000000000000 0x6c8000c0020003c0

def z356 : W := mkw 0x0808004a0010008a 0x8000000f0000000f

def z357 : W := mkw 0x32ffbf4f4beed800 0x77ffff0f03fffc00

def z358 : W := mkw 0x10c2a10003eed800 0x67c3e00003fffc00

def z359 : W := mkw 0x2ae6c6b393480122 0x8044e733018c0033

def z360 : W := mkw 0x0008004800000000 0x78b800cc00000000

def z361 : W := mkw 0x0235140000000000 0x103c1f0000000000

def z362 : W := mkw 0x0cee80ea1758a1ea 0xfdff00ff1ffce3ff

def z363 : W := mkw 0x011910482c3176cc 0x25bb00c01e73ffcc

def z364 : W := mkw 0x08080048035801aa 0xfdb800cc03fc03ff

def z365 : W := mkw 0x08ec00ea035801aa 0xa5b800c003fc03ff

def z366 : W := mkw 0x9213ff15e0a7de15 0x0203ff00e003fc00

def z367 : W := mkw 0x84c2e1b0b787af75 0xefc3e0f0ff8fffff

def z368 : W := mkw 0x082c00ea005801aa 0x993c00ff007c03ff

def z369 : W := mkw 0xa2e6efb7f0870e15 0xdf44ff3fe18f1e3f

def z370 : W := mkw 0x0400000024012370 0x00000000000003f0

def z371 : W := mkw 0x040000a014002160 0x000000c01c0001c0

def z372 : W := mkw 0x00dbd8fcd8000000 0x7afbf8fcfc000000

def z373 : W := mkw 0x12e6a50003ce8800 0x5744ff00018f1c00

def z374 : W := mkw 0x011118046c217644 0x5f03180cfc03fe0c

def z375 : W := mkw 0x23ff94ea1c3070c8 0x20bb00c01e70e1c0

def z376 : W := mkw 0x0119184c4830548c 0x7bbb18ccfc701c0c

def z377 : W := mkw 0x05dbf0f8bfb3f3f8 0x6efbe0f0fff3e3f0

def z378 : W := mkw 0x12351500006c5800 0x77bf1f00027ffc00

def z379 : W := mkw 0x01000804643176cc 0x5f00180ce273ffcc

def z380 : W := mkw 0x32ffffffdbce8800 0x7afffffffd8c0000

def z381 : W := mkw 0xa23d7f5fe8870e15 0xdf7cff3fe18f1e3f

def z382 : W := mkw 0x26d3feb5ff83a370 0x6ec3fff0ff83e3f0

def z383 : W := mkw 0x04c2e0b0b783a370 0x2283e0c0fe03e1c0

def z384 : W := mkw 0x0019184c48205000 0x7fbb18ccfe73fc00

def z385 : W := mkw 0xa213ff15f8870e15 0x0203ff00fc031c00

def z386 : W := mkw 0x04dbf8fcff83a370 0x7efbf8fcff83e3f0

def z387 : W := mkw 0x26e6e6b3b783a370 0x6ec7e7f3ff83e3f0

def z388 : W := mkw 0x1613f510b4a7fa50 0x0203ff00fc03fc00

def z389 : W := mkw 0x08ec21ea03de09aa 0xfffcffff03ff1fff

def z390 : W := mkw 0x12f7b50027effa40 0x7fffffc0ffffffc0

def z391 : W := mkw 0x8000631180860811 0xd744ff33018f1c33

def z392 : W := mkw 0x28084affd81001aa 0x880000fffc0003ff

def z393 : W := mkw 0x88ec63fb83de09bb 0xfdfce7ff03fc03ff

def z394 : W := mkw 0x22fd1eef48000000 0x78fc1fff00000000

def z395 : W := mkw 0x08eea0ea03da81aa 0xffffe0ff03ffe3ff

def z396 : W := mkw 0x22ff9e4f48000000 0x72ffff0f00000000

def z397 : W := mkw 0x0119184c4c3074cc 0x31bb18cc1e70fdcc

def z398 : W := mkw 0xa2fffffff8870e15 0x7afffffffc031c00

def z399 : W := mkw 0x1202a50000868800 0x0000e70000000000

def z400 : W := mkw 0x16d3f5b0b7a7fb70 0x6ec3fff0ff83fff0

def z401 : W := mkw 0x20004a15d8000000 0x00000000fc000000

def z402 : W := mkw 0x00ec00ea00000000 0x20b800c000000000

def z403 : W := mkw 0x8000210000860811 0x80000000018c0033

def z404 : W := mkw 0x040020002483a250 0x000000000003e000

def z405 : W := mkw 0x0ceee0fab7dba3fa 0x6efbe0f0fff3e3f0

def z406 : W := mkw 0x0dfff8fefffbf7fe 0xfffff8ffffffffff

def z407 : W := mkw 0x04c2e0b093828130 0x6ac3e0f0fd800030

def z408 : W := mkw 0x00ec00ea03000120 0x7cfc00ff038003f0

def z409 : W := mkw 0x04e6e0b0b7cba370 0x7fffe0f0ffffe3f0

def z410 : W := mkw 0x0100000024217644 0x000000000003fc00

def z411 : W := mkw 0x08ec00ea275923ea 0xffff00ffffffe3ff

def z412 : W := mkw 0x81197b5de8b75e9d 0xdf7cff3fe1ff1e3f

def z413 : W := mkw 0x04c2e0b093828130 0x6cc0e0f0038003f0

def z414 : W := mkw 0x223d5effd8000000 0x183c1ffffc000000

def z415 : W := mkw 0x0000200003828000 0x040000000383e000

def z416 : W := mkw 0x00c060b0a3830330 0x6ec0e0f0e38303f0

def z417 : W := mkw 0x08e400a203480122 0xdd44003f018c023f

def z418 : W := mkw 0x00e6a00003ca8000 0x77ffe00003ffe000

def z419 : W := mkw 0x24084afffc012370 0x080000fffc0003f0

def z420 : W := mkw 0x1affb5ea03fed9aa 0x77ffffc003fffdc0

def z421 : W := mkw 0x0119184c6c3176cc 0x28bb00ccfe70e3cc

def z422 : W := mkw 0x0cee80ea1758a1ea 0x20bb00c01e70e1c0

def z423 : W := mkw 0x080800ea035801aa 0x8d0000ff03fc03ff

def z424 : W := mkw 0x85dbfbfdffb7fffd 0xffffffffffffffff

def z425 : W := mkw 0x2a3d1e4f4858008a 0x913c1f0f007c000f

def z426 : W := mkw 0x0119394c6cb77ecc 0x7fffffccffffffcc

def z427 : W := mkw 0x04c2e0b093828130 0x66c3e0300383e030

def z428 : W := mkw 0x12f79500006c5800 0x73ffff00007c1c00

def z429 : W := mkw 0x12f794000368d000 0x75ff000003fce000

def z430 : W := mkw 0x0008004800100088 0x1138000c0070000c

def z431 : W := mkw 0x0000000003000120 0x04000000038003f0

def z432 : W := mkw 0x04006010a783a370 0x4e40e030e383e3f0

def z433 : W := mkw 0x22ffdeffd8100088 0x7ffffffffe7003cc

def z434 : W := mkw 0x1ae6a5a203ce8922 0x8044e733018c0033

def z435 : W := mkw 0x0000401080000000 0x4a40e030e0000000

def z436 : W := mkw 0x0000000000000000 0x75b8000002700000

def z437 : W := mkw 0x08ec00ea03480122 0xf8fc00ff018c0033

def z438 : W := mkw 0x2affdeffd858008a 0xfbfffffffc7c000f

def z439 : W := mkw 0x16f7b50027effb70 0x77ffff0003fffff0

def z440 : W := mkw 0x08ec00ea035801aa 0xa8b800ff027003ff

def z441 : W := mkw 0x040060b0b4832370 0x4e40e0f0fd8303f0

def z442 : W := mkw 0x0519384c6fb3f7fc 0x7fbb18ccfff3fffc

def z443 : W := mkw 0x00ec4affc0000000 0x7afcffffe0000000

def z444 : W := mkw 0x231bde5dfc3176cc 0x7fbbffccfe73ffcc

def z445 : W := mkw 0x08e400a203480122 0xecc400f3038c03f3

def z446 : W := mkw 0x0019184c48000000 0x1038180c00000000

def z447 : W := mkw 0x0402e01090828010 0x0000e00000000000

def z448 : W := mkw 0x0108084c6c1126cc 0x6e8300ccfe03e3cc

def z449 : W := mkw 0x0119184c6c3176cc 0xffff18ffffffffff

def z450 : W := mkw 0x8000631180860811 0x0000e70000000000

def z451 : W := mkw 0x23ffdefffc1126cc 0x7afffffffc0003cc

def z452 : W := mkw 0x00e4210003ce0800 0x77fcff0003ff1c00

def z453 : W := mkw 0x200800ea18000000 0x000000c01c000000

def z454 : W := mkw 0x00006814e0830614 0x5f40f83ce1831e3c

def z455 : W := mkw 0x8000631180860811 0xdd44e73f018c023f

def z456 : W := mkw 0x80000b0540040c05 0xdd441f3f018c1e3f

def z457 : W := mkw 0x80000a0540000405 0x8000000f0000000f

def z458 : W := mkw 0x32ffffffd8a6d800 0x7afffffffc03fc00

def z459 : W := mkw 0xaafffffffbdf0fbf 0xffffffffffff1fff

def z460 : W := mkw 0x0000210000860800 0x05000000018f1c00

def z461 : W := mkw 0x0000000024012240 0x02030000fc03e000

def z462 : W := mkw 0x8ceeebfff7dfafff 0xffffffffffffffff

def z463 : W := mkw 0x08c800ea031001aa 0xecc000ff038003ff

def z464 : W := mkw 0x00c2e0b0b0830210 0x6ec3e0f0fd830230

def z465 : W := mkw 0x00ec00ea00000000 0xfdfc00ff018c023f

def z466 : W := mkw 0x2224060300000000 0x0004070300000000

def z467 : W := mkw 0x80006311a0870e15 0x8544e733018f1e3f

def z468 : W := mkw 0x80006b15c0860811 0xda44ff3fe18c0033

def z469 : W := mkw 0x00e4000000000000 0x70fc000000000000

def z470 : W := mkw 0x22ffdeffd8000000 0x22bbffc0fc000000

def z471 : W := mkw 0x04c2a0a03783a370 0x248300c01f83e3f0

def z472 : W := mkw 0x0119104808305088 0x0038000000700000

def z473 : W := mkw 0x1011310003eed800 0x77bb180003fffc00

def z474 : W := mkw 0x80006b15e0870e15 0x8244ff33e18f1c33

def z475 : W := mkw 0x00e400a200000000 0x0044003300000000

def z476 : W := mkw 0x80006b15e0870e15 0x4e40ff30e1831e30

def z477 : W := mkw 0x02f7940000205000 0x77ffff000273fc00

def z478 : W := mkw 0x00c000a003000120 0x208000c0020001c0

def z479 : W := mkw 0x1800210003fed9aa 0x8500000003ffffff

def z480 : W := mkw 0x04c2e0b09782a170 0x20c3e0f01f80e1f0

def z481 : W := mkw 0x16f7b5a017eef960 0x77ffffc01ffffdc0

def z482 : W := mkw 0x22ffdeffd8000000 0xfffffffffd8c023f

def z483 : W := mkw 0x03ff9c4c6c3176cc 0x7fffffccfe73ffcc

def z484 : W := mkw 0x1aff94ea0378d1aa 0xfdff00ff03fce3ff

def z485 : W := mkw 0x26fffeffdb828130 0x7afffffffd800030

def z486 : W := mkw 0x0000080460010604 0x02001800e0031c00

def z487 : W := mkw 0x81117b15eca77e55 0xdf47ff3ffd8ffe3f

def z488 : W := mkw 0x13f7b50027fffecc 0x77ffff0003ffffcc

def z489 : W := mkw 0x2afd1eef4b5801aa 0xfdfc1fff03fc03ff

def z490 : W := mkw 0x0000000000000000 0x85000000018c023f

def z491 : W := mkw 0x04c2eab5f783a370 0x7ec7ffffff83e3f0

def z492 : W := mkw 0x02f7d4b090000000 0x7afffff0fc000000

def z493 : W := mkw 0x00fd18ee48000000 0x7aff18fffc000000

def z494 : W := mkw 0x08000000001001aa 0x80000000000003ff

def z495 : W := mkw 0x12d3b50003a6d800 0x66c3ff000383fc00

def z496 : W := mkw 0x0000000000000000 0x8800003f0000023f

def z497 : W := mkw 0x80006b15e0870e15 0x8d00003fe18f1e3f

def z498 : W := mkw 0x233d1e4f4830548c 0x113c1f0f00701c0c

def z499 : W := mkw 0x9000210023efde15 0x8500000003fffe3f

def z500 : W := mkw 0x13f7bd046feffe44 0x77ffff00fffffc00

def z501 : W := mkw 0x00006b15c0860800 0x5f44ff3fe18f1c00

def z502 : W := mkw 0x0019184c68010604 0x7fbb18ccfc031e0c

def z503 : W := mkw 0x13ffbd4c4bfedc8c 0x77ffff0c03fffc0c

def z504 : W := mkw 0x0011100000000000 0x72bb180000000000

def z505 : W := mkw 0x22fffeffdb828000 0x7effffffff83e000

def z506 : W := mkw 0x12f794000368d000 0x77bb18000273fc00

def z507 : W := mkw 0x08ec00ea035801aa 0xb1bc00cf027c01cf

def z508 : W := mkw 0x0119785cecb376dc 0x7ffbf8fcfff3fffc

def z509 : W := mkw 0x0008084c6011068c 0x7fb818cce2731fcc

def z510 : W := mkw 0x1213b50000a6d800 0x5747ff00018ffc00

def z511 : W := mkw 0x22ffd6fb98000000 0x20ffe7f31c000000

def z512 : W := mkw 0x0119184c6c3176cc 0x133b180cfc73fc0c

def z513 : W := mkw 0x1235140000685000 0x0038000000700000

def z514 : W := mkw 0x20084affd8000000 0x5a44fffffc000000

def z515 : W := mkw 0x92f7bf0543eedc05 0xf7ffff0f03fffc0f

def z516 : W := mkw 0x00c280a010000000 0x208300c01c000000

def z517 : W := mkw 0x81117b15eca77e55 0x0203ff00fc03fc00

def z518 : W := mkw 0x26fffefffc83a250 0x7afffffffc03e000

def z519 : W := mkw 0xa213ff15f8870e15 0xdf47ff3ffd8f1e3f

def z520 : W := mkw 0x08ec4affc35801aa 0xfffcffffe3fc03ff

def z521 : W := mkw 0x1aff94ea0378d1aa 0x20bb00c00270e1c0

def z522 : W := mkw 0x011118046c217644 0x77bb1800fe73fc00

def z523 : W := mkw 0x82f7ff15e0870e15 0xffffff3fe18f1e3f

def z524 : W := mkw 0x02f7940000000000 0x20bb000000000000

def z525 : W := mkw 0x90006b15e3efde15 0xdf44ff3fe3fffe3f

def z526 : W := mkw 0x80c2eb15e3878e15 0xffc7ff3fe38ffe3f

def z527 : W := mkw 0x010000000030548c 0x0100000000701c0c

def z528 : W := mkw 0x00c0000003000000 0x64c0000003800000

def z529 : W := mkw 0x082c004a035801aa 0x953c000f03fc03ff

def z530 : W := mkw 0x00c000a003000120 0xfdc400ff038c03ff

def z531 : W := mkw 0x80006b15e0870e15 0x8844e73fe18c023f

def z532 : W := mkw 0x32f7f7b393eed800 0x77ffff3303fffc00

def z533 : W := mkw 0x0000200020830210 0x0400000001830230

def z534 : W := mkw 0x040000000700a160 0x000000000200e1c0

def z535 : W := mkw 0x80004a15e0010615 0x00000000e0000000

def z536 : W := mkw 0x0824000200480002 0x80040003000c0003

def z537 : W := mkw 0x0000000000205000 0x050000000273fc00

def z538 : W := mkw 0x22e684a210000000 0x0000000000000000

def z539 : W := mkw 0x0000080460010604 0xdf44183fe18f1e3f

def z540 : W := mkw 0x12f7b50003eed800 0x20ffe70003fce000

def z541 : W := mkw 0x000800ea00000000 0x080000ff00000000

def z542 : W := mkw 0x0008084c48000000 0x080000ccfc000000

def z543 : W := mkw 0x0500200027b3f7fc 0x0500000003f3fffc

def z544 : W := mkw 0x080000a200000122 0x8000003300000033

def z545 : W := mkw 0x1a3d154a007c588a 0x913c1f0f007c1c0f

def z546 : W := mkw 0x32ff94ea1b68d000 0x20bb00c01e70e000

def z547 : W := mkw 0xa3fffffffcb77edd 0xffffffffffffffff

def z548 : W := mkw 0x80004b15e0050e15 0x99041f3fe00c1e3f

def z549 : W := mkw 0x0011180460215604 0x7fbb180ce273fe0c

def z550 : W := mkw 0x0111180448205404 0x0000180000001c00

def z551 : W := mkw 0x2aeec6fb935801aa 0xfdfce7ff03fc03ff

def z552 : W := mkw 0x082c004a0058008a 0x0038000000700000

def z553 : W := mkw 0x082c004a0058008a 0xfdbc00cf027c03cf

def z554 : W := mkw 0x040040b090000130 0x0000003000000030

def z555 : W := mkw 0x22eec6fb90000000 0x78fce7ff00000000

def z556 : W := mkw 0x88086bffe0970fbf 0xdf44ffffe18f1fff

def z557 : W := mkw 0x080800ea001001aa 0xdd4400ff018c03ff

def z558 : W := mkw 0x080800ea001001aa 0xfdb800ff027003ff

def z559 : W := mkw 0x22fffefff8830210 0x7efffffffd830230

def z560 : W := mkw 0xa2e6e7b390860811 0x8044e733018c0033

def z561 : W := mkw 0x200042b390000000 0x0000003300000000

def z562 : W := mkw 0x00006110a0870a10 0x5f44ff30e18f1e30

def z563 : W := mkw 0x80ec6bffe0870e15 0xfffcffffe18f1e3f

def z564 : W := mkw 0x80006b15e0870e15 0x5744ff00e18f1c00

def z565 : W := mkw 0xa2ffdefff8010615 0xfafffffffc00023f

def z566 : W := mkw 0x00006a15e0830210 0x5e44ff3fe1830230

def z567 : W := mkw 0x223d144a08000000 0x0038000000000000

def z568 : W := mkw 0x24caeaffff83a370 0x6ec3e0ffff83e3f0

def z569 : W := mkw 0x00c000a003000120 0x0040003001800030

def z570 : W := mkw 0x0c0840fab41123fa 0x880000fffc0003ff

def z571 : W := mkw 0x0119184c4830548c 0x7db818cc02701fcc

def z572 : W := mkw 0x16f794a01768f160 0x20bb00c01e70e1c0

def z573 : W := mkw 0x08ec00ea0058008a 0xf9fc00ff007c000f

def z574 : W := mkw 0x08ec00ea001001aa 0xf8fc00ff000003ff

def z575 : W := mkw 0x32ffb5ea1beed800 0x77ffffc01ffffc00

def z576 : W := mkw 0x22ffd4fa98000000 0x6afbe0f0fc000000

def z577 : W := mkw 0x010800480c1020c8 0x000000c01c0001c0

def z578 : W := mkw 0x12f51500036c5800 0x75fc1f0003fc1c00

def z579 : W := mkw 0x08c000a0035801aa 0xedc000f003fc03ff

def z580 : W := mkw 0x13ff9c4c6f79f6cc 0x7fbb18ccfe73ffcc

def z581 : W := mkw 0x27fffeffffb3f7fc 0x7ffffffffff3fffc

def z582 : W := mkw 0xb2fffffffbefde15 0xfffffffffffffe3f

def z583 : W := mkw 0x92f7b50023efde15 0xf7ffff0003fffe3f

def z584 : W := mkw 0x80000b0560050e05 0xdf041f0fe00f1e0f

def z585 : W := mkw 0x0ccae0fab793a3fa 0xeec3e0ffff83e3ff

def z586 : W := mkw 0x04c040b0b7012370 0x6cc000f0ff8003f0

def z587 : W := mkw 0x92f7ff15e3efde15 0x77ffff00e3fffc00

def z588 : W := mkw 0x06f7f4b0b783a370 0x7efffff0ff83e3f0

def z589 : W := mkw 0x0011100000205000 0x020318000003fc00

def z590 : W := mkw 0x0000000000000000 0x5844003f00000000

def z591 : W := mkw 0x22f7deb7d8000000 0x0247ff33fc000000

def z592 : W := mkw 0x082c004a0058008a 0xdd7c003f01fc023f

def z593 : W := mkw 0x011910480c3070c8 0x77bb18c01e73fdc0

def z594 : W := mkw 0x12f7b50000a6d800 0x72ffff000003fc00

def z595 : W := mkw 0x04c2e0b0b783a370 0xffc7e0ffff8fe3ff

def z596 : W := mkw 0x00c800e8031001a8 0x7df800fc03f003fc

def z597 : W := mkw 0x80086b5de0970e9d 0xfffcffffe3ff1fff

def z598 : W := mkw 0x23ffdeffdc3070c8 0x7afffffffe70e1c0

def z599 : W := mkw 0x0008004800100088 0x080000cc000003cc

def z600 : W := mkw 0x0119184c6c217644 0x7abb18ccfc03fc00

def z601 : W := mkw 0x8800210023df0fbf 0x8500000003ff1fff

def z602 : W := mkw 0x0000210000860800 0x0200ff0000031c00

def z603 : W := mkw 0x04c2c0b0b4012370 0x6ac3e0f0fc0003f0

def z604 : W := mkw 0x1000210003ce8800 0x00000000018c0000

def z605 : W := mkw 0x011910482c3172c8 0x6ebb00c0fe73e3c0

def z606 : W := mkw 0x0000010000040800 0x11041f00000c1c00

def z607 : W := mkw 0x011110000c207040 0x000300001c00e000

def z608 : W := mkw 0x093d184e6c7976ce 0xffbf18cffe7fffcf

def z609 : W := mkw 0x0019104800305088 0x7fbb18cc0273ffcc

def z610 : W := mkw 0x100000000368d000 0x000000000270e000

def z611 : W := mkw 0x84c2e3b1b787ab71 0xeec7e7f3ff8fe3f3

def z612 : W := mkw 0x0108084c6c3176cc 0x0d0000ccfe73ffcc

def z613 : W := mkw 0x02f7de15c0000000 0x7affff3fe0000000

def z614 : W := mkw 0x09000000277977ee 0x8500000003ffffff

def z615 : W := mkw 0x09ec08ee6f5927ee 0xfdfc00fffffc03ff

def z616 : W := mkw 0x01000000043070c8 0x000000000270e1c0

def z617 : W := mkw 0x04004010b4012250 0x00000000fc000000

def z618 : W := mkw 0x882c6b5fe0df0e9f 0xdf7cff3fe1ff1e3f

def z619 : W := mkw 0x01dbd8fcfc3176cc 0x7ffbf8fcfe73ffcc

def z620 : W := mkw 0x22ff94ea18000000 0x72ffffc01c000000

def z621 : W := mkw 0x8000000020010615 0x800000000000023f

def z622 : W := mkw 0x0400200003828130 0x0000000001800030

def z623 : W := mkw 0x04c2e8b4f783a774 0x7fc3f8fcff83fffc

def z624 : W := mkw 0x8402eb15f487ae55 0xdf47ff3ffd8ffe3f

def z625 : W := mkw 0x80006a15e0830615 0xce40e03fe183023f

def z626 : W := mkw 0x2313de15fc217644 0x0203ff00fc03fc00

def z627 : W := mkw 0x133d1d4c6c7d7ecc 0x7fbf1fccfe7fffcc

def z628 : W := mkw 0x81086b5dec972edd 0xdf44fffffd8f1fff

def z629 : W := mkw 0x21195afffc3176cc 0x7fbb18fffe73ffcc

def z630 : W := mkw 0x0000000020010604 0x0500000000031e0c

def z631 : W := mkw 0x81006b15e4b77edd 0xdf44ff3fe3ffffff

def z632 : W := mkw 0x80006b15e0870e15 0x8a00ff3fe0031e3f

def z633 : W := mkw 0x0919184c6f7977ee 0xffbb18ccffffffff

def z634 : W := mkw 0x04c2e0b0b483a250 0x6ac3e0f0fc03e000

def z635 : W := mkw 0x1af7b50003fed9aa 0xf7ffff0003ffffff

def z636 : W := mkw 0x80004a15e0010615 0xdf00183fe0031e3f

def z637 : W := mkw 0x08ec00ea035801aa 0x6cf800f003f003f0

def z638 : W := mkw 0x011910480c3070c8 0x7dbb00cc1e70e3cc

def z639 : W := mkw 0x0119184c4c3070c8 0x7abb18ccfe70e1c0

def z640 : W := mkw 0x22ff94ea18000000 0x78ff00ff1c000000

def z641 : W := mkw 0x0000210000860800 0x0044e700018c0000

def z642 : W := mkw 0x12e6840003488000 0x0000000000000000

def z643 : W := mkw 0x09ec00ea277977ee 0xfdfc00ff03ffffff

def z644 : W := mkw 0x00ec00ea00100088 0x7dfc00ff027003cc

def z645 : W := mkw 0x80002b0540860c05 0xd744ff0f018f1c0f

def z646 : W := mkw 0x1aeea5ea03de89aa 0xfdfce7ff03fc03ff

def z647 : W := mkw 0x01fd184c6f7976cc 0x7fff18ccffffffcc

def z648 : W := mkw 0x05db90e81f30f1e8 0x20bb00c01e70e1c0

def z649 : W := mkw 0x0000080464012644 0x7f8318ccfe03ffcc

def z650 : W := mkw 0x08ec08ee635907ae 0xfffc18ffe3ff1fff

def z651 : W := mkw 0x18ec21ea03fed9aa 0xfdfc00ff03ffffff

def z652 : W := mkw 0x0ceee0fa93da81ba 0xfdfce0ff03fc03ff

def z653 : W := mkw 0x000000a000000120 0x080000f0000003f0

def z654 : W := mkw 0x8000210020870e15 0xd744ff00018f1e3f

def z655 : W := mkw 0x010008046c012644 0x00000000fc000000

def z656 : W := mkw 0x12e6a50003ce8800 0x75fce70003fc0000

def z657 : W := mkw 0x233d1e4f6c3176cc 0x7fbf1fcffe73ffcc

def z658 : W := mkw 0x22ffdeffd8000000 0x28bb00fffc000000

def z659 : W := mkw 0x1bffbdee6fffffee 0xffffffffffffffff

def z660 : W := mkw 0x01000000243176cc 0x6f8300c0fe73ffcc

def z661 : W := mkw 0x0000000000100088 0x05000000027003cc

def z662 : W := mkw 0x22e6ceb7d0000000 0x5a44ff3fe0000000

def z663 : W := mkw 0x0402e010b483a250 0x4e43e030fd83e230

def z664 : W := mkw 0x84c2eab5f783a775 0xeec3e0ffff83e3ff

def z665 : W := mkw 0x12e6a50003eed800 0x0544e70003fffc00

def z666 : W := mkw 0x00004a15e0010604 0x5f44ff3fe0031e0c

def z667 : W := mkw 0x84006bb5f4872f75 0xdf44fffffd8f1fff

def z668 : W := mkw 0x12f7b40003ead000 0x66fbe00003f3e000

def z669 : W := mkw 0x00c2800000000000 0x62c3e00000000000

def z670 : W := mkw 0x0119184c6c3176cc 0x0a0318ccfc03ffcc

def z671 : W := mkw 0x80004a15e0010615 0xda44ff3fe000023f

def z672 : W := mkw 0x08e40000035801aa 0xf5fc000003fc03ff

def z673 : W := mkw 0x0402e010b783a370 0x0603e000ff83e3f0

def z674 : W := mkw 0x08000000035801aa 0x00000000027001c0

def z675 : W := mkw 0x0000080460010604 0x0800000ce000020c

def z676 : W := mkw 0x1235350000ee5800 0x577cff0001ff1c00

def z677 : W := mkw 0x04cae0f8b793a3f8 0x7ffbe0fcfff3e3fc

def z678 : W := mkw 0x0108084c6c1126cc 0x7db800ccfe7003cc

def z679 : W := mkw 0x80004a15e0010615 0xdd44003fe18c023f

def z680 : W := mkw 0x0000601080820010 0x0040e03001800030

def z681 : W := mkw 0x011118046c217644 0x6e8318c0fe03ffc0

def z682 : W := mkw 0x02f7b40003828000 0x76ffff000383e000

def z683 : W := mkw 0x92351f05406c5c05 0x913c1f0f007c1c0f

def z684 : W := mkw 0x12f794000368d000 0x72ffff000270e000

def z685 : W := mkw 0x12240500004c0800 0x00040700000c0000

def z686 : W := mkw 0x0119184c6c3176cc 0x1538180c0273ffcc

def z687 : W := mkw 0x00c2a10003868800 0x77c7ff00038ffc00

def z688 : W := mkw 0x0cc2e0b0b7dba3fa 0xefc3e0f0ffffe3ff

def z689 : W := mkw 0x01dbb84c6fb3f6cc 0x7ffbf8ccfff3ffcc

def z690 : W := mkw 0x12f7ff15c3eed800 0x7fffff3fe3fffc00

def z691 : W := mkw 0x0000000000000000 0x5700180000031c00

def z692 : W := mkw 0x04c2a0002783a370 0x66c3e0000383e3f0

def z693 : W := mkw 0x36ffffffffeffb70 0x7ffffffffffffff0

def z694 : W := mkw 0x08ec60faa3db03ba 0xfffce0ffe3ff03ff

def z695 : W := mkw 0x08ec00ea035801aa 0x75fc00c003fc01c0

def z696 : W := mkw 0x1afd15ea037c59aa 0xfdfc1fff03fc1fff

def z697 : W := mkw 0x223d1e4f48000000 0x7abf1fcffc000000

def z698 : W := mkw 0x84c2ebb5f3878f35 0xdf44ff3fe18f1e3f

def z699 : W := mkw 0x26ff94ea1f00a160 0x20bb00c01e00e1c0

def z700 : W := mkw 0x22ff9eef58000000 0x30bf1fcf1c000000

def z701 : W := mkw 0x223d5e5fc8000000 0x5a7cff3fe0000000

def z702 : W := mkw 0x1313bd046ca7fe44 0x0203ff00fc03fc00

def z703 : W := mkw 0x050848fcfc1127fc 0x080000fcfc0003fc

def z704 : W := mkw 0x0000000000000000 0x4c40003001800230

def z705 : W := mkw 0x000040b090000000 0x080000f0fc000000

def z706 : W := mkw 0x22ffffffd8860800 0x7ffffffffd8f1c00

def z707 : W := mkw 0x04c2a0002783a370 0x6ec3e0c0ff83e3f0

def z708 : W := mkw 0x12f7b50003eed800 0x157cff0003fffc00

def z709 : W := mkw 0x0000000027012360 0x6e8300c0ff83e3f0

def z710 : W := mkw 0x04c2c0b0b701a360 0x6ec3e0f0fe03e3c0

def z711 : W := mkw 0x23ffdeffd8205404 0x7afffffffc001c00

def z712 : W := mkw 0x8ce6e3b393ce8933 0x8044e733018c0033

def z713 : W := mkw 0x0119184c6c3176cc 0x7abb18ccfe73fdc0

def z714 : W := mkw 0x0000000024012644 0x6f8300c0fe03ffcc

def z715 : W := mkw 0x14e421a027effb70 0x7dfc00f003fffff0

def z716 : W := mkw 0x04004010b4012250 0x6e8300c0fe03e3c0

def z717 : W := mkw 0x00dbdafdd8000000 0x7afffffffc000000

def z718 : W := mkw 0x1c00210027fffbfa 0x8500000003ffffff

def z719 : W := mkw 0x04c2c0b09700a160 0x6ec3e0f0ff80e3f0

def z720 : W := mkw 0x09f518a66f697766 0x82471833fd8ffc33

def z721 : W := mkw 0xa313ff15fca77e55 0x0203ff00fc03fc00

def z722 : W := mkw 0x2affdeffdb5801aa 0x7ffffffffffc01c0

def z723 : W := mkw 0x04c280a03701a360 0x6ec300f0ff83e3f0

def z724 : W := mkw 0x12e6a50027cfaa40 0x6ec7e7c0ff8fe3c0

def z725 : W := mkw 0x0119184c6c3176cc 0x6ebb18c0fe73ffc0

def z726 : W := mkw 0x80006b15e4872e55 0xdf44ff3fe38fffff

def z727 : W := mkw 0x36e6e7b393ce8930 0x0044e733018c0030

def z728 : W := mkw 0x1af7b50203eed802 0xf7ffff0303fffc03

def z729 : W := mkw 0x12f7b50003eed800 0x27bbff0003fffc00

def z730 : W := mkw 0x22eeceffd8000000 0x5a44fffffc000000

def z731 : W := mkw 0x013d184c4878548c 0x113c180c007c1c0c

def z732 : W := mkw 0x84006b15f4872e55 0xdf44ff3ffd8f1e3f

def z733 : W := mkw 0x84c2e1b0b787af75 0xffc7e0ffff8fffff

def z734 : W := mkw 0x02f7940000000000 0x7affffc0fc000000

def z735 : W := mkw 0x2bffdeffdb7855ae 0xfffffffffffc1fff

def z736 : W := mkw 0x29084afffc1127ee 0x880000fffc0003ff

def z737 : W := mkw 0x0119184c6831568c 0x1538180c00731e0c

def z738 : W := mkw 0x0402e010b483a250 0x6ec3e0f0ff83e3f0

def z739 : W := mkw 0x8100210024972edd 0x85000000018f1fff

def z740 : W := mkw 0x08e40000035801aa 0xfdfc003f03fc03ff

def z741 : W := mkw 0x22ffdeffd8100088 0x7afffffffc0003cc

def z742 : W := mkw 0x0402e010b483a250 0x0a03e0c0fc03e3c0

def z743 : W := mkw 0x84c2e1b0b787af75 0x6ec3e0f0ff83fff0

def z744 : W := mkw 0x00195a5dc8000000 0x7abbffccfc000000

def z745 : W := mkw 0x80006b15e0870e15 0x9344ff3fe18f1c3f

def z746 : W := mkw 0x85084afdfc1127fd 0x880000fffc0003ff

def z747 : W := mkw 0x22ff9e4f48000000 0x7affffcffc000000

def z748 : W := mkw 0x04c040b0b7012370 0x6ec300f0ff83e3f0

def z749 : W := mkw 0x2a13de15db5801aa 0x8703ff00fffc03ff

def z750 : W := mkw 0x00195a5dc8100088 0xfffffffffffc03ff

def z751 : W := mkw 0x1400210027a7fb70 0x040000000383fff0

def z752 : W := mkw 0x22ffd4fa98000000 0x7afffff0fc000000

def z753 : W := mkw 0x1235350000ee5800 0x77ffff0003fffc00

def z754 : W := mkw 0x08ee80ea035881aa 0xfdff00ff03fce3ff

def z755 : W := mkw 0x32f7b5001beed800 0x77ffff001ffffc00

def z756 : W := mkw 0x80006b15c0860c15 0xd744ff3f018f1c3f

def z757 : W := mkw 0x23ffdeffd810048c 0x7afffffffc00000c

def z758 : W := mkw 0x02139c0448000000 0x0203ff00fc000000

def z759 : W := mkw 0x04c020a02783a370 0x6ec300f0ff83e3f0

def z760 : W := mkw 0x00084a5dc8000000 0x5a44fffffc000000

def z761 : W := mkw 0x0119184c6c3176cc 0x7fffffccfe73ffcc

def z762 : W := mkw 0x08ec00ea035801aa 0xffff00fffffc03ff

def z763 : W := mkw 0x01080048243176cc 0x7fbb00ccfe73ffcc

def z764 : W := mkw 0x80006b15e0870e15 0x9944ff3fe18c1e3f

def z765 : W := mkw 0x00c2c0b0b7012360 0x6ec3e0f0ff83e3f0

def z766 : W := mkw 0x23ffdeffd8305088 0x7afffffffc700000

def z767 : W := mkw 0x04c2e0b0b783a370 0x0a43e0f0fd83e3f0

def z768 : W := mkw 0x1a1bb5ea00b6d9aa 0x8a03ffff0003ffff

def z769 : W := mkw 0x23e6c6b3b43176cc 0x0544e7330273ffcc

def z770 : W := mkw 0x00eecaffd0000000 0x7afffffffc000000

def z771 : W := mkw 0x04c2c0b09700a160 0x2283e0c0fe00e1c0

def z772 : W := mkw 0x2aeeceffdb5801aa 0x8844e7fffd8c03ff

def z773 : W := mkw 0x2affdeffdb5801aa 0x7ffffffffe7003cc

def z774 : W := mkw 0x12f7b50003eed920 0x77ffff0003fffff0

def z775 : W := mkw 0x011910482c3176cc 0x6fbb00c0fe73ffcc

def z776 : W := mkw 0xa2ffb5ea38870e15 0xa5bb00c01d8f1e3f

def z777 : W := mkw 0x0c2ee05ab4dba2da 0x933fe00ffc7fe00f

def z778 : W := mkw 0x22ffdeffd8000000 0x32bfffcffc000000

def z779 : W := mkw 0x80006b15c0860c15 0xdd44ff3f018c1e3f

def z780 : W := mkw 0x92f7b50003eed811 0xf7ffff0003fffc33

def z781 : W := mkw 0x0000000024012240 0x228300c0fe03e1c0

def z782 : W := mkw 0x1235350003eed800 0x577cff0003fffc00

def z783 : W := mkw 0x92f7de15e369d615 0xa8bb003fe270e23f

def z784 : W := mkw 0x81006b15ec872e55 0xdf44ff3ffd8f1e3f

def z785 : W := mkw 0x00c2e0b093828120 0x6ec3e0f0ff83e3f0

def z786 : W := mkw 0x00004a15c0000000 0x7ac7fffffc000000

def z787 : W := mkw 0x84006b15e487ae55 0xdf44ff3fe18ffe3f

def z788 : W := mkw 0x36e6e7b3b7cfab70 0x6ec7e7f3ff8fe3f0

def z789 : W := mkw 0x0213d41090000000 0x0203ff00fc000000

def z790 : W := mkw 0x0213940000205000 0x77bbff000273fc00

def z791 : W := mkw 0x04c2e0b0b7cba370 0x6fc3e0f0ffffe3f0

def z792 : W := mkw 0x04c2c0b0b701a370 0x6cc300f0ff80e3f0

def z793 : W := mkw 0x8000210020870e15 0xdf44ff3f018f1e3f

def z794 : W := mkw 0x2affdeffdb5801aa 0x22bbffc0fe7001c0

def z795 : W := mkw 0x80006b15e0870e15 0xffc4ffffe38f1fff

def z796 : W := mkw 0x12f7b50003eed800 0x7fffffc0fffffc00

def z797 : W := mkw 0x02ff9c4c4b580088 0x7fffffccfffc03cc

def z798 : W := mkw 0x221bde5dd8000000 0x123bff0cfc000000

def z799 : W := mkw 0x22e6ceb7d0000000 0x7ac7fffffc000000

def z800 : W := mkw 0x88ec6bffe3df0fbf 0x22b8ffc0e2731dc0

def z801 : W := mkw 0x1237b50000eed800 0x023bff000073fc00

def z802 : W := mkw 0x05dbf8fcdbb2d5bc 0x1178f83c01f01c3c

def z803 : W := mkw 0x22f7deb7d8000000 0x0203ff00fc000000

def z804 : W := mkw 0x263d3e4f6f83a370 0x143c1f0f0383e3f0

def z805 : W := mkw 0x223fde5fd8000000 0x7abfffcffc000000

def z806 : W := mkw 0x2aeec6fb935801aa 0xffffe7fffffc03ff

def z807 : W := mkw 0x0aee84ea035801aa 0xfdfce7ff03fc03ff

def z808 : W := mkw 0x28ec00ea1b5801aa 0xfdfc00ff1ffc03ff

def z809 : W := mkw 0x26c2e6b1b783a370 0x6ec3e7f0ff83e3f0

def z810 : W := mkw 0x00d3b10003a6d800 0x77ffff0003fffc00

def z811 : W := mkw 0x22f7deb7d8000000 0x6ac7fff3fc000000

def z812 : W := mkw 0x22ffdeffd8100088 0xfffffffffffc03ff

def z813 : W := mkw 0x02ff9cee48000000 0x7afffffffc000000

def z814 : W := mkw 0x00f5310003ee5800 0x77ffff0003fffc00

def z815 : W := mkw 0x81191a4d6c3176cd 0xffbb18cffe73ffcf

def z816 : W := mkw 0x04c2e0b09782a160 0x6ec3e0f0ff83e1c0

def z817 : W := mkw 0x16c2e5b0b787ab70 0x6ec3e7f0ff83e3f0

def z818 : W := mkw 0x00c060b0a7832370 0x6ec3e0f0ff83e3f0

def z819 : W := mkw 0x2202c61190000000 0x0203e700fc000000

def z820 : W := mkw 0x1af7b50003eed922 0xf7ffff0003fffc33

def z821 : W := mkw 0x04e6e0b0b783a370 0x7effe0f0ff83e3f0

def z822 : W := mkw 0x1119194c487c5c8c 0x1138180c007c1c0c

def z823 : W := mkw 0x22ffde5fd8000000 0x72ffff0ffc000000

def z824 : W := mkw 0x84c28ba55704ad65 0xb1871fcf1e0cfdcf

def z825 : W := mkw 0x2affdeffd8000122 0xfafffffffc000033

def z826 : W := mkw 0x00c2c0b090000000 0x7ac7fff0fc000000

def z827 : W := mkw 0x22ffdeffd8480000 0x7bfffffffc7c0000

def z828 : W := mkw 0x8100210024a77e55 0x000000000003fc00

def z829 : W := mkw 0x00e4000027492240 0x7fff00c0ffffe3c0

def z830 : W := mkw 0x04c2e0b0b783a370 0xefc3e0f0ff8fe3ff

def z831 : W := mkw 0x0000000024012240 0x7f8318c0fe03ffc0

def z832 : W := mkw 0x02ffd4fa90000000 0x7afffffffc000000

def z833 : W := mkw 0x082c004a035801aa 0xdd7c003f03fc03ff

def z834 : W := mkw 0x0402e0b0b483a370 0x4e43e0f0fd83e3f0

def z835 : W := mkw 0x0119184c6c3176cc 0x7fff18ccffffffcc

def z836 : W := mkw 0x2213de15d8205000 0x0203ff00fc03fc00

def z837 : W := mkw 0x3affdeffdb78d1aa 0x7afffffffe70e1c0

def z838 : W := mkw 0x22ffdeffd8000000 0x7ffffffffe700000

def z839 : W := mkw 0x2affdeffd858008a 0xfffffffffdfc023f

def z840 : W := mkw 0x080800ea035801aa 0xfdb800ff03fc03ff

def z841 : W := mkw 0x04c2e0b0b783a370 0xeec3e0ffff83e3ff

def z842 : W := mkw 0x2affdeffdb480122 0xfeffffffff8c03f3

def z843 : W := mkw 0x00004a15e0010604 0xdf44ff3fe18f1e3f

def z844 : W := mkw 0x00c2e010a783a250 0x6ec3e0f0ff83e3f0

def z845 : W := mkw 0x22ffdeffdb1001a8 0x7ffffffffff003fc

def z846 : W := mkw 0x2237de17d8000000 0x0207ff03fc000000

def z847 : W := mkw 0x0402e010b783a370 0x6e83e0c0ff83e3f0

def z848 : W := mkw 0x22ffdeffd8000000 0x7ffffffffc031c00

def z849 : W := mkw 0x22ffdeffd8000000 0x72ffffc0fc000000

def z850 : W := mkw 0x13eead4c6fdfaecc 0x0844e7ccfd8c03cc

def z851 : W := mkw 0x2affdeffd858008a 0x7afffffffc700000

def z852 : W := mkw 0x21084a5dfc1126cc 0x080000ccfc0003cc

def z853 : W := mkw 0x221bde5fd8000000 0x0203ff0ffc000000

def z854 : W := mkw 0x9100210027fffedd 0x8500000003ffffff

def z855 : W := mkw 0x04c2c0b0b701a370 0x208300c0fe00e1c0

def z856 : W := mkw 0x2affdeffd81001aa 0x7afffffffc0001c0

def z857 : W := mkw 0x00c0000027012240 0x6ec300c0ff83e3c0

def z858 : W := mkw 0x2affdeffdb5801aa 0xfafffffffe7003ff

def z859 : W := mkw 0x22eeceffd8000000 0x6ac7e7fffc000000

def z860 : W := mkw 0x00115a15c8000000 0x0203ff00fc000000

def z861 : W := mkw 0x00c2e0b0b783a240 0x6ec3e0f0ff83e3c0

def z862 : W := mkw 0x163555b0b46d7b70 0x193c1ff0fc7c1ff0

def z863 : W := mkw 0x0119184c6c3176cc 0x7ffb18fcfff3fffc

def z864 : W := mkw 0x22ffdeffd8000000 0x7efffffffd800230

def z865 : W := mkw 0x223fdeffd8000000 0x1a3ffffffc000000

def z866 : W := mkw 0x840021002487ae55 0x000000000003fc00

def z867 : W := mkw 0x22ffdeffd8000000 0x187cfffffc000000

def z868 : W := mkw 0x2affdeffdb58008a 0xfffffffffffc000f

def z869 : W := mkw 0x2ee6e6b3b7cba372 0xeec7e7f3ff8fe3f3

def z870 : W := mkw 0x00c2a0a02783a360 0x6ec3e0f0ff83e3f0

def z871 : W := mkw 0x8500210027b7fffd 0x8500000003ffffff

def z872 : W := mkw 0x22ffd6fb98000000 0x6affe7f3fc000000

def z873 : W := mkw 0x26e6e4b2b783a370 0x6ec3e0f0ff83e3f0

def z874 : W := mkw 0x0019184c6c217240 0x7fbb18ccfe73ffc0

def z875 : W := mkw 0x30086bffdbeed800 0x0d0000fffffffc00

def z876 : W := mkw 0x04c2e0b0b783a370 0x2683e0c0ff83e3f0

def z877 : W := mkw 0x221bdeffd8000000 0x0203ffc0fc000000

def z878 : W := mkw 0x22ffdeffd8000000 0x7efffffffe03e000

def z879 : W := mkw 0x06e6e4b0b783a370 0x6ec7e7f0ff83e3f0

def z880 : W := mkw 0x040020002483a250 0x6e8300c0fe03e3c0

def z881 : W := mkw 0x04e6e0b2b783a370 0x6ec7e0f3ff83e3f0

def z882 : W := mkw 0x933d1f4d487c5c8d 0x913c1f0f007c1c0f

def z883 : W := mkw 0x08080048035801aa 0xfdfc00ff03fc03ff

def z884 : W := mkw 0x0019184c48305088 0x7fbb18ccfe73ffcc

def z885 : W := mkw 0x12f7b50003eed800 0x7fffffc003ffffc0

def z886 : W := mkw 0x0119184c4830548c 0x5738180c00731c0c

def z887 : W := mkw 0x1213b50000a6d800 0x133bff000073fc00

def z888 : W := mkw 0x22ffdeffd8000000 0x127fff3ffc000000

def z889 : W := mkw 0x221bdeffd8000000 0x5a47fffffc000000

def z890 : W := mkw 0x2213de15d8000000 0xdf47ff3ffd8c023f

def z891 : W := mkw 0x08ec00ea035801aa 0x957c003f03fc03ff

def z892 : W := mkw 0x80006b15e4872e55 0xdf44fffffd8f1fff

def z893 : W := mkw 0x0002ca15d0000000 0x0203ff00fc000000

def z894 : W := mkw 0x12f7b50003eed800 0x7fffff3f03fffc00

def z895 : W := mkw 0x231bde5dd830548c 0x133bff0cfc701c0c

def z896 : W := mkw 0x0119394c48b65c8c 0x577cff0c01ff1c0c

def z897 : W := mkw 0x22ffdeffd8000000 0x7abbffccfc000000

def z898 : W := mkw 0x040060b0b783a370 0x6e8300f0ff83e3f0

def z899 : W := mkw 0x333d1f4f487c5c8c 0x113c1f0f007c1c0c

def z900 : W := mkw 0x22c2c6b190000000 0x6ac3e7f0fc000000

def z901 : W := mkw 0x22ffdeffdb000000 0x7effffffff800000

def z902 : W := mkw 0x80006b15e4872e55 0xdf47ff3ffd8ffe3f

def z903 : W := mkw 0x80006b15e0870e15 0x9544ff3f018f1e3f

def z904 : W := mkw 0x16f7b5a013eed920 0x77ffff0003fffc00

def z905 : W := mkw 0x02f7b50000a65800 0x77ffff0003fffc00

def z906 : W := mkw 0x04c2e0b0b783a370 0x66c3e0c0ff83e1c0

def z907 : W := mkw 0x0400000024012370 0x6e8300c0fe03e3f0

def z908 : W := mkw 0x81191a4d4830548d 0x9138180f00701c0f

def z909 : W := mkw 0x04c2a0a03783a360 0x6ec3e0c0ff83e3c0

def z910 : W := mkw 0x2aee84ea135801aa 0xfdfc00ff03fc03ff

def z911 : W := mkw 0x08ee80ea135801aa 0xfdff00ff1ffc03ff

def z912 : W := mkw 0x223fde5fd8000000 0x023bff00fc000000

def z913 : W := mkw 0x1237b50000eed800 0x77bfff00027ffc00

def z914 : W := mkw 0x1011310003eed800 0x77ffff0003fffc00

def z915 : W := mkw 0x2affdeffdb5801aa 0xfafffffffffc01f3

def z916 : W := mkw 0x000020002783a240 0x6e8300c0ff83e3c0

def z917 : W := mkw 0x2affdeffdb7851aa 0xffffffffffffffff

def z918 : W := mkw 0x1237b50003eed800 0x173fff0003fffc00

def z919 : W := mkw 0x02f7d4b093480120 0x7ffffff0fffc03f0

def z920 : W := mkw 0x04c280a01700a160 0x6a8300c0fe00e1c0

def z921 : W := mkw 0x0aff9cee4b5801aa 0xfffffffffffc03ff

def z922 : W := mkw 0x12f794000368d000 0x77ffff000273fc00

def z923 : W := mkw 0x23191e4d6c3176cc 0x7fbb1fccfe73ffcc

def z924 : W := mkw 0x00c000a027012360 0x6e8300c0fe03e3c0

def z925 : W := mkw 0x01084a5dec1126cc 0x080000fffc0003cc

def z926 : W := mkw 0x84c2e3b1b787ab71 0x6ec3e7f0ff83e3f0

def z927 : W := mkw 0x32f7b5a213eed800 0x77ffff0003fffc00

def z928 : W := mkw 0x23191e4d4830548c 0x11381f0c00701c0c

def z929 : W := mkw 0x16e6e5b0b7cfab70 0x7fc7fff0ff8ffff0

def z930 : W := mkw 0x04c2c0b0b701a370 0x6e8300f0fe03e3f0

def z931 : W := mkw 0x0affd4fa935801aa 0xfffffffffffc03ff

def z932 : W := mkw 0x84c2e1b0b787ab71 0xeec3e0f0ff8fe3f3

def z933 : W := mkw 0x00c2c2b190000000 0x6ac7e7f3fc000000

def z934 : W := mkw 0x3ae6e7b393ce8922 0x8044e733018c0033

def z935 : W := mkw 0x0000000024012240 0x6ec300f0ff83e3f0

def z936 : W := mkw 0x00004ab5d0000000 0x5a44fffffc000000

def z937 : W := mkw 0x8119394c68b75e9d 0x9538180c01ff1e3f

def z938 : W := mkw 0x1bff94ea0f78f1ea 0x20bb00c01e70e1c0

def z939 : W := mkw 0x093d184e4878548e 0x1138180c00701c0c

def z940 : W := mkw 0x2affdeffd81001aa 0xfffffffffd8c03ff

def z941 : W := mkw 0x1100210024b7fecc 0x050000000273ffcc

def z942 : W := mkw 0x1400210027cfab70 0x04000000038fe3f0

def z943 : W := mkw 0x04c2c0b0b701a370 0x6ac3e0f0fe00e3f0

def z944 : W := mkw 0x08e400a227492362 0xeec700f3ff8fe3f3

def z945 : W := mkw 0x32f7de15db68d000 0x22bbff00fe70e000

def z946 : W := mkw 0x28084affd81001aa 0xdf44fffffd8c03ff

def z947 : W := mkw 0xa6e6e7b3b787ab71 0xeec7e7f3ff8fe3f3

def z948 : W := mkw 0x84c021a02787af75 0xfdc400ff038fffff

def z949 : W := mkw 0x12f7b5a203eed800 0x77ffff3303fffc00

def z950 : W := mkw 0x9613ff15f4a7fe55 0x0203ff00fc03fc00

def z951 : W := mkw 0x0002c010b4012240 0x6e83e0c0fe03e3c0

def z952 : W := mkw 0x00c280002701a240 0x6e8300c0fe03e3c0

def z953 : W := mkw 0x22f7d6b390000000 0x7afffff3fc000000

def z954 : W := mkw 0x16f7b50003eed930 0x77ffff0003fffc30

def z955 : W := mkw 0x22ffdeffd8000000 0x22fffff3fc000000

def z956 : W := mkw 0x0000000024012240 0x288300c0fe00e3c0

def z957 : W := mkw 0x12f7b5a003eed800 0x7ffffff003fffc00

def z958 : W := mkw 0x2213de15d8000000 0x1207ff0ffc000000

def z959 : W := mkw 0x0119184c6c3176cc 0xffbb18ccffffffff

def z960 : W := mkw 0x01191a4d4830548c 0x113c1f0f00701c0c

def z961 : W := mkw 0x00115a15c8000000 0x5a47ff3ffc000000

def z962 : W := mkw 0x1af7b5a203eed922 0xfffffff303fffff3

def z963 : W := mkw 0x221bdeffd8000000 0x7abbfffffc000000

def z964 : W := mkw 0x011118046c217644 0x7fbb18c0fe73ffc0

def z965 : W := mkw 0x2a1bdeffd81001aa 0x8a03fffffc0003ff

def z966 : W := mkw 0x04c2e0b0b783a370 0x7fc3e0fcff83e3fc

def z967 : W := mkw 0x00c2e0b0b4832250 0x6ec3e0f0ff83e3f0

def z968 : W := mkw 0x08ec00ea035801aa 0xffff00ff03ffe3ff

def z969 : W := mkw 0x04c2e0b0b783a370 0xeec7e0f3ff8fe3f3

def z970 : W := mkw 0x1100210027effe44 0x0500000003fffc00

def z971 : W := mkw 0x20004a15d8000000 0x5a44ff3ffc000000

def z972 : W := mkw 0x0402e0b0b783a370 0x0e03e0f0ff83e3f0

def z973 : W := mkw 0x2313de15d8205404 0x0203ff00fc001c00

def z974 : W := mkw 0x0119184c6c3176cc 0xffbf18cffe7fffcf

def z975 : W := mkw 0x2affdeffd858008a 0xfffffffffe7c03cf

def z976 : W := mkw 0x12f79500006c5800 0x77ffff00027ffc00

def z977 : W := mkw 0x22ffdeffd8100088 0x7afffffffe7001c0

def z978 : W := mkw 0x22ffdeffdb480000 0x7afffffffd8c0000

def z979 : W := mkw 0x011910482c3172c8 0x7fbb18c0fe73ffc0

def z980 : W := mkw 0x84c2e1b0b787af75 0xffc7fff0ff8fffff

def z981 : W := mkw 0x20ec4affd8000000 0x7afcfffffc000000

def z982 : W := mkw 0x0119184c6c3176cc 0x7fff18fffe73ffcc

def z983 : W := mkw 0x0ce6e0b2b7cba372 0xffffe0f3ffffe3f3

def z984 : W := mkw 0x04c2c0b09700a160 0x288300f0fe00e1c0

def z985 : W := mkw 0x1af7b5a203eed922 0xffffff3f03fffe3f

def z986 : W := mkw 0x22f7deb7d8000000 0x72ffff33fc000000

def z987 : W := mkw 0x1b3d1d4e487c5c8e 0x913c1f0f007c1c0f

def z988 : W := mkw 0x08ec00ea035801aa 0xfffcffff03fc03ff

def z989 : W := mkw 0x04c280a03701a360 0x288300c0fe00e3c0

def z990 : W := mkw 0x84c2e3b1b787ab71 0xffc7fff3ff8ffff3

def z991 : W := mkw 0x04c2e0b0b483a250 0x6ec3e0f0fe03e3c0

def z992 : W := mkw 0x22ffdeffd8000404 0x7bfffffffc001c0c

def z993 : W := mkw 0x1100210024a7fe44 0x000000000003fc00

def z994 : W := mkw 0x2b3d1e4f4878548e 0x913c1f0f007c1c0f

def z995 : W := mkw 0x23ffdeffd830548c 0x7ffffffffe73fc0c

def z996 : W := mkw 0x9313ff15eca7fe55 0x0203ff00fc03fc00

def z997 : W := mkw 0x04c2e0b0b783a370 0x7fc7e0f0ff8fe3f0

def z998 : W := mkw 0x22ffdeffd8205000 0x7bfffffffc701c00

def z999 : W := mkw 0x04e6e0b0b7cba370 0x6ec7e0f0ff8fe3f0

def z1000 : W := mkw 0x0919184c4878548e 0x9138180c007c1c0f

def z1001 : W := mkw 0x233d1c4e4830548c 0x1138180c00701c0c

def z1002 : W := mkw 0x0000200024832250 0x6e8300c0ff83e3f0

def z1003 : W := mkw 0x22ffdeffd8000000 0x7efffffffe0003c0

def z1004 : W := mkw 0x84c2e3b1b787ab71 0xffc7e7ffff8fe3ff

def z1005 : W := mkw 0x22ffdeffd8000000 0x2abbfffffc000000

def z1006 : W := mkw 0x0402c0b0b401a370 0x080300f0fc00e3f0

def z1007 : W := mkw 0x223fde5fd8000000 0x5a7fff3ffc000000

def z1008 : W := mkw 0x2237de15d8000000 0x123fff00fc000000

def z1009 : W := mkw 0x12d3b50003a6d800 0x77fbff0003f3fc00

def z1010 : W := mkw 0x32ffdeffdb488000 0x7afffffffc000000

def z1011 : W := mkw 0x20084affd8000000 0x0a00fffffc000000

def z1012 : W := mkw 0x13ffbd4c4bfedc8c 0x117cff0c01fc1c0c

def z1013 : W := mkw 0x1ee6e5b293ce8932 0x8044e733018c0033

def z1014 : W := mkw 0x2affdeffd810008a 0xfafffffffc00000f

def z1015 : W := mkw 0x0119184c4830548c 0x0038000c0070000c

def z1016 : W := mkw 0x04c280a03701a360 0x228300c0fe03e1c0

def z1017 : W := mkw 0x2213deb7d8000000 0x0203ff33fc000000

def z1018 : W := mkw 0x04c2e0b0b783a370 0x6e83e0c0fe03e3c0

def z1019 : W := mkw 0x22eec6fb90000000 0x7affe7fffc000000

def z1020 : W := mkw 0x1019394c4beed800 0x7fbb18ccfffffc00

def z1021 : W := mkw 0x0000210024872a40 0x7fc7ffc0ff8fffc0

def z1022 : W := mkw 0x2ae6c6b393480122 0xeec7e7f3ff8c03f3

def z1023 : W := mkw 0x01191a4d6c3176cc 0x7fbf1fcffe73ffcc

def z1024 : W := mkw 0x1000210027effa40 0x0500000003ffffc0

def z1025 : W := mkw 0x22eeceffd8000000 0x78fce7fffc000000

def z1026 : W := mkw 0x0402e010b483a250 0x2283e0c0fe03e1c0

def z1027 : W := mkw 0x840021002787ab71 0x84000000038fe3f3

def z1028 : W := mkw 0x22ffdeffd8000000 0x0a47fffffc000000

def z1029 : W := mkw 0x22dbdeffd8000000 0x6ac3fffffc000000

def z1030 : W := mkw 0x00c2cab5d3000120 0xffc7ffffff8c03ff

def z1031 : W := mkw 0x2affdeffdb5801aa 0x7efffffffff003f0

def z1032 : W := mkw 0x10e4210003eed800 0x77fcff0003fffc00

def z1033 : W := mkw 0x2213de15d8000000 0x5247ff00fc000000

def z1034 : W := mkw 0x811973598cb678d9 0xa0ffe7f31ffce1f3

def z1035 : W := mkw 0x04c2e0b09782a170 0x6ac3e0f0ff80e1f0

def z1036 : W := mkw 0x08fd5affcb5801aa 0xfffffffffffc03ff

def z1037 : W := mkw 0x22ffdeffd8100088 0x7bfffffffc70000c

def z1038 : W := mkw 0x840021002787af75 0x040000000383fff0

def z1039 : W := mkw 0x04c2e0b0b783a370 0x7fc3f8f0ff83fff0

def z1040 : W := mkw 0x0119184c4830548c 0xdd7c183f01fc1e3f

def z1041 : W := mkw 0xa2ffdeffd8000011 0xfafffffffc000033

def z1042 : W := mkw 0x32ffdeffdb68d000 0x7ffffffffffce000

def z1043 : W := mkw 0x04c2e0b0b783a370 0x22c3e0f0ff83e1f0

def z1044 : W := mkw 0x040040b0b4012370 0x0a0300f0fc03e3f0

def z1045 : W := mkw 0x040000002701a360 0x6e8300c0fe03e3c0

def z1046 : W := mkw 0x2affdeffdb480122 0x7afffffffc000000

def z1047 : W := mkw 0x04c2e0b0b783a774 0x6fc3e0f0ff83fffc

def z1048 : W := mkw 0x12f7b50003eed800 0x7fffff3003fffe30

def z1049 : W := mkw 0x8400210024872f75 0x85000000018f1fff

def z1050 : W := mkw 0x040021002787ab70 0x05000000038ffff0

def z1051 : W := mkw 0x22f7deb7d8000000 0x5a47ff3ffc000000

def z1052 : W := mkw 0x893d1b4f487c5c8f 0x913c1f0f007c1c0f

def z1053 : W := mkw 0x220aceffd8000000 0x0800e7fffc000000

def z1054 : W := mkw 0x221bde5dd8100088 0x7fbbffccfe7003cc

def z1055 : W := mkw 0x0ce6e0b2b7cba372 0x6ec3e0f0ff83e3f0

def z1056 : W := mkw 0x12f7b50003eed800 0x137fff0001fffc00

def z1057 : W := mkw 0x0119184c6c3176cc 0x2dbb00ccfe73ffcc

def z1058 : W := mkw 0x11ec214827fffecc 0x7dfc00cc03ffffcc

def z1059 : W := mkw 0x133d1c4c4878548c 0x1138180c00701c0c

def z1060 : W := mkw 0x221bde5dd8000000 0x22bbffc0fc000000

def z1061 : W := mkw 0x00191048243172c8 0x7fbb18ccfe73ffcc

def z1062 : W := mkw 0x0000200024832240 0x6ec3e0c0ff83e3c0

def z1063 : W := mkw 0x00c280a034012240 0x6e8300c0fe03e3c0

def z1064 : W := mkw 0x22ffdeffd8305088 0x7ffffffffe73ffcc

def z1065 : W := mkw 0x0119184c4830548c 0x5d38180c00701e0c

def z1066 : W := mkw 0x0119194c48345c8c 0x113c1f0c007c1c0c

def z1067 : W := mkw 0x80004b15c0040c05 0xdf44ff3fe18c1e3f

def z1068 : W := mkw 0x233d1e4f48305088 0x103c1f0f00700000

def z1069 : W := mkw 0x00c2c0b094002040 0x6ac3e0f0fe00e1c0

def z1070 : W := mkw 0x80006b15e0870e15 0xffc7ff3fe38ffe3f

def z1071 : W := mkw 0x082c004a0058008a 0xfdfc00ff03fc03ff

def z1072 : W := mkw 0x22ffdeffd8000000 0xfbfffffffc0c000f

def z1073 : W := mkw 0x02d3d4b090000000 0x6ac3fff0fc000000

def z1074 : W := mkw 0x09fd18ee4b7855ae 0x917c183f01fc1c3f

def z1075 : W := mkw 0x22e6ceb7d8000000 0x0044e733fc000000

def z1076 : W := mkw 0x221bde5dd8000000 0x7afffffffc000000

def z1077 : W := mkw 0x22ffdeffd8000000 0x6afbfff0fc000000

def z1078 : W := mkw 0x12f7b50003eed800 0x7fffff0c03fffe0c

def z1079 : W := mkw 0x0019184c48000000 0x7affffccfc000000

def z1080 : W := mkw 0x22e6c6b3b4012240 0x6ec7e7f3fe03e3c0

def z1081 : W := mkw 0x89ec21ea27ff7fff 0xfdfc00ff03ffffff

def z1082 : W := mkw 0x12f7b5a003eed920 0xffffffff03ffffff

def z1083 : W := mkw 0x0119184c6c3176cc 0xffbb18fffe73ffff

def z1084 : W := mkw 0x00006010a4832250 0x6e83e0c0fe03e3c0

def z1085 : W := mkw 0x22ffdeffdb480120 0x7ffffffffffc03f0

def z1086 : W := mkw 0x04c2e0b0b783a370 0x2c8300f0ff83e3f0

def z1087 : W := mkw 0x2213de15d8000000 0x72bbff00fc000000

def z1088 : W := mkw 0x00006b15c0860800 0xdf44ff3fe18f1e3f

def z1089 : W := mkw 0x04c2e1b0b787ab70 0x6fc3e0f0ff8ffff0

def z1090 : W := mkw 0x04c2e0b0b783a370 0x7ec7e0ffff83e3f0

def z1091 : W := mkw 0x040000a034012360 0x6e8300c0fe03e3c0

def z1092 : W := mkw 0x08ec00ea035801aa 0xa8fc00ff03fc03ff

def z1093 : W := mkw 0x81084a5dec1126dd 0x080000ccfc0003cc

def z1094 : W := mkw 0x2affdeffdb5801aa 0xfbfffffffdfc003f

def z1095 : W := mkw 0x8000210024872e55 0xef8300c0ff8fffff

def z1096 : W := mkw 0x01fd184c4b78548c 0x75fc180c03fc1c0c

def z1097 : W := mkw 0x22ffde5dd8000000 0x7affffccfc000000

def z1098 : W := mkw 0x1400210027effa50 0x0500000003fffc00

def z1099 : W := mkw 0x04c2e0b0b783a370 0x28c3e0f0ff80e3f0

def z1100 : W := mkw 0x00ec00ea00100088 0xfdfc00ff03fc03ff

def z1101 : W := mkw 0x0000000004002040 0x6a8300c0fe00e1c0

def z1102 : W := mkw 0x23ffdeffd830548c 0x7ffffffffe701fcc

def z1103 : W := mkw 0x8000210024872e55 0x85000000038fffff

def z1104 : W := mkw 0x00c2800024012240 0x6ec3e0c0fe03e3c0

def z1105 : W := mkw 0x04c2e0b0b483a370 0x6ac3e0f0fc03e3f0

def z1106 : W := mkw 0x25084afffc1127fc 0x080000fffc0003fc

def z1107 : W := mkw 0x2a3fde5fd858008a 0x933fff0ffc7c000f

def z1108 : W := mkw 0x22d3deb5d8000000 0x2283ffc0fc000000

def z1109 : W := mkw 0x08ec00ea035801aa 0x997c00ff01fc03ff

def z1110 : W := mkw 0x04c2a0a03783a370 0x6e8300c0ff83e3f0

def z1111 : W := mkw 0x04e6e1b0b7cfab70 0x7ffffff0fffffff0

def z1112 : W := mkw 0x00fd5affc8000000 0x7afffffffc000000

def z1113 : W := mkw 0x0cc2e0b0b7cba372 0xeec3e0f0ff8fe3f3

def z1114 : W := mkw 0x0402e0b0b483a370 0x0203e0c0fc03e1c0

def z1115 : W := mkw 0x12f7b5a003eed920 0x77ffff3003fffc30

def z1116 : W := mkw 0x1ee6e5b2b7cfab72 0xeec7e7f3ff8fe3f3

def z1117 : W := mkw 0x22d3deb5d8000000 0x7ac7fffffc000000

def z1118 : W := mkw 0x0119184c48305088 0x1038180c00700000

def z1119 : W := mkw 0x8cec21ea27dfafff 0xfdfc00ff03ffffff

def z1120 : W := mkw 0x22ffdeffdb000120 0x7afffffffd800030

def z1121 : W := mkw 0x2affdeffdb480122 0xfffffffffd8c023f

def z1122 : W := mkw 0x16e6e5b0b7cfab70 0x7fffe7f0ffffe3f0

def z1123 : W := mkw 0x1aee84ea035881aa 0xfdfc00ff03fc03ff

def z1124 : W := mkw 0x2213de15d8000000 0x0247ff33fc000000

def z1125 : W := mkw 0x2bff94ea1f7871ea 0x20bb00c01e70e1c0

def z1126 : W := mkw 0x2213de15d8000000 0x6a83ffc0fc000000

def z1127 : W := mkw 0x3aff94ea1b78d1aa 0x20bb00c01e70e1c0

def z1128 : W := mkw 0x22f7de15d8000000 0x22bbff00fc000000

def z1129 : W := mkw 0x02ffdcfcd8000000 0x7afffffcfc000000

def z1130 : W := mkw 0x1500210027fffffc 0x0500000003fffffc

def z1131 : W := mkw 0x0000290460870e04 0xdf44ff3fe18f1e3f

def z1132 : W := mkw 0x221bde5dd8000000 0x0a03ffccfc000000

def z1133 : W := mkw 0x0011180464217644 0x7fbb18ccfe73ffcc

def z1134 : W := mkw 0x02f7940003685000 0x77ffff0003fffc00

def z1135 : W := mkw 0x8100210024a77e55 0x85000000018ffe3f

def z1136 : W := mkw 0x80006b15e0870e15 0x8a44ff3fe18f1e3f

def z1137 : W := mkw 0x12f7b50000eed800 0x73ffff00007ffc00

def z1138 : W := mkw 0x04c2e1b0b787ab70 0xffc7ffffff8fffff

def z1139 : W := mkw 0x00e6a10003ce8800 0x77ffff0003fffc00

def z1140 : W := mkw 0x80006b15e0870e15 0xffc7fffffd8f1e3f

def z1141 : W := mkw 0x0002a0002483a240 0x6e83e0c0fe03e3c0

def z1142 : W := mkw 0x3a3d1f4f487c588a 0x913c1f0f007c1c0f

def z1143 : W := mkw 0x00004010a4012240 0x6ec3e0f0fe03e3c0

def z1144 : W := mkw 0x22f7de15d8000000 0x0247ff00fc000000

def z1145 : W := mkw 0x22d3de15d8000000 0x62c3ff00fc000000

def z1146 : W := mkw 0x22ffdeffdb480000 0x7afffffffe700000

def z1147 : W := mkw 0x0011310000a65800 0x77bbff000273fc00

def z1148 : W := mkw 0x0cee80ea135881aa 0xfdfc00ff03fc03ff

def z1149 : W := mkw 0x2213de15d8000000 0x5a03ff0cfc000000

def z1150 : W := mkw 0x00c2cab5d0000000 0x6ac3fff0fc000000

def z1151 : W := mkw 0x19ec21ea27ffffee 0xfdfc00ff03ffffff

def z1152 : W := mkw 0x04006010a783a370 0x6ec3e0f0ff83e3f0

def z1153 : W := mkw 0x22ffdeffdb008000 0x7afffffffe00e000

def z1154 : W := mkw 0x02ffde5dc8000000 0x7afffffffc000000

def z1155 : W := mkw 0x23ffdeffd830548c 0x117cff3f00701c0c

def z1156 : W := mkw 0x9400210027efff75 0x8500000003ffffff

def z1157 : W := mkw 0x0119184c4830548c 0x75b8180c02701c0c

def z1158 : W := mkw 0x24c2e2b3b783a370 0x6ec3e0f3ff83e3f0

def z1159 : W := mkw 0x32ffdeffd8685000 0x7afffffffc700000

def z1160 : W := mkw 0x08eecaffd35801aa 0xfffffffffffc03ff

def z1161 : W := mkw 0x22ff9cee58000000 0x7affffccfc000000

def z1162 : W := mkw 0x22f7deb5d8000000 0x7afffff0fc000000

def z1163 : W := mkw 0x80006b15c0860c15 0xdb44ff3fe18c1c3f

def z1164 : W := mkw 0x00004010a4012250 0x6e8300f0fe03e3f0

def z1165 : W := mkw 0x22dbdefdd8000000 0x7afbfffcfc000000

def z1166 : W := mkw 0x00ec004803580088 0xfdfc00ff03fc03ff

def z1167 : W := mkw 0x32ffdeffd820d000 0x7afffffffc00e000

def z1168 : W := mkw 0x0119184c4830548c 0x0038180000701c00

def z1169 : W := mkw 0x96e6e7b1b7cfab71 0xeec7e7f3ff8fe3f3

def z1170 : W := mkw 0x840021002487ae55 0x85000000018ffe3f

def z1171 : W := mkw 0xa0006b15f8870e15 0xdf44ff3ffd8f1e3f

def z1172 : W := mkw 0x84c2e0b0b783a775 0xeec3e0f0ff83e3ff

def z1173 : W := mkw 0x0000000024012240 0x7fbb00c0fe73e3c0

def z1174 : W := mkw 0x2202ce15d8000000 0x0000e700fc000000

def z1175 : W := mkw 0x02f79c0448000000 0x72ffff00fc000000

def z1176 : W := mkw 0x12f7b50003eed800 0xf7ffff3303fffc33

def z1177 : W := mkw 0x84c2e2b1b783a371 0xeec3e0f3ff83e3f3

def z1178 : W := mkw 0x04c2e010b783a250 0x6ec3e0c0ff83e3c0

def z1179 : W := mkw 0x2affdeffd85801aa 0xfbfffffffc7c03ff

def z1180 : W := mkw 0x000040b0b4012240 0x6e8300f0fe03e3c0

def z1181 : W := mkw 0x16e6e4b0b7cba370 0x6ec3e0f0ff83e3f0

def z1182 : W := mkw 0x02e6c4b090000000 0x6ac7e7f0fc000000

def z1183 : W := mkw 0x082c00ea035801aa 0x9d3c00ff03fc03ff

def z1184 : W := mkw 0x08ec00ea035801aa 0xadb800ff03fc03ff

def z1185 : W := mkw 0x22ffdeffdb685000 0x7ffffffffffffc00

def z1186 : W := mkw 0x000000a024012360 0x6e8300f0fe03e3f0

def z1187 : W := mkw 0x2af7deb7db480122 0x8247ff33fd8c0033

def z1188 : W := mkw 0xa2ffdeffd8000405 0xfafffffffc00000f

def z1189 : W := mkw 0x28ec4affdb5801aa 0xfffcfffffffc03ff

def z1190 : W := mkw 0x2affdeffd81001aa 0xfffffffffe7003ff

def z1191 : W := mkw 0x02f7d41090000000 0x72ffff00fc000000

def z1192 : W := mkw 0x21191a4f4830548c 0x1138180f00701c0c

def z1193 : W := mkw 0x040060b0b4832370 0x6ec3e0f0ff83e3f0

def z1194 : W := mkw 0x8000631180860811 0xdf44ff3f018f1e3f

def z1195 : W := mkw 0x00006110a0870a10 0xdf44ff3fe18f1e3f

def z1196 : W := mkw 0x12f7b50003eed800 0xf7ffff0f03fffc0f

def z1197 : W := mkw 0x96e6e7b193ce8931 0x8044e733018c0033

def z1198 : W := mkw 0x8100210024b77edd 0x050000000273ffcc

def z1199 : W := mkw 0x20195affd8000000 0x7afffffffc000000

def z1200 : W := mkw 0x1cec21ea27fffbfa 0xfdfc00ff03ffffff

def z1201 : W := mkw 0x22ffdeffd8000120 0x7afffffffc0003f0

def z1202 : W := mkw 0x20004a15d8000000 0x0200ff00fc000000

def z1203 : W := mkw 0x00c800e8031001a8 0xfdfc00ff03fc03ff

def z1204 : W := mkw 0x01111000243176cc 0x7fbb18c0fe73ffcc

def z1205 : W := mkw 0x2affdeffdb5801aa 0xfbfffffffe7c01cf

def z1206 : W := mkw 0x12f7b50003eed800 0x72ffff000273fc00

def z1207 : W := mkw 0x12f7b50000a6d800 0x77ffff000273fc00

def z1208 : W := mkw 0x22d3deb5d8000000 0x0243ff30fc000000

def z1209 : W := mkw 0x22f7de15d8000000 0x7affff3ffc000000

def z1210 : W := mkw 0x22ffdeffd8000000 0x7ffffffffd8c0000

def z1211 : W := mkw 0x080800ea001001aa 0xfdfc00ff03fc03ff

def z1212 : W := mkw 0x02f7deb5d0000000 0x7afffffffc000000

def z1213 : W := mkw 0x80006311a4872a51 0xeec7e7f3ff8fe3f3

def z1214 : W := mkw 0x1af7b5a203eed922 0x77ffff0003fffc00

def z1215 : W := mkw 0x22ffdeffdb480000 0xfffffffffffc023f

def z1216 : W := mkw 0x1400210024a7fa50 0x000000000003fc00

def z1217 : W := mkw 0x04c2c0b0b4012370 0x6ec3e0f0fe03e3f0

def z1218 : W := mkw 0x22d3deb5db000120 0x6ec3fff0ff8003f0

def z1219 : W := mkw 0x04c2e0b0b783a370 0x2a83e0f0fe03e3f0

def z1220 : W := mkw 0xa1084afffc1126dd 0x880000fffc0003ff

def z1221 : W := mkw 0x0119184c6c3176cc 0x33bb18ccfe73fdcc

def z1222 : W := mkw 0x2affdeffd8480002 0xfafffffffc0c0003

def z1223 : W := mkw 0x20cacaffd8000000 0x7ac7fffffc000000

def z1224 : W := mkw 0x8108214824b77edd 0xfdfc00ff03ffffff

def z1225 : W := mkw 0x04e6e0b0b7cba370 0xffffe0ffffffe3ff

def z1226 : W := mkw 0x12f7b50003eed800 0x22ffff0003fffc00

def z1227 : W := mkw 0x223d5e5fc8000000 0x7afffffffc000000

def z1228 : W := mkw 0x2affdeffdb5801aa 0xfafffffffd8c03ff

def z1229 : W := mkw 0x2aeeceffdb5801aa 0xfdfce7fffffc03ff

def z1230 : W := mkw 0x22ffdeffdb000120 0x7afffffffe0001c0

def z1231 : W := mkw 0x8513fb15fca7fe55 0x0203ff00fc03fc00

def z1232 : W := mkw 0x08ec00ea035801aa 0xfffc18ff03ff1fff

def z1233 : W := mkw 0x0119184c6c3176cc 0x27bb18c0fe73ffcc

def z1234 : W := mkw 0x8c084afff41127ff 0x880000fffc0003ff

def z1235 : W := mkw 0x04c2e0b0b783a370 0x6ac3e0f0fe03e1c0

def z1236 : W := mkw 0x2213de15d8000000 0x0a03ff3ffc000000

def z1237 : W := mkw 0x21191a4f6c3176cc 0x7fbb18cffe73ffcc

def z1238 : W := mkw 0x00c000a024012240 0x6ec300f0fe03e3c0

def z1239 : W := mkw 0x12f7b50003eed800 0x33bfff00027ffc00

def z1240 : W := mkw 0x84c2e3b1b787af75 0xefc7e7f3ff8fffff

def z1241 : W := mkw 0x2affdeffdb1001aa 0xfeffffffff8003ff

def z1242 : W := mkw 0x04c2e0b0b783a370 0x7ec7fff0ff83e3f0

def z1243 : W := mkw 0x04c2e0b0b783a370 0x7ffbe0f0fff3e3f0

def z1244 : W := mkw 0x22ffdeffdb580088 0x7ffffffffffc03cc

def z1245 : W := mkw 0x00e400a003480120 0xfdfc00ff03fc03ff

def z1246 : W := mkw 0x0002ca15d0000000 0x5a47ff3ffc000000

def z1247 : W := mkw 0x04e6e0b0b7cba370 0x6efbe0f0fff3e3f0

def z1248 : W := mkw 0x26ffdeffdb008120 0x7afffffffc000000

def z1249 : W := mkw 0x22ffdeffd8000000 0x7ffffffffc00020c

def z1250 : W := mkw 0x0100210024b77ecc 0x0500000003ffffcc

def z1251 : W := mkw 0x22e6c6b390000000 0x0247e733fc000000

def z1252 : W := mkw 0x0119184c4830548c 0x913c180f007c1c0f

def z1253 : W := mkw 0x02f7b40003a2d000 0x77ffff0003f3fc00

def z1254 : W := mkw 0x0919184e6c3176ce 0xffbb18cffe73ffcf

def z1255 : W := mkw 0x1213b50000a6d800 0x77ffff0003fffc00

def z1256 : W := mkw 0x03f79400243176cc 0x77ffff000273ffcc

def z1257 : W := mkw 0x033d1c4c4830548c 0x113c1f0c00701c0c

def z1258 : W := mkw 0x013d184e4830548c 0x113c180f00701c0c

def z1259 : W := mkw 0x0011100000205000 0x77ffff000273fc00

def z1260 : W := mkw 0x26ffdeffd8000130 0x7afffffffc000030

def z1261 : W := mkw 0x1eff94ea1778f1ea 0x20bb00c01e70e1c0

def z1262 : W := mkw 0x2213deb5d8000000 0x0a03fff0fc000000

def z1263 : W := mkw 0x040040b0b4012370 0x288300f0fe00e3f0

def z1264 : W := mkw 0x81191b4d48345c8d 0x11381f0c00701c0c

def z1265 : W := mkw 0x8119184c6c3176dd 0xffbb18ccfe73ffff

def z1266 : W := mkw 0x04c2e2b1b783a370 0x6ec7e7f3ff83e3f0

def z1267 : W := mkw 0x1213b50000a6d800 0x22bbff000273fc00

def z1268 : W := mkw 0x80002b0540860c05 0xdf44ff3f018f1e3f

def z1269 : W := mkw 0x8119194c48345c8d 0x9138180c007c1c0f

def z1270 : W := mkw 0x0000000024012240 0xffc700ffff8fe3ff

def z1271 : W := mkw 0x22f7de15db480000 0x77ffff00fffc0000

def z1272 : W := mkw 0x89084affec1127ff 0x880000fffc0003ff

def z1273 : W := mkw 0x0402e0b0b483a370 0x6e83e0f0fe03e3f0

def z1274 : W := mkw 0x22ffdeffd8000000 0x28ffe7fffc000000

def z1275 : W := mkw 0x14c2e1b0b7cfab70 0x6ec3e0f0ff8fe3f0

def z1276 : W := mkw 0x20084affd8000000 0x0844e7fffc000000

def z1277 : W := mkw 0xa33d1f4f48345c8d 0x913c1f0f007c1c0f

def z1278 : W := mkw 0x08ee80ea035801aa 0xffffe0ff03fc03ff

def z1279 : W := mkw 0x8900210027ff7fff 0x8500000003ffffff

def z1280 : W := mkw 0x12f7b5a013eed800 0x77ffffc01ffffc00

def z1281 : W := mkw 0x0119184c4830548c 0x0000180c00001c0c

def z1282 : W := mkw 0x2213de15d8205000 0x77bbff00fe73fc00

def z1283 : W := mkw 0x22ffdeffd8000000 0xfafffffffd8c0033

def z1284 : W := mkw 0x04c2e1b0b787ab70 0x6ec7e7f0ff8fe3f0

def z1285 : W := mkw 0x32ffdeffdb68d000 0x7ffffffffe73fc00

def z1286 : W := mkw 0x3affdeffdb78d1aa 0xfffffffffffce3ff

def z1287 : W := mkw 0x0119184c4c3070c8 0x7fbb18ccfe73fdc0

def z1288 : W := mkw 0x0000000024012240 0x7f8300ccfe03e3cc

def z1289 : W := mkw 0x1900210027ffffee 0x8500000003ffffff

def z1290 : W := mkw 0x22ffdeffd8205000 0x7afffffffe70e000

def z1291 : W := mkw 0x22ffdeffdb000120 0xffffffffff8c03ff

def z1292 : W := mkw 0x0919184e4830548e 0x9138180f00701c0f

def z1293 : W := mkw 0x0000000024012240 0x0a0300c0fc03e3c0

def z1294 : W := mkw 0x80006b15e0870e15 0xfffcff3fe3ff1e3f

def z1295 : W := mkw 0x2213de15d8000000 0x4a43ff30fc000000

def z1296 : W := mkw 0x13191d4c48345c8c 0x11381f0c00701c0c

def z1297 : W := mkw 0x22ffdeffd8205000 0x7afffffffc03fc00

def z1298 : W := mkw 0x12f7b5a003eed920 0x77ffffc003fffdc0

def z1299 : W := mkw 0x0008084c641126cc 0x7fbb18ccfe73ffcc

def z1300 : W := mkw 0x0ce6e0b2b7cba372 0xffc7e0ffff8fe3ff

def z1301 : W := mkw 0x082c00ea005801aa 0xdd7c00ff01fc03ff

def z1302 : W := mkw 0x8ce6e3b3b7cfab73 0xeec7e7f3ff8fe3f3

def z1303 : W := mkw 0x3213de15d820d000 0x0203ff00fc00e000

def z1304 : W := mkw 0x1213b50003eed800 0x77bbff0003fffc00

def z1305 : W := mkw 0x22e6c6b390000000 0x0844e7f3fc000000

def z1306 : W := mkw 0x021b9c4c48000000 0x7abbffccfc000000

def z1307 : W := mkw 0x2affdeffdb480122 0xfffffffffffc0033

def z1308 : W := mkw 0x2bffdeffd878548e 0xfbfffffffc7c1c0f

def z1309 : W := mkw 0x12f7b50003eed800 0x66fbff0003f3fc00

def z1310 : W := mkw 0x0119184c6c3176cc 0x2abb18ccfe73ffcc

def z1311 : W := mkw 0x1237b50000eed800 0x577fff0001fffc00

def z1312 : W := mkw 0x81197b5dc8b65c9d 0x917cff3f01fc1c3f

def z1313 : W := mkw 0x0cc2e0b2b783a372 0xeec3e0f3ff83e3f3

def z1314 : W := mkw 0x8c00210027dfafff 0x8500000003ffffff

def z1315 : W := mkw 0x040280003401a240 0x6e8300c0fe03e3c0

def z1316 : W := mkw 0x22ffdeffd8000000 0xfafffffffc00023f

def z1317 : W := mkw 0x04c2e1b0b787ab70 0x6ec3fff0ff83fff0

def z1318 : W := mkw 0x223d5effd8000000 0x5a7cfffffc000000

def z1319 : W := mkw 0x0119184c6c3176cc 0x77bb18c0fe73fdc0

def z1320 : W := mkw 0x12f7b50003eed800 0xf7ffff0003fffe3f

def z1321 : W := mkw 0x12f7b50003eed800 0x77bbff000273fc00

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkA : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z1,z2,z3,z4,z5,z6]),(0,[z1,z7,z8,z3,z4,z5,z6]),(0,[z9,z1,z8,z3,z4,z5,z6]),(1,[z1,z3,z10,z4,z5,z6]),(0,[z11,z1,z3,z4,z12,z5,z6]),(0,[z1,z8,z3,z13,z14,z5,z6]),(0,[z1,z8,z15,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z6,z16])],[(0,[z17,z0,z1,z3,z4,z5,z6]),(0,[z18,z19,z1,z3,z4,z5,z6]),(0,[z19,z1,z3,z4,z5,z6,z20]),(0,[z21,z1,z8,z3,z4,z22,z6])],[(0,[z23,z19,z1,z3,z4,z5,z6]),(0,[z24,z19,z1,z3,z4,z5,z6]),(0,[z1,z3,z25,z26,z4,z5,z6])],[(0,[z0,z27,z1,z3,z4,z5,z6]),(0,[z19,z1,z3,z4,z5,z6,z28]),(0,[z1,z29,z8,z3,z5,z30,z6]),(0,[z1,z8,z3,z4,z5,z6,z31])],[(0,[z19,z1,z3,z4,z5,z32,z6]),(0,[z27,z8,z3,z4,z5,z6,z33]),(0,[z34,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z35,z6])],[(1,[z1,z8,z3,z4,z5,z36]),(0,[z0,z37,z8,z3,z4,z5,z6]),(0,[z38,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z39,z5,z6]),(0,[z1,z8,z40,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z6,z41]),(0,[z1,z8,z3,z13,z4,z5,z6])],[(0,[z0,z19,z8,z3,z4,z5,z6]),(0,[z42,z19,z1,z3,z4,z5,z6]),(0,[z43,z1,z8,z3,z4,z5,z6])],[(0,[z0,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z44,z5,z6]),(0,[z1,z8,z3,z4,z5,z45,z6]),(0,[z46,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z47,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z48,z6]),(0,[z1,z8,z3,z4,z5,z6,z49]),(0,[z1,z50,z8,z3,z4,z5,z6])]],
   [[(0,[z51,z1,z8,z3,z4,z5,z6]),(0,[z52,z1,z8,z3,z4,z5,z6]),(1,[z1,z8,z3,z4,z53,z6]),(0,[z1,z8,z54,z3,z4,z5,z6])],[(0,[z19,z1,z8,z3,z4,z55,z6]),(0,[z18,z1,z8,z56,z4,z5,z6]),(0,[z1,z29,z8,z3,z4,z5,z6])],[(0,[z57,z1,z8,z3,z4,z5,z6]),(0,[z58,z1,z8,z3,z4,z5,z6])],[(0,[z0,z1,z3,z13,z4,z5,z6]),(0,[z19,z1,z3,z4,z5,z59,z6]),(0,[z1,z8,z3,z4,z60,z59,z6]),(0,[z61,z1,z8,z3,z4,z5,z6])],[(0,[z19,z1,z3,z4,z5,z62,z6]),(0,[z1,z8,z3,z4,z5,z6,z63])],[(0,[z0,z1,z56,z3,z4,z5,z6]),(0,[z19,z1,z29,z3,z4,z5,z6]),(0,[z64,z1,z8,z3,z4,z65,z6]),(1,[z27,z8,z3,z4,z5,z33]),(0,[z66,z1,z8,z3,z4,z59,z6]),(0,[z1,z67,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z68,z5,z6]),(1,[z69,z1,z3,z4,z5,z28]),(0,[z1,z8,z3,z4,z70,z5,z6]),(0,[z1,z8,z3,z4,z65,z5,z6]),(0,[z71,z1,z8,z3,z4,z5,z6])],[(0,[z1,z8,z3,z4,z5,z72,z6]),(0,[z1,z8,z3,z4,z73,z5,z6]),(0,[z74,z1,z8,z3,z4,z5,z6]),(0,[z1,z75,z76,z3,z4,z5,z6]),(0,[z77,z1,z8,z3,z4,z5,z6])],[(0,[z0,z1,z3,z4,z5,z6,z78]),(0,[z1,z8,z79,z3,z4,z65,z6]),(0,[z19,z1,z3,z4,z80,z5,z6]),(1,[z1,z8,z3,z4,z81,z6]),(0,[z1,z8,z3,z82,z5,z60,z6]),(0,[z83,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z84,z59,z6]),(0,[z1,z8,z3,z4,z85,z5,z6]),(0,[z1,z8,z3,z86,z4,z87,z6])]],
   [[(0,[z1,z8,z3,z4,z5,z6,z88]),(0,[z37,z8,z3,z4,z12,z5,z6]),(0,[z1,z8,z3,z4,z5,z6,z89]),(0,[z90,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z6,z91]),(1,[z1,z8,z3,z4,z87,z6])],[(0,[z1,z92,z3,z4,z93,z5,z6]),(0,[z1,z8,z3,z4,z5,z6,z94]),(0,[z1,z8,z3,z4,z95,z65,z6]),(0,[z1,z8,z3,z96,z4,z5,z6]),(0,[z1,z97,z8,z3,z4,z5,z6])],[(0,[z0,z98,z1,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z99,z6]),(0,[z1,z8,z3,z100,z4,z5,z6]),(0,[z1,z101,z8,z3,z4,z59,z6]),(0,[z1,z8,z3,z4,z5,z59,z6])],[(0,[z102,z1,z8,z4,z5,z32,z6]),(0,[z1,z8,z3,z4,z5,z6,z103]),(0,[z1,z8,z3,z4,z104,z14,z6]),(0,[z1,z101,z8,z3,z96,z4,z6]),(0,[z1,z8,z3,z4,z65,z84,z6]),(0,[z1,z8,z3,z4,z5,z6,z105])],[(1,[z0,z3,z106,z4,z5,z6]),(0,[z0,z1,z8,z3,z4,z5,z107]),(0,[z1,z8,z3,z4,z5,z108,z6]),(0,[z1,z109,z8,z3,z4,z5,z6])],[(1,[z0,z19,z3,z4,z5,z6])],[(0,[z110,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z111,z5,z22])],[(0,[z1,z112,z8,z3,z4,z5,z6]),(0,[z1,z113,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z114,z4,z5,z6]),(0,[z1,z8,z115,z3,z4,z5,z6])]],
   [[(0,[z19,z1,z3,z26,z4,z5,z6]),(0,[z37,z1,z8,z3,z4,z116,z6]),(1,[z1,z8,z3,z86,z5,z117]),(0,[z1,z8,z3,z4,z5,z6,z118])],[(0,[z1,z8,z3,z119,z4,z5,z6]),(1,[z120,z1,z8,z3,z4,z6]),(0,[z1,z8,z3,z4,z111,z59,z6]),(0,[z121,z1,z8,z3,z4,z5,z32]),(0,[z1,z8,z3,z4,z5,z6,z122]),(0,[z1,z8,z3,z4,z5,z6,z123])],[(0,[z19,z1,z3,z4,z111,z5,z6]),(0,[z1,z8,z56,z3,z4,z124,z6]),(0,[z1,z8,z125,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z126,z5,z6]),(0,[z1,z127,z3,z128,z4,z5,z6]),(0,[z1,z8,z3,z128,z4,z65,z6]),(0,[z129,z1,z8,z3,z4,z5,z6]),(0,[z130,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z131,z6])],[(0,[z0,z1,z3,z4,z5,z36,z6]),(0,[z1,z8,z3,z4,z132,z5,z6]),(0,[z1,z8,z3,z4,z5,z133,z6]),(0,[z1,z8,z3,z134,z4,z5,z6]),(0,[z135,z1,z8,z3,z4,z5,z6])],[(0,[z1,z8,z3,z10,z4,z5,z6]),(1,[z136,z8,z3,z4,z5,z6])],[(0,[z0,z37,z1,z3,z4,z5,z6]),(0,[z1,z8,z137,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z6,z138])],[(0,[z1,z8,z3,z4,z5,z6,z139]),(0,[z21,z1,z8,z3,z4,z59,z6])],[(0,[z0,z1,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z6,z33]),(0,[z19,z1,z3,z4,z5,z6,z140]),(1,[z1,z8,z3,z4,z141,z6]),(0,[z142,z1,z8,z3,z4,z59,z6]),(0,[z1,z8,z3,z143,z4,z59,z6]),(0,[z1,z8,z3,z4,z5,z6,z144]),(0,[z1,z8,z3,z145,z4,z5,z6])]],
   [[],[(0,[z64,z8,z3,z4,z5,z60,z6]),(1,[z1,z8,z3,z4,z65,z6]),(0,[z1,z146,z8,z3,z4,z5,z6])],[(0,[z1,z8,z147,z3,z4,z5,z6]),(0,[z1,z29,z101,z8,z3,z4,z6]),(0,[z1,z8,z3,z4,z5,z6,z148]),(0,[z1,z149,z8,z3,z4,z5,z6]),(1,[z1,z150,z3,z4,z5,z6])],[(0,[z151,z0,z1,z3,z4,z5,z6]),(0,[z19,z1,z3,z4,z5,z30,z6]),(0,[z1,z8,z3,z4,z60,z30,z6]),(0,[z27,z1,z8,z3,z4,z5,z6]),(0,[z1,z152,z8,z3,z4,z5,z6]),(0,[z153,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z127,z3,z4,z65,z6]),(0,[z1,z8,z3,z4,z14,z59,z6]),(0,[z1,z8,z3,z154,z4,z5,z6]),(1,[z155,z1,z8,z156,z5,z6])],[(0,[z1,z8,z3,z157,z4,z5,z6]),(1,[z1,z158,z3,z4,z5,z6])],[(0,[z1,z8,z3,z4,z159,z5,z6]),(0,[z69,z1,z160,z3,z4,z5,z6]),(0,[z69,z1,z8,z3,z4,z59,z6])],[(1,[z19,z1,z3,z4,z81,z6]),(0,[z1,z8,z3,z4,z5,z161,z6]),(0,[z1,z162,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z163,z6]),(0,[z1,z8,z164,z3,z4,z65,z6])],[(0,[z165,z19,z1,z3,z4,z5,z6]),(0,[z102,z1,z8,z26,z4,z5,z6]),(0,[z1,z8,z3,z4,z166,z5,z6]),(0,[z1,z8,z3,z4,z5,z167,z6]),(0,[z1,z8,z3,z4,z5,z6,z168])]],
   [[(0,[z1,z8,z3,z4,z80,z93,z6]),(0,[z1,z67,z3,z4,z5,z169,z6])],[(0,[z19,z1,z160,z3,z4,z5,z6]),(0,[z19,z1,z8,z3,z4,z59,z6]),(0,[z18,z1,z8,z4,z5,z32,z6]),(0,[z1,z8,z3,z4,z5,z6,z170]),(0,[z24,z1,z8,z3,z14,z5,z6]),(0,[z1,z8,z3,z4,z5,z171,z6])],[(0,[z19,z1,z3,z4,z5,z172,z6]),(0,[z1,z8,z3,z4,z5,z173,z6]),(0,[z174,z1,z8,z4,z5,z6,z33]),(0,[z1,z8,z3,z4,z175,z5,z6]),(0,[z1,z176,z8,z3,z4,z5,z6])],[(1,[z18,z8,z56,z4,z5,z6]),(0,[z1,z8,z3,z177,z4,z5,z6]),(0,[z1,z8,z178,z3,z4,z59,z6]),(0,[z1,z8,z3,z179,z4,z5,z6]),(0,[z1,z8,z3,z5,z117,z6,z78])],[(0,[z1,z8,z3,z4,z180,z5,z6]),(1,[z1,z8,z3,z4,z173,z6]),(0,[z1,z8,z181,z3,z4,z5,z6]),(0,[z1,z101,z8,z3,z4,z93,z6]),(0,[z1,z182,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z86,z156,z5,z6]),(0,[z183,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z184,z4,z5,z6]),(0,[z121,z1,z8,z3,z185,z5,z6]),(0,[z1,z8,z3,z4,z5,z186,z6]),(0,[z1,z8,z3,z4,z5,z187,z6])],[(0,[z0,z1,z3,z86,z4,z5,z6]),(0,[z98,z42,z1,z8,z3,z5,z6]),(0,[z1,z8,z3,z4,z188,z5,z6]),(0,[z1,z8,z3,z4,z5,z189,z6]),(0,[z1,z8,z3,z4,z156,z59,z6])],[(0,[z19,z1,z3,z4,z156,z5,z6]),(0,[z1,z8,z3,z4,z6,z190,z33]),(0,[z191,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z6,z192])],[(0,[z0,z1,z3,z193,z4,z5,z6]),(0,[z1,z3,z106,z4,z194,z5,z6]),(0,[z195,z8,z3,z4,z93,z5,z6]),(0,[z1,z8,z3,z4,z6,z63,z28]),(0,[z1,z8,z3,z13,z86,z5,z6]),(0,[z196,z1,z8,z3,z4,z80,z6])]],
   [[(0,[z19,z1,z197,z3,z4,z5,z6]),(0,[z37,z1,z8,z3,z106,z5,z6]),(0,[z1,z8,z3,z106,z4,z65,z6]),(0,[z1,z8,z3,z4,z14,z65,z6]),(0,[z1,z8,z3,z198,z4,z5,z6]),(0,[z1,z8,z3,z177,z156,z5,z6]),(0,[z1,z160,z3,z4,z5,z48,z6]),(0,[z1,z8,z3,z86,z4,z5,z117])],[(0,[z0,z1,z3,z177,z4,z5,z6]),(0,[z1,z8,z199,z3,z4,z5,z6]),(0,[z200,z1,z8,z3,z4,z5,z6]),(0,[z1,z101,z8,z3,z4,z172,z6]),(0,[z1,z8,z3,z4,z5,z6,z201])],[(0,[z1,z8,z202,z3,z4,z5,z6]),(1,[z203,z1,z8,z3,z4,z6]),(0,[z1,z8,z3,z4,z59,z169,z6]),(0,[z1,z8,z3,z4,z5,z204,z6]),(0,[z69,z1,z8,z3,z4,z65,z6]),(0,[z205,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z6,z206]),(0,[z207,z1,z8,z3,z4,z59,z6])],[(0,[z208,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z209,z5,z6]),(0,[z1,z8,z210,z3,z4,z5,z6]),(0,[z1,z8,z178,z3,z4,z131,z6])],[(0,[z8,z3,z26,z4,z5,z6,z33]),(1,[z1,z211,z3,z4,z5,z6]),(0,[z1,z8,z212,z3,z4,z5,z6])],[(0,[z1,z8,z3,z213,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z6,z214])],[(0,[z1,z8,z3,z4,z5,z215,z6]),(0,[z19,z1,z8,z3,z4,z65,z6]),(0,[z121,z102,z1,z8,z4,z5,z6]),(0,[z1,z8,z3,z4,z12,z5,z6]),(0,[z1,z8,z3,z4,z5,z216,z6]),(0,[z1,z75,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z217,z5,z6]),(0,[z1,z8,z3,z4,z5,z6,z218])],[(0,[z42,z1,z8,z3,z156,z5,z6]),(0,[z219,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z197,z3,z4,z5,z6]),(0,[z220,z1,z8,z3,z4,z5,z6])]],
   [[(0,[z1,z8,z3,z4,z65,z60,z6]),(0,[z21,z1,z8,z3,z4,z93,z6]),(1,[z1,z8,z3,z221,z5,z6]),(0,[z1,z8,z3,z4,z5,z222,z6]),(0,[z1,z223,z8,z3,z4,z5,z6]),(0,[z1,z8,z178,z3,z4,z65,z6]),(0,[z1,z8,z3,z4,z5,z22,z6])],[(1,[z0,z1,z3,z4,z5,z6]),(0,[z1,z224,z8,z3,z4,z5,z6]),(0,[z121,z225,z8,z3,z4,z5,z6])],[(0,[z1,z8,z226,z3,z4,z5,z6]),(0,[z227,z1,z8,z3,z4,z5,z6]),(1,[z1,z8,z3,z4,z222,z6]),(0,[z1,z8,z3,z4,z156,z65,z6])],[(0,[z1,z8,z3,z228,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z6,z229]),(0,[z230,z1,z8,z3,z4,z59,z6]),(0,[z1,z8,z3,z4,z111,z5,z140])],[(0,[z8,z56,z3,z26,z4,z5,z6]),(0,[z66,z8,z3,z4,z5,z169,z6]),(0,[z1,z231,z8,z3,z4,z5,z6])],[(0,[z0,z1,z3,z4,z93,z5,z6]),(0,[z18,z1,z8,z26,z4,z5,z6]),(0,[z1,z8,z3,z232,z4,z5,z6]),(0,[z233,z1,z8,z3,z4,z5,z6]),(0,[z21,z1,z8,z3,z4,z172,z6]),(0,[z1,z3,z4,z84,z5,z6,z28]),(1,[z1,z8,z3,z4,z111,z22])],[(0,[z19,z1,z3,z4,z5,z60,z6]),(0,[z1,z8,z3,z234,z4,z5,z6]),(0,[z21,z1,z29,z8,z3,z4,z6]),(0,[z1,z235,z8,z3,z4,z65,z6])],[(0,[z0,z195,z1,z3,z4,z5,z6]),(0,[z1,z236,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z6,z237]),(0,[z1,z8,z178,z3,z86,z4,z5])]],
   [[(0,[z238,z1,z8,z3,z4,z5,z6]),(0,[z1,z239,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z240,z5,z6]),(0,[z1,z8,z3,z4,z5,z241,z6]),(0,[z1,z8,z3,z4,z65,z242,z6]),(0,[z1,z8,z158,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z117,z6])],[(0,[z0,z21,z1,z3,z4,z5,z6]),(0,[z37,z1,z8,z3,z4,z59,z6]),(0,[z1,z8,z3,z4,z80,z60,z6]),(1,[z24,z1,z3,z14,z5,z6]),(0,[z1,z8,z3,z4,z5,z243,z6]),(0,[z1,z8,z178,z3,z4,z244,z6])],[(0,[z19,z1,z75,z3,z4,z5,z6]),(1,[z1,z75,z3,z177,z5,z6]),(0,[z1,z8,z3,z4,z5,z6,z245])],[(0,[z1,z8,z56,z3,z4,z65,z6]),(0,[z64,z1,z8,z3,z4,z59,z6]),(0,[z1,z8,z3,z4,z246,z5,z6])],[(0,[z247,z1,z8,z3,z4,z5,z6]),(0,[z1,z3,z4,z248,z12,z5,z6]),(0,[z1,z8,z3,z249,z4,z5,z6]),(0,[z1,z8,z3,z4,z104,z5,z6])],[(0,[z1,z8,z79,z3,z4,z59,z6]),(0,[z250,z19,z1,z3,z4,z5,z6]),(0,[z1,z101,z8,z3,z4,z60,z6]),(1,[z1,z67,z3,z4,z5,z6]),(0,[z155,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z251,z6]),(0,[z1,z8,z3,z4,z5,z252,z6])],[(0,[z0,z1,z3,z4,z253,z5,z6]),(1,[z0,z1,z3,z4,z5,z107]),(0,[z19,z1,z79,z3,z4,z5,z6]),(0,[z254,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z65,z169,z6]),(0,[z21,z1,z101,z3,z4,z5,z6]),(1,[z1,z182,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z255,z6]),(0,[z1,z8,z3,z4,z256,z59,z6])],[(0,[z195,z19,z1,z3,z4,z5,z6]),(0,[z1,z8,z257,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z6,z258]),(0,[z1,z8,z3,z259,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z260,z6]),(1,[z1,z29,z8,z3,z30,z6]),(0,[z1,z8,z3,z4,z261,z5,z6])]],
   [[(0,[z1,z8,z3,z4,z5,z6,z262]),(0,[z230,z1,z8,z3,z4,z65,z6]),(0,[z1,z8,z263,z3,z4,z5,z6])],[(0,[z121,z18,z1,z8,z4,z5,z6]),(0,[z1,z8,z264,z3,z4,z5,z6]),(0,[z265,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z266,z5,z6]),(0,[z1,z8,z3,z4,z5,z6,z267])],[(0,[z268,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z269,z6]),(0,[z165,z1,z8,z3,z4,z141,z6]),(0,[z1,z8,z3,z270,z4,z5,z6]),(0,[z8,z3,z4,z68,z14,z5,z6]),(0,[z271,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z272,z4,z5,z6])],[(0,[z273,z1,z8,z3,z4,z5,z6]),(0,[z42,z1,z8,z3,z13,z5,z6]),(0,[z1,z8,z3,z274,z4,z5,z6]),(0,[z208,z1,z3,z4,z5,z6,z33]),(0,[z1,z8,z3,z3,z4,z65,z6]),(0,[z1,z8,z3,z4,z5,z6,z20]),(1,[z1,z97,z3,z4,z5,z6])],[(0,[z19,z1,z76,z3,z4,z5,z6]),(0,[z275,z1,z8,z3,z4,z5,z6]),(1,[z102,z8,z26,z4,z5,z6]),(0,[z276,z1,z8,z3,z5,z6,z33])],[(0,[z19,z1,z3,z4,z81,z5,z6]),(0,[z1,z8,z3,z4,z5,z6,z28]),(0,[z1,z277,z8,z3,z4,z5,z6])],[(1,[z19,z1,z3,z4,z55,z6]),(0,[z1,z8,z56,z3,z4,z173,z6]),(0,[z37,z1,z8,z3,z4,z65,z6]),(0,[z1,z8,z3,z4,z5,z278,z6]),(0,[z1,z8,z3,z4,z5,z32,z6]),(0,[z1,z8,z3,z4,z5,z279,z6])],[(0,[z1,z280,z8,z3,z4,z5,z6]),(0,[z37,z42,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z6,z6]),(0,[z1,z8,z3,z4,z5,z6,z281])]],
   [[(0,[z0,z1,z3,z4,z5,z48,z6]),(0,[z282,z1,z8,z3,z4,z5,z6]),(0,[z1,z3,z128,z4,z14,z5,z6]),(0,[z1,z8,z3,z128,z4,z59,z6])],[(0,[z19,z1,z3,z128,z4,z5,z6]),(0,[z19,z1,z101,z3,z4,z5,z6]),(0,[z283,z1,z8,z3,z4,z5,z6]),(0,[z21,z1,z8,z3,z4,z60,z6]),(0,[z1,z8,z284,z3,z4,z5,z6]),(0,[z285,z1,z8,z3,z4,z5,z6]),(1,[z1,z8,z3,z4,z6,z63])],[(0,[z286,z1,z8,z3,z4,z5,z6]),(0,[z287,z1,z8,z3,z4,z5,z6])],[(0,[z19,z1,z3,z4,z84,z5,z6]),(0,[z102,z1,z8,z3,z4,z65,z6]),(0,[z1,z288,z56,z3,z4,z5,z6]),(0,[z1,z8,z3,z5,z6,z170,z33]),(0,[z1,z8,z3,z4,z5,z48,z169]),(0,[z289,z1,z8,z3,z4,z65,z6]),(0,[z1,z8,z4,z5,z32,z6,z20]),(0,[z290,z1,z8,z3,z4,z5,z6])],[(0,[z0,z1,z3,z4,z5,z32,z6]),(0,[z1,z8,z3,z4,z5,z6,z291]),(0,[z1,z8,z3,z4,z5,z292,z6]),(1,[z1,z293,z8,z3,z4,z6]),(0,[z1,z8,z3,z4,z5,z6,z294]),(0,[z295,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z197,z3,z4,z296,z6]),(0,[z1,z8,z3,z4,z5,z297,z6])],[(0,[z1,z8,z3,z298,z4,z5,z6])],[(0,[z0,z1,z3,z4,z65,z5,z6]),(0,[z1,z8,z3,z4,z5,z62,z6]),(1,[z1,z8,z3,z299,z5,z6]),(0,[z1,z8,z3,z300,z4,z5,z6]),(0,[z1,z8,z3,z4,z301,z5,z6]),(0,[z98,z1,z8,z3,z4,z5,z6])],[(0,[z1,z8,z3,z302,z4,z5,z6]),(1,[z1,z8,z3,z4,z59,z6]),(0,[z1,z8,z3,z4,z5,z303,z6])]],
   [[(0,[z304,z1,z8,z3,z4,z5,z6]),(0,[z66,z1,z8,z3,z4,z5,z6]),(0,[z305,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z13,z5,z6,z78]),(0,[z306,z1,z8,z3,z4,z65,z6]),(0,[z1,z8,z3,z4,z5,z6,z307])],[(0,[z0,z155,z1,z3,z4,z5,z6]),(0,[z1,z8,z127,z3,z4,z59,z6]),(1,[z1,z8,z164,z4,z65,z6]),(0,[z196,z1,z8,z3,z4,z65,z6]),(0,[z1,z8,z3,z4,z80,z5,z6])],[(0,[z0,z1,z3,z96,z4,z5,z6]),(0,[z19,z1,z127,z3,z4,z5,z6]),(0,[z1,z8,z308,z3,z4,z5,z6]),(0,[z203,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z309,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z84,z5,z6]),(0,[z1,z8,z3,z4,z5,z6,z310])],[(0,[z0,z1,z3,z4,z5,z59,z6]),(0,[z1,z8,z3,z4,z5,z311,z6]),(0,[z1,z8,z3,z4,z312,z5,z6]),(0,[z1,z8,z3,z86,z4,z5,z78])],[(0,[z155,z19,z1,z3,z4,z5,z6]),(0,[z313,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z164,z3,z4,z59,z6])],[(0,[z0,z1,z29,z3,z4,z5,z6]),(0,[z19,z1,z164,z3,z4,z5,z6]),(0,[z1,z8,z3,z314,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z315,z6]),(0,[z64,z1,z8,z3,z4,z93,z6]),(0,[z1,z76,z3,z4,z5,z6,z28]),(0,[z1,z101,z8,z3,z4,z5,z6])],[(0,[z1,z8,z3,z4,z5,z316,z6]),(0,[z155,z1,z8,z3,z4,z317,z6]),(0,[z1,z318,z8,z3,z4,z5,z6]),(0,[z1,z29,z8,z3,z4,z80,z6])],[(0,[z319,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z80,z5,z6]),(1,[z320,z1,z3,z4,z5,z6]),(0,[z165,z1,z8,z3,z321,z5,z6]),(0,[z1,z8,z3,z4,z5,z322,z6]),(0,[z121,z1,z8,z3,z4,z65,z6]),(0,[z121,z1,z8,z4,z5,z6,z20]),(1,[z1,z8,z3,z4,z131,z6])]],
   [[(0,[z230,z0,z1,z3,z4,z5,z6]),(0,[z323,z1,z8,z3,z4,z5,z6]),(0,[z1,z75,z3,z177,z4,z5,z6]),(0,[z1,z324,z8,z3,z4,z5,z6])],[(0,[z0,z19,z1,z3,z4,z5,z6])],[(0,[z1,z8,z3,z26,z4,z5,z6]),(0,[z21,z1,z8,z3,z96,z4,z6]),(0,[z1,z8,z3,z4,z5,z6,z325]),(0,[z1,z8,z3,z4,z59,z6,z78]),(0,[z326,z1,z8,z3,z4,z59,z6]),(0,[z327,z1,z8,z3,z4,z5,z6])],[(0,[z174,z1,z8,z3,z4,z5,z6]),(0,[z165,z1,z8,z3,z221,z5,z6]),(0,[z1,z8,z3,z4,z328,z5,z6]),(0,[z1,z101,z8,z3,z4,z84,z6]),(0,[z1,z8,z3,z4,z5,z329,z6]),(0,[z1,z8,z3,z86,z4,z65,z6])],[(0,[z37,z1,z29,z8,z3,z5,z6]),(0,[z330,z1,z8,z3,z4,z5,z6]),(0,[z1,z3,z4,z84,z5,z172,z6]),(0,[z331,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z111,z5,z6])],[(0,[z19,z1,z3,z332,z4,z5,z6]),(0,[z1,z8,z333,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z6,z334]),(0,[z1,z8,z3,z335,z4,z5,z6])],[(0,[z336,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z337,z3,z4,z5,z6]),(0,[z1,z8,z3,z106,z4,z59,z6]),(0,[z1,z8,z3,z4,z5,z6,z338]),(0,[z1,z160,z8,z3,z4,z65,z6]),(0,[z121,z1,z8,z3,z86,z4,z5]),(0,[z1,z8,z3,z96,z4,z80,z6])],[(0,[z19,z1,z3,z106,z4,z5,z6]),(0,[z19,z1,z3,z4,z14,z5,z6]),(0,[z339,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z340,z6]),(0,[z120,z1,z8,z3,z4,z6,z28]),(0,[z341,z1,z8,z3,z4,z59,z6])]],
   [[(0,[z0,z1,z3,z26,z4,z5,z6]),(0,[z0,z24,z1,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z6,z342]),(0,[z1,z8,z3,z343,z4,z5,z6])],[(0,[z286,z19,z1,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z344,z5,z6]),(0,[z18,z1,z8,z3,z4,z65,z6]),(0,[z64,z1,z8,z3,z4,z22,z6]),(0,[z1,z8,z3,z4,z345,z5,z6]),(0,[z346,z1,z8,z3,z4,z5,z6]),(0,[z21,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z347,z4,z5,z6]),(0,[z348,z1,z8,z3,z4,z65,z6]),(0,[z1,z8,z3,z4,z349,z5,z6]),(0,[z1,z150,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z6,z140])],[(0,[z0,z1,z3,z4,z111,z5,z6]),(0,[z17,z1,z8,z3,z4,z5,z6]),(0,[z0,z1,z8,z3,z4,z5,z36]),(0,[z350,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z351,z4,z5,z6]),(0,[z1,z8,z3,z4,z352,z5,z6]),(0,[z1,z8,z3,z4,z353,z5,z6]),(0,[z24,z1,z8,z3,z4,z65,z6]),(0,[z1,z8,z3,z4,z5,z354,z6]),(0,[z142,z1,z8,z3,z4,z5,z6])],[(0,[z355,z0,z1,z3,z4,z5,z6]),(0,[z1,z211,z3,z106,z4,z5,z6]),(0,[z1,z8,z356,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z357,z6]),(0,[z1,z8,z3,z358,z4,z5,z6]),(0,[z1,z8,z3,z4,z359,z59,z6])],[(0,[z195,z1,z8,z3,z4,z65,z6]),(1,[z1,z8,z3,z4,z167,z6]),(0,[z136,z1,z8,z3,z4,z5,z6])],[(0,[z98,z19,z1,z3,z4,z5,z6]),(0,[z360,z1,z8,z3,z4,z5,z6]),(0,[z1,z361,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z362,z4,z5,z6]),(0,[z225,z1,z8,z3,z4,z5,z6]),(1,[z1,z8,z3,z4,z244,z6]),(0,[z1,z8,z3,z4,z5,z30,z6]),(0,[z363,z1,z8,z3,z4,z5,z6])],[(1,[z19,z1,z3,z4,z59,z6]),(0,[z42,z1,z8,z3,z4,z65,z6]),(0,[z1,z8,z364,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z14,z5,z6]),(0,[z69,z1,z8,z3,z4,z5,z28]),(0,[z1,z8,z365,z3,z4,z5,z6])],[(0,[z19,z1,z178,z3,z4,z5,z6]),(0,[z27,z1,z8,z3,z4,z5,z169]),(0,[z21,z1,z8,z3,z4,z84,z6]),(0,[z1,z8,z3,z4,z5,z6,z366]),(0,[z1,z8,z3,z4,z22,z6,z140]),(1,[z1,z3,z4,z5,z6,z367])]],
   [[(0,[z1,z8,z368,z3,z4,z5,z6]),(0,[z69,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z197,z13,z4,z5,z6]),(0,[z1,z3,z4,z5,z22,z6,z367])],[(0,[z1,z8,z3,z4,z5,z6,z369]),(0,[z1,z370,z8,z3,z4,z5,z6]),(0,[z1,z371,z8,z3,z4,z5,z6])],[(0,[z372,z1,z8,z3,z4,z5,z6]),(0,[z1,z7,z8,z3,z4,z59,z6]),(0,[z320,z1,z3,z4,z5,z60,z6]),(0,[z1,z8,z3,z4,z59,z6,z33]),(0,[z1,z8,z3,z373,z4,z5,z6]),(0,[z1,z8,z178,z3,z4,z5,z20]),(0,[z374,z1,z8,z3,z4,z5,z6])],[(0,[z0,z1,z3,z4,z5,z30,z6]),(0,[z1,z8,z3,z4,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z375,z6]),(0,[z376,z1,z8,z3,z4,z5,z6])],[(0,[z19,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z377,z3,z4,z5,z6]),(0,[z1,z75,z8,z3,z14,z5,z6]),(0,[z1,z8,z3,z4,z5,z172,z6]),(0,[z1,z160,z8,z3,z4,z5,z48])],[(0,[z1,z8,z3,z378,z4,z5,z6]),(0,[z379,z1,z8,z3,z4,z5,z6])],[(0,[z0,z102,z1,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z380,z6]),(0,[z1,z8,z3,z4,z5,z6,z381]),(0,[z1,z8,z3,z4,z65,z6,z78]),(0,[z1,z8,z3,z4,z5,z382,z6]),(0,[z121,z1,z383,z3,z4,z5,z6]),(0,[z1,z8,z178,z3,z4,z5,z6]),(0,[z384,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z6,z385])],[(0,[z121,z0,z1,z3,z4,z5,z6]),(0,[z1,z8,z386,z3,z4,z5,z6]),(0,[z1,z3,z4,z93,z5,z387,z6]),(0,[z1,z8,z3,z4,z388,z5,z6]),(0,[z1,z8,z3,z13,z4,z59,z6]),(0,[z1,z8,z3,z389,z4,z5,z6])]],
   [[(0,[z1,z8,z3,z4,z390,z5,z6]),(0,[z1,z8,z56,z3,z299,z5,z6]),(0,[z1,z8,z3,z4,z5,z391,z6]),(0,[z1,z8,z3,z4,z156,z5,z6])],[(0,[z0,z1,z160,z3,z4,z5,z6]),(0,[z1,z8,z56,z3,z4,z59,z6]),(0,[z1,z8,z3,z4,z392,z59,z6])],[(0,[z0,z1,z3,z4,z5,z172,z6]),(0,[z19,z1,z56,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z6,z393]),(0,[z1,z8,z3,z4,z394,z5,z6]),(0,[z1,z8,z3,z395,z4,z5,z6]),(0,[z24,z1,z8,z3,z177,z5,z6]),(0,[z1,z8,z3,z4,z396,z5,z6]),(0,[z397,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z296,z6]),(0,[z1,z8,z3,z4,z5,z6,z398])],[(1,[z19,z1,z3,z4,z65,z6]),(0,[z1,z8,z3,z399,z4,z5,z6]),(0,[z1,z8,z3,z4,z400,z5,z6]),(1,[z1,z383,z3,z4,z5,z6])],[(0,[z1,z8,z3,z4,z401,z5,z6]),(0,[z1,z235,z8,z3,z4,z5,z6]),(0,[z402,z1,z8,z3,z4,z5,z6])],[(0,[z0,z64,z1,z3,z4,z5,z6]),(0,[z27,z19,z1,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z403,z6]),(0,[z1,z404,z8,z3,z4,z5,z6]),(0,[z207,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z405,z4,z5,z6])],[(0,[z1,z8,z3,z406,z4,z5,z6]),(0,[z1,z407,z8,z3,z4,z5,z6]),(0,[z408,z1,z8,z3,z4,z5,z6]),(0,[z155,z1,z409,z3,z4,z5,z6]),(0,[z410,z1,z8,z3,z4,z59,z6])],[(0,[z0,z1,z3,z4,z5,z215,z6]),(0,[z0,z1,z3,z4,z12,z5,z6]),(0,[z0,z207,z1,z3,z4,z5,z6]),(0,[z1,z8,z3,z411,z4,z5,z6]),(0,[z19,z1,z3,z4,z5,z6,z412]),(0,[z19,z7,z8,z3,z4,z5,z6]),(0,[z1,z7,z8,z3,z4,z65,z6]),(0,[z1,z413,z8,z3,z4,z5,z6]),(1,[z11,z1,z3,z4,z5,z6]),(0,[z1,z8,z197,z3,z156,z5,z6])]],
   [[(0,[z0,z1,z197,z3,z4,z5,z6]),(0,[z8,z3,z106,z4,z12,z5,z6]),(0,[z1,z8,z3,z4,z141,z5,z6]),(0,[z1,z8,z3,z4,z414,z5,z6]),(0,[z98,z1,z8,z3,z86,z5,z6]),(0,[z196,z1,z8,z3,z4,z111,z6])],[(0,[z0,z1,z3,z4,z5,z22,z6]),(0,[z1,z8,z3,z4,z82,z5,z6]),(0,[z415,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z3,z4,z59,z6]),(0,[z416,z1,z8,z3,z4,z5,z6])],[(1,[z1,z3,z4,z5,z387,z6]),(0,[z1,z8,z417,z3,z4,z5,z6]),(0,[z165,z1,z8,z3,z4,z59,z6]),(0,[z418,z1,z8,z3,z4,z5,z6]),(0,[z1,z75,z3,z4,z5,z6,z28]),(0,[z1,z8,z3,z4,z5,z419,z6]),(0,[z1,z8,z3,z4,z420,z5,z6]),(0,[z421,z1,z8,z3,z4,z5,z6])],[(0,[z37,z1,z8,z3,z4,z292,z6]),(0,[z1,z8,z3,z422,z4,z5,z6]),(0,[z1,z76,z160,z3,z4,z5,z6]),(0,[z1,z76,z8,z3,z4,z59,z6]),(0,[z1,z160,z3,z4,z84,z5,z6]),(0,[z1,z8,z423,z3,z4,z5,z6])],[(0,[z1,z8,z3,z4,z5,z6,z424]),(0,[z18,z66,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z13,z4,z65,z6]),(0,[z1,z8,z3,z4,z425,z59,z6]),(0,[z1,z426,z8,z3,z4,z5,z6])],[(0,[z1,z427,z8,z3,z4,z5,z6]),(0,[z195,z1,z8,z3,z4,z22,z6]),(0,[z1,z8,z3,z428,z4,z5,z6]),(1,[z1,z101,z3,z4,z84,z6]),(0,[z1,z8,z3,z429,z4,z5,z6]),(0,[z1,z8,z3,z4,z30,z22,z6])],[(0,[z0,z1,z8,z3,z4,z65,z6]),(0,[z430,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z65,z6,z33]),(0,[z121,z98,z1,z8,z3,z4,z5])],[(0,[z64,z1,z8,z3,z96,z4,z6]),(0,[z431,z1,z8,z3,z4,z5,z6]),(0,[z1,z432,z8,z3,z4,z5,z6])]],
   [[(0,[z1,z8,z3,z4,z5,z433,z6]),(0,[z11,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z60,z6]),(1,[z66,z8,z3,z4,z5,z169]),(0,[z1,z8,z3,z4,z434,z5,z6]),(0,[z1,z29,z8,z3,z4,z65,z6])],[(0,[z0,z18,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z117,z6]),(0,[z102,z1,z8,z3,z4,z59,z6]),(0,[z435,z1,z8,z3,z4,z5,z6])],[],[(0,[z436,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z437,z3,z4,z5,z6]),(1,[z1,z76,z127,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z438,z6]),(0,[z1,z8,z3,z4,z439,z5,z6]),(0,[z1,z8,z440,z3,z4,z5,z6]),(0,[z1,z441,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z6,z367]),(0,[z1,z97,z3,z4,z5,z22,z6])],[(0,[z151,z1,z8,z3,z4,z5,z6]),(0,[z19,z1,z3,z4,z5,z6,z33]),(0,[z1,z8,z3,z4,z65,z65,z6]),(0,[z196,z1,z8,z3,z4,z5,z22])],[(0,[z0,z165,z1,z3,z4,z5,z6]),(1,[z1,z8,z3,z4,z438,z6]),(0,[z1,z8,z442,z3,z4,z5,z6]),(0,[z155,z1,z8,z3,z156,z5,z6]),(0,[z443,z1,z8,z3,z4,z5,z6])],[(0,[z64,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z48,z33]),(0,[z1,z8,z3,z4,z65,z444,z6])],[(0,[z19,z1,z445,z3,z4,z5,z6]),(0,[z19,z1,z3,z4,z5,z169,z6]),(0,[z446,z1,z8,z3,z4,z5,z6]),(0,[z1,z447,z8,z3,z4,z5,z6]),(1,[z1,z288,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z116,z5,z6]),(0,[z165,z1,z8,z3,z4,z65,z6]),(0,[z1,z8,z127,z3,z4,z438,z6]),(0,[z196,z1,z8,z3,z4,z59,z6]),(0,[z1,z8,z3,z185,z4,z5,z6])]],
   [[(0,[z1,z8,z79,z3,z4,z5,z6]),(0,[z1,z288,z8,z3,z4,z5,z6]),(0,[z203,z1,z8,z3,z4,z6,z33]),(0,[z1,z8,z3,z4,z5,z6,z190]),(0,[z1,z76,z8,z3,z4,z65,z6]),(0,[z448,z1,z8,z3,z4,z5,z6]),(1,[z1,z8,z197,z13,z5,z6]),(0,[z1,z8,z3,z96,z4,z65,z6]),(1,[z449,z8,z3,z4,z5,z6])],[(0,[z1,z8,z3,z4,z5,z450,z6]),(0,[z1,z8,z3,z4,z5,z451,z6]),(1,[z195,z8,z3,z4,z93,z6]),(0,[z196,z195,z1,z8,z3,z4,z6]),(0,[z1,z8,z3,z4,z5,z425,z6]),(0,[z452,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z453,z5,z6])],[(0,[z454,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z455,z6]),(0,[z37,z1,z8,z3,z12,z5,z6]),(0,[z1,z8,z3,z4,z5,z456,z6]),(0,[z1,z8,z3,z4,z5,z457,z6]),(0,[z1,z8,z3,z4,z5,z458,z6]),(0,[z1,z8,z3,z4,z59,z6,z459]),(0,[z1,z8,z3,z4,z95,z5,z6]),(0,[z460,z1,z8,z3,z4,z5,z6])],[(0,[z461,z0,z1,z3,z4,z5,z6]),(0,[z19,z1,z7,z3,z4,z5,z6]),(0,[z42,z1,z8,z3,z106,z5,z6]),(0,[z1,z8,z3,z4,z5,z6,z462]),(0,[z1,z8,z463,z3,z4,z5,z6]),(0,[z196,z21,z1,z8,z3,z4,z6]),(0,[z1,z8,z197,z3,z13,z5,z6]),(0,[z98,z1,z150,z3,z4,z5,z6]),(0,[z464,z1,z8,z3,z4,z5,z6]),(0,[z465,z1,z8,z3,z4,z5,z6])],[(0,[z0,z1,z3,z4,z5,z6,z20]),(0,[z1,z8,z3,z4,z466,z5,z6]),(0,[z1,z8,z3,z4,z5,z467,z6]),(0,[z1,z8,z3,z4,z5,z468,z6]),(0,[z1,z8,z3,z4,z5,z169,z28]),(0,[z1,z8,z3,z13,z177,z5,z6]),(0,[z469,z1,z8,z3,z4,z5,z6]),(0,[z121,z1,z8,z3,z4,z470,z6]),(0,[z1,z471,z8,z3,z4,z5,z6])],[(0,[z472,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z473,z4,z5,z6]),(0,[z121,z1,z8,z3,z4,z59,z6]),(0,[z98,z1,z158,z3,z4,z5,z6])],[(0,[z0,z1,z3,z4,z5,z6,z28]),(0,[z7,z8,z79,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z474,z6]),(0,[z475,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z321,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z476,z6]),(0,[z306,z1,z8,z3,z4,z5,z6])],[(0,[z1,z8,z3,z4,z81,z5,z6]),(0,[z37,z7,z8,z3,z4,z5,z6]),(0,[z1,z477,z8,z3,z4,z5,z6]),(0,[z165,z1,z8,z3,z4,z167,z6]),(0,[z478,z1,z8,z3,z4,z5,z6]),(0,[z1,z160,z3,z4,z14,z5,z6]),(0,[z1,z8,z3,z4,z479,z5,z6])]],
   [[(0,[z1,z480,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z481,z5,z6]),(1,[z1,z8,z4,z65,z59,z6]),(0,[z1,z8,z3,z4,z5,z482,z6])],[(1,[z1,z8,z3,z4,z292,z6]),(0,[z1,z8,z3,z86,z4,z59,z6]),(0,[z1,z8,z3,z4,z59,z117,z6]),(0,[z1,z8,z3,z4,z59,z241,z6]),(1,[z1,z8,z3,z4,z470,z6]),(0,[z1,z483,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z484,z5,z6])],[(0,[z19,z1,z3,z86,z4,z5,z6]),(0,[z1,z8,z3,z134,z4,z65,z6])],[(0,[z1,z8,z3,z4,z5,z485,z6]),(0,[z486,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z6,z487]),(0,[z1,z8,z3,z4,z488,z5,z6]),(1,[z1,z8,z3,z5,z6,z170]),(0,[z1,z8,z3,z128,z4,z5,z6]),(0,[z24,z1,z3,z4,z14,z5,z6]),(0,[z1,z8,z3,z4,z5,z489,z6])],[(1,[z0,z1,z3,z4,z5,z36]),(0,[z37,z1,z8,z3,z5,z117,z6]),(0,[z165,z1,z8,z128,z4,z5,z6]),(0,[z1,z160,z8,z3,z4,z59,z6]),(0,[z490,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z491,z3,z4,z5,z6])],[(0,[z1,z76,z8,z128,z4,z5,z6]),(0,[z1,z492,z8,z3,z4,z14,z6]),(0,[z1,z8,z3,z177,z4,z59,z6])],[(0,[z0,z0,z1,z3,z4,z5,z6]),(0,[z493,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z387,z6]),(0,[z1,z8,z494,z3,z4,z5,z6])],[(0,[z51,z0,z1,z3,z4,z5,z6]),(0,[z0,z42,z1,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z6,z107]),(0,[z18,z1,z8,z3,z4,z59,z6]),(1,[z1,z92,z3,z4,z5,z6]),(0,[z1,z8,z3,z495,z4,z5,z6]),(0,[z496,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z497,z6])]],
   [[(0,[z1,z8,z3,z4,z5,z5,z6]),(0,[z24,z1,z8,z3,z4,z59,z6])],[(0,[z1,z3,z4,z5,z498,z60,z6]),(1,[z1,z477,z8,z3,z5,z6]),(1,[z1,z160,z3,z4,z5,z48]),(0,[z155,z1,z8,z3,z13,z5,z6]),(0,[z1,z8,z3,z4,z5,z6,z499])],[(1,[z1,z8,z3,z4,z5,z6]),(0,[z0,z8,z79,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z500,z5,z6]),(0,[z1,z293,z8,z3,z4,z12,z6]),(0,[z195,z1,z8,z3,z4,z59,z6]),(0,[z27,z1,z8,z3,z4,z65,z6]),(0,[z1,z160,z8,z3,z4,z5,z28]),(0,[z153,z1,z8,z3,z4,z65,z6]),(0,[z98,z1,z8,z3,z4,z5,z117])],[(0,[z0,z1,z3,z4,z84,z5,z6]),(0,[z1,z8,z3,z4,z59,z48,z6]),(0,[z501,z1,z8,z3,z4,z5,z6]),(0,[z196,z1,z8,z3,z4,z6,z140]),(0,[z502,z1,z8,z3,z4,z5,z6])],[(0,[z19,z1,z3,z4,z503,z5,z6]),(0,[z9,z1,z3,z26,z4,z5,z6]),(1,[z1,z3,z25,z4,z5,z6]),(0,[z504,z1,z8,z3,z4,z5,z6]),(1,[z1,z3,z4,z248,z5,z6]),(0,[z42,z1,z8,z3,z4,z59,z6]),(0,[z66,z1,z8,z3,z4,z5,z169]),(0,[z1,z8,z127,z3,z4,z5,z6]),(1,[z1,z8,z3,z4,z188,z6]),(0,[z1,z8,z3,z4,z5,z505,z6])],[(0,[z8,z3,z4,z93,z5,z60,z6]),(0,[z1,z8,z3,z506,z4,z5,z6]),(0,[z165,z1,z76,z3,z4,z5,z6]),(0,[z1,z8,z507,z3,z4,z5,z6])],[(1,[z37,z8,z3,z12,z5,z6]),(0,[z64,z1,z29,z8,z3,z4,z6]),(0,[z1,z8,z127,z3,z4,z188,z6]),(0,[z1,z508,z8,z3,z4,z5,z6]),(0,[z509,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z510,z4,z5,z6]),(1,[z98,z1,z8,z3,z5,z78])],[(0,[z1,z8,z3,z4,z511,z5,z6]),(0,[z512,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z513,z4,z5,z6]),(0,[z1,z8,z164,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z59,z32,z6]),(0,[z196,z1,z8,z3,z4,z30,z6]),(1,[z1,z8,z3,z4,z514,z6])]],
   [[(0,[z19,z1,z3,z4,z5,z55,z6]),(0,[z23,z1,z8,z3,z4,z5,z6]),(0,[z1,z3,z177,z4,z14,z5,z6]),(0,[z1,z75,z160,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z6,z515])],[(1,[z0,z37,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z93,z59,z6]),(0,[z516,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z175,z65,z6]),(0,[z98,z1,z8,z3,z5,z6,z78])],[(1,[z9,z1,z3,z4,z5,z6]),(0,[z27,z1,z8,z3,z4,z5,z33]),(1,[z1,z8,z4,z5,z6,z517]),(0,[z165,z1,z3,z128,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z518,z6]),(0,[z1,z8,z3,z177,z4,z65,z6]),(0,[z1,z8,z3,z4,z65,z6,z519]),(0,[z1,z8,z3,z520,z4,z5,z6])],[(0,[z98,z37,z1,z8,z3,z5,z6]),(0,[z42,z8,z3,z106,z4,z5,z6])],[(0,[z472,z19,z1,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z521,z5,z6]),(0,[z522,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z6,z523]),(0,[z1,z524,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z6,z525])],[(0,[z1,z8,z3,z4,z5,z33,z28]),(0,[z1,z8,z3,z4,z5,z6,z526]),(0,[z1,z8,z3,z143,z4,z5,z6]),(0,[z326,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z65,z117,z6])],[(0,[z527,z1,z8,z3,z4,z5,z6]),(0,[z528,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z529,z3,z4,z5,z6]),(0,[z530,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z59,z99,z6]),(0,[z1,z8,z3,z4,z59,z59,z6])],[(1,[z1,z8,z3,z4,z5,z107]),(0,[z1,z8,z3,z332,z4,z5,z6]),(1,[z183,z1,z8,z3,z4,z5])]],
   [[(0,[z1,z8,z3,z4,z5,z531,z6]),(1,[z1,z8,z3,z82,z5,z6]),(0,[z1,z8,z3,z4,z5,z532,z6]),(1,[z21,z1,z3,z4,z172,z6]),(0,[z533,z1,z8,z3,z4,z5,z6]),(0,[z1,z534,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z535,z6]),(1,[z1,z8,z3,z96,z80,z6])],[(0,[z1,z8,z536,z3,z4,z5,z6]),(0,[z1,z8,z3,z106,z4,z5,z6]),(0,[z537,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z538,z5,z6]),(0,[z1,z8,z3,z86,z5,z117,z6]),(0,[z196,z1,z8,z3,z4,z5,z140])],[(0,[z0,z1,z3,z4,z5,z6,z140]),(0,[z66,z19,z1,z3,z4,z5,z6]),(0,[z539,z1,z8,z3,z4,z5,z6]),(0,[z1,z56,z3,z10,z4,z5,z6]),(0,[z42,z1,z8,z3,z12,z5,z6]),(0,[z1,z8,z3,z540,z4,z5,z6]),(0,[z541,z1,z8,z3,z4,z5,z6])],[(0,[z542,z1,z8,z3,z4,z5,z6])],[(0,[z1,z8,z543,z3,z4,z5,z6]),(0,[z1,z8,z544,z3,z4,z5,z6]),(0,[z1,z76,z127,z3,z4,z5,z6]),(1,[z1,z492,z8,z3,z4,z6]),(0,[z1,z8,z3,z4,z545,z5,z6]),(0,[z1,z8,z3,z4,z5,z546,z6])],[(0,[z37,z1,z8,z3,z80,z5,z6]),(0,[z1,z8,z3,z4,z12,z65,z6]),(0,[z1,z8,z3,z4,z5,z6,z547]),(0,[z1,z8,z3,z4,z5,z548,z6]),(0,[z1,z75,z8,z3,z4,z65,z6]),(0,[z207,z1,z8,z164,z4,z5,z6])],[(1,[z207,z1,z8,z4,z59,z6]),(0,[z549,z1,z8,z3,z4,z5,z6])],[(0,[z1,z8,z2,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z14,z5,z6]),(0,[z0,z69,z1,z3,z4,z5,z6]),(0,[z550,z1,z8,z3,z4,z5,z6]),(0,[z7,z8,z3,z106,z4,z5,z6]),(0,[z1,z8,z3,z4,z65,z48,z6])]],
   [[(1,[z0,z1,z3,z4,z65,z6]),(0,[z1,z8,z3,z4,z5,z551,z6]),(0,[z1,z8,z552,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z59,z322,z6])],[(0,[z0,z66,z1,z3,z4,z5,z6]),(0,[z1,z8,z553,z3,z4,z5,z6]),(0,[z18,z8,z56,z3,z4,z5,z6]),(0,[z64,z1,z8,z3,z4,z60,z6]),(0,[z24,z1,z75,z3,z4,z5,z6]),(1,[z196,z1,z8,z3,z4,z140])],[(0,[z1,z554,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z555,z5,z6]),(1,[z8,z3,z4,z68,z5,z6]),(0,[z120,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z4,z65,z5,z59,z6])],[(0,[z19,z1,z3,z13,z4,z5,z6]),(0,[z1,z211,z8,z3,z4,z5,z6]),(1,[z1,z8,z3,z4,z317,z6]),(0,[z1,z8,z3,z4,z5,z6,z556]),(0,[z1,z8,z3,z4,z65,z32,z6]),(0,[z1,z8,z557,z3,z4,z5,z6])],[(0,[z0,z1,z8,z3,z4,z59,z6]),(0,[z102,z1,z8,z3,z4,z433,z6]),(0,[z42,z1,z8,z3,z5,z117,z6]),(0,[z1,z8,z558,z3,z4,z5,z6]),(0,[z195,z1,z8,z3,z4,z93,z6])],[(0,[z19,z1,z3,z4,z5,z48,z6]),(0,[z27,z66,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z559,z6]),(0,[z1,z8,z3,z4,z5,z6,z560])],[(0,[z1,z8,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z561,z5,z6]),(0,[z562,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z172,z59,z6]),(0,[z1,z8,z3,z4,z5,z6,z563]),(0,[z1,z29,z8,z3,z4,z59,z6])],[(0,[z0,z1,z178,z3,z4,z5,z6]),(0,[z19,z1,z3,z4,z5,z6,z78]),(0,[z1,z8,z3,z4,z521,z156,z5]),(1,[z1,z8,z3,z4,z296,z6]),(0,[z1,z8,z3,z4,z5,z564,z6])]],
   [[(1,[z19,z7,z3,z4,z5,z6]),(0,[z1,z8,z3,z25,z4,z5,z6]),(0,[z1,z8,z3,z4,z248,z5,z6]),(0,[z1,z8,z3,z4,z5,z256,z6]),(0,[z1,z8,z3,z4,z5,z6,z565])],[(0,[z0,z1,z3,z4,z390,z5,z6]),(0,[z0,z1,z3,z4,z156,z5,z6]),(0,[z1,z8,z3,z4,z93,z30,z6]),(0,[z1,z76,z3,z4,z14,z5,z6]),(0,[z566,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z567,z5,z6]),(0,[z1,z8,z3,z80,z5,z30,z6]),(0,[z1,z8,z3,z4,z5,z568,z6])],[(0,[z569,z1,z8,z3,z4,z5,z6]),(0,[z195,z1,z29,z8,z3,z4,z6]),(0,[z1,z8,z3,z570,z4,z5,z6]),(0,[z571,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z572,z5,z6]),(0,[z1,z8,z573,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z65,z59,z6]),(0,[z1,z8,z3,z4,z59,z6,z140]),(0,[z1,z29,z8,z3,z96,z5,z6])],[(0,[z0,z8,z3,z106,z4,z5,z6]),(0,[z19,z1,z3,z4,z65,z5,z6]),(0,[z21,z19,z1,z3,z4,z5,z6]),(1,[z1,z8,z3,z249,z4,z6]),(0,[z1,z8,z3,z4,z53,z5,z6]),(0,[z207,z1,z8,z4,z5,z59,z6]),(0,[z1,z8,z574,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z575,z6])],[(0,[z1,z8,z56,z3,z4,z5,z6]),(0,[z1,z160,z3,z128,z4,z5,z6]),(1,[z1,z8,z3,z4,z104,z6]),(0,[z1,z8,z3,z4,z576,z5,z6]),(0,[z155,z1,z8,z3,z4,z65,z6])],[(0,[z527,z19,z1,z3,z4,z5,z6]),(0,[z66,z8,z3,z26,z4,z5,z6]),(0,[z577,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z578,z4,z5,z6]),(0,[z1,z75,z8,z3,z177,z5,z6]),(0,[z1,z8,z579,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z580,z5,z6])],[(0,[z1,z8,z3,z4,z5,z581,z6]),(1,[z42,z8,z3,z106,z5,z6]),(0,[z1,z8,z3,z4,z221,z5,z6]),(0,[z1,z8,z3,z4,z59,z30,z6]),(0,[z1,z8,z3,z96,z4,z59,z6]),(0,[z1,z8,z3,z4,z5,z6,z582]),(0,[z1,z8,z3,z4,z5,z6,z78]),(0,[z1,z8,z3,z4,z5,z6,z583])],[(0,[z19,z1,z3,z96,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z584,z6]),(1,[z1,z8,z3,z232,z5,z6]),(0,[z42,z1,z29,z8,z3,z5,z6]),(0,[z1,z8,z3,z585,z4,z5,z6])]],
   [[(0,[z0,z1,z3,z411,z4,z5,z6]),(0,[z0,z196,z1,z3,z4,z5,z6]),(0,[z319,z1,z8,z3,z4,z5,z6]),(0,[z1,z586,z8,z3,z4,z5,z6]),(0,[z98,z1,z8,z3,z4,z59,z6]),(0,[z1,z8,z3,z4,z5,z6,z587])],[(0,[z230,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z6,z412]),(0,[z410,z1,z8,z3,z4,z5,z6]),(1,[z276,z1,z8,z3,z5,z6]),(0,[z1,z8,z588,z3,z4,z5,z6])],[(0,[z69,z19,z1,z3,z4,z5,z6]),(0,[z589,z1,z8,z3,z4,z5,z6]),(1,[z1,z3,z4,z194,z5,z6]),(0,[z590,z1,z8,z3,z4,z5,z6])],[(1,[z1,z8,z3,z4,z591,z6]),(0,[z18,z8,z3,z4,z5,z6,z33]),(0,[z1,z8,z592,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z80,z59,z6]),(0,[z1,z8,z3,z4,z5,z87,z6]),(0,[z593,z1,z8,z3,z4,z5,z6])],[(0,[z1,z8,z3,z3,z4,z5,z6]),(0,[z1,z8,z3,z594,z4,z5,z6]),(0,[z121,z1,z595,z3,z4,z5,z6])],[(0,[z596,z1,z8,z3,z4,z5,z6]),(1,[z1,z8,z3,z4,z433,z6]),(0,[z1,z8,z3,z4,z5,z6,z597]),(0,[z1,z8,z3,z4,z5,z598,z6]),(0,[z165,z1,z8,z3,z4,z5,z6]),(0,[z98,z1,z8,z3,z4,z5,z78]),(0,[z1,z8,z3,z4,z514,z5,z6])],[(0,[z19,z19,z1,z3,z4,z5,z6]),(0,[z550,z19,z1,z3,z4,z5,z6]),(0,[z1,z76,z8,z3,z4,z5,z6]),(0,[z1,z492,z8,z3,z4,z5,z6]),(0,[z121,z449,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z244,z5,z6])],[(0,[z19,z1,z1,z3,z4,z5,z6]),(0,[z599,z1,z8,z3,z4,z5,z6]),(0,[z37,z1,z8,z3,z4,z5,z6]),(0,[z196,z64,z1,z8,z3,z4,z6]),(0,[z1,z8,z3,z4,z5,z392,z6])]],
   [[(0,[z1,z75,z3,z128,z4,z5,z6])],[(0,[z0,z1,z3,z4,z5,z60,z6]),(0,[z600,z1,z8,z3,z4,z5,z6]),(1,[z1,z595,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z6,z601])],[(0,[z1,z8,z3,z4,z5,z36,z6]),(0,[z602,z1,z8,z3,z4,z5,z6]),(0,[z1,z603,z8,z3,z4,z5,z6])],[(0,[z1,z8,z3,z4,z124,z5,z6]),(0,[z1,z8,z3,z604,z4,z5,z6]),(0,[z605,z1,z8,z3,z4,z5,z6]),(1,[z1,z8,z3,z4,z521,z5]),(0,[z1,z8,z3,z4,z5,z242,z6])],[(0,[z355,z1,z8,z3,z4,z5,z6]),(0,[z102,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z26,z4,z59,z6]),(0,[z37,z1,z8,z3,z156,z5,z6]),(0,[z1,z8,z3,z4,z5,z6,z517]),(0,[z606,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z59,z22,z6]),(0,[z289,z1,z8,z3,z4,z5,z6])],[(0,[z0,z1,z75,z3,z4,z5,z6]),(0,[z607,z1,z8,z3,z4,z5,z6]),(0,[z42,z1,z8,z3,z80,z5,z6]),(0,[z195,z1,z8,z3,z4,z60,z6]),(1,[z1,z8,z3,z4,z6,z190]),(0,[z1,z8,z3,z608,z4,z5,z6]),(0,[z609,z1,z8,z3,z4,z5,z6]),(0,[z98,z1,z8,z3,z4,z65,z6])],[(0,[z1,z8,z3,z4,z5,z6,z33]),(0,[z1,z8,z3,z4,z65,z6,z140]),(0,[z121,z1,z8,z3,z349,z5,z6]),(0,[z1,z29,z8,z3,z4,z30,z6]),(0,[z1,z8,z3,z610,z4,z5,z6])],[(0,[z207,z19,z1,z3,z4,z5,z6]),(0,[z66,z1,z8,z3,z4,z65,z6]),(1,[z1,z3,z4,z5,z6,z611]),(0,[z155,z1,z8,z197,z4,z5,z6]),(0,[z612,z1,z8,z3,z4,z5,z6]),(0,[z1,z613,z8,z3,z4,z5,z6])]],
   [[(0,[z1,z8,z3,z614,z4,z5,z6]),(0,[z1,z8,z3,z615,z4,z5,z6]),(0,[z616,z1,z8,z3,z4,z5,z6]),(0,[z27,z1,z8,z3,z4,z59,z6]),(0,[z1,z617,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z6,z618]),(0,[z1,z619,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z80,z65,z6]),(0,[z121,z1,z8,z3,z4,z482,z6]),(0,[z1,z8,z3,z4,z620,z5,z6])],[(0,[z0,z1,z79,z3,z4,z5,z6]),(0,[z1,z8,z445,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z169,z6]),(0,[z1,z8,z3,z4,z5,z621,z6])],[(0,[z1,z622,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z591,z5,z6]),(0,[z1,z8,z623,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z6,z624]),(0,[z1,z8,z3,z4,z5,z625,z6]),(0,[z1,z8,z3,z4,z65,z30,z6]),(0,[z196,z1,z8,z3,z4,z5,z6])],[(0,[z247,z0,z1,z3,z4,z5,z6]),(0,[z1,z92,z8,z3,z4,z5,z6]),(0,[z21,z1,z160,z3,z4,z5,z6]),(1,[z1,z409,z3,z4,z5,z6]),(1,[z1,z8,z3,z349,z5,z6])],[(1,[z1,z3,z4,z5,z498,z6]),(0,[z1,z8,z3,z4,z5,z626,z6]),(0,[z1,z8,z3,z4,z65,z93,z6]),(0,[z1,z8,z3,z4,z627,z5,z6]),(0,[z21,z1,z3,z4,z5,z172,z6]),(0,[z1,z101,z8,z3,z4,z65,z6]),(0,[z121,z1,z8,z3,z4,z5,z20])],[(0,[z1,z8,z3,z4,z5,z6,z628]),(0,[z155,z1,z8,z3,z4,z222,z6]),(1,[z1,z8,z3,z4,z482,z6]),(0,[z98,z1,z8,z178,z3,z4,z5]),(0,[z1,z8,z3,z4,z629,z5,z6])],[(0,[z630,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z6,z631]),(0,[z1,z3,z4,z5,z6,z103,z33]),(0,[z165,z1,z8,z127,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z632,z6]),(0,[z1,z8,z3,z633,z4,z5,z6]),(0,[z1,z634,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z635,z5,z6]),(0,[z1,z8,z3,z4,z5,z444,z6]),(0,[z1,z8,z3,z96,z4,z30,z6])],[(0,[z0,z1,z3,z4,z5,z169,z6]),(0,[z0,z1,z76,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z636,z6]),(0,[z66,z1,z8,z3,z4,z5,z33]),(0,[z1,z76,z8,z127,z4,z5,z6]),(0,[z1,z8,z3,z4,z470,z5,z6])]],
   [[(0,[z230,z19,z1,z3,z4,z5,z6]),(0,[z430,z19,z1,z3,z4,z5,z6]),(0,[z8,z3,z4,z5,z169,z6,z33]),(0,[z1,z8,z637,z3,z4,z5,z6]),(0,[z1,z8,z13,z4,z156,z5,z6]),(0,[z1,z8,z197,z3,z4,z53,z6]),(0,[z121,z1,z8,z3,z4,z5,z6]),(0,[z638,z1,z8,z3,z4,z5,z6]),(0,[z639,z1,z8,z3,z4,z5,z6])],[(0,[z19,z1,z8,z3,z4,z81,z6]),(0,[z19,z1,z3,z177,z4,z5,z6]),(0,[z1,z8,z3,z26,z4,z65,z6]),(0,[z1,z8,z4,z5,z6,z517,z33]),(0,[z1,z8,z3,z4,z65,z172,z6]),(0,[z1,z383,z8,z3,z4,z5,z6])],[(0,[z1,z8,z3,z4,z640,z5,z6])],[(0,[z0,z1,z7,z3,z4,z5,z6]),(0,[z641,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z642,z4,z5,z6]),(0,[z1,z8,z3,z643,z4,z5,z6]),(0,[z1,z8,z3,z4,z59,z260,z6]),(0,[z1,z8,z3,z4,z65,z382,z6]),(0,[z1,z449,z8,z3,z4,z5,z6])],[(0,[z0,z1,z3,z128,z4,z5,z6]),(0,[z0,z1,z101,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z299,z5,z6]),(0,[z644,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z645,z6]),(0,[z1,z8,z3,z86,z4,z5,z6])],[(0,[z1,z8,z3,z4,z646,z5,z6]),(0,[z136,z8,z3,z4,z14,z5,z6]),(0,[z1,z647,z8,z3,z4,z5,z6])],[(0,[z1,z8,z3,z193,z4,z5,z6]),(0,[z1,z8,z648,z3,z4,z5,z6]),(0,[z37,z19,z1,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z194,z5,z6]),(0,[z195,z1,z8,z3,z96,z4,z6]),(1,[z174,z1,z8,z4,z5,z6]),(0,[z649,z1,z8,z3,z4,z5,z6])],[(0,[z1,z8,z3,z650,z4,z5,z6]),(0,[z1,z160,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z59,z6,z20]),(0,[z1,z8,z3,z4,z651,z5,z6])]],
   [[(0,[z0,z1,z3,z4,z5,z6,z107]),(0,[z64,z19,z1,z3,z4,z5,z6]),(0,[z1,z8,z3,z652,z4,z5,z6]),(0,[z37,z1,z8,z3,z13,z5,z6]),(1,[z64,z8,z3,z4,z60,z6]),(0,[z653,z1,z8,z3,z4,z5,z6]),(0,[z21,z1,z8,z3,z4,z65,z6]),(0,[z1,z8,z164,z4,z65,z5,z6]),(0,[z1,z8,z3,z4,z65,z22,z6]),(0,[z1,z8,z3,z4,z5,z654,z6])],[(0,[z446,z19,z1,z3,z4,z5,z6]),(0,[z655,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z656,z4,z5,z6]),(0,[z1,z8,z56,z3,z232,z5,z6]),(0,[z276,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z657,z6]),(0,[z1,z8,z3,z4,z59,z6,z28]),(0,[z155,z1,z182,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z352,z65,z6]),(0,[z1,z8,z3,z4,z658,z5,z6]),(0,[z1,z8,z3,z86,z4,z514,z6])],[(0,[z18,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z659,z5,z6]),(0,[z348,z1,z8,z3,z4,z5,z6]),(1,[z208,z1,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z317,z5,z6])],[(0,[z102,z19,z1,z3,z4,z5,z6]),(0,[z250,z1,z8,z3,z4,z5,z6]),(1,[z1,z8,z3,z4,z116,z6]),(0,[z1,z8,z3,z4,z12,z59,z6]),(0,[z320,z1,z8,z3,z4,z5,z6]),(0,[z24,z1,z8,z3,z4,z5,z6]),(0,[z1,z75,z8,z3,z4,z59,z6])],[(0,[z19,z1,z3,z4,z12,z5,z6]),(0,[z1,z3,z128,z4,z5,z6,z28]),(0,[z1,z3,z4,z14,z5,z6,z28]),(0,[z660,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z156,z5,z6,z78]),(0,[z1,z8,z197,z3,z4,z59,z6]),(0,[z1,z176,z8,z3,z4,z65,z6])],[(0,[z0,z1,z127,z3,z4,z5,z6]),(0,[z19,z1,z3,z4,z93,z5,z6]),(0,[z661,z1,z8,z3,z4,z5,z6]),(0,[z195,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z662,z5,z6]),(0,[z1,z3,z4,z5,z48,z6,z28]),(0,[z1,z223,z8,z3,z4,z59,z6]),(0,[z1,z8,z595,z3,z4,z5,z6])],[(1,[z0,z1,z3,z4,z59,z6]),(0,[z19,z1,z3,z4,z5,z22,z6]),(0,[z1,z8,z3,z4,z503,z5,z6]),(0,[z1,z8,z3,z14,z156,z5,z6]),(1,[z1,z8,z3,z185,z5,z6]),(0,[z1,z663,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z6,z664])],[(0,[z42,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z249,z4,z12,z6]),(0,[z1,z8,z3,z665,z4,z5,z6]),(0,[z1,z477,z8,z3,z5,z60,z6]),(0,[z666,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z6,z667]),(0,[z1,z8,z3,z668,z4,z5,z6]),(0,[z1,z404,z8,z3,z4,z59,z6])]],
   [[(0,[z0,z1,z164,z3,z4,z5,z6]),(0,[z669,z1,z8,z3,z4,z5,z6]),(0,[z670,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z671,z6]),(0,[z1,z8,z672,z3,z4,z5,z6])],[(0,[z196,z19,z1,z3,z4,z5,z6]),(0,[z64,z195,z8,z3,z4,z5,z6]),(1,[z1,z8,z3,z321,z5,z6]),(0,[z155,z1,z8,z4,z156,z5,z6]),(0,[z1,z673,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z65,z243,z6]),(1,[z1,z8,z178,z4,z5,z32]),(0,[z1,z8,z3,z4,z80,z22,z6])],[(0,[z1,z8,z3,z4,z5,z55,z6]),(0,[z1,z8,z674,z3,z4,z5,z6]),(0,[z1,z8,z178,z3,z4,z5,z32])],[(1,[z0,z79,z3,z4,z5,z6]),(0,[z102,z1,z8,z56,z4,z5,z6]),(0,[z675,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z6,z611]),(0,[z196,z1,z101,z8,z3,z4,z6]),(0,[z1,z8,z3,z676,z4,z5,z6]),(1,[z121,z1,z8,z4,z5,z20])],[(0,[z19,z1,z3,z234,z4,z5,z6]),(1,[z1,z8,z3,z4,z55,z6]),(0,[z1,z8,z677,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z93,z5,z6]),(0,[z678,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z679,z6])],[(0,[z1,z1,z8,z3,z4,z5,z6]),(0,[z680,z1,z8,z3,z4,z5,z6]),(0,[z681,z1,z8,z3,z4,z5,z6]),(0,[z1,z682,z8,z3,z4,z5,z6]),(0,[z1,z101,z8,z3,z4,z22,z6]),(0,[z341,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z6,z683]),(0,[z1,z8,z3,z684,z4,z5,z6])],[(0,[z1,z8,z3,z685,z4,z5,z6]),(0,[z19,z1,z3,z4,z5,z117,z6]),(0,[z686,z1,z8,z3,z4,z5,z6]),(0,[z687,z1,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z6,z459]),(0,[z1,z8,z3,z688,z4,z5,z6]),(0,[z1,z8,z3,z4,z65,z111,z6]),(0,[z121,z1,z8,z178,z4,z5,z6])],[(0,[z121,z19,z1,z3,z4,z5,z6]),(0,[z1,z293,z8,z3,z4,z5,z6]),(1,[z1,z3,z4,z5,z6,z103]),(1,[z165,z1,z128,z4,z5,z6]),(0,[z1,z8,z409,z3,z4,z5,z6]),(0,[z1,z8,z3,z96,z80,z5,z6])]],
   [[(1,[z1,z8,z3,z4,z124,z6]),(0,[z1,z8,z3,z4,z5,z498,z6]),(0,[z1,z689,z8,z3,z4,z5,z6]),(0,[z21,z1,z3,z4,z5,z6,z28]),(0,[z1,z8,z178,z4,z5,z32,z6]),(0,[z1,z8,z3,z4,z690,z5,z6])],[(0,[z691,z1,z8,z3,z4,z5,z6]),(0,[z1,z101,z3,z4,z84,z5,z6]),(0,[z1,z8,z197,z3,z4,z65,z6]),(0,[z1,z8,z3,z4,z5,z359,z6]),(0,[z1,z692,z8,z3,z4,z5,z6])],[(0,[z0,z1,z3,z106,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z693,z6]),(0,[z1,z8,z3,z694,z4,z5,z6]),(0,[z155,z1,z8,z3,z4,z59,z6]),(0,[z1,z8,z3,z4,z5,z6,z519]),(0,[z1,z8,z695,z3,z4,z5,z6])],[(0,[z102,z18,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z696,z5,z6]),(0,[z1,z8,z3,z4,z65,z6,z20]),(0,[z1,z8,z3,z4,z401,z65,z6]),(1,[z225,z8,z3,z4,z5,z6])],[(1,[z19,z1,z3,z4,z5,z6]),(0,[z461,z1,z8,z3,z4,z5,z6]),(0,[z1,z3,z4,z5,z169,z6,z611]),(0,[z183,z1,z8,z3,z4,z156,z5]),(0,[z207,z1,z8,z3,z4,z65,z6]),(0,[z1,z8,z3,z4,z111,z22,z6])],[(0,[z336,z0,z1,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z253,z5,z6]),(0,[z1,z8,z3,z4,z697,z5,z6]),(0,[z1,z8,z3,z4,z5,z6,z698]),(0,[z102,z1,z8,z3,z4,z591,z6]),(0,[z1,z8,z3,z4,z5,z699,z6]),(0,[z1,z8,z3,z4,z700,z5,z6]),(0,[z69,z1,z8,z3,z4,z5,z48]),(0,[z1,z8,z3,z4,z65,z6,z28]),(0,[z1,z8,z3,z4,z701,z5,z6])],[(0,[z102,z8,z3,z26,z4,z5,z6]),(0,[z1,z8,z3,z4,z702,z5,z6])],[(0,[z1,z8,z703,z3,z4,z5,z6]),(0,[z704,z1,z8,z3,z4,z5,z6]),(0,[z705,z1,z8,z3,z4,z5,z6]),(0,[z69,z1,z3,z4,z5,z6,z28]),(0,[z1,z8,z3,z4,z5,z706,z6])]]]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkB : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z305,z3,z4,z5,z6]),(0,[z136,z8,z3,z4,z5,z6]),(0,[z1,z707,z3,z4,z5,z6])],[(0,[z1,z8,z3,z708,z5,z6]),(0,[z19,z1,z3,z249,z4,z6]),(0,[z42,z1,z293,z8,z3,z6]),(0,[z709,z1,z3,z4,z5,z6]),(0,[z1,z595,z3,z185,z5,z6])],[(0,[z19,z1,z3,z4,z104,z6]),(0,[z1,z710,z3,z4,z5,z6])],[(0,[z64,z19,z3,z4,z60,z6]),(0,[z1,z8,z3,z4,z711,z6]),(0,[z18,z56,z10,z4,z5,z6]),(0,[z8,z3,z4,z5,z6,z712])],[(0,[z713,z8,z3,z4,z5,z6]),(0,[z714,z1,z3,z4,z5,z6])],[(0,[z0,z3,z106,z4,z5,z107]),(0,[z174,z18,z8,z4,z5,z6]),(0,[z1,z8,z558,z4,z59,z6]),(0,[z330,z1,z128,z4,z5,z6]),(0,[z1,z8,z3,z4,z715,z6]),(0,[z1,z182,z3,z4,z222,z6]),(0,[z1,z716,z3,z4,z5,z6])],[(0,[z717,z1,z8,z3,z4,z6]),(0,[z1,z8,z3,z4,z718,z6]),(0,[z1,z150,z3,z4,z5,z6])],[(0,[z1,z3,z25,z4,z65,z6]),(0,[z1,z409,z3,z156,z5,z6])],[(0,[z0,z102,z26,z4,z5,z6]),(0,[z1,z101,z3,z4,z253,z6]),(0,[z11,z1,z293,z3,z4,z6]),(0,[z1,z719,z3,z4,z59,z6])],[(0,[z1,z3,z10,z232,z5,z6]),(0,[z37,z8,z3,z12,z65,z6])],[(0,[z8,z56,z720,z4,z5,z6]),(0,[z1,z8,z4,z5,z6,z721]),(0,[z1,z8,z3,z4,z722,z6])],[(0,[z0,z1,z197,z13,z5,z6]),(0,[z19,z1,z3,z4,z433,z6])],[(0,[z0,z203,z1,z3,z4,z6]),(0,[z1,z723,z3,z4,z5,z6]),(0,[z98,z1,z8,z3,z5,z262])],[(0,[z0,z3,z724,z4,z5,z6]),(0,[z0,z549,z3,z4,z5,z6]),(0,[z9,z1,z3,z4,z65,z6]),(0,[z725,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z185,z482,z6])],[(0,[z1,z8,z3,z4,z5,z726]),(0,[z8,z3,z4,z5,z727,z6]),(0,[z225,z595,z3,z4,z5,z6]),(0,[z98,z1,z158,z3,z5,z78])],[(0,[z1,z8,z3,z728,z5,z6]),(0,[z102,z9,z26,z4,z5,z6]),(0,[z183,z1,z8,z3,z4,z59]),(0,[z1,z8,z3,z729,z5,z6])]],
   [[(0,[z0,z1,z29,z3,z30,z6]),(0,[z21,z1,z3,z4,z5,z107]),(0,[z1,z8,z3,z4,z730,z6]),(0,[z1,z731,z3,z4,z5,z6])],[(0,[z208,z1,z3,z4,z5,z6]),(0,[z1,z8,z4,z5,z32,z487]),(0,[z1,z8,z3,z4,z5,z732]),(0,[z562,z1,z3,z4,z5,z28]),(0,[z1,z3,z4,z5,z6,z733]),(0,[z1,z8,z178,z4,z484,z5])],[(0,[z1,z734,z8,z3,z4,z6]),(0,[z19,z1,z3,z4,z735,z6]),(0,[z1,z8,z3,z4,z116,z6]),(0,[z136,z492,z8,z3,z4,z6]),(0,[z1,z8,z3,z736,z59,z6]),(0,[z121,z1,z8,z4,z482,z20]),(0,[z737,z1,z3,z4,z5,z6])],[(0,[z19,z1,z3,z4,z6,z190]),(0,[z1,z738,z3,z4,z5,z6])],[(0,[z0,z1,z3,z4,z470,z6]),(0,[z1,z8,z3,z4,z6,z739])],[(0,[z1,z3,z4,z253,z5,z107])],[(0,[z0,z1,z3,z5,z6,z170]),(0,[z1,z8,z740,z4,z5,z6])],[(0,[z1,z8,z3,z4,z741,z6]),(0,[z1,z742,z3,z4,z5,z6]),(0,[z1,z3,z4,z5,z6,z743]),(0,[z744,z1,z8,z3,z4,z6])],[(0,[z0,z1,z3,z4,z5,z745]),(0,[z1,z8,z3,z5,z6,z746]),(0,[z1,z8,z3,z4,z747,z6]),(0,[z1,z748,z3,z4,z5,z6]),(0,[z11,z1,z3,z4,z59,z6]),(0,[z1,z8,z3,z321,z5,z6]),(0,[z1,z8,z4,z749,z59,z6])],[(0,[z19,z1,z3,z349,z5,z6])],[(0,[z686,z8,z3,z4,z93,z6]),(0,[z225,z8,z3,z4,z482,z6]),(0,[z121,z1,z8,z4,z5,z20])],[(0,[z1,z8,z3,z4,z55,z6]),(0,[z1,z8,z3,z59,z6,z170]),(0,[z750,z1,z8,z3,z4,z6]),(0,[z1,z409,z3,z13,z5,z6]),(0,[z1,z8,z3,z4,z751,z6])],[(0,[z1,z8,z2,z4,z59,z6])],[(0,[z64,z8,z3,z82,z60,z6]),(0,[z1,z477,z8,z3,z80,z6]),(0,[z195,z3,z4,z93,z387,z6]),(0,[z1,z8,z197,z13,z53,z6])],[(0,[z0,z98,z1,z3,z5,z78]),(0,[z208,z1,z3,z4,z5,z107]),(0,[z174,z8,z26,z4,z5,z6]),(0,[z165,z1,z128,z4,z5,z6])],[(0,[z1,z3,z4,z5,z48,z107]),(0,[z1,z8,z3,z4,z124,z6])]],
   [[(0,[z1,z8,z3,z4,z752,z6])],[(0,[z1,z8,z3,z753,z5,z6]),(0,[z66,z8,z3,z4,z59,z169]),(0,[z1,z67,z3,z4,z59,z6]),(0,[z1,z8,z754,z4,z5,z6]),(0,[z1,z8,z3,z5,z755,z6]),(0,[z1,z8,z3,z4,z111,z22])],[(0,[z1,z8,z3,z4,z5,z756]),(0,[z1,z8,z3,z4,z757,z6])],[(0,[z19,z7,z3,z4,z65,z6]),(0,[z1,z758,z8,z3,z4,z6]),(0,[z183,z1,z8,z3,z349,z5]),(0,[z121,z1,z8,z185,z5,z20])],[(0,[z1,z8,z3,z5,z117,z628])],[(0,[z0,z1,z4,z5,z6,z517]),(0,[z0,z3,z4,z5,z444,z6]),(0,[z1,z759,z3,z4,z5,z6]),(0,[z1,z8,z264,z156,z5,z6]),(0,[z760,z1,z8,z3,z4,z6]),(0,[z761,z8,z3,z4,z5,z6])],[(0,[z0,z1,z762,z4,z5,z6]),(0,[z763,z8,z3,z4,z65,z6]),(0,[z1,z8,z520,z4,z65,z6])],[(0,[z0,z1,z3,z4,z5,z764]),(0,[z0,z207,z1,z4,z59,z6]),(0,[z765,z1,z3,z4,z5,z6]),(0,[z37,z293,z8,z3,z12,z6])],[(0,[z27,z19,z3,z4,z5,z33]),(0,[z1,z8,z3,z4,z766,z6]),(0,[z1,z288,z3,z4,z59,z6])],[(0,[z1,z4,z5,z6,z517,z103]),(0,[z1,z8,z197,z13,z59,z6]),(0,[z449,z8,z3,z4,z59,z6])],[(0,[z1,z767,z3,z4,z5,z6]),(0,[z174,z1,z4,z5,z6,z103]),(0,[z1,z8,z4,z59,z6,z517]),(0,[z1,z8,z3,z768,z5,z6])],[(0,[z0,z64,z3,z4,z60,z6]),(0,[z8,z3,z4,z5,z769,z6]),(0,[z225,z8,z3,z185,z5,z6]),(0,[z1,z29,z8,z3,z30,z6])],[(0,[z17,z1,z3,z390,z5,z6]),(0,[z1,z8,z3,z4,z5,z36]),(0,[z770,z1,z8,z3,z4,z6]),(0,[z410,z8,z3,z4,z359,z6]),(0,[z1,z771,z3,z4,z5,z6])],[(0,[z1,z8,z3,z4,z772,z6]),(0,[z1,z8,z3,z4,z773,z6]),(0,[z1,z8,z3,z774,z5,z6]),(0,[z775,z8,z3,z4,z5,z6]),(0,[z1,z8,z768,z156,z5,z6]),(0,[z1,z8,z3,z4,z22,z776])],[],[(0,[z0,z397,z3,z4,z5,z6]),(0,[z19,z1,z178,z4,z5,z32]),(0,[z1,z8,z3,z65,z6,z170]),(0,[z165,z1,z777,z4,z5,z6]),(0,[z1,z8,z3,z4,z53,z6])]],
   [[(0,[z27,z276,z8,z3,z5,z33]),(0,[z1,z8,z3,z4,z778,z6])],[(0,[z0,z37,z3,z106,z5,z6]),(0,[z1,z8,z3,z4,z5,z779]),(0,[z1,z8,z3,z5,z6,z780]),(0,[z1,z8,z115,z4,z59,z6])],[(0,[z781,z1,z3,z4,z5,z6]),(0,[z1,z8,z3,z782,z5,z6])],[(0,[z1,z3,z4,z81,z172,z6]),(0,[z1,z8,z3,z86,z420,z5]),(0,[z1,z8,z3,z5,z783,z78])],[(0,[z1,z8,z3,z4,z5,z784]),(0,[z69,z1,z3,z4,z5,z28]),(0,[z1,z595,z3,z4,z65,z6])],[(1,[z1,z8,z768,z5,z6]),(0,[z785,z1,z3,z4,z5,z6])],[(0,[z0,z786,z1,z3,z4,z6]),(0,[z1,z8,z197,z13,z65,z6]),(0,[z1,z8,z3,z4,z59,z787]),(0,[z449,z8,z3,z4,z65,z6]),(0,[z1,z3,z4,z5,z788,z6])],[(0,[z1,z789,z8,z3,z4,z6]),(0,[z1,z790,z8,z3,z5,z6])],[],[(0,[z1,z791,z3,z4,z5,z6]),(0,[z1,z792,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z65,z793])],[(0,[z1,z3,z10,z4,z124,z6]),(0,[z1,z8,z3,z4,z794,z6])],[(0,[z0,z1,z3,z4,z5,z795]),(0,[z0,z1,z3,z796,z5,z6]),(0,[z1,z8,z3,z4,z59,z6]),(0,[z1,z8,z720,z4,z5,z6]),(0,[z1,z797,z8,z3,z4,z6])],[(0,[z19,z1,z3,z4,z798,z6]),(0,[z1,z8,z3,z4,z799,z6]),(0,[z1,z8,z3,z4,z111,z243])],[(0,[z1,z3,z25,z4,z59,z6]),(0,[z1,z8,z4,z5,z32,z800])],[(0,[z1,z8,z4,z65,z6,z517]),(0,[z1,z8,z3,z801,z5,z6]),(0,[z1,z8,z4,z65,z749,z6]),(0,[z1,z8,z423,z4,z65,z6])],[(0,[z7,z802,z3,z4,z5,z6]),(0,[z37,z8,z3,z12,z59,z6]),(0,[z174,z1,z8,z4,z803,z6]),(0,[z1,z3,z4,z84,z804,z6])]],
   [[(0,[z1,z8,z3,z4,z805,z6]),(0,[z174,z1,z8,z4,z6,z190])],[],[(0,[z1,z8,z3,z4,z806,z6]),(0,[z1,z8,z807,z4,z5,z6]),(0,[z195,z8,z3,z4,z359,z6]),(0,[z1,z3,z4,z5,z804,z6])],[(0,[z320,z1,z3,z4,z5,z6]),(0,[z9,z1,z3,z4,z59,z6]),(0,[z1,z8,z3,z4,z131,z6]),(0,[z1,z8,z4,z5,z808,z6])],[(0,[z1,z8,z3,z232,z124,z6]),(0,[z1,z8,z3,z4,z6,z776])],[(0,[z1,z3,z4,z5,z809,z6])],[(0,[z810,z1,z8,z3,z5,z6]),(0,[z19,z1,z3,z4,z811,z6]),(0,[z18,z19,z56,z4,z5,z6]),(0,[z174,z1,z8,z4,z812,z6])],[(0,[z1,z477,z8,z3,z65,z6])],[(0,[z1,z8,z3,z4,z65,z6]),(0,[z1,z813,z8,z3,z4,z6]),(0,[z814,z1,z8,z3,z5,z6]),(0,[z8,z3,z4,z5,z6,z815])],[(0,[z1,z816,z3,z4,z5,z6])],[(0,[z155,z1,z8,z156,z5,z6])],[(0,[z0,z196,z1,z3,z4,z140]),(0,[z0,z1,z3,z4,z438,z6]),(0,[z1,z3,z4,z817,z5,z6])],[(0,[z1,z127,z777,z4,z5,z6])],[(0,[z19,z1,z3,z4,z81,z6]),(0,[z818,z1,z3,z4,z5,z6]),(0,[z449,z383,z3,z4,z5,z6])],[(0,[z0,z1,z3,z4,z521,z5]),(0,[z0,z289,z3,z4,z5,z6]),(0,[z19,z1,z3,z4,z87,z6])],[(0,[z1,z127,z332,z4,z5,z6]),(0,[z1,z8,z3,z4,z819,z6]),(0,[z102,z8,z720,z4,z5,z6]),(0,[z1,z8,z3,z820,z5,z6]),(0,[z1,z821,z3,z4,z5,z6])]],
   [[(0,[z1,z8,z3,z4,z167,z6]),(0,[z8,z3,z4,z104,z68,z6])],[(0,[z0,z571,z3,z4,z5,z6]),(0,[z276,z1,z3,z5,z6,z103]),(0,[z1,z8,z463,z13,z5,z6]),(0,[z1,z8,z3,z4,z244,z6]),(0,[z1,z223,z8,z3,z260,z6]),(0,[z326,z1,z8,z3,z4,z140]),(0,[z1,z3,z822,z4,z5,z6])],[(0,[z3,z4,z68,z194,z5,z6]),(0,[z1,z8,z643,z4,z59,z6]),(0,[z174,z203,z1,z8,z4,z6])],[(0,[z0,z609,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z823,z6]),(0,[z1,z3,z4,z5,z6,z367]),(0,[z1,z3,z4,z5,z824,z28])],[],[(0,[z1,z8,z3,z4,z65,z107]),(0,[z21,z1,z3,z4,z55,z6]),(0,[z1,z8,z3,z4,z825,z6]),(0,[z1,z29,z8,z3,z292,z6]),(0,[z826,z1,z8,z3,z4,z6])],[(0,[z0,z1,z4,z65,z59,z6]),(0,[z19,z1,z3,z86,z5,z117]),(0,[z1,z8,z3,z4,z827,z6]),(0,[z1,z383,z3,z4,z470,z6])],[(0,[z1,z477,z101,z8,z3,z6]),(0,[z1,z3,z4,z59,z6,z611])],[(0,[z0,z1,z3,z4,z482,z6]),(0,[z1,z3,z5,z6,z170,z103]),(0,[z1,z8,z3,z4,z6,z828]),(0,[z276,z203,z1,z8,z3,z6]),(0,[z1,z8,z557,z13,z5,z6])],[(0,[z430,z1,z332,z4,z5,z6]),(0,[z19,z7,z3,z4,z59,z6]),(0,[z121,z1,z8,z4,z5,z597]),(0,[z18,z8,z4,z5,z6,z214])],[(0,[z829,z1,z3,z4,z5,z6]),(0,[z1,z76,z127,z4,z438,z6]),(0,[z1,z830,z3,z4,z5,z6])],[(0,[z0,z3,z106,z4,z5,z36]),(0,[z1,z211,z3,z4,z5,z6]),(0,[z831,z1,z3,z4,z5,z6])],[(0,[z1,z832,z8,z3,z4,z6]),(0,[z1,z8,z833,z4,z5,z6]),(0,[z121,z225,z8,z4,z5,z20])],[(0,[z3,z106,z724,z4,z5,z6]),(0,[z286,z1,z3,z234,z5,z6]),(0,[z19,z1,z3,z4,z141,z6]),(0,[z1,z834,z3,z4,z5,z6])],[(0,[z42,z8,z3,z434,z5,z6])],[(0,[z21,z1,z477,z8,z3,z6]),(0,[z1,z383,z3,z4,z5,z6])]],
   [[(0,[z0,z1,z3,z4,z5,z6])],[(0,[z835,z8,z3,z4,z5,z6])],[(0,[z1,z8,z3,z4,z836,z6]),(0,[z276,z1,z8,z3,z59,z6]),(0,[z1,z8,z3,z4,z521,z837])],[(0,[z1,z8,z3,z4,z838,z6]),(0,[z1,z3,z10,z4,z65,z6]),(0,[z1,z8,z3,z4,z839,z6]),(0,[z155,z1,z8,z156,z317,z6])],[(0,[z1,z8,z840,z4,z5,z6]),(0,[z320,z1,z477,z3,z5,z6]),(0,[z1,z841,z3,z4,z5,z6])],[(0,[z0,z1,z3,z4,z514,z6]),(0,[z1,z160,z3,z4,z81,z6]),(0,[z1,z8,z4,z65,z551,z6]),(0,[z183,z155,z1,z8,z156,z5])],[(0,[z0,z19,z3,z4,z81,z6]),(0,[z1,z3,z4,z5,z387,z6]),(0,[z1,z8,z3,z4,z842,z6]),(0,[z1,z8,z777,z4,z5,z6]),(0,[z843,z1,z8,z3,z4,z59])],[(0,[z844,z1,z3,z4,z5,z6]),(0,[z183,z42,z1,z8,z3,z5]),(0,[z61,z8,z3,z4,z93,z6]),(0,[z1,z8,z3,z145,z80,z6])],[(0,[z1,z8,z3,z4,z845,z6]),(0,[z1,z8,z365,z4,z65,z6]),(0,[z1,z8,z3,z5,z6,z783])],[(0,[z0,z1,z3,z185,z5,z6]),(0,[z1,z8,z3,z4,z846,z6])],[(0,[z0,z384,z3,z4,z5,z6]),(0,[z19,z1,z3,z4,z173,z6]),(0,[z1,z847,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z848,z6]),(0,[z1,z8,z3,z4,z849,z6]),(0,[z1,z595,z3,z4,z59,z6])],[(0,[z8,z3,z4,z850,z5,z6]),(0,[z1,z3,z4,z65,z6,z611]),(0,[z1,z8,z3,z4,z851,z6]),(0,[z1,z8,z3,z852,z65,z6])],[(0,[z1,z8,z3,z4,z853,z6]),(0,[z1,z8,z3,z4,z22,z310])],[(0,[z0,z1,z3,z4,z5,z107]),(0,[z1,z8,z3,z232,z65,z6]),(0,[z1,z182,z3,z4,z5,z6]),(0,[z165,z1,z128,z321,z5,z6])],[(0,[z1,z8,z4,z59,z6,z118])],[(0,[z276,z1,z8,z3,z65,z6]),(0,[z1,z76,z127,z4,z5,z6])]],
   [[(0,[z195,z8,z3,z4,z6,z168]),(0,[z1,z3,z4,z59,z6,z743])],[(0,[z1,z8,z3,z4,z6,z854]),(0,[z183,z1,z855,z3,z4,z5]),(0,[z196,z1,z8,z3,z4,z519])],[(0,[z1,z8,z3,z4,z856,z6])],[(0,[z0,z152,z3,z4,z5,z6]),(0,[z102,z8,z26,z4,z5,z6]),(0,[z857,z1,z3,z4,z5,z6])],[(0,[z781,z225,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z858,z6])],[(0,[z196,z19,z1,z3,z4,z140])],[(0,[z19,z1,z3,z4,z859,z6]),(0,[z19,z802,z3,z4,z5,z6]),(0,[z19,z1,z3,z221,z5,z6]),(0,[z1,z3,z4,z6,z190,z103]),(0,[z860,z1,z8,z4,z6,z517])],[(0,[z0,z3,z106,z4,z65,z6]),(0,[z861,z1,z3,z4,z5,z6]),(1,[z1,z3,z862,z5,z6]),(0,[z21,z1,z3,z4,z108,z6]),(0,[z69,z120,z1,z3,z4,z28])],[(0,[z19,z1,z3,z4,z222,z6]),(0,[z19,z449,z3,z4,z5,z6]),(0,[z863,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z864,z6])],[(0,[z0,z1,z3,z4,z317,z6]),(0,[z1,z8,z3,z4,z865,z6]),(0,[z1,z8,z3,z4,z6,z866])],[(0,[z0,z508,z3,z4,z5,z6]),(0,[z0,z210,z3,z4,z5,z6])],[(0,[z37,z11,z3,z4,z5,z6])],[(0,[z1,z8,z3,z4,z867,z6]),(0,[z649,z19,z3,z4,z5,z6]),(0,[z1,z477,z8,z3,z292,z6]),(0,[z1,z8,z3,z4,z868,z6]),(0,[z1,z3,z4,z5,z869,z6])],[(0,[z1,z8,z3,z4,z292,z6]),(0,[z1,z477,z8,z3,z59,z6])],[(0,[z870,z1,z3,z4,z5,z6])],[(0,[z1,z8,z3,z4,z6,z871]),(0,[z1,z101,z3,z4,z261,z6]),(0,[z98,z1,z150,z3,z5,z78])]],
   [[(0,[z1,z8,z3,z4,z872,z6]),(0,[z1,z8,z3,z4,z769,z6]),(0,[z1,z3,z4,z5,z873,z6]),(0,[z1,z3,z395,z14,z5,z6]),(0,[z874,z8,z3,z4,z5,z6]),(0,[z1,z29,z8,z3,z875,z6])],[(0,[z0,z1,z477,z3,z5,z6]),(0,[z37,z8,z3,z12,z292,z6]),(0,[z37,z11,z3,z12,z5,z6]),(0,[z1,z8,z4,z5,z6,z800])],[(0,[z1,z586,z3,z177,z5,z6])],[(0,[z0,z61,z3,z4,z5,z6]),(0,[z208,z1,z3,z4,z59,z6]),(0,[z58,z1,z3,z14,z5,z6]),(0,[z1,z160,z3,z4,z5,z824]),(0,[z1,z876,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z877,z6])],[(0,[z1,z8,z3,z4,z878,z6]),(0,[z11,z1,z3,z249,z4,z6]),(0,[z1,z879,z3,z4,z5,z6]),(0,[z1,z880,z3,z4,z59,z6])],[(0,[z0,z1,z411,z4,z59,z6]),(0,[z0,z1,z3,z232,z5,z6]),(0,[z276,z19,z1,z3,z5,z6]),(0,[z1,z881,z3,z4,z5,z6])],[(0,[z0,z786,z1,z3,z4,z107]),(0,[z69,z1,z3,z4,z5,z107]),(0,[z1,z182,z3,z4,z317,z6])],[(0,[z1,z3,z4,z5,z6,z882]),(0,[z1,z8,z883,z4,z5,z6]),(0,[z1,z176,z3,z4,z84,z6]),(0,[z1,z8,z3,z185,z59,z6]),(0,[z884,z8,z3,z4,z59,z6])],[(0,[z0,z1,z3,z885,z5,z6]),(0,[z1,z3,z4,z248,z5,z6]),(0,[z1,z3,z4,z81,z6,z412]),(0,[z886,z1,z3,z4,z5,z6])],[(0,[z0,z1,z3,z4,z591,z6]),(0,[z19,z1,z3,z887,z5,z6])],[(0,[z98,z1,z8,z3,z5,z78])],[(0,[z1,z8,z3,z4,z59,z107])],[(0,[z0,z3,z4,z5,z251,z6]),(0,[z1,z8,z3,z4,z888,z6]),(0,[z1,z8,z3,z4,z889,z6]),(0,[z121,z1,z8,z4,z59,z20]),(0,[z1,z8,z3,z4,z890,z6])],[(0,[z0,z37,z3,z4,z5,z6]),(0,[z0,z1,z891,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z892]),(0,[z893,z1,z8,z3,z4,z6]),(0,[z1,z8,z3,z894,z5,z6])],[(0,[z19,z1,z3,z4,z895,z6]),(0,[z1,z896,z3,z4,z5,z6]),(0,[z1,z8,z3,z65,z755,z6])],[(0,[z19,z1,z3,z4,z6,z63]),(0,[z1,z8,z3,z4,z897,z6]),(0,[z1,z898,z3,z4,z5,z6]),(0,[z136,z3,z4,z5,z6,z28])]],
   [[(0,[z19,z1,z29,z3,z30,z6]),(0,[z1,z3,z4,z5,z899,z6]),(0,[z208,z1,z3,z4,z65,z6]),(0,[z165,z1,z128,z4,z59,z6])],[(0,[z1,z3,z25,z4,z900,z6]),(0,[z38,z1,z29,z8,z3,z6]),(0,[z1,z8,z3,z4,z901,z6]),(0,[z1,z8,z197,z13,z296,z6])],[(0,[z0,z1,z3,z4,z5,z902]),(0,[z1,z8,z3,z4,z5,z903]),(0,[z1,z8,z3,z904,z5,z6]),(0,[z66,z8,z3,z4,z5,z455]),(0,[z1,z905,z8,z3,z5,z6]),(0,[z1,z906,z3,z4,z5,z6]),(0,[z1,z907,z3,z4,z5,z6]),(0,[z1,z3,z4,z5,z6,z908]),(0,[z196,z1,z8,z3,z4,z776])],[(0,[z0,z37,z3,z12,z5,z6]),(0,[z1,z909,z3,z4,z5,z6]),(0,[z1,z8,z4,z5,z910,z6]),(0,[z530,z1,z128,z4,z5,z6]),(0,[z43,z1,z3,z14,z5,z6]),(0,[z1,z8,z911,z4,z5,z6]),(0,[z1,z8,z3,z4,z912,z6]),(0,[z183,z1,z8,z3,z4,z5])],[(0,[z19,z1,z3,z299,z5,z6]),(0,[z1,z8,z3,z913,z5,z6]),(0,[z1,z8,z3,z914,z5,z6]),(0,[z1,z8,z3,z4,z915,z6]),(0,[z225,z8,z3,z4,z59,z6]),(0,[z1,z8,z3,z185,z65,z6]),(0,[z1,z8,z3,z96,z80,z6]),(0,[z916,z1,z3,z4,z5,z6])],[(0,[z1,z477,z8,z3,z30,z6])],[(0,[z8,z720,z26,z4,z5,z6]),(0,[z37,z426,z8,z3,z5,z6])],[(0,[z1,z3,z411,z4,z5,z107]),(0,[z19,z1,z164,z4,z65,z6]),(0,[z1,z8,z4,z646,z59,z6]),(0,[z1,z8,z3,z321,z65,z6]),(0,[z136,z24,z3,z4,z5,z6])],[(0,[z0,z1,z3,z708,z5,z6]),(0,[z1,z3,z4,z5,z36,z28]),(0,[z1,z8,z3,z4,z917,z6]),(0,[z1,z8,z3,z918,z5,z6]),(0,[z1,z919,z8,z3,z4,z6])],[(0,[z18,z8,z56,z4,z173,z6]),(0,[z1,z3,z10,z4,z59,z6]),(0,[z1,z920,z3,z4,z5,z6]),(0,[z1,z8,z3,z221,z141,z6]),(0,[z121,z1,z8,z4,z65,z20])],[(0,[z0,z522,z3,z4,z5,z6]),(0,[z21,z1,z3,z4,z804,z6]),(0,[z1,z409,z3,z4,z222,z6]),(0,[z1,z383,z3,z4,z482,z6])],[(0,[z1,z8,z3,z921,z4,z6])],[(0,[z19,z3,z608,z4,z5,z6]),(0,[z102,z8,z26,z4,z591,z6]),(0,[z1,z8,z3,z922,z5,z6]),(0,[z8,z3,z4,z5,z923,z6]),(0,[z924,z1,z3,z4,z5,z6]),(0,[z925,z1,z8,z3,z5,z6])],[(0,[z0,z37,z3,z5,z117,z6]),(0,[z165,z1,z128,z4,z65,z6])],[(0,[z90,z19,z3,z4,z5,z6]),(0,[z1,z492,z160,z3,z4,z6])],[(0,[z1,z3,z4,z5,z6,z926]),(0,[z1,z8,z3,z5,z927,z6]),(0,[z1,z3,z4,z5,z928,z6])]],
   [[(0,[z195,z1,z477,z8,z3,z6]),(0,[z195,z8,z3,z4,z769,z6]),(0,[z1,z3,z4,z929,z5,z6]),(0,[z1,z29,z8,z3,z301,z6]),(0,[z1,z8,z157,z4,z65,z6])],[(0,[z225,z8,z3,z4,z65,z6])],[(0,[z0,z225,z3,z4,z5,z6]),(0,[z1,z930,z3,z4,z5,z6]),(0,[z203,z1,z8,z3,z6,z170]),(0,[z142,z1,z3,z4,z322,z6])],[(0,[z0,z3,z4,z5,z6,z122]),(0,[z0,z120,z1,z3,z4,z6]),(0,[z1,z8,z3,z232,z59,z6]),(0,[z1,z8,z3,z931,z4,z6]),(0,[z1,z8,z3,z4,z804,z6]),(0,[z1,z8,z3,z4,z296,z6])],[(0,[z1,z3,z4,z5,z6,z932]),(0,[z933,z1,z8,z3,z4,z6]),(0,[z1,z759,z3,z4,z65,z6])],[(0,[z0,z1,z3,z4,z5,z726]),(0,[z174,z449,z8,z4,z5,z6]),(0,[z165,z1,z128,z4,z167,z6]),(0,[z8,z3,z4,z5,z934,z6])],[(0,[z681,z19,z3,z4,z5,z6])],[(0,[z1,z8,z3,z249,z4,z6]),(0,[z935,z449,z3,z4,z5,z6])],[(0,[z936,z1,z8,z3,z4,z6]),(0,[z1,z8,z3,z4,z875,z6])],[(0,[z0,z1,z3,z4,z116,z6]),(0,[z8,z3,z4,z769,z60,z6]),(0,[z285,z1,z3,z4,z5,z28])],[(0,[z42,z8,z3,z106,z5,z6]),(0,[z1,z8,z4,z59,z297,z6])],[(0,[z1,z8,z3,z4,z65,z36]),(0,[z1,z3,z4,z5,z6,z937]),(0,[z1,z771,z3,z4,z65,z6]),(0,[z1,z383,z3,z185,z5,z6])],[(0,[z1,z8,z3,z4,z938,z5])],[(0,[z0,z3,z106,z4,z59,z6]),(0,[z449,z8,z3,z349,z5,z6]),(0,[z1,z3,z939,z4,z5,z6]),(0,[z1,z8,z3,z4,z940,z6]),(0,[z1,z8,z3,z86,z87,z117])],[(0,[z1,z76,z3,z4,z5,z107]),(0,[z208,z276,z1,z3,z5,z6]),(0,[z1,z777,z128,z4,z5,z6]),(0,[z1,z8,z3,z941,z4,z6])],[(0,[z0,z1,z3,z321,z5,z6]),(0,[z121,z19,z1,z4,z5,z20]),(0,[z42,z3,z106,z194,z5,z6]),(0,[z1,z8,z3,z4,z942,z6]),(0,[z341,z8,z3,z4,z99,z6]),(0,[z1,z943,z3,z4,z5,z6])]],
   [[(0,[z1,z944,z3,z4,z5,z6]),(0,[z42,z8,z3,z850,z5,z6]),(0,[z1,z8,z3,z4,z945,z6])],[(0,[z1,z3,z177,z503,z5,z6]),(0,[z1,z8,z3,z4,z433,z6])],[(0,[z0,z1,z3,z4,z55,z6]),(0,[z102,z25,z26,z4,z5,z6]),(0,[z1,z8,z573,z4,z59,z6]),(0,[z1,z8,z3,z4,z946,z6]),(0,[z1,z3,z4,z5,z6,z947])],[(0,[z0,z1,z2,z4,z59,z6]),(0,[z42,z8,z3,z629,z5,z6]),(0,[z64,z483,z8,z3,z4,z6]),(0,[z69,z1,z3,z4,z65,z28]),(0,[z1,z8,z3,z4,z6,z948]),(0,[z1,z8,z3,z4,z521,z65])],[(0,[z1,z8,z3,z949,z5,z6]),(0,[z1,z8,z4,z5,z6,z950])],[(0,[z136,z8,z3,z4,z59,z6])],[(0,[z0,z1,z3,z4,z124,z6]),(0,[z1,z790,z8,z3,z65,z6]),(0,[z951,z1,z3,z4,z5,z6]),(0,[z1,z8,z3,z349,z470,z6]),(0,[z952,z1,z3,z4,z5,z6]),(0,[z1,z8,z3,z86,z5,z783])],[(0,[z19,z1,z3,z4,z953,z6]),(0,[z1,z8,z3,z954,z5,z6]),(0,[z1,z8,z3,z4,z955,z6]),(0,[z102,z449,z8,z4,z5,z6]),(0,[z142,z1,z3,z4,z172,z6])],[(0,[z956,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z111,z22]),(0,[z1,z8,z3,z4,z735,z6]),(0,[z195,z8,z3,z4,z93,z6]),(0,[z1,z8,z3,z4,z803,z6]),(0,[z1,z8,z3,z957,z5,z6]),(0,[z1,z8,z3,z4,z958,z6]),(0,[z959,z8,z3,z4,z5,z6]),(0,[z225,z383,z3,z4,z5,z6]),(0,[z1,z960,z3,z4,z5,z6])],[(0,[z0,z1,z3,z4,z5,z756]),(0,[z0,z37,z3,z193,z5,z6]),(0,[z1,z8,z3,z4,z6,z190]),(0,[z196,z1,z8,z3,z4,z245])],[],[(0,[z961,z1,z8,z3,z4,z6]),(0,[z1,z150,z3,z4,z59,z6])],[(0,[z19,z1,z3,z962,z5,z6]),(0,[z1,z8,z3,z4,z963,z6]),(0,[z964,z8,z3,z4,z5,z6]),(0,[z155,z1,z8,z156,z59,z6]),(0,[z1,z8,z3,z4,z965,z6]),(0,[z1,z8,z197,z768,z5,z6])],[(0,[z1,z966,z3,z4,z5,z6])],[(0,[z196,z1,z8,z3,z4,z258]),(0,[z967,z1,z3,z4,z5,z6])],[(0,[z1,z8,z3,z349,z5,z6])]],
   [[(0,[z1,z8,z968,z4,z5,z6]),(0,[z1,z3,z4,z5,z498,z6]),(0,[z1,z3,z177,z862,z5,z6])],[(0,[z37,z19,z3,z12,z5,z6]),(1,[z8,z720,z4,z5,z6]),(0,[z1,z969,z3,z4,z5,z6]),(0,[z1,z8,z40,z4,z65,z6]),(0,[z1,z3,z4,z65,z6,z733])],[(0,[z0,z1,z293,z3,z4,z6]),(0,[z448,z19,z3,z4,z5,z6]),(0,[z1,z8,z3,z970,z4,z6]),(0,[z37,z1,z293,z8,z3,z6]),(0,[z320,z1,z3,z4,z65,z6]),(0,[z136,z8,z3,z4,z65,z6]),(0,[z1,z8,z3,z4,z521,z971])],[(0,[z0,z1,z3,z4,z5,z36]),(0,[z18,z8,z56,z299,z5,z6]),(0,[z174,z1,z8,z5,z6,z170]),(0,[z1,z972,z3,z4,z5,z6])],[(0,[z0,z226,z3,z4,z5,z6]),(0,[z1,z8,z364,z4,z65,z6]),(0,[z1,z8,z3,z4,z95,z243])],[(0,[z1,z8,z3,z4,z973,z6]),(0,[z974,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z86,z5,z679]),(1,[z1,z8,z4,z749,z6])],[(0,[z0,z1,z3,z4,z53,z6]),(0,[z1,z92,z3,z4,z5,z6]),(1,[z1,z8,z4,z5,z800]),(0,[z196,z1,z8,z3,z4,z281])],[(0,[z1,z8,z3,z4,z975,z6]),(0,[z1,z8,z3,z976,z5,z6]),(0,[z1,z8,z3,z4,z977,z6]),(0,[z1,z8,z3,z4,z978,z6]),(0,[z1,z8,z274,z4,z65,z6]),(0,[z979,z8,z3,z4,z5,z6]),(0,[z1,z3,z4,z5,z6,z980])],[(0,[z0,z1,z3,z4,z5,z779]),(0,[z1,z160,z3,z4,z5,z48]),(0,[z1,z8,z3,z4,z981,z6]),(0,[z982,z8,z3,z4,z5,z6]),(0,[z1,z150,z3,z4,z65,z6])],[(0,[z1,z3,z983,z4,z5,z6]),(0,[z155,z1,z8,z156,z65,z6]),(0,[z1,z984,z3,z4,z5,z6])],[(0,[z24,z1,z3,z104,z14,z6])],[(0,[z19,z1,z3,z4,z438,z6]),(0,[z1,z8,z3,z985,z5,z6]),(0,[z1,z8,z3,z4,z188,z6])],[(0,[z1,z8,z3,z4,z986,z6]),(0,[z649,z8,z3,z4,z5,z33]),(0,[z1,z8,z4,z59,z6,z385])],[(0,[z27,z8,z4,z5,z517,z33]),(0,[z1,z8,z3,z321,z59,z6])],[(0,[z19,z1,z197,z13,z5,z6]),(0,[z1,z3,z4,z987,z5,z6]),(0,[z1,z8,z988,z4,z5,z6])],[(0,[z0,z3,z4,z434,z5,z6])]],
   [[(0,[z1,z989,z3,z4,z5,z6])],[(0,[z1,z3,z4,z5,z6,z990]),(0,[z1,z75,z3,z676,z5,z6]),(0,[z1,z8,z4,z768,z5,z6])],[(0,[z0,z1,z3,z4,z59,z6]),(0,[z1,z8,z3,z4,z900,z6]),(0,[z1,z991,z3,z4,z5,z6])],[(0,[z19,z1,z3,z4,z992,z6])],[(0,[z1,z8,z3,z993,z4,z6]),(0,[z1,z29,z8,z3,z242,z6])],[(0,[z0,z37,z3,z390,z5,z6]),(0,[z247,z1,z3,z4,z5,z107]),(0,[z0,z183,z1,z3,z4,z5]),(0,[z0,z3,z4,z65,z444,z6]),(0,[z0,z1,z492,z3,z4,z6]),(0,[z120,z19,z1,z3,z4,z6]),(0,[z605,z8,z3,z4,z5,z169]),(0,[z136,z24,z3,z14,z5,z6]),(0,[z1,z8,z3,z5,z875,z6])],[(0,[z19,z1,z4,z65,z59,z6]),(0,[z1,z3,z4,z5,z994,z6]),(0,[z1,z8,z3,z4,z995,z6]),(0,[z98,z1,z8,z3,z5,z783])],[(0,[z0,z79,z3,z4,z5,z6]),(0,[z19,z1,z3,z4,z470,z6]),(0,[z1,z8,z3,z82,z5,z6]),(0,[z1,z8,z4,z5,z6,z996]),(0,[z27,z208,z3,z4,z5,z33]),(0,[z1,z75,z3,z578,z5,z6]),(0,[z1,z997,z3,z4,z5,z6]),(0,[z1,z8,z574,z4,z59,z6])],[(0,[z136,z76,z3,z4,z5,z6])],[(0,[z19,z1,z3,z4,z998,z6]),(0,[z19,z1,z3,z5,z6,z170]),(0,[z1,z999,z3,z4,z5,z6]),(0,[z21,z1,z3,z4,z382,z6])],[(0,[z0,z1,z3,z4,z131,z6]),(0,[z1,z211,z3,z4,z65,z6]),(0,[z492,z8,z3,z4,z68,z6]),(0,[z1,z3,z1000,z4,z5,z6]),(0,[z1,z3,z4,z5,z1001,z6])],[(0,[z155,z1,z409,z156,z5,z6]),(0,[z135,z1,z8,z4,z59,z6]),(0,[z1002,z1,z3,z4,z5,z6])],[(0,[z1,z8,z3,z4,z1003,z6]),(0,[z1,z3,z4,z5,z6,z1004]),(0,[z1,z8,z362,z4,z59,z6]),(0,[z1,z8,z3,z4,z1005,z6]),(0,[z765,z1,z3,z4,z59,z6])],[(0,[z0,z37,z3,z4,z5,z107]),(0,[z207,z1,z8,z4,z59,z6]),(0,[z1,z1006,z3,z4,z5,z6])],[(0,[z1,z8,z3,z4,z256,z22]),(0,[z1,z383,z3,z4,z65,z6])],[(0,[z0,z1,z3,z4,z65,z6]),(0,[z155,z19,z1,z156,z5,z6]),(0,[z539,z8,z3,z4,z5,z33]),(0,[z66,z3,z4,z5,z169,z611]),(0,[z1,z8,z3,z4,z1007,z6]),(0,[z1,z8,z3,z4,z1008,z6]),(0,[z1,z8,z3,z86,z349,z5])]],
   [[(0,[z19,z1,z3,z4,z5,z6]),(0,[z0,z593,z3,z4,z5,z6]),(0,[z1,z8,z3,z1009,z5,z6]),(0,[z276,z1,z8,z3,z6,z190])],[(0,[z1,z8,z3,z4,z59,z36]),(0,[z8,z3,z4,z68,z5,z6]),(0,[z37,z3,z248,z12,z5,z6]),(0,[z1,z8,z3,z4,z1010,z6]),(0,[z1,z8,z3,z4,z1011,z6])],[(0,[z1,z3,z4,z1012,z5,z6]),(0,[z1,z8,z3,z4,z798,z6]),(0,[z1,z8,z3,z321,z167,z6])],[],[(0,[z0,z79,z3,z4,z5,z107]),(0,[z802,z79,z3,z4,z5,z6]),(0,[z8,z3,z4,z1013,z5,z6]),(0,[z1,z8,z3,z4,z1014,z6])],[(0,[z1015,z1,z3,z4,z5,z6]),(0,[z19,z1,z3,z4,z514,z6]),(0,[z102,z8,z26,z4,z59,z6]),(0,[z1,z1016,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z1017,z6]),(0,[z348,z8,z3,z4,z444,z6])],[(0,[z1,z1018,z3,z4,z5,z6]),(0,[z1,z3,z4,z5,z329,z28])],[(0,[z0,z155,z1,z156,z5,z6]),(0,[z0,z1,z3,z4,z167,z6]),(0,[z19,z1,z3,z4,z1019,z6])],[(0,[z0,z1,z3,z4,z244,z6]),(0,[z19,z1,z4,z5,z6,z517]),(0,[z1,z8,z3,z1020,z4,z6])],[(0,[z69,z1,z3,z4,z59,z28])],[(0,[z1,z3,z4,z5,z36,z107]),(0,[z1021,z1,z3,z4,z5,z6]),(0,[z19,z1,z3,z4,z1022,z6]),(0,[z843,z1,z8,z3,z4,z5]),(0,[z785,z1,z3,z4,z59,z6])],[(0,[z527,z1,z3,z4,z81,z6]),(0,[z1,z8,z3,z4,z104,z6]),(0,[z1023,z8,z3,z4,z5,z6])],[(0,[z0,z1,z3,z4,z65,z107]),(0,[z1,z8,z3,z1024,z4,z6]),(0,[z1,z8,z3,z4,z811,z6]),(0,[z1,z8,z3,z4,z1025,z6]),(0,[z8,z3,z106,z850,z5,z6]),(0,[z1,z1026,z3,z4,z5,z6]),(0,[z1,z182,z3,z4,z65,z6])],[(0,[z19,z1,z3,z4,z5,z107]),(0,[z0,z136,z3,z4,z5,z6]),(0,[z1,z3,z4,z6,z1027,z611])],[(0,[z24,z3,z68,z14,z5,z6]),(0,[z21,z1,z3,z4,z6,z367]),(0,[z1,z595,z3,z349,z5,z6])],[(0,[z1,z8,z3,z4,z1028,z6]),(0,[z1,z8,z3,z4,z1029,z6]),(0,[z1,z3,z4,z59,z6,z367])]],
   [[(0,[z0,z37,z3,z4,z5,z36])],[(0,[z0,z277,z3,z4,z5,z6]),(0,[z1,z3,z4,z194,z5,z6]),(0,[z27,z8,z3,z4,z5,z33])],[(0,[z102,z8,z26,z4,z65,z6]),(0,[z1030,z1,z8,z3,z4,z6]),(0,[z1,z8,z3,z4,z1031,z6]),(0,[z1,z8,z3,z1032,z5,z6]),(0,[z1,z8,z3,z4,z1033,z6])],[(0,[z1,z8,z3,z4,z81,z6]),(0,[z644,z1,z8,z4,z59,z6]),(0,[z66,z8,z3,z4,z5,z1034])],[(0,[z1,z3,z4,z81,z55,z6]),(0,[z1,z3,z4,z498,z55,z6]),(0,[z1,z8,z3,z4,z87,z6])],[(0,[z1,z3,z4,z65,z809,z6]),(0,[z121,z1,z595,z4,z5,z20])],[(0,[z1,z3,z4,z942,z194,z6]),(0,[z1,z1035,z3,z4,z5,z6]),(0,[z1,z8,z4,z5,z800,z20])],[(0,[z1,z8,z3,z1036,z4,z6]),(0,[z24,z1,z3,z862,z5,z6])],[(0,[z19,z1,z3,z4,z1037,z6]),(0,[z320,z1,z3,z4,z59,z6])],[(0,[z19,z1,z3,z4,z317,z6]),(0,[z27,z8,z3,z4,z190,z33]),(0,[z276,z1,z8,z5,z6,z517]),(0,[z1,z67,z3,z4,z5,z48]),(0,[z1,z3,z128,z221,z5,z6]),(0,[z1,z8,z3,z4,z6,z1038])],[(0,[z1,z1039,z3,z4,z5,z6]),(0,[z183,z37,z1,z8,z3,z5]),(0,[z8,z3,z4,z5,z169,z1034]),(0,[z1,z8,z3,z349,z482,z6])],[(0,[z0,z27,z3,z4,z5,z33]),(0,[z11,z3,z106,z4,z5,z6])],[(0,[z1040,z1,z3,z4,z5,z6]),(0,[z18,z288,z56,z4,z5,z6])],[(0,[z0,z276,z1,z3,z5,z6]),(0,[z1,z288,z3,z4,z173,z6]),(0,[z1,z8,z3,z4,z749,z6])],[(0,[z1,z8,z3,z4,z6,z1041]),(0,[z1,z8,z3,z4,z5,z800]),(0,[z1,z8,z3,z4,z1042,z6])],[(0,[z1,z1043,z3,z4,z5,z6]),(0,[z1,z1044,z3,z4,z5,z6]),(0,[z98,z1,z8,z3,z349,z5]),(0,[z1,z1045,z3,z4,z5,z6])]],
   [[(0,[z1,z3,z4,z111,z22,z367])],[(0,[z121,z0,z1,z4,z5,z20]),(0,[z19,z1,z477,z3,z5,z6]),(0,[z21,z1,z3,z4,z387,z6]),(0,[z208,z1,z3,z4,z6,z190]),(0,[z1,z8,z4,z171,z59,z6])],[(0,[z165,z1,z411,z4,z5,z6]),(0,[z1,z8,z3,z4,z1046,z6]),(0,[z1,z1047,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z812,z6]),(0,[z1,z8,z3,z1048,z5,z6]),(0,[z1,z409,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z6,z1049])],[(0,[z1,z3,z4,z65,z6,z367]),(0,[z1,z1050,z158,z3,z4,z6])],[(0,[z1,z8,z3,z4,z1051,z6]),(0,[z1,z3,z4,z5,z6,z1052]),(0,[z42,z8,z3,z5,z6,z192])],[(0,[z19,z1,z3,z232,z5,z6]),(0,[z1,z8,z3,z4,z1053,z6]),(0,[z18,z8,z417,z4,z5,z6])],[],[(0,[z1,z8,z3,z4,z1054,z6]),(0,[z1,z8,z3,z299,z173,z6]),(0,[z1,z3,z4,z248,z65,z6])],[(0,[z1,z3,z4,z862,z5,z6]),(0,[z1,z158,z3,z4,z5,z6]),(0,[z1,z8,z4,z59,z6,z366])],[(0,[z19,z1,z3,z4,z591,z6]),(0,[z1,z3,z1055,z4,z5,z6]),(0,[z1,z492,z3,z4,z6,z28]),(0,[z8,z3,z4,z65,z923,z6]),(0,[z98,z1,z8,z3,z65,z78])],[(0,[z1,z8,z3,z1056,z5,z6])],[(0,[z1,z8,z5,z6,z170,z517]),(0,[z121,z1,z383,z4,z5,z20]),(0,[z1057,z8,z3,z4,z5,z6]),(1,[z1,z8,z3,z875,z6])],[(0,[z1,z8,z3,z1058,z4,z6]),(0,[z191,z1,z8,z4,z59,z6]),(0,[z1,z3,z4,z65,z928,z6]),(0,[z1,z3,z4,z1059,z5,z6])],[(0,[z472,z1,z3,z4,z81,z6]),(0,[z174,z1,z8,z4,z5,z6]),(0,[z1,z8,z3,z4,z1060,z6]),(0,[z1061,z8,z3,z4,z5,z6]),(0,[z1062,z1,z3,z4,z5,z6]),(0,[z1063,z1,z3,z4,z5,z6])],[(0,[z64,z477,z8,z3,z60,z6]),(0,[z1,z8,z3,z4,z1064,z6]),(0,[z1065,z1,z3,z4,z5,z6]),(0,[z1,z1066,z3,z4,z5,z6])],[(0,[z18,z8,z56,z4,z5,z6]),(0,[z64,z8,z3,z4,z60,z6]),(0,[z66,z67,z3,z4,z5,z169]),(0,[z1,z8,z3,z4,z5,z1067]),(0,[z935,z1,z3,z4,z5,z6])]],
   [[(0,[z0,z289,z3,z4,z65,z6]),(0,[z1,z211,z3,z4,z59,z6]),(0,[z1,z3,z4,z5,z1068,z6]),(0,[z121,z1,z8,z349,z5,z20])],[(0,[z19,z1,z3,z4,z521,z5]),(0,[z19,z7,z3,z4,z81,z6]),(0,[z19,z3,z47,z4,z5,z6]),(0,[z1069,z1,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z824])],[(0,[z1,z8,z3,z4,z5,z1070]),(0,[z1,z8,z1071,z4,z5,z6]),(0,[z8,z3,z720,z4,z5,z6]),(0,[z1,z8,z3,z4,z1072,z6]),(0,[z1,z855,z3,z4,z5,z6]),(0,[z1,z1073,z8,z3,z4,z6])],[(0,[z0,z1,z3,z4,z867,z6]),(0,[z446,z1,z3,z4,z55,z6])],[(0,[z0,z1,z3,z4,z292,z6]),(0,[z1,z3,z4,z84,z6,z63]),(0,[z1,z383,z3,z4,z59,z6]),(0,[z1,z8,z178,z4,z5,z800])],[(0,[z1,z3,z1074,z4,z5,z6]),(0,[z1,z8,z3,z4,z1075,z6])],[(0,[z1,z8,z3,z4,z1076,z6]),(0,[z203,z1,z8,z3,z4,z6]),(0,[z1,z3,z4,z65,z387,z6]),(0,[z1,z8,z3,z4,z1077,z6])],[(0,[z1,z8,z3,z1078,z5,z6])],[(0,[z250,z1,z3,z503,z5,z6]),(0,[z1,z29,z8,z3,z73,z6]),(0,[z1,z3,z4,z59,z869,z6]),(0,[z225,z8,z3,z349,z5,z6]),(0,[z1,z8,z178,z4,z5,z32])],[(0,[z0,z37,z3,z4,z116,z6])],[(0,[z1,z8,z3,z6,z190,z170]),(0,[z1079,z1,z8,z3,z4,z6])],[(0,[z0,z1,z3,z4,z878,z6]),(0,[z1,z3,z4,z1080,z5,z6]),(0,[z19,z1,z3,z4,z482,z6]),(0,[z1,z8,z3,z4,z6,z1081]),(0,[z1,z409,z3,z4,z317,z6])],[(0,[z1,z8,z3,z4,z859,z6]),(0,[z1,z3,z4,z5,z62,z28]),(0,[z1,z8,z3,z221,z5,z6]),(0,[z1,z8,z3,z1082,z5,z6])],[(0,[z1,z160,z3,z4,z5,z645]),(0,[z1,z8,z263,z4,z65,z6])],[(0,[z1,z3,z4,z5,z6,z103])],[(0,[z0,z363,z3,z4,z5,z6]),(0,[z98,z19,z1,z3,z5,z78]),(0,[z1083,z8,z3,z4,z5,z6]),(0,[z1084,z1,z3,z4,z5,z6])]],
   [[(0,[z27,z174,z8,z4,z5,z33]),(0,[z1,z8,z3,z4,z1085,z6]),(0,[z1,z1086,z3,z4,z5,z6])],[(0,[z326,z1,z8,z3,z4,z459])],[(0,[z0,z1,z3,z4,z59,z107]),(0,[z19,z225,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z1087,z6]),(0,[z1,z182,z3,z4,z59,z6]),(0,[z1088,z1,z8,z3,z4,z59])],[(0,[z0,z1,z3,z4,z888,z6]),(0,[z1,z1089,z3,z4,z5,z6])],[(0,[z0,z1,z3,z4,z5,z892]),(0,[z0,z3,z4,z629,z5,z6]),(0,[z1,z76,z127,z4,z59,z6]),(0,[z1,z1090,z3,z4,z5,z6])],[(0,[z341,z8,z3,z4,z60,z6]),(0,[z24,z1,z3,z14,z5,z6]),(0,[z1,z1091,z3,z4,z5,z6])],[(0,[z1,z8,z1092,z4,z5,z6]),(0,[z1,z75,z3,z177,z5,z6])],[(0,[z1,z288,z3,z299,z5,z6]),(0,[z1,z67,z3,z4,z5,z28]),(0,[z1,z8,z3,z5,z6,z1093])],[(0,[z1,z8,z3,z4,z1094,z6]),(0,[z183,z19,z1,z3,z4,z5])],[(0,[z0,z1,z3,z4,z5,z903]),(0,[z1,z3,z4,z5,z1095,z6]),(0,[z19,z1,z3,z4,z116,z6]),(0,[z1,z1096,z3,z4,z5,z6]),(0,[z42,z8,z3,z106,z65,z6]),(0,[z1,z8,z4,z6,z190,z517]),(0,[z1,z8,z389,z4,z59,z6])],[],[(0,[z0,z1,z3,z96,z80,z6])],[(0,[z19,z1,z3,z185,z5,z6]),(0,[z1,z8,z3,z4,z1097,z6]),(0,[z1,z8,z3,z4,z1098,z6])],[(0,[z1,z1099,z3,z4,z5,z6]),(0,[z1100,z1,z8,z4,z5,z6])],[(0,[z1101,z1,z3,z4,z5,z6]),(0,[z37,z8,z3,z850,z5,z6]),(0,[z376,z8,z3,z4,z60,z6]),(0,[z1,z8,z3,z4,z1102,z6]),(0,[z24,z1,z492,z3,z14,z6]),(0,[z384,z1,z29,z8,z3,z6])],[(0,[z24,z1,z3,z390,z5,z6]),(0,[z1,z8,z3,z4,z1103,z6]),(0,[z19,z1,z3,z321,z5,z6]),(0,[z1,z97,z3,z4,z5,z6]),(0,[z1,z3,z4,z59,z994,z6]),(0,[z1104,z1,z3,z4,z5,z6])]],
   [[(0,[z1,z8,z3,z850,z5,z6]),(0,[z1,z1105,z3,z4,z5,z6])],[(0,[z1,z8,z3,z5,z1106,z6]),(0,[z1,z8,z3,z4,z1107,z6]),(0,[z1,z76,z127,z4,z65,z6])],[(0,[z19,z1,z3,z4,z55,z6]),(0,[z1,z8,z3,z4,z1108,z6])],[(0,[z1,z8,z1109,z4,z5,z6]),(0,[z1,z1110,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z521,z59]),(0,[z1,z1111,z3,z4,z5,z6])],[(0,[z0,z18,z56,z4,z5,z6]),(0,[z1,z802,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z895,z6]),(0,[z18,z8,z56,z232,z5,z6])],[(0,[z1,z8,z3,z4,z6,z63]),(0,[z1,z3,z4,z6,z63,z367]),(0,[z951,z1,z3,z4,z65,z6])],[(0,[z19,z1,z3,z4,z124,z6]),(0,[z1112,z1,z8,z3,z4,z6]),(0,[z1,z3,z1113,z4,z5,z6]),(0,[z1,z1114,z3,z4,z5,z6])],[(0,[z136,z19,z3,z4,z5,z6]),(0,[z1,z8,z3,z1115,z5,z6]),(0,[z1,z3,z4,z1116,z5,z6])],[(0,[z1,z92,z3,z4,z59,z6]),(0,[z289,z8,z3,z4,z93,z6])],[(0,[z19,z1,z3,z4,z757,z6])],[(0,[z0,z1,z3,z4,z296,z6]),(0,[z0,z79,z3,z4,z5,z36]),(0,[z1,z8,z3,z299,z5,z6]),(0,[z1,z160,z3,z4,z59,z48])],[(0,[z1,z8,z3,z4,z1117,z6]),(0,[z1,z8,z3,z4,z111,z776])],[(0,[z0,z19,z3,z4,z5,z6]),(0,[z461,z1,z2,z4,z5,z6]),(0,[z1,z8,z3,z4,z1103,z107]),(0,[z1118,z1,z3,z4,z5,z6]),(0,[z42,z211,z3,z106,z5,z6]),(0,[z1,z8,z3,z4,z6,z1119])],[(0,[z0,z3,z685,z4,z5,z6]),(0,[z1,z8,z3,z4,z1120,z6]),(0,[z1,z3,z4,z248,z59,z6]),(0,[z27,z8,z3,z4,z5,z1034]),(0,[z1,z8,z3,z4,z1121,z6]),(0,[z1,z101,z3,z4,z804,z6]),(0,[z1,z8,z164,z4,z65,z6])],[(0,[z0,z1,z3,z249,z4,z6]),(0,[z1,z3,z4,z1122,z5,z6]),(0,[z1,z8,z4,z1123,z5,z6]),(0,[z1,z76,z777,z4,z5,z6]),(0,[z1,z8,z3,z349,z65,z6])],[(0,[z27,z203,z8,z3,z4,z33]),(0,[z1,z8,z3,z4,z1124,z6]),(0,[z98,z1,z8,z3,z59,z78]),(0,[z1,z8,z3,z86,z5,z117])]],
   [[(0,[z0,z1,z3,z1024,z4,z6]),(0,[z8,z802,z3,z4,z5,z6])],[(0,[z1,z8,z3,z4,z5,z1125]),(1,[z1,z3,z4,z804,z6]),(0,[z183,z1,z8,z3,z86,z5]),(0,[z8,z3,z4,z59,z934,z6])],[(0,[z0,z1,z3,z4,z65,z36]),(0,[z0,z37,z3,z4,z59,z6]),(0,[z1,z8,z3,z4,z1126,z6]),(0,[z1,z8,z3,z4,z5,z1127]),(0,[z1,z8,z3,z4,z1128,z6])],[(0,[z19,z1,z3,z4,z5,z36]),(0,[z174,z276,z1,z8,z5,z6])],[(0,[z51,z1,z3,z4,z253,z6]),(0,[z0,z509,z3,z4,z5,z6]),(0,[z1,z1129,z8,z3,z4,z6]),(0,[z1,z8,z3,z4,z1130,z6]),(0,[z1,z3,z234,z14,z5,z6]),(0,[z1,z8,z3,z86,z514,z117])],[(0,[z1131,z1,z8,z3,z4,z5]),(0,[z1,z8,z3,z4,z1132,z6]),(0,[z1,z92,z3,z4,z65,z6]),(0,[z687,z1,z3,z14,z5,z6]),(0,[z1133,z8,z3,z4,z5,z6])],[(0,[z19,z1,z3,z4,z53,z6]),(0,[z1,z8,z3,z4,z141,z6])],[(0,[z1,z1134,z8,z3,z5,z6]),(0,[z1,z8,z3,z4,z6,z1135]),(0,[z1,z3,z82,z5,z498,z6]),(1,[z1,z777,z4,z5,z6]),(0,[z21,z1,z588,z3,z4,z6]),(0,[z1,z160,z3,z4,z65,z48]),(0,[z1,z8,z672,z4,z65,z6])],[(0,[z0,z1,z3,z4,z433,z6]),(0,[z136,z8,z3,z156,z5,z6]),(0,[z1,z8,z4,z65,z489,z6]),(0,[z1,z235,z8,z3,z242,z6])],[(0,[z0,z19,z3,z4,z5,z107]),(0,[z1,z3,z4,z5,z48,z412]),(0,[z1,z8,z3,z4,z5,z1136]),(1,[z8,z3,z4,z769,z6]),(0,[z1,z8,z3,z1137,z5,z6]),(0,[z183,z1,z1138,z3,z4,z5])],[(0,[z550,z1,z445,z4,z5,z6]),(0,[z1,z404,z3,z4,z425,z6]),(0,[z1,z8,z3,z134,z80,z6])],[(0,[z0,z512,z3,z4,z5,z6]),(0,[z0,z1,z734,z3,z4,z6]),(0,[z1139,z1,z8,z3,z5,z6])],[(0,[z1,z76,z15,z4,z5,z6]),(0,[z183,z1,z8,z3,z4,z65])],[(0,[z203,z1,z3,z4,z6,z103])],[(0,[z1,z8,z3,z4,z5,z1140]),(0,[z155,z1,z8,z521,z156,z5]),(0,[z465,z1,z8,z4,z59,z6])],[(0,[z0,z37,z3,z4,z65,z6]),(0,[z1,z3,z4,z81,z6,z28]),(0,[z64,z277,z8,z3,z4,z6]),(0,[z418,z1,z3,z14,z5,z6]),(0,[z1,z8,z3,z96,z439,z6])]],
   [[(0,[z0,z1,z3,z4,z6,z190]),(0,[z786,z1,z8,z3,z4,z6]),(0,[z1141,z1,z3,z4,z5,z6])],[(0,[z320,z1,z3,z82,z5,z6]),(0,[z8,z3,z4,z5,z1034,z33])],[(0,[z1,z160,z3,z4,z5,z456]),(0,[z1,z3,z4,z5,z1142,z6]),(0,[z1,z8,z3,z4,z5,z776])],[(0,[z46,z19,z3,z4,z5,z6]),(0,[z19,z1,z3,z4,z799,z6]),(0,[z19,z3,z4,z5,z6,z267]),(0,[z1,z8,z3,z4,z173,z6]),(0,[z37,z8,z3,z249,z12,z6]),(0,[z8,z3,z4,z68,z59,z6]),(0,[z1,z719,z3,z4,z5,z6]),(0,[z121,z1,z8,z4,z5,z800]),(0,[z1143,z1,z3,z4,z5,z6])],[(0,[z0,z3,z4,z68,z5,z6]),(0,[z1,z101,z3,z4,z425,z6])],[(0,[z19,z1,z492,z3,z4,z6]),(0,[z1,z8,z3,z4,z1144,z6]),(0,[z1,z8,z3,z4,z1145,z6])],[(0,[z0,z195,z3,z4,z93,z6]),(0,[z0,z1,z3,z349,z5,z6]),(0,[z0,z79,z3,z4,z65,z6]),(0,[z37,z483,z8,z3,z5,z6]),(0,[z1,z8,z3,z82,z65,z6])],[(0,[z0,z1,z968,z4,z5,z6]),(0,[z1,z3,z4,z498,z59,z6]),(0,[z1,z8,z3,z4,z1146,z6])],[(0,[z1147,z1,z8,z3,z5,z6])],[(0,[z1,z8,z3,z4,z5,z1034]),(0,[z1,z8,z3,z5,z117,z783]),(0,[z1,z8,z3,z4,z776,z140])],[(0,[z151,z1,z3,z4,z5,z36]),(0,[z1,z8,z1148,z4,z5,z6]),(0,[z1,z8,z3,z4,z1149,z6]),(0,[z1,z3,z4,z5,z48,z824]),(0,[z1150,z1,z8,z3,z4,z6])],[(0,[z660,z19,z3,z4,z5,z6]),(0,[z102,z8,z26,z4,z433,z6]),(0,[z21,z1,z3,z4,z498,z6]),(0,[z208,z1,z3,z4,z5,z48]),(0,[z1,z8,z592,z4,z59,z6])],[(0,[z0,z376,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z1151,z6]),(0,[z1,z1152,z3,z4,z5,z6]),(0,[z136,z8,z3,z13,z5,z6]),(0,[z207,z1,z8,z4,z749,z6])],[(0,[z786,z1,z8,z3,z4,z107]),(0,[z19,z1,z3,z4,z711,z6]),(0,[z1,z8,z3,z4,z1153,z6])],[(0,[z1,z1154,z8,z3,z4,z6])],[(0,[z19,z1,z3,z4,z65,z6]),(0,[z1,z3,z4,z5,z1155,z6]),(0,[z0,z66,z3,z4,z5,z169]),(0,[z42,z8,z3,z106,z59,z6]),(0,[z1,z8,z3,z4,z6,z1156]),(0,[z1157,z1,z3,z4,z5,z6])]],
   [[(0,[z0,z3,z4,z5,z6,z123]),(0,[z1,z3,z4,z5,z1158,z6]),(0,[z8,z3,z4,z68,z65,z6]),(0,[z1,z8,z3,z4,z1159,z6]),(0,[z1,z8,z3,z1160,z4,z6])],[(0,[z1,z8,z3,z4,z222,z6]),(0,[z1,z8,z3,z96,z875,z6])],[(0,[z0,z1,z3,z4,z188,z6]),(0,[z1,z8,z3,z962,z5,z6]),(0,[z18,z8,z720,z4,z5,z6]),(0,[z1,z8,z3,z4,z1161,z6]),(0,[z1,z8,z3,z4,z1162,z6])],[(0,[z11,z1,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z1163]),(0,[z0,z619,z3,z4,z5,z6]),(0,[z1,z8,z3,z80,z292,z6]),(0,[z155,z1,z8,z768,z5,z6]),(0,[z1,z8,z13,z768,z5,z6])],[(0,[z0,z137,z3,z4,z5,z6]),(0,[z1,z75,z3,z862,z5,z6]),(0,[z1164,z1,z3,z4,z5,z6])],[(0,[z1,z8,z3,z4,z1165,z6]),(0,[z18,z8,z56,z4,z124,z6]),(0,[z1166,z1,z8,z4,z5,z6]),(0,[z64,z8,z3,z4,z444,z6]),(0,[z136,z8,z3,z4,z104,z6])],[(0,[z19,z1,z3,z4,z819,z6]),(0,[z1,z8,z3,z4,z1167,z6])],[(0,[z102,z19,z26,z4,z5,z6]),(0,[z1168,z1,z3,z4,z5,z6]),(0,[z1,z3,z4,z5,z6,z1169])],[(0,[z1,z8,z3,z4,z6,z1170]),(0,[z1,z8,z3,z4,z5,z1171]),(0,[z1,z3,z4,z5,z6,z1172])],[(0,[z0,z147,z3,z4,z5,z6]),(0,[z27,z3,z4,z5,z103,z33]),(0,[z1,z101,z3,z4,z84,z6])],[(0,[z1173,z1,z3,z4,z5,z6])],[(0,[z1,z8,z3,z4,z1174,z6]),(0,[z449,z8,z3,z4,z470,z6])],[(0,[z1,z67,z3,z4,z5,z6]),(0,[z1,z1175,z8,z3,z4,z6]),(0,[z66,z8,z3,z4,z5,z169])],[(0,[z0,z205,z3,z4,z5,z6]),(0,[z136,z3,z177,z4,z5,z6]),(0,[z155,z1,z182,z156,z5,z6])],[(0,[z0,z1,z3,z82,z5,z6]),(0,[z1,z3,z10,z4,z173,z6]),(0,[z135,z1,z8,z156,z5,z6]),(0,[z1,z8,z4,z65,z35,z6])],[(0,[z21,z1,z3,z4,z6,z63])]],
   [[(0,[z0,z3,z4,z194,z5,z6]),(0,[z1,z445,z128,z4,z5,z6]),(0,[z1,z3,z4,z194,z65,z6]),(0,[z1,z3,z4,z65,z498,z6]),(0,[z27,z8,z3,z4,z65,z33])],[(0,[z1,z8,z3,z1176,z5,z6]),(0,[z165,z1,z128,z221,z5,z6]),(0,[z1,z8,z3,z1032,z65,z6])],[(0,[z1,z3,z4,z84,z5,z107]),(0,[z207,z19,z1,z4,z59,z6]),(0,[z1,z8,z3,z887,z5,z6]),(0,[z1,z3,z4,z5,z6,z1177])],[(0,[z0,z1,z3,z4,z1003,z6]),(0,[z319,z1,z3,z4,z215,z6]),(0,[z0,z37,z3,z80,z5,z6]),(0,[z0,z3,z184,z4,z5,z6]),(0,[z1,z288,z3,z4,z5,z6]),(0,[z1,z1178,z3,z4,z5,z6]),(0,[z195,z8,z3,z272,z4,z6]),(0,[z1,z8,z3,z4,z1179,z6])],[(0,[z19,z3,z4,z5,z354,z6]),(0,[z1,z3,z777,z4,z5,z6]),(0,[z1,z409,z3,z4,z59,z6]),(0,[z1,z8,z197,z13,z5,z6]),(0,[z1,z8,z3,z349,z59,z6]),(0,[z1180,z1,z3,z4,z5,z6])],[(0,[z0,z3,z4,z5,z6,z192]),(0,[z1,z3,z4,z1181,z5,z6])],[],[(0,[z1,z3,z4,z59,z6,z103]),(0,[z1,z223,z8,z3,z30,z6]),(0,[z1,z8,z3,z684,z30,z6])],[(0,[z0,z1,z3,z4,z59,z36]),(0,[z1,z8,z3,z232,z173,z6]),(0,[z1,z1182,z3,z4,z194,z6]),(0,[z1,z8,z1183,z4,z5,z6])],[(0,[z1,z8,z3,z4,z992,z6])],[(0,[z1,z8,z1184,z4,z5,z6])],[(0,[z19,z1,z3,z4,z111,z22]),(0,[z8,z3,z106,z344,z5,z6]),(0,[z1,z8,z3,z4,z1185,z6]),(0,[z1,z293,z8,z3,z4,z6]),(0,[z1186,z1,z3,z4,z5,z6])],[(0,[z1,z8,z3,z4,z1187,z6])],[(0,[z605,z19,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z6,z1188]),(0,[z1,z8,z3,z4,z470,z6]),(0,[z1,z8,z3,z4,z1189,z6])],[(0,[z1,z76,z592,z4,z5,z6]),(0,[z69,z1,z3,z4,z5,z824])],[(0,[z1,z293,z3,z4,z248,z6]),(0,[z1,z8,z3,z5,z6,z170]),(0,[z1,z1050,z8,z3,z4,z6])]],
   [[(0,[z1,z75,z3,z193,z5,z6]),(0,[z1,z8,z3,z4,z1190,z6]),(0,[z1,z1191,z8,z3,z4,z6])],[(0,[z1,z8,z3,z4,z5,z745]),(0,[z1,z8,z100,z4,z59,z6]),(0,[z1,z409,z3,z4,z65,z6]),(0,[z1,z3,z4,z1192,z5,z6])],[(0,[z0,z1,z3,z4,z104,z6]),(0,[z19,z1,z3,z4,z766,z6]),(0,[z1,z1193,z3,z4,z5,z6])],[(0,[z69,z1,z3,z4,z63,z28])],[(0,[z0,z37,z3,z4,z292,z6]),(0,[z1,z8,z3,z4,z5,z1194]),(0,[z1195,z1,z8,z3,z4,z5])],[(0,[z0,z3,z234,z4,z5,z6]),(0,[z19,z1,z293,z3,z4,z6])],[(0,[z1,z3,z4,z14,z5,z107]),(0,[z1,z8,z3,z4,z6,z1027]),(0,[z1,z8,z3,z1196,z5,z6]),(0,[z8,z3,z4,z5,z6,z1197]),(0,[z1,z8,z3,z4,z6,z1198])],[(0,[z1,z8,z3,z4,z1199,z6]),(0,[z1,z8,z3,z4,z1200,z6]),(0,[z1,z158,z3,z4,z65,z6])],[(0,[z1,z3,z25,z4,z5,z6]),(0,[z1,z8,z3,z4,z1201,z6]),(0,[z21,z1,z491,z3,z4,z6])],[(0,[z472,z1,z3,z4,z5,z62]),(0,[z1,z176,z3,z4,z175,z6])],[(0,[z0,z1,z3,z4,z81,z6]),(0,[z37,z8,z3,z12,z5,z6]),(0,[z1,z8,z3,z4,z1202,z6])],[(0,[z0,z1,z3,z4,z87,z6]),(0,[z0,z689,z3,z4,z5,z6]),(0,[z1,z1182,z8,z3,z4,z6]),(0,[z1,z3,z4,z65,z6,z103])],[(0,[z0,z79,z3,z4,z59,z6]),(0,[z1203,z1,z8,z4,z5,z6]),(0,[z1,z8,z3,z82,z59,z6]),(0,[z174,z1,z8,z4,z65,z6]),(0,[z1204,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z1205,z6]),(0,[z1,z8,z3,z1206,z5,z6]),(0,[z1,z8,z3,z4,z5,z783])],[(0,[z1,z8,z3,z4,z1019,z6]),(0,[z1,z8,z3,z1207,z5,z6])],[(0,[z0,z19,z3,z4,z55,z6]),(0,[z1,z3,z724,z4,z5,z6]),(0,[z9,z1,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z1208,z6]),(0,[z1,z8,z4,z5,z6,z517]),(0,[z18,z8,z56,z4,z65,z6]),(0,[z1,z8,z3,z4,z1209,z6]),(0,[z1,z8,z4,z5,z749,z6]),(0,[z289,z8,z3,z4,z352,z6]),(0,[z1,z8,z3,z80,z875,z6])],[(0,[z1,z8,z762,z4,z5,z6]),(0,[z1,z8,z3,z4,z546,z22])]],
   [[(0,[z1,z3,z4,z390,z5,z107]),(0,[z1,z8,z3,z4,z5,z764]),(0,[z1,z8,z3,z4,z1022,z6]),(0,[z1,z8,z3,z4,z1210,z6]),(0,[z306,z1,z8,z3,z4,z519])],[(0,[z355,z1,z411,z4,z5,z6]),(0,[z1,z8,z1211,z4,z5,z6]),(0,[z1,z1212,z8,z3,z4,z6]),(0,[z1,z101,z3,z4,z6,z367])],[(0,[z1,z3,z4,z5,z1213,z6]),(0,[z1,z8,z3,z1214,z5,z6]),(0,[z1,z8,z178,z4,z131,z32]),(0,[z1,z8,z3,z4,z1215,z6])],[(0,[z1,z8,z3,z4,z971,z6])],[(0,[z1,z8,z3,z4,z1216,z6]),(0,[z21,z1,z3,z4,z172,z6])],[(0,[z19,z1,z3,z4,z59,z6]),(0,[z1,z1217,z3,z4,z5,z6]),(0,[z27,z8,z3,z5,z170,z33]),(0,[z1,z8,z3,z321,z141,z6]),(0,[z1,z8,z3,z4,z1218,z6])],[(0,[z1,z8,z3,z862,z5,z6]),(0,[z1,z1219,z3,z4,z5,z6])],[(0,[z19,z1,z3,z4,z872,z6]),(0,[z860,z1,z8,z3,z4,z6]),(0,[z1,z8,z178,z4,z65,z32])],[(0,[z1,z3,z10,z299,z5,z6]),(0,[z1,z288,z3,z232,z5,z6]),(0,[z1,z8,z3,z5,z6,z1220]),(0,[z1,z383,z3,z349,z5,z6])],[(0,[z21,z1,z3,z4,z215,z6]),(0,[z1,z8,z4,z651,z59,z6])],[(0,[z1,z8,z440,z4,z59,z6])],[(0,[z64,z320,z3,z4,z60,z6]),(0,[z64,z1,z477,z8,z3,z6]),(0,[z1,z8,z4,z626,z59,z6]),(0,[z165,z1,z128,z4,z141,z6]),(0,[z1221,z8,z3,z4,z5,z6])],[(0,[z0,z295,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z1222,z6]),(0,[z19,z1,z3,z4,z806,z6]),(0,[z1,z8,z3,z4,z1223,z6])],[(0,[z19,z1,z3,z4,z131,z6]),(0,[z384,z8,z3,z4,z60,z6]),(0,[z1,z8,z3,z4,z6,z1224]),(0,[z1,z1225,z3,z4,z5,z6])],[(0,[z0,z42,z3,z106,z5,z6]),(0,[z1,z160,z3,z4,z5,z36]),(0,[z1,z8,z3,z4,z1037,z6]),(0,[z208,z174,z1,z4,z5,z6])],[(0,[z0,z19,z3,z4,z5,z36]),(0,[z1,z8,z3,z1226,z5,z6])]],
   [[(0,[z1,z8,z3,z4,z953,z6]),(0,[z1,z3,z4,z81,z387,z6]),(0,[z1,z8,z3,z4,z1227,z6]),(0,[z1,z8,z3,z80,z451,z6]),(0,[z1,z8,z178,z4,z244,z32])],[(0,[z0,z1,z3,z1056,z5,z6]),(0,[z1,z8,z3,z4,z1228,z6]),(0,[z1,z8,z3,z4,z1229,z6]),(0,[z1,z8,z3,z4,z1230,z6]),(0,[z1,z8,z368,z4,z59,z6])],[(0,[z174,z19,z1,z4,z5,z6]),(0,[z1,z3,z4,z804,z172,z6]),(0,[z1,z3,z4,z5,z6,z824])],[(0,[z19,z3,z4,z627,z5,z6]),(0,[z1,z8,z579,z4,z65,z6]),(0,[z449,z595,z3,z4,z5,z6])],[(0,[z19,z7,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z795]),(0,[z1,z8,z3,z796,z5,z6]),(0,[z1,z75,z3,z4,z5,z107]),(0,[z1,z8,z4,z5,z6,z1231]),(0,[z1,z8,z1232,z4,z5,z6]),(0,[z1,z101,z3,z4,z387,z6]),(0,[z24,z1,z3,z14,z65,z6]),(0,[z1233,z8,z3,z4,z5,z6])],[(0,[z1,z8,z3,z473,z80,z6]),(0,[z1,z8,z3,z5,z6,z1234]),(0,[z1,z75,z3,z177,z65,z6]),(0,[z1,z1235,z3,z4,z5,z6])],[(0,[z1,z3,z4,z194,z59,z6]),(0,[z27,z8,z3,z4,z59,z33]),(0,[z1088,z1,z8,z3,z4,z5])],[(0,[z763,z8,z3,z4,z5,z6]),(0,[z1,z3,z862,z14,z5,z6]),(0,[z1,z8,z3,z4,z1236,z6])],[(0,[z330,z1,z8,z156,z5,z6])],[(0,[z0,z1,z3,z4,z5,z1070]),(0,[z8,z3,z4,z1237,z5,z6]),(0,[z1,z8,z3,z852,z5,z6]),(0,[z1168,z225,z3,z4,z5,z6])],[(0,[z19,z1,z3,z4,z167,z6]),(0,[z1,z8,z257,z13,z5,z6]),(0,[z1238,z1,z3,z4,z5,z6])],[(0,[z203,z19,z1,z3,z4,z6]),(0,[z19,z1,z3,z4,z244,z6])],[(0,[z195,z19,z3,z4,z93,z6]),(0,[z1,z8,z3,z1239,z5,z6]),(0,[z1,z595,z3,z4,z470,z6]),(1,[z1,z8,z3,z5,z783])],[(0,[z1,z3,z4,z5,z6,z1240]),(0,[z1,z8,z4,z6,z828,z517]),(0,[z1,z595,z3,z4,z482,z6])],[(0,[z1,z8,z3,z4,z1241,z6]),(0,[z183,z1,z8,z3,z5,z78]),(0,[z1,z97,z3,z4,z65,z6]),(0,[z1,z1242,z3,z4,z5,z6])],[(0,[z0,z1,z178,z4,z5,z32]),(0,[z1,z1243,z3,z4,z5,z6]),(0,[z37,z8,z3,z312,z5,z6]),(0,[z1,z8,z3,z4,z1244,z6]),(0,[z1,z160,z3,z4,z5,z340]),(1,[z1,z3,z4,z5,z824]),(0,[z449,z8,z3,z4,z482,z6])]],
   [[(0,[z1245,z1,z8,z4,z5,z6]),(0,[z1,z8,z3,z134,z401,z6])],[(0,[z1246,z1,z8,z3,z4,z6]),(0,[z1,z1247,z3,z4,z5,z6]),(0,[z1,z8,z3,z96,z392,z6]),(0,[z121,z1,z8,z389,z4,z5])],[(0,[z1,z8,z3,z4,z1248,z6]),(0,[z121,z449,z8,z4,z5,z20]),(1,[z1,z8,z3,z4,z776])],[(0,[z0,z37,z29,z3,z5,z6]),(0,[z1,z3,z128,z4,z5,z107]),(0,[z0,z802,z3,z4,z5,z6]),(0,[z0,z1,z3,z221,z5,z6]),(0,[z1,z8,z3,z4,z1249,z6]),(0,[z1,z8,z3,z96,z488,z6]),(0,[z8,z3,z4,z5,z6,z1034]),(0,[z1250,z1,z8,z3,z4,z6])],[(0,[z1,z8,z3,z4,z438,z6]),(0,[z1,z76,z127,z4,z188,z6])],[(0,[z195,z92,z3,z4,z93,z6]),(0,[z1,z595,z3,z4,z5,z6]),(0,[z136,z160,z3,z4,z5,z6])],[(1,[z8,z3,z850,z5,z6]),(0,[z1,z8,z3,z4,z1251,z6])],[(0,[z1,z3,z4,z84,z55,z6]),(0,[z449,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z521,z5]),(0,[z1252,z449,z3,z4,z5,z6])],[(0,[z1,z8,z4,z65,z279,z6])],[(0,[z1,z1253,z8,z3,z5,z6])],[(0,[z8,z3,z1254,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z793])],[(0,[z0,z19,z3,z4,z65,z6]),(0,[z1,z8,z3,z1255,z5,z6]),(0,[z1,z101,z3,z4,z498,z6]),(0,[z1,z1256,z8,z3,z4,z6]),(0,[z933,z1,z3,z4,z6,z611]),(0,[z1,z1257,z3,z4,z5,z6])],[(0,[z1,z1258,z3,z4,z5,z6])],[(0,[z208,z203,z1,z3,z4,z6]),(0,[z408,z1,z8,z4,z59,z6]),(0,[z1,z158,z3,z4,z59,z6]),(0,[z1259,z1,z8,z3,z5,z6])],[(0,[z1,z8,z3,z4,z1260,z6]),(0,[z1,z8,z3,z4,z1261,z5]),(0,[z1,z8,z3,z4,z1262,z6]),(0,[z1,z8,z3,z86,z65,z117])],[(0,[z0,z1,z3,z4,z1094,z6]),(0,[z1,z1263,z3,z4,z5,z6]),(0,[z1,z8,z4,z65,z59,z6]),(0,[z1,z3,z4,z5,z6,z1264]),(0,[z8,z3,z4,z5,z6,z1265])]],
   [[(0,[z19,z1,z3,z4,z842,z6]),(0,[z1,z3,z4,z387,z59,z6]),(0,[z449,z8,z3,z185,z5,z6])],[(0,[z1,z8,z3,z4,z482,z6])],[(0,[z1,z8,z3,z4,z998,z6]),(0,[z8,z3,z4,z93,z769,z6]),(0,[z174,z1,z8,z4,z59,z6])],[(0,[z1,z8,z3,z143,z392,z6])],[(0,[z336,z1,z3,z193,z5,z6]),(0,[z18,z8,z56,z4,z59,z6]),(0,[z1,z1266,z3,z4,z5,z6]),(0,[z1,z8,z3,z1267,z5,z6]),(0,[z1,z8,z3,z4,z5,z1268]),(0,[z1,z8,z3,z4,z5,z787]),(0,[z1,z8,z3,z4,z59,z1067]),(0,[z1,z3,z4,z5,z6,z1269])],[],[(0,[z0,z1,z3,z4,z1103,z6])],[(0,[z1270,z1,z3,z4,z5,z6]),(0,[z19,z3,z4,z5,z6,z16]),(0,[z208,z1,z3,z5,z6,z170]),(0,[z1,z8,z3,z4,z1271,z6])],[(0,[z1,z8,z3,z5,z736,z6]),(0,[z1,z8,z3,z5,z6,z1272]),(0,[z1,z477,z8,z3,z5,z6])],[(0,[z0,z250,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z5,z6]),(0,[z1,z288,z3,z4,z124,z6]),(0,[z1,z1273,z3,z4,z5,z6]),(0,[z153,z1,z3,z4,z382,z6]),(0,[z1,z8,z3,z185,z470,z6]),(0,[z1,z8,z3,z875,z30,z6])],[(0,[z0,z1,z1109,z4,z5,z6]),(0,[z18,z449,z8,z4,z5,z6]),(0,[z1,z97,z3,z4,z111,z22])],[(0,[z1,z8,z3,z4,z1274,z6]),(0,[z1,z477,z3,z5,z498,z6])],[(0,[z37,z8,z3,z390,z5,z6]),(0,[z0,z1,z3,z4,z6,z63]),(0,[z208,z1,z3,z4,z5,z28])],[(0,[z1,z8,z178,z4,z59,z32])],[(0,[z121,z1,z8,z4,z470,z20]),(0,[z1,z8,z3,z4,z514,z6])],[(0,[z1,z67,z3,z4,z5,z36]),(0,[z1,z880,z3,z4,z5,z6])]],
   [[(0,[z1,z101,z3,z4,z81,z6]),(0,[z1,z3,z4,z1275,z5,z6]),(0,[z1,z8,z3,z4,z1276,z6])],[(0,[z0,z1,z3,z299,z5,z6]),(0,[z1,z8,z3,z221,z59,z6]),(0,[z1,z8,z298,z4,z65,z6])],[(0,[z1,z3,z249,z4,z248,z6]),(0,[z1,z3,z4,z5,z6,z1277]),(0,[z1,z8,z1278,z4,z5,z6]),(0,[z1,z8,z3,z185,z5,z6]),(0,[z884,z8,z3,z4,z5,z6])],[(0,[z0,z1,z3,z4,z1103,z107]),(0,[z1,z8,z3,z299,z124,z6]),(0,[z37,z8,z3,z12,z116,z6])],[(0,[z0,z1,z164,z4,z65,z6]),(0,[z0,z442,z3,z4,z5,z6]),(0,[z19,z3,z4,z68,z5,z6]),(0,[z1,z8,z3,z4,z6,z1279])],[(0,[z0,z37,z3,z156,z5,z6]),(0,[z1,z8,z3,z1280,z5,z6])],[(0,[z0,z1,z3,z86,z5,z117]),(0,[z1,z8,z3,z4,z5,z107]),(0,[z23,z1,z3,z4,z5,z412]),(0,[z1281,z1,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z1282,z6]),(0,[z208,z1,z4,z5,z6,z517]),(0,[z225,z8,z3,z4,z470,z6])],[(0,[z19,z1,z3,z4,z292,z6]),(0,[z1,z8,z3,z4,z1283,z6]),(0,[z1,z1284,z3,z4,z5,z6])],[(0,[z1,z8,z3,z4,z1285,z6]),(0,[z1,z8,z3,z4,z1286,z6]),(0,[z1287,z8,z3,z4,z5,z6])],[(0,[z0,z1,z3,z4,z1126,z6]),(0,[z1288,z1,z3,z4,z5,z6]),(0,[z826,z1,z158,z3,z4,z6])],[(0,[z24,z1,z3,z14,z59,z6])],[(0,[z1,z8,z3,z4,z1289,z6]),(0,[z1,z492,z8,z3,z4,z6]),(0,[z1,z75,z3,z177,z59,z6])],[(0,[z19,z1,z3,z4,z973,z6]),(0,[z1,z8,z3,z4,z1290,z6]),(0,[z1,z8,z3,z4,z1291,z6]),(0,[z1,z3,z1292,z4,z5,z6]),(0,[z1252,z1,z3,z4,z5,z6])],[(0,[z0,z1,z3,z4,z141,z6]),(0,[z136,z3,z128,z4,z5,z6])],[(0,[z64,z8,z3,z4,z769,z6]),(0,[z1,z8,z3,z221,z65,z6])],[(0,[z225,z8,z3,z4,z5,z6]),(1,[z8,z3,z4,z5,z1034])]],
   [[(0,[z1,z8,z3,z4,z837,z6]),(0,[z196,z1,z8,z3,z4,z140])],[(0,[z1293,z1,z3,z4,z5,z6]),(0,[z42,z19,z3,z106,z5,z6]),(0,[z1,z8,z3,z4,z5,z1294]),(0,[z1,z8,z437,z4,z59,z6]),(0,[z1,z8,z3,z4,z1295,z6])],[(0,[z19,z1,z3,z4,z188,z6]),(0,[z11,z1,z3,z4,z65,z6]),(0,[z1,z8,z529,z4,z65,z6]),(0,[z1,z8,z3,z4,z317,z6]),(0,[z155,z1,z8,z156,z222,z6]),(0,[z1,z3,z4,z1296,z5,z6])],[(0,[z1,z8,z3,z4,z1297,z6]),(0,[z1,z8,z3,z1298,z5,z6]),(0,[z1299,z8,z3,z4,z5,z6])],[(0,[z1,z3,z10,z4,z5,z6]),(0,[z1,z3,z1300,z4,z5,z6]),(0,[z1,z8,z1301,z4,z5,z6]),(0,[z1,z97,z3,z4,z59,z6]),(0,[z1,z3,z4,z5,z6,z1302])],[(0,[z0,z1,z3,z4,z5,z1140]),(0,[z1,z8,z3,z4,z1303,z6])],[(0,[z1,z8,z3,z221,z167,z6]),(0,[z1,z1138,z3,z4,z5,z6])],[(0,[z1,z8,z3,z1304,z5,z6]),(0,[z250,z136,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z65,z1171])],[(0,[z336,z1,z3,z4,z5,z107]),(0,[z64,z3,z4,z498,z60,z6])],[(0,[z0,z37,z3,z13,z5,z6]),(0,[z1,z8,z395,z4,z59,z6]),(0,[z1,z8,z3,z4,z1305,z6])],[(0,[z319,z1,z3,z4,z5,z107]),(0,[z0,z1,z3,z4,z173,z6]),(0,[z1,z1306,z8,z3,z4,z6])],[(0,[z66,z8,z3,z4,z65,z169]),(0,[z1,z67,z3,z4,z65,z6])],[],[(0,[z0,z174,z1,z4,z5,z6]),(0,[z1,z8,z3,z4,z1307,z6])],[(0,[z461,z1,z3,z4,z5,z107]),(0,[z1,z8,z411,z4,z59,z6]),(0,[z19,z1,z3,z82,z5,z6]),(0,[z19,z1,z3,z96,z80,z6]),(0,[z1,z8,z3,z232,z5,z6]),(0,[z1,z8,z3,z4,z1308,z6]),(0,[z1,z3,z4,z59,z1142,z6])],[(0,[z1,z8,z3,z299,z59,z6]),(0,[z1,z8,z3,z1309,z5,z6]),(0,[z1,z8,z3,z4,z256,z241])]],
   [[(0,[z1,z3,z25,z4,z1308,z6]),(0,[z276,z1,z8,z3,z5,z6]),(0,[z1,z8,z3,z4,z22,z631]),(0,[z1310,z8,z3,z4,z5,z6])],[(0,[z0,z19,z3,z4,z59,z6]),(0,[z1,z8,z3,z885,z5,z6])],[(0,[z0,z98,z37,z3,z5,z6]),(0,[z1,z8,z3,z4,z591,z6]),(0,[z1,z288,z3,z4,z65,z6]),(0,[z1,z8,z3,z1311,z5,z6]),(0,[z1,z8,z164,z4,z749,z6])],[(0,[z19,z3,z4,z5,z657,z6])],[(0,[z1,z3,z4,z5,z6,z1312]),(0,[z1,z76,z3,z221,z5,z6]),(0,[z1,z8,z3,z86,z59,z117])],[(0,[z1,z3,z1313,z4,z5,z6]),(0,[z203,z1,z8,z4,z6,z517]),(0,[z1,z8,z3,z4,z6,z1314])],[(0,[z1,z8,z891,z4,z5,z6]),(0,[z19,z7,z3,z4,z55,z6]),(0,[z1,z8,z3,z4,z59,z1125])],[(0,[z1,z8,z3,z4,z59,z1127])],[(0,[z0,z3,z106,z4,z5,z6]),(0,[z0,z1,z3,z4,z222,z6]),(0,[z0,z449,z3,z4,z5,z6])],[(0,[z1,z1315,z3,z4,z5,z6])],[(0,[z0,z1,z3,z4,z5,z1163]),(0,[z1,z8,z3,z4,z1316,z6]),(0,[z1,z1317,z3,z4,z5,z6])],[(0,[z1,z8,z3,z4,z5,z902]),(0,[z0,z282,z3,z4,z5,z6]),(0,[z1,z8,z3,z4,z1318,z6]),(0,[z1319,z8,z3,z4,z5,z6]),(0,[z1,z8,z3,z1320,z5,z6])],[(0,[z1,z76,z2,z4,z5,z6]),(0,[z7,z3,z4,z194,z5,z6]),(0,[z1,z8,z3,z299,z65,z6]),(0,[z1,z8,z3,z1321,z5,z6]),(0,[z1,z1134,z8,z3,z59,z6])],[(0,[z0,z686,z3,z4,z5,z6]),(1,[z802,z3,z4,z5,z6]),(0,[z19,z1,z3,z4,z296,z6]),(0,[z8,z3,z850,z12,z5,z6]),(0,[z120,z1,z8,z3,z4,z6])],[(0,[z1,z3,z4,z5,z6,z611])],[]]]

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
theorem pb1 : chunkB SB 1 ((bkA.flatten.flatten.drop 503).take 507) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb2 : chunkB SB 1 ((bkA.flatten.flatten.drop 1010).take 398) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pbend : ((bkA.flatten.flatten.drop 1408)).isEmpty = true := by
  decide +kernel

theorem windowsB : windowsG (chunkB SB 1) bkA.flatten.flatten 0 [503, 507, 398] = true :=
  windowsG_cons pb0 (windowsG_cons pb1 (windowsG_cons pb2 (windowsG_nil pbend)))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc0 : chunkOK 5 ((bkB.flatten.drop 0).take 166).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc1 : chunkOK 5 ((bkB.flatten.drop 166).take 158).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc2 : chunkOK 5 ((bkB.flatten.drop 324).take 158).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc3 : chunkOK 5 ((bkB.flatten.drop 482).take 30).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pcend : ((bkB.flatten.drop 512)).isEmpty = true := by
  decide +kernel

theorem windowsC : windowsF 5 bkB.flatten 0 [166, 158, 158, 30] = true :=
  windowsF_cons pc0 (windowsF_cons pc1 (windowsF_cons pc2 (windowsF_cons pc3 (windowsF_nil pcend))))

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

end PEqualNP.Outside.L_meta_88527

theorem PEqualNP.Outside.L_meta_88527 :
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4008372928 * 2 ^ 32 + 4006144512) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4008372928 * 2 ^ 32 + 4006144512) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_88527.solve