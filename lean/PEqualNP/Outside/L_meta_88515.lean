import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_88515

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
  Nat.testBit (4008241896 * 2 ^ 32 + 4007698592) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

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
  [(0x00022c161630e155#64 ++ 0xbd467c7e3e71e3ff#64 : BitVec 128),
   (0x051895b0cab62ccc#64 ++ 0xffb99fb1cfbe3ccc#64 : BitVec 128),
   (0x08c142c161c016aa#64 ++ 0xddc1e3c1f1c03fff#64 : BitVec 128),
   (0x20ec03fa01db40f0#64 ++ 0xeefe03fe01ffc0f0#64 : BitVec 128),
   (0x12f7fc00016dbb00#64 ++ 0xf6fffc0001ffff00#64 : BitVec 128),
   (0x43fffb6dbc000000#64 ++ 0xfbfffffffe000000#64 : BitVec 128)]

def witness : Circuit :=
  ⟨[⟨.and, [0, 2]⟩, ⟨.or, [6, 4]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [0, 9]⟩, ⟨.or, [10, 1]⟩, ⟨.and, [8, 5]⟩, ⟨.and, [9, 7]⟩, ⟨.or, [12, 13]⟩, ⟨.and, [11, 14]⟩], 15⟩

def mkw (a b : BitVec 64) : W := a ++ b

def z0 : W := mkw 0x0000008040800488 0x40818381c1801c00

def z1 : W := mkw 0x00022c161630e155 0xbd467c7e3e71e3ff

def z2 : W := mkw 0x051895b0cab62ccc 0xffb99fb1cfbe3ccc

def z3 : W := mkw 0x08c142c161c016aa 0xddc1e3c1f1c03fff

def z4 : W := mkw 0x12f7fc00016dbb00 0xf6fffc0001ffff00

def z5 : W := mkw 0x20ec03fa01db40f0 0xeefe03fe01ffc0f0

def z6 : W := mkw 0x43fffb6dbc000000 0xfbfffffffe000000

def z7 : W := mkw 0x43ffff7fbe30e155 0xfbfffffffe31c000

def z8 : W := mkw 0x0012bc161634e955 0xfffffc7e3fffffff

def z9 : W := mkw 0x011abd369e30e155 0xfffffffffe71e3ff

def z10 : W := mkw 0x633eb93e9c1b4050 0x223e1c3e0e3fc000

def z11 : W := mkw 0x43fffb6dbc000000 0x62bf9fbfce000000

def z12 : W := mkw 0x00022c1416302044 0xbd467c7e3e3020cc

def z13 : W := mkw 0x0800008041c016aa 0xdd818381c1c03fff

def z14 : W := mkw 0x1236bc00002da900 0x223e1c00003fc000

def z15 : W := mkw 0x28ed43fb61db56fa 0xffffe3fff1ffffff

def z16 : W := mkw 0x00c36e573630e155 0xfdc7fffffe71e3ff

def z17 : W := mkw 0x00c1424120000000 0xd9c1e3c1f0000000

def z18 : W := mkw 0x4bfffbedfdc016aa 0xffffffffffc03fff

def z19 : W := mkw 0x0118912088000000 0xfbb99fb1ce000000

def z20 : W := mkw 0x47fffffdfeb62ccc 0xffffffffffbe3ccc

def z21 : W := mkw 0x28ed43e961cb16aa 0x42b98381c18e1c00

def z22 : W := mkw 0x0410949042b62ccc 0xf6b99c0001be3ccc

def z23 : W := mkw 0x0000041002302044 0xbd001c300e3020cc

def z24 : W := mkw 0x051abdb6deb6eddd 0xffffffffffffffff

def z25 : W := mkw 0x011ab9249c000000 0xfbfffffffe000000

def z26 : W := mkw 0x051891a0c8860c88 0x42b98381c18e1c00

def z27 : W := mkw 0x42e76a4d34000000 0x0046604e30000000

def z28 : W := mkw 0x1236bc00002da900 0xf6bf9c0001bffc00

def z29 : W := mkw 0x13fffd20896dbb00 0xffffffb1cfffff00

def z30 : W := mkw 0x202c013a001b4050 0x223e003e003fc000

def z31 : W := mkw 0x53ffff6dbd6dbb00 0xffffffffffffff00

def z32 : W := mkw 0x12349000000d0800 0x02380000000e0000

def z33 : W := mkw 0x12f7fc12037dfb55 0xf6fffc0001ffffff

def z34 : W := mkw 0x000a2db616b2e1d5 0xfffe7ffe3fffe3ff

def z35 : W := mkw 0x10e40400016dbb00 0xe6fe000001ffff00

def z36 : W := mkw 0x0002280414000000 0xb9467c7e3e000000

def z37 : W := mkw 0x0000008040800488 0xdd818381c1803ccc

def z38 : W := mkw 0x051895308a362844 0x22381c300e3e0000

def z39 : W := mkw 0x0dd9d7f1ebf63eee 0xfff9fff1fffe3fff

def z40 : W := mkw 0x20000012001b4050 0x00000000003fc000

def z41 : W := mkw 0x0002280414008101 0x0000600030000303

def z42 : W := mkw 0x28ef6fff77fbf7ff 0xffffffffffffffff

def z43 : W := mkw 0x53ffff69a96dbb00 0xf6ffff81c1ffff00

def z44 : W := mkw 0x12e7680001499300 0x004660000041c300

def z45 : W := mkw 0x53fffb6dbd499300 0xfbfffffffe41c300

def z46 : W := mkw 0x000801b0009200c0 0xeeb803b001be00c0

def z47 : W := mkw 0x00c1400001401200 0xd4c1e00001c03f00

def z48 : W := mkw 0x32f7fc9201fffbf0 0xf6fffc0001fffff0

def z49 : W := mkw 0x08c36ed777f0f7ff 0xfdc7fffffff1ffff

def z50 : W := mkw 0x00022c041620a105 0x11007c003e00230f

def z51 : W := mkw 0x20ec03e801cb00a0 0x42b80380018e0000

def z52 : W := mkw 0x28ed43fb21db52f2 0xeefe63fe31ffc3f3

def z53 : W := mkw 0x25ec03facbdb44fc 0xeffe03ffcfffc0fc

def z54 : W := mkw 0x63fffbffbddb40f0 0xffffffffffffc0f0

def z55 : W := mkw 0x00022c161630e155 0x20061c3e0e31c000

def z56 : W := mkw 0x08c142c161c016aa 0x40818381c1801c00

def z57 : W := mkw 0x20e62a4e1549c131 0x0046604e3041c333

def z58 : W := mkw 0x051abdb6deb6eddd 0xffbf9fbfcfbffccc

def z59 : W := mkw 0x12f7fc04156dbb00 0xfffffc7e3fffff00

def z60 : W := mkw 0x250803faca9244fc 0x090003ffce0000fc

def z61 : W := mkw 0x25fc97facbff6cfc 0xffff9fffcffffcfc

def z62 : W := mkw 0x0400049042b62ccc 0x0400000001be3ccc

def z63 : W := mkw 0x051895308a362844 0xf6b99c300fbe3c00

def z64 : W := mkw 0x00ec036801490000 0xeefe03fe01ffc000

def z65 : W := mkw 0x2000009201db40f0 0x0400000001ffc0f0

def z66 : W := mkw 0x05109400ca242c0c 0x11019c01ce003c0c

def z67 : W := mkw 0x173ebdb0cabfadcc 0xffbf9fb1cfbffccc

def z68 : W := mkw 0x00022c161630e155 0xac461c7e0e71c0f0

def z69 : W := mkw 0x0ddbfff7fff6ffff 0xffffffffffffffff

def z70 : W := mkw 0x2400049243ff6cfc 0x0400000001fffcfc

def z71 : W := mkw 0x080002c1608004aa 0x090003c1f00000ff

def z72 : W := mkw 0x00e5400001491200 0xf6ffe00001ffff00

def z73 : W := mkw 0x4b13f805fc00160a 0x1101fc01fe003f0f

def z74 : W := mkw 0x4108036dbc000000 0x090003fffe000000

def z75 : W := mkw 0x0002280414000000 0x0046604e30000000

def z76 : W := mkw 0x000228161410c151 0xac46607e3071c3f3

def z77 : W := mkw 0x050801b6de9244dd 0x090003fffe0000ff

def z78 : W := mkw 0x0000008000800080 0xcc800380018000c0

def z79 : W := mkw 0x00e4000001490000 0xe6fe000001ffc000

def z80 : W := mkw 0x20e4024a01494030 0x0046004e0041c030

def z81 : W := mkw 0x12f7fec001edbba0 0xfeffffc001fffff0

def z82 : W := mkw 0x000801b0409204c8 0xffb983b1c1be3ccc

def z83 : W := mkw 0x2800009241db56fa 0x0400000001ffffff

def z84 : W := mkw 0x051895b0cab62ccc 0xfff9fff1fffe3fff

def z85 : W := mkw 0x080140016000160a 0x1101e001f0003f0f

def z86 : W := mkw 0x200803fa009240f0 0x080003fe000000f0

def z87 : W := mkw 0x32fffffa01fffbf0 0xfefffffe01fffff0

def z88 : W := mkw 0x00c142c121c000a0 0xddc1e3c1f1c000f0

def z89 : W := mkw 0x53f7fc05bd6dbb00 0xf7fffc01ffffff00

def z90 : W := mkw 0x43fffbedfc800488 0xffffffffff803ccc

def z91 : W := mkw 0x0000008040800488 0x0400000001803ccc

def z92 : W := mkw 0x080002c1608004aa 0xdd8183c1f1803cff

def z93 : W := mkw 0x0002280414000000 0xbd467c7e3e4023ff

def z94 : W := mkw 0x43fffb6dbc000000 0x42ffe3cff0000000

def z95 : W := mkw 0x0800008041c016aa 0x0400000001c03fff

def z96 : W := mkw 0x08c1424121401222 0x0040604030400333

def z97 : W := mkw 0x0010940000242800 0xf6b99c0001be3c00

def z98 : W := mkw 0x433ebb6dbc000000 0x2b3e1ffffe000000

def z99 : W := mkw 0x08ed43e961c016aa 0xffffe3fff1c03fff

def z100 : W := mkw 0x00022c000020a100 0xb4467c000071e300

def z101 : W := mkw 0x12f7fc16177dfb55 0xfffffc7e3fffffff

def z102 : W := mkw 0x2000009201db40f0 0xac46007e01ffc0f0

def z103 : W := mkw 0x1af7fec161edbfaa 0xffffffc1f1ffffff

def z104 : W := mkw 0x280803fb609244fa 0x090003fff00000ff

def z105 : W := mkw 0x10000400016dbb00 0x0400000001ffff00

def z106 : W := mkw 0x05109490cab62ccc 0x15019c01cfbe3ccc

def z107 : W := mkw 0x0000008040800488 0xddc1e3c1f1c03fff

def z108 : W := mkw 0x0002280000000000 0xb0467c0000000000

def z109 : W := mkw 0x1213fc041624bb05 0x1101fc003e003f0f

def z110 : W := mkw 0x6bfffbfffddb56fa 0xffffffffffffffff

def z111 : W := mkw 0x00022c161630e155 0x15007c003e71e3ff

def z112 : W := mkw 0x0000000000000000 0x9d406040304023ff

def z113 : W := mkw 0x051895b0cab62ccc 0x62b99fb1cfbe1c00

def z114 : W := mkw 0x00022c061620e115 0x11467c4e3e41e33f

def z115 : W := mkw 0x52f7fe4d356dbb00 0xf6fffc4e31ffff00

def z116 : W := mkw 0x200803fa01db40f0 0x0c0003fe01ffc0f0

def z117 : W := mkw 0x05109400ca242c0c 0xf7b99c01cfbe3c0c

def z118 : W := mkw 0x42e76a4d34000000 0xb9467c7e3e000000

def z119 : W := mkw 0x00e4001201594050 0xeefe007e01ffc0f0

def z120 : W := mkw 0x080140016000160a 0x9d41e041f0403fff

def z121 : W := mkw 0x050801b0ca9204cc 0x090003b1ce0000cc

def z122 : W := mkw 0x1203680000009300 0x0000600000000300

def z123 : W := mkw 0x00022c000020a100 0xbd467c403071e3ff

def z124 : W := mkw 0x02f7fa4120000000 0xfbffffc1f0000000

def z125 : W := mkw 0x433eb92c9c000000 0x223e1c3e0e000000

def z126 : W := mkw 0x20ec037a001b4050 0xeafe03fe003fc000

def z127 : W := mkw 0x051891b0ca9204cc 0xfbb99fb1ce0000cc

def z128 : W := mkw 0x17fffdb0cbffbfcc 0xffffffb1cfffffcc

def z129 : W := mkw 0x080002c1608004aa 0x00000381c0000000

def z130 : W := mkw 0x53fffb6dbd4d1a00 0xfbffffffff8e1c00

def z131 : W := mkw 0x1212bc000024a900 0x00001c0000000000

def z132 : W := mkw 0x000801b2009240d0 0xeefe03fe01ffc0f0

def z133 : W := mkw 0x05109000c8040c08 0x00018001c0001c00

def z134 : W := mkw 0x20ee2ffe17fbe1f5 0xeefe1ffe0fffc0f0

def z135 : W := mkw 0x41080369a8000000 0x00000381c0000000

def z136 : W := mkw 0x12f5d000014d1a00 0x42b98000018e1c00

def z137 : W := mkw 0x00c142c160800488 0xddc1e3c1f1803ccc

def z138 : W := mkw 0x251895b2cbff6cfc 0xffb99fb1cffffcfc

def z139 : W := mkw 0x28c142d361db56fa 0xddc1e3c1f1ffffff

def z140 : W := mkw 0x000004120230e155 0x040000000071e3ff

def z141 : W := mkw 0x43d3fa45bc000000 0xd9c1ffc1fe000000

def z142 : W := mkw 0x0400049042b62ccc 0xdd818381c1be3ccc

def z143 : W := mkw 0x0000001200104050 0xac46007e0071c0f0

def z144 : W := mkw 0x051895b2cab66cdc 0xffff9fffcffffcfc

def z145 : W := mkw 0x1af7fc8041edbfaa 0xf6fffc0001ffffff

def z146 : W := mkw 0x30ec07fa01fffbf0 0xeefe03fe01fffff0

def z147 : W := mkw 0x12f7fc000024bb00 0xf2fffc0000003f00

def z148 : W := mkw 0x20ec03fa41db44f8 0xffff83ffc1fffcfc

def z149 : W := mkw 0x1800048041edbfaa 0x0400000001ffffff

def z150 : W := mkw 0x49c943edfdc016aa 0xddc1e3ffffc03fff

def z151 : W := mkw 0x050801a0c8820488 0x00000381c0000000

def z152 : W := mkw 0x0400008040860c88 0x00000000018e1c00

def z153 : W := mkw 0x0800008041c016aa 0x0000000001801c00

def z154 : W := mkw 0x12f5d000014d1a00 0xe6ff800001ffdc00

def z155 : W := mkw 0x00c36c161770f355 0xfdc7fc7e3ff1ffff

def z156 : W := mkw 0x410a2f7fbe30e155 0xbd467ffffe71e3ff

def z157 : W := mkw 0x202c01ba009b40d0 0xeebe03be01bfc0c0

def z158 : W := mkw 0x47ffff6dfe242c0c 0xfbfffffffe003c0c

def z159 : W := mkw 0x051895b2cab6eddd 0xffb99fb1cfffffff

def z160 : W := mkw 0x12f7f80001499300 0xf2fffc000041c300

def z161 : W := mkw 0x051094008a242804 0x00001c000e000000

def z162 : W := mkw 0x43fffb6dbd490000 0xffffffffffffc000

def z163 : W := mkw 0x080002c161c016aa 0x0d0003c1f1c03fff

def z164 : W := mkw 0x000228061400c111 0x0006000e0001c000

def z165 : W := mkw 0x43fdd369a8000000 0xfbb99fb1ce000000

def z166 : W := mkw 0x4bfffbedfdc016aa 0xfbffffffff801c00

def z167 : W := mkw 0x08c142c161c016aa 0xd4c1e381c1c03f00

def z168 : W := mkw 0x00e4000001490000 0x42b80000018e0000

def z169 : W := mkw 0x43ffff7fbe30e155 0xfffffffffe71e3ff

def z170 : W := mkw 0x0000000001401200 0x0400000001c03f00

def z171 : W := mkw 0x05fc97f8cab62ccc 0xffff9fffcfbe3ccc

def z172 : W := mkw 0x00c002c001c000a0 0xddc063c031c023ff

def z173 : W := mkw 0x10022c16177dfb55 0xbd467c7e3fffffff

def z174 : W := mkw 0x0002281616104055 0xb9467c7e3e0000ff

def z175 : W := mkw 0x09d9d3e1e9c016aa 0xfff9fff1ffc03fff

def z176 : W := mkw 0x41c9436dbc000000 0xd9c1e3fffe000000

def z177 : W := mkw 0x4313f805bc000000 0x1101fc01fe000000

def z178 : W := mkw 0x20ee2ffe17fbe1f5 0xfffe7ffe3fffe3ff

def z179 : W := mkw 0x051891b0c8960cc8 0xeeb983b1c1be1cc0

def z180 : W := mkw 0x20ec037a015b4070 0x227e007e007fc030

def z181 : W := mkw 0x17fffd308b7fbb44 0xf6fffc300fffff00

def z182 : W := mkw 0x05109480caa42c8c 0xdd819f81cf803ccc

def z183 : W := mkw 0x08c146d163f036ee 0xfdc1fff1fff03fff

def z184 : W := mkw 0x08c36ec577e0b7af 0xddc1ffc1ffc03fff

def z185 : W := mkw 0x0400040042242c0c 0x0000000000003c0c

def z186 : W := mkw 0x00ec036800000000 0xeafe03fe00000000

def z187 : W := mkw 0x1213fc000024bb00 0x1001fc0000003f00

def z188 : W := mkw 0x63fffbffbc9240f0 0xfbfffffffe0000f0

def z189 : W := mkw 0x02f7f80001490000 0xf6fffc0001ffc000

def z190 : W := mkw 0x4313fc05be20a105 0x1101fc01fe00230f

def z191 : W := mkw 0x42ef6b6d34000000 0xeafe63fe30000000

def z192 : W := mkw 0x32fffd3a017ffb50 0xf6fffc3e01ffff00

def z193 : W := mkw 0x171bfdb0cab6bfcc 0xffb9ffb1cfbe3fcc

def z194 : W := mkw 0x4bfdd3e9e9c016aa 0xdff9e3c1f1c03fff

def z195 : W := mkw 0x1ffffff1ebffbfee 0xfffffff1ffffffff

def z196 : W := mkw 0x0000008040800488 0x09000381c00000cc

def z197 : W := mkw 0x47fdd7f9eab62ccc 0xffb99fb1cfbe3ccc

def z198 : W := mkw 0x0008036800000000 0x080003fe00000000

def z199 : W := mkw 0x25fc97f8cbff2cec 0xffb99fb1cfbe3ccc

def z200 : W := mkw 0x433ebd3e9e30e155 0x223e1c3e0e31c000

def z201 : W := mkw 0x051891a0c8860c88 0xfbb99fb1cf8e1c00

def z202 : W := mkw 0x20022c9617fbe1f5 0xbd467c7e3fffe3ff

def z203 : W := mkw 0x0dd9d3e1e9c61eaa 0x42b98381c18e1c00

def z204 : W := mkw 0x0d1897f1eab62cee 0xffb99ff1ffbe3cff

def z205 : W := mkw 0x00022c041620a105 0x9d407c403e4023ff

def z206 : W := mkw 0x20ec03e801cb00a0 0xe6fe038001ffc000

def z207 : W := mkw 0x08c142c161c016aa 0x094063c1f04003ff

def z208 : W := mkw 0x42f7fa4d34000000 0xf2fffc4e30000000

def z209 : W := mkw 0x63febbfe9ddb40f0 0xeefe1ffe0fffc0f0

def z210 : W := mkw 0x32e76a4a0149d330 0x0046604e0041c330

def z211 : W := mkw 0x53fdd369a94d1a00 0x42b98381c18e1c00

def z212 : W := mkw 0x43fdd369a8000000 0xdbf9e3c1f0000000

def z213 : W := mkw 0x43fdd369a8000000 0x42b98381c0000000

def z214 : W := mkw 0x05d897f0cbf62cec 0xfff99ff1cffe3cfc

def z215 : W := mkw 0x08036c177630f75f 0xbd47fc7ffe71ffff

def z216 : W := mkw 0x040805b042b62ccc 0xeeb803b001be3ccc

def z217 : W := mkw 0x4313f805bc000000 0xb947fc7ffe000000

def z218 : W := mkw 0x08c146d363f0f7ff 0xddc1e3c1f1f1ffff

def z219 : W := mkw 0x0800000001401222 0x0000000000400333

def z220 : W := mkw 0x431bfb6dbc000000 0x1901fffffe000000

def z221 : W := mkw 0x67ffffffffff6cfc 0xfffffffffffffcfc

def z222 : W := mkw 0x63fffb7fbc1b4050 0xfbfffffffe3fc000

def z223 : W := mkw 0x080142c1608016aa 0x1901e3c1f0003fff

def z224 : W := mkw 0x051891a0c8860c88 0xdfb98381c18e3ccc

def z225 : W := mkw 0x051895a0caa62c8c 0x53b99f81cf8e3c0c

def z226 : W := mkw 0x42e76a4f3400c111 0x0046604e3041c333

def z227 : W := mkw 0x17fdd1a0c9cf1e88 0x42b98381c18e1c00

def z228 : W := mkw 0x17f7fc00cb6dbf0c 0xf7fffc01cfffff0c

def z229 : W := mkw 0x050801b0ca9204cc 0xdd8183b1cf803ccc

def z230 : W := mkw 0x0000001200104050 0xbd46607e3071e3ff

def z231 : W := mkw 0x0000000000000000 0x0040604030400333

def z232 : W := mkw 0x4ffffffdfff63eee 0xfffffffffffe3fff

def z233 : W := mkw 0x12f7fc00016dbb00 0xfffffc4031ffffff

def z234 : W := mkw 0x1213fc000024bb00 0xf6b9fc0001be3f00

def z235 : W := mkw 0x0118912088000000 0x22381c300e000000

def z236 : W := mkw 0x12f7fe41216dbb00 0xffffffc1f1ffff00

def z237 : W := mkw 0x4bfdd3e9e9c016aa 0x42b98381c1801c00

def z238 : W := mkw 0x410a2b6dbc000000 0xb9467ffffe000000

def z239 : W := mkw 0x43ffff6dbe20a105 0xfbfffffffe00230f

def z240 : W := mkw 0x173ebd308a3fa944 0x223e1c300e3fc000

def z241 : W := mkw 0x051abd369e36e955 0x223e1c3e0e3fc000

def z242 : W := mkw 0x20ec03fa01db40f0 0xfffe63fe31ffe3ff

def z243 : W := mkw 0x08c142d777d056ff 0xddc1e3ffffc03fff

def z244 : W := mkw 0x0000000000000000 0xa846007e00000000

def z245 : W := mkw 0x10000400002da900 0x00000000003fc000

def z246 : W := mkw 0x000004161630e155 0x0d00007e3e71e3ff

def z247 : W := mkw 0x4bd3fac5fdc016aa 0xddc1ffc1ffc03fff

def z248 : W := mkw 0x08c1424121401222 0xd9c1e3c1f0400333

def z249 : W := mkw 0x0400049242b6eddd 0x0400000001ffffff

def z250 : W := mkw 0x43fffb69a8000000 0xf2ffff81c0000000

def z251 : W := mkw 0x08c142c161c016aa 0x0440604031c03fff

def z252 : W := mkw 0x051895b08ab628c4 0xeeb81fb00fbe00c0

def z253 : W := mkw 0x43fdd369a8000000 0xeaff83ffc0000000

def z254 : W := mkw 0x000801b0009200c0 0x080003b0000000c0

def z255 : W := mkw 0x1713fc00ca24bf0c 0x1101fc01ce003f0c

def z256 : W := mkw 0x63fffb6fbd494030 0xfbfffffffe41c030

def z257 : W := mkw 0x5313fc05bc24bb00 0x1101fc01fe003f00

def z258 : W := mkw 0x0012bc000024a900 0xf6fffc0001ffff00

def z259 : W := mkw 0x0800024120000022 0x0000004030000033

def z260 : W := mkw 0x0000000000000000 0x110060003000230f

def z261 : W := mkw 0x051895308a362844 0xbf381c300e3e20cc

def z262 : W := mkw 0x051891b0ca960ccc 0x4bb983b1cf8e1ccc

def z263 : W := mkw 0x4118936dbc000000 0xfbb99ffffe000000

def z264 : W := mkw 0x00e4024800000000 0x0046004e00000000

def z265 : W := mkw 0x1af5d2c161cd1eaa 0xdff9e3c1f1ce3fff

def z266 : W := mkw 0x10000000014d1a00 0x00000000018e1c00

def z267 : W := mkw 0x63fffbedbdcb00a0 0xfbffffffff8e0000

def z268 : W := mkw 0x43fffb6dbc000000 0x227e7c7e3e000000

def z269 : W := mkw 0x0000041202306054 0xbd461c7e0e71e0fc

def z270 : W := mkw 0x00022c000020a100 0x10007c0000002300

def z271 : W := mkw 0x20ec03e801cb00a0 0xeafe03fe018e0000

def z272 : W := mkw 0x43fffb6dbd401200 0xffffffffffc03f00

def z273 : W := mkw 0x20ec07fa03fb60f4 0xfffe1ffe0fffe0fc

def z274 : W := mkw 0x43ffff7dbe302044 0xfffffffffe3020cc

def z275 : W := mkw 0x08c1424121401222 0xd4c1e04031c03f33

def z276 : W := mkw 0x12f7fc16177dfb55 0xf6fffc3e0fffff00

def z277 : W := mkw 0x2dfdd7fbebff7efe 0xffffffffffffffff

def z278 : W := mkw 0x20e4024a01494030 0xe6fe004e01ffc030

def z279 : W := mkw 0x32fdd3e801cf1aa0 0x42b98380018e1c00

def z280 : W := mkw 0x000000020000c111 0x000000000041c333

def z281 : W := mkw 0x000004000220a105 0x000000000000230f

def z282 : W := mkw 0x202c0128000b0000 0x02380000000e0000

def z283 : W := mkw 0x12f7fc12017dfb50 0xfefffc7e01fffff0

def z284 : W := mkw 0x02f7f80000000000 0xf2fffc0000000000

def z285 : W := mkw 0x32fffffe17fffbf5 0xfffffffe3fffffff

def z286 : W := mkw 0x0000000000000000 0xd481800001803c00

def z287 : W := mkw 0x0000040000202000 0xb4001c0000302000

def z288 : W := mkw 0x0d0803f1ea9204ee 0x090003f1fe0000ff

def z289 : W := mkw 0x08c943f161d216ea 0xfff9e3f1f1fe3fff

def z290 : W := mkw 0x00ec03f8009200c0 0xeefe03fe01be00c0

def z291 : W := mkw 0x00c22ed617f0e1f5 0xfdc67ffe3ff1e3ff

def z292 : W := mkw 0x0000041002302044 0x04000000003020cc

def z293 : W := mkw 0x0000000000000000 0x9940604030000000

def z294 : W := mkw 0x0000001200104050 0x040000000071c0f0

def z295 : W := mkw 0x28ed43e961cb16aa 0xdff9e3c1f1ce3fff

def z296 : W := mkw 0x0108012088000000 0x090003b1ce000000

def z297 : W := mkw 0x4312b8049c000000 0x00001c000e000000

def z298 : W := mkw 0x0000000200004010 0x0046004e0041c030

def z299 : W := mkw 0x17fffda0c9efbf88 0xf6ffff81c1ffff00

def z300 : W := mkw 0x0000000000000000 0x9440600000402300

def z301 : W := mkw 0x2024000a00094010 0x0006000e0001c000

def z302 : W := mkw 0x0512bc16de34ed5d 0xbd47fc7ffe71ffff

def z303 : W := mkw 0x00c1408041c01688 0xddc1e381c1c03fcc

def z304 : W := mkw 0x1237fc00002dbb00 0x323ffc00003fff00

def z305 : W := mkw 0x08c002c161c004aa 0xcdc003c1f1c000ff

def z306 : W := mkw 0x0000001616104055 0x0900007e3e0000ff

def z307 : W := mkw 0x00ee2f7e1630e155 0xfffe7ffe3e71e3ff

def z308 : W := mkw 0x25fc93fac9df4cf8 0xeeff83ffc1ffdcf0

def z309 : W := mkw 0x202e2d3e163be155 0x223e1c3e0e3fc000

def z310 : W := mkw 0x0010900000000000 0xf2b99c0000000000

def z311 : W := mkw 0x050a2db6deb2e5dd 0xbd467ffffe71e3ff

def z312 : W := mkw 0x04022c9656b6eddd 0xbd467c7e3fffffff

def z313 : W := mkw 0x20ec03fe17db40f5 0xeffe03fe3fffc0ff

def z314 : W := mkw 0x471bfdb5feb62ccc 0xffb9ffb1ffbe3ccc

def z315 : W := mkw 0x20ec03fa01db40f0 0x62be03be01bfc000

def z316 : W := mkw 0x08000080408004aa 0x00000000000000ff

def z317 : W := mkw 0x07fffdb0cab62ccc 0xffffffb1cfbe3ccc

def z318 : W := mkw 0x20ee2bfe15dbc1f1 0xeefe63fe31ffc3f3

def z319 : W := mkw 0x43fffb6dbc000000 0xfffffffffe4023ff

def z320 : W := mkw 0x051abdb0cab6adcc 0xffffffb1cfffffcc

def z321 : W := mkw 0x02f7f80414000000 0xfbfffc7e3e000000

def z322 : W := mkw 0x00f49400016d2800 0xf6ff9c0001fffc00

def z323 : W := mkw 0x00e62c161779e155 0xfffe7c7e3fffe3ff

def z324 : W := mkw 0x00e4000000000000 0xe2fe000000000000

def z325 : W := mkw 0x41000005bc000000 0x01000001fe000000

def z326 : W := mkw 0x43febb6c9c000000 0xeafe1ffe0e000000

def z327 : W := mkw 0x43ffff6dbc20a100 0xfffffffffe71e300

def z328 : W := mkw 0x1213fc000024bb00 0xb447fc000071ff00

def z329 : W := mkw 0x00022c100230a144 0xbd467c300e71e3cc

def z330 : W := mkw 0x0dd1d6c1ebe43eae 0xddc1ffc1ffc03fff

def z331 : W := mkw 0x22fffbfa01db40f0 0xfefffffe01ffc0f0

def z332 : W := mkw 0x63fdd3e9a9cb00a0 0x42b98381c18e0000

def z333 : W := mkw 0x0000000000000000 0x09000040300000ff

def z334 : W := mkw 0x00c36c000160b300 0xf4c7fc0001f1ff00

def z335 : W := mkw 0x00c36a4534000000 0xf9c7fffffe000000

def z336 : W := mkw 0x25fc97fa8bff68f4 0xeefe1ffe0fffc0f0

def z337 : W := mkw 0x20e4009201db40f0 0xe6fe000001ffc0f0

def z338 : W := mkw 0x0512bc04de24ad0d 0x1101fc01fe003f0f

def z339 : W := mkw 0x28e5424b21495232 0x0046604e3041c333

def z340 : W := mkw 0x20ec03fa01db40f0 0x46b8038001ffc0f0

def z341 : W := mkw 0x12f5d400016dbb00 0x46b9800001ffff00

def z342 : W := mkw 0x0010940000242800 0x22381c00003e0000

def z343 : W := mkw 0x0000001616104055 0x9d40607e3e4023ff

def z344 : W := mkw 0x08c142c1608004aa 0xd9c1e3c1f00000ff

def z345 : W := mkw 0x08c1408041c016aa 0xd4c1e00001c03fff

def z346 : W := mkw 0x1236bc00016dbb00 0x263e1c0001ffff00

def z347 : W := mkw 0x490803edfc8004aa 0x090003fffe0000ff

def z348 : W := mkw 0x53ffff7fbf7dfb55 0xffffffffffffffff

def z349 : W := mkw 0x00022c061420e111 0xb4467c4e3071e333

def z350 : W := mkw 0x12e7680001499300 0xe6fe600001ffc300

def z351 : W := mkw 0x0110900088000000 0x11019c01ce000000

def z352 : W := mkw 0x05189530ca362c4c 0x33399c31ce3e3c0c

def z353 : W := mkw 0x0800049243f0f7ff 0x0400000001f1ffff

def z354 : W := mkw 0x32f7fe4a016dfb30 0xf6fffc4e01ffff30

def z355 : W := mkw 0x00022c161630e155 0x0446604e3071e3ff

def z356 : W := mkw 0x000228061400c111 0x0046604e3041c333

def z357 : W := mkw 0x1213fc161634fb55 0xbd47fc7e3e71ffff

def z358 : W := mkw 0x20000092009240f0 0x00000000000000f0

def z359 : W := mkw 0x12f7fc06156dfb11 0xf6fffc4e31ffff33

def z360 : W := mkw 0x12e76c000169b300 0xb4467c000071e300

def z361 : W := mkw 0x0000000000000000 0xd9818381c0000000

def z362 : W := mkw 0x253c953a8a3f6854 0x223e1c3e0e3fc000

def z363 : W := mkw 0x431bf925bc000000 0xfbb9ffb1fe000000

def z364 : W := mkw 0x4108012c9c000000 0x0000003e0e000000

def z365 : W := mkw 0x051895b0cab62ccc 0x19019fb1ce003ccc

def z366 : W := mkw 0x0000000040000408 0x11018001c0003c0c

def z367 : W := mkw 0x4bfffb6dbd401222 0xfbfffffffe400333

def z368 : W := mkw 0x08e542c161c916aa 0xffffe3c1f1ffffff

def z369 : W := mkw 0x52e76a4d35499300 0x0046604e3041c300

def z370 : W := mkw 0x0000000000000000 0x8c400040004000f0

def z371 : W := mkw 0x0000000000000000 0x0000000000000000

def z372 : W := mkw 0x00c1424121401200 0xddc1e3c1f1c03f00

def z373 : W := mkw 0x00022c120230e155 0xb4467c000071e3ff

def z374 : W := mkw 0x05189520ca242c0c 0xfbb99fb1ce003c0c

def z375 : W := mkw 0x20e4025a01594070 0xac46007e0071c0f0

def z376 : W := mkw 0x20ed43fa01db52f0 0xfeffe3fe01fffff0

def z377 : W := mkw 0x4bfffffffff0f7ff 0xfffffffffff1ffff

def z378 : W := mkw 0x20ec013a015b4050 0xe6fe003e01ffc000

def z379 : W := mkw 0x1af7fc01616dbf0a 0xf7fffc01f1ffff0f

def z380 : W := mkw 0x20ed43fb21db40f0 0xffffe3fff1ffc0f0

def z381 : W := mkw 0x01fc936888000000 0xfbff9fffce000000

def z382 : W := mkw 0x0000008001c000a0 0x0400000001c000f0

def z383 : W := mkw 0x011891b0889200c0 0xffb99fb1cfbe00c0

def z384 : W := mkw 0x202c013a001b4050 0xae7e007e007fc0f0

def z385 : W := mkw 0x080140016000160a 0x00018001c0001c00

def z386 : W := mkw 0x28ec03fa41db56fa 0xeefe03fe01ffffff

def z387 : W := mkw 0x051895b0cab62ccc 0x46b98381c1be3ccc

def z388 : W := mkw 0x12e76c161779f355 0xbd467c7e3e71e3ff

def z389 : W := mkw 0x28e542cb61c956ba 0xddc7e3cff1c1ffff

def z390 : W := mkw 0x00022c041620a105 0xb5467c003e71e30f

def z391 : W := mkw 0x0024000000090000 0x223e0000003fc000

def z392 : W := mkw 0x433c912888000000 0x0238000000000000

def z393 : W := mkw 0x00c1424120000000 0x0040604030000000

def z394 : W := mkw 0x43fffbfdbc9200c0 0xffffffffffbe00c0

def z395 : W := mkw 0x0213f80000000000 0x1001fc0000000000

def z396 : W := mkw 0x0400041002362844 0x00000000003e0000

def z397 : W := mkw 0x20ec03fa009240f0 0xeafe03fe000000f0

def z398 : W := mkw 0x0000000000000000 0x9d000000000020cc

def z399 : W := mkw 0x0010941002342844 0xffb99c300fbe3ccc

def z400 : W := mkw 0x011895308a302044 0xffb99fb1ce3020cc

def z401 : W := mkw 0x1a13fc016024bf0a 0x1101fc01f0003f0f

def z402 : W := mkw 0x2008013a00124050 0x0000003e00000000

def z403 : W := mkw 0x2000008001cb00a0 0x00000000018e0000

def z404 : W := mkw 0x02e7680000000000 0x0046600000000000

def z405 : W := mkw 0x433ebd3e9e30e155 0xbf7e7c7e3e71e3ff

def z406 : W := mkw 0x0000041002302044 0x20001c300e300000

def z407 : W := mkw 0x051895b6deb66cdd 0xffb99fffffbe3cff

def z408 : W := mkw 0x08c142c161c016aa 0x5181e381f1803f0f

def z409 : W := mkw 0x12f6bc00016da900 0xe6fe1c0001ffc000

def z410 : W := mkw 0x000805b002b220c4 0xffb81fb00fbe20cc

def z411 : W := mkw 0x00c002c041c004a8 0xddc183c1c1c03cfc

def z412 : W := mkw 0x28ed43fb61db56fa 0xeeff83ffc1ffdcf0

def z413 : W := mkw 0x0008013000120040 0x22380030003e0000

def z414 : W := mkw 0x08c142c161c016aa 0x44818381c1c03fff

def z415 : W := mkw 0x08c142c121c012a2 0xccc063c031c003f3

def z416 : W := mkw 0x251897facab66cfc 0xffb99fffcfbe3cfc

def z417 : W := mkw 0x051abdb4deb6adcd 0xffb9ffb1ffbe3fcf

def z418 : W := mkw 0x0d11d401ea243e0e 0x1101fc01fe003f0f

def z419 : W := mkw 0x2000024a00004030 0x0000004e00000030

def z420 : W := mkw 0x43fffbedbdc000a0 0xffffffffffc000f0

def z421 : W := mkw 0x1ae76ac161c997aa 0xddc7e3c1f1c1ffff

def z422 : W := mkw 0x08c142c161c016aa 0x498183c1f1801cff

def z423 : W := mkw 0x151895b0cbffbfcc 0xffb99fb1cfffffcc

def z424 : W := mkw 0x0008012000000000 0xeab803b000000000

def z425 : W := mkw 0x20e402da01db40f0 0x0446004e01ffc0f0

def z426 : W := mkw 0x080002d7769044ff 0x090003fffe0000ff

def z427 : W := mkw 0x00c1424120000000 0x40818381c0000000

def z428 : W := mkw 0x47ffff7dbe362844 0xfbfffffffe3e0000

def z429 : W := mkw 0x0001400000001200 0x1001e00000003f00

def z430 : W := mkw 0x0dd9d3e1e9c61eaa 0xdff9e3c1f1ce3fff

def z431 : W := mkw 0x02f5d00000000000 0x42b9800000000000

def z432 : W := mkw 0x62ef6bff35db40f0 0xeefe63fe31ffc0f0

def z433 : W := mkw 0x5bffffedfdedbfaa 0xffffffffffffffff

def z434 : W := mkw 0x473ebdbcdeb62ccc 0xffbf9fbfcfbe3ccc

def z435 : W := mkw 0x12e7680001499300 0xd4c7e00001c1ff00

def z436 : W := mkw 0x0cc146d163f63eee 0xddc1e3c1f1fe3fff

def z437 : W := mkw 0x1236bc16163de955 0x223e1c3e0e3fc000

def z438 : W := mkw 0x1af7fe41216dbb22 0xf6fffc4031ffff33

def z439 : W := mkw 0x20e62e5e1779e175 0xbd467c7e3e71e3ff

def z440 : W := mkw 0x12f7fc04176dbb05 0xf7fffc003fffff0f

def z441 : W := mkw 0x433ff92dbc000000 0x333ffc3ffe000000

def z442 : W := mkw 0x05fc95b0cbff2ccc 0xffff9fb1cffffccc

def z443 : W := mkw 0x0118952088242800 0xffb99fb1cfbe3c00

def z444 : W := mkw 0x00022c9656b0e5dd 0xfdc7fffffff1ffff

def z445 : W := mkw 0x04000090429204cc 0x00000000000000cc

def z446 : W := mkw 0x002c012800000000 0x223e003e00000000

def z447 : W := mkw 0x4bfffb6dfc00160a 0xfbfffffffe003f0f

def z448 : W := mkw 0x20ee2ffa01fbe1f0 0xfefe7ffe01ffe3f0

def z449 : W := mkw 0x12f7fc00016dbb00 0x62bf9c0001bfdc00

def z450 : W := mkw 0x000228061400c111 0x9d46604e3041e3ff

def z451 : W := mkw 0x08c36e573770f377 0xbd467c7e3e71e3ff

def z452 : W := mkw 0x28c943fb61d256fa 0xddc1e3fff1c03fff

def z453 : W := mkw 0x47fffbedfc860c88 0xfbffffffff8e1c00

def z454 : W := mkw 0x43fffb7fbe104055 0xfbfffffffe0000ff

def z455 : W := mkw 0x00022c120030e150 0xbc467c7e0071e3f0

def z456 : W := mkw 0x00022c161630e155 0x20467c7e3e71c333

def z457 : W := mkw 0x0000024120000000 0x090003c1f0000000

def z458 : W := mkw 0x0518912088060800 0x02380000000e0000

def z459 : W := mkw 0x1af7fed777fdffff 0xffffffffffffffff

def z460 : W := mkw 0x08c36ec161e0b7aa 0xfdc7ffc1f1f1ffff

def z461 : W := mkw 0x63ffffffbffbe1f5 0xffffffffffffe3ff

def z462 : W := mkw 0x050801308a120044 0x000000300e000000

def z463 : W := mkw 0x202c03fa009b40f0 0x2a3e03fe003fc0f0

def z464 : W := mkw 0x1236bc00002da900 0xb67e7c00007fe300

def z465 : W := mkw 0x051895a0c8a62c88 0xf6b99f81c1be3c00

def z466 : W := mkw 0x473ebd3c9e362844 0x223e1c3e0e3e0000

def z467 : W := mkw 0x28ec03fb61db44fa 0xeffe03fff1ffc0ff

def z468 : W := mkw 0x000004120230e155 0xac46007e0071e3ff

def z469 : W := mkw 0x0000000000000000 0xe6b8000001be0000

def z470 : W := mkw 0x08c002c041c016aa 0xccc003c001c03fff

def z471 : W := mkw 0x20fc97fa01ff68f0 0xfeff9ffe01fffcf0

def z472 : W := mkw 0x10109400016dbb00 0xf6b99c0001ffff00

def z473 : W := mkw 0x00022c041420a100 0xbd467c7e3e71e300

def z474 : W := mkw 0x00c0000001400000 0xc4c0000001c00000

def z475 : W := mkw 0x00022c161630e155 0x19007c7e3e0023ff

def z476 : W := mkw 0x08c36ac575c016aa 0xfdc7ffffffc03fff

def z477 : W := mkw 0x02f7f80001401200 0xf6fffc0001c03f00

def z478 : W := mkw 0x1af5d2c161cd1eaa 0x42b98381c18e1c00

def z479 : W := mkw 0x02fffb6800000000 0xfafffffe00000000

def z480 : W := mkw 0x05000000ca00040c 0x01000001ce00000c

def z481 : W := mkw 0x4713fc05fe242c0c 0x1101fc01fe003c0c

def z482 : W := mkw 0x00022c161630e155 0x31067c3e3e31e30f

def z483 : W := mkw 0x53fffd2c9d6dbb00 0xf6fffc3e0fffff00

def z484 : W := mkw 0x10c14400016dbb00 0xd4c1e00001ffff00

def z485 : W := mkw 0x0001400120000000 0x1101e001f0000000

def z486 : W := mkw 0x0af7fac161c016aa 0xffffffc1f1c03fff

def z487 : W := mkw 0x433eb92c9c000000 0xfbbf9fbfce000000

def z488 : W := mkw 0x00c002c001c000a0 0xccc003c001c000f0

def z489 : W := mkw 0x3000049201fffbf0 0x0400000001fffff0

def z490 : W := mkw 0x0000000000000000 0x04000000004023ff

def z491 : W := mkw 0x00c1400001401200 0x4081800001801c00

def z492 : W := mkw 0x12f7fc00002da900 0xf2fffc00003fc000

def z493 : W := mkw 0x0002280414000000 0x20061c3e0e000000

def z494 : W := mkw 0x0000041616306055 0xbd001c7e3e3020ff

def z495 : W := mkw 0x61ec03ffbddb40f0 0xeffe03ffffffc0f0

def z496 : W := mkw 0x0000000000000000 0xb9001c300e000000

def z497 : W := mkw 0x0000001002100044 0x090000300e0000cc

def z498 : W := mkw 0x43fffb6fbc00c111 0xfbfffffffe41c333

def z499 : W := mkw 0x2000049203fbe1f5 0x0400000001ffe3ff

def z500 : W := mkw 0x253c95bacabf6cdc 0xffbf9fbfcfbffccc

def z501 : W := mkw 0x12f7fc10037dbb44 0xfffffc300fffffcc

def z502 : W := mkw 0x47fdd3e9e8860c88 0x42b98381c18e1c00

def z503 : W := mkw 0x42e5424920000000 0x0000000000000000

def z504 : W := mkw 0x08c36ac775c0d7bb 0xddc7e3cff1c1ffff

def z505 : W := mkw 0x08c142d361d056fa 0xfdc7e3fff1f1ffff

def z506 : W := mkw 0x00000090009200c0 0x0400000001be00c0

def z507 : W := mkw 0x0000000001490000 0x0400000001ffc000

def z508 : W := mkw 0x00022c000020a100 0x20061c000031c000

def z509 : W := mkw 0x050801b0ca9204cc 0xefb803b1cfbe00cc

def z510 : W := mkw 0x0801408161c016aa 0x1501e001f1c03fff

def z511 : W := mkw 0x08c142c161c016aa 0x40c1e3c1f1c01f33

def z512 : W := mkw 0x0002280000008100 0x004660000041c300

def z513 : W := mkw 0x0010940000242800 0x10019c0000003c00

def z514 : W := mkw 0x000004120230e155 0x9d4060403071e3ff

def z515 : W := mkw 0x12f5d000014d1a00 0xd6f9e00001ce3f00

def z516 : W := mkw 0x42e76e5f3630e155 0xbd467c7e3e71e3ff

def z517 : W := mkw 0x00022c161630e155 0xb9467c7e3e31c000

def z518 : W := mkw 0x00022c161630e155 0xb4467c3e0e71e300

def z519 : W := mkw 0x202c01ba01db40f0 0x263e003e01ffc0f0

def z520 : W := mkw 0x0000000614004011 0x0000004e30000033

def z521 : W := mkw 0x200803fa009240f0 0xeeb803fe01be00f0

def z522 : W := mkw 0x32ffffe801efbba0 0xf6ffff8001ffff00

def z523 : W := mkw 0x00022c041620a105 0x00001c000e000000

def z524 : W := mkw 0x12e768061549d311 0x0046604e3041c333

def z525 : W := mkw 0x20ee2bfe15db40f0 0xfffe7ffe3fffc0f0

def z526 : W := mkw 0x450803fdfe9204cc 0x090003fffe0000cc

def z527 : W := mkw 0x0c00049043f63eee 0x0400000001fe3fff

def z528 : W := mkw 0x00c1400001401200 0x0040600000400300

def z529 : W := mkw 0x4bfffbedfc8004aa 0xfbfffffffe0000ff

def z530 : W := mkw 0x0000000000000000 0xa44600000071c000

def z531 : W := mkw 0x43fdd36dbc000000 0x4bb983fffe000000

def z532 : W := mkw 0x451897fdfeb62ccc 0xffb99fffffbe3ccc

def z533 : W := mkw 0x43fffb7fbc104050 0xfffffffffe71c0f0

def z534 : W := mkw 0x0dc943f1ebd216ee 0xddc1e3f1ffc03fff

def z535 : W := mkw 0x0000001202104055 0x00000000000000ff

def z536 : W := mkw 0x100004000024bb00 0x0000000000003f00

def z537 : W := mkw 0x001895b000b628c0 0xfeb99fb001be3cc0

def z538 : W := mkw 0x17fdd5b0cbff3ecc 0xffb99fb1cfbe3ccc

def z539 : W := mkw 0x25fc93e8c9cf0ca8 0x42b98381c18e1c00

def z540 : W := mkw 0x05d9d5b0cbf63ecc 0xfff9ffb1cffe3fcc

def z541 : W := mkw 0x12f5d400016d3a00 0xf6b99c0001be3c00

def z542 : W := mkw 0x1af7fec161edbfaa 0xf6ffff81c1ffff00

def z543 : W := mkw 0x0002280414000000 0x11007c003e000000

def z544 : W := mkw 0x1000000001499300 0x000000000041c300

def z545 : W := mkw 0x00022c141630a145 0xbd007c303e3023cf

def z546 : W := mkw 0x4108037fbe104055 0x090003fffe0000ff

def z547 : W := mkw 0x000228061400c111 0xb9467c7e3e41c333

def z548 : W := mkw 0x25febffedfffedfd 0xffffffffffffffff

def z549 : W := mkw 0x08036c057620b70f 0x1101fc01fe003f0f

def z550 : W := mkw 0x20ec03fa01db40f0 0x4ab803fe018e00f0

def z551 : W := mkw 0x000228161610c155 0x0946607e3e41c3ff

def z552 : W := mkw 0x00ed436920000000 0xfbffe3fff0000000

def z553 : W := mkw 0x47fffbfdfe9204cc 0xfbfffffffe0000cc

def z554 : W := mkw 0x43f7fa4dbc000000 0x1147fc4ffe000000

def z555 : W := mkw 0x0000000416000005 0x010000003e00000f

def z556 : W := mkw 0x10000412037dfb55 0x0400000001ffffff

def z557 : W := mkw 0x01d9d361a8000000 0xfbf9fff1fe000000

def z558 : W := mkw 0x051895308a362844 0xfbb99fb1ce3e0000

def z559 : W := mkw 0x0002281614104050 0xbd467c7e3e71c0f0

def z560 : W := mkw 0x20ec03f801db00e0 0xeeb803b001be00c0

def z561 : W := mkw 0x02f7fc161630e155 0xfffffc7e3e71e3ff

def z562 : W := mkw 0x0800008041c016aa 0x9d40604031c03fff

def z563 : W := mkw 0x2000000201494030 0x000000000041c030

def z564 : W := mkw 0x4ae76acd75c016aa 0xddc7e3cff1c03fff

def z565 : W := mkw 0x0010948040a42c88 0xffb99f81c1be3ccc

def z566 : W := mkw 0x43f7f805bc000000 0xf3fffc01fe000000

def z567 : W := mkw 0x03fff92088000000 0xfbffffb1ce000000

def z568 : W := mkw 0x12fffdb001ffbbc0 0xfeffffb001ffffc0

def z569 : W := mkw 0x0000001616104055 0xad46007e3e71c0ff

def z570 : W := mkw 0x4311d001a8000000 0x00018001c0000000

def z571 : W := mkw 0x05d9d7f1eab62ccc 0xfff9fff1ffbe3ccc

def z572 : W := mkw 0x000002c0008000a0 0x080003c0000000f0

def z573 : W := mkw 0x0010900000040800 0x42b98000018e1c00

def z574 : W := mkw 0x0118912088000000 0x42b98381c0000000

def z575 : W := mkw 0x00c002d201d040f0 0xecc603fe01f1c0f0

def z576 : W := mkw 0x0801400120001202 0x0000600030000303

def z577 : W := mkw 0x21fc93fa89db40f0 0xffff9fffcfffc0f0

def z578 : W := mkw 0x4313fc17be30e155 0xbd47fc7ffe71e3ff

def z579 : W := mkw 0x20c002d201db40f0 0xccc003c001ffc0f0

def z580 : W := mkw 0x1213fc00016dbb00 0x1401fc0001ffff00

def z581 : W := mkw 0x4000024d34000000 0x0000004e30000000

def z582 : W := mkw 0x12f7fc00016dbb00 0x52b9fc00018e3f00

def z583 : W := mkw 0x05109410ca342c4c 0xbd019c31ce303ccc

def z584 : W := mkw 0x000801a000820080 0x42b80380018e0000

def z585 : W := mkw 0x08c36a473540d333 0x0046604e3041c333

def z586 : W := mkw 0x20ec03e801cb00a0 0xcef803c001ce00f0

def z587 : W := mkw 0x12f7fc00016dbb00 0x227e7c00007fc300

def z588 : W := mkw 0x62e76a4f35494030 0x0046604e3041c030

def z589 : W := mkw 0x1211d00000041a00 0x0001800000001c00

def z590 : W := mkw 0x00ec037a00104050 0xeefe03fe0071c0f0

def z591 : W := mkw 0x050805b0cab224cc 0xbd001fb1ce3020cc

def z592 : W := mkw 0x0400049042b62ccc 0xbd001c300fbe3ccc

def z593 : W := mkw 0x0000040000242800 0x0400000001be3c00

def z594 : W := mkw 0x4ae76a4d35401222 0x0046604e30400333

def z595 : W := mkw 0x08c1424121401222 0x9d406040304023ff

def z596 : W := mkw 0x43fff92c9c000000 0xf2fffc3e0e000000

def z597 : W := mkw 0x200803fa009240f0 0xac4603fe0071c0f0

def z598 : W := mkw 0x200803fe169240f5 0x090003fe3e0000ff

def z599 : W := mkw 0x20ec036a01494030 0xeafe03fe0041c030

def z600 : W := mkw 0x12f7fc8041edbf88 0xffffff81c1ffffcc

def z601 : W := mkw 0x20e402ca01c940b0 0xccc603ce01c1c0f0

def z602 : W := mkw 0x3afffffb61fffffa 0xfffffffff1ffffff

def z603 : W := mkw 0x12d3fc000164bb00 0xd4c1fc0001c03f00

def z604 : W := mkw 0x00c002c001c000a0 0x4080038001800000

def z605 : W := mkw 0x00022c161630e155 0xbd061c3e0e31e0cc

def z606 : W := mkw 0x57fffffdffffbfcc 0xffffffffffffffcc

def z607 : W := mkw 0x0236b80000000000 0x223e1c0000000000

def z608 : W := mkw 0x00c1424120000000 0xddc1e3c1f04023ff

def z609 : W := mkw 0x10022c00016dbb00 0xb4467c0001ffff00

def z610 : W := mkw 0x53ffff6dbc2da900 0xfbfffffffe3fc000

def z611 : W := mkw 0x41ec036dbc000000 0xebfe03fffe000000

def z612 : W := mkw 0x20e4024801490020 0x0000000000000000

def z613 : W := mkw 0x08022ed776b0e5ff 0xbd467ffffe71e3ff

def z614 : W := mkw 0x24ec07fa43ff6cfc 0xeefe03fe01fffcfc

def z615 : W := mkw 0x0000001200104050 0x0800007e000000f0

def z616 : W := mkw 0x610803ffbc9240f0 0x090003fffe0000f0

def z617 : W := mkw 0x12e5400001491200 0x0000000000000000

def z618 : W := mkw 0x00ec036800000000 0x42b8038000000000

def z619 : W := mkw 0x00c0024001400020 0x0040004000400030

def z620 : W := mkw 0x43ffff6dbc242800 0xffffffffffbe3c00

def z621 : W := mkw 0x080140816080168a 0xdd81e381f1803fcf

def z622 : W := mkw 0x0000001200104050 0x2006003e0031c000

def z623 : W := mkw 0x011891a0c8800488 0xffb99fb1cf803ccc

def z624 : W := mkw 0x08022c9657f0f7ff 0xbd467c7e3ff1ffff

def z625 : W := mkw 0x12ffff68016dbb00 0xfefffffe01ffff00

def z626 : W := mkw 0x47fffffffeb6eddd 0xffffffffffffffff

def z627 : W := mkw 0x051895b0cab62ccc 0x2b381fb1ce3e00cc

def z628 : W := mkw 0x00e402c001c900a0 0xeefe03c001ffc0f0

def z629 : W := mkw 0x0d19d5b1eab63ece 0xffb9ffb1ffbe3fcf

def z630 : W := mkw 0x00e62c000169a100 0xf6fe7c0001ffe300

def z631 : W := mkw 0x051abd369e36e955 0xbf7e7c7e3e7fe3ff

def z632 : W := mkw 0x20ec03fa01db40f0 0x084603fe0041c0f0

def z633 : W := mkw 0x080000004000160a 0x0000000000003f0f

def z634 : W := mkw 0x0000000414000000 0x0900007e3e000000

def z635 : W := mkw 0x42e76a4d34000000 0xd9c7e3cff0000000

def z636 : W := mkw 0x32ef6bfa01dbd3f0 0xeefe63fe01ffc3f0

def z637 : W := mkw 0x080000016000040a 0x01000001f000000f

def z638 : W := mkw 0x1226280000098100 0x000600000001c000

def z639 : W := mkw 0x1236bc16163de955 0xbf7e7c7e3e7fe3ff

def z640 : W := mkw 0x08c142c161c016aa 0xd9c1e3c1f1801c00

def z641 : W := mkw 0x4226280c14000000 0x0006000e00000000

def z642 : W := mkw 0x00e4000001490000 0x004600000041c000

def z643 : W := mkw 0x433eb92c9c000000 0xbb7e7c7e3e000000

def z644 : W := mkw 0x00c803f001d200e0 0xeef803f001fe00f0

def z645 : W := mkw 0x051895b0cab62ccc 0x26381c300fbe3ccc

def z646 : W := mkw 0x533ebd2c9c2da900 0x223e1c3e0e3fc000

def z647 : W := mkw 0x00d1d40001643a00 0xf6f9fc0001fe3f00

def z648 : W := mkw 0x32febffa01ffe9f0 0xeefe1ffe01ffc0f0

def z649 : W := mkw 0x53ffff6dbc24bb00 0xfbfffffffe003f00

def z650 : W := mkw 0x08c142c161c016aa 0xccc183c1c1c01cf0

def z651 : W := mkw 0x20ec03ea01cb40b0 0x42fe03ce01cfc030

def z652 : W := mkw 0x000004000020a100 0x040000000071e300

def z653 : W := mkw 0x17fffdb6dfffffdd 0xffffffffffffffff

def z654 : W := mkw 0x0000041002302044 0xbd407c703e7023ff

def z655 : W := mkw 0x08c142416000160a 0xd9c1e3c1f0003f0f

def z656 : W := mkw 0x08c1424121401222 0x0000000000000000

def z657 : W := mkw 0x08c140016140160a 0xd5c1e001f1c03f0f

def z658 : W := mkw 0x32fdd3fa01df5af0 0xeeff83fe01ffdcf0

def z659 : W := mkw 0x12f7f800014d9b00 0x42ffe00001cfdf00

def z660 : W := mkw 0x63fdd3fba9db40f0 0xeeff83ffc1ffc0f0

def z661 : W := mkw 0x200801b201db40f0 0xeeb803b001ffc0f0

def z662 : W := mkw 0x200a2ffe16b2e1f5 0xbd467ffe3e71e3ff

def z663 : W := mkw 0x00ec01b001db00c0 0xeefe03b001ffc0c0

def z664 : W := mkw 0x12f7f800014d1a00 0xf2fffc00018e1c00

def z665 : W := mkw 0x12f7fc00016dbb00 0x1047fc000041ff00

def z666 : W := mkw 0x4203680534000000 0x0000600030000000

def z667 : W := mkw 0x00c1400001401200 0xddc1e04031c03fff

def z668 : W := mkw 0x00ee2b6c14000000 0xfbfe7ffe3e000000

def z669 : W := mkw 0x0dd9d7f1ebf63eee 0xffb99fb1cfbe3ccc

def z670 : W := mkw 0x20ec07fa03fbe1f5 0xeefe03fe01ffe3ff

def z671 : W := mkw 0x02f7fc0000242800 0xf6fffc0001be3c00

def z672 : W := mkw 0x323ebd3a003fe950 0x223e1c3e003fc000

def z673 : W := mkw 0x18c146c161edbfaa 0xddc1e3c1f1ffffff

def z674 : W := mkw 0x12e76c00016dbb00 0x0446600001ffff00

def z675 : W := mkw 0x00ec03e801c000a0 0xeefe03fe01c000f0

def z676 : W := mkw 0x43fffb6dbc000000 0x53b9ff81fe000000

def z677 : W := mkw 0x16f7fc9043ffbfcc 0xf6fffc0001ffffcc

def z678 : W := mkw 0x202e2d3e163be155 0xbf7e7c7e3e7fe3ff

def z679 : W := mkw 0x0000001616104055 0x0000003e0e000000

def z680 : W := mkw 0x1400049043ffbfcc 0x0400000001ffffcc

def z681 : W := mkw 0x1ae76a4121499322 0x004660403041c333

def z682 : W := mkw 0x00c142c001c012a0 0xdcc1e3c001c03ff0

def z683 : W := mkw 0x0000049042b024cc 0xfd819fb1cfb03ccc

def z684 : W := mkw 0x0000001000100040 0xac000030003000c0

def z685 : W := mkw 0x200803e8008200a0 0x0000038000000000

def z686 : W := mkw 0x43ef6b6dbc000000 0x094663fffe000000

def z687 : W := mkw 0x051abdb4deb62ccc 0xffffffffffbe3ccc

def z688 : W := mkw 0x08d1d6c161e43eaa 0xfff9ffc1f1fe3fff

def z689 : W := mkw 0x20c803fa01d240f0 0xccc003fe01c000f0

def z690 : W := mkw 0x1ad3fec161e4bfaa 0xddc1ffc1f1c03fff

def z691 : W := mkw 0x000004120230e155 0x000000000031c000

def z692 : W := mkw 0x08c142416140162a 0x1141e041f0403f3f

def z693 : W := mkw 0x00c0024000000000 0xc8c003c000000000

def z694 : W := mkw 0x08c142c161c016aa 0xdd818381c1803ccc

def z695 : W := mkw 0x00022c161630e155 0x29061c7e3e31c0ff

def z696 : W := mkw 0x0d1895b0cbf63eee 0xffb99fb1cffe3fff

def z697 : W := mkw 0x73ffffffbdfffbf0 0xfffffffffffffff0

def z698 : W := mkw 0x00022c161630e155 0x24061c3e0e71e3ff

def z699 : W := mkw 0x050805b0cab62ccc 0x0d0003b1cfbe3ccc

def z700 : W := mkw 0x00022c041620a105 0xb9467c7e3e00230f

def z701 : W := mkw 0x0000040002202004 0x11001c000e00200c

def z702 : W := mkw 0x000004120230e155 0xbd001c300e71e3ff

def z703 : W := mkw 0x00c1400000000000 0xd0c1e00000000000

def z704 : W := mkw 0x080002c1608004aa 0x9d4063c1f04023ff

def z705 : W := mkw 0x37fffffacbfffffc 0xffffffffcffffffc

def z706 : W := mkw 0x02f7fc000020a100 0xf6fffc000071e300

def z707 : W := mkw 0x1213fc041424bb00 0x1101fc003e003f00

def z708 : W := mkw 0x051895308a362844 0xffb99fb1cfbe3c00

def z709 : W := mkw 0x280803ff769244ff 0x090003fffe0000ff

def z710 : W := mkw 0x533ebd3e9e3de955 0x223e1c3e0e3fc000

def z711 : W := mkw 0x28c142c161cb16aa 0xddc1e3c1f1ce3fff

def z712 : W := mkw 0x000805b042b224cc 0xffb99fb1cfbe3ccc

def z713 : W := mkw 0x051895b0cab62ccc 0xf6b99fb1cfbe3c00

def z714 : W := mkw 0x24ec03fa43db44fc 0xeefe03fe01ffc0fc

def z715 : W := mkw 0x43fffb6dbc000000 0x5bb9fffffe000000

def z716 : W := mkw 0x280803fa409244fa 0x080003fe000000ff

def z717 : W := mkw 0x1af7fe41216dbb22 0xfffffc4031ffffff

def z718 : W := mkw 0x12f7fc04156dbb00 0xf6fffc3e0fffff00

def z719 : W := mkw 0x17ef69b0cbdb97cc 0x094663b1ce41c3cc

def z720 : W := mkw 0x240803fa429244fc 0x080003fe000000fc

def z721 : W := mkw 0x63fffb6dbd490020 0xfbfffffffe000000

def z722 : W := mkw 0x43dbfb6dbc000000 0xd9c1fffffe000000

def z723 : W := mkw 0x12f5d016175d5a55 0x4bb9807e3f8e1cff

def z724 : W := mkw 0x53fffb6dbd4d1a00 0xffffffffffffdc00

def z725 : W := mkw 0x202c03fa01db40f0 0x2e3e03fe01ffc0f0

def z726 : W := mkw 0x4b3eb9acddc016aa 0x263e1c3e0fc03fff

def z727 : W := mkw 0x0dd9d771ab763a66 0x22787c703e7e0333

def z728 : W := mkw 0x05109480caa42c8c 0xffb99f81cfbe3ccc

def z729 : W := mkw 0x1713fc04de24bf0d 0x1101fc01fe003f0f

def z730 : W := mkw 0x080002c1608004aa 0xddc1e3c1f1c03fff

def z731 : W := mkw 0x12d3fc041764bb05 0xddc1fc403fc03fff

def z732 : W := mkw 0x6313f897bddb40f0 0x1501fc01ffffc0f0

def z733 : W := mkw 0x08c142c161c016aa 0x44c1e3c1f1c03fff

def z734 : W := mkw 0x0010940000242800 0xf6ff9c0001fffc00

def z735 : W := mkw 0x43fdd77baa30e155 0x46b98381c071e3ff

def z736 : W := mkw 0x1236bc00002da900 0x263e1c0001bffc00

def z737 : W := mkw 0x12f5d400016dbb00 0x42b9800001bfdc00

def z738 : W := mkw 0x03fff9249c000000 0xfbfffffffe000000

def z739 : W := mkw 0x00e5401201595250 0xffffe07e31ffffff

def z740 : W := mkw 0x051895b0cab62ccc 0x5bb99fb1cf8e3ccc

def z741 : W := mkw 0x12f7fc00016dbb00 0x56b9fc0001ffff00

def z742 : W := mkw 0x00e4000001490000 0xf6ff800001fffc00

def z743 : W := mkw 0x5af7fe4d356dbb22 0xf6fffc4e31ffff33

def z744 : W := mkw 0x08c943f361d256fa 0xffffe3fff1ffffff

def z745 : W := mkw 0x20ec03fa01db40f0 0xfefe63fe01ffe3f0

def z746 : W := mkw 0x1212bc041624a905 0x00001c000e000000

def z747 : W := mkw 0x1a36bec160adadaa 0x2b3e1fc1f03fc0ff

def z748 : W := mkw 0x12f7fc00016dbb00 0xfffffc0001ffffcc

def z749 : W := mkw 0x43fffb6dbc000000 0xfffffffffe0020cc

def z750 : W := mkw 0x433ffb6dbc000000 0x3b3ffffffe000000

def z751 : W := mkw 0x2ded43fbebdb56fe 0xffffe3ffffffffff

def z752 : W := mkw 0x431bfb6dbc000000 0xb947fffffe000000

def z753 : W := mkw 0x00ed436921491200 0xffffe3fff1ffff00

def z754 : W := mkw 0x051895b0cab62ccc 0xeeb99fb1cfbe1cc0

def z755 : W := mkw 0x00e402d201d940f0 0xeefe03fe01ffc0f0

def z756 : W := mkw 0x1236bc00016dbb00 0x223e1c0001bfdc00

def z757 : W := mkw 0x12f7fc01216dbb00 0xf7fffc01f1ffff00

def z758 : W := mkw 0x12f6bc00016dbb00 0xe6fe1c0001ffff00

def z759 : W := mkw 0x1212bc041624a905 0x11007c003e00230f

def z760 : W := mkw 0x001094000024a900 0xf6b99c0001ffff00

def z761 : W := mkw 0x202c013a001b4050 0xe6be003e01bfc000

def z762 : W := mkw 0x28ed43fb61db56fa 0x62bf83bfc1bfdc00

def z763 : W := mkw 0x1237fc00002dbb00 0xf6bffc0001bfff00

def z764 : W := mkw 0x5213fc053424bb00 0x1001fc0030003f00

def z765 : W := mkw 0x52e76a4f3549d311 0x0046604e3041c333

def z766 : W := mkw 0x12f7fc00016dbb00 0x46ffe00001ffff00

def z767 : W := mkw 0x080142c1608016aa 0x9d41e3c1f0403fff

def z768 : W := mkw 0x20ec013a015b4050 0x227e003e007fc000

def z769 : W := mkw 0x53fffb6dbd499300 0xffffffffffffc300

def z770 : W := mkw 0x000228161610c155 0xb9467c7e3e41c3ff

def z771 : W := mkw 0x08c142c1608016aa 0xd9c1e3c1f0003fff

def z772 : W := mkw 0x051895b0cab62ccc 0x6bb99fb1cfbe1ccc

def z773 : W := mkw 0x00ef6b6d34000000 0xfbfffffffe000000

def z774 : W := mkw 0x250801baca9244dc 0x090003bfce0000cc

def z775 : W := mkw 0x20ec037a015b4070 0x223e003e003fc000

def z776 : W := mkw 0x28ec03fb61db44fa 0xeefe03ffc1ffc0f0

def z777 : W := mkw 0x433ebb6dbc000000 0x223e1fbfce000000

def z778 : W := mkw 0x41fc936dbc000000 0xfbff9ffffe000000

def z779 : W := mkw 0x2400049242bf6cdc 0x0400000001bffccc

def z780 : W := mkw 0x5108076dbd6dbb00 0x0d0003ffffffff00

def z781 : W := mkw 0x08c142c161c016aa 0x1941e3c1f0403fff

def z782 : W := mkw 0x20ec03fa01db40f0 0xfffe1ffe0fffc0f0

def z783 : W := mkw 0x01fdd369a8000000 0xfbfffffffe000000

def z784 : W := mkw 0x20ec03ea01cb40b0 0xe6fe03ce01ffc030

def z785 : W := mkw 0x4bfffb6dbd401222 0xfbfffffffe000000

def z786 : W := mkw 0x53fffb6dbd4d1a00 0xffffffffffce3f00

def z787 : W := mkw 0x202c01ba009b40d0 0xeefe03fe01ffc0f0

def z788 : W := mkw 0x00e4024801490000 0xe6fe004e01ffc000

def z789 : W := mkw 0x12f5d000014d1a00 0x62bf800001bfdc00

def z790 : W := mkw 0x08c36ed777f0f7ff 0x60879fbfcfb1dc00

def z791 : W := mkw 0x52f7fc0c156dbb00 0xf6fffc0e01ffff00

def z792 : W := mkw 0x25ec03fa8bdb40f4 0xeefe03fe0fffc0f0

def z793 : W := mkw 0x08e542d361d956fa 0xffffe3fff1ffffff

def z794 : W := mkw 0x12f7fc00036dbb05 0xf6fffc0001ffff0f

def z795 : W := mkw 0x12f7fc04176dbb05 0xfffffc403fffffff

def z796 : W := mkw 0x0800008041c016aa 0xddc1e3c1f1c03fff

def z797 : W := mkw 0x53fffb6dbd499300 0xffffffffffc1ff00

def z798 : W := mkw 0x433ebb6dbc000000 0xfbbf9ffffe000000

def z799 : W := mkw 0x43fffb6dbd490000 0xfbffffffff8e0000

def z800 : W := mkw 0x202c03fa009b40f0 0xeebe03fe01bfc0f0

def z801 : W := mkw 0x051ab9a6dc86cd99 0x42ffe3cff1cfdf33

def z802 : W := mkw 0x43fffb6dbc000000 0xfffffffffe4000f0

def z803 : W := mkw 0x20ec03e801cb00a0 0xeefe03fe01ffc000

def z804 : W := mkw 0x0d13fc05fe24bf0f 0x1101fc01fe003f0f

def z805 : W := mkw 0x0c00049243f6ffff 0x0400000001ffffff

def z806 : W := mkw 0x3400049243fffffc 0x0400000001fffffc

def z807 : W := mkw 0x25f4964acb6d6c3c 0x11479c4fce41fc3c

def z808 : W := mkw 0x450803fffe9244dd 0x090003fffe0000ff

def z809 : W := mkw 0x011ab9249c000000 0xfbbf9fbfce000000

def z810 : W := mkw 0x051895b2cab66cdd 0xffb99fb1cfbe3cff

def z811 : W := mkw 0x28ec03fb61db44fa 0xfffe63fff1ffe3ff

def z812 : W := mkw 0x20ec03fa01db40f0 0x2a7e03fe007fc0f0

def z813 : W := mkw 0x20ed43fa41db56f8 0xffffe3ffc1fffffc

def z814 : W := mkw 0x011895a0c8a42c88 0xffb99fb1cfbe3ccc

def z815 : W := mkw 0x43fffb6dbd401200 0xfbffffffff801c00

def z816 : W := mkw 0x28ed43fb61db56fa 0xeeff83ffc1ffffff

def z817 : W := mkw 0x12f7fc00016dbb00 0xf6fffc4031ffff33

def z818 : W := mkw 0x00022c161630e155 0xfffe7c7e3fffe3ff

def z819 : W := mkw 0x08c142c161c016aa 0xfdc1fff1ffc03fff

def z820 : W := mkw 0x1236bc00002da900 0x62bf9c0001bfdc00

def z821 : W := mkw 0x43fff92c9c000000 0xfbffffbfce000000

def z822 : W := mkw 0x28ed43fb61db56fa 0xeeffe3fff1ffdff3

def z823 : W := mkw 0x252c013a8a1b4054 0x223e003e0e3fc000

def z824 : W := mkw 0x43fdd36dbc000000 0xfbb99ffffe000000

def z825 : W := mkw 0x000801b2409244d8 0xffffe3fff1ffffff

def z826 : W := mkw 0x08e542c161c916aa 0xddc7e3c1f1c1ffff

def z827 : W := mkw 0x28ed43fa41db56fa 0xfeffe3fe01ffffff

def z828 : W := mkw 0x0400049242b66cdd 0x0400000001be3cff

def z829 : W := mkw 0x0d1895b0cab62cee 0xffb99fb1cfbe3cff

def z830 : W := mkw 0x6ae76a4f35495232 0x0046604e3041c333

def z831 : W := mkw 0x20ed43fb21db40f0 0xeefe63fe31ffc0f0

def z832 : W := mkw 0x28ec03fb61db44fa 0xffff83fff1fffcff

def z833 : W := mkw 0x12e76c00016dbb00 0xe6fe600001ffff00

def z834 : W := mkw 0x43fffb6dbc000000 0xfffffffffe402300

def z835 : W := mkw 0x00e4001201594050 0xe6fe003e01ffc000

def z836 : W := mkw 0x00d3fc000164bb00 0xf6fffc0001ffff00

def z837 : W := mkw 0x12f7fc00016dbb00 0x72bffc0001bfff00

def z838 : W := mkw 0x12f7fc00002da900 0xf6fffc0001bffc00

def z839 : W := mkw 0x12f7fc00016dbb00 0x267e7c0001ffff00

def z840 : W := mkw 0x17f7fc008b6dbb04 0xf6fffc000fffff00

def z841 : W := mkw 0x2dfdd3e9e9cf1eaa 0x42b98381c18e1c00

def z842 : W := mkw 0x4bfffb6dbc001202 0xfbfffffffe000303

def z843 : W := mkw 0x28e542cb61c956ba 0xffffe3cff1ffffff

def z844 : W := mkw 0x251895b2cab66cfc 0xffb99fb1cfbe3cfc

def z845 : W := mkw 0x46e76edd76b62ccc 0x0446604e31be3ccc

def z846 : W := mkw 0x2dec03fbebdb44fe 0xeffe03ffffffc0ff

def z847 : W := mkw 0x28ed43fb21db52f2 0xffffe3fff1ffc3f3

def z848 : W := mkw 0x5ae76a4d35499322 0x0046604e3041c333

def z849 : W := mkw 0x43ef6b6dbc000000 0xb9467ffffe000000

def z850 : W := mkw 0x08c142c161c016aa 0xfdc7e3fff1c03fff

def z851 : W := mkw 0x20e4000a01494010 0xe6fe000e01ffc000

def z852 : W := mkw 0x4713fc05fe24ad0d 0x1101fc01fe003f0f

def z853 : W := mkw 0x2d0803fbea9244fe 0x090003fffe0000ff

def z854 : W := mkw 0x72e76a4f3549d330 0x0046604e3041c330

def z855 : W := mkw 0x20ec013a001b4050 0xe2fe003e003fc000

def z856 : W := mkw 0x051895b0cab62ccc 0x57b99f81cfbe3ccc

def z857 : W := mkw 0x000228061400c111 0xbd467c7e3e41e3ff

def z858 : W := mkw 0x0d0803f7fe9244ff 0x090003fffe0000ff

def z859 : W := mkw 0x12f7fc00016dbb00 0xf2fffc0001bfdc00

def z860 : W := mkw 0x00e40400016d2800 0xe6fe000001fffc00

def z861 : W := mkw 0x051895b2cab66cdc 0xffbf9fbfcfbffccc

def z862 : W := mkw 0x051895b0cab62ccc 0x73b99fb1cfbe3c0c

def z863 : W := mkw 0x12f7fc04156dbb00 0xfffffc7e3fffffff

def z864 : W := mkw 0x20ec03fa01db40f0 0xeefe03fe01ffe3ff

def z865 : W := mkw 0x0400049242b6eddd 0x0400000001bffccc

def z866 : W := mkw 0x00022c161634e955 0xbd467c7e3fffffff

def z867 : W := mkw 0x251895bacab66cdc 0xffb99fbfcfbe3ccc

def z868 : W := mkw 0x20ec03fa01db40f0 0xeefe63fe31ffc3f3

def z869 : W := mkw 0x20ec01ba01db40f0 0xe6fe003e01ffc0f0

def z870 : W := mkw 0x051895b2cab6eddd 0xfff9fff1ffffffff

def z871 : W := mkw 0x02f7fc000024a900 0xf6fffc0001ffff00

def z872 : W := mkw 0x051895b0cab62ccc 0xfff99ff1cffe3cfc

def z873 : W := mkw 0x20ee2fec17eba1a5 0x53b87f803f8e230f

def z874 : W := mkw 0x28ed43fb61db56fa 0xeefe63fe31ffffff

def z875 : W := mkw 0x00c803f201d240f0 0xeefe03fe01ffc0f0

def z876 : W := mkw 0x12f7fc00016dbb00 0x66bf9c0001ffff00

def z877 : W := mkw 0x20e402ca01c940b0 0xeefe03ce01ffc0f0

def z878 : W := mkw 0x5313fc05bc24a900 0x1101fc01fe000000

def z879 : W := mkw 0x12f7fe41216dbb00 0xf6fffc4031ffff00

def z880 : W := mkw 0x20ec03fa009b40f0 0xeafe03fe003fc0f0

def z881 : W := mkw 0x282d413b601b565a 0x333fe03ff03fff0f

def z882 : W := mkw 0x20ec03fa01db40f0 0xe6fe03be01ffc000

def z883 : W := mkw 0x1800049243fdffff 0x0400000001ffffff

def z884 : W := mkw 0x433ebb6dbc000000 0xbb7e7ffffe000000

def z885 : W := mkw 0x00022c161630e155 0x19467c7e3e41e3ff

def z886 : W := mkw 0x650803fffe9244fc 0x090003fffe0000fc

def z887 : W := mkw 0x28ed43fb21db52f2 0xeefe03fe01ffc0f0

def z888 : W := mkw 0x2800049243fbf7ff 0x0400000001ffffff

def z889 : W := mkw 0x051891a0c8860c88 0x53b99f81cf8e1c00

def z890 : W := mkw 0x1400049243ffffdd 0x0400000001ffffff

def z891 : W := mkw 0x20ec03fa009b40d0 0xeefe03fe01bfc0c0

def z892 : W := mkw 0x690803fffc9244fa 0x090003fffe0000ff

def z893 : W := mkw 0x00349400002d2800 0xf6bf9c0001bffc00

def z894 : W := mkw 0x12f7fe41216dbb00 0xf6ffff81c1ffff00

def z895 : W := mkw 0x20ed43fb21db40f0 0xeeff83ffc1ffc0f0

def z896 : W := mkw 0x0118912088000000 0xfbff9fffce000000

def z897 : W := mkw 0x0002281614104050 0xbd467c7e3e71e3ff

def z898 : W := mkw 0x011895b088b628c0 0xffb99fb1cfbe3cc0

def z899 : W := mkw 0x202c013a001b4050 0xeabe03be003fc000

def z900 : W := mkw 0x6bfdd3e9e9cb16aa 0x42b98381c18e1c00

def z901 : W := mkw 0x43fffb6dbc000000 0x6bbf9ffffe000000

def z902 : W := mkw 0x20ec03fa41db44f8 0xeffe03ffc1ffc0fc

def z903 : W := mkw 0x12f7fc04156dbb00 0xf7fffc003fffff00

def z904 : W := mkw 0x12f7fe40016dbb20 0xf6fffc4001ffff30

def z905 : W := mkw 0x43fffb6dbd491200 0xffffffffffffff00

def z906 : W := mkw 0x53d3fe45bd64bb00 0xddc1ffc1ffc03f00

def z907 : W := mkw 0x12f7fc00016dbb00 0xe6ff9c0001ffdc00

def z908 : W := mkw 0x41d9d36dbc000000 0xfbf9fffffe000000

def z909 : W := mkw 0x4bfffb6dbc000022 0xfbfffffffe000033

def z910 : W := mkw 0x20ed43fa01db40f0 0xfeffe3fe01ffc0f0

def z911 : W := mkw 0x200803fa009240f0 0xeefe03fe01ffc0f0

def z912 : W := mkw 0x42e76a4d34000000 0xf9c7fffffe000000

def z913 : W := mkw 0x2024000a00094010 0x223e000e003fc000

def z914 : W := mkw 0x20ec03fa01db40f0 0x62fe03fe01ffc030

def z915 : W := mkw 0x32ed43fa01db52f0 0xeefe03fe01ffc0f0

def z916 : W := mkw 0x12f7fe41216dbb00 0xffffffc1f1ffffff

def z917 : W := mkw 0x00ec03e801c900a0 0xeefe03fe01ffc0f0

def z918 : W := mkw 0x28ed43fb21db52f2 0xfffe63fe31ffe3ff

def z919 : W := mkw 0x20ec03fa01db40f0 0xfeff83fe01fffcf0

def z920 : W := mkw 0x051895b0cab62ccc 0xfff9ffb1cffe3fcc

def z921 : W := mkw 0x53f7fe45bd6dbb00 0xffffffc1ffffff00

def z922 : W := mkw 0x12f7fc00016dbb00 0x62fffc0001ffdf00

def z923 : W := mkw 0x53fffb6dbd4d9b00 0xfbffffffffcfdf00

def z924 : W := mkw 0x0512bc84dea4ad8d 0xddc1ffc1ffc03fff

def z925 : W := mkw 0x20ed43fb21db40f0 0xffffe3fff1ffe3ff

def z926 : W := mkw 0x28ec03fa41db44fa 0xeefe03fe01ffc0ff

def z927 : W := mkw 0x20ec037a015b4070 0xae7e007e007fc0f0

def z928 : W := mkw 0x12f7fc00016dbb00 0xf7fffc0031ffff0f

def z929 : W := mkw 0x431abb6dbc000000 0x09001ffffe000000

def z930 : W := mkw 0x250803fede9244fd 0x090003fffe0000ff

def z931 : W := mkw 0x050801b6de9244dd 0x090003bfce0000cc

def z932 : W := mkw 0x431bfb6dbc000000 0xfbb9fffffe000000

def z933 : W := mkw 0x08e542c161c016aa 0xffffe3c1f1c03fff

def z934 : W := mkw 0x0512bc049e24a905 0x11007c003e00230f

def z935 : W := mkw 0x20ec036a01494030 0xeefe03fe01ffc030

def z936 : W := mkw 0x43fffb6dbc008101 0xfbfffffffe000303

def z937 : W := mkw 0x000801b2009240d0 0xeebe03be01bfc0c0

def z938 : W := mkw 0x280803fb609244fa 0x080003ffc00000f0

def z939 : W := mkw 0x202c01ba01db40f0 0xeebe03be01ffc0f0

def z940 : W := mkw 0x1ae76a473549d333 0x0046604e3041c333

def z941 : W := mkw 0x00c1424121401200 0xddc1e3c1f1c03fff

def z942 : W := mkw 0x080140816080168a 0xddc1e3c1f1c03fff

def z943 : W := mkw 0x253ebd3e9e3fe955 0x223e1c3e0e3fc000

def z944 : W := mkw 0x0010949042b42ccc 0xffb99fb1cfbe3ccc

def z945 : W := mkw 0x02f7f80001491200 0xf6fffc0001ffff00

def z946 : W := mkw 0x00022c041420a100 0xbd467c7e3e71e3ff

def z947 : W := mkw 0x050801b2ca9244dc 0x090003ffce0000fc

def z948 : W := mkw 0x0400049242b66cdc 0x0400000001fffcfc

def z949 : W := mkw 0x43fffb6dbc000000 0x1947fffffe000000

def z950 : W := mkw 0x202c01ba009b40f0 0x223e003e003fc0f0

def z951 : W := mkw 0x1213fc041424bb01 0x1001fc0030003f03

def z952 : W := mkw 0x5b13fc05fc24bf0a 0x1101fc01fe003f0f

def z953 : W := mkw 0x0000041202306054 0xbd467c7e3e71e3ff

def z954 : W := mkw 0x173ebd369e3fe955 0x223e1c3e0e3fc000

def z955 : W := mkw 0x20ec03fa01db40f0 0xeafe03fe01bfc000

def z956 : W := mkw 0x051895b0cab6adcd 0xffb99fb1cfbe3fcf

def z957 : W := mkw 0x28ec03fa01db52f2 0xeefe03fe01ffc3f3

def z958 : W := mkw 0x12f7fc00016dbb00 0xfefffc7e01ffff00

def z959 : W := mkw 0x202c01ba009b40d0 0x263e003e01bfc0c0

def z960 : W := mkw 0x202c03fa009b40f0 0x223e03be003fc000

def z961 : W := mkw 0x28ed437b215b5272 0x227e607e307fc333

def z962 : W := mkw 0x051895b0cab62ccc 0x66b99fb1cfbe3ccc

def z963 : W := mkw 0x43fffb6dbc000000 0xfffffffffe71c000

def z964 : W := mkw 0x43d3fa45bc000000 0xf9c7fffffe000000

def z965 : W := mkw 0x051895b0cab62ccc 0xffff9fb1cffffccc

def z966 : W := mkw 0x200803fa409244f8 0x090003ffc00000fc

def z967 : W := mkw 0x0800049242b0e5ff 0x040000000071e3ff

def z968 : W := mkw 0x013c912888000000 0xfbbf9fbfce000000

def z969 : W := mkw 0x0002280414000000 0xf9c7fffffe000000

def z970 : W := mkw 0x051895b0cab62ccc 0xfff9fff1ffbe3ccc

def z971 : W := mkw 0x12f7fc04176dbb05 0xfffffc7e3fffff0f

def z972 : W := mkw 0x0512bc049e24a905 0x00001c000e000000

def z973 : W := mkw 0x12f7f800014d1a00 0xf6fffc0001ffdc00

def z974 : W := mkw 0x433ff92dbc000000 0xfbbfffbffe000000

def z975 : W := mkw 0x43fffb6dbc008100 0xfbfffffffe41c300

def z976 : W := mkw 0x52f7fc05356dbb00 0xf6fffc0031ffff00

def z977 : W := mkw 0x011891b0c89204c8 0xffb99fb1cfbe3ccc

def z978 : W := mkw 0x28ed43fb61db44fa 0xffffe3fff1ffc0ff

def z979 : W := mkw 0x0000049242b0e5dd 0x0400000001f1ffff

def z980 : W := mkw 0x1af7fe41216dbb22 0xffffffc1f1ffff33

def z981 : W := mkw 0x43fffb6dbc000000 0xfbbf9fbfce000000

def z982 : W := mkw 0x43fffb6dbc000000 0xfbfffffffe0000ff

def z983 : W := mkw 0x200801b201db40f0 0xeefe03fe01ffc0f0

def z984 : W := mkw 0x08e542c161c916aa 0xdff9e3c1f1ce3fff

def z985 : W := mkw 0x20ec037a001b4050 0x62be03be003fc000

def z986 : W := mkw 0x28e5424b21495232 0xf6ffe04e31ffff33

def z987 : W := mkw 0x08c142c161c916aa 0xddc1e3c1f1ffffff

def z988 : W := mkw 0x12349400016dbb00 0x0638000001ffff00

def z989 : W := mkw 0x0802288455c016aa 0xbd467c7e3fc03fff

def z990 : W := mkw 0x051895b2cab6eddd 0xffff9fffcfffffff

def z991 : W := mkw 0x43fffb6dbc000000 0xeaff9fffce000000

def z992 : W := mkw 0x53f7fc01a96dbb00 0xf6fffc01c1ffff00

def z993 : W := mkw 0x10000400016dbb00 0xe6b8000001ffff00

def z994 : W := mkw 0x20ed413a015b5250 0xf6ffe03e01ffff00

def z995 : W := mkw 0x12f7fc00036dbb04 0xf7fffc000fffff0c

def z996 : W := mkw 0x051891a0c8860c88 0x62b99fb1cf8e1c00

def z997 : W := mkw 0x20e4009201db40f0 0xeefe007e01ffc0f0

def z998 : W := mkw 0x00022c161630e155 0x29467c7e3e71c3ff

def z999 : W := mkw 0x21ec03fa89db40f0 0xeffe03ffcfffc0f0

def z1000 : W := mkw 0x41cb6b6dbc000000 0xf9c7fffffe000000

def z1001 : W := mkw 0x051895a0c8a62c88 0xffb99fb1cfbe3c00

def z1002 : W := mkw 0x00022c161630e155 0x24467c7e3e71e3ff

def z1003 : W := mkw 0x20e402da01db40f0 0xe6fe004e01ffc0f0

def z1004 : W := mkw 0x12e7680001499300 0xf6ffe00001ffff00

def z1005 : W := mkw 0x10109400002da900 0xf6b99c0001bffc00

def z1006 : W := mkw 0x00ec012801490000 0xe6fe003e01ffc000

def z1007 : W := mkw 0x12f7fe45356dbb00 0xffffffffffffff00

def z1008 : W := mkw 0x10109400016dbb00 0x26381c0001ffff00

def z1009 : W := mkw 0x20ed437b201b4050 0xfbffe3fff03fc000

def z1010 : W := mkw 0x0012bc000024a900 0xf6bf9c0001bffc00

def z1011 : W := mkw 0x051895b2cab6eddd 0xffb99fb1cfbffccc

def z1012 : W := mkw 0x43fffb6dbc000000 0x2b7e7ffffe000000

def z1013 : W := mkw 0x43fffb6dbc000000 0x73bfffbffe000000

def z1014 : W := mkw 0x12f7fc00016dbb00 0xfffffc4031ffff00

def z1015 : W := mkw 0x410a2b6dbc000000 0x19007ffffe000000

def z1016 : W := mkw 0x00c146532230e155 0xddc1e3c1f071e3ff

def z1017 : W := mkw 0x202c01ba01db40f0 0x223e003e01bfc000

def z1018 : W := mkw 0x5bfffb6dbd499322 0xfbfffffffe41c333

def z1019 : W := mkw 0x62ed43fb21db40f0 0xeefe03fe01ffc0f0

def z1020 : W := mkw 0x20ec03fa01db40f0 0x66be03be01ffc0f0

def z1021 : W := mkw 0x051895a0caa62c8c 0xdfb99f81cf8e3ccc

def z1022 : W := mkw 0x00ec01b201db40d0 0xeefe03fe01ffc0f0

def z1023 : W := mkw 0x43fffb6dbc000000 0xfbfffffffe00230f

def z1024 : W := mkw 0x0008013200124050 0x223e003e003fc000

def z1025 : W := mkw 0x1213fc041624bb05 0x1001fc000e003f00

def z1026 : W := mkw 0x12f7fc00016dbb00 0xffffff81c1ffff00

def z1027 : W := mkw 0x4bfffb6dbd401222 0xffffffffffc03f33

def z1028 : W := mkw 0x43fffb6dbc001200 0xfbfffffffe003f00

def z1029 : W := mkw 0x43fffb6dbc000000 0x62fffffffe000000

def z1030 : W := mkw 0x00e4000201494010 0xe6fe004e01ffc030

def z1031 : W := mkw 0x12f5d400016d3a00 0xf6ff9c0001fffc00

def z1032 : W := mkw 0x051895b0cab62ccc 0xffb99fb1cffe3fff

def z1033 : W := mkw 0x051895a0caa62c8c 0xfbb99fb1cf8e3c0c

def z1034 : W := mkw 0x321bfffa00b6fbf0 0x1801fffe00003ff0

def z1035 : W := mkw 0x1ad3fec577e4bfaf 0xddc1ffc1ffc03fff

def z1036 : W := mkw 0x250801b2ca9244fc 0x090003b1ce0000fc

def z1037 : W := mkw 0x47fffb6dbc060800 0xfbfffffffe0e0000

def z1038 : W := mkw 0x20ec013a015b4050 0x62be003e01bfc000

def z1039 : W := mkw 0x12f7fc00016dbb00 0xfffffc300fffff00

def z1040 : W := mkw 0x20ec01ba01db40d0 0xeefe03be01ffc0c0

def z1041 : W := mkw 0x00e76c000169b300 0xf6fffc0001ffff00

def z1042 : W := mkw 0x411abb6dbc000000 0xfbfffffffe000000

def z1043 : W := mkw 0x20ec03fa03db40f5 0xeefe03fe01ffc0ff

def z1044 : W := mkw 0x12f7f800014d9b00 0xe6ffe00001ffdf00

def z1045 : W := mkw 0x20ec037a015b4070 0xe6fe007e01ffc030

def z1046 : W := mkw 0x20ec03fa01db40f0 0xeebe03be01bfc0c0

def z1047 : W := mkw 0x0400049242b2e5dd 0x040000000071e3ff

def z1048 : W := mkw 0x5713fc05fe24bf0c 0x1101fc01fe003f0c

def z1049 : W := mkw 0x28e76a4f3549d333 0x0046604e3041c333

def z1050 : W := mkw 0x2c00049243ff7efe 0x0400000001ffffff

def z1051 : W := mkw 0x0000001200104050 0xeefe007e01ffc0f0

def z1052 : W := mkw 0x43febb6dbc000000 0xebfe1ffffe000000

def z1053 : W := mkw 0x5bd3fec5fde4bfaa 0xddc1ffc1ffc03fff

def z1054 : W := mkw 0x1a13fc057624bf0f 0x1101fc01fe003f0f

def z1055 : W := mkw 0x051891a0c8860c88 0xffb99fb1cf8e3ccc

def z1056 : W := mkw 0x00e5400001491200 0xe6ff800001ffdc00

def z1057 : W := mkw 0x050801b2ca9244dd 0x090003b1ce0000ff

def z1058 : W := mkw 0x051895a0caa62c8c 0x42b99f81cf8e1c00

def z1059 : W := mkw 0x28e542c961c916aa 0xddc1e3c1f1c03fff

def z1060 : W := mkw 0x12f5d400016dbb00 0xf6b99c0001ffff00

def z1061 : W := mkw 0x0118912088040800 0xfbb99fb1cf8e1c00

def z1062 : W := mkw 0x00022c161630e155 0xfdc7fffffe71e3ff

def z1063 : W := mkw 0x00022a4534000000 0xb9467ffffe000000

def z1064 : W := mkw 0x10240400016dbb00 0x263e000001ffff00

def z1065 : W := mkw 0x00c142c160800488 0xddc1e3c1f1c03fff

def z1066 : W := mkw 0x43fffb6dbc000000 0xfbfffffffe400333

def z1067 : W := mkw 0x20ec03fa01db40f0 0x6abe03fe01bfc0f0

def z1068 : W := mkw 0x051895b0cab62ccc 0xffb99ff1ffbe3cff

def z1069 : W := mkw 0x0024001200194050 0x223e003e003fc000

def z1070 : W := mkw 0x202c013a001b4050 0xa67e003e007fc000

def z1071 : W := mkw 0x051895b0cab62ccc 0xffff9fffcfbe3ccc

def z1072 : W := mkw 0x5bfdd3e9e9cd1eaa 0x42b98381c18e1c00

def z1073 : W := mkw 0x00e4000001491200 0xe6fe000001ffff00

def z1074 : W := mkw 0x011895308a342844 0xffb99fb1cfbe3ccc

def z1075 : W := mkw 0x051895b2cab66cdc 0xffb99fb1cffffcfc

def z1076 : W := mkw 0x433eb92c9c000000 0x2b3e1fbfce000000

def z1077 : W := mkw 0x12f7fe48016dbb00 0xf6fffc4e01ffff00

def z1078 : W := mkw 0x10109400016dbb00 0x46b9800001ffff00

def z1079 : W := mkw 0x08c142c161c016aa 0xfdc7e3c1f1f1ffff

def z1080 : W := mkw 0x25ec03facbdb44fc 0xffff83ffcffffcfc

def z1081 : W := mkw 0x00c1408041c01688 0xddc1e3c1f1c03fff

def z1082 : W := mkw 0x0024001200194050 0xae7e007e007fc0f0

def z1083 : W := mkw 0x63fffb6dbc0b0000 0xfbfffffffe0e0000

def z1084 : W := mkw 0x20ed43fa01db52f0 0xeefe63fe01ffc3f0

def z1085 : W := mkw 0x12f6bc00016da900 0xf6ff9c0001fffc00

def z1086 : W := mkw 0x433eb92c9c000000 0x62bf9fbfce000000

def z1087 : W := mkw 0x43fffb6dbc000000 0xf2ffffbfce000000

def z1088 : W := mkw 0x12f5d400016dbb00 0xd6f9e00001ffff00

def z1089 : W := mkw 0x43fffb6dbd401200 0xfbfffffffe400300

def z1090 : W := mkw 0x01dbfb65bc000000 0xfbfffffffe000000

def z1091 : W := mkw 0x12f5d400016dbb00 0xe6ff800001ffff00

def z1092 : W := mkw 0x202c013a001b4050 0x227e007e007fc030

def z1093 : W := mkw 0x04022c161636e955 0xbd467c7e3e7fe3ff

def z1094 : W := mkw 0x20ec03fa01db52f0 0xeefe03fe01fffff0

def z1095 : W := mkw 0x282c01ba41db56fa 0x263e003e01ffffff

def z1096 : W := mkw 0x43fffb6dbc000000 0xffffffffffbe0000

def z1097 : W := mkw 0x202c01ba009b40d0 0x2a3e03be003fc0c0

def z1098 : W := mkw 0x10f49400016dbb00 0xf6ff9c0001ffff00

def z1099 : W := mkw 0x051895b2cab66cdc 0xffffffffffffffff

def z1100 : W := mkw 0x051895b0cab62ccc 0xffb9ffb1ffbe3fcf

def z1101 : W := mkw 0x00e4000001490000 0xeefe007e01ffc000

def z1102 : W := mkw 0x202c037a001b4070 0x223e007e003fc030

def z1103 : W := mkw 0x282c03fb609b44fa 0x2b3e03fff03fc0ff

def z1104 : W := mkw 0x53fffb6dbc0d0800 0xfbfffffffe0e0000

def z1105 : W := mkw 0x202c03fa009b40f0 0xae7e03fe007fc0f0

def z1106 : W := mkw 0x12f5d000014d1a00 0xf6ffe00001ffff00

def z1107 : W := mkw 0x10d1d400016dbb00 0xf6f9fc0001ffff00

def z1108 : W := mkw 0x080142c161c016aa 0x1d01e3c1f1c03fff

def z1109 : W := mkw 0x20ec03fa03db40f4 0xeffe03fe0fffc0fc

def z1110 : W := mkw 0x08c142c161c016aa 0x5981e3c1f1803fff

def z1111 : W := mkw 0x00f5d400016d3a00 0xf6fffc0001ffff00

def z1112 : W := mkw 0x32f7fe48016dbb20 0xf6fffc0001ffff00

def z1113 : W := mkw 0x1236bc00016dbb00 0xb67e7c0001ffff00

def z1114 : W := mkw 0x53fffb6dbc041a00 0xfbfffffffe001c00

def z1115 : W := mkw 0x4118936dbc000000 0x19019ffffe000000

def z1116 : W := mkw 0x20ed43fb61db44f8 0xffffe3fff1fffcfc

def z1117 : W := mkw 0x53f7fc049d6dbb00 0xf6fffc000fffff00

def z1118 : W := mkw 0x00f6bc00016da900 0xf6fffc0001ffff00

def z1119 : W := mkw 0x12f7fc00016dbb00 0xf6fffc0001ffffff

def z1120 : W := mkw 0x051891b0c8960cc8 0xffb99fb1cfbe1cc0

def z1121 : W := mkw 0x43fffb6dbc000000 0xffffffffff803c00

def z1122 : W := mkw 0x53fffb6dbc009300 0xfbfffffffe000300

def z1123 : W := mkw 0x1213fc000024bb00 0xf6fffc0001ffff00

def z1124 : W := mkw 0x10e40400016dbb00 0x46b8000001ffff00

def z1125 : W := mkw 0x52f7fe4d356dbb00 0xfffffc7e3fffff00

def z1126 : W := mkw 0x202c013a001b4050 0xaa7e007e003fc000

def z1127 : W := mkw 0x12f7fc04156dbb01 0xf6fffc0031ffff03

def z1128 : W := mkw 0x20ec037a001b4050 0xeefe03fe007fc0f0

def z1129 : W := mkw 0x43fffb6dbc090000 0xfbfffffffe3fc000

def z1130 : W := mkw 0x10e54400016dbb00 0xf6ffe00001ffff00

def z1131 : W := mkw 0x2400049242b66cfc 0x0400000001be3cfc

def z1132 : W := mkw 0x52f7fe49216dbb00 0xf6fffc0001ffff00

def z1133 : W := mkw 0x53f7fc05bd6dbb00 0xfffffc7fffffff00

def z1134 : W := mkw 0x4118912c9c000000 0xfbb99fbfce000000

def z1135 : W := mkw 0x1ae542c161c916aa 0xddc1e3c1f1c03fff

def z1136 : W := mkw 0x53f7fc05bf6dbb05 0xf7fffc01ffffff0f

def z1137 : W := mkw 0x20ec03fa01db40f0 0x46fe03ce01ffc0f0

def z1138 : W := mkw 0x4ae542c961c016aa 0xddc1e3c1f1c03fff

def z1139 : W := mkw 0x43fdd369a8000000 0xfbff9fffce000000

def z1140 : W := mkw 0x20ed43fa01db52f0 0xffffe3fe31ffffff

def z1141 : W := mkw 0x202c01ba409b44d8 0xffbf83bfc1bffccc

def z1142 : W := mkw 0x41ee2b6dbc000000 0xfbfe7ffffe000000

def z1143 : W := mkw 0x20e4025a01594070 0xeefe007e01ffc0f0

def z1144 : W := mkw 0x28ec03fa41db56fa 0xeefe03fe01ffdcf0

def z1145 : W := mkw 0x20ed43fb21db52f0 0xffffe3fff1fffff0

def z1146 : W := mkw 0x00ec036800090000 0xeafe03fe003fc000

def z1147 : W := mkw 0x20ec03fa41db44f8 0xeeff83ffc1ffdcf0

def z1148 : W := mkw 0x051891b0ca960ccc 0xfbb99fb1cf8e1ccc

def z1149 : W := mkw 0x051895a0caa62c8c 0xf7b99f81cfbe3c0c

def z1150 : W := mkw 0x28ed43fb61db56fa 0xeffe63fff1ffc3ff

def z1151 : W := mkw 0x0801408161c016aa 0xdd81e381f1c03fff

def z1152 : W := mkw 0x12f7fe40016dbb00 0xfeffffc001ffff00

def z1153 : W := mkw 0x12f7fc04176dbb05 0xf6fffc000fffff00

def z1154 : W := mkw 0x28ec03fb61db56fa 0xeffe03fff1ffffff

def z1155 : W := mkw 0x202c01ba01db40f0 0xae7e007e01ffc0f0

def z1156 : W := mkw 0x25ec03fac9db44f8 0xeefe03ffc1ffc0f0

def z1157 : W := mkw 0x43fffb6dbd400020 0xfbfffffffe400030

def z1158 : W := mkw 0x1af7fc01216dbb02 0xf6fffc0031ffff03

def z1159 : W := mkw 0x28ed43fb21db52f2 0xfeffe3fe31fffff3

def z1160 : W := mkw 0x08ed43e961c916aa 0xffffe3fff1ffffff

def z1161 : W := mkw 0x250803fac89244f8 0x080003ffc00000f0

def z1162 : W := mkw 0x0512bc04de24ad0d 0x11019c01ce003c0c

def z1163 : W := mkw 0x1236bc00016dbb00 0xf6bf9c0001ffff00

def z1164 : W := mkw 0x00f49000014d0800 0xe6ff800001ffdc00

def z1165 : W := mkw 0x13f7fc00896dbb00 0xf7fffc01cfffff00

def z1166 : W := mkw 0x28ec03fa41db56fa 0xfffe63fe31ffffff

def z1167 : W := mkw 0x52f7fe4d356dbb00 0xffffffcff1ffff00

def z1168 : W := mkw 0x05189520ca242c0c 0xffb99fb1cfbe3c0c

def z1169 : W := mkw 0x4108036dbc000000 0xb9001ffffe000000

def z1170 : W := mkw 0x20ec03fa41db44f8 0xffffe3fff1ffffff

def z1171 : W := mkw 0x1236bc00002da900 0xf6fffc0001ffff00

def z1172 : W := mkw 0x02f7fa4534000000 0xfbfffffffe000000

def z1173 : W := mkw 0x28ed43fb61db56fa 0xefff83fff1ffdcff

def z1174 : W := mkw 0x4118936dbc000000 0x2b381ffffe000000

def z1175 : W := mkw 0x1213fc00016dbb00 0xf6b9fc0001ffff00

def z1176 : W := mkw 0x1af7fc00016dbb22 0xf6fffc0001ffff33

def z1177 : W := mkw 0x202c013a001b4050 0xbf7e607e307fe3ff

def z1178 : W := mkw 0x20ec013a015b4050 0xeefe007e01ffc0f0

def z1179 : W := mkw 0x20ec03fa01db40f0 0xffff83ffc1ffc0f0

def z1180 : W := mkw 0x2400049243ffedfd 0x0400000001ffffff

def z1181 : W := mkw 0x28ed43fb61db56fa 0xffff83ffc1fffcfc

def z1182 : W := mkw 0x051895b2cab66cdc 0xffb99fffcfbe3cfc

def z1183 : W := mkw 0x20ec037a015b4070 0xeafe03fe007fc030

def z1184 : W := mkw 0x202c013a001b4050 0x263e003e007fc0f0

def z1185 : W := mkw 0x00ec03f801db00c0 0xeefe03fe01ffc0c0

def z1186 : W := mkw 0x0118936888000000 0xfbb99fffce000000

def z1187 : W := mkw 0x20ec037a015b4050 0xeefe03fe01ffc000

def z1188 : W := mkw 0x28ed43fb61db56fa 0xffffe3fff1ffdcf0

def z1189 : W := mkw 0x01febb6c9c000000 0xfbfffffffe000000

def z1190 : W := mkw 0x20e4024a01494030 0x227e004e007fc030

def z1191 : W := mkw 0x473ebd3e9e36e955 0x223e1c3e0e3fc000

def z1192 : W := mkw 0x43fffb6dbd400000 0xffffffffffc00000

def z1193 : W := mkw 0x12f7fc00016dbb00 0xfefffc4001fffff0

def z1194 : W := mkw 0x433eb92c9c000000 0xfbfffffffe000000

def z1195 : W := mkw 0x08c142416000160a 0xddc1e3c1f0403fff

def z1196 : W := mkw 0x20ec037a001b4050 0x227e007e003fc000

def z1197 : W := mkw 0x10e40000014d1a00 0xe6fe000001ffdc00

def z1198 : W := mkw 0x010a29249c000000 0xb9467ffffe000000

def z1199 : W := mkw 0x00109400016d2800 0xf6b99c0001fffc00

def z1200 : W := mkw 0x1012bc00016dbb00 0xf6fffc0001ffff00

def z1201 : W := mkw 0x202c01ba009b40d0 0x62be03be01bfc000

def z1202 : W := mkw 0x4bfffb6dbd401222 0xfffffffffe4023ff

def z1203 : W := mkw 0x43febb6c9c000000 0xfbff9fffce000000

def z1204 : W := mkw 0x20ec03fa41db44f8 0xeefe03fe01fffcfc

def z1205 : W := mkw 0x0008013200124050 0xae7e007e007fc0f0

def z1206 : W := mkw 0x202c013a001b4050 0xae3e003e003fc0c0

def z1207 : W := mkw 0x53f7fe4dbd6dbb00 0xf7fffc4fffffff00

def z1208 : W := mkw 0x051895b0cab6adcc 0xffb99fb1cfffffcc

def z1209 : W := mkw 0x52e76a4d35491200 0x0046604e30000000

def z1210 : W := mkw 0x5313fc049c24bb00 0x1001fc000e003f00

def z1211 : W := mkw 0x08c142c161c016aa 0x5581e381f1c03fff

def z1212 : W := mkw 0x00022c161630e155 0xfdc7fc7e3ff1ffff

def z1213 : W := mkw 0x53fffb6dbd491200 0xfbfffffffe000000

def z1214 : W := mkw 0x43fffb6dbd401200 0xffffffffffc03fff

def z1215 : W := mkw 0x03fffb6888000000 0xfbffffffce000000

def z1216 : W := mkw 0x43fffb6dbd490000 0xfbfffffffe41c000

def z1217 : W := mkw 0x002c012800090000 0x223e003e003fc000

def z1218 : W := mkw 0x20ec03fa01db40f0 0x267e007e01ffc0f0

def z1219 : W := mkw 0x08e542c961c016aa 0xddc7e3cff1c03fff

def z1220 : W := mkw 0x00c002c041c004a8 0xddc1e3c1f1c03fff

def z1221 : W := mkw 0x0dd3fec5ffe4bfaf 0xddc1ffc1ffc03fff

def z1222 : W := mkw 0x431bf925bc000000 0xfbfffffffe000000

def z1223 : W := mkw 0x08c142c161c016aa 0xfff9e3c1f1fe3fff

def z1224 : W := mkw 0x051895b0cab62ccc 0xfbb99fb1cfbe1c00

def z1225 : W := mkw 0x61ec03fba9db40f0 0xeefe03ffc1ffc0f0

def z1226 : W := mkw 0x202c013a015b4070 0x223e003e007fc030

def z1227 : W := mkw 0x28ec03fa41db56fa 0xffff83ffc1ffffff

def z1228 : W := mkw 0x20ec03fa01db40f0 0xeffe03fe31ffc0ff

def z1229 : W := mkw 0x00ec03fa009240d0 0xeefe03fe01ffc0f0

def z1230 : W := mkw 0x00ec037a01594050 0xeefe03fe01ffc0f0

def z1231 : W := mkw 0x202c013a001b4050 0x2a3e007e003fc0f0

def z1232 : W := mkw 0x5313fc05be24bb05 0x1101fc01fe003f0f

def z1233 : W := mkw 0x20ec03fb21db40f0 0xeffe03fff1ffc0f0

def z1234 : W := mkw 0x202c013a015b4050 0x263e003e01ffc000

def z1235 : W := mkw 0x12f7fc00016dbb00 0xf6bf9c0001bffc00

def z1236 : W := mkw 0x28ed43fb61db56fa 0xfeffe3ffc1fffff0

def z1237 : W := mkw 0x080142c1608016aa 0xdd81e3c1f1803fff

def z1238 : W := mkw 0x1237fc00016dbb00 0x363ffc0001ffff00

def z1239 : W := mkw 0x20ec03fa01db40f0 0xfffe03fe01ffe0fc

def z1240 : W := mkw 0x12f7fc04156dbb00 0xf6fffc4e31ffff00

def z1241 : W := mkw 0x43fffb6dbc040800 0xfbffffffff8e1c00

def z1242 : W := mkw 0x02f7fc00016d2800 0xf6fffc0001fffc00

def z1243 : W := mkw 0x202c037a001b4050 0x2a3e03fe003fc000

def z1244 : W := mkw 0x252c01baca9b44dc 0x2b3e03bfce3fc0cc

def z1245 : W := mkw 0x10e62c00016dbb00 0xf6fe7c0001ffff00

def z1246 : W := mkw 0x1af7fe41216dbb22 0xf6fffc0001ffff00

def z1247 : W := mkw 0x20ec03fa01db40f0 0xfffe63fe31ffc0f0

def z1248 : W := mkw 0x410a2b6dbc000000 0x29061ffffe000000

def z1249 : W := mkw 0x011891249c000000 0xfbb99ffffe000000

def z1250 : W := mkw 0x0012bc041624a905 0x1101fc003e003f0f

def z1251 : W := mkw 0x12f5d000014d1a00 0x46b9800001ffdc00

def z1252 : W := mkw 0x20ed43fa01db52f0 0xeeff83fe01ffdcf0

def z1253 : W := mkw 0x53fffb6dbc098100 0xfbfffffffe01c000

def z1254 : W := mkw 0x28ec03fb21db40f2 0xeefe03fe31ffc0f3

def z1255 : W := mkw 0x5312bc049c24a900 0x00001c000e000000

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkA : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z7]),(0,[z1,z8,z2,z3,z4,z5,z6]),(0,[z1,z9,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z10])],[(0,[z1,z2,z3,z4,z5,z11,z6]),(0,[z12,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z13,z3,z4,z5,z6]),(0,[z1,z2,z3,z14,z4,z15,z6]),(0,[z1,z16,z2,z3,z4,z5,z6]),(0,[z1,z17,z2,z3,z4,z5,z18])],[(1,[z1,z19,z3,z4,z5,z20]),(0,[z1,z2,z3,z4,z5,z21,z6]),(0,[z1,z22,z2,z3,z4,z5,z6])],[(0,[z23,z1,z24,z3,z4,z5,z6]),(1,[z1,z25,z2,z3,z4,z5]),(0,[z1,z26,z3,z4,z5,z27,z6]),(0,[z1,z2,z3,z28,z4,z5,z6]),(0,[z1,z2,z3,z4,z29,z5,z6]),(1,[z1,z2,z4,z30,z15,z6]),(0,[z1,z2,z3,z4,z5,z6,z31])],[(0,[z1,z2,z3,z32,z4,z5,z6]),(0,[z1,z2,z3,z4,z33,z5,z6]),(0,[z1,z34,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z35,z4,z5,z6])],[(0,[z36,z1,z2,z3,z4,z5,z31]),(0,[z37,z1,z2,z3,z4,z30,z6]),(0,[z1,z38,z2,z39,z4,z5,z6]),(0,[z1,z2,z3,z4,z40,z5,z6])],[(0,[z41,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z42,z6]),(0,[z1,z2,z3,z4,z5,z6,z43]),(0,[z1,z2,z3,z44,z4,z5,z45]),(0,[z1,z46,z2,z3,z4,z15,z6]),(0,[z1,z19,z2,z3,z4,z5,z18]),(0,[z1,z47,z2,z3,z4,z15,z6]),(0,[z1,z2,z3,z4,z5,z48,z6])],[(0,[z1,z2,z3,z49,z4,z5,z6]),(1,[z50,z2,z3,z4,z51,z6]),(1,[z1,z2,z3,z4,z52,z6]),(0,[z1,z2,z3,z4,z5,z53,z6]),(0,[z1,z2,z3,z4,z30,z6,z54])]],
   [[(0,[z55,z1,z2,z56,z4,z5,z6]),(0,[z1,z2,z3,z4,z57,z5,z6]),(1,[z1,z2,z3,z4,z5,z45])],[(0,[z1,z2,z58,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z59,z5,z6]),(0,[z1,z2,z3,z5,z60,z61,z6]),(0,[z1,z62,z2,z3,z4,z30,z6]),(0,[z1,z63,z2,z3,z4,z5,z6]),(1,[z1,z64,z2,z3,z4,z6]),(0,[z1,z2,z3,z4,z65,z5,z54])],[(0,[z1,z66,z26,z3,z4,z5,z6]),(0,[z55,z1,z2,z3,z4,z15,z6]),(0,[z1,z2,z3,z4,z67,z5,z6]),(0,[z68,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z69,z4,z5,z6]),(1,[z1,z2,z3,z4,z5,z70]),(0,[z1,z2,z71,z14,z4,z5,z6]),(1,[z1,z72,z2,z3,z15,z6]),(0,[z1,z2,z3,z4,z5,z6,z73]),(0,[z1,z2,z3,z4,z5,z74,z6])],[(0,[z75,z1,z2,z3,z4,z5,z6]),(0,[z76,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z15,z6,z18])],[(0,[z1,z77,z2,z24,z3,z5,z6]),(0,[z78,z1,z2,z3,z4,z5,z6]),(0,[z1,z79,z2,z3,z4,z80,z6]),(0,[z1,z2,z3,z4,z81,z5,z6]),(0,[z1,z82,z2,z3,z4,z15,z6]),(0,[z1,z2,z3,z4,z83,z15,z6])],[(0,[z1,z2,z84,z3,z4,z5,z6]),(0,[z1,z2,z85,z3,z4,z5,z6]),(0,[z1,z2,z3,z86,z5,z87,z6]),(0,[z1,z88,z2,z3,z4,z5,z6]),(1,[z1,z2,z3,z5,z6,z89])],[(0,[z1,z2,z3,z4,z5,z6,z90]),(0,[z91,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z92,z3,z4,z5,z6]),(1,[z1,z2,z85,z4,z30,z6]),(0,[z93,z1,z2,z3,z4,z5,z6])]],
   [[(0,[z1,z2,z3,z4,z5,z94,z6]),(0,[z36,z1,z2,z95,z3,z4,z5]),(0,[z1,z38,z96,z3,z4,z5,z6]),(0,[z1,z97,z2,z3,z5,z6,z31]),(1,[z1,z2,z3,z4,z5,z98]),(0,[z1,z2,z3,z99,z4,z5,z6])],[(0,[z100,z1,z2,z3,z101,z5,z6]),(0,[z1,z2,z3,z4,z102,z5,z6]),(0,[z1,z2,z3,z103,z5,z6,z31]),(0,[z1,z2,z3,z5,z104,z15,z6]),(0,[z1,z2,z3,z105,z4,z5,z6]),(0,[z1,z106,z2,z3,z4,z5,z6])],[(0,[z107,z1,z2,z24,z4,z5,z6]),(0,[z108,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z109,z4,z5,z6]),(0,[z1,z2,z3,z4,z15,z6,z110]),(0,[z111,z1,z2,z3,z4,z5,z6])],[(0,[z112,z1,z113,z3,z4,z5,z6]),(0,[z1,z97,z2,z3,z44,z5,z6]),(0,[z114,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z5,z27,z6,z115]),(0,[z1,z2,z3,z4,z116,z5,z6])],[(0,[z1,z2,z3,z14,z4,z5,z6]),(0,[z1,z47,z2,z4,z103,z5,z6]),(0,[z1,z2,z71,z3,z14,z5,z6]),(0,[z1,z117,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z118,z6]),(0,[z1,z119,z2,z3,z4,z5,z6]),(0,[z1,z2,z120,z3,z4,z5,z6]),(0,[z1,z121,z2,z3,z103,z5,z6]),(0,[z1,z2,z3,z122,z4,z5,z6]),(0,[z123,z1,z2,z3,z4,z5,z6]),(0,[z1,z124,z2,z3,z4,z5,z6]),(0,[z1,z2,z4,z5,z125,z6,z18]),(0,[z1,z2,z3,z4,z126,z5,z6]),(0,[z1,z127,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z51,z15,z6]),(0,[z1,z2,z3,z4,z5,z98,z6])],[(1,[z1,z97,z3,z128,z5,z6])]],
   [[(0,[z1,z2,z129,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z130]),(0,[z1,z121,z2,z3,z44,z5,z6]),(0,[z1,z2,z3,z131,z4,z15,z6])],[(1,[z1,z132,z2,z3,z4,z6]),(0,[z1,z133,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z134,z6]),(0,[z1,z2,z3,z4,z5,z135,z6]),(0,[z1,z2,z3,z136,z4,z15,z6]),(0,[z1,z137,z2,z3,z4,z5,z6]),(0,[z1,z47,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z138,z6]),(0,[z1,z2,z3,z4,z5,z139,z6])],[(0,[z140,z1,z17,z2,z3,z4,z5]),(0,[z1,z3,z4,z5,z27,z6,z20]),(0,[z1,z2,z85,z3,z4,z30,z6]),(0,[z1,z2,z3,z4,z30,z141,z6]),(0,[z1,z142,z2,z3,z4,z5,z6])],[(0,[z143,z1,z144,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z145,z5,z6]),(0,[z1,z2,z3,z4,z5,z31,z54]),(0,[z1,z2,z3,z4,z5,z146,z6]),(0,[z1,z2,z3,z147,z4,z5,z6])],[(0,[z112,z1,z2,z3,z4,z15,z6]),(1,[z1,z2,z3,z4,z148,z6]),(0,[z1,z19,z62,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z149,z5,z6]),(0,[z1,z2,z3,z4,z5,z83,z6]),(0,[z1,z2,z3,z4,z30,z6,z18]),(0,[z1,z2,z3,z4,z5,z6,z150])],[(0,[z1,z151,z2,z3,z4,z5,z6]),(0,[z1,z152,z2,z3,z4,z5,z6]),(0,[z55,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z153,z3,z4,z5,z6]),(0,[z1,z2,z3,z154,z4,z5,z6]),(0,[z36,z1,z2,z3,z4,z15,z6]),(0,[z37,z1,z2,z96,z4,z5,z6]),(0,[z1,z155,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z105,z4,z30,z6]),(0,[z1,z2,z3,z4,z5,z156,z6])],[(1,[z1,z2,z3,z4,z157,z6]),(0,[z1,z2,z3,z4,z5,z6,z158]),(0,[z1,z47,z2,z3,z103,z5,z6]),(1,[z1,z72,z2,z3,z5,z6])],[(0,[z1,z2,z159,z3,z4,z5,z6]),(0,[z1,z2,z96,z3,z4,z52,z6]),(0,[z1,z79,z2,z3,z4,z61,z6]),(0,[z1,z2,z3,z160,z4,z5,z6]),(0,[z1,z161,z2,z3,z4,z15,z6]),(0,[z1,z79,z2,z3,z4,z5,z162])]],
   [[(0,[z1,z2,z3,z14,z4,z30,z6]),(0,[z1,z82,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z105,z86,z5,z6]),(0,[z1,z2,z163,z3,z4,z5,z6])],[(0,[z164,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z165,z6]),(0,[z1,z2,z3,z4,z5,z6,z166]),(0,[z1,z2,z167,z3,z4,z5,z6]),(0,[z1,z168,z2,z3,z4,z5,z6]),(0,[z36,z2,z3,z4,z5,z6,z169]),(0,[z170,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z74,z54]),(0,[z1,z2,z171,z3,z4,z5,z6])],[(0,[z1,z172,z2,z3,z4,z5,z6]),(0,[z1,z121,z3,z44,z4,z5,z6]),(0,[z1,z2,z3,z173,z4,z5,z6]),(0,[z174,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z175,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z176,z6]),(0,[z1,z2,z3,z4,z15,z177,z6])],[(0,[z100,z1,z2,z3,z4,z15,z6]),(0,[z1,z2,z3,z4,z5,z178,z6]),(0,[z1,z179,z2,z3,z4,z5,z6]),(1,[z1,z2,z3,z4,z180,z6]),(0,[z1,z2,z3,z4,z181,z5,z6]),(0,[z1,z2,z3,z4,z15,z27,z6]),(0,[z1,z2,z71,z85,z4,z5,z6]),(0,[z1,z182,z2,z3,z4,z30,z6])],[(0,[z1,z2,z3,z183,z4,z5,z6]),(0,[z1,z2,z3,z184,z4,z5,z6]),(0,[z1,z121,z2,z3,z14,z5,z6]),(0,[z1,z46,z66,z3,z4,z5,z6]),(0,[z1,z185,z2,z3,z4,z5,z6]),(0,[z1,z19,z2,z3,z4,z5,z27]),(0,[z1,z47,z2,z3,z4,z30,z6])],[(0,[z140,z1,z2,z3,z4,z5,z169]),(0,[z1,z66,z2,z3,z4,z15,z6]),(0,[z1,z186,z2,z3,z187,z4,z6]),(0,[z1,z2,z3,z4,z5,z6,z188]),(0,[z1,z189,z2,z3,z4,z5,z6])],[(0,[z1,z19,z24,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z190,z6]),(1,[z1,z2,z3,z5,z60,z6]),(0,[z1,z2,z3,z4,z5,z191,z6]),(0,[z1,z2,z3,z4,z30,z192,z6])]],
   [[(0,[z143,z1,z2,z3,z4,z51,z6]),(0,[z140,z1,z2,z3,z4,z30,z6]),(0,[z1,z2,z3,z4,z128,z15,z6]),(0,[z1,z47,z2,z3,z86,z5,z6]),(0,[z1,z79,z2,z71,z3,z5,z6]),(0,[z1,z2,z3,z4,z193,z5,z6])],[(0,[z55,z1,z2,z3,z4,z30,z6]),(0,[z1,z2,z3,z4,z51,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z194]),(0,[z1,z2,z3,z4,z195,z5,z6])],[(0,[z37,z1,z38,z3,z4,z5,z6]),(0,[z196,z1,z2,z3,z4,z5,z6]),(0,[z1,z72,z2,z3,z4,z15,z6]),(0,[z1,z2,z95,z3,z4,z5,z18]),(0,[z1,z2,z3,z4,z5,z18,z31])],[(0,[z1,z2,z3,z4,z5,z6,z197]),(0,[z1,z186,z19,z2,z3,z4,z5]),(0,[z1,z47,z79,z2,z3,z5,z6]),(0,[z1,z2,z3,z131,z4,z5,z6]),(0,[z1,z198,z2,z3,z4,z5,z6])],[(0,[z37,z55,z1,z2,z4,z5,z6]),(0,[z1,z2,z3,z136,z4,z5,z6]),(0,[z143,z1,z2,z3,z4,z178,z6]),(0,[z1,z2,z3,z4,z5,z199,z6]),(0,[z1,z2,z3,z4,z5,z200,z6]),(0,[z140,z1,z201,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z52,z6])],[(0,[z1,z26,z3,z4,z5,z61,z6]),(0,[z1,z2,z3,z4,z202,z5,z6])],[(0,[z50,z1,z2,z3,z4,z15,z6]),(0,[z1,z2,z3,z4,z5,z6,z6]),(0,[z1,z2,z3,z203,z4,z5,z6]),(0,[z1,z47,z2,z3,z14,z5,z6]),(0,[z1,z2,z3,z204,z4,z5,z6]),(0,[z205,z1,z2,z3,z4,z5,z6])],[(0,[z112,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z206,z5,z6]),(0,[z1,z2,z207,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z208,z6]),(0,[z1,z72,z2,z3,z5,z15,z6]),(0,[z1,z2,z3,z4,z5,z6,z209]),(0,[z1,z2,z3,z4,z5,z210,z6]),(0,[z1,z2,z3,z4,z5,z6,z211])]],
   [[(0,[z1,z38,z24,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z212,z6]),(0,[z36,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z15,z213,z6]),(0,[z1,z2,z214,z3,z4,z5,z6]),(0,[z1,z2,z215,z3,z4,z5,z6]),(0,[z1,z216,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z136,z103,z5,z6]),(0,[z1,z2,z3,z4,z5,z217,z6]),(0,[z1,z2,z3,z218,z4,z5,z6])],[(0,[z1,z2,z219,z3,z4,z5,z6]),(1,[z1,z2,z3,z4,z5,z220])],[(0,[z140,z1,z2,z3,z4,z5,z213]),(0,[z1,z2,z3,z4,z15,z42,z6]),(0,[z1,z2,z3,z4,z30,z177,z6])],[(0,[z1,z2,z3,z4,z5,z6,z221]),(0,[z1,z2,z3,z4,z30,z27,z6]),(0,[z1,z2,z3,z4,z5,z6,z222]),(1,[z1,z2,z223,z4,z5,z6])],[(0,[z1,z26,z3,z39,z4,z5,z6]),(0,[z1,z224,z2,z3,z4,z5,z6]),(1,[z1,z225,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z226,z6]),(0,[z1,z2,z3,z4,z227,z5,z6]),(0,[z1,z2,z3,z4,z228,z5,z6]),(0,[z1,z229,z2,z3,z4,z5,z6]),(0,[z230,z1,z2,z3,z4,z15,z6])],[(0,[z231,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z232])],[(0,[z112,z1,z2,z3,z233,z5,z6]),(0,[z100,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z234,z4,z5,z6])]],
   [[(0,[z1,z2,z3,z136,z4,z30,z6]),(0,[z1,z235,z2,z3,z4,z5,z6]),(0,[z1,z97,z3,z4,z5,z27,z6]),(0,[z1,z2,z3,z4,z15,z74,z6]),(0,[z1,z17,z2,z3,z236,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z237])],[(1,[z1,z2,z3,z4,z5,z238]),(0,[z1,z2,z3,z4,z5,z6,z239]),(0,[z1,z2,z3,z4,z240,z5,z6]),(0,[z1,z66,z2,z3,z4,z5,z6])],[(0,[z1,z2,z241,z3,z4,z5,z6]),(0,[z112,z1,z2,z3,z4,z242,z6]),(0,[z1,z2,z3,z243,z4,z5,z6]),(0,[z244,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z245,z4,z5,z6]),(0,[z205,z1,z2,z3,z4,z30,z6]),(0,[z246,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z247])],[(0,[z112,z1,z2,z3,z4,z30,z6]),(0,[z1,z2,z3,z136,z86,z5,z6]),(0,[z50,z1,z79,z2,z3,z4,z6]),(0,[z1,z2,z3,z4,z128,z5,z6]),(0,[z1,z2,z248,z3,z4,z5,z6])],[(1,[z1,z249,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z250,z6]),(0,[z36,z1,z2,z3,z4,z30,z6])],[(0,[z1,z2,z251,z3,z4,z5,z6]),(0,[z1,z186,z62,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z21,z15,z6]),(0,[z1,z72,z2,z3,z4,z5,z6]),(0,[z1,z252,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z253,z6]),(0,[z1,z254,z2,z3,z4,z5,z6]),(0,[z1,z186,z2,z3,z4,z6,z54])],[(0,[z1,z2,z3,z4,z101,z15,z6]),(0,[z1,z2,z3,z4,z255,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z256]),(1,[z1,z2,z3,z4,z6,z257]),(0,[z1,z2,z3,z35,z5,z177,z6])]],
   [[(0,[z1,z258,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z30,z213,z6]),(0,[z1,z2,z259,z3,z4,z5,z6]),(1,[z1,z2,z3,z236,z5,z6])],[(0,[z50,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z148,z6])],[(0,[z260,z1,z2,z3,z4,z5,z6]),(0,[z100,z2,z3,z4,z101,z5,z6]),(1,[z1,z2,z3,z4,z5,z130])],[(0,[z1,z261,z2,z3,z4,z5,z6]),(0,[z1,z262,z2,z3,z4,z5,z6]),(0,[z100,z1,z2,z3,z4,z30,z6]),(0,[z1,z3,z44,z4,z128,z5,z6]),(0,[z1,z2,z3,z4,z5,z263,z6])],[(0,[z1,z2,z2,z3,z4,z5,z6]),(0,[z1,z264,z2,z3,z4,z5,z6])],[(0,[z23,z1,z26,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z265,z5,z6]),(0,[z1,z2,z3,z266,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z267]),(0,[z1,z2,z3,z4,z5,z268,z6]),(0,[z1,z66,z2,z3,z4,z30,z6])],[(0,[z2,z3,z136,z4,z101,z5,z6]),(0,[z269,z1,z2,z3,z4,z5,z6])],[(0,[z270,z1,z2,z3,z4,z5,z6]),(0,[z36,z1,z2,z3,z4,z5,z213]),(0,[z1,z2,z3,z4,z271,z5,z6]),(0,[z1,z2,z3,z4,z128,z30,z6]),(0,[z1,z2,z3,z4,z5,z60,z6]),(0,[z1,z47,z2,z3,z4,z5,z272])]],
   [[(0,[z1,z2,z3,z4,z5,z273,z6]),(0,[z1,z2,z3,z4,z5,z6,z274]),(1,[z1,z258,z2,z3,z5,z6]),(0,[z1,z97,z2,z3,z128,z5,z6]),(0,[z230,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z30,z74,z6]),(0,[z1,z2,z3,z4,z177,z6,z54])],[(0,[z1,z2,z275,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z125,z31]),(0,[z1,z79,z2,z3,z5,z6,z31]),(1,[z1,z2,z3,z35,z5,z6])],[(0,[z1,z2,z3,z4,z276,z5,z6]),(0,[z1,z2,z3,z4,z5,z277,z6]),(1,[z1,z2,z3,z4,z278,z6]),(0,[z1,z19,z2,z3,z4,z5,z74]),(1,[z1,z2,z3,z104,z15,z6]),(0,[z1,z2,z3,z4,z5,z279,z6])],[(0,[z280,z1,z2,z3,z4,z5,z6]),(0,[z281,z1,z2,z3,z4,z5,z6]),(0,[z50,z1,z66,z2,z3,z4,z6])],[(0,[z1,z2,z3,z4,z282,z5,z6]),(0,[z1,z2,z3,z4,z283,z5,z6]),(0,[z1,z2,z85,z4,z103,z5,z6]),(1,[z1,z2,z71,z14,z5,z6]),(0,[z1,z2,z3,z4,z30,z30,z6])],[(0,[z1,z121,z2,z3,z128,z5,z6]),(0,[z1,z284,z2,z3,z5,z6,z31])],[(0,[z1,z2,z3,z4,z5,z285,z6]),(0,[z286,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z70,z61]),(0,[z1,z2,z4,z103,z5,z15,z6]),(1,[z1,z2,z3,z105,z5,z74])],[(0,[z287,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z288,z4,z5,z6]),(0,[z1,z2,z3,z289,z4,z5,z6]),(0,[z1,z290,z2,z3,z4,z5,z6]),(0,[z1,z291,z2,z3,z4,z5,z6]),(0,[z1,z2,z4,z30,z5,z15,z6])]],
   [[(0,[z292,z1,z2,z3,z4,z5,z6]),(0,[z293,z1,z2,z3,z4,z5,z6]),(1,[z1,z2,z3,z109,z4,z6]),(0,[z294,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z295,z6]),(0,[z1,z296,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z15,z297,z6])],[(0,[z298,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z299,z5,z6]),(0,[z300,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z101,z5,z6,z31])],[(0,[z1,z2,z3,z4,z101,z5,z6]),(0,[z140,z2,z3,z4,z5,z213,z6]),(0,[z1,z2,z3,z4,z301,z5,z6]),(0,[z1,z302,z2,z3,z4,z5,z6])],[],[(0,[z1,z2,z144,z3,z4,z5,z6]),(0,[z1,z303,z2,z3,z4,z5,z6]),(0,[z1,z79,z121,z2,z3,z5,z6]),(0,[z1,z2,z3,z304,z4,z5,z6]),(0,[z1,z2,z3,z4,z40,z30,z6]),(0,[z1,z2,z305,z3,z4,z5,z6])],[(0,[z306,z100,z2,z3,z4,z5,z6]),(0,[z1,z307,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z308,z6]),(0,[z1,z2,z3,z49,z4,z30,z6]),(0,[z1,z2,z3,z4,z309,z5,z6]),(0,[z1,z310,z2,z3,z4,z5,z6]),(0,[z1,z311,z2,z3,z4,z5,z6]),(0,[z1,z312,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z109,z4,z101,z6]),(0,[z1,z2,z3,z4,z5,z313,z6]),(0,[z1,z121,z2,z3,z4,z53,z6]),(0,[z1,z66,z2,z3,z4,z61,z6]),(0,[z1,z2,z3,z4,z5,z6,z314])]],
   [[(0,[z26,z2,z24,z3,z4,z5,z6]),(1,[z1,z2,z3,z4,z315,z6]),(0,[z1,z121,z2,z3,z5,z6,z31]),(0,[z1,z2,z316,z3,z4,z5,z6]),(0,[z1,z2,z3,z187,z4,z15,z6]),(0,[z1,z2,z3,z4,z282,z30,z6]),(0,[z1,z2,z317,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z318,z6]),(1,[z1,z2,z3,z4,z5,z319]),(0,[z1,z2,z320,z3,z4,z5,z6]),(0,[z1,z2,z3,z105,z103,z5,z6])],[(0,[z1,z119,z2,z3,z4,z101,z6]),(0,[z1,z321,z2,z3,z4,z5,z6]),(0,[z1,z322,z2,z3,z4,z5,z6]),(0,[z1,z323,z2,z3,z4,z5,z6]),(0,[z1,z324,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z325,z6])],[(0,[z1,z2,z3,z4,z5,z326,z6])],[(0,[z1,z2,z3,z4,z5,z6,z327]),(0,[z1,z2,z3,z328,z4,z5,z6]),(0,[z329,z1,z2,z3,z4,z5,z6]),(0,[z1,z46,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z70,z6]),(0,[z1,z2,z3,z330,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z331,z6]),(0,[z1,z2,z3,z4,z5,z6,z332])],[(0,[z333,z1,z2,z3,z4,z5,z6]),(0,[z1,z334,z2,z3,z4,z5,z6]),(0,[z1,z335,z2,z3,z49,z4,z5]),(0,[z37,z1,z2,z39,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z336,z6]),(0,[z1,z2,z3,z4,z337,z5,z6])],[(0,[z1,z338,z2,z3,z4,z5,z6]),(0,[z100,z1,z2,z3,z136,z5,z6]),(0,[z1,z2,z3,z4,z101,z30,z6]),(0,[z1,z2,z3,z4,z30,z61,z6]),(0,[z1,z2,z3,z4,z339,z15,z6]),(0,[z1,z2,z3,z4,z301,z30,z6])],[(1,[z23,z24,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z340,z5,z6]),(0,[z1,z17,z2,z3,z4,z5,z125])]],
   [[(1,[z1,z2,z3,z341,z5,z6]),(0,[z1,z342,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z236,z5,z6])],[(0,[z23,z1,z2,z3,z4,z15,z6]),(0,[z1,z2,z3,z4,z30,z178,z6]),(0,[z1,z19,z2,z3,z4,z65,z5]),(0,[z343,z1,z2,z3,z4,z5,z6]),(0,[z1,z64,z2,z3,z4,z6,z31]),(0,[z1,z2,z344,z3,z4,z5,z6]),(0,[z1,z2,z3,z105,z5,z74,z6]),(0,[z1,z2,z345,z3,z4,z5,z6])],[(0,[z143,z1,z225,z3,z4,z5,z6]),(0,[z143,z2,z3,z4,z5,z178,z6]),(0,[z1,z2,z3,z187,z4,z87,z6])],[(0,[z1,z17,z2,z3,z346,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z347])],[(0,[z1,z201,z2,z3,z4,z5,z6]),(0,[z1,z19,z2,z3,z4,z5,z125]),(0,[z1,z186,z2,z3,z4,z15,z6]),(0,[z1,z2,z3,z4,z5,z6,z257])],[(1,[z1,z84,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z348]),(0,[z349,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z350,z4,z5,z6]),(0,[z1,z351,z2,z3,z4,z5,z6]),(0,[z1,z352,z2,z3,z4,z5,z6])],[(0,[z1,z2,z353,z3,z49,z4,z5]),(0,[z1,z2,z3,z4,z5,z354,z6]),(0,[z355,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z20])],[(0,[z356,z1,z24,z3,z4,z5,z6]),(0,[z1,z2,z3,z357,z4,z5,z6]),(0,[z1,z2,z3,z4,z358,z5,z6])]],
   [[(1,[z1,z77,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z359,z5,z6]),(0,[z1,z2,z3,z360,z4,z5,z6]),(1,[z1,z2,z3,z4,z5,z11]),(0,[z306,z1,z121,z2,z3,z5,z6]),(0,[z1,z46,z2,z3,z4,z30,z6])],[(0,[z1,z19,z26,z3,z4,z5,z6]),(0,[z361,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z362,z6]),(0,[z1,z2,z3,z4,z5,z363,z6]),(0,[z1,z2,z3,z4,z5,z364,z6]),(0,[z1,z2,z3,z105,z14,z5,z6]),(0,[z1,z365,z2,z3,z4,z5,z6])],[(0,[z306,z1,z97,z2,z3,z5,z6]),(1,[z1,z2,z3,z28,z5,z6]),(0,[z1,z2,z3,z4,z104,z15,z6])],[(0,[z366,z1,z2,z3,z4,z5,z6]),(1,[z1,z2,z3,z4,z5,z367]),(0,[z1,z62,z2,z3,z4,z5,z18]),(1,[z1,z2,z3,z346,z5,z6]),(0,[z1,z2,z95,z4,z5,z125,z6]),(0,[z1,z2,z3,z368,z4,z5,z6]),(0,[z1,z2,z3,z187,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z369])],[(0,[z370,z1,z2,z3,z4,z5,z6]),(0,[z371,z1,z2,z3,z4,z15,z6]),(0,[z1,z2,z95,z3,z4,z126,z6]),(0,[z1,z372,z2,z3,z4,z5,z6]),(0,[z373,z1,z2,z3,z4,z5,z6]),(0,[z1,z374,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z375,z5,z6]),(0,[z1,z19,z2,z3,z4,z5,z31]),(0,[z1,z62,z3,z4,z5,z27,z6]),(0,[z1,z2,z3,z4,z5,z6,z115]),(1,[z1,z2,z3,z4,z376,z6]),(1,[z1,z47,z2,z103,z5,z6])],[(0,[z1,z24,z3,z39,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z377]),(0,[z50,z1,z2,z3,z154,z5,z6]),(0,[z1,z2,z3,z4,z378,z5,z6]),(0,[z1,z2,z3,z4,z379,z5,z6]),(1,[z1,z2,z3,z4,z380,z6])],[(1,[z1,z2,z241,z4,z5,z6]),(1,[z1,z381,z2,z3,z4,z5]),(0,[z1,z2,z3,z3,z4,z15,z6])]],
   [[(0,[z382,z1,z2,z3,z4,z5,z6]),(0,[z1,z383,z2,z3,z4,z5,z6])],[(0,[z1,z2,z56,z3,z4,z384,z6]),(0,[z36,z1,z17,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z213,z18])],[(0,[z55,z2,z56,z3,z4,z5,z6]),(0,[z1,z2,z385,z3,z4,z5,z6]),(0,[z1,z97,z2,z3,z4,z15,z6]),(0,[z1,z47,z2,z71,z4,z5,z6]),(1,[z1,z2,z3,z4,z386,z6]),(0,[z1,z2,z3,z4,z65,z5,z177])],[(0,[z1,z387,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z388,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z389,z6]),(0,[z1,z2,z3,z4,z15,z6,z31])],[(0,[z23,z1,z2,z3,z4,z5,z6]),(0,[z306,z2,z3,z136,z4,z5,z6]),(0,[z1,z2,z3,z136,z5,z6,z31]),(0,[z1,z2,z3,z4,z5,z125,z6]),(0,[z390,z1,z2,z3,z4,z5,z6]),(0,[z1,z284,z2,z3,z4,z5,z74])],[(0,[z1,z2,z3,z4,z5,z169,z18]),(0,[z1,z161,z2,z3,z4,z5,z6]),(0,[z1,z391,z2,z3,z4,z5,z6])],[(0,[z1,z338,z2,z24,z3,z4,z6]),(0,[z1,z2,z3,z4,z5,z392,z6]),(1,[z1,z159,z3,z4,z5,z6]),(0,[z1,z393,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z394]),(0,[z1,z395,z2,z3,z4,z5,z6])],[(0,[z143,z1,z2,z3,z187,z4,z6]),(0,[z1,z396,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z187,z4,z30,z6]),(0,[z1,z2,z3,z4,z397,z5,z6]),(0,[z1,z186,z2,z3,z4,z5,z6])]],
   [[(0,[z398,z1,z2,z3,z4,z5,z6]),(0,[z1,z399,z2,z3,z4,z5,z6]),(0,[z1,z400,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z401,z5,z6]),(0,[z1,z2,z3,z4,z402,z5,z6])],[(0,[z1,z2,z96,z3,z4,z157,z6]),(1,[z1,z322,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z5,z74,z18])],[(0,[z1,z2,z3,z4,z403,z5,z6]),(0,[z37,z1,z2,z3,z4,z148,z6]),(0,[z1,z404,z2,z3,z4,z5,z6]),(0,[z1,z46,z2,z3,z4,z61,z6]),(0,[z1,z2,z3,z4,z5,z405,z6]),(0,[z1,z2,z3,z187,z86,z5,z6])],[(0,[z406,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z407,z3,z4,z5,z6]),(0,[z1,z2,z408,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z169]),(0,[z1,z96,z3,z39,z4,z5,z6]),(0,[z1,z3,z4,z80,z5,z61,z6]),(0,[z1,z2,z3,z4,z5,z339,z6]),(0,[z1,z2,z3,z409,z4,z5,z6])],[(0,[z1,z410,z2,z3,z4,z5,z6]),(0,[z1,z97,z3,z4,z128,z5,z6]),(0,[z1,z121,z2,z3,z4,z278,z6]),(0,[z1,z411,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z5,z74,z6,z31])],[(1,[z1,z2,z3,z4,z412,z6]),(0,[z36,z1,z2,z3,z4,z5,z169]),(0,[z1,z413,z2,z3,z4,z5,z6]),(0,[z1,z381,z2,z3,z4,z5,z61])],[(0,[z1,z2,z414,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z157,z5,z6]),(0,[z1,z2,z415,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z416,z6])],[(0,[z371,z1,z2,z3,z4,z5,z6]),(0,[z1,z24,z3,z4,z5,z27,z6]),(0,[z143,z1,z79,z2,z3,z4,z6]),(0,[z1,z97,z121,z3,z4,z5,z6])]],
   [[(0,[z23,z1,z2,z3,z4,z30,z6]),(0,[z1,z26,z2,z3,z4,z15,z6]),(0,[z1,z2,z417,z3,z4,z5,z6]),(0,[z1,z17,z2,z3,z4,z15,z6])],[(0,[z1,z2,z3,z418,z4,z5,z6]),(0,[z1,z2,z3,z4,z419,z5,z6]),(0,[z1,z2,z3,z4,z80,z15,z6]),(0,[z1,z2,z3,z4,z5,z6,z420]),(0,[z1,z391,z2,z3,z4,z30,z6])],[(0,[z1,z249,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z3,z4,z5,z6]),(0,[z37,z1,z2,z3,z4,z180,z6]),(0,[z1,z2,z3,z4,z180,z5,z6]),(0,[z1,z2,z96,z3,z28,z5,z6]),(0,[z1,z2,z3,z4,z421,z5,z6])],[(0,[z1,z2,z422,z3,z4,z5,z6]),(1,[z36,z2,z3,z4,z5,z169]),(0,[z1,z2,z96,z3,z4,z5,z367]),(0,[z1,z2,z3,z4,z30,z6,z31]),(0,[z1,z186,z2,z3,z4,z30,z6]),(0,[z1,z2,z3,z4,z423,z5,z6])],[(0,[z1,z424,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z425,z5,z6]),(0,[z1,z2,z3,z4,z402,z30,z6]),(1,[z1,z2,z368,z4,z5,z6])],[(0,[z1,z2,z426,z3,z4,z5,z6]),(0,[z1,z427,z2,z3,z4,z5,z6]),(1,[z1,z2,z3,z154,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z428]),(0,[z1,z97,z2,z3,z4,z5,z6]),(0,[z1,z19,z2,z3,z4,z15,z6]),(0,[z429,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z430,z4,z5,z6]),(0,[z1,z431,z2,z3,z4,z5,z6]),(0,[z1,z97,z2,z3,z105,z5,z6]),(0,[z1,z2,z3,z44,z4,z15,z6]),(0,[z1,z2,z3,z4,z5,z6,z432]),(0,[z1,z2,z3,z4,z5,z6,z433]),(0,[z1,z2,z3,z4,z5,z6,z434])],[(0,[z1,z2,z3,z136,z4,z5,z238]),(0,[z1,z2,z3,z4,z5,z238,z6]),(0,[z1,z2,z3,z4,z5,z6,z54])]],
   [[(0,[z1,z2,z3,z435,z4,z5,z6]),(0,[z1,z66,z2,z3,z4,z80,z6]),(0,[z1,z2,z3,z436,z4,z5,z6]),(1,[z1,z2,z3,z4,z15,z6]),(0,[z1,z2,z95,z3,z4,z5,z125])],[(0,[z1,z2,z3,z437,z4,z5,z6]),(1,[z1,z2,z3,z438,z5,z6]),(0,[z1,z66,z3,z4,z80,z5,z6]),(0,[z1,z2,z3,z4,z439,z5,z6]),(0,[z1,z2,z85,z4,z30,z5,z6]),(0,[z1,z413,z2,z3,z4,z30,z6])],[(0,[z1,z1,z2,z3,z4,z5,z6]),(0,[z50,z1,z2,z3,z440,z5,z6]),(0,[z1,z62,z2,z3,z4,z5,z27]),(0,[z1,z2,z3,z4,z5,z441,z6]),(0,[z1,z2,z442,z3,z4,z5,z6]),(1,[z1,z443,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z74,z177])],[(0,[z1,z2,z3,z4,z5,z125,z213]),(0,[z1,z444,z2,z3,z4,z5,z6]),(0,[z1,z445,z2,z3,z4,z5,z6]),(0,[z1,z381,z2,z3,z4,z5,z6]),(1,[z1,z2,z3,z4,z378,z6]),(0,[z1,z446,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z447])],[(0,[z1,z2,z3,z4,z5,z448,z6]),(0,[z1,z19,z2,z3,z4,z5,z20]),(0,[z1,z2,z14,z4,z103,z5,z6]),(1,[z1,z186,z2,z3,z4,z54]),(0,[z1,z186,z2,z3,z4,z5,z54])],[(0,[z112,z1,z2,z3,z449,z5,z6]),(0,[z450,z1,z2,z3,z4,z5,z6]),(0,[z1,z38,z2,z3,z4,z15,z6]),(0,[z1,z2,z3,z451,z4,z5,z6]),(0,[z1,z47,z2,z3,z4,z5,z98]),(1,[z1,z2,z3,z4,z126,z6]),(0,[z1,z2,z3,z4,z5,z452,z6])],[(0,[z1,z2,z3,z4,z5,z6,z453]),(0,[z1,z2,z3,z4,z30,z80,z6]),(0,[z1,z2,z3,z4,z5,z6,z162])]],
   [[(0,[z1,z2,z3,z4,z5,z6,z454]),(0,[z50,z1,z2,z3,z4,z30,z6]),(1,[z1,z2,z3,z5,z6,z115]),(1,[z1,z2,z95,z4,z5,z125]),(0,[z455,z1,z2,z3,z4,z5,z6])],[(0,[z456,z1,z2,z3,z4,z5,z6]),(0,[z457,z1,z2,z3,z4,z5,z6])],[(0,[z1,z458,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z459,z5,z6]),(0,[z1,z2,z3,z460,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z461]),(0,[z1,z462,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z376,z6]),(0,[z1,z2,z3,z4,z463,z5,z6])],[(0,[z1,z26,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z464,z4,z5,z6]),(0,[z1,z2,z3,z4,z15,z6,z20]),(0,[z1,z17,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z380,z6]),(1,[z1,z17,z2,z4,z5,z18]),(0,[z1,z2,z95,z3,z4,z386,z6])],[(0,[z1,z465,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z80,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z466]),(0,[z1,z2,z71,z3,z4,z467,z6]),(0,[z468,z1,z2,z3,z4,z5,z6])],[],[(0,[z469,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z470,z3,z4,z5,z6]),(0,[z1,z2,z3,z5,z177,z6,z89])],[(0,[z1,z2,z3,z4,z5,z471,z6]),(0,[z1,z2,z3,z472,z4,z5,z6]),(0,[z1,z446,z2,z3,z4,z30,z6]),(0,[z1,z2,z3,z4,z5,z386,z6]),(0,[z1,z284,z2,z3,z4,z5,z31])]],
   [[(0,[z1,z79,z2,z3,z101,z5,z6]),(0,[z1,z19,z2,z3,z4,z5,z6]),(0,[z1,z79,z2,z3,z4,z5,z220]),(0,[z473,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z44,z4,z5,z6])],[(0,[z1,z77,z2,z3,z4,z5,z6]),(0,[z1,z474,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z141,z6]),(0,[z475,z1,z2,z3,z4,z5,z6]),(0,[z1,z79,z2,z223,z4,z5,z6]),(0,[z1,z79,z186,z2,z3,z4,z6])],[(1,[z1,z2,z3,z4,z5,z6]),(0,[z1,z25,z2,z3,z4,z5,z6]),(0,[z1,z249,z2,z24,z3,z4,z5]),(0,[z1,z2,z3,z476,z4,z5,z6]),(1,[z140,z2,z3,z4,z5,z213]),(0,[z37,z1,z3,z39,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z45]),(0,[z1,z477,z2,z3,z4,z5,z6])],[(0,[z1,z2,z241,z24,z4,z5,z6]),(0,[z1,z335,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z478,z5,z6]),(0,[z1,z479,z2,z3,z4,z5,z6])],[(0,[z1,z480,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z481]),(0,[z482,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z65,z15,z6]),(0,[z1,z2,z3,z4,z5,z6,z483]),(0,[z1,z2,z3,z86,z5,z6,z31])],[(0,[z356,z26,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z484,z4,z5,z6])],[(0,[z1,z26,z2,z3,z4,z30,z6]),(0,[z1,z2,z3,z4,z5,z6,z272]),(0,[z1,z2,z3,z14,z5,z6,z31]),(0,[z485,z1,z2,z3,z4,z5,z6]),(0,[z1,z17,z2,z3,z4,z30,z6]),(0,[z1,z2,z3,z486,z4,z5,z6]),(1,[z1,z284,z2,z3,z5,z31])]],
   [[(0,[z1,z2,z3,z4,z30,z51,z6]),(0,[z1,z2,z3,z4,z5,z487,z6]),(0,[z1,z2,z96,z3,z4,z15,z6]),(0,[z1,z488,z2,z4,z5,z15,z6]),(0,[z1,z2,z3,z4,z5,z489,z6])],[(0,[z490,z1,z2,z3,z4,z5,z6]),(0,[z1,z491,z2,z3,z4,z5,z6]),(1,[z1,z2,z3,z440,z5,z6]),(0,[z1,z38,z2,z3,z4,z5,z6]),(0,[z1,z2,z96,z3,z438,z5,z6]),(0,[z1,z2,z3,z492,z4,z5,z6]),(0,[z1,z2,z3,z187,z4,z177,z6])],[(0,[z1,z113,z2,z3,z4,z5,z6]),(0,[z55,z1,z2,z49,z4,z5,z6]),(0,[z493,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z412,z6]),(0,[z494,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z110]),(1,[z1,z2,z3,z187,z86,z6]),(0,[z1,z2,z3,z4,z5,z6,z495])],[(0,[z496,z1,z2,z3,z4,z5,z6]),(1,[z1,z2,z3,z233,z5,z6])],[(0,[z497,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z498]),(0,[z1,z2,z3,z4,z499,z5,z6]),(0,[z1,z19,z2,z3,z4,z30,z6]),(0,[z1,z2,z71,z4,z5,z15,z6]),(0,[z1,z2,z3,z4,z5,z500,z6]),(1,[z1,z79,z2,z3,z87,z6]),(0,[z1,z3,z4,z5,z6,z369,z31])],[(0,[z1,z2,z3,z4,z501,z5,z6]),(0,[z1,z2,z353,z3,z4,z5,z6]),(1,[z1,z119,z2,z3,z4,z6]),(0,[z50,z1,z2,z3,z4,z178,z6]),(0,[z1,z2,z3,z44,z4,z30,z6]),(0,[z1,z488,z2,z3,z4,z15,z6])],[(1,[z1,z2,z3,z4,z242,z6]),(0,[z1,z2,z3,z4,z5,z6,z502])],[(0,[z1,z2,z3,z4,z5,z503,z6]),(0,[z1,z2,z3,z504,z4,z5,z6]),(0,[z1,z2,z3,z505,z4,z5,z6]),(0,[z506,z1,z2,z3,z4,z5,z6]),(1,[z1,z2,z3,z4,z30,z6]),(0,[z1,z2,z3,z4,z5,z192,z6]),(0,[z1,z79,z2,z368,z4,z5,z6]),(0,[z507,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z220,z6])]],
   [[(0,[z508,z1,z2,z3,z4,z5,z6]),(0,[z1,z509,z2,z3,z4,z5,z6]),(0,[z1,z2,z510,z3,z4,z5,z6])],[(0,[z1,z2,z511,z3,z4,z5,z6]),(0,[z1,z24,z3,z4,z5,z61,z6]),(0,[z356,z1,z26,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z438,z5,z6]),(0,[z1,z2,z71,z3,z4,z15,z6]),(0,[z1,z2,z95,z3,z4,z15,z6]),(0,[z1,z17,z2,z3,z4,z380,z6])],[(0,[z512,z1,z2,z3,z4,z5,z6]),(0,[z112,z1,z2,z3,z4,z5,z319]),(0,[z1,z513,z2,z3,z4,z5,z6]),(0,[z514,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z515,z4,z5,z6]),(1,[z1,z144,z3,z4,z5,z6]),(1,[z1,z201,z3,z4,z5,z6]),(0,[z1,z46,z2,z3,z4,z80,z6]),(0,[z1,z2,z3,z4,z5,z516,z6]),(0,[z1,z79,z2,z3,z4,z15,z6]),(0,[z517,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z187,z4,z86,z6])],[(0,[z112,z2,z3,z49,z4,z5,z6]),(0,[z306,z1,z2,z3,z101,z5,z6]),(1,[z1,z62,z3,z4,z5,z27]),(0,[z518,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z71,z3,z4,z378,z6]),(0,[z1,z17,z2,z3,z4,z519,z6])],[(0,[z520,z1,z2,z3,z4,z5,z6]),(0,[z2,z56,z3,z49,z4,z5,z6]),(0,[z1,z38,z2,z3,z4,z30,z6]),(0,[z1,z2,z3,z4,z521,z5,z6]),(0,[z1,z2,z3,z4,z103,z15,z6]),(0,[z1,z2,z3,z4,z5,z15,z6]),(0,[z1,z17,z2,z4,z5,z6,z18])],[(1,[z107,z1,z2,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z522,z6]),(0,[z523,z1,z2,z3,z4,z15,z6])],[(0,[z50,z1,z46,z2,z3,z4,z6]),(0,[z2,z3,z4,z5,z213,z6,z169]),(0,[z1,z62,z2,z3,z4,z5,z74]),(0,[z1,z284,z2,z3,z4,z15,z6])]],
   [[(0,[z107,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z524,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z525,z6]),(0,[z1,z2,z3,z4,z5,z6,z526]),(0,[z1,z2,z3,z4,z65,z5,z6])],[(0,[z1,z2,z3,z527,z4,z5,z6]),(0,[z1,z528,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z529])],[(0,[z530,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z531,z6]),(0,[z1,z2,z3,z4,z5,z6,z532])],[(0,[z1,z258,z2,z24,z3,z5,z6]),(0,[z1,z225,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z533]),(0,[z1,z2,z96,z3,z4,z5,z6]),(0,[z1,z2,z3,z534,z4,z5,z6])],[(0,[z112,z1,z2,z49,z4,z5,z6]),(0,[z535,z1,z2,z3,z4,z5,z6]),(0,[z140,z1,z159,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z27,z6]),(0,[z1,z2,z3,z4,z15,z6,z54]),(0,[z1,z2,z3,z4,z30,z6,z222]),(1,[z1,z2,z3,z4,z519,z6]),(0,[z1,z2,z3,z536,z4,z5,z6])],[(1,[z100,z2,z3,z101,z5,z6]),(0,[z143,z1,z2,z3,z4,z15,z6]),(0,[z1,z2,z3,z341,z4,z5,z6]),(0,[z1,z79,z2,z3,z4,z87,z6]),(0,[z1,z537,z2,z3,z4,z5,z6])],[(0,[z306,z1,z2,z3,z136,z5,z6]),(0,[z1,z2,z3,z4,z538,z5,z6]),(0,[z1,z2,z3,z4,z5,z539,z6]),(1,[z1,z2,z3,z4,z467,z6])],[(0,[z140,z36,z2,z3,z4,z5,z6]),(0,[z1,z2,z540,z3,z4,z5,z6]),(1,[z1,z2,z3,z4,z463,z6]),(0,[z1,z2,z3,z4,z86,z15,z6]),(0,[z1,z2,z3,z4,z5,z87,z6])]],
   [[(0,[z1,z2,z3,z541,z4,z5,z6]),(0,[z1,z2,z3,z4,z542,z5,z6]),(0,[z543,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z544,z4,z5,z6]),(0,[z545,z1,z2,z3,z4,z5,z6]),(0,[z1,z488,z2,z3,z4,z5,z6]),(1,[z1,z2,z3,z5,z104,z6])],[(0,[z1,z2,z3,z4,z5,z546,z6]),(0,[z140,z1,z2,z95,z3,z4,z5]),(0,[z547,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z548,z6]),(0,[z1,z2,z549,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z550,z5,z6]),(1,[z143,z2,z3,z4,z178,z6]),(0,[z551,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z278,z5,z6]),(0,[z1,z121,z2,z3,z4,z15,z6]),(0,[z1,z2,z3,z187,z4,z80,z6]),(0,[z1,z19,z3,z4,z5,z6,z20]),(0,[z1,z2,z3,z4,z15,z277,z6]),(0,[z1,z552,z2,z3,z4,z15,z6])],[(1,[z356,z26,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z4,z5,z6]),(0,[z2,z3,z4,z51,z5,z178,z6]),(1,[z1,z2,z3,z4,z5,z487]),(0,[z1,z2,z3,z4,z5,z6,z553]),(0,[z1,z2,z3,z4,z5,z554,z6])],[(0,[z555,z1,z2,z3,z4,z5,z6]),(0,[z1,z3,z44,z4,z5,z27,z6]),(0,[z1,z2,z71,z3,z4,z5,z6]),(0,[z1,z17,z2,z95,z4,z5,z6]),(0,[z1,z2,z95,z3,z4,z5,z6])],[(0,[z23,z2,z24,z3,z4,z5,z6]),(0,[z1,z2,z3,z556,z4,z5,z6]),(0,[z1,z557,z2,z3,z4,z5,z6])],[(0,[z1,z558,z2,z3,z4,z5,z6]),(0,[z1,z79,z2,z3,z4,z5,z6]),(0,[z559,z1,z2,z3,z4,z5,z6])],[(0,[z1,z132,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z560,z5,z6]),(0,[z306,z1,z2,z3,z4,z15,z6]),(0,[z1,z2,z96,z3,z4,z30,z6]),(0,[z1,z79,z2,z3,z105,z5,z6]),(0,[z1,z561,z2,z3,z4,z5,z6])]],
   [[(0,[z1,z2,z24,z3,z4,z15,z6]),(0,[z1,z2,z3,z4,z5,z5,z6]),(0,[z1,z2,z3,z4,z5,z213,z6]),(0,[z1,z2,z562,z3,z4,z5,z6]),(0,[z1,z322,z2,z3,z5,z61,z6]),(0,[z1,z2,z3,z4,z563,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z564]),(0,[z1,z565,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z103,z5,z6]),(1,[z1,z488,z2,z4,z15,z6]),(0,[z1,z2,z3,z4,z5,z566,z6])],[(0,[z523,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z56,z3,z4,z412,z6]),(0,[z1,z2,z3,z4,z440,z5,z6]),(0,[z36,z1,z2,z3,z59,z5,z6]),(0,[z1,z2,z3,z4,z5,z125,z169]),(0,[z1,z567,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z568,z5,z6]),(0,[z1,z2,z71,z3,z103,z5,z6])],[(1,[z1,z113,z3,z4,z5,z6]),(0,[z569,z1,z2,z3,z4,z5,z6]),(0,[z1,z284,z2,z3,z4,z5,z6]),(1,[z1,z3,z4,z5,z6,z369])],[(0,[z23,z356,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z233,z5,z6]),(1,[z306,z2,z3,z136,z5,z6]),(0,[z1,z2,z3,z4,z5,z570,z6]),(0,[z1,z284,z2,z3,z105,z5,z6]),(0,[z1,z2,z3,z105,z4,z5,z74])],[(0,[z1,z26,z38,z3,z4,z5,z6]),(0,[z1,z488,z2,z3,z4,z30,z6])],[(0,[z356,z1,z2,z3,z4,z15,z6]),(0,[z1,z38,z2,z96,z4,z5,z6]),(0,[z1,z2,z571,z3,z4,z5,z6])],[(0,[z140,z1,z2,z3,z4,z15,z6]),(0,[z1,z62,z2,z3,z4,z65,z5]),(1,[z1,z2,z4,z103,z15,z6]),(0,[z572,z1,z2,z3,z4,z5,z6])],[(0,[z1,z573,z2,z3,z4,z5,z6]),(0,[z1,z574,z2,z3,z4,z5,z6]),(0,[z1,z575,z2,z3,z4,z5,z6]),(0,[z1,z2,z576,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z577,z6]),(0,[z1,z443,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z578,z6])]],
   [[(0,[z1,z66,z24,z3,z4,z5,z6]),(0,[z143,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z71,z3,z4,z30,z6]),(0,[z1,z2,z95,z3,z4,z30,z6]),(0,[z1,z2,z3,z4,z579,z5,z6]),(0,[z1,z79,z2,z3,z187,z5,z6]),(0,[z1,z2,z3,z580,z4,z5,z6])],[(0,[z1,z2,z3,z4,z178,z15,z6]),(0,[z1,z2,z3,z4,z5,z581,z6]),(0,[z1,z62,z2,z3,z4,z5,z125]),(1,[z1,z2,z3,z4,z5,z272]),(0,[z1,z443,z3,z4,z5,z6,z31])],[(0,[z1,z2,z3,z582,z4,z5,z6]),(0,[z1,z583,z2,z3,z4,z5,z6]),(0,[z1,z79,z2,z3,z4,z30,z6]),(0,[z1,z2,z3,z4,z86,z5,z6])],[(0,[z1,z584,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z242,z6]),(0,[z1,z2,z3,z585,z4,z5,z6]),(1,[z1,z335,z2,z3,z4,z5]),(0,[z1,z2,z3,z101,z103,z5,z6]),(0,[z1,z2,z71,z3,z86,z5,z6]),(0,[z1,z2,z3,z4,z5,z177,z31])],[(0,[z1,z2,z3,z4,z586,z5,z6]),(0,[z1,z2,z56,z3,z4,z15,z6]),(0,[z1,z2,z3,z587,z4,z5,z6]),(0,[z1,z2,z3,z187,z4,z61,z6]),(0,[z1,z2,z3,z4,z103,z30,z6]),(0,[z1,z2,z3,z4,z5,z6,z588])],[(0,[z100,z1,z121,z2,z3,z5,z6]),(0,[z1,z2,z3,z589,z4,z5,z6]),(0,[z1,z590,z2,z3,z4,z5,z6]),(0,[z1,z121,z2,z3,z4,z5,z6]),(0,[z1,z97,z2,z3,z103,z5,z6]),(0,[z1,z552,z2,z3,z4,z5,z6])],[(0,[z1,z591,z2,z3,z4,z5,z6]),(0,[z140,z1,z2,z3,z4,z5,z74]),(0,[z1,z592,z2,z3,z4,z5,z6]),(0,[z593,z1,z2,z3,z4,z5,z6]),(0,[z1,z121,z2,z3,z105,z5,z6]),(0,[z371,z1,z2,z3,z4,z30,z6]),(0,[z1,z284,z2,z3,z4,z30,z6]),(0,[z1,z2,z3,z4,z5,z6,z594])],[(0,[z1,z2,z595,z3,z4,z5,z6]),(0,[z100,z1,z97,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z5,z596,z6])]],
   [[(0,[z1,z2,z3,z4,z597,z5,z6]),(0,[z1,z2,z3,z4,z598,z5,z6]),(0,[z140,z1,z19,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z599,z5,z6])],[(0,[z1,z2,z3,z3,z4,z30,z6])],[(0,[z306,z1,z2,z3,z4,z5,z6]),(0,[z143,z1,z66,z2,z3,z4,z6]),(0,[z1,z2,z3,z4,z600,z5,z6]),(0,[z1,z2,z3,z4,z601,z5,z6]),(0,[z1,z62,z2,z3,z4,z5,z31]),(0,[z1,z2,z3,z4,z5,z602,z6]),(0,[z1,z2,z3,z603,z4,z5,z6])],[(0,[z1,z2,z24,z3,z4,z5,z6]),(0,[z1,z604,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z136,z4,z5,z130]),(0,[z1,z2,z3,z39,z4,z15,z6]),(0,[z605,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z96,z3,z4,z5,z487]),(0,[z1,z2,z3,z4,z5,z6,z606]),(0,[z1,z2,z3,z472,z5,z27,z6]),(0,[z1,z607,z2,z3,z4,z5,z6])],[(0,[z143,z50,z2,z3,z4,z5,z6]),(0,[z143,z1,z2,z3,z4,z30,z6]),(0,[z1,z608,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z609,z4,z5,z6]),(0,[z1,z97,z2,z3,z4,z30,z6])],[(0,[z1,z2,z3,z101,z86,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z610]),(0,[z1,z182,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z611,z6])],[(0,[z1,z2,z3,z4,z612,z5,z6]),(0,[z1,z2,z613,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z86,z30,z6])],[(0,[z1,z132,z2,z24,z3,z4,z6]),(0,[z112,z1,z2,z56,z4,z5,z6]),(0,[z1,z97,z2,z3,z86,z5,z6]),(0,[z1,z2,z3,z4,z5,z614,z6]),(0,[z1,z2,z3,z4,z5,z74,z125])]],
   [[(0,[z356,z1,z2,z3,z4,z5,z6]),(0,[z112,z37,z1,z2,z4,z5,z6]),(0,[z615,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z104,z6]),(0,[z1,z2,z3,z4,z5,z6,z616])],[(0,[z1,z2,z3,z617,z4,z5,z6]),(0,[z55,z1,z38,z2,z4,z5,z6]),(0,[z1,z618,z2,z3,z4,z5,z6]),(0,[z140,z1,z2,z3,z4,z5,z6]),(0,[z1,z619,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z620]),(0,[z1,z121,z2,z3,z4,z30,z6]),(0,[z1,z2,z621,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z315,z5,z6]),(1,[z37,z1,z39,z4,z5,z6]),(0,[z1,z97,z79,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z15,z15,z6])],[(0,[z622,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z467,z6]),(0,[z1,z623,z2,z3,z4,z5,z6]),(0,[z1,z2,z624,z3,z4,z5,z6]),(0,[z1,z64,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z625,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z626]),(0,[z1,z121,z2,z3,z86,z5,z6]),(0,[z1,z627,z2,z3,z4,z5,z6]),(0,[z1,z628,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z629,z4,z5,z6])],[(0,[z1,z630,z2,z3,z4,z5,z6]),(0,[z1,z2,z631,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z632,z5,z6]),(0,[z1,z97,z2,z3,z14,z5,z6]),(0,[z1,z488,z2,z85,z4,z5,z6])],[(0,[z306,z1,z2,z3,z4,z30,z6]),(0,[z1,z2,z3,z4,z5,z61,z6]),(0,[z1,z2,z3,z603,z4,z30,z6])],[(0,[z1,z2,z24,z3,z4,z30,z6]),(0,[z1,z2,z56,z3,z4,z5,z6]),(0,[z1,z2,z633,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z18])]],
   [[(0,[z112,z55,z2,z3,z4,z5,z6]),(0,[z634,z1,z2,z3,z4,z5,z6]),(0,[z50,z2,z3,z4,z51,z5,z6]),(0,[z1,z2,z3,z4,z5,z635,z6]),(1,[z1,z121,z3,z44,z5,z6]),(0,[z1,z2,z3,z4,z5,z636,z6]),(0,[z1,z2,z637,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z297,z6])],[(1,[z1,z338,z2,z3,z4,z6]),(0,[z1,z2,z3,z638,z4,z5,z6]),(1,[z1,z2,z71,z4,z15,z6]),(0,[z1,z2,z3,z639,z4,z5,z6]),(0,[z1,z2,z3,z4,z30,z500,z6])],[(0,[z36,z1,z2,z3,z4,z5,z74]),(0,[z140,z1,z62,z2,z3,z4,z5]),(1,[z1,z2,z3,z4,z53,z6]),(1,[z1,z2,z3,z4,z65,z177])],[(0,[z1,z2,z3,z4,z384,z5,z6]),(0,[z1,z2,z640,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z641,z6]),(0,[z1,z642,z2,z3,z4,z5,z6]),(1,[z1,z2,z3,z472,z5,z6])],[(0,[z356,z1,z2,z3,z4,z30,z6]),(0,[z1,z2,z3,z4,z5,z643,z6]),(0,[z50,z1,z2,z3,z4,z51,z6]),(0,[z36,z1,z19,z2,z3,z4,z5]),(0,[z1,z644,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z15,z125,z6]),(0,[z1,z2,z3,z4,z15,z87,z6]),(0,[z1,z645,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z646])],[(0,[z1,z79,z2,z3,z136,z5,z6]),(0,[z1,z647,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z44,z4,z5,z263]),(0,[z1,z2,z3,z4,z5,z648,z6]),(0,[z1,z2,z3,z4,z5,z6,z649])],[(0,[z1,z2,z650,z3,z4,z5,z6]),(0,[z37,z1,z2,z3,z4,z15,z6]),(0,[z1,z2,z3,z39,z4,z5,z6]),(1,[z1,z46,z3,z4,z61,z6]),(0,[z1,z2,z3,z4,z30,z6,z20]),(0,[z1,z2,z3,z105,z4,z5,z31]),(0,[z1,z2,z3,z4,z65,z177,z6])],[(0,[z1,z2,z3,z4,z651,z5,z6]),(1,[z1,z2,z353,z3,z4,z5]),(0,[z652,z1,z2,z3,z4,z5,z6]),(1,[z1,z2,z3,z4,z5,z263]),(0,[z622,z1,z2,z3,z4,z30,z6])]],
   [[(0,[z1,z2,z3,z4,z653,z5,z6]),(0,[z654,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z655,z3,z4,z5,z6])],[(0,[z1,z2,z656,z3,z4,z5,z6]),(1,[z1,z2,z3,z59,z5,z6]),(0,[z1,z2,z657,z3,z4,z5,z6])],[(1,[z1,z2,z3,z4,z384,z6]),(0,[z1,z2,z3,z4,z5,z658,z6]),(0,[z1,z62,z2,z3,z4,z15,z6]),(0,[z1,z2,z3,z4,z30,z15,z6]),(0,[z1,z2,z223,z3,z4,z5,z6])],[(0,[z112,z1,z38,z2,z4,z5,z6]),(0,[z1,z2,z56,z3,z4,z30,z6]),(0,[z1,z2,z3,z105,z101,z5,z6]),(0,[z1,z2,z3,z4,z15,z6,z169]),(0,[z1,z47,z2,z3,z4,z376,z6]),(0,[z1,z2,z3,z346,z4,z5,z6]),(0,[z1,z2,z3,z4,z519,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z89])],[(0,[z1,z2,z3,z659,z4,z5,z6]),(0,[z112,z1,z2,z3,z4,z315,z6]),(0,[z1,z2,z3,z4,z5,z6,z319]),(0,[z1,z2,z3,z4,z5,z6,z660]),(0,[z1,z2,z3,z4,z661,z5,z6]),(0,[z1,z2,z3,z4,z662,z5,z6])],[(0,[z1,z19,z3,z44,z4,z5,z6])],[(0,[z1,z2,z3,z14,z101,z5,z6]),(0,[z1,z663,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z664,z4,z5,z6]),(0,[z1,z2,z3,z665,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z666,z6])]],
   [[(0,[z1,z667,z2,z3,z4,z5,z6]),(0,[z1,z668,z2,z3,z4,z5,z6]),(0,[z50,z1,z2,z3,z187,z4,z6]),(1,[z1,z38,z96,z4,z5,z6])],[(0,[z1,z2,z3,z669,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z670,z6]),(0,[z140,z1,z2,z3,z4,z5,z31]),(0,[z1,z671,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z672,z6]),(0,[z1,z2,z3,z4,z673,z5,z6])],[(0,[z1,z2,z3,z39,z4,z30,z6]),(0,[z1,z2,z3,z674,z4,z5,z6]),(0,[z1,z62,z2,z3,z4,z5,z20]),(0,[z1,z47,z2,z3,z4,z463,z6]),(0,[z1,z675,z2,z3,z4,z5,z6])],[(1,[z112,z2,z49,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z676,z6]),(0,[z143,z1,z46,z2,z3,z4,z6]),(0,[z1,z2,z3,z4,z677,z5,z6]),(0,[z1,z2,z3,z4,z30,z678,z6])],[(0,[z1,z2,z3,z49,z4,z15,z6]),(0,[z679,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z680,z5,z6]),(0,[z1,z2,z3,z4,z681,z5,z6]),(0,[z1,z2,z3,z4,z30,z125,z6]),(0,[z1,z2,z3,z4,z30,z87,z6]),(0,[z1,z79,z2,z3,z4,z177,z6]),(0,[z1,z682,z2,z3,z4,z5,z6])],[(0,[z683,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z105,z136,z5,z6]),(0,[z36,z1,z2,z3,z341,z5,z6])],[(0,[z684,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z685,z5,z6]),(0,[z36,z1,z62,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z686,z6]),(0,[z1,z46,z3,z4,z5,z61,z6]),(0,[z1,z186,z2,z3,z4,z5,z177]),(0,[z1,z2,z3,z4,z5,z177,z6])],[(0,[z1,z25,z2,z24,z3,z4,z5]),(0,[z1,z97,z19,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z6,z257,z31])]],
   [[(0,[z1,z2,z3,z14,z136,z5,z6]),(0,[z1,z2,z687,z3,z4,z5,z6]),(0,[z1,z2,z3,z688,z4,z5,z6]),(0,[z1,z2,z3,z4,z689,z5,z6]),(0,[z1,z2,z3,z4,z690,z5,z6])],[(0,[z112,z1,z84,z3,z4,z5,z6]),(0,[z1,z2,z3,z449,z4,z5,z6]),(0,[z37,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z61,z15,z6])],[(1,[z1,z2,z3,z449,z5,z6]),(0,[z691,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z692,z3,z4,z5,z6]),(0,[z1,z693,z2,z3,z4,z5,z6])],[(0,[z1,z2,z694,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z30,z6,z169]),(0,[z695,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z85,z3,z4,z15,z6]),(0,[z1,z2,z3,z696,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z697])],[(0,[z112,z1,z2,z3,z4,z5,z11]),(0,[z698,z1,z2,z3,z4,z5,z6]),(1,[z1,z2,z3,z4,z5,z162]),(0,[z1,z699,z2,z3,z4,z5,z6]),(0,[z1,z186,z2,z3,z4,z65,z6]),(0,[z700,z1,z2,z3,z4,z5,z6])],[(0,[z701,z1,z2,z3,z4,z5,z6]),(0,[z1,z62,z2,z3,z4,z5,z6]),(0,[z702,z1,z2,z3,z4,z5,z6]),(0,[z1,z703,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z30,z5,z6]),(0,[z1,z79,z2,z3,z5,z87,z6])],[(0,[z1,z2,z704,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z367]),(0,[z1,z2,z3,z4,z5,z705,z6]),(0,[z1,z2,z3,z105,z4,z15,z6]),(0,[z1,z79,z2,z3,z4,z86,z6])],[(0,[z1,z706,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z15,z602,z6]),(0,[z1,z2,z3,z4,z678,z5,z6]),(0,[z1,z2,z3,z4,z65,z30,z6])]]]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkB : List (List (List (ℕ × List W))) :=
  [[[(0,[z1,z2,z3,z707,z59,z6]),(0,[z140,z1,z2,z3,z236,z5]),(0,[z1,z2,z3,z4,z148,z6]),(0,[z1,z2,z3,z4,z30,z98]),(0,[z1,z708,z3,z4,z5,z6]),(0,[z1,z2,z3,z105,z5,z176]),(0,[z1,z2,z344,z14,z5,z6])],[(0,[z1,z2,z3,z5,z709,z6]),(0,[z1,z2,z4,z5,z6,z710]),(0,[z1,z2,z4,z5,z711,z6]),(0,[z37,z1,z39,z4,z5,z6]),(0,[z1,z712,z3,z4,z15,z6])],[(0,[z1,z713,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z714,z6]),(0,[z1,z72,z2,z3,z5,z6]),(0,[z1,z79,z2,z3,z5,z272]),(0,[z1,z2,z3,z35,z5,z31])],[(0,[z1,z2,z3,z4,z5,z715]),(0,[z1,z2,z330,z4,z15,z6]),(0,[z1,z2,z3,z716,z386,z6])],[(0,[z1,z132,z144,z3,z4,z6]),(0,[z1,z2,z3,z717,z5,z6]),(0,[z1,z2,z3,z718,z5,z6]),(0,[z1,z3,z4,z719,z5,z6]),(0,[z1,z2,z3,z278,z6,z31]),(0,[z1,z2,z3,z5,z720,z6]),(0,[z1,z72,z186,z2,z3,z6])],[(0,[z1,z2,z3,z4,z5,z721]),(0,[z1,z113,z3,z449,z5,z6]),(0,[z1,z38,z96,z438,z5,z6]),(0,[z1,z2,z3,z14,z5,z272]),(0,[z1,z2,z3,z4,z5,z722])],[(0,[z1,z84,z3,z4,z315,z6]),(0,[z2,z3,z723,z101,z5,z6]),(0,[z1,z225,z3,z4,z15,z6]),(0,[z1,z2,z3,z154,z5,z724]),(0,[z1,z97,z3,z29,z5,z6]),(0,[z1,z2,z3,z4,z725,z6]),(0,[z1,z2,z4,z5,z726,z18])],[(0,[z1,z84,z3,z4,z5,z319]),(0,[z112,z2,z49,z4,z15,z6]),(0,[z1,z2,z3,z136,z5,z162]),(0,[z1,z2,z727,z4,z5,z6]),(0,[z1,z121,z3,z44,z5,z6]),(0,[z1,z728,z3,z4,z30,z6]),(0,[z1,z2,z3,z35,z5,z220])]],
   [[(0,[z1,z338,z2,z3,z4,z6]),(0,[z1,z2,z3,z4,z729,z6]),(0,[z1,z2,z730,z4,z5,z6]),(0,[z55,z2,z56,z4,z15,z6]),(0,[z1,z2,z3,z731,z4,z6]),(0,[z230,z2,z3,z4,z178,z6]),(0,[z1,z2,z3,z4,z180,z6]),(0,[z1,z2,z71,z4,z15,z6]),(0,[z1,z413,z3,z4,z500,z6]),(0,[z1,z2,z3,z4,z6,z732])],[(0,[z1,z2,z3,z4,z315,z11]),(0,[z1,z2,z3,z4,z53,z6])],[(0,[z1,z2,z3,z4,z15,z238]),(0,[z1,z2,z3,z472,z5,z6]),(1,[z1,z2,z4,z5,z726])],[(0,[z702,z24,z3,z4,z5,z6]),(0,[z1,z2,z3,z5,z60,z6]),(0,[z1,z2,z3,z5,z208,z31]),(0,[z1,z2,z4,z30,z452,z6])],[(1,[z2,z3,z723,z5,z6])],[(0,[z1,z79,z2,z3,z109,z6]),(0,[z37,z1,z39,z4,z30,z6]),(0,[z1,z97,z3,z67,z5,z6]),(0,[z1,z46,z3,z4,z61,z6]),(0,[z1,z2,z71,z103,z15,z6])],[(0,[z1,z2,z733,z4,z5,z6]),(0,[z1,z2,z3,z109,z440,z6]),(0,[z1,z2,z3,z707,z4,z6]),(0,[z1,z19,z159,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z263]),(0,[z1,z72,z2,z3,z30,z6])],[(0,[z1,z258,z3,z5,z27,z6]),(0,[z1,z734,z2,z3,z5,z6]),(0,[z140,z2,z3,z4,z5,z735]),(0,[z1,z46,z381,z3,z4,z61]),(0,[z1,z2,z3,z736,z5,z6]),(0,[z1,z2,z3,z737,z5,z6])]],
   [[(0,[z1,z249,z2,z241,z4,z5]),(0,[z1,z738,z2,z3,z4,z5]),(0,[z1,z739,z2,z3,z4,z6]),(0,[z1,z2,z3,z59,z5,z6]),(0,[z1,z79,z2,z3,z440,z6]),(0,[z50,z2,z3,z4,z21,z6]),(1,[z1,z3,z719,z5,z6]),(0,[z1,z2,z3,z187,z60,z6]),(0,[z1,z322,z2,z3,z5,z70]),(0,[z1,z2,z3,z4,z463,z98])],[(0,[z1,z2,z3,z4,z384,z6]),(0,[z1,z740,z3,z4,z5,z6]),(0,[z1,z82,z3,z4,z61,z6]),(0,[z1,z2,z3,z4,z30,z722])],[(0,[z1,z2,z3,z741,z5,z6])],[(0,[z1,z742,z2,z3,z148,z6]),(0,[z1,z121,z3,z44,z30,z6]),(0,[z1,z2,z3,z5,z6,z743])],[(0,[z1,z712,z3,z4,z5,z6]),(0,[z1,z2,z3,z28,z157,z6]),(0,[z1,z509,z3,z4,z61,z6]),(0,[z1,z72,z2,z3,z602,z6]),(0,[z1,z284,z2,z3,z257,z31])],[(0,[z1,z2,z3,z744,z4,z6]),(0,[z1,z2,z3,z4,z745,z6]),(0,[z1,z2,z3,z746,z4,z6]),(0,[z1,z2,z95,z218,z4,z5]),(0,[z1,z2,z3,z4,z157,z367]),(0,[z1,z2,z3,z4,z70,z15]),(0,[z1,z2,z4,z747,z5,z6]),(0,[z1,z682,z2,z4,z15,z6])],[(0,[z1,z2,z3,z748,z5,z6]),(0,[z1,z2,z3,z4,z5,z749]),(0,[z1,z84,z3,z4,z5,z11]),(0,[z1,z734,z144,z3,z5,z6]),(0,[z1,z19,z3,z4,z15,z20]),(0,[z1,z2,z3,z472,z30,z6]),(0,[z1,z2,z3,z4,z5,z750]),(0,[z1,z3,z4,z15,z6,z369]),(0,[z1,z2,z3,z4,z177,z162])],[(0,[z1,z2,z3,z4,z751,z6]),(0,[z1,z2,z71,z86,z15,z6])]],
   [[(0,[z1,z77,z338,z2,z3,z6]),(0,[z1,z2,z3,z4,z5,z752]),(0,[z50,z2,z3,z154,z51,z6]),(0,[z1,z2,z3,z86,z53,z6]),(0,[z1,z79,z2,z3,z60,z6])],[(0,[z1,z2,z3,z341,z5,z31]),(0,[z140,z2,z624,z3,z4,z5]),(0,[z1,z753,z2,z3,z4,z6]),(0,[z1,z2,z99,z4,z30,z6])],[(0,[z107,z1,z25,z2,z4,z5]),(0,[z112,z2,z49,z4,z5,z6]),(0,[z1,z754,z3,z4,z5,z6]),(0,[z1,z755,z2,z3,z4,z6]),(0,[z50,z2,z3,z357,z4,z6]),(0,[z1,z2,z3,z756,z5,z6]),(0,[z1,z2,z3,z4,z30,z263]),(0,[z1,z2,z85,z4,z378,z6]),(0,[z1,z72,z2,z3,z104,z6]),(0,[z1,z2,z3,z35,z15,z6]),(0,[z1,z2,z3,z757,z5,z6]),(0,[z1,z2,z3,z758,z5,z6])],[(0,[z1,z2,z136,z103,z15,z6]),(0,[z1,z79,z2,z3,z53,z6]),(0,[z1,z62,z3,z472,z5,z27]),(0,[z1,z2,z3,z759,z4,z6]),(0,[z1,z2,z4,z15,z672,z6]),(1,[z1,z2,z3,z4,z732])],[(0,[z1,z258,z2,z241,z5,z6]),(0,[z100,z8,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z5,z724]),(0,[z1,z2,z3,z59,z30,z6]),(0,[z1,z760,z159,z3,z5,z6]),(0,[z1,z2,z3,z438,z52,z6])],[(0,[z107,z23,z24,z4,z5,z6]),(0,[z1,z132,z3,z4,z61,z6]),(0,[z37,z1,z84,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z238]),(0,[z1,z2,z3,z4,z761,z6])],[(0,[z1,z2,z3,z4,z762,z6]),(0,[z1,z2,z3,z105,z5,z238]),(0,[z1,z2,z3,z28,z5,z367]),(0,[z1,z2,z3,z763,z5,z6]),(0,[z1,z2,z415,z4,z15,z6]),(0,[z1,z2,z3,z6,z764,z115]),(0,[z1,z186,z2,z3,z4,z222]),(0,[z1,z372,z2,z4,z5,z18])],[(0,[z1,z3,z4,z5,z6,z765]),(0,[z343,z2,z3,z136,z5,z6]),(0,[z1,z2,z3,z747,z5,z6]),(0,[z1,z2,z3,z105,z15,z74]),(0,[z205,z2,z3,z4,z282,z6]),(0,[z1,z443,z3,z4,z5,z18]),(0,[z1,z2,z3,z4,z65,z732])]],
   [[(0,[z1,z2,z3,z766,z5,z6]),(0,[z107,z1,z77,z2,z5,z6]),(0,[z1,z2,z767,z4,z5,z6]),(0,[z1,z2,z3,z5,z238,z31]),(0,[z1,z62,z159,z3,z4,z5]),(0,[z1,z2,z3,z4,z768,z6]),(0,[z1,z2,z3,z4,z5,z769])],[(0,[z770,z2,z3,z4,z5,z6])],[(0,[z112,z2,z49,z233,z5,z6]),(0,[z1,z2,z771,z4,z5,z6])],[(0,[z1,z772,z3,z4,z5,z6]),(0,[z1,z119,z2,z3,z105,z6]),(0,[z1,z2,z120,z4,z30,z6]),(0,[z1,z38,z96,z4,z30,z6]),(0,[z1,z47,z2,z103,z376,z6]),(0,[z1,z773,z2,z3,z4,z15]),(0,[z1,z391,z2,z3,z192,z6]),(0,[z1,z2,z3,z5,z774,z6]),(0,[z1,z186,z2,z368,z4,z6])],[(0,[z1,z2,z3,z4,z775,z6]),(0,[z306,z311,z2,z3,z5,z6]),(0,[z1,z381,z2,z3,z4,z30]),(0,[z1,z2,z747,z103,z5,z6])],[(0,[z1,z2,z3,z4,z776,z6]),(0,[z1,z2,z3,z4,z5,z777]),(0,[z37,z1,z727,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z778]),(0,[z1,z2,z3,z4,z5,z779]),(0,[z1,z2,z95,z4,z5,z726]),(1,[z1,z2,z3,z5,z780])],[(0,[z112,z2,z49,z4,z30,z6]),(0,[z174,z2,z3,z136,z5,z6]),(0,[z1,z2,z3,z4,z5,z735]),(0,[z1,z2,z781,z4,z5,z6]),(0,[z1,z72,z2,z103,z15,z6]),(0,[z1,z3,z4,z30,z6,z369])],[(0,[z1,z2,z3,z4,z782,z6]),(0,[z1,z783,z2,z3,z4,z5])]],
   [[(0,[z1,z2,z3,z4,z784,z6]),(0,[z1,z2,z3,z4,z5,z785]),(0,[z1,z2,z3,z4,z5,z786])],[(0,[z1,z2,z3,z4,z787,z6]),(0,[z1,z2,z3,z4,z30,z238]),(0,[z1,z121,z3,z5,z6,z369]),(0,[z1,z19,z3,z4,z5,z20]),(0,[z1,z2,z3,z160,z5,z31]),(0,[z1,z788,z2,z3,z6,z115]),(0,[z1,z2,z3,z789,z5,z6]),(0,[z1,z2,z3,z4,z177,z649])],[(0,[z1,z25,z2,z3,z4,z5]),(0,[z1,z381,z24,z3,z4,z5]),(0,[z1,z2,z3,z4,z15,z319]),(0,[z2,z3,z790,z4,z5,z6]),(0,[z1,z2,z3,z5,z6,z791]),(0,[z1,z2,z3,z4,z792,z6]),(0,[z1,z2,z4,z15,z6,z10]),(0,[z1,z79,z2,z3,z625,z6])],[(0,[z1,z2,z3,z793,z4,z6]),(0,[z1,z2,z3,z794,z5,z6]),(0,[z1,z2,z207,z14,z5,z6]),(0,[z1,z97,z3,z128,z15,z6]),(0,[z1,z97,z3,z5,z6,z369]),(0,[z1,z2,z3,z795,z5,z6])],[(0,[z1,z2,z796,z4,z5,z6]),(0,[z2,z3,z723,z4,z5,z6]),(0,[z1,z121,z407,z3,z5,z6]),(0,[z36,z2,z3,z341,z5,z169]),(0,[z1,z2,z3,z4,z5,z797]),(0,[z1,z2,z3,z4,z5,z798]),(0,[z1,z79,z2,z3,z87,z162])],[(0,[z1,z2,z3,z449,z30,z6]),(0,[z1,z2,z3,z4,z5,z799]),(0,[z1,z2,z3,z4,z800,z6]),(1,[z1,z2,z747,z5,z6]),(0,[z230,z2,z3,z4,z42,z6]),(0,[z1,z2,z3,z35,z5,z6])],[(0,[z356,z801,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z802]),(0,[z1,z2,z3,z4,z803,z6]),(0,[z50,z2,z3,z4,z51,z6]),(0,[z1,z2,z3,z4,z52,z6]),(0,[z1,z19,z3,z4,z5,z369]),(0,[z1,z2,z510,z4,z30,z6])],[(0,[z1,z2,z3,z804,z4,z6]),(0,[z1,z2,z3,z805,z4,z5]),(0,[z1,z2,z4,z265,z15,z6]),(0,[z1,z2,z3,z4,z5,z806]),(0,[z1,z2,z3,z105,z278,z6]),(0,[z1,z2,z3,z4,z807,z6]),(0,[z1,z79,z2,z3,z146,z6])]],
   [[(0,[z1,z2,z3,z5,z6,z808]),(0,[z76,z26,z3,z4,z5,z6]),(0,[z1,z38,z84,z4,z5,z6]),(0,[z1,z809,z2,z3,z4,z5]),(0,[z1,z810,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z811,z6]),(0,[z1,z2,z3,z4,z812,z6]),(0,[z1,z2,z3,z4,z813,z6]),(0,[z1,z814,z3,z4,z5,z6]),(0,[z1,z64,z2,z3,z4,z6])],[(0,[z1,z2,z3,z4,z5,z815]),(0,[z1,z2,z3,z341,z15,z6]),(0,[z1,z121,z3,z44,z5,z45]),(0,[z1,z2,z71,z5,z452,z6]),(0,[z1,z2,z3,z4,z30,z779])],[(0,[z1,z2,z3,z4,z816,z6]),(0,[z1,z2,z3,z4,z5,z70]),(0,[z1,z2,z3,z105,z5,z74])],[(0,[z1,z2,z3,z817,z5,z6]),(0,[z1,z2,z3,z438,z157,z6]),(0,[z818,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z236,z5,z125]),(0,[z1,z186,z2,z3,z4,z732])],[(0,[z1,z2,z819,z4,z5,z6]),(0,[z1,z249,z2,z3,z4,z30]),(0,[z50,z2,z3,z440,z51,z6]),(0,[z1,z3,z4,z5,z369,z45]),(0,[z1,z2,z3,z486,z5,z31])],[(0,[z1,z2,z3,z820,z5,z6]),(0,[z1,z2,z3,z4,z5,z821]),(0,[z1,z19,z3,z4,z30,z20]),(0,[z1,z2,z470,z4,z15,z6]),(0,[z1,z2,z3,z789,z30,z6]),(0,[z1,z284,z2,z3,z5,z780])],[(0,[z1,z2,z3,z4,z822,z6]),(0,[z23,z25,z24,z3,z4,z5]),(0,[z1,z84,z3,z4,z15,z6]),(0,[z1,z2,z3,z4,z823,z6]),(0,[z1,z64,z19,z2,z3,z4])],[(0,[z107,z1,z2,z4,z775,z6]),(0,[z1,z2,z3,z4,z5,z824]),(0,[z1,z38,z595,z4,z5,z6]),(0,[z1,z38,z96,z4,z5,z487]),(0,[z1,z2,z3,z795,z30,z6])]],
   [[(0,[z1,z825,z2,z3,z4,z6]),(0,[z143,z225,z3,z4,z178,z6]),(0,[z1,z38,z727,z4,z5,z6]),(0,[z1,z2,z826,z4,z5,z6]),(0,[z1,z2,z3,z60,z15,z6]),(0,[z1,z2,z3,z4,z65,z614]),(0,[z1,z72,z2,z3,z177,z6]),(0,[z1,z2,z3,z5,z780,z31]),(0,[z1,z2,z3,z4,z827,z6])],[(0,[z1,z2,z3,z4,z15,z11]),(0,[z1,z828,z2,z3,z4,z5]),(0,[z1,z97,z19,z3,z5,z31]),(0,[z1,z121,z2,z103,z15,z6]),(0,[z1,z72,z2,z103,z5,z6]),(0,[z1,z2,z3,z35,z30,z6])],[(0,[z1,z3,z829,z4,z5,z6]),(0,[z1,z3,z4,z15,z6,z830]),(0,[z1,z2,z3,z236,z380,z6])],[(0,[z1,z2,z3,z28,z15,z6]),(0,[z1,z2,z3,z4,z831,z6]),(0,[z1,z97,z2,z103,z15,z6]),(0,[z1,z2,z103,z15,z6,z31]),(0,[z1,z72,z552,z2,z3,z6])],[(0,[z1,z77,z2,z241,z5,z6]),(0,[z1,z2,z3,z4,z315,z6]),(0,[z1,z2,z3,z4,z15,z367]),(0,[z1,z121,z3,z5,z416,z6]),(0,[z1,z2,z3,z4,z832,z6]),(0,[z1,z2,z3,z833,z5,z6]),(0,[z1,z2,z3,z346,z15,z6])],[(0,[z1,z2,z3,z4,z5,z319]),(0,[z1,z2,z3,z723,z5,z6]),(0,[z1,z2,z3,z438,z5,z367])],[(0,[z1,z2,z3,z4,z5,z834]),(0,[z1,z2,z353,z3,z4,z15]),(0,[z1,z835,z2,z3,z4,z6]),(0,[z1,z97,z3,z128,z5,z6]),(0,[z1,z2,z3,z4,z30,z70]),(0,[z1,z47,z2,z103,z15,z6])],[(0,[z1,z836,z2,z3,z5,z6]),(0,[z1,z2,z3,z837,z5,z6]),(0,[z50,z1,z72,z2,z3,z6]),(0,[z140,z312,z2,z3,z4,z5]),(0,[z37,z1,z39,z4,z148,z6]),(0,[z1,z2,z3,z838,z5,z6])]],
   [[(0,[z1,z2,z241,z4,z15,z6]),(0,[z1,z172,z2,z4,z15,z6]),(0,[z1,z2,z4,z309,z15,z6]),(0,[z1,z2,z3,z839,z5,z6]),(0,[z1,z2,z692,z4,z30,z6]),(0,[z1,z2,z248,z4,z5,z18]),(0,[z1,z62,z3,z4,z5,z369]),(0,[z1,z2,z3,z840,z15,z6]),(0,[z1,z2,z3,z5,z220,z31])],[(0,[z1,z760,z2,z3,z5,z6])],[(0,[z1,z2,z368,z101,z5,z6]),(0,[z2,z3,z4,z5,z841,z6]),(0,[z1,z2,z3,z4,z5,z842]),(0,[z1,z72,z2,z3,z86,z6]),(0,[z1,z2,z368,z4,z5,z220])],[(0,[z1,z2,z3,z4,z843,z6]),(0,[z1,z2,z105,z103,z15,z6]),(0,[z1,z3,z4,z5,z844,z6])],[(0,[z1,z2,z3,z341,z5,z6]),(0,[z1,z2,z3,z4,z5,z845]),(0,[z1,z446,z2,z3,z4,z222]),(0,[z1,z2,z345,z4,z5,z125])],[(0,[z1,z2,z3,z233,z5,z319]),(0,[z390,z2,z3,z101,z5,z6]),(0,[z1,z2,z3,z4,z157,z6]),(0,[z1,z2,z3,z4,z846,z6]),(0,[z1,z2,z3,z4,z847,z6]),(0,[z1,z3,z4,z5,z6,z848])],[(0,[z1,z2,z3,z4,z5,z849]),(0,[z1,z2,z850,z4,z5,z6]),(0,[z1,z2,z3,z4,z851,z6]),(0,[z1,z2,z3,z4,z15,z220]),(0,[z1,z64,z2,z3,z4,z54])],[(0,[z1,z2,z3,z4,z6,z852]),(0,[z1,z321,z2,z3,z5,z31]),(0,[z1,z159,z3,z4,z15,z6]),(0,[z140,z1,z443,z3,z4,z5]),(0,[z37,z1,z39,z4,z180,z6]),(0,[z1,z2,z3,z5,z853,z6]),(0,[z1,z72,z2,z71,z15,z6]),(0,[z1,z3,z4,z5,z6,z854]),(0,[z1,z2,z3,z4,z855,z6])]],
   [[(0,[z1,z2,z3,z4,z242,z319]),(0,[z50,z1,z2,z368,z4,z6]),(0,[z36,z2,z3,z4,z5,z156]),(0,[z1,z2,z223,z4,z15,z6])],[(0,[z1,z84,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z30,z319]),(0,[z1,z856,z3,z4,z5,z6]),(0,[z143,z323,z2,z3,z4,z6]),(0,[z857,z2,z3,z4,z5,z6]),(0,[z1,z19,z3,z4,z5,z434]),(0,[z1,z443,z284,z3,z5,z31]),(0,[z1,z2,z3,z4,z5,z780])],[(0,[z1,z2,z3,z858,z5,z6]),(0,[z1,z2,z3,z859,z5,z6]),(0,[z1,z97,z3,z128,z30,z6]),(0,[z1,z322,z2,z3,z15,z6]),(0,[z1,z860,z2,z3,z5,z6]),(0,[z1,z488,z72,z2,z15,z6]),(0,[z1,z2,z3,z105,z5,z780])],[(0,[z1,z25,z77,z2,z3,z5]),(0,[z1,z2,z223,z4,z378,z6]),(0,[z1,z861,z3,z4,z30,z6]),(0,[z622,z2,z3,z4,z678,z6])],[(0,[z23,z132,z24,z3,z4,z6]),(0,[z1,z2,z3,z4,z5,z11]),(0,[z1,z2,z368,z136,z5,z6])],[(0,[z36,z9,z2,z3,z4,z5])],[(0,[z1,z862,z3,z4,z5,z6]),(0,[z1,z2,z3,z28,z5,z6]),(0,[z1,z2,z3,z4,z52,z487]),(0,[z1,z121,z3,z44,z53,z6]),(0,[z1,z64,z2,z3,z4,z162])],[(0,[z23,z241,z24,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z367]),(0,[z1,z2,z3,z346,z5,z6]),(0,[z1,z2,z3,z863,z5,z6])]],
   [[(0,[z1,z2,z3,z4,z864,z6]),(0,[z1,z865,z2,z3,z4,z5]),(0,[z1,z2,z3,z341,z30,z6]),(0,[z866,z2,z3,z4,z5,z6])],[(0,[z1,z132,z258,z2,z3,z6]),(0,[z1,z72,z2,z3,z80,z6]),(0,[z1,z47,z2,z103,z5,z6]),(0,[z1,z3,z4,z30,z867,z6])],[(0,[z1,z19,z3,z4,z5,z453])],[(0,[z1,z2,z3,z840,z5,z6]),(0,[z1,z121,z3,z44,z5,z263]),(0,[z1,z381,z2,z3,z4,z5]),(0,[z1,z2,z4,z30,z139,z6])],[(0,[z1,z2,z3,z4,z868,z6]),(0,[z1,z84,z3,z4,z242,z6]),(0,[z1,z2,z3,z4,z869,z6]),(0,[z1,z2,z3,z236,z15,z6]),(0,[z1,z870,z3,z4,z5,z6])],[(0,[z1,z871,z2,z3,z5,z6]),(0,[z1,z84,z3,z4,z30,z6]),(0,[z1,z872,z3,z4,z5,z6]),(1,[z2,z3,z4,z873,z6]),(0,[z1,z2,z3,z4,z874,z6]),(0,[z1,z2,z368,z4,z15,z6]),(0,[z1,z443,z3,z4,z6,z257])],[(0,[z1,z875,z2,z3,z4,z6]),(0,[z1,z2,z3,z876,z5,z6]),(0,[z1,z2,z3,z4,z15,z130]),(0,[z1,z2,z3,z154,z15,z6]),(0,[z1,z2,z4,z15,z200,z6]),(0,[z1,z2,z3,z4,z877,z6]),(0,[z1,z2,z3,z4,z6,z878])],[(0,[z23,z801,z3,z4,z5,z6]),(0,[z23,z338,z24,z3,z4,z6]),(0,[z1,z2,z3,z4,z242,z11]),(0,[z100,z2,z3,z109,z101,z6]),(0,[z1,z17,z2,z476,z4,z5]),(0,[z1,z2,z3,z879,z5,z6]),(0,[z1,z2,z3,z4,z880,z6]),(0,[z1,z2,z4,z881,z15,z6]),(0,[z1,z2,z3,z4,z5,z732])]],
   [[(0,[z1,z2,z3,z4,z882,z6]),(0,[z1,z2,z3,z4,z883,z5]),(0,[z1,z2,z3,z4,z5,z884]),(0,[z36,z16,z2,z3,z4,z5]),(0,[z885,z2,z3,z4,z5,z6]),(0,[z1,z2,z289,z4,z30,z6]),(0,[z1,z2,z3,z5,z6,z886]),(0,[z1,z2,z4,z378,z15,z6]),(0,[z230,z1,z72,z2,z3,z6]),(0,[z1,z189,z2,z3,z5,z31])],[(0,[z1,z2,z3,z4,z887,z6]),(0,[z1,z2,z3,z4,z5,z888]),(0,[z1,z608,z2,z4,z5,z18]),(0,[z1,z2,z3,z4,z5,z220]),(0,[z1,z2,z3,z5,z566,z31]),(0,[z1,z889,z3,z4,z5,z6])],[(0,[z1,z159,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z890,z5]),(0,[z1,z2,z3,z28,z30,z6]),(0,[z1,z2,z3,z4,z891,z6]),(0,[z1,z72,z2,z71,z5,z6]),(0,[z1,z2,z3,z15,z6,z892]),(0,[z1,z893,z2,z3,z5,z6]),(0,[z1,z2,z657,z4,z30,z6]),(0,[z1,z79,z2,z223,z87,z6]),(0,[z1,z2,z3,z105,z5,z220])],[(0,[z1,z2,z3,z894,z5,z6]),(0,[z1,z2,z3,z4,z895,z6]),(0,[z1,z896,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z30,z367]),(0,[z1,z2,z223,z4,z5,z6]),(0,[z897,z2,z3,z4,z15,z6])],[(0,[z1,z225,z3,z4,z5,z6]),(0,[z1,z258,z2,z3,z15,z6]),(0,[z2,z3,z4,z5,z213,z735]),(0,[z1,z3,z4,z5,z27,z45]),(0,[z1,z46,z3,z4,z807,z6]),(0,[z1,z898,z3,z4,z5,z6])],[(0,[z1,z322,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z899,z6]),(0,[z1,z186,z2,z3,z4,z577]),(0,[z1,z47,z2,z103,z30,z6]),(0,[z2,z3,z4,z5,z6,z900])],[(0,[z1,z2,z3,z4,z5,z901]),(0,[z1,z2,z3,z4,z902,z6]),(0,[z1,z19,z3,z4,z5,z45])],[(0,[z1,z2,z3,z903,z5,z6]),(0,[z1,z2,z3,z30,z104,z6]),(0,[z1,z17,z2,z236,z5,z18]),(0,[z1,z2,z368,z4,z87,z6])]],
   [[(0,[z1,z38,z58,z4,z5,z6]),(0,[z1,z2,z3,z904,z5,z6]),(0,[z1,z2,z71,z14,z15,z6]),(0,[z1,z72,z2,z3,z15,z905]),(0,[z1,z2,z3,z4,z6,z906])],[(0,[z1,z132,z77,z2,z3,z6]),(0,[z1,z2,z3,z907,z5,z6]),(0,[z1,z2,z3,z4,z5,z908]),(0,[z1,z2,z3,z4,z5,z909]),(0,[z1,z2,z3,z4,z910,z6])],[(0,[z107,z1,z249,z2,z4,z5]),(0,[z1,z2,z3,z4,z911,z6]),(0,[z1,z2,z3,z4,z5,z912]),(0,[z1,z896,z144,z3,z4,z5]),(0,[z1,z2,z3,z4,z913,z6]),(0,[z1,z2,z4,z402,z15,z6]),(0,[z1,z2,z3,z15,z6,z89]),(0,[z1,z2,z3,z484,z5,z74]),(0,[z1,z79,z2,z3,z87,z220])],[(0,[z1,z2,z3,z4,z914,z6]),(0,[z1,z249,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z915,z6]),(0,[z1,z113,z3,z4,z315,z6]),(0,[z1,z2,z414,z4,z15,z6]),(0,[z1,z2,z3,z916,z5,z6]),(0,[z1,z72,z2,z3,z61,z6]),(0,[z1,z917,z2,z3,z4,z6]),(0,[z1,z2,z71,z14,z378,z6]),(0,[z523,z2,z3,z4,z21,z6])],[(0,[z1,z2,z3,z4,z918,z6]),(0,[z1,z113,z3,z4,z5,z319]),(0,[z1,z2,z3,z4,z919,z6]),(0,[z1,z2,z4,z15,z6,z247])],[(0,[z1,z920,z3,z4,z5,z6]),(0,[z1,z335,z2,z3,z4,z15]),(0,[z1,z2,z3,z4,z157,z487]),(0,[z1,z72,z2,z3,z297,z6]),(0,[z1,z2,z3,z4,z30,z220]),(0,[z1,z2,z3,z5,z6,z921]),(0,[z1,z2,z3,z346,z380,z6])],[(0,[z1,z2,z3,z922,z5,z6]),(0,[z1,z2,z3,z4,z5,z923]),(0,[z1,z924,z2,z3,z4,z6]),(0,[z1,z2,z3,z4,z925,z6]),(0,[z1,z2,z3,z4,z926,z6]),(0,[z1,z893,z2,z3,z30,z6]),(0,[z1,z2,z3,z4,z6,z257])],[(0,[z1,z2,z3,z4,z927,z6]),(0,[z1,z2,z3,z928,z5,z6]),(0,[z1,z2,z3,z236,z5,z6]),(0,[z1,z2,z3,z4,z15,z929]),(0,[z1,z2,z223,z4,z30,z6]),(0,[z1,z2,z95,z4,z126,z125]),(0,[z1,z699,z2,z3,z5,z31])]],
   [[(0,[z1,z2,z3,z5,z930,z6]),(0,[z1,z931,z2,z3,z5,z6]),(0,[z1,z225,z3,z4,z30,z6]),(0,[z1,z19,z2,z3,z59,z5]),(0,[z1,z2,z3,z4,z5,z932]),(0,[z1,z2,z368,z4,z5,z6]),(0,[z1,z2,z933,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z130]),(0,[z100,z119,z2,z3,z101,z6]),(0,[z140,z2,z3,z4,z5,z211]),(0,[z1,z934,z2,z3,z4,z6]),(0,[z1,z2,z3,z4,z935,z6]),(0,[z1,z2,z368,z105,z5,z6])],[(0,[z1,z2,z3,z4,z5,z936]),(0,[z1,z937,z2,z3,z4,z6]),(0,[z1,z2,z3,z5,z938,z6]),(0,[z1,z119,z2,z3,z6,z31]),(0,[z1,z2,z3,z4,z939,z6]),(0,[z1,z2,z3,z131,z104,z6])],[(0,[z107,z1,z39,z4,z5,z6]),(0,[z1,z3,z4,z940,z5,z6]),(0,[z1,z941,z2,z4,z5,z6])],[(0,[z1,z2,z3,z4,z15,z6]),(0,[z1,z2,z942,z4,z5,z6]),(0,[z1,z2,z4,z421,z15,z6])],[(0,[z1,z2,z4,z5,z943,z6]),(0,[z1,z944,z3,z4,z5,z6]),(0,[z1,z47,z2,z103,z463,z6]),(0,[z1,z945,z2,z3,z15,z6])],[(0,[z1,z2,z3,z103,z5,z130]),(0,[z1,z2,z3,z28,z5,z487]),(0,[z1,z2,z14,z747,z5,z6]),(0,[z897,z2,z3,z4,z5,z6])],[(0,[z23,z249,z24,z3,z4,z5]),(0,[z1,z258,z2,z3,z5,z6]),(0,[z1,z310,z2,z3,z5,z31]),(0,[z946,z2,z3,z4,z5,z6]),(0,[z1,z2,z305,z4,z15,z6])]],
   [[(0,[z1,z947,z2,z3,z5,z6]),(0,[z1,z948,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z949]),(0,[z1,z97,z3,z5,z6,z115]),(0,[z1,z284,z2,z3,z15,z31]),(0,[z1,z2,z3,z4,z950,z6])],[(0,[z1,z2,z3,z951,z4,z6]),(0,[z1,z2,z3,z4,z278,z6]),(0,[z1,z3,z4,z5,z6,z845]),(0,[z1,z2,z3,z4,z6,z952]),(0,[z953,z2,z3,z4,z15,z6]),(0,[z1,z2,z3,z104,z15,z6]),(0,[z1,z186,z2,z3,z4,z54])],[(0,[z1,z2,z4,z954,z5,z6]),(0,[z1,z2,z3,z4,z955,z6]),(0,[z1,z956,z3,z4,z5,z6]),(0,[z1,z19,z687,z3,z4,z5]),(0,[z1,z2,z3,z4,z957,z6]),(0,[z1,z3,z719,z128,z5,z6]),(0,[z1,z2,z3,z4,z126,z6]),(0,[z1,z2,z3,z30,z6,z89])],[(0,[z23,z24,z3,z4,z15,z6]),(0,[z1,z113,z3,z4,z5,z11]),(0,[z1,z2,z3,z958,z5,z6]),(0,[z1,z2,z3,z4,z959,z6]),(0,[z1,z2,z71,z14,z5,z6]),(0,[z1,z72,z2,z3,z5,z905]),(0,[z1,z2,z3,z236,z30,z6])],[(0,[z2,z790,z49,z4,z5,z6]),(0,[z1,z2,z3,z4,z960,z6]),(0,[z473,z2,z3,z101,z5,z6]),(0,[z1,z2,z3,z4,z961,z6]),(0,[z1,z2,z3,z5,z6,z115]),(0,[z1,z2,z368,z4,z30,z6]),(0,[z1,z2,z3,z35,z65,z177])],[(0,[z1,z962,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z963]),(0,[z1,z2,z3,z4,z30,z130]),(0,[z1,z19,z3,z4,z5,z532]),(0,[z1,z2,z103,z104,z15,z6]),(0,[z1,z2,z3,z86,z6,z257])],[(0,[z1,z97,z64,z2,z3,z6]),(0,[z1,z121,z2,z3,z5,z162]),(0,[z1,z2,z30,z104,z15,z6])],[(0,[z1,z2,z3,z4,z5,z964]),(0,[z1,z965,z3,z4,z5,z6]),(0,[z1,z2,z3,z109,z4,z6]),(0,[z1,z947,z144,z3,z5,z6]),(0,[z1,z948,z144,z3,z4,z5]),(0,[z1,z2,z3,z966,z5,z6]),(0,[z1,z2,z967,z3,z4,z5]),(0,[z1,z968,z2,z3,z4,z30])]],
   [[(0,[z1,z2,z3,z86,z5,z130]),(0,[z969,z1,z2,z3,z4,z5]),(0,[z1,z97,z2,z3,z5,z162]),(0,[z1,z2,z71,z747,z5,z6]),(0,[z1,z2,z3,z4,z881,z6]),(0,[z1,z2,z3,z4,z888,z15]),(0,[z1,z79,z2,z3,z6,z257])],[(0,[z1,z258,z19,z3,z5,z6]),(0,[z112,z2,z49,z449,z5,z6]),(0,[z1,z970,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z873,z6]),(0,[z1,z2,z3,z971,z5,z6])],[(0,[z1,z972,z2,z241,z4,z6]),(0,[z1,z2,z3,z973,z5,z6]),(0,[z1,z62,z2,z3,z59,z5]),(0,[z1,z2,z3,z4,z5,z974]),(0,[z1,z79,z2,z3,z354,z6]),(0,[z1,z2,z3,z4,z5,z929]),(0,[z1,z79,z443,z3,z5,z6])],[(0,[z23,z258,z24,z3,z5,z6]),(0,[z1,z258,z2,z3,z30,z6]),(0,[z1,z79,z2,z3,z5,z130])],[(0,[z1,z77,z2,z3,z15,z6]),(0,[z1,z2,z3,z4,z5,z975]),(0,[z1,z2,z460,z4,z15,z6]),(0,[z1,z3,z4,z807,z61,z6]),(0,[z1,z2,z3,z5,z6,z976]),(0,[z1,z977,z3,z4,z15,z6]),(0,[z1,z2,z3,z4,z978,z6])],[(0,[z979,z1,z2,z3,z4,z5]),(0,[z1,z64,z121,z2,z3,z6]),(0,[z1,z46,z3,z4,z70,z61]),(0,[z1,z2,z3,z980,z5,z6]),(0,[z1,z82,z3,z4,z277,z6]),(0,[z1,z443,z3,z4,z5,z125])],[(0,[z1,z2,z3,z4,z5,z981]),(0,[z1,z2,z3,z4,z5,z982]),(0,[z1,z62,z3,z5,z27,z115]),(0,[z1,z3,z5,z6,z369,z115])],[(0,[z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z983,z6]),(0,[z355,z26,z3,z4,z5,z6]),(0,[z1,z2,z984,z4,z5,z6]),(0,[z1,z2,z3,z4,z985,z6]),(0,[z1,z2,z3,z4,z986,z6]),(0,[z1,z47,z2,z103,z5,z272]),(0,[z1,z2,z71,z14,z30,z6]),(0,[z1,z2,z987,z4,z5,z6])]],
   [[(0,[z1,z2,z3,z988,z5,z6]),(0,[z1,z79,z144,z3,z4,z6]),(0,[z1,z945,z2,z3,z5,z6]),(0,[z1,z2,z3,z236,z519,z6])],[(0,[z306,z2,z3,z723,z5,z6]),(0,[z1,z144,z3,z187,z4,z6]),(0,[z1,z2,z989,z3,z4,z5]),(0,[z1,z2,z621,z4,z30,z6]),(0,[z1,z2,z13,z4,z15,z6]),(0,[z1,z2,z3,z105,z30,z74])],[(0,[z1,z79,z2,z3,z283,z6]),(0,[z1,z121,z2,z3,z5,z45]),(0,[z1,z990,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z991]),(0,[z1,z38,z96,z4,z52,z6]),(0,[z1,z2,z3,z4,z30,z964]),(0,[z1,z284,z2,z3,z5,z31])],[(0,[z1,z249,z77,z2,z3,z5]),(0,[z450,z26,z3,z4,z5,z6]),(0,[z1,z2,z3,z5,z6,z992]),(0,[z1,z201,z3,z4,z5,z74]),(0,[z953,z2,z3,z4,z5,z6]),(0,[z1,z97,z2,z3,z5,z45]),(0,[z1,z2,z3,z993,z5,z6]),(0,[z1,z2,z3,z4,z994,z6])],[(0,[z1,z2,z3,z995,z5,z6]),(0,[z1,z132,z25,z2,z3,z4]),(0,[z1,z2,z476,z4,z15,z6]),(0,[z1,z996,z3,z4,z5,z6])],[(0,[z23,z24,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z997,z6]),(0,[z1,z2,z3,z4,z873,z6]),(0,[z998,z2,z3,z4,z5,z6]),(0,[z1,z97,z3,z423,z5,z6]),(0,[z1,z2,z3,z4,z999,z6]),(0,[z1,z17,z2,z4,z5,z726])],[(0,[z107,z1,z84,z4,z5,z6]),(0,[z1,z2,z3,z233,z315,z6]),(0,[z1,z2,z3,z4,z5,z1000]),(0,[z1,z1001,z3,z4,z5,z6]),(0,[z1,z2,z704,z4,z15,z6]),(0,[z1,z2,z650,z4,z15,z6]),(0,[z1002,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z1003,z6]),(0,[z1,z121,z3,z719,z5,z6]),(0,[z1,z2,z3,z1004,z15,z6]),(0,[z1,z2,z3,z1005,z5,z6]),(0,[z1,z1006,z2,z3,z4,z6])]],
   [[(0,[z107,z1,z338,z2,z4,z6]),(0,[z1,z335,z2,z3,z1007,z5]),(0,[z306,z2,z3,z136,z5,z238]),(0,[z1,z3,z727,z4,z5,z6]),(0,[z1,z2,z3,z1008,z5,z6]),(0,[z1,z2,z3,z4,z1009,z6]),(0,[z1,z2,z3,z4,z83,z297])],[(0,[z1,z1010,z2,z3,z5,z6]),(0,[z1,z119,z2,z3,z4,z6]),(0,[z1,z97,z3,z719,z5,z6]),(0,[z1,z2,z486,z4,z15,z6])],[(0,[z1,z132,z249,z2,z3,z4]),(0,[z1,z2,z3,z4,z242,z6]),(0,[z1,z1011,z3,z4,z5,z6]),(0,[z50,z302,z2,z3,z4,z6]),(0,[z1,z2,z3,z4,z5,z1012]),(1,[z1,z727,z4,z5,z6]),(0,[z1,z17,z2,z346,z5,z18])],[(0,[z1,z2,z3,z4,z5,z1013]),(0,[z1,z2,z3,z1014,z5,z6]),(0,[z1,z2,z3,z154,z5,z1015]),(0,[z1,z1016,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z1017,z6]),(0,[z1,z2,z3,z30,z60,z6]),(0,[z1,z2,z3,z4,z5,z1018])],[(0,[z1,z2,z3,z4,z6,z1019]),(0,[z356,z26,z3,z4,z15,z6]),(0,[z1,z2,z3,z4,z1020,z6]),(0,[z1,z628,z2,z4,z15,z6])],[(0,[z1,z335,z2,z3,z988,z5]),(0,[z1,z1021,z3,z4,z5,z6]),(0,[z1,z64,z2,z3,z101,z6]),(0,[z514,z2,z3,z4,z5,z213]),(0,[z1,z727,z39,z4,z5,z6]),(0,[z1,z2,z3,z719,z5,z6]),(0,[z1,z2,z402,z104,z15,z6]),(0,[z1,z17,z2,z4,z380,z18]),(0,[z1,z2,z3,z4,z177,z732])],[(0,[z1,z1022,z2,z3,z4,z6]),(0,[z1,z2,z3,z4,z5,z1023]),(0,[z2,z3,z4,z5,z735,z6]),(0,[z1,z2,z71,z14,z467,z6]),(0,[z1,z2,z95,z4,z386,z125])],[(0,[z1,z77,z2,z3,z5,z6]),(0,[z1,z1024,z2,z241,z4,z6]),(0,[z1,z2,z3,z1025,z4,z6]),(0,[z1,z2,z3,z1026,z5,z6]),(0,[z1,z2,z3,z4,z5,z1027]),(0,[z1,z2,z4,z103,z376,z6]),(0,[z1,z2,z3,z4,z5,z1028]),(0,[z1,z2,z4,z994,z15,z6]),(0,[z1,z977,z3,z4,z5,z6]),(0,[z1,z284,z2,z3,z30,z31])]],
   [[(0,[z1,z2,z3,z4,z5,z1029]),(0,[z1,z381,z26,z3,z4,z5]),(0,[z1,z66,z144,z3,z4,z6]),(0,[z1,z46,z3,z4,z500,z6]),(0,[z572,z1,z2,z4,z15,z6]),(0,[z1,z2,z3,z4,z337,z177])],[(0,[z1,z1030,z2,z3,z4,z6]),(0,[z1,z2,z3,z1031,z5,z6]),(0,[z306,z2,z3,z136,z5,z130])],[(0,[z23,z24,z3,z4,z30,z6]),(0,[z1,z1032,z3,z4,z5,z6]),(0,[z1,z1033,z3,z4,z5,z6]),(0,[z50,z2,z3,z4,z873,z6]),(0,[z1,z742,z2,z3,z5,z6]),(0,[z1,z2,z3,z60,z53,z6]),(0,[z523,z1,z72,z2,z3,z6]),(1,[z1,z2,z3,z1034,z6])],[(0,[z1,z113,z3,z4,z15,z6]),(0,[z1,z2,z655,z4,z30,z6]),(0,[z1,z79,z2,z368,z87,z6])],[(0,[z1,z84,z3,z233,z5,z6]),(0,[z1,z2,z3,z4,z376,z6])],[(0,[z112,z2,z49,z4,z5,z319]),(0,[z1,z2,z3,z4,z1035,z6]),(0,[z1,z2,z344,z4,z15,z6]),(0,[z1,z2,z3,z4,z380,z6]),(0,[z1,z2,z3,z4,z40,z141]),(0,[z1,z2,z3,z5,z1036,z6])],[(0,[z1,z2,z241,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z1037]),(0,[z1,z2,z3,z4,z1038,z6]),(0,[z1,z46,z3,z60,z61,z6])],[(0,[z1,z2,z3,z1039,z5,z6]),(0,[z1,z2,z3,z233,z5,z11]),(0,[z36,z2,z3,z4,z15,z169]),(0,[z1,z2,z3,z4,z1040,z6]),(0,[z1,z1041,z2,z3,z15,z6])]],
   [[(0,[z1,z2,z368,z4,z402,z6])],[(0,[z2,z801,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z1042]),(0,[z1,z2,z3,z4,z1043,z6]),(0,[z1,z2,z3,z4,z386,z6]),(0,[z1,z1021,z3,z4,z30,z6]),(0,[z1,z2,z3,z5,z74,z780])],[(0,[z1,z2,z3,z1044,z5,z6]),(0,[z1,z25,z338,z2,z3,z4]),(0,[z1,z2,z3,z4,z1045,z6]),(0,[z1,z2,z3,z1004,z5,z6]),(0,[z1,z38,z96,z4,z157,z6]),(0,[z1,z2,z3,z4,z467,z6]),(0,[z1,z2,z3,z4,z15,z272]),(0,[z1,z783,z2,z3,z4,z15]),(0,[z1,z64,z3,z4,z6,z369])],[(0,[z23,z77,z24,z3,z5,z6]),(0,[z1,z77,z2,z3,z30,z6]),(0,[z1,z2,z3,z4,z1046,z6]),(0,[z1,z2,z3,z449,z315,z6]),(0,[z1,z2,z3,z4,z30,z11]),(0,[z1,z97,z442,z3,z5,z6]),(0,[z1,z1047,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z463,z6]),(0,[z1,z64,z284,z2,z3,z31])],[(0,[z1,z2,z3,z449,z5,z319]),(0,[z1,z2,z353,z3,z4,z30]),(0,[z1,z66,z417,z3,z4,z6]),(0,[z1,z19,z3,z4,z5,z620]),(0,[z1,z2,z3,z4,z6,z1048]),(0,[z1,z19,z171,z3,z4,z5])],[(0,[z1,z25,z2,z3,z4,z15]),(0,[z140,z159,z3,z4,z5,z213]),(0,[z1,z2,z3,z438,z15,z6]),(0,[z1,z3,z4,z1049,z15,z6]),(0,[z1,z2,z3,z4,z83,z177])],[(0,[z143,z2,z3,z4,z178,z6]),(0,[z1,z2,z408,z4,z30,z6]),(0,[z2,z3,z4,z873,z178,z6]),(0,[z1,z443,z3,z4,z15,z6]),(0,[z1,z2,z3,z346,z30,z6]),(0,[z1,z2,z368,z4,z177,z6])],[(0,[z356,z26,z3,z4,z5,z6]),(0,[z801,z24,z3,z4,z5,z6]),(0,[z1,z1024,z2,z3,z4,z6]),(0,[z1,z2,z688,z4,z15,z6]),(0,[z1,z2,z3,z104,z467,z6]),(0,[z1,z2,z3,z4,z15,z1050])]],
   [[(0,[z1051,z1,z2,z3,z4,z6]),(0,[z1,z2,z3,z4,z5,z1052]),(0,[z1,z552,z2,z3,z4,z54]),(0,[z1,z2,z3,z4,z6,z1053])],[(0,[z1,z2,z3,z4,z1054,z6]),(0,[z1,z1055,z3,z4,z5,z6]),(0,[z1,z1056,z2,z3,z412,z6]),(0,[z1,z2,z3,z4,z5,z1015]),(0,[z1,z1057,z159,z3,z5,z6]),(0,[z1,z2,z3,z15,z6,z115]),(0,[z1,z2,z71,z409,z5,z6]),(0,[z1,z1058,z3,z4,z15,z6])],[(0,[z1,z2,z241,z4,z30,z6]),(0,[z1,z2,z4,z5,z1059,z6]),(0,[z1,z2,z251,z4,z5,z125]),(0,[z1,z2,z3,z30,z6,z921]),(0,[z1,z2,z3,z4,z65,z141])],[(0,[z1,z2,z3,z1060,z5,z6]),(0,[z1,z1061,z3,z4,z5,z130]),(0,[z1,z38,z96,z28,z5,z6]),(0,[z1,z62,z3,z4,z5,z594]),(0,[z1,z2,z3,z86,z376,z6]),(0,[z1,z2,z3,z30,z774,z6]),(0,[z1,z2,z3,z6,z257,z89])],[(0,[z1,z2,z3,z4,z412,z6]),(0,[z1062,z2,z3,z4,z5,z6]),(0,[z1,z38,z96,z4,z5,z367]),(0,[z1063,z1,z2,z3,z4,z5]),(0,[z1,z488,z2,z4,z15,z6]),(0,[z1,z2,z95,z4,z15,z125])],[(0,[z1,z79,z381,z2,z3,z4]),(0,[z1,z2,z3,z1064,z5,z6])],[(0,[z1,z113,z3,z4,z5,z6]),(0,[z1,z1065,z2,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z1066]),(0,[z1,z2,z3,z4,z1067,z6]),(0,[z1,z1068,z3,z4,z5,z6]),(0,[z1,z1069,z2,z3,z4,z6]),(0,[z1,z3,z4,z5,z6,z369]),(0,[z1,z79,z2,z3,z376,z6]),(0,[z1,z72,z2,z30,z15,z6]),(0,[z1,z968,z2,z3,z4,z5])],[(0,[z1,z2,z3,z4,z1070,z6]),(0,[z1,z1071,z3,z4,z5,z6]),(0,[z1,z201,z3,z4,z5,z31]),(0,[z1,z17,z2,z4,z15,z18]),(0,[z1,z72,z2,z3,z15,z929])]],
   [[(0,[z1,z84,z3,z449,z5,z6]),(0,[z2,z3,z4,z5,z6,z1072]),(0,[z1,z2,z4,z5,z6,z726]),(0,[z1,z1073,z2,z3,z386,z6]),(0,[z1,z2,z368,z4,z86,z6])],[(0,[z1,z2,z3,z1007,z5,z6]),(0,[z1,z1074,z3,z4,z5,z6]),(0,[z1,z159,z3,z4,z30,z6]),(0,[z1,z47,z2,z747,z5,z6]),(0,[z1,z2,z3,z86,z467,z6]),(0,[z1,z488,z2,z104,z15,z6])],[(0,[z1,z1041,z2,z3,z5,z6]),(0,[z1,z1075,z3,z4,z5,z6]),(0,[z36,z2,z3,z4,z5,z169]),(0,[z1,z2,z3,z4,z5,z1076]),(0,[z1,z2,z3,z1077,z5,z6]),(0,[z1,z2,z4,z103,z15,z6]),(0,[z1,z2,z3,z65,z177,z89])],[(0,[z356,z26,z3,z4,z30,z6]),(0,[z1,z2,z3,z1078,z5,z6]),(0,[z1,z2,z3,z449,z5,z11]),(0,[z1,z2,z1079,z4,z5,z6]),(0,[z143,z1,z72,z2,z3,z6]),(0,[z1,z79,z2,z3,z471,z6]),(0,[z1,z3,z4,z5,z807,z6]),(0,[z1,z2,z3,z4,z1080,z6]),(0,[z1,z2,z3,z346,z519,z6]),(0,[z1,z2,z3,z5,z716,z6])],[(0,[z1,z1081,z2,z4,z5,z6]),(0,[z1,z2,z3,z154,z5,z6]),(0,[z1,z322,z2,z3,z30,z6]),(0,[z1,z79,z2,z3,z467,z6])],[(0,[z1,z1082,z2,z3,z4,z6])],[(1,[z801,z3,z4,z5,z6]),(0,[z1,z249,z3,z4,z5,z27]),(0,[z1,z113,z3,z233,z5,z6])],[(0,[z107,z1,z132,z2,z4,z6]),(0,[z1,z2,z3,z4,z5,z1083]),(0,[z140,z2,z3,z4,z15,z213]),(0,[z1,z2,z3,z4,z1084,z6]),(0,[z1,z2,z3,z1085,z5,z6]),(0,[z1,z64,z2,z3,z4,z177])]],
   [[(0,[z1,z2,z3,z4,z5,z1086]),(0,[z1,z2,z3,z4,z5,z1087]),(0,[z1,z773,z2,z3,z4,z5]),(0,[z1,z2,z3,z1088,z5,z6]),(0,[z1,z2,z505,z4,z30,z6]),(0,[z1,z2,z3,z438,z5,z6]),(0,[z1,z2,z3,z4,z5,z1089]),(0,[z1,z488,z2,z4,z881,z6])],[(0,[z1,z1090,z2,z3,z4,z5]),(0,[z1,z113,z3,z4,z242,z6]),(0,[z1,z2,z3,z1091,z5,z6]),(0,[z1,z443,z3,z4,z5,z6]),(0,[z1,z2,z71,z368,z5,z6]),(0,[z1,z2,z3,z1064,z30,z6]),(0,[z1,z2,z3,z1034,z87,z6])],[(0,[z1,z2,z3,z4,z1092,z6]),(0,[z1,z113,z3,z4,z30,z6]),(0,[z36,z1,z2,z3,z236,z5]),(0,[z1,z2,z3,z4,z5,z1050]),(0,[z1093,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z378,z6]),(0,[z1,z2,z3,z4,z1094,z6]),(0,[z2,z3,z4,z15,z841,z6]),(0,[z1,z2,z3,z4,z1095,z6])],[(0,[z123,z2,z3,z101,z5,z6]),(0,[z1,z2,z3,z4,z5,z1096]),(0,[z1,z2,z3,z4,z1097,z6]),(0,[z1,z2,z3,z1098,z5,z6]),(0,[z1,z1099,z3,z4,z15,z6])],[(0,[z143,z1,z2,z368,z4,z6]),(0,[z1,z1058,z3,z4,z5,z6])],[(0,[z1,z338,z2,z241,z4,z6]),(0,[z1,z2,z101,z103,z15,z6]),(0,[z1,z2,z3,z440,z15,z6]),(0,[z1,z372,z2,z103,z5,z6])],[(0,[z1,z1100,z3,z4,z5,z6]),(0,[z1,z1101,z2,z3,z59,z6]),(0,[z36,z2,z3,z4,z30,z169]),(0,[z1,z2,z3,z664,z5,z31]),(0,[z1,z2,z3,z4,z1102,z6]),(0,[z1,z121,z3,z44,z278,z6]),(0,[z1,z19,z3,z4,z5,z845]),(0,[z1,z2,z3,z4,z1103,z6]),(0,[z1,z443,z3,z103,z5,z6]),(0,[z1,z2,z4,z5,z881,z6]),(0,[z1,z2,z3,z4,z1034,z6])],[(0,[z1,z2,z3,z233,z15,z6]),(0,[z1,z2,z3,z4,z5,z1104]),(0,[z1,z2,z3,z4,z1105,z6]),(0,[z1,z2,z368,z4,z80,z6]),(0,[z1,z2,z3,z1106,z15,z6]),(0,[z1,z2,z3,z15,z853,z6]),(0,[z1,z72,z2,z368,z15,z6]),(0,[z1,z2,z95,z4,z5,z125])]],
   [[(0,[z1,z2,z3,z154,z30,z6]),(0,[z1,z2,z3,z1107,z5,z6]),(0,[z1,z728,z3,z4,z5,z6]),(0,[z1,z2,z1108,z4,z5,z6]),(0,[z1,z284,z3,z5,z369,z31])],[(0,[z1,z2,z3,z4,z1109,z6]),(0,[z1,z1061,z3,z4,z5,z6]),(0,[z1,z96,z727,z4,z5,z6])],[(0,[z1,z2,z1110,z4,z5,z6]),(0,[z1,z2,z3,z101,z5,z162]),(0,[z1,z2,z3,z28,z52,z6]),(0,[z1,z1111,z2,z3,z15,z6]),(0,[z1,z72,z2,z3,z5,z929]),(0,[z1,z17,z2,z4,z5,z18])],[(0,[z1,z2,z3,z5,z1112,z6]),(0,[z1,z2,z3,z1113,z5,z6]),(0,[z1,z2,z3,z4,z5,z1114]),(0,[z1,z2,z3,z4,z52,z367]),(0,[z1,z552,z2,z3,z4,z110]),(0,[z1,z2,z3,z4,z30,z1083]),(0,[z1,z79,z2,z3,z192,z6]),(0,[z1,z2,z3,z5,z1034,z6])],[(0,[z1,z2,z3,z438,z30,z6]),(0,[z1,z2,z3,z4,z5,z1115]),(0,[z1,z2,z3,z4,z1116,z6]),(0,[z1,z2,z3,z5,z6,z1117]),(0,[z1,z2,z223,z4,z5,z162]),(0,[z1,z186,z2,z3,z4,z162]),(0,[z1,z2,z3,z5,z6,z780])],[(0,[z1,z1118,z2,z3,z5,z6]),(0,[z1,z3,z4,z5,z1049,z6]),(0,[z143,z34,z2,z3,z4,z6]),(0,[z1,z72,z2,z3,z339,z6]),(0,[z1,z443,z3,z4,z30,z6])],[(0,[z1,z2,z3,z1119,z5,z6])],[(0,[z1,z1056,z2,z3,z5,z6]),(0,[z1,z144,z3,z4,z15,z6]),(0,[z1,z1120,z3,z4,z5,z6]),(0,[z1,z201,z3,z4,z15,z6]),(0,[z1,z2,z3,z4,z5,z1121]),(0,[z1,z2,z3,z4,z5,z1122]),(0,[z1,z3,z4,z5,z845,z20])]],
   [[(0,[z1,z2,z3,z1123,z5,z6]),(0,[z100,z2,z3,z723,z5,z6]),(0,[z1,z2,z3,z1124,z5,z6]),(0,[z1,z2,z562,z4,z5,z125]),(0,[z1,z2,z207,z4,z15,z6]),(0,[z1,z62,z3,z4,z15,z27]),(0,[z1,z2,z3,z187,z1034,z6]),(0,[z1,z443,z3,z86,z5,z6])],[(0,[z1,z2,z3,z5,z6,z1125]),(0,[z1,z2,z3,z938,z412,z6]),(0,[z1,z2,z3,z14,z5,z130]),(0,[z1,z2,z3,z4,z1126,z6]),(0,[z36,z2,z3,z4,z5,z735]),(0,[z1,z38,z96,z4,z15,z6])],[(0,[z107,z1,z2,z4,z15,z6]),(0,[z1,z2,z3,z1127,z5,z6]),(0,[z112,z2,z790,z4,z5,z6]),(0,[z1,z2,z3,z4,z1128,z6]),(0,[z140,z2,z3,z4,z5,z213]),(0,[z1,z2,z3,z4,z376,z272]),(0,[z1,z2,z3,z4,z5,z1129]),(0,[z1,z2,z3,z1130,z15,z6]),(0,[z1,z2,z3,z4,z5,z1131])],[(0,[z1,z335,z2,z3,z4,z30]),(0,[z1,z2,z95,z4,z30,z125])],[(0,[z1,z19,z249,z3,z4,z5]),(0,[z1,z2,z3,z5,z6,z1132]),(0,[z1,z2,z3,z5,z6,z1133]),(0,[z1,z1101,z2,z3,z4,z6]),(0,[z1,z2,z3,z4,z5,z1134])],[(0,[z1,z2,z4,z1135,z5,z6]),(0,[z1,z2,z3,z187,z440,z6]),(0,[z1,z2,z3,z5,z6,z1136]),(0,[z1,z2,z3,z86,z1034,z6])],[(0,[z1,z2,z3,z4,z1137,z6]),(0,[z1,z2,z4,z5,z6,z1138]),(0,[z1,z2,z3,z4,z5,z1139]),(0,[z1,z2,z3,z4,z1140,z6]),(0,[z475,z2,z3,z136,z5,z6]),(0,[z1,z1057,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z1141,z6]),(0,[z1,z381,z2,z3,z4,z15]),(0,[z1,z2,z3,z4,z376,z98]),(0,[z1,z47,z2,z103,z5,z98]),(0,[z1,z443,z3,z14,z5,z6]),(0,[z1,z1099,z3,z4,z5,z6]),(0,[z1,z17,z2,z4,z30,z18]),(0,[z1,z2,z3,z4,z65,z177])],[(0,[z1,z2,z3,z4,z5,z1142]),(1,[z1,z3,z4,z5,z845])]],
   [[(0,[z1,z2,z3,z4,z1143,z6]),(0,[z1,z2,z3,z4,z1144,z6]),(0,[z1,z2,z3,z440,z5,z6]),(0,[z1,z62,z3,z4,z5,z845]),(0,[z1,z79,z2,z3,z1034,z6]),(0,[z1,z2,z3,z4,z1145,z6])],[(0,[z100,z2,z3,z101,z15,z6]),(0,[z1,z3,z44,z5,z6,z115]),(0,[z1,z2,z368,z4,z61,z6]),(0,[z1,z2,z3,z4,z463,z272]),(0,[z1,z1146,z2,z3,z4,z6]),(1,[z1,z2,z4,z881,z6]),(0,[z1,z2,z368,z4,z5,z162]),(0,[z1,z2,z3,z187,z86,z6])],[(0,[z1,z2,z3,z4,z1147,z6]),(0,[z1,z2,z3,z233,z5,z6]),(0,[z112,z444,z2,z4,z5,z6]),(0,[z1,z2,z3,z1106,z5,z6]),(0,[z1,z1148,z3,z4,z5,z6]),(0,[z1,z1149,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z1150,z6]),(0,[z1,z2,z71,z104,z15,z6]),(0,[z1,z72,z2,z368,z5,z6]),(0,[z1,z3,z4,z5,z6,z830])],[(0,[z1,z2,z3,z449,z15,z6]),(0,[z1,z2,z353,z3,z4,z5]),(0,[z1,z2,z1151,z4,z5,z6]),(0,[z1,z79,z2,z3,z87,z6])],[(0,[z1,z64,z2,z3,z136,z6]),(0,[z1,z2,z184,z4,z15,z6]),(0,[z1,z46,z322,z3,z61,z6]),(0,[z1,z2,z3,z5,z70,z60]),(0,[z1,z19,z2,z3,z5,z115]),(0,[z1,z2,z3,z1152,z5,z6])],[(0,[z107,z1,z258,z2,z5,z6]),(0,[z1,z972,z2,z3,z4,z6]),(0,[z1,z258,z25,z2,z3,z5]),(0,[z1,z2,z4,z30,z295,z6]),(0,[z1,z1111,z2,z3,z5,z6]),(0,[z1,z2,z3,z1153,z15,z6]),(0,[z2,z3,z4,z15,z6,z900]),(0,[z1,z2,z3,z4,z15,z162]),(0,[z1,z2,z3,z4,z1154,z6])],[(0,[z1,z2,z3,z4,z30,z6]),(0,[z1,z2,z3,z4,z1155,z6]),(0,[z140,z2,z3,z4,z30,z213]),(0,[z1,z2,z3,z4,z30,z1129]),(0,[z1,z3,z4,z6,z369,z257])],[(0,[z1,z2,z3,z4,z1156,z6]),(0,[z112,z335,z2,z49,z4,z5]),(0,[z1,z2,z3,z109,z86,z6]),(0,[z1,z2,z3,z4,z5,z1157]),(0,[z1,z2,z3,z1158,z5,z6]),(0,[z1,z2,z3,z4,z15,z487]),(0,[z1,z72,z2,z3,z277,z6])]],
   [[(0,[z205,z2,z3,z4,z51,z6]),(0,[z1,z2,z3,z438,z5,z487]),(0,[z1,z2,z3,z4,z1159,z6]),(0,[z1,z2,z3,z1160,z4,z6])],[(0,[z1,z2,z3,z5,z1161,z6]),(0,[z1,z1162,z2,z3,z4,z6]),(0,[z1,z2,z3,z1163,z5,z6]),(0,[z1,z3,z4,z5,z867,z6]),(0,[z1,z2,z4,z15,z192,z6]),(0,[z1,z1073,z2,z3,z5,z6])],[(0,[z1,z201,z3,z4,z5,z6]),(0,[z1,z144,z3,z4,z5,z6]),(0,[z1,z258,z249,z2,z3,z5]),(0,[z1,z1164,z2,z3,z5,z6]),(0,[z140,z201,z3,z4,z5,z213]),(0,[z1,z2,z3,z1165,z5,z6]),(0,[z1,z2,z3,z709,z15,z6])],[(0,[z1,z249,z338,z2,z3,z4]),(0,[z1,z2,z3,z4,z1166,z6]),(0,[z1,z2,z3,z5,z6,z1167]),(0,[z1,z381,z2,z3,z5,z60]),(0,[z1,z62,z3,z4,z5,z27]),(0,[z1,z88,z2,z4,z15,z6]),(0,[z1,z17,z2,z4,z519,z18])],[(0,[z1,z2,z3,z440,z30,z6]),(0,[z1,z38,z96,z4,z5,z6]),(0,[z1,z72,z2,z3,z376,z6]),(0,[z1,z1168,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z1169]),(0,[z107,z1,z2,z4,z5,z6]),(0,[z1,z2,z3,z4,z1170,z6]),(0,[z1,z2,z3,z233,z242,z6]),(0,[z1,z2,z3,z1130,z5,z6]),(0,[z1,z2,z3,z236,z5,z18])],[(0,[z1,z2,z3,z1171,z5,z6]),(0,[z1,z249,z2,z3,z4,z15]),(0,[z1,z2,z3,z233,z30,z6]),(0,[z1,z1172,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z1173,z6]),(0,[z1,z2,z3,z4,z5,z1174]),(0,[z1,z2,z3,z1175,z5,z6]),(0,[z1,z79,z2,z71,z15,z6]),(0,[z1,z64,z443,z3,z4,z6])],[(0,[z1,z25,z2,z241,z4,z5]),(0,[z112,z2,z49,z4,z315,z6]),(0,[z1,z97,z320,z3,z5,z6]),(0,[z306,z2,z3,z136,z15,z6])]],
   [[(0,[z1,z608,z2,z4,z15,z6]),(0,[z1,z2,z3,z1176,z5,z6])],[(0,[z1,z2,z3,z4,z1177,z6]),(0,[z1,z2,z3,z4,z1178,z6]),(0,[z1,z2,z3,z4,z1179,z6]),(0,[z1,z2,z3,z4,z15,z45])],[(0,[z1,z2,z3,z4,z5,z1180]),(0,[z1,z2,z3,z4,z1181,z6]),(0,[z1,z1182,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z1183,z6]),(0,[z1,z2,z275,z103,z5,z6])],[(0,[z2,z3,z4,z5,z735,z169]),(0,[z1,z2,z3,z4,z1184,z6]),(0,[z1,z1185,z2,z3,z4,z6]),(0,[z1,z2,z3,z4,z519,z6]),(0,[z1,z2,z4,z673,z15,z6]),(0,[z1,z1186,z2,z3,z4,z5])],[(0,[z100,z2,z3,z101,z5,z6]),(0,[z1,z381,z2,z3,z187,z4])],[(0,[z1,z121,z2,z368,z5,z6]),(0,[z1,z2,z3,z4,z1187,z6]),(0,[z1,z2,z71,z4,z994,z6]),(0,[z1,z2,z3,z4,z15,z905])],[(0,[z1,z2,z3,z449,z5,z6]),(0,[z1,z144,z3,z4,z30,z6]),(0,[z1,z201,z3,z4,z30,z6]),(0,[z1,z2,z3,z4,z1188,z6]),(0,[z1,z62,z2,z3,z5,z115]),(0,[z1,z788,z2,z3,z4,z6]),(0,[z1,z607,z2,z3,z5,z31])],[(0,[z1,z801,z3,z4,z5,z6]),(0,[z1,z1189,z2,z3,z4,z5]),(0,[z2,z3,z136,z723,z5,z6]),(0,[z1,z97,z2,z368,z5,z6]),(0,[z1,z62,z3,z4,z30,z27]),(0,[z1,z2,z3,z5,z104,z6]),(0,[z1,z2,z3,z4,z1190,z6]),(0,[z1,z2,z163,z4,z15,z6]),(0,[z1,z79,z2,z3,z177,z31]),(0,[z1,z2,z3,z35,z5,z74])]],
   [[(0,[z1,z2,z4,z5,z6,z1191]),(0,[z1,z2,z3,z1153,z5,z6]),(0,[z1,z2,z3,z4,z5,z1192]),(0,[z1,z2,z85,z4,z881,z6]),(0,[z1,z2,z3,z4,z5,z162])],[(0,[z107,z1,z2,z4,z30,z6]),(0,[z1,z2,z3,z4,z15,z98])],[(0,[z1,z2,z3,z1193,z5,z6]),(0,[z112,z2,z49,z4,z242,z6]),(0,[z1,z2,z3,z341,z5,z238]),(0,[z2,z3,z4,z51,z873,z6]),(0,[z1,z2,z3,z4,z5,z487]),(0,[z1,z3,z44,z719,z5,z6]),(0,[z1,z64,z62,z2,z3,z4]),(0,[z1,z47,z2,z368,z5,z6]),(0,[z1,z2,z4,z690,z15,z6])],[(0,[z1,z2,z3,z4,z5,z1194]),(0,[z1,z2,z1195,z4,z5,z6]),(0,[z1,z2,z4,z362,z15,z6]),(0,[z1,z2,z3,z4,z1196,z6])],[(0,[z112,z84,z49,z4,z5,z6]),(0,[z1,z2,z3,z187,z104,z6])],[(0,[z1,z132,z66,z3,z4,z6]),(0,[z1,z2,z3,z1197,z5,z6]),(0,[z1,z1198,z2,z3,z4,z5]),(0,[z1,z322,z381,z2,z3,z5]),(0,[z1,z1199,z2,z3,z5,z6])],[(0,[z1,z2,z3,z1200,z5,z6]),(0,[z1,z2,z3,z4,z1201,z6]),(0,[z1,z2,z3,z4,z5,z1202]),(0,[z1,z2,z3,z105,z5,z686]),(0,[z1,z62,z3,z4,z5,z138])],[(0,[z112,z2,z49,z4,z5,z11]),(0,[z1,z2,z3,z4,z5,z1203]),(0,[z1,z124,z2,z3,z5,z31]),(0,[z1,z2,z4,z30,z15,z6]),(0,[z1,z2,z3,z603,z402,z6]),(0,[z1,z477,z2,z3,z5,z31])]],
   [[(0,[z107,z1,z2,z4,z1170,z6]),(0,[z26,z801,z3,z4,z5,z6]),(0,[z100,z2,z3,z101,z30,z6]),(0,[z1,z2,z3,z4,z732,z54])],[(0,[z269,z24,z3,z4,z5,z6]),(0,[z1,z2,z3,z449,z242,z6]),(0,[z1,z2,z3,z4,z1204,z6]),(0,[z1,z1205,z2,z3,z4,z6]),(0,[z1,z2,z3,z15,z6,z1117])],[(0,[z1,z2,z3,z4,z1206,z6]),(0,[z306,z2,z3,z136,z5,z6]),(0,[z1,z2,z3,z5,z6,z1207]),(0,[z1,z2,z3,z674,z5,z74]),(0,[z1,z2,z4,z15,z6,z564]),(0,[z1,z2,z3,z5,z6,z892])],[(0,[z112,z2,z353,z49,z4,z5]),(0,[z93,z2,z3,z4,z5,z169]),(0,[z1,z411,z2,z4,z15,z6])],[(0,[z1,z1208,z3,z4,z5,z6]),(0,[z1,z3,z4,z5,z6,z1209]),(0,[z1,z2,z3,z4,z5,z45]),(0,[z1,z79,z2,z3,z104,z6]),(0,[z1,z2,z3,z4,z30,z162])],[(0,[z1,z132,z2,z241,z4,z6]),(0,[z1,z2,z422,z4,z15,z6]),(0,[z143,z2,z3,z4,z678,z6]),(0,[z1,z2,z71,z4,z376,z6]),(0,[z1,z2,z3,z4,z6,z1210])],[(0,[z1,z2,z1211,z4,z5,z6]),(0,[z1212,z2,z3,z4,z5,z6]),(0,[z37,z1,z39,z4,z15,z6]),(0,[z1,z2,z3,z4,z30,z487]),(0,[z1,z2,z4,z5,z125,z726])],[(0,[z1,z2,z3,z4,z5,z1213]),(0,[z1,z2,z790,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z1214]),(0,[z1,z3,z4,z5,z1209,z130]),(0,[z1,z1215,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z1216]),(0,[z1,z72,z2,z3,z15,z6]),(0,[z1,z1217,z2,z3,z4,z6])]],
   [[(0,[z654,z24,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z1218,z6]),(0,[z1,z2,z4,z30,z389,z6]),(0,[z1,z2,z3,z4,z6,z764]),(0,[z1,z2,z3,z4,z5,z272]),(0,[z1,z2,z3,z4,z5,z905])],[(0,[z143,z144,z3,z4,z178,z6]),(0,[z1,z2,z1219,z4,z5,z6])],[(0,[z1,z1220,z2,z4,z5,z6]),(0,[z1,z2,z3,z1221,z4,z6]),(0,[z1,z2,z3,z4,z5,z1222]),(0,[z1,z335,z2,z3,z4,z5]),(0,[z1,z2,z704,z14,z5,z6]),(0,[z1,z2,z1223,z4,z5,z6]),(0,[z1,z2,z223,z4,z5,z220]),(0,[z1,z2,z3,z5,z6,z89])],[(0,[z1,z1224,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z6,z1225]),(0,[z1,z2,z3,z4,z1226,z6]),(0,[z1,z2,z3,z4,z1227,z6]),(0,[z1,z2,z85,z4,z30,z6]),(0,[z1,z2,z4,z30,z881,z6]),(0,[z1,z2,z368,z5,z6,z31])],[(0,[z1,z2,z3,z4,z1228,z6]),(0,[z1,z46,z144,z3,z4,z6]),(0,[z1,z121,z3,z44,z15,z6]),(0,[z1,z2,z3,z30,z6,z115]),(0,[z1,z2,z3,z4,z5,z98])],[(0,[z1,z1229,z2,z3,z4,z6]),(0,[z1,z667,z2,z103,z5,z6]),(0,[z1,z1230,z2,z3,z4,z6]),(0,[z1,z2,z3,z4,z1231,z6]),(1,[z2,z3,z4,z5,z735]),(0,[z1,z121,z3,z681,z5,z6]),(0,[z1,z2,z3,z103,z5,z272])],[(0,[z1,z2,z3,z4,z6,z1232]),(0,[z306,z2,z3,z136,z30,z6]),(0,[z1,z2,z3,z341,z5,z74]),(0,[z1,z2,z3,z4,z1233,z6]),(0,[z1,z2,z3,z4,z1234,z6])],[(0,[z1,z2,z3,z1235,z5,z6]),(0,[z1,z2,z3,z4,z1236,z6]),(0,[z1,z2,z92,z4,z15,z6]),(0,[z1,z2,z1237,z4,z5,z6]),(0,[z1,z3,z4,z5,z27,z845]),(0,[z1,z2,z3,z472,z15,z6]),(0,[z1,z2,z4,z81,z15,z6]),(0,[z1,z2,z3,z1238,z5,z6]),(0,[z1,z2,z3,z603,z86,z6]),(0,[z1,z2,z3,z187,z6,z89])]],
   [[(0,[z1,z2,z3,z4,z1239,z6]),(0,[z1,z258,z338,z2,z3,z6]),(0,[z1,z2,z3,z1240,z5,z6]),(0,[z36,z2,z3,z59,z5,z169]),(0,[z1,z2,z3,z966,z148,z6]),(0,[z1,z2,z3,z4,z30,z45])],[(0,[z107,z1,z38,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z1241]),(0,[z36,z1,z443,z3,z4,z5]),(0,[z1,z1242,z2,z3,z5,z6]),(0,[z1,z72,z2,z3,z87,z6]),(0,[z1,z2,z3,z4,z1243,z6])],[(0,[z1,z2,z3,z4,z315,z319]),(0,[z1,z2,z3,z4,z1244,z6])],[(0,[z1,z25,z2,z3,z4,z30]),(0,[z1,z249,z159,z3,z4,z5]),(0,[z1,z2,z3,z1245,z5,z6]),(0,[z1,z2,z3,z4,z15,z263])],[(0,[z1,z2,z3,z1246,z5,z6]),(0,[z1,z2,z3,z4,z1247,z6]),(0,[z1,z2,z3,z4,z5,z1248]),(0,[z1,z861,z3,z4,z5,z6]),(0,[z1,z1249,z2,z3,z4,z5]),(0,[z1,z1250,z2,z3,z4,z6]),(0,[z1,z2,z3,z4,z30,z272]),(0,[z1,z2,z3,z4,z5,z726]),(0,[z1,z2,z3,z1251,z5,z6])],[(0,[z1,z132,z2,z3,z4,z6]),(0,[z1,z2,z3,z59,z15,z6])],[(0,[z112,z113,z49,z4,z5,z6]),(0,[z1,z2,z3,z4,z1252,z6]),(0,[z1,z79,z2,z3,z658,z6]),(0,[z143,z2,z3,z4,z873,z6]),(0,[z1,z2,z3,z4,z5,z1253]),(0,[z1,z2,z3,z4,z1254,z6]),(0,[z1,z2,z3,z4,z6,z1255])],[(0,[z1,z2,z3,z86,z5,z272]),(0,[z1,z79,z2,z3,z6,z89])]]]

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
theorem pb0 : chunkB SB 1 ((bkA.flatten.flatten.drop 0).take 525) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb1 : chunkB SB 1 ((bkA.flatten.flatten.drop 525).take 516) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb2 : chunkB SB 1 ((bkA.flatten.flatten.drop 1041).take 237) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pbend : ((bkA.flatten.flatten.drop 1278)).isEmpty = true := by
  decide +kernel

theorem windowsB : windowsG (chunkB SB 1) bkA.flatten.flatten 0 [525, 516, 237] = true :=
  windowsG_cons pb0 (windowsG_cons pb1 (windowsG_cons pb2 (windowsG_nil pbend)))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc0 : chunkOK 5 ((bkB.flatten.drop 0).take 100).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc1 : chunkOK 5 ((bkB.flatten.drop 100).take 92).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc2 : chunkOK 5 ((bkB.flatten.drop 192).take 64).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pcend : ((bkB.flatten.drop 256)).isEmpty = true := by
  decide +kernel

theorem windowsC : windowsF 5 bkB.flatten 0 [100, 92, 64] = true :=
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

end PEqualNP.Outside.L_meta_88515

theorem PEqualNP.Outside.L_meta_88515 :
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4008241896 * 2 ^ 32 + 4007698592) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4008241896 * 2 ^ 32 + 4007698592) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_88515.solve