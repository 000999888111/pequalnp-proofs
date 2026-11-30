import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_88545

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
  Nat.testBit (4008372960 * 2 ^ 32 + 4006144512) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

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
  [(0x800056170c870e15#64 ++ 0xfd44fe7f1d8f1e3f#64 : BitVec 128),
   (0x011930b3603176cc#64 ++ 0x7fbb31b3e273ffcc#64 : BitVec 128),
   (0x02c2c141b783a370#64 ++ 0x5ec3c1c3ff83e3f0#64 : BitVec 128),
   (0x04ec01e8035801aa#64 ++ 0xeffc01fc03fc03ff#64 : BitVec 128),
   (0x10f7ea0003eed800#64 ++ 0x77fffe0003fffc00#64 : BitVec 128),
   (0x08ffbdfed8000000#64 ++ 0x78fffffffc000000#64 : BitVec 128)]

def witness : Circuit :=
  ⟨[⟨.or, [0, 2]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [7, 5]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [1, 9]⟩, ⟨.or, [0, 10]⟩, ⟨.and, [6, 9]⟩, ⟨.and, [12, 8]⟩, ⟨.or, [13, 3]⟩, ⟨.and, [11, 14]⟩], 15⟩

def mkw (a b : BitVec 64) : W := a ++ b

def z0 : W := mkw 0x0011200000205000 0x77bb30000273fc00

def z1 : W := mkw 0x011930b3603176cc 0x7fbb31b3e273ffcc

def z2 : W := mkw 0x02c2c141b783a370 0x5ec3c1c3ff83e3f0

def z3 : W := mkw 0x04ec01e8035801aa 0xeffc01fc03fc03ff

def z4 : W := mkw 0x08ffbdfed8000000 0x78fffffffc000000

def z5 : W := mkw 0x10f7ea0003eed800 0x77fffe0003fffc00

def z6 : W := mkw 0x800056170c870e15 0xfd44fe7f1d8f1e3f

def z7 : W := mkw 0x080815fed8000000 0x080001fffc000000

def z8 : W := mkw 0x8100420124b77edd 0x8700000003ffffff

def z9 : W := mkw 0x0202c001b483a250 0x1003c003fc03e000

def z10 : W := mkw 0x82c2d757bf87af75 0xffc7ffffff8fffff

def z11 : W := mkw 0x0000000000000000 0xed44007c018c023f

def z12 : W := mkw 0x011930b3603176cc 0xffff31ffe3ffffff

def z13 : W := mkw 0x04ffa9e8035801aa 0xfffffffc03fc03ff

def z14 : W := mkw 0x82c2d7579f878f35 0xfd44fe7f1d8f1e3f

def z15 : W := mkw 0x0000101300010604 0x7d00303300031e0c

def z16 : W := mkw 0x811976b76cb77edd 0xffffffffffffffff

def z17 : W := mkw 0x03dba1e0f330f1e8 0x02bb0180e270e1c0

def z18 : W := mkw 0x08ffbdfed8100088 0x7ffffffffe7003cc

def z19 : W := mkw 0x800856b70c970e9d 0xfffcffff1fff1fff

def z20 : W := mkw 0x001930b240000000 0x78bb31b3e0000000

def z21 : W := mkw 0x0813bc16d8000000 0x1003fe03fc000000

def z22 : W := mkw 0x0000420000860800 0x7544fe00018f1c00

def z23 : W := mkw 0x010810b3601126cc 0x080001b3e00003cc

def z24 : W := mkw 0x0011620000a65800 0x77fffe0003fffc00

def z25 : W := mkw 0x10356a0003eed800 0x273c3e0003fffc00

def z26 : W := mkw 0x040801e8001001aa 0x880001fc000003ff

def z27 : W := mkw 0x1013ea0000a6d800 0x1003fe000003fc00

def z28 : W := mkw 0x800056170c870e15 0x1000fe031c031c00

def z29 : W := mkw 0x90f7fe170fefde15 0xfffffe7f1ffffe3f

def z30 : W := mkw 0x03dbf1f3f7b3f7fc 0x7ffbf1f3fff3fffc

def z31 : W := mkw 0x0000141608000000 0x20043e3c00000000

def z32 : W := mkw 0x011930b3603176cc 0x273830300273ffcc

def z33 : W := mkw 0x02c28140b300a160 0x02830180e200e1c0

def z34 : W := mkw 0x8000161608040c05 0xa1043e3c000c1c0f

def z35 : W := mkw 0x02c28140b300a160 0x5ac3c1c3fe00e1c0

def z36 : W := mkw 0x080815fed8000000 0x7844fffffc000000

def z37 : W := mkw 0x0000000120012240 0x5e830183e203e3c0

def z38 : W := mkw 0x8000420004860811 0x80000000018c0033

def z39 : W := mkw 0x01000001203176cc 0x070000000273ffcc

def z40 : W := mkw 0x8000420104870e15 0x85000000018f1e3f

def z41 : W := mkw 0x0000000000000000 0x7500300000031c00

def z42 : W := mkw 0x0cffbdfedb5801aa 0xfffffffffffc03ff

def z43 : W := mkw 0x8813fe17dc870e15 0xfd47fe7ffd8f1e3f

def z44 : W := mkw 0x09ffbdfff83176cc 0x7ffffffffe73ffcc

def z45 : W := mkw 0x82c2c745bf87ab71 0xdec7cfcfff8fe3f3

def z46 : W := mkw 0x053d30bb607976ce 0xffbf31bfe27fffcf

def z47 : W := mkw 0x031931f3f43177fc 0x7fbb31f3fe73fffc

def z48 : W := mkw 0x08001416d8000000 0x00000003fc000000

def z49 : W := mkw 0x02c28140b300a160 0x4ec301c0e380e3f0

def z50 : W := mkw 0x001920a040000000 0x00bb0180e0000000

def z51 : W := mkw 0x0ce68d4c9b480122 0x8044ce4c1d8c0033

def z52 : W := mkw 0x111972b363fffecc 0x7fbb31b3e3ffffcc

def z53 : W := mkw 0x000800a000100088 0x6fb801b0027003cc

def z54 : W := mkw 0x00c2814090000000 0x58c3c1c3fc000000

def z55 : W := mkw 0x1000420003eed800 0x0700000003fffc00

def z56 : W := mkw 0x02dbf1f3f783a370 0x7efbf1f3ff83e3f0

def z57 : W := mkw 0x01000001201126cc 0x00000000000003cc

def z58 : W := mkw 0x00ec01e800000000 0x68fc01fc00000000

def z59 : W := mkw 0x800014170c010615 0xed44007f1d8c023f

def z60 : W := mkw 0x04e4014803480122 0xcec401cc038c03f3

def z61 : W := mkw 0x011930b3603176cc 0x12bb3183e273fdc0

def z62 : W := mkw 0x0000141608000000 0x7844fe7f1c000000

def z63 : W := mkw 0x18fffffedbeed800 0x7ffffffffffffc00

def z64 : W := mkw 0x011920a1603176cc 0x07bb0180e273ffcc

def z65 : W := mkw 0x0000000000000000 0x8044004c018c0033

def z66 : W := mkw 0x80c2d6170f878e15 0xffc7fe7f1f8ffe3f

def z67 : W := mkw 0x0000141608000000 0xfd44fe7f1d8c023f

def z68 : W := mkw 0x810814b76c1126dd 0x880001fffc0003ff

def z69 : W := mkw 0x00f7a80000000000 0x70fffe0000000000

def z70 : W := mkw 0x011930b24030548c 0x77bb30300273fc0c

def z71 : W := mkw 0x00e4000003480000 0x67fc000003fc0000

def z72 : W := mkw 0x05fd31fb637977ee 0xffff31ffe3ffffff

def z73 : W := mkw 0x12f7eb41b7effb70 0x7fffffc3fffffff0

def z74 : W := mkw 0x08113c1648000000 0x00003e0000000000

def z75 : W := mkw 0x82c2c341b787af75 0xdfc3c1c3ff8fffff

def z76 : W := mkw 0x02c28141b701a370 0x0a8301c3fe00e3f0

def z77 : W := mkw 0x15fffbfb63ffffee 0xffffffffe3ffffff

def z78 : W := mkw 0x0111301360217644 0x10033003e003fc00

def z79 : W := mkw 0x800046040c860811 0x8044ce4c1d8c0033

def z80 : W := mkw 0x10f7a8000368d000 0x77bb30000273fc00

def z81 : W := mkw 0x8000161608040c05 0xed443e7c018c1e3f

def z82 : W := mkw 0x800054170c830615 0xdc40c07f1d83023f

def z83 : W := mkw 0x00c0414107830330 0x5ec0c1c31f8303f0

def z84 : W := mkw 0x10f7a8000368d000 0x72fffe000270e000

def z85 : W := mkw 0x02c2c14097828130 0x0040c0401d800030

def z86 : W := mkw 0x801976b74c870e15 0xfdfffffffd8f1e3f

def z87 : W := mkw 0x840815ff0c1107bf 0x880001ff1c0003ff

def z88 : W := mkw 0x19fffffffbfffecc 0x7fffffffffffffcc

def z89 : W := mkw 0x02c2d153b783a774 0x7fc3f1f3ff83fffc

def z90 : W := mkw 0x06ec01e9b75923fa 0xeffc01fffffc03ff

def z91 : W := mkw 0x04ec01e8035801aa 0x87b8018003fc03ff

def z92 : W := mkw 0x800046040c860811 0x0000ce001c000000

def z93 : W := mkw 0x800046050c870e15 0x8544ce4c1d8f1e3f

def z94 : W := mkw 0x000800a000100088 0xeffc01fc03fc03ff

def z95 : W := mkw 0x0000000000000000 0x65440000018c0000

def z96 : W := mkw 0x14ffebe803fed9aa 0xfffffffc03ffffff

def z97 : W := mkw 0x1813fe16d8a6d800 0x1003fe03fc03fc00

def z98 : W := mkw 0x12f7eb4097eed930 0x77fffe401ffffc30

def z99 : W := mkw 0x00c0014123012360 0x5ec301c3e383e3f0

def z100 : W := mkw 0x82001557bc012775 0x880001fffc0003ff

def z101 : W := mkw 0x08fffdffdc830210 0x7cfffffffd830230

def z102 : W := mkw 0x08e68d4c98000000 0x0044ce4c1c000000

def z103 : W := mkw 0x811936b648345c8d 0xa13c3e3c007c1c0f

def z104 : W := mkw 0x0000400104830210 0x1000c0031c030000

def z105 : W := mkw 0x011930b24030548c 0x2138303000701c0c

def z106 : W := mkw 0x00c28141b0012240 0x5ec3c1c3fe03e3c0

def z107 : W := mkw 0x0000000000205000 0x070000000273fc00

def z108 : W := mkw 0x00c0014003000120 0x4ec001c0038003f0

def z109 : W := mkw 0x10112a0000245800 0x00003e0000001c00

def z110 : W := mkw 0x800056172c872e55 0xffc7ffffff8fffff

def z111 : W := mkw 0x001934b648000000 0x78fffffffc000000

def z112 : W := mkw 0x00ec15fe08000000 0x78fcffff1c000000

def z113 : W := mkw 0x8400420107df0fbf 0x8700000003ff1fff

def z114 : W := mkw 0x88ffffffdc870e15 0xfdfffffffd8f1e3f

def z115 : W := mkw 0x011920a0603070c8 0x77bb3180e273fdc0

def z116 : W := mkw 0x0000000120012240 0x10030003e003e000

def z117 : W := mkw 0x1013ea0000a6d800 0x77bbfe000273fc00

def z118 : W := mkw 0x800004040c000011 0x8000004c1c000033

def z119 : W := mkw 0x0acad5ffff83a370 0x5ec3c1ffff83e3f0

def z120 : W := mkw 0x04e4014803480122 0x8044004c018c0033

def z121 : W := mkw 0x06e6c149b7cba372 0xdec7c1cfff8fe3f3

def z122 : W := mkw 0x09ffa9e8f03070c8 0x02bb0180e270e1c0

def z123 : W := mkw 0x0000521300870e04 0x7d44fe33018f1e0c

def z124 : W := mkw 0x11fffab363fffecc 0x7fffffb3e3ffffcc

def z125 : W := mkw 0x011920a040305088 0x0038000000700000

def z126 : W := mkw 0x10352a00006c5800 0x77bf3e00027ffc00

def z127 : W := mkw 0x12e6cb4097ce8930 0x0044ce401d8c0030

def z128 : W := mkw 0x02c2c141b783a370 0x1283c183fe03e1c0

def z129 : W := mkw 0x00c2814090000000 0x0040c0401c000000

def z130 : W := mkw 0x000800a000100088 0x080001b0000003cc

def z131 : W := mkw 0x0202c001b483a250 0x5e83c183fe03e3c0

def z132 : W := mkw 0x08ffadecd8000000 0x00ffcfccfc000000

def z133 : W := mkw 0x000800a1201122c8 0x7fbb01b3e273e3cc

def z134 : W := mkw 0x0002800090000000 0x1003c003fc000000

def z135 : W := mkw 0x042c00a80058008a 0xa13c003c007c000f

def z136 : W := mkw 0x0c0815fed81001aa 0x880001fffc0003ff

def z137 : W := mkw 0x14ffebe803fed9aa 0x77ffff8003fffdc0

def z138 : W := mkw 0x0000101200000404 0x2100303000001c0c

def z139 : W := mkw 0x08e69d5e98000000 0x7844fe7f1c000000

def z140 : W := mkw 0x80c2d7579c870e15 0xfdc7fffffd8f1e3f

def z141 : W := mkw 0x10000200006c5800 0x01000000007c1c00

def z142 : W := mkw 0x04ec01e80058008a 0xe9fc01fc007c000f

def z143 : W := mkw 0x042c00a80058008a 0xed7c007c01fc023f

def z144 : W := mkw 0x900056170fefde15 0xff44fe7f1ffffe3f

def z145 : W := mkw 0x04ec15fe0b5801aa 0xfffcffff1ffc03ff

def z146 : W := mkw 0x08ffbdfedb000120 0x7effffffff8003f0

def z147 : W := mkw 0x14f7ea0003fed9aa 0xf7fffe0003ffffff

def z148 : W := mkw 0x0ad3fd57ff83a370 0x5ec3ffc3ff83e3f0

def z149 : W := mkw 0x880857ffdc870e15 0xfd44fffffd8f1e3f

def z150 : W := mkw 0x04ec01e8001001aa 0xe8fc01fc000003ff

def z151 : W := mkw 0x06eec1e9b7dba3fa 0xffffc1ffffffe3ff

def z152 : W := mkw 0x0affbdfefb00a160 0x7afffffffe00e1c0

def z153 : W := mkw 0x011920a0603070c8 0x02bb0180e270e1c0

def z154 : W := mkw 0x06ec41e927dba3fa 0xeffc01fc03ffe3ff

def z155 : W := mkw 0x0cffbdfedb5801aa 0x7afffffffe7001c0

def z156 : W := mkw 0x8000000104010615 0x800000000000023f

def z157 : W := mkw 0x800056170c870e15 0x9044fe4f1d8f1c33

def z158 : W := mkw 0x02000141b4012370 0x080001c3fc0003f0

def z159 : W := mkw 0x02c2c0012783a370 0x56c3c0000383e3f0

def z160 : W := mkw 0x02c2c341b787ab70 0x7fc7ffc3ff8ffff0

def z161 : W := mkw 0x10e6ca0003ce8800 0x0044ce00018c0000

def z162 : W := mkw 0x0000040408000000 0x0044ce4c1c000000

def z163 : W := mkw 0x12f7ea0127effb70 0x77fffe0003fffff0

def z164 : W := mkw 0x083d3cbe48000000 0x203c3e3c00000000

def z165 : W := mkw 0x083d3dfed8000000 0x283c3ffffc000000

def z166 : W := mkw 0x04000000035801aa 0x8700000003fc03ff

def z167 : W := mkw 0x0000000000000000 0x4e800180020003c0

def z168 : W := mkw 0x020040012783a370 0x060000000383e3f0

def z169 : W := mkw 0x0afffdffff83a370 0x7effffffff83e3f0

def z170 : W := mkw 0x8000420104870e15 0xed44007c018f1e3f

def z171 : W := mkw 0x04ec01e8035801aa 0x02b80180027001c0

def z172 : W := mkw 0x00c0000003000000 0x46c0000003800000

def z173 : W := mkw 0x10356a0000ee5800 0x757cfe0001ff1c00

def z174 : W := mkw 0x040801e8001001aa 0xefb801fc027003ff

def z175 : W := mkw 0x01dbf0b363b3f6cc 0x7ffbf1b3e3f3ffcc

def z176 : W := mkw 0x0000000000000000 0x8800007c0000023f

def z177 : W := mkw 0x00ec01e803480000 0x6ffc01fc03fc0000

def z178 : W := mkw 0x00c2814090000000 0x00830180e0000000

def z179 : W := mkw 0x06c2c141b7dba3fa 0xdfc3c1c3ffffe3ff

def z180 : W := mkw 0x10f7ea0003eed800 0xfffffe7c03fffe3f

def z181 : W := mkw 0x0600400127dba3fa 0x8700000003ffe3ff

def z182 : W := mkw 0x011930b3603176cc 0x180331b3e003ffcc

def z183 : W := mkw 0x08ffbdfedb480000 0x7ffffffffffc0000

def z184 : W := mkw 0x04000000001001aa 0x80000000000003ff

def z185 : W := mkw 0x00e4420003ce0800 0x77fcfe0003ff1c00

def z186 : W := mkw 0x800014170c010615 0x8800007f1c00023f

def z187 : W := mkw 0x031970b367b3f7fc 0x7fbb31b3e3f3fffc

def z188 : W := mkw 0x10352a00006c5800 0x213c3e00007c1c00

def z189 : W := mkw 0x10f7ea0123effa40 0x7fffff83e3ffffc0

def z190 : W := mkw 0x10f7eb4003eed920 0x7fffffc003fffff0

def z191 : W := mkw 0x143d2aa8007c588a 0xa13c3e3c007c1c0f

def z192 : W := mkw 0x08ffbdfed8000000 0xfdfffffffd8c023f

def z193 : W := mkw 0x0000000000000000 0x6d0000300000020c

def z194 : W := mkw 0x04e4014803480122 0xed44007c018c023f

def z195 : W := mkw 0x00c2c00003828000 0x56c3c0000383e000

def z196 : W := mkw 0x1013ea0003eed800 0x1703fe0003fffc00

def z197 : W := mkw 0x02c2c141b783a370 0xffc7c1ffff8fe3ff

def z198 : W := mkw 0x10f7a8000368d000 0x02bb00000270e000

def z199 : W := mkw 0x081bbcb6d8000000 0x78bbffb3fc000000

def z200 : W := mkw 0x820042012787af75 0x87000000038fffff

def z201 : W := mkw 0x10e4420003eed800 0x67fc000003fffc00

def z202 : W := mkw 0x02c00141b7012370 0x4ec001c3ff8003f0

def z203 : W := mkw 0x090815fff81126cc 0x080001fffc0003cc

def z204 : W := mkw 0x0111301360217644 0x5e833183e203ffc0

def z205 : W := mkw 0x011930b2603074cc 0x23bb31b0e270fdcc

def z206 : W := mkw 0x12d3eb41b7a7fb70 0x5ec3ffc3ff83fff0

def z207 : W := mkw 0x14eecbe803de89aa 0xeffccffc03fc03ff

def z208 : W := mkw 0x800056160c860c15 0xa144fe7c1d8c1c3f

def z209 : W := mkw 0x10f7ea0003eed800 0x1047fe00018ffc00

def z210 : W := mkw 0x11f7fa1363effe44 0x77fffe03e3fffc00

def z211 : W := mkw 0x0400014800000122 0x8000004c00000033

def z212 : W := mkw 0x08ffbdfed8205000 0x7ffffffffe73fc00

def z213 : W := mkw 0x02c2c14097828130 0x56c3c0401f83e030

def z214 : W := mkw 0x12f7a940b368f160 0x02bb0180e270e1c0

def z215 : W := mkw 0x84ec57ff0fdf0fbf 0xfffcffff1fff1fff

def z216 : W := mkw 0x0813bc16d8000000 0x7847fe7ffc000000

def z217 : W := mkw 0x0011301300215604 0x7fbb30330273fe0c

def z218 : W := mkw 0x042c00a8035801aa 0xa73c003c03fc03ff

def z219 : W := mkw 0x04ec01e8035801aa 0xa3bc01bc027c01cf

def z220 : W := mkw 0x18ffa9e8d368d000 0x02bb0180e270e000

def z221 : W := mkw 0x88e6cf4c9c860811 0x8044ce4c1d8c0033

def z222 : W := mkw 0x82c2d557bf83a775 0xdec3c1ffff83e3ff

def z223 : W := mkw 0x083d3cbe48000000 0x78bf3fbfe0000000

def z224 : W := mkw 0x02000141b4012370 0x5e8301c3fe03e3f0

def z225 : W := mkw 0x800056170c870e15 0x9800fe7f1c031e3f

def z226 : W := mkw 0x0000561608860800 0x7d44fe7f1d8f1c00

def z227 : W := mkw 0x0111200060207040 0x00030000e000e000

def z228 : W := mkw 0x01fd30b3637976cc 0x7fff31b3e3ffffcc

def z229 : W := mkw 0x18e6cf4c9bce8800 0x0044ce4c1d8c0000

def z230 : W := mkw 0x02c2c141b783a370 0x0640c0401f83e3f0

def z231 : W := mkw 0x02c2c141b483a250 0x58c3c1c3fc03e000

def z232 : W := mkw 0x98ffffffdfefde15 0xfffffffffffffe3f

def z233 : W := mkw 0x08ffa9e8d0000000 0x00bb0180e0000000

def z234 : W := mkw 0x12e6cb41b7cfab70 0x5ec7cfc3ff8fe3f0

def z235 : W := mkw 0x1037ea0000eed800 0x313ffe00007ffc00

def z236 : W := mkw 0x811976b76cb77edd 0x7fbbffb3fe73ffcc

def z237 : W := mkw 0x0000400104830210 0x5c40c0431d830230

def z238 : W := mkw 0x06ee81e8b358a1ea 0xefff01fce3fce3ff

def z239 : W := mkw 0x800056170c870e15 0x9500fe031d8f1e3f

def z240 : W := mkw 0x08f7bc16d8000000 0x70fffe03fc000000

def z241 : W := mkw 0x00c2c00003828000 0x0040c00001800000

def z242 : W := mkw 0x8000161608040c05 0xf944fe7f1c0c1c0f

def z243 : W := mkw 0x0011200120217240 0x7fbb3183e273ffc0

def z244 : W := mkw 0x18ffbffed86c5800 0x79fffffffc7c1c00

def z245 : W := mkw 0x14ec43e803fed9aa 0xeffc01fc03ffffff

def z246 : W := mkw 0x810056172cb77edd 0xff44fe7f1fffffff

def z247 : W := mkw 0x08ffb9fad0000000 0x78bb31b3e0000000

def z248 : W := mkw 0x14f7eb4803eed922 0xf7fffe4c03fffc33

def z249 : W := mkw 0x08ee9dfed8000000 0x0844cffffc000000

def z250 : W := mkw 0x0000400124832250 0x5ec3c1c3ff83e3f0

def z251 : W := mkw 0x0000420104870a10 0x7d44fe431d8f1e30

def z252 : W := mkw 0x8202d617bc87ae55 0x1003fe03fc03fc00

def z253 : W := mkw 0x011920a0603070c8 0x6fbb01b0e270e3cc

def z254 : W := mkw 0x0afffdfedf828130 0x78fffffffd800030

def z255 : W := mkw 0x113d3ab2407c5c8c 0x213c3e30007c1c0c

def z256 : W := mkw 0x11ffa8a06378f0c8 0x02bb0180e270e1c0

def z257 : W := mkw 0x042c00a80058008a 0x0038000000700000

def z258 : W := mkw 0x100000000368d000 0x020000000270e000

def z259 : W := mkw 0x800056170c870e15 0x7844fe7f1c031c00

def z260 : W := mkw 0x010810b24010048c 0x000000300000000c

def z261 : W := mkw 0x8000141608000405 0x8000003c0000000f

def z262 : W := mkw 0x04c801e8031001aa 0xcec001fc038003ff

def z263 : W := mkw 0x0affe9e9f783a370 0x5efbc1c3ff83e3f0

def z264 : W := mkw 0x08ffbdffd8010604 0x7dfffffffc031e0c

def z265 : W := mkw 0x04ec01e8035801aa 0x6fb801b0027003cc

def z266 : W := mkw 0x04c00140035801aa 0xcfc001c003fc03ff

def z267 : W := mkw 0x80c057570f870f35 0xffc4ffff1f8f1fff

def z268 : W := mkw 0x08028c0498000000 0x0000ce001c000000

def z269 : W := mkw 0x08d3bd56d8000000 0x58c3ffc3fc000000

def z270 : W := mkw 0x800056170c870e15 0x7544fe031d8f1c00

def z271 : W := mkw 0x000810b30011068c 0x7fb831b302731fcc

def z272 : W := mkw 0x1100420123fffecc 0x0700000003ffffcc

def z273 : W := mkw 0x0c3d3cbe4858008a 0xa13c3e3c007c000f

def z274 : W := mkw 0x02e6c141b7cba370 0x7fffc1c3ffffe3f0

def z275 : W := mkw 0x800046040c860811 0xed44ce7c1d8c023f

def z276 : W := mkw 0x08f7ad4c98000000 0x70fffe4c1c000000

def z277 : W := mkw 0x0cffbdfed858008a 0xf9fffffffc7c000f

def z278 : W := mkw 0x90353e16086c5c05 0xa13c3e3c007c1c0f

def z279 : W := mkw 0x811176176ca77e55 0xfd47fe7ffd8ffe3f

def z280 : W := mkw 0x08e68d4c98000000 0x58c7cfcffc000000

def z281 : W := mkw 0x04ec01e8035801aa 0x82fc01cc03fc01f3

def z282 : W := mkw 0x081bbdfed8000000 0x1803fffffc000000

def z283 : W := mkw 0x90f7fe170fefde15 0x77fffe031ffffc00

def z284 : W := mkw 0x000801e800000000 0x080001fc00000000

def z285 : W := mkw 0x0000000000000000 0x85000000018c023f

def z286 : W := mkw 0x00c0014003000120 0x02800180020001c0

def z287 : W := mkw 0x03dbb1f3f331f7ec 0x7fbb31b3e273ffcc

def z288 : W := mkw 0x010810b3601126cc 0x7d0031b3e0031fcc

def z289 : W := mkw 0x04e4014803480122 0x0000000000000000

def z290 : W := mkw 0x8000521304870e15 0xfd003033018f1e3f

def z291 : W := mkw 0x0000420000860800 0x1000fe0000031c00

def z292 : W := mkw 0x10f7ea0003eed800 0x12bbfe000273fc00

def z293 : W := mkw 0x0000000000100088 0x07000000027003cc

def z294 : W := mkw 0x0000101200000000 0x7800303300000000

def z295 : W := mkw 0x10d3ea0003a6d800 0x56c3fe000383fc00

def z296 : W := mkw 0x02c2c140b382a160 0x56c3c180e383e1c0

def z297 : W := mkw 0x00ec01e800000000 0x00b8018000000000

def z298 : W := mkw 0x9013fe170ca7de15 0xfd47fe7f1d8ffe3f

def z299 : W := mkw 0x02000140b0002160 0x00000180e00001c0

def z300 : W := mkw 0x840056170fdf0fbf 0xff44fe7f1fff1fff

def z301 : W := mkw 0x08ffbdfed8000000 0x10bbff83fc000000

def z302 : W := mkw 0x811934b76c3176dd 0xffbb31fffe73ffff

def z303 : W := mkw 0x0000400104830210 0xfd44c07f1d8f023f

def z304 : W := mkw 0x0202c141b483a370 0x1803c1c3fc03e3f0

def z305 : W := mkw 0x18fffffed8a6d800 0x78fffffffc03fc00

def z306 : W := mkw 0x093d3cbe4830548c 0x213c3e3c00701c0c

def z307 : W := mkw 0x00e6880000000000 0x0044ce0000000000

def z308 : W := mkw 0x00ffa9e800000000 0x78fffffc00000000

def z309 : W := mkw 0x14ffeaa803fed88a 0xf7fffe3c03fffc0f

def z310 : W := mkw 0x84e4474c0fce0933 0x8044ce4c1d8c0033

def z311 : W := mkw 0x10f7eb4093eed800 0x7fffffc3fffffc00

def z312 : W := mkw 0x020000002300a160 0x020000000200e1c0

def z313 : W := mkw 0x111bfab360b7fecc 0x7fbbffb3e273ffcc

def z314 : W := mkw 0x89fffffffcb77edd 0xffffffffffffffff

def z315 : W := mkw 0x10c2c20003eed800 0x57c3c00003fffc00

def z316 : W := mkw 0x080801e8d0000000 0x00000180e0000000

def z317 : W := mkw 0x800056160c860811 0xf844fe7f1d8c0033

def z318 : W := mkw 0x0000000000000000 0x0000000000000000

def z319 : W := mkw 0x800056170c870e15 0x7d00fe331c031e0c

def z320 : W := mkw 0x04fd31fa435801aa 0xffff31ffe3fc03ff

def z321 : W := mkw 0x0000420000860800 0x0044ce00018c0000

def z322 : W := mkw 0x011930b3603176cc 0x313b3033e073fc0c

def z323 : W := mkw 0x08ee8dec98000000 0x68fccffc1c000000

def z324 : W := mkw 0x0000000000000000 0x4c40004001800230

def z325 : W := mkw 0x01113013603176cc 0x17033003e273ffcc

def z326 : W := mkw 0x90e6ce040fce8811 0x8044ce4c1d8c0033

def z327 : W := mkw 0x18ffbdfedb68d000 0x7afffffffe70e000

def z328 : W := mkw 0x010000000030548c 0x0100000000701c0c

def z329 : W := mkw 0x10f7ea0000a6d800 0x70fffe000003fc00

def z330 : W := mkw 0x010810b3603176cc 0x0f0001b3e273ffcc

def z331 : W := mkw 0x183d3ebe486c5800 0x213c3e3c007c1c00

def z332 : W := mkw 0x0000000100010604 0x0500000000031e0c

def z333 : W := mkw 0x00e4014003480120 0x6ffc01c003fc03f0

def z334 : W := mkw 0x13fffbf3f7fffffc 0x7ffffff3fffffffc

def z335 : W := mkw 0x14ffa9e80378d1aa 0x02bb01800270e1c0

def z336 : W := mkw 0x011930b2603070c8 0x7abb31b3e270e1c0

def z337 : W := mkw 0x02c2c141b783a370 0x1043c043fd83e030

def z338 : W := mkw 0x0011200000000000 0x70bb300000000000

def z339 : W := mkw 0x811176176ca77e55 0x1003fe03fc03fc00

def z340 : W := mkw 0x001930b360012240 0x7ebb31b3e203e3c0

def z341 : W := mkw 0x000800a000000000 0x68b801b000000000

def z342 : W := mkw 0x00ee81e890000000 0x78ffc1fffc000000

def z343 : W := mkw 0x08fd3dfe48000000 0x68fc3ffc00000000

def z344 : W := mkw 0x0024000000480000 0x213c0000007c0000

def z345 : W := mkw 0x10ffeaa003fed888 0x7fffffb003ffffcc

def z346 : W := mkw 0x842c16be085c0c8f 0xa13c3e3c007c1c0f

def z347 : W := mkw 0x1000420003eed800 0x7744fe0003fffc00

def z348 : W := mkw 0x02d3e141b7a3f370 0x7ffbf1c3fff3fff0

def z349 : W := mkw 0x011930b24030548c 0x6fb831b002701fcc

def z350 : W := mkw 0x0000101300010604 0x080000330000020c

def z351 : W := mkw 0x02c28141b301a360 0x5e830183e203e3c0

def z352 : W := mkw 0x02000001b4012250 0x00000003fc000000

def z353 : W := mkw 0x020040012483a250 0x000000000003e000

def z354 : W := mkw 0x04000000035801aa 0xef44007c03fc03ff

def z355 : W := mkw 0x10e6ca0003ce8800 0x67fcce0003fc0000

def z356 : W := mkw 0x11fffab243fedc8c 0x77fffe3003fffc0c

def z357 : W := mkw 0x08240c0c08000000 0x00040e0c00000000

def z358 : W := mkw 0x01d931f3633177ec 0x7ffb31f3e3f3fffc

def z359 : W := mkw 0x083d3cbe48000000 0x787cfe7f1c000000

def z360 : W := mkw 0x90f7fe160beedc05 0xf7fffe3c03fffc0f

def z361 : W := mkw 0x88ffbdffdc010615 0xf8fffffffc00023f

def z362 : W := mkw 0x04ec01e8035801aa 0xa17c007c01fc003f

def z363 : W := mkw 0x8000161708050e05 0xfd043e3f000f1e0f

def z364 : W := mkw 0x02c2c14097828130 0x4ec0c1c01f8003f0

def z365 : W := mkw 0x11f7ea0123fffecc 0x77fffe0003ffffcc

def z366 : W := mkw 0x82c2c7449f868931 0x8044ce4c1d8c0033

def z367 : W := mkw 0x12f7ea01b7effa50 0x77fffe03fffffc00

def z368 : W := mkw 0x00f7a94090000000 0x78ffffc3fc000000

def z369 : W := mkw 0x10f7ea0107efda10 0x7ffffe431ffffe30

def z370 : W := mkw 0x8cffffffdfdf0fbf 0xffffffffffff1fff

def z371 : W := mkw 0x10f7a8000368d000 0x67ff000003fce000

def z372 : W := mkw 0x80f7fe170c870e15 0xfdfffe7f1d8f1e3f

def z373 : W := mkw 0x0000000000000000 0x5840c0431c000000

def z374 : W := mkw 0x011930b360217644 0x78bb31b3e003fc00

def z375 : W := mkw 0x02004141b4832370 0x5c40c1c3fd8303f0

def z376 : W := mkw 0x08e6894890000000 0x0000000000000000

def z377 : W := mkw 0x0011200000205000 0x02bb00000270e000

def z378 : W := mkw 0x00e6c00003ca8000 0x77ffc00003ffe000

def z379 : W := mkw 0x060801e9b41123fa 0x880001fffc0003ff

def z380 : W := mkw 0x0000420000860800 0x05000000018f1c00

def z381 : W := mkw 0x091bbcb7f83176cc 0x7fbbffb3fe73ffcc

def z382 : W := mkw 0x00ec01e803000120 0x6efc01fc038003f0

def z383 : W := mkw 0x03cad1f3f793a7fc 0x5ec3c1f3ff83e3fc

def z384 : W := mkw 0x0cffa9e8d35801aa 0x02bb0180e27001c0

def z385 : W := mkw 0x800014170c010615 0xf844fe7f1c00023f

def z386 : W := mkw 0x06e6c14897ca8132 0x8044c04c1d8c0033

def z387 : W := mkw 0x883d3ebe48040c05 0xa13c3e3c000c1c0f

def z388 : W := mkw 0x14e6cb4803ce8922 0x8044ce4c018c0033

def z389 : W := mkw 0x01001013203176cc 0x7f0030330273ffcc

def z390 : W := mkw 0x02c2814093008120 0x0000000000000000

def z391 : W := mkw 0x14fd2be8037c59aa 0xeffc3ffc03fc1fff

def z392 : W := mkw 0x00e4000003480000 0x02b8000002700000

def z393 : W := mkw 0x020040012783a370 0x5e830183e383e3f0

def z394 : W := mkw 0x011930b3603176cc 0x0abb01b3e270e3cc

def z395 : W := mkw 0x0000000000000000 0x58830183e0000000

def z396 : W := mkw 0x00fd31fa40000000 0x78ff31ffe0000000

def z397 : W := mkw 0x85fd77ff6fff7fff 0xffffffffffffffff

def z398 : W := mkw 0x00f7a80000205000 0x77fffe000273fc00

def z399 : W := mkw 0x1011620003eed800 0x77bb300003fffc00

def z400 : W := mkw 0x002c00a800000000 0x203c003c00000000

def z401 : W := mkw 0x080814be48000000 0x0000003c00000000

def z402 : W := mkw 0x09ffb9fbf03176cc 0x7fbb31b3e273ffcc

def z403 : W := mkw 0x000054170c830210 0x7c44fe7f1d830230

def z404 : W := mkw 0x1cfffffedbfed9aa 0xffffffffffffffff

def z405 : W := mkw 0x04ee81e8935801aa 0xffffc1fffffc03ff

def z406 : W := mkw 0x80e456170fcf0e15 0xfffcfe7f1fff1e3f

def z407 : W := mkw 0x00f7ea0000860800 0x75fffe00018f1c00

def z408 : W := mkw 0x84ec15ff0f5907bf 0xeffc01ff1ffc03ff

def z409 : W := mkw 0x0000020000040800 0x21043e00000c1c00

def z410 : W := mkw 0x880815ffdc010615 0x880001fffc00023f

def z411 : W := mkw 0x04ec01e8035801aa 0x6afc01fc027001c0

def z412 : W := mkw 0x10e6880003488000 0x0000000000000000

def z413 : W := mkw 0x811972b364b77edd 0xffbb31b3e3ffffff

def z414 : W := mkw 0x0000101300010604 0x1000300300031c00

def z415 : W := mkw 0x02028000b000a040 0x00030000e000e000

def z416 : W := mkw 0x0813a800d0000000 0x00030000e0000000

def z417 : W := mkw 0x800056170c870e15 0x8d00007f1d8f1e3f

def z418 : W := mkw 0x0300400127b3f7fc 0x0700000003f3fffc

def z419 : W := mkw 0x90357e170cef5e15 0xfd7cfe7f1dff1e3f

def z420 : W := mkw 0x94ffffff0fffdfbf 0xffffffff1fffffff

def z421 : W := mkw 0x82c2d757bf87af75 0x5ec3ffc3ff83fff0

def z422 : W := mkw 0x0000014000000120 0x080001c0000003f0

def z423 : W := mkw 0x00c0014003000120 0x0040004001800030

def z424 : W := mkw 0x92f7ff57bfefff75 0xffffffffffffffff

def z425 : W := mkw 0x031bf0b3f4b3f6dc 0x7fbbf1b3fe73ffcc

def z426 : W := mkw 0x0000141608000000 0x0800007f1c000000

def z427 : W := mkw 0x000800a000100088 0x02b80180027001c0

def z428 : W := mkw 0x04ec00a80358008a 0xe7fc003c03fc000f

def z429 : W := mkw 0x0000141608000000 0x1000fe031c000000

def z430 : W := mkw 0x0affa9e8f300a160 0x02bb0180e200e1c0

def z431 : W := mkw 0x18fffebe4beed800 0x77fffe3c03fffc00

def z432 : W := mkw 0x02c2d557bf83a370 0x7ec7ffffff83e3f0

def z433 : W := mkw 0x90f7ea0107efde15 0xf7fffe0003fffe3f

def z434 : W := mkw 0x00c801e0031001a8 0x6ff801f003f003fc

def z435 : W := mkw 0x0200400007828130 0x0000000001800030

def z436 : W := mkw 0x01dbb1f3f03176cc 0x7ffbf1f3fe73ffcc

def z437 : W := mkw 0x04000000035801aa 0x02000000027001c0

def z438 : W := mkw 0x01112001203176cc 0x77bb30000273ffcc

def z439 : W := mkw 0x11ffb8b36379f6cc 0x7fbb31b3e273ffcc

def z440 : W := mkw 0x05fd21e8637871ea 0x02bb0180e270e1c0

def z441 : W := mkw 0x011934b7683176cc 0x7ffffffffe73ffcc

def z442 : W := mkw 0x16ffebe9b7fffbfa 0xffffffffffffffff

def z443 : W := mkw 0x00c2c20003868800 0x77c7fe00038ffc00

def z444 : W := mkw 0x010800a1203176cc 0x6fb801b00273ffcc

def z445 : W := mkw 0x09ffbdfed830548c 0x79fffffffc701c0c

def z446 : W := mkw 0x0913bc17f8217644 0x1003fe03fc03fc00

def z447 : W := mkw 0x0000000104010210 0x080000431c000230

def z448 : W := mkw 0x010800a0601020c8 0x00000180e00001c0

def z449 : W := mkw 0x811976b74cb75e9d 0xfd7cfe7f1dff1e3f

def z450 : W := mkw 0x04e40148035801aa 0x8744004c03fc03ff

def z451 : W := mkw 0x0000000100010200 0x5c00000300030200

def z452 : W := mkw 0x000800a000100088 0x213800300070000c

def z453 : W := mkw 0x1000420000a6d800 0x000000000003fc00

def z454 : W := mkw 0x0000420000860800 0xfd44fe7c018f1e3f

def z455 : W := mkw 0x1013a8000020d000 0x000300000000e000

def z456 : W := mkw 0x00f7bc1608000000 0x78fffe7f1c000000

def z457 : W := mkw 0x0313f013f4a3f654 0x1003f003fc03fc00

def z458 : W := mkw 0x80ec57ff0c870e15 0xfdfcffff1d8f1e3f

def z459 : W := mkw 0x02004141b783a370 0x0e0001c3ff83e3f0

def z460 : W := mkw 0x10240a00004c0800 0x00040e00000c0000

def z461 : W := mkw 0x83dbf7f7ffb7fffd 0xffffffffffffffff

def z462 : W := mkw 0x05ec11fb635927ee 0xeffc01ffe3fc03ff

def z463 : W := mkw 0x88ffbffed8040c05 0xf9fffffffc0c1c0f

def z464 : W := mkw 0x00c2c14003828120 0x5ec3c1c00383e3f0

def z465 : W := mkw 0x030811f3f41127fc 0x080001f3fc0003fc

def z466 : W := mkw 0x08ffbdfed8000000 0x20bf3fbce0000000

def z467 : W := mkw 0x04ec43e803de09aa 0xfffcfffc03ff1fff

def z468 : W := mkw 0x800056170c870e15 0x8844ce7f1d8c023f

def z469 : W := mkw 0x1200420127effb70 0x0700000003fffff0

def z470 : W := mkw 0x8000420104870e15 0xf544fe00018f1e3f

def z471 : W := mkw 0x04ec01e8035801aa 0x67fc018003fc01c0

def z472 : W := mkw 0x0000501304830614 0x7d40f0731d831e3c

def z473 : W := mkw 0x0000000000000000 0x67b8000002700000

def z474 : W := mkw 0x00ec01e800100088 0x6ffc01fc027003cc

def z475 : W := mkw 0x02c2c14097828130 0x58c3c1c3fd800030

def z476 : W := mkw 0x0002c00000828000 0x1003c0000003e000

def z477 : W := mkw 0x0000000003480000 0x0700000003fc0000

def z478 : W := mkw 0x08ffa9e8d0000000 0x68ff01fce0000000

def z479 : W := mkw 0x14ffa9e80378d1aa 0xefff01fc03fce3ff

def z480 : W := mkw 0x08ffbdfed8000000 0x08bb01fffc000000

def z481 : W := mkw 0x9000420107efde15 0x8700000003fffe3f

def z482 : W := mkw 0x053d30ba4078548e 0xa13c303c007c1c0f

def z483 : W := mkw 0x18f7ef4c9beed800 0x77fffe4c1ffffc00

def z484 : W := mkw 0x10f7fa1303efde04 0x7ffffe3303fffe0c

def z485 : W := mkw 0x05fd21e8637871ea 0xefff01fce3fce3ff

def z486 : W := mkw 0x800056170c870e15 0xb104fe3f1c0f1c0f

def z487 : W := mkw 0x0cee8dec9b5801aa 0xeffccffc1ffc03ff

def z488 : W := mkw 0x800056170c870e15 0x5c40fe431d831e30

def z489 : W := mkw 0x042c00a80058008a 0xefbc01bc027c03cf

def z490 : W := mkw 0x083fbcbed8000000 0x303ffe3ffc000000

def z491 : W := mkw 0x011970b364b376dc 0x7ffbf1f3fff3fffc

def z492 : W := mkw 0x00f7a80003480000 0x77fffe0003fc0000

def z493 : W := mkw 0x00c2c00107838210 0x5ec3c0431f83e230

def z494 : W := mkw 0x04ec01e8035801aa 0x4ef801c003f003f0

def z495 : W := mkw 0x18f7fe16dbeed800 0x77fffe03fffffc00

def z496 : W := mkw 0x04ec01e8035801aa 0x884401fc018c03ff

def z497 : W := mkw 0x05fd31fa437855ae 0xeffc31fc03fc1fff

def z498 : W := mkw 0x02c2c141b783a370 0x0840c1c3fd8003f0

def z499 : W := mkw 0x801176170ca75e15 0xfffffe7f1ffffe3f

def z500 : W := mkw 0x1113fa1360a7fe44 0x1003fe03e003fc00

def z501 : W := mkw 0x0cfd3dfe4b5801aa 0xeffc3ffc03fc03ff

def z502 : W := mkw 0x001920a000305088 0x7fbb31b00273ffcc

def z503 : W := mkw 0x842c56bf0cdf0e9f 0xfd7cfe7f1dff1e3f

def z504 : W := mkw 0x00c2c14194830210 0x5cc3c1c3fd830230

def z505 : W := mkw 0x011920a1603172c8 0x5ebb0183e273e3c0

def z506 : W := mkw 0x0111301240205404 0x0000300000001c00

def z507 : W := mkw 0x800014170c010615 0xfd00307f1c031e3f

def z508 : W := mkw 0x00c2955698000000 0x78c7fffffc000000

def z509 : W := mkw 0x0111301360217644 0x77bb3003e273fc00

def z510 : W := mkw 0x90f7ee040feed811 0xf7fffe4c1ffffc33

def z511 : W := mkw 0x07fff1fbf7fbf7fe 0xfffff1ffffffffff

def z512 : W := mkw 0x04eec1e803da81aa 0xffffc1fc03ffe3ff

def z513 : W := mkw 0x0affbdfffc012370 0x78fffffffc0003f0

def z514 : W := mkw 0x0000101320012644 0x7f8331b3e203ffcc

def z515 : W := mkw 0x811936b768357ecd 0xffbf3fbfe27fffcf

def z516 : W := mkw 0x0dffbdfffb7977ee 0xffffffffffffffff

def z517 : W := mkw 0x0ae6cd4dbf83a370 0x5ec7cfcfff83e3f0

def z518 : W := mkw 0x10e6ca0003ce8800 0x7544fe00018f1c00

def z519 : W := mkw 0x02c2c001b783a250 0x56c3c003ff83e000

def z520 : W := mkw 0x040801e8035801aa 0x8f0001fc03fc03ff

def z521 : W := mkw 0x0424000800480002 0x8004000c000c0003

def z522 : W := mkw 0x810856b76c972edd 0xfd44fffffd8f1fff

def z523 : W := mkw 0x12f7eb40b3eef960 0x77ffff80e3fffdc0

def z524 : W := mkw 0x88ffffffdc870e15 0x78fffffffc031c00

def z525 : W := mkw 0x08fffffed8860800 0x7dfffffffd8f1c00

def z526 : W := mkw 0x800046050c870a11 0xdc44ce4f1d8f0233

def z527 : W := mkw 0x0202c00094828010 0x0000c0001c000000

def z528 : W := mkw 0x04ec11fb035907ae 0xfffc31ff03ff1fff

def z529 : W := mkw 0x0013a80000000000 0x1003fe0000000000

def z530 : W := mkw 0x081935fed8000000 0x78bb31fffc000000

def z531 : W := mkw 0x840857ff0c970fbf 0xfd44ffff1d8f1fff

def z532 : W := mkw 0x02c28141b4012370 0x58c3c1c3fc0003f0

def z533 : W := mkw 0x09ffbdfef83070c8 0x7afffffffe70e1c0

def z534 : W := mkw 0x113d3ab3607d7ecc 0x7fbf3fb3e27fffcc

def z535 : W := mkw 0x011930b3601126cc 0x78bb31b3e00003cc

def z536 : W := mkw 0x09ffbdfff8217644 0x78fffffffc03fc00

def z537 : W := mkw 0x10f52a00036c5800 0x67fc3e0003fc1c00

def z538 : W := mkw 0x800056170c870e15 0xa5043e3c018f1e3f

def z539 : W := mkw 0x8000420104870e15 0xdd40c0431d8f1e3f

def z540 : W := mkw 0x82005757bc872f75 0xfd44fffffd8f1fff

def z541 : W := mkw 0x02eec1e9b783a370 0x7effc1ffff83e3f0

def z542 : W := mkw 0x011972b360b77ecc 0x7fffffb3e3ffffcc

def z543 : W := mkw 0x0011200000205000 0x2138300000701c00

def z544 : W := mkw 0x06eec1e9b7dba3fa 0x5efbc1c3fff3e3f0

def z545 : W := mkw 0x883d7ebf4c870e15 0xfd7cfe7f1d8f1e3f

def z546 : W := mkw 0x0cffbdfed81001aa 0xf8fffffffc0003ff

def z547 : W := mkw 0x01ffb8b3603176cc 0x7fffffb3e273ffcc

def z548 : W := mkw 0x8202d617bc87ae55 0xfd47fe7ffd8ffe3f

def z549 : W := mkw 0x0000000120012240 0x08000183e00003c0

def z550 : W := mkw 0x0cec15fedb5801aa 0xeffc01fffffc03ff

def z551 : W := mkw 0x00f5200003685000 0x77ff300003fffc00

def z552 : W := mkw 0x11ffeaa063fef8c8 0x77ffff80e3fffdc0

def z553 : W := mkw 0x091935fff83176cc 0x7fbb31fffe73ffcc

def z554 : W := mkw 0x020040012783a370 0x5e40c0431f83e3f0

def z555 : W := mkw 0x001930b240205000 0x7fbb31b3e273fc00

def z556 : W := mkw 0x0cffbdfedb480122 0xf8fffffffd8c0033

def z557 : W := mkw 0x01000000203070c8 0x020000000270e1c0

def z558 : W := mkw 0x1035280000685000 0x0038000000700000

def z559 : W := mkw 0x0000000120012240 0x060000000203e3c0

def z560 : W := mkw 0x04ec41e907db03ba 0xfffcc1ff1fff03ff

def z561 : W := mkw 0x051930b3637977ee 0xffbb31b3e3ffffff

def z562 : W := mkw 0x00e4000003480000 0xeffc007c03fc023f

def z563 : W := mkw 0x10f7ea0003ce8800 0x70fffe00018c0000

def z564 : W := mkw 0x08ca95fed8000000 0x58c3c1fffc000000

def z565 : W := mkw 0x08ffa9e8d0000000 0x70ffff80e0000000

def z566 : W := mkw 0x84ec47ec0fde09bb 0xeffccffc1ffc03ff

def z567 : W := mkw 0x00c0014000000000 0x48c001c000000000

def z568 : W := mkw 0x0000014090000000 0x080001c3fc000000

def z569 : W := mkw 0x093d3cbf683176cc 0x7fbf3fbfe273ffcc

def z570 : W := mkw 0x00d3e00003a2d000 0x77fbf00003f3fc00

def z571 : W := mkw 0x1affffffffeffb70 0x7ffffffffffffff0

def z572 : W := mkw 0x011930b24030548c 0x79bb31b3e0701c0c

def z573 : W := mkw 0x01fd31fb603176cc 0x7fff31ffe273ffcc

def z574 : W := mkw 0x00dbb1f2d0000000 0x78fbf1f3fc000000

def z575 : W := mkw 0x001930b340010604 0x7dbb31b3e0031e0c

def z576 : W := mkw 0x08ffa9e8d0000000 0x58fbc1c3fc000000

def z577 : W := mkw 0x88e6df5f9c870e15 0xfd44fe7f1d8f1e3f

def z578 : W := mkw 0x91fffeb76ffffedd 0xffffffffffffffff

def z579 : W := mkw 0x0a13fc17fc83a250 0x1003fe03fc03e000

def z580 : W := mkw 0x083d28a840000000 0x0038000000000000

def z581 : W := mkw 0x10f7aa00036cd800 0x23bf3e00027cfc00

def z582 : W := mkw 0x0202c001b783a370 0x1603c003ff83e3f0

def z583 : W := mkw 0x06cac1e9b793a3fa 0xdec3c1ffff83e3ff

def z584 : W := mkw 0x0000000000000000 0x568300000203e000

def z585 : W := mkw 0x0100000120217644 0x000000000003fc00

def z586 : W := mkw 0x0000101300010604 0xfd44307f018f1e3f

def z587 : W := mkw 0x00c2c0012383a240 0x5ec3c183e383e3c0

def z588 : W := mkw 0x8813fe17dc870e15 0x1003fe03fc031c00

def z589 : W := mkw 0x042c01e8005801aa 0xa93c01fc007c03ff

def z590 : W := mkw 0x10f7ea0003eed800 0x217cfe0001fc1c00

def z591 : W := mkw 0x06eec1e897da81ba 0xeffcc1fc1ffc03ff

def z592 : W := mkw 0x08fffdfedb828000 0x7effffffff83e000

def z593 : W := mkw 0x010810b3601126cc 0x5e8301b3e203e3cc

def z594 : W := mkw 0x08ffbdfed8000000 0x207cfe7c1c000000

def z595 : W := mkw 0x00c2814093000120 0x5ec3c1c3ff8003f0

def z596 : W := mkw 0x05fd31fb637977ee 0x7fbb31b3e273ffcc

def z597 : W := mkw 0x800014170c010615 0x000000031c000000

def z598 : W := mkw 0x00c2c14093828000 0x5ec3c1c3ff83e000

def z599 : W := mkw 0x1002ca0000868800 0x0000ce0000000000

def z600 : W := mkw 0x02f7e941b783a370 0x7effffc3ff83e3f0

def z601 : W := mkw 0x00f7a80000000000 0x00bb000000000000

def z602 : W := mkw 0x04e40000035801aa 0xe7fc000003fc03ff

def z603 : W := mkw 0x040801e8001001aa 0xed4401fc018c03ff

def z604 : W := mkw 0x10e6ca0003ce8800 0x56c7ce00038fe000

def z605 : W := mkw 0x800046040c860811 0xf544fe4c1d8f1c33

def z606 : W := mkw 0x03dbe1e1f7b3f3f8 0x5efbc1c3fff3e3f0

def z607 : W := mkw 0x0011301240000000 0x10033003e0000000

def z608 : W := mkw 0x02c041412783a370 0x4ec001c00383e3f0

def z609 : W := mkw 0x8000161608040c05 0x00003e0000001c00

def z610 : W := mkw 0x00c0014003000120 0xefc401fc038c03ff

def z611 : W := mkw 0x08f7bd5ed8000000 0x1047fe4ffc000000

def z612 : W := mkw 0x10f7fe160beed800 0x7ffffe7f1ffffc00

def z613 : W := mkw 0x00e4014800000000 0x0044004c00000000

def z614 : W := mkw 0x04e4014803480122 0xe7fc004c03fc0033

def z615 : W := mkw 0x011930b34031568c 0x7d38303300731e0c

def z616 : W := mkw 0x03c2c141b7b3f7fc 0x5fc3c1c3fff3fffc

def z617 : W := mkw 0x12c2c341b7effb70 0x5fc3c1c3fffffff0

def z618 : W := mkw 0x00ec01e800000000 0xedfc01fc018c023f

def z619 : W := mkw 0x001930b240000000 0x2038303000000000

def z620 : W := mkw 0x0000000000000000 0xa104003c000c000f

def z621 : W := mkw 0x00c2800000000000 0x50c3c00000000000

def z622 : W := mkw 0x02c2c14197838330 0x5c40c0431d830230

def z623 : W := mkw 0x9013fe170ca7de15 0x1003fe031c03fc00

def z624 : W := mkw 0x0a0815fffc012370 0x080001fffc0003f0

def z625 : W := mkw 0x051931fb603177ee 0xffbb31ffe273ffff

def z626 : W := mkw 0x0000400004820010 0x0040c0401d800030

def z627 : W := mkw 0x0100101360012644 0x00000003e0000000

def z628 : W := mkw 0x10e6ca0003eed800 0x0744ce0003fffc00

def z629 : W := mkw 0x0efffdffffdba3fa 0xffffffffffffe3ff

def z630 : W := mkw 0x0011200000205000 0x100330000003fc00

def z631 : W := mkw 0x820056172f87af75 0xff44fe7f1f8fffff

def z632 : W := mkw 0x0000141708010604 0x7d44fe7f1c031e0c

def z633 : W := mkw 0x0000400000820000 0x5440c00001830000

def z634 : W := mkw 0x00c2800003008000 0x028300000200e000

def z635 : W := mkw 0x8000060408040801 0x80040e0c000c0003

def z636 : W := mkw 0x0035280000000000 0x203c3e0000000000

def z637 : W := mkw 0x1213ea01b4a7fa50 0x1003fe03fc03fc00

def z638 : W := mkw 0x08ffbcbe48000000 0x70fffe3c00000000

def z639 : W := mkw 0x0200000124012370 0x00000000000003f0

def z640 : W := mkw 0x10ffebe803eed800 0x7ffffffc03fffc00

def z641 : W := mkw 0x0800054c98000000 0x0000004c1c000000

def z642 : W := mkw 0x0afffdfffc83a250 0x78fffffffc03e000

def z643 : W := mkw 0x040800a80010008a 0x8000003c0000000f

def z644 : W := mkw 0x010810b3601126cc 0x6fb801b3e27003cc

def z645 : W := mkw 0x0202c001b483a250 0x5c43c043fd83e230

def z646 : W := mkw 0x0cffa9e8d35801aa 0xefff01fce3fc03ff

def z647 : W := mkw 0x10fffab243eed800 0x7fffffb3e3fffc00

def z648 : W := mkw 0x040000000058008a 0x81000000007c000f

def z649 : W := mkw 0x8000020000040c05 0x81000000000c1c0f

def z650 : W := mkw 0x0000400003828000 0x060000000383e000

def z651 : W := mkw 0x04ec01e803480122 0xe8fc01fc018c0033

def z652 : W := mkw 0x040800a0035801aa 0xefb801b003fc03ff

def z653 : W := mkw 0x84e4575f0fcf0f37 0xfd44fe7f1d8f1e3f

def z654 : W := mkw 0x86eed7ffbfdfafff 0xffffffffffffffff

def z655 : W := mkw 0x01000001203176cc 0x5f830183e273ffcc

def z656 : W := mkw 0x04ec01e9235923ea 0xffff01ffe3ffe3ff

def z657 : W := mkw 0x06ee81e8b358a1ea 0x02bb0180e270e1c0

def z658 : W := mkw 0x10f7aa00006c5800 0x71fffe00007c1c00

def z659 : W := mkw 0x0000000000000000 0x6844007c00000000

def z660 : W := mkw 0x0000000020002040 0x02830180e200e1c0

def z661 : W := mkw 0x0000000003000120 0x06000000038003f0

def z662 : W := mkw 0x8000420104870e15 0x0000000000031c00

def z663 : W := mkw 0x0000000000000000 0x7044fe0000000000

def z664 : W := mkw 0x0bfffdffffb3f7fc 0x7ffffffffff3fffc

def z665 : W := mkw 0x05ec01e9237977ee 0xeffc01fc03ffffff

def z666 : W := mkw 0x90e6de170fcf8e15 0xfd44fe7f1d8f1e3f

def z667 : W := mkw 0x02cac1e1b793a3f8 0x7ffbc1f3fff3e3fc

def z668 : W := mkw 0x800016170c050e15 0xa9043e7f1c0c1e3f

def z669 : W := mkw 0x00f7e80003828000 0x76fffe000383e000

def z670 : W := mkw 0x84ec17fe0b5c0daf 0xeffc3ffc03fc1fff

def z671 : W := mkw 0x00e4000000000000 0x60fc000000000000

def z672 : W := mkw 0x18ffebe8d3eed800 0x77ffff80e3fffc00

def z673 : W := mkw 0x08ffbdfff8012240 0x7efffffffe03e3c0

def z674 : W := mkw 0x00e4000003480000 0x00440000018c0000

def z675 : W := mkw 0x001930b240100088 0x7fbb31b3e27003cc

def z676 : W := mkw 0x0400000003480122 0x80000000018c0033

def z677 : W := mkw 0x0200014094000130 0x000000401c000030

def z678 : W := mkw 0x03d3f153f7a3f774 0x5ec3f1c3ff83fff0

def z679 : W := mkw 0x000810b240000000 0x080001b3e0000000

def z680 : W := mkw 0x1000420003ce8800 0x00000000018c0000

def z681 : W := mkw 0x040801e8001001aa 0x00000180000001c0

def z682 : W := mkw 0x10f7ea0003eed800 0x02ffce0003fce000

def z683 : W := mkw 0x10f7ea0003eed800 0x07bb000003fffc00

def z684 : W := mkw 0x05000001237977ee 0x8700000003ffffff

def z685 : W := mkw 0x0111301360217644 0x7d033033e003fe0c

def z686 : W := mkw 0x04fd21e8037851aa 0xffff31fc03ffffff

def z687 : W := mkw 0x00ec00a003580088 0x6ffc01b003fc03cc

def z688 : W := mkw 0x18fffffedbce8800 0x78fffffffd8c0000

def z689 : W := mkw 0x1400420003fed9aa 0x8700000003ffffff

def z690 : W := mkw 0x04ec01e8035801aa 0x8ab801fc027003ff

def z691 : W := mkw 0x02c2c140b782a170 0x02c3c1c0ff80e1f0

def z692 : W := mkw 0x10f7e80003ead000 0x56fbc00003f3e000

def z693 : W := mkw 0x84ec43e907df0fbf 0xeffc01fc03ff1fff

def z694 : W := mkw 0x050811fb601127ee 0x880001ffe00003ff

def z695 : W := mkw 0x09ffbdfff81126cc 0x78fffffffc0003cc

def z696 : W := mkw 0x8affffffff87af75 0xffffffffff8fffff

def z697 : W := mkw 0x88fffffedc860811 0xf8fffffffd8c0033

def z698 : W := mkw 0x0ae6cd4c9f828130 0x0044ce4c1d800030

def z699 : W := mkw 0x1013ea0000a6d800 0x7547fe00018ffc00

def z700 : W := mkw 0x12f7e941b7ebf370 0x5efbc1c3fff3e3f0

def z701 : W := mkw 0x00ffb8b240000000 0x78ffffb3e0000000

def z702 : W := mkw 0x011930b3603176cc 0x293831b3e0701fcc

def z703 : W := mkw 0x08ec15fed8000000 0x68fc01fffc000000

def z704 : W := mkw 0x02c2c141b783a370 0x06830180e383e3f0

def z705 : W := mkw 0x0000400104830210 0x0400000001830230

def z706 : W := mkw 0x8000561608860c05 0xf544fe3c018f1c0f

def z707 : W := mkw 0x08e68d4c98000000 0x1047ce4ffc000000

def z708 : W := mkw 0x0cffbdfedb5801aa 0x7ffffffffffc01c0

def z709 : W := mkw 0x011920a0603070c8 0x07bb0180e273fdc0

def z710 : W := mkw 0x830815f7fc1127fd 0x880001fffc0003ff

def z711 : W := mkw 0x05f5315b63697766 0x9047304fe18ffc33

def z712 : W := mkw 0x820042012487ae55 0x85000000018ffe3f

def z713 : W := mkw 0x12352b41b46d7b70 0x293c3fc3fc7c1ff0

def z714 : W := mkw 0x04ec01e8035801aa 0x8fb801fc03fc03ff

def z715 : W := mkw 0x00ffb9f2d0000000 0x78fffff3fc000000

def z716 : W := mkw 0x800056170c870e15 0xfffcfe7f1fff1e3f

def z717 : W := mkw 0x800046040c860811 0xfd44fe7c1d8f1e3f

def z718 : W := mkw 0x09ffbdfed830548c 0x7ffffffffe701fcc

def z719 : W := mkw 0x08dbbdfed8000000 0x58c3fffffc000000

def z720 : W := mkw 0x82c2c141b783a775 0xdec3c1c3ff83e3ff

def z721 : W := mkw 0x00ee95fe98000000 0x78fffffffc000000

def z722 : W := mkw 0x82c29756bb04ad65 0xa3873fbce20cfdcf

def z723 : W := mkw 0x02c28140b300a160 0x5ec3c1c3ff80e3f0

def z724 : W := mkw 0x02c2c141b783a370 0xdec3c1ffff83e3ff

def z725 : W := mkw 0x08ffbdfed8000000 0x307ffe7ffc000000

def z726 : W := mkw 0x042c00a8035801aa 0xef7c007c03fc03ff

def z727 : W := mkw 0x0cffbdfedb1001aa 0xfeffffffff8003ff

def z728 : W := mkw 0x18f7ea00d3eed800 0x77fffe00e3fffc00

def z729 : W := mkw 0x0cffbdfedb5801aa 0x12bbff83fe7001c0

def z730 : W := mkw 0x00ec00a003580088 0xeffc01fc03fc03ff

def z731 : W := mkw 0x02c28140b300a160 0x1283c183fe00e1c0

def z732 : W := mkw 0x141bebe800b6d9aa 0x9803fffc0003ffff

def z733 : W := mkw 0x10f7ea0003eed800 0x27bf3e0003fffc00

def z734 : W := mkw 0x1ce6cf4c9bce8922 0x8044ce4c1d8c0033

def z735 : W := mkw 0x03dbf1f2d7b2d5bc 0x2178f0701df01c3c

def z736 : W := mkw 0x0ae6c949b783a370 0x5ec3c1c3ff83e3f0

def z737 : W := mkw 0x11eedab363dfaecc 0x0844cfb3e18c03cc

def z738 : W := mkw 0x04ec01e8035801aa 0xa7bc01bc03fc03ff

def z739 : W := mkw 0x02c2c141b783a370 0xdfc3c1c3ff8fe3ff

def z740 : W := mkw 0x10f7eb4003eed920 0x77fffe4003fffc30

def z741 : W := mkw 0x0cffbdfed85801aa 0xf9fffffffc7c03ff

def z742 : W := mkw 0x0013a80090000000 0x1003fe03fc000000

def z743 : W := mkw 0x011934b64830548c 0x213c3e3c00701c0c

def z744 : W := mkw 0x0d3d3cbe4878548e 0xa13c3e3c007c1c0f

def z745 : W := mkw 0x0cffbdfedb7851aa 0xffffffffffffffff

def z746 : W := mkw 0x0c0815fed81001aa 0xfd44fffffd8c03ff

def z747 : W := mkw 0x1813bc16d820d000 0x1003fe03fc00e000

def z748 : W := mkw 0x9113fe176ca7fe55 0x1003fe03fc03fc00

def z749 : W := mkw 0x02c28141b301a360 0x5ec3c1c3fe03e3c0

def z750 : W := mkw 0x8100420124a77e55 0x000000000003fc00

def z751 : W := mkw 0x08ffbdfed8000000 0x30bfffbffc000000

def z752 : W := mkw 0x18ffbdfed820d000 0x78fffffffc00e000

def z753 : W := mkw 0x08ffbdfed8000000 0x1847fffffc000000

def z754 : W := mkw 0x800056170c870e15 0x9844fe7f1d8f1e3f

def z755 : W := mkw 0x820042012487ae55 0x000000000003fc00

def z756 : W := mkw 0x011930b3603176cc 0x7fff31b3e3ffffcc

def z757 : W := mkw 0x08ffbdfed8205000 0x78fffffffc03fc00

def z758 : W := mkw 0x0011341648000000 0x7847fe7ffc000000

def z759 : W := mkw 0x08ffbdfedb480000 0x7afffffffe700000

def z760 : W := mkw 0x08ffbdfed8000000 0x7ffffffffe700000

def z761 : W := mkw 0x00c0414127832370 0x5ec3c1c3ff83e3f0

def z762 : W := mkw 0x00f7bd5698000000 0x78fffffffc000000

def z763 : W := mkw 0x88ffebe9d4870e15 0x85bb0180e18f1e3f

def z764 : W := mkw 0x040801e8035801aa 0xefb801fc03fc03ff

def z765 : W := mkw 0x9213fe17bca7fe55 0x1003fe03fc03fc00

def z766 : W := mkw 0x14f7ea0003eed922 0xf7fffe0003fffc33

def z767 : W := mkw 0x10f7ea0003eed800 0x77bbfe000273fc00

def z768 : W := mkw 0x00ffbcb648000000 0x78fffffffc000000

def z769 : W := mkw 0x02000141b4012370 0x0a8301c3fe00e3f0

def z770 : W := mkw 0x16e6cb4897ce8932 0x8044ce4c1d8c0033

def z771 : W := mkw 0x06c2c141b7cba372 0xdec3c1c3ff8fe3f3

def z772 : W := mkw 0x0cffbdfedb5801aa 0x7efffffffff003f0

def z773 : W := mkw 0x00e6c20003ce8800 0x77fffe0003fffc00

def z774 : W := mkw 0x00e4014003480120 0xeffc01fc03fc03ff

def z775 : W := mkw 0x0c3fbcbed858008a 0xb13ffe3ffc7c000f

def z776 : W := mkw 0x04ee81e8935801aa 0xefff01fce3fc03ff

def z777 : W := mkw 0x0c13bc16db5801aa 0x9703fe03fffc03ff

def z778 : W := mkw 0x02c2c140b382a160 0x5ec3c1c3ff83e1c0

def z779 : W := mkw 0x02c00141b7012370 0x5ec301c3ff83e3f0

def z780 : W := mkw 0x020042012787ab70 0x07000000038ffff0

def z781 : W := mkw 0x08f7bd56d8000000 0x78ffffc3fc000000

def z782 : W := mkw 0x011930b2603074cc 0x77bb31b0e273fdcc

def z783 : W := mkw 0x083fbcbed8000000 0x78bfffbffc000000

def z784 : W := mkw 0x12e6c941b7cba370 0x5ec3c1c3ff83e3f0

def z785 : W := mkw 0x08ffbdfed8100088 0xfffffffffffc03ff

def z786 : W := mkw 0x180857fedbeed800 0x0f0001fffffffc00

def z787 : W := mkw 0x800056170c870e15 0xffc4ffff1f8f1fff

def z788 : W := mkw 0x08ffbdfed8000000 0x78bbffb3fc000000

def z789 : W := mkw 0x811966a46cb678d9 0x82ffcfccfffce1f3

def z790 : W := mkw 0x010800a1203176cc 0x7fbb01b3e273ffcc

def z791 : W := mkw 0x011930b3603176cc 0x7fffffb3e273ffcc

def z792 : W := mkw 0x042c00a8035801aa 0xefbc01bc03fc03ff

def z793 : W := mkw 0x06e6c149b7cba372 0xffffc1cfffffe3f3

def z794 : W := mkw 0x011930b3603176cc 0x27bb31b0e273ffcc

def z795 : W := mkw 0x10f7eb4093eed800 0x77ffff80e3fffc00

def z796 : W := mkw 0x011930b3603176cc 0xffbb31ffe273ffff

def z797 : W := mkw 0x18ffbdfedb68d000 0x7ffffffffe73fc00

def z798 : W := mkw 0x0013a80000205000 0x77bbfe000273fc00

def z799 : W := mkw 0x08e69d5ed8000000 0x0044ce4ffc000000

def z800 : W := mkw 0x84ec57ff0fdf0fbf 0x12b8ff831e731dc0

def z801 : W := mkw 0x0cffbdfedb5801aa 0xf9fffffffdfc003f

def z802 : W := mkw 0x0cffbdfedb5801aa 0xfafffffffffc01f3

def z803 : W := mkw 0x10352a00006c5800 0x313f3e00007ffc00

def z804 : W := mkw 0x08001416d8000000 0x7844fe7ffc000000

def z805 : W := mkw 0x811936b648345c8d 0x21383e3000701c0c

def z806 : W := mkw 0x02c28141b4012370 0x5ec3c1c3fe03e3f0

def z807 : W := mkw 0x02c2c141b7cba370 0x5fc3c1c3ffffe3f0

def z808 : W := mkw 0x090814b7f81126cc 0x080001b3fc0003cc

def z809 : W := mkw 0x08001416d8000000 0x1000fe03fc000000

def z810 : W := mkw 0x8000420124872e55 0x87000000038fffff

def z811 : W := mkw 0x08ee9dfed8000000 0x7844fffffc000000

def z812 : W := mkw 0x0202c001b483a250 0x1803c183fc03e3c0

def z813 : W := mkw 0x00c295569b000120 0xffc7ffffff8c03ff

def z814 : W := mkw 0x06ee81e8935881aa 0xeffc01fc03fc03ff

def z815 : W := mkw 0x08f7bd5ed8000000 0x1003fe03fc000000

def z816 : W := mkw 0x001930b360217240 0x7fbb31b3e273ffc0

def z817 : W := mkw 0x800056170c870e15 0xb144fe7f1d8f1c3f

def z818 : W := mkw 0x02c2c141b783a370 0x0ac3c1c3ff80e3f0

def z819 : W := mkw 0x00f7a80090000000 0x70fffe03fc000000

def z820 : W := mkw 0x04ee95fe9b5801aa 0xfffffffffffc03ff

def z821 : W := mkw 0x0d0815fff81127ee 0x880001fffc0003ff

def z822 : W := mkw 0x02004141b4832370 0x5ec3c1c3ff83e3f0

def z823 : W := mkw 0x08ffbdfedb000120 0x7afffffffe0001c0

def z824 : W := mkw 0x1200420127effa50 0x0700000003fffc00

def z825 : W := mkw 0x04ec01e8935801aa 0xeffc01fffffc03ff

def z826 : W := mkw 0x800056170c870e15 0xffc7fe7f1f8ffe3f

def z827 : W := mkw 0x062ec0a9b4dba2da 0xb13fc03ffc7fe00f

def z828 : W := mkw 0x0000000124012250 0x5e8301c3fe03e3f0

def z829 : W := mkw 0x0cffbdfed81001aa 0xfffffffffe7003ff

def z830 : W := mkw 0x01112001203176cc 0x7fbb3183e273ffcc

def z831 : W := mkw 0x1037ea0000eed800 0x77bffe00027ffc00

def z832 : W := mkw 0x08f7bd5ed8000000 0x70fffe4ffc000000

def z833 : W := mkw 0x10f7ea0003eed920 0x77fffe0003fffff0

def z834 : W := mkw 0x10f7eb4093eed920 0x7fffffc3fffffff0

def z835 : W := mkw 0x893d3ebe48345c8d 0xa13c3e3c007c1c0f

def z836 : W := mkw 0x0cffbdfed810008a 0xf8fffffffc00000f

def z837 : W := mkw 0x042c01e8035801aa 0xaf3c01fc03fc03ff

def z838 : W := mkw 0x011930b3603176cc 0x1abb31b3e273ffcc

def z839 : W := mkw 0x811930b3643176dd 0xffbb31b3e273ffff

def z840 : W := mkw 0x0000000120012240 0x5ec3c1c3fe03e3c0

def z841 : W := mkw 0x90f7bc170f69d615 0x8abb007f1e70e23f

def z842 : W := mkw 0x091934bf683176cc 0x7fbb31bfe273ffcc

def z843 : W := mkw 0x9200420127efff75 0x8700000003ffffff

def z844 : W := mkw 0x10f7ea0003eed800 0x7ffffe7c03fffc00

def z845 : W := mkw 0x02e6c141b7cba370 0xffffc1ffffffe3ff

def z846 : W := mkw 0x001930b240305088 0x7fbb31b3e273ffcc

def z847 : W := mkw 0x10f7eb4003eed920 0xfffffffc03ffffff

def z848 : W := mkw 0x010814b7681126cc 0x080001fffc0003cc

def z849 : W := mkw 0x800056172c872e55 0xfd44fffffd8f1fff

def z850 : W := mkw 0x92e6cf449fce8931 0x8044ce4c1d8c0033

def z851 : W := mkw 0x081bbcb6d8100088 0x7fbbffb3fe7003cc

def z852 : W := mkw 0x82c2c341b787ab71 0xdec3c1c3ff8fe3f3

def z853 : W := mkw 0x12e4434127effb70 0x6ffc01c003fffff0

def z854 : W := mkw 0x011920a0603070c8 0x12bb3180e273fdc0

def z855 : W := mkw 0x00c2814090000000 0x78c7ffc3fc000000

def z856 : W := mkw 0x0cffbdfedb480122 0xfeffffffff8c03f3

def z857 : W := mkw 0x040801e8001001aa 0xeffc01fc03fc03ff

def z858 : W := mkw 0x800056160c860c15 0xf544fe7c1d8f1c3f

def z859 : W := mkw 0x011920a1603176cc 0x5fbb0183e273ffcc

def z860 : W := mkw 0x08f7bd5ed8000000 0x58c7ffcffc000000

def z861 : W := mkw 0x0dffa9e8f37871ea 0x02bb0180e270e1c0

def z862 : W := mkw 0x00c2c14093828120 0x5ec3c1c3ff83e3f0

def z863 : W := mkw 0x1c3d3ebe487c588a 0xa13c3e3c007c1c0f

def z864 : W := mkw 0x080815fed8000000 0x1800fffffc000000

def z865 : W := mkw 0x04ec01e8035801aa 0xffff01fc03ffe3ff

def z866 : W := mkw 0x011930b3603176cc 0xffbf31bfe27fffcf

def z867 : W := mkw 0x0cec15fedb5801aa 0xfffcfffffffc03ff

def z868 : W := mkw 0x08028c0498000000 0x1003ce03fc000000

def z869 : W := mkw 0x051930bb603176ce 0xffbb31bfe273ffcf

def z870 : W := mkw 0x02c2c141b783a370 0x1a83c1c3fe03e3f0

def z871 : W := mkw 0x02c28141b701a370 0x5ac3c1c3fe00e3f0

def z872 : W := mkw 0x08ffbdfed8000000 0x287cfffffc000000

def z873 : W := mkw 0x0cee89e8935801aa 0xeffc01fc03fc03ff

def z874 : W := mkw 0x14f7eb4803eed922 0xffffffcc03fffff3

def z875 : W := mkw 0x02c28141b701a370 0x02830183fe00e1c0

def z876 : W := mkw 0x00d3a94090000000 0x58c3ffc3fc000000

def z877 : W := mkw 0x011930b2603070c8 0x7fbb31b3e273fdc0

def z878 : W := mkw 0x12e6cb41b7cfab70 0x7fc7ffc3ff8ffff0

def z879 : W := mkw 0x10f7eb4003eed920 0x77ffff8003fffdc0

def z880 : W := mkw 0x0cffbdfed858008a 0x78fffffffc700000

def z881 : W := mkw 0x18ffbdfedb68d000 0x7ffffffffffce000

def z882 : W := mkw 0x10f7ea0003eed800 0x7fffff83e3fffc00

def z883 : W := mkw 0x1300420127fffffc 0x0700000003fffffc

def z884 : W := mkw 0x02c2c341b787ab70 0x5ec7cfc3ff8fe3f0

def z885 : W := mkw 0x011930b3603176cc 0x33bb31b3e273fdcc

def z886 : W := mkw 0x08ec15fed8000000 0x78fcfffffc000000

def z887 : W := mkw 0x18ffbdfed8685000 0x78fffffffc700000

def z888 : W := mkw 0x081bbcb6d8000000 0x303bfe33fc000000

def z889 : W := mkw 0x810842a124b77edd 0xeffc01fc03ffffff

def z890 : W := mkw 0x1037ea0003eed800 0x373ffe0003fffc00

def z891 : W := mkw 0x08ffbdfedb008000 0x7afffffffe00e000

def z892 : W := mkw 0x82c2c341b787af75 0xffc7ffc3ff8fffff

def z893 : W := mkw 0x0cffbdfedb5801aa 0x7ffffffffe7003cc

def z894 : W := mkw 0x09e68d4db83176cc 0x0744ce4c1e73ffcc

def z895 : W := mkw 0x02c2c140b782a170 0x5ac3c1c3ff80e1f0

def z896 : W := mkw 0x800056170c870e15 0xa544fe7c1d8f1e3f

def z897 : W := mkw 0x82c043412787af75 0xefc401fc038fffff

def z898 : W := mkw 0x1037ea0000eed800 0x103bfe000073fc00

def z899 : W := mkw 0x800056172c872e55 0xfd47fe7ffd8ffe3f

def z900 : W := mkw 0x08ee9dfed8000000 0x58c7cffffc000000

def z901 : W := mkw 0x08f7ad4c98000000 0x78ffffcffc000000

def z902 : W := mkw 0x1037ea0000eed800 0x757ffe0001fffc00

def z903 : W := mkw 0x02c2c141b783a370 0x5ac3c1c3fe03e1c0

def z904 : W := mkw 0x853d36be487c5c8f 0xa13c3e3c007c1c0f

def z905 : W := mkw 0x083fbcbed8000000 0x787ffe7ffc000000

def z906 : W := mkw 0x0813bd56d8000000 0x1803ffc3fc000000

def z907 : W := mkw 0x18f7bc16db68d000 0x12bbfe03fe70e000

def z908 : W := mkw 0x00f7a80003685000 0x77fffe0003fffc00

def z909 : W := mkw 0x02c2c141b783a370 0x1683c183ff83e3f0

def z910 : W := mkw 0x10f7a8000368d000 0x77fffe000273fc00

def z911 : W := mkw 0x081bbcb6d8000000 0x1803ffb3fc000000

def z912 : W := mkw 0x083fbcbed8000000 0x103bfe03fc000000

def z913 : W := mkw 0x811934b64830548d 0xa138303c00701c0f

def z914 : W := mkw 0x0202c001b483a250 0x1283c183fe03e1c0

def z915 : W := mkw 0x091934be4830548c 0x2138303c00701c0c

def z916 : W := mkw 0x8300420127b7fffd 0x8700000003ffffff

def z917 : W := mkw 0x09193cb7683176cc 0x7fbb3fb3e273ffcc

def z918 : W := mkw 0x10f7ea0003eed800 0x7fffff8003ffffc0

def z919 : W := mkw 0x00c801e0031001a8 0xeffc01fc03fc03ff

def z920 : W := mkw 0x02c2c141b783a370 0x7ffbc1c3fff3e3f0

def z921 : W := mkw 0x0202c001b483a250 0x5ec3c1c3ff83e3f0

def z922 : W := mkw 0x011930b3603176cc 0x5ebb3183e273ffc0

def z923 : W := mkw 0x011934b7683176cc 0x7fbf3fbfe273ffcc

def z924 : W := mkw 0x88ffbdfed8000405 0xf8fffffffc00000f

def z925 : W := mkw 0x0011200000205000 0x77fffe000273fc00

def z926 : W := mkw 0x08ffbdfed8100088 0x78fffffffc0003cc

def z927 : W := mkw 0x0cee8dec9b5801aa 0xffffcffffffc03ff

def z928 : W := mkw 0x06e6c149b7cba372 0x5ec3c1c3ff83e3f0

def z929 : W := mkw 0x08ffbdfedb000120 0xffffffffff8c03ff

def z930 : W := mkw 0x08ffbcb6d8000000 0x78ffffb3fc000000

def z931 : W := mkw 0x10f7ea0003eed800 0x7ffffe4003fffe30

def z932 : W := mkw 0x1600420127fffbfa 0x8700000003ffffff

def z933 : W := mkw 0x10f7ea0003eed800 0x277cfe0003fffc00

def z934 : W := mkw 0x0cffbdfedb5801aa 0xfbfffffffe7c01cf

def z935 : W := mkw 0x02e6c141b7cba370 0x5efbc1c3fff3e3f0

def z936 : W := mkw 0x820042012787ab71 0x86000000038fe3f3

def z937 : W := mkw 0x16ec43e927fffbfa 0xeffc01fc03ffffff

def z938 : W := mkw 0x0b0815fffc1127fc 0x080001fffc0003fc

def z939 : W := mkw 0x011920a1603176cc 0x02bb0180e273fdc0

def z940 : W := mkw 0x08ee8dec98000000 0x78ffcffffc000000

def z941 : W := mkw 0x0913bc16d8205404 0x1003fe03fc001c00

def z942 : W := mkw 0x1200420127a7fb70 0x060000000383fff0

def z943 : W := mkw 0x011934b7683176cc 0x7fbb31fffe73ffcc

def z944 : W := mkw 0x02c2c341b787ab70 0xffc7ffffff8fffff

def z945 : W := mkw 0x02c2c141b783a370 0x56c3c183ff83e1c0

def z946 : W := mkw 0x090814bf681126cc 0x080001bfe00003cc

def z947 : W := mkw 0x10f7ea0093eed800 0x77fffe03fffffc00

def z948 : W := mkw 0x06c2c149b783a372 0xdec3c1cfff83e3f3

def z949 : W := mkw 0x011930b3603176cc 0xffbb31b3e3ffffff

def z950 : W := mkw 0x10f7eb4093eed800 0x77fffe401ffffc00

def z951 : W := mkw 0x913d3eb6487c5c8d 0xa13c3e3c007c1c0f

def z952 : W := mkw 0x08ffbdfed8000000 0x7dfffffffc031c00

def z953 : W := mkw 0x9100420127fffedd 0x8700000003ffffff

def z954 : W := mkw 0x10f56a0003eed800 0x67fc3e0003fffc00

def z955 : W := mkw 0x0cffbdfed81001aa 0x78fffffffc0001c0

def z956 : W := mkw 0x10d3ea0003a6d800 0x77fbfe0003f3fc00

def z957 : W := mkw 0x1013ea0003eed800 0x77bbfe0003fffc00

def z958 : W := mkw 0x08029c16d8000000 0x0000ce03fc000000

def z959 : W := mkw 0x08ffbdfed8000000 0x7efffffffe03e000

def z960 : W := mkw 0x08ffbdfed8000000 0x08ffcffffc000000

def z961 : W := mkw 0x0a3d7cbf6f83a370 0x263c3e3c0383e3f0

def z962 : W := mkw 0x1cffa9e8d378d1aa 0x02bb0180e270e1c0

def z963 : W := mkw 0x011920a1603176cc 0x77bb3180e273ffcc

def z964 : W := mkw 0x04ee81e8935801aa 0xeffcc1fc1ffc03ff

def z965 : W := mkw 0x04fd35fe4b5801aa 0xfffffffffffc03ff

def z966 : W := mkw 0x0202c141b783a370 0x1e03c1c3ff83e3f0

def z967 : W := mkw 0x10f7ea0003eed800 0x72fffe000273fc00

def z968 : W := mkw 0x011930b3603176cc 0x77bb3183e273fdc0

def z969 : W := mkw 0x193d3ebe487c5c8c 0x213c3e3c007c1c0c

def z970 : W := mkw 0x08d3bd56db000120 0x5ec3ffc3ff8003f0

def z971 : W := mkw 0x08ffbdfedb480000 0x78fffffffd8c0000

def z972 : W := mkw 0x0813bc16d8000000 0x1047fe4ffc000000

def z973 : W := mkw 0x10f7eb4003eed800 0x7fffffc003fffc00

def z974 : W := mkw 0x000810b3201126cc 0x7fbb31b3e273ffcc

def z975 : W := mkw 0x09193cb64830548c 0x21383e3000701c0c

def z976 : W := mkw 0x0813bd5ed8000000 0x1003fe4ffc000000

def z977 : W := mkw 0x0000420104870a10 0xfd44fe7f1d8f1e3f

def z978 : W := mkw 0x82c2c341b787af75 0xffc7c1ffff8fffff

def z979 : W := mkw 0x08ffbdfed8000000 0x7dfffffffd8c0000

def z980 : W := mkw 0x8313f617fca7fe55 0x1003fe03fc03fc00

def z981 : W := mkw 0x00d3e20003a6d800 0x77fffe0003fffc00

def z982 : W := mkw 0x08d3bd56d8000000 0x1043fe43fc000000

def z983 : W := mkw 0x0cffbdfed8480002 0xf8fffffffc0c0003

def z984 : W := mkw 0x1ae6cf4c9fce8930 0x0044ce4c1d8c0030

def z985 : W := mkw 0x081bbcbed8000000 0x1003fe3ffc000000

def z986 : W := mkw 0x02c2c141b783a370 0x7ec7ffc3ff83e3f0

def z987 : W := mkw 0x800056172c872e55 0xff44fe7f1f8fffff

def z988 : W := mkw 0x10356a0003eed800 0x77bf3e0003fffc00

def z989 : W := mkw 0x00f5620003ee5800 0x77fffe0003fffc00

def z990 : W := mkw 0x08ffbdfedb1001a8 0x7ffffffffff003fc

def z991 : W := mkw 0x09ffbdfed810048c 0x78fffffffc00000c

def z992 : W := mkw 0x00fd35fe48000000 0x78fffffffc000000

def z993 : W := mkw 0x1cffbdfedb78d1aa 0xfffffffffffce3ff

def z994 : W := mkw 0x09ffbdfed8305088 0x78fffffffc700000

def z995 : W := mkw 0x10f7aa00036cd800 0x77bf3e00027ffc00

def z996 : W := mkw 0x0202c141b483a370 0x5e83c1c3fe03e3f0

def z997 : W := mkw 0x0cffbdfedb5801aa 0xfafffffffe7003ff

def z998 : W := mkw 0x04ffa9e8935801aa 0xfffffffffffc03ff

def z999 : W := mkw 0x10f7ea0000a6d800 0x77fffe000273fc00

def z1000 : W := mkw 0x08d3bd56d8000000 0x78c7fffffc000000

def z1001 : W := mkw 0x08ffbcbed8000000 0x70fffe3ffc000000

def z1002 : W := mkw 0x08d3bd56d8000000 0x1083ff83fc000000

def z1003 : W := mkw 0x0dffbdfedb7855ae 0xfffffffffffc1fff

def z1004 : W := mkw 0x02c2c141b783a370 0x7ec7c1ffff83e3f0

def z1005 : W := mkw 0x1cffbdfedb78d1aa 0x7afffffffe70e1c0

def z1006 : W := mkw 0x00c2955698000000 0x58c3ffc3fc000000

def z1007 : W := mkw 0x0000141608000000 0x78c7fffffc000000

def z1008 : W := mkw 0x10356a0000ee5800 0x77fffe0003fffc00

def z1009 : W := mkw 0x08ffbdfed8000000 0x7dfffffffc00020c

def z1010 : W := mkw 0x0813bc16d8000000 0x70bbfe03fc000000

def z1011 : W := mkw 0x8100420124b77edd 0x070000000273ffcc

def z1012 : W := mkw 0x083d3dfed8000000 0x787cfffffc000000

def z1013 : W := mkw 0x820056172c87ae55 0xfd44fe7f1d8ffe3f

def z1014 : W := mkw 0x08ffbdfedb480000 0xfffffffffffc023f

def z1015 : W := mkw 0x0cee9dfedb5801aa 0x8844cffffd8c03ff

def z1016 : W := mkw 0x02000001b4012250 0x5e830183fe03e3c0

def z1017 : W := mkw 0x10f7aa00006c5800 0x77fffe00027ffc00

def z1018 : W := mkw 0x080a9dfed8000000 0x0800cffffc000000

def z1019 : W := mkw 0x0111301360217644 0x7fbb3183e273ffc0

def z1020 : W := mkw 0x09ffbdfed8205404 0x78fffffffc001c00

def z1021 : W := mkw 0x0002941698000000 0x1003fe03fc000000

def z1022 : W := mkw 0x0813bc16d8000000 0xfd47fe7ffd8c023f

def z1023 : W := mkw 0x0000561608860800 0xfd44fe7f1d8f1e3f

def z1024 : W := mkw 0x12f7ea0007eed930 0x77fffe0003fffc30

def z1025 : W := mkw 0x850815ff6c1127ff 0x880001fffc0003ff

def z1026 : W := mkw 0x0cee9dfedb5801aa 0xeffccffffffc03ff

def z1027 : W := mkw 0x10f7ea0003eed800 0xf7fffe3c03fffc0f

def z1028 : W := mkw 0x02c2c141b783a370 0x7fc7c1c3ff8fe3f0

def z1029 : W := mkw 0x08e69d5e98000000 0x78c7fffffc000000

def z1030 : W := mkw 0x10f7ea0007eed810 0x77fffe401ffffc30

def z1031 : W := mkw 0x10f7eb4803eed800 0x77fffe4c03fffc00

def z1032 : W := mkw 0x0011341648000000 0x1003fe03fc000000

def z1033 : W := mkw 0x0011620000a65800 0x77bbfe000273fc00

def z1034 : W := mkw 0x02e6c141b7cba370 0x5ec7c1c3ff8fe3f0

def z1035 : W := mkw 0x000814b648000000 0x7844fffffc000000

def z1036 : W := mkw 0x0011301320217644 0x7fbb31b3e273ffcc

def z1037 : W := mkw 0x091bbcb6d830548c 0x313bfe33fc701c0c

def z1038 : W := mkw 0x011930b3643176dc 0x7fbb31f3fe73fffc

def z1039 : W := mkw 0x011920a0603070c8 0x7fbb31b0e273ffcc

def z1040 : W := mkw 0x0813bc16d8000000 0x5883ff83fc000000

def z1041 : W := mkw 0x08ee9dfed8000000 0x68fccffffc000000

def z1042 : W := mkw 0x12f7eb4097eed930 0x7fffffc3fffffc30

def z1043 : W := mkw 0x08ffbdfed8000000 0x7cfffffffd800230

def z1044 : W := mkw 0x00ffa9e890000000 0x78fffffffc000000

def z1045 : W := mkw 0x1013ea0000a6d800 0x12bbfe000273fc00

def z1046 : W := mkw 0x0cf7bd5edb480122 0x9047fe4ffd8c0033

def z1047 : W := mkw 0x16f7eb4897eed932 0xf7fffe4c1ffffc33

def z1048 : W := mkw 0x0837bc16d8000000 0x303ffe03fc000000

def z1049 : W := mkw 0x0cffbdfedb480122 0xfffffffffffc0033

def z1050 : W := mkw 0x02c28141b701a370 0x4ec301c3ff80e3f0

def z1051 : W := mkw 0x02c2c141b783a370 0x0e8301c3ff83e3f0

def z1052 : W := mkw 0x14f7ea0803eed802 0xf7fffe0c03fffc03

def z1053 : W := mkw 0x093d3cbe48305088 0x203c3e3c00700000

def z1054 : W := mkw 0x0011200020207040 0x77bb3180e273fdc0

def z1055 : W := mkw 0x08ffbdfed8305088 0x7ffffffffe73ffcc

def z1056 : W := mkw 0x042c01e8005801aa 0xed7c01fc01fc03ff

def z1057 : W := mkw 0x08ffbdfed8000000 0x10ffffcffc000000

def z1058 : W := mkw 0x04ec00a8035801aa 0xe7fc003c03fc03ff

def z1059 : W := mkw 0x0202c001b783a370 0x5e83c183ff83e3f0

def z1060 : W := mkw 0x011920a1603176cc 0x6fbb01b0e273ffcc

def z1061 : W := mkw 0x0011220000245800 0x77bf3e00027ffc00

def z1062 : W := mkw 0x10f7ea0003eed800 0x12fffe0003fffc00

def z1063 : W := mkw 0x081bbdfed8000000 0x78bbfffffc000000

def z1064 : W := mkw 0x0cffbdfed81001aa 0xfdfffffffd8c03ff

def z1065 : W := mkw 0x12c2c341b7cfab70 0x5ec3c1c3ff8fe3f0

def z1066 : W := mkw 0x8200420124872f75 0x85000000018f1fff

def z1067 : W := mkw 0x14f7eb4803eed922 0xfffffe7c03fffe3f

def z1068 : W := mkw 0x011934b7683176cc 0x7fbbffb3fe73ffcc

def z1069 : W := mkw 0x12f7eb4097eed930 0x7fffffc01ffffff0

def z1070 : W := mkw 0x02c2c001b783a250 0x5ec3c183ff83e3c0

def z1071 : W := mkw 0x08ffbdfed8000000 0xf8fffffffd8c0033

def z1072 : W := mkw 0x08ffbdfedb000000 0x7effffffff800000

def z1073 : W := mkw 0x90f7ea0007eed811 0xf7fffe0003fffc33

def z1074 : W := mkw 0x00c28140b0002040 0x5ac3c1c3fe00e1c0

def z1075 : W := mkw 0x080815fed8000000 0x0844cffffc000000

def z1076 : W := mkw 0x0002941698000000 0x7847fe7ffc000000

def z1077 : W := mkw 0x04ec01e8035801aa 0xffff01ffe3fc03ff

def z1078 : W := mkw 0x00c2854498000000 0x58c7cfcffc000000

def z1079 : W := mkw 0x001920a1203172c8 0x7fbb31b3e273ffcc

def z1080 : W := mkw 0x00e6894090000000 0x58c7cfc3fc000000

def z1081 : W := mkw 0x16ffa9e8b378f1ea 0x02bb0180e270e1c0

def z1082 : W := mkw 0x08ca95fed8000000 0x78c7fffffc000000

def z1083 : W := mkw 0x02c28141b701a370 0x5e8301c3fe03e3f0

def z1084 : W := mkw 0x083d3cbe48000000 0x78fffffffc000000

def z1085 : W := mkw 0x14f7eb4803eed922 0x77fffe0003fffc00

def z1086 : W := mkw 0x02004141b783a370 0x5e8301c3ff83e3f0

def z1087 : W := mkw 0x09ffbdfed830548c 0x7ffffffffe73fc0c

def z1088 : W := mkw 0x10f7ea0003eed800 0xf7fffe0003fffe3f

def z1089 : W := mkw 0x04e40000035801aa 0xeffc007c03fc03ff

def z1090 : W := mkw 0x08ffbdfed8100088 0x79fffffffc70000c

def z1091 : W := mkw 0x02000141b4012370 0x180301c3fc03e3f0

def z1092 : W := mkw 0x10352a00006c5800 0x273c3e00027ffc00

def z1093 : W := mkw 0x08ffbdfed8000000 0xf8fffffffc00023f

def z1094 : W := mkw 0x0000400124832250 0x5e83c183fe03e3c0

def z1095 : W := mkw 0x800056160c860c15 0xed44fe7c1d8c1e3f

def z1096 : W := mkw 0x12f7eb4093eed920 0x77fffe0003fffc00

def z1097 : W := mkw 0x810056176c872e55 0xfd44fe7ffd8f1e3f

def z1098 : W := mkw 0x02c2c141b783a370 0xdec7c1cfff8fe3f3

def z1099 : W := mkw 0x04ec01e8035801aa 0x8afc01fc03fc03ff

def z1100 : W := mkw 0x18f7eb4893eed800 0x77fffe0003fffc00

def z1101 : W := mkw 0x08ffbdfed8100088 0x7afffffffe7001c0

def z1102 : W := mkw 0x00028001b0012240 0x5e83c183fe03e3c0

def z1103 : W := mkw 0x011930b3603176cc 0x17bb3183e273ffcc

def z1104 : W := mkw 0x0dffbdfed878548e 0xf9fffffffc7c1c0f

def z1105 : W := mkw 0x02c2c141b783a774 0x5fc3c1c3ff83fffc

def z1106 : W := mkw 0x08ffbdfedb480120 0x7ffffffffffc03f0

def z1107 : W := mkw 0x82c2c341b787af75 0x5ec3c1c3ff83fff0

def z1108 : W := mkw 0x011930b3603176cc 0x7abb31b3e273fdc0

def z1109 : W := mkw 0x811934b76c3176dd 0x7fbb31b3fe73ffcc

def z1110 : W := mkw 0x0202c141b483a370 0x1003c183fc03e1c0

def z1111 : W := mkw 0x0837bc1ed8000000 0x1007fe0ffc000000

def z1112 : W := mkw 0x08ffbdfedb000120 0x78fffffffd800030

def z1113 : W := mkw 0x0035280000205000 0x77bf3e000273fc00

def z1114 : W := mkw 0x08f7bc16d8000000 0x78fffe7ffc000000

def z1115 : W := mkw 0x08ffbdfed8000404 0x79fffffffc001c0c

def z1116 : W := mkw 0x10112a0000245800 0x77bb3e000273fc00

def z1117 : W := mkw 0x0cec01e8d35801aa 0xeffc01fce3fc03ff

def z1118 : W := mkw 0x040800a0035801aa 0xeffc01fc03fc03ff

def z1119 : W := mkw 0x08f7bc16d8000000 0x10bbfe03fc000000

def z1120 : W := mkw 0x08ffbdfed8205000 0x79fffffffc701c00

def z1121 : W := mkw 0x042c00a80058008a 0xeffc01fc03fc03ff

def z1122 : W := mkw 0x0cffbdfed8000122 0xf8fffffffc000033

def z1123 : W := mkw 0x85ec43e927ff7fff 0xeffc01fc03ffffff

def z1124 : W := mkw 0x001934b648100088 0xfffffffffffc03ff

def z1125 : W := mkw 0x0cffbdfed858008a 0xfdfffffffdfc023f

def z1126 : W := mkw 0x8100420124a77e55 0x85000000018ffe3f

def z1127 : W := mkw 0x02c2c141b783a370 0x5e83c183fe03e3c0

def z1128 : W := mkw 0x08ffbdfed8205000 0x7afffffffe70e000

def z1129 : W := mkw 0x00c2c0012783a250 0x5ec3c1c3ff83e3f0

def z1130 : W := mkw 0x86ec43e927dfafff 0xeffc01fc03ffffff

def z1131 : W := mkw 0x001934b648000000 0x78bbffb3fc000000

def z1132 : W := mkw 0x0000141708010604 0xfd44fe7f1d8f1e3f

def z1133 : W := mkw 0x14ee89e8035881aa 0xeffc01fc03fc03ff

def z1134 : W := mkw 0x10e4420003eed800 0x77fcfe0003fffc00

def z1135 : W := mkw 0x10f52a00036c5800 0x77ff3e0003fffc00

def z1136 : W := mkw 0x810814b76c1126dd 0x080001b3fc0003cc

def z1137 : W := mkw 0x0813bc16d8000000 0x7047fe03fc000000

def z1138 : W := mkw 0x10f7ea0003eed800 0x33bffe00027ffc00

def z1139 : W := mkw 0x02e6c341b7cfab70 0x7fffffc3fffffff0

def z1140 : W := mkw 0x02c2c141b483a250 0x5ec3c1c3fe03e3c0

def z1141 : W := mkw 0x00c2c141b383a240 0x5ec3c1c3ff83e3c0

def z1142 : W := mkw 0x0813bc16d8000000 0x5843fe43fc000000

def z1143 : W := mkw 0x08ffbdfed8000000 0x7efffffffe0003c0

def z1144 : W := mkw 0x02c2c141b783a370 0x7fc3f1c3ff83fff0

def z1145 : W := mkw 0x02c2c141b783a370 0x1843c1c3fd83e3f0

def z1146 : W := mkw 0x16e6cb49b7cfab72 0xdec7cfcfff8fe3f3

def z1147 : W := mkw 0x811934b76c3176dd 0xfffffffffe73ffff

def z1148 : W := mkw 0x8100420124972edd 0x85000000018f1fff

def z1149 : W := mkw 0x0000155698000000 0x7844fffffc000000

def z1150 : W := mkw 0x10f7ea0000eed800 0x71fffe00007ffc00

def z1151 : W := mkw 0x0cffbdfedb58008a 0xfffffffffffc000f

def z1152 : W := mkw 0x011930b3603176cc 0x7fff31ffe273ffcc

def z1153 : W := mkw 0x18ffbdfedb488000 0x78fffffffc000000

def z1154 : W := mkw 0x800056160c860c15 0xf944fe7f1d8c1c3f

def z1155 : W := mkw 0x08ffbdfed8000000 0x18bbfffffc000000

def z1156 : W := mkw 0x811934b76c3176dd 0xffff31ffffffffff

def z1157 : W := mkw 0x0cffbdfedb480122 0x78fffffffc000000

def z1158 : W := mkw 0x860815ffbc1127ff 0x880001fffc0003ff

def z1159 : W := mkw 0x10356a0003eed800 0x777cfe0003fffc00

def z1160 : W := mkw 0x08ffa9e8d0000000 0x78ffffc3fc000000

def z1161 : W := mkw 0x02c2c341b787ab70 0x5ec3ffc3ff83fff0

def z1162 : W := mkw 0x8913fe17fca77e55 0x1003fe03fc03fc00

def z1163 : W := mkw 0x1011620003eed800 0x77fffe0003fffc00

def z1164 : W := mkw 0x04ee81e8035881aa 0xefff01fc03fce3ff

def z1165 : W := mkw 0x02c2c141b483a370 0x58c3c1c3fc03e3f0

def z1166 : W := mkw 0x1013ea0000a6d800 0x77fffe0003fffc00

def z1167 : W := mkw 0x08c28d4498000000 0x58c3cfc3fc000000

def z1168 : W := mkw 0x1013ea0000a6d800 0x313bfe000073fc00

def z1169 : W := mkw 0x8500420127ff7fff 0x8700000003ffffff

def z1170 : W := mkw 0x00ec01e800100088 0xeffc01fc03fc03ff

def z1171 : W := mkw 0x04ec01e8035801aa 0xfffc31fc03ff1fff

def z1172 : W := mkw 0x10f7ea0003eed800 0x7ffffe431ffffc00

def z1173 : W := mkw 0x811934b7683176cd 0xffbb31bfe273ffcf

def z1174 : W := mkw 0x820042012787af75 0x060000000383fff0

def z1175 : W := mkw 0x00f7e80003a2d000 0x77fffe0003f3fc00

def z1176 : W := mkw 0x08ffbdfed8000000 0xf9fffffffc0c000f

def z1177 : W := mkw 0x8600420127dfafff 0x8700000003ffffff

def z1178 : W := mkw 0x0c1bbdfed81001aa 0x9803fffffc0003ff

def z1179 : W := mkw 0x081bbcb6d8000000 0x78fffffffc000000

def z1180 : W := mkw 0x0cffbdfedb5801aa 0xf8fffffffd8c03ff

def z1181 : W := mkw 0x081bbdfed8000000 0x7847fffffc000000

def z1182 : W := mkw 0x00f7a94093480120 0x7fffffc3fffc03f0

def z1183 : W := mkw 0x08dbbdf6d8000000 0x78fbfff3fc000000

def z1184 : W := mkw 0x081bbcb6d8000000 0x10bbff83fc000000

def z1185 : W := mkw 0x04ee81e8035801aa 0xffffc1fc03fc03ff

def z1186 : W := mkw 0x081bbdfed8000000 0x1003ff83fc000000

def z1187 : W := mkw 0x02c2c141b783a370 0x7fc3c1f3ff83e3fc

def z1188 : W := mkw 0x08ffbdfed8000120 0x78fffffffc0003f0

def z1189 : W := mkw 0x02028141b401a370 0x080301c3fc00e3f0

def z1190 : W := mkw 0x800056170c870e15 0xa944fe7f1d8c1e3f

def z1191 : W := mkw 0x011920a1603172c8 0x7fbb3183e273ffc0

def z1192 : W := mkw 0x08ffadecd8000000 0x58ffcfcffc000000

def z1193 : W := mkw 0x890815fffc1126dd 0x880001fffc0003ff

def z1194 : W := mkw 0x8000161608040c05 0xfd44fe7f1d8c1e3f

def z1195 : W := mkw 0x02c2c341b787ab70 0x5fc3c1c3ff8ffff0

def z1196 : W := mkw 0x10f7ea0003eed800 0x317ffe0001fffc00

def z1197 : W := mkw 0x12e6cb41b7cfab70 0x7fffcfc3ffffe3f0

def z1198 : W := mkw 0x04ec01e8035801aa 0xa97c01fc01fc03ff

def z1199 : W := mkw 0x00f7ea0000a65800 0x77fffe0003fffc00

def z1200 : W := mkw 0x1200420127cfab70 0x06000000038fe3f0

def z1201 : W := mkw 0x810814b7681126cd 0x880001bfe00003cf

def z1202 : W := mkw 0x08ffbdfed8000000 0x70ffff83fc000000

def z1203 : W := mkw 0x12f7ea0097eed810 0x77fffe001ffffc00

def z1204 : W := mkw 0x00dbb5f6d8000000 0x78fffffffc000000

def z1205 : W := mkw 0x02e6c149b783a370 0x5ec7c1cfff83e3f0

def z1206 : W := mkw 0x08ffbdfed8000000 0x58fbffc3fc000000

def z1207 : W := mkw 0x011930b3603176cc 0x7ffbf1f3fe73ffcc

def z1208 : W := mkw 0x04ec01e8035801aa 0xfffcfffc03fc03ff

def z1209 : W := mkw 0x12c2cb41b787ab70 0x5ec3cfc3ff83e3f0

def z1210 : W := mkw 0x083fbdfed8000000 0x383ffffffc000000

def z1211 : W := mkw 0x86e6c74c9fce8933 0x8044ce4c1d8c0033

def z1212 : W := mkw 0x08ffbdfed8480000 0x79fffffffc7c0000

def z1213 : W := mkw 0x00000141b0012240 0x5e8301c3fe03e3c0

def z1214 : W := mkw 0x08ffbdfedb685000 0x7ffffffffffffc00

def z1215 : W := mkw 0x04ee89e8035801aa 0xeffccffc03fc03ff

def z1216 : W := mkw 0x06e6c149b7cba372 0xffc7c1ffff8fe3ff

def z1217 : W := mkw 0x10f7ea0003eed800 0x56fbfe0003f3fc00

def z1218 : W := mkw 0x0affbdfedb008120 0x78fffffffc000000

def z1219 : W := mkw 0x020040012783a370 0x5ec3c1c3ff83e3f0

def z1220 : W := mkw 0x04ec01e8035801aa 0xa77c007c03fc03ff

def z1221 : W := mkw 0x08d3bc16d8000000 0x50c3fe03fc000000

def z1222 : W := mkw 0x0813bc16d8000000 0x3007fe3ffc000000

def z1223 : W := mkw 0x10356a0000eed800 0x213c3e00007ffc00

def z1224 : W := mkw 0x00c28141b3012360 0x5ec3c1c3ff83e3f0

def z1225 : W := mkw 0x02e6c941b783a370 0x5ec7cfc3ff83e3f0

def z1226 : W := mkw 0x011930b3603176cc 0x7ffb31f3e3f3fffc

def z1227 : W := mkw 0x0813bc16d8000000 0x1803fe7ffc000000

def z1228 : W := mkw 0x08ffbdfedb580088 0x7ffffffffffc03cc

def z1229 : W := mkw 0x12e6cb4093ce8920 0x0044ce00018c0000

def z1230 : W := mkw 0x02c2c141b783a370 0x12c3c1c3ff83e1f0

def z1231 : W := mkw 0x10f7ea0003eed800 0x7ffffe3003fffe0c

def z1232 : W := mkw 0x10f7ea0003eed800 0xf7fffe4c03fffc33

def z1233 : W := mkw 0x0813bc16d8205000 0x1003fe03fc03fc00

def z1234 : W := mkw 0x0cffbdfed858008a 0xfffffffffe7c03cf

def z1235 : W := mkw 0x04ec01e8035801aa 0xfffcc1ff1ffc03ff

def z1236 : W := mkw 0x08f7bc16db480000 0x77fffe03fffc0000

def z1237 : W := mkw 0x0813bc16d8205000 0x77bbfe03fe73fc00

def z1238 : W := mkw 0x081935fed8000000 0x78fffffffc000000

def z1239 : W := mkw 0x011934b7683176cc 0xffffffffffffffff

def z1240 : W := mkw 0x0ce68d4c9b480122 0xdec7cfcfff8c03f3

def z1241 : W := mkw 0x08f7bd5ed8000000 0x7847fe7ffc000000

def z1242 : W := mkw 0x1200420124a7fa50 0x000000000003fc00

def z1243 : W := mkw 0x011930b3603176cc 0x0fbb01b3e273ffcc

def z1244 : W := mkw 0x00c2c141b4832250 0x5ec3c1c3ff83e3f0

def z1245 : W := mkw 0x08f7bc16d8000000 0x1047fe03fc000000

def z1246 : W := mkw 0x10f7ea0003eed800 0x17bbfe0003fffc00

def z1247 : W := mkw 0x0202c141b483a370 0x5c43c1c3fd83e3f0

def z1248 : W := mkw 0x0cffbdfedb480122 0xfdfffffffd8c023f

def z1249 : W := mkw 0x800056170c870e15 0xfdc7fffffd8f1e3f

def z1250 : W := mkw 0x02c28140b300a160 0x0a8301c3fe00e1c0

def z1251 : W := mkw 0x0813bc16d8000000 0x7803fe33fc000000

def z1252 : W := mkw 0x08e68d4c98000000 0x0844cfcffc000000

def z1253 : W := mkw 0x02e6c141b783a370 0x7effc1c3ff83e3f0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkA : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z1,z2,z3,z4,z5,z6]),(0,[z0,z1,z2,z3,z7,z4,z6]),(0,[z1,z2,z3,z4,z5,z6,z8]),(0,[z1,z9,z3,z4,z5,z6,z10]),(0,[z11,z12,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z13,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z14]),(0,[z15,z2,z3,z4,z5,z6,z16])],[(0,[z1,z2,z17,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z18,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z19]),(0,[z20,z1,z2,z3,z21,z5,z6]),(0,[z22,z23,z1,z2,z3,z4,z6]),(0,[z24,z1,z2,z3,z4,z6,z16]),(0,[z1,z2,z3,z4,z25,z5,z6]),(0,[z1,z2,z26,z3,z4,z27,z6]),(0,[z1,z2,z3,z4,z5,z28,z6]),(0,[z22,z1,z2,z3,z4,z5,z29])],[(0,[z1,z2,z30,z3,z21,z5,z6]),(0,[z31,z1,z2,z3,z4,z5,z6])],[(0,[z32,z1,z2,z3,z4,z5,z6]),(1,[z1,z33,z3,z4,z5,z34]),(1,[z1,z35,z3,z4,z5,z6]),(0,[z1,z2,z3,z36,z4,z5,z6])],[(0,[z37,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z38,z6]),(0,[z39,z1,z2,z3,z5,z40,z6]),(0,[z41,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z42,z5,z28,z6]),(0,[z1,z2,z3,z21,z5,z6,z43])],[(0,[z20,z2,z3,z4,z44,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z45]),(0,[z1,z2,z3,z46,z4,z5,z6]),(0,[z1,z2,z47,z3,z4,z5,z6]),(0,[z1,z2,z3,z48,z4,z5,z6]),(0,[z1,z49,z2,z3,z4,z5,z6])],[(0,[z50,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z51,z42,z5,z6]),(0,[z1,z2,z3,z4,z5,z52,z6])]],
   [[(0,[z53,z1,z2,z4,z5,z28,z6]),(0,[z54,z1,z2,z3,z55,z5,z6])],[(0,[z1,z2,z56,z3,z4,z5,z6]),(0,[z57,z1,z2,z3,z4,z5,z6]),(0,[z58,z1,z2,z4,z42,z5,z6]),(0,[z1,z2,z3,z4,z5,z59,z6])],[(0,[z1,z2,z60,z3,z4,z5,z6]),(0,[z2,z3,z4,z44,z5,z6,z16]),(0,[z1,z2,z3,z21,z5,z28,z6]),(1,[z61,z2,z3,z4,z5,z6]),(0,[z62,z1,z2,z3,z5,z63,z6]),(1,[z64,z2,z3,z4,z5,z6])],[(0,[z65,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z66]),(0,[z67,z1,z2,z3,z42,z5,z6]),(0,[z22,z1,z2,z3,z21,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z68]),(0,[z54,z69,z1,z2,z3,z5,z6]),(0,[z70,z1,z2,z3,z4,z5,z6]),(0,[z71,z1,z2,z3,z42,z5,z6])],[(0,[z1,z2,z3,z72,z42,z5,z6]),(0,[z1,z33,z3,z4,z5,z73,z6]),(0,[z1,z2,z3,z74,z21,z5,z6]),(1,[z1,z3,z4,z5,z6,z75]),(0,[z22,z1,z76,z3,z4,z5,z6])],[(1,[z37,z30,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z77,z6]),(0,[z78,z1,z2,z4,z5,z28,z6]),(0,[z2,z3,z4,z5,z79,z6,z16]),(0,[z1,z2,z3,z4,z80,z5,z6]),(0,[z1,z2,z3,z4,z5,z81,z6]),(0,[z1,z2,z3,z4,z5,z82,z6]),(0,[z83,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z84,z5,z6])],[(0,[z1,z85,z2,z3,z42,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z86]),(0,[z1,z2,z3,z4,z5,z6,z87])]],
   [[(0,[z54,z1,z2,z3,z44,z5,z6]),(0,[z1,z2,z3,z4,z5,z88,z6]),(0,[z1,z2,z89,z3,z4,z5,z6]),(0,[z15,z1,z2,z3,z4,z5,z16]),(0,[z1,z2,z3,z90,z4,z5,z6]),(0,[z1,z2,z91,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z92,z6]),(0,[z1,z2,z3,z4,z5,z93,z6]),(0,[z94,z1,z2,z3,z4,z5,z6]),(0,[z67,z1,z2,z3,z4,z5,z6]),(0,[z95,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z96,z6]),(0,[z1,z2,z3,z4,z5,z97,z6])],[(0,[z1,z85,z2,z3,z4,z98,z6]),(0,[z99,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z100])],[(0,[z1,z2,z3,z72,z4,z5,z6]),(0,[z20,z39,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z16]),(0,[z1,z2,z3,z4,z101,z5,z6])],[(0,[z39,z2,z3,z102,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z103]),(0,[z104,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z42,z5,z96,z6])],[(0,[z1,z85,z2,z3,z4,z5,z6])],[(0,[z37,z105,z2,z3,z4,z5,z6]),(0,[z106,z1,z3,z4,z44,z5,z6]),(0,[z107,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z42,z5,z6,z16]),(0,[z108,z1,z9,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z109,z5,z6]),(0,[z1,z2,z3,z42,z5,z6,z29])],[(1,[z1,z2,z3,z4,z5,z110]),(0,[z111,z1,z2,z3,z5,z6,z16]),(0,[z1,z2,z21,z4,z42,z5,z6]),(0,[z112,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z113]),(0,[z62,z1,z2,z3,z4,z5,z114]),(0,[z115,z1,z2,z3,z4,z5,z6])]],
   [[(0,[z116,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z117,z5,z6]),(0,[z1,z2,z3,z4,z5,z118,z6]),(0,[z1,z2,z3,z7,z42,z5,z6])],[(0,[z53,z1,z2,z72,z4,z5,z6]),(0,[z15,z1,z2,z3,z21,z5,z6]),(0,[z1,z2,z3,z3,z21,z5,z6]),(0,[z1,z2,z3,z4,z119,z5,z6])],[(0,[z1,z120,z3,z121,z4,z5,z6]),(0,[z2,z3,z102,z4,z44,z5,z6]),(0,[z1,z2,z3,z4,z122,z5,z6]),(0,[z123,z1,z2,z3,z4,z5,z6]),(0,[z69,z1,z2,z3,z4,z55,z6])],[(0,[z0,z2,z3,z4,z5,z124,z6]),(0,[z1,z2,z3,z21,z5,z6,z16]),(0,[z1,z2,z3,z21,z5,z6,z29])],[(0,[z1,z2,z30,z3,z42,z5,z6]),(0,[z125,z1,z2,z3,z4,z5,z6]),(0,[z1,z85,z2,z3,z4,z126,z6]),(1,[z2,z3,z4,z5,z127,z6]),(0,[z1,z2,z4,z27,z5,z96,z6]),(0,[z1,z128,z2,z3,z4,z5,z6])],[],[(0,[z129,z1,z2,z3,z4,z5,z6]),(0,[z130,z1,z2,z3,z4,z5,z6]),(0,[z1,z131,z120,z3,z4,z5,z6]),(0,[z0,z1,z2,z3,z4,z96,z6]),(0,[z1,z2,z3,z132,z4,z5,z6]),(0,[z133,z1,z2,z3,z4,z5,z6]),(0,[z134,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z135,z4,z42,z5,z6]),(0,[z1,z2,z3,z4,z136,z5,z6]),(0,[z1,z2,z3,z4,z5,z137,z6]),(0,[z1,z2,z3,z7,z4,z5,z6])],[(0,[z138,z1,z2,z3,z4,z5,z6]),(0,[z53,z1,z2,z3,z21,z5,z6]),(0,[z78,z1,z2,z72,z4,z5,z6]),(0,[z54,z1,z2,z3,z102,z5,z6]),(0,[z1,z2,z3,z139,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z140]),(0,[z1,z2,z3,z4,z141,z5,z6]),(0,[z1,z2,z142,z3,z4,z5,z6]),(0,[z1,z2,z143,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z144]),(0,[z1,z2,z3,z145,z4,z5,z6])]],
   [[(1,[z1,z2,z3,z146,z5,z6]),(0,[z1,z2,z3,z4,z5,z147,z6]),(0,[z1,z2,z3,z4,z148,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z149]),(0,[z1,z2,z150,z3,z4,z5,z6])],[(0,[z105,z1,z30,z3,z4,z5,z6]),(0,[z1,z33,z3,z151,z4,z5,z6]),(0,[z1,z9,z2,z3,z21,z5,z6]),(0,[z1,z2,z3,z4,z152,z5,z6])],[(0,[z1,z2,z30,z3,z4,z5,z6]),(0,[z153,z1,z2,z3,z4,z5,z16]),(0,[z1,z2,z3,z154,z4,z5,z6]),(1,[z1,z2,z3,z155,z5,z6]),(0,[z1,z2,z3,z4,z5,z156,z6])],[(0,[z37,z1,z30,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z157,z6]),(0,[z1,z158,z9,z3,z4,z5,z6]),(0,[z69,z1,z2,z3,z21,z5,z6]),(0,[z1,z159,z2,z3,z4,z5,z6]),(0,[z1,z2,z160,z3,z4,z5,z6])],[(0,[z37,z2,z3,z4,z161,z5,z6]),(0,[z1,z2,z120,z3,z21,z5,z6]),(0,[z162,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z34,z79]),(0,[z54,z1,z3,z4,z5,z6,z10]),(0,[z1,z2,z3,z4,z5,z163,z6]),(0,[z1,z33,z3,z164,z4,z5,z6]),(0,[z1,z2,z3,z165,z4,z5,z6]),(0,[z1,z2,z166,z3,z21,z5,z6])],[(0,[z167,z1,z2,z3,z4,z5,z6]),(0,[z78,z1,z2,z3,z21,z5,z6]),(0,[z1,z168,z2,z3,z169,z5,z6]),(0,[z1,z33,z2,z3,z4,z5,z34]),(0,[z1,z2,z3,z4,z5,z170,z6]),(0,[z1,z2,z171,z4,z5,z28,z6])],[(0,[z172,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z173,z5,z6]),(0,[z1,z2,z3,z4,z55,z5,z6])]],
   [[(0,[z1,z2,z174,z3,z4,z5,z6]),(0,[z1,z175,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z21,z148,z5,z6]),(0,[z176,z1,z2,z3,z4,z5,z6]),(0,[z177,z1,z2,z3,z4,z5,z6])],[(0,[z105,z1,z3,z4,z5,z73,z6]),(0,[z178,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z179,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z180,z6]),(0,[z1,z2,z171,z3,z155,z5,z6])],[(0,[z1,z2,z3,z21,z5,z124,z6]),(0,[z1,z2,z3,z181,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z73,z6]),(0,[z1,z2,z3,z42,z55,z5,z6]),(0,[z182,z1,z2,z3,z4,z5,z6]),(1,[z1,z2,z3,z183,z5,z6]),(1,[z1,z2,z26,z4,z27,z6]),(0,[z22,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z184,z3,z4,z5,z6]),(0,[z185,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z186,z6,z29])],[(1,[z111,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z74,z4,z5,z6]),(0,[z1,z9,z33,z3,z4,z5,z6]),(0,[z1,z2,z187,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z27,z188,z6])],[(0,[z1,z2,z3,z4,z5,z189,z6]),(0,[z108,z1,z2,z3,z4,z190,z6]),(0,[z1,z2,z3,z42,z5,z73,z6]),(0,[z1,z2,z3,z4,z5,z191,z6]),(0,[z11,z1,z2,z3,z192,z5,z6])],[(0,[z193,z1,z2,z3,z4,z5,z6]),(1,[z106,z1,z3,z4,z5,z6]),(0,[z1,z2,z194,z3,z4,z5,z6]),(1,[z195,z1,z3,z4,z73,z6]),(0,[z1,z2,z3,z4,z196,z5,z6]),(1,[z1,z197,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z198,z5,z186])],[(0,[z1,z2,z3,z199,z4,z5,z6]),(0,[z1,z2,z3,z4,z44,z5,z6]),(1,[z1,z2,z3,z5,z6,z200]),(0,[z1,z2,z3,z4,z201,z5,z6]),(0,[z1,z2,z3,z21,z55,z5,z6]),(0,[z1,z202,z2,z3,z4,z5,z6]),(0,[z62,z1,z2,z3,z7,z5,z6])]],
   [[(0,[z1,z2,z3,z4,z203,z5,z6]),(0,[z71,z1,z2,z3,z4,z96,z6])],[(0,[z204,z1,z2,z3,z4,z5,z6]),(0,[z205,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z206,z6])],[(1,[z1,z3,z121,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z207,z6]),(0,[z15,z1,z2,z3,z42,z5,z6]),(0,[z153,z2,z3,z4,z5,z79,z6]),(0,[z1,z2,z3,z21,z5,z73,z6]),(0,[z1,z2,z3,z3,z42,z5,z6])],[(0,[z37,z1,z2,z3,z4,z5,z208]),(0,[z1,z2,z3,z4,z5,z98,z6]),(0,[z1,z2,z3,z4,z209,z5,z6]),(0,[z1,z2,z3,z4,z5,z210,z6]),(0,[z1,z2,z211,z3,z4,z5,z6]),(0,[z0,z1,z2,z3,z212,z5,z6]),(0,[z1,z213,z2,z3,z4,z5,z6]),(1,[z1,z9,z135,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z214,z6]),(0,[z11,z1,z2,z3,z4,z5,z215]),(1,[z1,z2,z3,z216,z5,z6]),(0,[z217,z1,z2,z3,z4,z5,z6])],[],[(0,[z23,z1,z2,z3,z4,z27,z6]),(0,[z1,z2,z218,z3,z4,z5,z6]),(0,[z1,z2,z219,z3,z4,z5,z6]),(1,[z1,z2,z3,z21,z5,z6])],[(0,[z62,z1,z168,z2,z3,z5,z6]),(0,[z71,z1,z2,z3,z21,z5,z6]),(0,[z11,z1,z2,z4,z5,z6,z215]),(0,[z1,z2,z3,z4,z5,z220,z6]),(0,[z1,z2,z3,z4,z5,z6,z221])],[(0,[z1,z2,z3,z21,z44,z5,z6]),(0,[z0,z1,z2,z3,z4,z73,z6]),(0,[z1,z2,z3,z21,z201,z5,z6]),(1,[z1,z76,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z222])]],
   [[(0,[z1,z2,z3,z223,z4,z5,z6]),(0,[z1,z2,z3,z3,z4,z5,z6]),(0,[z53,z1,z2,z3,z42,z5,z6]),(0,[z1,z2,z120,z3,z4,z117,z6]),(1,[z1,z224,z3,z4,z5,z6]),(0,[z15,z1,z2,z3,z4,z5,z6]),(1,[z15,z2,z3,z4,z5,z16]),(0,[z1,z2,z3,z4,z5,z225,z6])],[(0,[z226,z1,z2,z3,z4,z5,z6])],[(0,[z227,z1,z2,z3,z4,z5,z6]),(0,[z1,z9,z2,z3,z42,z5,z6]),(0,[z1,z228,z2,z3,z4,z5,z6]),(0,[z1,z2,z171,z3,z216,z5,z6]),(0,[z1,z2,z3,z4,z5,z229,z6])],[(0,[z1,z230,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z6]),(0,[z1,z231,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z232]),(0,[z1,z2,z3,z233,z5,z40,z6])],[(0,[z1,z2,z3,z4,z5,z234,z6]),(0,[z1,z2,z3,z4,z235,z5,z6]),(0,[z69,z1,z2,z3,z42,z5,z6]),(0,[z1,z2,z171,z3,z21,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z236])],[(0,[z105,z1,z3,z151,z4,z5,z6]),(0,[z1,z2,z120,z3,z42,z5,z6]),(0,[z237,z1,z2,z3,z4,z5,z10]),(0,[z1,z2,z3,z238,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z239,z6]),(0,[z1,z2,z166,z3,z42,z5,z6]),(1,[z1,z2,z166,z21,z5,z6]),(1,[z1,z2,z3,z240,z5,z6]),(1,[z1,z2,z3,z233,z5,z40]),(1,[z1,z2,z3,z4,z198,z186])],[(0,[z241,z1,z2,z3,z4,z5,z6]),(0,[z53,z1,z2,z3,z4,z5,z6]),(0,[z78,z1,z2,z3,z42,z5,z6]),(0,[z62,z54,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z5,z242,z6]),(0,[z243,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z244,z6]),(0,[z1,z2,z3,z4,z55,z188,z6]),(0,[z1,z2,z3,z4,z5,z245,z6])],[(0,[z62,z20,z1,z2,z3,z5,z6]),(0,[z20,z1,z2,z3,z5,z40,z6]),(0,[z1,z2,z3,z4,z5,z6,z246]),(0,[z1,z2,z3,z247,z4,z5,z6])]],
   [[(0,[z105,z1,z3,z164,z4,z5,z6]),(1,[z1,z2,z3,z4,z248,z6]),(1,[z1,z2,z3,z249,z5,z6]),(1,[z250,z1,z3,z4,z5,z6]),(0,[z1,z9,z2,z3,z4,z5,z6]),(0,[z251,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z252]),(0,[z1,z2,z3,z4,z5,z6,z43]),(0,[z253,z1,z2,z3,z4,z5,z6])],[],[(0,[z1,z2,z3,z4,z254,z5,z6]),(0,[z1,z2,z3,z4,z5,z255,z6]),(0,[z1,z2,z3,z4,z5,z256,z6]),(0,[z1,z158,z3,z151,z4,z5,z6]),(0,[z1,z2,z257,z3,z4,z5,z6]),(0,[z1,z158,z3,z4,z5,z6,z10]),(1,[z58,z1,z2,z42,z5,z6]),(0,[z69,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z258,z5,z6])],[(0,[z1,z2,z120,z3,z4,z5,z6]),(0,[z1,z2,z166,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z259,z6]),(0,[z1,z2,z3,z55,z5,z63,z6])],[(0,[z260,z1,z2,z3,z4,z5,z6]),(0,[z78,z1,z2,z3,z4,z5,z6]),(1,[z39,z2,z3,z102,z5,z6]),(0,[z1,z2,z3,z4,z5,z261,z6]),(0,[z1,z2,z262,z3,z4,z5,z6])],[(0,[z237,z105,z1,z3,z4,z5,z6]),(0,[z39,z153,z2,z3,z4,z5,z6]),(0,[z54,z1,z2,z3,z21,z5,z6]),(0,[z1,z2,z3,z4,z263,z5,z6])],[(0,[z1,z2,z3,z21,z102,z5,z6]),(0,[z1,z2,z3,z4,z264,z5,z6]),(0,[z1,z2,z265,z3,z4,z5,z6]),(0,[z1,z9,z2,z151,z4,z5,z6]),(0,[z1,z3,z151,z4,z5,z73,z6]),(0,[z1,z2,z3,z169,z42,z5,z6]),(0,[z1,z2,z266,z3,z4,z5,z6]),(1,[z1,z158,z3,z4,z188,z6]),(0,[z11,z1,z2,z3,z4,z5,z28])],[(0,[z1,z2,z3,z4,z5,z6,z267]),(0,[z1,z2,z3,z268,z21,z5,z6])]],
   [[(0,[z11,z78,z1,z2,z4,z5,z6]),(0,[z1,z2,z135,z3,z269,z5,z6]),(0,[z1,z2,z3,z4,z5,z270,z6]),(0,[z271,z1,z2,z3,z4,z5,z6])],[(1,[z1,z2,z3,z4,z117,z6]),(0,[z1,z2,z3,z4,z5,z272,z6]),(0,[z1,z2,z3,z4,z5,z34,z16]),(0,[z1,z2,z3,z4,z273,z5,z6]),(0,[z71,z1,z274,z3,z4,z5,z6])],[(0,[z1,z1,z2,z3,z4,z5,z6]),(0,[z53,z2,z3,z72,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z275,z6]),(0,[z1,z2,z3,z276,z4,z5,z6]),(0,[z1,z2,z135,z3,z277,z5,z6]),(0,[z22,z1,z2,z3,z4,z6,z29]),(0,[z1,z2,z3,z4,z5,z6,z278])],[],[(0,[z1,z2,z3,z4,z5,z6,z279]),(0,[z1,z168,z2,z3,z164,z5,z6])],[(1,[z1,z2,z3,z280,z5,z6]),(0,[z1,z2,z281,z3,z4,z5,z6]),(0,[z71,z1,z2,z3,z282,z5,z6]),(0,[z1,z2,z3,z216,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z283])],[(0,[z284,z1,z2,z3,z4,z5,z6]),(1,[z1,z2,z3,z42,z5,z6]),(0,[z285,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z36,z198,z5,z6])],[(0,[z1,z2,z3,z4,z146,z5,z6]),(1,[z1,z2,z3,z4,z190,z6]),(0,[z286,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z287,z3,z4,z5,z6]),(0,[z288,z1,z2,z3,z4,z5,z6])]],
   [[(0,[z78,z2,z3,z4,z5,z6,z16]),(0,[z39,z1,z2,z3,z44,z5,z6]),(0,[z54,z1,z33,z3,z4,z5,z6])],[(0,[z1,z2,z289,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z290,z6]),(0,[z291,z1,z2,z3,z4,z5,z6]),(1,[z1,z128,z3,z4,z5,z6]),(1,[z1,z2,z3,z4,z292,z6]),(0,[z1,z2,z3,z4,z155,z5,z6]),(0,[z69,z1,z2,z3,z5,z63,z6])],[(0,[z293,z1,z2,z3,z4,z5,z6]),(0,[z294,z1,z2,z3,z4,z5,z6]),(0,[z23,z1,z2,z3,z4,z186,z6]),(0,[z1,z2,z3,z4,z295,z5,z6]),(0,[z1,z2,z3,z42,z5,z63,z6]),(0,[z1,z296,z2,z3,z4,z5,z6])],[],[(1,[z1,z2,z3,z4,z5,z6]),(0,[z54,z1,z3,z4,z169,z5,z6]),(0,[z1,z33,z3,z4,z5,z34,z6]),(0,[z297,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z298])],[(1,[z1,z168,z3,z164,z5,z6]),(0,[z1,z2,z171,z3,z42,z5,z6]),(0,[z71,z1,z2,z3,z4,z5,z6])],[(0,[z153,z2,z3,z72,z4,z5,z6]),(0,[z108,z1,z2,z3,z21,z5,z6]),(0,[z1,z299,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z188,z63,z6]),(0,[z1,z2,z3,z4,z5,z6,z300]),(1,[z1,z2,z3,z301,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z29]),(0,[z1,z2,z3,z4,z5,z6,z302])],[(0,[z2,z3,z72,z4,z5,z6,z16]),(0,[z303,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z21,z5,z63,z6]),(0,[z1,z304,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z305,z6]),(0,[z1,z2,z3,z4,z5,z6,z114])]],
   [[(0,[z1,z2,z3,z4,z306,z5,z6]),(0,[z307,z1,z2,z3,z4,z5,z6]),(0,[z1,z9,z135,z3,z4,z5,z6]),(0,[z1,z168,z2,z3,z5,z40,z6]),(0,[z1,z2,z3,z4,z27,z5,z6]),(0,[z308,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z197,z3,z4,z5,z6]),(0,[z1,z2,z3,z233,z4,z5,z40])],[(0,[z1,z2,z3,z4,z5,z309,z6]),(0,[z1,z2,z3,z4,z183,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z310])],[(0,[z1,z3,z151,z4,z5,z6,z10]),(1,[z1,z2,z3,z4,z311,z6]),(0,[z1,z312,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z42,z5,z6,z114]),(0,[z1,z2,z3,z4,z5,z313,z6])],[(0,[z1,z2,z3,z4,z5,z6,z314]),(0,[z1,z2,z3,z4,z315,z5,z6]),(0,[z1,z33,z2,z3,z42,z5,z6]),(0,[z1,z2,z3,z42,z27,z5,z6]),(0,[z1,z2,z171,z3,z4,z5,z6]),(0,[z1,z2,z3,z316,z4,z5,z6]),(1,[z115,z2,z3,z4,z5,z6])],[(1,[z53,z2,z72,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z317,z6]),(0,[z318,z1,z2,z3,z21,z5,z6])],[(0,[z1,z2,z3,z4,z5,z319,z6]),(0,[z1,z2,z3,z320,z4,z5,z6]),(0,[z69,z23,z1,z2,z3,z4,z6]),(0,[z321,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z6,z68,z16]),(0,[z322,z1,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z127,z73,z6])],[(0,[z1,z2,z3,z323,z4,z5,z6]),(0,[z0,z153,z2,z3,z4,z5,z6]),(0,[z324,z1,z2,z3,z4,z5,z6]),(0,[z54,z1,z2,z3,z42,z5,z6]),(0,[z195,z1,z2,z3,z4,z188,z6]),(0,[z1,z2,z3,z4,z55,z73,z6]),(1,[z237,z1,z3,z4,z5,z10]),(0,[z1,z2,z3,z4,z5,z6,z200]),(0,[z325,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z326]),(1,[z1,z2,z3,z5,z327,z6])],[(0,[z39,z1,z2,z3,z102,z5,z6]),(0,[z1,z2,z3,z273,z42,z5,z6]),(0,[z1,z2,z3,z21,z5,z6,z114])]],
   [[(0,[z328,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z329,z5,z6]),(0,[z1,z2,z3,z21,z27,z5,z6]),(0,[z330,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z331,z6])],[(0,[z105,z1,z9,z3,z4,z5,z6]),(0,[z332,z1,z2,z3,z4,z5,z6]),(0,[z23,z1,z2,z3,z4,z161,z6]),(0,[z243,z2,z3,z4,z5,z73,z6]),(0,[z333,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z136,z42,z5,z6])],[(0,[z1,z2,z3,z4,z5,z334,z6]),(0,[z1,z2,z3,z151,z21,z5,z6])],[(0,[z1,z158,z2,z3,z21,z5,z6]),(0,[z1,z3,z4,z5,z34,z6,z10]),(0,[z1,z2,z3,z4,z5,z335,z6])],[(0,[z54,z1,z2,z3,z4,z5,z6]),(0,[z336,z1,z2,z3,z4,z5,z6])],[(0,[z1,z337,z2,z3,z4,z5,z6]),(0,[z338,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z124,z6]),(0,[z1,z2,z4,z5,z6,z339,z16]),(1,[z153,z2,z3,z4,z5,z79]),(0,[z340,z1,z2,z3,z4,z5,z6]),(0,[z195,z1,z158,z3,z4,z5,z6])],[(0,[z1,z2,z3,z268,z4,z5,z6]),(0,[z22,z0,z1,z2,z3,z4,z6]),(0,[z62,z1,z2,z3,z233,z5,z6])],[(0,[z341,z1,z2,z3,z4,z5,z6]),(0,[z342,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z343,z4,z5,z6]),(0,[z344,z1,z2,z3,z4,z5,z6]),(0,[z1,z35,z2,z3,z4,z5,z6])]],
   [[(0,[z1,z2,z3,z4,z5,z345,z6]),(0,[z1,z2,z3,z42,z5,z124,z6]),(0,[z250,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z346]),(0,[z1,z2,z3,z4,z347,z5,z6])],[],[(0,[z1,z2,z348,z3,z4,z5,z6]),(0,[z349,z1,z2,z3,z4,z5,z6]),(0,[z54,z1,z2,z3,z4,z311,z6])],[(0,[z350,z1,z2,z3,z4,z5,z6]),(0,[z1,z351,z2,z3,z4,z5,z6]),(0,[z1,z352,z2,z3,z4,z5,z6]),(0,[z195,z1,z2,z3,z21,z5,z6]),(0,[z1,z2,z3,z4,z73,z96,z6]),(0,[z1,z353,z2,z3,z42,z5,z6]),(0,[z1,z2,z3,z240,z4,z5,z6]),(0,[z1,z2,z354,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z355,z5,z6]),(0,[z1,z2,z3,z42,z161,z5,z6]),(0,[z1,z2,z3,z21,z21,z5,z6])],[(0,[z39,z2,z3,z4,z5,z6,z16]),(1,[z1,z2,z3,z4,z6,z68])],[(0,[z37,z1,z3,z4,z5,z73,z6]),(0,[z1,z2,z3,z280,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z356,z6]),(0,[z153,z1,z2,z3,z21,z5,z6]),(0,[z1,z2,z3,z269,z4,z5,z6]),(0,[z1,z158,z33,z3,z4,z5,z6])],[(0,[z1,z2,z3,z357,z4,z5,z6]),(0,[z54,z105,z1,z3,z4,z5,z6]),(0,[z1,z358,z2,z3,z4,z5,z6]),(0,[z108,z1,z2,z3,z42,z5,z6]),(0,[z1,z2,z3,z359,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z360]),(0,[z22,z1,z2,z3,z4,z198,z6])]],
   [[(0,[z105,z1,z3,z4,z5,z34,z6]),(0,[z0,z1,z2,z3,z4,z27,z6]),(0,[z108,z1,z2,z135,z4,z5,z6]),(0,[z1,z2,z3,z42,z5,z6,z215]),(0,[z1,z2,z3,z4,z5,z6,z361])],[(0,[z1,z2,z362,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z363,z6]),(0,[z1,z364,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z365,z6]),(0,[z1,z2,z3,z21,z161,z5,z6]),(0,[z1,z353,z2,z3,z4,z5,z6]),(1,[z1,z2,z218,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z34,z6]),(0,[z1,z2,z3,z4,z5,z6,z366])],[(0,[z153,z2,z3,z4,z44,z5,z6]),(0,[z0,z1,z2,z3,z4,z124,z6]),(0,[z1,z2,z3,z4,z5,z367,z6]),(0,[z368,z1,z2,z3,z5,z73,z6]),(0,[z1,z2,z3,z4,z5,z369,z6]),(0,[z1,z2,z3,z4,z5,z6,z370]),(0,[z1,z2,z3,z4,z371,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z372])],[(0,[z373,z1,z2,z3,z4,z5,z6]),(0,[z374,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z26,z3,z21,z5,z6]),(0,[z64,z1,z2,z3,z4,z5,z6]),(0,[z1,z375,z2,z3,z4,z5,z6])],[(0,[z0,z69,z1,z2,z3,z4,z6]),(0,[z1,z2,z3,z42,z5,z34,z6]),(0,[z11,z61,z2,z3,z4,z5,z6])],[(0,[z108,z1,z2,z3,z4,z5,z6]),(0,[z318,z1,z2,z3,z42,z5,z6]),(0,[z1,z2,z3,z42,z5,z6,z370]),(0,[z1,z2,z3,z21,z5,z6,z215])],[(0,[z37,z54,z1,z3,z4,z5,z6]),(0,[z105,z1,z2,z3,z280,z5,z6]),(1,[z1,z2,z3,z4,z203,z6]),(0,[z1,z2,z3,z376,z4,z5,z6]),(0,[z377,z1,z2,z3,z4,z5,z6]),(0,[z378,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z379,z4,z5,z6]),(0,[z69,z1,z2,z3,z7,z5,z6]),(0,[z380,z1,z2,z3,z4,z5,z6])],[(0,[z1,z168,z3,z164,z4,z5,z6]),(0,[z1,z2,z3,z4,z381,z5,z6]),(0,[z1,z2,z3,z198,z5,z327,z6])]],
   [[(0,[z382,z1,z2,z3,z4,z5,z6]),(0,[z1,z158,z3,z4,z188,z5,z6]),(0,[z71,z1,z2,z26,z4,z5,z6]),(0,[z1,z2,z3,z4,z27,z6,z29]),(0,[z11,z1,z128,z3,z4,z5,z6]),(0,[z11,z1,z2,z3,z4,z292,z6])],[(0,[z1,z2,z383,z3,z4,z5,z6]),(0,[z1,z2,z3,z21,z5,z34,z6]),(0,[z1,z2,z3,z4,z384,z5,z6]),(0,[z1,z2,z3,z4,z5,z385,z6])],[(0,[z1,z2,z3,z386,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z387]),(0,[z1,z2,z3,z4,z5,z6,z75])],[(0,[z318,z1,z2,z3,z4,z5,z6]),(0,[z1,z3,z4,z5,z6,z103,z16]),(0,[z108,z1,z2,z151,z4,z5,z6]),(0,[z1,z2,z3,z151,z42,z5,z6]),(0,[z1,z3,z4,z5,z73,z6,z10]),(0,[z1,z2,z3,z4,z5,z388,z6]),(0,[z1,z2,z26,z3,z240,z5,z6]),(0,[z389,z1,z2,z3,z4,z5,z6])],[(0,[z1,z390,z2,z3,z4,z5,z6]),(1,[z1,z2,z3,z4,z25,z6]),(0,[z1,z158,z2,z3,z42,z5,z6]),(0,[z1,z2,z3,z4,z5,z391,z6]),(0,[z392,z1,z2,z3,z4,z5,z6])],[(0,[z1,z393,z2,z3,z4,z5,z6]),(0,[z69,z1,z168,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z42,z5,z6]),(0,[z394,z1,z2,z3,z4,z5,z6])],[(0,[z395,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z208,z6]),(0,[z396,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z397]),(0,[z398,z1,z2,z3,z4,z44,z6]),(0,[z1,z2,z3,z4,z399,z5,z6]),(0,[z1,z9,z2,z135,z4,z5,z6]),(0,[z400,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z164,z42,z5,z6]),(0,[z1,z2,z3,z401,z4,z5,z6]),(0,[z195,z1,z2,z3,z4,z73,z6]),(0,[z1,z2,z3,z4,z402,z5,z6])],[(0,[z403,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z42,z5,z404,z6]),(0,[z1,z2,z3,z21,z381,z5,z6]),(0,[z1,z2,z3,z7,z5,z40,z6])]],
   [[(1,[z78,z2,z120,z4,z5,z6]),(0,[z78,z2,z120,z3,z4,z5,z6]),(0,[z54,z1,z2,z405,z4,z5,z6]),(0,[z1,z2,z3,z5,z6,z200,z10]),(0,[z1,z2,z3,z42,z42,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z406]),(0,[z407,z1,z2,z3,z4,z5,z6]),(0,[z1,z3,z4,z5,z40,z6,z75]),(0,[z1,z2,z3,z4,z5,z6,z408])],[(0,[z1,z2,z3,z151,z4,z5,z6]),(0,[z1,z2,z166,z135,z4,z5,z6]),(0,[z54,z1,z2,z218,z4,z5,z6]),(0,[z409,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z10]),(0,[z1,z2,z3,z4,z5,z6,z410])],[(1,[z1,z2,z3,z4,z5,z208]),(0,[z37,z1,z3,z151,z4,z5,z6]),(0,[z23,z1,z2,z3,z7,z4,z6]),(1,[z108,z1,z151,z4,z5,z6]),(1,[z1,z2,z3,z277,z5,z6]),(0,[z1,z158,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z4,z5,z6]),(0,[z0,z23,z2,z3,z4,z5,z6]),(0,[z1,z2,z411,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z412,z5,z6]),(0,[z1,z2,z3,z164,z4,z5,z6]),(0,[z195,z1,z2,z3,z42,z5,z6]),(0,[z1,z2,z3,z42,z5,z6,z10]),(0,[z1,z2,z3,z4,z5,z6,z413])],[(0,[z37,z1,z2,z3,z4,z5,z110]),(0,[z37,z1,z3,z164,z4,z5,z6]),(0,[z414,z1,z2,z3,z4,z5,z6]),(0,[z39,z1,z2,z3,z21,z5,z6]),(0,[z1,z415,z2,z3,z4,z5,z6]),(0,[z1,z33,z2,z3,z21,z5,z6]),(0,[z1,z2,z3,z21,z42,z5,z6]),(0,[z1,z2,z3,z416,z21,z5,z6]),(0,[z1,z2,z3,z4,z5,z417,z6]),(0,[z1,z2,z3,z5,z63,z40,z6])],[(0,[z1,z2,z418,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z419]),(0,[z1,z2,z3,z4,z5,z6,z420]),(0,[z1,z2,z3,z4,z5,z6,z421])],[(0,[z153,z1,z2,z3,z42,z5,z6]),(0,[z422,z1,z2,z3,z4,z5,z6])]],
   [[(0,[z423,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z424]),(0,[z1,z2,z3,z21,z5,z6,z10])],[(1,[z94,z1,z2,z4,z5,z6]),(0,[z1,z2,z425,z3,z4,z5,z6]),(0,[z195,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z384,z42,z5,z6]),(1,[z1,z2,z3,z4,z180,z6]),(0,[z426,z1,z2,z3,z4,z5,z6]),(0,[z1,z35,z3,z4,z5,z40,z6])],[(0,[z105,z85,z2,z3,z4,z5,z6]),(0,[z427,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z120,z3,z199,z5,z6]),(0,[z1,z224,z3,z4,z161,z5,z6]),(0,[z1,z2,z428,z3,z4,z5,z6]),(0,[z1,z2,z3,z21,z4,z5,z6]),(0,[z429,z1,z2,z3,z4,z5,z6]),(1,[z1,z274,z3,z4,z5,z6]),(0,[z22,z1,z2,z3,z4,z5,z186])],[(0,[z1,z2,z166,z151,z4,z5,z6]),(1,[z1,z2,z135,z42,z5,z6]),(0,[z54,z1,z2,z3,z4,z25,z6]),(0,[z1,z2,z3,z4,z430,z5,z6]),(0,[z1,z2,z3,z4,z5,z431,z6]),(0,[z1,z2,z26,z3,z42,z5,z6]),(0,[z1,z12,z2,z3,z4,z5,z6]),(0,[z1,z2,z432,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z433]),(0,[z22,z1,z160,z3,z4,z5,z6])],[(0,[z153,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z327,z6])],[(0,[z434,z1,z2,z3,z4,z5,z6]),(0,[z1,z435,z2,z3,z4,z5,z6]),(0,[z1,z436,z2,z3,z4,z5,z6]),(0,[z1,z2,z437,z3,z4,z5,z6]),(0,[z438,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z439,z6])],[(1,[z105,z85,z3,z4,z5,z6]),(0,[z1,z2,z3,z440,z4,z5,z6]),(0,[z1,z2,z3,z4,z27,z73,z6]),(1,[z1,z2,z3,z282,z5,z6]),(0,[z62,z441,z2,z3,z4,z5,z6])]],
   [[(0,[z1,z2,z3,z4,z5,z442,z6]),(0,[z443,z1,z2,z3,z4,z5,z6]),(0,[z444,z1,z2,z3,z4,z5,z6])],[(1,[z1,z2,z3,z445,z5,z6]),(0,[z1,z2,z3,z4,z446,z5,z6]),(0,[z447,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z96,z6,z29]),(0,[z1,z2,z3,z4,z292,z5,z6])],[(0,[z448,z1,z2,z3,z4,z5,z6]),(0,[z54,z1,z2,z3,z169,z5,z6]),(0,[z1,z2,z26,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z63,z6])],[(0,[z1,z2,z3,z4,z5,z6,z449]),(0,[z1,z2,z450,z3,z4,z5,z6])],[(0,[z451,z1,z2,z3,z4,z5,z6]),(0,[z452,z1,z2,z3,z4,z5,z6]),(1,[z1,z2,z3,z4,z98,z6]),(0,[z1,z2,z3,z4,z453,z5,z6]),(0,[z454,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z455,z5,z6]),(0,[z456,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z457,z3,z4,z5,z6]),(0,[z2,z120,z3,z72,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z458]),(0,[z1,z459,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z460,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z461]),(0,[z1,z2,z3,z462,z4,z5,z6]),(0,[z2,z3,z4,z161,z5,z6,z16]),(0,[z15,z153,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z463]),(0,[z1,z2,z166,z21,z4,z5,z6]),(0,[z464,z1,z2,z3,z4,z5,z6]),(1,[z12,z2,z3,z4,z5,z6])],[(0,[z1,z2,z465,z3,z4,z5,z6]),(1,[z1,z2,z151,z42,z5,z6]),(0,[z1,z2,z3,z405,z4,z5,z6]),(0,[z1,z2,z3,z42,z453,z5,z6]),(0,[z61,z1,z2,z3,z4,z5,z6])]],
   [[(0,[z1,z2,z3,z466,z4,z5,z6]),(0,[z11,z1,z197,z3,z4,z5,z6])],[(0,[z23,z1,z2,z3,z4,z188,z6]),(0,[z1,z158,z2,z3,z4,z188,z6]),(0,[z1,z2,z3,z467,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z468,z6]),(0,[z1,z2,z3,z5,z469,z73,z6]),(0,[z1,z2,z3,z4,z5,z470,z6]),(0,[z1,z2,z471,z3,z4,z5,z6])],[(0,[z472,z1,z2,z3,z4,z5,z6]),(0,[z473,z1,z2,z3,z4,z5,z6]),(0,[z474,z1,z2,z3,z4,z5,z6]),(0,[z1,z475,z2,z3,z4,z5,z6]),(0,[z1,z168,z2,z3,z55,z5,z6]),(1,[z69,z1,z2,z3,z63,z6])],[(0,[z1,z131,z2,z3,z4,z5,z6]),(1,[z1,z2,z3,z199,z5,z6]),(0,[z0,z1,z2,z3,z4,z161,z6]),(0,[z476,z1,z2,z3,z4,z5,z6]),(0,[z477,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z478,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z479,z6])],[(0,[z1,z2,z3,z480,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z481]),(0,[z1,z2,z3,z4,z198,z186,z6])],[(1,[z1,z2,z3,z4,z126,z6]),(0,[z1,z2,z3,z482,z4,z5,z6]),(0,[z39,z1,z2,z3,z42,z5,z6]),(0,[z1,z2,z3,z4,z5,z483,z6]),(0,[z1,z2,z3,z4,z5,z484,z6]),(0,[z1,z2,z3,z485,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z486,z6]),(0,[z1,z2,z151,z4,z42,z5,z6]),(1,[z71,z1,z2,z4,z96,z6])],[(0,[z85,z2,z30,z3,z4,z5,z6]),(0,[z1,z2,z3,z121,z4,z5,z6]),(0,[z1,z2,z3,z4,z487,z5,z6]),(0,[z1,z2,z3,z4,z5,z488,z6]),(0,[z11,z1,z2,z3,z21,z5,z6])]],
   [[(0,[z1,z2,z489,z3,z4,z5,z6]),(0,[z23,z1,z2,z3,z4,z96,z6]),(0,[z1,z2,z3,z490,z4,z5,z6]),(0,[z1,z491,z2,z3,z4,z5,z6]),(0,[z492,z1,z2,z3,z42,z5,z6]),(0,[z493,z1,z2,z3,z4,z5,z6])],[(0,[z105,z1,z2,z3,z21,z5,z6]),(0,[z1,z2,z494,z3,z4,z5,z6]),(1,[z1,z2,z21,z42,z5,z6]),(0,[z1,z2,z3,z4,z5,z495,z6])],[(0,[z1,z2,z496,z3,z4,z5,z6])],[(0,[z1,z2,z3,z497,z4,z5,z6]),(0,[z1,z168,z2,z3,z44,z5,z6]),(0,[z1,z498,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z499]),(0,[z1,z2,z3,z4,z5,z500,z6]),(0,[z1,z2,z3,z4,z501,z5,z6]),(0,[z71,z1,z304,z3,z4,z5,z6]),(0,[z1,z2,z3,z282,z4,z5,z6]),(0,[z502,z1,z2,z3,z4,z5,z6]),(1,[z1,z2,z3,z7,z55,z6]),(1,[z2,z3,z4,z5,z6,z302])],[(0,[z39,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z503]),(0,[z1,z33,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z416,z4,z5,z6])],[(0,[z58,z1,z2,z3,z21,z5,z6]),(0,[z504,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z198,z5,z29])],[(0,[z37,z1,z9,z3,z4,z5,z6]),(0,[z23,z1,z2,z3,z21,z5,z6]),(0,[z505,z1,z2,z3,z4,z5,z6]),(0,[z492,z1,z2,z3,z4,z5,z6])],[(0,[z506,z1,z2,z3,z4,z5,z6]),(0,[z105,z1,z85,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z507,z6]),(0,[z1,z33,z2,z3,z4,z5,z10]),(0,[z508,z1,z2,z3,z5,z6,z10]),(0,[z509,z1,z2,z3,z4,z5,z6])]],
   [[(0,[z106,z1,z2,z3,z4,z5,z6]),(0,[z15,z1,z2,z3,z4,z5,z79]),(0,[z1,z2,z3,z4,z5,z6,z510])],[(0,[z1,z2,z3,z511,z4,z5,z6]),(0,[z94,z1,z2,z4,z5,z6,z16]),(0,[z1,z9,z3,z4,z5,z73,z6]),(0,[z1,z2,z3,z512,z4,z5,z6]),(0,[z1,z2,z3,z4,z513,z5,z6]),(0,[z514,z1,z2,z3,z4,z5,z6]),(0,[z508,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z515]),(0,[z1,z2,z3,z21,z5,z495,z6])],[(0,[z1,z2,z3,z4,z516,z5,z6]),(0,[z1,z2,z3,z4,z517,z5,z6]),(0,[z1,z2,z3,z4,z518,z5,z6]),(0,[z1,z519,z2,z3,z4,z5,z6]),(0,[z1,z2,z520,z3,z4,z5,z6])],[(0,[z1,z2,z521,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z522]),(0,[z1,z2,z3,z4,z5,z523,z6]),(0,[z1,z2,z3,z4,z5,z6,z524]),(0,[z1,z2,z3,z4,z525,z5,z6])],[(0,[z1,z2,z3,z4,z5,z526,z6]),(0,[z1,z2,z3,z4,z161,z5,z6]),(0,[z153,z2,z3,z4,z161,z5,z6])],[(0,[z1,z527,z2,z3,z4,z5,z6]),(1,[z0,z2,z3,z4,z124,z6]),(0,[z1,z2,z3,z528,z4,z5,z6]),(0,[z1,z2,z3,z42,z516,z5,z6]),(0,[z529,z1,z2,z3,z21,z5,z6])],[(0,[z1,z2,z3,z530,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z531]),(0,[z1,z532,z2,z3,z4,z5,z6])],[(0,[z1,z3,z4,z306,z44,z5,z6]),(0,[z1,z2,z3,z4,z533,z5,z6]),(0,[z1,z2,z3,z4,z5,z534,z6]),(0,[z429,z1,z2,z3,z21,z5,z6]),(0,[z11,z1,z2,z171,z4,z5,z6]),(0,[z535,z1,z2,z3,z4,z5,z6])]],
   [[(0,[z1,z2,z3,z4,z536,z5,z6]),(0,[z1,z2,z26,z3,z4,z96,z6]),(0,[z1,z2,z3,z4,z5,z6,z215])],[(0,[z1,z2,z3,z4,z537,z5,z6]),(0,[z1,z2,z3,z4,z277,z5,z6]),(0,[z1,z2,z3,z4,z5,z538,z6]),(0,[z1,z2,z3,z4,z169,z5,z6]),(0,[z1,z2,z3,z4,z5,z539,z6]),(0,[z1,z2,z3,z4,z5,z6,z540]),(0,[z62,z64,z2,z3,z4,z5,z6])],[(0,[z11,z53,z1,z2,z4,z5,z6]),(0,[z1,z168,z2,z3,z102,z5,z6]),(1,[z508,z1,z2,z3,z5,z6]),(0,[z1,z2,z26,z4,z27,z5,z6])],[(1,[z1,z2,z405,z4,z5,z6]),(0,[z1,z2,z541,z3,z4,z5,z6]),(0,[z1,z2,z3,z21,z233,z5,z6]),(0,[z1,z542,z2,z3,z4,z5,z6])],[(0,[z543,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z102,z42,z5,z6]),(0,[z1,z2,z3,z21,z5,z79,z6]),(0,[z444,z1,z2,z3,z21,z5,z6]),(0,[z1,z2,z3,z544,z4,z5,z6])],[(0,[z37,z1,z3,z4,z5,z34,z6])],[(1,[z23,z2,z3,z4,z161,z6]),(0,[z1,z2,z3,z4,z5,z6,z545]),(0,[z1,z2,z26,z3,z546,z5,z6]),(0,[z1,z547,z2,z3,z4,z5,z6]),(1,[z1,z160,z3,z4,z5,z6])],[(0,[z1,z3,z164,z4,z5,z6,z10]),(0,[z1,z2,z3,z4,z188,z5,z6]),(0,[z237,z1,z3,z4,z5,z6,z10])]],
   [[(0,[z1,z3,z4,z161,z5,z234,z6]),(0,[z1,z135,z3,z151,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z548]),(0,[z11,z1,z2,z3,z42,z5,z6])],[(0,[z549,z1,z2,z3,z4,z5,z6]),(0,[z62,z39,z1,z2,z3,z5,z6]),(0,[z23,z1,z2,z3,z4,z73,z6]),(0,[z54,z1,z2,z3,z164,z5,z6]),(0,[z1,z2,z3,z21,z169,z5,z6]),(0,[z1,z158,z2,z3,z4,z73,z6]),(0,[z1,z2,z3,z4,z51,z5,z6]),(0,[z1,z2,z3,z4,z550,z5,z6])],[(0,[z105,z1,z2,z3,z42,z5,z6]),(0,[z551,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z102,z4,z5,z6]),(0,[z250,z1,z3,z4,z5,z6,z16]),(0,[z1,z2,z3,z4,z5,z552,z6]),(0,[z1,z2,z135,z3,z21,z5,z6]),(0,[z1,z2,z3,z42,z188,z5,z6]),(0,[z1,z2,z3,z4,z553,z5,z6]),(0,[z1,z554,z2,z3,z4,z5,z6])],[(1,[z20,z2,z3,z44,z5,z6]),(0,[z237,z1,z2,z3,z4,z5,z34]),(1,[z1,z2,z3,z546,z5,z6])],[(1,[z1,z131,z3,z4,z5,z6]),(0,[z555,z1,z2,z3,z4,z5,z6]),(0,[z62,z1,z2,z3,z4,z5,z40])],[(0,[z53,z1,z2,z3,z18,z5,z6]),(1,[z1,z2,z3,z4,z235,z6]),(0,[z1,z3,z4,z188,z5,z73,z6]),(0,[z1,z2,z3,z7,z4,z63,z6])],[(0,[z53,z78,z2,z3,z4,z5,z6]),(0,[z1,z2,z120,z3,z556,z5,z6]),(0,[z557,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z558,z5,z6]),(0,[z58,z1,z2,z3,z42,z5,z6]),(0,[z11,z1,z2,z3,z4,z5,z6])],[(0,[z559,z1,z2,z3,z4,z5,z6]),(0,[z23,z1,z2,z3,z42,z5,z6]),(0,[z1,z2,z3,z21,z188,z5,z6]),(0,[z1,z2,z3,z560,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z404,z6]),(0,[z1,z2,z3,z561,z4,z5,z6]),(0,[z562,z1,z2,z3,z4,z5,z6])]],
   [[(0,[z105,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z445,z5,z6]),(0,[z1,z2,z3,z4,z563,z5,z6]),(0,[z1,z2,z3,z564,z4,z5,z6]),(0,[z11,z1,z2,z3,z301,z5,z6]),(0,[z1,z2,z3,z565,z4,z5,z6])],[(0,[z1,z2,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z566]),(0,[z567,z1,z2,z3,z4,z5,z6]),(0,[z568,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z301,z4,z5,z6])],[(0,[z1,z2,z3,z4,z569,z5,z6]),(0,[z1,z2,z3,z7,z55,z5,z6])],[(0,[z570,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z5,z6,z8,z16]),(1,[z1,z2,z3,z269,z5,z6]),(0,[z1,z2,z3,z4,z5,z571,z6]),(0,[z572,z1,z2,z3,z4,z5,z6]),(0,[z1,z573,z2,z3,z4,z5,z6]),(1,[z1,z2,z3,z192,z5,z6]),(0,[z1,z2,z3,z4,z5,z186,z6])],[(0,[z574,z1,z2,z3,z4,z5,z6]),(0,[z58,z1,z2,z3,z4,z5,z6]),(0,[z575,z1,z2,z3,z4,z5,z6])],[(0,[z23,z1,z2,z3,z4,z5,z6]),(0,[z54,z1,z2,z3,z5,z40,z6]),(0,[z1,z2,z3,z576,z4,z5,z6]),(0,[z71,z1,z2,z3,z4,z27,z6])],[(0,[z1,z2,z3,z4,z5,z6,z577]),(0,[z1,z2,z3,z4,z5,z6,z578]),(1,[z1,z2,z3,z490,z5,z6]),(0,[z1,z2,z3,z4,z579,z5,z6]),(0,[z1,z2,z3,z580,z4,z5,z6]),(0,[z1,z2,z3,z4,z581,z5,z6]),(0,[z1,z582,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z42,z5,z186,z6]),(0,[z1,z2,z3,z583,z4,z5,z6])],[(0,[z584,z1,z2,z3,z4,z5,z6]),(0,[z585,z1,z2,z3,z42,z5,z6]),(1,[z62,z1,z2,z3,z5,z114])]],
   [[(0,[z586,z1,z2,z3,z4,z5,z6]),(0,[z587,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z16,z10]),(0,[z1,z2,z3,z4,z5,z6,z588])],[(0,[z37,z237,z1,z3,z4,z5,z6]),(0,[z1,z2,z3,z102,z5,z63,z6]),(0,[z0,z2,z3,z4,z5,z6,z16]),(0,[z1,z2,z589,z3,z4,z5,z6]),(1,[z243,z2,z3,z4,z5,z6]),(1,[z11,z1,z2,z4,z5,z215]),(1,[z1,z2,z3,z36,z5,z6])],[(0,[z1,z2,z3,z7,z44,z5,z6]),(1,[z1,z2,z3,z212,z5,z6]),(0,[z111,z1,z2,z3,z4,z5,z6])],[(0,[z0,z85,z2,z3,z4,z5,z6]),(0,[z368,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z21,z5,z186,z6])],[(0,[z58,z1,z2,z166,z4,z5,z6]),(0,[z529,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z590,z5,z6]),(0,[z585,z1,z2,z3,z4,z5,z6]),(0,[z20,z1,z2,z3,z44,z5,z6]),(0,[z54,z1,z168,z3,z4,z5,z6]),(1,[z1,z2,z3,z5,z469,z6]),(1,[z1,z2,z171,z4,z5,z28]),(0,[z1,z2,z3,z4,z198,z5,z6])],[(0,[z1,z2,z3,z591,z4,z5,z6]),(0,[z1,z2,z3,z4,z592,z5,z6]),(0,[z593,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z594,z4,z5,z6]),(1,[z1,z2,z3,z556,z5,z6]),(1,[z1,z3,z4,z5,z234,z6]),(0,[z1,z2,z3,z4,z5,z127,z6]),(0,[z595,z1,z2,z3,z42,z5,z6]),(0,[z1,z2,z3,z596,z4,z5,z6]),(0,[z62,z1,z2,z3,z5,z6,z114])]],
   [[(0,[z0,z1,z2,z3,z4,z186,z6]),(0,[z1,z2,z3,z42,z198,z5,z6]),(0,[z1,z2,z3,z4,z5,z597,z6]),(0,[z1,z2,z171,z3,z4,z5,z215]),(0,[z598,z1,z2,z3,z4,z5,z6]),(0,[z1,z76,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z599,z5,z6]),(0,[z1,z2,z3,z4,z203,z44,z6]),(1,[z1,z2,z3,z5,z6,z8]),(0,[z1,z2,z600,z3,z4,z5,z6]),(0,[z601,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z602,z3,z4,z5,z6]),(0,[z1,z2,z603,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z604,z5,z6]),(0,[z2,z3,z4,z5,z186,z6,z302])],[(1,[z1,z2,z3,z18,z5,z6]),(0,[z1,z2,z3,z4,z5,z605,z6]),(0,[z1,z2,z606,z3,z4,z5,z6]),(0,[z1,z2,z135,z3,z42,z5,z6]),(0,[z607,z1,z2,z3,z21,z5,z6]),(0,[z1,z608,z2,z3,z21,z5,z6]),(0,[z1,z2,z3,z5,z40,z6,z114]),(0,[z115,z2,z3,z4,z5,z186,z6])],[(0,[z0,z1,z2,z3,z4,z188,z6]),(0,[z1,z2,z3,z4,z5,z6,z339]),(0,[z1,z2,z3,z233,z42,z5,z6])],[(0,[z1,z2,z3,z4,z5,z609,z6]),(0,[z1,z2,z3,z4,z188,z96,z6]),(0,[z610,z1,z2,z3,z4,z5,z6]),(0,[z595,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z21,z198,z5,z6])],[(0,[z1,z2,z3,z21,z5,z96,z6])],[(0,[z53,z1,z2,z3,z611,z5,z6]),(0,[z1,z2,z3,z4,z5,z612,z6])]],
   [[(0,[z613,z1,z2,z3,z4,z5,z6]),(0,[z20,z1,z2,z3,z42,z5,z6]),(0,[z1,z168,z2,z3,z21,z5,z6]),(0,[z237,z1,z2,z3,z21,z5,z6])],[(0,[z1,z2,z3,z7,z102,z5,z6]),(0,[z1,z2,z614,z3,z4,z5,z6]),(0,[z1,z2,z135,z3,z4,z5,z6]),(0,[z615,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z616,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z617,z6]),(0,[z1,z2,z3,z233,z4,z5,z6]),(0,[z618,z1,z2,z3,z4,z5,z6])],[(0,[z619,z1,z2,z3,z4,z5,z6]),(0,[z620,z1,z2,z3,z4,z5,z6]),(0,[z621,z1,z2,z3,z4,z5,z6])],[(0,[z20,z1,z2,z3,z102,z5,z6]),(0,[z1,z622,z2,z3,z4,z5,z6]),(0,[z62,z1,z2,z3,z21,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z623])],[(0,[z37,z2,z30,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z126,z5,z6]),(0,[z398,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z624,z5,z6]),(1,[z368,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z625,z4,z5,z6])],[(0,[z105,z1,z158,z3,z4,z5,z6]),(0,[z626,z1,z2,z3,z4,z5,z6]),(0,[z20,z1,z2,z3,z4,z5,z6]),(0,[z108,z1,z2,z3,z4,z235,z6]),(0,[z1,z441,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z611,z4,z5,z6]),(0,[z627,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z248,z6]),(0,[z1,z2,z3,z4,z628,z5,z6]),(0,[z1,z2,z3,z4,z629,z5,z6])]],
   [[(0,[z37,z1,z158,z3,z4,z5,z6]),(0,[z630,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z631]),(0,[z1,z2,z3,z21,z164,z5,z6]),(0,[z1,z2,z3,z4,z27,z198,z6])],[(0,[z632,z1,z2,z3,z4,z5,z6]),(0,[z0,z1,z2,z3,z21,z5,z6]),(0,[z633,z1,z2,z3,z4,z5,z6]),(0,[z634,z1,z2,z3,z4,z5,z6]),(0,[z22,z1,z2,z3,z42,z5,z6]),(0,[z69,z1,z2,z3,z4,z63,z6])],[(0,[z1,z2,z3,z4,z5,z635,z6]),(0,[z24,z1,z2,z3,z4,z5,z6]),(0,[z636,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z637,z6]),(0,[z1,z2,z3,z42,z629,z5,z6])],[(0,[z1,z2,z3,z44,z42,z5,z6]),(0,[z1,z224,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z638,z4,z5,z6]),(0,[z237,z1,z33,z3,z4,z5,z6]),(0,[z1,z2,z4,z5,z28,z6,z215]),(0,[z1,z2,z171,z3,z4,z5,z28])],[(0,[z23,z2,z3,z4,z161,z5,z6]),(0,[z1,z639,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z640,z6]),(0,[z1,z2,z3,z4,z5,z40,z6])],[(0,[z78,z153,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z641,z4,z5,z6]),(0,[z1,z2,z3,z4,z642,z5,z6]),(0,[z1,z2,z643,z3,z4,z5,z6]),(1,[z1,z304,z3,z4,z5,z6]),(0,[z644,z1,z2,z3,z4,z5,z6]),(0,[z1,z645,z2,z3,z4,z5,z6])],[(0,[z37,z1,z2,z3,z21,z5,z6]),(0,[z85,z2,z3,z4,z161,z5,z6]),(0,[z1,z2,z3,z4,z646,z5,z6])],[(0,[z1,z2,z3,z4,z5,z647,z6]),(0,[z108,z1,z2,z3,z490,z5,z6]),(0,[z1,z2,z648,z3,z4,z5,z6]),(0,[z1,z3,z164,z4,z169,z5,z6]),(0,[z1,z2,z3,z4,z5,z649,z6]),(0,[z650,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z42,z5,z40,z6]),(0,[z1,z2,z3,z48,z21,z5,z6])]],
   [[(0,[z1,z2,z651,z3,z4,z5,z6]),(0,[z1,z2,z652,z3,z4,z5,z6]),(0,[z2,z3,z4,z161,z5,z124,z6]),(0,[z71,z1,z2,z3,z183,z5,z6]),(1,[z441,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z653])],[(0,[z53,z1,z2,z120,z4,z5,z6]),(1,[z1,z3,z4,z5,z6,z103]),(0,[z1,z2,z3,z4,z5,z6,z654]),(0,[z655,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z21,z5,z170,z6]),(0,[z1,z2,z3,z4,z546,z5,z6])],[(0,[z1,z2,z3,z656,z4,z5,z6]),(1,[z1,z3,z4,z306,z5,z6]),(0,[z1,z2,z3,z657,z4,z5,z6]),(0,[z1,z2,z3,z4,z658,z5,z6]),(0,[z659,z1,z2,z3,z4,z5,z6]),(0,[z71,z1,z2,z4,z5,z96,z6]),(0,[z1,z2,z3,z4,z198,z96,z6])],[(0,[z37,z1,z85,z3,z4,z5,z6]),(0,[z660,z1,z2,z3,z4,z5,z6]),(0,[z37,z0,z2,z3,z4,z5,z6]),(0,[z1,z2,z120,z3,z4,z248,z6]),(0,[z0,z1,z2,z3,z249,z5,z6]),(0,[z661,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z73,z63,z6]),(0,[z1,z2,z3,z4,z5,z662,z6]),(0,[z1,z2,z3,z21,z5,z40,z6]),(0,[z663,z1,z2,z3,z4,z5,z6])],[(1,[z1,z2,z3,z611,z5,z6])],[(0,[z1,z2,z3,z4,z664,z5,z6]),(0,[z1,z2,z3,z665,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z666]),(0,[z1,z2,z3,z4,z5,z190,z6])],[(0,[z1,z2,z667,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z79,z6]),(0,[z1,z2,z3,z42,z5,z662,z6])]],
   [[(0,[z78,z1,z2,z120,z4,z5,z6]),(1,[z1,z2,z4,z5,z6,z339]),(0,[z1,z2,z3,z4,z5,z668,z6])],[(0,[z669,z1,z2,z3,z4,z5,z6]),(0,[z1,z168,z2,z3,z42,z5,z6]),(0,[z237,z1,z2,z3,z42,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z670]),(0,[z671,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z672,z6])],[(0,[z1,z2,z3,z4,z673,z5,z6]),(0,[z607,z1,z2,z3,z4,z5,z6]),(0,[z674,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z79,z10]),(0,[z1,z2,z3,z42,z5,z79,z6]),(0,[z108,z1,z3,z151,z4,z5,z6]),(0,[z675,z1,z2,z3,z42,z5,z6]),(0,[z1,z608,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z192,z5,z6])],[(0,[z1,z2,z676,z3,z4,z5,z6]),(0,[z1,z2,z3,z249,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z5,z6]),(1,[z54,z1,z3,z169,z5,z6]),(0,[z195,z1,z3,z4,z5,z73,z6])],[(0,[z1,z677,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z72,z21,z5,z6]),(0,[z1,z2,z678,z3,z4,z5,z6]),(0,[z679,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z680,z5,z6]),(0,[z23,z1,z2,z3,z4,z124,z6]),(0,[z1,z2,z681,z3,z4,z5,z6]),(0,[z11,z1,z2,z3,z4,z180,z6])],[(0,[z1,z2,z3,z4,z682,z5,z6]),(0,[z62,z1,z2,z3,z42,z5,z6]),(0,[z1,z2,z3,z4,z683,z5,z6])],[(0,[z1,z85,z2,z3,z21,z5,z6]),(0,[z1,z2,z3,z684,z4,z5,z6]),(0,[z1,z2,z3,z7,z4,z55,z6]),(0,[z1,z2,z3,z233,z4,z5,z114])],[(0,[z1,z168,z2,z3,z4,z5,z6]),(0,[z237,z1,z2,z3,z4,z5,z6]),(0,[z685,z1,z2,z3,z4,z5,z6])]],
   [[(0,[z1,z2,z3,z44,z5,z63,z6]),(0,[z1,z2,z3,z686,z4,z5,z6]),(0,[z687,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z688,z6]),(0,[z675,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z274,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z689,z6])],[(0,[z1,z2,z3,z4,z212,z5,z6]),(1,[z24,z1,z2,z3,z4,z6]),(0,[z1,z2,z3,z4,z5,z311,z6]),(0,[z1,z2,z690,z3,z4,z5,z6])],[(0,[z0,z1,z2,z3,z42,z5,z6]),(0,[z1,z691,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z692,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z693])],[(0,[z62,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z694,z4,z5,z6]),(1,[z398,z1,z2,z3,z4,z6]),(0,[z1,z2,z3,z4,z695,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z696]),(0,[z1,z2,z3,z4,z5,z469,z6])],[(0,[z105,z1,z2,z3,z445,z5,z6]),(0,[z153,z1,z2,z3,z4,z5,z79]),(0,[z1,z2,z3,z4,z5,z6,z697]),(0,[z1,z2,z3,z4,z698,z5,z6]),(0,[z1,z2,z3,z4,z699,z5,z6]),(1,[z22,z1,z2,z3,z4,z29]),(0,[z1,z2,z3,z4,z5,z700,z6])],[(0,[z1,z2,z3,z4,z5,z6,z110]),(0,[z1,z2,z3,z4,z556,z5,z6]),(0,[z701,z1,z2,z3,z4,z5,z6]),(0,[z108,z1,z2,z3,z146,z5,z6]),(0,[z702,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z703,z4,z5,z6]),(0,[z1,z704,z2,z3,z4,z5,z6])],[(0,[z37,z1,z2,z3,z42,z5,z6]),(0,[z705,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z706,z6]),(0,[z134,z1,z2,z3,z21,z5,z6]),(0,[z1,z2,z3,z7,z21,z5,z6])]]]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkB : List (List (List (ℕ × List W))) :=
  [[[(0,[z2,z3,z4,z5,z127,z6]),(0,[z1,z2,z3,z707,z5,z6]),(0,[z1,z2,z3,z708,z5,z6])],[(0,[z572,z2,z3,z44,z5,z6]),(0,[z1,z2,z602,z21,z5,z6]),(0,[z709,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z6,z710]),(0,[z1,z2,z711,z4,z5,z6]),(0,[z1,z3,z121,z4,z248,z6]),(0,[z1,z2,z3,z5,z6,z712]),(0,[z1,z3,z4,z713,z73,z6]),(0,[z1,z2,z714,z4,z5,z6])],[(0,[z715,z1,z2,z3,z5,z6]),(0,[z2,z3,z42,z5,z127,z6])],[(0,[z1,z158,z3,z4,z537,z6]),(0,[z368,z1,z2,z3,z5,z6]),(0,[z1,z2,z266,z21,z5,z6])],[(0,[z1,z2,z3,z4,z5,z716]),(0,[z1,z2,z3,z4,z5,z717]),(0,[z1,z2,z3,z21,z248,z6]),(0,[z250,z1,z3,z21,z5,z6]),(0,[z1,z2,z3,z718,z5,z6]),(0,[z1,z2,z3,z719,z5,z6]),(0,[z1,z197,z3,z4,z180,z6]),(0,[z1,z3,z4,z5,z6,z720])],[(0,[z721,z1,z2,z3,z5,z6]),(0,[z237,z1,z3,z4,z5,z722]),(0,[z1,z723,z3,z42,z5,z6]),(0,[z1,z2,z3,z155,z5,z6]),(0,[z1,z724,z3,z4,z5,z6])],[(0,[z1,z2,z3,z725,z5,z6]),(0,[z0,z2,z3,z212,z124,z6]),(0,[z1,z2,z218,z269,z5,z6]),(0,[z1,z2,z726,z4,z5,z6]),(0,[z1,z2,z3,z727,z5,z6]),(0,[z1,z2,z3,z4,z728,z6])]],
   [[(0,[z398,z1,z3,z4,z306,z6]),(0,[z250,z94,z1,z4,z5,z6]),(0,[z2,z3,z21,z5,z127,z6]),(0,[z1,z2,z3,z729,z5,z6])],[(0,[z730,z1,z2,z4,z5,z6]),(0,[z441,z2,z3,z42,z5,z6]),(0,[z1,z731,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z732,z6])],[(0,[z368,z1,z2,z3,z311,z6]),(0,[z1,z2,z3,z4,z733,z6]),(0,[z2,z3,z42,z5,z734,z6])],[(0,[z735,z30,z3,z4,z5,z6]),(0,[z62,z441,z2,z3,z5,z114])],[(0,[z37,z3,z4,z5,z234,z6]),(0,[z106,z1,z3,z42,z5,z6]),(0,[z39,z2,z3,z139,z5,z6]),(0,[z1,z3,z4,z736,z5,z6]),(0,[z23,z2,z3,z4,z737,z6]),(0,[z1,z2,z738,z4,z5,z6]),(0,[z1,z33,z3,z21,z5,z34]),(0,[z1,z197,z3,z42,z5,z6]),(0,[z1,z723,z3,z4,z5,z6]),(0,[z1,z739,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z740,z6]),(0,[z1,z2,z3,z741,z5,z6]),(0,[z742,z1,z2,z3,z5,z6]),(0,[z743,z441,z3,z4,z5,z6])],[(0,[z1,z3,z4,z744,z5,z6]),(0,[z1,z2,z3,z745,z5,z6]),(0,[z1,z2,z3,z746,z5,z6]),(0,[z1,z2,z3,z183,z5,z6]),(0,[z1,z2,z3,z5,z747,z6])],[(0,[z368,z105,z1,z3,z5,z6]),(0,[z78,z131,z120,z4,z5,z6]),(0,[z441,z2,z3,z4,z5,z6]),(0,[z1,z2,z4,z5,z6,z748])]],
   [[(0,[z111,z1,z2,z3,z5,z6]),(0,[z1,z749,z3,z4,z5,z6]),(0,[z1,z2,z3,z5,z6,z750]),(0,[z505,z2,z3,z4,z5,z79]),(0,[z1,z2,z3,z751,z5,z6])],[(0,[z1,z9,z135,z42,z5,z6]),(0,[z1,z3,z42,z744,z5,z6]),(0,[z1,z2,z3,z5,z752,z6])],[(0,[z106,z1,z3,z4,z5,z6]),(0,[z1,z3,z4,z306,z5,z6]),(0,[z1,z2,z3,z753,z5,z6]),(0,[z1,z2,z3,z4,z5,z754]),(0,[z111,z1,z3,z5,z6,z103]),(0,[z108,z1,z151,z4,z235,z6]),(0,[z1,z197,z3,z4,z5,z6]),(0,[z61,z2,z3,z21,z5,z6])],[(0,[z1,z2,z4,z5,z28,z279]),(0,[z1,z2,z3,z5,z6,z755]),(0,[z756,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z611,z5,z6]),(0,[z1,z2,z3,z757,z5,z6]),(0,[z758,z1,z2,z3,z5,z6]),(0,[z20,z3,z306,z44,z5,z6]),(0,[z1,z2,z3,z21,z190,z6]),(0,[z1,z2,z42,z5,z97,z6]),(0,[z1,z2,z3,z759,z5,z6]),(0,[z1,z197,z3,z301,z5,z6])],[(0,[z1,z2,z3,z760,z5,z6]),(0,[z761,z1,z3,z4,z5,z6]),(0,[z0,z1,z160,z3,z4,z6]),(0,[z250,z3,z4,z161,z5,z6]),(0,[z762,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z5,z763])],[(0,[z1,z2,z764,z4,z5,z6]),(0,[z15,z2,z3,z42,z5,z16]),(0,[z1,z2,z4,z5,z6,z765]),(0,[z1,z128,z3,z21,z5,z6]),(0,[z1,z2,z3,z21,z292,z6])],[(0,[z1,z2,z4,z5,z6,z339]),(0,[z1,z2,z3,z4,z766,z6]),(0,[z1,z2,z3,z4,z767,z6]),(0,[z768,z1,z2,z3,z5,z6]),(0,[z1,z769,z3,z4,z5,z6]),(0,[z1,z9,z135,z4,z5,z6]),(0,[z2,z3,z4,z5,z770,z6])]],
   [[(0,[z1,z3,z771,z4,z5,z6]),(0,[z1,z3,z4,z6,z68,z103]),(0,[z1,z2,z3,z772,z5,z6])],[(0,[z1,z158,z3,z4,z5,z110]),(0,[z1,z2,z3,z203,z42,z6]),(0,[z773,z1,z2,z3,z4,z6]),(0,[z195,z3,z4,z127,z73,z6]),(0,[z774,z1,z2,z4,z5,z6])],[(0,[z54,z1,z3,z169,z5,z6])],[(0,[z108,z1,z151,z490,z5,z6]),(0,[z1,z2,z3,z775,z5,z6]),(0,[z1,z2,z776,z4,z5,z6]),(0,[z1,z2,z3,z42,z198,z186]),(0,[z1,z2,z166,z777,z5,z6]),(0,[z1,z778,z3,z4,z5,z6])],[(0,[z37,z735,z3,z4,z5,z6]),(0,[z1,z779,z3,z4,z5,z6]),(0,[z15,z2,z3,z4,z5,z16]),(0,[z1,z151,z42,z5,z6,z10]),(0,[z67,z1,z2,z3,z5,z114]),(0,[z1,z2,z603,z4,z27,z6]),(0,[z11,z1,z2,z192,z5,z215]),(0,[z1,z780,z2,z3,z5,z6])],[(0,[z1,z2,z3,z781,z5,z6]),(0,[z782,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z783,z5,z6]),(0,[z1,z2,z3,z42,z248,z6]),(0,[z250,z1,z3,z42,z5,z6]),(0,[z1,z2,z4,z6,z68,z339]),(0,[z24,z1,z2,z3,z6,z8]),(0,[z1,z532,z3,z4,z188,z6])],[(0,[z1,z3,z4,z5,z784,z6]),(0,[z1,z2,z3,z785,z5,z6]),(0,[z1,z2,z3,z5,z786,z6]),(0,[z1,z2,z3,z84,z63,z6])]],
   [[(0,[z1,z2,z3,z4,z5,z787]),(0,[z37,z30,z3,z4,z5,z208]),(0,[z1,z2,z3,z788,z5,z6]),(0,[z24,z1,z2,z3,z4,z6]),(0,[z1,z4,z5,z6,z339,z103]),(0,[z54,z1,z3,z169,z311,z6]),(0,[z237,z508,z1,z3,z5,z10])],[(0,[z53,z2,z72,z21,z5,z6]),(0,[z153,z2,z3,z4,z5,z789]),(0,[z1,z2,z166,z21,z5,z6]),(0,[z790,z2,z3,z21,z5,z6])],[(0,[z1,z274,z3,z4,z27,z6])],[(0,[z1,z158,z3,z4,z590,z6]),(0,[z398,z1,z2,z3,z4,z6]),(0,[z237,z1,z3,z21,z5,z10]),(0,[z791,z2,z3,z4,z5,z6])],[(0,[z250,z1,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z248,z6]),(0,[z1,z2,z3,z249,z5,z6]),(0,[z61,z2,z3,z4,z180,z6]),(0,[z22,z1,z2,z3,z4,z29])],[(0,[z1,z2,z489,z42,z5,z6]),(0,[z1,z2,z792,z4,z5,z6]),(0,[z1,z3,z793,z4,z5,z6]),(0,[z1,z2,z3,z55,z311,z6]),(0,[z794,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z795,z6]),(0,[z1,z33,z3,z42,z5,z34]),(0,[z796,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z5,z763,z114])],[(0,[z1,z2,z3,z5,z797,z6]),(0,[z798,z1,z2,z3,z4,z6]),(0,[z1,z2,z354,z21,z5,z6]),(0,[z1,z2,z3,z799,z5,z6]),(0,[z1,z2,z171,z4,z5,z800])],[]],
   [[(0,[z1,z2,z3,z801,z5,z6]),(0,[z39,z2,z3,z102,z5,z6]),(0,[z1,z2,z411,z42,z5,z6]),(0,[z1,z128,z3,z4,z180,z6]),(0,[z11,z1,z128,z4,z5,z215]),(0,[z115,z2,z3,z4,z198,z186])],[(0,[z54,z1,z3,z445,z5,z6]),(0,[z0,z2,z3,z4,z552,z6]),(0,[z111,z1,z2,z3,z6,z68]),(0,[z69,z1,z2,z3,z311,z6]),(0,[z195,z1,z3,z4,z713,z6]),(0,[z62,z1,z2,z3,z5,z763])],[(0,[z1,z3,z4,z203,z306,z6])],[(0,[z1,z131,z3,z199,z5,z6]),(0,[z1,z2,z665,z42,z5,z6]),(0,[z1,z2,z3,z802,z5,z6]),(0,[z400,z1,z2,z42,z5,z6]),(0,[z1,z33,z3,z4,z5,z34]),(0,[z61,z2,z3,z42,z5,z6]),(0,[z1,z2,z3,z21,z728,z6])],[(0,[z1,z2,z3,z4,z803,z6]),(0,[z1,z2,z3,z804,z5,z6]),(0,[z12,z2,z3,z192,z5,z6]),(0,[z1,z3,z4,z5,z6,z805])],[(0,[z1,z3,z306,z445,z5,z6]),(0,[z1,z2,z3,z44,z311,z6]),(0,[z1,z2,z3,z42,z190,z6]),(0,[z2,z3,z5,z469,z127,z6])],[(0,[z20,z106,z3,z44,z5,z6]),(0,[z1,z806,z3,z4,z5,z6]),(0,[z1,z33,z3,z4,z5,z722]),(0,[z1,z807,z3,z4,z5,z6]),(0,[z1,z2,z3,z21,z808,z6]),(0,[z1,z2,z3,z809,z5,z6])],[(0,[z78,z2,z194,z4,z5,z6]),(0,[z444,z2,z3,z102,z5,z6]),(0,[z1,z2,z405,z164,z5,z6]),(0,[z1,z128,z3,z42,z5,z6]),(0,[z1,z2,z3,z42,z292,z6])]],
   [[(0,[z1,z2,z3,z5,z810,z6]),(0,[z1,z2,z3,z811,z5,z6]),(0,[z62,z1,z2,z3,z5,z140]),(0,[z368,z1,z3,z5,z6,z10]),(0,[z1,z2,z262,z4,z27,z6])],[(0,[z1,z2,z3,z280,z5,z6]),(0,[z61,z2,z3,z4,z5,z6]),(0,[z1,z812,z3,z4,z5,z6]),(0,[z813,z1,z2,z3,z5,z6]),(0,[z1,z2,z148,z42,z5,z6])],[(0,[z1,z2,z814,z4,z5,z6]),(0,[z2,z3,z4,z5,z737,z6]),(0,[z94,z1,z2,z815,z5,z6]),(0,[z816,z2,z3,z4,z5,z6]),(0,[z1,z2,z26,z21,z27,z6])],[(0,[z1,z2,z3,z4,z5,z817]),(0,[z111,z2,z3,z44,z5,z6]),(0,[z1,z818,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z190,z6]),(0,[z819,z1,z2,z3,z5,z6]),(0,[z443,z1,z3,z4,z73,z6]),(0,[z1,z2,z3,z820,z5,z6]),(0,[z1,z3,z5,z6,z200,z75]),(0,[z1,z2,z3,z42,z821,z6]),(0,[z61,z2,z3,z301,z5,z6])],[(0,[z584,z1,z3,z4,z73,z6]),(0,[z106,z1,z3,z4,z203,z6]),(0,[z1,z822,z3,z4,z5,z6]),(0,[z1,z3,z4,z5,z6,z75]),(0,[z444,z2,z3,z268,z5,z6])],[(1,[z735,z3,z4,z5,z6]),(0,[z1,z2,z42,z5,z207,z6]),(1,[z2,z3,z4,z5,z789]),(0,[z1,z128,z3,z4,z5,z6]),(0,[z1,z2,z3,z823,z5,z6]),(0,[z1,z2,z3,z5,z824,z6]),(0,[z1,z2,z825,z4,z5,z6]),(1,[z1,z3,z4,z713,z6]),(0,[z195,z368,z1,z3,z73,z6]),(0,[z1,z3,z4,z5,z34,z722]),(0,[z1,z2,z3,z4,z292,z6]),(0,[z71,z1,z2,z4,z732,z6]),(0,[z11,z1,z2,z4,z5,z800]),(0,[z1,z2,z3,z4,z5,z800])],[(0,[z1,z2,z3,z4,z5,z826]),(0,[z1,z3,z827,z4,z5,z6]),(0,[z54,z1,z405,z169,z5,z6]),(0,[z195,z1,z3,z21,z73,z6])],[(0,[z1,z2,z238,z42,z5,z6]),(0,[z67,z1,z2,z3,z5,z370]),(0,[z1,z128,z3,z301,z5,z6]),(0,[z1,z2,z3,z301,z292,z6]),(0,[z828,z3,z4,z5,z6,z302])]],
   [[(0,[z342,z1,z2,z42,z5,z6]),(0,[z1,z2,z4,z5,z6,z800])],[(0,[z1,z2,z3,z4,z821,z6]),(0,[z1,z2,z3,z829,z5,z6]),(0,[z54,z1,z432,z3,z5,z6]),(0,[z830,z2,z3,z4,z5,z6])],[(0,[z2,z735,z3,z4,z5,z6]),(0,[z37,z348,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z831,z6]),(0,[z1,z2,z3,z832,z5,z6]),(0,[z53,z2,z72,z42,z5,z6]),(0,[z1,z3,z121,z21,z5,z6]),(0,[z1,z2,z3,z4,z833,z6]),(0,[z1,z2,z3,z42,z834,z6]),(0,[z1,z2,z26,z240,z27,z6])],[(0,[z1,z2,z446,z42,z5,z6]),(0,[z1,z2,z3,z21,z203,z6]),(0,[z1,z3,z4,z5,z6,z835]),(0,[z1,z2,z3,z836,z5,z6]),(0,[z1,z2,z405,z55,z5,z6]),(0,[z1,z2,z837,z4,z5,z6]),(0,[z368,z1,z33,z3,z5,z6]),(0,[z838,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z6,z839]),(0,[z840,z1,z3,z4,z5,z6])],[(0,[z153,z2,z3,z4,z5,z317]),(0,[z1,z2,z3,z102,z311,z6]),(0,[z237,z1,z3,z42,z5,z10]),(0,[z1,z2,z3,z4,z198,z841])],[(0,[z250,z1,z3,z4,z6,z68]),(0,[z2,z3,z4,z842,z5,z6]),(0,[z1,z2,z3,z5,z6,z843]),(0,[z1,z2,z3,z4,z844,z6]),(0,[z1,z845,z3,z4,z5,z6])],[(0,[z0,z2,z3,z4,z127,z6]),(0,[z1,z2,z3,z5,z40,z631]),(0,[z846,z2,z3,z42,z5,z6])],[(0,[z0,z547,z2,z3,z4,z6]),(0,[z1,z2,z174,z42,z5,z6]),(0,[z1,z2,z3,z4,z847,z6]),(0,[z1,z76,z3,z21,z5,z6]),(0,[z848,z1,z2,z3,z4,z6])]],
   [[(0,[z1,z2,z3,z4,z5,z849]),(0,[z1,z3,z4,z5,z34,z449]),(0,[z53,z2,z72,z4,z5,z6]),(0,[z1,z224,z3,z21,z5,z6]),(0,[z790,z2,z3,z4,z5,z6]),(0,[z69,z1,z2,z405,z5,z6]),(0,[z2,z3,z4,z5,z6,z850]),(0,[z1,z2,z3,z4,z834,z6])],[(0,[z20,z2,z3,z203,z44,z6]),(0,[z23,z1,z3,z4,z234,z6]),(0,[z1,z2,z42,z5,z245,z6])],[(0,[z11,z1,z2,z4,z5,z19]),(0,[z1,z2,z3,z851,z5,z6]),(0,[z1,z3,z4,z5,z6,z852]),(0,[z1,z2,z135,z146,z5,z6]),(0,[z1,z2,z3,z5,z853,z6]),(0,[z237,z1,z3,z4,z5,z10]),(0,[z1,z2,z3,z4,z5,z722]),(0,[z854,z2,z3,z4,z5,z6]),(0,[z855,z1,z2,z3,z5,z6])],[(0,[z1,z2,z3,z856,z5,z6]),(0,[z1,z2,z405,z44,z5,z6]),(0,[z1,z2,z857,z4,z5,z6]),(0,[z153,z2,z3,z42,z5,z79]),(0,[z1,z2,z3,z384,z5,z662]),(0,[z1,z2,z145,z21,z5,z6]),(0,[z441,z2,z3,z7,z5,z6])],[(0,[z1,z2,z3,z4,z5,z858]),(0,[z514,z2,z3,z4,z5,z16]),(0,[z859,z2,z3,z4,z5,z6]),(0,[z846,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z860,z5,z6]),(0,[z105,z3,z386,z4,z5,z6]),(0,[z24,z1,z2,z3,z42,z6]),(0,[z1,z2,z3,z42,z861,z5]),(0,[z862,z1,z3,z4,z5,z6]),(0,[z1,z3,z4,z5,z863,z6]),(0,[z1,z2,z3,z21,z198,z186]),(0,[z1,z274,z3,z183,z5,z6]),(0,[z1,z2,z3,z864,z5,z6])],[(0,[z1,z2,z865,z4,z5,z6]),(0,[z69,z1,z2,z3,z212,z6]),(0,[z866,z2,z3,z4,z5,z6]),(0,[z54,z1,z3,z148,z5,z6])],[(0,[z1,z2,z3,z146,z5,z6]),(0,[z1,z2,z3,z867,z5,z6])]],
   [[(0,[z1,z2,z3,z868,z5,z6]),(0,[z2,z3,z869,z4,z5,z6]),(0,[z1,z3,z42,z5,z863,z6]),(0,[z1,z870,z3,z4,z5,z6]),(0,[z1,z871,z3,z4,z5,z6])],[(0,[z1,z2,z3,z872,z5,z6]),(0,[z1,z2,z4,z873,z5,z6]),(0,[z153,z2,z3,z4,z5,z79]),(0,[z22,z1,z2,z3,z42,z29]),(0,[z1,z2,z3,z786,z63,z6])],[(0,[z1,z2,z3,z4,z874,z6]),(0,[z441,z168,z2,z3,z5,z6]),(0,[z58,z1,z2,z777,z5,z6]),(0,[z2,z3,z4,z5,z734,z6])],[(0,[z1,z2,z3,z4,z861,z5]),(0,[z702,z1,z3,z4,z73,z6]),(0,[z1,z2,z26,z42,z27,z6]),(0,[z134,z1,z3,z148,z5,z6]),(0,[z1,z875,z3,z4,z5,z6]),(0,[z876,z1,z2,z3,z5,z6]),(0,[z877,z2,z3,z4,z5,z6])],[(0,[z1,z3,z4,z5,z878,z6]),(0,[z1,z2,z3,z4,z879,z6]),(0,[z1,z2,z3,z880,z5,z6]),(0,[z1,z2,z3,z5,z881,z6])],[(0,[z1,z2,z3,z4,z882,z6]),(0,[z1,z2,z3,z5,z883,z6]),(0,[z1,z884,z3,z4,z5,z6]),(0,[z1,z2,z151,z146,z5,z6]),(0,[z885,z2,z3,z4,z5,z6]),(0,[z1,z2,z90,z42,z5,z6]),(0,[z1,z2,z3,z4,z808,z6]),(0,[z1,z2,z3,z886,z5,z6])],[(0,[z1,z3,z121,z4,z117,z6]),(0,[z1,z158,z3,z21,z188,z6]),(0,[z1,z2,z3,z5,z887,z6]),(0,[z1,z353,z3,z273,z5,z6])],[(0,[z1,z2,z3,z888,z5,z6]),(0,[z153,z2,z3,z212,z5,z6]),(0,[z1,z2,z3,z5,z6,z889]),(0,[z1,z2,z3,z4,z890,z6]),(0,[z1,z2,z3,z891,z5,z6]),(0,[z195,z1,z3,z42,z73,z6]),(0,[z1,z2,z428,z42,z5,z6]),(0,[z1,z2,z3,z21,z180,z6]),(0,[z1,z3,z4,z5,z6,z892])]],
   [[(0,[z78,z2,z120,z4,z248,z6]),(0,[z1,z2,z3,z893,z5,z6]),(0,[z1,z2,z3,z55,z163,z6])],[(0,[z1,z2,z3,z21,z117,z6]),(0,[z106,z398,z1,z3,z4,z6]),(0,[z1,z2,z3,z7,z399,z6]),(0,[z62,z1,z2,z3,z5,z43]),(0,[z1,z2,z26,z4,z27,z6])],[(0,[z2,z3,z102,z894,z5,z6]),(0,[z1,z2,z405,z102,z5,z6])],[(0,[z1,z3,z121,z42,z5,z6]),(0,[z1,z895,z3,z4,z5,z6]),(0,[z1,z2,z3,z311,z40,z6]),(0,[z1,z2,z142,z42,z5,z6]),(1,[z1,z2,z3,z5,z763])],[(0,[z1,z2,z3,z4,z5,z896]),(0,[z1,z2,z3,z5,z6,z897]),(0,[z1,z2,z3,z4,z898,z6]),(0,[z492,z1,z2,z3,z63,z6]),(0,[z12,z197,z3,z4,z5,z6]),(0,[z1,z743,z3,z4,z5,z6])],[(0,[z94,z1,z2,z785,z5,z6]),(0,[z195,z1,z3,z4,z73,z6]),(0,[z562,z1,z2,z42,z5,z6])],[(0,[z1,z2,z3,z4,z5,z899]),(0,[z1,z2,z3,z900,z5,z6]),(0,[z1,z2,z3,z901,z5,z6]),(0,[z39,z441,z2,z3,z5,z6]),(0,[z1,z2,z3,z490,z235,z6]),(0,[z1,z2,z3,z5,z6,z200]),(0,[z1,z2,z3,z777,z5,z6]),(0,[z22,z1,z76,z3,z4,z29])],[(0,[z1,z2,z3,z4,z902,z6]),(0,[z1,z3,z512,z4,z73,z6]),(0,[z1,z903,z3,z4,z5,z6]),(0,[z1,z2,z91,z21,z5,z6])]],
   [[(0,[z1,z3,z4,z5,z6,z904]),(0,[z1,z2,z3,z905,z5,z6]),(0,[z1,z2,z3,z906,z5,z6]),(0,[z1,z76,z3,z42,z5,z6]),(0,[z1,z2,z3,z5,z907,z6]),(0,[z71,z1,z2,z183,z96,z6])],[(0,[z0,z2,z3,z4,z189,z6]),(0,[z1,z3,z121,z4,z5,z6]),(0,[z1,z2,z3,z21,z98,z6]),(0,[z908,z1,z2,z3,z4,z6]),(0,[z1,z224,z3,z42,z5,z6]),(0,[z1,z909,z3,z4,z5,z6])],[(0,[z37,z425,z3,z4,z5,z6]),(0,[z20,z2,z3,z894,z5,z6]),(0,[z1,z2,z3,z4,z203,z6]),(0,[z1,z2,z3,z4,z910,z6]),(0,[z1,z2,z3,z911,z5,z6]),(0,[z1,z2,z3,z912,z5,z6]),(0,[z1,z2,z3,z216,z5,z6])],[(0,[z54,z1,z3,z673,z5,z6]),(0,[z675,z2,z3,z44,z5,z6]),(0,[z1,z2,z3,z6,z8,z68]),(0,[z3,z4,z5,z6,z913,z302])],[(0,[z1,z2,z3,z21,z5,z6]),(0,[z250,z0,z3,z4,z5,z6]),(0,[z1,z914,z3,z4,z5,z6]),(0,[z1,z3,z4,z915,z5,z6])],[(0,[z2,z3,z4,z161,z5,z110]),(0,[z1,z2,z3,z5,z6,z916]),(0,[z1,z231,z135,z4,z5,z6]),(0,[z595,z1,z3,z169,z5,z6]),(0,[z2,z3,z21,z917,z5,z6]),(0,[z61,z2,z3,z192,z5,z6])],[(0,[z1,z2,z3,z4,z918,z6]),(0,[z1,z131,z3,z556,z5,z6]),(0,[z2,z3,z4,z894,z5,z6]),(0,[z0,z542,z2,z3,z4,z6]),(0,[z1,z76,z3,z4,z5,z6])],[(0,[z1,z224,z3,z4,z5,z6]),(0,[z919,z1,z2,z4,z5,z6]),(0,[z0,z2,z3,z4,z98,z6]),(0,[z1,z920,z3,z4,z5,z6]),(0,[z1,z921,z3,z4,z5,z6]),(0,[z1,z213,z3,z4,z73,z6]),(0,[z922,z2,z3,z4,z5,z6]),(0,[z1,z2,z154,z42,z5,z6]),(0,[z923,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z5,z6,z924]),(0,[z925,z1,z2,z3,z4,z6])]],
   [[(0,[z1,z2,z3,z926,z5,z6]),(0,[z1,z9,z827,z4,z5,z6]),(0,[z243,z2,z3,z4,z27,z6]),(0,[z368,z1,z2,z3,z63,z6])],[(0,[z1,z2,z3,z927,z5,z6]),(0,[z53,z12,z2,z4,z5,z6]),(0,[z1,z3,z928,z4,z5,z6]),(0,[z23,z2,z3,z4,z6,z302]),(0,[z108,z1,z151,z4,z190,z6]),(0,[z1,z2,z3,z929,z5,z6])],[(0,[z1,z2,z3,z930,z5,z6]),(0,[z0,z1,z3,z4,z234,z6]),(0,[z1,z2,z3,z4,z931,z6]),(0,[z1,z2,z3,z5,z932,z6]),(0,[z1,z2,z3,z21,z311,z6])],[(0,[z1,z2,z3,z4,z933,z6]),(0,[z62,z1,z2,z3,z5,z86]),(0,[z251,z1,z3,z4,z5,z10]),(0,[z1,z2,z3,z934,z5,z6]),(0,[z115,z2,z3,z21,z5,z6]),(0,[z1,z935,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z841,z29])],[(0,[z1,z3,z4,z5,z73,z110]),(0,[z1,z2,z3,z5,z6,z936]),(0,[z1,z2,z3,z240,z5,z6]),(0,[z1,z2,z3,z233,z5,z40]),(0,[z1,z2,z3,z4,z198,z186])],[(0,[z1,z2,z3,z5,z937,z6])],[(0,[z1,z2,z3,z4,z938,z6]),(0,[z1,z2,z614,z4,z96,z6]),(0,[z939,z2,z3,z42,z5,z6]),(0,[z1,z2,z21,z777,z5,z6])],[(0,[z1,z9,z362,z4,z5,z6]),(0,[z1,z2,z3,z940,z5,z6]),(0,[z1,z2,z3,z941,z5,z6]),(0,[z1,z33,z151,z42,z5,z6]),(0,[z1,z158,z3,z42,z188,z6]),(0,[z1,z2,z690,z42,z5,z6]),(0,[z1,z2,z3,z5,z942,z6]),(0,[z11,z1,z2,z4,z292,z215]),(0,[z943,z2,z3,z4,z5,z6])]],
   [[(0,[z2,z3,z4,z5,z79,z789]),(0,[z1,z2,z269,z42,z5,z6]),(0,[z1,z2,z3,z42,z180,z6]),(0,[z1,z944,z3,z4,z5,z6]),(0,[z1,z945,z3,z4,z5,z6])],[(0,[z1,z2,z74,z42,z5,z6]),(0,[z1,z2,z3,z4,z946,z6]),(0,[z243,z2,z3,z5,z469,z6]),(0,[z58,z1,z2,z42,z5,z6]),(0,[z1,z274,z3,z42,z5,z6]),(0,[z1,z2,z3,z21,z947,z6])],[(0,[z1,z3,z948,z4,z5,z6]),(0,[z1,z2,z3,z42,z117,z6]),(0,[z250,z1,z3,z4,z5,z10]),(0,[z949,z2,z3,z4,z5,z6])],[],[(0,[z54,z1,z3,z4,z5,z110]),(0,[z105,z85,z3,z280,z5,z6]),(0,[z1,z2,z3,z4,z950,z6]),(0,[z1,z2,z3,z199,z248,z6]),(0,[z0,z368,z1,z2,z3,z6]),(0,[z1,z3,z4,z5,z6,z951]),(0,[z1,z351,z3,z4,z5,z34]),(0,[z303,z1,z3,z4,z5,z10]),(0,[z464,z1,z3,z4,z73,z6]),(0,[z939,z2,z3,z4,z5,z6])],[(0,[z105,z85,z3,z42,z5,z6]),(0,[z1,z2,z3,z952,z5,z6]),(0,[z1,z2,z3,z5,z6,z953]),(0,[z2,z3,z4,z5,z507,z16]),(0,[z153,z2,z3,z21,z5,z79]),(0,[z243,z3,z151,z4,z5,z6]),(0,[z1,z33,z3,z4,z311,z6]),(0,[z1,z158,z3,z4,z188,z6]),(0,[z1,z2,z3,z21,z954,z6]),(0,[z1,z2,z3,z955,z5,z6])],[(0,[z1,z2,z3,z4,z956,z6]),(0,[z1,z2,z3,z4,z957,z6]),(0,[z39,z2,z3,z5,z6,z413]),(0,[z1,z2,z3,z958,z5,z6]),(1,[z1,z827,z4,z5,z6]),(0,[z1,z3,z4,z5,z539,z10]),(0,[z1,z2,z3,z4,z180,z6])],[(0,[z1,z2,z3,z959,z5,z6]),(0,[z1,z2,z3,z960,z5,z6]),(0,[z1,z274,z3,z4,z5,z6]),(0,[z54,z1,z3,z961,z5,z6]),(0,[z1,z2,z579,z42,z5,z6]),(0,[z1,z2,z3,z42,z5,z962]),(0,[z1,z2,z26,z4,z732,z6]),(0,[z963,z2,z3,z4,z5,z6])]],
   [[(0,[z1,z2,z964,z4,z5,z6]),(0,[z1,z2,z3,z4,z117,z6]),(0,[z0,z2,z3,z4,z737,z6]),(0,[z111,z441,z2,z3,z5,z6]),(0,[z1,z2,z135,z42,z5,z6]),(0,[z1,z2,z3,z301,z180,z6])],[(0,[z438,z2,z3,z102,z5,z6]),(0,[z22,z1,z2,z3,z4,z499]),(0,[z1,z2,z3,z965,z5,z6]),(0,[z1,z966,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z967,z6]),(0,[z968,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z42,z98,z6]),(0,[z0,z2,z3,z21,z124,z6]),(0,[z595,z1,z151,z42,z5,z6])],[(0,[z105,z85,z3,z4,z5,z6]),(0,[z1,z3,z4,z5,z969,z6]),(0,[z2,z3,z4,z737,z124,z6]),(0,[z15,z2,z3,z5,z8,z16]),(0,[z24,z1,z2,z4,z6,z339]),(0,[z1,z2,z3,z970,z5,z6]),(0,[z1,z2,z3,z282,z5,z6])],[(0,[z105,z3,z4,z5,z6,z515]),(1,[z2,z711,z4,z5,z6]),(0,[z1,z2,z3,z971,z5,z6]),(0,[z15,z111,z2,z3,z5,z16]),(0,[z1,z2,z3,z972,z5,z6]),(0,[z1,z2,z3,z4,z973,z6]),(0,[z974,z2,z3,z4,z5,z6]),(0,[z1,z3,z4,z975,z5,z6]),(0,[z62,z1,z2,z3,z5,z149])],[(0,[z1,z2,z3,z42,z5,z6]),(0,[z1,z2,z3,z976,z5,z6]),(0,[z1,z2,z3,z21,z6,z68]),(0,[z108,z1,z151,z146,z5,z6]),(0,[z977,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z962]),(0,[z1,z3,z21,z5,z6,z978]),(0,[z1,z2,z3,z979,z5,z6]),(0,[z1,z2,z26,z546,z27,z6])],[(0,[z1,z2,z4,z5,z6,z980]),(0,[z981,z1,z2,z3,z4,z6]),(0,[z1,z2,z3,z982,z5,z6]),(0,[z1,z2,z3,z5,z40,z763])],[(0,[z1,z2,z3,z983,z5,z6]),(0,[z24,z111,z1,z2,z3,z6]),(0,[z2,z3,z4,z5,z984,z6]),(0,[z1,z2,z3,z985,z5,z6]),(0,[z12,z128,z3,z4,z5,z6]),(0,[z12,z2,z3,z4,z292,z6]),(0,[z1,z986,z3,z4,z5,z6])]],
   [[(0,[z1,z2,z3,z4,z98,z6]),(0,[z1,z2,z3,z4,z5,z987]),(0,[z1,z2,z3,z4,z988,z6]),(0,[z989,z1,z2,z3,z4,z6]),(0,[z1,z2,z3,z4,z186,z522]),(0,[z595,z1,z151,z4,z5,z6]),(0,[z1,z2,z405,z21,z5,z6])],[(0,[z1,z2,z3,z990,z5,z6]),(0,[z1,z2,z3,z991,z5,z6]),(0,[z992,z1,z2,z3,z5,z6]),(0,[z1,z2,z218,z21,z5,z6]),(0,[z1,z2,z3,z5,z993,z6]),(0,[z429,z1,z2,z3,z5,z43]),(0,[z562,z1,z2,z4,z96,z6])],[(0,[z398,z1,z2,z3,z212,z6]),(0,[z11,z1,z197,z4,z5,z215]),(0,[z1,z780,z160,z3,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6]),(0,[z1,z3,z164,z445,z5,z6]),(0,[z1,z2,z3,z994,z5,z6]),(0,[z1,z2,z3,z4,z995,z6]),(0,[z1,z996,z3,z4,z5,z6]),(0,[z0,z2,z3,z4,z6,z68]),(0,[z23,z2,z3,z21,z161,z6]),(0,[z1,z2,z151,z42,z5,z6]),(0,[z1,z2,z3,z42,z311,z6]),(0,[z1,z2,z3,z997,z5,z6])],[(0,[z1,z168,z3,z164,z5,z6]),(0,[z1,z2,z3,z998,z5,z6]),(0,[z1,z3,z4,z188,z713,z6]),(0,[z71,z1,z2,z42,z96,z6]),(0,[z115,z2,z3,z42,z5,z6]),(0,[z1,z3,z21,z975,z5,z6]),(0,[z1,z2,z520,z21,z5,z6]),(0,[z62,z64,z2,z3,z5,z114])],[(0,[z1,z2,z3,z4,z999,z6]),(0,[z0,z2,z3,z249,z124,z6]),(0,[z94,z1,z4,z5,z6,z103]),(0,[z1,z2,z3,z1000,z5,z6]),(0,[z1,z2,z3,z301,z5,z6])],[(0,[z85,z3,z4,z5,z234,z6]),(0,[z54,z1,z3,z306,z5,z6]),(0,[z23,z224,z3,z4,z161,z6]),(0,[z1,z3,z5,z6,z8,z103]),(0,[z1,z168,z3,z5,z617,z6]),(0,[z908,z1,z2,z3,z42,z6])],[(0,[z1,z2,z3,z1001,z5,z6]),(0,[z1,z608,z3,z164,z5,z6]),(0,[z1,z2,z3,z1002,z5,z6]),(0,[z1,z2,z171,z155,z5,z28])]],
   [[(0,[z1,z2,z3,z1003,z5,z6]),(0,[z1,z3,z4,z604,z73,z6]),(0,[z1,z33,z3,z4,z5,z706]),(0,[z71,z1,z274,z4,z96,z6]),(0,[z1,z2,z3,z233,z5,z763])],[(0,[z1,z2,z320,z21,z5,z6]),(0,[z1,z2,z3,z4,z311,z6]),(0,[z54,z1,z600,z3,z5,z6]),(0,[z1,z1004,z3,z4,z5,z6]),(0,[z492,z1,z2,z3,z404,z6]),(0,[z1,z2,z3,z5,z1005,z6]),(0,[z1,z197,z3,z192,z5,z6]),(0,[z1006,z1,z2,z3,z5,z6])],[(0,[z1007,z1,z2,z3,z5,z110]),(0,[z1,z2,z3,z4,z1008,z6]),(0,[z1,z2,z3,z1009,z5,z6]),(0,[z94,z2,z72,z4,z5,z6]),(0,[z78,z2,z711,z4,z5,z6]),(0,[z1,z2,z3,z1010,z5,z6]),(0,[z1,z2,z3,z212,z188,z6]),(0,[z115,z2,z3,z4,z5,z6]),(0,[z71,z1,z2,z4,z96,z6]),(0,[z1,z2,z3,z5,z6,z1011]),(0,[z22,z1,z160,z3,z4,z29])],[(0,[z1,z33,z405,z4,z5,z6]),(0,[z1,z2,z3,z1012,z5,z6]),(0,[z1,z2,z3,z42,z5,z1013]),(0,[z1,z2,z3,z1014,z5,z6])],[(0,[z1,z2,z3,z1015,z5,z6]),(0,[z23,z2,z3,z4,z553,z6]),(0,[z1,z2,z5,z6,z8,z339]),(0,[z1,z2,z3,z21,z25,z6]),(0,[z368,z2,z3,z5,z127,z6]),(0,[z1,z1016,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z186,z841])],[(0,[z1,z2,z3,z4,z1017,z6]),(0,[z1,z2,z3,z1018,z5,z6]),(0,[z1019,z2,z3,z4,z5,z6]),(0,[z1,z2,z21,z42,z5,z6]),(1,[z1,z2,z4,z732,z6]),(0,[z1,z2,z3,z5,z327,z6]),(0,[z22,z1,z2,z3,z4,z841])],[(0,[z1,z2,z3,z1020,z5,z6]),(0,[z0,z2,z3,z4,z313,z6]),(0,[z23,z2,z3,z4,z388,z6]),(0,[z1,z9,z135,z269,z5,z6]),(0,[z1,z2,z3,z4,z713,z6]),(0,[z1021,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z1022,z5,z6]),(0,[z1023,z1,z2,z3,z4,z5])],[(0,[z1,z2,z3,z4,z1024,z6]),(0,[z1,z2,z3,z4,z6,z1025]),(0,[z1,z2,z496,z4,z27,z6]),(0,[z1,z2,z3,z1026,z5,z6]),(0,[z2,z3,z4,z5,z6,z302]),(0,[z1,z2,z3,z4,z1027,z6]),(0,[z1,z1028,z3,z4,z5,z6]),(0,[z1,z2,z3,z7,z55,z6])]],
   [[(0,[z1,z2,z3,z1029,z5,z6]),(0,[z1,z2,z3,z4,z1030,z6]),(0,[z78,z2,z120,z21,z5,z6]),(0,[z1,z2,z3,z4,z1031,z6]),(0,[z398,z1,z168,z2,z3,z6]),(0,[z1032,z1,z2,z5,z6,z339]),(0,[z1,z2,z3,z4,z947,z6]),(0,[z1,z9,z135,z277,z5,z6]),(0,[z1,z2,z777,z42,z5,z6]),(0,[z1033,z1,z2,z3,z4,z6])],[(0,[z1,z498,z3,z4,z188,z6]),(0,[z1,z2,z3,z4,z737,z6]),(0,[z1,z2,z3,z4,z5,z1013])],[(0,[z1,z2,z3,z21,z5,z208]),(0,[z108,z1,z151,z21,z5,z6]),(0,[z1,z2,z970,z42,z5,z6]),(0,[z54,z1,z3,z152,z5,z6]),(0,[z2,z3,z42,z5,z6,z302])],[(0,[z1,z1034,z3,z4,z5,z6]),(0,[z398,z1,z2,z3,z42,z6]),(0,[z0,z2,z3,z42,z124,z6]),(0,[z1035,z1,z2,z3,z5,z6]),(0,[z1036,z2,z3,z4,z5,z6])],[(0,[z105,z1,z3,z4,z311,z6]),(0,[z1,z2,z3,z1037,z5,z6]),(0,[z1,z131,z3,z4,z248,z6]),(0,[z1,z2,z3,z4,z954,z6]),(0,[z1,z405,z4,z5,z6,z10]),(0,[z1038,z2,z3,z4,z5,z6]),(0,[z1039,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z1040,z5,z6]),(0,[z105,z3,z4,z569,z5,z6]),(0,[z1,z2,z3,z1041,z5,z6]),(0,[z1,z2,z3,z4,z1042,z6]),(0,[z1,z2,z3,z1043,z5,z6]),(0,[z1044,z1,z2,z3,z5,z6]),(0,[z1,z274,z3,z4,z96,z6])],[(0,[z85,z735,z3,z4,z5,z6]),(0,[z1,z2,z3,z42,z6,z68]),(0,[z1,z2,z3,z4,z1045,z6]),(0,[z11,z1,z2,z21,z5,z215])],[(0,[z1,z2,z3,z1046,z5,z6]),(0,[z54,z398,z1,z2,z3,z6]),(0,[z1,z2,z3,z4,z1047,z6]),(0,[z1,z2,z3,z1048,z5,z6]),(0,[z2,z3,z21,z5,z6,z302])]],
   [[(0,[z1,z2,z3,z1049,z5,z6]),(0,[z610,z1,z151,z4,z5,z6])],[(0,[z2,z711,z72,z4,z5,z6]),(0,[z0,z2,z3,z4,z124,z6]),(0,[z1,z2,z405,z42,z5,z6]),(0,[z243,z9,z3,z4,z5,z6]),(0,[z1,z1050,z3,z4,z5,z6]),(0,[z1,z1051,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z1052,z6]),(0,[z94,z1,z2,z21,z5,z6]),(0,[z1,z3,z4,z1053,z5,z6]),(0,[z1,z2,z218,z42,z5,z6]),(0,[z1054,z2,z3,z4,z5,z6])],[(0,[z15,z24,z2,z3,z4,z16]),(0,[z1,z135,z151,z42,z5,z6]),(0,[z675,z2,z3,z516,z5,z6]),(0,[z1,z2,z467,z42,z5,z6]),(0,[z1,z274,z3,z21,z5,z6]),(0,[z1,z2,z3,z1055,z5,z6])],[(0,[z1,z2,z3,z4,z6,z68]),(0,[z23,z2,z3,z42,z161,z6]),(0,[z1,z2,z1056,z4,z5,z6])],[(0,[z1,z2,z3,z1057,z5,z6]),(0,[z2,z3,z212,z5,z6,z16]),(0,[z62,z1,z2,z3,z311,z6]),(0,[z1,z2,z1058,z4,z5,z6])],[(0,[z508,z1,z2,z3,z5,z6]),(0,[z1,z2,z589,z42,z5,z6]),(0,[z1,z2,z3,z55,z786,z6]),(0,[z1,z2,z3,z36,z198,z186])],[(0,[z105,z85,z3,z21,z5,z6]),(0,[z1,z1059,z3,z4,z5,z6]),(1,[z2,z3,z894,z5,z6]),(0,[z1,z2,z405,z4,z5,z6]),(0,[z1060,z2,z3,z21,z5,z6])]],
   [[(0,[z1,z2,z218,z4,z5,z6]),(0,[z2,z3,z4,z917,z5,z6]),(0,[z1061,z1,z2,z3,z4,z6])],[(0,[z1,z2,z3,z4,z1062,z6]),(0,[z1,z2,z3,z1063,z5,z6]),(0,[z3,z4,z5,z127,z234,z6]),(0,[z1,z158,z151,z42,z5,z6]),(0,[z333,z1,z2,z4,z96,z6]),(0,[z1,z2,z3,z1064,z5,z6])],[(0,[z105,z3,z4,z5,z127,z6]),(0,[z23,z2,z3,z4,z161,z6]),(0,[z1,z2,z541,z42,z5,z6]),(0,[z69,z1,z2,z3,z786,z6])],[(0,[z1,z3,z4,z5,z1065,z6]),(0,[z840,z441,z3,z4,z5,z6])],[(0,[z1,z9,z3,z4,z5,z110]),(0,[z78,z2,z120,z4,z117,z6]),(0,[z1,z9,z143,z4,z5,z6]),(0,[z1,z2,z3,z5,z6,z1066]),(0,[z828,z1,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z1067,z6]),(0,[z1,z2,z405,z4,z311,z6]),(0,[z1,z2,z3,z42,z25,z6]),(0,[z1068,z2,z3,z21,z5,z6])],[(0,[z1,z2,z3,z4,z1069,z6]),(0,[z1,z2,z405,z74,z5,z6]),(0,[z1,z2,z218,z4,z311,z6]),(0,[z12,z2,z3,z21,z5,z6])],[(0,[z1,z2,z3,z556,z248,z6]),(0,[z20,z2,z3,z44,z5,z6]),(0,[z111,z1,z2,z5,z6,z339]),(0,[z1,z2,z3,z546,z5,z6]),(0,[z1,z304,z3,z183,z5,z6]),(0,[z11,z12,z2,z4,z5,z215]),(0,[z848,z441,z2,z3,z4,z6])]],
   [[(0,[z1,z1070,z3,z4,z5,z6]),(0,[z1,z2,z3,z1071,z5,z6]),(0,[z1,z2,z3,z1072,z5,z6]),(0,[z855,z1,z160,z3,z5,z6])],[(0,[z37,z491,z3,z4,z5,z6]),(0,[z586,z2,z3,z4,z5,z16]),(0,[z78,z2,z120,z42,z5,z6]),(0,[z1,z3,z121,z199,z5,z6]),(0,[z1,z2,z3,z4,z6,z1073]),(0,[z250,z1,z3,z5,z6,z8]),(0,[z1074,z1,z3,z4,z5,z6]),(0,[z1,z2,z3,z1075,z5,z6]),(0,[z1076,z1,z2,z3,z5,z6]),(0,[z1,z2,z4,z777,z5,z6])],[(0,[z1,z2,z1077,z4,z5,z6]),(0,[z1078,z1,z2,z3,z5,z6])],[(0,[z1,z2,z3,z42,z5,z208]),(0,[z39,z2,z3,z51,z5,z6]),(0,[z94,z12,z2,z4,z5,z6]),(0,[z108,z1,z151,z42,z5,z6]),(0,[z378,z1,z3,z4,z73,z6]),(0,[z1079,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z25,z6]),(0,[z1,z2,z512,z42,z5,z6])],[(0,[z108,z1,z827,z4,z5,z6]),(0,[z1,z158,z3,z4,z713,z6]),(0,[z1,z128,z3,z192,z5,z6]),(0,[z1,z2,z3,z192,z292,z6])],[(0,[z1080,z1,z3,z5,z234,z6]),(0,[z1,z2,z3,z490,z190,z6]),(0,[z1,z2,z3,z4,z5,z1081]),(0,[z1,z2,z3,z1082,z5,z6])],[(0,[z1,z2,z3,z21,z126,z6]),(0,[z1,z1083,z3,z4,z5,z6]),(0,[z15,z3,z4,z5,z103,z16]),(0,[z250,z111,z1,z3,z5,z6]),(0,[z243,z368,z2,z3,z5,z6]),(0,[z71,z1,z2,z21,z96,z6])],[(0,[z78,z2,z120,z4,z5,z6]),(0,[z1,z2,z21,z487,z5,z6]),(0,[z11,z1,z2,z42,z5,z215]),(0,[z1,z2,z3,z192,z5,z6])]],
   [[(0,[z2,z3,z4,z161,z737,z6]),(0,[z1,z2,z5,z6,z750,z339]),(0,[z1,z33,z3,z4,z5,z81])],[(0,[z1,z2,z3,z4,z5,z208]),(0,[z108,z1,z151,z4,z5,z6]),(0,[z1,z2,z3,z277,z5,z6]),(0,[z1,z2,z4,z5,z800,z215])],[(0,[z1,z2,z3,z1084,z5,z6]),(0,[z1,z2,z3,z4,z1085,z6]),(0,[z1,z168,z3,z961,z5,z6]),(0,[z1,z168,z3,z273,z5,z6]),(0,[z1,z304,z3,z21,z5,z6]),(0,[z1,z274,z3,z282,z5,z6])],[(0,[z1,z3,z4,z5,z34,z110]),(0,[z94,z1,z2,z42,z5,z6]),(0,[z1,z2,z21,z501,z5,z6]),(0,[z529,z1,z2,z3,z495,z6]),(0,[z62,z1,z2,z3,z5,z114])],[(0,[z78,z2,z120,z199,z5,z6]),(0,[z1,z1086,z3,z4,z5,z6]),(0,[z62,z1,z2,z405,z5,z6]),(0,[z1,z2,z3,z1087,z5,z6]),(0,[z1,z2,z3,z4,z1088,z6]),(0,[z1,z2,z3,z5,z220,z40]),(0,[z1,z2,z1089,z4,z5,z6])],[(0,[z1,z2,z3,z1090,z5,z6]),(0,[z1,z1091,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z1092,z6]),(0,[z111,z39,z2,z3,z5,z6]),(1,[z1,z3,z961,z5,z6]),(0,[z1,z2,z3,z1093,z5,z6]),(0,[z11,z1,z2,z4,z5,z215]),(0,[z1094,z1,z3,z4,z5,z6]),(0,[z1,z2,z3,z36,z5,z6])],[(0,[z1,z2,z3,z4,z5,z1095]),(0,[z37,z368,z1,z3,z5,z6]),(0,[z1,z2,z3,z4,z1096,z6]),(0,[z1,z2,z3,z4,z5,z1097]),(0,[z1,z1098,z3,z4,z5,z6]),(0,[z1,z2,z3,z212,z5,z6]),(0,[z1,z2,z1099,z4,z5,z6])],[(0,[z1,z2,z3,z4,z1100,z6]),(0,[z1,z2,z166,z269,z5,z6]),(0,[z11,z1,z2,z301,z5,z215]),(0,[z1,z2,z3,z4,z786,z6])]],
   [[(0,[z1,z2,z3,z5,z810,z110]),(0,[z1,z2,z3,z1101,z5,z6]),(0,[z632,z2,z3,z4,z5,z16]),(0,[z32,z2,z3,z102,z5,z6]),(0,[z1,z2,z3,z146,z235,z6]),(0,[z1,z3,z4,z5,z6,z978]),(0,[z12,z2,z3,z4,z180,z6])],[(0,[z94,z1,z2,z4,z5,z6]),(0,[z23,z1,z160,z3,z4,z6]),(0,[z1,z2,z135,z970,z5,z6])],[(0,[z1,z3,z4,z311,z6,z10]),(0,[z1102,z1,z3,z21,z5,z6])],[(0,[z105,z85,z3,z4,z98,z6]),(0,[z15,z2,z3,z4,z68,z16]),(0,[z1103,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z136,z453,z6])],[(0,[z1,z2,z3,z1104,z5,z6]),(0,[z78,z12,z2,z4,z5,z6]),(0,[z1,z1105,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z6,z789]),(0,[z1,z2,z3,z4,z5,z841])],[(0,[z37,z30,z3,z4,z5,z110]),(0,[z1,z2,z3,z5,z6,z8]),(0,[z1,z2,z3,z1106,z5,z6]),(0,[z1,z3,z4,z5,z6,z1107])],[(0,[z1,z2,z3,z7,z695,z6]),(0,[z1,z3,z42,z5,z234,z6]),(0,[z1108,z2,z3,z4,z5,z6]),(0,[z1060,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z6,z1109]),(0,[z1,z1110,z3,z4,z5,z6])],[(0,[z1,z2,z3,z1111,z5,z6]),(0,[z1,z2,z3,z1112,z5,z6]),(0,[z1113,z1,z2,z3,z4,z6]),(0,[z12,z2,z3,z42,z5,z6]),(0,[z1,z2,z3,z1114,z5,z6])]],
   [[(0,[z1,z2,z3,z445,z5,z6]),(0,[z1,z2,z3,z1115,z5,z6]),(0,[z1,z2,z3,z199,z117,z6]),(0,[z1,z2,z450,z21,z5,z6]),(0,[z1,z2,z3,z4,z1116,z6]),(0,[z1,z3,z4,z5,z713,z6]),(0,[z1,z158,z3,z4,z173,z6]),(0,[z1,z3,z42,z5,z6,z1107]),(0,[z1,z2,z4,z1117,z5,z6])],[(0,[z1,z168,z3,z306,z5,z6]),(0,[z1,z2,z1118,z4,z5,z6]),(0,[z1,z2,z560,z42,z5,z6]),(0,[z1,z2,z3,z1119,z5,z6])],[(0,[z1,z2,z3,z1120,z5,z6]),(0,[z1,z2,z1121,z4,z5,z6]),(0,[z1,z2,z3,z1122,z5,z6]),(0,[z1,z2,z3,z5,z6,z1123]),(0,[z1,z827,z151,z4,z5,z6])],[(0,[z1,z3,z151,z4,z5,z110]),(0,[z1,z3,z21,z5,z234,z6]),(0,[z1124,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z564,z55,z6]),(0,[z1,z2,z3,z1125,z5,z6]),(0,[z1,z2,z150,z42,z5,z6])],[(0,[z1,z2,z3,z5,z6,z1126]),(0,[z94,z78,z2,z4,z5,z6]),(0,[z78,z2,z4,z5,z6,z236]),(0,[z1,z1127,z3,z4,z5,z6]),(0,[z1,z2,z3,z1128,z5,z6]),(0,[z1068,z2,z3,z4,z5,z6])],[(0,[z105,z85,z3,z4,z126,z6]),(0,[z12,z2,z3,z4,z5,z6]),(0,[z1129,z1,z3,z4,z5,z6]),(0,[z1,z2,z3,z5,z6,z1130]),(0,[z71,z1,z2,z282,z96,z6]),(0,[z1131,z1,z2,z3,z5,z6])],[(0,[z1,z3,z164,z4,z5,z110]),(0,[z1132,z1,z2,z3,z4,z5]),(0,[z1080,z1,z2,z3,z5,z6]),(0,[z1,z160,z3,z21,z5,z6]),(1,[z1,z2,z3,z4,z841])],[(0,[z237,z1,z3,z4,z5,z110]),(0,[z1007,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z42,z126,z6]),(0,[z53,z2,z72,z18,z5,z6]),(0,[z1,z2,z4,z5,z1133,z6]),(0,[z94,z24,z1,z2,z4,z6]),(0,[z1,z2,z827,z4,z5,z6]),(0,[z1,z2,z405,z4,z25,z6]),(0,[z12,z2,z3,z301,z5,z6]),(0,[z925,z441,z2,z3,z4,z6])]],
   [[(0,[z1,z2,z362,z42,z5,z6]),(0,[z250,z1,z4,z5,z6,z339]),(0,[z1,z2,z218,z4,z25,z6]),(0,[z1,z3,z4,z961,z5,z6]),(0,[z1,z2,z3,z21,z1134,z6]),(0,[z1,z2,z3,z198,z327,z186])],[(0,[z1,z3,z164,z961,z5,z6]),(0,[z1,z2,z21,z550,z5,z6]),(0,[z1,z304,z3,z282,z5,z6])],[(0,[z11,z61,z2,z4,z5,z215]),(0,[z69,z1,z2,z3,z63,z6])],[(0,[z1,z735,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z1135,z6]),(0,[z1,z2,z3,z199,z5,z6]),(0,[z1,z2,z3,z4,z5,z789]),(0,[z1,z304,z3,z42,z5,z6]),(0,[z1,z2,z3,z4,z6,z1136])],[(0,[z37,z436,z3,z4,z5,z6]),(0,[z1,z131,z3,z21,z5,z6]),(0,[z1,z2,z4,z5,z732,z6]),(0,[z1,z2,z3,z1137,z5,z6])],[(0,[z1,z2,z3,z4,z126,z6]),(0,[z1,z2,z651,z42,z5,z6]),(0,[z1,z2,z652,z21,z5,z6]),(0,[z0,z2,z3,z4,z6,z302]),(0,[z250,z24,z1,z3,z4,z6]),(0,[z1,z2,z3,z21,z235,z6]),(0,[z1,z2,z3,z4,z1138,z6]),(0,[z1,z151,z42,z5,z73,z6]),(0,[z1,z2,z405,z169,z5,z6]),(0,[z1,z2,z3,z48,z201,z6]),(0,[z1,z1139,z3,z4,z5,z6])],[(0,[z105,z1,z3,z4,z98,z6])],[(0,[z1,z1140,z3,z4,z5,z6]),(0,[z1141,z1,z3,z4,z5,z6]),(0,[z54,z1,z3,z5,z6,z200]),(0,[z1,z2,z3,z1142,z5,z6]),(0,[z1,z3,z4,z5,z722,z10])]],
   [[(0,[z1,z2,z3,z1143,z5,z6]),(0,[z1,z2,z591,z42,z5,z6]),(0,[z1,z1144,z3,z4,z5,z6]),(0,[z61,z197,z3,z4,z5,z6])],[(0,[z105,z1,z151,z42,z5,z6]),(0,[z1,z1145,z3,z4,z5,z6]),(0,[z1,z304,z3,z4,z5,z6]),(0,[z1,z35,z3,z21,z5,z6])],[(0,[z1,z60,z151,z4,z5,z6]),(0,[z94,z1,z2,z4,z6,z68]),(0,[z1,z3,z4,z5,z1146,z6]),(0,[z2,z3,z4,z5,z6,z1147])],[(0,[z37,z1,z3,z4,z98,z6]),(0,[z15,z250,z3,z4,z5,z16]),(0,[z243,z2,z3,z4,z96,z6]),(0,[z1,z2,z42,z5,z6,z588]),(0,[z1,z3,z4,z5,z6,z913])],[(0,[z1,z2,z3,z5,z6,z1148]),(0,[z243,z195,z3,z4,z73,z6]),(0,[z1149,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z416,z5,z170]),(0,[z1,z197,z3,z4,z292,z6])],[(0,[z1,z2,z3,z4,z1150,z6]),(0,[z1,z2,z3,z5,z6,z763])],[(0,[z37,z1,z151,z42,z5,z6]),(0,[z1,z3,z4,z5,z6,z103]),(0,[z1,z2,z3,z1151,z5,z6]),(0,[z1152,z2,z3,z4,z5,z6]),(0,[z595,z1,z3,z629,z5,z6])],[(0,[z1,z2,z3,z5,z1153,z6]),(0,[z15,z2,z3,z4,z5,z789]),(0,[z64,z2,z3,z21,z5,z6])]],
   [[(0,[z1,z2,z3,z4,z5,z1154]),(0,[z54,z1,z3,z517,z5,z6]),(0,[z1,z2,z3,z1155,z5,z6]),(0,[z2,z3,z4,z5,z6,z1156])],[(0,[z1,z2,z3,z1157,z5,z6]),(0,[z15,z2,z4,z5,z339,z16]),(0,[z1,z3,z42,z5,z6,z103]),(0,[z2,z3,z4,z6,z68,z302]),(0,[z1,z2,z3,z4,z6,z1158]),(0,[z1,z2,z3,z4,z1159,z6]),(0,[z243,z2,z3,z21,z5,z6]),(0,[z1,z2,z3,z1160,z5,z6]),(0,[z1102,z1,z3,z4,z5,z6]),(0,[z69,z1,z2,z3,z495,z6]),(0,[z1,z1161,z3,z4,z5,z6]),(0,[z1,z35,z3,z233,z5,z40])],[(0,[z1,z2,z3,z7,z212,z6]),(1,[z1,z2,z777,z5,z6])],[(0,[z37,z30,z3,z21,z5,z6]),(0,[z555,z2,z3,z44,z5,z6]),(0,[z1,z2,z4,z5,z6,z1162]),(0,[z1,z2,z3,z4,z1163,z6]),(0,[z1,z2,z1164,z4,z5,z6]),(0,[z1,z1165,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z198,z59]),(0,[z1,z2,z171,z216,z5,z28])],[(0,[z37,z1,z3,z4,z311,z6]),(0,[z105,z735,z3,z4,z5,z6]),(0,[z1,z3,z121,z556,z5,z6]),(0,[z1,z2,z3,z4,z1166,z6]),(0,[z39,z2,z3,z894,z5,z6]),(0,[z1,z9,z3,z4,z190,z6])],[(0,[z1,z2,z171,z21,z5,z28])],[(0,[z37,z47,z3,z4,z5,z6]),(0,[z1,z2,z3,z1167,z5,z6]),(0,[z398,z153,z2,z3,z4,z6]),(0,[z15,z94,z2,z4,z5,z16]),(0,[z1,z3,z21,z5,z6,z103]),(0,[z1,z3,z164,z5,z6,z200])],[(0,[z1,z2,z3,z4,z1168,z6]),(0,[z1,z2,z3,z5,z6,z1169]),(0,[z1,z3,z21,z306,z5,z6]),(0,[z1170,z1,z2,z4,z5,z6]),(0,[z1,z2,z1171,z4,z5,z6]),(0,[z1,z2,z42,z5,z6,z339]),(0,[z1,z135,z827,z4,z5,z6]),(0,[z1,z2,z3,z4,z1172,z6]),(0,[z2,z3,z4,z5,z6,z1173]),(0,[z1,z160,z3,z42,z5,z6]),(0,[z1,z2,z3,z5,z6,z1174])]],
   [[(0,[z1175,z1,z2,z3,z4,z6]),(0,[z1,z131,z3,z4,z117,z6]),(0,[z1,z2,z3,z1176,z5,z6]),(0,[z454,z1,z2,z3,z4,z29])],[(0,[z53,z2,z72,z611,z5,z6])],[(0,[z2,z3,z4,z161,z98,z6]),(0,[z23,z2,z3,z4,z127,z6]),(0,[z24,z1,z2,z3,z21,z6]),(0,[z1,z2,z3,z5,z6,z1177]),(0,[z1,z2,z3,z1178,z5,z6]),(0,[z618,z1,z2,z42,z5,z6])],[(0,[z1,z2,z3,z1179,z5,z6]),(0,[z1,z2,z3,z1180,z5,z6]),(0,[z0,z2,z3,z4,z534,z6]),(0,[z54,z441,z2,z3,z5,z6]),(0,[z1,z168,z3,z5,z6,z75]),(0,[z1,z2,z3,z1181,z5,z6]),(0,[z441,z2,z3,z5,z63,z6])],[(0,[z1,z2,z3,z21,z5,z110]),(0,[z20,z441,z2,z3,z5,z6]),(0,[z1,z2,z21,z5,z6,z339]),(0,[z195,z1,z3,z469,z73,z6]),(0,[z1182,z1,z2,z3,z5,z6]),(0,[z368,z1,z2,z3,z55,z6]),(0,[z1,z202,z3,z4,z188,z6]),(0,[z1,z2,z3,z7,z201,z6])],[(0,[z1,z2,z3,z1183,z5,z6]),(0,[z1,z131,z3,z42,z5,z6]),(0,[z20,z398,z2,z3,z44,z6]),(0,[z398,z1,z2,z3,z21,z6]),(0,[z1,z2,z3,z1184,z5,z6]),(0,[z1,z2,z1185,z4,z5,z6]),(0,[z1,z160,z3,z4,z5,z6]),(0,[z1,z2,z3,z192,z180,z6]),(0,[z1,z2,z3,z1186,z5,z6])],[(0,[z1,z2,z3,z42,z235,z6]),(0,[z22,z1,z2,z3,z21,z29])],[(0,[z1,z1187,z3,z4,z5,z6]),(0,[z78,z2,z120,z556,z5,z6]),(0,[z1,z2,z3,z1188,z5,z6]),(0,[z1,z2,z42,z5,z6,z623]),(0,[z1,z2,z3,z4,z1134,z6]),(0,[z1,z1189,z3,z4,z5,z6])]],
   [[(0,[z1,z2,z3,z4,z5,z1190]),(0,[z1,z2,z3,z5,z40,z246]),(0,[z1191,z2,z3,z4,z5,z6]),(0,[z607,z2,z3,z381,z5,z6]),(0,[z798,z1,z2,z3,z21,z6])],[(0,[z1,z2,z3,z1192,z5,z6]),(0,[z1,z2,z3,z4,z6,z1193]),(0,[z1,z2,z3,z42,z5,z1194]),(0,[z1,z2,z13,z21,z5,z6]),(0,[z1,z1195,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z1196,z6]),(0,[z0,z2,z3,z4,z5,z110]),(0,[z37,z3,z4,z5,z127,z6]),(0,[z1,z3,z4,z5,z1197,z6]),(0,[z1,z2,z3,z894,z5,z6]),(0,[z474,z1,z2,z42,z5,z6]),(0,[z1,z35,z3,z42,z5,z6])],[(0,[z1,z131,z3,z4,z5,z6]),(0,[z1,z2,z1198,z4,z5,z6]),(0,[z94,z111,z1,z2,z5,z6]),(0,[z54,z1,z3,z5,z6,z75]),(0,[z1132,z1,z2,z3,z42,z5]),(0,[z11,z1,z2,z4,z180,z215]),(0,[z1,z2,z3,z7,z786,z6])],[(0,[z78,z120,z121,z4,z5,z6]),(0,[z1199,z1,z2,z3,z4,z6]),(0,[z1,z3,z5,z1200,z234,z6]),(0,[z1,z2,z3,z4,z235,z6]),(0,[z1,z2,z3,z4,z6,z1201])],[(0,[z1,z2,z656,z42,z5,z6]),(0,[z105,z1,z405,z4,z5,z6]),(0,[z1,z2,z3,z212,z73,z6]),(0,[z1,z2,z3,z1202,z5,z6])],[(0,[z1,z2,z3,z4,z1203,z6]),(0,[z24,z1,z3,z4,z6,z103]),(0,[z71,z1,z304,z4,z96,z6]),(0,[z1,z2,z4,z27,z732,z6])],[(0,[z250,z1,z3,z4,z5,z110]),(0,[z1204,z1,z2,z3,z5,z6]),(0,[z1,z1205,z3,z4,z5,z6]),(0,[z20,z2,z3,z381,z5,z6]),(0,[z1,z2,z3,z4,z5,z1194]),(0,[z585,z2,z3,z51,z5,z6])]],
   [[(0,[z250,z1,z3,z4,z5,z34]),(0,[z1,z2,z3,z1206,z5,z6]),(0,[z1207,z2,z3,z4,z5,z6]),(0,[z1,z35,z3,z4,z5,z6]),(0,[z237,z1,z3,z5,z200,z10]),(0,[z64,z2,z3,z42,z5,z6]),(0,[z1,z2,z1208,z4,z5,z6])],[(0,[z1,z3,z4,z5,z1209,z6]),(0,[z368,z23,z1,z2,z3,z6]),(0,[z1,z2,z3,z1210,z5,z6]),(0,[z2,z3,z4,z5,z6,z1211]),(0,[z1,z2,z3,z1212,z5,z6]),(0,[z1213,z1,z3,z4,z5,z6]),(0,[z2,z3,z4,z198,z186,z302])],[(0,[z37,z1,z405,z4,z5,z6]),(0,[z1,z2,z3,z1214,z5,z6]),(0,[z153,z2,z3,z4,z5,z275]),(0,[z1,z3,z306,z42,z5,z6]),(0,[z1,z2,z3,z269,z5,z6]),(0,[z243,z2,z3,z42,z5,z6]),(0,[z1,z731,z3,z21,z5,z6])],[(0,[z1,z2,z3,z556,z117,z6]),(0,[z1,z2,z1215,z4,z5,z6]),(0,[z94,z1,z2,z5,z6,z8]),(0,[z1,z3,z1216,z4,z5,z6]),(0,[z476,z1,z3,z4,z73,z6]),(0,[z1,z2,z3,z4,z1217,z6]),(0,[z61,z128,z3,z4,z5,z6]),(0,[z61,z2,z3,z4,z292,z6])],[(0,[z37,z30,z3,z42,z5,z6]),(0,[z53,z2,z711,z4,z5,z6]),(0,[z1,z33,z3,z4,z5,z538])],[(0,[z1,z2,z3,z1218,z5,z6]),(0,[z1,z1219,z3,z4,z5,z6]),(0,[z1,z2,z3,z490,z5,z6]),(0,[z1,z2,z3,z233,z5,z170]),(1,[z1,z2,z3,z786,z6])],[(0,[z1,z2,z1220,z4,z5,z6]),(0,[z64,z2,z3,z4,z5,z6]),(0,[z398,z2,z3,z4,z6,z16]),(0,[z1,z2,z3,z1221,z5,z6]),(0,[z1,z2,z171,z42,z5,z28]),(0,[z1023,z1,z2,z3,z42,z5]),(0,[z1,z2,z3,z136,z55,z6]),(0,[z1,z608,z3,z74,z5,z6]),(0,[z1,z2,z21,z646,z5,z6])],[(0,[z23,z3,z4,z161,z234,z6]),(0,[z382,z1,z2,z42,z5,z6]),(0,[z1,z2,z3,z1222,z5,z6]),(0,[z1,z2,z3,z42,z1223,z6]),(0,[z1,z2,z3,z384,z5,z40]),(0,[z1,z128,z3,z4,z292,z6])]],
   [[(0,[z243,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z127,z98,z6]),(0,[z2,z3,z711,z4,z5,z6]),(0,[z1,z2,z219,z42,z5,z6]),(0,[z1224,z1,z3,z42,z5,z6]),(0,[z441,z2,z3,z21,z5,z6])],[(0,[z1,z1225,z3,z4,z5,z6]),(1,[z1,z3,z4,z5,z722]),(0,[z1,z3,z233,z5,z40,z75])],[(0,[z37,z30,z3,z4,z5,z6]),(0,[z1226,z2,z3,z4,z5,z6]),(0,[z1,z3,z961,z169,z5,z6]),(0,[z1,z2,z3,z1227,z5,z6])],[(0,[z105,z85,z3,z445,z5,z6]),(0,[z106,z1,z3,z21,z5,z6]),(0,[z1,z2,z3,z1228,z5,z6]),(0,[z1,z3,z151,z4,z190,z6]),(0,[z598,z1,z3,z4,z73,z6]),(0,[z2,z3,z4,z5,z1229,z6]),(0,[z1,z197,z3,z21,z5,z6])],[(0,[z1,z1230,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z1231,z6]),(0,[z54,z1,z218,z169,z5,z6]),(0,[z1,z2,z3,z5,z469,z6]),(0,[z1,z3,z42,z5,z6,z75]),(0,[z1,z2,z4,z732,z96,z6]),(0,[z1,z2,z171,z4,z5,z28]),(1,[z1,z2,z4,z5,z800])],[(0,[z1,z2,z3,z42,z5,z110]),(0,[z1,z2,z3,z4,z1232,z6]),(0,[z1,z2,z3,z1233,z5,z6]),(0,[z1,z2,z143,z42,z5,z6]),(0,[z1,z2,z3,z4,z1223,z6])],[(0,[z1,z3,z4,z5,z234,z6]),(0,[z1,z2,z3,z1234,z5,z6]),(0,[z1,z2,z3,z556,z5,z6]),(0,[z1224,z1,z3,z4,z5,z6]),(0,[z398,z1,z2,z3,z63,z6]),(0,[z2,z3,z4,z161,z6,z68]),(0,[z1,z9,z428,z4,z5,z6])],[(0,[z153,z2,z3,z4,z5,z468]),(0,[z333,z1,z151,z4,z5,z6]),(0,[z1,z151,z273,z42,z5,z6]),(0,[z1,z2,z1235,z4,z5,z6]),(0,[z1,z2,z3,z1236,z5,z6])]],
   [[(0,[z1,z2,z3,z1237,z5,z6]),(0,[z1,z2,z3,z1238,z5,z6]),(0,[z1,z9,z135,z21,z5,z6]),(0,[z1,z2,z405,z5,z40,z6]),(0,[z1239,z2,z3,z42,z5,z6])],[(0,[z1,z2,z3,z1240,z5,z6]),(0,[z1032,z1,z2,z3,z5,z6]),(0,[z1,z3,z21,z5,z6,z75]),(0,[z1,z2,z3,z7,z683,z6])],[(0,[z37,z0,z3,z4,z73,z6]),(0,[z1,z2,z3,z18,z5,z6]),(0,[z1,z2,z3,z1241,z5,z6]),(0,[z1,z2,z3,z5,z1242,z6]),(0,[z1243,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z110]),(0,[z2,z120,z711,z4,z5,z6]),(0,[z398,z1,z2,z3,z7,z6]),(0,[z1244,z1,z3,z4,z5,z6]),(1,[z2,z3,z4,z737,z6]),(0,[z1,z2,z3,z5,z1200,z6]),(0,[z1,z2,z3,z1245,z5,z6]),(0,[z177,z1,z2,z42,z5,z6])],[(0,[z2,z3,z4,z5,z789,z16]),(0,[z1,z2,z3,z815,z5,z6]),(0,[z1,z2,z3,z4,z1246,z6]),(0,[z862,z1,z3,z42,z5,z6]),(0,[z1,z1247,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z6,z841])],[(0,[z2,z3,z894,z44,z5,z6]),(0,[z15,z2,z3,z21,z5,z16]),(0,[z1,z2,z3,z1248,z5,z6]),(0,[z1,z2,z42,z5,z6,z693])],[(0,[z1,z2,z3,z4,z5,z1249]),(0,[z1,z2,z3,z961,z5,z6]),(0,[z1239,z2,z3,z4,z5,z6]),(0,[z1,z1250,z3,z4,z5,z6])],[(0,[z1,z2,z3,z1251,z5,z6]),(0,[z1,z2,z3,z146,z190,z6]),(0,[z54,z1,z3,z169,z25,z6]),(0,[z1,z2,z3,z1252,z5,z6]),(0,[z1,z3,z4,z5,z6,z722]),(0,[z1,z1253,z3,z4,z5,z6]),(0,[z1,z2,z4,z5,z28,z800])]]]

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
theorem pb1 : chunkB SB 1 ((bkA.flatten.flatten.drop 525).take 520) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb2 : chunkB SB 1 ((bkA.flatten.flatten.drop 1045).take 225) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pbend : ((bkA.flatten.flatten.drop 1270)).isEmpty = true := by
  decide +kernel

theorem windowsB : windowsG (chunkB SB 1) bkA.flatten.flatten 0 [525, 520, 225] = true :=
  windowsG_cons pb0 (windowsG_cons pb1 (windowsG_cons pb2 (windowsG_nil pbend)))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc0 : chunkOK 5 ((bkB.flatten.drop 0).take 105).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc1 : chunkOK 5 ((bkB.flatten.drop 105).take 97).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc2 : chunkOK 5 ((bkB.flatten.drop 202).take 54).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pcend : ((bkB.flatten.drop 256)).isEmpty = true := by
  decide +kernel

theorem windowsC : windowsF 5 bkB.flatten 0 [105, 97, 54] = true :=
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

end PEqualNP.Outside.L_meta_88545

theorem PEqualNP.Outside.L_meta_88545 :
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4008372960 * 2 ^ 32 + 4006144512) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4008372960 * 2 ^ 32 + 4006144512) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_88545.solve