import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_88537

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
  Nat.testBit (4008372936 * 2 ^ 32 + 4007717376) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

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
  [(0x400056270c870e15#64 ++ 0xff44fe7f1d8f1e3f#64 : BitVec 128),
   (0x0119309174b362cc#64 ++ 0x3fbb3193fef3e3cc#64 : BitVec 128),
   (0x02c2c163a301b770#64 ++ 0x2ec3c1e3e303fff0#64 : BitVec 128),
   (0x80ec01d8035801aa#64 ++ 0xf7fc01fc03fc03ff#64 : BitVec 128),
   (0x08f7ba0003eed800#64 ++ 0x3bfffe0003fffc00#64 : BitVec 128),
   (0x04ffedfed8000000#64 ++ 0x3cfffffffc000000#64 : BitVec 128)]

def witness : Circuit :=
  ⟨[⟨.or, [0, 1]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [9, 4]⟩, ⟨.and, [8, 5]⟩, ⟨.or, [3, 11]⟩, ⟨.and, [7, 12]⟩, ⟨.or, [13, 10]⟩, ⟨.and, [6, 14]⟩], 15⟩

def mkw (a b : BitVec 64) : W := a ++ b

def z0 : W := mkw 0x0119309174b362cc 0x3fbb3193fef3e3cc

def z1 : W := mkw 0x02c2c163a301b770 0x2ec3c1e3e303fff0

def z2 : W := mkw 0x04ffedfed8000000 0x3cfffffffc000000

def z3 : W := mkw 0x07fffdffffb3f7fc 0x3ffffffffff3fffc

def z4 : W := mkw 0x08f7ba0003eed800 0x3bfffe0003fffc00

def z5 : W := mkw 0x400056270c870e15 0xff44fe7f1d8f1e3f

def z6 : W := mkw 0x80ec01d8035801aa 0xf7fc01fc03fc03ff

def z7 : W := mkw 0x04e6cd6e88000000 0x0044ce6c00000000

def z8 : W := mkw 0x0813ba0000a6d800 0x3bbbfe0002f3fc00

def z9 : W := mkw 0x0119309174b362cc 0x15383193fcf003cc

def z10 : W := mkw 0x48357e270cef4e15 0xff7cfe7f1dff1e3f

def z11 : W := mkw 0x80000000035801aa 0x00000000027001c0

def z12 : W := mkw 0x0413a800d0000000 0x00030000e0000000

def z13 : W := mkw 0x883d3a9800fe488a 0xd13c3e1c00fc000f

def z14 : W := mkw 0x0000000120012240 0x2e830183e203e3c0

def z15 : W := mkw 0x0413ec26d8000000 0x0803fe03fc000000

def z16 : W := mkw 0x4000462608040c11 0xc044ce6c010c1c33

def z17 : W := mkw 0x42c2d767af87bf75 0xffc7ffffff8fffff

def z18 : W := mkw 0x00c2c16280000000 0x2cc3c1e3e0000000

def z19 : W := mkw 0x400016040c860805 0xd1043e1c1c8c000f

def z20 : W := mkw 0x800801d8001001aa 0xc40001fc000003ff

def z21 : W := mkw 0x84ffedfed81001aa 0xfcfffffffc0003ff

def z22 : W := mkw 0x0100000174012244 0x00000003fc000000

def z23 : W := mkw 0x0000100104830204 0x3f0030131c83020c

def z24 : W := mkw 0x0111300174a36244 0x08033003fc03e000

def z25 : W := mkw 0x80e4014803480122 0xc044006c010c0033

def z26 : W := mkw 0x4000120104870e15 0xc3000000018f1e3f

def z27 : W := mkw 0x80c00140035801aa 0xe7c001e003fc03ff

def z28 : W := mkw 0x802c00980058008a 0xd13c001c00fc000f

def z29 : W := mkw 0x400056260c860c15 0xd144fe7c1d8c1c3f

def z30 : W := mkw 0x020000012301b770 0x020000000303fff0

def z31 : W := mkw 0x0800120003eed800 0x0300000003fffc00

def z32 : W := mkw 0x04ffa9d8d0000000 0x00bb0180e0000000

def z33 : W := mkw 0x84ffedfedb5801aa 0xfffffffffffc03ff

def z34 : W := mkw 0x04ffedfed8000000 0x107cfe7c1c000000

def z35 : W := mkw 0x400056270c870e15 0x0800fe031c031c00

def z36 : W := mkw 0x82e6c16a83489532 0xc044c06c010c1c33

def z37 : W := mkw 0x01192090703060c8 0x37bb0190e2f0e3cc

def z38 : W := mkw 0x06ffedfffb01b770 0x3effffffff03fff0

def z39 : W := mkw 0x0011300000a24000 0x3bbb300002f3e000

def z40 : W := mkw 0x01080091741122cc 0x04000193fc0003cc

def z41 : W := mkw 0x0119309174b362cc 0x133830101ef3e3cc

def z42 : W := mkw 0x0202c023a001b650 0x0803c003e003fc00

def z43 : W := mkw 0x040801d8d0000000 0x00000180e0000000

def z44 : W := mkw 0x0000442608000000 0x3c44fe7f1c000000

def z45 : W := mkw 0x02c28141a301b770 0x02830180e303fff0

def z46 : W := mkw 0x00ec01d800000000 0x34fc01fc00000000

def z47 : W := mkw 0x80000000035801aa 0xc300000003fc03ff

def z48 : W := mkw 0x400044270c010615 0xfc44fe7f1c00023f

def z49 : W := mkw 0x02d3f163a3a3f770 0x3ffbf1e3e3f3fff0

def z50 : W := mkw 0x00c0014003000120 0x26c001e0030003f0

def z51 : W := mkw 0x82eec1fba359b7fa 0xffffc1ffe3ffffff

def z52 : W := mkw 0x44ffffffdc870e15 0xfffffffffd8f1e3f

def z53 : W := mkw 0xc02c169c0cde088f 0xd13c3e1c1cfc000f

def z54 : W := mkw 0x42c2d7678f879f35 0xff44fe7f1d8f1e3f

def z55 : W := mkw 0x00c0014003000120 0x0040006001000030

def z56 : W := mkw 0x411976b77cb76edd 0xffffffffffffffff

def z57 : W := mkw 0x81fd31d977fb63ee 0xffff31ffffffe3ff

def z58 : W := mkw 0x88ffbbd803fed9aa 0xfffffffc03ffffff

def z59 : W := mkw 0x82cac1fba311b7fa 0xeec3c1ffe303ffff

def z60 : W := mkw 0xc0e4476e0b4c0d33 0xc044ce6c010c1c33

def z61 : W := mkw 0x06e6cd6fab01b770 0x2ec7cfefe303fff0

def z62 : W := mkw 0x04eecdfed8000000 0x0444cffffc000000

def z63 : W := mkw 0x411936945cb6488d 0xd13c3e1c1cfc000f

def z64 : W := mkw 0x08f7fe260beed800 0x3ffffe7f1ffffc00

def z65 : W := mkw 0x83fff1fbf7fbf7fe 0xfffff1ffffffffff

def z66 : W := mkw 0x09ffba9177fffacc 0x3fffff93ffffffcc

def z67 : W := mkw 0x0000000100010200 0x2e00000300030200

def z68 : W := mkw 0x0119309054b2408c 0x113830101cf0000c

def z69 : W := mkw 0x03dbf1f3f7b3f7fc 0x3ffbf1f3fff3fffc

def z70 : W := mkw 0x813d309854fa408e 0xd13c301c1cfc000f

def z71 : W := mkw 0x0119309054b2408c 0x3dbb3193fcf0000c

def z72 : W := mkw 0x02c28140a300b160 0x00830180e200e1c0

def z73 : W := mkw 0x84e6cd6e8b480122 0xc044ce6c010c0033

def z74 : W := mkw 0x02e6c163a349b770 0x3fffc1e3e3fffff0

def z75 : W := mkw 0x0100100124b362cc 0x0300000002f3e3cc

def z76 : W := mkw 0x0af7fb63a3efff70 0x3fffffe3e3fffff0

def z77 : W := mkw 0xc4ffffffdfdf0fbf 0xffffffffffff1fff

def z78 : W := mkw 0x02c2c163a0012770 0x2cc3c1e3e00003f0

def z79 : W := mkw 0x4119329174b76edd 0xffbb3193ffffffff

def z80 : W := mkw 0x020000012001b650 0x000000000003fc00

def z81 : W := mkw 0x00c280012301b240 0x2ec3c183e303ffc0

def z82 : W := mkw 0x80ec01d8035801aa 0xc0fc01ec037c01f3

def z83 : W := mkw 0xc1fd77ff7fff6fff 0xffffffffffffffff

def z84 : W := mkw 0x0af7ba0123efff70 0x3bfffe0003fffff0

def z85 : W := mkw 0x400056270c870e15 0xc700007f1d8f1e3f

def z86 : W := mkw 0x02c2d363a387bf70 0x3fc7ffe3e38ffff0

def z87 : W := mkw 0x48353e040cee4805 0xd13c3e1c1cfc000f

def z88 : W := mkw 0x00e4000003480000 0x33fc000003fc0000

def z89 : W := mkw 0x041bedfed8000000 0x0c03fffffc000000

def z90 : W := mkw 0x4000020000040c11 0xc0000000010c1c33

def z91 : W := mkw 0x00c2800003009000 0x2ac3c0000303fc00

def z92 : W := mkw 0x06cac5fffb01b770 0x2ec3c1ffff03fff0

def z93 : W := mkw 0x802c00980058008a 0xf7bc019c02fc03cf

def z94 : W := mkw 0x01192090703060c8 0x00bb0180e270e1c0

def z95 : W := mkw 0x04ffedfed8100088 0x3ffffffffef003cc

def z96 : W := mkw 0x400856b70c970e9d 0xfffcffff1fff1fff

def z97 : W := mkw 0x80ec01d8035801aa 0xd1bc019c02fc01cf

def z98 : W := mkw 0x84ffa9d8d35801aa 0x00bb0180e27001c0

def z99 : W := mkw 0x08240a00004c0800 0x00040e00000c0000

def z100 : W := mkw 0x04ffedfedb000120 0x3effffffff0003f0

def z101 : W := mkw 0x80ec01d8035801aa 0xc3b8018003fc03ff

def z102 : W := mkw 0x0813ba0000a6d800 0x0803fe000003fc00

def z103 : W := mkw 0x0008009000100088 0x1138001000f0000c

def z104 : W := mkw 0x04ffedfedb009000 0x3effffffff03fc00

def z105 : W := mkw 0x00f7e96280000000 0x3cffffe3e0000000

def z106 : W := mkw 0x0837ba0000eed800 0x193ffe0000fffc00

def z107 : W := mkw 0x08f7a8000368d000 0x00bb00000270e000

def z108 : W := mkw 0x48f7fe270fefde15 0xfffffe7f1ffffe3f

def z109 : W := mkw 0x400056270c870e15 0xc344ce6c018f1e3f

def z110 : W := mkw 0x0000000000100088 0x0300000002f003cc

def z111 : W := mkw 0x0011300120a36240 0x3fbb3183e2f3e3c0

def z112 : W := mkw 0x44ffedffdc010615 0xfcfffffffc00023f

def z113 : W := mkw 0x411176277ca76e55 0x0803fe03fc03fc00

def z114 : W := mkw 0x03d3f163f7a3f774 0x2ec3f1e3ff03fff0

def z115 : W := mkw 0x08353a0000ee4800 0x113c3e0000fc0000

def z116 : W := mkw 0x02004163a0012770 0x040001e3e00003f0

def z117 : W := mkw 0x410856b77c972edd 0xff44fffffd8f1fff

def z118 : W := mkw 0x00e4000003480000 0x00440000010c0000

def z119 : W := mkw 0x4100120124b76edd 0xc300000003ffffff

def z120 : W := mkw 0x0119309054b2408c 0x37b831901ef003cc

def z121 : W := mkw 0x00f7b80000a24000 0x3bfffe0002f3e000

def z122 : W := mkw 0x041becb6d8000000 0x3cbbff93fc000000

def z123 : W := mkw 0x00f7a80000000000 0x00bb000000000000

def z124 : W := mkw 0x00e4120003ce0800 0x3bfcfe0003ff1c00

def z125 : W := mkw 0x0019209050000000 0x3cbb3193fc000000

def z126 : W := mkw 0x401176270ca74e15 0xfffffe7f1ffffe3f

def z127 : W := mkw 0x08f7ba0107efda04 0x3ffffe131ffffe0c

def z128 : W := mkw 0x0000402300010610 0x2e40c06301031e30

def z129 : W := mkw 0x08e68a00034c9800 0x33fcce0003fc1c00

def z130 : W := mkw 0x0613ec27f801b650 0x0803fe03fc03fc00

def z131 : W := mkw 0x0af7bb40a3eef960 0x3bffff80e3fffdc0

def z132 : W := mkw 0x0cfffffedbeed800 0x3ffffffffffffc00

def z133 : W := mkw 0x0119329174b76acc 0x3fffff93ffffffcc

def z134 : W := mkw 0x44e6df6f8c870e15 0xff44fe7f1d8f1e3f

def z135 : W := mkw 0x802c01d8005801aa 0xd53c01fc00fc03ff

def z136 : W := mkw 0x0af7a940a368f160 0x00bb0180e270e1c0

def z137 : W := mkw 0x84ffedfed858008a 0xfdfffffffcfc000f

def z138 : W := mkw 0x040845fed8000000 0x3c44fffffc000000

def z139 : W := mkw 0x0000000000000000 0xf744007c018c023f

def z140 : W := mkw 0x86ffedfffb59b7fa 0xffffffffffffffff

def z141 : W := mkw 0x80ec01d8035801aa 0x33fc018003fc01c0

def z142 : W := mkw 0x05fffdfedcb2408c 0x3dfffffffcf0000c

def z143 : W := mkw 0x00e6800003489000 0x3bffc00003fffc00

def z144 : W := mkw 0x02004163a301b770 0x060001e3e303fff0

def z145 : W := mkw 0x0000442608000000 0x0800fe031c000000

def z146 : W := mkw 0x84ffa9d8d35801aa 0xf7ff01fce3fc03ff

def z147 : W := mkw 0x0813ba0003eed800 0x0b03fe0003fffc00

def z148 : W := mkw 0x0008009000100088 0x37b8019002f003cc

def z149 : W := mkw 0x043d6dfed8000000 0x143c3ffffc000000

def z150 : W := mkw 0x0000402300010610 0xff44c07f018f1e3f

def z151 : W := mkw 0x88e68b48034c9922 0xc044ce6c010c1c33

def z152 : W := mkw 0x00c2c163a0012240 0x2ec3c1e3e203e3c0

def z153 : W := mkw 0x81fd21d8737861ea 0xf7ff01fce3fce3ff

def z154 : W := mkw 0x0000000000000000 0x33440000018c0000

def z155 : W := mkw 0x400044270c010615 0xc400007f1c00023f

def z156 : W := mkw 0x42c2c567af01b775 0xeec3c1ffff03ffff

def z157 : W := mkw 0x802c00980058008a 0x0038000000700000

def z158 : W := mkw 0x4cffffffdfefde15 0xfffffffffffffe3f

def z159 : W := mkw 0x440857ffdc870e15 0xff44fffffd8f1e3f

def z160 : W := mkw 0x80ec01d80058008a 0xf5fc01fc00fc000f

def z161 : W := mkw 0x0000100104830204 0x030000000083020c

def z162 : W := mkw 0x040845fed8000000 0x040001fffc000000

def z163 : W := mkw 0x80000000035801aa 0xf744007c03fc03ff

def z164 : W := mkw 0x0000442608000000 0xff44fe7f1d8c023f

def z165 : W := mkw 0x02c28140a300b160 0x2ac3c180e303fdc0

def z166 : W := mkw 0x04ffedfed8000000 0x08bbff83fc000000

def z167 : W := mkw 0x01192090703060c8 0x3cbb3193fe70e1c0

def z168 : W := mkw 0x8119309177fb63ee 0xffbb3193ffffe3ff

def z169 : W := mkw 0x80ec01d8035801aa 0x00b80180027001c0

def z170 : W := mkw 0x89ffbbd977fffbee 0xffffffffffffffff

def z171 : W := mkw 0xc8ffffff0fffdfbf 0xffffffff1fffffff

def z172 : W := mkw 0x80fd21d8535801aa 0xffff31fffffc03ff

def z173 : W := mkw 0x05fffdfffcb362cc 0x3ffffffffef3e3cc

def z174 : W := mkw 0x043fecbed8000000 0x183ffe1ffc000000

def z175 : W := mkw 0x0c13fe26d8a6d800 0x0803fe03fc03fc00

def z176 : W := mkw 0x400016050c870a05 0xff043e1f1c8f020f

def z177 : W := mkw 0x08ffba9053eed800 0x3fffff93fffffc00

def z178 : W := mkw 0x0011320000a64800 0x3bfffe0003fffc00

def z179 : W := mkw 0x04ffaddcd8000000 0x10bf3f9cfc000000

def z180 : W := mkw 0x02c2c567ab01b770 0x3ec7ffffff03fff0

def z181 : W := mkw 0x04d3ed66d8000000 0x2cc3ffe3fc000000

def z182 : W := mkw 0x0011200050000000 0x08033003fc000000

def z183 : W := mkw 0x0008009000100088 0xf7fc01fc03fc03ff

def z184 : W := mkw 0x043d2c9c58000000 0x103c3e1c1c000000

def z185 : W := mkw 0x0000120000860800 0x0800fe0000031c00

def z186 : W := mkw 0x0000402200000410 0x0040c06001001c30

def z187 : W := mkw 0x08e68a00034c9800 0x0044ce00010c1c00

def z188 : W := mkw 0x02cac1f3a311b7f8 0x3ffbc1f3e3f3fffc

def z189 : W := mkw 0x0cf7fe26dbeed800 0x3bfffe03fffffc00

def z190 : W := mkw 0x411976b77cb76edd 0x3fbbff93fef3ffcc

def z191 : W := mkw 0x02c2c16283009530 0x0040c06001001c30

def z192 : W := mkw 0x0ae6cb63a34dbf70 0x2ec7cfe3e30ffff0

def z193 : W := mkw 0x02c2c16283009530 0x26c0c1e003001ff0

def z194 : W := mkw 0xc0ec57ff0fdf0fbf 0xfffcffff1fff1fff

def z195 : W := mkw 0x0100100004b2408c 0x0100000000f0000c

def z196 : W := mkw 0x08f7ba0003eed800 0x03bb000003fffc00

def z197 : W := mkw 0x0402cc2688000000 0x0000ce0000000000

def z198 : W := mkw 0x0002c02280000000 0x0803c003e0000000

def z199 : W := mkw 0x0900120127fffacc 0x0300000003ffffcc

def z200 : W := mkw 0x020000002300b160 0x000000000200e1c0

def z201 : W := mkw 0x84ffedfedb480122 0xfcfffffffd0c0033

def z202 : W := mkw 0x4000120104870e15 0xf744007c018f1e3f

def z203 : W := mkw 0x0000120000860800 0x3b44fe00018f1c00

def z204 : W := mkw 0x00ffa9d800000000 0x3cfffffc00000000

def z205 : W := mkw 0x020000012301b770 0x2e830183e303fff0

def z206 : W := mkw 0x02c04163a3012770 0x26c001e3e30003f0

def z207 : W := mkw 0x08f7ba0003eed800 0x117cfe0001fc1c00

def z208 : W := mkw 0x02c2c162a300b570 0x00c3c1e0e300fdf0

def z209 : W := mkw 0x08ffba9003fed888 0x3fffff9003ffffcc

def z210 : W := mkw 0x0100100124b362cc 0x2f830183e2f3e3cc

def z211 : W := mkw 0x06ffedfefb00b160 0x3cfffffffe00e1c0

def z212 : W := mkw 0xc0ec13d907df0fbf 0xf7fc01fc03ff1fff

def z213 : W := mkw 0x802c0098035801aa 0xd33c001c03fc03ff

def z214 : W := mkw 0x400056270c870e15 0x2e40fe631d031e30

def z215 : W := mkw 0x02c2c163a301b770 0x048301e3e200e3f0

def z216 : W := mkw 0x42c2d767af87bf75 0x2ec3ffe3ff03fff0

def z217 : W := mkw 0x02c2c163a301b770 0x0440c1e3e1001ff0

def z218 : W := mkw 0x400056270c870e15 0xd904fe1f1c8f1c0f

def z219 : W := mkw 0x400056272c872e55 0xffc7ffffff8fffff

def z220 : W := mkw 0x00e4014800000000 0x0044006c00000000

def z221 : W := mkw 0x00f7a80003480000 0x3bfffe0003fc0000

def z222 : W := mkw 0x01192091743162cc 0x04bb0193fe70e3cc

def z223 : W := mkw 0x00c2800003009000 0x0040c00001001c00

def z224 : W := mkw 0x02004163a0012770 0x2e8301e3e203e3f0

def z225 : W := mkw 0x043d289850000000 0x0038000000000000

def z226 : W := mkw 0x0800120000ee4800 0x0100000000fc0000

def z227 : W := mkw 0x01d931d177b363ec 0x3ffb31f3fff3e3fc

def z228 : W := mkw 0x40c057670f870f35 0xffc4ffff1f8f1fff

def z229 : W := mkw 0x840845fed81001aa 0xc40001fffc0003ff

def z230 : W := mkw 0x0202c163a001b770 0x0c03c1e3e003fff0

def z231 : W := mkw 0x03cac1f3f711b7fc 0x2ec3c1f3ff03fffc

def z232 : W := mkw 0x48e6de270fcf9e15 0xff44fe7f1d8f1e3f

def z233 : W := mkw 0x80ec00980358008a 0xf3fc001c03fc000f

def z234 : W := mkw 0x88ffa9d80378d1aa 0xf7ff01fc03fce3ff

def z235 : W := mkw 0x0200416280000530 0x0000006000000030

def z236 : W := mkw 0x0019309050a24000 0x3fbb3193fef3e000

def z237 : W := mkw 0x81fd31d977fb63ee 0x3fbb3193fef3e3cc

def z238 : W := mkw 0x0019209050000000 0x00bb0180e0000000

def z239 : W := mkw 0x0111200070206040 0x00030000e000e000

def z240 : W := mkw 0x0000000100010610 0x0200000001031e30

def z241 : W := mkw 0x04ffac9c58000000 0x38fffe1c1c000000

def z242 : W := mkw 0x4413fe27dc870e15 0x0803fe03fc031c00

def z243 : W := mkw 0x08f7ba0003eed800 0xfffffe7c03fffe3f

def z244 : W := mkw 0x0000000020002040 0x00830180e200e1c0

def z245 : W := mkw 0x00f7a80000000000 0x38fffe0000000000

def z246 : W := mkw 0x44fffffedc860805 0xfdfffffffc8c000f

def z247 : W := mkw 0x00c2c16283009000 0x2ec3c1e3e303fc00

def z248 : W := mkw 0x0000100004820004 0x110030101c80000c

def z249 : W := mkw 0x800801d8001001aa 0xf7b801fc02f003ff

def z250 : W := mkw 0x4813fe270ca7de15 0xff47fe7f1d8ffe3f

def z251 : W := mkw 0x09ffba9057fed88c 0x3bfffe101ffffc0c

def z252 : W := mkw 0x08f7aa00036cd800 0x00ffce00037cfc00

def z253 : W := mkw 0x0119309070b260c8 0x3bbb3180e2f3e1c0

def z254 : W := mkw 0x85fffdfffffb63ee 0xffffffffffffe3ff

def z255 : W := mkw 0x04fffdffdc830204 0x3ffffffffc83020c

def z256 : W := mkw 0x40c2d7678c870e15 0xffc7fffffd8f1e3f

def z257 : W := mkw 0x0019309154830204 0x3fbb3193fc83020c

def z258 : W := mkw 0x88f7ba0003fed9aa 0xfbfffe0003ffffff

def z259 : W := mkw 0x0111300174a36244 0x3f033013fc83e20c

def z260 : W := mkw 0x04f7ed6ed8000000 0x0847fe6ffc000000

def z261 : W := mkw 0x0000100124832244 0x3f833193fe83e3cc

def z262 : W := mkw 0x0800120003eed800 0x3b44fe0003fffc00

def z263 : W := mkw 0x0300100127b3f7fc 0x0300000003f3fffc

def z264 : W := mkw 0x80ec01d8035801aa 0xd17c007c01fc003f

def z265 : W := mkw 0x802c00980058008a 0xf77c007c01fc023f

def z266 : W := mkw 0x4000120104870e15 0x0000000000031c00

def z267 : W := mkw 0x0af7e963a369f770 0x2efbc1e3e373fff0

def z268 : W := mkw 0x08353a0000ee4800 0x3b7cfe0001ff1c00

def z269 : W := mkw 0x0013a80000000000 0x0803fe0000000000

def z270 : W := mkw 0x0000000000000000 0x3444007c00000000

def z271 : W := mkw 0x093d3a9054fe488c 0x113c3e101cfc000c

def z272 : W := mkw 0x08e6880003489000 0x0000000000000000

def z273 : W := mkw 0x80e4014803480122 0x0000000000000000

def z274 : W := mkw 0x01192091741122cc 0x3cbb3193fc0003cc

def z275 : W := mkw 0x00ec45fe08000000 0x3cfcffff1c000000

def z276 : W := mkw 0x0813ba0000a6d800 0x3b47fe00018ffc00

def z277 : W := mkw 0x04ffa9d8d0000000 0x38ffff80e0000000

def z278 : W := mkw 0x82e6c16ba349b772 0xeec7c1efe30ffff3

def z279 : W := mkw 0x0119309174b362cc 0x08bb3183fe73e1c0

def z280 : W := mkw 0x02c2c16283009530 0x2cc3c1e3e1001c30

def z281 : W := mkw 0x08f7ba0000ee4800 0x39fffe0000fc0000

def z282 : W := mkw 0x00c0014123012360 0x2ec301e3e303e3f0

def z283 : W := mkw 0x0108109174b362cc 0x07000193fef3e3cc

def z284 : W := mkw 0x02c2c163a301b770 0xffc7c1ffe38fffff

def z285 : W := mkw 0x0111300054a24004 0x000030001c000000

def z286 : W := mkw 0x0cffbe9c5beed800 0x3bfffe1c1ffffc00

def z287 : W := mkw 0x00ffa89050000000 0x3cffff93fc000000

def z288 : W := mkw 0x051975fffcb362cc 0x3fbb31fffef3e3cc

def z289 : W := mkw 0x02c2c163a001b650 0x2cc3c1e3e003fc00

def z290 : W := mkw 0x0319309177b3f7fc 0x3fbb3193fff3fffc

def z291 : W := mkw 0x0119309054b2408c 0x3bbb30101ef3e00c

def z292 : W := mkw 0x00c2c02303019610 0x2ec3c0630303fe30

def z293 : W := mkw 0x02c2c023a301b650 0x2ac3c003e303fc00

def z294 : W := mkw 0x08e4120003eed800 0x33fc000003fffc00

def z295 : W := mkw 0x0bfffbf3f7fffffc 0x3ffffff3fffffffc

def z296 : W := mkw 0x05ffa9d8f03060c8 0x00bb0180e270e1c0

def z297 : W := mkw 0x04e6cd6e88000000 0x3c44fe7f1c000000

def z298 : W := mkw 0x06ffa9d8f300b160 0x00bb0180e200e1c0

def z299 : W := mkw 0x40c2d6270f879e15 0xffc7fe7f1f8ffe3f

def z300 : W := mkw 0x00fd21d850000000 0x3cff31fffc000000

def z301 : W := mkw 0x0019209050100088 0x3fbb3193fef003cc

def z302 : W := mkw 0x4000060408040801 0xc0040e0c000c0003

def z303 : W := mkw 0x04ec45fed8000000 0x34fc01fffc000000

def z304 : W := mkw 0x0000000120012240 0x04000183e00003c0

def z305 : W := mkw 0x88f7bb4803eed922 0xfbfffe6c03fffc33

def z306 : W := mkw 0x80ee81d8035891aa 0xffffc1fc03ffffff

def z307 : W := mkw 0x0000416280000000 0x040001e3e0000000

def z308 : W := mkw 0x82c2c163a359b7fa 0xefc3c1e3e3ffffff

def z309 : W := mkw 0x08000200034c9800 0x00000000010c1c00

def z310 : W := mkw 0x00080091201122c8 0x3fbb0193e2f3e3cc

def z311 : W := mkw 0x02c2c163a301b770 0x0883c183e203fdc0

def z312 : W := mkw 0x020040232301b770 0x2e40c0630303fff0

def z313 : W := mkw 0x04ffedfed8000000 0x04bb01fffc000000

def z314 : W := mkw 0x0011200000000000 0x38bb300000000000

def z315 : W := mkw 0x08f7bb4003eed920 0x3fffffe003fffff0

def z316 : W := mkw 0x40ec57ff0c870e15 0xfffcffff1d8f1e3f

def z317 : W := mkw 0x04ffedfedb480000 0x3ffffffffffc0000

def z318 : W := mkw 0x00e6880000000000 0x0044ce0000000000

def z319 : W := mkw 0x0202c023a001b650 0x2e83c183e203ffc0

def z320 : W := mkw 0x0000000000000000 0x370000100080020c

def z321 : W := mkw 0x0000402300010610 0x0800c00300031c00

def z322 : W := mkw 0x0800120000a6d800 0x000000000003fc00

def z323 : W := mkw 0x4813fe270ca7de15 0x0803fe031c03fc00

def z324 : W := mkw 0x060845fff8012770 0x040001fffc0003f0

def z325 : W := mkw 0x4000120004860805 0xc1000000008c000f

def z326 : W := mkw 0x002c009800000000 0x103c001c00000000

def z327 : W := mkw 0x0202c02280009410 0x0000c00000001c00

def z328 : W := mkw 0x80e40148035801aa 0xc344006c03fc03ff

def z329 : W := mkw 0x0000100000a24000 0x0300000002f3e000

def z330 : W := mkw 0x04fffdfed8a24000 0x3ffffffffef3e000

def z331 : W := mkw 0x04eecdfe88000000 0x34fccffc00000000

def z332 : W := mkw 0x00c2800003009000 0x008300000200e000

def z333 : W := mkw 0x80ec01d8001001aa 0xf4fc01fc000003ff

def z334 : W := mkw 0x03dbb1d1f7b3f3ec 0x3fbb3193fef3e3cc

def z335 : W := mkw 0x4413fe27dc870e15 0xff47fe7ffd8f1e3f

def z336 : W := mkw 0x811931d974b363ee 0xffbb31fffef3e3ff

def z337 : W := mkw 0x8000000003480122 0xc0000000010c0033

def z338 : W := mkw 0x0000000000000000 0xc044006c010c0033

def z339 : W := mkw 0x00f7ba0000860800 0x3bfffe00018f1c00

def z340 : W := mkw 0x0efffffffbefff70 0x3ffffffffffffff0

def z341 : W := mkw 0x0a00120123efff70 0x0300000003fffff0

def z342 : W := mkw 0x80ec45fe0b5801aa 0xfffcffff1ffc03ff

def z343 : W := mkw 0x46ffffffff87bf75 0xffffffffff8fffff

def z344 : W := mkw 0x091bba9174b7facc 0x3fbbff93fef3ffcc

def z345 : W := mkw 0x84ffedfedb5801aa 0x3cfffffffe7001c0

def z346 : W := mkw 0x0119209050304088 0x0038000000700000

def z347 : W := mkw 0x82eec1fa835895ba 0xf7fcc1fc03fc1fff

def z348 : W := mkw 0x00ec01d803480000 0x37fc01fc03fc0000

def z349 : W := mkw 0x04004426d8000000 0x00000003fc000000

def z350 : W := mkw 0x04ffedfed8000000 0xfffffffffd8c023f

def z351 : W := mkw 0x80ec01d9235923ea 0xffff01ffe3ffe3ff

def z352 : W := mkw 0x01000000203060c8 0x000000000270e1c0

def z353 : W := mkw 0x0008009000100088 0x00b80180027001c0

def z354 : W := mkw 0x8cfffffedbfed9aa 0xffffffffffffffff

def z355 : W := mkw 0x0000120000860800 0x03000000018f1c00

def z356 : W := mkw 0x08028a0000049800 0x0000ce0000001c00

def z357 : W := mkw 0x80ec01d8035801aa 0xc4b801fc027003ff

def z358 : W := mkw 0x81ec11d927fb63ee 0xf7fc01fc03ffe3ff

def z359 : W := mkw 0x0000000104010204 0x040000131c00020c

def z360 : W := mkw 0x0000100104830204 0xff44307f1d8f023f

def z361 : W := mkw 0x00c2800000000000 0x28c3c00000000000

def z362 : W := mkw 0x400016050c870e15 0xd3043e1c1d8f1e3f

def z363 : W := mkw 0x031971f3f4b367fc 0x3fbb31f3fef3e3fc

def z364 : W := mkw 0x0313f023f4a3f654 0x0803f003fc03fc00

def z365 : W := mkw 0xc0ec47fe0b5c0dbb 0xf7fccffc03fc1fff

def z366 : W := mkw 0x0c3d3e9c58ee4800 0x113c3e1c1cfc0000

def z367 : W := mkw 0x01192091703162c8 0x2ebb0183e273e3c0

def z368 : W := mkw 0x0119309154b3428c 0x3f3830131cf3020c

def z369 : W := mkw 0x03dbe1f3f331f7f8 0x2efbc1e3e373fff0

def z370 : W := mkw 0x0000402300010610 0x0400006300000230

def z371 : W := mkw 0x400016040c860805 0xfb44fe1c1d8f1c0f

def z372 : W := mkw 0x0100100124b362cc 0x3f0030131ef3e3cc

def z373 : W := mkw 0x00c2c16283000120 0x2ec3c1e3e30003f0

def z374 : W := mkw 0x000810910493028c 0x3fb831931ef303cc

def z375 : W := mkw 0x0413ec26d8000000 0x3c47fe7ffc000000

def z376 : W := mkw 0x01000001241122cc 0x00000000000003cc

def z377 : W := mkw 0x08f7aa00034c9800 0x38fffe00010c1c00

def z378 : W := mkw 0x4000462608040c11 0xfc44fe7f1d0c1c33

def z379 : W := mkw 0x0000040408000000 0x10043e1c1c000000

def z380 : W := mkw 0x400004040c000005 0xc000001c1c00000f

def z381 : W := mkw 0x80ec11d907db03ae 0xfffc31ff1fff03ff

def z382 : W := mkw 0x80e4014803480122 0xf744007c018c023f

def z383 : W := mkw 0x0a13fa23a0a7fe50 0x0803fe03e003fc00

def z384 : W := mkw 0x06ffedfedb009530 0x3cfffffffd001c30

def z385 : W := mkw 0x0000402320012650 0x2ec3c1e3e303fff0

def z386 : W := mkw 0x08f7ba0000a6d800 0x38fffe000003fc00

def z387 : W := mkw 0x0000502304830614 0x3f40f0731d831e3c

def z388 : W := mkw 0xc0e4576f0fcf0f37 0xff44fe7f1d8f1e3f

def z389 : W := mkw 0x06ffedfff8012770 0x3cfffffffc0003f0

def z390 : W := mkw 0x820000012359b7fa 0xc300000003ffffff

def z391 : W := mkw 0x0af7fa23a3effe50 0x3bfffe03e3fffc00

def z392 : W := mkw 0x053d3c9c5cb2408c 0x113c3e1c1cf0000c

def z393 : W := mkw 0x88ffbbd803fed9aa 0x3bffff8003fffdc0

def z394 : W := mkw 0x0400456e88000000 0x0000006c00000000

def z395 : W := mkw 0x80ec01d8035801aa 0x34fc01fc027001c0

def z396 : W := mkw 0x04112c0458000000 0x00003e001c000000

def z397 : W := mkw 0x00f7a80003009000 0x3afffe000303fc00

def z398 : W := mkw 0x82ec41fba35927fa 0xf7fc01ffe3fc03ff

def z399 : W := mkw 0x80ec01d8035801aa 0x26f801e0037003f0

def z400 : W := mkw 0x031bf0b3f4b3f6dc 0x3fbbf193fef3ffcc

def z401 : W := mkw 0x02eec1fba301b770 0x3effc1ffe303fff0

def z402 : W := mkw 0x06d3ed67fb01b770 0x2ec3ffe3ff03fff0

def z403 : W := mkw 0x400056270c870e15 0xcc00fe7f1c031e3f

def z404 : W := mkw 0x0019209050000000 0x103830101c000000

def z405 : W := mkw 0x093d3a9174ff6acc 0x3fbf3f93feffe3cc

def z406 : W := mkw 0x000801d800000000 0x040001fc00000000

def z407 : W := mkw 0x04f7ec26d8000000 0x38fffe03fc000000

def z408 : W := mkw 0x80ec01d8035801aa 0x37b8019002f003cc

def z409 : W := mkw 0x88ffba9803fed88a 0xfbfffe1c03fffc0f

def z410 : W := mkw 0x443d7ebf5c870e15 0xff7cfe7f1d8f1e3f

def z411 : W := mkw 0x0019209170012240 0x3ebb3193fe03e3c0

def z412 : W := mkw 0x02f7e963a301b770 0x3effffe3e303fff0

def z413 : W := mkw 0x80e40000035801aa 0xf3fc000003fc03ff

def z414 : W := mkw 0x0000000003480000 0x0300000003fc0000

def z415 : W := mkw 0x82eec1fba359b7fa 0x2efbc1e3e373fff0

def z416 : W := mkw 0x42c2c767ab05bf71 0xeec7cfefe30ffff3

def z417 : W := mkw 0x04ffe9fad0000000 0x2cfbc1e3e0000000

def z418 : W := mkw 0x0000000000000000 0x0000000000000000

def z419 : W := mkw 0x08f7fa2303efde10 0x3ffffe6303fffe30

def z420 : W := mkw 0x00f7ec2608000000 0x3cfffe7f1c000000

def z421 : W := mkw 0x4000462708050e11 0xee44ce6f010f1e33

def z422 : W := mkw 0x0108109124b362cc 0x37b8019002f3e3cc

def z423 : W := mkw 0x041965fed8000000 0x3cbb31fffc000000

def z424 : W := mkw 0x420012012787bf75 0xc3000000038fffff

def z425 : W := mkw 0x0919329177fffacc 0x3fbb3193ffffffcc

def z426 : W := mkw 0x06ffe9fbf301b770 0x2efbc1e3e303fff0

def z427 : W := mkw 0x08e69a0003eed800 0x0344ce0003fffc00

def z428 : W := mkw 0x88ee8bd8035c99aa 0xf7fccffc03fc1fff

def z429 : W := mkw 0x0000120000860800 0x11043e00008c0000

def z430 : W := mkw 0x82ee81d8a358b1ea 0x00bb0180e270e1c0

def z431 : W := mkw 0x0000442608000000 0x0400007f1c000000

def z432 : W := mkw 0xc00857ff0c970fbf 0xff44ffff1d8f1fff

def z433 : W := mkw 0x0000442608000000 0x0044ce6c00000000

def z434 : W := mkw 0x0913ba0174a7fa44 0x0803fe03fc03fc00

def z435 : W := mkw 0x05ffb9d9f4b362cc 0x3fbb3193fef3e3cc

def z436 : W := mkw 0x00c2814080000000 0x00830180e0000000

def z437 : W := mkw 0x0cffedfedb68d000 0x3cfffffffe70e000

def z438 : W := mkw 0x09f7ba0177effa44 0x3bfffe03fffffc00

def z439 : W := mkw 0x4000522304870e15 0xef40c063018f1e3f

def z440 : W := mkw 0x443d3e9c5c860805 0xd13c3e1c1c8c000f

def z441 : W := mkw 0x800801d8001001aa 0x00000180000001c0

def z442 : W := mkw 0x08f7ba0003eed800 0x08bbfe000273fc00

def z443 : W := mkw 0x000054270c830204 0x3f44fe7f1c83020c

def z444 : W := mkw 0x08353a0003eed800 0x133c3e0003fffc00

def z445 : W := mkw 0x820841fba01127fa 0xc40001ffe00003ff

def z446 : W := mkw 0x03c2d163a7b3f7fc 0x2fc3c1e3e3f3fffc

def z447 : W := mkw 0x02c2d163a783b774 0x3fc3f1f3ff83fffc

def z448 : W := mkw 0x08f7fb6283eed800 0x3fffffe3e3fffc00

def z449 : W := mkw 0x410056272cb76edd 0xff44fe7f1fffffff

def z450 : W := mkw 0x88ec13d803fed9aa 0xf7fc01fc03ffffff

def z451 : W := mkw 0x00e4000003480000 0xf7fc007c03fc023f

def z452 : W := mkw 0x08f7ba0003eed800 0x11bf3e0002fce000

def z453 : W := mkw 0x02c280012301b770 0x2ac3c0000303fff0

def z454 : W := mkw 0x0035280000000000 0x103c3e0000000000

def z455 : W := mkw 0x02c28140a300b160 0x26c301e0e300e3f0

def z456 : W := mkw 0x0000000120012240 0x08030003e003e000

def z457 : W := mkw 0x0cffbbd8d3eed800 0x3bffff80e3fffc00

def z458 : W := mkw 0x0cffa9d8d368d000 0x00bb0180e270e000

def z459 : W := mkw 0x010800905410008c 0x000000101c00000c

def z460 : W := mkw 0x01ffb89174b362cc 0x3fffff93fef3e3cc

def z461 : W := mkw 0x0119309174a36244 0x3cbb3193fc03e000

def z462 : W := mkw 0x02c2c162a300b160 0x2cc3c1e3e200e1c0

def z463 : W := mkw 0x400044270c010615 0xee40c07f1d031e3f

def z464 : W := mkw 0x0111300174a36244 0x2e833183fe03e3c0

def z465 : W := mkw 0x44e6cf6e88040c11 0xc044ce6c010c1c33

def z466 : W := mkw 0x400044270c010615 0xf744007f1d8c023f

def z467 : W := mkw 0x40f7fe270c870e15 0xfffffe7f1d8f1e3f

def z468 : W := mkw 0x0ad3fb63a3a7ff70 0x2ec3ffe3e303fff0

def z469 : W := mkw 0xc00056270fdf0fbf 0xff44fe7f1fff1fff

def z470 : W := mkw 0x8024000800480002 0xc004000c000c0003

def z471 : W := mkw 0x84eecdfe8b5801aa 0xf7fccffc03fc03ff

def z472 : W := mkw 0x001964b658000000 0x3cfffffffc000000

def z473 : W := mkw 0x0000000120012240 0x020000000203e3c0

def z474 : W := mkw 0x401976b75c870e15 0xfffffffffd8f1e3f

def z475 : W := mkw 0x01dbb09177b3f2cc 0x3ffbf193fff3ffcc

def z476 : W := mkw 0x0119309074b260cc 0x11bb3190fef0e1cc

def z477 : W := mkw 0x813d309974fb62ce 0xffbf319ffeffe3cf

def z478 : W := mkw 0x0000000000000000 0xc400007c0000023f

def z479 : W := mkw 0x030841f3f41127fc 0x040001f3fc0003fc

def z480 : W := mkw 0x053d3c9d7cb362cc 0x3fbf3f9ffef3e3cc

def z481 : W := mkw 0x09ffa8907378f0c8 0x00bb0180e270e1c0

def z482 : W := mkw 0x0200000120012770 0x00000000000003f0

def z483 : W := mkw 0x80ffa9d8035801aa 0xfffffffc03fc03ff

def z484 : W := mkw 0x80e4014803480122 0xf3fc006c03fc0033

def z485 : W := mkw 0x0000442708010610 0x3e44fe7f1d031e30

def z486 : W := mkw 0x051bfcb7fcb362cc 0x3fbbff93fef3e3cc

def z487 : W := mkw 0x03dba1d0f330f1e8 0x00bb0180e270e1c0

def z488 : W := mkw 0x08353a0000ee4800 0x3bbf3e0002ffe000

def z489 : W := mkw 0x400054270c830615 0xff00307f1c83023f

def z490 : W := mkw 0x800800980010008a 0xc000001c0000000f

def z491 : W := mkw 0x00c0014003000120 0xf7c401fc038c03ff

def z492 : W := mkw 0x00ec01d800000000 0xf7fc01fc018c023f

def z493 : W := mkw 0x42c2d363a787bf75 0xefc3c1e3e38fffff

def z494 : W := mkw 0x0000000000000000 0x2c830183e0000000

def z495 : W := mkw 0x043d6cbe58000000 0x3c7cfe7f1c000000

def z496 : W := mkw 0x0ce6cf6e8b4c9800 0x0044ce6c010c1c00

def z497 : W := mkw 0x0000100104830204 0x080030031c030000

def z498 : W := mkw 0x02004023a0012650 0x00000003e0000000

def z499 : W := mkw 0x400056270c870e15 0x3c44fe7f1c031c00

def z500 : W := mkw 0x00c2814003009120 0x2ec3c1e00303fff0

def z501 : W := mkw 0x400056270c870e15 0x3f00fe131c831e0c

def z502 : W := mkw 0x0019309000b24088 0x3fbb319002f3e3cc

def z503 : W := mkw 0x800000000058008a 0xc100000000fc000f

def z504 : W := mkw 0x00c2920003869800 0x3bc7fe00038ffc00

def z505 : W := mkw 0x0000000000000000 0x2a8300000203e000

def z506 : W := mkw 0x4800120107efde15 0xc300000003fffe3f

def z507 : W := mkw 0x400046270c050e15 0xc444ce7f1d0c1e3f

def z508 : W := mkw 0x80fd31d803fa41aa 0xffff31fc03ffe3ff

def z509 : W := mkw 0x0000020000040800 0x0044ce00010c1c00

def z510 : W := mkw 0x800801d8001001aa 0xf74401fc018c03ff

def z511 : W := mkw 0x0119309174b362cc 0xffff31ffffffe3ff

def z512 : W := mkw 0x44ffeffed8040c11 0xfcfffffffd0c1c33

def z513 : W := mkw 0x0cfffffed8ee4800 0x3dfffffffcfc0000

def z514 : W := mkw 0x400016040c860805 0xf7443e7c1d8c023f

def z515 : W := mkw 0x400056270c870e15 0x3b44fe031d8f1c00

def z516 : W := mkw 0x08e69a0003ce9800 0x3b44fe00018f1c00

def z517 : W := mkw 0x0408049c58000000 0x0000001c1c000000

def z518 : W := mkw 0x00e4014003480120 0x37fc01e003fc03f0

def z519 : W := mkw 0x42004567ac012775 0xc40001fffc0003ff

def z520 : W := mkw 0x400044270c010615 0x000000031c000000

def z521 : W := mkw 0x02dbe1f3f301b770 0x3efbf1f3ff03fff0

def z522 : W := mkw 0x05fffdfffca36244 0x3cfffffffc03e000

def z523 : W := mkw 0x80eec1fa835801aa 0xffffc1ffe3fc03ff

def z524 : W := mkw 0x0000000000000000 0x26800180020003c0

def z525 : W := mkw 0x04ffedfed8000000 0x00ffcfece0000000

def z526 : W := mkw 0x00e4000000000000 0x30fc000000000000

def z527 : W := mkw 0x843d2c9c5858008a 0xd13c3e1c1cfc000f

def z528 : W := mkw 0x44ffffffdc870e15 0x3cfffffffc031c00

def z529 : W := mkw 0x0000120104870a04 0x3f44fe131d8f1e0c

def z530 : W := mkw 0x08ffbbd803eed800 0x3ffffffc03fffc00

def z531 : W := mkw 0x80ec41fb035907ba 0xfffcc1ff03ff1fff

def z532 : W := mkw 0x0111300174b362cc 0x0b033003fef3e3cc

def z533 : W := mkw 0x02c001412301b770 0x26c001e00303fff0

def z534 : W := mkw 0x80ec13d803de09aa 0xfffcfffc03ff1fff

def z535 : W := mkw 0x800801d8035801aa 0xc70001fc03fc03ff

def z536 : W := mkw 0x09ffb89177fbf2cc 0x3fbb3193fef3e3cc

def z537 : W := mkw 0x0cf7ff6e8beed800 0x3bfffe6c03fffc00

def z538 : W := mkw 0x410844b77c1126dd 0xc40001fffc0003ff

def z539 : W := mkw 0x480056270fefde15 0xff44fe7f1ffffe3f

def z540 : W := mkw 0x48e6ce260b4c9c11 0xc044ce6c010c1c33

def z541 : W := mkw 0x420056272f87bf75 0xff44fe7f1f8fffff

def z542 : W := mkw 0x0000522300870e10 0x3f44fe63018f1e30

def z543 : W := mkw 0x02c28141a301b360 0x2e830183e203e3c0

def z544 : W := mkw 0x0100100124a36244 0x000000000003e000

def z545 : W := mkw 0x8afffbfba3fffffa 0xffffffffe3ffffff

def z546 : W := mkw 0x400056270c870e15 0xd5043e7f1c8c023f

def z547 : W := mkw 0x02c2814083009120 0x0000000000000000

def z548 : W := mkw 0x050845fffc1122cc 0x040001fffc0003cc

def z549 : W := mkw 0xc02c56bf0cdf0e9f 0xff7cfe7f1dff1e3f

def z550 : W := mkw 0x00c2c16380010610 0x2ec3c1e3e1031e30

def z551 : W := mkw 0x0000000000000000 0xc3000000018c023f

def z552 : W := mkw 0x0111300174a36244 0x3bbb3003fef3e000

def z553 : W := mkw 0x08f7ba0123effa40 0x3fffff83e3ffffc0

def z554 : W := mkw 0x04f7ed6e88000000 0x38fffe6c00000000

def z555 : W := mkw 0x0000000003009000 0x020000000303fc00

def z556 : W := mkw 0x04240c0c08000000 0x00040e0c00000000

def z557 : W := mkw 0x411936957cb76acd 0xffbf3f9ffeffe3cf

def z558 : W := mkw 0x08e68a00034c9800 0x2ac7ce00030ffc00

def z559 : W := mkw 0x400056260c860805 0xfd44fe7f1c8c000f

def z560 : W := mkw 0x400056270c870e15 0xc844fe6f1d0f1c33

def z561 : W := mkw 0x8100100127fb63ee 0xc300000003ffe3ff

def z562 : W := mkw 0x4000462608040c11 0xf744ce7c018c1e3f

def z563 : W := mkw 0x04ffedffd8010610 0x3efffffffd031e30

def z564 : W := mkw 0xc2eed7ffafdfbfff 0xffffffffffffffff

def z565 : W := mkw 0x4202d627ac87be55 0xff47fe7ffd8ffe3f

def z566 : W := mkw 0x04e6cd6e88000000 0x2cc7cfefe0000000

def z567 : W := mkw 0x0008009050000000 0x04000193fc000000

def z568 : W := mkw 0x0000014000000120 0x040001e0000003f0

def z569 : W := mkw 0x08d3ba0003a6d800 0x2ac3fe000303fc00

def z570 : W := mkw 0x400056270c870e15 0xcb00fe031d8f1e3f

def z571 : W := mkw 0x02028000a000b040 0x00030000e000e000

def z572 : W := mkw 0x0000000000000000 0x2a40c00001031c00

def z573 : W := mkw 0x08f53a0003ee4800 0x33fc3e0003fc0000

def z574 : W := mkw 0x01080091741122cc 0x37b80193fef003cc

def z575 : W := mkw 0x01080090701020c8 0x00000180e00001c0

def z576 : W := mkw 0x42c2c7668b049d31 0xc044ce6c010c1c33

def z577 : W := mkw 0x400016040c860805 0x00003e001c000000

def z578 : W := mkw 0x0119309174b362cc 0x03bb0180e2f3e3cc

def z579 : W := mkw 0x02000140a0002160 0x00000180e00001c0

def z580 : W := mkw 0x0011300000a24000 0x1138300000f00000

def z581 : W := mkw 0x043d2c9c58000000 0x3cbf3f9ffc000000

def z582 : W := mkw 0x48f7fe260beedc11 0xfbfffe6c03fffc33

def z583 : W := mkw 0x00c801d0031001a8 0x37f801f003f003fc

def z584 : W := mkw 0x8000014800000122 0xc000006c00000033

def z585 : W := mkw 0x00c0014000000000 0x24c001e000000000

def z586 : W := mkw 0x0ae6cb62834c9d30 0x0044ce60010c1c30

def z587 : W := mkw 0x02c2c163a301b770 0x0240c0600303fff0

def z588 : W := mkw 0x01081091749322cc 0x3f003193fc8303cc

def z589 : W := mkw 0x00e4000003480000 0x00b8000002700000

def z590 : W := mkw 0xc000120107df0fbf 0xc300000003ff1fff

def z591 : W := mkw 0x81fd21d8737861ea 0x00bb0180e270e1c0

def z592 : W := mkw 0x0000562608860800 0x3f44fe7f1d8f1c00

def z593 : W := mkw 0x04ffedfff8012240 0x3efffffffe03e3c0

def z594 : W := mkw 0x84fd2ddc5b5801aa 0xf7fc3ffc1ffc03ff

def z595 : W := mkw 0x08113a0000a64800 0x00003e0000000000

def z596 : W := mkw 0x40e456270fcf0e15 0xfffcfe7f1fff1e3f

def z597 : W := mkw 0x05ffedfffc1122cc 0x3cfffffffc0003cc

def z598 : W := mkw 0x00f5300003ea4000 0x3bff300003ffe000

def z599 : W := mkw 0x08f7a8000368d000 0x2afbc0000373fc00

def z600 : W := mkw 0x0119309174b362cc 0x0c033193fc03e3cc

def z601 : W := mkw 0x0cfffffed8a6d800 0x3cfffffffc03fc00

def z602 : W := mkw 0x49fffeb77ffffedd 0xffffffffffffffff

def z603 : W := mkw 0x4000562608860c11 0xfb44fe6c018f1c33

def z604 : W := mkw 0x80080090035801aa 0xf7b8019003fc03ff

def z605 : W := mkw 0x4000442608000411 0xc000006c00000033

def z606 : W := mkw 0x82ee81d8a358b1ea 0xf7ff01fce3fce3ff

def z607 : W := mkw 0x00c0416303010730 0x2ec0c1e303031ff0

def z608 : W := mkw 0x09f7ba0127fffacc 0x3bfffe0003ffffcc

def z609 : W := mkw 0x08f7ba0003eed800 0x0847fe00010ffc00

def z610 : W := mkw 0x00ec01d803000120 0x36fc01fc030003f0

def z611 : W := mkw 0x0000000000000000 0x2640006001000230

def z612 : W := mkw 0x48f7ba0107efde15 0xfbfffe0003fffe3f

def z613 : W := mkw 0x0000000000000000 0x33b8000002f00000

def z614 : W := mkw 0x00c2c16280000000 0x0040c06000000000

def z615 : W := mkw 0x80ec01d8035801aa 0xc44401fc010c03ff

def z616 : W := mkw 0x4000462608040c11 0x0000ce0000001c00

def z617 : W := mkw 0x82ec01d92359b7fa 0xf7fc01fc03ffffff

def z618 : W := mkw 0x80ec01d803480122 0xf4fc01fc010c0033

def z619 : W := mkw 0x08f7a8000368d000 0x33ff000003fce000

def z620 : W := mkw 0x88fd3bd803fe49aa 0xf7fc3ffc03fc03ff

def z621 : W := mkw 0x011970b374b366dc 0x3ffbf1f3fff3fffc

def z622 : W := mkw 0x04fffffed8860800 0x3ffffffffd8f1c00

def z623 : W := mkw 0x0011200000204000 0x00bb00000270e000

def z624 : W := mkw 0x00ec009003580088 0x37fc019003fc03cc

def z625 : W := mkw 0x0af7fb6283eedd30 0x3bfffe6003fffc30

def z626 : W := mkw 0x411176277ca76e55 0xff47fe7ffd8ffe3f

def z627 : W := mkw 0x080000000368d000 0x000000000270e000

def z628 : W := mkw 0x4000120104870e15 0xff0030131d8f1e3f

def z629 : W := mkw 0x0000100000820000 0x3b00300000830000

def z630 : W := mkw 0x01080091741122cc 0x2e830193fe03e3cc

def z631 : W := mkw 0x00eec1fa80000000 0x3cffc1ffe0000000

def z632 : W := mkw 0x08f7b80003ead000 0x3bbb300002f3e000

def z633 : W := mkw 0x4202d627ac87be55 0x0803fe03fc03fc00

def z634 : W := mkw 0x0835280000684000 0x0038000000700000

def z635 : W := mkw 0x84ec45fedb5801aa 0xf7fc01fffffc03ff

def z636 : W := mkw 0x0000000000000000 0x3c0030131c000000

def z637 : W := mkw 0x81ec01d9775923ee 0xf7fc01fffffc03ff

def z638 : W := mkw 0xc0ec17dc0fde09af 0xf7fc3ffc1ffc03ff

def z639 : W := mkw 0xc0ec45ff0f5907bf 0xf7fc01ff1ffc03ff

def z640 : W := mkw 0x0000000000000000 0x3844fe0000000000

def z641 : W := mkw 0x0011300104a34204 0x3fbb30131ef3e20c

def z642 : W := mkw 0x43dbf7f7ffb7fffd 0xffffffffffffffff

def z643 : W := mkw 0x0011300000a24000 0x080330000003e000

def z644 : W := mkw 0x00c0014003000120 0x00800180020001c0

def z645 : W := mkw 0x06ffedfff801b650 0x3cfffffffc03fc00

def z646 : W := mkw 0x00ec01d800000000 0x00b8018000000000

def z647 : W := mkw 0x0813a8000020d000 0x000300000000e000

def z648 : W := mkw 0x0200000003009530 0x0000000001001c30

def z649 : W := mkw 0x09ffba9073fef8c8 0x3bffff80e3fffdc0

def z650 : W := mkw 0x81fd31d857fa41ae 0xf7fc31fc1ffc03ff

def z651 : W := mkw 0x04e6894880000000 0x0000000000000000

def z652 : W := mkw 0x02c2c16283009530 0x2ac3c0600303fc30

def z653 : W := mkw 0x4000120104870e15 0xfb44fe00018f1e3f

def z654 : W := mkw 0x4000000104010615 0xc00000000000023f

def z655 : W := mkw 0x08c2920003eed800 0x2bc3c00003fffc00

def z656 : W := mkw 0x0111300124b362cc 0x3bbb300002f3e3cc

def z657 : W := mkw 0x8800120003fed9aa 0xc300000003ffffff

def z658 : W := mkw 0x88ffa9d80378d1aa 0x00bb01800270e1c0

def z659 : W := mkw 0x02c2c16383019730 0x2e40c06301031e30

def z660 : W := mkw 0x4af7ff67afefff75 0xffffffffffffffff

def z661 : W := mkw 0x42005767ac872f75 0xff44fffffd8f1fff

def z662 : W := mkw 0x80000000001001aa 0xc0000000000003ff

def z663 : W := mkw 0x0513fc27fca36244 0x0803fe03fc03e000

def z664 : W := mkw 0x0000000000000000 0xd104001c008c000f

def z665 : W := mkw 0x04fd2ddc58000000 0x34fc3ffc1c000000

def z666 : W := mkw 0x440845ffdc010615 0xc40001fffc00023f

def z667 : W := mkw 0x0dfffffffffffacc 0x3fffffffffffffcc

def z668 : W := mkw 0x0000120000860800 0xff44fe7c018f1e3f

def z669 : W := mkw 0x06e6cd6e8b009530 0x0044ce6c01001c30

def z670 : W := mkw 0x0002800000009000 0x0803c0000003fc00

def z671 : W := mkw 0x0008009000100088 0x04000190000003cc

def z672 : W := mkw 0x0000000003000120 0x02000000030003f0

def z673 : W := mkw 0x0ac2d363a3efff70 0x2fc3c1e3e3fffff0

def z674 : W := mkw 0x0811320003eed800 0x3bbb300003fffc00

def z675 : W := mkw 0x02c2c163a301b770 0x0843c063e103fc30

def z676 : W := mkw 0x00c2c56688000000 0x3cc7fffffc000000

def z677 : W := mkw 0x04ffa9d8d0000000 0x34ff01fce0000000

def z678 : W := mkw 0x05ffedfef83060c8 0x3cfffffffe70e1c0

def z679 : W := mkw 0x01fd31d974b362cc 0x3fff31fffef3e3cc

def z680 : W := mkw 0x48f7be040feed805 0xfbfffe1c1ffffc0f

def z681 : W := mkw 0x48f7fe270fefde15 0x3bfffe031ffffc00

def z682 : W := mkw 0x0202c023a001b650 0x2e43c063e103fe30

def z683 : W := mkw 0x80e4014803480122 0xe6c401ec030c03f3

def z684 : W := mkw 0x04ffa9d8d0000000 0x3cbb3193fc000000

def z685 : W := mkw 0x08f7a8000368d000 0x38fffe000270e000

def z686 : W := mkw 0x00d3b00003a2d000 0x3bfbf00003f3fc00

def z687 : W := mkw 0x411974b77cb366dd 0xffbb31fffef3e3ff

def z688 : W := mkw 0x0008009000000000 0x34b8019000000000

def z689 : W := mkw 0x02004163a0012770 0x2e40c1e3e1031ff0

def z690 : W := mkw 0x810801d9741123ee 0xc40001fffc0003ff

def z691 : W := mkw 0x01dbf1f3f4b362cc 0x3ffbf1f3fef3e3cc

def z692 : W := mkw 0x0024000000480000 0x113c000000fc0000

def z693 : W := mkw 0x0119309174b362cc 0x193b3013fcf3e00c

def z694 : W := mkw 0xc00845ff0c1107bf 0xc40001ff1c0003ff

def z695 : W := mkw 0x00dbe1f2d0000000 0x3cfbf1f3fc000000

def z696 : W := mkw 0x0000402200000000 0x2c40c06300000000

def z697 : W := mkw 0x00c0000003000000 0x22c0000003000000

def z698 : W := mkw 0x04cac5fed8000000 0x2cc3c1fffc000000

def z699 : W := mkw 0x411976b75cb74e9d 0xff7cfe7f1dff1e3f

def z700 : W := mkw 0x45fffffffcb76edd 0xffffffffffffffff

def z701 : W := mkw 0x0202c023a301b770 0x0a03c003e303fff0

def z702 : W := mkw 0x01fd309177fb62cc 0x3fff3193ffffe3cc

def z703 : W := mkw 0x0cffeffedb4c9800 0x3cfffffffd0c1c00

def z704 : W := mkw 0x80c801d8031001aa 0xe6c001fc030003ff

def z705 : W := mkw 0x011974b77cb362cc 0x3ffffffffef3e3cc

def z706 : W := mkw 0x00ec01d800100088 0x37fc01fc02f003cc

def z707 : W := mkw 0x06c2cd67ab01b770 0x2ec3cfe3e303fff0

def z708 : W := mkw 0x08f7ba0003eed800 0x3fffff83e3fffc00

def z709 : W := mkw 0x411966b678346cd9 0xc0ffcfece37cfdf3

def z710 : W := mkw 0x000000012301b240 0x2e830183e303ffc0

def z711 : W := mkw 0x02c2c163a301b770 0x02c3c1e0e303fff0

def z712 : W := mkw 0x80ec01d8035891aa 0xf7fc01fc03ffffff

def z713 : W := mkw 0x0119309174b362cc 0x0bbb3183fef3e3cc

def z714 : W := mkw 0x02c28141a301b770 0x00830180e203fdc0

def z715 : W := mkw 0x02c2c163a001b650 0x2ec3c1e3e203ffc0

def z716 : W := mkw 0x81f5314977eb6366 0xc847306ffd0fe033

def z717 : W := mkw 0x04004426d8000000 0x3c44fe7ffc000000

def z718 : W := mkw 0x400056270c870e15 0xd544fe7f1d8c1e3f

def z719 : W := mkw 0x0813ba0000a6d800 0x08bbfe000273fc00

def z720 : W := mkw 0x80ee81d8035801aa 0xffffc1fc03fc03ff

def z721 : W := mkw 0x400056270c870e15 0xcc44fe7f1d0f1e3f

def z722 : W := mkw 0x00fd65fe58000000 0x3cfffffffc000000

def z723 : W := mkw 0x0119309174b362cc 0x07bb0193fef3e3cc

def z724 : W := mkw 0x0019309050b24088 0x3fbb3193fef3e3cc

def z725 : W := mkw 0x0000442608000000 0x3cc7fffffc000000

def z726 : W := mkw 0x822ec0bba059b6da 0xd93fc01fe0fffc0f

def z727 : W := mkw 0x8413ec26db5801aa 0xcb03fe03fffc03ff

def z728 : W := mkw 0x400056272c872e55 0xff44fffffd8f1fff

def z729 : W := mkw 0x86e6cd6e8b489532 0xc044ce6c010c1c33

def z730 : W := mkw 0x020000012001b650 0x2e830183e203ffc0

def z731 : W := mkw 0x02e6c163a301b770 0x3effc1e3e303fff0

def z732 : W := mkw 0x00c2c16283009120 0x2ec3c1e3e303fff0

def z733 : W := mkw 0x02c2c163a301b770 0x3fc7c1e3e38ffff0

def z734 : W := mkw 0x040845fed8000000 0x0c00fffffc000000

def z735 : W := mkw 0x80ec01d8035801aa 0xc3fc01ec03fc03ff

def z736 : W := mkw 0x0202c023a001b650 0x0883c183e203fdc0

def z737 : W := mkw 0x400056270c870e15 0xffc7fe7f1f8ffe3f

def z738 : W := mkw 0x800801d8001001aa 0xf7fc01fc03fc03ff

def z739 : W := mkw 0x80ee81d8835801aa 0xf7ff01fce3fc03ff

def z740 : W := mkw 0x04ffedfedb000120 0x3cfffffffd000030

def z741 : W := mkw 0x00f7a80003489000 0x3bfffe0003fffc00

def z742 : W := mkw 0x843fecbed858008a 0xd93ffe1ffcfc000f

def z743 : W := mkw 0x44ffedfed8000411 0xfcfffffffc000033

def z744 : W := mkw 0x802c0098035801aa 0xf77c007c03fc03ff

def z745 : W := mkw 0x04ffedfed8480000 0x3dfffffffcfc0000

def z746 : W := mkw 0x00c2c0232301b650 0x2ec3c1e3e303fff0

def z747 : W := mkw 0x043fecbed8000000 0x3c7ffe7ffc000000

def z748 : W := mkw 0x04ffa9d8d0000000 0x3cffff93fc000000

def z749 : W := mkw 0x0000456688000000 0x3c44fffffc000000

def z750 : W := mkw 0x003d289050000000 0x3cbf3f93fc000000

def z751 : W := mkw 0x42c29744af86b965 0xd1873f9cfe8ce1cf

def z752 : W := mkw 0x01192090703060c8 0x08bb3183fe70e1c0

def z753 : W := mkw 0x063d2c9d7b01b770 0x123c3e1c1f03fff0

def z754 : W := mkw 0x02c2c567ab01b770 0x2ec3c1ffff03fff0

def z755 : W := mkw 0x01192090703060c8 0x04bb0193fe70e1c0

def z756 : W := mkw 0x0202c163a001b770 0x2e43c1e3e103fff0

def z757 : W := mkw 0x453d3e9c5cb6488d 0xd13c3e1c1cfc000f

def z758 : W := mkw 0x88f7bb4803eed922 0xfffffe7c03fffe3f

def z759 : W := mkw 0x04ffedfedb480120 0x3ffffffffffc03f0

def z760 : W := mkw 0x0813ba0000a6d800 0x193bfe0000f3fc00

def z761 : W := mkw 0x06e6c96ba301b770 0x2ec3c1e3e303fff0

def z762 : W := mkw 0x09ee8a91775dbacc 0x0444cf93fd0c1fcc

def z763 : W := mkw 0x01192091743162cc 0x2ebb0193fe73e3cc

def z764 : W := mkw 0x48f7ec270f69d615 0xc4bb007f1e70e23f

def z765 : W := mkw 0x043d2c9c58000000 0x143c3f9ffc000000

def z766 : W := mkw 0x04ffedfed8000000 0x3efffffffd000230

def z767 : W := mkw 0x000844b658000000 0x3c44fffffc000000

def z768 : W := mkw 0x8119309974b362ce 0xffbb319ffef3e3cf

def z769 : W := mkw 0x0a357b63a0ef6f70 0x153c3fe3e0fc03f0

def z770 : W := mkw 0x04cac5fed8000000 0x3cc7fffffc000000

def z771 : W := mkw 0x84ffedfed81001aa 0x3cfffffffc0001c0

def z772 : W := mkw 0x80ec01d8035801aa 0xffff01ffe3fc03ff

def z773 : W := mkw 0x4100120124a76e55 0x000000000003fc00

def z774 : W := mkw 0x04ffecbed8000000 0x38fffe1ffc000000

def z775 : W := mkw 0x80e40000035801aa 0xf7fc007c03fc03ff

def z776 : W := mkw 0x881bbbd800b6d9aa 0xcc03fffc0003ffff

def z777 : W := mkw 0x0413ed6ed8000000 0x0803fe6ffc000000

def z778 : W := mkw 0x041bedfed8000000 0x3c47fffffc000000

def z779 : W := mkw 0x4000462608040c11 0xff44fe7f1d8c1e3f

def z780 : W := mkw 0x0019209050000000 0x3cffff93fc000000

def z781 : W := mkw 0xc0ec57ff0fdf0fbf 0x08b8ff831e731dc0

def z782 : W := mkw 0x0c0857fedbeed800 0x070001fffffffc00

def z783 : W := mkw 0x02c28141a301b770 0x26c301e0e303fff0

def z784 : W := mkw 0x86ffa9d8f358b1ea 0x00bb0180e270e1c0

def z785 : W := mkw 0x04f7ec26d8000000 0x0847fe03fc000000

def z786 : W := mkw 0x00c801d0031001a8 0xf7fc01fc03fc03ff

def z787 : W := mkw 0x00ffa89053580088 0x3fffff93fffc03cc

def z788 : W := mkw 0x02c001412301b770 0x2ec301e3e303fff0

def z789 : W := mkw 0x0119309174b362cc 0x3fff31fffef3e3cc

def z790 : W := mkw 0x89ec13d927fffbee 0xf7fc01fc03ffffff

def z791 : W := mkw 0x0cffedfedb489000 0x3cfffffffc000000

def z792 : W := mkw 0x4119329054b6488d 0xd13830101cfc000f

def z793 : W := mkw 0x02c2c163a301b770 0x08c3c1e3e303fdf0

def z794 : W := mkw 0xc100120127ff6fff 0xc300000003ffffff

def z795 : W := mkw 0x80ee81d8035891aa 0xf7fcc1fc03fc1fff

def z796 : W := mkw 0x04ffedfed8000000 0x08ffffeffc000000

def z797 : W := mkw 0x0011642658000000 0x0803fe03fc000000

def z798 : W := mkw 0x04ffedfedb480000 0x3cfffffffd0c0000

def z799 : W := mkw 0x82ee81d8835891aa 0xf7fc01fc03fc03ff

def z800 : W := mkw 0x0900120124ff6acc 0x0300000002ffe3cc

def z801 : W := mkw 0x01192091743162cc 0x3cbb3193fe70e3cc

def z802 : W := mkw 0x04ffedfed8000000 0xfcfffffffd0c0033

def z803 : W := mkw 0x08f7ba0003eed920 0x3bfffe0003fffff0

def z804 : W := mkw 0x09193a9174b76acc 0x3fbb3f93fef3e3cc

def z805 : W := mkw 0x0cf7ba00d3eed800 0x3bfffe00e3fffc00

def z806 : W := mkw 0x4119329174b76edd 0xffff31ffffffffff

def z807 : W := mkw 0x4108129124b76edd 0xf7fc01fc03ffffff

def z808 : W := mkw 0x0119309174b362cc 0x3fffff93fef3e3cc

def z809 : W := mkw 0x4119329174b76edd 0x3fbb3193fef3ffcc

def z810 : W := mkw 0x04ffedfed8000000 0x3efffffffe03e000

def z811 : W := mkw 0x08f7ba0003eed800 0x38fffe000273fc00

def z812 : W := mkw 0x09ec129127fffacc 0x37fc019003ffffcc

def z813 : W := mkw 0x041becb6d8000000 0x183bfe13fc000000

def z814 : W := mkw 0x04ffedfed8000000 0x3ffffffffef00000

def z815 : W := mkw 0x0000442708010610 0xff44fe7f1d8f1e3f

def z816 : W := mkw 0x840845fed81001aa 0xff44fffffd8c03ff

def z817 : W := mkw 0x800801d8035801aa 0xf7b801fc03fc03ff

def z818 : W := mkw 0x043d6dfed8000000 0x3cbf3ffffc000000

def z819 : W := mkw 0x02e6c16ba301b770 0x2ec7c1efe303fff0

def z820 : W := mkw 0x0cffedfed8684000 0x3cfffffffc700000

def z821 : W := mkw 0x04ffedfed8009000 0x3cfffffffc03fc00

def z822 : W := mkw 0x410844b77c1126dd 0x04000193fc0003cc

def z823 : W := mkw 0x400056272c872e55 0xff44fe7f1f8fffff

def z824 : W := mkw 0x00f7ba0000a64800 0x3bfffe0003fffc00

def z825 : W := mkw 0x84ffedfedb480122 0xfffffffffd8c023f

def z826 : W := mkw 0x04fd6dfed8000000 0x34fc3ffffc000000

def z827 : W := mkw 0x01192090703060c8 0x3fbb3193fef0e3cc

def z828 : W := mkw 0x00c2c56688000000 0x2cc3ffe3fc000000

def z829 : W := mkw 0x04ffedfed8000000 0x3ffffffffc80020c

def z830 : W := mkw 0x03dbf1f2d7b2d5bc 0x1178f0701df01c3c

def z831 : W := mkw 0x04ffedfedb000120 0x3cfffffffe0001c0

def z832 : W := mkw 0x04ffedfedb009120 0x3effffffff03fff0

def z833 : W := mkw 0x000280012001b240 0x2e83c183e203ffc0

def z834 : W := mkw 0x80080090035801aa 0xf7fc01fc03fc03ff

def z835 : W := mkw 0x802c01d8005801aa 0xf77c01fc01fc03ff

def z836 : W := mkw 0x02c2c567ab01b770 0x2ec3ffe3ff03fff0

def z837 : W := mkw 0x0413ec26d8000000 0x1807fe1ffc000000

def z838 : W := mkw 0x02e6c963a301b770 0x2ec7cfe3e303fff0

def z839 : W := mkw 0x02c2c162a300b160 0x2ec3c1e3e303fdc0

def z840 : W := mkw 0x0413ec26d8000000 0x38bbfe03fc000000

def z841 : W := mkw 0x04fd2ddc58000000 0x3cff3ffffc000000

def z842 : W := mkw 0x04d3ed66d8000000 0x0843fe63fc000000

def z843 : W := mkw 0x08f7bb4003eed800 0x3fffffe003fffc00

def z844 : W := mkw 0x001964b658000000 0x3cbbff93fc000000

def z845 : W := mkw 0x043fecbed8000000 0x3cbfff9ffc000000

def z846 : W := mkw 0x02c2c163a301b770 0x2e83c183e203ffc0

def z847 : W := mkw 0x0011300124a36244 0x3fbb3193fef3e3cc

def z848 : W := mkw 0x02c2c163a301b770 0xefc3c1e3e38fffff

def z849 : W := mkw 0x82c2c163a349b772 0xeec3c1e3e30ffff3

def z850 : W := mkw 0x04ffedfed8000000 0x0c47fffffc000000

def z851 : W := mkw 0x0119309174b362cc 0x3cbb3193fe73e1c0

def z852 : W := mkw 0x8ce6cf6e8b4c9922 0xc044ce6c010c1c33

def z853 : W := mkw 0x00ffa9d850000000 0x3cfffffffc000000

def z854 : W := mkw 0x44ffbbd9d4870e15 0xc3bb0180e18f1e3f

def z855 : W := mkw 0x06ffedfedb009530 0x3effffffff03fc30

def z856 : W := mkw 0x0011642658000000 0x3c47fe7ffc000000

def z857 : W := mkw 0x00e6920003ce9800 0x3bfffe0003fffc00

def z858 : W := mkw 0x04ffedfed8000000 0x2cfbffe3fc000000

def z859 : W := mkw 0xc2e6c76e8b4c9d33 0xc044ce6c010c1c33

def z860 : W := mkw 0x08f7a8000368d000 0x3afffe000373fc00

def z861 : W := mkw 0x04ffedfedb000000 0x3effffffff000000

def z862 : W := mkw 0x0000402320012650 0x2e83c183e203ffc0

def z863 : W := mkw 0x493d3e945cfe488d 0xd13c3e1c1cfc000f

def z864 : W := mkw 0x04ffedfed8100088 0x3cfffffffc0003cc

def z865 : W := mkw 0x4ae6cf668b4c9d31 0xc044ce6c010c1c33

def z866 : W := mkw 0x400056272c872e55 0xff47fe7ffd8ffe3f

def z867 : W := mkw 0x0613ec26d8009410 0x0803fe03fc001c00

def z868 : W := mkw 0x0837ba0000eed800 0x3b7ffe0001fffc00

def z869 : W := mkw 0x0837ba0003eed800 0x1b3ffe0003fffc00

def z870 : W := mkw 0xc20845ffac1127ff 0xc40001fffc0003ff

def z871 : W := mkw 0x00192091701122c8 0x3fbb3193fef3e3cc

def z872 : W := mkw 0x070845fffc1127fc 0x040001fffc0003fc

def z873 : W := mkw 0x04ffac9c58000000 0x3cffff9ffc000000

def z874 : W := mkw 0x04ffedfedb009000 0x3cfffffffd001c00

def z875 : W := mkw 0x0119329054b6488c 0x113c3e101cfc000c

def z876 : W := mkw 0x04f7ed6ed8000000 0x2cc7ffeffc000000

def z877 : W := mkw 0x8cffa9d8d378d1aa 0x00bb0180e270e1c0

def z878 : W := mkw 0x02c28141a301b770 0x2ac3c180e303fff0

def z879 : W := mkw 0x80ec01d8035801aa 0xd5bc01fc02fc03ff

def z880 : W := mkw 0x08f7bb4083eed800 0x3bffff80e3fffc00

def z881 : W := mkw 0x08f7ba0007eed804 0x3bfffe101ffffc0c

def z882 : W := mkw 0x08e4120003eed800 0x3bfcfe0003fffc00

def z883 : W := mkw 0x0100120124b76acc 0x0300000003ffffcc

def z884 : W := mkw 0x02c280012301b770 0x2ec3c183e303fff0

def z885 : W := mkw 0x00f7a80050000000 0x38fffe03fc000000

def z886 : W := mkw 0x400056260c860c15 0xfb44fe7c1d8f1c3f

def z887 : W := mkw 0x00c0416323012770 0x2ec3c1e3e303fff0

def z888 : W := mkw 0x80ec01d8035801aa 0xfffcc1fc03ff1fff

def z889 : W := mkw 0x04d3ed66db000120 0x2ec3ffe3ff0003f0

def z890 : W := mkw 0x02c28140a300b160 0x02830180e303fdc0

def z891 : W := mkw 0x06d3ed66db009530 0x0843fe63fd001c30

def z892 : W := mkw 0x02c2c163a301b770 0x3ec3f1f3ff03fff0

def z893 : W := mkw 0x89ffa9d87378f1ea 0x00bb0180e270e1c0

def z894 : W := mkw 0x0cffedfedb68d000 0x3effffffff73fc00

def z895 : W := mkw 0x0413ec26d8000000 0x3c03fe13fc000000

def z896 : W := mkw 0x02c28140a300b160 0x0883c180e203fdc0

def z897 : W := mkw 0x08f7ba0053eed800 0x3bfffe03fffffc00

def z898 : W := mkw 0x0119309174b362cc 0x15bb3193fef0e3cc

def z899 : W := mkw 0x04ffedfed8000000 0x14bf3ffffc000000

def z900 : W := mkw 0x80ec01d8035801aa 0xd37c007c03fc03ff

def z901 : W := mkw 0x802c00980058008a 0xf7fc01fc03fc03ff

def z902 : W := mkw 0x86e6cd6fab49b772 0xeec7cfefe30ffff3

def z903 : W := mkw 0x860845fff81127fa 0xc40001fffc0003ff

def z904 : W := mkw 0x04d3ec26db009000 0x2ac3fe03ff03fc00

def z905 : W := mkw 0x08f7ba0003eed800 0x2afbfe000373fc00

def z906 : W := mkw 0x0cf7bb4883eed800 0x3bfffe0003fffc00

def z907 : W := mkw 0x041bedfed8000000 0x3cbbfffffc000000

def z908 : W := mkw 0x86ffedfedb489532 0xfcfffffffd0c1c33

def z909 : W := mkw 0x84ffedfed81001aa 0xfffffffffef003ff

def z910 : W := mkw 0x42c2c567af01b775 0xfec7ffffff03ffff

def z911 : W := mkw 0x02c28141a301b770 0x2e830183e303fff0

def z912 : W := mkw 0x0cf7ec26db68d000 0x08bbfe03fe70e000

def z913 : W := mkw 0x4313f627fca7fe55 0x0803fe03fc03fc00

def z914 : W := mkw 0x020040232301b770 0x2ec3c1e3e303fff0

def z915 : W := mkw 0x0119329174b76acc 0x3fbf3f93feffe3cc

def z916 : W := mkw 0x400056270c870e15 0xd344fe7c1d8f1e3f

def z917 : W := mkw 0x0013a80050000000 0x0803fe03fc000000

def z918 : W := mkw 0x04ffecb6d8000000 0x3cffff93fc000000

def z919 : W := mkw 0x04f7ec26d8000000 0x08bbfe03fc000000

def z920 : W := mkw 0x4900120127fffedd 0xc300000003ffffff

def z921 : W := mkw 0x02c2c163a301b770 0x3fc3c1f3e383fffc

def z922 : W := mkw 0x80eec5fe8b5801aa 0xfffffffffffc03ff

def z923 : W := mkw 0x84ffedfed8480002 0xfcfffffffc0c0003

def z924 : W := mkw 0x84fd6dfedb5801aa 0xf7fc3ffffffc03ff

def z925 : W := mkw 0x0413ed66d8000000 0x0c03ffe3fc000000

def z926 : W := mkw 0x0119309174b362cc 0xffbb3193ffffe3ff

def z927 : W := mkw 0x84ffedfed81001aa 0xfffffffffd8c03ff

def z928 : W := mkw 0x80ec01d8035801aa 0xfffc31ff1ffc03ff

def z929 : W := mkw 0x04f7ed6ed8000000 0x0803fe03fc000000

def z930 : W := mkw 0x08f7ba0003eed800 0x0bbbfe0003fffc00

def z931 : W := mkw 0x84ffedfedb5891aa 0xffffffffffffffff

def z932 : W := mkw 0x0000000120012650 0x2e830183e303fff0

def z933 : W := mkw 0x05ffedfed8304088 0x3cfffffffc700000

def z934 : W := mkw 0x06ffedfedb009120 0x3cfffffffc000000

def z935 : W := mkw 0x06c2c56fab01b770 0x2ec3c1efe303fff0

def z936 : W := mkw 0x02c2c163a301b770 0xeec7c1efe30ffff3

def z937 : W := mkw 0x02c2c163a349b770 0x2fc3c1e3e3fffff0

def z938 : W := mkw 0x08e69a0003eed800 0x33fcce0003fffc00

def z939 : W := mkw 0x4119329174b76acd 0xffbb3193feffe3cf

def z940 : W := mkw 0x84ffedfedb480122 0xfffffffffffc0033

def z941 : W := mkw 0x0000000120012240 0x2ec3c183e303ffc0

def z942 : W := mkw 0x08e68a00034c9800 0x3bffce0003fffc00

def z943 : W := mkw 0x80ee89d8035801aa 0xf7fccffc03fc03ff

def z944 : W := mkw 0x043d6dfed8000000 0x3c7cfffffc000000

def z945 : W := mkw 0x4a13fe27aca7fe55 0x0803fe03fc03fc00

def z946 : W := mkw 0x04116c26d8000000 0x00003e03fc000000

def z947 : W := mkw 0x04d3ec26d8000000 0x28c3fe03fc000000

def z948 : W := mkw 0x42005627ac872e55 0xff44fe7ffd8f1e3f

def z949 : W := mkw 0x02c2c163a001b770 0x2cc3c1e3e003fff0

def z950 : W := mkw 0x04d3ed66d8000000 0x0883ff83fc000000

def z951 : W := mkw 0x04ffedfed8000410 0x3cfffffffd001c30

def z952 : W := mkw 0x84ffedfedb5801aa 0x3ffffffffef003cc

def z953 : W := mkw 0x0813ba0000a6d800 0x3bfffe0003fffc00

def z954 : W := mkw 0x0202c163a301b770 0x0e03c1e3e303fff0

def z955 : W := mkw 0x0000120104870a04 0xff44fe7f1d8f1e3f

def z956 : W := mkw 0x4a00120127efff75 0xc300000003ffffff

def z957 : W := mkw 0x4100120124b76acd 0xc300000002ffe3cf

def z958 : W := mkw 0x0000562608860800 0xff44fe7f1d8f1e3f

def z959 : W := mkw 0x08f7bb4003eed920 0x3bfffe6003fffc30

def z960 : W := mkw 0x0413ec26d8000000 0xff47fe7ffd8c023f

def z961 : W := mkw 0x0900120124a7fa44 0x000000000003fc00

def z962 : W := mkw 0x02e6c163a349b770 0xffffc1ffe3ffffff

def z963 : W := mkw 0x04ffedfed8100088 0x3dfffffffcf0000c

def z964 : W := mkw 0x02c2c567ab01b770 0x2ec7cfefe303fff0

def z965 : W := mkw 0x0cffedfed820d000 0x3cfffffffc00e000

def z966 : W := mkw 0x8900120127fffbee 0xc300000003ffffff

def z967 : W := mkw 0x06e6cd6fab01b770 0x3ec7ffffff03fff0

def z968 : W := mkw 0x42c2c567ab01b771 0xeec3c1efe303fff3

def z969 : W := mkw 0x08f7ba0003eed800 0xfbfffe6c03fffc33

def z970 : W := mkw 0x0111300174a36244 0x3fbb3183fef3e3c0

def z971 : W := mkw 0x001ba89050000000 0x3cbbff93fc000000

def z972 : W := mkw 0xc200120127dfbfff 0xc300000003ffffff

def z973 : W := mkw 0x02c2c163a301b770 0x0a83c183e303fff0

def z974 : W := mkw 0x00e4014003480120 0xf7fc01fc03fc03ff

def z975 : W := mkw 0x02c2c163a301b770 0x3ec7ffe3e303fff0

def z976 : W := mkw 0x0119329174b76acc 0xffffffffffffffff

def z977 : W := mkw 0x00c2c5668b000120 0xffc7ffffff8c03ff

def z978 : W := mkw 0x043d6cbe58000000 0x3cfffffffc000000

def z979 : W := mkw 0x400056270c870e15 0xfffcfe7f1fff1e3f

def z980 : W := mkw 0x08f7bb4003eed920 0x3bffff8003fffdc0

def z981 : W := mkw 0x04f7ec26d8000000 0x3cfffe7ffc000000

def z982 : W := mkw 0x8cffedfedb78d1aa 0x3cfffffffe70e1c0

def z983 : W := mkw 0x04ffedfedb489000 0x3ffffffffffffc00

def z984 : W := mkw 0x8c3d3e9c58fe488a 0xd13c3e1c1cfc000f

def z985 : W := mkw 0x04dbedf6d8000000 0x3cfbfff3fc000000

def z986 : W := mkw 0x04ffedfed8100088 0x3cfffffffe7001c0

def z987 : W := mkw 0x84f7ed6edb480122 0xc847fe6ffd0c0033

def z988 : W := mkw 0x04ffedfed8100088 0xfffffffffffc03ff

def z989 : W := mkw 0x84ffedfedb5801aa 0xfdfffffffdfc003f

def z990 : W := mkw 0x843d2c9c5858008a 0xffbf3f9ffefc03cf

def z991 : W := mkw 0x84ffedfedb58008a 0xfffffffffffc000f

def z992 : W := mkw 0x04ffedfed8000000 0x0cbbfffffc000000

def z993 : W := mkw 0x00c2c163a0012650 0x2ec3c1e3e303fff0

def z994 : W := mkw 0x00c281412301b360 0x2ec3c1e3e303fff0

def z995 : W := mkw 0x84ffedfed858008a 0x3cfffffffc700000

def z996 : W := mkw 0x09193a9054b6488c 0x11383e101cf0000c

def z997 : W := mkw 0x00c2c163a301b240 0x2ec3c1e3e303ffc0

def z998 : W := mkw 0x80ffa9d8535801aa 0xfffffffffffc03ff

def z999 : W := mkw 0x0ae6c963a349b770 0x2ec3c1e3e303fff0

def z1000 : W := mkw 0x08353a0003eed800 0x3b7cfe0003fffc00

def z1001 : W := mkw 0x0119309174b366dc 0x3fbb3193fff3fffc

def z1002 : W := mkw 0x08f7ba0003eed800 0x3ffffe7c03fffc00

def z1003 : W := mkw 0x0119309174b362cc 0x3bbb3183fef3e1c0

def z1004 : W := mkw 0x06ffedfed8000530 0x3cfffffffc000030

def z1005 : W := mkw 0x82c2c16ba301b772 0xeec3c1efe303fff3

def z1006 : W := mkw 0x84ffedfedb5801aa 0xfcfffffffe7003ff

def z1007 : W := mkw 0x0119309174b362cc 0x19bb3193fef3e1cc

def z1008 : W := mkw 0x04ffedfed8000000 0xfdfffffffc8c000f

def z1009 : W := mkw 0x410056272ca76e55 0xff44fe7f1d8ffe3f

def z1010 : W := mkw 0x08f7ba0000a6d800 0x3bfffe0002f3fc00

def z1011 : W := mkw 0x04d3ed66d8000000 0x3cc7fffffc000000

def z1012 : W := mkw 0x0119309174b362cc 0xffbb31fffef3e3ff

def z1013 : W := mkw 0x05e6dd6facb362cc 0x0344ce6c02f3e3cc

def z1014 : W := mkw 0x04196dfed8000000 0x04003ffffc000000

def z1015 : W := mkw 0x420012012487be55 0xc3000000018ffe3f

def z1016 : W := mkw 0x84ffedfedb5801aa 0xfcfffffffd0c03ff

def z1017 : W := mkw 0x0119309174b362cc 0x3ffbf193fff3ffcc

def z1018 : W := mkw 0x84ec01d8d35801aa 0xf7fc01fce3fc03ff

def z1019 : W := mkw 0x04ffedfedb000120 0xffffffffff8c03ff

def z1020 : W := mkw 0x00081091249322cc 0x3fbb3193fef3e3cc

def z1021 : W := mkw 0x04ffedfedb480000 0x3cfffffffe700000

def z1022 : W := mkw 0x400016040c860805 0xff44fe7c1d8f1e3f

def z1023 : W := mkw 0x4119309174b366dd 0xffbb3193fef3e3ff

def z1024 : W := mkw 0x0837ba0000eed800 0x3bbffe0002fffc00

def z1025 : W := mkw 0x08f7ba0003eed800 0x08fffe00037ffc00

def z1026 : W := mkw 0x043fedfed8000000 0x1c3ffffffc000000

def z1027 : W := mkw 0x84ffedfedb5801aa 0x08bbff83fe7001c0

def z1028 : W := mkw 0x001964b658100088 0xfffffffffffc03ff

def z1029 : W := mkw 0x08f7ba0003eed800 0xfbfffe1c03fffc0f

def z1030 : W := mkw 0x00ec01d800100088 0xf7fc01fc03fc03ff

def z1031 : W := mkw 0x04ffedfed8000000 0x147cfffffc000000

def z1032 : W := mkw 0x08f7ba0003eed800 0x03ffce0003fffc00

def z1033 : W := mkw 0x04ffedfedb580088 0x3ffffffffffc03cc

def z1034 : W := mkw 0x84ffedfedb5801aa 0x3effffffff7003f0

def z1035 : W := mkw 0x00f7ed6688000000 0x3cfffffffc000000

def z1036 : W := mkw 0x0413ec26d8000000 0x2c43fe63fc000000

def z1037 : W := mkw 0x4100120124b76edd 0x0300000002f3ffcc

def z1038 : W := mkw 0x01192091703162c8 0x3ebb3193fe73e3c0

def z1039 : W := mkw 0x04ffedfed8000000 0xfcfffffffc00023f

def z1040 : W := mkw 0x093d3a9050fe4888 0x113c3e0000fc0000

def z1041 : W := mkw 0x42c2c567af01b775 0xffc7c1ffff8fffff

def z1042 : W := mkw 0x400056260c860c15 0xf744fe7c1d8c1e3f

def z1043 : W := mkw 0x400046270c050e15 0xfc44fe7f1d0c1e3f

def z1044 : W := mkw 0x84ee89d8835801aa 0xf7fc01fc03fc03ff

def z1045 : W := mkw 0x041becb6d8000000 0x08bbff83fc000000

def z1046 : W := mkw 0x04ffedfed8000000 0x38ffff83fc000000

def z1047 : W := mkw 0x00ffecb658000000 0x3cfffffffc000000

def z1048 : W := mkw 0x84ffedfedb5801aa 0xfdfffffffefc01cf

def z1049 : W := mkw 0x00eec5fe88000000 0x3cfffffffc000000

def z1050 : W := mkw 0x08f7ba0003eed800 0x197ffe0001fffc00

def z1051 : W := mkw 0x0119309174b362cc 0xffbf319ffeffe3cf

def z1052 : W := mkw 0x88f7ba0803eed802 0xfbfffe0c03fffc03

def z1053 : W := mkw 0x0af7bb4083eed920 0x3bfffe0003fffc00

def z1054 : W := mkw 0x400056270ca74e15 0xff44fe7f1ffffe3f

def z1055 : W := mkw 0x4119329174b76edd 0xffffff93ffffffff

def z1056 : W := mkw 0x0202c023a001b650 0x2ec3c1e3e303fff0

def z1057 : W := mkw 0x84ffedfed810008a 0xfcfffffffc00000f

def z1058 : W := mkw 0x08f7aa00036cd800 0x2affce00037ffc00

def z1059 : W := mkw 0x80e40148035801aa 0xf3fc006c03fc03ff

def z1060 : W := mkw 0x893d3a9854fe488e 0xd13c3e1c1cfc000f

def z1061 : W := mkw 0x0413ec26d8009000 0x0803fe03fc03fc00

def z1062 : W := mkw 0x02e6c163a349b770 0x2efbc1e3e373fff0

def z1063 : W := mkw 0x04ec45fed8000000 0x3cfcfffffc000000

def z1064 : W := mkw 0x80ee81d8035891aa 0xf7ff01fc03fce3ff

def z1065 : W := mkw 0x08f7ba0003eed800 0x3ffffe131ffffc00

def z1066 : W := mkw 0x80ec01d8035801aa 0xc7b801fc03fc03ff

def z1067 : W := mkw 0x04f7ec26db480000 0x3bfffe03fffc0000

def z1068 : W := mkw 0x420012012487be55 0x000000000003fc00

def z1069 : W := mkw 0x84ffedfedb5801aa 0x3ffffffffffc01c0

def z1070 : W := mkw 0x04ffedfed8000000 0x187ffe7ffc000000

def z1071 : W := mkw 0x02004163a301b770 0x2e8301e3e303fff0

def z1072 : W := mkw 0x88ee89d8035891aa 0xf7fc01fc03fc03ff

def z1073 : W := mkw 0x0202c163a001b770 0x0803c183e003fdc0

def z1074 : W := mkw 0x041becb6d8100088 0x3fbbff93fef003cc

def z1075 : W := mkw 0x0437ec26d8000000 0x183ffe03fc000000

def z1076 : W := mkw 0x0119309174b362cc 0x2ebb3183fe73e3c0

def z1077 : W := mkw 0x0b00120127fffffc 0x0300000003fffffc

def z1078 : W := mkw 0x0119309074b260cc 0x3dbb3193fef0e1cc

def z1079 : W := mkw 0x041becbed8000000 0x0803fe1ffc000000

def z1080 : W := mkw 0x01192091743162cc 0x37bb0193fef0e3cc

def z1081 : W := mkw 0x400056270c870e15 0xd944fe7f1d8f1c3f

def z1082 : W := mkw 0x08f7bb4003eed920 0xfffffffc03ffffff

def z1083 : W := mkw 0x802c01d8035801aa 0xd73c01fc03fc03ff

def z1084 : W := mkw 0x0119309174b362cc 0x0cbb3193fe73e3cc

def z1085 : W := mkw 0x84ffedfedb480122 0xfeffffffff0c03f3

def z1086 : W := mkw 0x04112c0458000000 0x08033e03fc000000

def z1087 : W := mkw 0x04ffaddcd8000000 0x3cbf3f9ffc000000

def z1088 : W := mkw 0x82e6c16ba349b772 0xffffc1efe3fffff3

def z1089 : W := mkw 0x4100120124a76e55 0xc3000000018ffe3f

def z1090 : W := mkw 0x84ffedfed85801aa 0xfdfffffffcfc03ff

def z1091 : W := mkw 0x04192c9458000000 0x3cbb3f93fc000000

def z1092 : W := mkw 0x0919329054fe488c 0x113830101cfc000c

def z1093 : W := mkw 0x80ec01d8035801aa 0xd57c01fc01fc03ff

def z1094 : W := mkw 0x0413ec26d8000000 0x0847fe6ffc000000

def z1095 : W := mkw 0x00dbe5f6d8000000 0x3cfffffffc000000

def z1096 : W := mkw 0x041becb6d8000000 0x0c03ff93fc000000

def z1097 : W := mkw 0x411936945cb6488d 0x11383e101cf0000c

def z1098 : W := mkw 0x04f7ed6ed8000000 0x38fffe6ffc000000

def z1099 : W := mkw 0x041becb6d8000000 0x3cfffffffc000000

def z1100 : W := mkw 0x04ffedfed8000000 0x3cbbff93fc000000

def z1101 : W := mkw 0x0900120127effa44 0x0300000003fffc00

def z1102 : W := mkw 0x04ffedfed8000000 0x3ffffffffd8c0000

def z1103 : W := mkw 0x42c2c567af01b775 0x2ec3c1e3ff03fff0

def z1104 : W := mkw 0x04ffedfed8000120 0x3cfffffffc0003f0

def z1105 : W := mkw 0x04ffedfedb1001a8 0x3ffffffffff003fc

def z1106 : W := mkw 0x020000012301b770 0x02830180e303fff0

def z1107 : W := mkw 0x0cffedfedb68d000 0x3ffffffffffce000

def z1108 : W := mkw 0x0002c42688000000 0x0803fe03fc000000

def z1109 : W := mkw 0x08f7ba0003eed800 0x137cfe0003fffc00

def z1110 : W := mkw 0x4000120124872e55 0xc3000000038fffff

def z1111 : W := mkw 0x400056270c870e15 0xffc4ffff1f8f1fff

def z1112 : W := mkw 0x88f7bb4803eed922 0xffffffec03fffff3

def z1113 : W := mkw 0x00f5320003ee4800 0x3bfffe0003fffc00

def z1114 : W := mkw 0x02c2c163a301b770 0xeec3c1ffe303ffff

def z1115 : W := mkw 0x88f7ba0003eed922 0xfbfffe0003fffc33

def z1116 : W := mkw 0x80fd65fe5b5801aa 0xfffffffffffc03ff

def z1117 : W := mkw 0x04f7ed66d8000000 0x3cffffe3fc000000

def z1118 : W := mkw 0x04dbedfed8000000 0x2cc3fffffc000000

def z1119 : W := mkw 0xc13d369c5cfe488f 0xd13c3e1c1cfc000f

def z1120 : W := mkw 0x00ec009003580088 0xf7fc01fc03fc03ff

def z1121 : W := mkw 0x84ffedfedb5801aa 0xfcffffffff7c01f3

def z1122 : W := mkw 0x0119329174b76acc 0x3fbb3193ffffffcc

def z1123 : W := mkw 0x08353a0000ee4800 0x3bfffe0003fffc00

def z1124 : W := mkw 0xc1ec13d927ff6fff 0xf7fc01fc03ffffff

def z1125 : W := mkw 0x0ee6cf6e8b4c9d30 0x0044ce6c010c1c30

def z1126 : W := mkw 0x02c2c567ab01b770 0xffc7ffffff8fffff

def z1127 : W := mkw 0x0413ec26d8000000 0x2c83ff83fc000000

def z1128 : W := mkw 0x802c01d8005801aa 0xf7bc01fc02fc03ff

def z1129 : W := mkw 0xc10845ff7c1127ff 0xc40001fffc0003ff

def z1130 : W := mkw 0x0c13ec26d820d000 0x0803fe03fc00e000

def z1131 : W := mkw 0x06ffedfed8009410 0x3cfffffffc001c00

def z1132 : W := mkw 0x0202c023a001b650 0x0c03c183e003ffc0

def z1133 : W := mkw 0x0019309170a36240 0x3fbb3193fef3e3c0

def z1134 : W := mkw 0x02c2c163a301b770 0x068301e3e303fff0

def z1135 : W := mkw 0x8cffedfedb78d1aa 0xfffffffffffce3ff

def z1136 : W := mkw 0x84ffedfed8000122 0xfcfffffffc000033

def z1137 : W := mkw 0x80ec01d8005801aa 0xf5fc01fc00fc03ff

def z1138 : W := mkw 0x02c2c163a301b770 0x3ec7c1ffe303fff0

def z1139 : W := mkw 0x02c2c163a301b770 0x0c83c1e3e203fff0

def z1140 : W := mkw 0x04ffedfed8000000 0x3efffffffd031c00

def z1141 : W := mkw 0x80ec01d8035801aa 0xfffcfffc03fc03ff

def z1142 : W := mkw 0x00d3b20003a6d800 0x3bfffe0003fffc00

def z1143 : W := mkw 0x02e6c163a349b770 0x2ec7c1e3e30ffff0

def z1144 : W := mkw 0x00c280002300b040 0x2ac3c180e303fdc0

def z1145 : W := mkw 0x06ffedfedb009530 0x3effffffff001ff0

def z1146 : W := mkw 0x02c2c163a301b770 0x2ac3c183e303fdc0

def z1147 : W := mkw 0x02c2c163a701b774 0x2ec3c1f3ff03fffc

def z1148 : W := mkw 0x0d3d3e9c5cfe488c 0x113c3e1c1cfc000c

def z1149 : W := mkw 0x4100120124972edd 0xc3000000018f1fff

def z1150 : W := mkw 0x430845f7fc1127fd 0xc40001fffc0003ff

def z1151 : W := mkw 0x84ffedfed858008a 0xfffffffffdfc023f

def z1152 : W := mkw 0x0837ba0000eed800 0x083bfe000073fc00

def z1153 : W := mkw 0x00ffe9f2d0000000 0x3cfffff3fc000000

def z1154 : W := mkw 0x4300120127b7fffd 0xc300000003ffffff

def z1155 : W := mkw 0x08d3ba0003a6d800 0x3bfbfe0003f3fc00

def z1156 : W := mkw 0x041965fed8000000 0x3cfffffffc000000

def z1157 : W := mkw 0x04f7ed6ed8000000 0x3c47fe7ffc000000

def z1158 : W := mkw 0x0413ec26d8000000 0x0c03fe7ffc000000

def z1159 : W := mkw 0x400056270c870e15 0xffc7fffffd8f1e3f

def z1160 : W := mkw 0x84fd2ddc5b5801aa 0xffff3ffffffc03ff

def z1161 : W := mkw 0x4513fe27fca76e55 0x0803fe03fc03fc00

def z1162 : W := mkw 0x040845fed8000000 0x14043ffffc000000

def z1163 : W := mkw 0x02c2c163a301b770 0x3ffbc1e3e3f3fff0

def z1164 : W := mkw 0x82e6c16ba349b772 0xffc7c1ffe38fffff

def z1165 : W := mkw 0x043d6cbed8000000 0x103c3e1ffc000000

def z1166 : W := mkw 0x80ec01d8035801aa 0xffff01fc03ffe3ff

def z1167 : W := mkw 0x0119309174b362cc 0x3ffb31f3fff3e3fc

def z1168 : W := mkw 0x0813ba0003eed800 0x3bbbfe0003fffc00

def z1169 : W := mkw 0x84ffedfedb480122 0x3cfffffffc000000

def z1170 : W := mkw 0x04ffedfed8000000 0x18bfff9ffc000000

def z1171 : W := mkw 0xc2ec13d927dfbfff 0xf7fc01fc03ffffff

def z1172 : W := mkw 0x0002c42688000000 0x3c47fe7ffc000000

def z1173 : W := mkw 0x420012012787bf75 0x020000000303fff0

def z1174 : W := mkw 0x02c28141a301b360 0x2ec3c183e303ffc0

def z1175 : W := mkw 0x82e6c16ba349b772 0x2ec3c1e3e303fff0

def z1176 : W := mkw 0x42c013412787bf75 0xf7c401fc038fffff

def z1177 : W := mkw 0x02c2c163a301b770 0x2cc3c1e3e203fdc0

def z1178 : W := mkw 0x04004426d8000000 0x0800fe03fc000000

def z1179 : W := mkw 0x0202c023a301b770 0x2e83c183e303fff0

def z1180 : W := mkw 0x08f7ba0003eed800 0x3ffffe6003fffe30

def z1181 : W := mkw 0x4200120124872f75 0xc3000000018f1fff

def z1182 : W := mkw 0x450845fffc1126dd 0xc40001fffc0003ff

def z1183 : W := mkw 0x08f7bb4803eed800 0x3bfffe6c03fffc00

def z1184 : W := mkw 0x0119309070b260c8 0x3fbb3193fef3e1c0

def z1185 : W := mkw 0x02c2c163a301b770 0x0c43c1e3e103fff0

def z1186 : W := mkw 0x02c2c162a300b570 0x2ac3c1e0e303fdf0

def z1187 : W := mkw 0x043d2c9c58000000 0x183f3e1ffc000000

def z1188 : W := mkw 0x04ffedfedb009000 0x3cfffffffe00e000

def z1189 : W := mkw 0x04eecdfed8000000 0x3c44fffffc000000

def z1190 : W := mkw 0x02004163a0012770 0x2ec3c1e3e303fff0

def z1191 : W := mkw 0x843d6dfed85801aa 0xd53c3ffffcfc03ff

def z1192 : W := mkw 0x01080091741122cc 0x3fbb0193fef3e3cc

def z1193 : W := mkw 0x84ec45fedb5801aa 0xfffcfffffffc03ff

def z1194 : W := mkw 0x88f7bb4803eed922 0x3bfffe0003fffc00

def z1195 : W := mkw 0x86ffedfedb5895ba 0xfffffffffffc1fff

def z1196 : W := mkw 0x02c2c023a301b650 0x2ec3c183e303ffc0

def z1197 : W := mkw 0x4913fe277ca7fe55 0x0803fe03fc03fc00

def z1198 : W := mkw 0x08f7ba0000eed800 0x39fffe0000fffc00

def z1199 : W := mkw 0x043fecbed8000000 0x083bfe03fc000000

def z1200 : W := mkw 0x04ffedfedb480000 0xfffffffffffc023f

def z1201 : W := mkw 0x08f7ba0003eed800 0x3fffff8003ffffc0

def z1202 : W := mkw 0x80ec01d8535801aa 0xf7fc01fffffc03ff

def z1203 : W := mkw 0x08f7ba0003eed800 0x19bffe0002fffc00

def z1204 : W := mkw 0x08f7ba0003eed800 0xfbfffe0003fffe3f

def z1205 : W := mkw 0x0019249458000000 0x3cbf3f9ffc000000

def z1206 : W := mkw 0x42c2c163a701b775 0xeec3c1e3e303ffff

def z1207 : W := mkw 0x00f7b80003a2d000 0x3bfffe0003f3fc00

def z1208 : W := mkw 0x84ffedfed858008a 0xfffffffffefc03cf

def z1209 : W := mkw 0x48f7ba0007eed805 0xfbfffe0003fffc0f

def z1210 : W := mkw 0x400056260c860c15 0xfd44fe7f1d8c1c3f

def z1211 : W := mkw 0x0900120124b7facc 0x0300000002f3ffcc

def z1212 : W := mkw 0x01192091743162cc 0x00bb0183fe70e1c0

def z1213 : W := mkw 0x0413ec26d8000000 0x3847fe03fc000000

def z1214 : W := mkw 0x0011320000a64800 0x3bbbfe0002f3fc00

def z1215 : W := mkw 0x0119309174b362cc 0x3fff3193ffffe3cc

def z1216 : W := mkw 0x0202c163a001b770 0x2e83c1e3e203fff0

def z1217 : W := mkw 0x02c28140a300b160 0x2ec3c1e0e303fff0

def z1218 : W := mkw 0x0437ec2ed8000000 0x0807fe0ffc000000

def z1219 : W := mkw 0x04e6cd6e88000000 0x3cc7fffffc000000

def z1220 : W := mkw 0x0119329174b76acc 0x3fbbff93fef3ffcc

def z1221 : W := mkw 0x841bedfed81001aa 0xcc03fffffc0003ff

def z1222 : W := mkw 0x041bedfed8000000 0x0803ff83fc000000

def z1223 : W := mkw 0x04ffedfed8000000 0x3efffffffe0003c0

def z1224 : W := mkw 0x04ffedfed8204000 0x3cfffffffe70e000

def z1225 : W := mkw 0x08f7ba0003eed800 0x3bbbfe0002f3fc00

def z1226 : W := mkw 0x84ffedfedb1001aa 0xfeffffffff0003ff

def z1227 : W := mkw 0x09f7ba0057eed804 0x3bfffe001ffffc00

def z1228 : W := mkw 0x0811320003eed800 0x3bfffe0003fffc00

def z1229 : W := mkw 0x08f7ba0003eed800 0x3ffffe1003fffe0c

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkA : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z1,z2,z3,z4,z5,z6]),(0,[z0,z1,z7,z2,z4,z5,z6]),(0,[z0,z1,z2,z8,z4,z5,z6]),(0,[z9,z0,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z10,z6]),(0,[z0,z1,z2,z4,z5,z11,z6]),(0,[z0,z1,z12,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z13])],[(0,[z14,z0,z1,z15,z4,z5,z6]),(0,[z0,z1,z2,z4,z16,z17,z6]),(0,[z18,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z19,z5,z6]),(0,[z0,z1,z4,z5,z20,z6,z21])],[(0,[z22,z0,z1,z2,z4,z5,z6]),(0,[z23,z0,z1,z15,z4,z5,z6]),(0,[z24,z0,z1,z2,z4,z5,z25]),(0,[z18,z0,z1,z4,z26,z5,z6]),(0,[z0,z1,z2,z4,z5,z27,z6]),(0,[z0,z1,z2,z4,z5,z28,z6])],[(0,[z0,z1,z2,z4,z29,z5,z6]),(0,[z0,z30,z1,z2,z4,z5,z6]),(0,[z0,z1,z15,z31,z4,z5,z6]),(0,[z0,z1,z32,z4,z5,z6,z33])],[(0,[z0,z1,z34,z2,z4,z5,z6]),(0,[z24,z0,z1,z2,z4,z35,z5]),(0,[z0,z30,z1,z4,z26,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z36]),(0,[z37,z0,z1,z2,z4,z5,z6])],[(0,[z14,z0,z2,z38,z4,z5,z6]),(0,[z39,z40,z1,z2,z4,z5,z6]),(0,[z41,z0,z1,z2,z4,z5,z6]),(0,[z0,z42,z1,z4,z5,z6,z33]),(0,[z0,z1,z43,z2,z4,z5,z6]),(0,[z44,z0,z45,z2,z4,z5,z6]),(0,[z46,z0,z1,z2,z4,z5,z47])],[(0,[z0,z42,z1,z2,z4,z5,z28]),(0,[z0,z1,z2,z4,z48,z5,z6])]],
   [[(0,[z0,z1,z49,z2,z4,z5,z6]),(0,[z50,z0,z2,z4,z5,z6,z51]),(0,[z0,z1,z32,z2,z4,z52,z6]),(0,[z0,z1,z2,z4,z5,z6,z53])],[(0,[z0,z1,z2,z4,z5,z54,z6]),(0,[z55,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z56,z6]),(0,[z24,z0,z1,z2,z4,z5,z57]),(0,[z0,z1,z4,z5,z6,z33,z58]),(0,[z0,z1,z2,z4,z5,z6,z59]),(0,[z0,z1,z2,z4,z5,z6,z60])],[(1,[z0,z2,z61,z4,z5,z6]),(0,[z0,z1,z62,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z63,z6]),(0,[z0,z1,z2,z4,z64,z5,z6])],[(0,[z0,z1,z2,z4,z5,z6,z65]),(0,[z39,z1,z2,z4,z66,z5,z6])],[(0,[z67,z0,z1,z2,z4,z5,z6]),(0,[z68,z0,z69,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z70]),(0,[z71,z0,z1,z2,z4,z5,z6]),(0,[z0,z72,z2,z4,z5,z6,z51]),(0,[z0,z1,z4,z5,z6,z73,z33]),(1,[z0,z74,z2,z4,z5,z6])],[(0,[z0,z1,z2,z2,z4,z5,z6]),(0,[z44,z75,z0,z1,z4,z5,z6]),(0,[z0,z42,z2,z4,z76,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z77])],[(0,[z75,z0,z1,z2,z4,z5,z6]),(0,[z0,z78,z1,z2,z4,z5,z6]),(1,[z1,z2,z4,z5,z79,z6]),(0,[z0,z80,z1,z4,z5,z6,z33])],[(0,[z0,z1,z69,z15,z4,z5,z6]),(0,[z75,z0,z1,z4,z26,z5,z6]),(0,[z81,z0,z2,z4,z66,z5,z6]),(0,[z0,z1,z2,z4,z5,z82,z6]),(0,[z0,z1,z2,z4,z5,z6,z83]),(0,[z0,z1,z2,z4,z84,z5,z6]),(0,[z0,z1,z2,z4,z85,z5,z6]),(0,[z0,z1,z86,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z87,z6]),(0,[z88,z0,z1,z89,z4,z5,z6])]],
   [[(0,[z0,z1,z2,z4,z90,z5,z6]),(0,[z91,z0,z2,z4,z5,z17,z6]),(0,[z0,z1,z4,z5,z17,z6,z33]),(0,[z0,z1,z2,z92,z4,z5,z6])],[],[(0,[z0,z1,z2,z4,z5,z93,z6]),(0,[z94,z1,z2,z4,z16,z5,z6]),(1,[z0,z1,z95,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z96,z6]),(0,[z0,z1,z2,z4,z5,z97,z6]),(0,[z0,z1,z4,z19,z5,z6,z33]),(0,[z0,z1,z15,z4,z19,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z98])],[(0,[z0,z1,z2,z99,z4,z5,z6]),(0,[z0,z1,z2,z100,z4,z5,z6]),(0,[z0,z1,z15,z4,z5,z28,z6]),(0,[z0,z1,z2,z4,z5,z101,z6]),(0,[z0,z1,z2,z102,z4,z5,z6])],[(0,[z103,z0,z1,z2,z4,z5,z6]),(0,[z39,z0,z1,z2,z5,z6,z58]),(1,[z0,z1,z104,z4,z5,z6]),(0,[z105,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z106,z4,z5,z6]),(0,[z0,z1,z2,z102,z107,z5,z6])],[(0,[z0,z1,z2,z5,z108,z6,z58])],[(0,[z0,z1,z2,z4,z109,z5,z6]),(0,[z110,z0,z1,z2,z4,z5,z6]),(0,[z111,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z17,z6]),(0,[z0,z1,z2,z4,z5,z112,z6])],[(0,[z0,z1,z2,z4,z5,z113,z56]),(0,[z0,z1,z114,z2,z4,z5,z6]),(0,[z0,z1,z2,z115,z4,z5,z6])]],
   [[(0,[z0,z116,z42,z2,z4,z5,z6]),(1,[z0,z42,z2,z4,z5,z28])],[(0,[z0,z1,z2,z4,z5,z117,z6]),(0,[z118,z0,z1,z2,z4,z5,z6]),(1,[z0,z1,z4,z5,z119,z6]),(0,[z0,z1,z15,z4,z5,z56,z6]),(0,[z120,z0,z1,z2,z4,z5,z6])],[],[(0,[z121,z0,z1,z2,z4,z5,z6]),(1,[z0,z1,z122,z4,z5,z6]),(1,[z18,z0,z38,z4,z5,z6]),(0,[z0,z42,z1,z15,z4,z5,z6]),(0,[z123,z0,z1,z2,z4,z5,z6]),(0,[z124,z0,z1,z2,z4,z5,z6])],[(0,[z14,z0,z2,z4,z19,z5,z6]),(0,[z125,z0,z1,z15,z4,z5,z6]),(0,[z0,z1,z2,z61,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z126,z6]),(0,[z0,z1,z2,z4,z127,z5,z6])],[(0,[z128,z0,z2,z4,z5,z17,z6]),(0,[z50,z0,z1,z2,z4,z5,z51]),(0,[z0,z1,z15,z2,z4,z5,z6])],[(0,[z0,z1,z2,z129,z4,z5,z6]),(0,[z0,z1,z2,z130,z4,z5,z6]),(0,[z0,z1,z2,z4,z131,z5,z6]),(0,[z0,z1,z2,z4,z132,z5,z6]),(0,[z0,z1,z15,z4,z26,z5,z6]),(0,[z0,z133,z1,z2,z4,z5,z6]),(0,[z0,z1,z74,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z134,z6]),(0,[z0,z1,z2,z4,z5,z135,z6]),(0,[z0,z1,z2,z4,z136,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z137]),(1,[z0,z1,z138,z4,z5,z6]),(0,[z139,z0,z1,z2,z4,z35,z6])]],
   [[(0,[z14,z0,z1,z2,z4,z29,z6]),(0,[z14,z0,z42,z2,z4,z5,z6]),(0,[z24,z1,z2,z4,z5,z25,z6]),(0,[z0,z1,z2,z8,z5,z25,z6]),(0,[z91,z0,z1,z104,z4,z5,z6]),(0,[z0,z1,z4,z5,z6,z33,z140]),(0,[z0,z1,z2,z4,z5,z141,z6])],[(0,[z0,z1,z2,z142,z4,z5,z6]),(0,[z143,z0,z1,z2,z4,z5,z6]),(0,[z0,z144,z1,z2,z4,z5,z6]),(0,[z145,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z146]),(0,[z0,z1,z2,z147,z4,z5,z6])],[(1,[z148,z1,z2,z4,z5,z57]),(1,[z0,z1,z149,z4,z5,z6]),(0,[z150,z0,z1,z2,z4,z5,z6]),(0,[z88,z0,z74,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z151])],[(0,[z152,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z7,z4,z5,z6,z33]),(0,[z0,z1,z2,z4,z5,z6,z153]),(0,[z0,z1,z2,z4,z5,z51,z58]),(0,[z0,z1,z15,z102,z4,z5,z6]),(0,[z154,z0,z1,z2,z4,z5,z6]),(0,[z0,z2,z4,z155,z5,z156,z6])],[(0,[z0,z1,z2,z4,z5,z157,z6]),(0,[z0,z1,z2,z4,z5,z158,z6]),(0,[z0,z1,z2,z4,z5,z159,z6])],[(0,[z0,z1,z2,z4,z5,z160,z6])],[(0,[z161,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z15,z4,z5,z17,z6]),(0,[z0,z1,z162,z31,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z163,z6]),(0,[z1,z2,z4,z26,z5,z79,z6]),(0,[z164,z0,z1,z2,z4,z5,z6]),(1,[z0,z165,z2,z4,z5,z6]),(0,[z139,z0,z1,z166,z4,z5,z6])],[(0,[z94,z0,z1,z2,z4,z5,z6]),(0,[z148,z0,z1,z2,z4,z5,z25]),(0,[z0,z1,z15,z115,z4,z5,z6]),(0,[z167,z1,z2,z4,z26,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z168]),(1,[z0,z1,z4,z5,z6,z21]),(1,[z0,z1,z2,z4,z35,z169])]],
   [[(0,[z0,z1,z2,z4,z5,z6,z170]),(0,[z0,z2,z115,z4,z76,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z171]),(0,[z0,z1,z2,z102,z4,z5,z20])],[(0,[z0,z1,z2,z4,z5,z6,z172]),(0,[z0,z1,z2,z173,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z25,z6]),(0,[z0,z116,z2,z115,z4,z5,z6]),(0,[z0,z1,z174,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z175,z5,z6])],[(0,[z0,z1,z2,z4,z176,z5,z6]),(0,[z0,z1,z2,z4,z177,z5,z6]),(0,[z75,z0,z1,z173,z4,z5,z6]),(0,[z178,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z179,z2,z4,z5,z6]),(1,[z0,z180,z2,z4,z5,z6])],[(0,[z14,z128,z0,z2,z4,z5,z6]),(0,[z0,z72,z1,z2,z4,z17,z6]),(1,[z0,z1,z181,z4,z5,z6])],[(0,[z182,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z5,z6]),(0,[z183,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z184,z4,z5,z6,z33]),(0,[z185,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z108,z6])],[(0,[z0,z0,z1,z2,z4,z5,z6]),(0,[z186,z0,z1,z2,z4,z5,z6]),(0,[z39,z0,z1,z2,z187,z5,z6]),(0,[z0,z1,z188,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z189,z5,z6]),(0,[z0,z1,z2,z4,z155,z5,z6]),(0,[z0,z1,z2,z4,z5,z190,z6])],[(0,[z0,z191,z1,z15,z4,z5,z6]),(0,[z24,z94,z1,z2,z4,z5,z6]),(0,[z91,z0,z1,z149,z4,z5,z6]),(0,[z0,z1,z15,z4,z132,z5,z6])],[(0,[z0,z1,z2,z4,z192,z5,z6]),(0,[z0,z193,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z35,z5,z194])]],
   [[(0,[z195,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z196,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z33]),(0,[z0,z1,z197,z15,z4,z5,z6]),(0,[z198,z0,z1,z15,z4,z5,z6]),(0,[z139,z0,z1,z2,z4,z5,z194])],[(0,[z14,z1,z69,z2,z4,z5,z6]),(0,[z14,z0,z2,z115,z4,z5,z6]),(0,[z0,z1,z2,z187,z4,z5,z6]),(0,[z0,z1,z2,z4,z199,z5,z6]),(0,[z0,z1,z38,z4,z5,z6,z33]),(0,[z0,z200,z1,z2,z4,z5,z6])],[(1,[z0,z1,z4,z5,z6,z201]),(0,[z128,z0,z1,z15,z4,z5,z6]),(0,[z0,z1,z2,z4,z202,z5,z6]),(0,[z0,z1,z138,z2,z4,z5,z6])],[(0,[z44,z125,z0,z1,z4,z5,z6]),(0,[z203,z0,z1,z4,z5,z6,z33]),(0,[z203,z0,z1,z2,z5,z108,z6]),(0,[z204,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z169,z6])],[(0,[z0,z205,z7,z2,z4,z5,z6]),(0,[z0,z1,z15,z4,z5,z47,z6]),(0,[z0,z206,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z207,z4,z5,z6]),(0,[z0,z208,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z209,z5,z6]),(0,[z210,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z211,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z212]),(0,[z0,z1,z2,z107,z5,z6,z58])],[(0,[z0,z1,z2,z4,z5,z213,z6]),(0,[z0,z42,z2,z4,z5,z28,z6]),(0,[z0,z1,z2,z102,z5,z108,z6]),(0,[z0,z1,z89,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z214,z5,z6]),(0,[z0,z215,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z216,z6])]],
   [[(0,[z0,z217,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z218,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z51])],[(0,[z0,z1,z2,z4,z5,z219,z6]),(0,[z0,z1,z15,z173,z4,z5,z6]),(0,[z220,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z15,z4,z5,z25,z6]),(0,[z221,z0,z1,z2,z4,z5,z6]),(0,[z203,z222,z1,z2,z4,z5,z6])],[(0,[z223,z0,z1,z2,z4,z5,z6]),(0,[z39,z0,z1,z2,z102,z5,z6]),(0,[z0,z224,z1,z2,z4,z5,z6]),(0,[z0,z1,z225,z2,z4,z5,z6])],[(0,[z68,z0,z42,z2,z4,z5,z6]),(1,[z0,z2,z4,z5,z63,z6]),(0,[z0,z1,z2,z226,z4,z5,z6]),(0,[z0,z30,z72,z2,z4,z5,z6]),(0,[z0,z227,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z228,z6]),(0,[z0,z1,z2,z4,z5,z6,z229]),(1,[z0,z230,z2,z4,z5,z6])],[(0,[z0,z1,z231,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z232,z6]),(0,[z0,z1,z2,z4,z5,z233,z6]),(0,[z0,z2,z4,z5,z17,z6,z51]),(0,[z0,z1,z180,z2,z4,z5,z6]),(0,[z0,z1,z15,z4,z5,z108,z6]),(0,[z0,z1,z2,z4,z5,z6,z234])],[(0,[z0,z235,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z66,z5,z6]),(0,[z0,z116,z1,z15,z4,z5,z6]),(0,[z50,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z15,z4,z189,z5,z6]),(0,[z0,z1,z15,z4,z155,z5,z6])],[(0,[z39,z0,z1,z2,z4,z5,z6]),(0,[z236,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z73]),(0,[z0,z1,z2,z4,z5,z6,z237])],[(1,[z68,z191,z2,z4,z5,z6]),(0,[z238,z0,z1,z2,z4,z5,z6]),(0,[z239,z0,z1,z2,z4,z5,z6]),(0,[z240,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z241,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z242,z6]),(0,[z0,z1,z2,z4,z243,z5,z6])]],
   [[(0,[z244,z0,z1,z2,z4,z5,z6]),(0,[z125,z245,z0,z1,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z246,z6]),(0,[z247,z0,z1,z2,z4,z5,z6])],[(0,[z248,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z249,z6]),(0,[z0,z72,z1,z2,z4,z5,z6])],[(0,[z0,z1,z15,z4,z202,z5,z6]),(0,[z0,z1,z2,z4,z5,z250,z6])],[(0,[z0,z1,z2,z4,z251,z5,z6]),(0,[z0,z1,z2,z252,z4,z5,z6]),(0,[z24,z1,z2,z4,z5,z56,z6]),(0,[z50,z0,z1,z100,z4,z5,z6]),(0,[z253,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z35,z5,z6])],[(0,[z0,z1,z2,z4,z5,z6,z254]),(0,[z0,z1,z2,z255,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z256,z6]),(0,[z0,z1,z181,z2,z4,z5,z6]),(0,[z139,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z194])],[(0,[z125,z75,z1,z2,z4,z5,z6]),(0,[z125,z0,z1,z31,z4,z5,z6]),(0,[z183,z0,z1,z2,z4,z5,z56]),(0,[z257,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z258]),(0,[z259,z0,z1,z2,z4,z5,z6])],[(1,[z81,z0,z2,z4,z5,z6]),(0,[z148,z0,z1,z260,z4,z5,z6]),(0,[z261,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z5,z20,z6,z58])],[(0,[z1,z7,z2,z4,z5,z56,z6]),(0,[z0,z1,z2,z4,z5,z28,z58]),(0,[z0,z1,z2,z262,z4,z5,z6])]],
   [[(0,[z0,z1,z263,z2,z4,z5,z6]),(1,[z178,z0,z1,z2,z5,z6]),(0,[z148,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z4,z132,z26,z5,z6]),(0,[z203,z0,z1,z15,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z264,z6]),(0,[z23,z0,z1,z2,z4,z16,z6]),(0,[z0,z42,z2,z4,z5,z17,z6]),(0,[z0,z1,z2,z4,z5,z265,z6]),(1,[z0,z1,z174,z4,z5,z6]),(0,[z0,z1,z2,z4,z266,z5,z6]),(0,[z164,z0,z1,z4,z5,z6,z33]),(0,[z0,z1,z4,z266,z5,z6,z33]),(0,[z0,z1,z2,z4,z267,z5,z6])],[(0,[z94,z0,z1,z4,z5,z6,z33]),(0,[z0,z1,z2,z268,z4,z5,z6]),(0,[z269,z0,z1,z2,z4,z5,z6]),(0,[z270,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z35,z169,z6])],[(0,[z68,z0,z1,z4,z5,z6,z33]),(1,[z0,z2,z4,z271,z5,z6])],[(1,[z183,z0,z1,z2,z4,z5]),(1,[z24,z1,z2,z4,z5,z25]),(0,[z245,z0,z1,z4,z132,z5,z6])],[(0,[z0,z1,z15,z4,z66,z5,z6]),(0,[z40,z1,z2,z4,z5,z56,z6]),(0,[z0,z1,z2,z272,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z273,z6]),(0,[z0,z1,z15,z4,z5,z6,z57]),(0,[z274,z0,z1,z2,z4,z5,z6]),(0,[z275,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z276,z4,z5,z6])],[(0,[z44,z0,z1,z32,z4,z5,z6]),(0,[z0,z1,z277,z2,z4,z5,z6])],[(0,[z0,z2,z4,z5,z63,z56,z6]),(0,[z0,z2,z4,z5,z25,z6,z278]),(0,[z0,z72,z1,z2,z4,z19,z6]),(1,[z44,z0,z1,z4,z52,z6]),(0,[z44,z0,z1,z4,z5,z6,z33]),(0,[z279,z0,z1,z2,z4,z5,z6])]],
   [[(0,[z0,z280,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z281,z4,z5,z6])],[(0,[z282,z0,z1,z2,z4,z5,z6]),(0,[z283,z0,z1,z2,z4,z5,z6]),(0,[z88,z0,z230,z2,z4,z5,z6])],[(0,[z139,z0,z284,z2,z4,z5,z6])],[(0,[z285,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z286,z5,z6]),(0,[z44,z0,z1,z2,z4,z52,z6]),(0,[z0,z1,z15,z4,z35,z5,z6])],[(1,[z287,z0,z1,z4,z5,z6]),(0,[z0,z1,z2,z288,z4,z5,z6]),(0,[z0,z289,z1,z2,z4,z5,z6])],[(1,[z40,z1,z2,z187,z5,z6]),(0,[z0,z1,z290,z2,z4,z5,z6]),(0,[z291,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z31,z4,z132,z5,z6]),(0,[z292,z0,z1,z2,z4,z5,z6]),(0,[z0,z293,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z294,z4,z5,z6])],[(0,[z0,z1,z2,z4,z295,z5,z6]),(0,[z0,z1,z2,z296,z4,z5,z6]),(0,[z0,z1,z297,z2,z4,z5,z6]),(0,[z0,z1,z2,z298,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z299,z6]),(0,[z0,z45,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z102,z4,z5,z58])]],
   [[(0,[z0,z1,z2,z4,z5,z6,z6]),(0,[z148,z1,z2,z4,z5,z6,z57]),(0,[z300,z0,z1,z2,z4,z5,z6]),(0,[z18,z0,z1,z184,z4,z5,z6]),(0,[z301,z0,z1,z4,z5,z6,z33])],[(0,[z0,z1,z2,z4,z302,z5,z6]),(1,[z0,z1,z260,z4,z5,z6]),(0,[z0,z1,z303,z2,z4,z5,z6])],[(0,[z304,z0,z1,z2,z4,z5,z6]),(0,[z148,z24,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z5,z25,z6,z305]),(0,[z0,z30,z1,z184,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z306])],[(0,[z0,z1,z2,z4,z16,z5,z6]),(0,[z307,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z308])],[(0,[z0,z1,z2,z309,z4,z5,z6]),(0,[z75,z0,z1,z7,z4,z5,z6]),(0,[z310,z0,z1,z2,z4,z5,z6]),(0,[z0,z311,z1,z2,z4,z5,z6]),(0,[z139,z0,z1,z2,z4,z6,z194])],[(0,[z0,z1,z2,z4,z271,z5,z6]),(0,[z0,z30,z184,z2,z4,z5,z6]),(1,[z0,z1,z2,z4,z5,z306]),(0,[z0,z312,z1,z2,z4,z5,z6]),(0,[z0,z1,z313,z2,z4,z5,z6])],[(0,[z314,z0,z1,z2,z4,z5,z6]),(0,[z50,z0,z1,z2,z315,z5,z6]),(0,[z0,z1,z2,z4,z5,z316,z6]),(0,[z0,z1,z2,z317,z4,z5,z6])],[(0,[z125,z0,z1,z4,z26,z5,z6]),(0,[z245,z75,z0,z1,z4,z5,z6]),(1,[z0,z205,z2,z4,z5,z6]),(0,[z318,z0,z1,z2,z4,z5,z6]),(0,[z94,z0,z1,z15,z4,z5,z6]),(0,[z0,z319,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z107,z4,z5,z6]),(0,[z0,z1,z2,z107,z4,z108,z6])]],
   [[(0,[z68,z0,z1,z15,z4,z5,z6]),(0,[z40,z0,z1,z2,z187,z5,z6]),(0,[z320,z0,z1,z2,z4,z5,z6]),(0,[z321,z0,z1,z2,z4,z5,z6]),(0,[z50,z0,z1,z4,z5,z6,z33]),(0,[z0,z1,z2,z322,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z323,z6])],[(0,[z39,z0,z1,z4,z5,z6,z33]),(0,[z0,z1,z162,z38,z4,z5,z6]),(0,[z0,z1,z2,z324,z4,z5,z6]),(0,[z0,z1,z2,z4,z325,z5,z6]),(0,[z326,z0,z1,z2,z4,z5,z6]),(0,[z50,z0,z1,z2,z4,z5,z28])],[(0,[z0,z327,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z328,z6]),(0,[z329,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z330,z4,z5,z6]),(0,[z0,z1,z331,z2,z4,z5,z6]),(0,[z0,z1,z4,z26,z5,z6,z33])],[(0,[z332,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z4,z5,z28,z6,z137]),(0,[z0,z1,z2,z4,z5,z333,z6]),(1,[z88,z0,z1,z2,z5,z58])],[(0,[z68,z0,z2,z38,z4,z5,z6]),(0,[z75,z0,z1,z184,z4,z5,z6]),(0,[z23,z1,z2,z4,z5,z56,z6]),(0,[z0,z184,z2,z38,z4,z5,z6]),(0,[z0,z2,z115,z4,z5,z17,z6]),(0,[z0,z1,z334,z2,z4,z5,z6]),(0,[z44,z0,z1,z15,z4,z5,z6]),(0,[z0,z1,z102,z4,z5,z6,z33]),(0,[z0,z1,z2,z4,z5,z335,z6]),(0,[z0,z1,z2,z4,z5,z6,z336])],[(0,[z0,z1,z2,z4,z5,z337,z6]),(0,[z203,z40,z0,z1,z2,z5,z6]),(1,[z23,z1,z2,z4,z56,z6]),(0,[z23,z0,z1,z2,z4,z56,z6]),(1,[z0,z1,z2,z5,z6,z305])],[(0,[z338,z0,z1,z2,z4,z5,z6]),(0,[z339,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z15,z294,z4,z5,z6])],[(0,[z1,z7,z2,z173,z4,z5,z6]),(0,[z24,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z340,z5,z6]),(0,[z91,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z341,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z342])]],
   [[(0,[z14,z0,z191,z2,z4,z5,z6]),(1,[z0,z1,z2,z4,z219,z6]),(0,[z125,z94,z1,z2,z4,z5,z6]),(0,[z0,z1,z260,z2,z4,z5,z6]),(0,[z18,z0,z1,z4,z5,z6,z33]),(0,[z0,z1,z2,z4,z5,z343,z6]),(1,[z0,z1,z2,z107,z155,z6]),(0,[z0,z1,z2,z4,z344,z5,z6]),(0,[z0,z1,z4,z5,z169,z6,z345])],[(0,[z346,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z347]),(0,[z0,z1,z173,z4,z5,z6,z33]),(0,[z91,z0,z1,z2,z4,z5,z306]),(0,[z245,z0,z1,z162,z4,z5,z6]),(0,[z348,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z349,z2,z4,z5,z6]),(1,[z0,z284,z2,z4,z5,z6]),(0,[z0,z1,z2,z350,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z6,z351]),(0,[z352,z0,z1,z2,z4,z5,z6]),(0,[z353,z0,z1,z2,z4,z5,z6]),(0,[z0,z30,z1,z4,z5,z6,z33]),(0,[z0,z1,z2,z4,z5,z6,z354]),(0,[z355,z0,z1,z2,z4,z5,z6])],[(0,[z68,z191,z1,z2,z4,z5,z6]),(0,[z0,z1,z15,z7,z4,z5,z6]),(0,[z0,z1,z2,z356,z4,z5,z6]),(0,[z0,z1,z15,z4,z16,z5,z6]),(0,[z0,z1,z4,z5,z108,z6,z33]),(0,[z0,z1,z2,z4,z5,z357,z6]),(0,[z0,z1,z2,z107,z4,z155,z6])],[(0,[z0,z1,z2,z4,z5,z6,z358]),(0,[z359,z0,z1,z2,z4,z5,z6]),(0,[z360,z0,z1,z2,z4,z5,z6]),(0,[z361,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z362,z5,z6]),(0,[z0,z1,z363,z2,z4,z5,z6])],[(0,[z0,z1,z1,z2,z4,z5,z6]),(0,[z0,z1,z364,z2,z4,z5,z6]),(0,[z40,z0,z1,z2,z102,z5,z6]),(0,[z0,z1,z187,z4,z5,z6,z33]),(0,[z178,z0,z1,z2,z5,z56,z6]),(0,[z0,z1,z2,z4,z5,z6,z365]),(0,[z0,z1,z2,z4,z366,z5,z6])],[(0,[z367,z0,z1,z2,z4,z5,z6])],[(0,[z368,z0,z1,z2,z4,z5,z6])]],
   [[(0,[z0,z1,z369,z2,z4,z5,z6]),(0,[z370,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z371,z5,z6]),(0,[z372,z0,z1,z2,z4,z5,z6]),(0,[z373,z0,z1,z2,z4,z5,z6]),(0,[z374,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z375,z2,z4,z5,z6])],[(0,[z376,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z377,z4,z5,z6]),(0,[z0,z1,z2,z4,z378,z5,z6]),(0,[z40,z0,z1,z2,z4,z5,z6]),(0,[z379,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z380,z5,z6]),(1,[z0,z1,z15,z4,z5,z47])],[(0,[z39,z0,z1,z2,z66,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z381]),(0,[z0,z1,z2,z4,z5,z382,z6]),(0,[z0,z1,z2,z4,z383,z5,z6]),(0,[z44,z0,z1,z4,z5,z52,z6]),(1,[z0,z1,z4,z5,z6,z345])],[(1,[z14,z69,z2,z4,z5,z6]),(0,[z0,z1,z4,z5,z25,z6,z201]),(0,[z0,z1,z15,z184,z4,z5,z6])],[(0,[z75,z0,z1,z4,z5,z6,z33])],[(1,[z0,z1,z384,z4,z5,z6]),(0,[z40,z1,z2,z187,z4,z5,z6]),(0,[z385,z0,z1,z2,z4,z5,z6]),(0,[z50,z0,z1,z2,z106,z5,z6]),(0,[z44,z0,z180,z2,z4,z5,z6]),(0,[z0,z1,z2,z386,z4,z5,z6])],[(0,[z387,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z388]),(0,[z0,z1,z2,z76,z5,z6,z58]),(0,[z0,z1,z2,z389,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z390]),(0,[z0,z1,z2,z4,z391,z5,z6])],[(0,[z0,z1,z2,z392,z4,z5,z6]),(0,[z0,z165,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z393])]],
   [[(0,[z0,z1,z394,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z395,z6]),(0,[z0,z1,z396,z15,z4,z5,z6])],[(0,[z397,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z398]),(0,[z0,z1,z2,z4,z5,z399,z6]),(0,[z0,z1,z400,z2,z4,z5,z6]),(0,[z0,z1,z401,z2,z4,z5,z6]),(0,[z0,z1,z2,z402,z4,z5,z6]),(0,[z0,z1,z2,z4,z403,z5,z6])],[(0,[z404,z0,z1,z2,z4,z5,z6]),(0,[z68,z0,z2,z4,z19,z5,z6]),(0,[z0,z1,z2,z4,z405,z5,z6]),(0,[z406,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z4,z5,z6,z33,z77])],[(0,[z40,z94,z1,z2,z4,z5,z6]),(0,[z91,z0,z1,z2,z76,z5,z6]),(1,[z0,z1,z407,z4,z5,z6]),(0,[z0,z1,z284,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z408,z6]),(0,[z0,z1,z2,z4,z5,z6,z409]),(0,[z0,z1,z12,z15,z4,z5,z6])],[(0,[z125,z1,z2,z4,z5,z56,z6]),(0,[z18,z0,z1,z15,z4,z5,z6]),(0,[z0,z72,z2,z38,z4,z5,z6])],[(0,[z287,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z410,z6]),(0,[z245,z0,z1,z2,z4,z5,z6])],[(0,[z411,z0,z1,z2,z4,z5,z6]),(0,[z0,z30,z1,z15,z4,z5,z6]),(0,[z0,z1,z412,z2,z4,z5,z6]),(0,[z0,z1,z4,z5,z6,z229,z33])]],
   [[(0,[z125,z0,z1,z38,z4,z5,z6]),(0,[z0,z1,z2,z4,z19,z16,z6]),(1,[z50,z0,z2,z4,z5,z51]),(0,[z0,z1,z2,z4,z5,z413,z6]),(0,[z414,z0,z1,z2,z4,z5,z6]),(1,[z0,z1,z166,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z415])],[(1,[z385,z0,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z416,z6]),(0,[z0,z1,z2,z95,z4,z5,z6]),(0,[z18,z0,z2,z38,z4,z5,z6]),(0,[z91,z0,z1,z2,z115,z5,z6]),(0,[z0,z1,z417,z2,z4,z5,z6])],[(0,[z418,z0,z1,z2,z4,z5,z6]),(0,[z81,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z419,z5,z6]),(0,[z0,z1,z162,z2,z4,z5,z6]),(0,[z0,z1,z15,z32,z4,z5,z6]),(0,[z420,z0,z1,z2,z4,z5,z6])],[(0,[z14,z0,z30,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z421,z5,z6]),(1,[z0,z319,z2,z4,z5,z6]),(0,[z44,z18,z0,z1,z4,z5,z6]),(0,[z0,z1,z2,z104,z4,z5,z6]),(0,[z0,z1,z162,z4,z26,z5,z6]),(0,[z0,z1,z15,z4,z5,z6,z33]),(0,[z422,z0,z1,z2,z4,z5,z6])],[(0,[z0,z1,z15,z187,z4,z5,z6]),(0,[z139,z279,z1,z2,z4,z5,z6])],[(0,[z0,z1,z423,z2,z4,z5,z6]),(1,[z0,z1,z4,z5,z424,z6]),(0,[z0,z1,z2,z4,z425,z5,z6]),(0,[z0,z1,z2,z426,z4,z5,z6])],[(0,[z0,z1,z2,z427,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z428]),(0,[z429,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z430]),(0,[z431,z0,z1,z2,z4,z5,z6]),(0,[z46,z0,z1,z2,z4,z5,z33]),(0,[z0,z1,z15,z4,z5,z169,z6]),(0,[z0,z1,z2,z4,z5,z6,z432])],[(0,[z433,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z434,z5,z6]),(0,[z0,z1,z2,z435,z4,z5,z6]),(1,[z46,z0,z1,z4,z5,z33]),(1,[z0,z2,z4,z5,z156,z6])]],
   [[(0,[z23,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z119,z6])],[(0,[z75,z0,z1,z15,z4,z5,z6]),(0,[z167,z0,z1,z2,z4,z5,z6])],[(0,[z0,z191,z1,z384,z4,z5,z6]),(0,[z40,z0,z1,z2,z5,z6,z58]),(0,[z0,z1,z2,z4,z56,z17,z6]),(0,[z24,z0,z1,z4,z5,z6,z33]),(1,[z0,z2,z4,z5,z6,z278]),(0,[z436,z0,z1,z2,z4,z5,z6]),(1,[z0,z1,z4,z437,z5,z6]),(0,[z88,z0,z1,z2,z5,z6,z58]),(1,[z139,z0,z1,z2,z4,z194])],[(0,[z0,z1,z2,z4,z438,z5,z6]),(0,[z0,z1,z2,z4,z439,z5,z6]),(0,[z0,z1,z15,z4,z5,z6,z51])],[(0,[z0,z1,z2,z4,z5,z440,z6]),(0,[z0,z1,z2,z4,z5,z441,z6]),(0,[z0,z1,z2,z442,z4,z5,z6])],[(0,[z443,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z4,z5,z6,z57,z33]),(0,[z0,z1,z2,z4,z5,z6,z305]),(0,[z0,z1,z2,z444,z4,z5,z6]),(0,[z0,z116,z2,z4,z5,z6,z51])],[(0,[z1,z2,z187,z4,z66,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z445])],[(0,[z68,z0,z2,z115,z4,z5,z6]),(0,[z0,z1,z446,z2,z4,z5,z6]),(1,[z133,z1,z2,z4,z5,z6])]],
   [[(1,[z75,z1,z7,z4,z5,z6])],[(0,[z0,z1,z447,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z448,z5,z6])],[(0,[z0,z1,z2,z4,z5,z449,z6]),(0,[z23,z94,z1,z2,z4,z5,z6]),(1,[z91,z0,z2,z76,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z450]),(0,[z451,z0,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z452,z4,z5,z6]),(0,[z0,z72,z2,z4,z19,z5,z6]),(0,[z50,z0,z42,z2,z4,z5,z6]),(0,[z245,z0,z1,z2,z132,z5,z6]),(0,[z0,z453,z1,z2,z4,z5,z6]),(0,[z373,z0,z1,z4,z5,z6,z33])],[(0,[z14,z0,z1,z2,z4,z219,z6]),(0,[z0,z1,z69,z2,z4,z5,z6]),(0,[z454,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z149,z2,z4,z5,z6]),(0,[z0,z1,z32,z2,z4,z26,z6])],[(0,[z14,z0,z2,z4,z5,z6,z51]),(1,[z245,z0,z1,z132,z5,z6]),(0,[z0,z455,z1,z2,z4,z5,z6])],[(0,[z456,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z52,z6]),(0,[z0,z1,z2,z4,z5,z6,z21]),(0,[z0,z1,z375,z4,z5,z169,z6])],[(0,[z0,z2,z4,z271,z66,z5,z6]),(1,[z0,z1,z2,z4,z5,z113]),(0,[z0,z1,z2,z4,z457,z5,z6]),(0,[z0,z1,z15,z4,z5,z6,z194])]],
   [[(0,[z0,z1,z2,z4,z458,z5,z6]),(0,[z0,z1,z15,z15,z4,z5,z6])],[(0,[z459,z0,z1,z2,z4,z5,z6]),(0,[z0,z460,z1,z2,z4,z5,z6]),(0,[z461,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z156,z6])],[(0,[z0,z462,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z463,z5,z6]),(0,[z464,z0,z1,z2,z4,z5,z6]),(1,[z279,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z19,z56,z6]),(0,[z0,z1,z2,z4,z5,z6,z278]),(0,[z0,z1,z4,z5,z20,z6,z33]),(0,[z145,z0,z1,z15,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z58])],[(0,[z125,z1,z2,z173,z4,z5,z6]),(0,[z0,z1,z115,z4,z5,z6,z33]),(0,[z0,z1,z2,z4,z5,z465,z6]),(0,[z0,z1,z2,z4,z5,z79,z6]),(0,[z0,z1,z4,z5,z6,z33,z33]),(0,[z0,z1,z2,z4,z466,z5,z6])],[(1,[z0,z1,z2,z4,z5,z6]),(0,[z1,z2,z4,z66,z5,z56,z6]),(0,[z44,z0,z30,z1,z4,z5,z6]),(0,[z91,z0,z72,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z467,z6]),(0,[z0,z1,z32,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z468,z5,z6])],[(0,[z0,z1,z32,z4,z26,z5,z6]),(0,[z221,z0,z1,z4,z5,z6,z33]),(0,[z0,z1,z2,z4,z5,z6,z469])]],
   [[(0,[z0,z1,z2,z4,z5,z470,z6]),(0,[z0,z1,z4,z5,z6,z6,z33]),(0,[z139,z0,z1,z350,z4,z5,z6])],[(0,[z125,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z201]),(0,[z128,z0,z1,z2,z4,z17,z6]),(0,[z245,z0,z1,z4,z5,z6,z33])],[(0,[z0,z1,z2,z4,z5,z6,z471]),(0,[z472,z0,z1,z4,z5,z56,z6])],[(0,[z473,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z474,z6]),(0,[z0,z475,z1,z2,z4,z5,z6]),(0,[z476,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z477]),(0,[z478,z0,z1,z2,z4,z5,z6])],[(0,[z0,z1,z479,z2,z4,z5,z6]),(0,[z0,z1,z2,z480,z4,z5,z6]),(1,[z0,z1,z100,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z20,z51]),(0,[z139,z0,z311,z2,z4,z5,z6])],[(0,[z39,z0,z1,z2,z155,z5,z6]),(0,[z0,z1,z2,z4,z481,z5,z6]),(0,[z94,z0,z1,z2,z4,z16,z6]),(0,[z0,z482,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z483])],[(0,[z0,z1,z2,z4,z5,z484,z6]),(0,[z472,z0,z1,z2,z4,z5,z6]),(0,[z485,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z486,z4,z5,z6])],[(0,[z0,z1,z487,z2,z4,z5,z6]),(0,[z0,z72,z1,z4,z5,z6,z33]),(0,[z182,z0,z1,z15,z4,z5,z6])]],
   [[(0,[z0,z1,z2,z488,z4,z5,z6]),(0,[z0,z1,z2,z4,z489,z5,z6]),(0,[z0,z1,z2,z4,z5,z490,z6]),(0,[z0,z72,z2,z115,z4,z5,z6]),(0,[z491,z0,z1,z2,z4,z5,z6]),(0,[z492,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z493,z6])],[(0,[z494,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z495,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z496,z5,z6])],[(0,[z497,z0,z1,z2,z4,z5,z6]),(0,[z0,z498,z1,z2,z4,z5,z6]),(0,[z0,z1,z31,z4,z5,z6,z33]),(0,[z139,z0,z1,z4,z5,z6,z33]),(0,[z0,z1,z2,z4,z499,z5,z6]),(0,[z500,z0,z1,z2,z4,z5,z6])],[(1,[z167,z1,z2,z4,z5,z6]),(0,[z0,z1,z15,z4,z5,z6,z6]),(0,[z0,z1,z407,z4,z5,z20,z6])],[(0,[z125,z0,z1,z7,z4,z5,z6]),(0,[z0,z1,z2,z4,z501,z5,z6]),(1,[z0,z1,z317,z4,z5,z6]),(0,[z502,z0,z1,z2,z4,z5,z6])],[(1,[z0,z30,z184,z4,z5,z6]),(0,[z0,z30,z2,z4,z5,z17,z6]),(0,[z0,z1,z4,z132,z5,z6,z33])],[(0,[z14,z0,z69,z2,z4,z5,z6]),(0,[z287,z0,z1,z4,z66,z5,z6]),(0,[z148,z0,z1,z4,z5,z6,z33]),(0,[z0,z1,z2,z4,z5,z503,z6]),(0,[z504,z0,z1,z2,z4,z5,z6]),(0,[z46,z0,z1,z2,z4,z5,z6])],[(0,[z505,z0,z1,z2,z4,z5,z6]),(1,[z0,z1,z2,z102,z5,z20])]],
   [[(0,[z68,z0,z2,z4,z5,z6,z51]),(1,[z0,z1,z4,z5,z6,z137]),(0,[z0,z1,z322,z4,z5,z6,z33]),(0,[z0,z1,z2,z4,z5,z506,z6]),(0,[z88,z0,z1,z2,z102,z5,z6])],[(1,[z0,z1,z2,z4,z29,z6]),(0,[z0,z1,z2,z4,z507,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z508]),(0,[z0,z1,z4,z199,z66,z5,z6]),(0,[z0,z1,z4,z66,z5,z6,z33]),(0,[z509,z0,z1,z2,z4,z5,z6]),(0,[z139,z148,z0,z1,z2,z4,z5]),(0,[z0,z1,z2,z31,z4,z5,z6]),(0,[z0,z1,z4,z5,z6,z33,z254]),(0,[z0,z1,z4,z5,z6,z33,z194]),(0,[z0,z1,z2,z4,z5,z510,z6]),(0,[z0,z511,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z512,z6]),(0,[z0,z1,z15,z107,z4,z5,z6])],[(0,[z0,z191,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z513,z5,z6]),(0,[z0,z1,z2,z4,z514,z5,z6]),(0,[z0,z1,z2,z4,z515,z5,z6])],[(0,[z0,z1,z4,z5,z56,z6,z33]),(0,[z0,z1,z2,z516,z4,z5,z6]),(0,[z0,z1,z517,z2,z4,z5,z6]),(0,[z518,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z519,z6]),(0,[z0,z1,z2,z4,z520,z5,z6]),(0,[z88,z0,z1,z2,z4,z5,z6])],[(0,[z0,z1,z521,z2,z4,z5,z6]),(0,[z0,z1,z197,z2,z4,z5,z6]),(0,[z0,z1,z2,z522,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z523]),(0,[z198,z0,z1,z2,z4,z5,z6])],[(0,[z524,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z525,z2,z4,z5,z6]),(0,[z526,z0,z1,z2,z4,z5,z6]),(0,[z245,z0,z1,z15,z4,z5,z6]),(1,[z0,z1,z32,z4,z26,z6]),(0,[z0,z1,z4,z5,z6,z527,z33]),(0,[z0,z1,z2,z4,z5,z528,z6])],[(0,[z0,z1,z69,z4,z5,z6,z33]),(0,[z94,z1,z7,z2,z4,z5,z6]),(0,[z529,z0,z1,z2,z4,z5,z6]),(0,[z128,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z4,z5,z28,z6,z33]),(0,[z0,z1,z2,z4,z530,z5,z6]),(0,[z0,z1,z4,z5,z169,z6,z33]),(0,[z0,z1,z15,z4,z5,z335,z6])]],
   [[(1,[z472,z0,z1,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z531]),(0,[z50,z0,z1,z15,z4,z5,z6]),(0,[z532,z0,z1,z2,z4,z5,z6]),(0,[z0,z533,z1,z2,z4,z5,z6]),(0,[z0,z1,z15,z2,z4,z5,z47]),(0,[z0,z1,z2,z4,z5,z6,z534])],[(0,[z39,z0,z1,z15,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z535,z6]),(0,[z0,z1,z2,z4,z536,z5,z6])],[(0,[z0,z1,z2,z4,z537,z5,z6]),(1,[z0,z1,z2,z5,z538,z6]),(0,[z0,z1,z2,z4,z5,z539,z6]),(0,[z0,z1,z2,z4,z5,z540,z6]),(0,[z0,z1,z166,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z541,z6]),(0,[z542,z0,z1,z2,z4,z5,z6]),(1,[z0,z45,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z169,z6,z194])],[(0,[z0,z543,z1,z2,z4,z5,z6]),(0,[z148,z0,z1,z95,z4,z5,z6]),(0,[z0,z72,z1,z15,z4,z5,z6])],[(0,[z125,z0,z1,z173,z4,z5,z6]),(0,[z544,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z545]),(0,[z139,z0,z1,z2,z243,z5,z6])],[(0,[z0,z1,z2,z4,z546,z5,z6]),(0,[z203,z133,z1,z2,z4,z5,z6])],[(0,[z0,z547,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z548,z4,z5,z6]),(0,[z0,z1,z4,z5,z25,z6,z33]),(1,[z0,z1,z2,z315,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z549]),(0,[z550,z0,z1,z2,z4,z5,z6]),(0,[z551,z0,z1,z2,z4,z5,z6]),(0,[z139,z0,z1,z15,z4,z5,z6]),(0,[z552,z0,z1,z2,z4,z5,z6])]],
   [[(0,[z0,z1,z2,z4,z553,z5,z6]),(0,[z0,z1,z554,z2,z4,z5,z6]),(0,[z555,z0,z1,z2,z4,z5,z6])],[(0,[z0,z1,z556,z2,z4,z5,z6]),(0,[z94,z0,z1,z2,z4,z56,z6]),(0,[z0,z1,z2,z4,z5,z557,z6]),(1,[z0,z1,z4,z5,z6,z33])],[(0,[z191,z1,z69,z2,z4,z5,z6]),(0,[z0,z1,z2,z558,z4,z5,z6]),(1,[z0,z1,z4,z199,z5,z6]),(0,[z0,z1,z122,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z559,z5,z6]),(0,[z0,z116,z1,z2,z4,z5,z6]),(0,[z88,z0,z1,z317,z4,z5,z6])],[(0,[z0,z1,z2,z4,z560,z5,z6]),(0,[z148,z0,z1,z15,z4,z5,z6]),(0,[z0,z42,z1,z2,z4,z5,z51])],[(0,[z125,z0,z1,z4,z5,z6,z33]),(0,[z0,z1,z2,z4,z5,z6,z561]),(0,[z0,z1,z2,z4,z562,z5,z6]),(0,[z0,z1,z2,z563,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z564]),(0,[z0,z1,z2,z4,z5,z565,z6]),(0,[z0,z1,z2,z4,z5,z20,z6])],[(0,[z0,z1,z566,z2,z4,z5,z6]),(0,[z567,z0,z1,z2,z4,z5,z6]),(0,[z568,z0,z1,z2,z4,z5,z6]),(0,[z128,z0,z1,z2,z4,z19,z6]),(0,[z0,z1,z2,z569,z4,z5,z6]),(0,[z0,z1,z2,z4,z570,z5,z6]),(0,[z269,z0,z1,z15,z4,z5,z6])],[(0,[z68,z0,z191,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z4,z5,z6]),(0,[z0,z1,z184,z2,z4,z5,z6]),(0,[z0,z1,z4,z35,z5,z6,z33]),(0,[z0,z1,z2,z107,z155,z5,z6])],[(1,[z125,z1,z173,z4,z5,z6]),(1,[z222,z1,z2,z4,z5,z6]),(0,[z0,z1,z138,z107,z4,z5,z6])]],
   [[(0,[z0,z571,z1,z2,z4,z5,z6]),(0,[z0,z1,z4,z26,z5,z52,z6]),(0,[z0,z1,z107,z4,z437,z5,z6]),(0,[z139,z511,z1,z2,z4,z5,z6])],[(0,[z203,z39,z0,z1,z2,z5,z6]),(1,[z0,z1,z2,z8,z5,z6]),(0,[z572,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z573,z4,z5,z6]),(0,[z88,z0,z1,z2,z4,z5,z20]),(0,[z574,z0,z1,z2,z4,z5,z6])],[(0,[z14,z0,z1,z2,z4,z5,z6]),(0,[z575,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z576,z6]),(0,[z0,z1,z2,z4,z577,z5,z6])],[(0,[z578,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z26,z5,z6])],[(0,[z0,z1,z4,z76,z5,z6,z33]),(0,[z0,z579,z1,z2,z4,z5,z6]),(0,[z0,z1,z4,z5,z424,z17,z6]),(0,[z0,z1,z15,z402,z4,z5,z6])],[(0,[z14,z68,z1,z2,z4,z5,z6]),(0,[z0,z1,z4,z16,z5,z6,z33]),(0,[z91,z0,z1,z4,z5,z6,z33]),(0,[z203,z0,z1,z2,z4,z5,z6]),(0,[z203,z0,z1,z2,z4,z108,z6])],[(0,[z580,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z581,z2,z4,z5,z6]),(0,[z385,z0,z2,z4,z5,z56,z6]),(0,[z0,z1,z2,z4,z5,z582,z6]),(0,[z222,z0,z1,z2,z4,z5,z6]),(0,[z203,z0,z1,z2,z107,z5,z6]),(0,[z0,z1,z2,z102,z5,z20,z6])],[(0,[z583,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z584,z6]),(0,[z585,z0,z1,z2,z4,z5,z6]),(0,[z91,z0,z116,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z586,z5,z6])]],
   [[(0,[z0,z587,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z155,z5,z108,z6]),(0,[z588,z0,z1,z2,z4,z5,z6]),(0,[z589,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z590])],[(0,[z0,z1,z2,z4,z5,z6,z591]),(0,[z592,z0,z1,z2,z4,z5,z6]),(0,[z46,z0,z1,z4,z5,z6,z33])],[(0,[z0,z1,z2,z593,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z6,z594]),(0,[z0,z1,z2,z595,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z596,z6])],[(0,[z0,z1,z2,z597,z4,z5,z6]),(0,[z91,z0,z2,z4,z76,z5,z6]),(0,[z44,z0,z1,z162,z4,z5,z6]),(0,[z0,z1,z15,z4,z5,z20,z6]),(1,[z0,z1,z2,z243,z5,z6]),(0,[z139,z0,z1,z2,z442,z5,z6])],[(0,[z1,z2,z4,z5,z56,z6,z57]),(0,[z598,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z599,z4,z5,z6]),(0,[z600,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z601,z5,z6])],[(1,[z0,z1,z581,z4,z5,z6]),(0,[z0,z191,z1,z4,z5,z6,z33]),(0,[z0,z1,z2,z4,z5,z602,z6]),(0,[z0,z1,z2,z4,z603,z5,z6]),(0,[z0,z116,z1,z2,z76,z5,z6]),(1,[z0,z1,z2,z106,z5,z6]),(0,[z245,z0,z1,z2,z31,z5,z6]),(1,[z0,z1,z15,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z604,z6]),(0,[z0,z1,z2,z4,z605,z5,z6]),(0,[z40,z0,z1,z4,z5,z6,z33]),(0,[z0,z1,z184,z4,z132,z5,z6]),(0,[z0,z42,z72,z2,z4,z5,z6]),(0,[z88,z0,z1,z4,z5,z6,z33]),(0,[z0,z1,z4,z5,z6,z33,z354])]],
   [[(0,[z40,z0,z1,z2,z155,z5,z6]),(0,[z0,z319,z2,z4,z5,z25,z6]),(0,[z0,z1,z162,z184,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z606]),(0,[z607,z0,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z608,z5,z6]),(0,[z0,z1,z2,z609,z4,z5,z6]),(0,[z610,z0,z1,z2,z4,z5,z6]),(0,[z611,z0,z1,z2,z4,z5,z6]),(0,[z0,z2,z4,z19,z5,z17,z6]),(0,[z0,z1,z2,z4,z5,z612,z6]),(0,[z0,z1,z4,z155,z5,z6,z33]),(0,[z203,z0,z1,z2,z4,z155,z6])],[(0,[z613,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z76,z5,z6]),(0,[z128,z0,z1,z4,z5,z6,z33]),(0,[z0,z1,z162,z2,z132,z5,z6]),(0,[z0,z1,z162,z2,z31,z5,z6])],[(0,[z614,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z615,z6]),(0,[z0,z1,z2,z4,z616,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z617])],[(0,[z0,z1,z2,z4,z5,z618,z6]),(0,[z0,z1,z38,z4,z132,z5,z6]),(0,[z0,z116,z1,z2,z115,z5,z6]),(0,[z0,z1,z2,z619,z4,z5,z6])],[(1,[z0,z116,z2,z115,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z620])],[(0,[z0,z1,z122,z4,z5,z25,z6]),(0,[z0,z621,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z622,z4,z5,z6])],[(0,[z623,z0,z1,z2,z4,z5,z6]),(0,[z624,z0,z1,z2,z4,z5,z6]),(0,[z44,z0,z1,z2,z4,z26,z6]),(0,[z0,z1,z4,z5,z52,z6,z33]),(1,[z511,z1,z2,z4,z5,z6])]],
   [[(0,[z0,z1,z2,z4,z625,z5,z6]),(0,[z1,z2,z4,z5,z25,z6,z57]),(0,[z0,z1,z2,z4,z5,z626,z6]),(0,[z0,z1,z2,z627,z4,z5,z6]),(0,[z544,z0,z1,z4,z5,z6,z33])],[(0,[z68,z0,z30,z2,z4,z5,z6]),(0,[z75,z1,z7,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z628,z5,z6]),(0,[z629,z0,z1,z2,z4,z5,z6]),(0,[z139,z24,z0,z1,z2,z4,z5]),(0,[z18,z0,z1,z38,z4,z5,z6]),(0,[z630,z0,z1,z2,z4,z5,z6]),(0,[z631,z0,z1,z2,z4,z5,z6]),(1,[z0,z1,z162,z31,z5,z6]),(0,[z0,z1,z2,z4,z5,z47,z6]),(0,[z0,z1,z2,z4,z5,z6,z345])],[(0,[z0,z1,z2,z4,z5,z538,z6]),(0,[z0,z1,z2,z632,z4,z5,z6]),(0,[z24,z0,z1,z15,z4,z5,z6]),(1,[z0,z1,z2,z4,z5,z135]),(0,[z91,z0,z1,z15,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z633,z6])],[(1,[z94,z1,z2,z4,z16,z6]),(0,[z0,z30,z1,z38,z4,z5,z6]),(0,[z0,z1,z2,z634,z4,z5,z6]),(1,[z0,z72,z2,z4,z19,z6]),(0,[z0,z42,z1,z2,z4,z5,z6]),(0,[z0,z2,z4,z5,z28,z6,z51]),(0,[z0,z1,z2,z4,z5,z6,z635])],[(0,[z0,z1,z2,z384,z4,z5,z6]),(0,[z636,z0,z1,z2,z4,z5,z6]),(0,[z0,z7,z2,z61,z4,z5,z6]),(0,[z0,z205,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z637]),(0,[z0,z1,z2,z102,z76,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z638]),(0,[z0,z1,z4,z5,z6,z51,z33]),(0,[z0,z1,z349,z15,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z639])],[(0,[z68,z0,z1,z2,z4,z5,z6]),(0,[z0,z116,z1,z4,z5,z6,z33]),(0,[z640,z0,z1,z2,z4,z5,z6]),(0,[z641,z0,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z642,z6]),(0,[z643,z0,z1,z2,z4,z5,z6]),(0,[z148,z0,z1,z2,z4,z35,z5]),(0,[z644,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z645,z4,z5,z6]),(0,[z646,z0,z1,z2,z4,z5,z6]),(0,[z46,z0,z1,z15,z4,z5,z6]),(0,[z0,z1,z2,z647,z4,z5,z6])],[(0,[z0,z648,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z649,z5,z6]),(0,[z0,z1,z2,z4,z315,z5,z6]),(1,[z203,z0,z1,z2,z108,z6])]],
   [[(0,[z0,z1,z2,z4,z5,z6,z650]),(0,[z0,z1,z651,z2,z4,z5,z6]),(0,[z40,z0,z1,z2,z66,z5,z6]),(0,[z0,z652,z1,z2,z4,z5,z6]),(0,[z50,z0,z1,z174,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z20,z28]),(0,[z0,z1,z2,z4,z653,z5,z6]),(0,[z0,z1,z162,z4,z5,z6,z33]),(0,[z418,z0,z1,z4,z5,z6,z33])],[(1,[z128,z0,z2,z4,z17,z6]),(0,[z0,z1,z2,z4,z654,z5,z6]),(0,[z44,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z15,z4,z5,z52,z6])],[(0,[z148,z0,z1,z2,z4,z5,z57]),(0,[z0,z1,z2,z655,z4,z5,z6]),(0,[z0,z1,z15,z4,z76,z5,z6]),(0,[z0,z1,z2,z102,z115,z5,z6]),(0,[z656,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z657]),(0,[z0,z1,z2,z4,z5,z6,z658])],[(0,[z0,z191,z1,z581,z4,z5,z6]),(0,[z0,z659,z1,z2,z4,z5,z6]),(0,[z0,z80,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z660,z6]),(0,[z0,z1,z2,z4,z5,z661,z6]),(1,[z0,z1,z2,z442,z5,z6])],[(0,[z40,z0,z1,z15,z4,z5,z6]),(0,[z0,z1,z2,z38,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z662,z6]),(0,[z88,z0,z1,z15,z4,z5,z6])],[(0,[z14,z91,z0,z2,z4,z5,z6]),(0,[z14,z0,z1,z4,z5,z6,z33]),(0,[z0,z1,z2,z663,z4,z5,z6]),(0,[z75,z0,z1,z38,z4,z5,z6]),(0,[z0,z1,z2,z115,z5,z6,z58]),(0,[z664,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z665,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z666,z6])],[(0,[z91,z68,z0,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z667,z5,z6]),(0,[z23,z0,z1,z4,z5,z6,z33]),(0,[z0,z1,z4,z5,z119,z56,z6]),(0,[z91,z0,z1,z2,z4,z5,z135]),(0,[z128,z0,z72,z2,z4,z5,z6]),(0,[z668,z0,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z669,z4,z5,z6]),(0,[z670,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z15,z4,z5,z6,z58])]],
   [[(0,[z671,z0,z1,z2,z4,z5,z6]),(0,[z672,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z673,z5,z6]),(0,[z0,z533,z1,z15,z4,z5,z6])],[(0,[z0,z1,z2,z674,z4,z5,z6]),(0,[z0,z675,z1,z2,z4,z5,z6]),(0,[z676,z0,z1,z2,z4,z5,z6]),(1,[z0,z1,z15,z4,z5,z33]),(0,[z0,z1,z677,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z35,z5,z169])],[(0,[z0,z1,z2,z678,z4,z5,z6]),(0,[z301,z0,z1,z2,z4,z5,z6]),(0,[z139,z0,z1,z2,z4,z5,z169])],[(0,[z0,z1,z2,z5,z538,z56,z6]),(0,[z0,z679,z1,z2,z4,z5,z6])],[(0,[z94,z1,z2,z4,z66,z5,z6]),(0,[z94,z1,z2,z4,z5,z6,z57]),(0,[z0,z1,z2,z4,z5,z424,z6]),(0,[z0,z1,z2,z4,z5,z680,z6]),(0,[z0,z1,z4,z5,z47,z6,z33]),(0,[z0,z165,z2,z4,z155,z5,z6]),(0,[z0,z1,z407,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z681,z6]),(0,[z0,z682,z1,z2,z4,z5,z6]),(1,[z0,z1,z375,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z683,z6]),(0,[z75,z0,z1,z31,z4,z5,z6]),(0,[z0,z1,z684,z2,z4,z5,z6]),(1,[z676,z0,z1,z4,z5,z6]),(0,[z0,z1,z2,z685,z4,z5,z6]),(0,[z0,z1,z15,z2,z4,z5,z33])],[(0,[z686,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z140]),(0,[z0,z1,z4,z5,z6,z98,z33]),(0,[z0,z1,z2,z4,z5,z687,z6])],[(0,[z688,z0,z1,z2,z4,z5,z6]),(0,[z125,z0,z1,z184,z4,z5,z6]),(0,[z0,z1,z181,z4,z5,z28,z6]),(0,[z0,z1,z2,z4,z5,z6,z527])]],
   [[(0,[z0,z2,z38,z4,z5,z17,z6]),(0,[z0,z2,z4,z76,z5,z6,z51]),(0,[z0,z689,z1,z2,z4,z5,z6]),(0,[z88,z0,z1,z2,z4,z5,z58])],[(0,[z0,z1,z2,z4,z5,z6,z690]),(0,[z0,z691,z1,z2,z4,z5,z6]),(0,[z692,z0,z1,z2,z4,z5,z6]),(0,[z693,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z15,z486,z4,z5,z6]),(0,[z0,z1,z2,z4,z437,z5,z6]),(1,[z0,z1,z89,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z694])],[(0,[z695,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z57]),(0,[z696,z0,z1,z2,z4,z5,z6]),(0,[z697,z0,z1,z2,z4,z5,z6]),(0,[z676,z0,z1,z4,z5,z17,z6]),(0,[z44,z0,z1,z4,z132,z5,z6]),(1,[z0,z1,z350,z4,z5,z6])],[(0,[z128,z68,z0,z2,z4,z5,z6]),(0,[z0,z1,z698,z2,z4,z5,z6]),(0,[z0,z230,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z699,z6]),(0,[z0,z1,z2,z4,z5,z700,z6]),(0,[z0,z1,z15,z38,z4,z5,z6]),(0,[z0,z701,z1,z2,z4,z5,z6]),(0,[z0,z702,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z703,z5,z6]),(0,[z1,z2,z4,z16,z5,z56,z6]),(0,[z0,z1,z396,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z704,z6]),(0,[z0,z1,z162,z15,z4,z5,z6]),(0,[z0,z705,z1,z2,z4,z5,z6]),(0,[z418,z0,z1,z15,z4,z5,z6])],[(1,[z39,z1,z2,z66,z5,z6]),(0,[z0,z1,z2,z4,z5,z113,z6]),(0,[z18,z0,z30,z2,z4,z5,z6]),(0,[z422,z0,z1,z15,z4,z5,z6]),(1,[z0,z311,z2,z4,z5,z6])],[(0,[z706,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z107,z4,z5,z6,z33])]]]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkB : List (List (List (ℕ × List W))) :=
  [[[(0,[z150,z0,z2,z4,z17,z6]),(0,[z0,z15,z707,z4,z5,z6])],[(0,[z0,z1,z2,z708,z5,z6]),(0,[z1,z2,z4,z709,z56,z6]),(0,[z710,z0,z2,z4,z5,z6]),(0,[z44,z0,z1,z4,z335,z6]),(0,[z1,z4,z5,z79,z6,z33])],[(0,[z0,z711,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z712]),(0,[z713,z1,z2,z4,z5,z6]),(0,[z0,z714,z2,z4,z5,z6])],[(0,[z0,z715,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z716]),(0,[z0,z1,z138,z4,z5,z6]),(0,[z0,z1,z717,z4,z5,z6])],[(0,[z0,z1,z2,z4,z718,z6]),(0,[z0,z4,z5,z119,z63,z6]),(0,[z0,z1,z2,z719,z5,z6]),(0,[z148,z1,z260,z4,z5,z57]),(0,[z0,z1,z2,z4,z5,z720]),(0,[z0,z116,z2,z115,z5,z6]),(0,[z670,z0,z2,z76,z5,z6]),(0,[z143,z0,z2,z76,z5,z6]),(0,[z0,z1,z4,z5,z33,z450])],[(0,[z0,z1,z2,z4,z721,z6]),(0,[z722,z0,z1,z4,z5,z6]),(0,[z41,z0,z38,z4,z5,z6]),(0,[z723,z1,z2,z4,z5,z6]),(0,[z0,z45,z4,z5,z6,z33]),(0,[z724,z1,z4,z5,z6,z33]),(0,[z139,z0,z1,z15,z4,z194])],[(0,[z725,z0,z1,z4,z219,z6]),(0,[z511,z1,z2,z4,z5,z6]),(0,[z148,z1,z2,z4,z5,z57]),(0,[z0,z2,z76,z5,z6,z306]),(1,[z0,z2,z4,z5,z726]),(0,[z46,z0,z1,z4,z5,z727])],[(0,[z0,z1,z2,z4,z728,z6]),(0,[z68,z2,z669,z4,z5,z6]),(0,[z0,z280,z38,z4,z5,z6]),(0,[z23,z1,z15,z4,z56,z6]),(0,[z1,z4,z5,z6,z33,z729]),(0,[z0,z730,z2,z4,z5,z6])]],
   [[(0,[z0,z731,z2,z4,z5,z6]),(0,[z732,z0,z2,z4,z5,z6]),(0,[z0,z1,z4,z5,z395,z33]),(0,[z0,z733,z2,z4,z5,z6]),(0,[z0,z1,z734,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z735]),(0,[z0,z736,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z135]),(0,[z544,z1,z4,z5,z6,z73]),(0,[z0,z74,z2,z5,z6,z58])],[(0,[z0,z1,z2,z4,z737,z6]),(0,[z0,z1,z15,z4,z219,z6]),(0,[z125,z1,z4,z5,z119,z6]),(0,[z0,z1,z2,z4,z5,z738]),(0,[z94,z1,z2,z4,z16,z6]),(0,[z23,z1,z2,z4,z709,z6]),(0,[z0,z165,z2,z4,z5,z6]),(0,[z0,z1,z2,z315,z5,z28]),(0,[z167,z1,z15,z4,z5,z6])],[(0,[z68,z0,z2,z4,z5,z306]),(0,[z1,z2,z4,z16,z709,z6]),(0,[z0,z1,z2,z4,z5,z739]),(0,[z0,z1,z4,z5,z6,z21]),(0,[z0,z1,z2,z4,z35,z169])],[(0,[z0,z1,z740,z4,z5,z6]),(0,[z741,z0,z1,z2,z5,z6]),(0,[z0,z1,z4,z5,z6,z742]),(0,[z0,z1,z15,z4,z5,z342]),(0,[z139,z0,z1,z4,z33,z194])],[(0,[z0,z1,z4,z5,z743,z6]),(0,[z1,z2,z4,z5,z716,z57]),(0,[z0,z1,z2,z4,z5,z744]),(0,[z0,z1,z745,z4,z5,z6]),(0,[z0,z72,z2,z4,z514,z6])],[(0,[z746,z0,z2,z4,z5,z6]),(0,[z261,z1,z2,z4,z56,z6]),(0,[z0,z180,z2,z4,z5,z6]),(0,[z0,z1,z747,z4,z5,z6]),(0,[z0,z1,z15,z102,z5,z20])],[(0,[z0,z1,z748,z4,z5,z6]),(0,[z749,z0,z1,z4,z5,z6]),(0,[z750,z0,z1,z4,z5,z6]),(0,[z0,z2,z4,z19,z751,z6]),(0,[z752,z1,z2,z4,z5,z6]),(0,[z279,z1,z2,z442,z5,z6])]],
   [[(0,[z0,z184,z753,z4,z5,z6]),(0,[z128,z0,z2,z4,z17,z6]),(0,[z0,z754,z2,z4,z5,z6]),(0,[z203,z0,z1,z108,z6,z33]),(0,[z0,z1,z138,z107,z155,z6])],[(0,[z222,z1,z4,z5,z6,z33]),(0,[z164,z0,z1,z4,z6,z77])],[(0,[z0,z1,z4,z26,z541,z6]),(0,[z755,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z442,z5,z6]),(0,[z0,z756,z2,z4,z5,z6])],[(0,[z0,z587,z184,z4,z5,z6]),(0,[z0,z2,z4,z5,z757,z6]),(0,[z0,z1,z2,z5,z6,z758]),(0,[z139,z0,z1,z2,z4,z96]),(0,[z0,z1,z759,z4,z5,z6]),(0,[z0,z1,z107,z437,z155,z6])],[(0,[z0,z1,z2,z760,z5,z6]),(0,[z0,z2,z761,z4,z5,z6]),(0,[z39,z1,z2,z762,z5,z6]),(0,[z763,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z764,z108,z6])],[(0,[z0,z1,z765,z4,z5,z6]),(0,[z24,z1,z2,z4,z5,z716]),(0,[z0,z1,z766,z4,z5,z6])],[(0,[z178,z1,z2,z66,z5,z6])],[(0,[z767,z0,z1,z4,z5,z6]),(0,[z178,z133,z1,z2,z5,z6]),(0,[z1,z2,z4,z5,z6,z768]),(0,[z0,z2,z115,z769,z5,z6]),(0,[z0,z1,z770,z4,z5,z6]),(0,[z0,z1,z4,z5,z6,z771]),(0,[z0,z165,z2,z107,z155,z6])]],
   [[(0,[z0,z1,z2,z4,z5,z772]),(0,[z0,z1,z4,z5,z773,z113]),(1,[z0,z2,z76,z5,z306]),(0,[z0,z116,z2,z769,z5,z6]),(0,[z128,z0,z4,z424,z17,z6])],[(0,[z23,z385,z2,z4,z56,z6]),(0,[z0,z1,z15,z5,z538,z6]),(0,[z148,z511,z1,z2,z4,z5]),(0,[z0,z30,z4,z5,z493,z6]),(0,[z0,z1,z774,z4,z5,z6]),(0,[z128,z0,z4,z17,z6,z33]),(0,[z0,z1,z2,z4,z5,z775])],[(0,[z0,z2,z115,z5,z519,z6]),(0,[z0,z45,z15,z4,z5,z6]),(0,[z0,z1,z2,z102,z5,z776])],[(0,[z0,z1,z777,z4,z5,z6]),(0,[z40,z1,z187,z5,z6,z33]),(0,[z0,z1,z375,z4,z5,z6]),(0,[z0,z1,z778,z4,z5,z6])],[(0,[z0,z1,z2,z4,z779,z6]),(1,[z1,z2,z4,z709,z6]),(0,[z0,z2,z4,z5,z28,z726]),(0,[z780,z133,z1,z4,z5,z6]),(0,[z0,z1,z2,z5,z20,z776]),(0,[z0,z1,z2,z4,z5,z781])],[(0,[z68,z2,z4,z5,z6,z36]),(0,[z0,z1,z162,z782,z5,z6]),(0,[z0,z783,z15,z4,z5,z6])],[(0,[z128,z0,z2,z4,z751,z6]),(0,[z0,z1,z15,z315,z5,z6]),(0,[z0,z1,z4,z6,z33,z784]),(0,[z0,z1,z2,z4,z5,z776]),(0,[z279,z1,z350,z4,z5,z6])],[(0,[z14,z475,z2,z4,z5,z6]),(0,[z0,z2,z4,z5,z63,z6]),(0,[z0,z1,z785,z4,z5,z6]),(0,[z1,z2,z4,z5,z709,z6]),(0,[z0,z1,z4,z5,z773,z6]),(0,[z0,z2,z4,z315,z5,z51]),(0,[z0,z42,z2,z4,z5,z726]),(0,[z0,z180,z4,z132,z5,z6])]],
   [[(0,[z0,z1,z15,z4,z5,z27]),(0,[z0,z1,z89,z4,z5,z6])],[(0,[z786,z0,z1,z2,z4,z5]),(0,[z787,z0,z1,z4,z5,z6])],[(0,[z125,z0,z61,z4,z5,z6]),(0,[z0,z788,z2,z4,z5,z6]),(0,[z789,z1,z2,z4,z5,z6]),(0,[z0,z1,z32,z4,z202,z6]),(0,[z279,z311,z2,z4,z5,z6])],[(0,[z0,z1,z4,z5,z6,z790]),(0,[z0,z1,z4,z791,z5,z6]),(0,[z385,z0,z15,z4,z5,z6]),(0,[z385,z0,z4,z5,z119,z6]),(0,[z472,z0,z4,z5,z63,z6]),(0,[z2,z4,z5,z792,z79,z6]),(1,[z0,z1,z2,z4,z781])],[(0,[z0,z793,z2,z4,z5,z6]),(0,[z0,z1,z4,z5,z6,z794]),(0,[z44,z0,z1,z4,z256,z6]),(0,[z0,z206,z2,z115,z5,z6]),(0,[z145,z0,z1,z4,z335,z6]),(0,[z0,z1,z2,z5,z776,z58])],[(0,[z0,z1,z2,z4,z5,z795]),(0,[z39,z1,z2,z66,z5,z6]),(0,[z0,z1,z796,z4,z5,z6]),(0,[z797,z0,z1,z4,z5,z6])],[(0,[z125,z1,z480,z4,z5,z6]),(0,[z39,z133,z1,z2,z5,z6]),(0,[z0,z1,z798,z4,z5,z6]),(0,[z0,z1,z4,z26,z6,z98]),(0,[z222,z1,z15,z4,z5,z6])],[(0,[z14,z621,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z799]),(0,[z385,z183,z0,z2,z4,z5])]],
   [[(0,[z0,z1,z15,z4,z5,z328]),(0,[z0,z1,z4,z800,z5,z6]),(0,[z801,z1,z2,z4,z5,z6])],[(0,[z0,z1,z802,z4,z5,z6]),(0,[z0,z1,z2,z803,z5,z6]),(0,[z1,z2,z4,z804,z5,z6]),(0,[z511,z1,z4,z5,z6,z33]),(0,[z0,z1,z15,z805,z5,z6]),(0,[z1,z2,z4,z5,z806,z6])],[(0,[z81,z0,z2,z4,z5,z6]),(0,[z0,z1,z15,z4,z5,z604]),(0,[z0,z1,z4,z5,z807,z6]),(0,[z808,z1,z2,z4,z5,z6]),(0,[z0,z730,z4,z5,z6,z33]),(0,[z1,z4,z5,z809,z6,z33])],[(0,[z0,z1,z810,z4,z5,z6]),(0,[z0,z1,z4,z5,z727,z33]),(0,[z732,z0,z4,z5,z6,z33])],[(0,[z24,z1,z2,z5,z25,z305])],[(0,[z0,z2,z4,z5,z683,z51]),(0,[z0,z1,z2,z811,z5,z6]),(0,[z0,z1,z15,z4,z5,z727]),(0,[z139,z279,z1,z2,z4,z194])],[(0,[z0,z1,z4,z812,z5,z6]),(0,[z94,z1,z2,z4,z603,z6]),(0,[z1,z2,z4,z5,z6,z716]),(0,[z0,z319,z2,z5,z6,z305]),(0,[z50,z0,z4,z5,z51,z33]),(1,[z0,z1,z4,z5,z727])],[(0,[z0,z1,z813,z4,z5,z6]),(0,[z0,z1,z814,z4,z5,z6]),(0,[z0,z72,z104,z4,z5,z6]),(0,[z91,z0,z104,z76,z5,z6]),(0,[z815,z0,z1,z4,z6,z33]),(0,[z0,z1,z4,z5,z6,z816]),(0,[z0,z74,z2,z102,z5,z6])]],
   [[(0,[z0,z1,z2,z4,z5,z817])],[(0,[z0,z1,z818,z4,z5,z6]),(0,[z0,z819,z2,z4,z5,z6]),(0,[z0,z2,z5,z6,z278,z305]),(0,[z0,z1,z5,z6,z201,z305]),(0,[z0,z1,z4,z820,z5,z6]),(0,[z0,z2,z4,z5,z792,z6])],[(0,[z0,z1,z15,z4,z5,z213]),(0,[z0,z1,z821,z4,z5,z6]),(0,[z0,z1,z2,z782,z5,z6]),(0,[z0,z1,z2,z5,z822,z6])],[(0,[z0,z1,z2,z4,z823,z6]),(0,[z128,z0,z2,z4,z219,z6]),(0,[z125,z0,z180,z4,z5,z6]),(0,[z824,z0,z1,z2,z5,z6]),(0,[z0,z1,z4,z5,z6,z825]),(0,[z0,z74,z2,z4,z5,z6]),(0,[z44,z0,z1,z4,z52,z6]),(0,[z0,z1,z15,z243,z5,z6]),(0,[z139,z0,z1,z350,z4,z194])],[(0,[z91,z0,z15,z76,z5,z6])],[(0,[z75,z205,z7,z4,z5,z6]),(0,[z0,z1,z826,z4,z5,z6]),(0,[z0,z1,z15,z106,z5,z6]),(0,[z827,z1,z4,z5,z6,z33]),(0,[z828,z0,z1,z4,z5,z6])],[],[(0,[z0,z1,z829,z4,z5,z6]),(1,[z0,z753,z4,z5,z6]),(0,[z348,z0,z1,z4,z5,z33])]],
   [[(0,[z14,z830,z2,z4,z5,z6]),(0,[z0,z1,z831,z4,z5,z6]),(0,[z0,z1,z832,z4,z5,z6]),(0,[z833,z0,z2,z4,z5,z6])],[(0,[z0,z1,z31,z608,z5,z6]),(0,[z0,z1,z2,z4,z5,z834]),(0,[z40,z1,z2,z187,z5,z6]),(0,[z0,z2,z4,z5,z113,z63]),(0,[z0,z1,z4,z5,z119,z113]),(0,[z0,z1,z15,z4,z5,z113]),(0,[z0,z1,z2,z4,z5,z835]),(0,[z0,z2,z4,z5,z751,z6]),(0,[z0,z836,z15,z4,z5,z6]),(0,[z0,z1,z2,z107,z466,z6])],[(0,[z287,z1,z4,z5,z56,z6]),(0,[z0,z1,z837,z4,z5,z6])],[(0,[z0,z838,z2,z4,z5,z6]),(0,[z0,z839,z2,z4,z5,z6])],[(0,[z14,z400,z2,z4,z5,z6]),(0,[z0,z42,z2,z315,z5,z6]),(0,[z0,z2,z4,z5,z726,z51]),(0,[z511,z1,z2,z243,z5,z6])],[(0,[z68,z191,z384,z4,z5,z6]),(0,[z0,z1,z840,z4,z5,z6]),(0,[z279,z1,z15,z4,z5,z6])],[(0,[z830,z69,z2,z4,z5,z6]),(0,[z0,z1,z4,z5,z637,z33]),(0,[z0,z319,z4,z5,z6,z201]),(0,[z0,z311,z350,z4,z5,z6])],[(0,[z0,z1,z841,z4,z5,z6]),(0,[z0,z1,z842,z4,z5,z6]),(0,[z706,z0,z1,z4,z5,z33]),(0,[z0,z1,z2,z843,z5,z6]),(0,[z844,z0,z1,z4,z5,z6])]],
   [[(0,[z0,z1,z845,z4,z5,z6]),(0,[z44,z0,z1,z4,z474,z6]),(0,[z0,z846,z2,z4,z5,z6]),(0,[z91,z0,z2,z76,z5,z135]),(0,[z847,z1,z2,z4,z5,z6]),(0,[z676,z0,z180,z4,z5,z6]),(0,[z0,z848,z2,z4,z5,z6]),(0,[z0,z1,z4,z5,z6,z727])],[(0,[z0,z15,z61,z4,z5,z6])],[(0,[z0,z2,z4,z219,z6,z51]),(0,[z0,z2,z4,z5,z6,z849]),(0,[z0,z1,z850,z4,z5,z6]),(0,[z18,z0,z38,z4,z5,z6]),(0,[z0,z72,z15,z4,z19,z6]),(0,[z851,z1,z2,z4,z5,z6]),(0,[z1,z4,z5,z6,z33,z852])],[(0,[z0,z205,z2,z4,z5,z6]),(0,[z23,z178,z1,z2,z56,z6])],[(0,[z853,z0,z1,z4,z5,z6]),(0,[z0,z1,z4,z5,z854,z6])],[(0,[z0,z1,z855,z4,z5,z6]),(0,[z856,z0,z1,z4,z5,z6]),(0,[z857,z0,z1,z2,z5,z6]),(0,[z0,z1,z858,z4,z5,z6]),(0,[z221,z0,z1,z132,z5,z6]),(0,[z1,z15,z4,z5,z79,z6]),(0,[z0,z533,z396,z4,z5,z6])],[(0,[z178,z0,z1,z5,z6,z33]),(0,[z1,z2,z4,z5,z6,z859]),(1,[z0,z2,z315,z5,z51]),(0,[z0,z1,z4,z458,z26,z6])],[(0,[z0,z830,z2,z4,z5,z6]),(0,[z0,z1,z15,z4,z5,z471]),(0,[z0,z1,z32,z4,z854,z6])]],
   [[(0,[z0,z30,z2,z4,z219,z6]),(0,[z0,z1,z2,z860,z5,z6]),(0,[z0,z1,z861,z4,z5,z6]),(0,[z0,z311,z4,z5,z6,z33]),(0,[z0,z2,z107,z155,z156,z6]),(0,[z0,z74,z2,z4,z5,z20]),(0,[z0,z1,z2,z4,z6,z781]),(0,[z862,z0,z2,z4,z5,z6])],[(0,[z0,z2,z4,z5,z863,z6]),(0,[z0,z1,z2,z5,z6,z305]),(0,[z0,z1,z864,z4,z5,z6]),(0,[z24,z511,z1,z2,z4,z5]),(0,[z0,z1,z149,z4,z5,z6]),(0,[z1,z2,z4,z5,z865,z6])],[(0,[z0,z1,z2,z4,z866,z6]),(0,[z68,z830,z2,z4,z5,z6]),(0,[z0,z1,z867,z4,z5,z6]),(0,[z0,z4,z5,z6,z278,z201]),(0,[z0,z104,z4,z5,z17,z6]),(0,[z0,z1,z2,z868,z5,z6]),(0,[z0,z1,z15,z4,z5,z483]),(0,[z0,z1,z322,z5,z6,z229]),(0,[z0,z1,z15,z442,z5,z6]),(0,[z139,z0,z1,z166,z4,z194])],[(0,[z0,z1,z4,z5,z113,z33]),(0,[z0,z30,z495,z4,z5,z6]),(0,[z0,z1,z149,z4,z5,z306]),(0,[z0,z1,z2,z4,z764,z6]),(0,[z451,z0,z1,z2,z5,z58])],[(0,[z0,z2,z5,z538,z63,z6]),(0,[z183,z0,z1,z2,z5,z538]),(0,[z0,z1,z2,z869,z5,z6]),(0,[z0,z1,z2,z5,z6,z870]),(0,[z451,z0,z1,z4,z5,z33]),(0,[z0,z1,z2,z107,z764,z6])],[(0,[z0,z453,z184,z4,z5,z6]),(0,[z0,z284,z2,z4,z5,z6]),(0,[z871,z1,z4,z5,z6,z33])],[(0,[z0,z1,z2,z872,z5,z6]),(0,[z0,z1,z873,z4,z5,z6]),(0,[z81,z0,z4,z199,z5,z6]),(0,[z0,z1,z315,z5,z6,z33]),(0,[z422,z1,z197,z4,z5,z6])],[(0,[z0,z1,z874,z4,z5,z6]),(0,[z183,z0,z2,z4,z5,z63]),(0,[z0,z1,z2,z102,z5,z704]),(0,[z875,z133,z2,z4,z5,z6])]],
   [[(0,[z0,z1,z876,z4,z5,z6]),(0,[z39,z1,z2,z344,z5,z6])],[(0,[z24,z2,z4,z5,z25,z278]),(0,[z0,z1,z4,z5,z306,z33]),(0,[z0,z1,z2,z4,z6,z877]),(0,[z0,z878,z2,z4,z5,z6]),(0,[z182,z1,z486,z4,z5,z6])],[(0,[z0,z1,z181,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z879]),(0,[z50,z0,z174,z4,z5,z51])],[(0,[z0,z1,z15,z4,z29,z6]),(0,[z0,z42,z2,z4,z5,z264]),(0,[z94,z1,z2,z4,z562,z6]),(0,[z0,z1,z2,z880,z5,z6]),(0,[z0,z42,z2,z4,z5,z265]),(0,[z511,z1,z2,z442,z5,z6])],[(0,[z0,z1,z2,z881,z5,z6]),(0,[z125,z460,z1,z4,z5,z6]),(0,[z0,z1,z2,z882,z5,z6]),(0,[z883,z133,z1,z4,z5,z6])],[(0,[z0,z884,z2,z4,z5,z6]),(0,[z885,z0,z1,z4,z5,z6]),(0,[z0,z1,z15,z4,z5,z47])],[(0,[z0,z1,z2,z4,z886,z6]),(0,[z1,z2,z4,z628,z56,z6]),(0,[z887,z0,z2,z4,z5,z6]),(0,[z0,z1,z4,z5,z6,z345]),(0,[z0,z74,z4,z5,z6,z33]),(0,[z0,z1,z74,z2,z5,z58])],[(0,[z14,z69,z2,z4,z5,z6]),(0,[z0,z2,z753,z4,z5,z6]),(0,[z0,z1,z350,z243,z5,z6])]],
   [[(0,[z24,z319,z2,z4,z5,z25]),(0,[z0,z1,z2,z4,z5,z888]),(0,[z0,z1,z889,z4,z5,z6]),(0,[z0,z890,z2,z4,z5,z6]),(0,[z0,z1,z15,z4,z5,z163])],[(0,[z0,z1,z384,z4,z5,z6]),(0,[z0,z30,z34,z4,z5,z6]),(0,[z0,z1,z891,z4,z5,z6]),(0,[z0,z892,z2,z4,z5,z6]),(0,[z0,z1,z4,z5,z6,z201]),(0,[z0,z1,z2,z4,z6,z893]),(0,[z0,z1,z4,z894,z5,z6])],[(0,[z0,z1,z895,z4,z5,z6]),(0,[z0,z1,z15,z4,z5,z523]),(1,[z0,z1,z2,z764,z6]),(0,[z0,z896,z2,z4,z5,z6])],[(0,[z14,z290,z2,z4,z5,z6]),(0,[z373,z0,z38,z4,z5,z6]),(0,[z0,z311,z2,z243,z5,z6])],[(0,[z0,z1,z2,z897,z5,z6]),(0,[z0,z1,z4,z5,z82,z33]),(0,[z183,z178,z0,z1,z2,z5]),(0,[z898,z1,z2,z4,z5,z6])],[(0,[z39,z1,z15,z66,z5,z6]),(0,[z23,z2,z4,z63,z56,z6]),(0,[z0,z1,z899,z4,z5,z6]),(0,[z0,z311,z15,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z900]),(0,[z0,z1,z2,z4,z5,z901]),(0,[z0,z116,z115,z5,z6,z33]),(1,[z0,z1,z4,z854,z6]),(0,[z0,z4,z5,z6,z33,z902]),(0,[z0,z1,z5,z6,z33,z903]),(0,[z0,z1,z102,z5,z20,z33]),(0,[z198,z0,z402,z4,z5,z6])],[(0,[z0,z1,z904,z4,z5,z6]),(0,[z0,z1,z2,z905,z5,z6]),(0,[z0,z293,z2,z4,z5,z28]),(0,[z139,z0,z1,z2,z4,z781])]],
   [[(0,[z0,z1,z2,z906,z5,z6]),(0,[z0,z1,z907,z4,z5,z6]),(0,[z0,z543,z2,z4,z19,z6]),(0,[z0,z1,z4,z5,z6,z908])],[(0,[z0,z1,z4,z5,z6,z909]),(0,[z797,z0,z1,z4,z5,z113]),(0,[z0,z2,z4,z5,z910,z6])],[(0,[z125,z1,z4,z5,z79,z6]),(0,[z0,z911,z2,z4,z5,z6]),(0,[z0,z230,z2,z4,z5,z6]),(0,[z203,z0,z1,z15,z108,z6]),(0,[z0,z1,z4,z912,z5,z6]),(0,[z511,z1,z350,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z913]),(0,[z0,z914,z2,z4,z5,z6]),(0,[z0,z72,z2,z4,z559,z6]),(0,[z915,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z916,z6]),(0,[z14,z69,z2,z4,z219,z6]),(0,[z917,z0,z1,z4,z5,z6]),(0,[z0,z1,z918,z4,z5,z6]),(0,[z0,z1,z166,z4,z5,z6]),(0,[z0,z1,z919,z4,z5,z6])],[(0,[z0,z1,z4,z5,z920,z6]),(0,[z0,z921,z2,z4,z5,z6]),(0,[z23,z472,z1,z4,z56,z6]),(0,[z0,z1,z4,z5,z6,z922]),(0,[z1,z32,z4,z26,z79,z6]),(0,[z373,z0,z4,z5,z6,z140])],[(0,[z68,z191,z2,z4,z5,z6]),(0,[z0,z1,z4,z5,z6,z923]),(0,[z0,z2,z115,z251,z5,z6]),(0,[z0,z122,z4,z5,z6,z278]),(0,[z0,z1,z4,z5,z6,z924]),(0,[z0,z1,z925,z4,z5,z6]),(0,[z926,z1,z2,z4,z5,z6]),(0,[z0,z1,z4,z5,z6,z927]),(0,[z511,z311,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z169,z781])],[(0,[z0,z319,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z928]),(0,[z183,z24,z1,z2,z4,z5]),(0,[z0,z4,z5,z63,z6,z33]),(0,[z178,z0,z2,z5,z63,z6]),(0,[z183,z0,z1,z929,z4,z5]),(0,[z0,z1,z2,z930,z5,z6])]],
   [[(0,[z0,z30,z4,z5,z6,z527]),(0,[z0,z1,z4,z5,z6,z931]),(0,[z932,z2,z4,z5,z79,z6]),(0,[z0,z714,z4,z5,z6,z33])],[(0,[z0,z1,z933,z4,z5,z6]),(0,[z0,z1,z934,z4,z5,z6]),(0,[z0,z1,z4,z5,z424,z6])],[(0,[z0,z2,z935,z4,z5,z6]),(0,[z183,z0,z1,z4,z5,z119]),(0,[z0,z936,z2,z4,z5,z6]),(0,[z0,z937,z2,z4,z5,z6])],[(0,[z0,z1,z2,z938,z5,z6]),(0,[z125,z1,z486,z4,z5,z6]),(0,[z0,z1,z15,z8,z5,z6]),(0,[z1,z2,z4,z5,z939,z6]),(1,[z0,z1,z782,z5,z6]),(0,[z0,z1,z442,z5,z6,z33])],[(0,[z0,z1,z4,z5,z618,z33]),(0,[z0,z1,z2,z102,z5,z615]),(0,[z0,z1,z4,z5,z6,z940]),(0,[z0,z1,z4,z5,z135,z33]),(0,[z44,z0,z1,z4,z854,z6]),(0,[z941,z133,z2,z4,z5,z6])],[(0,[z14,z0,z104,z4,z5,z6]),(0,[z0,z1,z2,z942,z5,z6]),(0,[z0,z1,z122,z8,z5,z6])],[(0,[z0,z2,z4,z5,z6,z278]),(0,[z0,z1,z2,z4,z5,z943]),(0,[z39,z287,z1,z66,z5,z6]),(0,[z0,z1,z944,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z945]),(0,[z0,z1,z4,z437,z5,z6]),(0,[z0,z1,z350,z442,z5,z6]),(0,[z139,z0,z1,z2,z4,z194])],[(0,[z178,z0,z1,z2,z5,z6]),(0,[z0,z1,z946,z4,z5,z306])]],
   [[(0,[z0,z1,z174,z4,z5,z6]),(0,[z0,z1,z947,z4,z5,z135]),(0,[z0,z1,z2,z4,z948,z6]),(0,[z0,z949,z2,z4,z5,z6]),(0,[z0,z165,z4,z5,z6,z33])],[(0,[z0,z1,z950,z4,z5,z6]),(0,[z0,z2,z4,z5,z6,z726])],[(0,[z0,z2,z4,z271,z5,z6]),(0,[z0,z1,z951,z4,z5,z6]),(0,[z0,z15,z4,z5,z63,z6]),(0,[z676,z0,z30,z4,z5,z6]),(0,[z0,z284,z166,z4,z5,z6]),(0,[z0,z311,z2,z442,z5,z6])],[(0,[z0,z1,z4,z5,z358,z33]),(0,[z133,z1,z2,z4,z5,z6]),(0,[z183,z0,z1,z2,z4,z5]),(0,[z0,z1,z4,z5,z6,z952]),(0,[z24,z1,z2,z4,z5,z25]),(0,[z203,z133,z1,z2,z108,z6])],[(0,[z75,z1,z7,z4,z5,z6]),(0,[z0,z1,z2,z953,z5,z6]),(0,[z148,z1,z4,z5,z57,z33]),(0,[z0,z954,z2,z4,z5,z6]),(0,[z0,z180,z4,z5,z6,z33]),(0,[z780,z0,z1,z4,z5,z6])],[(0,[z955,z0,z1,z2,z4,z6])],[(0,[z494,z0,z38,z4,z5,z6]),(0,[z0,z1,z4,z5,z956,z6]),(0,[z0,z1,z4,z5,z957,z6]),(0,[z0,z1,z4,z175,z5,z33]),(0,[z958,z0,z1,z2,z4,z6]),(0,[z0,z875,z2,z4,z5,z6])],[(0,[z0,z1,z2,z959,z5,z6]),(0,[z0,z42,z15,z4,z5,z28]),(0,[z0,z1,z960,z4,z5,z6]),(0,[z0,z74,z2,z4,z5,z58])]],
   [[(0,[z0,z1,z4,z961,z5,z6]),(0,[z0,z753,z38,z4,z5,z6]),(0,[z0,z1,z15,z4,z5,z594]),(0,[z0,z962,z2,z4,z5,z6])],[(0,[z1,z2,z762,z66,z5,z6]),(0,[z245,z0,z1,z132,z5,z6])],[(0,[z0,z1,z963,z4,z5,z6]),(0,[z0,z964,z2,z4,z5,z6]),(0,[z40,z1,z2,z5,z687,z6]),(0,[z0,z1,z5,z119,z538,z6]),(0,[z0,z1,z2,z4,z751,z6]),(0,[z0,z1,z4,z965,z5,z6])],[(0,[z287,z0,z1,z4,z5,z6]),(0,[z0,z4,z271,z5,z6,z33]),(0,[z0,z1,z4,z5,z6,z966]),(0,[z0,z2,z967,z4,z5,z6])],[(0,[z0,z2,z4,z5,z968,z6]),(0,[z1,z15,z4,z5,z806,z6])],[(0,[z0,z1,z4,z29,z6,z33]),(0,[z0,z1,z663,z4,z5,z33]),(0,[z529,z1,z2,z4,z56,z6])],[(0,[z0,z1,z2,z969,z5,z6]),(0,[z970,z1,z2,z4,z5,z6]),(0,[z971,z0,z1,z4,z5,z6])],[(0,[z68,z0,z104,z4,z5,z6]),(0,[z301,z1,z173,z4,z5,z6]),(0,[z0,z1,z104,z4,z5,z135]),(0,[z0,z116,z15,z115,z5,z6]),(0,[z0,z1,z4,z5,z6,z972]),(0,[z0,z973,z2,z4,z5,z6])]],
   [[(0,[z0,z1,z260,z4,z5,z6]),(0,[z23,z183,z1,z2,z4,z56]),(0,[z91,z0,z149,z76,z5,z6]),(0,[z974,z0,z1,z2,z4,z5]),(0,[z0,z1,z4,z5,z606,z33]),(0,[z0,z975,z2,z4,z5,z6]),(0,[z0,z1,z162,z294,z5,z6]),(0,[z203,z222,z1,z2,z108,z6]),(0,[z976,z1,z2,z4,z5,z6]),(0,[z139,z0,z311,z2,z4,z194])],[(0,[z1,z2,z4,z762,z5,z6]),(0,[z148,z1,z15,z4,z5,z57]),(0,[z977,z0,z1,z4,z5,z6]),(0,[z511,z1,z15,z4,z5,z6]),(0,[z139,z0,z1,z2,z442,z194])],[(0,[z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z978,z4,z5,z6]),(0,[z0,z1,z2,z4,z979,z6]),(0,[z0,z15,z4,z271,z5,z6]),(0,[z0,z1,z2,z980,z5,z6]),(0,[z0,z1,z107,z155,z6,z33]),(0,[z0,z1,z981,z4,z5,z6]),(0,[z0,z1,z4,z5,z6,z982])],[(0,[z18,z0,z180,z4,z5,z6]),(0,[z0,z1,z162,z655,z5,z6]),(0,[z0,z1,z983,z4,z5,z6]),(0,[z0,z2,z4,z5,z6,z984])],[(0,[z0,z1,z985,z4,z5,z6]),(0,[z0,z1,z986,z4,z5,z6]),(0,[z0,z1,z4,z5,z6,z987]),(0,[z0,z1,z2,z4,z5,z306]),(0,[z0,z1,z15,z4,z5,z135]),(0,[z0,z74,z317,z4,z5,z6])],[(0,[z245,z0,z1,z177,z5,z6]),(0,[z183,z0,z1,z988,z4,z5]),(0,[z94,z1,z15,z4,z16,z6]),(0,[z367,z1,z2,z4,z16,z6]),(0,[z0,z230,z4,z5,z6,z33]),(0,[z0,z165,z15,z4,z5,z6])],[(1,[z830,z2,z4,z5,z6]),(0,[z88,z0,z1,z5,z33,z58]),(0,[z0,z1,z15,z4,z35,z169])],[(0,[z0,z1,z4,z5,z6,z989]),(0,[z0,z1,z4,z5,z6,z990]),(0,[z0,z1,z4,z5,z6,z991]),(0,[z0,z1,z992,z4,z5,z6])]],
   [[(0,[z993,z0,z2,z4,z5,z6]),(0,[z24,z1,z4,z5,z25,z33]),(0,[z0,z1,z100,z4,z5,z6]),(0,[z245,z0,z1,z189,z5,z6]),(0,[z0,z1,z15,z4,z5,z635])],[(0,[z68,z191,z4,z5,z6,z33]),(0,[z994,z0,z2,z4,z5,z6]),(0,[z23,z1,z4,z56,z6,z33]),(0,[z0,z1,z4,z5,z6,z995]),(0,[z0,z180,z15,z4,z5,z6]),(0,[z0,z2,z4,z996,z5,z6])],[(0,[z997,z0,z2,z4,z5,z6]),(0,[z0,z1,z4,z5,z6,z998]),(0,[z0,z2,z4,z999,z5,z6]),(0,[z183,z1,z2,z4,z5,z57]),(0,[z0,z1,z2,z1000,z5,z6]),(0,[z1001,z1,z2,z4,z5,z6]),(0,[z752,z1,z15,z4,z5,z6]),(0,[z88,z0,z1,z2,z5,z58])],[(0,[z0,z1,z15,z4,z5,z172]),(0,[z128,z0,z15,z4,z17,z6]),(0,[z0,z1,z2,z1002,z5,z6]),(0,[z1003,z1,z2,z4,z5,z6]),(0,[z88,z0,z74,z2,z5,z58]),(0,[z0,z1,z4,z35,z169,z345])],[(0,[z0,z1,z1004,z4,z5,z6]),(0,[z23,z1,z2,z4,z56,z6]),(0,[z0,z1,z4,z854,z52,z6])],[(0,[z0,z2,z4,z5,z6,z1005]),(0,[z0,z1,z4,z5,z6,z1006]),(0,[z279,z284,z2,z4,z5,z6])],[(0,[z75,z1,z669,z4,z5,z6]),(0,[z422,z1,z7,z4,z5,z6]),(0,[z1007,z1,z2,z4,z5,z6]),(0,[z0,z2,z4,z751,z17,z6]),(0,[z0,z1,z1008,z4,z5,z6]),(0,[z0,z1,z4,z1009,z6,z33]),(0,[z0,z74,z89,z4,z5,z6])],[(0,[z0,z1,z2,z4,z219,z6]),(0,[z167,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z1010,z5,z6]),(0,[z0,z1,z1011,z4,z5,z6]),(0,[z0,z1,z2,z107,z155,z6]),(0,[z1012,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z781,z194])]],
   [[(0,[z0,z1,z4,z5,z351,z33]),(0,[z75,z1,z1013,z4,z5,z6]),(0,[z39,z1,z199,z66,z5,z6]),(0,[z39,z1,z66,z5,z6,z33]),(0,[z81,z0,z4,z5,z6,z33]),(0,[z0,z1,z1014,z4,z5,z6]),(0,[z1,z2,z4,z5,z809,z6])],[(0,[z0,z1,z174,z315,z5,z6]),(0,[z0,z1,z4,z5,z1015,z6]),(0,[z221,z0,z1,z5,z6,z354])],[(0,[z68,z2,z4,z405,z5,z6]),(0,[z0,z1,z4,z5,z6,z1016]),(0,[z385,z0,z2,z4,z17,z6]),(0,[z1017,z1,z2,z4,z5,z6])],[(0,[z0,z1,z8,z5,z6,z201]),(0,[z0,z1,z2,z4,z5,z1018]),(0,[z0,z1,z162,z196,z5,z6])],[(0,[z0,z1,z4,z5,z6,z137]),(0,[z0,z1,z1019,z4,z5,z6]),(0,[z1020,z1,z2,z4,z5,z6]),(0,[z0,z4,z5,z156,z6,z33]),(0,[z0,z1,z15,z897,z5,z6]),(0,[z0,z1,z1021,z4,z5,z6])],[(0,[z0,z1,z2,z4,z1022,z6]),(0,[z0,z42,z4,z5,z28,z137]),(0,[z1,z2,z4,z5,z1023,z6]),(0,[z0,z1,z4,z779,z6,z33]),(0,[z88,z0,z230,z2,z5,z58])],[(0,[z0,z1,z2,z1024,z5,z6]),(0,[z0,z1,z2,z1025,z5,z6]),(0,[z0,z1,z1026,z4,z5,z6]),(0,[z0,z1,z4,z5,z265,z33]),(0,[z0,z1,z4,z5,z6,z1027])],[(0,[z1028,z0,z1,z4,z5,z6]),(0,[z491,z0,z2,z4,z5,z51]),(0,[z0,z1,z2,z1029,z5,z6]),(0,[z269,z0,z1,z189,z5,z6])]],
   [[(0,[z18,z0,z753,z4,z5,z6]),(0,[z0,z1,z2,z76,z5,z306]),(0,[z139,z511,z1,z2,z4,z194])],[(0,[z1030,z0,z1,z2,z4,z5])],[(0,[z0,z1,z1031,z4,z5,z6]),(0,[z0,z1,z2,z1032,z5,z6]),(0,[z75,z1,z4,z5,z6,z73]),(0,[z0,z1,z1033,z4,z5,z6]),(0,[z23,z1,z2,z4,z113,z56]),(0,[z0,z1,z4,z5,z617,z33]),(0,[z0,z2,z4,z463,z17,z6]),(0,[z0,z1,z4,z5,z6,z1034]),(0,[z44,z0,z180,z4,z52,z6]),(0,[z164,z0,z1,z4,z52,z6]),(0,[z301,z1,z4,z5,z6,z254])],[(0,[z1035,z0,z1,z4,z5,z6]),(0,[z0,z1,z1036,z4,z5,z6]),(0,[z0,z1,z31,z5,z6,z229]),(0,[z0,z1,z4,z5,z1037,z6])],[],[(0,[z183,z511,z1,z2,z4,z5]),(0,[z1038,z1,z2,z4,z5,z6]),(0,[z0,z788,z15,z4,z5,z6])],[(0,[z68,z191,z581,z4,z5,z6]),(0,[z0,z1,z2,z5,z538,z6]),(0,[z178,z0,z1,z5,z119,z6]),(0,[z24,z1,z2,z8,z5,z25]),(0,[z0,z30,z180,z4,z5,z6]),(0,[z0,z1,z2,z115,z5,z306]),(0,[z0,z1,z2,z569,z5,z20])],[(0,[z91,z0,z2,z553,z5,z6]),(0,[z0,z1,z1039,z4,z5,z6]),(0,[z88,z0,z1,z2,z5,z776])]],
   [[(0,[z0,z2,z4,z1040,z5,z6]),(0,[z0,z1,z349,z294,z5,z6]),(0,[z0,z2,z4,z5,z1041,z6])],[(0,[z247,z0,z38,z4,z5,z6])],[(0,[z0,z1,z2,z4,z1042,z6]),(0,[z0,z1,z2,z4,z1043,z6]),(0,[z0,z1,z2,z4,z5,z1044]),(0,[z0,z1,z1045,z4,z5,z6]),(0,[z0,z1,z2,z4,z6,z784]),(0,[z91,z0,z76,z5,z6,z33]),(0,[z518,z0,z1,z2,z5,z58]),(0,[z0,z1,z407,z4,z5,z6]),(0,[z0,z783,z2,z4,z5,z6]),(0,[z0,z80,z4,z5,z6,z527]),(0,[z0,z1,z1046,z4,z5,z6])],[(0,[z1047,z0,z1,z4,z5,z6])],[(0,[z0,z1,z4,z5,z6,z1048]),(0,[z1049,z0,z1,z4,z5,z6]),(0,[z0,z1,z4,z266,z6,z98]),(0,[z279,z1,z166,z4,z5,z6]),(0,[z0,z1,z375,z4,z35,z169])],[(0,[z81,z0,z15,z4,z5,z6])],[(0,[z0,z1,z2,z1050,z5,z6]),(0,[z0,z1,z4,z199,z5,z6]),(0,[z0,z1,z4,z26,z449,z6]),(0,[z0,z1,z2,z5,z484,z58]),(0,[z385,z178,z0,z2,z5,z6]),(0,[z1051,z1,z2,z4,z5,z6]),(0,[z0,z42,z4,z5,z28,z33]),(0,[z0,z1,z15,z4,z5,z413]),(0,[z139,z0,z1,z2,z243,z194])],[(0,[z0,z1,z2,z5,z6,z1052]),(0,[z0,z1,z2,z1053,z5,z6]),(0,[z0,z1,z2,z4,z1009,z6]),(0,[z178,z40,z1,z2,z5,z6]),(0,[z50,z0,z2,z4,z5,z51]),(0,[z0,z1,z4,z5,z33,z212])]],
   [[(0,[z385,z0,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z1054,z6]),(0,[z0,z2,z8,z5,z6,z278]),(0,[z0,z1,z174,z106,z5,z6]),(0,[z1,z2,z4,z5,z1055,z6])],[(0,[z0,z205,z4,z5,z6,z33]),(0,[z0,z1056,z2,z4,z5,z6]),(0,[z0,z284,z350,z4,z5,z6])],[(0,[z1,z1013,z173,z4,z5,z6]),(0,[z39,z81,z2,z66,z5,z6]),(0,[z0,z1,z4,z5,z6,z1057])],[(0,[z0,z1,z2,z1058,z5,z6]),(0,[z178,z0,z1,z2,z5,z113])],[(0,[z0,z1,z2,z4,z5,z1059]),(0,[z0,z2,z4,z5,z6,z1060]),(0,[z0,z1,z15,z4,z5,z535])],[(0,[z14,z69,z2,z4,z29,z6]),(0,[z0,z1,z5,z6,z33,z305]),(0,[z0,z1,z1061,z4,z5,z6]),(0,[z50,z0,z100,z4,z5,z51]),(0,[z0,z1,z4,z5,z323,z33]),(0,[z0,z1062,z2,z4,z5,z6]),(0,[z0,z1,z1063,z4,z5,z6])],[(0,[z0,z1,z130,z4,z5,z33]),(0,[z0,z1,z2,z4,z5,z1064]),(0,[z0,z2,z4,z76,z5,z306]),(0,[z0,z2,z4,z5,z156,z6]),(0,[z0,z1,z2,z805,z5,z6]),(0,[z46,z0,z1,z4,z5,z33]),(0,[z0,z74,z15,z4,z5,z6])],[(0,[z39,z2,z271,z66,z5,z6]),(0,[z518,z0,z2,z4,z5,z51])]],
   [[(0,[z0,z1,z2,z1065,z5,z6]),(0,[z40,z1,z2,z762,z5,z6]),(0,[z0,z1,z946,z4,z5,z6]),(0,[z0,z1,z2,z769,z5,z6]),(0,[z0,z1,z2,z4,z5,z1066]),(0,[z0,z1,z4,z5,z333,z33]),(0,[z0,z1,z1067,z4,z5,z6]),(0,[z0,z1,z2,z5,z6,z776])],[(0,[z0,z1,z4,z5,z1068,z6]),(0,[z0,z72,z2,z4,z751,z6]),(0,[z0,z1,z2,z5,z764,z6]),(0,[z0,z1,z4,z5,z6,z1069])],[(0,[z91,z0,z2,z4,z219,z6]),(0,[z0,z1,z1070,z4,z5,z6]),(0,[z0,z72,z4,z19,z6,z33]),(0,[z0,z1,z2,z155,z764,z6])],[(0,[z0,z1071,z2,z4,z5,z6]),(0,[z0,z30,z753,z4,z5,z6]),(0,[z0,z284,z4,z5,z6,z33]),(0,[z0,z230,z317,z4,z5,z6]),(0,[z0,z1,z407,z102,z5,z20])],[(0,[z40,z1,z15,z187,z5,z6]),(0,[z0,z1,z2,z4,z5,z1072])],[(0,[z385,z0,z2,z4,z219,z6]),(0,[z0,z1,z4,z5,z160,z33]),(0,[z0,z1073,z2,z4,z5,z6])],[(0,[z14,z0,z2,z4,z5,z306]),(0,[z385,z0,z2,z4,z19,z6]),(0,[z0,z1,z1074,z4,z5,z6]),(0,[z815,z0,z1,z2,z4,z6]),(0,[z0,z1,z1075,z4,z5,z6]),(0,[z1076,z1,z2,z4,z5,z6])],[(0,[z0,z1,z4,z1077,z5,z6]),(0,[z125,z1,z678,z4,z5,z6]),(0,[z0,z1,z753,z4,z5,z6]),(0,[z1078,z1,z2,z4,z5,z6]),(0,[z0,z1,z1079,z4,z5,z6]),(0,[z1080,z1,z2,z4,z5,z6]),(0,[z139,z0,z284,z2,z4,z194])]],
   [[(0,[z0,z1,z2,z4,z1081,z6]),(0,[z0,z533,z184,z4,z5,z6]),(0,[z0,z42,z2,z4,z5,z233]),(0,[z0,z1,z2,z1082,z5,z6])],[(0,[z0,z566,z38,z4,z5,z6]),(0,[z75,z0,z61,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z1083]),(0,[z91,z0,z2,z76,z5,z6]),(0,[z1084,z1,z2,z4,z5,z6])],[(0,[z0,z1,z4,z5,z6,z1085]),(0,[z0,z1,z1086,z4,z5,z6]),(0,[z0,z1,z1087,z4,z5,z6]),(0,[z0,z1,z2,z106,z5,z6])],[(0,[z0,z72,z2,z4,z5,z306]),(0,[z91,z0,z2,z76,z5,z306]),(0,[z0,z1,z12,z4,z202,z6])],[(0,[z0,z2,z4,z5,z6,z1088]),(0,[z0,z1,z4,z5,z1089,z6]),(0,[z1,z2,z4,z5,z25,z716]),(0,[z0,z1,z4,z5,z135,z1090]),(0,[z0,z1,z1091,z4,z5,z6]),(0,[z0,z2,z4,z1092,z5,z6]),(0,[z44,z0,z45,z4,z52,z6]),(0,[z932,z0,z2,z4,z5,z6])],[(0,[z14,z69,z4,z5,z6,z33]),(0,[z148,z1,z95,z4,z5,z57]),(0,[z0,z230,z89,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z1093]),(0,[z0,z205,z15,z4,z5,z6]),(0,[z287,z94,z1,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z113]),(0,[z0,z1,z1094,z4,z5,z6]),(0,[z0,z836,z2,z4,z5,z6]),(0,[z0,z15,z4,z5,z156,z6])],[(0,[z1095,z0,z1,z4,z5,z6]),(0,[z1,z7,z1013,z4,z5,z6]),(0,[z0,z1,z1096,z4,z5,z6]),(0,[z0,z1,z929,z4,z5,z6]),(0,[z0,z2,z4,z5,z1097,z6])]],
   [[(0,[z0,z1,z1098,z4,z5,z6]),(0,[z0,z1,z1099,z4,z5,z6]),(0,[z0,z1,z100,z106,z5,z6]),(0,[z0,z1,z2,z102,z5,z510])],[(0,[z0,z1,z1100,z4,z5,z6]),(0,[z0,z1,z4,z1101,z5,z6]),(0,[z0,z15,z4,z5,z6,z278]),(0,[z44,z0,z1,z4,z159,z6]),(0,[z0,z1,z1102,z4,z5,z6]),(0,[z0,z2,z4,z5,z1103,z6])],[(0,[z40,z133,z1,z2,z5,z6]),(0,[z279,z1,z2,z4,z5,z6]),(0,[z0,z1,z1104,z4,z5,z6]),(0,[z0,z1,z685,z132,z5,z6])],[(0,[z0,z1,z1105,z4,z5,z6]),(0,[z23,z1,z4,z119,z56,z6]),(0,[z178,z0,z1,z15,z5,z6]),(0,[z0,z1106,z2,z4,z5,z6]),(0,[z143,z0,z1,z2,z5,z58]),(0,[z0,z1,z4,z1107,z5,z6])],[(0,[z385,z0,z2,z5,z538,z6]),(0,[z0,z1,z15,z5,z6,z305]),(0,[z1108,z0,z1,z4,z5,z6]),(0,[z941,z0,z2,z4,z5,z6]),(0,[z0,z1,z102,z5,z20,z21]),(0,[z0,z311,z166,z4,z5,z6])],[(0,[z0,z1,z162,z31,z5,z6])],[(0,[z0,z1,z2,z1109,z5,z6]),(0,[z24,z1,z2,z4,z5,z382]),(0,[z0,z1,z122,z5,z6,z305]),(0,[z0,z2,z4,z769,z5,z6]),(0,[z0,z1,z2,z315,z5,z51]),(0,[z0,z1,z15,z4,z5,z146]),(0,[z0,z284,z2,z243,z5,z6])],[(0,[z0,z1,z4,z1110,z5,z6]),(0,[z0,z1,z2,z4,z1111,z6]),(0,[z0,z1,z2,z5,z6,z1112]),(0,[z183,z0,z1,z15,z4,z5]),(0,[z1113,z0,z1,z2,z5,z6]),(0,[z610,z0,z1,z4,z5,z33]),(0,[z0,z72,z2,z4,z19,z6]),(0,[z0,z1,z15,z107,z155,z6]),(0,[z0,z1114,z2,z4,z5,z6])]],
   [[(0,[z0,z1,z2,z5,z6,z1115]),(0,[z75,z7,z61,z4,z5,z6]),(0,[z385,z472,z0,z4,z5,z6]),(0,[z0,z1,z4,z5,z6,z1116]),(0,[z0,z1,z1117,z4,z5,z6]),(0,[z50,z0,z2,z315,z5,z51]),(0,[z0,z284,z15,z4,z5,z6])],[(0,[z0,z1,z1118,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z726]),(0,[z0,z1,z4,z5,z47,z727])],[(0,[z1,z830,z2,z4,z5,z6]),(0,[z75,z0,z180,z4,z5,z6]),(0,[z0,z2,z4,z5,z6,z1119])],[(0,[z0,z2,z38,z4,z219,z6]),(0,[z1120,z0,z1,z2,z4,z5]),(0,[z0,z1,z4,z5,z6,z1121]),(0,[z385,z0,z4,z5,z6,z33]),(0,[z50,z0,z2,z4,z5,z726]),(0,[z1122,z1,z2,z4,z5,z6]),(0,[z203,z0,z1,z2,z108,z6])],[(0,[z0,z1,z2,z1123,z5,z6]),(0,[z1,z2,z1013,z4,z5,z6]),(0,[z0,z1,z4,z5,z6,z1124]),(0,[z1,z2,z4,z1125,z5,z6]),(0,[z0,z116,z2,z573,z5,z6]),(0,[z0,z42,z181,z4,z5,z28]),(0,[z0,z1126,z2,z4,z5,z6])],[(0,[z0,z1,z1127,z4,z5,z6]),(0,[z191,z830,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z1128]),(0,[z360,z1,z2,z4,z56,z6]),(0,[z0,z319,z4,z5,z6,z33]),(0,[z485,z0,z2,z4,z17,z6]),(0,[z0,z1,z4,z6,z33,z877])],[(0,[z14,z0,z384,z4,z5,z6]),(0,[z0,z1,z2,z5,z6,z1129]),(0,[z0,z1,z4,z1130,z5,z6])],[(0,[z0,z1,z1131,z4,z5,z6]),(0,[z287,z0,z4,z271,z5,z6]),(0,[z0,z1132,z2,z4,z5,z6]),(0,[z18,z0,z402,z4,z5,z6]),(0,[z0,z2,z76,z5,z51,z58]),(0,[z0,z1,z4,z5,z242,z33]),(0,[z827,z1,z2,z4,z5,z6]),(0,[z0,z1,z15,z882,z5,z6]),(0,[z668,z0,z1,z2,z108,z6]),(0,[z88,z0,z1,z89,z5,z58])]],
   [[(0,[z1,z7,z4,z5,z119,z6]),(0,[z178,z472,z0,z1,z5,z6]),(0,[z1133,z1,z2,z4,z5,z6]),(0,[z0,z1,z149,z4,z5,z135]),(0,[z0,z1134,z2,z4,z5,z6])],[(0,[z0,z1,z4,z5,z249,z33]),(0,[z23,z1,z2,z538,z56,z6]),(0,[z0,z1,z4,z5,z306,z931]),(0,[z500,z0,z2,z76,z5,z6]),(0,[z245,z0,z1,z782,z5,z6]),(0,[z0,z1,z4,z5,z6,z1135]),(0,[z511,z284,z2,z4,z5,z6])],[(0,[z14,z69,z15,z4,z5,z6]),(0,[z0,z1,z4,z5,z6,z1136]),(0,[z0,z1,z5,z538,z6,z33]),(0,[z0,z1,z2,z4,z5,z1137]),(0,[z0,z1138,z2,z4,z5,z6]),(0,[z492,z0,z1,z4,z5,z33]),(0,[z0,z1139,z2,z4,z5,z6])],[(0,[z0,z1,z1140,z4,z5,z6]),(0,[z91,z0,z2,z769,z5,z6]),(0,[z0,z1,z317,z4,z5,z6]),(0,[z88,z0,z1,z317,z5,z58])],[(0,[z0,z1,z4,z1110,z219,z6]),(0,[z183,z472,z0,z1,z4,z5]),(0,[z0,z30,z184,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z1141])],[(0,[z1142,z0,z1,z2,z5,z6]),(0,[z0,z1143,z2,z4,z5,z6]),(0,[z1144,z0,z2,z4,z5,z6]),(0,[z0,z1,z1145,z4,z5,z6]),(0,[z0,z319,z2,z8,z5,z6]),(0,[z692,z0,z1,z2,z5,z58]),(0,[z1,z2,z4,z5,z6,z852]),(0,[z0,z1,z15,z4,z5,z33]),(0,[z0,z1146,z2,z4,z5,z6])],[(0,[z0,z1147,z2,z4,z5,z6]),(0,[z0,z1,z2,z155,z117,z6]),(0,[z0,z1,z31,z782,z5,z6]),(1,[z0,z74,z2,z5,z58]),(0,[z0,z1,z2,z102,z5,z20])],[(0,[z0,z2,z4,z1148,z5,z6]),(0,[z0,z1,z4,z5,z1149,z6]),(0,[z1,z4,z5,z119,z79,z6]),(0,[z0,z2,z769,z76,z5,z6]),(0,[z203,z0,z1,z2,z764,z6])]],
   [[(0,[z0,z1,z2,z4,z29,z6]),(0,[z0,z1,z2,z5,z1150,z6]),(0,[z472,z0,z1,z4,z5,z113]),(0,[z397,z0,z1,z132,z5,z6]),(0,[z0,z1,z4,z5,z6,z1151])],[(0,[z0,z1,z4,z5,z264,z33]),(0,[z68,z2,z4,z5,z557,z6]),(0,[z0,z4,z5,z6,z278,z33]),(0,[z676,z0,z1,z4,z5,z6]),(0,[z133,z1,z4,z5,z6,z33])],[(0,[z0,z1,z2,z5,z538,z113]),(0,[z0,z1,z2,z1152,z5,z6]),(0,[z0,z1,z4,z35,z169,z33])],[(0,[z1153,z0,z1,z4,z5,z6]),(0,[z0,z1,z4,z5,z1154,z6])],[(0,[z0,z1,z2,z1155,z5,z6]),(0,[z0,z1,z1156,z4,z5,z6])],[(0,[z0,z1,z4,z219,z6,z33]),(0,[z0,z1,z2,z4,z709,z6]),(0,[z0,z1,z1157,z4,z5,z6]),(0,[z1,z2,z4,z5,z6,z729]),(0,[z0,z1,z32,z4,z26,z6]),(0,[z0,z230,z15,z4,z5,z6]),(0,[z0,z1,z1158,z4,z5,z6]),(0,[z0,z284,z2,z442,z5,z6]),(0,[z0,z1,z166,z243,z5,z6])],[(0,[z0,z1,z2,z4,z1159,z6]),(0,[z0,z1,z4,z5,z6,z1160]),(0,[z0,z1,z2,z4,z5,z1161]),(0,[z0,z1,z4,z5,z381,z33]),(0,[z94,z1,z4,z16,z6,z33]),(0,[z128,z676,z0,z4,z17,z6]),(0,[z0,z1,z1162,z4,z5,z6]),(0,[z0,z1,z350,z4,z5,z6]),(0,[z88,z0,z1,z15,z5,z58])],[(0,[z472,z0,z1,z4,z5,z6]),(0,[z0,z1,z8,z5,z6,z33]),(0,[z50,z0,z2,z106,z5,z51]),(0,[z50,z0,z15,z4,z5,z51])]],
   [[(0,[z68,z0,z384,z4,z5,z6]),(0,[z0,z1163,z2,z4,z5,z6]),(0,[z0,z1,z988,z4,z5,z6]),(0,[z0,z2,z4,z5,z6,z1164]),(0,[z500,z0,z2,z4,z5,z51]),(0,[z0,z1,z1165,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z1166]),(0,[z0,z2,z4,z19,z219,z6]),(0,[z68,z191,z15,z4,z5,z6]),(0,[z75,z1,z4,z425,z5,z6])],[(0,[z0,z319,z15,z4,z5,z6]),(0,[z0,z45,z2,z4,z5,z6]),(0,[z1167,z1,z2,z4,z5,z6]),(0,[z0,z311,z2,z4,z5,z6]),(0,[z724,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z854,z6])],[(0,[z0,z1,z2,z1168,z5,z6]),(0,[z0,z1,z4,z26,z854,z6]),(0,[z741,z0,z1,z5,z6,z33])],[(0,[z125,z705,z1,z4,z5,z6]),(1,[z1,z2,z762,z5,z6]),(0,[z385,z0,z2,z4,z5,z113]),(0,[z0,z1,z4,z5,z6,z1169]),(0,[z0,z319,z122,z4,z5,z6]),(0,[z0,z1,z1170,z4,z5,z6]),(0,[z0,z1,z4,z5,z6,z1171]),(0,[z1172,z0,z1,z4,z5,z6]),(0,[z0,z1,z4,z5,z1173,z6])],[(0,[z0,z42,z2,z4,z219,z6]),(0,[z0,z1174,z2,z4,z5,z6]),(0,[z0,z2,z4,z5,z6,z1175]),(0,[z148,z1,z2,z4,z5,z716]),(0,[z0,z1,z4,z5,z1176,z6]),(0,[z0,z1177,z2,z4,z5,z6]),(0,[z279,z1,z4,z5,z6,z33]),(0,[z0,z1,z243,z5,z6,z33]),(0,[z0,z1,z1178,z4,z5,z6])],[(0,[z0,z1179,z2,z4,z5,z6]),(0,[z0,z4,z199,z271,z5,z6]),(0,[z0,z1,z2,z315,z5,z6]),(0,[z0,z1,z2,z1180,z5,z6]),(0,[z0,z1,z15,z938,z5,z6])],[(0,[z0,z2,z4,z19,z699,z6]),(0,[z94,z1,z2,z4,z709,z6]),(0,[z871,z1,z2,z4,z5,z6])]],
   [[(0,[z0,z1,z4,z5,z6,z33]),(1,[z1,z1013,z4,z5,z6]),(0,[z0,z1,z2,z762,z5,z6]),(0,[z0,z1,z4,z5,z1181,z6]),(0,[z511,z1,z166,z4,z5,z6])],[(0,[z0,z1,z2,z5,z1182,z6]),(0,[z0,z1,z2,z1183,z5,z6]),(0,[z40,z1,z2,z5,z6,z151]),(0,[z0,z1,z947,z4,z5,z6]),(0,[z1184,z1,z2,z4,z5,z6])],[(0,[z0,z1185,z2,z4,z5,z6]),(0,[z0,z1186,z2,z4,z5,z6]),(0,[z0,z1,z1187,z4,z5,z6]),(0,[z0,z1,z1188,z4,z5,z6]),(0,[z0,z2,z4,z5,z17,z306]),(0,[z167,z1,z32,z4,z26,z6]),(1,[z0,z1,z2,z5,z776])],[(0,[z0,z1,z2,z4,z35,z626]),(0,[z0,z1,z4,z782,z5,z6])],[(0,[z0,z1,z1013,z4,z5,z6]),(0,[z0,z1,z1189,z4,z5,z6]),(0,[z1,z2,z187,z762,z5,z6]),(0,[z0,z116,z2,z4,z5,z306]),(0,[z0,z1,z100,z315,z5,z6])],[(0,[z0,z1190,z2,z4,z5,z6]),(1,[z0,z2,z769,z5,z6]),(0,[z0,z1,z4,z5,z6,z1191]),(0,[z1192,z1,z2,z4,z5,z6]),(0,[z0,z1,z4,z5,z6,z1193])],[(0,[z0,z2,z61,z4,z5,z6]),(0,[z125,z1,z173,z4,z5,z6]),(0,[z94,z1,z2,z4,z109,z6]),(0,[z222,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z5,z6,z1194]),(0,[z24,z1,z15,z4,z5,z25]),(0,[z133,z1,z15,z4,z5,z6])],[(0,[z0,z1,z4,z5,z6,z1195]),(0,[z0,z1196,z2,z4,z5,z6]),(0,[z0,z1,z4,z5,z534,z33]),(0,[z958,z0,z1,z4,z6,z33]),(0,[z0,z1126,z4,z5,z6,z33]),(0,[z883,z0,z1,z4,z5,z6])]],
   [[(0,[z0,z2,z707,z4,z5,z6]),(0,[z0,z1,z2,z8,z5,z6]),(0,[z0,z1,z2,z4,z5,z1197]),(0,[z24,z1,z122,z4,z5,z25]),(0,[z0,z1,z2,z1198,z5,z6]),(0,[z0,z1,z1199,z4,z5,z6]),(0,[z0,z4,z5,z6,z33,z984]),(0,[z0,z1,z1200,z4,z5,z6])],[(0,[z0,z1,z2,z1201,z5,z6]),(0,[z24,z1,z2,z4,z5,z190]),(0,[z0,z2,z4,z5,z6,z902])],[(0,[z0,z1,z2,z4,z5,z1202]),(0,[z1,z2,z4,z5,z79,z6]),(0,[z568,z0,z2,z4,z5,z51]),(0,[z0,z1,z2,z1203,z5,z6]),(0,[z0,z1,z2,z1204,z5,z6])],[(0,[z0,z1,z4,z5,z484,z33]),(0,[z1205,z0,z1,z4,z5,z6]),(0,[z0,z1,z106,z5,z6,z33]),(0,[z0,z2,z4,z5,z1206,z6])],[(0,[z1207,z0,z1,z2,z5,z6]),(0,[z0,z1,z166,z442,z5,z6])],[(0,[z0,z1,z4,z5,z6,z1208]),(0,[z0,z1,z2,z5,z1209,z6]),(0,[z0,z1,z4,z5,z6,z1090]),(0,[z167,z1,z4,z5,z6,z33]),(0,[z0,z1,z2,z4,z5,z727])],[(0,[z0,z1,z2,z4,z1210,z6]),(0,[z0,z2,z115,z4,z219,z6]),(0,[z0,z1,z95,z4,z5,z6]),(0,[z0,z2,z315,z5,z6,z51]),(0,[z0,z1,z782,z132,z5,z6]),(0,[z0,z1,z4,z1211,z5,z6])],[(0,[z40,z1,z2,z516,z5,z6]),(0,[z1212,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z35,z781])]],
   [[(0,[z0,z1,z4,z5,z33,z428]),(0,[z0,z1,z104,z4,z5,z6]),(0,[z0,z1,z1213,z4,z5,z6]),(0,[z279,z1,z2,z243,z5,z6]),(0,[z1214,z0,z1,z2,z5,z6])],[(0,[z725,z0,z1,z4,z5,z6]),(0,[z125,z1,z1013,z4,z5,z6]),(0,[z75,z1,z4,z5,z79,z6]),(0,[z24,z1,z4,z5,z25,z201]),(0,[z0,z180,z162,z4,z5,z6]),(0,[z1215,z1,z2,z4,z5,z6])],[(0,[z0,z1216,z2,z4,z5,z6]),(0,[z0,z1,z2,z5,z6,z903]),(0,[z0,z1,z104,z4,z5,z306]),(1,[z0,z2,z4,z751,z6]),(0,[z0,z1,z15,z4,z5,z101]),(0,[z0,z1217,z2,z4,z5,z6])],[(0,[z0,z1,z1218,z4,z5,z6]),(0,[z472,z0,z1,z5,z538,z6]),(0,[z0,z1,z4,z5,z357,z33]),(0,[z0,z1,z2,z243,z5,z6])],[(0,[z0,z1,z1219,z4,z5,z6]),(0,[z0,z42,z2,z4,z5,z28]),(0,[z1220,z1,z2,z4,z5,z6])],[(0,[z0,z1,z15,z4,z5,z6]),(0,[z0,z1,z581,z4,z5,z6]),(0,[z0,z1,z4,z5,z119,z6]),(0,[z81,z287,z0,z4,z5,z6]),(0,[z183,z0,z1,z4,z5,z33]),(0,[z91,z0,z2,z131,z5,z6]),(0,[z0,z1,z4,z5,z6,z1221]),(0,[z0,z1,z1222,z4,z5,z6])],[(0,[z0,z1,z1223,z4,z5,z6]),(0,[z0,z61,z4,z5,z6,z33]),(0,[z203,z0,z1,z2,z126,z6]),(0,[z0,z1,z1224,z4,z5,z6]),(0,[z0,z1,z2,z1225,z5,z6]),(0,[z0,z1,z4,z5,z6,z1226])],[(0,[z0,z1,z2,z1227,z5,z6]),(0,[z0,z1,z122,z4,z5,z6]),(0,[z0,z1,z2,z1228,z5,z6]),(0,[z0,z1,z2,z1229,z5,z6]),(1,[z1,z2,z4,z5,z716]),(0,[z676,z0,z38,z4,z5,z6]),(0,[z0,z72,z2,z4,z546,z6]),(0,[z0,z1,z15,z4,z5,z306])]]]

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
theorem pb0 : chunkB SB 1 ((bkA.flatten.flatten.drop 0).take 529) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb1 : chunkB SB 1 ((bkA.flatten.flatten.drop 529).take 531) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb2 : chunkB SB 1 ((bkA.flatten.flatten.drop 1060).take 176) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pbend : ((bkA.flatten.flatten.drop 1236)).isEmpty = true := by
  decide +kernel

theorem windowsB : windowsG (chunkB SB 1) bkA.flatten.flatten 0 [529, 531, 176] = true :=
  windowsG_cons pb0 (windowsG_cons pb1 (windowsG_cons pb2 (windowsG_nil pbend)))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc0 : chunkOK 5 ((bkB.flatten.drop 0).take 113).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc1 : chunkOK 5 ((bkB.flatten.drop 113).take 103).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc2 : chunkOK 5 ((bkB.flatten.drop 216).take 40).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pcend : ((bkB.flatten.drop 256)).isEmpty = true := by
  decide +kernel

theorem windowsC : windowsF 5 bkB.flatten 0 [113, 103, 40] = true :=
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

end PEqualNP.Outside.L_meta_88537

theorem PEqualNP.Outside.L_meta_88537 :
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4008372936 * 2 ^ 32 + 4007717376) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4008372936 * 2 ^ 32 + 4007717376) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_88537.solve