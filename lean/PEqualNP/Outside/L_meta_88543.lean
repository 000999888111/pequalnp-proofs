import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_88543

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
  Nat.testBit (4008372960 * 2 ^ 32 + 4006142144) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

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
  [(0x0100561b8cc38e3c#64 ++ 0x3f44fe7f9dc79e7c#64 : BitVec 128),
   (0x401930b8a0583685#64 ++ 0xffbb31b8e278ff8f#64 : BitVec 128),
   (0x80c2c1405780c15a#64 ++ 0xeec3c1c0ff80e3ff#64 : BitVec 128),
   (0x02ec01ed036d03e0#64 ++ 0x37fc01ff03ff03f0#64 : BitVec 128),
   (0x08f7ea0003b6f800#64 ++ 0x3bfffe0003fffc00#64 : BitVec 128),
   (0x04ffbdf6f8000000#64 ++ 0x3cfffffffc000000#64 : BitVec 128)]

def witness : Circuit :=
  ⟨[⟨.or, [0, 2]⟩, ⟨.and, [0, 3]⟩, ⟨.or, [7, 1]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [8, 10]⟩, ⟨.or, [9, 11]⟩, ⟨.and, [6, 10]⟩, ⟨.or, [13, 3]⟩, ⟨.and, [12, 14]⟩], 15⟩

def mkw (a b : BitVec 64) : W := a ++ b

def z0 : W := mkw 0x0100561b8cc38e3c 0x3f44fe7f9dc79e7c

def z1 : W := mkw 0x02ec01ed036d03e0 0x37fc01ff03ff03f0

def z2 : W := mkw 0x04ffbdf6f8000000 0x3cfffffffc000000

def z3 : W := mkw 0x08f7ea0003b6f800 0x3bfffe0003fffc00

def z4 : W := mkw 0x4011200020103001 0xc003000060006003

def z5 : W := mkw 0x401930b8a0583685 0xffbb31b8e278ff8f

def z6 : W := mkw 0x80c2c1405780c15a 0xeec3c1c0ff80e3ff

def z7 : W := mkw 0x0100420904c38e3c 0x0300000001c79e7c

def z8 : W := mkw 0x05fffffffcc38e3c 0x3ffffffffdc79e7c

def z9 : W := mkw 0x0dfffffffff7fe3c 0x3ffffffffffffe7c

def z10 : W := mkw 0x48f7fa10a3b6fc05 0xfbfffe00e3fffc0f

def z11 : W := mkw 0x02c801ed034903e0 0x26c001ff038003f0

def z12 : W := mkw 0x400810b8a0480685 0xee8301b8e200e38f

def z13 : W := mkw 0x000800a000080080 0x00b8018002380180

def z14 : W := mkw 0x411976bbacdbbebd 0xffffffffffffffff

def z15 : W := mkw 0x44ffbdfef8583685 0xfffffffffe78ff8f

def z16 : W := mkw 0x84ffbdf6fb004142 0xfcfffffffe006183

def z17 : W := mkw 0x82c2c14957edc3fa 0xefc3c1c0ffffe3ff

def z18 : W := mkw 0x02e4014503250160 0x0044004701870070

def z19 : W := mkw 0x010056128c828c1c 0x0800fe009c009c0c

def z20 : W := mkw 0x40113010a0103405 0xc8033000e000fc0f

def z21 : W := mkw 0x040815f6f8000000 0x3c44fffffc000000

def z22 : W := mkw 0x420811fda04907e5 0xc40001ffe00003ff

def z23 : W := mkw 0x0cffa9e473347000 0x00bb018062386000

def z24 : W := mkw 0x0000420004828818 0x3f44fe409dc79e7c

def z25 : W := mkw 0x88f7eb4057b6f95a 0xffffffc0ffffffff

def z26 : W := mkw 0x401920a020183081 0xc0bb018062386183

def z27 : W := mkw 0x4000000800583685 0xc30000000278ff8f

def z28 : W := mkw 0x88e6cb4057a6c95a 0xeec7cfc0ff87e3ff

def z29 : W := mkw 0x08e6ca0003a6c800 0x0044ce0001870000

def z30 : W := mkw 0x400810b8a0480685 0xc40001b8e000038f

def z31 : W := mkw 0x0011200000103000 0xffbb3180e278ff8f

def z32 : W := mkw 0x0100420004828c1c 0x0000000000009c0c

def z33 : W := mkw 0x411936bba85b3ea5 0x113c3e3f007f1c00

def z34 : W := mkw 0x040815f6f8000000 0x040001fffc000000

def z35 : W := mkw 0x0413bc12f8000000 0x0803fe00fc000000

def z36 : W := mkw 0x041bbdf6f8000000 0x0c03fffffc000000

def z37 : W := mkw 0x0800420003b6f800 0x0300000003fffc00

def z38 : W := mkw 0x00c2814050000000 0xeec3c1c0fe00e38f

def z39 : W := mkw 0x02000009006d02a0 0x01000000007f0000

def z40 : W := mkw 0x0100541b8cc1863c 0x2e40c07f9d80827c

def z41 : W := mkw 0x08352a0000363800 0x113c3e00007f1c00

def z42 : W := mkw 0x0000141288000000 0x3c44fe7f9c000000

def z43 : W := mkw 0x84fffdf6ff80c15a 0xfeffffffff80e3ff

def z44 : W := mkw 0x08f7ea0003b6f800 0x117cfe0001ff1c00

def z45 : W := mkw 0x45fffffffcdbbebd 0xffffffffffffffff

def z46 : W := mkw 0x04ffa9e470000000 0x00bb018060000000

def z47 : W := mkw 0x0000420000828800 0x3b44fe0001c79c00

def z48 : W := mkw 0x0100141b8c41063c 0x0400007f9c00027c

def z49 : W := mkw 0x80c2814053004142 0xc083018062006183

def z50 : W := mkw 0x82ee81ed536d43e2 0xf7ff01ff63ff63f3

def z51 : W := mkw 0x00c2814050000000 0x2cc3c1c0fc000000

def z52 : W := mkw 0x0011200000103000 0x1138300000781c00

def z53 : W := mkw 0x483d3ab8a07e3e85 0xffbf3fb8e27fff8f

def z54 : W := mkw 0x49fffebbaffffebd 0xffffffffffffffff

def z55 : W := mkw 0x08e6ca0003a6c800 0x3b44fe0001c79c00

def z56 : W := mkw 0x0300561b8fef8ffc 0x3f44fe7f9fff9ffc

def z57 : W := mkw 0x80c2c1405780c15a 0xc240c0401f80e3ff

def z58 : W := mkw 0x00f7e8000380c000 0x3afffe000380e000

def z59 : W := mkw 0x03ec57ff8fef8ffc 0x3ffcffff9fff9ffc

def z60 : W := mkw 0x800001405400015a 0xc40001c0fc0003ff

def z61 : W := mkw 0x02ec01ed036d03e0 0x04b801ff023803f0

def z62 : W := mkw 0x00ec00a8036c0280 0x37fc01b803ff0380

def z63 : W := mkw 0x08f7a80003347000 0x00bb000002386000

def z64 : W := mkw 0x0cffbdf6fb347000 0x3cfffffffe386000

def z65 : W := mkw 0x08e4420003b6f800 0x33fc000003fffc00

def z66 : W := mkw 0x0011200000103000 0x3bbb30000278fc00

def z67 : W := mkw 0x0000400004808018 0x0040c0401d800070

def z68 : W := mkw 0x81c2d75bdfc3cf7e 0xffc7ffffffc7ffff

def z69 : W := mkw 0x04ffbdf6fb240000 0x3fffffffffff0000

def z70 : W := mkw 0x0c13fe12f892f800 0x0803fe00fc00fc00

def z71 : W := mkw 0x88f7a94053347142 0xc0bb018062386183

def z72 : W := mkw 0x00e4014003240140 0x37fc01c003ff03f0

def z73 : W := mkw 0x05fffff7fc838838 0x3cfffffffd870070

def z74 : W := mkw 0x421930b9a37d37e5 0xffbb31b8e3ffffff

def z75 : W := mkw 0x800000005400001a 0xc0000000fc00000f

def z76 : W := mkw 0x0000400904c18238 0x3f44c07f9dc7827c

def z77 : W := mkw 0x0000020000020800 0x11043e0000471c00

def z78 : W := mkw 0x06ffbdfffb6d03e0 0x3fffffffffff03f0

def z79 : W := mkw 0x00ec15f688000000 0x3cfcffff9c000000

def z80 : W := mkw 0x00e4000903650220 0x37fc007f03ff0270

def z81 : W := mkw 0x010056128c828c1c 0x3c44fe7f9c009c0c

def z82 : W := mkw 0x88d3eb405792f95a 0xeec3ffc0ff80ffff

def z83 : W := mkw 0x04ee8de658000000 0x34fccfff1c000000

def z84 : W := mkw 0x08e6ca0003a6c800 0x33fcce0003ff0000

def z85 : W := mkw 0x022c00a4002c0080 0x0038000000380000

def z86 : W := mkw 0x84ffe9e47780c15a 0xeefbc1c0ff80e3ff

def z87 : W := mkw 0x80c2c3405782c95a 0xffc7ffc0ffc7ffff

def z88 : W := mkw 0x440815fef8480685 0xc40001fffc00038f

def z89 : W := mkw 0x4000000000183081 0xc000000002386183

def z90 : W := mkw 0x401920a020183081 0xeebb0180e238e38f

def z91 : W := mkw 0x00e4000003240000 0x33fc000003ff0000

def z92 : W := mkw 0x42fd31fda37d37e5 0xffff31ffe3ffffff

def z93 : W := mkw 0x00c2c0000780c018 0x2ec3c0409f80e27c

def z94 : W := mkw 0x441bbcbaf8583685 0xffbbffb8fe78ff8f

def z95 : W := mkw 0x80c2c0005780c01a 0xeac3c000ff80e00f

def z96 : W := mkw 0xc01931f8f45837df 0xffbb31f8fe78ffff

def z97 : W := mkw 0x0000000900410220 0x0300000001c70270

def z98 : W := mkw 0x80c2814053004142 0xee830180e200e38f

def z99 : W := mkw 0x04ffbdf6f8000000 0x10bf3fbf60000000

def z100 : W := mkw 0xc8fffbf8f7feffdf 0xfffffff8ffffffff

def z101 : W := mkw 0x0000000900410220 0x3744007f01c70270

def z102 : W := mkw 0x02e4014503250160 0x33fc004703ff0070

def z103 : W := mkw 0x0100161288020c04 0x00003e0000001c00

def z104 : W := mkw 0x022c00ad006d02a0 0x113c003f007f0000

def z105 : W := mkw 0x010046030c838838 0x0044ce471d870070

def z106 : W := mkw 0x0813ea000092f800 0x0803fe000000fc00

def z107 : W := mkw 0x000800a800480280 0x1138003800780000

def z108 : W := mkw 0x06ffbdf7fb250160 0x3cfffffffd870070

def z109 : W := mkw 0x02ec01ed006d02a0 0x35fc01ff007f0000

def z110 : W := mkw 0x02ec01ed036d03e0 0xffff01ffe3ffe3ff

def z111 : W := mkw 0x0100161b88430e24 0x3f043e3f80479e0c

def z112 : W := mkw 0x02000000032c01c0 0x0000000002380180

def z113 : W := mkw 0x0813ea0003b6f800 0x0b03fe0003fffc00

def z114 : W := mkw 0x060815fff84903e0 0x040001fffc0003f0

def z115 : W := mkw 0x0affebed03fffbe0 0x3fffffff03fffff0

def z116 : W := mkw 0x020801ed004903e0 0x040001ff000003f0

def z117 : W := mkw 0x48fffab8a3fefe85 0xffffffb8e3ffff8f

def z118 : W := mkw 0x0100161b88430e24 0x11043e3f00471c00

def z119 : W := mkw 0x8002c0005780c15a 0xca03c000ff80e3ff

def z120 : W := mkw 0x043d3cb6a8000000 0x103c3e3f00000000

def z121 : W := mkw 0x0afd2bed037f3be0 0x37fc3fff03ff1ff0

def z122 : W := mkw 0x053d3ebfa8430e24 0x113c3e3f00471c00

def z123 : W := mkw 0x401920a020183081 0xfbbb31806278fd83

def z124 : W := mkw 0x0000000000000000 0x2c830180e0000000

def z125 : W := mkw 0x4000000800583685 0x0100000000781c00

def z126 : W := mkw 0x030815ff8c4907fc 0x040001ff9c0003fc

def z127 : W := mkw 0x0cfffff6fbb6f800 0x3ffffffffffffc00

def z128 : W := mkw 0x00fd31f4a0000000 0x3cff31ffe0000000

def z129 : W := mkw 0x02ec01ed004903e0 0x34fc01ff000003f0

def z130 : W := mkw 0x84d3fd52ff80c15a 0xeec3ffc0ff80e3ff

def z131 : W := mkw 0x032c56bf8cef8ebc 0x3f7cfe7f9dff9e7c

def z132 : W := mkw 0x80dbf1f0f780c15a 0xfefbf1f8ff80e3ff

def z133 : W := mkw 0x42ec01ed037d37e5 0xf7fc01ff03ffffff

def z134 : W := mkw 0x80c2c1405780c15a 0x0040c0401d800070

def z135 : W := mkw 0x00e4420003a68800 0x3bfcfe0003ff9c00

def z136 : W := mkw 0x0900420907f7fe3c 0x0300000003fffe7c

def z137 : W := mkw 0x00c2c1400380c140 0x2ec3c1c00380e3f0

def z138 : W := mkw 0x041bbcb2f8000000 0x3cbbffb8fc000000

def z139 : W := mkw 0x4800420803fefe85 0xc300000003ffff8f

def z140 : W := mkw 0x0011200000103000 0x00bb000002386000

def z141 : W := mkw 0x84ffa9e473004142 0xc0bb018062006183

def z142 : W := mkw 0x09e6de1b8fe7ce3c 0x3f44fe7f9dc79e7c

def z143 : W := mkw 0x0cfffff6fba6c800 0x3cfffffffd870000

def z144 : W := mkw 0x0000000000000000 0xee830180e200e38f

def z145 : W := mkw 0x401930b8a0583685 0x1138303800781c00

def z146 : W := mkw 0x001934b2a8000000 0x3cfffffffc000000

def z147 : W := mkw 0x04f7bd56f8000000 0x0847fe47fc000000

def z148 : W := mkw 0x85ffffffffc3cf7e 0xffffffffffc7ffff

def z149 : W := mkw 0x0affa9ed037d73e0 0x37ff01ff03ff63f0

def z150 : W := mkw 0x02ec01ed036d03e0 0x117c007f01ff0070

def z151 : W := mkw 0x03ec15ff8f6d07fc 0x37fc01ff9fff03fc

def z152 : W := mkw 0x04ffa9e470000000 0x38ffff8060000000

def z153 : W := mkw 0x08f7ea0007b6f818 0x3ffffe409ffffe7c

def z154 : W := mkw 0x04ffbdfef8480280 0x3ffffffffe780380

def z155 : W := mkw 0x0000000000000000 0x2680018002000380

def z156 : W := mkw 0x43fd77ffafffbffd 0xffffffffffffffff

def z157 : W := mkw 0x05e6cf475c838838 0x0044ce471d870070

def z158 : W := mkw 0x09f7fe1b8ff7fe3c 0x3ffffe7f9ffffe7c

def z159 : W := mkw 0x0000000000000000 0xc8030000e000e00f

def z160 : W := mkw 0x800001405400015a 0xee8301c0fe00e3ff

def z161 : W := mkw 0x0000400004808018 0x0800c0009c00800c

def z162 : W := mkw 0x82eec1e457acc1da 0xeefbc1c0ffb8e3ff

def z163 : W := mkw 0x001930b0a0000000 0x3cbb31b8e0000000

def z164 : W := mkw 0x4100561b8cdbbebd 0xff44fe7f9fffffff

def z165 : W := mkw 0x800040000780c15a 0xc20000000380e3ff

def z166 : W := mkw 0x0cffebe473b6f800 0x3bffff8063fffc00

def z167 : W := mkw 0x00e4014400000000 0x0044004700000000

def z168 : W := mkw 0x401930b8a0583685 0xd93b3038e078fc0f

def z169 : W := mkw 0x00f7a80000000000 0x00bb000000000000

def z170 : W := mkw 0x02ec01ed036d03e0 0x11bc01bf027f0180

def z171 : W := mkw 0x80f7e9405780c15a 0xfeffffc0ff80e3ff

def z172 : W := mkw 0x022c00ad006d02a0 0x37bc01bf027f0380

def z173 : W := mkw 0x00c0000003000000 0x22c0000003800000

def z174 : W := mkw 0x00f7a80000000000 0x38fffe0000000000

def z175 : W := mkw 0x483d3ab8a07e3e85 0x113c3e38007f1c00

def z176 : W := mkw 0x0000000000000000 0x3444007f00000000

def z177 : W := mkw 0x0913fe128c92fc1c 0x0803fe009c00fc0c

def z178 : W := mkw 0x04ec15f6f8000000 0x34fc01fffc000000

def z179 : W := mkw 0x00c0014003000140 0x26c001c0038003f0

def z180 : W := mkw 0x043fbcb6f8000000 0x183ffe3ffc000000

def z181 : W := mkw 0x010056128c828c1c 0x2e40fe409d809e7c

def z182 : W := mkw 0x4000000800583685 0xef830180e278ff8f

def z183 : W := mkw 0x00c2c0000380c000 0x2ac3c0000380e000

def z184 : W := mkw 0x0000000000000000 0x3844fe0000000000

def z185 : W := mkw 0x002c00a400000000 0x103c003f00000000

def z186 : W := mkw 0x401930b9a05936a5 0xffff31ffe3ffffff

def z187 : W := mkw 0x410814bbac4906bd 0xc40001fffc0003ff

def z188 : W := mkw 0x820801ed544903fa 0xc40001fffc0003ff

def z189 : W := mkw 0x8002c0005480c01a 0xc803c000fc00e00f

def z190 : W := mkw 0x00f7bc1288000000 0x3cfffe7f9c000000

def z191 : W := mkw 0x000801e400000000 0x040001ff00000000

def z192 : W := mkw 0x40113010a0103405 0x0000300000001c00

def z193 : W := mkw 0x0413a80070000000 0x0003000060000000

def z194 : W := mkw 0x06e68d475b250160 0x0044ce471d870070

def z195 : W := mkw 0x06ffbdfff84903e0 0x3cfffffffc0003f0

def z196 : W := mkw 0x00f5200003343000 0x3bff300003fffc00

def z197 : W := mkw 0x00d3e0000390f000 0x3bfbf00003f8fc00

def z198 : W := mkw 0x401920a820583685 0xc3bb01806278ff8f

def z199 : W := mkw 0x08f7a80003347000 0x38fffe0002386000

def z200 : W := mkw 0x80c2c1405380c142 0xeac3c1806380e183

def z201 : W := mkw 0x00ec01e400000000 0x34fc01ff00000000

def z202 : W := mkw 0x00e4000003240000 0x0044000001870000

def z203 : W := mkw 0x40113010a0103405 0xfbbb3000e278fc0f

def z204 : W := mkw 0x82cac1ed57c9c3fa 0xeec3c1ffff80e3ff

def z205 : W := mkw 0x8200400907edc3fa 0xc300000003ffe3ff

def z206 : W := mkw 0x0aec43ed03fffbe0 0x37fc01ff03fffff0

def z207 : W := mkw 0x02ec01e503250160 0x34fc01ff01870070

def z208 : W := mkw 0x08f7aa0000363800 0x39fffe00007f1c00

def z209 : W := mkw 0x04e68d4658000000 0x2cc7cfc7fc000000

def z210 : W := mkw 0x0000101880400604 0x3f00303880409e0c

def z211 : W := mkw 0x48fffab8a3fefe85 0x3bfffe3803fffc00

def z212 : W := mkw 0x02000009036d03e0 0x0300000003ff03f0

def z213 : W := mkw 0x022c00ad036d03e0 0x133c003f03ff03f0

def z214 : W := mkw 0x02ec01ed036d03e0 0x03b8018003ff03f0

def z215 : W := mkw 0x89f7ff5bdff7ff7e 0xffffffffffffffff

def z216 : W := mkw 0x0000000000000000 0xc4000180e000038f

def z217 : W := mkw 0x8813ea005492f81a 0xc803fe00fc00fc0f

def z218 : W := mkw 0x80c2814053004142 0x0000000000000000

def z219 : W := mkw 0x0002800050000000 0x0803c000fc000000

def z220 : W := mkw 0x80e6c14057a4c15a 0xffffc1c0ffffe3ff

def z221 : W := mkw 0x82ee81e4532c41c2 0xc0bb018062386183

def z222 : W := mkw 0x000800a800480280 0x37b801b802780380

def z223 : W := mkw 0x0000400004808018 0x020000000180827c

def z224 : W := mkw 0x08f7a80003347000 0x33ff000003ff6000

def z225 : W := mkw 0x0000000000000000 0x2c40c0409c000000

def z226 : W := mkw 0x4100420904dbbebd 0xc300000003ffffff

def z227 : W := mkw 0x0000400004808018 0xeec3c1c0ff80e3ff

def z228 : W := mkw 0x00c29552d8000000 0x3cc7fffffc000000

def z229 : W := mkw 0x0000420900c38a20 0x3f44fe7f01c79e70

def z230 : W := mkw 0xc0d3f150f790f55f 0xeec3f1c0ff80ffff

def z231 : W := mkw 0x82eec1ed57edc3fa 0xffffc1ffffffe3ff

def z232 : W := mkw 0x400810b8a0480685 0x0000003800000000

def z233 : W := mkw 0x8002c0005480c01a 0xee83c180fe00e38f

def z234 : W := mkw 0x04ffbdf6fb000140 0x3effffffff8003f0

def z235 : W := mkw 0x02e4014403240140 0x0000000000000000

def z236 : W := mkw 0x8002c0005480c01a 0xee43c040fd80e27f

def z237 : W := mkw 0x04f7bc12f8000000 0x38fffe00fc000000

def z238 : W := mkw 0x0000000800400200 0x3700003800400200

def z239 : W := mkw 0x0000400004808018 0x2e40c0409d80827c

def z240 : W := mkw 0x080042000092f800 0x000000000000fc00

def z241 : W := mkw 0x4000000000103405 0xc00000000000fc0f

def z242 : W := mkw 0x00f7a94050000000 0x3cffffc0fc000000

def z243 : W := mkw 0x80c281405400015a 0xecc3c1c0fc0003ff

def z244 : W := mkw 0x06ffbdf6fb2c01c0 0x3cfffffffe380180

def z245 : W := mkw 0x0100420904c38e3c 0x3b44fe0001c79e7c

def z246 : W := mkw 0x44ffbdfef8480685 0xfcfffffffc00038f

def z247 : W := mkw 0x08e6ca0003b6f800 0x0344ce0003fffc00

def z248 : W := mkw 0x001930b0a0000000 0x1038303800000000

def z249 : W := mkw 0x0802ca000082c800 0x0000ce0000000000

def z250 : W := mkw 0x0000101980410624 0x3f44307f81c79e7c

def z251 : W := mkw 0x06fd3dffab6d03e0 0x37fc3fff03ff03f0

def z252 : W := mkw 0x80c2814053004142 0xecc3c1c0fe006183

def z253 : W := mkw 0x000800a9004902a0 0x37fc01ff03ff03f0

def z254 : W := mkw 0x0000000000000000 0x3b00300000409c00

def z255 : W := mkw 0x04ffbcb6a8000000 0x38fffe3f00000000

def z256 : W := mkw 0x02ec15ff8b6d03e0 0x3ffcffff9fff03f0

def z257 : W := mkw 0x0100141b8c41063c 0x3c44fe7f9c00027c

def z258 : W := mkw 0x8413fc12fc80c01a 0xc803fe00fc00e00f

def z259 : W := mkw 0x800001405400015a 0x000000401c000070

def z260 : W := mkw 0xc0dbf1f8f7d8f7df 0xfffbf1f8fff8ffff

def z261 : W := mkw 0x80c2c1405780c15a 0xc883c180fe00e18f

def z262 : W := mkw 0x04fffdf6fc808018 0x3efffffffd80827c

def z263 : W := mkw 0x80c2c1405780c15a 0x26c0c1c01f8003f0

def z264 : W := mkw 0x4413bc12f8103405 0xc803fe00fc00fc0f

def z265 : W := mkw 0x08356a0003b6f800 0x133c3e0003fffc00

def z266 : W := mkw 0x840815f6fc00015a 0xc40001fffc0003ff

def z267 : W := mkw 0x02ec01e4032c01c0 0x00b8018002380180

def z268 : W := mkw 0x401920a820583281 0xf7bb01b862786383

def z269 : W := mkw 0x0000000000000000 0x33b8000002780000

def z270 : W := mkw 0x80c2814053004142 0xe6c301c0638063f3

def z271 : W := mkw 0x84cad5f6ff80c15a 0xeec3c1ffff80e3ff

def z272 : W := mkw 0x401920a020183081 0x0038000000380000

def z273 : W := mkw 0x48f7ea0803fefe85 0xfbfffe0003ffff8f

def z274 : W := mkw 0x401930b0a0183081 0xfcbb31b8e2386183

def z275 : W := mkw 0x0000521880c28e04 0x3f44fe3881c79e0c

def z276 : W := mkw 0x80c2c1405780c15a 0x2ac3c0401f80e070

def z277 : W := mkw 0x09357e1b8cf7be3c 0x3f7cfe7f9dff9e7c

def z278 : W := mkw 0x8002c1405480c15a 0xcc03c1c0fc00e3ff

def z279 : W := mkw 0x80c2c1405780c15a 0xc28301806380e3ff

def z280 : W := mkw 0x401934baa8583685 0xfffffffffe78ff8f

def z281 : W := mkw 0x800041405480815a 0xee40c1c0fd8083ff

def z282 : W := mkw 0x0100141b8c41063c 0x3f00307f9c409e7c

def z283 : W := mkw 0x0000420000828800 0x0800fe0000009c00

def z284 : W := mkw 0x043d3cb6a8000000 0x3c7cfe7f9c000000

def z285 : W := mkw 0x02ffa9ed036d03e0 0x3fffffff03ff03f0

def z286 : W := mkw 0x40ffb8b8a0583685 0xffffffb8e278ff8f

def z287 : W := mkw 0x0100420104838838 0x0000000001870070

def z288 : W := mkw 0x02000009004903e0 0x00000000000003f0

def z289 : W := mkw 0x08f7ea000092f800 0x38fffe000000fc00

def z290 : W := mkw 0x04ee9df6f8000000 0x0444cffffc000000

def z291 : W := mkw 0x0000000000000000 0x2640004001800270

def z292 : W := mkw 0x08f7a80003347000 0x3bbb30000278fc00

def z293 : W := mkw 0x0000101880400604 0xff8331b8e240ff8f

def z294 : W := mkw 0x441935fef8583685 0xffbb31fffe78ff8f

def z295 : W := mkw 0x04e68d4658000000 0x0044ce471c000000

def z296 : W := mkw 0x08f7fe128bb6f800 0x3ffffe7f9ffffc00

def z297 : W := mkw 0x48ffeaa023bef881 0xfbffff8063fffd83

def z298 : W := mkw 0x88f7eb4053b6f942 0xfbffff8063fffd83

def z299 : W := mkw 0x80eec1e45780c15a 0xfeffc1ffff80e3ff

def z300 : W := mkw 0x0ae6cb4503a7c960 0x0044ce4701870070

def z301 : W := mkw 0x000040000380c000 0x020000000380e000

def z302 : W := mkw 0x84e6cd465f80c15a 0xeec7cfc7ff80e3ff

def z303 : W := mkw 0x400800a020080081 0xc000018060000183

def z304 : W := mkw 0x41117612ac92bc1d 0xc803fe00fc00fc0f

def z305 : W := mkw 0x88e6cb4057a6c95a 0x0044ce401d870070

def z306 : W := mkw 0x001930b8a0400604 0x3fbb31b8e0409e0c

def z307 : W := mkw 0x02ec01e5032d01e0 0x00fc01c703bf01f0

def z308 : W := mkw 0x40fd30b8a37c3685 0xffff31b8e3ffff8f

def z309 : W := mkw 0x040814b6a8000000 0x0000003f00000000

def z310 : W := mkw 0x08f7ea0003b6f800 0x03bb000003fffc00

def z311 : W := mkw 0x0a00420903fffbe0 0x0300000003fffff0

def z312 : W := mkw 0x8002c0005480c01a 0x0000c0001c000000

def z313 : W := mkw 0x04f7ad4658000000 0x38fffe471c000000

def z314 : W := mkw 0x401930b8a0583685 0xd53831b8e0781f8f

def z315 : W := mkw 0x02ee81ed536d03e0 0x3fffc1ffffff03f0

def z316 : W := mkw 0x0000420000828800 0x0300000001c79c00

def z317 : W := mkw 0x80c2c1405780c15a 0x2e40c0409d80827c

def z318 : W := mkw 0x0013a80000000000 0x0803fe0000000000

def z319 : W := mkw 0x0000000000000000 0x2a8300000200e000

def z320 : W := mkw 0x041935f6f8000000 0x3cbb31fffc000000

def z321 : W := mkw 0x04ffbdf6f8000000 0xfefffffffe00e38f

def z322 : W := mkw 0x8002800050004002 0xc003000060006003

def z323 : W := mkw 0x0413bc12f8000000 0x3c47fe7ffc000000

def z324 : W := mkw 0x0100561a8cc28e1c 0x3f00fe389c409e0c

def z325 : W := mkw 0x401930b8a0480685 0xfcbb31b8e000038f

def z326 : W := mkw 0x05e6df5fdcc38e3c 0x3f44fe7f9dc79e7c

def z327 : W := mkw 0x80c281405700415a 0xc48301c0fe0063ff

def z328 : W := mkw 0x0100561b8cc38e3c 0x0c00fe7f9c009e7c

def z329 : W := mkw 0xc013f010f490f41f 0xc803f000fc00fc0f

def z330 : W := mkw 0x0837ea0000b6f800 0x193ffe00007ffc00

def z331 : W := mkw 0x0300420907ef8ffc 0x0300000003ff9ffc

def z332 : W := mkw 0x04240c0608000000 0x00040e0700000000

def z333 : W := mkw 0x0000000800400604 0x0300000000409e0c

def z334 : W := mkw 0x401972b8a0dabe85 0xffffffb8e3ffff8f

def z335 : W := mkw 0xc01bf0b8f4d8f69f 0xffbbf1b8fe78ff8f

def z336 : W := mkw 0x80c2d552df80c15a 0xfec7ffffff80e3ff

def z337 : W := mkw 0x0000000003000140 0x02000000038003f0

def z338 : W := mkw 0x0af7eb4503b7f960 0x3bfffe4703fffc70

def z339 : W := mkw 0x0100161b8c430e3c 0x15043e7f9c471e7c

def z340 : W := mkw 0x81c2c34957c3cf7e 0xefc3c1c0ffc7ffff

def z341 : W := mkw 0x04e6894450000000 0x0000000000000000

def z342 : W := mkw 0x0000040208000000 0x0044ce471c000000

def z343 : W := mkw 0x44ffbdf6f8103405 0xfcfffffffc00fc0f

def z344 : W := mkw 0x481972b8a3fefe85 0xffbb31b8e3ffff8f

def z345 : W := mkw 0x0100141b88410624 0x0000003f00000000

def z346 : W := mkw 0x0200000103250160 0x0000000001870070

def z347 : W := mkw 0x04ffbdf6f8000000 0x08bbff80fc000000

def z348 : W := mkw 0x05ffbffff8430e24 0x3dfffffffc471c00

def z349 : W := mkw 0x022c00ad006d02a0 0x377c007f01ff0270

def z350 : W := mkw 0x020801ed036d03e0 0x070001ff03ff03f0

def z351 : W := mkw 0x80c2c0000780c15a 0xeac3c0000380e3ff

def z352 : W := mkw 0x001930b0a0000000 0xfebb31b8e200e38f

def z353 : W := mkw 0x08352a0000363800 0x3bbf3e00027ffc00

def z354 : W := mkw 0x020801e4000801c0 0x0000018000000180

def z355 : W := mkw 0x04ffade678000000 0x00ffcfc77c000000

def z356 : W := mkw 0x40001010a0000405 0xc0000000e000000f

def z357 : W := mkw 0x400810b8a0480685 0xf7b801b8e278038f

def z358 : W := mkw 0x043d3df6f8000000 0x143c3ffffc000000

def z359 : W := mkw 0x04fffff6f8828800 0x3ffffffffdc79c00

def z360 : W := mkw 0x0000000000000000 0x2e0000008000820c

def z361 : W := mkw 0x0200014500010160 0x0000004700000070

def z362 : W := mkw 0x001930b8a0480280 0x3fbb31b8e2780380

def z363 : W := mkw 0x02fd31fda36d03e0 0x3fff31ffe3ff03f0

def z364 : W := mkw 0x0000101880400604 0x1100303800401c00

def z365 : W := mkw 0x032c16bf886f0ea4 0x113c3e3f007f1c00

def z366 : W := mkw 0x0000101080000000 0x3c00303880000000

def z367 : W := mkw 0x800041405780c15a 0xc60001c0ff80e3ff

def z368 : W := mkw 0x00f7a80000103000 0x3bfffe000278fc00

def z369 : W := mkw 0x01c2d75bdcc38e3c 0x3fc7fffffdc79e7c

def z370 : W := mkw 0x050815fffc41063c 0x040001fffc00027c

def z371 : W := mkw 0x8000014050000142 0xc000018060000183

def z372 : W := mkw 0x06ffa9e4732c01c0 0x00bb018062380180

def z373 : W := mkw 0x02e4014d036d03e0 0x0344004703ff03f0

def z374 : W := mkw 0x02000009036d03e0 0x3744007f03ff03f0

def z375 : W := mkw 0x0000000000000000 0xc20000000200e38f

def z376 : W := mkw 0x8100561b8fc3cf7e 0xff44fe7f9fc7ffff

def z377 : W := mkw 0x40113018a0583685 0xcb033000e278ff8f

def z378 : W := mkw 0xc4fffdfeffd8f7df 0xfffffffffff8ffff

def z379 : W := mkw 0x0000000800480280 0x0300000002780380

def z380 : W := mkw 0x401930b8a0583685 0x37b831b802781f80

def z381 : W := mkw 0x0000000000000000 0x0000000000000000

def z382 : W := mkw 0x000810b880480684 0x3fb831b882789f8c

def z383 : W := mkw 0x03e4575f8fe78f7c 0x3f44fe7f9dc79e7c

def z384 : W := mkw 0x80c2c1405780c15a 0xc0c3c1c07f8061f3

def z385 : W := mkw 0x84e6cd465f80c15a 0x0044ce471d800070

def z386 : W := mkw 0x00c2c0000380c000 0x0040c00001800000

def z387 : W := mkw 0x0100020900430e24 0x0100000000471c00

def z388 : W := mkw 0x04113c12a8000000 0x00003e0000000000

def z389 : W := mkw 0x01e4561b8fe78e3c 0x3ffcfe7f9fff9e7c

def z390 : W := mkw 0x02eec1ed03edc3e0 0x3fffc1ff03ffe3f0

def z391 : W := mkw 0x401930b0a0183485 0xc8bb3180e238fd8f

def z392 : W := mkw 0x09e6ce030fa7c838 0x0044ce471d870070

def z393 : W := mkw 0x00c2c2000382c800 0x3bc7fe0003c7fc00

def z394 : W := mkw 0x0835280000343000 0x0038000000380000

def z395 : W := mkw 0x83eed7ffdfefcffe 0xffffffffffffffff

def z396 : W := mkw 0x4000101880583685 0xff0030388278ff8f

def z397 : W := mkw 0x00c2800000000000 0x28c3c00000000000

def z398 : W := mkw 0x00c0014903410360 0x37c401ff03c703f0

def z399 : W := mkw 0x0100561b88c38e24 0x3b44fe3f01c79c00

def z400 : W := mkw 0x02e4014503250160 0x26c401c7038703f0

def z401 : W := mkw 0x0efffffffbfffbe0 0x3ffffffffffffff0

def z402 : W := mkw 0x063d3cbfa86d02a0 0x113c3e3f007f0000

def z403 : W := mkw 0x400800a800583685 0xf7b801b80278ff8f

def z404 : W := mkw 0x0100561b8cc38e3c 0x1144fe7f1dc71c70

def z405 : W := mkw 0x0000501884c0861c 0x3f40f0789dc09e7c

def z406 : W := mkw 0x0000000900410220 0x0400007f00000270

def z407 : W := mkw 0x0100420904c38e3c 0x3744007f01c79e7c

def z408 : W := mkw 0x411934bbac5936bd 0xffbb31fffe78ffff

def z409 : W := mkw 0x08ffeaa803fefa80 0x3fffffb803ffff80

def z410 : W := mkw 0x0024000000240000 0x113c0000007f0000

def z411 : W := mkw 0x88f7ea0007b6f95a 0xfbfffe0003ffffff

def z412 : W := mkw 0x42ec11fda36d07e5 0xf7fc01ffe3ff03ff

def z413 : W := mkw 0x8affebed57fffbfa 0xffffffffffffffff

def z414 : W := mkw 0x0000014050000000 0x040001c0fc000000

def z415 : W := mkw 0x02ec43ed03ef8be0 0x3ffcffff03ff9ff0

def z416 : W := mkw 0x05ffbdfffc41063c 0x3cfffffffc00027c

def z417 : W := mkw 0x80c2c1405780c15a 0xc440c1c0fd8003ff

def z418 : W := mkw 0x010000090441063c 0x000000000000027c

def z419 : W := mkw 0x44ffbdf6f8183081 0xfcfffffffe386183

def z420 : W := mkw 0x88f7ea0057b6f81a 0xfbfffe00fffffc0f

def z421 : W := mkw 0x421931fda05937e5 0xffbb31ffe278ffff

def z422 : W := mkw 0x03ec43ed07ef8ffc 0x37fc01ff03ff9ffc

def z423 : W := mkw 0x800040000780c15a 0xee40c0409f80e3ff

def z424 : W := mkw 0x09f7ee030fb7f838 0x3bfffe471ffffc70

def z425 : W := mkw 0x00ec01e403240000 0x37fc01ff03ff0000

def z426 : W := mkw 0x411972b9a4dbbebd 0xffbb31b8e3ffffff

def z427 : W := mkw 0x80c2c1405780c15a 0xc843c040fd80e07f

def z428 : W := mkw 0x0800420003a6c800 0x0000000001870000

def z429 : W := mkw 0x4813fa10a092fc05 0xc803fe00e000fc0f

def z430 : W := mkw 0x0100420904c38e3c 0x2f40c0409dc79e7c

def z431 : W := mkw 0x02ec00ad036d02a0 0x33fc003f03ff0000

def z432 : W := mkw 0x06ffa9ed736d03e0 0x37ff01ff63ff03f0

def z433 : W := mkw 0x46ffbdfffb7d37e5 0xffffffffffffffff

def z434 : W := mkw 0x050857fffcc38e3c 0x3f44fffffdc79e7c

def z435 : W := mkw 0x08f7e80003b4f000 0x2afbc00003b8e000

def z436 : W := mkw 0x04ffbdf6f8103000 0x3ffffffffe78fc00

def z437 : W := mkw 0x02e4014d03650360 0x3744007f01c70270

def z438 : W := mkw 0x8100420907c3cf7e 0xc300000003c7ffff

def z439 : W := mkw 0x0111761b8cd3be3c 0x3ffffe7f9ffffe7c

def z440 : W := mkw 0x00113010a0000000 0x08033000e0000000

def z441 : W := mkw 0x04d3bd52f8000000 0x2cc3ffc0fc000000

def z442 : W := mkw 0x4111761bacd3be3d 0xff47fe7ffdc7fe7f

def z443 : W := mkw 0x02ec01e4032c01c0 0x34fc01ff02380180

def z444 : W := mkw 0x0011301880503604 0x3fbb30388278fe0c

def z445 : W := mkw 0x0100460b0cc38a38 0x3744ce7f1dc70270

def z446 : W := mkw 0x88f7eb4057b6f95a 0x3bfffe401ffffc70

def z447 : W := mkw 0x0000101880400604 0x040000388000020c

def z448 : W := mkw 0x82ec41ed07edc3fa 0xf7fc01ff03ffe3ff

def z449 : W := mkw 0x08f7fa1883f6fe04 0x3ffffe3883fffe0c

def z450 : W := mkw 0x08f7aa0003367800 0x11bf3e00027f7c00

def z451 : W := mkw 0x0000141b88410220 0x3f44fe7f9dc70270

def z452 : W := mkw 0x44ffb9fcf0583685 0xffbb31b8e278ff8f

def z453 : W := mkw 0x0224000500250020 0x0004000700070000

def z454 : W := mkw 0x48ffb8b8a37c7685 0xffbb31b8e278ff8f

def z455 : W := mkw 0x401930b8a0583685 0x3dbb31b8e0781c00

def z456 : W := mkw 0x0aeecbed03efcbe0 0x37fccfff03ff03f0

def z457 : W := mkw 0x0000141288000000 0x10043e3f00000000

def z458 : W := mkw 0x80cac1e857c8c3da 0xfffbc1f8fff8e3ff

def z459 : W := mkw 0x8cfffff6ffb6f95a 0xffffffffffffffff

def z460 : W := mkw 0x001162000092b800 0x3bfffe0003fffc00

def z461 : W := mkw 0x010046030c838838 0x3b44fe471dc79c70

def z462 : W := mkw 0x0000101080000404 0x0800300080009c0c

def z463 : W := mkw 0x04ffbdfef8400604 0x3ffffffffc409e0c

def z464 : W := mkw 0x01c2d61b8fc3ce3c 0x3fc7fe7f9fc7fe7c

def z465 : W := mkw 0x44ffbdfef8583685 0x3dfffffffc781c00

def z466 : W := mkw 0x040801e470000000 0x0000018060000000

def z467 : W := mkw 0x00c801e8034803c0 0x37f801f803f803f0

def z468 : W := mkw 0x0bffffff8ffffffc 0x3fffffff9ffffffc

def z469 : W := mkw 0x0513fe12fc828c1c 0x0803fe00fc009c0c

def z470 : W := mkw 0x82ec01ed576d03fa 0xf7fc01ffffff03ff

def z471 : W := mkw 0x08f7ea0003b6f800 0xffffff80e3ffff8f

def z472 : W := mkw 0x0affa9e4033c71c0 0x00bb018002386180

def z473 : W := mkw 0x08f52a0003363800 0x33fc3e0003ff1c00

def z474 : W := mkw 0x0100561b8cc38e3c 0xffc7ffffffc7ffff

def z475 : W := mkw 0x08ffebe403b6f800 0x3fffffff03fffc00

def z476 : W := mkw 0x481bfab8a0dafe85 0xffbbffb8e278ff8f

def z477 : W := mkw 0x08f7ea0003a6c800 0x38fffe0001870000

def z478 : W := mkw 0x00c2c0000380c000 0xeec3c180e380e38f

def z479 : W := mkw 0x0800020000363800 0x01000000007f1c00

def z480 : W := mkw 0x443d3cbea8583685 0xffbf3fbfe278ff8f

def z481 : W := mkw 0xc0dbb1f8f35877c7 0xffbb31b8e278ff8f

def z482 : W := mkw 0x84ffbdf6fc00015a 0xfcfffffffc0003ff

def z483 : W := mkw 0x08356a0000b6b800 0x3b7cfe0001ff9c00

def z484 : W := mkw 0x0000141288000000 0x0800fe009c000000

def z485 : W := mkw 0x401930b8a0583685 0xc4bb01b8e238638f

def z486 : W := mkw 0x0002c0000080c000 0x0803c0000000e000

def z487 : W := mkw 0x0813ea000092f800 0x3bbbfe000278fc00

def z488 : W := mkw 0x08c2c20003b6f800 0x2bc3c00003fffc00

def z489 : W := mkw 0x84fffdf6fc80c01a 0xfcfffffffc00e00f

def z490 : W := mkw 0x0035280000000000 0x103c3e0000000000

def z491 : W := mkw 0x800000000400015a 0xc0000000000003ff

def z492 : W := mkw 0x40dbf0b8a3d8f685 0xfffbf1b8e3f8ff8f

def z493 : W := mkw 0x02ec41ed07ed83f8 0x3ffcc1ff9fff83fc

def z494 : W := mkw 0x80c2c1405480c01a 0xecc3c1c0fc00e00f

def z495 : W := mkw 0x81c2d75bdfc3cf7e 0x3f44fe7f9dc79e7c

def z496 : W := mkw 0x08f7ea0003b6f800 0x08bbfe000238fc00

def z497 : W := mkw 0x010856bb8ccb8ebc 0x3ffcffff9fff9ffc

def z498 : W := mkw 0x08f7eb4003b6f940 0x3fffffc003fffff0

def z499 : W := mkw 0x0000561288828800 0x3f44fe7f9dc79c00

def z500 : W := mkw 0x8000000003004142 0xc000000002006183

def z501 : W := mkw 0x0cffbff6f8363800 0x3dfffffffc7f1c00

def z502 : W := mkw 0x043d3cb6a8000000 0x3cbf3fbfe0000000

def z503 : W := mkw 0x0813a80000107000 0x0003000000006000

def z504 : W := mkw 0x00ec01ed00410220 0x37fc01ff01c70270

def z505 : W := mkw 0x08f7eb4053b6f800 0x3fffffc0fffffc00

def z506 : W := mkw 0x00ffb8b0a0000000 0x3cffffb8e0000000

def z507 : W := mkw 0x04ffbdf6f8000000 0x107cfe7f1c000000

def z508 : W := mkw 0x0811620003b6f800 0x3bbb300003fffc00

def z509 : W := mkw 0x07ffffffffef8ffc 0x3fffffffffff9ffc

def z510 : W := mkw 0x401930b8a0583685 0xd1bb31b862787d83

def z511 : W := mkw 0x8100155bdc41077e 0xc40001fffc0003ff

def z512 : W := mkw 0x0ce6cf465ba6c800 0x0044ce471d870000

def z513 : W := mkw 0x04ffb9f4f0000000 0x3cbb31b8e0000000

def z514 : W := mkw 0x42fd21ed237d33e1 0xf7ff01ff63ff63f3

def z515 : W := mkw 0x010056128c828c1c 0x3b44fe009dc79c0c

def z516 : W := mkw 0x001930b0a0103000 0x3fbb31b8e278fc00

def z517 : W := mkw 0x04fffdf6fb80c000 0x3effffffff80e000

def z518 : W := mkw 0x40113018a0503605 0xff033038e040fe0f

def z519 : W := mkw 0x0100060308030820 0x00040e0700070000

def z520 : W := mkw 0x010056138c838c3c 0x0844fe479d879c7c

def z521 : W := mkw 0x000810b0a0000000 0x040001b8e0000000

def z522 : W := mkw 0x0000000004000018 0x040000409c00027c

def z523 : W := mkw 0x04ffa9e470000000 0x34ff01ff60000000

def z524 : W := mkw 0x401930b8a0583685 0x3f38303880789e0c

def z525 : W := mkw 0x04001412f8000000 0x00000000fc000000

def z526 : W := mkw 0xc0c2c14857d8f7df 0xefc3c1c0fff8ffff

def z527 : W := mkw 0x053d7ebfacc38e3c 0x3f7cfe7f9dc79e7c

def z528 : W := mkw 0x42fd31fca37c37c5 0xffbb31b8e278ff8f

def z529 : W := mkw 0x00f7a80003240000 0x3bfffe0003ff0000

def z530 : W := mkw 0x401930b8a0583685 0xcc0331b8e000ff8f

def z531 : W := mkw 0x0011200000000000 0x38bb300000000000

def z532 : W := mkw 0x0c3d3eb6a8363800 0x113c3e3f007f1c00

def z533 : W := mkw 0x06ee8def5b6d03e0 0x37fccfff1fff03f0

def z534 : W := mkw 0x00e6880000000000 0x0044ce0000000000

def z535 : W := mkw 0x04fd3df6a8000000 0x34fc3fff00000000

def z536 : W := mkw 0x09f7fe1b8bf7fe24 0x3bfffe3f03fffc00

def z537 : W := mkw 0x401930b0a0103405 0xfcbb31b8e000fc0f

def z538 : W := mkw 0x000054128c808018 0x3e44fe7f9d80827c

def z539 : W := mkw 0x0000000003240000 0x0300000003ff0000

def z540 : W := mkw 0x0913fe1b8cd3fe3c 0x3f47fe7f9dc7fe7c

def z541 : W := mkw 0x0000000000103000 0x030000000278fc00

def z542 : W := mkw 0x0100460b0cc38e3c 0x0344ce471dc79e7c

def z543 : W := mkw 0x001920a800583280 0x3fbb31b80278ff80

def z544 : W := mkw 0x410856bbaccb8ebd 0xff44fffffdc79fff

def z545 : W := mkw 0x00e6c00003a4c000 0x3bffc00003ffe000

def z546 : W := mkw 0x84fffdf6ff80c15a 0x3cfffffffd800070

def z547 : W := mkw 0x80c041400780c15a 0xe6c001c00380e3ff

def z548 : W := mkw 0x0cf7ef465bb6f800 0x3bfffe471ffffc00

def z549 : W := mkw 0x0513fe1bfcc38e3c 0x3f47fe7ffdc79e7c

def z550 : W := mkw 0x400810b8a0480685 0xff0031b8e0409f8f

def z551 : W := mkw 0x04e69d56d8000000 0x3c44fe7f9c000000

def z552 : W := mkw 0x02fd21ed037d33e0 0x3fff31ff03fffff0

def z553 : W := mkw 0x00c2814050000000 0x0083018060000000

def z554 : W := mkw 0x020801ed004903e0 0x374401ff01c703f0

def z555 : W := mkw 0x0a3d2aad007f3aa0 0x113c3e3f007f1c00

def z556 : W := mkw 0x020800ad004902a0 0x0000003f00000000

def z557 : W := mkw 0x02e40009036d03e0 0x33fc000003ff03f0

def z558 : W := mkw 0x443d3cbea8583685 0x113c3e3f00781c00

def z559 : W := mkw 0x00ec01e400000000 0x00b8018000000000

def z560 : W := mkw 0x00c0014003000140 0x0040004001800070

def z561 : W := mkw 0x0100521984c38e3c 0x3f00303881c79e7c

def z562 : W := mkw 0x04ca95f6f8000000 0x2cc3c1fffc000000

def z563 : W := mkw 0x010046030c838838 0x2e44ce479d87827c

def z564 : W := mkw 0x04ffbdfff8410220 0x3ffffffffdc70270

def z565 : W := mkw 0x03ec47ef0fef8bf8 0x37fccfff1fff03f0

def z566 : W := mkw 0x0cfffeb6abb6f800 0x3bfffe3f03fffc00

def z567 : W := mkw 0x00c2800003004000 0x0083000002006000

def z568 : W := mkw 0x82e6c14557a5c17a 0xeec7c1c7ff87e3ff

def z569 : W := mkw 0x09f7ea0907f7fe3c 0x3bfffe0003fffe7c

def z570 : W := mkw 0x80c2c1405780c15a 0x2cc3c1c0fd800070

def z571 : W := mkw 0x08fffab0a3b6f800 0x3fffffb8e3fffc00

def z572 : W := mkw 0x401930b8a0583685 0xd33830380278ff8f

def z573 : W := mkw 0x80d3e1405790f15a 0xfffbf1c0fff8ffff

def z574 : W := mkw 0x01ec57ff8cc38e3c 0x3ffcffff9dc79e7c

def z575 : W := mkw 0x06ffbdfff86d02a0 0x3dfffffffc7f0000

def z576 : W := mkw 0x00e4000000000000 0x30fc000000000000

def z577 : W := mkw 0x022c01ed006d03e0 0x153c01ff007f03f0

def z578 : W := mkw 0x0813ea000092f800 0x3b47fe0001c7fc00

def z579 : W := mkw 0x00ee81e450000000 0x3cffc1fffc000000

def z580 : W := mkw 0x423d30bda07d36a5 0xffbf31bfe27fff8f

def z581 : W := mkw 0xc00811f8f44807df 0xc40001f8fc0003ff

def z582 : W := mkw 0x00c0014000000000 0x24c001c000000000

def z583 : W := mkw 0x86fffdffffedc3fa 0xffffffffffffe3ff

def z584 : W := mkw 0x800040000780c15a 0xee830180e380e3ff

def z585 : W := mkw 0x800040000480c01a 0xc00000000000e00f

def z586 : W := mkw 0xc0cad1f8f7c8c7df 0xeec3c1f8ff80e3ff

def z587 : W := mkw 0x0000400000808000 0x2a40c00001808000

def z588 : W := mkw 0x08112a0000123800 0x00003e0000001c00

def z589 : W := mkw 0x08f7ea0003b6f800 0x0847fe000187fc00

def z590 : W := mkw 0x88c2c34057b6f95a 0xefc3c1c0ffffffff

def z591 : W := mkw 0x02ec01ed036d03e0 0x044401ff018703f0

def z592 : W := mkw 0x8100575bdcc38f7e 0xff44fffffdc79fff

def z593 : W := mkw 0x40fd31fca0583685 0xffff31ffe278ff8f

def z594 : W := mkw 0x030857ff8ccb8ffc 0x3f44ffff9dc79ffc

def z595 : W := mkw 0x0affeaad03fffaa0 0x3bfffe3f03fffc00

def z596 : W := mkw 0x0400054658000000 0x000000471c000000

def z597 : W := mkw 0x010056138c838838 0x3c44fe7f9d870070

def z598 : W := mkw 0x000800a000000000 0x34b801b800000000

def z599 : W := mkw 0x01c0575b8fc38f7c 0x3fc4ffff9fc79ffc

def z600 : W := mkw 0x08d3ea000392f800 0x2ac3fe000380fc00

def z601 : W := mkw 0x0000000000000000 0x3344000001c70000

def z602 : W := mkw 0x00c2c14054808018 0x2ec3c1c0fd80827c

def z603 : W := mkw 0x4afffbfda3ffffe5 0xffffffffe3ffffff

def z604 : W := mkw 0x42000009037d37e5 0xc300000003ffffff

def z605 : W := mkw 0x0900561b8ff7fe3c 0x3f44fe7f9ffffe7c

def z606 : W := mkw 0x08240a0000260800 0x00040e0000070000

def z607 : W := mkw 0x0000000100010020 0x0044004701870070

def z608 : W := mkw 0x08f7ea0003b6f800 0x00ffce0003bf6000

def z609 : W := mkw 0x02ec01ec036c03c0 0x37b801b802780380

def z610 : W := mkw 0x8800420007b6f95a 0xc300000003ffffff

def z611 : W := mkw 0x42fd31fda37d37e5 0x37fc31ff03ff1ff0

def z612 : W := mkw 0x08e6ca0003a6c800 0x2ac7ce000387e000

def z613 : W := mkw 0x81c2d752df82cd5e 0xeec3ffc0ff80ffff

def z614 : W := mkw 0x40d931f8a35837c5 0xfffb31f8e3f8ffff

def z615 : W := mkw 0x02ec01e4032c01c0 0x33fc018003ff0180

def z616 : W := mkw 0x011976bbacc38e3c 0x3ffffffffdc79e7c

def z617 : W := mkw 0x00c0014003000140 0x0080018002000180

def z618 : W := mkw 0x00dbb1f0f0000000 0x3cfbf1f8fc000000

def z619 : W := mkw 0x04028c0258000000 0x0000ce001c000000

def z620 : W := mkw 0x81c2c7435f83c97a 0xeec7cfc7ff87e3ff

def z621 : W := mkw 0x0100561b8cc38e3c 0x1904fe3f9c479c0c

def z622 : W := mkw 0x0011200000103000 0x080330000000fc00

def z623 : W := mkw 0x0000141a88400604 0x3f44fe7f9c409e0c

def z624 : W := mkw 0xc01970b8a7d8f7df 0xffbb31b8e3f8ffff

def z625 : W := mkw 0x0100141b8c41063c 0x3744007f9dc7027c

def z626 : W := mkw 0x0000420000828800 0x0044ce0001870000

def z627 : W := mkw 0x0cf7fe12fbb6f800 0x3bfffe00fffffc00

def z628 : W := mkw 0xc000400807d8f7df 0xc300000003f8ffff

def z629 : W := mkw 0x4cfffffefbfefe85 0xffffffffffffff8f

def z630 : W := mkw 0x08f7ea0903f7fa20 0x3ffffe7f03fffe70

def z631 : W := mkw 0x010004030c010038 0x000000471c000070

def z632 : W := mkw 0x00c2814050000000 0x0040c0401c000000

def z633 : W := mkw 0xc2fff1fdf7fdf7ff 0xfffff1ffffffffff

def z634 : W := mkw 0x44ffa9e470183081 0xc0bb018062386183

def z635 : W := mkw 0x0800000003347000 0x0000000002386000

def z636 : W := mkw 0x88f7e94057b4f15a 0xeefbc1c0ffb8e3ff

def z637 : W := mkw 0x48ffa8a0233c7081 0xc0bb018062386183

def z638 : W := mkw 0x0000000000000000 0xc083018062006183

def z639 : W := mkw 0x01f7fe1b8cc38e3c 0x3ffffe7f9dc79e7c

def z640 : W := mkw 0x4000000800480685 0xc00000000000038f

def z641 : W := mkw 0x00f7ea0000828800 0x3bfffe0001c79c00

def z642 : W := mkw 0x043d28a420000000 0x0038000000000000

def z643 : W := mkw 0x82e6c14557a5c17a 0x0044c0471d870070

def z644 : W := mkw 0x0000141288000000 0x0400007f9c000000

def z645 : W := mkw 0x423d30bda07d36a5 0x113c303f007f1c00

def z646 : W := mkw 0x001920a020000000 0x00bb018060000000

def z647 : W := mkw 0x09353e1b88773e24 0x113c3e3f007f1c00

def z648 : W := mkw 0xc0dbe1e07798f1db 0xeefbc1c0ffb8e3ff

def z649 : W := mkw 0x800040000780c15a 0x0000000001800070

def z650 : W := mkw 0x82eec1ed57edc3fa 0x37fcc1ff1fff03f0

def z651 : W := mkw 0x02ec11fd836d07e4 0x3ffc31ff83ff9ffc

def z652 : W := mkw 0x00c0014003000140 0xeec301c0e380e3ff

def z653 : W := mkw 0x8102d61bdcc3ce3e 0xff47fe7ffdc7fe7f

def z654 : W := mkw 0x0100561b8cc38e3c 0x0444ce7f9d87027c

def z655 : W := mkw 0x411976bbacdbbebd 0x3f7cfe7f9dff9e7c

def z656 : W := mkw 0x00c0414007808158 0x2ec0c1c09f8083fc

def z657 : W := mkw 0x05fffff6fc828c1c 0x3cfffffffc009c0c

def z658 : W := mkw 0x80c2d158d7c0c75e 0xffc3f1f8ffc0ffff

def z659 : W := mkw 0x00ffa9e400000000 0x3cffffff00000000

def z660 : W := mkw 0x0100561b8cc38e3c 0x13043e3f01c79e7c

def z661 : W := mkw 0x411936bba85b3ea5 0xffbf3fbfe27fff8f

def z662 : W := mkw 0x0cfffff6f892f800 0x3cfffffffc00fc00

def z663 : W := mkw 0x010046020c828818 0x0000ce001c000000

def z664 : W := mkw 0x00c2c1405380c000 0x2ec3c1c0ff80e000

def z665 : W := mkw 0x00e4000003240000 0x00b8000002380000

def z666 : W := mkw 0x80c2c14957c1c37a 0xffc7c1ffffc7e3ff

def z667 : W := mkw 0x04ffbdf6f8000000 0x04bb01fffc000000

def z668 : W := mkw 0x08e6880003244000 0x0000000000000000

def z669 : W := mkw 0x06ec15fffb6d03e0 0x37fc01ffffff03f0

def z670 : W := mkw 0x4011200800583685 0xfbbb30000278ff8f

def z671 : W := mkw 0x81c2d55bdfc1c77e 0xeec3c1ffff80e3ff

def z672 : W := mkw 0x00ec01e403000140 0x36fc01ff038003f0

def z673 : W := mkw 0x02c00149036d03e0 0x27c001c003ff03f0

def z674 : W := mkw 0x010014128c00041c 0x000000009c00000c

def z675 : W := mkw 0x0100561b8cc38e3c 0x0700007f9dc79e7c

def z676 : W := mkw 0x0100161b88430e24 0x3d44fe7f9c471c00

def z677 : W := mkw 0x401970b8a4d8b69d 0xfffbf1f8fff8ffff

def z678 : W := mkw 0x0100561b8cc38e3c 0x0b00fe009dc79e7c

def z679 : W := mkw 0x411976baacdabe9d 0xffbbffb8fe78ff8f

def z680 : W := mkw 0xc0dba1e0731871c3 0xc0bb018062386183

def z681 : W := mkw 0x8102d612dc82cc1e 0xc803fe00fc00fc0f

def z682 : W := mkw 0xc1dbf7fbffdbffff 0xffffffffffffffff

def z683 : W := mkw 0x00c2814053000140 0x2ec3c1c0ff8003f0

def z684 : W := mkw 0x000800a800480280 0x040001b800000380

def z685 : W := mkw 0x020800a9036d03e0 0x37b801b803ff03f0

def z686 : W := mkw 0x09f7fe128fb6fc1c 0x3bfffe009ffffc0c

def z687 : W := mkw 0x81c2c7435f83c97a 0x0044ce471d870070

def z688 : W := mkw 0x02ec01e4032c01c0 0x26f801c003b803f0

def z689 : W := mkw 0x04ffa9e470000000 0x2cfbc1c0fc000000

def z690 : W := mkw 0x0000014000000140 0x040001c0000003f0

def z691 : W := mkw 0x42fd21e4233c31c1 0xc0bb018062386183

def z692 : W := mkw 0x40113010a0103405 0xee833180e200ff8f

def z693 : W := mkw 0x0000000900410220 0x1104003f00470000

def z694 : W := mkw 0x03e447470fa78978 0x0044ce471d870070

def z695 : W := mkw 0x80c001405700015a 0xe6c001c0ff8003ff

def z696 : W := mkw 0x0800420003b6f800 0x3b44fe0003fffc00

def z697 : W := mkw 0x0af7ea0903fffbe0 0x3bfffe0003fffff0

def z698 : W := mkw 0x020801ed004903e0 0x37b801ff027803f0

def z699 : W := mkw 0x000800a800480280 0xffbb01b8e278e38f

def z700 : W := mkw 0x400810b8a0583685 0xc70001b8e278ff8f

def z701 : W := mkw 0x40dbb1f8f0583685 0xfffbf1f8fe78ff8f

def z702 : W := mkw 0x0affebe403bef9c0 0x3bffff8003fffd80

def z703 : W := mkw 0x401930b8a0583685 0x3bbb30380278fc00

def z704 : W := mkw 0x03ec17ff8b6f0fe4 0x37fc3fff03ff1ff0

def z705 : W := mkw 0x0100161b88430e24 0x37443e7f01c71e70

def z706 : W := mkw 0x00ec01ec00480280 0x37fc01ff02780380

def z707 : W := mkw 0x88f7ea0003b6f942 0xfbfffe0003fffd83

def z708 : W := mkw 0x0613bc1bfb6d03e0 0x0b03fe00ffff03f0

def z709 : W := mkw 0x08f7ea0003b6f800 0x13bf3e0003fffc00

def z710 : W := mkw 0x800001405400015a 0xc48301c0fe0063ff

def z711 : W := mkw 0x04ffbdf6fb240140 0x3fffffffffff03f0

def z712 : W := mkw 0x88352b405436395a 0xd53c3fc0fc7f1fff

def z713 : W := mkw 0x08f56a0003b6f800 0x33fc3e0003fffc00

def z714 : W := mkw 0x822ec0ad54edc2ba 0xd93fc03ffc7fe00f

def z715 : W := mkw 0x88f7eb4057b6f95a 0xfbffff8063ffffff

def z716 : W := mkw 0x89e6cf435fa7c97a 0x0044ce471d870070

def z717 : W := mkw 0xc100420907dbffff 0xc300000003ffffff

def z718 : W := mkw 0x88f7eb4057b6f95a 0x117cfe401dff1c70

def z719 : W := mkw 0x00e4434007a68958 0x3ffcffc09fff9ffc

def z720 : W := mkw 0x02ec01ed006d02a0 0x37fc01ff01ff0270

def z721 : W := mkw 0x8002c1405780c15a 0xce03c1c0ff80e3ff

def z722 : W := mkw 0x800041405780c15a 0xee8301c0ff80e3ff

def z723 : W := mkw 0x09f7bc1b8f75763c 0x04bb007f9e38627c

def z724 : W := mkw 0x03ec57f68fae8ddc 0x08b8ff809e389d8c

def z725 : W := mkw 0x80c2c3405782c95a 0xefc3c1c0ffc7ffff

def z726 : W := mkw 0x06ffbdf6fb2c01c0 0x3fffffffffff0180

def z727 : W := mkw 0x00ffbcb2a8000000 0x3cfffffffc000000

def z728 : W := mkw 0x44e68d4e58583685 0xc344ce471e78ff8f

def z729 : W := mkw 0x020801ed004903e0 0x37fc01ff03ff03f0

def z730 : W := mkw 0x411934bba85936a5 0xffbb31bfe278ff8f

def z731 : W := mkw 0x80c281405700415a 0xecc3c1c0fe0063ff

def z732 : W := mkw 0x88f7eb4053b6f942 0xffffff80e3ffff8f

def z733 : W := mkw 0x8002c0005780c15a 0xee83c180ff80e3ff

def z734 : W := mkw 0x88f7eb4057b6f81a 0xffffffc0fffffc0f

def z735 : W := mkw 0x040815f6f8000000 0x0c00fffffc000000

def z736 : W := mkw 0x0011301880503604 0xffbb31b8e278ff8f

def z737 : W := mkw 0x00c801e9034903e0 0x37fc01ff03ff03f0

def z738 : W := mkw 0x02ec01ed036d03e0 0x13bc01bf03ff03f0

def z739 : W := mkw 0x411966a32c9bb8b9 0xc0ffcfc77fbf61f3

def z740 : W := mkw 0x80e6c1405780c15a 0xfeffc1c0ff80e3ff

def z741 : W := mkw 0x401930b0a0183485 0xfcbb31b8e238fd8f

def z742 : W := mkw 0x0011220000123800 0x3bbf3e00027ffc00

def z743 : W := mkw 0x04f7bd56f8000000 0x3c47fe7ffc000000

def z744 : W := mkw 0x043fbcb6f8000000 0x3c7ffe7ffc000000

def z745 : W := mkw 0x8100561b8cc3ce3e 0xff44fe7f9dc7fe7f

def z746 : W := mkw 0xc0dbf1f8f7d8f7df 0x1178f0781df81c70

def z747 : W := mkw 0x84ffbdf6fb004142 0xfeffffffff8063f3

def z748 : W := mkw 0x00ffa9e450000000 0x3cfffffffc000000

def z749 : W := mkw 0x04ffbdf6f8000000 0x18bfffbffc000000

def z750 : W := mkw 0x8cffbdf6fb347142 0xfcfffffffe386183

def z751 : W := mkw 0x04ffbdf6fb240000 0x3cfffffffe380000

def z752 : W := mkw 0x0011220000123800 0x113c3e00007f1c00

def z753 : W := mkw 0x02ec01ed036d03e0 0x04fc01ff03bf03f0

def z754 : W := mkw 0x88f7eb4053b6f942 0xffffffc063fffff3

def z755 : W := mkw 0x04ffbdf6f8000000 0x04ffcffffc000000

def z756 : W := mkw 0x44ffbdf6f8183485 0xfcfffffffe38fd8f

def z757 : W := mkw 0x001934b2a8000000 0x3c7cfe7f9c000000

def z758 : W := mkw 0x040a9df6f8000000 0x0400cffffc000000

def z759 : W := mkw 0x0000141288000000 0x0c00fe7f9c000000

def z760 : W := mkw 0x022c00ad036d03e0 0x113c003f01ff0070

def z761 : W := mkw 0x0cf7ea0073b6f800 0x3bfffe0063fffc00

def z762 : W := mkw 0x00fd35f6a8000000 0x3cfffffffc000000

def z763 : W := mkw 0x0000141288000000 0x3cc7fffffc000000

def z764 : W := mkw 0x8002c1405480c15a 0xee83c1c0fe00e3ff

def z765 : W := mkw 0x40113010a0103405 0xffbb3180e278ff8f

def z766 : W := mkw 0x010056138c838c3c 0x3c44fe7f9d879c7c

def z767 : W := mkw 0x00ec01e403240140 0x37fc01ff03ff03f0

def z768 : W := mkw 0x401930b8a0583685 0xffff31ffe278ff8f

def z769 : W := mkw 0x011176128c92bc1c 0x0803fe009c00fc0c

def z770 : W := mkw 0x88e6cb4057a6c95a 0xffc7ffc0ffc7ffff

def z771 : W := mkw 0x401930b8a0583685 0xffffffb8e278ff8f

def z772 : W := mkw 0x82ee81ed536d43e2 0x37fc01ff03ff03f0

def z773 : W := mkw 0x00c015528b000140 0x3ec4ffff9f8003f0

def z774 : W := mkw 0x00f5620003b6b800 0x3bfffe0003fffc00

def z775 : W := mkw 0x0100420907c38f7c 0x0300000003c79ffc

def z776 : W := mkw 0x03ec43ed07ef8ffc 0x03b8018003ff9ffc

def z777 : W := mkw 0x0813ea000092f800 0x3bfffe0003fffc00

def z778 : W := mkw 0x08f7eb4003b6f800 0x3fffffc003fffc00

def z779 : W := mkw 0x06ffbdf6fb240140 0x3cfffffffc000000

def z780 : W := mkw 0x04029c12d8000000 0x3c44fe7f9c000000

def z781 : W := mkw 0x8cffa9e473347142 0xc0bb018062386183

def z782 : W := mkw 0x410814bba84906a5 0xc40001bfe000038f

def z783 : W := mkw 0x0c0857f6fbb6f800 0x070001fffffffc00

def z784 : W := mkw 0x8002c1405480c15a 0xee43c1c0fd80e3ff

def z785 : W := mkw 0x84ffbdf6fb004142 0xfefffffffe00e38f

def z786 : W := mkw 0x04ffbdf6f8000000 0x3ffffffffe780000

def z787 : W := mkw 0x0100561b8cc38e3c 0x3ffcfe7f9fff9e7c

def z788 : W := mkw 0x08f52b4003363940 0x37fc3fc003ff1ff0

def z789 : W := mkw 0x44ffbdf6f8103001 0xfcfffffffc006003

def z790 : W := mkw 0x81c2975bdb434f66 0xd1873fbf62477d83

def z791 : W := mkw 0x04241c1688000000 0x3c44fe7f9c000000

def z792 : W := mkw 0x0300420907ef8bf8 0x0300000003ff03f0

def z793 : W := mkw 0x0000141288000404 0x3c44fe7f9c009c0c

def z794 : W := mkw 0x04ffbdf6f8000000 0xfcfffffffc00e00f

def z795 : W := mkw 0x0000141288000000 0x0444ce7f9c000000

def z796 : W := mkw 0x04ffbdf6f8000000 0x3c7cfe7f9c000000

def z797 : W := mkw 0x0300420904ef8ebc 0x0300000001ff9e7c

def z798 : W := mkw 0x44ffbdf6f8103405 0xfffffffffe78fc0f

def z799 : W := mkw 0x04ffbdf6f8000000 0x0c47fffffc000000

def z800 : W := mkw 0x00e4014903650360 0x37fc01ff03ff03f0

def z801 : W := mkw 0x02ec01ed036d03e0 0x3ffcc1ff9fff03f0

def z802 : W := mkw 0x00ec01ed004902a0 0x37fc01ff03ff03f0

def z803 : W := mkw 0x08f7aa0003367800 0x39fffe00027f7c00

def z804 : W := mkw 0x48eedab8a3eece85 0xc444cfb8e187038f

def z805 : W := mkw 0x000056128c828818 0x3f44fe7f9dc79e7c

def z806 : W := mkw 0x0100561b8cc38e3c 0xff47fe7ffdc7fe7f

def z807 : W := mkw 0x0100460b0cc38a38 0x3f44fe7f1dc79e70

def z808 : W := mkw 0x80c2c14057a4c15a 0xefc3c1c0ffffe3ff

def z809 : W := mkw 0x0837ea0000b6f800 0x3b7ffe0001fffc00

def z810 : W := mkw 0x04ca95f6f8000000 0x3cc7fffffc000000

def z811 : W := mkw 0x401930b8a0583685 0xfffb31f8e3f8ffff

def z812 : W := mkw 0x410814bba84906a5 0x0000003f00000000

def z813 : W := mkw 0x4100420904cb8ebd 0xc300000001c79fff

def z814 : W := mkw 0x80c2c1405780c15a 0xca83c180ff80e3ff

def z815 : W := mkw 0x0000420000828800 0x3bfcfe0003ff9c00

def z816 : W := mkw 0x08f7eb4053b6f800 0x3bfffe401ffffc00

def z817 : W := mkw 0x401930b0a0183485 0xfbbb3180e278fd8f

def z818 : W := mkw 0x08f7aa0003363800 0x3bfffe0003ff1c00

def z819 : W := mkw 0x88356a0007b6f95a 0xd33c3e0003ffffff

def z820 : W := mkw 0x410814bbac4906bd 0x0400007f9c00027c

def z821 : W := mkw 0x0100561b8cc38e3c 0x1544fe7f9dc71e7c

def z822 : W := mkw 0x04ffbdf6f8000000 0x3efffffffe00e000

def z823 : W := mkw 0x84ffbdf6fb004142 0x3cfffffffc000000

def z824 : W := mkw 0x88f7eb4057b6f95a 0x3ffffe409ffffe7c

def z825 : W := mkw 0x800281405400415a 0xc40301c0fc0063ff

def z826 : W := mkw 0x04ffbdf6f8000000 0xfcfffffffe006183

def z827 : W := mkw 0x0a1bebed00dbfbe0 0x0c03ffff0000fff0

def z828 : W := mkw 0x4cffbdf6fb3c7081 0xfcfffffffe386183

def z829 : W := mkw 0x08f7aa0003367800 0x33ff3e0003ff7c00

def z830 : W := mkw 0x44ffbdf6f8103405 0x3cfffffffc001c00

def z831 : W := mkw 0x02ee81ed536d03e0 0xffffc1ffffffe3ff

def z832 : W := mkw 0x44ffbdf6f8183081 0x3cfffffffc380000

def z833 : W := mkw 0x04001412f8000000 0x3c44fe7ffc000000

def z834 : W := mkw 0x02ec01ed036d03e0 0x3fff01ffe3ff03f0

def z835 : W := mkw 0x84ffbdf6f8004002 0xfcfffffffc006003

def z836 : W := mkw 0x04ee9df6f8000000 0x2cc7cffffc000000

def z837 : W := mkw 0x08f7ea0003b6f800 0x0bbbfe0003fffc00

def z838 : W := mkw 0x06ffbdf6fb2c01c0 0x3effffffffb803f0

def z839 : W := mkw 0x42f53155a3353565 0xc8473047e187fc7f

def z840 : W := mkw 0x04ffbdf6f8000000 0x3ffffffffdc70000

def z841 : W := mkw 0x04ffbdf6fb343000 0x3ffffffffffffc00

def z842 : W := mkw 0x0024000900650220 0x377c007f01ff0270

def z843 : W := mkw 0x08356a0004b6b818 0x3f7cfe409dff9e7c

def z844 : W := mkw 0x0cffbdf6fb347000 0x3fffffffffff6000

def z845 : W := mkw 0x020800a9036d03e0 0x37fc01ff03ff03f0

def z846 : W := mkw 0x00f7ea0003a68800 0x3bfffe0003ff9c00

def z847 : W := mkw 0x08356a0000b6b800 0x133c3e0001ff9c00

def z848 : W := mkw 0x88c2c34057a6c95a 0xeec3c1c0ff87e3ff

def z849 : W := mkw 0x05ffebed74c38e3c 0x03bb018061c79e7c

def z850 : W := mkw 0x0cffbdf6fb244000 0x3cfffffffc000000

def z851 : W := mkw 0x04ee9df6f8000000 0x0044ce7f1c000000

def z852 : W := mkw 0x08f7eb4007b6f958 0x3fffffc09ffffffc

def z853 : W := mkw 0x88f7ea0057b6f81a 0xfffffe40fffffe7f

def z854 : W := mkw 0x0effa9e4733c71c0 0x00bb018062386180

def z855 : W := mkw 0x8100420904c38f7e 0xc300000001c79fff

def z856 : W := mkw 0x04e69d56d8000000 0x0444ce7f9c000000

def z857 : W := mkw 0x043fbcb6f8000000 0x103cfe3f1c000000

def z858 : W := mkw 0x0100561b8cc38e3c 0x0c44fe7f9d879e7c

def z859 : W := mkw 0x02ec01ed036d03e0 0xf7fc01ff03ffe3ff

def z860 : W := mkw 0x043d3df6f8000000 0x3c7cfffffc000000

def z861 : W := mkw 0x043fbcb6f8000000 0x3cbfffbffc000000

def z862 : W := mkw 0x022c00ad006d02a0 0x133c003f01ff0270

def z863 : W := mkw 0x08352a0000363800 0x3b3c3e00007f9c00

def z864 : W := mkw 0x08352a0000363800 0x39bf3e00007f1c00

def z865 : W := mkw 0x0100420904c38e3c 0x3b00300001c79e7c

def z866 : W := mkw 0x0100420904c38a38 0x0300000001c70270

def z867 : W := mkw 0xc4ffbdf6fb1871c3 0xfcfffffffe386183

def z868 : W := mkw 0x000814b2a8000000 0x3c44fffffc000000

def z869 : W := mkw 0x88f7eb4057b6f95a 0xfbffffc07ffffdf3

def z870 : W := mkw 0x421930bda05936a5 0xffbb31bfe278ff8f

def z871 : W := mkw 0x04ffbdf6f8103000 0xfffffffffe78ff8f

def z872 : W := mkw 0x06ee89ed536d03e0 0x37fc01ff03ff03f0

def z873 : W := mkw 0x022c00ad006d02a0 0x117c007f01ff0070

def z874 : W := mkw 0x84e6c9445780c15a 0xeec3c1c0ff80e3ff

def z875 : W := mkw 0x82ec01ed536d03e2 0xf7fc01ff63ff03f3

def z876 : W := mkw 0x0100561b8cc38e3c 0x3744fe7f1dc71e70

def z877 : W := mkw 0x00ec00a9036d02a0 0x37fc01ff03ff03f0

def z878 : W := mkw 0x0100420907e78e3c 0x0300000003ff9e7c

def z879 : W := mkw 0x0000420904c38a38 0x3f44fe7f9dc79e7c

def z880 : W := mkw 0x02ec01ed036d03e0 0x07b801ff03ff03f0

def z881 : W := mkw 0x04ffbdf6fb240000 0x3cfffffffd870000

def z882 : W := mkw 0x401930b8a0583685 0xffff31b8e3ffff8f

def z883 : W := mkw 0x041bbcb6f8000000 0x0803fe3ffc000000

def z884 : W := mkw 0x04ffbdf6f8000000 0x0cbbfffffc000000

def z885 : W := mkw 0x80c2c1405780c15a 0xc68301c0ff80e3ff

def z886 : W := mkw 0x04ffbdf6fb004000 0x3cfffffffe006000

def z887 : W := mkw 0x8837ea0054b6f81a 0xd93ffe00fc7ffc0f

def z888 : W := mkw 0x843d7cb6af80c15a 0xd23c3e3f0380e3ff

def z889 : W := mkw 0x08f7ea0003b6f800 0x3ffffe409ffffc00

def z890 : W := mkw 0x010814bb8c4906bc 0x040001ff9c0003fc

def z891 : W := mkw 0x08356a0003b6f800 0x3b7cfe0003fffc00

def z892 : W := mkw 0x88f7eb4053b6f942 0x3bfffe0003fffc00

def z893 : W := mkw 0x04113c12a8000000 0x3c44fe7f9c000000

def z894 : W := mkw 0x08f7ea0007b6f818 0x3bfffe0003fffe7c

def z895 : W := mkw 0x00e414128b240000 0x3ffcfe7f9fff0000

def z896 : W := mkw 0x8ce6cf465fa6c95a 0x0044ce471d870070

def z897 : W := mkw 0x08f7ea0003b6f800 0x3ffffe7f03fffc00

def z898 : W := mkw 0x410854bbacc986bd 0xeec3c1ffff80e3ff

def z899 : W := mkw 0x0837ea0003b6f800 0x1b3ffe0003fffc00

def z900 : W := mkw 0x0100420904c38e3c 0x3344000001c79e7c

def z901 : W := mkw 0x441934bea8583685 0xffbb31bfe278ff8f

def z902 : W := mkw 0x08352a0000363800 0x33bc3e00027f1c00

def z903 : W := mkw 0xc113f612fc92fc1f 0xc803fe00fc00fc0f

def z904 : W := mkw 0x08352a0000363800 0x133c3e00027ffc00

def z905 : W := mkw 0x08352a0000363800 0x11bf3e00027f7c00

def z906 : W := mkw 0x00f7a80003343000 0x3bfffe0003fffc00

def z907 : W := mkw 0x04ffbdf6fb000140 0xfeffffffff80e3ff

def z908 : W := mkw 0x02ec01ed036d07e4 0x37fc01ff03ff9ffc

def z909 : W := mkw 0x02e40009036d03e0 0x37fc007f03ff03f0

def z910 : W := mkw 0x070815fffc4907fc 0x040001fffc0003fc

def z911 : W := mkw 0x80e6c34057a6c95a 0xffffffc0ffffffff

def z912 : W := mkw 0x8c13fe12fc92f81a 0xc803fe00fc00fc0f

def z913 : W := mkw 0x06ec01ed736d03e0 0x37fc01ff63ff03f0

def z914 : W := mkw 0x08f7ea0007b6f818 0x3bfffe401ffffc70

def z915 : W := mkw 0x00e4020003260800 0x33fc3e0003ff1c00

def z916 : W := mkw 0x02ec01ed036d03e0 0x33fc007f03ff0070

def z917 : W := mkw 0x88f7ea0053b6f802 0xfbfffe0063fffc03

def z918 : W := mkw 0x88f7eb4057b6f95a 0xfbffff80fffffd8f

def z919 : W := mkw 0x022c00ad036d03e0 0x377c007f03ff03f0

def z920 : W := mkw 0x02ec01ed036d03e0 0xf7fc01ffe3ff03ff

def z921 : W := mkw 0x46ffa9e4733c31c1 0xc0bb018062386183

def z922 : W := mkw 0x08f7ea0003b6f800 0x3b7cfe0001ff9c00

def z923 : W := mkw 0x08f7ea0003b6f800 0x39fffe0001ff1c00

def z924 : W := mkw 0x02ec00ad036d03e0 0x33fc003f03ff03f0

def z925 : W := mkw 0x02e4014d03650360 0x37fc007f03ff0270

def z926 : W := mkw 0x08f7ea0003b6f940 0x3bfffe0003fffff0

def z927 : W := mkw 0x80c2c1405780c15a 0xfec7ffc0ff80e3ff

def z928 : W := mkw 0x04ffbdf6f8000000 0x3efffffffc00820c

def z929 : W := mkw 0x8affa9e4533c71c2 0xc0bb018062386183

def z930 : W := mkw 0x08f7aa0000363800 0x11bf3e00007f1c00

def z931 : W := mkw 0x04ffbdf6f8240000 0x3dfffffffc7f0000

def z932 : W := mkw 0x001930b0a0103000 0xffbb31b8e278ff8f

def z933 : W := mkw 0x04ffbdf6f8080080 0x3cfffffffe380180

def z934 : W := mkw 0x04ffbdf6f8000000 0xfcfffffffc00038f

def z935 : W := mkw 0x02ee81ed036d43e0 0x37ff01ff03ff63f0

def z936 : W := mkw 0x0100161b88430e24 0x3f44fe7f9dc71e70

def z937 : W := mkw 0x0300420907e78f7c 0x0300000001c79e7c

def z938 : W := mkw 0x4011200800583685 0xffbb3180e278ff8f

def z939 : W := mkw 0x44ffbdf6f8080081 0xfcfffffffc000183

def z940 : W := mkw 0x80c2c3405782c95a 0xeec3ffc0ff80ffff

def z941 : W := mkw 0x88f7eb4007b6f95a 0xffffffc003ffffff

def z942 : W := mkw 0x08352a0000363800 0x193f3e00007ffc00

def z943 : W := mkw 0x043d3cb6a8000000 0x183cfe3f9c000000

def z944 : W := mkw 0x000814b288000000 0x3cfcffff9c000000

def z945 : W := mkw 0x04ffbdf6f8000000 0x3efffffffd800270

def z946 : W := mkw 0x88f7eb4053b6f942 0xffffffc0fffffd83

def z947 : W := mkw 0x0413bc12f8000000 0x1807fe3ffc000000

def z948 : W := mkw 0x04ffbdf6f8000000 0x3efffffffe000380

def z949 : W := mkw 0x08f7ea0003b6f800 0x33fcfe0003ff1c00

def z950 : W := mkw 0x00ee95f6d8000000 0x3cfffffffc000000

def z951 : W := mkw 0x08f7ea0003b6f800 0x137cfe0003fffc00

def z952 : W := mkw 0x08f7ea0003b6f800 0x11fffe0003ff7c00

def z953 : W := mkw 0x4300420907ffbffd 0xc300000003ffffff

def z954 : W := mkw 0x00ec05e608000000 0x34fccfff1c000000

def z955 : W := mkw 0x88f7ea0007b6f95a 0xffffff80e3ffffff

def z956 : W := mkw 0x41117612ac92bc1d 0x0800fe009c009c0c

def z957 : W := mkw 0x80c2c1405780c15a 0xffc7c1c0ffc7e3ff

def z958 : W := mkw 0x0effbdf6fb3c71c0 0x3cfffffffe386180

def z959 : W := mkw 0x06ffbdf6f80801c0 0x3cfffffffc000180

def z960 : W := mkw 0x0100561b8cc38e3c 0x1944fe7f9dc79c7c

def z961 : W := mkw 0x02ec01ed036d03e0 0x3ffc01ff83ff83fc

def z962 : W := mkw 0x08f7ea0007b6f818 0x3bfffe009ffffc0c

def z963 : W := mkw 0x04ffade658000000 0x3cffffff1c000000

def z964 : W := mkw 0x0900420907e7ce3c 0x0300000001c79e7c

def z965 : W := mkw 0x000800a9004902a0 0x377c007f01ff0270

def z966 : W := mkw 0x0af7eb4403b6f940 0x3bfffe0003fffc00

def z967 : W := mkw 0x0000141b88410624 0x3f44fe7f9dc79e7c

def z968 : W := mkw 0x08f7ea0003b6f800 0x3ffffe4003fffe70

def z969 : W := mkw 0x08f7eb4003b6f940 0xffffffc0e3ffffff

def z970 : W := mkw 0x02ee81ed536d03e0 0x37fcc1ff1fff03f0

def z971 : W := mkw 0x02ec15f68b2c01c0 0x3cfcffff9e380180

def z972 : W := mkw 0x04f7bc12f8000000 0x3cfffe7ffc000000

def z973 : W := mkw 0x043fbdf6f8000000 0x1c3ffffffc000000

def z974 : W := mkw 0x00ffbdf688000000 0x3cffffff9c000000

def z975 : W := mkw 0x04ffbdf6fb000140 0x3cfffffffd800070

def z976 : W := mkw 0x041935f6f8000000 0x3cfffffffc000000

def z977 : W := mkw 0x8300420907efcffe 0xc300000003ffffff

def z978 : W := mkw 0x02ec01e5032d01e0 0x34fc01ff03bf01f0

def z979 : W := mkw 0x08356a0000b6b800 0x193cfe00007f9c00

def z980 : W := mkw 0x84ffbdf6f8000142 0xfcfffffffc000183

def z981 : W := mkw 0xc10815fbfc4907ff 0xc40001fffc0003ff

def z982 : W := mkw 0x4100561bacc38e3d 0xff44fe7ffdc79e7f

def z983 : W := mkw 0x022c00ad036d03e0 0x37bc01bf03ff03f0

def z984 : W := mkw 0x0813ea0003b6f800 0x3bbbfe0003fffc00

def z985 : W := mkw 0x03c855ff8fc987fc 0x2ec0c1ff9f8083fc

def z986 : W := mkw 0x08f7ea0003b6f800 0xfbffff8063fffd83

def z987 : W := mkw 0x08f7eb4053b6f940 0x3fffffc0fffffff0

def z988 : W := mkw 0x8ae6cb4557a7c97a 0x0044ce471d870070

def z989 : W := mkw 0x88f7eb4057b6f95a 0x3fffffc01ffffff0

def z990 : W := mkw 0x00c2c0000780c018 0xeec3c1c0ff80e3ff

def z991 : W := mkw 0x80c2c1405780c15a 0xfffbc1c0fff8e3ff

def z992 : W := mkw 0x08f7ea0003b6f800 0x197ffe0001fffc00

def z993 : W := mkw 0x08f52a0000363800 0x31fc3e00007f1c00

def z994 : W := mkw 0x08f52a0003363800 0x11bc3e00027f1c00

def z995 : W := mkw 0x88f7eb4057b6f95a 0xfbfffe401fffffff

def z996 : W := mkw 0x001920a800583280 0xffbb31b8e278ff8f

def z997 : W := mkw 0x401920a020183081 0xffbb3180e278ff8f

def z998 : W := mkw 0x02ee81ed536d03e0 0x37ff01ff63ff03f0

def z999 : W := mkw 0x08f7eb4053b6f800 0x3bffff8063fffc00

def z1000 : W := mkw 0x002c14b688000000 0x3c7cfe7f9c000000

def z1001 : W := mkw 0x08f7ea0003b6f800 0x3fffff8003ffff80

def z1002 : W := mkw 0x44193cbaa8583685 0xffbb3fb8e278ff8f

def z1003 : W := mkw 0x0b00420907fffffc 0x0300000003fffffc

def z1004 : W := mkw 0x00e6c20003a6c800 0x3bfffe0003fffc00

def z1005 : W := mkw 0x0024420000a68800 0x3b7cfe0001ff9c00

def z1006 : W := mkw 0x0000141288000000 0x3f44fe7f9c409c00

def z1007 : W := mkw 0x401920a820583685 0xf7bb01b86278ff8f

def z1008 : W := mkw 0x800040000780c15a 0xeec3c1c0ff80e3ff

def z1009 : W := mkw 0x08f7eb4403b6f800 0x3bfffe4703fffc00

def z1010 : W := mkw 0x00113412a8000000 0x3c47fe7ffc000000

def z1011 : W := mkw 0x0100561b8cc38e3c 0x3b44fe7f1dc79c70

def z1012 : W := mkw 0x04dbbdf6f8000000 0x2cc3fffffc000000

def z1013 : W := mkw 0x00c0414007808158 0xeec3c1c0ff80e3ff

def z1014 : W := mkw 0x0000141288000000 0x3e44fe7f9d800270

def z1015 : W := mkw 0x040814b6a8000000 0x3c44fe7f9c000000

def z1016 : W := mkw 0x401930b8a0583685 0xccbb31b8e238ff8f

def z1017 : W := mkw 0x401920a820583685 0xfbbb31806278ff8f

def z1018 : W := mkw 0x0811620003b6f800 0x3bfffe0003fffc00

def z1019 : W := mkw 0x450815fffc4906bd 0xc40001fffc0003ff

def z1020 : W := mkw 0x0100420904c38e3c 0x0000000000009e7c

def z1021 : W := mkw 0x0cf7eb4453b6f800 0x3bfffe0003fffc00

def z1022 : W := mkw 0x04ffbdf6f8000000 0x10ffffff7c000000

def z1023 : W := mkw 0x04ee8de658000000 0x107cce7f1c000000

def z1024 : W := mkw 0x00c2c14054808018 0xeec3c1c0ff80e3ff

def z1025 : W := mkw 0x88f7ea0057b6f95a 0xfbfffe00ffffffff

def z1026 : W := mkw 0x0100420904cb8ebc 0x0300000003ff9ffc

def z1027 : W := mkw 0x0100561b8cc38e3c 0x3fc4ffff9fc79ffc

def z1028 : W := mkw 0x82ee81ed536d43e2 0xffffc1ffffff63f3

def z1029 : W := mkw 0x04ee8de658000000 0x3cffcffffc000000

def z1030 : W := mkw 0x04ffbdf6f8103000 0x3dfffffffc781c00

def z1031 : W := mkw 0x02ec01ed036d03e0 0x35fc01ff01ff0070

def z1032 : W := mkw 0x02ec01ed036d03e0 0x3ffc31ff03ff9ff0

def z1033 : W := mkw 0x00f7bd52d8000000 0x3cfffffffc000000

def z1034 : W := mkw 0x04ffade678000000 0x34ffcfff7c000000

def z1035 : W := mkw 0x80c2c1405780c15a 0xfec7c1ffff80e3ff

def z1036 : W := mkw 0x00e4141288000000 0x3cfcfe7f9c000000

def z1037 : W := mkw 0x88f7ea0007b6f95a 0x3bfffe0003fffc70

def z1038 : W := mkw 0x08f7bc128b347000 0x3cfffe7f9e386000

def z1039 : W := mkw 0x02ec01ed036d03e0 0x3ffcffff03ff03f0

def z1040 : W := mkw 0x41117219a4d3be3d 0xcb033000e1c7fe7f

def z1041 : W := mkw 0x433d36bfa87f3ea5 0x113c3e3f007f1c00

def z1042 : W := mkw 0x041bbdf6f8000000 0x3c47fffffc000000

def z1043 : W := mkw 0x0100420904c38e3c 0xc300000003c7ffff

def z1044 : W := mkw 0x401934baa8583685 0xffbb31fffe78ff8f

def z1045 : W := mkw 0x04ffbdf6fb000140 0x3cfffffffe000180

def z1046 : W := mkw 0x401934baa8583685 0xffbbffb8fe78ff8f

def z1047 : W := mkw 0x02ec01ed036d03e0 0x11fc01ff03ff01f0

def z1048 : W := mkw 0x04ffbdf6f8000404 0x3cfffffffc009c0c

def z1049 : W := mkw 0x44ffbdf6f8183081 0xfffffffffe78fd83

def z1050 : W := mkw 0xc1cad5fbffc9c7ff 0xeec3c1ffff80e3ff

def z1051 : W := mkw 0x88f7ea0057b6f81a 0xffffff80ffffff8f

def z1052 : W := mkw 0x8913fe12dc92fc1e 0xc803fe00fc00fc0f

def z1053 : W := mkw 0x80c281405400015a 0xeec3c1c0fe00e3ff

def z1054 : W := mkw 0x44ffbdf6f8103405 0xfefffffffe00ff8f

def z1055 : W := mkw 0x010056138c838838 0x3f44fe7f9dc79c70

def z1056 : W := mkw 0x0100420907c3ce3c 0x0300000003c7fe7c

def z1057 : W := mkw 0x0aee89ed036d43e0 0x37fc01ff03ff03f0

def z1058 : W := mkw 0x04001556d8000000 0x3c44fe7f9c000000

def z1059 : W := mkw 0x00353c1288000000 0x3c7cfe7f9c000000

def z1060 : W := mkw 0x08356a0000b6f800 0x113c3e00007ffc00

def z1061 : W := mkw 0x401930b8a0583685 0xd3bb31b86278ff8f

def z1062 : W := mkw 0x44ffbdf6f8183081 0xfefffffffe38e38f

def z1063 : W := mkw 0x01e4420907e78e3c 0x33fc000003ff9e7c

def z1064 : W := mkw 0x04ffbdf6f8103000 0x3cfffffffc00fc00

def z1065 : W := mkw 0x46ffbdf6fb3c31c1 0xfcfffffffe386183

def z1066 : W := mkw 0x0011341288103000 0x3ffffe7f9e78fc00

def z1067 : W := mkw 0x0413bc12f8000000 0x0c03fe7ffc000000

def z1068 : W := mkw 0x020801ed036d03e0 0x37b801ff03ff03f0

def z1069 : W := mkw 0x0100420904c38e3c 0x2f00000081c79e7c

def z1070 : W := mkw 0x0111620904d3be3c 0x3bbb300003fffe7c

def z1071 : W := mkw 0x08f7ea0003b6f800 0x3fffff80e3fffc00

def z1072 : W := mkw 0x0100420904c38e3c 0xef830180e3c7ffff

def z1073 : W := mkw 0x411934bba85936a5 0x1138303f00781c00

def z1074 : W := mkw 0x88f7ea0007b6f81a 0xfbfffe0003fffc0f

def z1075 : W := mkw 0x401930b9a05936a5 0xffbb31b8e3ffffff

def z1076 : W := mkw 0x0100420904c38e3c 0x0100000001c71c70

def z1077 : W := mkw 0x022c00ad006d02a0 0x37fc01ff03ff03f0

def z1078 : W := mkw 0x80e6c9405780c15a 0xeec7cfc0ff80e3ff

def z1079 : W := mkw 0x401934b2a8183081 0xfcfffffffe386183

def z1080 : W := mkw 0x0837aa0000363800 0x193ffe00007f1c00

def z1081 : W := mkw 0x830815ffdc4907fe 0xc40001fffc0003ff

def z1082 : W := mkw 0x030814bf884906a4 0x0000003f00000000

def z1083 : W := mkw 0x80c001405700015a 0xeec301c0ff80e3ff

def z1084 : W := mkw 0x83cad5ffdfc9c7fe 0xeec3c1ffff80e3ff

def z1085 : W := mkw 0x0011341288000000 0x3cfffe7f9c000000

def z1086 : W := mkw 0x0cffbdf6fb347000 0x3ffffffffe78fc00

def z1087 : W := mkw 0x88e6cb4057a6c95a 0xffffcfc0ffffe3ff

def z1088 : W := mkw 0x08f7ea0003b6f800 0xfbfffe0003ffff8f

def z1089 : W := mkw 0x02ec01ed536d03e0 0x37fc01ffffff03f0

def z1090 : W := mkw 0x02ec00ad036d02a0 0x37fc007f03ff0270

def z1091 : W := mkw 0x04ffbcb6f8000000 0x38fffe3ffc000000

def z1092 : W := mkw 0x401920a820583685 0xefbb0180e278ff8f

def z1093 : W := mkw 0x0000141288000000 0x1804fe3f9c000000

def z1094 : W := mkw 0x08352a0000363800 0x337c3e0001ff1c00

def z1095 : W := mkw 0x0000000004000018 0xee8301c0fe00e3ff

def z1096 : W := mkw 0x4913fe12ac92fc1d 0xc803fe00fc00fc0f

def z1097 : W := mkw 0x8a00420907fffbfa 0xc300000003ffffff

def z1098 : W := mkw 0x401920a020183485 0xc0bb01806238fd8f

def z1099 : W := mkw 0x0300420904cb8ffc 0x0300000001c79ffc

def z1100 : W := mkw 0x000815f688000000 0x3c44ffff9c000000

def z1101 : W := mkw 0x0cffbdf6f8107000 0x3cfffffffc006000

def z1102 : W := mkw 0x82ec01ed036d43e2 0xf7fc01ff03ff63f3

def z1103 : W := mkw 0x08f7ea0053b6f800 0x3bfffe00fffffc00

def z1104 : W := mkw 0x08f7ea0003b6f800 0x3ffffe0083fffe0c

def z1105 : W := mkw 0x04e69d56d8000000 0x1044fe7f1c000000

def z1106 : W := mkw 0x08f7aa0000363800 0x3bfffe00027ffc00

def z1107 : W := mkw 0x0100521984c38e3c 0x0b00300081c79e7c

def z1108 : W := mkw 0x08e4420003b6f800 0x3bfcfe0003fffc00

def z1109 : W := mkw 0x86ffbdf6fb2c41c2 0xfcfffffffe386183

def z1110 : W := mkw 0x022c01ed006d03e0 0x377c01ff01ff03f0

def z1111 : W := mkw 0x48f7ea0023b6f801 0xfbfffe0063fffc03

def z1112 : W := mkw 0x04e69d56d8000000 0x3cc7fffffc000000

def z1113 : W := mkw 0x42ec01ed036d07e5 0xf7fc01ff03ff03ff

def z1114 : W := mkw 0x0000040208000000 0x3444ce7f1c000000

def z1115 : W := mkw 0x04ffbdf6f8103000 0x3cfffffffe386000

def z1116 : W := mkw 0x02ec01e503250160 0x37fc01ff03ff0070

def z1117 : W := mkw 0x04e68d4658000000 0x3444ce7f1c000000

def z1118 : W := mkw 0x041bbdf6f8000000 0x3cbbfffffc000000

def z1119 : W := mkw 0x08f7ea0007b6f818 0xffffffc0ffffffff

def z1120 : W := mkw 0x02ec01ed036d03e0 0x377c007f01ff0270

def z1121 : W := mkw 0x8900420907f7ff7e 0xc300000003ffffff

def z1122 : W := mkw 0x0100420904c38e3c 0x2740004001c79e7c

def z1123 : W := mkw 0x88f7ea0057b6f81a 0x3bfffe001ffffc00

def z1124 : W := mkw 0x4100561b8ccb8ebd 0xff44fe7f9dc79fff

def z1125 : W := mkw 0x0013bc1288000000 0x3c47fe7f9c000000

def z1126 : W := mkw 0x80c29552db004142 0xfcc7fffffe006183

def z1127 : W := mkw 0x08352a0000363800 0x397cfe00007f1c00

def z1128 : W := mkw 0x88f7ab4053367942 0xd1bf3f80627f7d83

def z1129 : W := mkw 0x022c01ed036d03e0 0x173c01ff03ff03f0

def z1130 : W := mkw 0x08f7aa0000363800 0x117cfe00007f1c00

def z1131 : W := mkw 0x0000141288000000 0x3e44fe7f9c00820c

def z1132 : W := mkw 0x401930b9a05936a5 0xffbb31ffe278ffff

def z1133 : W := mkw 0x401930b8a0583685 0xc7bb01b8e278ff8f

def z1134 : W := mkw 0x82e6c14457a4c15a 0xeec3c1c0ff80e3ff

def z1135 : W := mkw 0x401930b8a0583685 0xcbbb3180e278ff8f

def z1136 : W := mkw 0x0000561b88c38a20 0x3f44fe7f9dc79e70

def z1137 : W := mkw 0x000810b880480684 0xffbb31b8e278ff8f

def z1138 : W := mkw 0x0000141288000000 0x1044fe7f1c000000

def z1139 : W := mkw 0x001162000492b818 0xffffffc0ffffffff

def z1140 : W := mkw 0x08f7aa0003367800 0x3bbf3e00027ffc00

def z1141 : W := mkw 0x04ffbcb6a8000000 0x3cfffe7f9c000000

def z1142 : W := mkw 0x02ec01ed036d03e0 0x137c007f03ff03f0

def z1143 : W := mkw 0x08f7eb4053b6f800 0xffffffc0ffffff8f

def z1144 : W := mkw 0x00e69c1288000000 0x3c44fe7f9c000000

def z1145 : W := mkw 0x09117e128c92bc1c 0x0800fe009c009c0c

def z1146 : W := mkw 0x08352a0000363800 0xffbf3f80e27fff8f

def z1147 : W := mkw 0x0cffbdf6f8343000 0x3cfffffffc380000

def z1148 : W := mkw 0x83e6c7475fa7c97a 0x0044ce471d870070

def z1149 : W := mkw 0x80e6c14057a4c15a 0xeefbc1c0ffb8e3ff

def z1150 : W := mkw 0x08f52a0003363800 0x3bff3e0003fffc00

def z1151 : W := mkw 0x4513fe12fc92bc1d 0xc803fe00fc00fc0f

def z1152 : W := mkw 0x08f7ea0003b6f800 0xfbfffe00e3fffc0f

def z1153 : W := mkw 0x0100561b8cc38e3c 0x1344fe7f1dc79e7c

def z1154 : W := mkw 0x00c2941288000000 0x3cc7fe7f9c000000

def z1155 : W := mkw 0x04ee9df6d8000000 0x3cfcffff9c000000

def z1156 : W := mkw 0x0837aa0000367800 0x113f3e00007f7c00

def z1157 : W := mkw 0x80c281405700415a 0xee8301c0fe00e3ff

def z1158 : W := mkw 0x00f7ea000092b800 0x3bfffe0003fffc00

def z1159 : W := mkw 0x09f7ea0907f7fe3c 0x03bb000003fffe7c

def z1160 : W := mkw 0x08352a0003363800 0x133c3e0003ff1c00

def z1161 : W := mkw 0x0837ea0000b6f800 0x3bbffe00027ffc00

def z1162 : W := mkw 0x04ffbdf6f8000000 0x34fcffff1c000000

def z1163 : W := mkw 0x493d3ebba87f3ea5 0x113c3e3f007f1c00

def z1164 : W := mkw 0x0100561b8ccb8ebc 0x3f44fe7f9fff9ffc

def z1165 : W := mkw 0x04ee8de658000000 0x0444cfff1c000000

def z1166 : W := mkw 0x401930b0a0183485 0xeebb3180e238ff8f

def z1167 : W := mkw 0x401934baa8583685 0xffbf3fbfe278ff8f

def z1168 : W := mkw 0x08356a0000b6b800 0x3bfffe0003fffc00

def z1169 : W := mkw 0x08f7eb4057b6f818 0x3fffffc0fffffe7c

def z1170 : W := mkw 0x04ffbdf6f8000000 0x147cfffffc000000

def z1171 : W := mkw 0x00029412d8000000 0x3c47fe7ffc000000

def z1172 : W := mkw 0x040815f6f8000000 0x0444cffffc000000

def z1173 : W := mkw 0x80e6c1445780c15a 0xeec7c1c7ff80e3ff

def z1174 : W := mkw 0x0100561b8cc38e3c 0x3fc7fffffdc79e7c

def z1175 : W := mkw 0x08f7aa0003367800 0x113c3e00007f1c00

def z1176 : W := mkw 0x08e6ca0003a6c800 0x3bfcfe0003ff9c00

def z1177 : W := mkw 0x8002c0005480c01a 0xeec3c1c0ff80e3ff

def z1178 : W := mkw 0x430815ffac4907fd 0xc40001fffc0003ff

def z1179 : W := mkw 0x043d3cb6a8000000 0x107cfe7f1c000000

def z1180 : W := mkw 0x0100420904d3be3c 0x0300000003fffe7c

def z1181 : W := mkw 0x00e4155688000000 0x3c44fe7f9c000000

def z1182 : W := mkw 0x0100561b8cc38e3c 0xff44fffffdc79fff

def z1183 : W := mkw 0x04ffbdf6f8000000 0x38fffe7f1c000000

def z1184 : W := mkw 0x001162000092b800 0x3b7cfe0001ff9c00

def z1185 : W := mkw 0x04f7bd56d8000000 0x3cfffe7f9c000000

def z1186 : W := mkw 0x043d3cb6a8000000 0x3cfffffffc000000

def z1187 : W := mkw 0x80c2c1405780c15a 0xcc83c1c0fe00e3ff

def z1188 : W := mkw 0x04ec15f6f8000000 0x3cfcfffffc000000

def z1189 : W := mkw 0x400800a800583685 0xffbb01b8e278ff8f

def z1190 : W := mkw 0x80e6c14057a4c15a 0xeec7c1c0ff87e3ff

def z1191 : W := mkw 0x0100561b8cc38e3c 0xff44fe7f9fc7ffff

def z1192 : W := mkw 0x80c2c3405782c95a 0xeec7cfc0ff87e3ff

def z1193 : W := mkw 0x0000141288000000 0x3f44fe7f9dc70000

def z1194 : W := mkw 0x08f7ab4050363800 0x3dffffc0fc7f1c00

def z1195 : W := mkw 0x463d3cbfa87d36a5 0x113c3e3f007f1c00

def z1196 : W := mkw 0x401930b9a05936a5 0xffbf31bfe27fff8f

def z1197 : W := mkw 0x08f7ea0000b6b800 0x3bfffe0001ff9c00

def z1198 : W := mkw 0x00c0155288000000 0x3cc4ffff9c000000

def z1199 : W := mkw 0x02ec01ed036d03e0 0xf7ff01ff63ff63f3

def z1200 : W := mkw 0x04ffbdf6f8000000 0x187ffe7ffc000000

def z1201 : W := mkw 0x0100420904c38e3c 0x0100000000479c0c

def z1202 : W := mkw 0x0837ea0000b6f800 0x113cfe00007f1c00

def z1203 : W := mkw 0x0d13fe12fc92fc1c 0x0803fe00fc00fc0c

def z1204 : W := mkw 0x0100420904c38e3c 0x000000000187027c

def z1205 : W := mkw 0x80c281405700415a 0xe6c301c0ff8063ff

def z1206 : W := mkw 0x411962a924dbbebd 0xc3bb018063ffffff

def z1207 : W := mkw 0x42ec01ed236d03e1 0xf7fc01ff63ff03f3

def z1208 : W := mkw 0x00c29552d8000000 0x3c44fe7f9c000000

def z1209 : W := mkw 0x401930b8a0583685 0xd9bb31b8e278fd8f

def z1210 : W := mkw 0x401930b8a0583685 0xfffbf1f8fe78ff8f

def z1211 : W := mkw 0x04ffbdf6fb000000 0x3effffffff800000

def z1212 : W := mkw 0x08356a0000b6b800 0x117cfe0001ff1c00

def z1213 : W := mkw 0x00ec01ed03650220 0x37fc01ff03ff0270

def z1214 : W := mkw 0x0900420904d3fe3c 0x0300000001c7fe7c

def z1215 : W := mkw 0x02ee89ed036d03e0 0x37fccfff03ff03f0

def z1216 : W := mkw 0x0000141288000000 0xfec7fffffe00e38f

def z1217 : W := mkw 0x80c2c1405780c15a 0xcc43c1c0fd80e3ff

def z1218 : W := mkw 0x88f7ea0007b6f95a 0xfffffe409fffffff

def z1219 : W := mkw 0x08f7eb4003b6f940 0x3bffff8003fffd80

def z1220 : W := mkw 0x40113412a8103405 0xfc47fe7ffc00fc0f

def z1221 : W := mkw 0x0000000900410220 0x37fc007f03ff0270

def z1222 : W := mkw 0x06ffbdf6f82c0080 0x3cfffffffc380000

def z1223 : W := mkw 0x08356a0003b6f800 0x3bbf3e0003fffc00

def z1224 : W := mkw 0x04ee9df6f8000000 0x34fccffffc000000

def z1225 : W := mkw 0x00001552d8000000 0x3c44fffffc000000

def z1226 : W := mkw 0x0024020000260800 0x113c3e00007f1c00

def z1227 : W := mkw 0x82ee81ed536d43e2 0xffff01ffe3ffe3ff

def z1228 : W := mkw 0x0100561b8cc38e3c 0x3d44fe7f9dc71c70

def z1229 : W := mkw 0x08352a0003367800 0x113c3e00027f7c00

def z1230 : W := mkw 0x04ffbdf6f8000000 0x3ffffffffc409c00

def z1231 : W := mkw 0x44ffbdf6f8000405 0xfcfffffffc00000f

def z1232 : W := mkw 0x80c2c1405780c15a 0xffc3f1c0ffc0ffff

def z1233 : W := mkw 0x4100420904d3be3d 0xc300000001c7fe7f

def z1234 : W := mkw 0x80c2c1405780c15a 0xc4c3c1c0ff8063ff

def z1235 : W := mkw 0x453d3ebfa85b3ea5 0x113c3e3f007f1c00

def z1236 : W := mkw 0x800041405480815a 0xeec3c1c0ff80e3ff

def z1237 : W := mkw 0x00c2814053000140 0xeec3c1c0ff80e3ff

def z1238 : W := mkw 0x04fd3df6a8000000 0x3cfcffff9c000000

def z1239 : W := mkw 0x88f7eb4057b6f95a 0x3fffffc0fffffc70

def z1240 : W := mkw 0x8100420907c3cf7e 0x0300000001c79e7c

def z1241 : W := mkw 0x030815ff884907e4 0x040001ff000003f0

def z1242 : W := mkw 0x800001405400015a 0xcc0301c0fc00e3ff

def z1243 : W := mkw 0x460815fff84907e5 0xc40001fffc0003ff

def z1244 : W := mkw 0x01c0434907c38f7c 0x27c001c003c79ffc

def z1245 : W := mkw 0x401934bba85936a5 0xffffffffffffffff

def z1246 : W := mkw 0x88f7eb4057b6f95a 0xfbfffe40fffffc7f

def z1247 : W := mkw 0x02ec01ed036d03e0 0x3fff01ff03ffe3f0

def z1248 : W := mkw 0x041bbcb2f8000000 0x3cfffffffc000000

def z1249 : W := mkw 0x04d3bd52f8000000 0x3cc7fffffc000000

def z1250 : W := mkw 0x030814bf8c4906bc 0x0400007f9c00027c

def z1251 : W := mkw 0x8100420904c3ce3e 0xc300000001c7fe7f

def z1252 : W := mkw 0x08356a0003b6f800 0x113c3e0001ff1c00

def z1253 : W := mkw 0x0100561b8cc38e3c 0x3fc7fe7f9fc7fe7c

def z1254 : W := mkw 0x04ffbdf6f8000140 0x3cfffffffc0003f0

def z1255 : W := mkw 0x08f7eb4003b6f940 0x3bfffe4003fffc70

def z1256 : W := mkw 0x81c2c34957c3cf7e 0xc383018063c7ffff

def z1257 : W := mkw 0x80c2c1405480c15a 0xecc3c1c0fc00e3ff

def z1258 : W := mkw 0x08f7ea0000b6f800 0x39fffe00007ffc00

def z1259 : W := mkw 0x08f52a0003363800 0x117c3e0001ff1c00

def z1260 : W := mkw 0x02ec01ed036d03e0 0x157c01ff01ff03f0

def z1261 : W := mkw 0x08f7ea0003b6f800 0x19bffe00027ffc00

def z1262 : W := mkw 0x04ee9df6f8000000 0x3c44fffffc000000

def z1263 : W := mkw 0x00d3e2000392f800 0x3bfffe0003fffc00

def z1264 : W := mkw 0x4900420907fffebd 0xc300000003ffffff

def z1265 : W := mkw 0x02ee81ed036d03e0 0x3fffc1ff03ff03f0

def z1266 : W := mkw 0x0900420904f7be3c 0x0300000001ff9e7c

def z1267 : W := mkw 0x08f56a0003b6b800 0x3bfcfe0003ff9c00

def z1268 : W := mkw 0x4100420904dbbebd 0x0300000001ff9e7c

def z1269 : W := mkw 0x88e6c94057a4c15a 0xeec3c1c0ff80e3ff

def z1270 : W := mkw 0x00dbb5f2f8000000 0x3cfffffffc000000

def z1271 : W := mkw 0x80d3e3405792f95a 0xffffffc0ffffffff

def z1272 : W := mkw 0x88c2cb405782c95a 0xeec3cfc0ff80e3ff

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkA : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z1,z2,z3,z4,z5,z6]),(0,[z7,z0,z1,z8,z3,z5,z6]),(0,[z0,z1,z2,z3,z9,z5,z6]),(0,[z0,z1,z2,z3,z5,z10,z6]),(0,[z0,z11,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z12,z5,z6])],[(0,[z13,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z14,z15,z6]),(0,[z0,z1,z2,z3,z5,z6,z16]),(0,[z0,z1,z2,z3,z5,z6,z17]),(0,[z0,z18,z1,z2,z3,z5,z6])],[(0,[z19,z0,z2,z3,z20,z5,z6]),(0,[z0,z1,z21,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z22,z6]),(0,[z0,z1,z2,z3,z23,z5,z6]),(0,[z24,z0,z1,z2,z5,z6,z25])],[(0,[z0,z1,z2,z3,z26,z15,z6]),(0,[z0,z1,z2,z3,z27,z26,z6]),(1,[z0,z1,z2,z3,z5,z28]),(0,[z0,z1,z2,z29,z30,z5,z6]),(1,[z31,z0,z1,z2,z6,z25])],[(0,[z32,z7,z0,z1,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z33,z6]),(0,[z0,z1,z34,z35,z3,z5,z6]),(1,[z0,z1,z36,z3,z5,z6]),(0,[z0,z1,z2,z37,z5,z6,z25]),(0,[z38,z0,z1,z2,z3,z5,z6])],[(0,[z0,z39,z1,z2,z3,z5,z6]),(0,[z40,z0,z1,z2,z41,z5,z6])],[(0,[z42,z0,z1,z3,z5,z6,z43]),(0,[z0,z1,z36,z2,z3,z5,z6]),(0,[z0,z1,z2,z44,z3,z5,z6])],[(0,[z0,z1,z2,z8,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z45,z6]),(0,[z7,z0,z1,z46,z3,z5,z6]),(0,[z47,z48,z1,z2,z3,z5,z6]),(0,[z0,z2,z3,z5,z49,z6,z50]),(0,[z51,z0,z1,z2,z5,z6,z25]),(0,[z52,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z41,z5,z53,z6])]],
   [[(0,[z0,z1,z2,z3,z5,z54,z6]),(0,[z0,z1,z2,z55,z3,z5,z6]),(0,[z0,z1,z56,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z57,z6]),(0,[z58,z0,z1,z2,z3,z5,z6])],[(0,[z0,z1,z59,z2,z3,z5,z6]),(0,[z7,z0,z1,z3,z5,z60,z6]),(0,[z7,z0,z1,z2,z41,z5,z6]),(0,[z0,z61,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z27,z5,z6,z25]),(0,[z62,z0,z1,z2,z3,z5,z6])],[(0,[z0,z1,z63,z3,z64,z5,z6]),(0,[z0,z1,z2,z65,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z53,z6])],[(0,[z48,z7,z0,z1,z3,z5,z6]),(1,[z7,z0,z1,z41,z5,z6]),(0,[z47,z66,z0,z1,z2,z5,z6]),(0,[z67,z0,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z5,z49,z6,z68]),(0,[z0,z1,z2,z69,z3,z5,z6]),(0,[z0,z1,z2,z3,z70,z5,z6]),(0,[z0,z1,z2,z5,z6,z71,z25]),(0,[z72,z0,z1,z2,z3,z5,z6])],[(0,[z0,z1,z2,z73,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z74,z6]),(0,[z0,z1,z2,z3,z5,z75,z6]),(0,[z76,z0,z1,z2,z3,z5,z6])],[(0,[z77,z0,z1,z2,z3,z5,z6]),(0,[z0,z35,z2,z78,z3,z5,z6])],[(1,[z79,z0,z1,z3,z5,z6]),(1,[z80,z0,z2,z3,z5,z6]),(0,[z81,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z82]),(0,[z0,z1,z83,z2,z3,z5,z6]),(0,[z0,z1,z2,z84,z3,z5,z6])],[(0,[z0,z85,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z86])]],
   [[(0,[z0,z1,z2,z3,z5,z6,z87]),(1,[z0,z1,z3,z5,z6,z16]),(0,[z0,z1,z2,z3,z5,z88,z6])],[],[(0,[z0,z1,z2,z3,z89,z5,z6]),(0,[z0,z1,z2,z3,z90,z5,z6]),(0,[z91,z0,z1,z69,z3,z5,z6])],[(0,[z42,z0,z1,z3,z5,z92,z6]),(0,[z93,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z94,z6]),(0,[z0,z1,z2,z3,z5,z95,z6]),(0,[z0,z1,z2,z3,z5,z6,z96])],[(0,[z97,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z98,z6]),(0,[z0,z1,z99,z2,z3,z5,z6]),(0,[z0,z1,z2,z5,z6,z25,z100])],[(0,[z101,z91,z0,z2,z3,z5,z6]),(0,[z101,z0,z1,z2,z5,z6,z25]),(0,[z42,z0,z1,z3,z5,z14,z6]),(0,[z0,z102,z1,z2,z3,z5,z6])],[(0,[z103,z0,z1,z2,z3,z5,z6]),(0,[z19,z0,z104,z2,z3,z5,z6]),(0,[z105,z0,z1,z2,z41,z5,z6]),(0,[z0,z1,z2,z41,z5,z6,z25])],[(0,[z91,z0,z1,z2,z106,z5,z6]),(0,[z91,z0,z1,z2,z41,z5,z6]),(0,[z107,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z108,z3,z5,z6]),(0,[z0,z109,z1,z2,z3,z5,z6]),(0,[z0,z1,z110,z2,z3,z5,z6]),(0,[z111,z0,z1,z2,z3,z5,z6])]],
   [[(0,[z0,z112,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z113,z3,z5,z6]),(0,[z0,z1,z2,z114,z3,z5,z6]),(0,[z0,z1,z2,z41,z115,z5,z6]),(1,[z0,z116,z2,z106,z5,z6]),(0,[z66,z0,z1,z2,z3,z117,z6])],[(0,[z105,z1,z2,z3,z26,z5,z6]),(0,[z118,z105,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z119,z6]),(0,[z0,z1,z35,z3,z5,z6,z43]),(0,[z0,z1,z35,z120,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z25]),(0,[z31,z0,z1,z2,z3,z6,z25]),(0,[z0,z1,z2,z41,z121,z5,z6])],[(0,[z42,z0,z1,z3,z5,z15,z6]),(0,[z0,z1,z2,z122,z3,z5,z6]),(0,[z0,z1,z2,z3,z123,z5,z6]),(0,[z0,z116,z1,z2,z41,z5,z6]),(0,[z124,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z125,z5,z6])],[(0,[z0,z1,z126,z59,z2,z5,z6]),(1,[z7,z0,z1,z3,z5,z6]),(0,[z0,z1,z78,z3,z127,z5,z6]),(0,[z0,z1,z2,z3,z115,z5,z6]),(0,[z128,z0,z1,z2,z3,z5,z6]),(0,[z0,z129,z1,z2,z3,z5,z6])],[(0,[z0,z1,z2,z3,z5,z6,z130]),(0,[z0,z1,z131,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z132]),(0,[z0,z1,z2,z3,z5,z133,z6]),(0,[z0,z1,z2,z29,z3,z134,z6]),(0,[z0,z1,z2,z3,z121,z5,z6])],[(0,[z135,z0,z1,z59,z2,z5,z6]),(0,[z0,z1,z2,z3,z136,z5,z6]),(0,[z137,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z138,z2,z3,z5,z6]),(0,[z0,z1,z34,z37,z3,z5,z6]),(0,[z0,z1,z3,z27,z5,z15,z6]),(0,[z0,z1,z2,z3,z5,z139,z6])],[(0,[z19,z0,z59,z2,z3,z5,z6]),(0,[z140,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z5,z92,z6,z25]),(0,[z0,z1,z2,z3,z5,z6,z141]),(0,[z0,z1,z2,z3,z142,z5,z6]),(0,[z0,z1,z2,z3,z143,z5,z6]),(0,[z144,z0,z1,z2,z29,z3,z6]),(0,[z0,z1,z2,z41,z145,z5,z6]),(0,[z0,z1,z2,z3,z145,z5,z60])],[(1,[z146,z0,z1,z3,z5,z6]),(0,[z0,z1,z147,z2,z3,z5,z6])]],
   [[(0,[z42,z118,z0,z1,z3,z5,z6]),(0,[z42,z0,z1,z3,z5,z49,z6]),(0,[z0,z1,z2,z3,z5,z6,z148]),(0,[z0,z1,z2,z3,z149,z5,z6]),(0,[z0,z1,z3,z5,z49,z6,z16]),(0,[z91,z0,z116,z2,z3,z5,z6]),(0,[z0,z1,z34,z3,z5,z15,z6]),(0,[z0,z1,z2,z41,z30,z5,z6]),(0,[z0,z150,z1,z2,z3,z5,z6])],[(0,[z42,z0,z0,z1,z3,z5,z6]),(0,[z7,z0,z1,z3,z5,z6,z68]),(0,[z47,z0,z116,z1,z2,z5,z6]),(0,[z0,z1,z151,z2,z3,z5,z6]),(0,[z0,z1,z152,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z153,z5,z6]),(0,[z0,z1,z2,z3,z5,z60,z68]),(0,[z0,z1,z2,z154,z3,z5,z6]),(0,[z155,z0,z1,z2,z3,z5,z6]),(1,[z0,z1,z2,z41,z5,z25])],[(0,[z101,z19,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z156,z6]),(0,[z0,z1,z2,z157,z3,z5,z6]),(0,[z47,z0,z1,z2,z158,z5,z6]),(0,[z159,z0,z1,z2,z3,z5,z6]),(0,[z51,z0,z1,z3,z5,z6,z43]),(0,[z0,z1,z2,z3,z5,z160,z6])],[(0,[z161,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z162]),(0,[z163,z0,z1,z2,z5,z6,z25]),(0,[z0,z1,z2,z3,z5,z164,z6]),(0,[z0,z1,z120,z3,z5,z165,z6]),(0,[z0,z1,z2,z3,z30,z5,z6]),(0,[z0,z1,z2,z5,z6,z25,z25])],[(0,[z0,z1,z2,z3,z166,z5,z6]),(0,[z47,z0,z1,z2,z63,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z50]),(0,[z167,z0,z1,z2,z3,z5,z6])],[(0,[z1,z46,z2,z8,z3,z5,z6]),(1,[z0,z1,z2,z5,z49,z25]),(0,[z0,z1,z2,z3,z168,z5,z6]),(0,[z51,z0,z1,z2,z3,z5,z6])],[(0,[z169,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z145,z134,z6])],[(0,[z42,z0,z1,z3,z27,z5,z6]),(0,[z146,z0,z1,z3,z5,z14,z6]),(0,[z0,z170,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z171]),(0,[z0,z172,z1,z2,z3,z5,z6])]],
   [[(0,[z144,z7,z0,z1,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z68]),(0,[z173,z0,z1,z2,z3,z5,z6]),(0,[z174,z0,z1,z2,z5,z6,z25]),(0,[z0,z1,z2,z3,z5,z175,z6])],[(0,[z176,z42,z0,z1,z3,z5,z6]),(0,[z7,z0,z1,z3,z20,z5,z6]),(0,[z0,z1,z2,z3,z177,z5,z6]),(0,[z0,z1,z178,z2,z3,z5,z6]),(0,[z179,z0,z1,z180,z3,z5,z6]),(0,[z181,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z182,z5,z6]),(0,[z183,z0,z1,z2,z41,z5,z6])],[(0,[z184,z42,z0,z1,z3,z5,z6]),(1,[z0,z1,z21,z3,z5,z6]),(0,[z185,z0,z1,z2,z3,z5,z6]),(0,[z0,z116,z1,z2,z3,z5,z6])],[(0,[z101,z0,z1,z2,z3,z186,z6]),(0,[z42,z0,z1,z3,z5,z117,z6]),(1,[z0,z1,z2,z5,z187,z6]),(0,[z0,z1,z2,z3,z5,z6,z188]),(0,[z0,z1,z2,z3,z5,z189,z25]),(0,[z66,z0,z1,z2,z5,z6,z25])],[(1,[z190,z0,z1,z3,z5,z6]),(0,[z191,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z192,z5,z6])],[(0,[z0,z1,z193,z2,z3,z5,z6]),(0,[z0,z1,z2,z194,z3,z5,z6]),(0,[z0,z1,z2,z195,z3,z5,z6]),(0,[z196,z0,z1,z2,z3,z5,z6]),(0,[z197,z0,z1,z2,z3,z5,z6])],[(0,[z0,z1,z46,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z198,z5,z6]),(0,[z7,z0,z1,z199,z3,z5,z6]),(0,[z7,z0,z1,z3,z5,z134,z6]),(0,[z0,z1,z2,z3,z5,z200,z6]),(0,[z0,z1,z2,z3,z27,z14,z6]),(0,[z105,z0,z1,z2,z3,z26,z6]),(0,[z201,z0,z1,z3,z5,z15,z6]),(0,[z202,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z203,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z204]),(0,[z0,z1,z2,z3,z5,z6,z205]),(0,[z0,z1,z2,z3,z206,z5,z6]),(0,[z0,z207,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z208,z5,z165,z6]),(0,[z0,z1,z2,z3,z5,z6,z28]),(0,[z0,z1,z209,z2,z3,z5,z6])],[(0,[z210,z0,z1,z2,z41,z5,z6]),(0,[z0,z18,z1,z2,z3,z20,z6]),(0,[z0,z1,z2,z3,z5,z6,z71]),(0,[z0,z1,z2,z3,z5,z211,z6])]],
   [[(0,[z42,z0,z212,z1,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z5,z6]),(0,[z0,z213,z1,z2,z3,z5,z6])],[(0,[z42,z0,z214,z1,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z215]),(0,[z216,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z217])],[(0,[z176,z0,z1,z2,z3,z5,z6]),(0,[z7,z0,z18,z1,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z218,z6]),(0,[z219,z0,z1,z2,z3,z5,z6]),(0,[z91,z0,z1,z2,z3,z5,z220]),(0,[z0,z1,z2,z3,z5,z6,z221]),(0,[z0,z1,z37,z3,z127,z5,z6])],[(0,[z42,z222,z0,z1,z3,z5,z6]),(0,[z223,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z30,z5,z117,z6]),(0,[z0,z1,z2,z145,z5,z6,z25])],[(0,[z0,z1,z2,z224,z3,z5,z6]),(1,[z42,z7,z1,z3,z5,z6]),(0,[z225,z42,z0,z1,z3,z5,z6]),(1,[z7,z1,z46,z3,z5,z6]),(0,[z7,z0,z1,z3,z5,z165,z6]),(0,[z0,z1,z3,z5,z226,z14,z6]),(0,[z227,z0,z1,z2,z3,z5,z6]),(0,[z228,z0,z1,z2,z3,z5,z6]),(0,[z229,z0,z1,z2,z3,z5,z6]),(0,[z0,z18,z1,z2,z41,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z230]),(0,[z179,z0,z2,z3,z5,z6,z231]),(0,[z0,z1,z2,z3,z232,z5,z6])],[(0,[z0,z1,z2,z3,z5,z233,z6]),(0,[z0,z1,z2,z234,z3,z5,z6])],[(0,[z0,z235,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z236,z6]),(0,[z210,z42,z0,z1,z3,z5,z6]),(1,[z0,z2,z3,z5,z6,z50]),(0,[z0,z1,z237,z2,z3,z5,z6]),(1,[z0,z104,z2,z3,z5,z189]),(0,[z144,z0,z110,z2,z3,z5,z6])],[(0,[z238,z0,z1,z2,z3,z5,z6]),(0,[z79,z0,z1,z2,z3,z5,z6]),(0,[z42,z0,z1,z34,z3,z5,z6]),(0,[z0,z1,z2,z158,z5,z6,z25]),(1,[z239,z1,z2,z3,z5,z68]),(0,[z0,z1,z2,z240,z3,z5,z6]),(0,[z0,z1,z2,z3,z241,z5,z6]),(0,[z0,z212,z1,z35,z3,z5,z6]),(0,[z242,z0,z1,z2,z3,z5,z6])]],
   [[(0,[z0,z1,z2,z3,z20,z26,z6]),(0,[z0,z1,z2,z3,z5,z243,z6])],[(0,[z0,z1,z2,z244,z3,z5,z6]),(0,[z0,z1,z2,z5,z187,z14,z6]),(0,[z0,z1,z2,z3,z5,z49,z25]),(0,[z245,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z246,z6])],[(0,[z42,z0,z1,z46,z3,z5,z6]),(0,[z0,z116,z2,z106,z3,z5,z6]),(0,[z0,z1,z2,z247,z3,z5,z6]),(0,[z248,z0,z1,z2,z3,z5,z6])],[(1,[z0,z2,z3,z177,z5,z6]),(0,[z0,z1,z2,z249,z3,z5,z6]),(0,[z250,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z251,z3,z5,z6]),(0,[z0,z1,z2,z5,z6,z25,z215])],[(0,[z42,z0,z1,z3,z5,z60,z6]),(0,[z42,z0,z1,z2,z41,z5,z6]),(0,[z0,z1,z2,z3,z5,z252,z6]),(1,[z253,z0,z2,z3,z5,z6]),(0,[z51,z0,z213,z2,z3,z5,z6])],[(0,[z225,z0,z1,z2,z3,z5,z6]),(0,[z239,z0,z1,z2,z3,z145,z5])],[(0,[z101,z222,z0,z2,z3,z5,z6]),(0,[z254,z0,z1,z2,z3,z5,z6]),(0,[z144,z0,z1,z2,z3,z5,z25]),(0,[z0,z1,z255,z2,z3,z5,z6])],[(0,[z42,z0,z1,z256,z3,z5,z6]),(1,[z42,z0,z1,z5,z6,z25]),(0,[z210,z0,z1,z2,z3,z5,z6]),(0,[z118,z0,z1,z2,z3,z5,z6]),(0,[z257,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z258])]],
   [[(1,[z47,z1,z2,z158,z5,z6]),(1,[z163,z0,z1,z3,z15,z6]),(0,[z0,z1,z2,z3,z5,z259,z6]),(0,[z77,z0,z1,z2,z41,z5,z6]),(0,[z0,z1,z2,z3,z145,z5,z260])],[(0,[z0,z1,z2,z3,z5,z261,z6]),(0,[z0,z1,z2,z262,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z263,z6]),(0,[z0,z1,z2,z3,z5,z264,z6]),(0,[z0,z1,z2,z265,z3,z5,z6]),(0,[z0,z1,z2,z5,z6,z43,z25]),(0,[z0,z1,z2,z3,z5,z6,z266])],[(0,[z0,z1,z34,z2,z41,z5,z6])],[(0,[z0,z267,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z268,z5,z6]),(0,[z42,z42,z0,z1,z3,z5,z6]),(0,[z97,z7,z0,z1,z3,z5,z6]),(0,[z0,z1,z120,z78,z3,z5,z6]),(0,[z269,z0,z1,z2,z3,z5,z6])],[(0,[z0,z1,z2,z3,z5,z270,z6]),(1,[z0,z1,z234,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z271])],[(0,[z0,z2,z3,z20,z5,z92,z6])],[(0,[z91,z19,z0,z2,z3,z5,z6]),(0,[z47,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z272,z5,z6]),(0,[z0,z212,z1,z78,z3,z5,z6]),(0,[z0,z1,z2,z106,z5,z6,z25]),(0,[z0,z1,z2,z3,z5,z273,z6])],[(0,[z0,z1,z2,z3,z274,z5,z6]),(0,[z275,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z276,z6]),(0,[z0,z1,z2,z41,z277,z5,z6])]],
   [[(1,[z0,z1,z244,z3,z5,z6]),(0,[z7,z7,z0,z1,z3,z5,z6]),(1,[z48,z1,z2,z63,z5,z6]),(1,[z0,z1,z2,z3,z5,z278]),(1,[z0,z1,z2,z5,z6,z25])],[(0,[z0,z1,z2,z3,z5,z279,z6]),(0,[z0,z1,z2,z5,z14,z6,z25])],[(0,[z0,z1,z2,z3,z5,z280,z6]),(0,[z47,z1,z2,z3,z158,z5,z6]),(0,[z0,z1,z2,z3,z5,z281,z6]),(1,[z0,z1,z2,z3,z5,z33]),(0,[z222,z0,z1,z2,z5,z6,z25]),(0,[z282,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z277,z5,z6])],[(0,[z283,z0,z1,z2,z3,z5,z6]),(0,[z19,z0,z1,z2,z5,z6,z25]),(0,[z0,z1,z2,z3,z5,z226,z6]),(0,[z0,z1,z284,z2,z3,z5,z6]),(0,[z0,z1,z2,z78,z41,z5,z6]),(0,[z0,z1,z285,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z286,z6])],[(0,[z42,z0,z1,z2,z3,z5,z6]),(0,[z287,z0,z1,z2,z3,z5,z6]),(0,[z0,z288,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z289,z3,z5,z6]),(0,[z66,z0,z1,z290,z3,z5,z6]),(1,[z31,z0,z1,z2,z3,z6])],[(0,[z291,z0,z1,z2,z3,z5,z6]),(0,[z42,z91,z0,z1,z3,z5,z6]),(0,[z0,z1,z2,z292,z3,z5,z6]),(0,[z293,z0,z1,z2,z3,z5,z6]),(1,[z0,z1,z284,z3,z5,z6]),(0,[z0,z212,z35,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z294,z6]),(0,[z0,z1,z295,z3,z5,z6,z43]),(0,[z0,z1,z2,z3,z5,z6,z100])],[(1,[z0,z1,z126,z2,z5,z6]),(0,[z0,z1,z2,z3,z296,z5,z6]),(0,[z42,z174,z0,z1,z3,z5,z6]),(0,[z118,z0,z1,z2,z3,z5,z49])],[(0,[z0,z1,z2,z3,z5,z297,z6]),(0,[z0,z1,z2,z3,z5,z6,z298]),(0,[z0,z1,z2,z3,z5,z6,z299]),(0,[z0,z1,z2,z3,z300,z5,z6]),(0,[z179,z0,z1,z2,z3,z5,z6]),(0,[z0,z104,z1,z2,z5,z6,z25]),(0,[z301,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z302]),(0,[z66,z0,z1,z2,z3,z30,z6])]],
   [[(0,[z0,z1,z2,z3,z303,z5,z6]),(0,[z210,z1,z2,z3,z5,z14,z6]),(0,[z0,z2,z3,z5,z304,z14,z6]),(1,[z0,z1,z2,z153,z5,z6]),(1,[z0,z1,z2,z5,z68,z25]),(0,[z201,z0,z1,z2,z41,z5,z6]),(0,[z0,z1,z295,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z305])],[(0,[z306,z0,z1,z2,z3,z5,z6]),(0,[z0,z307,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z5,z60,z6,z25])],[(0,[z0,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z308,z6]),(0,[z0,z1,z34,z2,z3,z5,z6]),(0,[z0,z1,z295,z2,z3,z27,z6]),(0,[z51,z0,z1,z2,z3,z5,z165]),(0,[z0,z1,z309,z2,z5,z6,z25]),(0,[z0,z1,z2,z3,z134,z6,z260])],[(0,[z7,z0,z267,z1,z3,z5,z6]),(0,[z42,z0,z1,z310,z3,z5,z6]),(0,[z7,z0,z1,z29,z3,z5,z6]),(0,[z0,z1,z2,z41,z158,z5,z6]),(0,[z0,z1,z2,z3,z311,z5,z6]),(0,[z0,z1,z2,z3,z5,z312,z6]),(0,[z0,z1,z313,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z314,z5,z6])],[(0,[z7,z0,z1,z78,z3,z5,z6]),(0,[z51,z0,z315,z2,z3,z5,z6])],[(0,[z42,z0,z1,z3,z5,z189,z6]),(0,[z316,z7,z0,z1,z3,z5,z6]),(0,[z239,z7,z0,z1,z3,z5,z6]),(0,[z7,z0,z1,z3,z5,z6,z25]),(0,[z0,z1,z2,z41,z63,z5,z6]),(0,[z0,z1,z2,z3,z5,z317,z6]),(0,[z318,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z115,z5,z6,z25]),(0,[z319,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z320,z2,z3,z5,z6]),(0,[z144,z0,z1,z2,z5,z6,z25]),(0,[z0,z1,z2,z321,z3,z5,z6])],[(0,[z0,z1,z2,z3,z5,z322,z6]),(1,[z0,z1,z323,z3,z5,z6]),(0,[z91,z7,z0,z1,z3,z5,z6]),(0,[z0,z1,z2,z3,z158,z5,z6]),(0,[z324,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z325,z5,z6]),(0,[z0,z1,z2,z326,z3,z5,z6])],[(0,[z7,z0,z1,z59,z3,z5,z6]),(0,[z7,z0,z1,z3,z115,z5,z6]),(0,[z0,z1,z2,z3,z5,z327,z6]),(0,[z328,z0,z1,z2,z3,z5,z6]),(0,[z0,z18,z2,z3,z20,z5,z6]),(1,[z0,z1,z2,z208,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z329])]],
   [[(0,[z0,z1,z2,z330,z3,z5,z6]),(0,[z0,z104,z1,z2,z3,z5,z231]),(0,[z51,z0,z1,z2,z41,z5,z6])],[(0,[z0,z1,z331,z2,z3,z5,z6]),(0,[z42,z0,z1,z106,z3,z5,z6]),(0,[z0,z1,z332,z2,z3,z5,z6]),(0,[z0,z1,z2,z5,z6,z305,z25])],[(0,[z333,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z334,z6]),(1,[z0,z1,z3,z5,z226,z6]),(1,[z0,z1,z2,z5,z189,z25]),(0,[z0,z1,z2,z29,z3,z5,z6])],[(0,[z101,z0,z2,z3,z5,z6,z231]),(0,[z0,z1,z2,z78,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z335])],[(0,[z42,z0,z1,z3,z20,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z336]),(0,[z0,z1,z2,z63,z3,z5,z6]),(0,[z337,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z338,z5,z6]),(0,[z339,z0,z1,z2,z3,z5,z6])],[(0,[z0,z1,z126,z2,z3,z5,z6]),(0,[z7,z0,z1,z3,z145,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z340]),(0,[z0,z1,z341,z2,z3,z5,z6]),(0,[z0,z116,z1,z2,z106,z5,z6])],[(1,[z0,z1,z2,z3,z186,z6]),(0,[z342,z42,z0,z1,z3,z5,z6]),(0,[z190,z0,z1,z3,z158,z5,z6]),(0,[z146,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z41,z5,z92,z6]),(1,[z0,z1,z3,z5,z343,z6]),(0,[z0,z1,z2,z3,z5,z344,z6]),(0,[z345,z0,z1,z2,z5,z6,z25])],[(0,[z7,z0,z1,z3,z30,z5,z6]),(0,[z66,z48,z0,z1,z2,z5,z6]),(0,[z0,z1,z35,z2,z3,z5,z6]),(0,[z0,z346,z1,z2,z3,z5,z6]),(1,[z0,z1,z2,z29,z30,z6])]],
   [[(0,[z0,z1,z347,z2,z3,z5,z6]),(0,[z0,z1,z2,z348,z3,z5,z6]),(0,[z201,z0,z1,z2,z3,z5,z6])],[(0,[z42,z0,z1,z3,z5,z134,z6]),(0,[z42,z51,z0,z1,z3,z5,z6]),(0,[z0,z1,z46,z2,z41,z5,z6]),(0,[z0,z1,z2,z3,z5,z92,z6]),(0,[z0,z1,z83,z3,z20,z5,z6]),(0,[z0,z1,z2,z5,z6,z6,z25])],[(0,[z42,z0,z1,z3,z5,z6,z260]),(0,[z42,z0,z1,z295,z3,z5,z6]),(0,[z47,z0,z1,z2,z3,z5,z327]),(0,[z0,z1,z284,z3,z5,z49,z6])],[(0,[z267,z1,z59,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z20,z14,z6]),(0,[z0,z349,z1,z2,z3,z5,z6]),(0,[z0,z2,z78,z3,z5,z6,z231]),(0,[z0,z350,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z351,z6]),(0,[z352,z0,z1,z2,z3,z5,z6]),(0,[z24,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z353,z5,z134,z6])],[(0,[z0,z354,z1,z2,z3,z5,z6]),(0,[z0,z1,z355,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z68,z25]),(0,[z0,z1,z2,z3,z356,z5,z6]),(0,[z0,z1,z2,z3,z357,z5,z6]),(0,[z0,z1,z120,z2,z5,z6,z25]),(0,[z0,z1,z358,z2,z3,z5,z6]),(1,[z0,z1,z321,z3,z5,z6]),(0,[z0,z1,z2,z3,z145,z5,z6])],[(0,[z0,z1,z2,z359,z3,z5,z6]),(0,[z360,z0,z1,z2,z3,z5,z6]),(0,[z0,z361,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z37,z3,z5,z6])],[(0,[z42,z0,z1,z2,z3,z280,z6]),(0,[z362,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z363,z2,z3,z5,z6])],[(0,[z342,z0,z1,z2,z3,z5,z6]),(0,[z42,z0,z1,z3,z127,z5,z6]),(0,[z364,z0,z1,z2,z3,z5,z6]),(0,[z0,z212,z1,z2,z5,z6,z25]),(0,[z0,z1,z3,z5,z165,z6,z43]),(0,[z0,z1,z2,z5,z165,z6,z25]),(0,[z0,z1,z2,z41,z41,z5,z6])]],
   [[(0,[z42,z163,z0,z1,z3,z5,z6]),(0,[z183,z7,z0,z1,z3,z5,z6]),(0,[z91,z0,z2,z3,z115,z5,z6]),(0,[z0,z1,z34,z295,z3,z5,z6])],[(0,[z0,z1,z365,z2,z3,z5,z6]),(0,[z366,z42,z0,z1,z3,z5,z6]),(0,[z0,z1,z2,z5,z6,z68,z25]),(0,[z0,z1,z2,z3,z5,z367,z6]),(0,[z368,z0,z1,z2,z3,z5,z6]),(0,[z0,z369,z1,z2,z3,z5,z6]),(1,[z0,z1,z290,z3,z5,z6])],[(0,[z0,z1,z2,z370,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z371,z6]),(0,[z0,z1,z2,z372,z3,z5,z6]),(0,[z0,z212,z2,z3,z5,z6,z231]),(1,[z179,z0,z2,z3,z5,z231]),(0,[z0,z373,z1,z2,z3,z5,z6])],[(1,[z201,z0,z78,z3,z5,z6])],[(0,[z0,z374,z1,z2,z3,z5,z6]),(0,[z375,z0,z1,z2,z3,z5,z6])],[(0,[z101,z42,z0,z1,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z376])],[(0,[z210,z7,z0,z1,z3,z5,z6]),(0,[z0,z1,z2,z3,z377,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z378]),(0,[z0,z1,z295,z3,z27,z5,z6])],[(0,[z379,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z3,z20,z5,z343,z6]),(0,[z0,z1,z2,z3,z380,z5,z6]),(0,[z381,z0,z1,z2,z5,z6,z25])]],
   [[(0,[z382,z0,z1,z2,z3,z5,z6]),(1,[z19,z267,z2,z3,z5,z6]),(0,[z0,z1,z383,z2,z3,z5,z6])],[(0,[z0,z1,z2,z3,z5,z384,z6]),(0,[z0,z1,z2,z3,z5,z231,z25]),(0,[z0,z1,z2,z3,z5,z6,z385]),(0,[z386,z0,z1,z2,z3,z5,z6]),(0,[z144,z0,z1,z321,z3,z5,z6])],[(0,[z366,z0,z1,z2,z3,z5,z6]),(0,[z118,z0,z1,z2,z41,z5,z6]),(0,[z179,z0,z1,z2,z3,z5,z189])],[(0,[z387,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z388,z2,z3,z5,z6])],[(0,[z7,z0,z116,z1,z3,z5,z6]),(0,[z1,z2,z63,z3,z158,z5,z6]),(0,[z48,z0,z116,z1,z2,z5,z6]),(0,[z0,z104,z2,z78,z3,z5,z6]),(0,[z0,z389,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z20,z5,z6,z25]),(0,[z174,z0,z1,z34,z3,z5,z6]),(0,[z0,z1,z390,z2,z3,z5,z6]),(0,[z0,z1,z2,z41,z3,z5,z60])],[(0,[z0,z1,z2,z3,z391,z5,z6]),(0,[z7,z0,z1,z3,z5,z6,z231]),(0,[z7,z0,z1,z2,z5,z6,z25]),(0,[z222,z0,z2,z3,z5,z92,z6]),(0,[z0,z18,z1,z2,z3,z92,z6]),(0,[z0,z1,z2,z3,z5,z60,z231])],[(0,[z101,z0,z1,z2,z3,z5,z6]),(0,[z0,z267,z1,z2,z41,z5,z6]),(0,[z42,z0,z1,z8,z3,z5,z6]),(0,[z0,z1,z2,z3,z392,z5,z6]),(0,[z105,z1,z2,z3,z5,z6,z68]),(0,[z239,z1,z2,z3,z5,z6,z68]),(0,[z393,z0,z1,z2,z3,z5,z6]),(0,[z201,z0,z1,z295,z3,z5,z6]),(0,[z0,z1,z2,z5,z6,z231,z25]),(0,[z0,z1,z2,z41,z5,z117,z6]),(0,[z0,z1,z2,z394,z41,z5,z6]),(1,[z0,z1,z2,z353,z5,z6])],[(0,[z0,z1,z2,z3,z5,z6,z395]),(0,[z0,z1,z2,z3,z396,z5,z6]),(0,[z397,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z41,z3,z5,z6])]],
   [[(0,[z7,z0,z1,z3,z5,z252,z6]),(0,[z398,z0,z1,z2,z3,z5,z6]),(0,[z399,z0,z1,z2,z3,z5,z6]),(0,[z0,z400,z1,z2,z3,z5,z6])],[(0,[z47,z0,z1,z2,z41,z5,z6]),(0,[z0,z1,z2,z3,z401,z5,z6]),(0,[z0,z1,z2,z41,z5,z6,z231]),(0,[z174,z0,z1,z2,z41,z5,z6]),(0,[z0,z1,z2,z3,z5,z117,z6]),(0,[z144,z0,z1,z2,z3,z6,z260])],[(0,[z0,z1,z2,z3,z3,z5,z6]),(0,[z0,z1,z2,z402,z3,z5,z6]),(0,[z0,z1,z2,z3,z403,z5,z6]),(0,[z0,z1,z35,z3,z127,z5,z6]),(0,[z0,z104,z2,z3,z5,z92,z6]),(0,[z0,z1,z2,z29,z3,z5,z160]),(0,[z404,z0,z1,z2,z3,z5,z6]),(0,[z405,z0,z1,z2,z3,z5,z6])],[(0,[z406,z0,z1,z2,z3,z5,z6]),(0,[z48,z0,z1,z2,z5,z6,z25]),(0,[z407,z0,z1,z2,z3,z5,z6])],[(0,[z0,z1,z2,z3,z5,z408,z6]),(0,[z0,z1,z2,z3,z409,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z231]),(0,[z410,z0,z1,z2,z41,z5,z6])],[(0,[z0,z349,z2,z3,z5,z49,z6]),(1,[z0,z213,z2,z3,z5,z6]),(1,[z0,z1,z2,z5,z6,z411]),(0,[z0,z1,z2,z3,z5,z412,z6]),(0,[z0,z1,z2,z5,z6,z25,z413])],[(1,[z0,z1,z2,z5,z6,z298]),(0,[z414,z0,z1,z2,z3,z5,z6]),(0,[z183,z0,z1,z2,z3,z5,z25])],[(0,[z0,z1,z415,z2,z3,z5,z6]),(0,[z0,z1,z2,z416,z3,z5,z6]),(0,[z228,z0,z1,z3,z5,z6,z68]),(0,[z0,z1,z2,z3,z5,z417,z6]),(0,[z0,z1,z2,z3,z6,z305,z25])]],
   [[(0,[z418,z0,z1,z2,z3,z5,z6]),(1,[z0,z1,z3,z5,z419,z6])],[(0,[z179,z0,z1,z2,z330,z5,z6]),(0,[z0,z1,z2,z5,z189,z6,z420]),(1,[z51,z0,z1,z3,z5,z43])],[(0,[z47,z0,z1,z2,z3,z5,z87]),(0,[z105,z0,z1,z2,z5,z6,z25]),(0,[z239,z0,z1,z2,z5,z6,z25]),(0,[z91,z0,z1,z36,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z421,z6]),(0,[z179,z0,z1,z2,z41,z5,z6])],[(0,[z7,z0,z1,z422,z3,z5,z6]),(0,[z7,z0,z1,z3,z274,z5,z6]),(0,[z0,z1,z2,z3,z5,z423,z6]),(0,[z0,z1,z2,z3,z424,z5,z6]),(0,[z91,z0,z1,z2,z3,z5,z278]),(0,[z91,z0,z1,z2,z5,z6,z25]),(1,[z0,z1,z180,z3,z5,z6]),(0,[z425,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z295,z2,z41,z5,z6]),(0,[z0,z1,z315,z2,z3,z5,z6])],[(0,[z42,z179,z0,z1,z3,z5,z6]),(0,[z47,z91,z0,z1,z2,z5,z6]),(0,[z163,z0,z1,z2,z3,z5,z6])],[(0,[z7,z0,z1,z3,z5,z426,z6]),(0,[z7,z105,z0,z1,z3,z5,z6]),(0,[z48,z0,z1,z2,z30,z5,z6]),(0,[z0,z1,z2,z41,z26,z5,z6]),(0,[z0,z212,z1,z2,z3,z5,z6]),(0,[z91,z0,z1,z2,z115,z5,z6]),(0,[z0,z1,z2,z3,z5,z427,z6]),(0,[z0,z1,z2,z428,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z429,z6])],[(0,[z101,z0,z2,z106,z3,z5,z6]),(0,[z0,z1,z2,z394,z3,z5,z6]),(0,[z163,z0,z1,z2,z3,z27,z6]),(0,[z430,z0,z1,z2,z3,z5,z6]),(0,[z0,z431,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z145,z5,z134])],[(0,[z0,z1,z2,z432,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z433,z6]),(0,[z0,z1,z2,z232,z5,z6,z25])]],
   [[(0,[z7,z0,z1,z35,z3,z5,z6]),(0,[z0,z1,z2,z3,z26,z5,z6]),(0,[z0,z1,z2,z434,z3,z5,z6]),(0,[z0,z1,z120,z2,z3,z5,z43])],[(0,[z0,z1,z2,z435,z3,z5,z6]),(0,[z174,z0,z1,z2,z3,z5,z6]),(1,[z0,z1,z436,z3,z5,z6])],[(0,[z42,z0,z1,z59,z3,z5,z6]),(0,[z42,z0,z1,z3,z115,z5,z6]),(0,[z210,z0,z1,z2,z3,z26,z6]),(0,[z0,z437,z1,z2,z3,z5,z6]),(0,[z239,z0,z1,z2,z153,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z438]),(0,[z0,z439,z1,z2,z3,z5,z6])],[(0,[z440,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z441,z2,z3,z5,z6]),(0,[z66,z0,z1,z2,z5,z117,z6])],[(0,[z0,z1,z2,z3,z5,z426,z6]),(0,[z410,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z442,z6]),(0,[z66,z0,z1,z2,z3,z5,z6]),(0,[z31,z0,z1,z2,z5,z6,z25])],[(0,[z381,z0,z1,z2,z3,z5,z6]),(0,[z7,z0,z443,z1,z3,z5,z6]),(0,[z444,z0,z1,z2,z3,z5,z6]),(0,[z445,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z34,z2,z127,z5,z6]),(1,[z0,z1,z2,z5,z6,z446])],[(0,[z42,z0,z1,z2,z3,z198,z6]),(0,[z447,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z448])],[(0,[z201,z7,z0,z1,z3,z5,z6])]],
   [[(0,[z7,z0,z1,z120,z3,z5,z6]),(0,[z0,z1,z2,z3,z449,z5,z6]),(0,[z0,z1,z2,z450,z3,z5,z6]),(0,[z451,z0,z1,z2,z3,z5,z6]),(1,[z0,z1,z120,z3,z5,z165]),(0,[z0,z1,z2,z30,z5,z6,z25])],[(0,[z101,z0,z267,z2,z3,z5,z6]),(0,[z19,z0,z2,z3,z5,z6,z231]),(0,[z0,z1,z2,z3,z5,z452,z6]),(0,[z80,z0,z2,z3,z158,z5,z6]),(0,[z0,z453,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z411]),(0,[z66,z0,z1,z2,z3,z134,z6])],[(0,[z32,z0,z1,z2,z3,z5,z6]),(0,[z42,z0,z1,z3,z30,z5,z6]),(0,[z7,z0,z1,z3,z158,z5,z6]),(0,[z0,z1,z2,z3,z5,z454,z6]),(0,[z1,z2,z3,z26,z5,z14,z6]),(0,[z0,z1,z35,z2,z41,z5,z6]),(0,[z0,z1,z2,z3,z5,z343,z6]),(0,[z0,z1,z2,z3,z455,z5,z6]),(0,[z0,z1,z2,z3,z456,z5,z6])],[(0,[z457,z42,z0,z1,z3,z5,z6]),(0,[z118,z1,z2,z3,z5,z14,z6]),(0,[z118,z0,z1,z2,z3,z5,z68]),(0,[z0,z1,z2,z3,z5,z6,z458]),(0,[z0,z1,z120,z3,z5,z15,z6]),(0,[z0,z1,z2,z5,z6,z25,z459])],[(0,[z460,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z41,z5,z6,z43]),(0,[z461,z0,z1,z2,z3,z5,z6])],[(0,[z462,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z463,z3,z5,z6]),(0,[z163,z0,z1,z3,z5,z15,z6]),(1,[z0,z315,z2,z3,z5,z6]),(0,[z0,z464,z1,z2,z3,z5,z6]),(0,[z183,z0,z1,z2,z5,z6,z25]),(0,[z0,z1,z2,z5,z134,z6,z25]),(0,[z0,z1,z2,z3,z5,z465,z6])],[(0,[z0,z1,z466,z2,z3,z5,z6]),(0,[z0,z212,z1,z3,z5,z15,z6]),(0,[z222,z0,z1,z2,z3,z20,z6]),(1,[z0,z1,z2,z41,z5,z60]),(0,[z467,z0,z1,z2,z3,z5,z6])],[(0,[z0,z1,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z468,z5,z6]),(0,[z42,z0,z1,z3,z5,z6,z68]),(0,[z0,z1,z2,z469,z3,z5,z6]),(0,[z51,z7,z0,z1,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z33,z14]),(0,[z0,z1,z2,z3,z5,z6,z43]),(0,[z0,z1,z2,z3,z5,z6,z470])]],
   [[(1,[z135,z0,z1,z2,z5,z6]),(0,[z7,z0,z1,z63,z3,z5,z6]),(1,[z0,z1,z2,z330,z5,z6]),(0,[z0,z1,z2,z37,z41,z5,z6]),(1,[z0,z1,z2,z471,z5,z6])],[(0,[z0,z1,z323,z2,z3,z5,z6]),(0,[z7,z0,z1,z3,z5,z6,z340]),(1,[z0,z1,z3,z5,z6,z438]),(0,[z0,z1,z2,z3,z472,z5,z6]),(0,[z0,z1,z2,z473,z3,z5,z6]),(1,[z0,z1,z2,z41,z5,z6]),(0,[z0,z474,z1,z2,z3,z5,z6])],[(0,[z7,z19,z0,z1,z3,z5,z6]),(0,[z0,z1,z2,z3,z475,z5,z6]),(0,[z0,z1,z2,z3,z5,z476,z6]),(0,[z163,z0,z1,z295,z3,z5,z6]),(0,[z0,z1,z2,z477,z3,z5,z6]),(0,[z478,z0,z1,z2,z3,z5,z6])],[(0,[z222,z0,z1,z2,z41,z5,z6]),(0,[z0,z1,z2,z479,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z480,z6])],[(0,[z19,z0,z1,z2,z41,z5,z6]),(0,[z457,z0,z1,z2,z3,z5,z6]),(0,[z105,z0,z1,z2,z3,z14,z6]),(0,[z0,z1,z2,z3,z5,z6,z481]),(0,[z0,z1,z2,z5,z165,z6,z411]),(0,[z0,z1,z2,z3,z5,z6,z482])],[(0,[z19,z267,z1,z2,z3,z5,z6]),(0,[z7,z0,z1,z3,z5,z92,z6]),(1,[z0,z1,z2,z483,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z420])],[(0,[z484,z42,z0,z1,z3,z5,z6]),(0,[z42,z239,z0,z1,z3,z5,z6]),(0,[z0,z1,z2,z3,z485,z5,z6]),(0,[z1,z2,z3,z5,z14,z6,z68]),(0,[z118,z1,z2,z3,z5,z49,z6]),(0,[z486,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z487,z3,z5,z6]),(0,[z0,z1,z2,z488,z3,z5,z6])],[(0,[z7,z0,z1,z3,z5,z14,z6]),(0,[z0,z1,z2,z3,z5,z6,z489]),(0,[z490,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z491,z6]),(0,[z0,z1,z2,z3,z5,z492,z6])]],
   [[(1,[z42,z0,z1,z3,z5,z6]),(0,[z0,z18,z1,z2,z5,z6,z25]),(1,[z0,z1,z2,z5,z231,z25]),(0,[z0,z1,z2,z41,z5,z189,z6])],[(0,[z7,z0,z1,z37,z3,z5,z6]),(0,[z0,z1,z493,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z494,z6]),(0,[z0,z1,z3,z5,z15,z6,z43]),(0,[z0,z1,z2,z5,z15,z6,z25]),(0,[z0,z1,z2,z3,z5,z6,z495]),(0,[z0,z1,z2,z3,z5,z6,z446])],[(0,[z0,z1,z2,z496,z3,z5,z6]),(0,[z135,z0,z1,z2,z3,z5,z6]),(0,[z387,z7,z0,z1,z3,z5,z6]),(0,[z7,z0,z104,z1,z3,z5,z6]),(0,[z190,z0,z1,z2,z3,z5,z6]),(0,[z0,z497,z1,z2,z3,z5,z6]),(1,[z222,z0,z2,z3,z92,z6]),(0,[z179,z0,z1,z2,z498,z5,z6]),(0,[z499,z0,z1,z2,z3,z5,z6])],[(0,[z0,z1,z2,z3,z5,z500,z6]),(0,[z48,z1,z2,z63,z3,z5,z6]),(0,[z0,z1,z2,z41,z5,z14,z6]),(0,[z0,z1,z2,z41,z501,z5,z6]),(0,[z0,z1,z502,z2,z3,z5,z6])],[(0,[z0,z1,z2,z503,z3,z5,z6]),(0,[z504,z0,z1,z2,z3,z5,z6]),(0,[z7,z0,z1,z3,z5,z15,z6]),(0,[z0,z1,z2,z483,z3,z5,z6]),(0,[z174,z0,z1,z3,z127,z5,z6]),(0,[z51,z0,z1,z2,z505,z5,z6]),(0,[z506,z0,z1,z2,z3,z5,z6]),(1,[z0,z1,z507,z3,z5,z6])],[(0,[z223,z7,z0,z1,z3,z5,z6]),(1,[z0,z1,z2,z450,z5,z6]),(0,[z222,z0,z18,z2,z3,z5,z6]),(0,[z0,z1,z2,z508,z3,z5,z6])],[(0,[z0,z1,z2,z509,z3,z5,z6]),(0,[z42,z7,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z8,z5,z6,z25]),(0,[z0,z1,z2,z3,z5,z14,z6]),(0,[z0,z1,z2,z3,z510,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z511]),(0,[z0,z2,z3,z5,z189,z6,z231]),(0,[z0,z1,z2,z3,z512,z5,z6]),(0,[z0,z1,z2,z3,z501,z5,z6])],[(0,[z484,z0,z1,z2,z3,z5,z6]),(0,[z253,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z513,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z514,z6]),(0,[z0,z1,z2,z106,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z278,z6]),(0,[z515,z0,z1,z2,z3,z5,z6]),(0,[z516,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z517,z3,z5,z6])]],
   [[(0,[z0,z1,z59,z2,z5,z6,z25]),(0,[z0,z1,z2,z3,z518,z5,z6]),(0,[z42,z0,z18,z1,z3,z5,z6]),(0,[z0,z1,z3,z136,z158,z5,z6]),(0,[z519,z0,z1,z2,z3,z5,z6]),(0,[z520,z0,z1,z2,z3,z5,z6]),(0,[z521,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z41,z5,z15,z6])],[(1,[z0,z1,z2,z3,z5,z6]),(0,[z101,z0,z1,z2,z41,z5,z6]),(0,[z0,z1,z2,z3,z145,z5,z25])],[(0,[z42,z0,z1,z3,z5,z165,z6]),(0,[z522,z0,z1,z2,z3,z5,z6]),(0,[z0,z104,z18,z2,z3,z5,z6]),(1,[z0,z1,z2,z473,z5,z6]),(0,[z0,z1,z34,z2,z37,z5,z6]),(0,[z51,z0,z1,z2,z265,z5,z6]),(0,[z72,z0,z1,z2,z5,z6,z25])],[(0,[z0,z1,z523,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z524,z5,z6]),(0,[z0,z1,z525,z2,z3,z5,z6]),(0,[z222,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z15,z6]),(0,[z0,z1,z2,z3,z5,z6,z526]),(0,[z0,z1,z2,z527,z3,z5,z6])],[(0,[z19,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z528,z6]),(0,[z529,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z530,z5,z6]),(0,[z531,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z532,z5,z6]),(0,[z0,z1,z2,z533,z3,z5,z6]),(0,[z0,z1,z2,z3,z471,z5,z6])],[(0,[z144,z42,z0,z1,z3,z5,z6]),(0,[z534,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z41,z29,z5,z6]),(1,[z474,z1,z2,z3,z5,z6])],[(1,[z0,z1,z2,z3,z391,z6]),(0,[z0,z1,z2,z41,z5,z49,z6]),(0,[z0,z1,z535,z2,z3,z5,z6]),(0,[z0,z1,z295,z3,z127,z5,z6]),(1,[z0,z1,z2,z6,z305,z25])],[(0,[z42,z201,z0,z1,z3,z5,z6]),(0,[z0,z1,z2,z3,z536,z5,z6]),(0,[z0,z1,z2,z3,z537,z5,z6]),(0,[z538,z0,z1,z2,z3,z5,z6]),(0,[z66,z0,z1,z436,z3,z5,z6]),(1,[z404,z1,z2,z3,z5,z6])]],
   [[(0,[z0,z1,z2,z3,z64,z5,z6]),(0,[z539,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z540,z5,z6]),(0,[z0,z104,z1,z2,z3,z5,z6]),(0,[z541,z0,z1,z2,z3,z5,z6]),(0,[z542,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z208,z3,z5,z6])],[(0,[z118,z7,z0,z1,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z49,z6]),(0,[z543,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z180,z2,z3,z5,z6]),(0,[z0,z1,z2,z127,z5,z6,z25]),(0,[z0,z1,z2,z3,z5,z544,z6]),(0,[z144,z0,z1,z507,z3,z5,z6])],[(0,[z7,z1,z46,z2,z3,z5,z6]),(0,[z545,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z546])],[(0,[z7,z0,z1,z41,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z547,z6]),(0,[z0,z1,z309,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z548,z5,z6]),(0,[z144,z0,z1,z2,z3,z5,z60])],[(0,[z0,z1,z2,z3,z5,z419,z6]),(0,[z0,z1,z2,z549,z3,z5,z6]),(0,[z0,z1,z2,z29,z3,z5,z28])],[(0,[z7,z0,z1,z3,z5,z117,z6]),(0,[z0,z1,z2,z3,z550,z5,z6]),(0,[z210,z0,z1,z2,z3,z14,z6]),(0,[z0,z1,z2,z41,z27,z5,z6]),(0,[z0,z1,z120,z2,z41,z5,z6])],[(0,[z253,z0,z2,z3,z5,z14,z6]),(0,[z0,z1,z2,z5,z49,z6,z25]),(0,[z0,z1,z2,z3,z5,z6,z413]),(0,[z0,z1,z2,z3,z505,z5,z6]),(0,[z144,z0,z1,z2,z3,z5,z6])],[(0,[z91,z48,z0,z1,z2,z5,z6]),(0,[z0,z1,z551,z3,z26,z5,z6]),(1,[z228,z0,z1,z3,z5,z6]),(1,[z118,z1,z2,z3,z5,z49]),(0,[z163,z0,z1,z2,z41,z5,z6]),(0,[z0,z1,z552,z2,z3,z5,z6])]],
   [[(0,[z79,z0,z1,z59,z3,z5,z6]),(0,[z42,z0,z1,z3,z5,z279,z6]),(0,[z47,z7,z0,z1,z3,z5,z6]),(0,[z553,z0,z1,z2,z3,z5,z6]),(0,[z48,z0,z1,z2,z158,z5,z6]),(0,[z0,z554,z1,z2,z3,z5,z6]),(0,[z0,z212,z1,z2,z41,z5,z6]),(0,[z0,z1,z2,z3,z555,z5,z6]),(0,[z0,z1,z2,z3,z27,z5,z6]),(0,[z0,z556,z1,z2,z5,z6,z25])],[(0,[z42,z0,z1,z3,z5,z280,z6]),(0,[z179,z0,z104,z2,z3,z5,z6]),(0,[z0,z557,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z558,z6])],[(1,[z42,z0,z1,z3,z280,z6]),(1,[z7,z0,z1,z5,z6,z25]),(0,[z7,z0,z212,z1,z3,z5,z6]),(0,[z48,z0,z1,z2,z63,z5,z6]),(0,[z0,z1,z78,z3,z5,z6,z43]),(0,[z0,z1,z2,z5,z6,z25,z260]),(0,[z144,z474,z1,z2,z3,z5,z6])],[(0,[z559,z0,z1,z2,z3,z5,z6]),(0,[z144,z118,z0,z1,z2,z3,z5]),(0,[z560,z0,z1,z2,z3,z5,z6]),(0,[z561,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z562,z2,z41,z5,z6]),(0,[z563,z0,z1,z2,z3,z5,z6])],[(0,[z0,z1,z2,z564,z3,z5,z6]),(0,[z19,z0,z2,z106,z3,z5,z6]),(0,[z0,z1,z565,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z566,z5,z6]),(0,[z0,z1,z2,z41,z3,z5,z25]),(0,[z144,z404,z1,z2,z3,z5,z6])],[(0,[z42,z0,z1,z3,z296,z5,z6]),(0,[z567,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z568]),(0,[z0,z1,z2,z436,z3,z5,z6]),(1,[z144,z0,z1,z2,z5,z25])],[(0,[z101,z0,z1,z2,z3,z391,z6]),(0,[z42,z7,z0,z1,z3,z5,z6]),(0,[z42,z1,z2,z8,z3,z5,z6]),(0,[z7,z0,z1,z3,z569,z5,z6]),(0,[z287,z7,z0,z1,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z570,z6])],[(0,[z345,z0,z1,z2,z3,z5,z6]),(1,[z0,z1,z3,z64,z5,z6]),(0,[z0,z1,z2,z26,z5,z6,z25]),(0,[z0,z1,z2,z3,z571,z5,z6]),(0,[z0,z1,z2,z3,z572,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z573]),(0,[z66,z0,z1,z2,z41,z5,z6])]],
   [[(0,[z460,z0,z1,z2,z5,z14,z6]),(0,[z0,z574,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z575,z3,z5,z6]),(0,[z381,z0,z1,z2,z41,z5,z6])],[(0,[z179,z7,z0,z1,z3,z5,z6]),(0,[z7,z0,z1,z34,z3,z5,z6]),(1,[z210,z1,z2,z3,z14,z6]),(0,[z576,z0,z1,z2,z3,z5,z6]),(1,[z0,z1,z295,z3,z27,z6]),(0,[z0,z577,z1,z2,z3,z5,z6])],[(0,[z0,z1,z2,z578,z3,z5,z6]),(0,[z579,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z580,z6]),(0,[z0,z1,z2,z473,z5,z189,z6]),(0,[z66,z0,z1,z2,z29,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z581])],[(1,[z0,z1,z2,z3,z280,z6]),(0,[z42,z0,z1,z120,z3,z5,z6]),(0,[z582,z0,z1,z2,z3,z5,z6])],[(0,[z7,z0,z1,z3,z26,z5,z6]),(0,[z0,z1,z21,z63,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z583]),(0,[z174,z0,z1,z2,z127,z5,z6]),(0,[z0,z1,z2,z3,z5,z584,z6])],[(1,[z0,z1,z331,z3,z5,z6]),(0,[z42,z0,z1,z3,z158,z5,z6]),(0,[z0,z1,z2,z3,z569,z5,z6]),(1,[z0,z1,z2,z3,z5,z327]),(0,[z0,z1,z2,z3,z5,z585,z6]),(0,[z0,z1,z3,z127,z5,z15,z6]),(0,[z0,z1,z120,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z586])],[(0,[z587,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z588,z3,z5,z6]),(0,[z0,z1,z2,z589,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z590]),(0,[z0,z591,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z592])],[(0,[z19,z0,z267,z2,z3,z5,z6]),(0,[z381,z42,z0,z1,z3,z5,z6]),(0,[z227,z0,z1,z2,z3,z5,z14]),(0,[z0,z2,z3,z5,z92,z6,z231])]],
   [[(0,[z0,z1,z2,z3,z5,z593,z6]),(0,[z0,z1,z594,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z595,z5,z6]),(0,[z0,z1,z596,z2,z3,z5,z6]),(0,[z597,z0,z1,z2,z3,z5,z6])],[(0,[z42,z0,z267,z1,z3,z5,z6]),(0,[z42,z0,z1,z29,z3,z5,z6]),(0,[z0,z1,z256,z2,z3,z5,z6]),(0,[z0,z1,z551,z2,z3,z5,z6]),(0,[z598,z0,z1,z2,z3,z5,z6]),(0,[z0,z116,z1,z2,z5,z6,z25]),(0,[z0,z599,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z600,z3,z5,z6]),(1,[z0,z1,z2,z3,z5,z160]),(1,[z0,z1,z2,z3,z6,z305]),(1,[z144,z0,z1,z2,z3,z260])],[(0,[z222,z19,z0,z2,z3,z5,z6]),(0,[z42,z0,z1,z78,z3,z5,z6]),(0,[z0,z1,z2,z41,z5,z60,z6])],[(0,[z601,z0,z1,z2,z3,z5,z6]),(0,[z42,z0,z1,z3,z5,z6,z336]),(0,[z42,z0,z1,z63,z3,z5,z6]),(0,[z42,z0,z1,z3,z5,z6,z25]),(0,[z602,z0,z1,z2,z3,z5,z6]),(0,[z0,z116,z1,z2,z115,z5,z6]),(0,[z0,z1,z2,z3,z5,z603,z6]),(0,[z0,z1,z2,z3,z5,z604,z6]),(0,[z0,z1,z2,z3,z605,z5,z6]),(0,[z0,z1,z295,z2,z3,z15,z6]),(0,[z0,z1,z2,z606,z3,z5,z6]),(0,[z0,z1,z562,z2,z3,z5,z6])],[(0,[z607,z0,z1,z2,z3,z5,z6]),(0,[z101,z0,z2,z3,z20,z5,z6]),(0,[z333,z7,z0,z1,z3,z5,z6]),(0,[z48,z0,z1,z2,z41,z5,z6]),(0,[z0,z1,z2,z608,z3,z5,z6]),(0,[z0,z609,z1,z2,z3,z5,z6]),(1,[z0,z1,z2,z5,z6,z420]),(0,[z0,z1,z2,z3,z5,z6,z459]),(0,[z0,z1,z2,z5,z6,z610,z25]),(1,[z0,z1,z2,z44,z5,z6])],[(0,[z42,z19,z0,z1,z3,z5,z6]),(0,[z0,z1,z46,z2,z5,z6,z25]),(0,[z0,z1,z2,z3,z498,z5,z6]),(0,[z0,z1,z2,z3,z5,z60,z6])],[(1,[z105,z1,z2,z3,z26,z6]),(0,[z0,z1,z2,z479,z41,z5,z6]),(0,[z0,z1,z2,z3,z5,z611,z6]),(0,[z0,z1,z2,z612,z3,z5,z6])],[(0,[z0,z1,z2,z3,z5,z6,z613]),(0,[z42,z183,z0,z1,z3,z5,z6]),(0,[z201,z0,z1,z35,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z614,z6]),(0,[z0,z1,z2,z5,z117,z6,z25])]],
   [[(0,[z0,z1,z34,z78,z3,z5,z6])],[(0,[z0,z615,z1,z2,z3,z5,z6]),(0,[z0,z1,z3,z5,z6,z438,z68]),(1,[z0,z18,z2,z3,z20,z6]),(0,[z0,z616,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z41,z5,z6,z6])],[(0,[z617,z0,z1,z2,z3,z5,z6]),(0,[z80,z0,z1,z2,z3,z5,z6]),(0,[z490,z0,z1,z2,z41,z5,z6]),(0,[z40,z0,z1,z2,z3,z5,z6]),(0,[z618,z0,z1,z2,z3,z5,z6])],[(1,[z42,z0,z1,z41,z5,z6]),(0,[z42,z0,z1,z3,z145,z5,z6]),(0,[z7,z0,z1,z3,z5,z6,z43]),(0,[z239,z0,z1,z2,z41,z5,z6]),(0,[z0,z1,z619,z2,z3,z5,z6]),(0,[z0,z104,z1,z2,z3,z5,z189])],[(0,[z42,z66,z0,z1,z3,z5,z6]),(0,[z42,z0,z1,z37,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z620]),(0,[z0,z1,z2,z3,z5,z6,z6]),(0,[z144,z0,z1,z2,z3,z145,z6])],[(0,[z42,z0,z104,z1,z3,z5,z6]),(0,[z621,z0,z1,z2,z3,z5,z6]),(0,[z144,z0,z1,z2,z3,z5,z260])],[(0,[z7,z0,z1,z2,z3,z5,z6]),(0,[z210,z105,z1,z2,z3,z5,z6]),(0,[z0,z556,z1,z2,z3,z5,z6]),(0,[z622,z0,z1,z2,z3,z5,z6]),(0,[z623,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z624]),(0,[z242,z0,z1,z2,z5,z6,z25])],[(0,[z0,z1,z422,z2,z3,z5,z6]),(1,[z0,z1,z69,z3,z5,z6]),(0,[z625,z0,z1,z2,z3,z5,z6])]],
   [[(0,[z626,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z627,z5,z6]),(1,[z0,z1,z2,z145,z5,z25]),(0,[z144,z0,z1,z2,z3,z5,z134]),(0,[z0,z1,z2,z3,z5,z6,z628])],[(0,[z0,z1,z2,z3,z5,z629,z6]),(0,[z144,z0,z1,z2,z44,z5,z6])],[(0,[z0,z1,z2,z3,z630,z5,z6]),(0,[z0,z1,z331,z59,z3,z5,z6]),(0,[z222,z7,z0,z1,z3,z5,z6]),(0,[z0,z1,z2,z106,z41,z5,z6]),(0,[z0,z1,z290,z2,z3,z5,z6]),(0,[z0,z1,z2,z29,z3,z30,z6]),(0,[z0,z1,z2,z5,z134,z6,z446])],[(0,[z631,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z483,z5,z49,z6]),(0,[z632,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z120,z295,z3,z5,z6])],[(0,[z42,z47,z0,z1,z3,z5,z6]),(0,[z48,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z304,z6]),(0,[z0,z1,z3,z26,z5,z419,z6]),(0,[z118,z0,z1,z2,z3,z145,z5]),(0,[z0,z1,z2,z3,z5,z60,z49]),(0,[z222,z0,z1,z2,z3,z92,z6]),(0,[z0,z1,z2,z3,z5,z6,z633]),(0,[z0,z1,z2,z3,z5,z634,z6])],[(0,[z0,z1,z2,z2,z3,z5,z6]),(0,[z0,z1,z2,z635,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z636]),(1,[z0,z212,z35,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z637,z6])],[(0,[z210,z0,z1,z2,z5,z6,z25]),(0,[z638,z0,z1,z2,z3,z5,z6]),(0,[z118,z0,z1,z2,z5,z6,z25]),(0,[z201,z0,z1,z78,z3,z5,z6]),(0,[z0,z212,z1,z295,z3,z5,z6]),(0,[z0,z639,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z640,z5,z6])],[(0,[z641,z0,z1,z2,z3,z5,z6]),(0,[z7,z0,z1,z3,z5,z189,z6]),(0,[z0,z1,z642,z2,z3,z5,z6]),(0,[z239,z0,z1,z2,z450,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z220]),(0,[z0,z1,z2,z3,z5,z6,z643]),(0,[z51,z0,z1,z120,z3,z5,z6])]],
   [[(0,[z101,z0,z104,z2,z3,z5,z6]),(0,[z644,z42,z0,z1,z3,z5,z6]),(0,[z42,z0,z1,z3,z198,z5,z6]),(0,[z0,z2,z106,z3,z115,z5,z6]),(0,[z0,z1,z2,z3,z5,z645,z6])],[(0,[z201,z0,z2,z78,z3,z5,z6]),(0,[z174,z0,z1,z2,z37,z5,z6])],[(0,[z0,z267,z1,z244,z3,z5,z6]),(0,[z0,z267,z1,z2,z5,z6,z25]),(1,[z42,z0,z1,z3,z198,z6]),(0,[z42,z48,z0,z1,z3,z5,z6]),(0,[z646,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z647,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z648]),(0,[z239,z118,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z41,z5,z6,z68]),(0,[z201,z0,z212,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z649,z6])],[(0,[z7,z0,z1,z106,z3,z5,z6]),(0,[z316,z0,z1,z2,z3,z5,z6]),(0,[z105,z0,z1,z2,z3,z5,z6]),(0,[z239,z0,z1,z2,z3,z5,z6]),(0,[z0,z104,z1,z2,z41,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z650])],[(0,[z0,z1,z2,z310,z3,z5,z6]),(0,[z0,z1,z651,z2,z3,z5,z6]),(0,[z91,z0,z1,z2,z3,z5,z6]),(0,[z652,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z653]),(0,[z654,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z655,z6])],[(0,[z0,z1,z2,z3,z5,z186,z6]),(0,[z656,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z657,z3,z5,z6]),(1,[z0,z1,z2,z3,z5,z87]),(0,[z47,z0,z1,z2,z5,z6,z25]),(0,[z0,z2,z3,z177,z158,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z658]),(0,[z659,z0,z1,z2,z3,z5,z6]),(0,[z660,z0,z1,z2,z3,z5,z6]),(1,[z0,z1,z2,z505,z5,z6])],[(0,[z42,z0,z1,z41,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z661,z6]),(0,[z0,z1,z2,z3,z662,z5,z6]),(0,[z0,z18,z2,z3,z5,z6,z231]),(0,[z0,z1,z2,z3,z5,z189,z6]),(1,[z174,z0,z1,z127,z5,z6]),(0,[z0,z1,z2,z29,z3,z117,z6]),(1,[z0,z110,z2,z3,z5,z6])],[(0,[z663,z0,z1,z2,z3,z5,z6]),(0,[z0,z443,z1,z2,z3,z5,z6]),(0,[z664,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z5,z6,z217,z25])]],
   [[(0,[z101,z0,z59,z2,z3,z5,z6]),(0,[z101,z7,z0,z1,z3,z5,z6]),(0,[z51,z0,z1,z2,z3,z5,z43]),(0,[z144,z0,z1,z2,z471,z5,z6])],[(0,[z665,z0,z1,z2,z3,z5,z6]),(0,[z644,z0,z1,z2,z3,z5,z6]),(1,[z0,z1,z3,z136,z5,z6]),(1,[z91,z0,z2,z115,z5,z6]),(0,[z144,z0,z1,z2,z41,z5,z6]),(1,[z0,z150,z2,z3,z5,z6]),(1,[z0,z1,z2,z3,z145,z134])],[(0,[z0,z1,z2,z3,z5,z6,z666]),(0,[z101,z1,z59,z2,z3,z5,z6]),(0,[z42,z0,z116,z1,z3,z5,z6]),(0,[z0,z1,z667,z2,z3,z5,z6]),(0,[z0,z1,z2,z668,z3,z5,z6]),(0,[z0,z1,z2,z41,z20,z5,z6]),(0,[z179,z0,z1,z234,z3,z5,z6])],[(1,[z101,z59,z2,z3,z5,z6]),(0,[z42,z0,z1,z3,z5,z6,z231]),(1,[z0,z1,z2,z3,z198,z6]),(0,[z42,z0,z1,z2,z5,z6,z25]),(0,[z0,z1,z2,z669,z3,z5,z6]),(0,[z0,z1,z2,z3,z670,z5,z6]),(1,[z0,z1,z2,z265,z5,z6]),(0,[z0,z1,z2,z353,z3,z5,z6])],[(0,[z7,z0,z1,z3,z5,z6,z260]),(0,[z7,z0,z1,z295,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z671]),(0,[z0,z1,z2,z5,z49,z6,z298]),(1,[z0,z1,z34,z37,z5,z6]),(0,[z672,z0,z1,z2,z3,z5,z6]),(0,[z0,z673,z1,z2,z3,z5,z6])],[(0,[z7,z0,z1,z3,z5,z49,z6]),(1,[z227,z0,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z20,z5,z6]),(0,[z31,z0,z1,z2,z3,z5,z6])],[(0,[z674,z0,z1,z2,z3,z5,z6]),(0,[z7,z0,z0,z1,z3,z5,z6]),(1,[z0,z2,z3,z5,z304,z6]),(0,[z179,z0,z1,z2,z5,z6,z25])],[(0,[z47,z0,z1,z2,z30,z5,z6]),(0,[z0,z212,z104,z2,z3,z5,z6]),(0,[z675,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z295,z2,z5,z6,z25]),(0,[z676,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z41,z5,z134,z6])]],
   [[(0,[z0,z267,z1,z323,z3,z5,z6]),(0,[z184,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z677,z6]),(0,[z678,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z60,z189]),(0,[z144,z66,z0,z1,z2,z3,z6]),(0,[z0,z11,z1,z2,z41,z5,z6]),(0,[z0,z1,z2,z41,z5,z6,z260])],[(0,[z0,z1,z2,z3,z5,z679,z6]),(0,[z7,z0,z1,z3,z127,z5,z6]),(1,[z460,z0,z1,z2,z5,z6]),(0,[z0,z1,z34,z2,z5,z6,z25]),(1,[z183,z0,z1,z2,z5,z25]),(0,[z0,z1,z2,z3,z5,z6,z680])],[(0,[z418,z7,z0,z1,z3,z5,z6]),(0,[z0,z1,z2,z199,z3,z5,z6]),(0,[z239,z0,z1,z2,z3,z5,z49]),(0,[z0,z1,z2,z3,z5,z6,z681]),(0,[z0,z1,z120,z2,z3,z5,z165]),(0,[z0,z1,z2,z3,z5,z134,z6])],[(0,[z0,z214,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z682]),(0,[z183,z0,z1,z2,z3,z5,z60]),(0,[z0,z1,z2,z3,z5,z6,z610]),(0,[z0,z1,z2,z3,z5,z6,z260])],[(0,[z7,z0,z1,z3,z27,z5,z6]),(0,[z239,z0,z1,z2,z3,z5,z68]),(0,[z683,z0,z1,z2,z3,z5,z6])],[(1,[z42,z1,z8,z3,z5,z6]),(0,[z684,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z41,z127,z5,z6]),(0,[z0,z685,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z41,z5,z165,z6])],[(0,[z0,z1,z2,z3,z686,z5,z6]),(0,[z163,z7,z0,z1,z3,z5,z6]),(0,[z144,z239,z0,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z6,z687]),(0,[z0,z688,z1,z2,z3,z5,z6]),(0,[z183,z0,z1,z2,z3,z5,z6]),(0,[z144,z0,z150,z2,z3,z5,z6])],[(0,[z42,z0,z1,z3,z26,z5,z6]),(0,[z0,z1,z2,z8,z41,z5,z6]),(0,[z0,z1,z689,z2,z3,z5,z6]),(1,[z0,z1,z2,z3,z5,z220]),(0,[z690,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z691,z6]),(0,[z179,z0,z1,z2,z3,z5,z231]),(0,[z52,z0,z1,z2,z41,z5,z6])]],
   [[(1,[z0,z1,z551,z3,z5,z6]),(0,[z0,z1,z2,z3,z692,z5,z6]),(0,[z0,z1,z2,z3,z127,z5,z6]),(0,[z0,z1,z2,z3,z5,z165,z6])],[(0,[z693,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z694,z2,z3,z5,z6]),(0,[z0,z1,z59,z2,z41,z5,z6]),(0,[z0,z1,z2,z29,z5,z6,z25]),(0,[z0,z1,z2,z588,z41,z5,z6])],[(0,[z0,z1,z2,z3,z14,z92,z6]),(0,[z0,z1,z2,z78,z5,z6,z25]),(0,[z0,z1,z2,z3,z5,z695,z6]),(1,[z0,z1,z83,z3,z5,z6]),(1,[z66,z0,z1,z2,z117,z6])],[(0,[z42,z105,z0,z1,z3,z5,z6]),(0,[z174,z7,z0,z1,z3,z5,z6]),(0,[z0,z1,z2,z696,z3,z5,z6]),(0,[z0,z1,z2,z63,z5,z6,z25]),(0,[z0,z1,z2,z3,z697,z5,z6]),(0,[z0,z698,z1,z2,z3,z5,z6])],[(0,[z0,z1,z2,z3,z5,z187,z6]),(0,[z0,z1,z2,z3,z26,z92,z6]),(1,[z0,z1,z2,z498,z5,z6])],[(0,[z699,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z5,z189,z6,z25]),(0,[z0,z1,z2,z3,z700,z5,z6]),(0,[z0,z1,z2,z3,z5,z701,z6]),(0,[z0,z1,z2,z41,z12,z5,z6])],[(0,[z0,z1,z2,z3,z702,z5,z6]),(0,[z42,z0,z1,z35,z3,z5,z6]),(0,[z66,z7,z0,z1,z3,z5,z6]),(0,[z0,z1,z35,z2,z5,z6,z25]),(0,[z0,z1,z2,z606,z41,z5,z6]),(0,[z0,z1,z2,z3,z703,z5,z6])],[(0,[z381,z7,z0,z1,z3,z5,z6]),(0,[z0,z1,z704,z2,z3,z5,z6]),(1,[z0,z349,z2,z3,z5,z6]),(0,[z201,z0,z1,z2,z5,z6,z25]),(0,[z0,z104,z2,z3,z5,z189,z6]),(0,[z705,z0,z1,z2,z3,z5,z6]),(0,[z163,z0,z1,z2,z3,z15,z6]),(0,[z706,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z507,z2,z3,z5,z6])]]]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkB : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z1,z2,z5,z6,z707]),(0,[z210,z227,z1,z2,z3,z14]),(0,[z0,z1,z708,z3,z5,z6]),(0,[z0,z150,z2,z41,z5,z6])],[(0,[z42,z0,z1,z709,z5,z6]),(0,[z42,z1,z3,z5,z6,z71]),(0,[z7,z597,z1,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z710]),(0,[z24,z1,z2,z5,z68,z25]),(0,[z0,z1,z2,z5,z568,z25])],[(0,[z101,z59,z2,z41,z5,z6]),(0,[z0,z1,z2,z41,z198,z6]),(0,[z253,z0,z2,z5,z6,z25]),(0,[z0,z1,z711,z5,z6,z25]),(0,[z144,z0,z1,z2,z145,z25]),(0,[z0,z1,z2,z41,z5,z712])],[],[(0,[z0,z212,z35,z3,z5,z6])],[(0,[z0,z214,z35,z3,z5,z6]),(0,[z0,z1,z3,z127,z280,z6]),(0,[z146,z0,z1,z3,z27,z6]),(0,[z239,z1,z2,z153,z5,z68]),(0,[z0,z1,z2,z713,z5,z6]),(0,[z0,z104,z2,z3,z5,z714]),(0,[z0,z1,z2,z41,z5,z25])],[(0,[z0,z1,z2,z5,z6,z715]),(0,[z0,z1,z2,z3,z6,z716]),(0,[z0,z1,z3,z5,z6,z717]),(0,[z0,z1,z284,z5,z6,z298]),(0,[z0,z18,z83,z3,z20,z6]),(0,[z0,z1,z180,z5,z6,z25]),(0,[z144,z0,z1,z2,z5,z718])],[(0,[z719,z0,z1,z2,z5,z6]),(0,[z201,z0,z256,z3,z5,z6]),(0,[z0,z720,z2,z3,z5,z6]),(0,[z31,z0,z1,z2,z49,z25]),(0,[z0,z1,z2,z3,z5,z721]),(0,[z0,z1,z2,z3,z5,z722])],[(0,[z48,z1,z2,z723,z5,z6]),(0,[z0,z110,z507,z3,z5,z6])],[(0,[z19,z724,z2,z3,z5,z6]),(0,[z42,z0,z1,z3,z198,z6]),(0,[z42,z0,z1,z265,z5,z6]),(0,[z7,z0,z1,z3,z5,z725]),(0,[z0,z1,z726,z3,z5,z6])],[(0,[z101,z0,z2,z5,z231,z25]),(0,[z0,z1,z2,z709,z5,z6]),(0,[z727,z0,z1,z3,z5,z6]),(0,[z0,z1,z2,z3,z728,z6])],[(0,[z42,z245,z1,z3,z5,z6]),(0,[z0,z729,z2,z3,z5,z6]),(0,[z0,z150,z507,z3,z5,z6])],[(0,[z42,z1,z8,z41,z5,z6]),(0,[z0,z1,z2,z3,z730,z6]),(0,[z0,z1,z2,z41,z5,z636]),(0,[z0,z1,z2,z5,z384,z25])],[(0,[z7,z0,z1,z3,z5,z731]),(0,[z227,z0,z1,z2,z41,z5]),(0,[z0,z1,z2,z5,z6,z732]),(0,[z0,z110,z2,z3,z5,z6])],[(0,[z0,z1,z2,z41,z5,z220])],[(0,[z7,z0,z1,z353,z5,z6]),(0,[z0,z1,z2,z3,z5,z733]),(0,[z0,z1,z2,z5,z6,z734]),(0,[z0,z1,z2,z588,z5,z220])]],
   [[(0,[z190,z0,z1,z3,z5,z6]),(0,[z91,z0,z2,z115,z5,z6]),(0,[z0,z150,z2,z3,z5,z6])],[(0,[z0,z1,z83,z41,z5,z6]),(0,[z474,z110,z2,z3,z5,z6])],[(0,[z0,z1,z2,z3,z198,z6]),(0,[z0,z2,z5,z6,z50,z298]),(0,[z0,z1,z2,z265,z5,z6])],[(0,[z0,z1,z735,z3,z5,z6]),(0,[z0,z1,z284,z5,z6,z25]),(0,[z0,z1,z34,z37,z5,z6]),(0,[z404,z110,z2,z3,z5,z6])],[(0,[z736,z0,z1,z2,z3,z6]),(0,[z227,z0,z1,z2,z3,z5]),(0,[z737,z0,z2,z3,z5,z6]),(0,[z474,z150,z2,z3,z5,z6])],[(0,[z42,z0,z738,z3,z5,z6]),(0,[z210,z42,z1,z3,z14,z6]),(0,[z7,z1,z56,z3,z5,z6]),(1,[z1,z2,z3,z739,z6]),(0,[z0,z1,z2,z3,z5,z740])],[(0,[z0,z1,z2,z3,z741,z6]),(0,[z7,z0,z1,z5,z6,z411]),(0,[z0,z349,z2,z41,z5,z6]),(0,[z242,z0,z1,z5,z6,z459])],[(0,[z19,z2,z3,z5,z6,z221]),(0,[z42,z222,z0,z3,z92,z6]),(0,[z742,z0,z1,z2,z5,z6]),(0,[z0,z2,z41,z5,z6,z50]),(0,[z52,z0,z1,z2,z5,z28])],[(0,[z253,z0,z2,z3,z186,z6]),(0,[z7,z1,z3,z605,z5,z6]),(0,[z0,z1,z5,z226,z6,z25])],[(0,[z0,z1,z743,z3,z5,z6]),(0,[z0,z1,z744,z3,z5,z6]),(0,[z7,z0,z1,z3,z280,z6]),(0,[z474,z1,z2,z3,z5,z25])],[(0,[z0,z2,z3,z5,z6,z50]),(0,[z42,z0,z1,z498,z5,z6]),(0,[z0,z1,z2,z6,z305,z446])],[(0,[z42,z253,z0,z3,z5,z6]),(0,[z7,z0,z1,z3,z5,z327]),(0,[z253,z146,z0,z3,z5,z6])],[(0,[z0,z1,z323,z5,z6,z25]),(0,[z0,z1,z64,z5,z6,z25]),(0,[z1,z2,z3,z5,z6,z745]),(1,[z0,z1,z2,z3,z746])],[(0,[z0,z1,z3,z5,z6,z747]),(0,[z227,z7,z0,z1,z3,z5]),(0,[z0,z1,z3,z537,z15,z6]),(0,[z748,z0,z1,z3,z5,z6])],[(0,[z0,z1,z749,z3,z5,z6]),(0,[z31,z0,z1,z2,z6,z305])],[(0,[z7,z0,z1,z3,z5,z160]),(0,[z7,z0,z1,z3,z6,z305]),(0,[z0,z2,z5,z6,z50,z25]),(0,[z222,z0,z2,z92,z6,z25]),(0,[z0,z1,z110,z2,z5,z25]),(0,[z0,z1,z3,z5,z6,z750])]],
   [[(0,[z724,z59,z2,z3,z5,z6]),(0,[z0,z1,z2,z5,z427,z25])],[(0,[z0,z1,z751,z3,z5,z6]),(0,[z72,z0,z2,z115,z5,z6])],[(0,[z7,z0,z1,z44,z5,z6]),(0,[z0,z437,z2,z3,z20,z6]),(0,[z0,z1,z120,z208,z5,z165])],[(0,[z752,z0,z1,z2,z5,z33]),(0,[z0,z1,z2,z498,z5,z6])],[(0,[z144,z0,z1,z2,z25,z260])],[(0,[z79,z0,z1,z41,z5,z6]),(0,[z42,z0,z1,z3,z5,z33]),(0,[z0,z753,z2,z3,z5,z6]),(0,[z393,z0,z1,z2,z5,z25])],[(0,[z0,z1,z2,z5,z6,z754]),(0,[z0,z1,z755,z3,z5,z6]),(0,[z146,z0,z3,z5,z304,z6]),(0,[z163,z0,z1,z3,z728,z6])],[(0,[z7,z0,z3,z5,z6,z50])],[(0,[z105,z1,z2,z3,z739,z6]),(0,[z0,z1,z2,z68,z305,z25]),(0,[z683,z0,z1,z3,z5,z43]),(0,[z179,z0,z180,z3,z5,z231]),(0,[z0,z1,z3,z27,z728,z6])],[(0,[z0,z1,z3,z391,z756,z6]),(0,[z42,z0,z104,z3,z5,z189]),(0,[z210,z146,z1,z3,z14,z6]),(0,[z77,z1,z2,z277,z5,z6]),(0,[z144,z0,z1,z2,z5,z446])],[(0,[z0,z1,z2,z5,z340,z25]),(0,[z0,z1,z2,z49,z305,z25]),(0,[z0,z1,z2,z5,z712,z25]),(0,[z757,z0,z1,z3,z5,z6])],[(0,[z0,z1,z758,z3,z5,z6]),(0,[z144,z0,z1,z2,z3,z28])],[(0,[z0,z1,z244,z3,z5,z6]),(0,[z759,z0,z1,z3,z5,z6]),(0,[z48,z1,z2,z63,z5,z6]),(0,[z0,z760,z2,z3,z5,z6])],[(0,[z0,z1,z2,z761,z5,z6])],[(0,[z7,z0,z1,z145,z5,z25]),(0,[z0,z1,z2,z3,z5,z33])],[(0,[z0,z1,z290,z5,z6,z25]),(0,[z0,z1,z2,z3,z145,z746])]],
   [[(0,[z0,z110,z2,z44,z5,z6])],[],[(0,[z762,z0,z1,z3,z5,z6]),(0,[z7,z0,z1,z41,z5,z6]),(0,[z31,z0,z1,z2,z68,z25]),(0,[z763,z474,z1,z3,z5,z6])],[(0,[z210,z1,z2,z3,z739,z6]),(0,[z0,z1,z5,z6,z438,z25]),(0,[z0,z1,z2,z3,z5,z764]),(0,[z0,z315,z120,z3,z5,z6]),(0,[z144,z474,z1,z2,z5,z25]),(0,[z0,z150,z2,z44,z5,z6])],[(0,[z101,z135,z0,z2,z5,z6]),(0,[z457,z0,z1,z3,z280,z6]),(0,[z0,z1,z2,z3,z765,z6]),(0,[z0,z1,z2,z29,z6,z446])],[(0,[z42,z0,z1,z5,z189,z25]),(0,[z766,z1,z2,z3,z5,z6]),(0,[z767,z0,z2,z5,z6,z25])],[(0,[z19,z267,z2,z5,z6,z25]),(0,[z42,z0,z1,z3,z768,z6]),(0,[z24,z1,z2,z158,z5,z6]),(0,[z0,z1,z36,z3,z5,z220]),(0,[z0,z769,z2,z3,z5,z6]),(0,[z144,z404,z1,z2,z5,z25])],[],[(0,[z0,z1,z2,z44,z5,z25])],[(0,[z0,z1,z2,z3,z5,z770]),(0,[z118,z2,z3,z5,z49,z50]),(0,[z0,z708,z78,z3,z5,z6])],[(0,[z42,z0,z1,z3,z771,z6]),(0,[z42,z48,z1,z63,z5,z6]),(0,[z0,z2,z3,z5,z6,z772]),(0,[z144,z0,z1,z2,z471,z260])],[(0,[z7,z0,z1,z3,z5,z87]),(0,[z7,z0,z1,z505,z5,z6]),(0,[z445,z1,z2,z3,z26,z6]),(0,[z410,z0,z2,z121,z5,z6])],[(0,[z773,z0,z1,z3,z5,z6])],[(0,[z774,z0,z1,z2,z5,z6])],[(0,[z0,z1,z3,z280,z6,z336]),(0,[z775,z0,z1,z3,z5,z6]),(0,[z0,z1,z2,z5,z189,z25])],[(0,[z0,z1,z2,z3,z768,z6]),(0,[z0,z1,z776,z3,z5,z6]),(0,[z0,z1,z2,z777,z5,z6]),(0,[z7,z0,z1,z3,z145,z134]),(0,[z0,z1,z2,z5,z671,z25]),(0,[z0,z1,z2,z778,z5,z6]),(0,[z31,z0,z1,z2,z231,z25]),(0,[z51,z0,z213,z3,z5,z43]),(0,[z144,z0,z1,z321,z5,z25])]],
   [[(0,[z0,z1,z779,z3,z5,z6]),(0,[z47,z1,z2,z158,z5,z327]),(0,[z229,z91,z0,z2,z5,z6]),(0,[z0,z1,z780,z3,z5,z6])],[(0,[z0,z1,z21,z41,z5,z6]),(0,[z1,z2,z3,z5,z6,z781])],[(0,[z623,z1,z2,z3,z14,z6]),(0,[z0,z1,z2,z5,z782,z6]),(0,[z486,z0,z1,z2,z5,z25])],[(0,[z42,z0,z1,z5,z49,z25]),(0,[z42,z461,z1,z3,z5,z6]),(0,[z0,z1,z2,z3,z771,z6]),(0,[z190,z0,z1,z41,z5,z6]),(0,[z0,z1,z3,z783,z5,z6]),(0,[z0,z213,z2,z5,z6,z25])],[(0,[z19,z267,z323,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z784]),(0,[z0,z1,z3,z5,z6,z785]),(0,[z105,z1,z551,z3,z26,z6]),(0,[z0,z2,z483,z5,z6,z50]),(0,[z0,z1,z786,z3,z5,z6])],[(0,[z47,z1,z2,z723,z5,z6])],[(0,[z48,z1,z63,z64,z5,z6]),(0,[z529,z0,z1,z127,z5,z6])],[(0,[z7,z0,z1,z3,z391,z6]),(0,[z0,z1,z2,z723,z5,z6]),(0,[z787,z1,z2,z3,z5,z6]),(0,[z0,z18,z2,z3,z692,z6]),(0,[z0,z1,z2,z788,z5,z189])],[(0,[z0,z1,z3,z5,z789,z6]),(0,[z1,z2,z3,z5,z790,z68]),(0,[z0,z1,z321,z3,z5,z6]),(0,[z0,z1,z791,z3,z5,z6])],[(0,[z42,z0,z1,z5,z187,z6]),(0,[z7,z0,z1,z5,z252,z25]),(0,[z0,z1,z792,z3,z5,z6]),(0,[z0,z212,z2,z5,z231,z25]),(0,[z0,z1,z2,z588,z5,z25]),(0,[z793,z0,z1,z3,z5,z6]),(0,[z0,z1,z794,z3,z5,z6])],[(0,[z42,z678,z1,z3,z5,z6]),(0,[z795,z0,z1,z3,z5,z6]),(0,[z0,z349,z3,z5,z6,z16])],[(0,[z7,z1,z46,z41,z5,z6]),(0,[z0,z1,z796,z3,z5,z6]),(0,[z0,z2,z5,z189,z231,z25]),(0,[z0,z1,z797,z3,z5,z6]),(0,[z1,z2,z5,z6,z25,z781])],[(0,[z0,z1,z2,z5,z49,z25]),(0,[z0,z1,z3,z5,z798,z6]),(0,[z0,z1,z562,z37,z5,z6]),(0,[z38,z0,z1,z2,z5,z25])],[(0,[z201,z0,z1,z3,z280,z6]),(0,[z0,z1,z799,z3,z5,z6]),(0,[z0,z104,z2,z41,z5,z189]),(0,[z0,z1,z120,z5,z165,z25]),(0,[z800,z0,z2,z5,z6,z25]),(0,[z144,z0,z1,z2,z3,z305])],[(0,[z0,z801,z2,z3,z5,z6]),(0,[z404,z1,z321,z3,z5,z6])],[(0,[z802,z0,z2,z3,z5,z6]),(0,[z0,z1,z2,z803,z5,z6]),(0,[z0,z1,z2,z5,z804,z6]),(0,[z805,z1,z2,z5,z6,z25]),(0,[z144,z0,z110,z2,z5,z25]),(0,[z0,z1,z2,z5,z718,z25])]],
   [[(0,[z47,z2,z177,z158,z5,z6]),(0,[z699,z0,z2,z3,z92,z6])],[(0,[z0,z1,z21,z3,z5,z6]),(0,[z1,z2,z63,z723,z5,z6]),(0,[z806,z1,z2,z3,z5,z6])],[(0,[z0,z1,z2,z5,z187,z6]),(0,[z807,z1,z2,z3,z5,z6]),(0,[z40,z1,z2,z394,z5,z6])],[(0,[z0,z1,z2,z3,z5,z808])],[(0,[z652,z0,z1,z2,z5,z25]),(0,[z0,z1,z2,z5,z558,z25]),(0,[z66,z0,z1,z2,z471,z6])],[(0,[z0,z1,z2,z809,z5,z6]),(0,[z0,z1,z810,z41,z5,z6])],[(0,[z0,z1,z2,z3,z811,z6]),(0,[z225,z0,z1,z3,z5,z336]),(0,[z0,z1,z2,z5,z812,z33]),(0,[z0,z2,z3,z5,z60,z50]),(0,[z0,z1,z3,z5,z813,z6])],[(0,[z42,z0,z1,z3,z5,z814]),(0,[z815,z0,z1,z2,z5,z6]),(0,[z0,z1,z2,z816,z5,z6])],[(0,[z0,z1,z2,z3,z817,z6])],[(0,[z7,z0,z1,z3,z5,z28]),(0,[z0,z1,z2,z818,z5,z6]),(0,[z0,z1,z120,z3,z5,z547]),(0,[z0,z1,z2,z5,z6,z819])],[(0,[z0,z1,z2,z5,z613,z25]),(0,[z42,z7,z1,z3,z198,z6]),(0,[z239,z1,z2,z450,z5,z68]),(0,[z0,z1,z234,z330,z5,z6])],[(0,[z0,z1,z3,z296,z280,z6]),(0,[z7,z1,z46,z3,z5,z6]),(0,[z0,z1,z2,z5,z820,z6])],[(0,[z0,z2,z106,z686,z5,z6]),(0,[z0,z1,z2,z5,z33,z25]),(0,[z821,z1,z2,z3,z5,z6]),(0,[z0,z1,z822,z3,z5,z6])],[(0,[z0,z104,z2,z3,z5,z189])],[],[(0,[z1,z724,z2,z3,z5,z6]),(0,[z0,z1,z244,z41,z5,z6]),(0,[z7,z0,z116,z106,z5,z6]),(0,[z0,z2,z41,z177,z5,z6]),(0,[z0,z1,z3,z5,z6,z823]),(0,[z0,z1,z2,z5,z6,z824]),(0,[z239,z474,z1,z2,z3,z5])]],
   [[(0,[z0,z1,z2,z3,z5,z814]),(0,[z0,z1,z2,z3,z5,z825]),(0,[z47,z1,z2,z158,z5,z87])],[(0,[z0,z1,z120,z3,z280,z6]),(0,[z0,z1,z551,z3,z198,z6]),(0,[z0,z1,z2,z41,z5,z33]),(0,[z0,z1,z826,z3,z5,z6]),(0,[z0,z1,z2,z827,z5,z6]),(0,[z0,z1,z3,z5,z828,z6])],[(0,[z0,z2,z3,z177,z5,z6]),(0,[z0,z1,z2,z829,z5,z6]),(0,[z0,z1,z3,z5,z830,z6])],[(0,[z0,z1,z199,z127,z5,z6]),(0,[z227,z474,z1,z2,z3,z5]),(0,[z0,z1,z2,z783,z5,z6]),(0,[z0,z831,z2,z3,z5,z6])],[(0,[z42,z0,z1,z198,z6,z25])],[(0,[z0,z1,z810,z3,z5,z6]),(0,[z0,z1,z3,z5,z832,z6]),(0,[z0,z1,z833,z3,z5,z6])],[(0,[z0,z834,z2,z3,z5,z6])],[(0,[z0,z1,z2,z5,z162,z25]),(0,[z47,z1,z2,z158,z5,z6])],[(0,[z0,z1,z3,z5,z6,z835]),(0,[z0,z1,z284,z483,z5,z6]),(0,[z0,z78,z3,z5,z6,z299]),(0,[z0,z1,z836,z41,z5,z6])],[(0,[z79,z0,z1,z126,z5,z6]),(0,[z42,z0,z1,z837,z5,z6]),(0,[z460,z0,z1,z5,z226,z6]),(0,[z0,z1,z838,z3,z5,z6]),(1,[z0,z2,z3,z839,z6]),(0,[z0,z1,z2,z788,z5,z25])],[(0,[z0,z1,z840,z3,z5,z6]),(0,[z250,z42,z1,z3,z5,z6]),(0,[z0,z1,z841,z3,z5,z6]),(0,[z842,z0,z2,z41,z5,z6])],[(0,[z42,z1,z326,z3,z5,z6]),(0,[z0,z1,z2,z843,z5,z6]),(0,[z24,z1,z2,z3,z5,z68]),(0,[z91,z0,z36,z115,z5,z6])],[(0,[z0,z1,z3,z844,z5,z6])],[(0,[z0,z1,z2,z198,z6,z25]),(0,[z51,z0,z1,z3,z5,z336]),(0,[z0,z845,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z145,z661])],[(0,[z101,z59,z2,z5,z6,z25]),(0,[z42,z0,z1,z5,z68,z25])],[(0,[z846,z0,z1,z2,z5,z6]),(0,[z7,z0,z3,z177,z5,z6]),(0,[z1,z2,z3,z723,z5,z6])]],
   [[(0,[z32,z0,z443,z3,z5,z6]),(0,[z7,z0,z1,z847,z5,z6]),(0,[z0,z1,z2,z473,z5,z278])],[(0,[z19,z2,z3,z5,z442,z6]),(0,[z80,z190,z0,z3,z5,z6])],[(0,[z0,z1,z2,z837,z5,z6]),(0,[z0,z1,z2,z30,z5,z87]),(0,[z1,z2,z3,z5,z6,z790]),(0,[z0,z1,z2,z3,z5,z848])],[(0,[z1,z2,z849,z3,z5,z6]),(0,[z0,z1,z3,z850,z5,z6]),(0,[z0,z2,z3,z5,z304,z33]),(0,[z0,z1,z851,z3,z5,z6])],[(0,[z0,z1,z2,z852,z5,z6]),(0,[z0,z1,z2,z5,z6,z853]),(0,[z0,z2,z5,z49,z50,z25]),(0,[z1,z2,z3,z854,z5,z6]),(0,[z0,z1,z3,z5,z6,z855])],[(0,[z499,z7,z1,z3,z5,z6]),(0,[z0,z1,z856,z3,z5,z6]),(0,[z0,z1,z857,z3,z5,z6]),(0,[z0,z1,z2,z41,z5,z367])],[(0,[z7,z0,z1,z126,z5,z6]),(0,[z460,z0,z1,z2,z5,z33]),(0,[z858,z1,z2,z3,z5,z6])],[(0,[z239,z1,z3,z5,z438,z68]),(0,[z0,z1,z2,z5,z68,z25]),(0,[z0,z859,z2,z3,z5,z6])],[(0,[z42,z1,z8,z5,z6,z25]),(0,[z0,z1,z836,z3,z5,z6])],[(0,[z0,z1,z860,z3,z5,z6]),(0,[z72,z0,z2,z5,z6,z413])],[(0,[z42,z705,z1,z3,z5,z6]),(0,[z0,z1,z41,z5,z6,z438]),(0,[z0,z1,z2,z843,z5,z49]),(0,[z0,z1,z2,z5,z220,z25]),(0,[z0,z2,z827,z115,z5,z6]),(0,[z0,z1,z861,z3,z5,z6]),(0,[z842,z0,z2,z3,z5,z6])],[(0,[z42,z0,z1,z5,z231,z25]),(0,[z7,z0,z862,z3,z5,z6]),(0,[z0,z1,z2,z863,z5,z6]),(0,[z0,z1,z2,z5,z645,z25]),(0,[z0,z1,z234,z498,z5,z6]),(0,[z0,z1,z321,z41,z5,z6])],[(0,[z66,z0,z1,z2,z334,z6]),(0,[z0,z1,z2,z115,z5,z220]),(0,[z0,z1,z2,z864,z5,z6]),(0,[z865,z0,z1,z3,z5,z6])],[(0,[z0,z1,z3,z5,z6,z438]),(0,[z866,z0,z1,z3,z5,z6]),(0,[z0,z1,z83,z5,z6,z25]),(0,[z0,z1,z3,z5,z6,z867])],[(0,[z1,z849,z8,z3,z5,z6]),(0,[z868,z0,z1,z3,z5,z6])],[(0,[z0,z18,z3,z20,z343,z6]),(0,[z144,z0,z1,z507,z3,z260])]],
   [[(0,[z190,z0,z3,z177,z5,z6]),(0,[z0,z116,z2,z5,z6,z217]),(0,[z179,z0,z2,z330,z5,z231]),(0,[z24,z31,z0,z1,z2,z6])],[(0,[z0,z1,z2,z5,z6,z869]),(0,[z0,z1,z2,z3,z870,z6]),(0,[z31,z0,z1,z871,z6,z25])],[(0,[z752,z0,z1,z2,z5,z6]),(0,[z118,z1,z284,z3,z5,z49]),(0,[z0,z349,z2,z5,z6,z25]),(0,[z0,z2,z3,z839,z92,z6]),(0,[z0,z1,z41,z5,z343,z6])],[(0,[z0,z2,z872,z3,z5,z6])],[(0,[z101,z59,z2,z3,z186,z6]),(0,[z1,z2,z3,z26,z739,z6]),(0,[z0,z1,z2,z5,z231,z25])],[(0,[z644,z0,z1,z310,z5,z6]),(0,[z7,z1,z849,z3,z5,z6]),(0,[z0,z873,z2,z3,z5,z6]),(0,[z228,z0,z1,z5,z68,z25]),(0,[z0,z1,z3,z5,z343,z6]),(0,[z0,z1,z2,z30,z804,z6])],[(0,[z42,z1,z549,z3,z5,z6]),(0,[z316,z0,z1,z569,z5,z6]),(0,[z0,z1,z2,z3,z5,z874])],[(0,[z366,z0,z1,z3,z280,z6]),(0,[z0,z2,z3,z5,z6,z875]),(0,[z0,z349,z284,z3,z5,z6]),(0,[z876,z1,z2,z3,z5,z6])],[(0,[z877,z0,z2,z3,z5,z6]),(0,[z878,z0,z1,z3,z5,z6]),(0,[z879,z1,z2,z3,z5,z6]),(0,[z0,z1,z507,z3,z5,z6])],[(0,[z42,z0,z880,z3,z5,z6])],[(0,[z0,z1,z881,z3,z5,z6])],[],[],[(0,[z0,z1,z2,z3,z5,z6]),(0,[z135,z79,z0,z1,z5,z6])],[(0,[z474,z1,z2,z3,z5,z60]),(0,[z404,z1,z507,z3,z5,z6])],[(0,[z0,z1,z2,z3,z882,z6]),(0,[z0,z1,z5,z6,z16,z298]),(0,[z474,z1,z321,z3,z5,z6])]],
   [[(0,[z0,z1,z2,z30,z5,z28]),(0,[z0,z1,z883,z5,z6,z25])],[(0,[z79,z0,z1,z5,z6,z25]),(0,[z42,z561,z1,z3,z5,z6]),(0,[z7,z474,z1,z3,z5,z6])],[(0,[z0,z1,z884,z3,z5,z6]),(0,[z42,z0,z1,z3,z5,z885]),(0,[z7,z1,z3,z23,z5,z6]),(0,[z0,z1,z886,z3,z5,z6]),(0,[z0,z1,z2,z5,z6,z887]),(0,[z51,z0,z1,z3,z5,z888])],[(0,[z42,z0,z1,z889,z5,z6]),(0,[z404,z1,z2,z3,z5,z6])],[(0,[z42,z0,z1,z353,z5,z6]),(0,[z7,z404,z1,z3,z5,z6]),(0,[z0,z890,z1,z2,z5,z6]),(0,[z0,z1,z2,z305,z28,z25])],[(0,[z0,z1,z2,z891,z5,z6]),(0,[z0,z1,z2,z5,z6,z892]),(0,[z0,z1,z893,z3,z5,z6]),(0,[z0,z1,z390,z2,z5,z25]),(0,[z0,z11,z2,z588,z5,z6])],[],[(0,[z7,z81,z1,z3,z5,z6]),(0,[z7,z0,z1,z894,z5,z6])],[(0,[z42,z616,z1,z3,z5,z6])],[(0,[z176,z0,z256,z3,z5,z6]),(0,[z895,z0,z1,z3,z5,z6]),(0,[z47,z80,z0,z2,z5,z6]),(0,[z0,z1,z136,z5,z6,z25]),(0,[z1,z2,z5,z68,z71,z25]),(0,[z0,z1,z180,z330,z5,z6]),(0,[z0,z1,z2,z30,z6,z305]),(0,[z0,z1,z2,z6,z25,z896])],[(0,[z42,z0,z1,z897,z5,z6]),(0,[z0,z1,z2,z5,z898,z6]),(0,[z0,z1,z2,z899,z5,z6]),(0,[z900,z0,z1,z3,z5,z6])],[(0,[z0,z1,z2,z3,z5,z885]),(0,[z228,z0,z1,z3,z5,z6]),(0,[z42,z0,z1,z5,z6,z411]),(0,[z0,z1,z2,z901,z6,z25]),(0,[z0,z1,z2,z145,z305,z25]),(0,[z144,z0,z1,z2,z44,z260])],[(0,[z0,z1,z2,z5,z270,z25]),(0,[z0,z1,z2,z889,z5,z6]),(0,[z0,z1,z5,z6,z16,z25]),(0,[z0,z1,z2,z902,z5,z6])],[(0,[z0,z1,z69,z5,z6,z25]),(0,[z0,z1,z69,z3,z5,z278]),(0,[z0,z1,z2,z353,z5,z6]),(0,[z0,z1,z2,z41,z5,z417])],[(0,[z7,z0,z1,z5,z6,z25]),(0,[z0,z1,z34,z310,z5,z6]),(0,[z7,z0,z1,z3,z5,z278]),(0,[z0,z2,z3,z5,z6,z903]),(0,[z0,z1,z2,z904,z5,z6])],[(0,[z0,z1,z2,z905,z5,z6])]],
   [[(0,[z101,z331,z59,z3,z5,z6]),(0,[z42,z0,z1,z3,z5,z327]),(0,[z0,z1,z41,z64,z5,z6]),(0,[z201,z0,z533,z3,z5,z6]),(0,[z906,z0,z1,z2,z5,z6]),(0,[z0,z1,z436,z41,z5,z6])],[(0,[z0,z1,z2,z41,z5,z281]),(0,[z0,z1,z907,z3,z5,z6])],[(0,[z7,z0,z908,z3,z5,z6]),(0,[z0,z104,z2,z3,z5,z233])],[(0,[z0,z1,z2,z897,z5,z6]),(0,[z0,z1,z3,z64,z5,z6]),(0,[z0,z909,z2,z3,z5,z6]),(0,[z0,z212,z35,z5,z6,z25])],[(0,[z0,z1,z2,z910,z5,z6]),(1,[z0,z1,z2,z5,z911]),(0,[z0,z2,z3,z20,z679,z6]),(0,[z42,z0,z1,z3,z5,z160]),(0,[z146,z0,z1,z3,z5,z33]),(0,[z0,z2,z3,z5,z6,z912]),(0,[z0,z1,z2,z5,z6,z411])],[(0,[z0,z1,z2,z158,z5,z87]),(0,[z0,z1,z295,z3,z27,z6])],[(0,[z7,z0,z1,z153,z5,z6])],[(0,[z0,z1,z2,z63,z5,z87]),(0,[z0,z2,z3,z5,z189,z714])],[(0,[z0,z2,z913,z3,z5,z6]),(0,[z227,z0,z1,z2,z5,z25]),(0,[z0,z1,z2,z914,z5,z6]),(0,[z915,z0,z1,z2,z5,z6]),(0,[z0,z104,z2,z5,z189,z25]),(0,[z0,z916,z2,z3,z5,z6]),(1,[z0,z1,z2,z5,z712])],[(0,[z222,z7,z0,z3,z92,z6]),(0,[z0,z1,z2,z3,z5,z327]),(0,[z0,z1,z2,z6,z25,z716])],[(0,[z0,z1,z2,z5,z6,z917])],[(0,[z0,z1,z2,z5,z6,z918])],[(0,[z101,z497,z2,z3,z5,z6]),(0,[z0,z919,z2,z3,z5,z6]),(0,[z0,z315,z2,z41,z5,z6]),(0,[z0,z920,z2,z3,z5,z6]),(0,[z0,z110,z2,z5,z6,z25])],[(0,[z7,z0,z110,z3,z5,z6]),(0,[z1,z2,z3,z5,z921,z6]),(0,[z0,z1,z2,z3,z5,z160]),(0,[z0,z1,z2,z44,z5,z60])],[(0,[z7,z0,z18,z3,z20,z6]),(0,[z0,z1,z2,z922,z5,z6]),(0,[z0,z2,z5,z6,z25,z912]),(0,[z0,z1,z321,z44,z5,z6])],[(1,[z1,z849,z3,z5,z6]),(0,[z190,z0,z1,z5,z6,z25]),(0,[z91,z0,z2,z115,z5,z278]),(0,[z545,z0,z1,z2,z5,z25]),(0,[z0,z1,z2,z923,z5,z6]),(0,[z0,z150,z2,z5,z6,z25])]],
   [[(0,[z0,z1,z436,z3,z5,z6])],[(0,[z144,z42,z0,z1,z5,z25]),(0,[z47,z31,z0,z1,z2,z6]),(0,[z31,z0,z1,z2,z41,z25])],[(0,[z0,z924,z2,z3,z5,z6])],[(0,[z42,z0,z1,z145,z5,z25]),(0,[z7,z1,z3,z5,z164,z6]),(0,[z0,z925,z2,z3,z5,z6]),(0,[z250,z1,z2,z3,z14,z6]),(0,[z144,z0,z1,z2,z153,z5])],[(0,[z42,z0,z1,z41,z5,z60]),(0,[z0,z1,z2,z926,z5,z6]),(0,[z0,z2,z106,z827,z5,z6]),(0,[z179,z0,z2,z3,z5,z714]),(0,[z183,z0,z1,z2,z305,z25])],[(0,[z7,z0,z1,z29,z30,z6]),(0,[z0,z1,z3,z274,z15,z6]),(0,[z0,z1,z2,z5,z812,z6])],[(0,[z42,z0,z1,z3,z5,z927]),(0,[z0,z212,z3,z5,z264,z6]),(0,[z404,z1,z2,z44,z5,z6])],[(0,[z42,z0,z1,z41,z5,z6]),(0,[z42,z47,z1,z158,z5,z6]),(0,[z0,z1,z3,z5,z165,z340]),(0,[z0,z1,z928,z3,z5,z6]),(0,[z1,z2,z3,z5,z6,z929]),(0,[z0,z1,z3,z5,z6,z888])],[(0,[z0,z1,z2,z930,z5,z6]),(0,[z0,z349,z2,z5,z6,z298]),(0,[z0,z1,z931,z41,z5,z6])],[(0,[z42,z24,z1,z3,z5,z6]),(0,[z222,z0,z2,z41,z92,z6]),(0,[z0,z474,z1,z2,z5,z25])],[(0,[z135,z0,z1,z2,z5,z911]),(0,[z932,z0,z1,z2,z6,z25])],[(0,[z0,z1,z507,z41,z5,z6])],[(0,[z0,z1,z933,z3,z5,z6]),(0,[z0,z212,z422,z3,z5,z6]),(0,[z0,z315,z2,z3,z5,z6]),(0,[z144,z0,z1,z2,z3,z573]),(0,[z0,z1,z934,z3,z5,z6]),(0,[z748,z0,z1,z5,z6,z25]),(0,[z0,z1,z2,z145,z5,z25])],[(0,[z342,z0,z1,z3,z198,z6]),(0,[z0,z935,z2,z3,z5,z6]),(0,[z936,z1,z2,z3,z5,z6]),(0,[z0,z1,z937,z3,z5,z6]),(0,[z0,z1,z2,z41,z5,z60]),(0,[z31,z0,z1,z2,z471,z6])],[(0,[z0,z1,z2,z3,z938,z6])],[(0,[z457,z0,z1,z3,z5,z279]),(0,[z0,z1,z2,z3,z5,z927]),(0,[z0,z1,z3,z5,z939,z6])]],
   [[(0,[z0,z1,z2,z41,z5,z6]),(0,[z0,z1,z2,z3,z5,z940]),(0,[z42,z0,z1,z3,z5,z87]),(0,[z42,z1,z527,z3,z5,z6]),(0,[z0,z1,z2,z5,z6,z941])],[(0,[z253,z0,z2,z3,z5,z33]),(0,[z0,z18,z2,z5,z231,z25]),(0,[z0,z1,z2,z942,z5,z6]),(0,[z1,z2,z5,z6,z25,z929]),(0,[z0,z1,z2,z145,z134,z25])],[(0,[z0,z1,z943,z3,z5,z6])],[(0,[z42,z80,z0,z3,z5,z6]),(0,[z944,z0,z1,z3,z5,z6]),(0,[z66,z0,z1,z2,z6,z446])],[(0,[z1,z46,z849,z3,z5,z6]),(0,[z474,z1,z2,z41,z5,z6])],[(0,[z0,z1,z2,z41,z391,z6]),(0,[z0,z1,z3,z27,z280,z6]),(0,[z210,z253,z2,z3,z14,z6]),(0,[z0,z1,z2,z41,z5,z243])],[(0,[z42,z1,z3,z5,z544,z6]),(0,[z0,z1,z2,z3,z305,z28]),(0,[z404,z1,z2,z41,z5,z6])],[(0,[z42,z0,z1,z3,z5,z6]),(0,[z239,z7,z1,z3,z5,z68]),(0,[z0,z1,z2,z192,z5,z25]),(0,[z0,z1,z2,z380,z5,z25])],[(0,[z42,z574,z1,z3,z5,z6]),(0,[z451,z7,z1,z3,z5,z6]),(0,[z146,z0,z1,z5,z187,z6]),(0,[z0,z35,z708,z3,z5,z6]),(0,[z0,z1,z931,z3,z5,z6]),(0,[z51,z0,z315,z3,z5,z43])],[(0,[z0,z1,z2,z3,z5,z87]),(0,[z222,z0,z2,z3,z92,z6])],[(0,[z0,z1,z945,z3,z5,z6]),(0,[z0,z1,z41,z136,z5,z6]),(0,[z31,z0,z1,z871,z3,z6])],[(0,[z0,z1,z2,z5,z6,z946]),(0,[z0,z1,z947,z3,z5,z6]),(0,[z425,z0,z78,z3,z5,z6])],[(0,[z42,z0,z1,z3,z391,z6])],[(0,[z0,z880,z2,z3,z5,z6])],[(0,[z42,z135,z0,z1,z5,z6]),(0,[z0,z212,z1,z3,z280,z6]),(0,[z228,z0,z1,z41,z5,z6])],[(0,[z0,z214,z1,z3,z280,z6]),(0,[z1,z2,z5,z14,z68,z25]),(0,[z0,z2,z41,z5,z304,z6]),(0,[z0,z1,z948,z3,z5,z6]),(0,[z0,z1,z2,z949,z5,z6]),(0,[z0,z1,z2,z29,z804,z6]),(0,[z474,z1,z507,z3,z5,z6])]],
   [[(0,[z118,z1,z3,z5,z49,z16]),(0,[z0,z1,z2,z44,z5,z160])],[(0,[z950,z0,z1,z3,z5,z6]),(0,[z0,z1,z2,z5,z236,z25]),(0,[z42,z0,z1,z41,z280,z6]),(0,[z0,z1,z2,z153,z145,z5]),(0,[z0,z1,z2,z951,z5,z6])],[(0,[z0,z1,z2,z952,z5,z6]),(0,[z118,z1,z2,z483,z5,z49]),(0,[z183,z0,z1,z2,z5,z712]),(0,[z144,z0,z150,z2,z5,z25])],[(0,[z7,z105,z1,z3,z26,z6])],[(0,[z0,z1,z3,z5,z953,z6]),(0,[z7,z0,z1,z5,z6,z298]),(0,[z474,z1,z2,z3,z5,z6]),(0,[z0,z1,z3,z728,z15,z6])],[(0,[z0,z1,z2,z3,z391,z6]),(0,[z460,z0,z1,z2,z5,z6]),(1,[z0,z2,z3,z5,z714])],[],[(0,[z0,z1,z2,z5,z252,z25]),(0,[z954,z0,z1,z3,z5,z6]),(0,[z0,z2,z3,z5,z50,z25]),(0,[z0,z349,z2,z483,z5,z6])],[(0,[z0,z1,z2,z5,z6,z955]),(0,[z0,z1,z295,z41,z27,z6]),(0,[z0,z2,z3,z5,z956,z6])],[(0,[z0,z1,z2,z3,z5,z957]),(0,[z7,z0,z213,z3,z5,z6])],[(0,[z0,z1,z2,z41,z280,z6]),(0,[z0,z1,z2,z3,z5,z725]),(0,[z0,z1,z3,z958,z5,z6])],[(0,[z0,z1,z959,z3,z5,z6]),(0,[z42,z0,z1,z5,z279,z25]),(0,[z42,z179,z0,z3,z5,z231]),(0,[z0,z862,z2,z3,z5,z6]),(0,[z460,z0,z2,z5,z304,z6])],[(0,[z0,z1,z2,z5,z261,z25]),(0,[z0,z1,z331,z41,z5,z6]),(0,[z42,z31,z0,z1,z6,z25]),(0,[z257,z7,z1,z3,z5,z6]),(0,[z0,z1,z2,z41,z5,z327]),(0,[z0,z1,z5,z438,z68,z25]),(0,[z960,z1,z2,z3,z5,z6]),(0,[z0,z2,z3,z5,z714,z231]),(0,[z0,z1,z2,z3,z804,z6])],[(0,[z42,z1,z5,z6,z71,z25]),(0,[z0,z961,z2,z3,z5,z6]),(0,[z0,z1,z2,z5,z25,z586]),(0,[z0,z1,z2,z353,z145,z134])],[(0,[z0,z1,z2,z962,z5,z6]),(0,[z42,z0,z1,z3,z5,z28]),(0,[z460,z7,z0,z1,z5,z6]),(0,[z0,z1,z2,z3,z5,z731]),(0,[z0,z1,z963,z3,z5,z6]),(0,[z66,z0,z1,z2,z117,z6])],[(0,[z176,z0,z1,z3,z280,z6]),(0,[z7,z0,z3,z5,z304,z6]),(0,[z0,z1,z3,z5,z226,z33]),(0,[z0,z1,z2,z231,z305,z25]),(0,[z0,z1,z871,z3,z5,z6])]],
   [[(0,[z0,z1,z2,z3,z901,z6]),(0,[z0,z1,z3,z964,z5,z6]),(0,[z0,z1,z2,z41,z5,z160]),(0,[z0,z1,z2,z41,z6,z305]),(0,[z965,z0,z2,z3,z5,z6])],[(0,[z0,z1,z2,z966,z5,z6]),(0,[z42,z0,z1,z3,z280,z6]),(0,[z42,z460,z0,z1,z5,z6]),(0,[z0,z1,z2,z272,z5,z25]),(0,[z967,z1,z2,z3,z5,z6])],[],[(0,[z0,z1,z2,z968,z5,z6]),(0,[z0,z1,z2,z969,z5,z6]),(0,[z0,z970,z2,z3,z5,z6])],[(0,[z0,z1,z971,z3,z5,z6]),(0,[z0,z1,z972,z3,z5,z6]),(0,[z0,z1,z2,z5,z279,z25]),(0,[z0,z1,z973,z3,z5,z6]),(0,[z179,z0,z2,z498,z5,z231]),(0,[z0,z1,z309,z5,z6,z610])],[(0,[z101,z7,z59,z3,z5,z6]),(0,[z974,z0,z1,z3,z5,z6]),(0,[z253,z0,z2,z5,z187,z6]),(0,[z227,z0,z1,z3,z5,z226]),(0,[z0,z1,z2,z277,z5,z25])],[(0,[z0,z443,z78,z3,z5,z6]),(0,[z0,z1,z975,z3,z5,z6]),(0,[z0,z213,z2,z265,z5,z6])],[(0,[z42,z0,z1,z3,z6,z305]),(0,[z66,z7,z0,z1,z117,z6]),(0,[z93,z0,z1,z2,z5,z25]),(0,[z0,z1,z976,z3,z5,z6]),(0,[z0,z1,z2,z394,z5,z25]),(0,[z0,z1,z2,z3,z5,z28]),(0,[z31,z0,z1,z2,z6,z25])],[(0,[z0,z1,z3,z5,z6,z977]),(0,[z185,z0,z78,z3,z5,z6]),(0,[z0,z18,z2,z41,z20,z6])],[(0,[z144,z0,z1,z2,z41,z260])],[(0,[z42,z0,z1,z44,z5,z6]),(0,[z0,z1,z2,z3,z280,z6]),(0,[z7,z0,z978,z3,z5,z6]),(0,[z51,z0,z1,z265,z5,z43]),(0,[z0,z1,z2,z870,z6,z25])],[(0,[z0,z1,z2,z979,z5,z6]),(0,[z0,z1,z3,z5,z6,z980]),(0,[z0,z1,z2,z5,z6,z981]),(0,[z1,z2,z3,z5,z982,z6])],[(0,[z0,z1,z331,z3,z5,z6]),(0,[z0,z1,z120,z3,z5,z279]),(0,[z0,z983,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z134,z28])],[(0,[z7,z0,z150,z3,z5,z6]),(0,[z0,z673,z35,z3,z5,z6])],[(0,[z0,z1,z2,z984,z5,z6]),(0,[z0,z1,z2,z5,z17,z25]),(0,[z0,z1,z507,z44,z5,z6])],[(0,[z42,z0,z3,z5,z6,z50])]],
   [[(0,[z0,z1,z985,z2,z5,z6]),(0,[z7,z0,z1,z208,z5,z6]),(0,[z0,z1,z21,z5,z6,z25]),(0,[z0,z1,z2,z986,z5,z6]),(0,[z0,z1,z2,z3,z5,z790]),(0,[z0,z1,z284,z5,z49,z25]),(0,[z0,z1,z2,z987,z5,z6]),(0,[z0,z1,z2,z3,z6,z305]),(0,[z144,z0,z1,z2,z3,z260])],[(0,[z118,z349,z2,z3,z5,z49]),(0,[z0,z1,z41,z5,z6,z16]),(0,[z0,z1,z5,z49,z16,z25]),(0,[z0,z1,z2,z3,z6,z988]),(0,[z345,z1,z2,z5,z6,z71])],[(0,[z80,z0,z2,z3,z5,z6]),(0,[z0,z1,z3,z5,z252,z43]),(0,[z0,z1,z2,z5,z6,z989])],[(0,[z990,z0,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z991]),(0,[z0,z1,z2,z44,z5,z6])],[(0,[z42,z0,z3,z177,z5,z6]),(0,[z0,z1,z3,z5,z6,z16]),(0,[z239,z1,z2,z5,z68,z25]),(0,[z0,z1,z2,z992,z5,z6])],[(0,[z227,z146,z0,z1,z3,z5]),(0,[z0,z431,z2,z3,z5,z189])],[(0,[z0,z1,z2,z993,z5,z6]),(0,[z163,z0,z1,z15,z6,z25])],[(0,[z7,z0,z1,z3,z186,z6]),(0,[z222,z0,z2,z3,z839,z6]),(0,[z474,z1,z2,z44,z5,z6])],[(0,[z0,z1,z2,z994,z5,z6]),(0,[z0,z18,z2,z3,z20,z6]),(0,[z0,z1,z2,z5,z6,z995]),(0,[z0,z315,z2,z505,z5,z6]),(0,[z996,z0,z1,z2,z6,z25])],[(0,[z144,z7,z0,z1,z3,z260]),(0,[z0,z1,z2,z3,z997,z6])],[(0,[z42,z229,z1,z3,z5,z6]),(0,[z7,z1,z46,z5,z6,z25]),(0,[z0,z1,z2,z41,z5,z82]),(0,[z0,z1,z562,z479,z5,z6])],[(0,[z42,z0,z1,z126,z5,z6]),(0,[z7,z0,z1,z450,z5,z6]),(0,[z0,z998,z2,z3,z5,z6]),(0,[z0,z1,z5,z226,z187,z6])],[(0,[z0,z1,z2,z41,z5,z87]),(0,[z0,z110,z2,z471,z5,z6])],[(0,[z7,z1,z3,z5,z6,z376]),(0,[z0,z1,z2,z999,z5,z6]),(0,[z0,z1,z180,z498,z5,z6]),(0,[z1000,z0,z1,z3,z5,z6])],[(0,[z223,z0,z1,z3,z5,z340]),(0,[z0,z1,z2,z847,z5,z6]),(0,[z597,z1,z2,z3,z26,z6])],[(0,[z42,z0,z801,z3,z5,z6]),(0,[z0,z1,z2,z1001,z5,z6]),(0,[z368,z0,z1,z127,z5,z6]),(0,[z0,z150,z2,z471,z5,z6])]],
   [[(0,[z7,z0,z1,z473,z5,z6]),(0,[z0,z1,z2,z41,z145,z134])],[(0,[z201,z0,z708,z3,z5,z6])],[(0,[z42,z91,z0,z115,z5,z6]),(0,[z0,z1,z2,z3,z1002,z6])],[(0,[z146,z0,z1,z3,z5,z6]),(0,[z42,z0,z1,z505,z5,z6]),(0,[z48,z1,z2,z5,z6,z71]),(0,[z0,z2,z708,z3,z5,z6]),(0,[z699,z0,z1,z2,z5,z25]),(0,[z932,z0,z1,z2,z3,z6]),(0,[z0,z1,z34,z508,z5,z6])],[(0,[z0,z1,z3,z1003,z5,z6]),(0,[z1004,z0,z1,z2,z5,z6]),(0,[z7,z0,z1,z6,z305,z25]),(0,[z1005,z0,z1,z2,z5,z6])],[(0,[z0,z1,z2,z5,z299,z25])],[(0,[z163,z0,z1,z3,z280,z6]),(0,[z1006,z0,z1,z3,z5,z6]),(0,[z0,z1,z2,z145,z134,z446])],[(0,[z135,z19,z0,z2,z5,z6]),(0,[z42,z0,z1,z3,z1007,z6]),(0,[z42,z0,z1,z3,z145,z134]),(0,[z0,z1,z3,z27,z426,z6]),(0,[z0,z1,z2,z3,z5,z1008]),(0,[z91,z0,z1,z2,z5,z87]),(0,[z0,z1,z2,z1009,z5,z6]),(0,[z1010,z0,z1,z3,z5,z6]),(0,[z1011,z1,z2,z3,z5,z6]),(0,[z0,z1,z1012,z41,z5,z6])],[(0,[z1013,z0,z1,z2,z3,z5]),(0,[z1014,z0,z1,z3,z5,z6])],[(0,[z0,z1,z2,z483,z5,z25]),(0,[z0,z1,z69,z3,z5,z220]),(0,[z0,z1,z1015,z3,z5,z6])],[(0,[z0,z1,z2,z3,z1016,z6]),(0,[z222,z0,z2,z3,z186,z6]),(0,[z42,z0,z1,z3,z1017,z6]),(0,[z42,z1,z849,z3,z5,z6]),(0,[z0,z1,z2,z1018,z5,z6])],[(0,[z267,z724,z2,z3,z5,z6]),(0,[z0,z1,z2,z5,z1019,z6]),(0,[z210,z2,z3,z304,z14,z6])],[(0,[z42,z1,z3,z5,z691,z6]),(0,[z1020,z0,z1,z3,z5,z6]),(0,[z0,z1,z2,z1021,z5,z6]),(0,[z0,z1,z2,z505,z5,z6])],[(0,[z0,z1,z1022,z3,z5,z6]),(0,[z174,z0,z1,z127,z5,z6]),(0,[z0,z1,z295,z27,z6,z25])],[(0,[z0,z1,z244,z5,z6,z25]),(1,[z1,z2,z723,z5,z6]),(0,[z0,z1,z2,z106,z5,z220]),(0,[z0,z1,z1023,z3,z5,z6])],[(0,[z1024,z0,z1,z2,z3,z5]),(0,[z0,z1,z551,z41,z5,z6])]],
   [[(0,[z0,z1,z2,z3,z1007,z6]),(0,[z0,z1,z3,z136,z5,z6]),(0,[z293,z0,z1,z2,z5,z25]),(0,[z399,z1,z2,z3,z5,z49]),(0,[z0,z1,z2,z5,z6,z1025]),(0,[z1026,z0,z1,z3,z5,z6]),(0,[z1027,z1,z2,z3,z5,z6]),(0,[z144,z0,z1,z2,z3,z96]),(0,[z0,z1,z2,z3,z145,z134])],[(0,[z91,z0,z415,z2,z5,z6]),(0,[z48,z1,z594,z2,z5,z6]),(0,[z91,z0,z2,z121,z5,z6]),(0,[z24,z1,z2,z5,z6,z215])],[(0,[z42,z0,z1,z280,z6,z25]),(0,[z7,z0,z3,z5,z6,z1028]),(0,[z0,z1,z851,z5,z6,z25]),(0,[z144,z0,z1,z2,z3,z746])],[(0,[z0,z1,z2,z3,z1017,z6]),(0,[z0,z1,z5,z343,z6,z25]),(0,[z0,z1,z1029,z3,z5,z6]),(0,[z0,z1,z2,z41,z5,z171])],[(0,[z0,z1,z1030,z41,z5,z6])],[(0,[z0,z2,z3,z5,z304,z6]),(0,[z80,z7,z0,z3,z5,z6]),(0,[z105,z1,z2,z3,z90,z6]),(0,[z0,z1031,z2,z3,z5,z6])],[(0,[z42,z474,z1,z3,z5,z6]),(0,[z42,z369,z1,z3,z5,z6]),(0,[z0,z1,z2,z473,z5,z25])],[(0,[z0,z1,z1012,z3,z5,z6])],[(0,[z42,z7,z1,z3,z5,z6]),(0,[z0,z1032,z2,z3,z5,z6]),(0,[z652,z0,z2,z3,z5,z231]),(0,[z183,z0,z1,z2,z5,z25])],[(0,[z42,z404,z1,z3,z5,z6]),(1,[z0,z1,z3,z5,z888])],[(0,[z1033,z0,z1,z3,z5,z6]),(0,[z0,z1,z2,z41,z5,z28])],[(0,[z0,z1,z1034,z3,z5,z6]),(0,[z42,z0,z1,z3,z5,z1035]),(0,[z0,z1,z2,z280,z6,z25]),(0,[z42,z1,z8,z3,z198,z6]),(0,[z0,z1,z36,z41,z5,z6]),(0,[z91,z0,z2,z115,z5,z220]),(0,[z31,z0,z1,z2,z6,z100])],[(0,[z97,z0,z422,z3,z5,z6])],[(0,[z146,z0,z1,z3,z280,z6]),(0,[z1036,z0,z1,z3,z5,z6]),(0,[z0,z1,z2,z5,z6,z1037])],[(0,[z0,z1,z1038,z3,z5,z6]),(0,[z227,z118,z1,z2,z3,z5]),(0,[z118,z1,z2,z3,z5,z655]),(0,[z0,z1,z483,z5,z6,z16])],[(0,[z42,z0,z1039,z3,z5,z6]),(0,[z42,z183,z0,z1,z5,z25]),(0,[z0,z1,z551,z3,z5,z6]),(0,[z7,z0,z315,z3,z5,z6]),(0,[z0,z234,z3,z5,z6,z231])]],
   [[(0,[z0,z1,z331,z126,z5,z6]),(0,[z0,z1,z295,z3,z728,z6])],[(0,[z183,z7,z0,z1,z5,z25])],[(0,[z7,z0,z1,z5,z6,z420]),(0,[z0,z1,z2,z5,z60,z712])],[(0,[z0,z1,z2,z3,z746,z260])],[(0,[z0,z1,z2,z3,z5,z1035]),(0,[z0,z1,z3,z5,z1040,z6]),(0,[z118,z474,z1,z2,z3,z5]),(0,[z0,z1,z2,z788,z5,z6]),(0,[z0,z1,z1030,z3,z5,z6])],[(0,[z101,z131,z2,z3,z5,z6]),(0,[z0,z1,z2,z5,z6,z911]),(0,[z0,z1,z2,z3,z5,z1041]),(0,[z42,z31,z0,z1,z3,z6]),(0,[z0,z1,z2,z894,z5,z6]),(0,[z80,z0,z2,z41,z5,z6])],[(0,[z101,z135,z59,z2,z5,z6]),(0,[z135,z0,z1,z331,z5,z6]),(0,[z0,z1,z1042,z3,z5,z6]),(0,[z7,z0,z1,z5,z6,z446]),(0,[z0,z18,z2,z20,z6,z25])],[(0,[z42,z0,z116,z106,z5,z6]),(0,[z879,z1,z2,z5,z6,z25])],[(0,[z0,z1,z295,z3,z198,z6]),(0,[z0,z1,z234,z3,z5,z6]),(0,[z72,z0,z2,z3,z5,z231])],[(0,[z7,z1,z3,z5,z634,z6]),(0,[z0,z1,z2,z5,z681,z25]),(0,[z137,z0,z1,z2,z5,z25]),(0,[z0,z18,z2,z3,z839,z6]),(0,[z0,z1,z2,z5,z6,z712])],[(0,[z0,z212,z441,z3,z5,z6]),(0,[z0,z2,z5,z231,z217,z25]),(0,[z0,z1,z321,z5,z6,z25]),(0,[z1043,z0,z1,z3,z5,z6])],[(0,[z42,z0,z1,z3,z1044,z6]),(0,[z42,z0,z1,z153,z5,z6]),(0,[z0,z1,z36,z3,z5,z6])],[(0,[z47,z190,z1,z158,z5,z6]),(0,[z1,z2,z3,z5,z739,z6]),(0,[z0,z104,z2,z5,z189,z420]),(0,[z66,z0,z1,z2,z53,z6])],[(0,[z7,z0,z349,z3,z5,z6])],[(0,[z0,z1,z1045,z3,z5,z6]),(0,[z287,z0,z1,z3,z274,z6]),(1,[z0,z2,z5,z50,z25]),(0,[z0,z1,z37,z783,z5,z6])],[(0,[z42,z0,z1,z3,z1046,z6]),(0,[z0,z1047,z2,z3,z5,z6]),(0,[z227,z0,z2,z3,z5,z304]),(0,[z0,z1,z2,z3,z839,z6])]],
   [[(0,[z0,z1,z1048,z3,z5,z6])],[(0,[z7,z0,z1,z330,z5,z6]),(0,[z7,z0,z1,z471,z5,z6]),(0,[z0,z1,z3,z5,z1049,z6]),(0,[z0,z1,z2,z5,z6,z1050]),(0,[z0,z1,z2,z5,z6,z1051])],[(0,[z0,z1,z126,z2,z5,z6]),(0,[z42,z7,z1,z3,z280,z6]),(0,[z42,z0,z110,z3,z5,z6]),(0,[z0,z2,z3,z5,z6,z1052]),(0,[z404,z1,z2,z5,z6,z25])],[(0,[z31,z7,z0,z1,z6,z25]),(0,[z0,z1,z2,z3,z5,z1053])],[(0,[z0,z1,z2,z3,z1044,z6]),(0,[z0,z1,z2,z153,z5,z6]),(0,[z0,z1,z34,z5,z6,z610])],[(0,[z623,z7,z1,z3,z5,z6]),(0,[z0,z1,z3,z5,z1054,z6]),(0,[z1055,z1,z2,z3,z5,z6]),(0,[z1056,z0,z1,z3,z5,z6])],[(0,[z19,z267,z244,z3,z5,z6]),(0,[z7,z0,z1,z483,z5,z6]),(0,[z0,z2,z3,z1057,z5,z6]),(0,[z146,z0,z1,z41,z5,z6]),(0,[z0,z1,z1058,z3,z5,z6]),(0,[z1059,z0,z1,z41,z5,z6])],[(0,[z0,z1,z2,z1060,z5,z6]),(0,[z0,z1,z120,z3,z5,z888])],[(0,[z0,z1,z2,z3,z1046,z6]),(0,[z42,z0,z1,z3,z1061,z6]),(0,[z42,z66,z0,z1,z117,z6]),(0,[z0,z1,z3,z5,z1062,z6]),(0,[z319,z0,z1,z2,z5,z25])],[],[(0,[z0,z1063,z1,z3,z5,z6]),(0,[z228,z0,z1,z5,z6,z25]),(1,[z0,z708,z3,z5,z6])],[(0,[z0,z1,z3,z198,z280,z6]),(0,[z0,z1,z41,z5,z226,z6])],[(0,[z0,z1,z1064,z3,z5,z6]),(0,[z0,z2,z5,z6,z25,z1052])],[(0,[z19,z0,z2,z3,z5,z220]),(0,[z0,z1,z3,z5,z1065,z6]),(1,[z474,z1,z2,z5,z25])],[(0,[z0,z2,z3,z186,z6,z231]),(0,[z1066,z0,z1,z3,z5,z6]),(0,[z0,z1,z3,z5,z226,z6]),(0,[z0,z908,z2,z3,z5,z6]),(0,[z118,z1,z2,z5,z49,z298]),(0,[z91,z0,z69,z115,z5,z6]),(0,[z31,z183,z0,z1,z2,z25])],[(0,[z0,z1,z1067,z3,z5,z6]),(0,[z0,z116,z2,z106,z5,z6]),(0,[z0,z1068,z2,z3,z5,z6]),(0,[z144,z474,z1,z2,z3,z260]),(0,[z1069,z0,z1,z3,z5,z6])]],
   [[(0,[z7,z19,z267,z3,z5,z6]),(0,[z0,z978,z2,z3,z5,z6])],[(0,[z7,z0,z1,z3,z198,z6]),(0,[z0,z1,z2,z3,z1061,z6]),(0,[z7,z0,z1,z265,z5,z6]),(0,[z0,z116,z151,z2,z5,z6]),(0,[z996,z0,z1,z2,z3,z6])],[(0,[z0,z1070,z1,z3,z5,z6]),(0,[z0,z104,z2,z3,z5,z494]),(0,[z242,z0,z1,z127,z5,z6]),(0,[z0,z1,z2,z1071,z5,z6]),(0,[z144,z404,z1,z2,z3,z260])],[(0,[z253,z7,z0,z3,z5,z6]),(0,[z1072,z0,z1,z3,z5,z6]),(0,[z0,z1,z2,z153,z5,z49]),(0,[z91,z0,z2,z827,z5,z6])],[(0,[z0,z1,z2,z3,z5,z1073]),(0,[z0,z1,z2,z5,z6,z1074]),(0,[z0,z1,z2,z5,z221,z25]),(0,[z0,z1,z2,z145,z5,z446])],[(0,[z7,z0,z1,z3,z1075,z6]),(0,[z7,z0,z1,z3,z741,z6]),(0,[z1076,z0,z1,z3,z5,z6]),(0,[z0,z1077,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z1078]),(0,[z52,z0,z1,z2,z5,z25])],[(0,[z0,z1,z3,z5,z1079,z6]),(0,[z0,z1,z2,z524,z5,z25]),(0,[z0,z1,z2,z498,z5,z189]),(0,[z1059,z0,z1,z3,z5,z6])],[(0,[z118,z7,z1,z3,z5,z49]),(0,[z0,z1,z2,z532,z5,z25])],[(0,[z0,z2,z3,z5,z6,z1028]),(0,[z0,z2,z78,z5,z231,z25]),(0,[z0,z1,z2,z1080,z5,z6])],[(0,[z0,z1,z2,z5,z6,z1081]),(0,[z0,z1,z2,z5,z28,z25])],[(0,[z0,z1,z1082,z2,z5,z6]),(0,[z0,z1,z2,z3,z5,z1083])],[(0,[z42,z7,z1,z41,z5,z6]),(0,[z118,z1,z2,z5,z49,z25]),(0,[z144,z0,z1,z321,z3,z260])],[(0,[z0,z1,z2,z5,z6,z1084]),(0,[z352,z0,z1,z3,z15,z6]),(0,[z1085,z0,z1,z3,z5,z6])],[(0,[z7,z0,z1,z3,z5,z220]),(0,[z0,z1,z3,z1086,z5,z6]),(0,[z0,z1,z2,z3,z5,z1087]),(0,[z0,z1,z290,z3,z5,z6]),(0,[z664,z0,z1,z2,z5,z25]),(0,[z0,z1,z2,z1088,z5,z6])],[(0,[z42,z542,z1,z3,z5,z6]),(0,[z253,z0,z2,z3,z20,z6]),(0,[z239,z1,z2,z41,z5,z68]),(0,[z179,z0,z2,z3,z5,z231]),(0,[z0,z1,z34,z783,z5,z6])],[(0,[z135,z0,z1,z2,z5,z825]),(0,[z1,z2,z3,z5,z49,z790]),(0,[z201,z0,z78,z3,z5,z6]),(0,[z0,z1,z436,z5,z6,z25])]],
   [[],[(0,[z210,z7,z1,z3,z14,z6]),(0,[z105,z1,z2,z5,z68,z25]),(0,[z0,z1089,z2,z3,z5,z6])],[(0,[z19,z2,z3,z540,z5,z6]),(0,[z7,z0,z1,z498,z5,z6]),(0,[z0,z110,z2,z3,z5,z25])],[(0,[z0,z1090,z2,z3,z5,z6]),(0,[z253,z0,z2,z41,z5,z6]),(0,[z0,z1,z2,z555,z5,z25]),(0,[z0,z1,z1091,z3,z5,z6])],[(0,[z101,z389,z2,z3,z5,z6]),(0,[z253,z460,z0,z2,z5,z6])],[(0,[z42,z0,z1,z3,z1092,z6]),(0,[z1093,z0,z1,z3,z5,z6])],[(0,[z0,z1,z2,z1094,z5,z6]),(0,[z1095,z0,z1,z2,z3,z5])],[(0,[z333,z0,z1,z3,z426,z6]),(0,[z0,z2,z3,z5,z1096,z6]),(0,[z210,z1,z2,z187,z14,z6]),(0,[z163,z0,z1,z41,z15,z6]),(0,[z0,z1,z5,z6,z25,z1097])],[(0,[z42,z24,z1,z5,z6,z25]),(0,[z387,z0,z1,z3,z5,z252]),(0,[z0,z2,z177,z5,z6,z25]),(0,[z0,z1,z2,z3,z1098,z6]),(0,[z0,z1,z1099,z3,z5,z6])],[(0,[z42,z0,z1,z5,z6,z298]),(0,[z1100,z0,z1,z3,z5,z6]),(0,[z516,z0,z1,z3,z15,z6]),(1,[z0,z110,z2,z5,z25]),(0,[z52,z31,z0,z1,z2,z25])],[(0,[z0,z1,z3,z1101,z5,z6]),(0,[z42,z520,z1,z3,z5,z6]),(0,[z42,z1,z434,z3,z5,z6]),(0,[z0,z2,z3,z5,z6,z1102]),(0,[z0,z1,z2,z1103,z5,z6])],[(0,[z42,z227,z0,z1,z3,z5]),(0,[z47,z1,z2,z277,z5,z6]),(0,[z0,z1,z234,z41,z5,z6]),(0,[z0,z315,z2,z5,z6,z25])],[(0,[z0,z1,z2,z1104,z5,z6]),(0,[z0,z1,z1105,z3,z5,z6]),(0,[z0,z1,z2,z1106,z5,z6])],[(0,[z0,z724,z2,z3,z5,z6]),(0,[z1107,z0,z1,z3,z5,z6]),(0,[z0,z1,z3,z5,z728,z6]),(0,[z0,z1,z2,z730,z6,z25])],[(0,[z0,z104,z2,z3,z5,z261]),(0,[z0,z1,z2,z3,z1092,z6]),(0,[z42,z0,z213,z3,z5,z6]),(0,[z40,z1,z2,z63,z5,z6]),(0,[z239,z1,z2,z3,z5,z68]),(0,[z0,z104,z2,z473,z5,z189])],[(0,[z0,z1,z2,z1108,z5,z6]),(0,[z42,z639,z1,z3,z5,z6]),(0,[z0,z349,z2,z5,z49,z25]),(0,[z0,z1,z2,z41,z5,z278]),(0,[z0,z1,z3,z5,z6,z1109]),(0,[z0,z1,z2,z5,z584,z25])]],
   [[(0,[z42,z497,z1,z3,z5,z6]),(0,[z0,z1110,z2,z3,z5,z6])],[(0,[z101,z0,z2,z3,z5,z220]),(0,[z0,z1,z2,z5,z1111,z6]),(0,[z0,z1,z1112,z3,z5,z6]),(0,[z31,z0,z1,z2,z145,z25])],[(0,[z0,z1,z2,z5,z6,z298]),(0,[z227,z1,z2,z3,z5,z68])],[(0,[z253,z0,z2,z3,z5,z6]),(0,[z174,z0,z1,z296,z5,z6]),(0,[z0,z1,z2,z29,z30,z160]),(0,[z0,z1,z711,z3,z5,z6])],[(0,[z0,z1,z2,z5,z87,z25]),(0,[z144,z0,z1,z2,z3,z677]),(0,[z0,z1,z284,z41,z5,z6]),(0,[z51,z0,z1,z5,z43,z25])],[(0,[z174,z0,z1,z783,z5,z6])],[(0,[z42,z0,z1,z5,z6,z25]),(0,[z42,z0,z1,z3,z5,z278])],[(0,[z210,z1,z2,z14,z6,z25]),(0,[z0,z1,z180,z3,z5,z6]),(0,[z0,z2,z3,z5,z1113,z6]),(0,[z163,z0,z1,z3,z15,z6]),(0,[z0,z1,z2,z232,z6,z305])],[(0,[z227,z253,z0,z2,z3,z5])],[(0,[z1114,z0,z1,z3,z5,z6]),(0,[z0,z1,z1115,z3,z5,z6]),(0,[z0,z1116,z2,z3,z5,z6]),(0,[z0,z1,z2,z5,z611,z25])],[(0,[z0,z1,z1117,z3,z5,z6]),(0,[z0,z1,z507,z5,z6,z25]),(0,[z0,z1,z2,z3,z145,z305])],[(0,[z7,z1,z3,z5,z6,z141]),(0,[z0,z1,z1118,z3,z5,z6])],[(0,[z538,z7,z1,z3,z5,z6]),(0,[z0,z1,z2,z5,z98,z25]),(0,[z0,z2,z5,z92,z231,z25]),(0,[z31,z0,z1,z2,z41,z6])],[(0,[z0,z1,z323,z41,z5,z6]),(0,[z210,z1,z3,z226,z14,z6]),(0,[z239,z1,z2,z3,z5,z790]),(0,[z159,z0,z1,z2,z5,z25]),(0,[z0,z1,z120,z3,z5,z584])],[(0,[z91,z674,z0,z2,z5,z6]),(0,[z227,z0,z1,z2,z1119,z5]),(0,[z0,z1120,z2,z3,z5,z6]),(0,[z0,z1,z783,z127,z5,z6])],[(0,[z0,z1,z2,z5,z6,z25]),(0,[z0,z1,z1117,z3,z391,z6]),(0,[z0,z1,z2,z5,z395,z25]),(0,[z0,z1,z2,z3,z5,z278]),(0,[z0,z1,z5,z6,z25,z1121]),(0,[z490,z0,z1,z501,z5,z6])]],
   [[(0,[z31,z48,z0,z1,z2,z6]),(0,[z0,z1,z295,z3,z670,z6])],[(0,[z179,z7,z0,z3,z5,z231]),(0,[z0,z3,z136,z177,z5,z6]),(0,[z1122,z0,z1,z3,z5,z6]),(0,[z0,z1,z2,z189,z305,z25]),(0,[z0,z1,z295,z3,z182,z6])],[(0,[z42,z0,z150,z3,z5,z6]),(0,[z66,z0,z1,z2,z6,z305])],[(0,[z0,z2,z5,z304,z6,z25]),(0,[z31,z0,z1,z2,z3,z6]),(0,[z144,z0,z1,z507,z5,z25]),(0,[z474,z1,z2,z5,z6,z25])],[(0,[z0,z1,z284,z3,z5,z6]),(0,[z0,z1,z120,z3,z5,z165])],[(0,[z0,z1,z2,z41,z186,z6]),(0,[z42,z0,z1,z208,z5,z6]),(0,[z80,z0,z3,z136,z5,z6])],[(0,[z42,z0,z18,z3,z20,z6]),(0,[z0,z1,z2,z5,z6,z1123]),(0,[z1,z2,z3,z5,z1124,z6]),(0,[z0,z315,z3,z5,z6,z43])],[(0,[z7,z0,z1,z41,z5,z25]),(0,[z1125,z0,z1,z3,z5,z6]),(0,[z72,z0,z2,z5,z231,z25])],[(0,[z118,z1,z2,z3,z5,z98])],[(0,[z0,z1,z3,z280,z6,z43]),(0,[z0,z1,z2,z5,z204,z25]),(0,[z1043,z474,z1,z3,z5,z6])],[(0,[z0,z1,z321,z471,z5,z6])],[],[(0,[z42,z0,z1,z3,z186,z6]),(0,[z135,z0,z1,z2,z5,z6]),(0,[z0,z1,z3,z5,z1126,z6]),(0,[z31,z7,z0,z1,z3,z6])],[(0,[z0,z1,z323,z3,z5,z6]),(0,[z42,z0,z1,z1127,z5,z6]),(0,[z42,z0,z1,z29,z30,z6]),(0,[z0,z1039,z2,z3,z5,z6]),(0,[z0,z1,z2,z647,z5,z25]),(0,[z0,z1,z2,z3,z5,z888])],[(0,[z146,z0,z1,z3,z15,z6]),(0,[z0,z1,z2,z5,z6,z1128]),(0,[z0,z1,z2,z483,z5,z60]),(0,[z0,z1,z2,z208,z5,z6]),(0,[z0,z1,z871,z5,z6,z25])],[(0,[z0,z1129,z2,z3,z5,z6]),(0,[z0,z1,z2,z1130,z5,z6]),(0,[z0,z1,z2,z5,z655,z25])]],
   [[(0,[z0,z1,z290,z41,z5,z6]),(0,[z144,z0,z1,z2,z305,z25])],[(0,[z179,z0,z2,z41,z5,z231]),(0,[z478,z0,z1,z2,z5,z25]),(0,[z1131,z0,z1,z3,z5,z6])],[(0,[z201,z0,z78,z41,z5,z6]),(0,[z0,z212,z708,z3,z5,z6]),(0,[z0,z1,z120,z5,z165,z411]),(0,[z0,z1,z2,z29,z471,z6]),(0,[z0,z556,z2,z5,z6,z217])],[(0,[z0,z1,z2,z3,z1132,z6]),(0,[z42,z0,z1,z3,z1133,z6])],[(0,[z0,z1,z2,z3,z5,z1134]),(0,[z0,z464,z1,z2,z5,z25])],[(0,[z0,z1,z2,z3,z186,z6]),(0,[z48,z1,z2,z5,z544,z6]),(0,[z0,z2,z3,z20,z839,z6]),(0,[z31,z0,z1,z851,z6,z25])],[(0,[z42,z0,z1,z3,z1135,z6]),(0,[z0,z1,z2,z1127,z5,z6]),(0,[z1136,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z29,z30,z6])],[(0,[z1137,z0,z1,z2,z3,z6]),(0,[z19,z267,z2,z41,z5,z6]),(0,[z1138,z0,z1,z3,z5,z6]),(0,[z1139,z0,z1,z2,z5,z6]),(0,[z0,z1,z2,z1140,z5,z6]),(0,[z0,z2,z3,z827,z5,z6])],[(0,[z0,z1,z1141,z3,z5,z6]),(0,[z0,z1,z2,z153,z5,z68]),(0,[z0,z1142,z2,z3,z5,z6])],[(0,[z0,z1,z59,z2,z5,z911]),(0,[z0,z3,z5,z6,z50,z16]),(0,[z0,z1,z2,z1143,z5,z6])],[(0,[z31,z0,z1,z2,z117,z6])],[(0,[z0,z1,z331,z5,z6,z25]),(0,[z0,z1,z2,z473,z5,z60]),(0,[z1144,z0,z1,z3,z5,z6]),(0,[z0,z2,z41,z1145,z5,z6])],[(0,[z91,z0,z2,z630,z5,z6]),(0,[z0,z1,z2,z5,z666,z25]),(0,[z0,z1,z2,z3,z1133,z6]),(0,[z0,z1,z2,z1146,z5,z6]),(0,[z0,z1,z41,z1147,z5,z6])],[(0,[z0,z1,z2,z3,z6,z1148]),(0,[z0,z1,z2,z5,z233,z25]),(0,[z38,z0,z1,z3,z5,z43])],[(0,[z66,z0,z1,z2,z5,z87]),(0,[z0,z1,z2,z473,z5,z6]),(0,[z0,z1,z3,z5,z888,z43]),(0,[z0,z2,z3,z1145,z5,z6])],[(0,[z0,z1,z2,z3,z1135,z6]),(0,[z0,z1,z2,z3,z5,z1149]),(0,[z0,z1,z2,z1150,z5,z6])]],
   [[(0,[z0,z2,z3,z5,z1151,z6]),(0,[z0,z1,z3,z5,z6,z1097]),(0,[z0,z1,z2,z1152,z5,z6]),(0,[z1153,z1,z2,z3,z5,z6])],[(0,[z1,z2,z723,z158,z5,z6]),(0,[z47,z1,z136,z158,z5,z6]),(0,[z0,z1,z2,z3,z739,z6]),(0,[z0,z1,z2,z5,z271,z25]),(0,[z1154,z0,z1,z3,z5,z6]),(0,[z0,z1,z2,z5,z6,z718])],[(0,[z0,z104,z234,z3,z5,z6]),(0,[z31,z345,z0,z1,z2,z6])],[(0,[z0,z1,z1155,z3,z5,z6])],[(0,[z0,z1,z2,z1156,z5,z6]),(0,[z253,z0,z2,z3,z92,z6]),(0,[z0,z11,z2,z106,z5,z6]),(0,[z0,z213,z2,z41,z5,z6]),(0,[z0,z1,z2,z6,z25,z988])],[(0,[z42,z407,z1,z3,z5,z6]),(0,[z0,z2,z3,z5,z6,z714])],[(0,[z80,z48,z0,z2,z5,z6]),(0,[z767,z0,z2,z3,z5,z6])],[(0,[z19,z267,z2,z3,z5,z6]),(0,[z0,z1,z2,z1119,z5,z6]),(0,[z52,z0,z1,z2,z53,z6]),(0,[z1076,z404,z1,z3,z5,z6])],[(0,[z0,z1,z2,z3,z5,z1157]),(0,[z51,z0,z1,z41,z5,z43])],[(0,[z1158,z0,z1,z2,z5,z6])],[(0,[z0,z1,z551,z3,z15,z6]),(0,[z0,z1,z180,z41,z5,z6])],[(0,[z0,z1,z3,z1159,z5,z6]),(0,[z42,z105,z1,z3,z26,z6]),(0,[z0,z1,z2,z1160,z5,z6]),(0,[z0,z1,z2,z1161,z5,z6]),(0,[z0,z1,z1162,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z714]),(0,[z0,z1,z2,z12,z5,z25])],[(0,[z0,z1,z3,z198,z15,z6]),(0,[z7,z0,z1,z5,z340,z25]),(0,[z0,z1,z2,z765,z6,z25]),(0,[z0,z1,z2,z938,z6,z25])],[(0,[z418,z0,z1,z199,z5,z6]),(0,[z0,z1,z2,z483,z5,z327]),(0,[z179,z0,z2,z5,z231,z25]),(0,[z0,z1,z2,z29,z30,z28])],[(0,[z0,z1,z2,z3,z5,z1163]),(0,[z1164,z1,z2,z3,z5,z6]),(0,[z0,z1,z1165,z3,z5,z6]),(0,[z0,z1,z2,z804,z117,z6]),(0,[z144,z0,z110,z2,z3,z260])],[(0,[z0,z1,z2,z3,z1166,z6])]],
   [[(0,[z7,z0,z1,z3,z5,z33]),(0,[z763,z0,z1,z3,z5,z6])],[(0,[z105,z1,z2,z26,z6,z25]),(0,[z66,z0,z1,z2,z804,z6])],[(0,[z42,z0,z1,z3,z1167,z6]),(0,[z146,z0,z1,z5,z6,z25])],[(0,[z0,z1,z37,z569,z5,z6]),(0,[z0,z3,z5,z226,z304,z6]),(0,[z0,z1,z2,z1168,z5,z6])],[(0,[z0,z1,z2,z1169,z5,z6]),(0,[z7,z0,z104,z3,z5,z189]),(0,[z0,z116,z1,z2,z5,z87]),(0,[z0,z1,z41,z5,z419,z6]),(0,[z0,z213,z2,z3,z5,z6])],[(0,[z210,z460,z1,z2,z14,z6]),(0,[z0,z1,z1170,z3,z5,z6])],[(0,[z1171,z0,z1,z3,z5,z6]),(1,[z0,z1,z3,z728,z6])],[(0,[z42,z0,z3,z5,z304,z6]),(0,[z0,z1,z3,z5,z419,z6]),(0,[z0,z1,z1172,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z1173]),(0,[z0,z1,z120,z41,z5,z165])],[(0,[z0,z1,z3,z5,z6,z1121]),(0,[z0,z2,z5,z187,z304,z6]),(0,[z51,z0,z1,z3,z5,z43]),(0,[z0,z1,z1015,z5,z6,z25]),(0,[z0,z1,z2,z606,z12,z6])],[(0,[z1174,z1,z2,z3,z5,z6])],[(0,[z0,z1,z2,z1175,z5,z6])],[(0,[z42,z0,z1,z5,z6,z446]),(0,[z0,z1,z2,z3,z1167,z6]),(0,[z0,z1,z5,z419,z6,z25]),(0,[z683,z0,z2,z3,z5,z231])],[(0,[z579,z0,z78,z3,z5,z6]),(0,[z66,z0,z1,z2,z5,z28])],[(0,[z0,z1,z2,z1176,z5,z6]),(0,[z0,z1,z2,z3,z5,z1177]),(0,[z48,z1,z21,z63,z5,z6])],[(0,[z0,z1,z2,z5,z1178,z6]),(0,[z0,z1,z2,z5,z322,z25]),(0,[z42,z1,z3,z472,z5,z6]),(0,[z800,z0,z2,z3,z5,z6]),(0,[z48,z0,z1,z2,z5,z220]),(0,[z0,z1,z2,z5,z95,z25])],[(0,[z0,z1,z2,z5,z327,z25])]],
   [[(0,[z7,z0,z1,z5,z189,z25]),(0,[z0,z1,z2,z843,z5,z25]),(0,[z805,z1,z2,z3,z5,z6])],[(0,[z0,z1,z1179,z3,z5,z6]),(0,[z144,z66,z0,z1,z2,z25])],[(0,[z42,z0,z349,z3,z5,z6]),(0,[z105,z1,z2,z3,z26,z6]),(0,[z1180,z0,z1,z3,z5,z6])],[(0,[z42,z0,z1,z5,z336,z25]),(0,[z1181,z0,z1,z3,z5,z6]),(0,[z0,z1,z2,z3,z6,z896]),(0,[z1182,z1,z2,z3,z5,z6]),(0,[z0,z1,z1183,z3,z5,z6])],[(0,[z0,z1,z2,z391,z6,z25]),(0,[z0,z1,z2,z5,z119,z25]),(0,[z0,z1,z2,z5,z6,z446]),(0,[z1184,z0,z1,z2,z5,z6])],[(0,[z0,z1,z1185,z3,z5,z6]),(1,[z0,z1,z2,z804,z6]),(0,[z0,z1,z2,z3,z6,z746])],[(0,[z42,z0,z1,z330,z5,z6]),(0,[z42,z1,z3,z5,z6,z653]),(0,[z42,z0,z1,z471,z5,z6]),(0,[z460,z146,z0,z1,z5,z6]),(0,[z0,z1,z1186,z3,z5,z6])],[(0,[z42,z7,z1,z5,z6,z25]),(0,[z7,z1,z372,z3,z5,z6]),(1,[z1,z2,z3,z5,z790]),(0,[z0,z1,z2,z121,z5,z25])],[(0,[z0,z1,z2,z3,z5,z1187]),(0,[z0,z1,z1188,z3,z5,z6]),(0,[z0,z1,z2,z3,z1189,z6]),(0,[z0,z1,z2,z3,z5,z1190]),(0,[z1191,z1,z2,z3,z5,z6]),(0,[z66,z0,z1,z436,z117,z6])],[(0,[z1033,z0,z1,z5,z6,z25])],[(0,[z42,z239,z1,z3,z5,z68]),(0,[z0,z1,z2,z3,z5,z1192]),(0,[z1193,z0,z1,z3,z5,z6]),(0,[z0,z1,z2,z1194,z5,z6]),(0,[z0,z1,z507,z471,z5,z6])],[(0,[z42,z0,z1,z483,z5,z6]),(0,[z0,z1,z2,z3,z5,z1195]),(0,[z174,z0,z1,z501,z5,z6])],[(0,[z0,z1,z2,z3,z1196,z6]),(0,[z644,z0,z1,z3,z280,z6]),(0,[z0,z1,z2,z5,z336,z25]),(0,[z0,z1,z2,z1197,z5,z6]),(0,[z1198,z0,z1,z3,z5,z6])],[(0,[z144,z42,z0,z1,z3,z260]),(0,[z0,z1199,z2,z3,z5,z6]),(0,[z0,z1,z1200,z3,z5,z6]),(0,[z0,z1,z2,z5,z160,z25])],[(0,[z7,z0,z1,z5,z49,z25]),(0,[z1201,z0,z1,z3,z5,z6]),(0,[z0,z1,z551,z5,z6,z25]),(0,[z0,z1,z2,z1202,z5,z6])],[(0,[z0,z2,z3,z1203,z5,z6]),(0,[z0,z1,z2,z330,z5,z6]),(0,[z0,z1,z2,z471,z5,z6])]],
   [[(0,[z1204,z0,z1,z3,z5,z6])],[(0,[z0,z1,z2,z3,z5,z1205]),(0,[z0,z1,z3,z5,z1206,z6]),(0,[z7,z0,z1,z803,z5,z6]),(0,[z0,z2,z3,z5,z1207,z6]),(0,[z0,z1,z2,z5,z658,z25])],[(0,[z1208,z0,z1,z3,z5,z6])],[(0,[z0,z1,z2,z3,z1209,z6]),(0,[z42,z0,z1,z3,z1210,z6]),(0,[z42,z0,z1,z450,z5,z6]),(0,[z0,z1,z1211,z3,z5,z6]),(0,[z0,z1,z2,z5,z175,z25]),(0,[z474,z1,z2,z471,z5,z6])],[(0,[z7,z0,z1,z5,z187,z6]),(0,[z0,z1,z2,z483,z5,z6])],[(0,[z42,z19,z267,z3,z5,z6]),(0,[z0,z1,z2,z30,z408,z6]),(0,[z404,z1,z2,z471,z5,z6])],[(0,[z227,z0,z1,z2,z5,z187]),(0,[z0,z1,z2,z1212,z5,z6])],[(0,[z1213,z0,z2,z3,z5,z6]),(0,[z0,z1,z3,z1214,z5,z6]),(0,[z0,z1,z234,z5,z6,z25]),(0,[z0,z1215,z2,z3,z5,z6]),(0,[z0,z110,z2,z3,z5,z60])],[(0,[z135,z7,z0,z1,z5,z6]),(0,[z42,z0,z1,z473,z5,z6]),(0,[z1216,z0,z1,z3,z5,z6]),(0,[z0,z738,z2,z3,z5,z6]),(0,[z0,z2,z3,z5,z839,z6]),(0,[z0,z110,z321,z3,z5,z6])],[(0,[z0,z1,z2,z5,z200,z25]),(0,[z0,z1,z2,z3,z5,z1217])],[(0,[z0,z1,z2,z5,z6,z1218]),(0,[z0,z1,z36,z5,z6,z25]),(0,[z0,z1,z36,z3,z5,z278])],[(0,[z0,z1,z2,z3,z5,z911]),(0,[z0,z284,z3,z5,z6,z50]),(0,[z0,z1,z2,z498,z5,z231]),(0,[z736,z0,z1,z2,z6,z25]),(0,[z0,z150,z321,z3,z5,z6])],[(0,[z42,z0,z1,z6,z305,z25]),(0,[z0,z1,z2,z3,z1210,z6]),(0,[z0,z1,z2,z450,z5,z6]),(0,[z227,z0,z1,z2,z1175,z5])],[(0,[z0,z1,z2,z1219,z5,z6]),(0,[z0,z1,z3,z1220,z5,z6]),(0,[z1221,z0,z2,z3,z5,z6])],[(0,[z0,z1,z1222,z3,z5,z6]),(0,[z118,z1,z2,z41,z5,z49]),(0,[z0,z1,z34,z65,z5,z6]),(0,[z0,z1,z2,z1223,z5,z6]),(0,[z31,z0,z1,z851,z3,z6]),(0,[z0,z1,z2,z3,z5,z746])],[(0,[z101,z59,z2,z3,z5,z6]),(0,[z672,z0,z78,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z712])]],
   [[(0,[z47,z7,z1,z158,z5,z6]),(0,[z0,z1,z1224,z3,z5,z6])],[(0,[z253,z0,z3,z5,z226,z6]),(0,[z1225,z0,z1,z3,z5,z6])],[(0,[z1226,z0,z1,z2,z5,z6]),(0,[z42,z0,z1,z3,z5,z220]),(0,[z0,z1,z3,z1147,z5,z6]),(0,[z1,z2,z3,z739,z14,z6])],[(0,[z0,z1,z2,z3,z1075,z6]),(0,[z0,z2,z3,z5,z6,z1227]),(0,[z1228,z1,z2,z3,z5,z6]),(0,[z404,z150,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z134,z746])],[(0,[z101,z59,z2,z3,z391,z6]),(0,[z42,z675,z1,z3,z5,z6]),(0,[z0,z1,z2,z1229,z5,z6]),(0,[z0,z1,z1230,z3,z5,z6]),(0,[z80,z0,z2,z5,z6,z25])],[(0,[z0,z1,z34,z3,z280,z6]),(0,[z0,z1,z2,z6,z305,z25])],[],[(0,[z184,z0,z1,z296,z5,z6])],[(0,[z48,z7,z1,z63,z5,z6]),(0,[z210,z1,z2,z41,z14,z6])],[(0,[z42,z1,z8,z3,z5,z6]),(0,[z210,z1,z2,z3,z33,z14]),(0,[z105,z1,z3,z26,z419,z6]),(0,[z0,z1,z2,z5,z653,z25]),(0,[z144,z0,z1,z2,z29,z25]),(0,[z1138,z404,z1,z3,z5,z6])],[(0,[z239,z228,z1,z3,z5,z68]),(0,[z0,z1,z3,z5,z1231,z6]),(0,[z0,z1,z2,z5,z302,z25])],[(0,[z0,z2,z3,z20,z186,z6]),(0,[z0,z1,z3,z14,z343,z6]),(0,[z0,z557,z35,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z220]),(0,[z0,z1,z2,z41,z5,z695]),(0,[z0,z1,z3,z5,z165,z888]),(0,[z0,z1,z2,z29,z12,z6])],[],[(0,[z0,z1,z3,z26,z343,z6])],[(0,[z0,z1,z2,z394,z5,z87]),(0,[z47,z389,z1,z2,z5,z6]),(0,[z0,z1,z551,z3,z27,z6]),(0,[z118,z1,z2,z3,z5,z49]),(0,[z0,z1,z83,z3,z5,z6]),(1,[z0,z2,z827,z5,z6]),(0,[z144,z0,z150,z2,z3,z260])],[(0,[z0,z1,z2,z3,z5,z1232]),(0,[z0,z1,z3,z5,z1233,z6])]],
   [[(0,[z42,z118,z1,z3,z5,z49]),(0,[z0,z116,z2,z827,z5,z6]),(0,[z0,z213,z2,z505,z5,z6])],[(1,[z724,z2,z3,z5,z6]),(0,[z101,z126,z59,z2,z5,z6]),(0,[z42,z430,z1,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z1234])],[(0,[z0,z2,z3,z5,z270,z231]),(0,[z0,z1,z2,z5,z620,z25]),(0,[z0,z1,z2,z5,z276,z25])],[(0,[z0,z349,z2,z3,z5,z6])],[(0,[z0,z1,z3,z5,z756,z6]),(0,[z0,z1,z2,z3,z5,z1235]),(0,[z227,z460,z0,z1,z2,z5]),(0,[z51,z0,z1,z505,z5,z43]),(0,[z144,z0,z1,z2,z5,z25]),(0,[z0,z1,z2,z41,z305,z25])],[(0,[z484,z0,z214,z3,z5,z6]),(0,[z676,z7,z1,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z1236]),(0,[z105,z1,z2,z41,z26,z6]),(0,[z0,z1,z2,z997,z6,z25]),(0,[z0,z1,z2,z612,z5,z25])],[(0,[z19,z0,z2,z5,z231,z25]),(0,[z567,z0,z1,z2,z5,z25]),(0,[z0,z1,z5,z6,z25,z750])],[(0,[z42,z0,z315,z3,z5,z6]),(0,[z1237,z0,z1,z2,z3,z5])],[(0,[z0,z1,z1238,z3,z5,z6]),(0,[z0,z1,z849,z3,z5,z6]),(0,[z210,z1,z2,z3,z14,z6]),(0,[z0,z1,z2,z5,z6,z1239]),(0,[z0,z1,z3,z5,z6,z1240])],[(0,[z7,z0,z1,z5,z68,z25]),(0,[z0,z1,z1241,z2,z5,z6]),(0,[z0,z1,z2,z3,z5,z1242]),(0,[z179,z0,z234,z3,z5,z231])],[(0,[z101,z724,z2,z3,z5,z6]),(0,[z42,z0,z1,z5,z6,z420]),(0,[z638,z0,z1,z2,z5,z25]),(0,[z0,z1,z295,z3,z377,z6]),(0,[z0,z1,z2,z5,z1243,z6])],[(0,[z0,z1244,z1,z3,z5,z6]),(0,[z47,z0,z1,z2,z5,z220])],[(0,[z101,z42,z59,z3,z5,z6]),(0,[z7,z0,z1,z41,z5,z60]),(0,[z47,z80,z2,z158,z5,z6]),(0,[z293,z1,z2,z3,z14,z6])],[(0,[z101,z79,z59,z3,z5,z6]),(0,[z144,z7,z0,z1,z5,z25]),(0,[z0,z1,z2,z3,z1245,z6])],[(0,[z201,z0,z78,z5,z6,z25]),(0,[z0,z1,z69,z41,z5,z6]),(0,[z0,z1,z2,z5,z6,z1246]),(0,[z66,z0,z1,z290,z117,z6]),(0,[z0,z1247,z2,z3,z5,z6]),(0,[z0,z1,z2,z41,z5,z573]),(0,[z0,z1,z2,z314,z5,z25])],[(0,[z0,z104,z2,z3,z186,z6]),(0,[z118,z1,z2,z3,z5,z790])]],
   [[(0,[z91,z7,z0,z115,z5,z6])],[(0,[z0,z1,z1248,z3,z5,z6]),(0,[z0,z1,z1249,z3,z5,z6]),(0,[z47,z439,z1,z2,z5,z6]),(0,[z0,z1,z1250,z2,z5,z6]),(0,[z0,z1,z3,z5,z6,z1251]),(0,[z0,z1,z2,z1252,z5,z6]),(0,[z1253,z1,z2,z3,z5,z6]),(0,[z0,z1,z883,z3,z5,z6])],[(0,[z79,z0,z1,z3,z5,z6]),(0,[z0,z1,z1254,z3,z5,z6]),(0,[z0,z1,z2,z5,z458,z25])],[(0,[z42,z1,z8,z3,z280,z6]),(0,[z0,z1,z2,z5,z187,z33]),(0,[z0,z1,z2,z5,z6,z420]),(0,[z31,z0,z1,z2,z29,z6])],[(0,[z0,z1,z2,z5,z50,z25]),(0,[z0,z212,z35,z41,z5,z6]),(0,[z0,z1,z2,z1255,z5,z6])],[(0,[z0,z1,z3,z5,z6,z1256]),(0,[z0,z1,z2,z3,z5,z1257]),(0,[z0,z1,z2,z1258,z5,z6]),(0,[z0,z1,z2,z1259,z5,z6]),(0,[z0,z1,z2,z41,z5,z590]),(0,[z0,z1260,z2,z3,z5,z6])],[(0,[z7,z0,z1,z5,z231,z25])],[(0,[z0,z1,z2,z1261,z5,z6]),(0,[z0,z1,z1262,z3,z5,z6]),(0,[z1263,z0,z1,z2,z5,z6])],[(0,[z0,z1,z2,z186,z6,z25]),(0,[z0,z1,z3,z5,z1264,z6]),(0,[z0,z1265,z2,z3,z5,z6]),(0,[z144,z31,z0,z1,z2,z25])],[(0,[z42,z0,z1,z41,z198,z6]),(0,[z1,z2,z5,z49,z68,z25]),(0,[z0,z1,z2,z5,z494,z25]),(0,[z31,z0,z1,z2,z189,z25]),(0,[z0,z1,z41,z1266,z5,z6])],[(0,[z7,z0,z1,z5,z6,z946])],[],[(0,[z0,z1,z2,z1267,z5,z6]),(0,[z42,z0,z1,z41,z5,z25]),(0,[z0,z1,z3,z1266,z5,z6]),(0,[z0,z1,z3,z5,z1268,z6])],[(0,[z42,z0,z1,z5,z6,z715]),(0,[z0,z1,z2,z3,z5,z1269]),(0,[z0,z110,z2,z41,z5,z6])],[(0,[z42,z660,z1,z3,z5,z6]),(0,[z1270,z0,z1,z3,z5,z6]),(0,[z0,z1,z69,z3,z5,z6]),(0,[z0,z1,z2,z5,z351,z25]),(0,[z0,z315,z2,z265,z5,z6])],[(0,[z7,z0,z1,z3,z5,z6]),(0,[z0,z1,z2,z5,z6,z1271]),(0,[z0,z1,z2,z5,z278,z25]),(0,[z0,z1,z2,z3,z5,z1272]),(1,[z0,z1,z783,z5,z6])]]]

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
theorem pb0 : chunkB SB 1 ((bkA.flatten.flatten.drop 0).take 500) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb1 : chunkB SB 1 ((bkA.flatten.flatten.drop 500).take 505) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb2 : chunkB SB 1 ((bkA.flatten.flatten.drop 1005).take 399) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pbend : ((bkA.flatten.flatten.drop 1404)).isEmpty = true := by
  decide +kernel

theorem windowsB : windowsG (chunkB SB 1) bkA.flatten.flatten 0 [500, 505, 399] = true :=
  windowsG_cons pb0 (windowsG_cons pb1 (windowsG_cons pb2 (windowsG_nil pbend)))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc0 : chunkOK 5 ((bkB.flatten.drop 0).take 146).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc1 : chunkOK 5 ((bkB.flatten.drop 146).take 137).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc2 : chunkOK 5 ((bkB.flatten.drop 283).take 146).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc3 : chunkOK 5 ((bkB.flatten.drop 429).take 83).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pcend : ((bkB.flatten.drop 512)).isEmpty = true := by
  decide +kernel

theorem windowsC : windowsF 5 bkB.flatten 0 [146, 137, 146, 83] = true :=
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

end PEqualNP.Outside.L_meta_88543

theorem PEqualNP.Outside.L_meta_88543 :
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4008372960 * 2 ^ 32 + 4006142144) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4008372960 * 2 ^ 32 + 4006142144) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_88543.solve