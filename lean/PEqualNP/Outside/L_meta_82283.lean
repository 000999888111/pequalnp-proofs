import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_82283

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
  Nat.testBit (3936922280 * 2 ^ 32 + 3901227008) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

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
  [(0x4000066aad6e0edb#64 ++ 0xdffc3ffffffe1fff#64 : BitVec 128),
   (0x2a05d1166316e16d#64 ++ 0xeab7d11e631fe1ff#64 : BitVec 128),
   (0x1942e1a783a37638#64 ++ 0x735fe1e783e3fe38#64 : BitVec 128),
   (0x07277a07f403bbc0#64 ++ 0x7c6ffe07fc03ffc0#64 : BitVec 128),
   (0x00efbff80001ddb6#64 ++ 0xff8ffff80003ffff#64 : BitVec 128),
   (0x001bfddd5ad80000#64 ++ 0x7ff7fffffffc0000#64 : BitVec 128)]

def witness : Circuit :=
  ⟨[⟨.and, [0, 1]⟩, ⟨.and, [0, 5]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [0, 10]⟩, ⟨.or, [11, 1]⟩, ⟨.and, [9, 4]⟩, ⟨.or, [7, 13]⟩, ⟨.and, [12, 14]⟩], 15⟩

def mkw (a b : BitVec 64) : W := a ++ b

def z0 : W := mkw 0x001bfddd5ad80000 0x7ff7fffffffc0000

def z1 : W := mkw 0x00efbff80001ddb6 0xff8ffff80003ffff

def z2 : W := mkw 0x07277a07f403bbc0 0x7c6ffe07fc03ffc0

def z3 : W := mkw 0x1942e1a783a37638 0x735fe1e783e3fe38

def z4 : W := mkw 0x2a05d1166316e16d 0xeab7d11e631fe1ff

def z5 : W := mkw 0x4000066aad6e0edb 0xdffc3ffffffe1fff

def z6 : W := mkw 0x40037e6ffd6e0edb 0xfffffffffffe1fff

def z7 : W := mkw 0x001bf99552900000 0x2003c00000000000

def z8 : W := mkw 0x40000222a5260edb 0x8008000000021fff

def z9 : W := mkw 0x0000022000000c92 0x8008000000021fff

def z10 : W := mkw 0x000bfddc42100000 0x7fb7fffe631c0000

def z11 : W := mkw 0x00e402200001ddb6 0x800800000003ffff

def z12 : W := mkw 0x0000044808480000 0x5ff43ffffffc0000

def z13 : W := mkw 0x00efbff80849ddb6 0xffffffffffffffff

def z14 : W := mkw 0x00251a0000008980 0x0c001e00000001c0

def z15 : W := mkw 0x0102600500013000 0x2003c0000001e000

def z16 : W := mkw 0x400006688d6c0e9b 0x97d82ff99ffc1e3f

def z17 : W := mkw 0x072778055001b100 0x2003c0000001e000

def z18 : W := mkw 0x47277e6ffd6fbfdb 0xffffffffffffffff

def z19 : W := mkw 0x00191c5858580000 0x0ca01e187c1c0000

def z20 : W := mkw 0x0102600780033200 0x704fe0078003fe00

def z21 : W := mkw 0x4000046aad6e065b 0x83f001fffffc003f

def z22 : W := mkw 0x05273a0194019b80 0x7c4ffe019c03ffc0

def z23 : W := mkw 0x01efffff8003ffb6 0xffcfffff8003ffff

def z24 : W := mkw 0x2a05d1166212e164 0x6827d0066003e1c0

def z25 : W := mkw 0x0042a7e800015cb2 0xff8ffff80003ffff

def z26 : W := mkw 0x1f42e1a7f7a37678 0x737fe1e7ffe3fe38

def z27 : W := mkw 0x401bfddffffe0249 0x7ff7fffffffc0000

def z28 : W := mkw 0x07277807d003b300 0x704fe0078003fe00

def z29 : W := mkw 0x0000066800000c92 0xdf8c3ff800021fff

def z30 : W := mkw 0x00c887f800004cb6 0xdf8c3ff800021fff

def z31 : W := mkw 0x07262a03b403bbc0 0x14482e019c03ffc0

def z32 : W := mkw 0x1940c1a783a26638 0x035001e783e00038

def z33 : W := mkw 0x2f27fb17f717fbed 0xfeffff1fff1fffff

def z34 : W := mkw 0x0003f91552100000 0x7ef7ff1fff1c0000

def z35 : W := mkw 0x4000046a296e045b 0xcbb411fe63fe01ff

def z36 : W := mkw 0x073ffddd5ad9b100 0x7ff7fffffffde000

def z37 : W := mkw 0x1902e18783a22208 0x7357e1e783e00000

def z38 : W := mkw 0x2a1ffddf7bdee16d 0xfff7ffffffffe1ff

def z39 : W := mkw 0x001a2cc918c80000 0x15402ee19ce00000

def z40 : W := mkw 0x2a0400022106e16d 0x800000000003e1ff

def z41 : W := mkw 0x020550066002a140 0x6827d0066003e1c0

def z42 : W := mkw 0x005bfdfd5ad95430 0x7ffffffffffffe38

def z43 : W := mkw 0x1f277a07f7a3bbc8 0x7c7ffe07ffe3ffc0

def z44 : W := mkw 0x2205101060148145 0x88a01018601c01c7

def z45 : W := mkw 0x3b47f1b7e3b7f77d 0xfbfff1ffe3ffffff

def z46 : W := mkw 0x07240202a403bbc0 0x000800000003ffc0

def z47 : W := mkw 0x073fffdffedbbbc0 0x7fffffffffffffc0

def z48 : W := mkw 0x0002e18502800000 0x7357e1e783e00000

def z49 : W := mkw 0x0042a1a000015430 0x730fe1e00003fe38

def z50 : W := mkw 0x000591100000c124 0xea87d1180003e1ff

def z51 : W := mkw 0x00273a02a4039bc0 0x7c6ffe07fc03ffc0

def z52 : W := mkw 0x40efbffaad6fdfff 0xffffffffffffffff

def z53 : W := mkw 0x0005d1144210c124 0xeab7d11e631fe1ff

def z54 : W := mkw 0x00fffffd5ad9ddb6 0xffffffffffffffff

def z55 : W := mkw 0x001885d80ad80000 0x039001f803fc0000

def z56 : W := mkw 0x00273a0000019980 0x7c0ffe000003ffc0

def z57 : W := mkw 0x1140002080211610 0x0008000000001e00

def z58 : W := mkw 0x0625180050008100 0x0000000000000000

def z59 : W := mkw 0x220550166016a145 0xe8a7d01e601fe1c7

def z60 : W := mkw 0x2a1ffddd5ad8e124 0x7ff7fffffffde000

def z61 : W := mkw 0x07251a02f403bbc0 0x0c281e007c03ffc0

def z62 : W := mkw 0x0000000000000000 0x535421e783e00000

def z63 : W := mkw 0x00000202a4020ac0 0x5c6c3e07fc021fc0

def z64 : W := mkw 0x00efb9900001d124 0xea87d1180003e1ff

def z65 : W := mkw 0x1940000000017020 0x000000000001e000

def z66 : W := mkw 0x184081a003a04438 0x031001e003e00038

def z67 : W := mkw 0x40000000096c0009 0x0010000003fc0000

def z68 : W := mkw 0x07004007f4022240 0x00600007fc000000

def z69 : W := mkw 0x19efffff83a3ffbe 0xffdfffff83e3ffff

def z70 : W := mkw 0x18efbff803a1ddbe 0xff9ffff803e3ffff

def z71 : W := mkw 0x47240222a527bfdb 0x800800000003ffff

def z72 : W := mkw 0x4000064a2d4e08cb 0xceb41f1e7f1e01ff

def z73 : W := mkw 0x0000002281220618 0x535c21e783e21e38

def z74 : W := mkw 0x400006482c4c08c3 0x8ca01e187c1c01c7

def z75 : W := mkw 0x0003780550000000 0x7c67fe07fc000000

def z76 : W := mkw 0x0800000201026028 0x000000000003e038

def z77 : W := mkw 0x2a05d1144210e124 0x2003c0000001e000

def z78 : W := mkw 0x0000000000000000 0x0000000000000000

def z79 : W := mkw 0x1900400783a22208 0x0050000783e00000

def z80 : W := mkw 0x05222a0194011a80 0x14482e019c001e00

def z81 : W := mkw 0x280081100314402d 0x82900118031c003f

def z82 : W := mkw 0x001040055ad80000 0x00700007fffc0000

def z83 : W := mkw 0x2a01d11663162049 0x6ab7d11e631c0000

def z84 : W := mkw 0x0002208100800000 0x114020e180e00000

def z85 : W := mkw 0x004220a000011410 0x110820e000001e00

def z86 : W := mkw 0x06251a00740089c0 0x0c201e007c0001c0

def z87 : W := mkw 0x1f67fba7f7a3fff8 0x7f7fffe7ffe3fff8

def z88 : W := mkw 0x6a1ffffffffeefff 0xffffffffffffffff

def z89 : W := mkw 0x001bffdffeda0ac0 0x7ffffffffffe1fc0

def z90 : W := mkw 0x0001d11442100000 0x6ab7d11e631c0000

def z91 : W := mkw 0x07277e4ffc4bbbc0 0x7fffffffffffffc0

def z92 : W := mkw 0x401bfffffffe0edb 0xfffffffffffe1fff

def z93 : W := mkw 0x400000002c4c0041 0x002000007c1c0000

def z94 : W := mkw 0x40000668ac6c0ed3 0x9de83ef9fcfc1fc7

def z95 : W := mkw 0x1942e1a7a3a77679 0xfbfff1ffe3ffffff

def z96 : W := mkw 0x0010000058580000 0x002000007c1c0000

def z97 : W := mkw 0x00efbdd80001d124 0x7f87fff80001e000

def z98 : W := mkw 0x00bd1e5858588986 0x8ca01e187c1c01c7

def z99 : W := mkw 0x0010400552900000 0x0000000000000000

def z100 : W := mkw 0x004bbdf800015430 0x7f8ffff80003fe38

def z101 : W := mkw 0x0000044808480000 0x039001f803fc0000

def z102 : W := mkw 0x2a27fb166317f9ed 0xfebfff1e631fffff

def z103 : W := mkw 0x40c887faad6e4eff 0xdffc3ffffffe1fff

def z104 : W := mkw 0x00273e6800019d92 0xff8ffff80003ffff

def z105 : W := mkw 0x1942e18502817020 0x2003c0000001e000

def z106 : W := mkw 0x000a2cc800000000 0x15002ee000000000

def z107 : W := mkw 0x2f3fffdfffdffbed 0xffffffffffffffff

def z108 : W := mkw 0x0727fb87f683bbc0 0x7f7fffe7ffe3ffc0

def z109 : W := mkw 0x073f7e5ffc5bbbc0 0x7ceffe1ffc1fffc0

def z110 : W := mkw 0x1943f1b7c3b37638 0x7bfff1ffe3fffe38

def z111 : W := mkw 0x40000002ad6e0249 0x00700007fffc0000

def z112 : W := mkw 0x2a00400663162049 0x00300006631c0000

def z113 : W := mkw 0x2aeffffe6317fdff 0xffbffffe631fffff

def z114 : W := mkw 0x1942e1a582a17630 0x314be0e180e1fe00

def z115 : W := mkw 0x114220a381a31618 0x535c21e783e21e38

def z116 : W := mkw 0x000400000000c124 0x800000000003e1ff

def z117 : W := mkw 0x00c885f800004436 0x838001f80000003f

def z118 : W := mkw 0x4042a7eaad6f5efb 0xffffffffffffffff

def z119 : W := mkw 0x001bbdd858580000 0x7fa7fff87c1c0000

def z120 : W := mkw 0x001a6ccd5ad80000 0x15702ee7fffc0000

def z121 : W := mkw 0x00ea2ee800011c92 0x15082ee000001e00

def z122 : W := mkw 0x0000002281220618 0x0008000000021e38

def z123 : W := mkw 0x001bfddd52900000 0x7f87fff800000000

def z124 : W := mkw 0x00eaaff800015cb6 0x97882ff800001e3f

def z125 : W := mkw 0x40000468096c041b 0x839001f803fc003f

def z126 : W := mkw 0x073ffb97f693bbc0 0x7c6ffe07fc03ffc0

def z127 : W := mkw 0x0000c10402000000 0x6217c10603000000

def z128 : W := mkw 0x0000002001200418 0x031001e003e00038

def z129 : W := mkw 0x114260a780a33610 0x714fe0e780e3fe00

def z130 : W := mkw 0x00fa2ee918c91c92 0x15482ee19ce01e00

def z131 : W := mkw 0x0002280110000000 0x14402e019c000000

def z132 : W := mkw 0x4000066aad6e0edb 0x839801f803fe1fff

def z133 : W := mkw 0x07104007feda2240 0x00700007fffc0000

def z134 : W := mkw 0x1842e1a503a04438 0x7357e1e783e00038

def z135 : W := mkw 0x2a1ff9955290e124 0x2003c0000001e000

def z136 : W := mkw 0x40191e587c5c08c3 0x8ca01e187c1c01c7

def z137 : W := mkw 0x00efb9900001d124 0x2003c0000001e000

def z138 : W := mkw 0x00ef3ef800019d96 0x9d883ef800001fc7

def z139 : W := mkw 0x40000200240408c3 0x80000000000001c7

def z140 : W := mkw 0x2a05d1144210e124 0x6ab7d11e631de000

def z141 : W := mkw 0x001b7c5d58580000 0x7ce7fe1ffc1c0000

def z142 : W := mkw 0x401bffdd7edc08c3 0xfff7fffffffc01c7

def z143 : W := mkw 0x001bf99552900000 0x6ab7d11e631c0000

def z144 : W := mkw 0x3b42e1a7e3b77679 0x737fe1e7e3fffe38

def z145 : W := mkw 0x59004007afee2249 0x00700007fffc0000

def z146 : W := mkw 0x5942e7efafef7efb 0xffffffffffffffff

def z147 : W := mkw 0x680085780b7c443f 0x839001f803fc003f

def z148 : W := mkw 0x6a05d336e736efff 0xeabfd11e631fffff

def z149 : W := mkw 0x1feffffff7a3fffe 0xffffffffffe3ffff

def z150 : W := mkw 0x5f67ffefffeffffb 0xffffffffffffffff

def z151 : W := mkw 0x000bbdd800000000 0x7f87fff800000000

def z152 : W := mkw 0x0003380000000000 0x7c07fe0000000000

def z153 : W := mkw 0x00ad1e5800008986 0x8c801e18000001c7

def z154 : W := mkw 0x020778077002a140 0x7c67fe07fc03e1c0

def z155 : W := mkw 0x00ad181000008104 0x0000000000000000

def z156 : W := mkw 0x114220a180a11610 0x114820e180e01e00

def z157 : W := mkw 0x00ee2ee80001ddb6 0x95082ee00003ffff

def z158 : W := mkw 0x195aedef9beb7638 0x775fefe79fe3fe38

def z159 : W := mkw 0x001378055ad80000 0x7c77fe07fffc0000

def z160 : W := mkw 0x6a05d116ef7ee36d 0xeaf7d11fffffe1ff

def z161 : W := mkw 0x2a15d1177bdee16d 0xeaf7d11fffffe1ff

def z162 : W := mkw 0x020400022002a140 0x000000000003e1c0

def z163 : W := mkw 0x0019181050100000 0x0000000000000000

def z164 : W := mkw 0x4000064aac4e0ac3 0xdcec3e1ffc1e1fc7

def z165 : W := mkw 0x0000000221060049 0xcab4111e631e01ff

def z166 : W := mkw 0x7b47f7ffefffffff 0xffffffffffffffff

def z167 : W := mkw 0x0000044808480000 0x0ca01e187c1c0000

def z168 : W := mkw 0x4000044aad6e0249 0x5ff43ffffffc0000

def z169 : W := mkw 0x1d62eba797a37eb8 0x775fefe79fe3fe38

def z170 : W := mkw 0x115bfdfddaf91610 0x7ffffffffffc1e00

def z171 : W := mkw 0x0100400780022200 0x0040000780000000

def z172 : W := mkw 0x2f277a07f717bbc9 0x7c7ffe07ff1fffc0

def z173 : W := mkw 0x40000222ad6e0edb 0x80780007fffe1fff

def z174 : W := mkw 0x2205d11462148145 0xeab7d11e631c01c7

def z175 : W := mkw 0x584085e80bec443b 0x839001f803fc003f

def z176 : W := mkw 0x0000066808480c92 0xdffc3ffffffe1fff

def z177 : W := mkw 0x28efbff80315ddbf 0xff9ffff8031fffff

def z178 : W := mkw 0x1940002281237638 0x000800000003fe38

def z179 : W := mkw 0x0000000000000000 0x4ab4111e631c0000

def z180 : W := mkw 0x06efbff87401ddf6 0xffaffff87c03ffff

def z181 : W := mkw 0x081bfddf5bda6028 0x7ff7ffffffffe038

def z182 : W := mkw 0x0000000201020008 0x4214010603020038

def z183 : W := mkw 0x4000022084200e92 0x0008000000001e00

def z184 : W := mkw 0x400006688c680e92 0x15482ee19ce01e00

def z185 : W := mkw 0x3b46e1a7a3a7f77d 0xf35fe1e783e3ffff

def z186 : W := mkw 0x07effffff403fff6 0xffeffffffc03ffff

def z187 : W := mkw 0x6a00466eef7e2edb 0xdffc3ffffffe1fff

def z188 : W := mkw 0x00efbffa2107ddff 0xffbffffe631fffff

def z189 : W := mkw 0x00e73a200001ddb6 0xfc0ffe000003ffff

def z190 : W := mkw 0x2ae402222107fdff 0x800800000003ffff

def z191 : W := mkw 0x00199dd85ad80000 0x0fb01ff87ffc0000

def z192 : W := mkw 0x384081b003b4443d 0x839001f803fc003f

def z193 : W := mkw 0x27277a17f417bbc5 0xfceffe1ffc1fffc7

def z194 : W := mkw 0x1842a1a003a15438 0x731fe1e003e3fe38

def z195 : W := mkw 0x0000066a81220e9a 0xdfdc3fff83e21fff

def z196 : W := mkw 0x020550066106a149 0xeab7d11e631fe1ff

def z197 : W := mkw 0x40000002a5260249 0x0000000000000000

def z198 : W := mkw 0x0027bb100001d9a4 0xfe8fff180003ffff

def z199 : W := mkw 0x620516586c5c89c7 0x8ca01e187c1c01c7

def z200 : W := mkw 0x6a05d77eef7eefff 0xffffffffffffffff

def z201 : W := mkw 0x2a0591122106e16d 0xea87d1180003e1ff

def z202 : W := mkw 0x00e593300001ddb6 0xea8fd1180003ffff

def z203 : W := mkw 0x00efbbb00001ddb6 0xa00bc0000003ffff

def z204 : W := mkw 0x0000002000000410 0x530c21e000021e38

def z205 : W := mkw 0x40e40222a527dfff 0x800800000003ffff

def z206 : W := mkw 0x0522280110011000 0x0000000000000000

def z207 : W := mkw 0x47004007fd6e2249 0x00700007fffc0000

def z208 : W := mkw 0x001aedcd1ac80000 0x7757efe79fe00000

def z209 : W := mkw 0x0000000221060049 0x80000000000201ff

def z210 : W := mkw 0x00191c5858580000 0x5ff43ffffffc0000

def z211 : W := mkw 0x0000064800000882 0x8c801e18000001c7

def z212 : W := mkw 0x02277a066003b9c0 0x7c2ffe066003ffc0

def z213 : W := mkw 0x1b47f1a7e3a3f778 0x7b7ff1e7e3e3fff8

def z214 : W := mkw 0x00ffbff85859ddb6 0xffaffff87c1fffff

def z215 : W := mkw 0x004081a000004430 0x030001e000000038

def z216 : W := mkw 0x000597780000cdb6 0xff8ffff80003ffff

def z217 : W := mkw 0x00d885f80ad84436 0x839001f803fc003f

def z218 : W := mkw 0x06273a00740199c0 0x7c2ffe007c03ffc0

def z219 : W := mkw 0x0000044a294e0049 0xdff43ffffffe01ff

def z220 : W := mkw 0x001bfffd5ad80c92 0xfffffffffffe1fff

def z221 : W := mkw 0x05226a0794033a80 0x744fee079c03fe00

def z222 : W := mkw 0x00c8819000004024 0x0000000000000000

def z223 : W := mkw 0x0102602781233618 0x735fe1e783e3fe38

def z224 : W := mkw 0x1f67fb87f683fbe0 0x7c6ffe07fc03ffc0

def z225 : W := mkw 0x3f67fbb7f7b7fffd 0xffffffffffffffff

def z226 : W := mkw 0x1942e7ef83a37eba 0xffdfffff83e3ffff

def z227 : W := mkw 0x15622aa194a11e90 0x15482ee19ce01e00

def z228 : W := mkw 0x6a05d57e6b7ee57f 0xebb7d1fe63ffe1ff

def z229 : W := mkw 0x072fffdff403bbc0 0x7feffffffc03ffc0

def z230 : W := mkw 0x0000400550000000 0x00600007fc000000

def z231 : W := mkw 0x0727fb17f403fbe4 0xfeefff1ffc03ffff

def z232 : W := mkw 0x2f05d117f716e36d 0xeaf7d11fff1fe1ff

def z233 : W := mkw 0x40ea2ee88c691e92 0x15482ee19ce01e00

def z234 : W := mkw 0x04200a0014000880 0x04000e001c000000

def z235 : W := mkw 0x00ad9f580000c9a6 0xee87df180003e1ff

def z236 : W := mkw 0x1800000003a00008 0x0010000003e00000

def z237 : W := mkw 0x3b05d117e3b6e36d 0xeaf7d11fe3ffe1ff

def z238 : W := mkw 0x46251e487c4c89c3 0x8ca01e187c1c01c7

def z239 : W := mkw 0x4000066a8d6a0e9a 0x575c2fe79fe21e38

def z240 : W := mkw 0x001a2cc918c80000 0x5ff43ffffffc0000

def z241 : W := mkw 0x0767fba7f403fff0 0x7f6fffe7fc03fff8

def z242 : W := mkw 0x0102200180011200 0x1048200180001e00

def z243 : W := mkw 0x0001500440000000 0x6827d00660000000

def z244 : W := mkw 0x1902600783a33208 0x705fe00783e3fe00

def z245 : W := mkw 0x401bfdfd5bfc041b 0xfff7fffffffc003f

def z246 : W := mkw 0x000bbff800000c92 0xff8ffff800021fff

def z247 : W := mkw 0x2a0591106314c16d 0x8ab01118631c01ff

def z248 : W := mkw 0x07026007f4033240 0x706fe007fc03fe00

def z249 : W := mkw 0x2a00400663162049 0xcab4111e631e01ff

def z250 : W := mkw 0x053bffddded91a80 0x7ffffffffffc1e00

def z251 : W := mkw 0x2a05d1144314e12d 0xa293c118031de03f

def z252 : W := mkw 0x00ffbff80ad9ddb6 0xff9ffff803ffffff

def z253 : W := mkw 0x595bffffffff7efb 0xffffffffffffffff

def z254 : W := mkw 0x3942e1b783b7763d 0xf3dfe1ff83fffe3f

def z255 : W := mkw 0x400000200124041b 0x800000000000003f

def z256 : W := mkw 0x0042a1a281235638 0x735fe1e783e3fe38

def z257 : W := mkw 0x00000202a5060ac9 0xdefc3f1fff1e1fff

def z258 : W := mkw 0x2a00400442102000 0x0000000000000000

def z259 : W := mkw 0x2f004007f7162249 0x00700007ff1c0000

def z260 : W := mkw 0x00effffc4211ddb6 0xffbffffe631fffff

def z261 : W := mkw 0x0027380000019100 0x2003c0000001e000

def z262 : W := mkw 0x07255a07f402abc0 0x0c601e07fc0001c0

def z263 : W := mkw 0x40ad1e7aad6e8fdf 0xdffc3ffffffe1fff

def z264 : W := mkw 0x1942e18783a37228 0x2053c00783e1e000

def z265 : W := mkw 0x2a0481122316e16d 0x82900118031fe1ff

def z266 : W := mkw 0x185885f80bf84438 0x039001f803fc0038

def z267 : W := mkw 0x0600000074000040 0x002000007c000000

def z268 : W := mkw 0x2aaddf5e6316e9ef 0xeeb7df1e631fe1ff

def z269 : W := mkw 0x02055206e402abc0 0x7c6ffe07fc03ffc0

def z270 : W := mkw 0x00ffbff918c9ddb6 0xffcffff99ce3ffff

def z271 : W := mkw 0x40273e6aad6f9fdb 0xffffffffffffffff

def z272 : W := mkw 0x071bfddffeda2240 0x7ff7fffffffc0000

def z273 : W := mkw 0x00caa5f800015436 0xf38fe1f80003fe3f

def z274 : W := mkw 0x40efbff82c4dddf7 0xffaffff87c1fffff

def z275 : W := mkw 0x00ea2ee800011c92 0xdf8c3ff800021fff

def z276 : W := mkw 0x000bbdd808480000 0x7ff7fffffffc0000

def z277 : W := mkw 0x0088045800000006 0x8080001800000007

def z278 : W := mkw 0x40000668096c0c9b 0xdf9c3ff803fe1fff

def z279 : W := mkw 0x280000000104402d 0x800000000000003f

def z280 : W := mkw 0x0000044808480000 0x15402ee19ce00000

def z281 : W := mkw 0x2a00c10663166069 0x6237c106631fe038

def z282 : W := mkw 0x2a1bfddf7bde2049 0x7ff7fffffffc0000

def z283 : W := mkw 0x4000066aac6a0ed2 0x5d6c3ee7fce21fc0

def z284 : W := mkw 0x473fffffffffbfdb 0xffffffffffffffff

def z285 : W := mkw 0x1f677a27f523fff8 0x7c6ffe07fc03fff8

def z286 : W := mkw 0x003fffdd5ad99980 0x7fffffffffffffc0

def z287 : W := mkw 0x4102666fad6f3edb 0xffffffffffffffff

def z288 : W := mkw 0x0800c10603026028 0x6217c1060303e038

def z289 : W := mkw 0x07af7e5ff403bbc6 0xfceffe1ffc03ffc7

def z290 : W := mkw 0x400006682c4c0cd3 0xdfac3ff87c1e1fff

def z291 : W := mkw 0x1f67f9855281f120 0x2003c0000001e000

def z292 : W := mkw 0x07efbffaa403fff6 0xff8ffff80003ffff

def z293 : W := mkw 0x0000000008480000 0x00700007fffc0000

def z294 : W := mkw 0x000591122106c16d 0xeab7d11e631fe1ff

def z295 : W := mkw 0x4000046a896e061b 0xd3dc21ff83fe1e3f

def z296 : W := mkw 0x1967fba783a3ffb8 0x7f5fffe783e3fff8

def z297 : W := mkw 0x280591100314c12d 0xea97d118031fe1ff

def z298 : W := mkw 0x19eff9b783a3f73c 0x735fe1e783e3fe38

def z299 : W := mkw 0x07e77a27f403fff6 0xfc6ffe07fc03ffff

def z300 : W := mkw 0x2a1ddd5e7b5ee16d 0xeeb7df1e7f1fe1ff

def z301 : W := mkw 0x07ef7eeff403bfd2 0x7d6ffee7fc03ffc0

def z302 : W := mkw 0x0010444d5ad80000 0x5ff43ffffffc0000

def z303 : W := mkw 0x195bf9b7d3b37638 0x735fe1e783e3fe38

def z304 : W := mkw 0x001bf99552900000 0x7c67fe07fc000000

def z305 : W := mkw 0x073f7ecffccbbbc0 0x7d6ffee7fce3ffc0

def z306 : W := mkw 0x2200000060140041 0x00200000601c0000

def z307 : W := mkw 0x3b440022a127f77d 0x800800000003ffff

def z308 : W := mkw 0x2a07f9177316e16d 0xfef7ff1fff1fe1ff

def z309 : W := mkw 0x0000400600022000 0x6007c0060003e000

def z310 : W := mkw 0x59400222a5277efb 0x800800000003ffff

def z311 : W := mkw 0x1900000281222208 0x0000000000000000

def z312 : W := mkw 0x0801d11643126028 0x6ab7d11e631fe038

def z313 : W := mkw 0x072778055001b100 0x7c67fe07fc01e000

def z314 : W := mkw 0x5942e3a7a7a77efb 0xf35fe1e783e3ffff

def z315 : W := mkw 0x40ad1e582c4c89c7 0x8ca01e187c1c01c7

def z316 : W := mkw 0x5942e1a7afef7679 0x737fe1e7fffffe38

def z317 : W := mkw 0x001b7ccd58c80000 0x7d67fee7fce00000

def z318 : W := mkw 0x001ffddd5ad8c124 0xfff7ffffffffe1ff

def z319 : W := mkw 0x0002e5cd0ac80000 0x7ff7fffffffc0000

def z320 : W := mkw 0x194081a283a37638 0x031801e003e3fe38

def z321 : W := mkw 0x002fbfd800019980 0x7f8ffff80003ffc0

def z322 : W := mkw 0x40000222a5260edb 0xcabc111e631e1fff

def z323 : W := mkw 0x4001d77eef7e0edb 0xfffffffffffe1fff

def z324 : W := mkw 0x0001d11663160049 0xeab7d11e631e01ff

def z325 : W := mkw 0x1940002281237638 0x535c21e783e3fe38

def z326 : W := mkw 0x1942e1a503a17438 0x2313c1e003e1e038

def z327 : W := mkw 0x001bfddd5ad80000 0x2ca3de187c1c0000

def z328 : W := mkw 0x2a0550066316a149 0x6837d006631fe1c0

def z329 : W := mkw 0x4000066aad6e0edb 0x15782ee7fffc1e00

def z330 : W := mkw 0x0800c10623066069 0xeab7d11e631fe1ff

def z331 : W := mkw 0x2f25d316e717fbed 0xeabfd11e631fffff

def z332 : W := mkw 0x2a47f1b66317f57d 0xfbbff1fe631fffff

def z333 : W := mkw 0x1f66e3a7a7a3fff8 0x735fe1e783e3fff8

def z334 : W := mkw 0x00000200240008c0 0x0c201e007c0001c0

def z335 : W := mkw 0x05efbff99401dfb6 0xffcffff99c03ffff

def z336 : W := mkw 0x45222e6bbd6f1edb 0xdffc3ffffffe1fff

def z337 : W := mkw 0x194bfdff83a37638 0x7fdfffff83e3fe38

def z338 : W := mkw 0x0024020000019980 0x000800000003ffc0

def z339 : W := mkw 0x0040002000015430 0x000800000003fe38

def z340 : W := mkw 0x0000000000000000 0x5c643e07fc000000

def z341 : W := mkw 0x0102e18782833200 0x735fe1e783e3fe00

def z342 : W := mkw 0x195bfdffdbfb7638 0x7ffffffffffffe38

def z343 : W := mkw 0x00ebbff800011c92 0x7f8ffff800001e00

def z344 : W := mkw 0x07277e6ff403bfd2 0xffeffffffc03ffff

def z345 : W := mkw 0x281885d80bdc402d 0x839001f803fc003f

def z346 : W := mkw 0x0042a18000015020 0x2003c0000001e000

def z347 : W := mkw 0x1f640222a523fff8 0x000800000003fff8

def z348 : W := mkw 0x07273a01f4019bc0 0x1c683e01fc001fc0

def z349 : W := mkw 0x1f7ffffffffbfff8 0x7ffffffffffffff8

def z350 : W := mkw 0x19efbffa8123ffbe 0xff8ffff80003ffff

def z351 : W := mkw 0x45222e699c691e92 0x15482ee19ce01e00

def z352 : W := mkw 0x195bfddd5ad97020 0x7ff7fffffffde000

def z353 : W := mkw 0x0000046a896a0618 0x5ffc3ffffffe1e38

def z354 : W := mkw 0x07277a07f507bbc9 0xfeffff1fff1fffff

def z355 : W := mkw 0x4800c76eaf6e6efb 0xffffffffffffffff

def z356 : W := mkw 0x00eaafe800015cb2 0x770fefe00003fe38

def z357 : W := mkw 0x1942e18502817020 0x7357e1e783e1e000

def z358 : W := mkw 0x00a80e4800000882 0x04000e0000000000

def z359 : W := mkw 0x0002a18000000000 0x7307e1e000000000

def z360 : W := mkw 0x00ef3ee800019d92 0x7d0ffee00003ffc0

def z361 : W := mkw 0x08effffe0303fdbe 0xff9ffffe0303ffff

def z362 : W := mkw 0x6a040222a526efff 0x800800000003ffff

def z363 : W := mkw 0x073ff9955291b100 0x2003c0000001e000

def z364 : W := mkw 0x0205d1166002e164 0xeaa7d11e6003e1ff

def z365 : W := mkw 0x0012e1855ad80000 0x7377e1e7fffc0000

def z366 : W := mkw 0x00ed1e780001ddb6 0x8c881e180003ffff

def z367 : W := mkw 0x01277a078003bb80 0x7c4ffe078003ffc0

def z368 : W := mkw 0x07277a057401b9c0 0x2c23de007c01e1c0

def z369 : W := mkw 0x2a0510126116e16d 0x88a01018601fe1ff

def z370 : W := mkw 0x47277a27f527bfdb 0xfc6ffe07fc03ffff

def z371 : W := mkw 0x00efbfd80001d9a6 0xac83de180001e1c7

def z372 : W := mkw 0x0001d55c4a580000 0x7ff7fffffffc0000

def z373 : W := mkw 0x22ad1e58601489c7 0x8ca01e18601c01c7

def z374 : W := mkw 0x0000000020040041 0x88a01018601c01c7

def z375 : W := mkw 0x0002600500000000 0x7047e00780000000

def z376 : W := mkw 0x40ea2eeaad6f1edb 0xdffc3ffffffe1fff

def z377 : W := mkw 0x3b47f1954291f124 0x2003c0000001e000

def z378 : W := mkw 0x0800c12683226638 0x735fe1e783e3fe38

def z379 : W := mkw 0x4000066aa5260edb 0xdf8c3ff800021fff

def z380 : W := mkw 0x0000020000000880 0x5c0c3e0000021fc0

def z381 : W := mkw 0x191bfddfdbfa2208 0x7ff7fffffffc0000

def z382 : W := mkw 0x00cd95f80000c536 0xeb87d1f80003e1ff

def z383 : W := mkw 0x001a288110800000 0x0000000000000000

def z384 : W := mkw 0x06255a067402a9c0 0x6c27de067c03e1c0

def z385 : W := mkw 0x06ad1e58740089c6 0x8ca01e187c0001c7

def z386 : W := mkw 0x07effb97f403fbe4 0x7c6ffe07fc03ffc0

def z387 : W := mkw 0x00091c5800000000 0x0c801e1800000000

def z388 : W := mkw 0x03077007e003b340 0x786ff007e003ffc0

def z389 : W := mkw 0x2a00c1166316606d 0x82b0011e631c003f

def z390 : W := mkw 0x00195c5d5ad80000 0x0cf01e1ffffc0000

def z391 : W := mkw 0x001bfdffdbfa0618 0x7ffffffffffe1e38

def z392 : W := mkw 0x0700400550002000 0x0000000000000000

def z393 : W := mkw 0x001bf99552900000 0x7357e1e783e00000

def z394 : W := mkw 0x2a05d1166316e16d 0xa003c0000003e1ff

def z395 : W := mkw 0x0000066aa4020ed2 0xdfec3ffffc021fff

def z396 : W := mkw 0x063fffdd7ed889c0 0x7ff7fffffffc01c0

def z397 : W := mkw 0x07effffd5001fdb6 0xff8ffff80003ffff

def z398 : W := mkw 0x40efbffaa527dfff 0xff8ffff80003ffff

def z399 : W := mkw 0x40000022ad6e0659 0x537c21e7fffe1e38

def z400 : W := mkw 0x6800877aaf7e4eff 0xdffc3ffffffe1fff

def z401 : W := mkw 0x0800c10402006020 0x2003c0000001e000

def z402 : W := mkw 0x000885d800000000 0x038001f800000000

def z403 : W := mkw 0x401885f80bfc041b 0x839001f803fc003f

def z404 : W := mkw 0x2a0400022106e16d 0xcab4111e631fe1ff

def z405 : W := mkw 0x0205100060008140 0x08201000600001c0

def z406 : W := mkw 0x40000222a5260edb 0xdc6c3e07fc021fff

def z407 : W := mkw 0x0018c5dd5ad80000 0x03f001fffffc0000

def z408 : W := mkw 0x00efbff80001ddb6 0x350beee00001fe00

def z409 : W := mkw 0x00ea288000011000 0x0000000000000000

def z410 : W := mkw 0x2a0400000000e124 0x000000000001e000

def z411 : W := mkw 0x22efbff86015ddf7 0xffaffff8601fffff

def z412 : W := mkw 0x0500000194000200 0x004000019c000000

def z413 : W := mkw 0x001bfddd5ad80000 0x2393c1f803fc0000

def z414 : W := mkw 0x401a2eebbdee0edb 0xdffc3ffffffe1fff

def z415 : W := mkw 0x1142e1a582a11610 0x735fe1e783e01e00

def z416 : W := mkw 0x6a004006ef7e2249 0x00700007fffc0000

def z417 : W := mkw 0x195ae5ff8bfb7638 0x73dfe1ff83fffe38

def z418 : W := mkw 0x00037a07f4020ac0 0x7c6ffe07fc021fc0

def z419 : W := mkw 0x07eff9955001f124 0x2003c0000001e000

def z420 : W := mkw 0x220591106014c165 0xeaa7d118601fe1ff

def z421 : W := mkw 0x2f27f9155211f124 0x2003c0000001e000

def z422 : W := mkw 0x2affffff7bdffdff 0xffffffffffffffff

def z423 : W := mkw 0x400006482c4c08c3 0xdff43ffffffc01c7

def z424 : W := mkw 0x4000066aad6e0edb 0x95482ee19ce21fff

def z425 : W := mkw 0x47277e6ffc6bbfd2 0x7d6ffee7fce3ffc0

def z426 : W := mkw 0x40e4066aad6fdfff 0xdffc3fffffffffff

def z427 : W := mkw 0x0800810003004028 0x0210010003000038

def z428 : W := mkw 0x0001911000000000 0x6a87d11800000000

def z429 : W := mkw 0x0802e18703826028 0x7357e1e783e3e038

def z430 : W := mkw 0x401a2ee99ce80e92 0x15482ee19ce01e00

def z431 : W := mkw 0x1940402783a37638 0x0058000783e3fe38

def z432 : W := mkw 0x1942a1a281237638 0x730fe1e00003fe38

def z433 : W := mkw 0x0011d1155ad80000 0x6af7d11ffffc0000

def z434 : W := mkw 0x00ed9ff80000cdb6 0x8f801ff8000001ff

def z435 : W := mkw 0x0902e10783037228 0x725fe1078303fe38

def z436 : W := mkw 0x2a0550166316a14d 0x88b0101e631c01c7

def z437 : W := mkw 0x0000066a21060cdb 0xdfbc3ffe631e1fff

def z438 : W := mkw 0x00efbffa8123dfbe 0xffdfffff83e3ffff

def z439 : W := mkw 0x0002200000011000 0x700fe0000003fe00

def z440 : W := mkw 0x000bfddd02800000 0x7fd7ffff83e00000

def z441 : W := mkw 0x1900c10783a26228 0x6257c10783e3e038

def z442 : W := mkw 0x0000811002100000 0x02900118031c0000

def z443 : W := mkw 0x0a05d1066302e168 0x6a37d1066303e1f8

def z444 : W := mkw 0x1942e18703837028 0x6217c1060303e038

def z445 : W := mkw 0x40000202ad6e0ac9 0x5c7c3e07fffe1fc0

def z446 : W := mkw 0x00fffddd5ad9d124 0x7ff7fffffffde000

def z447 : W := mkw 0x0000020084000a80 0x14482e019c001e00

def z448 : W := mkw 0x0047b1b00001d534 0xfb8ff1f80003ffff

def z449 : W := mkw 0x072400000001b100 0x000000000001e000

def z450 : W := mkw 0x6a05d75e6f5ee9ef 0xeeb7df1e7f1fe1ff

def z451 : W := mkw 0x2a05d1166316e16d 0x2033c006631de000

def z452 : W := mkw 0x514226ebadef1edb 0xdffc3ffffffe1fff

def z453 : W := mkw 0x05237a05d4011a80 0x7c6ffe07fc001e00

def z454 : W := mkw 0x1942e18782837220 0x704fe0078003fe00

def z455 : W := mkw 0x063d1e587c5889c0 0x0ca01e187c1c01c0

def z456 : W := mkw 0x221d1c58785c8145 0x8ca01e187c1c01c7

def z457 : W := mkw 0x47effffffd6fffff 0xffffffffffffffff

def z458 : W := mkw 0x281bfddd5bdc402d 0xfff7fffffffc003f

def z459 : W := mkw 0x0520020084011a80 0x0008000000001e00

def z460 : W := mkw 0x0805d1160302e12c 0xea97d11e0303e1ff

def z461 : W := mkw 0x1947f1b783a3f73c 0xfbdff1ff83e3ffff

def z462 : W := mkw 0x514226e98ce91e92 0x15482ee19ce01e00

def z463 : W := mkw 0x2aeffffc4211fdb6 0xff8ffff80003ffff

def z464 : W := mkw 0x2a1ff9977396e16d 0xeab7d11e631fe1ff

def z465 : W := mkw 0x07037807f4022240 0x7c67fe07fc000000

def z466 : W := mkw 0x0800400603022008 0x0010000603000000

def z467 : W := mkw 0x00e406680001ddb6 0xdf8c3ff80003ffff

def z468 : W := mkw 0x001bbdd918c80000 0x7fc7fff99ce00000

def z469 : W := mkw 0x2a05d1164312e12c 0x6217c1060303e038

def z470 : W := mkw 0x07000002a4022240 0x0000000000000000

def z471 : W := mkw 0x0018045808580000 0x00800018001c0000

def z472 : W := mkw 0x2aeff9944211f124 0x2003c0000001e000

def z473 : W := mkw 0x07e40222a403fff6 0x800800000003ffff

def z474 : W := mkw 0x00fff9955291d124 0x2003c0000001e000

def z475 : W := mkw 0x00222a0000011880 0x14082e0000001e00

def z476 : W := mkw 0x0000000000000000 0xca841118000201ff

def z477 : W := mkw 0x001aadd91ad80000 0x17d02ff99ffc0000

def z478 : W := mkw 0x3befffffe3b7ffff 0xffffffffe3ffffff

def z479 : W := mkw 0x00000222a5220ed8 0x5f7c3fe7ffe21ff8

def z480 : W := mkw 0x001885d80ad80000 0x5ff43ffffffc0000

def z481 : W := mkw 0x11efbff980a1dfb6 0xffcffff980e3ffff

def z482 : W := mkw 0x220510126116814d 0xcab4111e631e01ff

def z483 : W := mkw 0x0001d11442100000 0x2003c00000000000

def z484 : W := mkw 0x00277a0550019980 0x7c6ffe07fc03ffc0

def z485 : W := mkw 0x011bfddfdadb3200 0x7ffffffffffffe00

def z486 : W := mkw 0x001bbdd80ad80000 0x7f97fff803fc0000

def z487 : W := mkw 0x2205101040108104 0x0000000000000000

def z488 : W := mkw 0x00dbfdfd5ad84436 0xfff7fffffffc003f

def z489 : W := mkw 0x00bfffdd5ad88986 0xfff7fffffffc01c7

def z490 : W := mkw 0x01037807d0033200 0x7c6ffe07fc03fe00

def z491 : W := mkw 0x2801d1144314402d 0xeab7d11e631c003f

def z492 : W := mkw 0x4000066aad6e0edb 0x8ca81e187c1e1fff

def z493 : W := mkw 0x584087eaafee4efb 0xdffc3ffffffe1fff

def z494 : W := mkw 0x00effffd0281ddb6 0xffdfffff83e3ffff

def z495 : W := mkw 0x4205566eed6eafdb 0xffffffffffffffff

def z496 : W := mkw 0x01026207a4033ac0 0x7c6ffe07fc03ffc0

def z497 : W := mkw 0x00e6a3a00001ddb6 0xf30fe1e00003ffff

def z498 : W := mkw 0x2a0550066106e16d 0xe827d0066003e1ff

def z499 : W := mkw 0x3b5ffdfffbfff77d 0xffffffffffffffff

def z500 : W := mkw 0x072778077003b140 0x6827d0066003e1c0

def z501 : W := mkw 0x280081122316406d 0xcab4111e631e01ff

def z502 : W := mkw 0x00e0022000011c92 0x0008000000001e00

def z503 : W := mkw 0x053a2ec99cc91a80 0x15482ee19ce01e00

def z504 : W := mkw 0x2800c1160316602d 0xe297c11e031fe03f

def z505 : W := mkw 0x07277a05d401bb80 0x344bee019c01fe00

def z506 : W := mkw 0x1840002001204438 0x0000000000000038

def z507 : W := mkw 0x0002e18502800000 0x2003c00000000000

def z508 : W := mkw 0x3b45d136e337f77d 0xeabfd11e631fffff

def z509 : W := mkw 0x19e402228123ffbe 0x800800000003ffff

def z510 : W := mkw 0x1942e3a7a7a37ef8 0x7f7fffe7ffe3fff8

def z511 : W := mkw 0x00000022a1260659 0xdbfc31ffe3fe1fff

def z512 : W := mkw 0x40efbff88c69dfb6 0xffcffff99ce3ffff

def z513 : W := mkw 0x0001101040100000 0x08a01018601c0000

def z514 : W := mkw 0x1942e1a783a37638 0x200bc0000003fe38

def z515 : W := mkw 0x2800811002104024 0x0000000000000000

def z516 : W := mkw 0x06251a02f4028bc0 0x5c6c3e07fc021fc0

def z517 : W := mkw 0x47277e4ffc4fbbc3 0xfceffe1ffc1fffc7

def z518 : W := mkw 0x1942602781237638 0x704fe0078003fe38

def z519 : W := mkw 0x00cbbdf800004436 0xff87fff80000003f

def z520 : W := mkw 0x2aefbffa2107fdff 0xff8ffff80003ffff

def z521 : W := mkw 0x1f67f9a7d3a3f738 0x735fe1e783e3fe38

def z522 : W := mkw 0x2a05d55e6b5ee16d 0xfff7ffffffffe1ff

def z523 : W := mkw 0x1942a1a183a15638 0x135821e183e01e38

def z524 : W := mkw 0x0000044800000000 0x5f843ff800000000

def z525 : W := mkw 0x07277a07f403bbc0 0x200bc0000003ffc0

def z526 : W := mkw 0x0000811000004024 0x828001180000003f

def z527 : W := mkw 0x59efffffafefffff 0xffffffffffffffff

def z528 : W := mkw 0x2000001000140005 0x80800018001c0007

def z529 : W := mkw 0x401bfffddef80e92 0x7ffffffffffc1e00

def z530 : W := mkw 0x07fffffffedbfff6 0xffffffffffffffff

def z531 : W := mkw 0x400006688c680e92 0xdfcc3ff99ce21fff

def z532 : W := mkw 0x46251e6afd6e8fdb 0xdffc3ffffffe1fff

def z533 : W := mkw 0x2f27f9177317f16d 0xeab7d11e631fe1ff

def z534 : W := mkw 0x001bfddd5ad80000 0x3543eee19ce00000

def z535 : W := mkw 0x00fbfffd5ad91c92 0x7ffffffffffc1e00

def z536 : W := mkw 0x1f004007f7a22248 0x00700007ffe00000

def z537 : W := mkw 0x00effffd5001ddb6 0xffeffffffc03ffff

def z538 : W := mkw 0x40104007fffe0249 0x00700007fffc0000

def z539 : W := mkw 0x0f27fb07f703fbe8 0x7e7fff07ff03fff8

def z540 : W := mkw 0x000bb99000000000 0x2003c00000000000

def z541 : W := mkw 0x001bf9955ad80000 0x2073c007fffc0000

def z542 : W := mkw 0x07277807f403b340 0x2063c007fc01e000

def z543 : W := mkw 0x6205167aed7e8fdf 0xdffc3ffffffe1fff

def z544 : W := mkw 0x19104007dbfa2208 0x00700007fffc0000

def z545 : W := mkw 0x19eaefef83a37eba 0x775fefe783e3fe38

def z546 : W := mkw 0x4700466ffd6e2edb 0xdffc3ffffffe1fff

def z547 : W := mkw 0x07277a055001b980 0x7c0ffe000003ffc0

def z548 : W := mkw 0x00037c4d58480000 0x7ff7fffffffc0000

def z549 : W := mkw 0x2a00000221062049 0x0000000000000000

def z550 : W := mkw 0x0205d1166212a140 0x6ab7d11e631fe1c0

def z551 : W := mkw 0x400000008c680200 0x004000019ce00000

def z552 : W := mkw 0x40c885f8096c443f 0x839001f803fc003f

def z553 : W := mkw 0x2a05d1144210e124 0xea87d1180003e1ff

def z554 : W := mkw 0x2a05d316e716ebed 0xfeffff1fff1fffff

def z555 : W := mkw 0x5942e5ef8bef763b 0xf3dfe1ff83fffe3f

def z556 : W := mkw 0x0003f19542900000 0x7bf7f1ffe3fc0000

def z557 : W := mkw 0x2a0440066316e16d 0x80300006631fe1ff

def z558 : W := mkw 0x0000818002800000 0x031001e003e00000

def z559 : W := mkw 0x07266207a403bbc0 0x704fe0078003ffc0

def z560 : W := mkw 0x00000202a4020ac0 0x0008000000021fc0

def z561 : W := mkw 0x0067bba00001ddb0 0x7f0fffe00003fff8

def z562 : W := mkw 0x0019d5dc4ad80000 0x6bb7d1fe63fc0000

def z563 : W := mkw 0x0000810000004020 0x6207c1000003e038

def z564 : W := mkw 0x001b3cd958d80000 0x1de03ef9fcfc0000

def z565 : W := mkw 0x6a04066aad6eefff 0xdffc3fffffffffff

def z566 : W := mkw 0x0842e1a603037438 0x731fe1e60303fe38

def z567 : W := mkw 0x185bfdfd5bf84438 0x7ff7fffffffc0038

def z568 : W := mkw 0x0000000001040009 0x82900118031c003f

def z569 : W := mkw 0x06277a05740089c0 0x7c67fe07fc0001c0

def z570 : W := mkw 0x2f240202a507fbed 0x800800000003ffff

def z571 : W := mkw 0x00efbdf80001d536 0xa383c1f80001e03f

def z572 : W := mkw 0x0000400502800000 0x0050000783e00000

def z573 : W := mkw 0x1840c1a603a26438 0x6317c1e603e3e038

def z574 : W := mkw 0x00efbb900001d9a4 0x7c0ffe000003ffc0

def z575 : W := mkw 0x2ae5d3366317fdff 0xeabfd11e631fffff

def z576 : W := mkw 0x06240200240089c0 0x00000000000001c0

def z577 : W := mkw 0x07255206e403bbc0 0x682fd0066003ffc0

def z578 : W := mkw 0x1940c12683237638 0x621fc1060303fe38

def z579 : W := mkw 0x194260a783a33618 0x115820e783e01e00

def z580 : W := mkw 0x3b004007e3b62249 0x00700007e3fc0000

def z581 : W := mkw 0x001bfddf7bde0049 0xfff7fffffffe01ff

def z582 : W := mkw 0x0000064aac4a0ac0 0x5ffc3ffffffe1fc0

def z583 : W := mkw 0x2a04c1062306e16d 0xe217c1060303e1ff

def z584 : W := mkw 0x0000066800000c92 0x15082ee000001e00

def z585 : W := mkw 0x00e400000001d124 0x000000000001e000

def z586 : W := mkw 0x104000a000a00410 0x010000e000e00000

def z587 : W := mkw 0x0019dd5c5a580000 0x6eb7df1e7f1c0000

def z588 : W := mkw 0x1100000180a00200 0x0040000180e00000

def z589 : W := mkw 0x0042e1a502815430 0x735fe1e783e3fe38

def z590 : W := mkw 0x2a1040077bde2049 0x00700007fffc0000

def z591 : W := mkw 0x2b07f117e317f36d 0xfafff11fe31fffff

def z592 : W := mkw 0x1142208100811000 0x0000000000000000

def z593 : W := mkw 0x2aeff9966317f16d 0xeab7d11e631fe1ff

def z594 : W := mkw 0x3a45d1b663b6e57d 0xebb7d1fe63ffe1ff

def z595 : W := mkw 0x0018819002900000 0x0000000000000000

def z596 : W := mkw 0x2204000020048145 0x80000000000001c7

def z597 : W := mkw 0x05222a03b4031ac0 0x5c6c3e07fc021fc0

def z598 : W := mkw 0x40ffffffffffdfff 0xffffffffffffffff

def z599 : W := mkw 0x1840818002804020 0x0000000000000000

def z600 : W := mkw 0x221ffddd7adc8145 0xfff7fffffffc01c7

def z601 : W := mkw 0x2acdd5fe6316e57f 0xebb7d1fe631fe1ff

def z602 : W := mkw 0x28c885f80314443f 0x839001f8031c003f

def z603 : W := mkw 0x07004207f4022ac0 0x5c6c3e07fc021fc0

def z604 : W := mkw 0x02effffe6003fdf6 0xffaffffe6003ffff

def z605 : W := mkw 0x0000000220020040 0x48241006600201c0

def z606 : W := mkw 0x3b47f1b7c3b3f73c 0x735fe1e783e3fe38

def z607 : W := mkw 0x001804c808c80000 0x010000e000e00000

def z608 : W := mkw 0x401887faaffe0edb 0xdffc3ffffffe1fff

def z609 : W := mkw 0x400006688c680e92 0x5ffc3ffffffc1e00

def z610 : W := mkw 0x021ffddf7adaa140 0x7ff7ffffffffe1c0

def z611 : W := mkw 0x4000064aad6e0acb 0x8cf01e1ffffc01c7

def z612 : W := mkw 0x4000046808680412 0x010000e000e00000

def z613 : W := mkw 0x2a05d77e6316edff 0xffbffffe631fffff

def z614 : W := mkw 0x00af3e5800019986 0xfc8ffe180003ffc7

def z615 : W := mkw 0x1952e1a7dbfb7638 0x737fe1e7fffffe38

def z616 : W := mkw 0x0010000118c80000 0x004000019ce00000

def z617 : W := mkw 0x000fbdd80000c124 0xff87fff80003e1ff

def z618 : W := mkw 0x0005101000008104 0x88801018000001c7

def z619 : W := mkw 0x26251a10741489c5 0x8ca01e187c1c01c7

def z620 : W := mkw 0x184081a283a24638 0x535c21e783e21e38

def z621 : W := mkw 0x40191e7afd7e0edb 0xdffc3ffffffe1fff

def z622 : W := mkw 0x0727fb17f613bbc0 0x7effff1fff1fffc0

def z623 : W := mkw 0x07226a07f4033ac0 0x14682e07fc001e00

def z624 : W := mkw 0x00efbffaa403dff6 0xffeffffffc03ffff

def z625 : W := mkw 0x5900466fafee2edb 0xdffc3ffffffe1fff

def z626 : W := mkw 0x400006480c480882 0x04000e001c000000

def z627 : W := mkw 0x00efb9b00001d534 0x730fe1e00003fe38

def z628 : W := mkw 0x0142e1a780037630 0x734fe1e78003fe38

def z629 : W := mkw 0x07273a02a403bbc0 0x7c0ffe000003ffc0

def z630 : W := mkw 0x00ec87f80001ddb6 0x838801f80003ffff

def z631 : W := mkw 0x00180c4818480000 0x04000e001c000000

def z632 : W := mkw 0x00c804e800000412 0x010000e000000000

def z633 : W := mkw 0x400bbffaad6e0edb 0xfffffffffffe1fff

def z634 : W := mkw 0x2a0ffdde6316e16d 0xffb7fffe631fe1ff

def z635 : W := mkw 0x115a2ce998e91610 0x15482ee19ce01e00

def z636 : W := mkw 0x001000000ad80000 0x0010000003fc0000

def z637 : W := mkw 0x00fffffd5291ddb6 0xff8ffff80003ffff

def z638 : W := mkw 0x5942e7ef8feb7eba 0x775fefe79fe3fe38

def z639 : W := mkw 0x020550044000a100 0x2003c0000001e000

def z640 : W := mkw 0x47277a07fd6fbbc9 0x7c7ffe07ffffffc0

def z641 : W := mkw 0x1942e5ef8beb7638 0x7ffffffffffffe38

def z642 : W := mkw 0x11ea2ee980a11e92 0x15482ee180e01e00

def z643 : W := mkw 0x05ea2ee994011e92 0x15482ee19c001e00

def z644 : W := mkw 0x1942e1a502817430 0x730fe1e00003fe38

def z645 : W := mkw 0x2e25db167716e9ed 0xeeb7df1e7f1fe1ff

def z646 : W := mkw 0x40efbff8096dddbf 0xff9ffff803ffffff

def z647 : W := mkw 0x3b47f1976397f16d 0xeab7d11e631fe1ff

def z648 : W := mkw 0x07240202a403bbc0 0x5c6c3e07fc03ffc0

def z649 : W := mkw 0x0000000281220208 0x0050000783e00000

def z650 : W := mkw 0x0005100000008100 0x6807d0000003e1c0

def z651 : W := mkw 0x0002e1a783a20618 0x735fe1e783e21e38

def z652 : W := mkw 0x1142a1a180a15630 0x734fe1e180e3fe38

def z653 : W := mkw 0x19e6e3a783a3ffbe 0xf35fe1e783e3ffff

def z654 : W := mkw 0x00000002a4020240 0x00600007fc000000

def z655 : W := mkw 0x40000448084c0003 0x80800018001c0007

def z656 : W := mkw 0x001ae5dd0ad80000 0x73d7e1ff83fc0000

def z657 : W := mkw 0x2a1dd5de6bdee16d 0xebb7d1fe63ffe1ff

def z658 : W := mkw 0x0100000280033200 0x000800000003fe00

def z659 : W := mkw 0x19ffffffdbfbffbe 0xffffffffffffffff

def z660 : W := mkw 0x0000002080200610 0x114820e180e01e00

def z661 : W := mkw 0x00ad1e7800008d96 0xdf8c3ff800021fff

def z662 : W := mkw 0x0001180050000000 0x0c201e007c000000

def z663 : W := mkw 0x00afbfd800008986 0xff87fff8000001c7

def z664 : W := mkw 0x2f277a07f507fbed 0xfc6ffe07fc03ffff

def z665 : W := mkw 0x40000002ad6e0249 0xcaf4111ffffe01ff

def z666 : W := mkw 0x07377a07fedbbbc0 0x7c7ffe07ffffffc0

def z667 : W := mkw 0x2a07f1976396e16d 0xfbf7f1ffe3ffe1ff

def z668 : W := mkw 0x0200400660022040 0x0020000660000000

def z669 : W := mkw 0x4005977aad6ecfff 0xffffffffffffffff

def z670 : W := mkw 0x07277a27f523bfd8 0x7f7fffe7ffe3fff8

def z671 : W := mkw 0x40000222a5260edb 0xd35c21e783e21fff

def z672 : W := mkw 0x07244207f403bbc0 0x00680007fc03ffc0

def z673 : W := mkw 0x19eff9950281f124 0x2003c0000001e000

def z674 : W := mkw 0x6f27ff7fff7fffff 0xffffffffffffffff

def z675 : W := mkw 0x40000468096c041b 0xdff43ffffffc003f

def z676 : W := mkw 0x5940066aad6f7efb 0xdffc3fffffffffff

def z677 : W := mkw 0x07055007f402a340 0x6867d007fc03e1c0

def z678 : W := mkw 0x195bf99552917020 0x2003c0000001e000

def z679 : W := mkw 0x0000046800000412 0x838001f80000003f

def z680 : W := mkw 0x2a05d1146214e165 0xa8a3d018601de1c7

def z681 : W := mkw 0x00c0002000004436 0x800000000000003f

def z682 : W := mkw 0x00a4020000008986 0x80000000000001c7

def z683 : W := mkw 0x2f27fb17f613fbe4 0x7c6ffe07fc03ffc0

def z684 : W := mkw 0x19cae5ff83a3763e 0xf3dfe1ff83e3fe3f

def z685 : W := mkw 0x0000000221060049 0x00300006631c0000

def z686 : W := mkw 0x2a05d136e336e77d 0xfbfff1ffe3ffffff

def z687 : W := mkw 0x4010466ffffe0edb 0xdffc3ffffffe1fff

def z688 : W := mkw 0x2feffffff717ffff 0xffffffffff1fffff

def z689 : W := mkw 0x19effffd0281fdb6 0xff8ffff80003ffff

def z690 : W := mkw 0x1943f9a7d3a37638 0x7f7fffe7ffe3fe38

def z691 : W := mkw 0x0003780550000000 0x2003c00000000000

def z692 : W := mkw 0x194220a381a37638 0x114820e180e3fe38

def z693 : W := mkw 0x000bfddd50000000 0x7fe7fffffc000000

def z694 : W := mkw 0x1900400502802000 0x0000000000000000

def z695 : W := mkw 0x0000000280020200 0x504c200780021e00

def z696 : W := mkw 0x4724066aad6fbfdb 0xdffc3fffffffffff

def z697 : W := mkw 0x000591100000c124 0x2003c0000001e000

def z698 : W := mkw 0x17677aa7f4a3bfd0 0x7d6ffee7fce3ffc0

def z699 : W := mkw 0x4002e7efafee0edb 0xfffffffffffe1fff

def z700 : W := mkw 0x2800000003140009 0x00100000031c0000

def z701 : W := mkw 0x18c885f803a0443e 0x839001f803e0003f

def z702 : W := mkw 0x0003f98552800000 0x7f77ffe7ffe00000

def z703 : W := mkw 0x0000400442100000 0x00300006631c0000

def z704 : W := mkw 0x400006682d6c0cdb 0x8fb01ff87ffc01ff

def z705 : W := mkw 0x6aeffffeef7fffff 0xffffffffffffffff

def z706 : W := mkw 0x1900402783a22618 0x535c21e783e21e38

def z707 : W := mkw 0x00273a0050019980 0x7c2ffe007c03ffc0

def z708 : W := mkw 0x00efbff85001ddb6 0xffaffff87c03ffff

def z709 : W := mkw 0x07277a07f403bbc0 0x7effff1fff1fffc0

def z710 : W := mkw 0x0003f99552900000 0x7ff7fffffffc0000

def z711 : W := mkw 0x07277a07f403bbc0 0x2c2bde007c03ffc0

def z712 : W := mkw 0x114220a180a11610 0x714fe0e180e3fe00

def z713 : W := mkw 0x07026207f4033ac0 0x7c6ffe07fc03ffc0

def z714 : W := mkw 0x0000812281224638 0x735fe1e783e3fe38

def z715 : W := mkw 0x2aea6eee63173cdb 0x15382ee6631c1e00

def z716 : W := mkw 0x3942e1a783a7763d 0xf35fe1e783e3fe3f

def z717 : W := mkw 0x3f640222a527fffd 0x800800000003ffff

def z718 : W := mkw 0x3b104007fbfe2249 0x00700007fffc0000

def z719 : W := mkw 0x071bfddd5ad82000 0x7ff7fffffffc0000

def z720 : W := mkw 0x00e6a3a00001ddb6 0xa00bc0000003ffff

def z721 : W := mkw 0x00273a0000019980 0x7c6ffe07fc03ffc0

def z722 : W := mkw 0x000591100000c124 0xeab7d11e631fe1ff

def z723 : W := mkw 0x07277a07f503bbc8 0x7e7fff07ff03fff8

def z724 : W := mkw 0x00efbff80001ddb6 0xffeffffffc03ffff

def z725 : W := mkw 0x1942e1a783a37638 0x231bc1e003e3fe38

def z726 : W := mkw 0x1942e1b783b37638 0x73dfe1ff83fffe38

def z727 : W := mkw 0x0802e1a783a26638 0x735fe1e783e3fe38

def z728 : W := mkw 0x401bfbb7f7b60edb 0xa00bc00000021fff

def z729 : W := mkw 0x40e00222a5271edb 0x8008000000021fff

def z730 : W := mkw 0x00e73a200001ddb6 0xa00bc0000003ffff

def z731 : W := mkw 0x02277a077003b9c0 0x7c6ffe07fc03ffc0

def z732 : W := mkw 0x00efbff80001ddb6 0xac8bde180003ffff

def z733 : W := mkw 0x3b5ffddd5ad9f124 0x7ff7fffffffde000

def z734 : W := mkw 0x2f277a07f717bbc9 0xfeffff1fff1fffff

def z735 : W := mkw 0x2a05d1966396e16d 0xebb7d1fe63ffe1ff

def z736 : W := mkw 0x1940c12683237638 0x735fe1e783e3fe38

def z737 : W := mkw 0x00c885f808484436 0x839001f803fc003f

def z738 : W := mkw 0x0012e5cd5ad80000 0x7ff7fffffffc0000

def z739 : W := mkw 0x00ffbff958d9ddb6 0xffeffff9fcffffff

def z740 : W := mkw 0x19ad5e5f83a2ab8e 0x8cd01e1f83e001c7

def z741 : W := mkw 0x40000222a5260edb 0xca8c111800021fff

def z742 : W := mkw 0x2d22ab1197155aad 0x96d82f199f1c1e3f

def z743 : W := mkw 0x0042a3a000015cb2 0xf30fe1e00003ffff

def z744 : W := mkw 0x3f277a07f7b7bbc9 0x7c7ffe07ffffffc0

def z745 : W := mkw 0x0042a1a080215630 0x734fe1e180e3fe38

def z746 : W := mkw 0x0003fd5d5a580000 0x7ff7fffffffc0000

def z747 : W := mkw 0x3942e1a783b77639 0x735fe1e783fffe38

def z748 : W := mkw 0x17677a87f483bbc0 0x7c6ffe07fc03ffc0

def z749 : W := mkw 0x334730b1e0b59755 0x99e830f9e0fc1fc7

def z750 : W := mkw 0x59e40222a527ffff 0x800800000003ffff

def z751 : W := mkw 0x2e05d1167716e16d 0xeab7d11e7f1fe1ff

def z752 : W := mkw 0x00e512200001ddb6 0xe80fd0000003ffff

def z753 : W := mkw 0x184085e80be84438 0x039001f803fc0038

def z754 : W := mkw 0x000595580848c124 0xfff7ffffffffe1ff

def z755 : W := mkw 0x07004007f5062249 0x00700007ff1c0000

def z756 : W := mkw 0x0019dddd5ad80000 0x0ff01ffffffc0000

def z757 : W := mkw 0x3b42e1a7a3a77679 0x735fe1e783e3fe38

def z758 : W := mkw 0x1942e1a782a37630 0x714fe0e780e3fe00

def z759 : W := mkw 0x00ffbff80291ddb6 0xff8ffff80003ffff

def z760 : W := mkw 0x002593100001d9a4 0xea8fd1180003ffff

def z761 : W := mkw 0x00cfb5f80001d536 0xfb8ff1f80003ffff

def z762 : W := mkw 0x00fbfddd5ad91000 0x7ff7fffffffc0000

def z763 : W := mkw 0x1942e1a7a3a37678 0x7b7ff1e7e3e3fff8

def z764 : W := mkw 0x66251e587c5c89c7 0x8ca01e187c1c01c7

def z765 : W := mkw 0x000593300000cdb6 0xea8fd1180003ffff

def z766 : W := mkw 0x000bfddd58480000 0x7ff7fffffffc0000

def z767 : W := mkw 0x40000668096c0c9b 0xdffc3ffffffe1fff

def z768 : W := mkw 0x51ea2ee98ce91e92 0x15482ee19ce01e00

def z769 : W := mkw 0x1840c1a683a26638 0x735fe1e783e3fe38

def z770 : W := mkw 0x00efbff84011ddb6 0xffaffff8601fffff

def z771 : W := mkw 0x0042a1a000015430 0x735fe1e783e3fe38

def z772 : W := mkw 0x1942e1a783a37638 0x315be0e783e1fe00

def z773 : W := mkw 0x02277a06e403bbc0 0x7c6ffe07fc03ffc0

def z774 : W := mkw 0x3b004006e3362249 0x00300006631c0000

def z775 : W := mkw 0x00efbff80849ddb6 0xff9ffff803ffffff

def z776 : W := mkw 0x5942e7cd2ecd78e3 0xaca3de187c1de1c7

def z777 : W := mkw 0x40a40222a5268fdf 0x8008000000021fff

def z778 : W := mkw 0x114260a580a13610 0x314be0e180e1fe00

def z779 : W := mkw 0x0000046aa96e0659 0xdffc3ffffffe1fff

def z780 : W := mkw 0x0011d55d5ad80000 0x7ff7fffffffc0000

def z781 : W := mkw 0x06efbff85001ddb6 0xff8ffff80003ffff

def z782 : W := mkw 0x0001544c48480000 0x7ff7fffffffc0000

def z783 : W := mkw 0x0902e18783837228 0x735fe1e783e3fe38

def z784 : W := mkw 0x00ea2ee808491c92 0x15482ee19ce01e00

def z785 : W := mkw 0x27277a07f417bbc1 0x7c6ffe07fc1fffc0

def z786 : W := mkw 0x07277a05d401bb80 0x7c6ffe07fc01fe00

def z787 : W := mkw 0x1842e1a503a15438 0x735fe1e783e3fe38

def z788 : W := mkw 0x5942e1a7a7a77679 0x735fe1e783e3fe38

def z789 : W := mkw 0x0042a1a001215438 0x731fe1e003e3fe38

def z790 : W := mkw 0x07255206e403bbc0 0x7c6ffe07fc03ffc0

def z791 : W := mkw 0x05277a05d4019b80 0x7c6ffe07fc03ffc0

def z792 : W := mkw 0x2a05d1166316e16d 0xa8a3d018601fe1ff

def z793 : W := mkw 0x07273a02a403bbc0 0x7c6ffe07fc03ffc0

def z794 : W := mkw 0x00199dd85ad80000 0x5ff43ffffffc0000

def z795 : W := mkw 0x000fbff80000cdb6 0xff8ffff80003ffff

def z796 : W := mkw 0x27277a17f413bbc4 0x7c6ffe07fc03ffc0

def z797 : W := mkw 0x001b7ccd58c80000 0x7ff7fffffffc0000

def z798 : W := mkw 0x3b42e1b7e3b7767d 0xf3ffe1ffe3fffe3f

def z799 : W := mkw 0x5f004007ffee2249 0x00700007fffc0000

def z800 : W := mkw 0x073c87daaedbbbc0 0x039801f803ffffc0

def z801 : W := mkw 0x42040222a526afdb 0x800800000003ffff

def z802 : W := mkw 0x001bfddd5ad91000 0x7ffffffffffffe00

def z803 : W := mkw 0x0018045808580000 0x5ff43ffffffc0000

def z804 : W := mkw 0x47277c6d596db51b 0xa393c1f803fde03f

def z805 : W := mkw 0x47277a07f527bbc9 0x7c6ffe07fc03ffc0

def z806 : W := mkw 0x46ad1e587c4c89c7 0x8ca01e187c1c01c7

def z807 : W := mkw 0x004fbdf80001d534 0xff8ffff80003ffff

def z808 : W := mkw 0x07226a07f4033ac0 0x746fee07fc03fe00

def z809 : W := mkw 0x68c885f80b7c443f 0x839001f803fc003f

def z810 : W := mkw 0x40efb992ad6fd36d 0x2073c007fffde000

def z811 : W := mkw 0x1e659ba077a0cdf8 0x0f301fe07fe001f8

def z812 : W := mkw 0x58c885f80bec443f 0x839001f803fc003f

def z813 : W := mkw 0x0000402681222618 0x735fe1e783e3fe38

def z814 : W := mkw 0x01277a07a403bbc0 0x7c6ffe07fc03ffc0

def z815 : W := mkw 0x00efbdd80849d124 0x7ff7fffffffde000

def z816 : W := mkw 0x19cae1b783a3763c 0x735fe1e783e3fe38

def z817 : W := mkw 0x04efbff81401ddb6 0xff8ffff81c03ffff

def z818 : W := mkw 0x1942e1a783a37638 0x314be0e180e3fe38

def z819 : W := mkw 0x001a2cc918c80000 0x15702ee7fffc0000

def z820 : W := mkw 0x00ed97f80001ddb6 0xeb8fd1f80003ffff

def z821 : W := mkw 0x0000444d58480000 0x5ff43ffffffc0000

def z822 : W := mkw 0x00000222a5260ed9 0xdffc3ffffffe1fff

def z823 : W := mkw 0x40400222a5275efb 0x800800000003ffff

def z824 : W := mkw 0x3f004007f7b62249 0x00700007fffc0000

def z825 : W := mkw 0x003d1e5858588980 0x0ca01e187c1c01c0

def z826 : W := mkw 0x00bd1e5818488986 0x8c801e181c0001c7

def z827 : W := mkw 0x47e40222a527ffff 0x800800000003ffff

def z828 : W := mkw 0x00051202a4028bc0 0x7c6ffe07fc03ffc0

def z829 : W := mkw 0x40efbff80869ddb6 0xff8ffff800e3ffff

def z830 : W := mkw 0x07277a07f683bbc0 0x7c7ffe07ffe3ffc0

def z831 : W := mkw 0x19eae9a783a37638 0x735fe1e783e3fe38

def z832 : W := mkw 0x07c8c5fff4026676 0x83e001fffc00003f

def z833 : W := mkw 0x06277a05740199c0 0x7c6ffe07fc03ffc0

def z834 : W := mkw 0x00efbbb00001ddb6 0xf30fe1e00003ffff

def z835 : W := mkw 0x1842e1a603a37438 0x731fe1e603e3fe38

def z836 : W := mkw 0x063d1e487c4889c0 0x0c201e007c0001c0

def z837 : W := mkw 0x00e622200001ddb6 0xf00fe0000003ffff

def z838 : W := mkw 0x07277a055001b980 0x7c6ffe07fc03ffc0

def z839 : W := mkw 0x453a2ee99ce91e92 0x15482ee19ce01e00

def z840 : W := mkw 0x07277807d003b300 0x7c6ffe07fc03fe00

def z841 : W := mkw 0x00e483200001ddb6 0xe20fc1000003ffff

def z842 : W := mkw 0x51400222a5271edb 0x8008000000021fff

def z843 : W := mkw 0x263d1e587c5c89c5 0x8ca01e187c1c01c7

def z844 : W := mkw 0x07277a07f403bbc0 0x7f7fffe7ffe3ffc0

def z845 : W := mkw 0x06251e487c4889c0 0x0ca01e187c1c01c0

def z846 : W := mkw 0x0f277a07f703bbc8 0x7c7ffe07ff03ffc0

def z847 : W := mkw 0x00f442255ad9ddb6 0x80780007ffffffff

def z848 : W := mkw 0x0801d11663166069 0xeab7d11e631fe1ff

def z849 : W := mkw 0x1942e1a7a3a77679 0xf35fe1e783e3ffff

def z850 : W := mkw 0x000085c80ac80000 0x5ff43ffffffc0000

def z851 : W := mkw 0x220591126116c16d 0xeab7d11e631fe1ff

def z852 : W := mkw 0x0205d1166106e16d 0xeab7d11e631fe1ff

def z853 : W := mkw 0x005bfddd5ad95020 0x7ff7fffffffde000

def z854 : W := mkw 0x0019dd5c5a580000 0x7ff7fffffffc0000

def z855 : W := mkw 0x47277a07f407bbc3 0xfc6ffe07fc03ffc7

def z856 : W := mkw 0x00ad1e5808488986 0x8ca01e187c1c01c7

def z857 : W := mkw 0x0102600780033200 0x7c6ffe07fc03fe00

def z858 : W := mkw 0x0010044858580000 0x5ff43ffffffc0000

def z859 : W := mkw 0x0102e1a783a33618 0x735fe1e783e3fe38

def z860 : W := mkw 0x2f3ff9955291f124 0x2003c0000001e000

def z861 : W := mkw 0x40040222a526cfff 0x800800000003ffff

def z862 : W := mkw 0x2a05d9167316e16d 0xeeb7df1e7f1fe1ff

def z863 : W := mkw 0x0002266800011c92 0xff8ffff80003ffff

def z864 : W := mkw 0x003ffddd5ad99100 0x7ff7fffffffde000

def z865 : W := mkw 0x07277a07f403bbc0 0x346bee07fc01fe00

def z866 : W := mkw 0x2a004006e3362249 0x00700007e3fc0000

def z867 : W := mkw 0x03077207e403bbc0 0x7c6ffe07fc03ffc0

def z868 : W := mkw 0x6a00066aad6e2edb 0xdffc3ffffffe1fff

def z869 : W := mkw 0x000591100210c124 0xea97d118031fe1ff

def z870 : W := mkw 0x59004007a7a62249 0x0050000783e00000

def z871 : W := mkw 0x2f004007f5062249 0x00600007fc000000

def z872 : W := mkw 0x0005166800008d92 0xff8ffff80003ffff

def z873 : W := mkw 0x6a05d77cce78efb6 0x354beee19ce1fe00

def z874 : W := mkw 0x1842a1a283a35638 0x735fe1e783e3fe38

def z875 : W := mkw 0x194260a783a33618 0x715fe0e783e3fe00

def z876 : W := mkw 0x00bd1e5808588986 0x8c801e18001c01c7

def z877 : W := mkw 0x2a05d1146214e165 0xeaa7d118601fe1ff

def z878 : W := mkw 0x6a104007fffe2249 0x00700007fffc0000

def z879 : W := mkw 0x00efbff80001ddb6 0xffdfffff83e3ffff

def z880 : W := mkw 0x6f004007ff7e2249 0x00700007fffc0000

def z881 : W := mkw 0x001bbdd858580000 0x7ff7fffffffc0000

def z882 : W := mkw 0x2a1e2ccb39cee16d 0x95402ee19ce3e1ff

def z883 : W := mkw 0x2a05d1166316e16d 0xa293c118031fe1ff

def z884 : W := mkw 0x0000044808480000 0x15702ee7fffc0000

def z885 : W := mkw 0x2a0550066316a149 0xeab7d11e631fe1ff

def z886 : W := mkw 0x00ffbff918c9ddb6 0xffffffffffffffff

def z887 : W := mkw 0x281bfddd5ad84024 0x7ff7fffffffc0000

def z888 : W := mkw 0x000591300000c534 0xfb8ff1f80003ffff

def z889 : W := mkw 0x00fa2ee808c91c92 0x15082ee000e01e00

def z890 : W := mkw 0x2a00c10663166069 0xeab7d11e631fe1ff

def z891 : W := mkw 0x001a6ccd5ad80000 0x5ff43ffffffc0000

def z892 : W := mkw 0x00efbff80001ddb6 0xb50beee00003ffff

def z893 : W := mkw 0x2afffddd5ad9f124 0x7ff7fffffffde000

def z894 : W := mkw 0x2a0550166116e16d 0xe8a7d01e601fe1ff

def z895 : W := mkw 0x00ad9f780000cdb6 0xff8ffff80003ffff

def z896 : W := mkw 0x004bbff800015cb2 0xff8ffff80003ffff

def z897 : W := mkw 0x00022202a4031ac0 0x7c6ffe07fc03ffc0

def z898 : W := mkw 0x000593100000c9a4 0xfe8fff180003ffff

def z899 : W := mkw 0x00e597780001ddb6 0xff8ffff80003ffff

def z900 : W := mkw 0x2f277a07f613bbc0 0x7c6ffe07fc03ffc0

def z901 : W := mkw 0x2b004007e3162249 0x00700007e31c0000

def z902 : W := mkw 0x621d1e587c5c89c7 0x8ca01e187c1c01c7

def z903 : W := mkw 0x42004006ed6e2249 0x00700007fffc0000

def z904 : W := mkw 0x00eea7f80001ddb6 0xf38fe1f80003ffff

def z905 : W := mkw 0x195ae1b783b37638 0x735fe1e783e3fe38

def z906 : W := mkw 0x0003f5dd4ad80000 0x7ff7fffffffc0000

def z907 : W := mkw 0x18d885f80bf8443e 0x839001f803fc003f

def z908 : W := mkw 0x2a05d1166316e16d 0xfbf7f1ffe3ffe1ff

def z909 : W := mkw 0x07277a17f413bbc0 0x7ceffe1ffc1fffc0

def z910 : W := mkw 0x47000222a5262edb 0x8008000000021fff

def z911 : W := mkw 0x00fffddd5ad9d124 0xfff7ffffffffe1ff

def z912 : W := mkw 0x00d885f808c84436 0x838001f800e0003f

def z913 : W := mkw 0x59000222a5262edb 0x8008000000021fff

def z914 : W := mkw 0x0102620784033a80 0x744fee079c03fe00

def z915 : W := mkw 0x00efbff80001ddb6 0xffbffffe631fffff

def z916 : W := mkw 0x1942e5cd0ac97020 0x7ff7fffffffde000

def z917 : W := mkw 0x2acdd1966316e16d 0xeab7d11e631fe1ff

def z918 : W := mkw 0x00e7bba00001ddb6 0xff0fffe00003ffff

def z919 : W := mkw 0x2a05d1166316e16d 0xfef7ff1fff1fe1ff

def z920 : W := mkw 0x0002e18502811000 0x735fe1e783e3fe00

def z921 : W := mkw 0x40240222a5279fdb 0x800800000003ffff

def z922 : W := mkw 0x0000066a294e0cdb 0xdffc3ffffffe1fff

def z923 : W := mkw 0x00efbbb00001ddb6 0xfc0ffe000003ffff

def z924 : W := mkw 0x5942e1a783a7763b 0xf35fe1e783e3fe3f

def z925 : W := mkw 0x28efbff80211ddb6 0xff8ffff80003ffff

def z926 : W := mkw 0x001aedcd1ac80000 0x7ff7fffffffc0000

def z927 : W := mkw 0x19fffddd5ad9f124 0x7ff7fffffffde000

def z928 : W := mkw 0x011bfddd5ad93000 0x7ff7fffffffde000

def z929 : W := mkw 0x19591c7ad97b7638 0x0ca81e187c1ffe38

def z930 : W := mkw 0x001aedcd5ad80000 0x7777efe7fffc0000

def z931 : W := mkw 0x1942e1a783a37638 0x7bfff1ffe3fffe38

def z932 : W := mkw 0x00efbff80281ddb6 0xff9ffff803e3ffff

def z933 : W := mkw 0x00195c5d5ad80000 0x5ff43ffffffc0000

def z934 : W := mkw 0x00022c4918480000 0x5ff43ffffffc0000

def z935 : W := mkw 0x05277a079403bb80 0x7c4ffe079c03ffc0

def z936 : W := mkw 0x420516486c4c89c3 0x8ca01e187c1c01c7

def z937 : W := mkw 0x385885f80bfc443d 0x839001f803fc003f

def z938 : W := mkw 0x00ffbff80ad9ddb6 0xffffffffffffffff

def z939 : W := mkw 0x194260a781a37638 0x714fe0e780e3fe38

def z940 : W := mkw 0x0046a1a00001d534 0xf30fe1e00003ffff

def z941 : W := mkw 0x2a004006e7162249 0x00700007ff1c0000

def z942 : W := mkw 0x0042a1a000015430 0xfb8ff1f80003ffff

def z943 : W := mkw 0x00273a2000019d92 0xfc0ffe000003ffff

def z944 : W := mkw 0x07a77a07f403bbc6 0xfc6ffe07fc03ffc7

def z945 : W := mkw 0x0000044808480000 0xdff43ffffffe01ff

def z946 : W := mkw 0x3a05d11663b6e16d 0xeab7d11e63ffe1ff

def z947 : W := mkw 0x1940c1a683a37638 0x631fc1e603e3fe38

def z948 : W := mkw 0x00ffbff85011ddb6 0xff8ffff80003ffff

def z949 : W := mkw 0x2a05d1146314e16d 0xaab3d118631de1ff

def z950 : W := mkw 0x2800c1162316606d 0xeab7d11e631fe1ff

def z951 : W := mkw 0x00efbff80849ddb6 0xffcffff99ce3ffff

def z952 : W := mkw 0x07273a01f4019bc0 0x7c6ffe01fc03ffc0

def z953 : W := mkw 0x0000444c4a580000 0x5ff43ffffffc0000

def z954 : W := mkw 0x001b3cd958d80000 0x5ff43ffffffc0000

def z955 : W := mkw 0x063ffddd5ad88100 0x7ff7fffffffc0000

def z956 : W := mkw 0x07277a07f523bbc8 0x7c7ffe07ffe3ffc0

def z957 : W := mkw 0x0010044918c80000 0x5ff43ffffffc0000

def z958 : W := mkw 0x00afbf580001d9a6 0xfe8fff180003ffff

def z959 : W := mkw 0x0005100221068149 0xeab7d11e631fe1ff

def z960 : W := mkw 0x07277a07f403bbc0 0x344bee019c03ffc0

def z961 : W := mkw 0x40059332a526cfff 0xea8fd1180003ffff

def z962 : W := mkw 0x585885f80bfc443b 0x839001f803fc003f

def z963 : W := mkw 0x1942e1a783a37638 0x7f7fffe7ffe3fe38

def z964 : W := mkw 0x185bfddd5ad84020 0x7ff7fffffffc0000

def z965 : W := mkw 0x00033c4808480000 0x7ff7fffffffc0000

def z966 : W := mkw 0x00273a0110019980 0x7c4ffe019c03ffc0

def z967 : W := mkw 0x07277a05f401bbc0 0x3c6bfe01fc01ffc0

def z968 : W := mkw 0x0000876800004cb2 0xff8ffff80003ffff

def z969 : W := mkw 0x0018c5dd5ad80000 0x5ff43ffffffc0000

def z970 : W := mkw 0x2805d1160316e12d 0xea97d11e031fe1ff

def z971 : W := mkw 0x48000222a5266efb 0x800800000003ffff

def z972 : W := mkw 0x40ad1e58084c8987 0x8c801e18001c01c7

def z973 : W := mkw 0x1942a1a381a37638 0x734fe1e180e3fe38

def z974 : W := mkw 0x004591300001d534 0xea8fd1180003ffff

def z975 : W := mkw 0x3b05d1176396e16d 0xeab7d11e631fe1ff

def z976 : W := mkw 0x40251e482c4c89c3 0x8ca01e187c1c01c7

def z977 : W := mkw 0x000bfddc4a580000 0x7ff7fffffffc0000

def z978 : W := mkw 0x07277a87f483bbc0 0x7d6ffee7fce3ffc0

def z979 : W := mkw 0x1042a1a000a15430 0x730fe1e000e3fe38

def z980 : W := mkw 0x0000444d0ac80000 0x5ff43ffffffc0000

def z981 : W := mkw 0x1952e1a7d3b37638 0x735fe1e783e3fe38

def z982 : W := mkw 0x009bfddd5ad80006 0xfff7fffffffc0007

def z983 : W := mkw 0x0842e1a683237638 0x735fe1e783e3fe38

def z984 : W := mkw 0x1942e18782837220 0x735fe1e783e3fe00

def z985 : W := mkw 0x001bbdd918c80000 0x7ff7fffffffc0000

def z986 : W := mkw 0x0000c54c0a480000 0x7ff7fffffffc0000

def z987 : W := mkw 0x11fa2ee998e91e92 0x15482ee19ce01e00

def z988 : W := mkw 0x0805d1162306e16d 0xeab7d11e631fe1ff

def z989 : W := mkw 0x00efbff80849ddb6 0xffaffff87c1fffff

def z990 : W := mkw 0x06277a067403b9c0 0x7c2ffe067c03ffc0

def z991 : W := mkw 0x19004007a3a62249 0x00700007e3fc0000

def z992 : W := mkw 0x06bd1e587c5889c6 0x8ca01e187c1c01c7

def z993 : W := mkw 0x3b05d116e336e36d 0xeab7d11e631fe1ff

def z994 : W := mkw 0x1142e1a782a33610 0x735fe1e783e3fe00

def z995 : W := mkw 0x001b7ccd5ad80000 0x7d77fee7fffc0000

def z996 : W := mkw 0x0805d1164312e12c 0xeab7d11e631fe1ff

def z997 : W := mkw 0x001bfddd5ad84024 0xfff7fffffffc003f

def z998 : W := mkw 0x001bfddd5ad84020 0x7ff7ffffffffe038

def z999 : W := mkw 0x2a05d1144314e12d 0xea97d118031fe1ff

def z1000 : W := mkw 0x000591100104c12d 0xea97d118031fe1ff

def z1001 : W := mkw 0x05222a0194011a80 0x744fee019c03fe00

def z1002 : W := mkw 0x47004007f5262249 0x00600007fc000000

def z1003 : W := mkw 0x40222e688c691e92 0x15482ee19ce01e00

def z1004 : W := mkw 0x07277a17f403bbc4 0xfceffe1ffc03ffc7

def z1005 : W := mkw 0x200591100014c125 0xea87d118001fe1ff

def z1006 : W := mkw 0x00ffbff91ad9ddb6 0xffdffff99fffffff

def z1007 : W := mkw 0x002fbff800019d92 0xff8ffff80003ffff

def z1008 : W := mkw 0x00fa2ee818491c92 0x15082ee01c001e00

def z1009 : W := mkw 0x000bfddd0ac80000 0x7ff7fffffffc0000

def z1010 : W := mkw 0x07377a07f693bbc0 0x7c6ffe07fc03ffc0

def z1011 : W := mkw 0x1942e9a793a37638 0x775fefe79fe3fe38

def z1012 : W := mkw 0x001ffddd5ad88100 0x7ff7ffffffffe1c0

def z1013 : W := mkw 0x001ffddd5ad88104 0xfff7fffffffc01c7

def z1014 : W := mkw 0x0002a5c808480000 0x7ff7fffffffc0000

def z1015 : W := mkw 0x0019d5dc4ad80000 0x7ff7fffffffc0000

def z1016 : W := mkw 0x00d885f808584436 0x838001f8001c003f

def z1017 : W := mkw 0x400006682c4c0cd3 0xdffc3ffffffe1fff

def z1018 : W := mkw 0x221ffddd5ad88104 0x7ff7fffffffc0000

def z1019 : W := mkw 0x22bd1e58785c89c7 0x8ca01e187c1c01c7

def z1020 : W := mkw 0x001b7c5d58580000 0x7ff7fffffffc0000

def z1021 : W := mkw 0x00efbff80001ddb6 0xa38bc1f80003ffff

def z1022 : W := mkw 0x2f104007ffde2249 0x00700007fffc0000

def z1023 : W := mkw 0x01037a07f4033ac0 0x7c6ffe07fc03ffc0

def z1024 : W := mkw 0x0001145848580000 0x5ff43ffffffc0000

def z1025 : W := mkw 0x05226a0594013a80 0x344bee019c01fe00

def z1026 : W := mkw 0x17277a07f4a3bbc0 0x7c6ffe07fce3ffc0

def z1027 : W := mkw 0x45200222a5271edb 0x8008000000021fff

def z1028 : W := mkw 0x1900c12783a26638 0x735fe1e783e3fe38

def z1029 : W := mkw 0x0a05d1066306e169 0xeab7d11e631fe1ff

def z1030 : W := mkw 0x1142a1a381a35638 0x735fe1e783e3fe38

def z1031 : W := mkw 0x2205d1166016e165 0xeaa7d11e601fe1ff

def z1032 : W := mkw 0x19fff9955291f124 0x2003c0000001e000

def z1033 : W := mkw 0x07273a02f403bbc0 0x7c2ffe007c03ffc0

def z1034 : W := mkw 0x22efbff84011ddb6 0xff8ffff80003ffff

def z1035 : W := mkw 0x40ea2ee80c491c92 0x15082ee01c001e00

def z1036 : W := mkw 0x07277a07f407bbc1 0xfceffe1ffc1fffc7

def z1037 : W := mkw 0x00efbff80211ddb6 0xff9ffff8031fffff

def z1038 : W := mkw 0x07255a06f403bbc0 0x6c2fde067c03ffc0

def z1039 : W := mkw 0x48004006af6e2249 0x00700007fffc0000

def z1040 : W := mkw 0x00180c4818480000 0x5ff43ffffffc0000

def z1041 : W := mkw 0x00cd97f80000cdb6 0xff8ffff80003ffff

def z1042 : W := mkw 0x463d1e587c5c89c3 0x8ca01e187c1c01c7

def z1043 : W := mkw 0x00e7bb300001ddb6 0xfe8fff180003ffff

def z1044 : W := mkw 0x00efbbb00001ddb6 0xea8fd1180003ffff

def z1045 : W := mkw 0x0042a1a100815430 0x734fe1e180e3fe38

def z1046 : W := mkw 0x00ffbff85859ddb6 0xffffffffffffffff

def z1047 : W := mkw 0x55622ee99ce91e92 0x15482ee19ce01e00

def z1048 : W := mkw 0x0001955808480000 0x7ff7fffffffc0000

def z1049 : W := mkw 0x07277a07f403bbc0 0xfeefff1ffc03ffff

def z1050 : W := mkw 0x3f05d117f7b6e36d 0xeaf7d11fffffe1ff

def z1051 : W := mkw 0x00273a0084019b80 0x7c4ffe019c03ffc0

def z1052 : W := mkw 0x05273a0194019b80 0x344bee019c01fe00

def z1053 : W := mkw 0x00273a000001d9a4 0xfc0ffe000003ffff

def z1054 : W := mkw 0x0205d1166316a149 0xeab7d11e631fe1ff

def z1055 : W := mkw 0x2a0591122106e16d 0xeab7d11e631fe1ff

def z1056 : W := mkw 0x0000066a896a0e9a 0xdffc3ffffffe1fff

def z1057 : W := mkw 0x0003fdcd5ac80000 0x7ff7fffffffc0000

def z1058 : W := mkw 0x2f004006e7162249 0x00300006631c0000

def z1059 : W := mkw 0x195ae9a793a37638 0x735fe1e783e3fe38

def z1060 : W := mkw 0x3b004007a3a62249 0x0050000783e00000

def z1061 : W := mkw 0x00af3e7800019d96 0xff8ffff80003ffff

def z1062 : W := mkw 0x1942e1a503a17438 0x731fe1e003e3fe38

def z1063 : W := mkw 0x3f67f9955291f124 0x2003c0000001e000

def z1064 : W := mkw 0x00e6a7e80001ddb6 0xff8ffff80003ffff

def z1065 : W := mkw 0x0000810221064069 0xeab7d11e631fe1ff

def z1066 : W := mkw 0x1f277a07f683bbc0 0x7c6ffe07fc03ffc0

def z1067 : W := mkw 0x2a05d1176396e16d 0xeaf7d11fe3ffe1ff

def z1068 : W := mkw 0x400516582c4c89c7 0x8ca01e187c1c01c7

def z1069 : W := mkw 0x1942602781237638 0x735fe1e783e3fe38

def z1070 : W := mkw 0x0102600780033200 0x735fe1e783e3fe00

def z1071 : W := mkw 0x001aadd91ad80000 0x5ff43ffffffc0000

def z1072 : W := mkw 0x1942e1a582a17630 0x735fe1e783e1fe00

def z1073 : W := mkw 0x62040222a5268fdf 0x8008000000021fff

def z1074 : W := mkw 0x07fff9955291f124 0x2003c0000001e000

def z1075 : W := mkw 0x1942e1a502817430 0x735fe1e783e3fe38

def z1076 : W := mkw 0x28008312a7164aed 0xdefc3f1fff1e1fff

def z1077 : W := mkw 0x000224c908c80000 0x5ff43ffffffc0000

def z1078 : W := mkw 0x00efbb900001d9a4 0xfe8fff180003ffff

def z1079 : W := mkw 0x7b004007effe2249 0x00700007fffc0000

def z1080 : W := mkw 0x07266a07b403bbc0 0x744fee079c03ffc0

def z1081 : W := mkw 0x1d42e1a797a37638 0x735fe1e79fe3fe38

def z1082 : W := mkw 0x2a05d116e336e36d 0xeaf7d11fe3ffe1ff

def z1083 : W := mkw 0x27277a17f517bbcd 0xfeffff1fff1fffff

def z1084 : W := mkw 0x07273a03b403bbc0 0x7c4ffe019c03ffc0

def z1085 : W := mkw 0x681885f80bfc443f 0x839001f803fc003f

def z1086 : W := mkw 0x40efbbb2a527dfff 0xa00bc0000003ffff

def z1087 : W := mkw 0x001004480ad80000 0x5ff43ffffffc0000

def z1088 : W := mkw 0x62ad1e586c5c89c7 0x8ca01e187c1c01c7

def z1089 : W := mkw 0x1942a1a183a15638 0x735fe1e183e3fe38

def z1090 : W := mkw 0x06255a06f402abc0 0x7c6ffe07fc03ffc0

def z1091 : W := mkw 0x07277a07f613bbc0 0x7c7ffe07ff1fffc0

def z1092 : W := mkw 0x2a0591122316e16d 0xea97d118031fe1ff

def z1093 : W := mkw 0x2a0591126116e16d 0xeaa7d118601fe1ff

def z1094 : W := mkw 0x1f277a07f523bbc8 0x7c6ffe07fc03ffc0

def z1095 : W := mkw 0x073f7a87f483bbc0 0x7c6ffe07fc03ffc0

def z1096 : W := mkw 0x480085680b6c443b 0x839001f803fc003f

def z1097 : W := mkw 0x00ffbff808c9ddb6 0xff8ffff800e3ffff

def z1098 : W := mkw 0x41004007ad6e2249 0x00700007fffc0000

def z1099 : W := mkw 0x07af7a17f403bbc4 0x7c6ffe07fc03ffc0

def z1100 : W := mkw 0x4800c74e2f4e68eb 0xeeb7df1e7f1fe1ff

def z1101 : W := mkw 0x00273a0000019980 0xfe8fff180003ffff

def z1102 : W := mkw 0x0003780550011000 0x7c6ffe07fc03fe00

def z1103 : W := mkw 0x00ef3ee80001ddb6 0xfd0ffee00003ffff

def z1104 : W := mkw 0x27277a07f407bbc5 0xfc6ffe07fc03ffc7

def z1105 : W := mkw 0x07ef7a87f403bbc0 0x7c6ffe07fc03ffc0

def z1106 : W := mkw 0x3b42e1a7e3b77679 0xfbfff1ffe3ffffff

def z1107 : W := mkw 0x07277a07f507bbc9 0xfc6ffe07fc03ffff

def z1108 : W := mkw 0x19c2e1a783a3763e 0xf35fe1e783e3fe3f

def z1109 : W := mkw 0x001bbdd80ad80000 0x7ff7fffffffc0000

def z1110 : W := mkw 0x6ae40222a527ffff 0x800800000003ffff

def z1111 : W := mkw 0x1942e1a7a7a37678 0x737fe1e7ffe3fe38

def z1112 : W := mkw 0x00091c5808480000 0x5ff43ffffffc0000

def z1113 : W := mkw 0x002fbfd80001d9a4 0xff8ffff80003ffff

def z1114 : W := mkw 0x40008578096c443f 0x839001f803fc003f

def z1115 : W := mkw 0x05fa2ee99cc91e92 0x15482ee19ce01e00

def z1116 : W := mkw 0x03077807f003b340 0x7c6ffe07fc03ffc0

def z1117 : W := mkw 0x000591104010c124 0xeaa7d118601fe1ff

def z1118 : W := mkw 0x2a04c1062306e16d 0xeab7d11e631fe1ff

def z1119 : W := mkw 0x2b05d117e316e36d 0xeaf7d11fe31fe1ff

def z1120 : W := mkw 0x00277a07f4039bc0 0x7c6ffe07fc03ffc0

def z1121 : W := mkw 0x28d885f80bdc443f 0x839001f803fc003f

def z1122 : W := mkw 0x58400222a5264efb 0x8008000000021fff

def z1123 : W := mkw 0x2f277a07f507bbc9 0x7c6ffe07fc03ffc0

def z1124 : W := mkw 0x00ffbff80859ddb6 0xff8ffff8001fffff

def z1125 : W := mkw 0x1942e1a582a17630 0x734fe1e180e3fe38

def z1126 : W := mkw 0x22051032e136875d 0xdbfc31ffe3fe1fff

def z1127 : W := mkw 0x3f42e1a7f7b77679 0x737fe1e7fffffe38

def z1128 : W := mkw 0x07266207a403bbc0 0x7c6ffe07fc03ffc0

def z1129 : W := mkw 0x1942e1a783a77639 0xf3dfe1ff83fffe3f

def z1130 : W := mkw 0x0000064aad4e0ac9 0xdffc3ffffffe1fff

def z1131 : W := mkw 0x0042a1a002815430 0x731fe1e003e3fe38

def z1132 : W := mkw 0x1142e1a780a37630 0x734fe1e780e3fe38

def z1133 : W := mkw 0x46240222a5268fdb 0x8008000000021fff

def z1134 : W := mkw 0x7b440222a527ffff 0x800800000003ffff

def z1135 : W := mkw 0x07277a07d403bb80 0x744fee079c03fe00

def z1136 : W := mkw 0x00273a00240199c0 0x7c2ffe007c03ffc0

def z1137 : W := mkw 0x00e593300001ddb6 0xa00bc0000003ffff

def z1138 : W := mkw 0x000085580a580000 0x5ff43ffffffc0000

def z1139 : W := mkw 0x1942a1a283a37638 0x731fe1e003e3fe38

def z1140 : W := mkw 0x0002202281231618 0x735fe1e783e3fe38

def z1141 : W := mkw 0x1942e1a583a17638 0x335be1e183e1fe38

def z1142 : W := mkw 0x081bfddd5ad86020 0x7ff7fffffffde000

def z1143 : W := mkw 0x0007b1100001d124 0xfa8ff1180003ffff

def z1144 : W := mkw 0x1942e1b783a3763c 0xf3dfe1ff83e3fe3f

def z1145 : W := mkw 0x0002644d08480000 0x7ff7fffffffc0000

def z1146 : W := mkw 0x073f7a17f413bbc0 0x7c6ffe07fc03ffc0

def z1147 : W := mkw 0x404226e88c691e92 0x15482ee19ce01e00

def z1148 : W := mkw 0x0027bf780001ddb6 0xff8ffff80003ffff

def z1149 : W := mkw 0x021ffddd5ad8a100 0x7ff7fffffffde000

def z1150 : W := mkw 0x07037807f4033240 0x7c6ffe07fc03fe00

def z1151 : W := mkw 0x410226698c691e92 0x15482ee19ce01e00

def z1152 : W := mkw 0x40fa2ee99ce91e92 0x15482ee19ce01e00

def z1153 : W := mkw 0x45ea2ee99c691e92 0x15482ee19ce01e00

def z1154 : W := mkw 0x000885d808480000 0x5ff43ffffffc0000

def z1155 : W := mkw 0x000a2cc808480000 0x5ff43ffffffc0000

def z1156 : W := mkw 0x00efbff91001ddb6 0xffcffff99c03ffff

def z1157 : W := mkw 0x6a05d116e736e36d 0xeab7d11e631fe1ff

def z1158 : W := mkw 0x00ffbff81849ddb6 0xff8ffff81c03ffff

def z1159 : W := mkw 0x00011c4858480000 0x5ff43ffffffc0000

def z1160 : W := mkw 0x00ef3ee800019d92 0xff8ffff80003ffff

def z1161 : W := mkw 0x0102680790033200 0x744fee079c03fe00

def z1162 : W := mkw 0x005885f80ad84430 0x039001f803fc0038

def z1163 : W := mkw 0x404085e8096c443b 0x839001f803fc003f

def z1164 : W := mkw 0x2805d1144314c12d 0xeab7d11e631fe1ff

def z1165 : W := mkw 0x2f277a17f717bbcd 0xfcfffe1fff1fffc7

def z1166 : W := mkw 0x00ffbff85ad9ddb6 0xffbffff87fffffff

def z1167 : W := mkw 0x114260a781a33618 0x735fe1e783e3fe38

def z1168 : W := mkw 0x0142e1a782837630 0x735fe1e783e3fe38

def z1169 : W := mkw 0x0000066aac4a0ed2 0xdffc3ffffffe1fff

def z1170 : W := mkw 0x1942e1a7d3a37638 0x737fe1e7ffe3fe38

def z1171 : W := mkw 0x00004206a4022ac0 0x7c6ffe07fc03ffc0

def z1172 : W := mkw 0x04273a0014019980 0x7c0ffe001c03ffc0

def z1173 : W := mkw 0x4700066aad6e2edb 0xdffc3ffffffe1fff

def z1174 : W := mkw 0x2a05d116e316e36d 0xfafff11fe31fffff

def z1175 : W := mkw 0x5900066aad6e2edb 0xdffc3ffffffe1fff

def z1176 : W := mkw 0x00efbff90081ddb6 0xffcffff980e3ffff

def z1177 : W := mkw 0x07055207f402abc0 0x7c6ffe07fc03ffc0

def z1178 : W := mkw 0x00bffddd5ad88104 0x7ff7fffffffc0000

def z1179 : W := mkw 0x47104007fffe2249 0x00700007fffc0000

def z1180 : W := mkw 0x0042e1a783a35638 0x735fe1e783e3fe38

def z1181 : W := mkw 0x59104007fffe2249 0x00700007fffc0000

def z1182 : W := mkw 0x06273a02f4039bc0 0x7c6ffe07fc03ffc0

def z1183 : W := mkw 0x001804c808c80000 0x5ff43ffffffc0000

def z1184 : W := mkw 0x5f640222a527fffb 0x800800000003ffff

def z1185 : W := mkw 0x00eeafe80001ddb6 0xf70fefe00003ffff

def z1186 : W := mkw 0x6a000222a5262edb 0x8008000000021fff

def z1187 : W := mkw 0x40efbff80c49ddb6 0xff8ffff81c03ffff

def z1188 : W := mkw 0x00eaafe800015cb2 0xff8ffff80003ffff

def z1189 : W := mkw 0x40bd1e587c5c89c7 0x8ca01e187c1c01c7

def z1190 : W := mkw 0x2a05d1177316e16d 0xeaf7d11fff1fe1ff

def z1191 : W := mkw 0x2a15d1177396e16d 0xeab7d11e631fe1ff

def z1192 : W := mkw 0x40d885f80bfc443f 0x839001f803fc003f

def z1193 : W := mkw 0x05226a07b4033ac0 0x7c6ffe07fc03ffc0

def z1194 : W := mkw 0x001b7cdd5ad80000 0x1df03efffffc0000

def z1195 : W := mkw 0x1942e1a783a37638 0xfbdff1ff83e3ffff

def z1196 : W := mkw 0x41000222a5273edb 0x800800000003ffff

def z1197 : W := mkw 0x3a45d1966396e16d 0xeab7d11e631fe1ff

def z1198 : W := mkw 0x2a1dd1966396e16d 0xeab7d11e631fe1ff

def z1199 : W := mkw 0x0102602780233610 0x714fe0e780e3fe00

def z1200 : W := mkw 0x2a04c1162316e16d 0xe297c11e031fe1ff

def z1201 : W := mkw 0x001aeddd5ad80000 0x17f02ffffffc0000

def z1202 : W := mkw 0x0010444d5ad80000 0x15702ee7fffc0000

def z1203 : W := mkw 0x2a05d116e716e36d 0xeaf7d11fff1fe1ff

def z1204 : W := mkw 0x01277a07d003bb80 0x7c6ffe07fc03ffc0

def z1205 : W := mkw 0x2205d1146214c165 0xeab7d11e631fe1ff

def z1206 : W := mkw 0x1942e1a7c3b37638 0x737fe1e7e3fffe38

def z1207 : W := mkw 0x40000222a5260edb 0x0008000000001e00

def z1208 : W := mkw 0x46251e487c4889c2 0x0c201e007c0001c0

def z1209 : W := mkw 0x00e7b3b00001ddb6 0xfb8ff1f80003ffff

def z1210 : W := mkw 0x00caa7f800015cb6 0xff8ffff80003ffff

def z1211 : W := mkw 0x2e25d9167316e16d 0xeab7d11e631fe1ff

def z1212 : W := mkw 0x1142a1a180a15630 0x314be0e180e1fe00

def z1213 : W := mkw 0x2a1ffddd5ad8e124 0xfff7ffffffffe1ff

def z1214 : W := mkw 0x584085e80be8443a 0x031001e003e00038

def z1215 : W := mkw 0x0205d1166212e164 0xeab7d11e631fe1ff

def z1216 : W := mkw 0x0000400621062049 0xeab7d11e631fe1ff

def z1217 : W := mkw 0x18efbff80281ddb6 0xff8ffff80003ffff

def z1218 : W := mkw 0x11efbff90081ddb6 0xff8ffff80003ffff

def z1219 : W := mkw 0x40c885f808684436 0x838001f800e0003f

def z1220 : W := mkw 0x0902e12783237638 0x735fe1e783e3fe38

def z1221 : W := mkw 0x05efbff91001ddb6 0xff8ffff80003ffff

def z1222 : W := mkw 0x05273a03b4039bc0 0x7c6ffe07fc03ffc0

def z1223 : W := mkw 0x001bfddd5ad80000 0x3573eee7fffc0000

def z1224 : W := mkw 0x07277a05d401bb80 0x7c4ffe019c03ffc0

def z1225 : W := mkw 0x02077a07f402abc0 0x7c6ffe07fc03ffc0

def z1226 : W := mkw 0x2f3ffddd5ad9f124 0x7ff7fffffffde000

def z1227 : W := mkw 0x2a0550066106e16d 0xeab7d11e631fe1ff

def z1228 : W := mkw 0x2aadd9166316e16d 0xeab7d11e631fe1ff

def z1229 : W := mkw 0x68000222a5264eff 0x8008000000021fff

def z1230 : W := mkw 0x1f42e1a7a7a37678 0x735fe1e783e3fe38

def z1231 : W := mkw 0x053bfddd5ad91000 0x7ff7fffffffc0000

def z1232 : W := mkw 0x3942e1b7a3b7767d 0xfbfff1ffe3ffffff

def z1233 : W := mkw 0x115bfddd5ad91000 0x7ff7fffffffc0000

def z1234 : W := mkw 0x1142e1a582a15630 0x735fe1e783e3fe38

def z1235 : W := mkw 0x05237a07d4033a80 0x7c6ffe07fc03fe00

def z1236 : W := mkw 0x00dbfddd5ad84024 0x7ff7fffffffc0000

def z1237 : W := mkw 0x1f7ffddd5ad9f120 0x7ff7fffffffde000

def z1238 : W := mkw 0x2afff9955291f124 0x2003c0000001e000

def z1239 : W := mkw 0x3b42e1a7c3b37638 0x735fe1e783e3fe38

def z1240 : W := mkw 0x1b42e1a7e3a37678 0x737fe1e7e3e3fe38

def z1241 : W := mkw 0x0067bfe80001ddb2 0xff8ffff80003ffff

def z1242 : W := mkw 0x515a2ee99ce91e92 0x15482ee19ce01e00

def z1243 : W := mkw 0x2f05d1177316e16d 0xeab7d11e631fe1ff

def z1244 : W := mkw 0x40ea2ee808691c92 0x15082ee000e01e00

def z1245 : W := mkw 0x5942e3a7a7a77efb 0xa00bc0000003ffff

def z1246 : W := mkw 0x1902602783a33618 0x735fe1e783e3fe38

def z1247 : W := mkw 0x191bfddd5ad82000 0x7ff7fffffffc0000

def z1248 : W := mkw 0x07277a057401b9c0 0x7c2ffe007c03ffc0

def z1249 : W := mkw 0x10efbff800a1ddb6 0xff8ffff800e3ffff

def z1250 : W := mkw 0x00efb9b00001d534 0xfb8ff1f80003ffff

def z1251 : W := mkw 0x185885e80be84438 0x031001e003e00038

def z1252 : W := mkw 0x280591122316c16d 0xeab7d11e631fe1ff

def z1253 : W := mkw 0x0067bbb00001ddb4 0xff8ffff80003ffff

def z1254 : W := mkw 0x2f05d116e716e36d 0xeab7d11e631fe1ff

def z1255 : W := mkw 0x2a05d1144210e124 0xeab7d11e631fe1ff

def z1256 : W := mkw 0x3b5ff9955291f124 0x2003c0000001e000

def z1257 : W := mkw 0x220550166116a14d 0xeab7d11e631fe1ff

def z1258 : W := mkw 0x1902e18783a33208 0x735fe1e783e3fe00

def z1259 : W := mkw 0x47277a27f527bfdb 0xa00bc0000003ffff

def z1260 : W := mkw 0x40c00222a5264eff 0x8008000000021fff

def z1261 : W := mkw 0x40c885f8084c4437 0x838001f8001c003f

def z1262 : W := mkw 0x1942a1a281237638 0x735fe1e783e3fe38

def z1263 : W := mkw 0x0005d1166316c16d 0xeab7d11e631fe1ff

def z1264 : W := mkw 0x1d62e9a793a37638 0x735fe1e783e3fe38

def z1265 : W := mkw 0x0047b7f80001ddb6 0xff8ffff80003ffff

def z1266 : W := mkw 0x1942e1a7a3a77679 0x737fe1e7e3fffe38

def z1267 : W := mkw 0x40ad1e580c488986 0x8c801e181c0001c7

def z1268 : W := mkw 0x001ae5dd0ad80000 0x7ff7fffffffc0000

def z1269 : W := mkw 0x784085f80bfc443f 0x839001f803fc003f

def z1270 : W := mkw 0x0102608780833200 0x714fe0e780e3fe00

def z1271 : W := mkw 0x4205546e696ea55b 0xebb7d1fe63ffe1ff

def z1272 : W := mkw 0x2a0591106314c16d 0xeab7d118631fe1ff

def z1273 : W := mkw 0x001bfddd5ad80000 0xfff7fffffffe01ff

def z1274 : W := mkw 0x0142e1a781237638 0x735fe1e783e3fe38

def z1275 : W := mkw 0x00137c4d5ad80000 0x7ff7fffffffc0000

def z1276 : W := mkw 0x07fffddd5ad9f124 0x7ff7fffffffde000

def z1277 : W := mkw 0x6a004006e7362249 0x00300006631c0000

def z1278 : W := mkw 0x1f42e1a7d3a37638 0x735fe1e783e3fe38

def z1279 : W := mkw 0x0013f9855ad80000 0x7f77ffe7fffc0000

def z1280 : W := mkw 0x001ffddd5ad8c124 0x7ff7fffffffde000

def z1281 : W := mkw 0x0842e1a703837438 0x735fe1e783e3fe38

def z1282 : W := mkw 0x00e73e680001ddb6 0xff8ffff80003ffff

def z1283 : W := mkw 0x400006688c680e92 0xdffc3ffffffe1fff

def z1284 : W := mkw 0x00ef3e780001ddb6 0xfc8ffe180003ffff

def z1285 : W := mkw 0x6a05d336e736efff 0xa00bc0000003ffff

def z1286 : W := mkw 0x00ffbff91081ddb6 0xff8ffff80003ffff

def z1287 : W := mkw 0x00ed9f780001ddb6 0xee8fdf180003ffff

def z1288 : W := mkw 0x07277a07f507bbc9 0x7c7ffe07ff1fffc0

def z1289 : W := mkw 0x000591102004c165 0xeaa7d118601fe1ff

def z1290 : W := mkw 0x3942e1b783b3763c 0x735fe1e783e3fe38

def z1291 : W := mkw 0x07277c4d5849b100 0x7ff7fffffffde000

def z1292 : W := mkw 0x2a05d55c4a58e124 0x7ff7fffffffde000

def z1293 : W := mkw 0x6f240222a527ffff 0x800800000003ffff

def z1294 : W := mkw 0x2a1dd9167316e16d 0xeab7d11e631fe1ff

def z1295 : W := mkw 0x2a1bfddd5ad82000 0x7ff7fffffffc0000

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkA : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z1,z2,z3,z4,z5,z6]),(0,[z7,z1,z2,z3,z4,z8,z5]),(0,[z9,z1,z2,z3,z4,z8,z5]),(0,[z10,z0,z1,z2,z3,z4,z5])],[(0,[z11,z1,z2,z3,z4,z8,z5]),(0,[z12,z1,z13,z2,z3,z4,z5]),(0,[z0,z14,z1,z2,z3,z4,z5]),(0,[z0,z1,z15,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z16,z5]),(0,[z0,z1,z17,z2,z3,z4,z18])],[(0,[z19,z0,z1,z20,z2,z4,z5]),(0,[z0,z1,z2,z3,z4,z21,z5]),(1,[z0,z1,z22,z3,z4,z5]),(0,[z0,z1,z23,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z24,z4,z5]),(1,[z0,z25,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z26,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z27]),(0,[z0,z1,z28,z2,z3,z4,z5])],[(0,[z12,z29,z0,z1,z2,z3,z4]),(0,[z0,z30,z1,z2,z3,z4,z5])],[(0,[z0,z1,z31,z2,z3,z4,z5]),(0,[z0,z1,z2,z32,z3,z4,z5]),(0,[z0,z1,z20,z3,z4,z33,z5]),(0,[z34,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z35,z5]),(1,[z1,z2,z36,z3,z4,z5])],[(0,[z0,z1,z2,z37,z3,z4,z5]),(0,[z12,z1,z2,z3,z4,z38,z5]),(0,[z39,z0,z1,z2,z3,z40,z5]),(0,[z12,z1,z41,z2,z3,z4,z5]),(0,[z0,z42,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z43,z4,z5]),(0,[z0,z1,z2,z44,z4,z45,z5])],[(0,[z1,z46,z2,z47,z3,z4,z5]),(0,[z48,z0,z49,z1,z2,z4,z5]),(0,[z50,z0,z1,z2,z3,z4,z5]),(0,[z0,z51,z1,z3,z4,z5,z52])]],
   [[(0,[z53,z0,z1,z54,z2,z3,z5]),(0,[z55,z0,z56,z1,z3,z4,z5]),(0,[z12,z48,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z57,z3,z4,z5]),(0,[z0,z1,z58,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z59,z4,z5])],[(0,[z0,z1,z2,z3,z4,z60,z5])],[(0,[z0,z1,z61,z2,z3,z4,z5]),(0,[z62,z12,z1,z2,z3,z4,z5]),(0,[z63,z0,z56,z1,z3,z4,z5]),(0,[z0,z64,z1,z2,z3,z4,z5])],[(0,[z0,z1,z2,z65,z3,z4,z5]),(0,[z1,z2,z66,z3,z4,z8,z5]),(0,[z0,z1,z2,z3,z4,z67,z5]),(0,[z29,z0,z68,z2,z3,z4,z5]),(1,[z0,z49,z2,z69,z4,z5]),(0,[z0,z1,z2,z70,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z71,z18]),(0,[z0,z1,z2,z3,z4,z72,z5]),(0,[z73,z0,z1,z2,z3,z4,z74])],[(0,[z75,z0,z56,z1,z3,z4,z5]),(0,[z0,z1,z2,z76,z3,z4,z5]),(0,[z12,z1,z2,z3,z77,z4,z5]),(0,[z78,z1,z2,z3,z4,z8,z5]),(0,[z0,z1,z68,z2,z26,z4,z5]),(0,[z50,z0,z2,z79,z3,z4,z5]),(0,[z0,z1,z80,z2,z3,z81,z5])],[(0,[z82,z0,z54,z2,z3,z4,z5]),(0,[z82,z1,z2,z3,z4,z8,z5]),(0,[z0,z1,z2,z3,z83,z4,z5]),(0,[z84,z0,z1,z2,z3,z4,z5]),(0,[z0,z85,z1,z2,z3,z4,z5]),(0,[z0,z1,z86,z2,z87,z4,z5]),(0,[z0,z1,z17,z3,z4,z33,z5])],[(0,[z55,z0,z1,z46,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z88]),(0,[z0,z89,z1,z2,z3,z4,z5])],[(0,[z90,z39,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z91,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z92]),(0,[z0,z1,z2,z3,z4,z93,z5]),(0,[z0,z1,z2,z3,z4,z94,z5]),(0,[z0,z1,z2,z44,z4,z74,z5]),(1,[z0,z1,z2,z95,z4,z5])]],
   [[(0,[z96,z0,z1,z2,z3,z4,z5]),(0,[z97,z1,z2,z3,z4,z8,z5])],[(1,[z0,z98,z1,z2,z4,z5]),(0,[z99,z0,z1,z2,z3,z4,z5]),(0,[z0,z100,z1,z2,z3,z4,z5]),(0,[z101,z12,z1,z2,z3,z4,z5]),(0,[z12,z1,z2,z3,z44,z4,z5]),(0,[z0,z1,z2,z3,z4,z102,z5]),(0,[z0,z1,z2,z3,z4,z5,z103]),(0,[z0,z1,z86,z2,z66,z4,z5]),(0,[z0,z104,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z105,z4,z74,z5])],[(0,[z106,z0,z1,z2,z3,z4,z5]),(0,[z75,z0,z1,z46,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z107,z5]),(0,[z0,z1,z2,z108,z3,z4,z5]),(0,[z0,z1,z2,z109,z3,z4,z5]),(0,[z0,z1,z2,z3,z110,z4,z5]),(0,[z0,z2,z79,z3,z4,z111,z5]),(0,[z0,z2,z3,z112,z4,z113,z5]),(1,[z0,z1,z2,z114,z4,z5]),(0,[z0,z1,z2,z115,z3,z4,z5])],[(0,[z116,z0,z1,z2,z3,z4,z5]),(0,[z0,z117,z68,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z118]),(0,[z119,z0,z1,z2,z3,z4,z5]),(0,[z120,z0,z1,z2,z3,z4,z5]),(0,[z0,z121,z1,z2,z3,z4,z5])],[(0,[z122,z1,z2,z3,z4,z8,z5]),(0,[z123,z0,z1,z2,z3,z4,z5]),(0,[z0,z124,z1,z2,z3,z4,z5]),(1,[z0,z1,z17,z3,z4,z125])],[(1,[z75,z1,z47,z3,z4,z5]),(0,[z12,z55,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z126,z3,z4,z5])],[(0,[z127,z0,z1,z2,z3,z4,z5]),(0,[z78,z12,z1,z2,z3,z4,z5]),(0,[z0,z2,z79,z3,z112,z4,z5]),(0,[z128,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z129,z81,z4,z5])],[(0,[z0,z1,z130,z2,z3,z4,z5]),(0,[z131,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z132,z5]),(0,[z0,z1,z133,z2,z3,z4,z5]),(0,[z0,z1,z2,z134,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z135,z5]),(0,[z0,z1,z2,z3,z4,z5,z136]),(0,[z7,z0,z137,z1,z2,z3,z4]),(0,[z0,z117,z1,z80,z3,z4,z5]),(0,[z63,z0,z1,z17,z3,z4,z5]),(0,[z0,z138,z1,z2,z3,z4,z5])]],
   [[(0,[z90,z50,z0,z1,z2,z3,z5]),(0,[z1,z2,z3,z4,z139,z8,z5]),(0,[z1,z2,z3,z140,z4,z8,z5]),(0,[z141,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z142]),(0,[z143,z0,z1,z2,z3,z4,z5])],[(0,[z82,z0,z11,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z144,z5]),(0,[z0,z2,z3,z4,z5,z145,z146]),(0,[z0,z1,z2,z3,z4,z5,z147])],[(0,[z1,z2,z3,z4,z8,z5,z148]),(0,[z0,z1,z2,z3,z149,z4,z5]),(0,[z0,z117,z1,z86,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z150]),(0,[z73,z0,z1,z2,z4,z5,z146])],[(0,[z151,z0,z11,z2,z3,z4,z5]),(0,[z152,z0,z1,z2,z3,z4,z5]),(0,[z19,z0,z153,z1,z2,z4,z5]),(0,[z0,z1,z154,z2,z3,z4,z5]),(0,[z12,z1,z2,z91,z3,z4,z5]),(0,[z12,z1,z2,z3,z4,z5,z92]),(0,[z0,z155,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z156,z3,z44,z5])],[(0,[z0,z157,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z158,z4,z5]),(0,[z1,z2,z105,z3,z4,z8,z5]),(0,[z0,z117,z1,z2,z3,z4,z5]),(0,[z159,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z160])],[(0,[z0,z1,z2,z3,z4,z161,z5]),(0,[z0,z1,z162,z2,z3,z4,z5]),(0,[z163,z0,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z38,z8,z5]),(0,[z0,z1,z2,z3,z4,z164,z5])],[(0,[z165,z0,z1,z41,z2,z3,z5]),(0,[z0,z1,z2,z3,z4,z5,z166])],[(0,[z167,z0,z1,z2,z3,z4,z5])]],
   [[(0,[z0,z49,z54,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z168,z5]),(0,[z0,z49,z1,z2,z4,z74,z5]),(0,[z0,z1,z2,z3,z169,z4,z5]),(0,[z63,z0,z1,z3,z4,z5,z18]),(0,[z0,z1,z2,z170,z3,z4,z5])],[(0,[z0,z1,z171,z2,z3,z4,z5]),(1,[z0,z1,z3,z4,z172,z5]),(1,[z1,z2,z3,z4,z60,z5])],[(0,[z0,z1,z2,z3,z4,z173,z5]),(0,[z82,z39,z1,z2,z3,z4,z5]),(0,[z75,z0,z117,z1,z3,z4,z5]),(0,[z0,z1,z2,z3,z174,z4,z5]),(0,[z39,z1,z2,z3,z4,z8,z5]),(0,[z0,z1,z3,z4,z5,z175,z146])],[(1,[z53,z0,z1,z2,z3,z5]),(0,[z176,z0,z1,z54,z2,z3,z4]),(0,[z29,z7,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z177,z4,z5])],[(0,[z0,z1,z2,z178,z3,z4,z5]),(0,[z179,z0,z1,z2,z3,z4,z5]),(0,[z49,z1,z2,z3,z4,z8,z5]),(0,[z1,z2,z3,z4,z113,z8,z5]),(0,[z0,z1,z180,z2,z3,z4,z5]),(0,[z0,z1,z2,z181,z3,z4,z5]),(0,[z182,z0,z1,z2,z3,z4,z5])],[(0,[z1,z2,z3,z4,z183,z8,z5]),(0,[z0,z56,z1,z80,z3,z4,z5])],[(0,[z55,z0,z1,z47,z3,z4,z5]),(0,[z50,z0,z2,z3,z4,z111,z5]),(0,[z0,z1,z20,z3,z4,z125,z5]),(0,[z0,z1,z2,z156,z3,z184,z5]),(0,[z73,z0,z1,z2,z105,z4,z5])],[(0,[z0,z1,z2,z3,z4,z185,z5]),(0,[z0,z56,z2,z186,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z187]),(0,[z0,z1,z188,z2,z3,z4,z5])]],
   [[(1,[z0,z189,z2,z3,z4,z5]),(0,[z12,z117,z1,z2,z3,z4,z5]),(0,[z0,z56,z1,z86,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z190,z5]),(0,[z191,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z192,z5])],[(0,[z151,z1,z54,z2,z3,z4,z5]),(1,[z0,z1,z3,z193,z4,z5])],[(0,[z0,z1,z54,z2,z3,z4,z5]),(0,[z75,z0,z1,z47,z3,z4,z5]),(0,[z0,z56,z1,z2,z3,z4,z5]),(1,[z0,z1,z2,z194,z4,z5]),(0,[z195,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z196,z2,z3,z5,z18]),(0,[z0,z1,z2,z3,z4,z5,z146])],[(0,[z1,z2,z3,z4,z197,z8,z5]),(0,[z1,z86,z2,z3,z4,z8,z5]),(0,[z0,z68,z2,z186,z3,z4,z5]),(0,[z0,z198,z1,z2,z3,z4,z5]),(0,[z0,z25,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z4,z5,z199,z200])],[(0,[z0,z1,z2,z3,z201,z4,z5]),(0,[z0,z49,z11,z2,z3,z4,z5]),(0,[z39,z0,z202,z2,z3,z4,z5]),(1,[z0,z203,z2,z3,z4,z5]),(0,[z204,z0,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z205,z52]),(0,[z0,z1,z206,z2,z3,z4,z5]),(1,[z0,z2,z3,z4,z5,z207]),(0,[z0,z1,z17,z2,z3,z4,z125]),(0,[z208,z0,z1,z2,z3,z4,z5])],[(0,[z1,z2,z3,z40,z4,z8,z5]),(0,[z209,z1,z2,z3,z4,z8,z5]),(1,[z29,z0,z2,z3,z4,z52]),(0,[z210,z0,z1,z2,z3,z4,z5])],[(0,[z211,z0,z1,z2,z3,z4,z5]),(0,[z210,z1,z2,z105,z3,z4,z5])],[(1,[z0,z198,z2,z3,z4,z5])]],
   [[(0,[z12,z1,z2,z178,z3,z4,z5]),(0,[z0,z1,z212,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z213,z4,z5]),(0,[z0,z198,z2,z3,z4,z33,z5]),(0,[z0,z1,z196,z2,z3,z4,z5])],[(0,[z0,z1,z214,z2,z3,z4,z5]),(0,[z90,z0,z1,z2,z3,z38,z5]),(0,[z0,z215,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z156,z3,z45,z5]),(0,[z216,z0,z2,z3,z4,z5,z200]),(1,[z0,z1,z2,z3,z77,z184])],[(1,[z0,z202,z2,z3,z4,z5]),(1,[z12,z1,z2,z3,z4,z5])],[(1,[z151,z54,z2,z3,z4,z5]),(1,[z0,z217,z1,z3,z4,z5]),(0,[z1,z2,z178,z3,z4,z8,z5]),(1,[z0,z1,z218,z3,z4,z5])],[(0,[z90,z0,z1,z2,z3,z4,z5]),(0,[z219,z0,z1,z2,z3,z4,z5]),(0,[z29,z0,z56,z2,z3,z4,z5]),(0,[z0,z220,z1,z2,z3,z4,z5]),(0,[z0,z1,z221,z2,z3,z4,z5]),(0,[z0,z1,z3,z4,z5,z147,z200])],[(0,[z0,z222,z1,z2,z3,z4,z5]),(1,[z0,z1,z223,z2,z4,z5]),(0,[z0,z1,z2,z3,z224,z4,z5])],[(0,[z12,z1,z54,z2,z3,z4,z5]),(0,[z12,z1,z2,z3,z4,z5,z146]),(0,[z0,z121,z2,z3,z112,z4,z5]),(0,[z0,z1,z2,z3,z4,z225,z5])],[(0,[z0,z1,z2,z3,z226,z4,z5]),(0,[z0,z1,z2,z227,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z228])]],
   [[(0,[z0,z1,z2,z229,z3,z4,z5]),(0,[z230,z0,z1,z2,z3,z4,z5]),(0,[z1,z2,z156,z3,z4,z8,z5]),(0,[z0,z1,z2,z231,z3,z4,z5]),(0,[z0,z1,z41,z80,z3,z4,z5]),(0,[z0,z1,z3,z4,z33,z5,z18]),(0,[z73,z0,z1,z2,z44,z4,z5])],[(0,[z0,z202,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z87,z4,z8,z5]),(0,[z0,z1,z68,z2,z3,z232,z5]),(0,[z0,z1,z2,z3,z5,z233,z52]),(0,[z0,z1,z234,z2,z3,z4,z5]),(0,[z0,z235,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z199])],[(0,[z0,z98,z1,z54,z2,z4,z5]),(0,[z82,z1,z2,z3,z4,z38,z5]),(0,[z9,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z236,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z237,z5]),(0,[z0,z2,z3,z112,z4,z111,z5]),(0,[z0,z1,z2,z3,z4,z5,z18]),(0,[z0,z1,z2,z4,z5,z238,z18]),(0,[z0,z1,z2,z3,z4,z239,z5]),(0,[z240,z0,z1,z2,z3,z4,z5])],[(1,[z82,z11,z2,z3,z4,z5]),(0,[z117,z1,z2,z3,z4,z8,z5]),(0,[z0,z1,z2,z241,z3,z4,z5]),(0,[z0,z1,z242,z2,z3,z4,z5])],[(0,[z243,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z244,z3,z4,z5]),(0,[z0,z121,z1,z2,z3,z33,z5]),(0,[z0,z1,z66,z3,z4,z125,z5]),(0,[z0,z1,z2,z3,z4,z5,z245])],[(0,[z246,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z247,z4,z5])],[(0,[z0,z1,z248,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z249,z4,z5]),(0,[z0,z1,z250,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z251,z4,z5])],[(0,[z55,z0,z252,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z253]),(0,[z12,z50,z1,z2,z3,z4,z5]),(1,[z12,z1,z2,z3,z4,z92]),(0,[z0,z1,z2,z81,z4,z254,z5])]],
   [[(0,[z0,z98,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z255,z5]),(0,[z0,z1,z2,z3,z4,z4,z5]),(0,[z0,z1,z79,z3,z43,z4,z5]),(0,[z0,z256,z1,z2,z4,z5,z52]),(0,[z257,z0,z1,z2,z3,z4,z5])],[(0,[z50,z0,z68,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z258,z4,z5]),(1,[z0,z137,z2,z3,z4,z111]),(1,[z0,z2,z3,z4,z259,z5])],[(0,[z0,z1,z2,z47,z3,z4,z5]),(0,[z0,z1,z260,z2,z3,z4,z5]),(0,[z0,z261,z1,z2,z3,z4,z5]),(0,[z0,z1,z262,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z263]),(0,[z0,z1,z2,z264,z3,z4,z5]),(0,[z0,z1,z2,z3,z95,z4,z5])],[(0,[z0,z1,z2,z3,z265,z4,z5]),(1,[z0,z1,z266,z3,z4,z5]),(0,[z121,z1,z2,z3,z4,z8,z5]),(0,[z0,z1,z267,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z268,z5]),(0,[z0,z1,z2,z3,z4,z259,z5]),(0,[z63,z0,z1,z2,z3,z4,z18]),(0,[z0,z1,z2,z3,z77,z4,z5]),(1,[z0,z1,z269,z3,z4,z5])],[(0,[z39,z0,z270,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z271]),(0,[z0,z1,z20,z2,z4,z74,z5])],[(0,[z0,z1,z272,z2,z3,z4,z5]),(0,[z0,z273,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z175]),(0,[z0,z1,z2,z3,z4,z5,z274]),(0,[z165,z0,z1,z2,z3,z4,z5]),(0,[z0,z275,z1,z2,z3,z4,z5])],[(0,[z12,z1,z2,z3,z4,z5,z18]),(0,[z1,z2,z3,z4,z8,z5,z5]),(0,[z0,z1,z3,z112,z4,z172,z5]),(1,[z276,z1,z2,z3,z4,z5])],[(0,[z0,z277,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z278,z5]),(0,[z0,z1,z2,z3,z4,z125,z5]),(0,[z0,z1,z2,z3,z77,z4,z184])]],
   [[(0,[z0,z54,z2,z3,z4,z5,z52]),(0,[z0,z1,z2,z3,z279,z4,z5]),(0,[z280,z12,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z281,z4,z5]),(0,[z0,z1,z2,z3,z4,z282,z5]),(0,[z0,z1,z2,z3,z4,z283,z5]),(0,[z0,z1,z2,z3,z44,z4,z5])],[(0,[z151,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z284]),(0,[z0,z1,z2,z3,z285,z4,z5]),(0,[z0,z286,z1,z2,z3,z4,z5]),(0,[z0,z56,z2,z3,z4,z111,z5]),(0,[z165,z0,z1,z2,z3,z4,z184])],[(0,[z0,z0,z1,z2,z3,z4,z5]),(0,[z176,z0,z1,z2,z3,z4,z5]),(1,[z0,z270,z2,z3,z4,z5]),(0,[z0,z49,z1,z2,z79,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z287]),(0,[z165,z0,z1,z2,z288,z3,z5])],[(0,[z73,z1,z2,z3,z4,z8,z5]),(0,[z0,z1,z2,z289,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z290,z5]),(0,[z0,z2,z3,z4,z111,z5,z52]),(0,[z0,z1,z2,z3,z291,z4,z5]),(0,[z0,z1,z2,z105,z4,z45,z5])],[(0,[z0,z1,z2,z292,z3,z4,z5]),(0,[z293,z12,z1,z2,z3,z4,z5]),(1,[z294,z0,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z4,z295,z5]),(0,[z0,z1,z2,z156,z44,z4,z5])],[(0,[z0,z1,z2,z3,z296,z4,z5]),(0,[z0,z56,z2,z3,z112,z4,z5]),(0,[z0,z68,z2,z3,z4,z111,z5]),(1,[z0,z1,z2,z3,z297,z5]),(0,[z0,z1,z2,z3,z298,z4,z5]),(0,[z0,z1,z223,z2,z4,z5,z18]),(0,[z0,z1,z3,z44,z193,z4,z5]),(1,[z0,z2,z3,z4,z5,z145])],[(0,[z0,z1,z2,z299,z3,z4,z5]),(0,[z12,z1,z2,z47,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z300,z5]),(0,[z0,z1,z2,z301,z3,z4,z5]),(0,[z294,z0,z1,z2,z3,z5,z52]),(1,[z302,z1,z2,z3,z4,z5]),(0,[z73,z0,z1,z20,z2,z4,z5])],[(0,[z0,z1,z2,z3,z303,z4,z5]),(0,[z304,z0,z1,z2,z3,z4,z5])]],
   [[(0,[z151,z82,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z305,z3,z4,z5]),(0,[z1,z2,z79,z3,z4,z8,z5]),(0,[z0,z1,z2,z3,z306,z4,z5]),(0,[z0,z1,z2,z3,z4,z307,z5])],[(0,[z0,z1,z2,z3,z4,z308,z5]),(0,[z0,z68,z2,z3,z112,z4,z5]),(0,[z0,z1,z218,z79,z3,z4,z5]),(0,[z309,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z310])],[(0,[z0,z1,z2,z311,z3,z4,z5]),(0,[z0,z1,z2,z312,z3,z4,z5]),(0,[z1,z313,z2,z3,z4,z8,z5]),(0,[z0,z1,z2,z3,z4,z5,z314]),(0,[z0,z121,z1,z2,z3,z44,z5]),(1,[z0,z1,z2,z4,z5,z315]),(0,[z0,z1,z2,z3,z4,z5,z316]),(0,[z317,z0,z1,z2,z3,z4,z5])],[(0,[z12,z1,z2,z3,z4,z125,z5]),(0,[z1,z2,z3,z4,z8,z5,z92]),(0,[z50,z318,z1,z2,z3,z4,z5]),(0,[z0,z51,z1,z2,z3,z4,z5]),(0,[z319,z1,z2,z3,z4,z5,z146])],[(0,[z0,z1,z2,z320,z3,z4,z5]),(0,[z0,z321,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z322,z5]),(0,[z1,z2,z3,z4,z8,z8,z5]),(0,[z0,z1,z2,z3,z4,z5,z200])],[(0,[z0,z1,z2,z3,z4,z5,z323]),(0,[z73,z12,z1,z2,z3,z4,z5]),(0,[z324,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z325,z3,z4,z5]),(1,[z0,z1,z20,z87,z4,z5]),(0,[z0,z1,z2,z326,z3,z4,z5])],[(0,[z12,z0,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z77,z4,z8,z5]),(0,[z327,z0,z1,z2,z3,z4,z5])],[(0,[z12,z1,z2,z105,z3,z4,z5]),(0,[z0,z1,z2,z3,z328,z4,z5]),(0,[z0,z1,z2,z3,z4,z329,z5]),(0,[z0,z1,z20,z3,z87,z4,z5]),(0,[z0,z1,z221,z3,z44,z4,z5]),(1,[z0,z1,z2,z330,z3,z5])]],
   [[(0,[z0,z1,z2,z3,z4,z331,z5]),(0,[z0,z1,z2,z3,z4,z332,z5]),(0,[z0,z1,z41,z2,z3,z81,z5])],[(0,[z0,z1,z2,z3,z333,z4,z5]),(0,[z39,z0,z1,z2,z3,z38,z5]),(0,[z334,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z335,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z336]),(0,[z165,z0,z1,z2,z3,z5,z200])],[(0,[z0,z217,z1,z54,z3,z4,z5]),(0,[z48,z0,z1,z2,z178,z4,z5]),(0,[z1,z2,z3,z40,z4,z38,z5]),(0,[z0,z49,z1,z2,z3,z4,z5]),(0,[z0,z49,z1,z2,z4,z45,z5]),(0,[z165,z0,z1,z2,z156,z3,z5])],[(0,[z0,z1,z2,z3,z337,z4,z5]),(0,[z0,z137,z54,z2,z3,z4,z5]),(0,[z0,z338,z1,z2,z3,z4,z5]),(0,[z0,z339,z1,z2,z3,z4,z5]),(0,[z340,z0,z1,z2,z3,z4,z5]),(1,[z0,z1,z341,z2,z4,z5]),(1,[z48,z1,z2,z342,z4,z5]),(0,[z0,z343,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z344,z3,z4,z5]),(1,[z0,z1,z41,z3,z33,z5]),(0,[z0,z1,z2,z3,z4,z74,z5])],[(0,[z0,z217,z1,z2,z3,z4,z5]),(0,[z39,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z345,z4,z5]),(0,[z0,z346,z1,z2,z3,z4,z5]),(0,[z50,z0,z1,z2,z3,z45,z5]),(0,[z0,z1,z2,z3,z347,z4,z5]),(0,[z0,z1,z348,z2,z3,z4,z5])],[(0,[z12,z82,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z349,z4,z5]),(0,[z0,z1,z2,z3,z350,z4,z5]),(0,[z0,z121,z1,z2,z3,z184,z5]),(0,[z0,z1,z2,z3,z4,z5,z351]),(0,[z0,z1,z2,z3,z352,z4,z5])],[(0,[z11,z1,z54,z2,z3,z4,z5]),(0,[z0,z54,z2,z79,z3,z4,z5]),(0,[z353,z0,z1,z2,z3,z4,z5]),(0,[z12,z1,z2,z3,z4,z45,z5]),(0,[z0,z1,z66,z3,z4,z33,z5])],[(0,[z0,z1,z80,z66,z3,z4,z5]),(0,[z0,z1,z41,z3,z4,z125,z5]),(0,[z0,z1,z2,z354,z3,z4,z5])]],
   [[(0,[z55,z1,z46,z2,z3,z4,z5]),(0,[z48,z1,z2,z3,z4,z8,z5]),(0,[z12,z1,z2,z3,z4,z5,z200]),(0,[z0,z1,z2,z3,z4,z5,z355]),(0,[z0,z356,z1,z2,z3,z4,z5])],[(0,[z12,z151,z1,z2,z3,z4,z5]),(0,[z0,z1,z130,z54,z2,z3,z5]),(0,[z55,z0,z117,z1,z3,z4,z5]),(0,[z1,z2,z357,z3,z4,z8,z5]),(0,[z0,z1,z22,z3,z112,z4,z5])],[(1,[z0,z1,z2,z3,z4,z5]),(0,[z0,z358,z1,z2,z3,z4,z5])],[(0,[z359,z0,z1,z2,z3,z4,z5]),(0,[z48,z0,z1,z20,z2,z4,z5]),(0,[z63,z0,z117,z1,z3,z4,z5]),(0,[z0,z1,z2,z4,z5,z315,z52]),(0,[z0,z360,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z361,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z362])],[(0,[z0,z1,z2,z363,z3,z4,z5]),(0,[z0,z1,z364,z2,z3,z4,z5]),(0,[z365,z0,z1,z2,z3,z4,z5])],[(0,[z0,z366,z1,z2,z3,z4,z5]),(0,[z0,z1,z367,z2,z3,z4,z5]),(0,[z50,z0,z1,z2,z3,z113,z5]),(0,[z50,z0,z1,z2,z3,z81,z5]),(0,[z0,z1,z368,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z369,z4,z5]),(0,[z12,z49,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z370]),(0,[z0,z1,z68,z2,z194,z4,z5]),(0,[z0,z1,z2,z194,z3,z4,z5]),(0,[z0,z153,z1,z2,z4,z45,z5]),(0,[z0,z1,z41,z2,z3,z33,z5]),(0,[z0,z1,z2,z288,z4,z45,z5]),(0,[z0,z371,z1,z2,z3,z4,z5]),(0,[z372,z0,z1,z2,z3,z4,z5])],[(0,[z209,z0,z1,z2,z3,z4,z5]),(0,[z12,z1,z2,z3,z4,z74,z5]),(0,[z0,z1,z2,z3,z373,z4,z5]),(0,[z374,z0,z1,z2,z3,z4,z5])]],
   [[(0,[z375,z0,z1,z2,z3,z4,z5]),(0,[z0,z121,z1,z2,z3,z45,z5])],[(1,[z55,z1,z46,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z376]),(0,[z0,z1,z2,z3,z4,z33,z5]),(0,[z0,z1,z2,z3,z4,z377,z5]),(1,[z1,z2,z3,z4,z5,z310]),(1,[z0,z1,z2,z378,z4,z5])],[(0,[z0,z1,z2,z3,z4,z379,z5]),(0,[z1,z2,z3,z342,z4,z8,z5]),(0,[z380,z0,z1,z2,z3,z4,z5]),(0,[z50,z0,z56,z2,z3,z4,z5]),(0,[z0,z1,z2,z381,z3,z4,z5])],[],[(0,[z302,z137,z1,z2,z3,z4,z5]),(0,[z0,z382,z1,z2,z3,z4,z5])],[(0,[z383,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z233]),(1,[z0,z1,z2,z129,z4,z5]),(0,[z0,z1,z384,z2,z3,z4,z5])],[(0,[z1,z2,z3,z81,z4,z8,z5]),(0,[z0,z56,z1,z3,z4,z33,z5]),(0,[z0,z1,z385,z2,z3,z4,z5]),(0,[z0,z1,z2,z386,z3,z4,z5]),(0,[z0,z1,z80,z3,z81,z4,z5]),(0,[z63,z0,z1,z2,z3,z4,z125])],[(0,[z387,z0,z1,z2,z3,z4,z5]),(0,[z0,z153,z1,z2,z4,z74,z5]),(0,[z0,z1,z2,z288,z4,z74,z5]),(0,[z0,z1,z388,z2,z3,z4,z5])]],
   [[(0,[z0,z1,z2,z3,z389,z4,z5]),(0,[z390,z0,z1,z2,z3,z4,z5]),(0,[z0,z391,z1,z2,z3,z4,z5]),(0,[z372,z1,z2,z3,z4,z5,z200])],[(0,[z0,z1,z2,z3,z4,z197,z5]),(0,[z0,z1,z392,z2,z3,z4,z5]),(0,[z0,z49,z1,z2,z69,z4,z5]),(0,[z0,z121,z1,z2,z3,z113,z5]),(0,[z0,z121,z1,z2,z3,z81,z5]),(0,[z0,z1,z2,z3,z4,z5,z207]),(0,[z0,z1,z2,z156,z4,z5,z146]),(0,[z393,z0,z1,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z394,z4,z5]),(0,[z395,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z297,z4,z5]),(0,[z0,z1,z396,z2,z3,z4,z5]),(0,[z0,z1,z2,z397,z3,z4,z5])],[(0,[z0,z1,z2,z3,z4,z5,z398]),(0,[z0,z1,z2,z3,z4,z399,z5]),(0,[z50,z0,z1,z2,z3,z33,z5]),(0,[z0,z1,z2,z3,z4,z5,z400]),(1,[z0,z104,z2,z3,z4,z5]),(0,[z0,z1,z2,z401,z3,z4,z5]),(0,[z319,z0,z1,z2,z3,z4,z5])],[(0,[z402,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z403]),(0,[z0,z1,z2,z3,z404,z4,z5]),(0,[z0,z1,z405,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z4,z406,z5]),(0,[z12,z1,z2,z79,z3,z4,z5]),(0,[z12,z1,z2,z3,z4,z33,z5]),(0,[z407,z0,z1,z2,z3,z4,z5]),(1,[z1,z2,z3,z352,z4,z5]),(0,[z0,z408,z1,z2,z3,z4,z5])],[(0,[z0,z409,z1,z2,z3,z4,z5])],[(0,[z55,z0,z1,z66,z3,z4,z5]),(0,[z0,z1,z2,z3,z410,z4,z5]),(0,[z12,z1,z80,z2,z3,z4,z5]),(0,[z1,z2,z3,z44,z4,z8,z5]),(0,[z0,z1,z2,z3,z411,z4,z5])]],
   [[(0,[z280,z0,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z112,z4,z8,z5]),(0,[z0,z1,z412,z2,z3,z4,z5]),(0,[z413,z0,z1,z2,z3,z4,z5])],[(0,[z0,z1,z341,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z414]),(0,[z0,z1,z2,z415,z3,z4,z5]),(0,[z137,z1,z2,z3,z4,z8,z5]),(0,[z0,z49,z2,z3,z4,z111,z5]),(0,[z63,z0,z1,z66,z3,z4,z5]),(0,[z0,z2,z3,z4,z5,z416,z200])],[(0,[z0,z1,z2,z3,z417,z4,z5]),(0,[z12,z29,z1,z2,z3,z4,z5]),(0,[z418,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z419,z3,z4,z5]),(1,[z0,z1,z2,z3,z420,z5]),(0,[z0,z1,z2,z3,z4,z421,z5]),(0,[z0,z1,z2,z330,z3,z5,z146])],[(0,[z0,z1,z2,z3,z4,z422,z5]),(0,[z75,z0,z1,z66,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z423,z5]),(0,[z0,z1,z2,z3,z4,z424,z5]),(0,[z1,z2,z3,z4,z45,z8,z5]),(1,[z1,z2,z3,z4,z5,z362]),(0,[z0,z1,z2,z3,z4,z5,z425])],[(0,[z0,z54,z2,z3,z112,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z426]),(0,[z0,z1,z2,z357,z3,z4,z5]),(0,[z0,z1,z2,z427,z3,z4,z5]),(0,[z0,z1,z269,z2,z3,z4,z5]),(0,[z0,z1,z2,z378,z4,z5,z200])],[(0,[z428,z0,z1,z2,z3,z4,z5]),(0,[z0,z189,z1,z2,z3,z4,z5]),(0,[z62,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z429,z3,z4,z5]),(0,[z7,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z430]),(0,[z0,z49,z2,z3,z112,z4,z5]),(0,[z0,z2,z3,z4,z259,z33,z5]),(0,[z73,z0,z1,z2,z288,z4,z5]),(0,[z0,z1,z2,z156,z105,z4,z5])],[(0,[z0,z1,z2,z431,z3,z4,z5]),(0,[z0,z1,z2,z432,z3,z4,z5]),(0,[z12,z1,z2,z3,z394,z4,z5]),(0,[z1,z2,z3,z4,z8,z5,z18]),(0,[z433,z0,z1,z2,z3,z4,z5]),(0,[z0,z434,z1,z2,z3,z4,z5]),(0,[z0,z1,z20,z2,z4,z45,z5]),(0,[z0,z1,z2,z435,z3,z4,z5])],[(0,[z39,z1,z54,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z436,z4,z5]),(0,[z437,z0,z1,z2,z3,z4,z5]),(0,[z276,z0,z1,z2,z3,z4,z5]),(0,[z73,z0,z1,z86,z2,z4,z5]),(0,[z0,z1,z438,z2,z3,z4,z5]),(0,[z165,z0,z1,z354,z3,z4,z5]),(1,[z165,z0,z1,z2,z3,z200])]],
   [[(1,[z12,z13,z2,z3,z4,z5]),(0,[z439,z0,z1,z2,z3,z4,z5]),(0,[z0,z49,z1,z2,z87,z4,z5]),(0,[z440,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z441,z3,z4,z5])],[(0,[z442,z0,z1,z2,z3,z4,z5]),(0,[z0,z117,z1,z3,z4,z125,z5]),(0,[z0,z1,z2,z443,z3,z4,z5]),(0,[z0,z1,z41,z3,z4,z33,z5]),(0,[z0,z1,z2,z444,z3,z4,z5])],[(1,[z19,z1,z2,z178,z4,z5]),(0,[z0,z256,z1,z2,z3,z4,z5]),(1,[z0,z1,z3,z4,z5,z175])],[(0,[z0,z1,z2,z3,z4,z445,z5]),(0,[z0,z1,z446,z2,z3,z4,z5])],[(0,[z101,z0,z1,z2,z3,z4,z5]),(0,[z0,z49,z1,z2,z66,z4,z5]),(0,[z447,z0,z1,z2,z3,z4,z5]),(1,[z0,z448,z2,z3,z4,z5]),(0,[z216,z0,z1,z2,z3,z4,z5])],[(0,[z1,z2,z288,z3,z4,z8,z5]),(0,[z0,z1,z2,z3,z4,z5,z315]),(0,[z73,z0,z1,z2,z3,z4,z5])],[(0,[z0,z1,z449,z2,z3,z4,z5]),(1,[z0,z1,z3,z43,z4,z5]),(0,[z0,z1,z17,z2,z3,z4,z5]),(0,[z0,z1,z2,z4,z74,z5,z146])],[(1,[z0,z56,z186,z3,z4,z5]),(0,[z0,z1,z218,z2,z3,z4,z5]),(0,[z0,z1,z41,z2,z3,z184,z5])]],
   [[(0,[z0,z1,z2,z3,z4,z5,z450])],[(0,[z78,z0,z1,z2,z3,z4,z5]),(0,[z75,z55,z1,z2,z3,z4,z5]),(0,[z0,z1,z341,z2,z47,z4,z5]),(0,[z0,z1,z266,z3,z342,z4,z5]),(0,[z0,z1,z2,z3,z4,z139,z5]),(0,[z0,z1,z68,z2,z3,z297,z5]),(0,[z50,z0,z1,z2,z3,z44,z5]),(0,[z0,z1,z2,z3,z451,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z452]),(1,[z0,z1,z2,z105,z4,z74])],[(0,[z82,z0,z1,z2,z3,z4,z5]),(1,[z0,z1,z86,z66,z4,z5]),(1,[z0,z1,z221,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z184,z5])],[(0,[z0,z1,z453,z2,z3,z4,z5]),(0,[z1,z68,z2,z3,z4,z8,z5]),(0,[z0,z1,z2,z112,z4,z144,z5]),(0,[z0,z1,z2,z454,z3,z4,z5])],[(1,[z0,z1,z455,z2,z4,z5]),(0,[z55,z0,z189,z2,z3,z4,z5]),(0,[z55,z1,z2,z3,z4,z8,z5]),(0,[z0,z1,z2,z3,z456,z4,z5]),(1,[z7,z1,z2,z3,z4,z8]),(0,[z0,z1,z2,z3,z4,z5,z457]),(0,[z165,z0,z1,z80,z2,z3,z5]),(0,[z0,z1,z2,z3,z458,z4,z5])],[(0,[z0,z1,z459,z2,z3,z4,z5]),(0,[z0,z1,z2,z460,z3,z4,z5]),(0,[z0,z1,z2,z3,z461,z4,z5]),(0,[z29,z0,z1,z2,z3,z4,z111]),(0,[z0,z1,z2,z3,z4,z5,z462]),(0,[z0,z1,z2,z3,z77,z184,z5])],[(0,[z63,z1,z2,z3,z4,z8,z5]),(0,[z0,z1,z2,z105,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z463,z5])],[(0,[z0,z1,z270,z2,z3,z4,z5]),(0,[z12,z1,z2,z3,z4,z111,z5]),(0,[z0,z1,z2,z3,z4,z464,z5]),(0,[z0,z56,z1,z3,z4,z125,z5]),(0,[z50,z0,z121,z2,z3,z4,z5]),(0,[z0,z448,z2,z3,z4,z45,z5])]],
   [[(0,[z75,z1,z2,z3,z4,z8,z5]),(0,[z0,z1,z2,z330,z3,z4,z5])],[(0,[z122,z0,z1,z2,z3,z4,z5])],[(0,[z0,z1,z465,z2,z3,z4,z5]),(0,[z12,z1,z17,z2,z3,z4,z5]),(0,[z0,z1,z2,z466,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z145]),(0,[z1,z2,z3,z4,z5,z362,z200]),(0,[z1,z2,z3,z77,z4,z60,z5])],[(0,[z0,z54,z68,z2,z3,z4,z5]),(0,[z0,z467,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z148]),(0,[z468,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z66,z3,z4,z5]),(0,[z0,z1,z2,z3,z469,z4,z5])],[(0,[z0,z1,z470,z2,z3,z4,z5]),(0,[z471,z0,z1,z2,z3,z4,z5]),(0,[z48,z0,z1,z86,z2,z4,z5]),(1,[z12,z1,z2,z3,z4,z8]),(0,[z50,z0,z1,z2,z3,z184,z5]),(0,[z0,z137,z1,z2,z3,z4,z111])],[(0,[z0,z1,z2,z3,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z472,z5]),(1,[z0,z121,z2,z3,z112,z5]),(0,[z0,z1,z2,z3,z4,z45,z5])],[(0,[z12,z1,z2,z3,z4,z184,z5]),(0,[z1,z2,z3,z4,z8,z5,z314]),(0,[z0,z1,z2,z473,z3,z4,z5]),(0,[z0,z318,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z52])],[(1,[z0,z1,z474,z2,z3,z4]),(0,[z75,z0,z1,z20,z3,z4,z5]),(0,[z29,z1,z2,z3,z4,z8,z5]),(0,[z0,z475,z1,z2,z3,z4,z5]),(0,[z476,z0,z1,z2,z3,z4,z5]),(0,[z477,z0,z1,z2,z3,z4,z5]),(1,[z372,z1,z2,z3,z4,z5])]],
   [[(0,[z63,z12,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z232,z5]),(0,[z0,z1,z2,z3,z4,z478,z5]),(0,[z479,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z86,z66,z3,z4,z5]),(0,[z63,z0,z1,z41,z3,z4,z5]),(0,[z480,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z481,z3,z4,z5]),(0,[z0,z1,z2,z3,z482,z4,z5])],[(0,[z0,z1,z2,z3,z342,z4,z5]),(0,[z483,z0,z1,z2,z3,z4,z5]),(0,[z0,z153,z1,z2,z79,z4,z5]),(1,[z0,z1,z3,z4,z5,z147])],[(0,[z0,z484,z1,z54,z3,z4,z5]),(0,[z48,z0,z1,z2,z3,z4,z5]),(0,[z50,z39,z0,z1,z2,z3,z5]),(0,[z0,z1,z485,z2,z3,z4,z5])],[(0,[z486,z0,z1,z2,z3,z4,z5]),(1,[z1,z446,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z487,z4,z5])],[(0,[z0,z484,z1,z2,z3,z4,z5]),(1,[z0,z153,z2,z79,z4,z5])],[(0,[z0,z11,z2,z3,z4,z5,z52]),(0,[z0,z488,z1,z2,z3,z4,z5]),(0,[z0,z489,z1,z2,z3,z4,z5])],[(0,[z48,z0,z1,z2,z342,z4,z5]),(0,[z0,z1,z490,z3,z342,z4,z5]),(0,[z0,z1,z68,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z113,z5]),(0,[z0,z1,z2,z3,z4,z5,z71]),(1,[z0,z2,z3,z4,z5,z416])],[(0,[z0,z1,z2,z3,z491,z4,z5]),(0,[z0,z1,z2,z3,z4,z492,z5]),(0,[z12,z1,z2,z66,z3,z4,z5]),(1,[z0,z1,z2,z3,z237,z5]),(0,[z0,z1,z2,z3,z4,z5,z493]),(0,[z0,z1,z2,z4,z45,z5,z146])]],
   [[(0,[z0,z1,z494,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z495]),(0,[z0,z1,z496,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z4,z172,z5]),(0,[z0,z448,z1,z2,z3,z4,z5])],[(0,[z19,z0,z497,z2,z3,z4,z5]),(0,[z12,z1,z2,z3,z4,z5,z52]),(0,[z0,z49,z2,z3,z69,z4,z5]),(0,[z0,z1,z2,z114,z3,z4,z5])],[(0,[z0,z1,z2,z3,z498,z4,z5]),(0,[z0,z1,z2,z3,z4,z499,z5]),(0,[z0,z117,z1,z3,z4,z33,z5]),(1,[z0,z1,z2,z4,z144,z5]),(0,[z0,z1,z500,z2,z3,z4,z5])],[(0,[z90,z0,z121,z1,z2,z3,z5]),(1,[z39,z1,z2,z3,z40,z5]),(0,[z12,z0,z13,z2,z3,z4,z5]),(0,[z1,z20,z2,z3,z4,z8,z5]),(0,[z0,z1,z2,z186,z3,z4,z5]),(0,[z0,z1,z20,z2,z87,z4,z5]),(0,[z0,z1,z86,z2,z4,z45,z5]),(1,[z0,z1,z2,z4,z254,z5]),(0,[z0,z104,z2,z3,z4,z5,z18]),(0,[z0,z1,z2,z3,z501,z4,z5])],[(0,[z0,z502,z1,z2,z3,z4,z5]),(0,[z0,z1,z503,z2,z3,z4,z5]),(0,[z12,z1,z2,z3,z342,z4,z5]),(1,[z12,z29,z1,z2,z3,z4]),(0,[z0,z49,z1,z2,z156,z4,z5]),(0,[z0,z1,z2,z3,z504,z4,z5]),(0,[z0,z1,z496,z3,z4,z5,z146]),(0,[z165,z0,z1,z505,z3,z4,z5]),(0,[z0,z1,z2,z3,z184,z5,z200])],[(1,[z176,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z506,z3,z4,z5]),(0,[z507,z0,z1,z2,z3,z4,z5]),(1,[z0,z1,z490,z3,z4,z5]),(0,[z19,z0,z49,z1,z2,z4,z5]),(0,[z0,z1,z2,z3,z4,z508,z5]),(0,[z12,z0,z1,z2,z3,z4,z92]),(0,[z29,z0,z49,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z509,z4,z5]),(0,[z0,z1,z2,z79,z3,z237,z5]),(0,[z0,z1,z2,z3,z510,z4,z5]),(0,[z511,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z512])],[(0,[z0,z1,z1,z2,z3,z4,z5]),(0,[z513,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z514,z3,z4,z5]),(1,[z0,z256,z1,z2,z4,z5]),(0,[z0,z1,z2,z3,z515,z4,z5]),(0,[z0,z1,z516,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z517])]],
   [[(0,[z0,z1,z2,z518,z3,z4,z5]),(0,[z0,z519,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z520,z5]),(0,[z29,z0,z1,z2,z3,z4,z52])],[(0,[z12,z75,z1,z2,z3,z4,z5]),(0,[z153,z1,z2,z3,z4,z8,z5]),(0,[z0,z56,z1,z186,z3,z4,z5]),(0,[z0,z153,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z288,z3,z4,z5]),(0,[z0,z1,z2,z3,z193,z4,z5])],[(0,[z12,z1,z68,z2,z3,z4,z5]),(0,[z12,z1,z2,z3,z4,z113,z5]),(0,[z1,z2,z3,z4,z8,z5,z370]),(0,[z73,z0,z153,z1,z2,z4,z5]),(0,[z0,z1,z2,z3,z521,z4,z5])],[(0,[z0,z1,z2,z3,z4,z522,z5]),(0,[z1,z2,z3,z69,z4,z8,z5]),(0,[z0,z1,z2,z523,z3,z4,z5]),(0,[z0,z1,z269,z3,z4,z5,z200])],[(1,[z0,z1,z130,z2,z3,z5]),(0,[z0,z1,z2,z79,z3,z4,z5]),(0,[z0,z1,z2,z3,z69,z4,z5]),(0,[z1,z2,z105,z3,z352,z4,z5])],[(0,[z0,z56,z54,z2,z3,z4,z5]),(0,[z12,z1,z46,z2,z3,z4,z5]),(0,[z524,z12,z1,z2,z3,z4,z5]),(0,[z12,z1,z525,z2,z3,z4,z5]),(0,[z526,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z527]),(0,[z0,z1,z2,z3,z528,z4,z5]),(0,[z0,z1,z86,z2,z4,z74,z5]),(0,[z0,z1,z2,z3,z4,z5,z529])],[(0,[z0,z11,z1,z2,z3,z4,z5]),(1,[z0,z484,z1,z3,z4,z5]),(0,[z0,z1,z2,z530,z3,z4,z5]),(0,[z12,z1,z2,z3,z81,z4,z5]),(0,[z0,z153,z2,z79,z3,z4,z5]),(1,[z318,z1,z2,z3,z4,z5]),(0,[z0,z1,z80,z2,z3,z4,z5]),(0,[z0,z25,z2,z3,z4,z5,z146])],[(0,[z0,z1,z2,z3,z4,z531,z5]),(0,[z0,z137,z1,z2,z3,z4,z52]),(0,[z0,z1,z2,z3,z4,z5,z532]),(0,[z0,z1,z2,z3,z4,z533,z5]),(1,[z0,z1,z2,z288,z45,z5]),(1,[z0,z1,z2,z3,z5,z462]),(0,[z534,z0,z1,z2,z3,z4,z5]),(0,[z165,z0,z1,z2,z95,z4,z5])]],
   [[(0,[z12,z1,z2,z186,z3,z4,z5]),(1,[z0,z13,z2,z3,z4,z5]),(0,[z0,z1,z535,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z536,z4,z5]),(0,[z0,z1,z66,z3,z87,z4,z5])],[(0,[z0,z1,z537,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z538]),(0,[z1,z2,z3,z4,z8,z5,z146]),(0,[z0,z153,z1,z2,z156,z4,z5]),(1,[z480,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z539,z3,z4,z5]),(0,[z0,z1,z2,z288,z156,z4,z5])],[(0,[z540,z0,z1,z2,z3,z4,z5]),(0,[z12,z1,z2,z3,z40,z4,z5]),(0,[z165,z0,z1,z2,z114,z4,z5])],[(0,[z0,z11,z2,z79,z3,z4,z5]),(0,[z12,z1,z2,z514,z3,z4,z5]),(0,[z1,z2,z186,z3,z4,z8,z5]),(0,[z541,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z542,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z543])],[(0,[z0,z1,z2,z544,z3,z4,z5]),(0,[z0,z1,z2,z3,z545,z4,z5])],[(0,[z12,z153,z1,z2,z3,z4,z5]),(0,[z12,z1,z2,z288,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z546]),(0,[z165,z0,z121,z1,z2,z3,z5]),(0,[z294,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z547,z2,z3,z4,z5]),(0,[z548,z1,z2,z3,z4,z5,z18])],[(0,[z1,z54,z2,z3,z4,z8,z5]),(0,[z0,z1,z2,z3,z549,z4,z5]),(0,[z0,z1,z550,z2,z3,z4,z5]),(0,[z12,z19,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z551,z5]),(1,[z1,z2,z3,z4,z5,z71]),(0,[z0,z1,z2,z105,z3,z4,z146])],[(0,[z12,z1,z2,z3,z4,z522,z5]),(0,[z1,z2,z3,z4,z8,z5,z398]),(0,[z0,z1,z2,z3,z4,z5,z552]),(0,[z0,z1,z2,z3,z553,z4,z5]),(0,[z0,z1,z2,z3,z4,z554,z5]),(0,[z0,z1,z2,z3,z4,z5,z555])]],
   [[(0,[z12,z1,z2,z3,z69,z4,z5]),(0,[z12,z0,z1,z2,z3,z4,z8]),(0,[z0,z1,z3,z4,z125,z5,z18]),(1,[z0,z1,z196,z2,z3,z5]),(0,[z556,z0,z1,z2,z3,z4,z5])],[(0,[z0,z56,z11,z2,z3,z4,z5]),(1,[z12,z203,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z111,z8,z5])],[(0,[z0,z1,z2,z3,z557,z4,z5]),(0,[z12,z11,z1,z2,z3,z4,z5]),(0,[z0,z1,z80,z17,z3,z4,z5])],[(0,[z558,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z87,z4,z5]),(1,[z0,z1,z80,z3,z81,z5])],[(0,[z0,z1,z559,z2,z3,z4,z5]),(0,[z19,z1,z2,z3,z4,z8,z5]),(0,[z560,z1,z2,z3,z4,z8,z5]),(1,[z50,z0,z2,z3,z113,z5]),(0,[z0,z1,z22,z2,z3,z4,z5]),(0,[z0,z1,z20,z80,z3,z4,z5]),(0,[z0,z561,z1,z2,z3,z4,z5]),(0,[z562,z0,z1,z2,z3,z4,z5])],[(0,[z0,z97,z1,z2,z3,z4,z5]),(0,[z563,z0,z1,z2,z3,z4,z5]),(0,[z564,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z378,z3,z4,z5])],[(0,[z53,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z565]),(0,[z0,z1,z2,z566,z3,z4,z5]),(0,[z0,z121,z1,z2,z3,z112,z5]),(0,[z0,z1,z2,z567,z3,z4,z5]),(0,[z568,z0,z1,z2,z3,z4,z5])],[(0,[z293,z0,z1,z2,z3,z4,z5]),(0,[z48,z0,z153,z1,z2,z4,z5]),(0,[z0,z1,z569,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z5]),(0,[z50,z120,z1,z2,z3,z4,z5]),(0,[z0,z1,z20,z86,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z570,z5]),(0,[z0,z571,z1,z2,z3,z4,z5]),(1,[z0,z1,z2,z4,z5,z238])]],
   [[(0,[z572,z0,z1,z2,z3,z4,z5]),(0,[z0,z56,z1,z3,z87,z4,z5]),(0,[z0,z153,z1,z2,z69,z4,z5]),(0,[z29,z0,z2,z3,z4,z5,z52]),(0,[z0,z1,z2,z573,z3,z4,z5]),(0,[z0,z574,z1,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z4,z575,z5]),(0,[z0,z1,z576,z2,z3,z4,z5]),(0,[z0,z1,z577,z2,z3,z4,z5]),(0,[z0,z1,z2,z578,z3,z4,z5]),(0,[z0,z1,z2,z579,z3,z4,z5]),(0,[z0,z1,z20,z2,z3,z4,z5]),(0,[z0,z1,z3,z81,z4,z33,z5]),(0,[z0,z2,z3,z4,z580,z45,z5])],[(0,[z75,z1,z2,z47,z3,z4,z5]),(0,[z0,z203,z1,z2,z3,z4,z5]),(0,[z1,z17,z2,z3,z4,z8,z5]),(1,[z0,z1,z2,z3,z5,z351]),(0,[z0,z1,z2,z3,z5,z351,z18]),(1,[z210,z1,z2,z3,z4,z5]),(0,[z0,z581,z1,z2,z3,z4,z5]),(1,[z0,z1,z505,z3,z4,z5])],[(0,[z582,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z266,z3,z4,z5]),(0,[z19,z0,z214,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z583,z4,z5]),(0,[z584,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z80,z3,z4,z5,z18]),(1,[z0,z1,z2,z4,z5,z199])],[(0,[z0,z585,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z79,z3,z420,z5]),(0,[z0,z1,z2,z586,z3,z4,z5])],[(0,[z548,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z505,z2,z3,z4,z5])],[(0,[z55,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z420,z4,z5]),(0,[z0,z1,z2,z3,z4,z111,z5]),(0,[z0,z1,z2,z129,z3,z4,z5]),(0,[z587,z0,z1,z2,z3,z4,z5])],[(0,[z12,z1,z2,z3,z87,z4,z5]),(0,[z0,z1,z313,z2,z3,z4,z5]),(0,[z0,z1,z2,z588,z3,z4,z5])]],
   [[(1,[z0,z589,z1,z2,z4,z5]),(0,[z0,z1,z2,z3,z4,z590,z5]),(0,[z165,z1,z2,z3,z4,z8,z5]),(0,[z0,z1,z2,z3,z4,z591,z5]),(0,[z63,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z592,z3,z4,z5])],[(0,[z1,z2,z47,z3,z4,z8,z5]),(0,[z0,z1,z20,z2,z156,z4,z5])],[(0,[z75,z0,z1,z2,z3,z4,z5]),(0,[z0,z117,z1,z68,z3,z4,z5]),(0,[z0,z1,z2,z3,z112,z4,z5]),(0,[z0,z1,z2,z3,z4,z593,z5]),(0,[z0,z1,z2,z3,z4,z594,z5])],[(0,[z595,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z596,z4,z5]),(1,[z0,z497,z2,z3,z4,z5]),(0,[z12,z1,z2,z3,z4,z5,z5]),(0,[z276,z1,z2,z3,z4,z5,z52]),(0,[z63,z0,z1,z3,z81,z4,z5]),(0,[z0,z1,z597,z2,z3,z4,z5])],[(0,[z151,z0,z54,z2,z3,z4,z5]),(0,[z151,z1,z2,z3,z4,z8,z5]),(0,[z0,z1,z2,z3,z4,z5,z598]),(0,[z39,z0,z121,z1,z2,z3,z5]),(1,[z12,z137,z1,z2,z3,z4]),(1,[z0,z117,z68,z3,z4,z5]),(0,[z0,z1,z2,z599,z3,z4,z5]),(0,[z0,z1,z2,z3,z600,z4,z5])],[(0,[z50,z0,z54,z2,z3,z4,z5]),(0,[z12,z1,z20,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z8,z5]),(0,[z7,z0,z1,z2,z3,z4,z92]),(0,[z50,z1,z2,z3,z4,z8,z5]),(0,[z0,z1,z2,z3,z4,z601,z5]),(0,[z29,z50,z0,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z602,z4,z5]),(0,[z0,z1,z603,z2,z3,z4,z5]),(0,[z0,z1,z604,z2,z3,z4,z5]),(0,[z605,z0,z1,z2,z3,z4,z5]),(0,[z165,z0,z1,z2,z3,z77,z5]),(0,[z0,z1,z2,z3,z4,z606,z5])],[(0,[z607,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z608]),(0,[z0,z1,z2,z3,z4,z609,z5]),(0,[z12,z203,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z8,z125,z5]),(0,[z1,z2,z3,z4,z8,z184,z5]),(0,[z0,z1,z2,z3,z140,z4,z5]),(0,[z0,z1,z610,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z4,z611,z5]),(0,[z0,z153,z1,z2,z87,z4,z5])]],
   [[(0,[z19,z1,z2,z178,z3,z4,z5]),(0,[z12,z90,z1,z2,z3,z4,z5]),(1,[z0,z1,z2,z26,z4,z5]),(0,[z0,z1,z2,z3,z4,z612,z5])],[(0,[z0,z11,z2,z3,z112,z4,z5]),(0,[z0,z11,z137,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z33,z8,z5]),(0,[z1,z80,z2,z3,z4,z8,z5]),(0,[z29,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z613,z5]),(1,[z0,z51,z1,z3,z4,z5]),(0,[z0,z1,z2,z105,z3,z4,z74])],[(0,[z165,z12,z1,z2,z3,z4,z5]),(1,[z0,z1,z2,z3,z5,z233]),(0,[z0,z614,z1,z2,z3,z4,z5]),(1,[z319,z1,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z615,z4,z5]),(0,[z616,z0,z1,z2,z3,z4,z5]),(0,[z617,z0,z1,z2,z3,z4,z5]),(0,[z618,z0,z1,z2,z3,z4,z5]),(0,[z0,z153,z1,z2,z66,z4,z5]),(0,[z0,z1,z2,z3,z619,z4,z5]),(0,[z0,z1,z2,z620,z3,z4,z5])],[(0,[z0,z1,z2,z3,z4,z5,z621]),(0,[z0,z1,z2,z622,z3,z4,z5]),(0,[z0,z1,z623,z2,z3,z4,z5]),(0,[z0,z1,z624,z2,z3,z4,z5]),(0,[z480,z1,z17,z2,z3,z4,z5])],[(0,[z1,z46,z2,z3,z4,z8,z5]),(0,[z56,z1,z2,z3,z4,z8,z5])],[(0,[z55,z0,z1,z20,z3,z4,z5]),(0,[z12,z1,z2,z3,z112,z4,z5]),(0,[z29,z0,z2,z79,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z625]),(0,[z0,z1,z2,z3,z4,z626,z5]),(0,[z0,z627,z1,z2,z3,z4,z5])],[(0,[z0,z1,z628,z2,z3,z4,z5]),(1,[z120,z1,z2,z3,z4,z5]),(0,[z0,z1,z80,z2,z3,z33,z5]),(0,[z0,z1,z2,z3,z4,z254,z5])]],
   [[(0,[z0,z1,z474,z54,z2,z3,z4]),(0,[z0,z1,z629,z2,z3,z4,z5]),(0,[z0,z630,z1,z2,z3,z4,z5]),(0,[z631,z0,z1,z2,z3,z4,z5]),(0,[z0,z56,z1,z68,z3,z4,z5]),(0,[z0,z632,z1,z2,z3,z4,z5]),(0,[z0,z137,z1,z2,z3,z4,z5]),(0,[z63,z0,z1,z20,z3,z4,z5]),(0,[z0,z1,z2,z3,z77,z4,z200])],[(0,[z0,z1,z2,z3,z4,z5,z633]),(0,[z50,z0,z11,z2,z3,z4,z5]),(1,[z90,z1,z2,z3,z38,z5]),(0,[z12,z1,z2,z3,z4,z8,z5])],[(0,[z0,z1,z2,z3,z4,z634,z5]),(0,[z0,z1,z2,z635,z3,z4,z5]),(0,[z1,z2,z3,z4,z8,z5,z52]),(0,[z165,z0,z1,z2,z3,z4,z200])],[(0,[z636,z0,z1,z2,z3,z4,z5]),(1,[z0,z252,z2,z3,z4,z5]),(0,[z12,z7,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z8,z5,z200])],[(0,[z0,z1,z2,z3,z4,z183,z5]),(0,[z12,z121,z1,z2,z3,z4,z5]),(0,[z0,z1,z637,z2,z3,z4,z5]),(0,[z50,z0,z49,z2,z3,z4,z5]),(0,[z0,z1,z2,z156,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z638])],[(0,[z524,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z252,z2,z3,z4,z5]),(0,[z12,z0,z203,z2,z3,z4,z5]),(0,[z0,z1,z639,z2,z3,z4,z5])],[(0,[z90,z0,z1,z2,z3,z40,z5]),(0,[z0,z117,z1,z186,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z205]),(0,[z302,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z640])],[(0,[z0,z1,z2,z3,z641,z4,z5]),(0,[z7,z0,z1,z2,z3,z4,z8]),(1,[z0,z1,z354,z3,z4,z5])]],
   [[(0,[z0,z1,z2,z642,z3,z4,z5])],[(0,[z0,z1,z643,z2,z3,z4,z5]),(0,[z0,z1,z2,z644,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z645,z5]),(0,[z0,z1,z2,z3,z4,z5,z646]),(0,[z0,z1,z2,z3,z4,z647,z5])],[(0,[z0,z1,z2,z2,z3,z4,z5]),(0,[z0,z1,z455,z2,z3,z4,z5]),(0,[z0,z1,z648,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z8,z74,z5]),(0,[z649,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z3,z4,z5,z552,z52]),(0,[z0,z1,z3,z81,z4,z125,z5]),(0,[z1,z17,z2,z36,z3,z4,z5])],[(0,[z1,z54,z2,z3,z4,z38,z5]),(0,[z12,z12,z1,z2,z3,z4,z5]),(0,[z650,z0,z1,z2,z3,z4,z5]),(1,[z548,z1,z2,z3,z4,z5]),(1,[z0,z2,z3,z4,z580,z5]),(1,[z0,z1,z496,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z416])],[(0,[z0,z1,z46,z2,z3,z4,z5]),(0,[z90,z1,z2,z3,z4,z38,z5]),(0,[z12,z137,z1,z2,z3,z4,z5]),(0,[z0,z1,z525,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z310,z146]),(0,[z0,z1,z2,z3,z5,z462,z146])],[(1,[z1,z2,z3,z4,z8,z5]),(0,[z651,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z652,z112,z4,z5]),(0,[z0,z1,z2,z3,z81,z4,z5]),(0,[z0,z1,z2,z3,z4,z580,z5])],[(0,[z0,z1,z2,z3,z653,z4,z5]),(0,[z0,z56,z117,z2,z3,z4,z5]),(0,[z165,z50,z0,z1,z2,z3,z5])],[(0,[z0,z1,z490,z2,z3,z4,z5]),(0,[z654,z0,z1,z2,z3,z4,z5]),(0,[z0,z49,z153,z2,z3,z4,z5]),(0,[z0,z1,z86,z2,z3,z4,z5])]],
   [[(0,[z0,z11,z68,z2,z3,z4,z5]),(0,[z340,z12,z1,z2,z3,z4,z5]),(0,[z12,z1,z2,z156,z3,z4,z5]),(1,[z0,z1,z2,z652,z4,z5]),(0,[z0,z1,z2,z3,z4,z655,z5]),(0,[z656,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z288,z3,z44,z5])],[(0,[z0,z1,z2,z3,z4,z657,z5]),(0,[z0,z1,z658,z2,z3,z4,z5]),(0,[z48,z1,z2,z3,z342,z4,z5]),(0,[z0,z1,z2,z3,z40,z4,z5])],[(0,[z0,z1,z2,z3,z659,z4,z5]),(0,[z660,z0,z1,z2,z3,z4,z5]),(0,[z0,z661,z1,z2,z3,z4,z5])],[(0,[z662,z0,z1,z2,z3,z4,z5]),(0,[z0,z663,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z664,z5]),(0,[z12,z1,z2,z3,z641,z4,z5]),(0,[z0,z1,z2,z3,z4,z665,z5]),(0,[z0,z1,z20,z2,z66,z4,z5]),(0,[z0,z1,z223,z2,z3,z4,z5]),(0,[z0,z1,z17,z3,z4,z125,z5])],[(0,[z0,z1,z2,z666,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z667,z5]),(1,[z0,z214,z2,z3,z4,z5]),(0,[z0,z1,z668,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z669]),(0,[z137,z1,z446,z2,z3,z4,z5]),(1,[z0,z1,z2,z156,z44,z5]),(0,[z0,z1,z2,z670,z3,z4,z5])],[(0,[z0,z1,z2,z3,z4,z671,z5]),(0,[z1,z2,z3,z4,z255,z8,z5]),(0,[z0,z1,z2,z36,z3,z4,z5])],[(0,[z0,z1,z672,z2,z3,z4,z5]),(0,[z82,z11,z1,z2,z3,z4,z5]),(0,[z12,z39,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z673,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z674])],[(0,[z0,z1,z2,z3,z4,z675,z5]),(0,[z0,z1,z2,z3,z4,z5,z676]),(0,[z167,z12,z1,z2,z3,z4,z5]),(0,[z0,z1,z677,z2,z3,z4,z5]),(0,[z0,z1,z86,z2,z156,z4,z5])]],
   [[(0,[z0,z1,z2,z3,z678,z4,z5]),(0,[z0,z497,z1,z2,z3,z4,z5]),(0,[z19,z0,z1,z86,z2,z4,z5]),(0,[z12,z0,z137,z1,z2,z3,z4]),(0,[z679,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z680,z4,z5]),(0,[z73,z0,z1,z2,z3,z4,z146]),(0,[z240,z1,z2,z3,z77,z4,z5])],[],[(0,[z0,z681,z1,z2,z3,z4,z5]),(0,[z0,z682,z1,z2,z3,z4,z5]),(0,[z0,z1,z455,z2,z47,z4,z5]),(0,[z73,z0,z49,z1,z2,z4,z5]),(1,[z63,z0,z1,z3,z4,z18]),(0,[z0,z1,z2,z3,z4,z5,z238]),(0,[z0,z1,z2,z3,z4,z683,z5])],[(0,[z12,z56,z1,z2,z3,z4,z5]),(0,[z12,z1,z86,z2,z3,z4,z5]),(0,[z0,z1,z2,z652,z3,z4,z5]),(0,[z0,z2,z3,z4,z5,z207,z18]),(0,[z0,z1,z2,z288,z3,z184,z5]),(1,[z73,z0,z1,z2,z4,z146])],[(0,[z179,z12,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z684,z4,z5]),(0,[z29,z0,z2,z3,z112,z4,z5]),(0,[z685,z0,z1,z2,z3,z4,z5]),(0,[z29,z0,z137,z2,z3,z4,z5]),(1,[z0,z1,z3,z4,z5,z552]),(0,[z0,z1,z2,z3,z4,z686,z5])],[(0,[z0,z589,z1,z54,z2,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z687]),(0,[z0,z1,z13,z2,z3,z4,z5]),(0,[z0,z117,z1,z3,z87,z4,z5]),(0,[z50,z0,z1,z2,z3,z112,z5])],[(0,[z560,z0,z1,z2,z3,z4,z5]),(0,[z19,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z688,z5]),(1,[z1,z2,z3,z4,z5,z205]),(0,[z0,z1,z2,z3,z689,z4,z5])],[(0,[z0,z1,z2,z3,z690,z4,z5]),(0,[z0,z137,z2,z3,z4,z111,z5])]],
   [[(0,[z691,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z692,z3,z4,z5]),(0,[z693,z0,z1,z2,z3,z4,z5]),(0,[z0,z2,z79,z3,z69,z4,z5]),(0,[z0,z1,z2,z694,z3,z4,z5]),(0,[z695,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z80,z2,z3,z184,z5])],[(0,[z0,z1,z2,z3,z4,z5,z696]),(0,[z19,z0,z1,z2,z178,z4,z5]),(0,[z697,z0,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z698,z3,z4,z5])],[(0,[z48,z19,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z5,z699]),(0,[z19,z0,z1,z2,z342,z4,z5]),(0,[z90,z1,z2,z3,z4,z8,z5]),(0,[z0,z1,z2,z3,z4,z38,z5]),(0,[z0,z1,z41,z2,z3,z4,z5])],[(0,[z0,z589,z1,z2,z3,z4,z5]),(0,[z39,z1,z2,z3,z40,z4,z5]),(1,[z216,z0,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z700,z4,z5]),(0,[z0,z1,z2,z701,z3,z4,z5]),(0,[z702,z0,z1,z2,z3,z4,z5])],[(0,[z703,z0,z1,z2,z3,z4,z5]),(1,[z0,z1,z2,z3,z232,z5]),(0,[z0,z1,z2,z3,z4,z704,z5]),(1,[z240,z1,z2,z3,z4,z5])],[(0,[z1,z41,z2,z3,z4,z8,z5]),(0,[z50,z0,z2,z3,z4,z113,z5]),(0,[z0,z1,z2,z3,z4,z5,z705]),(0,[z0,z1,z2,z288,z3,z45,z5])],[(0,[z0,z1,z474,z2,z3,z4,z5]),(0,[z1,z2,z178,z3,z342,z4,z5]),(0,[z0,z1,z2,z706,z3,z4,z5])]]]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkB : List (List (List (ℕ × List W))) :=
  [[[(0,[z1,z2,z3,z4,z8,z168]),(0,[z0,z707,z1,z3,z4,z5]),(0,[z2,z3,z4,z8,z5,z207]),(0,[z0,z1,z2,z4,z74,z543])],[(0,[z0,z708,z2,z3,z4,z5]),(0,[z0,z1,z709,z3,z4,z5]),(0,[z12,z2,z3,z4,z5,z145]),(0,[z710,z1,z2,z3,z4,z5])],[(0,[z12,z1,z711,z3,z4,z5]),(0,[z12,z49,z2,z69,z4,z5]),(0,[z0,z1,z2,z712,z4,z5]),(0,[z29,z0,z2,z3,z4,z271]),(0,[z0,z1,z713,z3,z4,z5]),(0,[z714,z0,z1,z2,z4,z5]),(1,[z0,z2,z3,z715,z5]),(0,[z0,z1,z80,z3,z5,z425]),(0,[z165,z372,z1,z2,z3,z200])],[(0,[z0,z1,z2,z4,z716,z5]),(0,[z29,z0,z2,z652,z4,z5]),(0,[z0,z1,z3,z5,z552,z233]),(0,[z1,z2,z3,z4,z717,z5])],[(0,[z0,z2,z3,z112,z232,z5]),(0,[z104,z2,z3,z4,z5,z71])],[(0,[z1,z2,z363,z3,z4,z8]),(0,[z0,z2,z3,z4,z718,z5]),(0,[z9,z12,z203,z2,z3,z4]),(0,[z294,z1,z2,z3,z8,z5]),(0,[z1,z719,z2,z3,z4,z5]),(0,[z0,z2,z288,z580,z45,z5]),(0,[z210,z720,z2,z3,z4,z5])],[(0,[z50,z0,z2,z3,z575,z5]),(0,[z12,z721,z1,z3,z4,z5]),(0,[z12,z1,z2,z4,z5,z315]),(0,[z722,z0,z13,z2,z3,z5]),(0,[z0,z1,z723,z3,z4,z5])],[(0,[z12,z724,z2,z3,z4,z5]),(0,[z12,z1,z2,z725,z4,z5])],[(0,[z0,z2,z79,z4,z5,z316])],[(0,[z53,z1,z2,z3,z38,z5]),(0,[z75,z1,z91,z3,z4,z5]),(0,[z12,z1,z20,z87,z4,z5])],[],[(0,[z176,z0,z56,z2,z3,z4]),(0,[z53,z0,z484,z1,z3,z5]),(0,[z0,z1,z2,z726,z4,z5]),(0,[z0,z1,z2,z727,z4,z5]),(0,[z1,z2,z3,z4,z8,z565]),(0,[z12,z50,z2,z3,z113,z5]),(0,[z12,z1,z2,z330,z3,z5]),(0,[z12,z1,z2,z3,z4,z728]),(0,[z1,z2,z3,z4,z5,z729]),(0,[z480,z730,z2,z3,z4,z5])],[(0,[z0,z189,z2,z3,z4,z5]),(0,[z0,z1,z731,z3,z4,z5]),(0,[z12,z732,z2,z3,z4,z5]),(0,[z12,z1,z2,z3,z4,z546]),(0,[z0,z117,z1,z26,z4,z5]),(0,[z1,z2,z3,z4,z733,z5])],[(0,[z0,z49,z494,z2,z4,z5]),(0,[z0,z1,z3,z4,z734,z5])],[(0,[z0,z1,z2,z3,z735,z5]),(0,[z0,z1,z2,z736,z4,z5]),(0,[z12,z737,z1,z3,z4,z5]),(0,[z738,z1,z2,z3,z4,z5]),(0,[z0,z121,z1,z3,z172,z5]),(0,[z0,z739,z2,z3,z4,z5]),(0,[z165,z0,z1,z3,z147,z200])],[(0,[z0,z1,z2,z652,z4,z5]),(0,[z0,z2,z79,z740,z4,z5]),(0,[z1,z2,z3,z4,z741,z5])]],
   [[(0,[z0,z1,z2,z3,z742,z5])],[(0,[z1,z490,z3,z4,z8,z5]),(0,[z743,z2,z3,z4,z8,z5]),(0,[z302,z137,z2,z3,z4,z111]),(0,[z0,z3,z4,z580,z744,z5]),(0,[z0,z745,z1,z2,z4,z5])],[(0,[z12,z137,z54,z2,z3,z4]),(0,[z746,z1,z2,z3,z4,z5])],[(0,[z0,z1,z130,z474,z2,z3]),(0,[z1,z17,z3,z4,z8,z125]),(0,[z0,z198,z2,z3,z4,z5]),(0,[z0,z1,z2,z4,z747,z5]),(0,[z0,z49,z2,z461,z4,z5]),(0,[z0,z1,z748,z3,z4,z5])],[(0,[z0,z121,z2,z3,z259,z5]),(0,[z73,z0,z1,z221,z4,z5]),(0,[z25,z2,z3,z4,z5,z310])],[(0,[z0,z484,z1,z474,z3,z4]),(0,[z0,z589,z217,z1,z4,z5]),(0,[z1,z2,z3,z4,z8,z423]),(0,[z12,z294,z1,z2,z3,z5]),(0,[z0,z56,z3,z4,z67,z5]),(0,[z63,z0,z1,z3,z351,z18]),(0,[z0,z1,z2,z288,z749,z5])],[(0,[z294,z1,z2,z3,z5,z205])],[(0,[z0,z51,z54,z3,z4,z5]),(0,[z55,z488,z1,z3,z4,z5]),(0,[z12,z1,z446,z2,z3,z4]),(0,[z1,z2,z3,z4,z5,z750]),(0,[z0,z121,z3,z112,z172,z5])],[(0,[z0,z1,z2,z3,z751,z5]),(0,[z0,z752,z2,z3,z4,z5])],[(0,[z0,z1,z66,z4,z5,z555])],[(0,[z12,z1,z753,z3,z4,z5]),(0,[z754,z1,z2,z3,z4,z5]),(0,[z0,z121,z2,z3,z715,z5]),(0,[z276,z1,z2,z4,z5,z315]),(0,[z0,z755,z2,z3,z4,z5])],[(0,[z756,z1,z2,z3,z4,z5]),(0,[z0,z1,z3,z4,z5,z552]),(0,[z0,z1,z2,z105,z4,z72])],[(0,[z53,z0,z2,z79,z3,z5]),(0,[z0,z1,z2,z4,z757,z5]),(0,[z702,z0,z1,z20,z4,z5]),(0,[z0,z269,z3,z4,z5,z416])],[(0,[z12,z1,z2,z378,z4,z5]),(0,[z0,z1,z2,z758,z4,z5]),(0,[z0,z1,z2,z3,z749,z5])],[(0,[z0,z117,z68,z26,z4,z5]),(0,[z0,z25,z2,z330,z3,z5])],[(0,[z0,z759,z2,z3,z4,z5]),(0,[z0,z760,z2,z3,z4,z5]),(0,[z29,z276,z2,z3,z4,z52]),(0,[z0,z761,z2,z3,z4,z5])]],
   [[],[(0,[z12,z1,z2,z129,z4,z5]),(0,[z1,z762,z2,z3,z4,z5]),(0,[z0,z1,z2,z763,z4,z5]),(0,[z0,z104,z3,z4,z33,z5]),(0,[z0,z1,z2,z4,z5,z764])],[(0,[z48,z0,z1,z490,z4,z5])],[(0,[z1,z313,z47,z3,z4,z5]),(0,[z765,z2,z3,z4,z8,z5]),(0,[z63,z0,z1,z3,z4,z271]),(0,[z766,z1,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z4,z767]),(0,[z270,z2,z3,z4,z8,z5]),(0,[z0,z256,z2,z4,z111,z5]),(0,[z0,z1,z20,z510,z4,z5])],[(0,[z12,z1,z2,z3,z4,z608]),(0,[z0,z1,z86,z109,z4,z5]),(0,[z153,z2,z79,z4,z8,z5]),(0,[z0,z2,z3,z4,z259,z5]),(0,[z0,z1,z2,z3,z5,z768]),(0,[z0,z137,z2,z3,z4,z111]),(0,[z0,z51,z1,z3,z5,z233]),(0,[z0,z1,z2,z769,z4,z5]),(0,[z0,z1,z2,z156,z749,z5])],[(0,[z0,z770,z2,z3,z4,z5])],[(0,[z0,z1,z266,z3,z4,z5]),(0,[z12,z771,z13,z2,z4,z5]),(0,[z0,z1,z2,z772,z4,z5]),(0,[z0,z1,z773,z3,z4,z5]),(0,[z548,z1,z2,z3,z5,z351])],[(0,[z0,z2,z3,z4,z774,z5]),(0,[z0,z49,z1,z43,z4,z5]),(0,[z29,z0,z2,z3,z233,z52])],[(0,[z0,z775,z2,z3,z4,z5]),(0,[z12,z97,z1,z2,z3,z4]),(0,[z0,z1,z2,z4,z776,z146]),(0,[z73,z0,z25,z2,z4,z5]),(0,[z216,z0,z2,z3,z184,z5])],[(0,[z1,z2,z3,z4,z5,z777]),(0,[z0,z1,z2,z778,z4,z5])],[(0,[z12,z1,z2,z3,z4,z621]),(0,[z563,z0,z1,z2,z45,z5]),(0,[z0,z2,z3,z4,z715,z5]),(0,[z0,z1,z3,z4,z742,z5])],[(0,[z1,z2,z36,z3,z4,z5])],[(0,[z53,z0,z217,z1,z3,z5]),(0,[z779,z0,z1,z2,z3,z4]),(0,[z0,z737,z13,z3,z4,z5]),(0,[z780,z1,z2,z3,z4,z5]),(0,[z165,z0,z1,z2,z378,z5])],[],[(0,[z589,z1,z2,z4,z8,z5]),(0,[z468,z54,z2,z3,z4,z5]),(0,[z50,z0,z260,z2,z3,z5]),(0,[z0,z781,z2,z3,z4,z5])]],
   [[(0,[z294,z0,z1,z2,z3,z5]),(0,[z782,z1,z2,z3,z4,z5])],[(0,[z0,z98,z1,z474,z2,z4]),(0,[z0,z1,z2,z783,z4,z5]),(0,[z0,z784,z1,z2,z3,z5]),(0,[z0,z1,z3,z785,z4,z5])],[],[(0,[z0,z1,z786,z3,z4,z5])],[(0,[z1,z2,z378,z4,z8,z5])],[(0,[z0,z1,z2,z787,z4,z5]),(0,[z1,z2,z4,z8,z5,z788]),(0,[z0,z1,z66,z619,z4,z5]),(0,[z0,z789,z1,z2,z4,z5]),(0,[z0,z1,z2,z288,z686,z5])],[(0,[z12,z1,z3,z4,z5,z175]),(0,[z0,z2,z194,z4,z111,z5]),(0,[z1,z2,z4,z5,z199,z362])],[(0,[z0,z1,z790,z3,z4,z5]),(0,[z319,z1,z496,z3,z4,z5])],[(0,[z0,z1,z791,z3,z4,z5]),(0,[z0,z1,z2,z3,z792,z5]),(0,[z12,z448,z2,z3,z4,z5]),(0,[z73,z319,z1,z2,z4,z146])],[(0,[z0,z1,z793,z3,z4,z5]),(0,[z0,z117,z1,z3,z232,z5])],[(0,[z12,z1,z3,z43,z4,z5]),(0,[z1,z80,z3,z81,z8,z5]),(0,[z0,z2,z194,z112,z4,z5]),(0,[z794,z1,z2,z3,z4,z5])],[(0,[z11,z13,z2,z3,z4,z5]),(0,[z795,z0,z2,z3,z4,z5]),(0,[z122,z1,z2,z4,z5,z314]),(0,[z0,z2,z3,z740,z4,z5]),(0,[z0,z1,z17,z3,z4,z125]),(0,[z0,z1,z3,z796,z4,z5])],[(0,[z97,z54,z2,z3,z4,z5]),(0,[z75,z1,z47,z3,z4,z5])],[(0,[z1,z2,z129,z4,z8,z5])],[(0,[z12,z1,z86,z66,z4,z5]),(0,[z1,z2,z3,z297,z8,z5]),(0,[z29,z2,z3,z4,z205,z52]),(0,[z797,z1,z2,z3,z4,z5])],[(0,[z0,z1,z2,z4,z798,z5]),(0,[z0,z68,z3,z4,z172,z5]),(0,[z0,z22,z3,z4,z111,z5]),(1,[z0,z1,z2,z4,z776])]],
   [[(0,[z0,z56,z217,z3,z4,z5]),(0,[z0,z98,z214,z2,z4,z5]),(0,[z0,z2,z3,z4,z5,z799]),(0,[z0,z124,z1,z3,z33,z5]),(0,[z216,z0,z2,z4,z5,z199])],[(0,[z75,z1,z800,z3,z4,z5]),(0,[z0,z1,z2,z44,z5,z450])],[(0,[z12,z1,z2,z3,z4,z406]),(0,[z0,z56,z231,z3,z4,z5]),(0,[z0,z3,z4,z259,z172,z5])],[(0,[z1,z2,z3,z4,z5,z801]),(0,[z0,z196,z2,z3,z5,z207])],[(0,[z802,z1,z2,z3,z4,z5]),(0,[z0,z1,z20,z698,z4,z5]),(0,[z803,z1,z2,z3,z4,z5]),(0,[z0,z1,z3,z4,z5,z804]),(0,[z63,z0,z1,z196,z3,z5])],[(0,[z1,z3,z4,z8,z5,z805]),(0,[z0,z1,z2,z4,z5,z806])],[(0,[z319,z1,z2,z3,z5,z462])],[],[(0,[z1,z2,z3,z4,z60,z5])],[(0,[z53,z0,z98,z1,z2,z5]),(0,[z0,z807,z2,z3,z4,z5]),(0,[z12,z121,z2,z3,z112,z5]),(0,[z0,z1,z808,z3,z4,z5]),(0,[z0,z1,z3,z4,z5,z809]),(1,[z0,z2,z3,z4,z810]),(0,[z0,z1,z3,z811,z4,z5]),(0,[z0,z25,z3,z4,z5,z175])],[(0,[z0,z1,z2,z579,z44,z5])],[(0,[z12,z1,z474,z2,z3,z4]),(1,[z1,z800,z3,z4,z5]),(0,[z0,z707,z214,z3,z4,z5]),(0,[z0,z117,z68,z3,z232,z5]),(0,[z0,z1,z3,z4,z5,z812]),(0,[z0,z138,z1,z2,z45,z5])],[(0,[z12,z1,z2,z3,z4,z687])],[(0,[z176,z1,z2,z3,z4,z38]),(0,[z12,z1,z3,z4,z5,z147]),(0,[z29,z0,z2,z4,z315,z52]),(0,[z813,z0,z1,z2,z4,z5])],[(0,[z0,z1,z814,z3,z4,z5]),(0,[z0,z1,z2,z281,z45,z5])],[(0,[z203,z13,z2,z3,z4,z5]),(0,[z815,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z816,z4,z5]),(0,[z0,z817,z2,z3,z4,z5]),(0,[z0,z198,z41,z3,z33,z5]),(0,[z1,z2,z3,z77,z60,z184])]],
   [[(0,[z0,z1,z811,z87,z4,z5])],[(0,[z0,z1,z2,z818,z4,z5]),(0,[z819,z1,z2,z3,z4,z5])],[(0,[z0,z820,z2,z3,z4,z5]),(0,[z821,z1,z2,z3,z4,z5]),(0,[z822,z0,z1,z2,z3,z4])],[(0,[z12,z1,z2,z3,z237,z5]),(0,[z0,z2,z3,z4,z5,z207]),(0,[z1,z2,z3,z4,z5,z823]),(0,[z0,z2,z4,z5,z238,z207]),(0,[z0,z1,z505,z95,z4,z5])],[(0,[z0,z1,z218,z3,z237,z5]),(0,[z29,z0,z2,z3,z4,z52])],[(0,[z471,z0,z1,z20,z4,z5]),(0,[z12,z1,z2,z3,z4,z322]),(0,[z195,z0,z49,z2,z4,z5])],[(0,[z0,z2,z3,z4,z824,z5]),(0,[z0,z1,z86,z4,z5,z517]),(0,[z0,z1,z2,z288,z95,z5])],[(0,[z12,z722,z13,z2,z3,z5]),(0,[z12,z1,z2,z4,z144,z5]),(0,[z0,z825,z1,z2,z4,z5]),(0,[z73,z0,z1,z496,z4,z5])],[(0,[z0,z56,z299,z3,z4,z5]),(0,[z0,z826,z1,z2,z4,z5]),(0,[z39,z202,z2,z3,z40,z5]),(0,[z1,z2,z3,z4,z5,z827]),(0,[z828,z0,z1,z3,z4,z5]),(0,[z0,z2,z3,z4,z5,z829]),(0,[z0,z1,z2,z3,z77,z184])],[(0,[z0,z1,z2,z4,z5,z788]),(0,[z1,z2,z3,z352,z4,z5])],[(0,[z0,z1,z830,z3,z4,z5])],[(0,[z12,z256,z1,z2,z4,z5]),(0,[z0,z2,z3,z4,z111,z546]),(0,[z0,z1,z2,z831,z4,z5])],[(0,[z151,z589,z54,z2,z4,z5]),(0,[z1,z2,z330,z3,z8,z5]),(0,[z0,z56,z832,z3,z4,z5]),(0,[z0,z121,z22,z3,z112,z5])],[(0,[z0,z1,z833,z3,z4,z5]),(0,[z0,z834,z2,z3,z4,z5]),(0,[z0,z1,z2,z835,z4,z5]),(0,[z0,z1,z41,z354,z3,z5]),(0,[z73,z0,z1,z2,z4,z776])],[(0,[z0,z1,z836,z2,z4,z5]),(0,[z0,z837,z2,z3,z4,z5]),(0,[z165,z0,z1,z354,z3,z200])],[(0,[z0,z1,z838,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z362]),(0,[z73,z1,z2,z4,z310,z146]),(0,[z372,z216,z2,z3,z4,z5])]],
   [[(0,[z0,z1,z2,z3,z5,z839]),(0,[z0,z1,z840,z3,z4,z5]),(0,[z214,z2,z3,z4,z8,z5]),(0,[z0,z841,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z842])],[(0,[z0,z1,z2,z843,z4,z5]),(0,[z0,z1,z2,z4,z5,z776]),(0,[z165,z0,z1,z505,z3,z200])],[(0,[z12,z484,z1,z3,z4,z5]),(0,[z176,z0,z589,z1,z2,z4]),(0,[z294,z0,z256,z1,z2,z5])],[(0,[z617,z54,z2,z3,z4,z5]),(0,[z0,z1,z844,z3,z4,z5]),(0,[z12,z1,z845,z2,z4,z5]),(0,[z1,z269,z3,z4,z8,z5]),(0,[z0,z117,z3,z4,z259,z5]),(0,[z0,z1,z846,z3,z4,z5])],[(0,[z73,z1,z2,z4,z8,z146])],[(0,[z847,z54,z2,z3,z4,z5]),(0,[z0,z589,z1,z130,z2,z5]),(0,[z0,z1,z2,z848,z3,z5])],[(0,[z12,z1,z2,z3,z4,z92]),(0,[z0,z223,z2,z4,z5,z207]),(0,[z0,z1,z2,z156,z95,z5])],[(0,[z12,z11,z137,z2,z3,z4]),(0,[z1,z2,z849,z4,z8,z5]),(0,[z318,z49,z2,z3,z4,z5]),(0,[z850,z1,z2,z3,z4,z5])],[(0,[z29,z0,z2,z3,z297,z5]),(0,[z0,z1,z2,z3,z851,z5]),(0,[z294,z0,z1,z2,z5,z315])],[(0,[z176,z151,z54,z2,z3,z4]),(0,[z0,z1,z852,z2,z3,z5]),(0,[z1,z3,z4,z5,z552,z205])],[(0,[z853,z1,z2,z3,z4,z5]),(0,[z0,z1,z22,z4,z144,z5])],[(0,[z0,z56,z186,z3,z4,z5]),(0,[z0,z49,z2,z4,z580,z5])],[(0,[z12,z1,z196,z2,z3,z5]),(0,[z511,z0,z1,z2,z288,z5]),(0,[z854,z1,z2,z3,z4,z5]),(0,[z0,z3,z4,z5,z175,z145])],[(0,[z0,z1,z3,z4,z5,z855]),(0,[z0,z856,z13,z2,z4,z5]),(0,[z0,z1,z2,z3,z184,z336]),(0,[z0,z1,z2,z105,z4,z74])],[(0,[z53,z39,z1,z2,z3,z5]),(0,[z0,z484,z589,z1,z4,z5]),(0,[z39,z1,z2,z3,z201,z5]),(0,[z90,z1,z2,z3,z522,z5]),(0,[z12,z1,z857,z3,z4,z5]),(0,[z858,z1,z2,z3,z4,z5]),(0,[z0,z1,z221,z3,z4,z5])],[(0,[z0,z1,z859,z2,z4,z5]),(0,[z276,z256,z1,z2,z4,z5]),(0,[z165,z0,z1,z2,z3,z355])]],
   [[(0,[z0,z1,z455,z2,z4,z5]),(0,[z0,z1,z2,z3,z4,z860])],[(0,[z0,z270,z2,z3,z4,z5]),(0,[z0,z1,z269,z378,z4,z5])],[(0,[z2,z3,z4,z8,z5,z416]),(0,[z1,z2,z3,z4,z5,z861])],[(0,[z12,z53,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z862,z5]),(0,[z12,z1,z2,z4,z5,z238]),(0,[z863,z0,z2,z3,z4,z5]),(0,[z257,z0,z1,z3,z4,z18]),(1,[z0,z1,z3,z4,z804])],[(0,[z98,z1,z2,z4,z8,z5]),(0,[z0,z1,z2,z3,z297,z5]),(0,[z864,z1,z2,z3,z4,z5]),(0,[z0,z1,z865,z3,z4,z5]),(0,[z0,z2,z3,z866,z4,z5]),(0,[z165,z1,z2,z3,z362,z200])],[(0,[z302,z1,z2,z3,z4,z5]),(0,[z0,z1,z20,z690,z4,z5]),(0,[z0,z1,z867,z3,z4,z5])],[(0,[z0,z1,z2,z3,z4,z868]),(0,[z869,z0,z1,z2,z3,z5]),(0,[z12,z1,z505,z3,z4,z5]),(0,[z0,z25,z2,z3,z5,z462])],[(0,[z12,z815,z1,z2,z3,z4]),(0,[z2,z3,z4,z8,z5,z870]),(0,[z0,z121,z2,z3,z5,z512])],[(0,[z90,z318,z1,z2,z3,z5]),(0,[z0,z2,z3,z4,z871,z5]),(0,[z0,z117,z68,z194,z4,z5])],[(0,[z176,z0,z13,z2,z3,z4])],[(1,[z0,z2,z740,z4,z5]),(0,[z872,z0,z2,z3,z4,z5]),(1,[z0,z1,z2,z3,z873])],[(0,[z372,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z40,z5,z148]),(0,[z2,z3,z4,z580,z8,z5]),(0,[z0,z1,z2,z874,z4,z5])],[(0,[z0,z1,z2,z875,z4,z5])],[(0,[z0,z876,z1,z2,z4,z5]),(0,[z51,z1,z3,z4,z8,z5]),(0,[z1,z2,z3,z8,z5,z351])],[(0,[z12,z1,z2,z3,z4,z187]),(0,[z0,z1,z2,z5,z315,z233])],[(0,[z582,z1,z2,z3,z4,z8]),(0,[z1,z3,z4,z8,z5,z175]),(0,[z0,z1,z2,z3,z877,z5])]],
   [[(0,[z75,z1,z485,z3,z4,z5]),(0,[z869,z0,z252,z2,z3,z5]),(0,[z0,z2,z3,z4,z5,z878]),(0,[z13,z2,z3,z4,z522,z5]),(0,[z12,z117,z68,z3,z4,z5]),(0,[z0,z153,z2,z79,z4,z5]),(0,[z0,z1,z2,z156,z482,z5])],[(0,[z120,z54,z2,z3,z4,z5]),(0,[z0,z879,z2,z3,z4,z5]),(0,[z0,z2,z3,z4,z5,z880]),(0,[z0,z2,z330,z3,z5,z145])],[(0,[z0,z1,z341,z2,z4,z5]),(0,[z881,z1,z2,z3,z4,z5]),(0,[z50,z0,z1,z3,z172,z5]),(0,[z0,z121,z1,z2,z144,z5]),(0,[z0,z1,z41,z3,z33,z5]),(0,[z0,z1,z156,z44,z193,z5])],[(0,[z97,z2,z3,z4,z197,z5]),(0,[z1,z2,z4,z8,z5,z199])],[(0,[z151,z217,z54,z3,z4,z5]),(0,[z203,z54,z2,z3,z4,z5]),(0,[z0,z1,z196,z2,z5,z238]),(0,[z0,z1,z496,z4,z45,z5])],[(0,[z39,z1,z2,z3,z882,z5]),(0,[z0,z1,z2,z4,z749,z5])],[(0,[z217,z1,z3,z4,z8,z5]),(0,[z12,z1,z2,z3,z883,z5]),(0,[z884,z1,z2,z3,z4,z5]),(0,[z12,z1,z2,z3,z5,z233]),(0,[z0,z1,z2,z3,z885,z5])],[(0,[z0,z876,z252,z2,z4,z5]),(0,[z1,z496,z3,z4,z8,z5]),(0,[z0,z886,z2,z3,z4,z5])],[(0,[z50,z0,z2,z3,z259,z5]),(0,[z0,z1,z2,z4,z254,z5]),(0,[z63,z0,z1,z4,z238,z18]),(0,[z1,z3,z4,z5,z175,z310])],[(0,[z0,z1,z2,z3,z4,z5]),(0,[z1,z2,z4,z144,z8,z5]),(0,[z318,z68,z2,z3,z4,z5]),(0,[z1,z2,z3,z887,z4,z5]),(0,[z888,z0,z2,z3,z4,z5])],[(0,[z53,z0,z1,z474,z2,z3]),(0,[z176,z0,z1,z130,z2,z3]),(0,[z0,z1,z889,z2,z3,z5]),(0,[z50,z0,z49,z2,z45,z5])],[(0,[z50,z0,z2,z3,z177,z5])],[(0,[z176,z11,z1,z2,z3,z4]),(0,[z1,z2,z3,z882,z38,z5]),(0,[z50,z2,z3,z113,z8,z5]),(0,[z0,z1,z2,z3,z890,z5])],[(0,[z120,z11,z2,z3,z4,z5]),(0,[z0,z1,z2,z44,z749,z5]),(0,[z0,z1,z496,z4,z74,z5])],[(0,[z176,z0,z484,z1,z3,z4]),(0,[z12,z1,z709,z3,z4,z5]),(0,[z891,z1,z2,z3,z4,z5]),(0,[z50,z0,z2,z3,z715,z5]),(0,[z51,z1,z3,z4,z5,z205])],[(0,[z12,z252,z2,z3,z4,z5]),(0,[z0,z892,z2,z3,z4,z5]),(0,[z12,z29,z2,z3,z112,z4]),(0,[z0,z1,z2,z4,z74,z263]),(0,[z1,z2,z3,z4,z893,z5]),(0,[z0,z1,z80,z129,z4,z5])]],
   [[(0,[z0,z1,z2,z3,z894,z5])],[(0,[z12,z856,z1,z2,z4,z5])],[(0,[z0,z54,z2,z652,z4,z5]),(0,[z0,z56,z252,z3,z4,z5]),(0,[z1,z2,z3,z420,z8,z5]),(0,[z0,z1,z2,z3,z715,z5]),(0,[z0,z895,z2,z3,z4,z5])],[(0,[z12,z1,z2,z3,z4,z492])],[(0,[z0,z896,z2,z3,z4,z5]),(0,[z9,z2,z3,z4,z5,z398]),(0,[z897,z0,z1,z3,z4,z5]),(0,[z898,z0,z2,z3,z4,z5]),(0,[z73,z0,z25,z2,z4,z146])],[(0,[z0,z899,z2,z3,z4,z5]),(0,[z0,z49,z2,z4,z93,z5]),(0,[z29,z0,z2,z3,z420,z5]),(0,[z1,z2,z105,z352,z4,z74])],[(0,[z12,z1,z2,z3,z4,z472]),(0,[z1,z3,z4,z8,z5,z147]),(0,[z0,z1,z3,z4,z900,z5]),(0,[z0,z2,z3,z4,z901,z5]),(0,[z0,z1,z2,z811,z4,z5])],[(0,[z0,z1,z2,z4,z5,z902]),(0,[z12,z1,z496,z3,z4,z5]),(0,[z0,z153,z2,z740,z4,z5]),(0,[z318,z2,z79,z3,z4,z5]),(0,[z0,z2,z3,z4,z5,z903]),(0,[z0,z755,z354,z3,z4,z5])],[(0,[z176,z50,z0,z2,z3,z4]),(0,[z0,z904,z2,z3,z4,z5]),(0,[z0,z1,z2,z905,z4,z5]),(1,[z1,z2,z3,z4,z728]),(0,[z0,z153,z2,z79,z420,z5]),(0,[z906,z1,z2,z3,z4,z5])],[(0,[z0,z1,z907,z3,z4,z5]),(0,[z439,z0,z1,z87,z4,z5]),(0,[z0,z1,z505,z114,z4,z5])],[(0,[z0,z104,z2,z3,z4,z5]),(0,[z276,z1,z2,z3,z5,z233]),(0,[z548,z1,z223,z2,z4,z5])],[(0,[z0,z1,z2,z3,z908,z5]),(0,[z0,z1,z909,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z910]),(0,[z73,z0,z2,z4,z145,z146]),(0,[z1,z911,z2,z3,z4,z5])],[(0,[z0,z912,z1,z3,z4,z5]),(0,[z0,z832,z186,z3,z4,z5]),(0,[z0,z2,z4,z5,z199,z416])],[(0,[z1,z2,z3,z4,z5,z913]),(0,[z0,z1,z914,z3,z4,z5])],[(0,[z0,z11,z2,z652,z4,z5]),(0,[z353,z1,z2,z3,z4,z8])],[(0,[z0,z915,z2,z3,z4,z5]),(0,[z1,z2,z3,z916,z4,z5]),(0,[z0,z1,z2,z3,z917,z5]),(0,[z0,z1,z2,z26,z297,z5]),(0,[z0,z49,z2,z4,z144,z5])]],
   [[(0,[z1,z474,z2,z3,z4,z8]),(0,[z0,z137,z2,z3,z4,z168]),(0,[z0,z918,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z882,z5]),(0,[z12,z1,z2,z156,z44,z5]),(0,[z50,z0,z2,z3,z113,z5]),(0,[z0,z1,z80,z3,z247,z5]),(0,[z0,z1,z80,z3,z501,z5])],[(0,[z0,z1,z2,z3,z919,z5]),(0,[z920,z0,z1,z2,z4,z5]),(0,[z0,z1,z2,z3,z420,z5])],[(0,[z1,z2,z3,z4,z5,z921]),(0,[z50,z120,z2,z3,z113,z5]),(0,[z0,z1,z4,z172,z144,z5])],[(0,[z922,z0,z1,z2,z3,z4]),(0,[z0,z923,z2,z3,z4,z5]),(0,[z257,z0,z1,z41,z3,z5])],[],[(0,[z176,z1,z2,z3,z4,z8]),(0,[z0,z1,z4,z5,z315,z552]),(0,[z0,z1,z378,z4,z5,z147])],[(0,[z257,z12,z1,z2,z3,z4]),(0,[z12,z1,z2,z3,z5,z462]),(0,[z1,z2,z4,z8,z5,z924]),(0,[z0,z2,z3,z112,z237,z5]),(0,[z0,z1,z2,z3,z5,z351])],[(0,[z49,z2,z69,z4,z8,z5]),(0,[z0,z1,z3,z43,z237,z5]),(0,[z0,z2,z3,z925,z4,z5]),(0,[z926,z1,z2,z3,z4,z5])],[(0,[z12,z1,z3,z4,z5,z552]),(0,[z0,z153,z1,z2,z237,z5])],[(0,[z19,z1,z2,z178,z4,z5]),(0,[z1,z2,z3,z927,z4,z5]),(0,[z50,z0,z188,z2,z3,z5]),(0,[z1,z928,z2,z3,z4,z5])],[(1,[z1,z2,z929,z4,z5]),(0,[z1,z2,z3,z4,z8,z609]),(0,[z930,z1,z2,z3,z4,z5]),(0,[z0,z25,z496,z3,z4,z5])],[(0,[z0,z1,z800,z3,z4,z5])],[(0,[z12,z1,z2,z3,z4,z323]),(0,[z12,z1,z2,z931,z4,z5])],[(0,[z0,z932,z2,z3,z4,z5]),(0,[z19,z1,z2,z929,z4,z5]),(0,[z933,z1,z2,z3,z4,z5]),(0,[z934,z1,z2,z3,z4,z5])],[(0,[z119,z54,z2,z3,z4,z5]),(0,[z0,z1,z935,z3,z4,z5])],[(0,[z0,z1,z22,z652,z4,z5]),(0,[z0,z1,z2,z4,z5,z936])]],
   [[(0,[z0,z1,z3,z4,z937,z5]),(0,[z1,z2,z3,z4,z5,z728]),(0,[z0,z938,z2,z3,z4,z5]),(0,[z240,z1,z2,z3,z77,z184])],[(0,[z0,z1,z2,z939,z4,z5]),(0,[z39,z1,z535,z2,z3,z5]),(0,[z1,z218,z3,z4,z8,z5])],[(0,[z0,z940,z2,z3,z4,z5]),(0,[z12,z721,z13,z3,z4,z5]),(0,[z12,z1,z80,z3,z81,z5])],[(0,[z0,z2,z3,z941,z4,z5]),(0,[z0,z942,z2,z3,z4,z5]),(0,[z165,z0,z1,z2,z114,z200])],[(0,[z12,z13,z2,z3,z4,z92]),(0,[z0,z943,z2,z3,z4,z5]),(0,[z0,z1,z2,z26,z4,z5]),(0,[z0,z1,z20,z4,z225,z5])],[],[(0,[z319,z1,z2,z3,z4,z5]),(0,[z12,z775,z2,z3,z4,z5]),(0,[z12,z1,z2,z3,z4,z377]),(0,[z0,z121,z2,z3,z580,z5]),(0,[z0,z1,z17,z3,z4,z804])],[],[(0,[z0,z1,z944,z3,z4,z5]),(0,[z1,z2,z3,z4,z135,z8]),(0,[z0,z49,z2,z481,z4,z5]),(0,[z945,z1,z2,z3,z4,z5])],[(0,[z0,z1,z221,z156,z4,z5])],[(0,[z12,z737,z13,z3,z4,z5]),(0,[z0,z1,z2,z3,z946,z5])],[(0,[z12,z1,z2,z3,z4,z8]),(0,[z0,z2,z3,z715,z113,z5])],[(0,[z276,z1,z3,z4,z5,z552]),(0,[z0,z1,z196,z3,z33,z5]),(0,[z0,z730,z2,z3,z4,z5]),(0,[z0,z1,z496,z330,z3,z5])],[(0,[z0,z1,z2,z947,z4,z5]),(0,[z0,z948,z2,z3,z4,z5]),(0,[z90,z1,z2,z3,z38,z5]),(0,[z0,z1,z2,z330,z156,z5])],[(0,[z0,z889,z252,z2,z3,z5])],[(0,[z63,z0,z1,z196,z3,z18])]],
   [[(0,[z7,z1,z2,z3,z4,z728]),(0,[z0,z1,z2,z3,z949,z5]),(0,[z0,z1,z2,z3,z950,z5]),(0,[z0,z1,z2,z330,z95,z5]),(0,[z216,z0,z269,z3,z4,z5])],[(0,[z0,z951,z2,z3,z4,z5]),(0,[z0,z1,z952,z3,z4,z5])],[(0,[z1,z446,z2,z3,z4,z5]),(0,[z73,z0,z1,z496,z4,z146]),(0,[z73,z0,z1,z2,z462,z146]),(0,[z165,z0,z1,z2,z378,z200])],[(0,[z395,z0,z56,z3,z4,z5]),(0,[z953,z1,z2,z3,z4,z5]),(0,[z0,z1,z354,z3,z4,z5]),(0,[z954,z1,z2,z3,z4,z5])],[(0,[z12,z246,z1,z2,z3,z4])],[(0,[z12,z98,z1,z2,z4,z5]),(0,[z0,z2,z3,z4,z5,z416]),(0,[z0,z41,z3,z259,z33,z5])],[(0,[z55,z252,z46,z3,z4,z5]),(0,[z1,z955,z2,z3,z4,z5])],[(0,[z0,z2,z3,z4,z580,z5]),(0,[z0,z1,z956,z3,z4,z5]),(0,[z2,z3,z4,z5,z416,z362])],[(0,[z12,z1,z17,z3,z4,z125]),(0,[z957,z1,z2,z3,z4,z5])],[(0,[z1,z2,z3,z4,z8,z426])],[(0,[z1,z3,z193,z4,z8,z5]),(0,[z0,z2,z3,z4,z5,z870]),(0,[z0,z958,z2,z3,z4,z5])],[(0,[z959,z0,z1,z2,z3,z5]),(0,[z0,z153,z79,z43,z4,z5]),(0,[z0,z1,z80,z354,z3,z5]),(0,[z216,z2,z3,z4,z5,z362])],[(0,[z9,z176,z1,z2,z3,z4]),(0,[z12,z1,z960,z3,z4,z5]),(0,[z12,z29,z1,z2,z3,z4]),(0,[z1,z2,z3,z4,z5,z961]),(0,[z0,z1,z3,z4,z125,z804])],[(0,[z0,z1,z490,z3,z4,z5]),(0,[z0,z1,z3,z4,z5,z962]),(0,[z12,z1,z2,z963,z4,z5]),(0,[z765,z0,z2,z3,z4,z5]),(0,[z1,z2,z964,z3,z4,z5]),(0,[z210,z1,z2,z105,z4,z74])],[(0,[z120,z202,z2,z3,z4,z5]),(0,[z524,z13,z2,z3,z4,z5]),(0,[z965,z1,z2,z3,z4,z5])],[(0,[z50,z0,z130,z2,z3,z5]),(0,[z13,z2,z3,z4,z38,z5]),(0,[z0,z966,z270,z3,z4,z5]),(0,[z0,z137,z13,z2,z3,z4]),(0,[z0,z2,z79,z4,z144,z5])]],
   [[(0,[z19,z0,z1,z490,z4,z5]),(0,[z12,z1,z2,z3,z4,z414]),(0,[z0,z117,z3,z536,z4,z5]),(0,[z0,z1,z967,z3,z4,z5]),(0,[z968,z0,z2,z3,z4,z5])],[(0,[z969,z1,z2,z3,z4,z5]),(0,[z29,z0,z2,z3,z4,z118])],[(0,[z0,z49,z98,z2,z4,z5]),(0,[z0,z1,z2,z3,z970,z5])],[(0,[z0,z1,z130,z2,z3,z5]),(0,[z1,z2,z3,z4,z5,z971])],[(0,[z0,z217,z1,z130,z3,z5]),(0,[z12,z29,z137,z2,z3,z4])],[(0,[z0,z256,z11,z2,z4,z5]),(0,[z0,z1,z2,z4,z5,z972])],[(0,[z0,z1,z2,z973,z4,z5]),(0,[z0,z974,z2,z3,z4,z5]),(0,[z1,z3,z43,z4,z8,z5]),(0,[z0,z1,z2,z3,z975,z5]),(0,[z0,z1,z2,z288,z45,z5])],[(0,[z0,z13,z2,z3,z4,z5]),(0,[z0,z1,z2,z4,z5,z976]),(0,[z977,z1,z2,z3,z4,z5])],[(0,[z0,z1,z3,z59,z33,z5]),(0,[z0,z1,z2,z105,z4,z776])],[(0,[z0,z1,z978,z3,z4,z5]),(0,[z0,z137,z637,z2,z3,z4]),(0,[z0,z2,z3,z580,z237,z5]),(0,[z0,z1,z2,z3,z4,z810]),(0,[z0,z2,z979,z4,z259,z5])],[(0,[z0,z2,z3,z297,z111,z5]),(0,[z980,z1,z2,z3,z4,z5]),(0,[z0,z1,z196,z354,z3,z5])],[(0,[z0,z1,z2,z981,z4,z5]),(0,[z75,z286,z1,z3,z4,z5]),(0,[z982,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z983,z4,z5])],[(0,[z53,z1,z2,z3,z8,z5]),(0,[z12,z189,z2,z3,z4,z5]),(0,[z1,z2,z984,z4,z8,z5]),(0,[z0,z2,z3,z259,z232,z5]),(0,[z0,z121,z2,z112,z144,z5]),(0,[z985,z1,z2,z3,z4,z5]),(0,[z986,z1,z2,z3,z4,z5]),(0,[z511,z0,z1,z2,z4,z146])],[(0,[z0,z1,z2,z987,z3,z5]),(0,[z1,z2,z178,z4,z5,z314]),(0,[z39,z1,z2,z3,z394,z5]),(0,[z0,z784,z13,z2,z3,z5]),(0,[z50,z0,z2,z3,z232,z5]),(0,[z0,z1,z196,z3,z125,z5])],[(0,[z12,z1,z2,z3,z4,z173]),(0,[z12,z1,z2,z818,z4,z5]),(0,[z12,z29,z68,z2,z3,z4]),(0,[z1,z313,z3,z4,z255,z5]),(0,[z0,z1,z2,z988,z3,z5])],[(0,[z0,z989,z2,z3,z4,z5]),(0,[z12,z1,z2,z652,z4,z5]),(0,[z0,z1,z990,z3,z4,z5]),(0,[z240,z886,z2,z3,z4,z5])]],
   [[(0,[z12,z2,z3,z4,z5,z207]),(0,[z0,z56,z1,z3,z232,z5]),(0,[z0,z1,z262,z66,z4,z5]),(0,[z0,z153,z1,z43,z4,z5]),(0,[z0,z1,z41,z3,z742,z5]),(0,[z1,z2,z330,z3,z5,z310]),(0,[z0,z2,z991,z3,z4,z5])],[(0,[z55,z1,z567,z3,z4,z5]),(0,[z240,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z232,z5])],[(0,[z151,z13,z2,z3,z4,z5]),(0,[z176,z0,z2,z79,z3,z4]),(0,[z0,z1,z992,z2,z4,z5]),(0,[z189,z2,z3,z4,z8,z5])],[(0,[z1,z130,z2,z3,z8,z5]),(0,[z12,z198,z2,z3,z4,z5]),(0,[z560,z1,z3,z4,z5,z370])],[(0,[z0,z1,z2,z3,z993,z5]),(0,[z12,z29,z49,z2,z3,z4])],[(0,[z12,z1,z2,z3,z77,z184]),(0,[z1,z2,z288,z45,z8,z5])],[(0,[z0,z1,z2,z994,z4,z5]),(0,[z0,z1,z22,z3,z4,z5]),(0,[z995,z1,z2,z3,z4,z5]),(0,[z165,z216,z0,z2,z3,z5]),(0,[z216,z0,z2,z378,z4,z5])],[(0,[z0,z1,z2,z996,z3,z5]),(0,[z101,z1,z525,z3,z4,z5]),(0,[z997,z1,z2,z3,z4,z5]),(0,[z998,z1,z2,z3,z4,z5])],[(0,[z0,z589,z1,z474,z2,z4]),(0,[z0,z1,z2,z3,z999,z5]),(0,[z1000,z0,z1,z2,z3,z5]),(0,[z165,z0,z1,z2,z95,z200])],[(0,[z75,z1,z341,z47,z4,z5]),(0,[z210,z1,z2,z3,z4,z5]),(0,[z0,z1,z86,z32,z4,z5]),(0,[z0,z1,z1001,z3,z4,z5]),(0,[z0,z1,z41,z3,z612,z5])],[(0,[z176,z0,z2,z3,z4,z52]),(0,[z12,z834,z2,z3,z4,z5]),(0,[z2,z3,z4,z8,z5,z1002]),(0,[z0,z1,z2,z3,z5,z1003]),(0,[z0,z1,z1004,z3,z4,z5]),(0,[z0,z1,z2,z3,z1005,z5]),(0,[z0,z1,z2,z4,z5,z199])],[(0,[z0,z2,z3,z5,z462,z145])],[(0,[z63,z12,z1,z3,z4,z18]),(0,[z1,z2,z3,z140,z183,z5]),(0,[z0,z1006,z2,z3,z4,z5]),(0,[z63,z548,z1,z3,z4,z18]),(0,[z73,z0,z1,z2,z330,z5])],[(0,[z0,z256,z54,z2,z4,z5]),(0,[z0,z1,z80,z129,z81,z5]),(0,[z0,z1,z2,z3,z77,z873])],[(0,[z0,z1007,z2,z3,z4,z5]),(0,[z0,z1008,z214,z2,z3,z5]),(0,[z0,z771,z1,z2,z4,z5]),(0,[z1009,z1,z2,z3,z4,z5]),(0,[z0,z153,z2,z536,z4,z5])],[(0,[z0,z589,z1,z2,z4,z5]),(0,[z0,z1,z1010,z3,z4,z5]),(0,[z0,z496,z3,z4,z5,z145])]],
   [[(0,[z0,z1,z2,z1011,z4,z5]),(0,[z219,z1,z2,z3,z4,z8]),(0,[z12,z1,z844,z3,z4,z5]),(0,[z0,z68,z832,z3,z4,z5])],[(0,[z176,z39,z1,z2,z3,z4]),(0,[z1,z3,z4,z8,z5,z552]),(0,[z1012,z1,z2,z3,z4,z5]),(0,[z1013,z1,z2,z3,z4,z5]),(0,[z0,z1,z223,z4,z33,z5])],[(0,[z0,z497,z2,z3,z4,z5]),(0,[z1014,z1,z2,z3,z4,z5]),(0,[z1015,z1,z2,z3,z4,z5])],[(0,[z50,z39,z54,z2,z3,z5]),(0,[z176,z0,z217,z1,z3,z4]),(0,[z12,z1,z2,z3,z4,z379]),(0,[z1,z800,z47,z3,z4,z5]),(0,[z0,z1016,z1,z3,z4,z5]),(0,[z12,z137,z1,z2,z3,z4]),(0,[z1,z2,z95,z4,z8,z5]),(0,[z0,z1,z2,z95,z4,z5])],[(0,[z0,z1,z2,z3,z4,z1017]),(0,[z0,z121,z1,z354,z3,z5]),(0,[z1,z2,z3,z1018,z4,z5])],[(0,[z0,z1,z2,z1019,z4,z5]),(0,[z12,z137,z2,z3,z4,z111]),(0,[z12,z2,z3,z4,z259,z5]),(0,[z1020,z1,z2,z3,z4,z5])],[(0,[z0,z1021,z2,z3,z4,z5]),(0,[z0,z2,z3,z4,z1022,z5]),(0,[z0,z1,z1023,z3,z4,z5]),(0,[z0,z56,z1,z26,z4,z5]),(0,[z50,z0,z1,z2,z144,z5]),(0,[z0,z2,z3,z4,z810,z52]),(0,[z0,z1,z2,z114,z4,z5])],[(0,[z0,z54,z2,z3,z297,z5]),(0,[z12,z1,z266,z3,z4,z5])],[(0,[z1,z847,z2,z3,z4,z5]),(0,[z302,z54,z2,z3,z4,z5]),(0,[z0,z51,z1,z3,z4,z5]),(0,[z1024,z1,z2,z3,z4,z5]),(0,[z0,z1,z1025,z3,z4,z5])],[(0,[z12,z395,z1,z2,z3,z4]),(0,[z0,z1,z2,z194,z297,z5]),(0,[z0,z1,z1026,z3,z4,z5]),(0,[z0,z1,z330,z3,z5,z175])],[(0,[z12,z216,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z1027]),(0,[z63,z0,z1,z223,z4,z5]),(0,[z0,z104,z2,z3,z5,z351]),(0,[z372,z2,z3,z4,z5,z416])],[(0,[z202,z54,z2,z3,z4,z5]),(0,[z0,z130,z270,z2,z3,z5]),(0,[z12,z585,z1,z2,z3,z4]),(0,[z0,z1016,z214,z3,z4,z5]),(0,[z50,z0,z2,z3,z411,z5]),(0,[z0,z1,z2,z1028,z4,z5]),(0,[z29,z0,z256,z2,z4,z52]),(0,[z0,z256,z1,z2,z5,z233]),(0,[z0,z1,z2,z1029,z3,z5])],[(0,[z302,z203,z2,z3,z4,z5]),(0,[z1,z196,z2,z3,z8,z5]),(0,[z0,z1,z2,z4,z74,z532])],[(0,[z0,z743,z2,z3,z4,z5]),(0,[z0,z1,z2,z1030,z4,z5]),(0,[z0,z51,z3,z4,z111,z5])],[(0,[z0,z49,z214,z2,z4,z5]),(0,[z12,z270,z2,z3,z4,z5]),(0,[z0,z1,z129,z4,z33,z5]),(0,[z0,z1,z223,z196,z2,z5])],[(0,[z0,z1,z2,z3,z1031,z5])]],
   [[(0,[z0,z1,z2,z3,z1032,z4]),(0,[z0,z1,z1033,z3,z4,z5])],[(0,[z12,z784,z1,z2,z3,z5]),(0,[z12,z1,z2,z3,z297,z5]),(0,[z0,z117,z3,z4,z5,z646]),(0,[z0,z1,z223,z80,z4,z5]),(0,[z0,z2,z3,z1034,z4,z5])],[(0,[z121,z2,z3,z112,z8,z5]),(0,[z29,z0,z2,z194,z4,z5]),(0,[z29,z276,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z5,z1035])],[(0,[z0,z11,z2,z3,z297,z5]),(0,[z0,z1,z1036,z3,z4,z5])],[(0,[z302,z11,z2,z3,z4,z5]),(0,[z0,z1037,z2,z3,z4,z5])],[(0,[z0,z1,z1038,z3,z4,z5]),(0,[z0,z1,z3,z4,z172,z5]),(0,[z0,z1,z677,z3,z33,z5]),(0,[z0,z2,z3,z4,z5,z1039])],[(0,[z448,z2,z3,z4,z8,z5]),(0,[z650,z0,z1,z3,z33,z5])],[(0,[z176,z151,z1,z2,z3,z4]),(0,[z53,z0,z1,z2,z3,z5]),(0,[z12,z1,z2,z3,z673,z4]),(0,[z276,z137,z1,z2,z3,z4]),(0,[z1040,z1,z2,z3,z4,z5])],[(0,[z12,z1,z2,z3,z792,z5]),(0,[z0,z1041,z2,z3,z4,z5])],[(0,[z12,z13,z2,z3,z4,z8]),(0,[z179,z1,z2,z3,z522,z5]),(0,[z0,z1,z2,z441,z45,z5])],[(0,[z0,z98,z2,z79,z4,z5]),(0,[z0,z1,z2,z4,z5,z1042]),(0,[z0,z1043,z2,z3,z4,z5]),(0,[z0,z1,z2,z929,z4,z5]),(0,[z0,z1044,z2,z3,z4,z5]),(0,[z12,z29,z56,z2,z3,z4]),(0,[z50,z0,z2,z194,z4,z5]),(0,[z0,z218,z3,z4,z111,z5])],[(0,[z0,z1045,z270,z2,z4,z5]),(0,[z0,z56,z335,z3,z4,z5]),(0,[z29,z0,z218,z3,z4,z5]),(0,[z0,z1,z80,z3,z742,z5]),(0,[z1,z496,z3,z4,z5,z310]),(0,[z0,z1046,z2,z3,z4,z5])],[(0,[z1,z2,z3,z4,z8,z5])],[(0,[z0,z1,z2,z4,z5,z924]),(0,[z0,z1,z3,z193,z4,z5]),(0,[z0,z1,z2,z3,z5,z1047]),(0,[z73,z0,z1,z2,z4,z355])],[(0,[z12,z879,z2,z3,z4,z5]),(0,[z0,z1,z2,z194,z4,z5]),(0,[z294,z0,z51,z1,z3,z5])],[(0,[z176,z0,z98,z1,z2,z4]),(0,[z12,z1,z341,z2,z4,z5]),(0,[z12,z1,z41,z3,z33,z5]),(0,[z7,z1,z446,z2,z3,z4]),(0,[z1,z86,z66,z4,z8,z5])]],
   [[(0,[z0,z203,z2,z3,z4,z5]),(0,[z0,z2,z3,z4,z111,z187]),(0,[z29,z0,z2,z3,z4,z810])],[(0,[z1048,z1,z2,z3,z4,z5])],[(0,[z19,z497,z2,z178,z4,z5]),(0,[z280,z1,z2,z3,z394,z5]),(0,[z1,z2,z4,z8,z5,z315]),(0,[z0,z1,z1049,z3,z4,z5]),(0,[z0,z1,z2,z3,z1050,z5]),(0,[z0,z1,z223,z4,z125,z5]),(0,[z0,z1051,z1,z3,z4,z5])],[(0,[z0,z214,z2,z3,z4,z5]),(0,[z55,z189,z46,z3,z4,z5]),(0,[z0,z121,z270,z2,z3,z5]),(0,[z50,z0,z2,z3,z102,z5]),(0,[z50,z0,z218,z3,z4,z5]),(0,[z0,z1,z3,z742,z33,z5]),(0,[z63,z0,z3,z4,z207,z18])],[(0,[z0,z1,z1052,z3,z4,z5])],[(0,[z0,z1053,z2,z3,z4,z5])],[(0,[z12,z1,z2,z3,z4,z5]),(0,[z0,z202,z2,z3,z4,z5]),(0,[z1,z455,z2,z4,z8,z5]),(0,[z0,z1,z1054,z2,z3,z5]),(0,[z50,z0,z2,z3,z613,z5]),(0,[z216,z0,z3,z4,z5,z147])],[(0,[z151,z54,z2,z3,z4,z5]),(0,[z0,z217,z1,z3,z4,z5]),(0,[z0,z1,z2,z3,z1055,z5]),(0,[z0,z1,z2,z984,z4,z5]),(0,[z0,z1,z218,z3,z4,z5]),(0,[z0,z1,z2,z288,z626,z5])],[(0,[z1056,z0,z1,z2,z3,z4]),(0,[z1057,z1,z2,z3,z4,z5])],[(0,[z53,z0,z68,z2,z3,z5]),(0,[z390,z11,z2,z3,z4,z5]),(0,[z0,z2,z3,z4,z1058,z5]),(0,[z0,z1,z2,z1059,z4,z5]),(0,[z0,z2,z3,z4,z1060,z5]),(0,[z63,z0,z1,z3,z4,z18])],[(0,[z12,z176,z1,z2,z3,z4]),(0,[z75,z1,z455,z47,z4,z5]),(0,[z50,z318,z2,z3,z113,z5])],[(0,[z0,z484,z98,z1,z4,z5]),(0,[z0,z98,z217,z1,z4,z5]),(0,[z1,z221,z3,z4,z8,z5]),(0,[z0,z1061,z2,z3,z4,z5])],[(0,[z0,z1,z2,z1062,z4,z5]),(1,[z0,z1,z3,z742,z5])],[(0,[z1,z2,z3,z4,z5,z205]),(0,[z29,z0,z22,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z1063]),(0,[z548,z1,z196,z2,z3,z5])],[(0,[z0,z1064,z2,z3,z4,z5])],[(0,[z1,z223,z2,z4,z8,z5]),(0,[z0,z1,z129,z4,z125,z5]),(0,[z372,z1,z2,z4,z5,z199])]],
   [[(0,[z48,z1,z266,z342,z4,z5]),(0,[z2,z3,z4,z259,z8,z5]),(0,[z0,z1,z3,z5,z462,z175])],[(0,[z0,z217,z252,z3,z4,z5]),(0,[z1,z46,z3,z4,z5,z370]),(0,[z1,z3,z4,z172,z8,z5]),(0,[z1,z840,z3,z4,z8,z5]),(0,[z2,z3,z4,z8,z5,z145]),(0,[z1065,z0,z1,z2,z3,z5]),(0,[z0,z1,z3,z1066,z4,z5])],[(0,[z0,z56,z344,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z873])],[(0,[z511,z12,z1,z2,z3,z4]),(0,[z0,z153,z2,z4,z580,z5])],[(0,[z0,z54,z2,z3,z420,z5]),(0,[z29,z0,z256,z2,z4,z5]),(0,[z548,z1,z2,z4,z5,z238])],[(0,[z9,z12,z1,z2,z3,z4]),(0,[z0,z2,z4,z580,z144,z5]),(1,[z0,z1,z2,z749,z5])],[(0,[z12,z1,z2,z3,z4,z531]),(1,[z0,z832,z3,z4,z5])],[(0,[z203,z2,z3,z4,z8,z5]),(0,[z12,z104,z2,z3,z4,z5]),(0,[z1,z2,z652,z4,z8,z5]),(0,[z0,z1,z3,z328,z33,z5])],[(0,[z0,z1,z2,z3,z1067,z5]),(0,[z19,z489,z1,z2,z4,z5]),(0,[z12,z1,z2,z3,z908,z5])],[(0,[z0,z217,z68,z3,z4,z5]),(0,[z0,z25,z2,z3,z4,z5]),(0,[z63,z0,z1,z3,z4,z287])],[(0,[z276,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z4,z5,z1068]),(0,[z50,z0,z2,z3,z580,z5])],[(0,[z0,z1,z2,z1069,z4,z5])],[(0,[z0,z1,z3,z4,z5,z805]),(0,[z12,z915,z2,z3,z4,z5]),(0,[z0,z1,z1070,z2,z4,z5]),(0,[z56,z186,z3,z4,z8,z5]),(0,[z1071,z1,z2,z3,z4,z5])],[(0,[z12,z1,z2,z3,z4,z625])],[(0,[z0,z1,z2,z1072,z4,z5]),(0,[z12,z1,z2,z3,z919,z5]),(0,[z12,z1,z2,z3,z420,z5]),(0,[z0,z2,z3,z420,z111,z5]),(0,[z0,z51,z256,z1,z4,z5])],[(0,[z0,z1,z218,z3,z420,z5]),(0,[z1,z2,z3,z4,z5,z1073])]],
   [[(0,[z12,z1,z2,z3,z4,z633]),(0,[z0,z11,z2,z3,z420,z5]),(0,[z12,z923,z2,z3,z4,z5]),(0,[z12,z203,z2,z3,z4,z92])],[(0,[z0,z2,z3,z4,z5,z145]),(0,[z0,z25,z2,z156,z4,z5])],[(0,[z0,z1,z2,z1074,z3,z4]),(0,[z0,z1,z711,z3,z4,z5]),(0,[z1,z2,z1075,z4,z8,z5]),(0,[z0,z49,z2,z69,z4,z5])],[(0,[z19,z214,z2,z178,z4,z5]),(0,[z0,z1,z3,z1076,z4,z5]),(0,[z1,z17,z36,z3,z4,z125]),(0,[z1077,z1,z2,z3,z4,z5])],[(0,[z0,z2,z832,z3,z4,z5]),(0,[z0,z2,z3,z4,z5,z810]),(0,[z0,z1078,z2,z3,z4,z5]),(0,[z0,z2,z3,z4,z5,z1079]),(0,[z0,z1,z221,z4,z74,z5])],[(0,[z0,z1,z1080,z3,z4,z5]),(0,[z216,z2,z3,z4,z8,z5]),(0,[z0,z1,z2,z1081,z4,z5])],[(0,[z165,z12,z1,z2,z3,z200]),(0,[z0,z721,z1,z3,z4,z5]),(0,[z0,z1,z2,z4,z5,z315]),(0,[z0,z1,z2,z3,z1082,z5]),(0,[z437,z50,z0,z2,z3,z5]),(0,[z0,z1,z3,z1083,z4,z5])],[(0,[z0,z1,z1084,z3,z4,z5]),(0,[z0,z724,z2,z3,z4,z5]),(0,[z0,z1,z2,z725,z4,z5]),(0,[z0,z1,z3,z4,z5,z1085]),(0,[z1,z2,z3,z4,z5,z1086]),(0,[z0,z1,z2,z3,z4,z776])],[(0,[z165,z1,z2,z3,z8,z200])],[(0,[z1,z2,z3,z4,z8,z675]),(0,[z1087,z1,z2,z3,z4,z5]),(0,[z0,z68,z3,z4,z5,z640]),(0,[z0,z1,z2,z4,z5,z1088]),(0,[z0,z1,z20,z87,z4,z5])],[(0,[z0,z1,z2,z1089,z4,z5])],[(1,[z847,z2,z3,z4,z5]),(0,[z12,z56,z186,z3,z4,z5]),(0,[z0,z1,z2,z3,z4,z728]),(0,[z0,z1,z2,z330,z3,z5]),(0,[z0,z1,z1090,z3,z4,z5])],[(0,[z0,z1,z1091,z3,z4,z5]),(0,[z0,z732,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z8,z676]),(0,[z0,z56,z180,z3,z4,z5]),(0,[z0,z121,z1,z3,z193,z5])],[(0,[z12,z856,z13,z2,z4,z5]),(0,[z12,z1,z2,z105,z4,z74]),(0,[z117,z68,z3,z4,z8,z5]),(0,[z0,z2,z3,z4,z5,z1002])],[(0,[z12,z1,z2,z3,z4,z671]),(0,[z12,z1,z221,z3,z4,z5])],[(0,[z55,z0,z1,z341,z4,z5]),(0,[z48,z1,z2,z342,z4,z5]),(0,[z1,z2,z3,z237,z8,z5]),(0,[z1,z3,z4,z5,z147,z362])]],
   [[(0,[z0,z1,z2,z3,z1092,z5]),(0,[z12,z1,z455,z2,z4,z5]),(0,[z0,z153,z2,z4,z5,z274]),(0,[z0,z121,z1,z2,z254,z5]),(0,[z0,z1,z3,z81,z5,z228]),(0,[z0,z1,z2,z330,z45,z5])],[(0,[z0,z1,z2,z3,z1093,z5])],[(0,[z151,z484,z54,z3,z4,z5]),(0,[z0,z1,z3,z1094,z4,z5]),(0,[z11,z847,z2,z3,z4,z5]),(0,[z0,z1,z1095,z3,z4,z5]),(0,[z12,z203,z2,z3,z4,z8]),(0,[z0,z1,z623,z3,z81,z5]),(0,[z0,z121,z2,z652,z112,z5]),(0,[z0,z1,z3,z4,z5,z1096])],[],[(0,[z0,z1097,z2,z3,z4,z5]),(0,[z0,z2,z3,z4,z5,z1098])],[(0,[z1,z46,z800,z3,z4,z5]),(0,[z0,z1,z1008,z2,z3,z5]),(0,[z0,z1,z1099,z3,z4,z5]),(0,[z0,z1,z2,z4,z5,z1100]),(0,[z0,z1101,z2,z3,z4,z5])],[(0,[z1,z2,z3,z4,z8,z696]),(0,[z1102,z0,z1,z3,z4,z5])],[(0,[z12,z220,z1,z2,z3,z4]),(0,[z479,z0,z1,z20,z4,z5]),(0,[z0,z1,z66,z811,z4,z5])],[(0,[z0,z1103,z2,z3,z4,z5]),(0,[z0,z1,z3,z1104,z4,z5]),(0,[z0,z1,z1105,z3,z4,z5])],[(0,[z0,z589,z2,z112,z4,z5]),(0,[z1,z2,z3,z40,z882,z5]),(0,[z0,z1,z2,z4,z1106,z5]),(0,[z0,z1,z2,z330,z74,z5])],[(1,[z1,z2,z3,z882,z5]),(0,[z0,z1,z753,z3,z4,z5]),(0,[z0,z2,z740,z69,z4,z5]),(0,[z1,z2,z3,z5,z462,z310]),(0,[z0,z2,z991,z95,z4,z5])],[(0,[z0,z1,z1107,z3,z4,z5])],[(0,[z252,z2,z3,z4,z8,z5]),(0,[z12,z437,z1,z2,z3,z4])],[(0,[z0,z1,z2,z1108,z4,z5]),(0,[z55,z1,z46,z3,z4,z5]),(0,[z0,z56,z3,z4,z259,z5]),(0,[z1109,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z740,z4,z5]),(0,[z1,z2,z3,z4,z5,z1110])],[(0,[z151,z130,z54,z2,z3,z5]),(0,[z12,z951,z2,z3,z4,z5]),(0,[z0,z1,z2,z1111,z4,z5]),(0,[z1112,z1,z2,z3,z4,z5])],[(0,[z0,z1113,z2,z3,z4,z5]),(0,[z1,z2,z1072,z4,z8,z5]),(0,[z0,z1,z2,z26,z232,z5]),(0,[z0,z1,z3,z4,z5,z1114])]],
   [[(0,[z0,z1,z1115,z2,z3,z5]),(0,[z12,z153,z2,z79,z4,z5])],[(0,[z12,z1,z2,z3,z4,z699]),(0,[z0,z1,z1116,z3,z4,z5]),(0,[z1117,z0,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z1118,z5]),(0,[z0,z153,z218,z79,z4,z5]),(0,[z0,z218,z3,z112,z4,z5]),(0,[z0,z1,z2,z129,z4,z5])],[(0,[z0,z1,z2,z3,z1119,z5]),(0,[z73,z0,z1,z4,z175,z146])],[(0,[z2,z3,z4,z5,z207,z71])],[(0,[z0,z1120,z1,z3,z4,z5]),(0,[z0,z1,z4,z5,z199,z147])],[(0,[z0,z1,z3,z1121,z4,z5]),(0,[z497,z2,z3,z4,z8,z5]),(0,[z63,z1,z3,z4,z8,z18]),(0,[z1,z2,z3,z4,z5,z1122]),(0,[z63,z0,z104,z3,z4,z5])],[(0,[z0,z1,z2,z749,z45,z5])],[(0,[z486,z54,z2,z3,z4,z5]),(0,[z0,z217,z1,z474,z3,z4]),(0,[z12,z1,z2,z3,z4,z6]),(0,[z73,z0,z1,z2,z330,z146]),(0,[z0,z1,z496,z3,z5,z462])],[(0,[z0,z1,z3,z4,z1123,z5]),(0,[z0,z1124,z2,z3,z4,z5]),(0,[z340,z1,z91,z3,z4,z5]),(0,[z12,z1,z2,z4,z254,z5]),(0,[z0,z1,z2,z1125,z4,z5]),(0,[z0,z1,z2,z1126,z4,z5]),(0,[z165,z0,z1,z269,z3,z5])],[(0,[z1117,z0,z214,z2,z3,z5]),(0,[z0,z2,z4,z259,z1127,z5]),(0,[z0,z1,z2,z4,z1127,z5])],[(0,[z82,z203,z2,z3,z4,z5]),(0,[z12,z1,z490,z3,z4,z5]),(0,[z0,z1,z1128,z3,z4,z5]),(0,[z722,z0,z1,z2,z3,z5])],[(0,[z1,z2,z156,z44,z8,z5]),(0,[z294,z0,z1,z3,z5,z552]),(0,[z0,z1,z2,z1129,z4,z5])],[(0,[z0,z1,z223,z2,z4,z5])],[(0,[z1130,z0,z1,z2,z3,z4]),(0,[z0,z1131,z1,z2,z4,z5])],[(0,[z0,z1,z2,z1132,z4,z5])],[(0,[z12,z892,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z1133]),(0,[z1,z2,z3,z4,z5,z1134]),(0,[z0,z1,z1135,z3,z4,z5]),(0,[z0,z1136,z1,z3,z4,z5]),(0,[z0,z1137,z2,z3,z4,z5])]],
   [[(0,[z82,z202,z2,z3,z4,z5]),(0,[z29,z0,z51,z3,z4,z52]),(0,[z0,z942,z2,z95,z4,z5])],[(0,[z1138,z1,z2,z3,z4,z5])],[(0,[z82,z11,z2,z3,z4,z5]),(0,[z53,z0,z49,z2,z3,z5]),(0,[z0,z1,z2,z1139,z4,z5]),(0,[z1140,z0,z1,z2,z4,z5]),(0,[z0,z1,z2,z1141,z4,z5]),(0,[z165,z0,z2,z3,z416,z200])],[(0,[z12,z1,z2,z288,z45,z5]),(0,[z0,z1,z652,z4,z172,z5]),(0,[z0,z1,z20,z811,z4,z5]),(0,[z1,z2,z1142,z3,z4,z5]),(0,[z165,z0,z1,z2,z3,z200])],[(0,[z1143,z0,z2,z3,z4,z5])],[(0,[z0,z1,z2,z1144,z4,z5]),(0,[z1145,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z5,z351,z71])],[(0,[z0,z1,z1146,z3,z4,z5]),(0,[z209,z1,z2,z3,z5,z148]),(0,[z0,z1,z20,z4,z655,z5]),(0,[z63,z0,z1,z129,z4,z5])],[(0,[z0,z1131,z252,z2,z4,z5]),(0,[z90,z1,z2,z3,z882,z5]),(0,[z0,z1,z2,z3,z5,z1147]),(0,[z63,z1,z3,z4,z71,z18]),(0,[z0,z1,z2,z3,z4,z804]),(0,[z165,z0,z1,z2,z3,z873])],[(0,[z0,z56,z3,z4,z172,z5]),(0,[z0,z448,z2,z3,z4,z5]),(0,[z50,z0,z1,z354,z3,z5]),(0,[z0,z434,z1,z87,z4,z5]),(0,[z0,z1148,z2,z3,z4,z5])],[],[(0,[z12,z784,z13,z2,z3,z5]),(0,[z0,z1,z3,z43,z4,z5]),(0,[z0,z1,z2,z156,z247,z5]),(0,[z0,z1,z269,z3,z4,z5])],[(0,[z1,z786,z3,z4,z8,z5]),(0,[z0,z1,z80,z81,z254,z5]),(0,[z210,z1046,z2,z3,z4,z5])],[(0,[z0,z49,z2,z653,z4,z5]),(0,[z12,z989,z2,z3,z4,z5]),(0,[z1,z1149,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z184,z873])],[(0,[z0,z104,z223,z2,z4,z5])],[(0,[z0,z1,z86,z66,z4,z5]),(0,[z0,z1,z2,z5,z351,z238]),(0,[z0,z1,z221,z4,z45,z5])],[(0,[z0,z1,z1150,z3,z4,z5]),(0,[z39,z13,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z5,z1151])]],
   [[(0,[z7,z1,z2,z3,z4,z8]),(0,[z0,z1,z2,z156,z5,z638]),(0,[z0,z1,z354,z95,z4,z5])],[(0,[z0,z1,z2,z3,z5,z1152])],[(0,[z0,z1,z2,z3,z5,z1153]),(0,[z1154,z1,z2,z3,z4,z5]),(0,[z0,z117,z832,z3,z4,z5]),(0,[z1155,z1,z2,z3,z4,z5])],[(0,[z0,z1156,z2,z3,z4,z5]),(0,[z0,z153,z214,z2,z4,z5]),(0,[z0,z1,z354,z114,z4,z5])],[(0,[z1,z2,z3,z8,z5,z1157])],[(0,[z0,z1,z2,z1075,z4,z5]),(0,[z63,z0,z1,z223,z4,z18])],[(0,[z0,z1158,z2,z3,z4,z5]),(0,[z12,z1,z2,z3,z5,z351]),(0,[z104,z2,z3,z4,z8,z5])],[(0,[z12,z1,z2,z4,z5,z199])],[(0,[z12,z29,z13,z2,z3,z4]),(0,[z137,z815,z1,z2,z3,z4]),(0,[z1159,z1,z2,z3,z4,z5]),(0,[z0,z1,z17,z3,z4,z35]),(0,[z0,z1160,z2,z3,z4,z5])],[(0,[z0,z1,z1161,z3,z4,z5]),(0,[z0,z1162,z1,z3,z4,z5]),(0,[z0,z1,z3,z4,z5,z1163]),(0,[z0,z1,z223,z2,z5,z351]),(0,[z0,z1,z3,z4,z744,z5])],[(0,[z0,z1,z2,z3,z1164,z5]),(0,[z294,z0,z11,z2,z3,z5]),(0,[z0,z1,z3,z4,z1165,z5]),(0,[z0,z1166,z2,z3,z4,z5]),(0,[z0,z1,z2,z1167,z4,z5])],[(0,[z165,z216,z0,z2,z3,z200])],[(0,[z12,z589,z1,z2,z4,z5]),(0,[z0,z1,z1168,z2,z4,z5]),(0,[z1,z2,z357,z342,z4,z5]),(0,[z12,z1,z2,z3,z4,z424]),(0,[z0,z2,z3,z4,z111,z625]),(0,[z63,z0,z1,z3,z4,z804])],[(0,[z1169,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z1170,z4,z5]),(0,[z0,z1,z2,z3,z184,z376]),(0,[z0,z1,z3,z4,z5,z147])],[(0,[z0,z121,z1,z2,z95,z5])],[(0,[z12,z497,z2,z3,z4,z5]),(0,[z1,z2,z4,z8,z5,z238]),(0,[z50,z0,z2,z3,z237,z5]),(0,[z63,z0,z1,z3,z4,z495]),(0,[z1171,z0,z1,z3,z4,z5]),(0,[z0,z1,z1172,z3,z4,z5]),(0,[z2,z3,z4,z5,z145,z310]),(0,[z0,z1101,z354,z3,z4,z5])]],
   [[],[(0,[z0,z1,z2,z3,z4,z1173]),(0,[z53,z318,z1,z2,z3,z5]),(0,[z0,z1,z20,z108,z4,z5]),(0,[z0,z737,z1,z3,z4,z5])],[(0,[z0,z1,z2,z3,z1174,z5])],[(0,[z0,z1,z2,z3,z4,z1175]),(0,[z48,z1,z490,z342,z4,z5]),(0,[z0,z1,z2,z3,z237,z5])],[(0,[z0,z1176,z2,z3,z4,z5]),(0,[z19,z1,z396,z2,z4,z5]),(0,[z12,z1,z2,z26,z4,z5]),(0,[z0,z1,z196,z80,z3,z5])],[(0,[z48,z1,z2,z641,z4,z5]),(0,[z12,z51,z1,z3,z4,z5])],[(0,[z1,z2,z800,z3,z4,z5]),(0,[z12,z1,z2,z3,z4,z421]),(0,[z1,z3,z4,z8,z5,z855])],[(0,[z50,z0,z270,z2,z3,z5]),(0,[z29,z294,z0,z2,z3,z52]),(0,[z1,z2,z378,z4,z5,z362])],[(0,[z53,z0,z56,z2,z3,z5]),(0,[z50,z0,z56,z3,z33,z5]),(0,[z0,z2,z3,z112,z5,z160])],[(0,[z0,z1,z1177,z3,z4,z5]),(0,[z29,z0,z51,z3,z4,z5])],[(0,[z1178,z1,z2,z3,z4,z5]),(0,[z480,z1,z17,z3,z4,z125])],[(0,[z0,z2,z3,z4,z5,z1179]),(0,[z0,z1,z3,z4,z125,z493])],[(0,[z0,z1180,z1,z2,z4,z5]),(0,[z407,z11,z2,z3,z4,z5])],[(0,[z0,z2,z3,z4,z5,z1181]),(0,[z1,z838,z3,z4,z8,z5]),(0,[z1,z2,z3,z8,z5,z233]),(0,[z0,z1,z1182,z3,z4,z5]),(0,[z1183,z1,z2,z3,z4,z5]),(0,[z63,z0,z104,z3,z4,z18])],[],[(0,[z50,z0,z589,z2,z4,z5]),(0,[z12,z1,z2,z3,z4,z132]),(0,[z1,z2,z3,z4,z5,z1184])]],
   [[(0,[z176,z0,z2,z3,z112,z4]),(0,[z1,z2,z3,z4,z5,z310]),(0,[z0,z1185,z2,z3,z4,z5]),(0,[z25,z2,z3,z4,z8,z5]),(0,[z1,z2,z3,z4,z5,z1186]),(0,[z0,z1,z2,z378,z4,z5])],[(0,[z0,z54,z2,z194,z4,z5]),(0,[z1,z2,z3,z678,z4,z8]),(0,[z548,z2,z3,z4,z5,z207]),(0,[z0,z2,z3,z4,z5,z1187]),(0,[z0,z1188,z2,z3,z4,z5])],[(0,[z318,z1,z2,z3,z4,z5]),(0,[z294,z0,z54,z2,z3,z5]),(0,[z176,z0,z137,z2,z3,z4]),(0,[z0,z484,z1,z130,z3,z5]),(0,[z0,z1,z2,z4,z5,z1189])],[(0,[z12,z1,z354,z3,z4,z5]),(0,[z0,z1,z845,z2,z4,z5])],[(0,[z0,z1,z86,z811,z4,z5])],[(0,[z0,z1,z2,z3,z1190,z5]),(0,[z0,z1,z2,z3,z1191,z5]),(0,[z12,z2,z3,z4,z5,z416]),(0,[z0,z1,z20,z670,z4,z5]),(0,[z0,z104,z80,z3,z4,z5])],[(0,[z0,z1,z3,z4,z5,z1192]),(0,[z39,z318,z1,z2,z3,z5])],[(0,[z12,z1044,z2,z3,z4,z5]),(0,[z12,z2,z3,z4,z580,z5])],[(0,[z1,z2,z3,z929,z4,z5]),(0,[z0,z1,z1193,z3,z4,z5])],[(0,[z276,z51,z1,z3,z4,z5]),(0,[z319,z25,z2,z3,z4,z5])],[(0,[z0,z54,z218,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z71]),(0,[z0,z771,z13,z2,z4,z5]),(0,[z1194,z1,z2,z3,z4,z5]),(0,[z1,z2,z4,z5,z238,z71])],[(0,[z0,z847,z2,z3,z4,z5]),(0,[z0,z1,z2,z1195,z4,z5]),(0,[z1,z2,z3,z4,z5,z1196]),(0,[z0,z1,z2,z3,z1197,z5])],[(0,[z53,z0,z589,z1,z2,z5]),(0,[z0,z1,z2,z3,z1198,z5]),(0,[z1,z2,z3,z5,z205,z233]),(0,[z0,z1,z1199,z2,z4,z5])],[(0,[z0,z1,z2,z3,z5,z1157]),(0,[z50,z0,z2,z3,z332,z5]),(0,[z0,z1,z2,z3,z184,z452])],[(0,[z202,z2,z3,z4,z8,z5]),(0,[z0,z1,z857,z3,z4,z5])],[(0,[z12,z137,z13,z2,z3,z4]),(0,[z372,z1,z269,z3,z4,z5])]],
   [[(0,[z0,z1,z2,z3,z1200,z5]),(0,[z12,z214,z2,z3,z4,z5]),(0,[z0,z1,z2,z849,z4,z5]),(0,[z29,z0,z13,z2,z3,z4])],[(0,[z1201,z1,z2,z3,z4,z5]),(0,[z319,z2,z3,z4,z5,z145]),(0,[z0,z1,z2,z3,z5,z873])],[(0,[z13,z2,z3,z4,z8,z5]),(1,[z0,z1,z811,z4,z5]),(0,[z0,z1,z3,z4,z125,z400]),(0,[z1202,z1,z2,z3,z4,z5])],[(0,[z12,z1,z130,z2,z3,z5]),(0,[z0,z1,z2,z3,z1203,z5])],[(0,[z0,z130,z2,z3,z112,z5]),(0,[z0,z1,z1204,z3,z4,z5]),(0,[z280,z13,z2,z3,z4,z5]),(0,[z12,z1,z2,z3,z4,z278]),(0,[z12,z195,z1,z2,z3,z4])],[(0,[z151,z98,z54,z2,z4,z5]),(0,[z0,z51,z1,z4,z5,z315]),(0,[z0,z720,z2,z3,z4,z5]),(0,[z0,z3,z4,z5,z147,z416])],[(0,[z0,z1,z2,z3,z1205,z5])],[(0,[z0,z1,z2,z1206,z4,z5]),(0,[z12,z13,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z1207,z5]),(0,[z0,z1,z2,z4,z5,z1208])],[(0,[z0,z1209,z2,z3,z4,z5]),(0,[z943,z2,z3,z4,z8,z5])],[(0,[z55,z1,z525,z3,z4,z5]),(0,[z0,z1,z2,z194,z232,z5]),(0,[z0,z1,z3,z4,z5,z175])],[(0,[z0,z1,z2,z3,z882,z5]),(0,[z73,z12,z1,z2,z4,z146]),(0,[z29,z2,z3,z4,z8,z52]),(0,[z0,z49,z438,z2,z4,z5]),(0,[z29,z0,z2,z3,z4,z669]),(0,[z0,z1210,z2,z3,z4,z5]),(0,[z0,z2,z378,z4,z5,z416])],[(0,[z12,z722,z1,z2,z3,z5]),(0,[z0,z1,z2,z504,z45,z5]),(0,[z319,z1,z2,z330,z3,z5])],[(0,[z0,z54,z22,z3,z4,z5]),(0,[z12,z29,z203,z2,z3,z4]),(0,[z0,z1,z2,z3,z1211,z5])],[(0,[z276,z54,z2,z3,z4,z5]),(0,[z55,z1,z800,z3,z4,z5]),(0,[z1,z2,z3,z8,z5,z462]),(0,[z0,z1,z2,z1212,z4,z5]),(0,[z1,z2,z3,z4,z1213,z5]),(0,[z0,z1,z3,z4,z5,z1214])],[(0,[z0,z1,z1215,z2,z3,z5]),(0,[z0,z98,z1,z130,z2,z5]),(0,[z1,z1107,z3,z4,z8,z5])],[(0,[z1,z2,z357,z4,z139,z5]),(0,[z137,z446,z2,z3,z4,z111]),(0,[z1216,z0,z1,z2,z3,z5]),(0,[z0,z2,z1217,z3,z4,z5]),(0,[z165,z0,z1,z2,z3,z495])]],
   [[(0,[z50,z0,z1,z3,z193,z5]),(0,[z0,z2,z1218,z3,z4,z5]),(0,[z0,z1,z3,z4,z5,z1219])],[(0,[z12,z1,z2,z3,z232,z5]),(0,[z0,z256,z1,z4,z5,z552]),(0,[z0,z1,z2,z1220,z4,z5]),(0,[z0,z1221,z2,z3,z4,z5])],[(0,[z372,z1,z3,z4,z5,z147])],[(0,[z39,z270,z2,z3,z40,z5]),(0,[z12,z29,z50,z2,z3,z4])],[(0,[z50,z0,z1,z2,z254,z5]),(0,[z0,z1,z1222,z3,z4,z5]),(0,[z0,z1,z269,z3,z184,z5])],[(0,[z0,z826,z270,z2,z4,z5]),(0,[z0,z966,z1,z3,z4,z5]),(0,[z0,z2,z3,z112,z715,z5]),(0,[z0,z448,z2,z288,z45,z5])],[(0,[z12,z1,z22,z3,z4,z5]),(0,[z256,z1,z2,z4,z8,z5]),(0,[z1223,z1,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z5,z233]),(0,[z0,z1,z2,z3,z873,z200])],[(0,[z50,z0,z484,z3,z4,z5]),(0,[z0,z49,z2,z70,z4,z5])],[(0,[z0,z11,z22,z3,z4,z5]),(0,[z0,z1,z2,z156,z436,z5])],[(0,[z11,z2,z3,z4,z5,z398]),(0,[z1,z266,z3,z4,z8,z5])],[(0,[z0,z56,z624,z3,z4,z5])],[(0,[z276,z13,z2,z3,z4,z5]),(0,[z0,z1,z1224,z3,z4,z5])],[(0,[z0,z1,z1225,z3,z4,z5]),(0,[z0,z121,z2,z3,z112,z5]),(0,[z0,z1,z3,z4,z804,z18])],[(0,[z1,z2,z3,z4,z728,z92]),(0,[z0,z49,z2,z226,z4,z5]),(0,[z0,z153,z2,z79,z237,z5])],[(0,[z0,z1,z474,z2,z3,z4]),(0,[z12,z771,z1,z2,z4,z5]),(0,[z1,z2,z3,z4,z8,z728]),(0,[z1,z2,z3,z4,z1226,z5])],[(0,[z0,z252,z2,z3,z4,z5]),(0,[z0,z1,z2,z3,z1227,z5]),(0,[z0,z1,z2,z3,z1228,z5]),(0,[z1,z2,z3,z4,z5,z1229])]],
   [[(0,[z0,z1,z2,z1230,z4,z5]),(0,[z1,z2,z26,z4,z8,z5]),(0,[z73,z0,z1,z2,z4,z118]),(0,[z1,z1231,z2,z3,z4,z5]),(0,[z0,z1,z2,z4,z1232,z5]),(0,[z1,z2,z1233,z3,z4,z5])],[(0,[z0,z856,z1,z2,z4,z5])],[(0,[z0,z1,z2,z1234,z4,z5]),(0,[z48,z42,z1,z2,z4,z5]),(0,[z0,z1,z1235,z3,z4,z5])],[(0,[z12,z1,z2,z95,z4,z5]),(0,[z1236,z1,z2,z3,z4,z5]),(0,[z0,z2,z652,z4,z111,z5]),(0,[z1,z2,z3,z1237,z4,z5])],[(0,[z0,z1,z2,z3,z4,z1238]),(0,[z0,z1,z2,z4,z1239,z5])],[(0,[z151,z474,z54,z2,z3,z4]),(0,[z12,z1,z2,z3,z4,z290]),(0,[z1,z41,z3,z33,z8,z5]),(0,[z0,z1,z2,z1240,z4,z5]),(0,[z0,z1,z3,z43,z420,z5]),(0,[z0,z1241,z2,z3,z4,z5]),(0,[z372,z1,z2,z378,z4,z5])],[(0,[z484,z1,z3,z4,z8,z5]),(0,[z0,z1,z2,z3,z5,z1242]),(0,[z19,z1,z2,z514,z4,z5]),(0,[z12,z176,z13,z2,z3,z4]),(0,[z12,z1021,z2,z3,z4,z5]),(0,[z12,z1,z2,z114,z4,z5]),(0,[z0,z1,z244,z87,z4,z5])],[(0,[z548,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z140,z38,z5]),(0,[z0,z1,z2,z3,z1243,z5]),(0,[z256,z1,z2,z4,z5,z205]),(0,[z0,z1,z496,z3,z4,z5])],[],[(0,[z0,z1,z2,z3,z5,z1244])],[(0,[z0,z1,z2,z4,z144,z5])],[(0,[z1,z2,z929,z342,z4,z5]),(0,[z39,z1,z2,z3,z40,z5]),(0,[z12,z1,z2,z419,z3,z4]),(0,[z1,z2,z3,z4,z5,z1245]),(0,[z0,z1,z269,z4,z5,z199])],[],[(0,[z176,z0,z1,z2,z3,z4]),(0,[z1,z196,z2,z3,z5,z71])],[(0,[z0,z1,z2,z1246,z4,z5]),(0,[z0,z256,z1,z2,z4,z5]),(0,[z294,z0,z2,z3,z111,z5])],[(0,[z1,z2,z1247,z3,z4,z5]),(0,[z0,z1,z496,z156,z4,z5])]],
   [[(0,[z0,z1,z1248,z3,z4,z5]),(0,[z0,z2,z1249,z3,z4,z5]),(0,[z0,z1,z41,z3,z554,z5]),(0,[z0,z1,z3,z81,z742,z5]),(0,[z0,z1,z2,z156,z44,z5]),(0,[z0,z1250,z2,z3,z4,z5])],[],[(0,[z0,z1,z1251,z3,z4,z5]),(0,[z0,z1,z2,z3,z1252,z5]),(0,[z29,z0,z3,z4,z552,z52]),(0,[z0,z1253,z2,z3,z4,z5])],[(0,[z75,z0,z1,z341,z4,z5]),(0,[z12,z137,z203,z2,z3,z4]),(0,[z198,z2,z3,z4,z8,z5])],[],[(0,[z0,z484,z1,z3,z4,z5]),(0,[z0,z1,z2,z3,z1254,z5]),(0,[z12,z1,z3,z4,z172,z5]),(0,[z1,z2,z3,z1255,z8,z5])],[(0,[z0,z1,z2,z3,z4,z1256]),(0,[z1,z2,z114,z4,z8,z5]),(0,[z0,z1,z2,z3,z1257,z5]),(0,[z0,z1,z2,z3,z5,z462]),(0,[z319,z1,z3,z4,z5,z175])],[(0,[z0,z1,z86,z4,z192,z5]),(0,[z73,z0,z1,z2,z4,z146])],[(0,[z480,z1,z2,z3,z4,z5]),(0,[z548,z104,z2,z3,z4,z5])],[],[(0,[z0,z1,z2,z378,z184,z5])],[(0,[z0,z1,z2,z1258,z4,z5]),(0,[z48,z1,z485,z2,z4,z5]),(0,[z1,z2,z3,z4,z5,z1259]),(0,[z1,z20,z87,z4,z8,z5]),(0,[z1,z2,z3,z4,z5,z1260]),(0,[z0,z2,z3,z5,z351,z207]),(0,[z0,z1,z3,z4,z5,z1261])],[(0,[z0,z1,z2,z1262,z4,z5]),(0,[z0,z1,z66,z417,z4,z5]),(0,[z0,z1,z2,z931,z4,z5])],[(0,[z1263,z0,z1,z2,z3,z5]),(0,[z12,z1,z3,z193,z4,z5]),(0,[z1,z2,z194,z4,z8,z5])],[(0,[z0,z484,z3,z112,z4,z5]),(0,[z12,z1,z2,z194,z4,z5]),(0,[z0,z117,z68,z3,z297,z5]),(0,[z0,z1,z2,z1264,z4,z5]),(0,[z0,z1265,z2,z3,z4,z5])],[(0,[z176,z0,z68,z2,z3,z4]),(0,[z0,z49,z2,z740,z4,z5]),(0,[z216,z0,z2,z3,z4,z5]),(0,[z0,z1,z196,z2,z3,z5])]],
   [[(0,[z0,z11,z2,z194,z4,z5]),(0,[z0,z56,z537,z3,z4,z5]),(0,[z12,z203,z2,z3,z4,z5])],[(0,[z12,z29,z2,z79,z3,z4]),(0,[z0,z1,z2,z1266,z4,z5]),(0,[z0,z1,z20,z169,z4,z5])],[(0,[z0,z721,z13,z3,z4,z5]),(0,[z0,z1,z80,z3,z81,z5])],[(0,[z0,z1,z2,z979,z4,z5]),(0,[z0,z1,z2,z4,z5,z1267])],[(0,[z1,z2,z178,z929,z4,z5]),(0,[z1,z2,z3,z232,z8,z5]),(0,[z1268,z1,z2,z3,z4,z5]),(0,[z0,z1,z3,z4,z5,z1269])],[(0,[z176,z0,z49,z2,z3,z4]),(0,[z82,z847,z2,z3,z4,z5]),(0,[z0,z1,z1270,z2,z4,z5]),(0,[z62,z1,z2,z641,z4,z5])],[(0,[z53,z151,z54,z2,z3,z5]),(0,[z12,z202,z2,z3,z4,z5]),(0,[z1,z22,z3,z4,z8,z5]),(0,[z1,z2,z4,z254,z8,z5]),(0,[z0,z1,z2,z4,z5,z238]),(0,[z0,z25,z2,z4,z45,z5])],[(0,[z12,z217,z1,z3,z4,z5]),(0,[z12,z1,z218,z3,z4,z5]),(0,[z0,z1,z3,z4,z5,z1271])],[(0,[z0,z1,z2,z3,z1272,z5]),(0,[z1273,z1,z2,z3,z4,z5])],[(0,[z151,z847,z2,z3,z4,z5]),(0,[z0,z11,z218,z3,z4,z5]),(0,[z12,z29,z2,z3,z4,z52]),(0,[z12,z1,z223,z2,z4,z5]),(0,[z0,z1,z1274,z2,z4,z5]),(0,[z0,z1,z20,z227,z4,z5]),(0,[z0,z1,z505,z3,z4,z5])],[(0,[z1275,z1,z2,z3,z4,z5]),(0,[z1,z2,z4,z5,z315,z205])],[(0,[z0,z117,z252,z3,z4,z5]),(0,[z1,z2,z1276,z3,z4,z5])],[],[(0,[z176,z53,z0,z1,z2,z3]),(0,[z2,z3,z4,z8,z5,z1277]),(0,[z0,z1,z248,z87,z4,z5]),(0,[z165,z0,z1,z269,z3,z200])],[],[(0,[z1,z505,z3,z4,z8,z5]),(0,[z0,z1,z2,z1278,z4,z5]),(0,[z0,z25,z2,z4,z74,z5])]],
   [[(0,[z1,z341,z2,z4,z8,z5]),(0,[z1279,z1,z2,z3,z4,z5]),(0,[z0,z49,z1,z2,z237,z5]),(0,[z1280,z1,z2,z3,z4,z5]),(0,[z1,z223,z2,z4,z5,z71]),(0,[z0,z104,z196,z2,z3,z5])],[(0,[z0,z1045,z1,z2,z4,z5]),(0,[z165,z0,z1,z2,z199,z200])],[(0,[z0,z1,z2,z1281,z4,z5]),(0,[z0,z1282,z2,z3,z4,z5]),(0,[z50,z0,z1,z2,z95,z5])],[(0,[z167,z1,z2,z514,z4,z5]),(0,[z0,z117,z68,z3,z4,z5]),(0,[z29,z294,z0,z2,z3,z5])],[(0,[z0,z1,z2,z3,z4,z1283])],[(0,[z0,z98,z1,z2,z4,z5]),(0,[z0,z1284,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z1285]),(0,[z318,z56,z2,z3,z4,z5])],[(0,[z0,z1286,z2,z3,z4,z5])],[(0,[z0,z1287,z2,z3,z4,z5]),(0,[z12,z1,z269,z3,z4,z5]),(0,[z0,z1,z80,z3,z389,z5]),(0,[z0,z1,z1288,z3,z4,z5]),(0,[z73,z0,z1,z2,z4,z287]),(0,[z0,z104,z2,z4,z5,z238]),(0,[z1289,z0,z1,z2,z3,z5])],[(0,[z0,z2,z3,z4,z111,z810]),(0,[z0,z1,z2,z4,z1290,z5]),(0,[z0,z1172,z3,z4,z580,z5]),(0,[z0,z1,z221,z156,z44,z5])],[(0,[z0,z1,z2,z3,z883,z5]),(0,[z0,z912,z270,z3,z4,z5]),(0,[z1,z2,z1291,z3,z4,z5]),(0,[z12,z25,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z1292,z5]),(0,[z0,z1,z832,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z1293]),(0,[z1,z269,z3,z4,z5,z362])],[(0,[z240,z1137,z2,z3,z4,z5])],[(0,[z0,z1,z2,z3,z1294,z5]),(0,[z293,z203,z2,z3,z4,z5]),(0,[z165,z0,z1,z2,z3,z669]),(0,[z50,z0,z2,z3,z551,z5]),(0,[z1,z2,z3,z4,z1295,z5]),(0,[z294,z276,z1,z2,z3,z5])],[(0,[z1,z474,z446,z2,z3,z4]),(0,[z276,z11,z2,z3,z4,z5]),(0,[z0,z1,z960,z3,z4,z5]),(0,[z12,z1,z1070,z2,z4,z5]),(0,[z0,z137,z2,z3,z4,z810])],[(0,[z0,z1,z2,z3,z1255,z5]),(0,[z0,z1,z2,z963,z4,z5]),(0,[z0,z2,z3,z4,z5,z1277]),(0,[z0,z1,z3,z4,z125,z103]),(0,[z0,z1,z2,z4,z74,z776])],[(0,[z120,z1,z2,z3,z4,z5])],[(0,[z0,z51,z11,z3,z4,z5]),(0,[z48,z1,z2,z929,z4,z5]),(0,[z1,z354,z3,z4,z8,z5]),(0,[z0,z104,z3,z4,z125,z5]),(0,[z480,z938,z2,z3,z4,z5])]]]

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
theorem pb0 : chunkB SB 1 ((bkA.flatten.flatten.drop 0).take 505) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb1 : chunkB SB 1 ((bkA.flatten.flatten.drop 505).take 511) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb2 : chunkB SB 1 ((bkA.flatten.flatten.drop 1016).take 312) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pbend : ((bkA.flatten.flatten.drop 1328)).isEmpty = true := by
  decide +kernel

theorem windowsB : windowsG (chunkB SB 1) bkA.flatten.flatten 0 [505, 511, 312] = true :=
  windowsG_cons pb0 (windowsG_cons pb1 (windowsG_cons pb2 (windowsG_nil pbend)))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc0 : chunkOK 5 ((bkB.flatten.drop 0).take 152).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc1 : chunkOK 5 ((bkB.flatten.drop 152).take 154).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc2 : chunkOK 5 ((bkB.flatten.drop 306).take 165).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc3 : chunkOK 5 ((bkB.flatten.drop 471).take 41).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pcend : ((bkB.flatten.drop 512)).isEmpty = true := by
  decide +kernel

theorem windowsC : windowsF 5 bkB.flatten 0 [152, 154, 165, 41] = true :=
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

end PEqualNP.Outside.L_meta_82283

theorem PEqualNP.Outside.L_meta_82283 :
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3936922280 * 2 ^ 32 + 3901227008) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3936922280 * 2 ^ 32 + 3901227008) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_82283.solve