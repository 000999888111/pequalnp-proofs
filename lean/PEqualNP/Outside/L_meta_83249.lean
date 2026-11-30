import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_83249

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
  Nat.testBit (2863179912 * 2 ^ 32 + 2827526272) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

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
  [(0xda00039d36b36b5b#64 ++ 0xffffffffffffffff#64 : BitVec 128),
   (0x292028428b58b5c5#64 ++ 0x3ebf68438ff8ffc7#64 : BitVec 128),
   (0x7089306cd18d18ae#64 ++ 0xfbd5b07cf18f18ff#64 : BitVec 128),
   (0x8064bd80ee0ee0f0#64 ++ 0xc367bf80fe0fe0f8#64 : BitVec 128),
   (0x001c7ef7000fde00#64 ++ 0x0479ffff000fff00#64 : BitVec 128),
   (0x0003ff7bfde00000#64 ++ 0x007e3ffffff00000#64 : BitVec 128)]

def witness : Circuit :=
  ⟨[⟨.or, [1, 2]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [6, 7]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [0, 10]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [7, 12]⟩, ⟨.or, [2, 13]⟩, ⟨.and, [11, 14]⟩], 15⟩

def mkw (a b : BitVec 64) : W := a ++ b

def z0 : W := mkw 0x0003ff7bfde00000 0x007e3ffffff00000

def z1 : W := mkw 0x001c7ef7000fde00 0x0479ffff000fff00

def z2 : W := mkw 0x292028428b58b5c5 0x3ebf68438ff8ffc7

def z3 : W := mkw 0x70883064000d18ae 0xfbd1b07c000f18ff

def z4 : W := mkw 0x7089306cd18d18ae 0xfbd5b07cf18f18ff

def z5 : W := mkw 0x8064bd80ee0ee0f0 0xc367bf80fe0fe0f8

def z6 : W := mkw 0xda00039d36b36b5b 0xffffffffffffffff

def z7 : W := mkw 0x5a00021d10b10b0b 0x3c98407f01f01f07

def z8 : W := mkw 0x70880004000d18ae 0xfb818000000f18ff

def z9 : W := mkw 0x5000000c1081080a 0xfbd5b07cf18f18ff

def z10 : W := mkw 0x00038108fde00000 0x00060000fff00000

def z11 : W := mkw 0xda00010836b0215b 0xfb860000fff000ff

def z12 : W := mkw 0x0001006811800000 0x0010007c01800000

def z13 : W := mkw 0x2120284289489484 0x003e28438ff00000

def z14 : W := mkw 0xda00008402136b5b 0xff81c000000fffff

def z15 : W := mkw 0x0000029500034a00 0x0479ffff000fff00

def z16 : W := mkw 0x292028428b58b5c5 0x3a8600008ff000c7

def z17 : W := mkw 0x002028008a08a0c0 0x022728008e08e0c0

def z18 : W := mkw 0x0800000002102141 0x3ebf68438ff8ffc7

def z19 : W := mkw 0xa964bdc2ef5ef5f5 0xffffffc3ffffffff

def z20 : W := mkw 0x2120284289489484 0x0000000000000000

def z21 : W := mkw 0x7089006c1181180e 0x3890007c01801807

def z22 : W := mkw 0xd200039d34a34a1a 0xc14097bc70070038

def z23 : W := mkw 0x70810008d18000ae 0xfb840000f18000ff

def z24 : W := mkw 0xd264bf9dfeafeafa 0xc367bfbcfe0fe0f8

def z25 : W := mkw 0x20893060c10c10a4 0x0000000000000000

def z26 : W := mkw 0x8a00039126326351 0x042a4f830e70e700

def z27 : W := mkw 0xf0edbdecff8ff8fe 0xfbf7bffcff8ff8ff

def z28 : W := mkw 0x00007e7300000000 0x00783fff00000000

def z29 : W := mkw 0x8044958064064030 0xc140978070070038

def z30 : W := mkw 0xda03fffffff36b5b 0xffffffffffffffff

def z31 : W := mkw 0x8000018026026050 0xc367bf80fe0fe0f8

def z32 : W := mkw 0xfb202bdfbffbffdf 0xffffffffffffffff

def z33 : W := mkw 0x80649580660ee0f0 0xc3419780700fe0f8

def z34 : W := mkw 0x0000000810800000 0x0054307cf1800000

def z35 : W := mkw 0x0000031934a00000 0x007e3ffffff00000

def z36 : W := mkw 0x2000204081081084 0x3a952040818818c7

def z37 : W := mkw 0x79a9386edbddbdef 0xfffff87fffffffff

def z38 : W := mkw 0x293c7c628b5cb5c5 0x3ebf68438ff8ffc7

def z39 : W := mkw 0x80648d802e02e050 0x00220f800e00e000

def z40 : W := mkw 0x0003d73974a00000 0x004017bc70000000

def z41 : W := mkw 0x001c7fff34afde00 0x047fffffffffff00

def z42 : W := mkw 0x00007e7389400000 0x007e3fff8ff00000

def z43 : W := mkw 0x79bd7effdbdfffef 0xffffffffffffffff

def z44 : W := mkw 0xfa8933fdf7bf7bff 0xffffffffffffffff

def z45 : W := mkw 0x709d7effd18fdeae 0xfffdfffff18fffff

def z46 : W := mkw 0xda0000000210215b 0xfb800000000000ff

def z47 : W := mkw 0x00083064000d1800 0x0051b07c000f1800

def z48 : W := mkw 0x001c0084000fde00 0x0401c000000fff00

def z49 : W := mkw 0xda043f9d36bfeb5b 0xffffffffffffffff

def z50 : W := mkw 0x8064bd80ec0ec0b0 0xc140978070070038

def z51 : W := mkw 0x8065bde8ff8ee0f0 0xc377bffcff8fe0f8

def z52 : W := mkw 0x00013068d1800000 0x0054307cf1800000

def z53 : W := mkw 0xf9edbdeeffdffdff 0xffffffffffffffff

def z54 : W := mkw 0x00186a7700099e00 0x0439687f0008ff00

def z55 : W := mkw 0x292000008b5021c5 0x3a8600008ff000c7

def z56 : W := mkw 0x0064bc00c80c80a0 0x0000000000000000

def z57 : W := mkw 0x007cfef7c80fdea0 0x0479ffff000fff00

def z58 : W := mkw 0x0002cf132c600000 0x002a0f830e700000

def z59 : W := mkw 0x00043c80000ec000 0x0061bf80000fe000

def z60 : W := mkw 0x0003df3b7ce00000 0x006a1fbf7e700000

def z61 : W := mkw 0x0003437b35e00000 0x007e3ffffff00000

def z62 : W := mkw 0x0000284200000000 0x0038284300000000

def z63 : W := mkw 0x0002ff732c600000 0x007a3fff0e700000

def z64 : W := mkw 0x0018427700011e00 0x0418407f00001f00

def z65 : W := mkw 0x0000284200089400 0x043968430008ff00

def z66 : W := mkw 0x0003d739fde00000 0x004617bcfff00000

def z67 : W := mkw 0x0000000000000000 0x3a952040818818c7

def z68 : W := mkw 0xf0cdb5ecf58f58be 0xfbd5b7fcf18f18ff

def z69 : W := mkw 0xda00339df6bf6bfb 0xffffffffffffffff

def z70 : W := mkw 0x8067fffbffe2e050 0x007e3ffffff0e000

def z71 : W := mkw 0x001c7ef7894fde00 0x047fffff8fffff00

def z72 : W := mkw 0x293c7ef78b5fffc5 0x3effffff8fffffc7

def z73 : W := mkw 0x80643c80020ee0f0 0xc361bf80000fe0f8

def z74 : W := mkw 0x001c56b500074a00 0x004097bc00070000

def z75 : W := mkw 0x5089102c5085082a 0xc140903c70070038

def z76 : W := mkw 0x8000010026002050 0xc3060000fe0000f8

def z77 : W := mkw 0xda64bf9dfebfebfb 0xffffffffffffffff

def z78 : W := mkw 0x0000bd00ec000000 0x00663f80fe000000

def z79 : W := mkw 0x5a03427f11f10b0b 0x3c98407f01f01f07

def z80 : W := mkw 0x8a00008002126351 0x040040000000e700

def z81 : W := mkw 0x0000204000081000 0x0011204000081800

def z82 : W := mkw 0x0000000400010800 0x0051b07c000f1800

def z83 : W := mkw 0x0003423910a00000 0x0000003c00000000

def z84 : W := mkw 0x001c0295000fde00 0x0479ffff000fff00

def z85 : W := mkw 0x001c4ef70003de00 0x04384fff0000ff00

def z86 : W := mkw 0x00003000c0000000 0x00443000f0000000

def z87 : W := mkw 0xda0343ff37f36b5b 0xffffffffffffffff

def z88 : W := mkw 0x0003427b11e00000 0x0018007f01f00000

def z89 : W := mkw 0x29243cc28b5ef5c5 0x3effffc38fffffc7

def z90 : W := mkw 0x79a10008dbd021ef 0xfb860000fff000ff

def z91 : W := mkw 0x0003d73974a00000 0x007e3ffffff00000

def z92 : W := mkw 0x001c7c66000d9c00 0x0051b07c000f1800

def z93 : W := mkw 0x708bff7ffded18ae 0xfbffbfffffff18ff

def z94 : W := mkw 0x00003000c00c00a0 0x0000000000000000

def z95 : W := mkw 0xf0e5bd88ff8ee0fe 0xfbe7bf80ff8fe0ff

def z96 : W := mkw 0x708bff7ffde1180e 0x38fe3ffffff01807

def z97 : W := mkw 0x001c7ef3000ed600 0x04284f830000e700

def z98 : W := mkw 0x0003fe7bd9e00000 0x0018007f01f00000

def z99 : W := mkw 0x0003fc62c9400000 0x0000000000000000

def z100 : W := mkw 0x0000000000000000 0x0000000000000000

def z101 : W := mkw 0x29202ad78b5bffc5 0x3effffff8fffffc7

def z102 : W := mkw 0x0000029100024200 0x04284f830000e700

def z103 : W := mkw 0x8067fde2ef4ee0f0 0xc367bf80fe0fe0f8

def z104 : W := mkw 0x509d56bd50874a2a 0xc14097bc70070038

def z105 : W := mkw 0x00144e930002c600 0x04284f830000e700

def z106 : W := mkw 0x0000284289400000 0x003e28438ff00000

def z107 : W := mkw 0xda002bdfbff36b5b 0xffffffffffffffff

def z108 : W := mkw 0x8067fffbffeee0f0 0xc37fbfffffffe0f8

def z109 : W := mkw 0x092000000a502141 0x000200000e700000

def z110 : W := mkw 0x00003000c00c00a0 0xc345b000f00f00f8

def z111 : W := mkw 0xda1c7fff36bfff5b 0xffffffffffffffff

def z112 : W := mkw 0x001ffffffdefde00 0x047fffffffffff00

def z113 : W := mkw 0x5008306c108d180a 0xfbd5b07cf18f18ff

def z114 : W := mkw 0x5a18427f10b11f0b 0x3c98407f01f01f07

def z115 : W := mkw 0xda00031d36b12b5b 0xff9e407ffff01fff

def z116 : W := mkw 0x208bff7bfdec10a4 0x007e3ffffff00000

def z117 : W := mkw 0x213c7ef7894fde84 0x0479ffff000fff00

def z118 : W := mkw 0x5000000c1081080a 0xc140903c70070038

def z119 : W := mkw 0x2000284289481084 0x3abf28438ff818c7

def z120 : W := mkw 0xfa8930ecd39f7bff 0xffd5f07cf18fffff

def z121 : W := mkw 0x8000008002026050 0xc3018000000fe0f8

def z122 : W := mkw 0xa964bd80ee1ef5f5 0xffe7ff80fe0fffff

def z123 : W := mkw 0x8000018024024010 0xc140978070070038

def z124 : W := mkw 0x7b202a5f9bf9bfcf 0x3ebf687f8ff8ffc7

def z125 : W := mkw 0x8064bd802e0ee050 0x0063bf800e0fe000

def z126 : W := mkw 0x0003ff73ed600000 0x002a0f830e700000

def z127 : W := mkw 0x0000031934a00000 0x004017bc70000000

def z128 : W := mkw 0xda038108fff0215b 0xfb860000fff000ff

def z129 : W := mkw 0xfa810108f7b021ff 0xfb860000fff000ff

def z130 : W := mkw 0x2923ff7bfff8b5c5 0x3eff7ffffff8ffc7

def z131 : W := mkw 0x7089337df5ad18ae 0xfbffbfffffff18ff

def z132 : W := mkw 0x807cfff7ee0ffef0 0xc77ffffffe0ffff8

def z133 : W := mkw 0x080028420218b541 0x3ebf68438ff8ffc7

def z134 : W := mkw 0xf28933fdf5af5abe 0xfbd5b7fcf18f18ff

def z135 : W := mkw 0x8044bd80640ec030 0xc161bf80700fe038

def z136 : W := mkw 0x2123ff7bfde89484 0x007e3ffffff00000

def z137 : W := mkw 0x0a00021100300301 0x0408400300700700

def z138 : W := mkw 0x0000bd00ec0c00a0 0xc367bf80fe0f00f8

def z139 : W := mkw 0x292000000218b5c5 0x3e8140000008ffc7

def z140 : W := mkw 0x2903427b11f01505 0x3c98407f01f01f07

def z141 : W := mkw 0x80648d802e02e050 0xc367bf80fe0fe0f8

def z142 : W := mkw 0x001c7ef700074a00 0x0078bfff00070000

def z143 : W := mkw 0x80608100ee0020f0 0xc3060000fe0000f8

def z144 : W := mkw 0x2003ff7bfde81084 0x3aff3ffffff818c7

def z145 : W := mkw 0x0000000002002040 0x022728008e08e0c0

def z146 : W := mkw 0x00008d002c000000 0x00220f800e000000

def z147 : W := mkw 0x0000021910a00000 0x0018007f01f00000

def z148 : W := mkw 0x8064bdc2ef4ee0f0 0xc37fbfc3ffffe0f8

def z149 : W := mkw 0x708bfc6ed9cd18ae 0xfbd5b07cf18f18ff

def z150 : W := mkw 0x0003ff39fca00000 0x00663fbcfe000000

def z151 : W := mkw 0xda144f9f36b3ef5b 0xffffffffffffffff

def z152 : W := mkw 0xd28913bd74a74a3a 0xc14097bc70070038

def z153 : W := mkw 0x7089102c508d18ae 0xfbc1903c700f18ff

def z154 : W := mkw 0x20880000000c10a4 0x0000000000000000

def z155 : W := mkw 0x71a9386ed9cd9cae 0xfbd5b07cf18f18ff

def z156 : W := mkw 0x00144e970003ce00 0x0479ffff000fff00

def z157 : W := mkw 0x8064bf99feaee0f0 0xc37fbfffffffe0f8

def z158 : W := mkw 0x00007f7b34a00000 0x007e3ffffff00000

def z159 : W := mkw 0xda1c0084021fff5b 0xff81c000000fffff

def z160 : W := mkw 0x0000029500034a00 0x004097bc00070000

def z161 : W := mkw 0xfa88039d36bf7bff 0xffffffffffffffff

def z162 : W := mkw 0x8064bc80ca0ee0f0 0xc3018000000fe0f8

def z163 : W := mkw 0x0000021500010a00 0x0418407f00001f00

def z164 : W := mkw 0x29207e738b58b5c5 0x3eff7fff8ff8ffc7

def z165 : W := mkw 0x0000010024000000 0x00663f80fe000000

def z166 : W := mkw 0x7000204c9189188e 0xfbd5b07cf18f18ff

def z167 : W := mkw 0x001efff72c6fde00 0x047bffff0e7fff00

def z168 : W := mkw 0x2900004201501505 0x3c98404301f01f07

def z169 : W := mkw 0x29203842cb5cb5e5 0xfffff843ffffffff

def z170 : W := mkw 0x092008020a50a541 0x042a48030e70e700

def z171 : W := mkw 0x5003ff7ffde1080a 0xfbffbfffffff18ff

def z172 : W := mkw 0x001ffef7c94fde00 0x0479ffff000fff00

def z173 : W := mkw 0x80649580ee0660f0 0xc3469780fe0700f8

def z174 : W := mkw 0x70813008d18c00ae 0xfbc5b000f18f00ff

def z175 : W := mkw 0x0018000400011e00 0x0400400000001f00

def z176 : W := mkw 0x001bff7ffde11e00 0x047e7ffffff01f00

def z177 : W := mkw 0x7081000cd18108ae 0xfbd5b07cf18f18ff

def z178 : W := mkw 0x00043e95000fca00 0x0479ffff000fff00

def z179 : W := mkw 0x0023ff7bffe8a0c0 0x027f3ffffff8e0c0

def z180 : W := mkw 0x0000010834a00000 0x00060000fff00000

def z181 : W := mkw 0xda007fff36b36b5b 0xffffffffffffffff

def z182 : W := mkw 0x7089306cd18d18ae 0xc140903c70070038

def z183 : W := mkw 0x5200021d10a10a0a 0x0000003c00000000

def z184 : W := mkw 0xda8913bd76b76b7b 0xffffffffffffffff

def z185 : W := mkw 0x0800000002102141 0x3a8600008ff000c7

def z186 : W := mkw 0x2900284201589505 0x3cb9684301f8ff07

def z187 : W := mkw 0x293c28c68b5fffc5 0x3ebfe8438fffffc7

def z188 : W := mkw 0x2900284289501505 0x3cbe68438ff01f07

def z189 : W := mkw 0x003c7ef78a0ffec0 0x067fffff8e0fffc0

def z190 : W := mkw 0x2900004203503545 0x3ebf68438ff8ffc7

def z191 : W := mkw 0xfb23fffffffbffdf 0xffffffffffffffff

def z192 : W := mkw 0x8a00010026302151 0x000200000e700000

def z193 : W := mkw 0x00036a7b99e00000 0x003e287f8ff00000

def z194 : W := mkw 0x001c7c62000c9400 0x0000000000000000

def z195 : W := mkw 0x001c7ef7000fde00 0x004097bc00070000

def z196 : W := mkw 0x00648c0008008000 0x0000000000000000

def z197 : W := mkw 0x293c0084021fffc5 0x3e81c000000fffc7

def z198 : W := mkw 0x001c30e4000fde00 0x0451f07c000fff00

def z199 : W := mkw 0x0000000000000000 0xc345b000f00f00f8

def z200 : W := mkw 0x80003180e60e60f0 0xc367bf80fe0fe0f8

def z201 : W := mkw 0xda00031936b0215b 0xfbfe3ffffff000ff

def z202 : W := mkw 0x0003ff7bfdec00a0 0xc37fbfffffff00f8

def z203 : W := mkw 0x0000000089400000 0x000600008ff00000

def z204 : W := mkw 0x00000000000c00a0 0xc3018000000f00f8

def z205 : W := mkw 0x000bff7ffded1800 0x007fbfffffff1800

def z206 : W := mkw 0x5a00000810b0010b 0x3880000001f00007

def z207 : W := mkw 0x80043d80260ee050 0xc367bf80fe0fe0f8

def z208 : W := mkw 0x001c3c84000fde00 0x0461ff80000fff00

def z209 : W := mkw 0x001c7ef7c00fdea0 0xc77dfffff00ffff8

def z210 : W := mkw 0x8a648f912e32e351 0x042a4f830e70e700

def z211 : W := mkw 0x29238108fff021c5 0x3a860000fff000c7

def z212 : W := mkw 0x080028428b502141 0x3ebf68438ff8ffc7

def z213 : W := mkw 0x5089306c508d182a 0xc151b07c700f1838

def z214 : W := mkw 0x002000000208a0c0 0x020100000008e0c0

def z215 : W := mkw 0x501c7eff108fde0a 0xfffdfffff18fffff

def z216 : W := mkw 0x79abff7ffffdbdef 0xffffffffffffffff

def z217 : W := mkw 0x7088000c108d18ae 0xfbd5b07cf18f18ff

def z218 : W := mkw 0xd21c57bd34a74a1a 0xc14097bc70070038

def z219 : W := mkw 0x2120284289489484 0x043968430008ff00

def z220 : W := mkw 0x2964bc42cb5cb5e5 0x3ebf68438ff8ffc7

def z221 : W := mkw 0x8a00039936b26351 0x047e7ffffff0e700

def z222 : W := mkw 0x0803ff7bfff02141 0x3eff7ffffff8ffc7

def z223 : W := mkw 0x7920284e9bd9bdcf 0xfffff87fffffffff

def z224 : W := mkw 0xab202bd3af7af7d5 0x3ebf6fc38ff8ffc7

def z225 : W := mkw 0x79a9306cd39dbdef 0xffd5f07cf18fffff

def z226 : W := mkw 0x0000021100000000 0x00783fff00000000

def z227 : W := mkw 0x00608000c80000a0 0x0000000000000000

def z228 : W := mkw 0x8064bdc2ee0ef4f0 0xc77fffc3fe0ffff8

def z229 : W := mkw 0x00037e7b11e00000 0x00783fff01f00000

def z230 : W := mkw 0x8064bd00ee0ca0f0 0xc3060000fe0000f8

def z231 : W := mkw 0x00083064c00d18a0 0xc355b07cf00f18f8

def z232 : W := mkw 0x0018423500010a00 0x0000003c00000000

def z233 : W := mkw 0x8a00039126326351 0xc76fff83fe7fe7f8

def z234 : W := mkw 0xfa0023ddb7bb7bdf 0xffffffffffffffff

def z235 : W := mkw 0x001c7c62000c9400 0x043968430008ff00

def z236 : W := mkw 0xda00010836b0215b 0xffbf6843fff8ffff

def z237 : W := mkw 0x8b200b932e72e751 0x042a4f830e70e700

def z238 : W := mkw 0xf0ed30ecd38ff8fe 0xfbd5b07cf18ff8ff

def z239 : W := mkw 0x79a9306cdbdd39ef 0xfbd7b07cffff18ff

def z240 : W := mkw 0x2900000001500105 0x3880000001f00007

def z241 : W := mkw 0x0000100040040020 0xc140900070070038

def z242 : W := mkw 0x2921386adbd8b5c5 0x3eff787ffff8ffc7

def z243 : W := mkw 0x2164bc42c94c94a4 0x0000000000000000

def z244 : W := mkw 0x7089102cd18508ae 0xfbc4903cf18700ff

def z245 : W := mkw 0x80648d80ee02e0f0 0xc3260f80fe00e0f8

def z246 : W := mkw 0x8a02cf932e726351 0x042a4f830e70e700

def z247 : W := mkw 0xda00029502136b5b 0xfff9ffff000fffff

def z248 : W := mkw 0x00146ed3000ad600 0x04396fc30008ff00

def z249 : W := mkw 0xda44979d76b76b7b 0xffffffffffffffff

def z250 : W := mkw 0x70800000000000ae 0xfb800000000000ff

def z251 : W := mkw 0x00640000000c80a0 0x0000000000000000

def z252 : W := mkw 0xa9608100ef5021f5 0xfb860000fff000ff

def z253 : W := mkw 0x8060a900ee08a0f0 0xc3272800fe08e0f8

def z254 : W := mkw 0x8a1c7ff7263fff51 0x047bffff0e7fff00

def z255 : W := mkw 0x0003fffffde34a00 0x047fffffffffff00

def z256 : W := mkw 0x8200039124224210 0x0000078000000000

def z257 : W := mkw 0xda0133fdf7b36b5b 0xffffffffffffffff

def z258 : W := mkw 0x00147ef30002c600 0x04787fff0000e700

def z259 : W := mkw 0x00002ad7000bde00 0x0479ffff000fff00

def z260 : W := mkw 0x5000300cd08d08aa 0xfbd5b07cf18f18ff

def z261 : W := mkw 0x0800000002102141 0x042a48030e70e700

def z262 : W := mkw 0x292020408318b5c5 0x3e9560408188ffc7

def z263 : W := mkw 0x8044008000064030 0xc100800000070038

def z264 : W := mkw 0x0003fc6ad9c00000 0x0054307cf1800000

def z265 : W := mkw 0x0800000000100101 0x3c98404301f01f07

def z266 : W := mkw 0x0800000002102141 0x3e8140000008ffc7

def z267 : W := mkw 0x00083866000d9c00 0x0479f87f000fff00

def z268 : W := mkw 0x8a00039126326351 0x3ebf6fc38ff8ffc7

def z269 : W := mkw 0x2120000089400084 0x0000000000000000

def z270 : W := mkw 0x80608180ee0260f0 0xc367bf80fe0fe0f8

def z271 : W := mkw 0x292008020a58b5c5 0x3eab48030e78ffc7

def z272 : W := mkw 0xa064bdc0ef0ef0f4 0xfbf7bfc0ff8ff8ff

def z273 : W := mkw 0x00043cc2000ed400 0x0479ffc3000fff00

def z274 : W := mkw 0x29202b5bbff8b5c5 0x3eff7ffffff8ffc7

def z275 : W := mkw 0xda64bd88febee1fb 0xfbe7bf80ffffe0ff

def z276 : W := mkw 0x70edbc6cd98d98ae 0xfbd5b07cf18f18ff

def z277 : W := mkw 0x5a1c7eff10bfdf0b 0x3cf9ffff01ffff07

def z278 : W := mkw 0x001c76f5000f5a00 0x0051b7fc000f1800

def z279 : W := mkw 0x0000bd42ed400000 0x007e3fc3fff00000

def z280 : W := mkw 0xda1c57bd36b76b5b 0xffffffffffffffff

def z281 : W := mkw 0x0000008000024000 0x0061bf80000fe000

def z282 : W := mkw 0x7989006e11d11d0f 0x3c98407f01f01f07

def z283 : W := mkw 0x2923fc62cb58b5c5 0x3ebf68438ff8ffc7

def z284 : W := mkw 0x80640080020ee0f0 0xc3018000000fe0f8

def z285 : W := mkw 0xa164bdc2ef4ef4f4 0xc367bf80fe0fe0f8

def z286 : W := mkw 0xfa880084021f7bff 0xff81c000000fffff

def z287 : W := mkw 0x001d7effd18fde00 0x047dfffff18fff00

def z288 : W := mkw 0x002028428a08b4c0 0x063f68438e08ffc0

def z289 : W := mkw 0x21a93862c94c94a4 0x0000000000000000

def z290 : W := mkw 0x0003fc62c9400000 0x003e28438ff00000

def z291 : W := mkw 0x001fff7bfdec9400 0x007e3ffffff00000

def z292 : W := mkw 0x8003fffbffe26050 0xc37fbfffffffe0f8

def z293 : W := mkw 0xfa9d7ffff7bfffff 0xffffffffffffffff

def z294 : W := mkw 0xfb2028c68b5bffdf 0xffbfe8438fffffff

def z295 : W := mkw 0x7a89027d11b11b0f 0x3c98407f01f01f07

def z296 : W := mkw 0x0000bf19fca00000 0x007e3ffffff00000

def z297 : W := mkw 0x00007e7300089400 0x04797fff0008ff00

def z298 : W := mkw 0x5089306cd185082a 0xc154b07cf1870038

def z299 : W := mkw 0x80638108ffe020f0 0xc3060000fff000f8

def z300 : W := mkw 0xda002bdf36bbff5b 0xffffffffffffffff

def z301 : W := mkw 0x00000000c00000a0 0xc3040000f00000f8

def z302 : W := mkw 0x0000950064000000 0x0040178070000000

def z303 : W := mkw 0x0000000000000000 0x003e28438ff00000

def z304 : W := mkw 0xfb200084021bffdf 0xff81c000000fffff

def z305 : W := mkw 0x80600000020020f0 0xc3000000000000f8

def z306 : W := mkw 0x00008100ec000000 0x00060000fe000000

def z307 : W := mkw 0x8a144f932632e751 0x042a4f830e70e700

def z308 : W := mkw 0x00038319fde00000 0x007e3ffffff00000

def z309 : W := mkw 0x0064bc00c80c80a0 0xc345b000f00f00f8

def z310 : W := mkw 0xd200010834a0001a 0xc100000070000038

def z311 : W := mkw 0x293fffffffffffc5 0x3effffffffffffc7

def z312 : W := mkw 0xda67ffffffffebfb 0xffffffffffffffff

def z313 : W := mkw 0x001842f700035e00 0x0479ffff000fff00

def z314 : W := mkw 0x201c7ef7810fde84 0x3efdffff818fffc7

def z315 : W := mkw 0x8a00039526336b51 0x047bffff0e7fff00

def z316 : W := mkw 0x001c7ce6000fde00 0x0401c000000fff00

def z317 : W := mkw 0x805cfff7640fde30 0xc579ffff700fff38

def z318 : W := mkw 0x00187e7700011e00 0x04787fff00001f00

def z319 : W := mkw 0x0002cf1b3ce00000 0x007e3ffffff00000

def z320 : W := mkw 0x00080004000d1800 0x00018000000f1800

def z321 : W := mkw 0x000c3ce4000fd800 0x0071bffc000ff800

def z322 : W := mkw 0x0067ff7bfdec80a0 0x007e3ffffff00000

def z323 : W := mkw 0x708b427f11e1180e 0x3898007f01f01807

def z324 : W := mkw 0xda00008c12936b5b 0xffd5f07cf18fffff

def z325 : W := mkw 0x001c542000040000 0x0000000000000000

def z326 : W := mkw 0x20013068d1881084 0x3ad5307cf18818c7

def z327 : W := mkw 0x8044958066066070 0xc367bf80fe0fe0f8

def z328 : W := mkw 0x292008420b50b545 0x3cba48430ff0ff07

def z329 : W := mkw 0x70883004c00d18ae 0xfbc5b000f00f18ff

def z330 : W := mkw 0x0003ff7b74a00000 0x00783fff70000000

def z331 : W := mkw 0xfa8903fd37b37b5f 0xffffffffffffffff

def z332 : W := mkw 0xf0efffffffeff8fe 0xfbffbffffffff8ff

def z333 : W := mkw 0x000832f5000f5a00 0x0479ffff000fff00

def z334 : W := mkw 0xfa89316cf7bd39ff 0xfbd7b07cffff18ff

def z335 : W := mkw 0x0020280088088080 0x0000000000000000

def z336 : W := mkw 0xf08931ecf78f78fe 0xfbf7bffcff8ff8ff

def z337 : W := mkw 0x0000204081000000 0x0014204081800000

def z338 : W := mkw 0x002000008a0020c0 0x020600008e0000c0

def z339 : W := mkw 0x80649d806e06e070 0xc1629f807e07e038

def z340 : W := mkw 0x00187277000d1e00 0x0459f07f000f1f00

def z341 : W := mkw 0x7089006c1181180e 0xfbd5b07cf18f18ff

def z342 : W := mkw 0xf0e18108ff8020fe 0xfb860000ff8000ff

def z343 : W := mkw 0x2120284289489484 0x3a952040818818c7

def z344 : W := mkw 0xda03ff7bfff0215b 0xfbfe3ffffff000ff

def z345 : W := mkw 0x20893060c10c10a4 0x3a952040818818c7

def z346 : W := mkw 0x806081002e002050 0x000200000e000000

def z347 : W := mkw 0x001c56b5000fde00 0x0441d7bc000fff00

def z348 : W := mkw 0x7089386ed18d9cae 0xfffdf87ff18fffff

def z349 : W := mkw 0x8000039526036a50 0xc77ffffffe0ffff8

def z350 : W := mkw 0x80202980ae0ae0d0 0xc367bf80fe0fe0f8

def z351 : W := mkw 0x806cbde4ee0ff8f0 0xc377bffcfe0ff8f8

def z352 : W := mkw 0x7989306ed1dd1daf 0xffddf07ff1ff1fff

def z353 : W := mkw 0x7089386ed9cd18ae 0xfbffb87fffff18ff

def z354 : W := mkw 0x2923ff7bfff021c5 0x3afe3ffffff000c7

def z355 : W := mkw 0x70a9386cdb8db8ee 0xfbf7b87cff8ff8ff

def z356 : W := mkw 0x082028008a18a1c1 0x3ebf68438ff8ffc7

def z357 : W := mkw 0x212028428b48b4c4 0x022728008e08e0c0

def z358 : W := mkw 0x00010008d1800000 0x00040000f1800000

def z359 : W := mkw 0xda64bd84ee1febfb 0xffe7ff80fe0fffff

def z360 : W := mkw 0x0017fffbfde2c600 0x047e7ffffff0e700

def z361 : W := mkw 0x292000000218b5c5 0x3ebf68438ff8ffc7

def z362 : W := mkw 0xa960a942ef58b5f5 0xffbf6843fff8ffff

def z363 : W := mkw 0x0923ff7bfff0a541 0x047e7ffffff0e700

def z364 : W := mkw 0x00038000c9400000 0x0000000000000000

def z365 : W := mkw 0x8864bd80ee1ee1f1 0xffffffc3ffffffff

def z366 : W := mkw 0x0000031124200000 0x002a0f830e700000

def z367 : W := mkw 0xda202b9dbebbebdb 0xffffffffffffffff

def z368 : W := mkw 0xd200039d36a36a5a 0xc367bfbcfe0fe0f8

def z369 : W := mkw 0x8044b580e40e40b0 0xc345b780f00f00f8

def z370 : W := mkw 0xda00010c36b1295b 0xfbd7b07cffff18ff

def z371 : W := mkw 0x29386a778b59bfc5 0x3ebf687f8ff8ffc7

def z372 : W := mkw 0xda00018426136b5b 0xffe7ff80fe0fffff

def z373 : W := mkw 0x0003cf7b3de00000 0x003a0fff0ff00000

def z374 : W := mkw 0x292028420218b5c5 0x3eb968430008ffc7

def z375 : W := mkw 0x0000004201400000 0x0018004301f00000

def z376 : W := mkw 0xf0fdffffff8ffefe 0xffffffffff8fffff

def z377 : W := mkw 0x8064fff3ee0ee0f0 0xc37fbffffe0fe0f8

def z378 : W := mkw 0x00144c0200008400 0x0000000000000000

def z379 : W := mkw 0x0003727bd1e00000 0x005c307ff1f00000

def z380 : W := mkw 0x500000040001080a 0xfb818000000f18ff

def z381 : W := mkw 0xda00039d36b36b5b 0xffc1d7bc700fffff

def z382 : W := mkw 0x0007fffbfdeec000 0x007fbfffffffe000

def z383 : W := mkw 0x293c7ef7021fffc5 0x3ef9ffff000fffc7

def z384 : W := mkw 0x709d7c6ed18d9cae 0xfbd5b07cf18f18ff

def z385 : W := mkw 0x202028408b08b0c4 0x3ab728408f88f8c7

def z386 : W := mkw 0x8047d7b974a64030 0xc14097bc70070038

def z387 : W := mkw 0x0000008400034a00 0x0401c000000fff00

def z388 : W := mkw 0x00007ef700034a00 0x0479ffff000fff00

def z389 : W := mkw 0x7083ff7bfde000ae 0xfbfe3ffffff000ff

def z390 : W := mkw 0xa0edbde0ef0ef0f4 0xc367bf80fe0fe0f8

def z391 : W := mkw 0xa964adc2af5af5d5 0x3ebf6fc38ff8ffc7

def z392 : W := mkw 0x092000000210a541 0x040040000000e700

def z393 : W := mkw 0x508100085080002a 0xc100000070000038

def z394 : W := mkw 0x7089306cd181180e 0x38d4307cf1801807

def z395 : W := mkw 0x0008006400011800 0x0010007c00001800

def z396 : W := mkw 0x5089302cd08d08aa 0xc345b03cf00f00f8

def z397 : W := mkw 0x0003fe73c9400000 0x00783fff00000000

def z398 : W := mkw 0x209d7ef7c10fdea4 0x0479ffff000fff00

def z399 : W := mkw 0x8067bd88ffeee0f0 0xc367bf80ffffe0f8

def z400 : W := mkw 0xda648f9d3eb3eb5b 0xffffffffffffffff

def z401 : W := mkw 0x2000284281089484 0x3ebd68438188ffc7

def z402 : W := mkw 0x807cfde2ee0ef4f0 0xc367bf80fe0fe0f8

def z403 : W := mkw 0x8060b100ee0c20f0 0xc347b000fe0f00f8

def z404 : W := mkw 0x001c42f7000fde00 0x0419c07f000fff00

def z405 : W := mkw 0x292028428b58b5c5 0x042a48030e70e700

def z406 : W := mkw 0x5001306cd181080a 0xfbd5b07cf18f18ff

def z407 : W := mkw 0xda60839dfeb36bfb 0xffffffffffffffff

def z408 : W := mkw 0xf0e9b16cff8d38fe 0xfbd7b07cff8f18ff

def z409 : W := mkw 0x001c7e77000d9e00 0x0418407f00001f00

def z410 : W := mkw 0x0000284289489400 0x043f68438ff8ff00

def z411 : W := mkw 0x001c7eb5000fca00 0x0061bfbc000fe000

def z412 : W := mkw 0xd203d7bd74a34a1a 0xc14097bc70070038

def z413 : W := mkw 0x00043c80c00ec0a0 0xc365bf80f00fe0f8

def z414 : W := mkw 0x001c4e97000fde00 0x0429cf83000fff00

def z415 : W := mkw 0x001c0000000c9400 0x0000000000000000

def z416 : W := mkw 0x0000284289400000 0x0000000000000000

def z417 : W := mkw 0x0000080200008400 0x042848030000e700

def z418 : W := mkw 0x2123fc62c9489484 0x0000000000000000

def z419 : W := mkw 0x20083064810d1884 0x3ad5b07c818f18c7

def z420 : W := mkw 0xfb20039dbff36bdf 0xffffffffffffffff

def z421 : W := mkw 0x709c0084000fdeae 0xff81c000000fffff

def z422 : W := mkw 0x807fffffffeffef0 0xc77ffffffffffff8

def z423 : W := mkw 0x7089306c118d180e 0x38d1b07c018f1807

def z424 : W := mkw 0x0000000000089400 0x040140000008ff00

def z425 : W := mkw 0x709d7eff118fde0e 0x3cf9ffff018fff07

def z426 : W := mkw 0x002028428b48a0c0 0x023f28438ff8e0c0

def z427 : W := mkw 0x70812048d18810ae 0xfb952040f18818ff

def z428 : W := mkw 0x7b00025f11f11f0f 0x3c98407f01f01f07

def z429 : W := mkw 0x2000000081000084 0x3a840000818000c7

def z430 : W := mkw 0x8044858024024010 0x0000078000000000

def z431 : W := mkw 0xd203fffffde34a1a 0xc17ebffffff70038

def z432 : W := mkw 0x00087e77000d1800 0x0079bfff000f1800

def z433 : W := mkw 0x5a00021d12b12b4b 0x3ebf687f8ff8ffc7

def z434 : W := mkw 0x001cfff7ec0fde00 0x047ffffffe0fff00

def z435 : W := mkw 0xa9640080021ef5f5 0xff81c000000fffff

def z436 : W := mkw 0x8047fffbfde64030 0xc17ebffffff70038

def z437 : W := mkw 0x28002040831831c5 0x3ebf68438ff8ffc7

def z438 : W := mkw 0x8063ff7bffe020f0 0xc37e3ffffff000f8

def z439 : W := mkw 0x5089102c5085082a 0xfbd5b07cf18f18ff

def z440 : W := mkw 0x0002ff13ec600000 0x006e3f83fe700000

def z441 : W := mkw 0x001c28c6000fde00 0x0439e843000fff00

def z442 : W := mkw 0x001400800002c600 0x040040000000e700

def z443 : W := mkw 0xfb0003df37f37f5f 0xffffffffffffffff

def z444 : W := mkw 0x0089102040040020 0x0000000000000000

def z445 : W := mkw 0x8000039936a26050 0xc37fbfffffffe0f8

def z446 : W := mkw 0x007cfc62c80c94a0 0x0000000000000000

def z447 : W := mkw 0x092008020a50a541 0x3ebf68438ff8ffc7

def z448 : W := mkw 0xda02cf9f3ef36b5b 0xffffffffffffffff

def z449 : W := mkw 0x0010421300000600 0x0408400300000700

def z450 : W := mkw 0x8800018026126151 0xffffffc3ffffffff

def z451 : W := mkw 0xdb200b9f3ef3ef5b 0xffffffffffffffff

def z452 : W := mkw 0x00040080000ec000 0x00018000000fe000

def z453 : W := mkw 0x708d3cecd18fd8ae 0xfbf5bffcf18ff8ff

def z454 : W := mkw 0x00043c00000c8000 0x0000000000000000

def z455 : W := mkw 0xa92029c2af5af5d5 0xffffffc3ffffffff

def z456 : W := mkw 0x70897e7fd18d18ae 0xfbfdbffff18f18ff

def z457 : W := mkw 0x001b427f11e11e00 0x0418407f01f01f00

def z458 : W := mkw 0xda1c039d36bfff5b 0xffffffffffffffff

def z459 : W := mkw 0x7099427f11811e0e 0x3c98407f01801f07

def z460 : W := mkw 0x20003040c10c10a4 0xfbd5b040f18f18ff

def z461 : W := mkw 0xd0cd95ac7487483a 0xc14097bc70070038

def z462 : W := mkw 0xa964bd80ef5ee1f5 0xfbe7bf80ffffe0ff

def z463 : W := mkw 0xd200039d34a34a1a 0xfbd5b7fcf18f18ff

def z464 : W := mkw 0x7089006cd18118ae 0xfb94007cf18018ff

def z465 : W := mkw 0x8064bd80ee02e050 0x00663f80fe00e000

def z466 : W := mkw 0x001c56b500074a00 0x0479ffff000fff00

def z467 : W := mkw 0x0002421300600000 0x0008000300700000

def z468 : W := mkw 0x0000bc00c8000000 0x0000000000000000

def z469 : W := mkw 0x2100004201401404 0x0000000000000000

def z470 : W := mkw 0x2922ef53af78b5c5 0x3ebf6fc38ff8ffc7

def z471 : W := mkw 0x708b727fd1ed18ae 0xfbddb07ff1ff18ff

def z472 : W := mkw 0x00147e93000ec600 0x0469ff83000fe700

def z473 : W := mkw 0xda1c7ef7021fff5b 0xfff9ffff000fffff

def z474 : W := mkw 0x213c7c62894c9484 0x0000000000000000

def z475 : W := mkw 0x20893064c10d18a4 0x0051b07c000f1800

def z476 : W := mkw 0x002008000a00a040 0x002208000e00e000

def z477 : W := mkw 0x80640180260ee0f0 0xc367bf80fe0fe0f8

def z478 : W := mkw 0xda0833fd36bf7b5b 0xffffffffffffffff

def z479 : W := mkw 0x89648d822e52e551 0x042a4f830e70e700

def z480 : W := mkw 0xd21c7fff34afde1a 0xc579ffff700fff38

def z481 : W := mkw 0x0064bc00ca0ca0e0 0x022728008e08e0c0

def z482 : W := mkw 0x8a03fffbfff26351 0x047e7ffffff0e700

def z483 : W := mkw 0x7889306cd39d39ef 0xfffff87fffffffff

def z484 : W := mkw 0x20edbc60c90c90a4 0x0000000000000000

def z485 : W := mkw 0xa97cfff7ef5ffff5 0xffffffffffffffff

def z486 : W := mkw 0xfaedbffdffbffbff 0xffffffffffffffff

def z487 : W := mkw 0x29200000021021c5 0x3a800000000000c7

def z488 : W := mkw 0x8000bd80ee026050 0xc367bf80fe0fe0f8

def z489 : W := mkw 0x00243c808a0ee0c0 0x0267bf808e0fe0c0

def z490 : W := mkw 0xfb64bfdfffffffff 0xffffffffffffffff

def z491 : W := mkw 0xd200039d34a34a1a 0xc579ffff700fff38

def z492 : W := mkw 0x8964bd82ee5ee5f1 0xc76fff83fe7fe7f8

def z493 : W := mkw 0x0064bc80c80ec0a0 0x0061bf80000fe000

def z494 : W := mkw 0x0014469100024200 0x0000078000000000

def z495 : W := mkw 0x8040810064000030 0xc100000070000038

def z496 : W := mkw 0x001c7ce2000ed400 0x0061bf80000fe000

def z497 : W := mkw 0x7089006c118d18ae 0xfb91807c018f18ff

def z498 : W := mkw 0xd0edbdacfe8fe8fa 0xc367bfbcfe0fe0f8

def z499 : W := mkw 0x00002b5bbde00000 0x007e3ffffff00000

def z500 : W := mkw 0x2000004001001004 0x3890004001801807

def z501 : W := mkw 0xa967fffbfffef5f5 0xffffffffffffffff

def z502 : W := mkw 0xda03839dfff36b5b 0xffffffffffffffff

def z503 : W := mkw 0xda00039936b2635b 0xffae4f83fff0e7ff

def z504 : W := mkw 0x001c7e73000c9400 0x00783fff00000000

def z505 : W := mkw 0x70893064c10d18ae 0xfb818000000f18ff

def z506 : W := mkw 0x8000018026026050 0x00220f800e00e000

def z507 : W := mkw 0x001fffff74afde00 0x0479ffff700fff00

def z508 : W := mkw 0x0008102400050800 0x0040903c00070000

def z509 : W := mkw 0x7089306cd18d18ae 0x3890007c01801807

def z510 : W := mkw 0x0000284200089400 0x0000000000000000

def z511 : W := mkw 0x0003f779f5a00000 0x005437fcf1800000

def z512 : W := mkw 0x001ffc62c94c9400 0x0000000000000000

def z513 : W := mkw 0x0003c37bfde00000 0x001e007ffff00000

def z514 : W := mkw 0x0800031936b02141 0x3eff7ffffff8ffc7

def z515 : W := mkw 0x5a00031d34b10b0b 0x3cfe7ffffff01f07

def z516 : W := mkw 0x509d7eff508fde2a 0xc579ffff700fff38

def z517 : W := mkw 0xda00008402136b5b 0xffbfe8438fffffff

def z518 : W := mkw 0x00040c800002c000 0x00200f800000e000

def z519 : W := mkw 0x292000008b5021c5 0x3ebf68438ff8ffc7

def z520 : W := mkw 0x2923a94afff8b5c5 0x3ebf6843fff8ffc7

def z521 : W := mkw 0x0003000811e00000 0x0000000001f00000

def z522 : W := mkw 0x20893068d18c10a4 0x0054307cf1800000

def z523 : W := mkw 0x709ffffffdefdeae 0xffffffffffffffff

def z524 : W := mkw 0x5a03ff7ffdf10b0b 0x3cfe7ffffff01f07

def z525 : W := mkw 0xda00029d12b36b5b 0xff99c07f01ffffff

def z526 : W := mkw 0xf0ec0084020ff8fe 0xfb818000000ff8ff

def z527 : W := mkw 0x709c7ef7000fdeae 0xfff9ffff000fffff

def z528 : W := mkw 0xd200008400034a1a 0xc100800000070038

def z529 : W := mkw 0x8a64bf91ee3ee3f1 0xc76fff83fe7fe7f8

def z530 : W := mkw 0x0003cf1bfde00000 0x002e0f83fff00000

def z531 : W := mkw 0xd244979d74a74a3a 0xc14097bc70070038

def z532 : W := mkw 0xda1843ff36b37f5b 0xffffffffffffffff

def z533 : W := mkw 0xfb20039d36bbffdf 0xffffffffffffffff

def z534 : W := mkw 0x807c0084020ffef0 0xc701c000000ffff8

def z535 : W := mkw 0x00013379f5a00000 0x007e3ffffff00000

def z536 : W := mkw 0x001fd7bd74a74a00 0x004097bc70070000

def z537 : W := mkw 0x0003d77b75e00000 0x005817ff71f00000

def z538 : W := mkw 0x0000563100000000 0x004017bc00000000

def z539 : W := mkw 0x292838668b5dbdc5 0x3efff87f8fffffc7

def z540 : W := mkw 0x708100081180000e 0x3880000001800007

def z541 : W := mkw 0xfa8bffffffff7bff 0xffffffffffffffff

def z542 : W := mkw 0x5000029d10834a0a 0xfffdfffff18fffff

def z543 : W := mkw 0x0003b168fde00000 0x0056307cfff00000

def z544 : W := mkw 0xfba93bffffffffff 0xffffffffffffffff

def z545 : W := mkw 0xda03d7bd76b36b5b 0xffffffffffffffff

def z546 : W := mkw 0x092028428b50a541 0x043e68438ff0e700

def z547 : W := mkw 0xd064bd8cfe8fe8fa 0xfbf7bffcff8ff8ff

def z548 : W := mkw 0x70813068d18000ae 0xfbd4307cf18000ff

def z549 : W := mkw 0x00047ef3000ec000 0x0079bfff000fe000

def z550 : W := mkw 0x0018406200001400 0x0000000000000000

def z551 : W := mkw 0xa96428c28b5ef5f5 0xffbfe8438fffffff

def z552 : W := mkw 0x00203800ca0ca0e0 0xc367b800fe0fe0f8

def z553 : W := mkw 0xda00bf9dfeb36b5b 0xffffffffffffffff

def z554 : W := mkw 0x0000280000088000 0x002128000008e000

def z555 : W := mkw 0x001c56f700075e00 0x0458d7ff00071f00

def z556 : W := mkw 0x00013060c1000000 0x0000000000000000

def z557 : W := mkw 0x2918427701511f05 0x3c98407f01f01f07

def z558 : W := mkw 0x292028428b5021c5 0x3abe28438ff000c7

def z559 : W := mkw 0x0003bd08fde00000 0x00663f80fff00000

def z560 : W := mkw 0x500000081080000a 0xfb840000f18000ff

def z561 : W := mkw 0x001c5eb70007ce00 0x0468dfbf0007e700

def z562 : W := mkw 0x000281002c600000 0x000200000e700000

def z563 : W := mkw 0x0003ff7bfde89400 0x047f7ffffff8ff00

def z564 : W := mkw 0x0044940040040020 0x0000000000000000

def z565 : W := mkw 0x0009306cd18d1800 0x0055b07cf18f1800

def z566 : W := mkw 0x20810000c10000a4 0x0000000000000000

def z567 : W := mkw 0x2089006001001004 0x0000000000000000

def z568 : W := mkw 0xda608108feb021fb 0xfb860000fff000ff

def z569 : W := mkw 0x292028008a18b5c5 0x3ea768008e08ffc7

def z570 : W := mkw 0x5a00000400110b0b 0x3c80400000001f07

def z571 : W := mkw 0x70893068d18c10ae 0xfb840000f18000ff

def z572 : W := mkw 0x0003ff7bfde00000 0x004017bc70000000

def z573 : W := mkw 0x208bfc62c94c10a4 0x0000000000000000

def z574 : W := mkw 0x5a00029d10b34b0b 0x3cf9ffff01ffff07

def z575 : W := mkw 0xfb200108bff021df 0xfb860000fff000ff

def z576 : W := mkw 0x7a89327dd1bd1baf 0xffddf07ff1ff1fff

def z577 : W := mkw 0x0004148000064000 0x0040978000070000

def z578 : W := mkw 0x5089002c1081080a 0x0000003c00000000

def z579 : W := mkw 0x80648180ee0ee0f0 0xc3078000fe0fe0f8

def z580 : W := mkw 0xda640084021febfb 0xff81c000000fffff

def z581 : W := mkw 0xda00039d36b36b5b 0xfbc697bcfff700ff

def z582 : W := mkw 0x0003fd6afde00000 0x00060000fff00000

def z583 : W := mkw 0x79a9286e9bd9bdcf 0x3ebf687f8ff8ffc7

def z584 : W := mkw 0x5000000c1081080a 0x3890007c01801807

def z585 : W := mkw 0x0002ef53ad600000 0x003e2fc38ff00000

def z586 : W := mkw 0x0001102850800000 0x0040103c70000000

def z587 : W := mkw 0x8064bd80ee0ee0f0 0x00220f800e00e000

def z588 : W := mkw 0x0000000000000000 0x043968430008ff00

def z589 : W := mkw 0x709d30ecd18fdeae 0xffd5f07cf18fffff

def z590 : W := mkw 0x806428808a0ee0f0 0xc327a8008e0fe0f8

def z591 : W := mkw 0x7099727fd18d1eae 0xffddf07ff18f1fff

def z592 : W := mkw 0xfb3c7fffbfffffdf 0xffffffffffffffff

def z593 : W := mkw 0x807cffb5ee0feaf0 0xc367bfbcfe0fe0f8

def z594 : W := mkw 0xfb20294abff8b5df 0xffbf6843fff8ffff

def z595 : W := mkw 0x0002c71124200000 0x0000078000000000

def z596 : W := mkw 0xda00039d36b36b5b 0xc56adfbf7e77e738

def z597 : W := mkw 0x29a93862cb5cb5e5 0x3ebf68438ff8ffc7

def z598 : W := mkw 0xda00018c36b36b5b 0xff87c000ffffffff

def z599 : W := mkw 0xda64039d36bfebfb 0xffffffffffffffff

def z600 : W := mkw 0x29346ed38b5af7c5 0x3ebf6fc38ff8ffc7

def z601 : W := mkw 0x092028028a58a5c1 0x062f68038e78e7c0

def z602 : W := mkw 0x80648d802e0ee0f0 0xc3238f800e0fe0f8

def z603 : W := mkw 0x093c7ef70a5fff41 0x047bffff0e7fff00

def z604 : W := mkw 0x807cfff72e0ffe50 0x047bffff0e0fff00

def z605 : W := mkw 0x292028428b58b5c5 0x3e8140000008ffc7

def z606 : W := mkw 0x292000420358b5c5 0x3e99404301f8ffc7

def z607 : W := mkw 0x2920284289589585 0x3c98404301f01f07

def z608 : W := mkw 0x8067ffb9feaee0f0 0xc367bfbcfe0fe0f8

def z609 : W := mkw 0x292000428b5035c5 0x3e9e40438ff01fc7

def z610 : W := mkw 0x0002cc0208400000 0x0000000000000000

def z611 : W := mkw 0x8044bd80ec064030 0xc166bf80fe070038

def z612 : W := mkw 0x00017e7bd1800000 0x007c3ffff1800000

def z613 : W := mkw 0x0000427300000000 0x0018007f00000000

def z614 : W := mkw 0xda00039d36b36b5b 0x3cba4fff0ff0ff07

def z615 : W := mkw 0x0003406201400000 0x0000000000000000

def z616 : W := mkw 0x0000004200001400 0x0418404300001f00

def z617 : W := mkw 0x0067fc62c94c80a0 0x0000000000000000

def z618 : W := mkw 0x709d76fdd18f5aae 0xfbd5b7fcf18f18ff

def z619 : W := mkw 0x00083060000c1000 0x0000000000000000

def z620 : W := mkw 0xda00039526336b5b 0xffabcf830e7fffff

def z621 : W := mkw 0xfa81039df7b36bff 0xffffffffffffffff

def z622 : W := mkw 0x2000000000081084 0x3a810000000818c7

def z623 : W := mkw 0x708800040001180e 0x3880000000001807

def z624 : W := mkw 0x0800029502136b41 0x3effffff8fffffc7

def z625 : W := mkw 0x20893060c10c10a4 0xc345b000f00f00f8

def z626 : W := mkw 0xf0ecbd84ee0ff8fe 0xfbe7bf80fe0ff8ff

def z627 : W := mkw 0x00004e1300000000 0x00280f8300000000

def z628 : W := mkw 0x508800040005082a 0xc100800000070038

def z629 : W := mkw 0x508bd73d74a5082a 0xc14097bc70070038

def z630 : W := mkw 0x2920bd42ef58b5c5 0x3eff7fc3fff8ffc7

def z631 : W := mkw 0x0003a94afde00000 0x003e2843fff00000

def z632 : W := mkw 0x0000280088000000 0x002628008e000000

def z633 : W := mkw 0x2903ff7bfdf01505 0x3cfe7ffffff01f07

def z634 : W := mkw 0x79a1284adbd8b5ef 0xffbf6843fff8ffff

def z635 : W := mkw 0x0001386ad9c00000 0x007e387ffff00000

def z636 : W := mkw 0x0000306000000000 0x0050307c00000000

def z637 : W := mkw 0x0922cf132e70a541 0x042a4f830e70e700

def z638 : W := mkw 0x209d7c62c10c94a4 0x0000000000000000

def z639 : W := mkw 0x0003810874a00000 0x0000000070000000

def z640 : W := mkw 0x0000ff73ec000000 0x007e3ffffe000000

def z641 : W := mkw 0x8064bf95ee0feaf0 0xc77ffffffe0ffff8

def z642 : W := mkw 0xd000018c3683685a 0xfbf7bffcff8ff8ff

def z643 : W := mkw 0x8066ff93ee6ee0f0 0xc36fbf83fe7fe0f8

def z644 : W := mkw 0xda7cfffffebffffb 0xffffffffffffffff

def z645 : W := mkw 0x0003fd62ed400000 0x00663f80fe000000

def z646 : W := mkw 0x5000031d34a1080a 0xfbffbfffffff18ff

def z647 : W := mkw 0x5800000c1291294b 0xfffff87fffffffff

def z648 : W := mkw 0x0120080208408400 0x0000000000000000

def z649 : W := mkw 0x8066cf932e62e050 0x002a0f830e70e000

def z650 : W := mkw 0x801c7ff7260ffe50 0xc77ffffffe0ffff8

def z651 : W := mkw 0x00003c0000000000 0x00603f8000000000

def z652 : W := mkw 0x292028008b58a1c5 0x3aa728008ff8e0c7

def z653 : W := mkw 0x8060bd00ee0020f0 0xc3663f80fe0000f8

def z654 : W := mkw 0x0000080208400000 0x002a08030e700000

def z655 : W := mkw 0x092028420a58b541 0x043b68430e78ff00

def z656 : W := mkw 0x292008028b50a5c5 0x3eae48038ff0e7c7

def z657 : W := mkw 0x70882044810d18ae 0xfb95a040818f18ff

def z658 : W := mkw 0x2900000000101505 0x3c80400000001f07

def z659 : W := mkw 0x807c7ef7020ffef0 0xc779ffff000ffff8

def z660 : W := mkw 0x708932fdd18f5aae 0xfffdfffff18fffff

def z661 : W := mkw 0x5a00021d10b10b0b 0xffddf07ff1ff1fff

def z662 : W := mkw 0xda1fffffffffff5b 0xffffffffffffffff

def z663 : W := mkw 0x001ffffffde74a00 0x007ebffffff70000

def z664 : W := mkw 0x29236a7b9bf8b5c5 0x3ebf687f8ff8ffc7

def z665 : W := mkw 0x292020408b5831c5 0x3a9720408ff818c7

def z666 : W := mkw 0x291c7ef7015fdf05 0x3cf9ffff01ffff07

def z667 : W := mkw 0x0003d42040000000 0x0000000000000000

def z668 : W := mkw 0xd200039d34a34a1a 0xc17ebffffff70038

def z669 : W := mkw 0x7089bd6cfd8d18ae 0xfbf7bffcff8f18ff

def z670 : W := mkw 0x805cd7b564074a30 0xc14097bc70070038

def z671 : W := mkw 0x7089206c9189188e 0x3a95207c818818c7

def z672 : W := mkw 0x807cbd84ee0ffef0 0xc767ff80fe0ffff8

def z673 : W := mkw 0x081c7ef7021fff41 0x3effffff8fffffc7

def z674 : W := mkw 0x0020bd00ee08a0c0 0x02673f80fe08e0c0

def z675 : W := mkw 0x806400800202e050 0x000000000000e000

def z676 : W := mkw 0x09344e930a52e741 0x042a4f830e70e700

def z677 : W := mkw 0xda00039d34b34b1b 0xfdd8d7ff71f71f3f

def z678 : W := mkw 0x2900204281581585 0x3e9d604381f81fc7

def z679 : W := mkw 0x708bb16cfded18ae 0xfbd7b07cffff18ff

def z680 : W := mkw 0x001f7eff11efde00 0x0479ffff01ffff00

def z681 : W := mkw 0x00003000000c0000 0x0041b000000f0000

def z682 : W := mkw 0x0000039d34a34a00 0x047fffffffffff00

def z683 : W := mkw 0x0001bd68fd800000 0x00763ffcff800000

def z684 : W := mkw 0x001c008400074a00 0x0000800000070000

def z685 : W := mkw 0x8074ff93ee0ee6f0 0xc76fff83fe0fe7f8

def z686 : W := mkw 0x0016cf932c62c600 0x042a4f830e70e700

def z687 : W := mkw 0x0064bd00ec0c80a0 0x00663f80fe000000

def z688 : W := mkw 0x79a828468b5dbdef 0xffbfe8438fffffff

def z689 : W := mkw 0x0900000200500501 0x0408400300700700

def z690 : W := mkw 0x8074cf932e02e650 0x042a4f830e00e700

def z691 : W := mkw 0x0000200080080080 0x02052000800800c0

def z692 : W := mkw 0x2120000000089484 0x0000000000000000

def z693 : W := mkw 0x708bf77df5ad18ae 0xfbd5b7fcf18f18ff

def z694 : W := mkw 0x2000204081081084 0x0000000000000000

def z695 : W := mkw 0x292000008b58b5c5 0x3e8740008ff8ffc7

def z696 : W := mkw 0x8064ad80ae0ae0d0 0x02272f808e08e0c0

def z697 : W := mkw 0x00007c6200000000 0x0000000000000000

def z698 : W := mkw 0xda00018836b2615b 0xfbe7bf80ffffe0ff

def z699 : W := mkw 0x70838108fde000ae 0xfb860000fff000ff

def z700 : W := mkw 0x508bff7ffde5082a 0xc17ebffffff70038

def z701 : W := mkw 0x0004bd80ec0ec000 0x0067bf80fe0fe000

def z702 : W := mkw 0x7089106c5185182e 0xf9d0907c7187183f

def z703 : W := mkw 0x7089000cd18d18ae 0xfb858000f18f18ff

def z704 : W := mkw 0x80643080c20ee0f0 0xc345b000f00fe0f8

def z705 : W := mkw 0x00013068d18c00a0 0xc355b07cf18f00f8

def z706 : W := mkw 0x79a80004021dbdef 0xff81c000000fffff

def z707 : W := mkw 0x5a00025f11f10b0b 0x3c98407f01f01f07

def z708 : W := mkw 0xa044b5c0e50e50b4 0xfbd5b7c0f18f18ff

def z709 : W := mkw 0x806495806e066070 0xc14297807e070038

def z710 : W := mkw 0x5008000c108d180a 0xfbd5b07cf18f18ff

def z711 : W := mkw 0x709d306cd18d9cae 0xfbd5b07cf18f18ff

def z712 : W := mkw 0x29200000021021c5 0x3ebf68438ff8ffc7

def z713 : W := mkw 0xda00031d36b12b5b 0x3c9a407f0ff01f07

def z714 : W := mkw 0x00037f7b35e00000 0x007e3ffffff00000

def z715 : W := mkw 0x21abff7bfdec94a4 0x007e3ffffff00000

def z716 : W := mkw 0x00144e970003ce00 0x0468dfbf0007e700

def z717 : W := mkw 0xf0ed8dec3f83f85e 0x38b20ffc0f80f807

def z718 : W := mkw 0x7b18427f11f11f0f 0x3c98407f01f01f07

def z719 : W := mkw 0x8164bd82ee4ee4f0 0xc367bf80fe0fe0f8

def z720 : W := mkw 0xd200029500034a1a 0xc579ffff000fff38

def z721 : W := mkw 0x80000180260e60f0 0xc367bf80fe0fe0f8

def z722 : W := mkw 0xa164bdc2ef4ef4f4 0xc37fbfc3ffffe0f8

def z723 : W := mkw 0x0003ff39fde00000 0x00663fbcfff00000

def z724 : W := mkw 0x001c7eb5000fde00 0x0461ffbc000fff00

def z725 : W := mkw 0x2967fc62cb5cb5e5 0x3ebf68438ff8ffc7

def z726 : W := mkw 0x8067fda0ee0ee0f0 0xc367bf80fe0fe0f8

def z727 : W := mkw 0x0800204083102141 0x3ebf68438ff8ffc7

def z728 : W := mkw 0x8000018024024010 0xc161bf80700fe038

def z729 : W := mkw 0x7089006cd18d18ae 0xfb95807cf18f18ff

def z730 : W := mkw 0xd200031934a0001a 0xc17e3ffffff00038

def z731 : W := mkw 0x8044b580640e4030 0xc141b780700f0038

def z732 : W := mkw 0x00187e7700099e00 0x04797fff0008ff00

def z733 : W := mkw 0x8864bd80ee1ee1f1 0xfbe7bf80ffffe0ff

def z734 : W := mkw 0x806cbde0ee0ef0f0 0xc367bf80fe0fe0f8

def z735 : W := mkw 0x0000029500034a00 0xc77dfffff00ffff8

def z736 : W := mkw 0x8064bd80ee0ee0f0 0xc1629f807e07e038

def z737 : W := mkw 0xda1400840213ef5b 0xff81c000000fffff

def z738 : W := mkw 0xda88008402176b7b 0xff81c000000fffff

def z739 : W := mkw 0x0003ff7bfdec00a0 0x007e3ffffff00000

def z740 : W := mkw 0x001c7ef7c00fdea0 0x0479ffff000fff00

def z741 : W := mkw 0x0000bd00ec000000 0xc367bf80fe0f00f8

def z742 : W := mkw 0x5018427f10811e0a 0x3c98407f01801f07

def z743 : W := mkw 0x001c56b5000fde00 0x0479ffff000fff00

def z744 : W := mkw 0x00047ef7000fca00 0x0479ffff000fff00

def z745 : W := mkw 0x0064bf19fcac80a0 0x007e3ffffff00000

def z746 : W := mkw 0xa00021c0a70a70d4 0xfbf7bfc0ff8ff8ff

def z747 : W := mkw 0x709d7c6ed18d9cae 0xfffdf87ff18fffff

def z748 : W := mkw 0x0000031934a00000 0x3aff3ffffff818c7

def z749 : W := mkw 0x2003ff7bfde89484 0x3eff7ffffff8ffc7

def z750 : W := mkw 0xda200084021bebdb 0xff81c000000fffff

def z751 : W := mkw 0x0800004203502141 0x3ebf68438ff8ffc7

def z752 : W := mkw 0x71a9386ed9cd9cae 0xfbffb87fffff18ff

def z753 : W := mkw 0x292008420b50b545 0x3ebf68438ff8ffc7

def z754 : W := mkw 0x8964bd82ee5ee5f1 0xffffffc3ffffffff

def z755 : W := mkw 0x5089102c5085082a 0xfbc4903cf18700ff

def z756 : W := mkw 0x89648d822e52e551 0xffffffc3ffffffff

def z757 : W := mkw 0x00003295000f4a00 0x0479ffff000fff00

def z758 : W := mkw 0x5a00021d10b10b0b 0x3c80403c00001f07

def z759 : W := mkw 0xa164bdc2ef4ef4f4 0xc77fffc3fe0ffff8

def z760 : W := mkw 0x001c7ef7c00fde00 0x047dfffff00fff00

def z761 : W := mkw 0x0003ff7bfde00000 0x004617bcfff00000

def z762 : W := mkw 0x2923d73976b8b5c5 0x3ec157bc7008ffc7

def z763 : W := mkw 0x000042f700034a00 0x0479ffff000fff00

def z764 : W := mkw 0x08038108fff02141 0x3a860000fff000c7

def z765 : W := mkw 0x8064fde2ee0ee0f0 0xc367bf80fe0fe0f8

def z766 : W := mkw 0x7089106c518d18ae 0xfbd1907c718f18ff

def z767 : W := mkw 0x0803fc62cb502141 0x3ebf68438ff8ffc7

def z768 : W := mkw 0x29203c428b58b5c5 0x3eff7fc38ff8ffc7

def z769 : W := mkw 0x7001306cd189188e 0xfbd5b07cf18f18ff

def z770 : W := mkw 0x7b20021d9bf12bcf 0x3e9e407f8ff01fc7

def z771 : W := mkw 0x2923fd6afff8b5c5 0x3a860000fff000c7

def z772 : W := mkw 0x8044958064064030 0xc345b780f00f00f8

def z773 : W := mkw 0x8064bd80ee0ee0f0 0xc37fbfc3ffffe0f8

def z774 : W := mkw 0x20002359b5a81084 0x3aff3ffffff818c7

def z775 : W := mkw 0x8044bd8064064030 0xc160bf8070070038

def z776 : W := mkw 0x001c5eb7000fde00 0x0469dfbf000fff00

def z777 : W := mkw 0xa964bd82ef5ee5f5 0xffefff83ffffe7ff

def z778 : W := mkw 0x00146ed7000bde00 0x0479ffff000fff00

def z779 : W := mkw 0x5a64be1dd8bd8bab 0x3c98407f01f01f07

def z780 : W := mkw 0xda00294abff0215b 0xfbbe2843fff000ff

def z781 : W := mkw 0x00004e9700034a00 0x0479ffff000fff00

def z782 : W := mkw 0x5000284e10899c0a 0xfffdf87ff18fffff

def z783 : W := mkw 0x28000000831021c5 0x3ebf68438ff8ffc7

def z784 : W := mkw 0xfb20294abff8b5df 0xfb860000fff000ff

def z785 : W := mkw 0xa964bdc0ef1ef5f5 0xfff7ffc0ff8fffff

def z786 : W := mkw 0x001c7ef7000fdea0 0xc779ffff000ffff8

def z787 : W := mkw 0x71edbc6ed9cd9cae 0xfbd5b07cf18f18ff

def z788 : W := mkw 0x5000300cd081080a 0xfbd5b07cf18f18ff

def z789 : W := mkw 0x8a00010836b02151 0x00060000fff00000

def z790 : W := mkw 0x0003ff73ed600000 0x007a3fff0e700000

def z791 : W := mkw 0x0064bc80c80ec0a0 0xc365bf80f00fe0f8

def z792 : W := mkw 0x5289023d10a10a0a 0x0000003c00000000

def z793 : W := mkw 0x00047ef3000ed400 0x0479ffff000fff00

def z794 : W := mkw 0x001c5ef70007de00 0x0478dfff0007ff00

def z795 : W := mkw 0x08003000c21c21e1 0xfffff843ffffffff

def z796 : W := mkw 0x001842b500034a00 0x0479ffff000fff00

def z797 : W := mkw 0xda03fd6afff0215b 0xfb860000fff000ff

def z798 : W := mkw 0x0003d73974a00000 0x006a1fbf7e700000

def z799 : W := mkw 0x00147ef70003ce00 0x0479ffff000fff00

def z800 : W := mkw 0x008bff7bfde40020 0x007e3ffffff00000

def z801 : W := mkw 0x280028428b5831c5 0x3ebf68438ff8ffc7

def z802 : W := mkw 0x2964ac428b58b5c5 0x3ebf68438ff8ffc7

def z803 : W := mkw 0x8064bd80ec0ec0b0 0xc166bf80fe070038

def z804 : W := mkw 0xfba80084021fffff 0xff81c000000fffff

def z805 : W := mkw 0x8a004f9326326351 0x042a4f830e70e700

def z806 : W := mkw 0x806401802602e050 0xc367bf80fe0fe0f8

def z807 : W := mkw 0x7089027d11a1180e 0x3898007f01f01807

def z808 : W := mkw 0x2922ec428b58b5c5 0x3ebf68438ff8ffc7

def z809 : W := mkw 0x8044bd80e40ec0b0 0xc365bf80f00fe0f8

def z810 : W := mkw 0x0000971974a00000 0x007e3ffffff00000

def z811 : W := mkw 0x8000018026026050 0xfbf7bfc0ff8ff8ff

def z812 : W := mkw 0x8064ad80ae0ae0d0 0xc367bf80fe0fe0f8

def z813 : W := mkw 0x80243d80ae0ee0d0 0xc367bf80fe0fe0f8

def z814 : W := mkw 0x806742fb13eee0f0 0xc319807f01ffe0f8

def z815 : W := mkw 0x8a000b932632e751 0x042a4f830e70e700

def z816 : W := mkw 0x0002ff73ec600000 0x007e3ffffe700000

def z817 : W := mkw 0x0003ff7bfde89400 0x007e3ffffff00000

def z818 : W := mkw 0xa0edbde0ef0ef0f4 0xfbf7bfc0ff8ff8ff

def z819 : W := mkw 0x092000000210a541 0x3ebf68438ff8ffc7

def z820 : W := mkw 0x000bff7bfdec1000 0x007e3ffffff00000

def z821 : W := mkw 0x00000295000bde00 0x0479ffff000fff00

def z822 : W := mkw 0xfa88008402137b5f 0xff81c000000fffff

def z823 : W := mkw 0x800029c2260af450 0xc77fffc3fe0ffff8

def z824 : W := mkw 0x00145eb30002c600 0x04685fbf0000e700

def z825 : W := mkw 0x293c56b58b576bc5 0x3ac697bc8ff700c7

def z826 : W := mkw 0x001c3ce4000fde00 0x0471fffc000fff00

def z827 : W := mkw 0xfa80010836b021ff 0xfb860000fff000ff

def z828 : W := mkw 0x0013ff7bfde00600 0x047e7ffffff00700

def z829 : W := mkw 0xa164bdc2ef4ef4f4 0xfbf7bfc0ff8ff8ff

def z830 : W := mkw 0x708bfe7fd9ed18ae 0x3898007f01f01807

def z831 : W := mkw 0x71a9306cd9cd18ae 0xfbd5b07cf18f18ff

def z832 : W := mkw 0x201c7ef7010fde04 0x3cf9ffff018fff07

def z833 : W := mkw 0x80649d806c06c030 0xc140978070070038

def z834 : W := mkw 0x001872f7000f5e00 0x0479ffff000fff00

def z835 : W := mkw 0x8044958064064030 0xc166bf80fe070038

def z836 : W := mkw 0x001842f700035e00 0x04384fff0000ff00

def z837 : W := mkw 0xa964bd80ee1ee1f5 0xfbe7bf80fe0fe0ff

def z838 : W := mkw 0x7089306cd18d18ae 0xfbffb87fffff18ff

def z839 : W := mkw 0x0002cf1b3ce00000 0x006a1fbf7e700000

def z840 : W := mkw 0xd203839d74a34a1a 0xc14097bc70070038

def z841 : W := mkw 0xda1c7d6a36bcb55b 0xfb860000fff000ff

def z842 : W := mkw 0x8060b180ee0e60f0 0xc367bf80fe0fe0f8

def z843 : W := mkw 0xda40810876b0217b 0xfb860000fff000ff

def z844 : W := mkw 0x0000031934a00000 0xc37fbfffffff00f8

def z845 : W := mkw 0xa964bdc2ef5ef5f5 0xc76fff83fe7fe7f8

def z846 : W := mkw 0x7089102cd18d18ae 0xfbc5903cf18f18ff

def z847 : W := mkw 0xfa838108fff021ff 0xfb860000fff000ff

def z848 : W := mkw 0x80003180260e6050 0xc367bf80fe0fe0f8

def z849 : W := mkw 0x80643d80260ee0f0 0xc367bf80fe0fe0f8

def z850 : W := mkw 0x007c7ef7000fdea0 0x0479ffff000fff00

def z851 : W := mkw 0x0067ff7bfdec80a0 0xc37fbfffffff00f8

def z852 : W := mkw 0x293868628b58b5c5 0x3ebf68438ff8ffc7

def z853 : W := mkw 0x00002a95000bca00 0x0479ffff000fff00

def z854 : W := mkw 0x00007ef300024200 0x04787fff0000e700

def z855 : W := mkw 0x209d7ef7c10fdea4 0x3efdffff818fffc7

def z856 : W := mkw 0x5000306c1081080a 0xfbd5b07cf18f18ff

def z857 : W := mkw 0x00002b5b34a89400 0x047f7ffffff8ff00

def z858 : W := mkw 0xfb00008402137f5f 0xff81c000000fffff

def z859 : W := mkw 0x001c7ef7810fde00 0x047dffff818fff00

def z860 : W := mkw 0x00003f1934a00000 0x007e3ffffff00000

def z861 : W := mkw 0x80003180e40e40b0 0xc345b780f00f00f8

def z862 : W := mkw 0xd800018c3693695b 0xffffffffffffffff

def z863 : W := mkw 0x7120284e99c99c8e 0xfbd5b07cf18f18ff

def z864 : W := mkw 0xfb20010836b021df 0xfb860000fff000ff

def z865 : W := mkw 0xfa8930e4c31f7bff 0xff81c000000fffff

def z866 : W := mkw 0xda00018c36b36b5b 0xff81c000700fffff

def z867 : W := mkw 0x0003433934a00000 0x007e3ffffff00000

def z868 : W := mkw 0x8044958064064030 0xc161bf80700fe038

def z869 : W := mkw 0x8000018026026050 0xc1629f807e07e038

def z870 : W := mkw 0x8078c377ee013ef0 0xc71e407ffe001ff8

def z871 : W := mkw 0x001c4ef70003de00 0x0479ffff000fff00

def z872 : W := mkw 0x0003031935e00000 0x007e3ffffff00000

def z873 : W := mkw 0x290028428b503545 0x3ebf68438ff8ffc7

def z874 : W := mkw 0x0003fe73c9400000 0x007e3fff8ff00000

def z875 : W := mkw 0x0000029500034a00 0x0468dfbf0007e700

def z876 : W := mkw 0x001c7ef3000ed600 0x04787fff0000e700

def z877 : W := mkw 0x5a002a5f10b99f0b 0x3cb9687f01f8ff07

def z878 : W := mkw 0x5089306c508d182a 0xfbd5b07cf18f18ff

def z879 : W := mkw 0x70954e9bd182c6ae 0xffac4f83f180e7ff

def z880 : W := mkw 0x8800039936b26151 0xffffffffffffffff

def z881 : W := mkw 0xda6081083eb0215b 0xfb860000fff000ff

def z882 : W := mkw 0x292008020a58b5c5 0x3ebf68438ff8ffc7

def z883 : W := mkw 0x7a89227d93b93bcf 0x3ebf687f8ff8ffc7

def z884 : W := mkw 0x80648d802e02e050 0xc1629f807e07e038

def z885 : W := mkw 0x5a036a7f9bf12b4b 0x3ebf687f8ff8ffc7

def z886 : W := mkw 0x71a9386ed9cd9cae 0xfffdf87ff18fffff

def z887 : W := mkw 0xaa8933f1e73e73f5 0x042a4f830e70e700

def z888 : W := mkw 0xa9edbde2ef5ef5f5 0xffffffc3ffffffff

def z889 : W := mkw 0x0002cf1b3ce00000 0x003a0fff0ff00000

def z890 : W := mkw 0xa964bdc2ef5ef5f5 0xffe7ff80fe0fffff

def z891 : W := mkw 0x7089386ed18d9cae 0xfbd5b07cf18f18ff

def z892 : W := mkw 0x5089302cd08d08aa 0xfbd5b07cf18f18ff

def z893 : W := mkw 0xa064bd80ee0ef0f4 0xfbe7bf80fe0ff8ff

def z894 : W := mkw 0x88043dc2261ef551 0xffffffc3ffffffff

def z895 : W := mkw 0x8a000b932e726351 0x042a4f830e70e700

def z896 : W := mkw 0x7099706ed18d1cae 0xfbd5b07cf18f18ff

def z897 : W := mkw 0xf9ec0084021ffdff 0xff81c000000fffff

def z898 : W := mkw 0x0003d739fde00000 0x007e3ffffff00000

def z899 : W := mkw 0x201c7ef7810fde84 0x0479ffff000fff00

def z900 : W := mkw 0x2920bc42cb58b5c5 0x3ebf68438ff8ffc7

def z901 : W := mkw 0xf28933fdf5af5abe 0xc14097bc70070038

def z902 : W := mkw 0x2123ff7bfde89484 0x3aff3ffffff818c7

def z903 : W := mkw 0x7089306ed18d1cae 0xffddf07ff18f1fff

def z904 : W := mkw 0x8b2003912e726351 0x042a4f830e70e700

def z905 : W := mkw 0x7089302cd18d08ae 0xfbc5b03cf18f00ff

def z906 : W := mkw 0x7089027d11811a0e 0x3c98407f01801f07

def z907 : W := mkw 0x7089306cd18d9cae 0xffd5f07cf18fffff

def z908 : W := mkw 0x709d7ef7c10fdeae 0xfff9ffff000fffff

def z909 : W := mkw 0x7089306cd18d18ae 0xfbc4903cf18700ff

def z910 : W := mkw 0x201c7ef7894fde84 0x3effffff8fffffc7

def z911 : W := mkw 0x00036b7bbde00000 0x007e3ffffff00000

def z912 : W := mkw 0x8974cf932e52e751 0x042a4f830e70e700

def z913 : W := mkw 0x8044958066066070 0xc3469780fe0700f8

def z914 : W := mkw 0x201c7ef7c10fdea4 0xfffdfffff18fffff

def z915 : W := mkw 0x7089306cd9cd18ae 0xfbd7b07cffff18ff

def z916 : W := mkw 0x0003437b35e00000 0x003a0fff0ff00000

def z917 : W := mkw 0x00038319fde00000 0x004617bcfff00000

def z918 : W := mkw 0x8844958066166171 0xffffffc3ffffffff

def z919 : W := mkw 0x5b200a1f1af1af4b 0x3cba487f0ff0ff07

def z920 : W := mkw 0x001c56b50007ce00 0x0440d7bc0007e700

def z921 : W := mkw 0x5200021d10a10a0a 0x0418407f00001f00

def z922 : W := mkw 0x0002cf132c600000 0x007a3fff0e700000

def z923 : W := mkw 0x29203842cb58b5c5 0x3eff7843fff8ffc7

def z924 : W := mkw 0x0003ff7bfde88000 0x007f3ffffff8e000

def z925 : W := mkw 0x0003cf1bfde00000 0x007e3ffffff00000

def z926 : W := mkw 0x8000018024024010 0xc166bf80fe070038

def z927 : W := mkw 0xda00008c12936b5b 0xff85c000f18fffff

def z928 : W := mkw 0x000022d5000b5a00 0x0479ffff000fff00

def z929 : W := mkw 0x80200180ae0260d0 0xc367bf80fe0fe0f8

def z930 : W := mkw 0x8004158024064010 0xc140978070070038

def z931 : W := mkw 0x001c7f7b34ac9400 0x007e3ffffff00000

def z932 : W := mkw 0x0000031934a00000 0x047f7ffffff8ff00

def z933 : W := mkw 0x5081000c5081082a 0xfbd5b07cf18f18ff

def z934 : W := mkw 0x8064b580ee0e60f0 0xc347b780fe0f00f8

def z935 : W := mkw 0xa864bdc0ef1ef1f5 0xffffffc3ffffffff

def z936 : W := mkw 0x217cfef7c94fdea4 0x0479ffff000fff00

def z937 : W := mkw 0xa964bd80ef5ef5f5 0xffe7ff80ffffffff

def z938 : W := mkw 0x001c7ef7880fde00 0x047fffff8e0fff00

def z939 : W := mkw 0x007cfef7080fde00 0x0479ffff000fff00

def z940 : W := mkw 0x213c7ef7000fde84 0x0479ffff000fff00

def z941 : W := mkw 0x2003ff7bfdec10a4 0xfbffbfffffff18ff

def z942 : W := mkw 0x5203427f11e10a0a 0x0018007f01f00000

def z943 : W := mkw 0x8044bd80ec0ec030 0xc167bf80fe0fe038

def z944 : W := mkw 0x7000304cd18d18ae 0xfbd5b07cf18f18ff

def z945 : W := mkw 0x80043d80240ec010 0xc161bf80700fe038

def z946 : W := mkw 0x0900000202502541 0x3ebf68438ff8ffc7

def z947 : W := mkw 0x0003ff7bfde00000 0x006a1fbf7e700000

def z948 : W := mkw 0x292838628b5cb5c5 0x3ebf68438ff8ffc7

def z949 : W := mkw 0x59a9182e5ad5ad6b 0xc56ad83f7e77e738

def z950 : W := mkw 0x00007f7324200000 0x007a3fff0e700000

def z951 : W := mkw 0x709ffc6ed9cd9cae 0xfbd5b07cf18f18ff

def z952 : W := mkw 0x00002a5300089400 0x04797fff0008ff00

def z953 : W := mkw 0x8003fde2ef426050 0xc367bf80fe0fe0f8

def z954 : W := mkw 0x8000958066026050 0xc367bf80fe0fe0f8

def z955 : W := mkw 0xda7c0084021ffffb 0xff81c000000fffff

def z956 : W := mkw 0x0010429700034e00 0x0479ffff000fff00

def z957 : W := mkw 0x001c7ef7000fde00 0x3efdffff818fffc7

def z958 : W := mkw 0x7089306cd18d18ae 0xfbc1903c700f18ff

def z959 : W := mkw 0x80643180e60ee0f0 0xc367bf80fe0fe0f8

def z960 : W := mkw 0x092008020a50a541 0x3cba48430ff0ff07

def z961 : W := mkw 0x8a008f912e326351 0x042a4f830e70e700

def z962 : W := mkw 0x7a81021d11b10b0f 0x3c98407f01f01f07

def z963 : W := mkw 0x5a10421f10b10f0b 0x3c98407f01f01f07

def z964 : W := mkw 0x0063ff7bfde000a0 0x007e3ffffff00000

def z965 : W := mkw 0x5000021d10a1080a 0x3898007f01f01807

def z966 : W := mkw 0x805cd5a064064030 0xc140978070070038

def z967 : W := mkw 0x2003ff7bfde01004 0x38fe3ffffff01807

def z968 : W := mkw 0x001c5eb70007ce00 0x0479ffff000fff00

def z969 : W := mkw 0x0000bd00ec040020 0xc166bf80fe070038

def z970 : W := mkw 0x7081000cd18108ae 0xfbc4903cf18700ff

def z971 : W := mkw 0x292020408318b5c5 0x3ebf68438ff8ffc7

def z972 : W := mkw 0x8964bdc2ee5ef5f1 0xc77fffc3fe7ffff8

def z973 : W := mkw 0x80600180260260f0 0xc367bf80fe0fe0f8

def z974 : W := mkw 0x00043c80400ec020 0xc161bf80700fe038

def z975 : W := mkw 0xd200979d74a34a1a 0xc14097bc70070038

def z976 : W := mkw 0x8800039526136b51 0xffffffffffffffff

def z977 : W := mkw 0x001c7ef7000fde00 0x0468dfbf0007e700

def z978 : W := mkw 0x00003c00c00c00a0 0xc365bf80f00f00f8

def z979 : W := mkw 0xf3202bdfbdebde9e 0xc14097bc70070038

def z980 : W := mkw 0x7999427f11d11f0f 0x3c98407f01f01f07

def z981 : W := mkw 0x8044bd80640ec030 0xc140978070070038

def z982 : W := mkw 0xda00029d12b36b5b 0x3c98407f01f0ff07

def z983 : W := mkw 0x8064bd80ee0ee0f0 0xc3419780700fe0f8

def z984 : W := mkw 0xda03fce6cb536b5b 0xff81c000000fffff

def z985 : W := mkw 0x0064bd00ec0c80a0 0xc367bf80fe0f00f8

def z986 : W := mkw 0xda00008402136b5b 0xff95e040818fffff

def z987 : W := mkw 0x805c7ef7000fde30 0xc579ffff000fff38

def z988 : W := mkw 0x007fff7bfdec94a0 0x007e3ffffff00000

def z989 : W := mkw 0x211c7ef7014fde04 0x0479ffff000fff00

def z990 : W := mkw 0xda00010836b0215b 0xfbc7b000ffff00ff

def z991 : W := mkw 0x00144e930002c600 0x04787fff0000e700

def z992 : W := mkw 0x5008306cd08d18aa 0xfbd5b07cf18f18ff

def z993 : W := mkw 0x8b22cf932e72e751 0x042a4f830e70e700

def z994 : W := mkw 0x00003295c00f4aa0 0xc77dfffff00ffff8

def z995 : W := mkw 0x80649d806e0ee0f0 0xc3639f807e0fe0f8

def z996 : W := mkw 0x001f7ef7014fde00 0x0479ffff000fff00

def z997 : W := mkw 0x297cfc62cb5cb5e5 0x3ebf68438ff8ffc7

def z998 : W := mkw 0x0003ff7bfde00000 0x003a0fff0ff00000

def z999 : W := mkw 0xda64bc84ca1febfb 0xff81c000000fffff

def z1000 : W := mkw 0x8044958066066070 0xc1629f807e07e038

def z1001 : W := mkw 0x5089002c1081080a 0xfbd5b07cf18f18ff

def z1002 : W := mkw 0xda00010c36b1295b 0xfb878000ffff18ff

def z1003 : W := mkw 0x7189306ed1cd1cae 0xfbd5b07cf18f18ff

def z1004 : W := mkw 0x7b20021d12b9bfcf 0x3e99407f01f8ffc7

def z1005 : W := mkw 0x20013068d18c10a4 0xfbd5b07cf18f18ff

def z1006 : W := mkw 0x0067ff7bfde08000 0x007e3ffffff00000

def z1007 : W := mkw 0x2960a842cb58b5e5 0x3ebf68438ff8ffc7

def z1008 : W := mkw 0x0003ff7bfde40020 0xc17ebffffff70038

def z1009 : W := mkw 0x7089386ed18d18ae 0xfbfdb87ff18f18ff

def z1010 : W := mkw 0xfa0020c4831b7bdf 0xff95e040818fffff

def z1011 : W := mkw 0x0001133974a00000 0x007e3ffffff00000

def z1012 : W := mkw 0xa9200180261af5d5 0xffe7ff80fe0fffff

def z1013 : W := mkw 0x7089386cd18d98ae 0xfbf5b87cf18ff8ff

def z1014 : W := mkw 0x009d7ef7400fde20 0x0479ffff000fff00

def z1015 : W := mkw 0x0003cf7b3de00000 0x007e3ffffff00000

def z1016 : W := mkw 0x001d7ef7c10fde00 0x0479ffff000fff00

def z1017 : W := mkw 0x29a928628b58b5c5 0x3ebf68438ff8ffc7

def z1018 : W := mkw 0xa164bdc2ed4ed4b4 0xc140978070070038

def z1019 : W := mkw 0x001c0295000fde00 0x0441d7bc000fff00

def z1020 : W := mkw 0x80648d80ee0ee0f0 0xc3278f80fe0fe0f8

def z1021 : W := mkw 0xa0e5bd80ef0ee0f4 0xc367bf80fe0fe0f8

def z1022 : W := mkw 0x000c3ef5000fda00 0x0479ffff000fff00

def z1023 : W := mkw 0x001c7ef700074a00 0x0479ffff000fff00

def z1024 : W := mkw 0xa964bd80ee1ef5f5 0xffffffc3ffffffff

def z1025 : W := mkw 0x00007e7300000000 0x007e3fff8ff00000

def z1026 : W := mkw 0x2964bc42cb5cb5e5 0xfffff843ffffffff

def z1027 : W := mkw 0x5000204c1089180a 0xfbd5b07cf18f18ff

def z1028 : W := mkw 0x5089102c5085082a 0xfbc1903c700f18ff

def z1029 : W := mkw 0x5003fc6ed9c1080a 0xfbd5b07cf18f18ff

def z1030 : W := mkw 0x0002ff1bfce00000 0x007e3ffffff00000

def z1031 : W := mkw 0x7089306cd18d18ae 0xfffdf87ff18fffff

def z1032 : W := mkw 0x293ffc62cb5cb5c5 0x3ebf68438ff8ffc7

def z1033 : W := mkw 0x5000200c9089088a 0xfbd5b07cf18f18ff

def z1034 : W := mkw 0x5000000c1081080a 0xfffdf87ff18fffff

def z1035 : W := mkw 0x8a74cf932e32e751 0x042a4f830e70e700

def z1036 : W := mkw 0x0002df332c600000 0x006a1fbf0e700000

def z1037 : W := mkw 0x0003df3bfde00000 0x006e1fbffff00000

def z1038 : W := mkw 0xd200039d34a34a1a 0xc345b7bcf00f00f8

def z1039 : W := mkw 0x0000573934a00000 0x007e3ffffff00000

def z1040 : W := mkw 0x080028000218a141 0x3ebf68438ff8ffc7

def z1041 : W := mkw 0x0003ff7bfde01400 0x047e7ffffff01f00

def z1042 : W := mkw 0xfba10108fff021ff 0xfb860000fff000ff

def z1043 : W := mkw 0x2923a842cb58b5c5 0x3ebf68438ff8ffc7

def z1044 : W := mkw 0xda00008402136b5b 0xc500c0000007e738

def z1045 : W := mkw 0x8047fde2ed464030 0xc140978070070038

def z1046 : W := mkw 0x70996a7f91899e8e 0x3ebd687f8188ffc7

def z1047 : W := mkw 0x0003ff7bfde000a0 0xc37e3ffffff000f8

def z1048 : W := mkw 0x082028428b58a1c1 0x3ebf68438ff8ffc7

def z1049 : W := mkw 0x8064bd80ec0ec0b0 0xc345b780f00f00f8

def z1050 : W := mkw 0x8044b580e4064030 0xc144b780f0070038

def z1051 : W := mkw 0xda1c7ce6021fff5b 0xff81c000000fffff

def z1052 : W := mkw 0x00000b1b3ce00000 0x007e3ffffff00000

def z1053 : W := mkw 0x8a14479126326351 0x042a4f830e70e700

def z1054 : W := mkw 0x29200084021bffc5 0x3e81c000000fffc7

def z1055 : W := mkw 0x0000029500034a00 0x3efdffff818fffc7

def z1056 : W := mkw 0x708b427d11a1180e 0x3890007c01801807

def z1057 : W := mkw 0x2000284289489484 0x3ebf68438ff8ffc7

def z1058 : W := mkw 0x708d3c6cd18d98ae 0xfbd5b07cf18f18ff

def z1059 : W := mkw 0x21bd7c62c94c94a4 0x0000000000000000

def z1060 : W := mkw 0x8a1403912632e751 0x042a4f830e70e700

def z1061 : W := mkw 0x2123ff7bfde00084 0x007e3ffffff00000

def z1062 : W := mkw 0x8044018026066070 0xc367bf80fe0fe0f8

def z1063 : W := mkw 0x8064bd80ee0ee0f0 0xc77fffc3fe0ffff8

def z1064 : W := mkw 0x7b03427f11f11f0f 0x3c98407f01f01f07

def z1065 : W := mkw 0xd21c7ef7000fde1a 0xc579ffff000fff38

def z1066 : W := mkw 0x5203423d10a10a0a 0x0000003c00000000

def z1067 : W := mkw 0xd203ff7bfde0001a 0xc17e3ffffff00038

def z1068 : W := mkw 0xda00010836b0215b 0x388200000ff00007

def z1069 : W := mkw 0x0000031934a00000 0x004617bcfff00000

def z1070 : W := mkw 0x709d7e7fd18d9eae 0x3c98407f01801f07

def z1071 : W := mkw 0x7a88021d10b11b0f 0x3c98407f01f01f07

def z1072 : W := mkw 0x00186af7000bde00 0x0479ffff000fff00

def z1073 : W := mkw 0x8a040f912632e351 0x042a4f830e70e700

def z1074 : W := mkw 0x00043ed7000fde00 0x0479ffff000fff00

def z1075 : W := mkw 0xa064bd80ef0ee0f4 0xfbe7bf80ff8fe0ff

def z1076 : W := mkw 0x7a00025d11b11b0f 0x3c98407f01f01f07

def z1077 : W := mkw 0x8064bde0ee0ee0f0 0xc377bffcfe0fe0f8

def z1078 : W := mkw 0xfb2028c68b5bffdf 0xff81c000000fffff

def z1079 : W := mkw 0x80648180ee0ee0f0 0xc367bf80fe0fe0f8

def z1080 : W := mkw 0x208bfd62ed4c10a4 0xc367bf80fe0f00f8

def z1081 : W := mkw 0x00004f1b34a00000 0x007e3ffffff00000

def z1082 : W := mkw 0x0014469500034a00 0x0479ffff000fff00

def z1083 : W := mkw 0xd244039d34a74a3a 0xc14097bc70070038

def z1084 : W := mkw 0x8043ff7bfde00030 0xc17e3ffffff00038

def z1085 : W := mkw 0x213fff7bfdec9484 0x007e3ffffff00000

def z1086 : W := mkw 0xa96028428b58b5f5 0xffbf68438ff8ffff

def z1087 : W := mkw 0x8044bdc2640ed430 0xc579ffc3700fff38

def z1088 : W := mkw 0xda1c008402176b5b 0xff81c000000fffff

def z1089 : W := mkw 0x8b344f932e72e751 0x042a4f830e70e700

def z1090 : W := mkw 0x80002180a60a60d0 0xc367bf80fe0fe0f8

def z1091 : W := mkw 0x00003e9500034a00 0x0479ffff000fff00

def z1092 : W := mkw 0x80643c80c20ee0f0 0xc365bf80f00fe0f8

def z1093 : W := mkw 0x00037e7b99e00000 0x007e3fff8ff00000

def z1094 : W := mkw 0x8040818064024030 0xc140978070070038

def z1095 : W := mkw 0x509c7ef7000fde2a 0xc579ffff000fff38

def z1096 : W := mkw 0x80649580660660f0 0xc3409780700700f8

def z1097 : W := mkw 0x0003ff7bfde81000 0x007f3ffffff81800

def z1098 : W := mkw 0x8a00018026326151 0xc367bf80fe7fe0f8

def z1099 : W := mkw 0xfa9c0084021fffff 0xff81c000000fffff

def z1100 : W := mkw 0x5a03fe7fd9f10b0b 0x3c98407f01f01f07

def z1101 : W := mkw 0x7089306c508d18ae 0xfbd1b07c700f18ff

def z1102 : W := mkw 0x8064bdc2ee0ee0f0 0xc37fbfc3fe0fe0f8

def z1103 : W := mkw 0x001bff7bfde01400 0x007e3ffffff00000

def z1104 : W := mkw 0x8000118064064030 0xc140978070070038

def z1105 : W := mkw 0x7b00021d11f10b0f 0x3c98407f01f01f07

def z1106 : W := mkw 0x80449d806406c030 0xc1609f807007e038

def z1107 : W := mkw 0xa94495c265565535 0xfdd8d7c371f71f3f

def z1108 : W := mkw 0x5003ff7bfde0000a 0xfbfe3ffffff000ff

def z1109 : W := mkw 0x208bff7bfdec10a4 0xc37fbfffffff00f8

def z1110 : W := mkw 0x8000018026026050 0xc3419780700fe0f8

def z1111 : W := mkw 0xa920bdc2ef5af5d5 0xffffffc3ffffffff

def z1112 : W := mkw 0x0003ff7b74a00000 0x007e3ffffff00000

def z1113 : W := mkw 0x0002ff7b3ce00000 0x007e3ffffff00000

def z1114 : W := mkw 0xfa81010837b0215f 0xfb860000fff000ff

def z1115 : W := mkw 0x292038628b58b5c5 0x3eff787f8ff8ffc7

def z1116 : W := mkw 0xa167fde2ef4ef4f4 0xc367bf80fe0fe0f8

def z1117 : W := mkw 0x092028428b50a541 0x3ebf68438ff8ffc7

def z1118 : W := mkw 0x8b648f932e72e751 0x042a4f830e70e700

def z1119 : W := mkw 0xd200039d34a34a1a 0x000007bc00000000

def z1120 : W := mkw 0x001fff7bfdec9400 0x047f7ffffff8ff00

def z1121 : W := mkw 0x5a00021d10b10b0b 0x3cb9687f01f8ff07

def z1122 : W := mkw 0x0003bd68fde00000 0x00763ffcfff00000

def z1123 : W := mkw 0x805cfde2640ed430 0xc140978070070038

def z1124 : W := mkw 0x292028428b58b5c5 0xfffff843ffffffff

def z1125 : W := mkw 0x7089106c5185182e 0xfbd5b07cf18f18ff

def z1126 : W := mkw 0x807ffde2ef4ef4f0 0xc367bf80fe0fe0f8

def z1127 : W := mkw 0x0800204002183141 0x3ebf68438ff8ffc7

def z1128 : W := mkw 0xa0ecbd80ee0ef0f4 0xc367bf80fe0fe0f8

def z1129 : W := mkw 0xda00010836b0215b 0xfb972040fff818ff

def z1130 : W := mkw 0x28893060c31c31e5 0x3ebf68438ff8ffc7

def z1131 : W := mkw 0x8a66cf932e72e351 0x042a4f830e70e700

def z1132 : W := mkw 0x7089102cd18508ae 0xfbd5b07cf18f18ff

def z1133 : W := mkw 0xa064bdc0ef0ef0f4 0xc367bf80fe0fe0f8

def z1134 : W := mkw 0x208932f5c10f5aa4 0x0479ffff000fff00

def z1135 : W := mkw 0x0003ff7bfde00000 0x3aff3ffffff818c7

def z1136 : W := mkw 0x8044bd80ec064030 0xc140978070070038

def z1137 : W := mkw 0x001c7ef7014fde00 0x0479ffff01ffff00

def z1138 : W := mkw 0x8a00039126326351 0x043b6fc30e78ff00

def z1139 : W := mkw 0xa0cdb5e0e50e50b4 0xc140978070070038

def z1140 : W := mkw 0x7089206c9189188e 0xfbd5b07cf18f18ff

def z1141 : W := mkw 0x7000000c1089188e 0xfbd5b07cf18f18ff

def z1142 : W := mkw 0x0003cf3b3ce00000 0x002a0fbf0e700000

def z1143 : W := mkw 0x00040e950003ca00 0x0479ffff000fff00

def z1144 : W := mkw 0x8064bd806e0ee070 0xc163bf807e0fe038

def z1145 : W := mkw 0x70880295000f5aae 0xfff9ffff000fffff

def z1146 : W := mkw 0x708b706ed1cd18ae 0xfbd5b07cf18f18ff

def z1147 : W := mkw 0x00008f193ca00000 0x007e3ffffff00000

def z1148 : W := mkw 0xfb20008402136bdf 0xff81c000000fffff

def z1149 : W := mkw 0x0003ff7bfde00000 0x047f7ffffff8ff00

def z1150 : W := mkw 0xda000084021bff5b 0xff81c000000fffff

def z1151 : W := mkw 0x5200021d10a10a0a 0x0018007f01f00000

def z1152 : W := mkw 0x001fff7bfde40000 0x007e3ffffff00000

def z1153 : W := mkw 0x29edbc62cb5cb5e5 0x3ebf68438ff8ffc7

def z1154 : W := mkw 0x8964bdc2ef5ee5f1 0xc77fffc3ffffe7f8

def z1155 : W := mkw 0x00013b7bfde00000 0x007e3ffffff00000

def z1156 : W := mkw 0x708bf46cd18d18ae 0xfbd5b07cf18f18ff

def z1157 : W := mkw 0xa967fde2ef5ef5f5 0xffffffc3ffffffff

def z1158 : W := mkw 0x501c7ef7000fde0a 0xfff9ffff000fffff

def z1159 : W := mkw 0xfa000084021b7bdf 0xff81c000000fffff

def z1160 : W := mkw 0xa164bd80ef4ee0f4 0xc367bf80fe0fe0f8

def z1161 : W := mkw 0x209d7ef7010fde04 0x0479ffff000fff00

def z1162 : W := mkw 0x71a9306cd18d9cae 0xfbd5b07cf18f18ff

def z1163 : W := mkw 0xd28bd7bd74a74a3a 0xc14097bc70070038

def z1164 : W := mkw 0x0023ff7bfde88080 0x007e3ffffff00000

def z1165 : W := mkw 0x2167fc62c94c94a4 0x0000000000000000

def z1166 : W := mkw 0xd247d7bd74a74a3a 0xc14097bc70070038

def z1167 : W := mkw 0x0000021100000000 0x007e3fff8ff00000

def z1168 : W := mkw 0x001c7ef7000fde00 0x0441d7bc000fff00

def z1169 : W := mkw 0x092000000a502141 0x3ebf68438ff8ffc7

def z1170 : W := mkw 0x28000000021831c5 0x3ebf68438ff8ffc7

def z1171 : W := mkw 0x80649580ec0640b0 0xc140978070070038

def z1172 : W := mkw 0xda200108beb021db 0xfb860000fff000ff

def z1173 : W := mkw 0x8000018024024010 0xc345b780f00f00f8

def z1174 : W := mkw 0x8864bd80ee1ee1f1 0xffe7ff80fe0fffff

def z1175 : W := mkw 0x00080295000f5a00 0x0479ffff000fff00

def z1176 : W := mkw 0x5a89023d10b10b0b 0x3c98407f01f01f07

def z1177 : W := mkw 0x8064bd80ee0ee0f0 0xc3469780fe0700f8

def z1178 : W := mkw 0x21bd7ef7c94fdea4 0x0479ffff000fff00

def z1179 : W := mkw 0xda81010876b0217b 0xfb860000fff000ff

def z1180 : W := mkw 0x5a00021d10b10b0b 0x3cbe687f8ff01f07

def z1181 : W := mkw 0x001c56f7000fde00 0x0459d7ff000fff00

def z1182 : W := mkw 0x8000018026026050 0xc77fffc3fe0ffff8

def z1183 : W := mkw 0xda00010836b0215b 0xc10200007e700038

def z1184 : W := mkw 0x5003427f11e1080a 0x3898007f01f01807

def z1185 : W := mkw 0x0002431b34e00000 0x007e3ffffff00000

def z1186 : W := mkw 0x00017f7bf5a00000 0x007e3ffffff00000

def z1187 : W := mkw 0x082008000a10a141 0x3ebf68438ff8ffc7

def z1188 : W := mkw 0xd200339df4af4aba 0xc345b7bcf00f00f8

def z1189 : W := mkw 0xd20113bd74a34a1a 0xc14097bc70070038

def z1190 : W := mkw 0x708acf172c6d18ae 0xfbab8f830e7f18ff

def z1191 : W := mkw 0x00007f7bbde00000 0x007e3ffffff00000

def z1192 : W := mkw 0xda003108f6bc21fb 0xfbc7b000ffff00ff

def z1193 : W := mkw 0x80649d806e06e070 0xc367bf80fe0fe0f8

def z1194 : W := mkw 0x708bff7bfdec10ae 0xfbfe3ffffff000ff

def z1195 : W := mkw 0xda00018c36b36b5b 0xfb868000fff700ff

def z1196 : W := mkw 0x5800029d12936b4b 0xffffffffffffffff

def z1197 : W := mkw 0x80003d8026026050 0xc367bf80fe0fe0f8

def z1198 : W := mkw 0x001c56f700075e00 0x0479ffff000fff00

def z1199 : W := mkw 0x7a8b427f11f11b0f 0x3c98407f01f01f07

def z1200 : W := mkw 0x70fdfc6ed98d9cae 0xfbd5b07cf18f18ff

def z1201 : W := mkw 0x29213862cb58b5c5 0x3ebf68438ff8ffc7

def z1202 : W := mkw 0x5a00021d10b10b0b 0x3e9d607f81f81fc7

def z1203 : W := mkw 0x80cd95a064064030 0xc140978070070038

def z1204 : W := mkw 0x209ffc62c94c94a4 0x0000000000000000

def z1205 : W := mkw 0xda6400840213eb5b 0xff81c000000fffff

def z1206 : W := mkw 0x8064bd80ee0ee0f0 0xfbf7bfc0ff8ff8ff

def z1207 : W := mkw 0x8064bdc2ef4ef4f0 0xc77fffc3fffffff8

def z1208 : W := mkw 0x213c7e73894c9484 0x007e3fff8ff00000

def z1209 : W := mkw 0x5008006c1081180a 0xfbd5b07cf18f18ff

def z1210 : W := mkw 0x001ffef7c94fde00 0x047fffff8fffff00

def z1211 : W := mkw 0xfa88010c36bd39ff 0xfb878000ffff18ff

def z1212 : W := mkw 0x0003d7397ce00000 0x004217bc7e700000

def z1213 : W := mkw 0x001c7ef7084fde00 0x047bffff0e7fff00

def z1214 : W := mkw 0x8966cf932e72e551 0x042a4f830e70e700

def z1215 : W := mkw 0x8020bd80ee0ae0d0 0xc367bf80fe0fe0f8

def z1216 : W := mkw 0x00003100e40c00a0 0xc367bf80fe0f00f8

def z1217 : W := mkw 0xa96429c2af5ef5f5 0xffffffc3ffffffff

def z1218 : W := mkw 0x001c7ef7400fde20 0xc579ffff700fff38

def z1219 : W := mkw 0x0004148040064020 0xc140978070070038

def z1220 : W := mkw 0x8a200b912e32e351 0x042a4f830e70e700

def z1221 : W := mkw 0x5000039d34a34a0a 0xffffffffffffffff

def z1222 : W := mkw 0x7089386ed9cd18ae 0xfbd5b07cf18f18ff

def z1223 : W := mkw 0xa9200180af5261d5 0xfbe7bf80ffffe0ff

def z1224 : W := mkw 0xd21843bd34a34a1a 0xc14097bc70070038

def z1225 : W := mkw 0x0003ef7bbde00000 0x003e2fff8ff00000

def z1226 : W := mkw 0xda64bd08febca1fb 0xfb860000fff000ff

def z1227 : W := mkw 0x0003ff39fca00000 0x007e3ffffff00000

def z1228 : W := mkw 0x0003ff7bfde00000 0xc37fbfffffff00f8

def z1229 : W := mkw 0x0018029500035e00 0x0479ffff000fff00

def z1230 : W := mkw 0x8044018024064030 0xc140978070070038

def z1231 : W := mkw 0x70ed306cd18d98ae 0xfbd5b07cf18f18ff

def z1232 : W := mkw 0x8060bd00ee0c20f0 0xc367bf80fe0f00f8

def z1233 : W := mkw 0x080000008b502141 0x3ebf68438ff8ffc7

def z1234 : W := mkw 0x0000029100024200 0x04787fff0000e700

def z1235 : W := mkw 0x0800008402136b41 0x3e81c000000fffc7

def z1236 : W := mkw 0x092028028a58a5c1 0x3ebf68438ff8ffc7

def z1237 : W := mkw 0x8044958066066070 0xc3419780700fe0f8

def z1238 : W := mkw 0x20043cc2c10ed4a4 0xfffdffc3f18fffff

def z1239 : W := mkw 0x292028008b58a1c5 0x3ebf68438ff8ffc7

def z1240 : W := mkw 0x209d7ef7c10fdea4 0xc77dfffff00ffff8

def z1241 : W := mkw 0x0000031934a00000 0x006a1fbf7e700000

def z1242 : W := mkw 0x7289027d11a11a0e 0x3890007c01801807

def z1243 : W := mkw 0x001c7eb5000fca00 0x0479ffff000fff00

def z1244 : W := mkw 0x001c2ad7000fde00 0x0479ffff000fff00

def z1245 : W := mkw 0x8a00039126326351 0x000207800e700000

def z1246 : W := mkw 0xa12029c2af4af4d4 0xc367bf80fe0fe0f8

def z1247 : W := mkw 0xa0effde2ef4ef0f4 0xc367bf80fe0fe0f8

def z1248 : W := mkw 0x001c28c6894fde00 0x043fe8438fffff00

def z1249 : W := mkw 0x708b6a7f99e9188e 0x3abf287f8ff818c7

def z1250 : W := mkw 0x29200108bff021c5 0x3a860000fff000c7

def z1251 : W := mkw 0x8064bd82ee4ee0f0 0xc36fbf83fe7fe0f8

def z1252 : W := mkw 0x001c6ef7000bde00 0x04396fff0008ff00

def z1253 : W := mkw 0x80649580ee0ee0f0 0xc3479780fe0fe0f8

def z1254 : W := mkw 0x8064bdc0ee0ef0f0 0xc377bfc0fe0ff8f8

def z1255 : W := mkw 0x0003831974a00000 0x007e3ffffff00000

def z1256 : W := mkw 0xd29d57bd74a74a3a 0xc14097bc70070038

def z1257 : W := mkw 0x081c0084021fff41 0x3e81c000000fffc7

def z1258 : W := mkw 0x000283193ce00000 0x007e3ffffff00000

def z1259 : W := mkw 0x8800018026126151 0xc76fff83fe7fe7f8

def z1260 : W := mkw 0x0001bf79fda00000 0x007e3ffffff00000

def z1261 : W := mkw 0x080000000218b541 0x3ebf68438ff8ffc7

def z1262 : W := mkw 0x79bc0084021fffef 0xff81c000000fffff

def z1263 : W := mkw 0x7099427d11811a0e 0x3890007c01801807

def z1264 : W := mkw 0x000056b500034a00 0x0479ffff000fff00

def z1265 : W := mkw 0x00040295000fca00 0x0479ffff000fff00

def z1266 : W := mkw 0x5099427f10811e0a 0x0418407f00001f00

def z1267 : W := mkw 0x5099423d10810a0a 0x0000003c00000000

def z1268 : W := mkw 0x7000004c1181180e 0xfbd5b07cf18f18ff

def z1269 : W := mkw 0x8064bd80ec0ec0b0 0xc161bf80700fe038

def z1270 : W := mkw 0xda0028c6021bff5b 0xffb9e843000fffff

def z1271 : W := mkw 0xda00010836b0215b 0xfb800000700000ff

def z1272 : W := mkw 0xda0281083ef0215b 0xfb860000fff000ff

def z1273 : W := mkw 0x7000000c9181088e 0xfbd5b07cf18f18ff

def z1274 : W := mkw 0x5a00021d12b12b4b 0x3e9e407f8ff01fc7

def z1275 : W := mkw 0x798b427f11f11d0f 0x3c98407f01f01f07

def z1276 : W := mkw 0x5a08027d10b11b0b 0x3c98407f01f01f07

def z1277 : W := mkw 0x29243c428b5cb5c5 0x3ebf68438ff8ffc7

def z1278 : W := mkw 0x8000018026026050 0xc37fbfc3ffffe0f8

def z1279 : W := mkw 0x8a002bd3263af751 0x043b6fc30e78ff00

def z1280 : W := mkw 0x0000031934a00000 0x003a0fff0ff00000

def z1281 : W := mkw 0x8067fde2ef4ee0f0 0xc37fbfc3ffffe0f8

def z1282 : W := mkw 0x0002c71934a00000 0x007e3ffffff00000

def z1283 : W := mkw 0xd21c039d34a74a1a 0xc14097bc70070038

def z1284 : W := mkw 0x7a00225d91b91b8f 0x3e9d607f81f81fc7

def z1285 : W := mkw 0x892009822e52e551 0xc76fff83fe7fe7f8

def z1286 : W := mkw 0x001c7ef7000fde00 0x04384fff0000ff00

def z1287 : W := mkw 0x0000029500034a00 0x0441d7bc000fff00

def z1288 : W := mkw 0x0003d77b75e00000 0x007e3ffffff00000

def z1289 : W := mkw 0x7089000cd18d18ae 0xfbd5b07cf18f18ff

def z1290 : W := mkw 0x801c7de2260ef450 0xc367bf80fe0fe0f8

def z1291 : W := mkw 0x0003737bf5e00000 0x007e3ffffff00000

def z1292 : W := mkw 0x8066bd80ee6ee0f0 0xc367bf80fe7fe0f8

def z1293 : W := mkw 0x0007ff7bfdec8000 0x007e3ffffff00000

def z1294 : W := mkw 0x80608180ee0260f0 0xc3469780fe0700f8

def z1295 : W := mkw 0x080028008a102141 0x3ebf68438ff8ffc7

def z1296 : W := mkw 0x8800018026126151 0xffe7ff80fe0fffff

def z1297 : W := mkw 0x80649d80ee06e0f0 0xc3669f80fe07e0f8

def z1298 : W := mkw 0xa17cfde2ef4ef4f4 0xc367bf80fe0fe0f8

def z1299 : W := mkw 0x8000018026026050 0xc3469780fe0700f8

def z1300 : W := mkw 0x8004bd80ee0ee050 0xc367bf80fe0fe0f8

def z1301 : W := mkw 0x8047d5a064064030 0xc140978070070038

def z1302 : W := mkw 0x7083ff7bfde810ae 0xfbff3ffffff818ff

def z1303 : W := mkw 0x0123ff7bfde08400 0x007e3ffffff00000

def z1304 : W := mkw 0x8a038108fff02151 0x00060000fff00000

def z1305 : W := mkw 0x007cfef7c80fdea0 0xc77dfffff00ffff8

def z1306 : W := mkw 0x8a10439326326751 0x042a4f830e70e700

def z1307 : W := mkw 0x8a64bf91ee3ee3f1 0x042a4f830e70e700

def z1308 : W := mkw 0xda080084021f7b5b 0xff81c000000fffff

def z1309 : W := mkw 0x7088000c108d18ae 0xfbc1903c700f18ff

def z1310 : W := mkw 0xd21c7fff34afde1a 0xc14097bc70070038

def z1311 : W := mkw 0x080008020a502141 0x3ebf68438ff8ffc7

def z1312 : W := mkw 0x80008d802e026050 0xc367bf80fe0fe0f8

def z1313 : W := mkw 0x00002a5389400000 0x007e3fff8ff00000

def z1314 : W := mkw 0xda040084021feb5b 0xff81c000000fffff

def z1315 : W := mkw 0x807cfde2ee0ef4f0 0xc77fffc3fe0ffff8

def z1316 : W := mkw 0x80642980ae0ee0f0 0xc367bf80fe0fe0f8

def z1317 : W := mkw 0x292020408b5831c5 0x3ebf68438ff8ffc7

def z1318 : W := mkw 0x003c7ef7880fde80 0x0479ffff000fff00

def z1319 : W := mkw 0x00087ef7000f5a00 0x0479ffff000fff00

def z1320 : W := mkw 0x001f818cfdefde00 0x0407c000ffffff00

def z1321 : W := mkw 0x0000031124200000 0x007a3fff0e700000

def z1322 : W := mkw 0x00010319f5a00000 0x007e3ffffff00000

def z1323 : W := mkw 0x0003ff7b3de00000 0x007a3fff0ff00000

def z1324 : W := mkw 0x00000319bde00000 0x007e3ffffff00000

def z1325 : W := mkw 0x082028428a18b5c1 0x3ebf68438ff8ffc7

def z1326 : W := mkw 0xda008108feb0215b 0xfb860000fff000ff

def z1327 : W := mkw 0x293c7ce68b5fffc5 0x3e81c000000fffc7

def z1328 : W := mkw 0xda000108f6b021fb 0xfb860000fff000ff

def z1329 : W := mkw 0x8a002bd3af726351 0x043e6fc38ff0e700

def z1330 : W := mkw 0x0800284202102141 0x3ebf68438ff8ffc7

def z1331 : W := mkw 0xd202c79d34a34a1a 0xc14097bc70070038

def z1332 : W := mkw 0x8044bd80660ee070 0xc367bf80fe0fe0f8

def z1333 : W := mkw 0x282028408b18b1c5 0x3ebf68438ff8ffc7

def z1334 : W := mkw 0xa964bd80ef5ee1f5 0xffffffc3ffffffff

def z1335 : W := mkw 0x21abfc62c94c94a4 0x0000000000000000

def z1336 : W := mkw 0xd25cd7bd74a74a3a 0xc14097bc70070038

def z1337 : W := mkw 0x7b386a7f9bf9bfcf 0x3ebf687f8ff8ffc7

def z1338 : W := mkw 0x001cfef7c80fde00 0x0479ffff000fff00

def z1339 : W := mkw 0x5218427f10a11e0a 0x0418407f00001f00

def z1340 : W := mkw 0x7089006c118d18ae 0xfbd5b07cf18f18ff

def z1341 : W := mkw 0x5000021d10810a0a 0x3c98407f01801f07

def z1342 : W := mkw 0x8000958064024010 0xc140978070070038

def z1343 : W := mkw 0x0004169500074a00 0x0479ffff000fff00

def z1344 : W := mkw 0x8964bd80ee5ee1f1 0xc367bf80fe7fe0f8

def z1345 : W := mkw 0x21202ad7894bde84 0x0479ffff000fff00

def z1346 : W := mkw 0x708bfc6ed9cd18ae 0xfbffb87fffff18ff

def z1347 : W := mkw 0x001c7e73000c9400 0x04797fff0008ff00

def z1348 : W := mkw 0xda00008402136b5b 0xffb9e843000fffff

def z1349 : W := mkw 0x0000b500e40c00a0 0xc345b780f00f00f8

def z1350 : W := mkw 0x0003b379fde00000 0x007e3ffffff00000

def z1351 : W := mkw 0x5088000c1085082a 0xfbd5b07cf18f18ff

def z1352 : W := mkw 0x8044b580e40e40b0 0xc140978070070038

def z1353 : W := mkw 0xda03010837f0215b 0xfb860000fff000ff

def z1354 : W := mkw 0xfb00010837f0215f 0xfb860000fff000ff

def z1355 : W := mkw 0x8044858024024010 0xc140978070070038

def z1356 : W := mkw 0x8a44879126326351 0x042a4f830e70e700

def z1357 : W := mkw 0x5000000c1081080a 0xfbffb87fffff18ff

def z1358 : W := mkw 0x7a89327dd1bd1baf 0x3c98407f01f01f07

def z1359 : W := mkw 0x00187ef700035e00 0x0479ffff000fff00

def z1360 : W := mkw 0x8a00008402136b51 0x0401c000000fff00

def z1361 : W := mkw 0x001c7ef7000fde00 0x047fffff8fffff00

def z1362 : W := mkw 0x29243cc2cb5ef5e5 0xffffffc3ffffffff

def z1363 : W := mkw 0x5218423d10a10a0a 0x0000003c00000000

def z1364 : W := mkw 0x2123ff7bfde89484 0x047f7ffffff8ff00

def z1365 : W := mkw 0x5200021d10a10a0a 0x3890007c01801807

def z1366 : W := mkw 0x79ab6a7f9bf9bdcf 0x3ebf687f8ff8ffc7

def z1367 : W := mkw 0xa964bdc2ef5ee1f5 0xfbffbfc3ffffe0ff

def z1368 : W := mkw 0xd281039d74a34a3a 0xc14097bc70070038

def z1369 : W := mkw 0x0003ff3bfce00000 0x006e3fbffe700000

def z1370 : W := mkw 0x71abfc6ed9cd9cae 0xfbd5b07cf18f18ff

def z1371 : W := mkw 0x296428428b5cb5e5 0x3ebf68438ff8ffc7

def z1372 : W := mkw 0x213c7ef7894fde84 0x3efdffff818fffc7

def z1373 : W := mkw 0x0003f779f5a00000 0x007e3ffffff00000

def z1374 : W := mkw 0x8800bdc2ef526151 0xffffffc3ffffffff

def z1375 : W := mkw 0x00007e7300000000 0x04797fff0008ff00

def z1376 : W := mkw 0x8864bdc2ee1ef5f1 0xffffffc3ffffffff

def z1377 : W := mkw 0x292028428b50b545 0x3cbe68438ff0ff07

def z1378 : W := mkw 0x8800018026126151 0xfbe7bf80ffffe0ff

def z1379 : W := mkw 0x00147e97000fce00 0x0479ffff000fff00

def z1380 : W := mkw 0x8a64bd80ee3ee1f1 0xc367bf80fe7fe0f8

def z1381 : W := mkw 0x8a02439326726351 0x042a4f830e70e700

def z1382 : W := mkw 0x70e9b06cd98d18ae 0xfbd5b07cf18f18ff

def z1383 : W := mkw 0x501c7c6e108d9c0a 0xfbd5b07cf18f18ff

def z1384 : W := mkw 0xfb238108fff021df 0xfb860000fff000ff

def z1385 : W := mkw 0x0003ab5bfde00000 0x007e3ffffff00000

def z1386 : W := mkw 0x7083ff7bfdec00ae 0xfbffbfffffff00ff

def z1387 : W := mkw 0x09238108fff02141 0x00060000fff00000

def z1388 : W := mkw 0xab202bd3af7af7d5 0x042a4f830e70e700

def z1389 : W := mkw 0x209c7ef7000fdea4 0x0479ffff000fff00

def z1390 : W := mkw 0x5a002a5f99f10b0b 0x3cbe687f8ff01f07

def z1391 : W := mkw 0xda18008402137f5b 0xff81c000000fffff

def z1392 : W := mkw 0x00144e970003ce00 0x04384fff0000ff00

def z1393 : W := mkw 0x0020bd00ee0ca0e0 0xc367bf80fe0fe0f8

def z1394 : W := mkw 0x082000000218a1c1 0x3ebf68438ff8ffc7

def z1395 : W := mkw 0x013c7ef7084fde00 0x0479ffff000fff00

def z1396 : W := mkw 0x0001037935a00000 0x007e3ffffff00000

def z1397 : W := mkw 0x8a00039126326351 0x040047800000e700

def z1398 : W := mkw 0x709c7ef7000fde0e 0x3cf9ffff000fff07

def z1399 : W := mkw 0x00243c80ca0ee0e0 0xc367bf80fe0fe0f8

def z1400 : W := mkw 0x80008180ee026050 0xc367bf80fe0fe0f8

def z1401 : W := mkw 0x8074bd80ee0ee6f0 0xc767ff80fe0fe7f8

def z1402 : W := mkw 0x217cfc62c94c94a4 0x0000000000000000

def z1403 : W := mkw 0x292008420b58b5c5 0x3ebb48430ff8ffc7

def z1404 : W := mkw 0x80648d80ee02e0f0 0xc367bf80fe0fe0f8

def z1405 : W := mkw 0x29207e730218b5c5 0x3ef97fff0008ffc7

def z1406 : W := mkw 0x79a38108fff021ef 0xfb860000fff000ff

def z1407 : W := mkw 0xda010108f7b0215b 0xfb860000fff000ff

def z1408 : W := mkw 0x80040d802602e050 0xc367bf80fe0fe0f8

def z1409 : W := mkw 0x7081306cd18108ae 0xfbd5b07cf18f18ff

def z1410 : W := mkw 0x0000ff73ed400000 0x007e3ffffff00000

def z1411 : W := mkw 0x00003319f4a00000 0x007e3ffffff00000

def z1412 : W := mkw 0xd214479d34a34a1a 0xc14097bc70070038

def z1413 : W := mkw 0x5a202a1d9ab9abcb 0x3ebf687f8ff8ffc7

def z1414 : W := mkw 0xa064bdc2ef4ef0f4 0xfbffbfc3fffff8ff

def z1415 : W := mkw 0xfa002148b7b831df 0xfb972040fff818ff

def z1416 : W := mkw 0x80649580640ec0b0 0xc140978070070038

def z1417 : W := mkw 0x0003ff7bfdec0000 0x007fbfffffff0000

def z1418 : W := mkw 0x00043480c00e40a0 0xc345b780f00f00f8

def z1419 : W := mkw 0x0002ef5bbde00000 0x007e3ffffff00000

def z1420 : W := mkw 0x80640180260ee0f0 0xc3419780700fe0f8

def z1421 : W := mkw 0x0003a94afde89400 0x043f6843fff8ff00

def z1422 : W := mkw 0x80449d806c064030 0xc1629f807e070038

def z1423 : W := mkw 0x0003d77bfde00000 0x005e17fffff00000

def z1424 : W := mkw 0x8064bdc0ef0ee0f0 0xc377bfc0ff8fe0f8

def z1425 : W := mkw 0x005cfef7400fde20 0x0479ffff000fff00

def z1426 : W := mkw 0x001c4ef7000fde00 0x0439cfff000fff00

def z1427 : W := mkw 0x2900284289589505 0x3cbf68438ff8ff07

def z1428 : W := mkw 0x208bff7bfdec10a4 0x3aff3ffffff818c7

def z1429 : W := mkw 0x8a1c7ff3263ef751 0x042a4f830e70e700

def z1430 : W := mkw 0x0000029500034a00 0x047fffff8fffff00

def z1431 : W := mkw 0x7b00021d10b11f0f 0x3c98407f01f01f07

def z1432 : W := mkw 0xda00010836b0215b 0xfbbe2843fff000ff

def z1433 : W := mkw 0x8000bd80ec024010 0xc166bf80fe070038

def z1434 : W := mkw 0xd28903bd34a34a1a 0xc14097bc70070038

def z1435 : W := mkw 0x0004bd80ec0ec0a0 0xc367bf80fe0fe0f8

def z1436 : W := mkw 0x8064bd80ee06e070 0xc166bf80fe07e038

def z1437 : W := mkw 0x081c7c62021cb541 0x3ebf68438ff8ffc7

def z1438 : W := mkw 0x5001306cd18d08aa 0xfbd5b07cf18f18ff

def z1439 : W := mkw 0x70effc6ed9cd98ae 0xfbd5b07cf18f18ff

def z1440 : W := mkw 0x001c56b500074a00 0x0441d7bc000fff00

def z1441 : W := mkw 0x8040818066026070 0xc367bf80fe0fe0f8

def z1442 : W := mkw 0x8000118066066070 0xc367bf80fe0fe0f8

def z1443 : W := mkw 0x292000008b58b5c5 0x3ebf68438ff8ffc7

def z1444 : W := mkw 0x208bff7bfde01004 0x007e3ffffff00000

def z1445 : W := mkw 0x8000bd80ee0e60f0 0xc367bf80fe0fe0f8

def z1446 : W := mkw 0xda000084021f6bfb 0xff81c000000fffff

def z1447 : W := mkw 0x29202842cb58b5e5 0xffbf6843fff8ffff

def z1448 : W := mkw 0x2900000003502145 0x3ebf68438ff8ffc7

def z1449 : W := mkw 0xa9608180ef5261f5 0xffffffc3ffffffff

def z1450 : W := mkw 0x29a93862cb5cb5e5 0xfffff843ffffffff

def z1451 : W := mkw 0x001c4e97000fde00 0x0479ffff000fff00

def z1452 : W := mkw 0xdb2001083ef0215b 0xfb860000fff000ff

def z1453 : W := mkw 0xa9638108fff021f5 0xfb860000fff000ff

def z1454 : W := mkw 0x5000100c5085082a 0xfbd5b07cf18f18ff

def z1455 : W := mkw 0x7089386cd98d18ae 0xfbf7b87cff8f18ff

def z1456 : W := mkw 0xa9640180261ef5f5 0xffffffc3ffffffff

def z1457 : W := mkw 0xa97cfde2ef5ef5f5 0xffffffc3ffffffff

def z1458 : W := mkw 0x001c76f5000f5a00 0x0479ffff000fff00

def z1459 : W := mkw 0x70813068d18c00ae 0xfbd5b07cf18f00ff

def z1460 : W := mkw 0x7b89027f11f11f0f 0x3c98407f01f01f07

def z1461 : W := mkw 0x0000bf5bfde00000 0x007e3ffffff00000

def z1462 : W := mkw 0x8a02c79126326351 0x042a4f830e70e700

def z1463 : W := mkw 0x00147ef3000ec600 0x0479ffff000fe700

def z1464 : W := mkw 0x5a1c7e7f10bd9f0b 0x3c98407f01f01f07

def z1465 : W := mkw 0x0003ff7bfde80080 0x027f3ffffff800c0

def z1466 : W := mkw 0x709c7ef7c00fdeae 0xfffdfffff00fffff

def z1467 : W := mkw 0x00043c80000ec000 0xc365bf80f00fe0f8

def z1468 : W := mkw 0x8044bdc2ed464030 0xc17ebfc3fff70038

def z1469 : W := mkw 0x000c3ce6000fdc00 0x0479ffff000fff00

def z1470 : W := mkw 0x080008020210a541 0x3ebf68438ff8ffc7

def z1471 : W := mkw 0xda00008402136b5b 0xfb808000000700ff

def z1472 : W := mkw 0x00003080c00e40a0 0xc365bf80f00fe0f8

def z1473 : W := mkw 0x00144ef30002c600 0x04384fff0000e700

def z1474 : W := mkw 0x0064be95c80fcaa0 0x0479ffff000fff00

def z1475 : W := mkw 0xd240839d74a34a3a 0xc14097bc70070038

def z1476 : W := mkw 0x001c7ef7000fde00 0xc77dfffff00ffff8

def z1477 : W := mkw 0xd200139d74a74a3a 0xc14097bc70070038

def z1478 : W := mkw 0x29203842cb5cb5e5 0x3ebf68438ff8ffc7

def z1479 : W := mkw 0x8864bdc2ef5ee1f1 0xffffffc3ffffffff

def z1480 : W := mkw 0x8b2003912632e751 0x042a4f830e70e700

def z1481 : W := mkw 0x201c7ef7000fde84 0x3ef9ffff000fffc7

def z1482 : W := mkw 0x8067bd80ef4ee0f0 0xc367bf80fe0fe0f8

def z1483 : W := mkw 0x092028420a58b541 0x3ebf68438ff8ffc7

def z1484 : W := mkw 0xa964bdc2ef5ef5f5 0xfbe7bf80ffffe0ff

def z1485 : W := mkw 0x292000420358b5c5 0x3ebf68438ff8ffc7

def z1486 : W := mkw 0xa164bd80ee0ef4f4 0xc367bf80fe0fe0f8

def z1487 : W := mkw 0x7089102c508d18ae 0xfbd5b07cf18f18ff

def z1488 : W := mkw 0x001c42f7000fde00 0x0479ffff000fff00

def z1489 : W := mkw 0x2003ff7bfde81084 0x007e3ffffff00000

def z1490 : W := mkw 0x807cbd80ee0ef4f0 0xc367bf80fe0fe0f8

def z1491 : W := mkw 0x7088204c918d18ae 0xfbd5b07cf18f18ff

def z1492 : W := mkw 0x0000337934a00000 0x007e3ffffff00000

def z1493 : W := mkw 0x2083ff7bfde000a4 0x007e3ffffff00000

def z1494 : W := mkw 0x8a6083912e326351 0x042a4f830e70e700

def z1495 : W := mkw 0x7089306cd181180e 0xfbd5b07cf18f18ff

def z1496 : W := mkw 0x8064bd80660ee0f0 0xc361bf80700fe0f8

def z1497 : W := mkw 0x7089427f1181180e 0x3898007f01801807

def z1498 : W := mkw 0xa9649580ef5661f5 0xfbc69780fff700ff

def z1499 : W := mkw 0x292028008a18b5c5 0x3ebf68438ff8ffc7

def z1500 : W := mkw 0x08002000821821c1 0x3ebf68438ff8ffc7

def z1501 : W := mkw 0x70893c6cd18d18ae 0xfbf5bffcf18f18ff

def z1502 : W := mkw 0x001c7ef7800fde80 0x067dffff800fffc0

def z1503 : W := mkw 0xa1edbde2ef4ef4f4 0xc367bf80fe0fe0f8

def z1504 : W := mkw 0xda44008402176b7b 0xff81c000000fffff

def z1505 : W := mkw 0x709c7ef7810fdeae 0xfffdffff818fffff

def z1506 : W := mkw 0x8064bdc2ef4ee0f0 0xc367bf80fe0fe0f8

def z1507 : W := mkw 0x508b427f11e1080a 0x0018007f01f00000

def z1508 : W := mkw 0x292028428b5021c5 0x3ebf68438ff8ffc7

def z1509 : W := mkw 0x001c029500074a00 0x0479ffff000fff00

def z1510 : W := mkw 0x29bd7c62cb5cb5e5 0x3ebf68438ff8ffc7

def z1511 : W := mkw 0x8064bd80ee02e050 0xc367bf80fe0fe0f8

def z1512 : W := mkw 0x213c7ef7894fde84 0x047fffff8fffff00

def z1513 : W := mkw 0x708b306cd1ed18ae 0xfbd5b07cf1ff18ff

def z1514 : W := mkw 0x0000021100000000 0x04797fff0008ff00

def z1515 : W := mkw 0x0003ff7bfde08400 0x047e7ffffff0e700

def z1516 : W := mkw 0x209fff7bfdec94a4 0x007e3ffffff00000

def z1517 : W := mkw 0x8074fd82ee0ee4f0 0xc367bf80fe0fe0f8

def z1518 : W := mkw 0x800029c2af426050 0xc37fbfc3ffffe0f8

def z1519 : W := mkw 0xa964bdc0ef5ef1f5 0xfbf7bfc0fffff8ff

def z1520 : W := mkw 0x2900004203503545 0x3cba48430ff0ff07

def z1521 : W := mkw 0xda03810876b0215b 0xfb860000fff000ff

def z1522 : W := mkw 0x001c56b500074a00 0x0468dfbf0007e700

def z1523 : W := mkw 0xd20813bd34a74a1a 0xc14097bc70070038

def z1524 : W := mkw 0x5009306cd18d180a 0xfbd5b07cf18f18ff

def z1525 : W := mkw 0x292028428b58b5c5 0x3cba48430ff0ff07

def z1526 : W := mkw 0xfaec0084021ffbff 0xff81c000000fffff

def z1527 : W := mkw 0x29a12842cb58b5e5 0x3ebf68438ff8ffc7

def z1528 : W := mkw 0x8a0283912e726351 0x042a4f830e70e700

def z1529 : W := mkw 0xd20343bd34a34a1a 0xc14097bc70070038

def z1530 : W := mkw 0x00002b5b34a00000 0x007e3ffffff00000

def z1531 : W := mkw 0xa08931e0e70e70f4 0xc367bf80fe0fe0f8

def z1532 : W := mkw 0x5000300c108d080a 0xfbd5b07cf18f18ff

def z1533 : W := mkw 0x2000bd42ed4c10a4 0xfbffbfc3ffff18ff

def z1534 : W := mkw 0x001c4eb70003ce00 0x04284fbf0000e700

def z1535 : W := mkw 0x8a1c0084021fff51 0x0401c000000fff00

def z1536 : W := mkw 0x0800004202103541 0x3ebf68438ff8ffc7

def z1537 : W := mkw 0x080028428b58b541 0x3ebf68438ff8ffc7

def z1538 : W := mkw 0x80449580e40640b0 0xc3449780f00700f8

def z1539 : W := mkw 0x00083af7000fde00 0x0479ffff000fff00

def z1540 : W := mkw 0x5000000cd08108aa 0xfbd5b07cf18f18ff

def z1541 : W := mkw 0x0003d73974a00000 0x004617bcfff00000

def z1542 : W := mkw 0x2800004003103145 0x3ebf68438ff8ffc7

def z1543 : W := mkw 0x292028420218b5c5 0x3ebf68438ff8ffc7

def z1544 : W := mkw 0x806495806606e070 0xc14097807007e038

def z1545 : W := mkw 0xfb640084021fffff 0xff81c000000fffff

def z1546 : W := mkw 0x709d746cd18d18ae 0xfbd5b07cf18f18ff

def z1547 : W := mkw 0x0000ff7bfca00000 0x007e3ffffff00000

def z1548 : W := mkw 0x80449580640ec030 0xc1419780700fe038

def z1549 : W := mkw 0x802009802e02e050 0xc367bf80fe0fe0f8

def z1550 : W := mkw 0x80043d80e60ee0f0 0xc367bf80fe0fe0f8

def z1551 : W := mkw 0xd2cd97bd74a74a3a 0xc14097bc70070038

def z1552 : W := mkw 0x709b427f11e11e0e 0x3c98407f01f01f07

def z1553 : W := mkw 0x7ba92a7f9bf9bfcf 0x3ebf687f8ff8ffc7

def z1554 : W := mkw 0x5000000c1081080a 0xfbc4903cf18700ff

def z1555 : W := mkw 0x20893379f5ac10a4 0x007e3ffffff00000

def z1556 : W := mkw 0x0003c37bfde00000 0x007e3ffffff00000

def z1557 : W := mkw 0x7b202a5f99f99f8f 0x3c98407f01f01f07

def z1558 : W := mkw 0x0017ff7bfde08400 0x007e3ffffff00000

def z1559 : W := mkw 0xda00008402136b5b 0xffc5f000f00fffff

def z1560 : W := mkw 0x21edbc62c94c94a4 0x0000000000000000

def z1561 : W := mkw 0xa80031c0e71e71f5 0xffffffc3ffffffff

def z1562 : W := mkw 0x508b423d10a1080a 0x0000003c00000000

def z1563 : W := mkw 0x807cfda0ee0ee0f0 0xc367bf80fe0fe0f8

def z1564 : W := mkw 0x8a00039126326351 0x043e6fc38ff0e700

def z1565 : W := mkw 0x8064bd80ef4ee0f0 0xc367bf80ffffe0f8

def z1566 : W := mkw 0x7081204cd18918ae 0xfbd5b07cf18f18ff

def z1567 : W := mkw 0x79b96a7f9bd9bfcf 0x3ebf687f8ff8ffc7

def z1568 : W := mkw 0x00002ad789434a00 0x047fffff8fffff00

def z1569 : W := mkw 0x5000284e99c1080a 0xfbffb87fffff18ff

def z1570 : W := mkw 0x8a64bd80ee1ee3f1 0xc767ff80fe0fe7f8

def z1571 : W := mkw 0x209ffef7c94fdea4 0x0479ffff000fff00

def z1572 : W := mkw 0x292008428b50b5c5 0x3ebe48438ff0ffc7

def z1573 : W := mkw 0xf9e18108ffd021ff 0xfb860000fff000ff

def z1574 : W := mkw 0x5001000cd181080a 0xfbd5b07cf18f18ff

def z1575 : W := mkw 0x2003ff7bfde00084 0x3afe3ffffff000c7

def z1576 : W := mkw 0x20efff7bfdec90a4 0x007e3ffffff00000

def z1577 : W := mkw 0x00007e7308400000 0x007a3fff0e700000

def z1578 : W := mkw 0x7081300cd18d08ae 0xfbd5b07cf18f18ff

def z1579 : W := mkw 0x00017e7bd9c00000 0x007e3ffffff00000

def z1580 : W := mkw 0x5a186a7f12b9bf4b 0x3ebf687f8ff8ffc7

def z1581 : W := mkw 0x29002042835835c5 0x3ebf68438ff8ffc7

def z1582 : W := mkw 0xa960a9c2ef5af5f5 0xffffffc3ffffffff

def z1583 : W := mkw 0xa92039c2ef5ef5f5 0xffffffc3ffffffff

def z1584 : W := mkw 0x5083ff7bfde0002a 0xc17e3ffffff00038

def z1585 : W := mkw 0x5000000c1081080a 0xfbc1903c700f18ff

def z1586 : W := mkw 0x0002ff73ad600000 0x007e3fff8ff00000

def z1587 : W := mkw 0xfae18108ffb021ff 0xfb860000fff000ff

def z1588 : W := mkw 0x29207c628b58b5c5 0x3ebf68438ff8ffc7

def z1589 : W := mkw 0x70883064c00d18ae 0xfbd5b07cf00f18ff

def z1590 : W := mkw 0x5000029500034a0a 0xfff9ffff000fffff

def z1591 : W := mkw 0xa964bdc2ee1ef5f5 0xffffffc3fe0fffff

def z1592 : W := mkw 0x8a6403912632e351 0x042a4f830e70e700

def z1593 : W := mkw 0x280028428318b5c5 0x3ebf68438ff8ffc7

def z1594 : W := mkw 0x7089306ed1cd18ae 0xfbddb07ff1ff18ff

def z1595 : W := mkw 0x70cdb46cd18d18ae 0xfbd5b07cf18f18ff

def z1596 : W := mkw 0x8066fd82ee4ee0f0 0xc367bf80fe0fe0f8

def z1597 : W := mkw 0xda60008402136bfb 0xff81c000000fffff

def z1598 : W := mkw 0x5a18021d10b11f0b 0x3c98407f01f01f07

def z1599 : W := mkw 0xdb2000840213ef5b 0xff81c000000fffff

def z1600 : W := mkw 0xa9649580661ef5f5 0xffc1d780700fffff

def z1601 : W := mkw 0x00087e77000d9c00 0x0479ffff000fff00

def z1602 : W := mkw 0x80648d802e0ee0f0 0xc367bf80fe0fe0f8

def z1603 : W := mkw 0xd203fffffde34a1a 0xc14097bc70070038

def z1604 : W := mkw 0x2103ff7bfde01404 0x007e3ffffff00000

def z1605 : W := mkw 0x292038428b5cb5c5 0x3efff8438fffffc7

def z1606 : W := mkw 0x8864bd80ee1ee1f1 0xc76fff83fe7fe7f8

def z1607 : W := mkw 0x8064bd80ee0660f0 0xc366bf80fe0700f8

def z1608 : W := mkw 0x001ffef7400fde00 0x0479ffff000fff00

def z1609 : W := mkw 0x5000031934a0000a 0xfbfe3ffffff000ff

def z1610 : W := mkw 0xfb3c0084021fffdf 0xff81c000000fffff

def z1611 : W := mkw 0x7089102c508508ae 0xfbc0903c700700ff

def z1612 : W := mkw 0x8044bd80ec0e40b0 0xc367bf80fe0f00f8

def z1613 : W := mkw 0x001c7eb7000fce00 0x0469ffbf000fe700

def z1614 : W := mkw 0x7088300cd08d18ae 0xfbd5b07cf18f18ff

def z1615 : W := mkw 0xda00008402136b5b 0x3c8040000000ff07

def z1616 : W := mkw 0x80002980ae026050 0xc367bf80fe0fe0f8

def z1617 : W := mkw 0x5a00025f10b11f0b 0x3c98407f01f01f07

def z1618 : W := mkw 0x001c7ef70007ce00 0x0478ffff0007e700

def z1619 : W := mkw 0x80200180260ae0d0 0xc367bf80fe0fe0f8

def z1620 : W := mkw 0x5a00021d10b10b0b 0x3880003c01f00007

def z1621 : W := mkw 0x00002b19bca00000 0x007e3ffffff00000

def z1622 : W := mkw 0x00000a970003ce00 0x0479ffff000fff00

def z1623 : W := mkw 0x7099306cd18d1eae 0xffd5f07cf18f1fff

def z1624 : W := mkw 0x2920bd42ef5cb5e5 0xffffffc3ffffffff

def z1625 : W := mkw 0x001c3e95000fde00 0x0479ffff000fff00

def z1626 : W := mkw 0x292028428b5cb5e5 0xffbfe8438fffffff

def z1627 : W := mkw 0x5001006c1181080a 0xfbd5b07cf18f18ff

def z1628 : W := mkw 0x082000008a1021c1 0x3ebf68438ff8ffc7

def z1629 : W := mkw 0x89649d826e56e571 0xc56adf837e77e738

def z1630 : W := mkw 0x5089306cd185082a 0xfbd5b07cf18f18ff

def z1631 : W := mkw 0x292008028b50a5c5 0x3ebf68438ff8ffc7

def z1632 : W := mkw 0x8b00039326726751 0x042a4f830e70e700

def z1633 : W := mkw 0x7b236a7f9bf9bfcf 0x3ebf687f8ff8ffc7

def z1634 : W := mkw 0x7089302cd08d18ae 0xfbc5b03cf00f18ff

def z1635 : W := mkw 0x8064bd82ee0ee4f0 0xc76fff83fe0fe7f8

def z1636 : W := mkw 0x2167ff7bfdec94a4 0x007e3ffffff00000

def z1637 : W := mkw 0xa90001c227527555 0xffffffc3ffffffff

def z1638 : W := mkw 0xd20057bd34a34a1a 0xc14097bc70070038

def z1639 : W := mkw 0x0800000002102141 0x3cba48430ff0ff07

def z1640 : W := mkw 0xd264bf9dfcafcaba 0xc14097bc70070038

def z1641 : W := mkw 0x293c28428b5cb5c5 0x3ebf68438ff8ffc7

def z1642 : W := mkw 0x0003ff7b7ce00000 0x007a3fff7e700000

def z1643 : W := mkw 0x80000180e60260f0 0xc367bf80fe0fe0f8

def z1644 : W := mkw 0x0000029500034a00 0x04384fff0000ff00

def z1645 : W := mkw 0x00147ef3000ad600 0x04797fff0008ff00

def z1646 : W := mkw 0x29346c428b58b5c5 0x3ebf68438ff8ffc7

def z1647 : W := mkw 0x80449580ec064030 0xc1469780fe070038

def z1648 : W := mkw 0x8060bd80ee0260f0 0xc367bf80fe0fe0f8

def z1649 : W := mkw 0x70810319f5a000ae 0xfbfe3ffffff000ff

def z1650 : W := mkw 0x5800031d36b1294b 0xffffffffffffffff

def z1651 : W := mkw 0x001c32f5000fde00 0x0479ffff000fff00

def z1652 : W := mkw 0x0864bc00ca1ca1e1 0x3ebf68438ff8ffc7

def z1653 : W := mkw 0x007ffef7c94fdea0 0x0479ffff000fff00

def z1654 : W := mkw 0x5a00021d10b10b0b 0x0408403f00700700

def z1655 : W := mkw 0x00008319fca00000 0x007e3ffffff00000

def z1656 : W := mkw 0x8060a980ee0ae0f0 0xc367bf80fe0fe0f8

def z1657 : W := mkw 0x80203980ee0ee0f0 0xc367bf80fe0fe0f8

def z1658 : W := mkw 0x20083064c10d18a4 0xfbd5b07cf18f18ff

def z1659 : W := mkw 0x0001bd6afdc00000 0x007e3ffffff00000

def z1660 : W := mkw 0x80002980260ae050 0xc367bf80fe0fe0f8

def z1661 : W := mkw 0x7088306c108d18ae 0xfbd5b07cf18f18ff

def z1662 : W := mkw 0x80649580ee0660f0 0xc367bf80fe0fe0f8

def z1663 : W := mkw 0x8044858026026050 0xc367bf80fe0fe0f8

def z1664 : W := mkw 0x70897c6ed18d18ae 0xfbd5b07cf18f18ff

def z1665 : W := mkw 0x8004158026066050 0xc367bf80fe0fe0f8

def z1666 : W := mkw 0x0000437b34a00000 0x007e3ffffff00000

def z1667 : W := mkw 0x8a16cf932e72e751 0x042a4f830e70e700

def z1668 : W := mkw 0x0000035b35e00000 0x007e3ffffff00000

def z1669 : W := mkw 0x000032f500034a00 0x0479ffff000fff00

def z1670 : W := mkw 0x5a03423d10b10b0b 0x3c98407f01f01f07

def z1671 : W := mkw 0x5008102c1085080a 0xfbd5b07cf18f18ff

def z1672 : W := mkw 0x7089bc6cd98d18ae 0xfbd5b07cf18f18ff

def z1673 : W := mkw 0xfa000108b7b021df 0xfb860000fff000ff

def z1674 : W := mkw 0x5b00021f10f10f0b 0x3c98407f01f01f07

def z1675 : W := mkw 0x000002d700035e00 0x0479ffff000fff00

def z1676 : W := mkw 0x5a01027d11b10b0b 0x3c98407f01f01f07

def z1677 : W := mkw 0xd288039d34a74a3a 0xc14097bc70070038

def z1678 : W := mkw 0x0000008000024000 0xc365bf80f00fe0f8

def z1679 : W := mkw 0x0000950064040020 0xc140978070070038

def z1680 : W := mkw 0x80040180260ee050 0xc367bf80fe0fe0f8

def z1681 : W := mkw 0x2900000002103545 0x3ebf68438ff8ffc7

def z1682 : W := mkw 0xd244879d34a34a1a 0xc14097bc70070038

def z1683 : W := mkw 0xd204179d34a74a1a 0xc14097bc70070038

def z1684 : W := mkw 0x000802f500035a00 0x0479ffff000fff00

def z1685 : W := mkw 0x8064bd802e0ee050 0xc367bf80fe0fe0f8

def z1686 : W := mkw 0x0800010836b02141 0x3a860000fff000c7

def z1687 : W := mkw 0x5064bc0cd88d88aa 0xfbd5b07cf18f18ff

def z1688 : W := mkw 0x0047ff7bfde40020 0x007e3ffffff00000

def z1689 : W := mkw 0x00003319f4ac00a0 0xc37fbfffffff00f8

def z1690 : W := mkw 0x292000428b5035c5 0x3ebf68438ff8ffc7

def z1691 : W := mkw 0xfa893168f7bc31ff 0xfb860000fff000ff

def z1692 : W := mkw 0x5a18423d10b10b0b 0x3c98407f01f01f07

def z1693 : W := mkw 0x509fd7bd74a74a2a 0xc14097bc70070038

def z1694 : W := mkw 0x0800000002102141 0xfffff843ffffffff

def z1695 : W := mkw 0x7a99427f11b11f0f 0x3c98407f01f01f07

def z1696 : W := mkw 0x7089306c118d180e 0xfbd5b07cf18f18ff

def z1697 : W := mkw 0x80449580640e40b0 0xc3419780700f00f8

def z1698 : W := mkw 0x8a03fff3ef726351 0x042a4f830e70e700

def z1699 : W := mkw 0x00002ad700034a00 0x0479ffff000fff00

def z1700 : W := mkw 0x292368628b58b5c5 0x3ebf68438ff8ffc7

def z1701 : W := mkw 0xfa80008402136bff 0xff81c000000fffff

def z1702 : W := mkw 0x7089006cd18118ae 0xfbd5b07cf18f18ff

def z1703 : W := mkw 0x292000428b58b5c5 0x3e9f40438ff8ffc7

def z1704 : W := mkw 0x00007e7300008400 0x04787fff0000e700

def z1705 : W := mkw 0xa964bd82ee5ef5f5 0xffefff83fe7fffff

def z1706 : W := mkw 0x8064b580e60ee0f0 0xc345b780f00fe0f8

def z1707 : W := mkw 0xfa81008cd3936bff 0xff85c000f18fffff

def z1708 : W := mkw 0x7080000c108108ae 0xfbd5b07cf18f18ff

def z1709 : W := mkw 0x0003df3b7ce00000 0x007e3ffffff00000

def z1710 : W := mkw 0x5a00427f10b10b0b 0x3c98407f01f01f07

def z1711 : W := mkw 0x8044bd80ee066070 0xc367bf80fe0fe0f8

def z1712 : W := mkw 0xa97c0084021ffff5 0xff81c000000fffff

def z1713 : W := mkw 0x80649580660ee0f0 0xc367bf80fe0fe0f8

def z1714 : W := mkw 0x8964bd80ee1ee5f1 0xc767ff80fe0fe7f8

def z1715 : W := mkw 0x5a1b427f11f11f0b 0x3c98407f01f01f07

def z1716 : W := mkw 0x290028420358b545 0x3ebf68438ff8ffc7

def z1717 : W := mkw 0x7083ff7bfde0000e 0x38fe3ffffff00007

def z1718 : W := mkw 0x001c76f5000fde00 0x0451f7fc000fff00

def z1719 : W := mkw 0x7089106cd18518ae 0xfbd4907cf18718ff

def z1720 : W := mkw 0x0003f779fde00000 0x005637fcfff00000

def z1721 : W := mkw 0x71bd7c6ed9cd9cae 0xfbd5b07cf18f18ff

def z1722 : W := mkw 0x213ffef7c94fde84 0x0479ffff000fff00

def z1723 : W := mkw 0x80003180e6026050 0xc367bf80fe0fe0f8

def z1724 : W := mkw 0x5000000c108d08aa 0xfbd5b07cf18f18ff

def z1725 : W := mkw 0x21202b5bbde89484 0x007e3ffffff00000

def z1726 : W := mkw 0x29a828428b5cb5e5 0x3ebf68438ff8ffc7

def z1727 : W := mkw 0x80edbda0ee0ee0f0 0xc367bf80fe0fe0f8

def z1728 : W := mkw 0x5001102c5081080a 0xfbd5b07cf18f18ff

def z1729 : W := mkw 0x8065bde0ef0ee0f0 0xc367bf80fe0fe0f8

def z1730 : W := mkw 0x2123fe73c9489484 0x04797fff0008ff00

def z1731 : W := mkw 0xa0fdfde2ef0ef4f4 0xc367bf80fe0fe0f8

def z1732 : W := mkw 0x708bb06cd9cd18ae 0xfbd5b07cf18f18ff

def z1733 : W := mkw 0x5000204c9181080a 0xfbd5b07cf18f18ff

def z1734 : W := mkw 0x29abfc62cb5cb5e5 0x3ebf68438ff8ffc7

def z1735 : W := mkw 0x7081000c1181080e 0xfbd5b07cf18f18ff

def z1736 : W := mkw 0x8a00018026126351 0xc767ff80fe0fe7f8

def z1737 : W := mkw 0x001402950003ce00 0x0479ffff000fff00

def z1738 : W := mkw 0x29207e738b5021c5 0x3afe3fff8ff000c7

def z1739 : W := mkw 0x001e7ef7006fde00 0x0479ffff007fff00

def z1740 : W := mkw 0x8064bd80ee0ef4f0 0xc767ff80fe0ffff8

def z1741 : W := mkw 0x00002359b5a00000 0x007e3ffffff00000

def z1742 : W := mkw 0x001efef7084fde00 0x0479ffff000fff00

def z1743 : W := mkw 0x209d7ce2c10ed4a4 0xc365bf80f00fe0f8

def z1744 : W := mkw 0x5a03021d11f10b0b 0x3c98407f01f01f07

def z1745 : W := mkw 0x0002cf732c600000 0x003a0fff0e700000

def z1746 : W := mkw 0x0000010024000000 0xc367bf80fe0f00f8

def z1747 : W := mkw 0x0003cf7bfde00000 0x003e0ffffff00000

def z1748 : W := mkw 0x000812b500074a00 0x0479ffff000fff00

def z1749 : W := mkw 0x7089306cd18508ae 0xfbd4b07cf18700ff

def z1750 : W := mkw 0x00007ef7000bde00 0x0479ffff000fff00

def z1751 : W := mkw 0x0003df7b7de00000 0x007a1fff7ff00000

def z1752 : W := mkw 0xda000108bff0215b 0xfb860000fff000ff

def z1753 : W := mkw 0x7089386ed9cd9cae 0xfffff87fffffffff

def z1754 : W := mkw 0xda60010836b021fb 0xfb860000fff000ff

def z1755 : W := mkw 0xa064bdc2ef0ef4f4 0xffffffc3ff8fffff

def z1756 : W := mkw 0x5a00021d12b12b4b 0x3cba487f0ff0ff07

def z1757 : W := mkw 0xfb608108fff021ff 0xfb860000fff000ff

def z1758 : W := mkw 0x292008028b58b5c5 0x3eaf48038ff8ffc7

def z1759 : W := mkw 0xda003084c21f6bfb 0xffc5f000f00fffff

def z1760 : W := mkw 0x806081802e026050 0xc367bf80fe0fe0f8

def z1761 : W := mkw 0x001c7ef7894fde00 0x0479ffff000fff00

def z1762 : W := mkw 0x7088000c1081180e 0xfbd5b07cf18f18ff

def z1763 : W := mkw 0x8064bdc2ee0ef4f0 0xc367bf80fe0fe0f8

def z1764 : W := mkw 0x8044b580e60e60f0 0xc367bf80fe0fe0f8

def z1765 : W := mkw 0x5a00021d12b12b4b 0x3e99407f01f8ffc7

def z1766 : W := mkw 0x7008306c918d188e 0xfbd5b07cf18f18ff

def z1767 : W := mkw 0x200022d5810b5a84 0x3efdffff818fffc7

def z1768 : W := mkw 0x20fdfef7c90fdea4 0x0479ffff000fff00

def z1769 : W := mkw 0xda638108fff021fb 0xfb860000fff000ff

def z1770 : W := mkw 0x292028420b58b545 0x3cbb68430ff8ff07

def z1771 : W := mkw 0x093c0084021fff41 0x0401c000000fff00

def z1772 : W := mkw 0xa964adc2af5af5d5 0xffffffc3ffffffff

def z1773 : W := mkw 0xd21fd7bd74a74a1a 0xc14097bc70070038

def z1774 : W := mkw 0x0003fef7c9434a00 0x0479ffff000fff00

def z1775 : W := mkw 0xa9243dc2af5ef5d5 0xffffffc3ffffffff

def z1776 : W := mkw 0x001c7ef70003de00 0x04787fff0000ff00

def z1777 : W := mkw 0x5a02421f10f10b0b 0x3c98407f01f01f07

def z1778 : W := mkw 0x0003bf19fde00000 0x007e3ffffff00000

def z1779 : W := mkw 0x70a9386cd98d98ae 0xfbd5b07cf18f18ff

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkA : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z1,z2,z3,z4,z5,z6]),(0,[z0,z1,z2,z7,z8,z4,z6]),(0,[z0,z1,z2,z9,z9,z5,z6])],[(0,[z10,z0,z2,z4,z5,z11,z6]),(0,[z12,z0,z1,z2,z4,z5,z6]),(0,[z1,z13,z2,z4,z5,z14,z6]),(0,[z15,z0,z16,z2,z4,z5,z6]),(0,[z0,z1,z17,z18,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z19,z6]),(0,[z0,z1,z20,z2,z7,z4,z6]),(0,[z0,z1,z21,z4,z5,z22,z6])],[(0,[z0,z1,z2,z7,z4,z14,z6]),(0,[z15,z0,z2,z23,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z24,z6]),(0,[z0,z1,z25,z2,z4,z5,z26])],[(0,[z0,z2,z4,z5,z11,z6,z27])],[(0,[z28,z0,z1,z2,z4,z29,z6]),(0,[z0,z1,z4,z5,z22,z6,z30]),(0,[z0,z1,z2,z4,z31,z6,z32])],[(0,[z0,z1,z2,z4,z33,z5,z6]),(0,[z34,z35,z1,z2,z4,z5,z6]),(0,[z15,z0,z36,z2,z4,z5,z6]),(0,[z15,z0,z2,z4,z37,z5,z6]),(0,[z15,z0,z1,z2,z9,z5,z6]),(1,[z0,z1,z38,z4,z5,z6]),(0,[z0,z1,z4,z39,z5,z22,z6])],[(0,[z10,z0,z1,z2,z5,z26,z6]),(0,[z40,z0,z1,z2,z7,z4,z6]),(0,[z35,z1,z41,z2,z4,z5,z6]),(1,[z42,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z43,z5,z6]),(0,[z0,z1,z2,z9,z4,z5,z44])],[(0,[z10,z0,z2,z4,z45,z5,z6]),(0,[z0,z1,z2,z4,z19,z6,z30]),(0,[z1,z2,z4,z5,z46,z14,z6]),(0,[z15,z0,z47,z2,z4,z5,z6]),(0,[z0,z2,z4,z5,z26,z11,z6]),(0,[z0,z1,z36,z2,z37,z5,z6])],[],[(0,[z0,z48,z1,z4,z5,z22,z6]),(0,[z0,z1,z2,z4,z5,z6,z49]),(0,[z0,z1,z2,z4,z50,z5,z6])],[(0,[z0,z1,z2,z4,z5,z51,z6]),(0,[z52,z1,z2,z4,z5,z14,z6]),(0,[z0,z1,z2,z4,z5,z6,z53]),(0,[z0,z54,z1,z2,z4,z5,z6])],[(0,[z0,z1,z55,z2,z5,z26,z6]),(0,[z15,z0,z56,z2,z4,z5,z6]),(0,[z0,z1,z57,z2,z4,z5,z6])],[(0,[z58,z0,z1,z2,z4,z5,z6]),(0,[z0,z59,z1,z2,z7,z4,z6]),(1,[z60,z1,z2,z4,z5,z6]),(0,[z61,z1,z56,z2,z4,z5,z6])],[(0,[z62,z0,z1,z2,z4,z5,z6]),(1,[z63,z1,z2,z4,z5,z6]),(0,[z0,z64,z1,z2,z9,z5,z6]),(0,[z0,z1,z18,z4,z5,z6,z44])],[(0,[z65,z66,z1,z2,z4,z5,z6]),(0,[z67,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z4,z37,z5,z19,z6]),(0,[z0,z1,z17,z2,z7,z4,z6]),(0,[z0,z1,z2,z4,z29,z6,z68]),(0,[z0,z1,z2,z4,z31,z5,z6])],[(1,[z0,z1,z2,z4,z5,z6]),(0,[z58,z0,z1,z2,z9,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z69])]],
   [[(0,[z0,z59,z1,z2,z9,z5,z6]),(0,[z0,z1,z2,z4,z5,z70,z6])],[(0,[z67,z0,z1,z2,z9,z5,z6])],[(1,[z0,z71,z2,z4,z5,z6]),(0,[z52,z0,z2,z4,z5,z11,z6]),(0,[z0,z1,z2,z72,z4,z5,z6])],[(0,[z0,z1,z2,z4,z73,z5,z6]),(0,[z35,z1,z2,z8,z4,z5,z6]),(0,[z35,z74,z1,z2,z4,z5,z6]),(0,[z1,z2,z75,z4,z5,z14,z6]),(0,[z0,z1,z2,z4,z76,z5,z6]),(0,[z0,z1,z2,z9,z5,z6,z77])],[(0,[z78,z0,z1,z2,z21,z4,z6]),(0,[z0,z1,z2,z79,z4,z6,z30]),(0,[z1,z2,z4,z5,z80,z14,z6]),(0,[z81,z0,z1,z2,z4,z5,z6]),(0,[z82,z15,z0,z2,z4,z5,z6]),(1,[z15,z0,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z31,z39,z6])],[(0,[z83,z0,z1,z2,z4,z5,z6]),(0,[z0,z84,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z72,z9,z5,z6]),(1,[z0,z85,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z31,z6,z27])],[(0,[z86,z0,z1,z2,z4,z5,z6])],[(0,[z52,z0,z1,z2,z5,z26,z6]),(0,[z0,z1,z2,z4,z5,z6,z87]),(0,[z0,z1,z18,z55,z4,z5,z6]),(1,[z15,z0,z2,z9,z5,z6])],[(0,[z78,z88,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z30]),(0,[z0,z1,z2,z89,z4,z5,z6]),(0,[z0,z1,z2,z4,z90,z5,z6]),(0,[z91,z0,z1,z2,z4,z5,z6]),(0,[z0,z92,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z93,z5,z26,z6]),(1,[z35,z1,z2,z4,z5,z30]),(0,[z0,z1,z2,z21,z4,z19,z6]),(0,[z94,z0,z1,z2,z4,z5,z6])],[(0,[z52,z58,z1,z2,z4,z5,z6]),(0,[z88,z0,z1,z2,z7,z4,z6])],[(0,[z0,z1,z2,z4,z5,z6,z95]),(0,[z0,z1,z2,z4,z96,z5,z6]),(0,[z0,z97,z1,z2,z9,z5,z6]),(0,[z98,z0,z1,z2,z4,z31,z6]),(0,[z0,z56,z57,z2,z4,z5,z6])],[(0,[z99,z0,z1,z2,z4,z31,z6]),(0,[z1,z56,z2,z4,z5,z14,z6]),(0,[z100,z1,z2,z4,z5,z14,z6]),(0,[z0,z1,z2,z101,z4,z5,z6]),(0,[z102,z0,z1,z2,z5,z26,z6])],[(0,[z28,z0,z1,z2,z4,z5,z6]),(0,[z99,z0,z1,z2,z4,z103,z6]),(0,[z0,z47,z1,z4,z5,z22,z6]),(0,[z0,z1,z2,z104,z4,z5,z6]),(0,[z0,z105,z1,z2,z4,z29,z6])],[(0,[z15,z0,z74,z2,z4,z5,z6])],[(0,[z106,z40,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z107]),(0,[z78,z0,z1,z2,z4,z108,z6]),(0,[z0,z1,z109,z2,z4,z5,z6]),(0,[z15,z110,z0,z2,z4,z5,z6]),(0,[z0,z1,z36,z2,z7,z4,z6])]],
   [[(0,[z65,z0,z1,z2,z4,z31,z6]),(0,[z15,z0,z2,z4,z5,z6,z111])],[(0,[z10,z0,z112,z2,z4,z5,z6]),(1,[z0,z1,z2,z113,z5,z6]),(1,[z0,z1,z2,z114,z4,z6])],[(0,[z0,z1,z2,z4,z5,z115,z6]),(0,[z1,z25,z116,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z46,z6]),(0,[z0,z1,z117,z2,z4,z5,z6]),(0,[z0,z1,z2,z118,z9,z5,z6])],[(0,[z0,z1,z119,z2,z4,z5,z6]),(0,[z1,z2,z4,z5,z14,z6,z6]),(0,[z0,z1,z116,z2,z4,z5,z6])],[(0,[z1,z2,z4,z5,z14,z6,z120]),(0,[z110,z0,z1,z2,z5,z6,z27]),(1,[z0,z1,z2,z9,z7,z6]),(0,[z0,z1,z56,z2,z7,z4,z6])],[(0,[z0,z1,z2,z4,z121,z5,z6]),(0,[z0,z55,z2,z4,z5,z11,z6]),(0,[z0,z1,z18,z36,z4,z5,z6]),(0,[z0,z1,z2,z39,z5,z6,z27])],[(0,[z0,z1,z2,z4,z5,z122,z6]),(0,[z0,z1,z2,z9,z37,z5,z6]),(0,[z0,z1,z2,z4,z123,z31,z6]),(0,[z0,z1,z2,z4,z124,z5,z6])],[],[(0,[z15,z0,z2,z4,z5,z19,z6])],[(0,[z28,z0,z105,z2,z4,z5,z6]),(0,[z47,z1,z2,z4,z5,z14,z6]),(0,[z0,z1,z2,z4,z125,z5,z6]),(0,[z0,z1,z18,z2,z4,z5,z32])],[(0,[z0,z1,z20,z2,z4,z31,z6]),(0,[z126,z0,z1,z2,z4,z5,z6])],[(0,[z127,z35,z1,z2,z4,z5,z6]),(0,[z35,z1,z2,z4,z5,z26,z6]),(1,[z0,z2,z4,z5,z6,z128]),(0,[z65,z0,z1,z18,z4,z5,z6]),(1,[z0,z1,z18,z4,z19,z6]),(0,[z0,z1,z2,z4,z5,z6,z129])],[(0,[z106,z1,z2,z130,z4,z5,z6]),(0,[z35,z1,z2,z4,z131,z5,z6]),(0,[z0,z1,z2,z4,z5,z132,z6]),(0,[z0,z1,z133,z2,z4,z5,z6]),(0,[z0,z1,z4,z5,z22,z6,z134])],[(0,[z0,z1,z55,z2,z4,z135,z6]),(1,[z1,z136,z2,z4,z5,z6]),(0,[z0,z1,z137,z2,z4,z5,z6]),(0,[z126,z0,z1,z2,z9,z5,z6])],[(0,[z99,z0,z1,z4,z5,z22,z6])]],
   [[(0,[z40,z0,z1,z2,z4,z31,z6]),(1,[z0,z1,z4,z123,z22,z6]),(0,[z0,z1,z2,z5,z26,z26,z6]),(0,[z0,z1,z2,z7,z4,z6,z6])],[(0,[z138,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z8,z4,z29,z6]),(0,[z0,z74,z1,z2,z4,z29,z6]),(0,[z60,z1,z36,z2,z4,z5,z6])],[(0,[z0,z1,z139,z2,z4,z5,z6]),(0,[z0,z1,z140,z2,z4,z5,z6]),(0,[z0,z1,z25,z2,z4,z141,z6])],[(0,[z35,z40,z1,z2,z4,z5,z6]),(0,[z0,z142,z1,z2,z4,z5,z6]),(0,[z1,z2,z4,z143,z5,z14,z6]),(0,[z0,z64,z1,z2,z4,z31,z6]),(0,[z1,z36,z144,z2,z4,z5,z6])],[(0,[z0,z2,z4,z5,z6,z128,z30]),(0,[z0,z20,z2,z4,z5,z11,z6]),(0,[z145,z0,z1,z2,z4,z31,z6])],[(0,[z0,z1,z139,z2,z9,z5,z6]),(0,[z146,z0,z1,z2,z4,z5,z6]),(0,[z147,z35,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z39,z5,z6])],[(0,[z0,z1,z2,z4,z5,z148,z6]),(0,[z100,z35,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z149,z5,z6]),(0,[z0,z105,z1,z2,z4,z5,z6]),(0,[z0,z59,z1,z2,z4,z31,z6]),(0,[z15,z0,z2,z4,z31,z5,z6])],[(0,[z15,z0,z1,z18,z4,z5,z6]),(0,[z150,z0,z1,z2,z4,z5,z6])],[(0,[z10,z0,z48,z2,z4,z5,z6]),(0,[z0,z1,z17,z2,z4,z31,z6])],[(0,[z35,z1,z25,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z151]),(0,[z0,z1,z18,z4,z5,z6,z77]),(1,[z0,z1,z4,z5,z152,z6])],[(0,[z0,z1,z2,z153,z4,z5,z6]),(0,[z15,z0,z2,z72,z4,z5,z6])],[(0,[z0,z1,z154,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z155,z5,z6]),(0,[z0,z156,z1,z2,z4,z5,z6])],[(0,[z40,z0,z1,z18,z4,z5,z6]),(0,[z35,z1,z2,z4,z5,z157,z6]),(0,[z158,z1,z2,z4,z5,z6,z111]),(0,[z1,z2,z4,z5,z6,z159,z111]),(0,[z0,z2,z21,z4,z5,z11,z6]),(0,[z160,z0,z1,z4,z5,z22,z6])],[(0,[z0,z1,z2,z4,z5,z6,z161]),(0,[z35,z1,z2,z4,z162,z5,z6]),(0,[z163,z15,z0,z2,z4,z5,z6])],[(0,[z0,z1,z2,z164,z4,z5,z6]),(0,[z78,z1,z2,z4,z5,z14,z6]),(0,[z165,z35,z1,z2,z4,z5,z6]),(0,[z158,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z4,z29,z5,z22,z6]),(0,[z0,z1,z4,z5,z22,z6,z32]),(0,[z0,z1,z20,z4,z5,z22,z6])],[(0,[z40,z1,z139,z2,z4,z5,z6]),(0,[z0,z64,z1,z18,z4,z5,z6]),(0,[z0,z1,z2,z166,z4,z5,z6]),(0,[z0,z1,z2,z9,z7,z4,z6])]],
   [[(0,[z0,z1,z167,z2,z4,z5,z6]),(0,[z35,z88,z1,z2,z4,z5,z6]),(1,[z35,z2,z4,z5,z11,z6]),(0,[z15,z0,z2,z4,z5,z6,z30]),(0,[z0,z2,z4,z39,z5,z11,z6]),(0,[z0,z1,z168,z4,z37,z5,z6]),(0,[z145,z0,z1,z18,z4,z5,z6]),(0,[z0,z1,z20,z2,z4,z5,z22]),(0,[z0,z1,z2,z169,z4,z5,z6])],[(0,[z35,z1,z2,z130,z4,z5,z6]),(0,[z58,z0,z1,z18,z4,z5,z6]),(0,[z0,z1,z170,z2,z5,z26,z6]),(0,[z0,z1,z2,z4,z5,z6,z134]),(0,[z0,z1,z2,z171,z4,z5,z6])],[(0,[z0,z1,z172,z2,z4,z5,z6]),(0,[z65,z0,z1,z2,z4,z173,z6]),(0,[z63,z0,z1,z2,z4,z5,z6]),(0,[z0,z59,z1,z18,z4,z5,z6]),(0,[z0,z1,z2,z174,z4,z5,z6]),(0,[z0,z1,z2,z9,z5,z6,z111])],[(0,[z0,z175,z1,z2,z4,z5,z6]),(0,[z0,z176,z1,z2,z4,z5,z6]),(1,[z0,z1,z2,z177,z5,z6]),(0,[z67,z0,z1,z18,z4,z5,z6]),(0,[z0,z178,z1,z2,z4,z5,z6])],[(0,[z88,z0,z1,z2,z4,z31,z6]),(1,[z1,z2,z4,z29,z14,z6]),(0,[z15,z0,z2,z101,z4,z5,z6]),(0,[z15,z0,z1,z2,z7,z4,z6]),(0,[z0,z1,z179,z2,z4,z5,z6])],[(1,[z35,z1,z2,z5,z26,z6]),(0,[z180,z0,z2,z4,z5,z11,z6])],[(0,[z0,z1,z2,z4,z5,z6,z181]),(0,[z78,z0,z2,z4,z5,z11,z6]),(0,[z0,z1,z2,z23,z4,z31,z6]),(0,[z0,z1,z18,z182,z4,z5,z6])],[(0,[z35,z52,z1,z2,z4,z5,z6]),(0,[z35,z0,z1,z2,z4,z5,z30]),(0,[z0,z1,z2,z23,z37,z5,z6]),(0,[z0,z1,z20,z2,z155,z5,z6]),(0,[z0,z1,z2,z183,z4,z22,z6])],[(0,[z0,z1,z170,z168,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z184])],[(0,[z0,z1,z185,z2,z4,z5,z6]),(0,[z0,z1,z186,z2,z4,z5,z6]),(0,[z0,z36,z2,z4,z5,z11,z6]),(0,[z0,z1,z36,z2,z4,z31,z6]),(0,[z0,z1,z2,z4,z37,z31,z6])],[(0,[z0,z1,z2,z187,z4,z5,z6]),(0,[z0,z1,z2,z8,z4,z5,z6]),(0,[z0,z1,z188,z2,z4,z5,z6]),(0,[z0,z1,z18,z23,z4,z5,z6]),(0,[z0,z1,z189,z2,z4,z5,z6]),(0,[z0,z1,z190,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z6,z191]),(0,[z78,z0,z1,z2,z5,z26,z6]),(0,[z0,z1,z2,z4,z5,z192,z6]),(0,[z0,z1,z17,z4,z5,z22,z6]),(0,[z0,z1,z2,z9,z5,z19,z6]),(0,[z193,z0,z1,z2,z4,z5,z6])],[(0,[z0,z64,z1,z2,z7,z4,z6]),(0,[z0,z194,z1,z38,z4,z5,z6]),(1,[z0,z2,z4,z29,z11,z6]),(0,[z0,z195,z1,z2,z4,z5,z6]),(0,[z0,z1,z196,z2,z4,z5,z6])],[(0,[z0,z1,z18,z4,z37,z5,z6])],[(0,[z58,z0,z1,z2,z7,z4,z6]),(0,[z35,z1,z2,z4,z5,z11,z6]),(1,[z1,z2,z197,z4,z5,z6]),(0,[z60,z0,z1,z2,z4,z5,z6])],[(0,[z0,z198,z1,z2,z4,z5,z6]),(0,[z1,z2,z7,z4,z5,z14,z6]),(0,[z0,z1,z4,z5,z22,z6,z27]),(0,[z199,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z56,z2,z4,z31,z6])]],
   [[(0,[z88,z0,z1,z18,z4,z5,z6]),(0,[z15,z0,z1,z2,z4,z5,z11]),(0,[z0,z1,z2,z4,z200,z6,z44])],[(0,[z0,z1,z2,z4,z5,z201,z6]),(1,[z0,z1,z2,z29,z26,z6]),(0,[z110,z202,z1,z2,z4,z5,z6])],[(0,[z203,z0,z1,z2,z4,z5,z6]),(0,[z106,z1,z2,z4,z5,z14,z6]),(0,[z204,z0,z1,z2,z4,z5,z6]),(0,[z0,z105,z74,z2,z4,z5,z6]),(0,[z82,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z5,z26,z11,z6]),(0,[z0,z1,z170,z2,z75,z5,z6]),(0,[z0,z1,z2,z4,z19,z6,z27]),(0,[z0,z1,z168,z2,z5,z26,z6]),(0,[z0,z1,z2,z4,z5,z6,z32]),(0,[z199,z0,z1,z2,z9,z5,z6])],[(0,[z0,z205,z1,z2,z4,z5,z6]),(0,[z0,z1,z170,z4,z5,z19,z6]),(0,[z0,z1,z2,z206,z7,z4,z6])],[(0,[z0,z1,z2,z72,z7,z4,z6]),(0,[z0,z2,z4,z143,z5,z132,z6])],[(0,[z15,z0,z2,z4,z5,z132,z6]),(1,[z0,z1,z2,z4,z207,z6]),(0,[z0,z170,z2,z4,z5,z11,z6]),(0,[z82,z0,z1,z2,z9,z5,z6]),(1,[z0,z1,z2,z9,z5,z6])],[(0,[z0,z208,z1,z2,z4,z5,z6]),(1,[z15,z0,z2,z7,z4,z6]),(0,[z0,z194,z1,z2,z4,z5,z6]),(1,[z0,z209,z2,z4,z5,z6])],[(0,[z180,z35,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z7,z23,z4,z6])],[(0,[z0,z1,z2,z79,z4,z5,z6]),(0,[z0,z1,z25,z2,z4,z19,z6]),(0,[z0,z1,z2,z9,z31,z5,z6]),(0,[z0,z1,z2,z4,z31,z26,z6]),(1,[z0,z1,z2,z5,z210,z6])],[(1,[z0,z2,z211,z4,z5,z6]),(0,[z0,z194,z1,z2,z9,z5,z6])],[(0,[z106,z0,z2,z4,z5,z11,z6]),(0,[z15,z0,z139,z2,z4,z5,z6]),(0,[z0,z1,z212,z4,z5,z6,z30]),(1,[z1,z2,z7,z4,z14,z6]),(0,[z0,z1,z2,z213,z4,z5,z6]),(0,[z0,z1,z2,z7,z4,z22,z6])],[(0,[z0,z1,z214,z2,z4,z5,z6]),(0,[z35,z1,z55,z2,z4,z5,z6]),(0,[z35,z1,z2,z4,z143,z5,z6]),(0,[z99,z0,z172,z2,z4,z5,z6]),(0,[z110,z1,z2,z4,z5,z14,z6]),(0,[z0,z1,z2,z21,z4,z29,z6]),(0,[z0,z1,z56,z18,z4,z5,z6]),(1,[z0,z1,z5,z26,z22,z6]),(0,[z0,z1,z2,z215,z4,z5,z6]),(0,[z0,z1,z56,z2,z4,z5,z77])],[(0,[z1,z2,z130,z4,z5,z14,z6]),(0,[z0,z1,z2,z4,z216,z5,z6]),(0,[z0,z1,z2,z4,z5,z5,z6]),(0,[z0,z1,z2,z217,z4,z5,z6]),(1,[z0,z1,z4,z5,z218,z6]),(0,[z0,z1,z219,z2,z4,z5,z6]),(0,[z0,z1,z56,z220,z4,z5,z6])],[(0,[z138,z0,z1,z2,z4,z93,z6]),(0,[z0,z1,z2,z4,z5,z221,z6]),(0,[z15,z0,z2,z4,z39,z5,z6]),(0,[z0,z1,z2,z2,z4,z29,z6]),(0,[z0,z1,z222,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z223,z5,z6]),(0,[z0,z1,z2,z4,z5,z224,z6]),(0,[z0,z1,z2,z5,z210,z6,z77])],[(0,[z0,z1,z2,z2,z4,z19,z6])],[(0,[z106,z0,z1,z2,z5,z26,z6]),(0,[z0,z1,z2,z4,z225,z5,z6]),(0,[z226,z35,z1,z2,z4,z5,z6]),(0,[z65,z0,z1,z55,z4,z5,z6]),(0,[z0,z1,z18,z2,z5,z26,z6])]],
   [[(0,[z10,z48,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z130,z4,z19,z6]),(0,[z0,z59,z2,z4,z5,z132,z6]),(0,[z110,z0,z59,z1,z2,z4,z6]),(0,[z0,z1,z227,z2,z4,z5,z6])],[(0,[z0,z1,z112,z2,z5,z26,z6]),(0,[z65,z0,z1,z2,z4,z228,z6]),(0,[z229,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z230,z5,z6])],[(0,[z0,z1,z2,z9,z5,z6,z30]),(0,[z0,z231,z1,z2,z4,z5,z6]),(1,[z0,z2,z7,z4,z11,z6]),(0,[z0,z232,z1,z2,z4,z19,z6]),(0,[z0,z1,z2,z4,z5,z233,z6])],[(0,[z28,z0,z1,z2,z9,z5,z6]),(0,[z110,z0,z2,z4,z5,z11,z6]),(0,[z0,z1,z2,z4,z5,z6,z234]),(1,[z0,z1,z4,z29,z19,z6]),(0,[z0,z235,z1,z4,z5,z22,z6]),(0,[z0,z1,z2,z4,z5,z6,z27])],[(0,[z0,z1,z2,z4,z5,z236,z6]),(0,[z0,z1,z2,z5,z237,z6,z32])],[(0,[z0,z1,z2,z4,z5,z6,z238]),(0,[z0,z1,z2,z4,z239,z5,z6]),(0,[z0,z1,z240,z2,z4,z5,z6]),(0,[z63,z1,z2,z23,z4,z5,z6]),(0,[z241,z0,z1,z2,z4,z29,z6])],[(0,[z0,z1,z2,z242,z4,z5,z6]),(0,[z0,z2,z4,z5,z108,z11,z6]),(0,[z35,z1,z2,z4,z5,z14,z6]),(0,[z0,z1,z243,z2,z4,z19,z6]),(0,[z0,z1,z18,z168,z4,z5,z6])],[(0,[z0,z1,z2,z244,z4,z5,z6]),(0,[z0,z1,z2,z4,z245,z5,z6]),(0,[z100,z0,z2,z4,z5,z11,z6])],[(0,[z0,z1,z2,z5,z246,z6,z30]),(0,[z0,z1,z2,z4,z132,z19,z6]),(0,[z0,z1,z18,z4,z5,z6,z111]),(0,[z0,z2,z4,z5,z11,z11,z6]),(0,[z110,z0,z1,z2,z5,z26,z6])],[(0,[z0,z1,z2,z4,z5,z247,z6]),(0,[z0,z139,z2,z4,z5,z11,z6]),(1,[z66,z1,z2,z4,z5,z6]),(0,[z0,z248,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z249]),(0,[z0,z1,z2,z39,z5,z26,z6]),(0,[z0,z1,z2,z9,z4,z31,z6])],[(0,[z0,z1,z2,z250,z4,z5,z6]),(0,[z0,z1,z251,z2,z4,z5,z6]),(0,[z0,z1,z2,z5,z26,z14,z6]),(0,[z0,z18,z2,z4,z5,z11,z6]),(0,[z0,z1,z2,z4,z252,z19,z6])],[],[(0,[z0,z1,z2,z4,z253,z5,z6]),(0,[z0,z1,z2,z5,z26,z254,z6]),(0,[z100,z0,z1,z2,z5,z26,z6]),(0,[z0,z1,z2,z7,z4,z124,z6])],[(0,[z0,z255,z1,z2,z4,z5,z6]),(0,[z0,z1,z18,z9,z4,z5,z6]),(0,[z0,z1,z4,z5,z256,z22,z6])],[(0,[z0,z1,z2,z4,z5,z6,z257]),(0,[z0,z1,z4,z5,z108,z22,z6]),(0,[z35,z0,z2,z4,z5,z11,z6]),(0,[z15,z0,z1,z2,z4,z31,z6]),(1,[z0,z1,z18,z4,z29,z6]),(0,[z1,z20,z136,z2,z4,z5,z6])],[(0,[z1,z2,z4,z5,z19,z14,z6]),(0,[z0,z2,z4,z5,z14,z11,z6])]],
   [[(1,[z0,z258,z2,z4,z5,z6]),(0,[z1,z2,z4,z5,z14,z6,z44]),(0,[z259,z0,z2,z4,z5,z6,z32]),(0,[z0,z1,z2,z260,z4,z5,z6]),(0,[z0,z1,z137,z2,z7,z4,z6])],[(0,[z0,z1,z18,z4,z5,z19,z6]),(0,[z0,z1,z261,z2,z5,z26,z6])],[(0,[z0,z1,z262,z2,z4,z5,z6]),(0,[z15,z0,z2,z8,z4,z5,z6]),(0,[z0,z1,z2,z4,z29,z108,z6]),(0,[z0,z1,z2,z4,z263,z29,z6]),(0,[z264,z0,z1,z2,z5,z26,z6])],[(1,[z0,z1,z2,z4,z33,z6]),(0,[z35,z0,z1,z2,z5,z26,z6]),(0,[z0,z1,z265,z18,z4,z5,z6])],[(0,[z10,z0,z1,z2,z4,z29,z6]),(0,[z0,z1,z266,z2,z4,z5,z6]),(0,[z0,z1,z139,z2,z7,z4,z6]),(0,[z0,z1,z2,z4,z162,z5,z6]),(0,[z0,z1,z13,z2,z4,z5,z6]),(0,[z0,z1,z2,z21,z4,z5,z6])],[(0,[z10,z0,z1,z2,z4,z19,z6]),(0,[z0,z267,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z268,z6]),(0,[z0,z178,z2,z4,z5,z6,z77])],[(0,[z35,z58,z1,z2,z4,z5,z6]),(0,[z99,z0,z1,z2,z149,z5,z6]),(0,[z65,z0,z1,z4,z5,z22,z6])],[(0,[z48,z1,z139,z2,z4,z5,z6]),(0,[z99,z0,z1,z2,z4,z5,z30]),(0,[z0,z1,z2,z9,z5,z132,z6])],[(0,[z0,z112,z2,z4,z5,z11,z6]),(0,[z0,z48,z2,z4,z5,z11,z6]),(0,[z58,z0,z1,z2,z4,z31,z6]),(0,[z0,z1,z269,z2,z4,z5,z6]),(1,[z0,z1,z2,z4,z270,z6])],[(0,[z0,z1,z271,z2,z4,z5,z6]),(0,[z0,z1,z55,z2,z4,z29,z6]),(0,[z0,z105,z2,z23,z4,z5,z6]),(0,[z0,z2,z4,z29,z5,z11,z6]),(0,[z0,z1,z36,z2,z4,z272,z6]),(0,[z0,z273,z1,z2,z4,z19,z6]),(0,[z0,z1,z18,z4,z50,z5,z6])],[(0,[z35,z1,z2,z274,z4,z5,z6]),(0,[z0,z1,z55,z2,z4,z19,z6]),(0,[z0,z1,z2,z4,z143,z19,z6]),(0,[z15,z0,z2,z4,z5,z6,z32]),(0,[z0,z2,z4,z5,z11,z6,z275]),(0,[z0,z1,z2,z4,z31,z11,z6]),(0,[z0,z1,z2,z21,z4,z39,z6]),(0,[z0,z1,z2,z4,z31,z31,z6]),(0,[z0,z1,z2,z4,z276,z5,z6])],[(0,[z163,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z21,z4,z6,z27])],[(0,[z106,z0,z1,z2,z153,z5,z6]),(0,[z0,z105,z1,z2,z9,z5,z6]),(0,[z0,z1,z2,z7,z4,z6,z44]),(1,[z1,z116,z2,z4,z5,z6]),(0,[z0,z1,z2,z277,z4,z5,z6])],[(0,[z0,z48,z1,z2,z5,z26,z6]),(0,[z0,z278,z1,z2,z4,z5,z6]),(0,[z279,z0,z1,z2,z4,z19,z6]),(0,[z0,z1,z20,z2,z4,z5,z32]),(0,[z0,z1,z2,z7,z21,z4,z6])],[(0,[z1,z2,z72,z4,z5,z14,z6]),(0,[z0,z1,z2,z72,z4,z31,z6]),(0,[z241,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z18,z4,z31,z5,z6])],[(0,[z0,z1,z2,z4,z5,z6,z280]),(0,[z281,z15,z0,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z282,z5,z6]),(0,[z0,z1,z2,z9,z39,z5,z6]),(0,[z0,z1,z2,z4,z76,z31,z6])]],
   [[(0,[z52,z0,z1,z2,z8,z5,z6]),(0,[z35,z35,z1,z2,z4,z5,z6]),(0,[z35,z99,z1,z2,z4,z5,z6]),(0,[z0,z1,z41,z2,z4,z5,z6]),(0,[z0,z1,z2,z283,z4,z5,z6]),(1,[z15,z0,z2,z4,z31,z6]),(0,[z0,z1,z265,z2,z7,z4,z6])],[(1,[z88,z1,z2,z4,z284,z6]),(0,[z15,z0,z1,z4,z5,z22,z6]),(0,[z0,z1,z20,z2,z4,z285,z6]),(1,[z1,z2,z4,z5,z6,z286])],[(0,[z0,z1,z287,z2,z4,z5,z6]),(0,[z0,z1,z18,z72,z4,z5,z6])],[(0,[z0,z1,z288,z2,z4,z5,z6]),(0,[z0,z1,z289,z2,z4,z5,z6]),(0,[z290,z0,z1,z4,z5,z22,z6]),(1,[z0,z1,z4,z31,z22,z6]),(1,[z0,z57,z2,z4,z5,z6])],[(0,[z78,z0,z1,z2,z4,z284,z6]),(1,[z1,z291,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z292,z5,z6])],[(0,[z65,z28,z0,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z293])],[(0,[z40,z0,z1,z4,z5,z22,z6]),(0,[z52,z0,z1,z2,z4,z19,z6]),(0,[z1,z2,z4,z5,z14,z6,z294]),(0,[z0,z1,z2,z4,z295,z6,z44]),(0,[z0,z1,z2,z4,z31,z5,z77]),(1,[z296,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z260,z5,z6,z77])],[(1,[z297,z0,z2,z4,z5,z6]),(0,[z0,z1,z2,z298,z4,z5,z6]),(0,[z0,z1,z2,z4,z299,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z300]),(0,[z0,z1,z2,z75,z5,z26,z6]),(0,[z0,z1,z2,z4,z29,z22,z6]),(1,[z0,z1,z18,z4,z5,z6])],[(0,[z0,z1,z2,z7,z4,z108,z6])],[(0,[z1,z168,z2,z4,z5,z14,z6]),(0,[z301,z0,z1,z2,z4,z5,z6]),(0,[z0,z64,z1,z4,z5,z22,z6]),(0,[z15,z0,z2,z4,z230,z5,z6]),(0,[z302,z0,z1,z2,z4,z29,z6])],[(0,[z35,z106,z1,z2,z4,z5,z6]),(0,[z303,z35,z1,z2,z4,z5,z6]),(0,[z0,z2,z23,z4,z5,z11,z6]),(0,[z0,z194,z1,z2,z177,z5,z6])],[(0,[z0,z1,z2,z4,z263,z5,z6]),(0,[z58,z0,z1,z4,z5,z22,z6]),(0,[z15,z0,z2,z4,z5,z6,z27]),(0,[z1,z2,z4,z5,z6,z304,z32])],[(0,[z0,z1,z2,z4,z305,z5,z6]),(0,[z306,z0,z1,z2,z4,z5,z6]),(0,[z0,z47,z2,z4,z5,z11,z6]),(0,[z0,z59,z1,z4,z5,z22,z6]),(1,[z15,z0,z18,z4,z5,z6]),(0,[z0,z1,z2,z5,z307,z6,z111])],[(0,[z64,z1,z2,z4,z5,z14,z6]),(0,[z0,z74,z1,z2,z4,z5,z6]),(1,[z308,z1,z2,z4,z5,z6]),(0,[z0,z1,z309,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z310,z6]),(0,[z0,z1,z2,z4,z5,z252,z6]),(0,[z0,z1,z2,z5,z256,z26,z6])],[(0,[z0,z1,z2,z311,z4,z5,z6]),(0,[z0,z1,z2,z5,z108,z26,z6]),(0,[z0,z1,z2,z4,z5,z6,z312]),(0,[z0,z313,z1,z2,z4,z5,z6])]],
   [[(0,[z15,z28,z0,z2,z4,z5,z6]),(0,[z0,z74,z1,z2,z9,z5,z6]),(0,[z0,z1,z314,z2,z4,z5,z6])],[(0,[z35,z1,z170,z2,z4,z5,z6]),(0,[z0,z47,z1,z2,z5,z26,z6]),(0,[z0,z1,z2,z4,z5,z315,z6]),(1,[z158,z1,z2,z4,z5,z6])],[(0,[z110,z88,z0,z1,z2,z4,z6]),(0,[z35,z316,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z31,z14,z6]),(0,[z0,z47,z2,z4,z45,z5,z6]),(0,[z0,z1,z23,z4,z5,z22,z6]),(0,[z0,z1,z2,z4,z29,z317,z6]),(1,[z0,z1,z2,z4,z295,z6])],[(0,[z0,z318,z1,z2,z4,z5,z6])],[(0,[z0,z1,z75,z4,z5,z22,z6]),(0,[z319,z1,z25,z2,z4,z5,z6]),(1,[z0,z1,z2,z7,z4,z6])],[(0,[z28,z0,z1,z18,z4,z5,z6])],[(0,[z0,z320,z1,z2,z4,z5,z6]),(0,[z99,z1,z2,z4,z5,z14,z6]),(0,[z0,z321,z1,z2,z4,z5,z6]),(0,[z0,z1,z322,z2,z4,z5,z6])],[(0,[z52,z1,z2,z4,z93,z5,z6]),(1,[z0,z1,z2,z4,z323,z6]),(0,[z0,z1,z2,z4,z5,z324,z6]),(0,[z35,z1,z2,z4,z45,z5,z6]),(0,[z0,z325,z1,z2,z4,z5,z6])],[(0,[z28,z1,z139,z2,z4,z5,z6]),(0,[z0,z194,z1,z2,z7,z4,z6]),(0,[z0,z1,z2,z5,z26,z6,z6])],[(0,[z0,z1,z326,z2,z4,z5,z6]),(0,[z0,z1,z20,z2,z4,z327,z6])],[(0,[z88,z0,z1,z4,z5,z22,z6]),(0,[z0,z1,z25,z2,z4,z29,z6]),(1,[z0,z1,z328,z4,z5,z6])],[(0,[z0,z1,z2,z329,z4,z5,z6]),(0,[z330,z0,z1,z2,z4,z5,z6]),(1,[z0,z117,z2,z4,z5,z6])],[(1,[z78,z1,z2,z4,z108,z6]),(0,[z1,z2,z4,z5,z14,z6,z77]),(0,[z15,z0,z2,z21,z4,z5,z6]),(0,[z0,z1,z2,z9,z5,z6,z32]),(0,[z0,z1,z2,z4,z5,z6,z331])],[(0,[z0,z1,z2,z4,z5,z6,z332]),(0,[z1,z17,z2,z4,z5,z14,z6]),(1,[z0,z1,z2,z4,z173,z6]),(0,[z0,z333,z2,z4,z5,z6,z44])],[(0,[z0,z1,z139,z2,z4,z31,z6]),(0,[z99,z0,z2,z4,z5,z11,z6]),(0,[z0,z1,z2,z4,z5,z6,z334]),(0,[z0,z1,z335,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z31,z6,z336])],[(0,[z337,z0,z1,z2,z4,z5,z6]),(0,[z58,z1,z2,z8,z4,z5,z6]),(0,[z0,z1,z338,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z339,z5,z6]),(0,[z0,z1,z36,z4,z5,z22,z6]),(0,[z0,z1,z2,z4,z5,z256,z6]),(0,[z0,z340,z1,z2,z4,z5,z6]),(0,[z0,z1,z56,z2,z341,z5,z6])]],
   [[(0,[z0,z1,z2,z4,z5,z6,z342]),(0,[z0,z1,z2,z4,z5,z152,z6]),(0,[z0,z1,z343,z2,z5,z26,z6])],[(0,[z0,z2,z4,z5,z11,z6,z344]),(0,[z0,z1,z345,z2,z4,z5,z6]),(1,[z0,z1,z2,z9,z5,z44])],[(0,[z28,z0,z1,z2,z7,z4,z6]),(0,[z0,z1,z2,z130,z4,z29,z6]),(0,[z302,z0,z1,z2,z4,z5,z6]),(0,[z35,z1,z168,z2,z4,z5,z6]),(0,[z0,z1,z2,z29,z5,z26,z6]),(1,[z0,z1,z56,z2,z7,z4])],[(0,[z99,z0,z1,z2,z217,z5,z6]),(0,[z1,z2,z4,z5,z22,z14,z6]),(0,[z0,z1,z2,z4,z346,z5,z6])],[(1,[z0,z2,z4,z5,z6,z129])],[(0,[z106,z0,z347,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z348,z5,z6]),(0,[z0,z1,z2,z4,z349,z5,z6]),(1,[z15,z0,z2,z4,z5,z11]),(0,[z0,z1,z18,z4,z39,z5,z6]),(0,[z0,z1,z2,z4,z350,z6,z32]),(0,[z0,z1,z56,z4,z5,z22,z6])],[(0,[z1,z2,z130,z4,z93,z5,z6]),(0,[z0,z1,z2,z4,z5,z351,z6]),(0,[z0,z1,z2,z4,z352,z5,z6]),(0,[z0,z1,z2,z4,z5,z26,z6])],[(0,[z106,z0,z1,z2,z353,z5,z6]),(0,[z0,z1,z2,z4,z131,z5,z6]),(0,[z0,z1,z2,z354,z4,z5,z6]),(0,[z0,z1,z2,z4,z355,z5,z6]),(0,[z0,z1,z18,z222,z4,z5,z6]),(0,[z0,z1,z2,z9,z223,z5,z6]),(0,[z0,z1,z56,z190,z4,z5,z6])],[(0,[z102,z15,z0,z2,z4,z5,z6]),(0,[z0,z1,z356,z4,z5,z6,z77]),(0,[z0,z1,z2,z7,z4,z6,z77])],[(0,[z15,z0,z1,z2,z4,z5,z111]),(0,[z0,z1,z2,z4,z29,z6,z44])],[(0,[z40,z1,z2,z4,z5,z14,z6]),(0,[z0,z1,z357,z2,z4,z5,z6])],[(0,[z358,z0,z1,z2,z4,z5,z6]),(0,[z1,z2,z4,z5,z14,z6,z359]),(0,[z0,z360,z1,z2,z4,z5,z6]),(0,[z15,z0,z194,z2,z4,z5,z6])],[(0,[z99,z0,z1,z361,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z159])],[(0,[z0,z1,z2,z75,z8,z5,z6]),(0,[z0,z1,z2,z4,z5,z362,z6]),(0,[z0,z1,z363,z2,z4,z5,z6]),(0,[z0,z1,z2,z9,z5,z6,z27])],[(0,[z0,z105,z1,z18,z4,z5,z6]),(0,[z0,z2,z4,z5,z11,z6,z6])],[(0,[z364,z0,z1,z2,z4,z5,z6]),(0,[z35,z1,z18,z2,z4,z5,z6]),(0,[z0,z1,z2,z75,z45,z5,z6]),(0,[z0,z1,z2,z38,z4,z5,z6]),(0,[z0,z1,z170,z2,z4,z29,z6]),(1,[z0,z1,z2,z4,z365,z6]),(0,[z0,z1,z2,z4,z350,z5,z6])]],
   [[(0,[z0,z1,z170,z2,z4,z19,z6])],[(0,[z35,z1,z112,z2,z4,z5,z6]),(1,[z40,z1,z139,z4,z5,z6]),(0,[z366,z35,z1,z2,z4,z5,z6]),(0,[z0,z105,z2,z72,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z367]),(0,[z0,z1,z2,z4,z5,z368,z6])],[(0,[z0,z1,z2,z45,z37,z5,z6]),(1,[z0,z1,z2,z4,z369,z6]),(0,[z0,z1,z20,z2,z5,z26,z6])],[(0,[z0,z1,z2,z4,z5,z370,z6]),(0,[z0,z1,z2,z371,z4,z5,z6]),(0,[z0,z1,z25,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z372,z6]),(1,[z35,z1,z2,z4,z19,z6]),(0,[z0,z1,z4,z143,z5,z22,z6]),(0,[z0,z1,z4,z5,z22,z11,z6]),(0,[z0,z1,z2,z7,z5,z26,z6])],[(0,[z0,z1,z2,z4,z45,z29,z6]),(0,[z110,z373,z1,z2,z4,z5,z6])],[(0,[z0,z1,z374,z2,z4,z5,z6]),(0,[z375,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z157,z6]),(0,[z0,z1,z2,z4,z45,z19,z6]),(0,[z0,z1,z2,z4,z5,z6,z376])],[(0,[z0,z1,z2,z4,z5,z377,z6]),(0,[z0,z1,z2,z8,z37,z5,z6]),(0,[z0,z378,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z19,z11,z6])],[(0,[z0,z1,z2,z7,z4,z143,z6]),(0,[z379,z0,z1,z2,z4,z5,z6])],[(0,[z106,z48,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z2,z4,z5,z6]),(0,[z1,z2,z380,z4,z5,z14,z6]),(0,[z110,z0,z1,z169,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z381,z6]),(0,[z78,z0,z1,z2,z4,z19,z6]),(1,[z0,z172,z2,z4,z5,z6])],[(0,[z0,z1,z2,z130,z4,z5,z6]),(0,[z0,z105,z1,z2,z7,z4,z6]),(0,[z0,z382,z1,z2,z4,z5,z6]),(1,[z15,z0,z2,z4,z5,z111]),(1,[z0,z156,z2,z4,z5,z6]),(0,[z199,z0,z1,z2,z4,z31,z6])],[(0,[z0,z1,z2,z383,z4,z5,z6]),(1,[z0,z1,z2,z4,z228,z6])],[(0,[z0,z232,z1,z2,z4,z5,z6]),(0,[z281,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z384,z5,z6]),(0,[z0,z1,z385,z2,z4,z5,z6]),(0,[z163,z0,z1,z2,z7,z4,z6])],[(0,[z0,z1,z2,z4,z386,z5,z6]),(1,[z0,z1,z2,z4,z31,z6])],[(0,[z15,z35,z1,z2,z4,z5,z6]),(1,[z0,z1,z2,z4,z103,z6]),(0,[z387,z1,z2,z4,z5,z14,z6]),(0,[z0,z194,z1,z2,z4,z270,z6]),(0,[z0,z1,z17,z2,z5,z26,z6])]],
   [[(0,[z35,z78,z1,z2,z4,z5,z6]),(0,[z388,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z389,z4,z5,z6]),(1,[z0,z1,z4,z19,z22,z6]),(0,[z0,z1,z2,z4,z31,z6,z6])],[(0,[z0,z1,z168,z2,z4,z19,z6]),(0,[z0,z1,z185,z18,z4,z5,z6]),(0,[z0,z1,z183,z4,z5,z22,z6]),(1,[z0,z1,z2,z9,z31,z6])],[(0,[z34,z0,z1,z2,z4,z5,z6]),(1,[z1,z2,z5,z26,z14,z6]),(0,[z0,z74,z1,z18,z4,z5,z6]),(0,[z0,z194,z1,z2,z4,z31,z6]),(0,[z0,z1,z18,z4,z5,z6,z32]),(0,[z0,z1,z2,z5,z26,z22,z6]),(1,[z0,z1,z2,z4,z390,z6])],[(0,[z0,z2,z4,z5,z46,z11,z6]),(0,[z0,z1,z2,z4,z5,z391,z6])],[(0,[z0,z1,z392,z2,z4,z5,z6]),(0,[z78,z1,z2,z4,z5,z108,z6]),(0,[z0,z1,z2,z393,z4,z5,z6]),(0,[z0,z1,z4,z29,z5,z19,z6]),(0,[z0,z195,z1,z18,z4,z5,z6])],[(0,[z1,z2,z8,z4,z5,z14,z6]),(0,[z0,z1,z2,z394,z4,z5,z6]),(0,[z0,z1,z2,z4,z173,z5,z6])],[(0,[z0,z395,z1,z2,z4,z5,z6]),(0,[z0,z64,z1,z2,z21,z4,z6]),(0,[z0,z1,z17,z168,z4,z5,z6]),(0,[z0,z1,z2,z396,z4,z5,z6]),(0,[z0,z1,z4,z5,z152,z6,z44])],[(1,[z2,z4,z5,z14,z11,z6]),(0,[z397,z0,z2,z4,z5,z11,z6]),(0,[z0,z1,z2,z7,z4,z37,z6]),(0,[z0,z1,z2,z9,z171,z5,z6]),(0,[z0,z1,z398,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z399,z6]),(0,[z52,z0,z1,z2,z4,z29,z6]),(0,[z0,z1,z2,z4,z5,z11,z6]),(0,[z0,z1,z2,z4,z5,z6,z400])],[(0,[z0,z316,z1,z2,z4,z5,z6]),(0,[z0,z1,z401,z2,z4,z5,z6]),(0,[z0,z59,z1,z2,z21,z4,z6]),(1,[z0,z1,z2,z4,z402,z6]),(1,[z0,z1,z18,z7,z4,z6])],[(0,[z0,z1,z2,z4,z403,z5,z6]),(1,[z0,z2,z5,z26,z11,z6])],[(0,[z0,z404,z1,z2,z4,z5,z6]),(0,[z0,z1,z18,z4,z5,z6,z30]),(0,[z1,z2,z4,z5,z14,z6,z111]),(0,[z1,z2,z4,z31,z5,z14,z6]),(0,[z0,z1,z405,z2,z4,z5,z6]),(1,[z0,z1,z220,z4,z5,z6]),(1,[z0,z1,z2,z341,z5,z6])],[(0,[z28,z0,z1,z2,z4,z31,z6]),(0,[z58,z88,z1,z2,z4,z5,z6]),(0,[z0,z1,z4,z5,z22,z14,z6]),(0,[z0,z105,z2,z4,z5,z132,z6]),(0,[z0,z1,z2,z4,z26,z19,z6])],[(0,[z0,z1,z2,z4,z284,z19,z6]),(0,[z35,z65,z1,z2,z4,z5,z6]),(0,[z0,z194,z1,z2,z4,z402,z6]),(0,[z0,z1,z2,z183,z4,z19,z6]),(1,[z0,z1,z18,z9,z5,z6])],[(0,[z106,z0,z1,z2,z4,z19,z6]),(0,[z0,z1,z2,z406,z4,z5,z6]),(0,[z15,z0,z59,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z407]),(0,[z15,z0,z2,z4,z5,z26,z6]),(0,[z0,z194,z1,z18,z4,z5,z6]),(0,[z0,z1,z18,z2,z4,z19,z6]),(0,[z0,z1,z405,z2,z9,z5,z6])],[(0,[z0,z1,z112,z2,z4,z29,z6]),(0,[z0,z1,z2,z4,z19,z14,z6]),(0,[z0,z74,z1,z2,z7,z4,z6]),(0,[z0,z1,z2,z4,z5,z6,z408]),(0,[z194,z1,z291,z2,z4,z5,z6]),(0,[z0,z2,z75,z4,z5,z11,z6]),(0,[z0,z409,z1,z2,z4,z5,z6]),(1,[z0,z313,z2,z4,z5,z6])]],
   [[(0,[z10,z0,z1,z2,z4,z5,z6]),(0,[z410,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z112,z2,z4,z19,z6]),(0,[z0,z1,z2,z4,z270,z5,z6]),(0,[z0,z411,z1,z2,z4,z5,z6]),(0,[z0,z1,z7,z4,z5,z22,z6])],[(0,[z0,z1,z4,z5,z412,z6,z30]),(0,[z0,z413,z1,z2,z4,z5,z6]),(0,[z0,z1,z17,z4,z5,z19,z6]),(1,[z0,z1,z4,z5,z22,z6])],[(0,[z0,z414,z1,z2,z4,z5,z6]),(1,[z0,z64,z2,z4,z143,z6]),(1,[z0,z1,z2,z166,z5,z6])],[(0,[z10,z0,z1,z2,z9,z5,z6]),(0,[z0,z2,z23,z4,z45,z5,z6]),(0,[z0,z1,z2,z4,z5,z402,z6])],[(0,[z0,z415,z1,z2,z4,z5,z6]),(0,[z0,z273,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z7,z277,z4,z6])],[(0,[z106,z0,z1,z139,z4,z5,z6]),(0,[z416,z0,z1,z2,z4,z5,z6]),(0,[z0,z2,z130,z4,z5,z11,z6]),(0,[z0,z1,z18,z139,z4,z5,z6]),(1,[z0,z1,z2,z149,z5,z6]),(0,[z0,z1,z55,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z143,z5,z6]),(0,[z0,z1,z2,z4,z29,z6,z77]),(0,[z0,z1,z2,z4,z121,z31,z6])],[(0,[z417,z0,z1,z2,z4,z5,z6]),(1,[z15,z0,z4,z5,z22,z6]),(0,[z0,z202,z1,z2,z4,z5,z6])],[(0,[z88,z0,z1,z2,z21,z4,z6]),(0,[z0,z1,z2,z4,z29,z284,z6]),(0,[z35,z1,z2,z4,z5,z6,z6]),(0,[z35,z1,z2,z75,z4,z5,z6]),(0,[z110,z0,z1,z2,z4,z19,z6]),(0,[z373,z0,z1,z2,z4,z5,z6])],[(0,[z0,z1,z418,z2,z4,z5,z6]),(1,[z0,z1,z2,z79,z4,z6]),(0,[z0,z1,z419,z2,z4,z5,z6]),(0,[z0,z1,z55,z2,z9,z5,z6]),(0,[z0,z56,z2,z4,z5,z11,z6]),(1,[z0,z1,z4,z37,z19,z6]),(0,[z279,z0,z1,z2,z4,z5,z6])],[(1,[z0,z1,z4,z5,z412,z6]),(0,[z1,z2,z4,z45,z5,z14,z6]),(0,[z0,z1,z2,z4,z5,z6,z420]),(1,[z0,z1,z2,z4,z50,z6])],[(0,[z0,z1,z2,z4,z421,z5,z6]),(0,[z110,z0,z64,z1,z2,z4,z6]),(0,[z100,z0,z1,z2,z4,z29,z6]),(1,[z0,z1,z2,z155,z5,z6]),(0,[z0,z1,z2,z4,z123,z22,z6]),(0,[z0,z333,z1,z2,z4,z5,z6])],[(0,[z15,z0,z25,z2,z4,z5,z6]),(0,[z100,z0,z1,z2,z4,z19,z6]),(1,[z61,z1,z2,z4,z5,z6]),(0,[z0,z313,z56,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z422,z6]),(1,[z15,z2,z4,z5,z14,z6]),(0,[z0,z1,z2,z423,z4,z5,z6]),(0,[z0,z185,z2,z4,z5,z11,z6])],[(0,[z10,z0,z105,z2,z4,z5,z6]),(0,[z424,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z130,z4,z5,z22,z6]),(0,[z65,z1,z2,z4,z5,z14,z6])],[(0,[z52,z0,z1,z2,z93,z5,z6]),(0,[z1,z2,z4,z284,z5,z14,z6]),(0,[z1,z25,z2,z4,z5,z14,z6]),(0,[z0,z1,z36,z2,z4,z339,z6]),(0,[z0,z1,z2,z166,z5,z6,z32])],[(0,[z28,z0,z1,z4,z5,z22,z6]),(0,[z0,z1,z2,z4,z425,z5,z6])]],
   [[(0,[z0,z1,z2,z4,z5,z14,z6]),(0,[z66,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z18,z4,z5,z132,z6])],[(0,[z35,z47,z1,z2,z4,z5,z6])],[(0,[z88,z0,z1,z2,z4,z108,z6]),(0,[z0,z1,z426,z2,z4,z5,z6]),(0,[z35,z0,z1,z2,z4,z19,z6]),(0,[z0,z1,z2,z4,z5,z254,z6])],[(0,[z15,z0,z2,z130,z4,z5,z6]),(0,[z0,z1,z2,z427,z4,z5,z6])],[(1,[z0,z1,z2,z4,z428,z6]),(0,[z0,z1,z2,z5,z26,z6,z44])],[(0,[z65,z0,z2,z4,z5,z11,z6]),(0,[z0,z1,z429,z2,z4,z5,z6]),(0,[z0,z105,z1,z2,z4,z31,z6]),(0,[z0,z1,z2,z4,z29,z143,z6]),(0,[z0,z1,z2,z4,z430,z29,z6]),(0,[z0,z1,z4,z5,z22,z431,z6])],[(0,[z0,z432,z1,z2,z4,z5,z6]),(1,[z15,z35,z2,z4,z5,z6]),(0,[z99,z0,z1,z2,z5,z26,z6]),(0,[z102,z0,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z323,z5,z6]),(1,[z58,z1,z2,z8,z5,z6]),(0,[z0,z1,z361,z2,z4,z5,z6]),(0,[z1,z2,z4,z5,z132,z14,z6]),(0,[z0,z194,z1,z2,z4,z5,z11]),(1,[z0,z1,z2,z433,z4,z6]),(0,[z366,z0,z1,z2,z5,z26,z6])],[(0,[z297,z0,z2,z130,z4,z5,z6]),(0,[z0,z1,z434,z2,z4,z5,z6]),(0,[z15,z1,z2,z4,z5,z14,z6]),(0,[z0,z1,z2,z4,z435,z19,z6])],[(0,[z65,z0,z1,z2,z348,z5,z6]),(0,[z0,z1,z2,z4,z436,z5,z6]),(0,[z0,z1,z437,z2,z4,z5,z6])],[(1,[z1,z2,z4,z31,z14,z6]),(0,[z65,z0,z1,z2,z5,z26,z6]),(0,[z0,z1,z2,z4,z438,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z304])],[(0,[z0,z2,z206,z4,z5,z11,z6]),(0,[z0,z1,z2,z439,z4,z5,z6])],[(0,[z0,z48,z1,z2,z4,z19,z6]),(0,[z35,z1,z2,z4,z5,z108,z6]),(0,[z0,z1,z2,z433,z4,z29,z6]),(0,[z0,z1,z266,z18,z4,z5,z6]),(0,[z440,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z336]),(0,[z0,z1,z357,z2,z7,z4,z6])],[(0,[z0,z441,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z7,z4,z284,z6]),(0,[z0,z1,z56,z2,z276,z5,z6])],[(0,[z0,z442,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z353,z5,z6]),(0,[z35,z1,z2,z4,z29,z5,z6]),(1,[z0,z1,z2,z4,z272,z6]),(1,[z1,z322,z2,z4,z5,z6])],[(1,[z0,z59,z2,z4,z132,z6]),(0,[z0,z2,z4,z143,z5,z11,z6])]],
   [[(0,[z0,z413,z1,z2,z4,z45,z6]),(0,[z15,z0,z2,z4,z5,z11,z6]),(0,[z0,z1,z4,z5,z19,z22,z6]),(0,[z0,z1,z2,z9,z5,z26,z6])],[(0,[z35,z1,z2,z4,z284,z5,z6])],[(0,[z58,z1,z2,z4,z5,z14,z6]),(0,[z0,z1,z2,z4,z5,z246,z6]),(1,[z0,z2,z4,z31,z11,z6]),(0,[z0,z1,z2,z4,z5,z6,z443])],[(0,[z35,z1,z2,z4,z93,z5,z6]),(0,[z0,z1,z2,z4,z207,z6,z111]),(0,[z0,z1,z444,z2,z4,z5,z6]),(1,[z0,z1,z18,z4,z31,z6])],[(0,[z0,z1,z139,z4,z5,z22,z6]),(0,[z0,z1,z2,z4,z445,z5,z6]),(0,[z0,z1,z2,z274,z4,z5,z6]),(0,[z0,z2,z4,z5,z310,z11,z6])],[(0,[z40,z1,z112,z2,z4,z5,z6]),(0,[z40,z0,z2,z4,z5,z11,z6]),(0,[z15,z0,z1,z2,z5,z26,z6]),(0,[z0,z1,z2,z75,z4,z29,z6])],[(1,[z35,z1,z2,z4,z29,z6]),(0,[z0,z1,z75,z4,z37,z5,z6]),(0,[z0,z1,z2,z75,z4,z19,z6])],[(0,[z0,z1,z446,z2,z4,z5,z6]),(1,[z0,z1,z2,z31,z26,z6])],[(0,[z0,z105,z1,z4,z5,z22,z6]),(0,[z0,z64,z2,z4,z5,z11,z6]),(0,[z100,z15,z0,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z272,z6])],[(0,[z0,z1,z2,z8,z4,z31,z6]),(0,[z0,z74,z1,z2,z4,z31,z6]),(0,[z308,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z431,z6]),(0,[z0,z1,z25,z2,z9,z5,z6]),(0,[z0,z1,z447,z2,z4,z5,z6]),(0,[z0,z1,z2,z5,z80,z26,z6])],[(0,[z40,z0,z1,z2,z5,z26,z6]),(0,[z58,z0,z2,z4,z5,z11,z6]),(0,[z0,z2,z4,z45,z5,z132,z6]),(0,[z0,z2,z4,z5,z11,z6,z44]),(0,[z0,z1,z4,z5,z22,z6,z6])],[(0,[z0,z1,z2,z4,z5,z6,z448]),(1,[z35,z1,z2,z4,z5,z14]),(0,[z0,z1,z212,z2,z4,z5,z6]),(1,[z99,z1,z2,z4,z5,z14]),(0,[z0,z449,z1,z2,z4,z5,z6]),(0,[z0,z59,z2,z4,z5,z11,z6]),(0,[z0,z1,z2,z4,z450,z19,z6])],[(0,[z78,z0,z1,z2,z4,z29,z6]),(0,[z0,z47,z1,z2,z45,z5,z6]),(0,[z0,z1,z2,z4,z5,z365,z6]),(0,[z0,z1,z4,z5,z310,z22,z6]),(1,[z0,z1,z2,z4,z200,z6])],[(0,[z0,z1,z18,z8,z4,z5,z6]),(0,[z15,z0,z55,z2,z4,z5,z6]),(0,[z0,z64,z1,z2,z5,z26,z6]),(0,[z15,z0,z2,z4,z143,z5,z6]),(0,[z0,z194,z1,z2,z4,z5,z111]),(0,[z0,z1,z2,z4,z5,z6,z451]),(0,[z0,z1,z2,z341,z4,z5,z6])],[(0,[z0,z452,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z430,z5,z6])],[(0,[z0,z1,z2,z4,z135,z5,z6]),(0,[z0,z1,z25,z2,z4,z5,z44])]],
   [[(0,[z15,z88,z0,z2,z4,z5,z6]),(0,[z0,z47,z1,z2,z4,z19,z6]),(0,[z0,z59,z1,z2,z5,z26,z6])],[(0,[z0,z1,z2,z130,z9,z5,z6]),(0,[z88,z1,z2,z4,z5,z14,z6]),(0,[z35,z1,z2,z4,z5,z22,z6]),(0,[z0,z1,z2,z4,z5,z6,z344]),(0,[z0,z1,z36,z4,z37,z5,z6])],[(0,[z58,z40,z1,z2,z4,z5,z6]),(0,[z35,z1,z20,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z453,z5,z6]),(0,[z0,z454,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z68]),(0,[z0,z85,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z31,z455,z6])],[(0,[z0,z1,z2,z4,z456,z5,z6]),(0,[z0,z457,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z458]),(0,[z106,z0,z1,z2,z4,z148,z6]),(0,[z0,z1,z168,z2,z4,z29,z6])],[(0,[z35,z1,z2,z7,z4,z5,z6]),(0,[z0,z1,z2,z75,z23,z5,z6]),(1,[z1,z2,z4,z5,z6,z159]),(0,[z0,z1,z2,z4,z29,z6,z111]),(0,[z0,z1,z243,z2,z4,z5,z6])],[(1,[z0,z1,z2,z4,z459,z6]),(0,[z0,z64,z2,z4,z143,z5,z6]),(0,[z0,z1,z2,z433,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z237,z6])],[(0,[z0,z1,z2,z4,z5,z218,z6]),(0,[z0,z1,z460,z2,z4,z19,z6]),(0,[z0,z1,z2,z4,z5,z461,z6])],[(0,[z1,z2,z4,z37,z5,z14,z6]),(1,[z0,z1,z2,z4,z462,z6]),(0,[z0,z1,z2,z4,z5,z463,z6])],[(0,[z15,z0,z2,z4,z5,z14,z6]),(0,[z0,z1,z2,z464,z4,z5,z6]),(1,[z0,z314,z2,z4,z5,z6]),(0,[z34,z0,z1,z2,z9,z5,z6])],[(0,[z88,z0,z2,z4,z5,z11,z6]),(0,[z0,z1,z2,z4,z5,z228,z6]),(1,[z0,z1,z2,z183,z4,z6]),(0,[z0,z1,z2,z9,z4,z5,z26])],[(0,[z0,z1,z2,z4,z465,z5,z6]),(0,[z0,z1,z18,z170,z4,z5,z6]),(0,[z0,z2,z4,z5,z6,z129,z44])],[(0,[z0,z1,z2,z75,z93,z5,z6]),(0,[z0,z2,z7,z4,z5,z11,z6]),(0,[z0,z1,z170,z2,z4,z5,z6]),(1,[z0,z466,z2,z4,z5,z6]),(0,[z110,z0,z1,z2,z21,z5,z6])],[(0,[z0,z1,z2,z4,z5,z103,z6]),(0,[z0,z74,z1,z4,z5,z22,z6]),(1,[z0,z1,z437,z4,z5,z6]),(0,[z0,z1,z2,z4,z31,z6,z44])],[(0,[z467,z0,z1,z2,z4,z5,z6]),(0,[z468,z0,z1,z2,z4,z5,z6]),(0,[z65,z0,z1,z72,z4,z5,z6]),(0,[z0,z1,z2,z4,z29,z19,z6]),(0,[z0,z1,z469,z2,z4,z5,z6])],[(1,[z138,z0,z1,z2,z4,z6]),(0,[z0,z1,z2,z470,z4,z5,z6]),(0,[z0,z1,z2,z4,z471,z5,z6]),(0,[z88,z0,z1,z2,z5,z26,z6]),(0,[z0,z1,z2,z4,z5,z6,z6]),(0,[z0,z47,z1,z2,z23,z5,z6]),(0,[z0,z1,z170,z2,z9,z5,z6]),(0,[z0,z472,z1,z2,z4,z5,z6])],[(1,[z35,z1,z2,z4,z5,z6]),(0,[z1,z2,z4,z5,z14,z6,z473]),(0,[z0,z1,z474,z2,z4,z5,z6]),(0,[z0,z1,z475,z2,z4,z5,z6]),(0,[z0,z1,z476,z2,z4,z5,z6]),(1,[z0,z333,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z390,z6])]],
   [[(0,[z35,z48,z1,z2,z4,z5,z6]),(0,[z106,z0,z1,z2,z4,z29,z6]),(0,[z58,z1,z2,z130,z4,z5,z6]),(0,[z0,z1,z2,z4,z477,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z478]),(0,[z0,z1,z2,z23,z5,z26,z6]),(0,[z0,z1,z2,z4,z479,z19,z6]),(0,[z0,z1,z18,z2,z4,z29,z6]),(0,[z0,z1,z2,z5,z26,z6,z77])],[(0,[z0,z1,z2,z4,z93,z29,z6]),(0,[z0,z1,z2,z4,z45,z5,z6]),(0,[z0,z1,z4,z5,z22,z480,z6]),(0,[z0,z1,z481,z2,z4,z5,z6]),(0,[z0,z1,z2,z5,z26,z482,z6])],[(0,[z10,z0,z1,z2,z7,z4,z6]),(0,[z0,z1,z2,z4,z93,z19,z6]),(0,[z110,z78,z0,z1,z2,z4,z6]),(0,[z99,z0,z1,z2,z4,z19,z6]),(0,[z0,z1,z2,z9,z5,z11,z6]),(1,[z0,z1,z17,z4,z19,z6]),(0,[z0,z1,z2,z4,z483,z5,z6])],[(0,[z0,z2,z211,z130,z4,z5,z6]),(0,[z0,z1,z2,z4,z323,z93,z6]),(0,[z0,z1,z36,z2,z5,z26,z6]),(0,[z0,z1,z484,z2,z4,z5,z6])],[(0,[z180,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z19,z485,z6]),(1,[z0,z1,z2,z4,z285,z6]),(0,[z0,z1,z2,z4,z5,z6,z486]),(0,[z0,z156,z25,z2,z4,z5,z6])],[(0,[z0,z1,z487,z2,z4,z5,z6]),(0,[z78,z0,z1,z2,z4,z5,z6])],[(1,[z52,z1,z2,z93,z5,z6]),(0,[z0,z1,z2,z4,z488,z6,z30]),(0,[z0,z1,z489,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z19,z6,z490]),(0,[z0,z1,z18,z4,z5,z6,z27]),(1,[z0,z1,z190,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z491,z6]),(0,[z0,z1,z55,z2,z7,z4,z6])],[(0,[z0,z1,z2,z4,z31,z108,z6]),(0,[z0,z1,z2,z143,z5,z26,z6]),(0,[z0,z194,z1,z4,z5,z22,z6]),(1,[z0,z1,z2,z4,z492,z6]),(0,[z0,z1,z2,z4,z141,z5,z6])],[(1,[z0,z74,z55,z4,z5,z6]),(0,[z110,z0,z1,z2,z4,z29,z6]),(0,[z0,z1,z2,z9,z7,z5,z6]),(0,[z0,z1,z56,z2,z5,z26,z6]),(1,[z0,z1,z2,z276,z5,z6])],[(0,[z1,z2,z4,z121,z5,z14,z6]),(0,[z0,z1,z2,z7,z4,z6,z111]),(0,[z0,z1,z493,z2,z4,z5,z6])],[(1,[z0,z1,z2,z4,z450,z6]),(1,[z0,z1,z9,z5,z22,z6])],[(0,[z35,z110,z1,z2,z4,z5,z6]),(0,[z0,z494,z1,z2,z4,z5,z6]),(0,[z0,z1,z168,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z495,z29,z6])],[(0,[z0,z1,z2,z4,z5,z6,z275])],[(0,[z0,z496,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z497,z4,z5,z6]),(1,[z0,z1,z2,z406,z5,z6]),(0,[z0,z1,z2,z9,z143,z5,z6]),(0,[z0,z1,z2,z4,z5,z498,z6]),(0,[z499,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z25,z2,z4,z31,z6])]],
   [[(0,[z0,z1,z500,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z19,z501,z6])],[(0,[z226,z15,z0,z2,z4,z5,z6]),(0,[z0,z1,z20,z2,z4,z19,z6])],[(0,[z0,z1,z2,z7,z4,z29,z6])],[(0,[z0,z1,z2,z4,z5,z6,z502]),(0,[z35,z1,z2,z4,z5,z6,z44]),(0,[z0,z1,z2,z4,z5,z503,z6]),(0,[z0,z1,z2,z7,z4,z19,z6]),(0,[z0,z1,z2,z4,z317,z5,z6]),(0,[z0,z1,z2,z21,z4,z31,z6]),(0,[z1,z2,z4,z5,z6,z286,z44])],[(0,[z52,z0,z1,z2,z4,z5,z6]),(0,[z35,z0,z1,z2,z4,z29,z6]),(0,[z0,z1,z2,z4,z29,z6,z30]),(1,[z1,z4,z5,z22,z14,z6]),(0,[z0,z504,z1,z2,z4,z5,z6]),(0,[z0,z1,z36,z2,z75,z5,z6])],[(0,[z48,z1,z2,z4,z5,z14,z6]),(0,[z1,z266,z2,z4,z5,z14,z6]),(0,[z1,z2,z4,z5,z14,z6,z32]),(0,[z0,z1,z2,z4,z5,z485,z6]),(0,[z0,z1,z2,z4,z369,z5,z6]),(0,[z0,z1,z2,z4,z5,z480,z6])],[(0,[z0,z2,z4,z5,z11,z6,z77]),(0,[z296,z1,z2,z4,z5,z6,z77])],[(0,[z52,z0,z1,z2,z9,z5,z6]),(0,[z35,z1,z2,z505,z4,z5,z6]),(1,[z1,z2,z4,z19,z14,z6]),(0,[z0,z1,z2,z4,z19,z22,z6]),(1,[z0,z1,z18,z4,z365,z6]),(0,[z0,z1,z18,z21,z4,z5,z6]),(0,[z0,z1,z2,z506,z5,z26,z6])],[(0,[z0,z1,z507,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z284,z5,z6]),(0,[z0,z508,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z479,z6]),(0,[z0,z1,z2,z183,z4,z5,z6])],[(0,[z106,z0,z1,z2,z4,z5,z6]),(0,[z35,z0,z1,z2,z4,z5,z14]),(0,[z0,z1,z18,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z428,z6,z32]),(0,[z281,z0,z1,z2,z4,z31,z6])],[(0,[z0,z1,z2,z9,z5,z14,z6]),(0,[z0,z1,z2,z9,z215,z5,z6]),(0,[z0,z1,z2,z509,z4,z5,z6])],[(0,[z0,z1,z112,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z108,z19,z6]),(0,[z0,z2,z4,z5,z19,z11,z6]),(0,[z0,z1,z2,z4,z506,z5,z6])],[(0,[z106,z0,z71,z2,z4,z5,z6]),(0,[z127,z0,z1,z2,z4,z5,z6]),(0,[z510,z0,z1,z2,z4,z5,z6]),(1,[z0,z4,z5,z22,z11,z6]),(1,[z0,z1,z2,z4,z327,z6])],[(0,[z99,z0,z84,z2,z4,z5,z6]),(0,[z511,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z31,z22,z6])],[(0,[z0,z1,z512,z2,z4,z5,z6]),(0,[z0,z1,z112,z2,z9,z5,z6]),(0,[z0,z48,z1,z2,z4,z29,z6]),(0,[z1,z2,z4,z5,z14,z6,z30]),(0,[z513,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z17,z2,z4,z19,z6])],[(0,[z0,z1,z514,z2,z4,z5,z6]),(0,[z0,z1,z2,z515,z4,z5,z6]),(1,[z0,z2,z4,z19,z11,z6]),(0,[z0,z1,z2,z516,z4,z5,z6])]],
   [[(0,[z35,z10,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z501,z6]),(0,[z0,z1,z2,z7,z4,z6,z32])],[(0,[z110,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z220,z4,z5,z6])],[(0,[z15,z0,z170,z2,z4,z5,z6]),(1,[z0,z1,z168,z4,z29,z6]),(0,[z0,z1,z2,z4,z428,z5,z6])],[(0,[z0,z1,z2,z4,z5,z517,z6]),(0,[z1,z2,z4,z93,z5,z14,z6])],[(0,[z147,z0,z1,z2,z4,z5,z6]),(0,[z0,z518,z1,z2,z4,z5,z6]),(1,[z0,z1,z519,z4,z5,z6]),(0,[z0,z1,z170,z2,z37,z5,z6])],[(0,[z100,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z520,z4,z5,z6]),(0,[z15,z40,z0,z2,z4,z5,z6]),(0,[z15,z58,z0,z2,z4,z5,z6]),(0,[z99,z0,z1,z2,z4,z477,z6]),(0,[z1,z2,z4,z5,z14,z6,z27]),(1,[z65,z0,z72,z4,z5,z6]),(0,[z15,z0,z2,z4,z5,z6,z6]),(1,[z0,z1,z36,z37,z5,z6]),(1,[z0,z1,z2,z4,z31,z77])],[(0,[z521,z0,z1,z2,z4,z5,z6]),(0,[z40,z1,z2,z4,z93,z5,z6]),(0,[z0,z1,z522,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z523,z5,z6]),(1,[z1,z2,z4,z5,z14,z6]),(1,[z0,z1,z2,z4,z488,z6]),(0,[z0,z74,z1,z55,z4,z5,z6]),(0,[z110,z0,z85,z2,z4,z5,z6]),(0,[z110,z0,z1,z2,z4,z39,z6]),(0,[z0,z1,z25,z2,z7,z4,z6]),(0,[z0,z1,z2,z7,z524,z4,z6])],[(0,[z42,z0,z1,z2,z4,z5,z6]),(0,[z15,z0,z2,z4,z45,z5,z6]),(0,[z0,z1,z2,z4,z29,z132,z6]),(0,[z110,z0,z1,z2,z4,z6,z27]),(0,[z0,z1,z2,z21,z39,z5,z6]),(0,[z100,z0,z1,z2,z9,z5,z6])],[(0,[z0,z1,z2,z4,z5,z525,z6]),(0,[z0,z1,z2,z7,z4,z6,z30]),(0,[z0,z2,z72,z4,z5,z11,z6])],[(0,[z0,z1,z261,z2,z4,z5,z6])],[(0,[z10,z0,z1,z2,z4,z31,z6]),(0,[z160,z15,z0,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z526]),(0,[z264,z0,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z527,z5,z6]),(0,[z35,z0,z1,z2,z4,z5,z6]),(0,[z1,z2,z4,z5,z528,z14,z6]),(0,[z1,z2,z9,z4,z5,z14,z6]),(0,[z0,z1,z2,z5,z26,z529,z6])],[(0,[z0,z258,z1,z2,z4,z5,z6]),(0,[z165,z0,z1,z2,z4,z5,z6]),(0,[z530,z0,z1,z2,z4,z5,z6]),(1,[z0,z1,z2,z7,z4,z31]),(1,[z0,z178,z2,z4,z5,z6])],[(0,[z15,z0,z255,z2,z4,z5,z6]),(1,[z0,z398,z2,z4,z5,z6]),(1,[z0,z1,z4,z5,z531,z6])]],
   [[(0,[z0,z1,z2,z130,z7,z4,z6]),(0,[z35,z1,z2,z9,z4,z5,z6]),(0,[z15,z35,z0,z2,z4,z5,z6]),(0,[z15,z99,z0,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z532]),(1,[z0,z2,z4,z5,z11,z6]),(1,[z0,z1,z2,z4,z124,z6])],[(0,[z0,z1,z2,z4,z5,z6,z533]),(0,[z388,z0,z2,z4,z5,z6,z30]),(0,[z0,z1,z55,z2,z4,z31,z6]),(0,[z0,z64,z2,z4,z45,z5,z6]),(0,[z0,z1,z2,z4,z5,z534,z6]),(0,[z0,z1,z2,z7,z4,z39,z6])],[(0,[z58,z0,z1,z2,z5,z26,z6]),(0,[z0,z1,z72,z4,z5,z22,z6]),(0,[z0,z47,z1,z2,z4,z29,z6]),(1,[z1,z2,z4,z5,z6,z304]),(0,[z0,z1,z20,z2,z439,z5,z6]),(0,[z535,z1,z2,z4,z5,z6,z44])],[(0,[z0,z1,z2,z113,z4,z5,z6])],[(0,[z0,z1,z536,z2,z4,z5,z6]),(0,[z0,z64,z1,z2,z4,z143,z6]),(0,[z15,z0,z168,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z307,z6]),(0,[z0,z1,z2,z9,z75,z5,z6]),(0,[z537,z0,z1,z2,z4,z5,z6])],[(1,[z0,z1,z2,z217,z5,z6]),(0,[z0,z1,z18,z4,z143,z5,z6]),(0,[z0,z168,z2,z4,z5,z11,z6]),(1,[z0,z1,z2,z5,z26,z6]),(0,[z0,z1,z2,z4,z295,z5,z6])],[(0,[z538,z0,z1,z2,z4,z5,z6]),(0,[z28,z1,z2,z4,z5,z14,z6]),(0,[z0,z1,z8,z4,z5,z22,z6]),(0,[z0,z1,z2,z539,z4,z5,z6]),(0,[z0,z1,z2,z540,z4,z5,z6]),(0,[z0,z1,z4,z5,z22,z6,z44]),(1,[z0,z1,z2,z4,z455,z6])],[(0,[z0,z48,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z541]),(0,[z88,z0,z1,z2,z4,z284,z6]),(0,[z0,z59,z1,z2,z4,z143,z6])],[(0,[z10,z0,z1,z18,z4,z5,z6]),(0,[z0,z1,z2,z72,z5,z26,z6]),(0,[z0,z1,z2,z542,z4,z5,z6]),(0,[z15,z0,z64,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z31,z143,z6])],[(0,[z88,z1,z2,z4,z284,z5,z6]),(0,[z543,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z544]),(0,[z0,z1,z2,z4,z19,z6,z44])],[(0,[z15,z106,z0,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z545]),(0,[z15,z52,z0,z2,z4,z5,z6]),(1,[z15,z0,z2,z5,z26,z6]),(0,[z0,z1,z447,z25,z4,z5,z6])],[(0,[z88,z1,z2,z4,z93,z5,z6]),(0,[z0,z1,z546,z2,z4,z5,z6]),(0,[z1,z2,z4,z5,z26,z14,z6]),(1,[z0,z1,z18,z4,z5,z22]),(0,[z0,z1,z2,z4,z5,z547,z6])],[(0,[z0,z1,z18,z20,z4,z5,z6]),(0,[z0,z1,z4,z31,z5,z22,z6])],[(0,[z0,z1,z2,z548,z4,z5,z6]),(0,[z35,z64,z1,z2,z4,z5,z6]),(0,[z0,z1,z170,z2,z7,z4,z6])],[(0,[z28,z0,z2,z4,z5,z11,z6]),(0,[z0,z549,z1,z2,z4,z5,z6]),(1,[z0,z1,z361,z4,z5,z6]),(0,[z0,z550,z1,z2,z4,z5,z6]),(0,[z0,z92,z1,z2,z5,z26,z6])],[(0,[z0,z1,z2,z4,z5,z551,z6]),(0,[z35,z1,z2,z4,z5,z6,z77]),(0,[z0,z1,z2,z7,z4,z132,z6]),(0,[z0,z1,z2,z4,z29,z29,z6]),(0,[z0,z1,z2,z7,z4,z31,z5])]],
   [[(0,[z0,z1,z2,z93,z37,z5,z6]),(0,[z15,z0,z2,z4,z284,z5,z6]),(0,[z35,z59,z1,z2,z4,z5,z6]),(0,[z0,z1,z18,z4,z5,z14,z6]),(0,[z0,z1,z552,z2,z4,z5,z6])],[(0,[z15,z0,z18,z2,z4,z5,z6]),(0,[z0,z1,z2,z75,z4,z5,z6]),(1,[z0,z1,z18,z4,z50,z6])],[(0,[z1,z2,z8,z4,z93,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z553]),(0,[z35,z1,z17,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z120]),(0,[z0,z1,z2,z4,z200,z5,z6])],[(0,[z28,z0,z1,z2,z5,z26,z6]),(0,[z15,z0,z112,z2,z4,z5,z6]),(0,[z554,z0,z1,z2,z4,z5,z6]),(0,[z0,z59,z64,z2,z4,z5,z6]),(1,[z0,z1,z2,z4,z339,z6])],[(0,[z99,z0,z1,z2,z4,z29,z6]),(0,[z0,z1,z2,z4,z5,z462,z6]),(0,[z0,z555,z1,z2,z4,z5,z6])],[(0,[z556,z0,z1,z2,z4,z5,z6]),(1,[z35,z1,z2,z9,z5,z6])],[(0,[z28,z58,z1,z2,z4,z5,z6]),(0,[z0,z1,z557,z2,z4,z5,z6])],[(0,[z296,z0,z1,z2,z4,z5,z6])],[(0,[z1,z2,z197,z72,z4,z5,z6]),(0,[z0,z1,z2,z4,z459,z5,z6])],[(0,[z0,z1,z558,z2,z4,z5,z6]),(0,[z52,z0,z1,z18,z4,z5,z6]),(0,[z0,z1,z2,z9,z8,z5,z6]),(0,[z99,z0,z1,z2,z4,z5,z14]),(0,[z65,z0,z1,z2,z4,z19,z6]),(0,[z559,z0,z1,z2,z4,z5,z6]),(0,[z0,z17,z2,z4,z5,z11,z6]),(0,[z0,z2,z4,z76,z5,z11,z6]),(0,[z0,z1,z18,z4,z5,z26,z6])],[(0,[z0,z1,z2,z4,z488,z5,z6]),(0,[z0,z1,z4,z45,z5,z22,z6]),(0,[z0,z2,z560,z4,z5,z11,z6]),(1,[z0,z561,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z44])],[(0,[z28,z0,z55,z2,z4,z5,z6]),(0,[z562,z0,z1,z2,z4,z5,z6]),(0,[z78,z0,z1,z2,z9,z5,z6]),(0,[z65,z563,z1,z2,z4,z5,z6]),(0,[z0,z47,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z9,z45,z5,z6]),(1,[z1,z2,z389,z4,z5,z6]),(0,[z0,z1,z564,z2,z4,z29,z6])],[(1,[z0,z1,z2,z384,z5,z6]),(0,[z0,z475,z2,z4,z5,z11,z6])],[(0,[z0,z565,z1,z2,z4,z5,z6])],[(1,[z106,z1,z130,z4,z5,z6]),(0,[z0,z563,z1,z2,z4,z5,z6]),(0,[z0,z1,z168,z2,z7,z4,z6]),(0,[z0,z1,z2,z4,z29,z6,z32])],[(0,[z226,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z566,z2,z4,z5,z6]),(0,[z0,z2,z4,z5,z22,z11,z6]),(0,[z0,z1,z2,z9,z4,z19,z6]),(0,[z0,z1,z2,z4,z123,z29,z6]),(0,[z0,z1,z567,z2,z4,z5,z6]),(1,[z0,z1,z25,z2,z5,z26]),(0,[z0,z1,z2,z4,z5,z6,z568])]],
   [[(0,[z0,z1,z112,z18,z4,z5,z6]),(0,[z0,z1,z569,z2,z4,z5,z6]),(0,[z35,z1,z2,z23,z4,z5,z6]),(0,[z0,z496,z1,z2,z7,z4,z6])],[(0,[z0,z1,z2,z570,z4,z5,z6]),(1,[z0,z1,z133,z4,z5,z6]),(0,[z0,z1,z460,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z285,z6]),(1,[z0,z1,z2,z9,z5,z26])],[(1,[z0,z1,z2,z153,z5,z6]),(0,[z0,z1,z168,z2,z9,z5,z6]),(0,[z0,z1,z4,z5,z531,z6,z77])],[(0,[z35,z1,z36,z2,z4,z5,z6]),(0,[z35,z1,z2,z4,z37,z5,z6]),(0,[z0,z1,z2,z571,z4,z5,z6]),(0,[z0,z1,z20,z2,z4,z29,z6]),(0,[z572,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z345,z4,z5,z22,z6])],[(0,[z1,z2,z4,z284,z5,z108,z6]),(0,[z15,z0,z1,z2,z4,z19,z6]),(0,[z0,z1,z137,z2,z5,z26,z6])],[(0,[z0,z1,z2,z4,z5,z492,z6])],[(0,[z52,z0,z1,z2,z7,z4,z6]),(0,[z0,z1,z2,z4,z5,z108,z6]),(0,[z0,z1,z25,z2,z4,z390,z6])],[(0,[z0,z105,z2,z4,z5,z11,z6]),(0,[z0,z1,z4,z5,z22,z22,z6])],[(0,[z40,z0,z1,z2,z4,z29,z6]),(0,[z0,z1,z139,z2,z5,z26,z6]),(0,[z58,z0,z1,z2,z8,z5,z6]),(1,[z0,z1,z2,z4,z135,z6]),(0,[z0,z47,z105,z2,z4,z5,z6]),(0,[z0,z1,z4,z5,z132,z22,z6]),(0,[z0,z1,z2,z4,z29,z5,z6]),(0,[z0,z1,z2,z4,z5,z450,z6])],[(0,[z40,z0,z1,z2,z4,z19,z6]),(0,[z0,z1,z573,z2,z4,z5,z6]),(0,[z35,z1,z56,z2,z4,z5,z6]),(0,[z0,z1,z2,z574,z4,z5,z6])],[(1,[z10,z48,z2,z4,z5,z6]),(0,[z15,z0,z48,z2,z4,z5,z6]),(0,[z0,z1,z2,z130,z4,z31,z6]),(0,[z0,z1,z2,z4,z5,z6,z490]),(0,[z0,z1,z2,z4,z5,z6,z575]),(0,[z0,z1,z343,z2,z4,z5,z6]),(0,[z0,z1,z2,z183,z7,z4,z6])],[(1,[z0,z1,z2,z26,z19,z6])],[(0,[z0,z105,z1,z2,z5,z26,z6]),(0,[z0,z64,z1,z2,z4,z19,z6]),(0,[z0,z1,z133,z4,z5,z6,z111]),(0,[z0,z1,z18,z4,z5,z365,z6]),(1,[z535,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z576,z5,z6])],[(0,[z0,z1,z112,z2,z7,z4,z6]),(0,[z0,z1,z2,z4,z93,z5,z6]),(0,[z0,z1,z2,z9,z23,z5,z6])],[(0,[z106,z0,z1,z130,z4,z5,z6]),(0,[z0,z1,z18,z130,z4,z5,z6]),(0,[z58,z0,z1,z2,z4,z19,z6]),(0,[z0,z577,z1,z2,z4,z29,z6]),(0,[z0,z1,z2,z4,z29,z39,z6])],[(0,[z106,z0,z1,z2,z9,z5,z6]),(0,[z0,z59,z1,z2,z4,z19,z6]),(0,[z0,z1,z2,z578,z4,z19,z6]),(0,[z0,z1,z2,z4,z29,z6,z27]),(0,[z0,z1,z18,z2,z9,z5,z6]),(1,[z110,z0,z1,z2,z6,z27]),(0,[z0,z2,z4,z5,z6,z568,z77])]],
   [[(0,[z48,z1,z112,z2,z4,z5,z6]),(0,[z40,z0,z1,z139,z4,z5,z6]),(0,[z0,z1,z2,z4,z4,z5,z6]),(0,[z0,z55,z2,z72,z4,z5,z6]),(0,[z0,z1,z17,z2,z4,z29,z6])],[(0,[z0,z1,z2,z4,z579,z5,z6]),(1,[z202,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z580])],[(0,[z0,z1,z2,z9,z284,z5,z6]),(0,[z0,z1,z2,z4,z5,z581,z6]),(0,[z15,z582,z0,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z583,z5,z6])],[(0,[z0,z1,z564,z2,z4,z5,z6]),(0,[z0,z1,z2,z584,z4,z5,z6])],[(0,[z585,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z19,z6,z77]),(0,[z0,z1,z2,z4,z29,z6,z249]),(0,[z0,z1,z25,z4,z5,z22,z6])],[],[(0,[z99,z0,z1,z283,z4,z5,z6]),(0,[z0,z1,z2,z4,z459,z45,z6]),(0,[z0,z1,z170,z2,z4,z31,z6]),(0,[z499,z1,z2,z4,z5,z6,z32]),(0,[z0,z1,z2,z584,z9,z5,z6])],[(0,[z586,z0,z1,z2,z4,z5,z6]),(0,[z58,z1,z2,z4,z5,z108,z6]),(0,[z1,z20,z2,z4,z5,z14,z6]),(0,[z0,z1,z2,z4,z495,z5,z6]),(0,[z110,z0,z1,z2,z9,z5,z6]),(0,[z100,z0,z1,z2,z7,z4,z6])],[(0,[z15,z0,z2,z75,z4,z5,z6]),(0,[z110,z0,z209,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z587,z5,z6])],[(0,[z160,z0,z1,z2,z4,z5,z6]),(1,[z0,z1,z170,z75,z5,z6]),(0,[z0,z1,z18,z25,z4,z5,z6])],[(0,[z588,z0,z1,z2,z4,z5,z6]),(0,[z0,z74,z2,z4,z5,z11,z6]),(0,[z0,z1,z18,z4,z5,z11,z6]),(0,[z0,z1,z2,z4,z5,z22,z6]),(0,[z0,z1,z2,z4,z31,z6,z77])],[(0,[z88,z0,z1,z2,z4,z29,z6]),(0,[z0,z194,z1,z519,z4,z5,z6]),(0,[z0,z1,z20,z2,z4,z5,z6])],[(0,[z88,z0,z1,z2,z4,z19,z6]),(0,[z0,z1,z2,z4,z31,z284,z6]),(0,[z0,z1,z2,z4,z45,z31,z6])],[(0,[z0,z1,z2,z4,z589,z5,z6]),(0,[z35,z1,z2,z4,z5,z6,z111]),(0,[z0,z409,z1,z2,z4,z31,z6]),(0,[z0,z1,z2,z7,z4,z5,z6])],[(0,[z0,z112,z2,z72,z4,z5,z6]),(0,[z0,z1,z2,z4,z590,z5,z6]),(0,[z0,z1,z2,z23,z4,z19,z6]),(0,[z0,z1,z2,z4,z591,z5,z6])]],
   [[(0,[z0,z1,z2,z8,z5,z26,z6]),(0,[z15,z78,z0,z2,z4,z5,z6]),(0,[z1,z2,z21,z4,z5,z14,z6]),(0,[z0,z1,z2,z4,z5,z6,z592]),(0,[z0,z1,z2,z4,z5,z593,z6]),(0,[z588,z15,z0,z2,z4,z5,z6]),(0,[z0,z2,z4,z5,z11,z6,z594])],[(0,[z0,z2,z8,z4,z5,z11,z6]),(0,[z78,z0,z1,z2,z4,z31,z6]),(0,[z0,z1,z18,z4,z45,z5,z6]),(0,[z0,z1,z36,z2,z4,z29,z6]),(0,[z0,z1,z2,z4,z37,z29,z6])],[(0,[z595,z0,z1,z2,z4,z5,z6]),(1,[z1,z2,z9,z5,z14,z6]),(0,[z15,z0,z2,z4,z5,z6,z44]),(0,[z0,z1,z2,z5,z26,z6,z111]),(0,[z0,z1,z2,z4,z5,z596,z6]),(0,[z0,z1,z36,z2,z4,z19,z6]),(0,[z0,z1,z2,z4,z37,z19,z6]),(0,[z0,z1,z18,z4,z483,z5,z6])],[(0,[z35,z0,z1,z2,z9,z5,z6]),(0,[z0,z1,z2,z4,z5,z412,z6]),(0,[z194,z1,z2,z4,z5,z14,z6]),(0,[z0,z2,z72,z4,z45,z5,z6]),(1,[z0,z1,z597,z4,z5,z6])],[(0,[z1,z2,z4,z39,z5,z14,z6]),(1,[z0,z413,z1,z2,z4,z6])],[(0,[z0,z1,z2,z4,z5,z598,z6]),(0,[z0,z1,z2,z4,z5,z6,z599]),(0,[z0,z1,z2,z600,z4,z5,z6]),(0,[z0,z1,z2,z7,z4,z6,z27]),(0,[z0,z1,z601,z2,z4,z5,z6])],[(0,[z0,z1,z144,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z602,z5,z6]),(0,[z35,z1,z2,z4,z5,z19,z6]),(1,[z35,z1,z18,z4,z5,z6]),(1,[z0,z1,z2,z348,z5,z6]),(0,[z0,z577,z1,z2,z4,z5,z6]),(0,[z0,z194,z2,z4,z5,z11,z6]),(0,[z0,z2,z4,z31,z5,z11,z6]),(0,[z0,z1,z603,z2,z4,z5,z6]),(0,[z0,z1,z56,z2,z4,z29,z6]),(0,[z0,z1,z2,z4,z5,z604,z6]),(0,[z0,z1,z2,z4,z5,z482,z6])],[(0,[z0,z74,z55,z2,z4,z5,z6]),(0,[z0,z1,z2,z114,z4,z6,z111]),(0,[z0,z1,z4,z37,z5,z22,z6]),(0,[z0,z1,z56,z2,z4,z19,z6]),(0,[z0,z1,z168,z2,z4,z31,z6]),(1,[z0,z1,z2,z4,z123,z6]),(1,[z0,z1,z18,z4,z5,z32])],[(0,[z0,z1,z17,z2,z4,z5,z6])],[(0,[z303,z0,z1,z2,z4,z5,z6]),(0,[z35,z1,z605,z2,z4,z5,z6]),(1,[z0,z2,z9,z5,z11,z6]),(0,[z0,z1,z170,z4,z5,z22,z6]),(0,[z0,z1,z56,z2,z7,z4,z5])],[(1,[z0,z347,z2,z4,z5,z6]),(0,[z0,z1,z606,z2,z4,z5,z6]),(1,[z0,z1,z212,z4,z5,z6]),(0,[z1,z522,z2,z4,z5,z14,z6]),(0,[z15,z0,z2,z571,z4,z5,z6]),(0,[z0,z1,z2,z5,z26,z19,z6]),(0,[z0,z1,z607,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z608,z6]),(0,[z0,z1,z609,z2,z4,z5,z6]),(1,[z0,z194,z2,z4,z5,z11]),(0,[z0,z194,z1,z2,z5,z26,z6])],[(0,[z0,z48,z1,z2,z9,z5,z6]),(1,[z0,z1,z2,z353,z5,z6]),(0,[z106,z0,z1,z2,z4,z33,z6]),(0,[z78,z0,z1,z18,z4,z5,z6]),(0,[z1,z36,z2,z4,z5,z14,z6]),(0,[z15,z65,z0,z2,z4,z5,z6])],[(0,[z15,z0,z2,z4,z5,z108,z6]),(0,[z74,z1,z2,z4,z5,z14,z6]),(0,[z582,z0,z1,z2,z4,z5,z6]),(1,[z91,z1,z2,z4,z5,z6])],[(0,[z0,z20,z117,z2,z4,z5,z6])]],
   [[(0,[z52,z0,z1,z2,z4,z31,z6]),(0,[z15,z0,z2,z4,z29,z5,z6]),(1,[z499,z1,z2,z4,z5,z6])],[(0,[z28,z1,z112,z2,z4,z5,z6]),(0,[z610,z0,z1,z2,z4,z5,z6])],[(0,[z10,z0,z1,z4,z5,z22,z6]),(1,[z0,z1,z2,z4,z611,z6]),(0,[z612,z0,z1,z2,z4,z5,z6]),(1,[z373,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z75,z7,z4,z6]),(0,[z0,z1,z2,z182,z4,z5,z6]),(0,[z0,z1,z2,z9,z21,z5,z6]),(0,[z0,z1,z2,z4,z5,z455,z6])],[(0,[z613,z0,z1,z2,z4,z5,z6]),(0,[z35,z1,z2,z4,z31,z5,z6]),(1,[z35,z1,z2,z7,z4,z6]),(0,[z42,z1,z2,z72,z4,z5,z6])],[(0,[z15,z0,z2,z4,z93,z5,z6]),(1,[z0,z1,z2,z4,z477,z6]),(0,[z1,z2,z570,z4,z5,z14,z6]),(0,[z0,z2,z4,z45,z5,z11,z6]),(1,[z0,z1,z170,z4,z19,z6]),(0,[z0,z1,z2,z4,z5,z614,z6]),(0,[z0,z1,z2,z9,z5,z547,z6])],[(0,[z387,z0,z1,z2,z4,z5,z6]),(0,[z615,z0,z1,z2,z4,z5,z6]),(1,[z388,z0,z2,z4,z5,z6]),(0,[z65,z0,z1,z2,z244,z5,z6]),(0,[z0,z1,z2,z4,z5,z435,z6]),(1,[z0,z1,z169,z4,z5,z6]),(0,[z0,z1,z2,z509,z4,z31,z6])],[(0,[z0,z1,z1,z2,z4,z5,z6]),(0,[z28,z0,z2,z4,z45,z5,z6]),(0,[z1,z112,z2,z130,z4,z5,z6]),(0,[z0,z1,z112,z2,z4,z31,z6]),(0,[z616,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z55,z4,z5,z22,z6]),(0,[z0,z1,z2,z4,z506,z31,z6])],[(0,[z0,z1,z617,z2,z4,z5,z6]),(0,[z35,z1,z2,z72,z4,z5,z6]),(0,[z0,z64,z1,z2,z4,z132,z6]),(0,[z0,z2,z4,z5,z11,z6,z111]),(0,[z308,z194,z1,z2,z4,z5,z6]),(0,[z319,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z356,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z618,z5,z6]),(0,[z0,z619,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z5,z26,z6,z32]),(0,[z0,z25,z398,z2,z4,z5,z6]),(1,[z0,z1,z2,z260,z5,z6])],[(0,[z0,z1,z71,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z620,z6]),(0,[z78,z0,z1,z2,z7,z4,z6]),(0,[z0,z2,z4,z284,z5,z11,z6]),(0,[z0,z1,z2,z4,z207,z5,z6]),(0,[z0,z25,z2,z4,z5,z11,z6])],[(0,[z1,z2,z4,z5,z14,z11,z6]),(0,[z65,z0,z1,z2,z4,z29,z6]),(0,[z0,z1,z2,z4,z5,z6,z621]),(0,[z0,z59,z1,z2,z4,z132,z6]),(0,[z387,z15,z0,z2,z4,z5,z6]),(0,[z0,z1,z2,z9,z5,z6,z6])],[(0,[z58,z48,z1,z2,z4,z5,z6])],[(0,[z0,z1,z622,z2,z4,z5,z6]),(0,[z0,z47,z1,z2,z7,z4,z6]),(0,[z0,z1,z2,z7,z4,z45,z6]),(1,[z0,z1,z183,z4,z22,z6])],[(0,[z110,z0,z1,z2,z4,z31,z6])],[(0,[z0,z1,z2,z623,z4,z5,z6]),(0,[z535,z0,z1,z2,z4,z5,z6])]],
   [[(0,[z0,z1,z624,z2,z4,z5,z6]),(0,[z0,z493,z2,z4,z5,z11,z6]),(0,[z0,z1,z625,z2,z4,z5,z6])],[(0,[z106,z0,z1,z18,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z528,z6]),(0,[z0,z1,z2,z505,z4,z5,z6]),(0,[z0,z47,z1,z2,z9,z5,z6]),(0,[z0,z1,z2,z9,z4,z29,z6]),(0,[z0,z1,z18,z18,z4,z5,z6]),(1,[z0,z1,z2,z4,z350,z6]),(0,[z0,z235,z1,z2,z4,z5,z6])],[(0,[z65,z10,z0,z2,z4,z5,z6]),(0,[z0,z1,z4,z284,z5,z22,z6]),(0,[z0,z1,z2,z5,z26,z6,z30]),(0,[z100,z0,z1,z2,z4,z31,z6])],[(0,[z52,z0,z1,z4,z5,z22,z6]),(0,[z0,z1,z2,z4,z5,z6,z626]),(0,[z0,z2,z4,z5,z132,z11,z6]),(0,[z15,z0,z2,z4,z5,z22,z6]),(0,[z0,z194,z1,z2,z384,z5,z6]),(0,[z0,z1,z170,z75,z4,z5,z6]),(0,[z0,z2,z4,z5,z6,z575,z32]),(0,[z0,z1,z2,z570,z7,z4,z6])],[(0,[z627,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z628,z4,z5,z6]),(0,[z15,z0,z20,z2,z4,z5,z6]),(1,[z0,z1,z2,z5,z237,z6])],[],[(0,[z0,z48,z74,z2,z4,z5,z6]),(0,[z0,z1,z2,z629,z4,z5,z6]),(0,[z15,z0,z2,z7,z4,z5,z6]),(0,[z15,z0,z1,z2,z4,z29,z6])],[(0,[z0,z1,z2,z630,z4,z5,z6]),(0,[z631,z0,z1,z2,z4,z5,z6]),(0,[z0,z561,z1,z2,z4,z5,z6])],[(1,[z1,z18,z4,z5,z14,z6])],[(0,[z632,z0,z1,z2,z4,z5,z6])],[(0,[z0,z1,z112,z4,z5,z22,z6]),(0,[z0,z1,z2,z7,z4,z93,z6]),(0,[z1,z2,z4,z5,z108,z14,z6]),(0,[z0,z1,z2,z4,z31,z6,z111]),(0,[z0,z561,z36,z2,z4,z5,z6]),(0,[z110,z0,z1,z18,z4,z5,z6]),(0,[z0,z1,z2,z21,z5,z26,z6]),(0,[z165,z0,z1,z2,z4,z31,z6])],[(0,[z127,z0,z1,z4,z5,z22,z6])],[(0,[z504,z1,z2,z4,z5,z14,z6]),(0,[z0,z1,z633,z2,z4,z5,z6])],[(0,[z1,z139,z2,z4,z5,z14,z6]),(0,[z1,z55,z2,z4,z5,z14,z6]),(0,[z0,z1,z2,z560,z4,z5,z6])],[(0,[z106,z0,z1,z2,z7,z4,z6]),(0,[z1,z18,z2,z4,z5,z14,z6]),(0,[z0,z1,z2,z4,z634,z5,z6]),(0,[z0,z64,z1,z2,z4,z29,z6]),(0,[z635,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z170,z2,z4,z369,z6]),(0,[z100,z0,z1,z18,z4,z5,z6]),(0,[z0,z1,z18,z2,z7,z4,z6])],[(0,[z636,z0,z1,z2,z4,z5,z6]),(0,[z0,z2,z4,z5,z11,z6,z32]),(0,[z98,z0,z1,z2,z4,z5,z6])]],
   [[(0,[z58,z0,z1,z2,z4,z29,z6]),(0,[z0,z1,z2,z9,z5,z108,z6]),(0,[z99,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z31,z5,z26,z6])],[(0,[z28,z0,z112,z2,z4,z5,z6]),(0,[z0,z1,z637,z2,z4,z5,z6]),(0,[z366,z0,z1,z2,z4,z5,z6]),(0,[z0,z59,z1,z2,z4,z29,z6]),(0,[z15,z0,z17,z2,z4,z5,z6])],[(0,[z48,z1,z2,z4,z93,z5,z6]),(0,[z0,z1,z2,z4,z29,z26,z6]),(0,[z0,z1,z2,z9,z29,z5,z6]),(0,[z0,z1,z2,z4,z31,z29,z6])],[(0,[z35,z1,z2,z4,z5,z132,z6]),(0,[z99,z0,z1,z2,z9,z5,z6]),(0,[z1,z2,z4,z5,z14,z14,z6]),(0,[z0,z1,z2,z4,z5,z6,z294]),(0,[z0,z1,z638,z2,z4,z5,z6]),(0,[z0,z2,z4,z5,z192,z11,z6]),(0,[z0,z1,z2,z4,z31,z19,z6]),(0,[z0,z1,z261,z18,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z529,z6])],[(0,[z639,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z128]),(0,[z65,z0,z1,z2,z4,z5,z6]),(1,[z0,z1,z2,z4,z19,z6])],[(0,[z0,z1,z139,z2,z4,z611,z6]),(0,[z0,z1,z4,z93,z5,z22,z6]),(1,[z0,z2,z4,z527,z5,z6]),(0,[z35,z0,z1,z18,z4,z5,z6]),(0,[z0,z1,z519,z2,z4,z5,z6]),(0,[z0,z1,z4,z5,z22,z6,z77])],[(0,[z10,z1,z2,z4,z5,z14,z6]),(1,[z563,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z72,z4,z29,z6]),(0,[z640,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z641,z6]),(0,[z0,z2,z9,z4,z5,z11,z6]),(0,[z0,z1,z2,z4,z19,z6,z53]),(0,[z0,z1,z2,z584,z7,z4,z6])],[(0,[z0,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z9,z93,z5,z6]),(0,[z65,z0,z1,z2,z9,z5,z6]),(0,[z0,z1,z2,z72,z4,z19,z6]),(0,[z110,z0,z1,z2,z7,z4,z6]),(0,[z0,z1,z2,z4,z5,z642,z6])],[(0,[z35,z1,z139,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z643,z6]),(0,[z0,z2,z4,z5,z11,z6,z30]),(0,[z0,z1,z2,z4,z5,z6,z644]),(1,[z15,z0,z2,z4,z29,z6]),(1,[z0,z1,z2,z7,z26,z6]),(0,[z645,z0,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z646,z4,z5,z6]),(0,[z0,z1,z2,z406,z5,z6,z30]),(1,[z15,z0,z2,z4,z19,z6]),(0,[z0,z1,z2,z4,z5,z210,z6])],[(0,[z1,z2,z4,z93,z5,z108,z6]),(0,[z0,z1,z2,z647,z4,z5,z6]),(0,[z83,z0,z1,z2,z4,z19,z6]),(0,[z0,z1,z2,z9,z4,z5,z6]),(0,[z147,z0,z1,z2,z7,z4,z6])],[(0,[z35,z1,z2,z4,z39,z5,z6]),(0,[z0,z1,z2,z4,z123,z5,z6]),(0,[z0,z1,z2,z4,z327,z5,z6])],[(0,[z106,z28,z1,z2,z4,z5,z6]),(0,[z1,z112,z2,z4,z5,z14,z6]),(0,[z35,z105,z1,z2,z4,z5,z6]),(0,[z0,z1,z648,z2,z4,z5,z6])],[(0,[z1,z2,z4,z29,z5,z14,z6]),(0,[z0,z1,z2,z75,z4,z31,z6]),(1,[z0,z1,z18,z5,z26,z6]),(0,[z0,z466,z20,z2,z4,z5,z6]),(0,[z110,z0,z1,z328,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z649,z6]),(1,[z35,z1,z2,z4,z31,z6]),(0,[z0,z1,z2,z45,z5,z26,z6]),(0,[z0,z1,z4,z5,z528,z22,z6]),(0,[z0,z1,z9,z4,z5,z22,z6]),(0,[z0,z1,z2,z4,z650,z5,z6])],[(0,[z651,z0,z1,z2,z4,z5,z6]),(0,[z0,z48,z1,z18,z4,z5,z6]),(0,[z0,z1,z2,z4,z611,z5,z6]),(0,[z0,z105,z64,z2,z4,z5,z6]),(0,[z0,z1,z652,z2,z4,z5,z6]),(0,[z15,z0,z1,z2,z4,z5,z6]),(0,[z303,z0,z1,z18,z4,z5,z6])]],
   [[(0,[z0,z1,z2,z4,z653,z5,z6]),(0,[z654,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z655,z2,z4,z5,z6]),(0,[z0,z1,z2,z7,z7,z4,z6])],[(0,[z0,z1,z605,z2,z4,z5,z6]),(0,[z0,z1,z656,z2,z4,z5,z6]),(0,[z0,z1,z2,z23,z4,z29,z6]),(0,[z0,z1,z18,z75,z4,z5,z6]),(0,[z0,z1,z18,z4,z5,z6,z6]),(0,[z290,z0,z1,z2,z4,z5,z6])],[(0,[z28,z0,z1,z2,z4,z19,z6]),(0,[z0,z48,z2,z72,z4,z5,z6]),(0,[z35,z0,z1,z2,z7,z4,z6]),(0,[z0,z219,z2,z4,z5,z11,z6]),(0,[z0,z1,z20,z2,z9,z5,z6])],[(0,[z0,z1,z2,z657,z4,z5,z6]),(0,[z0,z1,z658,z2,z4,z5,z6]),(0,[z0,z1,z2,z284,z5,z26,z6]),(0,[z0,z74,z1,z2,z5,z26,z6]),(0,[z0,z2,z4,z37,z5,z11,z6]),(0,[z0,z1,z2,z9,z587,z5,z6]),(0,[z0,z1,z309,z2,z5,z26,z6]),(1,[z0,z1,z356,z4,z5,z6])],[(0,[z40,z0,z1,z2,z4,z5,z6]),(0,[z297,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z659,z6]),(0,[z0,z74,z2,z4,z45,z5,z6]),(0,[z15,z15,z0,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z660,z5,z6]),(0,[z0,z1,z2,z661,z4,z5,z6])],[(0,[z0,z1,z170,z36,z4,z5,z6]),(0,[z0,z1,z4,z123,z5,z22,z6]),(0,[z0,z1,z2,z9,z5,z22,z6])],[(0,[z10,z40,z1,z2,z4,z5,z6]),(0,[z40,z0,z1,z130,z4,z5,z6]),(0,[z58,z0,z1,z2,z93,z5,z6])],[(0,[z40,z0,z1,z2,z9,z5,z6]),(0,[z0,z47,z1,z2,z4,z31,z6]),(0,[z0,z64,z1,z2,z4,z5,z6])],[(0,[z28,z0,z48,z2,z4,z5,z6]),(0,[z145,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z7,z4,z26,z6])],[(0,[z0,z1,z18,z2,z4,z365,z6]),(1,[z1,z2,z4,z5,z6,z580]),(0,[z0,z1,z2,z4,z5,z6,z77])],[(0,[z0,z1,z2,z4,z5,z6,z662]),(0,[z0,z1,z2,z4,z31,z6,z30]),(0,[z0,z59,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z578,z4,z5,z6])],[(0,[z10,z0,z55,z2,z4,z5,z6]),(0,[z1,z139,z2,z130,z4,z5,z6]),(0,[z0,z1,z663,z2,z4,z5,z6]),(0,[z0,z1,z2,z113,z5,z6,z111]),(0,[z0,z1,z168,z4,z29,z5,z6])],[(0,[z0,z48,z1,z2,z7,z4,z6]),(0,[z15,z0,z105,z2,z4,z5,z6]),(0,[z0,z1,z2,z5,z132,z26,z6]),(0,[z0,z1,z4,z5,z26,z22,z6])],[(0,[z28,z10,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z664,z4,z5,z6]),(0,[z0,z1,z55,z2,z4,z462,z6]),(0,[z0,z1,z665,z2,z4,z5,z6]),(0,[z0,z1,z666,z2,z4,z5,z6]),(0,[z0,z1,z437,z4,z5,z6,z44]),(1,[z0,z1,z447,z4,z5,z6])],[(0,[z667,z0,z1,z2,z4,z5,z6]),(0,[z1,z2,z23,z4,z5,z14,z6]),(0,[z0,z1,z2,z206,z4,z5,z6]),(0,[z0,z36,z314,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z668,z6]),(0,[z0,z1,z2,z4,z669,z5,z6]),(1,[z0,z84,z2,z4,z5,z6]),(1,[z0,z105,z2,z23,z5,z6]),(0,[z0,z1,z17,z2,z9,z5,z6])]],
   [[(0,[z35,z28,z1,z2,z4,z5,z6]),(0,[z65,z0,z74,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z670,z5,z6]),(0,[z0,z1,z2,z671,z4,z29,z6]),(0,[z0,z1,z118,z4,z5,z22,z6]),(0,[z1,z2,z4,z5,z6,z580,z77])],[(1,[z35,z1,z4,z5,z22,z6]),(0,[z0,z1,z4,z5,z218,z6,z111]),(0,[z0,z1,z170,z2,z4,z492,z6]),(1,[z0,z1,z2,z4,z141,z6])],[(0,[z0,z1,z2,z4,z5,z672,z6]),(0,[z1,z56,z322,z2,z4,z5,z6])],[(0,[z28,z1,z2,z4,z93,z5,z6]),(0,[z0,z47,z1,z18,z4,z5,z6]),(1,[z259,z0,z2,z4,z5,z6]),(0,[z0,z1,z481,z4,z5,z22,z6])],[(0,[z10,z1,z2,z130,z4,z5,z6]),(1,[z0,z1,z2,z5,z246,z6]),(0,[z0,z1,z2,z4,z29,z11,z6]),(0,[z0,z1,z18,z673,z4,z5,z6])],[(0,[z0,z1,z674,z2,z4,z5,z6]),(1,[z0,z1,z2,z439,z5,z6]),(0,[z0,z97,z1,z2,z4,z5,z6])],[(0,[z0,z1,z139,z2,z4,z29,z6]),(0,[z0,z1,z2,z4,z675,z5,z6]),(0,[z0,z1,z18,z4,z5,z108,z6]),(1,[z0,z1,z283,z4,z5,z6]),(0,[z0,z1,z136,z2,z4,z5,z6])],[(0,[z0,z1,z139,z2,z4,z19,z6]),(0,[z78,z0,z1,z4,z5,z22,z6]),(0,[z0,z1,z676,z2,z4,z5,z6]),(0,[z0,z105,z1,z2,z45,z5,z6]),(1,[z0,z2,z4,z5,z6,z568])],[(0,[z106,z0,z1,z2,z4,z31,z6]),(0,[z88,z0,z1,z2,z4,z5,z6]),(0,[z35,z1,z2,z4,z5,z6,z32]),(0,[z0,z1,z2,z4,z5,z6,z359]),(0,[z0,z1,z2,z4,z5,z677,z6]),(0,[z0,z1,z18,z4,z29,z5,z6]),(0,[z0,z1,z18,z2,z4,z31,z6]),(0,[z0,z466,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z93,z31,z6]),(0,[z0,z1,z16,z2,z4,z5,z6]),(0,[z397,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z678,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z679,z5,z6]),(1,[z0,z1,z2,z4,z122,z6]),(0,[z0,z1,z680,z2,z4,z5,z6]),(0,[z0,z1,z2,z23,z4,z5,z6]),(0,[z0,z1,z2,z4,z39,z19,z6])],[(0,[z88,z0,z1,z2,z9,z5,z6]),(0,[z0,z1,z18,z4,z284,z5,z6]),(0,[z0,z105,z1,z2,z4,z19,z6]),(0,[z572,z0,z1,z18,z4,z5,z6])],[(0,[z35,z194,z1,z2,z4,z5,z6]),(0,[z1,z170,z2,z4,z5,z14,z6]),(0,[z0,z1,z2,z5,z192,z26,z6])],[(0,[z0,z1,z18,z4,z93,z5,z6]),(0,[z0,z1,z36,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z37,z5,z6]),(0,[z0,z1,z2,z118,z4,z5,z6]),(1,[z0,z1,z4,z29,z22,z6]),(0,[z91,z1,z20,z2,z4,z5,z6])],[(0,[z0,z74,z112,z2,z4,z5,z6]),(0,[z59,z1,z2,z4,z5,z14,z6]),(0,[z15,z0,z2,z4,z5,z641,z6]),(1,[z1,z144,z2,z4,z5,z6]),(0,[z0,z1,z168,z4,z5,z22,z6]),(0,[z0,z1,z209,z2,z4,z5,z6])],[(0,[z681,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z31,z132,z6])]],
   [[(0,[z682,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z594]),(0,[z0,z1,z36,z2,z9,z5,z6]),(0,[z683,z0,z1,z2,z4,z5,z6]),(0,[z61,z0,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z211,z4,z5,z6]),(0,[z35,z1,z2,z4,z5,z6,z30])],[(0,[z15,z0,z2,z9,z4,z5,z6]),(1,[z0,z2,z4,z5,z6,z575]),(0,[z0,z1,z2,z4,z31,z650,z6]),(0,[z0,z1,z625,z2,z7,z4,z6])],[(0,[z0,z684,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z685,z6]),(1,[z0,z1,z2,z5,z307,z6]),(0,[z0,z1,z56,z2,z4,z5,z6])],[(0,[z0,z686,z1,z2,z4,z5,z6]),(0,[z0,z1,z687,z2,z4,z5,z6]),(0,[z0,z1,z4,z5,z22,z6,z111]),(0,[z0,z1,z25,z597,z4,z5,z6])],[(0,[z99,z0,z1,z18,z4,z5,z6]),(0,[z1,z687,z2,z4,z5,z14,z6])],[(0,[z0,z1,z2,z4,z688,z5,z6]),(0,[z0,z74,z1,z72,z4,z5,z6]),(0,[z0,z1,z56,z2,z9,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z286])],[(0,[z0,z1,z2,z4,z19,z6,z111]),(0,[z0,z1,z2,z177,z4,z5,z6]),(0,[z0,z1,z2,z9,z5,z6,z44]),(0,[z0,z1,z2,z5,z26,z224,z6])],[(0,[z0,z1,z689,z2,z4,z5,z6])],[(1,[z0,z1,z2,z4,z148,z6]),(0,[z35,z1,z2,z4,z5,z6,z27]),(0,[z0,z105,z1,z2,z23,z5,z6]),(0,[z0,z1,z2,z4,z5,z690,z6]),(0,[z0,z1,z291,z2,z4,z5,z6]),(0,[z0,z1,z2,z671,z4,z5,z6]),(0,[z0,z1,z25,z2,z5,z26,z6]),(0,[z0,z1,z2,z4,z5,z531,z6])],[(0,[z0,z1,z2,z7,z4,z11,z6]),(0,[z691,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z597,z4,z5,z6]),(0,[z0,z1,z2,z7,z4,z31,z6])],[(0,[z106,z0,z1,z4,z5,z22,z6]),(0,[z0,z1,z2,z380,z4,z5,z6]),(0,[z0,z1,z18,z4,z5,z22,z6])],[(0,[z0,z1,z2,z4,z5,z80,z6]),(0,[z35,z0,z1,z2,z4,z31,z6]),(0,[z0,z1,z2,z4,z29,z14,z6]),(0,[z65,z0,z2,z72,z4,z5,z6]),(0,[z15,z0,z2,z4,z660,z5,z6]),(0,[z0,z1,z2,z114,z4,z5,z6]),(0,[z0,z1,z2,z37,z5,z26,z6])],[(0,[z0,z1,z692,z2,z4,z5,z6]),(0,[z0,z1,z18,z2,z4,z5,z22]),(0,[z0,z1,z2,z5,z26,z6,z27])],[(0,[z0,z1,z18,z7,z4,z5,z6]),(0,[z0,z1,z4,z5,z22,z24,z6]),(1,[z0,z1,z2,z21,z39,z6]),(0,[z0,z1,z2,z380,z9,z5,z6])],[(0,[z0,z1,z2,z4,z693,z5,z6]),(0,[z0,z1,z2,z8,z4,z19,z6]),(0,[z0,z74,z1,z2,z4,z19,z6]),(0,[z0,z1,z694,z2,z4,z5,z6]),(0,[z193,z0,z1,z2,z4,z29,z6])]],
   [[(0,[z15,z10,z0,z2,z4,z5,z6]),(0,[z0,z2,z4,z93,z5,z11,z6]),(0,[z0,z1,z2,z4,z19,z19,z6])],[(0,[z0,z347,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z130,z5,z26,z6]),(0,[z0,z258,z2,z8,z4,z5,z6]),(1,[z0,z1,z2,z244,z5,z6]),(0,[z1,z2,z23,z389,z4,z5,z6]),(0,[z15,z0,z2,z4,z5,z6,z77]),(0,[z0,z54,z1,z2,z4,z29,z6])],[(0,[z0,z1,z695,z2,z4,z5,z6]),(0,[z99,z0,z1,z2,z7,z4,z6]),(0,[z0,z1,z2,z4,z696,z5,z6])],[(1,[z28,z112,z2,z4,z5,z6]),(1,[z0,z18,z4,z5,z11,z6]),(0,[z588,z0,z1,z18,z4,z5,z6]),(0,[z0,z1,z18,z2,z4,z50,z6]),(1,[z0,z1,z7,z4,z22,z6]),(0,[z0,z1,z2,z560,z9,z5,z6])],[(0,[z697,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z673,z2,z4,z5,z6]),(0,[z110,z0,z1,z4,z5,z22,z6])],[(0,[z0,z1,z2,z4,z29,z436,z6]),(1,[z319,z1,z2,z4,z5,z6])],[(0,[z0,z48,z1,z2,z4,z31,z6]),(0,[z0,z2,z8,z4,z527,z5,z6]),(0,[z65,z0,z1,z2,z7,z4,z6]),(0,[z0,z1,z2,z197,z4,z5,z6]),(1,[z0,z1,z2,z4,z29,z6])],[(0,[z0,z1,z2,z4,z5,z698,z6]),(0,[z0,z1,z607,z2,z4,z31,z6])],[(1,[z0,z47,z2,z45,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z111]),(0,[z259,z0,z1,z2,z4,z5,z6]),(0,[z100,z0,z1,z4,z5,z22,z6])],[(0,[z0,z1,z2,z4,z5,z6,z473]),(1,[z0,z1,z2,z9,z29,z6])],[(0,[z0,z1,z2,z699,z4,z5,z6]),(0,[z35,z1,z2,z21,z4,z5,z6]),(0,[z0,z194,z1,z2,z4,z29,z6]),(0,[z0,z1,z2,z700,z4,z5,z6]),(1,[z0,z1,z2,z9,z19,z6]),(0,[z645,z0,z1,z2,z7,z4,z6]),(0,[z0,z1,z2,z524,z4,z5,z6])],[(0,[z0,z701,z1,z2,z4,z5,z6]),(0,[z0,z194,z1,z2,z4,z19,z6]),(0,[z0,z2,z4,z5,z11,z6,z334]),(0,[z0,z1,z2,z702,z4,z5,z6]),(0,[z0,z1,z265,z2,z4,z5,z6]),(0,[z0,z1,z2,z7,z4,z576,z6])],[(0,[z0,z1,z328,z2,z4,z5,z6])],[(0,[z0,z1,z2,z703,z4,z5,z6]),(0,[z0,z1,z139,z2,z4,z122,z6]),(0,[z0,z1,z2,z4,z704,z5,z6]),(0,[z705,z0,z1,z2,z4,z5,z6])],[(0,[z105,z1,z2,z4,z5,z14,z6]),(0,[z0,z1,z2,z4,z706,z5,z6]),(0,[z0,z1,z2,z4,z19,z6,z32]),(0,[z0,z1,z2,z4,z31,z292,z6])],[(0,[z35,z0,z1,z4,z5,z22,z6])]]]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkB : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z1,z2,z707,z4,z6]),(0,[z0,z1,z4,z5,z412,z6]),(0,[z15,z0,z1,z18,z9,z5]),(0,[z0,z1,z519,z4,z29,z6]),(0,[z0,z4,z5,z531,z11,z6]),(0,[z0,z1,z4,z708,z19,z6])],[(0,[z0,z1,z348,z5,z22,z6]),(0,[z15,z0,z2,z4,z492,z6]),(0,[z0,z1,z36,z37,z29,z6]),(0,[z0,z1,z2,z155,z5,z6]),(0,[z61,z1,z2,z7,z4,z6])],[(0,[z0,z1,z36,z37,z19,z6]),(0,[z0,z1,z2,z21,z506,z6])],[(0,[z106,z1,z130,z353,z5,z6]),(0,[z0,z1,z2,z4,z709,z6]),(0,[z0,z1,z328,z7,z4,z6])],[(0,[z35,z1,z4,z29,z22,z6]),(0,[z0,z1,z170,z5,z224,z6]),(0,[z0,z117,z2,z7,z4,z6])],[(0,[z0,z1,z2,z710,z5,z6]),(0,[z0,z1,z5,z246,z22,z6]),(0,[z0,z1,z25,z2,z141,z26]),(0,[z98,z1,z2,z4,z121,z6])],[(0,[z0,z1,z2,z711,z5,z6]),(0,[z1,z144,z2,z4,z339,z6])],[(0,[z0,z1,z712,z4,z5,z6]),(0,[z0,z1,z2,z4,z713,z6]),(0,[z714,z1,z2,z4,z5,z6]),(0,[z1,z715,z2,z4,z5,z6]),(0,[z0,z1,z481,z183,z4,z6])],[(0,[z106,z1,z164,z4,z5,z6]),(0,[z0,z1,z2,z7,z177,z6]),(0,[z0,z716,z4,z5,z22,z6]),(0,[z0,z1,z2,z9,z295,z44])],[(0,[z165,z1,z2,z4,z108,z6]),(0,[z35,z1,z2,z9,z7,z6]),(0,[z35,z1,z2,z79,z4,z30]),(0,[z499,z1,z2,z5,z237,z6]),(0,[z0,z1,z2,z21,z6,z717])],[(0,[z35,z1,z2,z5,z307,z6]),(0,[z35,z1,z4,z5,z412,z30]),(0,[z0,z2,z4,z29,z6,z568]),(0,[z0,z1,z5,z237,z22,z6]),(0,[z319,z1,z597,z4,z5,z6])],[(0,[z58,z1,z8,z5,z22,z6]),(0,[z0,z1,z2,z4,z718,z6]),(0,[z0,z59,z2,z4,z349,z6]),(0,[z1,z447,z116,z4,z5,z6])],[(0,[z1,z2,z4,z50,z14,z6]),(0,[z0,z1,z2,z4,z719,z6]),(0,[z0,z1,z597,z4,z19,z6]),(0,[z0,z1,z2,z183,z4,z450])],[(0,[z0,z2,z4,z5,z720,z6]),(0,[z0,z1,z18,z638,z4,z5]),(0,[z0,z1,z18,z484,z4,z5])],[(0,[z0,z2,z4,z488,z6,z128])],[(0,[z0,z1,z2,z4,z721,z6]),(0,[z1,z2,z4,z722,z14,z6]),(0,[z723,z1,z2,z4,z5,z6]),(0,[z61,z1,z56,z2,z7,z4])],[(0,[z0,z724,z2,z4,z5,z6]),(0,[z0,z2,z4,z33,z11,z6]),(0,[z0,z1,z2,z217,z29,z6]),(0,[z0,z1,z2,z4,z327,z6])],[(0,[z0,z1,z725,z4,z5,z6])],[(0,[z563,z1,z2,z348,z5,z6])],[(0,[z0,z1,z2,z4,z726,z6]),(0,[z0,z1,z2,z7,z4,z445]),(0,[z563,z1,z2,z5,z26,z6]),(0,[z0,z183,z4,z22,z11,z6])],[(0,[z0,z2,z4,z462,z11,z6])],[(0,[z0,z1,z2,z33,z26,z6]),(0,[z0,z1,z727,z4,z5,z6]),(0,[z78,z1,z2,z570,z4,z6]),(0,[z35,z1,z2,z21,z39,z6]),(0,[z0,z1,z2,z4,z728,z6]),(0,[z0,z64,z2,z277,z4,z6]),(0,[z387,z582,z2,z4,z5,z6]),(0,[z15,z0,z2,z4,z327,z6])],[(0,[z0,z1,z2,z406,z7,z6]),(0,[z0,z59,z2,z4,z132,z6]),(0,[z0,z1,z2,z29,z307,z6]),(0,[z0,z1,z2,z7,z384,z6]),(0,[z0,z1,z18,z4,z29,z22]),(0,[z0,z1,z2,z509,z39,z6])],[(0,[z0,z1,z2,z729,z5,z6]),(0,[z0,z1,z18,z4,z270,z6]),(0,[z0,z156,z18,z4,z5,z6])],[(0,[z1,z2,z9,z31,z14,z6]),(0,[z1,z2,z4,z5,z730,z6]),(0,[z0,z1,z624,z2,z9,z5]),(0,[z0,z1,z2,z4,z731,z6]),(0,[z0,z732,z2,z4,z29,z6]),(0,[z0,z1,z18,z4,z733,z6]),(0,[z1,z322,z2,z9,z5,z6])],[(0,[z138,z1,z2,z4,z14,z6]),(0,[z0,z1,z361,z4,z29,z6]),(0,[z0,z1,z2,z4,z734,z6]),(0,[z0,z59,z2,z9,z132,z6]),(0,[z0,z59,z2,z4,z650,z6]),(0,[z735,z0,z2,z4,z5,z6]),(0,[z296,z1,z2,z4,z31,z6])],[(0,[z40,z1,z139,z7,z4,z6]),(0,[z127,z1,z605,z4,z5,z6]),(0,[z15,z35,z1,z2,z9,z5]),(0,[z0,z1,z18,z4,z31,z6]),(0,[z0,z1,z2,z9,z736,z6]),(0,[z0,z1,z2,z4,z31,z77])],[(0,[z0,z1,z18,z4,z103,z6]),(0,[z1,z2,z4,z5,z6,z737]),(0,[z0,z1,z170,z396,z5,z6]),(0,[z1,z2,z4,z5,z6,z738]),(0,[z739,z1,z2,z4,z5,z6]),(0,[z0,z740,z2,z4,z5,z6])],[(0,[z58,z1,z2,z7,z8,z6]),(0,[z741,z0,z1,z2,z9,z6]),(0,[z0,z1,z2,z9,z742,z6])],[(0,[z0,z743,z2,z4,z5,z6]),(0,[z0,z744,z2,z4,z5,z6]),(0,[z35,z1,z4,z5,z152,z6]),(0,[z1,z745,z2,z4,z5,z6]),(0,[z308,z1,z2,z4,z270,z6]),(0,[z0,z194,z1,z2,z4,z450]),(0,[z0,z1,z18,z9,z31,z6])],[(0,[z66,z1,z2,z4,z173,z6]),(0,[z0,z1,z2,z4,z746,z6])],[(0,[z35,z47,z2,z45,z5,z6]),(0,[z388,z0,z2,z4,z19,z6]),(0,[z0,z55,z4,z5,z236,z6]),(0,[z0,z92,z2,z45,z5,z6]),(0,[z15,z0,z2,z4,z31,z77]),(0,[z0,z18,z4,z365,z11,z6]),(0,[z0,z1,z747,z5,z22,z6])]],
   [[(0,[z88,z1,z2,z515,z4,z6]),(0,[z308,z1,z2,z4,z31,z6]),(0,[z0,z1,z20,z9,z5,z22]),(0,[z0,z1,z309,z137,z2,z6])],[(0,[z0,z493,z2,z206,z4,z6]),(0,[z748,z1,z2,z4,z5,z6])],[(0,[z88,z1,z2,z4,z162,z6]),(0,[z99,z1,z2,z4,z5,z14]),(0,[z35,z388,z2,z4,z5,z6]),(0,[z1,z749,z2,z4,z5,z6]),(0,[z0,z178,z2,z4,z5,z6]),(0,[z1,z291,z2,z4,z402,z6]),(0,[z0,z7,z4,z22,z11,z6]),(0,[z1,z2,z4,z5,z6,z750]),(0,[z0,z1,z2,z166,z31,z6]),(0,[z199,z0,z1,z2,z547,z6])],[(0,[z1,z2,z4,z284,z6,z359]),(0,[z0,z172,z2,z7,z4,z6]),(0,[z0,z1,z2,z4,z200,z6])],[(0,[z15,z0,z2,z7,z4,z111]),(0,[z158,z1,z2,z4,z31,z6]),(0,[z0,z1,z2,z4,z124,z6])],[(0,[z35,z1,z2,z9,z5,z14]),(0,[z99,z1,z2,z9,z5,z14]),(0,[z0,z1,z18,z4,z402,z6]),(0,[z296,z1,z18,z4,z5,z6])],[(0,[z0,z1,z751,z4,z5,z6]),(0,[z1,z2,z752,z5,z14,z6]),(0,[z1,z2,z389,z4,z29,z6]),(0,[z0,z1,z753,z4,z5,z6]),(0,[z0,z1,z2,z9,z200,z6])],[(0,[z0,z1,z418,z2,z9,z5]),(0,[z0,z508,z2,z45,z5,z6]),(0,[z0,z2,z4,z5,z11,z407]),(0,[z0,z1,z447,z4,z754,z6]),(0,[z147,z1,z2,z524,z4,z6])],[(0,[z126,z1,z2,z8,z5,z6]),(0,[z42,z55,z2,z4,z5,z6]),(0,[z15,z0,z4,z5,z531,z6])],[(0,[z10,z2,z4,z421,z5,z6]),(0,[z15,z0,z2,z4,z124,z6]),(0,[z0,z1,z2,z755,z5,z6]),(0,[z319,z1,z25,z2,z5,z26])],[(0,[z1,z2,z4,z124,z14,z6]),(0,[z0,z105,z2,z7,z23,z6]),(0,[z1,z291,z4,z5,z22,z6]),(0,[z0,z1,z2,z4,z455,z6]),(0,[z0,z1,z25,z2,z29,z26])],[(0,[z308,z1,z2,z4,z402,z6]),(0,[z0,z1,z2,z4,z756,z6]),(0,[z757,z0,z2,z4,z5,z6]),(0,[z61,z1,z2,z4,z31,z6])],[(0,[z410,z1,z130,z4,z5,z6]),(0,[z0,z1,z2,z758,z4,z6]),(0,[z35,z1,z38,z4,z5,z6]),(0,[z561,z2,z4,z5,z14,z6]),(0,[z308,z1,z18,z4,z5,z6]),(0,[z0,z1,z2,z9,z29,z26]),(0,[z0,z1,z18,z365,z26,z6])],[(0,[z0,z1,z328,z4,z31,z6])],[(0,[z0,z1,z2,z4,z462,z6]),(0,[z15,z0,z2,z5,z26,z6]),(0,[z0,z1,z2,z4,z759,z6]),(0,[z0,z1,z18,z166,z5,z6]),(0,[z0,z117,z2,z4,z31,z6])],[(0,[z0,z760,z2,z4,z5,z6]),(0,[z0,z1,z2,z9,z459,z6]),(0,[z15,z0,z2,z4,z455,z6]),(0,[z1,z136,z2,z4,z327,z6])],[(0,[z761,z1,z2,z4,z5,z6]),(0,[z158,z1,z18,z4,z5,z6]),(0,[z499,z1,z18,z4,z5,z32]),(0,[z259,z0,z18,z4,z5,z32])],[(0,[z106,z1,z762,z4,z5,z6]),(0,[z0,z1,z2,z9,z462,z6]),(0,[z0,z1,z9,z19,z22,z6])],[(0,[z763,z0,z2,z4,z5,z6]),(0,[z1,z2,z113,z5,z14,z6]),(0,[z0,z466,z2,z4,z5,z6]),(0,[z0,z764,z2,z4,z5,z6])],[(0,[z0,z1,z283,z5,z26,z6])],[(0,[z0,z1,z2,z4,z765,z6]),(0,[z0,z1,z2,z9,z31,z44])],[(0,[z10,z48,z2,z4,z29,z6]),(0,[z138,z0,z1,z2,z4,z6]),(0,[z15,z0,z2,z4,z5,z115]),(0,[z0,z466,z2,z9,z5,z6])],[(0,[z35,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z766,z5,z6]),(0,[z88,z2,z4,z284,z11,z6]),(0,[z0,z1,z767,z4,z5,z6]),(0,[z0,z1,z437,z9,z5,z6])],[(0,[z0,z2,z560,z5,z6,z334]),(0,[z0,z1,z2,z4,z339,z6]),(0,[z535,z1,z2,z4,z29,z6]),(0,[z61,z1,z18,z4,z5,z6]),(0,[z1,z2,z5,z26,z6,z580])],[(0,[z35,z0,z1,z18,z4,z31]),(0,[z0,z1,z183,z26,z22,z6]),(0,[z61,z1,z220,z4,z5,z6])],[(0,[z0,z2,z4,z5,z11,z502]),(0,[z35,z1,z2,z9,z5,z6]),(0,[z35,z1,z2,z4,z207,z6]),(0,[z0,z84,z2,z4,z477,z6]),(0,[z0,z1,z17,z4,z19,z6])],[(0,[z0,z1,z768,z4,z5,z6]),(0,[z0,z1,z2,z769,z5,z6]),(0,[z15,z0,z18,z4,z50,z6]),(0,[z0,z1,z4,z29,z368,z6]),(0,[z0,z1,z183,z433,z4,z6]),(0,[z0,z1,z2,z9,z5,z69])],[(0,[z138,z0,z1,z4,z22,z6]),(0,[z88,z1,z2,z284,z26,z6]),(0,[z0,z1,z2,z4,z770,z6]),(0,[z0,z1,z243,z4,z19,z22]),(0,[z0,z18,z4,z5,z6,z129]),(0,[z1,z18,z116,z4,z5,z6])],[(0,[z0,z2,z771,z4,z5,z6]),(0,[z35,z85,z2,z4,z5,z6]),(0,[z0,z1,z4,z103,z22,z6]),(0,[z15,z0,z2,z4,z339,z6]),(0,[z15,z0,z2,z4,z450,z19]),(0,[z0,z1,z17,z9,z19,z6]),(0,[z0,z1,z4,z450,z19,z22]),(0,[z0,z54,z2,z4,z495,z6]),(0,[z0,z1,z2,z4,z772,z6]),(0,[z0,z1,z190,z7,z4,z6])],[(0,[z35,z1,z2,z4,z773,z6]),(0,[z303,z1,z274,z4,z5,z6]),(0,[z1,z774,z2,z4,z5,z6]),(0,[z66,z1,z2,z4,z228,z6])],[(0,[z0,z1,z2,z4,z775,z6]),(0,[z0,z776,z2,z4,z5,z6]),(0,[z0,z561,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z777,z6]),(0,[z0,z778,z2,z4,z5,z6]),(0,[z0,z1,z2,z779,z4,z77])],[(0,[z0,z2,z4,z5,z6,z780]),(0,[z781,z0,z2,z4,z5,z6]),(0,[z388,z0,z2,z5,z246,z6]),(0,[z0,z1,z2,z782,z5,z6]),(0,[z0,z1,z783,z4,z5,z6]),(0,[z0,z2,z4,z5,z6,z784]),(0,[z0,z1,z2,z9,z433,z6]),(0,[z0,z1,z2,z9,z772,z6])]],
   [[(0,[z35,z297,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z785,z6]),(0,[z373,z1,z169,z4,z5,z6]),(0,[z0,z1,z2,z276,z5,z6])],[(0,[z0,z786,z2,z4,z5,z6]),(0,[z0,z117,z4,z5,z22,z6])],[(0,[z15,z35,z18,z4,z5,z6]),(0,[z0,z1,z2,z4,z450,z6]),(0,[z0,z1,z2,z787,z5,z6]),(0,[z0,z577,z2,z4,z317,z6]),(0,[z0,z1,z9,z5,z22,z6])],[(0,[z58,z1,z18,z8,z5,z6]),(0,[z58,z1,z2,z5,z482,z6]),(0,[z0,z1,z2,z788,z5,z6]),(0,[z0,z74,z55,z9,z5,z6]),(0,[z0,z1,z18,z433,z4,z6])],[(0,[z40,z1,z139,z4,z31,z6]),(0,[z0,z2,z4,z5,z789,z6]),(0,[z790,z2,z4,z5,z11,z6]),(0,[z0,z791,z2,z4,z11,z6]),(0,[z0,z1,z4,z19,z677,z6]),(0,[z0,z1,z2,z792,z4,z6])],[(0,[z0,z793,z2,z4,z5,z6]),(0,[z15,z0,z2,z384,z5,z6]),(0,[z0,z794,z2,z4,z5,z6]),(0,[z0,z1,z2,z9,z450,z6]),(0,[z0,z1,z795,z4,z5,z6])],[(0,[z0,z1,z2,z406,z5,z6]),(0,[z0,z1,z2,z7,z4,z368]),(0,[z0,z1,z433,z4,z5,z22]),(0,[z0,z313,z56,z2,z7,z4])],[(0,[z0,z493,z2,z4,z132,z6]),(0,[z0,z796,z2,z4,z5,z6])],[(0,[z35,z1,z2,z114,z4,z6]),(0,[z0,z2,z4,z5,z6,z797]),(0,[z0,z1,z18,z25,z4,z31]),(0,[z1,z136,z2,z5,z26,z6]),(0,[z0,z1,z2,z506,z529,z6]),(0,[z798,z1,z2,z4,z5,z6])],[(0,[z0,z347,z2,z4,z148,z6]),(0,[z0,z799,z2,z4,z5,z6]),(0,[z0,z1,z9,z37,z19,z6]),(0,[z1,z800,z2,z4,z5,z6]),(0,[z499,z1,z2,z4,z350,z6]),(0,[z259,z0,z2,z4,z350,z6]),(0,[z0,z1,z4,z295,z152,z6])],[(0,[z0,z1,z801,z4,z5,z6]),(0,[z15,z0,z133,z4,z5,z6]),(0,[z0,z1,z18,z4,z272,z6]),(0,[z136,z117,z2,z4,z5,z6])],[(0,[z35,z1,z2,z4,z5,z502]),(0,[z0,z1,z2,z353,z148,z6]),(0,[z15,z0,z2,z153,z5,z6]),(0,[z15,z0,z4,z5,z22,z11]),(0,[z0,z1,z4,z350,z22,z6]),(0,[z0,z2,z4,z31,z568,z77])],[(0,[z88,z1,z2,z4,z704,z6]),(0,[z0,z1,z2,z4,z135,z6]),(0,[z1,z144,z2,z75,z5,z6]),(0,[z0,z1,z356,z4,z19,z6]),(0,[z0,z1,z802,z4,z5,z6])],[(0,[z0,z1,z2,z4,z803,z6]),(0,[z0,z172,z2,z4,z31,z6]),(0,[z2,z4,z5,z14,z6,z575]),(0,[z15,z158,z2,z4,z5,z6]),(0,[z2,z4,z5,z11,z6,z580])],[(0,[z138,z52,z1,z2,z93,z6]),(0,[z15,z0,z2,z4,z31,z111]),(0,[z1,z2,z4,z5,z6,z804])],[(0,[z0,z1,z2,z5,z805,z6]),(0,[z0,z1,z2,z4,z806,z6]),(0,[z35,z1,z2,z807,z4,z6]),(0,[z1,z170,z75,z5,z14,z6]),(0,[z0,z1,z2,z26,z19,z6])],[(0,[z28,z112,z2,z5,z26,z6]),(0,[z0,z1,z808,z4,z5,z6]),(0,[z35,z1,z2,z406,z5,z30]),(0,[z0,z1,z5,z246,z412,z6]),(0,[z0,z1,z2,z4,z809,z6]),(0,[z15,z63,z2,z4,z5,z6]),(0,[z281,z0,z2,z4,z132,z6]),(0,[z810,z1,z2,z4,z29,z6]),(0,[z0,z2,z5,z26,z6,z575]),(0,[z0,z1,z345,z5,z256,z6])],[(0,[z15,z0,z2,z4,z135,z6]),(0,[z15,z2,z4,z5,z6,z580]),(0,[z0,z1,z18,z9,z365,z6])],[(0,[z35,z1,z18,z4,z29,z6]),(0,[z66,z1,z4,z5,z22,z6]),(0,[z0,z1,z2,z348,z29,z6]),(0,[z0,z1,z2,z4,z811,z6]),(0,[z0,z1,z2,z4,z812,z6])],[(0,[z35,z1,z18,z4,z19,z6]),(0,[z0,z1,z2,z4,z813,z6])],[(0,[z1,z2,z4,z5,z814,z6]),(0,[z0,z1,z2,z5,z815,z6]),(0,[z816,z1,z2,z4,z5,z6]),(0,[z15,z0,z2,z26,z19,z6])],[(0,[z202,z1,z2,z4,z5,z6]),(0,[z1,z2,z9,z19,z14,z6]),(0,[z817,z1,z2,z4,z5,z6]),(0,[z0,z56,z2,z7,z4,z11])],[(0,[z0,z347,z2,z4,z29,z6]),(0,[z15,z35,z25,z2,z4,z5]),(0,[z0,z1,z212,z4,z29,z6]),(0,[z0,z1,z170,z4,z708,z6]),(0,[z0,z1,z2,z4,z818,z6]),(0,[z1,z116,z2,z4,z390,z6]),(0,[z0,z1,z25,z2,z7,z26])],[(0,[z1,z514,z2,z4,z5,z14]),(0,[z0,z1,z819,z4,z5,z6]),(0,[z820,z1,z2,z4,z5,z6]),(0,[z0,z194,z2,z4,z29,z11]),(0,[z1,z322,z2,z7,z4,z6])],[(0,[z0,z1,z2,z353,z29,z6]),(0,[z15,z35,z2,z9,z4,z5]),(0,[z15,z563,z2,z4,z5,z6]),(0,[z160,z0,z55,z4,z5,z6]),(0,[z0,z1,z4,z135,z22,z6]),(0,[z0,z1,z2,z9,z7,z26])],[(0,[z572,z1,z139,z4,z5,z6]),(0,[z0,z172,z18,z4,z5,z6]),(0,[z1,z18,z5,z26,z14,z6]),(0,[z0,z47,z2,z5,z192,z6])],[(0,[z821,z0,z2,z4,z5,z6]),(0,[z0,z1,z5,z307,z218,z6]),(0,[z1,z2,z4,z5,z6,z822]),(0,[z1,z56,z322,z2,z7,z4])],[(0,[z15,z35,z2,z4,z5,z11]),(0,[z588,z0,z72,z4,z5,z6]),(0,[z0,z1,z2,z4,z823,z6]),(0,[z0,z1,z2,z5,z26,z451]),(0,[z499,z1,z2,z4,z29,z6]),(0,[z202,z85,z2,z4,z5,z6])],[(0,[z0,z824,z2,z4,z5,z6]),(0,[z0,z1,z519,z4,z5,z6]),(0,[z0,z2,z825,z4,z5,z6]),(0,[z499,z1,z2,z4,z19,z6]),(0,[z259,z0,z2,z4,z19,z6]),(0,[z0,z97,z2,z560,z5,z6])],[(0,[z0,z826,z2,z4,z5,z6]),(0,[z0,z2,z4,z5,z6,z827]),(0,[z0,z413,z2,z4,z132,z6]),(0,[z0,z1,z36,z37,z5,z6]),(0,[z0,z1,z168,z9,z29,z6]),(0,[z0,z1,z2,z747,z5,z6])],[(0,[z1,z2,z4,z228,z14,z6]),(0,[z1,z2,z4,z455,z14,z6]),(0,[z828,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z341,z31,z6])],[(0,[z106,z1,z130,z4,z148,z6]),(0,[z1,z2,z4,z339,z14,z6]),(0,[z0,z1,z519,z9,z5,z6]),(0,[z0,z1,z2,z26,z829,z6]),(0,[z1,z2,z4,z31,z6,z580])]],
   [[(0,[z0,z1,z617,z2,z7,z4]),(0,[z0,z1,z2,z574,z4,z31]),(0,[z1,z18,z136,z4,z5,z6])],[(0,[z2,z197,z4,z5,z11,z6]),(0,[z15,z0,z4,z5,z22,z111]),(0,[z0,z1,z169,z4,z29,z6]),(0,[z0,z1,z2,z661,z21,z6])],[(0,[z0,z1,z2,z4,z830,z6]),(0,[z78,z1,z4,z108,z22,z6]),(0,[z0,z1,z2,z9,z488,z6]),(0,[z0,z1,z169,z4,z19,z6])],[(0,[z0,z1,z2,z153,z148,z6]),(0,[z0,z1,z2,z831,z5,z6]),(0,[z0,z4,z37,z19,z11,z6]),(0,[z0,z2,z9,z31,z11,z6]),(0,[z0,z832,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z833,z6])],[(0,[z35,z1,z2,z7,z4,z14]),(0,[z99,z1,z2,z7,z4,z14]),(0,[z0,z2,z23,z5,z6,z334]),(0,[z60,z2,z4,z5,z11,z6]),(0,[z0,z1,z2,z260,z29,z6])],[(0,[z588,z0,z101,z4,z5,z6]),(0,[z0,z170,z4,z19,z11,z6]),(0,[z0,z834,z2,z4,z5,z6]),(0,[z0,z1,z343,z5,z256,z6]),(0,[z0,z1,z2,z7,z4,z31])],[(0,[z15,z144,z2,z4,z5,z6]),(0,[z0,z1,z190,z4,z31,z6])],[(0,[z1,z144,z2,z4,z19,z6]),(0,[z0,z1,z597,z4,z5,z6])],[(0,[z0,z2,z4,z5,z11,z247]),(0,[z0,z1,z2,z9,z5,z161]),(0,[z0,z1,z2,z149,z31,z6]),(0,[z0,z413,z1,z2,z4,z6])],[(0,[z0,z1,z606,z4,z29,z6]),(0,[z15,z0,z2,z4,z5,z280]),(0,[z60,z1,z2,z5,z26,z6])],[(0,[z35,z1,z2,z4,z835,z6]),(0,[z35,z1,z2,z177,z5,z6]),(0,[z0,z1,z2,z31,z246,z6]),(0,[z0,z1,z18,z341,z5,z6])],[(0,[z63,z2,z4,z45,z5,z6]),(0,[z0,z836,z2,z4,z5,z6]),(0,[z0,z1,z220,z341,z5,z6])],[(0,[z0,z1,z2,z4,z837,z6]),(0,[z40,z1,z4,z5,z431,z6]),(0,[z0,z1,z2,z217,z5,z6]),(0,[z15,z0,z597,z4,z5,z6]),(0,[z0,z1,z2,z114,z26,z6]),(0,[z0,z1,z4,z270,z22,z6]),(0,[z0,z1,z18,z838,z5,z6]),(0,[z839,z1,z2,z4,z5,z6])],[(0,[z0,z1,z4,z5,z840,z6]),(0,[z65,z197,z72,z4,z5,z6]),(0,[z0,z1,z2,z155,z31,z6])],[(0,[z0,z413,z1,z4,z22,z6]),(0,[z0,z1,z2,z4,z5,z841]),(0,[z0,z1,z4,z390,z22,z6])],[(0,[z28,z41,z2,z4,z5,z6]),(0,[z1,z2,z4,z350,z14,z6]),(0,[z1,z5,z26,z22,z14,z6]),(0,[z0,z1,z2,z4,z842,z6]),(0,[z0,z105,z23,z5,z22,z6]),(0,[z0,z1,z177,z5,z22,z6])],[(0,[z1,z522,z2,z93,z5,z6]),(0,[z0,z2,z348,z5,z11,z6]),(0,[z0,z2,z4,z5,z6,z843]),(0,[z844,z1,z2,z4,z5,z6])],[(0,[z15,z0,z2,z4,z5,z300]),(0,[z0,z64,z18,z4,z143,z6]),(0,[z15,z0,z18,z4,z5,z32]),(0,[z1,z2,z4,z29,z6,z286]),(0,[z0,z1,z261,z4,z365,z6]),(0,[z0,z1,z2,z9,z845,z6])],[(0,[z0,z1,z2,z846,z5,z6]),(0,[z52,z1,z18,z93,z5,z6]),(0,[z0,z2,z4,z5,z6,z847]),(0,[z0,z1,z2,z4,z848,z6])],[(0,[z0,z105,z2,z703,z5,z6]),(0,[z35,z2,z4,z29,z11,z6]),(0,[z15,z18,z4,z5,z14,z6]),(0,[z0,z1,z2,z9,z5,z184]),(0,[z0,z1,z437,z4,z295,z6])],[(0,[z0,z71,z2,z353,z5,z6]),(0,[z0,z2,z5,z246,z11,z6]),(0,[z0,z1,z18,z149,z5,z6]),(0,[z0,z1,z18,z4,z492,z6]),(0,[z0,z466,z2,z7,z4,z6])],[(0,[z0,z1,z2,z4,z849,z6]),(0,[z52,z1,z93,z5,z22,z6]),(0,[z1,z2,z9,z5,z6,z159]),(0,[z194,z291,z2,z4,z5,z11]),(0,[z0,z1,z18,z9,z5,z22]),(0,[z0,z313,z4,z5,z22,z6]),(0,[z0,z1,z437,z7,z4,z6])],[(0,[z0,z850,z2,z4,z5,z6]),(0,[z1,z851,z2,z5,z26,z6])],[(0,[z0,z1,z852,z4,z5,z6]),(0,[z15,z0,z18,z2,z9,z5])],[(0,[z58,z1,z2,z657,z5,z6]),(0,[z35,z1,z2,z7,z4,z6]),(0,[z35,z1,z2,z29,z26,z6]),(0,[z0,z1,z361,z9,z5,z6]),(0,[z853,z0,z2,z4,z5,z6]),(0,[z0,z2,z4,z31,z6,z575]),(0,[z854,z0,z2,z5,z26,z6])],[(0,[z0,z2,z5,z237,z11,z6]),(0,[z116,z2,z4,z5,z11,z6])],[(0,[z388,z0,z2,z4,z5,z6]),(0,[z35,z1,z2,z4,z5,z247]),(0,[z58,z2,z8,z5,z11,z6]),(0,[z0,z2,z75,z527,z5,z6]),(0,[z0,z84,z283,z4,z5,z6]),(0,[z0,z855,z4,z5,z22,z6]),(0,[z535,z1,z4,z5,z152,z6])],[(0,[z61,z1,z2,z341,z5,z6])],[(0,[z0,z1,z2,z856,z5,z6]),(0,[z138,z202,z1,z2,z4,z6]),(0,[z1,z18,z4,z50,z14,z6]),(0,[z563,z1,z2,z244,z5,z6]),(0,[z0,z1,z89,z4,z29,z6])],[(0,[z857,z1,z2,z4,z5,z6]),(0,[z35,z209,z2,z4,z5,z6]),(0,[z1,z2,z4,z5,z6,z858])],[(0,[z42,z112,z2,z4,z5,z6]),(0,[z0,z859,z2,z4,z5,z6]),(0,[z860,z1,z2,z4,z5,z6]),(0,[z15,z0,z56,z18,z4,z5]),(0,[z0,z2,z9,z5,z129,z44]),(0,[z0,z2,z4,z200,z6,z129])],[(0,[z0,z1,z153,z5,z22,z6])]],
   [[(0,[z0,z2,z4,z527,z29,z6]),(0,[z0,z561,z2,z7,z4,z6]),(0,[z0,z1,z4,z861,z22,z6]),(0,[z0,z1,z169,z4,z39,z6])],[(0,[z0,z2,z4,z527,z19,z6]),(0,[z0,z1,z2,z7,z4,z87]),(0,[z1,z18,z4,z31,z14,z6]),(0,[z563,z1,z2,z4,z29,z6]),(0,[z0,z47,z2,z45,z19,z6]),(0,[z0,z1,z2,z4,z19,z862]),(0,[z0,z1,z56,z18,z7,z4]),(0,[z0,z1,z2,z863,z5,z6]),(0,[z1,z322,z2,z4,z31,z6])],[(0,[z0,z2,z4,z5,z6,z864]),(0,[z1,z2,z4,z5,z6,z865]),(0,[z563,z1,z2,z4,z19,z6]),(0,[z1,z2,z4,z5,z866,z6]),(0,[z0,z74,z55,z7,z4,z6]),(0,[z867,z1,z2,z4,z5,z6]),(0,[z241,z0,z1,z2,z6,z68]),(0,[z0,z1,z4,z818,z22,z6])],[(0,[z0,z1,z4,z323,z22,z6]),(0,[z0,z1,z2,z4,z868,z6]),(0,[z0,z1,z2,z4,z869,z6]),(0,[z61,z1,z190,z4,z5,z6])],[(0,[z0,z211,z4,z5,z22,z6]),(0,[z0,z1,z2,z4,z870,z6]),(0,[z0,z871,z2,z4,z5,z6]),(0,[z0,z1,z2,z661,z5,z26]),(0,[z0,z25,z398,z2,z5,z26])],[(0,[z0,z1,z2,z4,z722,z6]),(0,[z872,z1,z2,z4,z5,z6]),(0,[z15,z535,z2,z4,z5,z6]),(0,[z0,z1,z357,z4,z19,z6]),(0,[z0,z1,z4,z29,z365,z6]),(0,[z0,z333,z2,z9,z5,z44])],[(0,[z48,z71,z2,z4,z5,z6]),(0,[z0,z1,z873,z4,z5,z6]),(0,[z35,z1,z56,z2,z7,z4]),(0,[z15,z0,z183,z4,z22,z6]),(0,[z0,z1,z25,z2,z5,z26])],[(0,[z0,z74,z2,z348,z5,z6]),(0,[z874,z1,z2,z4,z5,z6]),(0,[z875,z0,z2,z4,z5,z6]),(0,[z0,z876,z2,z9,z5,z6])],[(0,[z0,z1,z242,z4,z19,z6]),(0,[z15,z0,z2,z4,z868,z6]),(0,[z0,z314,z2,z4,z272,z6]),(0,[z0,z1,z18,z4,z327,z6]),(0,[z0,z1,z2,z9,z5,z26])],[(0,[z65,z0,z164,z4,z5,z6]),(0,[z1,z2,z4,z31,z14,z77]),(0,[z0,z1,z2,z877,z4,z6])],[(0,[z35,z1,z4,z29,z19,z6]),(0,[z0,z1,z2,z878,z5,z6]),(0,[z0,z1,z791,z2,z4,z6]),(0,[z0,z2,z23,z879,z5,z6]),(0,[z15,z0,z2,z4,z350,z6]),(0,[z0,z2,z755,z5,z11,z6]),(0,[z0,z1,z2,z4,z880,z19]),(0,[z0,z2,z4,z5,z6,z881])],[(0,[z0,z59,z1,z169,z4,z6])],[(0,[z0,z1,z882,z4,z5,z6]),(0,[z0,z1,z2,z4,z883,z6]),(0,[z0,z1,z4,z884,z22,z6])],[(0,[z106,z297,z2,z4,z5,z6]),(0,[z58,z258,z2,z4,z5,z6]),(0,[z0,z1,z2,z885,z4,z6]),(0,[z1,z361,z4,z5,z14,z6]),(0,[z0,z2,z886,z5,z11,z6])],[(0,[z88,z1,z2,z4,z121,z6]),(0,[z35,z1,z2,z4,z31,z14]),(0,[z99,z1,z2,z4,z31,z14]),(0,[z0,z59,z18,z4,z132,z6]),(0,[z0,z36,z37,z5,z11,z6]),(0,[z0,z1,z2,z4,z5,z887]),(0,[z0,z178,z2,z4,z31,z6]),(0,[z1,z322,z220,z4,z5,z6])],[(0,[z1,z437,z4,z5,z14,z6]),(0,[z0,z1,z2,z433,z4,z22])],[(0,[z2,z4,z19,z14,z11,z6]),(0,[z0,z1,z37,z479,z19,z6]),(0,[z0,z1,z597,z4,z888,z6]),(0,[z889,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z890,z6]),(0,[z0,z1,z2,z891,z5,z6]),(0,[z0,z1,z624,z2,z4,z31]),(0,[z0,z1,z2,z892,z5,z6]),(0,[z296,z1,z2,z4,z31,z77])],[(0,[z0,z1,z18,z4,z31,z77])],[(0,[z0,z1,z2,z4,z893,z6]),(0,[z535,z1,z2,z4,z5,z6]),(0,[z1,z2,z4,z5,z14,z599]),(0,[z1,z2,z177,z5,z14,z6]),(0,[z0,z1,z2,z4,z894,z6])],[(0,[z10,z48,z2,z9,z5,z6]),(0,[z0,z1,z2,z5,z895,z6]),(0,[z1,z322,z4,z5,z22,z6]),(0,[z0,z1,z2,z9,z5,z233])],[(0,[z682,z1,z2,z4,z5,z14]),(0,[z0,z1,z2,z896,z5,z6]),(0,[z1,z2,z4,z19,z6,z897])],[(0,[z898,z1,z2,z4,z5,z6]),(0,[z110,z0,z1,z328,z6,z27]),(0,[z535,z1,z2,z9,z5,z6])],[(0,[z0,z105,z2,z879,z5,z6]),(0,[z319,z1,z447,z4,z5,z6]),(0,[z0,z4,z5,z531,z6,z568])],[(0,[z397,z112,z2,z4,z5,z6]),(0,[z1,z13,z4,z5,z528,z6]),(0,[z0,z1,z447,z4,z29,z6])],[(0,[z1,z4,z5,z22,z6,z580]),(0,[z296,z178,z2,z4,z5,z6])],[(0,[z0,z84,z2,z4,z29,z6]),(0,[z0,z1,z2,z7,z217,z6]),(0,[z0,z105,z2,z23,z29,z6]),(0,[z0,z1,z133,z113,z5,z6]),(0,[z0,z899,z2,z4,z5,z6]),(0,[z0,z178,z18,z4,z5,z6])],[(0,[z0,z1,z900,z4,z5,z6]),(0,[z0,z105,z2,z23,z19,z6]),(0,[z0,z1,z4,z5,z6,z901]),(0,[z0,z1,z18,z4,z200,z6]),(0,[z319,z1,z2,z4,z141,z6])],[(0,[z10,z0,z2,z348,z5,z6]),(0,[z65,z0,z624,z4,z5,z6]),(0,[z1,z2,z4,z19,z6,z580]),(0,[z0,z1,z18,z4,z124,z6]),(0,[z0,z117,z2,z4,z327,z6]),(0,[z202,z209,z2,z4,z5,z6])],[(0,[z15,z0,z2,z4,z19,z6]),(0,[z322,z2,z4,z5,z11,z6])],[(0,[z0,z2,z527,z37,z5,z6]),(0,[z1,z291,z2,z5,z26,z6]),(0,[z0,z1,z519,z7,z4,z6]),(0,[z0,z466,z2,z4,z31,z6])],[(0,[z138,z1,z2,z4,z108,z6]),(0,[z35,z1,z2,z4,z270,z6]),(0,[z35,z156,z2,z4,z5,z6]),(0,[z0,z1,z75,z5,z6,z134]),(0,[z0,z1,z437,z4,z31,z6]),(0,[z1,z902,z2,z5,z26,z6])]],
   [[(0,[z15,z0,z2,z4,z5,z598]),(0,[z58,z1,z2,z329,z5,z6]),(0,[z0,z1,z2,z903,z5,z6]),(0,[z0,z1,z2,z5,z904,z6]),(0,[z0,z2,z9,z19,z11,z6]),(0,[z0,z1,z2,z439,z29,z6])],[(0,[z35,z1,z4,z5,z22,z14]),(0,[z35,z2,z4,z5,z128,z30]),(0,[z0,z1,z283,z4,z29,z6]),(0,[z0,z1,z2,z905,z5,z6]),(0,[z110,z0,z1,z2,z453,z6]),(0,[z15,z0,z2,z7,z26,z6])],[(0,[z35,z1,z2,z4,z31,z6]),(0,[z0,z1,z283,z4,z19,z6]),(0,[z0,z1,z2,z906,z4,z6]),(0,[z0,z1,z18,z4,z455,z6])],[(0,[z0,z1,z2,z4,z31,z69])],[],[(0,[z0,z1,z2,z907,z5,z6]),(0,[z0,z1,z7,z4,z218,z6])],[(0,[z106,z1,z130,z4,z33,z6]),(0,[z0,z2,z4,z908,z5,z6]),(0,[z0,z1,z2,z909,z5,z6]),(0,[z15,z0,z18,z5,z26,z6]),(0,[z1,z2,z4,z5,z6,z897])],[(0,[z0,z910,z2,z4,z5,z6]),(0,[z0,z172,z2,z149,z5,z6]),(0,[z15,z0,z2,z906,z4,z6]),(0,[z0,z1,z356,z4,z5,z6]),(0,[z911,z1,z2,z4,z29,z6])],[(0,[z0,z1,z2,z5,z912,z6]),(0,[z761,z1,z18,z4,z5,z6]),(0,[z102,z0,z2,z5,z254,z6]),(0,[z0,z1,z2,z4,z829,z6])],[(0,[z0,z1,z4,z5,z450,z22]),(0,[z0,z1,z597,z7,z4,z6])],[(0,[z0,z1,z2,z153,z33,z6]),(0,[z15,z2,z4,z5,z14,z111]),(0,[z0,z1,z2,z4,z913,z6]),(0,[z0,z561,z2,z4,z31,z6]),(0,[z0,z914,z2,z4,z5,z6]),(0,[z0,z466,z18,z4,z5,z6]),(0,[z0,z2,z7,z4,z6,z129])],[(0,[z0,z1,z2,z915,z5,z6]),(0,[z1,z139,z4,z5,z6,z294]),(0,[z0,z2,z4,z103,z11,z6]),(0,[z15,z0,z2,z909,z5,z6])],[(0,[z0,z1,z4,z477,z22,z6]),(0,[z0,z1,z244,z5,z22,z6]),(0,[z0,z74,z55,z4,z31,z6]),(0,[z1,z2,z389,z37,z5,z6]),(0,[z0,z2,z4,z870,z132,z6]),(0,[z15,z0,z356,z4,z5,z6]),(0,[z0,z1,z2,z9,z183,z6]),(0,[z0,z1,z2,z4,z754,z6]),(0,[z916,z1,z2,z5,z26,z6]),(0,[z0,z1,z2,z276,z31,z6])],[(0,[z0,z1,z514,z4,z5,z22]),(0,[z1,z2,z4,z5,z6,z580]),(0,[z35,z1,z2,z4,z402,z6]),(0,[z34,z1,z2,z171,z5,z6])],[(0,[z0,z55,z520,z4,z5,z6]),(0,[z35,z1,z18,z4,z5,z6]),(0,[z0,z1,z2,z433,z4,z123]),(0,[z917,z1,z2,z4,z5,z6])],[(0,[z35,z1,z220,z4,z5,z6]),(0,[z0,z1,z18,z4,z339,z6]),(0,[z0,z1,z2,z339,z26,z6])],[(0,[z0,z1,z2,z103,z26,z6]),(0,[z0,z1,z2,z4,z918,z6]),(0,[z0,z1,z9,z5,z531,z6])],[(0,[z35,z1,z18,z9,z5,z6]),(0,[z0,z2,z406,z5,z6,z128]),(0,[z0,z2,z9,z5,z11,z6]),(0,[z0,z1,z4,z272,z22,z6]),(0,[z0,z1,z2,z919,z4,z6])],[(0,[z0,z920,z2,z4,z5,z6]),(0,[z35,z0,z1,z2,z4,z450]),(0,[z0,z1,z2,z406,z31,z6]),(0,[z99,z0,z1,z2,z4,z450]),(0,[z0,z1,z481,z4,z19,z6]),(0,[z0,z1,z2,z9,z123,z6]),(0,[z0,z4,z5,z22,z6,z575]),(0,[z0,z1,z2,z39,z6,z717])],[(0,[z1,z2,z9,z5,z6,z304]),(0,[z0,z1,z2,z779,z4,z31])],[(0,[z0,z1,z18,z7,z4,z22])],[(0,[z0,z347,z2,z9,z5,z6]),(0,[z0,z1,z212,z9,z5,z6]),(0,[z0,z1,z2,z921,z4,z6]),(0,[z0,z105,z2,z5,z254,z6]),(0,[z102,z0,z2,z571,z5,z6]),(0,[z1,z291,z2,z384,z5,z6]),(0,[z0,z2,z4,z19,z6,z575]),(0,[z0,z117,z2,z5,z26,z6])],[(0,[z0,z2,z211,z5,z26,z6]),(0,[z35,z1,z2,z166,z5,z6]),(0,[z59,z2,z4,z132,z14,z6]),(0,[z15,z136,z2,z4,z5,z6]),(0,[z922,z1,z2,z4,z5,z6]),(0,[z0,z194,z2,z9,z5,z11]),(0,[z0,z561,z18,z4,z5,z6]),(0,[z0,z1,z190,z341,z5,z6])],[(0,[z499,z1,z2,z4,z5,z6]),(0,[z2,z211,z4,z5,z14,z6]),(0,[z0,z1,z923,z4,z5,z6]),(0,[z0,z1,z361,z7,z4,z6]),(0,[z924,z1,z2,z4,z5,z6]),(0,[z15,z0,z2,z4,z5,z478]),(0,[z0,z1,z4,z37,z365,z6]),(0,[z1,z136,z2,z4,z19,z6]),(0,[z67,z0,z1,z483,z5,z6])],[(0,[z0,z1,z2,z26,z122,z6]),(0,[z0,z1,z2,z5,z246,z6]),(0,[z925,z1,z2,z4,z5,z6]),(0,[z15,z60,z2,z4,z5,z6]),(0,[z0,z1,z2,z433,z4,z31]),(0,[z0,z1,z18,z276,z5,z6])],[(0,[z0,z1,z2,z4,z611,z6]),(0,[z0,z1,z2,z4,z926,z6]),(0,[z1,z2,z4,z5,z927,z6]),(0,[z0,z333,z2,z4,z295,z6]),(0,[z0,z1,z220,z276,z5,z6])],[(0,[z0,z2,z4,z350,z11,z6]),(0,[z928,z0,z2,z4,z5,z6]),(0,[z0,z1,z18,z4,z450,z6]),(0,[z0,z1,z2,z4,z450,z77]),(0,[z499,z1,z2,z9,z5,z6])],[(0,[z138,z88,z1,z2,z4,z6])],[(0,[z0,z1,z2,z9,z611,z6]),(0,[z52,z1,z2,z5,z80,z6]),(0,[z0,z1,z2,z4,z477,z6]),(0,[z0,z1,z2,z244,z29,z6]),(0,[z0,z1,z2,z4,z929,z6]),(0,[z0,z2,z23,z5,z370,z6]),(0,[z0,z1,z4,z930,z218,z6]),(0,[z0,z1,z56,z2,z433,z4]),(0,[z1,z2,z4,z350,z6,z304])],[(0,[z15,z0,z2,z646,z4,z5]),(0,[z88,z0,z1,z169,z4,z6]),(0,[z1,z931,z2,z4,z5,z6]),(0,[z0,z1,z169,z4,z5,z6])],[(0,[z28,z112,z2,z4,z29,z6]),(0,[z106,z1,z274,z4,z5,z6]),(0,[z1,z18,z4,z19,z14,z6]),(0,[z932,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z933,z5,z6])],[(0,[z28,z112,z2,z4,z19,z6]),(0,[z0,z1,z2,z9,z477,z6]),(0,[z1,z687,z2,z570,z4,z6]),(0,[z0,z1,z2,z752,z5,z6]),(0,[z0,z1,z2,z4,z934,z6]),(0,[z15,z0,z2,z5,z26,z11]),(0,[z0,z1,z170,z9,z19,z6]),(0,[z0,z1,z2,z350,z26,z6]),(0,[z0,z1,z437,z4,z935,z6])]],
   [[(0,[z193,z1,z2,z4,z284,z6]),(0,[z156,z2,z4,z5,z14,z6]),(0,[z0,z1,z18,z4,z5,z234]),(0,[z319,z1,z2,z4,z29,z6]),(0,[z0,z1,z169,z9,z5,z6])],[(0,[z35,z1,z328,z4,z5,z6]),(0,[z66,z2,z4,z5,z11,z6]),(0,[z0,z1,z4,z369,z22,z6]),(0,[z0,z936,z2,z4,z19,z6]),(0,[z202,z1,z2,z4,z31,z6]),(0,[z0,z496,z2,z206,z4,z6])],[(0,[z1,z144,z2,z4,z5,z6]),(0,[z35,z1,z2,z5,z246,z30]),(0,[z0,z105,z2,z571,z5,z6])],[(0,[z0,z1,z2,z4,z937,z6]),(0,[z0,z938,z2,z4,z5,z6]),(0,[z1,z2,z4,z285,z14,z6])],[(0,[z0,z1,z18,z4,z135,z6]),(0,[z0,z1,z169,z4,z6,z27])],[(0,[z66,z1,z2,z348,z5,z6]),(0,[z15,z0,z18,z25,z4,z5]),(0,[z0,z1,z519,z4,z270,z6]),(0,[z0,z1,z18,z4,z803,z6]),(0,[z0,z939,z2,z4,z5,z6])],[(0,[z0,z940,z2,z4,z5,z6]),(0,[z66,z1,z2,z5,z26,z6]),(0,[z0,z2,z4,z5,z6,z575]),(0,[z15,z0,z4,z29,z22,z6]),(0,[z1,z941,z2,z4,z19,z6]),(0,[z0,z1,z942,z4,z22,z6])],[(0,[z0,z1,z2,z4,z943,z6]),(0,[z0,z1,z18,z26,z19,z6]),(0,[z0,z1,z2,z944,z19,z6]),(0,[z0,z1,z2,z7,z4,z642])],[(0,[z1,z2,z4,z173,z14,z6]),(0,[z0,z1,z519,z4,z31,z6]),(0,[z0,z1,z4,z945,z22,z6]),(0,[z0,z1,z946,z4,z5,z6]),(0,[z0,z1,z56,z2,z7,z341])],[(0,[z0,z1,z2,z9,z5,z503]),(0,[z947,z1,z2,z4,z5,z6]),(0,[z0,z1,z36,z37,z31,z6]),(0,[z0,z1,z4,z355,z19,z6]),(0,[z0,z1,z9,z223,z19,z6]),(0,[z61,z1,z2,z276,z5,z6])],[],[(0,[z35,z1,z2,z433,z4,z6]),(0,[z35,z2,z4,z5,z6,z129]),(0,[z0,z1,z948,z4,z5,z6]),(0,[z0,z1,z170,z949,z5,z6]),(0,[z950,z1,z2,z5,z26,z6])],[(0,[z0,z1,z2,z951,z5,z6]),(0,[z952,z0,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z953,z6]),(0,[z1,z4,z123,z22,z14,z6]),(0,[z0,z1,z2,z7,z4,z698]),(0,[z15,z0,z2,z5,z307,z6]),(0,[z947,z1,z2,z9,z5,z6])],[(0,[z0,z1,z2,z4,z954,z6]),(0,[z0,z258,z2,z5,z26,z6]),(0,[z99,z172,z2,z4,z5,z14]),(0,[z202,z1,z18,z4,z5,z6])],[(0,[z1,z2,z4,z5,z6,z955]),(0,[z0,z956,z2,z4,z5,z6]),(0,[z0,z957,z2,z9,z5,z6])],[(0,[z0,z1,z2,z958,z5,z6]),(0,[z1,z18,z4,z5,z14,z6])],[(0,[z0,z71,z2,z4,z148,z6]),(0,[z0,z1,z2,z4,z959,z6]),(0,[z78,z1,z2,z4,z157,z6]),(0,[z0,z1,z137,z625,z2,z6])],[(0,[z78,z2,z4,z108,z11,z6]),(0,[z42,z1,z2,z4,z29,z6]),(0,[z0,z1,z949,z4,z5,z6]),(0,[z0,z1,z960,z7,z4,z6])],[(0,[z0,z1,z2,z5,z961,z6]),(0,[z35,z1,z2,z4,z272,z6]),(0,[z0,z47,z2,z879,z5,z6]),(0,[z0,z1,z2,z671,z39,z6]),(0,[z0,z1,z2,z21,z39,z6]),(0,[z889,z1,z2,z7,z4,z6])],[(0,[z10,z48,z2,z7,z4,z6]),(0,[z0,z1,z519,z4,z402,z6]),(0,[z0,z1,z2,z7,z4,z233]),(0,[z0,z1,z597,z4,z31,z6])],[],[(0,[z1,z4,z5,z412,z14,z6]),(0,[z0,z1,z371,z4,z19,z6]),(0,[z535,z1,z2,z7,z4,z6])],[(0,[z40,z139,z4,z5,z11,z6]),(0,[z35,z1,z2,z4,z365,z6]),(0,[z0,z1,z2,z4,z962,z6])],[(0,[z1,z2,z197,z4,z19,z6]),(0,[z0,z1,z2,z963,z4,z6]),(0,[z1,z964,z2,z4,z5,z6]),(0,[z15,z0,z2,z21,z39,z6]),(0,[z60,z1,z2,z4,z29,z6]),(0,[z0,z2,z4,z29,z6,z129]),(0,[z0,z235,z4,z5,z310,z6])],[(0,[z58,z1,z2,z505,z5,z6]),(0,[z0,z1,z4,z29,z551,z6]),(0,[z0,z1,z2,z217,z31,z6]),(0,[z60,z1,z2,z4,z19,z6])],[(0,[z0,z1,z2,z965,z4,z6]),(0,[z0,z1,z2,z217,z103,z6]),(0,[z1,z2,z26,z19,z14,z6]),(0,[z1,z2,z9,z7,z14,z6]),(0,[z1,z116,z2,z5,z26,z6])],[(0,[z308,z1,z519,z4,z5,z6]),(0,[z0,z1,z2,z4,z966,z6]),(0,[z0,z561,z2,z4,z272,z6]),(0,[z1,z967,z2,z4,z5,z6]),(0,[z0,z968,z2,z4,z5,z6]),(0,[z969,z0,z1,z2,z4,z6]),(0,[z0,z1,z2,z970,z5,z6])],[(0,[z58,z1,z2,z380,z5,z6]),(0,[z1,z2,z4,z814,z108,z6]),(0,[z0,z2,z4,z270,z11,z6]),(0,[z0,z1,z2,z350,z237,z6]),(0,[z0,z1,z2,z155,z327,z6])],[(0,[z0,z2,z4,z527,z5,z6]),(0,[z0,z1,z971,z4,z5,z6]),(1,[z35,z1,z18,z9,z5]),(0,[z0,z1,z2,z4,z972,z6])],[(0,[z563,z1,z2,z4,z5,z6]),(0,[z0,z71,z2,z4,z29,z6]),(0,[z0,z2,z4,z390,z11,z6]),(0,[z0,z1,z36,z223,z5,z6])],[(0,[z0,z1,z2,z4,z973,z6]),(0,[z0,z2,z177,z5,z11,z6]),(0,[z0,z1,z18,z4,z31,z22])],[(0,[z0,z974,z1,z2,z4,z6])]],
   [[(0,[z264,z1,z2,z93,z5,z6]),(0,[z0,z1,z4,z5,z975,z6]),(0,[z0,z1,z4,z386,z19,z6]),(0,[z563,z1,z2,z9,z5,z6]),(0,[z0,z1,z2,z4,z5,z976]),(0,[z0,z1,z2,z270,z26,z6]),(0,[z202,z1,z328,z4,z5,z6]),(0,[z0,z977,z2,z9,z5,z6])],[(0,[z978,z0,z1,z2,z4,z6]),(0,[z35,z172,z2,z4,z5,z6]),(0,[z0,z1,z361,z4,z31,z6]),(0,[z0,z1,z4,z5,z979,z32]),(0,[z0,z1,z4,z295,z22,z6])],[(0,[z0,z1,z361,z4,z103,z6]),(0,[z15,z2,z7,z4,z14,z6]),(0,[z0,z1,z2,z4,z980,z6])],[(0,[z1,z2,z29,z26,z14,z6]),(0,[z0,z54,z2,z4,z143,z6])],[(0,[z297,z0,z2,z5,z26,z6]),(0,[z52,z2,z93,z5,z11,z6]),(0,[z0,z1,z217,z5,z22,z6]),(0,[z0,z1,z18,z4,z5,z300]),(0,[z0,z446,z2,z4,z5,z11]),(0,[z0,z18,z314,z4,z5,z6])],[(0,[z0,z1,z607,z4,z123,z6]),(0,[z0,z1,z56,z190,z7,z4])],[(0,[z0,z1,z2,z4,z981,z6]),(0,[z0,z1,z170,z37,z19,z6])],[],[(0,[z0,z1,z2,z4,z982,z6]),(0,[z99,z1,z2,z149,z5,z14])],[(0,[z0,z1,z2,z4,z983,z6]),(0,[z35,z1,z2,z4,z5,z984]),(0,[z102,z0,z2,z23,z5,z6]),(0,[z0,z1,z985,z2,z26,z6]),(0,[z0,z313,z2,z5,z26,z6])],[(0,[z1,z2,z4,z5,z986,z6]),(0,[z0,z1,z261,z26,z19,z6])],[(0,[z0,z2,z4,z987,z5,z6]),(0,[z1,z2,z166,z5,z14,z6]),(0,[z65,z0,z72,z4,z173,z6]),(0,[z1,z988,z2,z4,z5,z6]),(0,[z0,z1,z4,z492,z22,z6]),(0,[z0,z989,z2,z4,z5,z6]),(0,[z0,z2,z4,z5,z990,z6])],[(0,[z35,z314,z2,z4,z5,z6]),(0,[z0,z1,z2,z113,z29,z6])],[(0,[z42,z71,z2,z4,z5,z6]),(0,[z226,z41,z2,z4,z5,z6]),(0,[z0,z991,z2,z4,z5,z6]),(0,[z1,z266,z4,z5,z6,z294])],[(0,[z0,z2,z153,z5,z11,z6]),(0,[z0,z1,z2,z992,z5,z6]),(0,[z15,z0,z38,z4,z5,z6]),(0,[z0,z1,z4,z200,z22,z6])],[(0,[z0,z1,z2,z5,z993,z6]),(0,[z994,z0,z2,z4,z5,z6]),(0,[z0,z1,z2,z433,z26,z6]),(0,[z0,z156,z25,z2,z5,z26])],[(0,[z0,z1,z2,z4,z995,z6]),(0,[z0,z996,z2,z4,z5,z6]),(0,[z35,z1,z18,z7,z4,z6]),(0,[z0,z1,z997,z4,z5,z6]),(0,[z110,z0,z1,z137,z2,z6]),(0,[z998,z1,z2,z9,z5,z6]),(0,[z0,z333,z437,z4,z5,z6])],[(0,[z1,z2,z4,z5,z6,z999]),(0,[z0,z64,z2,z4,z252,z6]),(0,[z0,z1,z4,z29,z450,z6]),(0,[z0,z1,z2,z4,z1000,z6])],[(0,[z0,z2,z4,z323,z11,z6]),(0,[z35,z1,z2,z341,z5,z6]),(0,[z388,z0,z18,z4,z5,z6]),(0,[z1,z18,z389,z4,z5,z6]),(0,[z0,z2,z4,z143,z6,z275]),(0,[z0,z1,z2,z1001,z19,z6]),(0,[z110,z0,z1,z2,z6,z68]),(0,[z0,z1,z25,z2,z31,z26])],[(0,[z1,z2,z5,z307,z14,z6]),(0,[z0,z1,z4,z207,z22,z6])],[(0,[z0,z347,z2,z7,z4,z6]),(0,[z0,z1,z212,z7,z4,z6]),(0,[z0,z1,z4,z459,z22,z6]),(0,[z63,z105,z2,z23,z5,z6]),(0,[z0,z2,z4,z5,z11,z621]),(0,[z15,z158,z2,z4,z5,z111]),(0,[z0,z1,z2,z9,z31,z26]),(0,[z0,z4,z5,z152,z6,z129]),(0,[z145,z0,z1,z4,z455,z6])],[(0,[z0,z2,z4,z5,z1002,z6]),(0,[z1,z2,z9,z5,z14,z44]),(0,[z1,z2,z7,z26,z14,z6]),(0,[z0,z194,z2,z7,z4,z11]),(0,[z0,z4,z19,z22,z11,z6]),(0,[z0,z1,z2,z1003,z5,z6])],[(0,[z0,z105,z2,z23,z5,z6])],[(0,[z1,z2,z4,z5,z668,z14]),(0,[z0,z1,z2,z323,z26,z6]),(0,[z0,z1,z276,z5,z22,z6]),(0,[z0,z1,z447,z9,z5,z6])],[(0,[z15,z0,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z1004,z6]),(0,[z0,z413,z2,z4,z11,z6]),(0,[z0,z59,z209,z2,z4,z6]),(0,[z0,z1,z1005,z2,z19,z6]),(0,[z0,z333,z4,z5,z22,z6])],[(0,[z35,z64,z2,z4,z143,z6]),(0,[z0,z84,z2,z9,z5,z6]),(0,[z0,z1,z2,z348,z173,z6]),(0,[z0,z1,z36,z37,z272,z6]),(0,[z0,z1,z18,z4,z50,z22]),(0,[z499,z1,z2,z7,z4,z6]),(0,[z1,z1006,z2,z4,z5,z6])],[(1,[z1,z2,z4,z814,z6]),(0,[z35,z1,z190,z4,z5,z6]),(0,[z0,z1,z1007,z4,z5,z6]),(0,[z1008,z1,z2,z4,z5,z6]),(0,[z279,z1,z2,z4,z501,z6])],[(0,[z0,z1,z155,z5,z22,z6]),(0,[z0,z1,z2,z9,z141,z6])],[(0,[z0,z1,z2,z1009,z5,z6]),(0,[z35,z1,z2,z149,z5,z6]),(0,[z0,z64,z2,z574,z4,z6])],[(0,[z0,z2,z3,z45,z5,z6]),(0,[z10,z48,z2,z4,z31,z6]),(0,[z0,z1,z283,z4,z5,z6]),(0,[z1,z2,z4,z5,z6,z1010]),(0,[z1011,z1,z2,z4,z5,z6]),(0,[z0,z1,z18,z4,z5,z642]),(0,[z0,z1,z18,z4,z350,z6]),(0,[z0,z466,z2,z155,z5,z6])],[(0,[z0,z1,z4,z488,z412,z6]),(0,[z15,z373,z2,z4,z5,z6]),(0,[z91,z117,z2,z4,z5,z6])],[(0,[z35,z1,z2,z79,z4,z6]),(0,[z0,z1,z169,z7,z4,z6]),(0,[z535,z1,z2,z4,z31,z6])]],
   [[(0,[z35,z1,z4,z5,z412,z6]),(0,[z0,z1,z283,z9,z5,z6])],[(0,[z0,z1,z2,z4,z122,z6]),(0,[z0,z1,z2,z4,z1012,z6]),(0,[z138,z0,z1,z2,z9,z6]),(0,[z35,z1,z2,z155,z5,z6]),(0,[z0,z1,z2,z1013,z5,z6]),(0,[z0,z195,z55,z4,z5,z6]),(0,[z0,z1,z170,z75,z369,z6])],[(0,[z0,z1014,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z31,z367]),(0,[z1015,z1,z2,z4,z5,z6])],[(0,[z297,z2,z4,z93,z5,z6]),(0,[z78,z1,z2,z4,z436,z6]),(0,[z911,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z509,z506,z6])],[(0,[z28,z487,z2,z4,z5,z6]),(0,[z28,z1,z2,z353,z5,z6]),(0,[z290,z1,z130,z4,z5,z6]),(0,[z0,z1,z2,z9,z122,z6]),(0,[z0,z1016,z2,z4,z5,z6]),(0,[z0,z1,z1017,z4,z5,z6]),(0,[z0,z1,z190,z276,z5,z6])],[(0,[z0,z64,z1,z169,z4,z6]),(0,[z0,z1,z2,z4,z1018,z6]),(0,[z0,z1019,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z1020,z6]),(0,[z28,z255,z2,z4,z5,z6]),(1,[z0,z825,z4,z5,z6]),(0,[z0,z1,z2,z4,z1021,z6]),(0,[z0,z2,z4,z5,z870,z6]),(0,[z0,z1,z2,z4,z450,z22])],[(0,[z144,z314,z2,z4,z5,z6]),(0,[z0,z1022,z2,z4,z5,z6])],[(0,[z0,z1023,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z1024,z6]),(0,[z1,z2,z217,z5,z14,z6]),(0,[z1,z2,z433,z4,z14,z6]),(0,[z1,z322,z2,z5,z26,z6])],[(0,[z0,z1,z536,z4,z19,z6]),(0,[z1,z2,z380,z5,z6,z120]),(0,[z1025,z1,z2,z4,z5,z6]),(0,[z0,z1,z1026,z5,z26,z6])],[(0,[z52,z1,z2,z171,z5,z6]),(0,[z65,z0,z72,z4,z228,z6]),(0,[z0,z1,z2,z1027,z5,z6]),(0,[z15,z0,z2,z114,z4,z6]),(0,[z0,z1,z2,z114,z307,z6])],[(0,[z1,z2,z1028,z5,z14,z6])],[(0,[z0,z1,z4,z29,z412,z6]),(0,[z0,z1,z2,z1029,z5,z6]),(0,[z15,z291,z2,z4,z5,z6]),(0,[z0,z1,z18,z4,z365,z32]),(0,[z0,z466,z2,z4,z327,z6])],[(0,[z0,z1,z5,z26,z218,z6]),(0,[z1,z291,z2,z4,z19,z6]),(0,[z1030,z1,z2,z4,z5,z6])],[(0,[z0,z1,z18,z4,z5,z367])],[(0,[z15,z2,z4,z29,z14,z6]),(0,[z2,z4,z5,z14,z6,z129])],[(0,[z10,z48,z4,z5,z22,z6]),(0,[z0,z1,z2,z4,z148,z6]),(0,[z0,z1,z2,z1031,z5,z6]),(0,[z0,z1,z18,z4,z19,z6]),(0,[z0,z1,z4,z5,z22,z249])],[(0,[z0,z1,z1032,z4,z5,z6]),(0,[z106,z211,z130,z4,z5,z6]),(0,[z0,z219,z72,z4,z5,z6]),(0,[z0,z1,z2,z1033,z5,z6])],[(0,[z1,z136,z2,z4,z5,z6]),(0,[z1,z2,z4,z5,z14,z984]),(0,[z1,z2,z4,z200,z14,z6]),(0,[z0,z1,z474,z2,z4,z31]),(0,[z535,z1,z4,z5,z22,z6]),(0,[z0,z2,z5,z26,z6,z129])],[(0,[z0,z1,z2,z9,z148,z6]),(0,[z0,z1,z2,z1034,z5,z6]),(0,[z790,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z5,z1035,z6]),(0,[z0,z1,z114,z4,z218,z6])],[(0,[z1036,z1,z2,z4,z5,z6]),(0,[z0,z1,z18,z7,z26,z6])],[(0,[z1,z762,z130,z4,z5,z6]),(0,[z35,z1,z2,z5,z26,z14]),(0,[z0,z1,z2,z246,z19,z6]),(0,[z15,z0,z18,z4,z19,z6])],[(0,[z106,z130,z4,z5,z11,z6]),(0,[z35,z59,z2,z4,z132,z6]),(0,[z1037,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z9,z5,z596]),(0,[z0,z1,z168,z4,z369,z6]),(0,[z790,z1,z2,z9,z5,z6])],[(0,[z0,z172,z2,z217,z5,z6]),(0,[z15,z0,z2,z4,z5,z450]),(0,[z0,z1,z4,z5,z1038,z6])],[(0,[z35,z1,z2,z542,z4,z5]),(0,[z1,z2,z4,z459,z14,z6]),(0,[z0,z1,z2,z348,z228,z6]),(0,[z1039,z1,z2,z4,z5,z6]),(0,[z0,z1,z1040,z4,z5,z6]),(0,[z0,z1,z2,z113,z7,z6])],[(0,[z1041,z1,z2,z4,z5,z6]),(0,[z0,z4,z29,z19,z11,z6]),(0,[z0,z2,z4,z5,z6,z1042]),(0,[z0,z1,z2,z7,z4,z443]),(0,[z0,z398,z2,z4,z390,z6])],[(0,[z28,z112,z2,z4,z5,z6]),(0,[z34,z1,z2,z131,z5,z6]),(0,[z35,z1,z18,z4,z31,z6]),(0,[z35,z1,z2,z4,z31,z77]),(0,[z0,z1,z2,z348,z31,z6]),(0,[z0,z1,z2,z237,z19,z6]),(0,[z0,z1,z7,z4,z22,z6])],[(0,[z0,z1,z1043,z4,z5,z6]),(0,[z0,z2,z4,z477,z11,z6]),(0,[z1,z2,z4,z5,z1044,z6]),(0,[z1,z2,z4,z141,z14,z6]),(0,[z0,z2,z244,z5,z11,z6]),(0,[z0,z2,z5,z237,z6,z575])],[(0,[z110,z0,z1,z2,z669,z6]),(0,[z0,z1,z2,z4,z1045,z6]),(0,[z1,z2,z260,z5,z14,z6]),(0,[z0,z1,z2,z4,z1046,z6]),(0,[z0,z936,z2,z4,z5,z6])],[(0,[z28,z112,z2,z9,z5,z6]),(0,[z1047,z1,z2,z4,z5,z6])],[(0,[z0,z347,z2,z4,z31,z6]),(0,[z1,z17,z4,z19,z14,z6]),(0,[z0,z1,z18,z909,z5,z6]),(0,[z296,z1,z356,z4,z5,z6])],[(0,[z0,z1,z1048,z4,z5,z6]),(0,[z563,z1,z2,z7,z4,z6]),(0,[z0,z194,z2,z4,z31,z11]),(0,[z0,z1,z2,z4,z1049,z6]),(0,[z319,z1,z2,z9,z5,z6])]],
   [[(0,[z0,z1,z2,z353,z31,z6]),(0,[z0,z1,z2,z4,z1050,z6]),(0,[z1,z2,z4,z5,z6,z1051]),(0,[z0,z4,z5,z412,z11,z6]),(0,[z0,z1,z2,z477,z26,z6]),(1,[z15,z0,z18,z9,z5]),(0,[z0,z2,z4,z272,z11,z6]),(0,[z0,z1,z2,z9,z29,z6])],[(0,[z1,z2,z4,z121,z6,z359]),(0,[z0,z18,z9,z5,z11,z6]),(0,[z1052,z1,z2,z4,z5,z6]),(0,[z1,z941,z2,z4,z5,z6])],[(0,[z35,z178,z2,z4,z5,z6]),(0,[z0,z1,z2,z5,z1053,z6]),(0,[z15,z1054,z2,z4,z5,z6]),(0,[z1055,z0,z2,z4,z5,z6]),(0,[z0,z1,z2,z578,z479,z6]),(0,[z0,z1,z2,z944,z5,z6]),(0,[z1,z116,z2,z4,z141,z6])],[(0,[z0,z1,z2,z4,z1056,z6]),(0,[z35,z1,z2,z4,z200,z6]),(0,[z0,z1,z2,z79,z26,z6]),(0,[z209,z2,z4,z5,z14,z6]),(0,[z1,z597,z4,z5,z14,z6]),(0,[z0,z231,z2,z45,z5,z6]),(0,[z499,z1,z2,z4,z31,z6])],[(0,[z28,z563,z2,z4,z5,z6]),(0,[z0,z1,z1057,z4,z5,z6]),(0,[z0,z2,z211,z4,z29,z6]),(0,[z0,z1,z2,z1058,z5,z6]),(0,[z0,z117,z2,z4,z19,z6])],[],[(0,[z0,z1,z1059,z2,z4,z5]),(0,[z1,z2,z4,z207,z6,z159]),(0,[z0,z1,z437,z5,z26,z6])],[(0,[z28,z2,z4,z523,z5,z6]),(0,[z0,z1,z2,z5,z1060,z6]),(0,[z0,z1,z2,z4,z835,z6]),(0,[z1,z1061,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z1062,z6]),(0,[z366,z1,z2,z8,z5,z6]),(0,[z0,z1,z18,z4,z918,z6]),(0,[z0,z398,z4,z5,z22,z6])],[(0,[z0,z1,z2,z4,z1063,z6]),(0,[z0,z1,z18,z183,z4,z22]),(0,[z0,z1,z169,z4,z31,z6])],[(0,[z0,z194,z2,z4,z402,z11]),(0,[z0,z2,z4,z733,z11,z6]),(0,[z0,z1,z2,z9,z19,z44]),(0,[z0,z1,z9,z183,z22,z6])],[(0,[z0,z1,z2,z4,z1064,z6]),(0,[z0,z1,z2,z7,z246,z6]),(0,[z2,z4,z29,z14,z11,z6]),(0,[z1,z2,z183,z4,z14,z6]),(0,[z2,z4,z5,z1065,z14,z6]),(0,[z0,z59,z4,z132,z22,z6]),(0,[z0,z1,z2,z779,z4,z5])],[(0,[z0,z59,z2,z4,z317,z6]),(0,[z15,z0,z2,z177,z5,z6]),(0,[z0,z1,z2,z260,z31,z6])],[(0,[z0,z1,z2,z9,z5,z620])],[(0,[z35,z1,z2,z4,z462,z6]),(0,[z0,z1,z1066,z4,z412,z6]),(0,[z15,z0,z2,z4,z1063,z6]),(0,[z15,z0,z2,z4,z19,z11]),(0,[z0,z2,z29,z26,z11,z6]),(0,[z1,z4,z5,z22,z1067,z6])],[(0,[z66,z1,z2,z244,z5,z6]),(0,[z0,z2,z4,z5,z1068,z6]),(0,[z499,z1,z18,z4,z5,z6]),(0,[z259,z0,z18,z4,z5,z6])],[(0,[z0,z1,z18,z646,z4,z5]),(0,[z1069,z1,z2,z4,z5,z6]),(0,[z0,z1,z18,z5,z246,z6]),(0,[z42,z1,z2,z9,z5,z6]),(0,[z0,z2,z4,z369,z11,z6])],[(0,[z0,z347,z4,z5,z22,z6]),(0,[z0,z1,z18,z4,z611,z6]),(0,[z0,z1,z2,z4,z1070,z6]),(0,[z0,z1,z2,z31,z210,z6])],[(0,[z0,z1,z2,z4,z1071,z6]),(0,[z35,z466,z2,z4,z5,z6]),(0,[z1,z522,z2,z5,z80,z6]),(0,[z0,z1072,z2,z4,z29,z6]),(0,[z165,z1,z2,z4,z292,z6])],[(0,[z60,z1,z2,z4,z5,z6]),(0,[z0,z74,z55,z5,z26,z6]),(0,[z0,z1,z2,z5,z1073,z6]),(0,[z0,z1074,z2,z4,z19,z6]),(0,[z0,z1,z56,z220,z7,z4])],[(0,[z0,z1,z18,z4,z477,z6]),(0,[z66,z1,z2,z4,z29,z6]),(0,[z0,z413,z1,z2,z9,z6]),(0,[z0,z1,z4,z483,z19,z6])],[(0,[z66,z1,z2,z4,z19,z6]),(0,[z0,z1,z2,z4,z1075,z6]),(0,[z0,z1,z4,z31,z218,z6]),(0,[z0,z1,z2,z4,z1076,z6]),(0,[z0,z1,z2,z369,z26,z6])],[(0,[z106,z1,z514,z4,z5,z6]),(0,[z1,z2,z4,z428,z14,z6]),(0,[z60,z1,z2,z9,z5,z6]),(0,[z0,z1,z447,z7,z4,z6])],[(0,[z0,z1,z2,z4,z1077,z6]),(0,[z35,z1,z2,z4,z339,z6]),(0,[z1,z2,z4,z5,z6,z1078]),(0,[z499,z1,z2,z166,z5,z6])],[(0,[z28,z360,z2,z4,z5,z6]),(0,[z0,z1,z119,z37,z5,z6]),(0,[z0,z84,z2,z7,z4,z6]),(0,[z0,z1,z2,z912,z19,z6]),(0,[z1,z2,z166,z5,z6,z304]),(0,[z126,z1,z2,z380,z5,z6])],[(0,[z35,z1,z17,z4,z19,z6])],[(0,[z0,z1,z2,z4,z1079,z6]),(0,[z1,z2,z353,z5,z14,z6]),(0,[z40,z1,z139,z4,z19,z6]),(0,[z0,z1,z1080,z2,z4,z6]),(0,[z0,z1,z825,z4,z5,z6]),(0,[z42,z105,z2,z4,z5,z6]),(0,[z1081,z1,z2,z4,z5,z6]),(0,[z15,z0,z2,z29,z26,z6]),(0,[z0,z1,z2,z7,z307,z6]),(0,[z0,z1082,z2,z4,z5,z6]),(0,[z0,z1,z2,z7,z341,z6])],[(0,[z0,z258,z2,z4,z29,z6]),(0,[z0,z1,z4,z5,z1083,z6]),(0,[z1,z2,z4,z1084,z5,z6]),(0,[z1,z1085,z2,z4,z5,z6]),(0,[z0,z1,z2,z9,z5,z478])],[(0,[z0,z1,z4,z5,z1086,z6]),(0,[z0,z71,z2,z9,z5,z6]),(0,[z35,z1,z18,z9,z4,z5]),(0,[z0,z1,z2,z4,z1087,z6]),(0,[z1,z2,z4,z5,z6,z1088])],[(0,[z78,z0,z1,z169,z4,z6]),(0,[z0,z1,z168,z4,z50,z6]),(0,[z303,z1,z222,z4,z5,z6])],[(0,[z1,z2,z7,z4,z14,z6]),(0,[z35,z561,z2,z4,z5,z6]),(0,[z1,z356,z4,z5,z14,z6]),(0,[z0,z1,z2,z5,z1089,z6])],[(0,[z35,z1,z2,z4,z5,z87]),(0,[z0,z1,z283,z7,z4,z6]),(0,[z4,z5,z22,z14,z11,z6]),(0,[z0,z413,z209,z2,z4,z6]),(0,[z15,z202,z2,z4,z5,z6]),(0,[z0,z1,z18,z5,z307,z6]),(0,[z144,z2,z4,z5,z11,z6]),(0,[z0,z561,z2,z4,z339,z6]),(0,[z0,z1,z2,z4,z1090,z6])]],
   [[(0,[z1091,z0,z2,z4,z5,z6]),(0,[z35,z74,z55,z4,z5,z6]),(0,[z35,z1,z2,z276,z5,z6]),(0,[z1,z2,z4,z5,z6,z984]),(0,[z1,z851,z2,z4,z5,z6]),(0,[z0,z1,z56,z2,z7,z276])],[(0,[z0,z1,z2,z4,z1092,z6]),(0,[z947,z1,z18,z4,z5,z6]),(0,[z1,z2,z5,z210,z6,z580])],[(0,[z1,z139,z187,z4,z5,z6]),(0,[z1,z2,z4,z284,z372,z6]),(0,[z35,z1,z2,z4,z450,z6]),(0,[z35,z1,z9,z5,z22,z6]),(0,[z388,z2,z4,z5,z14,z6]),(0,[z1,z2,z4,z5,z1067,z6]),(0,[z0,z47,z2,z459,z45,z6]),(0,[z1093,z1,z2,z4,z29,z6]),(0,[z0,z1,z341,z5,z22,z6]),(0,[z854,z0,z2,z4,z5,z6])],[(0,[z15,z35,z2,z5,z26,z6]),(0,[z388,z0,z2,z79,z4,z6])],[(0,[z388,z0,z4,z5,z412,z6]),(0,[z15,z0,z2,z4,z19,z111])],[(0,[z1,z4,z29,z22,z14,z6]),(0,[z0,z1,z38,z4,z1094,z6]),(0,[z0,z1,z29,z26,z19,z6])],[(0,[z0,z2,z1095,z4,z5,z6]),(0,[z35,z1,z2,z406,z5,z6]),(0,[z0,z716,z2,z4,z5,z6]),(0,[z110,z0,z1,z2,z6,z717])],[(0,[z15,z116,z2,z4,z5,z6]),(0,[z0,z1,z4,z369,z19,z6]),(0,[z1,z116,z2,z4,z29,z6]),(0,[z0,z1,z18,z958,z5,z6]),(0,[z0,z1,z356,z4,z365,z6])],[(0,[z1,z2,z4,z5,z14,z201]),(0,[z0,z2,z4,z527,z31,z6]),(0,[z0,z1,z2,z113,z5,z6]),(0,[z1,z116,z2,z4,z19,z6]),(0,[z0,z2,z9,z5,z6,z568])],[(0,[z0,z1,z2,z4,z1096,z6]),(0,[z563,z1,z2,z4,z31,z6]),(0,[z1097,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z1098,z6])],[(0,[z15,z2,z5,z26,z14,z6]),(0,[z1,z2,z4,z5,z6,z1099]),(0,[z0,z1,z18,z21,z39,z6])],[(0,[z0,z1,z2,z1100,z4,z6]),(0,[z0,z1,z2,z113,z207,z6]),(0,[z1,z2,z9,z5,z286,z44])],[(0,[z0,z18,z4,z527,z5,z6]),(0,[z15,z0,z4,z29,z19,z6])],[(0,[z0,z1,z2,z1101,z5,z6]),(0,[z1,z56,z2,z7,z4,z14]),(0,[z0,z1,z2,z1001,z5,z6])],[(0,[z0,z1,z2,z4,z1102,z6]),(0,[z0,z1,z289,z4,z5,z22]),(0,[z0,z1,z9,z29,z22,z6]),(0,[z0,z57,z2,z4,z29,z6])],[(0,[z35,z1,z2,z26,z19,z6]),(0,[z0,z1,z2,z4,z1094,z6]),(0,[z0,z1,z18,z4,z5,z443])],[(0,[z1103,z1,z2,z4,z5,z6]),(0,[z0,z2,z4,z759,z11,z6]),(0,[z0,z2,z4,z295,z11,z6]),(0,[z0,z1,z2,z4,z1104,z6]),(0,[z0,z1,z4,z5,z6,z979])],[(0,[z0,z825,z72,z4,z5,z6]),(0,[z0,z1,z2,z4,z1105,z6]),(0,[z0,z1,z2,z4,z1106,z6]),(1,[z0,z1,z4,z1107,z6])],[(0,[z297,z0,z2,z4,z29,z6]),(0,[z0,z1,z2,z39,z529,z6]),(0,[z1,z2,z9,z1108,z5,z6])],[(0,[z35,z1,z2,z4,z5,z257]),(0,[z0,z2,z217,z5,z11,z6]),(0,[z0,z1,z2,z5,z26,z463]),(0,[z0,z1,z607,z4,z29,z6]),(0,[z466,z136,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z31,z614]),(0,[z0,z1,z2,z21,z587,z6]),(0,[z1,z1109,z2,z7,z4,z6])],[(0,[z0,z47,z18,z45,z5,z6])],[(0,[z0,z1,z2,z4,z1110,z6]),(1,[z35,z1,z18,z4,z31]),(0,[z0,z1,z2,z4,z1111,z6]),(0,[z1,z985,z2,z4,z14,z6]),(0,[z1112,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z9,z7,z44]),(0,[z0,z1,z2,z295,z26,z6])],[(0,[z0,z1,z406,z5,z22,z6]),(0,[z0,z74,z55,z4,z135,z6]),(0,[z0,z1,z113,z5,z218,z6])],[(0,[z0,z1,z2,z4,z33,z6]),(0,[z1113,z1,z2,z4,z5,z6]),(0,[z0,z1,z4,z123,z22,z6]),(0,[z0,z2,z4,z5,z6,z1114])],[(0,[z0,z313,z2,z4,z19,z6])],[(0,[z127,z1,z139,z4,z5,z6]),(0,[z0,z1,z4,z5,z22,z517]),(0,[z138,z0,z1,z2,z26,z6]),(0,[z165,z1,z2,z4,z157,z6]),(0,[z1,z2,z4,z450,z14,z6]),(0,[z0,z92,z2,z5,z192,z6]),(0,[z998,z1,z2,z4,z31,z6])],[(0,[z0,z2,z9,z5,z6,z128]),(0,[z0,z194,z2,z4,z5,z841]),(0,[z0,z2,z4,z492,z11,z6])],[(0,[z0,z1,z1115,z4,z5,z6]),(0,[z0,z1,z2,z4,z1116,z6]),(0,[z40,z1,z139,z4,z611,z6]),(0,[z0,z1,z4,z611,z22,z6]),(0,[z0,z1,z1117,z4,z5,z6]),(0,[z0,z1,z2,z1118,z19,z6]),(0,[z0,z1,z4,z5,z1119,z6])],[(0,[z28,z112,z2,z7,z4,z6]),(0,[z15,z0,z2,z4,z33,z6]),(0,[z35,z1,z519,z4,z5,z6]),(0,[z563,z1,z4,z5,z22,z6]),(0,[z0,z59,z2,z4,z641,z6]),(0,[z1,z1120,z4,z5,z22,z6]),(0,[z0,z1,z2,z4,z31,z400])],[(0,[z35,z1,z36,z37,z5,z6]),(0,[z0,z1,z2,z1121,z4,z6]),(0,[z1122,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z1123,z6]),(0,[z0,z2,z4,z200,z11,z6]),(0,[z0,z1,z1124,z9,z5,z6]),(0,[z0,z156,z447,z4,z5,z6])],[(0,[z1,z291,z38,z4,z5,z6]),(0,[z0,z1,z36,z37,z339,z6]),(0,[z0,z1,z2,z1125,z5,z6]),(0,[z319,z1,z2,z7,z4,z6])],[(0,[z0,z1,z2,z4,z1126,z6]),(0,[z1,z139,z762,z4,z5,z6]),(0,[z333,z2,z4,z5,z14,z6]),(0,[z0,z1,z1127,z4,z5,z6]),(0,[z0,z1,z4,z29,z918,z6])]],
   [[(0,[z1,z36,z144,z37,z5,z6])],[(0,[z15,z0,z2,z4,z270,z6]),(0,[z0,z1,z18,z4,z983,z6]),(0,[z0,z156,z2,z4,z141,z6])],[(0,[z0,z1,z271,z4,z19,z6]),(0,[z0,z1,z2,z4,z1128,z6]),(0,[z0,z105,z2,z23,z31,z6]),(0,[z0,z1,z2,z4,z31,z407]),(0,[z0,z2,z4,z207,z11,z6]),(0,[z145,z0,z1,z4,z19,z6]),(0,[z0,z1,z2,z200,z26,z6])],[(0,[z0,z84,z2,z4,z103,z6]),(0,[z0,z1,z2,z244,z173,z6]),(0,[z0,z2,z4,z459,z11,z6]),(0,[z0,z413,z1,z18,z4,z6])],[(0,[z0,z2,z4,z5,z1129,z6]),(0,[z0,z1,z1130,z4,z5,z6]),(0,[z0,z1,z447,z4,z390,z6])],[(0,[z0,z1,z2,z5,z1131,z6]),(0,[z35,z1,z2,z7,z4,z31]),(0,[z0,z1,z2,z1132,z5,z6]),(0,[z0,z561,z36,z37,z5,z6]),(0,[z0,z1,z2,z4,z1133,z6]),(0,[z0,z1,z75,z5,z463,z6]),(0,[z0,z1,z18,z5,z26,z22])],[(0,[z0,z1134,z2,z4,z5,z6]),(0,[z0,z1,z519,z384,z5,z6]),(0,[z0,z2,z276,z5,z11,z6])],[(0,[z40,z1,z2,z353,z5,z6]),(0,[z35,z1,z597,z4,z5,z6]),(0,[z0,z172,z2,z4,z477,z6]),(0,[z15,z42,z2,z4,z5,z6]),(0,[z0,z1,z655,z75,z5,z6]),(0,[z0,z1,z2,z7,z4,z532]),(0,[z0,z1,z170,z75,z492,z6]),(0,[z1135,z1,z2,z9,z5,z6]),(0,[z0,z1,z9,z5,z152,z6])],[(0,[z1,z291,z2,z4,z5,z6]),(0,[z35,z413,z1,z2,z4,z6]),(0,[z0,z1,z361,z4,z1136,z6]),(0,[z0,z1,z361,z5,z26,z6]),(0,[z0,z1,z2,z459,z26,z6]),(0,[z0,z1,z2,z439,z31,z6])],[(0,[z0,z1137,z2,z4,z5,z6]),(0,[z0,z1,z283,z4,z31,z6]),(0,[z0,z1,z2,z5,z1138,z6]),(0,[z1,z902,z2,z4,z5,z6])],[(0,[z0,z2,z155,z5,z11,z6])],[(0,[z1,z2,z4,z29,z14,z6])],[(0,[z35,z1,z2,z217,z5,z6]),(0,[z0,z1,z149,z5,z22,z6]),(0,[z0,z333,z2,z5,z26,z6])],[(0,[z0,z1,z2,z5,z26,z370]),(0,[z0,z1,z2,z4,z1139,z6])],[(0,[z0,z105,z18,z23,z5,z6]),(0,[z0,z1,z4,z19,z6,z68]),(0,[z0,z1,z2,z1140,z29,z6])],[(0,[z42,z1,z2,z7,z4,z6]),(0,[z0,z1,z4,z123,z455,z6])],[(0,[z0,z1,z2,z1141,z5,z6]),(0,[z15,z0,z18,z4,z5,z6]),(0,[z1142,z1,z2,z4,z19,z6]),(0,[z0,z1143,z2,z4,z5,z6])],[(0,[z0,z85,z18,z4,z5,z6])],[(0,[z0,z1,z93,z37,z19,z6]),(0,[z35,z1,z18,z4,z5,z22]),(0,[z15,z2,z4,z31,z14,z6]),(0,[z0,z64,z209,z2,z4,z6]),(0,[z0,z1,z4,z19,z218,z6]),(0,[z110,z0,z2,z11,z6,z27]),(0,[z0,z1,z4,z19,z461,z6])],[(0,[z65,z42,z2,z4,z5,z6]),(0,[z15,z0,z2,z5,z307,z111]),(0,[z0,z1,z439,z5,z22,z6])],[],[(0,[z0,z84,z4,z5,z22,z6]),(0,[z0,z1,z2,z4,z1144,z6]),(0,[z1,z2,z389,z5,z26,z6]),(0,[z160,z0,z16,z4,z5,z6]),(0,[z60,z1,z2,z7,z4,z6]),(0,[z0,z1,z243,z2,z183,z4]),(0,[z0,z1,z183,z4,z450,z22])],[(0,[z15,z322,z2,z4,z5,z6]),(0,[z916,z1,z2,z4,z5,z6])],[(0,[z0,z2,z1145,z4,z5,z6]),(0,[z0,z1,z2,z1146,z5,z6]),(0,[z0,z2,z4,z19,z6,z129]),(0,[z1,z322,z2,z4,z19,z6]),(0,[z91,z1,z4,z5,z22,z6])],[(0,[z0,z2,z542,z4,z5,z11]),(0,[z15,z0,z2,z166,z5,z6])],[(0,[z0,z1,z18,z4,z122,z6]),(0,[z35,z1,z56,z18,z4,z5]),(0,[z0,z1,z18,z4,z50,z32]),(0,[z1147,z1,z2,z4,z5,z6])],[(0,[z52,z1,z2,z646,z5,z6]),(0,[z1,z2,z4,z5,z6,z1148])],[(0,[z0,z71,z2,z7,z4,z6]),(0,[z0,z1,z2,z4,z323,z6]),(0,[z1149,z1,z2,z4,z5,z6]),(0,[z1,z2,z4,z5,z1150,z6]),(0,[z373,z1,z4,z5,z22,z6])],[(0,[z0,z1,z2,z1151,z4,z6]),(0,[z0,z1,z2,z646,z5,z26]),(0,[z35,z0,z1,z18,z9,z5]),(0,[z0,z409,z2,z4,z143,z6]),(0,[z0,z2,z4,z29,z6,z843])],[(0,[z1,z1152,z2,z4,z5,z6]),(0,[z0,z1,z18,z114,z4,z6]),(0,[z0,z1,z18,z4,z1018,z6]),(0,[z199,z0,z1,z2,z6,z27]),(0,[z0,z1,z1153,z4,z5,z6])],[(0,[z0,z1,z2,z4,z1154,z6]),(0,[z1,z1054,z2,z4,z5,z6]),(0,[z1155,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z1156,z5,z6]),(0,[z1,z2,z4,z611,z14,z6]),(0,[z0,z1,z283,z4,z1157,z6]),(0,[z2,z1158,z4,z5,z14,z6]),(0,[z0,z117,z2,z4,z5,z6]),(0,[z0,z1,z2,z9,z207,z6]),(0,[z0,z1,z2,z5,z210,z6]),(0,[z0,z409,z2,z4,z76,z6])]],
   [[(0,[z0,z2,z211,z4,z5,z6]),(0,[z71,z2,z4,z5,z14,z6]),(0,[z15,z0,z2,z4,z323,z6]),(0,[z1,z2,z4,z5,z6,z1159]),(0,[z535,z1,z2,z4,z200,z6])],[(0,[z0,z1,z2,z4,z1160,z6]),(0,[z535,z2,z4,z5,z11,z6]),(0,[z83,z1,z2,z4,z435,z6]),(0,[z1025,z1,z18,z4,z5,z6]),(0,[z0,z1,z18,z9,z4,z31]),(0,[z0,z1161,z2,z4,z5,z6])],[(0,[z0,z1,z2,z149,z477,z6]),(0,[z67,z0,z1,z37,z5,z6]),(0,[z0,z1,z75,z949,z5,z6]),(0,[z0,z1,z18,z9,z31,z5])],[(0,[z0,z2,z211,z9,z5,z6]),(0,[z0,z1,z4,z5,z218,z6]),(0,[z15,z0,z328,z4,z5,z6])],[(0,[z10,z48,z2,z5,z26,z6]),(0,[z0,z1,z2,z1162,z5,z6]),(0,[z0,z1,z4,z5,z1163,z6]),(0,[z88,z1,z4,z284,z22,z6]),(0,[z35,z1,z2,z4,z19,z14]),(0,[z1,z9,z5,z22,z14,z6]),(0,[z0,z1,z2,z244,z31,z6]),(0,[z226,z255,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z123,z249]),(0,[z0,z1,z18,z25,z5,z26]),(0,[z0,z1,z18,z4,z428,z32])],[(0,[z1,z2,z4,z5,z221,z14]),(0,[z1,z1164,z2,z4,z5,z6]),(0,[z0,z1,z1165,z2,z4,z19]),(0,[z0,z1,z2,z9,z5,z44]),(0,[z319,z156,z2,z4,z5,z6])],[(0,[z28,z112,z2,z4,z31,z6]),(0,[z0,z1,z18,z573,z4,z5]),(0,[z0,z1,z4,z5,z1166,z6]),(0,[z35,z1,z25,z2,z5,z26]),(0,[z0,z1,z4,z5,z22,z236]),(0,[z0,z156,z2,z4,z29,z6])],[(0,[z0,z1,z2,z7,z4,z372]),(0,[z1167,z1,z2,z4,z5,z6])],[(0,[z0,z1168,z2,z4,z5,z6]),(0,[z52,z1,z2,z7,z93,z6]),(0,[z35,z1,z2,z9,z5,z26]),(0,[z1,z4,z5,z152,z14,z6]),(0,[z0,z1,z1169,z4,z5,z6]),(0,[z0,z1,z114,z4,z22,z6]),(0,[z0,z1,z17,z4,z455,z6]),(0,[z0,z1,z18,z1031,z5,z6]),(0,[z319,z1,z2,z4,z31,z6]),(0,[z0,z1,z7,z4,z531,z6])],[(0,[z28,z71,z2,z4,z5,z6]),(0,[z0,z1,z1170,z4,z5,z6]),(0,[z15,z0,z2,z4,z5,z11]),(0,[z0,z2,z7,z4,z11,z6]),(0,[z0,z1,z133,z4,z1171,z6]),(0,[z0,z2,z4,z5,z6,z1172])],[(0,[z388,z0,z2,z406,z5,z6]),(0,[z15,z0,z2,z9,z5,z44])],[(0,[z0,z1,z2,z4,z1173,z6]),(0,[z1,z2,z7,z4,z6,z304])],[(0,[z0,z1,z2,z4,z1174,z6]),(0,[z0,z1175,z2,z4,z5,z6]),(0,[z0,z1,z2,z1176,z4,z6]),(0,[z0,z1,z183,z4,z29,z6]),(0,[z0,z1,z2,z21,z576,z6]),(0,[z319,z1,z2,z4,z390,z6])],[(0,[z0,z1,z2,z4,z1177,z6]),(0,[z15,z0,z413,z2,z4,z6])],[(0,[z0,z1,z345,z37,z5,z6]),(0,[z0,z1178,z2,z4,z5,z6]),(0,[z0,z1074,z2,z4,z5,z6])],[(0,[z0,z1,z656,z4,z19,z6]),(0,[z0,z1,z2,z113,z114,z6])],[(0,[z66,z1,z2,z4,z5,z6]),(0,[z397,z2,z4,z5,z46,z6]),(0,[z0,z4,z29,z22,z11,z6])],[(0,[z35,z1,z2,z4,z890,z6]),(0,[z0,z2,z4,z5,z6,z1179])],[(0,[z28,z112,z18,z4,z5,z6]),(0,[z65,z0,z72,z348,z5,z6]),(0,[z15,z0,z2,z4,z1177,z6])],[(0,[z15,z78,z2,z4,z108,z6]),(0,[z66,z1,z2,z9,z5,z6]),(0,[z65,z0,z72,z5,z26,z6])],[(0,[z0,z1,z2,z1180,z4,z6])],[(0,[z0,z1181,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z1182,z6]),(0,[z0,z2,z4,z5,z1183,z6]),(0,[z0,z1,z4,z583,z19,z6]),(0,[z0,z1,z437,z4,z19,z6]),(0,[z0,z1,z261,z182,z5,z6]),(0,[z0,z1,z2,z9,z1184,z6]),(0,[z950,z1,z2,z4,z5,z6])],[(0,[z65,z66,z72,z4,z5,z6]),(0,[z0,z1,z220,z4,z29,z6]),(0,[z1185,z1,z2,z4,z5,z6])],[(0,[z0,z258,z2,z4,z5,z6]),(0,[z0,z2,z45,z5,z503,z6]),(0,[z1186,z1,z2,z4,z5,z6]),(0,[z0,z18,z764,z4,z5,z6]),(0,[z0,z1,z18,z4,z1049,z6]),(0,[z0,z1,z1187,z4,z5,z6])],[(0,[z226,z112,z2,z4,z5,z6]),(0,[z48,z2,z4,z5,z247,z6]),(0,[z15,z106,z130,z4,z5,z6]),(0,[z15,z0,z2,z4,z365,z6]),(0,[z0,z1,z18,z9,z29,z6]),(0,[z0,z1,z4,z5,z1188,z6])],[(0,[z0,z1,z4,z5,z1189,z6]),(0,[z52,z1,z2,z1190,z5,z6]),(0,[z42,z1,z2,z4,z31,z6]),(0,[z1191,z1,z2,z4,z5,z6]),(0,[z0,z2,z574,z4,z5,z11]),(1,[z15,z0,z18,z4,z31]),(0,[z0,z2,z4,z5,z6,z1192]),(0,[z0,z1,z2,z4,z1193,z6])],[(0,[z0,z1,z695,z4,z19,z6]),(0,[z0,z258,z2,z9,z5,z6]),(0,[z172,z2,z4,z5,z14,z6])],[(0,[z319,z1,z4,z5,z22,z6])],[(0,[z15,z2,z4,z1194,z5,z6]),(0,[z1,z291,z2,z177,z5,z6]),(0,[z0,z398,z2,z5,z26,z6]),(1,[z0,z1,z2,z779,z4])],[(0,[z0,z2,z4,z5,z1195,z6]),(0,[z0,z1,z2,z1196,z4,z5]),(0,[z0,z1,z2,z166,z29,z6]),(0,[z0,z2,z4,z428,z6,z575])],[(0,[z0,z1,z2,z4,z1197,z6]),(0,[z0,z1,z18,z4,z5,z533]),(0,[z1093,z1,z2,z4,z5,z6]),(0,[z0,z1198,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z976,z19])],[(0,[z58,z1,z2,z703,z5,z6]),(0,[z1,z2,z242,z93,z5,z6]),(0,[z0,z1,z2,z4,z1199,z6]),(0,[z0,z59,z2,z132,z26,z6]),(0,[z0,z1,z2,z1200,z5,z6]),(0,[z1,z133,z4,z5,z6,z159]),(0,[z0,z1,z18,z177,z5,z6]),(0,[z60,z1,z2,z4,z31,z6])]],
   [[(0,[z0,z1,z1201,z4,z5,z6]),(0,[z0,z638,z2,z4,z5,z11]),(0,[z0,z1,z2,z1202,z4,z6]),(0,[z0,z1,z17,z4,z450,z6]),(0,[z0,z1,z2,z5,z887,z6]),(0,[z0,z1,z2,z26,z390,z6]),(0,[z366,z1,z2,z5,z482,z6])],[(0,[z0,z1,z18,z4,z1063,z6]),(0,[z0,z1,z2,z4,z1203,z6])],[(0,[z0,z1,z1204,z2,z4,z5]),(0,[z0,z74,z55,z4,z19,z6]),(0,[z0,z1,z2,z26,z462,z6]),(0,[z1,z2,z4,z5,z6,z1205])],[(0,[z40,z1,z139,z4,z122,z6]),(0,[z1,z116,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z31,z553]),(0,[z388,z0,z2,z4,z488,z6]),(0,[z0,z1,z2,z4,z1206,z6]),(0,[z0,z1,z2,z1000,z26,z6])],[(0,[z1,z220,z4,z5,z14,z6]),(0,[z0,z1,z36,z949,z5,z6]),(0,[z0,z1,z2,z787,z19,z6]),(0,[z0,z1,z2,z260,z31,z77])],[(0,[z0,z1,z2,z4,z1207,z6]),(0,[z0,z71,z2,z4,z31,z6]),(0,[z0,z347,z2,z5,z26,z6]),(0,[z0,z1,z212,z5,z26,z6]),(0,[z0,z1,z4,z50,z22,z6])],[(0,[z35,z2,z4,z908,z5,z6]),(0,[z1,z2,z5,z26,z14,z6]),(0,[z1,z2,z384,z5,z14,z6]),(0,[z0,z194,z2,z5,z26,z11]),(0,[z61,z1,z2,z4,z29,z6]),(0,[z1,z116,z2,z9,z5,z6])],[(0,[z35,z1,z356,z4,z5,z6]),(0,[z1,z2,z4,z365,z14,z6]),(0,[z0,z1,z4,z256,z19,z6]),(0,[z290,z1,z4,z5,z528,z6])],[(0,[z88,z1,z2,z4,z284,z6]),(0,[z0,z172,z283,z4,z5,z6]),(0,[z99,z1,z2,z4,z477,z14])],[(0,[z117,z2,z4,z5,z14,z6]),(0,[z0,z1,z168,z4,z123,z6]),(0,[z0,z1,z2,z31,z210,z77])],[(0,[z1,z1208,z2,z4,z5,z6]),(0,[z0,z1,z2,z1209,z5,z6]),(0,[z0,z328,z4,z5,z11,z6]),(0,[z0,z1,z4,z31,z22,z6]),(0,[z0,z1210,z4,z5,z22,z6])],[(0,[z1,z2,z8,z5,z6,z120]),(0,[z88,z1,z2,z9,z284,z6])],[(0,[z0,z1,z514,z2,z4,z31]),(0,[z0,z2,z4,z5,z6,z1211]),(0,[z15,z4,z5,z22,z14,z6]),(0,[z42,z1,z4,z5,z22,z6]),(0,[z0,z178,z2,z260,z5,z6])],[(0,[z1212,z1,z2,z4,z5,z6]),(0,[z0,z1,z17,z26,z19,z6]),(0,[z0,z57,z2,z9,z5,z6])],[(0,[z297,z0,z2,z4,z5,z6]),(0,[z0,z1213,z2,z4,z5,z6]),(0,[z0,z1,z791,z2,z26,z6])],[(0,[z0,z1,z2,z5,z1214,z6]),(0,[z0,z1,z2,z4,z814,z6]),(0,[z15,z2,z4,z19,z14,z6]),(0,[z65,z0,z673,z4,z5,z6]),(0,[z1,z2,z9,z5,z6,z286])],[(0,[z0,z1,z2,z4,z1215,z6]),(0,[z35,z1216,z1,z2,z4,z6]),(0,[z0,z1,z2,z4,z1217,z6])],[(0,[z297,z0,z2,z9,z5,z6]),(0,[z15,z35,z2,z4,z29,z6]),(0,[z35,z2,z9,z5,z11,z6]),(0,[z15,z0,z2,z114,z4,z111]),(0,[z0,z2,z341,z5,z11,z6]),(0,[z0,z1218,z2,z4,z5,z6])],[(0,[z58,z1,z2,z8,z29,z6]),(0,[z0,z1219,z1,z2,z4,z6]),(0,[z15,z0,z18,z7,z4,z6]),(0,[z0,z1,z2,z5,z1220,z6]),(0,[z0,z209,z18,z4,z5,z6]),(0,[z110,z0,z1,z22,z6,z27])],[(0,[z0,z1,z2,z1221,z4,z5]),(0,[z0,z1,z2,z1222,z5,z6]),(0,[z0,z313,z2,z4,z5,z6]),(0,[z0,z1,z170,z4,z272,z6])],[(0,[z35,z1,z2,z353,z5,z6]),(0,[z0,z1,z2,z4,z1223,z6]),(0,[z15,z0,z2,z341,z5,z6]),(0,[z0,z1,z2,z113,z31,z6])],[(0,[z0,z1,z4,z5,z1224,z6]),(0,[z1225,z1,z2,z4,z29,z6])],[(0,[z0,z1,z2,z488,z246,z6]),(0,[z0,z2,z4,z5,z6,z1226]),(0,[z1227,z1,z2,z4,z5,z6]),(0,[z1228,z1,z2,z9,z5,z6])],[(0,[z0,z38,z4,z5,z11,z6])],[(0,[z0,z71,z4,z5,z22,z6]),(0,[z0,z1229,z2,z4,z5,z6]),(0,[z35,z1,z2,z5,z246,z6])],[(0,[z35,z1,z2,z4,z611,z6]),(0,[z0,z1,z2,z9,z79,z6]),(0,[z0,z1,z283,z4,z1230,z6]),(0,[z0,z1,z25,z2,z26,z19]),(0,[z1,z2,z4,z29,z6,z580]),(0,[z0,z1,z2,z4,z295,z6])],[(0,[z91,z1,z2,z4,z285,z6])],[(0,[z682,z0,z2,z4,z5,z11]),(0,[z106,z1,z130,z5,z26,z6]),(0,[z0,z1,z2,z1231,z5,z6]),(0,[z1,z283,z4,z5,z14,z6]),(0,[z1,z2,z114,z4,z6,z159]),(0,[z0,z1,z2,z9,z26,z19])],[(0,[z0,z1,z2,z4,z1232,z6]),(0,[z35,z1,z2,z4,z477,z6]),(0,[z0,z1,z2,z21,z591,z6]),(1,[z0,z1,z949,z5,z6]),(0,[z0,z1,z168,z4,z1107,z6]),(0,[z0,z1,z2,z9,z295,z6])],[(0,[z35,z1,z169,z4,z5,z6]),(0,[z0,z194,z2,z384,z5,z11]),(0,[z0,z2,z9,z29,z11,z6])],[(0,[z106,z347,z130,z4,z5,z6]),(0,[z106,z1,z222,z4,z5,z6]),(0,[z15,z0,z2,z149,z5,z6]),(0,[z1,z2,z4,z327,z14,z6]),(0,[z15,z2,z4,z5,z159,z111]),(0,[z0,z1,z133,z5,z26,z6]),(0,[z0,z1,z519,z4,z19,z6]),(0,[z0,z1,z2,z439,z285,z6]),(0,[z0,z1,z2,z39,z233,z6]),(0,[z0,z1,z56,z2,z9,z7])],[]],
   [[(0,[z0,z1,z1233,z4,z5,z6]),(0,[z1234,z0,z2,z4,z5,z6]),(0,[z15,z2,z4,z5,z14,z6]),(0,[z35,z1,z18,z25,z4,z5]),(0,[z1,z1235,z2,z4,z5,z6])],[(0,[z410,z0,z72,z4,z5,z6]),(0,[z15,z0,z2,z79,z4,z6]),(0,[z0,z1,z1236,z4,z5,z6])],[(0,[z0,z347,z2,z153,z5,z6]),(0,[z0,z2,z211,z7,z4,z6]),(0,[z15,z0,z4,z5,z412,z6])],[(0,[z258,z2,z4,z5,z14,z6]),(0,[z0,z18,z4,z5,z6,z128]),(0,[z0,z1,z283,z149,z5,z6]),(0,[z0,z1,z2,z4,z1237,z6]),(0,[z15,z0,z2,z155,z5,z6]),(0,[z0,z1,z2,z9,z114,z6]),(0,[z0,z1,z4,z124,z22,z6]),(0,[z0,z1,z25,z597,z5,z26])],[(0,[z0,z1,z2,z29,z246,z6]),(0,[z0,z1,z2,z7,z149,z6]),(0,[z0,z1,z2,z4,z173,z6])],[(0,[z0,z2,z406,z5,z11,z6]),(0,[z0,z1,z1238,z2,z4,z6]),(0,[z0,z209,z328,z4,z5,z6])],[(0,[z78,z1,z2,z9,z108,z6]),(0,[z35,z2,z4,z5,z6,z575]),(0,[z0,z1,z2,z9,z5,z621]),(0,[z0,z1,z1239,z4,z5,z6]),(0,[z0,z2,z4,z123,z11,z6]),(0,[z2,z4,z5,z1067,z11,z6]),(0,[z0,z1,z1124,z4,z31,z6])],[(0,[z0,z1,z2,z9,z173,z6]),(0,[z0,z1,z625,z2,z6,z27])],[(0,[z0,z1240,z2,z4,z5,z6])],[(0,[z1241,z1,z2,z4,z5,z6]),(0,[z0,z4,z5,z412,z6,z128]),(0,[z0,z1,z2,z4,z1242,z6])],[(0,[z0,z2,z4,z611,z11,z6]),(0,[z158,z1,z2,z113,z5,z6]),(0,[z0,z1243,z2,z4,z5,z6]),(0,[z0,z1,z2,z1140,z5,z6])],[(0,[z563,z2,z4,z5,z11,z6]),(0,[z15,z0,z2,z7,z4,z11]),(0,[z0,z1,z113,z5,z22,z6]),(0,[z1142,z1,z2,z4,z5,z6]),(0,[z0,z1,z265,z4,z29,z6]),(0,[z0,z1,z2,z123,z26,z6]),(0,[z0,z447,z398,z4,z5,z6])],[(0,[z0,z1,z4,z148,z22,z6]),(0,[z0,z1244,z2,z4,z5,z6]),(0,[z259,z2,z4,z5,z6,z304])],[(0,[z0,z1,z2,z5,z1245,z6]),(0,[z0,z1,z638,z2,z5,z26]),(0,[z0,z1,z2,z4,z1246,z6]),(0,[z0,z1,z183,z4,z6,z134])],[(0,[z585,z1,z2,z8,z5,z6]),(0,[z1,z2,z4,z31,z14,z6]),(0,[z0,z1,z2,z217,z19,z6]),(0,[z1,z168,z4,z29,z14,z6]),(0,[z0,z1,z170,z183,z4,z6])],[(0,[z0,z1,z18,z4,z33,z6]),(0,[z0,z1,z2,z611,z26,z6]),(0,[z0,z1,z2,z4,z1247,z6]),(0,[z35,z1,z2,z958,z5,z6]),(1,[z35,z1,z2,z4,z450]),(0,[z60,z1,z2,z4,z272,z6]),(0,[z259,z0,z2,z4,z428,z6])],[(0,[z1248,z1,z2,z4,z5,z6]),(0,[z582,z48,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z1249,z6]),(0,[z0,z1250,z2,z4,z5,z6]),(0,[z0,z1,z4,z634,z19,z6])],[(0,[z0,z1,z2,z4,z1251,z6]),(0,[z0,z1,z2,z4,z5,z880]),(0,[z1,z291,z2,z4,z270,z6]),(0,[z0,z1252,z2,z4,z29,z6])],[(0,[z0,z1,z2,z4,z1253,z6]),(0,[z1,z326,z2,z93,z5,z6]),(0,[z1,z322,z2,z4,z5,z6]),(0,[z66,z1,z2,z7,z4,z6]),(0,[z0,z2,z4,z29,z6,z575])],[(0,[z0,z1,z2,z4,z1254,z6]),(0,[z1255,z1,z2,z4,z5,z6]),(0,[z0,z1,z4,z5,z1256,z6]),(0,[z0,z4,z5,z152,z11,z6]),(0,[z0,z314,z2,z4,z29,z6]),(0,[z0,z1,z1026,z4,z5,z6])],[(0,[z1,z291,z2,z4,z31,z6]),(0,[z0,z1,z2,z4,z736,z6]),(0,[z0,z1,z9,z29,z19,z6]),(0,[z0,z1,z18,z4,z19,z22]),(0,[z1,z1257,z2,z4,z5,z6])],[(0,[z387,z10,z2,z4,z5,z6]),(0,[z1258,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z1259,z6])],[(0,[z0,z1,z2,z439,z327,z6]),(0,[z1260,z1,z2,z4,z5,z6])],[(0,[z0,z1,z361,z4,z19,z6]),(0,[z0,z1,z2,z7,z155,z6])],[(0,[z106,z1,z130,z153,z5,z6]),(0,[z0,z18,z4,z5,z11,z32]),(0,[z1,z437,z4,z5,z6,z286])],[(0,[z0,z1,z1261,z4,z5,z6]),(0,[z0,z258,z2,z7,z4,z6]),(0,[z0,z1,z426,z4,z19,z6]),(0,[z1,z2,z4,z1262,z5,z6]),(0,[z0,z1,z2,z4,z1263,z6]),(0,[z0,z1,z2,z4,z369,z6]),(0,[z0,z1,z170,z5,z268,z6])],[(0,[z1264,z0,z2,z4,z5,z6]),(0,[z40,z1,z762,z4,z5,z6]),(1,[z1,z2,z1190,z5,z6]),(0,[z0,z333,z2,z4,z29,z6])],[(0,[z0,z2,z149,z5,z11,z6]),(0,[z1,z18,z4,z29,z14,z6]),(0,[z0,z133,z4,z5,z11,z6]),(0,[z0,z1,z2,z886,z5,z6]),(0,[z0,z333,z2,z4,z19,z6])],[(0,[z35,z2,z4,z527,z5,z6]),(0,[z15,z0,z18,z4,z31,z6]),(0,[z0,z1,z647,z4,z19,z6]),(0,[z0,z1,z2,z9,z369,z6]),(0,[z202,z1,z169,z4,z5,z6])],[(0,[z0,z1265,z2,z4,z5,z6]),(0,[z0,z1,z2,z1266,z4,z6]),(0,[z0,z1,z4,z123,z19,z6]),(0,[z1,z136,z2,z155,z5,z6])],[(0,[z0,z1,z2,z1267,z4,z6]),(0,[z0,z1,z2,z1268,z5,z6]),(0,[z0,z1,z18,z4,z1269,z6])],[(0,[z35,z1,z2,z4,z5,z14])]],
   [[(0,[z34,z1,z2,z93,z5,z6]),(0,[z0,z1,z2,z7,z244,z6]),(0,[z15,z0,z2,z4,z5,z151]),(0,[z1,z291,z18,z4,z5,z6])],[(0,[z15,z0,z2,z4,z5,z201]),(0,[z52,z1,z2,z93,z29,z6]),(0,[z0,z2,z4,z913,z11,z6]),(0,[z0,z1,z190,z4,z29,z6])],[(0,[z1,z2,z4,z5,z6,z1270]),(0,[z0,z2,z439,z5,z11,z6])],[(0,[z52,z1,z2,z323,z93,z6]),(0,[z1,z2,z4,z108,z525,z6]),(0,[z0,z1,z2,z4,z228,z6]),(0,[z15,z2,z389,z4,z5,z6]),(0,[z0,z1,z2,z5,z26,z400])],[(0,[z1,z2,z389,z4,z19,z6]),(0,[z867,z1,z2,z4,z19,z6])],[(0,[z0,z2,z4,z5,z1271,z6]),(0,[z0,z2,z4,z5,z6,z1272]),(0,[z0,z1,z2,z1273,z5,z6]),(0,[z15,z0,z2,z4,z200,z6]),(0,[z0,z2,z4,z5,z6,z841]),(0,[z0,z1,z18,z5,z26,z32]),(0,[z0,z156,z2,z9,z5,z6]),(0,[z1,z116,z2,z7,z4,z6]),(0,[z0,z398,z2,z4,z141,z6])],[(0,[z1,z2,z762,z4,z5,z6]),(0,[z0,z1,z2,z4,z103,z6]),(0,[z15,z99,z2,z4,z5,z14]),(0,[z0,z1,z2,z9,z228,z6]),(0,[z0,z1,z2,z1274,z4,z6]),(0,[z91,z2,z4,z5,z11,z6])],[(0,[z0,z1,z4,z19,z22,z6]),(0,[z0,z1,z447,z5,z26,z6])],[(0,[z0,z2,z1158,z4,z5,z6]),(0,[z0,z1,z20,z2,z9,z31]),(0,[z0,z1,z183,z4,z256,z6]),(0,[z0,z1,z2,z9,z31,z6])],[(0,[z0,z1,z2,z4,z1275,z6]),(0,[z35,z1,z2,z4,z983,z6]),(0,[z0,z84,z2,z5,z26,z6]),(0,[z99,z1,z283,z4,z5,z14]),(0,[z0,z1,z2,z9,z103,z6]),(0,[z0,z1,z2,z1276,z4,z6]),(0,[z0,z1,z2,z4,z459,z6]),(0,[z60,z314,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z390,z6])],[(0,[z373,z2,z4,z5,z11,z6])],[(0,[z48,z2,z383,z4,z5,z6]),(0,[z0,z1,z1277,z4,z5,z6]),(0,[z0,z169,z4,z5,z11,z6]),(0,[z91,z1,z2,z5,z26,z6])],[(0,[z40,z71,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z1278,z6]),(0,[z0,z2,z211,z4,z31,z6]),(0,[z1,z2,z4,z402,z14,z6]),(0,[z0,z1,z2,z5,z1279,z6]),(0,[z0,z1,z2,z9,z390,z6]),(0,[z0,z57,z2,z7,z4,z6])],[(0,[z35,z991,z2,z4,z5,z6]),(0,[z1280,z1,z2,z4,z5,z6]),(0,[z127,z1,z4,z5,z431,z6]),(0,[z0,z1,z2,z4,z1281,z6])],[(0,[z2,z4,z5,z14,z11,z6]),(0,[z1282,z1,z2,z4,z5,z6]),(0,[z0,z1,z601,z4,z19,z6])],[(0,[z0,z2,z4,z5,z11,z420]),(0,[z0,z2,z879,z45,z5,z6]),(0,[z0,z1,z243,z2,z9,z19]),(0,[z373,z1,z2,z5,z26,z6])],[(0,[z0,z1,z4,z5,z1283,z6]),(0,[z1,z2,z4,z148,z14,z6]),(0,[z297,z0,z2,z7,z4,z6]),(0,[z0,z18,z211,z4,z5,z6]),(0,[z15,z0,z2,z4,z462,z6]),(0,[z0,z1,z437,z4,z5,z6]),(0,[z0,z1,z5,z26,z531,z6])],[(0,[z1,z2,z31,z26,z14,z6]),(0,[z0,z2,z5,z26,z11,z6]),(0,[z0,z1,z2,z4,z1284,z6]),(0,[z0,z1,z2,z4,z1285,z6]),(0,[z0,z1286,z2,z9,z5,z6])],[(0,[z1287,z0,z2,z4,z5,z6]),(0,[z1288,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z26,z285,z6])],[(0,[z0,z1,z2,z1289,z5,z6]),(0,[z10,z48,z2,z4,z19,z6]),(0,[z0,z1,z2,z7,z153,z6]),(0,[z0,z1,z18,z4,z323,z6]),(0,[z0,z1,z2,z4,z1290,z6]),(0,[z0,z1,z2,z9,z402,z6]),(0,[z1149,z1,z18,z4,z5,z6]),(0,[z1,z2,z5,z26,z6,z304]),(0,[z1291,z1,z2,z4,z5,z6])],[(0,[z504,z112,z2,z4,z5,z6]),(0,[z0,z1,z79,z4,z22,z6])],[(0,[z0,z1,z2,z4,z1292,z6]),(0,[z1,z4,z5,z218,z14,z6]),(0,[z0,z64,z2,z4,z425,z6]),(0,[z15,z0,z2,z4,z31,z11]),(0,[z15,z0,z437,z4,z5,z6]),(0,[z535,z1,z2,z4,z19,z6]),(0,[z0,z1,z220,z9,z5,z6]),(0,[z0,z313,z2,z7,z4,z6])],[(0,[z35,z105,z2,z23,z5,z6]),(0,[z388,z0,z212,z4,z5,z6]),(0,[z63,z1,z4,z5,z22,z6]),(0,[z1293,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z1294,z6]),(0,[z296,z1,z2,z5,z210,z6])],[(0,[z586,z1,z2,z93,z5,z6]),(0,[z0,z1,z1295,z4,z5,z6]),(0,[z0,z1,z4,z228,z22,z6]),(1,[z0,z2,z4,z5,z841]),(0,[z0,z2,z114,z4,z11,z6]),(0,[z0,z1,z18,z5,z210,z6]),(0,[z0,z1,z4,z455,z22,z6])],[(0,[z0,z1,z4,z5,z22,z6]),(0,[z0,z1,z2,z4,z1296,z6]),(0,[z1,z4,z5,z531,z14,z6]),(0,[z0,z1,z2,z4,z1297,z6]),(0,[z0,z1,z2,z4,z1298,z6]),(0,[z1,z2,z4,z1194,z5,z6]),(0,[z0,z190,z4,z5,z11,z6]),(0,[z0,z1,z4,z339,z22,z6])],[(0,[z0,z1,z2,z4,z1299,z6]),(0,[z0,z18,z7,z4,z11,z6])],[(0,[z0,z1,z2,z4,z1300,z6]),(0,[z0,z1,z2,z4,z1301,z6]),(0,[z1,z2,z1302,z4,z5,z6])],[(0,[z15,z0,z2,z4,z5,z581]),(0,[z15,z0,z17,z4,z19,z6]),(0,[z1,z1303,z2,z4,z5,z6]),(0,[z0,z18,z398,z4,z5,z6])],[(0,[z66,z1,z2,z4,z31,z6]),(0,[z65,z0,z72,z244,z5,z6])],[(0,[z35,z1,z283,z4,z5,z6]),(0,[z0,z74,z55,z4,z5,z6]),(0,[z0,z1,z18,z9,z5,z44])],[(0,[z15,z0,z18,z9,z4,z5]),(0,[z0,z2,z5,z26,z1304,z6]),(0,[z0,z1,z2,z1049,z26,z6])],[(0,[z0,z1,z2,z7,z348,z6]),(0,[z0,z1,z4,z37,z19,z6]),(0,[z0,z1305,z2,z5,z26,z6])]],
   [[(0,[z1,z418,z2,z4,z5,z14]),(0,[z0,z1,z2,z5,z1306,z6]),(0,[z0,z1,z2,z4,z50,z6]),(0,[z0,z2,z4,z29,z987,z6]),(0,[z0,z1168,z18,z4,z5,z6]),(0,[z0,z1,z2,z5,z1307,z6])],[(0,[z35,z1,z2,z4,z122,z6]),(0,[z65,z0,z72,z4,z29,z6]),(0,[z15,z0,z18,z4,z5,z11]),(0,[z0,z1,z18,z5,z237,z32])],[(0,[z15,z0,z2,z276,z5,z6]),(0,[z67,z0,z1,z223,z5,z6])],[(0,[z0,z258,z2,z4,z31,z6]),(0,[z1,z2,z4,z5,z6,z1308]),(0,[z0,z1,z170,z75,z19,z6]),(0,[z0,z1,z2,z9,z50,z6]),(0,[z0,z1,z123,z26,z22,z6])],[(0,[z303,z1,z130,z4,z5,z6]),(0,[z15,z0,z2,z4,z450,z6]),(0,[z15,z0,z9,z5,z22,z6]),(0,[z0,z1,z18,z4,z1174,z6]),(0,[z156,z116,z2,z4,z5,z6])],[(0,[z15,z35,z0,z2,z9,z5]),(0,[z158,z1,z4,z5,z218,z6]),(0,[z0,z1,z2,z207,z307,z6]),(0,[z0,z1,z18,z4,z1177,z6]),(0,[z0,z1,z2,z1309,z5,z6]),(0,[z61,z1,z2,z9,z5,z6])],[(0,[z0,z1,z4,z5,z1310,z6])],[],[(0,[z1,z2,z4,z33,z14,z6]),(0,[z15,z52,z2,z93,z5,z6]),(0,[z0,z1,z1311,z4,z5,z6]),(0,[z0,z1,z2,z4,z1312,z6]),(0,[z0,z1,z4,z688,z19,z6]),(0,[z1,z4,z5,z22,z14,z6]),(0,[z15,z0,z2,z406,z5,z6]),(0,[z66,z1,z18,z4,z5,z6]),(0,[z1313,z1,z2,z4,z5,z6])],[(0,[z35,z1,z638,z2,z4,z5]),(0,[z2,z4,z5,z11,z6,z304]),(0,[z0,z178,z2,z4,z29,z6]),(0,[z319,z398,z2,z4,z5,z6])],[(0,[z0,z1,z2,z515,z4,z31]),(0,[z1,z2,z4,z5,z6,z1314]),(0,[z319,z2,z4,z5,z11,z6]),(0,[z0,z398,z2,z4,z29,z6]),(0,[z0,z1,z4,z1315,z22,z6]),(0,[z0,z1240,z2,z7,z4,z6])],[(0,[z0,z1,z2,z4,z1316,z6]),(0,[z1,z2,z4,z19,z14,z6]),(0,[z1,z183,z4,z22,z14,z6]),(0,[z0,z267,z2,z45,z5,z6]),(0,[z0,z1,z170,z4,z455,z6]),(0,[z0,z398,z2,z4,z19,z6]),(0,[z0,z1,z2,z4,z428,z6]),(0,[z0,z1,z18,z4,z365,z6])],[(0,[z1,z2,z4,z462,z14,z6]),(0,[z0,z914,z2,z4,z19,z6]),(0,[z0,z1,z2,z4,z861,z6])],[(0,[z258,z2,z4,z93,z5,z6]),(0,[z15,z35,z2,z4,z5,z6]),(0,[z0,z1,z1317,z4,z5,z6]),(1,[z0,z2,z4,z870,z6]),(0,[z15,z2,z4,z5,z6,z304]),(0,[z0,z1318,z2,z4,z5,z6]),(0,[z0,z1,z2,z7,z31,z26])],[(0,[z0,z1,z2,z9,z428,z6])],[(0,[z0,z1319,z2,z4,z5,z6]),(0,[z1,z116,z2,z4,z31,z6]),(0,[z319,z1,z2,z5,z26,z6])],[(0,[z35,z1,z2,z4,z148,z6]),(0,[z15,z35,z2,z9,z5,z6]),(0,[z0,z1,z2,z348,z19,z6]),(0,[z15,z0,z18,z4,z365,z6])],[(0,[z1,z2,z4,z5,z14,z458])],[(0,[z28,z2,z4,z5,z46,z6]),(0,[z1,z1320,z2,z4,z5,z6]),(0,[z35,z1,z2,z4,z5,z450]),(0,[z2,z5,z26,z14,z11,z6]),(0,[z15,z0,z243,z2,z4,z5])],[(0,[z0,z1,z4,z122,z22,z6]),(0,[z1321,z1,z2,z4,z5,z6]),(1,[z0,z2,z879,z5,z6]),(1,[z15,z0,z2,z4,z450]),(0,[z0,z1,z4,z200,z152,z6])],[(0,[z0,z347,z2,z4,z19,z6]),(0,[z0,z1,z212,z4,z19,z6]),(0,[z0,z2,z4,z50,z11,z6])],[(0,[z1322,z1,z2,z4,z5,z6]),(0,[z0,z194,z2,z4,z19,z11]),(0,[z0,z1,z243,z2,z7,z4]),(0,[z0,z2,z9,z5,z6,z129])],[(0,[z0,z1,z2,z353,z19,z6]),(0,[z0,z1,z2,z5,z26,z448]),(0,[z0,z258,z4,z5,z22,z6]),(0,[z1323,z1,z2,z4,z5,z6]),(0,[z0,z57,z2,z4,z31,z6])],[(0,[z1,z18,z4,z365,z14,z6]),(0,[z1324,z1,z2,z4,z5,z6]),(0,[z0,z1,z1325,z4,z5,z6]),(0,[z15,z0,z18,z4,z5,z111]),(0,[z0,z1,z168,z4,z29,z6])],[(0,[z0,z2,z4,z5,z6,z1326]),(0,[z35,z1,z2,z244,z5,z6]),(0,[z1,z2,z1327,z4,z5,z6]),(0,[z1,z2,z79,z4,z14,z6]),(0,[z1,z2,z9,z5,z26,z14]),(0,[z0,z235,z72,z4,z5,z6]),(0,[z0,z1,z2,z9,z272,z6]),(0,[z1,z18,z4,z5,z6,z286]),(0,[z0,z2,z4,z5,z1328,z6]),(0,[z0,z1,z4,z31,z531,z6])],[(0,[z0,z1,z2,z5,z1329,z6]),(0,[z0,z1,z2,z4,z31,z599]),(0,[z0,z2,z4,z31,z11,z6]),(0,[z0,z1,z2,z50,z26,z6]),(0,[z160,z0,z4,z5,z480,z6])],[(0,[z0,z1,z1330,z4,z5,z6]),(0,[z297,z0,z2,z4,z31,z6]),(0,[z35,z1,z7,z4,z22,z6])],[(0,[z42,z2,z4,z5,z11,z6]),(0,[z0,z413,z64,z2,z4,z6]),(0,[z0,z1,z18,z4,z1206,z6]),(0,[z1,z2,z4,z31,z6,z304])],[(0,[z1,z2,z4,z5,z14,z6]),(0,[z0,z1,z4,z5,z1331,z6]),(0,[z0,z1,z2,z4,z488,z6]),(0,[z1,z2,z4,z445,z5,z14]),(0,[z35,z1,z20,z2,z4,z31]),(0,[z0,z1,z2,z4,z1332,z6]),(0,[z15,z0,z168,z4,z29,z6]),(0,[z0,z1,z4,z29,z22,z249]),(0,[z0,z1,z1333,z4,z5,z6])],[(0,[z15,z40,z139,z4,z5,z6]),(0,[z0,z333,z4,z5,z152,z6])],[(0,[z15,z0,z519,z4,z5,z6]),(0,[z0,z1,z2,z31,z26,z6]),(0,[z0,z56,z57,z2,z7,z4])],[(0,[z15,z0,z36,z37,z5,z6]),(0,[z0,z313,z2,z4,z31,z6])]],
   [[(0,[z35,z1,z2,z9,z29,z6]),(0,[z42,z1,z2,z5,z26,z6]),(0,[z0,z2,z4,z879,z5,z6]),(0,[z0,z2,z7,z4,z6,z568])],[(0,[z0,z1,z2,z5,z26,z324]),(0,[z15,z0,z2,z4,z488,z6]),(0,[z0,z1,z2,z4,z1334,z6])],[(0,[z0,z1,z1335,z2,z4,z5]),(0,[z0,z1,z4,z5,z1107,z6]),(0,[z0,z1,z2,z260,z19,z6]),(0,[z1,z116,z4,z5,z22,z6]),(0,[z0,z1,z4,z31,z22,z77])],[(0,[z35,z1,z2,z4,z5,z448]),(0,[z35,z1,z243,z2,z4,z19]),(0,[z0,z1,z4,z5,z1336,z6]),(0,[z0,z57,z220,z4,z5,z6])],[(0,[z0,z1,z2,z4,z1337,z6]),(0,[z0,z156,z2,z7,z4,z6])],[(0,[z0,z561,z2,z4,z29,z6])],[(0,[z35,z1,z2,z4,z488,z30]),(0,[z1,z197,z4,z5,z22,z6]),(0,[z0,z1,z23,z37,z19,z6])],[(0,[z0,z1338,z2,z4,z5,z6]),(0,[z15,z0,z2,z7,z4,z31]),(0,[z0,z1,z2,z384,z29,z6])],[(0,[z0,z1,z2,z384,z19,z6])],[(0,[z106,z1,z130,z4,z29,z6]),(0,[z0,z1,z1339,z4,z22,z6]),(0,[z0,z57,z4,z5,z22,z6])],[(0,[z106,z1,z130,z4,z19,z6]),(0,[z0,z1,z18,z4,z5,z668]),(0,[z35,z1,z2,z4,z5,z620]),(0,[z15,z1149,z2,z4,z5,z6])],[(0,[z0,z1,z4,z50,z19,z6]),(0,[z0,z313,z18,z4,z5,z6]),(0,[z0,z1,z2,z4,z845,z6]),(0,[z0,z1,z4,z1104,z152,z6])],[(0,[z0,z71,z2,z5,z26,z6]),(0,[z1,z139,z4,z5,z517,z6]),(0,[z58,z258,z2,z8,z5,z6]),(0,[z0,z1,z2,z1340,z5,z6]),(0,[z0,z1,z2,z1341,z4,z6]),(0,[z0,z1,z133,z4,z29,z6]),(0,[z0,z313,z220,z4,z5,z6])],[(0,[z0,z1,z2,z153,z29,z6]),(0,[z297,z0,z4,z5,z22,z6]),(0,[z0,z1,z4,z1342,z412,z6]),(0,[z0,z1,z133,z4,z19,z6]),(0,[z0,z1252,z2,z4,z5,z6])],[(0,[z0,z1,z2,z153,z19,z6]),(0,[z15,z0,z2,z217,z5,z6]),(0,[z0,z1,z170,z75,z7,z6]),(0,[z0,z1343,z2,z4,z29,z6]),(0,[z110,z0,z85,z2,z6,z27])],[(0,[z28,z167,z2,z4,z5,z6]),(1,[z1,z762,z4,z5,z6]),(0,[z35,z1,z2,z4,z5,z545]),(0,[z0,z1,z2,z4,z1344,z6]),(0,[z0,z1345,z2,z4,z5,z6]),(0,[z15,z0,z4,z5,z218,z111]),(0,[z0,z1,z4,z483,z365,z6]),(0,[z0,z1,z18,z4,z5,z22])],[(0,[z15,z0,z2,z4,z5,z841]),(0,[z0,z2,z4,z76,z6,z275]),(0,[z0,z1,z170,z26,z19,z6]),(0,[z0,z1,z2,z183,z4,z6]),(0,[z259,z0,z2,z5,z26,z6]),(0,[z0,z1,z1346,z5,z22,z6]),(0,[z0,z1,z2,z4,z6,z717]),(0,[z0,z1,z447,z4,z141,z6])],[(0,[z0,z732,z2,z4,z5,z6]),(0,[z1347,z2,z4,z5,z14,z6]),(0,[z1,z2,z4,z5,z1348,z6]),(0,[z0,z1,z18,z4,z295,z6]),(0,[z0,z1,z9,z5,z26,z22]),(0,[z0,z1,z25,z2,z26,z390]),(0,[z0,z1,z356,z260,z5,z6])],[(0,[z0,z1,z361,z4,z5,z6]),(0,[z1349,z0,z1,z2,z4,z6]),(0,[z0,z2,z7,z4,z6,z128]),(0,[z1350,z1,z2,z4,z5,z6]),(0,[z0,z2,z4,z124,z11,z6]),(0,[z0,z314,z2,z9,z5,z6])],[(0,[z0,z1,z283,z217,z5,z6]),(0,[z61,z57,z2,z4,z5,z6])],[(0,[z0,z1,z18,z79,z4,z6]),(0,[z15,z0,z18,z4,z5,z22]),(0,[z60,z1,z2,z4,z339,z6]),(0,[z0,z1,z220,z7,z4,z6])],[(0,[z0,z1,z2,z1351,z5,z6]),(0,[z105,z2,z23,z389,z5,z6]),(0,[z0,z1,z447,z4,z1352,z6])],[(0,[z0,z2,z4,z5,z6,z1353]),(0,[z0,z333,z2,z4,z5,z6]),(0,[z0,z1,z18,z155,z5,z6]),(0,[z0,z1,z2,z7,z779,z4])],[(0,[z0,z1,z2,z838,z5,z6]),(0,[z1,z2,z4,z122,z14,z6]),(0,[z35,z1,z2,z4,z5,z553]),(0,[z15,z0,z361,z4,z5,z6]),(0,[z0,z1,z446,z2,z7,z4]),(0,[z0,z1,z2,z124,z26,z6])],[(0,[z0,z2,z4,z5,z6,z1354]),(0,[z91,z1,z2,z439,z5,z6])],[(0,[z0,z1,z18,z4,z5,z368]),(0,[z0,z1,z2,z4,z1355,z6]),(0,[z0,z1,z2,z5,z1356,z6]),(0,[z0,z333,z2,z9,z5,z6])],[(0,[z0,z1,z2,z1357,z5,z6]),(0,[z0,z2,z113,z5,z11,z6]),(0,[z0,z1,z2,z4,z930,z6]),(0,[z0,z1,z2,z31,z237,z6]),(0,[z0,z1,z2,z4,z1358,z6])],[(0,[z0,z2,z4,z148,z11,z6]),(0,[z0,z1359,z2,z4,z5,z6]),(0,[z60,z561,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z285,z6])],[(0,[z28,z686,z2,z4,z5,z6]),(0,[z1,z2,z4,z5,z1360,z6]),(0,[z0,z1,z18,z4,z173,z6]),(0,[z202,z1,z2,z4,z29,z6]),(0,[z61,z313,z2,z4,z5,z6])],[(0,[z0,z1361,z2,z4,z5,z6]),(0,[z0,z1,z2,z1362,z4,z6]),(0,[z0,z1,z18,z2,z9,z31])],[(0,[z0,z1,z2,z9,z285,z6])],[(0,[z1,z2,z389,z4,z5,z6]),(0,[z0,z1,z2,z4,z492,z6]),(0,[z0,z1,z7,z4,z152,z6])]],
   [[(0,[z0,z1,z2,z148,z26,z6]),(0,[z0,z4,z5,z218,z11,z6]),(0,[z0,z1,z190,z9,z5,z6])],[(0,[z0,z876,z2,z4,z5,z6])],[(0,[z0,z1,z2,z9,z492,z6]),(0,[z0,z1,z2,z1339,z4,z6])],[(0,[z0,z2,z539,z45,z5,z6]),(0,[z0,z1,z2,z1363,z4,z6]),(0,[z193,z1,z2,z4,z263,z6])],[(0,[z48,z1,z2,z353,z5,z6]),(0,[z1,z1364,z2,z4,z5,z6]),(0,[z0,z1,z2,z1365,z4,z6])],[(0,[z106,z71,z130,z4,z5,z6]),(0,[z0,z1,z2,z4,z1366,z6]),(0,[z35,z1,z2,z4,z5,z372])],[(0,[z0,z1,z2,z4,z1367,z6]),(0,[z1,z4,z5,z531,z6,z580])],[(0,[z0,z1,z361,z4,z1024,z6]),(0,[z0,z1,z2,z879,z5,z6]),(0,[z499,z2,z4,z5,z6,z575])],[(0,[z1,z2,z4,z1190,z5,z6]),(0,[z35,z1,z2,z113,z5,z6]),(0,[z0,z1,z4,z5,z1368,z6]),(0,[z15,z0,z25,z2,z5,z26]),(0,[z1369,z1,z2,z4,z5,z6])],[(0,[z0,z71,z2,z153,z5,z6]),(0,[z1,z2,z93,z5,z620,z6]),(0,[z0,z1,z4,z124,z19,z6])],[(0,[z0,z1,z2,z1370,z5,z6]),(0,[z0,z1,z1371,z4,z5,z6]),(0,[z0,z1,z9,z5,z412,z6]),(0,[z0,z97,z2,z23,z5,z6]),(0,[z15,z0,z2,z9,z5,z26]),(0,[z1,z322,z18,z4,z5,z6]),(0,[z0,z117,z2,z155,z5,z6]),(0,[z0,z4,z5,z22,z1065,z6]),(0,[z0,z1372,z2,z5,z26,z6])],[(0,[z1373,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z1374,z6]),(0,[z15,z0,z2,z4,z5,z698]),(0,[z0,z1,z37,z26,z19,z6]),(0,[z0,z1,z4,z29,z391,z6]),(0,[z0,z1,z18,z4,z736,z6]),(0,[z1375,z0,z2,z4,z5,z6]),(0,[z259,z0,z2,z5,z237,z6]),(0,[z0,z1,z960,z4,z5,z6])],[(0,[z15,z2,z9,z5,z14,z6]),(0,[z0,z1,z18,z542,z4,z5]),(0,[z0,z1,z2,z4,z1376,z6]),(0,[z0,z1,z519,z177,z5,z6]),(0,[z0,z1,z289,z2,z4,z31]),(0,[z0,z1,z2,z1214,z19,z6]),(0,[z0,z1,z2,z260,z7,z6])],[(0,[z10,z48,z2,z4,z5,z6]),(0,[z0,z1,z1377,z4,z5,z6]),(0,[z387,z2,z4,z5,z6,z473]),(0,[z0,z1,z597,z4,z29,z6]),(0,[z1,z2,z4,z295,z6,z286]),(0,[z0,z156,z2,z4,z31,z6])],[(0,[z1,z2,z4,z5,z14,z533]),(0,[z15,z35,z2,z7,z4,z6]),(0,[z0,z1,z2,z4,z1378,z6]),(0,[z0,z475,z2,z45,z5,z6])],[(0,[z10,z2,z4,z5,z6,z344]),(0,[z1,z2,z4,z5,z984,z30])],[(0,[z15,z2,z4,z5,z14,z11]),(0,[z0,z1,z18,z4,z369,z6]),(0,[z0,z1379,z2,z4,z5,z6]),(0,[z0,z1,z2,z26,z1380,z6])],[(0,[z0,z1,z2,z5,z1381,z6]),(0,[z0,z1,z2,z1382,z5,z6]),(0,[z0,z1,z2,z1383,z5,z6]),(0,[z0,z156,z2,z4,z390,z6])],[(0,[z35,z2,z4,z5,z6,z128]),(0,[z1,z4,z31,z22,z14,z6]),(0,[z0,z4,z5,z22,z11,z6]),(0,[z0,z1,z18,z4,z29,z32]),(0,[z0,z1,z2,z7,z166,z6]),(0,[z110,z0,z1,z2,z6,z27])],[(0,[z0,z2,z4,z5,z6,z1384]),(0,[z1385,z1,z2,z4,z5,z6]),(0,[z1,z2,z1386,z4,z5,z6]),(0,[z0,z1387,z2,z4,z5,z6]),(0,[z0,z1,z18,z4,z19,z32]),(0,[z0,z1,z2,z5,z1388,z6])],[(0,[z0,z1389,z2,z4,z5,z6]),(0,[z0,z1,z4,z19,z531,z6]),(0,[z0,z1,z2,z5,z1118,z6]),(0,[z1,z4,z5,z22,z6,z304]),(0,[z0,z1,z56,z2,z7,z26])],[(0,[z1,z512,z2,z4,z5,z14]),(0,[z147,z1,z2,z4,z162,z6]),(0,[z0,z1,z474,z2,z9,z5]),(0,[z0,z2,z4,z19,z11,z6]),(0,[z0,z1,z447,z4,z19,z6]),(0,[z0,z1,z2,z9,z327,z6])],[(0,[z35,z1,z2,z4,z33,z6]),(0,[z0,z1,z2,z1390,z4,z6]),(0,[z1,z2,z515,z4,z5,z14]),(0,[z35,z1,z18,z4,z5,z14]),(0,[z35,z1,z4,z123,z22,z6]),(0,[z99,z1,z18,z4,z5,z14]),(0,[z1,z2,z4,z5,z6,z1391]),(0,[z0,z170,z75,z5,z11,z6]),(0,[z0,z1392,z2,z4,z5,z6])],[(0,[z0,z84,z2,z4,z19,z6]),(0,[z1,z2,z4,z19,z6,z304])],[(0,[z0,z314,z2,z37,z5,z6]),(0,[z91,z1,z2,z4,z29,z6]),(0,[z110,z373,z1,z2,z6,z27])],[(0,[z0,z1,z2,z4,z31,z49]),(0,[z60,z1,z36,z37,z5,z6]),(0,[z91,z1,z2,z4,z19,z6]),(0,[z1,z136,z2,z4,z285,z6]),(0,[z0,z1286,z2,z4,z31,z6])],[(0,[z1,z4,z37,z19,z14,z6]),(0,[z1,z2,z4,z1174,z14,z6]),(0,[z0,z1,z18,z4,z228,z6]),(0,[z0,z1,z2,z4,z450,z490]),(0,[z1,z2,z4,z200,z6,z286])],[(0,[z1,z447,z4,z5,z14,z6]),(0,[z0,z1,z133,z5,z307,z6]),(0,[z0,z1,z4,z285,z22,z6]),(0,[z0,z1,z2,z584,z39,z6])],[(0,[z1,z170,z4,z19,z14,z6]),(0,[z466,z2,z4,z5,z14,z6]),(0,[z65,z0,z72,z4,z5,z6]),(0,[z0,z1,z288,z4,z19,z6]),(0,[z373,z1,z2,z4,z29,z6]),(0,[z145,z0,z1,z4,z365,z6])],[(0,[z0,z1,z1393,z2,z4,z6]),(0,[z0,z2,z4,z5,z1065,z6]),(0,[z0,z1,z1394,z4,z5,z6]),(0,[z1,z212,z4,z5,z14,z6]),(0,[z0,z1,z170,z75,z5,z6]),(0,[z0,z1395,z2,z4,z5,z6]),(0,[z0,z1,z2,z439,z19,z6]),(0,[z373,z1,z2,z4,z19,z6]),(0,[z0,z1,z220,z4,z31,z6])],[(0,[z0,z2,z4,z29,z6,z128]),(0,[z1396,z1,z2,z4,z5,z6])]],
   [[(0,[z0,z1,z164,z4,z19,z6]),(0,[z0,z1,z2,z5,z1397,z6]),(0,[z0,z2,z4,z1398,z5,z6]),(0,[z65,z0,z72,z9,z5,z6]),(0,[z0,z1,z1399,z2,z4,z6]),(0,[z1,z2,z7,z389,z4,z6]),(0,[z0,z1,z2,z9,z31,z77])],[(0,[z388,z0,z2,z4,z29,z6]),(0,[z0,z1,z4,z173,z22,z6]),(0,[z0,z1,z18,z4,z459,z6]),(0,[z0,z18,z5,z26,z11,z6]),(0,[z0,z1,z18,z4,z390,z6]),(0,[z0,z156,z4,z5,z22,z6])],[(0,[z0,z1,z38,z5,z26,z6])],[(0,[z0,z1,z2,z4,z1400,z6]),(0,[z0,z1,z2,z4,z1401,z6]),(0,[z0,z2,z79,z4,z11,z6]),(0,[z0,z1,z18,z4,z462,z6]),(0,[z15,z0,z170,z75,z5,z6])],[(0,[z42,z2,z4,z45,z5,z6]),(0,[z0,z105,z2,z5,z315,z6]),(0,[z0,z1,z328,z4,z369,z6]),(0,[z0,z1,z1402,z2,z4,z19])],[(0,[z63,z2,z4,z5,z11,z6]),(0,[z15,z0,z20,z2,z9,z5])],[(0,[z0,z1,z1403,z4,z5,z6]),(0,[z78,z1,z2,z4,z292,z6]),(0,[z35,z1,z2,z647,z4,z5]),(0,[z0,z2,z4,z228,z11,z6]),(0,[z0,z1,z2,z4,z1404,z6]),(0,[z0,z398,z2,z4,z5,z6]),(0,[z0,z1,z401,z37,z5,z6]),(0,[z0,z194,z38,z4,z5,z11]),(0,[z0,z2,z4,z455,z11,z6]),(0,[z0,z1,z4,z5,z531,z6]),(0,[z0,z57,z2,z341,z5,z6])],[(0,[z0,z2,z4,z5,z11,z6]),(0,[z1,z2,z1405,z4,z5,z6]),(0,[z65,z0,z101,z4,z5,z6]),(0,[z0,z2,z4,z339,z11,z6])],[(0,[z1,z2,z348,z5,z14,z6]),(0,[z0,z178,z2,z9,z5,z6])],[(0,[z0,z2,z4,z1406,z5,z6]),(0,[z1,z2,z4,z5,z6,z304]),(0,[z0,z2,z4,z5,z6,z1407]),(0,[z0,z1,z2,z4,z1408,z6]),(0,[z810,z1,z2,z4,z5,z6]),(0,[z0,z398,z2,z9,z5,z6])],[(0,[z0,z1,z2,z1409,z5,z6]),(0,[z63,z1,z2,z5,z26,z6]),(0,[z1410,z1,z2,z4,z19,z6]),(0,[z1411,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z9,z124,z6])],[(0,[z35,z138,z1,z2,z4,z6]),(0,[z0,z1,z2,z348,z5,z6]),(0,[z0,z1,z2,z228,z26,z6]),(0,[z0,z1,z4,z5,z1412,z6]),(0,[z0,z178,z2,z5,z210,z6])],[(0,[z0,z1,z2,z5,z26,z6]),(0,[z1,z2,z5,z246,z14,z6]),(0,[z0,z1,z2,z4,z1136,z6]),(0,[z0,z1,z2,z4,z123,z6]),(0,[z0,z1,z2,z1413,z4,z6]),(0,[z0,z1,z4,z29,z152,z6])],[(0,[z0,z1,z2,z4,z1414,z6]),(0,[z1,z687,z2,z4,z108,z6]),(0,[z0,z2,z4,z5,z6,z1415])],[(0,[z0,z1,z2,z4,z1416,z6]),(0,[z0,z1,z18,z4,z5,z581]),(0,[z1417,z1,z2,z4,z5,z6]),(0,[z0,z64,z2,z143,z26,z6]),(0,[z0,z57,z190,z4,z5,z6])],[(0,[z0,z347,z2,z4,z5,z6]),(0,[z0,z1,z212,z4,z5,z6]),(0,[z0,z1,z1165,z2,z4,z5]),(0,[z88,z1,z2,z4,z814,z6]),(0,[z0,z1418,z1,z2,z4,z6]),(0,[z1419,z1,z2,z4,z5,z6]),(0,[z296,z1,z4,z5,z22,z6]),(0,[z0,z1,z2,z4,z1420,z6]),(0,[z0,z313,z2,z341,z5,z6])],[(0,[z15,z0,z2,z348,z5,z6]),(0,[z0,z194,z2,z4,z5,z11]),(0,[z0,z1,z2,z9,z455,z6])],[(0,[z112,z2,z4,z5,z598,z6]),(0,[z1421,z0,z2,z4,z5,z6]),(0,[z0,z1,z2,z353,z5,z6]),(0,[z35,z1,z18,z2,z4,z31]),(0,[z35,z2,z4,z5,z11,z30]),(0,[z1,z2,z5,z237,z14,z6]),(0,[z15,z0,z2,z4,z123,z6]),(0,[z0,z314,z2,z7,z4,z6])],[(0,[z0,z1,z26,z19,z22,z6]),(0,[z0,z1,z9,z7,z22,z6]),(0,[z0,z85,z2,z5,z26,z6]),(0,[z0,z1,z2,z9,z200,z44])],[(0,[z0,z1,z2,z4,z1422,z6])],[(0,[z15,z0,z212,z4,z5,z6]),(0,[z15,z66,z2,z4,z5,z6]),(0,[z1423,z1,z2,z4,z5,z6]),(0,[z0,z1,z652,z4,z19,z6]),(0,[z0,z2,z4,z5,z1304,z6])],[(0,[z0,z1,z2,z4,z1424,z6]),(0,[z0,z1,z2,z4,z708,z6])],[(0,[z15,z0,z2,z353,z5,z6]),(0,[z297,z2,z4,z5,z14,z6]),(0,[z35,z1,z2,z5,z26,z30]),(0,[z308,z1,z4,z5,z22,z6])],[(0,[z0,z5,z26,z22,z11,z6]),(0,[z0,z1425,z2,z4,z29,z6]),(0,[z0,z313,z190,z4,z5,z6])],[(0,[z0,z1426,z2,z4,z5,z6]),(0,[z15,z99,z0,z2,z9,z5]),(0,[z0,z55,z825,z4,z5,z6]),(0,[z0,z1,z18,z4,z50,z6]),(0,[z0,z333,z2,z7,z4,z6])],[(0,[z0,z1,z1427,z4,z5,z6]),(0,[z15,z35,z2,z4,z31,z6]),(0,[z35,z1,z212,z4,z5,z30]),(0,[z0,z1,z4,z29,z362,z6]),(0,[z0,z1,z38,z384,z5,z6]),(0,[z0,z1,z170,z4,z19,z6]),(0,[z1,z1428,z4,z5,z22,z6])],[(0,[z58,z1,z2,z8,z31,z6]),(0,[z15,z0,z2,z5,z246,z6]),(0,[z0,z1,z2,z244,z19,z6]),(0,[z158,z1,z4,z5,z22,z6]),(0,[z0,z1,z2,z5,z1429,z6])],[(0,[z1430,z0,z2,z4,z5,z6]),(0,[z15,z0,z2,z4,z611,z6]),(0,[z0,z1,z2,z4,z1431,z6]),(0,[z35,z1,z2,z4,z323,z6]),(0,[z0,z1,z18,z406,z5,z6]),(0,[z99,z0,z1,z18,z4,z31]),(0,[z0,z1,z18,z9,z50,z6])],[(0,[z0,z2,z4,z5,z1432,z6]),(0,[z0,z1,z18,z4,z5,z107]),(0,[z0,z1,z25,z2,z4,z450]),(0,[z0,z1,z29,z26,z22,z6]),(0,[z0,z18,z117,z4,z5,z6]),(0,[z0,z1,z4,z1433,z22,z6]),(0,[z0,z1,z4,z5,z1434,z6])],[(0,[z0,z1435,z1,z2,z4,z6]),(0,[z0,z1,z2,z4,z1436,z6]),(0,[z0,z1,z2,z9,z339,z6]),(0,[z0,z1,z2,z9,z450,z19]),(0,[z0,z1,z2,z260,z5,z6])],[(0,[z35,z1,z2,z4,z5,z381]),(0,[z15,z0,z2,z4,z477,z6]),(0,[z15,z0,z170,z4,z19,z6]),(0,[z15,z110,z0,z2,z6,z27]),(0,[z0,z1,z1437,z4,z5,z6]),(0,[z0,z1,z2,z9,z4,z450]),(0,[z319,z1,z2,z4,z19,z6])],[(0,[z35,z1,z18,z4,z31,z5]),(0,[z35,z117,z2,z4,z5,z6]),(0,[z35,z1,z2,z5,z210,z6]),(0,[z15,z0,z169,z4,z5,z6]),(0,[z0,z1,z2,z4,z1107,z6]),(0,[z0,z1,z4,z223,z19,z6])]],
   [[(0,[z35,z2,z211,z4,z5,z6]),(0,[z0,z1,z2,z1438,z5,z6]),(0,[z15,z319,z2,z4,z5,z6]),(0,[z0,z85,z169,z4,z5,z6])],[(0,[z0,z1,z2,z1439,z5,z6]),(0,[z0,z1,z476,z4,z19,z6]),(0,[z61,z1,z4,z5,z22,z6])],[(0,[z28,z1320,z2,z4,z5,z6]),(0,[z0,z2,z4,z122,z11,z6]),(0,[z138,z0,z2,z4,z11,z6]),(0,[z35,z1,z5,z26,z22,z6]),(0,[z15,z0,z2,z260,z5,z6]),(0,[z1,z18,z144,z4,z5,z6]),(0,[z0,z1,z437,z9,z5,z44])],[(0,[z35,z1,z4,z5,z218,z6]),(0,[z0,z1,z283,z4,z477,z6]),(0,[z0,z1,z2,z384,z5,z6]),(0,[z0,z1,z18,z4,z428,z6])],[(0,[z10,z563,z2,z4,z5,z6]),(0,[z0,z1440,z2,z4,z5,z6]),(0,[z0,z18,z4,z50,z11,z6]),(0,[z0,z561,z2,z9,z5,z6]),(0,[z0,z1,z166,z5,z22,z6])],[(0,[z106,z1,z130,z4,z5,z6]),(0,[z35,z1,z2,z9,z5,z44]),(0,[z2,z4,z5,z14,z6,z568]),(0,[z0,z1,z2,z4,z1441,z6])],[(0,[z1,z36,z37,z5,z14,z6]),(0,[z0,z1,z2,z4,z1442,z6])],[(0,[z0,z1,z1443,z4,z5,z6]),(0,[z0,z1,z4,z1294,z22,z6]),(0,[z1,z1444,z2,z4,z5,z6]),(0,[z1,z2,z7,z4,z6,z286])],[(0,[z106,z1,z130,z9,z5,z6]),(0,[z35,z1168,z2,z4,z5,z6]),(0,[z0,z1,z133,z4,z5,z6]),(0,[z15,z0,z2,z4,z5,z503]),(0,[z0,z957,z2,z4,z5,z6]),(0,[z0,z1,z2,z5,z237,z6]),(0,[z0,z2,z5,z26,z6,z568])],[(0,[z0,z1,z2,z153,z5,z6]),(0,[z0,z1,z2,z4,z1445,z6]),(0,[z35,z2,z7,z4,z11,z6]),(0,[z0,z18,z4,z31,z11,z6]),(0,[z0,z1,z2,z439,z7,z6]),(0,[z1,z2,z4,z5,z1446,z6])],[(0,[z0,z1,z1447,z4,z5,z6]),(0,[z0,z1,z1448,z4,z5,z6]),(0,[z0,z1,z2,z4,z1449,z6]),(0,[z0,z1343,z2,z4,z5,z6])],[(0,[z0,z1,z133,z9,z5,z6]),(0,[z0,z1,z133,z4,z207,z6]),(0,[z0,z1,z2,z29,z210,z6]),(0,[z0,z1,z2,z166,z428,z6]),(0,[z0,z1,z2,z7,z276,z6]),(0,[z0,z1,z1450,z4,z5,z6])],[(0,[z0,z1451,z2,z4,z5,z6]),(0,[z15,z35,z4,z5,z22,z6]),(0,[z0,z413,z47,z2,z45,z6]),(0,[z0,z1,z5,z307,z22,z6]),(0,[z0,z2,z4,z5,z6,z1452]),(0,[z0,z2,z4,z1453,z19,z6]),(0,[z0,z1,z2,z1454,z29,z6]),(0,[z0,z1,z5,z210,z22,z6])],[(0,[z0,z1,z2,z1455,z5,z6]),(0,[z15,z0,z2,z5,z237,z6])],[(0,[z0,z1,z2,z4,z1456,z6]),(0,[z1,z291,z519,z4,z5,z6]),(0,[z0,z1,z38,z4,z1457,z6]),(0,[z0,z1,z2,z9,z5,z234]),(0,[z0,z1458,z2,z4,z5,z6]),(0,[z0,z1,z356,z4,z29,z6]),(0,[z0,z1,z9,z5,z22,z44]),(0,[z0,z1,z7,z26,z22,z6]),(0,[z1,z322,z2,z341,z5,z6])],[(0,[z0,z1,z2,z1459,z5,z6]),(0,[z106,z297,z130,z4,z5,z6]),(0,[z0,z1,z2,z1190,z5,z6]),(0,[z42,z1,z2,z4,z19,z6]),(0,[z0,z1,z4,z29,z218,z6]),(0,[z0,z1,z2,z4,z1460,z6]),(0,[z0,z1,z4,z1018,z19,z6]),(0,[z1461,z1,z2,z4,z19,z6])],[(0,[z0,z1,z2,z5,z1462,z6]),(0,[z0,z1463,z2,z4,z5,z6]),(0,[z0,z1,z4,z1420,z22,z6]),(0,[z0,z1,z4,z31,z531,z77])],[(0,[z1,z573,z2,z4,z5,z14]),(0,[z0,z172,z2,z4,z103,z6]),(0,[z0,z1,z2,z1464,z4,z6]),(0,[z0,z2,z4,z31,z11,z77]),(0,[z1465,z1,z2,z4,z5,z6]),(0,[z0,z1,z18,z50,z26,z6])],[(0,[z0,z2,z4,z1466,z5,z6]),(0,[z0,z1,z2,z9,z135,z6]),(0,[z0,z1467,z1,z2,z9,z6])],[(0,[z0,z1,z2,z4,z1468,z6]),(0,[z0,z1469,z2,z4,z19,z6])],[(0,[z0,z1,z2,z9,z5,z221]),(0,[z0,z1,z18,z4,z488,z6]),(0,[z0,z1,z1470,z4,z5,z6])],[(0,[z42,z48,z2,z4,z5,z6]),(0,[z0,z361,z4,z5,z11,z6]),(0,[z1,z2,z4,z5,z1471,z6]),(0,[z0,z1,z2,z1028,z5,z6]),(0,[z1472,z0,z1,z2,z4,z6]),(0,[z0,z1,z18,z4,z5,z463])],[(0,[z0,z1473,z2,z4,z5,z6]),(0,[z0,z1,z18,z4,z349,z5]),(0,[z0,z1474,z2,z4,z5,z6]),(0,[z0,z195,z185,z4,z5,z6]),(0,[z0,z1,z18,z31,z26,z6]),(0,[z0,z1,z2,z31,z26,z77]),(0,[z281,z0,z2,z4,z650,z6]),(0,[z2,z4,z5,z6,z568,z580]),(0,[z1,z322,z190,z4,z5,z6])],[(0,[z35,z258,z2,z4,z5,z6]),(0,[z2,z4,z5,z14,z6,z128]),(0,[z0,z437,z4,z5,z11,z6])],[(0,[z0,z1,z4,z5,z1475,z6]),(0,[z0,z1,z2,z4,z1457,z6]),(0,[z0,z1,z36,z7,z37,z6]),(0,[z0,z1476,z2,z4,z5,z6])],[(0,[z40,z1,z605,z4,z5,z6]),(0,[z0,z1,z2,z9,z5,z257]),(0,[z0,z1,z2,z542,z5,z26]),(0,[z0,z1,z4,z5,z1477,z6]),(0,[z0,z1,z1478,z4,z5,z6]),(0,[z0,z1392,z2,z7,z4,z6])],[(0,[z0,z2,z5,z26,z6,z128]),(0,[z84,z2,z4,z5,z14,z6]),(0,[z0,z1,z2,z4,z1380,z6]),(0,[z0,z1,z133,z114,z4,z6]),(0,[z0,z977,z2,z4,z5,z6]),(0,[z0,z1,z18,z7,z4,z31]),(0,[z1,z1120,z2,z4,z5,z6]),(0,[z110,z202,z1,z2,z6,z27]),(0,[z0,z1,z2,z6,z717,z27])],[(0,[z0,z71,z2,z4,z19,z6]),(0,[z1,z18,z4,z5,z6,z159]),(0,[z0,z314,z2,z4,z31,z6]),(0,[z202,z1,z2,z9,z5,z6]),(0,[z0,z1476,z2,z9,z5,z6])],[],[(0,[z0,z57,z2,z5,z26,z6])],[(0,[z0,z4,z31,z22,z11,z6]),(0,[z259,z0,z2,z4,z29,z6])],[(0,[z0,z1,z212,z4,z1479,z6]),(0,[z65,z0,z72,z7,z4,z6])]],
   [[],[(0,[z0,z1,z18,z217,z5,z6]),(0,[z0,z1,z433,z4,z22,z6])],[(0,[z18,z4,z5,z14,z11,z6]),(0,[z0,z333,z2,z4,z31,z6])],[(0,[z0,z1,z2,z5,z1480,z6]),(0,[z35,z259,z2,z4,z5,z6]),(0,[z0,z172,z4,z5,z22,z6]),(0,[z1,z2,z4,z103,z14,z6])],[(0,[z0,z1481,z2,z4,z5,z6]),(0,[z0,z194,z2,z177,z5,z11])],[(0,[z0,z1,z2,z4,z1482,z6]),(0,[z0,z1,z1483,z4,z5,z6]),(0,[z0,z1,z2,z4,z1484,z6])],[],[(0,[z0,z447,z4,z5,z11,z6]),(0,[z0,z1,z5,z26,z152,z6]),(0,[z0,z178,z2,z7,z4,z6])],[(0,[z0,z1,z18,z183,z4,z6]),(0,[z333,z2,z4,z5,z6,z286]),(0,[z0,z398,z2,z7,z4,z6])],[(0,[z52,z1,z2,z93,z31,z6]),(0,[z1,z2,z9,z5,z14,z6]),(0,[z0,z212,z4,z5,z11,z6]),(0,[z1,z144,z2,z4,z29,z6])],[(0,[z15,z0,z2,z4,z5,z458]),(0,[z0,z1,z1485,z4,z5,z6]),(0,[z35,z1,z4,z31,z22,z6]),(0,[z35,z57,z2,z4,z5,z6]),(0,[z15,z0,z2,z4,z1484,z6]),(0,[z0,z1,z2,z113,z19,z6]),(0,[z998,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z1486,z6]),(0,[z1,z2,z197,z5,z26,z6]),(0,[z1,z2,z389,z4,z31,z6]),(0,[z0,z1,z2,z647,z4,z31]),(0,[z0,z1,z2,z9,z5,z268])],[(0,[z0,z1,z2,z149,z103,z6])],[(0,[z0,z1,z2,z1487,z5,z6]),(0,[z0,z1,z4,z19,z6,z134]),(0,[z0,z1,z597,z9,z5,z6])],[(0,[z0,z1488,z2,z4,z5,z6]),(0,[z0,z314,z4,z5,z22,z6]),(0,[z1,z1489,z2,z4,z5,z6]),(0,[z0,z1,z265,z4,z50,z6]),(0,[z0,z333,z18,z4,z5,z6])],[(0,[z0,z1,z2,z4,z1490,z6]),(0,[z0,z1,z18,z4,z5,z32])],[(0,[z1,z2,z5,z210,z14,z6]),(0,[z0,z2,z4,z31,z6,z568])],[(0,[z0,z1,z447,z4,z5,z6])],[(0,[z297,z58,z2,z4,z5,z6]),(0,[z0,z1,z2,z1491,z5,z6]),(0,[z0,z1,z18,z9,z5,z32]),(1,[z0,z1,z2,z6,z717])],[(0,[z0,z84,z2,z4,z5,z6]),(0,[z35,z313,z2,z4,z5,z6]),(0,[z0,z1,z18,z4,z285,z6]),(0,[z0,z209,z2,z5,z26,z6])],[(0,[z15,z35,z2,z4,z5,z111]),(0,[z1492,z1,z2,z4,z5,z6]),(0,[z0,z1,z4,z141,z22,z6]),(0,[z0,z2,z4,z295,z6,z129]),(0,[z0,z57,z2,z276,z5,z6])],[(0,[z91,z1,z2,z4,z5,z6]),(0,[z0,z1,z168,z29,z26,z6]),(0,[z0,z1361,z18,z4,z5,z6]),(0,[z0,z1,z260,z5,z22,z6]),(0,[z0,z1,z2,z4,z141,z6])],[(0,[z1,z1493,z2,z4,z5,z6]),(0,[z15,z0,z447,z4,z5,z6])],[],[(0,[z0,z1,z2,z5,z1494,z6]),(0,[z15,z308,z2,z4,z5,z6]),(0,[z91,z1,z2,z9,z5,z6])],[(0,[z347,z2,z4,z5,z14,z6]),(0,[z373,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z1495,z5,z6]),(0,[z35,z1,z2,z4,z295,z6]),(0,[z0,z47,z2,z7,z45,z6]),(0,[z0,z1,z2,z439,z5,z6])],[(0,[z15,z0,z2,z4,z141,z6]),(0,[z0,z1,z2,z4,z31,z249]),(0,[z0,z1,z2,z4,z1352,z6])],[(0,[z0,z1,z2,z4,z1496,z6]),(0,[z116,z398,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z1497,z6]),(0,[z0,z1,z2,z4,z1498,z6]),(0,[z15,z0,z1,z18,z4,z31]),(0,[z0,z1,z2,z31,z307,z6]),(0,[z373,z1,z2,z9,z5,z6])],[(0,[z0,z1,z18,z9,z5,z26]),(0,[z110,z0,z1,z169,z6,z27]),(0,[z0,z313,z2,z276,z5,z6])],[(0,[z0,z1,z1499,z4,z5,z6]),(0,[z15,z0,z2,z439,z5,z6]),(0,[z1,z2,z5,z237,z6,z304]),(0,[z0,z1,z1500,z4,z5,z6]),(0,[z0,z1,z261,z5,z224,z6])],[(0,[z0,z1,z2,z1501,z5,z6]),(0,[z15,z0,z283,z4,z5,z6]),(0,[z1,z2,z4,z135,z14,z6]),(0,[z1,z2,z5,z307,z6,z159]),(0,[z0,z1502,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z1503,z6]),(0,[z373,z85,z2,z4,z5,z6]),(0,[z0,z2,z9,z1158,z5,z6])]],
   [[(0,[z1,z617,z2,z4,z5,z14]),(0,[z388,z0,z2,z9,z5,z6])],[(0,[z297,z112,z2,z4,z5,z6]),(0,[z0,z2,z4,z5,z315,z11]),(0,[z0,z1,z4,z207,z218,z6]),(0,[z1,z2,z4,z5,z6,z1504]),(0,[z0,z209,z169,z4,z5,z6])],[(0,[z0,z2,z4,z31,z6,z128])],[(0,[z15,z0,z2,z4,z122,z6]),(0,[z0,z47,z2,z45,z29,z6])],[(0,[z35,z1,z2,z4,z173,z6]),(0,[z0,z1,z183,z4,z22,z6]),(0,[z1375,z0,z18,z4,z5,z6]),(0,[z0,z1,z190,z4,z50,z6]),(0,[z1,z25,z116,z2,z5,z26])],[(0,[z0,z2,z4,z1505,z5,z6]),(0,[z64,z2,z4,z143,z14,z6]),(0,[z1410,z1,z2,z4,z5,z6])],[(0,[z10,z48,z18,z4,z5,z6]),(0,[z0,z1,z2,z4,z1506,z6]),(0,[z0,z1,z2,z406,z79,z6]),(0,[z0,z18,z4,z19,z11,z6])],[(0,[z106,z1,z130,z7,z4,z6]),(0,[z0,z1,z2,z1507,z4,z6]),(0,[z0,z117,z2,z4,z285,z6]),(0,[z0,z1,z2,z9,z5,z331])],[(0,[z0,z1,z1508,z4,z5,z6]),(0,[z0,z1509,z2,z4,z5,z6]),(0,[z0,z1,z1510,z4,z5,z6]),(0,[z0,z1,z2,z4,z350,z6]),(0,[z535,z1,z18,z4,z5,z6])],[(0,[z1,z2,z548,z93,z5,z6]),(0,[z0,z1,z2,z4,z1511,z6]),(0,[z0,z1512,z2,z4,z5,z6]),(0,[z65,z0,z72,z4,z31,z6]),(0,[z15,z0,z2,z4,z5,z236]),(0,[z0,z1,z484,z2,z7,z4]),(0,[z0,z1305,z2,z4,z5,z6])],[(0,[z0,z1,z2,z1513,z5,z6]),(0,[z1514,z0,z2,z4,z5,z6]),(0,[z1515,z1,z2,z4,z5,z6]),(0,[z1,z1516,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z1517,z6]),(0,[z15,z0,z289,z2,z4,z5]),(0,[z0,z1,z133,z7,z4,z6]),(0,[z0,z1,z170,z75,z31,z6]),(0,[z0,z1,z447,z25,z5,z26]),(0,[z313,z322,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z1518,z6]),(0,[z297,z563,z2,z4,z5,z6]),(0,[z0,z1,z188,z4,z29,z6]),(0,[z0,z1,z2,z4,z1519,z6]),(0,[z0,z2,z4,z285,z11,z6]),(0,[z0,z1,z2,z9,z350,z6]),(0,[z0,z1,z1520,z5,z26,z6])],[(0,[z0,z2,z4,z5,z6,z1521]),(0,[z88,z1,z2,z4,z96,z6]),(0,[z65,z42,z72,z4,z5,z6]),(0,[z0,z1,z2,z433,z4,z32]),(0,[z0,z1522,z2,z5,z26,z6])],[(0,[z0,z1,z4,z5,z1523,z6]),(0,[z0,z273,z2,z4,z132,z6]),(0,[z0,z1,z1450,z7,z4,z6])],[(0,[z1,z1109,z2,z4,z5,z6])],[(0,[z0,z1,z2,z1524,z5,z6]),(0,[z0,z1,z18,z4,z365,z22]),(0,[z0,z1,z4,z428,z22,z6]),(0,[z0,z1,z4,z31,z152,z6])],[(0,[z180,z48,z2,z4,z5,z6]),(0,[z35,z1250,z2,z4,z5,z6]),(0,[z0,z2,z4,z173,z11,z6]),(0,[z0,z1,z38,z4,z29,z6])],[(0,[z10,z316,z2,z4,z5,z6]),(0,[z0,z1,z38,z4,z19,z6]),(0,[z0,z1,z1525,z4,z5,z6]),(0,[z1,z2,z4,z5,z6,z1526]),(0,[z1,z4,z5,z152,z6,z286])],[(0,[z15,z0,z2,z4,z148,z6]),(0,[z99,z1,z2,z4,z103,z14]),(0,[z0,z1,z1527,z4,z5,z6]),(0,[z15,z0,z2,z1031,z5,z6]),(0,[z180,z2,z4,z5,z6,z344]),(0,[z561,z144,z2,z4,z5,z6]),(0,[z2,z4,z5,z6,z129,z286]),(0,[z0,z398,z2,z4,z31,z6]),(0,[z0,z1,z25,z2,z5,z887])],[(0,[z0,z347,z2,z4,z33,z6]),(0,[z0,z1,z353,z5,z22,z6]),(0,[z1,z2,z4,z270,z14,z6]),(0,[z0,z1425,z2,z4,z5,z6])],[(0,[z410,z28,z2,z4,z5,z6]),(0,[z15,z35,z2,z4,z5,z30]),(0,[z413,z1,z2,z4,z14,z6]),(0,[z0,z1,z45,z37,z19,z6]),(0,[z0,z4,z123,z22,z11,z6]),(0,[z0,z1,z1525,z9,z5,z6]),(0,[z0,z1,z2,z9,z5,z887]),(0,[z1,z116,z597,z4,z5,z6])],[(0,[z0,z1,z2,z5,z1528,z6]),(0,[z0,z1,z2,z353,z33,z6]),(0,[z0,z1,z4,z5,z1529,z6]),(0,[z1,z2,z4,z390,z14,z6]),(0,[z0,z1,z2,z244,z5,z6]),(0,[z0,z1,z2,z173,z26,z6]),(0,[z0,z2,z4,z349,z5,z11]),(0,[z0,z1,z460,z2,z6,z53]),(0,[z0,z1,z21,z39,z22,z6]),(0,[z0,z156,z2,z5,z26,z6])],[(0,[z40,z1,z374,z4,z5,z6]),(0,[z35,z952,z2,z4,z5,z6]),(0,[z1530,z1,z2,z4,z5,z6]),(0,[z0,z1,z183,z4,z124,z6]),(0,[z0,z1,z2,z4,z1531,z6])],[(0,[z0,z2,z4,z5,z1453,z6]),(0,[z0,z1,z2,z1532,z5,z6]),(0,[z0,z18,z4,z5,z11,z6])],[(0,[z0,z1,z1533,z2,z4,z6]),(0,[z0,z2,z7,z4,z527,z6]),(0,[z0,z72,z4,z5,z581,z6]),(0,[z63,z1,z2,z4,z29,z6]),(0,[z1,z136,z2,z439,z5,z6])],[(0,[z319,z1,z2,z4,z5,z6]),(0,[z0,z1,z8,z37,z19,z6]),(0,[z35,z1,z2,z4,z369,z6]),(0,[z65,z0,z4,z5,z310,z6]),(0,[z63,z1,z2,z4,z19,z6]),(0,[z0,z194,z2,z4,z270,z11]),(0,[z0,z1,z243,z2,z9,z5]),(0,[z1,z18,z4,z5,z304,z32]),(0,[z1,z18,z4,z5,z6,z304]),(0,[z0,z1,z2,z5,z6,z717])],[(0,[z0,z1,z2,z4,z29,z6]),(0,[z15,z138,z0,z2,z4,z6]),(0,[z15,z0,z2,z244,z5,z6]),(0,[z0,z1534,z2,z4,z19,z6]),(0,[z202,z1,z2,z7,z4,z6]),(0,[z1,z2,z5,z26,z1535,z6])],[(0,[z0,z1,z2,z4,z19,z6]),(0,[z0,z1,z212,z4,z31,z6]),(0,[z0,z1,z1536,z4,z5,z6]),(0,[z0,z1,z170,z182,z5,z6]),(0,[z0,z1,z183,z4,z123,z6])],[(0,[z98,z1,z2,z4,z284,z6]),(0,[z15,z0,z7,z4,z22,z6]),(0,[z110,z0,z1,z2,z6,z336]),(0,[z1,z322,z2,z276,z5,z6])],[(0,[z0,z1,z1537,z4,z5,z6]),(0,[z88,z202,z1,z2,z4,z6]),(0,[z0,z172,z361,z4,z5,z6]),(0,[z0,z2,z9,z5,z26,z11]),(0,[z0,z1,z2,z584,z587,z6]),(0,[z0,z1,z437,z4,z200,z6]),(0,[z296,z1,z4,z5,z531,z6])],[(0,[z0,z1,z2,z4,z1538,z6]),(0,[z15,z0,z20,z2,z4,z31]),(0,[z296,z2,z4,z5,z11,z6]),(0,[z0,z1539,z2,z4,z5,z6]),(0,[z0,z1,z170,z118,z5,z6]),(0,[z0,z1,z2,z9,z19,z6])],[(0,[z0,z1,z2,z4,z31,z115]),(0,[z0,z1,z2,z1540,z5,z6]),(0,[z15,z0,z2,z4,z29,z6]),(0,[z0,z1,z2,z7,z26,z6])]],
   [[(0,[z1541,z2,z4,z5,z11,z6]),(0,[z0,z85,z2,z4,z29,z6]),(0,[z0,z1,z1542,z4,z5,z6])],[(0,[z0,z1,z1543,z4,z5,z6]),(0,[z1,z2,z646,z4,z5,z14]),(0,[z0,z1,z2,z4,z1544,z6]),(0,[z0,z2,z26,z19,z11,z6]),(0,[z0,z2,z9,z7,z11,z6]),(0,[z0,z85,z2,z4,z19,z6]),(0,[z1008,z1,z2,z4,z29,z6])],[(0,[z0,z2,z211,z4,z19,z6]),(0,[z15,z0,z2,z9,z29,z6]),(0,[z535,z1,z2,z9,z5,z44])],[(0,[z0,z1,z418,z2,z4,z31]),(0,[z35,z1,z2,z4,z228,z6]),(0,[z0,z1,z18,z348,z5,z6]),(0,[z15,z0,z2,z9,z19,z6]),(0,[z0,z1,z405,z75,z5,z6]),(0,[z1,z2,z4,z19,z6,z1545]),(0,[z0,z1,z385,z4,z19,z6]),(0,[z296,z1,z2,z5,z26,z6])],[(0,[z0,z1,z762,z4,z5,z6]),(0,[z35,z1,z2,z4,z29,z30]),(0,[z99,z1,z4,z5,z22,z14]),(0,[z876,z2,z4,z5,z14,z6]),(0,[z0,z1,z18,z4,z123,z6]),(0,[z0,z1,z18,z5,z26,z6]),(0,[z0,z178,z4,z5,z22,z6])],[(0,[z35,z1,z2,z4,z19,z30]),(0,[z0,z1,z2,z1546,z5,z6]),(0,[z15,z0,z243,z2,z4,z19]),(0,[z308,z2,z4,z5,z11,z6]),(0,[z535,z2,z4,z5,z6,z129]),(0,[z0,z1,z220,z5,z26,z6]),(0,[z0,z1,z220,z4,z123,z6])],[(0,[z1,z2,z153,z5,z14,z6]),(0,[z35,z1,z2,z4,z103,z6]),(0,[z0,z2,z72,z348,z5,z6])],[(0,[z0,z347,z18,z4,z5,z6]),(0,[z35,z1,z4,z19,z22,z6]),(0,[z1547,z1,z2,z4,z5,z6]),(0,[z15,z0,z2,z4,z5,z532])],[(0,[z0,z1,z2,z4,z1548,z6]),(0,[z35,z1,z2,z9,z31,z6]),(0,[z0,z194,z18,z4,z5,z11]),(0,[z0,z1,z2,z4,z1549,z6]),(0,[z0,z1,z2,z1454,z5,z6]),(0,[z0,z1210,z2,z4,z5,z6])],[(0,[z0,z1,z18,z353,z5,z6]),(0,[z35,z1,z2,z4,z459,z6]),(0,[z35,z1,z2,z4,z390,z6]),(0,[z158,z2,z4,z5,z11,z6]),(0,[z82,z0,z2,z215,z5,z6])],[(0,[z42,z1,z2,z4,z5,z6]),(0,[z1,z2,z4,z323,z14,z6]),(0,[z0,z1,z2,z4,z1550,z6]),(0,[z308,z1,z2,z5,z26,z6]),(0,[z0,z1,z2,z949,z5,z6]),(0,[z1461,z1,z2,z4,z5,z6]),(0,[z0,z4,z5,z22,z6,z568]),(0,[z0,z1,z4,z5,z1551,z6])],[(0,[z0,z1,z2,z4,z1552,z6]),(0,[z0,z105,z2,z174,z5,z6]),(0,[z0,z1,z2,z4,z1553,z6])],[(0,[z504,z2,z4,z5,z46,z6]),(0,[z0,z1,z2,z1554,z5,z6]),(0,[z0,z1,z2,z384,z270,z6])],[(0,[z138,z0,z1,z18,z4,z6]),(0,[z1,z1555,z2,z4,z5,z6]),(0,[z1,z4,z19,z22,z14,z6]),(0,[z0,z2,z4,z19,z6,z568]),(0,[z0,z1,z356,z9,z5,z6])],[(0,[z0,z47,z2,z215,z5,z6]),(0,[z1556,z1,z2,z4,z5,z6]),(0,[z158,z1,z2,z5,z26,z6]),(0,[z308,z194,z2,z4,z5,z11]),(0,[z0,z1469,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z1557,z6])],[(0,[z58,z2,z8,z527,z5,z6]),(0,[z78,z1,z2,z4,z814,z6]),(0,[z1558,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z384,z31,z6]),(0,[z136,z2,z4,z5,z11,z6]),(0,[z1,z2,z4,z5,z1559,z6]),(0,[z1,z2,z5,z26,z6,z286])],[(0,[z0,z1,z514,z2,z9,z5]),(0,[z1,z2,z8,z5,z324,z6]),(0,[z35,z1,z437,z4,z5,z6]),(0,[z61,z2,z4,z5,z11,z6]),(0,[z0,z1,z356,z5,z210,z6])],[(0,[z106,z1,z130,z4,z31,z6]),(0,[z35,z2,z5,z26,z11,z6]),(0,[z0,z1,z17,z4,z365,z6]),(0,[z0,z1,z1560,z2,z4,z19]),(0,[z0,z1,z18,z7,z4,z32])],[(0,[z1216,z0,z1,z2,z4,z6]),(0,[z0,z1,z4,z450,z22,z6]),(0,[z0,z1,z2,z4,z1561,z6])],[(0,[z0,z1,z2,z1562,z4,z6]),(0,[z0,z1,z2,z4,z1563,z6]),(0,[z0,z2,z166,z5,z11,z6])],[(0,[z0,z1,z133,z4,z31,z6]),(0,[z1,z2,z4,z5,z6,z1545]),(0,[z0,z466,z4,z5,z22,z6]),(0,[z296,z1,z2,z260,z5,z6])],[(0,[z0,z1,z2,z153,z31,z6]),(0,[z0,z74,z55,z4,z462,z6]),(0,[z0,z1,z18,z260,z5,z6]),(0,[z61,z1,z2,z5,z26,z6])],[(0,[z0,z71,z2,z4,z5,z6]),(0,[z0,z1,z4,z488,z22,z6]),(0,[z0,z1,z4,z37,z272,z6])],[(0,[z0,z1,z2,z5,z1564,z6]),(0,[z91,z1,z2,z7,z4,z6]),(0,[z0,z1,z328,z5,z26,z6]),(0,[z1,z2,z9,z5,z6,z580])],[(0,[z0,z1,z2,z4,z1565,z6]),(0,[z0,z1,z569,z4,z19,z6]),(0,[z35,z1,z4,z5,z22,z6]),(0,[z0,z1,z361,z149,z5,z6]),(0,[z47,z2,z45,z5,z14,z6]),(0,[z0,z1,z2,z1566,z5,z6]),(0,[z0,z1,z2,z9,z5,z315])],[(0,[z0,z258,z2,z4,z19,z6]),(0,[z1,z2,z21,z39,z14,z6]),(0,[z563,z74,z2,z4,z5,z6]),(0,[z1,z136,z2,z4,z29,z6])],[(0,[z259,z0,z2,z4,z5,z6]),(0,[z0,z1,z2,z384,z402,z6]),(0,[z0,z1,z5,z210,z531,z6])],[(0,[z0,z1,z2,z4,z1567,z6]),(0,[z0,z2,z5,z307,z11,z6]),(0,[z0,z1,z18,z384,z5,z6]),(0,[z0,z2,z5,z210,z11,z6]),(0,[z0,z1,z647,z4,z5,z22]),(0,[z0,z1,z2,z4,z5,z979]),(0,[z0,z1,z2,z7,z237,z6]),(0,[z373,z1,z2,z7,z4,z6])],[(0,[z1568,z0,z2,z4,z5,z6]),(0,[z0,z4,z5,z22,z6,z128]),(0,[z0,z474,z2,z4,z5,z11])],[(0,[z0,z1,z2,z1569,z5,z6]),(0,[z0,z2,z9,z5,z11,z44]),(0,[z0,z2,z7,z26,z11,z6]),(0,[z259,z0,z2,z9,z5,z6]),(0,[z0,z1,z2,z1346,z5,z6])],[(0,[z1,z2,z4,z1570,z14,z6]),(0,[z0,z2,z4,z5,z6,z568]),(0,[z0,z1,z405,z4,z19,z6])],[(0,[z35,z1,z4,z37,z19,z6]),(0,[z388,z0,z2,z7,z4,z6]),(0,[z0,z2,z4,z19,z6,z128])]],
   [[(0,[z0,z1571,z2,z4,z5,z6]),(0,[z35,z1,z2,z4,z50,z6]),(0,[z0,z561,z4,z5,z22,z6]),(0,[z0,z957,z18,z4,z5,z6]),(0,[z0,z1,z18,z5,z237,z6]),(0,[z373,z209,z2,z4,z5,z6])],[(0,[z0,z1,z18,z153,z5,z6]),(0,[z635,z1,z2,z93,z5,z6]),(0,[z0,z1,z1572,z4,z5,z6]),(0,[z308,z1,z2,z384,z5,z6]),(0,[z0,z2,z4,z19,z6,z1573]),(0,[z0,z1,z405,z9,z19,z6])],[(0,[z0,z1,z37,z5,z596,z6])],[(0,[z0,z1,z2,z1574,z5,z6])],[(0,[z35,z1,z2,z4,z5,z107]),(0,[z57,z2,z4,z5,z14,z6]),(0,[z0,z2,z4,z5,z491,z11]),(0,[z0,z1,z4,z29,z22,z6]),(0,[z0,z1,z2,z614,z6,z27]),(0,[z0,z1476,z2,z4,z31,z6])],[(0,[z1,z1575,z2,z4,z5,z6]),(0,[z2,z4,z5,z11,z6,z286]),(0,[z1,z1576,z2,z4,z5,z6])],[(0,[z15,z1472,z0,z2,z4,z6]),(0,[z0,z1,z2,z155,z285,z6]),(0,[z0,z1,z2,z7,z4,z331])],[(0,[z2,z389,z4,z5,z11,z6]),(0,[z1577,z1,z2,z4,z5,z6])],[(0,[z65,z0,z825,z4,z5,z6]),(0,[z0,z105,z2,z560,z5,z6]),(0,[z0,z1,z2,z1578,z5,z6]),(0,[z1,z144,z2,z9,z5,z6]),(0,[z0,z1,z168,z433,z4,z6])],[(0,[z645,z1,z2,z4,z108,z6]),(0,[z1579,z1,z2,z4,z5,z6]),(0,[z15,z2,z4,z5,z6,z286]),(0,[z0,z1,z2,z9,z7,z6])],[(0,[z0,z2,z4,z135,z11,z6]),(0,[z0,z1,z2,z5,z307,z6]),(0,[z15,z0,z2,z113,z5,z6]),(0,[z158,z1,z133,z4,z5,z6]),(0,[z1,z2,z7,z4,z6,z159]),(0,[z0,z1,z2,z1580,z4,z6]),(0,[z0,z1,z1581,z4,z5,z6])],[(0,[z35,z1,z18,z4,z365,z6]),(0,[z35,z1,z2,z4,z428,z6]),(0,[z178,z2,z4,z5,z14,z6])],[(0,[z0,z2,z79,z4,z6,z128]),(0,[z0,z1,z4,z19,z152,z6]),(0,[z0,z57,z2,z4,z19,z6])],[(0,[z35,z1,z243,z2,z4,z5]),(0,[z1,z2,z75,z389,z5,z6]),(0,[z0,z1,z2,z4,z1582,z6])],[(0,[z40,z1,z139,z5,z26,z6]),(0,[z40,z1,z262,z4,z5,z6]),(0,[z15,z0,z2,z9,z7,z6]),(0,[z0,z1,z2,z177,z29,z6]),(0,[z0,z1,z2,z4,z1583,z6])],[(0,[z0,z1,z2,z135,z26,z6]),(0,[z1,z389,z4,z5,z22,z6]),(0,[z0,z1,z2,z177,z19,z6]),(0,[z0,z185,z4,z5,z6,z594])],[(0,[z0,z2,z4,z5,z6,z128]),(0,[z297,z0,z2,z4,z19,z6]),(0,[z0,z2,z433,z4,z11,z6]),(0,[z0,z2,z9,z5,z6,z575])],[(0,[z40,z1,z266,z4,z5,z6]),(0,[z1,z4,z29,z19,z14,z6]),(0,[z1,z25,z2,z5,z26,z14]),(0,[z1,z2,z1584,z4,z5,z6]),(0,[z0,z1,z2,z7,z4,z349]),(0,[z0,z1,z2,z26,z1570,z6])],[(0,[z1,z2,z7,z4,z31,z14]),(0,[z563,z1,z18,z4,z5,z6]),(0,[z0,z2,z4,z5,z6,z1573]),(0,[z0,z977,z18,z4,z5,z6])],[(0,[z410,z0,z1,z4,z19,z6]),(0,[z1,z2,z4,z477,z14,z6]),(0,[z1,z2,z244,z5,z14,z6]),(0,[z1,z18,z4,z5,z22,z14]),(0,[z0,z156,z597,z4,z5,z6])],[(0,[z313,z2,z4,z5,z14,z6]),(0,[z0,z105,z2,z427,z5,z6]),(0,[z0,z1372,z2,z4,z5,z6])],[(0,[z10,z441,z2,z4,z5,z6]),(0,[z0,z1,z2,z1585,z5,z6]),(0,[z99,z1,z2,z217,z5,z14]),(0,[z563,z2,z72,z4,z5,z6]),(0,[z0,z47,z45,z5,z22,z6]),(0,[z0,z1,z265,z4,z124,z6])],[(0,[z297,z10,z2,z4,z5,z6]),(0,[z535,z1,z2,z4,z295,z6]),(0,[z0,z1,z2,z584,z576,z6])],[(0,[z35,z1,z168,z4,z29,z6]),(0,[z0,z172,z2,z5,z26,z6]),(0,[z1586,z1,z2,z4,z5,z6]),(0,[z0,z1,z970,z5,z22,z6]),(0,[z202,z1,z4,z5,z22,z6]),(0,[z0,z1,z1124,z4,z5,z6]),(0,[z0,z2,z4,z5,z6,z1587]),(0,[z1,z2,z4,z31,z6,z286])],[(0,[z0,z1,z1588,z4,z5,z6]),(0,[z0,z1,z2,z1589,z5,z6]),(0,[z0,z2,z1590,z4,z5,z6]),(0,[z1,z519,z4,z5,z14,z6]),(0,[z1,z2,z4,z272,z14,z6]),(0,[z15,z0,z2,z5,z26,z111])],[(0,[z0,z1,z2,z4,z1591,z6]),(0,[z58,z1,z2,z5,z221,z6]),(0,[z78,z1,z2,z108,z26,z6]),(0,[z0,z1,z2,z5,z1592,z6]),(0,[z35,z2,z4,z31,z11,z6]),(0,[z1,z18,z9,z5,z14,z6]),(0,[z15,z2,z197,z4,z5,z6]),(0,[z1,z2,z197,z4,z29,z6]),(0,[z0,z1,z1593,z4,z5,z6]),(0,[z15,z0,z4,z123,z22,z6]),(0,[z0,z2,z4,z350,z6,z575])],[(0,[z0,z1,z2,z1594,z5,z6]),(0,[z1,z2,z4,z488,z14,z6]),(0,[z0,z74,z16,z4,z5,z6]),(0,[z82,z0,z2,z45,z5,z6]),(0,[z0,z1,z597,z4,z390,z6]),(0,[z0,z1,z56,z2,z779,z4])],[(0,[z0,z512,z2,z4,z5,z11]),(0,[z0,z1,z2,z1595,z29,z6]),(0,[z0,z1,z18,z4,z31,z32])],[(0,[z0,z1,z2,z4,z1596,z6]),(0,[z35,z1,z2,z4,z488,z6]),(0,[z1,z2,z4,z5,z6,z1597]),(0,[z0,z2,z4,z5,z841,z111]),(0,[z0,z1,z4,z29,z455,z6])],[(0,[z0,z1,z4,z5,z152,z6]),(0,[z0,z1,z2,z1184,z4,z6]),(0,[z0,z1,z437,z4,z833,z6]),(0,[z0,z1,z447,z4,z31,z6])],[(0,[z35,z1,z2,z31,z26,z6]),(0,[z99,z1,z361,z4,z5,z14])],[(0,[z0,z1,z2,z1598,z4,z6]),(0,[z0,z84,z2,z4,z31,z6]),(0,[z0,z47,z2,z45,z5,z6]),(0,[z0,z1,z36,z5,z256,z6]),(0,[z0,z1,z2,z4,z5,z862]),(0,[z1,z2,z4,z5,z6,z1599])]],
   [[(0,[z1,z2,z4,z284,z814,z6]),(0,[z0,z1,z4,z430,z19,z6])],[(0,[z1135,z1,z2,z4,z5,z6]),(0,[z0,z209,z2,z4,z29,z6]),(0,[z91,z1,z2,z4,z31,z6])],[(0,[z0,z1,z2,z4,z1600,z6]),(0,[z0,z1601,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z1602,z6]),(0,[z1,z2,z8,z1190,z5,z6]),(0,[z0,z1,z4,z5,z1603,z6]),(0,[z0,z1,z7,z4,z412,z6]),(0,[z15,z0,z4,z5,z152,z6]),(0,[z0,z314,z2,z5,z26,z6]),(0,[z0,z209,z2,z4,z19,z6]),(0,[z1,z2,z4,z1084,z29,z6])],[(0,[z0,z2,z4,z141,z11,z6]),(0,[z0,z1,z169,z4,z430,z6]),(0,[z0,z333,z2,z4,z200,z6]),(0,[z0,z1,z260,z5,z531,z6])],[(0,[z0,z2,z260,z5,z11,z6]),(0,[z1,z1604,z2,z4,z5,z6])],[(0,[z105,z2,z23,z5,z14,z6]),(0,[z0,z1,z539,z4,z19,z6]),(0,[z373,z1,z2,z4,z31,z6])],[(0,[z0,z2,z9,z527,z5,z6]),(0,[z0,z1,z4,z5,z22,z280]),(0,[z0,z1,z1605,z4,z5,z6]),(0,[z0,z17,z4,z19,z11,z6]),(0,[z0,z1,z2,z4,z1606,z6]),(0,[z0,z1,z4,z50,z365,z6])],[(0,[z2,z9,z5,z14,z11,z6]),(0,[z0,z1,z433,z4,z19,z6])],[(0,[z48,z2,z4,z5,z6,z473]),(0,[z0,z1,z2,z4,z1607,z6]),(0,[z106,z1,z4,z5,z528,z6]),(0,[z0,z1608,z2,z4,z5,z6]),(0,[z1,z2,z4,z369,z14,z6]),(0,[z15,z0,z2,z647,z4,z5]),(0,[z0,z1,z2,z141,z26,z6])],[(0,[z48,z2,z699,z4,z5,z6]),(0,[z388,z0,z2,z4,z31,z6])],[(0,[z112,z2,z164,z4,z5,z6]),(0,[z0,z1,z446,z18,z4,z5]),(0,[z0,z496,z2,z4,z132,z6]),(0,[z0,z194,z1,z18,z9,z5]),(0,[z110,z0,z209,z2,z6,z27])],[(0,[z35,z1,z2,z4,z5,z181]),(0,[z0,z84,z18,z4,z5,z6]),(0,[z1,z2,z1609,z4,z5,z6]),(0,[z0,z597,z4,z5,z11,z6]),(0,[z0,z1,z7,z4,z31,z22])],[(0,[z35,z388,z2,z4,z5,z30]),(0,[z0,z1,z2,z406,z488,z6]),(0,[z99,z1,z2,z4,z5,z984]),(0,[z1512,z2,z4,z5,z14,z6]),(0,[z0,z1,z38,z4,z5,z6]),(0,[z1,z2,z4,z5,z6,z1610]),(0,[z0,z1,z356,z7,z4,z6])],[(0,[z0,z1,z18,z4,z141,z6]),(0,[z91,z1,z18,z4,z5,z6]),(0,[z0,z1,z2,z9,z5,z614])],[(0,[z74,z55,z4,z5,z14,z6]),(0,[z0,z1,z4,z29,z1107,z6]),(0,[z839,z1,z4,z5,z22,z6])],[(0,[z0,z1,z2,z1611,z5,z6]),(0,[z0,z1,z2,z4,z1612,z6]),(0,[z279,z1,z2,z4,z108,z6]),(0,[z35,z194,z1,z2,z9,z5]),(0,[z398,z2,z4,z5,z14,z6]),(0,[z0,z1,z38,z9,z5,z6]),(0,[z1,z144,z2,z37,z5,z6]),(0,[z0,z1613,z2,z4,z5,z6]),(0,[z0,z1,z18,z166,z5,z32])],[(0,[z15,z88,z2,z4,z284,z6]),(0,[z35,z1,z2,z183,z4,z6]),(0,[z0,z314,z2,z4,z339,z6]),(0,[z0,z1,z190,z5,z26,z6])],[(0,[z0,z1,z183,z4,z37,z6]),(0,[z373,z1,z18,z4,z5,z6]),(0,[z0,z1,z18,z439,z5,z6])],[(0,[z35,z1,z361,z4,z5,z6]),(0,[z0,z1,z183,z4,z531,z6])],[(0,[z0,z1,z2,z1614,z5,z6]),(0,[z1,z2,z4,z5,z1615,z6]),(0,[z15,z0,z18,z2,z4,z31]),(0,[z0,z2,z183,z4,z11,z6]),(0,[z0,z1,z2,z4,z1433,z6])],[(0,[z63,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z1616,z6]),(0,[z52,z1,z2,z131,z5,z6]),(1,[z1,z2,z4,z5,z984]),(0,[z15,z0,z133,z4,z5,z111])],[(0,[z0,z1,z2,z1617,z4,z6]),(0,[z0,z1534,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z6]),(0,[z0,z1618,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z1619,z6]),(0,[z35,z333,z2,z4,z5,z6]),(0,[z0,z1,z2,z1620,z4,z6]),(0,[z0,z1,z18,z4,z5,z420]),(0,[z15,z0,z1,z2,z4,z450])],[(0,[z682,z0,z1,z2,z9,z5]),(0,[z35,z1,z2,z838,z5,z6]),(0,[z63,z1,z2,z9,z5,z6]),(0,[z1,z2,z4,z29,z6,z159]),(0,[z1621,z1,z2,z4,z5,z6]),(0,[z0,z466,z2,z4,z285,z6])],[(0,[z0,z1,z212,z79,z4,z6]),(0,[z1622,z0,z2,z4,z5,z6])],[(0,[z0,z1,z2,z9,z5,z6]),(0,[z1,z2,z1190,z93,z5,z6]),(0,[z0,z1,z2,z4,z207,z6])],[(1,[z1320,z2,z4,z5,z6])],[(0,[z0,z1,z2,z1623,z5,z6]),(0,[z15,z0,z573,z2,z4,z5]),(0,[z0,z1,z2,z1624,z4,z6]),(0,[z0,z1625,z2,z4,z5,z6]),(0,[z35,z1,z2,z4,z285,z6]),(0,[z110,z1,z2,z14,z6,z27]),(0,[z110,z0,z1,z2,z547,z6])],[(0,[z28,z0,z2,z348,z5,z6]),(0,[z0,z1,z1626,z4,z5,z6]),(0,[z0,z1,z2,z4,z31,z525]),(0,[z0,z1,z2,z1627,z5,z6]),(0,[z388,z0,z4,z5,z22,z6]),(0,[z0,z85,z2,z4,z5,z6]),(0,[z259,z0,z2,z7,z4,z6])],[(0,[z0,z1,z2,z4,z773,z6]),(0,[z35,z1361,z2,z4,z5,z6]),(0,[z0,z1,z1628,z4,z5,z6]),(0,[z0,z1,z1525,z4,z31,z6])],[(0,[z0,z74,z558,z4,z5,z6]),(0,[z15,z0,z2,z9,z5,z6]),(0,[z15,z0,z2,z4,z207,z6]),(0,[z0,z2,z4,z428,z11,z6]),(0,[z0,z1,z949,z37,z5,z6]),(0,[z0,z1,z25,z5,z26,z22])],[(0,[z35,z1,z2,z4,z492,z6]),(0,[z0,z1,z384,z5,z22,z6]),(0,[z0,z1,z5,z26,z22,z6]),(0,[z0,z85,z2,z9,z5,z6])]],
   [[(0,[z35,z1,z2,z4,z5,z30]),(0,[z0,z1,z2,z4,z1629,z6]),(0,[z0,z1,z4,z365,z22,z6]),(0,[z1,z2,z4,z428,z6,z304])],[(0,[z63,z105,z2,z4,z5,z6]),(0,[z15,z0,z18,z4,z31,z5]),(0,[z15,z0,z2,z5,z210,z6]),(0,[z291,z2,z4,z5,z11,z6])],[(0,[z0,z2,z353,z5,z11,z6]),(0,[z40,z1,z4,z5,z668,z6]),(0,[z0,z1,z2,z1630,z5,z6]),(0,[z0,z1,z1631,z4,z5,z6]),(0,[z0,z1,z2,z5,z1632,z6])],[(0,[z35,z1,z2,z9,z5,z30]),(0,[z15,z296,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z450,z32]),(0,[z0,z1,z2,z428,z26,z6])],[(0,[z0,z1,z2,z4,z1633,z6]),(0,[z163,z0,z2,z4,z230,z6]),(0,[z15,z0,z5,z26,z22,z6]),(0,[z0,z2,z21,z39,z11,z6]),(0,[z0,z156,z2,z4,z19,z6]),(0,[z0,z1,z4,z123,z450,z6]),(0,[z373,z1,z328,z4,z5,z6])],[(0,[z0,z1,z18,z4,z148,z6]),(0,[z15,z0,z4,z5,z218,z6]),(0,[z0,z1,z2,z29,z1356,z6]),(0,[z0,z117,z2,z439,z5,z6])],[(0,[z0,z1,z2,z1634,z5,z6]),(0,[z0,z4,z527,z5,z22,z6]),(0,[z0,z1,z2,z4,z1635,z6]),(0,[z0,z356,z4,z5,z11,z6]),(0,[z0,z1,z460,z37,z19,z6])],[(0,[z0,z1,z519,z4,z1334,z6]),(0,[z1,z144,z2,z7,z4,z6]),(0,[z1,z1636,z2,z4,z19,z6]),(0,[z0,z1,z2,z4,z1637,z6])],[(0,[z0,z1,z4,z5,z1638,z6]),(0,[z1,z2,z4,z295,z14,z6]),(0,[z0,z1,z2,z114,z4,z6]),(0,[z0,z1,z186,z4,z29,z6]),(0,[z0,z1,z18,z4,z5,z596]),(0,[z0,z1,z2,z166,z350,z6]),(0,[z0,z1,z2,z661,z4,z31])],[(0,[z0,z74,z665,z4,z5,z6]),(0,[z0,z1,z1639,z4,z5,z6]),(0,[z0,z1,z4,z5,z1640,z6]),(0,[z874,z1,z4,z5,z22,z6]),(0,[z0,z178,z2,z4,z31,z77])],[(0,[z0,z1,z1641,z4,z5,z6]),(0,[z314,z2,z4,z5,z14,z6]),(0,[z15,z761,z2,z4,z5,z6])],[(0,[z1,z2,z4,z5,z14,z161]),(0,[z0,z1072,z2,z4,z5,z6])],[],[(0,[z0,z1,z18,z244,z5,z6]),(0,[z0,z64,z2,z4,z403,z6]),(0,[z535,z1,z437,z4,z5,z6])],[(0,[z0,z1,z1402,z2,z4,z5]),(0,[z0,z1,z4,z37,z455,z6]),(0,[z110,z0,z1,z18,z6,z27])],[(0,[z0,z1,z2,z807,z4,z6]),(0,[z1,z291,z2,z4,z29,z6]),(1,[z0,z1,z18,z9,z31])],[(0,[z0,z59,z2,z4,z870,z6]),(0,[z741,z0,z1,z2,z4,z6]),(0,[z1,z2,z4,z5,z1535,z6])],[(0,[z296,z1,z2,z4,z29,z6]),(0,[z319,z1,z18,z4,z5,z6]),(0,[z1,z4,z5,z22,z6,z286])],[(0,[z0,z212,z4,z5,z6,z128]),(0,[z1,z2,z4,z492,z14,z6]),(0,[z0,z1,z18,z4,z29,z6]),(0,[z296,z1,z2,z4,z19,z6]),(0,[z0,z178,z4,z5,z531,z6])],[(0,[z180,z316,z2,z4,z5,z6]),(0,[z35,z4,z5,z22,z11,z6]),(0,[z35,z1,z2,z4,z327,z6]),(0,[z1642,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z1643,z6]),(0,[z1644,z0,z2,z4,z5,z6]),(1,[z0,z1,z2,z5,z887])],[(0,[z0,z1645,z2,z4,z5,z6]),(0,[z0,z1,z2,z5,z26,z151]),(0,[z0,z1,z1646,z4,z5,z6]),(0,[z0,z1,z220,z4,z19,z6]),(0,[z1,z2,z4,z19,z6,z286]),(0,[z0,z1,z2,z183,z26,z6])],[(0,[z0,z1,z2,z4,z1647,z6])],[(0,[z35,z2,z4,z19,z11,z6]),(0,[z0,z74,z825,z4,z5,z6]),(0,[z0,z1,z18,z9,z19,z6]),(0,[z0,z1,z356,z4,z31,z6])],[(0,[z1440,z2,z4,z5,z14,z6]),(0,[z15,z0,z18,z4,z29,z6]),(0,[z0,z1,z4,z327,z22,z6])],[(0,[z0,z1,z2,z4,z1648,z6]),(0,[z1,z2,z1649,z4,z5,z6]),(0,[z99,z1,z2,z5,z26,z14]),(0,[z308,z1,z2,z4,z29,z6]),(0,[z0,z1,z2,z9,z5,z450]),(0,[z1,z136,z2,z9,z5,z6]),(0,[z0,z178,z2,z5,z26,z6])],[(0,[z0,z1,z2,z1650,z4,z5]),(0,[z308,z1,z2,z4,z19,z6]),(0,[z178,z2,z4,z5,z6,z580])],[(0,[z0,z71,z2,z4,z33,z6]),(0,[z0,z1,z2,z4,z1570,z6]),(0,[z1,z2,z4,z207,z14,z6]),(0,[z0,z1,z18,z4,z5,z451])],[(0,[z0,z1,z261,z75,z5,z6]),(0,[z0,z1,z2,z166,z19,z6]),(0,[z259,z499,z2,z4,z5,z6])],[(0,[z705,z1,z2,z93,z5,z6]),(0,[z158,z1,z2,z4,z29,z6])],[(0,[z0,z1651,z2,z4,z5,z6]),(0,[z78,z202,z1,z2,z4,z6]),(0,[z158,z1,z2,z4,z19,z6])],[(0,[z35,z1,z170,z75,z5,z6]),(0,[z0,z1,z406,z5,z412,z6]),(0,[z1,z2,z276,z5,z14,z6])],[(0,[z0,z1,z2,z4,z888,z6]),(0,[z0,z1,z2,z428,z237,z6]),(0,[z264,z1,z2,z5,z80,z6])]],
   [[(0,[z35,z1,z20,z2,z9,z5]),(0,[z0,z2,z5,z246,z6,z128]),(0,[z0,z1,z38,z177,z5,z6]),(0,[z0,z1,z343,z37,z5,z6]),(0,[z1,z18,z4,z5,z6,z580]),(0,[z1,z2,z4,z31,z580,z77])],[(0,[z0,z2,z4,z450,z11,z6]),(0,[z0,z1,z168,z4,z124,z6]),(1,[z0,z1,z433,z4,z22])],[(0,[z1,z2,z155,z5,z14,z6]),(0,[z42,z1,z18,z4,z5,z6])],[(0,[z0,z519,z4,z5,z11,z6]),(0,[z0,z1,z1652,z4,z5,z6]),(0,[z0,z1,z405,z118,z5,z6])],[(0,[z0,z1653,z2,z4,z5,z6]),(0,[z0,z1,z2,z1654,z4,z6]),(0,[z61,z1,z2,z4,z19,z6])],[(0,[z1,z2,z4,z5,z6,z286]),(0,[z0,z2,z4,z488,z11,z6]),(0,[z1655,z1,z2,z4,z5,z6]),(0,[z0,z1,z328,z4,z29,z6])],[(0,[z35,z398,z2,z4,z5,z6]),(0,[z35,z1,z4,z5,z531,z6]),(0,[z0,z1,z2,z4,z1479,z6]),(0,[z1,z20,z4,z5,z22,z14]),(0,[z0,z1,z4,z37,z450,z6]),(0,[z0,z1,z2,z450,z26,z6]),(0,[z0,z1,z328,z4,z19,z6]),(0,[z0,z117,z2,z4,z29,z6]),(0,[z259,z0,z2,z4,z31,z6])],[(0,[z35,z2,z4,z5,z11,z6]),(0,[z35,z1,z2,z4,z124,z6]),(0,[z0,z57,z2,z4,z5,z6])],[(0,[z0,z1,z361,z217,z5,z6]),(0,[z0,z1,z2,z4,z1656,z6]),(0,[z60,z1,z18,z4,z5,z6]),(0,[z0,z466,z2,z5,z26,z6])],[(0,[z0,z1,z2,z7,z353,z6]),(0,[z0,z1347,z2,z4,z5,z6]),(0,[z15,z91,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z1657,z6]),(0,[z0,z1,z1658,z2,z19,z6]),(0,[z1659,z1,z2,z4,z19,z6])],[(0,[z0,z1,z2,z488,z26,z6]),(0,[z0,z1,z2,z177,z5,z6]),(0,[z0,z1,z597,z4,z1355,z6])],[(0,[z35,z1,z2,z348,z5,z6]),(0,[z563,z1,z2,z4,z173,z6]),(0,[z0,z1,z2,z4,z1660,z6])],[(0,[z0,z1,z2,z1661,z5,z6]),(0,[z35,z1,z2,z5,z26,z6]),(0,[z35,z1,z2,z4,z123,z6]),(0,[z15,z0,z4,z31,z22,z6]),(0,[z0,z1,z2,z9,z29,z44])],[(0,[z35,z1,z2,z4,z455,z6]),(0,[z0,z1,z2,z4,z1662,z6])],[(0,[z0,z71,z18,z4,z5,z6]),(0,[z0,z1,z38,z7,z4,z6]),(0,[z0,z18,z4,z5,z6,z568]),(0,[z0,z1,z118,z5,z6,z134])],[(0,[z35,z347,z2,z4,z5,z6]),(0,[z15,z35,z2,z4,z19,z6]),(0,[z35,z1,z212,z4,z5,z6]),(0,[z0,z1,z2,z79,z246,z6]),(0,[z0,z1,z18,z4,z5,z491]),(0,[z0,z1,z2,z4,z1663,z6])],[(0,[z0,z1,z2,z1664,z5,z6]),(0,[z58,z1,z2,z8,z19,z6]),(0,[z35,z194,z2,z4,z5,z11]),(0,[z0,z1,z2,z4,z1665,z6]),(0,[z1666,z1,z2,z4,z5,z6]),(0,[z15,z0,z2,z4,z29,z11]),(0,[z917,z1,z4,z5,z22,z6]),(0,[z1228,z1,z2,z4,z5,z6])],[(0,[z1,z144,z2,z4,z31,z6]),(0,[z0,z1,z460,z2,z6,z27])],[(0,[z1,z2,z5,z26,z6,z159]),(0,[z0,z1,z4,z29,z531,z6])],[(0,[z0,z1,z2,z5,z1667,z6]),(0,[z88,z1,z2,z4,z435,z6]),(0,[z0,z2,z4,z29,z11,z6]),(0,[z0,z1,z4,z19,z463,z6]),(0,[z1668,z1,z2,z4,z5,z6]),(0,[z0,z1,z18,z4,z5,z979])],[(0,[z538,z112,z2,z4,z5,z6]),(0,[z0,z561,z2,z5,z26,z6]),(0,[z0,z1,z170,z4,z365,z6])],[(0,[z1,z2,z197,z4,z5,z6]),(0,[z1,z2,z130,z353,z5,z6]),(0,[z1,z2,z4,z29,z6,z304]),(0,[z0,z1,z2,z671,z430,z6]),(0,[z296,z2,z4,z5,z6,z568])],[(0,[z1669,z0,z2,z4,z5,z6]),(0,[z1,z2,z9,z389,z5,z6]),(0,[z63,z1,z2,z7,z4,z6]),(0,[z0,z314,z2,z75,z5,z6]),(0,[z0,z1,z261,z4,z19,z6])],[(0,[z0,z1,z2,z1670,z4,z6]),(0,[z0,z1,z2,z1671,z5,z6]),(0,[z1364,z2,z4,z5,z11,z6]),(0,[z0,z1,z2,z1595,z5,z6])],[(0,[z0,z1,z2,z7,z4,z6]),(0,[z0,z1,z2,z1672,z5,z6]),(0,[z35,z1,z18,z4,z50,z6]),(0,[z1,z2,z197,z9,z5,z6]),(0,[z0,z2,z4,z5,z6,z1673]),(0,[z0,z1,z2,z29,z26,z6])],[(0,[z2,z4,z527,z5,z14,z6]),(0,[z35,z1,z170,z4,z19,z6]),(0,[z0,z84,z2,z149,z5,z6]),(0,[z0,z1,z4,z1107,z19,z6]),(0,[z0,z18,z4,z5,z6,z575]),(0,[z499,z1,z4,z5,z22,z6]),(0,[z259,z0,z4,z5,z22,z6])],[(0,[z35,z1,z2,z4,z450,z19]),(0,[z65,z563,z72,z4,z5,z6]),(0,[z0,z1,z2,z1674,z4,z6]),(0,[z1675,z0,z2,z4,z5,z6]),(0,[z259,z0,z2,z166,z5,z6])],[(0,[z0,z1,z2,z1676,z4,z6]),(0,[z15,z0,z2,z4,z295,z6])],[(0,[z40,z1,z139,z4,z29,z6]),(0,[z0,z1,z4,z5,z1677,z6]),(0,[z1678,z0,z1,z2,z4,z6]),(0,[z0,z1,z433,z4,z123,z22])],[(0,[z35,z1,z2,z260,z5,z6]),(0,[z0,z209,z2,z4,z5,z6]),(0,[z15,z0,z2,z7,z4,z6]),(0,[z0,z1,z18,z113,z5,z6]),(0,[z0,z1,z552,z4,z19,z6]),(0,[z0,z2,z4,z31,z6,z129])],[(0,[z0,z401,z72,z4,z5,z6]),(0,[z0,z85,z2,z7,z4,z6]),(0,[z798,z1,z2,z5,z26,z6])],[(0,[z1679,z0,z1,z2,z4,z6]),(0,[z78,z1,z2,z4,z445,z6]),(0,[z0,z1,z212,z406,z5,z6]),(0,[z0,z2,z4,z143,z870,z6])]],
   [[(0,[z0,z1,z2,z4,z1680,z6]),(0,[z78,z1,z2,z4,z108,z6]),(0,[z0,z18,z4,z5,z575,z32]),(0,[z91,z1,z2,z155,z5,z6]),(0,[z0,z209,z2,z9,z5,z6])],[(0,[z0,z1,z18,z9,z7,z6])],[(0,[z0,z1,z1681,z4,z5,z6]),(0,[z35,z1,z2,z7,z4,z30]),(0,[z0,z1,z4,z5,z1682,z6])],[(0,[z35,z1,z2,z384,z5,z6]),(0,[z0,z1,z4,z5,z1683,z6]),(0,[z0,z1467,z1,z2,z4,z6])],[(0,[z1,z144,z4,z5,z22,z6]),(0,[z0,z1684,z2,z4,z5,z6])],[(0,[z0,z172,z2,z4,z29,z6]),(0,[z0,z1,z2,z4,z1685,z6]),(0,[z0,z1,z4,z402,z22,z6]),(0,[z0,z1,z484,z2,z5,z26])],[(0,[z0,z172,z2,z4,z19,z6]),(0,[z15,z0,z2,z4,z173,z6]),(0,[z15,z0,z2,z4,z29,z111]),(0,[z202,z2,z4,z5,z11,z6]),(0,[z0,z1,z56,z2,z7,z4])],[(0,[z0,z1686,z2,z4,z5,z6]),(0,[z85,z2,z4,z5,z14,z6]),(0,[z0,z1,z2,z1687,z5,z6])],[(0,[z35,z1,z133,z4,z5,z6]),(0,[z35,z1,z2,z5,z237,z6]),(0,[z2,z4,z5,z11,z6,z159]),(0,[z1,z1688,z2,z4,z29,z6]),(0,[z0,z1,z56,z18,z9,z5]),(0,[z0,z1,z4,z1281,z22,z6])],[(0,[z35,z1,z2,z153,z5,z6]),(0,[z1689,z1,z2,z4,z5,z6]),(0,[z0,z1,z1690,z4,z5,z6]),(0,[z0,z475,z2,z5,z192,z6]),(0,[z0,z1,z2,z26,z272,z6]),(0,[z0,z1,z289,z2,z5,z26])],[(0,[z0,z1,z5,z26,z412,z6]),(0,[z563,z1,z2,z4,z228,z6]),(0,[z0,z2,z4,z5,z6,z1691]),(0,[z0,z1,z4,z29,z19,z6]),(0,[z0,z1,z31,z26,z22,z6])],[(0,[z0,z1,z2,z1692,z4,z6]),(0,[z0,z47,z2,z45,z31,z6]),(0,[z15,z0,z56,z2,z7,z4]),(0,[z202,z1,z2,z5,z26,z6])],[(0,[z15,z2,z4,z5,z6,z159]),(0,[z158,z1,z2,z5,z307,z6]),(0,[z0,z9,z5,z22,z11,z6]),(0,[z1,z18,z1257,z4,z5,z6]),(0,[z499,z1,z2,z4,z428,z6])],[(0,[z0,z624,z2,z4,z5,z11])],[(0,[z0,z1,z17,z183,z4,z6])],[(0,[z0,z1,z1693,z4,z5,z6]),(0,[z35,z1,z2,z4,z135,z6]),(0,[z91,z1,z2,z4,z327,z6]),(0,[z0,z1,z1694,z4,z5,z6])],[(0,[z0,z1,z2,z4,z1695,z6]),(0,[z0,z64,z2,z4,z230,z6]),(0,[z0,z1,z2,z1696,z5,z6]),(0,[z0,z1,z1363,z4,z218,z6])],[(0,[z0,z1,z2,z21,z471,z6]),(0,[z0,z314,z2,z4,z19,z6])],[(0,[z0,z1,z624,z4,z5,z22]),(0,[z0,z74,z185,z4,z5,z6]),(0,[z0,z1,z519,z5,z26,z6]),(0,[z0,z1,z36,z483,z5,z6]),(0,[z572,z1,z266,z4,z5,z6]),(0,[z0,z2,z5,z210,z6,z568])],[(0,[z0,z1,z2,z4,z1697,z6]),(0,[z65,z72,z4,z5,z14,z6]),(0,[z535,z333,z2,z4,z5,z6])],[(0,[z0,z1,z2,z29,z237,z6])],[(0,[z0,z1,z38,z4,z270,z6]),(0,[z0,z1,z36,z647,z5,z6]),(0,[z0,z2,z166,z5,z6,z575]),(0,[z0,z1,z1520,z4,z5,z6])],[(0,[z682,z28,z2,z4,z5,z6]),(0,[z0,z1,z1005,z2,z5,z6]),(0,[z0,z1,z18,z4,z445,z5]),(0,[z0,z1,z617,z18,z4,z5]),(0,[z0,z1,z2,z5,z1698,z6]),(0,[z0,z194,z519,z4,z5,z11]),(0,[z0,z1,z2,z341,z29,z6]),(0,[z0,z1,z2,z4,z884,z6]),(0,[z0,z1522,z2,z4,z5,z6])],[(0,[z35,z1,z2,z4,z5,z517]),(0,[z0,z1,z2,z4,z1342,z6]),(0,[z0,z1,z2,z341,z19,z6]),(0,[z0,z1,z2,z7,z4,z450]),(0,[z1,z136,z2,z7,z4,z6]),(0,[z0,z398,z597,z4,z5,z6])],[(0,[z1699,z0,z2,z4,z5,z6]),(0,[z0,z1,z1700,z4,z5,z6]),(0,[z0,z1,z212,z4,z488,z6]),(0,[z1,z2,z4,z5,z6,z1701]),(0,[z0,z1,z2,z1702,z5,z6]),(0,[z0,z1,z38,z4,z31,z6]),(0,[z0,z1,z2,z4,z31,z677]),(0,[z0,z1218,z2,z4,z29,z6])],[(0,[z1135,z1,z18,z4,z5,z6])],[(0,[z0,z1,z1703,z4,z5,z6]),(0,[z1,z2,z4,z31,z6,z159]),(0,[z0,z313,z2,z4,z29,z6])],[(0,[z1,z130,z4,z5,z381,z6]),(0,[z15,z58,z2,z8,z5,z6]),(0,[z0,z55,z4,z5,z6,z594]),(0,[z15,z0,z2,z4,z369,z6]),(0,[z1704,z0,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z1705,z6]),(0,[z15,z499,z2,z4,z5,z6]),(0,[z0,z1,z2,z307,z19,z6]),(0,[z0,z1,z2,z210,z19,z6])],[(0,[z0,z1,z2,z4,z1706,z6]),(0,[z0,z1,z2,z9,z33,z6]),(1,[z15,z35,z2,z9,z5]),(0,[z0,z1,z597,z5,z26,z6])],[(0,[z71,z2,z130,z4,z5,z6]),(0,[z1,z2,z4,z5,z6,z1707]),(0,[z0,z1,z18,z4,z1606,z6]),(0,[z645,z1,z2,z570,z4,z6])],[(0,[z52,z1,z2,z93,z19,z6]),(0,[z99,z84,z2,z4,z5,z14]),(0,[z0,z156,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z270,z6]),(0,[z0,z2,z4,z5,z11,z841]),(0,[z0,z1,z190,z4,z19,z6])]],
   [[(0,[z0,z1,z2,z1708,z5,z6]),(0,[z10,z2,z4,z5,z201,z6]),(0,[z0,z1,z2,z149,z29,z6]),(0,[z0,z1,z2,z4,z733,z6]),(0,[z63,z1,z2,z4,z31,z6]),(0,[z1709,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z1606,z26,z6])],[(0,[z0,z1,z2,z1710,z4,z6]),(0,[z0,z1,z4,z33,z22,z6]),(0,[z0,z1,z2,z149,z19,z6]),(0,[z1,z144,z2,z4,z272,z6]),(0,[z0,z1,z460,z37,z5,z6]),(0,[z0,z1,z9,z123,z22,z6]),(0,[z0,z836,z2,z5,z26,z6])],[(0,[z0,z1,z2,z4,z31,z6]),(0,[z0,z1,z2,z4,z1711,z6]),(0,[z1,z2,z4,z1237,z14,z6]),(0,[z1,z328,z4,z5,z14,z6]),(0,[z0,z1,z2,z9,z270,z6]),(0,[z0,z1,z2,z492,z26,z6]),(0,[z1,z2,z4,z19,z1712,z6]),(0,[z1,z1636,z2,z4,z5,z6])],[(0,[z0,z1,z38,z4,z402,z6]),(0,[z0,z194,z1,z18,z4,z31])],[(0,[z0,z1,z2,z4,z1713,z6]),(0,[z0,z1,z2,z4,z1714,z6]),(0,[z0,z1,z18,z4,z5,z677])],[(0,[z1,z119,z130,z4,z5,z6]),(0,[z15,z0,z2,z4,z228,z6]),(0,[z0,z1,z4,z462,z22,z6]),(0,[z0,z1,z2,z155,z29,z6])],[(0,[z0,z1,z2,z1715,z4,z6]),(0,[z15,z922,z2,z4,z5,z6]),(0,[z0,z1,z2,z155,z19,z6])],[(0,[z0,z1,z1716,z4,z5,z6]),(0,[z15,z0,z2,z4,z31,z6]),(0,[z110,z0,z1,z2,z642,z6])],[(0,[z15,z0,z2,z4,z103,z6]),(0,[z302,z1,z2,z4,z436,z6]),(0,[z0,z1,z18,z4,z123,z22]),(0,[z0,z85,z2,z4,z31,z6])],[(0,[z1,z2,z341,z5,z14,z6]),(0,[z0,z1,z2,z4,z1269,z6]),(0,[z1,z2,z1717,z4,z5,z6]),(0,[z15,z0,z4,z19,z22,z6])],[(0,[z0,z1718,z2,z4,z5,z6]),(0,[z0,z2,z527,z5,z26,z6]),(0,[z15,z0,z2,z9,z31,z6]),(0,[z0,z1,z2,z207,z26,z6]),(0,[z308,z1,z38,z4,z5,z6])],[(0,[z15,z0,z2,z4,z459,z6]),(0,[z15,z0,z2,z4,z390,z6]),(0,[z0,z1286,z2,z4,z5,z6])],[(0,[z35,z1,z2,z4,z31,z30]),(0,[z63,z1,z18,z4,z5,z6]),(0,[z0,z220,z4,z5,z11,z6]),(0,[z0,z1,z2,z4,z945,z6])],[(0,[z296,z1,z2,z4,z5,z6]),(0,[z0,z1,z283,z4,z103,z6]),(0,[z0,z1,z2,z1719,z5,z6]),(0,[z0,z1,z2,z4,z402,z6]),(0,[z163,z0,z2,z4,z143,z6]),(0,[z588,z0,z673,z4,z5,z6]),(0,[z0,z1,z4,z1242,z22,z6]),(0,[z1,z2,z260,z5,z6,z580])],[(0,[z0,z1,z18,z4,z5,z6]),(0,[z1,z291,z2,z9,z5,z6]),(0,[z0,z2,z384,z5,z11,z6])],[(0,[z35,z1,z18,z4,z5,z32]),(0,[z0,z1,z2,z217,z477,z6]),(0,[z1,z38,z4,z5,z14,z6]),(0,[z0,z2,z4,z365,z11,z6]),(0,[z1541,z1,z2,z4,z5,z6]),(0,[z0,z1,z220,z4,z5,z6]),(0,[z0,z1,z2,z7,z210,z6])],[(0,[z88,z1,z2,z524,z4,z6]),(0,[z388,z0,z2,z5,z26,z6]),(0,[z1720,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z1721,z5,z6]),(0,[z0,z74,z4,z5,z491,z6]),(0,[z15,z0,z2,z4,z5,z49]),(0,[z296,z1,z2,z9,z5,z6])],[(0,[z35,z1,z447,z4,z5,z6]),(0,[z15,z0,z2,z113,z5,z111]),(0,[z0,z1,z18,z4,z207,z6]),(0,[z0,z1,z18,z9,z5,z6]),(0,[z91,z466,z2,z4,z5,z6])],[(0,[z0,z1,z4,z31,z412,z6]),(0,[z15,z0,z2,z4,z402,z6])],[(0,[z0,z1,z18,z4,z5,z381]),(0,[z35,z84,z2,z4,z5,z6]),(0,[z1,z2,z4,z5,z1712,z6]),(0,[z1,z2,z1108,z4,z5,z6]),(0,[z0,z2,z4,z1380,z11,z6]),(0,[z2,z4,z5,z6,z304,z575]),(0,[z0,z1,z9,z5,z152,z44])],[(0,[z308,z1,z2,z4,z5,z6]),(0,[z0,z1722,z2,z4,z5,z6]),(0,[z15,z0,z220,z4,z5,z6]),(0,[z0,z1,z2,z365,z26,z6])],[(0,[z35,z1,z18,z2,z9,z5]),(0,[z35,z1,z2,z4,z141,z6]),(0,[z1,z2,z9,z29,z14,z6]),(0,[z0,z1,z18,z4,z773,z6]),(0,[z0,z466,z2,z439,z5,z6])],[(0,[z0,z1,z2,z4,z1723,z6]),(0,[z0,z1,z2,z1724,z5,z6]),(0,[z15,z35,z2,z4,z5,z14]),(0,[z1,z1725,z2,z4,z5,z6]),(0,[z15,z0,z18,z9,z5,z6]),(0,[z0,z1,z2,z166,z5,z6]),(0,[z0,z1,z4,z5,z268,z22])],[(0,[z1,z2,z197,z7,z4,z6]),(0,[z0,z64,z4,z143,z22,z6]),(0,[z308,z1,z2,z9,z5,z6]),(0,[z0,z4,z5,z22,z6,z129]),(0,[z1,z1428,z2,z4,z5,z6])],[(0,[z158,z1,z2,z4,z5,z6]),(0,[z35,z1,z18,z4,z5,z30]),(0,[z0,z1,z2,z4,z1157,z6]),(0,[z0,z1,z361,z4,z477,z6]),(0,[z874,z2,z4,z5,z11,z6])],[(0,[z35,z1,z2,z439,z5,z6]),(0,[z1,z322,z2,z4,z29,z6]),(0,[z0,z1,z2,z742,z4,z6])],[(0,[z0,z1,z1726,z4,z5,z6]),(0,[z15,z0,z4,z5,z22,z6]),(0,[z0,z1,z2,z4,z1727,z6])],[(0,[z158,z1,z2,z9,z5,z6]),(0,[z158,z1,z2,z4,z207,z6]),(0,[z1,z2,z113,z5,z6,z159]),(0,[z0,z85,z4,z5,z22,z6]),(0,[z0,z1,z2,z5,z26,z642]),(0,[z0,z2,z260,z5,z6,z568])],[],[(0,[z0,z1,z2,z1728,z5,z6]),(0,[z0,z1,z2,z4,z1729,z6]),(0,[z1,z2,z406,z5,z14,z6]),(0,[z2,z7,z4,z14,z11,z6])],[(0,[z0,z1730,z2,z4,z5,z6]),(0,[z1,z2,z4,z123,z14,z6]),(0,[z0,z74,z4,z5,z480,z6])],[(0,[z61,z1,z2,z4,z5,z6]),(0,[z99,z0,z1,z18,z9,z5]),(0,[z65,z0,z72,z4,z19,z6]),(0,[z0,z209,z2,z7,z4,z6])]],
   [[(0,[z0,z1,z2,z4,z1731,z6]),(0,[z0,z1,z2,z942,z4,z6])],[(0,[z0,z1,z2,z9,z323,z6]),(0,[z15,z0,z4,z37,z19,z6]),(0,[z1,z4,z5,z218,z6,z159]),(0,[z0,z1,z328,z4,z5,z6]),(0,[z1,z136,z2,z4,z31,z6])],[(0,[z0,z1,z2,z1732,z5,z6]),(0,[z48,z1320,z2,z4,z5,z6]),(0,[z0,z1,z2,z1733,z5,z6]),(0,[z259,z2,z4,z5,z14,z6]),(0,[z15,z0,z2,z4,z50,z6]),(0,[z15,z61,z2,z4,z5,z6]),(0,[z0,z36,z314,z37,z5,z6]),(0,[z0,z1,z20,z4,z19,z22]),(0,[z0,z1,z2,z4,z935,z6])],[(0,[z0,z283,z4,z5,z11,z6]),(0,[z0,z1,z564,z2,z433,z4]),(0,[z199,z0,z1,z2,z6,z336])],[(0,[z0,z1,z1734,z4,z5,z6]),(0,[z35,z1,z183,z4,z22,z6]),(0,[z0,z1,z1658,z2,z5,z6]),(0,[z0,z1,z2,z1735,z5,z6]),(0,[z1659,z1,z2,z4,z5,z6]),(0,[z0,z1,z328,z9,z5,z6]),(0,[z0,z1,z2,z5,z26,z887])],[(0,[z0,z1,z985,z2,z4,z6]),(0,[z35,z1,z289,z2,z4,z5]),(0,[z0,z1,z2,z244,z228,z6]),(0,[z0,z1,z655,z4,z19,z6]),(0,[z0,z273,z2,z4,z485,z6]),(0,[z0,z117,z2,z9,z5,z6])],[(0,[z0,z1,z2,z4,z1736,z6]),(0,[z0,z1737,z2,z4,z5,z6]),(0,[z35,z1,z2,z4,z29,z14]),(0,[z99,z1,z2,z4,z29,z14]),(0,[z0,z2,z4,z327,z11,z6]),(0,[z0,z1,z309,z2,z6,z27]),(0,[z0,z1,z2,z779,z4,z6])],[(0,[z1320,z112,z2,z4,z5,z6]),(0,[z99,z1,z2,z4,z19,z14]),(0,[z0,z178,z2,z4,z19,z6]),(0,[z0,z1019,z4,z5,z22,z6]),(0,[z0,z85,z328,z4,z5,z6])],[(0,[z297,z139,z2,z4,z5,z6]),(0,[z58,z1,z2,z1190,z5,z6]),(0,[z0,z1,z630,z4,z29,z6]),(0,[z35,z65,z72,z4,z5,z6]),(0,[z35,z1,z2,z4,z350,z6])],[(0,[z0,z2,z1738,z4,z5,z6]),(0,[z0,z1,z519,z4,z981,z6]),(1,[z0,z1,z2,z9,z450]),(0,[z535,z1,z2,z5,z26,z6]),(0,[z163,z0,z2,z277,z4,z6])],[(0,[z0,z1739,z2,z4,z5,z6]),(0,[z0,z64,z2,z4,z870,z6]),(0,[z158,z1,z2,z114,z4,z6])],[(0,[z0,z1,z2,z4,z1740,z6]),(0,[z58,z1,z2,z8,z5,z6]),(0,[z0,z2,z4,z5,z6,z129]),(0,[z0,z1,z2,z433,z4,z6]),(0,[z0,z1,z2,z327,z26,z6])],[(0,[z0,z258,z18,z4,z5,z6]),(0,[z35,z110,z1,z2,z6,z27]),(0,[z0,z2,z4,z143,z698,z6]),(0,[z1741,z1,z2,z4,z5,z6])],[(0,[z35,z2,z4,z5,z14,z11]),(0,[z82,z0,z2,z660,z5,z6]),(0,[z15,z0,z2,z4,z428,z6]),(0,[z0,z1,z9,z5,z218,z6]),(0,[z1,z2,z4,z29,z6,z1504])],[(0,[z1225,z1,z2,z4,z5,z6]),(0,[z0,z1,z4,z29,z24,z6]),(0,[z0,z1,z356,z4,z31,z77])],[(0,[z0,z413,z1,z2,z26,z6]),(0,[z15,z0,z2,z9,z5,z11]),(0,[z0,z1,z678,z4,z29,z6]),(0,[z1,z2,z7,z4,z6,z580]),(0,[z1,z356,z4,z5,z6,z580])],[(0,[z0,z1742,z2,z4,z5,z6]),(0,[z35,z1,z2,z4,z5,z525]),(0,[z1,z18,z4,z5,z14,z32]),(0,[z15,z0,z2,z433,z4,z6]),(0,[z0,z219,z4,z5,z310,z6])],[],[(0,[z0,z47,z2,z660,z5,z6]),(0,[z0,z1,z1743,z2,z4,z6]),(0,[z0,z1,z2,z4,z272,z6]),(0,[z0,z1,z1309,z5,z22,z6])],[(0,[z1,z2,z149,z5,z14,z6]),(0,[z1,z133,z4,z5,z14,z6]),(0,[z0,z1,z2,z177,z270,z6])],[(0,[z1,z4,z5,z22,z6,z159]),(0,[z0,z1,z256,z26,z19,z6]),(0,[z1,z136,z4,z5,z22,z6])],[(0,[z0,z419,z2,z45,z5,z6]),(0,[z0,z47,z2,z542,z5,z6])],[(0,[z0,z1,z2,z1744,z4,z6]),(0,[z0,z1,z2,z177,z31,z6]),(0,[z0,z168,z4,z29,z11,z6]),(0,[z0,z25,z2,z5,z26,z11]),(0,[z0,z1,z2,z4,z365,z6]),(0,[z0,z466,z2,z4,z29,z6]),(0,[z0,z178,z356,z4,z5,z6])],[(0,[z0,z1,z546,z75,z5,z6]),(0,[z35,z18,z4,z5,z11,z6]),(0,[z1,z7,z4,z22,z14,z6]),(0,[z1745,z1,z2,z4,z5,z6]),(0,[z15,z0,z2,z4,z272,z6]),(0,[z1,z2,z4,z19,z6,z159]),(0,[z0,z2,z7,z4,z31,z11]),(0,[z0,z466,z2,z4,z19,z6]),(0,[z0,z1,z437,z4,z29,z6])],[(0,[z40,z1,z139,z4,z5,z6]),(0,[z0,z18,z4,z5,z22,z11]),(1,[z0,z1,z4,z450,z22])],[(0,[z1746,z0,z1,z2,z4,z6]),(0,[z1747,z1,z2,z4,z5,z6]),(0,[z281,z0,z2,z4,z641,z6]),(0,[z0,z1,z2,z9,z365,z6])],[(0,[z35,z1,z2,z4,z29,z6]),(0,[z1,z2,z439,z5,z14,z6]),(0,[z0,z1748,z2,z4,z5,z6]),(0,[z0,z1,z357,z183,z4,z6])],[(0,[z40,z1,z139,z9,z5,z6]),(0,[z35,z1,z2,z4,z19,z6]),(0,[z0,z1,z1560,z2,z4,z5]),(0,[z0,z1,z2,z21,z479,z6])],[(0,[z28,z112,z4,z5,z22,z6]),(0,[z0,z1,z2,z1749,z5,z6]),(0,[z1750,z0,z2,z4,z5,z6]),(0,[z147,z1,z2,z4,z284,z6]),(0,[z1228,z1,z2,z4,z31,z6])],[(0,[z88,z1,z18,z4,z284,z6]),(0,[z0,z1,z17,z4,z1107,z6]),(0,[z0,z1,z356,z5,z26,z6]),(0,[z0,z356,z4,z5,z6,z568])],[(0,[z35,z1,z2,z4,z5,z598]),(0,[z35,z1,z2,z9,z19,z6]),(0,[z1751,z1,z2,z4,z5,z6]),(0,[z0,z1,z4,z123,z24,z6])],[(0,[z0,z2,z4,z5,z1752,z6]),(0,[z35,z1,z2,z7,z26,z6]),(0,[z0,z57,z18,z4,z5,z6])]],
   [[(0,[z0,z1,z2,z1753,z5,z6]),(0,[z15,z0,z2,z31,z26,z6]),(0,[z0,z1,z170,z4,z450,z6]),(0,[z322,z57,z2,z4,z5,z6])],[(0,[z0,z172,z2,z4,z5,z6]),(0,[z0,z2,z4,z5,z6,z1754]),(0,[z1,z2,z197,z4,z31,z6]),(0,[z0,z1,z2,z177,z402,z6]),(0,[z0,z1,z2,z26,z455,z6])],[(0,[z0,z1,z512,z2,z9,z5]),(0,[z10,z1320,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z1755,z6]),(0,[z15,z0,z2,z4,z5,z111]),(0,[z0,z1,z133,z4,z1376,z6])],[(0,[z297,z0,z18,z4,z5,z6]),(0,[z1,z169,z4,z5,z14,z6]),(0,[z0,z18,z4,z29,z11,z6]),(0,[z0,z561,z2,z4,z19,z6]),(0,[z0,z1,z2,z4,z1315,z6])],[(0,[z35,z1,z18,z5,z26,z6]),(0,[z0,z172,z2,z9,z5,z6]),(0,[z0,z74,z55,z4,z29,z6]),(0,[z1,z1688,z2,z4,z5,z6]),(0,[z0,z1,z2,z276,z29,z6])],[(0,[z1,z2,z4,z803,z14,z6]),(0,[z1,z18,z197,z4,z5,z6]),(0,[z0,z2,z4,z132,z115,z6]),(0,[z15,z0,z2,z4,z207,z111]),(0,[z15,z0,z2,z9,z5,z111]),(0,[z0,z1,z2,z276,z19,z6])],[(0,[z0,z1,z2,z1756,z4,z6]),(0,[z0,z1,z597,z4,z141,z6])],[(0,[z0,z1,z2,z647,z5,z26]),(0,[z0,z2,z4,z19,z6,z1757])],[(0,[z0,z1,z1758,z4,z5,z6]),(0,[z1,z2,z4,z5,z6,z159]),(0,[z308,z1,z2,z177,z5,z6]),(0,[z499,z2,z4,z5,z11,z6]),(0,[z2,z1108,z4,z5,z11,z6]),(0,[z0,z2,z7,z4,z6,z575]),(0,[z0,z1347,z4,z5,z22,z6])],[(0,[z0,z1,z2,z4,z5,z984]),(0,[z0,z84,z2,z217,z5,z6]),(0,[z0,z209,z2,z4,z31,z6]),(0,[z0,z1,z2,z9,z1206,z6])],[(0,[z0,z1,z2,z406,z29,z6]),(0,[z0,z1,z212,z4,z1416,z6]),(0,[z0,z793,z2,z4,z19,z6]),(0,[z0,z1,z433,z4,z29,z22])],[(0,[z35,z1,z2,z4,z5,z324]),(0,[z0,z1,z2,z406,z19,z6])],[(0,[z0,z1,z2,z1066,z4,z6]),(0,[z0,z314,z2,z4,z5,z6]),(0,[z0,z1,z609,z4,z29,z6]),(0,[z0,z796,z2,z4,z19,z6]),(0,[z0,z1,z2,z5,z887,z44])],[(0,[z15,z0,z2,z4,z5,z181]),(0,[z0,z347,z2,z353,z5,z6]),(0,[z1,z2,z4,z5,z6,z1759]),(0,[z1,z291,z2,z7,z4,z6]),(0,[z499,z1,z2,z5,z26,z6])],[(0,[z0,z1,z2,z4,z1760,z6]),(0,[z0,z248,z2,z23,z5,z6])],[(0,[z0,z1320,z2,z4,z5,z6]),(0,[z0,z1761,z2,z4,z5,z6]),(0,[z0,z1,z2,z1762,z5,z6]),(0,[z0,z1,z664,z4,z19,z6]),(0,[z0,z1,z4,z19,z412,z6]),(0,[z1,z2,z114,z4,z14,z6]),(0,[z296,z1,z2,z7,z4,z6])],[(0,[z1,z190,z4,z5,z14,z6]),(0,[z0,z1,z2,z4,z1763,z6]),(0,[z0,z59,z2,z206,z4,z6]),(0,[z0,z1,z2,z4,z1764,z6]),(0,[z0,z1,z18,z29,z26,z6]),(0,[z0,z1,z18,z7,z4,z6])],[(0,[z0,z1,z4,z5,z22,z545]),(0,[z0,z1,z212,z5,z246,z6]),(0,[z1,z18,z7,z4,z14,z6])],[(0,[z0,z1,z2,z1765,z4,z6]),(0,[z0,z1,z546,z4,z19,z6]),(0,[z366,z1,z2,z505,z5,z6]),(0,[z0,z84,z361,z4,z5,z6]),(0,[z0,z1,z2,z4,z1230,z6]),(0,[z0,z1,z4,z670,z19,z6]),(0,[z15,z0,z2,z183,z4,z6]),(0,[z0,z1,z2,z341,z5,z6])],[(0,[z0,z1,z169,z5,z26,z6])],[(0,[z631,z48,z2,z4,z5,z6]),(0,[z0,z1,z2,z1766,z5,z6]),(0,[z0,z1767,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z1171,z6]),(0,[z0,z2,z4,z402,z11,z6]),(0,[z0,z1,z9,z31,z22,z6])],[(0,[z1,z13,z130,z4,z5,z6]),(0,[z60,z1,z4,z5,z22,z6]),(0,[z0,z1768,z2,z4,z5,z6])],[(0,[z10,z2,z354,z4,z5,z6]),(0,[z35,z71,z2,z4,z5,z6]),(0,[z0,z2,z4,z5,z6,z1769]),(0,[z2,z4,z31,z14,z11,z6]),(0,[z0,z1,z1770,z4,z5,z6]),(0,[z308,z1,z2,z7,z4,z6]),(0,[z1,z1771,z2,z4,z5,z6]),(0,[z0,z1,z2,z9,z7,z31])],[(0,[z0,z232,z2,z4,z252,z6]),(0,[z0,z1,z2,z4,z1772,z6])],[(0,[z0,z1,z4,z5,z1773,z6]),(0,[z78,z1,z18,z4,z108,z6]),(0,[z1774,z0,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z1775,z6]),(0,[z1,z144,z2,z5,z26,z6]),(0,[z0,z2,z4,z5,z6,z1757])],[(0,[z15,z0,z2,z4,z5,z370]),(0,[z0,z64,z2,z4,z143,z6]),(0,[z0,z1,z2,z402,z26,z6]),(0,[z0,z2,z4,z1269,z11,z6]),(0,[z0,z2,z31,z26,z11,z6]),(0,[z0,z313,z2,z9,z5,z6])],[(0,[z52,z1,z2,z93,z5,z6]),(0,[z0,z1,z573,z2,z5,z26]),(0,[z0,z1776,z2,z4,z5,z6]),(0,[z158,z1,z2,z7,z4,z6]),(0,[z0,z1,z190,z4,z5,z6]),(0,[z202,z1,z2,z4,z19,z6]),(0,[z0,z1,z792,z4,z152,z6])],[(0,[z0,z855,z2,z4,z5,z6]),(0,[z0,z437,z4,z5,z6,z129])],[(0,[z0,z1,z2,z149,z5,z6]),(0,[z0,z1,z2,z1777,z4,z6]),(0,[z0,z1,z79,z4,z412,z6]),(0,[z1778,z1,z2,z4,z5,z6]),(0,[z0,z64,z2,z9,z143,z6]),(0,[z0,z64,z2,z4,z76,z6]),(0,[z0,z209,z4,z5,z22,z6])],[(0,[z15,z1313,z2,z4,z5,z6]),(0,[z15,z0,z2,z4,z285,z6])],[(0,[z35,z2,z4,z5,z6,z568]),(0,[z0,z1,z18,z4,z350,z32])],[(0,[z0,z1,z2,z79,z4,z6]),(0,[z15,z0,z190,z4,z5,z6]),(0,[z0,z1,z2,z1779,z5,z6])]]]

def SA : ℕ × List W → Bool := fun c => !inB2 16 512 bkA c

def SB : ℕ × List W → Bool := fun c => !inB2 32 1024 bkB c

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
theorem pb0 : chunkB SB 1 ((bkA.flatten.flatten.drop 0).take 436) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb1 : chunkB SB 1 ((bkA.flatten.flatten.drop 436).take 433) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb2 : chunkB SB 1 ((bkA.flatten.flatten.drop 869).take 423) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb3 : chunkB SB 1 ((bkA.flatten.flatten.drop 1292).take 432) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb4 : chunkB SB 1 ((bkA.flatten.flatten.drop 1724).take 431) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pbend : ((bkA.flatten.flatten.drop 2155)).isEmpty = true := by
  decide +kernel

theorem windowsB : windowsG (chunkB SB 1) bkA.flatten.flatten 0 [436, 433, 423, 432, 431] = true :=
  windowsG_cons pb0 (windowsG_cons pb1 (windowsG_cons pb2 (windowsG_cons pb3 (windowsG_cons pb4 (windowsG_nil pbend)))))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc0 : chunkOK 5 ((bkB.flatten.drop 0).take 101).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc1 : chunkOK 5 ((bkB.flatten.drop 101).take 110).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc2 : chunkOK 5 ((bkB.flatten.drop 211).take 113).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc3 : chunkOK 5 ((bkB.flatten.drop 324).take 119).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc4 : chunkOK 5 ((bkB.flatten.drop 443).take 115).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc5 : chunkOK 5 ((bkB.flatten.drop 558).take 107).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc6 : chunkOK 5 ((bkB.flatten.drop 665).take 117).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc7 : chunkOK 5 ((bkB.flatten.drop 782).take 103).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc8 : chunkOK 5 ((bkB.flatten.drop 885).take 107).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc9 : chunkOK 5 ((bkB.flatten.drop 992).take 32).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pcend : ((bkB.flatten.drop 1024)).isEmpty = true := by
  decide +kernel

theorem windowsC : windowsF 5 bkB.flatten 0 [101, 110, 113, 119, 115, 107, 117, 103, 107, 32] = true :=
  windowsF_cons pc0 (windowsF_cons pc1 (windowsF_cons pc2 (windowsF_cons pc3 (windowsF_cons pc4 (windowsF_cons pc5 (windowsF_cons pc6 (windowsF_cons pc7 (windowsF_cons pc8 (windowsF_cons pc9 (windowsF_nil pcend))))))))))

theorem reject : search 8 rows = false :=
  search_false_C2 (dp := 0) (J := 5) (d := 2) (g1 := 16) (nb1 := 512) (g2 := 32) (nb2 := 1024) (by norm_num) gf windowsC windowsB windowsA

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

end PEqualNP.Outside.L_meta_83249

theorem PEqualNP.Outside.L_meta_83249 :
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (2863179912 * 2 ^ 32 + 2827526272) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (2863179912 * 2 ^ 32 + 2827526272) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_83249.solve