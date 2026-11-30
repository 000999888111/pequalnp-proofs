import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_88587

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
  Nat.testBit (3937069224 * 2 ^ 32 + 3936913544) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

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
  [(0xa00021834d04cd55#64 ++ 0xfff1ff87ff0fffff#64 : BitVec 128),
   (0x40069438a27222aa#64 ++ 0xe7fe9478e3f223ff#64 : BitVec 128),
   (0x883b185d34bc34cc#64 ++ 0x8aff187f3cfc3ccc#64 : BitVec 128),
   (0x04dde06fc0df40f0#64 ++ 0x137fe07fc0ffc0f0#64 : BitVec 128),
   (0x024fde8000ebbb00#64 ++ 0x1c5fff8000ffff00#64 : BitVec 128),
   (0x01afff76fb000000#64 ++ 0x006fffffff000000#64 : BitVec 128)]

def witness : Circuit :=
  ⟨[⟨.and, [1, 3]⟩, ⟨.or, [0, 6]⟩, ⟨.and, [7, 2]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [8, 10]⟩, ⟨.and, [4, 9]⟩, ⟨.or, [1, 12]⟩, ⟨.and, [0, 13]⟩, ⟨.or, [14, 11]⟩], 15⟩

def mkw (a b : BitVec 64) : W := a ++ b

def z0 : W := mkw 0x008de06ec05200a0 0x037fe07fc0f200f0

def z1 : W := mkw 0x01afff76fb000000 0x006fffffff000000

def z2 : W := mkw 0x024fde8000ebbb00 0x1c5fff8000ffff00

def z3 : W := mkw 0x04dde06fc0df40f0 0x137fe07fc0ffc0f0

def z4 : W := mkw 0x40069438a27222aa 0xe7fe9478e3f223ff

def z5 : W := mkw 0x883b185d34bc34cc 0x8aff187f3cfc3ccc

def z6 : W := mkw 0xa00021834d04cd55 0xfff1ff87ff0fffff

def z7 : W := mkw 0x04c4e022c0434030 0x1100e000c003c030

def z8 : W := mkw 0x882218103420340c 0x888018003c003c0c

def z9 : W := mkw 0x01afff76fb000000 0x000f6bff1c000000

def z10 : W := mkw 0x024fff8249ebbb00 0x1c7fff87ffffff00

def z11 : W := mkw 0x424fdeb8a2fbbbaa 0xfffffff8e3ffffff

def z12 : W := mkw 0x04ddc06c80db00a0 0x000e007800f00000

def z13 : W := mkw 0x083b185c30b83088 0x000e007800f00000

def z14 : W := mkw 0x88390845148c1444 0x080108071c0c1c00

def z15 : W := mkw 0x0454802980df40f0 0x137e8078c0ffc0f0

def z16 : W := mkw 0x01afff76fb000000 0x002e007fff000000

def z17 : W := mkw 0x00048028805200a0 0x037e8078c0f200f0

def z18 : W := mkw 0x0019004d009c00c0 0x027f007f00fc00c0

def z19 : W := mkw 0xc83f9c7db6fe36ee 0xefff9c7ffffe3fff

def z20 : W := mkw 0xa00001800d008d05 0xec801f803f003f0f

def z21 : W := mkw 0xe000213bef1444ff 0xe3a0007fff0000ff

def z22 : W := mkw 0x40069438a27222aa 0x82fe107820f020cc

def z23 : W := mkw 0x0184e722cb000000 0x0000e780c3000000

def z24 : W := mkw 0x89bfff7fffbc34cc 0x8afffffffffc3ccc

def z25 : W := mkw 0x24c4e1a2c943c931 0x7500e780c303c333

def z26 : W := mkw 0x0000000000000000 0xe7f09400e30223ff

def z27 : W := mkw 0x883b185d34bc34cc 0xefff9c7ffffe3fff

def z28 : W := mkw 0x0006940000622200 0x045e940000f22300

def z29 : W := mkw 0xa4c4e1a3cd47cd75 0xfff1ff87ff0fffff

def z30 : W := mkw 0x0240008000438b00 0x140000000003c300

def z31 : W := mkw 0x024ffe8340effb50 0x1f7fff87c0fffff0

def z32 : W := mkw 0x0450000800db00a0 0x0000000000f00000

def z33 : W := mkw 0xa6dfffefcdfffff5 0xffffffffffffffff

def z34 : W := mkw 0x04d9606fc09d40f0 0x1321607fc00dc0f0

def z35 : W := mkw 0x40000038a21000aa 0x0000007800000000

def z36 : W := mkw 0x0000000000000000 0x82f01000200020cc

def z37 : W := mkw 0x0002101820302088 0x82fe107820f020cc

def z38 : W := mkw 0x024fde8000ebbb00 0x180f6b8000fddc00

def z39 : W := mkw 0x0002101820302088 0xe7fe9478e3f223ff

def z40 : W := mkw 0xa83b39df7dbcfddd 0xffffffffffffffff

def z41 : W := mkw 0x0450000900df40f0 0x1310000000ffc0f0

def z42 : W := mkw 0x8efffefff4fffffc 0x9ffffffffcfffffc

def z43 : W := mkw 0x01afff76fb622200 0x047ffffffff22300

def z44 : W := mkw 0x008ff476e2000000 0x006ff47fe3000000

def z45 : W := mkw 0x89afff76ff20340c 0x88efffffff003c0c

def z46 : W := mkw 0x01affe76f2000000 0x006fe07fc0000000

def z47 : W := mkw 0x0089604640000000 0x0001600700000000

def z48 : W := mkw 0x00069430a2000000 0x006e9478e3000000

def z49 : W := mkw 0x883f9c5d34fe36cc 0x8eff9c7f3cfe3fcc

def z50 : W := mkw 0x005dc04d00df00c0 0x127fe07f00ffc0c0

def z51 : W := mkw 0x8a7fdedd34ffbfcc 0x9effffff3cffffcc

def z52 : W := mkw 0x40069438a27222aa 0x045e947800f22300

def z53 : W := mkw 0x80021019243424cc 0x8aff187f3cfc3ccc

def z54 : W := mkw 0xe006b5bbef76efff 0xffffffffffffffff

def z55 : W := mkw 0x6004a5a2cb42cb33 0x7500e780c303c333

def z56 : W := mkw 0x03effff6fbebbb00 0x1c7fffffffffff00

def z57 : W := mkw 0x008dc06480000000 0x000e007800000000

def z58 : W := mkw 0x002b185430000000 0x006f187f3c000000

def z59 : W := mkw 0x41afff7efb7222aa 0xe7fffffffff223ff

def z60 : W := mkw 0x01afde74b2000000 0x000e007800000000

def z61 : W := mkw 0xa1affff7ff04cd55 0xffffffffff0fffff

def z62 : W := mkw 0x000fde8000008900 0x1c5fff80000fff00

def z63 : W := mkw 0x400000102200000a 0xe08000002300000f

def z64 : W := mkw 0x01a4e776fb000000 0x0020e7ffff000000

def z65 : W := mkw 0xa00b39834dacfd55 0xffffff87ffffffff

def z66 : W := mkw 0x004dc08000cb8900 0x1c5fff8000ffff00

def z67 : W := mkw 0x0000000000000000 0x0000000000000000

def z68 : W := mkw 0x004dc02880db00a0 0x137fe078c0ffc0f0

def z69 : W := mkw 0x0244c68000438b00 0x1400e7800003c300

def z70 : W := mkw 0x024fdea880fbbba0 0x1f7ffff8c0fffff0

def z71 : W := mkw 0x41afff76fb20220a 0xe4efffffff00230f

def z72 : W := mkw 0xa4d961c74d8dcd55 0x18016b871c0ddc00

def z73 : W := mkw 0x01a02176fb000000 0x0020007fff000000

def z74 : W := mkw 0x0240008000ebbb00 0x1c10000000ffff00

def z75 : W := mkw 0x05ffff7ffbdf40f0 0x137fffffffffc0f0

def z76 : W := mkw 0x8810000904bc34cc 0x8a90000000fc3ccc

def z77 : W := mkw 0xa00000810404cd55 0xff900000000fffff

def z78 : W := mkw 0x41afde7cb27222aa 0x000e007800f00000

def z79 : W := mkw 0xa00021034d044455 0x000000071c000000

def z80 : W := mkw 0x8c50000904ff74fc 0x9b90000000fffcfc

def z81 : W := mkw 0x00069038a07220a8 0x83fe9078e0f220fc

def z82 : W := mkw 0x0000200340044050 0x1371e007c00fc0f0

def z83 : W := mkw 0x04dde06fc0df40f0 0x100f607f00fdc000

def z84 : W := mkw 0x04ddc06d80df00e0 0x027f007f00fc00c0

def z85 : W := mkw 0x01ade176fb000000 0x006fe07fff000000

def z86 : W := mkw 0x800b180104ac3444 0x8aff18073cfc3ccc

def z87 : W := mkw 0x8000200344044454 0x9bf1f807fc0ffcfc

def z88 : W := mkw 0xa83b19dd3dbcbdcd 0xeeff1fff3ffc3fcf

def z89 : W := mkw 0xe00000890476efff 0xff90000000ffffff

def z90 : W := mkw 0x8810000904bc34cc 0x8af118073cfc3ccc

def z91 : W := mkw 0x04d96047408d4050 0x10016007000dc000

def z92 : W := mkw 0xc83b1c5d36bc36ce 0xeeff1c7f3ffc3fcf

def z93 : W := mkw 0x200021824900c911 0x7500e780c303c333

def z94 : W := mkw 0x05efff76fb434030 0x116fffffff03c030

def z95 : W := mkw 0x8832181934bc34cc 0x8a9018003cfc3ccc

def z96 : W := mkw 0x0459004d00df40f0 0x137f007f00ffc0f0

def z97 : W := mkw 0x0000210249000000 0x0061ff87ff000000

def z98 : W := mkw 0x004dc00000cb0000 0x105fe00000ffc000

def z99 : W := mkw 0x8a221e903420bf0c 0x8c801f803c003f0c

def z100 : W := mkw 0x04c4c02080430020 0x0000000000000000

def z101 : W := mkw 0xa82219903d20bd0d 0xec801f803f003f0f

def z102 : W := mkw 0x000fde0000000000 0x004fff8000000000

def z103 : W := mkw 0x03c4e7a2cb438b00 0x1400e780c303c300

def z104 : W := mkw 0xa3effff7ffefff55 0xffffffffffffffff

def z105 : W := mkw 0x004fd80000eb3000 0x185ff80000fffc00

def z106 : W := mkw 0xa00021834d04cd55 0x18016b871c0ddc00

def z107 : W := mkw 0x03221f903b20bb00 0x0c001f803f003f00

def z108 : W := mkw 0x06dde0efc0fffbf0 0x1f7fe07fc0fffff0

def z109 : W := mkw 0x883b185d341404cc 0x82ef187f3c0000cc

def z110 : W := mkw 0x04d9604f40df40f0 0x1311600700ffc0f0

def z111 : W := mkw 0x0000008000008900 0x1c51ff80000fff00

def z112 : W := mkw 0x0490206fc01440f0 0x0320007fc00000f0

def z113 : W := mkw 0x01afff76fb000000 0xe7ffffffff0223ff

def z114 : W := mkw 0x40000008007222aa 0xe790000000f223ff

def z115 : W := mkw 0x000b180000a83000 0x085f180000fc3c00

def z116 : W := mkw 0x01afff76fba83000 0x087ffffffffc3c00

def z117 : W := mkw 0x883b185d34bc34cc 0x080f087f1cfc1c00

def z118 : W := mkw 0x000b188000a8b900 0x1c5fff8000ffff00

def z119 : W := mkw 0x0200068000008b00 0x0400078000000300

def z120 : W := mkw 0x8cfde07ff4df44fc 0x93ffe07ffcffc0fc

def z121 : W := mkw 0x400214102220220a 0xe48014002300230f

def z122 : W := mkw 0x424fde9022ebbb0a 0xfcdfff8023ffff0f

def z123 : W := mkw 0x0002101020202008 0x808010002000200c

def z124 : W := mkw 0x024fde9820fbbb88 0x9efffff820ffffcc

def z125 : W := mkw 0x04dffe6fc0df40f0 0x137fffffc0ffc0f0

def z126 : W := mkw 0x05f96b47598d4050 0x10016b871c0dc000

def z127 : W := mkw 0x40048038a25200aa 0xe3fe8078e3f200ff

def z128 : W := mkw 0x44dff47fe2ff62fa 0xf7fff47fe3ffe3ff

def z129 : W := mkw 0x0240008000ebbb00 0x1c51ff8000ffff00

def z130 : W := mkw 0x4004842082420222 0x65008400c3020333

def z131 : W := mkw 0x41afff76fb420222 0x656fffffff020333

def z132 : W := mkw 0xa1affff7ff04cd55 0x186fffffff0ddc00

def z133 : W := mkw 0x01adeb66d9000000 0x006febffdc000000

def z134 : W := mkw 0x0084e022c0000000 0x0000e000c0000000

def z135 : W := mkw 0x4244c6a082438b22 0x7500e780c303c333

def z136 : W := mkw 0x4006b43be27662fa 0xf7fff47fe3ffe3ff

def z137 : W := mkw 0x03affff6fb20bb00 0x0c6fffffff003f00

def z138 : W := mkw 0x883b185534ac344c 0x888118073c0c3c0c

def z139 : W := mkw 0x44dfd47ca2fb22aa 0xe7fe9478e3f223ff

def z140 : W := mkw 0x0000000000000000 0x65008400c3020333

def z141 : W := mkw 0x8a3b1edd34bcbfcc 0x8eff1fff3cfc3fcc

def z142 : W := mkw 0x0004840000420200 0x0400840000020300

def z143 : W := mkw 0x40000038a21000aa 0xe3a00078e30000ff

def z144 : W := mkw 0xa00021034d044455 0xe3a00007ff0000ff

def z145 : W := mkw 0x0019204f409c40d0 0x137fe07fc0ffc0f0

def z146 : W := mkw 0x0000000100044050 0x13100000000fc0f0

def z147 : W := mkw 0x0004842082000000 0x00008400c3000000

def z148 : W := mkw 0x01affff6fb008900 0x1c7fffffff0fff00

def z149 : W := mkw 0x8cfff87ff4ff74fc 0x9bfff87ffcfffcfc

def z150 : W := mkw 0x01a0214659000000 0x000000071c000000

def z151 : W := mkw 0x400000000020220a 0xe48000000000230f

def z152 : W := mkw 0xa00020834404cd55 0xfff1e007c00fffff

def z153 : W := mkw 0x01a23f76fb000000 0x00201fffff000000

def z154 : W := mkw 0x8830005d341404cc 0x82a0007f3c0000cc

def z155 : W := mkw 0x025fdecd00ffbbc0 0x1e7fffff00ffffc0

def z156 : W := mkw 0x0490206fc01440f0 0x1371e07fc00fc0f0

def z157 : W := mkw 0x04d96047408d4050 0x1371e007c00fc0f0

def z158 : W := mkw 0xa830215f7d1444dd 0xe3a0007fff0000ff

def z159 : W := mkw 0x0004c60000000000 0x0000e78000000000

def z160 : W := mkw 0x400214102220220a 0xe7f09400e30223ff

def z161 : W := mkw 0x40000008001000aa 0xe3800000000000ff

def z162 : W := mkw 0x0040000000cb0000 0x1010000000ffc000

def z163 : W := mkw 0xa1a96bc75d04cd55 0xfff1ff87ff0fffff

def z164 : W := mkw 0x200021824900c911 0x7561ff87ff03c333

def z165 : W := mkw 0x802b185534040444 0x8aff187f3c0c3ccc

def z166 : W := mkw 0x02494a8000899900 0x18016b80000ddc00

def z167 : W := mkw 0x04c4e02ac05340b0 0x137ee078c0f3c0f0

def z168 : W := mkw 0x05fdeb6fd9df40f0 0x137febffdcffc0f0

def z169 : W := mkw 0x0000008000008900 0x1400e7800003c300

def z170 : W := mkw 0x8830005d341404cc 0x8af1187f3c0c3ccc

def z171 : W := mkw 0x02069e800062bb00 0x0c5e9f8000f23f00

def z172 : W := mkw 0x2000018009008901 0x6400078003000303

def z173 : W := mkw 0x44dde46fc2df42f2 0x777fe47fc3ffc3f3

def z174 : W := mkw 0x84dde06fc4df44f4 0x9bfff87ffcfffcfc

def z175 : W := mkw 0xa810008904bcfddd 0xff90000000ffffff

def z176 : W := mkw 0x0000000000a83000 0x0810000000fc3c00

def z177 : W := mkw 0xa00021034d044455 0xe3e1ff87ff0000ff

def z178 : W := mkw 0xe00021bbef14cdff 0xfff1ffffff0fffff

def z179 : W := mkw 0x8000008104048d44 0x9ef1ff873c0fffcc

def z180 : W := mkw 0x024fde0000eb3200 0x105fe00000ffc000

def z181 : W := mkw 0xa00000810404cd55 0xffd1ff80000fffff

def z182 : W := mkw 0x002b185430000000 0x000e007800000000

def z183 : W := mkw 0x8cdde06fc4ff74fc 0x9bffe07fc0fffcfc

def z184 : W := mkw 0x40048438a25202aa 0xe7a08478e30203ff

def z185 : W := mkw 0x45ffff7ffbff62fa 0xf7ffffffffffe3ff

def z186 : W := mkw 0x02494a8000ebbb00 0x1c116b8000ffff00

def z187 : W := mkw 0x8839084d14bc34cc 0x8a9108071cfc3ccc

def z188 : W := mkw 0x024dca8000cb9900 0x185feb8000ffdc00

def z189 : W := mkw 0xe83fbdfffffeffff 0xffffffffffffffff

def z190 : W := mkw 0x000020834004c950 0x1f71ff87c00ffff0

def z191 : W := mkw 0xa00021834d04cd55 0xfba16b87ff0ddcff

def z192 : W := mkw 0x0000000800100080 0x027e007800f000c0

def z193 : W := mkw 0x02021e800020bb00 0x0c001f8000003f00

def z194 : W := mkw 0x03e96bc659899900 0x18016b871c0ddc00

def z195 : W := mkw 0x04fff87ff0df40f0 0x137ff87ffcffc0f0

def z196 : W := mkw 0x01a02176fb000000 0x0061ffffff000000

def z197 : W := mkw 0xacfff9fffdfffdfd 0xffffffffffffffff

def z198 : W := mkw 0x8000000004000404 0x888018003c003c0c

def z199 : W := mkw 0x008de166c9000000 0x006fffffff000000

def z200 : W := mkw 0xa4dde1efcddfcdf5 0xffffffffffffffff

def z201 : W := mkw 0xa2496b834d8ddd55 0x18016b871c0ddc00

def z202 : W := mkw 0x0004a02bc05640f0 0x137fe07fc0ffc0f0

def z203 : W := mkw 0x065fde8900fffbf0 0x1f5fff8000fffff0

def z204 : W := mkw 0x8bffffffffffbfcc 0x9effffffffffffcc

def z205 : W := mkw 0x40021018207222aa 0xe7fe107820f223ff

def z206 : W := mkw 0x8cfb785f74bd74dc 0x9aff787f3cfdfccc

def z207 : W := mkw 0x8a7fdec514efbf44 0x1c5fff871cffff00

def z208 : W := mkw 0x00069430a2000000 0x000e007800000000

def z209 : W := mkw 0x40069430a2420222 0x656e9478e3020333

def z210 : W := mkw 0xa24fff834defff55 0xffffff87ffffffff

def z211 : W := mkw 0x008de066c0000000 0x006fe07fc0000000

def z212 : W := mkw 0x01221f103b000000 0x00001f803f000000

def z213 : W := mkw 0x09bfde7cb2b83088 0x000e007800f00000

def z214 : W := mkw 0x03efffc659ebbb00 0x1c5fff871cffff00

def z215 : W := mkw 0x05dde76fcbdf40f0 0x137fe7ffc3ffc0f0

def z216 : W := mkw 0x01afff7efb302088 0x82fffffffff020cc

def z217 : W := mkw 0x002f9c74b2000000 0x006f9c7fff000000

def z218 : W := mkw 0x00069430a2622200 0x047e9478e3f22300

def z219 : W := mkw 0x024b5e8000a9bb00 0x1c017f80000dff00

def z220 : W := mkw 0x0cffd87cb0fb30a8 0x000e007800f00000

def z221 : W := mkw 0x00cde066c0cb0000 0x107fe07fc0ffc000

def z222 : W := mkw 0x0000200340044050 0x10016007000dc000

def z223 : W := mkw 0x4000040002000202 0x6400040003000303

def z224 : W := mkw 0xa24fff834defff55 0x1c5fff871cffff00

def z225 : W := mkw 0x0000000000622200 0x0410000000f22300

def z226 : W := mkw 0x8a7b18dd34ffbfcc 0x9eff187f3cffffcc

def z227 : W := mkw 0xe000218b4d76efff 0xfff1ff87ffffffff

def z228 : W := mkw 0x04cde022c0cb4030 0x115fe000c0ffc030

def z229 : W := mkw 0x024fde0000eb3200 0x000e000000f00000

def z230 : W := mkw 0x8000000104040444 0x8af118073c0c3ccc

def z231 : W := mkw 0x40069438a27222aa 0xe3ae0078e3f000ff

def z232 : W := mkw 0x0002101820302088 0x000e007800f00000

def z233 : W := mkw 0x04dff47fe2df40f0 0x137ff47fe3ffc0f0

def z234 : W := mkw 0x0002180000203000 0x0800180000003c00

def z235 : W := mkw 0x06dffe6fc0ff72f0 0x137fe07fc0ffc0f0

def z236 : W := mkw 0x00000030a2000000 0x00200078e3000000

def z237 : W := mkw 0x88bff87ff4bc34cc 0x8afff87ffcfc3ccc

def z238 : W := mkw 0x04dde06ec0db00a0 0x006fe07fc0f00000

def z239 : W := mkw 0x01a96b4659000000 0x00016b871c000000

def z240 : W := mkw 0x00069430a2000000 0xe7fe9478e30223ff

def z241 : W := mkw 0x06dffeefc0fffbf0 0x1f7fffffc0fffff0

def z242 : W := mkw 0x0006940000622200 0x000e000000f00000

def z243 : W := mkw 0x400fde38a27222aa 0xe7fffff8e3f223ff

def z244 : W := mkw 0x40069438a27222aa 0xe79e007800f223ff

def z245 : W := mkw 0x01efff76fbcb0000 0x107fffffffffc000

def z246 : W := mkw 0x0000200240004010 0x1100e000c003c030

def z247 : W := mkw 0x8019004d049c04c4 0x8aff187f3cfc3ccc

def z248 : W := mkw 0x8812101924bc34cc 0x8afe107820fc3ccc

def z249 : W := mkw 0x0000000000000000 0xe7900000000223ff

def z250 : W := mkw 0x0000210249000000 0x0000e780c3000000

def z251 : W := mkw 0x8a5fde8904ffbfcc 0x9edfff8000ffffcc

def z252 : W := mkw 0x0000000000000000 0x08511800000c3c00

def z253 : W := mkw 0x018fff22cb000000 0x004fff80c3000000

def z254 : W := mkw 0x04802022c0004030 0x01000000c0000030

def z255 : W := mkw 0x882000103400040c 0x808000003c00000c

def z256 : W := mkw 0x04dde06fc0df40f0 0xf7fff47fe3ffe3ff

def z257 : W := mkw 0xa02b39d77d04cd55 0xffffffffff0fffff

def z258 : W := mkw 0x0000200340044050 0xf7f1f407e30fe3ff

def z259 : W := mkw 0x01ab7f567b000000 0x00017f873f000000

def z260 : W := mkw 0x40048428825202a2 0x677e8478c3f203f3

def z261 : W := mkw 0x81afff77ff040444 0x8affffffff0c3ccc

def z262 : W := mkw 0x44569439a2ff62fa 0xf7fe9478e3ffe3ff

def z263 : W := mkw 0x03efff76fbeb3200 0x006ffffffff00000

def z264 : W := mkw 0x04ddc06c80db00a0 0x105fe07800ffc000

def z265 : W := mkw 0xe4dff5ffefffefff 0xffffffffffffffff

def z266 : W := mkw 0xa4dde16fcddf44f5 0xf3ffe07fffffc0ff

def z267 : W := mkw 0x03cfffa2cbebbb00 0x1c5fff80c3ffff00

def z268 : W := mkw 0x012fdf103b000000 0x004fff803f000000

def z269 : W := mkw 0xc836947db67626ee 0xe7fe947ffff223ff

def z270 : W := mkw 0x8a7fde5d34ff36cc 0x8aff187f3cfc3ccc

def z271 : W := mkw 0xa83b395f7dbc74dd 0xebff187ffffc3cff

def z272 : W := mkw 0x8cfde86fd4df54f4 0x1b7fe87fdcffdcf0

def z273 : W := mkw 0x05fde17ffbdf40f0 0x137fe07fffffc0f0

def z274 : W := mkw 0xa00021834d04cd55 0xff90e780c30fffff

def z275 : W := mkw 0x40069438a27222aa 0x006e9478e3f00000

def z276 : W := mkw 0xa2021f800d20bf05 0xec801f803f003f0f

def z277 : W := mkw 0x04dde16fc9df40f0 0x137fffffffffc0f0

def z278 : W := mkw 0x04ddc06d80df40f0 0x131e007800ffc0f0

def z279 : W := mkw 0x8832185d343434cc 0x8aa0187f3c003ccc

def z280 : W := mkw 0x8a50008904ffbfcc 0x9e90000000ffffcc

def z281 : W := mkw 0x0006940000622200 0xe7fe9400e3f223ff

def z282 : W := mkw 0x483f9c7cb2fa32aa 0xe7fe9478e3f223ff

def z283 : W := mkw 0x0000000800302088 0x8290000000f020cc

def z284 : W := mkw 0x004dc00000cb0000 0x000e000000f00000

def z285 : W := mkw 0x0000000000000000 0x03708000c00200f0

def z286 : W := mkw 0x06dfde6c80fb32a0 0x000e007800f00000

def z287 : W := mkw 0x89bfff77ff8c1444 0x086fffffff0c1c00

def z288 : W := mkw 0x0000210349044050 0x1371ff87ff0fc0f0

def z289 : W := mkw 0x42021e902220bb0a 0xec801f8023003f0f

def z290 : W := mkw 0x883b395f7dbc34cc 0x8afffffffffc3ccc

def z291 : W := mkw 0x400694b8a272abaa 0xfffffff8e3ffffff

def z292 : W := mkw 0xa240008104efff55 0xff90000000ffffff

def z293 : W := mkw 0x002b185430a83000 0x087f187f3cfc3c00

def z294 : W := mkw 0x883f9c7db6bc34cc 0x8aff9c7ffffc3ccc

def z295 : W := mkw 0x88100001048c1444 0x08000000000c1c00

def z296 : W := mkw 0x0494a06fc05640f0 0x037e807fc0f200f0

def z297 : W := mkw 0x0000001820100088 0x82a00078200000cc

def z298 : W := mkw 0xa450008904dfcdf5 0xff90000000ffffff

def z299 : W := mkw 0x0650008900fffbf0 0x1f10000000fffff0

def z300 : W := mkw 0x4246d6b8a273abaa 0xf7fef7f8e3f3e3ff

def z301 : W := mkw 0x04d0206fc0df40f0 0x1330007fc0ffc0f0

def z302 : W := mkw 0x400694102262220a 0xe4de940023f2230f

def z303 : W := mkw 0x04dff46fc0ff62f0 0x177ff47fc0ffe3f0

def z304 : W := mkw 0x0000000000000000 0xe3a00000e30000ff

def z305 : W := mkw 0x0009004400000000 0x006f007f00000000

def z306 : W := mkw 0xa184e7a3cf04cd55 0xfff1ff87ff0fffff

def z307 : W := mkw 0x0019004c00980080 0x000e007800f00000

def z308 : W := mkw 0x018de766cb000000 0x006fe7ffc3000000

def z309 : W := mkw 0xa00021834d04cd55 0xefa01f87ff003fff

def z310 : W := mkw 0xa83b39df7dbcfddd 0x9aff7bff3cfdfccc

def z311 : W := mkw 0x0244c68000ebbb00 0x1c10e78000ffff00

def z312 : W := mkw 0xa00021834d04cd55 0x1c51ff871c0fff00

def z313 : W := mkw 0x4004842082420222 0x0000000000000000

def z314 : W := mkw 0x04ddc06c80db00a0 0x037e8078c0f200f0

def z315 : W := mkw 0xa1221f903f008d05 0xec801f803f003f0f

def z316 : W := mkw 0x083b185c30b83088 0x006f187f3cf00000

def z317 : W := mkw 0x01a6ff32fb000000 0x0000ff80ff000000

def z318 : W := mkw 0x002b395679000000 0x006fffffff000000

def z319 : W := mkw 0x0004800000420000 0x005e800000f20000

def z320 : W := mkw 0x42069eb8a272bbaa 0xeffe9ff8e3f23fff

def z321 : W := mkw 0x200000800000c911 0x750000000003c333

def z322 : W := mkw 0x883b185d34bc34cc 0x8a9e007800fc3ccc

def z323 : W := mkw 0xa83021df7d14cddd 0xfff1ffffff0fffff

def z324 : W := mkw 0x200021834904c951 0x7771e787c30fc3f3

def z325 : W := mkw 0x824fde8104efbf44 0x9effff873cffffcc

def z326 : W := mkw 0x024fde8000ebbb00 0x140ee78000f3c300

def z327 : W := mkw 0x003b185d309c00c0 0x027f187f3cfc00c0

def z328 : W := mkw 0xa00021834d04cd55 0x1b71eb87dc0fdcf0

def z329 : W := mkw 0x024fde8000438b00 0x144fff800003c300

def z330 : W := mkw 0xa83b18dd34bcfddd 0xffff187f3cffffff

def z331 : W := mkw 0x05c4e722cb434030 0x1100e780c303c030

def z332 : W := mkw 0x2000210249004011 0x61000000c3000033

def z333 : W := mkw 0x40069430a262222a 0xe5809400e302233f

def z334 : W := mkw 0xa24fdf800debbf05 0xfcdfff803fffff0f

def z335 : W := mkw 0x400214102220220a 0x0000000000000000

def z336 : W := mkw 0x0000210249000000 0x00200007ff000000

def z337 : W := mkw 0x0a7fde5c30fb3288 0x000e007800f00000

def z338 : W := mkw 0x4004842082420222 0xe7f09400e30223ff

def z339 : W := mkw 0xa00000810404cd55 0xfff09400e30fffff

def z340 : W := mkw 0xc83b185d34fe36ee 0xefff187f3cfe3fff

def z341 : W := mkw 0x8a6fde9034ebbf0c 0x9cdfff803cffff0c

def z342 : W := mkw 0x04d9604f409d40d0 0x127f607f00fdc0c0

def z343 : W := mkw 0x0006b532eb000000 0x006fffffff000000

def z344 : W := mkw 0x89bb397fffbc34cc 0x8aff187ffffc3ccc

def z345 : W := mkw 0x002b185c30302088 0x82ff187f3cf020cc

def z346 : W := mkw 0x424fde38a2fb32aa 0x000e007800f00000

def z347 : W := mkw 0x01a6b576fb000000 0x006e947fff000000

def z348 : W := mkw 0x001d806d80de00e0 0x037f807fc0fe00f0

def z349 : W := mkw 0x40069438a27222aa 0x000e007800f00000

def z350 : W := mkw 0x0000210249000000 0x00016b871c000000

def z351 : W := mkw 0x0000200240000000 0x0061e007c0000000

def z352 : W := mkw 0x0004802080000000 0x006e8078c0000000

def z353 : W := mkw 0x002fde5430000000 0x006fffff3c000000

def z354 : W := mkw 0x41afff7efb7222aa 0x006ffffffff00000

def z355 : W := mkw 0x402f9c7cb27222aa 0xe7ff9c7ffff223ff

def z356 : W := mkw 0xc83f9c7db6fe36ee 0x8aff187f3cfc3ccc

def z357 : W := mkw 0x01ab7b5679000000 0x006f7bff3c000000

def z358 : W := mkw 0x4006b53aeb7222aa 0xe7fffffffff223ff

def z359 : W := mkw 0xe24fffbbefffffff 0xffffffffffffffff

def z360 : W := mkw 0x024fde0000eb3200 0x085f180000fc3c00

def z361 : W := mkw 0x00000008005200a0 0x0310000000f200f0

def z362 : W := mkw 0x04dff07fe0ff60f8 0x93fff07fe0ffe0fc

def z363 : W := mkw 0x01afde74b2000000 0x006f187f3c000000

def z364 : W := mkw 0x000b180000a83000 0x000e000000f00000

def z365 : W := mkw 0x424fdea082ebbb22 0x7d5fff80c3ffff33

def z366 : W := mkw 0x0cfff87ff0ff70f8 0x137fe07fc0ffc0f0

def z367 : W := mkw 0x40069408007222aa 0xe7de940000f223ff

def z368 : W := mkw 0x40069438a27222aa 0x037e8078c0f200f0

def z369 : W := mkw 0x8000000104040444 0x080108071c0c1c00

def z370 : W := mkw 0x07fffffffbfffbf0 0x1f7ffffffffffff0

def z371 : W := mkw 0x0010004d001400c0 0x0220007f000000c0

def z372 : W := mkw 0x04dff86fc0ff70f0 0x1b7ff87fc0fffcf0

def z373 : W := mkw 0x0246de800063bb00 0x1c00ff800003ff00

def z374 : W := mkw 0x06dfdeec80fbbba0 0x1c5ffff800ffff00

def z375 : W := mkw 0x8cffd87db4ff34ec 0x8aff187f3cfc3ccc

def z376 : W := mkw 0x024b5a8000a9b900 0x185f7b8000fdfc00

def z377 : W := mkw 0x0246948000ebbb00 0x1c5e940000ffff00

def z378 : W := mkw 0x01afff77fb044050 0x137fffffff0fc0f0

def z379 : W := mkw 0x41a6b57efb7222aa 0xe7fe947ffff223ff

def z380 : W := mkw 0x0009000000880000 0x005f000000fc0000

def z381 : W := mkw 0x0000210249000000 0xe7f1ff87ff0223ff

def z382 : W := mkw 0x40048428827222aa 0xe7908400c3f223ff

def z383 : W := mkw 0x40048028807222aa 0xe7fe8078c0f223ff

def z384 : W := mkw 0xa244e7834d47cf55 0xfff1ff87ff0fffff

def z385 : W := mkw 0x44c4e422c2434232 0x7500e400c303c333

def z386 : W := mkw 0xa006b5b3ef04cd55 0xffffffffff0fffff

def z387 : W := mkw 0x000fde0000a83000 0x085fff8000fc3c00

def z388 : W := mkw 0xccfffc7ff6ff76fe 0xfffffc7fffffffff

def z389 : W := mkw 0x40021418227222aa 0xe790140023f223ff

def z390 : W := mkw 0x05bfff7ffb1440f0 0x036fffffff0000f0

def z391 : W := mkw 0x0009080000881000 0x08010800000c1c00

def z392 : W := mkw 0x21affff6fb00c911 0x756fffffff03c333

def z393 : W := mkw 0x008de067c0044050 0x137fe07fc00fc0f0

def z394 : W := mkw 0x4000002082000022 0x61000000c3000033

def z395 : W := mkw 0x8a794ac5148d9d44 0x18016b871c0ddc00

def z396 : W := mkw 0x024fde8000ebbb00 0xffffff80e3ffffff

def z397 : W := mkw 0xa24021834defff55 0xfff1ff87ffffffff

def z398 : W := mkw 0x4450000900ff62fa 0xf790000000ffe3ff

def z399 : W := mkw 0x0246d6800063ab00 0x145ef78000f3e300

def z400 : W := mkw 0xa450218b4ddfcdf5 0xfff1ff87ffffffff

def z401 : W := mkw 0xa00021034d044455 0xebf11807ff0c3cff

def z402 : W := mkw 0x40000038a27222aa 0xe7b00078e3f223ff

def z403 : W := mkw 0x4006942082622222 0x655e9400c3f22333

def z404 : W := mkw 0x012b1f543b000000 0x006f1fff3f000000

def z405 : W := mkw 0x04dde06ec0db40b0 0x110ee078c0f3c030

def z406 : W := mkw 0xa83929c75d8cdd55 0xfff1ff87ff0fffff

def z407 : W := mkw 0xa9bfffffffbcfddd 0xffffffffffffffff

def z408 : W := mkw 0xc8169439a6fe36ee 0xeffe9478e3fe3fff

def z409 : W := mkw 0x200021824900c911 0x7d51ff80c30fff33

def z410 : W := mkw 0x8cbb387ff4bc74fc 0x8bff187ffcfc3cfc

def z411 : W := mkw 0x00048028805200a0 0xe7fe9478e3f223ff

def z412 : W := mkw 0xa00021834d04cd55 0xf7a0e787ff03c3ff

def z413 : W := mkw 0x01a96b76fb000000 0x00216bffff000000

def z414 : W := mkw 0x06dde6efc0dfcbf0 0x177fe7ffc0ffc3f0

def z415 : W := mkw 0x024fdeb0a2ebbb00 0x1c7ffff8e3ffff00

def z416 : W := mkw 0xc9bfff7ffffe36ee 0xeffffffffffe3fff

def z417 : W := mkw 0xa00001810d048d45 0xeef11f873f0c3fcf

def z418 : W := mkw 0x88100009041404cc 0x82800000000000cc

def z419 : W := mkw 0x0499206fc09c40f0 0x037f007fc0fc00f0

def z420 : W := mkw 0x0240000000eb3200 0x0000000000f00000

def z421 : W := mkw 0x04dde067c08d4050 0x106fe07fc00dc000

def z422 : W := mkw 0x0044c00000430000 0x1000e0000003c000

def z423 : W := mkw 0xa006b5834d66ef55 0xffffff87ffffffff

def z424 : W := mkw 0x01bfff7ffb9c00c0 0x027ffffffffc00c0

def z425 : W := mkw 0xc830007db61404ee 0xe3a0007fff0000ff

def z426 : W := mkw 0x000b180000000000 0x004f180000000000

def z427 : W := mkw 0x045dc00900df40f0 0x135fe00000ffc0f0

def z428 : W := mkw 0x000fde0000622200 0x045fff8000f22300

def z429 : W := mkw 0x883b18dd34bcbdcc 0x9effffff3cffffcc

def z430 : W := mkw 0x04d4e02bc0df40f0 0x1310e000c0ffc0f0

def z431 : W := mkw 0x05ffff77fb8d4050 0x106fffffff0dc000

def z432 : W := mkw 0xa4dde1efcddfcdf5 0x1b7febffdcffdcf0

def z433 : W := mkw 0x46dffeffe2fffbfa 0xffffffffe3ffffff

def z434 : W := mkw 0x0839084410881000 0x0000000000000000

def z435 : W := mkw 0x40069438a27222aa 0x650e8478c3f20333

def z436 : W := mkw 0x00100009009c00c0 0x0210000000fc00c0

def z437 : W := mkw 0x0000000100040040 0x02710007000c00c0

def z438 : W := mkw 0xe00215902f20af0f 0xec801f803f003f0f

def z439 : W := mkw 0x880000000420340c 0x8880000000003c0c

def z440 : W := mkw 0x41afde7cb27222aa 0xe7fe9478e3f223ff

def z441 : W := mkw 0xa04de1834dcfcd55 0xffffff87ffffffff

def z442 : W := mkw 0x000fde30a2000000 0x006ffff8e3000000

def z443 : W := mkw 0x01afdf74bb000000 0x000e1ff83f000000

def z444 : W := mkw 0x01afde74b2000000 0x006e9478e3000000

def z445 : W := mkw 0x00094a0000000000 0x00016b8000000000

def z446 : W := mkw 0x8830005d34bc34cc 0x8ab0007f3cfc3ccc

def z447 : W := mkw 0x4186f73aeb7222aa 0xe7fef7f8e3f223ff

def z448 : W := mkw 0x43effffefbfbbbaa 0xffffffffffffffff

def z449 : W := mkw 0x01a94a4410000000 0x0000000000000000

def z450 : W := mkw 0x06d96ac7408dd950 0x18016b87000ddc00

def z451 : W := mkw 0x0006941820722288 0x86fe947820f223cc

def z452 : W := mkw 0x024fde0000eb3200 0x045e940000f22300

def z453 : W := mkw 0x40069430a220220a 0xe4ee9478e300230f

def z454 : W := mkw 0x00069438a2302088 0x82fe9478e3f020cc

def z455 : W := mkw 0x01afde74b2000000 0x004ffff800000000

def z456 : W := mkw 0xa01921cf4d9ccdd5 0xffffffffffffffff

def z457 : W := mkw 0xe00694b9a676efff 0xfffe9478e3ffffff

def z458 : W := mkw 0x0244c60000430200 0x0000000000000000

def z459 : W := mkw 0x06dffec740effb50 0x1c5fff8700ffff00

def z460 : W := mkw 0x04500001008d4050 0x10000000000dc000

def z461 : W := mkw 0x03efdef4b2ebbb00 0x1c5ffff800ffff00

def z462 : W := mkw 0x04dde04740cf4050 0x105fe00700ffc000

def z463 : W := mkw 0x6006b5baeb72ebbb 0xf7fef7f8e3f3e3ff

def z464 : W := mkw 0x40069438a21000aa 0xe3ee9478e30000ff

def z465 : W := mkw 0x03effff6fb899900 0x186fffffff0ddc00

def z466 : W := mkw 0x41221f103b20220a 0xe4801f803f00230f

def z467 : W := mkw 0x8000000104040444 0x8a900000000c3ccc

def z468 : W := mkw 0x03effff6fb438b00 0x146fffffff03c300

def z469 : W := mkw 0xa490216fcd1444f5 0xe3a0007fff0000ff

def z470 : W := mkw 0x0000008000008900 0x18016b80000ddc00

def z471 : W := mkw 0x883fde5d34bc34cc 0x8affffff3cfc3ccc

def z472 : W := mkw 0x024fde0000eb3200 0x004fff8000f00000

def z473 : W := mkw 0x05b0217ffb1440f0 0x0320007fff0000f0

def z474 : W := mkw 0xa4d961c74d8dcd55 0xfff1ff87ff0fffff

def z475 : W := mkw 0x0184c62082000000 0x0000000000000000

def z476 : W := mkw 0x04c4e023c0474070 0x1371e007c00fc0f0

def z477 : W := mkw 0x0440000000434030 0x110000000003c030

def z478 : W := mkw 0xa00021834d04cd55 0xff916b871c0fffff

def z479 : W := mkw 0x05ffff7efbdb00a0 0x006ffffffff00000

def z480 : W := mkw 0x8839005d349c04cc 0x82ff007f3cfc00cc

def z481 : W := mkw 0x00021e0000000000 0x00001f8000000000

def z482 : W := mkw 0x0049400000890000 0x10016000000dc000

def z483 : W := mkw 0x0490204740044050 0x0000000700000000

def z484 : W := mkw 0x06ddeaefc0dfd9f0 0x1b7febffc0ffdcf0

def z485 : W := mkw 0xaa7fffdf7dffffdd 0xffffffffffffffff

def z486 : W := mkw 0x024fde8000ebbb00 0x0c0e1f8000f03f00

def z487 : W := mkw 0x0022181030000000 0x000018003c000000

def z488 : W := mkw 0x4184e722cb420222 0x6500e780c3020333

def z489 : W := mkw 0x02021e0000203200 0x0000000000000000

def z490 : W := mkw 0x8820080014001404 0x080008001c001c00

def z491 : W := mkw 0x8819004d04bc34cc 0x8aff007f00fc3ccc

def z492 : W := mkw 0x024dce8000cb9b00 0x1c01ef80000fdf00

def z493 : W := mkw 0x02000a8000009900 0x08000b8000001c00

def z494 : W := mkw 0xa00001800d008d05 0xeff09f80ff023fff

def z495 : W := mkw 0x89b96b475d8c1444 0x08016b871c0c1c00

def z496 : W := mkw 0xa1a96bc75d04cd55 0x18016b871c0ddc00

def z497 : W := mkw 0xa1a02177ff044455 0xe3a0007fff0000ff

def z498 : W := mkw 0xa00001800d008d05 0x08000b801c001c00

def z499 : W := mkw 0x0490006c801000a0 0x0000007800000000

def z500 : W := mkw 0x0000008000008900 0xfff1ff80e30fffff

def z501 : W := mkw 0x04d9404400890000 0x0000000000000000

def z502 : W := mkw 0x02421e8000ebbb00 0x1c101f8000ffff00

def z503 : W := mkw 0x883b1855348c1444 0x086f187f3c0c1c00

def z504 : W := mkw 0xa00021034d044455 0xf3f1e007ff0fc0ff

def z505 : W := mkw 0x882b181034a8340c 0x88df18003cfc3c0c

def z506 : W := mkw 0xa1affff6ff008d05 0xecefffffff003f0f

def z507 : W := mkw 0x0004802080420020 0x01008000c0020030

def z508 : W := mkw 0x400214182230228a 0xe6fe147823f023cf

def z509 : W := mkw 0x00802066c0000000 0x0020007fc0000000

def z510 : W := mkw 0x40000008007222aa 0xe7f09400e3f223ff

def z511 : W := mkw 0x44dfd47ca2fb22aa 0x000e007800f00000

def z512 : W := mkw 0xa00000810404cd55 0x18000000000ddc00

def z513 : W := mkw 0x44c6f43ae27362ba 0xf7fef478e3f3e3ff

def z514 : W := mkw 0x024dc68000cb8b00 0x145fe78000ffc300

def z515 : W := mkw 0x424fde8800fbbbaa 0xffdfff8000ffffff

def z516 : W := mkw 0x89bfde7db6bc34cc 0x8aff187f3cfc3ccc

def z517 : W := mkw 0x06c4e6a2c043cb30 0x1500e780c003c330

def z518 : W := mkw 0x424694b8a2fbbbaa 0xfffe9478e3ffffff

def z519 : W := mkw 0xa000008004008d05 0xec80000000003f0f

def z520 : W := mkw 0xc83b187db6bc34ee 0xebff187ffffc3cff

def z521 : W := mkw 0x00069438a25200a0 0x037e9478e3f200f0

def z522 : W := mkw 0xa00021824d008d05 0xece1ff87ff003f0f

def z523 : W := mkw 0x4496b47fe27662fa 0xe7fe947fe3f223ff

def z524 : W := mkw 0x0000218249008900 0x1c71ff87ff0fff00

def z525 : W := mkw 0x0020005430000000 0x0020007f3c000000

def z526 : W := mkw 0x020000800020bb00 0x0c00000000003f00

def z527 : W := mkw 0x89221f103f20340c 0x88801f803f003c0c

def z528 : W := mkw 0xa00000810404cd55 0xfff118073c0fffff

def z529 : W := mkw 0xa83929c75d8cdd55 0x18016b871c0ddc00

def z530 : W := mkw 0x40021438a23022aa 0xe7a01478e30023ff

def z531 : W := mkw 0x887fd85d34ff34cc 0x9afff87f3cfffccc

def z532 : W := mkw 0x00190045008c0040 0x00010007000c0000

def z533 : W := mkw 0x06cffea2c0ebfb30 0x1d5fff80c0ffff30

def z534 : W := mkw 0xa00021834d04cd55 0x7d01ef87df0fdf33

def z535 : W := mkw 0x026fded430ebbb00 0x1c7fffff3cffff00

def z536 : W := mkw 0x01afff4659000000 0x004fff871c000000

def z537 : W := mkw 0x000f9c0000ea3200 0x0c5f9c0000fe3f00

def z538 : W := mkw 0xa2023f834d24ff55 0xfff1ff87ff0fffff

def z539 : W := mkw 0x04c0600240014010 0x100060000001c000

def z540 : W := mkw 0x00069428807222a0 0x077e9478c0f223f0

def z541 : W := mkw 0x004fde0000cb0000 0x105fff8000ffc000

def z542 : W := mkw 0x0002141022000000 0x0000140023000000

def z543 : W := mkw 0x01221e1032000000 0x0000000000000000

def z544 : W := mkw 0x8000000104040444 0x82a000073c0000cc

def z545 : W := mkw 0x0822181030203008 0x0000000000000000

def z546 : W := mkw 0x41afff7efb1000aa 0xe3efffffff0000ff

def z547 : W := mkw 0xc8221c103620360e 0xec801c003f003f0f

def z548 : W := mkw 0x004de00340cf4050 0x137fe007c0ffc0f0

def z549 : W := mkw 0x200021824900c911 0x100063800001c000

def z550 : W := mkw 0x0180630249000000 0x0000638000000000

def z551 : W := mkw 0xa2496b834d8ddd55 0xfff1ff87ff0fffff

def z552 : W := mkw 0x00000028801000a0 0x03200078c00000f0

def z553 : W := mkw 0x0244c68000438b00 0x1c51ff80000fff00

def z554 : W := mkw 0x01a96b4659000000 0x0061ff87ff000000

def z555 : W := mkw 0x012001103b000000 0x000000003f000000

def z556 : W := mkw 0x05fffe7ff2df40f0 0x137fe07fc0ffc0f0

def z557 : W := mkw 0x0002140000202200 0x0400140000002300

def z558 : W := mkw 0xa004a1abcd56cdf5 0xffffffffffffffff

def z559 : W := mkw 0x020fde800020bb00 0x0c4fff8000003f00

def z560 : W := mkw 0x883b185d34bc34cc 0x82ae007f3cf000cc

def z561 : W := mkw 0xa1223f937f04cd55 0xfff1ff87ff0fffff

def z562 : W := mkw 0x000fde0000000000 0x000e000000000000

def z563 : W := mkw 0x2184e7a2cb00c911 0x7500e780c303c333

def z564 : W := mkw 0x02494a0000891000 0x0000000000000000

def z565 : W := mkw 0x883b385f74bc74dc 0x9bfff87ffcfffcfc

def z566 : W := mkw 0x200021824900c911 0xf7f0f780e303e3ff

def z567 : W := mkw 0xe004a5a3cf46cf77 0xfff1ff87ff0fffff

def z568 : W := mkw 0x0000008000008900 0x1c100000000fff00

def z569 : W := mkw 0x0a7fdedc30fbbb88 0x1c5ffff800ffff00

def z570 : W := mkw 0x0000008000008900 0x0c001f8000003f00

def z571 : W := mkw 0x8a7b5add34bdbdcc 0x9aff7bff3cfdfccc

def z572 : W := mkw 0xa00fff834d04cd55 0xffffff87ff0fffff

def z573 : W := mkw 0x049de06fc01440f0 0x036fe07fc00000f0

def z574 : W := mkw 0x0000000000000000 0x006118073c000000

def z575 : W := mkw 0x02021e800020bb00 0x1c51ff80000fff00

def z576 : W := mkw 0x0184e722cb000000 0x0061ff87ff000000

def z577 : W := mkw 0x00048028805200a0 0x000e007800f00000

def z578 : W := mkw 0x8839084d149c14c4 0x0a7f087f1cfc1cc0

def z579 : W := mkw 0x4000000000420222 0x6500000000020333

def z580 : W := mkw 0xa49021efcd14cdf5 0xfff1ffffff0fffff

def z581 : W := mkw 0x01ab3976fb000000 0x006f187fff000000

def z582 : W := mkw 0xa00021034d044455 0xe7f09407ff0223ff

def z583 : W := mkw 0x44dff47fe2ff62fa 0x137fe07fc0ffc0f0

def z584 : W := mkw 0x05ffde7cb2db00a0 0x000e007800f00000

def z585 : W := mkw 0x8cb0207ff41444fc 0x83a0007ffc0000fc

def z586 : W := mkw 0x000dc00000000000 0x004fe00000000000

def z587 : W := mkw 0x04cde066c0434030 0x116fe07fc003c030

def z588 : W := mkw 0x8832105d343424cc 0x82fe107f3cf020cc

def z589 : W := mkw 0xa00021834d04cd55 0xffb00007ff0fffff

def z590 : W := mkw 0x0450200b40df40f0 0x1371e007c0ffc0f0

def z591 : W := mkw 0x40000038a21000aa 0xe7f09478e30223ff

def z592 : W := mkw 0x882218183430348c 0x8afe18783cf03ccc

def z593 : W := mkw 0x083b185d30bc30c8 0x027f007f00fc00c0

def z594 : W := mkw 0x000694800062ab00 0x1c5fff8000ffff00

def z595 : W := mkw 0x04100009001440f0 0x03000000000000f0

def z596 : W := mkw 0x44dde07fe2df40fa 0xf3ffe07fe3ffc0ff

def z597 : W := mkw 0x483f9c7cb2fa32aa 0x000e007800f00000

def z598 : W := mkw 0xa5ffffffffdfcdf5 0xffffffffffffffff

def z599 : W := mkw 0x404fd438a2fb22aa 0xf7fff478e3ffe3ff

def z600 : W := mkw 0x8839085d349c14cc 0x8aa1087f3c0c1ccc

def z601 : W := mkw 0xa1a021f7ff04cd55 0xfff1ffffff0fffff

def z602 : W := mkw 0x0000000000000000 0x0450940000022300

def z603 : W := mkw 0xa00021834d04cd55 0x9af17b873c0dfccc

def z604 : W := mkw 0xa24fde8104efff55 0xffdfff8000ffffff

def z605 : W := mkw 0x004fd40000eb2200 0x145ff40000ffe300

def z606 : W := mkw 0x02cffee6c0ebbb00 0x1c7fffffc0ffff00

def z607 : W := mkw 0xa00001810d04cd55 0xff901f803f0fffff

def z608 : W := mkw 0xe1afffffff76efff 0xffffffffffffffff

def z609 : W := mkw 0x04d4e06fc05740f0 0x1320e07fc003c0f0

def z610 : W := mkw 0xa82239937d24fd5d 0xfff1ff87ff0fffff

def z611 : W := mkw 0x424fdeb8a2fbbbaa 0x1c5ffff800ffff00

def z612 : W := mkw 0x001b105d20bc20c8 0x82ff107f20fc20cc

def z613 : W := mkw 0xa08de1e7cd04cd55 0xffffffffff0fffff

def z614 : W := mkw 0x882b18543420340c 0x88ef187f3c003c0c

def z615 : W := mkw 0x4240008800fbbbaa 0xff90000000ffffff

def z616 : W := mkw 0x89bfff7fff1404cc 0x82efffffff0000cc

def z617 : W := mkw 0x401f947da2fe22ea 0xe7ff947fe3fe23ff

def z618 : W := mkw 0x0006940000000000 0x004e940000000000

def z619 : W := mkw 0x400f9c38a2fa32aa 0xefff9c78e3fe3fff

def z620 : W := mkw 0x0000000000000000 0xe48014002300230f

def z621 : W := mkw 0x88390845148c1444 0x8af118073c0c3ccc

def z622 : W := mkw 0x8830004514040444 0x000000071c000000

def z623 : W := mkw 0x424fde38a2fb32aa 0xe7fe9478e3f223ff

def z624 : W := mkw 0x40069438a27222aa 0xe48e147823f0230f

def z625 : W := mkw 0x009de06fc09c00c0 0x027fe07fc0fc00c0

def z626 : W := mkw 0xa4dde0efc4dfcdf5 0xffffe07fc0ffffff

def z627 : W := mkw 0x24dde1efc9dfc9f1 0x777fe7ffc3ffc3f3

def z628 : W := mkw 0x40000008007222aa 0x0000000000f00000

def z629 : W := mkw 0xa810218b4dbcfddd 0xfff1ff87ffffffff

def z630 : W := mkw 0x036fdf903bebbb00 0x1c5fff803fffff00

def z631 : W := mkw 0x0000200340044050 0x03200007c00000f0

def z632 : W := mkw 0x881b180904bc34cc 0x8adf180000fc3ccc

def z633 : W := mkw 0x024b188000ebbb00 0x1c5f180000ffff00

def z634 : W := mkw 0x4490207fe21440fa 0xe3a0007fe30000ff

def z635 : W := mkw 0x000b181820b83088 0x8aff187820fc3ccc

def z636 : W := mkw 0x40021038a23020aa 0xe3fe1078e3f020ff

def z637 : W := mkw 0xa1afff77ff044455 0xe3efffffff0000ff

def z638 : W := mkw 0x01223f127b000000 0x0061ff87ff000000

def z639 : W := mkw 0xa000000104044455 0xe3800000000000ff

def z640 : W := mkw 0x01269f30bb000000 0x006e9ff8ff000000

def z641 : W := mkw 0x0240008000899900 0x18000000000ddc00

def z642 : W := mkw 0x01200b0019000000 0x00000b801c000000

def z643 : W := mkw 0x0000010009000000 0x00001f803f000000

def z644 : W := mkw 0x8dffff7fffff74fc 0x9bfffffffffffcfc

def z645 : W := mkw 0x0000000000000000 0x00609400e3000000

def z646 : W := mkw 0x0810000800b83088 0x0000000000f00000

def z647 : W := mkw 0xa00001000d000405 0xe08000003f00000f

def z648 : W := mkw 0xa00021834d04cd55 0xfc817f873f0dff0f

def z649 : W := mkw 0x8000000104040444 0xeff19c07ff0e3fff

def z650 : W := mkw 0x41a0217efb1000aa 0xe3a0007fff0000ff

def z651 : W := mkw 0x8cf96847548d5454 0x180168071c0ddc00

def z652 : W := mkw 0x01afff76fb000000 0x000ee7f8c3000000

def z653 : W := mkw 0x800021034d040444 0x8af1ff87ff0c3ccc

def z654 : W := mkw 0x0000000000000000 0x1051e000000fc000

def z655 : W := mkw 0x0000000000000000 0x0041ff8000000000

def z656 : W := mkw 0x89bb7b5f7dbc34cc 0x8aff7bff3cfc3ccc

def z657 : W := mkw 0xa00001800d008d05 0xfcd1ff803f0fff0f

def z658 : W := mkw 0xc8269c38b67236ae 0xeffe9c78fff23fff

def z659 : W := mkw 0x02494a8000899900 0x1c51ff80000fff00

def z660 : W := mkw 0x024fde8000ebbb00 0x1c1e000000ffff00

def z661 : W := mkw 0x0830005c30100088 0x0000007800000000

def z662 : W := mkw 0x2244e7824943cb11 0x7500e780c303c333

def z663 : W := mkw 0x04dde067c0cf4070 0x1101e007c00fc030

def z664 : W := mkw 0xa00021834d04cd55 0x1861ff87ff0ddc00

def z665 : W := mkw 0xa002319b6d34eddd 0xffffffffffffffff

def z666 : W := mkw 0x03efde74b2eb3200 0x000e007800f00000

def z667 : W := mkw 0x44dde06fc0ff62fa 0xf7ffe07fc0ffe3ff

def z668 : W := mkw 0x8c7b185d34ff74fc 0x9bff187f3cfffcfc

def z669 : W := mkw 0x0240428000018900 0x100063800001c000

def z670 : W := mkw 0x000fff0249000000 0x006fff87ff000000

def z671 : W := mkw 0x01afff7efb5200a0 0x037ffffffff200f0

def z672 : W := mkw 0x008ffe66c0000000 0x006fffffc0000000

def z673 : W := mkw 0xe00235936f24ef5f 0xfff1ff87ff0fffff

def z674 : W := mkw 0x00aff876f0000000 0x006ff87ffc000000

def z675 : W := mkw 0x04dde0efc0dfc9f0 0x1f7fffffc0fffff0

def z676 : W := mkw 0x083b185c30b83088 0x085f187800fc3c00

def z677 : W := mkw 0x020b1e8000a8bb00 0x0c5f1f8000fc3f00

def z678 : W := mkw 0x083b185c30b83088 0x82fe107820f020cc

def z679 : W := mkw 0x224fff8249ebfb11 0x7d5fff80c3ffff33

def z680 : W := mkw 0x89b0217fff1404cc 0x82a0007fff0000cc

def z681 : W := mkw 0x04dde06fc0df40f0 0x032e007fc0f000f0

def z682 : W := mkw 0x024fde8000899900 0x184fff80000ddc00

def z683 : W := mkw 0x0002100000202000 0x005e100000f02000

def z684 : W := mkw 0x408ff47ee27222aa 0xe7fff47fe3f223ff

def z685 : W := mkw 0x0029084410000000 0x000108071c000000

def z686 : W := mkw 0x883b185c34b8348c 0x888e18783cf03c0c

def z687 : W := mkw 0x01adef66db000000 0x0001ef87df000000

def z688 : W := mkw 0x01802122cb000000 0x00000000c3000000

def z689 : W := mkw 0x024dc08000ebbb00 0x1c5fe00000ffff00

def z690 : W := mkw 0x883b184514ac3444 0x085f18071cfc3c00

def z691 : W := mkw 0x882218113424344c 0x8af118073c0c3ccc

def z692 : W := mkw 0x0002101020000000 0x006e107820000000

def z693 : W := mkw 0x0186f732eb000000 0x006ef7f8e3000000

def z694 : W := mkw 0xca7fdefdb6ffbfee 0xffffffffffffffff

def z695 : W := mkw 0x883f987db4fe34ec 0x8bff987ffcfe3cfc

def z696 : W := mkw 0x893b1f5d3fbc34cc 0x8aff1fff3ffc3ccc

def z697 : W := mkw 0xe006b53bef7666ff 0xe7fe947ffff223ff

def z698 : W := mkw 0x41269f38bb7222aa 0xe7fe9ff8fff223ff

def z699 : W := mkw 0xc0069439a67626ee 0xefff9c7ffffe3fff

def z700 : W := mkw 0x010007000b000000 0x0000078003000000

def z701 : W := mkw 0x001b184d00bc30c0 0x0a7f187f00fc3cc0

def z702 : W := mkw 0xc810000904fe36ee 0xef90000000fe3fff

def z703 : W := mkw 0x01a00074b2000000 0x0000007800000000

def z704 : W := mkw 0xe00695b8af72afaf 0xeffe9ff8fff23fff

def z705 : W := mkw 0x09bfff7efbb83088 0x006ffffffff00000

def z706 : W := mkw 0xa00021824d00cd15 0xfd80ff80ff03ff3f

def z707 : W := mkw 0x0009008000888900 0x1c5fff8000ffff00

def z708 : W := mkw 0x01afff76fb880000 0x007ffffffffc0000

def z709 : W := mkw 0x024fde8000cb9900 0x185fff8000ffdc00

def z710 : W := mkw 0x024dc68000cb8b00 0x1c5fff8000ffff00

def z711 : W := mkw 0x41269e38b27222aa 0xe7fe9478e3f223ff

def z712 : W := mkw 0x01ab3f76fb000000 0x006f1fffff000000

def z713 : W := mkw 0x00002132eb000000 0x0061ffffff000000

def z714 : W := mkw 0x01a02b76fb000000 0x00200bffff000000

def z715 : W := mkw 0x8994e72bcfbc34cc 0x8a90e780c3fc3ccc

def z716 : W := mkw 0x02021e902020bb08 0x8c801f8020003f0c

def z717 : W := mkw 0x00069438a2302088 0xe7fe9478e3f223ff

def z718 : W := mkw 0xa4dde16fcddf44f5 0xfbfff87ffffffcff

def z719 : W := mkw 0xa9b96bc75d8cdd55 0x18016b871c0ddc00

def z720 : W := mkw 0x01adeb66d9000000 0x006fffffff000000

def z721 : W := mkw 0x001da06fc0de40f0 0x137fe07fc0ffc0f0

def z722 : W := mkw 0x024fde8000ebbb00 0x1c1f6b8000ffff00

def z723 : W := mkw 0xe1a0217fff1444ff 0xe3a0007fff0000ff

def z724 : W := mkw 0x0019004d009c00c0 0x127fe07f00ffc0c0

def z725 : W := mkw 0x801b105d24bc24cc 0x8aff187f3cfc3ccc

def z726 : W := mkw 0x004dc00800db0080 0x127fe07800ffc0c0

def z727 : W := mkw 0x8cdde06fc4df44fc 0x93ffe07fc0ffc0fc

def z728 : W := mkw 0x44dde06fc0df42f2 0x777fe07fc0ffc3f3

def z729 : W := mkw 0x01afff76fb202000 0x007ffffffff02000

def z730 : W := mkw 0x01afff76fb000000 0x000fefffdf000000

def z731 : W := mkw 0x84dde06fc4df44f4 0x1b7fe87fdcffdcf0

def z732 : W := mkw 0x883b185d34bc34cc 0xefff187f3cfe3fff

def z733 : W := mkw 0x03efff76fb430200 0x006fffffff000000

def z734 : W := mkw 0x42494ab8a29999aa 0xfba16bf8e30ddcff

def z735 : W := mkw 0xca50008904ffbfee 0xff90000000ffffff

def z736 : W := mkw 0xa4ddc1ec8ddb8da5 0xec8e1ff83ff03f0f

def z737 : W := mkw 0x05fdef6fdbdf40f0 0x137fefffdfffc0f0

def z738 : W := mkw 0x8ce6f832f463743c 0x9980f800fc03fc3c

def z739 : W := mkw 0x000fde8000a8b900 0x1c5fff8000ffff00

def z740 : W := mkw 0x01afff76fb420020 0x016fffffff020030

def z741 : W := mkw 0xa00481a88d528da5 0xeffe9ff8fff23fff

def z742 : W := mkw 0x40069438a27222aa 0xe7fffff8e3f223ff

def z743 : W := mkw 0x00affe76f0000000 0x006ffffffc000000

def z744 : W := mkw 0x8832105d343424cc 0x8aff187f3cfc3ccc

def z745 : W := mkw 0xa24fff034def7655 0xe3ae0007fff000ff

def z746 : W := mkw 0x0a221e903020bb08 0x0c001f8000003f00

def z747 : W := mkw 0x004fde8000cb8900 0x1c5fff8000ffff00

def z748 : W := mkw 0x41a96b4e597222aa 0xe7916b871cf223ff

def z749 : W := mkw 0x8839085d349c14cc 0x8aff087f3cfc1ccc

def z750 : W := mkw 0x04dde06fc09d40d0 0x127fe07fc0fdc0c0

def z751 : W := mkw 0x21afff76fb004011 0x616fffffff000033

def z752 : W := mkw 0x283b39de79b8f999 0x750ee7f8c3f3c333

def z753 : W := mkw 0x8839005d34bc34cc 0x8aff007f3cfc3ccc

def z754 : W := mkw 0x05fdeb6fd9df40f0 0x137fffffffffc0f0

def z755 : W := mkw 0x01a02176fb000000 0x0020e7ffff000000

def z756 : W := mkw 0x026fded430ebbb00 0x1c5ffff800ffff00

def z757 : W := mkw 0x01afff76fb000000 0x002e1fffff000000

def z758 : W := mkw 0x00802166c9000000 0x0061ffffff000000

def z759 : W := mkw 0x8819004d04bc34cc 0x8aff187f3cfc3ccc

def z760 : W := mkw 0xa1afdef5b604cd55 0xff9e0078000fffff

def z761 : W := mkw 0x04d9606fc09d40f0 0x137f607fc0fdc0f0

def z762 : W := mkw 0xc83d8c6596ce1666 0x6d018c07df0e1f33

def z763 : W := mkw 0xc004842186460666 0xeff19c07ff0e3fff

def z764 : W := mkw 0x03efff76fbeb3200 0x087ffffffffc3c00

def z765 : W := mkw 0x01afff76fb622200 0x006ffffffff00000

def z766 : W := mkw 0x8a74c6dd34578fcc 0x96a0e7ff3c03c3cc

def z767 : W := mkw 0x883b185d34bc34cc 0x8abe007f3cfc3ccc

def z768 : W := mkw 0x03efdec410ebbb00 0x1c5fff8000ffff00

def z769 : W := mkw 0x04dde46fc0df42f0 0x177fe47fc0ffc3f0

def z770 : W := mkw 0x09afff76fb203008 0x006fffffff000000

def z771 : W := mkw 0x04ddc06d80df40f0 0x137e8078c0ffc0f0

def z772 : W := mkw 0x026b18d430ebbb00 0x1c7f187f3cffff00

def z773 : W := mkw 0x0044802880db00a0 0x137e8078c0ffc0f0

def z774 : W := mkw 0x02494a8000a9b900 0x18116b8000fdfc00

def z775 : W := mkw 0x80000009041404c4 0x8aff187f3cfc3ccc

def z776 : W := mkw 0x44db745762ad625a 0xf4817407230de30f

def z777 : W := mkw 0x883b185d34bc34cc 0x0a7f087f1cfc1cc0

def z778 : W := mkw 0x424fde9022ebbb0a 0x1c5fff8000ffff00

def z779 : W := mkw 0x40048028807222aa 0xe7fe9478e3f223ff

def z780 : W := mkw 0x05dde66fc2df40f0 0x137fe07fc0ffc0f0

def z781 : W := mkw 0x04dde06fc0df40f0 0x127f607f00fdc0c0

def z782 : W := mkw 0x04d9604f409d40d0 0x100f607f00fdc000

def z783 : W := mkw 0xe830217fff1444ff 0xe3a0007fff0000ff

def z784 : W := mkw 0x05dde16fcbdf40f0 0x137fe07fc3ffc0f0

def z785 : W := mkw 0x02221e903020bb00 0x0c001f803c003f00

def z786 : W := mkw 0x01a96b66d9000000 0x00216bffdc000000

def z787 : W := mkw 0x01a6f776fb000000 0x006ef7ffff000000

def z788 : W := mkw 0xa000212bcd1444f5 0xe3a0007fff0000ff

def z789 : W := mkw 0x01afff76fb000000 0x006f7bff3c000000

def z790 : W := mkw 0x8dfdeb6fdddf54f4 0x1b7febffdcffdcf0

def z791 : W := mkw 0x01ade176fb000000 0x006fffffff000000

def z792 : W := mkw 0xe8221d903f20bf0f 0xec801f803f003f0f

def z793 : W := mkw 0x04dde06ec0db00a0 0x107fe07fc0ffc000

def z794 : W := mkw 0x01afff76fb202200 0x046fffffff002300

def z795 : W := mkw 0x8a7b5a5d34bd34cc 0x8aff187f3cfc3ccc

def z796 : W := mkw 0x41afff76fb20220a 0x006fffffff000000

def z797 : W := mkw 0x881fde0904bc34cc 0x8adfff8000fc3ccc

def z798 : W := mkw 0x84dde16fcddf44f4 0x9bfffffffffffcfc

def z799 : W := mkw 0x0240428000ebbb00 0x1c10638000ffff00

def z800 : W := mkw 0x06923eefc034fbf0 0x0f201fffc0003ff0

def z801 : W := mkw 0x0494a06fc05640f0 0x137fe07fc0ffc0f0

def z802 : W := mkw 0x00cdc06480cb0000 0x105fe07800ffc000

def z803 : W := mkw 0x0019004d009c40d0 0x137f007f00ffc0f0

def z804 : W := mkw 0xac50008904fffdfd 0xff90000000ffffff

def z805 : W := mkw 0x01efff76fb430000 0x106fffffff03c000

def z806 : W := mkw 0x26c4e7a2c943cb31 0x7500e780c303c333

def z807 : W := mkw 0x002b395679000000 0x006f7bff3c000000

def z808 : W := mkw 0x07c4e7a2cb43cb30 0x1500e780c303c330

def z809 : W := mkw 0x026fdec410ebbb00 0x1c5fff871cffff00

def z810 : W := mkw 0x01afdf74bb000000 0x006f1fff3f000000

def z811 : W := mkw 0xe00214902620af0f 0xec80140023003f0f

def z812 : W := mkw 0x41afff76fb00000a 0xe0efffffff00000f

def z813 : W := mkw 0x05721f193bdf40f0 0x13101f803fffc0f0

def z814 : W := mkw 0x04d4e06fc05740f0 0x137ee07fc0f3c0f0

def z815 : W := mkw 0x424fdea082ebbb22 0x1c5fff8000ffff00

def z816 : W := mkw 0x05fde16fd9df40f0 0x137fe07fdcffc0f0

def z817 : W := mkw 0x004dc02080cb0000 0x107fe078c0ffc000

def z818 : W := mkw 0x01a96b76fb000000 0x0061ffffff000000

def z819 : W := mkw 0x000000800062ab00 0x1c51ff8000ffff00

def z820 : W := mkw 0x01ab7f76fb000000 0x00217fffff000000

def z821 : W := mkw 0x002b195439000000 0x006f1fff3f000000

def z822 : W := mkw 0x04dde06ec0db40b0 0x137ee078c0f3c0f0

def z823 : W := mkw 0x424fde8000ebbb22 0x7d5fff8000ffff33

def z824 : W := mkw 0x40021438a23022aa 0xe7fe1478e3f023ff

def z825 : W := mkw 0x41afff76fb000022 0x616fffffff000033

def z826 : W := mkw 0xaa50008904ffffdd 0xff90000000ffffff

def z827 : W := mkw 0xe006b5bbef76efff 0x180f6bff1cfddc00

def z828 : W := mkw 0x004dc02880db00a0 0x105fe07800ffc000

def z829 : W := mkw 0x024fdeb0a2ebbb00 0xfffffff8e3ffffff

def z830 : W := mkw 0x01ab3976fb000000 0x006fffffff000000

def z831 : W := mkw 0xa00000890456cdf5 0xff90000000ffffff

def z832 : W := mkw 0xa3e96bc75d8ddd55 0x18016b871c0ddc00

def z833 : W := mkw 0x04dde06fc0df40f0 0xf3ffe07fe3ffc0ff

def z834 : W := mkw 0x400214902220ab0a 0xec801f8023003f0f

def z835 : W := mkw 0xa82219903d20bd0d 0x88801b803c003c0c

def z836 : W := mkw 0x04dde86fc0df50f0 0x1b7fe87fc0ffdcf0

def z837 : W := mkw 0x8b221f903f20bf0c 0x8c801f803f003f0c

def z838 : W := mkw 0x024fde9022ebbb00 0x1c5fff8023ffff00

def z839 : W := mkw 0x883b185d34bc34cc 0x086f187f3cfc1c00

def z840 : W := mkw 0x882b185c3430348c 0x8aff187f3cf03ccc

def z841 : W := mkw 0x40069438a27222aa 0xe7ff9c7ffff223ff

def z842 : W := mkw 0x01adeb76fb000000 0x006febffff000000

def z843 : W := mkw 0xa81000890414cddd 0xff900000000fffff

def z844 : W := mkw 0x01afff76fb000000 0x002f6bffff000000

def z845 : W := mkw 0x8cfb785774ad745c 0x988178073c0dfc0c

def z846 : W := mkw 0x012b1b5439000000 0x006f1bff3c000000

def z847 : W := mkw 0x883b1c5d36bc34cc 0x8aff1c7f3ffc3ccc

def z848 : W := mkw 0x84dde06fc4df44f4 0x93ffe07ffcffc0fc

def z849 : W := mkw 0x01efff76fbeb2200 0x147fffffffffe300

def z850 : W := mkw 0x0004a02ac05240b0 0x137ee078c0f3c0f0

def z851 : W := mkw 0x800b181924bc34cc 0x8aff187f3cfc3ccc

def z852 : W := mkw 0x024fdea082ebbb00 0x1c5fff80c3ffff00

def z853 : W := mkw 0x008fff66c9000000 0x006fffffff000000

def z854 : W := mkw 0x0240008000ebbb00 0x1c116b8000ffff00

def z855 : W := mkw 0xa490216fcd1444f5 0x0320007fdc0000f0

def z856 : W := mkw 0x8839005d349c04cc 0x8aff187f3cfc3ccc

def z857 : W := mkw 0x024fde8000ebbb00 0x1f7fff80c0fffff0

def z858 : W := mkw 0x8839084d14bc34cc 0x8aff087f1cfc3ccc

def z859 : W := mkw 0x8e50008904fffffc 0x9f90000000fffffc

def z860 : W := mkw 0x01afff76fb000000 0x006febffdc000000

def z861 : W := mkw 0x41afff76fb62220a 0xe4fffffffff2230f

def z862 : W := mkw 0x06ddea6fc0df50f0 0x137fe07fc0ffc0f0

def z863 : W := mkw 0x883b185d34bc34cc 0xeeff1c7f3ffc3fcf

def z864 : W := mkw 0x05dde76fcbdf40f0 0x137fffffffffc0f0

def z865 : W := mkw 0x40069438a27222aa 0xe7be0078e3f223ff

def z866 : W := mkw 0x883b185d34bc74dc 0x9bff187f3cfffcfc

def z867 : W := mkw 0x024fdea080ebbb00 0x1c7ffff8c0ffff00

def z868 : W := mkw 0x04dde06fc0df40f0 0x777fe47fc3ffc3f3

def z869 : W := mkw 0x44dde46fc2df42f2 0xf7fff47fe3ffe3ff

def z870 : W := mkw 0x802b185534ac3444 0x8aff187f3cfc3ccc

def z871 : W := mkw 0x424fdeb0a2ebbb0a 0xfcfffff8e3ffff0f

def z872 : W := mkw 0xa9221f903f20bd0d 0xec801f803f003f0f

def z873 : W := mkw 0x05afff76fb004030 0x016fffffff000030

def z874 : W := mkw 0x424fdeb0a2ebbb2a 0xfddfff80e3ffff3f

def z875 : W := mkw 0x0186f732eb000000 0x006fffffff000000

def z876 : W := mkw 0x083b185c30b83088 0x087f187f3cfc3c00

def z877 : W := mkw 0x05efff76fb014010 0x106fffffff01c000

def z878 : W := mkw 0x024fde8000ebbb00 0x185feb8000ffdc00

def z879 : W := mkw 0x04dde06fc0df40f0 0x93fff07fe0ffe0fc

def z880 : W := mkw 0x41afff76fb420222 0x006fffffff000000

def z881 : W := mkw 0x008de06fc05640f0 0x137fe07fc0ffc0f0

def z882 : W := mkw 0x89bb5a5d34bc34cc 0x8aff187f3cfc3ccc

def z883 : W := mkw 0x02069e800062bb00 0x1c5fff8000ffff00

def z884 : W := mkw 0x0cfde86fd0df50f0 0x137fe07fc0ffc0f0

def z885 : W := mkw 0x02494a8000cb9900 0x18116b8000ffdc00

def z886 : W := mkw 0xa9b0217fff1444dd 0xe3a0007fff0000ff

def z887 : W := mkw 0x01221f543b000000 0x00201fff3f000000

def z888 : W := mkw 0xacf969c75d8ddd55 0x18016b871c0ddc00

def z889 : W := mkw 0x04dde06ec0db40b0 0x116fe07fc0f3c030

def z890 : W := mkw 0x887b585d34bd34cc 0x9aff787f3cfdfccc

def z891 : W := mkw 0x03efff76fb891000 0x006fffffff000000

def z892 : W := mkw 0x04dde06fc0df40f0 0x132ee07fc0f3c0f0

def z893 : W := mkw 0x01a96b76fb000000 0x00016bff1c000000

def z894 : W := mkw 0x424fde9022ebbb0a 0xffffff80e3ffffff

def z895 : W := mkw 0x0002311269000000 0x006fffffff000000

def z896 : W := mkw 0x04dde06fc0df40f0 0x137fffffc0ffc0f0

def z897 : W := mkw 0xaa796bc75d8ddd55 0x18016b871c0ddc00

def z898 : W := mkw 0x01afff76fb622200 0xe7fffffffff223ff

def z899 : W := mkw 0x40069e38a27222aa 0xe7fe9ff8e3f223ff

def z900 : W := mkw 0x00069430a2622200 0xe7fe9478e3f223ff

def z901 : W := mkw 0x0004808000428900 0x1c5fff8000ffff00

def z902 : W := mkw 0x024fde8000ebbb00 0x185f7b8000fdfc00

def z903 : W := mkw 0x01ab7b5679000000 0x000f6bff1c000000

def z904 : W := mkw 0x04dde067c0cf4050 0x107fe07fc0ffc000

def z905 : W := mkw 0x02494a8000ebbb00 0x1c51ff8000ffff00

def z906 : W := mkw 0x04ddc06c80db00a0 0x100ee07800f3c000

def z907 : W := mkw 0x04d4a06fc0df40f0 0x137e807fc0ffc0f0

def z908 : W := mkw 0x05dde36fc9df40f0 0x137fe3ffc0ffc0f0

def z909 : W := mkw 0x883b185d34bc34cc 0x8aaf087f3cfc1ccc

def z910 : W := mkw 0x8a3b1e5d34bc36cc 0x8aff187f3cfc3ccc

def z911 : W := mkw 0x40069438a27222aa 0xe79e8478c3f223ff

def z912 : W := mkw 0x01afff76fb000000 0x82ffffffff0020cc

def z913 : W := mkw 0x6184e7a2cb42cb33 0x7500e780c303c333

def z914 : W := mkw 0x04c4e02ac05340b0 0x110ee078c0f3c030

def z915 : W := mkw 0x000fde800062ab00 0x1c5fff8000ffff00

def z916 : W := mkw 0x04dde06fc0df40f0 0x177ff47fc0ffe3f0

def z917 : W := mkw 0x012b3f567b000000 0x006fffffff000000

def z918 : W := mkw 0x002b5a5430000000 0x006f7bff3c000000

def z919 : W := mkw 0x04dde06fc0df40f0 0xf7ffe07fc0ffe3ff

def z920 : W := mkw 0x01afff76fb202008 0x80efffffff00200c

def z921 : W := mkw 0x8c7b185d34bd74dc 0x9aff187f3cfdfccc

def z922 : W := mkw 0x024b188000ebbb00 0x1c5fff8000ffff00

def z923 : W := mkw 0x03221e903220bb00 0x0c001f8000003f00

def z924 : W := mkw 0x04dde06fc0df40f0 0x105fe07f00ffc000

def z925 : W := mkw 0x01a96b5679000000 0x00216bff3c000000

def z926 : W := mkw 0x00cde067c0cf4050 0x137fe07fc0ffc0f0

def z927 : W := mkw 0x01efff76fb890000 0x106fffffff0dc000

def z928 : W := mkw 0x01ade776fb000000 0x006fe7ffff000000

def z929 : W := mkw 0x8810008904bcbdcc 0x9e90000000ffffcc

def z930 : W := mkw 0x0459004d009d40d0 0x127f007f00fdc0c0

def z931 : W := mkw 0x40048038a25200aa 0xe7fe9478e3f223ff

def z932 : W := mkw 0x04cde06ec05340b0 0x137fe07fc0f3c0f0

def z933 : W := mkw 0x04fde86fd0df40f0 0x137fe87fdcffc0f0

def z934 : W := mkw 0x02021e902220bb00 0x0c001f8023003f00

def z935 : W := mkw 0x000b188000a8b900 0x185f7b8000fdfc00

def z936 : W := mkw 0x40069438a27222aa 0xf7fff478e3ffe3ff

def z937 : W := mkw 0x8832105d34bc34cc 0x8afe107f3cfc3ccc

def z938 : W := mkw 0x00cde06ec0db00a0 0x137fe07fc0ffc0f0

def z939 : W := mkw 0x8cdde06fc4df54f4 0x1b7fe07fc0ffdcf0

def z940 : W := mkw 0x04d4e02bc0df40f0 0x137ee078c0ffc0f0

def z941 : W := mkw 0x23c4e7a2cb43cb11 0x7500e780c303c333

def z942 : W := mkw 0x45dde76fcbdf42f2 0x777fe7ffc3ffc3f3

def z943 : W := mkw 0x883b1c5d34bc36cc 0x8eff1c7f3cfc3fcc

def z944 : W := mkw 0x004de02bc0df40f0 0x137fe07fc0ffc0f0

def z945 : W := mkw 0x801b184d04bc34c4 0x8aff187f3cfc3ccc

def z946 : W := mkw 0x0059404d009d00c0 0x127f607f00fdc0c0

def z947 : W := mkw 0x06cfdea080ebbb20 0x1c5fff8000ffff00

def z948 : W := mkw 0x036fde9032ebbb00 0x1c5fff8000ffff00

def z949 : W := mkw 0x04d9206fc0df40f0 0x137f007fc0ffc0f0

def z950 : W := mkw 0x42069e38a27232aa 0xe7fe9478e3f223ff

def z951 : W := mkw 0x004fd88000ebb900 0x1c5fff8000ffff00

def z952 : W := mkw 0x40021018207222aa 0xe7fe9478e3f223ff

def z953 : W := mkw 0x40069438a27222aa 0xefff9c78e3fe3fff

def z954 : W := mkw 0x44dde06fc0df40fa 0xf3ffe07fc0ffc0ff

def z955 : W := mkw 0x0246de8000ebbb00 0x1c10ff8000ffff00

def z956 : W := mkw 0x000fff32eb000000 0x006fffffff000000

def z957 : W := mkw 0x8a50008904bdbdcc 0x9a90000000fdfccc

def z958 : W := mkw 0x4246d638a27322aa 0xe7fe9478e3f223ff

def z959 : W := mkw 0x04d9604f409d40d0 0x137fe07fc0ffc0f0

def z960 : W := mkw 0x04dde46fc2df40f0 0x137fe47fc3ffc0f0

def z961 : W := mkw 0x00069428807222a0 0xe7fe9478e3f223ff

def z962 : W := mkw 0xa000211b6d1444dd 0xe3a0007fff0000ff

def z963 : W := mkw 0x04cde066c0cb4030 0x117fe07fc0ffc030

def z964 : W := mkw 0x01afff76fb000000 0xe3efffffff0000ff

def z965 : W := mkw 0x02494a8000899900 0x185f6b8000fddc00

def z966 : W := mkw 0x883b185c34b8348c 0x88ef187f3cf03c0c

def z967 : W := mkw 0xe490217fef1444ff 0xe3a0007fff0000ff

def z968 : W := mkw 0xc83b1c5d36bc36ce 0xefff9c7ffffe3fff

def z969 : W := mkw 0x03efdef4b2ebbb00 0x1c7fffff3cffff00

def z970 : W := mkw 0x03e021f6fbebbb00 0x1c30007fffffff00

def z971 : W := mkw 0xa0100089049ccdd5 0xff90000000ffffff

def z972 : W := mkw 0x02494a8000ebbb00 0x18016b8000fddc00

def z973 : W := mkw 0x40048428825202a2 0xe7fe9478e3f223ff

def z974 : W := mkw 0x0a7fdec410ebbb00 0x1c5fff8000ffff00

def z975 : W := mkw 0x04dde04f40df40d0 0x127fe07f00ffc0c0

def z976 : W := mkw 0x01a4e776fb000000 0x0061ffffff000000

def z977 : W := mkw 0x024fde8000ebbb00 0xfcdfff8023ffff0f

def z978 : W := mkw 0x0059004d00df00c0 0x127f007f00ffc0c0

def z979 : W := mkw 0x04dde06fc0df40f0 0x137ff47fe3ffc0f0

def z980 : W := mkw 0x009de06fc09c40d0 0x137fe07fc0ffc0f0

def z981 : W := mkw 0xe2021f902f20bf0f 0xec801f803f003f0f

def z982 : W := mkw 0x41afff76fb62222a 0xe5efffffff02233f

def z983 : W := mkw 0x024b5a8000a9b900 0x1c5fff8000ffff00

def z984 : W := mkw 0x024dc08000ebbb00 0x1c5fff8000ffff00

def z985 : W := mkw 0x893b1e5d36bc34cc 0x8aff187f3cfc3ccc

def z986 : W := mkw 0x04d9604f40df40f0 0x137f607f00ffc0f0

def z987 : W := mkw 0x2004a1a2c942c931 0x7500e780c303c333

def z988 : W := mkw 0x01ab7b5679000000 0x006fffffff000000

def z989 : W := mkw 0x400000b8a21089aa 0xfff1fff8e30fffff

def z990 : W := mkw 0x01a6b576fb000000 0x006fffffff000000

def z991 : W := mkw 0x883b185d34bc34cc 0x8bff987ffcfe3cfc

def z992 : W := mkw 0x06dfdec400ebbb00 0x1c5fff8000ffff00

def z993 : W := mkw 0x01a06376fb000000 0x002063ffff000000

def z994 : W := mkw 0x0a6fde9030ebbb08 0x1c5fff8000ffff00

def z995 : W := mkw 0x04dde16fc9df40f0 0xf7ffffffffffe3ff

def z996 : W := mkw 0x04dde06fc0df40f0 0x106fe07fc0fdc000

def z997 : W := mkw 0x0020215679000000 0x0061ffffff000000

def z998 : W := mkw 0x42021e902220bb0a 0x0c001f8000003f00

def z999 : W := mkw 0x8cfde06fd4df44f4 0x137fe07fdcffc0f0

def z1000 : W := mkw 0x40269c38b27222aa 0xe7fe9c78fff223ff

def z1001 : W := mkw 0x0459204f40df40f0 0x137fe07fc0ffc0f0

def z1002 : W := mkw 0x01adef66db000000 0x006fefffdf000000

def z1003 : W := mkw 0x424fde8002ebbb02 0x7c5fff8003ffff03

def z1004 : W := mkw 0xe450008904ffefff 0xff90000000ffffff

def z1005 : W := mkw 0x0454802980df40f0 0x131e007800ffc0f0

def z1006 : W := mkw 0x024fde9020ebbb00 0x1c7ffff820ffff00

def z1007 : W := mkw 0x01afff76fb881000 0x086fffffff0c1c00

def z1008 : W := mkw 0x01afff76fb000000 0x002ee7ffff000000

def z1009 : W := mkw 0x2002319a6930e999 0xf7fef7f8e3f3e3ff

def z1010 : W := mkw 0x04ddea6fc0df40f0 0x137febffc0ffc0f0

def z1011 : W := mkw 0x8812101924bc34cc 0x8aff187f3cfc3ccc

def z1012 : W := mkw 0x8000008104048d44 0xfff1ff87ff0fffff

def z1013 : W := mkw 0x01a23f76fb000000 0x0061ffffff000000

def z1014 : W := mkw 0x420216902220ab0a 0xe48017802300230f

def z1015 : W := mkw 0x44c6f432e263623a 0xf580f400e303e33f

def z1016 : W := mkw 0x024dca8000cb9900 0x1c5fff8000ffff00

def z1017 : W := mkw 0xa450008904dfcdf5 0x1b10000000ffdcf0

def z1018 : W := mkw 0x0019204f409c40d0 0x127f607f00fdc0c0

def z1019 : W := mkw 0xa006b5034d666655 0xe7fe9407fff223ff

def z1020 : W := mkw 0xa810008904bcfddd 0x9a90000000fdfccc

def z1021 : W := mkw 0x40048038a27222aa 0xe7fe8078e3f223ff

def z1022 : W := mkw 0x02cfdee480ebbb00 0x1c5ffff800ffff00

def z1023 : W := mkw 0x024fde8000ebbb00 0xffdfff8000ffffff

def z1024 : W := mkw 0xacb0217ffd1444fd 0xe3a0007fff0000ff

def z1025 : W := mkw 0x84dde06fc4df44f4 0x9bffe07fc0fffcfc

def z1026 : W := mkw 0x0000200b401440d0 0x137fe07fc0ffc0f0

def z1027 : W := mkw 0x41afff76fb622222 0x657ffffffff22333

def z1028 : W := mkw 0x882218903420bd0c 0x8c801f803c003f0c

def z1029 : W := mkw 0x88221819343434cc 0x8aff187f3cfc3ccc

def z1030 : W := mkw 0x04dde06fc0df40f0 0x131ee078c0ffc0f0

def z1031 : W := mkw 0x01afff76fb203000 0x086fffffff003c00

def z1032 : W := mkw 0x04dde06ec0db40b0 0x115fe078c0ffc030

def z1033 : W := mkw 0x0126bf32fb000000 0x006fffffff000000

def z1034 : W := mkw 0x02421e8000ebbb00 0x1c51ff8000ffff00

def z1035 : W := mkw 0x45efff76fb434232 0x756fffffff03c333

def z1036 : W := mkw 0x424fdeb0a2ebbb22 0x7d7ffff8e3ffff33

def z1037 : W := mkw 0xaa221f903d20bf0d 0xec801f803f003f0f

def z1038 : W := mkw 0x803b185d349c04c4 0x8aff187f3cfc3ccc

def z1039 : W := mkw 0x04dde06fc0df40f0 0x131f607f00ffc0f0

def z1040 : W := mkw 0x04ddc06d80df00e0 0x127fe07f00ffc0c0

def z1041 : W := mkw 0x400234136224625a 0xf7f1f407e30fe3ff

def z1042 : W := mkw 0x43c4e7a2cb438b22 0x7500e780c303c333

def z1043 : W := mkw 0xc83b185d36bc34ce 0xeaff187f3ffc3ccf

def z1044 : W := mkw 0x0246d6800063ab00 0x1c5fff8000ffff00

def z1045 : W := mkw 0x883b185d34bc34cc 0x8aae187f3cf03ccc

def z1046 : W := mkw 0x008de166c9000000 0x006febffdc000000

def z1047 : W := mkw 0x04c4e02bc05740f0 0x137fe07fc0ffc0f0

def z1048 : W := mkw 0x024fde8000ebbb00 0x1c7fff873cffff00

def z1049 : W := mkw 0x04dde06fc0df40f0 0x137ff87ffcffc0f0

def z1050 : W := mkw 0x04448028805340b0 0x137e8078c0f3c0f0

def z1051 : W := mkw 0x000210800020a900 0x1c5fff8000ffff00

def z1052 : W := mkw 0x01efff76fbcb0000 0x006ffffffff00000

def z1053 : W := mkw 0x04cde02ac0db40b0 0x137fe078c0ffc0f0

def z1054 : W := mkw 0x01afff76fb000000 0x107fffffff0fc000

def z1055 : W := mkw 0x40069438a27222aa 0xe7ae1478e3f023ff

def z1056 : W := mkw 0x01ab7b76fb000000 0x006f7bffff000000

def z1057 : W := mkw 0x4a7fde7cb2fb32aa 0x000e007800f00000

def z1058 : W := mkw 0xa00211902d20ad0d 0xec801f803f003f0f

def z1059 : W := mkw 0x84dde06fc4df44f4 0xfffffc7fffffffff

def z1060 : W := mkw 0x882b185434a8340c 0x88ff187f3cfc3c0c

def z1061 : W := mkw 0x01a6ff76fb000000 0x0020ffffff000000

def z1062 : W := mkw 0xa010214f4d1444d5 0xe3a0007fff0000ff

def z1063 : W := mkw 0x03efff76fbeb3200 0x107fffffffffc000

def z1064 : W := mkw 0x024b5a8000a9b900 0x180f6b8000fddc00

def z1065 : W := mkw 0x40048428827222aa 0xe7fe8478c3f223ff

def z1066 : W := mkw 0x024fde8000ebbb00 0x1c1ee78000ffff00

def z1067 : W := mkw 0x00048028805200a0 0x137fe078c0ffc0f0

def z1068 : W := mkw 0x03efff76fbeb3200 0x047ffffffff22300

def z1069 : W := mkw 0xa810008904bcbdcd 0xee90000000fc3fcf

def z1070 : W := mkw 0xa830215f7d1444dd 0x82a0007f3c0000cc

def z1071 : W := mkw 0xe1221f903f20af0f 0xec801f803f003f0f

def z1072 : W := mkw 0xa6d96bc74d8ddd55 0x18016b871c0ddc00

def z1073 : W := mkw 0x424fdea082ebbb22 0xffffff80e3ffffff

def z1074 : W := mkw 0x04dde66fc0df40f0 0x137fe7ffc0ffc0f0

def z1075 : W := mkw 0x4186d638a27222aa 0xe7fe9478e3f223ff

def z1076 : W := mkw 0x008ff576eb000000 0x006fffffff000000

def z1077 : W := mkw 0xa4dde16fcddf44f5 0x137fe07fdcffc0f0

def z1078 : W := mkw 0x01afff76fb000000 0x037fffffff0200f0

def z1079 : W := mkw 0x045d806d80df40f0 0x137f807fc0ffc0f0

def z1080 : W := mkw 0x002fbd76fb000000 0x006fffffff000000

def z1081 : W := mkw 0x883b1e5d34bc34cc 0x8aff1fff3cfc3ccc

def z1082 : W := mkw 0x8db0217fff1444fc 0x83a0007fff0000fc

def z1083 : W := mkw 0x04ddc06c80db40b0 0x110e007800f3c030

def z1084 : W := mkw 0x04dde16fc9df40f0 0x137fe7ffc3ffc0f0

def z1085 : W := mkw 0x01efff76fbeb3000 0x187ffffffffffc00

def z1086 : W := mkw 0x01afff76fbea3200 0x0c7ffffffffe3f00

def z1087 : W := mkw 0x004fd48000ebab00 0x1c5fff8000ffff00

def z1088 : W := mkw 0x0000008000a8b900 0x1c51ff8000ffff00

def z1089 : W := mkw 0x024dca8000cb9900 0x180f6b8000fddc00

def z1090 : W := mkw 0x04dde06fc0df40f0 0x110fe07fc0ffc030

def z1091 : W := mkw 0x005dc06d80df00e0 0x137fe07fc0ffc0f0

def z1092 : W := mkw 0x01afff76fb000000 0xe4efffffff00230f

def z1093 : W := mkw 0x40069438a27222aa 0xe7ae8478e3f203ff

def z1094 : W := mkw 0x0040008000cb8900 0x1c51ff8000ffff00

def z1095 : W := mkw 0x0244c68000ebbb00 0x1c51ff8000ffff00

def z1096 : W := mkw 0x024dce8000ebbb00 0x1c11ef8000ffff00

def z1097 : W := mkw 0x0450000900df40f0 0x137e007800ffc0f0

def z1098 : W := mkw 0x41afff76fb420222 0xe7ffffffff0223ff

def z1099 : W := mkw 0x883b185d34bc34cc 0x085f187f1cfc3c00

def z1100 : W := mkw 0x01a02176fb000000 0x00201fffff000000

def z1101 : W := mkw 0x045dc04d00df40f0 0x137fe07f00ffc0f0

def z1102 : W := mkw 0x01a6bf76fb000000 0x006e9fffff000000

def z1103 : W := mkw 0x04dde06fc0df40f0 0x132f607fc0fdc0f0

def z1104 : W := mkw 0x0499206fc09c40f0 0x137fe07fc0ffc0f0

def z1105 : W := mkw 0x020b1e8000a8bb00 0x1c5fff8000ffff00

def z1106 : W := mkw 0x05efff76fbcb4030 0x117fffffffffc030

def z1107 : W := mkw 0x045dc02980df40f0 0x137fe078c0ffc0f0

def z1108 : W := mkw 0x024fdec400ebbb00 0x1c7fffff00ffff00

def z1109 : W := mkw 0x04ddc06d80df40f0 0x135fe07800ffc0f0

def z1110 : W := mkw 0x4000210a497222aa 0xe7f1ff87fff223ff

def z1111 : W := mkw 0x000f9c8000eabb00 0x1c5fff8000ffff00

def z1112 : W := mkw 0xe000210b4d1444ff 0xe3a00007ff0000ff

def z1113 : W := mkw 0x01afff76fb000000 0x004fffff1c000000

def z1114 : W := mkw 0x05efff76fb430020 0x006fffffff000000

def z1115 : W := mkw 0x48269c38b27232aa 0xe7fe9478e3f223ff

def z1116 : W := mkw 0x8019004d049c04c4 0x0a7f087f1cfc1cc0

def z1117 : W := mkw 0x25c4e7a2cb43c931 0x7500e780c303c333

def z1118 : W := mkw 0x04ddc06c80db00a0 0x100f607800fdc000

def z1119 : W := mkw 0x0000000800100080 0xe7fe9478e3f223ff

def z1120 : W := mkw 0x64c4e5a2cb43cb33 0x7500e780c303c333

def z1121 : W := mkw 0x04dde06fc0df40f0 0x133e007fc0ffc0f0

def z1122 : W := mkw 0x00069438a25200a0 0xe7fe9478e3f223ff

def z1123 : W := mkw 0xa82218903420bd0d 0xec8018003c003f0f

def z1124 : W := mkw 0x00069038a07220a8 0xe7fe9478e3f223ff

def z1125 : W := mkw 0x44dde46fc2df42f2 0x137fe07fc0ffc0f0

def z1126 : W := mkw 0x883b185d34bc34cc 0x9afff87f3cfffccc

def z1127 : W := mkw 0x024fde8000ebbb00 0x7d5fff80c3ffff33

def z1128 : W := mkw 0x024dce8000cb9b00 0x1c5fef8000ffdf00

def z1129 : W := mkw 0xa01921c74d8ccd55 0x18016b871c0ddc00

def z1130 : W := mkw 0x43221f903b20bb0a 0xec801f803f003f0f

def z1131 : W := mkw 0x8a2218903420bf0c 0x8c8018003c003f0c

def z1132 : W := mkw 0x0000218249008900 0xfff1ff87ff0fffff

def z1133 : W := mkw 0xa4dde06fc4df44f5 0xf3ffe07fc0ffc0ff

def z1134 : W := mkw 0x04ddc06c80db00a0 0x101e007800ffc000

def z1135 : W := mkw 0x04dde16fc9df40f0 0x137febffdcffc0f0

def z1136 : W := mkw 0x04ddc06c80db00a0 0x137fe078c0ffc0f0

def z1137 : W := mkw 0x44dde06fc2df40f2 0x737fe07fc3ffc0f3

def z1138 : W := mkw 0x06dde66fc0df42f0 0x137fe07fc0ffc0f0

def z1139 : W := mkw 0x883b185d349c14c4 0x0a7f187f3cfc1cc0

def z1140 : W := mkw 0x005dc04c00db0080 0x105fe07800ffc000

def z1141 : W := mkw 0x012fdf543b000000 0x006fffff3f000000

def z1142 : W := mkw 0x00aff976f9000000 0x006fffffff000000

def z1143 : W := mkw 0x00048029805640f0 0x137e8078c0ffc0f0

def z1144 : W := mkw 0x01afff5679000000 0x006fffff3c000000

def z1145 : W := mkw 0xa5f96bc75d8dcd55 0x18016b871c0ddc00

def z1146 : W := mkw 0xe810008904feffff 0xff90000000ffffff

def z1147 : W := mkw 0x8cfde86fd4df54f4 0x9bfff87ffcfffcfc

def z1148 : W := mkw 0x00dde06fc0df00c0 0x127fe07fc0ffc0c0

def z1149 : W := mkw 0x01a96b4659000000 0x006f6bff1c000000

def z1150 : W := mkw 0x8c3b185d34bc74fc 0x8bff187f3cfc3cfc

def z1151 : W := mkw 0x002b1e5430000000 0x006f1fff3c000000

def z1152 : W := mkw 0xa650008904fffff5 0xff90000000ffffff

def z1153 : W := mkw 0x002b185c30b83088 0x8aff187f3cfc3ccc

def z1154 : W := mkw 0x03efdef4b2ebbb00 0x1c7ffff8e3ffff00

def z1155 : W := mkw 0x883b185d34bc34cc 0x8a9f087f1cfc3ccc

def z1156 : W := mkw 0x44c6d438a27322aa 0xe7fe9478e3f223ff

def z1157 : W := mkw 0x883b185d34bc34cc 0x8affffff3cfc3ccc

def z1158 : W := mkw 0xa410210b4d1444f5 0xe3a00007ff0000ff

def z1159 : W := mkw 0x01affb76f9000000 0x006ffbfffc000000

def z1160 : W := mkw 0x40021038a27222aa 0xe7fe1078e3f223ff

def z1161 : W := mkw 0xc83b185d34bc34ee 0xebff187f3cfc3cff

def z1162 : W := mkw 0x024dca8000ebbb00 0x1c5feb8000ffff00

def z1163 : W := mkw 0x40048438a25202aa 0xe7fe8478e3f203ff

def z1164 : W := mkw 0xa41000890414cdf5 0xff900000000fffff

def z1165 : W := mkw 0x41afff76fb000202 0x646fffffff000303

def z1166 : W := mkw 0x41afff76fb20220a 0xe7ffffffff0223ff

def z1167 : W := mkw 0x802b185d343424cc 0x8aff187f3cfc3ccc

def z1168 : W := mkw 0x01afff76fb420000 0x007ffffffff20000

def z1169 : W := mkw 0x01afff66d9000000 0x006fffffdc000000

def z1170 : W := mkw 0x8839084d149c14c4 0x080f087f1cfc1c00

def z1171 : W := mkw 0x002fde74b2000000 0x006fffffff000000

def z1172 : W := mkw 0x024fda8000ebb900 0x185ffb8000fffc00

def z1173 : W := mkw 0x01a02176fb000000 0x00216bffff000000

def z1174 : W := mkw 0x004dc04400cb0000 0x107fe07f00ffc000

def z1175 : W := mkw 0x0240008000ebbb00 0x1c10e78000ffff00

def z1176 : W := mkw 0x04ddc06d80df40f0 0x100e007800fdc000

def z1177 : W := mkw 0x01ab7f567b000000 0x006f7fff3f000000

def z1178 : W := mkw 0x024fdea080ebbb20 0x1d5fff80c0ffff30

def z1179 : W := mkw 0x8a10008904bcbfcc 0x8e90000000fc3fcc

def z1180 : W := mkw 0x01adef76fb000000 0x0021efffff000000

def z1181 : W := mkw 0x024b5e8000ebbb00 0x1c117f8000ffff00

def z1182 : W := mkw 0xca221e903620bf0e 0xec801f803f003f0f

def z1183 : W := mkw 0x01afff76fba83000 0x006ffffffff00000

def z1184 : W := mkw 0x882238137424745c 0x9bf1f807fc0ffcfc

def z1185 : W := mkw 0x024fdeb0a2ebbb00 0x1c5ffff800ffff00

def z1186 : W := mkw 0x883b185d34bc34cc 0xebff187ffffc3cff

def z1187 : W := mkw 0x0459004d00df40f0 0x131e007800ffc0f0

def z1188 : W := mkw 0x024fde8000a9b900 0x185fff8000fdfc00

def z1189 : W := mkw 0x03afff76fb203200 0x006fffffff000000

def z1190 : W := mkw 0x026fdef4b2ebbb00 0x1c7fffffffffff00

def z1191 : W := mkw 0x01afff76fb000000 0x047fffffff022300

def z1192 : W := mkw 0x40021038a23020aa 0xe7fe9478e3f223ff

def z1193 : W := mkw 0x024dc68000ebbb00 0x1c5fe78000ffff00

def z1194 : W := mkw 0x03cfdea082ebbb00 0x1c5fff8000ffff00

def z1195 : W := mkw 0x24dde16fc9df40f1 0x737fe07fc3ffc0f3

def z1196 : W := mkw 0x0004a122c9000000 0x006fffffff000000

def z1197 : W := mkw 0x01afff76fb004010 0x116fffffff03c030

def z1198 : W := mkw 0x003b185d30bc30c0 0x0a7f187f3cfc3cc0

def z1199 : W := mkw 0x024fde9020ebbb08 0x9cdfff8020ffff0c

def z1200 : W := mkw 0x0246d68000ebbb00 0x1c5ef78000ffff00

def z1201 : W := mkw 0x04ddc06d80df40f0 0x137f007f00ffc0f0

def z1202 : W := mkw 0x0044c028805300a0 0x137ee078c0f3c0f0

def z1203 : W := mkw 0xa5b0217fff1444f5 0xe3a0007fff0000ff

def z1204 : W := mkw 0xc83b1c5d36bc36ce 0x8aff187f3cfc3ccc

def z1205 : W := mkw 0x400214182230228a 0xe7fe9478e3f223ff

def z1206 : W := mkw 0x8839084d149c14c4 0x8aff187f3cfc3ccc

def z1207 : W := mkw 0x01adeb66d9000000 0x000f6bff1c000000

def z1208 : W := mkw 0x883b185d34bc34cc 0x888f187f3cfc3c0c

def z1209 : W := mkw 0x004fde0000eb3000 0x185fff8000fffc00

def z1210 : W := mkw 0x8832185d343434cc 0x8afe187f3cf03ccc

def z1211 : W := mkw 0x024fde8000ebbb00 0x1c0fef8000ffdf00

def z1212 : W := mkw 0xa3221f903f20bf05 0xec801f803f003f0f

def z1213 : W := mkw 0x018de766cb000000 0x006fffffff000000

def z1214 : W := mkw 0x04dde06ec0db40b0 0x100e607800f1c000

def z1215 : W := mkw 0x883b185534ac3444 0x087f187f3cfc3c00

def z1216 : W := mkw 0x002fff5679000000 0x006fffffff000000

def z1217 : W := mkw 0x04dde16fc9df40f0 0x137fe07fffffc0f0

def z1218 : W := mkw 0x0454a02bc0df40f0 0x137fe07fc0ffc0f0

def z1219 : W := mkw 0x01a02776fb000000 0x002007ffff000000

def z1220 : W := mkw 0x09bfff76fb881000 0x006fffffff000000

def z1221 : W := mkw 0x420214902220bb0a 0xec80140023003f0f

def z1222 : W := mkw 0x01afff76fb420200 0x046fffffff020300

def z1223 : W := mkw 0x883b185d34bc34cc 0x8eff9c7f3cfe3fcc

def z1224 : W := mkw 0x4006d638a27222aa 0xe7fef7f8e3f223ff

def z1225 : W := mkw 0x024fde8000ebbb00 0x184fff8000fddc00

def z1226 : W := mkw 0x424fde8000ebbb0a 0xfcdfff8000ffff0f

def z1227 : W := mkw 0x024fde8000ebbb00 0x1c7fff80e3ffff00

def z1228 : W := mkw 0x0009214649000000 0x006fffffff000000

def z1229 : W := mkw 0x24c4e1a2c943c931 0x1100e380c003c030

def z1230 : W := mkw 0x883b184d14bc34c4 0x0a7f187f1cfc3cc0

def z1231 : W := mkw 0x883b5a5d34bc34cc 0x8aff7bff3cfc3ccc

def z1232 : W := mkw 0xc83b185d34bc36ce 0xeeff187f3cfc3fcf

def z1233 : W := mkw 0x0006941820722288 0xe7fe9478e3f223ff

def z1234 : W := mkw 0x024fde8000ebbb00 0x1c0f7f8000fdff00

def z1235 : W := mkw 0x8cfb585d34bd34cc 0x8aff187f3cfc3ccc

def z1236 : W := mkw 0x600215902b20ab0b 0xe48017802300230f

def z1237 : W := mkw 0x04dde06fc0df40f0 0x1b7ff87fc0fffcf0

def z1238 : W := mkw 0x01afff76fb000000 0x000f7fff3f000000

def z1239 : W := mkw 0xa4dde16fcddf44f5 0xf7fff47fffffe3ff

def z1240 : W := mkw 0x4046d438a27322aa 0xf7fef478e3f3e3ff

def z1241 : W := mkw 0x6244e7a2cb43cb33 0x7500e780c303c333

def z1242 : W := mkw 0x01afde74b2000000 0x006fffff3c000000

def z1243 : W := mkw 0xa83b185d34bc74dd 0xebff187f3cfc3cff

def z1244 : W := mkw 0xe240008904ffffff 0xff90000000ffffff

def z1245 : W := mkw 0x43efde7cb2fb32aa 0x000e007800f00000

def z1246 : W := mkw 0x883b185d34bc34cc 0x8aff9c7ffffc3ccc

def z1247 : W := mkw 0x01afff76fb000000 0x656fffffff020333

def z1248 : W := mkw 0x024b5a8000ebbb00 0x1c5f7b8000ffff00

def z1249 : W := mkw 0xa810210b4d1444dd 0xe3a00007ff0000ff

def z1250 : W := mkw 0x012f9f74bb000000 0x006f9fffff000000

def z1251 : W := mkw 0x05fdea6fd0df40f0 0x137fe07fc0ffc0f0

def z1252 : W := mkw 0x005de04f40df40d0 0x137fe07fc0ffc0f0

def z1253 : W := mkw 0x0246948000ebbb00 0x1c5fff8000ffff00

def z1254 : W := mkw 0x002b185430000000 0x006fffff3c000000

def z1255 : W := mkw 0x40069c38a27232aa 0xeffe9c78e3f23fff

def z1256 : W := mkw 0x05ffff76fb890000 0x006fffffff000000

def z1257 : W := mkw 0x8a221a903420bd0c 0x88801b803c003c0c

def z1258 : W := mkw 0xe00000890414cdff 0xff900000000fffff

def z1259 : W := mkw 0xa01901cd0d9c8dc5 0xeeff1fff3ffc3fcf

def z1260 : W := mkw 0xa4dde16fcddf44f5 0xf3ffffffffffc0ff

def z1261 : W := mkw 0x024b5e8000a9bb00 0x1c5f7f8000fdff00

def z1262 : W := mkw 0x026fde9030ebbb00 0x1c5fff803cffff00

def z1263 : W := mkw 0x01afff76fb000000 0x087fffffff0c3c00

def z1264 : W := mkw 0x024fde8000ebbb00 0x9effff8020ffffcc

def z1265 : W := mkw 0xa00000890434eddd 0xff90000000ffffff

def z1266 : W := mkw 0x004dc08000cb8900 0x185feb8000ffdc00

def z1267 : W := mkw 0xa00694b1a604cd55 0xfffe9478e30fffff

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkA : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z1,z2,z3,z4,z5,z6]),(1,[z1,z2,z7,z4,z8,z6]),(1,[z9,z2,z3,z4,z5,z6])],[(0,[z1,z2,z10,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z11,z5,z6]),(0,[z1,z2,z12,z3,z4,z5,z6]),(0,[z1,z2,z3,z13,z4,z14,z6])],[(0,[z1,z2,z15,z3,z4,z5,z6]),(0,[z16,z1,z2,z3,z4,z5,z6]),(0,[z17,z1,z2,z3,z4,z5,z6]),(0,[z18,z1,z2,z3,z4,z6,z19]),(0,[z1,z2,z3,z4,z5,z20,z6]),(1,[z1,z3,z4,z5,z6,z21]),(0,[z1,z2,z3,z22,z4,z5,z6])],[(0,[z23,z1,z2,z3,z4,z24,z6]),(0,[z1,z2,z3,z25,z4,z5,z6]),(0,[z26,z1,z2,z3,z4,z27,z6])],[(0,[z28,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z29])],[(0,[z1,z30,z2,z3,z4,z5,z6]),(0,[z1,z2,z31,z3,z4,z5,z6])],[(0,[z1,z2,z32,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z33]),(0,[z1,z2,z34,z3,z4,z5,z6]),(0,[z1,z2,z3,z35,z4,z5,z6]),(0,[z18,z1,z2,z4,z5,z20,z6]),(0,[z36,z1,z2,z3,z4,z5,z6]),(0,[z37,z1,z2,z3,z5,z6,z19]),(0,[z9,z1,z2,z3,z4,z5,z6]),(1,[z1,z38,z3,z4,z5,z6]),(0,[z39,z1,z2,z3,z5,z6,z40])],[(0,[z18,z1,z2,z41,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z42,z6]),(1,[z43,z2,z3,z4,z5,z6]),(0,[z44,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z45,z6]),(0,[z46,z1,z2,z3,z4,z5,z6])]],
   [[],[(0,[z47,z1,z2,z3,z4,z5,z6]),(0,[z48,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z49,z6]),(0,[z50,z1,z2,z4,z5,z51,z6]),(0,[z1,z2,z3,z52,z4,z5,z6]),(0,[z1,z2,z3,z4,z53,z6,z54]),(0,[z1,z2,z3,z4,z55,z6,z54])],[(0,[z1,z56,z3,z4,z5,z51,z6]),(0,[z57,z1,z2,z3,z4,z5,z6]),(0,[z58,z2,z3,z4,z59,z5,z6]),(0,[z60,z1,z2,z3,z4,z5,z61]),(0,[z62,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z63,z4,z5,z6]),(1,[z64,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z65]),(1,[z66,z1,z3,z4,z5,z6])],[(0,[z67,z1,z2,z3,z4,z5,z6]),(0,[z68,z1,z2,z4,z11,z5,z6]),(0,[z1,z69,z2,z3,z4,z51,z6]),(0,[z1,z2,z70,z3,z4,z5,z6]),(1,[z2,z3,z4,z71,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z72])],[(0,[z23,z2,z56,z3,z4,z5,z6]),(0,[z73,z1,z74,z3,z4,z5,z6]),(0,[z2,z3,z75,z4,z76,z5,z6]),(1,[z1,z2,z3,z5,z6,z72])],[(0,[z2,z41,z3,z4,z5,z77,z6]),(0,[z1,z2,z3,z4,z78,z5,z6]),(0,[z1,z2,z3,z4,z5,z79,z6]),(0,[z1,z2,z3,z4,z5,z80,z6]),(0,[z81,z1,z2,z3,z4,z5,z6])],[(0,[z82,z1,z2,z3,z4,z5,z20]),(0,[z26,z1,z2,z83,z4,z5,z6]),(0,[z1,z2,z84,z3,z4,z5,z6])],[(0,[z85,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z86,z5,z6]),(0,[z1,z2,z3,z4,z87,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z88]),(0,[z1,z2,z3,z4,z5,z6,z89])]],
   [[(0,[z1,z2,z3,z4,z90,z5,z6]),(0,[z1,z2,z91,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z92]),(0,[z18,z1,z2,z3,z93,z4,z6]),(0,[z1,z2,z3,z94,z4,z5,z6])],[(0,[z1,z2,z3,z4,z95,z5,z6]),(0,[z23,z1,z2,z96,z4,z5,z6]),(0,[z97,z1,z2,z3,z4,z5,z77]),(0,[z98,z1,z3,z4,z11,z5,z6]),(0,[z1,z2,z3,z4,z5,z99,z6]),(0,[z1,z2,z100,z3,z4,z5,z6]),(1,[z1,z2,z4,z5,z6,z101])],[(0,[z102,z1,z74,z3,z4,z5,z6]),(0,[z1,z2,z103,z56,z3,z4,z6]),(0,[z1,z2,z3,z4,z5,z6,z104]),(0,[z105,z1,z2,z3,z4,z5,z6]),(0,[z37,z1,z2,z3,z5,z106,z6])],[(1,[z1,z2,z107,z4,z5,z6]),(0,[z1,z2,z3,z108,z4,z5,z6]),(0,[z1,z2,z3,z4,z109,z5,z6]),(0,[z1,z2,z110,z3,z4,z5,z6]),(0,[z111,z1,z112,z3,z4,z5,z6]),(0,[z1,z113,z2,z3,z4,z5,z6])],[(0,[z111,z1,z74,z3,z4,z5,z6])],[(0,[z97,z2,z3,z114,z4,z5,z6]),(0,[z115,z116,z2,z3,z4,z5,z6]),(1,[z1,z2,z3,z4,z117,z6]),(1,[z118,z1,z3,z4,z5,z6])],[(0,[z1,z119,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z120,z6]),(0,[z1,z3,z121,z4,z122,z5,z6]),(0,[z123,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z124,z3,z4,z5,z6])],[(0,[z1,z2,z3,z125,z4,z5,z6]),(0,[z1,z2,z3,z126,z4,z5,z6]),(0,[z23,z2,z3,z4,z76,z5,z6]),(0,[z1,z2,z3,z127,z4,z5,z6]),(1,[z17,z1,z2,z128,z5,z6]),(0,[z26,z1,z2,z3,z4,z5,z6])]],
   [[(1,[z1,z2,z15,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z61])],[(0,[z58,z1,z2,z3,z4,z24,z6]),(1,[z1,z129,z3,z4,z5,z6]),(0,[z2,z3,z130,z4,z131,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z132])],[(1,[z133,z2,z3,z4,z5,z6])],[(0,[z134,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z135,z5,z6]),(0,[z1,z2,z3,z4,z136,z5,z6]),(0,[z1,z2,z3,z93,z4,z5,z6])],[(0,[z1,z2,z137,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z138,z5,z6]),(0,[z1,z2,z3,z4,z139,z5,z6]),(0,[z140,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z141,z6]),(0,[z142,z1,z2,z3,z4,z5,z6]),(0,[z1,z3,z143,z4,z5,z144,z6]),(0,[z26,z1,z2,z3,z5,z6,z54]),(0,[z145,z1,z2,z4,z5,z6,z40])],[(0,[z58,z2,z3,z75,z4,z5,z6]),(0,[z146,z1,z2,z3,z4,z5,z6]),(0,[z147,z1,z2,z3,z4,z5,z6]),(0,[z1,z148,z2,z3,z4,z5,z6]),(0,[z1,z2,z121,z4,z5,z149,z6])],[(0,[z150,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z151,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z152,z6]),(0,[z153,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z154,z5,z6]),(0,[z1,z2,z155,z3,z4,z5,z6])]],
   [[(0,[z1,z2,z156,z3,z4,z5,z6]),(0,[z1,z2,z157,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z158])],[(0,[z159,z1,z2,z3,z4,z5,z6]),(0,[z18,z1,z2,z75,z4,z5,z6]),(0,[z115,z23,z1,z2,z3,z4,z6]),(0,[z18,z98,z1,z2,z4,z5,z6]),(0,[z28,z1,z2,z3,z11,z5,z6]),(0,[z111,z1,z2,z3,z4,z5,z144]),(0,[z1,z2,z3,z160,z4,z5,z6])],[(0,[z1,z2,z3,z161,z4,z5,z6]),(0,[z162,z1,z2,z3,z4,z5,z6]),(0,[z1,z74,z3,z4,z5,z144,z6]),(0,[z1,z2,z3,z4,z5,z6,z163]),(0,[z1,z2,z3,z164,z4,z5,z6]),(0,[z1,z2,z3,z4,z165,z5,z6]),(0,[z1,z166,z2,z3,z11,z5,z6]),(0,[z1,z2,z4,z5,z99,z51,z6]),(0,[z1,z2,z167,z3,z4,z5,z6])],[(0,[z1,z2,z3,z168,z4,z5,z6]),(0,[z169,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z170,z5,z6]),(0,[z1,z171,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z172,z4,z5,z6]),(1,[z1,z2,z4,z173,z5,z6]),(1,[z1,z2,z4,z174,z5,z6]),(0,[z2,z3,z4,z5,z6,z175,z40])],[(0,[z176,z1,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z76,z5,z24,z6])],[(0,[z1,z2,z3,z4,z5,z177,z6]),(0,[z1,z2,z3,z4,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z178]),(0,[z1,z2,z3,z4,z179,z5,z6]),(0,[z1,z180,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z181,z6]),(0,[z182,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z183,z6]),(0,[z28,z43,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z184,z4,z5,z6])]],
   [[(0,[z1,z2,z3,z4,z185,z5,z6]),(0,[z1,z186,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z187,z5,z6]),(0,[z115,z1,z2,z3,z4,z51,z6]),(0,[z1,z188,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z189])],[(0,[z73,z2,z3,z4,z5,z24,z6]),(0,[z190,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z191,z6]),(0,[z192,z1,z2,z3,z4,z5,z6]),(0,[z17,z1,z2,z7,z4,z5,z6])],[(0,[z17,z1,z193,z2,z4,z5,z6]),(0,[z1,z193,z2,z4,z8,z5,z6]),(0,[z1,z2,z7,z4,z8,z5,z6])],[(0,[z1,z2,z194,z3,z4,z5,z6]),(0,[z1,z2,z3,z195,z4,z5,z6]),(0,[z196,z1,z2,z3,z4,z5,z6]),(0,[z1,z188,z3,z121,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z197]),(0,[z1,z2,z3,z4,z198,z5,z6]),(0,[z199,z2,z3,z4,z5,z6,z200]),(0,[z1,z2,z3,z4,z5,z6,z54])],[(1,[z1,z2,z96,z4,z5,z6]),(0,[z23,z1,z2,z3,z4,z76,z6]),(0,[z98,z1,z2,z112,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z201]),(0,[z202,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z203,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z204,z6])]],
   [[(0,[z1,z2,z3,z205,z4,z5,z6]),(0,[z98,z1,z2,z4,z5,z6,z200]),(0,[z17,z1,z2,z3,z128,z5,z6]),(0,[z1,z2,z3,z4,z5,z206,z6]),(0,[z133,z2,z3,z121,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z207,z6]),(0,[z1,z2,z3,z4,z117,z5,z6])],[(0,[z208,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z209,z4,z5,z6]),(0,[z1,z166,z3,z4,z5,z6,z210]),(1,[z2,z3,z4,z131,z5,z6])],[(0,[z211,z212,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z213,z4,z5,z6]),(1,[z1,z2,z3,z13,z93,z4])],[(1,[z102,z56,z3,z4,z5,z6]),(0,[z73,z74,z2,z3,z4,z5,z6]),(0,[z1,z2,z214,z3,z4,z5,z6]),(0,[z1,z2,z3,z215,z4,z5,z6]),(0,[z28,z1,z3,z4,z11,z5,z6]),(0,[z26,z9,z2,z3,z4,z5,z6]),(0,[z1,z38,z2,z3,z4,z5,z6]),(1,[z1,z3,z4,z5,z6,z158])],[(0,[z212,z73,z2,z3,z4,z5,z6]),(0,[z1,z2,z75,z121,z4,z5,z6]),(1,[z212,z2,z41,z4,z5,z6]),(0,[z98,z1,z2,z121,z4,z5,z6]),(0,[z1,z216,z2,z3,z4,z5,z6]),(0,[z217,z1,z2,z3,z4,z5,z6])],[(0,[z2,z56,z3,z4,z5,z77,z6]),(0,[z1,z56,z3,z4,z5,z144,z6]),(0,[z218,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z41,z4,z8,z5,z6]),(0,[z48,z2,z3,z4,z59,z5,z6]),(1,[z28,z1,z3,z11,z5,z6]),(1,[z115,z1,z3,z4,z51,z6]),(0,[z1,z219,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z220,z4,z5,z6]),(0,[z37,z1,z2,z3,z4,z5,z6])],[(1,[z221,z1,z2,z4,z5,z6]),(0,[z222,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z223,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z224])],[(0,[z225,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z226,z6]),(0,[z1,z2,z3,z4,z5,z6,z227]),(0,[z1,z2,z228,z3,z4,z5,z6]),(0,[z1,z3,z4,z5,z144,z6,z210]),(0,[z82,z17,z1,z2,z4,z5,z6])]],
   [[(0,[z1,z112,z3,z4,z11,z5,z6]),(0,[z133,z1,z2,z3,z4,z5,z6]),(0,[z199,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z13,z93,z4,z5])],[(0,[z97,z1,z2,z3,z4,z5,z6]),(0,[z196,z229,z2,z3,z4,z5,z6]),(0,[z37,z1,z2,z3,z4,z230,z6]),(0,[z26,z1,z38,z3,z4,z5,z6])],[(0,[z97,z2,z56,z3,z4,z5,z6]),(0,[z48,z1,z2,z3,z114,z5,z6]),(0,[z1,z2,z3,z231,z4,z5,z6]),(1,[z111,z1,z3,z4,z5,z210]),(0,[z232,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z233,z4,z5,z6]),(0,[z234,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z235,z4,z5,z6]),(0,[z1,z2,z7,z3,z4,z14,z6])],[(0,[z236,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z237,z6]),(0,[z1,z2,z238,z3,z4,z5,z6]),(0,[z1,z3,z4,z11,z5,z6,z210]),(0,[z1,z69,z2,z3,z4,z5,z6]),(0,[z1,z2,z12,z4,z5,z20,z6])],[(0,[z239,z1,z2,z168,z4,z5,z6]),(0,[z240,z1,z2,z3,z4,z5,z6]),(1,[z98,z1,z241,z4,z5,z6]),(0,[z242,z1,z2,z3,z4,z5,z6]),(0,[z17,z1,z2,z4,z5,z20,z6]),(0,[z2,z3,z121,z4,z71,z5,z6]),(1,[z26,z1,z2,z3,z5,z54])],[(0,[z1,z2,z3,z4,z243,z5,z6]),(0,[z17,z1,z2,z41,z4,z5,z6]),(0,[z1,z2,z3,z244,z4,z5,z6]),(1,[z245,z2,z3,z4,z5,z6]),(0,[z1,z2,z91,z3,z128,z5,z6]),(0,[z246,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z247,z5,z6])],[(0,[z1,z2,z3,z4,z248,z5,z6]),(0,[z249,z1,z2,z3,z4,z5,z6]),(0,[z250,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z251,z6]),(0,[z252,z1,z2,z3,z4,z5,z6]),(0,[z253,z1,z2,z3,z4,z5,z6])]],
   [[(0,[z1,z2,z254,z3,z4,z5,z6]),(0,[z28,z1,z166,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z255,z5,z6]),(0,[z50,z1,z2,z3,z4,z5,z6]),(0,[z111,z1,z3,z4,z5,z6,z210]),(0,[z1,z2,z3,z256,z4,z5,z6]),(0,[z1,z2,z3,z93,z4,z6,z40])],[(0,[z1,z2,z107,z56,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z257]),(0,[z1,z193,z112,z3,z4,z5,z6]),(0,[z258,z1,z2,z3,z4,z5,z6])],[(0,[z58,z1,z2,z3,z4,z76,z6]),(0,[z259,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z260,z4,z5,z6]),(0,[z1,z2,z3,z4,z261,z5,z6])],[(0,[z1,z2,z3,z4,z262,z5,z6]),(0,[z98,z1,z3,z4,z5,z144,z6]),(0,[z229,z2,z263,z3,z4,z5,z6]),(0,[z1,z2,z264,z4,z5,z144,z6]),(0,[z1,z2,z3,z4,z5,z6,z265]),(0,[z37,z1,z2,z3,z130,z5,z6])],[(0,[z102,z73,z2,z3,z4,z5,z6]),(0,[z239,z60,z2,z3,z4,z5,z6]),(0,[z97,z2,z3,z4,z76,z5,z6]),(0,[z1,z2,z4,z8,z5,z20,z6])],[(0,[z1,z166,z112,z3,z4,z5,z6]),(1,[z1,z2,z4,z5,z6,z266])],[(0,[z2,z3,z114,z4,z5,z77,z6]),(0,[z1,z2,z267,z3,z4,z5,z6]),(0,[z268,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z269]),(0,[z1,z2,z3,z4,z5,z270,z6]),(0,[z1,z2,z3,z4,z5,z6,z271]),(0,[z1,z2,z4,z14,z5,z272,z6])]],
   [[(0,[z1,z2,z3,z273,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z274,z6]),(0,[z1,z2,z3,z275,z4,z5,z6]),(0,[z1,z166,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z276]),(0,[z26,z1,z2,z3,z4,z117,z6])],[(0,[z1,z69,z56,z3,z4,z5,z6]),(1,[z1,z2,z277,z4,z5,z6]),(0,[z1,z2,z278,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z279,z5,z6]),(0,[z2,z3,z4,z5,z280,z51,z6]),(0,[z281,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z14,z5,z6]),(0,[z1,z2,z3,z4,z282,z5,z6])],[(0,[z283,z1,z2,z3,z4,z5,z6]),(0,[z115,z58,z1,z2,z3,z4,z6]),(0,[z60,z2,z3,z4,z5,z77,z6]),(0,[z284,z1,z2,z3,z4,z5,z6]),(0,[z285,z1,z2,z3,z4,z5,z6]),(0,[z26,z1,z2,z91,z3,z5,z6])],[(0,[z1,z2,z3,z286,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z287,z6])],[(0,[z288,z1,z2,z3,z4,z5,z6]),(1,[z1,z2,z4,z289,z5,z6]),(0,[z1,z2,z3,z4,z5,z51,z6]),(0,[z26,z113,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z290,z6]),(0,[z1,z2,z3,z4,z291,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z292]),(0,[z1,z229,z3,z4,z5,z144,z6]),(0,[z1,z2,z3,z13,z4,z5,z6])],[(1,[z293,z1,z2,z3,z4,z6]),(0,[z1,z2,z3,z4,z5,z294,z6]),(0,[z1,z2,z3,z4,z295,z5,z6]),(0,[z1,z2,z296,z3,z4,z5,z6]),(0,[z297,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z298])],[(0,[z1,z2,z3,z299,z4,z5,z6]),(0,[z1,z2,z3,z4,z300,z5,z6])]],
   [[(0,[z73,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z301,z3,z4,z5,z6]),(0,[z239,z2,z41,z3,z4,z5,z6]),(0,[z1,z2,z3,z302,z4,z5,z6]),(0,[z1,z2,z3,z303,z4,z5,z6]),(0,[z304,z1,z2,z3,z4,z5,z6]),(0,[z1,z3,z4,z154,z5,z144,z6])],[(0,[z305,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z306]),(0,[z307,z1,z2,z3,z4,z5,z6]),(0,[z308,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z13,z4,z230,z6])],[],[(0,[z1,z2,z3,z4,z5,z309,z6]),(0,[z1,z2,z3,z4,z5,z6,z310]),(1,[z1,z2,z3,z4,z230,z40])],[(0,[z58,z1,z311,z3,z4,z5,z6]),(0,[z1,z193,z2,z12,z4,z5,z6]),(1,[z68,z1,z2,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z312,z6]),(0,[z1,z2,z3,z4,z128,z5,z6]),(0,[z1,z2,z7,z12,z4,z5,z6]),(0,[z1,z2,z3,z313,z4,z5,z6]),(0,[z1,z2,z314,z3,z4,z5,z6])],[(0,[z1,z166,z56,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z315]),(0,[z1,z2,z3,z316,z4,z5,z6]),(1,[z1,z166,z3,z143,z5,z6]),(0,[z317,z1,z2,z3,z4,z5,z6]),(0,[z318,z1,z2,z3,z4,z5,z6])],[(0,[z102,z1,z2,z3,z4,z5,z6]),(0,[z97,z211,z2,z3,z4,z5,z6]),(0,[z319,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z320,z5,z6]),(0,[z1,z166,z3,z143,z4,z5,z6]),(1,[z1,z2,z3,z25,z4,z6])],[(0,[z1,z2,z3,z321,z4,z5,z6]),(0,[z23,z1,z69,z2,z3,z4,z6]),(0,[z1,z2,z3,z4,z322,z5,z6]),(0,[z1,z116,z2,z3,z4,z5,z6]),(1,[z50,z1,z2,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z323]),(0,[z1,z2,z3,z324,z4,z5,z6]),(0,[z2,z3,z4,z5,z6,z89,z54]),(0,[z1,z2,z3,z4,z325,z5,z6]),(0,[z1,z326,z2,z3,z4,z5,z6])]],
   [[(0,[z1,z2,z12,z75,z4,z5,z6]),(0,[z327,z1,z2,z3,z4,z5,z6]),(0,[z111,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z328,z6]),(0,[z1,z2,z12,z3,z4,z5,z200]),(0,[z1,z2,z3,z25,z4,z6,z200]),(1,[z2,z3,z4,z5,z6,z89])],[(0,[z17,z1,z2,z75,z4,z5,z6]),(0,[z1,z329,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z330]),(0,[z17,z98,z1,z2,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z280,z6]),(1,[z2,z3,z94,z4,z5,z6])],[(1,[z1,z311,z3,z4,z5,z6]),(0,[z1,z2,z4,z5,z144,z6,z266]),(0,[z1,z2,z3,z4,z53,z5,z6]),(0,[z1,z2,z3,z4,z55,z5,z6])],[(0,[z1,z2,z3,z331,z4,z5,z6]),(0,[z97,z1,z2,z277,z4,z5,z6]),(0,[z1,z2,z3,z332,z4,z5,z6]),(0,[z1,z2,z3,z333,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z334])],[(0,[z26,z17,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z335,z4,z5,z6]),(0,[z82,z1,z2,z4,z8,z5,z6]),(1,[z113,z2,z3,z4,z5,z6])],[(0,[z73,z1,z56,z3,z4,z5,z6]),(0,[z336,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z337,z4,z5,z6]),(0,[z318,z2,z3,z4,z5,z6,z40]),(0,[z1,z2,z3,z338,z4,z5,z6])],[(0,[z1,z2,z41,z12,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z339,z6]),(0,[z1,z2,z3,z4,z5,z6,z340]),(0,[z1,z2,z91,z4,z5,z6,z200]),(1,[z18,z1,z2,z4,z149,z6]),(0,[z1,z2,z3,z4,z5,z341,z6])],[(1,[z1,z2,z342,z4,z5,z6]),(0,[z343,z1,z2,z3,z4,z5,z6])]],
   [[(0,[z1,z2,z3,z4,z5,z344,z6]),(0,[z345,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z346,z5,z6]),(0,[z347,z1,z2,z3,z4,z5,z6]),(0,[z348,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z349,z4,z5,z6])],[(0,[z211,z1,z2,z3,z4,z5,z6]),(0,[z350,z1,z2,z3,z4,z5,z6])],[(0,[z351,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z91,z121,z4,z5,z6])],[(0,[z102,z1,z56,z3,z4,z5,z6]),(0,[z352,z1,z2,z3,z4,z5,z6]),(0,[z353,z2,z3,z4,z5,z51,z6]),(0,[z1,z2,z3,z4,z354,z5,z6])],[(0,[z1,z2,z3,z4,z355,z5,z6]),(0,[z1,z2,z4,z128,z5,z6,z200]),(0,[z1,z2,z3,z4,z5,z6,z356])],[(0,[z111,z1,z56,z3,z4,z5,z6]),(0,[z357,z2,z3,z130,z4,z5,z6]),(1,[z1,z2,z3,z4,z53,z6])],[(0,[z1,z2,z3,z4,z358,z5,z6]),(0,[z1,z193,z2,z241,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z359]),(0,[z111,z1,z3,z143,z4,z5,z6]),(0,[z1,z360,z2,z3,z4,z5,z6])],[(0,[z361,z1,z2,z3,z4,z5,z6]),(0,[z64,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z362,z4,z5,z6]),(0,[z363,z1,z2,z3,z4,z5,z6])]],
   [[(0,[z364,z1,z2,z3,z4,z5,z6]),(0,[z1,z3,z4,z154,z5,z51,z6]),(0,[z1,z3,z130,z4,z365,z5,z6]),(0,[z1,z2,z3,z366,z4,z5,z6])],[(0,[z1,z2,z3,z367,z4,z5,z6]),(0,[z1,z2,z3,z121,z4,z6,z92]),(0,[z1,z2,z3,z368,z4,z5,z6]),(0,[z1,z2,z3,z4,z369,z5,z6]),(0,[z1,z2,z3,z4,z5,z27,z6])],[(0,[z1,z2,z3,z370,z4,z5,z6]),(0,[z371,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z372,z4,z5,z6]),(0,[z1,z373,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z374,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z375,z6]),(0,[z1,z376,z3,z130,z4,z5,z6])],[(1,[z48,z2,z3,z59,z5,z6]),(0,[z1,z377,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z8,z5,z6]),(0,[z1,z378,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z379,z5,z6]),(0,[z58,z239,z2,z3,z4,z5,z6]),(0,[z380,z1,z2,z3,z4,z5,z6])],[(0,[z381,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z382,z4,z5,z6]),(0,[z58,z1,z69,z2,z3,z4,z6]),(1,[z1,z2,z91,z121,z5,z6]),(1,[z357,z2,z3,z4,z5,z6])],[(0,[z1,z2,z103,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z101])],[(0,[z1,z2,z3,z383,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z384]),(0,[z1,z2,z3,z4,z385,z5,z6]),(0,[z1,z2,z3,z130,z4,z14,z6])]],
   [[(1,[z1,z186,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z386]),(0,[z387,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z388]),(0,[z1,z2,z3,z5,z106,z6,z54])],[(0,[z1,z2,z3,z389,z4,z5,z6]),(1,[z1,z2,z4,z5,z99,z6]),(0,[z1,z2,z7,z3,z4,z149,z6])],[(0,[z1,z2,z3,z390,z4,z5,z6]),(0,[z391,z1,z2,z3,z4,z5,z6]),(0,[z1,z229,z2,z3,z4,z5,z144]),(0,[z1,z2,z3,z392,z4,z5,z6])],[(0,[z97,z2,z3,z4,z5,z6,z61]),(0,[z98,z1,z3,z241,z4,z5,z6]),(0,[z1,z2,z4,z5,z149,z6,z200])],[(0,[z393,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z394,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z395,z6]),(0,[z1,z2,z396,z3,z4,z5,z6]),(0,[z1,z2,z83,z3,z4,z5,z6])],[(0,[z2,z56,z3,z4,z5,z24,z6]),(0,[z1,z2,z3,z4,z5,z6,z397]),(0,[z1,z2,z3,z4,z5,z24,z6]),(0,[z1,z2,z3,z4,z398,z5,z6]),(0,[z82,z1,z2,z3,z4,z5,z6]),(0,[z1,z399,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z400]),(0,[z1,z2,z3,z4,z5,z401,z6]),(0,[z1,z2,z121,z4,z5,z20,z6])],[(0,[z1,z2,z3,z402,z4,z5,z6]),(0,[z23,z1,z2,z215,z4,z5,z6]),(0,[z1,z2,z3,z403,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z144,z6]),(1,[z1,z2,z3,z4,z6,z92]),(0,[z404,z2,z7,z3,z4,z5,z6]),(1,[z199,z2,z3,z4,z5,z6]),(0,[z1,z2,z405,z3,z4,z5,z6])]],
   [[(0,[z58,z2,z3,z4,z5,z77,z6]),(0,[z1,z2,z3,z4,z5,z77,z6]),(0,[z1,z2,z3,z4,z5,z6,z406])],[(0,[z221,z1,z2,z3,z4,z5,z6]),(0,[z239,z2,z3,z114,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z407]),(0,[z1,z2,z3,z4,z365,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z408]),(0,[z1,z2,z3,z409,z4,z5,z6]),(0,[z1,z2,z3,z5,z6,z72,z200]),(0,[z37,z1,z2,z3,z93,z4,z6])],[(0,[z1,z2,z3,z4,z5,z6,z6]),(1,[z1,z193,z112,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z410,z6]),(0,[z1,z2,z7,z3,z4,z8,z6]),(0,[z411,z1,z2,z3,z5,z6,z200])],[(0,[z73,z2,z3,z4,z59,z5,z6]),(0,[z28,z1,z2,z3,z143,z5,z6]),(0,[z1,z2,z3,z4,z5,z412,z6]),(0,[z1,z2,z3,z14,z5,z6,z19])],[(0,[z1,z2,z3,z4,z5,z5,z6]),(1,[z1,z2,z278,z4,z5,z6]),(1,[z413,z2,z3,z4,z5,z6]),(0,[z1,z166,z2,z3,z143,z5,z6]),(0,[z1,z2,z3,z414,z4,z5,z6]),(0,[z26,z1,z2,z3,z14,z5,z6])],[(0,[z1,z2,z415,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z416]),(0,[z1,z2,z3,z4,z5,z417,z6]),(0,[z1,z2,z3,z4,z6,z40,z19])],[(0,[z115,z64,z2,z3,z4,z5,z6]),(0,[z18,z1,z2,z3,z4,z14,z6]),(0,[z1,z2,z4,z5,z6,z101,z40])]],
   [[(0,[z1,z2,z3,z4,z418,z5,z6]),(0,[z115,z1,z69,z3,z4,z5,z6]),(0,[z1,z2,z419,z3,z4,z5,z6])],[(0,[z1,z420,z2,z3,z4,z5,z6]),(0,[z239,z1,z2,z3,z59,z5,z6]),(0,[z1,z2,z421,z3,z4,z5,z6]),(0,[z422,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z423]),(0,[z1,z424,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z425]),(0,[z1,z376,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z173,z5,z6])],[(0,[z426,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z427,z3,z4,z5,z6]),(0,[z428,z1,z2,z3,z4,z5,z6]),(0,[z1,z166,z229,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z429,z6]),(0,[z1,z2,z3,z93,z4,z230,z5])],[(0,[z1,z2,z430,z3,z4,z5,z6]),(0,[z1,z2,z3,z431,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z432])],[(0,[z1,z2,z3,z3,z4,z5,z6]),(0,[z58,z23,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z433,z5,z6]),(0,[z1,z2,z3,z434,z4,z5,z6]),(0,[z1,z2,z3,z435,z4,z5,z6])],[(0,[z436,z1,z2,z3,z4,z5,z6]),(0,[z437,z1,z2,z3,z4,z5,z6]),(0,[z82,z1,z2,z12,z4,z5,z6])],[(0,[z1,z2,z75,z4,z8,z5,z6]),(1,[z1,z396,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z438]),(0,[z118,z1,z3,z4,z5,z6,z40])],[(0,[z1,z2,z3,z4,z439,z5,z6]),(0,[z1,z2,z3,z4,z440,z5,z6]),(0,[z1,z193,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z441]),(0,[z442,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z7,z3,z4,z5,z6]),(0,[z443,z1,z2,z3,z4,z5,z6])]],
   [[(0,[z212,z1,z2,z3,z4,z5,z6]),(0,[z60,z1,z2,z3,z4,z5,z77]),(0,[z115,z1,z3,z4,z11,z5,z6]),(0,[z1,z2,z3,z14,z5,z106,z6]),(0,[z444,z1,z2,z3,z4,z5,z6])],[(0,[z445,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z446,z5,z6]),(0,[z212,z2,z56,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z447,z5,z6]),(0,[z1,z69,z3,z4,z154,z5,z6]),(0,[z39,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z448,z5,z6]),(0,[z211,z1,z193,z2,z4,z5,z6]),(0,[z449,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z450,z4,z5,z6]),(0,[z451,z1,z2,z3,z4,z5,z6]),(0,[z1,z69,z2,z3,z4,z154,z6]),(0,[z1,z452,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z453,z4,z5,z6]),(0,[z454,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z7,z3,z4,z230,z6]),(1,[z1,z3,z4,z365,z5,z6])],[(0,[z455,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z456])],[(0,[z211,z2,z3,z4,z59,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z457]),(0,[z1,z458,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z459,z4,z5,z6]),(1,[z1,z2,z12,z4,z5,z20])],[(0,[z1,z2,z460,z3,z4,z5,z6]),(0,[z60,z1,z461,z3,z4,z5,z6]),(0,[z68,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z462,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z463,z5,z6])],[(1,[z73,z74,z3,z4,z5,z6]),(0,[z1,z2,z3,z464,z4,z5,z6]),(0,[z97,z1,z2,z278,z4,z5,z6]),(0,[z1,z2,z465,z3,z4,z5,z6]),(0,[z26,z1,z2,z3,z4,z5,z106])]],
   [[(0,[z73,z2,z3,z75,z4,z5,z6]),(1,[z1,z415,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z466,z5,z6]),(0,[z1,z2,z3,z4,z467,z5,z6]),(0,[z1,z2,z468,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z469])],[(0,[z1,z2,z41,z3,z4,z5,z6]),(0,[z470,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z471,z6]),(0,[z1,z2,z96,z3,z4,z5,z6]),(0,[z1,z472,z2,z3,z4,z5,z6]),(0,[z111,z1,z229,z3,z4,z5,z6]),(0,[z1,z2,z263,z3,z4,z5,z6]),(0,[z202,z1,z2,z4,z5,z6,z54]),(0,[z1,z2,z3,z13,z93,z4,z6])],[(0,[z74,z2,z56,z3,z4,z5,z6]),(0,[z1,z2,z3,z473,z4,z5,z6]),(0,[z97,z1,z2,z3,z4,z5,z61]),(0,[z1,z2,z3,z4,z5,z6,z474]),(0,[z2,z7,z3,z94,z4,z5,z6]),(0,[z1,z2,z3,z4,z247,z6,z200]),(1,[z39,z1,z2,z3,z5,z6])],[(0,[z212,z2,z3,z4,z76,z5,z6]),(0,[z475,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z264,z3,z4,z5,z6]),(0,[z1,z2,z476,z3,z4,z5,z6])],[(0,[z1,z2,z477,z3,z4,z5,z6]),(0,[z48,z1,z186,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z478,z6]),(0,[z115,z1,z166,z3,z4,z5,z6]),(0,[z1,z166,z3,z4,z154,z5,z6]),(0,[z1,z2,z3,z479,z4,z5,z6])],[(0,[z2,z3,z114,z4,z59,z5,z6]),(0,[z1,z2,z3,z4,z480,z5,z6]),(1,[z404,z2,z3,z4,z5,z6])],[(0,[z481,z1,z2,z3,z4,z5,z6]),(0,[z48,z239,z2,z3,z4,z5,z6]),(0,[z482,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z483,z3,z4,z5,z6]),(0,[z1,z2,z3,z484,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z485]),(0,[z1,z486,z2,z3,z4,z5,z6]),(1,[z2,z3,z4,z5,z6,z298]),(0,[z66,z1,z2,z3,z4,z5,z6]),(0,[z66,z1,z3,z4,z5,z6,z200]),(0,[z1,z2,z3,z4,z5,z272,z6])]],
   [[(0,[z487,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z488,z5,z6]),(0,[z1,z489,z2,z3,z4,z5,z6]),(0,[z111,z1,z2,z3,z4,z5,z210]),(1,[z2,z263,z3,z4,z5,z6]),(0,[z17,z1,z2,z3,z121,z5,z6]),(0,[z1,z2,z3,z4,z490,z5,z6])],[(0,[z1,z2,z3,z4,z491,z5,z6]),(0,[z60,z2,z3,z4,z59,z5,z6]),(0,[z1,z492,z2,z3,z4,z5,z6])],[(0,[z102,z2,z56,z3,z4,z5,z6]),(0,[z1,z493,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z494,z6]),(0,[z1,z2,z12,z3,z4,z5,z20]),(1,[z1,z376,z3,z4,z5,z6])],[(1,[z211,z2,z75,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z495,z6]),(0,[z1,z2,z3,z4,z5,z6,z496]),(0,[z18,z1,z2,z4,z128,z5,z6])],[(0,[z293,z1,z2,z56,z3,z4,z6]),(0,[z1,z2,z41,z4,z5,z6,z200]),(0,[z1,z2,z3,z4,z5,z6,z497]),(0,[z115,z1,z2,z3,z4,z5,z6]),(1,[z1,z69,z3,z4,z154,z6]),(0,[z17,z1,z2,z3,z5,z106,z6]),(0,[z1,z2,z3,z4,z5,z498,z6])],[(0,[z211,z1,z2,z41,z4,z5,z6]),(0,[z239,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z499,z3,z4,z5,z6]),(0,[z28,z413,z2,z3,z4,z5,z6]),(0,[z500,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z501,z3,z4,z5,z6]),(0,[z26,z1,z2,z3,z349,z5,z6])],[(0,[z74,z2,z3,z4,z76,z5,z6]),(0,[z1,z502,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z503,z5,z6]),(1,[z1,z188,z3,z4,z5,z6])],[(0,[z2,z41,z3,z4,z59,z5,z6]),(0,[z1,z2,z3,z4,z5,z504,z6]),(0,[z1,z2,z3,z4,z505,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z506])]],
   [[(0,[z1,z3,z4,z11,z154,z5,z6]),(1,[z116,z2,z3,z4,z5,z6]),(0,[z507,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z342,z130,z4,z5,z6])],[(0,[z211,z2,z3,z75,z4,z5,z6]),(0,[z1,z2,z3,z508,z4,z5,z6]),(1,[z1,z2,z256,z4,z5,z6])],[(0,[z509,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z510,z4,z5,z6]),(1,[z2,z3,z4,z5,z280,z6]),(0,[z1,z2,z3,z4,z511,z5,z6]),(1,[z1,z3,z4,z5,z6,z469]),(0,[z1,z2,z4,z230,z174,z5,z6])],[(0,[z48,z2,z3,z4,z5,z77,z6]),(0,[z1,z2,z3,z4,z5,z512,z6]),(1,[z239,z2,z3,z114,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z266]),(0,[z1,z2,z3,z4,z513,z5,z6])],[(0,[z1,z514,z2,z3,z4,z5,z6])],[(0,[z102,z2,z3,z4,z76,z5,z6]),(0,[z1,z2,z3,z4,z515,z5,z6]),(0,[z1,z2,z3,z4,z5,z516,z6]),(0,[z1,z2,z3,z517,z4,z5,z6]),(0,[z111,z1,z3,z4,z154,z5,z6])],[(0,[z1,z2,z3,z4,z518,z5,z6]),(0,[z1,z2,z3,z4,z5,z519,z6]),(0,[z1,z2,z3,z277,z4,z5,z6]),(0,[z1,z2,z3,z241,z4,z5,z6]),(1,[z353,z2,z3,z4,z5,z6]),(0,[z1,z2,z91,z3,z121,z5,z6]),(1,[z202,z1,z2,z4,z5,z6])],[(1,[z60,z2,z3,z4,z5,z77]),(0,[z1,z2,z3,z4,z5,z6,z520]),(1,[z1,z2,z3,z130,z14,z6])]],
   [[(0,[z521,z1,z2,z3,z4,z5,z6]),(0,[z1,z229,z2,z3,z4,z5,z6]),(1,[z1,z2,z405,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z522,z6]),(0,[z1,z2,z3,z4,z523,z5,z6]),(0,[z28,z1,z3,z4,z5,z144,z6]),(0,[z1,z2,z405,z4,z230,z5,z6])],[(0,[z524,z1,z2,z3,z4,z5,z6]),(0,[z525,z1,z2,z3,z4,z5,z6]),(0,[z1,z526,z2,z3,z4,z5,z6]),(1,[z58,z2,z3,z4,z24,z6]),(0,[z1,z2,z3,z4,z5,z527,z6]),(0,[z1,z2,z91,z3,z5,z106,z6]),(0,[z1,z2,z3,z4,z5,z149,z6])],[(0,[z1,z2,z3,z4,z5,z528,z6]),(0,[z1,z129,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z5,z6,z529,z40])],[(1,[z23,z2,z3,z4,z76,z6]),(0,[z1,z2,z3,z530,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z531,z6]),(0,[z532,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z533,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z534,z6]),(0,[z1,z2,z342,z3,z4,z5,z6])],[(0,[z1,z74,z3,z4,z11,z5,z6]),(0,[z1,z2,z535,z3,z4,z5,z6]),(0,[z536,z1,z2,z3,z4,z5,z6]),(0,[z343,z2,z3,z4,z5,z6,z54])],[(0,[z98,z153,z2,z3,z4,z5,z6]),(0,[z1,z112,z3,z4,z5,z144,z6]),(0,[z18,z1,z2,z4,z5,z149,z6]),(0,[z537,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z538]),(0,[z1,z2,z539,z3,z4,z5,z6]),(0,[z37,z1,z2,z3,z4,z6,z19])]],
   [[(0,[z60,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z461,z3,z4,z5,z6]),(1,[z153,z2,z3,z4,z5,z6]),(0,[z540,z1,z2,z3,z4,z5,z6])],[(0,[z541,z1,z2,z3,z4,z5,z6]),(0,[z542,z1,z2,z3,z4,z5,z6]),(0,[z543,z1,z2,z3,z4,z5,z6]),(0,[z212,z1,z193,z2,z4,z5,z6]),(0,[z1,z2,z3,z4,z544,z5,z6]),(0,[z1,z2,z3,z545,z4,z5,z6])],[(0,[z2,z3,z4,z5,z77,z6,z61]),(0,[z1,z2,z3,z4,z546,z5,z6]),(0,[z17,z1,z2,z91,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z547]),(0,[z1,z2,z3,z4,z14,z6,z40])],[(0,[z2,z41,z3,z75,z4,z5,z6])],[(0,[z548,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z91,z4,z8,z5,z6]),(0,[z26,z37,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z19]),(0,[z1,z2,z3,z549,z4,z5,z6])],[(0,[z48,z1,z415,z3,z4,z5,z6]),(0,[z550,z1,z2,z3,z4,z5,z6]),(0,[z1,z311,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z551]),(0,[z118,z1,z2,z3,z4,z5,z6])],[(0,[z2,z3,z4,z59,z5,z6,z61]),(1,[z82,z1,z2,z4,z5,z200]),(0,[z1,z2,z3,z4,z230,z5,z6])],[(0,[z23,z73,z2,z3,z4,z5,z6]),(0,[z552,z1,z2,z3,z4,z5,z6]),(0,[z1,z553,z2,z3,z4,z5,z6])]],
   [[(0,[z211,z1,z2,z75,z4,z5,z6]),(0,[z58,z2,z3,z4,z5,z24,z6]),(0,[z554,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z13,z4,z5,z40])],[(0,[z555,z1,z2,z3,z4,z5,z6]),(0,[z58,z1,z535,z3,z4,z5,z6]),(0,[z1,z2,z3,z556,z4,z5,z6]),(0,[z557,z1,z2,z3,z4,z5,z6]),(0,[z26,z1,z396,z3,z4,z5,z6])],[(1,[z1,z2,z103,z3,z4,z6]),(0,[z1,z74,z166,z3,z4,z5,z6]),(0,[z1,z2,z3,z114,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z558])],[(0,[z1,z559,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z560,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z210]),(1,[z1,z2,z3,z4,z247,z6]),(0,[z1,z2,z3,z130,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z561])],[(0,[z562,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z563,z4,z5,z6]),(0,[z1,z564,z2,z3,z4,z5,z6]),(1,[z196,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z565,z6]),(0,[z1,z2,z3,z566,z4,z5,z6])],[(0,[z1,z43,z2,z3,z4,z5,z6]),(0,[z18,z1,z2,z91,z4,z5,z6]),(0,[z1,z2,z7,z3,z4,z6,z19]),(0,[z1,z2,z3,z4,z5,z6,z567])],[(0,[z1,z56,z3,z4,z11,z5,z6]),(0,[z568,z1,z2,z3,z4,z5,z6]),(1,[z1,z535,z3,z4,z5,z6]),(0,[z18,z1,z2,z3,z4,z8,z6]),(0,[z1,z2,z3,z130,z4,z230,z6]),(0,[z1,z2,z3,z569,z4,z5,z6])]],
   [[(0,[z570,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z571,z6]),(0,[z1,z2,z3,z4,z5,z106,z6])],[(0,[z1,z74,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z572]),(0,[z58,z74,z2,z3,z4,z5,z6]),(0,[z1,z2,z573,z3,z4,z5,z6]),(0,[z98,z1,z2,z241,z4,z5,z6])],[(0,[z574,z1,z2,z3,z4,z5,z6]),(1,[z1,z461,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z71,z5,z6]),(0,[z82,z18,z1,z2,z4,z5,z6]),(0,[z1,z575,z2,z3,z4,z5,z6]),(0,[z576,z1,z2,z3,z4,z5,z6])],[(0,[z577,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z121,z4,z578,z6]),(0,[z82,z1,z2,z4,z5,z6,z200])],[(0,[z212,z1,z2,z41,z4,z5,z6]),(0,[z97,z58,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z174,z5,z6])],[(0,[z1,z2,z3,z579,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z580])],[(0,[z2,z56,z3,z4,z59,z5,z6]),(0,[z1,z2,z3,z4,z59,z5,z6]),(1,[z1,z2,z168,z4,z5,z6]),(1,[z97,z2,z3,z4,z5,z61]),(0,[z581,z1,z2,z3,z4,z5,z6]),(0,[z82,z1,z2,z121,z4,z5,z6]),(0,[z1,z2,z3,z13,z4,z6,z19])]],
   [[(0,[z23,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z582,z6]),(0,[z1,z2,z121,z4,z128,z5,z6]),(0,[z26,z1,z2,z3,z4,z5,z54]),(0,[z1,z2,z3,z4,z583,z5,z6])],[(0,[z1,z2,z3,z584,z4,z5,z6]),(0,[z98,z1,z2,z4,z8,z5,z6]),(0,[z1,z2,z3,z4,z5,z585,z6]),(0,[z2,z3,z4,z5,z6,z298,z200])],[(0,[z586,z1,z2,z3,z4,z5,z6])],[(0,[z2,z3,z4,z59,z76,z5,z6]),(0,[z1,z2,z587,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z588,z5,z6]),(0,[z18,z1,z2,z3,z4,z5,z6]),(0,[z357,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z589,z6]),(0,[z1,z2,z590,z3,z4,z5,z6]),(0,[z1,z2,z3,z591,z4,z5,z6]),(0,[z1,z2,z3,z4,z592,z5,z6]),(0,[z1,z2,z7,z3,z93,z4,z6]),(0,[z82,z1,z2,z3,z4,z5,z200]),(0,[z1,z2,z3,z593,z4,z5,z6]),(0,[z1,z2,z4,z5,z6,z438,z54])],[(0,[z594,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z595,z3,z4,z5,z6]),(0,[z239,z1,z2,z3,z114,z5,z6]),(0,[z413,z1,z2,z3,z4,z5,z6]),(0,[z111,z28,z1,z3,z4,z5,z6]),(0,[z404,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z349,z4,z5,z54])],[(0,[z1,z2,z3,z4,z596,z5,z6]),(0,[z18,z1,z2,z3,z4,z230,z6]),(0,[z411,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z597,z5,z6])]],
   [[(0,[z1,z2,z3,z4,z5,z6,z598]),(0,[z1,z2,z112,z3,z4,z5,z6]),(1,[z1,z2,z3,z4,z27,z6])],[(0,[z98,z212,z1,z2,z4,z5,z6]),(0,[z239,z1,z2,z15,z4,z5,z6]),(0,[z1,z2,z3,z4,z599,z5,z6]),(0,[z1,z2,z3,z4,z600,z5,z6]),(0,[z1,z2,z12,z4,z128,z5,z6]),(1,[z1,z2,z3,z4,z578,z6])],[(0,[z1,z2,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z601]),(0,[z111,z98,z1,z3,z4,z5,z6]),(0,[z1,z193,z2,z112,z4,z5,z6]),(0,[z602,z1,z2,z3,z4,z5,z6]),(0,[z17,z1,z2,z4,z128,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z200]),(0,[z1,z2,z3,z4,z5,z603,z6])],[(0,[z1,z2,z3,z4,z5,z6,z604]),(0,[z115,z1,z3,z4,z5,z51,z6]),(0,[z605,z1,z2,z3,z4,z5,z6]),(1,[z411,z1,z2,z3,z5,z6])],[(0,[z1,z2,z606,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z607,z6]),(0,[z1,z2,z3,z4,z5,z6,z608]),(0,[z1,z2,z609,z3,z4,z5,z6]),(0,[z1,z3,z4,z5,z6,z469,z200]),(0,[z26,z1,z2,z256,z4,z5,z6])],[(0,[z221,z1,z2,z56,z4,z5,z6]),(0,[z1,z193,z2,z4,z5,z6,z200]),(0,[z1,z2,z7,z4,z5,z6,z200]),(0,[z1,z2,z3,z4,z5,z6,z610]),(0,[z1,z2,z3,z4,z611,z5,z6])],[(1,[z1,z2,z215,z4,z5,z6]),(0,[z1,z2,z3,z121,z4,z5,z6]),(0,[z612,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z613]),(0,[z1,z2,z3,z4,z614,z5,z6]),(0,[z239,z2,z3,z4,z5,z6,z61]),(0,[z1,z2,z3,z4,z615,z5,z6]),(0,[z1,z229,z3,z4,z11,z5,z6]),(0,[z1,z2,z3,z4,z5,z616,z6]),(0,[z1,z2,z3,z4,z617,z5,z6]),(1,[z1,z2,z167,z4,z5,z6])]],
   [[(0,[z618,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z619,z5,z6]),(0,[z620,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z4,z5,z20,z6,z200]),(0,[z1,z2,z3,z349,z4,z5,z106])],[(0,[z1,z193,z2,z121,z4,z5,z6]),(0,[z1,z2,z7,z121,z4,z5,z6]),(0,[z1,z2,z3,z4,z621,z5,z6]),(0,[z1,z3,z4,z5,z6,z158,z40])],[(0,[z98,z211,z1,z2,z4,z5,z6]),(0,[z1,z2,z3,z4,z622,z5,z6]),(0,[z111,z115,z1,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z623,z5,z6]),(0,[z1,z2,z3,z624,z4,z5,z6])],[(0,[z2,z56,z3,z75,z4,z5,z6]),(0,[z1,z2,z3,z75,z4,z5,z6]),(0,[z625,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z626]),(0,[z98,z1,z166,z3,z4,z5,z6]),(1,[z1,z2,z83,z4,z5,z6]),(0,[z1,z2,z3,z627,z4,z5,z6])],[(0,[z97,z48,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z628,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z629]),(0,[z1,z2,z3,z4,z230,z6,z40])],[(0,[z1,z2,z630,z3,z4,z5,z6]),(0,[z1,z112,z3,z241,z4,z5,z6]),(0,[z631,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z91,z12,z4,z5,z6]),(0,[z1,z2,z3,z4,z122,z5,z6])],[(0,[z1,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z632,z5,z6]),(0,[z73,z239,z2,z3,z4,z5,z6]),(0,[z58,z1,z2,z3,z4,z5,z6]),(0,[z1,z633,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z634,z5,z6]),(0,[z1,z2,z3,z130,z14,z5,z6]),(0,[z1,z2,z3,z4,z230,z5,z40])],[(0,[z1,z2,z56,z3,z4,z5,z6]),(0,[z212,z1,z2,z75,z4,z5,z6]),(0,[z635,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z636,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z637]),(0,[z638,z1,z2,z3,z4,z5,z6])]],
   [[(0,[z1,z2,z3,z4,z5,z639,z6]),(0,[z1,z2,z3,z143,z4,z5,z6]),(0,[z640,z1,z2,z3,z4,z5,z6])],[(0,[z102,z58,z2,z3,z4,z5,z6]),(0,[z239,z2,z56,z3,z4,z5,z6]),(0,[z1,z641,z2,z3,z4,z5,z6]),(0,[z97,z60,z2,z3,z4,z5,z6])],[(0,[z642,z1,z2,z3,z4,z5,z6]),(0,[z643,z1,z2,z3,z4,z5,z6]),(0,[z98,z1,z2,z3,z4,z5,z6]),(1,[z1,z2,z3,z349,z5,z106]),(1,[z145,z1,z2,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z644,z6]),(0,[z1,z2,z41,z121,z4,z5,z6]),(0,[z645,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z646,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z647,z6]),(0,[z1,z2,z3,z4,z5,z648,z6]),(0,[z1,z2,z3,z4,z649,z5,z6])],[(1,[z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z650,z5,z6]),(0,[z1,z2,z12,z4,z5,z149,z6]),(0,[z1,z2,z3,z4,z5,z651,z6]),(0,[z594,z1,z3,z4,z5,z6,z54]),(0,[z652,z1,z2,z3,z4,z5,z6])],[(0,[z97,z73,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z76,z5,z77,z6]),(0,[z60,z1,z129,z3,z4,z5,z6]),(0,[z17,z1,z2,z4,z5,z149,z6]),(1,[z594,z1,z3,z4,z5,z6])],[(0,[z1,z2,z107,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z653,z5,z6]),(0,[z654,z1,z2,z3,z4,z5,z6]),(1,[z1,z2,z4,z5,z6,z438]),(0,[z1,z2,z3,z4,z5,z6,z40])],[(0,[z655,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z656,z6]),(0,[z1,z2,z3,z4,z5,z657,z6]),(0,[z1,z2,z3,z4,z5,z6,z658]),(0,[z1,z659,z2,z3,z4,z5,z6])]],
   [[(0,[z1,z74,z69,z3,z4,z5,z6]),(0,[z1,z660,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z661,z4,z5,z6]),(0,[z1,z229,z2,z3,z4,z5,z210]),(0,[z1,z2,z3,z662,z4,z5,z6]),(0,[z1,z2,z663,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z131,z5,z6]),(0,[z1,z2,z167,z4,z14,z5,z6])],[(0,[z1,z2,z3,z4,z5,z664,z6]),(0,[z37,z1,z2,z3,z4,z14,z6]),(0,[z1,z2,z3,z4,z5,z6,z665])],[(0,[z1,z2,z666,z3,z4,z5,z6]),(0,[z73,z2,z3,z4,z5,z77,z6]),(0,[z1,z2,z3,z4,z667,z5,z6]),(0,[z1,z2,z3,z4,z76,z5,z6]),(0,[z1,z3,z143,z4,z11,z5,z6]),(0,[z115,z1,z2,z3,z4,z154,z6]),(1,[z318,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z668,z6]),(0,[z98,z1,z193,z3,z4,z5,z6]),(0,[z1,z669,z2,z3,z4,z5,z6]),(0,[z670,z1,z2,z3,z4,z5,z6]),(1,[z1,z2,z264,z4,z5,z6])],[(0,[z97,z2,z41,z3,z4,z5,z6]),(0,[z239,z2,z3,z4,z76,z5,z6]),(0,[z1,z2,z3,z4,z289,z5,z6]),(0,[z1,z671,z2,z3,z4,z5,z6])],[(0,[z1,z2,z75,z4,z5,z6,z200]),(0,[z48,z1,z2,z3,z59,z5,z6]),(0,[z672,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z578,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z673]),(0,[z1,z2,z4,z8,z5,z149,z6])],[(0,[z674,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z130,z4,z173,z5,z6])],[(0,[z211,z239,z2,z3,z4,z5,z6]),(0,[z1,z2,z4,z289,z11,z5,z6]),(0,[z1,z2,z3,z675,z4,z5,z6]),(0,[z1,z2,z3,z676,z4,z5,z6]),(1,[z1,z3,z4,z122,z5,z6]),(0,[z1,z677,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z93,z130,z4,z6]),(0,[z1,z2,z3,z678,z4,z5,z6]),(0,[z1,z2,z3,z679,z4,z5,z6])]],
   [[(0,[z1,z2,z3,z4,z5,z6,z21]),(0,[z1,z2,z3,z4,z5,z6,z529])],[(0,[z1,z2,z3,z4,z5,z680,z6]),(0,[z1,z2,z681,z3,z4,z5,z6]),(1,[z1,z2,z3,z4,z55,z6]),(1,[z1,z2,z3,z5,z6,z529])],[(0,[z58,z212,z2,z3,z4,z5,z6]),(0,[z1,z682,z2,z3,z4,z5,z6]),(0,[z98,z1,z2,z12,z4,z5,z6]),(0,[z683,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z130,z4,z6,z19])],[(0,[z1,z2,z3,z4,z684,z5,z6]),(0,[z685,z1,z2,z3,z4,z5,z6]),(0,[z18,z1,z2,z7,z4,z5,z6]),(0,[z1,z2,z3,z4,z686,z5,z6]),(0,[z687,z1,z2,z3,z4,z5,z6])],[(0,[z688,z1,z2,z3,z4,z5,z6]),(0,[z18,z1,z193,z2,z4,z5,z6])],[(0,[z1,z689,z2,z3,z4,z5,z6]),(0,[z1,z245,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z690,z5,z6]),(0,[z353,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z691,z5,z6])],[(0,[z692,z1,z2,z3,z4,z5,z6]),(0,[z693,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z694]),(0,[z1,z2,z3,z4,z5,z695,z6]),(1,[z1,z2,z4,z5,z272,z6]),(0,[z1,z2,z3,z4,z5,z6,z175])]],
   [[(0,[z293,z1,z2,z3,z4,z5,z6]),(0,[z1,z74,z3,z4,z5,z51,z6]),(0,[z212,z2,z41,z3,z4,z5,z6]),(0,[z18,z1,z2,z3,z4,z149,z6])],[(0,[z1,z2,z3,z4,z5,z696,z6]),(0,[z98,z245,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z697]),(0,[z1,z3,z4,z5,z6,z21,z54])],[(0,[z1,z2,z3,z4,z698,z5,z6]),(0,[z1,z2,z3,z349,z5,z106,z6]),(0,[z1,z2,z3,z4,z5,z6,z699])],[(0,[z211,z2,z3,z4,z5,z77,z6]),(0,[z700,z1,z2,z3,z4,z5,z6]),(0,[z701,z1,z2,z3,z4,z5,z6]),(1,[z37,z1,z2,z3,z6,z19]),(1,[z343,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z702])],[(0,[z1,z2,z4,z128,z8,z5,z6]),(1,[z2,z3,z4,z5,z6,z175])],[(0,[z703,z1,z2,z3,z4,z5,z6]),(0,[z115,z1,z3,z4,z5,z144,z6]),(0,[z1,z2,z3,z4,z5,z6,z704]),(0,[z145,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z705,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z706,z6])]]]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkB : List (List (List (ℕ × List W))) :=
  [[[(0,[z82,z2,z4,z5,z298,z200])],[(0,[z707,z1,z3,z4,z5,z6]),(0,[z18,z1,z2,z172,z4,z6]),(0,[z2,z3,z25,z4,z6,z298])],[(0,[z239,z415,z3,z4,z5,z6]),(0,[z708,z2,z3,z4,z5,z6]),(0,[z82,z411,z1,z2,z5,z200])],[(0,[z1,z709,z3,z4,z5,z6])],[(0,[z58,z311,z3,z4,z24,z6]),(0,[z1,z4,z289,z122,z5,z6]),(0,[z1,z710,z3,z4,z5,z6]),(0,[z411,z1,z3,z5,z6,z469])],[(0,[z1,z2,z3,z711,z5,z6]),(0,[z712,z2,z3,z4,z5,z6]),(0,[z713,z2,z3,z4,z5,z6]),(0,[z17,z1,z2,z136,z5,z6]),(0,[z118,z145,z1,z4,z5,z6])],[(0,[z2,z3,z4,z5,z77,z629]),(0,[z714,z2,z3,z4,z5,z6]),(0,[z1,z2,z342,z130,z14,z6]),(0,[z9,z38,z3,z4,z5,z6]),(0,[z1,z3,z4,z53,z6,z21]),(0,[z1,z3,z4,z55,z6,z21]),(0,[z118,z1,z3,z5,z6,z529])],[(0,[z2,z3,z4,z5,z715,z6]),(0,[z1,z2,z4,z247,z20,z6]),(0,[z1,z716,z2,z4,z5,z6]),(0,[z357,z376,z3,z4,z5,z6])]],
   [[(0,[z58,z116,z2,z3,z4,z6]),(0,[z717,z1,z2,z3,z5,z6]),(0,[z1,z2,z4,z5,z6,z718]),(0,[z18,z1,z2,z4,z6,z388]),(0,[z1,z2,z4,z173,z5,z6])],[(0,[z1,z2,z3,z5,z6,z719]),(0,[z245,z2,z4,z8,z5,z6]),(0,[z133,z3,z4,z122,z5,z6]),(0,[z720,z2,z3,z4,z5,z6]),(0,[z411,z199,z2,z3,z5,z6]),(0,[z721,z1,z2,z4,z5,z6]),(0,[z1,z2,z3,z349,z5,z106])],[(0,[z293,z2,z3,z4,z77,z6]),(0,[z1,z2,z7,z4,z272,z6])],[(0,[z1,z2,z3,z4,z5,z6]),(0,[z1,z722,z3,z4,z5,z6]),(0,[z1,z3,z4,z5,z6,z723]),(0,[z724,z1,z2,z4,z5,z6]),(0,[z1,z2,z3,z4,z725,z6]),(0,[z1,z188,z91,z121,z5,z6]),(0,[z202,z1,z2,z4,z53,z6]),(0,[z145,z1,z2,z93,z4,z6])],[(0,[z102,z221,z56,z4,z5,z6]),(0,[z594,z1,z3,z4,z5,z6]),(0,[z82,z1,z2,z25,z4,z200]),(0,[z1,z3,z25,z4,z6,z469]),(0,[z726,z1,z2,z4,z5,z6])],[(0,[z1,z2,z4,z5,z727,z6]),(0,[z1,z2,z4,z728,z5,z6]),(0,[z729,z2,z3,z4,z5,z6]),(0,[z1,z2,z4,z5,z6,z438]),(0,[z730,z2,z3,z4,z5,z6]),(0,[z1,z2,z4,z731,z5,z6]),(0,[z26,z1,z2,z3,z27,z54])],[(0,[z1,z2,z3,z4,z732,z6]),(0,[z2,z733,z3,z4,z5,z6]),(0,[z3,z4,z71,z122,z5,z6])],[(0,[z102,z293,z56,z3,z4,z6]),(1,[z1,z3,z734,z5,z6]),(0,[z2,z3,z4,z5,z6,z735]),(1,[z1,z2,z4,z5,z736]),(0,[z357,z2,z342,z4,z5,z6])]],
   [[(0,[z293,z23,z2,z3,z4,z6]),(0,[z288,z1,z2,z4,z5,z200]),(0,[z97,z2,z277,z4,z5,z61]),(0,[z411,z1,z193,z2,z5,z6]),(0,[z1,z2,z737,z4,z5,z6])],[(0,[z318,z2,z3,z4,z5,z6]),(0,[z1,z2,z7,z4,z738,z6])],[(0,[z293,z239,z2,z3,z4,z6]),(0,[z739,z1,z3,z4,z5,z6]),(0,[z1,z2,z264,z4,z5,z6]),(0,[z39,z1,z3,z5,z6,z158])],[(0,[z740,z2,z3,z4,z5,z6]),(0,[z1,z2,z4,z5,z6,z741]),(0,[z1,z2,z4,z230,z101,z40])],[(0,[z1,z2,z3,z742,z5,z6]),(0,[z60,z2,z3,z4,z5,z339]),(0,[z1,z166,z3,z734,z5,z6]),(0,[z357,z2,z3,z130,z14,z6])],[(0,[z743,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z744,z6]),(0,[z1,z2,z3,z4,z5,z745]),(0,[z1,z188,z3,z4,z6,z92]),(0,[z9,z2,z3,z4,z117,z6]),(0,[z2,z4,z5,z6,z175,z101]),(0,[z1,z2,z746,z4,z5,z6])],[(0,[z747,z1,z3,z4,z5,z6]),(1,[z2,z3,z748,z5,z6]),(0,[z1,z3,z4,z122,z5,z6]),(0,[z1,z2,z3,z4,z749,z6]),(0,[z66,z1,z3,z5,z6,z72])],[(0,[z221,z1,z166,z4,z5,z6]),(0,[z1,z2,z750,z4,z5,z6]),(0,[z353,z2,z4,z5,z99,z6]),(0,[z2,z3,z751,z4,z5,z6]),(0,[z411,z66,z1,z3,z5,z6]),(0,[z1,z2,z3,z752,z4,z6])]],
   [[(0,[z1,z2,z3,z4,z753,z6]),(0,[z74,z3,z4,z5,z251,z6]),(0,[z212,z2,z41,z4,z5,z6]),(0,[z97,z2,z3,z4,z5,z257]),(0,[z1,z3,z4,z5,z144,z178]),(0,[z1,z2,z754,z4,z5,z6]),(0,[z755,z2,z3,z4,z5,z6])],[(0,[z1,z756,z3,z4,z5,z6]),(0,[z757,z2,z3,z4,z5,z6]),(0,[z758,z2,z3,z4,z5,z6]),(0,[z281,z1,z3,z11,z5,z6]),(0,[z353,z69,z2,z3,z4,z6]),(0,[z18,z1,z2,z4,z174,z6]),(0,[z199,z3,z4,z5,z6,z469]),(0,[z1,z38,z3,z4,z27,z6]),(0,[z202,z1,z4,z5,z6,z21])],[(0,[z221,z1,z2,z4,z5,z6]),(0,[z1,z2,z3,z4,z759,z6]),(0,[z2,z3,z4,z5,z77,z760]),(0,[z43,z3,z4,z11,z5,z6]),(0,[z1,z2,z761,z4,z5,z6]),(0,[z1,z2,z4,z5,z736,z200]),(0,[z82,z1,z2,z4,z247,z6]),(0,[z1,z2,z3,z6,z762,z19]),(0,[z1,z2,z3,z4,z6,z763]),(0,[z1,z2,z3,z14,z27,z6]),(0,[z2,z4,z5,z6,z89,z438]),(0,[z2,z764,z3,z4,z5,z6])],[(0,[z111,z1,z3,z4,z5,z397]),(0,[z245,z166,z3,z4,z5,z6]),(0,[z18,z245,z2,z4,z5,z6]),(0,[z1,z2,z3,z734,z5,z6]),(0,[z1,z2,z121,z5,z651,z6]),(0,[z1,z38,z3,z4,z117,z6]),(0,[z145,z2,z4,z5,z6,z175])],[(0,[z23,z2,z96,z4,z76,z6]),(0,[z765,z2,z3,z4,z5,z6]),(1,[z1,z3,z4,z766,z6]),(0,[z82,z1,z2,z5,z72,z200])],[(0,[z1,z2,z3,z4,z767,z6]),(0,[z347,z74,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z6,z760]),(0,[z343,z2,z3,z4,z53,z6])],[(0,[z1,z768,z3,z4,z5,z6]),(0,[z1,z2,z769,z4,z5,z6]),(0,[z2,z3,z770,z4,z5,z6])],[(0,[z1,z2,z771,z4,z5,z6])]],
   [[(0,[z2,z772,z3,z4,z5,z6]),(0,[z773,z1,z2,z4,z5,z6]),(0,[z1,z774,z3,z4,z5,z6]),(0,[z1,z193,z4,z5,z6,z469]),(0,[z1,z2,z3,z4,z775,z6]),(0,[z1,z2,z7,z4,z578,z6])],[(0,[z1,z193,z2,z4,z578,z6]),(0,[z1,z3,z302,z11,z5,z6]),(0,[z1,z2,z121,z776,z5,z6]),(0,[z1,z2,z3,z4,z777,z6]),(0,[z1,z3,z4,z778,z5,z6]),(0,[z26,z1,z2,z3,z5,z54])],[(0,[z245,z2,z3,z4,z5,z6]),(0,[z442,z56,z3,z4,z5,z6]),(0,[z1,z2,z3,z779,z5,z6]),(0,[z535,z3,z4,z5,z24,z6]),(0,[z1,z2,z780,z4,z5,z6]),(0,[z1,z3,z4,z154,z6,z271]),(0,[z263,z3,z4,z5,z144,z6]),(0,[z1,z2,z781,z4,z5,z6])],[(0,[z381,z2,z3,z4,z5,z61]),(0,[z23,z116,z2,z3,z4,z6]),(0,[z1,z2,z3,z4,z649,z40]),(0,[z1,z2,z782,z4,z5,z6])],[(0,[z218,z1,z3,z11,z5,z6]),(0,[z2,z3,z4,z5,z6,z175]),(0,[z1,z3,z4,z5,z6,z783])],[(0,[z1,z2,z784,z4,z5,z6]),(0,[z2,z3,z4,z748,z5,z6]),(0,[z1,z785,z2,z4,z5,z6]),(0,[z1,z2,z3,z4,z715,z6]),(0,[z786,z2,z3,z4,z5,z6]),(0,[z787,z2,z3,z4,z5,z6]),(0,[z1,z3,z4,z5,z788,z6]),(0,[z1,z2,z7,z4,z6,z547]),(0,[z37,z1,z2,z3,z6,z699]),(0,[z789,z2,z3,z4,z5,z6])],[(0,[z58,z535,z3,z4,z24,z6]),(0,[z1,z2,z4,z5,z790,z6]),(0,[z791,z2,z3,z4,z5,z6]),(0,[z1,z2,z4,z5,z6,z792]),(0,[z1,z2,z4,z230,z174,z40]),(0,[z118,z1,z4,z5,z6,z101])],[(0,[z221,z212,z2,z4,z5,z6]),(0,[z1,z2,z793,z4,z5,z6]),(0,[z239,z2,z168,z114,z5,z6]),(0,[z98,z245,z241,z4,z5,z6]),(0,[z794,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z795,z6]),(0,[z1,z2,z91,z121,z6,z92]),(0,[z2,z3,z4,z796,z5,z6]),(0,[z1,z396,z256,z4,z5,z6])]],
   [[(0,[z2,z3,z4,z797,z5,z6]),(0,[z1,z2,z4,z798,z5,z6]),(0,[z60,z2,z3,z4,z5,z760]),(0,[z1,z2,z3,z4,z766,z6]),(0,[z258,z17,z1,z2,z5,z6]),(0,[z1,z799,z3,z4,z5,z6]),(0,[z1,z2,z3,z13,z566,z4])],[(1,[z1,z800,z4,z5,z6]),(0,[z1,z3,z4,z5,z6,z21]),(0,[z1,z2,z801,z4,z5,z6]),(0,[z1,z3,z143,z734,z5,z6]),(0,[z116,z3,z4,z5,z144,z6])],[(0,[z802,z1,z2,z4,z5,z6]),(0,[z803,z1,z2,z4,z5,z6]),(0,[z1,z2,z4,z5,z6,z266]),(0,[z2,z3,z4,z5,z6,z804])],[(0,[z805,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z806,z4,z6]),(0,[z111,z1,z3,z4,z5,z745]),(0,[z39,z1,z2,z3,z14,z6]),(0,[z807,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z808,z4,z6]),(0,[z1,z809,z3,z4,z5,z6]),(0,[z97,z535,z3,z4,z5,z6]),(0,[z810,z2,z3,z4,z5,z6]),(0,[z113,z2,z3,z4,z27,z6]),(0,[z1,z3,z5,z6,z158,z529])],[(0,[z111,z221,z1,z4,z5,z6]),(0,[z1,z2,z277,z4,z5,z6]),(0,[z1,z2,z4,z5,z6,z811]),(0,[z1,z38,z3,z4,z5,z6]),(0,[z111,z116,z3,z4,z5,z6]),(0,[z39,z2,z3,z5,z6,z175])],[(0,[z2,z56,z277,z4,z5,z6]),(0,[z17,z1,z2,z262,z5,z6]),(0,[z1,z112,z4,z289,z5,z6]),(0,[z113,z2,z3,z4,z117,z6]),(0,[z26,z1,z2,z3,z55,z54]),(0,[z39,z145,z1,z2,z5,z6])],[(0,[z218,z2,z3,z59,z5,z6]),(0,[z293,z1,z166,z3,z4,z6]),(0,[z1,z785,z535,z4,z5,z6]),(0,[z97,z461,z3,z4,z5,z6]),(0,[z2,z3,z4,z812,z5,z6]),(0,[z18,z1,z2,z4,z272,z6]),(0,[z82,z199,z2,z4,z5,z200])]],
   [[(0,[z111,z293,z1,z3,z4,z6]),(0,[z2,z813,z75,z4,z5,z6]),(0,[z98,z153,z241,z4,z5,z6]),(0,[z1,z2,z814,z4,z5,z6]),(0,[z1,z3,z4,z815,z5,z6]),(0,[z1,z2,z3,z130,z463,z6])],[(0,[z1,z2,z816,z4,z5,z6]),(0,[z305,z2,z75,z4,z5,z6]),(0,[z817,z1,z2,z4,z5,z6]),(0,[z239,z535,z3,z4,z5,z6]),(0,[z802,z1,z461,z4,z5,z6]),(0,[z66,z1,z3,z4,z5,z6]),(0,[z818,z2,z3,z4,z5,z6])],[(0,[z819,z1,z3,z4,z5,z6]),(0,[z245,z2,z12,z4,z5,z6]),(0,[z820,z2,z3,z4,z5,z6]),(0,[z199,z2,z3,z4,z247,z6]),(0,[z821,z2,z3,z4,z5,z6]),(0,[z1,z2,z822,z4,z5,z6])],[(0,[z293,z74,z2,z3,z4,z6]),(0,[z221,z2,z4,z5,z77,z6]),(0,[z1,z3,z4,z823,z5,z6]),(1,[z1,z2,z3,z6,z762]),(0,[z26,z1,z2,z83,z5,z54])],[(0,[z239,z2,z3,z389,z5,z6]),(0,[z1,z2,z126,z121,z5,z6]),(0,[z1,z2,z41,z4,z578,z6]),(0,[z239,z461,z3,z4,z5,z6]),(0,[z1,z2,z3,z824,z5,z6]),(0,[z2,z3,z4,z825,z5,z6]),(0,[z2,z3,z4,z5,z6,z826]),(0,[z2,z7,z94,z4,z8,z6]),(0,[z1,z2,z3,z4,z5,z827]),(0,[z828,z1,z2,z4,z5,z6])],[(0,[z1,z2,z107,z103,z4,z6]),(0,[z1,z829,z3,z4,z5,z6]),(0,[z1,z2,z800,z4,z5,z6]),(0,[z166,z263,z3,z4,z5,z6]),(0,[z50,z2,z4,z5,z280,z6]),(0,[z830,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z831,z6]),(0,[z1,z2,z776,z128,z5,z6]),(0,[z1,z2,z121,z5,z6,z704]),(0,[z26,z1,z3,z5,z21,z54]),(0,[z145,z1,z2,z4,z230,z40])],[(0,[z58,z2,z168,z4,z5,z6]),(0,[z18,z1,z2,z4,z738,z6]),(0,[z1,z2,z4,z5,z20,z736])],[(0,[z1,z2,z3,z5,z6,z832]),(0,[z2,z3,z748,z59,z5,z6]),(0,[z1,z2,z833,z4,z5,z6]),(0,[z1,z2,z834,z4,z5,z6]),(0,[z1,z2,z4,z5,z6,z835]),(0,[z1,z2,z3,z4,z230,z40])]],
   [[(0,[z98,z1,z70,z4,z5,z6]),(0,[z1,z2,z836,z4,z5,z6])],[(0,[z23,z69,z56,z3,z4,z6]),(0,[z1,z2,z4,z5,z837,z6]),(0,[z1,z838,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z839,z6]),(0,[z1,z166,z3,z143,z5,z6])],[(0,[z1,z2,z107,z4,z5,z6]),(0,[z428,z56,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z840,z6]),(0,[z1,z2,z3,z841,z5,z6]),(0,[z842,z2,z3,z4,z5,z6]),(0,[z1,z2,z4,z5,z504,z200]),(0,[z2,z3,z4,z5,z6,z843]),(0,[z1,z2,z3,z25,z4,z6]),(0,[z1,z2,z342,z4,z14,z6])],[(0,[z50,z1,z2,z4,z5,z6]),(0,[z844,z2,z3,z4,z5,z6]),(0,[z1,z2,z4,z5,z845,z6]),(0,[z846,z2,z3,z4,z5,z6]),(0,[z1,z2,z167,z130,z14,z6]),(0,[z39,z318,z2,z3,z5,z6])],[(0,[z293,z1,z535,z3,z4,z6]),(0,[z1,z2,z3,z4,z847,z6]),(0,[z118,z1,z3,z4,z5,z6]),(0,[z1,z2,z4,z848,z5,z6]),(0,[z2,z3,z4,z247,z6,z298]),(0,[z1,z376,z342,z4,z5,z6])],[(0,[z159,z56,z3,z4,z5,z6]),(0,[z293,z2,z3,z4,z59,z6]),(0,[z239,z2,z3,z367,z5,z6]),(0,[z2,z3,z94,z4,z5,z6]),(0,[z638,z2,z41,z4,z5,z6]),(0,[z82,z66,z1,z4,z5,z200]),(0,[z2,z342,z4,z131,z5,z6]),(0,[z318,z2,z3,z4,z230,z40])],[(0,[z73,z660,z3,z4,z5,z6]),(0,[z1,z193,z800,z4,z5,z6]),(0,[z849,z2,z3,z4,z5,z6]),(0,[z26,z1,z396,z3,z5,z54]),(0,[z850,z1,z2,z4,z5,z6])],[(0,[z293,z212,z2,z3,z4,z6]),(0,[z1,z2,z3,z4,z851,z6])]],
   [[(0,[z1,z129,z3,z4,z5,z6]),(0,[z1,z852,z3,z4,z5,z6]),(0,[z113,z2,z3,z4,z5,z6]),(0,[z853,z2,z3,z4,z5,z6]),(0,[z66,z199,z3,z4,z5,z6]),(0,[z2,z3,z5,z6,z298,z72]),(0,[z145,z1,z2,z4,z6,z19]),(0,[z26,z9,z2,z3,z5,z54]),(0,[z1,z854,z3,z4,z5,z6]),(0,[z1,z3,z4,z5,z6,z855])],[(0,[z1,z2,z3,z4,z856,z6]),(0,[z1,z857,z3,z4,z5,z6]),(0,[z1,z2,z4,z8,z6,z88]),(0,[z1,z376,z3,z130,z14,z6])],[(0,[z1,z2,z3,z4,z858,z6]),(0,[z2,z3,z209,z59,z5,z6]),(0,[z2,z3,z4,z5,z859,z6]),(0,[z18,z1,z2,z4,z149,z6])],[(0,[z860,z2,z3,z4,z5,z6]),(0,[z411,z1,z2,z256,z5,z6]),(0,[z145,z1,z4,z5,z6,z158])],[(0,[z461,z3,z4,z59,z5,z6]),(0,[z239,z2,z3,z382,z5,z6]),(0,[z97,z2,z278,z4,z5,z61]),(0,[z1,z800,z241,z4,z5,z6]),(0,[z2,z3,z4,z861,z5,z6]),(0,[z1,z2,z862,z4,z5,z6]),(0,[z1,z2,z3,z4,z863,z6]),(0,[z1,z2,z12,z4,z5,z417]),(0,[z1,z2,z864,z4,z5,z6])],[(0,[z1,z2,z3,z865,z5,z6]),(0,[z1,z2,z3,z4,z866,z6]),(0,[z58,z2,z215,z4,z5,z6]),(0,[z188,z3,z4,z71,z5,z6]),(0,[z1,z2,z3,z14,z6,z762])],[(0,[z353,z74,z3,z4,z5,z6]),(0,[z1,z867,z3,z4,z5,z6]),(0,[z97,z2,z3,z4,z5,z386]),(0,[z1,z2,z868,z4,z5,z6]),(0,[z26,z594,z1,z3,z5,z54]),(0,[z1,z2,z4,z869,z5,z6])],[(0,[z1,z2,z3,z4,z870,z6]),(0,[z1,z3,z4,z871,z5,z6]),(0,[z1,z2,z3,z14,z6,z310])]],
   [[(0,[z1,z2,z4,z5,z6,z872]),(0,[z2,z3,z873,z4,z5,z6]),(0,[z1,z3,z4,z874,z5,z6]),(0,[z875,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z876,z4,z6]),(0,[z23,z535,z3,z4,z5,z6]),(0,[z2,z3,z877,z4,z5,z6]),(0,[z1,z2,z3,z4,z53,z6]),(0,[z3,z4,z5,z6,z89,z21])],[(0,[z102,z103,z56,z3,z4,z6]),(0,[z293,z2,z3,z4,z24,z6]),(0,[z211,z2,z277,z4,z5,z6]),(0,[z17,z1,z2,z513,z5,z6]),(0,[z1,z878,z3,z4,z5,z6]),(0,[z1,z2,z879,z4,z5,z6]),(0,[z2,z3,z4,z880,z5,z6]),(0,[z594,z1,z3,z4,z53,z6])],[(0,[z881,z1,z2,z4,z5,z6]),(0,[z1,z2,z3,z4,z882,z6]),(0,[z1,z883,z3,z4,z5,z6]),(0,[z1,z2,z4,z578,z272,z6]),(0,[z1,z2,z4,z174,z5,z6]),(0,[z411,z1,z2,z3,z247,z6]),(0,[z1,z2,z884,z4,z5,z6]),(0,[z594,z3,z4,z5,z6,z89])],[(0,[z1,z885,z3,z4,z5,z6]),(0,[z1,z3,z4,z5,z6,z886]),(0,[z887,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z5,z6,z888]),(0,[z26,z202,z1,z2,z5,z54])],[(0,[z1,z2,z889,z4,z5,z6]),(0,[z1,z2,z3,z4,z890,z6]),(0,[z43,z3,z4,z5,z144,z6]),(0,[z2,z891,z3,z4,z5,z6]),(0,[z1,z2,z892,z4,z5,z6]),(0,[z893,z2,z3,z4,z5,z6]),(0,[z411,z1,z2,z91,z5,z6]),(0,[z1,z3,z4,z894,z5,z6])],[(0,[z2,z3,z114,z5,z6,z457]),(0,[z98,z1,z4,z5,z6,z469]),(0,[z895,z2,z3,z4,z5,z6])],[(0,[z2,z587,z75,z4,z5,z6]),(0,[z1,z2,z75,z4,z578,z6]),(0,[z48,z2,z3,z59,z5,z6]),(0,[z98,z1,z2,z4,z578,z6]),(0,[z1,z2,z4,z8,z141,z6]),(0,[z1,z69,z3,z4,z766,z6])]],
   [[(0,[z1,z2,z896,z4,z5,z6]),(0,[z1,z2,z3,z5,z6,z897])],[(0,[z1,z69,z3,z4,z109,z6]),(0,[z2,z41,z813,z4,z5,z6]),(0,[z245,z3,z4,z11,z5,z6]),(0,[z898,z2,z3,z4,z5,z6]),(0,[z1,z2,z130,z173,z14,z6])],[(0,[z1,z2,z3,z899,z5,z6]),(0,[z900,z1,z2,z3,z5,z6]),(0,[z1,z91,z121,z122,z5,z6]),(0,[z26,z1,z2,z3,z117,z54])],[(0,[z901,z1,z3,z4,z5,z6]),(0,[z411,z1,z2,z5,z20,z6]),(0,[z1,z902,z3,z4,z5,z6]),(0,[z903,z2,z3,z4,z5,z6])],[(0,[z1,z2,z904,z4,z5,z6]),(0,[z1,z2,z96,z4,z5,z6]),(0,[z1,z905,z3,z4,z5,z6]),(0,[z2,z215,z4,z76,z5,z6]),(0,[z1,z2,z906,z4,z5,z6]),(0,[z82,z1,z2,z4,z5,z456])],[(0,[z1,z2,z907,z4,z5,z6]),(0,[z1,z2,z908,z4,z5,z6]),(0,[z98,z1,z484,z4,z5,z6]),(0,[z1,z2,z4,z5,z99,z6]),(0,[z1,z2,z3,z4,z909,z6]),(0,[z18,z1,z2,z4,z565,z6]),(0,[z1,z2,z167,z5,z106,z6]),(0,[z1,z2,z3,z13,z752,z4])],[(0,[z1,z2,z3,z4,z910,z6]),(0,[z1,z3,z5,z6,z469,z72]),(0,[z1,z396,z3,z4,z27,z6])],[(0,[z73,z2,z168,z4,z5,z6]),(0,[z1,z2,z3,z911,z5,z6]),(0,[z912,z2,z3,z4,z5,z6])]],
   [[(0,[z221,z1,z2,z103,z4,z6]),(0,[z2,z3,z4,z131,z5,z6]),(0,[z1,z2,z3,z4,z913,z6]),(0,[z1,z166,z3,z184,z5,z6]),(0,[z1,z2,z914,z4,z5,z6])],[(0,[z2,z75,z4,z95,z5,z6]),(0,[z915,z1,z3,z4,z5,z6]),(0,[z1,z2,z916,z4,z5,z6]),(0,[z18,z1,z2,z4,z87,z6]),(0,[z917,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z13,z93,z4])],[(0,[z102,z56,z3,z4,z5,z6]),(0,[z239,z2,z3,z510,z5,z6]),(0,[z918,z2,z3,z4,z5,z6]),(0,[z1,z3,z4,z5,z6,z158]),(0,[z1,z2,z91,z333,z5,z6]),(0,[z1,z3,z4,z230,z158,z40])],[(0,[z199,z2,z3,z4,z5,z6]),(0,[z1,z2,z919,z4,z5,z6]),(0,[z1,z2,z91,z5,z6,z432]),(0,[z920,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z921,z6]),(0,[z1,z922,z3,z4,z5,z6]),(0,[z98,z1,z155,z4,z5,z6]),(0,[z28,z1,z3,z11,z5,z6]),(0,[z28,z68,z1,z11,z5,z6]),(0,[z115,z1,z3,z4,z51,z6]),(0,[z2,z3,z4,z53,z6,z89]),(0,[z2,z3,z4,z55,z6,z89])],[(0,[z1,z2,z923,z4,z5,z6]),(0,[z1,z2,z924,z4,z5,z6]),(0,[z2,z4,z5,z99,z280,z6]),(0,[z925,z2,z3,z4,z5,z6])],[(0,[z926,z1,z2,z4,z5,z6]),(0,[z2,z41,z168,z4,z5,z6]),(1,[z2,z3,z4,z715,z6]),(0,[z927,z2,z3,z4,z5,z6]),(0,[z1,z2,z4,z578,z149,z6]),(0,[z1,z2,z3,z333,z14,z6]),(0,[z2,z3,z130,z131,z14,z6])],[(0,[z1,z193,z112,z4,z5,z6]),(0,[z928,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z929,z5,z6]),(0,[z26,z1,z2,z3,z53,z54])]],
   [[(0,[z1,z2,z930,z4,z5,z6]),(0,[z1,z2,z3,z931,z5,z6]),(0,[z1,z2,z7,z4,z691,z6]),(0,[z66,z1,z3,z25,z4,z6]),(0,[z318,z3,z4,z5,z6,z158])],[(0,[z413,z2,z3,z4,z5,z6]),(0,[z23,z2,z3,z4,z632,z6]),(0,[z1,z2,z278,z4,z5,z6]),(0,[z1,z2,z932,z4,z5,z6]),(0,[z1,z2,z933,z4,z5,z6]),(0,[z2,z3,z4,z5,z77,z227]),(0,[z1,z69,z535,z3,z4,z6]),(0,[z98,z1,z4,z5,z6,z266]),(0,[z111,z1,z3,z4,z5,z210]),(0,[z2,z94,z4,z5,z6,z200]),(0,[z1,z396,z83,z4,z5,z6])],[(0,[z1,z934,z415,z4,z5,z6]),(0,[z1,z2,z4,z738,z149,z6]),(0,[z113,z38,z3,z4,z5,z6]),(0,[z935,z1,z3,z4,z5,z6])],[(0,[z1,z2,z3,z936,z5,z6]),(0,[z39,z1,z2,z3,z27,z6]),(0,[z202,z343,z2,z4,z5,z6]),(0,[z118,z3,z4,z5,z6,z175])],[(0,[z1,z2,z3,z4,z937,z6]),(0,[z938,z1,z2,z4,z5,z6]),(0,[z212,z2,z427,z4,z5,z6]),(0,[z1,z2,z4,z5,z939,z6]),(0,[z98,z1,z241,z4,z5,z6])],[(0,[z1,z2,z940,z4,z5,z6]),(0,[z353,z535,z3,z4,z5,z6]),(0,[z2,z94,z121,z4,z5,z6])],[(0,[z1,z2,z3,z941,z4,z6]),(0,[z73,z2,z215,z4,z5,z6]),(0,[z58,z2,z3,z4,z290,z6])],[(0,[z1,z2,z4,z942,z5,z6]),(0,[z1,z2,z3,z4,z943,z6]),(0,[z202,z1,z2,z5,z106,z6])]],
   [[(0,[z944,z1,z2,z4,z5,z6]),(0,[z118,z1,z3,z4,z230,z40])],[(0,[z60,z461,z3,z4,z5,z77]),(0,[z1,z2,z3,z4,z945,z6])],[(0,[z133,z193,z2,z4,z5,z6]),(0,[z946,z1,z2,z4,z5,z6]),(0,[z1,z3,z947,z4,z5,z6])],[(0,[z58,z30,z2,z3,z4,z6]),(0,[z1,z948,z3,z4,z5,z6]),(0,[z239,z2,z3,z748,z5,z6]),(0,[z98,z1,z374,z4,z5,z6])],[(0,[z56,z3,z4,z243,z5,z6]),(0,[z1,z2,z949,z4,z5,z6]),(0,[z1,z2,z3,z950,z5,z6]),(0,[z951,z1,z3,z4,z5,z6]),(0,[z2,z3,z5,z6,z175,z529])],[(0,[z415,z3,z4,z5,z77,z6]),(0,[z1,z2,z3,z952,z5,z6]),(0,[z1,z193,z4,z122,z5,z6]),(0,[z1,z2,z3,z953,z5,z6]),(0,[z111,z1,z3,z4,z5,z65])],[(0,[z293,z1,z69,z3,z4,z6]),(0,[z1,z2,z4,z954,z5,z6]),(0,[z1,z955,z3,z4,z5,z6]),(0,[z2,z91,z121,z71,z5,z6])],[(0,[z293,z221,z1,z2,z4,z6]),(0,[z1,z3,z4,z734,z5,z6]),(0,[z956,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z957,z6]),(0,[z1,z3,z4,z766,z51,z6]),(0,[z1,z2,z3,z958,z5,z6]),(0,[z1,z2,z4,z128,z247,z6]),(0,[z1,z188,z3,z4,z578,z6]),(0,[z1,z2,z959,z4,z5,z6])]],
   [[(0,[z58,z74,z69,z3,z4,z6]),(0,[z1,z2,z960,z4,z5,z6]),(0,[z245,z2,z4,z5,z6,z200]),(0,[z961,z1,z2,z3,z5,z6]),(0,[z1,z3,z4,z5,z962,z6])],[(0,[z541,z56,z3,z4,z5,z6]),(0,[z1,z2,z963,z4,z5,z6]),(0,[z111,z43,z3,z4,z5,z6]),(0,[z964,z2,z3,z4,z5,z6]),(0,[z1,z2,z4,z776,z5,z6]),(0,[z1,z2,z12,z4,z5,z20]),(0,[z82,z1,z2,z4,z247,z200]),(0,[z1,z2,z256,z4,z27,z6])],[(0,[z2,z3,z4,z715,z24,z6]),(0,[z1,z965,z3,z4,z5,z6])],[(0,[z73,z74,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z966,z6]),(0,[z1,z2,z4,z289,z5,z6]),(0,[z1,z3,z4,z5,z6,z967]),(0,[z82,z1,z2,z4,z578,z6]),(0,[z1,z2,z3,z4,z6,z968]),(0,[z39,z1,z2,z3,z93,z6]),(0,[z1,z969,z3,z4,z5,z6])],[(0,[z74,z970,z3,z4,z5,z6]),(0,[z535,z3,z4,z59,z5,z6]),(0,[z2,z3,z4,z76,z715,z6]),(0,[z245,z2,z121,z4,z5,z6]),(0,[z1,z2,z7,z627,z4,z6])],[(0,[z293,z1,z2,z3,z4,z6]),(0,[z1,z3,z4,z154,z766,z6]),(0,[z2,z3,z4,z5,z6,z971])],[(1,[z2,z3,z4,z5,z760]),(0,[z1,z972,z3,z4,z5,z6]),(0,[z1,z2,z3,z973,z5,z6]),(0,[z82,z1,z2,z4,z5,z736]),(0,[z1,z3,z974,z4,z5,z6])],[(0,[z221,z1,z4,z11,z5,z6]),(0,[z1,z2,z975,z4,z5,z6]),(0,[z976,z2,z3,z4,z5,z6]),(0,[z1,z977,z3,z4,z5,z6]),(0,[z39,z1,z2,z3,z5,z6])]],
   [[(0,[z978,z1,z2,z4,z5,z6]),(0,[z1,z2,z979,z4,z5,z6]),(0,[z239,z2,z15,z114,z5,z6]),(0,[z980,z1,z2,z4,z5,z6]),(0,[z17,z1,z2,z599,z5,z6]),(0,[z26,z1,z38,z3,z5,z54])],[(0,[z1,z2,z4,z5,z6,z981]),(0,[z2,z3,z4,z982,z5,z6]),(0,[z1,z2,z3,z5,z6,z762]),(0,[z1,z983,z3,z4,z5,z6])],[(0,[z1,z984,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z985,z6]),(0,[z212,z245,z2,z4,z5,z6]),(0,[z1,z2,z986,z4,z5,z6]),(0,[z1,z2,z3,z987,z4,z6]),(0,[z988,z2,z3,z4,z5,z6]),(0,[z145,z1,z2,z4,z14,z6])],[(0,[z2,z3,z4,z5,z6,z298]),(0,[z68,z1,z2,z4,z5,z6]),(0,[z1,z3,z989,z4,z5,z6]),(0,[z990,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z991,z6]),(0,[z1,z3,z992,z4,z5,z6]),(0,[z993,z2,z3,z4,z5,z6]),(0,[z39,z1,z2,z3,z230,z6])],[(0,[z18,z1,z2,z4,z651,z6]),(0,[z1,z2,z3,z508,z6,z19]),(0,[z1,z3,z994,z4,z5,z6]),(0,[z37,z1,z2,z3,z6,z762])],[(0,[z133,z2,z41,z4,z5,z6]),(0,[z1,z2,z995,z4,z5,z6]),(0,[z1,z2,z996,z4,z5,z6]),(0,[z997,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z230,z665]),(0,[z202,z2,z4,z5,z6,z89])],[(0,[z17,z2,z94,z4,z5,z6]),(0,[z1,z2,z4,z998,z5,z6])],[(0,[z211,z2,z75,z4,z5,z6]),(0,[z2,z3,z4,z5,z6,z89]),(0,[z1,z2,z4,z5,z999,z6]),(0,[z1,z2,z130,z14,z272,z6]),(0,[z39,z1,z2,z5,z6,z101])]],
   [[(0,[z73,z970,z3,z4,z5,z6]),(0,[z1,z2,z3,z1000,z5,z6]),(0,[z48,z2,z3,z748,z5,z6]),(0,[z1,z2,z1001,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z760]),(0,[z1,z69,z3,z4,z154,z6]),(0,[z1002,z2,z3,z4,z5,z6]),(0,[z1,z3,z4,z1003,z5,z6])],[(0,[z1,z311,z3,z4,z5,z6]),(0,[z293,z116,z2,z3,z4,z6]),(0,[z2,z3,z4,z5,z6,z1004]),(0,[z1,z2,z91,z121,z578,z6]),(0,[z1,z2,z1005,z4,z5,z6])],[(0,[z221,z2,z4,z59,z5,z6]),(0,[z1,z1006,z3,z4,z5,z6]),(0,[z23,z2,z215,z4,z76,z6]),(0,[z1,z188,z3,z4,z5,z6]),(0,[z1007,z2,z3,z4,z5,z6]),(0,[z1008,z2,z3,z4,z5,z6]),(0,[z1,z2,z91,z160,z5,z6]),(0,[z2,z3,z4,z71,z6,z92]),(0,[z1,z2,z3,z53,z106,z6]),(0,[z1,z2,z3,z752,z4,z40])],[(0,[z199,z2,z3,z5,z6,z72]),(0,[z39,z118,z1,z3,z5,z6])],[(0,[z240,z2,z3,z59,z5,z6]),(0,[z245,z3,z4,z5,z144,z6]),(0,[z1,z2,z3,z1009,z4,z6])],[(0,[z1,z2,z1010,z4,z5,z6]),(0,[z411,z1,z2,z41,z5,z6]),(0,[z1,z2,z3,z4,z1011,z6]),(0,[z1,z3,z734,z11,z5,z6]),(0,[z1,z2,z3,z4,z1012,z5]),(0,[z1,z2,z256,z4,z5,z6])],[(0,[z2,z3,z4,z5,z280,z6]),(0,[z74,z535,z3,z4,z5,z6]),(0,[z1013,z2,z3,z4,z5,z6]),(0,[z1,z2,z4,z1014,z5,z6]),(0,[z1,z2,z342,z4,z5,z6]),(0,[z17,z1,z2,z5,z498,z6]),(0,[z1,z2,z4,z1015,z5,z6]),(0,[z1,z1016,z3,z4,z5,z6]),(0,[z1,z2,z4,z247,z174,z6]),(0,[z9,z396,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z6,z1017]),(0,[z1018,z1,z2,z4,z5,z6])],[(0,[z2,z3,z813,z4,z5,z6]),(0,[z2,z41,z4,z466,z5,z6]),(0,[z239,z2,z3,z114,z5,z6]),(0,[z18,z1,z2,z4,z531,z6]),(0,[z1,z3,z4,z5,z6,z1019]),(0,[z1,z166,z3,z591,z5,z6]),(0,[z258,z1,z2,z4,z5,z200]),(0,[z133,z2,z91,z121,z5,z6])]],
   [[(0,[z535,z3,z75,z4,z5,z6]),(1,[z1,z2,z3,z5,z827]),(0,[z2,z3,z4,z5,z6,z1020])],[(0,[z1,z2,z3,z1021,z5,z6]),(0,[z1,z1022,z3,z4,z5,z6]),(0,[z1,z1023,z3,z4,z5,z6]),(0,[z1,z3,z4,z5,z6,z1024]),(0,[z1,z2,z3,z5,z6,z827])],[(0,[z1,z2,z4,z1025,z5,z6]),(0,[z1,z3,z4,z247,z6,z469]),(0,[z1026,z1,z2,z4,z5,z6]),(0,[z1,z2,z342,z4,z230,z6]),(0,[z145,z318,z2,z4,z5,z6])],[(0,[z60,z2,z3,z4,z5,z77]),(0,[z1,z3,z403,z11,z5,z6]),(0,[z1,z2,z3,z130,z14,z6])],[(0,[z2,z3,z4,z1027,z5,z6]),(0,[z1,z2,z4,z1028,z5,z6]),(0,[z1,z2,z3,z4,z1029,z6])],[(0,[z1,z2,z1030,z4,z5,z6]),(0,[z1,z2,z121,z320,z5,z6]),(0,[z1031,z2,z3,z4,z5,z6]),(0,[z1,z2,z1032,z4,z5,z6]),(0,[z1033,z2,z3,z4,z5,z6]),(0,[z3,z4,z5,z6,z175,z158])],[(0,[z1,z1034,z3,z4,z5,z6]),(0,[z58,z2,z3,z4,z24,z6]),(0,[z2,z3,z4,z1035,z5,z6])],[(0,[z1,z3,z4,z1036,z5,z6]),(0,[z1,z2,z4,z5,z6,z1037])]],
   [[(0,[z581,z74,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z1038,z6]),(0,[z1,z2,z1039,z4,z5,z6]),(0,[z17,z245,z2,z4,z5,z6]),(0,[z1,z2,z1040,z4,z5,z6]),(0,[z1,z2,z1041,z4,z5,z6]),(0,[z145,z1,z2,z5,z6,z529])],[(0,[z1,z970,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z1042,z6]),(0,[z28,z1,z3,z734,z5,z6]),(0,[z17,z1,z2,z776,z5,z6]),(0,[z133,z2,z3,z4,z6,z92]),(0,[z357,z2,z4,z173,z5,z6])],[(0,[z1,z2,z3,z4,z6,z1043]),(0,[z115,z1,z3,z4,z429,z6]),(0,[z1,z2,z91,z4,z247,z6]),(0,[z1,z1044,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z1045,z6]),(0,[z3,z4,z131,z365,z5,z6]),(0,[z1,z2,z3,z93,z4,z567]),(0,[z1046,z2,z3,z4,z5,z6])],[(0,[z153,z2,z3,z4,z5,z6]),(0,[z357,z2,z3,z4,z5,z6]),(0,[z1,z2,z91,z121,z5,z6]),(0,[z37,z1,z2,z3,z27,z6]),(0,[z1,z2,z1047,z4,z5,z6])],[(0,[z1,z1048,z3,z4,z5,z6]),(0,[z1,z2,z1049,z4,z5,z6]),(0,[z1,z2,z1050,z4,z5,z6]),(0,[z1051,z1,z3,z4,z5,z6]),(0,[z1,z2,z3,z752,z4,z230])],[(0,[z221,z2,z75,z4,z5,z6]),(0,[z1052,z2,z3,z4,z5,z6]),(0,[z1,z2,z1053,z4,z5,z6]),(0,[z404,z2,z7,z4,z8,z6])],[(0,[z1,z186,z3,z4,z5,z6]),(0,[z353,z56,z3,z4,z5,z6]),(0,[z1054,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z1055,z5,z6]),(0,[z1,z342,z4,z365,z5,z6]),(0,[z202,z1,z2,z4,z55,z6])]],
   [[(0,[z133,z2,z75,z4,z5,z6]),(0,[z1056,z2,z3,z4,z5,z6]),(0,[z37,z1,z2,z3,z649,z6])],[(0,[z1,z2,z3,z4,z1057,z5]),(0,[z17,z1,z2,z256,z5,z6]),(0,[z1,z2,z4,z5,z6,z1058]),(0,[z1,z2,z4,z1059,z5,z6]),(0,[z26,z1,z2,z3,z5,z827])],[(0,[z1,z2,z3,z4,z1060,z6]),(0,[z1061,z2,z3,z4,z5,z6]),(0,[z1,z3,z4,z5,z6,z1062]),(0,[z2,z3,z4,z230,z175,z40])],[(0,[z98,z1,z4,z122,z5,z6]),(0,[z353,z50,z2,z4,z5,z6]),(0,[z2,z1063,z3,z4,z5,z6]),(0,[z1,z396,z3,z4,z117,z6]),(0,[z26,z202,z1,z2,z5,z6]),(0,[z1,z1064,z3,z4,z5,z6])],[(0,[z1,z2,z3,z1065,z5,z6]),(0,[z2,z3,z453,z59,z5,z6])],[(0,[z1,z1066,z3,z4,z5,z6]),(0,[z1067,z1,z2,z4,z5,z6]),(0,[z2,z1068,z3,z4,z5,z6])],[(0,[z1,z2,z103,z3,z4,z6]),(0,[z1,z2,z813,z4,z5,z6]),(0,[z1,z2,z3,z4,z6,z92]),(0,[z2,z3,z4,z5,z6,z1069]),(0,[z1,z3,z4,z5,z6,z1070])],[(0,[z259,z2,z41,z4,z5,z6]),(0,[z1,z2,z4,z5,z6,z1071]),(0,[z1,z2,z3,z5,z6,z1072]),(0,[z1,z2,z3,z4,z247,z6]),(0,[z1,z3,z4,z1073,z5,z6])]],
   [[(0,[z1,z2,z1074,z4,z5,z6]),(0,[z2,z3,z4,z5,z77,z400]),(0,[z1,z2,z3,z1075,z5,z6]),(0,[z111,z263,z3,z4,z5,z6]),(0,[z1076,z2,z3,z4,z5,z6]),(0,[z1,z2,z4,z5,z20,z610]),(0,[z411,z1,z2,z3,z25,z6])],[(0,[z196,z2,z3,z4,z5,z6]),(0,[z1,z2,z4,z5,z6,z1077]),(0,[z1078,z2,z3,z4,z5,z6]),(0,[z9,z2,z256,z4,z5,z6]),(0,[z1,z2,z3,z5,z827,z54])],[(0,[z1,z2,z12,z4,z5,z522]),(0,[z1,z2,z1079,z4,z5,z6]),(0,[z1,z3,z4,z135,z154,z6]),(0,[z1080,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z5,z106,z406]),(0,[z594,z343,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z1081,z6]),(0,[z1,z535,z3,z4,z5,z6]),(0,[z1,z3,z4,z5,z1082,z6]),(0,[z1,z2,z1083,z4,z5,z6]),(0,[z1,z2,z1084,z4,z5,z6]),(0,[z39,z1,z2,z3,z230,z40])],[(0,[z1085,z2,z3,z4,z5,z6])],[(0,[z1,z934,z2,z4,z5,z6]),(0,[z411,z1,z2,z128,z5,z6]),(0,[z411,z1,z2,z7,z5,z6]),(0,[z1086,z2,z3,z4,z5,z6])],[(0,[z308,z2,z75,z4,z5,z6])],[(0,[z73,z689,z3,z4,z5,z6]),(0,[z1,z2,z4,z385,z8,z6]),(0,[z1087,z1,z3,z4,z5,z6]),(0,[z1,z38,z256,z4,z5,z6])]],
   [[(0,[z97,z2,z3,z4,z5,z601]),(0,[z1088,z1,z3,z4,z5,z6]),(0,[z28,z1,z3,z291,z5,z6]),(0,[z1,z1089,z3,z4,z5,z6]),(0,[z1,z2,z1090,z4,z5,z6])],[(0,[z317,z2,z41,z4,z5,z6]),(0,[z1,z3,z4,z122,z6,z92])],[(0,[z455,z56,z3,z4,z5,z6]),(0,[z2,z3,z331,z4,z76,z6]),(0,[z98,z1,z4,z289,z5,z6]),(0,[z1091,z1,z2,z4,z5,z6]),(0,[z1,z2,z12,z4,z5,z494]),(0,[z1092,z2,z3,z4,z5,z6])],[(0,[z58,z2,z3,z4,z471,z6]),(0,[z1,z2,z168,z4,z5,z6]),(0,[z116,z69,z3,z4,z5,z6]),(0,[z115,z116,z3,z4,z51,z6]),(0,[z1,z2,z3,z1093,z5,z6]),(0,[z82,z411,z1,z2,z5,z6]),(0,[z1,z2,z83,z4,z27,z6])],[(0,[z2,z56,z168,z4,z5,z6]),(0,[z1094,z1,z3,z4,z5,z6]),(0,[z1,z1095,z3,z4,z5,z6]),(0,[z28,z43,z3,z11,z5,z6]),(0,[z263,z3,z4,z11,z5,z6])],[(0,[z97,z2,z3,z4,z5,z613]),(0,[z1,z1096,z3,z4,z5,z6]),(0,[z98,z1,z675,z4,z5,z6]),(0,[z1,z396,z3,z4,z5,z6]),(0,[z26,z1,z2,z256,z5,z54])],[(0,[z1,z2,z1097,z4,z5,z6]),(0,[z39,z1,z2,z3,z6,z19]),(0,[z2,z3,z4,z1098,z5,z6])],[(0,[z98,z1,z800,z4,z5,z6]),(0,[z411,z98,z1,z2,z5,z6]),(0,[z1,z2,z3,z4,z1099,z6]),(0,[z1,z2,z4,z247,z149,z6]),(0,[z66,z3,z4,z5,z6,z298]),(0,[z1100,z2,z3,z4,z5,z6])]],
   [[(0,[z445,z56,z3,z4,z5,z6]),(0,[z1,z2,z1101,z4,z5,z6]),(0,[z58,z2,z3,z4,z715,z6]),(0,[z1102,z2,z3,z4,z5,z6]),(0,[z1,z2,z1103,z4,z5,z6]),(0,[z1,z2,z1104,z4,z5,z6]),(0,[z1,z1105,z3,z4,z5,z6])],[(0,[z2,z3,z1106,z4,z5,z6]),(0,[z1,z2,z7,z4,z174,z6]),(0,[z1,z2,z3,z247,z6,z72])],[(0,[z1,z2,z1107,z4,z5,z6]),(0,[z1,z1108,z3,z4,z5,z6]),(0,[z212,z2,z813,z4,z5,z6]),(0,[z1,z3,z4,z365,z5,z6])],[(0,[z1,z2,z1109,z4,z5,z6]),(0,[z2,z3,z1110,z4,z5,z6]),(0,[z116,z3,z4,z11,z5,z6]),(0,[z115,z50,z1,z4,z51,z6]),(0,[z1111,z1,z3,z4,z5,z6])],[(0,[z1,z3,z4,z5,z6,z1112]),(0,[z98,z199,z2,z4,z5,z6]),(0,[z1113,z2,z3,z4,z5,z6])],[(0,[z2,z3,z1114,z4,z5,z6]),(0,[z1,z2,z3,z1115,z5,z6]),(0,[z3,z4,z5,z6,z298,z469]),(0,[z1,z2,z3,z4,z1116,z6])],[(0,[z1,z2,z4,z578,z20,z6]),(0,[z1,z2,z256,z4,z117,z6])],[(0,[z56,z3,z4,z5,z589,z6]),(0,[z1,z415,z3,z4,z5,z6]),(0,[z1,z2,z3,z1117,z4,z6]),(0,[z212,z535,z3,z4,z5,z6]),(0,[z1,z2,z1118,z4,z5,z6]),(0,[z411,z1,z2,z3,z5,z6]),(0,[z1119,z1,z2,z3,z5,z6])]],
   [[(0,[z58,z2,z277,z4,z5,z6]),(0,[z1,z3,z4,z5,z144,z580]),(0,[z1,z2,z3,z4,z1120,z6]),(0,[z133,z188,z3,z4,z5,z6]),(0,[z1,z2,z4,z5,z20,z673]),(0,[z37,z1,z2,z3,z549,z6]),(0,[z1,z3,z130,z365,z14,z6])],[(0,[z1,z2,z1121,z4,z5,z6]),(0,[z970,z56,z3,z4,z5,z6]),(0,[z1122,z1,z2,z3,z5,z6]),(0,[z2,z3,z114,z748,z5,z6]),(0,[z1,z2,z4,z5,z6,z1123])],[(0,[z1,z2,z215,z4,z5,z6]),(0,[z1124,z1,z2,z3,z5,z6]),(0,[z2,z12,z94,z4,z5,z6]),(0,[z1,z2,z4,z1125,z5,z6]),(0,[z113,z2,z256,z4,z5,z6]),(0,[z1,z2,z3,z349,z5,z827])],[(0,[z2,z56,z215,z4,z5,z6]),(0,[z211,z2,z813,z4,z5,z6]),(0,[z1,z2,z3,z4,z1126,z6]),(0,[z1,z2,z167,z4,z5,z6]),(0,[z1,z1127,z3,z4,z5,z6])],[(0,[z1,z1128,z3,z4,z5,z6]),(0,[z1,z2,z3,z5,z6,z1129])],[(0,[z102,z107,z56,z4,z5,z6]),(0,[z1,z2,z4,z1130,z5,z6]),(0,[z1,z2,z4,z5,z1131,z6]),(0,[z404,z2,z3,z4,z5,z6]),(0,[z58,z2,z3,z4,z656,z6]),(0,[z1,z2,z3,z5,z106,z474]),(0,[z1,z2,z342,z4,z6,z19]),(0,[z1,z2,z3,z752,z4,z5]),(0,[z118,z318,z3,z4,z5,z6])],[(0,[z1,z166,z3,z530,z5,z6]),(0,[z1,z3,z4,z5,z6,z745]),(0,[z1,z376,z4,z173,z5,z6])],[(0,[z2,z263,z3,z4,z5,z6]),(0,[z1,z2,z83,z4,z5,z6]),(0,[z26,z1,z2,z167,z5,z6])]],
   [[(0,[z56,z3,z4,z5,z471,z6]),(0,[z1132,z1,z2,z3,z4,z5]),(0,[z1,z2,z4,z5,z6,z1133]),(0,[z1,z2,z1134,z4,z5,z6]),(0,[z1,z2,z1135,z4,z5,z6]),(0,[z199,z2,z277,z4,z5,z6]),(0,[z60,z129,z3,z4,z5,z77]),(0,[z1,z2,z1136,z4,z5,z6]),(0,[z116,z166,z3,z4,z5,z6]),(0,[z1,z2,z4,z1137,z5,z6]),(0,[z1,z2,z1138,z4,z5,z6]),(0,[z1,z3,z4,z122,z578,z6]),(0,[z1,z2,z3,z25,z6,z72]),(0,[z26,z113,z2,z3,z5,z54])],[(0,[z1,z2,z3,z4,z1139,z6]),(0,[z1,z376,z3,z4,z5,z6]),(0,[z28,z1,z289,z11,z5,z6])],[(0,[z1,z2,z91,z776,z5,z6]),(0,[z1140,z1,z2,z4,z5,z6])],[(0,[z1141,z2,z3,z4,z5,z6]),(0,[z115,z353,z2,z3,z4,z6]),(0,[z1142,z2,z3,z4,z5,z6])],[(0,[z293,z1,z3,z4,z144,z6]),(0,[z293,z1,z2,z107,z4,z6]),(0,[z1143,z1,z2,z4,z5,z6]),(0,[z1144,z2,z3,z4,z5,z6]),(0,[z411,z2,z3,z5,z6,z298]),(0,[z376,z3,z4,z131,z5,z6])],[(0,[z1,z2,z3,z5,z6,z1145]),(0,[z82,z1,z2,z4,z5,z558]),(0,[z82,z1,z4,z5,z469,z200]),(0,[z66,z1,z3,z4,z247,z6]),(0,[z2,z3,z4,z5,z6,z1146]),(0,[z1,z2,z4,z5,z1147,z6])],[(0,[z1148,z1,z2,z4,z5,z6]),(0,[z211,z245,z2,z4,z5,z6]),(0,[z18,z1,z2,z4,z668,z6]),(0,[z2,z168,z4,z76,z5,z6]),(0,[z97,z2,z3,z4,z5,z760]),(0,[z18,z2,z94,z4,z5,z6]),(0,[z1149,z2,z3,z4,z5,z6]),(0,[z145,z1,z2,z4,z5,z6])],[(0,[z116,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z1150,z6]),(0,[z2,z277,z4,z76,z5,z6]),(0,[z1151,z2,z3,z4,z5,z6]),(0,[z199,z193,z2,z4,z5,z6]),(0,[z1,z2,z7,z4,z247,z6]),(0,[z1,z4,z365,z173,z5,z6]),(0,[z1,z4,z5,z6,z21,z438])]],
   [[(0,[z2,z970,z3,z4,z5,z6]),(0,[z211,z2,z168,z4,z5,z6]),(0,[z2,z3,z4,z5,z6,z1152]),(0,[z1,z193,z2,z4,z247,z6]),(0,[z1,z2,z4,z128,z578,z6]),(0,[z18,z1,z2,z4,z206,z6]),(0,[z1,z2,z12,z4,z5,z736]),(0,[z1,z2,z3,z230,z529,z40])],[(0,[z1153,z1,z2,z3,z4,z6]),(0,[z1,z3,z4,z5,z6,z469])],[(1,[z970,z3,z4,z5,z6]),(0,[z1,z2,z91,z256,z5,z6]),(0,[z1,z1154,z3,z4,z5,z6]),(0,[z145,z1,z2,z4,z230,z6])],[(0,[z1,z2,z3,z4,z1155,z6]),(0,[z23,z2,z3,z4,z715,z6]),(0,[z1,z2,z3,z1156,z5,z6]),(0,[z1,z2,z342,z93,z4,z6]),(0,[z594,z1,z4,z5,z6,z438])],[(0,[z1,z2,z3,z4,z1157,z6]),(0,[z472,z56,z3,z4,z5,z6]),(0,[z1,z3,z4,z5,z6,z1158]),(0,[z1,z69,z267,z3,z4,z6]),(0,[z1159,z2,z3,z4,z5,z6])],[(0,[z353,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z1160,z5,z6]),(0,[z1,z2,z3,z4,z6,z1161]),(0,[z1,z1162,z3,z4,z5,z6]),(0,[z202,z1,z2,z4,z5,z6]),(0,[z199,z2,z3,z25,z4,z6])],[(0,[z1,z2,z3,z1163,z5,z6]),(0,[z2,z3,z4,z5,z6,z1164]),(0,[z115,z1,z4,z99,z51,z6]),(0,[z2,z3,z4,z1165,z5,z6]),(0,[z2,z3,z4,z1166,z5,z6]),(0,[z1,z2,z3,z5,z106,z827])],[(0,[z58,z2,z3,z4,z696,z6]),(0,[z212,z2,z430,z4,z5,z6]),(0,[z212,z2,z137,z4,z5,z6]),(0,[z1,z2,z3,z4,z1167,z6]),(0,[z1168,z2,z3,z4,z5,z6]),(0,[z1169,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z776,z5,z6]),(0,[z1,z2,z405,z4,z5,z6])]],
   [[(0,[z115,z1,z3,z4,z571,z6]),(0,[z1,z2,z4,z8,z738,z6]),(0,[z1,z2,z3,z4,z1170,z6]),(0,[z9,z2,z3,z4,z27,z6])],[(0,[z2,z3,z4,z76,z226,z6]),(0,[z1,z2,z12,z4,z5,z309]),(0,[z1171,z2,z3,z4,z5,z6]),(0,[z1,z1172,z3,z4,z5,z6]),(0,[z1173,z2,z3,z4,z5,z6])],[(0,[z2,z41,z4,z5,z6,z626]),(0,[z1174,z1,z2,z4,z5,z6]),(0,[z2,z3,z4,z5,z760,z61]),(0,[z115,z64,z3,z4,z51,z6]),(0,[z1,z1175,z3,z4,z5,z6])],[(0,[z102,z970,z3,z4,z5,z6]),(0,[z102,z293,z2,z3,z4,z6]),(0,[z387,z56,z3,z4,z5,z6]),(0,[z1,z2,z1176,z4,z5,z6]),(0,[z23,z2,z3,z4,z76,z6]),(0,[z1,z3,z4,z5,z766,z6]),(0,[z1177,z2,z3,z4,z5,z6]),(0,[z1,z1178,z3,z4,z5,z6])],[(0,[z97,z221,z2,z4,z5,z6]),(0,[z2,z3,z4,z5,z1179,z6]),(0,[z1180,z2,z3,z4,z5,z6])],[(0,[z1,z1181,z3,z4,z5,z6]),(0,[z1,z2,z4,z5,z6,z1182]),(0,[z1183,z2,z3,z4,z5,z6]),(0,[z1,z2,z4,z1184,z5,z6]),(0,[z1,z2,z3,z5,z6,z529]),(0,[z1,z2,z3,z4,z55,z6])],[(0,[z1,z2,z331,z4,z8,z6]),(0,[z1,z1185,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z1186,z6]),(0,[z1,z4,z5,z6,z469,z266]),(0,[z2,z4,z131,z173,z5,z6]),(0,[z594,z1,z3,z4,z55,z6]),(0,[z1,z2,z1187,z4,z5,z6])],[(0,[z97,z293,z2,z3,z4,z6]),(1,[z2,z813,z4,z5,z6]),(0,[z1,z1188,z3,z4,z5,z6])]],
   [[(0,[z293,z2,z3,z75,z4,z6]),(0,[z2,z1189,z3,z4,z5,z6]),(0,[z1,z1190,z3,z4,z5,z6]),(0,[z1,z2,z3,z338,z14,z6])],[(0,[z73,z2,z277,z4,z5,z6]),(0,[z1,z2,z3,z93,z4,z29]),(0,[z26,z2,z3,z5,z89,z54])],[(0,[z293,z1,z3,z4,z11,z6]),(0,[z98,z1,z606,z4,z5,z6]),(0,[z199,z2,z41,z4,z5,z6]),(0,[z1191,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z1192,z5,z6])],[(0,[z1,z1193,z3,z4,z5,z6]),(0,[z1,z2,z41,z4,z247,z6]),(0,[z48,z186,z3,z59,z5,z6]),(0,[z1,z1194,z3,z4,z5,z6]),(0,[z500,z1,z3,z4,z5,z210]),(0,[z1,z2,z1195,z4,z5,z6]),(0,[z1,z2,z4,z5,z272,z6]),(0,[z9,z2,z83,z4,z5,z6]),(0,[z318,z2,z3,z5,z6,z529])],[(0,[z293,z1,z3,z4,z51,z6]),(0,[z1174,z1,z535,z4,z5,z6]),(0,[z2,z3,z4,z71,z578,z6])],[(0,[z221,z245,z2,z4,z5,z6]),(0,[z16,z74,z3,z4,z5,z6]),(0,[z1,z2,z3,z748,z5,z6]),(0,[z1196,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z230,z456]),(0,[z1197,z2,z3,z4,z5,z6]),(0,[z82,z1,z2,z4,z5,z200])],[(0,[z1198,z1,z2,z3,z4,z6]),(0,[z1,z923,z461,z4,z5,z6]),(0,[z1,z1199,z3,z4,z5,z6]),(0,[z26,z1,z2,z3,z5,z665])],[(0,[z343,z2,z3,z4,z5,z6]),(0,[z1,z1200,z3,z4,z5,z6]),(0,[z1,z2,z1201,z4,z5,z6]),(0,[z1202,z1,z2,z4,z5,z6]),(0,[z37,z1,z2,z3,z6,z19]),(0,[z1,z2,z3,z4,z6,z762])]],
   [[(0,[z1,z3,z4,z5,z6,z1203]),(0,[z2,z41,z277,z4,z5,z6]),(0,[z1,z2,z3,z4,z6,z1204]),(0,[z1,z2,z3,z93,z752,z4])],[(0,[z133,z2,z168,z4,z5,z6]),(0,[z1,z2,z3,z1205,z5,z6]),(0,[z1,z38,z83,z4,z5,z6]),(0,[z343,z2,z4,z5,z6,z438])],[(0,[z535,z3,z4,z5,z77,z6]),(0,[z1,z2,z3,z4,z1206,z6]),(0,[z1,z2,z4,z5,z738,z6]),(0,[z1207,z2,z3,z4,z5,z6]),(0,[z113,z396,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z1208,z6]),(1,[z1,z2,z776,z5,z6])],[(0,[z1209,z1,z3,z4,z5,z6]),(0,[z9,z2,z3,z4,z5,z6]),(0,[z111,z245,z3,z4,z5,z6]),(0,[z43,z166,z3,z4,z5,z6]),(0,[z111,z1,z3,z4,z5,z423]),(0,[z115,z3,z4,z280,z51,z6]),(0,[z1,z2,z7,z4,z8,z6])],[(0,[z102,z535,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z1210,z6]),(0,[z1,z112,z4,z5,z6,z266]),(0,[z1,z1211,z3,z4,z5,z6]),(0,[z1,z2,z5,z6,z101,z529])],[(0,[z1,z2,z4,z5,z6,z1212]),(0,[z1213,z2,z3,z4,z5,z6]),(0,[z1,z2,z1214,z4,z5,z6])],[(0,[z1,z2,z3,z4,z1215,z6]),(0,[z73,z377,z3,z4,z5,z6]),(0,[z2,z3,z4,z488,z76,z6]),(0,[z1,z3,z800,z4,z5,z6]),(0,[z115,z353,z3,z4,z51,z6]),(0,[z1216,z2,z3,z4,z5,z6]),(0,[z1,z3,z4,z5,z745,z210])]],
   [[(0,[z1,z2,z1217,z4,z5,z6]),(0,[z1,z2,z1218,z4,z5,z6]),(0,[z28,z413,z3,z11,z5,z6]),(0,[z1219,z2,z3,z4,z5,z6]),(0,[z2,z3,z1220,z4,z5,z6])],[(0,[z1,z461,z3,z4,z5,z6]),(0,[z1,z2,z4,z1221,z5,z6]),(0,[z1222,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z1223,z6]),(0,[z1,z2,z3,z4,z738,z6])],[(0,[z1,z2,z3,z1224,z5,z6]),(0,[z1,z1225,z3,z4,z5,z6]),(0,[z111,z1,z3,z4,z5,z441]),(0,[z1,z2,z4,z53,z6,z438]),(0,[z1,z2,z4,z55,z6,z438])],[(0,[z43,z2,z3,z4,z5,z6]),(0,[z1,z3,z4,z1226,z5,z6]),(0,[z1,z2,z91,z4,z578,z6]),(0,[z133,z2,z3,z4,z578,z6])],[(0,[z1,z1227,z3,z4,z5,z6]),(0,[z1,z3,z143,z5,z6,z697]),(0,[z1228,z2,z3,z4,z5,z6]),(0,[z343,z2,z3,z4,z55,z6]),(0,[z1,z2,z3,z1229,z4,z6])],[(0,[z221,z1,z4,z5,z144,z6]),(0,[z1,z2,z3,z4,z1230,z6]),(0,[z115,z1,z3,z4,z766,z6]),(0,[z1,z2,z4,z87,z5,z200]),(0,[z26,z1,z2,z5,z438,z54])],[(0,[z1,z2,z3,z4,z1231,z6]),(0,[z64,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z6,z1232]),(0,[z817,z1,z415,z4,z5,z6]),(0,[z48,z2,z3,z358,z5,z6]),(0,[z97,z2,z3,z4,z5,z61]),(0,[z1,z193,z4,z5,z341,z6]),(0,[z1233,z1,z2,z3,z5,z6]),(0,[z1,z1234,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z1235,z6]),(0,[z1,z2,z3,z130,z6,z762]),(0,[z1,z2,z4,z1236,z5,z6])],[(0,[z2,z666,z3,z4,z5,z77]),(0,[z1,z166,z3,z464,z5,z6]),(0,[z2,z3,z4,z71,z5,z6]),(0,[z1,z2,z1237,z4,z5,z6]),(0,[z1238,z2,z3,z4,z5,z6])]],
   [[(0,[z655,z56,z3,z4,z5,z6]),(0,[z1,z112,z800,z4,z5,z6]),(0,[z1,z2,z4,z5,z6,z1239]),(0,[z1,z2,z3,z5,z6,z72]),(0,[z1,z2,z83,z4,z117,z6])],[(0,[z1,z2,z3,z1240,z5,z6]),(0,[z1,z2,z3,z4,z1241,z6]),(0,[z1242,z2,z3,z4,z5,z6]),(0,[z26,z1,z2,z3,z53,z6])],[(0,[z1,z2,z3,z4,z6,z1243]),(0,[z26,z1,z2,z3,z5,z558]),(0,[z1,z2,z4,z5,z6,z736]),(0,[z202,z594,z1,z4,z5,z6])],[(0,[z2,z3,z4,z76,z6,z330]),(0,[z2,z3,z4,z5,z6,z1244]),(0,[z1,z4,z5,z6,z101,z158])],[(0,[z1,z2,z3,z4,z1245,z5]),(0,[z1,z2,z3,z4,z1246,z6]),(0,[z1247,z2,z3,z4,z5,z6]),(0,[z113,z2,z83,z4,z5,z6])],[(0,[z199,z2,z75,z4,z5,z6]),(0,[z411,z1,z2,z75,z5,z6]),(0,[z1,z1248,z3,z4,z5,z6]),(0,[z1,z3,z4,z5,z6,z1249]),(0,[z461,z3,z4,z5,z77,z6]),(0,[z1250,z2,z3,z4,z5,z6]),(0,[z1,z2,z4,z5,z6,z101])],[(0,[z1,z2,z75,z4,z247,z6]),(0,[z1,z2,z1251,z4,z5,z6]),(0,[z98,z133,z2,z4,z5,z6]),(0,[z98,z1,z2,z4,z247,z6]),(0,[z1252,z1,z2,z4,z5,z6])],[(0,[z1,z1253,z3,z4,z5,z6]),(0,[z1254,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z27,z6]),(1,[z1,z2,z3,z752,z4])]],
   [[(0,[z1,z193,z630,z4,z5,z6]),(0,[z1,z2,z3,z1255,z5,z6]),(0,[z1,z2,z3,z4,z578,z6]),(0,[z1,z2,z260,z128,z5,z6]),(0,[z2,z3,z1256,z4,z5,z6]),(0,[z357,z3,z4,z365,z5,z6])],[(0,[z23,z2,z468,z3,z4,z6]),(0,[z1,z2,z4,z5,z1257,z6]),(0,[z2,z3,z4,z5,z6,z1258]),(0,[z1,z2,z4,z5,z6,z1259]),(0,[z1,z2,z3,z4,z117,z6])],[(0,[z221,z239,z2,z4,z5,z6]),(0,[z1,z2,z4,z5,z6,z1260]),(0,[z1,z2,z7,z4,z138,z6]),(0,[z2,z94,z4,z8,z5,z6]),(0,[z26,z343,z2,z3,z5,z54])],[(0,[z48,z415,z3,z59,z5,z6]),(0,[z17,z1,z2,z128,z5,z6]),(0,[z1,z1261,z3,z4,z5,z6]),(0,[z411,z1,z2,z5,z149,z6]),(0,[z1,z2,z3,z4,z5,z736]),(0,[z1,z2,z405,z4,z230,z40]),(0,[z318,z2,z4,z5,z6,z101])],[(0,[z1,z2,z15,z4,z5,z6]),(0,[z1,z1262,z3,z4,z5,z6])],[(0,[z73,z633,z3,z4,z5,z6]),(0,[z97,z415,z3,z4,z5,z6]),(0,[z387,z58,z2,z3,z4,z6]),(0,[z1263,z2,z3,z4,z5,z6]),(1,[z1,z2,z4,z738,z6]),(0,[z1,z1264,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z1265,z6]),(0,[z343,z3,z4,z5,z6,z21]),(0,[z1266,z1,z3,z4,z5,z6])],[(0,[z133,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z6,z1267]),(0,[z116,z3,z4,z5,z51,z6])],[(0,[z415,z3,z4,z59,z5,z6]),(0,[z115,z1,z535,z3,z4,z6])]]]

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
theorem pb0 : chunkB SB 1 ((bkA.flatten.flatten.drop 0).take 528) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb1 : chunkB SB 1 ((bkA.flatten.flatten.drop 528).take 528) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb2 : chunkB SB 1 ((bkA.flatten.flatten.drop 1056).take 129) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pbend : ((bkA.flatten.flatten.drop 1185)).isEmpty = true := by
  decide +kernel

theorem windowsB : windowsG (chunkB SB 1) bkA.flatten.flatten 0 [528, 528, 129] = true :=
  windowsG_cons pb0 (windowsG_cons pb1 (windowsG_cons pb2 (windowsG_nil pbend)))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc0 : chunkOK 5 ((bkB.flatten.drop 0).take 106).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc1 : chunkOK 5 ((bkB.flatten.drop 106).take 108).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc2 : chunkOK 5 ((bkB.flatten.drop 214).take 42).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pcend : ((bkB.flatten.drop 256)).isEmpty = true := by
  decide +kernel

theorem windowsC : windowsF 5 bkB.flatten 0 [106, 108, 42] = true :=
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

end PEqualNP.Outside.L_meta_88587

theorem PEqualNP.Outside.L_meta_88587 :
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3937069224 * 2 ^ 32 + 3936913544) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3937069224 * 2 ^ 32 + 3936913544) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_88587.solve