import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_84701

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

abbrev W := BitVec 256

def ops (x y : W) : List W := [x &&& y, x ||| y, x &&& ~~~y, y &&& ~~~x]
def sep (x : W) : BitVec 128 := ((x >>> 128) ^^^ x).setWidth 128
def cuts (ws : List W) : BitVec 128 := ws.foldr (fun w v => sep w ||| v) 0
def goal : W := (-1 : BitVec 128) ++ (0 : BitVec 128)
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

def differs (i : Fin 128) (w : W) : Prop :=
  w.getLsbD (128+i.val) ≠ w.getLsbD i.val

theorem ops_differs (i : Fin 128) (a b : W) (z : W) (hz : z ∈ basicOps a b)
    (hd : differs i z) : differs i a ∨ differs i b := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  by_contra! fail
  obtain ⟨ha,hb⟩ := fail
  apply hd
  unfold differs at ha hb
  simp only [not_not] at ha hb
  have hi : 128+i.val < 256 := by omega
  have hi' : i.val < 256 := by omega
  rcases hz with rfl | rfl | rfl | rfl <;>
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, hi, hi', decide_true,
      Bool.true_and, ha, hb]

theorem cuts_spec (ws : List W) (i : Fin 128) :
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
  change (cuts ws)[j] = (BitVec.allOnes 128)[j]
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
  · change reachable av (BitVec.allOnes 256 &&& y)
    rw [BitVec.allOnes_and]; exact .inl hy
  rcases hy with rfl|rfl|⟨b,hb,eb⟩
  · rw [show x &&& (0 : W) = 0 from BitVec.and_zero]; exact .inl const
  · change reachable av (x &&& BitVec.allOnes 256)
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

private def bit (k : Fin 256) (z : W) : Bool := z[k.val]
private def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private theorem read_bit (w : List W) (i : ℕ) (k : Fin 256) :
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
theorem action_spec (w : List W) (g : Gate) (hg : legal g) (k : Fin 256) :
    step (w.map (bit k)) g = (w ++ [action w g]).map (bit k) := by
  obtain ⟨op,args⟩ := g
  obtain ⟨hop,cap⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change args.length ≤ 2 at cap
  rcases args with _|⟨i,_|⟨j,_|⟨u,tail⟩⟩⟩ <;> simp at cap
  all_goals have bit0 : (0 : W)[k.val] = false := by change (0#256)[k.val] = false; simp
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
  Nat.testBit (3939033280 * 2 ^ 32 + 3900751872) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

theorem bound_from_search (inputs : List W) (width : inputs.length = 6)
    (nd : inputs.Nodup) (reject : search 8 inputs = false)
    (sample : ∀ k : Fin 256,
      target (fun i => (inputs.getD i.val 0)[k.val]) = (~~~goal)[k.val])
    (gs : List Gate) (o : ℕ) (hg : ∀ g ∈ gs, legal g)
    (he : ∀ x : Fin 6 → Bool, Circuit.eval ⟨gs,o⟩ (List.ofFn x) = target x) :
    8 < binaryCost gs := by
  by_contra! low
  have init : ∀ u ∈ inputs, holds inputs.toFinset u := by
    intro u hu
    exact .inr (.inr ⟨u, List.mem_toFinset.mpr hu, .inl rfl⟩)
  have evaluate (k : Fin 256) :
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
  [(0x90af0f1f80eefc2a#64 ++ 0xa1215e1e3f01ddf8#64 ++ 0xb9ff1f3f81fffc75#64 ++ 0xdb73fe3e7f03fff8#64 : BitVec 256),
   (0x02607741b6176d98#64 ++ 0x1004c0ee836c2edb#64 ++ 0xde61ffc3fe1ffffe#64 ++ 0xfdbcc3ff87fc3fff#64 : BitVec 256),
   (0x0d81a0aedb61b686#64 ++ 0x081b03415db6c36d#64 ++ 0xff81e1ffffe1ffbf#64 ++ 0x6fff03c3ffffc3ff#64 : BitVec 256),
   (0x5f7601f40dba1b01#64 ++ 0x84beec03e81b7436#64 ++ 0x7ffe01fc0ffe1fdf#64 ++ 0x8efffc03f81ffc3f#64 : BitVec 256),
   (0x2fdbfa000fddc000#64 ++ 0x7c5fb7f4001fbb80#64 ++ 0x7ffffe000fffe067#64 ++ 0xf0fffffc001fffc0#64 : BitVec 256),
   (0xf7fdddfb60000000#64 ++ 0x03effbbbf6c00000#64 ++ 0x97fffffff0000007#64 ++ 0xff2fffffffe00000#64 : BitVec 256)]

def witness : Circuit :=
  ⟨[⟨.and, [0, 3]⟩, ⟨.or, [6, 1]⟩, ⟨.and, [0, 4]⟩, ⟨.and, [8, 2]⟩, ⟨.or, [9, 5]⟩, ⟨.or, [8, 2]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [12, 10]⟩, ⟨.and, [7, 11]⟩, ⟨.and, [14, 13]⟩], 15⟩

def mkw (a b c d : BitVec 64) : W := a ++ b ++ c ++ d

def z0 : W := mkw 0x02607741b6176d98 0x1004c0ee836c2edb 0xde61ffc3fe1ffffe 0xfdbcc3ff87fc3fff

def z1 : W := mkw 0x0d81a0aedb61b686 0x081b03415db6c36d 0xff81e1ffffe1ffbf 0x6fff03c3ffffc3ff

def z2 : W := mkw 0x22e9ff41b657ed98 0x7845d3fe836cafdb 0xde61ffc3fe1ffffe 0xfdbcc3ff87fc3fff

def z3 : W := mkw 0x2fdbfa000fddc000 0x7c5fb7f4001fbb80 0x7ffffe000fffe067 0xf0fffffc001fffc0

def z4 : W := mkw 0x5f7601f40dba1b01 0x84beec03e81b7436 0x7ffe01fc0ffe1fdf 0x8efffc03f81ffc3f

def z5 : W := mkw 0x90af0f1f80eefc2a 0xa1215e1e3f01ddf8 0xb9ff1f3f81fffc75 0xdb73fe3e7f03fff8

def z6 : W := mkw 0xf7fdddfb60000000 0x03effbbbf6c00000 0x97fffffff0000007 0xff2fffffffe00000

def z7 : W := mkw 0xffffdfffedfeff2b 0xa7ffffbfffdbfdfe 0xffffffffffffffff 0xffffffffffffffff

def z8 : W := mkw 0xbfdffa1e0ffdd022 0xfd7fbff43c1ffba0 0x7ffffe3c0fffe067 0xf2fffffc781fffc0

def z9 : W := mkw 0x0081a00ad241a486 0x0801034015a48349 0x8001e003f001e020 0x610003c007e003c0

def z10 : W := mkw 0x902405bfd0223eae 0x8120480b7fa0447d 0x800001fff0001f98 0x0f000003ffe0003f

def z11 : W := mkw 0x9dafafbfdbeffeae 0xa93b5f5f7fb7dffd 0xffffffffffffffff 0xffffffffffffffff

def z12 : W := mkw 0xffffffff8fffff2b 0xfdffffffff1ffffe 0xffffffff8fffffff 0xffffffffff1fffff

def z13 : W := mkw 0xf27e5f51249c4000 0x77e4fcbea2493880 0x007e1e00001e0040 0x9000fc3c00003c00

def z14 : W := mkw 0x5f7605f5bdba3f99 0x84beec0beb7b747f 0xfffe01fffffe1fdf 0x8ffffc03fffffc3f

def z15 : W := mkw 0x90af0fbfd0eefeae 0xa1215e1f7fa1ddfd 0xb9ff1ffff1fffffd 0xdf73fe3fffe3ffff

def z16 : W := mkw 0x0f5200000d980000 0x041ea400001b3000 0x7ffe00000ffe0047 0x80fffc00001ffc00

def z17 : W := mkw 0x9024051f80223c2a 0x8120480a3f004478 0x8000013f80001c10 0x0b0000027f000038

def z18 : W := mkw 0x008b0a0000ccc000 0x2001161400019980 0x39ff1e0001ffe065 0xd073fe3c0003ffc0

def z19 : W := mkw 0x0260554124120900 0x0004c0aa82482412 0xde61ffc3fe1e1fde 0xfdbcc3ff87fc3c3f

def z20 : W := mkw 0x02627745b6fffdba 0xb004c4ee8b6dfffb 0xfe61ffc3fffffffe 0xfdfcc3ff87ffffff

def z21 : W := mkw 0x0002020480eefc2a 0xa00004040901ddf8 0x2800000001fffc70 0x005000000003fff8

def z22 : W := mkw 0x6750d0e060000000 0x02cea1a1c0c00000 0x0600e0c070000002 0x240c01c180e00000

def z23 : W := mkw 0x0000000000000000 0x0000000000000000 0x9601e1c3f0000006 0x6d2c03c387e00000

def z24 : W := mkw 0x00200541b0022d98 0x0000400a8360045b 0x800001c3f0001f98 0x0d00000387e0003f

def z25 : W := mkw 0x0240004004100100 0x0004800080082002 0x460000c00e00038a 0x048c0001801c0007

def z26 : W := mkw 0x5f7677f5bfbf7f99 0x94beecefeb7f7eff 0xffffffffffffffff 0xffffffffffffffff

def z27 : W := mkw 0x0260554120000000 0x0004c0aa82400000 0x9661ffc3f0000006 0xfd2cc3ff87e00000

def z28 : W := mkw 0x5f7655f52dba1b01 0x84beecabea5b7436 0xfffffffffffe1fdf 0xfffffffffffffc3f

def z29 : W := mkw 0x0d0000a409201200 0x001a000148124024 0x7f8001fc0fe01f9f 0x0eff0003f81fc03f

def z30 : W := mkw 0x52760150049a0901 0x84a4ec02a0093412 0x007e0000001e0040 0x8000fc0000003c00

def z31 : W := mkw 0x080020049b61b686 0x081000400936c36d 0x680000000fe1ffb8 0x00d00000001fc3ff

def z32 : W := mkw 0xf27c5d5120000000 0x03e4f8baa2400000 0x007e1e0000000000 0x9000fc3c00000000

def z33 : W := mkw 0x1da7a1bedbebbe86 0x883b4f437db7d77d 0xffffe1ffffffffff 0xefffffc3ffffffff

def z34 : W := mkw 0x6fdbfae06fddc000 0x7edfb7f5c0dfbb80 0x7ffffec07fffe067 0xf4fffffd80ffffc0

def z35 : W := mkw 0x2ffbff41bfdfed98 0x7c5ff7fe837fbfdb 0xffffffc3ffffffff 0xfdffffff87ffffff

def z36 : W := mkw 0x0260014004120900 0x0004c00280082412 0x5e6001c00e1e1fde 0x8cbcc003801c3c3f

def z37 : W := mkw 0xf59ddcbb60000000 0x03eb3bb976c00000 0x819ffe3ff0000001 0x73033ffc7fe00000

def z38 : W := mkw 0x9024051b00000000 0x0120480a36000000 0x8000013f80000000 0x0b0000027f000000

def z39 : W := mkw 0x0000220006154000 0x10000044000c2a80 0x480000000e1fe060 0x00900000001c3fc0

def z40 : W := mkw 0x0240720006154000 0x100480e4000c2a80 0x5e61fe000e1fe066 0xf0bcc3fc001c3fc0

def z41 : W := mkw 0xdfffafffdfffffaf 0xadbfff5fffbfffff 0xffffffffffffffff 0xffffffffffffffff

def z42 : W := mkw 0x02e1f74bf657ed9e 0x1805c3ee97ecafdb 0xde61ffc3fe1ffffe 0xfdbcc3ff87fc3fff

def z43 : W := mkw 0x0081000e8060b402 0x000102001d00c168 0xb981013f81e1fc35 0x4b7302027f03c3f8

def z44 : W := mkw 0x90ad0d1b00000000 0x01215a1a36000000 0x91ff1f3f80000005 0xdb23fe3e7f000000

def z45 : W := mkw 0xb7fddd1b00000000 0x016ffbba36000000 0x97ffff3f80000007 0xfb2ffffe7f000000

def z46 : W := mkw 0xb0addd1b60000000 0x03615bba36c00000 0x91ffff3ff0000005 0xfb23fffe7fe00000

def z47 : W := mkw 0x0000700032010090 0x100000e000640201 0x0000e00070000000 0x200001c000e00000

def z48 : W := mkw 0xf7ffddff60e89022 0xa3efffbbfec1d120 0xb7fffffff1e00007 0xff6fffffffe3c000

def z49 : W := mkw 0x2750d00000000000 0x004ea1a000000000 0x0600e00000000002 0x200c01c000000000

def z50 : W := mkw 0x0000200092012480 0x0000004001240249 0xde01e1c3fe01ffbe 0x6dbc03c387fc03ff

def z51 : W := mkw 0x902e0f11008e4828 0xa1205c1e22011c90 0x007e1e00001e0040 0x9000fc3c00003c00

def z52 : W := mkw 0x080222049beffeae 0xa81004440937dffd 0x680000000ffffff8 0x00d00000001fffff

def z53 : W := mkw 0x0d00a0a05b010284 0x081a014140b60205 0x4600e0c07e00038a 0x248c01c180fc0007

def z54 : W := mkw 0x22db5a0004dcc000 0x7445b6b40009b980 0x39ff1e0001ffe065 0xd073fe3c0003ffc0

def z55 : W := mkw 0x0260014000000000 0x0004c00280000000 0x166001c000000006 0x8c2cc00380000000

def z56 : W := mkw 0x90af0f1b80ceec2a 0xa1215e1e37019dd8 0x807f1e03801fe060 0xd100fe3c07003fc0

def z57 : W := mkw 0x1026011400aa1800 0x80204c0228015430 0x39fe013c01fe1c55 0x8a73fc027803fc38

def z58 : W := mkw 0xd77405fb60000000 0x03aee80bf6c00000 0x97fe01fff0000007 0x8f2ffc03ffe00000

def z59 : W := mkw 0x7774d1f060000000 0x02eee9a3e0c00000 0x17fee1fc70000007 0xae2ffdc3f8e00000

def z60 : W := mkw 0x0d8180ae49609206 0x081b03015c92c124 0x2180003c01e00001 0x024300007803c000

def z61 : W := mkw 0x2f50f0403f110190 0x5c5ea1e0807e2203 0x4600e0c07e00038a 0x248c01c180fc0007

def z62 : W := mkw 0x2d9ba8aedbe9b686 0x6c5b37515db7d36d 0xff9fe1ffffe1ffbf 0x6fff3fc3ffffc3ff

def z63 : W := mkw 0x0f5272000f9d4000 0x141ea4e4001f3a80 0x7ffffe000fffe067 0xf0fffffc001fffc0

def z64 : W := mkw 0x502401f400221b01 0x80a04803e8004436 0x000001fc00001f98 0x0e000003f800003f

def z65 : W := mkw 0x080020000f110000 0x5c100040001e2200 0x400000000e000000 0x00800000001c0000

def z66 : W := mkw 0x0d83a0aedffbbf87 0x8c1b07415dbff77f 0xff81e1ffffffffff 0x6fff03c3ffffffff

def z67 : W := mkw 0x908f0a1e00ecd022 0xa1211e143c01d9a0 0x39ff1e3c01ffe065 0xd273fe3c7803ffc0

def z68 : W := mkw 0x7ffffbf40fffdb01 0xfcfffff7e81fffb6 0x7ffffffc0fffffff 0xfefffffff81fffff

def z69 : W := mkw 0x2fd1f0000f518000 0x5c5fa3e0001ea300 0x7f81e0000fe1e027 0x60ff03c0001fc3c0

def z70 : W := mkw 0xdfff0fff8dfeff2b 0xa5bffe1fff1bfdfe 0xffff1fff8fffffff 0xdffffe3fff1fffff

def z71 : W := mkw 0x90ad0f1f8066fc2a 0xa1215a1e3f00cdf8 0x80011f3f8001fc30 0x5b00023e7f0003f8

def z72 : W := mkw 0x288bfa000fddc000 0x7c5117f4001fbb80 0x6801fe000fffe060 0x70d003fc001fffc0

def z73 : W := mkw 0x0fe1f7efff77ff9e 0x181fc3efdffeefff 0xffe1ffffffffffff 0xffffc3ffffffffff

def z74 : W := mkw 0x0802000009c88000 0x6c10040000139100 0x2000000001e00000 0x004000000003c000

def z75 : W := mkw 0x577455f120000000 0x00aee8abe2400000 0x97fffffff0000007 0xff2fffffffe00000

def z76 : W := mkw 0xf7fddd5120000000 0x03effbbaa2400000 0x17fffe0000000007 0xf02ffffc00000000

def z77 : W := mkw 0xd02405fff0203686 0x03a0480bffe0406d 0x800001fff0001f98 0x0f000003ffe0003f

def z78 : W := mkw 0xd02405ff80223f2b 0x81a0480bff00447e 0x800001ff80001f98 0x0f000003ff00003f

def z79 : W := mkw 0x0240000004100000 0x0004800000082000 0x5e6000000e1e0046 0x80bcc000001c3c00

def z80 : W := mkw 0x10af0b1400eed800 0xa0215e162801ddb0 0x39ff1f3c01fffc75 0xda73fe3e7803fff8

def z81 : W := mkw 0x7fffd9f40dba1b01 0x84ffffb3e81b7436 0x7ffffffc0ffe1fdf 0xfefffffff81ffc3f

def z82 : W := mkw 0x2d9b880009c88000 0x6c5b371000139100 0x219e000001e00001 0x00433c000003c000

def z83 : W := mkw 0x0802000409a81201 0x8410040008135024 0x2000000001e00000 0x004000000003c000

def z84 : W := mkw 0x926e5f51249e4938 0xb124dcbea2493c92 0x007e1e00001e0040 0x9000fc3c00003c00

def z85 : W := mkw 0xfffdffffff77ff9e 0x1bfffbfffffeefff 0xffffffffffffffff 0xffffffffffffffff

def z86 : W := mkw 0x0000060180046408 0x0000000c030008c8 0x80011e038001e020 0x5100023c070003c0

def z87 : W := mkw 0x908f081e00e89022 0xa1211e103c01d120 0x219e003c01e00001 0x02433c007803c000

def z88 : W := mkw 0xf7fdfffbf6176d98 0x13effbfff7ec2edb 0xdffffffffe1fffff 0xffbffffffffc3fff

def z89 : W := mkw 0x2089fa000245c000 0x784113f400048b80 0x0001fe000001e020 0x700003fc000003c0

def z90 : W := mkw 0x67d9d8e060000000 0x02cfb3b1c0c00000 0x17fffec070000007 0xf42ffffd80e00000

def z91 : W := mkw 0x90af091e00ea9822 0xa1215e123c01d530 0x39fe013c01fe1c55 0x8a73fc027803fc38

def z92 : W := mkw 0x0020070180066c08 0x0000400e03000cd8 0x98611f03801ffc74 0xd930c23e07003ff8

def z93 : W := mkw 0x90a5051f8062bc2a 0x81214a0a3f00c578 0xb981013f81e1fc35 0x4b7302027f03c3f8

def z94 : W := mkw 0x058180aa40000000 0x000b030154800000 0x9781e1fff0000007 0x6f2f03c3ffe00000

def z95 : W := mkw 0xfffdfdfffb61b686 0x0bfffbfbfff6c36d 0xffffffffffe1ffbf 0xffffffffffffc3ff

def z96 : W := mkw 0x02607541b6132d98 0x1004c0ea836c265b 0xc600e1c3fe001f9a 0x2d8c01c387fc003f

def z97 : W := mkw 0x0d8baaaedbedf686 0x281b17555db7dbed 0xffffffffffffffff 0xffffffffffffffff

def z98 : W := mkw 0x5f7401f40d321b01 0x84bee803e81a6436 0x460001fc0e001f9a 0x0e8c0003f81c003f

def z99 : W := mkw 0x2f50f0000f110000 0x5c5ea1e0001e2200 0x4600e0000e000002 0x208c01c0001c0000

def z100 : W := mkw 0x1006001400a81000 0x80200c0028015020 0x219e003c01e00001 0x02433c007803c000

def z101 : W := mkw 0x000000aed0203686 0x000000015da0406d 0x800001fff0001f98 0x0f000003ffe0003f

def z102 : W := mkw 0x0d81a0000b418000 0x081b034000168300 0x7f81e0000fe1e027 0x60ff03c0001fc3c0

def z103 : W := mkw 0xf774d5fb60000000 0x03eee9abf6c00000 0x8600e1fff0000002 0x2f0c01c3ffe00000

def z104 : W := mkw 0xffffddff6dba1b01 0x87ffffbbfedb7436 0xfffffffffffe1fdf 0xfffffffffffffc3f

def z105 : W := mkw 0x4f5000e00d100301 0x049ea001c01a2006 0x460000c00e00038a 0x048c0001801c0007

def z106 : W := mkw 0xd7ff0fff80eefc2a 0xa1affe1fff01ddf8 0xbfff1fff81fffc77 0xdf7ffe3fff03fff8

def z107 : W := mkw 0x080200040dba1b01 0x84100400081b7436 0x680000000ffe1fd8 0x00d00000001ffc3f

def z108 : W := mkw 0xa089dc0b60000000 0x034113b816c00000 0x8001fe03f0000000 0x710003fc07e00000

def z109 : W := mkw 0xf59f88be40e89022 0xa3eb3f117c81d120 0x219e003c01e00001 0x02433c007803c000

def z110 : W := mkw 0x5f5600b40db81201 0x84beac01681b7024 0x7ffe003c0ffe0047 0x82fffc00781ffc00

def z111 : W := mkw 0x5ff7a1fedffbbf87 0x8cbfef43fdbff77f 0xffffe1ffffffffff 0xefffffc3ffffffff

def z112 : W := mkw 0x80890e0b8044e42a 0x2101121c170089c8 0x80011e038001e020 0x5100023c070003c0

def z113 : W := mkw 0x00007601b2056498 0x100000ec03640ac9 0x8001fe03f001e020 0x710003fc07e003c0

def z114 : W := mkw 0x080222000fddc000 0x7c100444001fbb80 0x680000000fffe060 0x00d00000001fffc0

def z115 : W := mkw 0x27d9d80000000000 0x004fb3b000000000 0x17fffe0000000007 0xf02ffffc00000000

def z116 : W := mkw 0x2089fe01b245e498 0x784113fc03648bc9 0x8001fe03f001e020 0x710003fc07e003c0

def z117 : W := mkw 0x9024051100020828 0x8120480a22000410 0x0000000000000000 0x0000000000000000

def z118 : W := mkw 0x000000048060b402 0x000000000900c168 0x2800000001e1fc30 0x005000000003c3f8

def z119 : W := mkw 0x7f76f1f40fbb1b01 0xdcfeede3e81f7636 0x7ffee1fc0ffe1fdf 0xaefffdc3f81ffc3f

def z120 : W := mkw 0x27dbda0000ccc000 0x204fb7b400019980 0x3ffffe0001ffe067 0xf07ffffc0003ffc0

def z121 : W := mkw 0xf7ffdfffe0eefc2a 0xa3efffbfffc1ddf8 0xbffffffff1fffc77 0xff7fffffffe3fff8

def z122 : W := mkw 0x5f7401f00d100301 0x04bee803e01a2006 0x57fe01fc0e00038f 0x8eaffc03f81c0007

def z123 : W := mkw 0x0260774126174918 0x1004c0ee824c2e92 0x5e61fe000e1fe066 0xf0bcc3fc001c3fc0

def z124 : W := mkw 0x5f76a1f45fbb1b85 0x8cbeed43e8bf7637 0x7ffee1fc7ffe1fdf 0xaefffdc3f8fffc3f

def z125 : W := mkw 0xd0af0fff80eeff2b 0xa1a15e1fff01ddfe 0xb9ff1fff81fffffd 0xdf73fe3fff03ffff

def z126 : W := mkw 0xf27e5d51249a0901 0x87e4fcbaa2493412 0x007e1e00001e0040 0x9000fc3c00003c00

def z127 : W := mkw 0x0240704036110190 0x100480e0806c2203 0x4600e0c07e00038a 0x248c01c180fc0007

def z128 : W := mkw 0x92ef7f5fb6fffdba 0xb125defebf6dfffb 0xffffffffffffffff 0xffffffffffffffff

def z129 : W := mkw 0x2d9b8a0009ccc000 0x6c5b371400139980 0x39ff1e0001ffe065 0xd073fe3c0003ffc0

def z130 : W := mkw 0x5f7601f00d980000 0x04beec03e01b3000 0x7ffe01fc0ffe0047 0x8efffc03f81ffc00

def z131 : W := mkw 0x5ff5a1fedb61b686 0x08bfeb43fdb6c36d 0xffffe1ffffe1ffbf 0xefffffc3ffffc3ff

def z132 : W := mkw 0x27f9dd4120000000 0x004ff3ba82400000 0x97ffffc3f0000007 0xfd2fffff87e00000

def z133 : W := mkw 0x5d1600b40dba1b01 0x84ba2c01681b7436 0x699e003c0ffe1fd9 0x02d33c00781ffc3f

def z134 : W := mkw 0x0081000000408000 0x0001020000008100 0x3981000001e1e025 0x407302000003c3c0

def z135 : W := mkw 0x5f7603f48dfeff2b 0xa4beec07e91bfdfe 0x7ffe01fc0fffffff 0x8efffc03f81fffff

def z136 : W := mkw 0x0260574124164918 0x1004c0ae82482c92 0x00601e00001e0040 0x9000c03c00003c00

def z137 : W := mkw 0xf7fddffbe0066c08 0x03effbbff7c00cd8 0x9ffffffff01ffc77 0xff3fffffffe03ff8

def z138 : W := mkw 0x2f5a5a000d9c4000 0x745eb4b4001b3880 0x7ffe1e000ffe0047 0x90fffc3c001ffc00

def z139 : W := mkw 0xd02405ff60221b01 0x83a0480bfec04436 0x800001fff0001f98 0x0f000003ffe0003f

def z140 : W := mkw 0x6f50d0e06d100301 0x06dea1a1c0da2006 0x4600e0c07e00038a 0x248c01c180fc0007

def z141 : W := mkw 0x0d81f6affb65f69e 0x181b03ed5ff6cbed 0xff81ffffffe1ffbf 0x7fff03ffffffc3ff

def z142 : W := mkw 0x0081200e9261b482 0x000102401d24c369 0xff81e1ffffe1ffbf 0x6fff03c3ffffc3ff

def z143 : W := mkw 0x0000220096176d98 0x10000044012c2edb 0x480000000e1ffff8 0x00900000001c3fff

def z144 : W := mkw 0x577401f000000000 0x00aee803e0000000 0x17fe01fc00000007 0x8e2ffc03f8000000

def z145 : W := mkw 0x90af0d1f00e89022 0xa1215e1a3e01d120 0xb1ff1f3f81e00005 0xdb63fe3e7f03c000

def z146 : W := mkw 0x2f5afa000f9d4000 0x7c5eb5f4001f3a80 0x467efe000e1e0042 0xb08cfdfc001c3c00

def z147 : W := mkw 0x0260734006174900 0x1004c0e6800c2e92 0x5e61ffc00e1ffffe 0xfcbcc3ff801c3fff

def z148 : W := mkw 0x0000000e80203402 0x000000001d004068 0x8000013f80001c10 0x0b0000027f000038

def z149 : W := mkw 0xf59d88ba40000000 0x03eb3b1174800000 0x019e003c00000001 0x02033c0078000000

def z150 : W := mkw 0xfffdfdfb6b418000 0x0bfffbfbf6d68300 0xffffffffffe1e027 0xffffffffffffc3c0

def z151 : W := mkw 0x0260574124164918 0x1004c0ae82482c92 0x9661ffc3f01e0046 0xfd2cc3ff87e03c00

def z152 : W := mkw 0xfffffffb6fddc000 0x7ffffffff6dfbb80 0xffffffffffffe067 0xffffffffffffffc0

def z153 : W := mkw 0x475000e000000000 0x008ea001c0000000 0x060000c000000002 0x040c000180000000

def z154 : W := mkw 0xf7fd89fa40000000 0x03effb13f4800000 0x17fe01fc00000007 0x8e2ffc03f8000000

def z155 : W := mkw 0x2f50f2000f154000 0x5c5ea1e4001e2a80 0x5e61fe000e1fe066 0xf0bcc3fc001c3fc0

def z156 : W := mkw 0x90af0f1b00ccc000 0x21215e1e36019980 0xb9ff1f3f81ffe065 0xdb73fe3e7f03ffc0

def z157 : W := mkw 0xd02405fb60000000 0x03a0480bf6c00000 0x800001fff0000000 0x0f000003ffe00000

def z158 : W := mkw 0x2ffbff018fdfec08 0x7c5ff7fe031fbfd8 0xffffff038ffffc77 0xf9fffffe071ffff8

def z159 : W := mkw 0xff7e5df52dba1b01 0x87fefcbbea5b7436 0x7ffe1ffc0ffe1fdf 0x9efffc3ff81ffc3f

def z160 : W := mkw 0x9fefffffffffffbe 0xb93fdfffffffffff 0xffffffffffffffff 0xffffffffffffffff

def z161 : W := mkw 0x0020050180022c08 0x0000400a03000458 0x8000010380001c10 0x0900000207000038

def z162 : W := mkw 0x577401f004120900 0x00aee803e0082412 0x5ffe01fc0e1e1fdf 0x8ebffc03f81c3c3f

def z163 : W := mkw 0x902e0f1f80ae7c2a 0xa1205c1e3f015cf8 0x807e1f3f801e1c50 0x9b00fc3e7f003c38

def z164 : W := mkw 0x7f76d1f46dba1b01 0x86feeda3e8db7436 0x7ffee1fc7ffe1fdf 0xaefffdc3f8fffc3f

def z165 : W := mkw 0x182601140dba1b01 0x84304c02281b7436 0x79fe013c0ffe1fdd 0x8af3fc02781ffc3f

def z166 : W := mkw 0x5d1600b409a81201 0x84ba2c0168135024 0x219e003c01e00001 0x02433c007803c000

def z167 : W := mkw 0x0020050100000000 0x0000400a02000000 0x90611f0380000004 0xd920c23e07000000

def z168 : W := mkw 0x00ab0f0180ceec08 0x2001561e03019dd8 0xb9ff1f0381fffc75 0xd973fe3e0703fff8

def z169 : W := mkw 0x0020054120000000 0x0000400a82400000 0x800001c3f0000000 0x0d00000387e00000

def z170 : W := mkw 0xf7ffdffb608e4828 0xa3efffbff6c11c90 0x97fffffff01e0047 0xff2fffffffe03c00

def z171 : W := mkw 0x577477f1b6176d98 0x10aee8efe36c2edb 0xdffffffffe1fffff 0xffbffffffffc3fff

def z172 : W := mkw 0x9024055fb0223dba 0x8120480abf60447b 0x800001fff0001f98 0x0f000003ffe0003f

def z173 : W := mkw 0xfffffdfffffbbf87 0x8ffffffbfffff77f 0xffffffffffffffff 0xffffffffffffffff

def z174 : W := mkw 0x0240724036154190 0x100480e4806c2a83 0x5e61fec07e1fe3ee 0xf4bcc3fd80fc3fc7

def z175 : W := mkw 0x908f0a1e80eefc2a 0xa1211e143d01ddf8 0x299e003c01fffc71 0x02533c007803fff8

def z176 : W := mkw 0xfd9d88be49609206 0x0bfb3b117c92c124 0x219e003c01e00001 0x02433c007803c000

def z177 : W := mkw 0x1266015404ba1900 0x8024cc02a8097432 0x7ffe01fc0ffe1fdf 0x8efffc03f81ffc3f

def z178 : W := mkw 0xa089fc0bf241a486 0x0b4113f817e48349 0x8001fe03f001e020 0x710003fc07e003c0

def z179 : W := mkw 0x9026051f80aa3c2a 0x81204c0a3f015478 0xb9fe013f81fe1c55 0x8b73fc027f03fc38

def z180 : W := mkw 0x0d00a0aedb213686 0x081a01415db6426d 0xc600e1fffe001f9a 0x2f8c01c3fffc003f

def z181 : W := mkw 0x0000200092012480 0x0000004001240249 0x480000000e01ffb8 0x00900000001c03ff

def z182 : W := mkw 0x00a1070f8066fc0a 0x0001420e1f00cdf8 0xb9e11f3f81fffc75 0xdb73c23e7f03fff8

def z183 : W := mkw 0x2fdbfa403fddc190 0x7c5fb7f4807fbb83 0x7ffffec07fffe3ef 0xf4fffffd80ffffc7

def z184 : W := mkw 0x0581800000000000 0x000b030000000000 0x1781e00000000007 0x602f03c000000000

def z185 : W := mkw 0x227a7f41b69f6d98 0x7444f4fe836d3edb 0xde7fffc3fe1ffffe 0xfdbcffff87fc3fff

def z186 : W := mkw 0xa589dcab60000000 0x034b13b956c00000 0x9781fffff0000007 0x7f2f03ffffe00000

def z187 : W := mkw 0x727e5b50049e4901 0xf4e4fcb6a0093c92 0x007e1e00001e0040 0x9000fc3c00003c00

def z188 : W := mkw 0x0089080000000000 0x0001121000000000 0x11ff1e0000000005 0xd023fe3c00000000

def z189 : W := mkw 0x7fdffab40ffdd201 0xfcffbff5681ffba4 0x7ffffe3c0fffe067 0xf2fffffc781fffc0

def z190 : W := mkw 0x0d81a0aa4b418000 0x081b034154968300 0xff81e1ffffe1e027 0x6fff03c3ffffc3c0

def z191 : W := mkw 0x52765751249e4919 0x94a4ecaea2493c92 0x007e1e00001e0040 0x9000fc3c00003c00

def z192 : W := mkw 0x2fdbda000ddcc000 0x7c5fb7b4001bb980 0x21fe1e0001fe0041 0x9043fc3c0003fc00

def z193 : W := mkw 0x0f5000000d100000 0x041ea000001a2000 0x460000000e000002 0x008c0000001c0000

def z194 : W := mkw 0x0081800a40000000 0x0001030014800000 0x8001e003f0000000 0x610003c007e00000

def z195 : W := mkw 0x5fff0bf40dfedb01 0xa4bffe17e81bfdb6 0x7fff1ffc0fffffff 0xdefffe3ff81fffff

def z196 : W := mkw 0x0d00a0a4db61b686 0x081a014149b6c36d 0x6e00e0c07fe1ffba 0x24dc01c180ffc3ff

def z197 : W := mkw 0xf7ffdffb60ccc000 0x23efffbff6c19980 0xbffffffff1ffe067 0xff7fffffffe3ffc0

def z198 : W := mkw 0xbfffff5fbffffdba 0xfd7ffffebf7ffffb 0xffffffffffffffff 0xffffffffffffffff

def z199 : W := mkw 0xf7fdfdfb76110190 0x13effbfbf6ec2203 0xd7fffffffe00038f 0xffaffffffffc0007

def z200 : W := mkw 0x9da5a5bfdb63beae 0x893b4b4b7fb6c77d 0xff81e1ffffe1ffbf 0x6fff03c3ffffc3ff

def z201 : W := mkw 0x0f7201400d9a0900 0x041ee402801b3412 0x7ffe01c00ffe1fdf 0x8cfffc03801ffc3f

def z202 : W := mkw 0x908f0e1f80ecf42a 0xa1211e1c3f01d9e8 0xa19f1e3f81e1e021 0x53433e3c7f03c3c0

def z203 : W := mkw 0xffffffffffbf7f99 0x97ffffffffff7eff 0xffffffffffffffff 0xffffffffffffffff

def z204 : W := mkw 0x5f7601f00d9a0b01 0x84beec03e01b3416 0x467e00c00e1e03ca 0x848cfc01801c3c07

def z205 : W := mkw 0xf7fdddfb64120900 0x03effbbbf6c82412 0xdffffffffe1e1fdf 0xffbffffffffc3c3f

def z206 : W := mkw 0x0d81a2aedf77ff9e 0x181b03455dbeefff 0xff81e1ffffffffff 0x6fff03c3ffffffff

def z207 : W := mkw 0x90af0f1100cec828 0xa1215e1e22019d90 0x39ff1e0001ffe065 0xd073fe3c0003ffc0

def z208 : W := mkw 0x0fc1f0eeff71b796 0x181f83e1ddfee36f 0xff81e1ffffe1ffbf 0x6fff03c3ffffc3ff

def z209 : W := mkw 0x27d9d8aa40000000 0x004fb3b154800000 0x97fffffff0000007 0xff2fffffffe00000

def z210 : W := mkw 0x80890c0b00000000 0x0101121816000000 0x80011e0380000000 0x5100023c07000000

def z211 : W := mkw 0x0d81a0aa5b010284 0x081b034154b60205 0xd781e1fffe00038f 0x6faf03c3fffc0007

def z212 : W := mkw 0x008b0a0e80ecf402 0x200116141d01d9e8 0xb9ff1f3f81fffc75 0xdb73fe3e7f03fff8

def z213 : W := mkw 0x0081a00ed261b486 0x080103401da4c369 0xb981e13ff1e1fc35 0x6b7303c27fe3c3f8

def z214 : W := mkw 0x0fc1f2000f55c000 0x181f83e4001eab80 0x7fe1fe000fffe067 0xf0ffc3fc001fffc0

def z215 : W := mkw 0x80897e0bb245e4ba 0x310112fc17648bc9 0x8001fe03f001e020 0x710003fc07e003c0

def z216 : W := mkw 0x0260714036130990 0x1004c0e2806c2613 0x5e60e1c07e1e1fde 0xacbcc1c380fc3c3f

def z217 : W := mkw 0xf7fddffbe044e42a 0x23effbbff7c089c8 0x97fffffff001e027 0xff2fffffffe003c0

def z218 : W := mkw 0x02605741a0066c08 0x0004c0ae83400cd8 0x9e61ffc3f01ffc76 0xfd3cc3ff87e03ff8

def z219 : W := mkw 0x90af0f5fb0eefdba 0xa1215e1ebf61ddfb 0xb9ff1ffff1fffffd 0xdf73fe3fffe3ffff

def z220 : W := mkw 0x92ed5d5b20000000 0x0125dabab6400000 0x97fffffff0000007 0xff2fffffffe00000

def z221 : W := mkw 0x2258580000000000 0x0044b0b000000000 0x007e1e0000000000 0x9000fc3c00000000

def z222 : W := mkw 0x0fdb0a000ddcc000 0x241fb614001bb980 0x7fff1e000fffe067 0xd0fffe3c001fffc0

def z223 : W := mkw 0x0240700006110000 0x100480e0000c2200 0x4600e0000e000002 0x208c01c0001c0000

def z224 : W := mkw 0x7ffffff5bfffff99 0xfcffffffeb7fffff 0xffffffffffffffff 0xffffffffffffffff

def z225 : W := mkw 0xf27c5f5124164918 0x13e4f8bea2482c92 0x007e1e00001e0040 0x9000fc3c00003c00

def z226 : W := mkw 0xf27e5f51208e4828 0xa3e4fcbea2411c90 0x007e1e00001e0040 0x9000fc3c00003c00

def z227 : W := mkw 0x0020070100064808 0x0000400e02000c90 0x00601e00001e0040 0x9000c03c00003c00

def z228 : W := mkw 0x20085a0000044000 0x704010b400000880 0x00001e0000000000 0x1000003c00000000

def z229 : W := mkw 0x10a7011e80eabc02 0x80214e023d01d578 0xb9ff013f81fffc75 0xcb73fe027f03fff8

def z230 : W := mkw 0xffffffff6fffdb01 0xfffffffffedfffb6 0xffffffffffffffff 0xffffffffffffffff

def z231 : W := mkw 0x000022000245c000 0x7800004400048b80 0x000000000001e020 0x00000000000003c0

def z232 : W := mkw 0xffffffffeffffc2a 0xffffffffffdffff8 0xfffffffffffffc77 0xfffffffffffffff8

def z233 : W := mkw 0x0d81a0a05b418284 0x081b034140b68305 0x7f81e0c07fe1e3af 0x64ff03c180ffc3c7

def z234 : W := mkw 0x0002000400aa1800 0x8000040008015430 0x2800000001fe1c50 0x005000000003fc38

def z235 : W := mkw 0x225a5a00049c4000 0x7444b4b400093880 0x007e1e00001e0040 0x9000fc3c00003c00

def z236 : W := mkw 0x27dbda00049c4000 0x744fb7b400093880 0x17fffe00001e0047 0xf02ffffc00003c00

def z237 : W := mkw 0x3ffffb140fffd800 0xfc7ffff6281fffb0 0x7fffff3c0ffffc77 0xfafffffe781ffff8

def z238 : W := mkw 0x088b2a000fddc000 0x7c111654001fbb80 0x79ff1e000fffe065 0xd0f3fe3c001fffc0

def z239 : W := mkw 0x52760150049a0901 0x84a4ec02a0093412 0x5e7e01c00e1e1fde 0x8cbcfc03801c3c3f

def z240 : W := mkw 0xdfff7fffbfffffbb 0xb5bffeffff7fffff 0xffffffffffffffff 0xffffffffffffffff

def z241 : W := mkw 0x8089ae0bd245e4ae 0x2901135c17a48bc9 0x8001fe03f001e020 0x710003fc07e003c0

def z242 : W := mkw 0x00007601b6176d98 0x100000ec036c2edb 0xc801fe03fe1ffff8 0x719003fc07fc3fff

def z243 : W := mkw 0x00020200008e4828 0xa000040400011c90 0x00000000001e0040 0x0000000000003c00

def z244 : W := mkw 0x52767751b69f6d99 0x94a4eceea36d3edb 0xde7fffc3fe1ffffe 0xfdbcffff87fc3fff

def z245 : W := mkw 0x5f7601f40dba1b01 0x84beec03e81b7436 0x21fe003c01fe0041 0x8243fc007803fc00

def z246 : W := mkw 0x0081f60bf245e49e 0x180103ec17e48bc9 0x8001fe03f001e020 0x710003fc07e003c0

def z247 : W := mkw 0x0d8180ae49609206 0x081b03015c92c124 0xb781e1fff1e00007 0x6f6f03c3ffe3c000

def z248 : W := mkw 0xf0adddfb60000000 0x03e15bbbf6c00000 0x8001fffff0000000 0x7f0003ffffe00000

def z249 : W := mkw 0xd0ad0dfb60000000 0x03a15a1bf6c00000 0x91ff1ffff0000005 0xdf23fe3fffe00000

def z250 : W := mkw 0x0000200092012480 0x0000004001240249 0x8001e003f001e020 0x610003c007e003c0

def z251 : W := mkw 0x0d00a0a0db012684 0x081a014141b6024d 0xde01e1c3fe01ffbe 0x6dbc03c387fc03ff

def z252 : W := mkw 0x5d2401f409221b01 0x80ba4803e8124436 0x7f8001fc0fe01f9f 0x0eff0003f81fc03f

def z253 : W := mkw 0x2fdbfaaedffdf686 0x7c5fb7f55dbffbed 0xffffffffffffffff 0xffffffffffffffff

def z254 : W := mkw 0x2f50f0a05f110284 0x5c5ea1e140be2205 0x4600e0c07e00038a 0x248c01c180fc0007

def z255 : W := mkw 0xf2fd5d5b20000000 0x03e5fabab6400000 0x91ff1f3f80000005 0xdb23fe3e7f000000

def z256 : W := mkw 0x77fdd9f000000000 0x00effbb3e0000000 0x17fffffc00000007 0xfe2ffffff8000000

def z257 : W := mkw 0x00207701b2076c98 0x100040ee03640ed9 0x9861ff03f01ffc74 0xf930c3fe07e03ff8

def z258 : W := mkw 0x7d9f88b409e89201 0xecfb3f116813d124 0x219e003c01e00001 0x02433c007803c000

def z259 : W := mkw 0x90af2f1f92effcaa 0xa1215e5e3f25dff9 0xffffffffffffffff 0xffffffffffffffff

def z260 : W := mkw 0x0000a00052010084 0x0800014000a40201 0x0000e00070000000 0x200001c000e00000

def z261 : W := mkw 0x9d8f88be49e89226 0xa93b1f117c93d124 0x219e003c01e00001 0x02433c007803c000

def z262 : W := mkw 0x95ad8dbb40000000 0x012b5b1b76800000 0x97fffffff0000007 0xff2fffffffe00000

def z263 : W := mkw 0xbfffff1f8ffffc2a 0xfd7ffffe3f1ffff8 0xffffff3f8ffffc77 0xfbfffffe7f1ffff8

def z264 : W := mkw 0xfd9f88be49a81201 0x87fb3f117c935024 0x219e003c01e00001 0x02433c007803c000

def z265 : W := mkw 0x502401fed0223f87 0x80a04803fda0447f 0x800001fff0001f98 0x0f000003ffe0003f

def z266 : W := mkw 0x0260574124164918 0x1004c0ae82482c92 0x5e601fc00e1e1fde 0x9cbcc03f801c3c3f

def z267 : W := mkw 0x2d9ba8000bc98000 0x6c5b375000179300 0x7f9fe0000fe1e027 0x60ff3fc0001fc3c0

def z268 : W := mkw 0xffffddfb69c88000 0x6fffffbbf6d39100 0xb7fffffff1e00007 0xff6fffffffe3c000

def z269 : W := mkw 0x000000a050000284 0x0000000140a00005 0x000000c070000388 0x0400000180e00007

def z270 : W := mkw 0x5da5a1fedb63bf87 0x88bb4b43fdb6c77f 0xff81e1ffffe1ffbf 0x6fff03c3ffffc3ff

def z271 : W := mkw 0xf7ddd8fa60000000 0x03efbbb1f4c00000 0x079ee0fc70000003 0x260f3dc1f8e00000

def z272 : W := mkw 0x0f5200a40db81200 0x041ea401481b7024 0x7ffe01fc0ffe1fdf 0x8efffc03f81ffc3f

def z273 : W := mkw 0x5024015000020901 0x80a04802a0000412 0x0000000000000000 0x0000000000000000

def z274 : W := mkw 0x0240504024100110 0x100480a080482002 0x0000000000000000 0x0000000000000000

def z275 : W := mkw 0xd2ff0f5f84fefd2b 0xa5a5fe1ebf09fdfa 0xb9ff1f3f81fffc75 0xdb73fe3e7f03fff8

def z276 : W := mkw 0x2d10800009000000 0x4c5a210000120000 0x0000000000000000 0x0000000000000000

def z277 : W := mkw 0x902e0f1500ae5828 0xa1205c1e2a015cb0 0x39fe1f3c01fe1c55 0x9a73fc3e7803fc38

def z278 : W := mkw 0x6fdbfae00fddc301 0x7cdfb7f5c01fbb86 0x7ffffec00fffe3ef 0xf4fffffd801fffc7

def z279 : W := mkw 0x82e97f4bb657edba 0x3105d2fe976cafdb 0xde61ffc3fe1ffffe 0xfdbcc3ff87fc3fff

def z280 : W := mkw 0x9daf0fbf89eefe2a 0xa13b5e1f7f13ddfc 0xffff1fff8fffffff 0xdffffe3fff1fffff

def z281 : W := mkw 0x0800000409201200 0x0010000008124024 0x680000000fe01f98 0x00d00000001fc03f

def z282 : W := mkw 0x0081800a40408006 0x0801030014808100 0x0000000000000000 0x0000000000000000

def z283 : W := mkw 0x5f7673f40fbf5b01 0x94beece7e81f7eb6 0x7ffffffc0fffffff 0xfefffffff81fffff

def z284 : W := mkw 0xf7ddd8ba40000000 0x03efbbb174800000 0x17fffe3c00000007 0xf22ffffc78000000

def z285 : W := mkw 0x2d9b88ae49e89206 0x6c5b37115c93d124 0x219e003c01e00001 0x02433c007803c000

def z286 : W := mkw 0xf5bf8fbfc0eefc2a 0xa3eb7f1f7f81ddf8 0xb9ff1f3f81fffc75 0xdb73fe3e7f03fff8

def z287 : W := mkw 0xa0085c0120000000 0x034010b802400000 0x00001e0000000000 0x1000003c00000000

def z288 : W := mkw 0x5276015404ba1901 0x84a4ec02a8097432 0x39fe013c01fe1c55 0x8a73fc027803fc38

def z289 : W := mkw 0x02407040b6112590 0x100480e0816c224b 0xde01e1c3fe01ffbe 0x6dbc03c387fc03ff

def z290 : W := mkw 0xa089fe0b8245e42a 0x794113fc17048bc8 0x8001fe038001e020 0x710003fc070003c0

def z291 : W := mkw 0xd5a585fb60000000 0x03ab4b0bf6c00000 0x9781e1fff0000007 0x6f2f03c3ffe00000

def z292 : W := mkw 0x0750000000000000 0x000ea00000000000 0x17fe000000000007 0x802ffc0000000000

def z293 : W := mkw 0x00200741b0066d98 0x0000400e83600cdb 0x98611fc3f01ffffc 0xdd30c23f87e03fff

def z294 : W := mkw 0xf7fdfffb66154000 0x13effbfff6cc2a80 0xdffffffffe1fe067 0xffbffffffffc3fc0

def z295 : W := mkw 0x902e0f1580eefc2a 0xa1205c1e2b01ddf8 0x287e1e0001fffc70 0x9050fc3c0003fff8

def z296 : W := mkw 0xdf7605ff8dba3f2b 0x85beec0bff1b747e 0xfffe01ff8ffe1fdf 0x8ffffc03ff1ffc3f

def z297 : W := mkw 0x0081a00ad241a486 0x0801034015a48349 0xde01e1c3fe01ffbe 0x6dbc03c387fc03ff

def z298 : W := mkw 0x0000200016110190 0x10000040002c2203 0x400000000e000388 0x00800000001c0007

def z299 : W := mkw 0xbd9f881e09e89022 0xed7b3f103c13d120 0x219e003c01e00001 0x02433c007803c000

def z300 : W := mkw 0x0240720096156480 0x100480e4012c2ac9 0xde61ffc3fe1ffffe 0xfdbcc3ff87fc3fff

def z301 : W := mkw 0x2fdbfaa05fddc284 0x7c5fb7f540bfbb85 0x7ffffec07fffe3ef 0xf4fffffd80ffffc7

def z302 : W := mkw 0x00890a000044c000 0x2001121400008980 0x00011e000001e020 0x5000023c000003c0

def z303 : W := mkw 0x4f5070e03f110391 0x149ea0e1c07e2207 0x4600e0c07e00038a 0x248c01c180fc0007

def z304 : W := mkw 0x5f7601feddba3f87 0x84beec03fdbb747f 0xfffe01fffffe1fdf 0x8ffffc03fffffc3f

def z305 : W := mkw 0x92ef5f5fa0eefc2a 0xa125debebf41ddf8 0xbffffffff1fffc77 0xff7fffffffe3fff8

def z306 : W := mkw 0x0022070580eefc2a 0xa000440e0b01ddf8 0xb8611f0381fffc74 0xd970c23e0703fff8

def z307 : W := mkw 0x2089fa0ad245e486 0x784113f415a48bc9 0x8001fe03f001e020 0x710003fc07e003c0

def z308 : W := mkw 0xfffffffffbeffeae 0xabfffffffff7dffd 0xffffffffffffffff 0xffffffffffffffff

def z309 : W := mkw 0x8089080a00408022 0x2101121014008100 0x0000000000000000 0x0000000000000000

def z310 : W := mkw 0x0020270192076c88 0x0000404e03240ed9 0xde61ffc3fe1ffffe 0xfdbcc3ff87fc3fff

def z311 : W := mkw 0x5f7671f43fbb1b91 0x94beece3e87f7637 0x7ffee1fc7ffe1fdf 0xaefffdc3f8fffc3f

def z312 : W := mkw 0x0081a00002418000 0x0801034000048300 0x0001e0000001e020 0x600003c0000003c0

def z313 : W := mkw 0x2fdbfa0e8ffdf402 0x7c5fb7f41d1ffbe8 0xffffff3f8ffffc77 0xfbfffffe7f1ffff8

def z314 : W := mkw 0x0081a0aed261b686 0x080103415da4c36d 0x8001e1fff001ffb8 0x6f0003c3ffe003ff

def z315 : W := mkw 0xf2fddd5b60000000 0x03e5fbbab6c00000 0x807ffe03f0000000 0xf100fffc07e00000

def z316 : W := mkw 0x0000000480223c2a 0x8000000009004478 0x0000000000001c10 0x0000000000000038

def z317 : W := mkw 0x6f50f0e00f110301 0x5cdea1e1c01e2206 0x4600e0c00e00038a 0x248c01c1801c0007

def z318 : W := mkw 0x000002008044e42a 0x20000004010089c8 0x000000000001e020 0x00000000000003c0

def z319 : W := mkw 0x582601f40dba1b01 0x84b04c03e81b7436 0x680001fc0ffe1fd8 0x0ed00003f81ffc3f

def z320 : W := mkw 0x008b0a0480eefc2a 0xa00116140901ddf8 0x39ff1e0001fffc75 0xd073fe3c0003fff8

def z321 : W := mkw 0xa089de0be044e42a 0x234113bc17c089c8 0x8001fe03f001e020 0x710003fc07e003c0

def z322 : W := mkw 0x0d83a2aedbeffeae 0xa81b07455db7dffd 0xff81e1ffffffffff 0x6fff03c3ffffffff

def z323 : W := mkw 0x526401f404321b01 0x80a4c803e8086436 0x5e6001fc0e1e1fde 0x8ebcc003f81c3c3f

def z324 : W := mkw 0x0d8180ae49609206 0x081b03015c92c124 0x7f8001fc0fe01f9f 0x0eff0003f81fc03f

def z325 : W := mkw 0x2fdbfa009fdfed98 0x7c5fb7f4013fbfdb 0x7ffffe000fffffff 0xf0fffffc001fffff

def z326 : W := mkw 0xf7fdddfb60000000 0x03effbbbf6c00000 0x01fe1e3c00000001 0x9203fc3c78000000

def z327 : W := mkw 0x02607741b6176d98 0x1004c0ee836c2edb 0x8061fe03f01fe060 0xf100c3fc07e03fc0

def z328 : W := mkw 0x080200000d980000 0x04100400001b3000 0x680000000ffe0040 0x00d00000001ffc00

def z329 : W := mkw 0x526477f5b6377f99 0x90a4c8efeb6c6eff 0xde61fffffe1ffffe 0xffbcc3fffffc3fff

def z330 : W := mkw 0x0d81a0aedb61b686 0x081b03415db6c36d 0xa181e03ff1e1e021 0x634303c07fe3c3c0

def z331 : W := mkw 0xad89fcaffb61b686 0x0b5b13f95ff6c36d 0xff81ffffffe1ffbf 0x7fff03ffffffc3ff

def z332 : W := mkw 0x000020009241a486 0x0800004001248349 0x000000000001e020 0x00000000000003c0

def z333 : W := mkw 0x02eb7f41b6dfed98 0x3005d6fe836dbfdb 0xffffffc3ffffffff 0xfdffffff87ffffff

def z334 : W := mkw 0xdd9f08be09e89223 0xa5bb3e117c13d124 0x219e003c01e00001 0x02433c007803c000

def z335 : W := mkw 0xfffdddff69609206 0x0bfffbbbfed2c124 0xb7fffffff1e00007 0xff6fffffffe3c000

def z336 : W := mkw 0x0581a0aad2012480 0x000b034155a40249 0xdf81e1fffe01ffbf 0x6fbf03c3fffc03ff

def z337 : W := mkw 0x7ffffb500fdfc901 0xfcfffff6a01fbf92 0x7ffffe000fffe067 0xf0fffffc001fffc0

def z338 : W := mkw 0xbfffff110fdfc828 0xfd7ffffe221fbf90 0x7ffffe000fffe067 0xf0fffffc001fffc0

def z339 : W := mkw 0x0000020000044000 0x0000000400000880 0x18611e00001fe064 0xd030c23c00003fc0

def z340 : W := mkw 0x80a90f0b8046ec2a 0x2101521e17008dd8 0x98611f03801ffc74 0xd930c23e07003ff8

def z341 : W := mkw 0x0fd3a0aedff9b686 0x0c1fa7415dbff36d 0xffffe1ffffffffff 0xefffffc3ffffffff

def z342 : W := mkw 0xf59d88ba40000000 0x03eb3b1174800000 0x979fe1fff0000007 0x6f2f3fc3ffe00000

def z343 : W := mkw 0x0240720096176d98 0x100480e4012c2edb 0x5e61fe000e1ffffe 0xf0bcc3fc001c3fff

def z344 : W := mkw 0x4f5200e00d980301 0x049ea401c01b3006 0x7ffe00c00ffe03cf 0x84fffc01801ffc07

def z345 : W := mkw 0x02407240b6176d98 0x100480e4816c2edb 0x4e00e0c07e1ffffa 0x249c01c180fc3fff

def z346 : W := mkw 0x90af0f1f00eed82a 0xa1215e1e3e01ddb0 0x21fe1e3c01fe0041 0x9243fc3c7803fc00

def z347 : W := mkw 0x551400b000000000 0x00aa280160000000 0x019e003c00000001 0x02033c0078000000

def z348 : W := mkw 0x0002220496fffdba 0xb0000444092dfffb 0x680000000ffffff8 0x00d00000001fffff

def z349 : W := mkw 0xf77c5df120000000 0x03eef8bbe2400000 0x17fe1ffc00000007 0x9e2ffc3ff8000000

def z350 : W := mkw 0x5d9780be49e89207 0x8cbb2f017c93d124 0x219e003c01e00001 0x02433c007803c000

def z351 : W := mkw 0x080020049b61b686 0x081000400936c36d 0xfe01e1c3ffe1ffbe 0x6dfc03c387ffc3ff

def z352 : W := mkw 0x67d1d0ea60000000 0x02cfa3a1d4c00000 0x9781e1fff0000007 0x6f2f03c3ffe00000

def z353 : W := mkw 0xf7fdfdfbf2012480 0x03effbfbf7e40249 0xdffffffffe01ffbf 0xffbffffffffc03ff

def z354 : W := mkw 0x2250500004100000 0x5444a0a000082000 0x0000000000000000 0x0000000000000000

def z355 : W := mkw 0x90ad0d1f80223c2a 0x81215a1a3f004478 0x91ff1f3f80001c15 0xdb23fe3e7f000038

def z356 : W := mkw 0x00000401b0002498 0x0000000803600049 0x80000003f0000000 0x0100000007e00000

def z357 : W := mkw 0x8000040b8000242a 0x0100000817000048 0x8000000380000000 0x0100000007000000

def z358 : W := mkw 0x0d81a00adb41a486 0x081b034015b68349 0xff81e003ffe1e027 0x61ff03c007ffc3c0

def z359 : W := mkw 0x080222048ffffc2a 0xfc100444091ffff8 0x680000000ffffc70 0x00d00000001ffff8

def z360 : W := mkw 0x02cb7a0006ddc000 0x300596f4000dbb80 0x7ffffe000fffe067 0xf0fffffc001fffc0

def z361 : W := mkw 0xf7fffffff6fffdba 0xb3efffffffedfffb 0xffffffffffffffff 0xffffffffffffffff

def z362 : W := mkw 0x5d3601b409aa1a01 0x84ba6c0368135434 0x39fe013c01fe1c55 0x8a73fc027803fc38

def z363 : W := mkw 0x2f52f0000f990000 0x5c5ea5e0001f3200 0x7ffee0000ffe0047 0xa0fffdc0001ffc00

def z364 : W := mkw 0x0d0020a49b61b686 0x081a00414936c36d 0x7f8001fc0fe1ffbf 0x0eff0003f81fc3ff

def z365 : W := mkw 0x0083020e80eefc2a 0xa00106041d01ddf8 0xb981013f81fffc75 0x4b7302027f03fff8

def z366 : W := mkw 0x058180aec060b402 0x000b03015d80c168 0xbf81e1fff1e1fc37 0x6f7f03c3ffe3c3f8

def z367 : W := mkw 0x0000000090002480 0x0000000001200049 0x800001c3f0001f98 0x0d00000387e0003f

def z368 : W := mkw 0xfffdddff69201200 0x03fffbbbfed24024 0xffffffffffe01f9f 0xffffffffffffc03f

def z369 : W := mkw 0x0260214096132d80 0x0004c042812c265b 0xde61e1c3fe1ffffe 0xedbcc3c387fc3fff

def z370 : W := mkw 0xf7fdfffb6245c000 0x7beffbfff6c48b80 0x97fffffff001e027 0xff2fffffffe003c0

def z371 : W := mkw 0x98af2f1f8ffffc2a 0xfd315e5e3f1ffff8 0xf9ff1f3f8ffffc75 0xdbf3fe3e7f1ffff8

def z372 : W := mkw 0x0000000000000000 0x0000000000000000 0x0000000000000000 0x0000000000000000

def z373 : W := mkw 0x5f7657f52dbe5b19 0x94beecafea5b7cb6 0x7ffe1ffc0ffe1fdf 0x9efffc3ff81ffc3f

def z374 : W := mkw 0x2fdbd8000d980000 0x045fb7b0001b3000 0x7ffffe000ffe0047 0xf0fffffc001ffc00

def z375 : W := mkw 0x227a5f41249e4918 0x7444f4be82493c92 0x007e1e00001e0040 0x9000fc3c00003c00

def z376 : W := mkw 0xf7fdddffe0223c2a 0x83effbbbffc04478 0x97fffffff0001c17 0xff2fffffffe00038

def z377 : W := mkw 0x90af0d1f80eabc2a 0xa1215e1a3f01d578 0xa19e013f81e01c11 0x0b433c027f03c038

def z378 : W := mkw 0x2599880000000000 0x004b331000000000 0x019e000000000001 0x00033c0000000000

def z379 : W := mkw 0x0d0000a409201200 0x001a000148124024 0x2180003c01e00001 0x024300007803c000

def z380 : W := mkw 0x0260774126154000 0x1004c0ee824c2a80 0xde61ffc3fe1fe066 0xfdbcc3ff87fc3fc0

def z381 : W := mkw 0xd024055120000000 0x03a0480aa2400000 0x0000000000000000 0x0000000000000000

def z382 : W := mkw 0x7f7e5bf40dbe5b01 0xf4fefcb7e81b7cb6 0x7ffe1ffc0ffe1fdf 0x9efffc3ff81ffc3f

def z383 : W := mkw 0x0881a00edb61b686 0x081103401db6c36d 0xe801e003ffe1ffb8 0x61d003c007ffc3ff

def z384 : W := mkw 0x0000000ad0002486 0x0000000015a00049 0x80000003f0000000 0x0100000007e00000

def z385 : W := mkw 0x008100aed060b686 0x000102015da0c16d 0xb98101fff1e1ffbd 0x4f730203ffe3c3ff

def z386 : W := mkw 0x00207741b2076d98 0x100040ee83640edb 0x8001ffc3f001ffb8 0x7d0003ff87e003ff

def z387 : W := mkw 0xfffdddfb6d100301 0x07fffbbbf6da2006 0xd7fffffffe00038f 0xffaffffffffc0007

def z388 : W := mkw 0x080222049ffdf686 0x7c100444093ffbed 0x680000000ffffff8 0x00d00000001fffff

def z389 : W := mkw 0xf7ffdffb649c4000 0x77efffbff6c93880 0x97fffffff01e0047 0xff2fffffffe03c00

def z390 : W := mkw 0x90afaf1fd2effcae 0xa9215f5e3fa5dff9 0xb9ffff3ff1fffc75 0xfb73fffe7fe3fff8

def z391 : W := mkw 0x058180aed0203686 0x000b03015da0406d 0x9781e1fff0001f9f 0x6f2f03c3ffe0003f

def z392 : W := mkw 0x208bfa0002cdc000 0x784117f400059b80 0x39fffe0001ffe065 0xf073fffc0003ffc0

def z393 : W := mkw 0x5ff7a1f40ffb9b01 0x8cbfef43e81ff736 0x7fffe1fc0fffffff 0xeeffffc3f81fffff

def z394 : W := mkw 0x2f52f2000fddc000 0x7c5ea5e4001fbb80 0x6e00e0000fffe062 0x20dc01c0001fffc0

def z395 : W := mkw 0x1026031480eefc2a 0xa0204c062901ddf8 0x39fe013c01fffc75 0x8a73fc027803fff8

def z396 : W := mkw 0x5d1600b409a81201 0x84ba2c0168135024 0x7f9e01fc0fe01f9f 0x0eff3c03f81fc03f

def z397 : W := mkw 0x0d81a0aedb61b686 0x081b03415db6c36d 0x6980003c0fe1ffb9 0x02d30000781fc3ff

def z398 : W := mkw 0x6250504020000000 0x02c4a0a080400000 0x0000000000000000 0x0000000000000000

def z399 : W := mkw 0x9fff0f1f8dfefc2a 0xa53ffe1e3f1bfdf8 0xffff1f3f8ffffc77 0xdbfffe3e7f1ffff8

def z400 : W := mkw 0xe7d9dceb60000000 0x03cfb3b9d6c00000 0x8601fec3f0000002 0x750c03fd87e00000

def z401 : W := mkw 0x9dadadbfdb61b686 0x093b5b5b7fb6c36d 0xffffffffffe1ffbf 0xffffffffffffc3ff

def z402 : W := mkw 0x0020054120020918 0x0000400a82400412 0x0000000000000000 0x0000000000000000

def z403 : W := mkw 0x0000020080066c08 0x0000000401000cd8 0x08000000001ffc70 0x0010000000003ff8

def z404 : W := mkw 0x080220049ffbbf87 0x8c100440093ff77f 0x680000000ffffff8 0x00d00000001fffff

def z405 : W := mkw 0xf7fdddff60221b01 0x83effbbbfec04436 0x97fffffff0001f9f 0xff2fffffffe0003f

def z406 : W := mkw 0x6f50f0e06f110000 0x5edea1e1c0de2200 0x4600e0c07e000002 0x248c01c180fc0000

def z407 : W := mkw 0x0d81800009408000 0x081b030000128100 0x2180000001e00001 0x004300000003c000

def z408 : W := mkw 0xb2ff5f1f84fefc2a 0xf565febe3f09fdf8 0xb9ff1f3f81fffc75 0xdb73fe3e7f03fff8

def z409 : W := mkw 0x9daf8fbfc9eefe2e 0xa93b5f1f7f93ddfc 0xb9ff1f3f81fffc75 0xdb73fe3e7f03fff8

def z410 : W := mkw 0x0d00000009000000 0x001a000000120000 0x7f8000000fe00007 0x00ff0000001fc000

def z411 : W := mkw 0x0000000490203686 0x000000000920406d 0x0000000000001f98 0x000000000000003f

def z412 : W := mkw 0x1d2601b409aa1a00 0x803a4c0368135434 0x7ffe01fc0ffe1fdf 0x8efffc03f81ffc3f

def z413 : W := mkw 0xd02405ffe0223c2a 0x83a0480bffc04478 0x800001fff0001c10 0x0f000003ffe00038

def z414 : W := mkw 0x5d97a0bedbe9b687 0x8cbb2f417db7d36d 0xff9fe1ffffe1ffbf 0x6fff3fc3ffffc3ff

def z415 : W := mkw 0x57f581fa40000000 0x00afeb03f4800000 0x97ffe1fff0000007 0xef2fffc3ffe00000

def z416 : W := mkw 0x926e7f51b69f6db8 0xb124dcfea36d3edb 0xde7fffc3fe1ffffe 0xfdbcffff87fc3fff

def z417 : W := mkw 0x0260074184166d08 0x0004c00e83082cda 0xde611fc38e1ffffe 0xddbcc23f871c3fff

def z418 : W := mkw 0x5016001000880001 0x84a02c0020011000 0x001e000000000000 0x00003c0000000000

def z419 : W := mkw 0x1026071580ae7c08 0x80204c0e2b015cf8 0xb9ff1f3f81fffc75 0xdb73fe3e7f03fff8

def z420 : W := mkw 0xa7d9dc0b60000000 0x034fb3b816c00000 0x97fffe03f0000007 0xf12ffffc07e00000

def z421 : W := mkw 0x02605541b0022d98 0x0004c0aa8360045b 0x9661ffc3f0001f9e 0xfd2cc3ff87e0003f

def z422 : W := mkw 0xd7fd0dfb00000000 0x01affa1bf6000000 0x97ff1fff80000007 0xdf2ffe3fff000000

def z423 : W := mkw 0x0020014000020900 0x0000400280000412 0x000001c000001f98 0x0c0000038000003f

def z424 : W := mkw 0x2fdbd80009c88000 0x6c5fb7b000139100 0x37fffe0001e00007 0xf06ffffc0003c000

def z425 : W := mkw 0x008b080000c88000 0x2001161000019100 0x219e000001e00001 0x00433c000003c000

def z426 : W := mkw 0x00202541b2032d98 0x0000404a8364065b 0xde01e1c3fe01ffbe 0x6dbc03c387fc03ff

def z427 : W := mkw 0x0f727741bf9f6d98 0x141ee4ee837f3edb 0xffffffc3ffffffff 0xfdffffff87ffffff

def z428 : W := mkw 0x07e1f7ebf6176d98 0x100fc3efd7ec2edb 0xdfe1fffffe1fffff 0xffbfc3fffffc3fff

def z429 : W := mkw 0x02607741b6176d98 0x1004c0ee836c2edb 0x48601e000e1ffff8 0x9090c03c001c3fff

def z430 : W := mkw 0x808b0e0b80cce42a 0x2101161c170199c8 0xb9ff1e0381ffe065 0xd173fe3c0703ffc0

def z431 : W := mkw 0x2f70f741bf176d98 0x5c5ee1ee837e2edb 0xde61ffc3fe1ffffe 0xfdbcc3ff87fc3fff

def z432 : W := mkw 0x5ff7f7ffffffff9f 0x9cbfefefffffffff 0xffffffffffffffff 0xffffffffffffffff

def z433 : W := mkw 0x0000220092056498 0x1000004401240ac9 0x000000000001e020 0x00000000000003c0

def z434 : W := mkw 0x502601f400aa1b01 0x80a04c03e8015436 0x39fe01fc01fe1fdd 0x8e73fc03f803fc3f

def z435 : W := mkw 0x1f7601140dba1800 0x843eec02281b7430 0x7ffe013c0ffe1c57 0x8afffc02781ffc38

def z436 : W := mkw 0xdda5a5fffb61b686 0x0bbb4b4bfff6c36d 0xff81e1ffffe1ffbf 0x6fff03c3ffffc3ff

def z437 : W := mkw 0x0f5222000fddc000 0x7c1ea444001fbb80 0x7ffe00000fffe067 0x80fffc00001fffc0

def z438 : W := mkw 0x0d00a0a45b211284 0x081a014148b64225 0x7f80e1fc7fe01f9f 0x2eff01c3f8ffc03f

def z439 : W := mkw 0x2fdbfa009fdde480 0x7c5fb7f4013fbbc9 0xffffffc3ffffffff 0xfdffffff87ffffff

def z440 : W := mkw 0x0000000004120900 0x0000000000082412 0x480000000e1e1fd8 0x00900000001c3c3f

def z441 : W := mkw 0x0000540120000000 0x000000a802400000 0x8001fe03f0000000 0x710003fc07e00000

def z442 : W := mkw 0x0081000a8040a402 0x0001020015008148 0x800100038001e020 0x41000200070003c0

def z443 : W := mkw 0x80890e0f8064f42a 0x2101121c1f00c9e8 0xb9811f3f81e1fc35 0x5b73023e7f03c3f8

def z444 : W := mkw 0x2fdbfa040fffdb01 0xfc5fb7f4081fffb6 0x7ffffe000fffffff 0xf0fffffc001fffff

def z445 : W := mkw 0x7ffffbfedfffff87 0xfcfffff7fdbfffff 0xffffffffffffffff 0xffffffffffffffff

def z446 : W := mkw 0x080022049f77ff9e 0x18100044093eefff 0x680000000ffffff8 0x00d00000001fffff

def z447 : W := mkw 0xd26455fb60000000 0x03a4c8abf6c00000 0x9661fffff0000006 0xff2cc3ffffe00000

def z448 : W := mkw 0x0da1a7afdb67fe8e 0x081b434f5fb6cffd 0xffe1ffffffffffff 0xffffc3ffffffffff

def z449 : W := mkw 0x27d9fa0006154000 0x104fb3f4000c2a80 0x5ffffe000e1fe067 0xf0bffffc001c3fc0

def z450 : W := mkw 0xa089fe0bf2056498 0x134113fc17e40ac9 0x8001fe03f001e020 0x710003fc07e003c0

def z451 : W := mkw 0x0d8baa000bcdc000 0x281b175400179b80 0x7ffffe000fffe067 0xf0fffffc001fffc0

def z452 : W := mkw 0x0a607745bf77ff9e 0x1814c0ee8b7eefff 0xfe61ffc3fffffffe 0xfdfcc3ff87ffffff

def z453 : W := mkw 0xbdbf8f1f89eefc2a 0xed7b7f1e3f13ddf8 0xb9ff1f3f81fffc75 0xdb73fe3e7f03fff8

def z454 : W := mkw 0x080222049fbf7f99 0x94100444093f7eff 0x680000000ffffff8 0x00d00000001fffff

def z455 : W := mkw 0x2ffbfb400fdfc900 0x7c5ff7f6801fbf92 0x7fffffc00fffffff 0xfcffffff801fffff

def z456 : W := mkw 0x02605741b4166d98 0x1004c0ae83682cdb 0x80601fc3f01e1fd8 0x9d00c03f87e03c3f

def z457 : W := mkw 0x80080e0100044028 0x2100101c02000880 0x00001e0000000000 0x1000003c00000000

def z458 : W := mkw 0x080000000d100301 0x04100000001a2006 0x400000000e000388 0x00800000001c0007

def z459 : W := mkw 0x0020010000020800 0x0000400200000410 0x18600100001e1c54 0x8830c00200003c38

def z460 : W := mkw 0x2fdbfaaa4fddc000 0x7c5fb7f5549fbb80 0xffffffffffffe067 0xffffffffffffffc0

def z461 : W := mkw 0x080222040fffdb01 0xfc100444081fffb6 0x680000000ffffff8 0x00d00000001fffff

def z462 : W := mkw 0x2000f00002010000 0x584001e000040200 0x0000e00000000000 0x200001c000000000

def z463 : W := mkw 0x0d81a0aadb41a686 0x081b034155b6834d 0xc601e0c3fe01e3aa 0x658c03c187fc03c7

def z464 : W := mkw 0x0d0000aed9203686 0x001a00015db2406d 0xff8001ffffe01f9f 0x0fff0003ffffc03f

def z465 : W := mkw 0x00202741b6176d98 0x1000404e836c2edb 0xc80001c3fe1ffff8 0x0d90000387fc3fff

def z466 : W := mkw 0xb0afdf1fe0eefc2a 0xa3615fbe3fc1ddf8 0xb9ffff3ff1fffc75 0xfb73fffe7fe3fff8

def z467 : W := mkw 0x5f5600f40db81301 0x84beac01e81b7026 0x679e00fc0fe0038b 0x06cf3c01f81fc007

def z468 : W := mkw 0x6750f0e076110190 0x12cea1e1c0ec2203 0x4600e0c07e00038a 0x248c01c180fc0007

def z469 : W := mkw 0x12667755b6bf7d98 0x9024cceeab6d7efb 0xffffffffffffffff 0xffffffffffffffff

def z470 : W := mkw 0x0002000000880000 0x0000040000011000 0x39fe000001fe0045 0x8073fc000003fc00

def z471 : W := mkw 0xd26477fbf6176d98 0x13a4c8eff7ec2edb 0xde61fffffe1ffffe 0xffbcc3fffffc3fff

def z472 : W := mkw 0x2089d80000000000 0x004113b000000000 0x0001fe0000000000 0x700003fc00000000

def z473 : W := mkw 0x4f7001e00d120b01 0x049ee003c01a2416 0x5e6001c00e1e1fde 0x8cbcc003801c3c3f

def z474 : W := mkw 0x6770d5e160000000 0x02cee1abc2c00000 0x9661ffc3f0000006 0xfd2cc3ff87e00000

def z475 : W := mkw 0x00020000049a0901 0x8400040000093412 0x00000000001e0040 0x0000000000003c00

def z476 : W := mkw 0x0f40f0e07f110394 0x181e81e1c0fe2207 0x4600e0c07e00038a 0x248c01c180fc0007

def z477 : W := mkw 0x90af2f1f96fffdba 0xb1215e5e3f2dfffb 0xf9ff1f3f8ffffffd 0xdbf3fe3e7f1fffff

def z478 : W := mkw 0x2fd9f8aedb61b686 0x085fb3f15db6c36d 0xffffffffffe1ffbf 0xffffffffffffc3ff

def z479 : W := mkw 0xa2e9dd4b60000000 0x0345d3ba96c00000 0x9661ffc3f0000006 0xfd2cc3ff87e00000

def z480 : W := mkw 0x080020000b418000 0x0810004000168300 0x680000000fe1e020 0x00d00000001fc3c0

def z481 : W := mkw 0x4f7077e1bf176f99 0x149ee0efc37e2edf 0xde61ffc3fe1ffffe 0xfdbcc3ff87fc3fff

def z482 : W := mkw 0x900e081000880020 0xa1201c1020011000 0x001e000000000000 0x00003c0000000000

def z483 : W := mkw 0x050080a040000000 0x000a010140800000 0x0600e0c070000002 0x240c01c180e00000

def z484 : W := mkw 0x2fdbfa0adfdde486 0x7c5fb7f415bfbbc9 0xfffffe03ffffe067 0xf1fffffc07ffffc0

def z485 : W := mkw 0x2d89faaedb65f686 0x785b13f55db6cbed 0xff81ffffffe1ffbf 0x7fff03ffffffc3ff

def z486 : W := mkw 0x2fdb88000dd88000 0x6c5fb710001bb100 0x7ffe00000ffe0047 0x80fffc00001ffc00

def z487 : W := mkw 0xddbf0fbf89eefe2b 0xa5bb7e1f7f13ddfc 0xb9ff1f3f81fffc75 0xdb73fe3e7f03fff8

def z488 : W := mkw 0x0fe1f741bf57ed98 0x181fc3ee837eafdb 0xffe1ffc3ffffffff 0xfdffc3ff87ffffff

def z489 : W := mkw 0x1024011000000000 0x0020480220000000 0x11fe013c00000005 0x8a23fc0278000000

def z490 : W := mkw 0x0d0020a49b213680 0x001a00414936426d 0xff81e1ffffe1ffbf 0x6fff03c3ffffc3ff

def z491 : W := mkw 0xf7fdfdfbf241a486 0x0beffbfbf7e48349 0x97fffffff001e027 0xff2fffffffe003c0

def z492 : W := mkw 0x27d9fa000245c000 0x784fb3f400048b80 0x17fffe000001e027 0xf02ffffc000003c0

def z493 : W := mkw 0x10260110008a0800 0x80204c0220011410 0x007e0000001e0040 0x8000fc0000003c00

def z494 : W := mkw 0xa089fe0b6245c000 0x7b4113fc16c48b80 0x8001fe03f001e020 0x710003fc07e003c0

def z495 : W := mkw 0x6770f7e1f6176d98 0x12cee1efc3ec2edb 0xde61ffc3fe1ffffe 0xfdbcc3ff87fc3fff

def z496 : W := mkw 0x6fd1f0eefb61b686 0x0adfa3e1ddf6c36d 0xff81e1ffffe1ffbf 0x6fff03c3ffffc3ff

def z497 : W := mkw 0x2a5a7a000fddc000 0x7c54b4f4001fbb80 0x687e1e000fffe060 0x90d0fc3c001fffc0

def z498 : W := mkw 0x0fd3a0000fd98000 0x0c1fa740001fb300 0x7fffe0000fffe067 0xe0ffffc0001fffc0

def z499 : W := mkw 0x080020001b010284 0x0810004000360205 0x400000000e000388 0x00800000001c0007

def z500 : W := mkw 0x500400b400201201 0x80a0080168004024 0x0000003c00000000 0x0200000078000000

def z501 : W := mkw 0x908d081a00000000 0x01211a1034000000 0x019e003c00000001 0x02033c0078000000

def z502 : W := mkw 0x5f7601f409a81201 0x84beec03e8135024 0x37fe01fc01e00007 0x8e6ffc03f803c000

def z503 : W := mkw 0xffdffaba4fddc000 0x7fffbff5749fbb80 0x7ffffe3c0fffe067 0xf2fffffc781fffc0

def z504 : W := mkw 0x6f50f0e07b010284 0x0adea1e1c0f60205 0x4600e0c07e00038a 0x248c01c180fc0007

def z505 : W := mkw 0x9004001e00201022 0x812008003c004020 0x0000003c00000000 0x0200000078000000

def z506 : W := mkw 0xf27c5d5120000000 0x03e4f8baa2400000 0x967fffc3f0000006 0xfd2cffff87e00000

def z507 : W := mkw 0x502405f5b0223f99 0x80a0480beb60447f 0x800001fff0001f98 0x0f000003ffe0003f

def z508 : W := mkw 0x2fdbfa048ffffc2a 0xfc5fb7f4091ffff8 0x7ffffe000ffffc77 0xf0fffffc001ffff8

def z509 : W := mkw 0x0081000e00609002 0x000102001c00c120 0x2180003c01e00001 0x024300007803c000

def z510 : W := mkw 0xd02405fbf0022d98 0x03a0480bf7e0045b 0x800001fff0001f98 0x0f000003ffe0003f

def z511 : W := mkw 0x0252000004980000 0x0404a40000093000 0x007e0000001e0040 0x8000fc0000003c00

def z512 : W := mkw 0x7ffffbf00fddc000 0x7cfffff7e01fbb80 0x7ffffffc0fffe067 0xfefffffff81fffc0

def z513 : W := mkw 0x201a080000880000 0x6440341000011000 0x001e000000000000 0x00003c0000000000

def z514 : W := mkw 0x080222009fdfed98 0x7c100444013fbfdb 0x680000000ffffff8 0x00d00000001fffff

def z515 : W := mkw 0x7fff89f40dfa9b01 0xecffff13e81bf536 0x7ffe01fc0ffe1fdf 0x8efffc03f81ffc3f

def z516 : W := mkw 0x0d0000a009000200 0x001a000140120004 0x460000c00e00038a 0x048c0001801c0007

def z517 : W := mkw 0x902e0f11808e6c28 0xa1205c1e23011cd8 0x987f1f03801ffc74 0xd930fe3e07003ff8

def z518 : W := mkw 0x502401f000000000 0x00a04803e0000000 0x000001fc00000000 0x0e000003f8000000

def z519 : W := mkw 0x92ef5f5fa4fefd3a 0xb125debebf49fdfa 0xb9ff1f3f81fffc75 0xdb73fe3e7f03fff8

def z520 : W := mkw 0x0000720002054000 0x100000e400040a80 0x0001fe000001e020 0x700003fc000003c0

def z521 : W := mkw 0x2fdbfaa40ffdd200 0x7c5fb7f5481ffba4 0x7ffffffc0fffffff 0xfefffffff81fffff

def z522 : W := mkw 0x0000020004164918 0x1000000400082c92 0x00000000001e0040 0x0000000000003c00

def z523 : W := mkw 0xf7fdfffbf2056498 0x13effbfff7e40ac9 0x97fffffff001e027 0xff2fffffffe003c0

def z524 : W := mkw 0xf27c7f51b6176d98 0x13e4f8fea36c2edb 0xde7fffc3fe1ffffe 0xfdbcffff87fc3fff

def z525 : W := mkw 0x1024011400221800 0x8020480228004430 0x0000013c00001c10 0x0a00000278000038

def z526 : W := mkw 0x0d83a2aedffdf686 0x7c1b07455dbffbed 0xff81e1ffffffffff 0x6fff03c3ffffffff

def z527 : W := mkw 0x2fd9f8000f110000 0x5c5fb3f0001e2200 0x57fffe000e000007 0xf0affffc001c0000

def z528 : W := mkw 0x0000000080002400 0x0000000001000048 0x980101038001fc34 0x49300202070003f8

def z529 : W := mkw 0x5ff781fe4dba1b01 0x84bfef03fc9b7436 0xffffe1fffffe1fdf 0xefffffc3fffffc3f

def z530 : W := mkw 0x651080a040000000 0x02ca210140800000 0x0000000000000000 0x0000000000000000

def z531 : W := mkw 0x0260014004120900 0x0004c00280082412 0x00600000001e0040 0x8000c00000003c00

def z532 : W := mkw 0xfffffffffffdf686 0x7ffffffffffffbed 0xffffffffffffffff 0xffffffffffffffff

def z533 : W := mkw 0x577401f400221b01 0x80aee803e8004436 0x17fe01fc00001f9f 0x8e2ffc03f800003f

def z534 : W := mkw 0xdf7605ff6dba1b01 0x87beec0bfedb7436 0xfffe01fffffe1fdf 0x8ffffc03fffffc3f

def z535 : W := mkw 0x02e1774fb677fd9a 0x1005c2ee9f6ceffb 0xffe1ffffffffffff 0xffffc3ffffffffff

def z536 : W := mkw 0x577601f400aa1800 0x80aeec03e8015430 0x3ffe01fc01fe1c57 0x8e7ffc03f803fc38

def z537 : W := mkw 0xfffffffbffdfed98 0x7ffffffff7ffbfdb 0xffffffffffffffff 0xffffffffffffffff

def z538 : W := mkw 0x90ad0f1b80066c08 0x01215a1e37000cd8 0x99ff1f3f801ffc75 0xdb33fe3e7f003ff8

def z539 : W := mkw 0x0000220096176d98 0x10000044012c2edb 0xde01e1c3fe1ffffe 0x6dbc03c387fc3fff

def z540 : W := mkw 0x8d89aeafdb65f6ae 0x291b135d5fb6cbed 0xff81ffffffe1ffbf 0x7fff03ffffffc3ff

def z541 : W := mkw 0x0240500000000000 0x000480a000000000 0x1661fe0000000006 0xf02cc3fc00000000

def z542 : W := mkw 0x0240504020000000 0x000480a080400000 0x0600e0c070000002 0x240c01c180e00000

def z543 : W := mkw 0x2fdbfa049ffdf686 0x7c5fb7f4093ffbed 0x7ffffe000fffffff 0xf0fffffc001fffff

def z544 : W := mkw 0x27f9ff41b6176d98 0x104ff3fe836c2edb 0xdfffffc3fe1fffff 0xfdbfffff87fc3fff

def z545 : W := mkw 0x808b0e0f80eefc2a 0xa101161c1f01ddf8 0xa8011e0381fffc70 0x5150023c0703fff8

def z546 : W := mkw 0xbfffff1b0fddc000 0x7d7ffffe361fbb80 0xffffff3f8fffe067 0xfbfffffe7f1fffc0

def z547 : W := mkw 0xdfff09fe0dfa9b23 0xa5bffe13fc1bf536 0x7ffe01fc0ffe1fdf 0x8efffc03f81ffc3f

def z548 : W := mkw 0xffff89fe4dba1b01 0x87ffff13fc9b7436 0x7ffe01fc0ffe1fdf 0x8efffc03f81ffc3f

def z549 : W := mkw 0x0000000400221b01 0x8000000008004436 0x0000000000001f98 0x000000000000003f

def z550 : W := mkw 0x5f7601500d9a0901 0x84beec02a01b3412 0x7ffe00000ffe0047 0x80fffc00001ffc00

def z551 : W := mkw 0x4f5000e40d301301 0x049ea001c81a6026 0x7f8001fc0fe01f9f 0x0eff0003f81fc03f

def z552 : W := mkw 0x2fd9fa000f55c000 0x7c5fb3f4001eab80 0x4601fe000e01e022 0x708c03fc001c03c0

def z553 : W := mkw 0x92ef7f1f86fffc2a 0xb125defe3f0dfff8 0xffffff3f8ffffc77 0xfbfffffe7f1ffff8

def z554 : W := mkw 0xd00400ba40000000 0x03a0080174800000 0x0000003c00000000 0x0200000078000000

def z555 : W := mkw 0x0260770186176c08 0x1004c0ee030c2ed8 0xde61ff038e1ffc76 0xf9bcc3fe071c3ff8

def z556 : W := mkw 0x9d8fa8bedbe9b6a6 0xa93b1f517db7d36d 0xff9fe1ffffe1ffbf 0x6fff3fc3ffffc3ff

def z557 : W := mkw 0x0d81a0a40b619200 0x081b03414816c324 0x7f81e1fc0fe1ffbf 0x6eff03c3f81fc3ff

def z558 : W := mkw 0xfffdfdfb6f110000 0x5ffffbfbf6de2200 0xd7fffffffe000007 0xffaffffffffc0000

def z559 : W := mkw 0x0d81a0049b61b686 0x081b03400936c36d 0x7f81e0000fe1ffbf 0x60ff03c0001fc3ff

def z560 : W := mkw 0x0260234096176d98 0x1004c046812c2edb 0x5e6001c00e1ffffe 0x8cbcc003801c3fff

def z561 : W := mkw 0x2ffbffefffffff9e 0x7c5ff7ffdfffffff 0xffffffffffffffff 0xffffffffffffffff

def z562 : W := mkw 0xf5bd8dfb60000000 0x03eb7b1bf6c00000 0x819e01fff0000001 0x0f033c03ffe00000

def z563 : W := mkw 0x5ff701fe8dfabf03 0x84bfee03fd1bf57e 0xffff01ff8fffffff 0xcffffe03ff1fffff

def z564 : W := mkw 0x2ffbff412fdfc918 0x7c5ff7fe825fbf92 0x7ffffe000fffe067 0xf0fffffc001fffc0

def z565 : W := mkw 0x0d12000009880000 0x041a240000131000 0x219e000001e00001 0x00433c000003c000

def z566 : W := mkw 0x9024071f80267c2a 0x8120480e3f004cf8 0x98611f3f801ffc74 0xdb30c23e7f003ff8

def z567 : W := mkw 0x4fd1a0eedf71b787 0x0c9fa341ddbee36f 0xff81e1ffffe1ffbf 0x6fff03c3ffffc3ff

def z568 : W := mkw 0x0881200e9b61b686 0x081102401d36c36d 0xf981013f8fe1ffbd 0x4bf302027f1fc3ff

def z569 : W := mkw 0x4250004004100101 0x0484a00080082002 0x0000000000000000 0x0000000000000000

def z570 : W := mkw 0x90af0f1b008e4828 0xa1215e1e36011c90 0x91ff1f3f801e0045 0xdb23fe3e7f003c00

def z571 : W := mkw 0x0000200012010080 0x0000004000240201 0x4600e0c07e00038a 0x248c01c180fc0007

def z572 : W := mkw 0x0240520004144000 0x100480a400082880 0x00601e00001e0040 0x9000c03c00003c00

def z573 : W := mkw 0x225a7a00069d4000 0x7444b4f4000d3a80 0x5e7ffe000e1fe066 0xf0bcfffc001c3fc0

def z574 : W := mkw 0x2089880000408000 0x6841131000008100 0x0000000000000000 0x0000000000000000

def z575 : W := mkw 0xf5bd8dbb40000000 0x03eb7b1b76800000 0x91ff1f3f80000005 0xdb23fe3e7f000000

def z576 : W := mkw 0x02407601b6156498 0x100480ec036c2ac9 0xde61fe03fe1fe066 0xf1bcc3fc07fc3fc0

def z577 : W := mkw 0x0d8100ae8960b602 0x001b02015d12c16c 0xff8101ff8fe1ffbf 0x4fff0203ff1fc3ff

def z578 : W := mkw 0xf77cddf160000000 0x03eef9bbe2c00000 0x067efec070000002 0xb40cfdfd80e00000

def z579 : W := mkw 0x002005eff0223f9e 0x0000400bdfe0447f 0x800001fff0001f98 0x0f000003ffe0003f

def z580 : W := mkw 0xa089880a40000000 0x0341131014800000 0x0000000000000000 0x0000000000000000

def z581 : W := mkw 0x2fdbf8000fd98000 0x7c5fb7f0001fb300 0x679ee0000fe00003 0x20cf3dc0001fc000

def z582 : W := mkw 0x4f50a0e05f110385 0x0c9ea141c0be2207 0x4600e0c07e00038a 0x248c01c180fc0007

def z583 : W := mkw 0x98af0f1f8dfeff2b 0xa5315e1e3f1bfdfe 0xf9ff1f3f8ffffffd 0xdbf3fe3e7f1fffff

def z584 : W := mkw 0xffffddff69a81201 0x87ffffbbfed35024 0xb7fffffff1e00007 0xff6fffffffe3c000

def z585 : W := mkw 0x0000000400201000 0x0000000008004020 0x3980013c01e01c15 0x0a7300027803c038

def z586 : W := mkw 0xfd9f88ba49c88000 0x6ffb3f1174939100 0x219e003c01e00001 0x02433c007803c000

def z587 : W := mkw 0x0260754136110190 0x1004c0ea826c2203 0xd661ffc3fe00038e 0xfdacc3ff87fc0007

def z588 : W := mkw 0x9dafaf1f8beffc2a 0xa93b5f5e3f17dff8 0xffffff3f8ffffc77 0xfbfffffe7f1ffff8

def z589 : W := mkw 0x9026071f80eefc2a 0xa1204c0e3f01ddf8 0xa800013f81fffc70 0x0b5000027f03fff8

def z590 : W := mkw 0x527601f404ba1b01 0x84a4ec03e8097436 0x007e01fc001e1fd8 0x8e00fc03f8003c3f

def z591 : W := mkw 0x0da1a5effb63bf9e 0x081b434bdff6c77f 0xff81e1ffffe1ffbf 0x6fff03c3ffffc3ff

def z592 : W := mkw 0xb0afff1f82effc2a 0xf9615ffe3f05dff8 0xb9ffff3f81fffc75 0xfb73fffe7f03fff8

def z593 : W := mkw 0x0581a0aad241a486 0x080b034155a48349 0x9781e1fff001e027 0x6f2f03c3ffe003c0

def z594 : W := mkw 0x02605741a4166d18 0x1004c0ae83482cda 0x98611f03801ffc74 0xd930c23e07003ff8

def z595 : W := mkw 0x9264775fb6377dba 0x9124c8eebf6c6efb 0xde61fffffe1ffffe 0xffbcc3fffffc3fff

def z596 : W := mkw 0x0d0080a049000204 0x081a010140920004 0x0000000000000000 0x0000000000000000

def z597 : W := mkw 0x0f6001e40d321b00 0x001ec003c81a6436 0x7fe001fc0ffe1fdf 0x8effc003f81ffc3f

def z598 : W := mkw 0x90ad0d1f8060b402 0x01215a1a3f00c168 0xb9ff1f3f81e1fc35 0xdb73fe3e7f03c3f8

def z599 : W := mkw 0xffffff512fddc000 0x7ffffffea25fbb80 0x7ffffe000fffe067 0xf0fffffc001fffc0

def z600 : W := mkw 0x2fd1f0aedf71b686 0x5c5fa3e15dbee36d 0xff81e1ffffe1ffbf 0x6fff03c3ffffc3ff

def z601 : W := mkw 0x0000000090022d98 0x000000000120045b 0x0000000000001f98 0x000000000000003f

def z602 : W := mkw 0x92ed7f5bb6176d98 0x1125dafeb76c2edb 0xdffffffffe1fffff 0xffbffffffffc3fff

def z603 : W := mkw 0xf01c081000000000 0x03e0381020000000 0x001e000000000000 0x00003c0000000000

def z604 : W := mkw 0xd0af0fffe0eefc2a 0xa3a15e1fffc1ddf8 0xb9ff1ffff1fffc75 0xdf73fe3fffe3fff8

def z605 : W := mkw 0x0000004030000190 0x0000000080600003 0x000000c070000388 0x0400000180e00007

def z606 : W := mkw 0x000a0a00008c4000 0x2000141400011880 0x007e1e00001e0040 0x9000fc3c00003c00

def z607 : W := mkw 0x22dbfa0006ddc000 0x7c45b7f4000dbb80 0x007ffe00001fe060 0xf000fffc00003fc0

def z608 : W := mkw 0x902c0d1100000000 0x0120581a22000000 0x007e1e0000000000 0x9000fc3c00000000

def z609 : W := mkw 0xf2ff5f5fa0eefc2a 0xa3e5febebf41ddf8 0xb9ff1f3f81fffc75 0xdb73fe3e7f03fff8

def z610 : W := mkw 0x0fe1f5effb61b686 0x081fc3ebdff6c36d 0xffe1ffffffe1ffbf 0xffffc3ffffffc3ff

def z611 : W := mkw 0x4f5200e40dba1b01 0x849ea401c81b7436 0x6e0000c00ffe1fda 0x04dc0001801ffc3f

def z612 : W := mkw 0x0000560120044018 0x100000ac02400880 0x00001e0000000000 0x1000003c00000000

def z613 : W := mkw 0x0d8180aed960b686 0x081b03015db2c16d 0xa18001fff1e01f99 0x0f430003ffe3c03f

def z614 : W := mkw 0x0d00a0000b010000 0x081a014000160200 0x4600e0000e000002 0x208c01c0001c0000

def z615 : W := mkw 0xfffdfdfb7b010284 0x0bfffbfbf6f60205 0xd7fffffffe00038f 0xffaffffffffc0007

def z616 : W := mkw 0x95af8fbfc0eefc2a 0xa12b5f1f7f81ddf8 0xbffffffff1fffc77 0xff7fffffffe3fff8

def z617 : W := mkw 0x2d9bfa000bcdc000 0x7c5b37f400179b80 0x219ffe0001e1e021 0x70433ffc0003c3c0

def z618 : W := mkw 0x0f60f7e1ff176f9c 0x181ec1efc3fe2edf 0xde61ffc3fe1ffffe 0xfdbcc3ff87fc3fff

def z619 : W := mkw 0x0020270196176d98 0x1000404e032c2edb 0xd8611f038e1ffffc 0xd9b0c23e071c3fff

def z620 : W := mkw 0x0002000400e89022 0xa00004000801d120 0x2000000001e00000 0x004000000003c000

def z621 : W := mkw 0xfd9da8bedb61b686 0x0bfb3b517db6c36d 0xff9fe1ffffe1ffbf 0x6fff3fc3ffffc3ff

def z622 : W := mkw 0xb7ffdf1f80eefc2a 0xa16fffbe3f01ddf8 0xbfffff3f81fffc77 0xfb7ffffe7f03fff8

def z623 : W := mkw 0x0260554120000000 0x0004c0aa82400000 0x00601e0000000000 0x9000c03c00000000

def z624 : W := mkw 0x2fd9f8000b418000 0x085fb3f000168300 0x7ffffe000fe1e027 0xf0fffffc001fc3c0

def z625 : W := mkw 0x22c9fa000655c000 0x784593f4000cab80 0x5e61fe000e1fe066 0xf0bcc3fc001c3fc0

def z626 : W := mkw 0x5f7621f49fbb3f81 0x84beec43e93f767f 0xffffe1ffffffffff 0xefffffc3ffffffff

def z627 : W := mkw 0x908f081e80e8b422 0xa1211e103d01d168 0xb99f013f81e1fc35 0x4b733e027f03c3f8

def z628 : W := mkw 0x0d81a0ae5b619286 0x081b03415cb6c325 0x6780e0fc7fe0038b 0x26cf01c1f8ffc007

def z629 : W := mkw 0x00007601b2056498 0x100000ec03640ac9 0xde01ffc3fe01ffbe 0x7dbc03ff87fc03ff

def z630 : W := mkw 0x2d89fa000b45c000 0x785b13f400168b80 0x7f81fe000fe1e027 0x70ff03fc001fc3c0

def z631 : W := mkw 0x0d8180ae49201200 0x001b03015c924024 0xff81e1ffffe01f9f 0x6fff03c3ffffc03f

def z632 : W := mkw 0x0260774136174998 0x1004c0ee826c2e93 0x4660fec07e1e03ca 0xb48cc1fd80fc3c07

def z633 : W := mkw 0xf7fddffb64164918 0x13effbbff6c82c92 0x97fffffff01e0047 0xff2fffffffe03c00

def z634 : W := mkw 0x4d1000a009000201 0x049a200140120004 0x0000000000000000 0x0000000000000000

def z635 : W := mkw 0x0a4272000fddc000 0x7c1484e4001fbb80 0x7e61fe000fffe066 0xf0fcc3fc001fffc0

def z636 : W := mkw 0x0a6201440dba1b01 0x8414c402881b7436 0x7e6001c00ffe1fde 0x8cfcc003801ffc3f

def z637 : W := mkw 0x02607541b2012480 0x0004c0ea83640249 0xde61ffc3fe01ffbe 0xfdbcc3ff87fc03ff

def z638 : W := mkw 0x0002020000ccc000 0x2000040400019980 0x2800000001ffe060 0x005000000003ffc0

def z639 : W := mkw 0x050000a000000000 0x000a000140000000 0x178001fc00000007 0x0e2f0003f8000000

def z640 : W := mkw 0x02600541b4122d98 0x0004c00a8368245b 0xde6001c3fe1e1fde 0x8dbcc00387fc3c3f

def z641 : W := mkw 0x0f6077e5bf377f98 0x101ec0efcb7e6eff 0xffe1ffffffffffff 0xffffc3ffffffffff

def z642 : W := mkw 0x90ad0f1b8044e42a 0x21215a1e370089c8 0x91ff1f3f8001e025 0xdb23fe3e7f0003c0

def z643 : W := mkw 0x5a7601540dba1b01 0x84b4ec02a81b7436 0x687e00000ffe1fd8 0x80d0fc00001ffc3f

def z644 : W := mkw 0x577601f0049a0901 0x84aeec03e0093412 0x17fe01fc001e0047 0x8e2ffc03f8003c00

def z645 : W := mkw 0x000000aa40000000 0x0000000154800000 0x800001fff0000000 0x0f000003ffe00000

def z646 : W := mkw 0x5f7621f49ffbbf87 0x8cbeec43e93ff77f 0x7ffe01fc0fffffff 0x8efffc03f81fffff

def z647 : W := mkw 0x0d0200a40dba1b01 0x841a0401481b7436 0x7f8001fc0ffe1fdf 0x0eff0003f81ffc3f

def z648 : W := mkw 0xa2e9ff4bf6176d98 0x1345d3fe97ec2edb 0xde61ffc3fe1ffffe 0xfdbcc3ff87fc3fff

def z649 : W := mkw 0x5f7401f409201200 0x00bee803e8124024 0x7ffe01fc0fe01f9f 0x8efffc03f81fc03f

def z650 : W := mkw 0xffffddfb6d980000 0x07ffffbbf6db3000 0xfffffffffffe0047 0xfffffffffffffc00

def z651 : W := mkw 0x0000000000000000 0x0000000000000000 0x5e0001c00e001f9e 0x0cbc0003801c003f

def z652 : W := mkw 0x0d8180aec960b606 0x081b03015d92c16c 0xb981013f81e1fc35 0x4b7302027f03c3f8

def z653 : W := mkw 0xafdbfe0b8fdde42a 0x7d5fb7fc171fbbc8 0xfffffe038fffe067 0xf1fffffc071fffc0

def z654 : W := mkw 0xb27e5f11049e4828 0xf564fcbe22093c90 0x007e1e00001e0040 0x9000fc3c00003c00

def z655 : W := mkw 0x5f7623f40fffdb01 0xfcbeec47e81fffb6 0x7ffe01fc0fffffff 0x8efffc03f81fffff

def z656 : W := mkw 0xdfff0dff0dba1b01 0x85bffe1bfe1b7436 0xffff1fff8ffe1fdf 0xdffffe3fff1ffc3f

def z657 : W := mkw 0x0fe1a1eedf73bf86 0x081fc343ddbee77f 0xffe1e1ffffffffff 0xefffc3c3ffffffff

def z658 : W := mkw 0x0d83a2000fddc000 0x7c1b0744001fbb80 0x7f81e0000fffe067 0x60ff03c0001fffc0

def z659 : W := mkw 0xf7ffddff60aa1800 0x83efffbbfec15430 0xbffffffff1fe1c57 0xff7fffffffe3fc38

def z660 : W := mkw 0x2ffbff412fddc000 0x7c5ff7fe825fbb80 0xffffffc3ffffe067 0xfdffffff87ffffc0

def z661 : W := mkw 0x5274015000000000 0x00a4e802a0000000 0x007e000000000000 0x8000fc0000000000

def z662 : W := mkw 0xdf7e0ff50dbe5b29 0xa5befc1fea1b7cb6 0x7ffe1ffc0ffe1fdf 0x9efffc3ff81ffc3f

def z663 : W := mkw 0x0a627741bfdfed98 0x7c14c4ee837fbfdb 0xfe61ffc3fffffffe 0xfdfcc3ff87ffffff

def z664 : W := mkw 0x000000a400201200 0x0000000148004024 0x000001fc00001f98 0x0e000003f800003f

def z665 : W := mkw 0x0d81a0ae4b619206 0x081b03415c96c324 0x7f81e03c0fe1e027 0x62ff03c0781fc3c0

def z666 : W := mkw 0x0d81a00e8b61b402 0x081b03401d16c368 0xff81e13f8fe1fc37 0x6bff03c27f1fc3f8

def z667 : W := mkw 0x080020aedb61b686 0x081000415db6c36d 0xe80001ffffe1ffb8 0x0fd00003ffffc3ff

def z668 : W := mkw 0x0a627745bfbf7f99 0x9414c4ee8b7f7eff 0xfe61ffc3fffffffe 0xfdfcc3ff87ffffff

def z669 : W := mkw 0x07e1d5eb60000000 0x000fc3abd6c00000 0x97e1fffff0000007 0xff2fc3ffffe00000

def z670 : W := mkw 0x058180aa40000000 0x000b030154800000 0x0180003c00000001 0x0203000078000000

def z671 : W := mkw 0x2d9baa000fddc000 0x7c5b3754001fbb80 0x699e00000fffe061 0x00d33c00001fffc0

def z672 : W := mkw 0x90af0d1f00aa1800 0x81215e1a3e015430 0xb9ff1f3f81fe1c55 0xdb73fe3e7f03fc38

def z673 : W := mkw 0x5d3601f409aa1b01 0x84ba6c03e8135436 0x219e01fc01e01f99 0x0e433c03f803c03f

def z674 : W := mkw 0x5f7623f49fbf7f99 0x94beec47e93f7eff 0x7ffe01fc0fffffff 0x8efffc03f81fffff

def z675 : W := mkw 0xf7ffddfb649a0901 0x87efffbbf6c93412 0x97fffffff01e0047 0xff2fffffffe03c00

def z676 : W := mkw 0x2000d00060000000 0x024001a000c00000 0x0000e00070000000 0x200001c000e00000

def z677 : W := mkw 0x000000ae40201206 0x000000015c804024 0x0000003c00000000 0x0200000078000000

def z678 : W := mkw 0xd27e0f51049e4929 0xa5a4fc1ea2093c92 0x007e1e00001e0040 0x9000fc3c00003c00

def z679 : W := mkw 0xafdbfe0b6fddc000 0x7f5fb7fc16dfbb80 0xfffffe03ffffe067 0xf1fffffc07ffffc0

def z680 : W := mkw 0xf7fdddfff0203686 0x03effbbbffe0406d 0x97fffffff0001f9f 0xff2fffffffe0003f

def z681 : W := mkw 0x98af2f1f9beffeae 0xa9315e5e3f37dffd 0xf9ff1f3f8ffffffd 0xdbf3fe3e7f1fffff

def z682 : W := mkw 0x080202048dfeff2b 0xa4100404091bfdfe 0x680000000ffffff8 0x00d00000001fffff

def z683 : W := mkw 0x0800000409609206 0x081000000812c124 0x2000000001e00000 0x004000000003c000

def z684 : W := mkw 0x5f7607f58dbe7f09 0x84beec0feb1b7cfe 0xffff1fff8fffffff 0xdffffe3fff1fffff

def z685 : W := mkw 0x0d81a0009b41a480 0x081b034001368349 0xff81e1c3ffe1ffbf 0x6dff03c387ffc3ff

def z686 : W := mkw 0xf7fdddfbf0022d98 0x03effbbbf7e0045b 0x97fffffff0001f9f 0xff2fffffffe0003f

def z687 : W := mkw 0x92ef0f5f84fefd2a 0xa125de1ebf09fdfa 0xffff1fff8fffffff 0xdffffe3fff1fffff

def z688 : W := mkw 0x0fc1f2aedf75f686 0x181f83e55dbeebed 0xffe1ffffffffffff 0xffffc3ffffffffff

def z689 : W := mkw 0x400000e000000301 0x00800001c0000006 0x000000c000000388 0x0400000180000007

def z690 : W := mkw 0x0f5200040dba1b01 0x841ea400081b7436 0x7ffe00000ffe1fdf 0x80fffc00001ffc3f

def z691 : W := mkw 0x02407641b6156598 0x100480ec836c2acb 0xc601fec3fe01e3aa 0x758c03fd87fc03c7

def z692 : W := mkw 0x0000200002010000 0x0000004000040200 0x5e01e0000e01e026 0x60bc03c0001c03c0

def z693 : W := mkw 0x90af7f1fb2effcba 0xb1215efe3f65dff9 0xb9ffff3ff1fffc75 0xfb73fffe7fe3fff8

def z694 : W := mkw 0xf27c5dfb60000000 0x03e4f8bbf6c00000 0x807e1ffff0000000 0x9f00fc3fffe00000

def z695 : W := mkw 0xbfffffbfdffffeae 0xfd7fffff7fbffffd 0xffffffffffffffff 0xffffffffffffffff

def z696 : W := mkw 0x00020200049c4000 0x7400040400093880 0x00000000001e0040 0x0000000000003c00

def z697 : W := mkw 0x8000040b60000000 0x0300000816c00000 0x80000003f0000000 0x0100000007e00000

def z698 : W := mkw 0x400000e060000000 0x02800001c0c00000 0x000000c070000000 0x0400000180e00000

def z699 : W := mkw 0x5ff781fe4dfa9b07 0x8cbfef03fc9bf536 0x7ffe01fc0ffe1fdf 0x8efffc03f81ffc3f

def z700 : W := mkw 0x000020aed2213686 0x000000415da4426d 0xde01e1fffe01ffbe 0x6fbc03c3fffc03ff

def z701 : W := mkw 0x0081000a00000000 0x0001020014000000 0x9181013f80000005 0x4b2302027f000000

def z702 : W := mkw 0x2fdbfe01bfdde498 0x7c5fb7fc037fbbc9 0xfffffe03ffffe067 0xf1fffffc07ffffc0

def z703 : W := mkw 0x026077eff6377f9e 0x1004c0efdfec6eff 0xde61fffffe1ffffe 0xffbcc3fffffc3fff

def z704 : W := mkw 0xf7fdddffe060b402 0x03effbbbffc0c168 0xbffffffff1e1fc37 0xff7fffffffe3c3f8

def z705 : W := mkw 0x2fdbfaae4ffdd206 0x7c5fb7f55c9ffba4 0x7ffffe3c0fffe067 0xf2fffffc781fffc0

def z706 : W := mkw 0x02607741b2056498 0x1004c0ee83640ac9 0x9661ffc3f001e026 0xfd2cc3ff87e003c0

def z707 : W := mkw 0x90af0f1f80eefc2a 0xa1215e1e3f01ddf8 0xffff1fff8fffffff 0xdffffe3fff1fffff

def z708 : W := mkw 0x1a6601540dba1b01 0x8434cc02a81b7436 0x7ffe01fc0ffe1fdf 0x8efffc03f81ffc3f

def z709 : W := mkw 0x2fdbfa402fddc000 0x7c5fb7f4805fbb80 0x7ffffec07fffe067 0xf4fffffd80ffffc0

def z710 : W := mkw 0x180600140dba1b01 0x84300c00281b7436 0x699e003c0ffe1fd9 0x02d33c00781ffc3f

def z711 : W := mkw 0x225a5aaed4bc7686 0x7444b4b55da978ed 0x807e1ffff01e1fd8 0x9f00fc3fffe03c3f

def z712 : W := mkw 0xd024055f80223d2b 0x81a0480abf00447a 0x8000013f80001c10 0x0b0000027f000038

def z713 : W := mkw 0x108f0a1400ecd000 0xa0211e142801d9a0 0x39ff1e3c01ffe065 0xd273fe3c7803ffc0

def z714 : W := mkw 0xd02405fff0223f87 0x83a0480bffe0447f 0x800001fff0001f98 0x0f000003ffe0003f

def z715 : W := mkw 0x0d81a0ae4b619200 0x081b03415c96c324 0xff81e1ffffe1ffbf 0x6fff03c3ffffc3ff

def z716 : W := mkw 0x2dbb8d41b9caad98 0x6c5b771a8373955b 0xa19e01c3f1e01f99 0x0d433c0387e3c03f

def z717 : W := mkw 0xd02405ff80223c2a 0x81a0480bff004478 0x800001ff80001c10 0x0f000003ff000038

def z718 : W := mkw 0x088b0a000ddcc000 0x24111614001bb980 0x79ff1e000fffe065 0xd0f3fe3c001fffc0

def z719 : W := mkw 0x208bda0000ccc000 0x204117b400019980 0x39fffe0001ffe065 0xf073fffc0003ffc0

def z720 : W := mkw 0x5f5600b40db81201 0x84beac01681b7024 0x7ffe01fc0ffe1fdf 0x8efffc03f81ffc3f

def z721 : W := mkw 0x5f7601f00d9a0900 0x04beec03e01b3412 0x7ffe01fc0ffe1fdf 0x8efffc03f81ffc3f

def z722 : W := mkw 0x77fdddf120000000 0x00effbbbe2400000 0x97fffffff0000007 0xff2fffffffe00000

def z723 : W := mkw 0x27dbfa0006ddc000 0x304fb7f4000dbb80 0x7ffffe000fffe067 0xf0fffffc001fffc0

def z724 : W := mkw 0xd02405fff0223eae 0x83a0480bffe0447d 0x800001fff0001f98 0x0f000003ffe0003f

def z725 : W := mkw 0x70adfbf40267db01 0xf8e15bf7e804cfb6 0x0001fffc0001ffb8 0x7e0003fff80003ff

def z726 : W := mkw 0x1026071580eefc2a 0xa0204c0e2b01ddf8 0xb9ff1f3f81fffc75 0xdb73fe3e7f03fff8

def z727 : W := mkw 0x0d00a0a4db213684 0x081a014149b6426d 0xff81e1ffffe1ffbf 0x6fff03c3ffffc3ff

def z728 : W := mkw 0x0f5272000fddc000 0x7c1ea4e4001fbb80 0x7ffffe000fffe067 0xf0fffffc001fffc0

def z729 : W := mkw 0xdf7605f50dba1b29 0x85beec0bea1b7436 0x7ffe01fc0ffe1fdf 0x8efffc03f81ffc3f

def z730 : W := mkw 0x5f7601f40db81200 0x04beec03e81b7024 0x7ffe01fc0ffe1fdf 0x8efffc03f81ffc3f

def z731 : W := mkw 0x90af0f1500eed828 0xa1215e1e2a01ddb0 0x39ff1f3c01fffc75 0xda73fe3e7803fff8

def z732 : W := mkw 0x058988aa40000000 0x000b131154800000 0x97fffffff0000007 0xff2fffffffe00000

def z733 : W := mkw 0x0000200492213480 0x0000004009244269 0xff81e1ffffe1ffbf 0x6fff03c3ffffc3ff

def z734 : W := mkw 0xf2fddd5b60000000 0x03e5fbbab6c00000 0x91ffff3ff0000005 0xfb23fffe7fe00000

def z735 : W := mkw 0xa089fe0bf245e4ae 0x2b4113fc17e48bc9 0x8001fe03f001e020 0x710003fc07e003c0

def z736 : W := mkw 0x07db0a0000ccc000 0x200fb61400019980 0x3fff1e0001ffe067 0xd07ffe3c0003ffc0

def z737 : W := mkw 0x6fdbfaa04fddc000 0x7edfb7f5409fbb80 0x7ffffe000fffe067 0xf0fffffc001fffc0

def z738 : W := mkw 0x2f50f0a00f110200 0x5c5ea1e1401e2204 0x4600e0c00e00038a 0x248c01c1801c0007

def z739 : W := mkw 0x12665751249e4918 0x9024ccaea2493c92 0x007e1e00001e0040 0x9000fc3c00003c00

def z740 : W := mkw 0x4fdb0ae00ddcc301 0x249fb615c01bb986 0x7fff1ec00fffe3ef 0xd4fffe3d801fffc7

def z741 : W := mkw 0xf7fdddfb60020800 0x03effbbbf6c00410 0x9ffffffff01e1c57 0xff3fffffffe03c38

def z742 : W := mkw 0x8d89a8aedb61b6a6 0x291b13515db6c36d 0xff81e1ffffe1ffbf 0x6fff03c3ffffc3ff

def z743 : W := mkw 0x008b2a0006ddc000 0x30011654000dbb80 0x79ff1e000fffe065 0xd0f3fe3c001fffc0

def z744 : W := mkw 0xb5adddbb60000000 0x036b5bbb76c00000 0x97fffffff0000007 0xff2fffffffe00000

def z745 : W := mkw 0x0d00a0aedb61b686 0x081a01415db6c36d 0xee00e1ffffe1ffba 0x2fdc01c3ffffc3ff

def z746 : W := mkw 0xf7ddd8ba40000000 0x03efbbb174800000 0x97fffffff0000007 0xff2fffffffe00000

def z747 : W := mkw 0x5d1676b5bbad7699 0x94ba2ced6b775aed 0xa19ffe3ff1e1e021 0x73433ffc7fe3c3c0

def z748 : W := mkw 0x902405bfc0223c2a 0x8120480b7f804478 0x800001fff0001c10 0x0f000003ffe00038

def z749 : W := mkw 0x0089aa0ad245e486 0x2801135415a48bc9 0x8001fe03f001e020 0x710003fc07e003c0

def z750 : W := mkw 0xf7fdddfb60020918 0x03effbbbf6c00412 0x97fffffff0000007 0xff2fffffffe00000

def z751 : W := mkw 0x6f50f0e05f110385 0x5cdea1e1c0be2207 0x4600e0c07e00038a 0x248c01c180fc0007

def z752 : W := mkw 0xd82627fb6fddc000 0x7fb04c4ff6dfbb80 0xe80001ffffffe060 0x0fd00003ffffffc0

def z753 : W := mkw 0x2f50f0e07f110394 0x5c5ea1e1c0fe2207 0x4600e0c07e00038a 0x248c01c180fc0007

def z754 : W := mkw 0xf27e5f51249e4918 0x77e4fcbea2493c92 0x007e1e00001e0040 0x9000fc3c00003c00

def z755 : W := mkw 0xf7fdddfb60408000 0x03effbbbf6c08100 0xbffffffff1e1e027 0xff7fffffffe3c3c0

def z756 : W := mkw 0x2fdbfa0a4fddc000 0x7c5fb7f4149fbb80 0xfffffe03ffffe067 0xf1fffffc07ffffc0

def z757 : W := mkw 0xd2647751b6176d98 0x13a4c8eea36c2edb 0xde61ffc3fe1ffffe 0xfdbcc3ff87fc3fff

def z758 : W := mkw 0x080a2a000fddc000 0x7c101454001fbb80 0x687e1e000fffe060 0x90d0fc3c001fffc0

def z759 : W := mkw 0xfffdddfb6d120b01 0x07fffbbbf6da2416 0xdffffffffe1e1fdf 0xffbffffffffc3c3f

def z760 : W := mkw 0x0d8baa000fddc000 0x7c1b1754001fbb80 0x7ffffe000fffe067 0xf0fffffc001fffc0

def z761 : W := mkw 0xfa7c7d55bb61b686 0x0bf4f8faab76c36d 0x687e1e000fe1ffb8 0x90d0fc3c001fc3ff

def z762 : W := mkw 0xa089fe0bf245e498 0x7b4113fc17e48bc9 0x8001fe03f001e020 0x710003fc07e003c0

def z763 : W := mkw 0x90af0b1e00eed822 0xa1215e163c01ddb0 0x39ff1f3c01fffc75 0xda73fe3e7803fff8

def z764 : W := mkw 0x90a5051f80223c2a 0x81214a0a3f004478 0x9181013f80001c15 0x4b2302027f000038

def z765 : W := mkw 0x808b0a0a00ccc022 0x2101161414019980 0x39ff1e0001ffe065 0xd073fe3c0003ffc0

def z766 : W := mkw 0x2adbfa000fddc000 0x7c55b7f4001fbb80 0x687ffe000fffe060 0xf0d0fffc001fffc0

def z767 : W := mkw 0x5a7601540dba1b01 0x84b4ec02a81b7436 0x79fe013c0ffe1fdd 0x8af3fc02781ffc3f

def z768 : W := mkw 0xf2fd5d5b20000000 0x03e5fabab6400000 0x97fffffff0000007 0xff2fffffffe00000

def z769 : W := mkw 0x9d2eafb15b8f4aac 0xa93a5d5f62b71e95 0x467efec07e1e03ca 0xb48cfdfd80fc3c07

def z770 : W := mkw 0x0d8baaa05bcdc284 0x281b175540b79b85 0x7ffffec07fffe3ef 0xf4fffffd80ffffc7

def z771 : W := mkw 0xf27e5f51249e4938 0xb3e4fcbea2493c92 0x007e1e00001e0040 0x9000fc3c00003c00

def z772 : W := mkw 0xb27e5f51249e4938 0xf564fcbea2493c92 0x007e1e00001e0040 0x9000fc3c00003c00

def z773 : W := mkw 0x526601f404ba1b01 0x80a4cc03e8097436 0x7ffe01fc0ffe1fdf 0x8efffc03f81ffc3f

def z774 : W := mkw 0xcfd90eeb8d54e72b 0x259fb21dd71aa9ce 0xc6011ec38e01e3aa 0x558c023d871c03c7

def z775 : W := mkw 0x902405bfc0223e2e 0x8120480b7f80447c 0x8000013f80001c10 0x0b0000027f000038

def z776 : W := mkw 0xd5ad8dfb60000000 0x03ab5b1bf6c00000 0x97fffffff0000007 0xff2fffffffe00000

def z777 : W := mkw 0x67dbdae060ccc000 0x22cfb7b5c0c19980 0x3ffffec071ffe067 0xf47ffffd80e3ffc0

def z778 : W := mkw 0xf59daabad6176d98 0x13eb3b5575ac2edb 0x499e003c0e1ffff9 0x02933c00781c3fff

def z779 : W := mkw 0x5d2601f409aa1b01 0x80ba4c03e8135436 0x7ffe01fc0ffe1fdf 0x8efffc03f81ffc3f

def z780 : W := mkw 0x90af0d1f80eabc02 0x81215e1a3f01d578 0xb9ff1f3f81fffc75 0xdb73fe3e7f03fff8

def z781 : W := mkw 0x27dbfa0002cdc000 0x784fb7f400059b80 0x3ffffe0001ffe067 0xf07ffffc0003ffc0

def z782 : W := mkw 0x6f50f0a00f110201 0x5cdea1e1401e2204 0x4600e0000e000002 0x208c01c0001c0000

def z783 : W := mkw 0xd02405ffe0223f2b 0x83a0480bffc0447e 0x800001fff0001f98 0x0f000003ffe0003f

def z784 : W := mkw 0x1264555120000000 0x0024c8aaa2400000 0x97fffffff0000007 0xff2fffffffe00000

def z785 : W := mkw 0x902e0f1580eefc2a 0xa1205c1e2b01ddf8 0x39fe1f3c01fffc75 0x9a73fc3e7803fff8

def z786 : W := mkw 0xf5bdddbb60000000 0x03eb7bbb76c00000 0x91ffff3ff0000005 0xfb23fffe7fe00000

def z787 : W := mkw 0x0260734096176d80 0x1004c0e6812c2edb 0xde61ffc3fe1ffffe 0xfdbcc3ff87fc3fff

def z788 : W := mkw 0x0000220092056480 0x0000004401240ac9 0xde61ffc3fe1ffffe 0xfdbcc3ff87fc3fff

def z789 : W := mkw 0x5f7475f5bf333f99 0x94bee8ebeb7e667f 0xc600e1fffe001f9a 0x2f8c01c3fffc003f

def z790 : W := mkw 0x12647751b6176d98 0x1024c8eea36c2edb 0xdffffffffe1fffff 0xffbffffffffc3fff

def z791 : W := mkw 0x0fcbfa000fddc000 0x381f97f4001fbb80 0x7ffffe000fffe067 0xf0fffffc001fffc0

def z792 : W := mkw 0x288bfa000fddc000 0x7c5117f4001fbb80 0x79fffe000fffe065 0xf0f3fffc001fffc0

def z793 : W := mkw 0x5f7605f52dba1b01 0x84beec0bea5b7436 0xfffe01fffffe1fdf 0x8ffffc03fffffc3f

def z794 : W := mkw 0x00ab0f0f80eefc0a 0x2001561e1f01ddf8 0xb9ff1f3f81fffc75 0xdb73fe3e7f03fff8

def z795 : W := mkw 0x1f7601540dba1900 0x843eec02a81b7432 0x7ffe01fc0ffe1fdf 0x8efffc03f81ffc3f

def z796 : W := mkw 0x0fdb7a000fddc000 0x341fb6f4001fbb80 0x7ffffe000fffe067 0xf0fffffc001fffc0

def z797 : W := mkw 0x9024051f90223dba 0x8120480a3f20447b 0x8000013f80001f98 0x0b0000027f00003f

def z798 : W := mkw 0x90af8f1fc0eefc2a 0xa1215f1e3f81ddf8 0xb9ffff3ff1fffc75 0xfb73fffe7fe3fff8

def z799 : W := mkw 0x2fdb8a000ddcc000 0x6c5fb714001bb980 0x7fff1e000fffe067 0xd0fffe3c001fffc0

def z800 : W := mkw 0xdf7405ff8d323f2b 0x85bee80bff1a647e 0xc60001ff8e001f9a 0x0f8c0003ff1c003f

def z801 : W := mkw 0xa88bdc0f6dba1b01 0x875117b81edb7436 0xe801fe03fffe1fd8 0x71d003fc07fffc3f

def z802 : W := mkw 0x02607741b2076c88 0x0004c0ee83640ed9 0xde61ffc3fe1ffffe 0xfdbcc3ff87fc3fff

def z803 : W := mkw 0xfd9f88be49e89226 0xabfb3f117c93d124 0x219e003c01e00001 0x02433c007803c000

def z804 : W := mkw 0x208b8a0000ccc000 0x6841171400019980 0x39ff1e0001ffe065 0xd073fe3c0003ffc0

def z805 : W := mkw 0x1f6601f40dba1b00 0x803ecc03e81b7436 0x7ffe01fc0ffe1fdf 0x8efffc03f81ffc3f

def z806 : W := mkw 0x2fdbfa0a0fddc000 0x7c5fb7f4141fbb80 0xffffff3f8fffe067 0xfbfffffe7f1fffc0

def z807 : W := mkw 0x2f50f0a04f110204 0x5c5ea1e1409e2204 0x4600e0000e000002 0x208c01c0001c0000

def z808 : W := mkw 0xf27c5dfb60000000 0x03e4f8bbf6c00000 0x967ffffff0000006 0xff2cffffffe00000

def z809 : W := mkw 0x90af8f1fc0eefc2e 0xa9215f1e3f81ddf8 0xb9ff1f3f81fffc75 0xdb73fe3e7f03fff8

def z810 : W := mkw 0xf7fdddfb64100000 0x03effbbbf6c82000 0xdffffffffe1e0047 0xffbffffffffc3c00

def z811 : W := mkw 0xb0af8f1fc0eefc2a 0xa3615f1e3f81ddf8 0xb9ff1f3f81fffc75 0xdb73fe3e7f03fff8

def z812 : W := mkw 0x0d8b0a0009ccc000 0x201b161400139980 0x7fff1e000fffe067 0xd0fffe3c001fffc0

def z813 : W := mkw 0x7f7681f40dba1b01 0xccfeed03e81b7436 0x7ffe01fc0ffe1fdf 0x8efffc03f81ffc3f

def z814 : W := mkw 0x6fdbfaa00fddc201 0x7cdfb7f5401fbb84 0x7ffffe000fffe067 0xf0fffffc001fffc0

def z815 : W := mkw 0x008b2a0002cdc000 0x7801165400059b80 0x39ff1e0001ffe065 0xd073fe3c0003ffc0

def z816 : W := mkw 0x058b8aaa40ccc000 0x200b171554819980 0xbffffffff1ffe067 0xff7fffffffe3ffc0

def z817 : W := mkw 0xd02405ffb0223fbb 0x81a0480bff60447f 0x800001fff0001f98 0x0f000003ffe0003f

def z818 : W := mkw 0xf0adddfb60000000 0x03e15bbbf6c00000 0x91fffffff0000005 0xff23ffffffe00000

def z819 : W := mkw 0x0d0200a409a81200 0x001a040148135024 0x7ffe01fc0ffe1fdf 0x8efffc03f81ffc3f

def z820 : W := mkw 0xb7fdddbb40000000 0x016ffbbb76800000 0x97fffffff0000007 0xff2fffffffe00000

def z821 : W := mkw 0x90af0f1f00ecd022 0xa1215e1e3e01d9a0 0xb9ff1f3f81ffe065 0xdb73fe3e7f03ffc0

def z822 : W := mkw 0x6fdbfae07fddc190 0x7edfb7f5c0ffbb83 0x7ffffec07fffe3ef 0xf4fffffd80ffffc7

def z823 : W := mkw 0x02407601b6156498 0x100480ec036c2ac9 0xde61ffc3fe1ffffe 0xfdbcc3ff87fc3fff

def z824 : W := mkw 0x95a585bfc0223c2a 0x812b4b0b7f804478 0x9781e1fff0001c17 0x6f2f03c3ffe00038

def z825 : W := mkw 0xbf74f51f8f333c2a 0xdd7ee9ea3f1e6678 0xc600e13f8e001c12 0x2b8c01c27f1c0038

def z826 : W := mkw 0xfffdddfb6d100000 0x07fffbbbf6da2000 0xd7fffffffe000007 0xffaffffffffc0000

def z827 : W := mkw 0x80892e0b9245e4aa 0x2101125c17248bc9 0x8001fe03f001e020 0x710003fc07e003c0

def z828 : W := mkw 0x90af0f5f80eefd2a 0xa1215e1ebf01ddfa 0xb9ff1fff81fffffd 0xdf73fe3fff03ffff

def z829 : W := mkw 0x92cf785e36f991b2 0xb1259ef0bc6df323 0x679ee0fc7fe0038b 0x26cf3dc1f8ffc007

def z830 : W := mkw 0x1f7601b40dba1a00 0x843eec03681b7434 0x7ffe01fc0ffe1fdf 0x8efffc03f81ffc3f

def z831 : W := mkw 0x2f5a7a000fddc000 0x7c5eb4f4001fbb80 0x7ffe1e000fffe067 0x90fffc3c001fffc0

def z832 : W := mkw 0x008b0a0a00ccc000 0x2001161414019980 0xb9ff1f3f81ffe065 0xdb73fe3e7f03ffc0

def z833 : W := mkw 0x9024051f90223caa 0x8120480a3f204479 0x800001fff0001f98 0x0f000003ffe0003f

def z834 : W := mkw 0x2fdbfa000fddc000 0x7c5fb7f4001fbb80 0x69fe1e000fffe061 0x90d3fc3c001fffc0

def z835 : W := mkw 0x90ad0f1f8066fc0a 0x01215a1e3f00cdf8 0xb9ff1f3f81fffc75 0xdb73fe3e7f03fff8

def z836 : W := mkw 0xb0af8f1f80eefc2a 0xe9615f1e3f01ddf8 0xb9ff1f3f81fffc75 0xdb73fe3e7f03fff8

def z837 : W := mkw 0x1024051580223c08 0x8020480a2b004478 0x8000013f80001c10 0x0b0000027f000038

def z838 : W := mkw 0x0fe1d7ef6d76db1e 0x181fc3afdedaedb6 0x21e01e3c01fe0041 0x9243c03c7803fc00

def z839 : W := mkw 0x4f50f0e07f110395 0x1c9ea1e1c0fe2207 0x4600e0c07e00038a 0x248c01c180fc0007

def z840 : W := mkw 0x5d3601b409aa1a01 0x84ba6c0368135434 0x7ffe01fc0ffe1fdf 0x8efffc03f81ffc3f

def z841 : W := mkw 0x6f50f0e07f110190 0x5edea1e1c0fe2203 0x4600e0c07e00038a 0x248c01c180fc0007

def z842 : W := mkw 0x4d91a0aedb61b687 0x0c9b23415db6c36d 0xff81e1ffffe1ffbf 0x6fff03c3ffffc3ff

def z843 : W := mkw 0x9264755fb6333dba 0x9124c8eabf6c667b 0xc600e1fffe001f9a 0x2f8c01c3fffc003f

def z844 : W := mkw 0x008b0a0400ecd000 0x200116140801d9a0 0x39ff1f3c01fffc75 0xda73fe3e7803fff8

def z845 : W := mkw 0x080020aedb61b686 0x081000415db6c36d 0xfe01e1ffffe1ffbe 0x6ffc03c3ffffc3ff

def z846 : W := mkw 0x00207701b2076c98 0x100040ee03640ed9 0xde61ffc3fe1ffffe 0xfdbcc3ff87fc3fff

def z847 : W := mkw 0xf7dddcbb60000000 0x03efbbb976c00000 0x97fffe3ff0000007 0xf32ffffc7fe00000

def z848 : W := mkw 0x2fdbfa001fddc190 0x7c5fb7f4003fbb83 0x7ffffe000fffe3ef 0xf0fffffc001fffc7

def z849 : W := mkw 0xf2fdddfb60000000 0x03e5fbbbf6c00000 0x807ffffff0000000 0xff00ffffffe00000

def z850 : W := mkw 0x90af0f1f90eefdba 0xa1215e1e3f21ddfb 0xb9ff1f3f81fffffd 0xdb73fe3e7f03ffff

def z851 : W := mkw 0x7d9f88be49e89207 0xecfb3f117c93d124 0x219e003c01e00001 0x02433c007803c000

def z852 : W := mkw 0xd7fd8dfb40000000 0x01affb1bf6800000 0x97fffffff0000007 0xff2fffffffe00000

def z853 : W := mkw 0x2d91a0aedb61b686 0x4c5b23415db6c36d 0xff81e1ffffe1ffbf 0x6fff03c3ffffc3ff

def z854 : W := mkw 0x7f76d1f40dba1b01 0x84feeda3e81b7436 0x7ffee1fc0ffe1fdf 0xaefffdc3f81ffc3f

def z855 : W := mkw 0x2fdbfa400fddc100 0x7c5fb7f4801fbb82 0x7ffffec00fffe3ef 0xf4fffffd801fffc7

def z856 : W := mkw 0x6752d2e4e0eefc2a 0xa2cea5a5c9c1ddf8 0x2e00e0c071fffc72 0x245c01c180e3fff8

def z857 : W := mkw 0x0260774126174900 0x1004c0ee824c2e92 0xde61ffc3fe1ffffe 0xfdbcc3ff87fc3fff

def z858 : W := mkw 0x9024051f90223eae 0x8120480a3f20447d 0x8000013f80001f98 0x0b0000027f00003f

def z859 : W := mkw 0x0d81a0aadb41a480 0x081b034155b68349 0xff81e1ffffe1ffbf 0x6fff03c3ffffc3ff

def z860 : W := mkw 0x22dbfa0006ddc000 0x7c45b7f4000dbb80 0x39fffe0001ffe065 0xf073fffc0003ffc0

def z861 : W := mkw 0x902405fff0223fbe 0x8120480bffe0447f 0x800001fff0001f98 0x0f000003ffe0003f

def z862 : W := mkw 0x6fdbfae03fddc391 0x7cdfb7f5c07fbb87 0x7ffffec07fffe3ef 0xf4fffffd80ffffc7

def z863 : W := mkw 0x2fd9fa000f55c000 0x185fb3f4001eab80 0x7ffffe000fffe067 0xf0fffffc001fffc0

def z864 : W := mkw 0xf7fdddfb60408000 0x6beffbbbf6c08100 0x97fffffff0000007 0xff2fffffffe00000

def z865 : W := mkw 0x67d9d8ea60000000 0x02cfb3b1d4c00000 0x97fffffff0000007 0xff2fffffffe00000

def z866 : W := mkw 0x90ad5d1b20000000 0x01215aba36400000 0x91ffff3ff0000005 0xfb23fffe7fe00000

def z867 : W := mkw 0x2fdbda000ddcc000 0x7c5fb7b4001bb980 0x39ff1e0001ffe065 0xd073fe3c0003ffc0

def z868 : W := mkw 0xd02405ffd0223faf 0x81a0480bffa0447f 0x800001fff0001f98 0x0f000003ffe0003f

def z869 : W := mkw 0x92647751b6176db8 0x9124c8eea36c2edb 0xde61ffc3fe1ffffe 0xfdbcc3ff87fc3fff

def z870 : W := mkw 0x2fdbfa000fddc000 0x7c5fb7f4001fbb80 0xffffffc3ffffe067 0xfdffffff87ffffc0

def z871 : W := mkw 0x0081a00ed261b486 0x080103401da4c369 0xff81e1ffffe1ffbf 0x6fff03c3ffffc3ff

def z872 : W := mkw 0x2fdbfaaa4fddc000 0x7c5fb7f5549fbb80 0x7ffffe3c0fffe067 0xf2fffffc781fffc0

def z873 : W := mkw 0x6f50f0e07f110385 0x0edea1e1c0fe2207 0x4600e0c07e00038a 0x248c01c180fc0007

def z874 : W := mkw 0x2fdbfa000fddc000 0x7c5fb7f4001fbb80 0x7fffffc00fffffff 0xfcffffff801fffff

def z875 : W := mkw 0x6f50f0e07f110394 0x1adea1e1c0fe2207 0x4600e0c07e00038a 0x248c01c180fc0007

def z876 : W := mkw 0xf7fdddfb60020828 0x83effbbbf6c00410 0x97fffffff0000007 0xff2fffffffe00000

def z877 : W := mkw 0x209b0a0000ccc000 0x6441361400019980 0x39ff1e0001ffe065 0xd073fe3c0003ffc0

def z878 : W := mkw 0x0f7201e40dba1b00 0x041ee403c81b7436 0x7ffe01fc0ffe1fdf 0x8efffc03f81ffc3f

def z879 : W := mkw 0xf7fdddfb64100101 0x07effbbbf6c82002 0x97fffffff0000007 0xff2fffffffe00000

def z880 : W := mkw 0x088b2a000bcdc000 0x2811165400179b80 0x79ff1e000fffe065 0xd0f3fe3c001fffc0

def z881 : W := mkw 0x1026031400ae5800 0x80204c0628015cb0 0x39ff1f3c01fffc75 0xda73fe3e7803fff8

def z882 : W := mkw 0xf7fdddfb60020900 0x03effbbbf6c00412 0x97fffffff0001f9f 0xff2fffffffe0003f

def z883 : W := mkw 0x2d9bfa000bcdc000 0x7c5b37f400179b80 0x39fffe0001ffe065 0xf073fffc0003ffc0

def z884 : W := mkw 0x52647751b6176d99 0x90a4c8eea36c2edb 0xde61ffc3fe1ffffe 0xfdbcc3ff87fc3fff

def z885 : W := mkw 0x7f76d5f56dba1b01 0x86feedabeadb7436 0xfffffffffffe1fdf 0xfffffffffffffc3f

def z886 : W := mkw 0x2fdbfaa00fddc200 0x7c5fb7f5401fbb84 0x7ffffec00fffe3ef 0xf4fffffd801fffc7

def z887 : W := mkw 0x6fdbfae07fddc284 0x7edfb7f5c0ffbb85 0x7ffffec07fffe3ef 0xf4fffffd80ffffc7

def z888 : W := mkw 0xfffdddfb69000204 0x0bfffbbbf6d20004 0x97fffffff0000007 0xff2fffffffe00000

def z889 : W := mkw 0x2f52f2000f9d4000 0x5c5ea5e4001f3a80 0x7ffffe000fffe067 0xf0fffffc001fffc0

def z890 : W := mkw 0x7f7681f44dba1b01 0x86feed03e89b7436 0x7ffe01fc0ffe1fdf 0x8efffc03f81ffc3f

def z891 : W := mkw 0x9d24a5bfdb233eae 0x893a494b7fb6467d 0xc600e1fffe001f9a 0x2f8c01c3fffc003f

def z892 : W := mkw 0x9024055f80223d2a 0x8120480abf00447a 0x800001ff80001f98 0x0f000003ff00003f

def z893 : W := mkw 0x0002220496bf7d98 0x90000444092d7efb 0x680000000ffffff8 0x00d00000001fffff

def z894 : W := mkw 0x5f7601f40dba1b01 0x84beec03e81b7436 0x69fe003c0ffe1fd9 0x82d3fc00781ffc3f

def z895 : W := mkw 0x5f7605f52dba1b19 0x84beec0bea5b7436 0x7ffe01fc0ffe1fdf 0x8efffc03f81ffc3f

def z896 : W := mkw 0x080222049fffff99 0xfc100444093fffff 0x680000000ffffff8 0x00d00000001fffff

def z897 : W := mkw 0x4f5272e03f9d4391 0x149ea4e5c07f3a87 0x7ffffec07fffe3ef 0xf4fffffd80ffffc7

def z898 : W := mkw 0xd27e5f51249e4939 0xb5a4fcbea2493c92 0x007e1e00001e0040 0x9000fc3c00003c00

def z899 : W := mkw 0xfffdddfb69000000 0x03fffbbbf6d20000 0xffffffffffe00007 0xffffffffffffc000

def z900 : W := mkw 0x1826011409aa1a00 0x80304c0228135434 0x79fe013c0ffe1fdd 0x8af3fc02781ffc3f

def z901 : W := mkw 0x90ad8d1b40000000 0x01215b1a36800000 0x91ffff3ff0000005 0xfb23fffe7fe00000

def z902 : W := mkw 0x52747751b6176d98 0x10a4e8eea36c2edb 0xde7fffc3fe1ffffe 0xfdbcffff87fc3fff

def z903 : W := mkw 0x225a5a0004dcc000 0x7444b4b40009b980 0x287e1e0001ffe060 0x9050fc3c0003ffc0

def z904 : W := mkw 0x5f5600f40dba1b01 0x84beac01e81b7436 0x6f9e00fc0ffe1fdb 0x06df3c01f81ffc3f

def z905 : W := mkw 0x0d89a8aedb61b686 0x081b13515db6c36d 0xffffffffffe1ffbf 0xffffffffffffc3ff

def z906 : W := mkw 0x2fdbfae07fddc394 0x7c5fb7f5c0ffbb87 0x7ffffec07fffe3ef 0xf4fffffd80ffffc7

def z907 : W := mkw 0x10240555b0223d98 0x8020480aab60447b 0x800001fff0001f98 0x0f000003ffe0003f

def z908 : W := mkw 0x22db5a0000ccc000 0x2045b6b400019980 0x39ff1e0001ffe065 0xd073fe3c0003ffc0

def z909 : W := mkw 0x5f7681f44dba1b05 0x8cbeed03e89b7436 0x7ffe01fc0ffe1fdf 0x8efffc03f81ffc3f

def z910 : W := mkw 0x0881200e9b61b686 0x081102401d36c36d 0xff81e1ffffe1ffbf 0x6fff03c3ffffc3ff

def z911 : W := mkw 0x6fdbfae05fddc385 0x7cdfb7f5c0bfbb87 0x7ffffec07fffe3ef 0xf4fffffd80ffffc7

def z912 : W := mkw 0x2f50f0a04f110000 0x5c5ea1e1409e2200 0x4600e0c07e000002 0x248c01c180fc0000

def z913 : W := mkw 0xa089fe0bf245e486 0x7b4113fc17e48bc9 0x8001fe03f001e020 0x710003fc07e003c0

def z914 : W := mkw 0x259b8a0000ccc000 0x204b371400019980 0x39ff1e0001ffe065 0xd073fe3c0003ffc0

def z915 : W := mkw 0xafdbfa0a4fddc000 0x7f5fb7f4149fbb80 0x7ffffe000fffe067 0xf0fffffc001fffc0

def z916 : W := mkw 0x27dbda0004dcc000 0x744fb7b40009b980 0x3ffffe0001ffe067 0xf07ffffc0003ffc0

def z917 : W := mkw 0x97edddfb60000000 0x012fdbbbf6c00000 0x97fffffff0000007 0xff2fffffffe00000

def z918 : W := mkw 0x577423f096176d98 0x10aee847e12c2edb 0x5ffe01fc0e1fffff 0x8ebffc03f81c3fff

def z919 : W := mkw 0x80892e0b9245e4ae 0x2901125c17248bc9 0x80011e038001e020 0x5100023c070003c0

def z920 : W := mkw 0xf7fdddfb60020901 0x83effbbbf6c00412 0x97fffffff0000007 0xff2fffffffe00000

def z921 : W := mkw 0x90af0f5fa0eefd3a 0xa1215e1ebf41ddfa 0xb9ff1f3f81fffc75 0xdb73fe3e7f03fff8

def z922 : W := mkw 0x0d8120ae9b61b682 0x001b02415d36c36d 0xff81e1ffffe1ffbf 0x6fff03c3ffffc3ff

def z923 : W := mkw 0x80892e0b9245e4ba 0x3101125c17248bc9 0x80011e038001e020 0x5100023c070003c0

def z924 : W := mkw 0xf59ddcbb60000000 0x03eb3bb976c00000 0x979ffffff0000007 0x7f2f3fffffe00000

def z925 : W := mkw 0x0d8b88ae49e89206 0x281b17115c93d124 0x219e003c01e00001 0x02433c007803c000

def z926 : W := mkw 0xd77455fb60000000 0x03aee8abf6c00000 0x97fffffff0000007 0xff2fffffffe00000

def z927 : W := mkw 0xfd9f88be49e89223 0xa7fb3f117c93d124 0x219e003c01e00001 0x02433c007803c000

def z928 : W := mkw 0x2d9baa000bcdc000 0x6c5b375400179b80 0x7ffffe000fffe067 0xf0fffffc001fffc0

def z929 : W := mkw 0x5f7651f42dba1b01 0x84beeca3e85b7436 0x7ffee1fc7ffe1fdf 0xaefffdc3f8fffc3f

def z930 : W := mkw 0xf7fdddfb64100110 0x13effbbbf6c82002 0x97fffffff0000007 0xff2fffffffe00000

def z931 : W := mkw 0xfd9f88be49e89207 0x8ffb3f117c93d124 0x219e003c01e00001 0x02433c007803c000

def z932 : W := mkw 0x5f7655f52dba1b01 0x84beecabea5b7436 0x7ffe1ffc0ffe1fdf 0x9efffc3ff81ffc3f

def z933 : W := mkw 0x9024051fb0223cba 0x8120480a3f604479 0x8000013ff0001c10 0x0b0000027fe00038

def z934 : W := mkw 0x02407240b6156590 0x100480e4816c2acb 0xde61ffc3fe1ffffe 0xfdbcc3ff87fc3fff

def z935 : W := mkw 0x7f7651f40dba1b01 0xd4feeca3e81b7436 0x7ffe01fc0ffe1fdf 0x8efffc03f81ffc3f

def z936 : W := mkw 0x52f7a15ad6dbad87 0x8ca5ef42b5adb75b 0x807fe003f01fe060 0xe100ffc007e03fc0

def z937 : W := mkw 0x90af0f1f80eefc2a 0xa1215e1e3f01ddf8 0x29fe1e3c01fffc71 0x9253fc3c7803fff8

def z938 : W := mkw 0x90af0f1f90eefcaa 0xa1215e1e3f21ddf9 0xb9ff1ffff1fffffd 0xdf73fe3fffe3ffff

def z939 : W := mkw 0x2fdbfa402fddc110 0x7c5fb7f4805fbb82 0x7ffffe000fffe067 0xf0fffffc001fffc0

def z940 : W := mkw 0x2fdbfaa04fddc000 0x7c5fb7f5409fbb80 0x7ffffec07fffe067 0xf4fffffd80ffffc0

def z941 : W := mkw 0x2fdbfa000fddc000 0x7c5fb7f4001fbb80 0x21fffe0001ffe061 0xf043fffc0003ffc0

def z942 : W := mkw 0x9024051fd0223cae 0x8120480a3fa04479 0x8000013ff0001c10 0x0b0000027fe00038

def z943 : W := mkw 0xf27e5f51249e4901 0xf7e4fcbea2493c92 0x007e1e00001e0040 0x9000fc3c00003c00

def z944 : W := mkw 0xf27e5f51249e4919 0x97e4fcbea2493c92 0x007e1e00001e0040 0x9000fc3c00003c00

def z945 : W := mkw 0x7774d5f160000000 0x02eee9abe2c00000 0x97fffffff0000007 0xff2fffffffe00000

def z946 : W := mkw 0x0002220492effcae 0xa80004440925dff9 0x2800000001fffc70 0x005000000003fff8

def z947 : W := mkw 0x0fdb2a000fddc000 0x7c1fb654001fbb80 0x7fff1e000fffe067 0xd0fffe3c001fffc0

def z948 : W := mkw 0xf7fdddfb64100100 0x03effbbbf6c82002 0xd7fffffffe00038f 0xffaffffffffc0007

def z949 : W := mkw 0xa7d9dcab60000000 0x034fb3b956c00000 0x97fffffff0000007 0xff2fffffffe00000

def z950 : W := mkw 0x2fdbfa000f9d4000 0x145fb7f4001f3a80 0x7ffffe000fffe067 0xf0fffffc001fffc0

def z951 : W := mkw 0x0260274196176d88 0x0004c04e832c2edb 0xde61ffc3fe1ffffe 0xfdbcc3ff87fc3fff

def z952 : W := mkw 0x2f5afa000fddc000 0x7c5eb5f4001fbb80 0x6e7efe000fffe062 0xb0dcfdfc001fffc0

def z953 : W := mkw 0x908f0a1e80eefc2a 0xa1211e143d01ddf8 0x39ff1e3c01fffc75 0xd273fe3c7803fff8

def z954 : W := mkw 0x2fdbfaa04fddc204 0x7c5fb7f5409fbb84 0x7ffffe000fffe067 0xf0fffffc001fffc0

def z955 : W := mkw 0x5f5600b40dba1b01 0x84beac01681b7436 0x7ffe003c0ffe1fdf 0x82fffc00781ffc3f

def z956 : W := mkw 0x502405f580223f09 0x80a0480beb00447e 0x800001ff80001f98 0x0f000003ff00003f

def z957 : W := mkw 0x10af0b1000ccc000 0x20215e1620019980 0x39ff1f3c01ffe065 0xda73fe3e7803ffc0

def z958 : W := mkw 0x0d81a00e9b61b482 0x081b03401d36c369 0xff81e1ffffe1ffbf 0x6fff03c3ffffc3ff

def z959 : W := mkw 0xd02405fff0223dba 0x83a0480bffe0447b 0x800001fff0001f98 0x0f000003ffe0003f

def z960 : W := mkw 0x2fdbfa000bcdc000 0x285fb7f400179b80 0x7ffffe000fffe067 0xf0fffffc001fffc0

def z961 : W := mkw 0x42707741b6176d99 0x1484e0ee836c2edb 0xde61ffc3fe1ffffe 0xfdbcc3ff87fc3fff

def z962 : W := mkw 0x6d91a0aedb61b686 0x0adb23415db6c36d 0xff81e1ffffe1ffbf 0x6fff03c3ffffc3ff

def z963 : W := mkw 0x808b0e0f80ecf42a 0x2101161c1f01d9e8 0xb9ff1f3f81fffc75 0xdb73fe3e7f03fff8

def z964 : W := mkw 0xfffdddfb69408000 0x0bfffbbbf6d28100 0xb7fffffff1e00007 0xff6fffffffe3c000

def z965 : W := mkw 0xf77c5df120000000 0x03eef8bbe2400000 0x97fffffff0000007 0xff2fffffffe00000

def z966 : W := mkw 0x080222049fffffbb 0xb4100444093fffff 0x680000000ffffff8 0x00d00000001fffff

def z967 : W := mkw 0x1d2601b40dba1b01 0x843a4c03681b7436 0x7ffe01fc0ffe1fdf 0x8efffc03f81ffc3f

def z968 : W := mkw 0x90af0f1f80eefc2a 0xa1215e1e3f01ddf8 0xbffffffff1fffc77 0xff7fffffffe3fff8

def z969 : W := mkw 0x0a6255452dba1b01 0x8414c4aa8a5b7436 0xfe61ffc3fffe1fde 0xfdfcc3ff87fffc3f

def z970 : W := mkw 0x000a0a0000ccc000 0x2000141400019980 0x287e1e0001ffe060 0x9050fc3c0003ffc0

def z971 : W := mkw 0x5f7601f46dba1b01 0x86beec03e8db7436 0x7ffe01fc7ffe1fdf 0x8efffc03f8fffc3f

def z972 : W := mkw 0x5d1600b40dba1b01 0x84ba2c01681b7436 0x7f9e01fc0ffe1fdf 0x0eff3c03f81ffc3f

def z973 : W := mkw 0x2fdbfa001fddc284 0x7c5fb7f4003fbb85 0x7ffffe000fffe3ef 0xf0fffffc001fffc7

def z974 : W := mkw 0x080222049fffff87 0xfc100444093fffff 0x680000000ffffff8 0x00d00000001fffff

def z975 : W := mkw 0x27f9ddeb60000000 0x004ff3bbd6c00000 0x97fffffff0000007 0xff2fffffffe00000

def z976 : W := mkw 0x0acb7a000fddc000 0x7c1596f4001fbb80 0x7ffffe000fffe067 0xf0fffffc001fffc0

def z977 : W := mkw 0x90af0f1fd0eefcae 0xa1215e1e3fa1ddf9 0xb9ff1f3ff1fffc75 0xdb73fe3e7fe3fff8

def z978 : W := mkw 0x02607741b6156480 0x1004c0ee836c2ac9 0xde61ffc3fe1ffffe 0xfdbcc3ff87fc3fff

def z979 : W := mkw 0x1026011404ba1900 0x80204c0228097432 0x79fe013c0ffe1fdd 0x8af3fc02781ffc3f

def z980 : W := mkw 0x5f7401f40d321b00 0x00bee803e81a6436 0x7ffe01fc0ffe1fdf 0x8efffc03f81ffc3f

def z981 : W := mkw 0x727e5f51249e4919 0xf4e4fcbea2493c92 0x007e1e00001e0040 0x9000fc3c00003c00

def z982 : W := mkw 0x008120aed261b686 0x000102415da4c36d 0xff81e1ffffe1ffbf 0x6fff03c3ffffc3ff

def z983 : W := mkw 0x90af0f1b00cec828 0xa1215e1e36019d90 0xb9ff1f3f81ffe065 0xdb73fe3e7f03ffc0

def z984 : W := mkw 0xd02405fff0223f9e 0x03a0480bffe0447f 0x800001fff0001f98 0x0f000003ffe0003f

def z985 : W := mkw 0x0d9b0a0009ccc000 0x241b361400139980 0x39ff1e0001ffe065 0xd073fe3c0003ffc0

def z986 : W := mkw 0x080222049fffffbe 0xb8100444093fffff 0x680000000ffffff8 0x00d00000001fffff

def z987 : W := mkw 0xf7fdddfb64120900 0x03effbbbf6c82412 0x97fffffff01e0047 0xff2fffffffe03c00

def z988 : W := mkw 0xa089fe0bf245e4ba 0x334113fc17e48bc9 0x8001fe03f001e020 0x710003fc07e003c0

def z989 : W := mkw 0xbd9f88be49e89226 0xed7b3f117c93d124 0x219e003c01e00001 0x02433c007803c000

def z990 : W := mkw 0xd0af0f5fa0eefc2a 0xa3a15e1ebf41ddf8 0xb9ff1f3f81fffc75 0xdb73fe3e7f03fff8

def z991 : W := mkw 0x2fdbfaa00fddc000 0x7c5fb7f5401fbb80 0x7ffffffc0fffe067 0xfefffffff81fffc0

def z992 : W := mkw 0x0f5202000d9c4000 0x041ea404001b3880 0x7fff1e000fffe067 0xd0fffe3c001fffc0

def z993 : W := mkw 0x908f0a1a00ccc000 0x21211e1434019980 0x39ff1e3c01ffe065 0xd273fe3c7803ffc0

def z994 : W := mkw 0x080222049fffff9f 0x9c100444093fffff 0x680000000ffffff8 0x00d00000001fffff

def z995 : W := mkw 0x008b7a0002cdc000 0x300116f400059b80 0x39fffe0001ffe065 0xf073fffc0003ffc0

def z996 : W := mkw 0xf77cddfb60000000 0x03eef9bbf6c00000 0x867efffff0000002 0xbf0cfdffffe00000

def z997 : W := mkw 0x9024055fa0223d3a 0x8120480abf40447a 0x8000013f80001c10 0x0b0000027f000038

def z998 : W := mkw 0xd7fd5dfb20000000 0x01affabbf6400000 0x97fffffff0000007 0xff2fffffffe00000

def z999 : W := mkw 0x2d89a8aedb61b686 0x685b13515db6c36d 0xff81e1ffffe1ffbf 0x6fff03c3ffffc3ff

def z1000 : W := mkw 0x62707741b6176d98 0x12c4e0ee836c2edb 0xde61ffc3fe1ffffe 0xfdbcc3ff87fc3fff

def z1001 : W := mkw 0x90af0f1fe0eefc2a 0xa3215e1e3fc1ddf8 0xb9ff1f3ff1fffc75 0xdb73fe3e7fe3fff8

def z1002 : W := mkw 0xd2ed5dfb60000000 0x03a5dabbf6c00000 0x97fffffff0000007 0xff2fffffffe00000

def z1003 : W := mkw 0x080222049bedf686 0x281004440937dbed 0x680000000ffffff8 0x00d00000001fffff

def z1004 : W := mkw 0xad89a8aedb61b686 0x0b5b13515db6c36d 0xff81e1ffffe1ffbf 0x6fff03c3ffffc3ff

def z1005 : W := mkw 0x5f7601f40dba1b01 0x84beec03e81b7436 0xffffe1fffffe1fdf 0xefffffc3fffffc3f

def z1006 : W := mkw 0x0fd3f2000fddc000 0x1c1fa7e4001fbb80 0x7ffffe000fffe067 0xf0fffffc001fffc0

def z1007 : W := mkw 0x6f50f0e07f110391 0x16dea1e1c0fe2207 0x4600e0c07e00038a 0x248c01c180fc0007

def z1008 : W := mkw 0xa089fe0bb245e4ba 0x794113fc17648bc9 0x8001fe03f001e020 0x710003fc07e003c0

def z1009 : W := mkw 0x0fdbaa000fddc000 0x2c1fb754001fbb80 0x7ffffe000fffe067 0xf0fffffc001fffc0

def z1010 : W := mkw 0x908f0e1f80ecf42a 0xa1211e1c3f01d9e8 0xb9ff1e3f81ffe065 0xd373fe3c7f03ffc0

def z1011 : W := mkw 0x90af0f5fa0eefc2a 0xa1215e1ebf41ddf8 0xb9ff1ffff1fffc75 0xdf73fe3fffe3fff8

def z1012 : W := mkw 0x5f7605f50dba1b01 0x84beec0bea1b7436 0xffff1fff8ffe1fdf 0xdffffe3fff1ffc3f

def z1013 : W := mkw 0x90af0f1b80cce42a 0x21215e1e370199c8 0xb9ff1f3f81ffe065 0xdb73fe3e7f03ffc0

def z1014 : W := mkw 0x582601f40dba1b01 0x84b04c03e81b7436 0x79fe01fc0ffe1fdd 0x8ef3fc03f81ffc3f

def z1015 : W := mkw 0xfffdddfb69000201 0x07fffbbbf6d20004 0x97fffffff0000007 0xff2fffffffe00000

def z1016 : W := mkw 0xd02405bf80223e2b 0x81a0480b7f00447c 0x8000013f80001c10 0x0b0000027f000038

def z1017 : W := mkw 0xf7fdddfb60000000 0x03effbbbf6c00000 0x81fffe3ff0000001 0xf303fffc7fe00000

def z1018 : W := mkw 0x0d81a0aedb213680 0x001b03415db6426d 0xff81e1ffffe1ffbf 0x6fff03c3ffffc3ff

def z1019 : W := mkw 0x0002220492effcba 0xb00004440925dff9 0x2800000001fffc70 0x005000000003fff8

def z1020 : W := mkw 0x6fdbfa402fddc000 0x7edfb7f4805fbb80 0x7ffffe000fffe067 0xf0fffffc001fffc0

def z1021 : W := mkw 0xd02405fff0223f99 0x83a0480bffe0447f 0x800001fff0001f98 0x0f000003ffe0003f

def z1022 : W := mkw 0x2fdbfa005fddc084 0x7c5fb7f400bfbb81 0x7ffffe007fffe067 0xf0fffffc00ffffc0

def z1023 : W := mkw 0x2fdbfa0a4fddc006 0x7c5fb7f4149fbb80 0x7ffffe000fffe067 0xf0fffffc001fffc0

def z1024 : W := mkw 0x22db7a0006ddc000 0x7445b6f4000dbb80 0x7ffffe000fffe067 0xf0fffffc001fffc0

def z1025 : W := mkw 0xd024055fa0223c2a 0x83a0480abf404478 0x8000013f80001c10 0x0b0000027f000038

def z1026 : W := mkw 0x02407641b6176d98 0x100480ec836c2edb 0xce01fec3fe1ffffa 0x759c03fd87fc3fff

def z1027 : W := mkw 0x5f7651f42dba1b11 0x94beeca3e85b7436 0x7ffe01fc0ffe1fdf 0x8efffc03f81ffc3f

def z1028 : W := mkw 0xb08ddc1b60000000 0x03611bb836c00000 0x819ffe3ff0000001 0x73033ffc7fe00000

def z1029 : W := mkw 0x9024051f80223f2b 0x8120480a3f00447e 0x8000013f80001f98 0x0b0000027f00003f

def z1030 : W := mkw 0x5d3601f40dba1b01 0x84ba6c03e81b7436 0x699e01fc0ffe1fd9 0x0ed33c03f81ffc3f

def z1031 : W := mkw 0x22707741b6176d98 0x5444e0ee836c2edb 0xde61ffc3fe1ffffe 0xfdbcc3ff87fc3fff

def z1032 : W := mkw 0x1f7601140dba1b01 0x843eec02281b7436 0x7ffe013c0ffe1fdf 0x8afffc02781ffc3f

def z1033 : W := mkw 0x02605741a4166d08 0x0004c0ae83482cda 0xde61ffc3fe1ffffe 0xfdbcc3ff87fc3fff

def z1034 : W := mkw 0x02cb0a0004dcc000 0x200596140009b980 0x7fff1e000fffe067 0xd0fffe3c001fffc0

def z1035 : W := mkw 0xa089fe0bf245e49e 0x1b4113fc17e48bc9 0x8001fe03f001e020 0x710003fc07e003c0

def z1036 : W := mkw 0x02cb5a0000ccc000 0x200596b400019980 0x3ffffe0001ffe067 0xf07ffffc0003ffc0

def z1037 : W := mkw 0x9024055fa0223c2a 0x8120480abf404478 0x800001fff0001c10 0x0f000003ffe00038

def z1038 : W := mkw 0xf7fdddfb64100000 0x57effbbbf6c82000 0x97fffffff0000007 0xff2fffffffe00000

def z1039 : W := mkw 0x2fdb5a000ddcc000 0x745fb6b4001bb980 0x7fff1e000fffe067 0xd0fffe3c001fffc0

def z1040 : W := mkw 0x90af0f1fb0eefcba 0xa1215e1e3f61ddf9 0xb9ff1f3ff1fffc75 0xdb73fe3e7fe3fff8

def z1041 : W := mkw 0x088b0a0009ccc000 0x6c11161400139980 0x39ff1e0001ffe065 0xd073fe3c0003ffc0

def z1042 : W := mkw 0x6f50f0a04f110000 0x5edea1e1409e2200 0x4600e0000e000002 0x208c01c0001c0000

def z1043 : W := mkw 0x4f5200e40db81301 0x049ea401c81b7026 0x7ffe01fc0ffe1fdf 0x8efffc03f81ffc3f

def z1044 : W := mkw 0x902e0f1580ae7c28 0xa1205c1e2b015cf8 0xb9ff1f3f81fffc75 0xdb73fe3e7f03fff8

def z1045 : W := mkw 0x0d0020aedb213686 0x001a00415db6426d 0xff81e1ffffe1ffbf 0x6fff03c3ffffc3ff

def z1046 : W := mkw 0xafdbfa0a0fddc022 0x7d5fb7f4141fbb80 0x7ffffe000fffe067 0xf0fffffc001fffc0

def z1047 : W := mkw 0x2089fe0bf245e49e 0x784113fc17e48bc9 0x8001fe03f001e020 0x710003fc07e003c0

def z1048 : W := mkw 0x90ad0d1f8062bc2a 0xa1215a1a3f00c578 0x8000013f80001c10 0x0b0000027f000038

def z1049 : W := mkw 0x02cb7a4036ddc190 0x300596f4806dbb83 0x7ffffec07fffe3ef 0xf4fffffd80ffffc7

def z1050 : W := mkw 0x1026011400aa1800 0x80204c0228015430 0x7ffe01fc0ffe1fdf 0x8efffc03f81ffc3f

def z1051 : W := mkw 0x6f50f0e00f110000 0x5cdea1e1c01e2200 0x4600e0c00e000002 0x248c01c1801c0000

def z1052 : W := mkw 0x6fdbfae06fddc301 0x7edfb7f5c0dfbb86 0x7ffffec07fffe3ef 0xf4fffffd80ffffc7

def z1053 : W := mkw 0x4f5070e00f110301 0x149ea0e1c01e2206 0x4600e0c00e00038a 0x248c01c1801c0007

def z1054 : W := mkw 0x9026071f80ae7c2a 0x81204c0e3f015cf8 0xb9ff1f3f81fffc75 0xdb73fe3e7f03fff8

def z1055 : W := mkw 0x6f50f0e07f110284 0x5edea1e1c0fe2205 0x4600e0c07e00038a 0x248c01c180fc0007

def z1056 : W := mkw 0x5276015404ba1901 0x84a4ec02a8097432 0x7ffe01fc0ffe1fdf 0x8efffc03f81ffc3f

def z1057 : W := mkw 0x0d81a0a49b61b680 0x081b03414936c36d 0xff81e1ffffe1ffbf 0x6fff03c3ffffc3ff

def z1058 : W := mkw 0xa089fe0bd245e4ae 0x794113fc17a48bc9 0x8001fe03f001e020 0x710003fc07e003c0

def z1059 : W := mkw 0x10a7071f80eefc0a 0x80214e0e3f01ddf8 0xb9ff1f3f81fffc75 0xdb73fe3e7f03fff8

def z1060 : W := mkw 0x008b0a0e00ecd002 0x200116141c01d9a0 0x39ff1e3c01ffe065 0xd273fe3c7803ffc0

def z1061 : W := mkw 0x9024051580223c2a 0x8120480a2b004478 0x0000000000001c10 0x0000000000000038

def z1062 : W := mkw 0x0f5200a40dba1b01 0x841ea401481b7436 0x7ffe01fc0ffe1fdf 0x8efffc03f81ffc3f

def z1063 : W := mkw 0x90ad0d1b00000000 0x01215a1a36000000 0x97fffffff0000007 0xff2fffffffe00000

def z1064 : W := mkw 0x080222049ffffeae 0xfc100444093ffffd 0x680000000ffffff8 0x00d00000001fffff

def z1065 : W := mkw 0x2fdbfa001fddc080 0x7c5fb7f4003fbb81 0x7ffffec07fffe3ef 0xf4fffffd80ffffc7

def z1066 : W := mkw 0x90af0f1f90eefeae 0xa1215e1e3f21ddfd 0xb9ff1f3f81fffffd 0xdb73fe3e7f03ffff

def z1067 : W := mkw 0x5f7601f409aa1a00 0x80beec03e8135434 0x7ffe01fc0ffe1fdf 0x8efffc03f81ffc3f

def z1068 : W := mkw 0x10af0b1e80eefc02 0xa0215e163d01ddf8 0xb9ff1f3f81fffc75 0xdb73fe3e7f03fff8

def z1069 : W := mkw 0x502405fff0223f9f 0x80a0480bffe0447f 0x800001fff0001f98 0x0f000003ffe0003f

def z1070 : W := mkw 0x008b2a0002cdc000 0x2001165400059b80 0x7ffffe000fffe067 0xf0fffffc001fffc0

def z1071 : W := mkw 0x5d3601b40dba1b01 0x84ba6c03681b7436 0x79fe013c0ffe1fdd 0x8af3fc02781ffc3f

def z1072 : W := mkw 0xfffdddfb69000200 0x03fffbbbf6d20004 0xd7fffffffe00038f 0xffaffffffffc0007

def z1073 : W := mkw 0x008b0a0004dcc000 0x740116140009b980 0x39ff1e0001ffe065 0xd073fe3c0003ffc0

def z1074 : W := mkw 0x2fdbfa000fddc301 0x7c5fb7f4001fbb86 0x7ffffe000fffe3ef 0xf0fffffc001fffc7

def z1075 : W := mkw 0x0d0020a49b61b686 0x081a00414936c36d 0xff81e1ffffe1ffbf 0x6fff03c3ffffc3ff

def z1076 : W := mkw 0x90af0f1f00eed800 0xa1215e1e3e01ddb0 0xb9ff1f3f81fffc75 0xdb73fe3e7f03fff8

def z1077 : W := mkw 0x2fdbfa006fddc000 0x7e5fb7f400dfbb80 0x7ffffe007fffe067 0xf0fffffc00ffffc0

def z1078 : W := mkw 0x02db0a0004dcc000 0x2405b6140009b980 0x39ff1e0001ffe065 0xd073fe3c0003ffc0

def z1079 : W := mkw 0x9024051fe0223c2a 0x8320480a3fc04478 0x8000013ff0001c10 0x0b0000027fe00038

def z1080 : W := mkw 0x02cb5a0004dcc000 0x300596b40009b980 0x39ff1e0001ffe065 0xd073fe3c0003ffc0

def z1081 : W := mkw 0x0240720096176d98 0x100480e4012c2edb 0xde61ffc3fe1ffffe 0xfdbcc3ff87fc3fff

def z1082 : W := mkw 0x058b8a0000ccc000 0x200b171400019980 0x3ffffe0001ffe067 0xf07ffffc0003ffc0

def z1083 : W := mkw 0x0d8180aec960b602 0x001b03015d92c16c 0xff81e1ffffe1ffbf 0x6fff03c3ffffc3ff

def z1084 : W := mkw 0x2a5a7a000fddc000 0x7c54b4f4001fbb80 0x7e7ffe000fffe066 0xf0fcfffc001fffc0

def z1085 : W := mkw 0x2adb7a000fddc000 0x7c55b6f4001fbb80 0x79ff1e000fffe065 0xd0f3fe3c001fffc0

def z1086 : W := mkw 0x0d8b8a0009ccc000 0x281b171400139980 0x39ff1e0001ffe065 0xd073fe3c0003ffc0

def z1087 : W := mkw 0x008b0a0e80eefc2a 0xa00116141d01ddf8 0xb9ff1f3f81fffc75 0xdb73fe3e7f03fff8

def z1088 : W := mkw 0x2fdbda000ddcc000 0x245fb7b4001bb980 0x7ffffe000fffe067 0xf0fffffc001fffc0

def z1089 : W := mkw 0xf5bdddfb60000000 0x03eb7bbbf6c00000 0x819ffffff0000001 0x7f033fffffe00000

def z1090 : W := mkw 0xf27e5f51249e4929 0xa7e4fcbea2493c92 0x007e1e00001e0040 0x9000fc3c00003c00

def z1091 : W := mkw 0x2fdbfaaa5fddc284 0x7c5fb7f554bfbb85 0xffffffffffffe3ef 0xffffffffffffffc7

def z1092 : W := mkw 0x2d9baa000fddc000 0x7c5b3754001fbb80 0x79ff1e000fffe065 0xd0f3fe3c001fffc0

def z1093 : W := mkw 0x908f0a1e80ecf422 0xa1211e143d01d9e8 0xb9ff1f3f81fffc75 0xdb73fe3e7f03fff8

def z1094 : W := mkw 0x10af0f1580eefc08 0xa0215e1e2b01ddf8 0xb9ff1f3f81fffc75 0xdb73fe3e7f03fff8

def z1095 : W := mkw 0x080222049fffff9e 0x7c100444093fffff 0x680000000ffffff8 0x00d00000001fffff

def z1096 : W := mkw 0xfd9f88be49e89206 0x6ffb3f117c93d124 0x219e003c01e00001 0x02433c007803c000

def z1097 : W := mkw 0x208b5a0000ccc000 0x704116b400019980 0x39ff1e0001ffe065 0xd073fe3c0003ffc0

def z1098 : W := mkw 0x0020270196176d98 0x1000404e032c2edb 0xde61ffc3fe1ffffe 0xfdbcc3ff87fc3fff

def z1099 : W := mkw 0xb7fddd1b60000000 0x036ffbba36c00000 0x97ffff3ff0000007 0xfb2ffffe7fe00000

def z1100 : W := mkw 0x77fdd9fa40000000 0x00effbb3f4800000 0x97fffffff0000007 0xff2fffffffe00000

def z1101 : W := mkw 0x902405bf80223e2a 0x8120480b7f00447c 0x800001ff80001f98 0x0f000003ff00003f

def z1102 : W := mkw 0xdd9f88be49e89227 0xadbb3f117c93d124 0x219e003c01e00001 0x02433c007803c000

def z1103 : W := mkw 0x6f50f0e06f110301 0x5edea1e1c0de2206 0x4600e0c07e00038a 0x248c01c180fc0007

def z1104 : W := mkw 0x2d99a8aedb61b686 0x085b33515db6c36d 0xff9fe1ffffe1ffbf 0x6fff3fc3ffffc3ff

def z1105 : W := mkw 0x00020200008c4000 0x0000040400011880 0x39ff1e0001ffe065 0xd073fe3c0003ffc0

def z1106 : W := mkw 0x90af0f1f80ecf402 0x21215e1e3f01d9e8 0xb9ff1f3f81fffc75 0xdb73fe3e7f03fff8

def z1107 : W := mkw 0x7f7651f42dba1b01 0x86feeca3e85b7436 0x7ffe01fc0ffe1fdf 0x8efffc03f81ffc3f

def z1108 : W := mkw 0xfd9f88be49e89201 0xeffb3f117c93d124 0x219e003c01e00001 0x02433c007803c000

def z1109 : W := mkw 0x00202741b2076d98 0x0000404e83640edb 0xde61ffc3fe1ffffe 0xfdbcc3ff87fc3fff

def z1110 : W := mkw 0x00007601b6176d98 0x100000ec036c2edb 0xde01ffc3fe1ffffe 0x7dbc03ff87fc3fff

def z1111 : W := mkw 0x57f5d5fb60000000 0x00afebabf6c00000 0x97fffffff0000007 0xff2fffffffe00000

def z1112 : W := mkw 0x90af0f1f00eed82a 0xa1215e1e3e01ddb0 0x39ff1e3c01ffe065 0xd273fe3c7803ffc0

def z1113 : W := mkw 0x90af0f1f80eefc2a 0xa1215e1e3f01ddf8 0xa1ff1e3f81ffe061 0xd343fe3c7f03ffc0

def z1114 : W := mkw 0x90af0f1f80eeff2b 0xa1215e1e3f01ddfe 0xb9ff1f3f81fffffd 0xdb73fe3e7f03ffff

def z1115 : W := mkw 0xfffdddfb69000000 0x4ffffbbbf6d20000 0x97fffffff0000007 0xff2fffffffe00000

def z1116 : W := mkw 0xf7fdddfb60408022 0x23effbbbf6c08100 0x97fffffff0000007 0xff2fffffffe00000

def z1117 : W := mkw 0x0260770196176c88 0x1004c0ee032c2ed9 0xde61ffc3fe1ffffe 0xfdbcc3ff87fc3fff

def z1118 : W := mkw 0x10af0b1480eefc2a 0xa0215e162901ddf8 0x39ff1f3c01fffc75 0xda73fe3e7803fff8

def z1119 : W := mkw 0xf5bd8dbb40000000 0x03eb7b1b76800000 0x97fffffff0000007 0xff2fffffffe00000

def z1120 : W := mkw 0x2f5a7a000f9d4000 0x745eb4f4001f3a80 0x7ffffe000fffe067 0xf0fffffc001fffc0

def z1121 : W := mkw 0xd0af0f5f80eefd2b 0xa1a15e1ebf01ddfa 0xb9ff1f3f81fffc75 0xdb73fe3e7f03fff8

def z1122 : W := mkw 0x02427200069d4000 0x100484e4000d3a80 0x7ffffe000fffe067 0xf0fffffc001fffc0

def z1123 : W := mkw 0x0002220492effcaa 0xa00004440925dff9 0x680000000ffffff8 0x00d00000001fffff

def z1124 : W := mkw 0xf7fdddfb60408006 0x0beffbbbf6c08100 0x97fffffff0000007 0xff2fffffffe00000

def z1125 : W := mkw 0x080222049fffffaf 0xac100444093fffff 0x680000000ffffff8 0x00d00000001fffff

def z1126 : W := mkw 0x6fdbfae00fddc000 0x7cdfb7f5c01fbb80 0x7ffffec00fffe067 0xf4fffffd801fffc0

def z1127 : W := mkw 0x22cbfa0006ddc000 0x784597f4000dbb80 0x7ffffe000fffe067 0xf0fffffc001fffc0

def z1128 : W := mkw 0xb7fddd5b20000000 0x016ffbbab6400000 0x97fffffff0000007 0xff2fffffffe00000

def z1129 : W := mkw 0xf7fdddfb60000301 0x03effbbbf6c00006 0x97fffffff000038f 0xff2fffffffe00007

def z1130 : W := mkw 0xb2eddd5b60000000 0x0365dbbab6c00000 0x97fffffff0000007 0xff2fffffffe00000

def z1131 : W := mkw 0x2fdbda0009ccc000 0x6c5fb7b400139980 0x3ffffe0001ffe067 0xf07ffffc0003ffc0

def z1132 : W := mkw 0x8089fe0bf245e4be 0x390113fc17e48bc9 0x8001fe03f001e020 0x710003fc07e003c0

def z1133 : W := mkw 0x5f7651f40dba1b01 0x84beeca3e81b7436 0x7ffffffc0ffe1fdf 0xfefffffff81ffc3f

def z1134 : W := mkw 0x6f50f0e03f110391 0x5cdea1e1c07e2207 0x4600e0c07e00038a 0x248c01c180fc0007

def z1135 : W := mkw 0xdf7605f52dba1b01 0x87beec0bea5b7436 0x7ffe01fc0ffe1fdf 0x8efffc03f81ffc3f

def z1136 : W := mkw 0x02607541b6132d80 0x0004c0ea836c265b 0xde61ffc3fe1ffffe 0xfdbcc3ff87fc3fff

def z1137 : W := mkw 0x5f7681f44dba1b01 0x84beed03e89b7436 0x7ffee1fc7ffe1fdf 0xaefffdc3f8fffc3f

def z1138 : W := mkw 0x6fdbfaea6fddc000 0x7edfb7f5d4dfbb80 0xffffffffffffe067 0xffffffffffffffc0

def z1139 : W := mkw 0x0581a0aed261b482 0x000b03415da4c369 0xff81e1ffffe1ffbf 0x6fff03c3ffffc3ff

def z1140 : W := mkw 0x577601f404ba1900 0x80aeec03e8097432 0x7ffe01fc0ffe1fdf 0x8efffc03f81ffc3f

def z1141 : W := mkw 0xf7fdddfb60000000 0x03effbbbf6c00000 0xdffffffffe001f9f 0xffbffffffffc003f

def z1142 : W := mkw 0x080222049ffffdba 0xfc100444093ffffb 0x680000000ffffff8 0x00d00000001fffff

def z1143 : W := mkw 0x90af0f1b80ceec08 0x21215e1e37019dd8 0xb9ff1f3f81fffc75 0xdb73fe3e7f03fff8

def z1144 : W := mkw 0xf7dddcfb60000000 0x03efbbb9f6c00000 0x879ffefff0000003 0x770f3ffdffe00000

def z1145 : W := mkw 0x2fdbfa003fddc090 0x7c5fb7f4007fbb81 0x7ffffe007fffe067 0xf0fffffc00ffffc0

def z1146 : W := mkw 0xd02405bfc0223c2a 0x83a0480b7f804478 0x8000013f80001c10 0x0b0000027f000038

def z1147 : W := mkw 0x2fdbf8000fd98000 0x0c5fb7f0001fb300 0x7ffffe000fffe067 0xf0fffffc001fffc0

def z1148 : W := mkw 0x90af0f1f80ae7c08 0x81215e1e3f015cf8 0xb9ff1f3f81fffc75 0xdb73fe3e7f03fff8

def z1149 : W := mkw 0x6fdbfa400fddc101 0x7cdfb7f4801fbb82 0x7ffffe000fffe067 0xf0fffffc001fffc0

def z1150 : W := mkw 0x2d8bfa000bcdc000 0x785b17f400179b80 0x7ffffe000fffe067 0xf0fffffc001fffc0

def z1151 : W := mkw 0xf774d5ffe0223c2a 0x83eee9abffc04478 0x8600e1fff0001c12 0x2f0c01c3ffe00038

def z1152 : W := mkw 0x008baa0002cdc000 0x2801175400059b80 0x39fffe0001ffe065 0xf073fffc0003ffc0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkA : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z1,z2,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z6,z7])],[(0,[z0,z1,z3,z4,z5,z8,z6]),(0,[z9,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z4,z10,z5,z11,z6]),(0,[z0,z1,z3,z4,z5,z6,z12]),(0,[z0,z1,z3,z4,z5,z13,z6])],[(0,[z0,z1,z3,z4,z14,z5,z6]),(0,[z0,z1,z3,z4,z5,z15,z6]),(0,[z0,z1,z16,z4,z17,z5,z6]),(1,[z18,z0,z1,z4,z17,z6]),(0,[z19,z0,z1,z3,z4,z5,z6]),(0,[z0,z20,z1,z3,z4,z5,z6]),(0,[z21,z0,z1,z3,z4,z22,z5])],[(0,[z23,z0,z1,z3,z4,z5,z6])],[(0,[z24,z18,z0,z1,z4,z5,z6])],[(0,[z25,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z4,z26,z17,z5,z6]),(0,[z27,z0,z1,z3,z28,z5,z6]),(0,[z0,z29,z1,z3,z30,z5,z6]),(0,[z0,z31,z1,z3,z4,z5,z32]),(0,[z0,z1,z33,z3,z4,z5,z6]),(1,[z0,z1,z4,z34,z5,z6])],[(0,[z0,z1,z3,z35,z4,z5,z6]),(0,[z36,z0,z1,z3,z4,z5,z6]),(0,[z36,z0,z1,z3,z4,z5,z37]),(0,[z0,z1,z3,z4,z38,z5,z6])],[(0,[z39,z0,z1,z3,z4,z5,z6]),(0,[z40,z0,z1,z16,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z41,z6]),(0,[z0,z42,z1,z3,z4,z5,z6]),(0,[z43,z18,z0,z1,z3,z4,z6]),(0,[z18,z0,z1,z3,z4,z44,z6]),(0,[z0,z1,z3,z4,z5,z45,z6]),(0,[z0,z1,z3,z4,z5,z46,z6])]],
   [[(0,[z47,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z6,z48]),(0,[z0,z1,z49,z3,z4,z5,z6])],[(0,[z50,z0,z3,z4,z51,z5,z6]),(0,[z0,z52,z1,z3,z4,z5,z6]),(0,[z0,z53,z1,z54,z4,z5,z6]),(1,[z0,z31,z3,z4,z5,z32]),(0,[z0,z31,z3,z4,z5,z32,z6])],[(0,[z55,z0,z1,z3,z4,z5,z6])],[(0,[z0,z1,z3,z4,z56,z5,z6]),(0,[z9,z0,z1,z57,z3,z5,z6]),(0,[z0,z1,z3,z4,z5,z58,z6]),(0,[z0,z1,z3,z4,z59,z5,z6])],[(0,[z18,z0,z60,z1,z4,z5,z6]),(0,[z0,z1,z61,z3,z4,z5,z6]),(0,[z0,z1,z62,z3,z4,z5,z6]),(0,[z0,z1,z63,z4,z26,z5,z6]),(0,[z0,z1,z16,z3,z64,z5,z6]),(0,[z0,z65,z1,z3,z4,z5,z6]),(0,[z0,z1,z66,z3,z4,z5,z6])],[(1,[z0,z1,z3,z4,z67,z6]),(0,[z0,z1,z16,z4,z68,z5,z6]),(0,[z21,z0,z1,z4,z17,z5,z6])],[(0,[z24,z0,z1,z64,z4,z5,z6]),(0,[z0,z1,z69,z3,z4,z5,z6]),(0,[z0,z1,z57,z3,z5,z70,z6])],[(0,[z0,z60,z1,z4,z17,z5,z6]),(0,[z0,z1,z3,z4,z71,z5,z6]),(0,[z0,z1,z72,z3,z4,z5,z6])]],
   [[(0,[z0,z1,z73,z4,z17,z5,z6]),(0,[z0,z74,z1,z3,z4,z5,z6]),(0,[z36,z0,z1,z57,z3,z5,z6]),(0,[z0,z1,z3,z75,z4,z26,z5]),(0,[z0,z1,z3,z4,z5,z76,z6]),(0,[z0,z1,z3,z4,z5,z77,z6]),(0,[z0,z1,z4,z5,z78,z70,z6])],[(0,[z79,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z80,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z81,z5,z6])],[(0,[z50,z1,z82,z3,z4,z5,z6]),(0,[z0,z83,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z84,z6]),(0,[z0,z29,z1,z3,z4,z5,z6]),(0,[z0,z1,z4,z22,z17,z5,z6])],[(0,[z0,z1,z3,z4,z5,z6,z85]),(0,[z86,z0,z1,z3,z4,z5,z6]),(1,[z18,z0,z1,z4,z87,z6]),(0,[z0,z1,z4,z17,z5,z6,z88]),(0,[z0,z1,z89,z64,z4,z5,z6]),(0,[z0,z1,z4,z90,z17,z5,z6])],[(0,[z0,z1,z3,z4,z91,z5,z6]),(0,[z92,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z93,z5,z6]),(0,[z0,z94,z3,z4,z5,z6,z95]),(0,[z18,z96,z0,z1,z4,z5,z6]),(0,[z18,z0,z1,z97,z4,z5,z6]),(0,[z18,z0,z1,z98,z4,z5,z6]),(0,[z0,z1,z99,z3,z4,z22,z6])],[(0,[z0,z1,z100,z3,z4,z5,z6]),(0,[z101,z0,z102,z3,z4,z5,z6]),(0,[z18,z0,z1,z4,z5,z103,z6]),(0,[z0,z1,z57,z3,z5,z6,z104]),(0,[z0,z1,z3,z105,z4,z70,z6]),(0,[z0,z1,z3,z4,z5,z106,z6]),(0,[z0,z107,z1,z3,z4,z5,z108]),(0,[z0,z1,z3,z4,z5,z109,z6])],[(0,[z0,z1,z3,z110,z4,z5,z6]),(0,[z9,z0,z1,z3,z111,z5,z6]),(0,[z0,z1,z3,z112,z5,z70,z6])],[(0,[z113,z0,z1,z3,z112,z5,z6]),(0,[z18,z0,z114,z1,z4,z5,z6]),(0,[z0,z1,z115,z4,z17,z5,z6])]],
   [[(0,[z0,z1,z116,z3,z4,z5,z6]),(0,[z113,z0,z1,z3,z26,z5,z6]),(0,[z0,z1,z3,z4,z117,z5,z6]),(0,[z118,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z119,z5,z6]),(0,[z0,z1,z120,z4,z5,z6,z121]),(0,[z0,z1,z3,z122,z4,z5,z6])],[(0,[z123,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z124,z5,z6]),(0,[z0,z1,z3,z4,z5,z125,z6]),(0,[z0,z1,z3,z4,z5,z126,z6]),(0,[z0,z107,z1,z3,z5,z108,z6])],[(0,[z127,z0,z1,z3,z4,z128,z6]),(1,[z0,z1,z129,z4,z5,z6]),(0,[z0,z1,z3,z130,z4,z5,z6]),(0,[z0,z1,z3,z4,z131,z5,z6])],[(0,[z0,z1,z132,z3,z4,z5,z6]),(0,[z27,z0,z1,z3,z133,z5,z6]),(0,[z134,z18,z0,z1,z4,z5,z6]),(0,[z0,z1,z3,z4,z135,z5,z6])],[(0,[z136,z0,z3,z30,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z6,z137]),(0,[z127,z1,z3,z4,z87,z5,z6]),(0,[z0,z29,z1,z57,z3,z5,z6]),(0,[z0,z1,z138,z3,z4,z5,z6]),(0,[z18,z0,z1,z105,z4,z5,z6]),(0,[z0,z114,z1,z4,z17,z5,z6]),(0,[z0,z1,z3,z4,z5,z139,z6]),(0,[z0,z1,z3,z4,z140,z5,z6])],[(0,[z0,z1,z141,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z28,z5,z6]),(0,[z101,z0,z1,z4,z17,z5,z6]),(0,[z0,z1,z4,z17,z44,z5,z6]),(0,[z0,z1,z3,z112,z5,z6,z104]),(0,[z0,z1,z3,z4,z44,z5,z108])],[(1,[z142,z0,z3,z4,z5,z6]),(0,[z0,z1,z3,z133,z4,z5,z6]),(0,[z143,z0,z1,z3,z144,z4,z5])],[(0,[z0,z1,z3,z4,z145,z5,z6]),(0,[z0,z1,z146,z3,z4,z5,z6]),(0,[z147,z0,z1,z3,z4,z5,z6])]],
   [[(0,[z136,z0,z3,z4,z51,z5,z6]),(0,[z148,z0,z1,z3,z4,z5,z6])],[(0,[z0,z1,z3,z4,z5,z149,z104]),(0,[z0,z1,z3,z4,z5,z6,z150]),(0,[z151,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z4,z17,z5,z6,z152]),(0,[z0,z1,z3,z153,z4,z5,z6]),(0,[z0,z107,z1,z3,z4,z5,z6])],[(0,[z24,z0,z1,z35,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z154,z6]),(0,[z0,z1,z155,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z11,z6]),(0,[z0,z1,z3,z4,z156,z5,z6]),(1,[z0,z114,z1,z4,z5,z157]),(0,[z0,z1,z4,z22,z34,z5,z6])],[(0,[z0,z1,z3,z158,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z6,z159]),(0,[z148,z0,z1,z4,z17,z5,z6])],[(0,[z50,z136,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z160,z6]),(0,[z161,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z162,z4,z5,z6]),(0,[z0,z1,z3,z4,z163,z5,z6]),(0,[z0,z1,z64,z4,z17,z5,z6]),(1,[z0,z1,z3,z164,z5,z6]),(1,[z0,z1,z165,z3,z5,z6])],[(0,[z50,z0,z73,z3,z4,z5,z6]),(0,[z113,z0,z1,z3,z166,z5,z6]),(0,[z167,z0,z1,z3,z4,z5,z6]),(0,[z18,z0,z53,z1,z4,z5,z6])],[(0,[z168,z0,z1,z3,z4,z5,z6]),(0,[z169,z0,z1,z3,z4,z5,z6]),(0,[z0,z53,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z6,z170]),(0,[z0,z1,z4,z68,z17,z5,z6]),(0,[z18,z0,z1,z89,z4,z5,z6]),(0,[z0,z1,z3,z171,z4,z5,z6])],[(1,[z0,z1,z4,z172,z5,z6]),(0,[z0,z29,z1,z3,z111,z5,z6]),(0,[z0,z1,z3,z4,z5,z6,z173]),(0,[z0,z1,z4,z17,z5,z70,z6]),(0,[z174,z0,z1,z3,z4,z5,z6])]],
   [[(0,[z113,z18,z0,z1,z4,z5,z6]),(0,[z0,z1,z3,z4,z175,z5,z6]),(0,[z0,z1,z3,z4,z5,z6,z176])],[(0,[z0,z1,z177,z3,z5,z128,z6]),(0,[z18,z0,z1,z4,z5,z6,z88]),(0,[z9,z0,z3,z30,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z178,z6]),(0,[z0,z1,z3,z4,z179,z5,z6]),(0,[z0,z180,z1,z3,z4,z5,z6])],[(0,[z181,z0,z1,z3,z4,z5,z6]),(0,[z182,z0,z1,z3,z4,z5,z6]),(0,[z40,z0,z1,z3,z4,z5,z6]),(0,[z27,z1,z3,z4,z5,z6,z88]),(0,[z0,z52,z1,z3,z4,z5,z11]),(0,[z18,z0,z1,z4,z5,z157,z6])],[(0,[z43,z136,z0,z3,z4,z5,z6]),(0,[z0,z1,z3,z183,z4,z5,z6]),(0,[z0,z184,z1,z3,z4,z5,z6]),(0,[z0,z1,z185,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z186,z6]),(0,[z43,z0,z1,z3,z4,z51,z6]),(0,[z0,z1,z3,z4,z187,z5,z6]),(0,[z188,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z99,z4,z17,z5,z6]),(0,[z0,z107,z1,z57,z3,z5,z6])],[(0,[z40,z0,z1,z82,z4,z5,z6]),(0,[z0,z1,z3,z4,z189,z5,z6]),(0,[z0,z190,z1,z3,z4,z5,z6])],[(0,[z0,z3,z191,z4,z26,z5,z6]),(1,[z18,z0,z1,z105,z4,z6]),(0,[z0,z1,z3,z4,z5,z6,z152])],[(0,[z0,z1,z192,z3,z4,z5,z6]),(0,[z0,z1,z193,z3,z4,z5,z6]),(0,[z0,z1,z4,z17,z5,z6,z104])],[(0,[z194,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z64,z4,z68,z5,z6]),(0,[z18,z0,z1,z4,z195,z5,z6]),(0,[z0,z196,z1,z3,z4,z5,z6])]],
   [[(0,[z0,z1,z82,z3,z4,z5,z6]),(1,[z36,z1,z3,z26,z5,z6]),(0,[z18,z0,z1,z4,z5,z6,z197])],[(0,[z50,z92,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z44,z6,z121])],[(0,[z0,z1,z3,z4,z5,z198,z6]),(0,[z0,z1,z3,z4,z5,z6,z199]),(0,[z0,z102,z1,z4,z17,z5,z6]),(0,[z0,z1,z3,z4,z5,z200,z6]),(0,[z0,z1,z3,z144,z4,z5,z104])],[(0,[z0,z1,z201,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z202,z5,z6]),(0,[z0,z1,z3,z4,z5,z6,z203]),(0,[z0,z1,z3,z204,z4,z5,z6]),(1,[z0,z1,z4,z5,z78,z6])],[(0,[z36,z0,z1,z3,z4,z5,z205]),(0,[z113,z1,z3,z166,z4,z5,z6]),(0,[z0,z1,z206,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z207,z5,z6])],[(0,[z18,z0,z1,z3,z4,z128,z6]),(0,[z0,z1,z208,z3,z4,z5,z6]),(0,[z0,z1,z209,z3,z4,z5,z6])],[(0,[z113,z36,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z210,z5,z6]),(0,[z0,z211,z1,z3,z4,z5,z6])],[(0,[z127,z0,z1,z3,z4,z5,z6]),(1,[z212,z0,z1,z3,z4,z6]),(0,[z18,z0,z1,z57,z3,z4,z6]),(0,[z213,z0,z1,z3,z4,z5,z6])]],
   [[(0,[z0,z1,z214,z3,z4,z5,z6]),(1,[z0,z1,z3,z215,z5,z6]),(0,[z134,z0,z1,z3,z4,z5,z6]),(0,[z216,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z6,z217]),(0,[z218,z0,z1,z3,z4,z5,z6])],[(0,[z0,z1,z3,z4,z5,z219,z6]),(0,[z0,z1,z3,z4,z5,z220,z128]),(0,[z0,z1,z221,z3,z4,z5,z6]),(0,[z21,z0,z94,z1,z3,z4,z5]),(0,[z0,z1,z222,z4,z5,z70,z6]),(0,[z21,z0,z1,z3,z4,z44,z6])],[(0,[z223,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z224,z5,z6]),(0,[z0,z1,z3,z4,z5,z225,z6]),(0,[z0,z1,z3,z4,z5,z226,z6])],[(0,[z227,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z90,z5,z6])],[(0,[z0,z1,z3,z26,z5,z6,z104]),(0,[z1,z3,z4,z87,z5,z128,z6]),(0,[z1,z3,z4,z5,z149,z6,z88]),(0,[z0,z1,z57,z3,z4,z5,z6])],[(0,[z0,z1,z228,z3,z4,z5,z6]),(0,[z0,z1,z229,z3,z4,z5,z6]),(0,[z43,z0,z1,z3,z4,z11,z6]),(0,[z0,z1,z3,z4,z5,z6,z230]),(0,[z231,z0,z1,z3,z4,z5,z6]),(0,[z18,z0,z1,z4,z112,z5,z6])],[(1,[z0,z1,z3,z4,z219,z6]),(0,[z18,z0,z1,z4,z26,z5,z6])],[(0,[z0,z1,z1,z3,z4,z5,z6]),(1,[z43,z0,z3,z4,z11,z6]),(0,[z18,z0,z1,z64,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z6,z232]),(0,[z0,z233,z1,z4,z17,z5,z6]),(0,[z234,z0,z1,z3,z4,z5,z6])]],
   [[(0,[z0,z1,z177,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z88,z104]),(0,[z101,z0,z235,z3,z4,z5,z6]),(0,[z0,z1,z236,z3,z4,z5,z6]),(0,[z0,z1,z3,z237,z4,z5,z6]),(0,[z0,z238,z1,z3,z4,z5,z6])],[(0,[z0,z1,z3,z239,z4,z5,z6]),(0,[z24,z0,z1,z16,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z240,z6]),(0,[z0,z1,z3,z241,z5,z11,z6]),(0,[z0,z31,z1,z115,z3,z4,z5]),(0,[z242,z0,z1,z3,z4,z5,z6])],[(0,[z243,z0,z1,z3,z4,z5,z6]),(0,[z18,z0,z1,z4,z5,z6,z121])],[(1,[z101,z0,z235,z4,z5,z6]),(0,[z0,z1,z3,z244,z4,z5,z6]),(0,[z0,z1,z3,z144,z5,z6,z104])],[(0,[z0,z1,z3,z245,z4,z5,z6]),(0,[z246,z0,z1,z3,z4,z5,z6]),(1,[z0,z1,z3,z75,z4,z5]),(0,[z18,z27,z0,z1,z4,z5,z6]),(0,[z0,z247,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z248,z6]),(0,[z0,z1,z3,z4,z5,z249,z6])],[(0,[z250,z0,z1,z3,z4,z5,z6]),(0,[z0,z251,z1,z3,z4,z5,z6]),(0,[z143,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z252,z4,z5,z6]),(1,[z0,z1,z120,z4,z5,z6])],[(0,[z60,z1,z82,z3,z4,z5,z6]),(0,[z0,z1,z3,z253,z4,z5,z6]),(1,[z0,z1,z254,z3,z4,z6]),(0,[z0,z1,z3,z4,z5,z255,z6]),(0,[z0,z1,z3,z4,z256,z5,z6]),(0,[z257,z0,z1,z3,z4,z5,z6])],[(0,[z9,z0,z1,z4,z17,z5,z6]),(0,[z0,z1,z3,z4,z258,z5,z6])]],
   [[(0,[z0,z1,z3,z4,z5,z259,z6]),(0,[z0,z1,z3,z3,z4,z5,z6]),(0,[z260,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z261,z6]),(0,[z0,z1,z3,z4,z5,z262,z6]),(0,[z18,z0,z1,z3,z4,z17,z6]),(1,[z18,z0,z1,z4,z263,z6]),(0,[z0,z1,z3,z4,z5,z6,z264])],[(0,[z27,z0,z1,z3,z4,z5,z6]),(0,[z0,z29,z3,z4,z111,z5,z6]),(0,[z0,z1,z3,z265,z4,z5,z6]),(0,[z266,z0,z1,z3,z4,z5,z6])],[(0,[z0,z1,z267,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z6,z268]),(0,[z0,z1,z3,z4,z5,z128,z6]),(0,[z269,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z270,z4,z5,z6]),(0,[z21,z0,z1,z3,z4,z5,z121])],[(0,[z0,z1,z3,z4,z5,z271,z6]),(0,[z0,z1,z272,z3,z4,z5,z6]),(0,[z0,z1,z3,z273,z4,z5,z6])],[(0,[z274,z0,z1,z3,z4,z5,z6]),(0,[z36,z0,z1,z4,z17,z5,z6]),(0,[z27,z0,z1,z4,z17,z5,z6]),(0,[z0,z1,z3,z4,z5,z275,z6])],[(0,[z0,z1,z276,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z277,z5,z6]),(0,[z0,z1,z16,z89,z4,z5,z6]),(0,[z0,z1,z4,z17,z5,z108,z6]),(0,[z0,z1,z105,z4,z278,z5,z6]),(0,[z0,z1,z3,z4,z279,z5,z6])],[(0,[z0,z1,z3,z4,z5,z280,z6]),(0,[z0,z281,z1,z3,z4,z5,z6]),(1,[z0,z1,z115,z4,z5,z152])],[(0,[z282,z0,z1,z3,z4,z5,z6]),(0,[z113,z0,z1,z57,z3,z5,z6]),(1,[z18,z0,z1,z4,z5,z6])]],
   [[(0,[z0,z1,z3,z4,z283,z5,z6]),(0,[z0,z1,z3,z4,z5,z284,z6]),(1,[z1,z285,z3,z4,z5,z6]),(0,[z0,z1,z253,z4,z17,z5,z6])],[(0,[z0,z1,z3,z4,z5,z286,z6])],[(0,[z0,z1,z3,z4,z5,z287,z6]),(0,[z0,z1,z3,z288,z4,z5,z6])],[(0,[z18,z0,z1,z35,z4,z5,z6]),(0,[z289,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z290,z6]),(0,[z0,z238,z1,z4,z22,z5,z6])],[(0,[z0,z1,z3,z4,z5,z291,z6]),(0,[z0,z292,z1,z3,z4,z5,z6]),(0,[z293,z0,z1,z3,z4,z5,z6])],[(0,[z0,z1,z3,z4,z5,z6,z294]),(0,[z0,z1,z3,z4,z295,z5,z6]),(0,[z0,z1,z4,z17,z5,z296,z6])],[(0,[z297,z0,z1,z3,z4,z5,z6]),(0,[z298,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z299,z6]),(0,[z0,z1,z3,z105,z4,z112,z6])],[(0,[z24,z40,z1,z3,z4,z5,z6]),(0,[z300,z1,z3,z253,z4,z5,z6]),(1,[z0,z1,z301,z4,z5,z6]),(0,[z302,z18,z0,z1,z4,z5,z6]),(0,[z0,z1,z99,z3,z4,z44,z6])]],
   [[(0,[z0,z1,z3,z303,z4,z5,z6]),(0,[z127,z0,z1,z3,z105,z4,z6]),(0,[z0,z1,z3,z4,z304,z5,z6]),(0,[z0,z29,z1,z4,z17,z5,z6]),(0,[z0,z94,z114,z1,z3,z4,z5])],[(0,[z18,z0,z1,z3,z4,z87,z6]),(0,[z0,z1,z3,z4,z5,z305,z6]),(0,[z306,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z285,z3,z4,z5,z6]),(0,[z0,z1,z307,z3,z4,z5,z6]),(0,[z0,z1,z4,z17,z5,z11,z6]),(0,[z0,z1,z3,z4,z5,z6,z308]),(0,[z0,z1,z3,z4,z5,z108,z6])],[(0,[z0,z1,z3,z4,z309,z5,z6]),(0,[z92,z0,z1,z4,z17,z5,z6]),(1,[z310,z1,z3,z4,z5,z6]),(0,[z0,z1,z80,z3,z4,z68,z6])],[(0,[z0,z1,z3,z4,z311,z5,z6]),(0,[z312,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z313,z4,z5,z6]),(0,[z0,z1,z3,z4,z22,z5,z6])],[(0,[z314,z0,z1,z3,z4,z5,z6])],[(0,[z127,z0,z1,z183,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z315,z6]),(0,[z316,z0,z1,z3,z4,z5,z6])],[(0,[z0,z1,z3,z4,z317,z5,z6]),(0,[z0,z1,z3,z105,z112,z5,z6]),(0,[z318,z0,z1,z3,z4,z5,z6])],[(0,[z0,z1,z3,z319,z4,z5,z6]),(0,[z320,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z321,z6]),(0,[z0,z1,z322,z3,z4,z5,z6])]],
   [[],[(0,[z0,z1,z3,z323,z4,z5,z6]),(0,[z0,z1,z3,z4,z4,z5,z6]),(0,[z0,z324,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z325,z4,z5,z6]),(0,[z0,z1,z105,z4,z17,z5,z6]),(0,[z0,z1,z3,z4,z5,z296,z6]),(1,[z0,z1,z3,z4,z44,z121])],[],[(0,[z0,z1,z3,z4,z5,z326,z6]),(0,[z0,z1,z63,z3,z4,z5,z6]),(0,[z327,z0,z1,z3,z4,z5,z6]),(0,[z0,z328,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z329,z4,z5,z6]),(0,[z0,z1,z3,z4,z22,z6,z121])],[(0,[z24,z0,z1,z3,z4,z5,z6]),(0,[z0,z330,z1,z3,z4,z5,z6]),(0,[z0,z1,z4,z172,z5,z128,z6]),(1,[z0,z1,z3,z4,z5,z46]),(0,[z0,z1,z3,z4,z5,z331,z6])],[(1,[z0,z1,z177,z3,z5,z6]),(0,[z332,z0,z1,z3,z4,z5,z6]),(0,[z43,z18,z0,z1,z4,z5,z6]),(0,[z0,z333,z1,z3,z4,z5,z6]),(0,[z0,z1,z4,z38,z17,z5,z6]),(0,[z0,z1,z3,z4,z5,z334,z6])],[(0,[z0,z1,z3,z4,z5,z6,z335]),(0,[z24,z0,z1,z82,z4,z5,z6]),(0,[z0,z336,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z337,z5,z6]),(1,[z0,z1,z4,z10,z5,z6]),(0,[z0,z1,z3,z4,z5,z338,z6]),(0,[z339,z18,z0,z1,z4,z5,z6])],[(0,[z0,z1,z3,z4,z340,z5,z6]),(0,[z0,z1,z3,z30,z4,z5,z6]),(0,[z0,z1,z341,z3,z4,z5,z6]),(0,[z0,z107,z1,z4,z17,z5,z6])]],
   [[(0,[z0,z1,z3,z4,z5,z342,z6]),(0,[z18,z136,z0,z1,z4,z5,z6]),(1,[z0,z52,z1,z3,z4,z5]),(0,[z343,z0,z1,z3,z4,z5,z6])],[(0,[z0,z1,z3,z4,z5,z262,z11]),(0,[z0,z1,z89,z3,z4,z5,z6]),(0,[z0,z1,z4,z17,z5,z200,z6]),(0,[z0,z1,z3,z344,z4,z5,z6]),(0,[z345,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z44,z5,z121])],[(0,[z0,z1,z3,z4,z346,z5,z6]),(0,[z0,z1,z3,z347,z4,z5,z6]),(1,[z348,z0,z1,z3,z4,z5]),(0,[z18,z127,z0,z1,z4,z5,z6]),(1,[z0,z1,z80,z3,z4,z6]),(0,[z161,z0,z1,z4,z17,z5,z6]),(0,[z0,z1,z3,z144,z4,z5,z6])],[(1,[z0,z1,z3,z28,z5,z6]),(0,[z0,z1,z3,z4,z5,z349,z6]),(0,[z0,z1,z3,z4,z51,z5,z6]),(0,[z0,z94,z1,z3,z4,z5,z6]),(0,[z0,z114,z1,z4,z5,z157,z6]),(0,[z0,z1,z120,z3,z4,z5,z6])],[(0,[z0,z1,z3,z191,z4,z5,z6]),(0,[z0,z1,z3,z350,z4,z5,z6]),(0,[z0,z53,z1,z4,z17,z5,z6]),(1,[z0,z1,z99,z4,z17,z6])],[(0,[z0,z351,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z352,z5,z6]),(0,[z174,z0,z1,z4,z17,z5,z6])],[(0,[z0,z1,z3,z4,z5,z6,z353]),(0,[z0,z1,z354,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z355,z5,z6])],[(0,[z356,z0,z1,z3,z4,z5,z6]),(0,[z0,z94,z31,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z357,z5,z6]),(0,[z0,z358,z1,z3,z4,z5,z6]),(0,[z0,z359,z1,z3,z4,z5,z6]),(0,[z0,z1,z4,z117,z17,z5,z6])]],
   [[(0,[z40,z0,z1,z4,z17,z5,z6])],[(0,[z43,z0,z1,z99,z3,z4,z6])],[(1,[z0,z360,z1,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z6,z361]),(0,[z0,z1,z3,z362,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z6,z6]),(0,[z18,z0,z1,z16,z4,z5,z6])],[(0,[z18,z0,z1,z3,z105,z4,z6]),(0,[z0,z1,z363,z3,z4,z5,z6]),(0,[z0,z364,z1,z3,z4,z5,z6])],[(0,[z365,z0,z1,z3,z4,z5,z6]),(0,[z302,z0,z1,z3,z4,z5,z6]),(0,[z0,z366,z1,z3,z4,z5,z6])],[(0,[z367,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z6,z368]),(0,[z369,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z6,z370]),(0,[z0,z1,z3,z4,z5,z371,z6])],[(0,[z0,z1,z82,z4,z17,z5,z6]),(0,[z0,z1,z3,z4,z111,z5,z6]),(0,[z372,z18,z0,z1,z4,z5,z6]),(0,[z18,z0,z1,z4,z44,z5,z6])],[(0,[z0,z1,z3,z4,z373,z5,z6]),(0,[z101,z18,z0,z1,z4,z5,z6]),(1,[z18,z0,z53,z1,z4,z6]),(0,[z0,z1,z374,z3,z4,z5,z6])]],
   [[(0,[z40,z1,z3,z35,z4,z5,z6]),(0,[z0,z1,z375,z3,z4,z5,z6]),(0,[z18,z18,z0,z1,z4,z5,z6]),(0,[z0,z1,z4,z17,z5,z6,z376])],[(0,[z0,z1,z3,z4,z377,z5,z6]),(0,[z0,z1,z378,z3,z4,z5,z6]),(0,[z0,z1,z97,z3,z4,z5,z6])],[(0,[z0,z379,z1,z3,z4,z5,z6]),(0,[z0,z1,z30,z4,z17,z5,z6]),(0,[z18,z0,z1,z4,z5,z6,z152]),(0,[z380,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z278,z5,z6])],[(0,[z0,z1,z3,z4,z5,z381,z6]),(0,[z0,z1,z3,z4,z382,z5,z6]),(1,[z0,z53,z3,z4,z51,z6]),(0,[z0,z383,z1,z3,z4,z5,z6])],[(0,[z384,z0,z1,z3,z4,z5,z6]),(1,[z0,z94,z3,z4,z5,z95]),(0,[z385,z0,z1,z3,z4,z5,z6]),(1,[z0,z1,z3,z105,z112,z6])],[(0,[z50,z18,z0,z1,z4,z5,z6]),(0,[z127,z0,z1,z4,z17,z5,z6]),(0,[z386,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z6,z387])],[(0,[z50,z0,z29,z3,z4,z5,z6]),(1,[z113,z1,z3,z166,z5,z6]),(0,[z0,z388,z1,z3,z253,z4,z5]),(0,[z0,z1,z3,z4,z5,z6,z389]),(0,[z0,z1,z3,z4,z5,z390,z6]),(1,[z18,z0,z1,z4,z22,z6]),(0,[z0,z391,z1,z3,z4,z5,z6]),(0,[z0,z1,z392,z105,z4,z5,z6])],[(0,[z50,z1,z3,z4,z87,z5,z6]),(0,[z136,z0,z73,z3,z4,z5,z6]),(1,[z27,z1,z3,z4,z5,z88]),(0,[z143,z21,z0,z1,z3,z4,z5]),(0,[z0,z1,z3,z4,z393,z5,z6]),(0,[z0,z1,z272,z3,z253,z5,z6]),(0,[z0,z1,z394,z3,z4,z5,z6]),(0,[z0,z1,z165,z3,z22,z5,z6])]],
   [[(0,[z0,z1,z3,z166,z5,z6,z104]),(0,[z143,z0,z1,z3,z4,z44,z5]),(0,[z18,z0,z1,z4,z5,z70,z6]),(0,[z0,z1,z395,z3,z4,z5,z6])],[(0,[z0,z1,z3,z396,z4,z5,z6]),(0,[z0,z1,z4,z17,z5,z128,z6]),(0,[z0,z397,z1,z3,z4,z5,z6]),(1,[z0,z1,z3,z133,z5,z6]),(0,[z0,z1,z3,z4,z398,z5,z6]),(0,[z0,z1,z3,z4,z5,z399,z6]),(0,[z0,z1,z3,z4,z5,z400,z6]),(0,[z0,z1,z3,z4,z5,z401,z6])],[(0,[z402,z0,z1,z3,z4,z5,z6]),(0,[z1,z82,z3,z35,z4,z5,z6]),(0,[z403,z0,z1,z3,z4,z5,z6]),(1,[z0,z3,z4,z5,z84,z6]),(0,[z0,z404,z1,z3,z4,z5,z6]),(0,[z43,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z6,z405]),(0,[z0,z1,z57,z4,z17,z5,z6]),(0,[z0,z1,z4,z17,z17,z5,z6]),(0,[z0,z1,z3,z4,z406,z5,z6]),(0,[z0,z1,z57,z3,z105,z5,z6]),(0,[z0,z1,z57,z3,z4,z70,z6])],[(0,[z0,z407,z1,z3,z4,z5,z6]),(0,[z339,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z408,z6])],[(0,[z0,z1,z3,z4,z5,z409,z6]),(0,[z27,z0,z1,z3,z4,z44,z5]),(0,[z18,z0,z107,z1,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z6,z376]),(0,[z0,z1,z3,z105,z4,z5,z46])],[(0,[z0,z1,z99,z3,z4,z128,z6]),(0,[z0,z410,z1,z3,z4,z5,z6]),(0,[z411,z0,z1,z3,z4,z5,z6]),(1,[z0,z1,z412,z3,z5,z6]),(0,[z0,z1,z3,z4,z5,z413,z6]),(0,[z0,z1,z165,z3,z4,z5,z6])],[(0,[z0,z1,z3,z414,z4,z5,z6]),(0,[z0,z1,z3,z415,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z416,z6]),(0,[z417,z0,z1,z3,z4,z5,z6])],[(0,[z0,z1,z3,z418,z4,z5,z6]),(0,[z1,z3,z166,z4,z26,z5,z6]),(1,[z0,z1,z419,z3,z4,z6]),(1,[z0,z1,z3,z303,z4,z6]),(0,[z0,z3,z4,z51,z5,z11,z6]),(0,[z0,z1,z3,z4,z5,z420,z6]),(0,[z18,z0,z1,z4,z5,z6,z104]),(0,[z421,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z422,z6])]],
   [[(0,[z423,z0,z1,z3,z4,z5,z6]),(0,[z113,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z424,z3,z4,z5,z6]),(0,[z425,z18,z0,z1,z4,z5,z6])],[(0,[z426,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z427,z3,z4,z5,z6])],[(0,[z348,z0,z1,z3,z4,z5,z6]),(0,[z0,z428,z1,z3,z4,z5,z6]),(0,[z0,z1,z4,z357,z17,z5,z6])],[(0,[z143,z0,z1,z4,z17,z5,z6]),(1,[z9,z0,z3,z30,z5,z6]),(0,[z429,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z430,z5,z6]),(0,[z0,z1,z431,z3,z4,z5,z6])],[(0,[z0,z1,z3,z4,z432,z5,z6]),(0,[z18,z36,z0,z1,z4,z5,z6]),(0,[z433,z0,z1,z3,z4,z5,z6]),(0,[z0,z53,z1,z3,z4,z51,z6]),(0,[z0,z1,z3,z434,z4,z5,z6]),(0,[z0,z1,z115,z3,z4,z5,z152])],[(0,[z0,z1,z307,z3,z253,z5,z6]),(1,[z0,z1,z209,z3,z4,z5]),(0,[z0,z1,z235,z4,z5,z6,z152]),(0,[z0,z1,z4,z17,z5,z32,z6]),(0,[z0,z1,z435,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z436,z6]),(0,[z0,z1,z437,z3,z4,z5,z6])],[(0,[z0,z1,z3,z4,z17,z5,z6]),(0,[z18,z0,z1,z3,z4,z263,z6]),(0,[z0,z438,z1,z3,z4,z5,z6])],[(0,[z0,z1,z3,z439,z4,z5,z6]),(0,[z440,z0,z1,z3,z4,z5,z6]),(0,[z441,z0,z1,z3,z4,z5,z6]),(0,[z442,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z443,z5,z6]),(0,[z21,z0,z1,z3,z4,z5,z104]),(0,[z0,z1,z3,z444,z4,z5,z6])]],
   [[(0,[z0,z1,z4,z17,z5,z149,z6]),(0,[z0,z1,z3,z4,z445,z5,z6]),(0,[z9,z0,z1,z3,z112,z5,z6]),(1,[z0,z1,z89,z64,z5,z6])],[(0,[z0,z446,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z447,z6]),(0,[z0,z1,z448,z3,z4,z5,z6]),(0,[z0,z1,z449,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z450,z6]),(0,[z0,z3,z30,z4,z111,z5,z6]),(0,[z0,z1,z451,z4,z5,z11,z6]),(0,[z0,z452,z1,z3,z4,z5,z6]),(0,[z0,z114,z1,z3,z4,z5,z152]),(0,[z0,z1,z222,z3,z4,z5,z6])],[(0,[z0,z1,z3,z4,z5,z453,z6]),(1,[z0,z454,z1,z3,z4,z5]),(1,[z0,z1,z183,z4,z5,z6]),(1,[z0,z1,z54,z4,z5,z6])],[(0,[z372,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z455,z4,z5,z6]),(0,[z456,z0,z1,z3,z4,z5,z6]),(0,[z18,z0,z1,z253,z4,z5,z6]),(0,[z0,z1,z3,z4,z457,z5,z6]),(0,[z0,z458,z1,z3,z4,z5,z6])],[(0,[z459,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z419,z3,z4,z5,z6]),(0,[z0,z1,z3,z460,z4,z5,z6]),(0,[z0,z461,z1,z3,z4,z5,z6]),(0,[z0,z1,z462,z3,z4,z5,z6]),(0,[z0,z463,z1,z3,z4,z5,z6])],[(0,[z136,z0,z29,z3,z4,z5,z6]),(0,[z36,z0,z1,z3,z112,z5,z6]),(0,[z0,z53,z3,z4,z51,z5,z6]),(0,[z0,z464,z1,z3,z4,z5,z6]),(0,[z18,z0,z1,z57,z4,z5,z6]),(0,[z18,z0,z1,z3,z4,z5,z6]),(0,[z465,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z466,z6])],[(0,[z36,z0,z1,z3,z26,z5,z6]),(0,[z0,z1,z3,z467,z4,z5,z6]),(0,[z0,z1,z3,z4,z468,z5,z6]),(0,[z0,z1,z469,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z22,z44,z5])],[(0,[z18,z0,z1,z4,z5,z128,z6]),(0,[z470,z18,z0,z1,z4,z5,z6]),(0,[z0,z1,z4,z17,z5,z263,z6]),(0,[z0,z1,z3,z4,z5,z471,z6])]],
   [[(0,[z0,z1,z472,z3,z4,z5,z6]),(0,[z0,z1,z99,z3,z4,z17,z6])],[(0,[z0,z1,z3,z4,z5,z32,z6]),(0,[z0,z1,z4,z17,z5,z6,z95]),(0,[z0,z1,z3,z4,z68,z5,z6]),(0,[z0,z107,z1,z3,z144,z5,z6])],[(0,[z50,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z473,z4,z5,z6]),(0,[z0,z1,z3,z4,z474,z5,z6]),(0,[z475,z0,z1,z3,z4,z5,z6])],[(0,[z0,z1,z476,z3,z4,z5,z6]),(0,[z0,z360,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z477,z6]),(0,[z0,z1,z478,z3,z4,z5,z6])],[(0,[z0,z1,z3,z4,z5,z479,z6]),(0,[z0,z1,z3,z4,z5,z149,z6]),(0,[z0,z480,z1,z3,z4,z5,z6]),(0,[z9,z0,z1,z89,z3,z5,z6]),(0,[z18,z0,z94,z1,z4,z5,z6]),(0,[z0,z31,z114,z1,z3,z4,z5]),(0,[z0,z1,z3,z481,z4,z5,z6]),(1,[z0,z107,z1,z3,z5,z108])],[(0,[z0,z1,z3,z4,z87,z5,z6]),(0,[z0,z360,z1,z4,z5,z128,z6])],[(0,[z0,z1,z3,z4,z482,z5,z6]),(0,[z0,z53,z1,z3,z4,z11,z6]),(0,[z0,z483,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z34,z5,z6])],[(0,[z143,z0,z107,z1,z3,z4,z5]),(0,[z0,z1,z3,z484,z4,z5,z6]),(0,[z0,z1,z485,z3,z4,z5,z6])]],
   [[(0,[z0,z1,z3,z4,z5,z6,z205])],[(0,[z0,z1,z486,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z487,z6]),(0,[z0,z1,z488,z3,z4,z5,z6]),(1,[z0,z1,z307,z3,z5,z6]),(0,[z0,z1,z89,z3,z68,z5,z6]),(0,[z0,z1,z489,z3,z4,z5,z6]),(0,[z0,z1,z3,z144,z4,z5,z108])],[(0,[z0,z490,z3,z4,z26,z5,z6]),(0,[z0,z1,z3,z4,z5,z6,z491]),(0,[z0,z1,z4,z17,z51,z5,z6]),(0,[z0,z1,z492,z3,z4,z5,z6])],[(1,[z40,z1,z35,z4,z5,z6]),(0,[z36,z0,z1,z3,z166,z5,z6]),(1,[z92,z1,z3,z4,z128,z6]),(0,[z27,z0,z107,z1,z3,z4,z5]),(0,[z18,z0,z29,z1,z4,z5,z6]),(0,[z0,z1,z493,z3,z4,z5,z6]),(0,[z21,z0,z31,z1,z3,z4,z5]),(0,[z0,z1,z3,z4,z5,z263,z6]),(0,[z316,z0,z1,z4,z17,z5,z6]),(0,[z0,z1,z3,z4,z5,z494,z6]),(0,[z0,z1,z3,z4,z495,z5,z6]),(0,[z0,z1,z3,z4,z496,z5,z6])],[(0,[z18,z0,z1,z73,z4,z5,z6]),(0,[z0,z94,z1,z497,z4,z5,z6])],[(0,[z425,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z498,z3,z4,z5,z6]),(1,[z0,z1,z497,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z6,z95]),(0,[z0,z1,z3,z4,z156,z6,z152]),(1,[z0,z1,z222,z4,z5,z6])],[(0,[z92,z1,z3,z4,z5,z128,z6]),(0,[z0,z388,z1,z3,z4,z5,z6]),(1,[z0,z1,z3,z4,z5,z262]),(0,[z0,z499,z1,z3,z4,z5,z6]),(0,[z18,z0,z1,z4,z5,z108,z6]),(0,[z0,z1,z4,z5,z157,z6,z152])],[(0,[z0,z1,z3,z500,z4,z5,z6]),(0,[z0,z1,z3,z166,z4,z5,z6]),(0,[z0,z1,z3,z4,z501,z5,z6]),(0,[z0,z1,z3,z502,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z6,z503]),(0,[z0,z235,z3,z253,z4,z5,z6]),(0,[z0,z1,z3,z4,z504,z5,z6]),(0,[z0,z1,z3,z4,z317,z68,z6]),(0,[z0,z1,z4,z505,z17,z5,z6])]],
   [[(0,[z0,z1,z3,z4,z5,z506,z6]),(0,[z0,z1,z3,z507,z4,z5,z6]),(0,[z0,z1,z235,z3,z4,z5,z6]),(1,[z0,z102,z253,z4,z5,z6]),(1,[z0,z29,z3,z111,z5,z6]),(0,[z43,z0,z3,z4,z5,z11,z6]),(0,[z0,z1,z3,z4,z241,z5,z6]),(0,[z18,z0,z1,z4,z22,z5,z6]),(0,[z0,z1,z3,z508,z4,z5,z6])],[(0,[z509,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z99,z3,z4,z87,z6]),(0,[z0,z1,z3,z4,z5,z510,z6]),(0,[z511,z0,z1,z3,z4,z5,z6]),(1,[z0,z1,z3,z4,z406,z6]),(0,[z0,z1,z3,z4,z512,z5,z6])],[(0,[z0,z1,z513,z3,z4,z5,z6]),(0,[z0,z514,z1,z3,z4,z5,z6]),(0,[z24,z0,z1,z4,z17,z5,z6]),(0,[z0,z1,z3,z4,z515,z5,z6]),(0,[z0,z1,z3,z4,z5,z5,z6]),(0,[z0,z516,z1,z3,z4,z5,z6]),(0,[z0,z1,z412,z3,z5,z11,z6]),(0,[z21,z18,z0,z1,z4,z5,z6])],[(0,[z0,z1,z3,z4,z517,z5,z6]),(0,[z143,z27,z1,z3,z4,z5,z6]),(0,[z212,z0,z1,z3,z253,z4,z6]),(0,[z0,z1,z3,z518,z4,z5,z6])],[(0,[z50,z1,z73,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z519,z6]),(0,[z520,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z521,z4,z5,z6]),(0,[z310,z1,z3,z4,z5,z11,z6]),(1,[z0,z1,z3,z144,z5,z104])],[(0,[z0,z29,z1,z89,z3,z5,z6])],[(0,[z522,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z6,z523]),(0,[z0,z1,z3,z4,z5,z524,z6]),(0,[z0,z1,z525,z3,z4,z5,z6]),(0,[z0,z1,z526,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z44,z5,z104]),(0,[z0,z1,z527,z3,z4,z5,z6])],[(1,[z0,z1,z3,z4,z5,z6]),(0,[z528,z0,z1,z3,z4,z5,z6]),(1,[z0,z1,z3,z4,z5,z37]),(0,[z143,z0,z1,z3,z4,z5,z88]),(0,[z0,z31,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z529,z5,z6]),(0,[z0,z1,z89,z4,z17,z5,z6])]],
   [[(0,[z142,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z530,z5,z6]),(0,[z0,z1,z129,z3,z4,z5,z6]),(0,[z0,z1,z497,z3,z4,z5,z6]),(0,[z0,z107,z1,z3,z112,z5,z6]),(0,[z0,z1,z3,z5,z108,z6,z104])],[(0,[z136,z0,z1,z3,z4,z5,z6]),(0,[z531,z0,z1,z3,z4,z5,z6]),(0,[z0,z107,z1,z3,z26,z5,z6]),(0,[z0,z1,z3,z4,z5,z6,z532]),(0,[z0,z94,z1,z4,z17,z5,z6]),(0,[z0,z1,z3,z533,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z534,z6])],[(0,[z50,z43,z0,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z505,z5,z6]),(0,[z0,z535,z1,z3,z4,z5,z6]),(0,[z18,z0,z1,z4,z5,z11,z6])],[(0,[z60,z1,z3,z4,z87,z5,z6]),(0,[z27,z0,z1,z3,z4,z5,z88]),(0,[z0,z1,z3,z536,z4,z5,z6])],[(0,[z0,z1,z35,z4,z17,z5,z6]),(0,[z0,z1,z3,z4,z5,z6,z537]),(0,[z0,z1,z419,z3,z4,z26,z6]),(0,[z92,z0,z1,z3,z4,z128,z6]),(0,[z0,z1,z3,z4,z538,z5,z6]),(0,[z18,z0,z1,z30,z4,z5,z6]),(0,[z470,z0,z1,z3,z4,z5,z6])],[(0,[z539,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z540,z5,z6])],[(0,[z541,z0,z1,z3,z4,z5,z6]),(0,[z92,z0,z1,z57,z3,z4,z6]),(0,[z0,z1,z115,z4,z5,z6,z152])],[(0,[z542,z0,z1,z3,z4,z5,z6]),(1,[z0,z388,z1,z3,z4,z5]),(0,[z0,z1,z451,z3,z4,z5,z6]),(0,[z0,z1,z3,z543,z4,z5,z6]),(0,[z0,z1,z544,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z545,z5,z6]),(1,[z0,z238,z1,z4,z5,z6])]],
   [[(0,[z0,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z546,z6])],[(0,[z0,z1,z3,z4,z5,z547,z6]),(0,[z0,z1,z3,z4,z5,z6,z548]),(0,[z0,z1,z89,z3,z64,z5,z6]),(0,[z549,z0,z1,z3,z4,z5,z6])],[(0,[z0,z1,z3,z550,z4,z5,z6]),(0,[z0,z1,z3,z551,z4,z5,z6]),(0,[z0,z114,z1,z115,z4,z5,z6]),(0,[z0,z1,z552,z3,z4,z5,z6]),(1,[z0,z1,z3,z4,z5,z387])],[(0,[z0,z1,z3,z4,z5,z553,z6]),(0,[z0,z1,z3,z4,z5,z554,z6]),(0,[z0,z1,z3,z303,z4,z26,z6]),(0,[z142,z0,z3,z4,z5,z128,z6]),(0,[z555,z0,z1,z3,z4,z5,z6])],[(0,[z0,z1,z3,z4,z5,z556,z6]),(0,[z0,z1,z16,z3,z4,z5,z6]),(0,[z0,z557,z1,z3,z4,z5,z6]),(0,[z18,z0,z1,z115,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z6,z558]),(0,[z0,z559,z1,z3,z4,z5,z6]),(0,[z560,z0,z1,z3,z4,z5,z6])],[(0,[z0,z1,z3,z561,z4,z5,z6])],[(0,[z0,z1,z3,z4,z5,z562,z6]),(0,[z0,z107,z1,z3,z166,z5,z6]),(0,[z0,z1,z3,z4,z563,z5,z6])],[(0,[z0,z1,z3,z564,z4,z5,z6]),(0,[z0,z565,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z566,z5,z6]),(0,[z0,z1,z254,z3,z253,z4,z6]),(0,[z0,z1,z3,z567,z4,z5,z6]),(0,[z0,z568,z1,z3,z4,z5,z6])]],
   [[(0,[z0,z1,z3,z4,z172,z5,z6]),(0,[z0,z1,z3,z569,z4,z5,z6]),(0,[z0,z1,z3,z4,z570,z5,z6])],[(0,[z571,z0,z1,z3,z4,z5,z6]),(0,[z0,z94,z1,z3,z4,z5,z32]),(0,[z18,z0,z333,z1,z4,z5,z6]),(1,[z18,z0,z1,z4,z44,z6])],[(0,[z50,z0,z3,z30,z4,z5,z6]),(0,[z572,z0,z1,z3,z4,z5,z6]),(0,[z136,z60,z1,z3,z4,z5,z6]),(0,[z0,z1,z573,z3,z4,z5,z6]),(0,[z24,z0,z1,z3,z4,z67,z6]),(0,[z0,z1,z574,z3,z4,z5,z6]),(0,[z0,z1,z115,z3,z4,z5,z157]),(0,[z0,z1,z3,z4,z406,z6,z152])],[(0,[z0,z1,z3,z4,z5,z575,z6]),(0,[z0,z1,z3,z4,z5,z108,z88]),(0,[z18,z0,z1,z4,z111,z5,z6]),(0,[z18,z0,z31,z1,z4,z5,z6]),(0,[z576,z0,z1,z3,z4,z5,z6]),(1,[z18,z0,z1,z57,z4,z6]),(0,[z0,z1,z99,z3,z105,z4,z6]),(0,[z0,z1,z57,z3,z4,z112,z6]),(0,[z0,z577,z1,z3,z4,z5,z6])],[(0,[z143,z0,z1,z3,z4,z5,z149]),(1,[z0,z1,z16,z68,z5,z6]),(0,[z18,z0,z1,z3,z4,z22,z6]),(1,[z0,z1,z3,z4,z156,z6])],[(0,[z1,z285,z3,z253,z4,z5,z6]),(0,[z0,z1,z4,z111,z17,z5,z6]),(0,[z0,z1,z3,z4,z5,z578,z6])],[(0,[z579,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z580,z6])],[(0,[z18,z0,z53,z1,z3,z4,z6]),(0,[z0,z1,z3,z98,z4,z5,z6]),(0,[z0,z114,z1,z3,z4,z5,z157]),(0,[z21,z0,z1,z3,z4,z5,z6])]],
   [[(1,[z0,z490,z3,z4,z5,z6]),(0,[z0,z1,z581,z3,z4,z5,z6]),(0,[z27,z0,z1,z3,z4,z5,z149]),(0,[z0,z1,z3,z582,z4,z5,z6]),(0,[z43,z0,z1,z4,z17,z5,z6]),(0,[z96,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z103,z6]),(0,[z0,z1,z3,z4,z5,z583,z6])],[(0,[z0,z60,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z6,z584]),(0,[z300,z0,z1,z3,z4,z5,z6]),(0,[z585,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z6,z586]),(0,[z587,z0,z1,z3,z4,z5,z6])],[(0,[z0,z1,z73,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z588,z6]),(0,[z0,z1,z209,z3,z253,z4,z5]),(0,[z0,z1,z3,z4,z589,z5,z6])],[(0,[z0,z1,z3,z4,z5,z220,z6]),(0,[z0,z1,z3,z590,z4,z5,z6]),(0,[z188,z18,z0,z1,z4,z5,z6])],[(0,[z0,z1,z591,z3,z4,z5,z6]),(1,[z0,z1,z507,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z592,z6]),(0,[z0,z1,z3,z4,z5,z78,z6]),(0,[z0,z593,z1,z3,z4,z5,z6])],[(0,[z594,z0,z1,z3,z4,z5,z6])],[(0,[z0,z1,z3,z4,z67,z5,z6]),(0,[z113,z0,z1,z4,z17,z5,z6]),(0,[z0,z53,z1,z301,z4,z5,z6]),(0,[z0,z1,z4,z17,z5,z595,z6])],[(0,[z0,z596,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z105,z4,z5,z6])]],
   [[(0,[z50,z40,z1,z3,z4,z5,z6]),(0,[z0,z1,z597,z3,z4,z5,z6]),(0,[z0,z3,z4,z5,z84,z128,z6]),(0,[z0,z1,z3,z4,z598,z5,z6]),(0,[z0,z1,z3,z4,z5,z6,z599]),(0,[z0,z1,z600,z3,z4,z5,z6])],[(0,[z18,z40,z0,z1,z4,z5,z6]),(0,[z601,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z54,z3,z4,z5,z6]),(0,[z0,z1,z4,z17,z5,z157,z6]),(0,[z0,z1,z115,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z602,z6])],[(0,[z0,z1,z3,z4,z5,z603,z6]),(0,[z0,z53,z1,z99,z3,z4,z6]),(0,[z0,z1,z3,z4,z5,z604,z6])],[(1,[z50,z73,z3,z4,z5,z6]),(0,[z605,z0,z1,z3,z4,z5,z6]),(0,[z606,z18,z0,z1,z4,z5,z6])],[(0,[z40,z0,z1,z64,z4,z5,z6]),(0,[z0,z1,z4,z17,z87,z5,z6]),(0,[z0,z114,z1,z253,z4,z5,z6]),(0,[z0,z1,z607,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z608,z5,z6]),(0,[z0,z1,z3,z4,z5,z609,z6])],[(0,[z0,z1,z610,z3,z4,z5,z6]),(0,[z101,z0,z1,z253,z4,z5,z6]),(0,[z0,z114,z1,z235,z4,z5,z6]),(0,[z0,z1,z3,z611,z4,z5,z6])],[(0,[z612,z0,z1,z3,z4,z5,z6]),(0,[z0,z613,z1,z3,z4,z5,z6]),(0,[z0,z614,z1,z3,z4,z5,z6]),(0,[z101,z0,z1,z235,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z6,z615]),(0,[z0,z1,z3,z4,z5,z616,z6]),(0,[z0,z114,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z164,z5,z6])],[(0,[z0,z1,z617,z3,z4,z5,z6]),(0,[z101,z0,z1,z3,z4,z5,z6]),(0,[z18,z0,z1,z235,z4,z5,z6]),(0,[z0,z1,z618,z3,z4,z5,z6]),(0,[z619,z0,z1,z3,z4,z5,z6])]],
   [[(1,[z0,z1,z63,z4,z5,z6]),(0,[z0,z454,z1,z3,z4,z26,z5]),(0,[z0,z1,z166,z4,z17,z5,z6]),(0,[z92,z0,z1,z3,z4,z87,z6]),(0,[z620,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z6,z621]),(0,[z0,z1,z3,z4,z5,z108,z149]),(0,[z0,z1,z3,z4,z5,z622,z6])],[(0,[z623,z0,z1,z3,z4,z5,z6]),(0,[z127,z0,z1,z57,z3,z4,z6]),(0,[z0,z1,z624,z3,z4,z5,z6]),(0,[z18,z0,z180,z1,z4,z5,z6]),(0,[z372,z0,z1,z4,z17,z5,z6])],[(0,[z18,z0,z1,z82,z4,z5,z6]),(0,[z0,z1,z625,z3,z4,z5,z6]),(1,[z0,z1,z3,z4,z5,z220]),(0,[z0,z1,z3,z4,z5,z595,z6]),(1,[z0,z1,z392,z4,z5,z6]),(0,[z0,z1,z3,z105,z4,z5,z387])],[(0,[z0,z1,z3,z4,z626,z5,z6]),(0,[z18,z0,z1,z4,z17,z5,z6])],[(0,[z24,z1,z82,z3,z4,z5,z6]),(1,[z0,z3,z191,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z6,z88]),(0,[z0,z1,z144,z4,z17,z5,z6])],[(0,[z0,z1,z3,z4,z627,z5,z6]),(1,[z0,z1,z3,z4,z5,z205]),(0,[z0,z628,z1,z3,z4,z5,z6]),(0,[z629,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z630,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z157,z6])],[(0,[z0,z1,z99,z3,z4,z263,z6]),(0,[z0,z631,z1,z3,z4,z5,z6])],[(0,[z27,z0,z1,z3,z144,z4,z5]),(0,[z212,z0,z1,z3,z4,z5,z6]),(0,[z632,z0,z1,z3,z4,z5,z6])]],
   [[(0,[z50,z0,z1,z4,z17,z5,z6]),(0,[z60,z1,z73,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z6,z633]),(0,[z0,z1,z3,z634,z4,z5,z6]),(0,[z0,z635,z1,z3,z4,z5,z6]),(0,[z0,z636,z1,z3,z4,z5,z6]),(0,[z637,z0,z1,z3,z4,z5,z6]),(0,[z638,z18,z0,z1,z4,z5,z6])],[(1,[z24,z1,z82,z4,z5,z6]),(0,[z21,z27,z0,z1,z3,z4,z5]),(0,[z0,z94,z1,z3,z4,z5,z95]),(0,[z0,z1,z4,z17,z5,z5,z6]),(1,[z0,z1,z4,z278,z5,z6])],[(0,[z92,z60,z1,z3,z4,z5,z6]),(0,[z0,z639,z1,z3,z4,z5,z6]),(0,[z0,z31,z1,z3,z4,z5,z95]),(0,[z640,z0,z1,z3,z4,z5,z6]),(0,[z18,z0,z1,z99,z4,z5,z6]),(0,[z0,z1,z3,z4,z195,z5,z6])],[(0,[z92,z127,z1,z3,z4,z5,z6]),(0,[z0,z1,z641,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z6,z197]),(0,[z0,z1,z3,z4,z642,z5,z6])],[(0,[z0,z1,z3,z75,z4,z5,z6]),(0,[z0,z29,z1,z3,z112,z5,z6]),(0,[z9,z18,z0,z1,z4,z5,z6]),(0,[z0,z1,z3,z643,z4,z5,z6]),(0,[z0,z1,z3,z644,z4,z5,z6])],[(0,[z127,z0,z1,z129,z4,z5,z6]),(0,[z143,z18,z0,z1,z4,z5,z6]),(0,[z645,z0,z1,z3,z4,z5,z6]),(0,[z9,z0,z29,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z646,z5,z6]),(0,[z0,z647,z1,z3,z4,z5,z6]),(0,[z0,z1,z99,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z648,z6]),(0,[z0,z1,z3,z22,z164,z5,z6])],[(0,[z143,z1,z3,z4,z5,z149,z6]),(0,[z0,z3,z4,z5,z32,z6,z95]),(0,[z18,z0,z1,z4,z5,z32,z6]),(0,[z18,z0,z1,z4,z68,z5,z6]),(0,[z0,z1,z4,z112,z17,z5,z6]),(0,[z0,z1,z3,z4,z44,z5,z6])],[(0,[z50,z0,z60,z3,z4,z5,z6]),(0,[z0,z1,z3,z649,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z6,z650])]],
   [[(0,[z651,z0,z1,z3,z4,z5,z6]),(0,[z40,z0,z1,z35,z4,z5,z6]),(0,[z0,z652,z1,z3,z4,z5,z6]),(0,[z9,z0,z1,z16,z3,z5,z6]),(0,[z43,z0,z53,z3,z4,z5,z6]),(0,[z0,z1,z57,z99,z3,z4,z6]),(0,[z0,z1,z3,z4,z5,z653,z6])],[(0,[z18,z0,z1,z4,z5,z149,z6]),(0,[z0,z1,z412,z3,z4,z5,z6]),(0,[z0,z94,z1,z3,z4,z44,z5]),(0,[z0,z1,z3,z4,z5,z654,z6]),(0,[z0,z1,z4,z17,z5,z6,z121]),(0,[z0,z1,z3,z4,z655,z5,z6]),(0,[z0,z107,z1,z3,z4,z5,z104])],[(0,[z0,z1,z3,z4,z215,z5,z6]),(0,[z18,z0,z1,z4,z87,z5,z6]),(0,[z0,z102,z1,z253,z4,z5,z6]),(0,[z0,z31,z1,z3,z4,z44,z5]),(0,[z0,z1,z3,z4,z5,z656,z6])],[(1,[z143,z1,z3,z4,z5,z149]),(0,[z0,z102,z1,z235,z4,z5,z6])],[(0,[z0,z1,z657,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z37,z6]),(0,[z0,z102,z1,z3,z4,z5,z6]),(0,[z0,z1,z658,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z6,z659]),(1,[z0,z1,z4,z5,z413,z6])],[(0,[z0,z1,z3,z660,z4,z5,z6]),(0,[z0,z1,z3,z661,z4,z5,z6]),(1,[z0,z1,z451,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z662,z6]),(0,[z0,z663,z1,z3,z4,z5,z6])],[(0,[z664,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z235,z4,z17,z5,z6])],[(0,[z0,z665,z1,z3,z4,z5,z6]),(0,[z0,z454,z1,z3,z4,z5,z6]),(1,[z18,z0,z1,z4,z128,z6]),(0,[z0,z1,z253,z4,z5,z6,z152]),(0,[z0,z666,z1,z3,z4,z5,z6]),(0,[z0,z1,z344,z4,z17,z5,z6]),(0,[z0,z667,z1,z3,z4,z5,z6]),(0,[z0,z668,z1,z3,z4,z5,z6])]],
   [[(0,[z0,z669,z1,z3,z4,z5,z6]),(0,[z0,z670,z1,z3,z4,z5,z6]),(0,[z0,z490,z1,z3,z4,z5,z6]),(0,[z0,z1,z671,z3,z4,z5,z6]),(0,[z606,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z301,z4,z5,z6]),(1,[z0,z1,z3,z4,z317,z6]),(0,[z18,z0,z1,z4,z5,z263,z6]),(0,[z0,z1,z3,z4,z112,z5,z6]),(0,[z0,z1,z3,z4,z5,z70,z6]),(0,[z0,z1,z3,z4,z672,z5,z6])],[(0,[z0,z1,z3,z4,z26,z5,z6])],[(0,[z0,z1,z3,z673,z4,z5,z6]),(0,[z92,z0,z1,z3,z105,z4,z6]),(0,[z0,z1,z3,z4,z674,z5,z6]),(1,[z300,z1,z3,z4,z5,z6]),(1,[z43,z18,z0,z1,z4,z6]),(0,[z18,z0,z1,z4,z5,z6,z95]),(0,[z0,z1,z3,z64,z4,z5,z6])],[(0,[z24,z0,z1,z3,z4,z219,z6]),(0,[z0,z1,z507,z4,z26,z5,z6]),(0,[z0,z102,z3,z253,z4,z5,z6]),(0,[z0,z1,z254,z3,z4,z5,z6])],[(0,[z18,z0,z1,z166,z4,z5,z6]),(0,[z9,z0,z1,z3,z30,z5,z6]),(0,[z0,z1,z3,z4,z5,z6,z675]),(0,[z1,z3,z4,z5,z261,z11,z6]),(0,[z0,z1,z16,z3,z68,z5,z6]),(0,[z0,z1,z525,z4,z17,z5,z6]),(0,[z0,z1,z676,z3,z4,z5,z6])],[(0,[z677,z0,z1,z3,z4,z5,z6]),(0,[z0,z31,z1,z4,z17,z5,z6]),(1,[z0,z1,z4,z17,z5,z6]),(0,[z0,z1,z3,z4,z5,z678,z6]),(0,[z0,z1,z3,z4,z5,z679,z6]),(0,[z0,z1,z3,z4,z5,z6,z121])],[(0,[z0,z1,z3,z4,z5,z6,z680]),(1,[z0,z1,z3,z241,z5,z6]),(0,[z0,z1,z3,z4,z5,z681,z6]),(0,[z0,z682,z1,z3,z4,z5,z6]),(0,[z0,z1,z4,z5,z413,z6,z121]),(0,[z21,z0,z1,z3,z4,z22,z6])],[(0,[z136,z0,z1,z4,z17,z5,z6]),(0,[z0,z683,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z684,z5,z6]),(0,[z92,z18,z0,z1,z4,z5,z6]),(0,[z18,z0,z1,z4,z5,z5,z6]),(0,[z0,z1,z392,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z6,z104])]],
   [[(0,[z40,z60,z1,z3,z4,z5,z6]),(0,[z348,z0,z1,z3,z4,z5,z128])],[(0,[z0,z685,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z6,z686]),(0,[z0,z1,z3,z4,z5,z687,z6]),(0,[z0,z1,z3,z215,z5,z128,z6]),(0,[z0,z29,z1,z16,z3,z5,z6]),(0,[z0,z233,z1,z3,z4,z5,z6])],[(0,[z0,z1,z688,z3,z4,z5,z6]),(1,[z0,z1,z272,z3,z5,z6]),(0,[z0,z94,z1,z460,z4,z5,z6]),(0,[z0,z1,z3,z689,z4,z5,z6]),(0,[z18,z0,z1,z144,z4,z5,z6]),(0,[z0,z1,z690,z3,z4,z5,z6]),(0,[z691,z0,z1,z3,z4,z5,z6])],[(0,[z692,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z693,z6]),(0,[z127,z0,z1,z3,z4,z87,z6]),(0,[z0,z1,z3,z4,z5,z694,z6]),(0,[z0,z1,z3,z4,z5,z695,z6]),(0,[z696,z0,z1,z3,z4,z5,z6]),(0,[z18,z0,z1,z4,z51,z5,z6]),(1,[z0,z1,z460,z4,z5,z6]),(0,[z0,z1,z3,z4,z697,z5,z6]),(0,[z0,z1,z3,z698,z4,z5,z6])],[(0,[z0,z1,z3,z4,z699,z5,z6]),(0,[z700,z0,z1,z3,z4,z5,z6]),(0,[z36,z1,z3,z4,z26,z5,z6]),(1,[z1,z3,z4,z5,z261,z6])],[(0,[z18,z0,z102,z1,z4,z5,z6]),(0,[z701,z0,z1,z3,z4,z5,z6]),(0,[z0,z94,z1,z115,z3,z4,z5]),(0,[z638,z0,z1,z3,z4,z5,z6])],[(0,[z136,z0,z60,z3,z4,z5,z6]),(0,[z0,z1,z3,z702,z4,z5,z6]),(0,[z0,z703,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z6,z704]),(0,[z21,z0,z1,z3,z4,z5,z108])],[(0,[z0,z1,z3,z705,z4,z5,z6]),(0,[z310,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z10,z5,z6]),(1,[z0,z1,z57,z3,z70,z6]),(0,[z706,z0,z1,z3,z4,z5,z6])]]]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkB : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z1,z3,z4,z707,z6]),(0,[z18,z182,z0,z1,z4,z6]),(0,[z0,z1,z708,z3,z5,z6]),(0,[z0,z1,z709,z4,z5,z6]),(0,[z0,z1,z710,z3,z5,z6]),(0,[z0,z1,z209,z460,z4,z5]),(1,[z18,z0,z1,z4,z46])],[(0,[z0,z1,z3,z4,z5,z220]),(0,[z0,z711,z3,z4,z5,z6]),(0,[z0,z1,z4,z5,z712,z6]),(0,[z0,z1,z4,z17,z604,z6])],[(0,[z142,z0,z3,z4,z5,z6]),(0,[z1,z4,z10,z5,z261,z6])],[(0,[z0,z1,z713,z3,z4,z6]),(0,[z18,z0,z251,z1,z4,z6]),(0,[z148,z18,z0,z1,z4,z6]),(0,[z0,z1,z4,z5,z714,z6]),(0,[z0,z715,z3,z4,z5,z6]),(0,[z18,z0,z1,z4,z44,z103])],[(0,[z0,z3,z4,z51,z519,z6]),(1,[z1,z716,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z205]),(0,[z18,z0,z107,z1,z57,z6]),(0,[z18,z0,z1,z4,z278,z6]),(0,[z0,z1,z4,z5,z717,z6]),(0,[z0,z718,z1,z4,z5,z6])],[(0,[z18,z0,z1,z4,z219,z6]),(0,[z0,z507,z191,z4,z5,z6]),(0,[z18,z0,z1,z4,z220,z128]),(0,[z0,z1,z129,z4,z87,z6]),(0,[z148,z0,z4,z5,z200,z6]),(0,[z0,z1,z719,z4,z5,z6])],[(0,[z0,z1,z3,z720,z5,z6]),(0,[z0,z1,z3,z721,z5,z6]),(0,[z0,z114,z1,z4,z5,z157])],[(0,[z0,z1,z3,z4,z722,z5]),(0,[z101,z212,z0,z1,z4,z6]),(0,[z18,z0,z29,z1,z57,z6]),(0,[z0,z1,z57,z3,z195,z6])]],
   [[(0,[z0,z1,z723,z4,z5,z6]),(0,[z0,z1,z3,z162,z5,z104]),(0,[z0,z1,z4,z5,z724,z6]),(0,[z0,z1,z64,z725,z5,z6])],[(0,[z0,z1,z63,z419,z4,z6]),(0,[z18,z0,z1,z105,z4,z46])],[(0,[z0,z1,z726,z3,z4,z6]),(0,[z0,z388,z102,z253,z4,z5]),(0,[z43,z0,z52,z3,z4,z11])],[(0,[z0,z1,z4,z172,z5,z6]),(0,[z18,z0,z1,z75,z4,z5]),(0,[z0,z727,z3,z4,z5,z6]),(0,[z0,z1,z728,z4,z5,z6]),(0,[z300,z1,z307,z3,z5,z6]),(0,[z0,z1,z3,z5,z729,z6]),(0,[z0,z1,z3,z730,z5,z6]),(0,[z0,z1,z3,z4,z731,z6]),(0,[z9,z0,z30,z17,z5,z6]),(0,[z0,z1,z451,z4,z5,z262]),(0,[z0,z732,z1,z3,z4,z5]),(0,[z733,z0,z3,z4,z5,z6])],[(0,[z0,z490,z507,z4,z5,z6]),(0,[z18,z0,z1,z4,z408,z6]),(0,[z0,z1,z3,z4,z5,z734]),(0,[z18,z0,z1,z582,z4,z6]),(0,[z0,z1,z3,z5,z735,z6]),(0,[z18,z0,z1,z4,z90,z6]),(0,[z0,z736,z1,z4,z5,z6])],[(0,[z0,z1,z4,z737,z5,z6]),(0,[z0,z102,z97,z4,z5,z6]),(0,[z18,z0,z1,z209,z4,z5]),(0,[z269,z18,z0,z1,z4,z6])],[(0,[z1,z82,z716,z4,z5,z6]),(0,[z96,z1,z82,z4,z5,z6]),(0,[z0,z1,z57,z3,z5,z205]),(0,[z0,z1,z738,z3,z4,z6])],[(0,[z0,z739,z3,z4,z5,z6])]],
   [[(0,[z40,z1,z439,z4,z5,z6]),(0,[z92,z1,z4,z17,z128,z6]),(0,[z701,z18,z0,z1,z4,z6]),(0,[z0,z1,z740,z4,z5,z6])],[(0,[z0,z1,z16,z4,z67,z6]),(0,[z0,z1,z3,z4,z5,z741]),(0,[z0,z3,z4,z742,z5,z6]),(1,[z18,z0,z1,z177,z6]),(0,[z0,z1,z3,z28,z5,z149]),(0,[z0,z102,z711,z4,z5,z6])],[(0,[z143,z1,z3,z4,z5,z149]),(0,[z743,z0,z1,z4,z5,z6]),(0,[z300,z102,z253,z4,z5,z6]),(0,[z101,z0,z4,z5,z200,z6]),(0,[z0,z1,z3,z4,z5,z744])],[(0,[z50,z641,z3,z4,z5,z6]),(0,[z0,z107,z1,z419,z3,z6]),(1,[z142,z18,z0,z4,z6]),(0,[z9,z0,z3,z540,z5,z6]),(0,[z0,z1,z4,z17,z5,z262]),(0,[z18,z0,z1,z165,z5,z6]),(0,[z0,z745,z3,z4,z5,z6]),(0,[z0,z1,z4,z5,z413,z6])],[(0,[z18,z0,z1,z4,z259,z6]),(0,[z0,z1,z3,z4,z5,z746]),(0,[z0,z3,z30,z373,z5,z6]),(0,[z36,z1,z3,z26,z5,z6]),(0,[z36,z1,z3,z26,z5,z37]),(0,[z1,z3,z747,z26,z5,z6]),(0,[z0,z1,z451,z4,z5,z6]),(0,[z0,z1,z3,z241,z5,z262]),(0,[z0,z1,z4,z748,z5,z6]),(0,[z749,z18,z0,z1,z5,z6]),(0,[z0,z1,z105,z740,z4,z6]),(0,[z0,z1,z4,z406,z34,z6])],[(0,[z0,z1,z3,z4,z5,z750])],[(0,[z18,z0,z1,z4,z128,z6]),(0,[z18,z0,z4,z5,z84,z6]),(0,[z0,z1,z3,z4,z751,z6]),(0,[z0,z1,z16,z80,z68,z6]),(0,[z18,z0,z1,z4,z44,z197])],[(0,[z1,z4,z17,z5,z261,z6]),(0,[z0,z1,z4,z5,z157,z752])]],
   [[(0,[z0,z1,z753,z3,z4,z6]),(0,[z0,z490,z63,z4,z5,z6]),(0,[z18,z0,z1,z4,z275,z6]),(0,[z0,z1,z3,z140,z112,z6])],[(0,[z18,z0,z1,z4,z163,z6]),(0,[z43,z18,z0,z1,z4,z6])],[(0,[z0,z3,z4,z5,z754,z6]),(0,[z0,z1,z3,z4,z5,z755]),(0,[z0,z1,z756,z4,z5,z6])],[(0,[z212,z0,z1,z3,z4,z6]),(0,[z1,z3,z4,z5,z757,z6]),(0,[z0,z758,z1,z4,z5,z6]),(0,[z18,z0,z1,z611,z4,z6])],[(0,[z0,z1,z3,z215,z5,z6]),(0,[z0,z1,z3,z4,z5,z759]),(0,[z300,z1,z4,z17,z5,z6]),(0,[z0,z1,z760,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z761]),(0,[z0,z1,z489,z3,z5,z104])],[(0,[z0,z1,z3,z5,z762,z6]),(0,[z0,z1,z3,z4,z763,z6]),(0,[z18,z333,z1,z4,z87,z6]),(1,[z0,z711,z4,z5,z6]),(0,[z0,z388,z1,z272,z3,z5]),(0,[z43,z0,z4,z10,z11,z6]),(0,[z0,z1,z4,z764,z5,z6]),(0,[z188,z0,z1,z4,z5,z197]),(0,[z21,z18,z0,z1,z4,z22])],[(0,[z0,z1,z4,z765,z5,z6]),(0,[z0,z1,z766,z4,z5,z6]),(0,[z0,z1,z3,z767,z5,z6]),(0,[z0,z1,z120,z4,z44,z121])],[(0,[z0,z1,z3,z4,z5,z768]),(0,[z0,z1,z129,z105,z4,z6]),(0,[z0,z3,z4,z5,z769,z6]),(0,[z0,z53,z1,z770,z4,z6])]],
   [[(0,[z0,z3,z4,z5,z771,z6]),(0,[z0,z31,z3,z4,z5,z761])],[(0,[z0,z3,z4,z5,z772,z6]),(0,[z0,z1,z3,z773,z5,z6]),(0,[z300,z1,z272,z3,z5,z6]),(0,[z300,z388,z1,z3,z4,z5]),(1,[z0,z1,z3,z774,z6])],[(0,[z0,z1,z4,z775,z5,z6]),(0,[z18,z1,z4,z87,z128,z6]),(0,[z0,z1,z99,z4,z172,z6]),(0,[z0,z360,z1,z215,z5,z6]),(0,[z0,z1,z460,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z776]),(0,[z0,z1,z4,z22,z777,z6]),(0,[z18,z0,z1,z4,z299,z6])],[(0,[z1,z3,z4,z5,z261,z6]),(0,[z0,z3,z4,z51,z769,z6])],[],[(0,[z18,z0,z1,z634,z4,z6]),(0,[z18,z0,z1,z4,z305,z6]),(0,[z27,z1,z3,z4,z5,z778]),(0,[z0,z107,z1,z3,z674,z5]),(0,[z101,z0,z711,z4,z5,z6]),(0,[z0,z1,z3,z779,z5,z6]),(0,[z0,z1,z3,z4,z780,z6]),(0,[z0,z1,z89,z484,z5,z6]),(0,[z0,z1,z781,z4,z5,z6])],[(0,[z0,z1,z3,z4,z782,z6]),(0,[z0,z1,z4,z5,z783,z6])],[(0,[z36,z1,z419,z3,z26,z6]),(0,[z101,z0,z235,z4,z5,z6]),(0,[z134,z0,z97,z4,z5,z6]),(0,[z638,z0,z1,z4,z5,z103]),(0,[z0,z1,z99,z4,z34,z6]),(0,[z0,z1,z784,z3,z4,z5])]],
   [[(0,[z0,z1,z3,z4,z785,z6]),(0,[z18,z0,z1,z4,z44,z121]),(0,[z0,z1,z164,z17,z5,z6])],[(0,[z18,z1,z285,z4,z5,z6]),(0,[z18,z0,z1,z4,z17,z6])],[(0,[z50,z688,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z786]),(0,[z47,z0,z1,z57,z3,z6]),(0,[z0,z1,z254,z3,z4,z6]),(0,[z787,z1,z3,z4,z5,z6]),(0,[z788,z1,z3,z4,z5,z6])],[(0,[z0,z1,z789,z4,z5,z6]),(0,[z92,z142,z3,z4,z5,z6]),(0,[z18,z0,z1,z4,z5,z46]),(0,[z0,z1,z115,z4,z5,z197]),(0,[z1,z790,z3,z4,z5,z6])],[(0,[z0,z1,z791,z4,z5,z6]),(0,[z18,z0,z596,z1,z4,z6]),(0,[z0,z1,z3,z303,z75,z4]),(0,[z212,z0,z1,z4,z17,z6]),(0,[z18,z0,z1,z204,z4,z6]),(0,[z425,z96,z1,z4,z5,z6]),(0,[z18,z0,z1,z57,z98,z6]),(0,[z18,z0,z1,z4,z263,z6]),(0,[z0,z1,z792,z4,z5,z6])],[(0,[z0,z1,z3,z793,z5,z6]),(0,[z18,z0,z191,z4,z5,z6]),(0,[z0,z454,z1,z63,z4,z5]),(0,[z142,z18,z0,z1,z4,z6]),(0,[z293,z1,z3,z4,z128,z6]),(1,[z1,z3,z4,z5,z778]),(0,[z18,z1,z4,z5,z261,z6])],[(1,[z1,z3,z747,z5,z6])],[(0,[z794,z0,z1,z3,z4,z6]),(0,[z0,z1,z795,z3,z5,z6]),(0,[z0,z1,z796,z4,z5,z6]),(0,[z0,z1,z4,z797,z5,z6]),(0,[z0,z1,z3,z4,z798,z6])]],
   [[(0,[z0,z1,z799,z4,z5,z6])],[(0,[z348,z0,z1,z4,z172,z5]),(0,[z0,z1,z4,z17,z15,z6]),(0,[z310,z43,z3,z4,z11,z6]),(0,[z0,z1,z525,z80,z4,z6]),(0,[z0,z1,z4,z5,z800,z6]),(0,[z0,z1,z4,z17,z156,z6]),(0,[z0,z1,z3,z5,z801,z6])],[(0,[z1,z716,z35,z4,z5,z6]),(0,[z18,z0,z1,z28,z5,z6]),(0,[z802,z1,z3,z4,z5,z6]),(0,[z1,z3,z4,z5,z6,z803]),(0,[z18,z0,z94,z1,z4,z44]),(0,[z18,z0,z1,z165,z3,z6]),(0,[z0,z1,z3,z112,z774,z6])],[(0,[z0,z1,z804,z303,z4,z6]),(0,[z0,z190,z253,z4,z5,z6]),(0,[z18,z0,z31,z4,z5,z32]),(0,[z0,z31,z4,z17,z5,z32])],[(0,[z1,z285,z3,z4,z5,z6]),(0,[z0,z1,z805,z3,z5,z6]),(0,[z0,z1,z3,z4,z67,z6]),(0,[z348,z92,z1,z3,z4,z128]),(0,[z0,z1,z806,z4,z5,z6])],[(0,[z18,z0,z1,z4,z519,z6]),(0,[z0,z1,z807,z3,z4,z6]),(0,[z0,z490,z4,z17,z5,z6]),(0,[z113,z1,z3,z747,z5,z6]),(0,[z0,z52,z1,z451,z4,z5])],[(0,[z0,z1,z3,z4,z5,z808]),(0,[z0,z1,z3,z4,z809,z6]),(0,[z0,z1,z3,z4,z5,z810]),(0,[z0,z1,z82,z4,z67,z6])],[(0,[z0,z1,z3,z4,z811,z6]),(0,[z0,z1,z812,z4,z5,z6]),(0,[z0,z31,z322,z3,z4,z5]),(0,[z18,z0,z1,z237,z4,z6]),(0,[z0,z1,z99,z3,z4,z46])]],
   [[(0,[z18,z0,z1,z272,z5,z6]),(0,[z310,z1,z4,z10,z5,z6]),(0,[z0,z238,z1,z165,z5,z6])],[(0,[z0,z1,z3,z813,z5,z6]),(0,[z0,z1,z4,z814,z5,z6]),(0,[z0,z360,z4,z5,z84,z6]),(0,[z0,z1,z3,z112,z390,z6]),(0,[z815,z0,z1,z4,z5,z6])],[(0,[z18,z0,z1,z4,z87,z6]),(0,[z1,z307,z285,z3,z5,z6]),(0,[z310,z52,z1,z3,z4,z5]),(0,[z0,z816,z1,z4,z5,z6]),(0,[z316,z0,z1,z4,z90,z5]),(0,[z0,z1,z4,z5,z157,z376])],[(0,[z0,z1,z4,z5,z817,z6]),(0,[z0,z1,z254,z4,z17,z6]),(0,[z0,z1,z16,z725,z5,z6])],[(0,[z50,z18,z73,z4,z5,z6]),(0,[z36,z1,z469,z3,z5,z6]),(0,[z0,z1,z307,z254,z3,z6]),(0,[z0,z235,z711,z4,z5,z6]),(0,[z43,z0,z412,z3,z11,z6]),(0,[z0,z1,z3,z4,z5,z818]),(0,[z18,z0,z819,z1,z5,z6]),(0,[z0,z1,z525,z5,z296,z6])],[(0,[z36,z1,z63,z26,z5,z6]),(0,[z0,z107,z1,z3,z28,z5]),(0,[z143,z18,z1,z4,z5,z149]),(0,[z0,z1,z64,z5,z296,z6]),(0,[z0,z1,z3,z4,z44,z466])],[(0,[z310,z1,z3,z4,z5,z6]),(0,[z18,z0,z1,z177,z5,z6]),(0,[z0,z1,z3,z4,z5,z820]),(0,[z18,z0,z1,z4,z38,z6])],[(0,[z0,z1,z3,z4,z821,z6]),(0,[z0,z1,z4,z822,z5,z6]),(0,[z823,z1,z3,z4,z5,z6]),(0,[z18,z0,z483,z1,z4,z6]),(0,[z0,z1,z4,z5,z824,z6]),(0,[z18,z0,z1,z689,z4,z6]),(0,[z18,z0,z233,z1,z4,z6]),(0,[z0,z1,z3,z4,z825,z6])]],
   [[(0,[z50,z73,z4,z17,z5,z6]),(0,[z0,z1,z412,z10,z5,z6]),(0,[z0,z1,z3,z4,z5,z826]),(0,[z0,z1,z222,z57,z4,z6])],[(0,[z0,z1,z3,z827,z5,z6]),(0,[z0,z1,z129,z4,z5,z6]),(0,[z0,z1,z3,z4,z828,z6]),(0,[z36,z3,z191,z26,z5,z6]),(0,[z1,z3,z4,z829,z128,z6]),(0,[z0,z1,z830,z3,z5,z6]),(0,[z0,z1,z57,z3,z280,z6]),(0,[z0,z1,z831,z4,z5,z6]),(0,[z832,z0,z1,z3,z4,z6]),(0,[z18,z0,z1,z4,z371,z6])],[(0,[z92,z1,z4,z172,z128,z6]),(0,[z0,z53,z54,z4,z51,z6]),(0,[z18,z0,z31,z1,z4,z44]),(0,[z18,z0,z1,z165,z22,z6]),(0,[z0,z819,z1,z3,z5,z6])],[(0,[z18,z0,z1,z3,z4,z220]),(0,[z18,z0,z94,z4,z5,z95]),(0,[z18,z0,z1,z105,z112,z6])],[(0,[z0,z1,z4,z833,z5,z6]),(0,[z0,z1,z834,z4,z5,z6]),(0,[z0,z1,z3,z4,z835,z6]),(0,[z18,z0,z1,z4,z553,z6]),(0,[z18,z27,z1,z4,z5,z88]),(0,[z0,z1,z272,z17,z5,z6])],[(0,[z0,z1,z3,z4,z836,z6])],[(0,[z0,z1,z837,z4,z5,z6]),(0,[z0,z102,z272,z253,z5,z6])],[(0,[z50,z838,z3,z4,z5,z6]),(0,[z0,z1,z3,z839,z4,z6]),(0,[z0,z1,z4,z17,z5,z220]),(0,[z212,z0,z102,z253,z4,z6]),(0,[z18,z0,z1,z229,z4,z6]),(0,[z0,z1,z3,z5,z108,z801])]],
   [[(0,[z0,z1,z3,z840,z5,z6]),(0,[z0,z1,z3,z4,z841,z6]),(0,[z0,z3,z842,z4,z5,z6]),(0,[z142,z0,z4,z17,z5,z6]),(0,[z0,z1,z4,z5,z843,z6]),(0,[z18,z0,z1,z133,z5,z6]),(0,[z844,z0,z1,z3,z4,z6]),(0,[z0,z1,z3,z59,z5,z104]),(0,[z0,z107,z1,z3,z5,z801])],[(0,[z0,z845,z3,z4,z5,z6]),(0,[z0,z1,z177,z3,z5,z6]),(0,[z0,z1,z99,z4,z825,z6]),(0,[z0,z1,z57,z17,z70,z6])],[(0,[z0,z1,z4,z17,z5,z205]),(0,[z18,z0,z1,z4,z390,z6]),(0,[z846,z1,z3,z4,z5,z6]),(0,[z0,z53,z301,z4,z51,z6])],[(0,[z0,z1,z3,z4,z5,z847]),(0,[z0,z454,z3,z191,z4,z5]),(0,[z0,z1,z165,z3,z5,z6]),(0,[z0,z1,z3,z164,z5,z6])],[(0,[z0,z1,z177,z99,z3,z6]),(0,[z0,z1,z848,z4,z5,z6])],[(0,[z0,z1,z3,z4,z5,z849]),(0,[z18,z0,z1,z4,z399,z6]),(0,[z18,z0,z1,z4,z400,z6])],[(0,[z0,z1,z3,z4,z850,z6]),(0,[z18,z0,z1,z303,z4,z6]),(0,[z1,z3,z4,z851,z5,z6]),(0,[z0,z1,z3,z4,z5,z852]),(0,[z0,z1,z165,z99,z3,z6])],[(0,[z0,z853,z3,z4,z5,z6]),(0,[z18,z0,z1,z4,z175,z6]),(0,[z0,z3,z4,z5,z6,z761]),(0,[z18,z0,z1,z525,z4,z6]),(0,[z0,z1,z3,z854,z5,z6]),(0,[z0,z1,z3,z4,z5,z801])]],
   [[(0,[z0,z1,z855,z4,z5,z6]),(0,[z43,z18,z0,z180,z4,z6]),(0,[z0,z1,z3,z4,z856,z6])],[(0,[z142,z18,z0,z4,z5,z6]),(0,[z857,z1,z3,z4,z5,z6]),(0,[z18,z0,z1,z4,z583,z6])],[(0,[z348,z18,z0,z1,z4,z128]),(0,[z0,z29,z33,z3,z5,z6]),(0,[z0,z52,z1,z3,z241,z5]),(0,[z0,z1,z4,z858,z5,z6]),(0,[z213,z18,z0,z1,z4,z6])],[(0,[z838,z73,z3,z4,z5,z6]),(0,[z0,z859,z3,z4,z5,z6]),(0,[z92,z1,z3,z215,z128,z6]),(0,[z0,z1,z28,z17,z5,z6]),(0,[z0,z1,z860,z4,z5,z6]),(0,[z0,z238,z1,z164,z5,z6])],[(0,[z0,z1,z4,z861,z5,z6]),(0,[z18,z0,z1,z4,z220,z6]),(0,[z18,z0,z1,z105,z4,z6])],[(0,[z24,z1,z4,z5,z595,z6]),(0,[z0,z1,z303,z4,z862,z6]),(0,[z0,z636,z1,z3,z5,z108]),(0,[z18,z0,z1,z4,z592,z6])],[(0,[z0,z1,z863,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z864]),(0,[z0,z1,z303,z4,z17,z6]),(0,[z0,z52,z1,z412,z3,z5]),(0,[z0,z1,z4,z865,z17,z5])],[(0,[z348,z0,z360,z1,z4,z5]),(0,[z310,z1,z412,z3,z5,z6]),(0,[z470,z0,z1,z195,z5,z6])]],
   [[(0,[z0,z1,z3,z4,z866,z5]),(0,[z0,z3,z215,z5,z84,z6]),(0,[z143,z1,z4,z17,z5,z149]),(0,[z832,z0,z94,z1,z4,z6]),(0,[z0,z1,z57,z78,z70,z6]),(0,[z0,z1,z3,z105,z112,z46])],[(0,[z0,z1,z867,z4,z5,z6]),(0,[z0,z1,z4,z5,z868,z6]),(0,[z1,z4,z17,z5,z869,z6])],[(0,[z0,z1,z870,z4,z5,z6]),(0,[z871,z0,z3,z4,z5,z6]),(0,[z92,z0,z1,z177,z3,z6]),(0,[z0,z1,z4,z5,z78,z6])],[(0,[z0,z1,z872,z4,z5,z6]),(0,[z0,z1,z804,z4,z5,z6]),(0,[z0,z1,z3,z4,z873,z6]),(0,[z18,z0,z53,z1,z4,z6]),(0,[z0,z1,z451,z241,z5,z6]),(0,[z18,z0,z1,z481,z4,z6])],[(0,[z0,z1,z4,z317,z17,z6]),(0,[z0,z1,z105,z112,z17,z6]),(0,[z0,z1,z3,z4,z856,z5])],[(0,[z0,z1,z874,z4,z5,z6]),(0,[z0,z1,z3,z4,z875,z6]),(0,[z18,z0,z1,z177,z3,z6]),(0,[z0,z1,z3,z4,z5,z876]),(0,[z18,z0,z1,z4,z609,z6])],[(0,[z50,z18,z1,z4,z87,z6]),(0,[z0,z1,z877,z4,z5,z6]),(0,[z18,z0,z1,z4,z453,z6]),(0,[z36,z0,z1,z419,z3,z6]),(0,[z18,z0,z535,z1,z4,z6]),(0,[z0,z1,z451,z412,z5,z6]),(0,[z0,z114,z1,z543,z4,z5]),(0,[z0,z1,z3,z725,z5,z6])],[(0,[z0,z1,z878,z3,z5,z6]),(0,[z0,z1,z16,z283,z5,z6]),(0,[z0,z53,z3,z4,z51,z6]),(0,[z18,z0,z1,z105,z4,z387])]],
   [[(0,[z21,z0,z1,z3,z28,z5]),(0,[z1,z3,z4,z5,z149,z778]),(0,[z0,z1,z3,z4,z5,z879]),(0,[z43,z0,z1,z451,z4,z6]),(0,[z0,z94,z3,z4,z5,z95]),(0,[z0,z880,z1,z4,z5,z6])],[(0,[z0,z1,z881,z3,z4,z6]),(0,[z0,z1,z3,z4,z5,z882]),(0,[z0,z1,z883,z4,z5,z6]),(0,[z0,z360,z1,z177,z5,z6]),(0,[z18,z0,z1,z4,z145,z6]),(0,[z1,z3,z884,z4,z5,z6]),(0,[z18,z0,z1,z4,z466,z6]),(0,[z18,z0,z1,z4,z622,z6])],[(0,[z0,z1,z3,z885,z5,z6]),(0,[z27,z1,z3,z28,z5,z88]),(0,[z143,z20,z1,z3,z4,z5]),(0,[z0,z1,z886,z4,z5,z6]),(0,[z18,z0,z516,z1,z4,z6]),(0,[z0,z1,z4,z887,z5,z6])],[(0,[z0,z1,z3,z4,z5,z888]),(0,[z0,z1,z419,z3,z6,z104]),(0,[z0,z1,z889,z4,z5,z6]),(0,[z0,z1,z3,z890,z5,z6]),(0,[z0,z1,z4,z5,z891,z6]),(0,[z18,z0,z1,z4,z595,z6]),(0,[z18,z0,z1,z698,z4,z6]),(0,[z0,z1,z4,z38,z5,z376])],[(0,[z136,z3,z244,z4,z5,z6]),(0,[z706,z1,z3,z166,z5,z6])],[(0,[z0,z1,z3,z4,z219,z6]),(0,[z0,z1,z4,z892,z5,z6]),(0,[z0,z1,z3,z133,z5,z6]),(0,[z1,z3,z4,z5,z869,z6]),(0,[z0,z1,z16,z80,z4,z6])],[(0,[z24,z1,z82,z4,z67,z6]),(0,[z43,z0,z3,z4,z11,z6]),(1,[z0,z3,z4,z5,z761]),(0,[z18,z0,z1,z469,z4,z6]),(0,[z0,z1,z115,z4,z5,z752]),(0,[z893,z0,z1,z3,z4,z5])],[(0,[z18,z0,z1,z4,z477,z6]),(0,[z18,z0,z463,z1,z4,z6])]],
   [[(0,[z0,z1,z3,z894,z5,z6]),(0,[z18,z60,z1,z4,z87,z6]),(0,[z585,z18,z0,z1,z4,z6])],[(0,[z0,z1,z3,z895,z5,z6]),(0,[z0,z896,z1,z3,z4,z5]),(0,[z0,z1,z897,z4,z5,z6]),(0,[z0,z3,z4,z5,z898,z6]),(0,[z0,z1,z3,z4,z5,z899]),(0,[z0,z1,z241,z10,z5,z6]),(0,[z0,z1,z900,z3,z5,z6])],[(0,[z0,z1,z3,z4,z901,z5]),(0,[z1,z3,z902,z4,z5,z6]),(0,[z43,z0,z3,z4,z262,z11]),(0,[z18,z0,z745,z4,z5,z6]),(0,[z0,z1,z903,z4,z5,z6])],[(0,[z0,z838,z3,z4,z5,z6]),(0,[z0,z1,z3,z303,z4,z6]),(0,[z0,z1,z3,z75,z4,z5]),(0,[z0,z1,z3,z904,z5,z6]),(0,[z0,z53,z1,z451,z4,z6]),(0,[z18,z0,z1,z80,z4,z6]),(0,[z18,z0,z905,z4,z5,z6])],[(0,[z0,z1,z906,z4,z5,z6]),(0,[z43,z18,z0,z97,z4,z6]),(0,[z0,z1,z120,z4,z5,z6]),(0,[z0,z1,z907,z4,z5,z6])],[(0,[z300,z1,z254,z3,z4,z6]),(0,[z18,z0,z1,z254,z4,z6]),(0,[z18,z0,z1,z4,z5,z262]),(0,[z18,z0,z1,z4,z44,z104])],[(0,[z0,z1,z908,z4,z5,z6]),(0,[z0,z1,z99,z4,z278,z6]),(0,[z0,z1,z165,z17,z5,z6])],[(0,[z0,z1,z3,z909,z5,z6]),(0,[z0,z1,z303,z507,z4,z6]),(0,[z0,z1,z419,z3,z75,z4]),(0,[z0,z910,z3,z4,z5,z6]),(0,[z0,z1,z4,z911,z5,z6]),(0,[z0,z1,z115,z4,z406,z152])]],
   [[(0,[z36,z490,z3,z26,z5,z6]),(0,[z0,z454,z1,z419,z3,z4]),(0,[z142,z0,z3,z4,z5,z220]),(0,[z0,z1,z912,z3,z4,z6]),(0,[z18,z0,z1,z740,z4,z6]),(0,[z18,z0,z1,z4,z672,z6]),(0,[z18,z0,z1,z4,z406,z6]),(0,[z0,z1,z3,z112,z5,z387])],[(0,[z60,z62,z3,z4,z5,z6]),(0,[z18,z0,z1,z4,z202,z6]),(0,[z0,z1,z3,z5,z913,z6]),(0,[z0,z1,z115,z460,z4,z5]),(0,[z18,z0,z1,z57,z105,z6])],[(0,[z19,z1,z3,z4,z5,z88]),(0,[z43,z18,z0,z4,z11,z6]),(0,[z18,z0,z1,z770,z4,z6])],[(0,[z0,z1,z3,z112,z693,z6]),(0,[z18,z0,z1,z100,z4,z6]),(0,[z0,z1,z914,z4,z5,z6]),(0,[z18,z0,z1,z4,z277,z6]),(0,[z365,z18,z0,z1,z4,z6]),(0,[z18,z0,z1,z144,z5,z104]),(0,[z0,z114,z1,z4,z5,z103])],[(0,[z1,z716,z3,z4,z5,z6]),(0,[z36,z1,z507,z26,z5,z6]),(0,[z0,z1,z4,z5,z915,z6]),(0,[z0,z1,z916,z4,z5,z6]),(0,[z21,z0,z1,z3,z4,z681])],[(0,[z0,z1,z3,z4,z5,z917]),(0,[z0,z1,z3,z918,z4,z5]),(0,[z0,z1,z3,z919,z5,z6]),(0,[z0,z1,z115,z4,z5,z152])],[(0,[z18,z0,z1,z4,z5,z6]),(0,[z0,z1,z61,z4,z17,z6]),(0,[z18,z0,z1,z4,z5,z37]),(0,[z0,z454,z1,z3,z4,z5]),(1,[z18,z0,z1,z4,z220]),(0,[z0,z1,z54,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z920]),(0,[z0,z1,z3,z4,z44,z197])],[(0,[z0,z1,z3,z4,z921,z6]),(0,[z0,z922,z3,z4,z5,z6]),(0,[z0,z1,z3,z923,z5,z6]),(0,[z1,z209,z285,z3,z4,z5]),(0,[z0,z1,z3,z4,z865,z5]),(0,[z0,z1,z4,z725,z5,z6])]],
   [[(0,[z0,z1,z3,z4,z5,z924]),(0,[z18,z0,z4,z84,z128,z6]),(0,[z27,z1,z3,z133,z5,z88]),(0,[z310,z1,z3,z4,z5,z262]),(0,[z1,z925,z3,z4,z5,z6])],[(0,[z0,z1,z3,z4,z5,z926]),(0,[z0,z1,z4,z172,z5,z220]),(0,[z18,z0,z1,z57,z195,z6])],[(0,[z0,z1,z4,z17,z67,z6]),(0,[z92,z1,z469,z3,z4,z6]),(0,[z142,z0,z4,z172,z5,z6]),(0,[z1,z285,z4,z17,z5,z6]),(0,[z0,z1,z4,z317,z278,z6]),(0,[z1,z3,z4,z5,z6,z927])],[(0,[z0,z1,z928,z4,z5,z6]),(0,[z0,z1,z3,z929,z5,z6])],[(0,[z0,z1,z3,z4,z5,z930]),(0,[z143,z1,z3,z4,z5,z778])],[(0,[z1,z3,z4,z5,z778,z6]),(0,[z1,z3,z4,z5,z6,z931])],[(0,[z0,z1,z3,z932,z5,z6]),(0,[z18,z0,z1,z4,z501,z6]),(0,[z0,z1,z301,z4,z5,z6]),(0,[z0,z1,z165,z34,z5,z6])],[(0,[z0,z1,z4,z933,z5,z6]),(0,[z934,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z935,z5,z6]),(0,[z0,z29,z3,z936,z5,z6]),(0,[z0,z29,z111,z17,z5,z6]),(0,[z0,z1,z3,z4,z44,z616])]],
   [[(0,[z0,z1,z3,z4,z937,z6]),(0,[z18,z0,z1,z419,z4,z6]),(0,[z0,z107,z1,z3,z5,z479]),(0,[z92,z1,z177,z3,z128,z6]),(0,[z18,z0,z1,z4,z140,z6]),(0,[z0,z1,z4,z406,z17,z6]),(0,[z0,z107,z1,z3,z5,z108])],[(0,[z0,z1,z3,z4,z938,z6]),(0,[z0,z1,z939,z4,z5,z6]),(0,[z0,z1,z57,z129,z4,z6]),(0,[z0,z1,z940,z4,z5,z6]),(0,[z18,z0,z1,z4,z5,z387])],[(0,[z0,z1,z209,z4,z17,z5]),(0,[z0,z1,z3,z4,z5,z752])],[(0,[z0,z1,z941,z4,z5,z6]),(0,[z0,z1,z4,z942,z5,z6]),(0,[z0,z3,z4,z5,z943,z6])],[(0,[z1,z3,z747,z4,z5,z6]),(0,[z0,z490,z3,z75,z4,z5]),(0,[z0,z3,z4,z5,z944,z6]),(0,[z18,z0,z1,z4,z693,z6]),(0,[z310,z1,z4,z17,z5,z6]),(0,[z0,z1,z4,z10,z5,z262]),(0,[z18,z0,z1,z4,z546,z6]),(0,[z0,z1,z4,z90,z5,z152])],[(0,[z36,z1,z3,z26,z5,z205]),(0,[z0,z1,z3,z4,z945,z5]),(0,[z946,z0,z1,z3,z4,z5]),(0,[z310,z1,z3,z241,z5,z6]),(0,[z0,z1,z4,z17,z825,z6]),(0,[z0,z1,z947,z4,z5,z6])],[(0,[z0,z1,z3,z4,z5,z948]),(0,[z0,z1,z3,z4,z5,z949]),(0,[z18,z0,z1,z4,z93,z6]),(0,[z18,z0,z29,z111,z5,z6]),(0,[z0,z1,z3,z164,z44,z5])],[(0,[z40,z1,z35,z4,z5,z6]),(0,[z18,z0,z1,z4,z505,z6]),(0,[z0,z454,z1,z4,z17,z5]),(0,[z0,z1,z950,z4,z5,z6]),(0,[z951,z1,z3,z4,z5,z6]),(0,[z0,z1,z952,z4,z5,z6]),(0,[z0,z53,z600,z3,z4,z6])]],
   [[(0,[z0,z1,z3,z4,z953,z6]),(0,[z0,z1,z507,z75,z4,z5]),(0,[z0,z177,z3,z5,z84,z6]),(0,[z0,z1,z215,z17,z5,z6]),(0,[z18,z0,z1,z473,z4,z6]),(0,[z0,z1,z3,z4,z44,z121])],[(0,[z0,z1,z954,z4,z5,z6]),(0,[z0,z1,z3,z955,z5,z6]),(0,[z18,z0,z1,z301,z4,z6]),(0,[z18,z0,z1,z4,z570,z6]),(0,[z0,z1,z89,z98,z5,z6]),(0,[z0,z1,z4,z430,z17,z6])],[(0,[z0,z1,z956,z4,z5,z6]),(0,[z0,z1,z3,z215,z5,z220]),(0,[z0,z1,z115,z4,z156,z152]),(0,[z0,z1,z957,z3,z4,z6])],[(0,[z0,z958,z3,z4,z5,z6]),(0,[z142,z0,z3,z215,z5,z6]),(0,[z0,z1,z4,z5,z959,z6]),(0,[z0,z1,z960,z4,z5,z6]),(0,[z0,z1,z4,z17,z125,z6]),(0,[z18,z0,z1,z4,z156,z6]),(0,[z0,z1,z3,z4,z5,z46]),(0,[z0,z1,z392,z105,z112,z6])],[(0,[z43,z0,z3,z4,z259,z6]),(0,[z0,z29,z3,z111,z5,z6]),(0,[z1,z3,z961,z4,z5,z6])],[(0,[z92,z360,z1,z4,z128,z6]),(0,[z0,z3,z4,z962,z5,z6]),(0,[z0,z1,z3,z4,z963,z6]),(0,[z0,z1,z4,z10,z5,z6]),(0,[z18,z0,z52,z1,z4,z5]),(0,[z0,z1,z3,z4,z406,z6])],[(0,[z0,z1,z3,z4,z5,z964]),(0,[z0,z1,z3,z4,z5,z965]),(0,[z0,z966,z1,z3,z4,z5]),(0,[z92,z1,z3,z4,z829,z6]),(0,[z348,z0,z3,z4,z5,z84]),(0,[z560,z1,z3,z4,z5,z149]),(0,[z212,z300,z1,z3,z4,z6]),(0,[z18,z0,z1,z313,z4,z6]),(0,[z0,z1,z967,z3,z5,z6])],[(0,[z0,z1,z3,z4,z968,z6]),(0,[z0,z1,z3,z75,z5,z104]),(0,[z0,z969,z1,z3,z4,z5]),(0,[z0,z52,z1,z3,z4,z5]),(0,[z970,z0,z1,z4,z5,z6]),(0,[z0,z1,z3,z971,z5,z6])]],
   [[(0,[z0,z1,z3,z972,z5,z6]),(0,[z168,z0,z1,z4,z17,z6]),(0,[z0,z3,z303,z191,z4,z6]),(0,[z0,z1,z973,z4,z5,z6]),(0,[z18,z0,z1,z4,z355,z6]),(0,[z0,z1,z3,z144,z5,z104]),(0,[z0,z1,z34,z164,z5,z6])],[(0,[z348,z0,z1,z3,z4,z5]),(0,[z0,z974,z1,z3,z4,z5]),(0,[z18,z0,z1,z4,z578,z6]),(0,[z43,z3,z4,z261,z11,z6]),(0,[z0,z1,z80,z3,z4,z6])],[(0,[z0,z1,z975,z3,z4,z5]),(0,[z0,z1,z3,z28,z5,z6]),(0,[z127,z0,z1,z177,z3,z6]),(0,[z0,z976,z1,z4,z5,z6]),(0,[z0,z102,z254,z253,z4,z6]),(0,[z0,z1,z3,z4,z977,z6]),(0,[z1,z451,z4,z5,z261,z6]),(0,[z18,z0,z1,z4,z598,z6])],[(0,[z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z37]),(0,[z0,z1,z3,z112,z5,z205]),(0,[z0,z1,z837,z419,z4,z6]),(0,[z978,z1,z3,z4,z5,z6]),(0,[z18,z0,z1,z153,z4,z6]),(0,[z0,z1,z99,z4,z17,z6]),(0,[z0,z1,z3,z105,z119,z6])],[(0,[z0,z1,z3,z26,z5,z205]),(0,[z0,z1,z63,z75,z4,z5]),(0,[z113,z1,z166,z17,z5,z6]),(0,[z0,z1,z979,z3,z5,z6]),(0,[z18,z0,z1,z4,z443,z6]),(0,[z0,z31,z526,z3,z4,z5]),(0,[z0,z1,z4,z5,z752,z152]),(0,[z0,z1,z3,z122,z5,z104])],[(0,[z0,z1,z419,z507,z4,z6]),(0,[z0,z1,z272,z254,z3,z6])],[(0,[z0,z1,z716,z4,z5,z6]),(0,[z18,z0,z1,z4,z468,z6]),(0,[z18,z0,z1,z4,z588,z6]),(0,[z0,z114,z1,z4,z5,z291]),(0,[z174,z1,z4,z505,z5,z6])],[(0,[z0,z1,z3,z980,z5,z6]),(0,[z24,z1,z82,z4,z219,z6]),(0,[z27,z1,z3,z171,z4,z5])]],
   [[(0,[z0,z3,z4,z981,z5,z6]),(0,[z982,z0,z3,z4,z5,z6]),(0,[z0,z3,z191,z75,z4,z5]),(0,[z19,z1,z3,z26,z5,z6]),(0,[z0,z1,z3,z4,z983,z6]),(0,[z788,z18,z1,z4,z5,z6]),(0,[z18,z0,z1,z57,z70,z6]),(0,[z0,z1,z3,z171,z5,z104])],[(0,[z0,z360,z1,z4,z5,z6]),(0,[z18,z0,z1,z4,z377,z6]),(0,[z0,z94,z497,z4,z5,z95]),(0,[z0,z905,z3,z4,z5,z6])],[(0,[z0,z1,z4,z5,z984,z6]),(0,[z0,z1,z985,z4,z5,z6]),(0,[z212,z0,z102,z1,z4,z6]),(0,[z0,z94,z3,z4,z5,z401])],[(0,[z0,z986,z1,z3,z4,z5]),(0,[z0,z1,z3,z4,z5,z987]),(0,[z0,z1,z3,z5,z988,z6]),(0,[z1,z3,z4,z5,z989,z6]),(0,[z0,z1,z209,z254,z3,z4]),(0,[z0,z1,z3,z4,z990,z6]),(0,[z0,z1,z991,z4,z5,z6]),(0,[z0,z1,z3,z936,z5,z6]),(0,[z0,z238,z1,z4,z5,z6]),(0,[z0,z1,z120,z4,z22,z6])],[(0,[z0,z454,z1,z3,z303,z4]),(0,[z0,z1,z992,z4,z5,z6]),(0,[z0,z3,z4,z5,z761,z95])],[(0,[z0,z4,z17,z5,z84,z6]),(0,[z0,z1,z3,z4,z993,z6]),(0,[z212,z0,z1,z272,z3,z6]),(0,[z18,z0,z1,z4,z602,z6]),(1,[z18,z0,z1,z165,z6])],[(0,[z0,z994,z1,z3,z4,z5]),(0,[z0,z1,z4,z505,z67,z6]),(0,[z0,z1,z4,z825,z263,z6]),(0,[z0,z1,z3,z4,z5,z387])],[(0,[z995,z0,z1,z4,z5,z6]),(0,[z18,z0,z1,z215,z128,z6]),(0,[z832,z0,z1,z4,z5,z6]),(0,[z18,z0,z1,z4,z5,z996]),(0,[z18,z0,z1,z57,z6,z104])]],
   [[(0,[z18,z0,z1,z4,z346,z6]),(0,[z0,z1,z4,z997,z5,z6]),(0,[z0,z454,z1,z507,z4,z5]),(0,[z0,z1,z3,z4,z5,z998]),(0,[z0,z3,z4,z769,z11,z6]),(0,[z0,z52,z1,z4,z17,z5]),(0,[z18,z0,z1,z288,z4,z6]),(0,[z0,z1,z4,z156,z157,z6])],[(0,[z0,z999,z3,z4,z5,z6]),(0,[z0,z1,z3,z166,z5,z205]),(0,[z18,z0,z1,z4,z5,z220]),(0,[z0,z1,z4,z5,z825,z6])],[(0,[z92,z3,z4,z84,z128,z6]),(0,[z0,z1,z4,z843,z128,z6]),(0,[z348,z0,z1,z4,z17,z5]),(0,[z212,z0,z1,z209,z3,z4]),(0,[z1,z3,z4,z1000,z5,z6]),(0,[z0,z1,z80,z4,z17,z6]),(0,[z0,z1,z3,z4,z1001,z6])],[(0,[z0,z1,z3,z4,z5,z1002]),(0,[z0,z1,z412,z3,z5,z262]),(0,[z0,z1003,z1,z3,z4,z5]),(0,[z0,z1,z4,z17,z5,z876]),(0,[z0,z107,z1,z17,z5,z108]),(0,[z0,z1,z3,z105,z112,z6]),(0,[z0,z1,z3,z4,z774,z6])],[(0,[z18,z0,z1,z4,z5,z205]),(0,[z0,z3,z4,z5,z1004,z6]),(0,[z9,z18,z0,z1,z57,z6]),(0,[z43,z0,z451,z4,z11,z6]),(0,[z18,z0,z1,z4,z179,z6]),(0,[z18,z0,z1,z395,z4,z6])],[(0,[z113,z1,z3,z166,z5,z6]),(0,[z0,z1,z3,z347,z5,z104]),(0,[z0,z53,z4,z17,z51,z6]),(0,[z18,z0,z1,z4,z22,z6]),(0,[z18,z0,z196,z1,z4,z6])],[(0,[z27,z1,z3,z4,z5,z88]),(0,[z18,z300,z1,z4,z5,z6]),(1,[z832,z0,z1,z4,z6]),(0,[z0,z94,z4,z17,z5,z95]),(0,[z18,z0,z107,z1,z5,z108])],[(0,[z0,z1,z3,z1005,z5,z6]),(0,[z0,z1,z1006,z4,z5,z6]),(0,[z0,z1,z3,z4,z1007,z6]),(0,[z417,z0,z1,z57,z3,z6])]],
   [[(0,[z0,z1,z16,z68,z5,z6]),(0,[z0,z1,z57,z3,z5,z387])],[(0,[z0,z3,z4,z5,z84,z6]),(0,[z0,z1,z3,z5,z1008,z6]),(0,[z0,z1,z1009,z4,z5,z6]),(0,[z18,z0,z568,z1,z4,z6]),(0,[z0,z1,z4,z38,z156,z6])],[(0,[z0,z1,z3,z4,z1010,z6]),(0,[z0,z1,z3,z4,z1011,z6]),(0,[z0,z1,z3,z1012,z5,z6]),(0,[z0,z1,z3,z4,z1013,z6]),(0,[z18,z0,z666,z1,z4,z6]),(0,[z0,z1,z3,z1014,z5,z6]),(0,[z0,z1,z222,z105,z4,z6])],[(0,[z0,z1,z4,z17,z219,z6]),(0,[z0,z1,z75,z4,z17,z5]),(0,[z0,z1,z3,z4,z5,z1015]),(0,[z1,z412,z3,z5,z261,z6]),(0,[z52,z1,z3,z4,z5,z261]),(0,[z18,z0,z1,z165,z4,z6])],[(0,[z0,z1,z4,z5,z1016,z6]),(0,[z0,z114,z1,z209,z4,z5]),(0,[z0,z388,z1,z307,z3,z5]),(0,[z0,z180,z235,z4,z5,z6]),(0,[z0,z1,z412,z3,z5,z6]),(0,[z43,z0,z4,z17,z11,z6]),(0,[z310,z18,z1,z4,z5,z6])],[(0,[z348,z18,z0,z1,z4,z5]),(0,[z0,z1,z99,z3,z4,z220]),(0,[z0,z1,z16,z521,z5,z6]),(0,[z43,z0,z3,z241,z11,z6]),(0,[z310,z3,z4,z51,z5,z6]),(0,[z0,z1,z57,z3,z774,z6])],[(0,[z0,z1,z3,z4,z5,z1017]),(0,[z0,z1,z419,z3,z4,z6]),(0,[z0,z1,z4,z862,z5,z6]),(0,[z0,z1018,z3,z4,z5,z6]),(0,[z1019,z0,z1,z3,z4,z5]),(0,[z0,z1,z4,z1020,z5,z6]),(0,[z0,z1,z3,z105,z112,z387])],[(0,[z0,z1,z4,z5,z1021,z6]),(0,[z1,z3,z166,z747,z5,z6]),(0,[z0,z1,z57,z3,z684,z6]),(0,[z0,z1,z177,z17,z5,z6]),(0,[z0,z1,z1022,z4,z5,z6]),(0,[z0,z233,z4,z117,z5,z6])]],
   [[(0,[z0,z1,z1023,z4,z5,z6]),(0,[z0,z1,z1024,z4,z5,z6]),(0,[z18,z36,z1,z26,z5,z6]),(0,[z0,z1,z4,z5,z1025,z6]),(0,[z1026,z1,z3,z4,z5,z6])],[(0,[z0,z1,z3,z1027,z5,z6]),(0,[z36,z1,z3,z747,z5,z6]),(0,[z18,z0,z490,z4,z5,z6]),(0,[z0,z454,z490,z3,z4,z5]),(0,[z0,z1,z3,z4,z5,z1028]),(0,[z0,z1,z4,z1029,z5,z6])],[(0,[z0,z1,z3,z1030,z5,z6]),(0,[z1,z1031,z3,z4,z5,z6]),(0,[z9,z0,z3,z30,z5,z6]),(0,[z0,z1,z1032,z3,z5,z6]),(0,[z1033,z1,z3,z4,z5,z6])],[(0,[z0,z1,z3,z4,z44,z305]),(1,[z0,z1,z4,z825,z6])],[(0,[z0,z1034,z1,z4,z5,z6]),(0,[z300,z1,z209,z3,z4,z5]),(0,[z0,z1,z209,z3,z4,z5]),(0,[z0,z1,z3,z4,z769,z6]),(0,[z0,z94,z478,z3,z4,z5])],[(0,[z0,z1,z3,z5,z1035,z6]),(0,[z0,z1036,z1,z4,z5,z6]),(0,[z0,z1,z4,z1037,z5,z6]),(0,[z212,z0,z114,z1,z4,z6]),(0,[z0,z1,z3,z4,z5,z1038]),(0,[z749,z0,z1,z3,z5,z6])],[(0,[z18,z36,z0,z1,z57,z6]),(0,[z348,z142,z0,z3,z4,z5]),(0,[z0,z1,z1039,z4,z5,z6]),(0,[z0,z94,z3,z4,z5,z761]),(0,[z0,z1,z392,z4,z5,z46])],[(0,[z509,z18,z0,z1,z4,z6]),(0,[z0,z1,z3,z4,z1040,z6]),(0,[z0,z1,z177,z3,z5,z220]),(0,[z0,z1041,z1,z4,z5,z6]),(0,[z148,z212,z0,z1,z4,z6]),(0,[z0,z1,z89,z64,z5,z6]),(0,[z18,z0,z1,z4,z317,z6])]],
   [[(0,[z50,z43,z18,z0,z4,z6]),(0,[z142,z0,z360,z4,z5,z6]),(0,[z142,z0,z177,z3,z5,z6]),(0,[z18,z0,z1,z4,z172,z6]),(0,[z18,z0,z1,z4,z71,z6]),(0,[z21,z0,z1,z3,z164,z5])],[(0,[z0,z1,z183,z4,z5,z6]),(0,[z92,z1,z3,z4,z220,z128]),(0,[z0,z1,z3,z4,z1042,z6]),(0,[z310,z43,z3,z4,z5,z6]),(0,[z0,z3,z4,z5,z32,z761]),(0,[z0,z1,z1043,z17,z5,z6])],[(0,[z0,z1,z215,z172,z5,z6]),(0,[z18,z96,z1,z4,z87,z6]),(0,[z18,z0,z1,z4,z5,z755])],[(0,[z0,z1,z3,z75,z28,z5]),(0,[z18,z127,z1,z4,z87,z6]),(0,[z0,z1,z57,z3,z583,z6])],[(0,[z0,z1,z3,z4,z1044,z6]),(0,[z0,z1045,z3,z4,z5,z6]),(0,[z0,z1,z3,z144,z28,z5]),(0,[z0,z1,z770,z4,z5,z6]),(0,[z0,z1,z912,z460,z4,z6]),(0,[z18,z0,z1,z435,z4,z6])],[(0,[z0,z1,z4,z5,z1046,z6]),(0,[z18,z0,z1,z241,z5,z6]),(0,[z18,z0,z1,z4,z34,z6]),(0,[z0,z1,z4,z278,z5,z46])],[(0,[z0,z1,z1047,z3,z5,z6]),(0,[z9,z18,z0,z30,z5,z6]),(0,[z0,z1,z392,z4,z5,z6])],[(0,[z18,z0,z1,z476,z4,z6]),(0,[z0,z1,z4,z1048,z5,z6]),(0,[z0,z1,z419,z4,z17,z6]),(0,[z0,z1,z3,z4,z5,z778]),(0,[z310,z1,z451,z4,z5,z6]),(0,[z606,z0,z180,z4,z5,z6])]],
   [[(0,[z0,z3,z191,z4,z5,z6]),(0,[z0,z1,z3,z747,z5,z6]),(0,[z0,z1049,z1,z4,z5,z6]),(0,[z0,z3,z936,z4,z5,z6]),(0,[z18,z0,z1,z412,z5,z6])],[(0,[z0,z1,z1050,z3,z5,z6]),(0,[z50,z448,z3,z4,z5,z6]),(0,[z0,z1,z209,z4,z5,z152]),(0,[z302,z0,z1,z98,z5,z6]),(0,[z0,z114,z1,z4,z5,z752]),(0,[z0,z1,z3,z4,z1051,z6]),(0,[z0,z1,z4,z1052,z5,z6])],[(0,[z1,z82,z705,z4,z5,z6]),(0,[z0,z1,z3,z105,z311,z6]),(0,[z212,z0,z388,z1,z3,z4]),(0,[z18,z0,z1,z4,z681,z6]),(0,[z18,z1,z925,z4,z5,z6]),(0,[z0,z1,z4,z777,z5,z6]),(0,[z0,z1,z344,z357,z5,z6]),(0,[z320,z0,z1,z4,z17,z6])],[(0,[z18,z0,z1,z4,z566,z6]),(0,[z0,z4,z172,z5,z84,z6]),(0,[z0,z3,z30,z936,z5,z6])],[(0,[z0,z360,z1,z4,z5,z220])],[(0,[z24,z1,z82,z4,z5,z6]),(0,[z0,z1,z3,z1053,z4,z6]),(0,[z0,z1,z3,z4,z1054,z6]),(0,[z18,z0,z1,z4,z687,z6]),(0,[z0,z388,z1,z254,z3,z4]),(0,[z0,z1,z3,z4,z1055,z6]),(0,[z0,z1,z4,z278,z5,z6]),(0,[z934,z1,z4,z17,z5,z6])],[(0,[z0,z1,z3,z1056,z5,z6]),(0,[z0,z1057,z3,z4,z5,z6]),(0,[z24,z1,z716,z4,z5,z6])],[(0,[z0,z490,z419,z3,z4,z6]),(0,[z0,z490,z3,z303,z4,z6]),(0,[z142,z3,z4,z87,z5,z6]),(0,[z18,z0,z1,z307,z5,z6]),(0,[z0,z1,z3,z5,z1058,z6]),(0,[z0,z29,z341,z3,z5,z6]),(0,[z9,z0,z3,z936,z5,z6]),(0,[z0,z1,z3,z144,z5,z801])]],
   [[(0,[z92,z1,z3,z4,z259,z6]),(0,[z0,z1,z1059,z3,z4,z6]),(0,[z1060,z0,z1,z3,z4,z6]),(0,[z0,z1,z307,z3,z5,z6]),(0,[z0,z1,z4,z1061,z5,z6])],[(0,[z113,z18,z0,z1,z57,z6]),(0,[z18,z0,z1,z4,z843,z6]),(0,[z0,z1,z1062,z3,z5,z6]),(0,[z0,z1,z392,z4,z5,z387])],[(0,[z0,z1,z3,z4,z1063,z5]),(0,[z92,z1,z3,z4,z128,z6]),(0,[z0,z1064,z1,z3,z4,z5])],[(0,[z0,z1,z1065,z4,z5,z6]),(0,[z92,z142,z3,z4,z128,z6]),(0,[z1,z285,z254,z3,z4,z6]),(0,[z0,z1,z3,z4,z1066,z6]),(0,[z0,z1,z3,z1067,z5,z6]),(0,[z0,z107,z1,z3,z5,z400])],[(0,[z40,z1,z716,z4,z5,z6]),(0,[z36,z1,z26,z17,z5,z6]),(0,[z0,z419,z3,z191,z4,z6]),(0,[z18,z0,z1,z4,z474,z6]),(0,[z0,z1,z497,z4,z5,z6]),(0,[z0,z1,z1068,z3,z4,z6]),(0,[z43,z0,z3,z4,z769,z6]),(0,[z43,z0,z97,z3,z4,z6]),(0,[z18,z0,z1,z618,z4,z6]),(0,[z0,z114,z1,z460,z4,z5]),(0,[z0,z1,z222,z4,z5,z6]),(0,[z18,z0,z1,z4,z589,z6])],[(0,[z0,z1,z1069,z4,z5,z6]),(0,[z18,z0,z1,z4,z627,z6]),(0,[z18,z0,z1,z4,z8,z6]),(0,[z0,z1,z3,z28,z44,z5]),(0,[z0,z391,z235,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z262]),(0,[z18,z0,z1,z3,z4,z46]),(1,[z0,z1,z3,z5,z801])],[(0,[z50,z3,z4,z482,z5,z6]),(0,[z212,z1,z285,z3,z4,z6]),(0,[z0,z1,z4,z17,z44,z121])],[(0,[z0,z102,z253,z4,z5,z6]),(0,[z0,z1,z412,z17,z5,z6]),(0,[z18,z0,z1,z4,z255,z6]),(0,[z0,z1,z115,z4,z156,z6]),(0,[z0,z1,z3,z774,z70,z6])]],
   [[(0,[z1070,z0,z1,z4,z5,z6]),(0,[z43,z18,z136,z0,z4,z6]),(0,[z113,z18,z1,z166,z5,z6]),(0,[z0,z1,z3,z1071,z5,z6]),(0,[z832,z0,z1,z460,z4,z6]),(0,[z0,z1,z4,z278,z5,z387])],[(0,[z348,z0,z1,z3,z215,z5]),(0,[z27,z1,z3,z4,z5,z602]),(0,[z0,z1,z3,z4,z5,z1072]),(0,[z0,z1,z4,z17,z5,z46])],[(0,[z1073,z0,z1,z4,z5,z6]),(1,[z0,z1,z725,z5,z6]),(0,[z18,z0,z1,z4,z495,z6]),(0,[z0,z1,z4,z44,z413,z121])],[(0,[z0,z1,z711,z4,z5,z6]),(0,[z18,z0,z1,z4,z46,z6]),(0,[z18,z0,z1,z4,z45,z6]),(0,[z0,z1,z1074,z4,z5,z6]),(0,[z0,z1,z3,z4,z856,z121])],[(0,[z18,z0,z1,z4,z67,z6]),(0,[z0,z1075,z3,z4,z5,z6]),(0,[z0,z3,z4,z5,z84,z220]),(0,[z0,z1,z3,z4,z317,z6]),(0,[z0,z1,z3,z4,z1076,z6]),(0,[z0,z1,z1077,z4,z5,z6])],[(0,[z143,z668,z1,z3,z4,z5]),(0,[z0,z3,z936,z111,z5,z6]),(0,[z0,z1078,z1,z4,z5,z6]),(0,[z0,z1,z4,z1079,z5,z6])],[(0,[z300,z1,z3,z4,z5,z6]),(0,[z0,z1080,z1,z4,z5,z6]),(0,[z18,z0,z1,z177,z4,z6]),(0,[z348,z0,z1,z177,z3,z5]),(0,[z1081,z1,z3,z4,z5,z6]),(0,[z0,z1082,z1,z4,z5,z6])],[(0,[z0,z1,z63,z303,z4,z6]),(0,[z0,z53,z3,z4,z769,z6]),(0,[z0,z1,z80,z64,z4,z6]),(0,[z0,z1083,z3,z4,z5,z6]),(0,[z0,z1,z3,z611,z5,z108])]],
   [[(0,[z0,z1,z1084,z4,z5,z6]),(0,[z0,z1,z1085,z4,z5,z6])],[(0,[z0,z1,z4,z17,z5,z6]),(0,[z0,z1,z4,z17,z5,z37]),(0,[z0,z1,z133,z17,z5,z6]),(0,[z0,z102,z209,z253,z4,z5]),(0,[z0,z1,z4,z5,z752,z6]),(0,[z0,z1,z3,z4,z856,z44])],[(0,[z0,z1,z1086,z4,z5,z6]),(0,[z0,z107,z1,z3,z75,z5]),(0,[z1087,z0,z1,z3,z4,z6]),(0,[z0,z1,z3,z241,z5,z6]),(0,[z43,z18,z0,z53,z4,z6]),(0,[z0,z1,z1088,z4,z5,z6])],[(0,[z0,z1,z3,z4,z5,z1089]),(0,[z0,z63,z191,z4,z5,z6]),(0,[z0,z1,z725,z68,z5,z6]),(0,[z0,z3,z4,z5,z1090,z6])],[(0,[z0,z1,z307,z209,z3,z5]),(0,[z18,z0,z1,z4,z44,z108]),(0,[z0,z1,z1091,z4,z5,z6])],[(0,[z0,z1,z4,z172,z219,z6]),(0,[z0,z1,z1092,z4,z5,z6]),(0,[z0,z233,z253,z4,z5,z6])],[(0,[z0,z1,z3,z4,z1093,z6]),(0,[z0,z1,z1094,z3,z4,z6]),(0,[z0,z1,z64,z14,z5,z6]),(0,[z0,z1,z64,z4,z67,z6]),(0,[z24,z1,z329,z4,z5,z6]),(0,[z18,z0,z454,z1,z4,z5]),(0,[z18,z0,z1,z177,z128,z6]),(0,[z0,z1,z272,z3,z5,z6]),(0,[z0,z388,z1,z3,z4,z5]),(0,[z0,z1,z254,z301,z4,z6]),(0,[z0,z1,z120,z4,z44,z6])],[(0,[z0,z1095,z1,z3,z4,z5]),(0,[z102,z285,z253,z4,z5,z6]),(0,[z0,z1,z4,z17,z207,z6]),(0,[z18,z0,z1,z4,z825,z6])]],
   [[(0,[z143,z18,z0,z1,z4,z44]),(0,[z0,z1,z3,z1043,z5,z6]),(0,[z1,z3,z4,z5,z6,z1096]),(0,[z18,z0,z1,z489,z4,z6])],[(0,[z0,z1,z129,z4,z128,z6]),(0,[z0,z1,z177,z172,z5,z6]),(0,[z0,z1,z1097,z4,z5,z6])],[(0,[z113,z0,z1,z419,z3,z6]),(0,[z1098,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z1099]),(0,[z18,z0,z1003,z1,z4,z5])],[(0,[z0,z1,z3,z4,z1100,z5]),(0,[z0,z1,z4,z1101,z5,z6]),(0,[z1,z3,z4,z5,z1102,z6]),(0,[z0,z1,z3,z4,z1103,z6]),(0,[z0,z1,z57,z3,z70,z6])],[(0,[z36,z1,z3,z303,z26,z6]),(0,[z36,z1,z3,z75,z26,z5]),(0,[z0,z1,z4,z17,z5,z387])],[(0,[z0,z1104,z3,z4,z5,z6]),(1,[z0,z3,z936,z5,z6]),(0,[z18,z0,z53,z4,z51,z6])],[(0,[z1105,z0,z1,z4,z5,z6]),(0,[z0,z1,z3,z4,z1106,z6]),(0,[z0,z1,z3,z1107,z5,z6]),(0,[z1,z3,z4,z5,z6,z1108]),(0,[z0,z1,z17,z5,z729,z6])],[(0,[z1,z3,z4,z5,z778,z88]),(0,[z1109,z1,z3,z4,z5,z6]),(0,[z1110,z1,z3,z4,z5,z6])]],
   [[(0,[z0,z1,z3,z1111,z4,z5]),(0,[z388,z1,z285,z3,z4,z5]),(0,[z18,z212,z0,z1,z4,z6]),(0,[z18,z0,z1,z4,z44,z6])],[(0,[z0,z1,z3,z4,z1112,z6]),(0,[z0,z1,z3,z4,z1113,z6]),(0,[z1,z3,z4,z5,z829,z6]),(0,[z1,z272,z285,z3,z5,z6]),(0,[z0,z1,z253,z4,z156,z6]),(0,[z212,z0,z1,z307,z3,z6]),(0,[z0,z1,z3,z4,z1114,z6]),(0,[z0,z1,z4,z34,z5,z6]),(0,[z0,z1,z3,z105,z774,z6])],[(0,[z174,z1,z35,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z1115]),(0,[z0,z1,z3,z4,z5,z1116]),(0,[z18,z0,z388,z1,z4,z5]),(0,[z1117,z1,z3,z4,z5,z6]),(0,[z0,z1,z235,z4,z156,z6]),(0,[z1,z3,z4,z5,z262,z261]),(0,[z0,z1,z1118,z3,z4,z6]),(0,[z18,z0,z1,z57,z4,z6])],[(0,[z0,z1,z3,z4,z5,z1119]),(0,[z0,z1,z1120,z4,z5,z6]),(0,[z0,z1,z307,z17,z5,z6]),(0,[z18,z0,z1,z4,z22,z44]),(0,[z18,z0,z1,z164,z5,z6]),(0,[z0,z1,z3,z4,z156,z6])],[(0,[z0,z1,z57,z3,z687,z6]),(0,[z27,z1,z4,z17,z5,z88]),(0,[z0,z1,z3,z4,z1121,z6]),(0,[z0,z1,z344,z68,z5,z6]),(0,[z1122,z0,z1,z4,z5,z6]),(0,[z0,z1,z3,z5,z774,z6])],[(0,[z1123,z0,z1,z3,z4,z5]),(0,[z0,z1,z3,z4,z5,z1124]),(0,[z0,z102,z307,z253,z5,z6]),(0,[z0,z1125,z1,z3,z4,z5]),(0,[z0,z31,z3,z4,z5,z32]),(0,[z18,z0,z732,z1,z4,z5]),(0,[z0,z1,z144,z17,z5,z104]),(0,[z0,z1,z4,z1126,z5,z6])],[(0,[z9,z0,z485,z3,z5,z6]),(0,[z18,z0,z1,z4,z642,z6]),(0,[z0,z1,z222,z57,z70,z6])],[(0,[z0,z490,z3,z4,z5,z6]),(0,[z36,z454,z1,z3,z26,z5]),(0,[z0,z191,z4,z17,z5,z6]),(0,[z0,z388,z1,z4,z17,z5]),(0,[z0,z94,z460,z4,z5,z95]),(0,[z0,z1,z89,z725,z5,z6]),(0,[z339,z333,z1,z4,z5,z6]),(0,[z18,z0,z1,z344,z4,z6])]],
   [[(0,[z1105,z0,z1,z419,z4,z6]),(0,[z0,z1,z1127,z4,z5,z6])],[(0,[z0,z29,z3,z626,z5,z6]),(0,[z0,z1,z3,z4,z5,z1128]),(0,[z142,z0,z99,z3,z4,z6]),(0,[z142,z18,z0,z4,z128,z6]),(0,[z18,z0,z1,z4,z504,z6]),(0,[z0,z1,z16,z195,z5,z6]),(0,[z0,z1,z3,z4,z5,z1129])],[(0,[z1,z838,z3,z4,z5,z6]),(0,[z0,z1,z35,z4,z67,z6]),(0,[z0,z1,z272,z209,z3,z5]),(0,[z18,z0,z1,z4,z777,z6]),(0,[z161,z1,z4,z5,z595,z6])],[(0,[z40,z1,z427,z4,z5,z6]),(0,[z0,z1,z507,z4,z5,z6]),(0,[z142,z18,z0,z3,z4,z6]),(0,[z0,z1,z99,z301,z4,z6]),(0,[z18,z0,z1,z22,z164,z6])],[(0,[z113,z1,z3,z279,z5,z6]),(0,[z0,z1,z3,z4,z5,z1130]),(0,[z0,z1,z3,z545,z5,z104])],[(0,[z40,z333,z1,z4,z5,z6]),(0,[z92,z18,z1,z4,z128,z6])],[(0,[z18,z0,z1,z4,z530,z6]),(1,[z0,z1,z4,z5,z752])],[(0,[z0,z1,z3,z4,z829,z6]),(0,[z0,z1,z1131,z4,z5,z6])]],
   [[(0,[z0,z1,z3,z1132,z5,z6]),(0,[z0,z1,z3,z1133,z5,z6]),(0,[z0,z1,z3,z4,z1134,z6]),(0,[z0,z1,z3,z5,z1135,z6]),(0,[z1136,z1,z3,z4,z5,z6]),(0,[z0,z1,z241,z17,z5,z6]),(0,[z0,z52,z1,z4,z10,z5]),(0,[z0,z1,z3,z1137,z5,z6])],[(0,[z50,z182,z3,z4,z5,z6]),(0,[z0,z1,z16,z317,z68,z6]),(0,[z0,z1,z3,z5,z801,z104])],[(0,[z50,z73,z3,z4,z5,z6]),(0,[z0,z1,z4,z1138,z5,z6])],[(0,[z50,z535,z3,z4,z5,z6]),(0,[z0,z1139,z3,z4,z5,z6]),(0,[z0,z1,z3,z1140,z5,z6])],[(0,[z0,z1,z3,z4,z5,z1141]),(0,[z0,z1142,z1,z3,z4,z5]),(0,[z0,z1,z3,z4,z1143,z6]),(0,[z0,z1,z3,z4,z5,z1144]),(0,[z0,z1,z1145,z4,z5,z6]),(0,[z18,z0,z1,z4,z91,z6]),(0,[z0,z1,z3,z28,z5,z88]),(0,[z18,z27,z0,z1,z4,z44]),(0,[z0,z1,z4,z5,z1146,z6]),(0,[z212,z0,z1,z4,z6,z152])],[(0,[z18,z0,z1,z4,z538,z6]),(0,[z0,z1,z1147,z4,z5,z6]),(0,[z0,z1,z105,z278,z112,z6])],[(0,[z18,z0,z1,z4,z198,z6]),(0,[z0,z1,z3,z4,z1148,z6]),(0,[z0,z1,z4,z1149,z5,z6]),(0,[z0,z1,z1150,z4,z5,z6]),(1,[z0,z3,z4,z769,z6]),(0,[z0,z1,z4,z5,z1151,z6])],[(0,[z0,z1,z63,z4,z5,z6]),(0,[z18,z0,z1,z215,z5,z6]),(0,[z0,z1,z3,z4,z5,z996]),(0,[z0,z711,z253,z4,z5,z6]),(0,[z1152,z0,z1,z4,z5,z6]),(0,[z1,z3,z241,z5,z261,z6])]]]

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
theorem pb0 : chunkB SB 1 ((bkA.flatten.flatten.drop 0).take 519) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb1 : chunkB SB 1 ((bkA.flatten.flatten.drop 519).take 516) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb2 : chunkB SB 1 ((bkA.flatten.flatten.drop 1035).take 190) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pbend : ((bkA.flatten.flatten.drop 1225)).isEmpty = true := by
  decide +kernel

theorem windowsB : windowsG (chunkB SB 1) bkA.flatten.flatten 0 [519, 516, 190] = true :=
  windowsG_cons pb0 (windowsG_cons pb1 (windowsG_cons pb2 (windowsG_nil pbend)))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc0 : chunkOK 5 ((bkB.flatten.drop 0).take 96).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc1 : chunkOK 5 ((bkB.flatten.drop 96).take 93).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc2 : chunkOK 5 ((bkB.flatten.drop 189).take 67).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pcend : ((bkB.flatten.drop 256)).isEmpty = true := by
  decide +kernel

theorem windowsC : windowsF 5 bkB.flatten 0 [96, 93, 67] = true :=
  windowsF_cons pc0 (windowsF_cons pc1 (windowsF_cons pc2 (windowsF_nil pcend)))

theorem reject : search 8 rows = false :=
  search_false_C2 (dp := 0) (J := 5) (d := 2) (g1 := 8) (nb1 := 256) (g2 := 8) (nb2 := 256) (by norm_num) gf windowsC windowsB windowsA

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem witness_ok : ∀ x : Fin 6 → Bool, Circuit.eval witness (List.ofFn x) = target x := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem sample_ok : ∀ k : Fin 256, target (fun i => (rows.getD i.val 0)[k.val]) = (~~~goal)[k.val] := by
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

end PEqualNP.Outside.L_meta_84701

theorem PEqualNP.Outside.L_meta_84701 :
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3939033280 * 2 ^ 32 + 3900751872) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3939033280 * 2 ^ 32 + 3900751872) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_84701.solve