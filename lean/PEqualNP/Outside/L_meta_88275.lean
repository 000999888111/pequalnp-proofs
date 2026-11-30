import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_88275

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
  Nat.testBit (4008241832 * 2 ^ 32 + 4008241288) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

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
  [(0x0008503340c34354#64 ++ 0x0002140cd030d0d5#64 ++ 0xb918f1ffd1c7c7ff#64 ++ 0xee463c7ff471f1ff#64 : BitVec 256),
   (0x08632688861898a9#64 ++ 0x0218c9a22186262a#64 ++ 0xfee73e88ee38f8ff#64 ++ 0xffb9cfa23b8e3e3f#64 : BitVec 256),
   (0x13058b0d302d2d32#64 ++ 0x04c162c34c0b4b4c#64 ++ 0xdb07cf0f303f3f32#64 ++ 0xf6c1f3c3cc0fcfcc#64 : BitVec 256),
   (0x23b00dd03b4036c0#64 ++ 0x08ec03740ed00db0#64 ++ 0xeff80ff03fc03fc1#64 ++ 0xfbfe03fc0ff00ff0#64 : BitVec 256),
   (0x47def0003db6c000#64 ++ 0x11f7bc000f6db000#64 ++ 0x77fff0003fffc003#64 ++ 0xddfffc000ffff000#64 : BitVec 256),
   (0x87ffffeec0000000#64 ++ 0x21fffffbb0000000#64 ++ 0x87ffffffc0000003#64 ++ 0xa1fffffff0000000#64 : BitVec 256)]

def witness : Circuit :=
  ⟨[⟨.and, [0, 1]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [8, 4]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [6, 10]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [12, 9]⟩, ⟨.or, [11, 13]⟩, ⟨.and, [7, 14]⟩], 15⟩

def mkw (a b c d : BitVec 64) : W := a ++ b ++ c ++ d

def z0 : W := mkw 0x0008503340c34354 0x0002140cd030d0d5 0xb918f1ffd1c7c7ff 0xee463c7ff471f1ff

def z1 : W := mkw 0x08632688861898a9 0x0218c9a22186262a 0xfee73e88ee38f8ff 0xffb9cfa23b8e3e3f

def z2 : W := mkw 0x13058b0d302d2d32 0x04c162c34c0b4b4c 0xdb07cf0f303f3f32 0xf6c1f3c3cc0fcfcc

def z3 : W := mkw 0x23b00dd03b4036c0 0x08ec03740ed00db0 0xeff80ff03fc03fc1 0xfbfe03fc0ff00ff0

def z4 : W := mkw 0x400000000d92c000 0x100000000364b000 0x200000000fc0c000 0x0800000003f03000

def z5 : W := mkw 0x47def0003db6c000 0x11f7bc000f6db000 0x77fff0003fffc003 0xddfffc000ffff000

def z6 : W := mkw 0x87ffffeec0000000 0x21fffffbb0000000 0x87ffffffc0000003 0xa1fffffff0000000

def z7 : W := mkw 0x10010b0d00092d32 0x040042c340024b4c 0x9900cf0f10073f32 0xe64033c3c401cfcc

def z8 : W := mkw 0x0000000000000000 0x0000000000000000 0x811801f000000001 0xa046007c00000000

def z9 : W := mkw 0x0008502240000000 0x0002140890000000 0x8118f1ffc0000003 0xa0463c7ff0000000

def z10 : W := mkw 0x20b004d00b4012c0 0x082c013402d004b0 0x24f800f00fc000c1 0x093e003c03f00030

def z11 : W := mkw 0x0001020900090930 0x000040824002424c 0xdb07cf0f303f3f32 0xf6c1f3c3cc0fcfcc

def z12 : W := mkw 0x086b76bbc6dbdbfd 0x021addaef1b6f6ff 0xffffffffffffffff 0xffffffffffffffff

def z13 : W := mkw 0x57dffb0d3dbfed32 0x15f7fec34f6ffb4c 0xffffff0f3fffff33 0xffffffc3cfffffcc

def z14 : W := mkw 0x80210feec0000000 0x200843fbb0000000 0x80000fffc0000000 0x200003fff0000000

def z15 : W := mkw 0x83258feec0000000 0x20c963fbb0000000 0x8307cfffc0000002 0xa0c1f3fff0000000

def z16 : W := mkw 0x0300090030002400 0x00c002400c000900 0xcb000f0030003f00 0xf2c003c00c000fc0

def z17 : W := mkw 0xa7ffffeefb003480 0x29fffffbbec00d20 0xc7ffffffee003803 0xb1fffffffb800e00

def z18 : W := mkw 0x0842200084108009 0x0210880021042002 0x00003000c000c00c 0x00000c0030003003

def z19 : W := mkw 0x1b258f8db22d3dbb 0x06c963e36c8b4f6e 0xdb07cf8ff03f3ffe 0xf6c1f3e3fc0fcfff

def z20 : W := mkw 0x0304800030240000 0x00c120000c090000 0x5307c000303f0002 0xd4c1f0000c0fc000

def z21 : W := mkw 0x03b85df340c34354 0x00ee177cd030d0d5 0xbff8ffffd1c7c7ff 0xeffe3ffff471f1ff

def z22 : W := mkw 0x87ffffeec0000000 0x21fffffbb0000000 0x06e7fe0fc0000002 0x01b9ff83f0000000

def z23 : W := mkw 0x400000113df7c354 0x100000044f7df0d5 0x780000003fffc7fc 0x5e0000000ffff1ff

def z24 : W := mkw 0x1005820d002d0932 0x04016083400b424c 0x1007c00f003f0032 0x0401f003c00fc00c

def z25 : W := mkw 0x0001020800080820 0x0000408200020208 0xda070e0820383832 0xf681c382080e0e0c

def z26 : W := mkw 0xc7ffffeefdb6c000 0x31fffffbbf6db000 0xf7ffffffffffc003 0xfdfffffffffff000

def z27 : W := mkw 0xc7def9667db6c000 0x31f7be599f6db000 0x77fff1773fffc003 0xddfffc5dcffff000

def z28 : W := mkw 0x03058b0c00000000 0x00c162c300000000 0x8307cf0f00000002 0xa0c1f3c3c0000000

def z29 : W := mkw 0x84fa74e2c0000000 0x213e9d38b0000000 0x04f830f0c0000001 0x013e0c3c30000000

def z30 : W := mkw 0x200000103b4036c0 0x080000040ed00db0 0x680000003fc03fc0 0x5a0000000ff00ff0

def z31 : W := mkw 0x0008502240824000 0x0002140890209000 0xb118f1ffd1c7c003 0xec463c7ff471f000

def z32 : W := mkw 0x23b00dd03b4036c0 0x08ec03740ed00db0 0xfff83ff8ffc0ffff 0xfffe0ffe3ff03fff

def z33 : W := mkw 0x47def0227db6c000 0x11f7bc089f6db000 0xf7fff1ffffffc003 0xfdfffc7ffffff000

def z34 : W := mkw 0x20200dd03b4036c0 0x080803740ed00db0 0xe8000ff03fc03fc0 0x7a0003fc0ff00ff0

def z35 : W := mkw 0x079cd00000000000 0x01e7340000000000 0x0118c00000000000 0x0046300000000000

def z36 : W := mkw 0x23b85df27b4036c0 0x08ee177c9ed00db0 0xeff8ffffffc03fc3 0xfbfe3ffffff00ff0

def z37 : W := mkw 0x23b00dd03b4036c0 0x08ec03740ed00db0 0x6ee00e003fc03fc0 0x5bb803800ff00ff0

def z38 : W := mkw 0x07def00000000000 0x01f7bc0000000000 0x07fff00000000003 0x81fffc0000000000

def z39 : W := mkw 0x87fa7de2c0000000 0x21fe9f78b0000000 0x87f83ff0c0000001 0xa1fe0ffc30000000

def z40 : W := mkw 0x23b00dd03b4036c0 0x08ec03740ed00db0 0x66f80ef02fc038c1 0x19be03bc0bf00e30

def z41 : W := mkw 0x84fa74e2c0000000 0x213e9d38b0000000 0x85f8f1ffc0000003 0xa17e3c7ff0000000

def z42 : W := mkw 0x23b85df37bc377d4 0x08ee177cdef0ddf5 0xfff8ffffffc7ffff 0xfffe3ffffff1ffff

def z43 : W := mkw 0x87ffffeef0002400 0x21fffffbbc000900 0xcffffffff0003f03 0xf3fffffffc000fc0

def z44 : W := mkw 0x23b48dd03b6436c0 0x08ed23740ed90db0 0xffffcff03fff3fc3 0xfffff3fc0fffcff0

def z45 : W := mkw 0x1005820d002d0932 0x04016083400b424c 0xda07ce0f203f3832 0xf681f383c80fce0c

def z46 : W := mkw 0x57dff20d3dbfc932 0x15f7fc834f6ff24c 0x77fff00f3fffc033 0xddfffc03cffff00c

def z47 : W := mkw 0x44da70000d92c000 0x11369c000364b000 0x24f830000fc0c001 0x093e0c0003f03000

def z48 : W := mkw 0x0000001100c34354 0x000000044030d0d5 0x3800000011c7c7fc 0x4e0000000471f1ff

def z49 : W := mkw 0x08210688820818a9 0x020841a22082062a 0x88000e88c00038fc 0x220003a230000e3f

def z50 : W := mkw 0x2bf32fd8bf58bee9 0x0afccbf62fd62fba 0xffff3ff8fff8ffff 0xffffcffe3ffe3fff

def z51 : W := mkw 0x479cd00039a64000 0x11e734000e699000 0x0118c00011c70000 0x004630000471c000

def z52 : W := mkw 0x879cd96640000000 0x21e7365990000000 0x0118c17700000000 0x0046305dc0000000

def z53 : W := mkw 0x8fffffeec61898a9 0x23fffffbb186262a 0xffffffffee38f8ff 0xfffffffffb8e3e3f

def z54 : W := mkw 0x0000000100010110 0x0000000040004044 0x9900c10f10070732 0xe6403043c401c1cc

def z55 : W := mkw 0x9fffffeff63dbdbb 0x27fffffbfd8f6f6e 0xfffffffffe3fffff 0xffffffffff8fffff

def z56 : W := mkw 0x4c6ff68886bed8a9 0x131bfda221afb62a 0xfee7fe88ee3ff8ff 0xffb9ffa23b8ffe3f

def z57 : W := mkw 0x88632feec61898a9 0x2218cbfbb186262a 0xfee73fffee38f8ff 0xffb9cffffb8e3e3f

def z58 : W := mkw 0x13058b0c302c2c22 0x04c162c30c0b0b08 0x42070e0020383800 0x1081c380080e0e00

def z59 : W := mkw 0x0008502340834114 0x00021408d020d045 0x1000f00fc007c03e 0x04003c03f001f00f

def z60 : W := mkw 0x23b00dc03b003480 0x08ec03700ec00d20 0x46e00e002e003800 0x11b803800b800e00

def z61 : W := mkw 0x84fb76eac0000000 0x213eddbab0000000 0x86ff3ef8c0000003 0xa1bfcfbe30000000

def z62 : W := mkw 0x0000000000000000 0x0000000000000000 0x0000000000000000 0x0000000000000000

def z63 : W := mkw 0x1867a68d863d99bb 0x0619e9a3618f666e 0xfee7fe8fee3ff8ff 0xffb9ffa3fb8ffe3f

def z64 : W := mkw 0x844ff22ec0000000 0x2113fc8bb0000000 0x0007f00fc0000002 0x0001fc03f0000000

def z65 : W := mkw 0x944ff22fc02d0932 0x2513fc8bf00b424c 0x1007f00fc03f0032 0x0401fc03f00fc00c

def z66 : W := mkw 0x03b00dc000000000 0x00ec037000000000 0x87f80ff000000001 0xa1fe03fc00000000

def z67 : W := mkw 0x10000001302d2d32 0x040000004c0b4b4c 0x58000000303f3f30 0x560000000c0fcfcc

def z68 : W := mkw 0x07def02240000000 0x01f7bc0890000000 0x87fff1ffc0000003 0xa1fffc7ff0000000

def z69 : W := mkw 0x1304890530252512 0x04c122414c094944 0x0100c10710070700 0x00403041c401c1c0

def z70 : W := mkw 0x03b004803b001080 0x00ec01200ec00420 0xeff80e803fc038c1 0xfbfe03a00ff00e30

def z71 : W := mkw 0x03b85de240000000 0x00ee177890000000 0x87f8ffffc0000003 0xa1fe3ffff0000000

def z72 : W := mkw 0x0390000039000000 0x00e400000e400000 0x67f800003fc00001 0xd9fe00000ff00000

def z73 : W := mkw 0x846fffeec0000000 0x211bfffbb0000000 0x8007ffffc0000002 0x2001fffff0000000

def z74 : W := mkw 0x0000000000000000 0x0000000000000000 0x380000000000c0fc 0x4e0000000000303f

def z75 : W := mkw 0x0008500000824000 0x0002140000209000 0x3118f00011c7c003 0xcc463c000471f000

def z76 : W := mkw 0x08210688820818a9 0x020841a22082062a 0xb8003e88c000f8ff 0xee000fa230003e3f

def z77 : W := mkw 0x97f7afcdb02d2d32 0x25fdebf36c0b4b4c 0xdfe7cf0f303f3f32 0xf7f9f3c3cc0fcfcc

def z78 : W := mkw 0x1000090500012512 0x0400024140004944 0x0000010700000700 0x00000041c00001c0

def z79 : W := mkw 0x0008503340c34354 0x0002140cd030d0d5 0x1118f17fd1c7c73e 0x04463c5ff471f1cf

def z80 : W := mkw 0x0008502240000000 0x0002140890000000 0xb918f1ffc000c0ff 0xee463c7ff000303f

def z81 : W := mkw 0x130ddb2f702d2d32 0x04c376cbdc0b4b4c 0xdb1ffffff03f3f33 0xf6c7fffffc0fcfcc

def z82 : W := mkw 0x23b00dd00b4012c0 0x08ec037402d004b0 0xa7f80ff00fc000c1 0xa9fe03fc03f00030

def z83 : W := mkw 0xc7fffffffdf7c354 0x31ffffffff7df0d5 0xffffffffffffc7ff 0xfffffffffffff1ff

def z84 : W := mkw 0x0000000000000000 0x0000000000000000 0xb8003088c000c0ff 0xee000c223000303f

def z85 : W := mkw 0x08632688861898a9 0x0218c9a22186262a 0x46e70e002e383800 0x11b9c3800b8e0e00

def z86 : W := mkw 0x0843220884188829 0x0210c8822106220a 0x0007000000380000 0x0001c000000e0000

def z87 : W := mkw 0x0000001100c34354 0x000000044030d0d5 0xb900c10f11c7c7fe 0xee403043c471f1ff

def z88 : W := mkw 0x0000003340410354 0x0000000cd01040d5 0x880001ffc00007fc 0x2200007ff00001ff

def z89 : W := mkw 0x47d6a0003d348000 0x11f5a8000f4d2000 0x46e700002e380000 0x11b9c0000b8e0000

def z90 : W := mkw 0x23b10fd83b483ee0 0x08ec43f60ed20fb8 0xffff0ff83ff83ff3 0xffffc3fe0ffe0ffc

def z91 : W := mkw 0x80632feec0000000 0x2018cbfbb0000000 0x86e73fffc0000003 0xa1b9cffff0000000

def z92 : W := mkw 0x0862248086109089 0x0218892021842422 0x24e03080ce00c0cd 0x09380c2033803033

def z93 : W := mkw 0x879ddb6e40000000 0x21e776db90000000 0x831fcf7f00000002 0xa0c7f3dfc0000000

def z94 : W := mkw 0x0062248006109080 0x0018892001842420 0xfee73e802e38f8c3 0xffb9cfa00b8e3e30

def z95 : W := mkw 0x83b10feec0000000 0x20ec43fbb0000000 0x87f80fffc0000001 0xa1fe03fff0000000

def z96 : W := mkw 0x230009103b4036c0 0x08c002440ed00db0 0xeb000f003fc03fc0 0xfac003c00ff00ff0

def z97 : W := mkw 0x0008503240c24244 0x0002140c90309091 0x201830f0c1c0c0cd 0x08060c3c30703033

def z98 : W := mkw 0x10010b0d00092d32 0x040042c340024b4c 0x88000f0f00003f30 0x220003c3c0000fcc

def z99 : W := mkw 0x802004e2c0000000 0x20080138b0000000 0x000000f0c0000000 0x0000003c30000000

def z100 : W := mkw 0x0020048002001080 0x0008012000800420 0x46e00e002e003800 0x11b803800b800e00

def z101 : W := mkw 0x07d6a00000000000 0x01f5a80000000000 0x06e7000000000000 0x01b9c00000000000

def z102 : W := mkw 0x0020048002001080 0x0008012000800420 0x24e000800e0000c1 0x0938002003800030

def z103 : W := mkw 0x0020048002001080 0x0008012000800420 0xeee00e802e0038c1 0xfbb803a00b800e30

def z104 : W := mkw 0x0843220884188829 0x0210c8822106220a 0x10073008c038c03e 0x0401cc02300e300f

def z105 : W := mkw 0x87f7afeec0000000 0x21fdebfbb0000000 0x86e70fffc0000000 0x21b9c3fff0000000

def z106 : W := mkw 0x130ddb3f70ef6f76 0x04c376cfdc3bdbdd 0xdb1fcf7f31ff3f32 0xf6c7f3dfcc7fcfcc

def z107 : W := mkw 0x0000001000400240 0x0000000400100090 0x201800f001c000c1 0x0806003c00700030

def z108 : W := mkw 0x0008502340834114 0x00021408d020d045 0xb800f08fc007c0ff 0xee003c23f001f03f

def z109 : W := mkw 0xa7f7afdcbb4036c0 0x29fdebf72ed00db0 0xefff0ff03fc03fc1 0xfbffc3fc0ff00ff0

def z110 : W := mkw 0x67fefdd03ff6f6c0 0x19ffbf740ffdbdb0 0xfffffff03fffffc3 0xfffffffc0ffffff0

def z111 : W := mkw 0x086b76abc69bd9bd 0x021addaaf1a6f66f 0xfee7fe8fee3ff8ff 0xffb9ffa3fb8ffe3f

def z112 : W := mkw 0x03f32fc880000000 0x00fccbf220000000 0x87ff3ff8c0000003 0xa1ffcffe30000000

def z113 : W := mkw 0x23b004d03b4012c0 0x08ec01340ed004b0 0x67f800f03fc000c1 0xd9fe003c0ff00030

def z114 : W := mkw 0x2bf32fc8bf18bca9 0x0afccbf22fc62f2a 0x46e70e002e383800 0x11b9c3800b8e0e00

def z115 : W := mkw 0x08210688820818a9 0x020841a22082062a 0xeee00e88ee0038fd 0xfbb803a23b800e3f

def z116 : W := mkw 0x0390000039000000 0x00e400000e400000 0x46e000002e000000 0x11b800000b800000

def z117 : W := mkw 0x0043220804188820 0x0010c88201062208 0xfee73e082e38f833 0xffb9cf820b8e3e0c

def z118 : W := mkw 0x0062248080000000 0x0018892020000000 0x04e03080c0000001 0x01380c2030000000

def z119 : W := mkw 0x47def0003db6c000 0x11f7bc000f6db000 0x25f8f0001fc7c001 0x097e3c0007f1f000

def z120 : W := mkw 0x0bf32fc8861898a9 0x02fccbf22186262a 0xffff3ff8ee38f8ff 0xffffcffe3b8e3e3f

def z121 : W := mkw 0x130ddb3f70ef6f76 0x04c376cfdc3bdbdd 0xfb1ffffff1ffffff 0xfec7fffffc7fffff

def z122 : W := mkw 0x1b67af8db63dbdbb 0x06d9ebe36d8f6f6e 0xffe7ff8ffe3fffff 0xfff9ffe3ff8fffff

def z123 : W := mkw 0x400000003db6c000 0x100000000f6db000 0x700000003fffc000 0x5c0000000ffff000

def z124 : W := mkw 0x404220003db6c000 0x101088000f6db000 0x76e730003fffc003 0xddb9cc000ffff000

def z125 : W := mkw 0xc7ffffeecd92c000 0x31fffffbb364b000 0xa7ffffffcfc0c003 0xa9fffffff3f03000

def z126 : W := mkw 0x0063268884108000 0x0018c9a221042000 0xf6e73e88ee38c003 0xfdb9cfa23b8e3000

def z127 : W := mkw 0x87fffffec0c24244 0x21ffffffb0309091 0xa7ffffffc1c0c0cf 0xa9fffffff0703033

def z128 : W := mkw 0x47d6a0003db6c000 0x11f5a8000f6db000 0x76e700003fffc000 0x5db9c0000ffff000

def z129 : W := mkw 0x086a74b3c6d3d3dd 0x021a9d2cf1b4f4f7 0xbdf8f1ffdfc7c7ff 0xef7e3c7ff7f1f1ff

def z130 : W := mkw 0x47da70003d92c000 0x11f69c000f64b000 0x67f830003fc0c001 0xd9fe0c000ff03000

def z131 : W := mkw 0x13010b0d30092d32 0x04c042c34c024b4c 0xcb000f0f30003f30 0xf2c003c3cc000fcc

def z132 : W := mkw 0x0008503340410354 0x0002140cd01040d5 0x8918f1ffc00007ff 0xa2463c7ff00001ff

def z133 : W := mkw 0x47d6a0003d348000 0x11f5a8000f4d2000 0x67ff00003ff80001 0xd9ffc0000ffe0000

def z134 : W := mkw 0x2390095039402640 0x08e402540e500990 0x0118017011c00700 0x0046005c047001c0

def z135 : W := mkw 0x4000000004b6c000 0x10000000012db000 0x10000000003fc000 0x04000000000ff000

def z136 : W := mkw 0x0008501100c34354 0x000214044030d0d5 0x3918f00011c7c7ff 0xce463c000471f1ff

def z137 : W := mkw 0x086b7688869ad8a9 0x021adda221a6b62a 0xfffffe88fffff8ff 0xffffffa23ffffe3f

def z138 : W := mkw 0x47def00039a64000 0x11f7bc000e699000 0x07fff00011c70003 0x81fffc000471c000

def z139 : W := mkw 0x0bf32688bf1898a9 0x02fcc9a22fc6262a 0xffff3e88fff8f8ff 0xffffcfa23ffe3e3f

def z140 : W := mkw 0x00200490024012c0 0x00080124009004b0 0xeff80ff03fc03fc1 0xfbfe03fc0ff00ff0

def z141 : W := mkw 0x0394800039240000 0x00e520000e490000 0x77ffc0003fff0003 0xddfff0000fffc000

def z142 : W := mkw 0x0863268886109089 0x0218c9a221842422 0xa6e73e88ce00c0cf 0xa9b9cfa233803033

def z143 : W := mkw 0x0ffff688861898a9 0x03fffda22186262a 0xfffffe88ee38f8ff 0xffffffa23b8e3e3f

def z144 : W := mkw 0x20200dd0024036c0 0x0808037400900db0 0xeee00ff02e003fc1 0xfbb803fc0b800ff0

def z145 : W := mkw 0x2bb00dd03f58bee9 0x0aec03740fd62fba 0xfff80ff03ff8fffd 0xfffe03fc0ffe3fff

def z146 : W := mkw 0x280000103f58bee9 0x0a0000040fd62fba 0x780000003ff8fffc 0x5e0000000ffe3fff

def z147 : W := mkw 0x4ffff688bfbed8a9 0x13fffda22fefb62a 0xfffffe88fffff8ff 0xffffffa23ffffe3f

def z148 : W := mkw 0xcfffffeeffbed8a9 0x33fffffbbfefb62a 0xfffffffffffff8ff 0xfffffffffffffe3f

def z149 : W := mkw 0x20b854f24bc252c4 0x082e153c92f094b1 0x24f830f0cfc0c0cd 0x093e0c3c33f03033

def z150 : W := mkw 0x082106bbc2491bfd 0x020841aef09246ff 0x88000fffc0003ffc 0x220003fff0000fff

def z151 : W := mkw 0x0008503340c34354 0x0002140cd030d0d5 0x0118c17711c70700 0x0046305dc471c1c0

def z152 : W := mkw 0x47def0337df7c354 0x11f7bc0cdf7df0d5 0xfffff1ffffffc7ff 0xfffffc7ffffff1ff

def z153 : W := mkw 0x97ffffeef02c2c22 0x25fffffbbc0b0b08 0xc7ffffffe0383803 0xb1fffffff80e0e00

def z154 : W := mkw 0x0000000002001080 0x0000000000800420 0x680000002e0038c0 0x5a0000000b800e30

def z155 : W := mkw 0x28632698bf58bee9 0x0a18c9a62fd62fba 0xfee73e88fff8ffff 0xffb9cfa23ffe3fff

def z156 : W := mkw 0x1000001130ef6f76 0x040000044c3bdbdd 0x7800000031fffffc 0x5e0000000c7fffff

def z157 : W := mkw 0x47def0113df7c354 0x11f7bc044f7df0d5 0x7ffff0003fffc7ff 0xdffffc000ffff1ff

def z158 : W := mkw 0x0000001000c24244 0x0000000400309091 0x2000000001c0c0cc 0x0800000000703033

def z159 : W := mkw 0x0390001039400240 0x00e400040e500090 0xeff801f03fc007c1 0xfbfe007c0ff001f0

def z160 : W := mkw 0x879cd97740c34354 0x21e7365dd030d0d5 0xb918f1ffd1c7c7ff 0xee463c7ff471f1ff

def z161 : W := mkw 0xa7fffffecb4012c0 0x29ffffffb2d004b0 0xa7ffffffcfc000c3 0xa9fffffff3f00030

def z162 : W := mkw 0x87fef4e2c0000000 0x21ffbd38b0000000 0x07fff0f0c0000003 0x81fffc3c30000000

def z163 : W := mkw 0x0000000000000000 0x0000000000000000 0x10003008c000c03e 0x04000c023000300f

def z164 : W := mkw 0x03058208302c0820 0x00c160820c0b0208 0xdb07ce08303f3832 0xf6c1f3820c0fce0c

def z165 : W := mkw 0x87f7afcc80000000 0x21fdebf320000000 0x87ff0ff000000001 0xa1ffc3fc00000000

def z166 : W := mkw 0x07fff68880000000 0x01fffda220000000 0x87fffe88c0000003 0xa1ffffa230000000

def z167 : W := mkw 0x430480003db6c000 0x10c120000f6db000 0x7307c0003fffc002 0xdcc1f0000ffff000

def z168 : W := mkw 0x23b00dc03b003480 0x08ec03700ec00d20 0x67f80e003fc03801 0xd9fe03800ff00e00

def z169 : W := mkw 0x87bcdde640000000 0x21ef377990000000 0x87f8cff700000001 0xa1fe33fdc0000000

def z170 : W := mkw 0x444ef00004b6c000 0x1113bc00012db000 0x1007f000003fc002 0x0401fc00000ff000

def z171 : W := mkw 0x97ffffefc0092d32 0x25fffffbf0024b4c 0x8fffffffc0003f33 0xa3fffffff0000fcc

def z172 : W := mkw 0x8fffffeec4188829 0x23fffffbb106220a 0x97ffffffc038c03f 0xa5fffffff00e300f

def z173 : W := mkw 0x0042200004108000 0x0010880001042000 0x76e730002e38c003 0xddb9cc000b8e3000

def z174 : W := mkw 0x300000113b6d3ff2 0x0c0000044edb4ffc 0x780000003fff3ff0 0x5e0000000fffcffc

def z175 : W := mkw 0x0021068880000000 0x000841a220000000 0x80000e88c0000000 0x200003a230000000

def z176 : W := mkw 0x0000001000400240 0x0000000400100090 0x2800000011c007c0 0x4a000000047001f0

def z177 : W := mkw 0x0000000039000000 0x000000000e400000 0x600000003fc00000 0x580000000ff00000

def z178 : W := mkw 0x0008502240000000 0x0002140890000000 0x0118c17700000000 0x0046305dc0000000

def z179 : W := mkw 0x1847a20d843d893b 0x0611e883610f624e 0x1007f00fc03fc03e 0x0401fc03f00ff00f

def z180 : W := mkw 0xc7ffffeef9a64000 0x31fffffbbe699000 0x87ffffffd1c70003 0xa1fffffff471c000

def z181 : W := mkw 0x0008503340c34354 0x0002140cd030d0d5 0x9918c17f11c70732 0xe646305fc471c1cc

def z182 : W := mkw 0x04da700000000000 0x01369c0000000000 0x04f8300000000001 0x013e0c0000000000

def z183 : W := mkw 0x8fffffeec61898a9 0x23fffffbb186262a 0xc7ffffffee383803 0xb1fffffffb8e0e00

def z184 : W := mkw 0x03058b0c30240000 0x00c162c30c090000 0xd307cf0f303f0002 0xf4c1f3c3cc0fc000

def z185 : W := mkw 0x030ddb2e40000000 0x00c376cb90000000 0x831fffffc0000003 0xa0c7fffff0000000

def z186 : W := mkw 0x0000000100010110 0x0000000040004044 0x8800010f00000730 0x22000043c00001cc

def z187 : W := mkw 0x844ff22ec0000000 0x2113fc8bb0000000 0x811ff1ffc0000003 0xa047fc7ff0000000

def z188 : W := mkw 0x47def9003db6e400 0x11f7be400f6db900 0xffffff003fffff03 0xffffffc00fffffc0

def z189 : W := mkw 0xa4fa74f2cb4012c0 0x293e9d3cb2d004b0 0x24f830f0cfc000c1 0x093e0c3c33f00030

def z190 : W := mkw 0x87ffffeec0080820 0x21fffffbb0020208 0xdfffffffe0383833 0xf7fffffff80e0e0c

def z191 : W := mkw 0x33b58fdd3b6d3ff2 0x0ced63f74edb4ffc 0xffffcfff3fff3ff3 0xfffff3ffcfffcffc

def z192 : W := mkw 0x0000001000400240 0x0000000400100090 0xa91801f011c007c1 0xea46007c047001f0

def z193 : W := mkw 0x23b00dd03b4036c0 0x08ec03740ed00db0 0xcee00ff02e003fc0 0x33b803fc0b800ff0

def z194 : W := mkw 0x1000000130252512 0x040000004c094944 0x0000000010070700 0x000000000401c1c0

def z195 : W := mkw 0x979ddb6f702d2d32 0x25e776dbdc0b4b4c 0xdb1fcf7f303f3f32 0xf6c7f3dfcc0fcfcc

def z196 : W := mkw 0x0000003240400244 0x0000000c90100091 0x000000f0c00000cc 0x0000003c30000033

def z197 : W := mkw 0x03b58fcc00000000 0x00ed63f300000000 0x87ffcfff00000003 0xa1fff3ffc0000000

def z198 : W := mkw 0x0063268880000000 0x0018c9a220000000 0x86e73e88c0000003 0xa1b9cfa230000000

def z199 : W := mkw 0x030cd00030a64000 0x00c334000c299000 0x731ff00031ffc003 0xdcc7fc000c7ff000

def z200 : W := mkw 0x200000113bc377d4 0x080000044ef0ddf5 0x780000003fc7fffc 0x5e0000000ff1ffff

def z201 : W := mkw 0x80295fffc0c34354 0x200a57fff030d0d5 0xb918ffffd1c7c7ff 0xee463ffff471f1ff

def z202 : W := mkw 0x97ffffeff02d2d32 0x25fffffbfc0b4b4c 0xdffffffff03f3f33 0xf7fffffffc0fcfcc

def z203 : W := mkw 0x0000002240000000 0x0000000890000000 0x800001ffc0000000 0x2000007ff0000000

def z204 : W := mkw 0x2090005009400240 0x0824001402500090 0x0018007001c00000 0x0006001c00700000

def z205 : W := mkw 0x03010b0830082c20 0x00c042c20c020b08 0xdb070f0830383f32 0xf6c1c3c20c0e0fcc

def z206 : W := mkw 0x07def00004108000 0x01f7bc0001042000 0x77fff0002e38c003 0xddfffc000b8e3000

def z207 : W := mkw 0x0000001100410354 0x00000004401040d5 0x08000000000007fc 0x02000000000001ff

def z208 : W := mkw 0x80210fffc0410354 0x200843fff01040d5 0x88000fffc00007fc 0x220003fff00001ff

def z209 : W := mkw 0x130cd93770e76756 0x04c3364ddc39d9d5 0xb918f1ffd1c7c7ff 0xee463c7ff471f1ff

def z210 : W := mkw 0x13048905302d2d32 0x04c122414c0b4b4c 0x5900c107303f3f30 0x56403041cc0fcfcc

def z211 : W := mkw 0x479cd03379e74354 0x11e7340cde79d0d5 0x0118c17711c70700 0x0046305dc471c1c0

def z212 : W := mkw 0x2000001039402640 0x080000040e500990 0x0000000011c00700 0x00000000047001c0

def z213 : W := mkw 0x20200dd0024036c0 0x0808037400900db0 0x88000ff000003fc0 0x220003fc00000ff0

def z214 : W := mkw 0x87ffffeec0824000 0x21fffffbb0209000 0xb7ffffffd1c7c003 0xedfffffff471f000

def z215 : W := mkw 0x100dd23f40ef4b76 0x0403748fd03bd2dd 0xb91ff1ffd1ffc7ff 0xee47fc7ff47ff1ff

def z216 : W := mkw 0x2390095039402640 0x08e402540e500990 0x67f801703fc00701 0xd9fe005c0ff001c0

def z217 : W := mkw 0x33b10fdd3b493ff2 0x0cec43f74ed24ffc 0xeff80fff3fc03ff1 0xfbfe03ffcff00ffc

def z218 : W := mkw 0x10058b0d002d2d32 0x040162c3400b4b4c 0x9807cf0f003f3f32 0x2601f3c3c00fcfcc

def z219 : W := mkw 0x13058b0d002d0932 0x04c162c3400b424c 0x9307cf0f003f0032 0xa4c1f3c3c00fc00c

def z220 : W := mkw 0x0000000000000000 0x0000000000000000 0x9800000800000032 0xe60000020000000c

def z221 : W := mkw 0x8fffffeec6109089 0x23fffffbb1842422 0xa7ffffffce00c0cf 0xa9fffffff3803033

def z222 : W := mkw 0x10010209302d2d32 0x040040824c0b4b4c 0xda070e08303f3f32 0xf681c3820c0fcfcc

def z223 : W := mkw 0x840cd02640000000 0x2103340990000000 0x0000c00700000000 0x00003001c0000000

def z224 : W := mkw 0xc7fef4e2fdb6c000 0x31ffbd38bf6db000 0x77fff0f0ffffc003 0xddfffc3c3ffff000

def z225 : W := mkw 0x0063268880000000 0x0018c9a220000000 0xbee73e88c000c0ff 0xefb9cfa23000303f

def z226 : W := mkw 0x0300090000000000 0x00c0024000000000 0x83000f0000000000 0xa0c003c000000000

def z227 : W := mkw 0x0008502240000000 0x0002140890000000 0x001830f0c0000001 0x00060c3c30000000

def z228 : W := mkw 0x086b76aac61898a9 0x021addaab186262a 0xffffffffee38f8ff 0xfffffffffb8e3e3f

def z229 : W := mkw 0x4cfa74808f92d089 0x133e9d2023e4b422 0x24f83080cfc0c0cd 0x093e0c2033f03033

def z230 : W := mkw 0x44def0000db6c000 0x1137bc00036db000 0x34fff0000fffc003 0x0d3ffc0003fff000

def z231 : W := mkw 0x13058b0d302d2d32 0x04c162c34c0b4b4c 0xfb07ff8ff03fffff 0xfec1ffe3fc0fffff

def z232 : W := mkw 0x87ffffefc0834114 0x21fffffbf020d045 0x97ffffffc007c03f 0xa5fffffff001f00f

def z233 : W := mkw 0x3bf7afddbf7dbffb 0x0efdebf76fdf6ffe 0xffffffffffffffff 0xffffffffffffffff

def z234 : W := mkw 0x0000001100c34354 0x000000044030d0d5 0xb8003088d1c7c7ff 0xee000c223471f1ff

def z235 : W := mkw 0x202004d0024012c0 0x08080134009004b0 0x000000f0000000c0 0x0000003c00000030

def z236 : W := mkw 0x80210fcc80000000 0x200843f320000000 0x00000e0000000000 0x0000038000000000

def z237 : W := mkw 0x44da70000d92c000 0x11369c000364b000 0x76ff30002ff8c003 0xddbfcc000bfe3000

def z238 : W := mkw 0x08632689861999b9 0x0218c9a26186666e 0xffe7ff8ffe3fffff 0xfff9ffe3ff8fffff

def z239 : W := mkw 0x086b76bac6dadaed 0x021addaeb1b6b6bb 0xfeff3ef8eff8f8ff 0xffbfcfbe3bfe3e3f

def z240 : W := mkw 0x0008500000824000 0x0002140000209000 0x0118c00011c70000 0x004630000471c000

def z241 : W := mkw 0x0008500000824000 0x0002140000209000 0x1000f0000007c002 0x04003c000001f000

def z242 : W := mkw 0x0863269986dbdbfd 0x0218c9a661b6f6ff 0xfee73e88ffffffff 0xffb9cfa23fffffff

def z243 : W := mkw 0x0000003340410354 0x0000000cd01040d5 0xa91801ffd1c007fd 0xea46007ff47001ff

def z244 : W := mkw 0x0390000039000000 0x00e400000e400000 0x0118000011c00000 0x0046000004700000

def z245 : W := mkw 0x4fdff208bdbec829 0x13f7fc822f6fb20a 0x77fff008ffffc03f 0xddfffc023ffff00f

def z246 : W := mkw 0x0000003340410354 0x0000000cd01040d5 0xb80031ffc000c7ff 0xee000c7ff00031ff

def z247 : W := mkw 0x8cfa74e2c6109089 0x233e9d38b1842422 0x24f830f0ce00c0cd 0x093e0c3c33803033

def z248 : W := mkw 0x03b00dc039000000 0x00ec03700e400000 0xe7f80ff03fc00001 0xf9fe03fc0ff00000

def z249 : W := mkw 0x87ffffeec4108000 0x21fffffbb1042000 0xf7ffffffee38c003 0xfdfffffffb8e3000

def z250 : W := mkw 0x88210feec20818a9 0x220843fbb082062a 0x88000fffc00038fc 0x220003fff0000e3f

def z251 : W := mkw 0x10095b3f40cb6f76 0x040256cfd032dbdd 0xb918ffffd1c7ffff 0xee463ffff471ffff

def z252 : W := mkw 0x90210fefc0092d32 0x240843fbf0024b4c 0x88000fffc0003f30 0x220003fff0000fcc

def z253 : W := mkw 0x0008503340c34354 0x0002140cd030d0d5 0xa81831ffc1c0c7fd 0x2a060c7ff07031ff

def z254 : W := mkw 0x2bfb7ffbffdbfffd 0x0afedffefff6ffff 0xffffffffffffffff 0xffffffffffffffff

def z255 : W := mkw 0x87ffffffc0c34354 0x21fffffff030d0d5 0xbfffffffd1c7c7ff 0xeffffffff471f1ff

def z256 : W := mkw 0x1001020d00090932 0x040040834002424c 0x0000000f00000030 0x00000003c000000c

def z257 : W := mkw 0x87ffffcc80000000 0x21fffff320000000 0x07fffe0000000003 0x81ffff8000000000

def z258 : W := mkw 0x0042200004108000 0x0010880001042000 0x100730000038c002 0x0401cc00000e3000

def z259 : W := mkw 0x1b058b0d363dbdbb 0x06c162c34d8f6f6e 0xfb07cf0f3e3ffffe 0xfec1f3c3cf8fffff

def z260 : W := mkw 0x574ffb0d34bfed32 0x15d3fec34d2ffb4c 0xdb07ff0f303fff32 0xf6c1ffc3cc0fffcc

def z261 : W := mkw 0x67fefdf37ff7f7d4 0x19ffbf7cdffdfdf5 0xffffffffffffffff 0xffffffffffffffff

def z262 : W := mkw 0x479cd00039a64000 0x11e734000e699000 0x3118f00011c7c003 0xcc463c000471f000

def z263 : W := mkw 0x47fef4803fb6d080 0x11ffbd200fedb420 0xfffffe803ffff8c3 0xffffffa00ffffe30

def z264 : W := mkw 0x0008503340c34354 0x0002140cd030d0d5 0x2118f1f7d1c7c7cd 0x08463c7df471f1f3

def z265 : W := mkw 0x08000000061898a9 0x020000000186262a 0x400000002e383800 0x100000000b8e0e00

def z266 : W := mkw 0x23b00dc03b003480 0x08ec03700ec00d20 0xcfe00f003e003f00 0xf3f803c00f800fc0

def z267 : W := mkw 0x23b00dc03b003480 0x08ec03700ec00d20 0xc7f80ff02e003801 0xb1fe03fc0b800e00

def z268 : W := mkw 0x979cd96770252512 0x25e73659dc094944 0x0118c17710070700 0x0046305dc401c1c0

def z269 : W := mkw 0x974ffb2ff02d2d32 0x25d3fecbfc0b4b4c 0xdb07ff0ff03f3f32 0xf6c1ffc3fc0fcfcc

def z270 : W := mkw 0x20200dc002003480 0x0808037000800d20 0x00000e0000003800 0x0000038000000e00

def z271 : W := mkw 0x0008503340c34354 0x0002140cd030d0d5 0x3800f00fd1c7c7fe 0x4e003c03f471f1ff

def z272 : W := mkw 0x004a70000492c000 0x00129c000124b000 0x77fff0003fffc003 0xddfffc000ffff000

def z273 : W := mkw 0x0009523b40cb4b74 0x0002548ed032d2dd 0xfb1ffffff1ffffff 0xfec7fffffc7fffff

def z274 : W := mkw 0x0000000000000000 0x0000000000000000 0xca000e0020003800 0xf280038008000e00

def z275 : W := mkw 0x0801020880080829 0x020040822002020a 0x00000008c000003c 0x000000023000000f

def z276 : W := mkw 0x2bb10fd8bb483ee9 0x0aec43f62ed20fba 0xeff80ff8ffc03ffd 0xfbfe03fe3ff00fff

def z277 : W := mkw 0x0308593370c36754 0x00c2164cdc30d9d5 0xfb18fffff1c7ffff 0xfec63ffffc71ffff

def z278 : W := mkw 0x87ffffffc0c34354 0x21fffffff030d0d5 0x87ffffffd1c70703 0xa1fffffff471c1c0

def z279 : W := mkw 0x08632688861898a9 0x0218c9a22186262a 0x76e73e002e38f803 0xddb9cf800b8e3e00

def z280 : W := mkw 0x13058b0d302d2d32 0x04c162c34c0b4b4c 0x5a070e00303f3f30 0x5681c3800c0fcfcc

def z281 : W := mkw 0x044ef00000000000 0x0113bc0000000000 0x0007f00000000002 0x0001fc0000000000

def z282 : W := mkw 0x13058b0d30252512 0x04c162c34c094944 0x8307cf0f10070702 0xa0c1f3c3c401c1c0

def z283 : W := mkw 0x0042200004108000 0x0010880001042000 0x46e700002e380000 0x11b9c0000b8e0000

def z284 : W := mkw 0x579ddb0d39af6d32 0x15e776c34e6bdb4c 0xdb1fcf0f31ff3f32 0xf6c7f3c3cc7fcfcc

def z285 : W := mkw 0xa7fffffefb4036c0 0x29ffffffbed00db0 0xefffffffffc03fc3 0xfbfffffffff00ff0

def z286 : W := mkw 0x87ffffeef9000000 0x21fffffbbe400000 0xe7ffffffffc00003 0xf9fffffffff00000

def z287 : W := mkw 0x13058b0d302d2d32 0x04c162c34c0b4b4c 0xca070f0f20383f30 0x3281c3c3c80e0fcc

def z288 : W := mkw 0x87dffb6ec0000000 0x21f7fedbb0000000 0x011ff17fc0000002 0x0047fc5ff0000000

def z289 : W := mkw 0x03b00dc030002400 0x00ec03700c000900 0xcff80ff030003f01 0xf3fe03fc0c000fc0

def z290 : W := mkw 0x10010b0d00092d32 0x040042c340024b4c 0xda070f0f20383f32 0xf681c3c3c80e0fcc

def z291 : W := mkw 0x0000000030240000 0x000000000c090000 0x50000000303f0000 0x540000000c0fc000

def z292 : W := mkw 0x84fa74f3c0c34354 0x213e9d3cf030d0d5 0xbdf8f1ffd1c7c7ff 0xef7e3c7ff471f1ff

def z293 : W := mkw 0x08422000061898a9 0x021088000186262a 0x7ee730002e38f8ff 0xdfb9cc000b8e3e3f

def z294 : W := mkw 0x0008503240c24244 0x0002140c90309091 0xb81830f8c1c0c0ff 0xee060c3e3070303f

def z295 : W := mkw 0x13058b0d302d2d32 0x04c162c34c0b4b4c 0x4307cf07303f3f00 0x10c1f3c1cc0fcfc0

def z296 : W := mkw 0x44da70324dd2c244 0x11369c0c9374b091 0x24f830f0cfc0c0cd 0x093e0c3c33f03033

def z297 : W := mkw 0x0346a00034348000 0x00d1a8000d0d2000 0x77e7f0003e3fc003 0xddf9fc000f8ff000

def z298 : W := mkw 0xd7ffffeffdbfed32 0x35fffffbff6ffb4c 0xffffffffffffff33 0xffffffffffffffcc

def z299 : W := mkw 0x23b00dd13bc377d4 0x08ec03744ef0ddf5 0xfff80ff03fc7fffd 0xfffe03fc0ff1ffff

def z300 : W := mkw 0x67f6adc03f34b480 0x19fdab700fcd2d20 0x46e70e002e383800 0x11b9c3800b8e0e00

def z301 : W := mkw 0x0000000100010110 0x0000000040004044 0x0100c10710070700 0x00403041c401c1c0

def z302 : W := mkw 0x23b00dc03b003480 0x08ec03700ec00d20 0xeee00e802e0038c1 0xfbb803a00b800e30

def z303 : W := mkw 0x200000100b4012c0 0x0800000402d004b0 0x200000000fc000c0 0x0800000003f00030

def z304 : W := mkw 0x0008503240c24244 0x0002140c90309091 0x3118f0f0d1c7c0cf 0xcc463c3c3471f033

def z305 : W := mkw 0x13058b0c302c2c22 0x04c162c30c0b0b08 0x5307ce00303f3802 0xd4c1f3800c0fce00

def z306 : W := mkw 0x444ef0003db6c000 0x1113bc000f6db000 0x7007f0003fffc002 0x5c01fc000ffff000

def z307 : W := mkw 0x4794800039240000 0x11e520000e490000 0x0000000000000000 0x0000000000000000

def z308 : W := mkw 0x77ffffdd3ffffff2 0x1dfffff74ffffffc 0xffffffff3ffffff3 0xffffffffcffffffc

def z309 : W := mkw 0x08000000020818a9 0x020000000082062a 0x08000000000038fc 0x0200000000000e3f

def z310 : W := mkw 0x13058b0c302c2c22 0x04c162c30c0b0b08 0xc307cf0f20383802 0xb0c1f3c3c80e0e00

def z311 : W := mkw 0x00200dc000000000 0x0008037000000000 0x80000ff000000000 0x200003fc00000000

def z312 : W := mkw 0x0000000100834114 0x000000004020d045 0x100000000007c03c 0x040000000001f00f

def z313 : W := mkw 0x47def0003d348000 0x11f7bc000f4d2000 0x47fff0002e380003 0x91fffc000b8e0000

def z314 : W := mkw 0x87f7afcc80000000 0x21fdebf320000000 0x06e70e0000000000 0x01b9c38000000000

def z315 : W := mkw 0x4000000039a64000 0x100000000e699000 0x0000000011c70000 0x000000000471c000

def z316 : W := mkw 0x08000000061898a9 0x020000000186262a 0x780000002e38f8fc 0x5e0000000b8e3e3f

def z317 : W := mkw 0x0000000000000000 0x0000000000000000 0x20003080c000c0cd 0x08000c2030003033

def z318 : W := mkw 0x33b58fcd3b2d3db2 0x0ced63f34ecb4f6c 0xdfe7cf0f3e3f3f32 0xf7f9f3c3cf8fcfcc

def z319 : W := mkw 0x2000095000402640 0x0800025400100990 0x0000017000000700 0x0000005c000001c0

def z320 : W := mkw 0x0004800000240000 0x0001200000090000 0x1007c000003f0002 0x0401f000000fc000

def z321 : W := mkw 0x84f224c080000000 0x213c893020000000 0x04e0000000000000 0x0138000000000000

def z322 : W := mkw 0x0000000100010110 0x0000000040004044 0x1800000010070730 0x460000000401c1cc

def z323 : W := mkw 0x0008503340c34354 0x0002140cd030d0d5 0xa918c1f711c707c1 0xea46307dc471c1f0

def z324 : W := mkw 0x23b00dd039402640 0x08ec03740e500990 0x87f80ff011c00701 0xa1fe03fc047001c0

def z325 : W := mkw 0xa0210ffec24036c0 0x280843ffb0900db0 0x88000fffc0003fc0 0x220003fff0000ff0

def z326 : W := mkw 0x28f224d08f5092c9 0x0a3c893423d424b2 0x24f830f0cfc0c0cd 0x093e0c3c33f03033

def z327 : W := mkw 0xc4fa74e2cd92c000 0x313e9d38b364b000 0x24f830f0cfc0c001 0x093e0c3c33f03000

def z328 : W := mkw 0x8794894400000000 0x21e5225100000000 0x0000000000000000 0x0000000000000000

def z329 : W := mkw 0x08632688861898a9 0x0218c9a22186262a 0x7ee70e002e38f8fc 0x5fb9c3800b8e3e3f

def z330 : W := mkw 0x086326bbc6599bfd 0x0218c9aef19666ff 0xfee73fffee38ffff 0xffb9cffffb8e3fff

def z331 : W := mkw 0x100dd22f40af4936 0x0403748bd02bd24d 0x1007f00fc03fc03e 0x0401fc03f00ff00f

def z332 : W := mkw 0x0000000000000000 0x0000000000000000 0x1100c00010070002 0xc44030000401c000

def z333 : W := mkw 0xc7ffffeec4b6c000 0x31fffffbb12db000 0x97ffffffc03fc003 0xa5fffffff00ff000

def z334 : W := mkw 0x57dffb3f7dffef76 0x15f7fecfdf7ffbdd 0xffffffffffffffff 0xffffffffffffffff

def z335 : W := mkw 0x8fffffeec20818a9 0x23fffffbb082062a 0x8fffffffc00038ff 0xa3fffffff0000e3f

def z336 : W := mkw 0x202004903b4036c0 0x080801240ed00db0 0xeee00e803fc03fc1 0xfbb803a00ff00ff0

def z337 : W := mkw 0x08632688861898a9 0x0218c9a22186262a 0xc6e73e88ee383803 0xb1b9cfa23b8e0e00

def z338 : W := mkw 0x0863269886589ae9 0x0218c9a6219626ba 0xffff3ff8fff8ffff 0xffffcffe3ffe3fff

def z339 : W := mkw 0x0000000000000000 0x0000000000000000 0x5207000020380002 0xd481c000080e0000

def z340 : W := mkw 0x0090000009000000 0x0024000002400000 0x24f800000fc00001 0x093e000003f00000

def z341 : W := mkw 0xa7fffffec24036c0 0x29ffffffb0900db0 0x8fffffffc0003fc3 0xa3fffffff0000ff0

def z342 : W := mkw 0x8fffffffc6dbdbfd 0x23fffffff1b6f6ff 0xffffffffffffffff 0xffffffffffffffff

def z343 : W := mkw 0x30210fdd02493ff2 0x0c0843f740924ffc 0x88000fff00003ff0 0x220003ffc0000ffc

def z344 : W := mkw 0xa7fa7df2fb4036c0 0x29fe9f7cbed00db0 0xeff83ff0ffc03fc1 0xfbfe0ffc3ff00ff0

def z345 : W := mkw 0x13058b1d306d2f72 0x04c162c74c1b4bdc 0xfb1fcfff31ff3ff3 0xfec7f3ffcc7fcffc

def z346 : W := mkw 0x479cd00039a64000 0x11e734000e699000 0x67f8c0003fc70001 0xd9fe30000ff1c000

def z347 : W := mkw 0x08010208061898a9 0x020040820186262a 0xfa070e082e38f8fe 0xfe81c3820b8e3e3f

def z348 : W := mkw 0x0000001000400240 0x0000000400100090 0x0118017011c00700 0x0046005c047001c0

def z349 : W := mkw 0x0820048082001089 0x0208012020800422 0x00000080c00000cc 0x0000002030000033

def z350 : W := mkw 0x0008502340834114 0x00021408d020d045 0x9900f10fd007c73e 0xe6403c43f401f1cf

def z351 : W := mkw 0x0001020800080820 0x0000408200020208 0xfa073e88e038f8ff 0xfe81cfa2380e3e3f

def z352 : W := mkw 0x63b00dd03ff6f6c0 0x18ec03740ffdbdb0 0xfff80ff03fffffc1 0xfffe03fc0ffffff0

def z353 : W := mkw 0x47def0003db6c000 0x11f7bc000f6db000 0x56e7f0002e3fc002 0x15b9fc000b8ff000

def z354 : W := mkw 0x87f7afcc80000000 0x21fdebf320000000 0x86e73e88c0000003 0xa1b9cfa230000000

def z355 : W := mkw 0x03058b0c00080820 0x00c162c300020208 0xdb07cf0f20383832 0xf6c1f3c3c80e0e0c

def z356 : W := mkw 0x87f7afcc80000000 0x21fdebf320000000 0x87e7cf0f00000002 0xa1f9f3c3c0000000

def z357 : W := mkw 0x57dffb0c3dbeec22 0x15f7fec30f6fbb08 0x77fffe003ffff803 0xddffff800ffffe00

def z358 : W := mkw 0x08200480061898a9 0x020801200186262a 0xfee00e802e38f8fd 0xffb803a00b8e3e3f

def z359 : W := mkw 0x0843220884188829 0x0210c8822106220a 0xb8073088c038c0ff 0xee01cc22300e303f

def z360 : W := mkw 0x0843220884188829 0x0210c8822106220a 0xda073e08e038f83e 0xf681cf82380e3e0f

def z361 : W := mkw 0x2390094039002400 0x08e402500e400900 0x0000000000000000 0x0000000000000000

def z362 : W := mkw 0x08632688861898a9 0x0218c9a22186262a 0x98073e88c038f8fe 0x2601cfa2300e3e3f

def z363 : W := mkw 0x13048001302d2d32 0x04c120004c0b4b4c 0x5b07c000303f3f32 0xd6c1f0000c0fcfcc

def z364 : W := mkw 0x0000000000000000 0x0000000000000000 0xa8000080000000c1 0xea00002000000030

def z365 : W := mkw 0x0000001100c34354 0x000000044030d0d5 0x0000000011c70700 0x000000000471c1c0

def z366 : W := mkw 0xc7f7afccbd348000 0x31fdebf32f4d2000 0x46e70e002e380000 0x11b9c3800b8e0000

def z367 : W := mkw 0x87def96640000000 0x21f7be5990000000 0x07fff17700000003 0x81fffc5dc0000000

def z368 : W := mkw 0x57d7ab0c3d3cac22 0x15f5eac30f4f2b08 0x46e70e002e383800 0x11b9c3800b8e0e00

def z369 : W := mkw 0x0020048002001080 0x0008012000800420 0xfee03e88ee00f8ff 0xffb80fa23b803e3f

def z370 : W := mkw 0x07def00000824000 0x01f7bc0000209000 0x37fff00011c7c003 0xcdfffc000471f000

def z371 : W := mkw 0x0304890400000000 0x00c1224100000000 0x0100c10700000000 0x00403041c0000000

def z372 : W := mkw 0x08432208861898a9 0x0210c8822186262a 0x78073008ee38f8fe 0x5e01cc023b8e3e3f

def z373 : W := mkw 0x1304890430242402 0x04c122410c090900 0x0000000000000000 0x0000000000000000

def z374 : W := mkw 0x084b722bc49bc93d 0x0212dc8af126f24f 0x1007f00fc03fc03e 0x0401fc03f00ff00f

def z375 : W := mkw 0x07fefdc000000000 0x01ffbf7000000000 0x87fffff000000003 0xa1fffffc00000000

def z376 : W := mkw 0x0800001106dbdbfd 0x0200000441b6f6ff 0x780000003ffffffc 0x5e0000000fffffff

def z377 : W := mkw 0x47def0103df6c240 0x11f7bc040f7db090 0xfffff1f03fffc7c3 0xfffffc7c0ffff1f0

def z378 : W := mkw 0x0000000000000000 0x0000000000000000 0x80003088c0000003 0xa0000c2230000000

def z379 : W := mkw 0x0398500039824000 0x00e614000e609000 0x77f8f0003fc7c003 0xddfe3c000ff1f000

def z380 : W := mkw 0x67fefdc03fb6f480 0x19ffbf700fedbd20 0x77fffe003ffff803 0xddffff800ffffe00

def z381 : W := mkw 0x0008500100834110 0x000214004020d044 0xb918f10f11c7c733 0xee463c43c471f1cc

def z382 : W := mkw 0x08632688861898a9 0x0218c9a22186262a 0xcee70e88ee3838fc 0x33b9c3a23b8e0e3f

def z383 : W := mkw 0x0390094000000000 0x00e4025000000000 0x0118017000000000 0x0046005c00000000

def z384 : W := mkw 0x03b00dc002001080 0x00ec037000800420 0xeff80ff02e0038c1 0xfbfe03fc0b800e30

def z385 : W := mkw 0x082956bbc2cb5bfd 0x020a55aef0b2d6ff 0xb918ffffd1c7ffff 0xee463ffff471ffff

def z386 : W := mkw 0x20285df342c377d4 0x080a177cd0b0ddf5 0xb918ffffd1c7ffff 0xee463ffff471ffff

def z387 : W := mkw 0x1000000100092d32 0x0400000040024b4c 0x0800000000003f30 0x0200000000000fcc

def z388 : W := mkw 0x87ffffeec0000000 0x21fffffbb0000000 0xbfffffffc000c0ff 0xeffffffff000303f

def z389 : W := mkw 0x84fff6eec0000000 0x213ffdbbb0000000 0x04fff0ffc0000003 0x013ffc3ff0000000

def z390 : W := mkw 0x00210688020818a0 0x000841a200820628 0xfee70e882e3838f3 0xffb9c3a20b8e0e3c

def z391 : W := mkw 0x1304890530252512 0x04c122414c094944 0x5307c107303f0702 0xd4c1f041cc0fc1c0

def z392 : W := mkw 0xa7fffffef9402640 0x29ffffffbe500990 0x87ffffffd1c00703 0xa1fffffff47001c0

def z393 : W := mkw 0x0862248086109089 0x0218892021842422 0x04e000000e000000 0x0138000003800000

def z394 : W := mkw 0xc44ff22ec4b6c000 0x3113fc8bb12db000 0x1007f00fc03fc002 0x0401fc03f00ff000

def z395 : W := mkw 0x0000002340010114 0x00000008d0004045 0x0000000fc000003c 0x00000003f000000f

def z396 : W := mkw 0x20000010024036c0 0x0800000400900db0 0x0800000000003fc0 0x0200000000000ff0

def z397 : W := mkw 0x03b00dc000000000 0x00ec037000000000 0x06e00e0000000000 0x01b8038000000000

def z398 : W := mkw 0x87ffffeec2001080 0x21fffffbb0800420 0xefffffffee0038c3 0xfbfffffffb800e30

def z399 : W := mkw 0x006b76bbc0c34354 0x001addaef030d0d5 0xbfffffffd1c7c7ff 0xeffffffff471f1ff

def z400 : W := mkw 0x23b58fdc3b4036c0 0x08ed63f70ed00db0 0xefffcfff3fc03fc3 0xfbfff3ffcff00ff0

def z401 : W := mkw 0x13000901302d2d32 0x04c002404c0b4b4c 0xdb000f00303f3f30 0xf6c003c00c0fcfcc

def z402 : W := mkw 0x0001020800000000 0x0000408200000000 0x82070e0800000002 0xa081c38200000000

def z403 : W := mkw 0x0063268880080820 0x0018c9a220020208 0xdee73e88e0383833 0xf7b9cfa2380e0e0c

def z404 : W := mkw 0x87ffffeef0240000 0x21fffffbbc090000 0xd7fffffff03f0003 0xf5fffffffc0fc000

def z405 : W := mkw 0x97fffffff0ef6f76 0x25fffffffc3bdbdd 0xfffffffff1ffffff 0xfffffffffc7fffff

def z406 : W := mkw 0x439000003db6c000 0x10e400000f6db000 0x77f800003fffc001 0xddfe00000ffff000

def z407 : W := mkw 0x47def0003db6c000 0x11f7bc000f6db000 0xfffff088ffffc0ff 0xfffffc223ffff03f

def z408 : W := mkw 0x23b00dd13b4137d0 0x08ec03744ed04df4 0xfff8cfff3fc73ff3 0xfffe33ffcff1cffc

def z409 : W := mkw 0x8c4ff22ec4188829 0x2313fc8bb106220a 0x1007f00fc038c03e 0x0401fc03f00e300f

def z410 : W := mkw 0x030ddb3f40c34354 0x00c376cfd030d0d5 0xbb1fffffd1c7c7ff 0xeec7fffff471f1ff

def z411 : W := mkw 0x18000001363dbdbb 0x060000004d8f6f6e 0x780000003e3ffffc 0x5e0000000f8fffff

def z412 : W := mkw 0x1367af8db02d2d32 0x04d9ebe36c0b4b4c 0xdfe7ff8ff03f3f33 0xf7f9ffe3fc0fcfcc

def z413 : W := mkw 0x844a7022c0000000 0x21129c08b0000000 0x00003000c0000000 0x00000c0030000000

def z414 : W := mkw 0x400850003db6c000 0x100214000f6db000 0x7118f0003fffc003 0xdc463c000ffff000

def z415 : W := mkw 0x13058b1d30ef6f76 0x04c162c74c3bdbdd 0xfb07cf0f31fffffe 0xfec1f3c3cc7fffff

def z416 : W := mkw 0x67fa7dd03fd2f6c0 0x19fe9f740ff4bdb0 0xeff83ff03fc0ffc1 0xfbfe0ffc0ff03ff0

def z417 : W := mkw 0x03b00dd000400240 0x00ec037400100090 0xaff80ff011c007c1 0xebfe03fc047001f0

def z418 : W := mkw 0x23b85df27bc276c4 0x08ee177c9ef09db1 0xeff83ff0ffc0ffcd 0xfbfe0ffc3ff03ff3

def z419 : W := mkw 0x20b004c00b001080 0x082c013002c00420 0x04e000000e000000 0x0138000003800000

def z420 : W := mkw 0xb7fffffffb6d3ff2 0x2dfffffffedb4ffc 0xffffffffffff3ff3 0xffffffffffffcffc

def z421 : W := mkw 0x0000000000824000 0x0000000000209000 0x3000000011c7c000 0x4c0000000471f000

def z422 : W := mkw 0x879cd96640000000 0x21e7365990000000 0x8118f1ffc0000003 0xa0463c7ff0000000

def z423 : W := mkw 0x47dff2083dbec820 0x11f7fc820f6fb208 0xfffffe083ffff833 0xffffff820ffffe0c

def z424 : W := mkw 0x33058b1d3b6d3ff2 0x0cc162c74edb4ffc 0xfb07cf0f3fff3ff2 0xfec1f3c3cfffcffc

def z425 : W := mkw 0x2bf32fc8bf18bca9 0x0afccbf22fc62f2a 0xfee73e88ee38f8ff 0xffb9cfa23b8e3e3f

def z426 : W := mkw 0x200000003b003480 0x080000000ec00d20 0x400000002e003800 0x100000000b800e00

def z427 : W := mkw 0x1b67af8db63dbdbb 0x06d9ebe36d8f6f6e 0xdfe7cf0f3e3f3f32 0xf7f9f3c3cf8fcfcc

def z428 : W := mkw 0x47def0003db6c000 0x11f7bc000f6db000 0x47ffc0003fff0000 0x11fff0000fffc000

def z429 : W := mkw 0x3394895539652752 0x0ce522554e5949d4 0x0118c17711c70700 0x0046305dc471c1c0

def z430 : W := mkw 0x1304890530252512 0x04c122414c094944 0x9900c10f10070732 0xe6403043c401c1cc

def z431 : W := mkw 0x87fefde6c0000000 0x21ffbf79b0000000 0x05f8f1f7c0000001 0x017e3c7df0000000

def z432 : W := mkw 0x6fffffd8bffefee9 0x1bfffff62fffbfba 0xfffffff8ffffffff 0xfffffffe3fffffff

def z433 : W := mkw 0x8000096640000000 0x2000025990000000 0x0000017700000000 0x0000005dc0000000

def z434 : W := mkw 0x8001022ec0000000 0x2000408bb0000000 0x0000000fc0000000 0x00000003f0000000

def z435 : W := mkw 0x47def0003db6c000 0x11f7bc000f6db000 0x111ff00011ffc002 0x0447fc00047ff000

def z436 : W := mkw 0x44da70003db6c000 0x11369c000f6db000 0x74f830003fffc001 0x5d3e0c000ffff000

def z437 : W := mkw 0x844ff23fc0c34354 0x2113fc8ff030d0d5 0xb91ff1ffd1c7c7ff 0xee47fc7ff471f1ff

def z438 : W := mkw 0xe7fffffefff6f6c0 0x39ffffffbffdbdb0 0xffffffffffffffc3 0xfffffffffffffff0

def z439 : W := mkw 0x2398597379c36754 0x08e6165cde70d9d5 0x0118c17711c70700 0x0046305dc471c1c0

def z440 : W := mkw 0x874ffb2ec0000000 0x21d3fecbb0000000 0x8307ff0fc0000002 0xa0c1ffc3f0000000

def z441 : W := mkw 0x400000003d348000 0x100000000f4d2000 0x400000002e380000 0x100000000b8e0000

def z442 : W := mkw 0x480000003fbed8a9 0x120000000fefb62a 0x780000003ffff8fc 0x5e0000000ffffe3f

def z443 : W := mkw 0x0008503340c34354 0x0002140cd030d0d5 0x8118f1ffd1c70703 0xa0463c7ff471c1c0

def z444 : W := mkw 0x47dffb0c3db6c000 0x11f7fec30f6db000 0xf7ffff0f3fffc003 0xfdffffc3cffff000

def z445 : W := mkw 0x87dff22ec0000000 0x21f7fc8bb0000000 0x07fff00fc0000003 0x81fffc03f0000000

def z446 : W := mkw 0x0020048002001080 0x0008012000800420 0x88000e80000038c0 0x220003a000000e30

def z447 : W := mkw 0x87ffffeec0000000 0x21fffffbb0000000 0x07ffcf7700000000 0x01fff3ddc0000000

def z448 : W := mkw 0x17dffb0d302d2d32 0x05f7fec34c0b4b4c 0xdfffff0f303f3f33 0xf7ffffc3cc0fcfcc

def z449 : W := mkw 0xaffffffeff58bee9 0x2bffffffbfd62fba 0xfffffffffff8ffff 0xfffffffffffe3fff

def z450 : W := mkw 0x679cd95039e66640 0x19e736540e799990 0x0118c17011c70700 0x0046305c0471c1c0

def z451 : W := mkw 0x4498500009824000 0x1126140002609000 0x0018000001c00000 0x0006000000700000

def z452 : W := mkw 0x0000003340410354 0x0000000cd01040d5 0x9900c1ffd00707fe 0xe640307ff401c1ff

def z453 : W := mkw 0x08622480861898a9 0x021889202186262a 0x7ce03080ee38f8fd 0x5f380c203b8e3e3f

def z454 : W := mkw 0x030cd03370e74354 0x00c3340cdc39d0d5 0xfb1ff1fff1ffc7ff 0xfec7fc7ffc7ff1ff

def z455 : W := mkw 0x0300090130012510 0x00c002404c004944 0xdb00cf0f30073f32 0xf6c033c3cc01cfcc

def z456 : W := mkw 0x0008503340c34354 0x0002140cd030d0d5 0x8918c1ffd1c707fc 0x2246307ff471c1ff

def z457 : W := mkw 0x4fdef0003fbed8a9 0x13f7bc000fefb62a 0x7ffff0003ffff8ff 0xdffffc000ffffe3f

def z458 : W := mkw 0x97f7afccb02c2c22 0x25fdebf32c0b0b08 0x46e70e0020383800 0x11b9c380080e0e00

def z459 : W := mkw 0x0008502340834114 0x00021408d020d045 0x0000c00700070000 0x00003001c001c000

def z460 : W := mkw 0x0000000000000000 0x0000000000000000 0x8100c10f00000002 0xa0403043c0000000

def z461 : W := mkw 0x13b58fcd302d2d32 0x04ed63f34c0b4b4c 0xdfffcfff303f3f33 0xf7fff3ffcc0fcfcc

def z462 : W := mkw 0x0008503340c34354 0x0002140cd030d0d5 0x9800f1ffc007c7fe 0x26003c7ff001f1ff

def z463 : W := mkw 0x846ff6aec0000000 0x211bfdabb0000000 0x86e7fe8fc0000003 0xa1b9ffa3f0000000

def z464 : W := mkw 0x8447a20c80000000 0x2111e88320000000 0x0007000000000000 0x0001c00000000000

def z465 : W := mkw 0x0800000004188829 0x020000000106220a 0x100000000038c03c 0x04000000000e300f

def z466 : W := mkw 0x0b67a688b63c98a9 0x02d9e9a22d8f262a 0xffe7fe88fe3ff8ff 0xfff9ffa23f8ffe3f

def z467 : W := mkw 0x2398597379c36754 0x08e6165cde70d9d5 0xb918f1ffd1c7c7ff 0xee463c7ff471f1ff

def z468 : W := mkw 0x84fb7feec0000000 0x213edffbb0000000 0x84f83fffc0000001 0x213e0ffff0000000

def z469 : W := mkw 0xc7ffffeefd348000 0x31fffffbbf4d2000 0xc7ffffffee380003 0xb1fffffffb8e0000

def z470 : W := mkw 0x57def9053db7e512 0x15f7be414f6df944 0x77fff1073fffc703 0xddfffc41cffff1c0

def z471 : W := mkw 0x67def9503df6e640 0x19f7be540f7db990 0x77fff1703fffc703 0xddfffc5c0ffff1c0

def z472 : W := mkw 0xa7bcddf67b4036c0 0x29ef377d9ed00db0 0xeff8cff73fc03fc1 0xfbfe33fdcff00ff0

def z473 : W := mkw 0x28632fd88658bee9 0x0a18cbf621962fba 0xfee73ff8ee38ffff 0xffb9cffe3b8e3fff

def z474 : W := mkw 0xc79cd96679a64000 0x31e736599e699000 0x0118c17711c70000 0x0046305dc471c000

def z475 : W := mkw 0x33b00dd13b6d3ff2 0x0cec03744edb4ffc 0xfff80ff03fff3ff1 0xfffe03fc0fffcffc

def z476 : W := mkw 0x10000000302c2c22 0x040000000c0b0b08 0x4000000020383800 0x10000000080e0e00

def z477 : W := mkw 0x08000000061898a9 0x020000000186262a 0xf8003088ee38f8ff 0xfe000c223b8e3e3f

def z478 : W := mkw 0x47def0327df6c244 0x11f7bc0c9f7db091 0x77fff0f0ffffc0cf 0xddfffc3c3ffff033

def z479 : W := mkw 0x0008502340834114 0x00021408d020d045 0x3118f00fd1c7c03f 0xcc463c03f471f00f

def z480 : W := mkw 0x0008500000000000 0x0002140000000000 0x0118f00000000003 0x80463c0000000000

def z481 : W := mkw 0x479cd03379e74354 0x11e7340cde79d0d5 0xb918f1ffd1c7c7ff 0xee463c7ff471f1ff

def z482 : W := mkw 0x0000001100410350 0x00000004401040d4 0xb918c1ff11c707f3 0xee46307fc471c1fc

def z483 : W := mkw 0x0000000000080820 0x0000000000020208 0x5800000020383830 0x56000000080e0e0c

def z484 : W := mkw 0x239009503b4036c0 0x08e402540ed00db0 0x691801703fc03fc0 0x5a46005c0ff00ff0

def z485 : W := mkw 0x13058b0c302c2c22 0x04c162c30c0b0b08 0xcb070f0030383f00 0xf2c1c3c00c0e0fc0

def z486 : W := mkw 0x0042200004108000 0x0010880001042000 0xfee73088ee38c0ff 0xffb9cc223b8e303f

def z487 : W := mkw 0x130ddb0d30af6d32 0x04c376c34c2bdb4c 0xfb1fff0f31ffff33 0xfec7ffc3cc7fffcc

def z488 : W := mkw 0x23b00dd03b4036c0 0x08ec03740ed00db0 0x89180ff011c03fc0 0x224603fc04700ff0

def z489 : W := mkw 0x10000001002d0932 0x04000000400b424c 0x10000000003f0030 0x04000000000fc00c

def z490 : W := mkw 0x27fefdd03b4036c0 0x09ffbf740ed00db0 0xeffffff03fc03fc3 0xfbfffffc0ff00ff0

def z491 : W := mkw 0x0390000000000000 0x00e4000000000000 0x07f8000000000001 0x81fe000000000000

def z492 : W := mkw 0x08210688861898a9 0x020841a22186262a 0xf8000e88ee38f8fc 0x7e0003a23b8e3e3f

def z493 : W := mkw 0x0000000000000000 0x0000000000000000 0x88000088c00000fc 0x220000223000003f

def z494 : W := mkw 0x44da70000d92c000 0x11369c000364b000 0x35f8f0001fc7c003 0xcd7e3c0007f1f000

def z495 : W := mkw 0x1005820d302d2d32 0x040160834c0b4b4c 0x5807c00f303f3f32 0x5601f003cc0fcfcc

def z496 : W := mkw 0x13058b0c302c2c22 0x04c162c30c0b0b08 0xda070e0820383832 0xf681c382080e0e0c

def z497 : W := mkw 0x1305820d302d0932 0x04c160834c0b424c 0x5307c00f303f0032 0xd4c1f003cc0fc00c

def z498 : W := mkw 0x5fffff8dbfbffdbb 0x17ffffe36fefff6e 0xffffff8fffffffff 0xffffffe3ffffffff

def z499 : W := mkw 0x0367af8c80000000 0x00d9ebe320000000 0x87e7ff8fc0000003 0xa1f9ffe3f0000000

def z500 : W := mkw 0x13058b0d00092d32 0x04c162c340024b4c 0x8b07cf0f00003f32 0xa2c1f3c3c0000fcc

def z501 : W := mkw 0x084b723bc4dbcb7d 0x0212dc8ef136f2df 0xb91ff1ffd1ffc7ff 0xee47fc7ff47ff1ff

def z502 : W := mkw 0x8ff7afcc861898a9 0x23fdebf32186262a 0x46e70e002e383800 0x11b9c3800b8e0e00

def z503 : W := mkw 0x500000013dbfed32 0x140000004f6ffb4c 0x780000003fffff30 0x5e0000000fffffcc

def z504 : W := mkw 0x13958b0d392d2d32 0x04e562c34e4b4b4c 0xffffcf0f3fff3f33 0xfffff3c3cfffcfcc

def z505 : W := mkw 0x0862248086109089 0x0218892021842422 0xbce03088ce00c0ff 0xef380c223380303f

def z506 : W := mkw 0x03200d8032003480 0x00c803600c800d20 0xefe00f803e003fc1 0xfbf803e00f800ff0

def z507 : W := mkw 0x0008503240c24244 0x0002140c90309091 0xa91831f0d1c0c7cd 0xea460c7c347031f3

def z508 : W := mkw 0x002854b342c353d4 0x000a152cd0b0d4f5 0xfff8ffffffc7ffff 0xfffe3ffffff1ffff

def z509 : W := mkw 0x07def03340c34354 0x01f7bc0cd030d0d5 0xbffff1ffd1c7c7ff 0xeffffc7ff471f1ff

def z510 : W := mkw 0xa3b10ffefb4036c0 0x28ec43ffbed00db0 0xeff80fffffc03fc1 0xfbfe03fffff00ff0

def z511 : W := mkw 0x18210f8d82093dbb 0x060843e360824f6e 0x88000f8fc0003ffc 0x220003e3f0000fff

def z512 : W := mkw 0x479cd00039a64000 0x11e734000e699000 0x531fc00031ff0002 0xd4c7f0000c7fc000

def z513 : W := mkw 0x33b58fcc3b2c3ca2 0x0ced63f30ecb0f28 0x46e70e002e383800 0x11b9c3800b8e0e00

def z514 : W := mkw 0x0000001100c34354 0x000000044030d0d5 0xb91801f011c7c7fd 0xee46007c0471f1ff

def z515 : W := mkw 0x086a74b2c6d2d2cd 0x021a9d2cb1b4b4b3 0x24f830f0cfc0c0cd 0x093e0c3c33f03033

def z516 : W := mkw 0x544ff20d04bfc932 0x1513fc83412ff24c 0x1007f00f003fc032 0x0401fc03c00ff00c

def z517 : W := mkw 0x0863268884188829 0x0218c9a22106220a 0x96e73e88c038c03f 0xa5b9cfa2300e300f

def z518 : W := mkw 0x4ffff6bbffffdbfd 0x13fffdaefffff6ff 0xffffffffffffffff 0xffffffffffffffff

def z519 : W := mkw 0x20b854f34bc353d4 0x082e153cd2f0d4f5 0xbdf8f1ffdfc7c7ff 0xef7e3c7ff7f1f1ff

def z520 : W := mkw 0x57def0013dbfed32 0x15f7bc004f6ffb4c 0x7ffff0003fffff33 0xdffffc000fffffcc

def z521 : W := mkw 0x10010b0d302d2d32 0x040042c34c0b4b4c 0xd8000f0f303f3f30 0x760003c3cc0fcfcc

def z522 : W := mkw 0x579cd90539a76512 0x15e736414e69d944 0x0118c10711c70700 0x00463041c471c1c0

def z523 : W := mkw 0x44d220000d108000 0x1134880003442000 0x04e000000e000000 0x0138000003800000

def z524 : W := mkw 0x1304890530252512 0x04c122414c094944 0xcb00cf0730073f00 0xf2c033c1cc01cfc0

def z525 : W := mkw 0x200850337bc377d4 0x0802140cdef0ddf5 0xf918f1ffffc7ffff 0xfe463c7ffff1ffff

def z526 : W := mkw 0xc7dff22efdb6c000 0x31f7fc8bbf6db000 0x77fff00fffffc003 0xddfffc03fffff000

def z527 : W := mkw 0x87bddfeec0000000 0x21ef77fbb0000000 0x8118cfffc0000000 0x204633fff0000000

def z528 : W := mkw 0x67fef4d03ff6d2c0 0x19ffbd340ffdb4b0 0x77fff0f03fffc0c3 0xddfffc3c0ffff030

def z529 : W := mkw 0x03058b0c30002400 0x00c162c30c000900 0xcb07cf0f30003f02 0xf2c1f3c3cc000fc0

def z530 : W := mkw 0x20200dd0024036c0 0x0808037400900db0 0xa9180ff011c03fc1 0xea4603fc04700ff0

def z531 : W := mkw 0x13258f8d322d3db2 0x04c963e34c8b4f6c 0xffe7cf8f3e3f3ff3 0xfff9f3e3cf8fcffc

def z532 : W := mkw 0x10000001302d2d32 0x040000004c0b4b4c 0xd900c10f303f3f32 0xf6403043cc0fcfcc

def z533 : W := mkw 0x23b00dd0024036c0 0x08ec037400900db0 0x8ff80ff000003fc1 0xa3fe03fc00000ff0

def z534 : W := mkw 0x400850337df7c354 0x1002140cdf7df0d5 0xf918f1ffffffc7ff 0xfe463c7ffffff1ff

def z535 : W := mkw 0x444ef00004b6c000 0x1113bc00012db000 0x311ff00011ffc003 0xcc47fc00047ff000

def z536 : W := mkw 0x4ff7a688bf3c98a9 0x13fde9a22fcf262a 0xfee73e88ee38f8ff 0xffb9cfa23b8e3e3f

def z537 : W := mkw 0x444ef00004b6c000 0x1113bc00012db000 0x76e7f0002e3fc003 0xddb9fc000b8ff000

def z538 : W := mkw 0x07dffb0c00000000 0x01f7fec300000000 0x87ffff0f00000003 0xa1ffffc3c0000000

def z539 : W := mkw 0x0000000000000000 0x0000000000000000 0x8900010010000700 0xe2400040040001c0

def z540 : W := mkw 0x0008503240c24244 0x0002140c90309091 0xa118f1ffc1c0c0cf 0xa8463c7ff0703033

def z541 : W := mkw 0x0000003340c34354 0x0000000cd030d0d5 0xb80001ffd1c7c7fc 0x6e00007ff471f1ff

def z542 : W := mkw 0x1347ab0d343dad32 0x04d1eac34d0f6b4c 0xffe7ff0f3e3fff33 0xfff9ffc3cf8fffcc

def z543 : W := mkw 0x53058b0d3dbfed32 0x14c162c34f6ffb4c 0xfb07cf0f3fffff32 0xfec1f3c3cfffffcc

def z544 : W := mkw 0x0300090030002400 0x00c002400c000900 0x42000e0020003800 0x1080038008000e00

def z545 : W := mkw 0x8498506240000000 0x2126141890000000 0x0018007000000000 0x0006001c00000000

def z546 : W := mkw 0x23f22dd03f50b6c0 0x08fc8b740fd42db0 0xffff3ff03ff8ffc3 0xffffcffc0ffe3ff0

def z547 : W := mkw 0x33b58fdc3b6c3ee2 0x0ced63f70edb0fb8 0xefff0ff03ff83fc1 0xfbffc3fc0ffe0ff0

def z548 : W := mkw 0x47def0003db6c000 0x11f7bc000f6db000 0x66ff30002ff8c001 0x19bfcc000bfe3000

def z549 : W := mkw 0x13058b3f706d2f76 0x04c162cfdc1b4bdd 0xdb07cffff03f3ffe 0xf6c1f3fffc0fcfff

def z550 : W := mkw 0x0000000030002400 0x000000000c000900 0x4800000030003f00 0x520000000c000fc0

def z551 : W := mkw 0x0000003340410354 0x0000000cd01040d5 0x0000017700000700 0x0000005dc00001c0

def z552 : W := mkw 0x0008503240400240 0x0002140c90100090 0xa918f1ffd1c007c3 0xea463c7ff47001f0

def z553 : W := mkw 0x80295feec0000000 0x200a57fbb0000000 0x8118ffffc0000003 0xa0463ffff0000000

def z554 : W := mkw 0x4ff7a688bf3c98a9 0x13fde9a22fcf262a 0x46e70e002e383800 0x11b9c3800b8e0e00

def z555 : W := mkw 0x00b004c000000000 0x002c013000000000 0x04f800f000000001 0x013e003c00000000

def z556 : W := mkw 0x07def00030240000 0x01f7bc000c090000 0x57fff000303f0003 0xd5fffc000c0fc000

def z557 : W := mkw 0x20b00dd00b4036c0 0x082c037402d00db0 0xacf80ff00fc03fc1 0x2b3e03fc03f00ff0

def z558 : W := mkw 0x0300091030402640 0x00c002440c100990 0xeb180ff031c03fc1 0xfac603fc0c700ff0

def z559 : W := mkw 0x0042200004108000 0x0010880001042000 0x24e030000e00c001 0x09380c0003803000

def z560 : W := mkw 0x23b00dd03b4036c0 0x08ec03740ed00db0 0x47f80f703fc03f00 0x11fe03dc0ff00fc0

def z561 : W := mkw 0x67bcddd03be676c0 0x19ef37740ef99db0 0xeff8cff03fc73fc1 0xfbfe33fc0ff1cff0

def z562 : W := mkw 0x47def0337df7c354 0x11f7bc0cdf7df0d5 0x77fff1773fffc703 0xddfffc5dcffff1c0

def z563 : W := mkw 0x4446a00004348000 0x1111a800010d2000 0x0007000000380000 0x0001c000000e0000

def z564 : W := mkw 0x0304800000000000 0x00c1200000000000 0x0307c00000000002 0x80c1f00000000000

def z565 : W := mkw 0x20200df3424137d4 0x0808037cd0904df5 0x88000fffc0003ffc 0x220003fff0000fff

def z566 : W := mkw 0x08210688820818a9 0x020841a22082062a 0xda070e88e03838fe 0xf681c3a2380e0e3f

def z567 : W := mkw 0x1005820c002c0822 0x04016083000b0208 0x0007000000380000 0x0001c000000e0000

def z568 : W := mkw 0x08632688861898a9 0x0218c9a22186262a 0xace03e88ce00f8fd 0x2b380fa233803e3f

def z569 : W := mkw 0x87fffffec0400240 0x21ffffffb0100090 0xafffffffd1c007c3 0xebfffffff47001f0

def z570 : W := mkw 0x0000090000002400 0x0000024000000900 0x88000f0000003f00 0x220003c000000fc0

def z571 : W := mkw 0x0008502240000000 0x0002140890000000 0x0000f00fc0000002 0x00003c03f0000000

def z572 : W := mkw 0x0008500000824000 0x0002140000209000 0xb918f088d1c7c0ff 0xee463c223471f03f

def z573 : W := mkw 0xa79cd97679402640 0x29e7365d9e500990 0x0118c17711c00700 0x0046305dc47001c0

def z574 : W := mkw 0x006b76aac0000000 0x001addaab0000000 0x87ffffffc0000003 0xa1fffffff0000000

def z575 : W := mkw 0x03058b0d00010110 0x00c162c340004044 0x9b07cf0f10070732 0xe6c1f3c3c401c1cc

def z576 : W := mkw 0x0304800030240000 0x00c120000c090000 0x0100c00010070000 0x004030000401c000

def z577 : W := mkw 0x0008503240c24244 0x0002140c90309091 0x0018007001c00000 0x0006001c00700000

def z578 : W := mkw 0xa7fffffffbc377d4 0x29fffffffef0ddf5 0xffffffffffc7ffff 0xfffffffffff1ffff

def z579 : W := mkw 0x87ffffeec0000000 0x21fffffbb0000000 0x06ff3ef0c0000001 0x01bfcfbc30000000

def z580 : W := mkw 0x03d220003d108000 0x00f488000f442000 0x77ff30003ff8c003 0xddffcc000ffe3000

def z581 : W := mkw 0x87ffffffc0410354 0x21fffffff01040d5 0x8fffffffc00007ff 0xa3fffffff00001ff

def z582 : W := mkw 0x0063268882001080 0x0018c9a220800420 0xeee73e88ee0038c3 0xfbb9cfa23b800e30

def z583 : W := mkw 0x479cd0003db6c000 0x11e734000f6db000 0x7118c0003fffc000 0x5c4630000ffff000

def z584 : W := mkw 0x47d6a0003d348000 0x11f5a8000f4d2000 0x57e7c0003e3f0002 0xd5f9f0000f8fc000

def z585 : W := mkw 0x13058b0d302d2d32 0x04c162c34c0b4b4c 0x1107c10f103f0732 0x0441f043c40fc1cc

def z586 : W := mkw 0x10010b0c00082c22 0x040042c300020b08 0x00000e0000003800 0x0000038000000e00

def z587 : W := mkw 0x0398503379c34354 0x00e6140cde70d0d5 0xfff8f1ffffc7c7ff 0xfffe3c7ffff1f1ff

def z588 : W := mkw 0x07def00039000000 0x01f7bc000e400000 0x67fff0003fc00003 0xd9fffc000ff00000

def z589 : W := mkw 0x0843220884188829 0x0210c8822106220a 0x76e73008ee38c03f 0xddb9cc023b8e300f

def z590 : W := mkw 0x8c6ff6aec61898a9 0x231bfdabb186262a 0xfee7fe8fee38f8ff 0xffb9ffa3fb8e3e3f

def z591 : W := mkw 0x08632688861898a9 0x0218c9a22186262a 0x56e73e08ee38f83e 0x15b9cf823b8e3e0f

def z592 : W := mkw 0x08632688861898a9 0x0218c9a22186262a 0x34e73088ce38c0ff 0x0d39cc22338e303f

def z593 : W := mkw 0x47def0000d92c000 0x11f7bc000364b000 0x27fff0000fc0c003 0x89fffc0003f03000

def z594 : W := mkw 0x47def0013db7c110 0x11f7bc004f6df044 0xfffff10f3fffc733 0xfffffc43cffff1cc

def z595 : W := mkw 0x2390095039402640 0x08e402540e500990 0xa91801f011c007c1 0xea46007c047001f0

def z596 : W := mkw 0x0b632f88b618bca9 0x02d8cbe22d862f2a 0xffe73f88fe38ffff 0xfff9cfe23f8e3fff

def z597 : W := mkw 0x08632688861898a9 0x0218c9a22186262a 0xdee70e082e383832 0xf7b9c3820b8e0e0c

def z598 : W := mkw 0x1b67af8cb63cbcab 0x06d9ebe32d8f2f2a 0x46e70e002e383800 0x11b9c3800b8e0e00

def z599 : W := mkw 0x0000000100010110 0x0000000040004044 0x1000c00f00070032 0x04003003c001c00c

def z600 : W := mkw 0x1004800500250112 0x0401200140094044 0x0000c00700070000 0x00003001c001c000

def z601 : W := mkw 0x600000103ff6f6c0 0x180000040ffdbdb0 0x780000003fffffc0 0x5e0000000ffffff0

def z602 : W := mkw 0x0300090030002400 0x00c002400c000900 0x0100010010000700 0x00400040040001c0

def z603 : W := mkw 0x97ffffeff0252512 0x25fffffbfc094944 0x87ffffffd0070703 0xa1fffffff401c1c0

def z604 : W := mkw 0x67f6add03f74b6c0 0x19fdab740fdd2db0 0xefff0ff03ff83fc1 0xfbffc3fc0ffe0ff0

def z605 : W := mkw 0x4cfb76888f9ad8a9 0x133edda223e6b62a 0xfeff3e88eff8f8ff 0xffbfcfa23bfe3e3f

def z606 : W := mkw 0x44da70334dd3c354 0x11369c0cd374f0d5 0xbdf8f1ffdfc7c7ff 0xef7e3c7ff7f1f1ff

def z607 : W := mkw 0x0001020800080820 0x0000408200020208 0x88000e0800003830 0x2200038200000e0c

def z608 : W := mkw 0x0000000100010110 0x0000000040004044 0xb900f18fd007c7ff 0xee403c63f401f1ff

def z609 : W := mkw 0x0808503346dbdbfd 0x0202140cd1b6f6ff 0xf918f1ffffffffff 0xfe463c7fffffffff

def z610 : W := mkw 0x4ffff688bfbed8a9 0x13fffda22fefb62a 0x77fffe003ffff803 0xddffff800ffffe00

def z611 : W := mkw 0x57d7ab0d3d3dad32 0x15f5eac34f4f6b4c 0xdfe7cf0f3e3f3f32 0xf7f9f3c3cf8fcfcc

def z612 : W := mkw 0x0304800130250110 0x00c120004c094044 0xdb07c10f303f0732 0xf6c1f043cc0fc1cc

def z613 : W := mkw 0x0008503340c34354 0x0002140cd030d0d5 0x3118f17711c7c703 0xcc463c5dc471f1c0

def z614 : W := mkw 0x67def0103ff6f6c0 0x19f7bc040ffdbdb0 0x7ffff0003fffffc3 0xdffffc000ffffff0

def z615 : W := mkw 0x004a703344d3c354 0x00129c0cd134f0d5 0xfffff1ffffffc7ff 0xfffffc7ffffff1ff

def z616 : W := mkw 0x23b00dd03b4036c0 0x08ec03740ed00db0 0x25f801f01fc007c1 0x097e007c07f001f0

def z617 : W := mkw 0x10010b3f40492f76 0x040042cfd0124bdd 0x88000fffc0003ffc 0x220003fff0000fff

def z618 : W := mkw 0x0862248086109089 0x0218892021842422 0xeee03e80ee00f8cd 0xfbb80fa03b803e33

def z619 : W := mkw 0x0001020800080820 0x0000408200020208 0x42070e0020383800 0x1081c380080e0e00

def z620 : W := mkw 0x13058b0d302d2d32 0x04c162c34c0b4b4c 0x5207ce0f203f3832 0x1481f383c80fce0c

def z621 : W := mkw 0x84fa74f2c0c24244 0x213e9d3cb0309091 0x24f830f0c1c0c0cd 0x093e0c3c30703033

def z622 : W := mkw 0xa7f7afccbb003480 0x29fdebf32ec00d20 0x46e70e002e003800 0x11b9c3800b800e00

def z623 : W := mkw 0x0042200000000000 0x0010880000000000 0x06e7300000000003 0x81b9cc0000000000

def z624 : W := mkw 0x23f32fd8bb4036c0 0x08fccbf62ed00db0 0xefff3ff8ffc03fc3 0xfbffcffe3ff00ff0

def z625 : W := mkw 0x0008503340c34354 0x0002140cd030d0d5 0x381830f0d1c7c7fd 0x4e060c3c3471f1ff

def z626 : W := mkw 0x4c4ff20884bec829 0x1313fc82212fb20a 0x1007f008c03fc03e 0x0401fc02300ff00f

def z627 : W := mkw 0x87ffffefc0010110 0x21fffffbf0004044 0x9fffffffd0070733 0xe7fffffff401c1cc

def z628 : W := mkw 0x0008502240824004 0x0002140890209001 0x00003000c000c00c 0x00000c0030003003

def z629 : W := mkw 0x08210688820818a9 0x020841a22082062a 0x00000e0000003800 0x0000038000000e00

def z630 : W := mkw 0x444a70000492c000 0x11129c000124b000 0x000030000000c000 0x00000c0000003000

def z631 : W := mkw 0x28f326d88f589ae9 0x0a3cc9b623d626ba 0xfeff3ef8eff8f8ff 0xffbfcfbe3bfe3e3f

def z632 : W := mkw 0x0000001000400240 0x0000000400100090 0x880001f0000007c0 0x2200007c000001f0

def z633 : W := mkw 0x08632688820818a9 0x0218c9a22082062a 0x8ee73e88c00038ff 0xa3b9cfa230000e3f

def z634 : W := mkw 0x20b004d03b4036c0 0x082c01340ed00db0 0x6cf800f03fc03fc1 0x5b3e003c0ff00ff0

def z635 : W := mkw 0x8ff7afcc861898a9 0x23fdebf32186262a 0xfee73e88ee38f8ff 0xffb9cfa23b8e3e3f

def z636 : W := mkw 0x00010b0c00000000 0x000042c300000000 0x80000f0f00000000 0x200003c3c0000000

def z637 : W := mkw 0x0005820c00000000 0x0001608300000000 0x0007c00f00000002 0x0001f003c0000000

def z638 : W := mkw 0x48632688bfbed8a9 0x1218c9a22fefb62a 0xfee73e88fffff8ff 0xffb9cfa23ffffe3f

def z639 : W := mkw 0x0063268880000000 0x0018c9a220000000 0x06e70e0000000000 0x01b9c38000000000

def z640 : W := mkw 0x0008502340834114 0x00021408d020d045 0x9118f1ffc007c03f 0xa4463c7ff001f00f

def z641 : W := mkw 0x47def00004b6c000 0x11f7bc00012db000 0x17fff000003fc003 0x85fffc00000ff000

def z642 : W := mkw 0x08632688861898a9 0x0218c9a22186262a 0xeee70e802e3838c1 0xfbb9c3a00b8e0e30

def z643 : W := mkw 0x2bf22dd0bf50b6c9 0x0afc8b742fd42db2 0xeff83ff0ffc0ffcd 0xfbfe0ffc3ff03ff3

def z644 : W := mkw 0x444ef03344f7c354 0x1113bc0cd13df0d5 0xb91ff1ffd1ffc7ff 0xee47fc7ff47ff1ff

def z645 : W := mkw 0x64fa74d00fd2d2c0 0x193e9d3403f4b4b0 0x24f830f00fc0c0c1 0x093e0c3c03f03030

def z646 : W := mkw 0x239000103b4036c0 0x08e400040ed00db0 0x6ff800003fc03fc1 0xdbfe00000ff00ff0

def z647 : W := mkw 0x03058b0c00000000 0x00c162c300000000 0x02070e0000000000 0x0081c38000000000

def z648 : W := mkw 0x0000000000000000 0x0000000000000000 0x2118000011c00001 0xc846000004700000

def z649 : W := mkw 0x33958b5d396d2f72 0x0ce562d74e5b4bdc 0xdb1fcf7f31ff3f32 0xf6c7f3dfcc7fcfcc

def z650 : W := mkw 0x1008503370ef6f76 0x0402140cdc3bdbdd 0xf918f1fff1ffffff 0xfe463c7ffc7fffff

def z651 : W := mkw 0x0000001000400240 0x0000000400100090 0xb91831f8d1c0c7ff 0xee460c7e347031ff

def z652 : W := mkw 0x28210fd882483ee9 0x0a0843f620920fba 0x88000ff8c0003ffc 0x220003fe30000fff

def z653 : W := mkw 0x0008503340c34354 0x0002140cd030d0d5 0x3018f0ffc1c7c0ff 0x0c063c3ff071f03f

def z654 : W := mkw 0x0008502340010110 0x00021408d0004044 0x9918f1ffd0070733 0xe6463c7ff401c1cc

def z655 : W := mkw 0x0000000000000000 0x0000000000000000 0x300030000000c003 0xcc000c0000003000

def z656 : W := mkw 0x20b004d00b4012c0 0x082c013402d004b0 0xadf801f01fc007c1 0xeb7e007c07f001f0

def z657 : W := mkw 0x1b47ab0db43dad3b 0x06d1eac36d0f6b4e 0xdb07ff0ff03fff3e 0xf6c1ffc3fc0fffcf

def z658 : W := mkw 0x0862248086109089 0x0218892021842422 0x76e73080ee38c0cf 0xddb9cc203b8e3033

def z659 : W := mkw 0x0008500000824000 0x0002140000209000 0x2018300001c0c001 0x08060c0000703000

def z660 : W := mkw 0x200000103b4036c0 0x080000040ed00db0 0xe91801f03fc03fc1 0xfa46007c0ff00ff0

def z661 : W := mkw 0x0001020800080820 0x0000408200020208 0x1007000800380032 0x0401c002000e000c

def z662 : W := mkw 0x0390090039002400 0x00e402400e400900 0xeff80f003fc03f01 0xfbfe03c00ff00fc0

def z663 : W := mkw 0x130ddb2f70af6d36 0x04c376cbdc2bdb4d 0xdb07ff0ff03fff3e 0xf6c1ffc3fc0fffcf

def z664 : W := mkw 0x0020048000000000 0x0008012000000000 0x86e00e8000000001 0xa1b803a000000000

def z665 : W := mkw 0x47fff688bdb6c000 0x11fffda22f6db000 0xf7fffe88ffffc003 0xfdffffa23ffff000

def z666 : W := mkw 0x33bddfff7bef7ff6 0x0cef77ffdefbdffd 0xffffffffffffffff 0xffffffffffffffff

def z667 : W := mkw 0x0000000000000000 0x0000000000000000 0x66e000002e000001 0xd9b800000b800000

def z668 : W := mkw 0x0000000004108000 0x0000000001042000 0x700000002e38c000 0x5c0000000b8e3000

def z669 : W := mkw 0x97ffffefc02d0932 0x25fffffbf00b424c 0x97ffffffc03f0033 0xa5fffffff00fc00c

def z670 : W := mkw 0x33258fdd326d3ff2 0x0cc963f74c9b4ffc 0xdb07cfff303f3ff2 0xf6c1f3ffcc0fcffc

def z671 : W := mkw 0x0043220880000000 0x0010c88220000000 0x00073008c0000002 0x0001cc0230000000

def z672 : W := mkw 0x0300000030000000 0x00c000000c000000 0x4300000030000000 0xd0c000000c000000

def z673 : W := mkw 0x2390095039402640 0x08e402540e500990 0xcb180f7031c03f00 0xf2c603dc0c700fc0

def z674 : W := mkw 0x0b67af8c861898a9 0x02d9ebe32186262a 0xffe7ff8fee38f8ff 0xfff9ffe3fb8e3e3f

def z675 : W := mkw 0x93258feff02d2d32 0x24c963fbfc0b4b4c 0xdb07cffff03f3f32 0xf6c1f3fffc0fcfcc

def z676 : W := mkw 0x20b004d00b4012c0 0x082c013402d004b0 0xeef80ef02fc038c1 0xfbbe03bc0bf00e30

def z677 : W := mkw 0xc7ffffccbdb6c000 0x31fffff32f6db000 0x77fffe003fffc003 0xddffff800ffff000

def z678 : W := mkw 0x23b85dd03bc276c0 0x08ee17740ef09db0 0xfff8fff03fc7ffc3 0xfffe3ffc0ff1fff0

def z679 : W := mkw 0x33b48dd53b6537d2 0x0ced23754ed94df4 0xeff8cff73fc73fc1 0xfbfe33fdcff1cff0

def z680 : W := mkw 0x0304890030242400 0x00c122400c090900 0xdb07cf00303f3f02 0xf6c1f3c00c0fcfc0

def z681 : W := mkw 0x1005820d002d0932 0x04016083400b424c 0x9907c10f103f0732 0xe641f043c40fc1cc

def z682 : W := mkw 0x18632f8d8619bdbb 0x0618cbe361866f6e 0xfee73f8fee38ffff 0xffb9cfe3fb8e3fff

def z683 : W := mkw 0x47def0237db7c114 0x11f7bc08df6df045 0x77fff00fffffc03f 0xddfffc03fffff00f

def z684 : W := mkw 0x474ef00034b6c000 0x11d3bc000d2db000 0x5307f000303fc002 0xd4c1fc000c0ff000

def z685 : W := mkw 0x0304800030240000 0x00c120000c090000 0x4207000020380000 0x1081c000080e0000

def z686 : W := mkw 0x47d6a0003d348000 0x11f5a8000f4d2000 0x76e730002e38c003 0xddb9cc000b8e3000

def z687 : W := mkw 0x444ef02344b7c114 0x1113bc08d12df045 0x1007f00fc03fc03e 0x0401fc03f00ff00f

def z688 : W := mkw 0x23b00df37b4137d4 0x08ec037cded04df5 0xeff80fffffc03ffd 0xfbfe03fffff00fff

def z689 : W := mkw 0x23200dd0324036c0 0x08c803740c900db0 0xcb000ff030003fc0 0xf2c003fc0c000ff0

def z690 : W := mkw 0x47fefdc03db6c000 0x11ffbf700f6db000 0xf7fffff03fffc003 0xfdfffffc0ffff000

def z691 : W := mkw 0x1b6fffbff6ffffff 0x06dbffeffdbfffff 0xffffffffffffffff 0xffffffffffffffff

def z692 : W := mkw 0x844ff22fc0834114 0x2113fc8bf020d045 0x1007f00fc007c03e 0x0401fc03f001f00f

def z693 : W := mkw 0x23b85df37bc377d4 0x08ee177cdef0ddf5 0xeff8cff73fc73fc1 0xfbfe33fdcff1cff0

def z694 : W := mkw 0x1b67af8cb63cbcab 0x06d9ebe32d8f2f2a 0xfee73e88ee38f8ff 0xffb9cfa23b8e3e3f

def z695 : W := mkw 0x4ffef480bfb6d089 0x13ffbd202fedb422 0x77fff080ffffc0cf 0xddfffc203ffff033

def z696 : W := mkw 0x2bf32fd8bf58bee9 0x0afccbf62fd62fba 0xefff0ff03ff83fc1 0xfbffc3fc0ffe0ff0

def z697 : W := mkw 0x0008503340c34354 0x0002140cd030d0d5 0x3918c17711c7c7fc 0x4e46305dc471f1ff

def z698 : W := mkw 0x0008501000c24240 0x0002140400309090 0xb918f1f011c7c7c3 0xee463c7c0471f1f0

def z699 : W := mkw 0x130cd93770e76756 0x04c3364ddc39d9d5 0x0118c17711c70700 0x0046305dc471c1c0

def z700 : W := mkw 0x0800000006109089 0x0200000001842422 0x200000000e00c0cc 0x0800000003803033

def z701 : W := mkw 0x18632689b63dbdbb 0x0618c9a26d8f6f6e 0xfee73e88fe3fffff 0xffb9cfa23f8fffff

def z702 : W := mkw 0x440cd00000a64000 0x1103340000299000 0x0000c00000070000 0x000030000001c000

def z703 : W := mkw 0x08632688861898a9 0x0218c9a22186262a 0x66e73e80ee38f8cd 0x19b9cfa03b8e3e33

def z704 : W := mkw 0x879cd97740c34354 0x21e7365dd030d0d5 0x0118c17711c70700 0x0046305dc471c1c0

def z705 : W := mkw 0x8cfb76eac61898a9 0x233eddbab186262a 0xfeff3ef8ee38f8ff 0xffbfcfbe3b8e3e3f

def z706 : W := mkw 0x13058b0d302d2d32 0x04c162c34c0b4b4c 0x8900cf0f10073f30 0x224033c3c401cfcc

def z707 : W := mkw 0x83258feec0000000 0x20c963fbb0000000 0x82070fffc0000000 0x2081c3fff0000000

def z708 : W := mkw 0x80210feec0000000 0x200843fbb0000000 0x82070fffc0000002 0xa081c3fff0000000

def z709 : W := mkw 0x08632688861898a9 0x0218c9a22186262a 0x76e73e88ee38f8ff 0x1db9cfa23b8e3e3f

def z710 : W := mkw 0x87ffffeec0000000 0x21fffffbb0000000 0xcfffffffe0003803 0xf3fffffff8000e00

def z711 : W := mkw 0x87bddfeec0000000 0x21ef77fbb0000000 0x0118cf7700000000 0x004633ddc0000000

def z712 : W := mkw 0x006a74a2c0000000 0x001a9d28b0000000 0x85f8f1ffc0000003 0xa17e3c7ff0000000

def z713 : W := mkw 0xc7dffb6e7db6c000 0x31f7fedb9f6db000 0xf7ffff7f3fffc003 0xfdffffdfcffff000

def z714 : W := mkw 0x80295feec0824000 0x200a57fbb0209000 0xb118ffffd1c7c003 0xec463ffff471f000

def z715 : W := mkw 0x47d6a0003db6c000 0x11f5a8000f6db000 0x77ff00003fffc001 0xddffc0000ffff000

def z716 : W := mkw 0x004220000492c000 0x001088000124b000 0x76e730003fffc003 0xddb9cc000ffff000

def z717 : W := mkw 0x47def9403db6c000 0x11f7be500f6db000 0x77fff1703fffc003 0xddfffc5c0ffff000

def z718 : W := mkw 0x47def0003db6c000 0x11f7bc000f6db000 0x57ffc0003fff0002 0xd5fff0000fffc000

def z719 : W := mkw 0x08632688861898a9 0x0218c9a22186262a 0x7ee73e80ee38f8fd 0x5fb9cfa03b8e3e3f

def z720 : W := mkw 0x87f7afdd80c34354 0x21fdebf76030d0d5 0x3ee70e0011c7c7fc 0x4fb9c3800471f1ff

def z721 : W := mkw 0x23b00dd03b4036c0 0x08ec03740ed00db0 0xfff80ff03fc0fffd 0xfffe03fc0ff03fff

def z722 : W := mkw 0x80210feec0000000 0x200843fbb0000000 0x86e00fffc0000001 0xa1b803fff0000000

def z723 : W := mkw 0x2000001102c377d4 0x0800000440b0ddf5 0x3800000011c7fffc 0x4e0000000471ffff

def z724 : W := mkw 0x47d6a0337d758354 0x11f5a80cdf5d60d5 0xcee701ffee3807fc 0x33b9c07ffb8e01ff

def z725 : W := mkw 0x87ffffeef0000000 0x21fffffbbc000000 0xc7fffffff0000003 0xf1fffffffc000000

def z726 : W := mkw 0x87ffffeec2001080 0x21fffffbb0800420 0xffffffffee00f8ff 0xfffffffffb803e3f

def z727 : W := mkw 0x8fffffeec4188829 0x23fffffbb106220a 0xbfffffffc038c0ff 0xeffffffff00e303f

def z728 : W := mkw 0x47d6a0113df7c354 0x11f5a8044f7df0d5 0x7ee700003fffc7fc 0x5fb9c0000ffff1ff

def z729 : W := mkw 0xc7ffffeefdb6c000 0x31fffffbbf6db000 0x47ffcf773fff0000 0x11fff3ddcfffc000

def z730 : W := mkw 0x130ddb2e702c2c22 0x04c376cb9c0b0b08 0xc31fffffe0383803 0xb0c7fffff80e0e00

def z731 : W := mkw 0x8b258feec20818a9 0x22c963fbb082062a 0xdb07cfffe03838fe 0xf6c1f3fff80e0e3f

def z732 : W := mkw 0xc7ffffeefdb6e400 0x31fffffbbf6db900 0xffffffffffffff03 0xffffffffffffffc0

def z733 : W := mkw 0x97ffffeef02c2c22 0x25fffffbbc0b0b08 0xdfffffffe0383833 0xf7fffffff80e0e0c

def z734 : W := mkw 0x87ffffeef0240000 0x21fffffbbc090000 0x87ffffffd0070003 0xa1fffffff401c000

def z735 : W := mkw 0x086b76bbc6dbdbfd 0x021addaef1b6f6ff 0x47ffcf773fff3f00 0x11fff3ddcfffcfc0

def z736 : W := mkw 0x4ffff699bfffdbfd 0x13fffda66ffff6ff 0xfffffe88ffffffff 0xffffffa23fffffff

def z737 : W := mkw 0x3bf7afccbf3cbcab 0x0efdebf32fcf2f2a 0x46e70e002e383800 0x11b9c3800b8e0e00

def z738 : W := mkw 0x8cfa74e2c6109089 0x233e9d38b1842422 0xbdf8f1ffce00c0ff 0xef7e3c7ff380303f

def z739 : W := mkw 0x23b85de37b837594 0x08ee1778dee0dd65 0x56e0fe0fee07f83e 0x15b83f83fb81fe0f

def z740 : W := mkw 0x0001021900cb4b74 0x000040864032d2dd 0xfa070e0831fffffe 0xfe81c3820c7fffff

def z741 : W := mkw 0x87bcdde642001080 0x21ef377990800420 0xeff8cff72e0038c1 0xfbfe33fdcb800e30

def z742 : W := mkw 0xc7ffffeec0a64000 0x31fffffbb0299000 0x87ffffffc0070003 0xa1fffffff001c000

def z743 : W := mkw 0xc44ef02644b6c000 0x3113bc09912db000 0x1007f007003fc002 0x0401fc01c00ff000

def z744 : W := mkw 0x8cfff6eec61898a9 0x233ffdbbb186262a 0x34fff0ffce38c0ff 0x0d3ffc3ff38e303f

def z745 : W := mkw 0x0008502240000000 0x0002140890000000 0x9118f1ffd0070003 0xe4463c7ff401c000

def z746 : W := mkw 0x03b85de279824000 0x00ee17789e609000 0xf7f8ffffffc7c003 0xfdfe3ffffff1f000

def z747 : W := mkw 0x0821069982491bfd 0x020841a6609246ff 0x88000e88c0003ffc 0x220003a230000fff

def z748 : W := mkw 0x202004903b4036c0 0x080801240ed00db0 0xeff80ff03fc03fc1 0xfbfe03fc0ff00ff0

def z749 : W := mkw 0x0800001106d3d3dd 0x0200000441b4f4f7 0x380000001fc7c7fc 0x4e00000007f1f1ff

def z750 : W := mkw 0x54db7b0d0d9bed32 0x1536dec34366fb4c 0xacf83f0f0fc0ff31 0x2b3e0fc3c3f03fcc

def z751 : W := mkw 0x8b67afeec61898a9 0x22d9ebfbb186262a 0xffe7ffffee38f8ff 0xfff9fffffb8e3e3f

def z752 : W := mkw 0x00210688020818a0 0x000841a200820628 0xfee73e88ee38f8ff 0xffb9cfa23b8e3e3f

def z753 : W := mkw 0x87ffffeef9002400 0x21fffffbbe400900 0xefffffffffc03f03 0xfbfffffffff00fc0

def z754 : W := mkw 0x0bfb7feac61898a9 0x02fedffab186262a 0xffffffffee38f8ff 0xfffffffffb8e3e3f

def z755 : W := mkw 0x47def0227db6c000 0x11f7bc089f6db000 0x77fff1773fffc003 0xddfffc5dcffff000

def z756 : W := mkw 0x20000011024137d4 0x0800000440904df5 0x0800000000003ffc 0x0200000000000fff

def z757 : W := mkw 0x086326aac61898a9 0x0218c9aab186262a 0xfee73fffee38f8ff 0xffb9cffffb8e3e3f

def z758 : W := mkw 0x87def966c0000000 0x21f7be59b0000000 0x0118f177c0000000 0x00463c5df0000000

def z759 : W := mkw 0x13058b0d002d2d32 0x04c162c3400b4b4c 0x9b07cf0f003f3f32 0xa6c1f3c3c00fcfcc

def z760 : W := mkw 0x47d6a0003db6c000 0x11f5a8000f6db000 0x76e730003fffc003 0xddb9cc000ffff000

def z761 : W := mkw 0x87f7afeec0000000 0x21fdebfbb0000000 0x87ff0fffc0000001 0xa1ffc3fff0000000

def z762 : W := mkw 0x87ffffeec0000000 0x21fffffbb0000000 0x811fffffc0000002 0x2047fffff0000000

def z763 : W := mkw 0x13058b0d302d2d32 0x04c162c34c0b4b4c 0x5b07cf07303f3f30 0x56c1f3c1cc0fcfcc

def z764 : W := mkw 0x83b10feec0000000 0x20ec43fbb0000000 0x86e00fffc0000000 0x21b803fff0000000

def z765 : W := mkw 0x084b722ac4188829 0x0212dc8ab106220a 0x911ff1ffc038c03f 0xa447fc7ff00e300f

def z766 : W := mkw 0x879cd96670002400 0x21e736599c000900 0x0118c17710000700 0x0046305dc40001c0

def z767 : W := mkw 0x8fffffeec61898a9 0x23fffffbb186262a 0xf7ffffffee38f803 0xfdfffffffb8e3e00

def z768 : W := mkw 0x8498596640000000 0x2126165990000000 0x0018017700000000 0x0006005dc0000000

def z769 : W := mkw 0xa44ff23efb4036c0 0x2913fc8fbed00db0 0x6807f00fffc03fc2 0x5a01fc03fff00ff0

def z770 : W := mkw 0x0862249186d3d3dd 0x0218892461b4f4f7 0x3ce03080dfc7c7fd 0x4f380c2037f1f1ff

def z771 : W := mkw 0x130ddb3e70ee6e66 0x04c376cf9c3b9b99 0x621f3ef0e1f8f8cd 0x1887cfbc387e3e33

def z772 : W := mkw 0x84fb7feec0000000 0x213edffbb0000000 0x85f8ffffc0000003 0xa17e3ffff0000000

def z773 : W := mkw 0x87ffffeec0000000 0x21fffffbb0000000 0x85f8ffffc0000001 0x217e3ffff0000000

def z774 : W := mkw 0x94fa74e3f02d2d32 0x253e9d38fc0b4b4c 0x5cf830f0f03f3f31 0x573e0c3c3c0fcfcc

def z775 : W := mkw 0x80210feec0000000 0x200843fbb0000000 0x80003fffc0000003 0xa0000ffff0000000

def z776 : W := mkw 0x879cd96640000000 0x21e7365990000000 0x8118c1f700000001 0xa046307dc0000000

def z777 : W := mkw 0x83b00de640000000 0x20ec037990000000 0x87f80ff700000001 0xa1fe03fdc0000000

def z778 : W := mkw 0x00b854e240000000 0x002e153890000000 0x85f8f1ffc0000003 0xa17e3c7ff0000000

def z779 : W := mkw 0x87ffffeec0000000 0x21fffffbb0000000 0x06fffeffc0000003 0x01bfffbff0000000

def z780 : W := mkw 0x44da70003db6c000 0x11369c000f6db000 0x76ff30003fffc003 0xddbfcc000ffff000

def z781 : W := mkw 0x0000001100c34354 0x000000044030d0d5 0x38003008d1c7c7fe 0x4e000c023471f1ff

def z782 : W := mkw 0xc7def9443db6c000 0x31f7be510f6db000 0x77fff0003fffc003 0xddfffc000ffff000

def z783 : W := mkw 0x0000001104d3c354 0x000000044134f0d5 0x780000003fffc7fc 0x5e0000000ffff1ff

def z784 : W := mkw 0xc7ffffeefd348000 0x31fffffbbf4d2000 0xd7fffffffe3f0003 0xf5ffffffff8fc000

def z785 : W := mkw 0x47def0003db6c000 0x11f7bc000f6db000 0x7ffff0003fffc0ff 0xdffffc000ffff03f

def z786 : W := mkw 0x30000011396d2f72 0x0c0000044e5b4bdc 0x5800000031ff3f30 0x560000000c7fcfcc

def z787 : W := mkw 0x646efdd006f6f6c0 0x191bbf7401bdbdb0 0x9807fff0003fffc2 0x2601fffc000ffff0

def z788 : W := mkw 0x879cd96640000000 0x21e7365990000000 0x0118f17fc0000002 0x00463c5ff0000000

def z789 : W := mkw 0xc7ffffeefdb6c000 0x31fffffbbf6db000 0xa7ffffffdfc7c003 0xa9fffffff7f1f000

def z790 : W := mkw 0x87ffffeef0242400 0x21fffffbbc090900 0xdffffffff03f3f03 0xf7fffffffc0fcfc0

def z791 : W := mkw 0xa7b48dd43b4036c0 0x29ed23750ed00db0 0xeff80ff03fc03fc1 0xfbfe03fc0ff00ff0

def z792 : W := mkw 0x87ffffeef9000000 0x21fffffbbe400000 0x87ffffffd1c00003 0xa1fffffff4700000

def z793 : W := mkw 0x80210feec0000000 0x200843fbb0000000 0x00000f7700000000 0x000003ddc0000000

def z794 : W := mkw 0x87ffffeec0000000 0x21fffffbb0000000 0x05fff1ffc0000003 0x017ffc7ff0000000

def z795 : W := mkw 0x0008502240824000 0x0002140890209000 0x3118f17711c7c003 0xcc463c5dc471f000

def z796 : W := mkw 0x0000002240000000 0x0000000890000000 0xb80031ffc000c0ff 0xee000c7ff000303f

def z797 : W := mkw 0xc7ffffeec4b6c000 0x31fffffbb12db000 0xb7ffffffd1ffc003 0xedfffffff47ff000

def z798 : W := mkw 0x87ffffeef2003480 0x21fffffbbc800d20 0xeffffffffe003fc3 0xfbffffffff800ff0

def z799 : W := mkw 0x002854a342835194 0x000a1528d0a0d465 0xfee0fe8fee07f8ff 0xffb83fa3fb81fe3f

def z800 : W := mkw 0xc7ffffeec9824000 0x31fffffbb2609000 0x87ffffffc1c00003 0xa1fffffff0700000

def z801 : W := mkw 0x03058b0d00090930 0x00c162c34002424c 0xdb07cf0f303f3f32 0xf6c1f3c3cc0fcfcc

def z802 : W := mkw 0x879ddb6ec0000000 0x21e776dbb0000000 0x0118c17fc0000000 0x0046305ff0000000

def z803 : W := mkw 0xa3b10feefb003480 0x28ec43fbbec00d20 0xc6e00fffee003800 0x31b803fffb800e00

def z804 : W := mkw 0x30000011326d3ff2 0x0c0000044c9b4ffc 0x58000000303f3ff0 0x560000000c0fcffc

def z805 : W := mkw 0x1000001130e76756 0x040000044c39d9d5 0x0000000011c70700 0x000000000471c1c0

def z806 : W := mkw 0x1b66ad85b635b59b 0x06d9ab616d8d6d66 0x25e0f187de07c7cd 0x09783c61f781f1f3

def z807 : W := mkw 0x0398596240000000 0x00e6165890000000 0x8118f1ffc0000003 0xa0463c7ff0000000

def z808 : W := mkw 0x13058b0d302d2d32 0x04c162c34c0b4b4c 0x5307cf07303f3f02 0xd4c1f3c1cc0fcfc0

def z809 : W := mkw 0x4ffff6aaffbed8a9 0x13fffdaabfefb62a 0xfffffffffffff8ff 0xfffffffffffffe3f

def z810 : W := mkw 0x80210feec2001080 0x200843fbb0800420 0x88000fffc00038c0 0x220003fff0000e30

def z811 : W := mkw 0x0800001106599bfd 0x02000004419666ff 0x780000002e38fffc 0x5e0000000b8e3fff

def z812 : W := mkw 0x48632699bfffdbfd 0x1218c9a66ffff6ff 0xfee73e88ffffffff 0xffb9cfa23fffffff

def z813 : W := mkw 0x87ffffeec0000000 0x21fffffbb0000000 0x07ffff7700000003 0x81ffffddc0000000

def z814 : W := mkw 0x8fffffeec6109089 0x23fffffbb1842422 0xbfffffffce00c0ff 0xeffffffff380303f

def z815 : W := mkw 0x2bd32b58bd58ae69 0x0af4cad62f562b9a 0x111f3178d1f8c73e 0x0447cc5e347e31cf

def z816 : W := mkw 0x87ffffeec0000000 0x21fffffbb0000000 0xa7ffffffd1c00003 0xe9fffffff4700000

def z817 : W := mkw 0x47def0003db6c000 0x11f7bc000f6db000 0x76e7f0003fffc002 0x5db9fc000ffff000

def z818 : W := mkw 0x1000001100492f76 0x0400000440124bdd 0x0800000000003ffc 0x0200000000000fff

def z819 : W := mkw 0x846fffeec0000000 0x211bfffbb0000000 0x86e7ffffc0000003 0xa1b9fffff0000000

def z820 : W := mkw 0x846b7feec0000000 0x211adffbb0000000 0x80003fffc0000000 0x20000ffff0000000

def z821 : W := mkw 0x879ddb6e40000000 0x21e776db90000000 0x831fffffc0000003 0xa0c7fffff0000000

def z822 : W := mkw 0x84fa74e2c0000000 0x213e9d38b0000000 0x04f8f0ffc0000003 0x013e3c3ff0000000

def z823 : W := mkw 0xc79ddb6e79a64000 0x31e776db9e699000 0xd31fcf7f31ff0002 0xf4c7f3dfcc7fc000

def z824 : W := mkw 0x3000001102493ff2 0x0c00000440924ffc 0x0800000000003ff0 0x0200000000000ffc

def z825 : W := mkw 0x13058b0d302d2d32 0x04c162c34c0b4b4c 0xfb07ff0f303fff33 0xfec1ffc3cc0fffcc

def z826 : W := mkw 0x80295feec0000000 0x200a57fbb0000000 0x8118cfffc0000000 0x204633fff0000000

def z827 : W := mkw 0x87ffffeec2001080 0x21fffffbb0800420 0x8fffffffc00038c3 0xa3fffffff0000e30

def z828 : W := mkw 0xc0210feefdb6c000 0x300843fbbf6db000 0xf0000fffffffc000 0x7c0003fffffff000

def z829 : W := mkw 0xe7ffffeeffb6f480 0x39fffffbbfedbd20 0xf7fffffffffff803 0xfdfffffffffffe00

def z830 : W := mkw 0x8fffffeec61898a9 0x23fffffbb186262a 0x47ffcf772e383800 0x11fff3ddcb8e0e00

def z831 : W := mkw 0x13058b0d302d2d32 0x04c162c34c0b4b4c 0xfb07cf0f303ffffe 0xfec1f3c3cc0fffff

def z832 : W := mkw 0x030ddb2e40000000 0x00c376cb90000000 0x831fcf7f00000002 0xa0c7f3dfc0000000

def z833 : W := mkw 0x879cd96640000000 0x21e7365990000000 0x0118f1f7c0000001 0x00463c7df0000000

def z834 : W := mkw 0xc7ffffeefdb6c000 0x31fffffbbf6db000 0xc7ffffffffff0003 0xb1ffffffffffc000

def z835 : W := mkw 0x87ffffeec492c000 0x21fffffbb124b000 0xf7ffffffffffc003 0xfdfffffffffff000

def z836 : W := mkw 0x03b00dd0024012c0 0x00ec0374009004b0 0xeff80ff03fc03fc1 0xfbfe03fc0ff00ff0

def z837 : W := mkw 0x87ffffeec0000000 0x21fffffbb0000000 0xa7ffffffc000c0cf 0xa9fffffff0003033

def z838 : W := mkw 0x80632feec0000000 0x2018cbfbb0000000 0x80073fffc0000002 0x2001cffff0000000

def z839 : W := mkw 0x44da70000d92c000 0x11369c000364b000 0x77fff0003fffc003 0xddfffc000ffff000

def z840 : W := mkw 0x30210fff42493ff6 0x0c0843ffd0924ffd 0x88000fffc0003ffc 0x220003fff0000fff

def z841 : W := mkw 0x88210feec61898a9 0x220843fbb186262a 0xf8000fffee38f8fc 0x7e0003fffb8e3e3f

def z842 : W := mkw 0x07fff6aac0000000 0x01fffdaab0000000 0x87ffffffc0000003 0xa1fffffff0000000

def z843 : W := mkw 0xc7def9667db6c000 0x31f7be599f6db000 0xf7fff1ffffffc003 0xfdfffc7ffffff000

def z844 : W := mkw 0x842ddfeec0000000 0x210b77fbb0000000 0x8000cfffc0000000 0x200033fff0000000

def z845 : W := mkw 0x0390000039000000 0x00e400000e400000 0xe7f801f03fc00001 0xf9fe007c0ff00000

def z846 : W := mkw 0x004b722ac0000000 0x0012dc8ab0000000 0x811ff1ffc0000003 0xa047fc7ff0000000

def z847 : W := mkw 0xc7def022fdb6c000 0x31f7bc08bf6db000 0x77fff000ffffc003 0xddfffc003ffff000

def z848 : W := mkw 0x44da70224d92c000 0x11369c089364b000 0x24f830f0cfc0c001 0x093e0c3c33f03000

def z849 : W := mkw 0x13058b0d302d2d32 0x04c162c34c0b4b4c 0x9907cf0f103f3f32 0x2641f3c3c40fcfcc

def z850 : W := mkw 0x23b00dd00b4036c0 0x08ec037402d00db0 0xaff80ff00fc03fc1 0xabfe03fc03f00ff0

def z851 : W := mkw 0x879cd96640000000 0x21e7365990000000 0x8118c17f00000002 0xa046305fc0000000

def z852 : W := mkw 0xa7ffffeefb003480 0x29fffffbbec00d20 0xe7ffffffffc03803 0xf9fffffffff00e00

def z853 : W := mkw 0x0008502240000000 0x0002140890000000 0x8000f1ffc0000002 0x20003c7ff0000000

def z854 : W := mkw 0x80632feec0000000 0x2018cbfbb0000000 0x84e03fffc0000001 0x21380ffff0000000

def z855 : W := mkw 0x80258feec0000000 0x200963fbb0000000 0x8007cfffc0000002 0x2001f3fff0000000

def z856 : W := mkw 0x8fffffeec4188829 0x23fffffbb106220a 0xdfffffffe038f83f 0xf7fffffff80e3e0f

def z857 : W := mkw 0x0b6fffaec61898a9 0x02dbffebb186262a 0xffffffffee38f8ff 0xfffffffffb8e3e3f

def z858 : W := mkw 0x83210feec0000000 0x20c843fbb0000000 0x83000fffc0000000 0xa0c003fff0000000

def z859 : W := mkw 0x13058b0d392d2d32 0x04c162c34e4b4b4c 0xfb07cf0f3fff3f32 0xfec1f3c3cfffcfcc

def z860 : W := mkw 0x844ff22ec0000000 0x2113fc8bb0000000 0x011ff17fc0000002 0x0047fc5ff0000000

def z861 : W := mkw 0x039cd00039a64000 0x00e734000e699000 0x77fff0003fffc003 0xddfffc000ffff000

def z862 : W := mkw 0x079cd02240000000 0x01e7340890000000 0x8118f1ffc0000003 0xa0463c7ff0000000

def z863 : W := mkw 0x30b586dd0b6d1bf2 0x0c2d61b742db46fc 0x34ffc0ff0fff00f3 0x0d3ff03fc3ffc03c

def z864 : W := mkw 0x036fffaec0000000 0x00dbffebb0000000 0x87ffffffc0000003 0xa1fffffff0000000

def z865 : W := mkw 0x84fa74e2c0000000 0x213e9d38b0000000 0x05f8f1f7c0000001 0x017e3c7df0000000

def z866 : W := mkw 0x479cd00039a64000 0x11e734000e699000 0x77ffc0003fff0003 0xddfff0000fffc000

def z867 : W := mkw 0x38632699bf7dbffb 0x0e18c9a66fdf6ffe 0xfee73e88ffffffff 0xffb9cfa23fffffff

def z868 : W := mkw 0x8fffffeec61898a9 0x23fffffbb186262a 0xafffffffce00f8ff 0xabfffffff3803e3f

def z869 : W := mkw 0x23b00dd03b4036c0 0x08ec03740ed00db0 0xeff83ff8ffc03fc3 0xfbfe0ffe3ff00ff0

def z870 : W := mkw 0x87dffb6ec0000000 0x21f7fedbb0000000 0x831fff7fc0000002 0xa0c7ffdff0000000

def z871 : W := mkw 0x4fbdd688bbae58a9 0x13ef75a22eeb962a 0x8918ce88d1c738fc 0x224633a23471ce3f

def z872 : W := mkw 0x47def0227db6c000 0x11f7bc089f6db000 0xfffff1ffffffc0ff 0xfffffc7ffffff03f

def z873 : W := mkw 0x000dd22e40000000 0x0003748b90000000 0x811ff1ffc0000003 0xa047fc7ff0000000

def z874 : W := mkw 0x8498506240000000 0x2126141890000000 0x8118f1ffc0000003 0xa0463c7ff0000000

def z875 : W := mkw 0x0008502240824000 0x0002140890209000 0x8118f1ffd1c70003 0xa0463c7ff471c000

def z876 : W := mkw 0xc7fff6eefdb6c000 0x31fffdbbbf6db000 0x77fff0ffffffc003 0xddfffc3ffffff000

def z877 : W := mkw 0x03da70003d92c000 0x00f69c000f64b000 0x77fff0003fffc003 0xddfffc000ffff000

def z878 : W := mkw 0x0000001100410354 0x00000004401040d5 0x380000000000c7fc 0x4e000000000031ff

def z879 : W := mkw 0x80010b6ec0000000 0x200042dbb0000000 0x0000017fc0000000 0x0000005ff0000000

def z880 : W := mkw 0x87fefde640000000 0x21ffbf7990000000 0x87fffff700000003 0xa1fffffdc0000000

def z881 : W := mkw 0xc7def0627db6c000 0x31f7bc189f6db000 0x77fff0703fffc003 0xddfffc1c0ffff000

def z882 : W := mkw 0x006326aac0000000 0x0018c9aab0000000 0x86e73fffc0000003 0xa1b9cffff0000000

def z883 : W := mkw 0x88210feec0080829 0x220843fbb002020a 0x80000fffc000003c 0x200003fff000000f

def z884 : W := mkw 0xcfffffeec4bec829 0x33fffffbb12fb20a 0x97ffffffc03fc03f 0xa5fffffff00ff00f

def z885 : W := mkw 0x0043220804188820 0x0010c88201062208 0xfee73e88ee38f8ff 0xffb9cfa23b8e3e3f

def z886 : W := mkw 0x00200de240000000 0x0008037890000000 0x80000fffc0000000 0x200003fff0000000

def z887 : W := mkw 0x479cd02279a64000 0x11e734089e699000 0x0118c17711c70000 0x0046305dc471c000

def z888 : W := mkw 0xc7ffffeef9a64000 0x31fffffbbe699000 0xb7ffffffd1c7c003 0xedfffffff471f000

def z889 : W := mkw 0x07def00039240000 0x01f7bc000e490000 0x77fff0003fff0003 0xddfffc000fffc000

def z890 : W := mkw 0x47def0003db6c000 0x11f7bc000f6db000 0x47fff0003fff0003 0x91fffc000fffc000

def z891 : W := mkw 0x47def0003db6c000 0x11f7bc000f6db000 0x76fff0002fffc003 0x1dbffc000bfff000

def z892 : W := mkw 0x0042200004108000 0x0010880001042000 0xf6e73088ee38c003 0xfdb9cc223b8e3000

def z893 : W := mkw 0x030cd92640000000 0x00c3364990000000 0x8118f1ffc0000003 0xa0463c7ff0000000

def z894 : W := mkw 0x13058b0d302d2d32 0x04c162c34c0b4b4c 0xcb07cf0f303f3f30 0x32c1f3c3cc0fcfcc

def z895 : W := mkw 0xc7ffffeefdb6c000 0x31fffffbbf6db000 0x97ffffffd1ffc003 0xa5fffffff47ff000

def z896 : W := mkw 0x47dffb2e7db6c000 0x11f7fecb9f6db000 0xf7ffffffffffc003 0xfdfffffffffff000

def z897 : W := mkw 0x8f9cd966461898a9 0x23e736599186262a 0x7918c1772e38f8fc 0x5e46305dcb8e3e3f

def z898 : W := mkw 0x0000001100c34354 0x000000044030d0d5 0x3918000011c7c7fd 0xce4600000471f1ff

def z899 : W := mkw 0x0394894400000000 0x00e5225100000000 0x0118c17700000000 0x0046305dc0000000

def z900 : W := mkw 0x444ef0003db6c000 0x1113bc000f6db000 0x76e7f0003fffc003 0xddb9fc000ffff000

def z901 : W := mkw 0x03010b0930092d30 0x00c042c24c024b4c 0xdb07cf0f303f3f32 0xf6c1f3c3cc0fcfcc

def z902 : W := mkw 0x44def0000db6c000 0x1137bc00036db000 0x35fff0001fffc003 0xcd7ffc0007fff000

def z903 : W := mkw 0x47def0227db6c000 0x11f7bc089f6db000 0x77fff00fffffc003 0xddfffc03fffff000

def z904 : W := mkw 0x67fefdf27ff6f6c0 0x19ffbf7c9ffdbdb0 0xffffffffffffffc3 0xfffffffffffffff0

def z905 : W := mkw 0x87dffb6ec0000000 0x21f7fedbb0000000 0x07fff17fc0000003 0x81fffc5ff0000000

def z906 : W := mkw 0x8fffffeec0080829 0x23fffffbb002020a 0x87ffffffc000003f 0xa1fffffff000000f

def z907 : W := mkw 0x87bcdde640000000 0x21ef377990000000 0x8118cff700000000 0x204633fdc0000000

def z908 : W := mkw 0x47def0113df7c354 0x11f7bc044f7df0d5 0x77fff0003fffc703 0xddfffc000ffff1c0

def z909 : W := mkw 0x3000001139652752 0x0c0000044e5949d4 0x0000000011c70700 0x000000000471c1c0

def z910 : W := mkw 0x47def0003db6c000 0x11f7bc000f6db000 0xf7fff10f3fffc003 0xfdfffc43cffff000

def z911 : W := mkw 0x4fdef000bdb6c009 0x13f7bc002f6db002 0x77fff000ffffc00f 0xddfffc003ffff003

def z912 : W := mkw 0x47d6a0003db6c000 0x11f5a8000f6db000 0x46e700003fff0000 0x11b9c0000fffc000

def z913 : W := mkw 0x13058b0d302d2d32 0x04c162c34c0b4b4c 0xdb07ff8ff03f3f33 0xf6c1ffe3fc0fcfcc

def z914 : W := mkw 0x03fb7feac0000000 0x00fedffab0000000 0x87ffffffc0000003 0xa1fffffff0000000

def z915 : W := mkw 0x400850227db6c000 0x100214089f6db000 0xf118f1ffffffc003 0xfc463c7ffffff000

def z916 : W := mkw 0x0843221984dbcb7d 0x0210c8866136f2df 0x38073008d1ffc7fe 0x4e01cc02347ff1ff

def z917 : W := mkw 0x87def96644108000 0x21f7be5991042000 0x77fff1772e38c003 0xddfffc5dcb8e3000

def z918 : W := mkw 0xc4fb7feecd92c000 0x313edffbb364b000 0xa4f83fffcfc0c001 0x293e0ffff3f03000

def z919 : W := mkw 0xc7def0267db6c000 0x31f7bc099f6db000 0x77fff0073fffc003 0xddfffc01cffff000

def z920 : W := mkw 0x87ffffeec20818a0 0x21fffffbb0820628 0xffffffffee3838f3 0xfffffffffb8e0e3c

def z921 : W := mkw 0x13058b0d302d2d32 0x04c162c34c0b4b4c 0xdb07cf8ff03f3ffe 0xf6c1f3e3fc0fcfff

def z922 : W := mkw 0x67b48dd03b6436c0 0x19ed23740ed90db0 0xeff80ff03fc03fc1 0xfbfe03fc0ff00ff0

def z923 : W := mkw 0x23b48dd03b6436c0 0x08ed23740ed90db0 0xefff0ff03ff83fc1 0xfbffc3fc0ffe0ff0

def z924 : W := mkw 0x13058b0d302d2d32 0x04c162c34c0b4b4c 0xfb07cf8f303f3ff3 0xfec1f3e3cc0fcffc

def z925 : W := mkw 0x80295feec0000000 0x200a57fbb0000000 0x80183fffc0000001 0x20060ffff0000000

def z926 : W := mkw 0x47fefde27db6c000 0x11ffbf789f6db000 0xf7ffffffffffc003 0xfdfffffffffff000

def z927 : W := mkw 0x0042203344518354 0x0010880cd11460d5 0xfee731ffee38c7ff 0xffb9cc7ffb8e31ff

def z928 : W := mkw 0x47def0227db6c000 0x11f7bc089f6db000 0x77fff0f0ffffc003 0xddfffc3c3ffff000

def z929 : W := mkw 0x0008503340c34354 0x0002140cd030d0d5 0xa918f1ffd1c7c7fd 0x2a463c7ff471f1ff

def z930 : W := mkw 0x97ffffeef02c2c22 0x25fffffbbc0b0b08 0xcffffffff0383f03 0xf3fffffffc0e0fc0

def z931 : W := mkw 0x10010b0d00092d32 0x040042c340024b4c 0xdb07cf0f303f3f32 0xf6c1f3c3cc0fcfcc

def z932 : W := mkw 0x87ffffeef9824000 0x21fffffbbe609000 0xf7ffffffffc7c003 0xfdfffffffff1f000

def z933 : W := mkw 0xc7ffffeef9240000 0x31fffffbbe490000 0x87ffffffc0000003 0xa1fffffff0000000

def z934 : W := mkw 0x806b7feec0000000 0x201adffbb0000000 0x87ffffffc0000003 0xa1fffffff0000000

def z935 : W := mkw 0x03bddfee40000000 0x00ef77fb90000000 0x87ffffffc0000003 0xa1fffffff0000000

def z936 : W := mkw 0x0000001100c34354 0x000000044030d0d5 0xb8000088d1c7c7fc 0x6e0000223471f1ff

def z937 : W := mkw 0x47def0003db6e400 0x11f7bc000f6db900 0x7ffff0003fffff03 0xdffffc000fffffc0

def z938 : W := mkw 0x87bcdde640000000 0x21ef377990000000 0x05f8c1f700000001 0x017e307dc0000000

def z939 : W := mkw 0x23b00dd03b4036c0 0x08ec03740ed00db0 0xfff83ff03fc0ffc3 0xfffe0ffc0ff03ff0

def z940 : W := mkw 0x0000002240000000 0x0000000890000000 0x811801ffc0000001 0xa046007ff0000000

def z941 : W := mkw 0x8390096640000000 0x20e4025990000000 0x0118017700000000 0x0046005dc0000000

def z942 : W := mkw 0x13058b0d302d2d32 0x04c162c34c0b4b4c 0xc307cf0f303f3f02 0xb0c1f3c3cc0fcfc0

def z943 : W := mkw 0x97ffffeef0242402 0x25fffffbbc090900 0x87ffffffc0000003 0xa1fffffff0000000

def z944 : W := mkw 0x8fffffeef618bca9 0x23fffffbbd862f2a 0xfffffffffe38ffff 0xffffffffff8e3fff

def z945 : W := mkw 0x8c4ff22fc49bc93d 0x2313fc8bf126f24f 0x1007f00fc03fc03e 0x0401fc03f00ff00f

def z946 : W := mkw 0x47def9003db6e400 0x11f7be400f6db900 0x77fff1003fffc703 0xddfffc400ffff1c0

def z947 : W := mkw 0x8cfb7feec61898a9 0x233edffbb186262a 0xfeff3fffee38f8ff 0xffbfcffffb8e3e3f

def z948 : W := mkw 0x8fffffeec6109089 0x23fffffbb1842422 0xf7ffffffee38c0cf 0xfdfffffffb8e3033

def z949 : W := mkw 0x0008501100c34354 0x000214044030d0d5 0x3800f00011c7c7fe 0x4e003c000471f1ff

def z950 : W := mkw 0x13058b0d302d2d32 0x04c162c34c0b4b4c 0xfb1fcf0f31ff3f33 0xfec7f3c3cc7fcfcc

def z951 : W := mkw 0x4000001139e74354 0x100000044e79d0d5 0x0000000011c70700 0x000000000471c1c0

def z952 : W := mkw 0x0008502240000000 0x0002140890000000 0x0118f17700000003 0x80463c5dc0000000

def z953 : W := mkw 0x87ffffeec0000000 0x21fffffbb0000000 0x07fffff7c0000001 0x01fffffdf0000000

def z954 : W := mkw 0x10010209302d2d32 0x040040824c0b4b4c 0xdb07cf0f303f3f32 0xf6c1f3c3cc0fcfcc

def z955 : W := mkw 0x8794896640000000 0x21e5225990000000 0x0000017700000000 0x0000005dc0000000

def z956 : W := mkw 0x13058b0d302d2d32 0x04c162c34c0b4b4c 0xdb07ff0ff03fff3e 0xf6c1ffc3fc0fffcf

def z957 : W := mkw 0x13058b0d302d2d32 0x04c162c34c0b4b4c 0xdb1fcfff303f3f33 0xf6c7f3ffcc0fcfcc

def z958 : W := mkw 0x0062248006109080 0x0018892001842420 0xfee73e88ee38f8ff 0xffb9cfa23b8e3e3f

def z959 : W := mkw 0x8ffefde6c6109089 0x23ffbf79b1842422 0x25f8f1f7ce00c0cd 0x097e3c7df3803033

def z960 : W := mkw 0x0008501100c34354 0x000214044030d0d5 0x0118c00011c70700 0x004630000471c1c0

def z961 : W := mkw 0x87f7afcc80000000 0x21fdebf320000000 0x87ffcfff00000003 0xa1fff3ffc0000000

def z962 : W := mkw 0x0000001100410354 0x00000004401040d5 0x88000088c00007fc 0x22000022300001ff

def z963 : W := mkw 0x0304800030240000 0x00c120000c090000 0xd307c10f303f0002 0xf4c1f043cc0fc000

def z964 : W := mkw 0x00285de240000000 0x000a177890000000 0x8118ffffc0000003 0xa0463ffff0000000

def z965 : W := mkw 0x83258feef0240000 0x20c963fbbc090000 0xd307cffff03f0002 0xf4c1f3fffc0fc000

def z966 : W := mkw 0x23b00dd03b4036c0 0x08ec03740ed00db0 0xcff80f703fc03f00 0xf3fe03dc0ff00fc0

def z967 : W := mkw 0x8467afeec0000000 0x2119ebfbb0000000 0x80070fffc0000000 0x2001c3fff0000000

def z968 : W := mkw 0x8fffffeec20818a9 0x23fffffbb082062a 0xbfffffffc000f8ff 0xeffffffff0003e3f

def z969 : W := mkw 0x87ffffeec0000000 0x21fffffbb0000000 0x87ffcf7f00000002 0xa1fff3dfc0000000

def z970 : W := mkw 0x444ef02244b6c000 0x1113bc08912db000 0x911ff1ffc03fc003 0xa447fc7ff00ff000

def z971 : W := mkw 0x1000001130ef6f76 0x040000044c3bdbdd 0x5800000031ff3f30 0x560000000c7fcfcc

def z972 : W := mkw 0xc7ffffeec4348000 0x31fffffbb10d2000 0x87ffffffc0380003 0xa1fffffff00e0000

def z973 : W := mkw 0x0008502240000000 0x0002140890000000 0x8118c1f700000001 0xa046307dc0000000

def z974 : W := mkw 0x03058b0c30242400 0x00c162c30c090900 0xdb07cf0f303f3f02 0xf6c1f3c3cc0fcfc0

def z975 : W := mkw 0x086a74a2c6109089 0x021a9d28b1842422 0xa5f8f1ffce00c0cf 0xa97e3c7ff3803033

def z976 : W := mkw 0x0000001130c36754 0x000000044c30d9d5 0x7800000031c7fffc 0x5e0000000c71ffff

def z977 : W := mkw 0x87ffffeef0002400 0x21fffffbbc000900 0xc7ffffffe0003803 0xb1fffffff8000e00

def z978 : W := mkw 0x87ffffeef4348000 0x21fffffbbd0d2000 0xf7fffffffe3fc003 0xfdffffffff8ff000

def z979 : W := mkw 0x8fffffeec61898a9 0x23fffffbb186262a 0x9fffffffc038f8ff 0xa7fffffff00e3e3f

def z980 : W := mkw 0x23b00dd03b4036c0 0x08ec03740ed00db0 0x67f80f703fc03f01 0xd9fe03dc0ff00fc0

def z981 : W := mkw 0x87ffffeef9000000 0x21fffffbbe400000 0xc7ffffffee000003 0xb1fffffffb800000

def z982 : W := mkw 0x20b004d00b4012c0 0x082c013402d004b0 0xeff80ff03fc03fc1 0xfbfe03fc0ff00ff0

def z983 : W := mkw 0x87fefde6c0000000 0x21ffbf79b0000000 0x05f8c17700000000 0x017e305dc0000000

def z984 : W := mkw 0x87ffffeec0000000 0x21fffffbb0000000 0x9fffffffc0000033 0xe7fffffff000000c

def z985 : W := mkw 0xc7ffffeec4b6c000 0x31fffffbb12db000 0xf7ffffffee3fc003 0xfdfffffffb8ff000

def z986 : W := mkw 0x80200de640000000 0x2008037990000000 0x80000ff700000000 0x200003fdc0000000

def z987 : W := mkw 0x84fb76eac0000000 0x213eddbab0000000 0x87ffffffc0000003 0xa1fffffff0000000

def z988 : W := mkw 0x87ffffeec0824000 0x21fffffbb0209000 0xa7ffffffc1c0c003 0xa9fffffff0703000

def z989 : W := mkw 0x88632feec4188829 0x2218cbfbb106220a 0x90073fffc038c03e 0x2401cffff00e300f

def z990 : W := mkw 0x879cd96640000000 0x21e7365990000000 0x8118c1ffc0000000 0x2046307ff0000000

def z991 : W := mkw 0x23248dd0326436c0 0x08c923740c990db0 0xdb07cff0303f3fc2 0xf6c1f3fc0c0fcff0

def z992 : W := mkw 0x20200490024036c0 0x0808012400900db0 0x88000e8000003fc0 0x220003a000000ff0

def z993 : W := mkw 0x87ffffeec0000000 0x21fffffbb0000000 0x86e7ffffc0000002 0x21b9fffff0000000

def z994 : W := mkw 0x0800001102491bfd 0x02000004409246ff 0x0800000000003ffc 0x0200000000000fff

def z995 : W := mkw 0x13958b4d302d2d32 0x04e562d34c0b4b4c 0xdb1fcf7f303f3f32 0xf6c7f3dfcc0fcfcc

def z996 : W := mkw 0x8fffffeec61898a9 0x23fffffbb186262a 0xe7ffffffee38f8cf 0xb9fffffffb8e3e33

def z997 : W := mkw 0xd7ffffeefdbeec22 0x35fffffbbf6fbb08 0xf7fffffffffff803 0xfdfffffffffffe00

def z998 : W := mkw 0xb0210fffc2493ff2 0x2c0843fff0924ffc 0x88000fffc0003ff0 0x220003fff0000ffc

def z999 : W := mkw 0x57958b0d392d2d32 0x15e562c34e4b4b4c 0xdb07cf0f303f3f32 0xf6c1f3c3cc0fcfcc

def z1000 : W := mkw 0x87ffffeec0000000 0x21fffffbb0000000 0xe7ffffffee000003 0xf9fffffffb800000

def z1001 : W := mkw 0x840cd02640000000 0x2103340990000000 0x0118c17700000000 0x0046305dc0000000

def z1002 : W := mkw 0xc7fefde6fdb6c000 0x31ffbf79bf6db000 0x77fff1f7ffffc003 0xddfffc7dfffff000

def z1003 : W := mkw 0xe7ffffeeff34b480 0x39fffffbbfcd2d20 0xc7ffffffee383803 0xb1fffffffb8e0e00

def z1004 : W := mkw 0x200000113bc377d4 0x080000044ef0ddf5 0x680000003fc73fc0 0x5a0000000ff1cff0

def z1005 : W := mkw 0x8fffffeec61898a9 0x23fffffbb186262a 0xdfffffffee383833 0xf7fffffffb8e0e0c

def z1006 : W := mkw 0x879cd96640000000 0x21e7365990000000 0x8318cf7700000000 0xa0c633ddc0000000

def z1007 : W := mkw 0x87ffffeec4108000 0x21fffffbb1042000 0xc7ffffffee380003 0xb1fffffffb8e0000

def z1008 : W := mkw 0x43d220003db6c000 0x10f488000f6db000 0x77ff30003fffc003 0xddffcc000ffff000

def z1009 : W := mkw 0x87ffffeec0000000 0x21fffffbb0000000 0x87ffcff700000001 0xa1fff3fdc0000000

def z1010 : W := mkw 0x200000113b4137d0 0x080000044ed04df4 0x780000003fc73ff0 0x5e0000000ff1cffc

def z1011 : W := mkw 0x579cd93779e76756 0x15e7364dde79d9d5 0x0118c17711c70700 0x0046305dc471c1c0

def z1012 : W := mkw 0x879cd96640824000 0x21e7365990209000 0x0118c17711c70000 0x0046305dc471c000

def z1013 : W := mkw 0xc7dff22efdb6c000 0x31f7fc8bbf6db000 0xf7fff1ffffffc003 0xfdfffc7ffffff000

def z1014 : W := mkw 0x030cd02240000000 0x00c3340890000000 0x831ff1ffc0000003 0xa0c7fc7ff0000000

def z1015 : W := mkw 0x77def0113ffffff2 0x1df7bc044ffffffc 0x7ffff0003ffffff3 0xdffffc000ffffffc

def z1016 : W := mkw 0x1000001100cb6f76 0x040000044032dbdd 0x3800000011c7fffc 0x4e0000000471ffff

def z1017 : W := mkw 0x4000001104f7c354 0x10000004413df0d5 0x3800000011ffc7fc 0x4e000000047ff1ff

def z1018 : W := mkw 0x87ffffeec0000000 0x21fffffbb0000000 0x07ffff7fc0000002 0x01ffffdff0000000

def z1019 : W := mkw 0x03200d90324036c0 0x00c803640c900db0 0xeff80ff03fc03fc1 0xfbfe03fc0ff00ff0

def z1020 : W := mkw 0x600000113ff7f7d4 0x180000044ffdfdf5 0x780000003ffffffc 0x5e0000000fffffff

def z1021 : W := mkw 0x879cd96640000000 0x21e7365990000000 0x031fc17700000002 0x80c7f05dc0000000

def z1022 : W := mkw 0x03b48dc400000000 0x00ed237100000000 0x87f8cff700000001 0xa1fe33fdc0000000

def z1023 : W := mkw 0x23b00dd03b4036c0 0x08ec03740ed00db0 0xfff80ff83fc03ff3 0xfffe03fe0ff00ffc

def z1024 : W := mkw 0x300000113bef7ff6 0x0c0000044efbdffd 0x780000003ffffffc 0x5e0000000fffffff

def z1025 : W := mkw 0x87ffffeec0080820 0x21fffffbb0020208 0x8fffffffc0003833 0xa3fffffff0000e0c

def z1026 : W := mkw 0x13058b0d302d2d32 0x04c162c34c0b4b4c 0xffe7cf0f3e3f3f33 0xfff9f3c3cf8fcfcc

def z1027 : W := mkw 0xc7bddfeef9a64000 0x31ef77fbbe699000 0x8118cfffd1c70000 0x204633fff471c000

def z1028 : W := mkw 0x87ffffeec0824000 0x21fffffbb0209000 0xbfffffffd1c7c0ff 0xeffffffff471f03f

def z1029 : W := mkw 0x88210fffc2491bfd 0x220843fff09246ff 0x88000fffc0003ffc 0x220003fff0000fff

def z1030 : W := mkw 0x84fef4e6c0000000 0x213fbd39b0000000 0x04f8f0f7c0000001 0x013e3c3df0000000

def z1031 : W := mkw 0x97958b4d302d2d32 0x25e562d34c0b4b4c 0xdb07cf0f303f3f32 0xf6c1f3c3cc0fcfcc

def z1032 : W := mkw 0x84fff6eec0000000 0x213ffdbbb0000000 0x85fff1ffc0000003 0xa17ffc7ff0000000

def z1033 : W := mkw 0xc7ffffeecd92c000 0x31fffffbb364b000 0xf7ffffffeff8c003 0xfdfffffffbfe3000

def z1034 : W := mkw 0x879cd96640000000 0x21e7365990000000 0x07f8c17700000001 0x81fe305dc0000000

def z1035 : W := mkw 0x1005820d002d0932 0x04016083400b424c 0xdb07cf0f303f3f32 0xf6c1f3c3cc0fcfcc

def z1036 : W := mkw 0xcfffffeeffbed8a9 0x33fffffbbfefb62a 0xf7fffffffffff803 0xfdfffffffffffe00

def z1037 : W := mkw 0x23b00dd03b4036c0 0x08ec03740ed00db0 0xeef80ff02fc03fc1 0x3bbe03fc0bf00ff0

def z1038 : W := mkw 0xc7fef4e2fdb6c000 0x31ffbd38bf6db000 0xf7fff1ffffffc003 0xfdfffc7ffffff000

def z1039 : W := mkw 0x339cd97779e76756 0x0ce7365dde79d9d5 0x0118c17711c70700 0x0046305dc471c1c0

def z1040 : W := mkw 0x87ffffeec0000000 0x21fffffbb0000000 0x8fffffffd0000703 0xe3fffffff40001c0

def z1041 : W := mkw 0x67def0113ff7f7d4 0x19f7bc044ffdfdf5 0x7ffff0003fffffff 0xdffffc000fffffff

def z1042 : W := mkw 0x0042201104d3c354 0x001088044134f0d5 0x7ee730003fffc7ff 0xdfb9cc000ffff1ff

def z1043 : W := mkw 0x87bddfee40000000 0x21ef77fb90000000 0x87ffcfff00000003 0xa1fff3ffc0000000

def z1044 : W := mkw 0x80210feec2001080 0x200843fbb0800420 0xeee00fffee0038c1 0xfbb803fffb800e30

def z1045 : W := mkw 0x0008503340c34354 0x0002140cd030d0d5 0xfb1ff1fff1ffc7ff 0xfec7fc7ffc7ff1ff

def z1046 : W := mkw 0x20b004d03b4036c0 0x082c01340ed00db0 0xeef80ef03fc03fc1 0xfbbe03bc0ff00ff0

def z1047 : W := mkw 0x0821069982cb5bfd 0x020841a660b2d6ff 0xb8000e88d1c7fffc 0x6e0003a23471ffff

def z1048 : W := mkw 0xc7dffb6efdb6c000 0x31f7fedbbf6db000 0x111ff17fd1ffc002 0x0447fc5ff47ff000

def z1049 : W := mkw 0x47def0003db6c000 0x11f7bc000f6db000 0x77ffc0003fffc000 0x5dfff0000ffff000

def z1050 : W := mkw 0x23b48dd43b4036c0 0x08ed23750ed00db0 0xeff8cff73fc03fc1 0xfbfe33fdcff00ff0

def z1051 : W := mkw 0x13058b1d30ef6f76 0x04c162c74c3bdbdd 0x7a070e0031fffffc 0x5e81c3800c7fffff

def z1052 : W := mkw 0x47def0000db6c000 0x11f7bc00036db000 0x37fff0000fffc003 0x8dfffc0003fff000

def z1053 : W := mkw 0x47d6a0003d348000 0x11f5a8000f4d2000 0x77ffc0003fff0003 0xddfff0000fffc000

def z1054 : W := mkw 0x8fffffeec4108009 0x23fffffbb1042002 0x87ffffffc000c00f 0xa1fffffff0003003

def z1055 : W := mkw 0x87f7afeec0000000 0x21fdebfbb0000000 0x06e70f7700000000 0x01b9c3ddc0000000

def z1056 : W := mkw 0x97ffffeef02c2c22 0x25fffffbbc0b0b08 0xd7fffffff03f3803 0xf5fffffffc0fce00

def z1057 : W := mkw 0x8000096640000000 0x2000025990000000 0x800001ffc0000000 0x2000007ff0000000

def z1058 : W := mkw 0x84fb76eec0000000 0x213eddbbb0000000 0x04f830ffc0000001 0x013e0c3ff0000000

def z1059 : W := mkw 0x87ffffeec9000000 0x21fffffbb2400000 0xa7ffffffcfc00003 0xa9fffffff3f00000

def z1060 : W := mkw 0x47def9003db6e400 0x11f7be400f6db900 0x77fffe003ffff803 0xddffff800ffffe00

def z1061 : W := mkw 0x87ffffeec6109080 0x21fffffbb1842420 0xffffffffee38f8c3 0xfffffffffb8e3e30

def z1062 : W := mkw 0xa7bcdde67b003480 0x29ef37799ec00d20 0x47f8cf772e003800 0x11fe33ddcb800e00

def z1063 : W := mkw 0x23b00dd03b4036c0 0x08ec03740ed00db0 0x6ef80ef03fc03fc1 0x5bbe03bc0ff00ff0

def z1064 : W := mkw 0x0008502240000000 0x0002140890000000 0x8118c17f00000002 0xa046305fc0000000

def z1065 : W := mkw 0xc7ffffeefdb6c000 0x31fffffbbf6db000 0xd7ffffffee3fc003 0xb5fffffffb8ff000

def z1066 : W := mkw 0xc7f7afeefd348000 0x31fdebfbbf4d2000 0xc6e70fffee380000 0x31b9c3fffb8e0000

def z1067 : W := mkw 0x00210fcc00000000 0x000843f300000000 0x80000fff00000000 0x200003ffc0000000

def z1068 : W := mkw 0x23b48dd03b4036c0 0x08ed23740ed00db0 0xefffcff03fc03fc3 0xfbfff3fc0ff00ff0

def z1069 : W := mkw 0xa7ffffeefb003480 0x29fffffbbec00d20 0xcffffffffe003f03 0xf3ffffffff800fc0

def z1070 : W := mkw 0x03b00de240000000 0x00ec037890000000 0x87f80fffc0000001 0xa1fe03fff0000000

def z1071 : W := mkw 0xc79cd9667db6c000 0x31e736599f6db000 0x7118c1773fffc000 0x5c46305dcffff000

def z1072 : W := mkw 0x0008502240000000 0x0002140890000000 0x9118f1ffc000c03f 0xa4463c7ff000300f

def z1073 : W := mkw 0x0398596240000000 0x00e6165890000000 0x0118c17700000000 0x0046305dc0000000

def z1074 : W := mkw 0x280000113fdbfffd 0x0a0000044ff6ffff 0x780000003ffffffc 0x5e0000000fffffff

def z1075 : W := mkw 0x87def96640000000 0x21f7be5990000000 0x87fff1ffc0000003 0xa1fffc7ff0000000

def z1076 : W := mkw 0xcfffffeeff3c98a9 0x33fffffbbfcf262a 0xc7ffffffee383803 0xb1fffffffb8e0e00

def z1077 : W := mkw 0xc7def9777df7c354 0x31f7be5ddf7df0d5 0xfffff1ffffffc7ff 0xfffffc7ffffff1ff

def z1078 : W := mkw 0x439480003db6c000 0x10e520000f6db000 0x77ffc0003fffc003 0xddfff0000ffff000

def z1079 : W := mkw 0x876fffeec0000000 0x21dbfffbb0000000 0x8307ffffc0000002 0xa0c1fffff0000000

def z1080 : W := mkw 0xcfffffeeffb6d089 0x33fffffbbfedb422 0xf7ffffffffffc0cf 0xfdfffffffffff033

def z1081 : W := mkw 0x9fffffeef63cbcab 0x27fffffbbd8f2f2a 0xc7ffffffee383803 0xb1fffffffb8e0e00

def z1082 : W := mkw 0x0000002240000000 0x0000000890000000 0x8100c1ffc0000002 0xa040307ff0000000

def z1083 : W := mkw 0x47def9043db6c000 0x11f7be410f6db000 0x77fff1073fffc003 0xddfffc41cffff000

def z1084 : W := mkw 0x0304890130252510 0x00c122404c094944 0xdb07cf0f303f3f32 0xf6c1f3c3cc0fcfcc

def z1085 : W := mkw 0x0304801130e74354 0x00c120044c39d0d5 0x7b07c00031ffc7fe 0xdec1f0000c7ff1ff

def z1086 : W := mkw 0x10058b0d002d2d32 0x040162c3400b4b4c 0x9907cf0f103f3f32 0xe641f3c3c40fcfcc

def z1087 : W := mkw 0x08085022461898a9 0x020214089186262a 0xf918f1ffee38f8ff 0xfe463c7ffb8e3e3f

def z1088 : W := mkw 0xd44ff22fc4bfc932 0x3513fc8bf12ff24c 0x1007f00fc03fc032 0x0401fc03f00ff00c

def z1089 : W := mkw 0x87ffffeef0082c20 0x21fffffbbc020b08 0xdffffffff0383f33 0xf7fffffffc0e0fcc

def z1090 : W := mkw 0x0008502240000000 0x0002140890000000 0xb118f1ffc000c003 0xec463c7ff0003000

def z1091 : W := mkw 0x844ffb6ec0000000 0x2113fedbb0000000 0x0007f17fc0000002 0x0001fc5ff0000000

def z1092 : W := mkw 0x082106aac20818a9 0x020841aab082062a 0x88000fffc00038fc 0x220003fff0000e3f

def z1093 : W := mkw 0x87ffffeec0000000 0x21fffffbb0000000 0xd7ffffffe0380003 0xf5fffffff80e0000

def z1094 : W := mkw 0x03058209302d0930 0x00c160824c0b424c 0xdb07cf0f303f3f32 0xf6c1f3c3cc0fcfcc

def z1095 : W := mkw 0x979ddb6e702c2c22 0x25e776db9c0b0b08 0x431fcf7720383800 0x10c7f3ddc80e0e00

def z1096 : W := mkw 0x0008503340c34354 0x0002140cd030d0d5 0x3118f1ffd1c7c7ff 0x0c463c7ff471f1ff

def z1097 : W := mkw 0x23b00dd03b4036c0 0x08ec03740ed00db0 0xeff8cfff3fc03fc3 0xfbfe33ffcff00ff0

def z1098 : W := mkw 0x8367afeec0000000 0x20d9ebfbb0000000 0x87e7ffffc0000003 0xa1f9fffff0000000

def z1099 : W := mkw 0x13058b0d302d2d32 0x04c162c34c0b4b4c 0x5307cf0f303f3f32 0x14c1f3c3cc0fcfcc

def z1100 : W := mkw 0x28210ffbc2493ffd 0x0a0843fef0924fff 0x88000fffc0003ffc 0x220003fff0000fff

def z1101 : W := mkw 0x1005820d302d2d32 0x040160834c0b4b4c 0xda07ce0f303f3f32 0xf681f383cc0fcfcc

def z1102 : W := mkw 0x87ffffeec0240000 0x21fffffbb0090000 0x97ffffffc03f0003 0xa5fffffff00fc000

def z1103 : W := mkw 0x1001021930ef6f76 0x040040864c3bdbdd 0xfa073e88f1ffffff 0xfe81cfa23c7fffff

def z1104 : W := mkw 0x23b00dd03b4036c0 0x08ec03740ed00db0 0xadf80ff01fc03fc1 0x2b7e03fc07f00ff0

def z1105 : W := mkw 0x0390094039000000 0x00e402500e400000 0x67f801703fc00001 0xd9fe005c0ff00000

def z1106 : W := mkw 0x202004913bc377d4 0x080801244ef0ddf5 0xfee03e88ffc7ffff 0xffb80fa23ff1ffff

def z1107 : W := mkw 0x87ffffeec2001080 0x21fffffbb0800420 0xa7ffffffce0000c3 0xa9fffffff3800030

def z1108 : W := mkw 0x8ff7afeec61898a9 0x23fdebfbb186262a 0xfee73fffee38f8ff 0xffb9cffffb8e3e3f

def z1109 : W := mkw 0xc7ffffeefdb6c000 0x31fffffbbf6db000 0xffffffffffffc0ff 0xfffffffffffff03f

def z1110 : W := mkw 0x0000002240000000 0x0000000890000000 0x800031ffc0000003 0xa0000c7ff0000000

def z1111 : W := mkw 0x700000113ffffff2 0x1c0000044ffffffc 0x780000003ffffff0 0x5e0000000ffffffc

def z1112 : W := mkw 0x8bb10feec20818a9 0x22ec43fbb082062a 0xeff80fffee0038fd 0xfbfe03fffb800e3f

def z1113 : W := mkw 0x4fdef0113fffdbfd 0x13f7bc044ffff6ff 0x7ffff0003fffffff 0xdffffc000fffffff

def z1114 : W := mkw 0xa7ffffeef9002400 0x29fffffbbe400900 0x87ffffffc0000003 0xa1fffffff0000000

def z1115 : W := mkw 0x200000113b4137d4 0x080000044ed04df5 0x680000003fc03ffc 0x5a0000000ff00fff

def z1116 : W := mkw 0x03b58fcc020818a0 0x00ed63f300820628 0xffffcfff2e3838f3 0xfffff3ffcb8e0e3c

def z1117 : W := mkw 0x80210feec0000000 0x200843fbb0000000 0x8100cfffc0000002 0xa04033fff0000000

def z1118 : W := mkw 0x80210feec0080820 0x200843fbb0020208 0x88000fffc0003830 0x220003fff0000e0c

def z1119 : W := mkw 0x83258feec0000000 0x20c963fbb0000000 0x8100cfffc0000000 0x204033fff0000000

def z1120 : W := mkw 0xc7def96644b6c000 0x31f7be59912db000 0x111ff177003fc002 0x0447fc5dc00ff000

def z1121 : W := mkw 0x004a702244108000 0x00129c0891042000 0xf7fff1ffee38c003 0xfdfffc7ffb8e3000

def z1122 : W := mkw 0x0000001100c34354 0x000000044030d0d5 0x2800000001c0c7fc 0x0a000000007031ff

def z1123 : W := mkw 0x47def0003db6c000 0x11f7bc000f6db000 0x76ff30003fffc001 0x5dbfcc000ffff000

def z1124 : W := mkw 0x87bddfeec0000000 0x21ef77fbb0000000 0x8118ffffc0000003 0xa0463ffff0000000

def z1125 : W := mkw 0x8fffffeec4188829 0x23fffffbb106220a 0xf7ffffffee38c03f 0xfdfffffffb8e300f

def z1126 : W := mkw 0x23b00dd03b4036c0 0x08ec03740ed00db0 0xcff80ff03fc03fc0 0x33fe03fc0ff00ff0

def z1127 : W := mkw 0x874ffb2ec0000000 0x21d3fecbb0000000 0x831fffffc0000003 0xa0c7fffff0000000

def z1128 : W := mkw 0x84f32feec0000000 0x213ccbfbb0000000 0x84e00fffc0000000 0x213803fff0000000

def z1129 : W := mkw 0x079cd02240000000 0x01e7340890000000 0x0118c17700000000 0x0046305dc0000000

def z1130 : W := mkw 0xc7ffffeef9a64000 0x31fffffbbe699000 0xe7ffffffffc70003 0xf9fffffffff1c000

def z1131 : W := mkw 0x0000001100c34354 0x000000044030d0d5 0x3000000001c7c0fc 0x0c0000000071f03f

def z1132 : W := mkw 0x84fff6eec0000000 0x213ffdbbb0000000 0x86fffeffc0000003 0xa1bfffbff0000000

def z1133 : W := mkw 0x879cd96670240000 0x21e736599c090000 0x0118c17710070000 0x0046305dc401c000

def z1134 : W := mkw 0x23b00dd03b4036c0 0x08ec03740ed00db0 0x67f80ff03fc03fc1 0x19fe03fc0ff00ff0

def z1135 : W := mkw 0xc79cd96640a64000 0x31e7365990299000 0x0118c17700070000 0x0046305dc001c000

def z1136 : W := mkw 0x87ffffeec0080820 0x21fffffbb0020208 0xc7ffffffe0383803 0xb1fffffff80e0e00

def z1137 : W := mkw 0x87ffffeefd108000 0x21fffffbbf442000 0xf7fffffffff8c003 0xfdfffffffffe3000

def z1138 : W := mkw 0xb7ffffeefb2c3ca2 0x2dfffffbbecb0f28 0xc7ffffffee383803 0xb1fffffffb8e0e00

def z1139 : W := mkw 0x03b00dc039002400 0x00ec03700e400900 0xeff80ff03fc03f01 0xfbfe03fc0ff00fc0

def z1140 : W := mkw 0x87def96640000000 0x21f7be5990000000 0x011ff17700000002 0x0047fc5dc0000000

def z1141 : W := mkw 0xafffffeeff18bca9 0x2bfffffbbfc62f2a 0xc7ffffffee383803 0xb1fffffffb8e0e00

def z1142 : W := mkw 0x87bcdde640000000 0x21ef377990000000 0x07f8cf7700000000 0x01fe33ddc0000000

def z1143 : W := mkw 0xc4fa74e2cd92c000 0x313e9d38b364b000 0xb5f8f1ffdfc7c003 0xed7e3c7ff7f1f000

def z1144 : W := mkw 0x20b00dd00b4036c0 0x082c037402d00db0 0xeef80ff02fc03fc1 0xfbbe03fc0bf00ff0

def z1145 : W := mkw 0x0000001100c34354 0x000000044030d0d5 0x1000000011c7c73c 0x040000000471f1cf

def z1146 : W := mkw 0x084a701106dbdbfd 0x02129c0441b6f6ff 0x7ffff0003fffffff 0xdffffc000fffffff

def z1147 : W := mkw 0x030cd92640000000 0x00c3364990000000 0x0118c17700000000 0x0046305dc0000000

def z1148 : W := mkw 0xd7ffffeefd3cac22 0x35fffffbbf4f2b08 0xc7ffffffee383803 0xb1fffffffb8e0e00

def z1149 : W := mkw 0x87dffb6ec0000000 0x21f7fedbb0000000 0x011fc17700000000 0x0047f05dc0000000

def z1150 : W := mkw 0x0308592270002400 0x00c216489c000900 0xcb18fffff0003f03 0xf2c63ffffc000fc0

def z1151 : W := mkw 0xc7ffffeecdb6c000 0x31fffffbb36db000 0xb7ffffffcfffc003 0xadfffffff3fff000

def z1152 : W := mkw 0x87def96640000000 0x21f7be5990000000 0x05f8f17700000001 0x017e3c5dc0000000

def z1153 : W := mkw 0x28fa74f2cfd2d2cd 0x0a3e9d3cb3f4b4b3 0x24f830f0cfc0c0cd 0x093e0c3c33f03033

def z1154 : W := mkw 0xc7ffffeefd348000 0x31fffffbbf4d2000 0xf7ffffffee38c003 0xfdfffffffb8e3000

def z1155 : W := mkw 0x0390001139c34354 0x00e400044e70d0d5 0x7ff800003fc7c7fd 0xdffe00000ff1f1ff

def z1156 : W := mkw 0x8c6fffeec61898a9 0x231bfffbb186262a 0x9807ffffc038f8fe 0x2601fffff00e3e3f

def z1157 : W := mkw 0x47def0003db6c000 0x11f7bc000f6db000 0x67fff0003fffc001 0x19fffc000ffff000

def z1158 : W := mkw 0x13058b0d302d2d32 0x04c162c34c0b4b4c 0xda07cf0f203f3f32 0x3681f3c3c80fcfcc

def z1159 : W := mkw 0x8c6ff6aec61898a9 0x231bfdabb186262a 0xffffffffee38f8ff 0xfffffffffb8e3e3f

def z1160 : W := mkw 0x082956aac20818a9 0x020a55aab082062a 0x8918ffffc00038ff 0xa2463ffff0000e3f

def z1161 : W := mkw 0x0000001100c34354 0x000000044030d0d5 0x3900c00011c7c7fe 0xce4030000471f1ff

def z1162 : W := mkw 0x044ef02240000000 0x0113bc0890000000 0x811ff1ffc0000003 0xa047fc7ff0000000

def z1163 : W := mkw 0x80210feec0000000 0x200843fbb0000000 0x88000fffc00000fc 0x220003fff000003f

def z1164 : W := mkw 0x0000001100c34354 0x000000044030d0d5 0x3000000011c7c700 0x4c0000000471f1c0

def z1165 : W := mkw 0x87ffffeec0000000 0x21fffffbb0000000 0x97ffffffd0070003 0xe5fffffff401c000

def z1166 : W := mkw 0x0020049102c353d4 0x0008012440b0d4f5 0xfee00e803fc7fffd 0xffb803a00ff1ffff

def z1167 : W := mkw 0x879ddb6e40000000 0x21e776db90000000 0x8118cf7f00000000 0x204633dfc0000000

def z1168 : W := mkw 0x500000113dffef76 0x140000044f7ffbdd 0x780000003ffffffc 0x5e0000000fffffff

def z1169 : W := mkw 0x444ef01104f7c354 0x1113bc04413df0d5 0x3807f00011ffc7fe 0x4e01fc00047ff1ff

def z1170 : W := mkw 0x03b00dc000000000 0x00ec037000000000 0x87f8cfff00000003 0xa1fe33ffc0000000

def z1171 : W := mkw 0x13058b0d302d2d32 0x04c162c34c0b4b4c 0x5a07ce0f303f3f32 0x5681f383cc0fcfcc

def z1172 : W := mkw 0x8fffffeec69ad8a9 0x23fffffbb1a6b62a 0xfffffffffffff8ff 0xfffffffffffffe3f

def z1173 : W := mkw 0x0008502240824000 0x0002140890209000 0x0118c17711c70000 0x0046305dc471c000

def z1174 : W := mkw 0x0000002240000000 0x0000000890000000 0x880001ffc00000fc 0x2200007ff000003f

def z1175 : W := mkw 0x844a7022c0000000 0x21129c08b0000000 0x8118f1ffc0000003 0xa0463c7ff0000000

def z1176 : W := mkw 0x544ff22f44bfc936 0x1513fc8bd12ff24d 0x1007f00fc03fc03e 0x0401fc03f00ff00f

def z1177 : W := mkw 0x84fa7de6c0000000 0x213e9f79b0000000 0x04f831f7c0000001 0x013e0c7df0000000

def z1178 : W := mkw 0x679cd97379e76754 0x19e7365cde79d9d5 0x0118c17711c70700 0x0046305dc471c1c0

def z1179 : W := mkw 0x03b58fcc39240000 0x00ed63f30e490000 0xf7ffcfff3fff0003 0xfdfff3ffcfffc000

def z1180 : W := mkw 0x8009522ec0000000 0x2002548bb0000000 0x8118f1ffc0000003 0xa0463c7ff0000000

def z1181 : W := mkw 0x879ddb6e40000000 0x21e776db90000000 0x011fc17f00000002 0x0047f05fc0000000

def z1182 : W := mkw 0xc7ffffeefdb6c000 0x31fffffbbf6db000 0x77ffff773fffc003 0xddffffddcffff000

def z1183 : W := mkw 0x87ffffeec0000000 0x21fffffbb0000000 0x8fffffffc00000ff 0xa3fffffff000003f

def z1184 : W := mkw 0x0009522a40080820 0x0002548a90020208 0xdb1fffffe0383833 0xf6c7fffff80e0e0c

def z1185 : W := mkw 0xc7ffffeec492c000 0x31fffffbb124b000 0x87ffffffc000c003 0xa1fffffff0003000

def z1186 : W := mkw 0x57def0113dffef76 0x15f7bc044f7ffbdd 0x7ffff0003fffffff 0xdffffc000fffffff

def z1187 : W := mkw 0x84b95feec0000000 0x212e57fbb0000000 0x80180fffc0000000 0x200603fff0000000

def z1188 : W := mkw 0x08210688820818a9 0x020841a22082062a 0x08000e00000038fc 0x0200038000000e3f

def z1189 : W := mkw 0x879cd96679000000 0x21e736599e400000 0x0118c17711c00000 0x0046305dc4700000

def z1190 : W := mkw 0x0000001100c34354 0x000000044030d0d5 0x3800300011c7c7ff 0xce000c000471f1ff

def z1191 : W := mkw 0x03b85de240000000 0x00ee177890000000 0x87f8cff700000001 0xa1fe33fdc0000000

def z1192 : W := mkw 0x0000001100410350 0x00000004401040d4 0xb918f1ffd1c7c7ff 0xee463c7ff471f1ff

def z1193 : W := mkw 0x08632688861898a9 0x0218c9a22186262a 0xffe7fe88fe3ff8ff 0xfff9ffa23f8ffe3f

def z1194 : W := mkw 0x030cd02270240000 0x00c334089c090000 0xd31ff1fff03f0003 0xf4c7fc7ffc0fc000

def z1195 : W := mkw 0xc79cd96649824000 0x31e7365992609000 0x0118c17701c00000 0x0046305dc0700000

def z1196 : W := mkw 0xc7def9667d348000 0x31f7be599f4d2000 0x47ffc1772e380000 0x11fff05dcb8e0000

def z1197 : W := mkw 0xc7ffffeeffb6d080 0x31fffffbbfedb420 0xfffffffffffff8c3 0xfffffffffffffe30

def z1198 : W := mkw 0x23b48dd03b6436c0 0x08ed23740ed90db0 0xeff8cff03fc73fc1 0xfbfe33fc0ff1cff0

def z1199 : W := mkw 0x802854e2c0000000 0x200a1538b0000000 0x8118f1ffc0000003 0xa0463c7ff0000000

def z1200 : W := mkw 0x87ffffeec0000000 0x21fffffbb0000000 0x87ffcfffc0000000 0x21fff3fff0000000

def z1201 : W := mkw 0x8008596640000000 0x2002165990000000 0x0118c17700000000 0x0046305dc0000000

def z1202 : W := mkw 0x8fffffeec20818a9 0x23fffffbb082062a 0xefffffffee0038ff 0xfbfffffffb800e3f

def z1203 : W := mkw 0x47d6a0003db6c000 0x11f5a8000f6db000 0x77e7c0003fffc002 0xddf9f0000ffff000

def z1204 : W := mkw 0xc7def9664d92c000 0x31f7be599364b000 0x25f8f1770fc0c001 0x097e3c5dc3f03000

def z1205 : W := mkw 0x47ffffcc3db6c000 0x11fffff30f6db000 0xf7ffffff3fffc003 0xfdffffffcffff000

def z1206 : W := mkw 0x184ff22fc4bfc93f 0x0613fc8bf12ff24f 0x1007f00fc03fc03e 0x0401fc03f00ff00f

def z1207 : W := mkw 0x480000113fffdbfd 0x120000044ffff6ff 0x780000003ffffffc 0x5e0000000fffffff

def z1208 : W := mkw 0x84fa74e2c0000000 0x213e9d38b0000000 0x84f831ffc0000001 0x213e0c7ff0000000

def z1209 : W := mkw 0x0000001100410354 0x00000004401040d5 0x2800000011c007fc 0x4a000000047001ff

def z1210 : W := mkw 0x8bf32feec61898a9 0x22fccbfbb186262a 0xffff3fffee38f8ff 0xffffcffffb8e3e3f

def z1211 : W := mkw 0x07def01100c34354 0x01f7bc044030d0d5 0x3ffff00011c7c7ff 0xcffffc000471f1ff

def z1212 : W := mkw 0x23058b1c3b4036c0 0x08c162c70ed00db0 0xeb07cf0f3fc03fc2 0xfac1f3c3cff00ff0

def z1213 : W := mkw 0x1b058b0db02d2d3b 0x06c162c36c0b4b4e 0xdb07cf0ff03f3f3e 0xf6c1f3c3fc0fcfcf

def z1214 : W := mkw 0x20b00dd00b4036c0 0x082c037402d00db0 0xadf80ff01fc03fc1 0xeb7e03fc07f00ff0

def z1215 : W := mkw 0x87ffffeefb001080 0x21fffffbbec00420 0xefffffffffc038c3 0xfbfffffffff00e30

def z1216 : W := mkw 0x840cd96640000000 0x2103365990000000 0x0000c17700000000 0x0000305dc0000000

def z1217 : W := mkw 0xc7ffffeecd92c000 0x31fffffbb364b000 0xb7ffffffdfc7c003 0xedfffffff7f1f000

def z1218 : W := mkw 0x07fefde240000000 0x01ffbf7890000000 0x87ffffffc0000003 0xa1fffffff0000000

def z1219 : W := mkw 0x002106aac0000000 0x000841aab0000000 0x80000fffc0000000 0x200003fff0000000

def z1220 : W := mkw 0x13958b0d392d2d32 0x04e562c34e4b4b4c 0xdb1fcf0f31ff3f32 0xf6c7f3c3cc7fcfcc

def z1221 : W := mkw 0x00010b2e40000000 0x000042cb90000000 0x80000fffc0000000 0x200003fff0000000

def z1222 : W := mkw 0x97ffffeec02c0822 0x25fffffbb00b0208 0x87ffffffc0380003 0xa1fffffff00e0000

def z1223 : W := mkw 0x4346a0003db6c000 0x10d1a8000f6db000 0x77e7f0003fffc003 0xddf9fc000ffff000

def z1224 : W := mkw 0x87ffffeec2001080 0x21fffffbb0800420 0xc7ffffffee003803 0xb1fffffffb800e00

def z1225 : W := mkw 0x8fffffeec4188829 0x23fffffbb106220a 0x87ffffffc0380003 0xa1fffffff00e0000

def z1226 : W := mkw 0x20200dd0024036c0 0x0808037400900db0 0x08000e0000003fc0 0x0200038000000ff0

def z1227 : W := mkw 0xc7ffffeef9a64000 0x31fffffbbe699000 0xd7fffffff1ff0003 0xf5fffffffc7fc000

def z1228 : W := mkw 0x8cfa74f2c6d2d2cd 0x233e9d3cb1b4b4b3 0x24f830f0cfc0c0cd 0x093e0c3c33f03033

def z1229 : W := mkw 0x0000001100cb4b74 0x000000044032d2dd 0x7800000031fffffc 0x5e0000000c7fffff

def z1230 : W := mkw 0x339480113b6d3ff2 0x0ce520044edb4ffc 0x7fffc0003fff3ff3 0xdffff0000fffcffc

def z1231 : W := mkw 0x0000001100c34354 0x000000044030d0d5 0x180000000007c7fc 0x060000000001f1ff

def z1232 : W := mkw 0x086b769986dbdbfd 0x021adda661b6f6ff 0xfffffe88ffffffff 0xffffffa23fffffff

def z1233 : W := mkw 0x479cd01139e74354 0x11e734044e79d0d5 0x0118c00011c70700 0x004630000471c1c0

def z1234 : W := mkw 0x8fffffeec61898a9 0x23fffffbb186262a 0xb7ffffffce38c0ff 0xadfffffff38e303f

def z1235 : W := mkw 0x80010b6e40000000 0x200042db90000000 0x80000f7f00000000 0x200003dfc0000000

def z1236 : W := mkw 0x0008502240000000 0x0002140890000000 0xa118f1ffc000c0cf 0xa8463c7ff0003033

def z1237 : W := mkw 0x400000113df7c354 0x100000044f7df0d5 0x700000003fffc700 0x5c0000000ffff1c0

def z1238 : W := mkw 0x404a70003db6c000 0x10129c000f6db000 0x77fff0003fffc003 0xddfffc000ffff000

def z1239 : W := mkw 0x38210fdd82493ffb 0x0e0843f760924ffe 0x88000fffc0003ffc 0x220003fff0000fff

def z1240 : W := mkw 0x0008501100c34354 0x000214044030d0d5 0xb918f088d1c7c7ff 0xee463c223471f1ff

def z1241 : W := mkw 0x23b00dd03b4036c0 0x08ec03740ed00db0 0x6ff80f703fc03fc0 0x5bfe03dc0ff00ff0

def z1242 : W := mkw 0x87ffffeec4188820 0x21fffffbb1062208 0xffffffffee38f833 0xfffffffffb8e3e0c

def z1243 : W := mkw 0x239850113bc377d4 0x08e614044ef0ddf5 0x7ff8f0003fc7ffff 0xdffe3c000ff1ffff

def z1244 : W := mkw 0x47def0003db6c000 0x11f7bc000f6db000 0xfffff1003fffc703 0xfffffc400ffff1c0

def z1245 : W := mkw 0x47def0003db6c000 0x11f7bc000f6db000 0x35fff0001fffc003 0x0d7ffc0007fff000

def z1246 : W := mkw 0xe4fa74f2cfd2d2c0 0x393e9d3cb3f4b4b0 0x24f830f0cfc0c0c1 0x093e0c3c33f03030

def z1247 : W := mkw 0x03b10fcc00000000 0x00ec43f300000000 0x87f80fff00000001 0xa1fe03ffc0000000

def z1248 : W := mkw 0x03058b0c00000000 0x00c162c300000000 0x831fcfff00000003 0xa0c7f3ffc0000000

def z1249 : W := mkw 0x47def0003db6c000 0x11f7bc000f6db000 0xfffffe003ffff803 0xffffff800ffffe00

def z1250 : W := mkw 0x87dffb6e40000000 0x21f7fedb90000000 0x87ffff7f00000003 0xa1ffffdfc0000000

def z1251 : W := mkw 0xc7bcdde679a64000 0x31ef37799e699000 0xe7f8cff73fc70001 0xf9fe33fdcff1c000

def z1252 : W := mkw 0x23b00dd13bc377d4 0x08ec03744ef0ddf5 0x7ee00e003fc7fffc 0x5fb803800ff1ffff

def z1253 : W := mkw 0x0000001130e74354 0x000000044c39d0d5 0x7800000031ffc7fc 0x5e0000000c7ff1ff

def z1254 : W := mkw 0x13958b0d302d2d32 0x04e562c34c0b4b4c 0xdfffcf0f303f3f33 0xf7fff3c3cc0fcfcc

def z1255 : W := mkw 0xc7ffffeecd108000 0x31fffffbb3442000 0x87ffffffce000003 0xa1fffffff3800000

def z1256 : W := mkw 0xcfffffeefdbec829 0x33fffffbbf6fb20a 0xf7ffffffffffc03f 0xfdfffffffffff00f

def z1257 : W := mkw 0x0863269986dbdbfd 0x0218c9a661b6f6ff 0x7ee70e003ffffffc 0x5fb9c3800fffffff

def z1258 : W := mkw 0x47def9003db6c000 0x11f7be400f6db000 0xf7ffff003fffc003 0xfdffffc00ffff000

def z1259 : W := mkw 0x23b00dd03b4036c0 0x08ec03740ed00db0 0xffff0ff03ff83fc3 0xffffc3fc0ffe0ff0

def z1260 : W := mkw 0x47def0113df7c354 0x11f7bc044f7df0d5 0xfffff088ffffc7ff 0xfffffc223ffff1ff

def z1261 : W := mkw 0x87ffffeec0002400 0x21fffffbb0000900 0x8fffffffc0003f03 0xa3fffffff0000fc0

def z1262 : W := mkw 0x1304890530252512 0x04c122414c094944 0xdb07cf07303f3f02 0xf6c1f3c1cc0fcfc0

def z1263 : W := mkw 0x07def0000492c000 0x01f7bc000124b000 0x77fff0003fffc003 0xddfffc000ffff000

def z1264 : W := mkw 0x832ddfeec0000000 0x20cb77fbb0000000 0x831fffffc0000003 0xa0c7fffff0000000

def z1265 : W := mkw 0x4000001139e74354 0x100000044e79d0d5 0x3800000011c7c7fc 0x4e0000000471f1ff

def z1266 : W := mkw 0x802106eec0000000 0x200841bbb0000000 0x000000ffc0000000 0x0000003ff0000000

def z1267 : W := mkw 0x80632feec0000000 0x2018cbfbb0000000 0x86e70fffc0000000 0x21b9c3fff0000000

def z1268 : W := mkw 0x0ffff6aac61898a9 0x03fffdaab186262a 0xffffffffee38f8ff 0xfffffffffb8e3e3f

def z1269 : W := mkw 0x0008503340c34354 0x0002140cd030d0d5 0xfb18fffff1c7ffff 0xfec63ffffc71ffff

def z1270 : W := mkw 0x87ffffeef0002400 0x21fffffbbc000900 0x87ffffffd0000703 0xa1fffffff40001c0

def z1271 : W := mkw 0x84dff26ec0000000 0x2137fc9bb0000000 0x001ff07fc0000002 0x0007fc1ff0000000

def z1272 : W := mkw 0x0bf7afcc861898a9 0x02fdebf32186262a 0xffffffffee38f8ff 0xfffffffffb8e3e3f

def z1273 : W := mkw 0x23b00dd03b6436c0 0x08ec03740ed90db0 0xfff80ff03fff3fc1 0xfffe03fc0fffcff0

def z1274 : W := mkw 0x57def9043db6e402 0x15f7be410f6db900 0x77fff0003fffc003 0xddfffc000ffff000

def z1275 : W := mkw 0x87ffffeec0000000 0x21fffffbb0000000 0x86ff3fffc0000001 0x21bfcffff0000000

def z1276 : W := mkw 0x84fb7feec0000000 0x213edffbb0000000 0x86ff3fffc0000003 0xa1bfcffff0000000

def z1277 : W := mkw 0x33b58fdd3b6d3ff2 0x0ced63f74edb4ffc 0x7ee70e003fff3ff0 0x5fb9c3800fffcffc

def z1278 : W := mkw 0x47def0227d348000 0x11f7bc089f4d2000 0xc7fff1ffee380003 0xb1fffc7ffb8e0000

def z1279 : W := mkw 0x87fff6eec0000000 0x21fffdbbb0000000 0x07fff0ffc0000003 0x81fffc3ff0000000

def z1280 : W := mkw 0x300000113b6537d2 0x0c0000044ed94df4 0x680000003fc73fc0 0x5a0000000ff1cff0

def z1281 : W := mkw 0x8fffffeef63c98a9 0x23fffffbbd8f262a 0xfffffffffe3ff8ff 0xffffffffff8ffe3f

def z1282 : W := mkw 0xcfffffeec6bed8a9 0x33fffffbb1afb62a 0xffffffffee3ff8ff 0xfffffffffb8ffe3f

def z1283 : W := mkw 0x88632feec61898a9 0x2218cbfbb186262a 0xc6e70fffee383800 0x31b9c3fffb8e0e00

def z1284 : W := mkw 0x13958b0d392d2d32 0x04e562c34e4b4b4c 0xdfe7cf0f3e3f3f32 0xf7f9f3c3cf8fcfcc

def z1285 : W := mkw 0x0398502240000000 0x00e6140890000000 0x87f8f1ffc0000003 0xa1fe3c7ff0000000

def z1286 : W := mkw 0x0000001100410354 0x00000004401040d5 0x0000000000000700 0x00000000000001c0

def z1287 : W := mkw 0x0000001100410350 0x00000004401040d4 0x3800000011c707f0 0x4e0000000471c1fc

def z1288 : W := mkw 0x47def0003db6c000 0x11f7bc000f6db000 0xfffff0803fffc0c3 0xfffffc200ffff030

def z1289 : W := mkw 0x8fffffeec6109089 0x23fffffbb1842422 0x87ffffffce000003 0xa1fffffff3800000

def z1290 : W := mkw 0x80210feec0080820 0x200843fbb0020208 0xda070fffe0383832 0xf681c3fff80e0e0c

def z1291 : W := mkw 0x404220113df7c354 0x101088044f7df0d5 0xfee73088ffffc7ff 0xffb9cc223ffff1ff

def z1292 : W := mkw 0x0800001104dbcb7d 0x020000044136f2df 0x3800000011ffc7fc 0x4e000000047ff1ff

def z1293 : W := mkw 0x0000001100c34354 0x000000044030d0d5 0xb800000811c7c7fe 0xee0000020471f1ff

def z1294 : W := mkw 0x44def0000db6c000 0x1137bc00036db000 0x76fff0002fffc003 0xddbffc000bfff000

def z1295 : W := mkw 0x0008503340c34354 0x0002140cd030d0d5 0x38003000d1c7c7fc 0x4e000c003471f1ff

def z1296 : W := mkw 0x0000001100c34354 0x000000044030d0d5 0x2000000011c7c7cc 0x080000000471f1f3

def z1297 : W := mkw 0x0008502240000000 0x0002140890000000 0x0118f17fc0000002 0x00463c5ff0000000

def z1298 : W := mkw 0x87fa7de2c0000000 0x21fe9f78b0000000 0x87f8ffffc0000003 0xa1fe3ffff0000000

def z1299 : W := mkw 0x0000001100410354 0x00000004401040d5 0x18000000100707fc 0x460000000401c1ff

def z1300 : W := mkw 0x47def0003db6c000 0x11f7bc000f6db000 0x57fff0003fffc002 0x15fffc000ffff000

def z1301 : W := mkw 0xc79cd96679240000 0x31e736599e490000 0x0118c17700000000 0x0046305dc0000000

def z1302 : W := mkw 0x23b00dd03b4036c0 0x08ec03740ed00db0 0xeff83ff0ffc0ffcd 0xfbfe0ffc3ff03ff3

def z1303 : W := mkw 0x879ddb6e40000000 0x21e776db90000000 0x031fcf7700000000 0x00c7f3ddc0000000

def z1304 : W := mkw 0x979cd96670242402 0x25e736599c090900 0x0118c17700000000 0x0046305dc0000000

def z1305 : W := mkw 0x83b95feec0000000 0x20ee57fbb0000000 0x87f8ffffc0000003 0xa1fe3ffff0000000

def z1306 : W := mkw 0x87b58feec0000000 0x21ed63fbb0000000 0x80000fffc0000000 0x200003fff0000000

def z1307 : W := mkw 0x0390091039402640 0x00e402440e500990 0xeff80ff03fc03fc1 0xfbfe03fc0ff00ff0

def z1308 : W := mkw 0x2bb00dd0bb4036c9 0x0aec03742ed00db2 0xeff80ff0ffc03fcd 0xfbfe03fc3ff00ff3

def z1309 : W := mkw 0x80b10feec0000000 0x202c43fbb0000000 0x84f80fffc0000001 0x213e03fff0000000

def z1310 : W := mkw 0x87ffffeec0000000 0x21fffffbb0000000 0x97ffffffc000c03f 0xa5fffffff000300f

def z1311 : W := mkw 0x8fffffeec61898a9 0x23fffffbb186262a 0xcfffffffee3838ff 0xb3fffffffb8e0e3f

def z1312 : W := mkw 0x0008502240824000 0x0002140890209000 0xa118f1ffc1c0c003 0xa8463c7ff0703000

def z1313 : W := mkw 0x380000113f7dbffb 0x0e0000044fdf6ffe 0x780000003ffffffc 0x5e0000000fffffff

def z1314 : W := mkw 0x0000001100c34354 0x000000044030d0d5 0xb800008011c7c7fd 0xee0000200471f1ff

def z1315 : W := mkw 0x086b76aac69ad8a9 0x021addaab1a6b62a 0xfffffffffffff8ff 0xfffffffffffffe3f

def z1316 : W := mkw 0x0008502240000000 0x0002140890000000 0x9918f1ffc0000033 0xe6463c7ff000000c

def z1317 : W := mkw 0x0008502240000000 0x0002140890000000 0x0118f1f7c0000001 0x00463c7df0000000

def z1318 : W := mkw 0x00095b2e40000000 0x000256cb90000000 0x8118ffffc0000003 0xa0463ffff0000000

def z1319 : W := mkw 0x0008502240000000 0x0002140890000000 0x0018f0ffc0000003 0x00063c3ff0000000

def z1320 : W := mkw 0x0000001102c353d4 0x0000000440b0d4f5 0x780000003fc7fffc 0x5e0000000ff1ffff

def z1321 : W := mkw 0x03258fcc00000000 0x00c963f300000000 0x8307cfff00000002 0xa0c1f3ffc0000000

def z1322 : W := mkw 0x130cd01130ef6f76 0x04c334044c3bdbdd 0x7b1ff00031ffffff 0xdec7fc000c7fffff

def z1323 : W := mkw 0xc7ffffeefd348000 0x31fffffbbf4d2000 0xe7fffffffff80003 0xf9fffffffffe0000

def z1324 : W := mkw 0x0008503340c34354 0x0002140cd030d0d5 0xfff8f1ffffc7c7ff 0xfffe3c7ffff1f1ff

def z1325 : W := mkw 0xa0210feec2003480 0x280843fbb0800d20 0x80000fffc0003800 0x200003fff0000e00

def z1326 : W := mkw 0x87ffffeec0824004 0x21fffffbb0209001 0x87ffffffc000c00f 0xa1fffffff0003003

def z1327 : W := mkw 0x23b85de27b003480 0x08ee17789ec00d20 0xc7f8ffffee003803 0xb1fe3ffffb800e00

def z1328 : W := mkw 0x8fffffeeff1898a9 0x23fffffbbfc6262a 0xfffffffffff8f8ff 0xfffffffffffe3e3f

def z1329 : W := mkw 0x400000110dd3c354 0x100000044374f0d5 0x380000001fc7c7fc 0x4e00000007f1f1ff

def z1330 : W := mkw 0x030ddb2e40080820 0x00c376cb90020208 0xfb1fffffe038f8ff 0xfec7fffff80e3e3f

def z1331 : W := mkw 0xcfffffeecf9ad8a9 0x33fffffbb3e6b62a 0xffffffffeff8f8ff 0xfffffffffbfe3e3f

def z1332 : W := mkw 0xc7fefde67db6c000 0x31ffbf799f6db000 0xf7fffff73fffc003 0xfdfffffdcffff000

def z1333 : W := mkw 0x0304890430240000 0x00c122410c090000 0x5307c107303f0002 0xd4c1f041cc0fc000

def z1334 : W := mkw 0x80210feec0002400 0x200843fbb0000900 0x88000fffc0003f00 0x220003fff0000fc0

def z1335 : W := mkw 0x08632688861898a9 0x0218c9a22186262a 0xffff3e88fff8f8ff 0xffffcfa23ffe3e3f

def z1336 : W := mkw 0x87f7afeec0000000 0x21fdebfbb0000000 0x87e7cfffc0000002 0xa1f9f3fff0000000

def z1337 : W := mkw 0x8498506240000000 0x2126141890000000 0x0118c17700000000 0x0046305dc0000000

def z1338 : W := mkw 0xa7ffffeec2003480 0x29fffffbb0800d20 0x87ffffffc0003803 0xa1fffffff0000e00

def z1339 : W := mkw 0x08295688828a58a9 0x020a55a220a2962a 0xb918fe88d1c7f8ff 0xee463fa23471fe3f

def z1340 : W := mkw 0x87fefde6c0000000 0x21ffbf79b0000000 0x85f8f1ffc0000003 0xa17e3c7ff0000000

def z1341 : W := mkw 0xa7ffffeecb001080 0x29fffffbb2c00420 0x87ffffffce000003 0xa1fffffff3800000

def z1342 : W := mkw 0x47def0003db6c000 0x11f7bc000f6db000 0xfffff0083fffc033 0xfffffc020ffff00c

def z1343 : W := mkw 0x07def02240000000 0x01f7bc0890000000 0x07fff17700000003 0x81fffc5dc0000000

def z1344 : W := mkw 0xc7dffb6efdb6c000 0x31f7fedbbf6db000 0x77fff17fffffc003 0xddfffc5ffffff000

def z1345 : W := mkw 0x8c6fffeec61898a9 0x231bfffbb186262a 0xfee7ffffee38f8ff 0xffb9fffffb8e3e3f

def z1346 : W := mkw 0xc46fffeec4b6c000 0x311bfffbb12db000 0x9007ffffc03fc002 0x2401fffff00ff000

def z1347 : W := mkw 0x87ffffeec0000000 0x21fffffbb0000000 0xafffffffc00000c3 0xebfffffff0000030

def z1348 : W := mkw 0x47def0003db6c000 0x11f7bc000f6db000 0x77fff080ffffc0cf 0xddfffc203ffff033

def z1349 : W := mkw 0x006b76aac492c000 0x001addaab124b000 0xf7ffffffffffc003 0xfdfffffffffff000

def z1350 : W := mkw 0x83b10feef9000000 0x20ec43fbbe400000 0xe7f80fffffc00001 0xf9fe03fffff00000

def z1351 : W := mkw 0x1800001136ffffff 0x060000044dbfffff 0x780000003ffffffc 0x5e0000000fffffff

def z1352 : W := mkw 0x47fff6aafdb6c000 0x11fffdaabf6db000 0xf7ffffffffffc003 0xfdfffffffffff000

def z1353 : W := mkw 0x93258feef02c2c22 0x24c963fbbc0b0b08 0xc2070fffe0383800 0x3081c3fff80e0e00

def z1354 : W := mkw 0x33b58fcc3b2c3ca2 0x0ced63f30ecb0f28 0xc7ffcfff2e383803 0xb1fff3ffcb8e0e00

def z1355 : W := mkw 0xa79cd96679002400 0x29e736599e400900 0x0118c17700000000 0x0046305dc0000000

def z1356 : W := mkw 0x87ffffeec0080820 0x21fffffbb0020208 0x97ffffffc0380033 0xa5fffffff00e000c

def z1357 : W := mkw 0x10058b0d002d2d32 0x040162c3400b4b4c 0xda07cf0f203f3f32 0xf681f3c3c80fcfcc

def z1358 : W := mkw 0x18632699b6ffffff 0x0618c9a66dbfffff 0xfee73e88ffffffff 0xffb9cfa23fffffff

def z1359 : W := mkw 0x28632699bfdbfffd 0x0a18c9a66ff6ffff 0xfee73e88ffffffff 0xffb9cfa23fffffff

def z1360 : W := mkw 0x20b00dd03b4036c0 0x082c03740ed00db0 0xecf80ff03fc03fc1 0x7b3e03fc0ff00ff0

def z1361 : W := mkw 0x879cd96640000000 0x21e7365990000000 0xb918f1ffc000c0ff 0xee463c7ff000303f

def z1362 : W := mkw 0x840cd02640000000 0x2103340990000000 0x8118f1ffc0000003 0xa0463c7ff0000000

def z1363 : W := mkw 0x20200dd0024036c0 0x0808037400900db0 0xeff80ff03fc03fc1 0xfbfe03fc0ff00ff0

def z1364 : W := mkw 0x08632688861898a9 0x0218c9a22186262a 0xffff3ff8ee38f8ff 0xffffcffe3b8e3e3f

def z1365 : W := mkw 0x879ddb6e40080820 0x21e776db90020208 0xdb1fcf7f20383832 0xf6c7f3dfc80e0e0c

def z1366 : W := mkw 0x03b004903b4012c0 0x00ec01240ed004b0 0xeff80ff03fc03fc1 0xfbfe03fc0ff00ff0

def z1367 : W := mkw 0x87ffffeef0a64000 0x21fffffbbc299000 0xf7fffffff1ffc003 0xfdfffffffc7ff000

def z1368 : W := mkw 0xe7fefdf67ff6f6c0 0x39ffbf7d9ffdbdb0 0xfffffff73fffffc3 0xfffffffdcffffff0

def z1369 : W := mkw 0x07ffffcc00000000 0x01fffff300000000 0x87ffffff00000003 0xa1ffffffc0000000

def z1370 : W := mkw 0x0000002240000000 0x0000000890000000 0x0000017700000000 0x0000005dc0000000

def z1371 : W := mkw 0x47def0227db6c004 0x11f7bc089f6db001 0x77fff000ffffc00f 0xddfffc003ffff003

def z1372 : W := mkw 0x97ffffeec0082c22 0x25fffffbb0020b08 0x87ffffffc0003803 0xa1fffffff0000e00

def z1373 : W := mkw 0x849cd06640000000 0x2127341990000000 0x0018c07700000000 0x0006301dc0000000

def z1374 : W := mkw 0x444ef00004b6c000 0x1113bc00012db000 0x77fff0003fffc003 0xddfffc000ffff000

def z1375 : W := mkw 0x87ffffeec4108000 0x21fffffbb1042000 0xffffffffee38c0ff 0xfffffffffb8e303f

def z1376 : W := mkw 0x0000001100c34354 0x000000044030d0d5 0x1800000011c70730 0x460000000471c1cc

def z1377 : W := mkw 0x879cd96679000000 0x21e736599e400000 0x67f8c1773fc00001 0xd9fe305dcff00000

def z1378 : W := mkw 0x200000110bc353d4 0x0800000442f0d4f5 0x380000001fc7c7fc 0x4e00000007f1f1ff

def z1379 : W := mkw 0x23b00dd03b4036c0 0x08ec03740ed00db0 0xc7f80ff03fc03f01 0xb1fe03fc0ff00fc0

def z1380 : W := mkw 0x300000113b493ff2 0x0c0000044ed24ffc 0x680000003fc03ff0 0x5a0000000ff00ffc

def z1381 : W := mkw 0xa7ffffeefb003480 0x29fffffbbec00d20 0xefffffffee0038c3 0xfbfffffffb800e30

def z1382 : W := mkw 0x80210feec0000000 0x200843fbb0000000 0x81180fffc0000001 0xa04603fff0000000

def z1383 : W := mkw 0x84ffffeec0000000 0x213ffffbb0000000 0x84ffffffc0000003 0x213ffffff0000000

def z1384 : W := mkw 0x8fffffeec20818a9 0x23fffffbb082062a 0xdfffffffe03838ff 0xf7fffffff80e0e3f

def z1385 : W := mkw 0x03058b2e40000000 0x00c162cb90000000 0x8307cfffc0000002 0xa0c1f3fff0000000

def z1386 : W := mkw 0x10000011306d2f76 0x040000044c1b4bdd 0x58000000303f3ffc 0x560000000c0fcfff

def z1387 : W := mkw 0x88210feec20818a9 0x220843fbb082062a 0x80000fffc0003800 0x200003fff0000e00

def z1388 : W := mkw 0x87fb7feec0000000 0x21fedffbb0000000 0x87f83fffc0000001 0xa1fe0ffff0000000

def z1389 : W := mkw 0x0000001100c34354 0x000000044030d0d5 0xb900010011c7c7fc 0xee4000400471f1ff

def z1390 : W := mkw 0x2000001139c36754 0x080000044e70d9d5 0x3800000011c7c7fc 0x4e0000000471f1ff

def z1391 : W := mkw 0x08632688861898a9 0x0218c9a22186262a 0xdee73e88ee38f8fe 0x37b9cfa23b8e3e3f

def z1392 : W := mkw 0x08632688861898a9 0x0218c9a22186262a 0x7ee73e08ee38f8fe 0x5fb9cf823b8e3e3f

def z1393 : W := mkw 0x87bcdde6c0000000 0x21ef3779b0000000 0x0118c1f7c0000000 0x0046307df0000000

def z1394 : W := mkw 0x87ffffeec0824000 0x21fffffbb0209000 0x97ffffffc007c003 0xa5fffffff001f000

def z1395 : W := mkw 0x87ffffeec4108000 0x21fffffbb1042000 0xa7ffffffce00c003 0xa9fffffff3803000

def z1396 : W := mkw 0x13910b0d39092d32 0x04e442c34e424b4c 0xeff80f0f3fc03f31 0xfbfe03c3cff00fcc

def z1397 : W := mkw 0x0008502240824000 0x0002140890209000 0x9118f1ffc007c003 0xa4463c7ff001f000

def z1398 : W := mkw 0x47def0003db6c000 0x11f7bc000f6db000 0xf7fff088ffffc003 0xfdfffc223ffff000

def z1399 : W := mkw 0x879cd96670240000 0x21e736599c090000 0x531fc177303f0002 0xd4c7f05dcc0fc000

def z1400 : W := mkw 0x0000001139c34354 0x000000044e70d0d5 0x780000003fc7c7fc 0x5e0000000ff1f1ff

def z1401 : W := mkw 0x8fbddfeec20818a9 0x23ef77fbb082062a 0x8918cfffc00038fc 0x224633fff0000e3f

def z1402 : W := mkw 0x44da70224d92c000 0x11369c089364b000 0xa5f8f1ffcfc0c003 0xa97e3c7ff3f03000

def z1403 : W := mkw 0x8fffffeec20818a9 0x23fffffbb082062a 0x87ffffffc0003803 0xa1fffffff0000e00

def z1404 : W := mkw 0x002854a240000000 0x000a152890000000 0x87f8ffffc0000003 0xa1fe3ffff0000000

def z1405 : W := mkw 0x87ffffeef02c0820 0x21fffffbbc0b0208 0xdffffffff03f3833 0xf7fffffffc0fce0c

def z1406 : W := mkw 0x87f7afeec0000000 0x21fdebfbb0000000 0x86e73fffc0000003 0xa1b9cffff0000000

def z1407 : W := mkw 0x47def0003db6c000 0x11f7bc000f6db000 0x77fff008ffffc03f 0xddfffc023ffff00f

def z1408 : W := mkw 0x030ddb2e70a64000 0x00c376cb9c299000 0xf31ffffff1ffc003 0xfcc7fffffc7ff000

def z1409 : W := mkw 0x879cd96640824000 0x21e7365990209000 0x3118f17711c7c003 0xcc463c5dc471f000

def z1410 : W := mkw 0x0000000000000000 0x0000000000000000 0x8118c1ff00000003 0xa046307fc0000000

def z1411 : W := mkw 0x67def9403db6e400 0x19f7be500f6db900 0x77fff0003fffc003 0xddfffc000ffff000

def z1412 : W := mkw 0x64fa74f24fd2d2c4 0x193e9d3c93f4b4b1 0x24f830f0cfc0c0cd 0x093e0c3c33f03033

def z1413 : W := mkw 0x04da702240000000 0x01369c0890000000 0x85f8f1ffc0000003 0xa17e3c7ff0000000

def z1414 : W := mkw 0x0008502240000000 0x0002140890000000 0x8118c1ffc0000000 0x2046307ff0000000

def z1415 : W := mkw 0x83b10feec0000000 0x20ec43fbb0000000 0x81180fffc0000000 0x204603fff0000000

def z1416 : W := mkw 0x83210feef0002400 0x20c843fbbc000900 0xcb000ffff0003f00 0xf2c003fffc000fc0

def z1417 : W := mkw 0x0008502240824000 0x0002140890209000 0xb918f1ffd1c7c0ff 0xee463c7ff471f03f

def z1418 : W := mkw 0x0008502240824004 0x0002140890209001 0x8118f1ffc000c00f 0xa0463c7ff0003003

def z1419 : W := mkw 0x10000011306d2f72 0x040000044c1b4bdc 0x7800000031ff3ff0 0x5e0000000c7fcffc

def z1420 : W := mkw 0x47def0003db6c000 0x11f7bc000f6db000 0x67ffc0003fff0001 0xd9fff0000fffc000

def z1421 : W := mkw 0x8fffffeec6109089 0x23fffffbb1842422 0xefffffffee00f8cf 0xfbfffffffb803e33

def z1422 : W := mkw 0x1000001100ef4b76 0x04000004403bd2dd 0x3800000011ffc7fc 0x4e000000047ff1ff

def z1423 : W := mkw 0x479cd02279a64000 0x11e734089e699000 0x8118f1ffd1c70003 0xa0463c7ff471c000

def z1424 : W := mkw 0x8fffffeec61898a9 0x23fffffbb186262a 0xd7ffffffee38f83f 0xb5fffffffb8e3e0f

def z1425 : W := mkw 0x10058b0d302d2d32 0x040162c34c0b4b4c 0xd807cf0f303f3f32 0x7601f3c3cc0fcfcc

def z1426 : W := mkw 0x47def0003db6c000 0x11f7bc000f6db000 0xf7fff1f03fffc003 0xfdfffc7c0ffff000

def z1427 : W := mkw 0x0008501100c34354 0x000214044030d0d5 0x3118f00011c7c703 0xcc463c000471f1c0

def z1428 : W := mkw 0x0000001100410354 0x00000004401040d5 0xb8003088c000c7ff 0xee000c22300031ff

def z1429 : W := mkw 0x0009523a40ca4a64 0x0002548e90329299 0xfa1f3ef8e1f8f8ff 0xfe87cfbe387e3e3f

def z1430 : W := mkw 0xcfffffeeff3c98a9 0x33fffffbbfcf262a 0xffffffffee38f8ff 0xfffffffffb8e3e3f

def z1431 : W := mkw 0x886b7feec61898a9 0x221adffbb186262a 0xffffffffee38f8ff 0xfffffffffb8e3e3f

def z1432 : W := mkw 0x846ff6eec0000000 0x211bfdbbb0000000 0x0007f0ffc0000002 0x0001fc3ff0000000

def z1433 : W := mkw 0x03958b4c00000000 0x00e562d300000000 0x831fcf7f00000002 0xa0c7f3dfc0000000

def z1434 : W := mkw 0x9fffffeef63cbcab 0x27fffffbbd8f2f2a 0xffffffffee38f8ff 0xfffffffffb8e3e3f

def z1435 : W := mkw 0x8c4ff22ec4188829 0x2313fc8bb106220a 0xb91ff1ffc038c0ff 0xee47fc7ff00e303f

def z1436 : W := mkw 0x0008502240000000 0x0002140890000000 0x8918f1ffc00000ff 0xa2463c7ff000003f

def z1437 : W := mkw 0x0008502240000000 0x0002140890000000 0x801831ffc0000001 0x20060c7ff0000000

def z1438 : W := mkw 0x8304896640000000 0x20c1225990000000 0x0100c17700000000 0x0040305dc0000000

def z1439 : W := mkw 0x08632688861898a9 0x0218c9a22186262a 0xffe7ff8fee38f8ff 0xfff9ffe3fb8e3e3f

def z1440 : W := mkw 0x8fdffb6ec4188829 0x23f7fedbb106220a 0x111ff17fc038c03e 0x0447fc5ff00e300f

def z1441 : W := mkw 0x0843221884588a69 0x0210c8862116229a 0xb91f31f8d1f8c7ff 0xee47cc7e347e31ff

def z1442 : W := mkw 0x0063269980c34354 0x0018c9a66030d0d5 0xbee73e88d1c7c7ff 0xefb9cfa23471f1ff

def z1443 : W := mkw 0x879cd96640000000 0x21e7365990000000 0x0118f17700000003 0x80463c5dc0000000

def z1444 : W := mkw 0x03d6a0003d348000 0x00f5a8000f4d2000 0x77fff0003fffc003 0xddfffc000ffff000

def z1445 : W := mkw 0x444ef02244b6c000 0x1113bc08912db000 0x1007f00fc03fc002 0x0401fc03f00ff000

def z1446 : W := mkw 0x13b00dc1302d2d32 0x04ec03704c0b4b4c 0xdff80ff0303f3f31 0xf7fe03fc0c0fcfcc

def z1447 : W := mkw 0x846ff6aec0000000 0x211bfdabb0000000 0x87ffffffc0000003 0xa1fffffff0000000

def z1448 : W := mkw 0xc7ffffeefdb6c000 0x31fffffbbf6db000 0xe7ffffffeff8c003 0xb9fffffffbfe3000

def z1449 : W := mkw 0x90210feec0082c22 0x240843fbb0020b08 0x80000fffc0003800 0x200003fff0000e00

def z1450 : W := mkw 0xc7ffffeefdbec820 0x31fffffbbf6fb208 0xfffffffffffff833 0xfffffffffffffe0c

def z1451 : W := mkw 0x0008502240000000 0x0002140890000000 0xa918f1ffc00000c3 0xea463c7ff0000030

def z1452 : W := mkw 0x404220003db6c000 0x101088000f6db000 0x76e700003fffc000 0x5db9c0000ffff000

def z1453 : W := mkw 0x13058b0d302d2d32 0x04c162c34c0b4b4c 0xcb07cf07303f3f00 0xf2c1f3c1cc0fcfc0

def z1454 : W := mkw 0x846fffeec0000000 0x211bfffbb0000000 0x811fffffc0000003 0xa047fffff0000000

def z1455 : W := mkw 0x002854a242001080 0x000a152890800420 0xeff8ffffee0038c3 0xfbfe3ffffb800e30

def z1456 : W := mkw 0x80200de6c0000000 0x20080379b0000000 0x000001f7c0000000 0x0000007df0000000

def z1457 : W := mkw 0x80632feec4108000 0x2018cbfbb1042000 0xf6e73fffee38c003 0xfdb9cffffb8e3000

def z1458 : W := mkw 0x87ffffeec0824000 0x21fffffbb0209000 0x87ffffffd1c70003 0xa1fffffff471c000

def z1459 : W := mkw 0x80295feec0000000 0x200a57fbb0000000 0x8000ffffc0000002 0x20003ffff0000000

def z1460 : W := mkw 0x03f7afcc80000000 0x00fdebf320000000 0x87ffffffc0000003 0xa1fffffff0000000

def z1461 : W := mkw 0x87fefde6c0000000 0x21ffbf79b0000000 0x87f8fff7c0000001 0xa1fe3ffdf0000000

def z1462 : W := mkw 0x0008502240000000 0x0002140890000000 0x8918f1ffd0000703 0xe2463c7ff40001c0

def z1463 : W := mkw 0x44def0003db6c000 0x1137bc000f6db000 0x74fff0003fffc003 0x5d3ffc000ffff000

def z1464 : W := mkw 0x8001022ec0000000 0x2000408bb0000000 0x800001ffc0000000 0x2000007ff0000000

def z1465 : W := mkw 0x87ffffeec0000000 0x21fffffbb0000000 0xb7ffffffc000c003 0xedfffffff0003000

def z1466 : W := mkw 0x8fffffeec61898a9 0x23fffffbb186262a 0xefffffffee3838c3 0xfbfffffffb8e0e30

def z1467 : W := mkw 0x8cfb7feec61898a9 0x233edffbb186262a 0xacf83fffce00f8fd 0x2b3e0ffff3803e3f

def z1468 : W := mkw 0x23b00dd03b4036c0 0x08ec03740ed00db0 0xeff80ff8ffc03ffd 0xfbfe03fe3ff00fff

def z1469 : W := mkw 0x8cfb76eac61898a9 0x233eddbab186262a 0xffffffffee38f8ff 0xfffffffffb8e3e3f

def z1470 : W := mkw 0x87fefde6c0000000 0x21ffbf79b0000000 0x07fff1f7c0000003 0x81fffc7df0000000

def z1471 : W := mkw 0x4cfa74b2cfd2d2cd 0x133e9d2cb3f4b4b3 0x24f830f0cfc0c0cd 0x093e0c3c33f03033

def z1472 : W := mkw 0x0008502240000000 0x0002140890000000 0xa118f1ffd1c00003 0xe8463c7ff4700000

def z1473 : W := mkw 0x18210fbfc2493fff 0x060843eff0924fff 0x88000fffc0003ffc 0x220003fff0000fff

def z1474 : W := mkw 0x844ff22ec0000000 0x2113fc8bb0000000 0x001ff0ffc0000003 0x0007fc3ff0000000

def z1475 : W := mkw 0x87ffffeec4108000 0x21fffffbb1042000 0x97ffffffc038c003 0xa5fffffff00e3000

def z1476 : W := mkw 0x0008501100c34354 0x000214044030d0d5 0x3918c00011c7c7fc 0x4e4630000471f1ff

def z1477 : W := mkw 0x4c4ff22bc4bfc93d 0x1313fc8af12ff24f 0x1007f00fc03fc03e 0x0401fc03f00ff00f

def z1478 : W := mkw 0x802004e2c0000000 0x20080138b0000000 0x800001ffc0000000 0x2000007ff0000000

def z1479 : W := mkw 0x2000001139c36754 0x080000044e70d9d5 0x0000000011c70700 0x000000000471c1c0

def z1480 : W := mkw 0x87dff22ec0000000 0x21f7fc8bb0000000 0x87fff1ffc0000003 0xa1fffc7ff0000000

def z1481 : W := mkw 0x87bddfeec0000000 0x21ef77fbb0000000 0x831fcfffc0000002 0xa0c7f3fff0000000

def z1482 : W := mkw 0x87bcdde640000000 0x21ef377990000000 0x87f8ffffc0000003 0xa1fe3ffff0000000

def z1483 : W := mkw 0xcfffffeecf92d089 0x33fffffbb3e4b422 0xa7ffffffcfc0c0cf 0xa9fffffff3f03033

def z1484 : W := mkw 0x87ffffeec0080820 0x21fffffbb0020208 0xffffffffe038f8ff 0xfffffffff80e3e3f

def z1485 : W := mkw 0x44da70110dd3c354 0x11369c044374f0d5 0x3cf830001fc7c7fd 0x4f3e0c0007f1f1ff

def z1486 : W := mkw 0x23b00dd03b4036c0 0x08ec03740ed00db0 0xfff8cff03fc73fc3 0xfffe33fc0ff1cff0

def z1487 : W := mkw 0xafffffeeff18bca9 0x2bfffffbbfc62f2a 0xffffffffee38f8ff 0xfffffffffb8e3e3f

def z1488 : W := mkw 0xc44ff22ec4b6c000 0x3113fc8bb12db000 0xb11ff1ffd1ffc003 0xec47fc7ff47ff000

def z1489 : W := mkw 0x87dffb6ec0000000 0x21f7fedbb0000000 0x811ff1ffc0000003 0xa047fc7ff0000000

def z1490 : W := mkw 0x83f32feec0000000 0x20fccbfbb0000000 0x87ff3fffc0000003 0xa1ffcffff0000000

def z1491 : W := mkw 0xc4da70624d92c000 0x31369c189364b000 0x24f830700fc0c001 0x093e0c1c03f03000

def z1492 : W := mkw 0x07def02244108000 0x01f7bc0891042000 0xfffff1ffee38c0ff 0xfffffc7ffb8e303f

def z1493 : W := mkw 0x87bddfeec0000000 0x21ef77fbb0000000 0x87f8cfffc0000001 0xa1fe33fff0000000

def z1494 : W := mkw 0x8ff7afeec61898a9 0x23fdebfbb186262a 0xcee70fffee3838fc 0x33b9c3fffb8e0e3f

def z1495 : W := mkw 0xc79cd96679a64000 0x31e736599e699000 0xb118f1ffd1c7c003 0xec463c7ff471f000

def z1496 : W := mkw 0x0863269986599bfd 0x0218c9a6619666ff 0xfee73e88ee38ffff 0xffb9cfa23b8e3fff

def z1497 : W := mkw 0xc4fff6eecdb6c000 0x313ffdbbb36db000 0x34fff0ffcfffc003 0x0d3ffc3ff3fff000

def z1498 : W := mkw 0x0000001100c34354 0x000000044030d0d5 0x0800000011c707fc 0x020000000471c1ff

def z1499 : W := mkw 0x87ffffeef0240000 0x21fffffbbc090000 0xc7ffffffe0380003 0xb1fffffff80e0000

def z1500 : W := mkw 0x87fef4e2c0000000 0x21ffbd38b0000000 0x87fff1ffc0000003 0xa1fffc7ff0000000

def z1501 : W := mkw 0x479cd01139e74354 0x11e734044e79d0d5 0x3918c00011c7c7fc 0x4e4630000471f1ff

def z1502 : W := mkw 0x83b58feec0000000 0x20ed63fbb0000000 0x87ffcfffc0000003 0xa1fff3fff0000000

def z1503 : W := mkw 0xc7ffffeefd92c000 0x31fffffbbf64b000 0xe7ffffffffc0c003 0xf9fffffffff03000

def z1504 : W := mkw 0x87def96640000000 0x21f7be5990000000 0x07ffc17700000000 0x01fff05dc0000000

def z1505 : W := mkw 0x0800001102cb5bfd 0x0200000440b2d6ff 0x3800000011c7fffc 0x4e0000000471ffff

def z1506 : W := mkw 0xc7d6a9443d348000 0x31f5aa510f4d2000 0x46e700002e380000 0x11b9c0000b8e0000

def z1507 : W := mkw 0x8cfff6eec61898a9 0x233ffdbbb186262a 0xfefffeffee38f8ff 0xffbfffbffb8e3e3f

def z1508 : W := mkw 0x0008501100c34354 0x000214044030d0d5 0x3818300011c7c7fd 0x4e060c000471f1ff

def z1509 : W := mkw 0x57dffb2f7dbfed32 0x15f7fecbdf6ffb4c 0xffffffffffffff33 0xffffffffffffffcc

def z1510 : W := mkw 0x0009522a40000000 0x0002548a90000000 0x831fffffc0000003 0xa0c7fffff0000000

def z1511 : W := mkw 0x0008503340c34354 0x0002140cd030d0d5 0x9918f1ffd1c7c7fe 0x26463c7ff471f1ff

def z1512 : W := mkw 0x0862248186119199 0x0218892061846466 0xbde0f18fde07c7ff 0xef783c63f781f1ff

def z1513 : W := mkw 0x1001020900092d32 0x0400408240024b4c 0x88000e0800003f30 0x2200038200000fcc

def z1514 : W := mkw 0x0398502279000000 0x00e614089e400000 0xe7f8f1ffffc00003 0xf9fe3c7ffff00000

def z1515 : W := mkw 0x0000001100c34354 0x000000044030d0d5 0x2800000011c707c0 0x4a0000000471c1f0

def z1516 : W := mkw 0x034ef00034b6c000 0x00d3bc000d2db000 0x77fff0003fffc003 0xddfffc000ffff000

def z1517 : W := mkw 0x33b48dd43b6436c2 0x0ced23750ed90db0 0xeff80ff03fc03fc1 0xfbfe03fc0ff00ff0

def z1518 : W := mkw 0xd7dffb6f7dbfed32 0x35f7fedbdf6ffb4c 0xffffff7f3fffff33 0xffffffdfcfffffcc

def z1519 : W := mkw 0x086b76aac61898a9 0x021addaab186262a 0xc7ffffffee383803 0xb1fffffffb8e0e00

def z1520 : W := mkw 0x10010b0d00092d32 0x040042c340024b4c 0x08000e0000003f30 0x0200038000000fcc

def z1521 : W := mkw 0xc7fefde6fdb6c000 0x31ffbf79bf6db000 0x25f8f1f7dfc7c001 0x097e3c7df7f1f000

def z1522 : W := mkw 0x0000001100c34354 0x000000044030d0d5 0x38003080d1c7c7fd 0x4e000c203471f1ff

def z1523 : W := mkw 0x33958b4d392d2d32 0x0ce562d34e4b4b4c 0xdb07cf0f303f3f32 0xf6c1f3c3cc0fcfcc

def z1524 : W := mkw 0x08632688861898a9 0x0218c9a22186262a 0xeee73e88ee38f8fd 0x3bb9cfa23b8e3e3f

def z1525 : W := mkw 0x88210feec2001089 0x220843fbb0800422 0x80000fffc00000cc 0x200003fff0000033

def z1526 : W := mkw 0x87ffffeef9240000 0x21fffffbbe490000 0xf7ffffffffff0003 0xfdffffffffffc000

def z1527 : W := mkw 0x0308592240000000 0x00c2164890000000 0x8318ffffc0000003 0xa0c63ffff0000000

def z1528 : W := mkw 0x0300091130c36754 0x00c002444c30d9d5 0xfb000f0031c7fffc 0xfec003c00c71ffff

def z1529 : W := mkw 0x83058b6e40000000 0x20c162db90000000 0x8307cf7f00000002 0xa0c1f3dfc0000000

def z1530 : W := mkw 0x879cd96670002400 0x21e736599c000900 0xcb18cf7730003f00 0xf2c633ddcc000fc0

def z1531 : W := mkw 0x2390095039402640 0x08e402540e500990 0xeff80f703fc03f01 0xfbfe03dc0ff00fc0

def z1532 : W := mkw 0x004a702240000000 0x00129c0890000000 0x87fff1ffc0000003 0xa1fffc7ff0000000

def z1533 : W := mkw 0x002956aac0000000 0x000a55aab0000000 0x8118ffffc0000003 0xa0463ffff0000000

def z1534 : W := mkw 0x07dffb2e40000000 0x01f7fecb90000000 0x87ffffffc0000003 0xa1fffffff0000000

def z1535 : W := mkw 0x88632feec6109089 0x2218cbfbb1842422 0xa4e03fffce00c0cd 0x29380ffff3803033

def z1536 : W := mkw 0x8008596640000000 0x2002165990000000 0x8118f1ffc0000003 0xa0463c7ff0000000

def z1537 : W := mkw 0x03b85de242001080 0x00ee177890800420 0xfff8ffffee00f8ff 0xfffe3ffffb803e3f

def z1538 : W := mkw 0x88295feec20818a9 0x220a57fbb082062a 0xb918ffffc000f8ff 0xee463ffff0003e3f

def z1539 : W := mkw 0x80210feec0000000 0x200843fbb0000000 0xb8003fffc000c0ff 0xee000ffff000303f

def z1540 : W := mkw 0x08632688861898a9 0x0218c9a22186262a 0xffe73f88fe38ffff 0xfff9cfe23f8e3fff

def z1541 : W := mkw 0x8fffffeec2001089 0x23fffffbb0800422 0x87ffffffc00000cf 0xa1fffffff0000033

def z1542 : W := mkw 0xc7ffffeef4b6c000 0x31fffffbbd2db000 0xd7fffffff03fc003 0xf5fffffffc0ff000

def z1543 : W := mkw 0x302106993b6d3ff2 0x0c0841a64edb4ffc 0xfee70e883fff3ff3 0xffb9c3a20fffcffc

def z1544 : W := mkw 0x1000001130e76756 0x040000044c39d9d5 0x3800000011c7c7fc 0x4e0000000471f1ff

def z1545 : W := mkw 0x844ff22ec0000000 0x2113fc8bb0000000 0x8007f1ffc0000002 0x2001fc7ff0000000

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkA : List (List (List (ℕ × List W))) :=
  [[[],[(0,[z0,z1,z2,z3,z4,z5,z6])],[(0,[z0,z1,z7,z2,z3,z5,z6]),(0,[z8,z9,z0,z1,z2,z3,z5]),(0,[z0,z1,z2,z10,z3,z5,z6])],[(0,[z11,z0,z1,z12,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z13,z14]),(0,[z0,z1,z2,z3,z5,z15,z6])],[(0,[z0,z16,z1,z2,z3,z5,z6])],[(1,[z0,z1,z2,z3,z5,z17]),(0,[z0,z18,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z19,z3,z5,z6]),(0,[z0,z20,z1,z2,z3,z5,z6]),(0,[z0,z21,z1,z2,z3,z5,z6])],[(0,[z0,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z22,z6]),(1,[z0,z1,z2,z3,z23,z5]),(0,[z9,z0,z1,z24,z2,z3,z5]),(0,[z25,z0,z1,z2,z3,z5,z26]),(1,[z0,z1,z2,z3,z6,z27]),(0,[z0,z28,z1,z2,z3,z5,z29]),(0,[z0,z1,z2,z30,z3,z5,z6]),(0,[z31,z0,z1,z2,z3,z5,z26])],[(1,[z0,z1,z2,z32,z5,z6]),(1,[z0,z1,z2,z3,z5,z33]),(0,[z0,z1,z2,z34,z3,z5,z6])],[(0,[z0,z35,z1,z2,z3,z5,z6])],[(0,[z9,z0,z1,z2,z3,z36,z5]),(0,[z9,z0,z1,z2,z37,z3,z5]),(0,[z9,z0,z38,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z39,z6])],[(0,[z0,z1,z2,z40,z3,z5,z6]),(1,[z0,z1,z2,z3,z5,z41]),(0,[z0,z1,z2,z3,z42,z5,z6]),(0,[z0,z1,z2,z37,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z43]),(1,[z0,z1,z2,z44,z5,z6])],[(0,[z0,z1,z45,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z46,z6]),(0,[z0,z1,z2,z3,z47,z5,z6])],[],[(0,[z48,z0,z49,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z50,z5,z6])],[(0,[z0,z1,z2,z3,z51,z5,z52])],[(0,[z0,z38,z1,z2,z3,z5,z53])]],
   [[(0,[z54,z25,z0,z1,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z53,z55]),(0,[z0,z1,z2,z3,z5,z56,z6]),(0,[z0,z1,z2,z3,z5,z14,z57])],[(0,[z54,z0,z1,z2,z3,z5,z14]),(0,[z0,z1,z58,z2,z3,z5,z52]),(1,[z59,z1,z2,z60,z5,z6]),(0,[z0,z1,z2,z3,z5,z61,z6]),(0,[z62,z0,z1,z2,z3,z5,z53]),(0,[z0,z1,z2,z63,z3,z5,z6]),(0,[z0,z1,z2,z30,z5,z64,z6])],[(0,[z0,z1,z2,z3,z5,z6,z65])],[(0,[z0,z1,z12,z2,z3,z5,z53])],[(0,[z0,z66,z1,z67,z2,z3,z5])],[(0,[z0,z68,z1,z2,z3,z5,z6]),(0,[z0,z1,z69,z2,z3,z5,z52]),(0,[z0,z70,z1,z2,z3,z5,z6]),(0,[z0,z38,z1,z2,z3,z6,z26])],[(1,[z0,z71,z1,z2,z3,z5]),(0,[z0,z1,z24,z3,z5,z13,z6]),(0,[z0,z72,z1,z2,z3,z5,z73])],[(0,[z74,z0,z1,z2,z3,z5,z6]),(0,[z48,z75,z0,z1,z2,z3,z5]),(0,[z0,z76,z1,z2,z3,z5,z6]),(0,[z25,z0,z1,z2,z3,z5,z52])],[(0,[z0,z1,z2,z3,z5,z6,z77]),(0,[z0,z1,z78,z2,z3,z5,z6]),(0,[z79,z0,z1,z2,z3,z5,z6]),(0,[z80,z0,z1,z2,z3,z5,z6])],[(0,[z9,z0,z1,z2,z81,z3,z5]),(0,[z0,z1,z2,z82,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z26,z83])],[(0,[z84,z0,z85,z2,z3,z5,z6]),(0,[z84,z0,z1,z2,z3,z5,z14]),(0,[z0,z86,z1,z2,z3,z5,z6]),(0,[z87,z0,z1,z2,z3,z5,z6])],[(0,[z88,z1,z2,z3,z89,z5,z6]),(0,[z0,z1,z2,z3,z90,z5,z6]),(1,[z0,z1,z2,z3,z5,z91])],[(0,[z0,z92,z1,z2,z3,z5,z93]),(0,[z0,z49,z2,z3,z51,z5,z6]),(0,[z0,z94,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z95,z6])],[(0,[z0,z1,z2,z3,z36,z5,z6]),(0,[z0,z1,z2,z96,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z57])],[(0,[z25,z97,z0,z1,z3,z5,z6]),(0,[z0,z1,z98,z2,z3,z5,z53]),(0,[z0,z20,z1,z2,z44,z5,z6]),(0,[z0,z1,z2,z3,z5,z99,z14])],[(0,[z0,z100,z1,z2,z3,z5,z6]),(0,[z0,z101,z1,z2,z3,z5,z6]),(0,[z0,z102,z1,z2,z3,z5,z6]),(0,[z0,z103,z104,z2,z3,z5,z6])]],
   [[(0,[z9,z59,z0,z1,z2,z3,z5]),(0,[z48,z0,z1,z2,z60,z3,z5])],[],[(0,[z54,z97,z1,z2,z3,z5,z6]),(0,[z75,z0,z1,z2,z3,z5,z105]),(0,[z0,z92,z1,z2,z3,z5,z52])],[(0,[z0,z1,z2,z106,z3,z5,z6]),(0,[z107,z0,z1,z2,z3,z5,z6]),(0,[z108,z0,z1,z2,z3,z5,z6]),(0,[z0,z66,z1,z2,z3,z5,z53])],[(0,[z0,z1,z2,z3,z5,z6,z109]),(0,[z0,z1,z2,z3,z5,z110,z26])],[(0,[z0,z1,z111,z2,z3,z5,z6]),(0,[z0,z112,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z113,z3,z5,z6]),(0,[z0,z28,z1,z2,z30,z3,z5])],[(0,[z84,z0,z1,z2,z3,z5,z6]),(0,[z48,z0,z1,z2,z3,z51,z5]),(0,[z0,z1,z2,z3,z114,z5,z6]),(0,[z0,z115,z1,z2,z3,z5,z6])],[(0,[z0,z116,z1,z2,z3,z5,z6]),(0,[z0,z49,z1,z2,z3,z5,z53]),(0,[z0,z117,z1,z2,z3,z5,z6]),(0,[z0,z1,z98,z2,z3,z13,z6])],[(0,[z0,z118,z1,z2,z3,z5,z6]),(1,[z0,z1,z2,z30,z5,z64])],[(0,[z0,z1,z2,z3,z119,z5,z6]),(0,[z0,z1,z120,z2,z3,z5,z6])],[(0,[z0,z1,z121,z122,z3,z5,z6]),(0,[z48,z0,z1,z2,z3,z123,z5]),(1,[z0,z1,z2,z3,z124,z52]),(0,[z0,z1,z2,z3,z5,z99,z6]),(0,[z0,z1,z2,z3,z47,z5,z125]),(0,[z0,z126,z1,z2,z3,z5,z26])],[(0,[z0,z1,z2,z3,z5,z6,z127]),(0,[z9,z0,z1,z2,z3,z128,z6]),(0,[z9,z0,z1,z2,z3,z5,z26]),(0,[z0,z1,z129,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z130,z5,z6]),(0,[z0,z20,z1,z3,z5,z13,z6]),(0,[z0,z1,z131,z2,z3,z5,z6]),(0,[z132,z0,z1,z2,z3,z5,z6])],[(0,[z0,z1,z2,z3,z133,z5,z6]),(0,[z0,z1,z2,z134,z60,z5,z6]),(0,[z75,z0,z1,z2,z3,z5,z26]),(0,[z0,z1,z2,z3,z135,z5,z6]),(0,[z136,z0,z1,z2,z3,z5,z6])],[(0,[z0,z1,z137,z2,z3,z5,z6]),(0,[z0,z49,z1,z2,z3,z6,z26]),(0,[z0,z1,z2,z3,z138,z5,z6]),(0,[z0,z1,z139,z2,z3,z5,z6])],[(0,[z0,z140,z1,z2,z3,z5,z6]),(1,[z0,z141,z1,z2,z3,z6]),(0,[z0,z142,z1,z2,z3,z5,z6]),(0,[z0,z1,z143,z2,z3,z5,z6])],[(0,[z9,z0,z0,z1,z2,z3,z5]),(0,[z0,z1,z2,z144,z3,z5,z6]),(0,[z0,z1,z2,z3,z145,z5,z6])]],
   [[(0,[z0,z1,z2,z3,z146,z5,z6]),(0,[z0,z1,z2,z3,z5,z147,z148]),(0,[z0,z1,z2,z3,z123,z5,z53])],[(0,[z0,z1,z69,z121,z3,z5,z6]),(0,[z0,z1,z2,z149,z3,z5,z6]),(0,[z0,z1,z67,z2,z3,z5,z6])],[(0,[z0,z150,z1,z2,z3,z5,z6]),(0,[z48,z151,z0,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z152,z6]),(0,[z48,z88,z0,z1,z2,z3,z5])],[(0,[z0,z1,z2,z3,z5,z6,z153]),(0,[z9,z0,z1,z2,z122,z3,z5]),(0,[z154,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z155,z5,z6])],[(0,[z0,z1,z156,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z157,z6]),(0,[z0,z1,z2,z134,z3,z5,z14])],[(0,[z158,z48,z0,z1,z2,z3,z5]),(0,[z48,z0,z1,z2,z30,z3,z5]),(0,[z0,z72,z1,z2,z3,z110,z6])],[(0,[z0,z159,z1,z2,z3,z5,z6])],[(0,[z0,z85,z1,z2,z3,z5,z52]),(0,[z0,z1,z2,z3,z5,z52,z160]),(0,[z0,z1,z2,z3,z5,z6,z161]),(0,[z0,z1,z2,z3,z5,z162,z6])],[(0,[z163,z0,z1,z2,z3,z5,z6]),(0,[z0,z164,z1,z2,z3,z5,z6])],[(0,[z0,z1,z2,z3,z5,z165,z6]),(0,[z0,z1,z2,z10,z3,z5,z14])],[(0,[z0,z166,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z167,z5,z6])],[(0,[z0,z1,z2,z168,z3,z5,z6]),(1,[z0,z1,z2,z3,z5,z169]),(0,[z0,z1,z2,z170,z5,z110,z6])],[(0,[z84,z0,z1,z2,z32,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z171]),(0,[z0,z1,z2,z30,z3,z5,z64])],[(0,[z97,z0,z1,z2,z3,z5,z53]),(0,[z75,z0,z1,z2,z3,z5,z52]),(0,[z48,z0,z1,z2,z3,z89,z5]),(1,[z0,z1,z2,z3,z5,z172]),(1,[z0,z173,z1,z2,z3,z26]),(1,[z0,z1,z2,z3,z174,z5]),(0,[z0,z1,z2,z30,z3,z5,z14]),(0,[z0,z175,z1,z2,z3,z5,z14])],[(0,[z9,z0,z1,z2,z3,z5,z152]),(0,[z176,z48,z0,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z170,z47,z6]),(0,[z177,z0,z1,z2,z3,z5,z6])],[(1,[z178,z0,z1,z2,z3,z5]),(0,[z0,z1,z2,z179,z3,z5,z6]),(1,[z0,z1,z2,z3,z5,z180])]],
   [[(0,[z181,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z51,z5,z26])],[(0,[z0,z1,z2,z3,z42,z5,z14]),(0,[z0,z1,z2,z3,z5,z6,z148])],[(0,[z0,z1,z2,z3,z47,z5,z14])],[(0,[z0,z1,z58,z2,z3,z5,z26]),(0,[z0,z182,z1,z2,z3,z5,z6])],[(1,[z0,z1,z2,z3,z5,z183]),(0,[z0,z1,z2,z3,z50,z5,z14])],[(0,[z0,z184,z1,z2,z3,z5,z6])],[(0,[z9,z0,z1,z67,z2,z3,z5])],[(1,[z0,z185,z1,z2,z3,z5]),(0,[z0,z1,z69,z2,z3,z5,z26])],[(0,[z186,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z187,z6]),(0,[z0,z1,z2,z3,z5,z188,z6]),(0,[z0,z1,z2,z3,z5,z6,z189])],[(0,[z151,z85,z1,z2,z3,z5,z6]),(0,[z0,z175,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z14,z6,z26])],[(0,[z0,z1,z2,z3,z5,z6,z190]),(1,[z0,z16,z1,z191,z5,z6])],[(0,[z192,z9,z0,z1,z2,z3,z5]),(0,[z0,z1,z2,z193,z3,z5,z6]),(0,[z0,z104,z1,z2,z3,z5,z14]),(0,[z0,z1,z194,z2,z3,z5,z53])],[(0,[z0,z1,z2,z3,z5,z6,z195]),(0,[z0,z1,z24,z10,z3,z5,z6])],[(1,[z84,z12,z2,z3,z5,z6])],[(0,[z196,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z128,z5,z6]),(0,[z0,z1,z2,z3,z5,z110,z53])],[(0,[z0,z197,z1,z2,z3,z191,z5])]],
   [[(0,[z9,z0,z20,z1,z2,z3,z5]),(0,[z9,z0,z72,z1,z2,z3,z5]),(0,[z0,z198,z1,z2,z3,z5,z53])],[(0,[z0,z199,z1,z2,z3,z5,z6]),(1,[z0,z1,z2,z200,z3,z5]),(0,[z0,z1,z2,z3,z5,z201,z6])],[(0,[z0,z1,z2,z3,z5,z64,z202])],[(0,[z0,z28,z66,z1,z2,z3,z5])],[(0,[z203,z9,z0,z1,z2,z3,z5]),(0,[z0,z92,z1,z2,z3,z5,z26])],[(0,[z9,z0,z1,z2,z3,z5,z53]),(0,[z48,z0,z1,z69,z2,z3,z5]),(0,[z0,z1,z2,z204,z3,z5,z6])],[(0,[z0,z1,z2,z122,z3,z5,z52]),(0,[z0,z205,z1,z2,z3,z5,z6]),(0,[z0,z206,z1,z2,z3,z5,z53])],[(0,[z207,z88,z0,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z208,z6]),(0,[z0,z1,z2,z209,z3,z5,z6]),(0,[z0,z104,z1,z2,z3,z5,z6]),(0,[z0,z104,z2,z134,z3,z5,z6]),(0,[z0,z1,z210,z2,z3,z5,z6])],[],[(0,[z0,z1,z2,z3,z211,z5,z6]),(0,[z9,z0,z1,z2,z134,z3,z5]),(0,[z0,z1,z2,z212,z3,z5,z53])],[(0,[z0,z173,z2,z3,z5,z147,z6]),(0,[z0,z1,z2,z213,z3,z110,z6])],[(0,[z0,z1,z2,z3,z5,z6,z214]),(1,[z9,z0,z1,z2,z3,z128]),(0,[z48,z0,z103,z1,z2,z3,z5]),(0,[z0,z1,z215,z2,z3,z5,z6])],[],[(0,[z8,z0,z1,z2,z3,z5,z6]),(0,[z9,z0,z1,z2,z3,z128,z5]),(0,[z0,z1,z2,z216,z3,z5,z6]),(0,[z0,z1,z2,z3,z217,z5,z6]),(0,[z0,z1,z218,z2,z3,z5,z6]),(1,[z0,z1,z2,z3,z5,z73])],[(0,[z88,z0,z1,z2,z3,z5,z52]),(0,[z0,z2,z3,z5,z52,z6,z53]),(0,[z0,z1,z219,z2,z3,z5,z6])],[]],
   [[(0,[z220,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z221]),(0,[z0,z1,z222,z2,z3,z5,z52])],[],[(0,[z0,z1,z2,z3,z5,z223,z6]),(0,[z0,z1,z2,z3,z5,z6,z224])],[(0,[z0,z225,z1,z2,z3,z5,z6]),(0,[z48,z0,z66,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z147,z6]),(0,[z136,z0,z1,z2,z3,z5,z14])],[(0,[z0,z226,z1,z2,z3,z5,z6])],[(0,[z9,z0,z1,z2,z3,z42,z5]),(0,[z48,z0,z1,z2,z3,z5,z110])],[(0,[z227,z9,z0,z1,z2,z3,z5]),(0,[z0,z1,z228,z2,z3,z5,z6])],[(0,[z0,z1,z2,z3,z5,z229,z6]),(0,[z0,z1,z2,z3,z5,z53,z202]),(0,[z0,z1,z2,z3,z230,z5,z6])],[(0,[z0,z1,z2,z231,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z232]),(0,[z0,z1,z2,z3,z233,z5,z6]),(1,[z234,z0,z1,z2,z3,z5]),(0,[z0,z1,z2,z235,z3,z5,z6]),(0,[z0,z28,z1,z67,z3,z5,z6]),(0,[z0,z1,z67,z2,z3,z5,z14])],[(0,[z0,z85,z1,z2,z3,z5,z26]),(0,[z0,z1,z2,z3,z5,z152,z14]),(0,[z0,z1,z2,z3,z5,z236,z6]),(0,[z0,z1,z2,z3,z237,z5,z6])],[(0,[z0,z1,z238,z2,z3,z5,z6]),(0,[z0,z1,z239,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z51,z5,z53]),(0,[z0,z1,z2,z3,z191,z5,z14])],[(0,[z240,z0,z1,z2,z3,z5,z6])],[(0,[z59,z0,z1,z2,z3,z5,z14])],[(0,[z241,z0,z1,z2,z3,z5,z6]),(0,[z0,z28,z1,z2,z3,z5,z202])],[(0,[z9,z0,z1,z2,z10,z3,z5]),(0,[z0,z1,z242,z2,z3,z5,z6]),(0,[z243,z0,z1,z2,z3,z5,z6])],[(0,[z97,z1,z58,z2,z3,z5,z6]),(0,[z48,z25,z0,z1,z2,z3,z5]),(0,[z0,z244,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z191,z5,z110,z6])]],
   [[(0,[z0,z1,z2,z3,z5,z245,z6]),(0,[z246,z0,z1,z2,z3,z5,z6])],[(1,[z0,z150,z1,z2,z3,z6]),(0,[z48,z0,z1,z242,z2,z3,z5]),(0,[z0,z1,z69,z2,z3,z5,z53]),(0,[z0,z1,z2,z3,z5,z6,z247]),(0,[z0,z248,z1,z2,z3,z5,z26])],[(0,[z9,z0,z92,z1,z2,z3,z5]),(1,[z0,z1,z2,z3,z5,z249])],[(0,[z25,z0,z1,z2,z3,z5,z53]),(0,[z0,z1,z2,z3,z5,z250,z53]),(0,[z0,z1,z251,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z252])],[(0,[z253,z0,z1,z2,z3,z5,z6])],[(0,[z0,z1,z2,z3,z254,z5,z6]),(0,[z9,z0,z1,z58,z2,z3,z5]),(0,[z48,z0,z1,z2,z3,z5,z255]),(0,[z0,z173,z49,z2,z3,z5,z6]),(0,[z0,z173,z1,z2,z3,z5,z249]),(0,[z0,z1,z256,z2,z3,z5,z6])],[(0,[z0,z1,z2,z3,z5,z257,z6]),(0,[z0,z258,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z259,z3,z5,z6]),(0,[z0,z1,z2,z3,z191,z5,z6]),(0,[z0,z1,z2,z213,z191,z5,z6]),(0,[z0,z20,z1,z2,z3,z47,z6])],[(0,[z9,z97,z0,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z64,z52]),(1,[z0,z1,z2,z213,z170,z6]),(0,[z0,z1,z2,z3,z5,z260,z6])],[(0,[z59,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z261,z6]),(0,[z0,z197,z1,z2,z3,z5,z6])],[],[(0,[z0,z1,z2,z3,z262,z5,z6]),(0,[z9,z0,z1,z2,z3,z5,z13]),(0,[z0,z92,z69,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z263,z6]),(0,[z0,z1,z2,z3,z5,z52,z202]),(0,[z0,z16,z1,z24,z3,z5,z6])],[(0,[z0,z1,z2,z134,z42,z5,z6]),(0,[z264,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z5,z14])],[(0,[z0,z265,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z266,z3,z5,z6]),(0,[z0,z1,z2,z267,z3,z5,z6]),(0,[z0,z103,z1,z2,z3,z5,z14]),(0,[z0,z1,z2,z3,z5,z6,z268]),(0,[z0,z1,z2,z3,z5,z6,z269])],[(0,[z9,z1,z2,z3,z5,z6,z255]),(0,[z48,z0,z1,z2,z3,z5,z202])],[(0,[z0,z1,z2,z270,z3,z5,z6]),(0,[z0,z92,z1,z2,z3,z5,z53]),(0,[z271,z0,z1,z2,z3,z5,z6])],[(0,[z0,z272,z1,z12,z2,z3,z6]),(0,[z0,z1,z2,z3,z89,z147,z6]),(0,[z0,z273,z1,z2,z3,z5,z6])]],
   [[(0,[z274,z0,z1,z2,z3,z5,z6]),(0,[z0,z275,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z276,z5,z6]),(0,[z0,z277,z1,z2,z3,z5,z6])],[(0,[z0,z1,z2,z3,z5,z6,z278]),(0,[z0,z1,z2,z3,z5,z202,z26])],[(0,[z0,z1,z2,z3,z5,z255,z26])],[(0,[z0,z279,z1,z2,z3,z5,z6]),(0,[z0,z1,z280,z2,z3,z5,z6]),(0,[z0,z281,z1,z2,z3,z5,z6])],[(0,[z0,z1,z282,z2,z3,z5,z6]),(0,[z0,z20,z72,z1,z2,z3,z6])],[(0,[z0,z283,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z33,z6]),(0,[z0,z1,z2,z3,z5,z284,z6]),(0,[z0,z1,z2,z3,z5,z202,z285]),(0,[z0,z1,z67,z2,z3,z5,z29]),(0,[z0,z72,z1,z2,z3,z5,z286])],[(0,[z0,z1,z287,z2,z3,z5,z6]),(1,[z0,z1,z2,z3,z230,z6])],[(0,[z85,z1,z12,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z5,z6]),(1,[z0,z1,z2,z3,z5,z288]),(0,[z0,z289,z1,z2,z3,z5,z6])],[(0,[z0,z1,z2,z3,z5,z6,z17]),(0,[z0,z1,z2,z122,z3,z5,z26]),(0,[z0,z103,z1,z2,z3,z5,z6])],[(0,[z0,z1,z290,z2,z3,z5,z6])],[(0,[z1,z2,z60,z3,z42,z5,z6]),(0,[z0,z72,z1,z2,z3,z5,z52]),(2,[z0,z1,z2,z3,z27]),(0,[z291,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z292,z6]),(0,[z0,z293,z1,z2,z3,z5,z14])],[],[(1,[z0,z68,z1,z2,z3,z5]),(0,[z294,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z14,z201])],[(0,[z84,z0,z1,z295,z3,z5,z6]),(0,[z0,z1,z2,z3,z296,z5,z6])],[],[(1,[z0,z1,z156,z2,z3,z5]),(0,[z0,z297,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z26,z298])]],
   [[(0,[z88,z0,z1,z2,z3,z5,z26]),(0,[z48,z0,z1,z2,z3,z299,z5]),(0,[z0,z1,z2,z3,z5,z300,z6])],[(0,[z0,z173,z1,z2,z3,z5,z52]),(0,[z0,z16,z1,z3,z191,z5,z6])],[(0,[z301,z0,z1,z2,z3,z5,z6]),(0,[z0,z28,z1,z2,z3,z5,z52])],[(0,[z0,z1,z2,z302,z3,z5,z6]),(0,[z0,z85,z1,z2,z3,z5,z53]),(0,[z0,z1,z2,z303,z3,z5,z6]),(0,[z304,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z125])],[(0,[z0,z71,z1,z2,z3,z5,z6]),(0,[z0,z1,z305,z2,z3,z5,z6]),(0,[z48,z9,z1,z2,z3,z5,z6])],[(0,[z0,z1,z2,z3,z5,z6,z83]),(0,[z48,z0,z1,z2,z3,z5,z285]),(0,[z0,z1,z2,z3,z306,z5,z6])],[(0,[z0,z1,z2,z3,z307,z5,z6]),(0,[z0,z1,z2,z3,z5,z308,z6]),(0,[z0,z309,z1,z2,z3,z5,z26]),(0,[z0,z293,z1,z2,z3,z5,z6])],[(0,[z192,z59,z1,z2,z3,z5,z6]),(0,[z75,z0,z173,z1,z2,z3,z6]),(0,[z0,z1,z2,z3,z89,z5,z14]),(0,[z0,z1,z310,z2,z3,z5,z6]),(0,[z0,z1,z24,z2,z191,z5,z6]),(0,[z0,z311,z1,z2,z3,z5,z6])],[(0,[z0,z103,z2,z3,z50,z5,z6])],[(0,[z75,z0,z1,z2,z3,z5,z53]),(0,[z312,z48,z0,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z313,z5,z6]),(0,[z0,z16,z1,z2,z3,z230,z6])],[(0,[z192,z0,z1,z2,z3,z5,z14]),(0,[z0,z1,z2,z3,z5,z314,z26]),(0,[z0,z1,z2,z3,z5,z147,z14]),(0,[z0,z1,z2,z3,z315,z5,z6]),(0,[z0,z316,z1,z2,z3,z5,z26])],[(0,[z317,z0,z1,z2,z3,z5,z6]),(1,[z0,z1,z295,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z29,z6])],[(0,[z0,z1,z2,z3,z5,z6,z27]),(0,[z0,z1,z2,z3,z170,z5,z26])],[(0,[z0,z1,z2,z3,z13,z110,z6]),(0,[z0,z1,z2,z3,z5,z14,z64])],[(0,[z0,z1,z2,z3,z318,z5,z6]),(0,[z0,z1,z2,z3,z5,z14,z14])],[(0,[z59,z0,z103,z1,z2,z5,z6]),(0,[z0,z1,z2,z3,z123,z152,z6]),(0,[z0,z1,z2,z3,z5,z52,z52])]],
   [[(1,[z0,z1,z242,z2,z3,z5]),(0,[z0,z1,z2,z319,z3,z5,z6]),(1,[z0,z1,z2,z3,z5,z250]),(0,[z0,z1,z2,z3,z5,z236,z14])],[(0,[z0,z104,z1,z2,z3,z5,z169]),(0,[z0,z16,z1,z2,z3,z5,z52]),(0,[z320,z0,z1,z2,z3,z5,z6])],[(0,[z0,z1,z2,z3,z5,z321,z6]),(0,[z322,z48,z0,z1,z2,z3,z5]),(0,[z48,z0,z1,z2,z3,z5,z52]),(0,[z0,z20,z1,z2,z3,z5,z52])],[(0,[z0,z1,z2,z3,z89,z5,z6]),(0,[z48,z0,z1,z2,z3,z5,z314]),(0,[z323,z0,z1,z2,z3,z5,z6]),(0,[z0,z104,z1,z2,z3,z5,z172]),(0,[z0,z1,z2,z324,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z325]),(0,[z203,z0,z1,z2,z3,z5,z14])],[(0,[z0,z1,z2,z3,z326,z5,z6]),(1,[z0,z49,z2,z3,z51,z6]),(0,[z0,z1,z67,z2,z30,z3,z5]),(0,[z0,z1,z2,z3,z5,z6,z327])],[(0,[z0,z1,z2,z3,z5,z328,z52]),(0,[z0,z1,z3,z47,z5,z13,z6])],[(0,[z192,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z60,z3,z5,z187]),(0,[z0,z329,z1,z2,z3,z5,z6])],[(0,[z59,z0,z1,z2,z60,z5,z6]),(0,[z0,z1,z330,z2,z3,z5,z6])],[(0,[z0,z1,z331,z2,z3,z5,z6]),(0,[z48,z0,z1,z2,z3,z47,z5])],[(0,[z0,z1,z2,z3,z5,z64,z26])],[(0,[z332,z0,z1,z2,z3,z5,z6]),(0,[z192,z1,z2,z3,z42,z5,z6]),(0,[z0,z1,z2,z3,z23,z5,z152]),(0,[z0,z1,z2,z3,z5,z14,z6])],[(0,[z0,z316,z1,z2,z3,z5,z52]),(0,[z0,z16,z1,z2,z191,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z333])],[(0,[z0,z1,z2,z3,z5,z334,z6]),(0,[z0,z1,z2,z3,z5,z255,z53]),(1,[z0,z1,z2,z3,z5,z335]),(0,[z0,z1,z2,z3,z5,z13,z52]),(0,[z0,z1,z2,z336,z3,z5,z6]),(0,[z0,z1,z2,z3,z52,z6,z27])],[(0,[z0,z1,z2,z3,z170,z5,z52])],[(1,[z0,z1,z2,z3,z152,z26]),(0,[z0,z337,z1,z2,z3,z5,z6])],[(0,[z0,z1,z338,z2,z3,z5,z6]),(0,[z203,z0,z1,z2,z3,z5,z6]),(0,[z178,z9,z0,z1,z2,z3,z5]),(0,[z48,z0,z1,z24,z2,z3,z5]),(0,[z339,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z213,z3,z5,z52]),(0,[z0,z340,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z341])]],
   [[(0,[z0,z1,z58,z2,z3,z5,z53]),(1,[z0,z1,z2,z3,z5,z15])],[(0,[z11,z0,z1,z2,z3,z5,z6]),(0,[z1,z58,z2,z121,z3,z5,z6]),(0,[z234,z0,z1,z2,z3,z5,z52])],[(0,[z48,z0,z38,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z53,z342]),(1,[z0,z1,z2,z3,z343,z6]),(0,[z0,z1,z2,z3,z5,z6,z344])],[(1,[z0,z1,z231,z3,z5,z6])],[],[(0,[z0,z1,z2,z3,z5,z52,z255])],[(0,[z0,z1,z2,z345,z3,z5,z6]),(1,[z0,z1,z2,z3,z5,z105])],[(0,[z0,z1,z2,z3,z123,z89,z6]),(0,[z0,z1,z2,z3,z5,z6,z6]),(0,[z0,z1,z2,z3,z346,z5,z6]),(0,[z0,z347,z1,z2,z3,z5,z6])],[(0,[z348,z0,z1,z2,z3,z5,z6]),(0,[z0,z349,z1,z2,z3,z5,z6]),(0,[z350,z0,z1,z2,z3,z5,z6]),(1,[z0,z1,z67,z3,z5,z29])],[(0,[z54,z1,z2,z121,z3,z5,z6])],[(0,[z54,z0,z1,z2,z3,z5,z52]),(0,[z351,z0,z1,z2,z3,z5,z6]),(0,[z88,z0,z1,z2,z3,z5,z53]),(0,[z0,z1,z2,z3,z5,z352,z6])],[(0,[z0,z1,z2,z3,z353,z5,z6]),(2,[z0,z1,z2,z3,z33]),(0,[z0,z1,z2,z3,z5,z14,z29])],[(0,[z54,z0,z92,z1,z3,z5,z6]),(0,[z0,z72,z1,z2,z3,z5,z26])],[(0,[z0,z1,z2,z3,z5,z354,z6]),(0,[z62,z9,z0,z1,z2,z3,z5]),(0,[z9,z0,z104,z1,z2,z3,z5]),(0,[z0,z355,z1,z2,z3,z5,z53])],[(0,[z0,z1,z2,z3,z5,z356,z6]),(0,[z0,z1,z2,z3,z5,z357,z6]),(0,[z9,z0,z28,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z53,z26])],[(0,[z54,z0,z1,z58,z3,z5,z6]),(0,[z0,z1,z24,z2,z3,z5,z26]),(0,[z0,z358,z1,z2,z3,z5,z6])]],
   [[(0,[z0,z359,z1,z2,z3,z5,z6]),(0,[z0,z360,z1,z2,z3,z5,z6])],[(0,[z0,z1,z2,z361,z3,z5,z6]),(0,[z227,z0,z1,z2,z3,z5,z6])],[(0,[z0,z1,z2,z3,z5,z53,z285]),(0,[z0,z362,z1,z2,z3,z5,z6]),(0,[z0,z1,z363,z2,z3,z5,z14])],[(0,[z364,z0,z1,z2,z3,z5,z6]),(0,[z84,z0,z1,z2,z3,z5,z52]),(0,[z365,z0,z1,z2,z3,z5,z6]),(0,[z0,z173,z1,z2,z3,z5,z26]),(0,[z0,z1,z2,z3,z5,z6,z366])],[(0,[z0,z1,z2,z3,z5,z314,z53]),(1,[z0,z1,z2,z3,z5,z367]),(0,[z0,z1,z2,z3,z5,z368,z6]),(0,[z0,z28,z1,z2,z3,z5,z26])],[(0,[z0,z369,z1,z2,z3,z5,z6]),(0,[z0,z370,z1,z2,z3,z5,z6])],[(1,[z0,z1,z2,z3,z89,z26]),(0,[z1,z2,z3,z5,z314,z6,z255]),(0,[z25,z0,z92,z2,z3,z5,z6]),(0,[z0,z371,z1,z2,z3,z5,z6]),(0,[z0,z372,z1,z2,z3,z5,z6]),(0,[z0,z38,z1,z2,z3,z123,z6])],[(0,[z0,z198,z2,z3,z5,z6,z53]),(0,[z0,z1,z2,z5,z64,z6,z285])],[(0,[z0,z1,z373,z2,z3,z5,z6]),(0,[z9,z0,z173,z1,z2,z3,z5])],[(0,[z0,z374,z1,z12,z2,z5,z6]),(0,[z48,z59,z0,z1,z2,z3,z5])],[(1,[z0,z140,z1,z2,z5,z6]),(0,[z25,z0,z1,z2,z3,z5,z190]),(0,[z0,z1,z2,z3,z47,z5,z15])],[(0,[z0,z1,z2,z60,z3,z5,z17]),(1,[z0,z1,z2,z3,z5,z93]),(0,[z0,z375,z1,z2,z3,z5,z6])],[(1,[z0,z376,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z377,z6]),(0,[z378,z9,z0,z1,z2,z3,z5]),(1,[z0,z1,z2,z3,z5,z286])],[(0,[z9,z0,z1,z2,z121,z3,z5]),(0,[z192,z0,z103,z1,z2,z5,z6]),(0,[z0,z379,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z380,z6])],[(0,[z0,z1,z2,z3,z152,z147,z6]),(0,[z9,z0,z1,z2,z3,z170,z5]),(0,[z0,z311,z1,z2,z3,z5,z14]),(0,[z0,z1,z363,z2,z3,z5,z6])],[(0,[z0,z1,z2,z3,z5,z366,z26])]],
   [[(0,[z0,z1,z24,z2,z3,z5,z52]),(0,[z381,z0,z1,z2,z3,z5,z6])],[(0,[z0,z382,z1,z2,z3,z5,z6]),(0,[z9,z0,z1,z2,z213,z3,z5]),(1,[z0,z1,z2,z3,z5,z52]),(0,[z0,z1,z2,z3,z5,z52,z26])],[],[(0,[z0,z1,z2,z3,z5,z64,z53]),(0,[z0,z383,z1,z2,z3,z5,z52]),(0,[z0,z1,z2,z3,z124,z5,z52]),(0,[z0,z16,z1,z2,z3,z5,z26]),(0,[z0,z1,z24,z2,z10,z5,z6]),(0,[z0,z38,z1,z2,z3,z5,z6])],[(0,[z9,z0,z1,z98,z2,z3,z5]),(0,[z48,z0,z1,z2,z3,z5,z26]),(0,[z0,z20,z1,z2,z3,z5,z26])],[(0,[z192,z0,z1,z2,z60,z5,z6]),(1,[z0,z1,z228,z2,z3,z5]),(0,[z9,z0,z1,z2,z3,z50,z5]),(0,[z0,z384,z1,z2,z3,z5,z53]),(0,[z0,z1,z2,z3,z5,z52,z285])],[(0,[z0,z1,z98,z2,z3,z5,z14])],[(0,[z0,z1,z12,z2,z3,z5,z6]),(0,[z9,z0,z85,z1,z2,z3,z5])],[(0,[z48,z0,z0,z1,z2,z3,z5]),(0,[z48,z0,z92,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z6,z55]),(0,[z0,z104,z1,z2,z50,z5,z6]),(0,[z0,z385,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z386,z3,z5,z6])],[(0,[z0,z1,z2,z121,z3,z5,z14]),(1,[z0,z49,z1,z2,z3,z26]),(0,[z0,z1,z2,z3,z47,z110,z6]),(0,[z0,z1,z387,z2,z3,z5,z26])],[(1,[z0,z1,z2,z3,z5,z388]),(1,[z0,z1,z2,z3,z5,z389]),(0,[z0,z390,z1,z2,z3,z5,z6])],[(0,[z0,z103,z1,z2,z3,z5,z288])],[(0,[z25,z9,z0,z1,z2,z3,z5]),(0,[z48,z0,z1,z2,z122,z3,z5]),(1,[z48,z1,z2,z3,z5,z314]),(0,[z0,z1,z391,z2,z3,z5,z6])],[(0,[z0,z1,z2,z134,z3,z5,z52]),(0,[z0,z1,z2,z3,z5,z6,z392]),(0,[z0,z1,z1,z2,z3,z5,z52])],[(0,[z0,z393,z1,z2,z3,z5,z6]),(0,[z0,z49,z1,z2,z3,z123,z6]),(0,[z0,z1,z2,z3,z5,z13,z26])],[(0,[z0,z49,z1,z2,z3,z5,z14]),(0,[z0,z1,z2,z3,z5,z394,z26])]],
   [[(0,[z395,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z396,z3,z5,z26])],[(0,[z0,z397,z1,z2,z3,z5,z6]),(1,[z0,z1,z2,z3,z5,z398]),(0,[z0,z399,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z400,z5,z6]),(0,[z0,z1,z2,z213,z3,z5,z26]),(0,[z0,z1,z2,z3,z5,z6,z394])],[(0,[z9,z0,z1,z12,z2,z3,z5]),(1,[z203,z0,z1,z2,z3,z5]),(0,[z48,z48,z0,z1,z2,z3,z5]),(0,[z0,z1,z2,z10,z3,z5,z52]),(0,[z0,z1,z98,z2,z3,z5,z6]),(0,[z0,z1,z401,z2,z3,z5,z6])],[(0,[z0,z1,z2,z3,z5,z52,z314]),(0,[z402,z0,z1,z2,z3,z5,z6]),(0,[z0,z403,z1,z2,z3,z5,z6])],[(1,[z0,z1,z2,z3,z5,z404])],[(0,[z0,z1,z2,z121,z3,z5,z6]),(1,[z80,z0,z1,z2,z3,z5]),(0,[z0,z66,z1,z2,z5,z6,z285])],[(0,[z0,z1,z2,z3,z5,z6,z405]),(0,[z0,z72,z1,z2,z3,z5,z53]),(0,[z0,z1,z2,z30,z3,z5,z52]),(0,[z0,z1,z2,z3,z406,z5,z6])],[(0,[z48,z0,z1,z2,z3,z5,z152]),(1,[z25,z0,z122,z3,z5,z6]),(0,[z0,z16,z1,z2,z10,z5,z6]),(0,[z0,z66,z1,z2,z3,z5,z6])],[(0,[z84,z0,z1,z231,z3,z5,z6]),(0,[z84,z0,z1,z2,z3,z407,z6]),(0,[z0,z1,z2,z3,z408,z5,z6]),(0,[z0,z1,z2,z3,z5,z53,z53]),(0,[z0,z1,z2,z3,z5,z409,z53]),(0,[z0,z35,z1,z2,z3,z5,z52]),(0,[z0,z410,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z123,z5,z14])],[(0,[z0,z1,z2,z411,z3,z5,z6]),(0,[z0,z1,z2,z412,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z413,z6])],[(0,[z0,z1,z2,z3,z42,z5,z52]),(0,[z0,z1,z2,z3,z414,z5,z6]),(0,[z0,z72,z1,z2,z3,z170,z6])],[(0,[z48,z0,z337,z1,z2,z3,z5]),(0,[z0,z92,z1,z2,z3,z5,z221]),(0,[z0,z49,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z47,z5,z52])],[(0,[z151,z0,z85,z2,z3,z5,z6]),(0,[z151,z0,z1,z2,z3,z5,z14]),(0,[z54,z0,z1,z2,z3,z5,z26]),(0,[z9,z0,z198,z1,z2,z3,z5]),(0,[z0,z1,z67,z2,z3,z5,z202])],[(0,[z48,z0,z1,z2,z415,z3,z5]),(0,[z0,z1,z2,z3,z50,z5,z52]),(0,[z0,z173,z1,z2,z3,z5,z53]),(0,[z0,z16,z1,z2,z3,z5,z389])],[(0,[z0,z1,z2,z60,z3,z5,z14]),(0,[z0,z28,z1,z2,z3,z5,z53]),(0,[z0,z1,z2,z3,z5,z416,z6])],[(0,[z48,z0,z1,z67,z2,z3,z5]),(1,[z0,z2,z3,z5,z52,z53])]],
   [[(0,[z0,z1,z58,z2,z3,z5,z153]),(0,[z0,z417,z1,z2,z3,z5,z6]),(0,[z0,z72,z1,z98,z2,z3,z6]),(0,[z0,z72,z1,z2,z213,z5,z6])],[(0,[z0,z1,z2,z3,z418,z5,z6])],[(0,[z0,z1,z2,z419,z3,z5,z6]),(0,[z0,z1,z2,z200,z3,z42,z5]),(0,[z0,z1,z2,z3,z5,z6,z420])],[(0,[z421,z0,z1,z2,z3,z5,z6]),(0,[z25,z0,z2,z122,z3,z5,z6]),(0,[z0,z173,z1,z2,z3,z6,z26])],[(0,[z0,z1,z2,z3,z5,z422,z6]),(0,[z74,z48,z0,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z423,z6]),(0,[z0,z1,z2,z3,z424,z5,z6]),(0,[z0,z1,z2,z3,z123,z5,z6]),(0,[z31,z0,z1,z2,z3,z5,z6])],[(0,[z84,z0,z1,z2,z3,z5,z26]),(0,[z97,z0,z1,z2,z3,z5,z14]),(0,[z0,z1,z2,z3,z425,z5,z6]),(0,[z0,z1,z2,z122,z3,z5,z53]),(0,[z0,z1,z2,z213,z10,z5,z6])],[(1,[z0,z1,z2,z3,z407,z6]),(0,[z59,z0,z1,z2,z42,z5,z6]),(0,[z0,z1,z2,z426,z3,z5,z6])],[(0,[z84,z1,z12,z2,z3,z5,z6]),(0,[z0,z1,z2,z427,z3,z5,z6])],[(0,[z151,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z428,z5,z6]),(0,[z0,z1,z2,z3,z429,z5,z6]),(0,[z0,z20,z1,z2,z3,z5,z404])],[(0,[z48,z0,z20,z1,z2,z3,z5]),(0,[z48,z0,z72,z1,z2,z3,z5]),(0,[z207,z0,z1,z2,z3,z5,z26])],[(0,[z0,z1,z430,z2,z3,z5,z6]),(0,[z54,z48,z0,z1,z2,z3,z5]),(0,[z0,z1,z2,z60,z3,z5,z6]),(0,[z48,z0,z1,z310,z2,z3,z5]),(0,[z25,z0,z1,z2,z3,z5,z431])],[(0,[z88,z0,z173,z1,z2,z3,z6]),(0,[z0,z1,z2,z3,z5,z432,z6]),(1,[z0,z1,z2,z3,z5,z433]),(0,[z0,z1,z2,z3,z5,z52,z53]),(0,[z0,z1,z2,z3,z5,z327,z26])],[(0,[z0,z1,z2,z3,z5,z434,z6])],[(0,[z0,z16,z1,z2,z3,z5,z53])],[(0,[z48,z0,z1,z2,z3,z5,z53]),(0,[z0,z1,z2,z3,z435,z5,z6]),(0,[z0,z1,z2,z3,z436,z5,z6])],[(0,[z0,z1,z2,z3,z5,z223,z52])]],
   [[(0,[z84,z0,z12,z2,z3,z5,z6]),(0,[z88,z75,z1,z2,z3,z5,z6])],[(0,[z97,z0,z1,z2,z3,z5,z6]),(0,[z75,z0,z1,z2,z3,z5,z214]),(0,[z9,z9,z0,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z437,z6])],[(0,[z75,z9,z0,z1,z2,z3,z5]),(0,[z48,z0,z1,z2,z134,z3,z5]),(0,[z0,z1,z2,z3,z5,z73,z6]),(0,[z0,z1,z2,z3,z5,z26,z438])],[(0,[z84,z48,z0,z1,z2,z3,z5]),(0,[z0,z1,z2,z439,z3,z5,z6]),(1,[z0,z1,z2,z3,z128,z6]),(0,[z48,z0,z1,z2,z3,z5,z157]),(0,[z0,z1,z2,z3,z5,z6,z172]),(1,[z0,z1,z2,z3,z5,z26])],[(1,[z0,z1,z2,z3,z428,z6])],[(0,[z0,z1,z2,z3,z5,z6,z180]),(0,[z0,z1,z2,z3,z343,z191,z6]),(0,[z0,z1,z2,z3,z5,z440,z6]),(0,[z0,z20,z1,z2,z213,z3,z6])],[(0,[z0,z1,z2,z3,z441,z5,z6])],[(0,[z207,z48,z0,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z442,z6]),(0,[z0,z316,z1,z2,z3,z5,z53]),(0,[z443,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z444,z6])],[(0,[z0,z198,z1,z2,z3,z5,z14]),(0,[z0,z1,z2,z3,z5,z13,z53])],[(0,[z0,z103,z1,z2,z50,z5,z6]),(0,[z0,z1,z2,z3,z170,z5,z53]),(0,[z0,z1,z2,z3,z5,z445,z6])],[(0,[z178,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z183]),(0,[z0,z446,z1,z2,z3,z5,z6]),(0,[z0,z49,z1,z2,z3,z147,z6]),(0,[z0,z38,z1,z2,z3,z5,z14]),(0,[z0,z1,z2,z3,z5,z26,z26])],[(0,[z0,z1,z2,z3,z5,z247,z53]),(0,[z0,z1,z2,z213,z3,z5,z53])],[(1,[z0,z1,z2,z3,z5,z447]),(0,[z0,z1,z2,z448,z3,z5,z6]),(0,[z62,z0,z1,z2,z3,z5,z14])],[],[(0,[z0,z1,z12,z2,z3,z5,z14]),(0,[z48,z0,z1,z2,z3,z42,z5]),(0,[z0,z1,z2,z3,z5,z53,z449]),(0,[z0,z1,z2,z3,z5,z450,z6])],[(0,[z84,z0,z1,z2,z3,z5,z388]),(0,[z0,z1,z2,z134,z3,z5,z26]),(0,[z0,z1,z2,z213,z3,z170,z6])]],
   [[(0,[z0,z1,z2,z3,z451,z5,z6]),(0,[z452,z0,z1,z2,z3,z5,z6])],[(1,[z48,z0,z1,z2,z3,z5]),(0,[z0,z1,z67,z2,z3,z5,z52]),(0,[z0,z453,z1,z2,z3,z5,z6])],[(0,[z0,z1,z2,z3,z5,z152,z52]),(0,[z0,z454,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z170,z13,z6]),(0,[z0,z1,z2,z3,z5,z110,z6])],[(0,[z0,z1,z2,z3,z191,z5,z52])],[(0,[z0,z455,z1,z2,z3,z5,z6]),(0,[z456,z0,z1,z2,z3,z5,z6]),(0,[z0,z198,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z457,z6]),(0,[z0,z16,z1,z2,z3,z5,z43]),(0,[z0,z1,z2,z10,z3,z5,z26]),(0,[z0,z1,z2,z3,z5,z6,z458])],[(0,[z459,z0,z1,z2,z3,z5,z6]),(0,[z158,z0,z1,z2,z3,z5,z6]),(0,[z59,z0,z1,z2,z3,z5,z52]),(0,[z460,z9,z0,z1,z2,z3,z5]),(0,[z0,z1,z2,z461,z3,z5,z6])],[(0,[z54,z0,z1,z2,z3,z5,z53]),(0,[z462,z0,z1,z2,z3,z5,z6])],[(0,[z9,z0,z1,z2,z3,z33,z6]),(0,[z48,z0,z1,z2,z10,z3,z5]),(0,[z0,z1,z2,z3,z5,z463,z6]),(0,[z0,z1,z2,z3,z123,z14,z6])],[(0,[z62,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z433,z6]),(0,[z0,z1,z2,z30,z3,z5,z26])],[(0,[z54,z0,z1,z121,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z464,z6]),(0,[z9,z0,z1,z2,z3,z5,z6]),(0,[z0,z465,z1,z2,z3,z5,z6])],[(0,[z0,z206,z1,z2,z3,z5,z6]),(0,[z0,z1,z466,z2,z3,z5,z6])],[(0,[z0,z1,z2,z467,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z468,z6])],[(0,[z0,z85,z1,z2,z3,z5,z422]),(0,[z0,z1,z2,z3,z42,z5,z26]),(0,[z0,z1,z2,z3,z51,z152,z6]),(1,[z0,z1,z2,z3,z5,z469]),(0,[z0,z1,z2,z3,z5,z470,z6]),(0,[z0,z1,z2,z30,z3,z5,z285])],[(0,[z0,z1,z2,z212,z3,z5,z6]),(0,[z0,z49,z1,z2,z3,z51,z6]),(0,[z0,z1,z2,z3,z47,z5,z26]),(0,[z0,z66,z1,z2,z3,z5,z64])],[(1,[z97,z1,z58,z3,z5,z6]),(0,[z48,z0,z1,z58,z2,z3,z5]),(0,[z176,z0,z1,z2,z3,z5,z6]),(1,[z75,z1,z2,z3,z152,z6]),(0,[z0,z66,z1,z2,z3,z5,z14])],[(0,[z84,z0,z1,z2,z3,z5,z53]),(0,[z203,z88,z0,z1,z2,z3,z5]),(1,[z207,z0,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z50,z5,z26]),(0,[z0,z1,z2,z3,z5,z471,z6]),(0,[z0,z1,z2,z3,z5,z52,z472]),(0,[z0,z1,z2,z3,z473,z5,z6]),(1,[z0,z1,z2,z3,z5,z474])]],
   [[(0,[z48,z97,z0,z1,z2,z3,z5])],[(0,[z0,z1,z2,z3,z475,z5,z6])],[(0,[z0,z1,z476,z2,z3,z5,z6]),(0,[z0,z477,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z51,z5,z14]),(0,[z0,z1,z2,z3,z174,z5,z6]),(0,[z0,z1,z2,z3,z5,z14,z202])],[(0,[z48,z0,z104,z1,z2,z3,z5]),(0,[z48,z0,z1,z2,z3,z5,z13])],[(0,[z0,z1,z2,z3,z5,z478,z6]),(0,[z192,z0,z1,z2,z42,z5,z6])],[(0,[z0,z103,z1,z2,z3,z5,z52]),(0,[z0,z1,z2,z3,z5,z367,z6]),(0,[z479,z0,z1,z2,z3,z5,z6])],[(0,[z0,z104,z1,z2,z3,z5,z26]),(0,[z0,z1,z67,z3,z5,z29,z6]),(1,[z0,z1,z2,z3,z14,z26])],[(0,[z378,z0,z1,z2,z3,z5,z6]),(0,[z480,z9,z0,z1,z2,z3,z5])],[(0,[z0,z1,z2,z3,z481,z5,z6]),(0,[z482,z0,z1,z2,z3,z5,z6])],[(0,[z59,z1,z2,z60,z3,z5,z6]),(0,[z483,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z69,z2,z3,z5,z14]),(0,[z0,z1,z2,z484,z3,z5,z6])],[(0,[z9,z0,z1,z2,z3,z5,z29])],[(0,[z0,z272,z1,z2,z3,z5,z6]),(0,[z0,z1,z485,z2,z3,z5,z6]),(0,[z0,z486,z1,z2,z3,z5,z6]),(0,[z48,z0,z1,z2,z3,z313,z5]),(0,[z25,z0,z1,z2,z3,z5,z14]),(0,[z0,z66,z1,z2,z30,z5,z6])],[(0,[z0,z1,z2,z487,z3,z5,z6]),(0,[z0,z1,z2,z488,z3,z5,z6]),(0,[z0,z1,z24,z2,z3,z5,z53]),(0,[z0,z1,z10,z3,z191,z5,z6]),(0,[z0,z1,z489,z2,z3,z5,z6])],[(1,[z0,z1,z2,z3,z5,z53]),(0,[z0,z1,z2,z3,z490,z5,z6])],[(0,[z0,z1,z2,z3,z51,z5,z6])],[(0,[z0,z374,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z335]),(0,[z0,z1,z2,z3,z5,z6,z202])]],
   [[(0,[z0,z72,z1,z2,z5,z110,z6])],[(0,[z0,z1,z2,z81,z3,z5,z6])],[(1,[z0,z1,z2,z3,z5,z157]),(0,[z0,z491,z1,z2,z3,z5,z6]),(0,[z0,z492,z1,z2,z3,z5,z6])],[(0,[z365,z151,z0,z1,z2,z3,z5]),(0,[z75,z0,z49,z1,z2,z3,z6]),(0,[z9,z0,z1,z2,z3,z5,z147]),(0,[z9,z0,z1,z2,z3,z191,z5]),(0,[z0,z1,z2,z3,z5,z434,z14])],[(0,[z493,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z494,z5,z6]),(0,[z0,z1,z2,z3,z51,z89,z6])],[(0,[z0,z1,z69,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z93,z6]),(0,[z0,z103,z1,z2,z3,z5,z398])],[(0,[z0,z92,z1,z2,z3,z5,z14]),(1,[z0,z198,z2,z3,z5,z53]),(1,[z0,z66,z1,z2,z5,z285])],[(0,[z25,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z288,z6]),(0,[z0,z104,z1,z2,z3,z5,z52])],[(0,[z0,z1,z2,z3,z5,z6,z249]),(0,[z0,z1,z495,z2,z3,z5,z6])],[(0,[z84,z0,z1,z2,z3,z428,z6]),(0,[z0,z1,z496,z2,z3,z5,z6]),(0,[z0,z1,z2,z134,z3,z5,z53]),(0,[z0,z1,z1,z2,z3,z5,z53]),(0,[z0,z1,z2,z3,z5,z6,z409]),(0,[z0,z1,z497,z2,z3,z5,z6])],[(0,[z0,z68,z1,z2,z3,z5,z152]),(0,[z0,z20,z1,z2,z3,z5,z468])],[(0,[z0,z1,z2,z3,z5,z498,z6]),(0,[z0,z499,z1,z2,z3,z5,z6]),(0,[z0,z28,z1,z3,z5,z6,z202])],[(0,[z0,z1,z2,z3,z174,z191,z5]),(0,[z0,z1,z500,z2,z3,z5,z6])],[],[(0,[z0,z501,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z10,z3,z5,z53])],[(0,[z0,z1,z2,z3,z5,z169,z6]),(0,[z0,z1,z2,z3,z5,z502,z53]),(0,[z0,z1,z2,z3,z5,z503,z6])]],
   [[(0,[z0,z1,z2,z3,z89,z5,z52]),(0,[z9,z0,z316,z1,z2,z3,z5]),(0,[z0,z1,z2,z504,z3,z5,z6])],[(0,[z84,z0,z1,z2,z3,z5,z447]),(0,[z0,z505,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z431,z6]),(0,[z0,z506,z1,z2,z3,z5,z6]),(1,[z0,z103,z2,z50,z5,z6]),(0,[z0,z20,z1,z2,z3,z5,z53]),(0,[z507,z0,z1,z2,z3,z5,z6])],[(0,[z9,z0,z16,z1,z2,z3,z5]),(0,[z0,z92,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z30,z3,z5,z53])],[(0,[z192,z0,z1,z2,z3,z5,z52]),(0,[z0,z508,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z147,z52]),(0,[z0,z1,z67,z2,z3,z5,z26]),(0,[z0,z509,z1,z2,z3,z5,z6])],[(0,[z0,z1,z58,z122,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z152,z26]),(0,[z48,z1,z2,z3,z5,z314,z6]),(1,[z0,z1,z2,z3,z5,z43]),(0,[z0,z72,z1,z504,z3,z5,z6])],[(0,[z0,z1,z2,z3,z191,z5,z26])],[(0,[z0,z1,z2,z3,z42,z5,z53])],[(0,[z59,z0,z1,z2,z3,z5,z26]),(0,[z0,z1,z2,z3,z47,z5,z53]),(0,[z0,z1,z2,z3,z5,z14,z52]),(0,[z0,z1,z98,z3,z47,z5,z6])],[(0,[z0,z1,z3,z5,z29,z6,z202]),(0,[z0,z1,z2,z3,z5,z14,z510])],[(0,[z0,z1,z2,z3,z5,z407,z6]),(0,[z0,z1,z2,z511,z3,z5,z6]),(0,[z0,z1,z2,z3,z512,z5,z6]),(0,[z0,z1,z2,z3,z50,z5,z53]),(0,[z0,z1,z2,z3,z5,z389,z6]),(0,[z0,z1,z2,z3,z513,z5,z6]),(0,[z0,z20,z1,z98,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z110,z14])],[(0,[z0,z1,z58,z2,z3,z5,z41]),(0,[z25,z0,z1,z122,z3,z5,z6]),(1,[z0,z1,z2,z3,z124,z6]),(0,[z0,z20,z1,z2,z3,z13,z6]),(0,[z514,z0,z1,z2,z3,z5,z6])],[(0,[z0,z1,z515,z12,z3,z5,z6]),(1,[z0,z374,z1,z2,z5,z6]),(0,[z75,z0,z1,z2,z3,z152,z6]),(0,[z0,z1,z2,z3,z5,z516,z6]),(0,[z0,z517,z1,z2,z3,z5,z6])],[(0,[z0,z1,z2,z3,z5,z518,z6]),(0,[z0,z1,z2,z519,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z520,z6]),(0,[z0,z1,z521,z2,z3,z5,z6])],[],[(0,[z0,z1,z2,z3,z5,z522,z6]),(0,[z0,z1,z2,z3,z5,z6,z298])],[(0,[z9,z0,z1,z2,z3,z5,z64]),(0,[z0,z1,z2,z3,z5,z433,z14])]],
   [[(0,[z0,z1,z2,z3,z523,z5,z6]),(0,[z9,z0,z1,z2,z3,z5,z14]),(0,[z0,z1,z524,z2,z3,z5,z6]),(0,[z0,z1,z2,z525,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z526])],[(0,[z75,z0,z1,z2,z3,z5,z14]),(1,[z88,z1,z2,z3,z89,z6]),(0,[z0,z1,z2,z3,z5,z527,z6]),(1,[z0,z1,z2,z3,z52,z27]),(0,[z0,z1,z2,z3,z5,z528,z6])],[(0,[z0,z1,z194,z2,z3,z5,z6]),(0,[z0,z529,z1,z2,z3,z5,z6])],[(0,[z0,z1,z2,z530,z3,z5,z6]),(0,[z25,z0,z1,z69,z3,z5,z6]),(0,[z0,z1,z2,z531,z3,z5,z6]),(0,[z0,z1,z98,z2,z3,z47,z6])],[(0,[z88,z0,z49,z1,z2,z3,z6]),(0,[z0,z1,z532,z2,z3,z5,z6]),(0,[z80,z0,z1,z2,z3,z5,z53]),(0,[z0,z1,z2,z3,z5,z52,z195]),(0,[z0,z1,z2,z533,z3,z5,z6])],[(0,[z0,z92,z1,z122,z3,z5,z6]),(0,[z0,z1,z2,z3,z170,z5,z95]),(0,[z0,z1,z2,z3,z534,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z510])],[(0,[z0,z1,z2,z3,z535,z5,z6]),(0,[z0,z1,z2,z3,z5,z536,z6]),(0,[z0,z103,z1,z2,z134,z5,z6]),(0,[z0,z1,z2,z3,z537,z5,z6]),(1,[z0,z197,z1,z2,z3,z5]),(0,[z0,z538,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z5,z26])],[(0,[z0,z85,z1,z2,z3,z5,z6]),(0,[z0,z103,z1,z2,z3,z5,z26]),(0,[z0,z184,z1,z2,z3,z5,z26]),(1,[z0,z1,z2,z3,z5,z57])],[(0,[z539,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z51,z5,z91]),(0,[z0,z1,z98,z24,z3,z5,z6])],[(0,[z540,z0,z1,z2,z3,z5,z6]),(0,[z541,z0,z1,z2,z3,z5,z6])],[(1,[z192,z1,z2,z42,z5,z6]),(0,[z0,z1,z2,z415,z3,z5,z6]),(0,[z0,z1,z2,z542,z3,z5,z6])],[(0,[z0,z126,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z543,z6])],[(0,[z0,z544,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z545,z6]),(0,[z0,z2,z134,z3,z50,z5,z6]),(0,[z0,z1,z2,z3,z546,z5,z6])],[(0,[z0,z1,z2,z3,z547,z5,z6]),(0,[z75,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z14,z255])],[(0,[z0,z1,z2,z3,z548,z5,z6]),(0,[z0,z92,z1,z69,z3,z5,z6])],[(0,[z0,z1,z2,z549,z3,z5,z6])]],
   [[(0,[z550,z0,z1,z2,z3,z5,z6])],[],[(0,[z551,z0,z1,z2,z3,z5,z6]),(0,[z552,z0,z1,z2,z3,z5,z6])],[(0,[z75,z0,z1,z2,z3,z89,z6]),(1,[z0,z1,z2,z3,z5,z553])],[(0,[z9,z0,z49,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z6,z398]),(0,[z0,z1,z2,z3,z5,z554,z6])],[(0,[z0,z555,z1,z2,z3,z5,z6])],[(0,[z88,z9,z0,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z6,z250]),(0,[z0,z556,z1,z2,z3,z5,z6])],[(0,[z48,z0,z28,z1,z2,z3,z5])],[(0,[z0,z1,z58,z2,z3,z5,z14]),(0,[z0,z104,z1,z2,z134,z5,z6])],[(0,[z0,z1,z2,z557,z3,z5,z6]),(1,[z0,z1,z2,z3,z5,z468])],[(0,[z0,z1,z2,z3,z5,z6,z255]),(0,[z0,z1,z2,z3,z5,z29,z26])],[(0,[z0,z558,z1,z2,z3,z5,z6])],[(0,[z88,z0,z1,z2,z3,z152,z6]),(0,[z0,z559,z1,z2,z3,z5,z6])],[(0,[z84,z0,z1,z2,z560,z5,z6]),(1,[z0,z1,z2,z3,z5,z153]),(0,[z0,z1,z2,z3,z5,z147,z433]),(0,[z0,z1,z67,z2,z3,z5,z53])],[(0,[z0,z185,z1,z2,z121,z3,z5]),(0,[z0,z1,z2,z3,z5,z152,z53]),(0,[z0,z1,z2,z3,z5,z561,z6]),(0,[z0,z1,z2,z3,z124,z52,z6]),(0,[z0,z1,z2,z3,z5,z29,z285])],[(0,[z0,z1,z98,z3,z191,z5,z6])]],
   [[(0,[z0,z1,z2,z3,z5,z562,z6]),(0,[z460,z0,z1,z2,z3,z5,z6])],[(0,[z59,z0,z1,z2,z3,z5,z53]),(0,[z48,z0,z173,z1,z2,z3,z5]),(1,[z0,z316,z2,z3,z5,z52])],[(0,[z0,z1,z2,z3,z563,z5,z6]),(0,[z0,z1,z2,z3,z89,z5,z26]),(0,[z9,z0,z1,z2,z3,z5,z33]),(0,[z0,z564,z1,z2,z3,z5,z6])],[(0,[z0,z376,z1,z12,z2,z3,z5]),(0,[z0,z1,z2,z565,z3,z5,z6]),(0,[z0,z566,z1,z2,z3,z5,z6])],[(0,[z0,z1,z58,z2,z3,z5,z6])],[(0,[z0,z1,z567,z2,z3,z5,z6]),(0,[z192,z0,z1,z2,z3,z5,z26]),(0,[z0,z1,z2,z3,z5,z147,z26]),(0,[z0,z568,z1,z2,z3,z5,z6])],[(0,[z48,z0,z1,z2,z121,z3,z5]),(0,[z0,z1,z2,z3,z5,z6,z569]),(1,[z9,z1,z2,z3,z5,z255]),(0,[z570,z0,z1,z2,z3,z5,z6])],[(0,[z9,z0,z1,z2,z60,z3,z5]),(0,[z48,z0,z1,z2,z3,z170,z5]),(0,[z0,z141,z1,z2,z3,z191,z6])],[(0,[z9,z0,z329,z1,z2,z3,z5])],[(0,[z571,z9,z0,z1,z2,z3,z5]),(0,[z572,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z53,z148]),(0,[z0,z1,z2,z3,z5,z14,z26])],[(0,[z178,z151,z0,z1,z2,z3,z5]),(1,[z9,z0,z1,z2,z3,z33]),(0,[z48,z0,z1,z2,z213,z3,z5]),(0,[z0,z1,z2,z3,z5,z6,z573])],[(1,[z0,z1,z2,z560,z5,z6]),(0,[z0,z1,z2,z60,z50,z5,z6]),(1,[z0,z1,z2,z3,z5,z148]),(0,[z0,z1,z2,z3,z5,z29,z52])],[(0,[z0,z574,z1,z12,z2,z3,z5]),(0,[z0,z575,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z51,z5,z180])],[(0,[z9,z0,z1,z2,z3,z51,z5]),(0,[z48,z0,z1,z98,z2,z3,z5]),(0,[z0,z576,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z14,z285])],[(0,[z577,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z578]),(0,[z88,z0,z1,z2,z3,z5,z6]),(0,[z48,z0,z1,z2,z3,z50,z5]),(1,[z0,z38,z1,z2,z3,z26])],[(0,[z0,z1,z98,z2,z3,z5,z52])]],
   [[(0,[z84,z151,z1,z2,z3,z5,z6]),(0,[z48,z0,z85,z1,z2,z3,z5])],[(0,[z0,z1,z2,z3,z5,z579,z6]),(1,[z54,z1,z121,z3,z5,z6]),(0,[z9,z0,z1,z2,z3,z123,z5]),(0,[z0,z103,z1,z2,z3,z5,z53]),(0,[z0,z580,z1,z2,z3,z5,z6]),(0,[z0,z355,z1,z2,z3,z5,z6])],[(0,[z0,z1,z2,z3,z5,z447,z6]),(1,[z151,z85,z2,z3,z5,z6]),(0,[z322,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z121,z3,z5,z52]),(0,[z480,z0,z1,z2,z3,z5,z6])],[(0,[z192,z48,z0,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z6,z581]),(0,[z0,z582,z1,z2,z3,z5,z6])],[(0,[z88,z0,z1,z2,z3,z89,z6]),(1,[z0,z1,z2,z3,z5,z190]),(0,[z0,z309,z1,z2,z3,z5,z6]),(1,[z0,z72,z1,z2,z110,z6])],[(0,[z0,z140,z1,z12,z2,z5,z6]),(0,[z0,z1,z2,z3,z23,z5,z6])],[(0,[z0,z150,z1,z12,z2,z3,z6]),(0,[z0,z1,z2,z3,z5,z105,z6]),(0,[z0,z1,z2,z3,z5,z6,z26])],[(0,[z0,z72,z1,z218,z3,z5,z6])],[(0,[z0,z1,z2,z3,z5,z314,z6]),(0,[z0,z1,z2,z3,z583,z5,z6]),(0,[z0,z1,z2,z10,z5,z110,z6]),(1,[z31,z0,z1,z2,z3,z5])],[(0,[z9,z151,z0,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z584,z5,z6]),(0,[z75,z1,z2,z3,z5,z152,z6])],[(0,[z0,z1,z2,z3,z5,z6,z285])],[(0,[z48,z0,z1,z12,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z14,z314]),(0,[z0,z1,z585,z2,z3,z5,z6]),(1,[z0,z1,z504,z3,z5,z6])],[(0,[z0,z1,z2,z3,z3,z5,z6]),(0,[z9,z0,z1,z2,z30,z3,z5]),(0,[z0,z1,z2,z336,z3,z5,z52])],[(0,[z0,z1,z586,z2,z3,z5,z6]),(0,[z0,z316,z2,z3,z5,z52,z6]),(1,[z0,z1,z24,z10,z5,z6])],[(0,[z0,z85,z1,z2,z3,z5,z14]),(0,[z0,z587,z1,z2,z3,z5,z6]),(0,[z0,z588,z1,z2,z3,z5,z6])],[]],
   [[],[(0,[z0,z1,z2,z3,z123,z5,z52])],[(0,[z0,z1,z2,z3,z5,z6,z286]),(0,[z0,z589,z1,z2,z3,z5,z6])],[(0,[z0,z104,z1,z2,z3,z5,z53]),(0,[z0,z1,z2,z3,z5,z6,z590])],[(0,[z0,z591,z1,z2,z3,z5,z6]),(0,[z9,z0,z1,z2,z3,z89,z5]),(0,[z0,z592,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z593,z5,z6])],[(0,[z151,z0,z1,z2,z3,z5,z52]),(0,[z0,z1,z2,z3,z5,z594,z6]),(0,[z48,z0,z198,z1,z2,z3,z5]),(0,[z0,z1,z3,z191,z5,z13,z6])],[(0,[z0,z1,z2,z595,z3,z5,z6]),(1,[z9,z0,z1,z2,z3,z5])],[(0,[z0,z1,z2,z60,z3,z5,z52]),(1,[z0,z28,z1,z3,z5,z202]),(0,[z0,z1,z2,z3,z5,z64,z6])],[(0,[z0,z1,z2,z3,z5,z553,z6]),(0,[z0,z1,z596,z2,z3,z5,z6])],[(0,[z0,z597,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z598,z3,z5,z6]),(0,[z0,z384,z1,z2,z3,z5,z6])],[(1,[z0,z1,z515,z3,z5,z6]),(0,[z599,z0,z1,z2,z3,z5,z6]),(1,[z0,z1,z2,z3,z5,z221]),(0,[z0,z1,z600,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z601,z6])],[(0,[z0,z602,z1,z2,z3,z5,z6])],[(0,[z0,z1,z2,z3,z89,z5,z53]),(1,[z0,z92,z69,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z603])],[(1,[z11,z0,z1,z3,z5,z6]),(1,[z0,z1,z2,z3,z5,z187])],[(1,[z0,z272,z1,z2,z3,z6]),(0,[z0,z1,z2,z3,z5,z604,z6]),(0,[z0,z1,z2,z3,z5,z605,z6]),(0,[z0,z72,z1,z2,z3,z5,z14])],[(0,[z192,z0,z1,z2,z3,z5,z53]),(0,[z0,z1,z2,z3,z5,z147,z53]),(0,[z0,z1,z2,z3,z606,z5,z6])]],
   [[(0,[z0,z1,z2,z3,z5,z6,z388]),(0,[z97,z0,z92,z1,z3,z5,z6]),(0,[z607,z0,z1,z2,z3,z5,z6]),(0,[z608,z0,z1,z2,z3,z5,z6]),(0,[z0,z609,z1,z2,z3,z5,z6])],[(0,[z0,z1,z2,z3,z5,z610,z6])],[(0,[z0,z1,z2,z3,z5,z611,z6]),(0,[z0,z1,z2,z3,z89,z6,z26]),(0,[z48,z0,z1,z2,z267,z3,z5]),(0,[z0,z248,z1,z2,z3,z5,z6])],[(0,[z97,z0,z1,z58,z3,z5,z6]),(0,[z0,z1,z2,z3,z343,z5,z6])],[(0,[z0,z173,z1,z2,z3,z123,z6]),(0,[z0,z1,z2,z3,z5,z52,z27])],[(0,[z0,z1,z156,z2,z121,z3,z5])],[(0,[z0,z1,z2,z2,z3,z5,z6]),(0,[z0,z612,z1,z2,z3,z5,z6]),(0,[z0,z49,z1,z2,z3,z5,z335]),(0,[z0,z371,z1,z2,z3,z5,z52]),(1,[z0,z1,z98,z3,z47,z6])],[(0,[z613,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z614,z6])],[(0,[z0,z1,z2,z3,z5,z64,z29])],[(0,[z0,z615,z1,z2,z3,z5,z6])],[(0,[z0,z376,z1,z2,z3,z5,z6]),(0,[z0,z85,z1,z2,z3,z5,z183]),(0,[z59,z0,z104,z1,z2,z5,z6]),(0,[z48,z9,z0,z1,z2,z3,z5]),(0,[z0,z1,z2,z616,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z404]),(0,[z0,z72,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z474,z26])],[(0,[z0,z1,z617,z2,z3,z5,z6]),(0,[z0,z618,z1,z2,z3,z5,z6])],[(0,[z619,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z620,z2,z3,z5,z6]),(0,[z9,z0,z1,z69,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z621,z6]),(0,[z0,z1,z2,z3,z5,z6,z622])],[(0,[z0,z1,z2,z122,z3,z5,z14]),(0,[z0,z623,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z624,z5,z6]),(0,[z0,z1,z2,z3,z5,z160,z6])],[(0,[z625,z0,z1,z2,z3,z5,z6])],[]],
   [[(0,[z0,z1,z2,z3,z5,z626,z6])],[(0,[z0,z173,z1,z2,z3,z5,z6]),(0,[z0,z198,z1,z2,z3,z5,z52]),(0,[z0,z1,z98,z2,z3,z5,z26])],[(0,[z9,z0,z103,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z191,z5,z53]),(1,[z0,z1,z2,z3,z188,z6]),(0,[z0,z28,z1,z2,z3,z5,z6])],[(0,[z0,z574,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z627]),(0,[z628,z0,z1,z2,z3,z5,z6]),(0,[z0,z38,z1,z2,z3,z5,z52])],[(0,[z0,z629,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z121,z3,z5,z26]),(0,[z9,z0,z1,z280,z2,z3,z5]),(0,[z0,z198,z316,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z630,z5,z6]),(0,[z0,z1,z2,z3,z631,z5,z6])],[(0,[z88,z0,z1,z2,z3,z5,z14]),(0,[z62,z0,z1,z2,z3,z5,z52])],[(1,[z0,z1,z2,z3,z5,z422]),(0,[z632,z0,z1,z2,z3,z5,z6]),(0,[z0,z633,z1,z2,z3,z5,z6])],[(0,[z0,z1,z12,z2,z3,z5,z52])],[(0,[z0,z1,z2,z634,z3,z5,z6])],[(0,[z0,z1,z2,z3,z5,z6,z635]),(0,[z0,z1,z2,z122,z3,z5,z6]),(0,[z636,z0,z1,z2,z3,z5,z6])],[(0,[z0,z185,z1,z2,z3,z5,z6]),(0,[z9,z0,z66,z1,z2,z3,z5]),(0,[z637,z0,z1,z2,z3,z5,z6])],[(1,[z0,z1,z2,z3,z5,z527])],[(0,[z312,z0,z1,z2,z3,z5,z6]),(0,[z9,z0,z1,z2,z3,z5,z110]),(0,[z0,z1,z2,z3,z299,z5,z6]),(1,[z0,z1,z2,z3,z5,z95]),(0,[z0,z1,z2,z3,z5,z638,z6])],[(0,[z0,z1,z2,z3,z5,z6,z342]),(0,[z0,z639,z1,z2,z3,z5,z6]),(0,[z640,z0,z1,z2,z3,z5,z6])],[(0,[z0,z173,z1,z2,z3,z5,z527]),(0,[z0,z49,z1,z2,z3,z5,z367])],[(0,[z0,z1,z2,z3,z5,z52,z6]),(0,[z0,z316,z1,z2,z3,z5,z14]),(0,[z0,z1,z2,z3,z641,z5,z6])]],
   [[(0,[z0,z642,z1,z2,z3,z5,z6])],[(0,[z0,z1,z2,z3,z643,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z438]),(0,[z0,z1,z2,z3,z644,z5,z6]),(0,[z0,z1,z2,z3,z170,z5,z333]),(0,[z0,z1,z2,z3,z170,z5,z14])],[(1,[z365,z0,z1,z2,z3,z5]),(0,[z54,z9,z0,z1,z2,z3,z5]),(0,[z48,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z645,z6]),(0,[z0,z1,z2,z646,z3,z5,z14])],[(0,[z0,z1,z222,z2,z3,z5,z6]),(0,[z0,z1,z2,z213,z3,z5,z14]),(0,[z0,z1,z2,z3,z123,z5,z26])],[(0,[z0,z647,z1,z2,z3,z5,z6]),(0,[z0,z69,z2,z122,z3,z5,z6])],[(0,[z0,z1,z2,z3,z5,z328,z6]),(0,[z648,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z649,z5,z6]),(0,[z0,z16,z1,z2,z3,z188,z6]),(0,[z0,z1,z650,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z26,z148]),(1,[z136,z0,z1,z2,z3,z5])],[(0,[z651,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z652,z5,z6]),(0,[z653,z0,z1,z2,z3,z5,z6]),(0,[z654,z0,z1,z2,z3,z5,z6])],[(0,[z655,z0,z1,z2,z3,z5,z6]),(0,[z151,z0,z1,z2,z3,z5,z26]),(0,[z0,z1,z2,z656,z3,z5,z6]),(0,[z0,z66,z1,z2,z3,z5,z52]),(0,[z0,z1,z387,z2,z3,z5,z6])],[],[(0,[z0,z1,z2,z60,z3,z5,z26]),(0,[z0,z1,z2,z657,z3,z5,z6])],[(0,[z0,z658,z1,z2,z3,z5,z6])],[(0,[z84,z9,z0,z1,z2,z3,z5]),(0,[z659,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z660,z3,z5,z6]),(0,[z0,z49,z1,z2,z3,z5,z52]),(0,[z0,z316,z1,z2,z3,z5,z6])],[(0,[z9,z0,z1,z2,z3,z5,z255]),(0,[z0,z1,z2,z3,z5,z13,z6])],[(0,[z0,z1,z2,z3,z5,z91,z6]),(1,[z0,z1,z2,z3,z5,z125]),(0,[z0,z1,z2,z3,z170,z5,z6]),(0,[z0,z1,z2,z213,z170,z5,z6])],[(0,[z0,z1,z2,z3,z89,z5,z469]),(1,[z0,z1,z218,z3,z5,z6]),(0,[z0,z1,z2,z396,z3,z5,z6]),(0,[z0,z1,z2,z646,z3,z5,z6])],[(0,[z661,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z213,z3,z5,z6])]],
   [[(0,[z97,z0,z1,z2,z3,z5,z26]),(0,[z421,z48,z0,z1,z2,z3,z5]),(0,[z0,z173,z1,z2,z3,z147,z6])],[(0,[z0,z1,z2,z3,z5,z41,z6]),(0,[z234,z0,z1,z2,z3,z5,z6]),(1,[z0,z1,z2,z557,z5,z6]),(0,[z0,z662,z1,z2,z3,z5,z6])],[(0,[z151,z0,z12,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z89,z5,z553]),(0,[z0,z141,z1,z2,z3,z5,z6])],[(0,[z48,z0,z1,z2,z3,z5,z29])],[(0,[z571,z0,z1,z2,z3,z5,z6]),(0,[z9,z0,z1,z2,z3,z5,z202]),(0,[z0,z1,z2,z3,z5,z6,z472])],[(0,[z0,z1,z2,z42,z50,z5,z6]),(0,[z0,z1,z2,z663,z3,z5,z6])],[(0,[z0,z664,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z449]),(0,[z0,z1,z2,z3,z5,z665,z6]),(0,[z0,z1,z2,z3,z315,z5,z53]),(1,[z0,z1,z2,z3,z5,z27])],[(0,[z0,z1,z69,z58,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z29,z53])],[(0,[z192,z0,z104,z1,z2,z5,z6]),(1,[z0,z1,z2,z3,z5,z214]),(0,[z0,z2,z3,z51,z5,z147,z6]),(1,[z0,z1,z2,z3,z123,z14])],[],[(0,[z54,z0,z1,z2,z3,z5,z6])],[(0,[z0,z1,z2,z3,z666,z5,z6]),(0,[z667,z0,z1,z2,z3,z5,z6])],[(0,[z48,z0,z1,z2,z3,z5,z147]),(0,[z48,z0,z1,z2,z3,z191,z5]),(0,[z668,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z669]),(0,[z0,z1,z2,z3,z670,z5,z6])],[(0,[z0,z671,z1,z2,z3,z5,z6]),(0,[z0,z672,z1,z2,z3,z5,z6])],[(0,[z0,z1,z2,z121,z3,z5,z53])],[(0,[z0,z1,z2,z673,z3,z5,z6])]],
   [[(0,[z0,z71,z1,z2,z3,z42,z5]),(0,[z0,z1,z674,z2,z3,z5,z6])],[(0,[z0,z1,z295,z2,z3,z5,z6]),(0,[z97,z0,z1,z2,z3,z5,z52]),(0,[z0,z1,z2,z3,z5,z14,z675])],[(0,[z0,z1,z2,z3,z5,z6,z469]),(0,[z0,z1,z98,z2,z213,z3,z6])],[(0,[z365,z48,z0,z1,z2,z3,z5]),(0,[z0,z173,z1,z2,z3,z51,z6]),(0,[z0,z198,z1,z2,z3,z5,z26])],[(0,[z0,z1,z2,z676,z3,z5,z6]),(0,[z0,z1,z24,z2,z3,z5,z14])],[(0,[z0,z1,z2,z3,z32,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z677]),(0,[z0,z20,z1,z2,z557,z5,z6]),(1,[z0,z1,z2,z3,z5,z333]),(1,[z0,z1,z2,z3,z5,z14]),(0,[z0,z38,z1,z2,z3,z5,z26]),(0,[z0,z1,z2,z3,z5,z6,z474])],[(0,[z1,z2,z3,z89,z5,z152,z6]),(0,[z0,z1,z2,z3,z5,z14,z53])],[(0,[z0,z1,z2,z3,z678,z5,z6]),(0,[z207,z0,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z679,z5,z6]),(0,[z62,z0,z1,z2,z3,z5,z26])],[(0,[z0,z173,z1,z2,z3,z5,z14]),(0,[z0,z1,z2,z3,z44,z5,z6])],[(0,[z0,z1,z12,z2,z3,z5,z26]),(0,[z0,z1,z2,z200,z3,z5,z6]),(0,[z48,z0,z316,z1,z2,z3,z5]),(0,[z0,z28,z1,z2,z3,z5,z14]),(0,[z0,z680,z1,z2,z3,z5,z6])],[(1,[z0,z574,z1,z2,z3,z5]),(0,[z0,z1,z681,z2,z3,z5,z6]),(0,[z178,z0,z1,z2,z3,z5,z52])],[(0,[z48,z0,z16,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z6,z502])],[(0,[z9,z0,z1,z2,z3,z5,z285]),(0,[z0,z1,z2,z682,z3,z5,z6])],[(0,[z0,z1,z2,z3,z5,z683,z6]),(0,[z0,z1,z2,z3,z684,z5,z6])],[(0,[z0,z685,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z675])],[(0,[z0,z1,z2,z3,z686,z5,z6]),(1,[z0,z1,z2,z3,z33,z6])]],
   [[(0,[z0,z1,z2,z3,z687,z5,z6]),(0,[z0,z1,z24,z2,z3,z5,z6]),(0,[z636,z0,z1,z2,z3,z5,z14])],[(1,[z0,z1,z2,z3,z5,z6]),(0,[z151,z0,z1,z2,z3,z5,z53]),(0,[z0,z1,z2,z3,z152,z6,z26])],[(0,[z0,z1,z2,z3,z688,z5,z6]),(0,[z0,z1,z2,z3,z5,z110,z52]),(0,[z0,z1,z2,z689,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z690,z6])],[(0,[z0,z1,z2,z560,z3,z5,z6]),(0,[z0,z1,z2,z691,z3,z5,z6]),(0,[z0,z1,z2,z60,z3,z5,z53]),(0,[z0,z1,z2,z3,z5,z692,z6]),(0,[z0,z383,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z6,z53]),(0,[z0,z1,z2,z3,z124,z5,z6])],[(0,[z0,z1,z2,z3,z693,z5,z6]),(0,[z0,z1,z2,z694,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z285,z26])],[(0,[z62,z48,z0,z1,z2,z3,z5]),(1,[z0,z173,z2,z3,z147,z6])],[(0,[z0,z1,z2,z3,z5,z695,z6]),(1,[z0,z20,z1,z3,z13,z6])],[(0,[z0,z1,z2,z3,z696,z5,z6]),(1,[z0,z1,z2,z3,z5,z431]),(0,[z697,z0,z1,z2,z3,z5,z6])],[(0,[z48,z0,z1,z2,z3,z5,z64]),(0,[z0,z1,z2,z3,z5,z433,z52]),(0,[z0,z16,z1,z2,z3,z5,z14])],[(0,[z0,z1,z515,z2,z3,z5,z6]),(0,[z9,z0,z1,z2,z3,z5,z52]),(0,[z48,z0,z1,z2,z3,z5,z14]),(0,[z0,z1,z2,z3,z5,z545,z52]),(0,[z0,z20,z1,z2,z3,z5,z14]),(0,[z0,z66,z1,z2,z3,z5,z26])],[(0,[z9,z0,z1,z2,z3,z5,z314])],[(0,[z698,z0,z1,z2,z3,z5,z6])],[(0,[z0,z1,z2,z699,z3,z5,z6]),(0,[z0,z700,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z701,z3,z5,z6])],[(0,[z0,z1,z1,z2,z3,z5,z6]),(0,[z97,z0,z1,z121,z3,z5,z6]),(0,[z9,z0,z1,z228,z2,z3,z5]),(0,[z0,z1,z2,z134,z3,z5,z6]),(0,[z0,z1,z2,z3,z702,z5,z6]),(0,[z0,z49,z1,z2,z3,z5,z26]),(0,[z0,z66,z1,z2,z3,z5,z285])],[(0,[z0,z703,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z704,z6]),(0,[z0,z1,z2,z3,z5,z6,z705])],[(1,[z48,z9,z1,z2,z3,z5]),(0,[z9,z0,z1,z2,z3,z47,z5]),(0,[z0,z1,z706,z2,z3,z5,z6]),(0,[z365,z0,z1,z2,z3,z5,z53])]]]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkB : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z1,z2,z3,z5,z707]),(0,[z0,z1,z2,z3,z5,z708]),(0,[z0,z16,z1,z343,z191,z6]),(0,[z0,z1,z2,z44,z5,z26])],[(0,[z0,z1,z2,z3,z5,z388]),(0,[z0,z150,z374,z1,z2,z6]),(0,[z0,z1,z2,z3,z5,z389])],[(0,[z97,z1,z58,z3,z5,z6]),(0,[z0,z709,z2,z3,z5,z6]),(0,[z378,z0,z1,z2,z3,z33]),(0,[z0,z1,z2,z3,z5,z710])],[(0,[z0,z1,z2,z3,z5,z711]),(0,[z48,z1,z2,z3,z5,z314]),(0,[z0,z712,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z713]),(1,[z0,z1,z191,z188,z6])],[(0,[z0,z1,z2,z3,z714,z26]),(0,[z9,z0,z1,z2,z3,z715])],[(0,[z0,z1,z2,z3,z42,z33]),(0,[z48,z0,z716,z1,z2,z3]),(0,[z0,z1,z2,z3,z717,z52])],[(0,[z0,z1,z2,z3,z718,z6]),(0,[z9,z0,z719,z2,z3,z5]),(0,[z571,z0,z1,z2,z37,z5]),(0,[z1,z2,z3,z5,z720,z255]),(0,[z9,z1,z2,z3,z5,z437]),(0,[z48,z0,z1,z2,z721,z5]),(0,[z0,z16,z1,z191,z230,z6]),(0,[z0,z529,z1,z3,z5,z202])],[(0,[z59,z1,z2,z60,z5,z26]),(0,[z0,z1,z2,z3,z5,z722]),(0,[z0,z1,z2,z723,z3,z5])],[(0,[z75,z1,z2,z3,z724,z6]),(0,[z0,z1,z2,z3,z5,z725])],[(0,[z0,z1,z2,z3,z5,z726]),(0,[z0,z1,z2,z3,z5,z727]),(0,[z203,z0,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z728,z5]),(0,[z0,z1,z2,z3,z89,z474]),(0,[z0,z1,z2,z3,z27,z26]),(0,[z0,z1,z98,z3,z47,z53])],[(0,[z0,z1,z2,z3,z5,z729]),(0,[z0,z1,z2,z730,z3,z5]),(0,[z0,z1,z2,z3,z14,z26]),(0,[z636,z0,z1,z3,z5,z675])],[(0,[z0,z1,z2,z3,z5,z731]),(0,[z0,z1,z2,z3,z188,z732]),(0,[z0,z1,z2,z3,z5,z404])],[(0,[z80,z0,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z733]),(0,[z0,z1,z2,z3,z236,z26]),(0,[z0,z1,z2,z3,z5,z734])],[(1,[z735,z2,z3,z5,z6]),(0,[z0,z68,z1,z2,z3,z26]),(0,[z0,z1,z2,z3,z5,z736]),(0,[z1,z2,z3,z737,z5,z6]),(0,[z0,z206,z1,z2,z3,z148]),(0,[z0,z1,z2,z3,z64,z27])],[(0,[z0,z1,z2,z32,z5,z52]),(0,[z0,z1,z2,z10,z3,z33]),(0,[z0,z16,z1,z191,z5,z52])],[(0,[z9,z0,z150,z1,z2,z3]),(0,[z0,z1,z2,z3,z5,z738]),(0,[z1,z2,z739,z42,z5,z6]),(0,[z740,z0,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z741]),(0,[z0,z1,z2,z3,z5,z742]),(0,[z0,z1,z1,z2,z3,z27]),(0,[z0,z1,z2,z3,z743,z27])]],
   [[(0,[z0,z1,z2,z3,z5,z744]),(0,[z0,z2,z701,z3,z5,z53]),(0,[z745,z0,z1,z2,z3,z5]),(0,[z0,z20,z1,z3,z13,z404])],[(0,[z0,z1,z2,z3,z5,z53]),(0,[z0,z1,z2,z3,z407,z14]),(0,[z84,z12,z2,z3,z5,z52]),(0,[z0,z746,z1,z2,z3,z5]),(0,[z0,z747,z1,z242,z2,z3]),(0,[z0,z1,z2,z748,z5,z52])],[(0,[z0,z76,z1,z2,z3,z26]),(0,[z0,z92,z1,z2,z3,z33]),(0,[z0,z749,z1,z2,z3,z5]),(0,[z0,z1,z98,z3,z750,z6]),(0,[z0,z1,z2,z3,z5,z751])],[(0,[z0,z752,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z124,z27]),(0,[z0,z1,z2,z3,z5,z753])],[(0,[z48,z151,z85,z2,z3,z5]),(0,[z0,z1,z754,z2,z3,z5])],[(0,[z0,z1,z2,z3,z755,z6]),(0,[z0,z1,z58,z2,z3,z33]),(0,[z0,z1,z2,z3,z188,z53])],[(0,[z0,z2,z3,z5,z52,z53])],[(0,[z0,z1,z2,z32,z5,z388]),(0,[z97,z0,z1,z2,z3,z33]),(0,[z0,z747,z1,z2,z3,z5]),(0,[z48,z1,z2,z3,z5,z622])],[(0,[z0,z198,z1,z2,z3,z27])],[(0,[z0,z1,z2,z756,z3,z5]),(0,[z0,z1,z757,z2,z3,z5]),(0,[z48,z0,z1,z2,z44,z5]),(0,[z0,z49,z2,z3,z51,z180]),(0,[z0,z1,z2,z3,z5,z758])],[(0,[z0,z574,z1,z515,z3,z5]),(0,[z0,z198,z2,z3,z5,z53]),(0,[z0,z1,z759,z3,z5,z6]),(0,[z0,z66,z1,z2,z5,z285])],[(0,[z0,z1,z2,z3,z760,z6]),(0,[z97,z1,z58,z3,z5,z41])],[(0,[z0,z1,z2,z3,z5,z761]),(0,[z0,z49,z1,z2,z3,z474])],[(0,[z0,z1,z2,z3,z5,z762])],[(0,[z0,z1,z763,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z764]),(0,[z0,z765,z1,z2,z3,z5]),(0,[z0,z228,z2,z3,z5,z52]),(0,[z0,z1,z2,z3,z128,z14]),(0,[z0,z1,z2,z3,z5,z766])],[(0,[z0,z1,z2,z3,z428,z14]),(0,[z192,z48,z1,z2,z42,z5]),(0,[z203,z88,z1,z2,z3,z89]),(0,[z9,z1,z2,z3,z5,z160]),(0,[z48,z0,z1,z2,z3,z124])]],
   [[(0,[z1,z735,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z767]),(0,[z0,z76,z2,z3,z51,z6])],[(0,[z0,z1,z2,z3,z5,z768]),(0,[z0,z1,z2,z5,z769,z285])],[(0,[z75,z615,z1,z2,z3,z6]),(0,[z0,z1,z2,z3,z53,z27]),(0,[z0,z1,z2,z30,z5,z769])],[(0,[z88,z1,z2,z3,z724,z6]),(0,[z0,z770,z1,z2,z3,z5]),(0,[z48,z1,z2,z3,z534,z5]),(0,[z0,z1,z2,z3,z160,z27]),(0,[z0,z1,z2,z3,z472,z27])],[(0,[z1,z58,z771,z3,z5,z6]),(0,[z97,z1,z129,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z772]),(0,[z0,z316,z242,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z773]),(0,[z0,z141,z1,z2,z3,z26]),(0,[z0,z1,z2,z44,z5,z404]),(0,[z0,z66,z1,z2,z400,z5]),(1,[z0,z1,z3,z5,z774])],[(0,[z0,z1,z2,z3,z428,z775]),(0,[z0,z1,z2,z3,z5,z776]),(0,[z541,z9,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z777]),(0,[z0,z778,z1,z2,z3,z5])],[(0,[z0,z1,z2,z3,z5,z779]),(0,[z0,z1,z2,z3,z14,z677]),(0,[z0,z173,z2,z3,z147,z433])],[(0,[z0,z1,z2,z3,z780,z6]),(0,[z781,z0,z1,z2,z3,z5])],[(0,[z0,z1,z2,z3,z6,z782]),(0,[z783,z0,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z43])],[(0,[z0,z735,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z784]),(0,[z48,z0,z1,z2,z3,z785]),(0,[z48,z0,z1,z2,z3,z188]),(0,[z0,z92,z69,z3,z5,z221]),(0,[z0,z1,z2,z3,z786,z5]),(0,[z0,z1,z2,z213,z787,z6]),(0,[z136,z1,z2,z3,z5,z236])],[(0,[z9,z0,z272,z1,z2,z3]),(0,[z0,z1,z2,z3,z5,z788]),(0,[z207,z0,z1,z2,z3,z33])],[(0,[z0,z1,z2,z3,z428,z6]),(0,[z151,z85,z2,z3,z5,z422]),(0,[z178,z0,z1,z2,z3,z128]),(0,[z0,z1,z2,z3,z5,z789]),(0,[z0,z1,z2,z3,z5,z790])],[(0,[z0,z1,z2,z5,z6,z791]),(0,[z0,z1,z2,z3,z5,z792]),(0,[z0,z1,z2,z3,z188,z43])],[(0,[z0,z1,z2,z3,z5,z793]),(0,[z9,z0,z1,z2,z3,z27]),(0,[z0,z1,z2,z3,z5,z794]),(0,[z795,z0,z1,z2,z3,z5]),(0,[z0,z28,z1,z2,z3,z27]),(0,[z0,z1,z2,z557,z5,z468]),(0,[z796,z0,z1,z2,z3,z5])],[(0,[z0,z1,z2,z3,z5,z797]),(0,[z0,z1,z2,z3,z5,z714]),(0,[z1,z2,z3,z5,z314,z720]),(0,[z0,z1,z2,z3,z5,z798]),(0,[z0,z1,z2,z3,z124,z6])],[(0,[z0,z374,z1,z2,z5,z6]),(0,[z0,z799,z1,z2,z5,z6]),(0,[z1,z2,z3,z89,z152,z26]),(0,[z0,z1,z2,z3,z5,z800]),(0,[z0,z801,z1,z3,z5,z53])]],
   [[(0,[z0,z517,z2,z3,z5,z53]),(0,[z0,z1,z2,z3,z5,z802])],[(0,[z178,z0,z1,z2,z3,z760]),(0,[z59,z1,z2,z60,z5,z53]),(0,[z0,z20,z1,z504,z3,z6])],[(0,[z0,z1,z2,z3,z5,z803]),(0,[z0,z173,z2,z3,z638,z6]),(0,[z0,z1,z2,z3,z804,z5])],[(0,[z0,z1,z2,z3,z5,z447]),(0,[z0,z1,z805,z2,z3,z5])],[(0,[z0,z1,z2,z3,z33,z13]),(1,[z0,z806,z3,z5,z6]),(0,[z0,z807,z1,z2,z3,z5])],[(0,[z0,z1,z808,z3,z5,z6]),(0,[z0,z150,z1,z2,z3,z52]),(0,[z365,z80,z1,z2,z3,z5]),(0,[z88,z1,z2,z3,z89,z6]),(0,[z0,z1,z2,z3,z33,z809]),(0,[z48,z654,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z810]),(0,[z0,z1,z2,z3,z52,z27])],[(0,[z84,z12,z231,z3,z5,z6]),(0,[z84,z12,z2,z3,z407,z6]),(0,[z0,z811,z1,z2,z3,z5])],[(0,[z0,z1,z2,z3,z5,z812]),(0,[z0,z66,z1,z2,z36,z5]),(0,[z0,z173,z1,z2,z3,z27]),(0,[z62,z0,z1,z2,z3,z27])],[(0,[z11,z9,z0,z1,z3,z5]),(0,[z0,z103,z338,z2,z5,z6]),(0,[z0,z1,z98,z3,z130,z6]),(0,[z0,z1,z504,z5,z110,z6])],[(0,[z48,z0,z1,z295,z3,z5]),(0,[z0,z1,z2,z3,z5,z813]),(0,[z0,z1,z2,z3,z5,z814]),(0,[z75,z1,z2,z3,z152,z14]),(0,[z75,z0,z1,z2,z3,z157]),(0,[z0,z2,z3,z815,z5,z6])],[(0,[z0,z1,z2,z3,z5,z816]),(0,[z0,z1,z2,z3,z123,z553]),(0,[z234,z9,z1,z2,z3,z5])],[(0,[z0,z1,z2,z3,z33,z152]),(0,[z9,z0,z1,z2,z3,z817]),(0,[z0,z716,z1,z242,z2,z3]),(0,[z0,z1,z2,z3,z124,z527]),(0,[z0,z1,z2,z3,z5,z57]),(0,[z0,z1,z2,z3,z328,z27]),(0,[z0,z1,z2,z213,z170,z52])],[(0,[z0,z1,z818,z2,z3,z5]),(0,[z0,z69,z806,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z819]),(0,[z0,z141,z1,z2,z3,z820]),(0,[z0,z1,z2,z213,z44,z6])],[(0,[z0,z1,z2,z3,z170,z27])],[(0,[z0,z1,z2,z3,z5,z821]),(0,[z192,z1,z2,z42,z5,z6]),(0,[z0,z582,z2,z3,z5,z53]),(0,[z0,z384,z1,z2,z5,z285])],[(0,[z0,z1,z2,z3,z5,z822]),(0,[z9,z59,z1,z2,z60,z5]),(0,[z0,z1,z2,z3,z5,z823]),(0,[z0,z1,z2,z3,z824,z5])]],
   [[(0,[z0,z1,z825,z3,z5,z6]),(0,[z0,z1,z2,z3,z128,z33]),(0,[z0,z2,z3,z5,z52,z57]),(0,[z0,z16,z1,z191,z5,z26])],[(0,[z0,z1,z2,z32,z428,z6]),(0,[z48,z0,z140,z1,z2,z5]),(0,[z0,z1,z2,z3,z5,z826]),(0,[z48,z0,z1,z98,z3,z47]),(0,[z0,z1,z2,z3,z5,z827]),(0,[z0,z1,z2,z3,z14,z828])],[(0,[z234,z1,z12,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z829]),(0,[z0,z1,z2,z3,z13,z27]),(0,[z0,z1,z2,z30,z475,z5])],[(0,[z84,z12,z2,z3,z5,z26]),(0,[z0,z1,z2,z3,z5,z830]),(0,[z80,z151,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z469]),(0,[z48,z0,z1,z2,z3,z343]),(0,[z0,z49,z2,z3,z51,z335]),(0,[z0,z1,z98,z2,z3,z27])],[(0,[z0,z1,z831,z3,z5,z6]),(0,[z0,z832,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z833]),(0,[z294,z1,z58,z3,z5,z6]),(0,[z0,z1,z2,z3,z50,z27]),(0,[z0,z198,z2,z3,z5,z57])],[(0,[z0,z1,z2,z3,z428,z834]),(0,[z0,z1,z2,z3,z5,z835]),(0,[z75,z1,z2,z3,z152,z6]),(0,[z0,z836,z1,z2,z5,z53])],[(0,[z0,z1,z2,z3,z5,z837]),(0,[z84,z272,z12,z2,z3,z6]),(0,[z0,z272,z376,z1,z2,z3]),(0,[z0,z85,z1,z2,z3,z27]),(0,[z192,z0,z1,z2,z3,z27]),(0,[z207,z0,z1,z2,z3,z5]),(0,[z48,z552,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z474]),(0,[z0,z1,z222,z3,z5,z545])],[(0,[z0,z1,z2,z3,z5,z553]),(0,[z0,z1,z2,z3,z5,z838])],[(0,[z0,z1,z2,z3,z839,z6]),(0,[z0,z1,z2,z3,z840,z6]),(0,[z0,z1,z2,z3,z51,z157]),(0,[z0,z1,z2,z3,z5,z841]),(0,[z0,z72,z1,z218,z110,z6])],[(0,[z0,z1,z2,z32,z5,z447]),(0,[z0,z842,z1,z2,z3,z5]),(0,[z0,z629,z1,z2,z3,z26]),(0,[z0,z1,z2,z3,z422,z843]),(0,[z0,z1,z2,z3,z5,z844]),(0,[z0,z371,z1,z3,z5,z195])],[(0,[z151,z0,z1,z2,z3,z755]),(0,[z0,z845,z1,z2,z3,z33]),(0,[z0,z1,z2,z3,z5,z732])],[(0,[z0,z846,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z6,z847])],[(0,[z0,z703,z2,z3,z5,z53]),(0,[z1,z2,z3,z152,z366,z26]),(0,[z0,z1,z2,z3,z848,z33]),(0,[z31,z1,z2,z3,z5,z255]),(0,[z0,z1,z2,z3,z123,z157]),(0,[z0,z1,z849,z3,z5,z6])],[(0,[z0,z1,z2,z3,z152,z148]),(0,[z0,z1,z2,z3,z5,z468]),(0,[z0,z1,z2,z850,z5,z6]),(0,[z0,z1,z3,z750,z13,z6])],[(0,[z0,z1,z2,z3,z5,z851]),(0,[z0,z1,z2,z3,z5,z852]),(0,[z48,z88,z1,z2,z3,z89]),(0,[z853,z0,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z854]),(0,[z0,z141,z1,z2,z3,z53]),(0,[z0,z1,z2,z3,z5,z855]),(0,[z0,z1,z2,z3,z5,z856]),(0,[z0,z1,z2,z3,z6,z828])],[(0,[z0,z1,z2,z3,z5,z755]),(1,[z31,z1,z2,z3,z152])]],
   [[(0,[z31,z0,z1,z2,z3,z33]),(0,[z0,z66,z1,z2,z5,z769])],[(0,[z0,z1,z12,z2,z3,z27]),(0,[z0,z1,z857,z2,z3,z5]),(0,[z0,z1,z310,z3,z5,z202])],[(0,[z0,z1,z2,z3,z33,z53]),(0,[z0,z1,z2,z3,z5,z858]),(0,[z0,z141,z1,z2,z213,z6]),(0,[z0,z20,z1,z3,z13,z468]),(0,[z0,z1,z859,z3,z5,z6])],[],[(0,[z0,z1,z2,z3,z5,z860]),(0,[z0,z861,z1,z2,z3,z6]),(0,[z88,z0,z1,z2,z3,z157]),(0,[z0,z862,z1,z2,z3,z5]),(0,[z0,z16,z1,z863,z5,z6])],[(0,[z0,z864,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z865]),(0,[z0,z2,z3,z5,z704,z53]),(0,[z0,z1,z2,z3,z866,z6]),(0,[z0,z316,z2,z3,z5,z52]),(0,[z0,z141,z1,z3,z13,z6]),(0,[z0,z1,z2,z3,z867,z5]),(0,[z0,z1,z2,z3,z5,z868])],[(0,[z0,z1,z2,z869,z5,z6]),(0,[z31,z1,z2,z3,z152,z26]),(0,[z48,z1,z2,z3,z5,z502]),(0,[z0,z1,z2,z3,z5,z870]),(1,[z0,z2,z3,z871,z6]),(0,[z0,z1,z2,z3,z872,z53]),(0,[z0,z873,z1,z2,z3,z5])],[(0,[z0,z1,z2,z3,z5,z874]),(0,[z0,z2,z3,z51,z871,z6]),(0,[z0,z1,z67,z3,z5,z774])],[(0,[z0,z228,z2,z122,z3,z5]),(0,[z571,z0,z1,z2,z3,z33]),(0,[z0,z173,z2,z3,z147,z53]),(0,[z875,z0,z1,z2,z3,z5])],[(0,[z0,z1,z2,z3,z5,z157]),(0,[z0,z20,z1,z3,z13,z53]),(0,[z0,z1,z2,z3,z5,z876])],[(0,[z0,z877,z1,z2,z3,z6]),(0,[z9,z1,z2,z3,z5,z255]),(0,[z878,z0,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z879]),(0,[z0,z1,z2,z3,z5,z880]),(0,[z0,z1,z2,z3,z52,z881]),(0,[z0,z16,z1,z191,z5,z389])],[(0,[z0,z882,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z883]),(0,[z0,z1,z2,z3,z5,z884])],[(0,[z0,z376,z374,z1,z2,z5]),(0,[z0,z885,z2,z3,z5,z6]),(0,[z207,z88,z1,z2,z3,z89]),(0,[z0,z103,z2,z50,z5,z14]),(0,[z0,z1,z3,z44,z13,z6]),(0,[z0,z72,z1,z2,z110,z14])],[(0,[z84,z12,z2,z3,z5,z388]),(0,[z0,z886,z1,z2,z3,z5]),(0,[z0,z104,z1,z2,z3,z33]),(0,[z0,z1,z2,z3,z887,z33]),(0,[z9,z0,z20,z1,z3,z13])],[(0,[z0,z150,z1,z515,z3,z6]),(0,[z0,z1,z2,z3,z5,z888]),(0,[z203,z136,z1,z2,z3,z5]),(0,[z0,z28,z1,z2,z3,z33]),(0,[z0,z889,z1,z2,z3,z6])],[(0,[z0,z1,z2,z560,z5,z6]),(0,[z0,z1,z295,z3,z5,z52]),(0,[z0,z1,z2,z3,z890,z6]),(0,[z151,z0,z228,z2,z3,z5]),(0,[z0,z1,z2,z3,z891,z6]),(0,[z207,z0,z1,z2,z3,z313]),(0,[z0,z1,z2,z3,z191,z27])]],
   [[(0,[z0,z892,z1,z2,z3,z33]),(0,[z158,z0,z1,z310,z3,z5]),(0,[z0,z893,z1,z2,z3,z5])],[(1,[z0,z1,z2,z3,z843])],[(0,[z0,z1,z894,z3,z5,z6]),(0,[z9,z0,z1,z2,z869,z5]),(0,[z0,z383,z1,z2,z5,z472])],[(0,[z0,z574,z150,z1,z2,z3]),(0,[z54,z0,z1,z2,z3,z33]),(0,[z0,z1,z2,z3,z5,z895])],[(0,[z0,z1,z2,z3,z5,z896]),(1,[z0,z2,z3,z5,z897]),(0,[z0,z2,z3,z5,z52,z705]),(0,[z898,z0,z1,z2,z3,z5])],[(0,[z0,z1,z2,z3,z89,z148]),(0,[z0,z899,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z900,z52]),(0,[z0,z1,z2,z3,z124,z14])],[(0,[z151,z85,z2,z3,z5,z6]),(0,[z0,z901,z1,z3,z5,z6]),(0,[z0,z374,z1,z2,z5,z14]),(0,[z0,z1,z2,z3,z902,z6]),(0,[z0,z1,z2,z3,z903,z6]),(0,[z0,z1,z2,z3,z33,z904]),(0,[z0,z1,z2,z3,z5,z905]),(0,[z0,z453,z2,z3,z5,z52]),(0,[z0,z1,z2,z44,z5,z468]),(0,[z0,z1,z387,z3,z5,z327])],[(0,[z0,z272,z574,z1,z2,z3]),(0,[z0,z150,z1,z2,z3,z26]),(0,[z0,z1,z2,z815,z5,z6]),(0,[z0,z1,z2,z3,z5,z906]),(0,[z0,z1,z2,z3,z5,z907])],[(0,[z0,z1,z295,z3,z5,z388]),(0,[z0,z1,z2,z3,z5,z908]),(0,[z0,z173,z1,z2,z3,z33]),(0,[z0,z1,z2,z3,z5,z190]),(0,[z0,z103,z2,z50,z5,z6]),(0,[z0,z49,z2,z3,z51,z52]),(0,[z0,z1,z2,z3,z909,z5]),(0,[z0,z72,z1,z2,z110,z6])],[(0,[z0,z1,z2,z3,z910,z6]),(0,[z0,z1,z98,z3,z670,z6])],[(0,[z0,z1,z2,z32,z5,z53]),(0,[z0,z1,z2,z3,z911,z6]),(0,[z0,z1,z2,z3,z912,z53]),(0,[z0,z16,z1,z191,z5,z53])],[(0,[z0,z1,z913,z3,z5,z6]),(0,[z178,z0,z1,z2,z3,z755]),(0,[z0,z293,z1,z2,z3,z26])],[(0,[z0,z914,z1,z2,z3,z5]),(0,[z31,z0,z1,z2,z3,z5]),(0,[z88,z1,z2,z3,z89,z14]),(0,[z9,z0,z72,z1,z2,z110]),(0,[z0,z1,z2,z3,z915,z5]),(0,[z0,z916,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z917]),(0,[z0,z1,z2,z3,z5,z918])],[(0,[z84,z12,z2,z3,z5,z53]),(0,[z151,z0,z242,z2,z3,z5]),(0,[z0,z1,z2,z121,z3,z33]),(0,[z192,z1,z2,z739,z5,z6]),(0,[z9,z271,z1,z2,z3,z5]),(0,[z0,z1,z2,z44,z5,z53]),(0,[z0,z1,z2,z213,z170,z26])],[(0,[z48,z97,z1,z58,z3,z5]),(0,[z0,z1,z2,z3,z170,z33]),(0,[z0,z16,z1,z2,z3,z27]),(0,[z0,z1,z2,z3,z52,z919]),(0,[z0,z1,z2,z3,z5,z920])],[(0,[z0,z1,z921,z3,z5,z6]),(0,[z0,z1,z2,z5,z922,z6]),(0,[z0,z1,z2,z923,z5,z6]),(0,[z0,z1,z2,z3,z377,z26]),(0,[z207,z0,z173,z1,z2,z3])]],
   [[(0,[z0,z1,z924,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z925]),(0,[z0,z1,z2,z3,z5,z926]),(0,[z0,z927,z1,z2,z3,z6]),(0,[z9,z0,z1,z2,z3,z928]),(0,[z929,z1,z2,z3,z5,z6])],[(0,[z0,z1,z2,z213,z3,z33]),(0,[z0,z1,z24,z10,z5,z6]),(0,[z0,z1,z2,z3,z406,z14])],[(0,[z351,z0,z122,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z930])],[(0,[z9,z0,z1,z2,z32,z5]),(0,[z0,z1,z2,z3,z133,z26]),(0,[z9,z1,z2,z3,z5,z292])],[(0,[z0,z1,z931,z3,z5,z6]),(0,[z0,z1,z98,z2,z3,z33]),(0,[z9,z0,z1,z24,z10,z5]),(0,[z0,z623,z1,z2,z3,z26]),(0,[z0,z1,z2,z3,z457,z26])],[(0,[z192,z1,z2,z42,z5,z14]),(0,[z0,z1,z2,z3,z5,z932]),(0,[z0,z1,z2,z3,z50,z33]),(0,[z0,z1,z98,z44,z5,z6])],[(0,[z1,z2,z60,z739,z5,z6]),(0,[z0,z1,z2,z3,z343,z52]),(0,[z0,z1,z2,z44,z13,z6])],[(0,[z0,z1,z231,z3,z5,z52]),(0,[z0,z1,z2,z3,z5,z933]),(0,[z0,z1,z2,z3,z5,z934]),(0,[z0,z935,z1,z2,z3,z5]),(0,[z936,z0,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z937,z6]),(0,[z0,z1,z2,z3,z5,z938]),(0,[z0,z1,z2,z3,z690,z14])],[(0,[z0,z1,z2,z939,z5,z6]),(0,[z940,z0,z1,z2,z3,z5]),(0,[z0,z49,z1,z2,z3,z148]),(0,[z0,z1,z2,z3,z5,z941])],[(0,[z0,z1,z942,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z943]),(0,[z0,z1,z2,z3,z887,z5])],[(0,[z0,z1,z2,z3,z5,z944])],[(0,[z651,z1,z2,z42,z5,z6]),(0,[z0,z1,z2,z396,z5,z394])],[(0,[z0,z101,z1,z2,z3,z26]),(0,[z0,z1,z2,z5,z945,z53]),(0,[z0,z1,z2,z3,z230,z26])],[(0,[z0,z1,z2,z3,z946,z6]),(0,[z0,z197,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z947]),(0,[z0,z1,z2,z3,z5,z948]),(0,[z949,z0,z1,z2,z3,z5])],[(0,[z0,z1,z515,z3,z5,z6]),(0,[z0,z238,z2,z3,z5,z53]),(0,[z0,z1,z950,z3,z5,z6]),(0,[z0,z1,z2,z3,z951,z5]),(0,[z0,z1,z228,z2,z3,z128]),(0,[z952,z0,z1,z2,z3,z5]),(0,[z0,z173,z49,z2,z3,z26])],[(0,[z0,z1,z2,z3,z5,z953]),(0,[z0,z1,z2,z3,z471,z26]),(0,[z0,z2,z3,z871,z147,z6])]],
   [[(0,[z0,z1,z954,z3,z5,z6]),(0,[z178,z0,z228,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z955]),(0,[z0,z92,z69,z3,z5,z6])],[(0,[z11,z0,z1,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z187]),(0,[z0,z297,z1,z2,z3,z26]),(0,[z0,z16,z1,z191,z5,z43])],[(0,[z0,z1,z956,z3,z5,z6]),(0,[z0,z272,z1,z2,z3,z6]),(0,[z0,z1,z12,z2,z3,z33]),(0,[z48,z11,z0,z1,z3,z5]),(0,[z0,z1,z957,z3,z5,z6]),(0,[z0,z958,z2,z3,z5,z6])],[],[(0,[z0,z1,z295,z3,z407,z6]),(0,[z0,z1,z2,z3,z5,z959])],[(0,[z960,z0,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z961]),(0,[z962,z0,z1,z2,z3,z5]),(0,[z0,z963,z1,z2,z3,z33]),(0,[z0,z1,z2,z504,z110,z6])],[(0,[z0,z964,z1,z2,z3,z5])],[(0,[z84,z12,z2,z3,z428,z6]),(0,[z84,z0,z228,z2,z3,z5]),(0,[z9,z0,z1,z2,z3,z230]),(0,[z0,z1,z2,z3,z5,z965])],[(0,[z0,z1,z2,z966,z5,z6]),(0,[z0,z505,z69,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z967]),(0,[z0,z1,z2,z3,z5,z968])],[(0,[z0,z1,z2,z3,z5,z969]),(0,[z0,z1,z2,z3,z970,z5])],[(0,[z11,z0,z150,z1,z3,z6]),(0,[z0,z1,z971,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z972]),(0,[z0,z384,z1,z2,z5,z449]),(0,[z0,z2,z3,z155,z5,z53])],[(0,[z973,z0,z1,z2,z3,z5]),(0,[z0,z974,z1,z3,z5,z26])],[(0,[z0,z1,z975,z2,z3,z5]),(0,[z0,z198,z1,z2,z3,z33]),(0,[z0,z2,z3,z5,z53,z268]),(0,[z976,z0,z1,z2,z3,z5])],[(0,[z0,z1,z2,z3,z5,z977]),(0,[z0,z329,z2,z3,z5,z52]),(0,[z0,z1,z2,z3,z5,z978]),(0,[z0,z1,z2,z3,z230,z52]),(0,[z0,z1,z2,z3,z824,z343]),(0,[z0,z1,z2,z3,z5,z979])],[(0,[z0,z1,z2,z980,z5,z6]),(0,[z0,z1,z2,z3,z5,z981]),(0,[z0,z1,z2,z212,z5,z409])],[(0,[z84,z12,z2,z3,z5,z447]),(0,[z0,z1,z2,z982,z5,z6]),(0,[z0,z1,z2,z3,z5,z983]),(0,[z48,z0,z1,z504,z3,z5])]],
   [[(0,[z0,z1,z2,z3,z5,z984]),(0,[z0,z486,z2,z3,z147,z6]),(1,[z1,z2,z3,z5,z720]),(0,[z0,z1,z2,z3,z5,z985]),(0,[z0,z49,z1,z2,z3,z27])],[(0,[z0,z1,z295,z3,z5,z26]),(0,[z0,z150,z1,z2,z3,z53]),(0,[z0,z1,z2,z3,z5,z986]),(0,[z0,z1,z24,z113,z5,z6])],[(0,[z84,z574,z12,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z987]),(0,[z0,z49,z1,z2,z3,z214]),(0,[z48,z640,z1,z2,z3,z5])],[(0,[z0,z1,z2,z3,z5,z988]),(0,[z0,z92,z806,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z989])],[(0,[z0,z1,z2,z3,z5,z153]),(0,[z0,z719,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z990]),(0,[z0,z1,z497,z10,z5,z6]),(0,[z0,z1,z2,z991,z3,z6])],[(0,[z84,z0,z242,z2,z3,z5]),(0,[z0,z486,z1,z2,z3,z26]),(0,[z31,z0,z173,z1,z2,z3]),(0,[z0,z1,z2,z3,z223,z27]),(0,[z0,z1,z2,z992,z3,z27])],[(0,[z0,z1,z2,z560,z5,z14]),(0,[z0,z1,z2,z3,z5,z993]),(0,[z0,z1,z2,z3,z230,z389]),(0,[z0,z1,z3,z5,z29,z774])],[(0,[z0,z1,z2,z3,z686,z26]),(0,[z0,z1,z2,z3,z250,z26])],[(0,[z0,z994,z150,z1,z2,z3]),(0,[z0,z1,z995,z3,z5,z52])],[(0,[z9,z151,z85,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z996]),(0,[z1,z2,z771,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z997]),(0,[z460,z0,z1,z2,z3,z33]),(0,[z9,z0,z141,z1,z2,z3]),(0,[z0,z1,z2,z3,z6,z998]),(0,[z0,z38,z1,z2,z3,z828])],[(0,[z0,z1,z2,z3,z5,z422]),(0,[z0,z1,z295,z3,z5,z447]),(0,[z207,z0,z49,z1,z2,z3]),(0,[z0,z49,z2,z3,z51,z26]),(0,[z0,z358,z2,z3,z5,z52])],[(0,[z9,z1,z2,z3,z33,z255]),(0,[z48,z0,z49,z2,z3,z51]),(0,[z0,z371,z1,z2,z3,z27]),(0,[z0,z1,z2,z3,z167,z14])],[(0,[z0,z1,z231,z3,z407,z6]),(0,[z0,z1,z3,z5,z999,z6]),(0,[z54,z1,z121,z3,z5,z14]),(0,[z0,z1,z2,z3,z5,z1000])],[(0,[z84,z9,z12,z2,z3,z5]),(0,[z151,z85,z2,z3,z5,z14]),(0,[z9,z0,z1,z218,z3,z5])],[(0,[z192,z9,z1,z2,z42,z5]),(0,[z0,z1,z2,z3,z5,z1001]),(0,[z0,z1,z2,z3,z5,z1002]),(0,[z0,z49,z2,z3,z51,z367]),(0,[z0,z1,z2,z3,z665,z14]),(0,[z0,z1,z2,z3,z5,z1003])],[]],
   [[(0,[z0,z1,z2,z1004,z3,z5]),(0,[z0,z1,z2,z3,z5,z1005]),(0,[z0,z104,z2,z134,z5,z52]),(0,[z0,z173,z1,z2,z3,z180]),(0,[z0,z1,z2,z3,z5,z1006]),(0,[z0,z1,z2,z3,z5,z95])],[(0,[z48,z0,z374,z1,z2,z5]),(0,[z0,z1,z2,z3,z5,z1007]),(0,[z59,z1,z2,z60,z5,z187]),(0,[z9,z0,z1,z2,z3,z33]),(0,[z0,z1,z2,z3,z1008,z52])],[(0,[z0,z1,z2,z3,z5,z148])],[(0,[z0,z1,z2,z3,z5,z1009]),(0,[z0,z1,z2,z1010,z3,z5]),(0,[z0,z2,z3,z5,z1011,z6]),(1,[z0,z1,z2,z3,z828])],[(0,[z0,z1,z2,z3,z5,z1012])],[(0,[z11,z0,z272,z1,z3,z6]),(0,[z0,z1,z2,z3,z5,z1013]),(0,[z0,z1014,z1,z2,z3,z5]),(0,[z0,z38,z1,z2,z3,z26])],[(0,[z0,z173,z2,z3,z147,z148]),(0,[z0,z1,z2,z3,z195,z27]),(0,[z0,z1,z504,z3,z5,z14]),(0,[z0,z1,z2,z787,z110,z6])],[(0,[z0,z66,z1,z2,z5,z472]),(0,[z0,z1,z2,z3,z5,z1015]),(0,[z0,z1,z1016,z2,z3,z5]),(0,[z0,z1,z2,z3,z1017,z5])],[(0,[z0,z1,z2,z3,z5,z1018]),(0,[z0,z1019,z1,z2,z5,z6]),(0,[z54,z1,z121,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z1020]),(0,[z0,z1,z2,z3,z152,z27]),(0,[z0,z1,z2,z3,z343,z26]),(0,[z0,z1,z24,z10,z5,z14])],[(0,[z0,z1,z231,z3,z5,z26]),(0,[z0,z662,z1,z191,z5,z6]),(0,[z0,z680,z1,z191,z5,z6]),(0,[z0,z1,z2,z3,z5,z1021]),(0,[z0,z1,z98,z3,z47,z125]),(1,[z0,z1,z2,z5,z769])],[(0,[z54,z9,z1,z121,z3,z5]),(0,[z0,z1,z2,z3,z152,z214]),(0,[z0,z1022,z1,z2,z3,z5])],[(0,[z0,z1,z2,z1023,z5,z6]),(0,[z0,z1,z2,z3,z1024,z5]),(0,[z62,z0,z1,z2,z3,z33]),(0,[z25,z0,z122,z3,z5,z52]),(0,[z0,z248,z1,z2,z5,z438])],[(0,[z0,z1,z2,z3,z5,z720]),(0,[z0,z1,z2,z3,z5,z1025]),(0,[z0,z1,z1026,z3,z5,z6]),(0,[z0,z2,z3,z5,z147,z474]),(0,[z0,z1,z2,z3,z520,z26])],[(1,[z1,z2,z3,z724,z6]),(0,[z0,z2,z806,z3,z5,z6]),(0,[z0,z173,z1,z2,z3,z1027]),(0,[z0,z1,z2,z3,z5,z1028]),(0,[z0,z1,z2,z3,z1029,z53]),(0,[z0,z1,z2,z3,z123,z27]),(0,[z0,z492,z1,z2,z3,z26])],[(0,[z9,z0,z1,z913,z3,z5]),(0,[z9,z0,z1,z2,z3,z188])],[(0,[z0,z1,z2,z3,z5,z1030]),(0,[z0,z316,z1,z2,z3,z27])]],
   [[(0,[z0,z1,z3,z5,z6,z1031]),(0,[z0,z1,z2,z3,z5,z1032]),(0,[z0,z1,z2,z3,z5,z1033]),(0,[z0,z1,z2,z3,z5,z1034])],[(0,[z0,z1,z1035,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z1036]),(0,[z0,z1,z2,z1037,z5,z6]),(0,[z0,z1,z2,z3,z5,z1038]),(0,[z0,z1,z2,z3,z527,z26])],[(0,[z0,z2,z3,z1039,z5,z6]),(0,[z9,z399,z1,z2,z3,z5]),(0,[z0,z1,z218,z3,z5,z6]),(0,[z0,z1,z504,z3,z5,z6]),(0,[z0,z1,z3,z5,z6,z774])],[(0,[z0,z1,z2,z3,z5,z1040]),(0,[z227,z0,z1,z2,z3,z33])],[(0,[z54,z273,z1,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z1041]),(0,[z0,z1042,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z1043]),(0,[z0,z1,z2,z3,z5,z1044])],[(0,[z0,z1,z515,z3,z5,z14]),(0,[z1045,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z1046,z5,z6]),(0,[z0,z1,z2,z557,z5,z6])],[(0,[z9,z0,z1,z957,z3,z5]),(0,[z0,z1047,z1,z2,z3,z5]),(0,[z0,z1,z67,z415,z3,z5]),(0,[z48,z1,z2,z3,z5,z720]),(0,[z0,z1,z2,z3,z5,z1048]),(0,[z0,z175,z1,z2,z3,z26])],[(0,[z9,z0,z1,z2,z3,z1049]),(0,[z136,z1,z2,z3,z5,z314]),(0,[z0,z92,z69,z3,z5,z14]),(0,[z0,z1,z2,z1050,z5,z6]),(0,[z0,z248,z1,z2,z5,z285])],[(0,[z11,z0,z1,z3,z5,z14]),(0,[z0,z1,z2,z30,z3,z27])],[(0,[z0,z272,z1,z2,z3,z14]),(0,[z151,z85,z2,z3,z5,z183]),(0,[z54,z185,z1,z121,z3,z5]),(0,[z0,z1,z2,z1051,z3,z5]),(0,[z0,z1,z2,z3,z1052,z6])],[(0,[z0,z1,z2,z3,z407,z52]),(0,[z0,z85,z1,z2,z3,z33]),(0,[z192,z0,z1,z2,z3,z33]),(0,[z48,z0,z1,z2,z3,z128]),(0,[z0,z1,z2,z3,z5,z27])],[(0,[z0,z1,z295,z3,z5,z53]),(0,[z84,z12,z2,z560,z5,z6]),(0,[z0,z1,z2,z3,z1053,z6]),(0,[z0,z225,z2,z3,z5,z53]),(0,[z0,z1,z2,z3,z5,z1054]),(0,[z0,z103,z2,z50,z5,z288]),(0,[z0,z1,z2,z3,z5,z1055])],[(0,[z0,z1,z2,z3,z5,z214]),(0,[z0,z49,z2,z3,z474,z26]),(0,[z0,z2,z3,z52,z53,z27])],[(0,[z9,z0,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z1056])],[(0,[z0,z1,z2,z3,z5,z1057]),(0,[z31,z1,z2,z3,z5,z152]),(0,[z0,z28,z1,z3,z5,z202])],[(0,[z80,z1,z12,z2,z3,z5]),(0,[z192,z71,z1,z2,z42,z5]),(0,[z0,z1,z2,z3,z470,z26]),(0,[z0,z1,z2,z3,z5,z1058])]],
   [[(0,[z0,z140,z1,z2,z5,z26]),(0,[z0,z1,z2,z3,z89,z27]),(0,[z0,z1,z2,z3,z5,z1059])],[(0,[z0,z1,z2,z3,z5,z221]),(0,[z0,z1,z98,z3,z47,z14])],[(0,[z0,z1,z2,z3,z1060,z6]),(0,[z0,z1,z2,z3,z89,z214]),(0,[z0,z16,z141,z1,z191,z6]),(0,[z0,z1,z2,z3,z5,z1061])],[(0,[z0,z1,z231,z3,z5,z388]),(0,[z0,z1,z2,z3,z407,z388]),(0,[z0,z1,z2,z3,z5,z1062]),(0,[z9,z0,z1,z2,z1063,z5])],[(0,[z9,z0,z1,z2,z560,z5]),(0,[z1064,z0,z1,z2,z3,z5]),(0,[z0,z49,z2,z3,z51,z53]),(0,[z0,z1,z2,z3,z27,z148])],[(0,[z365,z151,z85,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z1065]),(0,[z0,z1,z2,z3,z5,z1066]),(0,[z0,z242,z2,z3,z5,z53]),(1,[z0,z1,z504,z110,z6])],[(0,[z9,z0,z1,z98,z3,z47]),(0,[z48,z0,z1,z2,z213,z170]),(0,[z0,z1067,z1,z2,z3,z5]),(0,[z0,z1,z2,z213,z684,z6]),(0,[z0,z1,z2,z1068,z5,z6])],[(0,[z0,z1,z2,z3,z5,z1069]),(0,[z0,z1,z2,z3,z478,z26]),(0,[z0,z1070,z1,z2,z3,z5]),(0,[z48,z9,z1,z2,z3,z33]),(0,[z0,z1,z2,z3,z128,z52]),(0,[z0,z49,z2,z3,z5,z474]),(0,[z0,z1,z2,z3,z5,z1071])],[(0,[z1072,z0,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z367,z26]),(0,[z178,z1,z2,z3,z5,z160])],[(0,[z0,z1073,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z724,z6]),(0,[z48,z25,z0,z122,z3,z5]),(0,[z0,z1,z2,z646,z5,z434])],[(0,[z0,z1,z2,z3,z1074,z5]),(0,[z0,z1,z2,z3,z5,z1075]),(0,[z48,z75,z1,z2,z3,z152]),(0,[z0,z1,z2,z3,z5,z1076]),(0,[z0,z1,z2,z3,z27,z1077]),(0,[z0,z1,z2,z3,z1078,z6]),(0,[z0,z1,z2,z3,z5,z1079])],[(0,[z0,z1,z2,z3,z5,z1080]),(0,[z0,z1,z3,z863,z5,z6]),(0,[z0,z197,z1,z2,z3,z343])],[(0,[z0,z283,z1,z2,z3,z26]),(0,[z48,z0,z173,z2,z3,z147]),(0,[z0,z1,z2,z3,z5,z1081]),(0,[z0,z556,z1,z2,z3,z26])],[(0,[z1082,z0,z1,z2,z3,z5]),(0,[z48,z0,z1,z2,z557,z5]),(0,[z0,z1,z2,z3,z1083,z6]),(0,[z0,z1,z2,z3,z188,z14]),(0,[z0,z1,z98,z3,z47,z6])],[(0,[z203,z0,z1,z2,z3,z128]),(0,[z0,z1,z2,z3,z750,z6])],[(0,[z0,z1084,z1,z3,z5,z6]),(0,[z0,z1085,z1,z2,z3,z5]),(0,[z0,z28,z1,z3,z5,z774])]],
   [[(0,[z0,z1,z2,z3,z562,z26]),(0,[z25,z0,z238,z3,z5,z6]),(0,[z0,z1,z1086,z3,z5,z6]),(0,[z0,z1087,z1,z2,z3,z5]),(0,[z0,z1,z2,z5,z26,z1088])],[(0,[z0,z140,z1,z2,z5,z52]),(0,[z87,z9,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z1089]),(0,[z1090,z0,z1,z2,z3,z5])],[(0,[z0,z1,z2,z3,z6,z1029]),(0,[z88,z31,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z1091]),(0,[z0,z1,z2,z3,z343,z53])],[(0,[z0,z1,z231,z3,z5,z53]),(0,[z0,z1092,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z191,z33])],[(1,[z0,z1,z2,z3,z755]),(0,[z48,z0,z1,z831,z3,z5]),(0,[z0,z1,z2,z3,z5,z1093]),(0,[z0,z1,z191,z5,z188,z6]),(0,[z0,z72,z1,z2,z110,z73])],[(0,[z0,z1,z295,z3,z428,z6]),(0,[z0,z1094,z1,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z1095]),(0,[z1096,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z123,z527]),(0,[z0,z316,z2,z3,z52,z27]),(0,[z0,z662,z1,z2,z110,z6])],[(0,[z0,z1,z2,z1097,z5,z6]),(0,[z0,z1,z2,z3,z5,z1098]),(0,[z178,z0,z1,z2,z3,z27])],[(0,[z0,z1,z1099,z3,z5,z6]),(0,[z0,z1,z2,z3,z1100,z6])],[(0,[z0,z1,z1101,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z1102])],[(0,[z0,z1,z1103,z2,z3,z5]),(0,[z0,z1,z2,z3,z147,z27]),(0,[z0,z1,z2,z3,z188,z6]),(0,[z0,z141,z1,z98,z3,z6])],[(0,[z0,z1,z2,z1104,z5,z6]),(0,[z0,z1,z2,z213,z170,z53]),(0,[z0,z1105,z1,z2,z3,z27])],[(0,[z0,z1,z2,z1106,z3,z5]),(0,[z365,z0,z337,z2,z3,z5]),(0,[z0,z1,z2,z3,z313,z26]),(0,[z0,z1,z2,z3,z5,z431]),(0,[z0,z1,z2,z3,z5,z1107])],[(0,[z0,z1,z2,z3,z5,z1108]),(0,[z0,z1,z2,z3,z641,z26])],[(0,[z0,z1,z2,z3,z407,z1109]),(0,[z84,z0,z1,z2,z3,z27]),(1,[z1,z771,z3,z5,z6]),(0,[z75,z0,z1,z2,z3,z27]),(0,[z25,z0,z122,z3,z5,z26]),(0,[z0,z1,z2,z336,z3,z27]),(0,[z0,z1,z2,z3,z14,z27])],[(0,[z1110,z0,z1,z2,z3,z5]),(0,[z9,z21,z1,z2,z3,z5]),(0,[z0,z103,z1,z2,z3,z27]),(0,[z0,z1,z2,z3,z5,z1111])],[(0,[z0,z1,z2,z3,z157,z147]),(0,[z0,z1,z2,z3,z5,z1112])]],
   [[(0,[z0,z1,z2,z3,z5,z1113])],[(0,[z0,z1,z2,z3,z5,z1114]),(0,[z0,z1,z2,z1115,z3,z5]),(0,[z9,z0,z1,z2,z44,z5]),(0,[z0,z1116,z1,z2,z3,z5])],[(0,[z97,z1,z58,z3,z5,z52]),(0,[z75,z1,z2,z3,z152,z52]),(0,[z0,z16,z1,z2,z3,z33]),(0,[z0,z1,z2,z3,z5,z527])],[(0,[z0,z1,z2,z3,z5,z1117]),(0,[z48,z9,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z1118]),(0,[z0,z1,z2,z3,z5,z1119]),(0,[z0,z1,z2,z3,z787,z6])],[(0,[z0,z1,z2,z3,z1049,z6]),(0,[z0,z2,z3,z5,z147,z57]),(0,[z0,z1,z2,z3,z5,z1120]),(0,[z0,z383,z1,z2,z3,z27]),(0,[z0,z293,z2,z3,z5,z52])],[(0,[z0,z1121,z1,z2,z3,z5]),(0,[z1122,z0,z1,z2,z3,z5]),(0,[z0,z1,z2,z863,z5,z6])],[(0,[z0,z1,z2,z60,z3,z27]),(0,[z9,z0,z1,z2,z3,z1123]),(0,[z48,z540,z1,z2,z3,z5]),(0,[z0,z173,z2,z3,z147,z527]),(0,[z0,z316,z2,z3,z5,z474]),(0,[z0,z1,z191,z13,z110,z6]),(0,[z0,z1,z2,z3,z14,z224])],[(0,[z9,z0,z1,z2,z3,z124]),(0,[z0,z1,z2,z3,z230,z858]),(0,[z0,z141,z1,z2,z3,z174])],[(0,[z0,z1,z2,z3,z5,z1124]),(0,[z0,z1,z2,z3,z5,z1125])],[(0,[z365,z0,z1,z2,z3,z5]),(0,[z0,z1,z2,z1126,z5,z6]),(0,[z0,z1,z2,z3,z5,z1127]),(0,[z0,z1,z2,z3,z5,z1128]),(0,[z0,z1,z2,z3,z5,z17]),(0,[z0,z1129,z1,z2,z3,z5]),(0,[z176,z0,z1,z2,z299,z5]),(0,[z0,z1,z2,z3,z230,z53]),(0,[z0,z35,z1,z2,z3,z27]),(0,[z0,z1,z218,z3,z5,z14])],[(0,[z0,z1,z2,z3,z5,z1130]),(0,[z0,z1,z2,z3,z6,z27])],[],[(0,[z0,z1,z2,z3,z407,z26]),(0,[z136,z0,z1,z2,z3,z5]),(0,[z1131,z0,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z1132]),(0,[z0,z1,z2,z3,z51,z27]),(0,[z0,z1,z2,z557,z5,z14]),(0,[z0,z1,z2,z3,z5,z1133])],[(0,[z0,z1,z231,z3,z428,z6])],[(0,[z0,z1,z2,z3,z5,z41]),(0,[z9,z0,z1,z2,z3,z910]),(0,[z0,z1,z194,z3,z5,z247])],[(0,[z0,z1,z2,z1134,z5,z6]),(0,[z0,z1,z2,z3,z5,z834]),(0,[z0,z1,z2,z3,z5,z1135])]],
   [[(0,[z0,z1,z2,z3,z5,z1136]),(0,[z0,z1,z2,z3,z5,z1137]),(0,[z0,z1,z2,z3,z5,z1138]),(0,[z0,z1139,z1,z2,z5,z6]),(0,[z0,z1,z131,z3,z47,z6]),(0,[z0,z1,z2,z3,z5,z1140])],[(0,[z0,z1,z2,z3,z5,z1141]),(0,[z0,z1,z2,z3,z5,z897])],[(0,[z0,z1,z2,z3,z5,z1142]),(0,[z25,z0,z1,z2,z3,z27])],[(0,[z0,z801,z1,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z1143]),(0,[z0,z1,z2,z1144,z5,z6])],[(0,[z8,z0,z1,z2,z3,z33]),(0,[z1145,z0,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z125])],[(0,[z0,z1,z231,z3,z5,z447]),(0,[z0,z1,z2,z3,z407,z447]),(0,[z0,z1146,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z594,z26]),(0,[z0,z1147,z1,z2,z3,z5]),(0,[z59,z1,z2,z60,z5,z6]),(0,[z0,z1,z2,z3,z755,z52]),(0,[z0,z1,z2,z3,z5,z1148])],[(0,[z0,z1,z2,z3,z5,z1149]),(0,[z207,z0,z1,z2,z3,z152]),(0,[z0,z1150,z1,z2,z3,z5]),(0,[z0,z2,z3,z5,z52,z897])],[(0,[z0,z49,z2,z3,z6,z474]),(0,[z0,z1,z2,z3,z5,z1151]),(0,[z0,z1,z2,z3,z5,z1152])],[(0,[z0,z1,z3,z1153,z5,z6]),(0,[z0,z1,z2,z3,z5,z1154]),(0,[z151,z0,z1,z2,z3,z27]),(0,[z88,z0,z1,z2,z3,z27]),(0,[z0,z1,z98,z504,z3,z6])],[(0,[z0,z1,z771,z3,z5,z6]),(0,[z0,z1,z2,z3,z128,z26]),(0,[z0,z1155,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z1156]),(1,[z0,z1,z44,z13,z6])],[(0,[z0,z1,z2,z3,z1157,z6]),(0,[z0,z1,z2,z3,z428,z26]),(0,[z0,z140,z1,z515,z5,z6]),(0,[z0,z1,z1158,z3,z5,z6]),(0,[z0,z71,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z1159]),(0,[z0,z228,z2,z3,z50,z5]),(0,[z0,z198,z2,z3,z5,z897])],[(0,[z136,z1,z2,z3,z5,z152]),(0,[z74,z0,z242,z2,z3,z5]),(0,[z0,z1,z2,z3,z760,z52])],[(0,[z11,z0,z376,z1,z3,z5]),(0,[z0,z376,z1,z515,z3,z5]),(0,[z0,z1160,z1,z2,z3,z5]),(0,[z1161,z0,z1,z2,z3,z5]),(0,[z0,z1162,z1,z2,z3,z5])],[(0,[z0,z1,z2,z3,z5,z1163]),(0,[z48,z0,z1,z2,z3,z890]),(0,[z1164,z0,z1,z2,z3,z5]),(0,[z0,z20,z1,z557,z13,z6])],[(0,[z48,z0,z1,z515,z3,z5]),(0,[z0,z1,z2,z3,z5,z1165]),(0,[z0,z1166,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z1167]),(0,[z0,z1,z2,z646,z5,z64])],[(0,[z0,z1,z2,z3,z5,z1168]),(0,[z0,z1,z2,z3,z1169,z5]),(0,[z0,z49,z2,z3,z5,z57]),(0,[z234,z0,z1,z2,z3,z27]),(0,[z0,z588,z1,z2,z3,z26]),(0,[z0,z1,z2,z3,z123,z14])]],
   [[(0,[z0,z1170,z1,z2,z3,z5]),(0,[z0,z1,z1171,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z1172]),(0,[z0,z1,z2,z3,z230,z43])],[(0,[z9,z0,z1,z295,z3,z5]),(0,[z1173,z0,z1,z2,z3,z5]),(0,[z1174,z0,z1,z2,z3,z5]),(0,[z0,z370,z1,z2,z3,z26]),(0,[z48,z0,z92,z69,z3,z5])],[(0,[z0,z1,z2,z3,z5,z1175]),(0,[z0,z72,z1,z504,z110,z6])],[(0,[z0,z1,z2,z5,z1176,z6]),(0,[z0,z28,z1,z81,z3,z5]),(0,[z31,z0,z49,z1,z2,z3]),(0,[z0,z1,z363,z3,z5,z29])],[(0,[z0,z49,z1,z2,z3,z33]),(0,[z0,z1,z806,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z1177]),(0,[z0,z1,z98,z213,z191,z6]),(0,[z0,z184,z1,z3,z5,z298])],[(0,[z0,z2,z3,z5,z1178,z6]),(0,[z0,z103,z2,z50,z5,z52]),(0,[z0,z1179,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z1180])],[(0,[z0,z338,z2,z3,z5,z53]),(0,[z0,z806,z122,z3,z5,z6])],[(0,[z25,z0,z122,z3,z5,z53]),(0,[z365,z1,z2,z3,z5,z502]),(0,[z0,z1,z2,z3,z780,z52]),(0,[z0,z1,z2,z3,z5,z1181]),(0,[z0,z1,z2,z3,z614,z26])],[(0,[z48,z0,z1,z231,z3,z5]),(0,[z48,z0,z1,z2,z3,z407]),(0,[z0,z1,z2,z3,z5,z1182])],[(0,[z0,z1,z295,z560,z5,z6]),(0,[z0,z1,z2,z3,z5,z1183]),(0,[z9,z0,z140,z1,z2,z5]),(0,[z59,z1,z2,z60,z5,z17]),(0,[z0,z1184,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z33,z64]),(0,[z0,z1,z2,z3,z5,z1185]),(0,[z0,z1,z2,z5,z6,z769])],[(0,[z75,z1,z2,z3,z152,z105]),(0,[z0,z1,z280,z3,z5,z29]),(0,[z0,z1,z2,z3,z33,z14]),(0,[z0,z126,z2,z3,z5,z53])],[(0,[z0,z1,z2,z3,z428,z52]),(0,[z0,z1,z2,z3,z5,z1186]),(0,[z75,z9,z1,z2,z3,z152]),(0,[z9,z0,z1,z2,z3,z343]),(0,[z0,z1,z2,z3,z5,z1187]),(0,[z0,z173,z2,z3,z871,z6])],[(0,[z0,z1,z2,z3,z5,z14]),(0,[z608,z1,z121,z3,z5,z6]),(0,[z0,z1188,z1,z2,z3,z33]),(0,[z0,z1,z2,z3,z5,z333]),(0,[z0,z1,z2,z3,z5,z1189]),(0,[z0,z1,z2,z30,z5,z64])],[(0,[z0,z104,z111,z2,z5,z6]),(0,[z0,z1,z2,z3,z652,z26]),(0,[z1190,z0,z1,z2,z3,z5])],[(0,[z0,z1191,z1,z2,z3,z5]),(0,[z1192,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z124,z52]),(0,[z0,z1,z2,z3,z474,z27]),(0,[z0,z293,z2,z3,z5,z433])],[(0,[z0,z374,z1,z2,z5,z52]),(0,[z0,z1193,z2,z3,z5,z6]),(0,[z0,z1194,z1,z2,z3,z5]),(0,[z9,z410,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z6,z881]),(0,[z0,z1,z2,z3,z315,z250]),(0,[z0,z1,z2,z3,z5,z1195])]],
   [[(0,[z0,z1,z2,z3,z5,z1196]),(0,[z0,z1,z2,z3,z5,z1197]),(0,[z0,z173,z2,z3,z147,z14])],[(0,[z0,z574,z1,z2,z3,z5]),(0,[z0,z1,z2,z1198,z5,z6]),(0,[z0,z1,z2,z3,z29,z27]),(0,[z0,z20,z1,z3,z13,z14]),(0,[z0,z1,z2,z3,z5,z1199])],[(0,[z0,z1,z2,z3,z5,z1200]),(0,[z0,z1,z2,z3,z5,z775]),(0,[z234,z178,z1,z2,z3,z5]),(0,[z207,z0,z1,z2,z3,z157]),(0,[z0,z141,z1,z2,z3,z6]),(0,[z0,z1,z2,z3,z252,z26])],[],[(0,[z0,z1,z2,z3,z428,z388]),(0,[z97,z1,z58,z3,z5,z26]),(0,[z75,z1,z2,z3,z152,z26]),(0,[z0,z1,z2,z3,z5,z1201]),(0,[z0,z1067,z1,z2,z3,z343]),(0,[z0,z1,z2,z3,z5,z1202])],[(0,[z88,z1,z2,z3,z89,z52]),(0,[z48,z0,z1,z942,z3,z5]),(0,[z0,z103,z2,z50,z5,z398])],[(0,[z0,z1,z2,z3,z407,z53]),(0,[z0,z1,z2,z3,z33,z6]),(0,[z9,z0,z1,z2,z3,z1203]),(0,[z0,z1,z2,z3,z5,z1204]),(0,[z0,z1,z2,z3,z5,z1205])],[(0,[z0,z1,z2,z1206,z5,z6]),(0,[z0,z1,z2,z3,z5,z1207]),(0,[z0,z1,z2,z3,z817,z6]),(0,[z0,z1,z2,z3,z5,z1208]),(0,[z1209,z0,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z1210])],[(0,[z0,z1,z2,z3,z5,z6]),(0,[z0,z329,z1,z2,z3,z33]),(0,[z0,z1,z24,z863,z5,z6]),(0,[z203,z1,z2,z3,z5,z201])],[(0,[z84,z150,z12,z2,z3,z6]),(0,[z178,z0,z329,z2,z3,z5])],[(0,[z0,z1211,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z872,z6]),(0,[z0,z1,z2,z1212,z3,z5])],[(0,[z0,z1,z69,z2,z3,z27]),(0,[z0,z1,z1213,z3,z5,z6])],[(0,[z0,z1,z2,z3,z785,z6]),(0,[z0,z1,z2,z1214,z5,z6]),(0,[z75,z1,z2,z3,z23,z152]),(0,[z0,z173,z2,z3,z147,z6]),(0,[z0,z1,z2,z3,z5,z1215]),(0,[z0,z1,z2,z3,z5,z1216])],[(0,[z11,z0,z574,z1,z3,z5]),(0,[z0,z1,z2,z3,z5,z1217]),(0,[z0,z1218,z1,z2,z3,z5]),(0,[z0,z20,z1,z3,z13,z6])],[(0,[z0,z1219,z150,z1,z2,z3]),(0,[z192,z1,z2,z42,z5,z52]),(0,[z0,z1,z1220,z3,z5,z6]),(0,[z570,z0,z1,z191,z5,z6]),(0,[z0,z1,z504,z3,z5,z73]),(0,[z0,z1,z218,z3,z5,z73])],[(0,[z1221,z0,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z1222]),(0,[z48,z0,z16,z1,z191,z5]),(0,[z0,z1,z2,z3,z1223,z6]),(0,[z0,z1,z2,z3,z5,z872]),(0,[z234,z1,z2,z3,z5,z328]),(0,[z0,z1,z2,z3,z27,z27]),(0,[z0,z340,z1,z2,z110,z6]),(0,[z0,z509,z1,z2,z3,z26])]],
   [[(0,[z0,z1,z2,z3,z5,z1224]),(0,[z0,z1,z2,z3,z5,z1225])],[(0,[z0,z1,z231,z560,z5,z6]),(0,[z0,z1,z2,z1226,z3,z33]),(0,[z0,z1,z2,z3,z123,z33]),(0,[z0,z173,z1,z2,z3,z26]),(0,[z0,z633,z2,z3,z5,z53]),(0,[z0,z1,z2,z3,z174,z5])],[(0,[z0,z1,z2,z32,z5,z14]),(0,[z0,z1,z2,z3,z5,z1227]),(0,[z0,z1,z2,z3,z237,z26]),(0,[z0,z1,z3,z5,z1228,z53])],[(0,[z0,z316,z1,z2,z3,z33]),(0,[z0,z1,z2,z3,z128,z53]),(0,[z1229,z0,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z1230,z5])],[(0,[z207,z0,z1,z2,z3,z89]),(0,[z1231,z0,z1,z2,z3,z5]),(0,[z0,z1,z2,z170,z787,z6]),(0,[z0,z1,z1232,z2,z3,z5])],[(0,[z0,z85,z1,z2,z3,z843]),(0,[z0,z1,z2,z3,z1233,z5]),(0,[z0,z1,z2,z3,z717,z6]),(1,[z0,z1,z863,z5,z6]),(0,[z0,z1,z2,z44,z5,z14])],[(0,[z0,z1,z2,z3,z33,z236]),(0,[z0,z1,z2,z3,z871,z6]),(0,[z0,z492,z2,z3,z5,z52]),(0,[z0,z1,z2,z213,z170,z95])],[(0,[z0,z1,z2,z3,z33,z29]),(0,[z48,z1,z650,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z1234])],[(0,[z0,z1,z2,z3,z5,z183]),(0,[z0,z1,z2,z3,z5,z1235]),(0,[z1236,z0,z1,z2,z3,z5]),(0,[z0,z184,z1,z3,z5,z202])],[(0,[z0,z1,z2,z3,z1237,z5]),(0,[z151,z0,z1,z2,z3,z33]),(0,[z88,z0,z1,z2,z3,z33]),(0,[z0,z66,z1,z2,z3,z27])],[(0,[z0,z1,z2,z3,z325,z26])],[(0,[z0,z1,z2,z3,z1238,z6]),(0,[z0,z185,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z1239,z6]),(0,[z1240,z0,z1,z2,z3,z5])],[(0,[z59,z1,z2,z60,z5,z14]),(0,[z132,z1,z2,z3,z89,z6]),(0,[z514,z9,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z33,z33]),(0,[z0,z1,z2,z30,z3,z33])],[(0,[z0,z140,z1,z2,z5,z53]),(0,[z0,z1,z2,z3,z23,z5]),(0,[z9,z0,z1,z2,z1241,z5]),(0,[z0,z1,z2,z3,z5,z1242])],[(0,[z0,z1,z2,z32,z5,z6]),(0,[z0,z272,z374,z1,z2,z6]),(0,[z0,z1,z2,z1243,z3,z5]),(0,[z0,z1,z2,z3,z5,z33]),(0,[z48,z1,z2,z3,z5,z366]),(0,[z0,z1,z2,z3,z912,z6]),(0,[z0,z16,z1,z191,z5,z6])],[(0,[z0,z1,z2,z3,z1244,z6]),(0,[z0,z1,z2,z3,z1245,z6]),(0,[z0,z385,z1,z2,z3,z26]),(0,[z0,z1,z3,z5,z26,z1246])]],
   [[(0,[z84,z11,z12,z3,z5,z6]),(0,[z0,z369,z2,z50,z5,z6]),(0,[z0,z1,z2,z3,z33,z147]),(0,[z0,z1,z2,z3,z5,z1027]),(0,[z0,z1247,z1,z2,z3,z5])],[(0,[z84,z12,z2,z3,z5,z6]),(0,[z0,z1,z2,z748,z5,z6]),(0,[z0,z1248,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z1249,z6]),(0,[z0,z1,z2,z336,z5,z64]),(0,[z0,z1,z2,z44,z5,z6])],[(0,[z0,z1,z2,z3,z407,z793]),(0,[z0,z142,z2,z3,z5,z53]),(0,[z0,z16,z1,z191,z188,z6])],[(0,[z0,z1,z2,z3,z1123,z6])],[(0,[z0,z1,z2,z3,z89,z33]),(0,[z0,z1,z2,z3,z5,z1250]),(0,[z0,z1,z2,z3,z5,z1251])],[(0,[z0,z1,z2,z3,z1252,z5]),(0,[z0,z1,z863,z191,z5,z6]),(0,[z1253,z0,z1,z2,z3,z5]),(0,[z0,z1,z1254,z3,z5,z6])],[(0,[z0,z1,z2,z3,z5,z1255]),(0,[z9,z97,z1,z58,z3,z5]),(0,[z0,z103,z2,z815,z5,z6]),(0,[z0,z1,z2,z3,z5,z1256]),(0,[z0,z141,z1,z2,z44,z6]),(0,[z0,z20,z1,z44,z13,z6])],[(0,[z0,z1,z1257,z2,z3,z5]),(0,[z0,z103,z2,z50,z5,z26]),(0,[z0,z1,z2,z3,z1258,z6])],[(0,[z378,z0,z228,z2,z3,z5]),(0,[z0,z1,z2,z1259,z5,z6]),(0,[z0,z1,z2,z3,z5,z1260]),(0,[z0,z1,z2,z3,z124,z433]),(0,[z0,z1,z2,z3,z5,z1261])],[(0,[z0,z1,z1262,z3,z5,z6]),(0,[z0,z1263,z1,z2,z3,z53])],[(0,[z48,z0,z1,z2,z3,z428])],[(0,[z0,z140,z150,z1,z2,z6]),(0,[z0,z1,z2,z3,z5,z1264]),(0,[z0,z1,z2,z3,z553,z26]),(0,[z0,z1,z2,z3,z1265,z5]),(0,[z0,z1,z2,z3,z5,z1266])],[(0,[z0,z1,z2,z3,z5,z1267]),(0,[z0,z1,z1268,z2,z3,z5]),(0,[z0,z49,z1,z2,z3,z180]),(0,[z0,z403,z2,z3,z5,z53]),(0,[z0,z1,z2,z3,z138,z26]),(0,[z207,z1,z2,z3,z5,z366])],[(0,[z192,z1,z2,z200,z42,z5]),(0,[z0,z2,z3,z5,z474,z148]),(0,[z0,z1,z3,z5,z774,z202]),(0,[z0,z1,z504,z3,z110,z6])],[(0,[z97,z1,z58,z3,z5,z53]),(0,[z460,z0,z1,z81,z3,z5]),(0,[z1269,z1,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z1270])],[(0,[z0,z1,z2,z560,z5,z52]),(0,[z0,z1,z2,z3,z5,z1271]),(0,[z0,z1,z2,z3,z188,z1266]),(0,[z0,z1,z1272,z2,z3,z5])]],
   [[(0,[z0,z1,z2,z3,z124,z26]),(0,[z0,z1,z2,z1273,z5,z6])],[(0,[z0,z1,z2,z3,z1274,z6]),(0,[z0,z374,z1,z2,z5,z26]),(0,[z0,z1,z2,z3,z5,z1275]),(0,[z97,z1,z771,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z1276]),(0,[z0,z1,z10,z863,z5,z6]),(0,[z0,z1,z2,z3,z5,z73])],[(0,[z178,z151,z85,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z91]),(0,[z0,z1,z222,z2,z3,z27])],[(0,[z0,z72,z1,z2,z110,z286]),(0,[z0,z1,z2,z30,z5,z394])],[(0,[z54,z1,z156,z121,z3,z5]),(0,[z31,z1,z2,z3,z152,z6])],[(0,[z0,z376,z150,z1,z2,z3]),(0,[z0,z1,z2,z3,z1277,z5]),(0,[z322,z0,z1,z415,z3,z5]),(0,[z0,z1,z67,z3,z5,z247])],[(0,[z0,z1,z2,z3,z428,z447]),(0,[z0,z994,z1,z2,z3,z5]),(0,[z151,z85,z2,z3,z5,z52])],[(0,[z48,z0,z150,z1,z2,z3]),(0,[z0,z1,z2,z3,z5,z1278]),(0,[z88,z1,z2,z3,z89,z26]),(0,[z0,z1,z2,z3,z5,z1279])],[(0,[z0,z1,z2,z560,z5,z388]),(0,[z0,z92,z228,z2,z3,z5]),(0,[z0,z1,z2,z3,z1280,z5]),(0,[z0,z1,z2,z3,z5,z1281]),(0,[z0,z72,z1,z2,z110,z52])],[(0,[z0,z141,z1,z2,z3,z14])],[(0,[z54,z1,z771,z3,z5,z6]),(0,[z178,z0,z1,z2,z3,z33])],[(0,[z1,z2,z3,z739,z5,z6]),(0,[z0,z1,z2,z3,z5,z1282])],[(0,[z234,z0,z1,z2,z3,z5]),(0,[z0,z836,z1,z2,z5,z6]),(0,[z0,z1,z2,z3,z5,z1283]),(0,[z59,z0,z1,z2,z3,z27]),(0,[z0,z1,z1284,z3,z5,z6]),(0,[z0,z1,z69,z2,z3,z33])],[(0,[z0,z1,z2,z3,z683,z26]),(0,[z0,z1285,z1,z2,z3,z5])],[(0,[z1286,z0,z1,z2,z3,z5]),(0,[z1287,z0,z1,z2,z3,z5]),(0,[z0,z2,z3,z5,z897,z53])],[(0,[z0,z126,z49,z2,z3,z26]),(0,[z0,z1,z24,z3,z188,z6])]],
   [[(0,[z0,z1,z2,z3,z1288,z6]),(0,[z0,z1,z2,z3,z5,z1289]),(0,[z192,z1,z2,z42,z5,z26]),(0,[z0,z1,z2,z3,z5,z1290])],[(0,[z84,z0,z1,z2,z3,z33]),(0,[z75,z0,z1,z2,z3,z33]),(0,[z0,z1,z2,z3,z1291,z5]),(0,[z9,z0,z173,z2,z3,z147]),(0,[z0,z580,z1,z2,z3,z26]),(0,[z0,z1292,z1,z2,z3,z5]),(0,[z0,z1,z24,z10,z5,z52]),(1,[z0,z1,z3,z750,z6])],[(0,[z9,z697,z1,z2,z3,z5]),(0,[z0,z103,z1,z2,z3,z33]),(0,[z9,z0,z1,z2,z557,z5]),(0,[z48,z1,z2,z525,z3,z5]),(0,[z0,z1,z2,z3,z250,z148]),(0,[z0,z206,z1,z2,z3,z26]),(0,[z0,z1,z2,z1046,z5,z52])],[(0,[z0,z591,z2,z3,z5,z53]),(0,[z1,z2,z3,z5,z720,z6]),(0,[z1293,z0,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z1294,z6]),(0,[z1295,z0,z1,z2,z3,z5])],[(0,[z0,z1,z2,z3,z152,z180]),(0,[z0,z68,z1,z2,z3,z33]),(0,[z88,z9,z1,z2,z3,z89]),(0,[z0,z1,z280,z2,z3,z33]),(0,[z9,z509,z1,z2,z3,z5]),(0,[z1296,z0,z1,z2,z3,z5])],[(0,[z0,z150,z1,z2,z3,z6]),(0,[z1297,z0,z1,z2,z3,z5])],[(0,[z0,z140,z272,z1,z2,z6]),(0,[z0,z1,z2,z3,z5,z1298]),(0,[z48,z132,z1,z2,z3,z5]),(0,[z1299,z0,z1,z2,z3,z5])],[(0,[z0,z1,z2,z3,z1300,z6]),(0,[z0,z1,z2,z3,z5,z1301]),(0,[z9,z0,z1,z504,z3,z5])],[(0,[z0,z1,z2,z1302,z5,z6]),(0,[z0,z1,z2,z511,z3,z26]),(0,[z0,z1,z2,z3,z285,z27])],[(0,[z0,z1,z2,z3,z5,z1303]),(0,[z0,z1,z2,z3,z5,z1304]),(0,[z0,z1,z2,z3,z5,z1305]),(0,[z0,z1,z2,z3,z128,z553]),(0,[z0,z1,z2,z267,z5,z285])],[(0,[z0,z272,z1,z2,z3,z1306]),(0,[z0,z1307,z1,z2,z5,z6]),(0,[z0,z1,z2,z60,z3,z33]),(0,[z0,z66,z1,z2,z3,z33]),(0,[z234,z1,z2,z3,z5,z314]),(0,[z0,z1,z2,z1308,z5,z6]),(0,[z0,z92,z69,z3,z5,z93]),(0,[z0,z1,z2,z3,z5,z1309])],[],[(0,[z0,z1,z2,z3,z5,z1310]),(0,[z0,z1,z2,z3,z5,z1311]),(0,[z1312,z0,z1,z2,z3,z5])],[(0,[z48,z0,z103,z2,z50,z5]),(0,[z0,z1,z2,z3,z1313,z5]),(0,[z1314,z0,z1,z2,z3,z5]),(0,[z0,z1,z1315,z2,z3,z5])],[(0,[z0,z1,z515,z3,z5,z52]),(0,[z108,z1,z2,z60,z5,z6]),(0,[z1316,z0,z1,z2,z3,z5]),(0,[z25,z0,z122,z3,z5,z190])],[(0,[z31,z0,z1,z2,z3,z152]),(0,[z480,z0,z1,z2,z3,z33]),(0,[z1317,z0,z1,z2,z3,z5]),(0,[z0,z1,z2,z122,z3,z27]),(0,[z0,z1318,z1,z2,z3,z5])]],
   [[(0,[z88,z1,z2,z3,z89,z469]),(0,[z0,z1,z2,z3,z51,z33]),(0,[z0,z92,z69,z3,z5,z52]),(0,[z0,z1,z954,z3,z5,z52])],[(0,[z11,z0,z1,z3,z5,z52]),(0,[z0,z1,z2,z3,z353,z26]),(0,[z1319,z0,z1,z2,z3,z5]),(0,[z0,z103,z2,z50,z5,z53])],[(0,[z48,z0,z272,z1,z2,z3]),(0,[z0,z272,z1,z2,z3,z52]),(0,[z0,z1,z2,z3,z5,z169]),(0,[z0,z289,z1,z2,z5,z285])],[(0,[z9,z0,z49,z2,z3,z51]),(0,[z1320,z0,z1,z2,z3,z5]),(0,[z0,z1321,z1,z2,z3,z5])],[(0,[z0,z1,z2,z560,z407,z6]),(0,[z0,z1,z2,z3,z5,z172])],[(0,[z0,z1,z2,z1322,z3,z5]),(0,[z0,z1,z2,z3,z5,z1323]),(0,[z1324,z1,z2,z3,z5,z6]),(0,[z0,z16,z1,z191,z5,z14])],[(0,[z178,z0,z1,z2,z3,z5]),(0,[z1,z2,z3,z89,z724,z6]),(0,[z25,z0,z1,z2,z3,z33]),(0,[z0,z1,z2,z3,z6,z919]),(0,[z0,z1,z2,z3,z5,z180]),(0,[z0,z1,z3,z191,z188,z6])],[(0,[z0,z1,z2,z3,z428,z53]),(0,[z0,z1,z2,z3,z5,z1325])],[(0,[z84,z735,z2,z3,z5,z6]),(0,[z84,z12,z2,z3,z5,z14]),(0,[z0,z1,z2,z3,z5,z1326]),(0,[z0,z1,z2,z3,z1327,z5]),(0,[z0,z1,z2,z3,z5,z1328]),(0,[z0,z1,z2,z3,z1329,z5])],[(0,[z9,z0,z374,z1,z2,z5])],[(0,[z0,z1330,z1,z2,z3,z5]),(0,[z9,z0,z1,z2,z3,z903]),(0,[z0,z1,z2,z3,z124,z53]),(0,[z0,z1,z2,z3,z1083,z52])],[(0,[z0,z374,z1,z2,z5,z53]),(0,[z0,z1,z2,z3,z5,z288]),(0,[z0,z1,z2,z3,z5,z1331])],[(0,[z0,z1,z2,z3,z89,z180]),(0,[z9,z1,z2,z3,z128,z255]),(0,[z0,z1,z2,z3,z5,z1332]),(0,[z0,z1,z222,z3,z5,z29])],[(0,[z0,z2,z3,z5,z871,z6])],[(0,[z0,z1,z2,z3,z47,z27]),(0,[z0,z1333,z1,z2,z3,z27])],[(0,[z0,z1,z2,z3,z5,z1334])]],
   [[(0,[z0,z1335,z2,z3,z5,z6]),(0,[z0,z68,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z436,z14])],[(0,[z0,z1,z2,z560,z5,z26]),(0,[z0,z1,z2,z3,z5,z1336]),(0,[z88,z1,z2,z3,z89,z53])],[(0,[z84,z140,z12,z2,z5,z6]),(0,[z0,z1,z2,z3,z5,z1337]),(0,[z0,z1,z67,z2,z3,z27])],[(0,[z0,z1,z2,z3,z5,z1338]),(0,[z0,z1339,z1,z2,z3,z6]),(0,[z0,z1,z2,z3,z52,z782])],[(0,[z84,z376,z12,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z1340]),(0,[z0,z1,z2,z3,z5,z1341])],[(0,[z0,z1,z24,z2,z3,z27])],[(0,[z25,z9,z0,z122,z3,z5]),(0,[z234,z0,z1,z2,z3,z124]),(0,[z0,z1,z3,z47,z750,z6])],[(0,[z0,z1,z2,z3,z1342,z6]),(0,[z54,z1,z121,z3,z5,z26]),(0,[z48,z59,z1,z2,z60,z5]),(0,[z88,z385,z1,z2,z3,z6]),(0,[z9,z0,z1,z1171,z3,z5]),(0,[z0,z1,z2,z5,z52,z791]),(0,[z31,z1,z2,z3,z5,z83])],[(0,[z0,z1343,z1,z2,z3,z5]),(0,[z151,z85,z2,z3,z5,z26]),(0,[z0,z1,z2,z200,z3,z5]),(0,[z0,z1,z2,z3,z5,z1344]),(0,[z0,z38,z1,z2,z3,z27]),(0,[z0,z1,z2,z3,z5,z1345]),(0,[z0,z1,z2,z3,z5,z1346])],[],[(0,[z0,z1,z2,z3,z5,z1347]),(0,[z0,z1,z2,z560,z5,z447]),(0,[z85,z735,z2,z3,z5,z6]),(0,[z192,z1,z2,z42,z5,z53]),(0,[z0,z72,z1,z2,z110,z26])],[(0,[z0,z1,z2,z3,z1348,z6]),(0,[z0,z374,z1,z515,z5,z6]),(0,[z0,z1349,z1,z2,z3,z5]),(0,[z0,z1,z2,z336,z5,z223]),(0,[z0,z1,z2,z3,z5,z1350]),(0,[z0,z311,z1,z2,z5,z510])],[(0,[z0,z1,z2,z1351,z3,z5]),(0,[z0,z1,z2,z3,z5,z1352]),(0,[z0,z1,z2,z3,z5,z1353]),(0,[z572,z1,z2,z3,z152,z6]),(0,[z0,z20,z1,z2,z3,z27]),(0,[z0,z72,z1,z2,z3,z27])],[(0,[z0,z1,z2,z3,z1354,z5]),(0,[z0,z28,z1,z3,z5,z675])],[(0,[z97,z1,z58,z3,z5,z153]),(0,[z0,z1,z2,z3,z5,z1355]),(0,[z9,z1,z2,z3,z5,z720]),(0,[z0,z1,z2,z3,z5,z1356]),(0,[z0,z1,z1357,z3,z5,z6])],[(0,[z0,z1,z295,z3,z5,z6]),(0,[z0,z1,z2,z1358,z3,z5]),(0,[z0,z1,z2,z3,z1359,z5]),(0,[z48,z1,z2,z3,z5,z458])]],
   [[(0,[z0,z173,z1,z2,z3,z474]),(0,[z0,z1,z2,z191,z188,z6]),(0,[z0,z1,z2,z1360,z5,z6])],[(0,[z75,z1,z2,z3,z152,z53]),(0,[z0,z1,z504,z3,z5,z26])],[(0,[z0,z1,z2,z3,z928,z6]),(0,[z9,z0,z1,z2,z3,z128]),(0,[z48,z31,z1,z2,z3,z5]),(1,[z0,z1,z2,z3,z27]),(0,[z0,z2,z3,z124,z52,z53])],[(0,[z0,z1,z2,z3,z5,z1361]),(0,[z234,z151,z1,z2,z3,z5]),(0,[z151,z735,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z1362]),(0,[z0,z1,z24,z10,z5,z26])],[(0,[z0,z1,z2,z1363,z5,z6]),(0,[z48,z80,z1,z2,z3,z5])],[(0,[z9,z0,z1364,z2,z3,z5]),(0,[z421,z0,z1,z2,z3,z157]),(0,[z0,z1,z2,z3,z5,z1365]),(0,[z0,z1,z2,z3,z900,z6])],[(0,[z0,z1366,z1,z2,z5,z6]),(0,[z0,z1,z2,z3,z5,z1367]),(0,[z0,z1,z2,z3,z27,z1368]),(0,[z0,z1369,z1,z2,z3,z5])],[(0,[z1370,z0,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z1371,z6]),(0,[z0,z1,z2,z3,z5,z1372])],[(0,[z54,z1,z121,z3,z5,z52]),(0,[z9,z0,z1,z2,z3,z760]),(0,[z227,z0,z1,z280,z3,z5]),(0,[z0,z49,z2,z3,z51,z6]),(0,[z0,z1,z2,z3,z110,z27])],[(0,[z0,z1,z2,z1241,z5,z6]),(0,[z0,z355,z1,z3,z5,z55]),(0,[z0,z1,z2,z3,z5,z1373]),(0,[z0,z175,z1,z2,z3,z27]),(0,[z0,z1,z2,z96,z5,z64])],[(0,[z84,z12,z2,z32,z5,z6]),(0,[z0,z1,z2,z3,z1374,z6]),(0,[z0,z1,z2,z3,z5,z1375]),(0,[z1376,z0,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z1027,z26]),(0,[z0,z680,z1,z3,z13,z6])],[(0,[z0,z140,z574,z1,z2,z5]),(0,[z0,z1,z2,z3,z5,z1377]),(0,[z0,z1,z2,z1378,z3,z5])],[(0,[z11,z0,z140,z1,z5,z6]),(0,[z0,z150,z1,z2,z3,z14]),(0,[z48,z0,z1,z2,z1379,z5]),(0,[z0,z1,z2,z3,z230,z1151]),(0,[z0,z1,z98,z3,z47,z15]),(0,[z0,z1,z2,z3,z444,z14])],[(0,[z9,z0,z1,z231,z3,z5]),(0,[z9,z0,z1,z2,z3,z407]),(0,[z31,z0,z1,z2,z3,z89]),(0,[z0,z1,z2,z3,z1380,z5]),(0,[z0,z1,z504,z3,z5,z286]),(0,[z0,z1,z218,z3,z5,z286])],[(0,[z0,z1,z2,z3,z5,z1381]),(0,[z0,z1,z2,z3,z5,z1382]),(0,[z8,z0,z1,z2,z36,z5]),(0,[z9,z0,z1,z2,z213,z170]),(0,[z0,z1,z2,z3,z33,z202]),(0,[z48,z609,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z433,z27]),(0,[z0,z20,z1,z3,z750,z6]),(0,[z0,z1,z2,z3,z828,z26])],[(0,[z0,z1,z2,z1063,z5,z6]),(0,[z0,z1,z2,z3,z545,z27]),(0,[z0,z1,z2,z3,z5,z1383]),(0,[z0,z1,z2,z5,z6,z1088]),(0,[z0,z1,z2,z3,z5,z1384])]],
   [[(0,[z0,z1,z515,z3,z5,z26]),(0,[z0,z1385,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z335]),(0,[z178,z0,z1,z2,z3,z124])],[(0,[z0,z1,z2,z3,z42,z27]),(0,[z0,z1,z1386,z2,z3,z5]),(0,[z0,z316,z2,z3,z5,z897])],[(0,[z0,z92,z69,z3,z5,z26]),(0,[z0,z1,z504,z3,z5,z52]),(0,[z0,z1,z218,z3,z5,z52]),(0,[z0,z1,z2,z213,z170,z333]),(0,[z0,z1,z2,z213,z170,z14])],[(0,[z11,z0,z1,z3,z5,z26]),(0,[z0,z1,z2,z3,z5,z1387]),(0,[z0,z104,z228,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z1388])],[(0,[z0,z272,z1,z2,z3,z26]),(0,[z0,z1,z2,z3,z157,z26]),(0,[z0,z1,z2,z3,z537,z26]),(0,[z1389,z0,z1,z2,z3,z5]),(0,[z0,z1,z44,z5,z13,z6]),(0,[z0,z1,z2,z3,z5,z15])],[(0,[z0,z1,z295,z32,z5,z6]),(0,[z48,z0,z20,z1,z3,z13]),(0,[z0,z1,z2,z1390,z3,z5]),(0,[z0,z1,z2,z557,z5,z52])],[(0,[z0,z173,z137,z2,z3,z6]),(0,[z0,z1,z2,z3,z343,z6])],[(0,[z48,z443,z1,z2,z3,z5]),(0,[z0,z1,z2,z1050,z5,z52])],[(0,[z0,z1391,z2,z3,z5,z6]),(0,[z0,z28,z1,z3,z5,z195])],[(0,[z0,z1,z2,z3,z5,z843]),(0,[z0,z1392,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z249]),(0,[z0,z2,z3,z5,z433,z57]),(0,[z0,z1,z2,z3,z5,z1393])],[(0,[z0,z1,z2,z3,z5,z1394]),(0,[z0,z1,z2,z3,z5,z105]),(0,[z9,z625,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z1395]),(0,[z0,z16,z197,z1,z191,z5]),(0,[z0,z1,z2,z3,z306,z14])],[(0,[z0,z1,z2,z560,z5,z53]),(0,[z0,z1,z2,z3,z367,z27]),(0,[z0,z1,z2,z30,z5,z409]),(0,[z0,z1,z2,z1396,z3,z6]),(0,[z0,z1,z2,z5,z787,z6]),(0,[z1397,z0,z1,z2,z3,z5]),(0,[z0,z126,z2,z3,z5,z148])],[(0,[z9,z0,z1,z2,z3,z1398]),(0,[z0,z1,z2,z3,z5,z1399]),(0,[z0,z1,z98,z3,z47,z26]),(0,[z0,z1,z67,z3,z5,z29]),(0,[z1400,z0,z1,z2,z3,z5])],[(0,[z0,z1,z228,z2,z3,z33]),(0,[z0,z173,z2,z3,z147,z249]),(0,[z0,z1,z2,z3,z5,z1401]),(0,[z795,z0,z1,z2,z3,z27])],[(0,[z0,z1,z2,z3,z1402,z5]),(0,[z0,z92,z1,z2,z3,z27]),(0,[z0,z1,z2,z213,z170,z6])],[(0,[z0,z1,z2,z3,z5,z1403]),(0,[z0,z1,z2,z3,z47,z33]),(0,[z0,z1404,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z1405])]],
   [[(0,[z0,z1,z2,z3,z5,z1406])],[(0,[z0,z1,z58,z2,z3,z27]),(0,[z0,z1,z2,z3,z230,z14]),(0,[z0,z1,z2,z3,z5,z774])],[(0,[z0,z1,z2,z3,z1407,z6]),(0,[z151,z85,z2,z3,z5,z53]),(0,[z0,z1408,z1,z2,z3,z5]),(0,[z75,z68,z1,z2,z3,z152]),(0,[z0,z1,z2,z3,z5,z1409]),(0,[z1410,z0,z1,z2,z3,z5]),(0,[z0,z1,z2,z44,z47,z6])],[(0,[z0,z1,z2,z3,z1411,z6]),(0,[z97,z0,z1,z2,z3,z27]),(0,[z0,z1,z3,z5,z1412,z6]),(0,[z0,z1,z2,z3,z147,z250])],[(0,[z246,z1,z2,z3,z89,z6]),(0,[z48,z0,z72,z1,z2,z110]),(0,[z0,z1,z2,z30,z299,z5]),(1,[z0,z1,z2,z3,z872]),(0,[z0,z72,z1,z2,z110,z53]),(0,[z0,z347,z2,z3,z5,z52]),(0,[z0,z1413,z1,z2,z3,z5])],[(0,[z84,z515,z12,z3,z5,z6]),(0,[z1414,z0,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z1415]),(0,[z0,z1,z2,z3,z5,z1416])],[(0,[z0,z1,z24,z2,z3,z33]),(0,[z0,z1,z2,z3,z583,z14])],[(0,[z75,z0,z1,z2,z3,z250]),(0,[z0,z68,z1,z2,z3,z123]),(0,[z88,z1,z2,z3,z89,z553]),(1,[z0,z747,z1,z2,z3]),(0,[z1417,z0,z1,z2,z3,z5]),(0,[z0,z49,z2,z3,z871,z6]),(0,[z1418,z0,z1,z2,z3,z5])],[(0,[z0,z1,z1419,z2,z3,z5]),(0,[z48,z9,z1,z2,z3,z128]),(0,[z48,z0,z1,z2,z3,z27]),(0,[z0,z1,z2,z3,z188,z26]),(0,[z0,z72,z1,z2,z787,z6])],[(0,[z0,z1,z2,z3,z1420,z6]),(1,[z1,z2,z739,z5,z6]),(0,[z0,z49,z330,z2,z3,z6]),(0,[z0,z1,z2,z3,z36,z33]),(0,[z0,z1,z2,z37,z3,z33]),(0,[z0,z38,z1,z2,z3,z33]),(0,[z80,z1,z2,z3,z5,z255])],[(0,[z203,z0,z1,z2,z3,z33])],[(0,[z48,z0,z1,z2,z32,z5]),(0,[z0,z1,z2,z1379,z5,z6]),(0,[z0,z2,z3,z5,z6,z897]),(0,[z0,z1,z2,z3,z5,z1421]),(0,[z0,z1,z3,z5,z6,z1246])],[(0,[z0,z141,z1,z504,z3,z6])],[(0,[z0,z1,z2,z721,z5,z6]),(0,[z0,z140,z376,z1,z2,z5]),(0,[z0,z1,z2,z3,z5,z1306]),(0,[z0,z1,z24,z10,z5,z53]),(0,[z0,z1,z98,z3,z47,z52]),(0,[z0,z1,z2,z3,z230,z6]),(0,[z0,z1,z1422,z2,z3,z5])],[(0,[z0,z1,z2,z3,z1423,z5]),(0,[z0,z316,z2,z3,z124,z52]),(1,[z0,z1,z2,z787,z6])],[(0,[z0,z1,z2,z3,z5,z1424]),(0,[z0,z1,z3,z5,z750,z6])]],
   [[(0,[z0,z376,z1,z2,z3,z5]),(0,[z0,z1,z1425,z3,z5,z6])],[(0,[z9,z0,z1,z2,z3,z1426]),(0,[z1427,z0,z1,z2,z3,z5]),(0,[z1428,z0,z1,z2,z3,z5])],[(0,[z0,z615,z1,z2,z3,z26]),(0,[z0,z49,z2,z3,z51,z91]),(0,[z0,z1,z2,z3,z174,z343])],[(0,[z0,z1429,z1,z3,z5,z6]),(1,[z0,z1,z2,z3,z33]),(0,[z0,z1,z2,z3,z5,z1430]),(0,[z0,z1,z2,z3,z5,z1431]),(0,[z0,z337,z2,z3,z5,z53]),(0,[z0,z372,z2,z3,z5,z52]),(0,[z0,z1,z2,z3,z5,z1432]),(0,[z0,z1,z401,z3,z5,z29])],[(0,[z0,z1433,z1,z2,z3,z5])],[(0,[z0,z1,z2,z3,z5,z52]),(0,[z0,z1,z2,z560,z428,z6]),(0,[z0,z1,z2,z3,z5,z1434]),(0,[z0,z1,z2,z3,z5,z1435]),(0,[z1436,z0,z1,z2,z3,z5]),(0,[z0,z175,z2,z3,z5,z57])],[(0,[z0,z1,z295,z3,z5,z14]),(0,[z0,z1,z156,z2,z3,z5]),(0,[z59,z1,z2,z739,z5,z6]),(0,[z1437,z0,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z51,z250]),(0,[z0,z1,z2,z3,z5,z1438]),(0,[z0,z2,z3,z5,z52,z590])],[(0,[z0,z1439,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z208,z26]),(0,[z0,z1,z2,z3,z5,z1440])],[(0,[z0,z1,z995,z3,z5,z6]),(0,[z0,z1,z3,z5,z52,z1031]),(0,[z0,z1,z1101,z3,z5,z52])],[(0,[z0,z1,z228,z2,z3,z5]),(0,[z0,z1,z2,z81,z3,z33]),(0,[z0,z1,z2,z3,z33,z110]),(0,[z0,z173,z2,z3,z147,z52]),(0,[z0,z1,z2,z3,z188,z52])],[(0,[z0,z1,z515,z3,z5,z53]),(0,[z0,z1441,z1,z2,z5,z6]),(0,[z0,z1442,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z123,z250]),(0,[z0,z20,z1,z3,z13,z52])],[(0,[z0,z1,z2,z3,z5,z1443]),(0,[z0,z1444,z1,z2,z3,z6]),(0,[z0,z72,z1,z2,z44,z6]),(0,[z0,z1,z67,z3,z5,z327])],[(0,[z0,z1,z2,z3,z1445,z33]),(0,[z0,z92,z69,z3,z5,z53]),(0,[z0,z1,z2,z10,z188,z6]),(0,[z0,z1,z2,z1446,z3,z5]),(0,[z0,z974,z1,z3,z5,z6])],[(0,[z11,z0,z1,z3,z5,z53]),(0,[z0,z574,z374,z1,z2,z5]),(0,[z0,z1,z2,z3,z584,z26]),(0,[z0,z49,z1,z2,z3,z26]),(0,[z320,z0,z1,z3,z13,z6])],[(0,[z0,z272,z1,z2,z3,z53]),(0,[z0,z1,z2,z3,z5,z1447]),(0,[z0,z1,z2,z3,z5,z1448]),(0,[z0,z1,z2,z3,z5,z1449]),(0,[z0,z1,z2,z3,z5,z1450]),(0,[z1451,z0,z1,z2,z3,z5]),(0,[z0,z2,z815,z50,z5,z6]),(0,[z0,z1,z2,z689,z170,z6])],[(0,[z9,z0,z1,z2,z3,z428]),(0,[z0,z1,z2,z3,z1452,z422]),(0,[z48,z0,z1,z2,z3,z230]),(0,[z25,z0,z122,z3,z5,z14]),(0,[z0,z49,z2,z3,z51,z14]),(0,[z0,z1139,z1,z2,z5,z26])]],
   [[(0,[z0,z1,z1453,z3,z5,z6]),(0,[z59,z0,z1,z2,z3,z33]),(0,[z9,z0,z1392,z2,z3,z5]),(0,[z0,z477,z2,z3,z5,z52])],[(0,[z735,z12,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z1008,z6])],[(0,[z88,z0,z1,z2,z3,z250]),(0,[z9,z0,z1,z2,z3,z755]),(0,[z0,z198,z228,z2,z3,z5]),(0,[z0,z1,z2,z3,z188,z389]),(0,[z0,z1,z363,z3,z5,z99])],[(0,[z0,z1,z2,z3,z5,z1454]),(0,[z0,z1455,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z1456]),(0,[z0,z1,z2,z3,z5,z1457])],[(0,[z0,z1,z2,z3,z5,z1458]),(0,[z0,z1,z218,z3,z5,z26])],[(0,[z0,z1,z2,z739,z5,z6]),(0,[z0,z1,z2,z3,z5,z1459]),(0,[z0,z1460,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z398])],[(0,[z9,z0,z1,z515,z3,z5]),(0,[z0,z1,z2,z3,z5,z1461]),(0,[z1462,z0,z1,z2,z3,z5]),(0,[z0,z141,z197,z1,z2,z3])],[(0,[z0,z1,z242,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z250]),(0,[z0,z1,z2,z557,z5,z26])],[(0,[z0,z1,z2,z3,z1426,z6]),(0,[z0,z1,z2,z134,z3,z27]),(0,[z0,z1,z2,z3,z1238,z52])],[(0,[z0,z1,z2,z3,z6,z843]),(0,[z9,z0,z92,z69,z3,z5]),(0,[z0,z1,z2,z3,z33,z255]),(0,[z0,z1,z2,z3,z1463,z6])],[(0,[z0,z1,z2,z3,z5,z1464])],[(0,[z1,z2,z3,z724,z152,z6]),(0,[z25,z0,z122,z3,z5,z6])],[(0,[z0,z1219,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z1203,z6]),(0,[z192,z508,z1,z2,z5,z6]),(0,[z0,z1,z2,z37,z5,z64]),(0,[z9,z1,z2,z3,z5,z201]),(0,[z0,z716,z1,z2,z3,z6])],[(0,[z0,z1,z2,z3,z5,z1465]),(0,[z0,z1,z2,z3,z5,z1466]),(0,[z48,z0,z747,z1,z2,z3]),(0,[z0,z1,z2,z3,z5,z1467]),(0,[z0,z2,z3,z5,z53,z573]),(0,[z0,z1,z2,z3,z343,z14])],[(0,[z0,z1,z231,z3,z5,z14]),(0,[z0,z1,z2,z1468,z5,z6]),(0,[z0,z272,z1,z515,z3,z6]),(0,[z365,z0,z242,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z1469]),(0,[z0,z1,z2,z44,z5,z52]),(0,[z0,z1,z2,z3,z123,z828])],[(0,[z0,z0,z1,z2,z3,z33]),(0,[z0,z1,z2,z3,z5,z1470])]],
   [[(0,[z0,z1,z3,z5,z1471,z6]),(0,[z0,z2,z3,z5,z638,z53])],[(0,[z48,z0,z141,z1,z2,z3]),(0,[z25,z0,z122,z3,z5,z431]),(0,[z1472,z0,z1,z2,z3,z5])],[(0,[z0,z1,z2,z1473,z3,z6]),(0,[z0,z1,z2,z3,z5,z1474]),(0,[z312,z0,z1,z2,z267,z5]),(0,[z0,z1,z2,z3,z5,z1475])],[(0,[z59,z501,z1,z2,z5,z6]),(0,[z207,z31,z1,z2,z3,z5]),(0,[z0,z1,z2,z122,z3,z33])],[(0,[z0,z1,z2,z3,z548,z26]),(0,[z1476,z0,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z14,z526])],[(0,[z0,z1,z2,z5,z1477,z6]),(0,[z59,z1,z2,z60,z5,z52]),(0,[z0,z1,z2,z3,z152,z26]),(0,[z48,z0,z1,z218,z3,z5])],[(0,[z0,z1,z2,z3,z1398,z6]),(0,[z0,z1,z2,z3,z5,z1478]),(0,[z0,z1,z2,z1479,z3,z5]),(0,[z0,z1,z2,z3,z5,z1480]),(0,[z0,z1,z2,z3,z5,z1481])],[(0,[z0,z1,z2,z3,z5,z1482])],[(0,[z0,z1,z2,z3,z5,z1109]),(0,[z0,z1,z2,z3,z5,z1483])],[(0,[z0,z1,z2,z3,z5,z1484]),(0,[z48,z0,z1,z2,z3,z33]),(0,[z0,z1,z2,z3,z1485,z5]),(0,[z80,z0,z1,z2,z3,z912])],[(0,[z0,z1,z231,z3,z5,z6]),(0,[z0,z1,z2,z3,z407,z6]),(0,[z0,z1,z2,z1486,z5,z6]),(0,[z0,z1,z2,z3,z5,z1487]),(0,[z0,z1,z2,z3,z5,z1488]),(0,[z136,z9,z1,z2,z3,z5])],[(0,[z84,z12,z295,z3,z5,z6]),(0,[z84,z48,z12,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z1489]),(0,[z0,z1,z2,z3,z5,z1490]),(0,[z0,z674,z2,z3,z5,z52]),(0,[z0,z1,z2,z3,z1491,z27]),(0,[z0,z1,z2,z3,z5,z828])],[(0,[z0,z1492,z1,z2,z3,z5]),(0,[z0,z2,z3,z5,z52,z635]),(0,[z0,z173,z1,z2,z3,z148])],[(0,[z1,z2,z3,z724,z5,z6]),(0,[z88,z136,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z1493]),(0,[z0,z1,z2,z10,z3,z27])],[(0,[z0,z1,z2,z3,z5,z1494]),(0,[z0,z1,z2,z3,z123,z367]),(0,[z0,z1,z2,z3,z5,z769])],[(0,[z0,z1,z2,z3,z5,z433]),(0,[z0,z1,z2,z213,z217,z6])]],
   [[(0,[z0,z1,z2,z3,z5,z1495]),(0,[z0,z1,z1496,z2,z3,z5]),(0,[z0,z355,z1,z3,z5,z202]),(0,[z0,z1,z2,z3,z5,z1497])],[(0,[z9,z0,z1,z763,z3,z5]),(0,[z1498,z0,z1,z2,z3,z5]),(0,[z80,z0,z1,z2,z3,z872]),(0,[z0,z120,z2,z3,z5,z52])],[(0,[z0,z1,z2,z3,z5,z1499]),(0,[z0,z1,z2,z3,z5,z1500]),(0,[z9,z0,z1439,z2,z3,z5]),(0,[z9,z0,z103,z2,z50,z5]),(0,[z0,z1,z2,z3,z1501,z5]),(0,[z0,z1,z2,z3,z5,z1502])],[(0,[z0,z141,z1,z2,z110,z6])],[(0,[z54,z1,z121,z3,z5,z53]),(0,[z0,z1,z2,z3,z5,z1503])],[(0,[z0,z140,z1,z2,z5,z14]),(0,[z0,z1,z2,z3,z33,z26]),(0,[z0,z1,z2,z3,z5,z1504]),(0,[z0,z747,z1,z2,z3,z6]),(0,[z0,z1505,z1,z2,z3,z5]),(1,[z0,z49,z2,z3,z474]),(0,[z0,z1,z2,z3,z1506,z27]),(0,[z0,z1,z2,z3,z202,z27]),(0,[z0,z1,z2,z3,z5,z1507]),(0,[z1508,z0,z1,z2,z3,z5]),(0,[z0,z66,z1,z2,z5,z510])],[(0,[z0,z1,z3,z5,z6,z1228]),(0,[z0,z1,z67,z2,z3,z33]),(0,[z0,z1,z2,z3,z255,z27]),(0,[z0,z143,z2,z3,z5,z52])],[(0,[z0,z1,z2,z3,z5,z26]),(0,[z0,z1,z2,z3,z128,z6]),(0,[z0,z1,z2,z3,z33,z1509]),(0,[z9,z0,z16,z1,z191,z5]),(0,[z0,z1510,z1,z2,z3,z5]),(0,[z25,z0,z806,z3,z5,z6]),(0,[z1511,z1,z2,z3,z5,z6])],[(0,[z54,z48,z1,z121,z3,z5]),(0,[z0,z1,z2,z3,z715,z6])],[(0,[z0,z1512,z1,z3,z5,z6]),(0,[z0,z1364,z2,z3,z5,z6]),(0,[z75,z1,z2,z3,z152,z214]),(0,[z0,z1,z2,z3,z33,z285]),(0,[z0,z104,z1,z2,z3,z27]),(0,[z0,z1,z1513,z2,z3,z27]),(0,[z0,z1,z2,z5,z64,z769])],[(0,[z0,z1514,z1,z2,z3,z5]),(0,[z1515,z0,z1,z2,z3,z5])],[(0,[z0,z1516,z1,z2,z3,z6]),(0,[z0,z1,z2,z3,z5,z367]),(0,[z0,z173,z2,z3,z147,z26]),(0,[z0,z1,z2,z557,z5,z404])],[(0,[z11,z0,z374,z1,z5,z6]),(0,[z0,z20,z1,z3,z13,z26])],[(0,[z0,z1,z2,z1517,z5,z6]),(0,[z0,z1,z2,z3,z89,z26]),(0,[z0,z1,z2,z3,z414,z14]),(0,[z0,z1,z2,z3,z27,z1518])],[(0,[z0,z1,z1519,z2,z3,z5]),(0,[z0,z1,z1520,z2,z3,z33]),(0,[z0,z1,z2,z3,z5,z1521]),(0,[z1522,z0,z1,z2,z3,z5]),(0,[z0,z1,z504,z3,z5,z53]),(0,[z0,z1,z218,z3,z5,z53])],[(0,[z0,z1,z3,z1523,z5,z6]),(0,[z0,z1,z2,z5,z6,z945]),(0,[z0,z1524,z2,z3,z5,z6]),(0,[z54,z0,z1,z2,z3,z27]),(0,[z48,z0,z1,z24,z10,z5])]],
   [[(0,[z0,z1,z231,z32,z5,z6]),(0,[z0,z1,z2,z32,z407,z6]),(0,[z0,z20,z1,z2,z3,z33]),(0,[z0,z72,z1,z2,z3,z33]),(0,[z0,z1,z2,z3,z5,z1525]),(0,[z0,z141,z1,z2,z3,z1526])],[(0,[z0,z140,z1,z2,z5,z6]),(0,[z0,z92,z239,z3,z5,z6]),(0,[z0,z1,z2,z3,z152,z474]),(0,[z0,z1,z2,z3,z89,z714]),(0,[z0,z1,z2,z557,z5,z53]),(0,[z0,z1527,z1,z2,z3,z5])],[(0,[z0,z272,z1,z2,z3,z835]),(0,[z0,z1528,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z93]),(0,[z0,z141,z1,z2,z3,z52]),(0,[z0,z1,z504,z3,z170,z6])],[(0,[z84,z374,z12,z2,z5,z6]),(0,[z1,z771,z121,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z1529]),(0,[z0,z1,z2,z3,z5,z1530]),(0,[z0,z1,z67,z3,z424,z5]),(0,[z0,z1,z2,z3,z5,z286])],[(0,[z0,z1,z2,z3,z5,z809]),(0,[z0,z16,z1,z174,z191,z5]),(0,[z0,z1,z2,z3,z593,z26]),(0,[z0,z1,z2,z3,z201,z26])],[(0,[z48,z0,z1,z2,z3,z5]),(0,[z0,z1,z2,z1531,z5,z6]),(0,[z0,z1532,z1,z2,z3,z5]),(0,[z0,z1533,z1,z2,z3,z5]),(0,[z0,z2,z3,z5,z53,z474]),(0,[z962,z0,z1,z2,z3,z27])],[(0,[z0,z1534,z1,z2,z3,z5]),(0,[z97,z1,z58,z3,z5,z14]),(0,[z0,z173,z1,z2,z3,z214]),(0,[z0,z1,z2,z3,z33,z52]),(0,[z0,z1,z2,z3,z5,z1526]),(0,[z0,z309,z2,z3,z5,z474])],[(0,[z0,z1,z2,z3,z33,z314]),(0,[z0,z1,z2,z3,z5,z1535])],[(0,[z0,z1,z504,z213,z5,z6])],[(0,[z0,z1,z2,z121,z3,z27]),(0,[z9,z0,z1,z2,z1097,z5]),(0,[z0,z1,z2,z134,z3,z33]),(0,[z0,z1,z2,z3,z5,z1536])],[(0,[z0,z1,z2,z3,z1452,z6]),(0,[z0,z1537,z1,z2,z3,z5]),(0,[z0,z1,z2,z3,z5,z1538])],[(0,[z0,z1,z2,z3,z5,z1539])],[(0,[z48,z0,z1,z2,z560,z5]),(0,[z0,z1540,z2,z3,z5,z6]),(0,[z0,z1,z2,z3,z5,z1541]),(0,[z80,z1,z2,z3,z5,z342]),(0,[z0,z1,z2,z3,z5,z1542]),(0,[z0,z28,z1,z461,z3,z5])],[(0,[z0,z1,z2,z32,z5,z26]),(0,[z0,z1263,z1,z2,z3,z6]),(0,[z0,z1,z2,z3,z1543,z5]),(0,[z0,z1,z2,z213,z3,z27])],[(0,[z0,z1,z2,z3,z314,z27]),(0,[z0,z1,z1544,z2,z3,z5])],[(0,[z0,z1,z2,z3,z5,z1545]),(0,[z0,z1,z2,z3,z1223,z52]),(0,[z0,z1,z2,z3,z5,z820])]]]

def SA : ℕ × List W → Bool := fun c => !inB2 16 512 bkA c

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
theorem pb0 : chunkB SB 1 ((bkA.flatten.flatten.drop 0).take 489) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb1 : chunkB SB 1 ((bkA.flatten.flatten.drop 489).take 484) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb2 : chunkB SB 1 ((bkA.flatten.flatten.drop 973).take 487) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb3 : chunkB SB 1 ((bkA.flatten.flatten.drop 1460).take 77) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pbend : ((bkA.flatten.flatten.drop 1537)).isEmpty = true := by
  decide +kernel

theorem windowsB : windowsG (chunkB SB 1) bkA.flatten.flatten 0 [489, 484, 487, 77] = true :=
  windowsG_cons pb0 (windowsG_cons pb1 (windowsG_cons pb2 (windowsG_cons pb3 (windowsG_nil pbend))))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc0 : chunkOK 5 ((bkB.flatten.drop 0).take 85).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc1 : chunkOK 5 ((bkB.flatten.drop 85).take 89).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc2 : chunkOK 5 ((bkB.flatten.drop 174).take 96).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc3 : chunkOK 5 ((bkB.flatten.drop 270).take 103).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc4 : chunkOK 5 ((bkB.flatten.drop 373).take 89).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc5 : chunkOK 5 ((bkB.flatten.drop 462).take 50).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pcend : ((bkB.flatten.drop 512)).isEmpty = true := by
  decide +kernel

theorem windowsC : windowsF 5 bkB.flatten 0 [85, 89, 96, 103, 89, 50] = true :=
  windowsF_cons pc0 (windowsF_cons pc1 (windowsF_cons pc2 (windowsF_cons pc3 (windowsF_cons pc4 (windowsF_cons pc5 (windowsF_nil pcend))))))

theorem reject : search 8 rows = false :=
  search_false_C2 (dp := 0) (J := 5) (d := 2) (g1 := 16) (nb1 := 512) (g2 := 16) (nb2 := 512) (by norm_num) gf windowsC windowsB windowsA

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

end PEqualNP.Outside.L_meta_88275

theorem PEqualNP.Outside.L_meta_88275 :
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4008241832 * 2 ^ 32 + 4008241288) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4008241832 * 2 ^ 32 + 4008241288) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_88275.solve