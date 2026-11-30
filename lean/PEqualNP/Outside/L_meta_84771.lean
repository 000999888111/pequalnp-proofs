import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_84771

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
  Nat.testBit (3939035328 * 2 ^ 32 + 3938484224) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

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
  [(0x6138e1df80dbe1d2#64 ++ 0x0984e3877e036f87#64 ++ 0xf3f9e3ff81ffe3fd#64 ++ 0xb7cfe78ffe07ff8f#64 : BitVec 256),
   (0x34836c2db6386ec8#64 ++ 0x80d20db0b6d8e1bb#64 ++ 0xfc8ffc3ffe38ffd7#64 ++ 0xdbf23ff0fff8e3ff#64 : BitVec 256),
   (0x0b0c16c2dbc0b746#64 ++ 0x402c305b0b6f02dd#64 ++ 0xff0e1fc3ffc0ffe6#64 ++ 0xfbfc387f0fff03ff#64 : BitVec 256),
   (0x1ed01f740f6d0381#64 ++ 0xc47b407dd03db40e#64 ++ 0x7ff01ffc0fff03f8#64 ++ 0xfdffc07ff03ffc0f#64 : BitVec 256),
   (0xcfefa0000db6d800#64 ++ 0x233fbe800036db60#64 ++ 0xefffe0000ffffc3f#64 ++ 0x1fbfff80003ffff0#64 : BitVec 256),
   (0xdfffdbbb60000000#64 ++ 0x1f7fff6eed800000#64 ++ 0x5ffffffff000003f#64 ++ 0xe17fffffffc00000#64 : BitVec 256)]

def witness : Circuit :=
  ⟨[⟨.and, [0, 3]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [7, 2]⟩, ⟨.and, [1, 8]⟩, ⟨.and, [6, 9]⟩, ⟨.or, [10, 4]⟩, ⟨.or, [6, 9]⟩, ⟨.and, [2, 5]⟩, ⟨.or, [13, 11]⟩, ⟨.and, [12, 14]⟩], 15⟩

def mkw (a b c d : BitVec 64) : W := a ++ b ++ c ++ d

def z0 : W := mkw 0x0010015400490180 0x0000400550012406 0x73f003fc01ff03f8 0xb5cfc00ff007fc0f

def z1 : W := mkw 0x0b0c16c2dbc0b746 0x402c305b0b6f02dd 0xff0e1fc3ffc0ffe6 0xfbfc387f0fff03ff

def z2 : W := mkw 0x14d00934042d0081 0x84534024d010b402 0x00f0003c003f0018 0x0403c000f000fc00

def z3 : W := mkw 0x34836c2db6386ec8 0x80d20db0b6d8e1bb 0xfc8ffc3ffe38ffd7 0xdbf23ff0fff8e3ff

def z4 : W := mkw 0x6138e1df80dbe1d2 0x0984e3877e036f87 0xf3f9e3ff81ffe3fd 0xb7cfe78ffe07ff8f

def z5 : W := mkw 0xcfefa0000db6d800 0x233fbe800036db60 0xefffe0000ffffc3f 0x1fbfff80003ffff0

def z6 : W := mkw 0xdfffdbbb60000000 0x1f7fff6eed800000 0x5ffffffff000003f 0xe17fffffffc00000

def z7 : W := mkw 0x1ed01f740f6d0381 0xc47b407dd03db40e 0x7ff01ffc0fff03f8 0xfdffc07ff03ffc0f

def z8 : W := mkw 0x4138e19b0092c000 0x0904e3866c024b00 0xf3f9e3ff81ffe03d 0xb7cfe78ffe07ff80

def z9 : W := mkw 0x14800c2406280280 0x805200309018a00a 0x7c801c3c0e3803d0 0xd9f20070f038e00f

def z10 : W := mkw 0x3ed37f7dbf7d6fc9 0xc4fb4dfdf6fdf5bf 0xffffffffffffffff 0xffffffffffffffff

def z11 : W := mkw 0x6b3cf7dfdbdbf7d6 0x49acf3df7f6f6fdf 0xffffffffffffffff 0xffffffffffffffff

def z12 : W := mkw 0xc4e3a00004364800 0x23138e800010d920 0x00f1e000003f0019 0x0403c7800000fc00

def z13 : W := mkw 0xdfffc93920000000 0x1f7fff24e4800000 0x4fffe03c0000003f 0x013fff80f0000000

def z14 : W := mkw 0x1ec01e200f240201 0xc47b0078803c9008 0x0c001c000e000000 0x4830007000380000

def z15 : W := mkw 0x6128e08b8092e052 0x0984a3822e024b81 0x8009e0038000e005 0x020027800e000380

def z16 : W := mkw 0x1ed03f740fffdb81 0xe47b40fdd03fff6e 0xfff01ffc0ffffff8 0xffffc07ff03fffff

def z17 : W := mkw 0x0000040092002640 0x0000001002480099 0xfc0e1c03fe00ffc6 0xdbf038700ff803ff

def z18 : W := mkw 0x14d0093000000000 0x04534024c0000000 0x00f0003c00000018 0x0003c000f0000000

def z19 : W := mkw 0xcb6c92c249c69106 0x632db24b09271a44 0x037003c001c70028 0x240dc00f00071c00

def z20 : W := mkw 0x2010615d805961c0 0x0080418576016587 0xf3f9e3ff81ffe3fd 0xb7cfe78ffe07ff8f

def z21 : W := mkw 0x30105f7db24927c9 0xc4c0417df6c9249f 0x10001ffff00003c0 0xe040007fffc0000f

def z22 : W := mkw 0x2000600980106040 0x0080018026004181 0x8009e0038000e005 0x020027800e000380

def z23 : W := mkw 0x9ec71e206f240201 0xd67b1c7881bc9008 0x0c061c007e000002 0x4830187001f80000

def z24 : W := mkw 0x1ed35f7d2f6d0381 0xc47b4d7df4bdb40e 0x7fffffffffff03ff 0xfdfffffffffffc0f

def z25 : W := mkw 0x2000204480dbe1d2 0x0080008112036f87 0xa000000001ffe3c0 0x168000000007ff8f

def z26 : W := mkw 0xdffffbbb6db6d800 0x3f7fffeeedb6db60 0xfffffffffffffc3f 0xfffffffffffffff0

def z27 : W := mkw 0x613ce1dfd0dbf5d6 0x0984f3877f436fd7 0xf3ffe3fff1ffffff 0xb7cfff8fffc7ffff

def z28 : W := mkw 0x1f8f5aab60000000 0x007e3d6aad800000 0x5f8ffffff0000037 0xe17e3fffffc00000

def z29 : W := mkw 0x010800c280c0a142 0x000420030a030285 0xf30803c381c0e3e4 0xb3cc200f0e07038f

def z30 : W := mkw 0x4b3c93d249c39116 0x492cf24f49270e44 0x037003c001c70028 0x240dc00f00071c00

def z31 : W := mkw 0x0b0c128240000000 0x002c304a09000000 0x5f0e1fc3f0000026 0xe17c387f0fc00000

def z32 : W := mkw 0xdfffdffbfbc0b746 0x5f7fff7fefef02dd 0xffffffffffc0ffff 0xfbffffffffff03ff

def z33 : W := mkw 0x000000000d240000 0x0000000000349000 0x200000000fff0000 0x1c800000003ffc00

def z34 : W := mkw 0x14830c2036200e08 0x80520c3080d88038 0x0c061c007e001c02 0x4830187001f80070

def z35 : W := mkw 0x1ed31f743f6d0f89 0xc47b4c7dd0fdb43e 0x7ff61ffc7fff1ffa 0xfdffd87ff1fffc7f

def z36 : W := mkw 0x9ed71f746f6d0381 0xd67b5c7dd1bdb40e 0x7ff61ffc7fff03fa 0xfdffd87ff1fffc0f

def z37 : W := mkw 0x1ed05fff6f6d0381 0xdc7b417ffdbdb40e 0x7ff01fffffff03f8 0xfdffc07ffffffc0f

def z38 : W := mkw 0xc060800000060000 0x2301820000001800 0x0070000000070008 0x0401c00000001c00

def z39 : W := mkw 0x0a0416005b001604 0x40281058016c0058 0x0c061c007e001c02 0x4830187001f80070

def z40 : W := mkw 0x6030e11d001b4090 0x0980c38474006d02 0x00f1e03c003f0019 0x0403c780f000fc00

def z41 : W := mkw 0x6030e15d80dbe1d2 0x0980c38576036f87 0xa0f1e03c01ffe3d9 0x1683c780f007ff8f

def z42 : W := mkw 0xc4e3a0000db6d800 0x23138e800036db60 0xa0f1e0000ffffc19 0x1e83c780003ffff0

def z43 : W := mkw 0x10101f7402490381 0xc440407dd009240e 0x10001ffc000003c0 0xe040007ff000000f

def z44 : W := mkw 0xdfffbf740fffdb81 0xe77ffefdd03fff6e 0xfffffffc0fffffff 0xfffffffff03fffff

def z45 : W := mkw 0x0a501354094d0181 0x4429404d50253406 0x73f003fc01ff03f8 0xb5cfc00ff007fc0f

def z46 : W := mkw 0x8ec700000d241800 0x223b1c0000349060 0x0c0600000e001c02 0x0830180000380070

def z47 : W := mkw 0x9ed71f740f6d1b81 0xe67b5c7dd03db46e 0x7ff61ffc0fff1ffa 0xfdffd87ff03ffc7f

def z48 : W := mkw 0x200024449ff8ffce 0xc0800091127fe3ff 0xa00000000ff8ffc0 0x1a800000003fe3ff

def z49 : W := mkw 0xcfef96c2dbc0b746 0x433fbe5b0b6f02dd 0xffffffc3ffc0ffff 0xfbffffff0fff03ff

def z50 : W := mkw 0x14d00974046d0181 0x84534025d011b406 0x73f003fc01ff03f8 0xb5cfc00ff007fc0f

def z51 : W := mkw 0x0b1c17d6dbc9b7c6 0x402c705f5b6f26df 0xfffe1ffffffffffe 0xfffff87fffffffff

def z52 : W := mkw 0xc12fa0000092d800 0x2304be8000024b60 0x800fe0000000fc07 0x02003f80000003f0

def z53 : W := mkw 0xcfefb2824db6d800 0x233fbeca0936db60 0xffffffc3fffffc3f 0xffffffff0ffffff0

def z54 : W := mkw 0x4138c1df00490180 0x0904e3077c012406 0x73f9e3ff81ff03fd 0xb5cfe78ffe07fc0f

def z55 : W := mkw 0x000004440f6d0381 0xc0000011103db40e 0x200000000fff03c0 0x1c800000003ffc0f

def z56 : W := mkw 0xc12fc08b60000000 0x1b04bf022d800000 0x000fe003f0000007 0x00003f800fc00000

def z57 : W := mkw 0xcb6c800009869000 0x232db20000261a40 0x0370000001c70028 0x040dc00000071c00

def z58 : W := mkw 0xffefec2dbfbefec8 0xa3ffbfb0b6fefbfb 0xfffffc3fffffffff 0xdffffff0ffffffff

def z59 : W := mkw 0x4128a0000092c000 0x0104a28000024b00 0xe3f9e00001ffe03d 0x178fe7800007ff80

def z60 : W := mkw 0x010c0082d080b446 0x000430020b4202d1 0x800e0003f000fc06 0x020038000fc003f0

def z61 : W := mkw 0x6030e15d005b4190 0x0980c38574016d06 0x73f1e3fc01ff03f9 0xb5cfc78ff007fc0f

def z62 : W := mkw 0x210860cf80d8e1c2 0x008421833e036387 0xf389e3ff81f8e3f5 0xb3ce278ffe07e38f

def z63 : W := mkw 0x2000600d801860c0 0x0080018036006183 0xf089e03f8038e3d5 0x93c22780fe00e38f

def z64 : W := mkw 0x75bbedffb6fbefda 0x89d6efb7fedbefbf 0xffffffffffffffff 0xffffffffffffffff

def z65 : W := mkw 0x30004c2db20826c8 0x80c00130b6c8209b 0x10001c3ff00003c0 0xc0400070ffc0000f

def z66 : W := mkw 0xcb2fd28b60000000 0x1b2cbf4a2d800000 0x5f0fffc3f0000027 0xe17c3fff0fc00000

def z67 : W := mkw 0x94c3082020000000 0x16530c2080800000 0x0000000000000000 0x0000000000000000

def z68 : W := mkw 0x0b0c000009809000 0x002c300000260240 0xef0e00000fc0fc26 0x1bbc3800003f03f0

def z69 : W := mkw 0x0ec320000d344800 0x003b0c800034d120 0xefffe0000ffffc3f 0x1fbfff80003ffff0

def z70 : W := mkw 0x14800c640f6d0381 0xc0520031903db40e 0x7c801c3c0fff03d0 0xddf20070f03ffc0f

def z71 : W := mkw 0x10101f740f6d0381 0xc440407dd03db40e 0x30001ffc0fff03c0 0xfcc0007ff03ffc0f

def z72 : W := mkw 0x9ec71a206d241800 0x367b1c6881b49060 0x0c061c007e001c02 0x4830187001f80070

def z73 : W := mkw 0x1ec41e205f241605 0xc47b1078817c9058 0x0c061c007e001c02 0x4830187001f80070

def z74 : W := mkw 0x000004409bc0b746 0x40000011026f02dd 0xa00000000fc0ffc0 0x1a800000003f03ff

def z75 : W := mkw 0x2000240496386ec8 0x808000901258e1bb 0xa00000000e38ffc0 0x1a8000000038e3ff

def z76 : W := mkw 0xcb7c939240000000 0x1f2df24e49000000 0x037003c000000028 0x200dc00f00000000

def z77 : W := mkw 0xcfefa4009fb6fe40 0x233fbe90027edbf9 0xfffffc03ffffffff 0xdffffff00fffffff

def z78 : W := mkw 0x3f8f6c2dbfb8fec8 0x80fe3db0b6fee3fb 0xff8ffc3ffff8fff7 0xdbfe3ff0ffffe3ff

def z79 : W := mkw 0x000016c2d2402746 0x4000005b0b49009d 0x10001fc3f00003c0 0xe040007f0fc0000f

def z80 : W := mkw 0x34d3693d243d4889 0x84d34da4f490f522 0x00f1e03c003f0019 0x0403c780f000fc00

def z81 : W := mkw 0x7ff8ffff8fffe3d3 0xcdffe3fffe3fff8f 0xfff9ffff8fffe3fd 0xffffe7fffe3fff8f

def z82 : W := mkw 0x4138819200000000 0x0904e20648000000 0x037003c000000028 0x200dc00f00000000

def z83 : W := mkw 0x000016c2d2402746 0x4000005b0b49009d 0xfc0e1fc3fe00ffc6 0xfbf0387f0ff803ff

def z84 : W := mkw 0x0000000000000000 0x0000000000000000 0x5c0e1c03f0000006 0xc17038700fc00000

def z85 : W := mkw 0x0a04000009001000 0x0028100000240040 0x0c0600000e001c02 0x0830180000380070

def z86 : W := mkw 0x2000400d800820c0 0x0080010036002083 0x1000003f800003c0 0x80400000fe00000f

def z87 : W := mkw 0x3b0c5eeffbc8b7ce 0xc0ec317bbfef22df 0xff0e1fffffc0ffe6 0xfbfc387fffff03ff

def z88 : W := mkw 0xcb7c939249869000 0x3f2df24e49261a40 0x037003c001c70028 0x240dc00f00071c00

def z89 : W := mkw 0x0a0016400b400300 0x40280059002d000c 0x7f001fc00fc003e0 0xf9fc007f003f000f

def z90 : W := mkw 0x1fdc1ff6dfedb7c7 0xc47f707fdb7fb6df 0xfffe1ffffffffffe 0xfffff87fffffffff

def z91 : W := mkw 0x0a50135009450101 0x4429404d40251404 0x037003c001c70028 0x240dc00f00071c00

def z92 : W := mkw 0x20036009b0106c48 0x00800d8026c041b1 0x800fe003f000fc07 0x02003f800fc003f0

def z93 : W := mkw 0x34836829b0106c48 0x00d20da0a6c041b1 0xdc8ffc3ff000fc17 0xc3723ff0ffc003f0

def z94 : W := mkw 0x9ec71a2060000000 0x167b1c6881800000 0x0c061c0070000002 0x4030187001c00000

def z95 : W := mkw 0xdfefba206db6d800 0x377fbee881b6db60 0xeffffc007ffffc3f 0x5fbffff001fffff0

def z96 : W := mkw 0x2000200404384888 0x808000801010e122 0x0000000000380000 0x000000000000e000

def z97 : W := mkw 0x6138e1db80d3e152 0x0984e3876e034f85 0x8379e3c381c7e02d 0x260de78f0e071f80

def z98 : W := mkw 0xcfef800000000000 0x033fbe0000000000 0x4fffe0000000003f 0x013fff8000000000

def z99 : W := mkw 0x010804c292c0a742 0x000420130a4b029d 0xff0e1fc3ffc0ffe6 0xfbfc387f0fff03ff

def z100 : W := mkw 0x10000c2032000608 0x8040003080c80018 0x00001c0070000000 0x4000007001c00000

def z101 : W := mkw 0x0000160052000604 0x4000005801480018 0x00001c0070000000 0x4000007001c00000

def z102 : W := mkw 0xffffedffbfffffda 0xabffffb7feffffff 0xffffffffffffffff 0xffffffffffffffff

def z103 : W := mkw 0x1ed01b7400490180 0x047b406dd0012406 0x7ff01ffc01ff03f8 0xf5ffc07ff007fc0f

def z104 : W := mkw 0x0fcc00000da49000 0x003f300000369240 0xeffe00000ffffc3e 0x1fbff800003ffff0

def z105 : W := mkw 0x1e801e640f680380 0xc07a0079903da00e 0x7f801ffc0ff803f0 0xf9fe007ff03fe00f

def z106 : W := mkw 0x201041df804921d2 0x088041077e012487 0x100003ff800003c0 0xa040000ffe00000f

def z107 : W := mkw 0x4128808200828012 0x0904a20208020a00 0x0000000000000000 0x0000000000000000

def z108 : W := mkw 0x10101b3000000000 0x0440406cc0000000 0x10001ffc00000000 0xe040007ff0000000

def z109 : W := mkw 0x55bbc9bb20000000 0x0956ef26ec800000 0x5ffffffff000003f 0xe17fffffffc00000

def z110 : W := mkw 0x1483482920000000 0x00520d20a4800000 0x5c8ffc3ff0000017 0xc1723ff0ffc00000

def z111 : W := mkw 0x9ec70c203f241e08 0xa27b1c3080fc9078 0x0c061c007e001c02 0x4830187001f80070

def z112 : W := mkw 0x0b0c16825b001604 0x402c305a096c0058 0x5f0e1fc3fe001c26 0xe97c387f0ff80070

def z113 : W := mkw 0x4b3cd39b40000000 0x092cf34e6d000000 0x5ffffffff000003f 0xe17fffffffc00000

def z114 : W := mkw 0x000020000db6d800 0x200000800036db60 0xa00000000ffffc00 0x1e800000003ffff0

def z115 : W := mkw 0xcfefb6c2dff6ff46 0x633fbedb0b7fdbfd 0xffffffc3ffffffff 0xffffffff0fffffff

def z116 : W := mkw 0xd4f3c93920000000 0x1f53cf24e4800000 0x00f1e03c00000019 0x0003c780f0000000

def z117 : W := mkw 0xdfffdfff6f6d0381 0xdf7fff7ffdbdb40e 0x7fffffffffff03ff 0xfdfffffffffffc0f

def z118 : W := mkw 0x0108008200000000 0x0004200208000000 0x530803c380000024 0xa14c200f0e000000

def z119 : W := mkw 0x10105ffbf2402746 0x5c40417fefc9009d 0x10001ffff00003c0 0xe040007fffc0000f

def z120 : W := mkw 0x0010011000000000 0x0000400440000000 0x53f003fc00000038 0xa14fc00ff0000000

def z121 : W := mkw 0xcb7c93d249450101 0x5f2df24f49251404 0x037003c001c70028 0x240dc00f00071c00

def z122 : W := mkw 0xf4f3e93d24384888 0x9fd3cfa4f490e122 0x00f1e03c00380019 0x0003c780f000e000

def z123 : W := mkw 0x1ed01b7009450101 0x447b406dc0251404 0x5ff01ffc01c70038 0xe57fc07ff0071c00

def z124 : W := mkw 0xcfffb3924db6d800 0x3f3ffece4936db60 0xefffe3c00ffffc3f 0x3fbfff8f003ffff0

def z125 : W := mkw 0x4030811000030010 0x0900c20440000c00 0x0070000000070008 0x0401c00000001c00

def z126 : W := mkw 0x1fdc1f740fed9381 0xc47f707dd03fb64e 0xfffe1ffc0ffffffe 0xfffff87ff03fffff

def z127 : W := mkw 0x14800c2006200200 0x8052003080188008 0x0c001c000e000000 0x4830007000380000

def z128 : W := mkw 0x6020e00900124010 0x0980838024004900 0x0001e00000000001 0x0000078000000000

def z129 : W := mkw 0xcb7c93d240c38112 0x1f2df24f49030e04 0x037003c001c70028 0x240dc00f00071c00

def z130 : W := mkw 0x000004400b400300 0x40000011002d000c 0x200000000fc003c0 0x18800000003f000f

def z131 : W := mkw 0x3483682d24384888 0x80d20da0b490e122 0x0081e03c00380011 0x00020780f000e000

def z132 : W := mkw 0x4b7893d209c78113 0x4d2de24f48271e04 0x037003c001c70028 0x240dc00f00071c00

def z133 : W := mkw 0x30104dffb24927da 0x88c04137fec9249f 0x10001ffff00003c0 0xe040007fffc0000f

def z134 : W := mkw 0xdfefe8292db6d800 0x237fbfa0a4b6db60 0xfffffc3ffffffc3f 0xdffffff0fffffff0

def z135 : W := mkw 0x6138e5df96fbefda 0x8984e3977e5befbf 0xf3f9e3ff8ffffffd 0xbfcfe78ffe3fffff

def z136 : W := mkw 0xefffe1df80dbe1d2 0x0bbfff877e036f87 0xffffe3ff81ffe3ff 0xb7ffff8ffe07ff8f

def z137 : W := mkw 0xdfffdbbb69809000 0x1f7fff6eeda60240 0xffffffffffc0fc3f 0xfbffffffffff03f0

def z138 : W := mkw 0x8007000000001800 0x22001c0000000060 0x0006000000001c02 0x0000180000000070

def z139 : W := mkw 0x010c16c2d2c0b746 0x4004305b0b4b02dd 0x900e1fc3f000ffc6 0xe240387f0fc003ff

def z140 : W := mkw 0xdfffffff6fffdb81 0xff7ffffffdbfff6e 0xffffffffffffffff 0xffffffffffffffff

def z141 : W := mkw 0x6138c1df804921d2 0x0984e3077e012487 0x53f9e3ff800003fd 0xa14fe78ffe00000f

def z142 : W := mkw 0x10105fff62490381 0xdc40417ffd89240e 0x10001ffff00003c0 0xe040007fffc0000f

def z143 : W := mkw 0x1ed01f700f650301 0xc47b407dc03d940c 0x0f701fc00fc70028 0x6c3dc07f003f1c00

def z144 : W := mkw 0x413881d200c38112 0x0904e20748030e04 0x037003c001c70028 0x240dc00f00071c00

def z145 : W := mkw 0x0ec004440f6d0381 0xc03b0011103db40e 0x6ff000000fff03f8 0x1dbfc000003ffc0f

def z146 : W := mkw 0x6128a04480dbe1d2 0x0184a28112036f87 0xe3f9e00001ffe3fd 0x178fe7800007ff8f

def z147 : W := mkw 0x201057dfd24927d6 0x4880415f7f49249f 0x10001ffff00003c0 0xe040007fffc0000f

def z148 : W := mkw 0x0483200004304800 0x00120c800010c120 0xec8fe0000e38fc17 0x1bb23f800038e3f0

def z149 : W := mkw 0x6b38f7df8bdbe3d2 0x49ace3df7e2f6f8f 0xfff9ffff8fffe3fd 0xffffe7fffe3fff8f

def z150 : W := mkw 0x1480082404280080 0x805200209010a002 0x0080003c00380010 0x00020000f000e000

def z151 : W := mkw 0x0000000000000000 0x0000000000000000 0x63f0000001ff0038 0x158fc0000007fc00

def z152 : W := mkw 0x9ed71b3060000000 0x167b5c6cc1800000 0x5ff61ffc7000003a 0xe17fd87ff1c00000

def z153 : W := mkw 0x2b0c36c6dbdbf7d6 0x40ac30db1b6f6fdf 0xff0e1fc3ffffffe6 0xfffc387f0fffffff

def z154 : W := mkw 0x34836c2dbfbefec8 0xa0d20db0b6fefbfb 0xfc8ffc3fffffffd7 0xdff23ff0ffffffff

def z155 : W := mkw 0x2010411d00090090 0x0880410474002402 0x0000003c00000000 0x00000000f0000000

def z156 : W := mkw 0x0000000400080080 0x0000000010002002 0x7080003c003803d0 0x91c20000f000e00f

def z157 : W := mkw 0x20002004001b4090 0x0080008010006d02 0x00000000003f0000 0x040000000000fc00

def z158 : W := mkw 0x0000044092402746 0x400000110249009d 0x00000000000003c0 0x000000000000000f

def z159 : W := mkw 0xcfefa00004364800 0x233fbe800010d920 0x4fffe000003f003f 0x053fff800000fc00

def z160 : W := mkw 0x0b0c20000db6d800 0x202c30800036db60 0xef0e00000ffffc26 0x1fbc3800003ffff0

def z161 : W := mkw 0xcfefc08b60000000 0x1b3fbf022d800000 0x4fffe003f000003f 0x013fff800fc00000

def z162 : W := mkw 0x10105bbb60000000 0x1c40416eed800000 0x10001ffff0000000 0xe040007fffc00000

def z163 : W := mkw 0x0a00120000000000 0x0028004800000000 0x5f001fc000000020 0xe17c007f00000000

def z164 : W := mkw 0x1ed01b740d6d0181 0xc47b406dd035b406 0x03f003fc01ff0038 0x240fc00ff007fc00

def z165 : W := mkw 0x6138e1df00dbc192 0x0984e3877c036f06 0x03f1e3fc01ff0039 0x240fc78ff007fc00

def z166 : W := mkw 0x4128a0c280d2e142 0x0104a2830a034b85 0xf3f9e3c381ffe3fd 0xb7cfe78f0e07ff8f

def z167 : W := mkw 0x0003400920000000 0x00000d0024800000 0x000fe003f0000007 0x00003f800fc00000

def z168 : W := mkw 0x4128a0000092c000 0x0104a28000024b00 0x8009e0000000e005 0x0200278000000380

def z169 : W := mkw 0x8a44120040000000 0x1629104801000000 0x0000000000000000 0x0000000000000000

def z170 : W := mkw 0xe12fe08b8092f852 0x2b84bf822e024be1 0x800fe0038000fc07 0x02003f800e0003f0

def z171 : W := mkw 0xefffe1df8dfff9d2 0x2bbfff877e37ffe7 0xffffe3ff8fffffff 0xbfffff8ffe3fffff

def z172 : W := mkw 0xcfffe19b0db6d800 0x2b3fff866c36db60 0xffffe3ff8ffffc3f 0xbfffff8ffe3ffff0

def z173 : W := mkw 0x0b0c1682db80b646 0x402c305a0b6e02d9 0x8c0e1c03fe00fc06 0x4a3038700ff803f0

def z174 : W := mkw 0x200020008092e052 0x0080008002024b81 0x800000000000e000 0x0200000000000380

def z175 : W := mkw 0x34834c2db6282ec8 0x80d20d30b6d8a0bb 0x1c061c3ffe001fc2 0xc8701870fff8007f

def z176 : W := mkw 0xf4f3e93d201b4090 0x1fd3cfa4f4806d02 0x00f1e03c003f0019 0x0403c780f000fc00

def z177 : W := mkw 0x010800828080a042 0x000420020a020281 0x800800038000e004 0x020020000e000380

def z178 : W := mkw 0xd5fbc9bb20000000 0x1f57ef26ec800000 0x53f9e3ff8000003d 0xa14fe78ffe000000

def z179 : W := mkw 0xc4e3800000000000 0x03138e0000000000 0x00f1e00000000019 0x0003c78000000000

def z180 : W := mkw 0x6138e19b8092e052 0x0984e3866e024b81 0xd3f9e3ff8000e03d 0xa34fe78ffe000380

def z181 : W := mkw 0xffffffbfffbefec8 0xbffffffefffefbfb 0xffffffffffffffff 0xffffffffffffffff

def z182 : W := mkw 0x4138a1d200d3c112 0x0904e28748034f04 0xe3f9e3c001ffe03d 0x378fe78f0007ff80

def z183 : W := mkw 0x200024449f7d6fc9 0xc0800091127df5bf 0xa00000000fffffc0 0x1e800000003fffff

def z184 : W := mkw 0x0000000000000000 0x0000000000000000 0x0000000000000000 0x0000000000000000

def z185 : W := mkw 0x0ec0000000000000 0x003b000000000000 0x4ff0000000000038 0x013fc00000000000

def z186 : W := mkw 0xfffffbffe0dbe1d2 0x1fffffefff836f87 0xfffffffff1ffe3ff 0xf7ffffffffc7ff8f

def z187 : W := mkw 0x3fdf7ffffffdffcf 0xc4ff7dfffffff7ff 0xffffffffffffffff 0xffffffffffffffff

def z188 : W := mkw 0xcfefa4409ff6ff46 0x633fbe91027fdbfd 0xefffe0000fffffff 0x1fbfff80003fffff

def z189 : W := mkw 0x1ed35b3920000000 0x047b4d6ce4800000 0x5ffffffff000003f 0xe17fffffffc00000

def z190 : W := mkw 0x20002004801860c0 0x0080008012006183 0xa00000000038e3c0 0x128000000000e38f

def z191 : W := mkw 0x000004409bc0b746 0x40000011026f02dd 0xfc0e1c03ffc0ffc6 0xdbf038700fff03ff

def z192 : W := mkw 0x3f8f7eeffff8ffce 0xc0fe3dfbbfffe3ff 0xff8ffffffff8fff7 0xfbfe3fffffffe3ff

def z193 : W := mkw 0x1ed01f740f6d0381 0xc47b407dd03db40e 0x1c001ffc0e0003c0 0xe870007ff038000f

def z194 : W := mkw 0xcb6fa0000996d800 0x232dbe8000265b60 0x837fe00001c7fc2f 0x060dff8000071ff0

def z195 : W := mkw 0x6138e19f809be0d2 0x0984e3867e026f83 0x80f9e03f803fe01d 0x0603e780fe00ff80

def z196 : W := mkw 0x0a40000009040000 0x0029000000241000 0x0370000001c70028 0x040dc00000071c00

def z197 : W := mkw 0xd13fdbbb60000000 0x1f44ff6eed800000 0x100ffffff0000007 0xe0403fffffc00000

def z198 : W := mkw 0x45aba00004b2c800 0x0116ae800012cb20 0xefffe0000ffffc3f 0x1fbfff80003ffff0

def z199 : W := mkw 0x0f8f36c2dff0ff46 0x403e3cdb0b7fc3fd 0xff8fffc3fff8fff7 0xfbfe3fff0fffe3ff

def z200 : W := mkw 0x14832c2036304e08 0x80520cb080d8c138 0xec8ffc007e38fc17 0x5bb23ff001f8e3f0

def z201 : W := mkw 0x0010139240000000 0x1c00404e49000000 0x000003c000000000 0x2000000f00000000

def z202 : W := mkw 0x34937fbff6386ec8 0x9cd24dfeffd8e1bb 0xfc8ffffffe38ffd7 0xfbf23ffffff8e3ff

def z203 : W := mkw 0xdfffdbff60490180 0x1f7fff6ffd812406 0x7ffffffff1ff03ff 0xf5ffffffffc7fc0f

def z204 : W := mkw 0x0000044402490381 0xc00000111009240e 0x00000000000003c0 0x000000000000000f

def z205 : W := mkw 0x34802c2496386ec8 0x80d200b09258e1bb 0xfc801c3c0e38ffd0 0xdbf20070f038e3ff

def z206 : W := mkw 0x6138e5df9bdbf7d6 0x4984e3977e6f6fdf 0xf3f9e3ff8ffffffd 0xbfcfe78ffe3fffff

def z207 : W := mkw 0xdfffdfff62490381 0xdf7fff7ffd89240e 0x5ffffffff00003ff 0xe17fffffffc0000f

def z208 : W := mkw 0x0b0c1682d2002640 0x002c305a0b480099 0xff0e1fc3fe00ffe6 0xfbfc387f0ff803ff

def z209 : W := mkw 0xffffffbff6386ec8 0x9ffffffeffd8e1bb 0xfffffffffe38ffff 0xfbfffffffff8e3ff

def z210 : W := mkw 0xffefec2db6386ec8 0x83ffbfb0b6d8e1bb 0xfffffc3ffe38ffff 0xdbfffff0fff8e3ff

def z211 : W := mkw 0xdfffdbbb60000000 0x1f7fff6eed800000 0x03f1e3fc00000039 0x200fc78ff0000000

def z212 : W := mkw 0xffefe82d2dbed888 0xa3ffbfa0b4b6fb62 0xefffe03c0ffffc3f 0x1fbfff80f03ffff0

def z213 : W := mkw 0x34836c6dbff8ffce 0xc0d20db1b6ffe3ff 0xfc8ffc3ffff8ffd7 0xdbf23ff0ffffe3ff

def z214 : W := mkw 0x4138c1db00c38112 0x0904e3076c030e04 0x53f9e3ff81c7003d 0xa54fe78ffe071c00

def z215 : W := mkw 0x1fcc1ee2dfe4b747 0xc47f307b8b7f92dd 0xff0e1fc3ffc0ffe6 0xfbfc387f0fff03ff

def z216 : W := mkw 0x6138a1d680dbe1d2 0x0984e2875a036f87 0xa37003c001ffe3e8 0x368dc00f0007ff8f

def z217 : W := mkw 0x3ed05fff8f6d23d3 0xccfb417ffe3db48f 0x7ff01fff8fff03f8 0xfdffc07ffe3ffc0f

def z218 : W := mkw 0x1ed01b300d240000 0x047b406cc0349000 0x7ff01ffc0fff0038 0xfdffc07ff03ffc00

def z219 : W := mkw 0x1483482920000000 0x00520d20a4800000 0x0081e03c00000011 0x00020780f0000000

def z220 : W := mkw 0xdfefac240fbeda80 0xa37fbeb0903efb6a 0xfffffc3c0fffffff 0xdffffff0f03fffff

def z221 : W := mkw 0xc12c808240000000 0x1b04b20209000000 0x0000000000000000 0x0000000000000000

def z222 : W := mkw 0x0010011400090080 0x0000400450002402 0x00f0003c003f0018 0x0403c000f000fc00

def z223 : W := mkw 0xcfefa4440fffdb81 0xe33fbe91103fff6e 0xefffe0000fffffff 0x1fbfff80003fffff

def z224 : W := mkw 0xdfffdbbb69869000 0x3f7fff6eeda61a40 0x5ffffffff1c7003f 0xe57fffffffc71c00

def z225 : W := mkw 0x6030e11d801b60d0 0x0980c38476006d83 0xf0f9e03f803fe3dd 0x97c3e780fe00ff8f

def z226 : W := mkw 0x4138c19b00000000 0x0904e3066c000000 0x53f9e3ff8000003d 0xa14fe78ffe000000

def z227 : W := mkw 0xcfefb6400ff6db00 0x633fbed9003fdb6c 0xffffffc00fffffff 0xffffffff003fffff

def z228 : W := mkw 0x8ec716005f241e04 0x623b1c58017c9078 0x0c061c007e001c02 0x4830187001f80070

def z229 : W := mkw 0x613be1dfb0dbedda 0x0984ef877ec36fb7 0xf3ffe3fff1ffffff 0xb7cfff8fffc7ffff

def z230 : W := mkw 0x0b0816c28bc0a342 0x402c205b0a2f028d 0xff081fc38fc0e3e4 0xfbfc207f0e3f038f

def z231 : W := mkw 0xdfff9bb260000000 0x1f7ffe6ec9800000 0x0f761fc07000002a 0x603dd87f01c00000

def z232 : W := mkw 0x8fcf16c2dfe4bf46 0x623f3c5b0b7f92fd 0xff0e1fc3ffc0ffe6 0xfbfc387f0fff03ff

def z233 : W := mkw 0x5138dbbb60000000 0x1d44e36eed800000 0x53f9fffff000003d 0xe14fe7ffffc00000

def z234 : W := mkw 0x4020a00000124000 0x0100828000004900 0x00f1e000003f0019 0x0403c7800000fc00

def z235 : W := mkw 0x4fe8a0000db6c000 0x013fa2800036db00 0xeff9e0000fffe03d 0x1fbfe780003fff80

def z236 : W := mkw 0xdfefbe200fb6da01 0xe77fbef8803edb68 0xeffffc000ffffc3f 0x5fbffff0003ffff0

def z237 : W := mkw 0x0ec000000d240000 0x003b000000349000 0x6ff000000fff0038 0x1dbfc000003ffc00

def z238 : W := mkw 0x34832c24b6386ec8 0x80d20cb092d8e1bb 0xac061c007e38ffc2 0x5ab0187001f8e3ff

def z239 : W := mkw 0x34d36d3db63d6ec9 0x84d34db4f6d8f5bb 0xfcfffc3ffe3fffdf 0xdff3fff0fff8ffff

def z240 : W := mkw 0x0000004009450101 0x4000000100251404 0x0000000001c70000 0x0400000000071c00

def z241 : W := mkw 0xdfffe9392db6d800 0x3f7fffa4e4b6db60 0xefffe03c0ffffc3f 0x1fbfff80f03ffff0

def z242 : W := mkw 0x0b0c1282d080b446 0x002c304a0b4202d1 0xdf0e1fc3f000fc26 0xe37c387f0fc003f0

def z243 : W := mkw 0x14935bbb60000000 0x1c524d6eed800000 0x5c8ffffff0000017 0xe1723fffffc00000

def z244 : W := mkw 0xdfff9f740f6d0381 0xc77ffe7dd03db40e 0x7ffffffc0fff03ff 0xfdfffffff03ffc0f

def z245 : W := mkw 0x3483682da01860c0 0x00d20da0b6806183 0xfc8ffc3ff038e3d7 0xd3f23ff0ffc0e38f

def z246 : W := mkw 0xdfffdbfbe0c0a142 0x1f7fff6fef830285 0xfffffffff1c0e3ff 0xf3ffffffffc7038f

def z247 : W := mkw 0x2000200090106c48 0x00800080024041b1 0x800000000000fc00 0x02000000000003f0

def z248 : W := mkw 0x0b0c16c2dbc0b746 0x402c305b0b6f02dd 0x13001fc3f1c003e0 0xe04c007f0fc7000f

def z249 : W := mkw 0x10101f7402490381 0xc440407dd009240e 0x73f01ffc01ff03f8 0xf5cfc07ff007fc0f

def z250 : W := mkw 0xcee7a0000d365800 0x233b9e800034d960 0x0cf7e0000e3f1c1b 0x0c33df800038fc70

def z251 : W := mkw 0x3e877e2dff387ecc 0xc0fa1df8b7fce1fb 0xfc8ffc3ffe38ffd7 0xdbf23ff0fff8e3ff

def z252 : W := mkw 0x1b1c5bbb60000000 0x1c6c716eed800000 0x5f0e1ffff0000026 0xe17c387fffc00000

def z253 : W := mkw 0x34937f7db6796fc9 0xc4d24dfdf6d9e5bf 0xfc8ffffffe38ffd7 0xfbf23ffffff8e3ff

def z254 : W := mkw 0x3ed37f3db6386ec8 0x84fb4dfcf6d8e1bb 0xfffffffffe38ffff 0xfbfffffffff8e3ff

def z255 : W := mkw 0x6138c1df80cba1d2 0x0984e3077e032e87 0x137003ff81c703e8 0xa44dc00ffe071c0f

def z256 : W := mkw 0x0010419b00000000 0x080041066c000000 0x100003ff80000000 0xa040000ffe000000

def z257 : W := mkw 0x4b2ca0000992d000 0x012cb28000264b40 0xefffe0000ffffc3f 0x1fbfff80003ffff0

def z258 : W := mkw 0x0b0c00c289c0b142 0x002c30030a2702c5 0xff0e03c38fc0ffe6 0xbbfc380f0e3f03ff

def z259 : W := mkw 0x0480000004200000 0x0012000000108000 0x6c8000000e380010 0x19b200000038e000

def z260 : W := mkw 0x0000040092002640 0x0000001002480099 0x10001c03f00003c0 0xc04000700fc0000f

def z261 : W := mkw 0x1ed41f745f6d1785 0xc47b507dd17db45e 0x7ff61ffc7fff1ffa 0xfdffd87ff1fffc7f

def z262 : W := mkw 0x000024409ff6ff46 0x60000091027fdbfd 0xa00000000fffffc0 0x1e800000003fffff

def z263 : W := mkw 0xe12fe08be092e052 0x1b84bf822f824b81 0x800fe003f000e007 0x02003f800fc00380

def z264 : W := mkw 0x0b0c16c2dbc0b746 0x402c305b0b6f02dd 0xa30003c00fc0ffe0 0x3a8c000f003f03ff

def z265 : W := mkw 0x30006c2db21866c8 0x80c001b0b6c8619b 0xf089fc3ff038e3d5 0xd3c227f0ffc0e38f

def z266 : W := mkw 0x0010135000410101 0x4400404d40010404 0x000003c000000000 0x2000000f00000000

def z267 : W := mkw 0xdfefdaab60000000 0x1f7fbf6aad800000 0x0c0ffc03f0000007 0x40303ff00fc00000

def z268 : W := mkw 0x8ec720000db6d800 0x223b1c800036db60 0xac0600000ffffc02 0x1eb01800003ffff0

def z269 : W := mkw 0x0b0c12c249c09106 0x402c304b09270244 0x030003c001c00020 0x200c000f00070000

def z270 : W := mkw 0x34936d7db6796fc8 0x80d24db5f6d9e5bf 0xffffffffffffffff 0xffffffffffffffff

def z271 : W := mkw 0x74b3e93d243b4898 0x89d2cfa4f490ed22 0x00f1e03c003f0019 0x0403c780f000fc00

def z272 : W := mkw 0x0000040092002640 0x0000001002480099 0xa00000000e00ffc0 0x1a800000003803ff

def z273 : W := mkw 0xc4e3a00004364800 0x23138e800010d920 0xecffe0000e3ffc1f 0x1fb3ff800038fff0

def z274 : W := mkw 0x0010015000410100 0x0000400540010404 0x037003c001c70028 0x240dc00f00071c00

def z275 : W := mkw 0x0b5c13d249c59107 0x442d704f49271644 0x037003c001c70028 0x240dc00f00071c00

def z276 : W := mkw 0xcb2fa0000992d800 0x232cbe8000264b60 0xef0fe0000fc0fc27 0x1bbc3f80003f03f0

def z277 : W := mkw 0xdfffdfbbf2002640 0x1f7fff7eefc80099 0xfffffffffe00ffff 0xfbfffffffff803ff

def z278 : W := mkw 0x9fcf1aa260000000 0x167f3c6a89800000 0x5f0e1fc3f0000026 0xe17c387f0fc00000

def z279 : W := mkw 0x3483682d24384888 0x80d20da0b490e122 0xec8fe03c0e38fc17 0x1bb23f80f038e3f0

def z280 : W := mkw 0xefefe08b8db6f852 0x2bbfbf822e36dbe1 0xefffe0038ffffc3f 0x1fbfff800e3ffff0

def z281 : W := mkw 0x6138e1df8dfff9d2 0x2984e3877e37ffe7 0xf3f9e3ff8ffffffd 0xbfcfe78ffe3fffff

def z282 : W := mkw 0x1f8c1ee6dfe8b7c6 0xc07e307b9b7fa2df 0xff8e1ffffff8fff6 0xfbfe387fffffe3ff

def z283 : W := mkw 0xffffffffff7d6fc9 0xdffffffffffdf5bf 0xffffffffffffffff 0xffffffffffffffff

def z284 : W := mkw 0xdb7cdbbb60000000 0x1f6df36eed800000 0x13701ffff0000028 0xe04dc07fffc00000

def z285 : W := mkw 0x048320000db6d800 0x20120c800036db60 0xec8fe0000ffffc17 0x1fb23f80003ffff0

def z286 : W := mkw 0x5ff8dfff0f6d0381 0xcd7fe37ffc3db40e 0x7ff9ffff8fff03fd 0xfdffe7fffe3ffc0f

def z287 : W := mkw 0x1ed01ff6df6d27c7 0xc47b407fdb7db49f 0x7ff01fffffff03f8 0xfdffc07ffffffc0f

def z288 : W := mkw 0xefefa0448dfff9d2 0x23bfbe811237ffe7 0xefffe0000fffffff 0x1fbfff80003fffff

def z289 : W := mkw 0x0b0c12c249c09106 0x402c304b09270244 0x5f0e1fc3f1c00026 0xe17c387f0fc70000

def z290 : W := mkw 0x14834c2d26280280 0x80520d30b498a00a 0x7c8ffc3ffe3803d7 0xd9f23ff0fff8e00f

def z291 : W := mkw 0x6138e19f001b4090 0x0984e3867c006d02 0x53f9e3ff803f003d 0xa54fe78ffe00fc00

def z292 : W := mkw 0xcfffa1540dffd980 0x233ffe855037ff66 0xffffe3fc0fffffff 0xbfffff8ff03fffff

def z293 : W := mkw 0x0000004400490180 0x0000000110012406 0x2000000001ff03c0 0x148000000007fc0f

def z294 : W := mkw 0x413881d600cb8192 0x0904e20758032e06 0x73f003fc01ff03f8 0xb5cfc00ff007fc0f

def z295 : W := mkw 0x8007000060000000 0x12001c0001800000 0x0006000070000002 0x0000180001c00000

def z296 : W := mkw 0x000024440fffdb81 0xe0000091103fff6e 0xa00000000fffffc0 0x1e800000003fffff

def z297 : W := mkw 0x1ed05bbb60000000 0x1c7b416eed800000 0x5ff01ffff0000038 0xe17fc07fffc00000

def z298 : W := mkw 0x0483000004200800 0x00120c0000108020 0x0c0600000e001c02 0x0830180000380070

def z299 : W := mkw 0x5ff8dbbb00000000 0x0d7fe36eec000000 0x5ff9ffff8000003d 0xe17fe7fffe000000

def z300 : W := mkw 0x34804c2db62826c8 0x80d20130b6d8a09b 0x7c801c3ffe3803d0 0xd9f20070fff8e00f

def z301 : W := mkw 0x84c3000004240800 0x22130c0000109020 0x0000000000000000 0x0000000000000000

def z302 : W := mkw 0x3ec37e2dbf3c6ec9 0xc4fb0df8b6fcf1bb 0xfc8ffc3ffe38ffd7 0xdbf23ff0fff8e3ff

def z303 : W := mkw 0x201041df804921d2 0x088041077e012487 0x73f003ff81ff03f8 0xb5cfc00ffe07fc0f

def z304 : W := mkw 0xdffffbbb6092c000 0x1f7fffeeed824b00 0xfffffffff1ffe03f 0xf7ffffffffc7ff80

def z305 : W := mkw 0xcb7c81d209c79112 0x2b2df20748271e44 0x037003c001c70028 0x240dc00f00071c00

def z306 : W := mkw 0x0b0c12c249c09106 0x402c304b09270244 0xef0e03c00fc0fc26 0x3bbc380f003f03f0

def z307 : W := mkw 0x14830c2436280e88 0x80520c3090d8a03a 0x7c861c3c7e381fd2 0xd9f21870f1f8e07f

def z308 : W := mkw 0x34837eeff6786fce 0xc0d20dfbbfd9e1bf 0xfc8ffffffe38ffd7 0xfbf23ffffff8e3ff

def z309 : W := mkw 0x0a0416405b401704 0x40281059016d005c 0x7f061fc07fc01fe2 0xf9fc187f01ff007f

def z310 : W := mkw 0x0000408b60000000 0x180001022d800000 0x00000003f0000000 0x000000000fc00000

def z311 : W := mkw 0x612be08bb092ec5a 0x0984af822ec24bb1 0x800fe003f000fc07 0x02003f800fc003f0

def z312 : W := mkw 0x6128e08b8092e052 0x0984a3822e024b81 0xe3f9e00381ffe03d 0x178fe7800e07ff80

def z313 : W := mkw 0x1f8f1ee2ffe0bf4e 0xc07e3c7b8bff82fd 0xff0e1fc3ffc0ffe6 0xfbfc387f0fff03ff

def z314 : W := mkw 0x0000000000000000 0x0000000000000000 0xec0e00000e00fc06 0x1bb03800003803f0

def z315 : W := mkw 0x0483200004304800 0x00120c800010c120 0x0081e00000380011 0x000207800000e000

def z316 : W := mkw 0x2000244496fbefda 0x80800091125befbf 0xa00000000fffffc0 0x1e800000003fffff

def z317 : W := mkw 0x4b3c97d2dbc3b756 0x492cf25f4b6f0edd 0xff7e1fc3ffc7ffee 0xfffdf87f0fff1fff

def z318 : W := mkw 0x6b3ce1df89dbf1d2 0x09acf3877e276fc7 0xffffe3ff8fffffff 0xbfffff8ffe3fffff

def z319 : W := mkw 0xcfefa0000db6d800 0x233fbe800036db60 0x8c0fe0000e00fc07 0x0a303f80003803f0

def z320 : W := mkw 0x8a44000009041000 0x2229100000241040 0x0000000000000000 0x0000000000000000

def z321 : W := mkw 0x8ec720000d345800 0x223b1c800034d160 0xec8fe0000e38fc17 0x1bb23f800038e3f0

def z322 : W := mkw 0x1000482920000000 0x00400120a4800000 0x10001c3ff0000000 0xc0400070ffc00000

def z323 : W := mkw 0x3483682db4386cc8 0x80d20da0b6d0e1b3 0x808fe03ff038fc17 0x02023f80ffc0e3f0

def z324 : W := mkw 0xdfffdbfb69450101 0x5f7fff6feda51404 0x5ffffffff1c7003f 0xe57fffffffc71c00

def z325 : W := mkw 0x2000604d80dbe1d2 0x0080018136036f87 0xf089e03f81ffe3d5 0x97c22780fe07ff8f

def z326 : W := mkw 0xcfec80000da69000 0x233fb20000369a40 0x6ff000000fff0038 0x1dbfc000003ffc00

def z327 : W := mkw 0x1b1c5ffbfbc0b746 0x5c6c717fefef02dd 0xff0e1fffffc0ffe6 0xfbfc387fffff03ff

def z328 : W := mkw 0xdef3db3920000000 0x1f7bcf6ce4800000 0x5ff1fffc00000039 0xe17fc7fff0000000

def z329 : W := mkw 0x9ec71e200f241a01 0xe67b1c78803c9068 0x0c061c000e001c02 0x4830187000380070

def z330 : W := mkw 0x0ed001540d6d0180 0x003b40055035b406 0x7ff003fc0fff03f8 0xbdffc00ff03ffc0f

def z331 : W := mkw 0x0004000050001404 0x0000100001400050 0x0006000070001c02 0x0000180001c00070

def z332 : W := mkw 0x010c000000809000 0x0004300000020240 0x800e00000000fc06 0x02003800000003f0

def z333 : W := mkw 0xcb6c96c2dbc6b746 0x632db25b0b6f1add 0xff7e1fc3ffc7ffee 0xfffdf87f0fff1fff

def z334 : W := mkw 0xeb7ce1df89dff1d2 0x2badf3877e277fc7 0xf3f9e3ff81ffe3fd 0xb7cfe78ffe07ff8f

def z335 : W := mkw 0xc12fe08b6092d800 0x3b04bf822d824b60 0x800fe003f000fc07 0x02003f800fc003f0

def z336 : W := mkw 0x2000640d921866c0 0x008001903648619b 0xfc8ffc3ffe38ffd7 0xdbf23ff0fff8e3ff

def z337 : W := mkw 0xcfefa0000092d800 0x233fbe8000024b60 0xcfffe0000000fc3f 0x033fff80000003f0

def z338 : W := mkw 0x0000200000104000 0x0000008000004100 0xe089e0000038e015 0x138227800000e380

def z339 : W := mkw 0x0ed013500d650101 0x443b404d40359404 0x6ff003c00fff0038 0x3dbfc00f003ffc00

def z340 : W := mkw 0x1a101f740b490381 0xc468407dd02d240e 0x7f001ffc0fc003e0 0xf9fc007ff03f000f

def z341 : W := mkw 0x3ed07f7d8f7d63c1 0xc4fb41fdf63df58f 0xfff9ffff8fffe3fd 0xffffe7fffe3fff8f

def z342 : W := mkw 0x5ff89ff60fef8393 0xcd7fe27fd83fbe0e 0x7ff01ffc0fff03f8 0xfdffc07ff03ffc0f

def z343 : W := mkw 0xdfffdbbb6d241800 0x3f7fff6eedb49060 0x5ffffffffe001c3f 0xe97ffffffff80070

def z344 : W := mkw 0x612ce08bd092f456 0x0984b3822f424bd1 0x800fe003f000fc07 0x02003f800fc003f0

def z345 : W := mkw 0x20004009b0002448 0x0080010026c00091 0x00000003f0000000 0x000000000fc00000

def z346 : W := mkw 0xdfffdfffffedb7c7 0xdf7fff7fffffb6df 0xffffffffffffffff 0xffffffffffffffff

def z347 : W := mkw 0xc12fa0000db6d800 0x2304be800036db60 0xa00fe0000ffffc07 0x1e803f80003ffff0

def z348 : W := mkw 0x1ed01b3000000000 0x047b406cc0000000 0x5ff01ffc00000038 0xe17fc07ff0000000

def z349 : W := mkw 0x8ec7000000000000 0x023b1c0000000000 0x0c06000000000002 0x0030180000000000

def z350 : W := mkw 0x0a0016409b402740 0x40280059026d009d 0xff0e1fc3ffc0ffe6 0xfbfc387f0fff03ff

def z351 : W := mkw 0x6b2cf6cbdbd2f756 0x49acb3db2f6f4bdd 0xff0fffc3ffc0ffe7 0xfbfc3fff0fff03ff

def z352 : W := mkw 0xcee3a0000d364800 0x233b8e800034d920 0x6ff1e0000fff0039 0x1dbfc780003ffc00

def z353 : W := mkw 0x358b6cefb6f8efca 0x80d62db3bedbe3bf 0xff8ffffffff8fff7 0xfbfe3fffffffe3ff

def z354 : W := mkw 0x34836c2d26384a88 0x80d20db0b498e12a 0x7c81fc3c0e3803d1 0xd9f207f0f038e00f

def z355 : W := mkw 0xcb6c800009869000 0x232db20000261a40 0xef7e00000fc7fc2e 0x1fbdf800003f1ff0

def z356 : W := mkw 0xc12fa0000092d800 0x2304be8000024b60 0xe3ffe00001fffc3f 0x178fff800007fff0

def z357 : W := mkw 0x2b0c76cfdbd8f7c6 0x40ac31db3f6f63df 0xff8ffffffff8fff7 0xfbfe3fffffffe3ff

def z358 : W := mkw 0xcfef80000d241800 0x233fbe0000349060 0x4fffe0000e001c3f 0x093fff8000380070

def z359 : W := mkw 0x2000640d96386ec8 0x808001903658e1bb 0xf089e03f8e38ffd5 0x9bc22780fe38e3ff

def z360 : W := mkw 0x1010093400090081 0x84404024d0002402 0x0000003c00000000 0x00000000f0000000

def z361 : W := mkw 0x14d01f74066d0381 0xc453407dd019b40e 0x10f01ffc003f03d8 0xe443c07ff000fc0f

def z362 : W := mkw 0x1ec31e203f240e09 0xc47b0c7880fc9038 0x0c061c007e001c02 0x4830187001f80070

def z363 : W := mkw 0x2000600d00184080 0x0080018034006102 0x0081e03c00380011 0x00020780f000e000

def z364 : W := mkw 0xfffffbbbf0106c48 0x1fffffeeefc041b1 0xdffffffff000fc3f 0xe37fffffffc003f0

def z365 : W := mkw 0x1fdc1ff2dbc0b746 0x447f707fcb6f02dd 0xfffe1fffffc0fffe 0xfbfff87fffff03ff

def z366 : W := mkw 0x1483082024200808 0x80520c2080908020 0x0000000000000000 0x0000000000000000

def z367 : W := mkw 0x001005540f6d0381 0xc0004015503db40e 0x73f003fc0fff03f8 0xbdcfc00ff03ffc0f

def z368 : W := mkw 0x20036409b2106e48 0x00800d9026c841b9 0xfc0ffc03fe00ffc7 0xdbf03ff00ff803ff

def z369 : W := mkw 0xdfffdbbf642d0081 0x9f7fff6efd90b402 0x5ffffffff03f003f 0xe57fffffffc0fc00

def z370 : W := mkw 0xbec77e2df6386ec8 0x96fb1df8b7d8e1bb 0xfc8ffc3ffe38ffd7 0xdbf23ff0fff8e3ff

def z371 : W := mkw 0xefffe11d0dbfd890 0x2bbfff847436ff62 0xefffe03c0ffffc3f 0x1fbfff80f03ffff0

def z372 : W := mkw 0x0000200004364800 0x200000800010d920 0x00000000003f0000 0x040000000000fc00

def z373 : W := mkw 0x1ed01f300f240201 0xc47b407cc03c9008 0x5ff01ffc0e000038 0xe97fc07ff0380000

def z374 : W := mkw 0x0b0c128240000000 0x002c304a09000000 0x030003c000000020 0x200c000f00000000

def z375 : W := mkw 0xf4e3ec2db63e6ec8 0xa3d38fb0b6d8f9bb 0xfcfffc3ffe3fffdf 0xdff3fff0fff8ffff

def z376 : W := mkw 0x0003200000104800 0x00000c8000004120 0x800fe0000000fc07 0x02003f80000003f0

def z377 : W := mkw 0x34836c6db6fbefda 0x80d20db1b6dbefbf 0xfc8ffc3fffffffd7 0xdff23ff0ffffffff

def z378 : W := mkw 0x9ed75bbb60000000 0x1e7b5d6eed800000 0x1c061ffff0000002 0xe070187fffc00000

def z379 : W := mkw 0x1fdc1ff64f6d0381 0xc47f707fd93db40e 0x7ffe1fffffff03fe 0xfdfff87ffffffc0f

def z380 : W := mkw 0x0b0c16400bc09300 0x402c3059002f024c 0xff0e1fc00fc0ffe6 0xfbfc387f003f03ff

def z381 : W := mkw 0xdfffdbfb60c38112 0x1f7fff6fed830e04 0x5ffffffff1c7003f 0xe57fffffffc71c00

def z382 : W := mkw 0x1483682924304800 0x00520da0a490c120 0xfc8ffc3ffe38fc17 0xdbf23ff0fff8e3f0

def z383 : W := mkw 0x3f8f7eaff6386ec8 0x80fe3dfabfd8e1bb 0xff8ffffffe38fff7 0xfbfe3ffffff8e3ff

def z384 : W := mkw 0xdfffdfbb76200e08 0x9f7fff7eedd88038 0x5ffffffffe001c3f 0xe97ffffffff80070

def z385 : W := mkw 0x0000040016200e08 0x8000001000588038 0x000000000e001c00 0x0800000000380070

def z386 : W := mkw 0x0000004000400100 0x0000000100010004 0x730003c001c003e0 0xb1cc000f0007000f

def z387 : W := mkw 0x1fd81ff68feda3c3 0xc47f607fda3fb68f 0xfff81fff8fffe3fc 0xffffe07ffe3fff8f

def z388 : W := mkw 0x2003640db6386ec8 0x80800d9036d8e1bb 0xa00fe003fe38ffc7 0x1a803f800ff8e3ff

def z389 : W := mkw 0x000004001b001604 0x40000010006c0058 0x000000000e001c00 0x0800000000380070

def z390 : W := mkw 0xc12fc08bf080b446 0x1b04bf022fc202d1 0x800fe003f000fc07 0x02003f800fc003f0

def z391 : W := mkw 0x2b0f76cbfbd0ff4e 0x40ac3ddb2fef43fd 0xff0fffc3ffc0ffe7 0xfbfc3fff0fff03ff

def z392 : W := mkw 0x0fcc16c2dfe4b746 0x403f305b0b7f92dd 0xfffe1fc3fffffffe 0xfffff87f0fffffff

def z393 : W := mkw 0x010c04c2dbc0b746 0x400430130b6f02dd 0xa00e0003ffc0ffc6 0x1a8038000fff03ff

def z394 : W := mkw 0xfffffbbfe01860c0 0x1fffffeeff806183 0xfffffffff038e3ff 0xf3ffffffffc0e38f

def z395 : W := mkw 0x0b0c128249809000 0x002c304a09260240 0xff0e1fc3ffc0fc26 0xfbfc387f0fff03f0

def z396 : W := mkw 0x2003600920104808 0x00800d8024804120 0x0001e00000000001 0x0000078000000000

def z397 : W := mkw 0xffeffeeffffeffce 0xe3ffbffbbffffbff 0xffffffffffffffff 0xffffffffffffffff

def z398 : W := mkw 0x4b2cb6c2dbd2f746 0x412cb2db0b6f4bdd 0xffffffc3ffffffff 0xffffffff0fffffff

def z399 : W := mkw 0x34836c2db6386ec8 0x80d20db0b6d8e1bb 0x1081fc3ff03803d1 0xc04207f0ffc0e00f

def z400 : W := mkw 0xffffdfbff20826c8 0x9fffff7effc8209b 0x5ffffffff00003ff 0xe17fffffffc0000f

def z401 : W := mkw 0x0b0c16c2d2402746 0x402c305b0b49009d 0x5f0e1fc3f00003e6 0xe17c387f0fc0000f

def z402 : W := mkw 0x1ec01e600f640301 0xc47b0079803d900c 0x7f001fc00fc003e0 0xf9fc007f003f000f

def z403 : W := mkw 0xc13fc19b60000000 0x1b04ff066d800000 0x53ffe3fff000003f 0xa14fff8fffc00000

def z404 : W := mkw 0x2010215480dbe1d2 0x0080408552036f87 0xf3f003fc01ffe3f8 0xb7cfc00ff007ff8f

def z405 : W := mkw 0x0a00000009000000 0x0028000000240000 0x6f0000000fc00020 0x19bc0000003f0000

def z406 : W := mkw 0x2000408b80002052 0x088001022e000081 0x0000000380000000 0x000000000e000000

def z407 : W := mkw 0x34836c2d36384e88 0x80d20db0b4d8e13a 0x0c87fc3c7e381c13 0x48321ff0f1f8e070

def z408 : W := mkw 0x75bbedbfb6386ec8 0x89d6efb6fed8e1bb 0xfffffffffe38ffff 0xfbfffffffff8e3ff

def z409 : W := mkw 0xdfffa9340dbfd881 0xa77ffea4d036ff62 0xefffe03c0ffffc3f 0x1fbfff80f03ffff0

def z410 : W := mkw 0x1ed01f7402490381 0xc47b407dd009240e 0x5ff01ffc000003f8 0xe17fc07ff000000f

def z411 : W := mkw 0x0a041640dbc0b746 0x40281059036f02dd 0xac061c007fc0ffc2 0x5ab0187001ff03ff

def z412 : W := mkw 0xc12f800000000000 0x0304be0000000000 0x000fe00000000007 0x00003f8000000000

def z413 : W := mkw 0x7fbffffffffbffde 0xc9feffffffffefff 0xffffffffffffffff 0xffffffffffffffff

def z414 : W := mkw 0x0000004080c0a142 0x0000000102030285 0xa000000001c0e3c0 0x128000000007038f

def z415 : W := mkw 0xcfffb3500df7d901 0x673ffecd4037df64 0xefffe3c00ffffc3f 0x3fbfff8f003ffff0

def z416 : W := mkw 0xdfffbb300db6d800 0x277ffeecc036db60 0xfffffffc0ffffc3f 0xfffffffff03ffff0

def z417 : W := mkw 0x0b0c36c2dff6ff46 0x602c30db0b7fdbfd 0xff0e1fc3ffffffe6 0xfffc387f0fffffff

def z418 : W := mkw 0xdffffffbfff6ff46 0x7f7fffffefffdbfd 0xffffffffffffffff 0xffffffffffffffff

def z419 : W := mkw 0xdfffdfbb6f240201 0xdf7fff7eedbc9008 0x5ffffffffe00003f 0xe97ffffffff80000

def z420 : W := mkw 0x14c0082004240001 0x8453002080109000 0x0000000000000000 0x0000000000000000

def z421 : W := mkw 0x0b0c000009809000 0x002c300000260240 0x0300000001c00020 0x000c000000070000

def z422 : W := mkw 0x74b3ed3db63b6ed8 0x89d2cfb4f6d8edbb 0xfcfffc3ffe3fffdf 0xdff3fff0fff8ffff

def z423 : W := mkw 0xfffffbffedfff9d2 0x3fffffefffb7ffe7 0xffffffffffffffff 0xffffffffffffffff

def z424 : W := mkw 0xdfffdbbbf080b446 0x1f7fff6eefc202d1 0xdffffffff000fc3f 0xe37fffffffc003f0

def z425 : W := mkw 0xcfef800009809000 0x033fbe0000260240 0xefffe0000fc0fc3f 0x1bbfff80003f03f0

def z426 : W := mkw 0x000020000092d800 0x2000008000024b60 0x800000000000fc00 0x02000000000003f0

def z427 : W := mkw 0x0a0416c2db403746 0x4028105b0b6d00dd 0x1c061fc3fe001fc2 0xe870187f0ff8007f

def z428 : W := mkw 0x010816c2d2c0a746 0x4004205b0b4b029d 0xf3081fc3f1c0e3e4 0xf3cc207f0fc7038f

def z429 : W := mkw 0x0a00124009400100 0x4028004900250004 0x030003c001c00020 0x200c000f00070000

def z430 : W := mkw 0x34836c6dbf7d6fc9 0xc0d20db1b6fdf5bf 0xfc8ffc3fffffffd7 0xdff23ff0ffffffff

def z431 : W := mkw 0x1483082020000000 0x00520c2080800000 0x0c061c0070000002 0x4030187001c00000

def z432 : W := mkw 0x001001d200410112 0x0800400748010404 0x000003c000000000 0x2000000f00000000

def z433 : W := mkw 0xcfff939240000000 0x1f3ffe4e49000000 0x4fffe3c00000003f 0x213fff8f00000000

def z434 : W := mkw 0x000000c280402142 0x000000030a010085 0x100003c3800003c0 0xa040000f0e00000f

def z435 : W := mkw 0x3483682da43868c8 0x80d20da0b690e1a3 0xf089e03f8038e3d5 0x93c22780fe00e38f

def z436 : W := mkw 0x1ed009340d2d0081 0x847b4024d034b402 0x6ff0003c0fff0038 0x1dbfc000f03ffc00

def z437 : W := mkw 0xdfefc82920000000 0x037fbf20a4800000 0x5ffffc3ff000003f 0xc17ffff0ffc00000

def z438 : W := mkw 0xd4f3dbbb60000000 0x1f53cf6eed800000 0x10f1fffff0000019 0xe043c7ffffc00000

def z439 : W := mkw 0x0000200004304800 0x000000800010c120 0xa00000000e38fc00 0x1a8000000038e3f0

def z440 : W := mkw 0x7ffcffffdffff7d7 0xcdfff3ffff7fffdf 0xffffffffffffffff 0xffffffffffffffff

def z441 : W := mkw 0xdffffbbb64364800 0x3f7fffeeed90d920 0x5ffffffff03f003f 0xe57fffffffc0fc00

def z442 : W := mkw 0x0010015400490180 0x0000400550012406 0x100003fc000003c0 0xa040000ff000000f

def z443 : W := mkw 0xf5afec2db6bafec8 0xa3d6bfb0b6daebfb 0xfc8ffc3ffe38ffd7 0xdbf23ff0fff8e3ff

def z444 : W := mkw 0xcb7cd39b40000000 0x1f2df34e6d000000 0x53f9e3ff8000003d 0xa14fe78ffe000000

def z445 : W := mkw 0x3e837e6dbf786fc8 0xc0fa0df9b6fde1bf 0xff8ffffffff8fff7 0xfbfe3fffffffe3ff

def z446 : W := mkw 0xcfefa082ddb6fc46 0x233fbe820b76dbf1 0xefffe003fffffc3f 0x1fbfff800ffffff0

def z447 : W := mkw 0xf4f3ed3db6386ec8 0x9fd3cfb4f6d8e1bb 0xfcfffc3ffe38ffdf 0xdbf3fff0fff8e3ff

def z448 : W := mkw 0x20000404920826c8 0x808000101248209b 0x00000000000003c0 0x000000000000000f

def z449 : W := mkw 0x010c00c2d0c0b546 0x000430030b4302d5 0xf30e03c3f1c0ffe6 0xb3cc380f0fc703ff

def z450 : W := mkw 0xfffffbbbe092e052 0x1fffffeeef824b81 0xdffffffff000e03f 0xe37fffffffc00380

def z451 : W := mkw 0x30105fbff20826c8 0x9cc0417effc8209b 0x10001ffff00003c0 0xe040007fffc0000f

def z452 : W := mkw 0xcb7c97d2dbc0b746 0x5f2df25f4b6f02dd 0xff7e1fc3ffc0ffee 0xfbfdf87f0fff03ff

def z453 : W := mkw 0xcfffc19b00000000 0x0b3fff066c000000 0x5fffe3ff8000003f 0xa17fff8ffe000000

def z454 : W := mkw 0x14d00d34062d0281 0x84534034d018b40a 0x7cf01c3c0e3f03d8 0xddf3c070f038fc0f

def z455 : W := mkw 0xc12fa082d092fc46 0x2304be820b424bf1 0x800fe003f000fc07 0x02003f800fc003f0

def z456 : W := mkw 0xcfefa0c28df6f942 0x233fbe830a37dbe5 0xffffe3c38fffffff 0xbfffff8f0e3fffff

def z457 : W := mkw 0xdffc9f740fef9381 0xe77ff27dd03fbe4e 0x7ff01ffc0fff03f8 0xfdffc07ff03ffc0f

def z458 : W := mkw 0x000016c2dbc0b746 0x4000005b0b6f02dd 0xb0001fc3ffc0ffc0 0xfac0007f0fff03ff

def z459 : W := mkw 0x0b0c04409bc0b746 0x402c3011026f02dd 0xef0e00000fc0ffe6 0x1bbc3800003f03ff

def z460 : W := mkw 0x65bbe1df84fbe9d2 0x0996ef877e13efa7 0xffffe3ff8fffffff 0xbfffff8ffe3fffff

def z461 : W := mkw 0xefefe009bdb6fc48 0x23bfbf8026f6dbf1 0xefffe003fffffc3f 0x1fbfff800ffffff0

def z462 : W := mkw 0x14800c24962826c0 0x805200309258a09b 0xfc8e1c3ffe38ffd6 0xdbf23870fff8e3ff

def z463 : W := mkw 0x010c008240809006 0x0004300209020240 0x0000000000000000 0x0000000000000000

def z464 : W := mkw 0xfffffffffff8ffce 0xdfffffffffffe3ff 0xfffffffffff8ffff 0xfbffffffffffe3ff

def z465 : W := mkw 0xffffffff8ffffbd3 0xeffffffffe3fffef 0xffffffff8fffffff 0xfffffffffe3fffff

def z466 : W := mkw 0x0b0c0082d980b446 0x002c30020b6602d1 0xef0e0003ffc0fc26 0x1bbc38000fff03f0

def z467 : W := mkw 0xdef3bf740f7f4b81 0xe77bcefdd03dfd2e 0x7ff1fffc0fff03f9 0xfdffc7fff03ffc0f

def z468 : W := mkw 0x14834c29b2002640 0x00520d30a6c80099 0xfc8ffc3ffe00ffd7 0xdbf23ff0fff803ff

def z469 : W := mkw 0xdffc9bb240000000 0x1f7ff26ec9000000 0x5ff01ffc00000038 0xe17fc07ff0000000

def z470 : W := mkw 0x30105fff824923d3 0xccc0417ffe09248f 0x10001fff800003c0 0xe040007ffe00000f

def z471 : W := mkw 0x8ec700000d241800 0x223b1c0000349060 0x6ff600000fff1c3a 0x1dbfd800003ffc70

def z472 : W := mkw 0xcfef80000da69800 0x233fbe0000369a60 0x0f7600000fc71c2a 0x0c3dd800003f1c70

def z473 : W := mkw 0x0a1017540b490380 0x4028405d502d240e 0x7ff01ffc0fff03f8 0xfdffc07ff03ffc0f

def z474 : W := mkw 0x1ed01f3406280280 0x847b407cd018a00a 0x7ff01ffc0e3803f8 0xf9ffc07ff038e00f

def z475 : W := mkw 0x7138fbffe0dbe1d2 0x1dc4e3efff836f87 0xf3f9fffff1ffe3fd 0xf7cfe7ffffc7ff8f

def z476 : W := mkw 0x1fdc1ff64fed9387 0xc47f707fd93fb64e 0x7ff01ffc0fff03f8 0xfdffc07ff03ffc0f

def z477 : W := mkw 0x000012c240400106 0x4000004b09010004 0x000003c000000000 0x2000000f00000000

def z478 : W := mkw 0x1ed01f340f2d0281 0xc47b407cd03cb40a 0x0cf01c3c0e3f0018 0x4c33c070f038fc00

def z479 : W := mkw 0x6138e5df92dbe7d2 0x0984e3977e4b6f9f 0xffffffffffffffff 0xffffffffffffffff

def z480 : W := mkw 0x6030e1df805b61d2 0x0980c3877e016d87 0x10f1e3ff803f03d9 0xa443c78ffe00fc0f

def z481 : W := mkw 0x0b0c16c25bc09706 0x402c305b096f025c 0x0f061fc07fc01c22 0x683c187f01ff0070

def z482 : W := mkw 0x201061df805961d2 0x088041877e016587 0xf089e3ff8038e3d5 0xb3c2278ffe00e38f

def z483 : W := mkw 0x75bbe9ffa4fbe9da 0x89d6efa7fe93efa7 0xf3f9e3ff81ffe3fd 0xb7cfe78ffe07ff8f

def z484 : W := mkw 0xcb7c93d249c09106 0x5f2df24f49270244 0x037003c001c00028 0x200dc00f00070000

def z485 : W := mkw 0x010800c200c08102 0x0004200308030204 0x030003c001c00020 0x200c000f00070000

def z486 : W := mkw 0x7ef0ff7d0f7f4391 0xcdfbc3fdf43dfd0e 0x7ff1fffc0fff03f9 0xfdffc7fff03ffc0f

def z487 : W := mkw 0x000004000f240201 0xc0000010003c9008 0x000000000e000000 0x0800000000380000

def z488 : W := mkw 0x6138e1df80dbe1d2 0x0984e3877e036f87 0x9009e3ff8000e3c5 0xa240278ffe00038f

def z489 : W := mkw 0xdffc9ff64f6d0381 0xdf7ff27fd93db40e 0x7ff01ffc0fff03f8 0xfdffc07ff03ffc0f

def z490 : W := mkw 0x4030c11900000000 0x0900c30464000000 0x00f1e03c00000019 0x0003c780f0000000

def z491 : W := mkw 0xcfffa1d20df7d912 0x2b3ffe874837df64 0xefffe3c00ffffc3f 0x3fbfff8f003ffff0

def z492 : W := mkw 0x3ed03f749f7d6fc9 0xc4fb40fdd27df5bf 0xfff01ffc0ffffff8 0xffffc07ff03fffff

def z493 : W := mkw 0x0000040012000600 0x0000001000480018 0x0c061c007e001c02 0x4830187001f80070

def z494 : W := mkw 0xfffffbbf64384888 0x9fffffeefd90e122 0x5ffffffff038003f 0xe17fffffffc0e000

def z495 : W := mkw 0x200024049fbefec8 0xa0800090127efbfb 0xa00000000fffffc0 0x1e800000003fffff

def z496 : W := mkw 0x010c008240000000 0x0004300209000000 0x000e0003f0000006 0x000038000fc00000

def z497 : W := mkw 0xfffffffffbdbf7d6 0x5fffffffffef6fdf 0xffffffffffffffff 0xffffffffffffffff

def z498 : W := mkw 0x0050011000050001 0x0401400440001400 0x0070000000070008 0x0401c00000001c00

def z499 : W := mkw 0x34936dffb6796fda 0x88d24db7fed9e5bf 0xfc8ffffffe38ffd7 0xfbf23ffffff8e3ff

def z500 : W := mkw 0xcfef928240000000 0x033fbe4a09000000 0x5fffffc3f000003f 0xe17fffff0fc00000

def z501 : W := mkw 0x4138a15400dbc180 0x0104e28550036f06 0xf3f9e3fc01ffe3fd 0xb7cfe78ff007ff8f

def z502 : W := mkw 0xfffffffff6fbefda 0x9fffffffffdbefbf 0xffffffffffffffff 0xffffffffffffffff

def z503 : W := mkw 0x7138edffb2dbe7da 0x89c4e3b7fecb6f9f 0xf3f9fffff1ffe3fd 0xf7cfe7ffffc7ff8f

def z504 : W := mkw 0x14834c2936200e08 0x80520d30a4d88038 0x5c8ffc3ffe001c17 0xc9723ff0fff80070

def z505 : W := mkw 0xd5ffc9bb60000000 0x1f57ff26ed800000 0x00ffe03ff000001f 0x0003ff80ffc00000

def z506 : W := mkw 0x34836c29b6306e48 0x80d20db0a6d8c1b9 0x8c0ffc03fe00fc07 0x4a303ff00ff803f0

def z507 : W := mkw 0x2483600d843868c0 0x00920d803610e1a3 0xfc8fe03f8e38ffd7 0x9bf23f80fe38e3ff

def z508 : W := mkw 0x34834c2db20826c8 0x80d20d30b6c8209b 0x5c8ffc3ff00003d7 0xc1723ff0ffc0000f

def z509 : W := mkw 0x30005eeff24827ce 0xc0c0017bbfc9209f 0x10001ffff00003c0 0xe040007fffc0000f

def z510 : W := mkw 0x0000000090002440 0x0000000002400091 0x800e0003f000fc06 0x020038000fc003f0

def z511 : W := mkw 0xdef3df7d2f6d0381 0xdf7bcf7df4bdb40e 0x7ff1fffc0fff03f9 0xfdffc7fff03ffc0f

def z512 : W := mkw 0x10001a2060000000 0x1440006881800000 0x00001c0070000000 0x4000007001c00000

def z513 : W := mkw 0x1ec01e640f6d0381 0xc47b0079903db40e 0x2c001c000fff03c0 0x5cb00070003ffc0f

def z514 : W := mkw 0x75f8e9ff84ffe1d3 0x8dd7e3a7fe13ff87 0xf3f9e3ff81ffe3fd 0xb7cfe78ffe07ff8f

def z515 : W := mkw 0x3ed37f7d2f7d4b89 0xc4fb4dfdf4bdf52e 0x7ff1fffc0fff03f9 0xfdffc7fff03ffc0f

def z516 : W := mkw 0x74f0e93d043f4091 0x8dd3c3a4f410fd02 0x00f1e03c003f0019 0x0403c780f000fc00

def z517 : W := mkw 0x000020000092c000 0x0000008000024b00 0xa000000001ffe000 0x168000000007ff80

def z518 : W := mkw 0xbec76c2dbf3c7ec8 0xa2fb1db0b6fcf1fb 0xfc8ffc3ffe38ffd7 0xdbf23ff0fff8e3ff

def z519 : W := mkw 0x000004449fedb7c7 0xc0000011127fb6df 0xa00000000fffffc0 0x1e800000003fffff

def z520 : W := mkw 0xdfffdbfb69c09106 0x5f7fff6feda70244 0x5ffffffff1c0003f 0xe17fffffffc70000

def z521 : W := mkw 0x0003000030000c08 0x00000c0000c00030 0x0006000070001c02 0x0000180001c00070

def z522 : W := mkw 0x14900d7406690380 0x80524035d019a40e 0x7ff01ffc0fff03f8 0xfdffc07ff03ffc0f

def z523 : W := mkw 0x0a04120040000000 0x0028104801000000 0x0c061c0070000002 0x4030187001c00000

def z524 : W := mkw 0x0b0c16c24bc09306 0x402c305b092f024c 0x7f001fc00fc003e0 0xf9fc007f003f000f

def z525 : W := mkw 0xc070811000000000 0x1f01c20440000000 0x0070000000000008 0x0001c00000000000

def z526 : W := mkw 0xfffffbbf601b4090 0x1fffffeefd806d02 0x5ffffffff03f003f 0xe57fffffffc0fc00

def z527 : W := mkw 0x3ed05f7dbf6d27c9 0xc4fb417df6fdb49f 0x7ff01fffffff03f8 0xfdffc07ffffffc0f

def z528 : W := mkw 0xe13fe1df80dbf9d2 0x2b84ff877e036fe7 0xf3ffe3ff81ffffff 0xb7cfff8ffe07ffff

def z529 : W := mkw 0xcfefe08b6db6d800 0x3b3fbf822db6db60 0xefffe003fffffc3f 0x1fbfff800ffffff0

def z530 : W := mkw 0x0000004009c09106 0x4000000100270244 0x0000000001c00000 0x0000000000070000

def z531 : W := mkw 0xcb2fd6cbfbc0b746 0x5b2cbf5b2fef02dd 0xff0fffc3ffc0ffe7 0xfbfc3fff0fff03ff

def z532 : W := mkw 0x9ec75a2960000000 0x167b1d68a5800000 0x5c8ffc3ff0000017 0xc1723ff0ffc00000

def z533 : W := mkw 0x0000040002000200 0x0000001000080008 0x7c001c000e0003c0 0xd9f000700038000f

def z534 : W := mkw 0x1ec01a2000000000 0x047b006880000000 0x0c001c0000000000 0x4030007000000000

def z535 : W := mkw 0x4128c08b00000000 0x0904a3022c000000 0x0009e00380000005 0x000027800e000000

def z536 : W := mkw 0xdfffdffb6b400300 0x5f7fff7fedad000c 0x7fffffffffc003ff 0xf9ffffffffff000f

def z537 : W := mkw 0x1f8f5eebfbc0b746 0x407e3d7bafef02dd 0xff8fffffffc0fff7 0xfbfe3fffffff03ff

def z538 : W := mkw 0xcb6ca0000db6d800 0x232db2800036db60 0xa37000000ffffc28 0x1e8dc000003ffff0

def z539 : W := mkw 0xffffffffefffe3d3 0xdfffffffffbfff8f 0xffffffffffffe3ff 0xffffffffffffff8f

def z540 : W := mkw 0x1010493920000000 0x1c404124e4800000 0x0000003c00000000 0x00000000f0000000

def z541 : W := mkw 0x2003600db0186cc8 0x00800d8036c061b3 0xf08fe03ff038ffd7 0x93c23f80ffc0e3ff

def z542 : W := mkw 0x8fcf00000da49800 0x223f3c0000369260 0xef0e00000fc0fc26 0x1bbc3800003f03f0

def z543 : W := mkw 0xdffffbbb64304800 0x1f7fffeeed90c120 0xfffffffffe38fc3f 0xfbfffffffff8e3f0

def z544 : W := mkw 0x4128800000000000 0x0104a20000000000 0x43f9e0000000003d 0x010fe78000000000

def z545 : W := mkw 0xdfffdfbb7b001604 0x5f7fff7eedec0058 0x5ffffffffe001c3f 0xe97ffffffff80070

def z546 : W := mkw 0x24836009b4306c48 0x00920d8026d0c1b1 0xec8fe003fe38fc17 0x1bb23f800ff8e3f0

def z547 : W := mkw 0x6128e00d809ae0c0 0x0184a38036026b83 0xf3f9e03f81ffe3fd 0x97cfe780fe07ff8f

def z548 : W := mkw 0xeffff7dfdfffffd6 0x6bbfffdf7f7fffff 0xffffffffffffffff 0xffffffffffffffff

def z549 : W := mkw 0x1ed01b34042d0081 0x847b406cd010b402 0x5ff01ffc003f0038 0xe57fc07ff000fc00

def z550 : W := mkw 0x0b0c16c24b400300 0x402c305b092d000c 0x7f0e1fc3ffc003e6 0xf9fc387f0fff000f

def z551 : W := mkw 0x0000004000c38112 0x0000000100030e04 0x0000000001c70000 0x0400000000071c00

def z552 : W := mkw 0x4128a0000db6d800 0x2104a2800036db60 0xe3f9e0000ffffc3d 0x1f8fe780003ffff0

def z553 : W := mkw 0xcfefb2c24df6d906 0x633fbecb0937db64 0xefffe3c00ffffc3f 0x3fbfff8f003ffff0

def z554 : W := mkw 0x0a5017500b450301 0x4429405d402d140c 0x7f701fc00fc703e8 0xfdfdc07f003f1c0f

def z555 : W := mkw 0x0b0c04009b80b640 0x002c3010026e02d9 0xff0e1c03ffc0ffe6 0xdbfc38700fff03ff

def z556 : W := mkw 0xe12fe009b092fc48 0x2384bf8026c24bf1 0x800fe003f000fc07 0x02003f800fc003f0

def z557 : W := mkw 0x6138e11d009bc090 0x0984e38474026f02 0xe3f9e03c01ffe03d 0x178fe780f007ff80

def z558 : W := mkw 0x14901f7406690381 0xc452407dd019a40e 0x7c801ffc0e3803d0 0xf9f2007ff038e00f

def z559 : W := mkw 0x3ed03f748fffe3d3 0xc4fb40fdd23fff8f 0xfff01ffc0fffe3f8 0xffffc07ff03fff8f

def z560 : W := mkw 0x0000164002400300 0x400000590009000c 0x10001fc0000003c0 0xe040007f0000000f

def z561 : W := mkw 0x211841df80c9a1d2 0x088461077e032687 0xf30803ff81c0e3e4 0xb3cc200ffe07038f

def z562 : W := mkw 0xdfffbff6dfffffc7 0xe77ffeffdb7fffff 0xffffffffffffffff 0xffffffffffffffff

def z563 : W := mkw 0x210820c680dbe1d2 0x008420831a036f87 0xf30803c381ffe3e4 0xb7cc200f0e07ff8f

def z564 : W := mkw 0xdfffdbbb6d240000 0x1f7fff6eedb49000 0x7fffffffffff003f 0xfdfffffffffffc00

def z565 : W := mkw 0xc5efa00004b6d800 0x2317be800012db60 0x80ffe000003ffc1f 0x0603ff800000fff0

def z566 : W := mkw 0x0000000009869000 0x2000000000261a40 0x0000000001c70000 0x0400000000071c00

def z567 : W := mkw 0x1fdc1bb240000000 0x047f706ec9000000 0x5ffe1ffff000003e 0xe17ff87fffc00000

def z568 : W := mkw 0x7ffbffffbfffefdb 0xcdffeffffeffffbf 0xffffffffffffffff 0xffffffffffffffff

def z569 : W := mkw 0x0b0c000000000000 0x002c300000000000 0x4f0e000000000026 0x013c380000000000

def z570 : W := mkw 0x0000128240000000 0x0000004a09000000 0x10001fc3f0000000 0xe040007f0fc00000

def z571 : W := mkw 0xefefe00d8dbef8c0 0x23bfbf803636fbe3 0xffffe03f8fffffff 0x9fffff80fe3fffff

def z572 : W := mkw 0x30006c2db6386ec8 0x80c001b0b6d8e1bb 0xb0001c3ffe38ffc0 0xdac00070fff8e3ff

def z573 : W := mkw 0x75b8edff86fbe3d2 0x89d6e3b7fe1bef8f 0xfff9ffff8fffe3fd 0xffffe7fffe3fff8f

def z574 : W := mkw 0x6b78f3df89dfe1d3 0x4dade3cf7e277f87 0xf3f9e3ff81ffe3fd 0xb7cfe78ffe07ff8f

def z575 : W := mkw 0xcb7c935009c79101 0x672df24d40271e44 0x037003c001c70028 0x240dc00f00071c00

def z576 : W := mkw 0x0a0016000b000200 0x40280058002c0008 0x0c001c000e000000 0x4830007000380000

def z577 : W := mkw 0xdfffdfbf66280280 0x9f7fff7efd98a00a 0x7ffffffffe3803ff 0xf9fffffffff8e00f

def z578 : W := mkw 0xd4f3a934043f4881 0xa753cea4d010fd22 0x00f1e03c003f0019 0x0403c780f000fc00

def z579 : W := mkw 0x0a04120049001004 0x4028104801240040 0x0000000000000000 0x0000000000000000

def z580 : W := mkw 0x0ec016400f640300 0x403b0059003d900c 0x7ff01fc00fff03f8 0xfdffc07f003ffc0f

def z581 : W := mkw 0x2000240496386ec8 0x808000901258e1bb 0xfc0e1c03fe38ffc6 0xdbf038700ff8e3ff

def z582 : W := mkw 0xdfef9a2060000000 0x177fbe6881800000 0x4ffffc007000003f 0x413ffff001c00000

def z583 : W := mkw 0x201061df80dbe1d2 0x088041877e036f87 0xb00003ff81ffe3c0 0xb6c0000ffe07ff8f

def z584 : W := mkw 0x0b5c17d2dbc5b747 0x442d705f4b6f16dd 0xff7e1fc3ffc7ffee 0xfffdf87f0fff1fff

def z585 : W := mkw 0x0f8f20000db0d800 0x003e3c800036c360 0xef8fe0000ff8fc37 0x1bbe3f80003fe3f0

def z586 : W := mkw 0x6138f7dfd2dbe7d6 0x4984e3df7f4b6f9f 0xf3f9fffff1ffe3fd 0xf7cfe7ffffc7ff8f

def z587 : W := mkw 0xcb7fd39b60000000 0x1f2dff4e6d800000 0x037fe3c3f000002f 0x200dff8f0fc00000

def z588 : W := mkw 0x6b3cf3dfc9dbf1d6 0x49acf3cf7f276fc7 0xf3f9e3ff81ffe3fd 0xb7cfe78ffe07ff8f

def z589 : W := mkw 0x1ed01f749f6d27c1 0xc47b407dd27db49f 0xfffe1ffffffffffe 0xfffff87fffffffff

def z590 : W := mkw 0xe13fe1dfe0dbe1d2 0x1b84ff877f836f87 0xf3ffe3fff1ffe3ff 0xb7cfff8fffc7ff8f

def z591 : W := mkw 0x4138c1db80c0a142 0x0904e3076e030285 0xf3f9e3ff81c0e3fd 0xb3cfe78ffe07038f

def z592 : W := mkw 0x3ec36c2dbf3c6ec8 0x80fb0db0b6fcf1bb 0xfffffc3fffffffff 0xdffffff0ffffffff

def z593 : W := mkw 0x0b0c16005b809604 0x402c3058016e0258 0xef0e1c007fc0fc26 0x5bbc387001ff03f0

def z594 : W := mkw 0xc023c00920000000 0x1b008f0024800000 0x0001e00000000001 0x0000078000000000

def z595 : W := mkw 0x200024449bdbf7d6 0x40800091126f6fdf 0xa00000000fffffc0 0x1e800000003fffff

def z596 : W := mkw 0x010c0482d280b646 0x000430120b4a02d9 0xfc0e1c03fe00ffc6 0xdbf038700ff803ff

def z597 : W := mkw 0xd5afc8ab60000000 0x1b56bf22ad800000 0x5c8ffc3ff0000017 0xc1723ff0ffc00000

def z598 : W := mkw 0xcb2fb6c2dbd2ff46 0x632cbedb0b6f4bfd 0xff0fffc3ffc0ffe7 0xfbfc3fff0fff03ff

def z599 : W := mkw 0x6128e0cb80d2e152 0x0984a3832e034b85 0xf309e3c381c0e3e5 0xb3cc278f0e07038f

def z600 : W := mkw 0x0108000000808000 0x0004200000020200 0xe308000001c0e024 0x138c200000070380

def z601 : W := mkw 0x0ec000000d240000 0x003b000000349000 0x0c0000000e000000 0x0830000000380000

def z602 : W := mkw 0x2b0c36c6dff8ffce 0xc0ac30db1b7fe3ff 0xff0e1fc3fff8ffe6 0xfbfc387f0fffe3ff

def z603 : W := mkw 0x10101ff6d24927c7 0xc440407fdb49249f 0x10001ffff00003c0 0xe040007fffc0000f

def z604 : W := mkw 0x10000c2402080280 0x804000309008200a 0x10001c3c000003c0 0xc0400070f000000f

def z605 : W := mkw 0xcb6c800000000000 0x032db20000000000 0x0370000000000028 0x000dc00000000000

def z606 : W := mkw 0xcfefa00004304800 0x033fbe800010c120 0xefffe0000e38fc3f 0x1bbfff800038e3f0

def z607 : W := mkw 0x0483240096306e40 0x00120c900258c1b9 0xfc8ffc03fe38ffd7 0xdbf23ff00ff8e3ff

def z608 : W := mkw 0x10001e2002000201 0xc440007880080008 0x00001c0000000000 0x4000007000000000

def z609 : W := mkw 0x1480082000000000 0x0052002080000000 0x5c801c3c00000010 0xc1720070f0000000

def z610 : W := mkw 0x30036c2db2186ec8 0x80c00db0b6c861bb 0x900ffc3ff000ffc7 0xc2403ff0ffc003ff

def z611 : W := mkw 0x1a501f740b4d0381 0xc469407dd02d340e 0x13701ffc01c703e8 0xe44dc07ff0071c0f

def z612 : W := mkw 0x1b1c1ff6dbc9b7c7 0xc46c707fdb6f26df 0xff0e1fffffc0ffe6 0xfbfc387fffff03ff

def z613 : W := mkw 0xd4f3c93d242d0081 0x9f53cf24f490b402 0x00f1e03c003f0019 0x0403c780f000fc00

def z614 : W := mkw 0xf5fbe9ffa0dbe1d2 0x1fd7efa7fe836f87 0xf3f9e3ff81ffe3fd 0xb7cfe78ffe07ff8f

def z615 : W := mkw 0xd4f3c93920000000 0x1f53cf24e4800000 0x5cfffc3ff000001f 0xc173fff0ffc00000

def z616 : W := mkw 0x6128e0cf80dbe1d2 0x0984a3833e036f87 0xa009e00381ffe3c5 0x168027800e07ff8f

def z617 : W := mkw 0x358f6caff6b8fece 0x80d63db2bfdae3fb 0xfc8ffc3ffe38ffd7 0xdbf23ff0fff8e3ff

def z618 : W := mkw 0x200024448fffe3d3 0xc0800091123fff8f 0xa00000000fffe3c0 0x1e800000003fff8f

def z619 : W := mkw 0x6138e5df8fffe3d3 0xc984e3977e3fff8f 0xf3f9e3ff8fffe3fd 0xbfcfe78ffe3fff8f

def z620 : W := mkw 0xcfef800009869000 0x233fbe0000261a40 0x4fffe00001c7003f 0x053fff8000071c00

def z621 : W := mkw 0x5ff8bf740fffc381 0xc57fe2fdd03fff0e 0xfff9fffc0fffe3fd 0xffffe7fff03fff8f

def z622 : W := mkw 0x00000004042d0081 0x800000001010b402 0x00000000003f0000 0x040000000000fc00

def z623 : W := mkw 0xd4f3e93924364800 0x3f53cfa4e490d920 0x00f1e03c003f0019 0x0403c780f000fc00

def z624 : W := mkw 0x6ff8e1df8dffe1d2 0x09bfe3877e37ff87 0xfff9e3ff8fffe3fd 0xbfffe78ffe3fff8f

def z625 : W := mkw 0x20000044804921d2 0x0080000112012487 0x00000000000003c0 0x000000000000000f

def z626 : W := mkw 0x2b1c57dfdbc9b7d6 0x48ac715f7f6f26df 0xff0e1fffffc0ffe6 0xfbfc387fffff03ff

def z627 : W := mkw 0x30105bffe04921d2 0x1cc0416fff812487 0x10001ffff00003c0 0xe040007fffc0000f

def z628 : W := mkw 0x0000000009809000 0x0000000000260240 0xa00000000fc0fc00 0x1a800000003f03f0

def z629 : W := mkw 0xdfffdffbf2402746 0x5f7fff7fefc9009d 0x5ffffffff00003ff 0xe17fffffffc0000f

def z630 : W := mkw 0x9ec71e2076200e08 0x967b1c7881d88038 0x0c061c007e001c02 0x4830187001f80070

def z631 : W := mkw 0xdfefac203fb6de08 0xa37fbeb080fedb78 0xeffffc007ffffc3f 0x5fbffff001fffff0

def z632 : W := mkw 0x4128800000828000 0x0104a20000020a00 0x0370000001c70028 0x040dc00000071c00

def z633 : W := mkw 0xe12fe08bf0106c48 0x1b84bf822fc041b1 0x800fe003f000fc07 0x02003f800fc003f0

def z634 : W := mkw 0xffffdbffe04921d2 0x1fffff6fff812487 0x5ffffffff00003ff 0xe17fffffffc0000f

def z635 : W := mkw 0xcfefa0000db6d800 0x233fbe800036db60 0x03f1e00001ff0039 0x040fc7800007fc00

def z636 : W := mkw 0x75abecafb6baeeda 0x89d6afb2bedaebbb 0xfc8ffc3ffe38ffd7 0xdbf23ff0fff8e3ff

def z637 : W := mkw 0x0b0c12c2c0c0a142 0x002c304b0b030285 0xff0e1fc3f1c0e3e6 0xf3fc387f0fc7038f

def z638 : W := mkw 0x0b0c16c6dfedb7c7 0xc02c305b1b7fb6df 0xff0e1fc3ffffffe6 0xfffc387f0fffffff

def z639 : W := mkw 0x34836c2db6386ec8 0x80d20db0b6d8e1bb 0xa081e03c0e38ffd1 0x1a820780f038e3ff

def z640 : W := mkw 0xc12c800000829000 0x2304b20000020a40 0x0000000000000000 0x0000000000000000

def z641 : W := mkw 0xc5afa00004b2d800 0x2316be800012cb60 0xec8fe0000e38fc17 0x1bb23f800038e3f0

def z642 : W := mkw 0x0ec020000db6d800 0x203b00800036db60 0xeff000000ffffc38 0x1fbfc000003ffff0

def z643 : W := mkw 0x1ed33f740f7d4b81 0xc47b4cfdd03df52e 0xfffffffc0fffffff 0xfffffffff03fffff

def z644 : W := mkw 0x75bbe9ffa0dbe1d2 0x09d6efa7fe836f87 0xfffffffff1ffe3ff 0xf7ffffffffc7ff8f

def z645 : W := mkw 0x00000082d0002446 0x000000020b400091 0x00000003f0000000 0x000000000fc00000

def z646 : W := mkw 0x000000009080b446 0x00000000024202d1 0x800000000000fc00 0x02000000000003f0

def z647 : W := mkw 0x4b3cd7dbdbc0b746 0x492cf35f6f6f02dd 0xffffffffffc0ffff 0xfbffffffffff03ff

def z648 : W := mkw 0xdef7db3960000000 0x1f7bdf6ce5800000 0x0cf7fc3c7000001b 0x4033dff0f1c00000

def z649 : W := mkw 0x0a40120009040001 0x4429004800241000 0x0000000000000000 0x0000000000000000

def z650 : W := mkw 0x000000000d241800 0x2000000000349060 0x000000000e001c00 0x0800000000380070

def z651 : W := mkw 0x2483240496386ec8 0x80920c901258e1bb 0xec8fe0000e38ffd7 0x1bb23f800038e3ff

def z652 : W := mkw 0x0000400900000000 0x0000010024000000 0x5089e03f80000015 0x81422780fe000000

def z653 : W := mkw 0x0483000000000000 0x00120c0000000000 0x4c8fe00000000017 0x01323f8000000000

def z654 : W := mkw 0x3483682d24384888 0x80d20da0b490e122 0x5c8ffc3ff0380017 0xc1723ff0ffc0e000

def z655 : W := mkw 0xffffff7dbfffffc9 0xe7fffffdf6ffffff 0xffffffffffffffff 0xffffffffffffffff

def z656 : W := mkw 0x6128e08f809ae0d2 0x0984a3823e026b83 0xf089e03f8038e3d5 0x93c22780fe00e38f

def z657 : W := mkw 0xc5eba00004b6c800 0x2317ae800012db20 0xe3f9e00001ffe03d 0x178fe7800007ff80

def z658 : W := mkw 0x0b0c12c2d9c0b546 0x402c304b0b6702d5 0x830e03c3f1c0fc26 0x220c380f0fc703f0

def z659 : W := mkw 0xe5fbe1df84ffe9d2 0x2b97ef877e13ffa7 0xf3f9e3ff81ffe3fd 0xb7cfe78ffe07ff8f

def z660 : W := mkw 0x14832c2406384a80 0x80520cb09018e12a 0xfc8ffc3c0e38ffd7 0xdbf23ff0f038e3ff

def z661 : W := mkw 0xc023a00000124800 0x23008e8000004920 0x0001e00000000001 0x0000078000000000

def z662 : W := mkw 0x14830c20b6202e48 0x80520c3082d880b9 0xfc0e1c03fe00ffc6 0xdbf038700ff803ff

def z663 : W := mkw 0x0a0016440f6d0381 0xc0280059103db40e 0x7f001fc00fff03e0 0xfdfc007f003ffc0f

def z664 : W := mkw 0x6138e19f801860c0 0x0984e3867e006183 0xf3f9e3ff8038e3fd 0xb3cfe78ffe00e38f

def z665 : W := mkw 0x200020448dfff9d2 0x208000811237ffe7 0xa00000000fffffc0 0x1e800000003fffff

def z666 : W := mkw 0x75abec2db6baeec8 0x81d6afb0b6daebbb 0xfffffc3fffffffff 0xdffffff0ffffffff

def z667 : W := mkw 0x010804c29bc0b746 0x400420130a6f02dd 0xf30803c38fc0ffe4 0xbbcc200f0e3f03ff

def z668 : W := mkw 0xcb7c939240000000 0x1f2df24e49000000 0x5f7e1fc3f000002e 0xe17df87f0fc00000

def z669 : W := mkw 0x30004c2db20826c8 0x80c00130b6c8209b 0xfc0e1c3ffe00ffc6 0xdbf03870fff803ff

def z670 : W := mkw 0xefefa4049fbefec8 0xa3bfbe90127efbfb 0xefffe0000fffffff 0x1fbfff80003fffff

def z671 : W := mkw 0x1ec00c240f2c0280 0x807b0030903cb00a 0x7ff01c3c0fff03f8 0xddffc070f03ffc0f

def z672 : W := mkw 0xcfefb6005fb6de04 0x633fbed8017edb78 0xeffffc007ffffc3f 0x5fbffff001fffff0

def z673 : W := mkw 0xcb6ca0000996d000 0x232db28000265b40 0xe3f9e00001ffe03d 0x178fe7800007ff80

def z674 : W := mkw 0x04c0000004240000 0x0013000000109000 0x00f00000003f0018 0x0403c0000000fc00

def z675 : W := mkw 0x9ec71e207b001604 0x567b1c7881ec0058 0x0c061c007e001c02 0x4830187001f80070

def z676 : W := mkw 0x7138ffff82dbe3d3 0xcdc4e3fffe0b6f8f 0xf3f9ffff81ffe3fd 0xf7cfe7fffe07ff8f

def z677 : W := mkw 0x1ec01e200f240201 0xc47b0078803c9008 0x6ff01c000fff0038 0x5dbfc070003ffc00

def z678 : W := mkw 0x9fcf1ee2fbc0b746 0x567f3c7b8bef02dd 0xff0e1fc3ffc0ffe6 0xfbfc387f0fff03ff

def z679 : W := mkw 0x7ff8fbff80dbe1d2 0x0dffe3effe036f87 0xfff9ffff81ffe3fd 0xf7ffe7fffe07ff8f

def z680 : W := mkw 0x210f608bf090fc4e 0x00843d822fc243f1 0x800fe003f000fc07 0x02003f800fc003f0

def z681 : W := mkw 0x1ed01f749fedb7c7 0xc47b407dd27fb6df 0xfff01ffc0ffffff8 0xffffc07ff03fffff

def z682 : W := mkw 0x0a50131000000000 0x0429404c40000000 0x037003c000000028 0x200dc00f00000000

def z683 : W := mkw 0xeb7cf3dfc0dbe1d2 0x1fadf3cf7f036f87 0xf3f9e3ff81ffe3fd 0xb7cfe78ffe07ff8f

def z684 : W := mkw 0x34806c2d863862c0 0x80d201b0b618e18b 0xfc89fc3f8e38e3d5 0xdbf227f0fe38e38f

def z685 : W := mkw 0xdfff9b3000000000 0x077ffe6cc0000000 0x5ffffffc0000003f 0xe17ffffff0000000

def z686 : W := mkw 0xf5afecaff6386ec8 0x9bd6bfb2bfd8e1bb 0xfc8ffc3ffe38ffd7 0xdbf23ff0fff8e3ff

def z687 : W := mkw 0xe4f3e11d043f4890 0x2b93cf847410fd22 0x00f1e03c003f0019 0x0403c780f000fc00

def z688 : W := mkw 0x6b3cf3dfc0dbe1d2 0x09acf3cf7f036f87 0xfffffffff1ffe3ff 0xf7ffffffffc7ff8f

def z689 : W := mkw 0x0a0016c2db402746 0x4028005b0b6d009d 0x7f001fc3ffc003e0 0xf9fc007f0fff000f

def z690 : W := mkw 0x0a0016409bc0b746 0x40280059026f02dd 0xff001fc00fc0ffe0 0xfbfc007f003f03ff

def z691 : W := mkw 0x011801d680c9a1c2 0x000460075a032687 0xf3f803ff81ffe3fc 0xb7cfe00ffe07ff8f

def z692 : W := mkw 0x1e871e207f201e0c 0xc07a1c7881fc8078 0x0c061c007e001c02 0x4830187001f80070

def z693 : W := mkw 0x0b0c12c2c9c0b146 0x402c304b0b2702c5 0xf30803c381c0e3e4 0xb3cc200f0e07038f

def z694 : W := mkw 0x3000482d20080088 0x80c00120b4802002 0x0000003c00000000 0x00000000f0000000

def z695 : W := mkw 0xcfefa0000092c000 0x033fbe8000024b00 0xefffe00001ffe03f 0x17bfff800007ff80

def z696 : W := mkw 0x0000040406280280 0x800000101018a00a 0x200000000e3803c0 0x188000000038e00f

def z697 : W := mkw 0xdffffbbb6092d800 0x3f7fffeeed824b60 0xdffffffff000fc3f 0xe37fffffffc003f0

def z698 : W := mkw 0x0a041600db003644 0x40281058036c00d9 0xfc0e1c03fe00ffc6 0xdbf038700ff803ff

def z699 : W := mkw 0xf4e3e82d243e4888 0xa3d38fa0b490f922 0x00f1e03c003f0019 0x0403c780f000fc00

def z700 : W := mkw 0x0000000080002040 0x0000000002000081 0xf00800038000e3c4 0x93c020000e00038f

def z701 : W := mkw 0x14d00d740f6d0381 0xc4534035d03db40e 0x20f0003c0fff03d8 0x1c83c000f03ffc0f

def z702 : W := mkw 0x1ed01f700b400300 0x447b407dc02d000c 0x7ff01ffc0fc003f8 0xf9ffc07ff03f000f

def z703 : W := mkw 0x1ec01e240f2c0281 0xc47b0078903cb00a 0x7c801c3c0e3803d0 0xd9f20070f038e00f

def z704 : W := mkw 0x0a5017540f6d0381 0xc429405d503db40e 0x237003c00fff03e8 0x3c8dc00f003ffc0f

def z705 : W := mkw 0x413881d280c3a152 0x0904e2074a030e85 0xf37803c381c7e3ec 0xb7cde00f0e071f8f

def z706 : W := mkw 0xcfef80000d240000 0x033fbe0000349000 0x6fffe0000fff003f 0x1dbfff80003ffc00

def z707 : W := mkw 0xd4f3cd79bbc0b746 0x5f53cf35e6ef02dd 0xa0f1e03c0fc0ffd9 0x1a83c780f03f03ff

def z708 : W := mkw 0x0b4c16c2dbc4b746 0x402d305b0b6f12dd 0xff7e1fc3ffc7ffee 0xfffdf87f0fff1fff

def z709 : W := mkw 0x10107bbb6db6d800 0x3c4041eeedb6db60 0xb0001ffffffffc00 0xfec0007ffffffff0

def z710 : W := mkw 0x1fdf5bbb60000000 0x047f7d6eed800000 0x5ffffffff000003f 0xe17fffffffc00000

def z711 : W := mkw 0x6a34f71d5b1b5694 0x49a8d3dc756c6d5a 0x0cf7fc3c7e3f1c1b 0x4c33dff0f1f8fc70

def z712 : W := mkw 0x0a10015409490180 0x0028400550252406 0x7ff003fc0fff03f8 0xbdffc00ff03ffc0f

def z713 : W := mkw 0x75abecabb6b2ee5a 0x89d6afb2aedacbb9 0x8c0ffc03fe00fc07 0x4a303ff00ff803f0

def z714 : W := mkw 0xe12fe08bb092fc5a 0x2b84bf822ec24bf1 0x800fe003f000fc07 0x02003f800fc003f0

def z715 : W := mkw 0xdfffdbbb69000000 0x1f7fff6eeda40000 0x7fffffffffc0003f 0xf9ffffffffff0000

def z716 : W := mkw 0x7fe8feab8fb6e253 0xcdffa3faae3edb89 0x8c09fc038e00e005 0x4a3027f00e380380

def z717 : W := mkw 0x55bbdbbb60000000 0x1d56ef6eed800000 0x5ffffffff000003f 0xe17fffffffc00000

def z718 : W := mkw 0x5fbfdbbb60000000 0x097eff6eed800000 0x5ffffffff000003f 0xe17fffffffc00000

def z719 : W := mkw 0xdfffdbbb69809000 0x1f7fff6eeda60240 0x5ffffffff1c0003f 0xe17fffffffc70000

def z720 : W := mkw 0x34836c2db63e6ec8 0xa0d20db0b6d8f9bb 0xfc8ffc3ffe3fffd7 0xdff23ff0fff8ffff

def z721 : W := mkw 0xdfffdbbb64240800 0x3f7fff6eed909020 0x5ffffffff000003f 0xe17fffffffc00000

def z722 : W := mkw 0x6128e08b9092f456 0x0984a3822e424bd1 0x8009e0038000fc05 0x020027800e0003f0

def z723 : W := mkw 0x3493693d24394889 0x84d24da4f490e522 0x0081e03c00380011 0x00020780f000e000

def z724 : W := mkw 0xaed741df8d6d39d2 0x2abb5d077e35b4e7 0x1c0603ff8e001fc2 0xa870180ffe38007f

def z725 : W := mkw 0xbec73a64e0dbe1d2 0x16fb1ce993836f87 0xac061c0071ffe3c2 0x56b0187001c7ff8f

def z726 : W := mkw 0x201045df924927d6 0x488041177e49249f 0x100003ff800003c0 0xa040000ffe00000f

def z727 : W := mkw 0xcb6c96c2dbc0b746 0x432db25b0b6f02dd 0xff7e1fc3ffc0ffee 0xfbfdf87f0fff03ff

def z728 : W := mkw 0x3f8f7aef6df8d98e 0xc0fe3debbdb7e366 0x0381e3fc01f80031 0x200e078ff007e000

def z729 : W := mkw 0x14d0097400490180 0x04534025d0012406 0x73f003fc01ff03f8 0xb5cfc00ff007fc0f

def z730 : W := mkw 0xcfefa0824db6d800 0x3b3fbe820936db60 0xefffe0000ffffc3f 0x1fbfff80003ffff0

def z731 : W := mkw 0x6138e19f809ae0c0 0x0984e3867e026b83 0xf3f9e3ff81ffe3fd 0xb7cfe78ffe07ff8f

def z732 : W := mkw 0x201045df924927da 0x888041177e49249f 0x100003ff800003c0 0xa040000ffe00000f

def z733 : W := mkw 0x149349bb20000000 0x08524d26ec800000 0x5c8ffffff0000017 0xe1723fffffc00000

def z734 : W := mkw 0x14d01f74066d0381 0xc453407dd019b40e 0x73f01ffc01ff03f8 0xf5cfc07ff007fc0f

def z735 : W := mkw 0x0a0416c2dbc0b746 0x4028105b0b6f02dd 0xbc061fc3ffc0ffc2 0xfaf0187f0fff03ff

def z736 : W := mkw 0xe12fe08bf092ec5a 0x1b84bf822fc24bb1 0x800fe003f000fc07 0x02003f800fc003f0

def z737 : W := mkw 0xcfefa0000992d000 0x033fbe8000264b40 0xefffe0000ffffc3f 0x1fbfff80003ffff0

def z738 : W := mkw 0x30105ffff24927c9 0xdcc0417fffc9249f 0x10001ffff00003c0 0xe040007fffc0000f

def z739 : W := mkw 0x2000244496796fc8 0x808000911259e5bf 0xa00000000fffffc0 0x1e800000003fffff

def z740 : W := mkw 0xc4e3b6c2d6766f46 0x63138edb0b59d9bd 0x10f1ffc3f03f03d9 0xe443c7ff0fc0fc0f

def z741 : W := mkw 0x6138c1df804921d2 0x0984e3077e012487 0x73f9e3ff81ff03fd 0xb5cfe78ffe07fc0f

def z742 : W := mkw 0xe12be08ba092e052 0x1b84af822e824b81 0x8009e0038000e005 0x020027800e000380

def z743 : W := mkw 0xd13fbf7402dbdb81 0xe744fefdd00b6f6e 0x900ffffc0000ffc7 0xe2403ffff00003ff

def z744 : W := mkw 0x0b0c16c2dbc3b756 0x402c305b0b6f0edd 0xff0e1fc3ffc7ffe6 0xfffc387f0fff1fff

def z745 : W := mkw 0xcb2fa0000992d800 0x232cbe8000264b60 0xefffe0000ffffc3f 0x1fbfff80003ffff0

def z746 : W := mkw 0xdfffdbbb6d241800 0x3f7fff6eedb49060 0x7fffffffffff1c3f 0xfdfffffffffffc70

def z747 : W := mkw 0xdfafdaab60000000 0x1b7ebf6aad800000 0x5f8ffffff0000037 0xe17e3fffffc00000

def z748 : W := mkw 0x6128e0cf80dae1c2 0x0184a3833e036b87 0xf3f9e3ff81ffe3fd 0xb7cfe78ffe07ff8f

def z749 : W := mkw 0xd5fbc9bb20000000 0x1f57ef26ec800000 0x5ffffffff000003f 0xe17fffffffc00000

def z750 : W := mkw 0xeb7cb796d6386ec8 0x9fadf2de5b58e1bb 0xa37003c00e38ffe8 0x3a8dc00f0038e3ff

def z751 : W := mkw 0x3483682da43868c0 0x00d20da0b690e1a3 0xfc8ffc3ffe38ffd7 0xdbf23ff0fff8e3ff

def z752 : W := mkw 0x1493493920000000 0x00524d24e4800000 0x5ffffffff000003f 0xe17fffffffc00000

def z753 : W := mkw 0x1e901f740f690380 0xc07a407dd03da40e 0x7ff01ffc0fff03f8 0xfdffc07ff03ffc0f

def z754 : W := mkw 0x4138c1df00cb8192 0x0904e3077c032e06 0x73f9e3ff81ff03fd 0xb5cfe78ffe07fc0f

def z755 : W := mkw 0x010816c2d2c0a746 0x4004205b0b4b029d 0xff0e1fc3ffc0ffe6 0xfbfc387f0fff03ff

def z756 : W := mkw 0xe12fe08bf092fc48 0x3b84bf822fc24bf1 0x800fe003f000fc07 0x02003f800fc003f0

def z757 : W := mkw 0x000004c292402742 0x000000130a49009d 0xfc0e1fc3fe00ffc6 0xfbf0387f0ff803ff

def z758 : W := mkw 0x001001540d6d0180 0x000040055035b406 0x73f003fc0fff03f8 0xbdcfc00ff03ffc0f

def z759 : W := mkw 0x10101b7400490180 0x0440406dd0012406 0x73f01ffc01ff03f8 0xf5cfc07ff007fc0f

def z760 : W := mkw 0x200024449bd8f7c6 0x40800091126f63df 0xa00000000ff8ffc0 0x1a800000003fe3ff

def z761 : W := mkw 0x55bb8df236e38f1a 0x8956ee37c8db8e3c 0x0f761fc07fc71c2a 0x6c3dd87f01ff1c70

def z762 : W := mkw 0xdb3fdbbb60000000 0x1f6cff6eed800000 0x5f0ffffff0000027 0xe17c3fffffc00000

def z763 : W := mkw 0xfb6ccc2dbb8eb6c8 0xa3edb330b6ee3adb 0x13701c3ff1c703e8 0xc44dc070ffc71c0f

def z764 : W := mkw 0x34c36c2db63c6ec8 0x80d30db0b6d8f1bb 0xfcfffc3ffe3fffdf 0xdff3fff0fff8ffff

def z765 : W := mkw 0x0a041640db403744 0x40281059036d00dd 0xff0e1fc3ffc0ffe6 0xfbfc387f0fff03ff

def z766 : W := mkw 0xcb2c96c2dbc0b746 0x5b2cb25b0b6f02dd 0xff0e1fc3ffc0ffe6 0xfbfc387f0fff03ff

def z767 : W := mkw 0xc12fc4cf6f6d0381 0xdb04bf133dbdb40e 0x200fe003ffff03c7 0x1c803f800ffffc0f

def z768 : W := mkw 0x6138e1df80dbe1d2 0x0984e3877e036f87 0xfffffffff1ffe3ff 0xf7ffffffffc7ff8f

def z769 : W := mkw 0x14901f7406690381 0xc452407dd019a40e 0x7ff01ffc0fff03f8 0xfdffc07ff03ffc0f

def z770 : W := mkw 0x613ce1df80dbf1d2 0x0984f3877e036fc7 0xf3ffe3ff81ffffff 0xb7cfff8ffe07ffff

def z771 : W := mkw 0x4b2c96c2dbc2b756 0x492cb25b0b6f0add 0xff0e1fc3ffc0ffe6 0xfbfc387f0fff03ff

def z772 : W := mkw 0xdfffdbbb6da69000 0x3f7fff6eedb69a40 0x7fffffffffff003f 0xfdfffffffffffc00

def z773 : W := mkw 0xe12ce08b8092f052 0x2b84b3822e024bc1 0x8009e0038000e005 0x020027800e000380

def z774 : W := mkw 0x1ed41f740f6d1381 0xc47b507dd03db44e 0x7ff61ffc0fff1ffa 0xfdffd87ff03ffc7f

def z775 : W := mkw 0x0a10135409490180 0x4028404d50252406 0x73f003fc01ff03f8 0xb5cfc00ff007fc0f

def z776 : W := mkw 0x14930d7436690f88 0x80524c35d0d9a43e 0x7ff61ffc7fff1ffa 0xfdffd87ff1fffc7f

def z777 : W := mkw 0x8ed701540d6d1980 0x223b5c055035b466 0x7ff603fc0fff1ffa 0xbdffd80ff03ffc7f

def z778 : W := mkw 0x2003640db2186ec8 0x00800d9036c861bb 0xfc8ffc3ffe38ffd7 0xdbf23ff0fff8e3ff

def z779 : W := mkw 0xcfefa0000d344800 0x033fbe800034d120 0xefffe0000ffffc3f 0x1fbfff80003ffff0

def z780 : W := mkw 0xefefe08b8db6f852 0x2bbfbf822e36dbe1 0x8c0fe0038e00fc07 0x0a303f800e3803f0

def z781 : W := mkw 0x30105ffff24927cf 0xc4c0417fffc9249f 0x10001ffff00003c0 0xe040007fffc0000f

def z782 : W := mkw 0x6138e1df005b4190 0x0984e3877c016d06 0x73f9e3ff81ff03fd 0xb5cfe78ffe07fc0f

def z783 : W := mkw 0x200024449ffdffcf 0xc0800091127ff7ff 0xa00000000fffffc0 0x1e800000003fffff

def z784 : W := mkw 0x9ec71e205f241e05 0xe67b1c78817c9078 0x0c061c007e001c02 0x4830187001f80070

def z785 : W := mkw 0x30105fffb24927db 0xccc0417ffec9249f 0x10001ffff00003c0 0xe040007fffc0000f

def z786 : W := mkw 0x9ed71f745f6d1f85 0xe67b5c7dd17db47e 0x7ff61ffc7fff1ffa 0xfdffd87ff1fffc7f

def z787 : W := mkw 0x612ce08bc092e052 0x0984b3822f024b81 0x800fe003f000e007 0x02003f800fc00380

def z788 : W := mkw 0xdb7cdbbb60000000 0x1f6df36eed800000 0x53f9fffff000003d 0xe14fe7ffffc00000

def z789 : W := mkw 0x1ed71f747f6d1f8d 0xc47b5c7dd1fdb47e 0x7ff61ffc7fff1ffa 0xfdffd87ff1fffc7f

def z790 : W := mkw 0x0b0c16c2dbc0b746 0x402c305b0b6f02dd 0xfffe1fc3fffffffe 0xfffff87f0fffffff

def z791 : W := mkw 0xcb6ca0000996d000 0x232db28000265b40 0xefffe0000ffffc3f 0x1fbfff80003ffff0

def z792 : W := mkw 0x4138815400490180 0x0104e20550012406 0x73f9e3fc01ff03fd 0xb5cfe78ff007fc0f

def z793 : W := mkw 0x0b0c16c2db402740 0x402c305b0b6d009d 0xff0e1fc3ffc0ffe6 0xfbfc387f0fff03ff

def z794 : W := mkw 0x8ec720000d345800 0x223b1c800034d160 0xefffe0000ffffc3f 0x1fbfff80003ffff0

def z795 : W := mkw 0x1ed00d740f6d0380 0x807b4035d03db40e 0x7ff01ffc0fff03f8 0xfdffc07ff03ffc0f

def z796 : W := mkw 0xcb7c93d249c79107 0x672df24f49271e44 0x037003c001c70028 0x240dc00f00071c00

def z797 : W := mkw 0x158b48ab20000000 0x00562d22ac800000 0x5f8ffffff0000037 0xe17e3fffffc00000

def z798 : W := mkw 0x34834c2db20826c8 0x80d20d30b6c8209b 0xfc8ffc3ffe00ffd7 0xdbf23ff0fff803ff

def z799 : W := mkw 0x0a0016409bc0b746 0x40280059026f02dd 0xff0e1fc3ffc0ffe6 0xfbfc387f0fff03ff

def z800 : W := mkw 0x30104d7db24927c8 0x80c04135f6c9249f 0x10001ffff00003c0 0xe040007fffc0000f

def z801 : W := mkw 0xd4f3e93d243f4881 0xbf53cfa4f490fd22 0x00f1e03c003f0019 0x0403c780f000fc00

def z802 : W := mkw 0xdef3dbbb60000000 0x1f7bcf6eed800000 0x5ff1fffff0000039 0xe17fc7ffffc00000

def z803 : W := mkw 0x1ec01e640f6c0380 0xc07b0079903db00e 0x7ff01ffc0fff03f8 0xfdffc07ff03ffc0f

def z804 : W := mkw 0x34806c2d963866c0 0x80d201b0b658e19b 0xfc8ffc3ffe38ffd7 0xdbf23ff0fff8e3ff

def z805 : W := mkw 0x6b2cf68bdb92f656 0x49acb3da2f6e4bd9 0x8c0ffc03fe00fc07 0x4a303ff00ff803f0

def z806 : W := mkw 0xcb6fa0000db6d800 0x232dbe800036db60 0xa37fe0000ffffc2f 0x1e8dff80003ffff0

def z807 : W := mkw 0x9ed71b7460490180 0x167b5c6dd1812406 0x7ff61ffc71ff03fa 0xf5ffd87ff1c7fc0f

def z808 : W := mkw 0xe12ce08bc092e052 0x1b84b3822f024b81 0x8009e0038000e005 0x020027800e000380

def z809 : W := mkw 0x9ec71e200f240201 0xc67b1c78803c9008 0x0c061c000e000002 0x4830187000380000

def z810 : W := mkw 0xdfefdaab60000000 0x037fbf6aad800000 0x5ffffffff000003f 0xe17fffffffc00000

def z811 : W := mkw 0x1ed31f742f6d0b89 0xc47b4c7dd0bdb42e 0x7ff01ffc0fff03f8 0xfdffc07ff03ffc0f

def z812 : W := mkw 0x9ed71f740f6d0381 0xc67b5c7dd03db40e 0x7ff61ffc0fff03fa 0xfdffd87ff03ffc0f

def z813 : W := mkw 0x0ed0015400490180 0x003b400550012406 0x7ff003fc01ff03f8 0xb5ffc00ff007fc0f

def z814 : W := mkw 0xdfefa8200db6d800 0x237fbea08036db60 0xfffffc3c0ffffc3f 0xdffffff0f03ffff0

def z815 : W := mkw 0x4b7c93d249c79117 0x4d2df24f49271e44 0x037003c001c70028 0x240dc00f00071c00

def z816 : W := mkw 0x74f3e93d243f4899 0x8dd3cfa4f490fd22 0x00f1e03c003f0019 0x0403c780f000fc00

def z817 : W := mkw 0x14d00d74066d0381 0x84534035d019b40e 0x7ff01ffc0fff03f8 0xfdffc07ff03ffc0f

def z818 : W := mkw 0x1ec31e202f240a09 0xc47b0c7880bc9028 0x0c001c000e000000 0x4830007000380000

def z819 : W := mkw 0x34836c2db63b6ed8 0x80d20db0b6d8edbb 0xfc8ffc3ffe3fffd7 0xdff23ff0fff8ffff

def z820 : W := mkw 0xe12fe08be092f852 0x3b84bf822f824be1 0x800fe003f000fc07 0x02003f800fc003f0

def z821 : W := mkw 0x6138e1df80dbf9d2 0x2984e3877e036fe7 0xf3f9e3ff81fffffd 0xb7cfe78ffe07ffff

def z822 : W := mkw 0x612ce08bc092f056 0x0984b3822f024bc1 0x8009e0038000e005 0x020027800e000380

def z823 : W := mkw 0x0a50135400490180 0x0429404d50012406 0x73f003fc01ff03f8 0xb5cfc00ff007fc0f

def z824 : W := mkw 0x6030e15d80dbe1d2 0x0980c38576036f87 0xf3f1e3fc01ffe3f9 0xb7cfc78ff007ff8f

def z825 : W := mkw 0x0b0816c29bc0a742 0x402c205b0a6f029d 0xff0e1fc3ffc0ffe6 0xfbfc387f0fff03ff

def z826 : W := mkw 0x200024449fffffc9 0xe0800091127fffff 0xa00000000fffffc0 0x1e800000003fffff

def z827 : W := mkw 0x5138c9bb20000000 0x0944e326ec800000 0x53f9fffff000003d 0xe14fe7ffffc00000

def z828 : W := mkw 0x613ce1dfc0dbf1d6 0x0984f3877f036fc7 0xf3f9e3ff81ffe3fd 0xb7cfe78ffe07ff8f

def z829 : W := mkw 0x1ed01f741f6d0781 0xc47b407dd07db41e 0x7ff61ffc7fff1ffa 0xfdffd87ff1fffc7f

def z830 : W := mkw 0x0010215400594180 0x0000408550016506 0xf3f9e3fc01ffe3fd 0xb7cfe78ff007ff8f

def z831 : W := mkw 0xb4c36c2db6386ec8 0x96d30db0b6d8e1bb 0xfc8ffc3ffe38ffd7 0xdbf23ff0fff8e3ff

def z832 : W := mkw 0x2000244492dbe7da 0x80800091124b6f9f 0xa000000001ffe3c0 0x168000000007ff8f

def z833 : W := mkw 0x612be08ba092e052 0x0984af822e824b81 0x800fe003f000e007 0x02003f800fc00380

def z834 : W := mkw 0xcfefb2000db6d800 0x233fbec80036db60 0xffffffc00ffffc3f 0xffffffff003ffff0

def z835 : W := mkw 0x15dc09b6d4adb4c7 0x84577026db52b6d3 0x80fe003ff03ffc1e 0x0603f800ffc0fff0

def z836 : W := mkw 0x0b0c16c2d2c0a742 0x002c305b0b4b029d 0xff0e1fc3ffc0ffe6 0xfbfc387f0fff03ff

def z837 : W := mkw 0xdfefa8202db6d800 0x237fbea080b6db60 0xeffffc007ffffc3f 0x5fbffff001fffff0

def z838 : W := mkw 0x6128e08b8092f852 0x2984a3822e024be1 0x8009e0038000fc05 0x020027800e0003f0

def z839 : W := mkw 0x211861df80d9e1c2 0x008461877e036787 0xf3f9e3ff81ffe3fd 0xb7cfe78ffe07ff8f

def z840 : W := mkw 0x9ec31e200f240a01 0xe67b0c78803c9028 0x0c001c000e000000 0x4830007000380000

def z841 : W := mkw 0xdfffdbbb60000000 0x1f7fff6eed800000 0x7ffffffff1ff003f 0xf5ffffffffc7fc00

def z842 : W := mkw 0xcee3a0000db6d800 0x233b8e800036db60 0xeff1e0000ffffc39 0x1fbfc780003ffff0

def z843 : W := mkw 0x9ed31f740f6d0b81 0xe67b4c7dd03db42e 0x7ff01ffc0fff03f8 0xfdffc07ff03ffc0f

def z844 : W := mkw 0x1ed31f740f6d0381 0xc47b4c7dd03db40e 0x7ffffffc0fff03ff 0xfdfffffff03ffc0f

def z845 : W := mkw 0x4138a1d680dbe1c2 0x0104e2875a036f87 0xf3f9e3ff81ffe3fd 0xb7cfe78ffe07ff8f

def z846 : W := mkw 0xf4f3e93d243f4890 0x3fd3cfa4f490fd22 0x00f1e03c003f0019 0x0403c780f000fc00

def z847 : W := mkw 0x1ed01f7402490381 0xc47b407dd009240e 0x7ff01ffc01ff03f8 0xf5ffc07ff007fc0f

def z848 : W := mkw 0x1ed01b740d6d0181 0xc47b406dd035b406 0x73f003fc01ff03f8 0xb5cfc00ff007fc0f

def z849 : W := mkw 0xdfefa8202db6d800 0x377fbea080b6db60 0xefffe0000ffffc3f 0x1fbfff80003ffff0

def z850 : W := mkw 0x0000044092402740 0x000000110249009d 0xff0e1fc3ffc0ffe6 0xfbfc387f0fff03ff

def z851 : W := mkw 0x200024449f786fc8 0xc0800091127de1bf 0xa00000000ff8ffc0 0x1a800000003fe3ff

def z852 : W := mkw 0x0b0c1682db003644 0x402c305a0b6c00d9 0xff0e1fc3fe00ffe6 0xfbfc387f0ff803ff

def z853 : W := mkw 0x0b0c16c2dbc0b746 0x402c305b0b6f02dd 0x9c0e1fc3fe00ffc6 0xea70387f0ff803ff

def z854 : W := mkw 0x14935b3920000000 0x04524d6ce4800000 0x5c8ffffff0000017 0xe1723fffffc00000

def z855 : W := mkw 0x0b0c16c2dbc6b746 0x602c305b0b6f1add 0xff0e1fc3ffc7ffe6 0xfffc387f0fff1fff

def z856 : W := mkw 0x0b0c528b40000000 0x002c314a2d000000 0x5f8ffffff0000037 0xe17e3fffffc00000

def z857 : W := mkw 0xdfefa8200db6d801 0xa77fbea08036db60 0xefffe0000ffffc3f 0x1fbfff80003ffff0

def z858 : W := mkw 0x0010135400490181 0x4400404d50012406 0x73f003fc01ff03f8 0xb5cfc00ff007fc0f

def z859 : W := mkw 0x6138e1df80dbe1d2 0x0984e3877e036f87 0x13f1e3ff81ff03f9 0xa44fc78ffe07fc0f

def z860 : W := mkw 0x2010615d00594180 0x0080418574016506 0x73f1e3fc01ff03f9 0xb5cfc78ff007fc0f

def z861 : W := mkw 0x0a00160092002640 0x0028005802480099 0xff0e1fc3fe00ffe6 0xfbfc387f0ff803ff

def z862 : W := mkw 0xcb7c93d249c69106 0x7f2df24f49271a44 0x037003c001c70028 0x240dc00f00071c00

def z863 : W := mkw 0x200024449ffff7d7 0xc0800091127fffdf 0xa00000000fffffc0 0x1e800000003fffff

def z864 : W := mkw 0x000024449fffffc7 0xe0000091127fffff 0xa00000000fffffc0 0x1e800000003fffff

def z865 : W := mkw 0x1ed01f740f6d0381 0xc47b407dd03db40e 0x13f01ffc01ff03f8 0xe44fc07ff007fc0f

def z866 : W := mkw 0x04d00154046d0180 0x001340055011b406 0x73f003fc01ff03f8 0xb5cfc00ff007fc0f

def z867 : W := mkw 0xdfffdbbb6d240000 0x1f7fff6eedb49000 0x5ffffffffe00003f 0xe97ffffffff80000

def z868 : W := mkw 0x14935bbb60000000 0x1c524d6eed800000 0x1081fffff0000011 0xe04207ffffc00000

def z869 : W := mkw 0x14900d740f6d0381 0xc0524035d03db40e 0x7ff01ffc0fff03f8 0xfdffc07ff03ffc0f

def z870 : W := mkw 0xd5ffdbbb60000000 0x1f57ff6eed800000 0x10fffffff000001f 0xe043ffffffc00000

def z871 : W := mkw 0x1ed01f740f6d0381 0xc47b407dd03db40e 0xfffe1ffc0ffffffe 0xfffff87ff03fffff

def z872 : W := mkw 0x9ec71e207f240e09 0xd67b1c7881fc9038 0x0c061c007e001c02 0x4830187001f80070

def z873 : W := mkw 0x4138a1d600dbc192 0x0904e28758036f06 0xf3f9e3fc01ffe3fd 0xb7cfe78ff007ff8f

def z874 : W := mkw 0x2000244496796fc9 0xc08000911259e5bf 0xa00000000e38ffc0 0x1a8000000038e3ff

def z875 : W := mkw 0x5ffbdbbb20000000 0x0d7fef6eec800000 0x5ffffffff000003f 0xe17fffffffc00000

def z876 : W := mkw 0x612be08b8092e852 0x0984af822e024ba1 0x800fe0038000fc07 0x02003f800e0003f0

def z877 : W := mkw 0x1ed35bbb60000000 0x1c7b4d6eed800000 0x5ffffffff000003f 0xe17fffffffc00000

def z878 : W := mkw 0x0010055402490381 0xc00040155009240e 0x73f003fc01ff03f8 0xb5cfc00ff007fc0f

def z879 : W := mkw 0x14832c2496386ec0 0x80520cb09258e1bb 0xfc8ffc3ffe38ffd7 0xdbf23ff0fff8e3ff

def z880 : W := mkw 0x2a537359b9556d49 0x44a94dcd66e555b5 0x837fe3c3f1c7fc2f 0x260dff8f0fc71ff0

def z881 : W := mkw 0x14836c29b6306e40 0x00520db0a6d8c1b9 0xfc8ffc3ffe38ffd7 0xdbf23ff0fff8e3ff

def z882 : W := mkw 0x34836c2db6386ec8 0x80d20db0b6d8e1bb 0xfffffc3fffffffff 0xdffffff0ffffffff

def z883 : W := mkw 0x0b0c1682d280b646 0x002c305a0b4a02d9 0xff0e1fc3fe00ffe6 0xfbfc387f0ff803ff

def z884 : W := mkw 0xe12fe08bf092f456 0x1b84bf822fc24bd1 0x800fe003f000fc07 0x02003f800fc003f0

def z885 : W := mkw 0xcb6ca0000db6d800 0x232db2800036db60 0xe3f9e0000ffffc3d 0x1f8fe780003ffff0

def z886 : W := mkw 0x000016c2dbc0b746 0x4000005b0b6f02dd 0xfc0e1fc3ffc0ffc6 0xfbf0387f0fff03ff

def z887 : W := mkw 0x14834c2db62826c0 0x80520d30b6d8a09b 0xfc8ffc3ffe38ffd7 0xdbf23ff0fff8e3ff

def z888 : W := mkw 0x6138e1df90dbf5d6 0x0984e3877e436fd7 0xf3f9e3ff81fffffd 0xb7cfe78ffe07ffff

def z889 : W := mkw 0x0ed017540f6d0380 0x403b405d503db40e 0x7ff01ffc0fff03f8 0xfdffc07ff03ffc0f

def z890 : W := mkw 0xdfffdbbb60000000 0x1f7fff6eed800000 0x1c0ffffff0000007 0xe0703fffffc00000

def z891 : W := mkw 0x14835aab60000000 0x00520d6aad800000 0x5c8ffffff0000017 0xe1723fffffc00000

def z892 : W := mkw 0x612fe08bf092fc5e 0x0984bf822fc24bf1 0x800fe003f000fc07 0x02003f800fc003f0

def z893 : W := mkw 0x4128a00004b2c800 0x0104a2800012cb20 0xe3f9e0000ffffc3d 0x1f8fe780003ffff0

def z894 : W := mkw 0xcee3a0000d364800 0x233b8e800034d920 0xefffe0000ffffc3f 0x1fbfff80003ffff0

def z895 : W := mkw 0xcfefa0824db6d800 0x233fbe820936db60 0xefffe003fffffc3f 0x1fbfff800ffffff0

def z896 : W := mkw 0xcfefa00004b2c800 0x033fbe800012cb20 0xefffe0000ffffc3f 0x1fbfff80003ffff0

def z897 : W := mkw 0xc5efa0000db6d800 0x2317be800036db60 0xa0ffe0000ffffc1f 0x1e83ff80003ffff0

def z898 : W := mkw 0x6138e1dfb0dbe5da 0x0984e3877ec36f97 0xf3f9e3fff1ffe3fd 0xb7cfe78fffc7ff8f

def z899 : W := mkw 0x1ed01b740d6d0180 0x047b406dd035b406 0x7ff01ffc0fff03f8 0xfdffc07ff03ffc0f

def z900 : W := mkw 0x4fafa0000db2d800 0x013ebe800036cb60 0xefffe0000ffffc3f 0x1fbfff80003ffff0

def z901 : W := mkw 0x45aba0000db6d800 0x2116ae800036db60 0xefffe0000ffffc3f 0x1fbfff80003ffff0

def z902 : W := mkw 0xdfffdbbb60050001 0x1f7fff6eed801400 0x5ffffffff007003f 0xe57fffffffc01c00

def z903 : W := mkw 0x1010097400490181 0x84404025d0012406 0x73f003fc01ff03f8 0xb5cfc00ff007fc0f

def z904 : W := mkw 0x9ec71e207f241e04 0x767b1c7881fc9078 0x0c061c007e001c02 0x4830187001f80070

def z905 : W := mkw 0x14836c2d26384a80 0x80520db0b498e12a 0xfc8ffc3ffe38ffd7 0xdbf23ff0fff8e3ff

def z906 : W := mkw 0x6030e1df805b61d2 0x0980c3877e016d87 0x73f1e3ff81ff03f9 0xb5cfc78ffe07fc0f

def z907 : W := mkw 0x1ed01f741f6d1785 0xc47b407dd07db45e 0x7ff01ffc0fff1ff8 0xfdffc07ff03ffc7f

def z908 : W := mkw 0x5ff8dbbb60000000 0x1d7fe36eed800000 0x5ff9fffff000003d 0xe17fe7ffffc00000

def z909 : W := mkw 0x010804c29bc0b746 0x400420130a6f02dd 0xff0e1fc3ffc0ffe6 0xfbfc387f0fff03ff

def z910 : W := mkw 0x0a1017540f6d0381 0xc028405d503db40e 0x7ff01ffc0fff03f8 0xfdffc07ff03ffc0f

def z911 : W := mkw 0x9ed75b3960000000 0x167b5d6ce5800000 0x5ffffffff000003f 0xe17fffffffc00000

def z912 : W := mkw 0x34836c2db6386ec8 0x80d20db0b6d8e1bb 0x9c0ffc3ffe00ffc7 0xca703ff0fff803ff

def z913 : W := mkw 0x6138e1dfe0dbe1d2 0x1984e3877f836f87 0xf3f9e3fff1ffe3fd 0xb7cfe78fffc7ff8f

def z914 : W := mkw 0x6138a15480dbe1d2 0x0184e28552036f87 0xf3f9e3fc01ffe3fd 0xb7cfe78ff007ff8f

def z915 : W := mkw 0x0fcf20000db4d800 0x003f3c800036d360 0xefffe0000ffffc3f 0x1fbfff80003ffff0

def z916 : W := mkw 0x34836c29b2106e48 0x00d20db0a6c841b9 0xfc8ffc3ffe00ffd7 0xdbf23ff0fff803ff

def z917 : W := mkw 0x1ed009740d6d0181 0x847b4025d035b406 0x7ff003fc0fff03f8 0xbdffc00ff03ffc0f

def z918 : W := mkw 0x1ed01f340f2c0280 0x847b407cd03cb00a 0x7ff01ffc0fff03f8 0xfdffc07ff03ffc0f

def z919 : W := mkw 0x0b0c16409bc0b740 0x402c3059026f02dd 0xff0e1fc3ffc0ffe6 0xfbfc387f0fff03ff

def z920 : W := mkw 0x8b4c16c2dbc0b746 0x562d305b0b6f02dd 0xff0e1fc3ffc0ffe6 0xfbfc387f0fff03ff

def z921 : W := mkw 0xdfffdbbb64200808 0x9f7fff6eed908020 0x5ffffffff000003f 0xe17fffffffc00000

def z922 : W := mkw 0x1490097404690180 0x80524025d011a406 0x73f003fc01ff03f8 0xb5cfc00ff007fc0f

def z923 : W := mkw 0xdfffdbbb69869000 0x3f7fff6eeda61a40 0xffffffffffc7fc3f 0xffffffffffff1ff0

def z924 : W := mkw 0x2000640d96386ec8 0x808001903658e1bb 0xfc8ffc3ffe38ffd7 0xdbf23ff0fff8e3ff

def z925 : W := mkw 0xc5eba0000db6d800 0x2317ae800036db60 0xe3f9e0000ffffc3d 0x1f8fe780003ffff0

def z926 : W := mkw 0x010c04c2d2c0b746 0x000430130b4b02dd 0xff0e1fc3ffc0ffe6 0xfbfc387f0fff03ff

def z927 : W := mkw 0x6128e08be092e052 0x1984a3822f824b81 0x8009e003f000e005 0x020027800fc00380

def z928 : W := mkw 0x1ed01f740b490380 0x447b407dd02d240e 0x7ff01ffc0fff03f8 0xfdffc07ff03ffc0f

def z929 : W := mkw 0x0483200004304800 0x00120c800010c120 0xefffe0000ffffc3f 0x1fbfff80003ffff0

def z930 : W := mkw 0xcb7cd39b40000000 0x1f2df34e6d000000 0x5ffffffff000003f 0xe17fffffffc00000

def z931 : W := mkw 0x1ed41f744f6d0381 0xc47b507dd13db40e 0x7ff61ffc7fff03fa 0xfdffd87ff1fffc0f

def z932 : W := mkw 0x0b0c16c2dbc5b747 0x402c305b0b6f16dd 0xff0e1fc3ffc7ffe6 0xfffc387f0fff1fff

def z933 : W := mkw 0x5030dbbb60000000 0x1d40c36eed800000 0x10f1fffff0000019 0xe043c7ffffc00000

def z934 : W := mkw 0x10135bbb60000000 0x1c404d6eed800000 0x100ffffff0000007 0xe0403fffffc00000

def z935 : W := mkw 0xcb7c93d249c59107 0x5f2df24f49271644 0x037003c001c70028 0x240dc00f00071c00

def z936 : W := mkw 0x1ed01f740f6d0381 0xc47b407dd03db40e 0x7ffe1fffffff03fe 0xfdfff87ffffffc0f

def z937 : W := mkw 0x6128e08bb092e45a 0x0984a3822ec24b91 0x8009e003f000e005 0x020027800fc00380

def z938 : W := mkw 0x4b3c93d249c09106 0x492cf24f49270244 0x037003c001c00028 0x200dc00f00070000

def z939 : W := mkw 0x0b4c16c2dbc4b747 0x442d305b0b6f12dd 0xff0e1fc3ffc0ffe6 0xfbfc387f0fff03ff

def z940 : W := mkw 0x4138c1df80c9a1c2 0x0904e3077e032687 0xf3f9e3ff81ffe3fd 0xb7cfe78ffe07ff8f

def z941 : W := mkw 0x34d3693d24384888 0x84d34da4f490e122 0x00f1e03c00380019 0x0003c780f000e000

def z942 : W := mkw 0x14834c29b6202e48 0x80520d30a6d880b9 0xfc8ffc3ffe00ffd7 0xdbf23ff0fff803ff

def z943 : W := mkw 0x1f9f5bbb60000000 0x1c7e7d6eed800000 0x5f8ffffff0000037 0xe17e3fffffc00000

def z944 : W := mkw 0x30006c2db21866c8 0x80c001b0b6c8619b 0xfc8ffc3ffe38ffd7 0xdbf23ff0fff8e3ff

def z945 : W := mkw 0x2000244492dbe7d6 0x40800091124b6f9f 0xa000000001ffe3c0 0x168000000007ff8f

def z946 : W := mkw 0x0010055402490380 0x000040155009240e 0x7ff01ffc0fff03f8 0xfdffc07ff03ffc0f

def z947 : W := mkw 0xd033dbbb60000000 0x1f40cf6eed800000 0x1001fffff0000001 0xe04007ffffc00000

def z948 : W := mkw 0x200024449ffeffce 0xe0800091127ffbff 0xa00000000fffffc0 0x1e800000003fffff

def z949 : W := mkw 0x4030a154005b4180 0x0100c28550016d06 0x73f1e3fc01ff03f9 0xb5cfc78ff007fc0f

def z950 : W := mkw 0xe13ce1df80dbf1d2 0x2b84f3877e036fc7 0xf3f9e3ff81ffe3fd 0xb7cfe78ffe07ff8f

def z951 : W := mkw 0x00001682d2002640 0x0000005a0b480099 0xfc0e1fc3fe00ffc6 0xfbf0387f0ff803ff

def z952 : W := mkw 0xb4c36c2db63c6ec8 0xa2d30db0b6d8f1bb 0xfc8ffc3ffe38ffd7 0xdbf23ff0fff8e3ff

def z953 : W := mkw 0x14d00d740f6d0381 0xc4534035d03db40e 0x73f003fc0fff03f8 0xbdcfc00ff03ffc0f

def z954 : W := mkw 0x9ed41f744f6d0381 0xd67b507dd13db40e 0x7ff01ffc0fff03f8 0xfdffc07ff03ffc0f

def z955 : W := mkw 0x5138dbbb60000000 0x1d44e36eed800000 0x1009fffff0000005 0xe04027ffffc00000

def z956 : W := mkw 0x612ce08b8092f052 0x0984b3822e024bc1 0x800fe0038000fc07 0x02003f800e0003f0

def z957 : W := mkw 0x30105ffff24927d6 0x5cc0417fffc9249f 0x10001ffff00003c0 0xe040007fffc0000f

def z958 : W := mkw 0x6138e1df805961c0 0x0984e3877e016587 0xf3f9e3ff81ffe3fd 0xb7cfe78ffe07ff8f

def z959 : W := mkw 0x00100154046d0181 0x800040055011b406 0x73f003fc01ff03f8 0xb5cfc00ff007fc0f

def z960 : W := mkw 0x30105ffff24927da 0x9cc0417fffc9249f 0x10001ffff00003c0 0xe040007fffc0000f

def z961 : W := mkw 0xe13ce1dfc0dbe1d2 0x1b84f3877f036f87 0xf3f9e3ff81ffe3fd 0xb7cfe78ffe07ff8f

def z962 : W := mkw 0x201045df924927d2 0x088041177e49249f 0x10001ffff00003c0 0xe040007fffc0000f

def z963 : W := mkw 0xcfefa0000db6d800 0x233fbe800036db60 0xa3f1e0000ffffc39 0x1e8fc780003ffff0

def z964 : W := mkw 0x4138e1df00dbc180 0x0904e3877c036f06 0xf3f9e3ff81ffe3fd 0xb7cfe78ffe07ff8f

def z965 : W := mkw 0x9ed41f740f6d1381 0xe67b507dd03db44e 0x7ff01ffc0fff03f8 0xfdffc07ff03ffc0f

def z966 : W := mkw 0x4138c19b00000000 0x0904e3066c000000 0x5ffffffff000003f 0xe17fffffffc00000

def z967 : W := mkw 0xc5eba00004b6c800 0x2317ae800012db20 0xefffe0000ffffc3f 0x1fbfff80003ffff0

def z968 : W := mkw 0xcb7c93d249c39116 0x5f2df24f49270e44 0x037003c001c70028 0x240dc00f00071c00

def z969 : W := mkw 0xd5bfdbbb60000000 0x1f56ff6eed800000 0x5c8ffffff0000017 0xe1723fffffc00000

def z970 : W := mkw 0x0b0c04c29bc0b742 0x002c30130a6f02dd 0xff0e1fc3ffc0ffe6 0xfbfc387f0fff03ff

def z971 : W := mkw 0x10105bbb60000000 0x1c40416eed800000 0x5089fffff0000015 0xe14227ffffc00000

def z972 : W := mkw 0x5b3cdbbb60000000 0x1d6cf36eed800000 0x5ffffffff000003f 0xe17fffffffc00000

def z973 : W := mkw 0x0b0c16c24bc09300 0x402c305b092f024c 0xff0e1fc3ffc0ffe6 0xfbfc387f0fff03ff

def z974 : W := mkw 0x6138e1df00dbc192 0x0984e3877c036f06 0x73f1e3fc01ff03f9 0xb5cfc78ff007fc0f

def z975 : W := mkw 0xdfffc9bb20000000 0x0b7fff26ec800000 0x5ffffffff000003f 0xe17fffffffc00000

def z976 : W := mkw 0x6138e1df80dbe1d2 0x0984e3877e036f87 0xffffe3ff8fffffff 0xbfffff8ffe3fffff

def z977 : W := mkw 0x0b0c16c2d2402746 0x402c305b0b49009d 0xff0e1fc3fe00ffe6 0xfbfc387f0ff803ff

def z978 : W := mkw 0x6128e08b9092ec5a 0x0984a3822e424bb1 0x8009e0038000fc05 0x020027800e0003f0

def z979 : W := mkw 0xdfffdbbb64240000 0x1f7fff6eed909000 0x5ffffffff03f003f 0xe57fffffffc0fc00

def z980 : W := mkw 0x0490015404690180 0x001240055011a406 0x7ff003fc0fff03f8 0xbdffc00ff03ffc0f

def z981 : W := mkw 0x0a0416c2db403746 0x4028105b0b6d00dd 0xfc0e1fc3fe00ffc6 0xfbf0387f0ff803ff

def z982 : W := mkw 0x10101f740f6d0381 0xc440407dd03db40e 0x73f01ffc0fff03f8 0xfdcfc07ff03ffc0f

def z983 : W := mkw 0xdfffdbbb60828000 0x1f7fff6eed820a00 0x5ffffffff1c7003f 0xe57fffffffc71c00

def z984 : W := mkw 0x9fcf5aab60000000 0x167f3d6aad800000 0x5f8ffffff0000037 0xe17e3fffffc00000

def z985 : W := mkw 0xdef7dbbb60000000 0x1f7bdf6eed800000 0x1cf7fffff000001b 0xe073dfffffc00000

def z986 : W := mkw 0xf4f3e93d243d4889 0x9fd3cfa4f490f522 0x00f1e03c003f0019 0x0403c780f000fc00

def z987 : W := mkw 0x9ed71f747f6d0f89 0xd67b5c7dd1fdb43e 0x7ff61ffc7fff1ffa 0xfdffd87ff1fffc7f

def z988 : W := mkw 0x30105fffd24927d7 0xccc0417fff49249f 0x10001ffff00003c0 0xe040007fffc0000f

def z989 : W := mkw 0x2000244496786fce 0xc08000911259e1bf 0xa00000000e38ffc0 0x1a8000000038e3ff

def z990 : W := mkw 0x0010055406690380 0x800040155019a40e 0x73f003fc0fff03f8 0xbdcfc00ff03ffc0f

def z991 : W := mkw 0x2000244492dbe7d2 0x00800091124b6f9f 0xa00000000fffffc0 0x1e800000003fffff

def z992 : W := mkw 0x1ed41f744f6d1385 0xc47b507dd13db44e 0x7ff01ffc0fff03f8 0xfdffc07ff03ffc0f

def z993 : W := mkw 0x0010175402490380 0x4000405d5009240e 0x73f01ffc01ff03f8 0xf5cfc07ff007fc0f

def z994 : W := mkw 0xcfefa0006db6d800 0x333fbe8001b6db60 0xefffe0007ffffc3f 0x1fbfff8001fffff0

def z995 : W := mkw 0x0000440992002640 0x0000011026480099 0xfc8ffc3ffe00ffd7 0xdbf23ff0fff803ff

def z996 : W := mkw 0xdfffdbbb6da49800 0x3f7fff6eedb69260 0xffffffffffc0fc3f 0xfbffffffffff03f0

def z997 : W := mkw 0x4138e1db80d2e142 0x0904e3876e034b85 0xf3f9e3ff81ffe3fd 0xb7cfe78ffe07ff8f

def z998 : W := mkw 0xcfef80000da49000 0x033fbe0000369240 0xefffe0000ffffc3f 0x1fbfff80003ffff0

def z999 : W := mkw 0x34836c2db21866c0 0x00d20db0b6c8619b 0xfc8ffc3ffe38ffd7 0xdbf23ff0fff8e3ff

def z1000 : W := mkw 0xdb7fdbbb60000000 0x1f6dff6eed800000 0x137ffffff000002f 0xe04dffffffc00000

def z1001 : W := mkw 0x2010615d80dbe1d2 0x0080418576036f87 0xf3f9e3ff81ffe3fd 0xb7cfe78ffe07ff8f

def z1002 : W := mkw 0xffeffaabe092e052 0x1fffbfeaaf824b81 0x8c0ffc03f000e007 0x42303ff00fc00380

def z1003 : W := mkw 0x9ec71e203f241e09 0xe67b1c7880fc9078 0x0c061c007e001c02 0x4830187001f80070

def z1004 : W := mkw 0x9ed71f743f6d1f89 0xe67b5c7dd0fdb47e 0x7ff61ffc7fff1ffa 0xfdffd87ff1fffc7f

def z1005 : W := mkw 0x5ffcdbbb40000000 0x0d7ff36eed000000 0x5ffffffff000003f 0xe17fffffffc00000

def z1006 : W := mkw 0xd5fbdbbb60000000 0x1f57ef6eed800000 0x53f9fffff000003d 0xe14fe7ffffc00000

def z1007 : W := mkw 0xf4f3e93d243f4889 0xa7d3cfa4f490fd22 0x00f1e03c003f0019 0x0403c780f000fc00

def z1008 : W := mkw 0x2000244496f8efca 0x80800091125be3bf 0xa00000000ff8ffc0 0x1a800000003fe3ff

def z1009 : W := mkw 0x613ce1dfc0dbe1d2 0x0984f3877f036f87 0xf3ffe3fff1ffe3ff 0xb7cfff8fffc7ff8f

def z1010 : W := mkw 0x0ed005540f6d0381 0xc03b4015503db40e 0x7ff003fc0fff03f8 0xbdffc00ff03ffc0f

def z1011 : W := mkw 0x34c36c2db63c6ec9 0x84d30db0b6d8f1bb 0xfc8ffc3ffe38ffd7 0xdbf23ff0fff8e3ff

def z1012 : W := mkw 0x0a1417545b491784 0x4028505d516d245e 0x7ff61ffc7fff1ffa 0xfdffd87ff1fffc7f

def z1013 : W := mkw 0x9ec71e206f241a01 0xf67b1c7881bc9068 0x0c061c007e001c02 0x4830187001f80070

def z1014 : W := mkw 0x9ed71f746f6d1b81 0xf67b5c7dd1bdb46e 0x7ff61ffc7fff1ffa 0xfdffd87ff1fffc7f

def z1015 : W := mkw 0x34836c2db63d6ec9 0x80d20db0b6d8f5bb 0xfc8ffc3ffe3fffd7 0xdff23ff0fff8ffff

def z1016 : W := mkw 0x200024449ffbffde 0xc0800091127fefff 0xa00000000fffffc0 0x1e800000003fffff

def z1017 : W := mkw 0xf4f3e93d243b4898 0x9fd3cfa4f490ed22 0x00f1e03c003f0019 0x0403c780f000fc00

def z1018 : W := mkw 0x6138e1df80dbe1d2 0x0984e3877e036f87 0xa3f1e3fc01ffe3f9 0x368fc78ff007ff8f

def z1019 : W := mkw 0xdfffdbbb69001004 0x5f7fff6eeda40040 0x5ffffffff000003f 0xe17fffffffc00000

def z1020 : W := mkw 0xdfffdbbb64200000 0x1f7fff6eed908000 0x7ffffffffe38003f 0xf9fffffffff8e000

def z1021 : W := mkw 0xdfffdbbb6da69800 0x3f7fff6eedb69a60 0x5fffffffffc71c3f 0xed7fffffffff1c70

def z1022 : W := mkw 0x200024449fffffd6 0x60800091127fffff 0xa00000000fffffc0 0x1e800000003fffff

def z1023 : W := mkw 0xcb7c93d249c79101 0x7f2df24f49271e44 0x037003c001c70028 0x240dc00f00071c00

def z1024 : W := mkw 0x1ed31f740f6d0b81 0xc47b4c7dd03db42e 0x7ff61ffc0fff1ffa 0xfdffd87ff03ffc7f

def z1025 : W := mkw 0x0010415d00490180 0x0000410574012406 0x73f9e3ff81ff03fd 0xb5cfe78ffe07fc0f

def z1026 : W := mkw 0x1e835a2920000000 0x007a0d68a4800000 0x5f8ffffff0000037 0xe17e3fffffc00000

def z1027 : W := mkw 0x4feba0000db6c800 0x013fae800036db20 0xefffe0000ffffc3f 0x1fbfff80003ffff0

def z1028 : W := mkw 0x1ed01f741f6d0f89 0xc47b407dd07db43e 0x7ff01ffc0fff1ff8 0xfdffc07ff03ffc7f

def z1029 : W := mkw 0xdfffdbbb60000000 0x1f7fff6eed800000 0x13f1fffff0000039 0xe04fc7ffffc00000

def z1030 : W := mkw 0xe12fe08b8092e052 0x0b84bf822e024b81 0x800fe0038000e007 0x02003f800e000380

def z1031 : W := mkw 0xdfffdbbb60809006 0x1f7fff6eed820240 0x5ffffffff000003f 0xe17fffffffc00000

def z1032 : W := mkw 0x9ec71e207f241e0c 0xe27b1c7881fc9078 0x0c061c007e001c02 0x4830187001f80070

def z1033 : W := mkw 0x1ed01f700f640300 0x447b407dc03d900c 0x7ff01ffc0fff03f8 0xfdffc07ff03ffc0f

def z1034 : W := mkw 0x8b4c16c2dbc4b746 0x622d305b0b6f12dd 0xff0e1fc3ffc0ffe6 0xfbfc387f0fff03ff

def z1035 : W := mkw 0x1ed01b74094d0181 0x447b406dd0253406 0x7ff01ffc01ff03f8 0xf5ffc07ff007fc0f

def z1036 : W := mkw 0x1ec31e200f240a01 0xc47b0c78803c9028 0x0c061c000e001c02 0x4830187000380070

def z1037 : W := mkw 0x4030c15d00490180 0x0900c30574012406 0x73f1e3fc01ff03f9 0xb5cfc78ff007fc0f

def z1038 : W := mkw 0x200024449fffffda 0xa0800091127fffff 0xa00000000fffffc0 0x1e800000003fffff

def z1039 : W := mkw 0x4128a0000092c000 0x0104a28000024b00 0xefffe0000ffffc3f 0x1fbfff80003ffff0

def z1040 : W := mkw 0xdfefba200db6d800 0x277fbee88036db60 0xeffffc000ffffc3f 0x5fbffff0003ffff0

def z1041 : W := mkw 0x1ed01f745f6d0785 0xc47b407dd17db41e 0x7ff01ffc7fff03f8 0xfdffc07ff1fffc0f

def z1042 : W := mkw 0x0a10135400490180 0x0028404d50012406 0x7ff01ffc01ff03f8 0xf5ffc07ff007fc0f

def z1043 : W := mkw 0xdfffdbbb60000000 0x1f7fff6eed800000 0xfffffffffe00fc3f 0xfbfffffffff803f0

def z1044 : W := mkw 0xcfefa0820db6d812 0x2b3fbe820836db60 0xefffe0000ffffc3f 0x1fbfff80003ffff0

def z1045 : W := mkw 0x1a501f740b4d0381 0xc469407dd02d340e 0x73f01ffc01ff03f8 0xf5cfc07ff007fc0f

def z1046 : W := mkw 0x1ed31f742f6d0381 0xc47b4c7dd0bdb40e 0x7ff61ffc7fff03fa 0xfdffd87ff1fffc0f

def z1047 : W := mkw 0x3493693d24394898 0x88d24da4f490e522 0x0081e03c00380011 0x00020780f000e000

def z1048 : W := mkw 0x1ed01f743f6d0789 0xc47b407dd0fdb41e 0x7ff01ffc7fff03f8 0xfdffc07ff1fffc0f

def z1049 : W := mkw 0xdfffdbbb60809000 0x1f7fff6eed820240 0xdffffffff000fc3f 0xe37fffffffc003f0

def z1050 : W := mkw 0xdfffdbbb60030010 0x1f7fff6eed800c00 0x5ffffffff007003f 0xe57fffffffc01c00

def z1051 : W := mkw 0x1ec31e202f240201 0xc47b0c7880bc9008 0x0c061c007e000002 0x4830187001f80000

def z1052 : W := mkw 0x3493693d24394888 0x80d24da4f490e522 0x00f1e03c003f0019 0x0403c780f000fc00

def z1053 : W := mkw 0x4138d39b40000000 0x0904e34e6d000000 0x53f9fffff000003d 0xe14fe7ffffc00000

def z1054 : W := mkw 0x74b3e93d24384888 0x89d2cfa4f490e122 0x00f1e03c00380019 0x0003c780f000e000

def z1055 : W := mkw 0x0a500154094d0180 0x0029400550253406 0x73f003fc01ff03f8 0xb5cfc00ff007fc0f

def z1056 : W := mkw 0xdfefbaa26db6d800 0x377fbeea89b6db60 0xffffffc3fffffc3f 0xffffffff0ffffff0

def z1057 : W := mkw 0x010c16c2d2c0b746 0x4004305b0b4b02dd 0xfc0e1fc3fe00ffc6 0xfbf0387f0ff803ff

def z1058 : W := mkw 0xcfefb2824db6d800 0x233fbeca0936db60 0xefffe3c00ffffc3f 0x3fbfff8f003ffff0

def z1059 : W := mkw 0xc12fe08bf092fc46 0x3b04bf822fc24bf1 0x800fe003f000fc07 0x02003f800fc003f0

def z1060 : W := mkw 0xf4f3e93d243e4888 0xbfd3cfa4f490f922 0x00f1e03c003f0019 0x0403c780f000fc00

def z1061 : W := mkw 0x0a5017540b4d0381 0x4429405d502d340e 0x7ff01ffc0fff03f8 0xfdffc07ff03ffc0f

def z1062 : W := mkw 0xc12fa0000db6d800 0x2304be800036db60 0xe3ffe0000ffffc3f 0x1f8fff80003ffff0

def z1063 : W := mkw 0xdfffdbbb60828012 0x1f7fff6eed820a00 0x5ffffffff000003f 0xe17fffffffc00000

def z1064 : W := mkw 0x1a501f740f6d0381 0xc469407dd03db40e 0x33701ffc0fff03e8 0xfccdc07ff03ffc0f

def z1065 : W := mkw 0xcb3fd39b60000000 0x1b2cff4e6d800000 0x5ffffffff000003f 0xe17fffffffc00000

def z1066 : W := mkw 0x9ed75bbb60000000 0x1e7b5d6eed800000 0x5c8ffffff0000017 0xe1723fffffc00000

def z1067 : W := mkw 0x9ec71e207f241e08 0xb67b1c7881fc9078 0x0c061c007e001c02 0x4830187001f80070

def z1068 : W := mkw 0xcfefb2004db6d800 0x233fbec80136db60 0xeffffc007ffffc3f 0x5fbffff001fffff0

def z1069 : W := mkw 0xdfffdb3920000000 0x077fff6ce4800000 0x5ffffffff000003f 0xe17fffffffc00000

def z1070 : W := mkw 0x4fe8a0000db6d800 0x213fa2800036db60 0xeff9e0000ffffc3d 0x1fbfe780003ffff0

def z1071 : W := mkw 0x6030e15d805b61d0 0x0980c38576016d87 0xf3f9e3ff81ffe3fd 0xb7cfe78ffe07ff8f

def z1072 : W := mkw 0xdfffdbbb60808000 0x1f7fff6eed820200 0xfffffffff1c0e03f 0xf3ffffffffc70380

def z1073 : W := mkw 0x0108048292002640 0x000420120a480099 0xff0e1fc3fe00ffe6 0xfbfc387f0ff803ff

def z1074 : W := mkw 0x1a101f740b490381 0xc468407dd02d240e 0x7ff01ffc0fff03f8 0xfdffc07ff03ffc0f

def z1075 : W := mkw 0xf4f3e93d243f4898 0xabd3cfa4f490fd22 0x00f1e03c003f0019 0x0403c780f000fc00

def z1076 : W := mkw 0x6138e1df90dbe5d2 0x0984e3877e436f97 0xf3ffe3fff1ffffff 0xb7cfff8fffc7ffff

def z1077 : W := mkw 0xdfffdbbb69040001 0x5f7fff6eeda41000 0x5ffffffff000003f 0xe17fffffffc00000

def z1078 : W := mkw 0xcfefb2004db6d800 0x373fbec80136db60 0xefffe0000ffffc3f 0x1fbfff80003ffff0

def z1079 : W := mkw 0xd13fdbbb60000000 0x1f44ff6eed800000 0x53fffffff000003f 0xe14fffffffc00000

def z1080 : W := mkw 0x2000244496796fda 0x808000911259e5bf 0xa00000000e38ffc0 0x1a8000000038e3ff

def z1081 : W := mkw 0xd4f3dbbb60000000 0x1f53cf6eed800000 0x5cfffffff000001f 0xe173ffffffc00000

def z1082 : W := mkw 0xdfffdbbb60060000 0x3f7fff6eed801800 0x5ffffffff007003f 0xe57fffffffc01c00

def z1083 : W := mkw 0xcfefa0820db6d800 0x233fbe820836db60 0xffffe3c38ffffc3f 0xbfffff8f0e3ffff0

def z1084 : W := mkw 0x1ed01f740f6d1b81 0xe47b407dd03db46e 0x7ff01ffc0fff1ff8 0xfdffc07ff03ffc7f

def z1085 : W := mkw 0xdfff9bb240000000 0x077ffe6ec9000000 0x5ffffffff000003f 0xe17fffffffc00000

def z1086 : W := mkw 0xcb7c93d249c79116 0x6b2df24f49271e44 0x037003c001c70028 0x240dc00f00071c00

def z1087 : W := mkw 0xcb2c96c2dbc2b746 0x632cb25b0b6f0add 0xff0e1fc3ffc0ffe6 0xfbfc387f0fff03ff

def z1088 : W := mkw 0x9ec71e207f241605 0xd67b1c7881fc9058 0x0c061c007e001c02 0x4830187001f80070

def z1089 : W := mkw 0xc4e3a0000db6d800 0x23138e800036db60 0xecffe0000ffffc1f 0x1fb3ff80003ffff0

def z1090 : W := mkw 0x612be08ba092e85a 0x0984af822e824ba1 0x8009e0038000e005 0x020027800e000380

def z1091 : W := mkw 0x00100154094d0181 0x4000400550253406 0x73f003fc01ff03f8 0xb5cfc00ff007fc0f

def z1092 : W := mkw 0xcfefa0824db6d806 0x233fbe820936db60 0xefffe0000ffffc3f 0x1fbfff80003ffff0

def z1093 : W := mkw 0x9ed71f747f6d1785 0xd67b5c7dd1fdb45e 0x7ff61ffc7fff1ffa 0xfdffd87ff1fffc7f

def z1094 : W := mkw 0x1ed01f740f6d0381 0xc47b407dd03db40e 0x23f003fc0fff03f8 0x3c8fc00ff03ffc0f

def z1095 : W := mkw 0x4020a0000db6d800 0x210082800036db60 0xa0f1e0000ffffc19 0x1e83c780003ffff0

def z1096 : W := mkw 0x30105ffff24927de 0xc8c0417fffc9249f 0x10001ffff00003c0 0xe040007fffc0000f

def z1097 : W := mkw 0x2483640d96386ec0 0x00920d903658e1bb 0xfc8ffc3ffe38ffd7 0xdbf23ff0fff8e3ff

def z1098 : W := mkw 0x4128a0000992d000 0x0104a28000264b40 0xe3f9e0000ffffc3d 0x1f8fe780003ffff0

def z1099 : W := mkw 0xcfefa0000db6d800 0x233fbe800036db60 0xfffffc03fffffc3f 0xdffffff00ffffff0

def z1100 : W := mkw 0x10105ffff24927c7 0xdc40417fffc9249f 0x10001ffff00003c0 0xe040007fffc0000f

def z1101 : W := mkw 0x1490097400490180 0x00524025d0012406 0x7ff01ffc01ff03f8 0xf5ffc07ff007fc0f

def z1102 : W := mkw 0xdfffdbbb64240001 0x9f7fff6eed909000 0x5ffffffff000003f 0xe17fffffffc00000

def z1103 : W := mkw 0x200024449fffefdb 0xc0800091127fffbf 0xa00000000fffffc0 0x1e800000003fffff

def z1104 : W := mkw 0x6138e1df90dbedda 0x0984e3877e436fb7 0xf3f9e3ff81fffffd 0xb7cfe78ffe07ffff

def z1105 : W := mkw 0x10100d7402490380 0x80404035d009240e 0x73f01ffc01ff03f8 0xf5cfc07ff007fc0f

def z1106 : W := mkw 0x0ed013540d6d0181 0x443b404d5035b406 0x7ff003fc0fff03f8 0xbdffc00ff03ffc0f

def z1107 : W := mkw 0x4b2c96c2dbc2b746 0x412cb25b0b6f0add 0xff7e1fc3ffc7ffee 0xfffdf87f0fff1fff

def z1108 : W := mkw 0xdfefa8202db6d808 0xa37fbea080b6db60 0xefffe0000ffffc3f 0x1fbfff80003ffff0

def z1109 : W := mkw 0x6138e15d80dbe1c0 0x0184e38576036f87 0xf3f9e3ff81ffe3fd 0xb7cfe78ffe07ff8f

def z1110 : W := mkw 0x0ec320000db6d800 0x203b0c800036db60 0xefffe0000ffffc3f 0x1fbfff80003ffff0

def z1111 : W := mkw 0xdfffdbbb60001800 0x3f7fff6eed800060 0x5ffffffff0001c3f 0xe17fffffffc00070

def z1112 : W := mkw 0x6138e1dfd0dbe5d6 0x0984e3877f436f97 0xf3f9e3fff1ffe3fd 0xb7cfe78fffc7ff8f

def z1113 : W := mkw 0xe12be08b8092e852 0x2b84af822e024ba1 0x8009e0038000e005 0x020027800e000380

def z1114 : W := mkw 0xdfffdbbb69040000 0x1f7fff6eeda41000 0x5ffffffff1c7003f 0xe57fffffffc71c00

def z1115 : W := mkw 0x00500154004d0181 0x0401400550013406 0x73f003fc01ff03f8 0xb5cfc00ff007fc0f

def z1116 : W := mkw 0xc5afa00004b2d800 0x2316be800012cb60 0xefffe0000ffffc3f 0x1fbfff80003ffff0

def z1117 : W := mkw 0x1ec71e207f241e0d 0xc47b1c7881fc9078 0x0c061c007e001c02 0x4830187001f80070

def z1118 : W := mkw 0xe12fe08bf092fc4e 0x2384bf822fc24bf1 0x800fe003f000fc07 0x02003f800fc003f0

def z1119 : W := mkw 0x001005540b490380 0x40004015502d240e 0x73f003fc0fff03f8 0xbdcfc00ff03ffc0f

def z1120 : W := mkw 0x0a5017540f6d0381 0xc429405d503db40e 0x73f003fc0fff03f8 0xbdcfc00ff03ffc0f

def z1121 : W := mkw 0x0a0016c2db402746 0x4028005b0b6d009d 0xff0e1fc3ffc0ffe6 0xfbfc387f0fff03ff

def z1122 : W := mkw 0xdfffdbbb6da49000 0x1f7fff6eedb69240 0xfffffffffffffc3f 0xfffffffffffffff0

def z1123 : W := mkw 0xcb7c93d249c79112 0x3f2df24f49271e44 0x037003c001c70028 0x240dc00f00071c00

def z1124 : W := mkw 0x6128e08bd092e456 0x0984a3822f424b91 0x8009e003f000e005 0x020027800fc00380

def z1125 : W := mkw 0xe12fe08bd092fc56 0x2b84bf822f424bf1 0x800fe003f000fc07 0x02003f800fc003f0

def z1126 : W := mkw 0xcfffd39b40000000 0x0b3fff4e6d000000 0x5ffffffff000003f 0xe17fffffffc00000

def z1127 : W := mkw 0x9ec31e202f240201 0xd67b0c7880bc9008 0x0c001c000e000000 0x4830007000380000

def z1128 : W := mkw 0x9ed31f742f6d0381 0xd67b4c7dd0bdb40e 0x7ff01ffc0fff03f8 0xfdffc07ff03ffc0f

def z1129 : W := mkw 0xdfffdbbb69001000 0x1f7fff6eeda40040 0x5ffffffffe001c3f 0xe97ffffffff80070

def z1130 : W := mkw 0x201061df805961d2 0x088041877e016587 0xf3f9e3ff81ffe3fd 0xb7cfe78ffe07ff8f

def z1131 : W := mkw 0xdfffdbbb60829000 0x3f7fff6eed820a40 0x5ffffffff000003f 0xe17fffffffc00000

def z1132 : W := mkw 0x3493693d24384888 0x9cd24da4f490e122 0x0081e03c00380011 0x00020780f000e000

def z1133 : W := mkw 0xcee7a0000db6d800 0x233b9e800036db60 0xacf7e0000ffffc1b 0x1eb3df80003ffff0

def z1134 : W := mkw 0x4b2ca0000db6d800 0x212cb2800036db60 0xefffe0000ffffc3f 0x1fbfff80003ffff0

def z1135 : W := mkw 0x0b0c1682db80b640 0x002c305a0b6e02d9 0xff0e1fc3ffc0ffe6 0xfbfc387f0fff03ff

def z1136 : W := mkw 0xdef3db3920000000 0x1f7bcf6ce4800000 0x5ffffffff000003f 0xe17fffffffc00000

def z1137 : W := mkw 0x1ed01b74046d0181 0x847b406dd011b406 0x7ff01ffc01ff03f8 0xf5ffc07ff007fc0f

def z1138 : W := mkw 0x1ed01f7406690380 0x847b407dd019a40e 0x7ff01ffc0fff03f8 0xfdffc07ff03ffc0f

def z1139 : W := mkw 0x6138e15d00dbc190 0x0984e38574036f06 0xf3f9e3fc01ffe3fd 0xb7cfe78ff007ff8f

def z1140 : W := mkw 0xcfefb2004db6d804 0x633fbec80136db60 0xefffe0000ffffc3f 0x1fbfff80003ffff0

def z1141 : W := mkw 0x0000164092402740 0x400000590249009d 0xfc0e1fc3fe00ffc6 0xfbf0387f0ff803ff

def z1142 : W := mkw 0x6128e08b9092e452 0x0984a3822e424b91 0x800fe003f000fc07 0x02003f800fc003f0

def z1143 : W := mkw 0xdfffdbbb64200800 0x1f7fff6eed908020 0x5ffffffffe001c3f 0xe97ffffffff80070

def z1144 : W := mkw 0xcfefb2000db6d801 0x673fbec80036db60 0xefffe0000ffffc3f 0x1fbfff80003ffff0

def z1145 : W := mkw 0x4feca0000db6d000 0x013fb2800036db40 0xefffe0000ffffc3f 0x1fbfff80003ffff0

def z1146 : W := mkw 0xd5bfc9bb60000000 0x1b56ff26ed800000 0x5ffffffff000003f 0xe17fffffffc00000

def z1147 : W := mkw 0x30036c2db2186ec8 0x80c00db0b6c861bb 0xfc0ffc3ffe00ffc7 0xdbf03ff0fff803ff

def z1148 : W := mkw 0x0b0c12c2c9c0b142 0x002c304b0b2702c5 0xff0e1fc3ffc0ffe6 0xfbfc387f0fff03ff

def z1149 : W := mkw 0xdfffdbbb69041000 0x3f7fff6eeda41040 0x5ffffffff000003f 0xe17fffffffc00000

def z1150 : W := mkw 0x4b2c96c2dbc0b746 0x412cb25b0b6f02dd 0xffffffc3ffc0ffff 0xfbffffff0fff03ff

def z1151 : W := mkw 0x1ed01f746f6d0381 0xd47b407dd1bdb40e 0x7ff01ffc7fff03f8 0xfdffc07ff1fffc0f

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkA : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z1,z2,z3,z4,z5,z6]),(0,[z1,z7,z3,z8,z4,z5,z6])],[(0,[z1,z9,z7,z10,z4,z5,z6])],[(0,[z1,z7,z3,z4,z11,z5,z6]),(0,[z1,z7,z3,z4,z12,z5,z6]),(0,[z1,z7,z3,z4,z5,z13,z6]),(0,[z1,z14,z3,z15,z4,z5,z6]),(0,[z1,z7,z16,z3,z4,z5,z6])],[(0,[z17,z2,z7,z3,z4,z5,z6]),(0,[z1,z18,z7,z3,z4,z5,z6]),(0,[z1,z7,z3,z4,z19,z5,z6]),(0,[z1,z7,z20,z3,z10,z5,z6]),(0,[z1,z7,z21,z3,z4,z5,z6]),(0,[z1,z7,z22,z3,z4,z5,z6]),(1,[z1,z7,z3,z23,z5,z6]),(0,[z1,z7,z24,z3,z4,z5,z6]),(0,[z1,z7,z25,z3,z4,z5,z26])],[(0,[z1,z7,z3,z4,z27,z5,z6]),(0,[z1,z7,z28,z3,z4,z5,z6]),(0,[z29,z7,z3,z4,z11,z5,z6]),(0,[z1,z14,z7,z3,z11,z5,z6]),(0,[z1,z7,z3,z30,z4,z5,z6]),(0,[z31,z1,z7,z3,z4,z5,z32]),(0,[z0,z1,z3,z4,z5,z6,z32]),(0,[z33,z1,z7,z3,z4,z5,z6]),(0,[z1,z34,z35,z3,z4,z5,z6]),(1,[z1,z3,z4,z36,z5,z6]),(0,[z1,z7,z37,z3,z4,z5,z6])],[(0,[z1,z7,z3,z4,z38,z5,z6]),(0,[z1,z3,z15,z4,z11,z5,z6]),(0,[z39,z7,z3,z40,z4,z5,z6]),(0,[z1,z3,z15,z4,z12,z5,z6]),(0,[z1,z7,z3,z41,z4,z5,z6]),(0,[z1,z7,z3,z4,z42,z5,z6]),(0,[z1,z43,z7,z3,z4,z44,z6]),(1,[z45,z1,z3,z4,z5,z6]),(0,[z1,z3,z4,z46,z47,z5,z6])],[(1,[z1,z7,z48,z3,z4,z5]),(0,[z1,z7,z3,z4,z49,z5,z6])],[(0,[z39,z1,z50,z3,z4,z5,z6]),(0,[z0,z1,z51,z3,z4,z5,z6]),(0,[z1,z43,z7,z3,z4,z52,z6])]],
   [[(0,[z1,z7,z3,z4,z12,z6,z26]),(1,[z1,z7,z3,z4,z53,z6]),(1,[z1,z7,z3,z54,z5,z6]),(0,[z55,z1,z3,z4,z56,z5,z6]),(0,[z1,z7,z4,z57,z5,z6,z58]),(0,[z1,z7,z3,z59,z4,z46,z6])],[(0,[z60,z1,z7,z3,z61,z5,z6]),(0,[z1,z7,z62,z3,z4,z5,z6]),(0,[z1,z7,z63,z4,z64,z5,z6]),(0,[z1,z7,z65,z3,z59,z4,z6])],[(0,[z1,z7,z3,z4,z66,z5,z6]),(0,[z1,z7,z3,z4,z67,z5,z6]),(0,[z68,z1,z3,z15,z4,z5,z6]),(1,[z1,z69,z7,z3,z4,z6]),(0,[z1,z70,z7,z3,z4,z5,z6]),(0,[z1,z71,z7,z3,z4,z5,z6]),(0,[z1,z7,z3,z4,z72,z5,z6])],[(0,[z1,z73,z7,z3,z4,z5,z6]),(0,[z74,z1,z7,z75,z3,z4,z5]),(0,[z1,z7,z75,z3,z4,z76,z5])],[(0,[z1,z7,z3,z4,z5,z77,z6]),(0,[z17,z31,z7,z3,z4,z5,z6]),(0,[z1,z7,z3,z78,z4,z5,z6]),(0,[z79,z1,z3,z15,z4,z5,z6])],[(0,[z7,z3,z80,z10,z4,z5,z6]),(0,[z0,z1,z7,z3,z81,z5,z6])],[(0,[z31,z1,z7,z3,z4,z5,z6]),(0,[z1,z7,z3,z82,z4,z5,z6]),(0,[z83,z7,z3,z4,z57,z5,z6])],[(0,[z84,z1,z7,z3,z4,z5,z6]),(0,[z85,z1,z7,z3,z4,z5,z6]),(0,[z1,z7,z86,z3,z4,z5,z6]),(0,[z1,z7,z3,z87,z4,z5,z6]),(0,[z1,z7,z3,z4,z88,z5,z6])]],
   [[(0,[z89,z7,z90,z3,z4,z5,z6]),(0,[z91,z1,z92,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z56,z5,z6]),(0,[z1,z7,z93,z3,z4,z5,z6]),(0,[z1,z7,z75,z3,z4,z5,z26]),(0,[z1,z7,z3,z4,z94,z95,z6])],[(0,[z1,z7,z96,z3,z4,z5,z6]),(0,[z1,z7,z3,z97,z4,z5,z6]),(0,[z0,z1,z3,z4,z98,z5,z6]),(1,[z99,z7,z3,z4,z5,z6]),(0,[z1,z100,z7,z3,z4,z5,z6])],[(0,[z101,z1,z7,z3,z4,z5,z6]),(0,[z1,z7,z3,z4,z5,z6,z102]),(1,[z1,z103,z3,z4,z5,z6])],[(0,[z1,z104,z7,z3,z4,z5,z6]),(0,[z1,z105,z7,z3,z4,z5,z6]),(1,[z1,z7,z30,z4,z5,z6]),(0,[z0,z1,z106,z3,z4,z5,z6]),(0,[z1,z3,z107,z15,z4,z5,z6]),(0,[z1,z108,z7,z3,z4,z5,z6]),(0,[z1,z7,z3,z109,z4,z64,z5]),(0,[z1,z110,z7,z3,z4,z76,z5])],[(1,[z1,z9,z10,z4,z5,z6]),(0,[z1,z7,z3,z4,z111,z5,z6]),(0,[z112,z1,z7,z3,z4,z5,z6])],[(0,[z1,z7,z3,z113,z4,z5,z6]),(0,[z114,z1,z7,z3,z4,z115,z6]),(0,[z0,z1,z3,z4,z5,z116,z6]),(0,[z1,z7,z3,z23,z5,z6,z117])],[(0,[z118,z1,z7,z3,z4,z5,z6]),(0,[z1,z119,z7,z3,z4,z5,z6]),(0,[z120,z0,z1,z3,z4,z5,z6]),(0,[z1,z7,z3,z4,z121,z5,z6]),(0,[z1,z7,z65,z3,z4,z57,z6]),(0,[z1,z7,z3,z4,z5,z6,z122]),(0,[z1,z123,z7,z3,z4,z5,z6]),(0,[z1,z7,z3,z4,z5,z124,z6])],[(0,[z0,z89,z1,z3,z4,z5,z6]),(0,[z1,z7,z3,z125,z4,z5,z6]),(0,[z1,z7,z126,z3,z4,z5,z6]),(0,[z1,z127,z7,z3,z4,z5,z6]),(0,[z1,z3,z128,z15,z4,z5,z6]),(1,[z83,z7,z3,z4,z5,z6]),(0,[z1,z7,z3,z4,z129,z5,z6])]],
   [[(0,[z130,z1,z7,z3,z4,z5,z6]),(1,[z1,z7,z28,z3,z4,z5]),(0,[z0,z1,z131,z3,z4,z5,z6]),(0,[z1,z7,z3,z132,z4,z5,z6]),(0,[z1,z7,z133,z3,z4,z5,z6]),(0,[z1,z7,z3,z4,z5,z134,z6]),(0,[z1,z110,z7,z3,z4,z5,z26]),(0,[z1,z7,z3,z4,z135,z5,z6]),(0,[z1,z7,z3,z4,z5,z6,z136])],[(0,[z7,z131,z3,z4,z5,z116,z6]),(0,[z1,z7,z3,z4,z5,z6,z137]),(0,[z1,z7,z3,z4,z138,z5,z6]),(0,[z139,z1,z7,z3,z4,z5,z6]),(0,[z1,z7,z3,z4,z5,z6,z140]),(0,[z1,z7,z3,z141,z4,z5,z6])],[(0,[z1,z142,z7,z3,z4,z5,z6]),(0,[z1,z143,z7,z3,z4,z5,z6]),(0,[z1,z7,z63,z3,z144,z5,z6]),(0,[z1,z145,z7,z3,z4,z5,z6]),(0,[z1,z7,z3,z146,z4,z5,z6])],[(0,[z60,z89,z7,z3,z4,z5,z6]),(1,[z1,z7,z147,z3,z4,z6]),(0,[z114,z1,z7,z3,z4,z12,z6]),(0,[z1,z7,z20,z3,z4,z5,z6]),(0,[z148,z1,z43,z7,z3,z4,z6]),(0,[z1,z7,z25,z3,z94,z5,z6])],[(0,[z1,z7,z3,z4,z149,z5,z6]),(0,[z1,z150,z7,z3,z4,z5,z6]),(0,[z0,z1,z3,z10,z4,z5,z6]),(0,[z151,z0,z1,z3,z4,z5,z6]),(0,[z1,z7,z3,z4,z152,z5,z6]),(0,[z1,z7,z153,z3,z4,z5,z6]),(0,[z1,z7,z3,z154,z4,z5,z6])],[(0,[z1,z7,z155,z3,z4,z5,z6]),(0,[z156,z0,z1,z3,z4,z5,z6])],[(0,[z1,z7,z3,z4,z4,z5,z6]),(0,[z1,z7,z157,z3,z4,z5,z6]),(0,[z158,z1,z7,z3,z4,z5,z6]),(0,[z1,z7,z3,z4,z159,z5,z6]),(0,[z1,z160,z7,z3,z4,z5,z6]),(0,[z0,z1,z92,z3,z4,z5,z6]),(0,[z1,z3,z15,z4,z64,z5,z6]),(0,[z1,z7,z3,z4,z5,z161,z6]),(0,[z1,z162,z7,z75,z3,z4,z5])],[(0,[z163,z1,z7,z3,z4,z5,z6]),(0,[z1,z164,z7,z3,z4,z5,z6]),(0,[z1,z7,z3,z165,z4,z5,z6]),(0,[z1,z7,z3,z166,z4,z5,z6]),(0,[z167,z1,z7,z3,z4,z5,z6]),(0,[z1,z3,z168,z15,z4,z5,z6]),(0,[z1,z3,z15,z4,z152,z5,z6]),(0,[z1,z7,z3,z4,z169,z5,z6]),(0,[z148,z1,z7,z3,z59,z4,z6]),(0,[z1,z3,z4,z5,z6,z170,z171]),(0,[z1,z7,z3,z4,z5,z172,z6])]],
   [[(0,[z173,z1,z7,z3,z4,z5,z6]),(0,[z1,z14,z7,z3,z4,z5,z6]),(0,[z1,z7,z174,z3,z4,z5,z6])],[(0,[z1,z7,z3,z4,z5,z5,z6]),(0,[z1,z3,z15,z4,z4,z5,z6]),(0,[z1,z7,z3,z4,z57,z5,z6]),(0,[z1,z7,z175,z3,z4,z5,z6]),(0,[z1,z7,z3,z4,z5,z6,z176])],[(0,[z177,z1,z7,z3,z4,z5,z6]),(0,[z1,z7,z3,z4,z5,z178,z6]),(0,[z1,z7,z3,z4,z179,z5,z6]),(0,[z1,z7,z3,z180,z4,z5,z6]),(1,[z1,z7,z63,z64,z5,z6]),(0,[z1,z7,z3,z4,z5,z6,z181]),(0,[z1,z7,z3,z182,z4,z5,z6])],[(0,[z1,z7,z183,z3,z10,z4,z5]),(0,[z184,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z44,z6]),(0,[z0,z1,z7,z63,z3,z5,z6]),(0,[z1,z185,z7,z3,z4,z5,z6]),(0,[z1,z7,z133,z3,z4,z64,z6])],[(1,[z91,z1,z92,z4,z5,z6]),(1,[z0,z1,z3,z15,z5,z6]),(0,[z1,z14,z7,z3,z94,z5,z6]),(0,[z1,z3,z15,z4,z57,z5,z6]),(0,[z1,z3,z4,z52,z5,z44,z6])],[(1,[z1,z50,z3,z4,z5,z6]),(0,[z1,z3,z15,z4,z94,z5,z6]),(0,[z1,z7,z63,z3,z64,z5,z6]),(0,[z1,z7,z3,z94,z5,z6,z186])],[(0,[z1,z7,z3,z187,z4,z5,z6]),(0,[z17,z1,z7,z4,z76,z5,z6]),(0,[z1,z7,z3,z4,z5,z188,z6]),(0,[z74,z1,z3,z15,z4,z5,z6]),(1,[z1,z7,z189,z3,z4,z5]),(0,[z1,z7,z190,z3,z4,z5,z6]),(0,[z191,z1,z7,z3,z4,z5,z6])],[(0,[z1,z7,z3,z192,z4,z5,z6]),(1,[z1,z7,z3,z4,z5,z137]),(0,[z1,z193,z7,z3,z4,z5,z6]),(0,[z1,z7,z3,z4,z5,z6,z170]),(0,[z1,z7,z3,z4,z5,z6,z26])]],
   [[(0,[z68,z1,z7,z3,z4,z5,z6]),(0,[z68,z1,z7,z106,z3,z4,z6]),(0,[z1,z7,z3,z4,z5,z32,z26]),(0,[z1,z7,z3,z4,z194,z5,z6]),(0,[z1,z34,z7,z3,z144,z5,z6])],[(0,[z1,z7,z3,z195,z4,z5,z6]),(0,[z196,z1,z7,z3,z4,z5,z6]),(0,[z1,z7,z3,z4,z5,z197,z6]),(0,[z1,z7,z3,z4,z56,z5,z26]),(0,[z1,z7,z3,z198,z4,z5,z6]),(0,[z1,z199,z7,z3,z4,z5,z6]),(1,[z1,z7,z65,z4,z57,z6])],[(0,[z89,z7,z131,z3,z4,z5,z6]),(0,[z79,z1,z7,z3,z4,z5,z6]),(0,[z79,z1,z7,z106,z3,z4,z6]),(0,[z1,z3,z15,z4,z5,z6,z26]),(0,[z1,z200,z7,z3,z4,z5,z6]),(0,[z1,z7,z3,z4,z98,z5,z26])],[(0,[z201,z1,z7,z3,z4,z5,z6]),(0,[z1,z7,z3,z202,z4,z5,z6])],[(0,[z17,z7,z3,z192,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z6,z203]),(0,[z204,z1,z7,z3,z4,z5,z6]),(0,[z1,z7,z205,z3,z4,z5,z6])],[(0,[z1,z7,z3,z4,z206,z5,z6]),(0,[z1,z63,z3,z15,z4,z5,z6]),(0,[z1,z7,z3,z4,z5,z6,z207]),(0,[z1,z7,z144,z4,z64,z5,z6]),(0,[z208,z7,z3,z4,z5,z6,z209])],[(0,[z1,z7,z3,z4,z5,z116,z26]),(0,[z1,z7,z3,z4,z5,z6,z210])],[]],
   [[(0,[z1,z7,z3,z4,z5,z211,z6]),(0,[z1,z7,z3,z4,z5,z6,z212]),(0,[z1,z7,z3,z213,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z6,z117]),(1,[z1,z110,z7,z4,z5,z209]),(0,[z1,z7,z3,z214,z4,z5,z6]),(0,[z1,z7,z3,z4,z5,z6,z171])],[(0,[z1,z7,z215,z3,z4,z5,z6]),(0,[z1,z7,z3,z216,z4,z5,z6]),(0,[z1,z7,z3,z217,z4,z5,z6])],[(0,[z0,z1,z3,z4,z5,z115,z6]),(1,[z74,z7,z3,z4,z5,z116]),(0,[z0,z1,z3,z4,z52,z5,z6]),(0,[z1,z218,z7,z3,z4,z5,z6])],[(0,[z1,z219,z7,z3,z4,z5,z6]),(0,[z1,z7,z3,z4,z5,z220,z6]),(0,[z1,z7,z3,z4,z221,z5,z6]),(0,[z222,z0,z1,z3,z4,z5,z6]),(0,[z1,z3,z15,z4,z5,z6,z171]),(0,[z1,z7,z3,z4,z5,z223,z6])],[(0,[z17,z89,z7,z3,z4,z5,z6]),(0,[z1,z7,z3,z198,z4,z64,z6]),(0,[z1,z7,z3,z4,z5,z6,z224])],[(0,[z1,z7,z3,z225,z4,z5,z6]),(0,[z1,z7,z3,z226,z4,z94,z5])],[(0,[z1,z7,z3,z4,z5,z227,z6]),(0,[z1,z7,z3,z40,z4,z5,z6]),(0,[z1,z7,z3,z4,z228,z5,z6]),(0,[z1,z7,z3,z4,z229,z5,z6]),(0,[z0,z1,z3,z4,z81,z5,z6]),(0,[z230,z1,z7,z3,z4,z5,z6]),(0,[z1,z7,z3,z4,z5,z231,z6]),(0,[z1,z7,z3,z4,z232,z5,z6]),(0,[z1,z7,z3,z4,z47,z5,z6]),(0,[z1,z7,z3,z233,z4,z5,z6])],[(0,[z1,z7,z3,z234,z4,z5,z6])]],
   [[(0,[z1,z3,z10,z15,z4,z5,z6]),(0,[z1,z7,z3,z235,z4,z5,z6]),(0,[z1,z7,z3,z4,z5,z236,z6]),(0,[z1,z237,z3,z4,z5,z44,z6]),(0,[z1,z7,z238,z3,z4,z5,z6])],[(0,[z1,z7,z3,z239,z4,z5,z6]),(0,[z240,z1,z7,z3,z4,z5,z6]),(0,[z1,z162,z3,z15,z4,z5,z6]),(0,[z1,z237,z3,z15,z4,z5,z6]),(0,[z1,z7,z3,z168,z4,z5,z6])],[(0,[z1,z7,z3,z3,z4,z5,z6]),(0,[z74,z1,z7,z3,z4,z5,z32]),(0,[z1,z7,z3,z4,z5,z6,z241]),(0,[z1,z92,z3,z15,z4,z5,z6]),(0,[z242,z1,z7,z3,z4,z5,z6]),(1,[z1,z243,z7,z3,z4,z5])],[(0,[z17,z7,z3,z40,z4,z5,z6]),(0,[z1,z7,z25,z3,z226,z5,z6]),(0,[z1,z7,z3,z4,z5,z244,z6])],[(0,[z1,z7,z245,z3,z4,z5,z6])],[(0,[z1,z7,z3,z4,z5,z6,z246]),(0,[z1,z7,z247,z3,z4,z5,z6]),(0,[z1,z7,z3,z4,z56,z5,z6]),(0,[z1,z7,z35,z3,z4,z5,z6]),(0,[z248,z1,z7,z3,z4,z5,z6]),(0,[z1,z249,z3,z4,z46,z5,z6])],[(0,[z1,z7,z3,z4,z250,z5,z6]),(0,[z1,z7,z3,z251,z4,z5,z6]),(0,[z31,z1,z7,z25,z3,z4,z5]),(0,[z0,z1,z3,z4,z5,z6,z186]),(0,[z1,z7,z3,z4,z98,z5,z6])],[(0,[z1,z252,z7,z3,z4,z5,z6]),(0,[z1,z7,z3,z253,z4,z5,z6]),(0,[z1,z7,z3,z254,z4,z5,z6]),(0,[z1,z7,z3,z255,z4,z5,z6]),(0,[z256,z1,z7,z3,z4,z5,z6])]],
   [[(0,[z89,z1,z90,z3,z4,z5,z6]),(0,[z1,z7,z3,z257,z4,z5,z6]),(0,[z1,z7,z3,z113,z4,z11,z5]),(1,[z1,z7,z133,z3,z4,z6]),(0,[z258,z1,z7,z3,z4,z5,z6])],[(0,[z259,z1,z7,z3,z4,z5,z6])],[(0,[z89,z1,z2,z3,z4,z5,z6]),(0,[z260,z1,z7,z3,z4,z5,z6]),(0,[z0,z29,z1,z3,z4,z5,z6]),(1,[z1,z261,z3,z4,z5,z6]),(0,[z262,z1,z7,z3,z4,z5,z6]),(1,[z1,z7,z3,z4,z5,z224]),(0,[z1,z103,z7,z3,z4,z5,z6]),(0,[z1,z7,z3,z4,z5,z6,z263]),(0,[z1,z3,z4,z94,z36,z5,z6])],[(0,[z1,z7,z147,z3,z4,z11,z6]),(0,[z1,z7,z3,z144,z4,z5,z6]),(0,[z264,z1,z7,z3,z4,z5,z6]),(1,[z1,z249,z3,z4,z5,z6]),(0,[z1,z7,z265,z3,z4,z5,z6])],[(0,[z266,z1,z7,z3,z4,z5,z6]),(0,[z1,z14,z7,z3,z226,z5,z6]),(0,[z55,z1,z7,z75,z3,z4,z5]),(0,[z1,z7,z3,z4,z98,z6,z26])],[],[(0,[z0,z1,z3,z4,z5,z267,z6]),(1,[z0,z1,z3,z59,z5,z6]),(0,[z0,z1,z7,z3,z94,z5,z6]),(0,[z1,z7,z3,z4,z268,z5,z6])],[(0,[z60,z1,z90,z3,z4,z5,z6]),(0,[z1,z90,z3,z15,z4,z5,z6]),(0,[z269,z1,z7,z63,z4,z5,z6]),(0,[z0,z1,z3,z270,z4,z5,z6]),(0,[z114,z0,z1,z3,z4,z5,z6]),(1,[z7,z3,z4,z271,z5,z6]),(0,[z1,z7,z25,z3,z4,z5,z186])]],
   [[(0,[z272,z1,z7,z3,z4,z5,z6]),(0,[z1,z7,z3,z4,z273,z5,z6]),(0,[z274,z1,z7,z3,z4,z5,z6]),(0,[z1,z7,z3,z226,z5,z6,z186]),(0,[z114,z1,z7,z3,z4,z98,z6])],[(0,[z1,z275,z7,z3,z4,z5,z6]),(0,[z60,z1,z2,z3,z4,z5,z6]),(0,[z1,z7,z3,z4,z276,z5,z6]),(0,[z1,z7,z3,z4,z5,z6,z277]),(0,[z1,z7,z3,z4,z278,z5,z6]),(0,[z1,z7,z279,z3,z4,z5,z6]),(0,[z74,z1,z110,z7,z3,z4,z5]),(0,[z0,z1,z3,z59,z4,z5,z6]),(0,[z1,z7,z3,z4,z5,z6,z280]),(0,[z1,z7,z3,z4,z281,z5,z6])],[(1,[z17,z7,z192,z4,z5,z6]),(0,[z68,z1,z7,z3,z59,z4,z6]),(0,[z79,z7,z3,z4,z12,z5,z6]),(0,[z1,z7,z282,z3,z4,z5,z6]),(0,[z1,z7,z3,z4,z5,z6,z283]),(0,[z1,z7,z3,z4,z5,z284,z6]),(0,[z285,z1,z7,z3,z4,z5,z6])],[(0,[z1,z7,z92,z3,z4,z5,z6]),(0,[z1,z7,z3,z286,z4,z5,z6])],[(0,[z1,z7,z287,z3,z4,z5,z6]),(0,[z79,z1,z7,z3,z59,z4,z6]),(0,[z0,z1,z3,z4,z76,z5,z6]),(0,[z1,z3,z15,z4,z5,z6,z280]),(0,[z1,z7,z3,z4,z5,z6,z288])],[(0,[z269,z1,z3,z15,z4,z5,z6]),(0,[z1,z162,z7,z3,z4,z5,z32]),(0,[z289,z1,z7,z3,z4,z5,z6])],[(0,[z31,z1,z7,z3,z4,z42,z6]),(0,[z1,z69,z7,z3,z10,z4,z6]),(0,[z1,z290,z7,z3,z4,z5,z6])],[(0,[z0,z269,z1,z3,z4,z5,z6]),(0,[z1,z7,z3,z291,z4,z5,z6]),(0,[z1,z7,z189,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z292,z6]),(0,[z293,z1,z7,z3,z4,z5,z6]),(0,[z1,z7,z106,z3,z4,z6,z171])]],
   [[(0,[z39,z1,z3,z15,z4,z5,z6]),(0,[z1,z7,z3,z294,z4,z5,z6]),(0,[z1,z7,z3,z4,z295,z5,z6]),(0,[z296,z1,z7,z3,z4,z5,z6]),(0,[z1,z7,z297,z3,z4,z5,z6]),(0,[z45,z1,z34,z3,z4,z5,z6]),(0,[z298,z1,z7,z3,z4,z5,z6]),(0,[z1,z243,z7,z3,z4,z57,z5])],[(0,[z1,z7,z28,z3,z192,z4,z5]),(0,[z1,z7,z3,z299,z4,z5,z6]),(0,[z1,z110,z3,z15,z4,z5,z6]),(0,[z1,z7,z300,z3,z4,z5,z6])],[(1,[z89,z90,z3,z4,z5,z6]),(0,[z1,z7,z3,z4,z301,z5,z6]),(0,[z1,z7,z3,z302,z4,z5,z6]),(0,[z184,z1,z3,z15,z4,z5,z6]),(0,[z1,z7,z303,z3,z4,z5,z6]),(0,[z7,z3,z4,z271,z64,z5,z6]),(0,[z1,z7,z3,z4,z5,z6,z304]),(0,[z1,z7,z3,z4,z305,z5,z6]),(0,[z1,z7,z3,z4,z5,z95,z6])],[(1,[z60,z2,z3,z4,z5,z6]),(0,[z306,z1,z7,z3,z4,z5,z6])],[(0,[z269,z7,z131,z3,z4,z5,z6]),(0,[z1,z3,z40,z15,z4,z5,z6]),(0,[z1,z307,z7,z3,z4,z5,z6])],[(0,[z1,z7,z3,z308,z4,z5,z6]),(0,[z309,z1,z3,z15,z4,z5,z6]),(0,[z1,z65,z3,z15,z4,z5,z6]),(0,[z1,z25,z3,z15,z4,z5,z6]),(0,[z1,z34,z7,z63,z4,z5,z6]),(0,[z1,z7,z75,z3,z4,z5,z209]),(0,[z114,z1,z162,z7,z3,z4,z6])],[(0,[z310,z1,z7,z3,z4,z5,z6]),(1,[z1,z3,z311,z4,z5,z6])],[(0,[z17,z0,z1,z3,z4,z5,z6]),(0,[z1,z237,z7,z3,z4,z5,z6]),(0,[z1,z7,z3,z312,z4,z5,z6]),(0,[z1,z7,z313,z3,z4,z5,z6]),(0,[z1,z162,z7,z3,z4,z5,z6])]],
   [[(0,[z314,z1,z7,z3,z4,z5,z6]),(0,[z269,z1,z7,z192,z4,z5,z6]),(0,[z315,z1,z7,z3,z4,z5,z6]),(0,[z1,z50,z7,z3,z4,z5,z6]),(0,[z1,z7,z316,z3,z4,z5,z6]),(0,[z1,z7,z3,z317,z4,z5,z6])],[],[(0,[z17,z1,z110,z7,z4,z5,z6]),(0,[z269,z1,z7,z131,z4,z5,z6]),(0,[z1,z7,z3,z4,z318,z5,z6]),(0,[z1,z7,z3,z4,z319,z5,z6]),(0,[z1,z7,z3,z4,z320,z5,z6]),(0,[z1,z7,z3,z4,z321,z5,z6]),(0,[z1,z322,z7,z3,z4,z5,z6]),(0,[z1,z7,z25,z3,z4,z5,z6])],[(0,[z1,z7,z323,z3,z4,z5,z6]),(0,[z1,z34,z3,z15,z4,z5,z6])],[(0,[z1,z7,z3,z4,z5,z6,z324]),(1,[z148,z1,z7,z4,z6,z58]),(0,[z1,z162,z110,z7,z3,z4,z5]),(0,[z1,z7,z325,z3,z4,z5,z6])],[(1,[z1,z7,z183,z3,z4,z5]),(0,[z1,z7,z3,z4,z326,z5,z6]),(0,[z1,z51,z7,z3,z4,z5,z6]),(1,[z1,z237,z3,z4,z44,z6]),(0,[z1,z110,z7,z3,z4,z5,z209]),(0,[z1,z162,z7,z3,z4,z6,z26]),(0,[z1,z327,z7,z3,z4,z5,z6])],[(0,[z1,z7,z3,z4,z5,z328,z6]),(0,[z7,z3,z4,z12,z5,z115,z6]),(0,[z1,z7,z3,z4,z329,z5,z6]),(0,[z1,z330,z7,z3,z4,z5,z6])],[(0,[z331,z1,z7,z3,z4,z5,z6]),(0,[z332,z1,z7,z3,z4,z5,z6]),(0,[z17,z29,z7,z3,z4,z5,z6]),(0,[z1,z7,z3,z4,z5,z115,z6]),(0,[z55,z1,z3,z15,z4,z5,z6]),(0,[z7,z3,z4,z57,z333,z5,z6]),(0,[z1,z7,z3,z4,z5,z6,z334]),(0,[z1,z7,z3,z4,z335,z5,z6])]],
   [[(0,[z1,z7,z336,z3,z4,z5,z6]),(0,[z1,z7,z3,z4,z337,z5,z6]),(0,[z338,z1,z7,z3,z4,z5,z6]),(0,[z1,z339,z7,z3,z4,z5,z6])],[(0,[z1,z340,z7,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z46,z5,z6]),(0,[z1,z7,z3,z341,z4,z5,z6]),(0,[z1,z7,z3,z342,z4,z5,z6]),(0,[z1,z249,z7,z3,z4,z5,z6]),(1,[z1,z7,z3,z4,z5,z343])],[(0,[z1,z7,z3,z344,z4,z5,z6]),(0,[z1,z3,z15,z4,z5,z115,z6]),(0,[z1,z7,z345,z3,z4,z5,z6]),(1,[z114,z1,z162,z7,z3,z4])],[(0,[z1,z7,z3,z4,z5,z6,z346]),(0,[z1,z14,z7,z3,z40,z5,z6]),(0,[z1,z7,z3,z4,z347,z5,z6]),(0,[z1,z110,z348,z7,z3,z4,z5]),(0,[z1,z7,z3,z4,z349,z5,z6])],[(0,[z17,z7,z3,z4,z5,z115,z6]),(0,[z269,z1,z110,z7,z4,z5,z6]),(1,[z1,z7,z20,z3,z5,z6]),(0,[z148,z1,z7,z4,z5,z6,z58])],[(0,[z350,z7,z3,z10,z4,z5,z6]),(0,[z1,z7,z3,z4,z351,z5,z6])],[(0,[z89,z1,z3,z15,z4,z5,z6]),(0,[z1,z7,z3,z4,z352,z5,z6]),(0,[z1,z7,z3,z353,z4,z5,z6]),(0,[z68,z1,z7,z3,z4,z115,z6]),(0,[z1,z9,z7,z92,z4,z5,z6]),(0,[z0,z91,z1,z3,z4,z5,z6]),(0,[z0,z1,z7,z3,z226,z5,z6]),(0,[z1,z348,z3,z4,z5,z6,z117]),(0,[z1,z3,z311,z4,z64,z5,z6])],[(0,[z1,z7,z354,z3,z4,z5,z6]),(0,[z1,z7,z3,z4,z355,z5,z6]),(0,[z39,z1,z261,z3,z4,z5,z6]),(1,[z68,z7,z3,z4,z115,z6]),(0,[z0,z68,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z15,z4,z5,z6]),(0,[z1,z7,z65,z3,z4,z6,z58]),(0,[z1,z7,z75,z3,z4,z5,z6])]],
   [[(0,[z79,z1,z7,z3,z4,z115,z6]),(0,[z1,z3,z15,z4,z351,z5,z6])],[(0,[z0,z1,z7,z3,z11,z5,z6]),(0,[z74,z31,z7,z3,z4,z5,z6]),(0,[z1,z7,z3,z4,z356,z5,z6]),(0,[z1,z7,z357,z3,z4,z5,z6]),(0,[z1,z7,z3,z4,z358,z5,z6]),(0,[z1,z7,z359,z3,z4,z5,z6])],[(0,[z1,z360,z7,z3,z4,z5,z6]),(0,[z1,z361,z7,z3,z4,z5,z6]),(0,[z1,z362,z7,z3,z10,z5,z6]),(0,[z1,z14,z7,z3,z59,z5,z6])],[(0,[z1,z7,z363,z3,z4,z5,z6]),(0,[z1,z7,z3,z4,z5,z6,z364]),(0,[z1,z7,z365,z3,z4,z5,z6]),(0,[z1,z7,z63,z3,z4,z5,z6])],[(0,[z17,z269,z7,z3,z4,z5,z6]),(0,[z1,z366,z7,z3,z4,z5,z6]),(0,[z68,z1,z7,z3,z4,z12,z6]),(1,[z0,z1,z3,z46,z5,z6]),(0,[z1,z243,z7,z3,z4,z5,z6]),(0,[z1,z7,z3,z4,z5,z6,z209]),(1,[z367,z1,z3,z4,z5,z6])],[(0,[z1,z7,z368,z3,z4,z5,z6]),(0,[z1,z7,z3,z4,z5,z6,z369]),(0,[z0,z1,z14,z3,z4,z5,z6]),(0,[z0,z1,z43,z3,z4,z5,z6]),(0,[z1,z7,z3,z4,z36,z5,z6]),(0,[z1,z7,z3,z4,z370,z5,z6])],[(0,[z1,z7,z90,z3,z4,z5,z6]),(0,[z1,z7,z3,z61,z4,z5,z6]),(0,[z1,z7,z3,z4,z5,z6,z371]),(0,[z79,z1,z7,z3,z4,z12,z6]),(0,[z372,z1,z7,z3,z4,z5,z6]),(1,[z1,z3,z15,z4,z5,z6]),(0,[z1,z373,z7,z3,z4,z5,z6])],[(0,[z374,z1,z7,z3,z4,z5,z6]),(0,[z1,z7,z3,z4,z5,z6,z375]),(0,[z376,z1,z7,z3,z4,z5,z6]),(0,[z1,z3,z15,z4,z5,z6,z209]),(0,[z148,z1,z7,z3,z4,z57,z6]),(0,[z1,z110,z7,z3,z4,z5,z6]),(0,[z1,z7,z3,z377,z4,z5,z6])]],
   [[(0,[z184,z1,z7,z3,z4,z5,z6]),(0,[z1,z7,z3,z4,z5,z117,z26])],[(0,[z91,z1,z7,z92,z4,z5,z6]),(0,[z1,z162,z7,z3,z4,z56,z5]),(0,[z1,z7,z3,z4,z378,z5,z6])],[(1,[z1,z7,z3,z27,z5,z6]),(0,[z1,z7,z379,z3,z4,z5,z6])],[(0,[z1,z7,z3,z4,z5,z267,z6]),(0,[z309,z1,z7,z3,z4,z5,z6]),(0,[z380,z1,z7,z3,z4,z5,z6]),(0,[z1,z7,z3,z4,z5,z6,z381]),(0,[z1,z382,z7,z3,z4,z5,z6])],[(0,[z269,z1,z7,z144,z4,z5,z6]),(0,[z1,z7,z3,z383,z4,z5,z6]),(0,[z1,z7,z3,z4,z5,z6,z32]),(0,[z0,z1,z3,z4,z5,z6,z58]),(0,[z1,z7,z3,z4,z5,z6,z384]),(0,[z385,z1,z7,z3,z4,z5,z6])],[(0,[z386,z1,z7,z3,z4,z5,z6]),(0,[z1,z7,z387,z3,z4,z5,z6]),(0,[z1,z43,z3,z15,z4,z5,z6]),(0,[z1,z7,z388,z3,z4,z5,z6])],[(0,[z389,z1,z7,z3,z4,z5,z6]),(0,[z1,z7,z3,z4,z390,z5,z6]),(0,[z1,z7,z391,z3,z4,z5,z6]),(0,[z1,z392,z7,z3,z4,z5,z6]),(0,[z393,z1,z7,z3,z4,z5,z6]),(0,[z1,z7,z3,z4,z5,z6,z394]),(0,[z1,z34,z7,z3,z64,z5,z6]),(1,[z1,z7,z3,z233,z4,z5])],[(0,[z1,z3,z15,z4,z5,z6,z32]),(1,[z1,z330,z3,z4,z5,z6]),(0,[z395,z1,z7,z3,z4,z5,z6])]],
   [[(0,[z1,z7,z396,z3,z4,z5,z6]),(0,[z1,z7,z3,z4,z5,z6,z397]),(0,[z1,z7,z3,z398,z4,z5,z6])],[(0,[z1,z7,z399,z3,z4,z5,z6]),(0,[z1,z7,z3,z54,z5,z6,z117]),(0,[z1,z162,z7,z3,z4,z5,z117]),(0,[z1,z34,z7,z3,z4,z5,z6]),(0,[z1,z7,z3,z4,z5,z6,z400]),(0,[z401,z1,z7,z3,z4,z5,z6])],[(0,[z1,z402,z7,z3,z4,z5,z6]),(0,[z1,z7,z3,z4,z403,z5,z6]),(0,[z1,z75,z3,z15,z4,z5,z6]),(1,[z1,z7,z3,z4,z95,z6])],[(0,[z1,z7,z48,z3,z4,z5,z6]),(1,[z55,z1,z3,z4,z56,z5]),(0,[z1,z7,z404,z3,z4,z5,z6])],[(0,[z405,z1,z7,z3,z4,z5,z6]),(0,[z31,z1,z7,z3,z226,z4,z5]),(0,[z0,z148,z1,z3,z4,z5,z6]),(0,[z1,z7,z3,z4,z5,z292,z6]),(0,[z1,z34,z14,z7,z3,z5,z6]),(0,[z1,z406,z3,z15,z4,z5,z6])],[(0,[z1,z7,z407,z3,z4,z5,z6]),(0,[z55,z1,z7,z3,z4,z5,z6]),(0,[z148,z1,z7,z3,z4,z6,z58]),(0,[z1,z7,z3,z4,z408,z5,z6]),(0,[z1,z162,z7,z3,z4,z98,z5])],[(0,[z1,z7,z3,z4,z5,z409,z6]),(0,[z1,z7,z3,z4,z5,z6,z6]),(0,[z1,z410,z7,z3,z4,z5,z6])],[(0,[z411,z1,z7,z3,z4,z5,z6])]],
   [[(0,[z17,z1,z7,z63,z4,z5,z6]),(0,[z1,z7,z3,z4,z412,z5,z6]),(0,[z114,z1,z7,z3,z4,z5,z26])],[(0,[z1,z7,z3,z4,z413,z5,z6]),(0,[z414,z1,z7,z3,z4,z5,z6]),(0,[z1,z7,z189,z3,z10,z4,z5]),(0,[z1,z7,z3,z4,z5,z415,z6]),(0,[z1,z7,z3,z4,z5,z416,z6]),(0,[z1,z417,z7,z3,z4,z5,z6])],[(0,[z1,z7,z3,z4,z5,z6,z418]),(0,[z1,z7,z3,z4,z5,z6,z419]),(0,[z1,z237,z43,z3,z4,z5,z6]),(0,[z1,z348,z7,z75,z3,z4,z5]),(0,[z55,z1,z110,z7,z3,z4,z5]),(0,[z1,z34,z7,z144,z4,z5,z6])],[(0,[z1,z420,z7,z3,z4,z5,z6]),(0,[z421,z1,z7,z3,z4,z5,z6]),(0,[z1,z7,z3,z4,z422,z5,z6]),(0,[z31,z1,z7,z3,z4,z5,z116]),(0,[z1,z106,z3,z15,z4,z5,z6]),(0,[z1,z3,z15,z4,z56,z5,z6]),(0,[z1,z43,z3,z4,z52,z5,z6]),(0,[z1,z7,z106,z3,z4,z5,z6]),(0,[z1,z7,z3,z4,z5,z6,z423])],[(0,[z1,z7,z3,z4,z5,z6,z424]),(0,[z1,z7,z3,z4,z425,z5,z6]),(1,[z0,z1,z3,z81,z5,z6]),(0,[z1,z3,z15,z4,z98,z5,z6])],[(0,[z0,z1,z7,z3,z40,z5,z6]),(0,[z1,z7,z3,z4,z5,z116,z6]),(0,[z0,z1,z7,z3,z4,z5,z6]),(0,[z1,z7,z3,z59,z4,z6,z171])],[(0,[z17,z1,z3,z15,z4,z5,z6]),(0,[z426,z1,z7,z3,z4,z5,z6]),(0,[z427,z1,z7,z3,z4,z5,z6]),(0,[z428,z1,z7,z3,z4,z5,z6])],[(0,[z429,z1,z7,z3,z4,z5,z6]),(0,[z74,z1,z7,z3,z4,z5,z6]),(0,[z1,z7,z3,z430,z4,z5,z6]),(0,[z1,z431,z7,z3,z4,z5,z6]),(0,[z432,z1,z7,z3,z4,z5,z6]),(0,[z1,z7,z3,z4,z5,z433,z6])]],
   [[(0,[z1,z7,z131,z3,z4,z5,z6]),(0,[z434,z1,z7,z3,z4,z5,z6]),(0,[z1,z7,z435,z3,z4,z5,z6]),(0,[z1,z3,z15,z4,z5,z116,z6]),(1,[z1,z7,z316,z3,z4,z5]),(0,[z1,z7,z3,z59,z5,z6,z171])],[(0,[z1,z436,z7,z3,z4,z5,z6]),(1,[z79,z7,z3,z4,z12,z6]),(0,[z1,z9,z3,z10,z4,z5,z6]),(0,[z1,z7,z3,z4,z5,z437,z6]),(0,[z1,z7,z106,z3,z4,z6,z26])],[(0,[z17,z7,z3,z4,z5,z116,z6]),(0,[z29,z7,z131,z3,z4,z5,z6]),(0,[z1,z7,z147,z3,z4,z5,z6]),(0,[z68,z1,z7,z3,z4,z5,z438]),(0,[z31,z1,z7,z3,z4,z53,z6]),(0,[z439,z1,z7,z3,z4,z5,z6]),(0,[z1,z7,z106,z3,z59,z5,z6])],[(0,[z0,z1,z3,z226,z4,z5,z6]),(0,[z1,z14,z7,z3,z15,z5,z6])],[(1,[z1,z7,z3,z4,z5,z6]),(0,[z1,z7,z3,z4,z440,z5,z6]),(0,[z1,z7,z3,z4,z5,z6,z441]),(0,[z1,z7,z3,z10,z4,z5,z6]),(0,[z442,z1,z7,z3,z4,z5,z6]),(0,[z1,z7,z3,z4,z5,z6,z443]),(0,[z1,z7,z3,z4,z444,z5,z6])],[(0,[z1,z7,z3,z445,z4,z5,z6]),(0,[z1,z7,z3,z4,z5,z446,z6])],[(0,[z1,z7,z3,z4,z5,z6,z447]),(0,[z1,z69,z7,z3,z4,z5,z6])],[(0,[z2,z7,z90,z3,z4,z5,z6]),(1,[z7,z3,z80,z4,z5,z6]),(0,[z1,z7,z448,z3,z4,z5,z6]),(0,[z1,z7,z106,z3,z4,z46,z6])]],
   [[(0,[z449,z1,z7,z3,z4,z5,z6]),(0,[z1,z7,z3,z4,z5,z6,z450]),(0,[z1,z7,z451,z3,z4,z5,z6]),(0,[z1,z7,z3,z4,z452,z5,z6]),(0,[z1,z7,z3,z4,z5,z453,z6])],[(0,[z17,z1,z7,z192,z4,z5,z6]),(0,[z1,z454,z7,z3,z4,z5,z6]),(0,[z1,z9,z3,z15,z4,z5,z6])],[(0,[z0,z1,z3,z4,z11,z5,z6]),(0,[z1,z7,z3,z4,z455,z5,z6]),(0,[z0,z1,z3,z4,z12,z5,z6]),(0,[z31,z1,z7,z75,z3,z4,z5]),(0,[z148,z1,z237,z7,z3,z4,z6])],[(0,[z17,z1,z7,z131,z4,z5,z6]),(0,[z1,z7,z3,z4,z5,z456,z6]),(0,[z1,z3,z15,z4,z5,z6,z450]),(0,[z1,z7,z3,z4,z5,z44,z6]),(1,[z7,z3,z4,z333,z5,z6]),(0,[z1,z7,z3,z4,z5,z457,z6]),(0,[z458,z1,z7,z3,z4,z5,z6]),(0,[z459,z1,z7,z3,z4,z5,z6])],[(0,[z1,z7,z3,z15,z4,z5,z6]),(0,[z7,z3,z4,z5,z6,z122,z209]),(0,[z1,z7,z25,z3,z4,z94,z5])],[(0,[z39,z1,z7,z3,z11,z5,z6]),(0,[z1,z22,z3,z15,z4,z5,z6]),(0,[z1,z7,z3,z4,z23,z5,z6]),(0,[z1,z7,z3,z4,z460,z5,z6])],[(0,[z1,z7,z3,z4,z5,z6,z461]),(0,[z1,z3,z15,z4,z5,z44,z6]),(0,[z1,z7,z3,z109,z4,z5,z6]),(0,[z1,z7,z3,z4,z5,z6,z343])],[(0,[z1,z462,z7,z3,z4,z5,z6]),(0,[z463,z1,z7,z3,z4,z5,z6]),(0,[z1,z7,z3,z4,z5,z6,z464]),(0,[z1,z7,z3,z4,z5,z6,z465]),(0,[z466,z1,z7,z3,z4,z5,z6]),(0,[z55,z1,z7,z3,z4,z56,z5])]],
   [[(0,[z1,z7,z3,z4,z5,z467,z6]),(1,[z1,z468,z7,z4,z5,z6]),(0,[z1,z7,z3,z4,z5,z469,z6]),(0,[z1,z7,z470,z3,z4,z5,z6]),(0,[z1,z7,z3,z4,z471,z5,z6]),(0,[z1,z7,z3,z4,z472,z5,z6])],[(1,[z473,z1,z3,z4,z5,z6]),(1,[z1,z7,z21,z3,z4,z6]),(0,[z1,z330,z3,z4,z5,z6,z171])],[(0,[z79,z0,z1,z3,z4,z5,z6]),(1,[z0,z1,z63,z3,z5,z6]),(0,[z1,z474,z7,z3,z4,z5,z6]),(0,[z1,z7,z3,z4,z475,z5,z6])],[(0,[z1,z7,z476,z3,z4,z5,z6]),(0,[z477,z1,z7,z3,z4,z5,z6]),(0,[z1,z478,z7,z3,z4,z5,z6]),(0,[z1,z3,z15,z4,z471,z5,z6])],[(0,[z1,z7,z3,z4,z479,z5,z6]),(0,[z1,z7,z3,z480,z4,z5,z6]),(0,[z91,z1,z3,z15,z4,z5,z6]),(0,[z1,z7,z3,z4,z5,z6,z203]),(1,[z1,z14,z3,z15,z5,z6]),(0,[z481,z1,z7,z3,z4,z5,z6]),(0,[z1,z7,z482,z3,z4,z5,z6])],[(0,[z1,z7,z3,z4,z483,z5,z6]),(0,[z1,z7,z3,z4,z5,z53,z6]),(0,[z1,z7,z4,z484,z5,z6,z32]),(0,[z1,z348,z3,z15,z4,z5,z6]),(0,[z1,z7,z3,z4,z271,z5,z6]),(1,[z1,z7,z3,z226,z5,z186])],[(0,[z485,z1,z7,z3,z4,z5,z6]),(0,[z1,z7,z3,z4,z486,z5,z6]),(0,[z487,z1,z7,z3,z4,z5,z6]),(0,[z1,z7,z3,z488,z4,z5,z6]),(0,[z1,z7,z3,z4,z5,z489,z6])],[(0,[z1,z7,z3,z490,z4,z5,z6]),(0,[z55,z1,z7,z3,z4,z5,z117]),(0,[z1,z110,z7,z25,z3,z4,z5])]],
   [[(0,[z17,z79,z7,z3,z4,z5,z6]),(0,[z31,z7,z3,z4,z5,z6,z32]),(0,[z1,z7,z3,z4,z5,z6,z117]),(0,[z1,z7,z3,z4,z5,z491,z6]),(0,[z1,z7,z3,z492,z4,z5,z6])],[(0,[z493,z1,z7,z3,z4,z5,z6]),(0,[z1,z7,z3,z4,z5,z6,z494]),(0,[z1,z7,z3,z4,z5,z6,z58]),(0,[z1,z7,z495,z3,z4,z5,z6]),(0,[z1,z110,z7,z4,z5,z6,z209]),(0,[z1,z7,z3,z46,z5,z6,z171])],[(0,[z496,z1,z7,z3,z4,z5,z6]),(0,[z1,z7,z3,z4,z5,z6,z497]),(0,[z1,z7,z3,z4,z52,z5,z6]),(0,[z1,z237,z7,z65,z3,z4,z6]),(1,[z1,z7,z3,z59,z6,z171])],[(0,[z498,z1,z7,z3,z4,z5,z6]),(0,[z1,z3,z15,z4,z5,z6,z117]),(0,[z208,z1,z7,z3,z4,z5,z6]),(0,[z1,z7,z3,z499,z4,z5,z6])],[(0,[z1,z7,z3,z4,z500,z5,z6]),(1,[z1,z7,z3,z501,z5,z6]),(0,[z1,z7,z3,z4,z5,z6,z502]),(0,[z1,z7,z3,z4,z503,z5,z6]),(0,[z1,z7,z3,z226,z4,z5,z26]),(0,[z1,z504,z7,z3,z4,z5,z6])],[(0,[z1,z7,z3,z4,z5,z505,z6]),(0,[z1,z468,z7,z4,z5,z6,z32]),(0,[z0,z1,z506,z3,z4,z5,z6]),(0,[z1,z3,z15,z4,z52,z5,z6]),(1,[z1,z43,z3,z4,z52,z6]),(0,[z1,z7,z507,z3,z4,z5,z6]),(0,[z1,z7,z508,z3,z4,z5,z6])],[(0,[z1,z7,z509,z3,z4,z5,z6]),(0,[z120,z1,z7,z3,z4,z5,z6]),(0,[z1,z7,z3,z4,z81,z5,z6]),(0,[z1,z7,z75,z4,z76,z5,z6]),(0,[z1,z7,z3,z4,z46,z5,z343]),(1,[z1,z7,z3,z4,z98,z26])],[(0,[z510,z1,z7,z3,z4,z5,z6]),(1,[z31,z7,z3,z4,z5,z32]),(0,[z1,z7,z3,z4,z5,z511,z6]),(0,[z1,z512,z7,z3,z4,z5,z6]),(0,[z1,z513,z7,z3,z4,z5,z6])]],
   [[(0,[z1,z7,z3,z4,z514,z5,z6]),(0,[z1,z7,z3,z515,z4,z5,z6]),(0,[z1,z7,z3,z4,z516,z5,z6]),(0,[z1,z14,z7,z3,z81,z5,z6]),(0,[z1,z237,z7,z3,z4,z5,z197]),(0,[z517,z1,z7,z3,z4,z5,z6]),(0,[z1,z7,z3,z4,z518,z5,z6])],[(0,[z519,z1,z7,z3,z4,z5,z6]),(0,[z2,z7,z131,z3,z4,z5,z6]),(0,[z1,z7,z3,z4,z5,z6,z520]),(0,[z1,z7,z3,z4,z115,z6,z26]),(0,[z521,z1,z7,z3,z4,z5,z6]),(0,[z1,z3,z15,z4,z81,z5,z6]),(0,[z1,z522,z7,z3,z4,z5,z6])],[(0,[z1,z7,z3,z4,z484,z5,z6])],[(0,[z1,z7,z261,z3,z4,z5,z6]),(0,[z523,z1,z7,z3,z4,z5,z6]),(0,[z524,z1,z7,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z64,z5,z6])],[(0,[z1,z7,z3,z4,z525,z5,z6]),(0,[z1,z7,z3,z4,z5,z6,z526]),(0,[z151,z1,z7,z3,z4,z5,z6]),(0,[z1,z7,z3,z527,z4,z5,z6]),(1,[z1,z7,z25,z3,z94,z5])],[(0,[z17,z1,z7,z144,z4,z5,z6]),(0,[z156,z1,z7,z3,z4,z5,z6]),(0,[z0,z1,z7,z3,z15,z5,z6]),(0,[z1,z7,z3,z4,z5,z6,z528]),(0,[z1,z7,z3,z4,z5,z529,z6])],[(0,[z269,z1,z7,z3,z4,z5,z6]),(0,[z1,z468,z7,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z4,z5,z6]),(0,[z148,z1,z7,z65,z4,z5,z6]),(0,[z1,z7,z3,z4,z5,z6,z186])],[(0,[z530,z1,z7,z3,z4,z5,z6]),(0,[z1,z9,z7,z3,z4,z5,z6]),(0,[z1,z7,z3,z4,z531,z5,z6]),(0,[z1,z7,z3,z4,z532,z5,z6])]],
   [[(0,[z533,z1,z7,z3,z4,z5,z6]),(0,[z60,z1,z3,z15,z4,z5,z6]),(0,[z1,z534,z7,z3,z4,z5,z6]),(0,[z1,z7,z3,z535,z4,z5,z6])],[(0,[z1,z7,z3,z4,z5,z6,z536]),(0,[z39,z1,z7,z3,z4,z5,z6]),(0,[z39,z1,z7,z3,z40,z5,z6]),(0,[z0,z1,z3,z4,z57,z5,z6]),(0,[z1,z3,z15,z4,z5,z6,z186]),(0,[z1,z7,z537,z3,z4,z5,z6]),(0,[z1,z7,z3,z4,z538,z5,z6])],[(0,[z74,z1,z7,z3,z226,z4,z5]),(0,[z0,z1,z3,z4,z94,z5,z6]),(0,[z1,z7,z3,z4,z5,z6,z539])],[(0,[z1,z540,z7,z3,z4,z5,z6]),(0,[z0,z173,z1,z3,z4,z5,z6]),(0,[z1,z7,z541,z3,z4,z5,z6]),(0,[z1,z3,z535,z15,z4,z5,z6]),(0,[z367,z1,z7,z3,z4,z5,z6])],[(0,[z60,z1,z7,z3,z27,z5,z6]),(0,[z31,z7,z131,z3,z4,z5,z6]),(0,[z1,z7,z3,z4,z542,z5,z6]),(0,[z1,z7,z3,z4,z5,z6,z543]),(0,[z1,z7,z3,z544,z4,z5,z6])],[(0,[z1,z7,z3,z4,z5,z6,z545]),(0,[z1,z7,z546,z3,z4,z5,z6]),(1,[z1,z522,z3,z4,z5,z6]),(0,[z1,z7,z3,z547,z4,z5,z6])],[(0,[z1,z7,z3,z4,z5,z6,z548]),(0,[z1,z549,z7,z3,z4,z5,z6]),(0,[z550,z1,z7,z3,z4,z5,z6]),(0,[z551,z1,z7,z3,z4,z5,z6]),(0,[z1,z7,z3,z552,z4,z94,z6])],[(0,[z0,z1,z3,z192,z4,z5,z6]),(0,[z1,z7,z3,z4,z5,z553,z6]),(0,[z554,z1,z7,z3,z4,z5,z6]),(0,[z74,z1,z7,z25,z3,z4,z5]),(0,[z1,z7,z3,z270,z4,z5,z6]),(0,[z555,z1,z7,z3,z4,z5,z6]),(0,[z1,z7,z3,z4,z5,z6,z556])]],
   [[(0,[z1,z7,z3,z557,z4,z5,z6]),(0,[z274,z0,z1,z3,z4,z5,z6]),(0,[z1,z558,z7,z3,z4,z5,z6])],[(0,[z74,z1,z7,z3,z4,z5,z116]),(0,[z114,z1,z3,z15,z4,z5,z6]),(0,[z1,z7,z3,z59,z4,z5,z6])],[(0,[z1,z3,z192,z15,z4,z5,z6]),(0,[z91,z1,z7,z3,z4,z5,z6]),(0,[z0,z1,z65,z3,z4,z5,z6]),(1,[z1,z7,z3,z109,z4,z5]),(0,[z1,z7,z3,z559,z4,z5,z6])],[(0,[z560,z1,z7,z3,z4,z5,z6]),(0,[z7,z131,z3,z192,z4,z5,z6]),(0,[z1,z7,z561,z3,z4,z5,z6]),(0,[z350,z1,z7,z3,z4,z5,z6]),(0,[z1,z348,z7,z3,z4,z5,z6])],[(0,[z1,z7,z3,z4,z5,z562,z6]),(0,[z1,z7,z563,z3,z4,z5,z6]),(1,[z1,z7,z3,z4,z5,z564]),(0,[z1,z7,z3,z4,z76,z5,z6])],[(0,[z1,z7,z3,z4,z565,z5,z6]),(1,[z269,z7,z131,z4,z5,z6]),(1,[z1,z7,z336,z4,z5,z6]),(1,[z0,z1,z3,z94,z5,z6]),(0,[z566,z1,z7,z3,z4,z5,z6])],[(0,[z1,z7,z567,z3,z4,z5,z6]),(0,[z1,z7,z3,z4,z5,z438,z6]),(0,[z1,z7,z3,z4,z568,z5,z6]),(0,[z1,z14,z7,z63,z3,z5,z6]),(1,[z1,z3,z4,z5,z6,z170])],[(0,[z569,z1,z7,z3,z4,z5,z6]),(0,[z570,z1,z7,z3,z4,z5,z6]),(0,[z293,z0,z1,z3,z4,z5,z6]),(0,[z1,z3,z15,z4,z76,z5,z6]),(0,[z1,z7,z3,z4,z5,z6,z571]),(0,[z1,z7,z3,z311,z4,z5,z6]),(0,[z1,z7,z3,z59,z4,z6,z26]),(0,[z1,z7,z572,z3,z4,z5,z6])]],
   [[(0,[z1,z7,z3,z4,z573,z5,z6]),(0,[z0,z1,z3,z4,z5,z6,z171]),(1,[z7,z3,z4,z5,z6,z122]),(1,[z1,z7,z106,z3,z46,z6])],[(1,[z350,z7,z3,z4,z5,z6]),(0,[z1,z7,z3,z4,z574,z5,z6]),(0,[z177,z1,z3,z15,z4,z5,z6]),(0,[z1,z7,z3,z4,z575,z5,z6])],[(0,[z576,z1,z7,z3,z4,z5,z6]),(0,[z29,z39,z7,z3,z4,z5,z6]),(0,[z1,z7,z30,z4,z11,z5,z6]),(0,[z1,z7,z3,z4,z5,z6,z577]),(0,[z1,z7,z3,z4,z5,z578,z6])],[(0,[z222,z1,z7,z3,z4,z5,z6]),(0,[z579,z1,z7,z3,z4,z5,z6]),(0,[z68,z1,z7,z3,z4,z5,z137]),(0,[z1,z580,z7,z3,z4,z5,z6]),(0,[z1,z7,z581,z3,z4,z5,z6]),(0,[z1,z7,z21,z3,z10,z4,z6]),(0,[z1,z3,z144,z15,z4,z5,z6]),(0,[z1,z7,z3,z501,z4,z5,z6]),(0,[z1,z7,z3,z4,z5,z582,z6]),(0,[z1,z7,z583,z3,z4,z5,z6])],[(0,[z1,z584,z7,z3,z4,z5,z6])],[(0,[z1,z362,z7,z3,z4,z5,z6]),(0,[z1,z162,z7,z3,z226,z4,z5])],[(0,[z1,z585,z7,z3,z4,z5,z6]),(0,[z29,z1,z3,z15,z4,z5,z6]),(0,[z0,z1,z3,z40,z4,z5,z6]),(0,[z1,z7,z3,z4,z586,z5,z6]),(0,[z1,z7,z3,z4,z587,z5,z6]),(0,[z1,z7,z3,z107,z4,z5,z6])],[(0,[z89,z1,z7,z3,z4,z5,z6]),(1,[z1,z7,z3,z61,z5,z6]),(0,[z1,z7,z3,z4,z588,z5,z6]),(0,[z79,z68,z7,z3,z4,z5,z6]),(0,[z114,z1,z162,z7,z3,z4,z5])]],
   [[(0,[z1,z7,z589,z3,z4,z5,z6]),(0,[z1,z7,z48,z3,z192,z4,z5]),(0,[z29,z1,z7,z3,z11,z5,z6]),(0,[z1,z7,z3,z4,z5,z6,z590]),(0,[z99,z7,z3,z4,z64,z5,z6])],[(0,[z91,z1,z7,z10,z4,z5,z6]),(0,[z1,z237,z7,z3,z4,z44,z6]),(0,[z55,z1,z348,z3,z4,z5,z6])],[(0,[z7,z131,z3,z40,z4,z5,z6]),(0,[z1,z7,z3,z591,z4,z5,z6]),(0,[z1,z7,z3,z592,z4,z5,z6]),(0,[z1,z237,z7,z3,z4,z5,z564]),(0,[z593,z1,z7,z3,z4,z5,z6]),(0,[z1,z3,z4,z5,z6,z263,z186]),(0,[z1,z162,z7,z25,z3,z4,z5])],[(0,[z1,z7,z3,z4,z594,z5,z6]),(0,[z1,z7,z595,z3,z4,z5,z6]),(0,[z596,z1,z7,z3,z4,z5,z6]),(0,[z1,z7,z3,z4,z5,z597,z6]),(0,[z1,z237,z7,z3,z4,z52,z6]),(0,[z1,z7,z3,z4,z598,z5,z6])],[(0,[z1,z7,z3,z599,z4,z5,z6]),(0,[z600,z1,z7,z3,z4,z5,z6]),(1,[z1,z7,z3,z4,z42,z6]),(0,[z1,z162,z7,z3,z4,z5,z116]),(0,[z1,z601,z7,z3,z4,z5,z6]),(1,[z1,z7,z3,z329,z5,z6]),(0,[z1,z7,z602,z3,z4,z5,z6])],[(0,[z1,z603,z7,z3,z4,z5,z6]),(0,[z1,z604,z7,z3,z4,z5,z6]),(0,[z0,z1,z162,z3,z4,z5,z6]),(1,[z1,z3,z4,z47,z5,z6])],[(0,[z60,z1,z7,z3,z4,z5,z6]),(0,[z1,z174,z3,z15,z4,z5,z6]),(0,[z1,z7,z65,z4,z57,z5,z6]),(0,[z1,z7,z106,z65,z3,z4,z6]),(0,[z1,z7,z3,z4,z605,z5,z6]),(0,[z1,z7,z3,z4,z606,z5,z6])],[(1,[z1,z7,z3,z113,z4,z5]),(0,[z607,z1,z7,z3,z4,z5,z6]),(0,[z0,z1,z7,z3,z59,z5,z6]),(0,[z1,z608,z7,z3,z4,z5,z6]),(0,[z1,z522,z3,z4,z64,z5,z6]),(0,[z83,z1,z7,z3,z4,z5,z6])]],
   [[(0,[z79,z7,z131,z3,z4,z5,z6]),(0,[z31,z1,z110,z7,z3,z4,z5]),(0,[z1,z609,z7,z3,z4,z5,z6]),(0,[z1,z7,z610,z3,z4,z5,z6]),(0,[z1,z611,z7,z3,z4,z5,z6])],[(0,[z0,z1,z348,z3,z4,z5,z6]),(0,[z1,z612,z7,z3,z4,z5,z6]),(0,[z1,z7,z3,z4,z5,z613,z6]),(0,[z1,z7,z3,z4,z46,z5,z6])],[(0,[z1,z7,z3,z4,z5,z6,z614]),(0,[z1,z7,z506,z3,z4,z5,z6]),(0,[z99,z1,z7,z3,z4,z5,z6])],[(0,[z0,z60,z1,z3,z4,z5,z6]),(0,[z1,z7,z3,z4,z5,z615,z6]),(0,[z0,z1,z3,z144,z4,z5,z6]),(0,[z1,z14,z7,z3,z46,z5,z6]),(0,[z1,z7,z3,z616,z4,z5,z6])],[(0,[z1,z7,z3,z617,z4,z5,z6]),(0,[z1,z7,z618,z3,z4,z5,z6]),(0,[z1,z3,z15,z4,z46,z5,z6]),(0,[z1,z3,z226,z15,z4,z5,z6]),(0,[z1,z7,z3,z4,z619,z5,z6]),(1,[z1,z35,z3,z4,z5,z6]),(0,[z1,z7,z3,z4,z620,z5,z6]),(0,[z1,z7,z3,z621,z4,z5,z6])],[(0,[z622,z1,z7,z3,z4,z5,z6]),(0,[z1,z348,z7,z3,z4,z56,z5]),(0,[z1,z7,z316,z3,z4,z64,z5]),(0,[z1,z7,z75,z3,z226,z4,z5]),(0,[z1,z7,z3,z4,z5,z623,z6])],[(0,[z1,z43,z7,z3,z4,z5,z6]),(0,[z1,z7,z3,z4,z624,z5,z6])],[(0,[z473,z1,z7,z3,z4,z5,z6]),(1,[z1,z362,z7,z3,z5,z6]),(0,[z1,z3,z4,z56,z5,z6,z117]),(0,[z1,z7,z3,z4,z57,z5,z224]),(0,[z1,z7,z625,z3,z4,z5,z6]),(0,[z114,z1,z7,z106,z3,z4,z6]),(0,[z114,z1,z7,z3,z4,z5,z6])]],
   [[(0,[z1,z7,z3,z4,z64,z5,z6]),(0,[z1,z7,z626,z3,z4,z5,z6]),(0,[z1,z7,z627,z3,z4,z5,z6])],[(0,[z628,z1,z7,z3,z4,z5,z6]),(0,[z1,z7,z3,z4,z5,z6,z629]),(0,[z1,z7,z3,z329,z5,z44,z6]),(0,[z1,z7,z3,z4,z630,z5,z6]),(1,[z1,z3,z4,z5,z6,z263]),(1,[z1,z7,z3,z552,z4,z6])],[(0,[z1,z3,z15,z15,z4,z5,z6]),(0,[z1,z7,z3,z4,z5,z631,z6]),(0,[z1,z7,z3,z632,z4,z5,z6]),(0,[z1,z7,z3,z4,z5,z6,z633]),(0,[z1,z7,z3,z4,z5,z6,z634])],[(0,[z1,z7,z3,z4,z635,z5,z6]),(0,[z1,z7,z3,z4,z636,z5,z6])],[(0,[z637,z1,z7,z3,z4,z5,z6])],[(1,[z0,z1,z3,z226,z5,z6]),(1,[z1,z7,z3,z4,z5,z197]),(0,[z1,z348,z7,z3,z4,z5,z117]),(0,[z1,z638,z7,z3,z4,z5,z6]),(0,[z1,z110,z7,z3,z226,z4,z5])],[(0,[z1,z7,z639,z3,z4,z5,z6]),(0,[z1,z7,z3,z4,z640,z5,z6]),(0,[z1,z7,z3,z4,z641,z5,z6]),(0,[z0,z1,z34,z3,z4,z5,z6]),(0,[z1,z3,z15,z4,z636,z5,z6]),(0,[z1,z43,z7,z65,z3,z4,z6]),(0,[z1,z642,z7,z3,z4,z5,z6]),(0,[z1,z7,z643,z3,z4,z5,z6]),(0,[z1,z7,z3,z4,z644,z5,z6]),(0,[z1,z7,z25,z75,z3,z4,z5])],[(0,[z645,z1,z7,z3,z4,z5,z6]),(0,[z646,z1,z7,z3,z4,z5,z6]),(0,[z148,z1,z3,z15,z4,z5,z6]),(0,[z1,z7,z3,z4,z94,z5,z6])]],
   [[(0,[z1,z2,z3,z15,z4,z5,z6]),(1,[z0,z1,z3,z11,z5,z6]),(0,[z1,z7,z3,z647,z4,z5,z6]),(0,[z367,z1,z3,z4,z94,z5,z6])],[(0,[z1,z7,z3,z4,z5,z648,z6])],[(0,[z1,z1,z7,z3,z4,z5,z6]),(0,[z7,z3,z4,z5,z116,z6,z32]),(0,[z649,z1,z7,z3,z4,z5,z6]),(0,[z0,z1,z110,z3,z4,z5,z6]),(1,[z1,z7,z3,z198,z4,z6]),(0,[z1,z7,z4,z76,z5,z6,z209]),(0,[z650,z1,z7,z3,z4,z5,z6]),(0,[z1,z7,z651,z3,z4,z5,z6])],[(1,[z0,z1,z34,z3,z5,z6]),(0,[z652,z1,z7,z3,z4,z5,z6]),(0,[z653,z1,z7,z3,z4,z5,z6])],[(0,[z1,z7,z3,z128,z4,z5,z6]),(0,[z29,z1,z7,z3,z4,z5,z6]),(0,[z29,z1,z7,z3,z40,z5,z6]),(0,[z473,z1,z3,z4,z11,z5,z6]),(0,[z1,z7,z654,z3,z4,z5,z6]),(0,[z1,z7,z3,z4,z5,z6,z655]),(0,[z1,z7,z3,z656,z4,z5,z6]),(0,[z0,z1,z237,z3,z4,z5,z6])],[(0,[z1,z7,z336,z4,z11,z5,z6]),(0,[z1,z7,z3,z4,z657,z5,z6]),(0,[z658,z1,z7,z3,z4,z5,z6]),(0,[z1,z7,z3,z80,z4,z5,z6]),(0,[z386,z0,z1,z3,z4,z5,z6])],[(0,[z1,z7,z3,z4,z5,z6,z659]),(0,[z1,z660,z7,z3,z4,z5,z6])],[(0,[z1,z7,z3,z4,z661,z5,z6]),(0,[z17,z1,z7,z3,z4,z5,z6]),(0,[z1,z662,z7,z3,z4,z5,z6]),(0,[z74,z7,z3,z4,z5,z116,z6]),(0,[z1,z3,z15,z4,z5,z6,z58]),(0,[z1,z7,z65,z3,z4,z5,z6]),(0,[z1,z110,z7,z75,z4,z5,z6])]],
   [[(1,[z29,z7,z3,z11,z5,z6]),(0,[z68,z7,z3,z4,z5,z115,z6]),(0,[z1,z7,z3,z226,z4,z5,z186])],[(0,[z663,z1,z7,z3,z4,z5,z6]),(0,[z1,z7,z3,z4,z333,z5,z6]),(0,[z1,z7,z3,z664,z4,z5,z6]),(0,[z1,z7,z665,z3,z4,z5,z6])],[(0,[z60,z2,z7,z3,z4,z5,z6]),(1,[z1,z7,z3,z257,z4,z6]),(0,[z0,z1,z3,z4,z319,z5,z6]),(0,[z0,z1,z25,z3,z4,z5,z6]),(0,[z1,z7,z3,z4,z666,z5,z6]),(0,[z667,z1,z7,z3,z4,z5,z6])],[(0,[z1,z7,z3,z4,z668,z5,z6]),(0,[z0,z39,z1,z3,z4,z5,z6]),(0,[z1,z7,z669,z3,z4,z5,z6]),(0,[z1,z7,z3,z4,z5,z6,z670])],[(0,[z1,z671,z7,z3,z4,z5,z6])],[(0,[z269,z1,z7,z4,z76,z5,z6]),(0,[z1,z7,z3,z4,z5,z672,z6]),(0,[z55,z0,z1,z3,z4,z5,z6]),(0,[z1,z7,z3,z4,z673,z5,z6]),(1,[z1,z34,z7,z144,z5,z6])],[(0,[z674,z1,z7,z3,z4,z5,z6]),(1,[z1,z7,z3,z4,z5,z438]),(0,[z1,z7,z3,z4,z675,z5,z6]),(0,[z1,z3,z59,z15,z4,z5,z6]),(0,[z1,z7,z3,z4,z676,z5,z6]),(0,[z1,z677,z7,z3,z4,z5,z6]),(0,[z1,z7,z3,z4,z678,z5,z6]),(0,[z1,z7,z3,z552,z4,z5,z6])],[(0,[z0,z31,z1,z3,z4,z5,z6]),(0,[z1,z92,z3,z10,z4,z5,z6])]],
   [[(0,[z31,z1,z3,z15,z4,z5,z6]),(0,[z91,z1,z9,z3,z4,z5,z6]),(0,[z1,z7,z3,z4,z679,z5,z6]),(1,[z208,z7,z3,z4,z5,z6])],[(0,[z1,z7,z680,z3,z4,z5,z6]),(0,[z1,z7,z681,z3,z4,z5,z6]),(0,[z1,z7,z183,z3,z4,z5,z6]),(0,[z682,z1,z7,z3,z4,z5,z6]),(0,[z1,z7,z3,z4,z5,z6,z564]),(0,[z1,z7,z3,z4,z5,z6,z683])],[(0,[z1,z7,z684,z3,z4,z5,z6]),(0,[z1,z7,z3,z4,z5,z685,z6]),(0,[z1,z7,z3,z4,z5,z6,z686]),(0,[z1,z7,z3,z4,z5,z6,z687])],[(0,[z7,z131,z3,z4,z5,z115,z6]),(0,[z1,z131,z3,z15,z4,z5,z6]),(0,[z1,z7,z3,z4,z688,z5,z6]),(0,[z1,z307,z3,z15,z4,z5,z6]),(0,[z689,z1,z7,z3,z4,z5,z6]),(0,[z690,z1,z7,z3,z4,z5,z6]),(0,[z1,z7,z106,z3,z46,z5,z6])],[(0,[z691,z1,z7,z3,z4,z5,z6]),(0,[z1,z692,z7,z3,z4,z5,z6]),(0,[z693,z1,z7,z3,z4,z5,z6])],[(0,[z1,z7,z7,z3,z4,z5,z6]),(0,[z0,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z7,z3,z46,z5,z6]),(0,[z1,z7,z3,z501,z5,z44,z6])],[(0,[z1,z7,z694,z3,z4,z5,z6]),(0,[z1,z7,z595,z3,z4,z11,z5]),(0,[z1,z7,z3,z4,z695,z5,z6])],[(0,[z7,z3,z40,z4,z11,z5,z6]),(0,[z74,z0,z1,z3,z4,z5,z6]),(0,[z696,z1,z7,z3,z4,z5,z6]),(0,[z0,z1,z75,z3,z4,z5,z6]),(0,[z1,z7,z406,z3,z4,z5,z6]),(0,[z1,z7,z3,z4,z5,z6,z697]),(0,[z1,z7,z3,z54,z4,z5,z6]),(0,[z45,z1,z7,z3,z4,z5,z6]),(0,[z698,z1,z7,z3,z4,z5,z6]),(0,[z1,z7,z3,z4,z5,z6,z699]),(0,[z1,z7,z3,z233,z4,z46,z5])]],
   [[],[(0,[z700,z1,z7,z3,z4,z5,z6]),(1,[z1,z3,z344,z4,z5,z6]),(0,[z1,z7,z3,z257,z4,z11,z6]),(0,[z0,z1,z34,z7,z3,z5,z6]),(0,[z114,z1,z7,z3,z59,z4,z6])],[(0,[z1,z701,z7,z3,z4,z5,z6]),(0,[z1,z702,z7,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z6,z26]),(1,[z1,z348,z3,z4,z5,z117])],[(1,[z1,z7,z595,z3,z4,z5]),(0,[z0,z1,z63,z3,z4,z5,z6]),(0,[z1,z703,z7,z3,z4,z5,z6]),(0,[z1,z7,z3,z226,z4,z5,z6]),(0,[z1,z103,z3,z4,z5,z6,z186])],[(1,[z0,z1,z3,z40,z5,z6]),(1,[z1,z7,z4,z484,z5,z6]),(1,[z0,z1,z3,z4,z5,z6]),(0,[z442,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z6,z209])],[(0,[z148,z1,z7,z3,z4,z5,z6]),(0,[z148,z1,z7,z106,z3,z4,z6])],[(0,[z1,z2,z7,z3,z4,z5,z6]),(0,[z0,z1,z90,z3,z4,z5,z6]),(0,[z1,z3,z344,z4,z11,z5,z6]),(0,[z0,z1,z9,z3,z4,z5,z6]),(0,[z704,z1,z7,z3,z4,z5,z6])],[(0,[z1,z7,z3,z705,z4,z5,z6]),(0,[z1,z7,z3,z4,z706,z5,z6])]]]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkB : List (List (List (ℕ × List W))) :=
  [[[(0,[z17,z7,z3,z4,z53,z6]),(1,[z0,z1,z3,z113,z5]),(0,[z31,z7,z3,z4,z5,z707]),(0,[z708,z7,z3,z4,z5,z6]),(0,[z0,z1,z25,z3,z94,z5]),(0,[z1,z3,z4,z5,z6,z263]),(0,[z1,z709,z7,z3,z4,z6])],[(0,[z1,z7,z710,z3,z4,z5]),(0,[z7,z3,z711,z11,z5,z6]),(0,[z712,z1,z3,z4,z5,z6]),(0,[z1,z20,z3,z15,z5,z6]),(0,[z1,z3,z4,z713,z5,z6]),(0,[z1,z3,z4,z5,z6,z714])],[(0,[z1,z7,z3,z4,z5,z715]),(0,[z1,z3,z15,z716,z5,z6]),(0,[z99,z3,z311,z4,z5,z6]),(0,[z1,z7,z3,z717,z4,z5])],[(0,[z0,z3,z40,z11,z5,z6]),(0,[z473,z1,z3,z113,z4,z5]),(0,[z1,z336,z344,z4,z5,z6])],[(0,[z0,z1,z3,z113,z11,z5]),(0,[z0,z1,z3,z234,z5,z6]),(0,[z0,z1,z3,z166,z5,z6]),(0,[z79,z7,z626,z3,z4,z6]),(0,[z0,z1,z3,z226,z5,z6]),(0,[z1,z7,z3,z4,z706,z26])],[(0,[z1,z7,z3,z718,z4,z5]),(0,[z1,z7,z3,z4,z5,z719]),(0,[z1,z7,z720,z4,z5,z6]),(0,[z1,z14,z7,z3,z552,z6]),(0,[z1,z7,z25,z3,z72,z5])],[(0,[z1,z7,z3,z4,z5,z721]),(0,[z1,z7,z3,z4,z500,z26]),(0,[z0,z1,z175,z3,z5,z6]),(1,[z0,z1,z3,z552,z6]),(1,[z1,z3,z716,z5,z6]),(0,[z1,z7,z63,z64,z5,z6]),(0,[z1,z7,z65,z4,z57,z224])],[(0,[z1,z7,z3,z257,z113,z4]),(0,[z31,z7,z3,z4,z53,z32]),(0,[z1,z3,z722,z4,z5,z6]),(0,[z7,z3,z723,z4,z5,z6]),(0,[z1,z7,z3,z59,z724,z6]),(0,[z1,z7,z3,z59,z281,z6]),(0,[z1,z103,z3,z226,z5,z186]),(0,[z1,z7,z3,z4,z725,z5]),(0,[z1,z7,z3,z4,z49,z26])]],
   [[(0,[z1,z7,z726,z3,z4,z6]),(0,[z91,z1,z92,z4,z5,z6]),(0,[z362,z7,z3,z80,z5,z6]),(0,[z1,z14,z3,z716,z5,z6]),(0,[z1,z3,z15,z4,z5,z224]),(0,[z7,z3,z4,z727,z5,z6])],[(0,[z1,z50,z3,z4,z5,z6]),(0,[z1,z7,z728,z4,z5,z6]),(0,[z1,z50,z3,z40,z5,z6]),(0,[z1,z729,z3,z4,z5,z6]),(0,[z1,z69,z7,z183,z3,z4]),(0,[z1,z7,z3,z4,z730,z6]),(0,[z1,z7,z3,z198,z4,z6])],[(0,[z7,z3,z4,z5,z707,z32]),(0,[z1,z7,z189,z3,z4,z5]),(0,[z1,z522,z3,z109,z4,z5])],[(0,[z1,z7,z3,z4,z5,z137]),(0,[z1,z7,z106,z3,z4,z137]),(0,[z1,z362,z3,z15,z5,z6]),(0,[z1,z7,z3,z94,z725,z5])],[(0,[z7,z728,z192,z4,z5,z6]),(0,[z29,z7,z3,z113,z11,z5]),(0,[z1,z7,z3,z59,z460,z6]),(0,[z1,z7,z3,z731,z5,z6]),(0,[z1,z7,z732,z3,z4,z6]),(0,[z1,z733,z7,z3,z4,z5])],[(0,[z1,z734,z3,z4,z5,z6]),(0,[z1,z7,z3,z4,z179,z26]),(0,[z0,z1,z34,z63,z5,z6]),(0,[z1,z3,z4,z56,z5,z450]),(0,[z735,z7,z3,z4,z5,z6])],[(0,[z17,z7,z28,z192,z4,z5]),(0,[z0,z68,z1,z3,z59,z6]),(0,[z31,z7,z3,z4,z42,z32]),(0,[z1,z3,z4,z5,z6,z736]),(0,[z1,z330,z3,z46,z5,z6])],[(0,[z29,z7,z3,z711,z5,z6]),(0,[z0,z1,z3,z67,z5,z6]),(0,[z1,z7,z3,z4,z737,z6]),(0,[z79,z0,z3,z4,z12,z6]),(0,[z1,z7,z738,z3,z4,z6]),(0,[z0,z1,z3,z72,z5,z6]),(0,[z1,z3,z168,z501,z5,z6]),(0,[z1,z7,z3,z226,z475,z5])]],
   [[(0,[z17,z7,z28,z3,z4,z5]),(1,[z1,z709,z7,z3,z4])],[(0,[z0,z1,z336,z4,z5,z6]),(0,[z0,z1,z3,z4,z95,z6]),(0,[z1,z7,z739,z3,z4,z5]),(0,[z1,z7,z106,z3,z233,z46]),(0,[z1,z249,z3,z233,z4,z5])],[(0,[z1,z30,z15,z4,z5,z6]),(0,[z7,z3,z4,z740,z5,z6]),(0,[z7,z3,z4,z12,z740,z6]),(0,[z0,z1,z3,z312,z5,z6]),(0,[z0,z1,z3,z295,z5,z6]),(0,[z1,z7,z3,z741,z5,z6]),(0,[z1,z162,z7,z3,z4,z538])],[(0,[z691,z1,z3,z15,z5,z6]),(0,[z17,z0,z192,z4,z5,z6]),(0,[z269,z7,z317,z4,z5,z6]),(0,[z1,z3,z4,z5,z6,z742]),(0,[z0,z148,z1,z3,z59,z6]),(0,[z1,z7,z3,z4,z743,z6]),(0,[z208,z7,z4,z76,z5,z6])],[(0,[z7,z3,z4,z5,z707,z6]),(0,[z7,z316,z3,z4,z271,z5]),(0,[z744,z7,z3,z4,z5,z6]),(0,[z1,z110,z7,z4,z5,z209])],[(0,[z7,z131,z239,z4,z5,z6]),(0,[z1,z7,z3,z59,z292,z6])],[(0,[z1,z7,z3,z4,z745,z6]),(0,[z0,z1,z336,z3,z5,z6]),(0,[z1,z7,z3,z4,z5,z746])],[(0,[z1,z7,z3,z4,z5,z747]),(0,[z1,z7,z3,z748,z5,z6]),(0,[z1,z7,z3,z4,z5,z749]),(0,[z0,z1,z307,z3,z5,z6]),(0,[z1,z7,z3,z4,z5,z750]),(0,[z1,z110,z7,z4,z408,z5]),(0,[z1,z7,z751,z4,z5,z6])]],
   [[(0,[z29,z473,z3,z11,z5,z6]),(0,[z0,z1,z752,z3,z4,z5])],[(0,[z1,z753,z3,z4,z5,z6]),(0,[z29,z7,z336,z4,z5,z6]),(0,[z1,z7,z3,z754,z5,z6]),(0,[z0,z1,z3,z488,z5,z6]),(0,[z0,z1,z3,z111,z5,z6]),(0,[z1,z133,z3,z15,z4,z6]),(0,[z755,z7,z3,z4,z5,z6]),(0,[z1,z3,z4,z36,z95,z6])],[(0,[z1,z7,z20,z21,z3,z6]),(0,[z1,z3,z4,z5,z6,z756]),(0,[z757,z7,z3,z4,z5,z6]),(0,[z758,z1,z3,z4,z5,z6])],[(0,[z0,z1,z3,z61,z5,z6]),(0,[z1,z160,z162,z7,z3,z4]),(0,[z1,z759,z3,z4,z5,z6])],[(0,[z1,z7,z760,z3,z4,z5]),(0,[z1,z7,z3,z761,z5,z6])],[(0,[z60,z2,z3,z27,z5,z6]),(0,[z1,z7,z3,z4,z5,z762]),(0,[z17,z7,z728,z4,z5,z6]),(0,[z0,z1,z3,z135,z5,z6]),(0,[z0,z1,z3,z552,z94,z6]),(0,[z1,z7,z65,z4,z6,z763])],[(0,[z473,z1,z3,z257,z4,z6]),(0,[z7,z21,z3,z80,z4,z6]),(0,[z1,z243,z7,z3,z4,z5]),(0,[z1,z7,z583,z3,z4,z26])],[(0,[z1,z7,z764,z4,z5,z6]),(0,[z0,z1,z3,z257,z11,z6]),(0,[z7,z189,z3,z80,z4,z5]),(0,[z765,z7,z3,z4,z5,z6]),(0,[z7,z3,z4,z766,z5,z6]),(0,[z1,z22,z4,z636,z5,z6]),(0,[z1,z348,z3,z4,z767,z5])]],
   [[(0,[z1,z3,z344,z4,z5,z6]),(0,[z1,z7,z3,z716,z5,z6])],[(0,[z0,z1,z3,z149,z5,z6]),(0,[z1,z7,z3,z768,z5,z6]),(0,[z1,z183,z3,z15,z4,z5]),(0,[z1,z7,z183,z20,z3,z5]),(0,[z0,z1,z3,z152,z5,z6]),(0,[z0,z1,z3,z5,z6,z334]),(0,[z1,z769,z3,z4,z5,z6])],[(0,[z1,z7,z3,z770,z5,z6]),(0,[z7,z3,z771,z4,z5,z6]),(0,[z1,z7,z3,z4,z5,z772]),(0,[z522,z3,z4,z271,z5,z6]),(0,[z1,z3,z4,z5,z6,z773])],[(0,[z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z40,z5,z6]),(0,[z0,z1,z3,z113,z4,z5]),(0,[z1,z774,z3,z4,z5,z6]),(0,[z1,z9,z270,z4,z5,z6]),(0,[z350,z69,z7,z3,z4,z6]),(0,[z1,z174,z3,z4,z152,z5])],[(0,[z1,z90,z3,z61,z5,z6]),(0,[z775,z1,z3,z4,z5,z6]),(0,[z1,z7,z75,z3,z4,z53]),(0,[z1,z776,z3,z4,z5,z6]),(0,[z1,z3,z4,z777,z5,z6]),(0,[z1,z7,z133,z3,z4,z6])],[(0,[z1,z7,z778,z4,z5,z6]),(0,[z269,z131,z15,z4,z5,z6]),(0,[z1,z7,z25,z3,z206,z5]),(0,[z1,z7,z3,z4,z779,z6]),(0,[z1,z3,z4,z5,z6,z780])],[(0,[z1,z7,z781,z3,z4,z6]),(0,[z1,z7,z3,z782,z5,z6]),(0,[z17,z0,z3,z40,z5,z6]),(0,[z0,z1,z35,z3,z5,z6]),(0,[z1,z7,z3,z4,z5,z224]),(0,[z1,z7,z25,z3,z94,z95])],[(0,[z1,z7,z783,z3,z4,z5]),(0,[z1,z7,z3,z784,z5,z6]),(0,[z29,z7,z3,z257,z11,z6]),(0,[z1,z7,z785,z3,z4,z6]),(0,[z0,z1,z3,z351,z5,z6]),(0,[z3,z771,z15,z4,z5,z6])]],
   [[(0,[z1,z3,z4,z786,z5,z6]),(0,[z1,z3,z787,z4,z5,z6]),(0,[z1,z7,z3,z4,z5,z788])],[(0,[z1,z789,z3,z4,z5,z6]),(0,[z0,z1,z63,z506,z5,z6]),(0,[z0,z790,z3,z4,z5,z6]),(0,[z1,z7,z106,z3,z503,z6])],[(0,[z1,z7,z3,z4,z791,z6]),(0,[z0,z1,z3,z59,z5,z6]),(0,[z1,z7,z3,z23,z5,z6]),(0,[z1,z3,z198,z15,z4,z6]),(0,[z1,z237,z3,z501,z5,z6]),(0,[z1,z7,z3,z792,z5,z6])],[(0,[z1,z3,z113,z344,z4,z5]),(0,[z793,z7,z3,z4,z5,z6]),(0,[z1,z3,z4,z36,z5,z6]),(0,[z1,z3,z15,z4,z794,z6]),(0,[z1,z243,z3,z15,z4,z5]),(0,[z1,z795,z3,z4,z5,z6]),(0,[z114,z1,z7,z3,z4,z378]),(0,[z1,z7,z3,z226,z725,z5])],[(0,[z60,z3,z4,z351,z5,z6]),(0,[z45,z1,z3,z4,z5,z6]),(0,[z243,z7,z3,z4,z333,z5])],[(0,[z1,z7,z4,z796,z5,z6]),(0,[z17,z0,z1,z63,z5,z6]),(0,[z1,z797,z7,z3,z4,z5]),(0,[z0,z1,z7,z3,z257,z6]),(0,[z1,z7,z3,z59,z4,z137]),(0,[z68,z3,z15,z4,z115,z6]),(0,[z1,z7,z798,z4,z5,z6]),(0,[z350,z9,z10,z4,z5,z6]),(0,[z799,z7,z3,z4,z5,z6]),(0,[z0,z1,z800,z3,z4,z6]),(0,[z0,z1,z65,z3,z59,z6]),(0,[z0,z1,z3,z552,z4,z6]),(0,[z1,z3,z4,z743,z44,z6]),(0,[z7,z3,z4,z5,z801,z6]),(0,[z7,z3,z4,z333,z5,z224]),(0,[z1,z7,z3,z46,z724,z6])],[(0,[z1,z7,z3,z4,z5,z802]),(0,[z1,z803,z3,z4,z5,z6]),(0,[z1,z147,z3,z344,z4,z6]),(0,[z1,z65,z15,z4,z57,z6])],[(0,[z1,z7,z804,z4,z5,z6]),(0,[z0,z1,z3,z805,z5,z6]),(0,[z31,z7,z537,z3,z4,z5]),(0,[z1,z7,z3,z4,z806,z6]),(0,[z1,z3,z94,z807,z5,z6]),(0,[z1,z7,z3,z54,z5,z6]),(0,[z0,z1,z3,z36,z5,z6]),(0,[z1,z522,z63,z64,z5,z6]),(0,[z1,z3,z4,z5,z6,z808]),(0,[z1,z7,z3,z809,z5,z6])]],
   [[(0,[z1,z7,z3,z4,z5,z810]),(0,[z1,z811,z3,z4,z5,z6]),(0,[z0,z1,z595,z3,z11,z5]),(0,[z114,z1,z252,z7,z3,z4]),(0,[z0,z1,z21,z3,z4,z6]),(0,[z0,z1,z3,z59,z6,z26]),(0,[z1,z3,z4,z812,z5,z6]),(0,[z1,z813,z3,z4,z5,z6])],[(0,[z0,z1,z3,z344,z5,z6]),(0,[z1,z7,z3,z4,z814,z6]),(0,[z0,z1,z3,z4,z5,z197]),(0,[z1,z133,z3,z311,z4,z6])],[(0,[z1,z7,z815,z4,z5,z6]),(0,[z1,z7,z595,z30,z4,z5]),(0,[z395,z7,z3,z4,z115,z6]),(0,[z7,z3,z4,z816,z5,z6]),(0,[z0,z1,z265,z3,z5,z6]),(0,[z1,z522,z3,z198,z4,z6])],[(0,[z1,z817,z3,z4,z5,z6]),(0,[z1,z818,z7,z3,z5,z6]),(0,[z1,z7,z819,z4,z5,z6]),(0,[z0,z1,z3,z378,z5,z6]),(0,[z1,z3,z4,z5,z6,z820])],[(0,[z269,z1,z7,z28,z4,z5]),(0,[z1,z7,z3,z821,z5,z6])],[(0,[z0,z269,z1,z63,z5,z6]),(0,[z1,z336,z15,z4,z5,z6])],[(0,[z1,z3,z822,z4,z5,z6]),(0,[z7,z3,z4,z5,z116,z494]),(0,[z1,z3,z294,z15,z5,z6]),(0,[z823,z1,z3,z4,z5,z6]),(0,[z1,z7,z25,z3,z4,z95])],[(0,[z60,z2,z3,z4,z5,z6]),(0,[z1,z522,z63,z3,z5,z6])]],
   [[(0,[z1,z3,z15,z27,z5,z6]),(0,[z1,z7,z3,z824,z5,z6]),(0,[z99,z7,z3,z4,z5,z6]),(0,[z29,z7,z595,z3,z11,z5]),(0,[z1,z7,z147,z3,z113,z4]),(0,[z1,z303,z3,z15,z5,z6])],[(0,[z29,z3,z344,z11,z5,z6]),(0,[z825,z7,z3,z4,z5,z6]),(0,[z1,z7,z826,z3,z4,z5]),(0,[z1,z7,z316,z133,z3,z4]),(0,[z1,z7,z3,z827,z4,z5])],[(0,[z1,z7,z3,z828,z5,z6]),(0,[z1,z7,z30,z4,z5,z6]),(0,[z1,z7,z3,z226,z688,z5]),(0,[z1,z34,z776,z3,z5,z6]),(0,[z1,z3,z329,z47,z5,z6])],[(0,[z1,z829,z3,z4,z5,z6]),(0,[z0,z1,z3,z228,z5,z6]),(0,[z1,z9,z10,z4,z5,z6]),(0,[z274,z1,z506,z4,z5,z6]),(0,[z0,z1,z3,z232,z5,z6]),(0,[z0,z1,z3,z647,z5,z6]),(0,[z830,z1,z7,z3,z5,z6])],[(0,[z1,z7,z4,z831,z5,z6]),(0,[z1,z7,z106,z3,z586,z6]),(0,[z1,z7,z832,z3,z4,z5]),(0,[z1,z3,z833,z4,z5,z6])],[(0,[z1,z7,z3,z4,z834,z6]),(0,[z0,z1,z3,z4,z98,z26]),(0,[z1,z63,z15,z64,z5,z6]),(0,[z1,z3,z535,z4,z5,z450])],[(0,[z83,z7,z3,z4,z5,z6]),(0,[z0,z1,z3,z257,z4,z6]),(0,[z0,z1,z431,z3,z5,z6]),(0,[z0,z1,z3,z226,z94,z5])],[(0,[z835,z7,z3,z4,z5,z6]),(0,[z1,z7,z28,z3,z4,z5]),(0,[z350,z7,z189,z3,z4,z5]),(0,[z1,z249,z3,z4,z5,z343])]],
   [[(0,[z836,z7,z3,z4,z5,z6]),(0,[z1,z7,z3,z4,z837,z6]),(0,[z148,z1,z7,z4,z6,z58]),(0,[z1,z3,z838,z4,z5,z6])],[(0,[z1,z7,z839,z3,z5,z6]),(0,[z1,z7,z3,z840,z5,z6]),(0,[z459,z7,z3,z4,z5,z116]),(0,[z0,z1,z3,z233,z46,z5]),(0,[z1,z7,z3,z4,z5,z841]),(0,[z177,z3,z4,z351,z5,z6]),(0,[z148,z1,z15,z4,z6,z58]),(0,[z1,z237,z3,z4,z44,z6])],[(0,[z1,z7,z3,z4,z842,z6]),(0,[z1,z7,z147,z3,z4,z6]),(0,[z1,z3,z4,z843,z5,z6]),(0,[z0,z1,z3,z4,z5,z438]),(0,[z1,z110,z7,z383,z4,z5]),(0,[z1,z3,z198,z311,z4,z6]),(0,[z1,z7,z3,z4,z358,z26])],[(0,[z0,z1,z3,z599,z5,z6]),(0,[z1,z844,z3,z4,z5,z6])],[(0,[z1,z7,z3,z845,z5,z6]),(0,[z31,z7,z96,z3,z4,z5]),(0,[z91,z1,z506,z4,z5,z6]),(0,[z114,z0,z1,z3,z59,z6])],[(0,[z1,z3,z113,z15,z4,z5]),(0,[z1,z3,z4,z52,z6,z280]),(0,[z7,z3,z4,z5,z6,z846]),(0,[z1,z847,z3,z4,z5,z6])],[(0,[z1,z848,z3,z4,z5,z6]),(0,[z1,z7,z3,z4,z849,z6]),(0,[z1,z7,z189,z21,z3,z4]),(0,[z850,z0,z3,z4,z5,z6])],[(0,[z1,z7,z851,z3,z4,z5]),(1,[z17,z7,z28,z4,z5]),(0,[z473,z1,z30,z4,z5,z6]),(0,[z852,z7,z3,z4,z5,z6])]],
   [[(1,[z835,z3,z4,z5,z6]),(0,[z0,z173,z3,z40,z5,z6])],[(0,[z17,z7,z62,z4,z5,z6]),(0,[z1,z7,z3,z4,z115,z137]),(0,[z0,z1,z3,z557,z5,z6]),(0,[z1,z7,z3,z4,z794,z6]),(0,[z853,z7,z3,z4,z5,z6])],[(0,[z0,z1,z75,z3,z226,z5]),(0,[z0,z1,z359,z3,z5,z6]),(0,[z1,z854,z7,z3,z4,z5]),(0,[z1,z162,z7,z3,z54,z5]),(0,[z1,z7,z63,z133,z64,z6]),(0,[z855,z7,z3,z4,z5,z6])],[(0,[z269,z7,z4,z452,z5,z6]),(0,[z0,z1,z3,z15,z5,z6]),(0,[z0,z1,z3,z268,z5,z6]),(0,[z1,z856,z7,z3,z4,z5]),(1,[z1,z7,z3,z725,z5])],[(0,[z1,z7,z3,z4,z857,z6]),(0,[z1,z3,z4,z767,z5,z6]),(0,[z148,z1,z7,z4,z666,z6]),(0,[z858,z1,z3,z4,z5,z6])],[(0,[z1,z7,z3,z859,z5,z6]),(0,[z1,z69,z7,z189,z3,z4]),(0,[z1,z522,z133,z3,z4,z6])],[(0,[z0,z1,z3,z440,z5,z6]),(0,[z1,z7,z860,z3,z5,z6]),(0,[z0,z1,z3,z278,z5,z6]),(0,[z0,z1,z3,z444,z5,z6]),(0,[z0,z1,z3,z281,z5,z6]),(0,[z1,z7,z63,z270,z5,z6]),(0,[z861,z7,z3,z4,z5,z6])],[(0,[z0,z1,z595,z3,z4,z5]),(0,[z473,z1,z147,z3,z4,z6]),(0,[z1,z7,z3,z4,z12,z137]),(0,[z1,z7,z4,z862,z5,z6]),(0,[z79,z3,z15,z4,z12,z6]),(0,[z74,z7,z3,z4,z5,z707]),(0,[z1,z7,z4,z6,z763,z58])]],
   [[(0,[z0,z1,z147,z3,z11,z6]),(0,[z7,z3,z4,z740,z115,z6]),(0,[z0,z1,z4,z484,z5,z6]),(0,[z1,z348,z24,z3,z4,z5]),(0,[z1,z7,z65,z4,z57,z6]),(0,[z1,z7,z3,z725,z5,z6])],[(0,[z0,z1,z3,z109,z4,z5]),(0,[z0,z1,z776,z3,z5,z6]),(0,[z114,z1,z162,z3,z15,z4])],[(0,[z1,z3,z15,z4,z5,z6]),(0,[z7,z3,z109,z4,z271,z5]),(0,[z1,z34,z522,z3,z5,z6])],[(0,[z1,z7,z863,z3,z4,z5]),(0,[z864,z1,z7,z3,z4,z5]),(0,[z1,z865,z3,z4,z5,z6]),(0,[z866,z1,z3,z4,z5,z6]),(0,[z114,z0,z1,z162,z3,z4]),(0,[z0,z1,z3,z4,z5,z564]),(0,[z1,z7,z4,z5,z6,z763]),(0,[z1,z7,z4,z57,z6,z763])],[(0,[z1,z3,z61,z15,z5,z6]),(0,[z652,z0,z1,z3,z5,z6]),(0,[z1,z43,z3,z527,z4,z6])],[(0,[z401,z7,z3,z4,z12,z6]),(0,[z0,z1,z162,z3,z226,z5]),(0,[z0,z1,z3,z552,z5,z6]),(0,[z1,z7,z3,z4,z5,z867]),(0,[z1,z7,z4,z5,z750,z209])],[(0,[z1,z7,z3,z27,z5,z6]),(0,[z1,z868,z7,z3,z4,z5]),(0,[z1,z869,z3,z4,z5,z6])],[(0,[z1,z7,z3,z4,z5,z870]),(0,[z1,z871,z3,z4,z5,z6]),(0,[z0,z1,z3,z301,z5,z6]),(0,[z1,z7,z3,z872,z5,z6]),(0,[z1,z7,z3,z873,z5,z6]),(0,[z0,z1,z110,z4,z5,z209]),(0,[z0,z1,z106,z3,z46,z6]),(0,[z1,z7,z874,z3,z4,z5])]],
   [[(0,[z29,z7,z147,z3,z11,z6]),(0,[z1,z7,z3,z875,z4,z5]),(0,[z1,z752,z7,z3,z4,z5]),(0,[z1,z110,z15,z4,z5,z209]),(0,[z1,z3,z876,z4,z5,z6])],[(0,[z74,z7,z3,z4,z5,z116]),(0,[z1,z7,z877,z3,z4,z5]),(0,[z0,z1,z3,z226,z5,z267]),(0,[z1,z237,z3,z501,z44,z6]),(0,[z878,z1,z3,z4,z5,z6])],[(0,[z1,z879,z7,z4,z5,z6]),(0,[z0,z1,z48,z3,z4,z5]),(0,[z0,z1,z69,z3,z4,z6]),(0,[z91,z1,z880,z4,z5,z6]),(0,[z0,z1,z3,z471,z5,z6]),(0,[z0,z853,z3,z4,z5,z6]),(0,[z0,z1,z3,z472,z5,z6]),(0,[z1,z7,z3,z233,z4,z5])],[(0,[z1,z881,z7,z4,z5,z6]),(0,[z0,z1,z882,z4,z5,z6]),(0,[z0,z1,z3,z182,z5,z6]),(0,[z0,z1,z110,z3,z226,z5]),(0,[z1,z330,z3,z4,z5,z6]),(0,[z1,z7,z65,z253,z4,z6]),(1,[z1,z7,z761,z5,z6]),(0,[z1,z7,z4,z5,z6,z750])],[(0,[z79,z7,z3,z4,z635,z6]),(0,[z0,z1,z3,z4,z53,z6]),(0,[z883,z7,z3,z4,z5,z6]),(0,[z0,z1,z3,z475,z5,z6]),(0,[z0,z1,z7,z3,z233,z5]),(0,[z1,z642,z162,z7,z3,z4])],[(0,[z1,z3,z4,z5,z6,z884]),(0,[z1,z7,z3,z4,z885,z6])],[(0,[z0,z1,z3,z479,z5,z6]),(0,[z7,z20,z3,z80,z5,z6]),(0,[z1,z3,z4,z56,z767,z5]),(0,[z886,z7,z3,z4,z5,z6])],[(0,[z1,z887,z7,z4,z5,z6]),(0,[z1,z7,z3,z888,z5,z6]),(0,[z7,z131,z4,z422,z5,z6]),(0,[z1,z889,z3,z4,z5,z6]),(0,[z0,z1,z3,z318,z5,z6]),(1,[z1,z880,z4,z5,z6]),(0,[z0,z1,z3,z214,z5,z6]),(0,[z1,z7,z3,z4,z5,z890]),(0,[z55,z1,z3,z4,z56,z5])]],
   [[(0,[z1,z7,z595,z336,z4,z5]),(0,[z0,z51,z3,z40,z5,z6]),(0,[z1,z891,z7,z3,z4,z5])],[(0,[z17,z7,z125,z4,z5,z6]),(0,[z7,z3,z728,z4,z5,z6]),(0,[z1,z3,z892,z4,z5,z6]),(0,[z1,z7,z3,z4,z53,z116]),(0,[z1,z404,z3,z15,z5,z6]),(0,[z99,z522,z3,z4,z5,z6]),(0,[z1,z7,z3,z893,z4,z6])],[(0,[z1,z7,z3,z4,z894,z6]),(0,[z1,z7,z3,z4,z895,z6]),(0,[z1,z14,z7,z3,z257,z6]),(0,[z1,z110,z7,z3,z4,z53]),(0,[z7,z133,z3,z4,z271,z6]),(0,[z1,z7,z3,z4,z896,z6])],[(1,[z0,z1,z3,z257,z6]),(0,[z0,z1,z3,z4,z42,z6]),(0,[z156,z1,z270,z4,z5,z6]),(0,[z0,z1,z3,z168,z5,z6]),(0,[z0,z1,z3,z329,z5,z6]),(0,[z1,z110,z7,z202,z4,z5])],[(0,[z1,z7,z3,z4,z897,z6]),(0,[z309,z90,z3,z4,z5,z6]),(0,[z1,z7,z3,z898,z5,z6]),(0,[z1,z899,z3,z4,z5,z6])],[(0,[z1,z7,z3,z900,z4,z6]),(0,[z1,z7,z3,z901,z4,z6])],[(0,[z1,z7,z3,z4,z5,z902]),(0,[z29,z7,z3,z479,z5,z6]),(0,[z0,z1,z3,z257,z5,z6]),(0,[z1,z14,z3,z344,z5,z6]),(0,[z1,z903,z3,z4,z5,z6]),(0,[z1,z7,z3,z904,z5,z6]),(0,[z1,z9,z189,z10,z4,z5]),(0,[z0,z1,z3,z503,z5,z6]),(0,[z1,z905,z7,z4,z5,z6]),(0,[z99,z7,z3,z109,z4,z5])],[(0,[z1,z7,z3,z906,z5,z6]),(0,[z1,z907,z3,z4,z5,z6]),(0,[z0,z31,z1,z3,z226,z5]),(0,[z1,z92,z4,z636,z5,z6]),(0,[z110,z7,z4,z5,z122,z209]),(0,[z1,z25,z3,z94,z36,z5])]],
   [[(1,[z31,z468,z7,z4,z5]),(0,[z1,z468,z7,z4,z5,z26]),(0,[z0,z1,z3,z349,z5,z6]),(0,[z0,z1,z3,z46,z5,z343]),(0,[z0,z1,z3,z81,z5,z6]),(0,[z1,z7,z3,z908,z4,z5]),(0,[z1,z63,z311,z64,z5,z6]),(0,[z909,z7,z3,z4,z5,z6])],[(0,[z1,z261,z3,z4,z5,z6]),(0,[z1,z2,z3,z61,z5,z6])],[(0,[z0,z1,z3,z514,z5,z6]),(0,[z7,z131,z4,z5,z6,z447]),(0,[z910,z1,z3,z4,z5,z6]),(0,[z1,z3,z15,z229,z5,z6]),(0,[z1,z249,z3,z4,z5,z6]),(0,[z0,z1,z3,z516,z5,z6]),(0,[z1,z3,z15,z4,z911,z5]),(0,[z1,z3,z15,z4,z5,z343]),(0,[z1,z7,z63,z109,z64,z5])],[(0,[z0,z1,z3,z777,z5,z6]),(0,[z0,z1,z3,z141,z5,z6]),(0,[z1,z7,z912,z4,z5,z6]),(0,[z1,z3,z59,z15,z6,z171]),(0,[z1,z7,z3,z913,z5,z6]),(0,[z1,z7,z3,z914,z5,z6])],[(0,[z1,z915,z7,z3,z4,z6]),(0,[z1,z7,z916,z4,z5,z6]),(0,[z1,z917,z3,z4,z5,z6]),(0,[z0,z31,z3,z4,z5,z32]),(0,[z1,z362,z7,z183,z3,z5]),(0,[z1,z3,z15,z4,z98,z26]),(0,[z1,z7,z316,z3,z4,z5]),(0,[z1,z7,z3,z4,z6,z763]),(0,[z1,z918,z3,z4,z5,z6])],[(0,[z17,z7,z353,z4,z5,z6]),(0,[z31,z3,z15,z4,z5,z32]),(0,[z1,z362,z7,z189,z3,z5]),(0,[z919,z7,z3,z4,z5,z6]),(0,[z293,z1,z3,z4,z5,z267]),(0,[z1,z237,z3,z4,z292,z6]),(0,[z55,z1,z3,z492,z4,z5]),(0,[z1,z7,z316,z3,z198,z4]),(0,[z7,z3,z4,z920,z5,z6])],[(0,[z7,z3,z4,z271,z5,z6]),(0,[z1,z7,z3,z4,z5,z921]),(0,[z1,z3,z4,z767,z5,z117])],[(0,[z17,z192,z15,z4,z5,z6]),(0,[z1,z922,z3,z4,z5,z6]),(0,[z1,z7,z3,z4,z5,z923]),(0,[z1,z7,z924,z4,z5,z6]),(0,[z1,z7,z3,z4,z925,z6]),(0,[z926,z7,z3,z4,z5,z6]),(0,[z1,z7,z3,z226,z5,z203]),(0,[z1,z3,z927,z4,z5,z6])]],
   [[(0,[z1,z7,z3,z4,z5,z6]),(0,[z1,z928,z3,z4,z5,z6]),(0,[z0,z929,z1,z3,z4,z6]),(0,[z1,z14,z3,z47,z5,z6])],[(0,[z17,z7,z192,z4,z5,z6]),(0,[z0,z131,z3,z40,z5,z6]),(0,[z0,z1,z22,z3,z5,z6]),(0,[z3,z15,z4,z271,z5,z6]),(0,[z1,z330,z3,z59,z6,z171])],[(0,[z60,z2,z3,z61,z5,z6]),(0,[z0,z1,z366,z3,z5,z6]),(0,[z1,z7,z3,z4,z930,z5]),(0,[z1,z931,z3,z4,z5,z6]),(0,[z0,z1,z3,z544,z5,z6]),(0,[z1,z709,z7,z3,z4,z5]),(0,[z1,z162,z709,z7,z3,z4])],[(0,[z7,z3,z198,z4,z271,z6])],[(0,[z932,z7,z3,z4,z5,z6]),(0,[z1,z7,z3,z226,z4,z95])],[(0,[z1,z7,z3,z933,z4,z5]),(0,[z0,z99,z3,z4,z5,z6]),(0,[z1,z3,z4,z807,z5,z6]),(0,[z1,z406,z3,z4,z471,z6]),(0,[z1,z106,z3,z15,z46,z6])],[(0,[z7,z3,z4,z355,z115,z6]),(0,[z0,z1,z3,z41,z5,z6]),(0,[z1,z934,z7,z3,z4,z5]),(0,[z0,z1,z63,z64,z5,z6])],[(0,[z1,z7,z4,z935,z5,z6]),(0,[z1,z936,z3,z4,z5,z6]),(0,[z1,z28,z3,z15,z4,z5]),(0,[z74,z0,z1,z3,z226,z5]),(0,[z151,z1,z3,z4,z292,z6]),(0,[z120,z1,z3,z4,z5,z203]),(0,[z1,z3,z937,z4,z5,z6]),(0,[z1,z7,z938,z4,z5,z6])]],
   [[(0,[z0,z1,z3,z165,z5,z6]),(0,[z939,z7,z3,z4,z5,z6]),(0,[z1,z7,z3,z94,z5,z419]),(0,[z208,z110,z7,z4,z5,z209])],[(0,[z89,z90,z3,z4,z5,z6]),(0,[z1,z73,z3,z15,z5,z6]),(0,[z1,z7,z3,z940,z5,z6]),(0,[z1,z7,z880,z4,z5,z6]),(0,[z0,z1,z3,z198,z4,z6]),(0,[z0,z1,z3,z59,z46,z6]),(0,[z0,z1,z3,z807,z5,z6]),(0,[z7,z3,z941,z4,z5,z6])],[(0,[z1,z942,z7,z4,z5,z6]),(0,[z0,z1,z189,z3,z4,z5]),(0,[z1,z25,z3,z15,z94,z5])],[(0,[z17,z7,z383,z4,z5,z6]),(0,[z1,z7,z943,z3,z4,z5]),(0,[z1,z7,z595,z3,z257,z4]),(0,[z1,z7,z944,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z137]),(0,[z1,z7,z945,z3,z4,z5]),(0,[z1,z348,z3,z54,z5,z6])],[(0,[z946,z1,z3,z4,z5,z6]),(0,[z1,z468,z7,z4,z5,z6]),(1,[z7,z3,z4,z5,z707])],[(0,[z1,z7,z30,z113,z4,z5]),(0,[z31,z7,z3,z647,z4,z5]),(0,[z0,z350,z3,z4,z5,z6]),(0,[z1,z3,z311,z4,z5,z6])],[(0,[z7,z3,z4,z5,z116,z707]),(0,[z7,z183,z3,z80,z4,z5]),(0,[z0,z1,z63,z3,z5,z6])],[(0,[z1,z7,z3,z4,z5,z947]),(0,[z1,z7,z948,z3,z4,z5]),(0,[z1,z7,z3,z949,z5,z6]),(0,[z1,z7,z3,z5,z6,z950]),(0,[z951,z7,z3,z4,z5,z6])]],
   [[(0,[z0,z1,z3,z233,z5,z6]),(0,[z1,z14,z3,z15,z5,z6]),(0,[z0,z1,z3,z621,z5,z6]),(0,[z1,z7,z3,z725,z5,z186])],[(0,[z0,z1,z468,z4,z5,z6]),(0,[z0,z1,z739,z3,z4,z5]),(0,[z1,z237,z3,z329,z44,z6]),(0,[z1,z7,z3,z226,z5,z186]),(0,[z367,z1,z3,z4,z95,z6])],[(0,[z89,z51,z3,z4,z5,z6]),(0,[z2,z3,z515,z4,z5,z6]),(0,[z1,z7,z4,z952,z5,z6]),(0,[z1,z3,z4,z5,z743,z6])],[(0,[z1,z953,z3,z4,z5,z6]),(0,[z1,z307,z10,z4,z5,z6]),(0,[z1,z3,z15,z4,z95,z6]),(0,[z1,z3,z4,z954,z5,z6])],[(0,[z1,z7,z183,z3,z4,z5]),(0,[z1,z3,z955,z15,z4,z5])],[(0,[z0,z39,z3,z40,z5,z6]),(0,[z1,z3,z956,z4,z5,z6]),(0,[z0,z1,z3,z59,z292,z6]),(0,[z0,z1,z3,z664,z5,z6]),(0,[z1,z3,z4,z471,z44,z6])],[(0,[z0,z1,z3,z128,z5,z6]),(0,[z1,z7,z957,z3,z4,z6]),(0,[z74,z7,z153,z3,z4,z5]),(0,[z1,z7,z3,z958,z5,z6]),(0,[z0,z3,z4,z271,z5,z6]),(0,[z1,z7,z3,z198,z109,z4]),(0,[z1,z7,z3,z59,z6,z171])],[(0,[z1,z7,z63,z479,z5,z6]),(0,[z0,z1,z7,z3,z113,z5]),(0,[z468,z7,z4,z5,z116,z6]),(0,[z350,z3,z15,z4,z5,z6])]],
   [[(0,[z0,z1,z3,z586,z5,z6]),(0,[z1,z9,z362,z10,z5,z6]),(0,[z0,z1,z3,z180,z5,z6]),(0,[z1,z7,z3,z501,z5,z6]),(0,[z1,z7,z3,z4,z5,z343]),(0,[z1,z7,z106,z3,z4,z343])],[(0,[z0,z1,z3,z588,z5,z6]),(0,[z9,z80,z10,z4,z5,z6]),(0,[z114,z1,z162,z7,z3,z4])],[(0,[z959,z1,z3,z4,z5,z6]),(0,[z1,z7,z960,z3,z4,z6]),(0,[z208,z110,z7,z4,z5,z6])],[(0,[z0,z1,z3,z225,z5,z6]),(0,[z1,z147,z3,z15,z4,z6]),(0,[z31,z7,z3,z4,z5,z32]),(0,[z0,z1,z3,z97,z5,z6]),(0,[z1,z7,z20,z3,z5,z6]),(0,[z1,z69,z7,z20,z3,z6]),(0,[z99,z7,z63,z64,z5,z6])],[(0,[z1,z7,z3,z5,z6,z961]),(0,[z1,z3,z4,z716,z5,z6])],[(0,[z1,z7,z962,z3,z4,z6]),(0,[z1,z7,z3,z4,z963,z6]),(0,[z0,z1,z3,z291,z5,z6]),(0,[z1,z362,z7,z21,z3,z6]),(0,[z0,z1,z7,z3,z552,z6]),(0,[z1,z7,z3,z964,z5,z6]),(0,[z1,z3,z4,z965,z5,z6])],[(0,[z269,z7,z728,z4,z5,z6]),(0,[z0,z1,z30,z11,z5,z6]),(0,[z68,z7,z3,z4,z115,z6]),(0,[z99,z7,z3,z198,z4,z6])],[(0,[z1,z7,z3,z966,z4,z5]),(0,[z1,z7,z3,z4,z967,z6]),(0,[z1,z3,z805,z11,z5,z6]),(0,[z1,z7,z4,z968,z5,z6]),(0,[z68,z7,z3,z4,z740,z6]),(0,[z1,z7,z3,z4,z5,z969]),(0,[z970,z7,z3,z4,z5,z6]),(0,[z1,z162,z7,z3,z4,z268])]],
   [[(0,[z0,z1,z3,z716,z5,z6]),(0,[z1,z971,z7,z3,z4,z5]),(0,[z1,z7,z25,z3,z94,z5])],[(0,[z530,z1,z110,z7,z4,z5]),(0,[z1,z7,z3,z972,z4,z5]),(0,[z1,z15,z4,z484,z5,z6]),(0,[z74,z7,z602,z3,z4,z5]),(0,[z0,z1,z3,z146,z5,z6]),(0,[z973,z7,z3,z4,z5,z6])],[(0,[z1,z7,z3,z974,z5,z6]),(0,[z7,z131,z3,z4,z53,z6]),(1,[z0,z1,z3,z233,z5]),(0,[z1,z3,z15,z329,z5,z6]),(0,[z1,z7,z3,z4,z5,z975]),(0,[z1,z7,z75,z377,z4,z5])],[(0,[z1,z7,z3,z976,z5,z6]),(1,[z7,z3,z4,z740,z6]),(0,[z0,z1,z3,z46,z5,z6]),(0,[z367,z1,z3,z4,z5,z6]),(0,[z977,z7,z3,z4,z5,z6]),(0,[z1,z3,z978,z4,z5,z6])],[(0,[z1,z7,z3,z4,z5,z979]),(0,[z0,z1,z133,z3,z4,z6]),(0,[z980,z1,z3,z4,z5,z6])],[(0,[z1,z7,z147,z30,z4,z6]),(0,[z1,z522,z316,z3,z4,z5]),(0,[z981,z7,z3,z4,z5,z6]),(0,[z1,z982,z3,z4,z5,z6])],[(0,[z29,z7,z30,z11,z5,z6]),(0,[z0,z1,z3,z4,z5,z224]),(0,[z0,z1,z3,z619,z5,z6])],[(0,[z1,z7,z3,z711,z5,z6]),(0,[z31,z468,z7,z4,z5,z32]),(0,[z1,z237,z3,z4,z197,z44]),(0,[z1,z7,z3,z4,z5,z983])]],
   [[(0,[z0,z1,z3,z624,z5,z6]),(0,[z1,z348,z3,z23,z5,z117]),(0,[z1,z3,z233,z4,z47,z5])],[(0,[z31,z1,z468,z7,z4,z5]),(0,[z1,z522,z3,z4,z5,z6]),(0,[z1,z22,z20,z3,z5,z6])],[(0,[z1,z3,z128,z61,z5,z6]),(0,[z1,z7,z3,z4,z984,z5]),(0,[z1,z7,z3,z4,z5,z985]),(0,[z0,z1,z3,z490,z5,z6]),(0,[z0,z1,z3,z591,z5,z6]),(0,[z7,z3,z4,z5,z6,z986]),(0,[z0,z1,z3,z23,z5,z6]),(0,[z1,z7,z761,z64,z5,z6]),(0,[z1,z243,z7,z65,z4,z57])],[(0,[z208,z7,z75,z3,z4,z5]),(0,[z1,z3,z4,z987,z5,z6])],[],[(0,[z1,z7,z988,z3,z4,z6]),(0,[z1,z7,z989,z3,z4,z5]),(0,[z1,z348,z3,z54,z5,z117]),(0,[z1,z7,z761,z4,z5,z6]),(0,[z990,z1,z3,z4,z5,z6])],[(0,[z1,z7,z991,z3,z4,z5]),(0,[z1,z992,z3,z4,z5,z6]),(0,[z1,z14,z35,z3,z5,z6]),(0,[z1,z249,z106,z3,z46,z6])],[(0,[z17,z7,z308,z4,z5,z6]),(0,[z993,z1,z3,z4,z5,z6]),(0,[z0,z1,z3,z54,z5,z6]),(0,[z1,z7,z3,z4,z994,z6]),(0,[z995,z1,z7,z4,z5,z6])]],
   [[(0,[z1,z3,z23,z36,z5,z6]),(0,[z1,z106,z3,z46,z47,z6])],[(0,[z269,z7,z131,z4,z5,z6]),(0,[z1,z7,z336,z4,z5,z6]),(0,[z1,z7,z3,z4,z5,z996]),(0,[z1,z7,z3,z997,z5,z6]),(0,[z31,z468,z7,z4,z5,z6]),(0,[z1,z7,z3,z4,z95,z6])],[(0,[z1,z7,z3,z4,z998,z6]),(0,[z17,z7,z357,z4,z5,z6]),(0,[z1,z7,z999,z4,z5,z6]),(0,[z1,z7,z3,z4,z5,z1000]),(0,[z1,z7,z316,z63,z64,z5]),(0,[z1,z7,z106,z3,z724,z6])],[(0,[z31,z7,z3,z4,z5,z277]),(0,[z0,z1,z3,z486,z5,z6]),(0,[z1,z7,z1001,z3,z5,z6]),(0,[z1,z3,z4,z5,z6,z1002]),(0,[z1,z3,z15,z4,z5,z197])],[(0,[z7,z3,z4,z5,z6,z122]),(0,[z1,z9,z20,z10,z5,z6]),(0,[z1,z7,z3,z1003,z5,z6]),(0,[z850,z7,z3,z4,z5,z6])],[(0,[z350,z7,z3,z4,z5,z6]),(0,[z1,z3,z4,z1004,z5,z6]),(0,[z1,z7,z3,z724,z6,z171]),(0,[z1,z330,z3,z59,z5,z6])],[(0,[z1,z7,z257,z30,z4,z6])],[(0,[z1,z835,z3,z4,z5,z6]),(0,[z1,z7,z3,z1005,z4,z5]),(0,[z0,z29,z3,z11,z5,z6]),(0,[z1,z7,z3,z59,z318,z6]),(0,[z1,z14,z3,z36,z5,z6]),(0,[z3,z15,z4,z5,z6,z122])]],
   [[(0,[z1,z7,z3,z4,z5,z1006]),(0,[z7,z3,z4,z5,z6,z1007]),(0,[z55,z1,z3,z4,z767,z5])],[(0,[z1,z7,z1008,z3,z4,z5]),(0,[z79,z0,z1,z3,z59,z6]),(0,[z69,z7,z3,z80,z4,z6]),(0,[z0,z1,z243,z3,z4,z5]),(0,[z1,z3,z501,z15,z5,z6]),(0,[z1,z3,z233,z15,z4,z5]),(0,[z83,z243,z7,z3,z4,z5]),(0,[z1,z709,z7,z3,z4,z26])],[(0,[z1,z7,z3,z1009,z5,z6]),(1,[z7,z728,z4,z5,z6]),(0,[z0,z1,z62,z3,z5,z6]),(0,[z0,z1,z30,z4,z5,z6]),(0,[z1,z7,z3,z955,z4,z5]),(0,[z1,z7,z3,z59,z4,z343]),(0,[z1,z1010,z3,z4,z5,z6]),(0,[z1,z3,z226,z5,z263,z186])],[(0,[z1,z7,z3,z61,z5,z6]),(0,[z1,z7,z1011,z4,z5,z6]),(0,[z1012,z1,z3,z4,z5,z6]),(0,[z1,z7,z3,z1013,z5,z6]),(1,[z1,z7,z4,z6,z763])],[(0,[z1,z3,z4,z1014,z5,z6])],[(0,[z1,z7,z1015,z4,z5,z6]),(0,[z1,z7,z1016,z3,z4,z5]),(0,[z68,z7,z3,z4,z115,z438]),(0,[z0,z1,z3,z226,z5,z26]),(0,[z7,z3,z4,z5,z6,z1017])],[(0,[z29,z3,z15,z11,z5,z6])],[(0,[z1,z7,z3,z1018,z5,z6]),(0,[z0,z1,z28,z3,z4,z5]),(0,[z1,z7,z3,z4,z5,z1019]),(0,[z7,z131,z728,z4,z5,z6]),(0,[z1,z7,z3,z4,z5,z1020]),(0,[z1,z9,z880,z4,z5,z6]),(0,[z0,z1,z3,z673,z5,z6]),(0,[z1,z7,z3,z4,z5,z1021])]],
   [[(0,[z60,z835,z3,z4,z5,z6]),(0,[z1,z7,z1022,z3,z4,z5]),(0,[z79,z7,z3,z4,z12,z6]),(0,[z0,z1,z3,z678,z5,z6]),(0,[z0,z1,z3,z676,z5,z6]),(0,[z0,z1,z3,z341,z5,z6]),(0,[z1,z7,z4,z1023,z5,z6]),(0,[z1,z1024,z3,z4,z5,z6]),(0,[z1025,z1,z7,z3,z5,z6])],[(0,[z1,z1026,z7,z3,z4,z5]),(0,[z0,z68,z3,z4,z115,z6]),(0,[z3,z80,z15,z4,z5,z6]),(0,[z1,z7,z3,z1027,z4,z6]),(0,[z0,z1,z3,z4,z5,z841]),(0,[z1,z1028,z3,z4,z5,z6])],[(0,[z1,z7,z3,z4,z5,z1029]),(0,[z0,z1,z147,z3,z4,z6]),(0,[z350,z7,z21,z3,z4,z6]),(0,[z0,z1,z3,z679,z5,z6]),(0,[z1,z3,z4,z5,z6,z1030])],[(0,[z1,z7,z3,z4,z5,z1031]),(0,[z1,z7,z3,z1032,z5,z6]),(0,[z1,z7,z3,z113,z4,z5]),(0,[z1,z1033,z3,z4,z5,z6]),(0,[z0,z1,z313,z3,z5,z6]),(0,[z0,z1,z3,z5,z6,z683]),(0,[z0,z1,z325,z3,z5,z6]),(0,[z7,z3,z4,z1034,z5,z6]),(0,[z1,z1035,z3,z4,z5,z6]),(0,[z1,z1036,z7,z3,z5,z6]),(0,[z367,z1,z25,z3,z94,z5])],[(0,[z1,z3,z15,z4,z5,z438]),(0,[z1,z7,z3,z1037,z5,z6]),(0,[z0,z1,z34,z144,z5,z6]),(0,[z1,z237,z3,z4,z44,z564]),(0,[z1,z7,z1038,z3,z4,z5])],[(0,[z1,z7,z3,z1039,z4,z6]),(0,[z1,z7,z3,z4,z1040,z6]),(0,[z1,z237,z3,z4,z743,z6]),(0,[z1,z7,z63,z761,z5,z6])],[(0,[z7,z3,z80,z4,z5,z6]),(0,[z1,z1041,z3,z4,z5,z6]),(0,[z208,z3,z15,z4,z5,z6])],[(0,[z449,z7,z3,z11,z5,z6]),(0,[z1042,z1,z3,z4,z5,z6]),(0,[z929,z1,z7,z3,z4,z6]),(0,[z1,z103,z3,z94,z5,z6])]],
   [[(0,[z835,z90,z3,z4,z5,z6]),(0,[z1,z69,z362,z7,z3,z6])],[(0,[z1,z7,z3,z4,z5,z1043]),(0,[z0,z1,z3,z542,z5,z6]),(0,[z350,z7,z183,z3,z4,z5]),(0,[z0,z1,z3,z59,z319,z6]),(0,[z1,z3,z15,z4,z1044,z6]),(1,[z1,z3,z4,z767,z5]),(0,[z3,z311,z4,z271,z5,z6]),(0,[z1,z1045,z3,z4,z5,z6])],[(0,[z7,z3,z4,z333,z5,z6]),(0,[z1,z162,z468,z7,z4,z5]),(0,[z0,z1,z684,z3,z5,z6]),(0,[z1,z1046,z3,z4,z5,z6]),(0,[z7,z3,z1047,z4,z5,z6])],[(0,[z1,z1048,z3,z4,z5,z6]),(0,[z1,z7,z3,z4,z582,z26])],[(0,[z1,z7,z3,z4,z5,z1049]),(0,[z1,z7,z3,z4,z5,z1050]),(0,[z0,z3,z4,z5,z6,z122]),(0,[z0,z1,z3,z8,z5,z6]),(0,[z148,z1,z7,z4,z6,z763]),(0,[z1,z7,z106,z3,z46,z343])],[(0,[z1,z7,z800,z3,z4,z6]),(0,[z1,z307,z107,z4,z5,z6]),(0,[z3,z15,z4,z333,z5,z6]),(0,[z45,z1,z34,z144,z5,z6]),(0,[z1,z1051,z7,z3,z5,z6]),(0,[z1,z7,z3,z552,z4,z6]),(0,[z1,z7,z3,z4,z724,z6])],[(0,[z0,z1,z63,z270,z5,z6]),(0,[z7,z3,z1052,z4,z5,z6]),(0,[z765,z3,z15,z4,z5,z6]),(1,[z1,z7,z3,z724,z6])],[(0,[z0,z1,z7,z336,z5,z6]),(0,[z1,z7,z3,z1053,z4,z5]),(0,[z1,z7,z3,z4,z620,z26]),(0,[z7,z3,z4,z1054,z5,z6])]],
   [[(0,[z473,z1,z3,z4,z5,z6]),(0,[z1,z468,z15,z4,z5,z6]),(0,[z350,z7,z20,z3,z5,z6]),(0,[z1,z7,z21,z3,z4,z6]),(0,[z1,z7,z183,z21,z3,z4]),(0,[z0,z1,z357,z3,z5,z6]),(0,[z0,z1,z65,z4,z57,z6]),(0,[z1,z3,z4,z52,z743,z6]),(0,[z1055,z1,z3,z4,z5,z6]),(0,[z208,z1,z110,z7,z4,z5])],[(0,[z17,z7,z28,z4,z5,z6]),(0,[z1,z9,z20,z3,z5,z6]),(0,[z1,z21,z3,z15,z4,z6]),(0,[z1,z7,z3,z4,z5,z197]),(0,[z7,z63,z271,z64,z5,z6]),(0,[z1,z7,z3,z226,z644,z5])],[(0,[z0,z1,z363,z3,z5,z6]),(0,[z1,z7,z3,z4,z1056,z6]),(0,[z1,z69,z9,z10,z4,z6]),(0,[z1,z189,z3,z15,z4,z5]),(0,[z1,z3,z501,z52,z5,z6])],[(0,[z1,z3,z344,z27,z5,z6]),(0,[z2,z835,z3,z4,z5,z6]),(0,[z17,z1,z7,z28,z4,z5]),(0,[z17,z31,z110,z7,z4,z5]),(0,[z1057,z7,z3,z4,z5,z6]),(0,[z114,z1,z709,z7,z3,z4])],[(0,[z1,z7,z3,z4,z1058,z6]),(0,[z0,z1,z3,z11,z5,z6]),(0,[z1,z3,z4,z1059,z5,z6])],[(0,[z0,z1,z3,z573,z5,z6]),(0,[z1,z3,z15,z4,z5,z564]),(0,[z7,z3,z4,z5,z6,z1060])],[(0,[z0,z1,z3,z27,z5,z6]),(0,[z0,z1,z662,z3,z5,z6]),(0,[z0,z1,z3,z574,z5,z6]),(0,[z1,z3,z109,z15,z4,z5]),(0,[z1,z7,z3,z544,z4,z26])],[(0,[z0,z1,z34,z3,z5,z6]),(0,[z0,z1,z3,z535,z5,z6])]],
   [[(0,[z1061,z1,z3,z4,z5,z6]),(0,[z1,z7,z3,z4,z1062,z6]),(0,[z1,z3,z15,z4,z5,z1063]),(0,[z1,z1064,z3,z4,z5,z6]),(0,[z1,z3,z552,z4,z36,z6])],[(0,[z1,z7,z3,z4,z1065,z5]),(0,[z1,z7,z3,z4,z425,z26]),(0,[z1,z3,z15,z23,z5,z6]),(0,[z1,z7,z3,z4,z1066,z5]),(0,[z1,z3,z4,z47,z5,z343]),(0,[z1,z709,z7,z3,z4,z98])],[(0,[z0,z1,z3,z233,z4,z5]),(0,[z1,z34,z7,z302,z5,z6]),(0,[z1,z7,z3,z1067,z5,z6])],[(0,[z0,z1,z692,z3,z5,z6]),(0,[z1,z7,z3,z4,z1068,z6]),(0,[z1,z7,z3,z226,z4,z53]),(0,[z1,z7,z3,z4,z911,z5]),(0,[z1,z7,z3,z4,z5,z1069]),(0,[z1,z7,z3,z1070,z4,z6]),(0,[z1,z316,z3,z15,z4,z5])],[(0,[z1,z7,z3,z1071,z5,z6]),(0,[z29,z7,z3,z11,z5,z6]),(0,[z1,z7,z3,z4,z5,z1072]),(0,[z0,z208,z3,z4,z5,z6]),(0,[z1,z43,z3,z4,z52,z6]),(0,[z1073,z7,z3,z4,z5,z6])],[(0,[z1,z1074,z3,z4,z5,z6]),(0,[z1,z110,z7,z4,z5,z750]),(0,[z1,z7,z3,z4,z98,z26])],[(0,[z1,z7,z3,z257,z4,z6]),(0,[z1,z7,z595,z147,z3,z4]),(0,[z1,z3,z15,z4,z53,z6]),(0,[z0,z3,z80,z4,z5,z6]),(0,[z521,z0,z1,z3,z5,z6]),(0,[z1,z3,z226,z15,z5,z186]),(0,[z7,z3,z4,z5,z6,z1075]),(0,[z1,z34,z7,z761,z5,z6])],[(0,[z1,z7,z3,z1076,z5,z6]),(0,[z17,z7,z537,z4,z5,z6]),(0,[z1,z7,z3,z4,z5,z1077]),(0,[z1,z92,z880,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z890])]],
   [[(0,[z7,z28,z131,z3,z4,z5]),(0,[z1,z7,z25,z3,z4,z53])],[(0,[z1,z7,z336,z147,z4,z6]),(0,[z1,z34,z7,z144,z5,z6]),(0,[z99,z7,z63,z4,z5,z6]),(0,[z1,z7,z3,z4,z1078,z6])],[(0,[z1,z7,z3,z4,z5,z438]),(0,[z0,z3,z4,z333,z5,z6]),(0,[z0,z1,z3,z94,z95,z6]),(0,[z1,z7,z3,z4,z5,z1079]),(0,[z1,z7,z1080,z3,z4,z5])],[(0,[z89,z589,z3,z4,z5,z6]),(0,[z1,z7,z3,z4,z5,z1081]),(0,[z7,z3,z4,z711,z5,z6]),(0,[z1,z880,z3,z4,z5,z6]),(0,[z1,z7,z3,z4,z767,z5])],[(0,[z173,z2,z3,z4,z5,z6]),(0,[z208,z7,z3,z4,z5,z6]),(0,[z1,z7,z3,z4,z5,z1082]),(0,[z1,z7,z3,z4,z1083,z6]),(0,[z790,z7,z3,z4,z5,z6]),(0,[z1,z14,z7,z3,z233,z5]),(0,[z1,z3,z54,z56,z5,z6]),(0,[z1,z1084,z3,z4,z5,z6])],[(0,[z1,z7,z3,z4,z5,z1085]),(0,[z1,z7,z4,z1086,z5,z6]),(0,[z1,z3,z15,z4,z42,z6]),(0,[z7,z3,z4,z1087,z5,z6]),(0,[z1,z7,z63,z198,z64,z6]),(0,[z1,z7,z106,z3,z72,z6])],[(0,[z1,z7,z3,z1088,z5,z6]),(0,[z1,z7,z3,z4,z1089,z6]),(0,[z1,z3,z1090,z4,z5,z6]),(0,[z0,z3,z1052,z4,z5,z6]),(0,[z0,z1,z3,z299,z5,z6]),(0,[z1091,z1,z3,z4,z5,z6])],[(0,[z17,z7,z445,z4,z5,z6]),(0,[z1,z7,z3,z4,z1092,z6]),(0,[z1,z3,z4,z1093,z5,z6]),(0,[z1,z7,z3,z4,z1044,z6]),(0,[z99,z3,z15,z4,z5,z6]),(0,[z1,z103,z3,z226,z5,z6])]],
   [[(0,[z1,z1094,z3,z4,z5,z6]),(0,[z1,z7,z3,z1095,z4,z6]),(0,[z1,z3,z46,z777,z5,z6]),(0,[z1,z7,z3,z54,z5,z26])],[(0,[z1,z7,z1096,z3,z4,z6]),(0,[z0,z1,z3,z113,z5,z6]),(0,[z1,z7,z1097,z4,z5,z6]),(0,[z1,z9,z21,z10,z4,z6]),(0,[z7,z65,z4,z57,z333,z6]),(0,[z208,z110,z7,z3,z4,z5]),(0,[z1,z7,z3,z724,z5,z6])],[(0,[z0,z269,z131,z4,z5,z6]),(0,[z1,z7,z3,z1098,z4,z6]),(0,[z338,z0,z1,z3,z5,z6]),(0,[z1,z348,z3,z4,z5,z203]),(0,[z309,z3,z128,z4,z5,z6])],[(0,[z1,z7,z3,z4,z1099,z6]),(0,[z1,z7,z3,z4,z5,z707]),(0,[z0,z1,z912,z4,z5,z6]),(0,[z0,z1,z3,z138,z5,z6]),(0,[z1,z145,z3,z4,z56,z5]),(0,[z83,z7,z65,z4,z57,z6])],[(0,[z1,z1100,z7,z3,z4,z6]),(0,[z0,z1,z316,z3,z4,z5]),(0,[z1,z3,z168,z4,z6,z280]),(0,[z1,z1101,z3,z4,z5,z6])],[(0,[z1,z7,z3,z4,z5,z1102]),(0,[z0,z298,z1,z3,z5,z6]),(0,[z55,z1,z3,z4,z5,z267]),(0,[z83,z3,z15,z4,z5,z6]),(0,[z1,z3,z54,z15,z5,z6])],[(0,[z0,z1,z3,z630,z5,z6]),(0,[z1,z348,z3,z4,z5,z117]),(0,[z1,z3,z109,z311,z4,z5])],[(0,[z1,z7,z144,z588,z5,z6]),(0,[z7,z131,z4,z19,z5,z6]),(0,[z1,z7,z595,z3,z4,z5]),(0,[z0,z1,z362,z3,z5,z6]),(0,[z1,z7,z1103,z3,z4,z5]),(0,[z0,z1,z3,z226,z5,z203])]],
   [[(0,[z1,z7,z4,z484,z5,z6]),(0,[z1,z30,z344,z4,z5,z6]),(0,[z1,z9,z183,z10,z4,z5]),(0,[z1,z7,z3,z1104,z5,z6]),(0,[z83,z0,z3,z4,z5,z6]),(0,[z148,z1,z7,z592,z4,z6]),(0,[z367,z1,z3,z552,z4,z6])],[(0,[z1,z595,z3,z344,z4,z5]),(0,[z1,z92,z20,z3,z5,z6]),(0,[z1,z3,z15,z5,z6,z528]),(0,[z1,z7,z3,z109,z4,z5])],[(0,[z1,z7,z3,z4,z53,z32]),(0,[z1,z880,z10,z4,z5,z6]),(0,[z0,z1,z3,z235,z5,z6]),(0,[z1,z7,z144,z761,z5,z6]),(0,[z1,z1105,z3,z4,z5,z6])],[(0,[z0,z1,z3,z656,z5,z6]),(0,[z1,z7,z3,z4,z5,z564]),(0,[z1,z218,z3,z4,z5,z117]),(0,[z1,z316,z3,z311,z4,z5]),(0,[z1,z1106,z3,z4,z5,z6]),(0,[z7,z3,z1107,z4,z5,z6])],[(0,[z1,z7,z3,z4,z1108,z6]),(0,[z1,z3,z257,z344,z4,z6]),(0,[z1,z7,z336,z113,z4,z5]),(0,[z1,z7,z3,z1109,z5,z6]),(0,[z0,z1,z3,z94,z5,z6]),(0,[z442,z1,z3,z4,z319,z6]),(0,[z0,z1,z3,z286,z5,z6]),(0,[z1,z7,z133,z3,z109,z4])],[(0,[z1,z1110,z7,z3,z4,z6]),(0,[z386,z51,z3,z4,z5,z6]),(0,[z1,z3,z4,z5,z6,z170]),(0,[z1,z237,z643,z3,z4,z6])],[(0,[z68,z7,z3,z4,z115,z137]),(0,[z1,z362,z35,z3,z5,z6]),(0,[z1,z7,z3,z4,z5,z1063]),(0,[z0,z1,z3,z616,z5,z6]),(0,[z1,z7,z3,z4,z5,z1111])],[(0,[z1,z7,z3,z1112,z5,z6]),(0,[z1,z3,z4,z5,z6,z1113]),(0,[z1,z7,z3,z4,z5,z1114]),(0,[z0,z1,z482,z3,z5,z6]),(0,[z1,z43,z3,z4,z319,z6]),(0,[z1,z7,z106,z3,z46,z6])]],
   [[(0,[z0,z1,z3,z195,z5,z6]),(0,[z1115,z1,z3,z4,z5,z6]),(0,[z1,z3,z4,z805,z5,z6]),(0,[z74,z1,z468,z7,z4,z5]),(0,[z1,z7,z3,z4,z1116,z6]),(0,[z0,z1,z3,z398,z5,z6]),(0,[z1,z3,z59,z6,z170,z171])],[(0,[z1,z1117,z7,z3,z5,z6]),(0,[z1,z3,z4,z5,z6,z1118]),(0,[z1119,z1,z3,z4,z5,z6]),(0,[z1120,z1,z3,z4,z5,z6]),(1,[z208,z110,z7,z4,z5])],[(0,[z1,z7,z48,z3,z4,z5]),(0,[z7,z336,z40,z4,z5,z6]),(0,[z395,z7,z3,z4,z5,z32]),(0,[z1,z7,z189,z20,z3,z5]),(0,[z1,z3,z535,z54,z5,z6])],[(0,[z1121,z7,z3,z4,z5,z6]),(0,[z1,z7,z882,z4,z5,z6]),(0,[z1,z3,z716,z81,z5,z6])],[(0,[z1,z7,z3,z4,z5,z1122]),(0,[z473,z1,z595,z3,z4,z5]),(0,[z1,z7,z3,z4,z53,z6]),(0,[z99,z7,z133,z3,z4,z6]),(0,[z1,z7,z65,z499,z4,z6]),(0,[z1,z7,z4,z1123,z5,z6])],[(0,[z1,z50,z3,z11,z5,z6]),(0,[z1,z3,z15,z4,z5,z137]),(0,[z68,z7,z3,z398,z4,z6]),(0,[z1,z3,z1124,z4,z5,z6]),(0,[z1,z7,z25,z3,z725,z5])],[(0,[z1,z48,z3,z15,z4,z5]),(0,[z1,z3,z4,z5,z6,z1125]),(0,[z1,z7,z3,z4,z5,z1126]),(0,[z79,z7,z3,z4,z740,z6]),(0,[z1,z69,z7,z3,z4,z6]),(0,[z222,z173,z3,z4,z5,z6])],[(0,[z0,z1,z3,z206,z5,z6]),(0,[z1,z3,z552,z15,z4,z6])]],
   [[(0,[z31,z468,z7,z3,z4,z5]),(0,[z1,z7,z3,z1127,z5,z6]),(0,[z350,z362,z7,z3,z5,z6]),(0,[z1,z7,z25,z3,z135,z5]),(0,[z1,z7,z25,z3,z552,z94])],[(0,[z1,z110,z7,z4,z5,z277]),(0,[z473,z1,z336,z4,z5,z6]),(0,[z1,z3,z4,z1128,z5,z6]),(0,[z0,z1,z3,z226,z5,z186]),(0,[z99,z7,z316,z3,z4,z5])],[(0,[z1,z7,z3,z4,z5,z1129]),(0,[z1,z7,z3,z4,z740,z6]),(0,[z1,z7,z1130,z3,z5,z6]),(0,[z1,z7,z3,z4,z5,z1131]),(0,[z0,z1,z3,z547,z5,z6])],[(0,[z1,z7,z3,z4,z42,z6]),(0,[z0,z1,z3,z675,z5,z6]),(0,[z1,z7,z3,z329,z5,z6]),(0,[z7,z3,z1132,z4,z5,z6])],[(0,[z89,z835,z3,z4,z5,z6]),(0,[z1,z7,z3,z4,z1133,z6]),(0,[z1,z14,z7,z336,z5,z6]),(0,[z1,z7,z3,z1134,z4,z6]),(0,[z0,z1,z183,z3,z4,z5]),(0,[z1,z3,z4,z47,z5,z6]),(0,[z1135,z7,z3,z4,z5,z6]),(0,[z83,z7,z3,z4,z5,z224])],[(1,[z0,z1,z336,z5,z6]),(0,[z0,z1,z336,z11,z5,z6])],[(0,[z1,z7,z3,z4,z5,z1136]),(0,[z17,z7,z4,z525,z5,z6]),(0,[z1,z1137,z3,z4,z5,z6]),(0,[z0,z1,z3,z59,z6,z171]),(0,[z1,z103,z3,z4,z5,z6]),(0,[z1,z1138,z3,z4,z5,z6])],[(0,[z1,z7,z3,z1139,z5,z6]),(0,[z1,z7,z3,z4,z1140,z6]),(0,[z0,z148,z1,z4,z6,z58]),(0,[z1,z7,z3,z46,z236,z6])]],
   [[(0,[z0,z1,z3,z688,z5,z6]),(0,[z74,z3,z15,z4,z5,z116]),(0,[z0,z1,z3,z501,z5,z6]),(0,[z0,z1,z3,z5,z231,z6]),(0,[z0,z1,z3,z4,z5,z343]),(0,[z0,z1,z238,z3,z5,z6]),(0,[z0,z1,z3,z47,z5,z6]),(0,[z1,z3,z15,z4,z5,z746]),(0,[z1141,z7,z3,z4,z5,z6])],[(0,[z1,z3,z1142,z4,z5,z6]),(1,[z1,z3,z4,z743,z6]),(0,[z1,z7,z3,z4,z5,z1143])],[(0,[z1,z34,z144,z15,z5,z6])],[(0,[z1,z595,z3,z15,z4,z5]),(0,[z31,z7,z4,z484,z5,z32]),(0,[z74,z0,z3,z4,z5,z116]),(0,[z0,z1,z20,z3,z5,z6]),(0,[z1,z35,z3,z4,z5,z6]),(0,[z1,z69,z3,z15,z4,z6]),(0,[z1,z7,z3,z4,z1144,z6]),(0,[z1,z43,z3,z4,z743,z6])],[(0,[z1,z7,z3,z1145,z4,z6]),(0,[z17,z7,z48,z192,z4,z5]),(0,[z1,z7,z3,z4,z5,z1146]),(0,[z1,z3,z4,z152,z5,z117]),(0,[z1,z3,z15,z5,z6,z590]),(0,[z1,z34,z35,z144,z5,z6])],[(0,[z29,z7,z336,z11,z5,z6]),(0,[z0,z1,z3,z480,z5,z6])],[(0,[z1,z7,z1147,z4,z5,z6]),(0,[z1,z3,z257,z15,z4,z6]),(0,[z1,z362,z7,z3,z5,z6]),(0,[z1,z110,z7,z254,z4,z5]),(0,[z99,z7,z144,z4,z5,z6]),(0,[z1148,z7,z3,z4,z5,z6])],[(0,[z1,z14,z7,z3,z113,z5]),(0,[z1,z7,z336,z257,z4,z6]),(0,[z1,z7,z3,z4,z5,z1149]),(0,[z7,z3,z1150,z4,z5,z6]),(0,[z1,z1151,z3,z4,z5,z6])]]]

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
theorem pb0 : chunkB SB 1 ((bkA.flatten.flatten.drop 0).take 517) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb1 : chunkB SB 1 ((bkA.flatten.flatten.drop 517).take 524) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb2 : chunkB SB 1 ((bkA.flatten.flatten.drop 1041).take 193) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pbend : ((bkA.flatten.flatten.drop 1234)).isEmpty = true := by
  decide +kernel

theorem windowsB : windowsG (chunkB SB 1) bkA.flatten.flatten 0 [517, 524, 193] = true :=
  windowsG_cons pb0 (windowsG_cons pb1 (windowsG_cons pb2 (windowsG_nil pbend)))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc0 : chunkOK 5 ((bkB.flatten.drop 0).take 87).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc1 : chunkOK 5 ((bkB.flatten.drop 87).take 88).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc2 : chunkOK 5 ((bkB.flatten.drop 175).take 81).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pcend : ((bkB.flatten.drop 256)).isEmpty = true := by
  decide +kernel

theorem windowsC : windowsF 5 bkB.flatten 0 [87, 88, 81] = true :=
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

end PEqualNP.Outside.L_meta_84771

theorem PEqualNP.Outside.L_meta_84771 :
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3939035328 * 2 ^ 32 + 3938484224) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3939035328 * 2 ^ 32 + 3938484224) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_84771.solve