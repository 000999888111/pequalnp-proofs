import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_84415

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
  Nat.testBit (3903383688 * 2 ^ 32 + 3901261960) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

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
  [(0x000053a0ea83aaaa#64 ++ 0x000029d07541d555#64 ++ 0xeff8ffe1ff87ffff#64 ++ 0xf7fc7ff0ffc3ffff#64 : BitVec 256),
   (0x0023284e15385554#64 ++ 0x001194270a9c2aaa#64 ++ 0x77ff387e1ff87ffe#64 ++ 0xbbff9c3f0ffc3fff#64 : BitVec 256),
   (0x521d8d97665d9998#64 ++ 0xa90ec6cbb32ecccc#64 ++ 0xd93fcf9fe67f9999#64 ++ 0xec9fe7cff33fcccc#64 : BitVec 256),
   (0xc95ef01bb86ee1e0#64 ++ 0x64af780ddc3770f0#64 ++ 0x9dbff01ff87fe1e0#64 ++ 0xcedff80ffc3ff0f0#64 : BitVec 256),
   (0x38effee000777e00#64 ++ 0x1c77ff70003bbf00#64 ++ 0x1e2fffe0007ffe01#64 ++ 0x0f17fff0003fff00#64 : BitVec 256),
   (0x07f7ff7ddf800000#64 ++ 0x03fbffbeefc00000#64 ++ 0xe037ffffff800001#64 ++ 0xf01bffffffc00000#64 : BitVec 256)]

def witness : Circuit :=
  ⟨[⟨.and, [0, 1]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [8, 3]⟩, ⟨.and, [7, 2]⟩, ⟨.and, [10, 9]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [12, 5]⟩, ⟨.and, [11, 13]⟩, ⟨.or, [6, 14]⟩], 15⟩

def mkw (a b c d : BitVec 64) : W := a ++ b ++ c ++ d

def z0 : W := mkw 0x000053a0ea83aaaa 0x000029d07541d555 0xeff8ffe1ff87ffff 0xf7fc7ff0ffc3ffff

def z1 : W := mkw 0x0023284e15385554 0x001194270a9c2aaa 0x77ff387e1ff87ffe 0xbbff9c3f0ffc3fff

def z2 : W := mkw 0x02158d1546000000 0x010ac68aa3000000 0xc037cf9fe6000001 0xe01be7cff3000000

def z3 : W := mkw 0x38effee000777e00 0x1c77ff70003bbf00 0x1e2fffe0007ffe01 0x0f17fff0003fff00

def z4 : W := mkw 0x521d8d97665d9998 0xa90ec6cbb32ecccc 0xd93fcf9fe67f9999 0xec9fe7cff33fcccc

def z5 : W := mkw 0xc95ea01b306cc1c0 0x64af500d983660e0 0x993fc01fe07f8180 0xcc9fe00ff03fc0c0

def z6 : W := mkw 0x00000082200babfe 0x000000411005d5ff 0x0fc800000007fffe 0x07e400000003ffff

def z7 : W := mkw 0xc95ef01bb86ee1e0 0x64af780ddc3770f0 0x9dbff01ff87fe1e0 0xcedff80ffc3ff0f0

def z8 : W := mkw 0x07f7ff7ddf800000 0x03fbffbeefc00000 0xe037ffffff800001 0xf01bffffffc00000

def z9 : W := mkw 0x523ea5d97365cccc 0xa91f52ecb9b2e666 0xaec0f7e1f987e667 0x57607bf0fcc3f333

def z10 : W := mkw 0x4710011fff888198 0xa388008fffc440cc 0xe110001fff800198 0xf088000fffc000cc

def z11 : W := mkw 0x0000018062018888 0x000000c03100c444 0xc938cf81e6079999 0xe49c67c0f303cccc

def z12 : W := mkw 0x42100117ee8881ba 0xa108008bf74440dd 0xe1d0001fff8001fe 0xf0e8000fffc000ff

def z13 : W := mkw 0x521ddfb7eedfbbba 0xa90eefdbf76fdddd 0xffffffffffffffff 0xffffffffffffffff

def z14 : W := mkw 0x38effee000777e00 0x1c77ff70003bbf00 0x1807c780007f8001 0x0c03e3c0003fc000

def z15 : W := mkw 0xc95ef01bb86ee1e0 0x64af780ddc3770f0 0x9807c01fe07f8000 0x4c03e00ff03fc000

def z16 : W := mkw 0x000052a088832a22 0x0000295044419511 0x2ee8ffe01987fe67 0x17747ff00cc3ff33

def z17 : W := mkw 0x38efffe0eaf7feaa 0x1c77fff0757bff55 0xffffffe1ffffffff 0xfffffff0ffffffff

def z18 : W := mkw 0x3fffff7ddff45400 0x1fffffbeeffa2a00 0xf037fffffff80001 0xf81bfffffffc0000

def z19 : W := mkw 0x401c8013204c8180 0x200e4009902640c0 0x993fc01fe07f8180 0xcc9fe00ff03fc0c0

def z20 : W := mkw 0x100d8c8000551800 0x0806c640002a8c00 0x182fcf80007f9801 0x0c17e7c0003fcc00

def z21 : W := mkw 0x38eb7ee000777e00 0x1c75bf70003bbf00 0x1e083fe0007ffe01 0x0f041ff0003fff00

def z22 : W := mkw 0x50080082205d9998 0xa8040041102ecccc 0x19080000007f9998 0x0c840000003fcccc

def z23 : W := mkw 0xc95ef01bb86ee1f8 0xe4af780ddc3770fc 0x9dbff01ff87fe1f8 0xcedff80ffc3ff0fc

def z24 : W := mkw 0x0156f01998000000 0x00ab780ccc000000 0x8037f01ff8000000 0xc01bf80ffc000000

def z25 : W := mkw 0x421d8d17664c8180 0x210ec68bb32640c0 0xd93fcf9fe67f8181 0xec9fe7cff33fc0c0

def z26 : W := mkw 0x401cd013204ea180 0x200e6809902750c0 0x9d3ff01fe07fe180 0xce9ff80ff03ff0c0

def z27 : W := mkw 0x38efac4000745400 0x1c77d620003a2a00 0x1007000000780000 0x08038000003c0000

def z28 : W := mkw 0x28e2726811226644 0x1471393408913322 0x26c0306019806666 0x136018300cc03333

def z29 : W := mkw 0x0210011546000000 0x0108008aa3000000 0xc010001fe6000000 0xe008000ff3000000

def z30 : W := mkw 0x121d8d9546551800 0x090ec6caa32a8c00 0xd83fcf9fe67f9801 0xec1fe7cff33fcc00

def z31 : W := mkw 0x7a1d8d97667fff98 0xbd0ec6cbb33fffcc 0xdf3fcf9fe67fff99 0xef9fe7cff33fffcc

def z32 : W := mkw 0x07ffff7ddfc40000 0x03ffffbeefe20000 0xf83fffffffff8001 0xfc1fffffffffc000

def z33 : W := mkw 0x00000082203bfffe 0x00000041101dffff 0x1fc80000007ffffe 0x0fe40000003fffff

def z34 : W := mkw 0x07f7ff7ddf901414 0x03fbffbeefc80a0a 0xe037ffffff800001 0xf01bffffffc00000

def z35 : W := mkw 0x38effe6000767600 0x1c77ff30003b3b00 0x1607306000786600 0x0b039830003c3300

def z36 : W := mkw 0x0237ad5d57000000 0x011bd6aeab800000 0xe037ffffff800001 0xf01bffffffc00000

def z37 : W := mkw 0x12210dc447111c1c 0x891086e223888e0e 0x62400fe007801e1f 0x312007f003c00f0f

def z38 : W := mkw 0x523fac5f157c5554 0xa91fd62f8abe2aaa 0x1007001e00780000 0x0803800f003c0000

def z39 : W := mkw 0x523faddf777ddddc 0xa91fd6efbbbeeeee 0xffffffffffffffff 0xffffffffffffffff

def z40 : W := mkw 0x07f7ff7ddf800202 0x03fbffbeefc00101 0xe277ffffff800607 0xf13bffffffc00303

def z41 : W := mkw 0xc95ea3bb52ed4b4a 0x64af51dda976a5a5 0x72470ffe07f81e1f 0x392387ff03fc0f0f

def z42 : W := mkw 0xc95cd3b1eac7aaaa 0x64ae69d8f563d555 0x8800c781e0078001 0x440063c0f003c000

def z43 : W := mkw 0x521c8593625d9998 0xa90e42c9b12ecccc 0x9908c781e07f9999 0x4c8463c0f03fcccc

def z44 : W := mkw 0xf9ffac5f157c5554 0x7cffd62f8abe2aaa 0x1007001e00780000 0x0803800f003c0000

def z45 : W := mkw 0x0001098666199998 0x000084c3330ccccc 0xd93fcf9fe67f9999 0xec9fe7cff33fcccc

def z46 : W := mkw 0x0023284e15181110 0x001194270a8c0888 0x77ff387e1ff87ffe 0xbbff9c3f0ffc3fff

def z47 : W := mkw 0x00005180ea03a8a8 0x000028c07501d454 0xeff8ffe1ff87ffff 0xf7fc7ff0ffc3ffff

def z48 : W := mkw 0x38cef6a000676a00 0x1c677b500033b500 0x1c2ff780007fe001 0x0e17fbc0003ff000

def z49 : W := mkw 0x084ef2a000676a00 0x042779500033b500 0x1e2fffe0007ffe01 0x0f17fff0003fff00

def z50 : W := mkw 0xc8080082206febea 0x640400411037f5f5 0x1fc80000007ffffe 0x0fe40000003fffff

def z51 : W := mkw 0x0021084605181514 0x00108423028c0a8a 0x737f087e07f81f9e 0xb9bf843f03fc0fcf

def z52 : W := mkw 0x0710533ddf800000 0x0388299eefc00000 0xe030ffffff800001 0xf0187fffffc00000

def z53 : W := mkw 0x521d8fb766dd9b9a 0xa90ec7dbb36ecdcd 0xfb7fcfffe7ff9f9f 0xfdbfe7fff3ffcfcf

def z54 : W := mkw 0x8942700898226060 0x44a138044c113030 0x0480300018006060 0x024018000c003030

def z55 : W := mkw 0x38fffef100777e00 0x1c7fff78803bbf00 0x9e3fffffe07ffe01 0xcf1ffffff03fff00

def z56 : W := mkw 0x3ffffefd15777e00 0x1fffff7e8abbbf00 0x7e3ffffe1ffffe01 0xbf1fffff0fffff00

def z57 : W := mkw 0x0000522088822222 0x0000291044411111 0x26c0306019806666 0x136018300cc03333

def z58 : W := mkw 0xc97ff85fbd7ef5f4 0x64bffc2fdebf7afa 0xfffff87ffffffffe 0xfffffc3fffffffff

def z59 : W := mkw 0x00e7fe6000000000 0x0073ff3000000000 0x0027ffe000000001 0x0013fff000000000

def z60 : W := mkw 0x39fffef998777e00 0x1cffff7ccc3bbf00 0x9e3ffffff87ffe01 0xcf1ffffffc3fff00

def z61 : W := mkw 0x02f7ff7546000000 0x017bffbaa3000000 0xc037ffffe6000001 0xe01bfffff3000000

def z62 : W := mkw 0x28e2726000226600 0x1471393000113300 0x0600306000006600 0x0300183000003300

def z63 : W := mkw 0x102facc000755c00 0x0817d660003aae00 0x1e2fffe0007ffe01 0x0f17fff0003fff00

def z64 : W := mkw 0x3deffee899f77e00 0x1ef7ff744cfbbf00 0x3e2fffe019fffe01 0x1f17fff00cffff00

def z65 : W := mkw 0xc81c8013206ee1e0 0x640e4009903770f0 0x9dbfc01fe07fe1e0 0xcedfe00ff03ff0f0

def z66 : W := mkw 0x4010001320088180 0x20080009900440c0 0x8110001fe0000180 0xc088000ff00000c0

def z67 : W := mkw 0x0000000000000000 0x0000000000000000 0x67f838601f807ffe 0xb3fc1c300fc03fff

def z68 : W := mkw 0x0000010eff8881fe 0x000000877fc440ff 0xe1d0001fff8001fe 0xf0e8000fffc000ff

def z69 : W := mkw 0x00237beeffbbfffe 0x0011bdf77fddffff 0xffffffffffffffff 0xffffffffffffffff

def z70 : W := mkw 0x8de2726899a26060 0x46f139344cd13030 0x2480306019806060 0x124018300cc03030

def z71 : W := mkw 0x8ff7ff7ddfa26060 0x47fbffbeefd13030 0xe4b7ffffff806061 0xf25bffffffc03030

def z72 : W := mkw 0xb9effee898777e60 0x5cf7ff744c3bbf30 0x1eafffe0187ffe61 0x0f57fff00c3fff30

def z73 : W := mkw 0x3f18019ddff77e00 0x1f8c00ceeffbbf00 0xfe18001ffffffe00 0xff0c000fffffff00

def z74 : W := mkw 0xcb5ffd1ffe6ee1e0 0x65affe8fff3770f0 0xddbfff9ffe7fe1e1 0xeedfffcfff3ff0f0

def z75 : W := mkw 0x12010d8446111818 0x890086c223088c0c 0x40000f8006001819 0x200007c003000c0c

def z76 : W := mkw 0x38efacc000755c00 0x1c77d660003aae00 0x182fcf80007f9801 0x0c17e7c0003fcc00

def z77 : W := mkw 0x4210011766088198 0xa108008bb30440cc 0xc110001fe6000198 0xe088000ff30000cc

def z78 : W := mkw 0x521d8d9f775d99dc 0xa90ec6cfbbaeccee 0xf9ffcf9fffff99ff 0xfcffe7cfffffccff

def z79 : W := mkw 0x401ea01b306cc1c0 0x200f500d983660e0 0x9dbff01ff87fe1e0 0xcedff80ffc3ff0f0

def z80 : W := mkw 0x895ef01998666060 0x44af780ccc333030 0x9cbff01ff87fe060 0xce5ff80ffc3ff030

def z81 : W := mkw 0x0157fc1998000000 0x00abfe0ccc000000 0x8037ff9ff8000001 0xc01bffcffc000000

def z82 : W := mkw 0x184ffc8000777800 0x0c27fe40003bbc00 0x1c2fff80007ff801 0x0e17ffc0003ffc00

def z83 : W := mkw 0x0022726899a26666 0x001139344cd13333 0x26c0306019806666 0x136018300cc03333

def z84 : W := mkw 0x38cd8c8000551800 0x1c66c640002a8c00 0x182fcf80007f9801 0x0c17e7c0003fcc00

def z85 : W := mkw 0x521dde378cde3332 0xa90eef1bc66f1999 0x36c7307e19f86666 0x1b63983f0cfc3333

def z86 : W := mkw 0x38effee000777e00 0x1c77ff70003bbf00 0x1fbfffe0187fffe1 0x8fdffff00c3ffff0

def z87 : W := mkw 0x05e2726899800000 0x02f139344cc00000 0x2000306019800000 0x100018300cc00000

def z88 : W := mkw 0x55ea72eab9dd9998 0xaaf539755ceecccc 0x3908306019ff9998 0x1c8418300cffcccc

def z89 : W := mkw 0xf9fffef100777e00 0x7cffff78803bbf00 0x1e2fffe0007ffe01 0x0f17fff0003fff00

def z90 : W := mkw 0x100ddc8000573800 0x0806ee40002b9c00 0x1c2fff80007ff801 0x0e17ffc0003ffc00

def z91 : W := mkw 0x095ef01998666000 0x04af780ccc333000 0x9c3ff01ff87fe000 0xce1ff80ffc3ff000

def z92 : W := mkw 0xcfffff7fffeee1e0 0x67ffffbffff770f0 0xfdbfffffffffe1e1 0xfedffffffffff0f0

def z93 : W := mkw 0x2de2726899a26600 0x16f139344cd13300 0x2600306019806600 0x130018300cc03300

def z94 : W := mkw 0x78080082207fff80 0x3c040041103fffc0 0x1f080000007fff80 0x0f840000003fffc0

def z95 : W := mkw 0x401c8193624d8988 0x200e40c9b126c4c4 0xd93fcf9fe67f9999 0xec9fe7cff33fcccc

def z96 : W := mkw 0x0000008020018888 0x000000401000c444 0x0908000000079998 0x048400000003cccc

def z97 : W := mkw 0x500853a2eadfbbba 0xa80429d1756fdddd 0xfff8ffe1ffffffff 0xfffc7ff0ffffffff

def z98 : W := mkw 0x07f7acdd3503aaaa 0x03fbd66e9a81d555 0x0fcf001e0007fffe 0x07e7800f0003ffff

def z99 : W := mkw 0xf8080082207fffe0 0x7c040041103ffff0 0x1f880000007fffe0 0x0fc40000003ffff0

def z100 : W := mkw 0x121d8d9546551818 0x890ec6caa32a8c0c 0xd83fcf9fe67f9819 0xec1fe7cff33fcc0c

def z101 : W := mkw 0x00237beeffbbfffe 0x0011bdf77fddffff 0x9807c79fe07f8001 0x4c03e3cff03fc000

def z102 : W := mkw 0xdb7ffddfff7ffdfc 0xedbffeefffbffefe 0xffffffffffffffff 0xffffffffffffffff

def z103 : W := mkw 0xd95ffc9bb87ff9e0 0x6caffe4ddc3ffcf0 0x9dbfff9ff87ff9e1 0xcedfffcffc3ffcf0

def z104 : W := mkw 0x000000802003aaaa 0x000000401001d555 0x0fc800000007fffe 0x07e400000003ffff

def z105 : W := mkw 0x07f7ac5d15000000 0x03fbd62e8a800000 0x0007001e00000000 0x0003800f00000000

def z106 : W := mkw 0x0357fd1dde000000 0x01abfe8eef000000 0xc037ff9ffe000001 0xe01bffcfff000000

def z107 : W := mkw 0x50080082205fbbba 0xa8040041102fdddd 0x1fc80000007ffffe 0x0fe40000003fffff

def z108 : W := mkw 0x521d8c17045c1110 0xa90ec60b822e0888 0x1007001e00780000 0x0803800f003c0000

def z109 : W := mkw 0x50080082204d8998 0xa80400411026c4cc 0x0900000000078198 0x048000000003c0cc

def z110 : W := mkw 0x06158d1547800000 0x030ac68aa3c00000 0xe037cf9fe7800001 0xf01be7cff3c00000

def z111 : W := mkw 0x380852a000777e00 0x1c042950003bbf00 0x1e08c780007ffe01 0x0f0463c0003fff00

def z112 : W := mkw 0x100ddea088d73a22 0x0806ef50446b9d11 0x3eefffe019fffe67 0x1f77fff00cffff33

def z113 : W := mkw 0x8963284e15385554 0x44b194270a9c2aaa 0x77ff387e1ff87ffe 0xbbff9c3f0ffc3fff

def z114 : W := mkw 0x68fef273206ee780 0x347f7939903773c0 0x9f3ff07fe07fe780 0xcf9ff83ff03ff3c0

def z115 : W := mkw 0x05f6f379db800000 0x02fb79bcedc00000 0xe037ffffff800001 0xf01bffffffc00000

def z116 : W := mkw 0x0000000e15080154 0x000000070a8400aa 0x61d0001e1f8001fe 0xb0e8000f0fc000ff

def z117 : W := mkw 0x38ccd6a000472a00 0x1c666b5000239500 0x0800c78000078001 0x040063c00003c000

def z118 : W := mkw 0x0000018062018888 0x000000c03100c444 0xeff8ffe1ff87ffff 0xf7fc7ff0ffc3ffff

def z119 : W := mkw 0x102facc811755c44 0x0817d66408baae22 0x3eefffe019fffe67 0x1f77fff00cffff33

def z120 : W := mkw 0xb9effee899777e64 0x5cf7ff744cbbbf32 0x3eefffe019fffe67 0x1f77fff00cffff33

def z121 : W := mkw 0x0002700ab82ae1e0 0x000138055c1570f0 0x9dbff01ff87fe1e0 0xcedff80ffc3ff0f0

def z122 : W := mkw 0x521cd7b1eac7aaaa 0xa90e6bd8f563d555 0x8800c781e0078001 0x440063c0f003c000

def z123 : W := mkw 0x1008008000551800 0x08040040002a8c00 0x1828cf80007f9801 0x0c1467c0003fcc00

def z124 : W := mkw 0x021d8d1546440000 0x010ec68aa3220000 0xd83fcf9fe67f8001 0xec1fe7cff33fc000

def z125 : W := mkw 0x084ef00000666000 0x0427780000333000 0x1c2ff000007fe000 0x0e17f800003ff000

def z126 : W := mkw 0x521d8d97665d9998 0xa90ec6cbb32ecccc 0x9807c79fe07f8001 0x4c03e3cff03fc000

def z127 : W := mkw 0x12010fa446911a1a 0x890087d223488d0d 0x62400fe007801e1f 0x312007f003c00f0f

def z128 : W := mkw 0x102d8cc000551c00 0x0816c660002a8e00 0x1a2fcfe0007f9e01 0x0d17e7f0003fcf00

def z129 : W := mkw 0x38effee088f77e22 0x1c77ff70447bbf11 0x1e2fffe0007ffe01 0x0f17fff0003fff00

def z130 : W := mkw 0x00000100ea8080aa 0x0000008075404055 0xe1d00001ff8001fe 0xf0e80000ffc000ff

def z131 : W := mkw 0x000001806203aaaa 0x000000c03101d555 0xcff8cf81e607ffff 0xe7fc67c0f303ffff

def z132 : W := mkw 0x07d4d73ddf800000 0x03ea6b9eefc00000 0x8000c79fe0000001 0x400063cff0000000

def z133 : W := mkw 0x38effee000777e22 0x1c77ff70003bbf11 0x1eefffe0007ffe67 0x0f77fff0003fff33

def z134 : W := mkw 0x521d8d9566458888 0xa90ec6cab322c444 0xc837cf9fe6078001 0xe41be7cff303c000

def z135 : W := mkw 0x50080082207ddddc 0xa8040041103eeeee 0x1fc80000007ffffe 0x0fe40000003fffff

def z136 : W := mkw 0x100d8d8062559888 0x0806c6c0312acc44 0xd93fcf81e67f9999 0xec9fe7c0f33fcccc

def z137 : W := mkw 0x0142700898000000 0x00a138044c000000 0x0000300018000000 0x000018000c000000

def z138 : W := mkw 0x4214811766088198 0xa10a408bb30440cc 0xc137c01fe6000198 0xe09be00ff30000cc

def z139 : W := mkw 0x0fffff7ddfe66000 0x07ffffbeeff33000 0xfc3fffffffffe001 0xfe1ffffffffff000

def z140 : W := mkw 0x0001080604181110 0x00008403020c0888 0x77ff387e1ff87ffe 0xbbff9c3f0ffc3fff

def z141 : W := mkw 0x0215df35ce800000 0x010aef9ae7400000 0xe037ffffff800001 0xf01bffffffc00000

def z142 : W := mkw 0x00000102ea8881fe 0x00000081754440ff 0xe1d00001ff8001fe 0xf0e80000ffc000ff

def z143 : W := mkw 0x50080082205d9980 0x28040041102eccc0 0x19080000007f9980 0x0c840000003fccc0

def z144 : W := mkw 0x501d8c93205d9980 0x280ec649902eccc0 0x993fcf9fe07f9981 0xcc9fe7cff03fccc0

def z145 : W := mkw 0x0ff7ff7ddfa26000 0x07fbffbeefd13000 0xe437ffffff806001 0xf21bffffffc03000

def z146 : W := mkw 0x50080082205d9998 0xa8040041102ecccc 0x18000000007f8000 0x0c000000003fc000

def z147 : W := mkw 0x38080082207ffffe 0x1c040041103fffff 0x1fc80000007ffffe 0x0fe40000003fffff

def z148 : W := mkw 0x00005320ea82a0a0 0x0000299075415050 0xeff8ffe1ff87ffff 0xf7fc7ff0ffc3ffff

def z149 : W := mkw 0xc95cd013a84ea1a0 0x64ae6809d42750d0 0x993fc01fe07f8180 0xcc9fe00ff03fc0c0

def z150 : W := mkw 0x3808008000777e00 0x1c040040003bbf00 0x1e080000007ffe00 0x0f040000003fff00

def z151 : W := mkw 0x0600010447800000 0x0300008223c00000 0x6000000007800000 0x3000000003c00000

def z152 : W := mkw 0x42158d1766088198 0xa10ac68bb30440cc 0xc137cf9fe6000199 0xe09be7cff30000cc

def z153 : W := mkw 0x000c800000440000 0x0006400000220000 0x182fc000007f8000 0x0c17e000003fc000

def z154 : W := mkw 0x120d8d8446551818 0x8906c6c2232a8c0c 0x582fcf80067f9819 0x2c17e7c0033fcc0c

def z155 : W := mkw 0x07f7ff7ddf800018 0x83fbffbeefc0000c 0xe037ffffff800019 0xf01bffffffc0000c

def z156 : W := mkw 0x0014d331ca800000 0x000a6998e5400000 0xe037ffffff800001 0xf01bffffffc00000

def z157 : W := mkw 0x07d6f739da800000 0x03eb7b9ced400000 0x8037f79ff8000001 0xc01bfbcffc000000

def z158 : W := mkw 0x38effee405777e14 0x1c77ff7202bbbf0a 0x7e6fffe007fffe1f 0x3f37fff003ffff0f

def z159 : W := mkw 0x100d8c86045d1910 0x0806c643022e8c88 0x593fcf9e067f9999 0xac9fe7cf033fcccc

def z160 : W := mkw 0x4210011766088198 0xa108008bb30440cc 0x8000001fe0000000 0x4000000ff0000000

def z161 : W := mkw 0x100ddea000573a00 0x0806ef50002b9d00 0x1e2fffe0007ffe01 0x0f17fff0003fff00

def z162 : W := mkw 0x0023284000305400 0x0011942000182a00 0x162f386000787e00 0x0b179c30003c3f00

def z163 : W := mkw 0x38effeee157f7f54 0x1c77ff770abfbfaa 0x7ffffffe1fffffff 0xbfffffff0fffffff

def z164 : W := mkw 0x52090d86665d9998 0xa90486c3332ecccc 0x59080f80067f9999 0x2c8407c0033fcccc

def z165 : W := mkw 0x38cddea000573a00 0x1c66ef50002b9d00 0x182fcf80007f9801 0x0c17e7c0003fcc00

def z166 : W := mkw 0x085ef01100666000 0x042f780880333000 0x9c3ff01fe07fe000 0xce1ff80ff03ff000

def z167 : W := mkw 0x38effeec15777e44 0x1c77ff760abbbf22 0x7efffffe1ffffe67 0xbf7fffff0fffff33

def z168 : W := mkw 0x0022204811204444 0x0011102408902222 0x26c0306019806666 0x136018300cc03333

def z169 : W := mkw 0x00237a6e9dba7776 0x0011bd374edd3bbb 0x77ff387e1ff87ffe 0xbbff9c3f0ffc3fff

def z170 : W := mkw 0x186ffcc000777c00 0x0c37fe60003bbe00 0x1e2fffe0007ffe01 0x0f17fff0003fff00

def z171 : W := mkw 0x521d8d17465c1110 0xa90ec68ba32e0888 0xd037cf9fe6780001 0xe81be7cff33c0000

def z172 : W := mkw 0x38effeec15777e00 0x1c77ff760abbbf00 0x7e3ffffe1ffffe01 0xbf1fffff0fffff00

def z173 : W := mkw 0x521c8593624d8988 0xa90e42c9b126c4c4 0x993fc79fe07f8181 0xcc9fe3cff03fc0c0

def z174 : W := mkw 0x101d8c9100551800 0x080ec648802a8c00 0x983fcf9fe07f9801 0xcc1fe7cff03fcc00

def z175 : W := mkw 0x06b58f7547800000 0x035ac7baa3c00000 0xe037cfffe7800001 0xf01be7fff3c00000

def z176 : W := mkw 0x00015a268c9a3332 0x0000ad13464d1999 0x77ff387e1ff87ffe 0xbbff9c3f0ffc3fff

def z177 : W := mkw 0x08effe6000666000 0x0477ff3000333000 0x1c2fffe0007fe001 0x0e17fff0003ff000

def z178 : W := mkw 0x07f7ff7fdfb85554 0x03fbffbfefdc2aaa 0xf7fffffffff87fff 0xfbfffffffffc3fff

def z179 : W := mkw 0xc97dd855ad56b4b4 0x64beec2ad6ab5a5a 0xea40c861e7879e1e 0x75206430f3c3cf0f

def z180 : W := mkw 0x380d8c8000777e00 0x1c06c640003bbf00 0x1e2fcf80007ffe01 0x0f17e7c0003fff00

def z181 : W := mkw 0xcdfef27bb9eee1e0 0x66ff793ddcf770f0 0xbdbff07ff9ffe1e0 0xdedff83ffcfff0f0

def z182 : W := mkw 0x38effee088777e00 0x1c77ff70443bbf00 0x9e3fffe1f87ffe01 0xcf1ffff0fc3fff00

def z183 : W := mkw 0x07f7ff7ddf80000a 0x03fbffbeefc00005 0xe077ffffff80001f 0xf03bffffffc0000f

def z184 : W := mkw 0x38effee088f77e22 0x1c77ff70447bbf11 0x3eefffe019fffe67 0x1f77fff00cffff33

def z185 : W := mkw 0x36a10fe447911e18 0x9b5087f223c88f0c 0x62000fe007801e19 0x310007f003c00f0c

def z186 : W := mkw 0x421c8117664c8198 0xa10e408bb32640cc 0xd93fc01fe67f8198 0xec9fe00ff33fc0cc

def z187 : W := mkw 0x0000000000000000 0x0000000000000000 0x0000000000000000 0x0000000000000000

def z188 : W := mkw 0x3ffffef100777e00 0x1fffff78803bbf00 0x1e2fffe0007ffe01 0x0f17fff0003fff00

def z189 : W := mkw 0x38efad40eaf4d4aa 0x1c77d6a0757a6a55 0xf1d70001fff801fe 0xf8eb8000fffc00ff

def z190 : W := mkw 0x38effee405777e00 0x1c77ff7202bbbf00 0x7e2fffe007fffe01 0x3f17fff003ffff00

def z191 : W := mkw 0x102facce157d5d54 0x0817d6670abeaeaa 0x7ffffffe1fffffff 0xbfffffff0fffffff

def z192 : W := mkw 0x06a32c4e15385554 0x035196270a9c2aaa 0x77ff387e1ff87ffe 0xbbff9c3f0ffc3fff

def z193 : W := mkw 0x16a10fe447911818 0x8b5087f223c88c0c 0x60000fe007801819 0x300007f003c00c0c

def z194 : W := mkw 0x07f7ff7ddf800000 0x03fbffbeefc00000 0x8007c79fe0000001 0x4003e3cff0000000

def z195 : W := mkw 0x0023284c15000000 0x001194260a800000 0x6037387e1f800000 0xb01b9c3f0fc00000

def z196 : W := mkw 0x00237b6edfb85554 0x0011bdb76fdc2aaa 0xf7fffffffff87fff 0xfbfffffffffc3fff

def z197 : W := mkw 0xdb7fac5f157c5554 0xedbfd62f8abe2aaa 0x1007001e00780000 0x0803800f003c0000

def z198 : W := mkw 0x07158d1ddf800000 0x038ac68eefc00000 0xe037cf9fff800001 0xf01be7cfffc00000

def z199 : W := mkw 0xe9fef27bb86ee7e0 0x74ff793ddc3773f0 0x9fbff07ff87fe7e0 0xcfdff83ffc3ff3f0

def z200 : W := mkw 0x07f7ff7ddfb05400 0x03fbffbeefd82a00 0xf63ffffffff87e01 0xfb1ffffffffc3f00

def z201 : W := mkw 0x02358d5547000000 0x011ac6aaa3800000 0xe037cfffe7800001 0xf01be7fff3c00000

def z202 : W := mkw 0x12010d8446111800 0x090086c223088c00 0x40000f8006001801 0x200007c003000c00

def z203 : W := mkw 0x521c8493205d9998 0xa90e4249902ecccc 0x19080000007f9998 0x0c840000003fcccc

def z204 : W := mkw 0x12010d8446111c1c 0x890086c223088e0e 0x42400f8006001e1f 0x212007c003000f0f

def z205 : W := mkw 0x415ef01bb84c8180 0x20af780ddc2640c0 0x993ff01ff87f8180 0xcc9ff80ffc3fc0c0

def z206 : W := mkw 0xc95ef01b986e6140 0x64af780dcc3730a0 0x9c3ff01ff87fe000 0xce1ff80ffc3ff000

def z207 : W := mkw 0x3ffffefd15777e00 0x1fffff7e8abbbf00 0x1e2ffffe007ffe01 0x0f17ffff003fff00

def z208 : W := mkw 0x0002200a10284140 0x00011005081420a0 0x15bf301e187861e0 0x8adf980f0c3c30f0

def z209 : W := mkw 0x0215df3546000000 0x010aef9aa3000000 0xc037ffffe6000001 0xe01bfffff3000000

def z210 : W := mkw 0xc8080002206ee1e0 0x64040001103770f0 0x1d880000007fe1e0 0x0ec40000003ff0f0

def z211 : W := mkw 0xd0080082205d99f8 0xe8040041102eccfc 0x19880000007f99f8 0x0cc40000003fccfc

def z212 : W := mkw 0x0022726ab9aae7e6 0x001139355cd573f3 0xbffff07ff9ffe7e6 0xdffff83ffcfff3f3

def z213 : W := mkw 0x07f7ff7ddf800000 0x03fbffbeefc00000 0xe7ffffffff807fff 0xf3ffffffffc03fff

def z214 : W := mkw 0x521d8d97665d9998 0xa90ec6cbb32ecccc 0xffffffffffffffff 0xffffffffffffffff

def z215 : W := mkw 0x07f7ff7ddf822200 0x03fbffbeefc11100 0xe637ffffff806601 0xf31bffffffc03300

def z216 : W := mkw 0x000052a000032a00 0x0000295000019500 0x0e28ffe00007fe01 0x07147ff00003ff00

def z217 : W := mkw 0x084ef3a0eae7eaaa 0x042779d07573f555 0xffffffe1ffffffff 0xfffffff0ffffffff

def z218 : W := mkw 0x07d4d733cab85554 0x03ea6b99e55c2aaa 0x97c8c781e0787fff 0x4be463c0f03c3fff

def z219 : W := mkw 0x994ffc8898777860 0x4ca7fe444c3bbc30 0x1cafff80187ff861 0x0e57ffc00c3ffc30

def z220 : W := mkw 0xc310011ffe8881fa 0xe188008fff4440fd 0xe1d0001fff8001fe 0xf0e8000fffc000ff

def z221 : W := mkw 0x080852a000676a00 0x040429500033b500 0x1e28ffe0007ffe01 0x0f147ff0003fff00

def z222 : W := mkw 0x421d8d17665c9190 0x210ec68bb32e48c8 0xd93fcf9fe67f9999 0xec9fe7cff33fcccc

def z223 : W := mkw 0xc110001bb80881e0 0x6088000ddc0440f0 0x8190001ff80001e0 0xc0c8000ffc0000f0

def z224 : W := mkw 0x00005320ea82a2aa 0x0000299075415155 0xe7d03061ff8067fe 0xf3e81830ffc033ff

def z225 : W := mkw 0x100d8c0000541000 0x0806c600002a0800 0x1007000000780000 0x08038000003c0000

def z226 : W := mkw 0x500d8c82205d9998 0xa806c641102ecccc 0x190f0000007f9998 0x0c878000003fcccc

def z227 : W := mkw 0x07b58f7ddf800000 0x03dac7beefc00000 0xe037cfffff800001 0xf01be7ffffc00000

def z228 : W := mkw 0xc95ef23bb8eee3e2 0x64af791ddc7771f1 0xbffff07ff9ffe7e6 0xdffff83ffcfff3f3

def z229 : W := mkw 0x32a10fe446111e18 0x995087f223088f0c 0x42000fe006001e19 0x210007f003000f0c

def z230 : W := mkw 0x78080082207fff98 0xbc040041103fffcc 0x1f080000007fff98 0x0f840000003fffcc

def z231 : W := mkw 0xf1b10efbb8199fe0 0x78d8877ddc0ccff0 0x83900ffff8001fe1 0xc1c807fffc000ff0

def z232 : W := mkw 0xc95cd013a84ea1a0 0x64ae6809d42750d0 0x9807c01fe07f8000 0x4c03e00ff03fc000

def z233 : W := mkw 0x02f7ff7d57000000 0x017bffbeab800000 0xe037ffffff800001 0xf01bffffffc00000

def z234 : W := mkw 0x40000082200babba 0xa00000411005d5dd 0x0fc800000007fffe 0x07e400000003ffff

def z235 : W := mkw 0x30a10ee000111e00 0x1850877000088f00 0x02000fe000001e01 0x010007f000000f00

def z236 : W := mkw 0x102ffee000777e00 0x0817ff70003bbf00 0x1e2fffe0007ffe01 0x0f17fff0003fff00

def z237 : W := mkw 0x07f7ff7ddf822222 0x03fbffbeefc11111 0xe6f7ffffff806667 0xf37bffffffc03333

def z238 : W := mkw 0x3ceffee001f77e00 0x1e77ff7000fbbf00 0x3e2fffe001fffe01 0x1f17fff000ffff00

def z239 : W := mkw 0x8942722898a26262 0x44a139144c513131 0x26c0306019806666 0x136018300cc03333

def z240 : W := mkw 0x8ff7ff7ddfa26262 0x47fbffbeefd13131 0xe6f7ffffff806667 0xf37bffffffc03333

def z241 : W := mkw 0xc95ef33bfaeee1e0 0x64af799dfd7770f0 0xfdbfffffffffe1e1 0xfedffffffffff0f0

def z242 : W := mkw 0x50090886245d9998 0xa8048443122ecccc 0x593f081e067f9998 0xac9f840f033fcccc

def z243 : W := mkw 0x07f7af7d57800000 0x03fbd7beabc00000 0xe037cfffe7800001 0xf01be7fff3c00000

def z244 : W := mkw 0x01f7fe7998000000 0x00fbff3ccc000000 0x8037fffff8000001 0xc01bfffffc000000

def z245 : W := mkw 0x57ffaddf775d9998 0xabffd6efbbaecccc 0xd93fcf9fe67f9999 0xec9fe7cff33fcccc

def z246 : W := mkw 0x0002722898a26262 0x000139144c513131 0x26c0306019806666 0x136018300cc03333

def z247 : W := mkw 0x07f5df75cf800000 0x03faefbae7c00000 0xe037cfffe7800001 0xf01be7fff3c00000

def z248 : W := mkw 0x7afffff7667fff98 0xbd7ffffbb33fffcc 0xdf3fffffe67fff99 0xef9ffffff33fffcc

def z249 : W := mkw 0xcdfef05bb96ee1e0 0x66ff782ddcb770f0 0x9dbff01ff87fe1e0 0xcedff80ffc3ff0f0

def z250 : W := mkw 0x57ffffffffdd9998 0xabffffffffeecccc 0xf93fffffffff9999 0xfc9fffffffffcccc

def z251 : W := mkw 0x07f7ad5d57000000 0x03fbd6aeab800000 0xc037cf9fe6000001 0xe01be7cff3000000

def z252 : W := mkw 0x0000010666088198 0x00000083330440cc 0xc110001fe6000198 0xe088000ff30000cc

def z253 : W := mkw 0x00005000a802a0a0 0x0000280054015050 0x8db8f001f807e1e0 0xc6dc7800fc03f0f0

def z254 : W := mkw 0x3ffffffddff77e00 0x1ffffffeeffbbf00 0xfe3ffffffffffe01 0xff1fffffffffff00

def z255 : W := mkw 0x100852a000573a00 0x08042950002b9d00 0x1e28ffe0007ffe01 0x0f147ff0003fff00

def z256 : W := mkw 0x0022204a11385554 0x00111025089c2aaa 0x37c8306019f87ffe 0x1be418300cfc3fff

def z257 : W := mkw 0x38eddee000573e00 0x1c76ef70002b9f00 0x1a2fcfe0007f9e01 0x0d17e7f0003fcf00

def z258 : W := mkw 0x12a10fe446111818 0x895087f223088c0c 0x40000fe006001819 0x200007f003000c0c

def z259 : W := mkw 0x07f7fffdff83aaaa 0x03fbfffeffc1d555 0xefffffffff87ffff 0xf7ffffffffc3ffff

def z260 : W := mkw 0x00058c0000000000 0x0002c60000000000 0x0027cf8000000001 0x0013e7c000000000

def z261 : W := mkw 0x0710011ddf800000 0x0388008eefc00000 0xe010001fff800000 0xf008000fffc00000

def z262 : W := mkw 0x07f7ff7ddfb05400 0x03fbffbeefd82a00 0xf037fffffff80001 0xf81bfffffffc0000

def z263 : W := mkw 0xcb52711ffe2ae1f8 0xe5a9388fff1570fc 0xc590301ffe0061f8 0xe2c8180fff0030fc

def z264 : W := mkw 0x52090c86245d9998 0xa9048643122ecccc 0x19080000007f9998 0x0c840000003fcccc

def z265 : W := mkw 0x521d8d97667ddddc 0xa90ec6cbb33eeeee 0xdfffcf9fe67fffff 0xefffe7cff33fffff

def z266 : W := mkw 0x52180197665d9998 0xa90c00cbb32ecccc 0xd918001fe67f9998 0xec8c000ff33fcccc

def z267 : W := mkw 0xc9fffe7bb86ee1e0 0x64ffff3ddc3770f0 0x9dbffffff87fe1e1 0xcedffffffc3ff0f0

def z268 : W := mkw 0xc95ef09bb86febea 0x64af784ddc37f5f5 0x9ffff01ff87ffffe 0xcffff80ffc3fffff

def z269 : W := mkw 0x0002200a3028c1c0 0x00011005181460e0 0x9dbff01ff87fe1e0 0xcedff80ffc3ff0f0

def z270 : W := mkw 0x2ff7ff7ddfa26600 0x17fbffbeefd13300 0xe637ffffff806601 0xf31bffffffc03300

def z271 : W := mkw 0x78080082207fffba 0xbc040041103fffdd 0x1fc80000007ffffe 0x0fe40000003fffff

def z272 : W := mkw 0x00c4d62000000000 0x00626b1000000000 0x0000c78000000001 0x000063c000000000

def z273 : W := mkw 0x500c8082205d9998 0xa8064041102ecccc 0x192fc000007f9998 0x0c97e000003fcccc

def z274 : W := mkw 0x380ddea000777e00 0x1c06ef50003bbf00 0x1e2fffe0007ffe01 0x0f17fff0003fff00

def z275 : W := mkw 0x38ccd6a000777e00 0x1c666b50003bbf00 0x1e08c780007ffe01 0x0f0463c0003fff00

def z276 : W := mkw 0x40100113ea8881aa 0x20080089f54440d5 0xe1d0001fff8001fe 0xf0e8000fffc000ff

def z277 : W := mkw 0x0002200a10284140 0x00011005081420a0 0x77ff387e1ff87ffe 0xbbff9c3f0ffc3fff

def z278 : W := mkw 0x0001080604181110 0x00008403020c0888 0x513f081e06781998 0xa89f840f033c0ccc

def z279 : W := mkw 0x4210011f770881dc 0xa108008fbb8440ee 0xe1d0001fff8001fe 0xf0e8000fffc000ff

def z280 : W := mkw 0xc95ef23bb8eee3e2 0x64af791ddc7771f1 0xfffff87ffffffffe 0xfffffc3fffffffff

def z281 : W := mkw 0x07f7ff7ddf901000 0x03fbffbeefc80800 0xf03ffffffff81801 0xf81ffffffffc0c00

def z282 : W := mkw 0x00000180ea83aaaa 0x000000c07541d555 0xefd80001ff87fffe 0xf7ec0000ffc3ffff

def z283 : W := mkw 0x3eefffe447f77e00 0x1f77fff223fbbf00 0x7e2fffe007fffe01 0x3f17fff003ffff00

def z284 : W := mkw 0xc8080082206fe9e8 0x640400411037f4f4 0x1d880000007ff9f8 0x0ec40000003ffcfc

def z285 : W := mkw 0x07d4d739da800000 0x03ea6b9ced400000 0x8010c79ff8000001 0xc00863cffc000000

def z286 : W := mkw 0x521d8d9162559888 0xa90ec6c8b12acc44 0x982fcf81e07f9801 0x4c17e7c0f03fcc00

def z287 : W := mkw 0x3deffee811777e00 0x1ef7ff7408bbbf00 0x1e2fffe0007ffe01 0x0f17fff0003fff00

def z288 : W := mkw 0xd8080082207dd9d8 0xec040041103eecec 0x19080000007f9998 0x0c840000003fcccc

def z289 : W := mkw 0x07d5df35ce800000 0x03eaef9ae7400000 0xc037cf9fe6000001 0xe01be7cff3000000

def z290 : W := mkw 0x5210019766199998 0xa90800cbb30ccccc 0xc110001fe6001998 0xe088000ff3000ccc

def z291 : W := mkw 0x401c8013204c8180 0x200e4009902640c0 0xd93fc81fe67f9998 0xec9fe40ff33fcccc

def z292 : W := mkw 0xc310011ffe0881f8 0xe188008fff0440fc 0xc190001ffe0001f8 0xe0c8000fff0000fc

def z293 : W := mkw 0x000003a042810a0a 0x000001d021408505 0x62400fe007801e1f 0x312007f003c00f0f

def z294 : W := mkw 0x07f6f77ddf800000 0x03fb7bbeefc00000 0xe010f7ffff800001 0xf0087bffffc00000

def z295 : W := mkw 0xcea90f6667eee1e0 0x675487b333f770f0 0x7d880fe007ffe1e1 0x3ec407f003fff0f0

def z296 : W := mkw 0x02158d1546000000 0x010ac68aa3000000 0x8007c79fe0000001 0x4003e3cff0000000

def z297 : W := mkw 0x0000000200385554 0x00000001001c2aaa 0x17c8000000787ffe 0x0be40000003c3fff

def z298 : W := mkw 0xc95ea01b106c4140 0x64af500d883620a0 0x1007001e00780000 0x0803800f003c0000

def z299 : W := mkw 0x395ef09998777e00 0x1caf784ccc3bbf00 0x9e3ff01ff87ffe00 0xcf1ff80ffc3fff00

def z300 : W := mkw 0x78080082205fbb98 0xbc040041102fddcc 0x19080000007f9998 0x0c840000003fcccc

def z301 : W := mkw 0xc94a700ab86ee1e0 0x64a538055c3770f0 0x1d883000187fe1e0 0x0ec418000c3ff0f0

def z302 : W := mkw 0x4210011766088180 0x2108008bb30440c0 0xc110001fe6000180 0xe088000ff30000c0

def z303 : W := mkw 0x100d8ea000551a00 0x0806c750002a8d00 0x1a2fcfe0007f9e01 0x0d17e7f0003fcf00

def z304 : W := mkw 0x07f7ff7ddfb05444 0x03fbffbeefd82a22 0xf6fffffffff87e67 0xfb7ffffffffc3f33

def z305 : W := mkw 0x403fa85f357cd5d4 0x201fd42f9abe6aea 0xfffff87ffffffffe 0xfffffc3fffffffff

def z306 : W := mkw 0x4200010666088198 0xa1000083330440cc 0x4100000006000198 0x20800000030000cc

def z307 : W := mkw 0x095ef019b866e0a0 0x04af780cdc337050 0x9dbff01ff87fe1e0 0xcedff80ffc3ff0f0

def z308 : W := mkw 0x10effee000551800 0x0877ff70002a8c00 0x182fffe0007f9801 0x0c17fff0003fcc00

def z309 : W := mkw 0x00005220a882a2a2 0x0000291054415151 0xaff8f061f987e7e6 0xd7fc7830fcc3f3f3

def z310 : W := mkw 0xc95ef3bbfaefebea 0x64af79ddfd77f5f5 0xffffffffffffffff 0xffffffffffffffff

def z311 : W := mkw 0x07d4d731ca800000 0x03ea6b98e5400000 0x8000c781e0000001 0x400063c0f0000000

def z312 : W := mkw 0xc11ea01bb86cc1e0 0x608f500ddc3660f0 0x9dbff01ff87fe1e0 0xcedff80ffc3ff0f0

def z313 : W := mkw 0x50080082207ffffe 0xa8040041103fffff 0x1fc80000007ffffe 0x0fe40000003fffff

def z314 : W := mkw 0x401cd233a8cea3a2 0x200e6919d46751d1 0xbffff07ff9ffe7e6 0xdffff83ffcfff3f3

def z315 : W := mkw 0x38a90ee000777e00 0x1c548770003bbf00 0x1e080fe0007ffe01 0x0f0407f0003fff00

def z316 : W := mkw 0x00210be447911e1e 0x001085f223c88f0f 0x62400fe007801e1f 0x312007f003c00f0f

def z317 : W := mkw 0x07f7ff7ddf901414 0x03fbffbeefc80a0a 0xe7ffffffff807fff 0xf3ffffffffc03fff

def z318 : W := mkw 0x06a10f6447800000 0x035087b223c00000 0x60000fe007800001 0x300007f003c00000

def z319 : W := mkw 0x485ef013206ee180 0x242f7809903770c0 0x9d3ff01fe07fe180 0xce9ff80ff03ff0c0

def z320 : W := mkw 0x38effee000777e0a 0x1c77ff70003bbf05 0x1e6fffe0007ffe1f 0x0f37fff0003fff0f

def z321 : W := mkw 0x52110d9766199998 0xa90886cbb30ccccc 0xc1100f9fe6001999 0xe08807cff3000ccc

def z322 : W := mkw 0x121d8d1546541000 0x090ec68aa32a0800 0xd037cf9fe6780001 0xe81be7cff33c0000

def z323 : W := mkw 0xc11c801bb84c81e0 0x608e400ddc2640f0 0x99bfc01ff87f81e0 0xccdfe00ffc3fc0f0

def z324 : W := mkw 0x502b28c2207ddd98 0xa8159461103eeecc 0x1f2f3860007fff98 0x0f979c30003fffcc

def z325 : W := mkw 0x38effee088f77e00 0x1c77ff70447bbf00 0x3e2fffe019fffe01 0x1f17fff00cffff00

def z326 : W := mkw 0x05e37a6c9d800000 0x02f1bd364ec00000 0x6037387e1f800000 0xb01b9c3f0fc00000

def z327 : W := mkw 0x38effee000777e00 0x1c77ff70003bbf00 0x3eefffe019fffe67 0x1f77fff00cffff33

def z328 : W := mkw 0xc952701bb82ae1e0 0x64a9380ddc1570f0 0x8590301ff80061e0 0xc2c8180ffc0030f0

def z329 : W := mkw 0x0000010062008088 0x0000008031004044 0xc1100001e6000198 0xe0880000f30000cc

def z330 : W := mkw 0x421053b7ee8babba 0xa10829dbf745d5dd 0xeff8ffffff87ffff 0xf7fc7fffffc3ffff

def z331 : W := mkw 0xc95ef01bb86ee1e0 0x64af780ddc3770f0 0x9ffff01ff87ffffe 0xcffff80ffc3fffff

def z332 : W := mkw 0x184ffea000777a00 0x0c27ff50003bbd00 0x1e2fffe0007ffe01 0x0f17fff0003fff00

def z333 : W := mkw 0xc94a72aab8efebea 0x64a539555c77f5f5 0x3fc8306019fffffe 0x1fe418300cffffff

def z334 : W := mkw 0x485cd013204ea180 0x242e6809902750c0 0x993fc01fe07f8180 0xcc9fe00ff03fc0c0

def z335 : W := mkw 0x07f7ff7ddfb05454 0x03fbffbeefd82a2a 0xe6f7ffffff807e7f 0xf37bffffffc03f3f

def z336 : W := mkw 0x32a10dc446111c18 0x995086e223088e0c 0x40000f8006001819 0x200007c003000c0c

def z337 : W := mkw 0x1008008000551800 0x08040040002a8c00 0x18080000007f9800 0x0c040000003fcc00

def z338 : W := mkw 0x78effee2207fff98 0xbc77ff71103fffcc 0x1f2fffe0007fff99 0x0f97fff0003fffcc

def z339 : W := mkw 0x0156f339da800000 0x00ab799ced400000 0xe037ffffff800001 0xf01bffffffc00000

def z340 : W := mkw 0xf9fffefbb87fffe0 0x7cffff7ddc3ffff0 0x9fbffffff87fffe1 0xcfdffffffc3ffff0

def z341 : W := mkw 0x401c8013204ea1a0 0x200e4009902750d0 0x9dbfc01fe07fe1e0 0xcedfe00ff03ff0f0

def z342 : W := mkw 0x0001080000101000 0x0000840000080800 0x102f080000781800 0x08178400003c0c00

def z343 : W := mkw 0x00237ae000337e00 0x0011bd700019bf00 0x1e2fffe0007ffe01 0x0f17fff0003fff00

def z344 : W := mkw 0x28c053a0ea83aaaa 0x146029d07541d555 0xeff8ffe1ff87ffff 0xf7fc7ff0ffc3ffff

def z345 : W := mkw 0x07f7ff7ddfb05414 0x03fbffbeefd82a0a 0xf67ffffffff87e1f 0xfb3ffffffffc3f0f

def z346 : W := mkw 0x6af27377662ae798 0xb57939bbb31573cc 0xc710307fe6006798 0xe388183ff30033cc

def z347 : W := mkw 0x380852a000777e00 0x1c042950003bbf00 0x1e28ffe0007ffe01 0x0f147ff0003fff00

def z348 : W := mkw 0x02010d0446000000 0x0100868223000000 0x40000f8006000001 0x200007c003000000

def z349 : W := mkw 0xf8080082207ffff4 0x7c040041103ffffa 0x1fc80000007ffffe 0x0fe40000003fffff

def z350 : W := mkw 0xc95ef01bb86ee1e0 0x64af780ddc3770f0 0xfffff87ffffffffe 0xfffffc3fffffffff

def z351 : W := mkw 0xcfdef41bb86ee1e0 0x67ef7a0ddc3770f0 0x9dbff01ff87fe1e0 0xcedff80ffc3ff0f0

def z352 : W := mkw 0xd95ef09bb87ff9f8 0xecaf784ddc3ffcfc 0x9dbff01ff87ff9f8 0xcedff80ffc3ffcfc

def z353 : W := mkw 0xa9e2726898226660 0x54f139344c113330 0x0680306018006660 0x034018300c003330

def z354 : W := mkw 0x02158d1546000018 0x810ac68aa300000c 0xc037cf9fe6000019 0xe01be7cff300000c

def z355 : W := mkw 0x0001088000111800 0x0000844000088c00 0x182fcf80007f9801 0x0c17e7c0003fcc00

def z356 : W := mkw 0x32010d8446111e18 0x990086c223088f0c 0x42000f8006001e19 0x210007c003000f0c

def z357 : W := mkw 0x405ef013204c8180 0x202f7809902640c0 0x993ff01fe07f8180 0xcc9ff80ff03fc0c0

def z358 : W := mkw 0x00158c1100000000 0x000ac60880000000 0x8037cf9fe0000001 0xc01be7cff0000000

def z359 : W := mkw 0xc95ef01bb86ee1e0 0x64af780ddc3770f0 0x9c87f01ff87fe060 0x4e43f80ffc3ff030

def z360 : W := mkw 0x481c8013206ee180 0x240e4009903770c0 0x9d3fc01fe07fe180 0xce9fe00ff03ff0c0

def z361 : W := mkw 0x521d8c97045d1910 0xa90ec64b822e8c88 0x182fcf9e007f9801 0x0c17e7cf003fcc00

def z362 : W := mkw 0x0023284c15204444 0x001194260a902222 0x66f7387e1f806666 0xb37b9c3f0fc03333

def z363 : W := mkw 0x07f7ff7ddf800000 0x03fbffbeefc00000 0xe017c79fff800001 0xf00be3cfffc00000

def z364 : W := mkw 0x100d8c8000551800 0x0806c640002a8c00 0x593fcf80067f9999 0xac9fe7c0033fcccc

def z365 : W := mkw 0x00005000a802a0a0 0x0000280054015050 0xeff8f861ff87fffe 0xf7fc7c30ffc3ffff

def z366 : W := mkw 0xaff7ff7ddfa26660 0x57fbffbeefd13330 0xe6b7ffffff806661 0xf35bffffffc03330

def z367 : W := mkw 0x001c801100440000 0x000e400880220000 0x983fc01fe07f8000 0xcc1fe00ff03fc000

def z368 : W := mkw 0x38ccd6ae154f2b54 0x1c666b570aa795aa 0x69d0c79e1f8781ff 0xb4e863cf0fc3c0ff

def z369 : W := mkw 0x495ef01bb86ee180 0x24af780ddc3770c0 0x9d3ff01ff87fe180 0xce9ff80ffc3ff0c0

def z370 : W := mkw 0x20a0026000000600 0x1050013000000300 0x0200006000000600 0x0100003000000300

def z371 : W := mkw 0x00005320ca800000 0x0000299065400000 0xe030ffe1ff800001 0xf0187ff0ffc00000

def z372 : W := mkw 0x0021084405101414 0x0010842202880a0a 0x6240086007801e1e 0x3120043003c00f0f

def z373 : W := mkw 0x00232bee57b95f5e 0x001195f72bdcafaf 0x77ff3ffe1ff87fff 0xbbff9fff0ffc3fff

def z374 : W := mkw 0x501d8c93205d9998 0xa80ec649902ecccc 0x993fcf9fe07f9999 0xcc9fe7cff03fcccc

def z375 : W := mkw 0x584ef082207ff998 0xac277841103ffccc 0x1d2ff000007ff998 0x0e97f800003ffccc

def z376 : W := mkw 0xd8080082207ff9f8 0xec040041103ffcfc 0x1d880000007ff9f8 0x0ec40000003ffcfc

def z377 : W := mkw 0x0200010446000018 0x810000822300000c 0x4000000006000018 0x200000000300000c

def z378 : W := mkw 0x01d6f63998000000 0x00eb7b1ccc000000 0x8037f79ff8000001 0xc01bfbcffc000000

def z379 : W := mkw 0xdb5ddd97ee5fb9b8 0xedaeeecbf72fdcdc 0xd93fcf9fe67f9999 0xec9fe7cff33fcccc

def z380 : W := mkw 0x0000000604080110 0x0000000302040088 0x4110001e06000198 0xa088000f030000cc

def z381 : W := mkw 0x4233295f7738d5dc 0xa11994afbb9c6aee 0xf7ff387ffff87ffe 0xfbff9c3ffffc3fff

def z382 : W := mkw 0x10010c8000111800 0x0800864000088c00 0x00000f8000001801 0x000007c000000c00

def z383 : W := mkw 0x3aefffe446777e18 0x9d77fff2233bbf0c 0x5e2fffe0067ffe19 0x2f17fff0033fff0c

def z384 : W := mkw 0x00005320ca822222 0x0000299065411111 0xe6f0ffe1ff806667 0xf3787ff0ffc03333

def z385 : W := mkw 0x50080002005c1110 0xa8040001002e0888 0x1000000000780000 0x08000000003c0000

def z386 : W := mkw 0x00237b6cdf800000 0x0011bdb66fc00000 0xe037ffffff800001 0xf01bffffffc00000

def z387 : W := mkw 0x01105339da800000 0x0088299ced400000 0xe030ffffff800001 0xf0187fffffc00000

def z388 : W := mkw 0x07337b7ddf800000 0x0399bdbeefc00000 0xe037ffffff800001 0xf01bffffffc00000

def z389 : W := mkw 0xc95c8013204c8180 0x64ae4009902640c0 0x993fc01fe07f8180 0xcc9fe00ff03fc0c0

def z390 : W := mkw 0x4710011fff8881ba 0xa388008fffc440dd 0xe1d0001fff8001fe 0xf0e8000fffc000ff

def z391 : W := mkw 0x401ea013206cc180 0x200f5009903660c0 0x9d3ff01fe07fe180 0xce9ff80ff03ff0c0

def z392 : W := mkw 0xc710011fff8881e0 0x6388008fffc440f0 0xe190001fff8001e0 0xf0c8000fffc000f0

def z393 : W := mkw 0xc95ef01bb86ee5e4 0x64af780ddc3772f2 0x9ffff01ff87fe7e6 0xcffff80ffc3ff3f3

def z394 : W := mkw 0x06b58d5547000000 0x035ac6aaa3800000 0xc037cf9fe6000001 0xe01be7cff3000000

def z395 : W := mkw 0x523faddf777ddddc 0xa91fd6efbbbeeeee 0xd93fcf9fe67f9999 0xec9fe7cff33fcccc

def z396 : W := mkw 0xc01c8013204c81e0 0x600e4009902640f0 0x99bfc01fe07f81e0 0xccdfe00ff03fc0f0

def z397 : W := mkw 0x02f7ff75ce800000 0x017bffbae7400000 0xe037ffffff800001 0xf01bffffffc00000

def z398 : W := mkw 0x0023284c15305400 0x001194260a982a00 0x763f387e1ff87e00 0xbb1f9c3f0ffc3f00

def z399 : W := mkw 0x521c859162458888 0xa90e42c8b122c444 0x8800c781e0078001 0x440063c0f003c000

def z400 : W := mkw 0x8962704899226464 0x44b138244c913232 0x26c0306019806666 0x136018300cc03333

def z401 : W := mkw 0x00f7fe7100000000 0x007bff3880000000 0x8037ffffe0000001 0xc01bfffff0000000

def z402 : W := mkw 0x07f7ff7ddf800000 0x03fbffbeefc00000 0xe277ffffff801e1f 0xf13bffffffc00f0f

def z403 : W := mkw 0x38effe6000745400 0x1c77ff30003a2a00 0x1027ffe000780001 0x0813fff0003c0000

def z404 : W := mkw 0xc81cd013a86ee1e0 0x640e6809d43770f0 0x9dbff01ff87fe1e0 0xcedff80ffc3ff0f0

def z405 : W := mkw 0x78080082207ddd98 0xbc040041103eeecc 0x19080000007f9998 0x0c840000003fcccc

def z406 : W := mkw 0x894ef2a898e76a62 0x44a779544c73b531 0x3eefffe019fffe67 0x1f77fff00cffff33

def z407 : W := mkw 0x30afaee000755e00 0x1857d770003aaf00 0x1e2fffe0007ffe01 0x0f17fff0003fff00

def z408 : W := mkw 0x384ffc8000777e00 0x1c27fe40003bbf00 0x1e2fff80007ffe01 0x0f17ffc0003fff00

def z409 : W := mkw 0x0022204e15284554 0x001110270a9422aa 0x67d0307e1f8067fe 0xb3e8183f0fc033ff

def z410 : W := mkw 0x100c848000450800 0x0806424000228400 0x0800c78000078001 0x040063c00003c000

def z411 : W := mkw 0x501d8d93625d9988 0x280ec6c9b12eccc4 0xd93fcf9fe67f9999 0xec9fe7cff33fcccc

def z412 : W := mkw 0xc110011bfa8881ea 0x6088008dfd4440f5 0xe1d0001fff8001fe 0xf0e8000fffc000ff

def z413 : W := mkw 0x38090c8000777e00 0x1c048640003bbf00 0x1e080f80007ffe01 0x0f0407c0003fff00

def z414 : W := mkw 0x38effee000777e00 0x1c77ff70003bbf00 0x7fffffe01fffffff 0xbffffff00fffffff

def z415 : W := mkw 0x523d8dd7675d9998 0xa91ec6ebb3aecccc 0xf93fcfffe7ff9999 0xfc9fe7fff3ffcccc

def z416 : W := mkw 0x78fffef3207fff80 0x3c7fff79903fffc0 0x9f3fffffe07fff81 0xcf9ffffff03fffc0

def z417 : W := mkw 0x2ff7ff7ddfa26622 0x17fbffbeefd13311 0xe6f7ffffff806667 0xf37bffffffc03333

def z418 : W := mkw 0x0737ad5ddf800000 0x039bd6aeefc00000 0xe037ffffff800001 0xf01bffffffc00000

def z419 : W := mkw 0x07f7ff7ddf800000 0x03fbffbeefc00000 0x8037f79ff8000001 0xc01bfbcffc000000

def z420 : W := mkw 0x02105335ce800000 0x0108299ae7400000 0xe030ffffff800001 0xf0187fffffc00000

def z421 : W := mkw 0x38effee811777e44 0x1c77ff7408bbbf22 0x3eefffe019fffe67 0x1f77fff00cffff33

def z422 : W := mkw 0x38effee810777e00 0x1c77ff74083bbf00 0x1e3ffffe187ffe01 0x8f1fffff0c3fff00

def z423 : W := mkw 0x894ef00898666060 0x44a778044c333030 0x1caff000187fe060 0x0e57f8000c3ff030

def z424 : W := mkw 0x07f7ff7ddfa26666 0x03fbffbeefd13333 0xe6f7ffffff806667 0xf37bffffffc03333

def z425 : W := mkw 0xc95ef23bb86ee3e0 0x64af791ddc3771f0 0x9fbff07ff87fe7e0 0xcfdff83ffc3ff3f0

def z426 : W := mkw 0xc710011fff8881f8 0xe388008fffc440fc 0xe190001fff8001f8 0xf0c8000fffc000fc

def z427 : W := mkw 0x401c8013204c8180 0x200e4009902640c0 0xfffff87ffffffffe 0xfffffc3fffffffff

def z428 : W := mkw 0x523d8dd7675d9d9c 0xa91ec6ebb3aecece 0xfb7fcfffe7ff9f9f 0xfdbfe7fff3ffcfcf

def z429 : W := mkw 0x3fffff7ddff45400 0x1fffffbeeffa2a00 0xf63ffffffff87e01 0xfb1ffffffffc3f00

def z430 : W := mkw 0x05e3284e15385554 0x02f194270a9c2aaa 0x77ff387e1ff87ffe 0xbbff9c3f0ffc3fff

def z431 : W := mkw 0xd8080082207ffbfa 0xec040041103ffdfd 0x1fc80000007ffffe 0x0fe40000003fffff

def z432 : W := mkw 0x0fffff7ddfe44000 0x07ffffbeeff22000 0xf037fffffff80001 0xf81bfffffffc0000

def z433 : W := mkw 0x002109c447111c1c 0x001084e223888e0e 0x62400fe007801e1f 0x312007f003c00f0f

def z434 : W := mkw 0x100c848000450800 0x0806424000228400 0x182fc780007f8001 0x0c17e3c0003fc000

def z435 : W := mkw 0x000053a0ea83aaaa 0x000029d07541d555 0x8800c781e0078001 0x440063c0f003c000

def z436 : W := mkw 0x38effee000755c00 0x1c77ff70003aae00 0x182fffe0007f9801 0x0c17fff0003fcc00

def z437 : W := mkw 0x07f6f779db800000 0x03fb7bbcedc00000 0xa037f7fff9800001 0xd01bfbfffcc00000

def z438 : W := mkw 0x15effee899d51800 0x0af7ff744cea8c00 0x382fffe019ff9801 0x1c17fff00cffcc00

def z439 : W := mkw 0xc95cd011a846a0a0 0x64ae6808d4235050 0x8800c001e0078000 0x44006000f003c000

def z440 : W := mkw 0x121d8d9566559888 0x090ec6cab32acc44 0xd93fcf9fe67f9999 0xec9fe7cff33fcccc

def z441 : W := mkw 0x401ea01b304c8180 0x200f500d982640c0 0x993ff01ff87f8180 0xcc9ff80ffc3fc0c0

def z442 : W := mkw 0x38ccd6a000777e00 0x1c666b50003bbf00 0x1e28ffe0007ffe01 0x0f147ff0003fff00

def z443 : W := mkw 0x7affadd7667ddd98 0xbd7fd6ebb33eeecc 0xd93fcf9fe67f9999 0xec9fe7cff33fcccc

def z444 : W := mkw 0x02158d1546101000 0x010ac68aa3080800 0xd03fcf9fe6781801 0xe81fe7cff33c0c00

def z445 : W := mkw 0x30ad8ee000551e00 0x1856c770002a8f00 0x1a2fcfe0007f9e01 0x0d17e7f0003fcf00

def z446 : W := mkw 0x000053a0ea818888 0x000029d07540c444 0xeff8ffe1ff87ffff 0xf7fc7ff0ffc3ffff

def z447 : W := mkw 0xc97ef05bb96ee5e4 0x64bf782ddcb772f2 0xbffff07ff9ffe7e6 0xdffff83ffcfff3f3

def z448 : W := mkw 0x521d8d97eedd99ba 0xa90ec6cbf76eccdd 0xf9ffcf9fffff99ff 0xfcffe7cfffffccff

def z449 : W := mkw 0x38effee404777e10 0x1c77ff72023bbf08 0x5e2fffe0067ffe19 0x2f17fff0033fff0c

def z450 : W := mkw 0x00000106ee8881ba 0x00000083774440dd 0xe1d0001fff8001fe 0xf0e8000fffc000ff

def z451 : W := mkw 0x42100117ee8881ba 0xa108008bf74440dd 0xc110001fe6000198 0xe088000ff30000cc

def z452 : W := mkw 0x07158d1d57000000 0x038ac68eab800000 0xc037cf9fe6000001 0xe01be7cff3000000

def z453 : W := mkw 0x8b57fd1dde226060 0x45abfe8eef113030 0xc4b7ff9ffe006061 0xe25bffcfff003030

def z454 : W := mkw 0x42100117660881ba 0xa108008bb30440dd 0xc1d0001fe60001fe 0xe0e8000ff30000ff

def z455 : W := mkw 0x521d8c97245d9998 0xa90ec64b922ecccc 0x190f001e007f9998 0x0c87800f003fcccc

def z456 : W := mkw 0x501c8193625d9998 0xa80e40c9b12ecccc 0xd93fcf9fe67f9999 0xec9fe7cff33fcccc

def z457 : W := mkw 0x000003a042810a0a 0x000001d021408505 0x0000078000000001 0x000003c000000000

def z458 : W := mkw 0x184ef48000676800 0x0c277a400033b400 0x1c2ff780007fe001 0x0e17fbc0003ff000

def z459 : W := mkw 0x40000102ea8881ba 0xa0000081754440dd 0xe1d00001ff8001fe 0xf0e80000ffc000ff

def z460 : W := mkw 0x02158d1746181110 0x010ac68ba30c0888 0xd13fcf9fe6781999 0xe89fe7cff33c0ccc

def z461 : W := mkw 0x50090886245d9998 0xa8048443122ecccc 0x59080800067f9998 0x2c840400033fcccc

def z462 : W := mkw 0xdb5ffd9ffe7ff9f8 0xedaffecfff3ffcfc 0xddbfff9ffe7ff9f9 0xeedfffcfff3ffcfc

def z463 : W := mkw 0x5008008020458888 0xa80400401022c444 0x0800000000078000 0x040000000003c000

def z464 : W := mkw 0xcff2737fffaae1e0 0x67f939bfffd570f0 0xe590307fff8061e0 0xf2c8183fffc030f0

def z465 : W := mkw 0x38effee000777e00 0x1c77ff70003bbf00 0x1c2ff780007fe001 0x0e17fbc0003ff000

def z466 : W := mkw 0x401c8093204d8980 0x200e40499026c4c0 0x993fcf9fe07f9981 0xcc9fe7cff03fccc0

def z467 : W := mkw 0x0000010e770881dc 0x000000873b8440ee 0xe1d0001fff8001fe 0xf0e8000fffc000ff

def z468 : W := mkw 0x57ffff7ddfc40000 0xabffffbeefe20000 0xe037ffffff800001 0xf01bffffffc00000

def z469 : W := mkw 0x07f7ff7ddfb05400 0x03fbffbeefd82a00 0xf7fffffffff87fff 0xfbfffffffffc3fff

def z470 : W := mkw 0x401c8013204c8180 0x200e4009902640c0 0x9807c01fe07f8000 0x4c03e00ff03fc000

def z471 : W := mkw 0x07f37f7ddf800000 0x03f9bfbeefc00000 0xe0103fffff800001 0xf0081fffffc00000

def z472 : W := mkw 0x36a10fe447911e00 0x1b5087f223c88f00 0x62000fe007801e01 0x310007f003c00f00

def z473 : W := mkw 0x0000000020008080 0x0000000010004040 0x8938c001e0078180 0xc49c6000f003c0c0

def z474 : W := mkw 0x401cd013a84ea1a0 0x200e6809d42750d0 0x9dbff01ff87fe1e0 0xcedff80ffc3ff0f0

def z475 : W := mkw 0x3affad5546745400 0x1d7fd6aaa33a2a00 0xd037cf9fe6780001 0xe81be7cff33c0000

def z476 : W := mkw 0xc95ef01bb86ee1e0 0x64af780ddc3770f0 0x9997c01ff87f81e0 0xcccbe00ffc3fc0f0

def z477 : W := mkw 0x7adcd7b1eac7aaaa 0xbd6e6bd8f563d555 0x8800c781e0078001 0x440063c0f003c000

def z478 : W := mkw 0x07f7ff7ddf800000 0x03fbffbeefc00000 0xe5bfffffff8061e1 0xf2dfffffffc030f0

def z479 : W := mkw 0x2de2726899a26622 0x16f139344cd13311 0x26c0306019806666 0x136018300cc03333

def z480 : W := mkw 0x1200058042010808 0x890002c021008404 0x0000078000000001 0x000003c000000000

def z481 : W := mkw 0x38cef6a000676a00 0x1c677b500033b500 0x1e2fffe0007ffe01 0x0f17fff0003fff00

def z482 : W := mkw 0x0023784ebd3af5f4 0x0011bc275e9d7afa 0xfffff87ffffffffe 0xfffffc3fffffffff

def z483 : W := mkw 0x521d8d17665c9190 0xa90ec68bb32e48c8 0xd93fcf9fe67f8181 0xec9fe7cff33fc0c0

def z484 : W := mkw 0x28effe6000666600 0x1477ff3000333300 0x1e2fffe0007fe601 0x0f17fff0003ff300

def z485 : W := mkw 0x38effee000777e00 0x1c77ff70003bbf00 0x1e07f7e0007fe601 0x0f03fbf0003ff300

def z486 : W := mkw 0x00015ba6ee9bbbba 0x0000add3774ddddd 0xffffffffffffffff 0xffffffffffffffff

def z487 : W := mkw 0x38effee899f77e66 0x1c77ff744cfbbf33 0x3eefffe019fffe67 0x1f77fff00cffff33

def z488 : W := mkw 0x07d4d73ddf800000 0x03ea6b9eefc00000 0xe010c79fff800001 0xf00863cfffc00000

def z489 : W := mkw 0x4210019766098998 0xa10800cbb304c4cc 0xc938cf9fe6079999 0xe49c67cff303cccc

def z490 : W := mkw 0x0214851142000000 0x010a4288a1000000 0x8000c781e0000001 0x400063c0f0000000

def z491 : W := mkw 0x4000008220098998 0xa00000411004c4cc 0x0908000000079998 0x048400000003cccc

def z492 : W := mkw 0x0022204a11284544 0x00111025089422a2 0x37ff307e19f867e6 0x9bff983f0cfc33f3

def z493 : W := mkw 0x07f7ff7ddf901414 0x03fbffbeefc80a0a 0xe277ffffff801e1f 0xf13bffffffc00f0f

def z494 : W := mkw 0x00effe6000440000 0x0077ff3000220000 0x182fffe0007f8001 0x0c17fff0003fc000

def z495 : W := mkw 0x00215be4ef93bebe 0x0010adf277c9df5f 0xeff8ffe1ff87ffff 0xf7fc7ff0ffc3ffff

def z496 : W := mkw 0x07f7ff7ddfa04000 0x03fbffbeefd02000 0xf43ffffffff86001 0xfa1ffffffffc3000

def z497 : W := mkw 0x0215dfb5ee83aaaa 0x010aefdaf741d555 0xefffffffff87ffff 0xf7ffffffffc3ffff

def z498 : W := mkw 0x521c8597664d8998 0xa90e42cbb326c4cc 0xc910c79fe6078199 0xe48863cff303c0cc

def z499 : W := mkw 0x06b7af7d57800000 0x035bd7beabc00000 0xe037ffffff800001 0xf01bffffffc00000

def z500 : W := mkw 0x0000000200080100 0x0000000100040080 0x77ff387e1ff87ffe 0xbbff9c3f0ffc3fff

def z501 : W := mkw 0x00005002a80aa1a0 0x00002801540550d0 0x9dbff01ff87fe1e0 0xcedff80ffc3ff0f0

def z502 : W := mkw 0xe95ef01bb86ee7e0 0x74af780ddc3773f0 0x9fbff01ff87fe7e0 0xcfdff80ffc3ff3f0

def z503 : W := mkw 0x38effee811777e44 0x1c77ff7408bbbf22 0x7fffffe01fffffff 0xbffffff00fffffff

def z504 : W := mkw 0x0357ad1d56000000 0x01abd68eab000000 0xc037cf9fe6000001 0xe01be7cff3000000

def z505 : W := mkw 0x4210011f760881d8 0xa108008fbb0440ec 0xc190001ffe0001f8 0xe0c8000fff0000fc

def z506 : W := mkw 0x4210011362088188 0xa1080089b10440c4 0x8110001fe0000180 0xc088000ff00000c0

def z507 : W := mkw 0xade2726899a26660 0x56f139344cd13330 0x2680306019806660 0x134018300cc03330

def z508 : W := mkw 0x521ddd97ee5fb9b8 0xa90eeecbf72fdcdc 0xddbfff9ffe7ff9f9 0xeedfffcfff3ffcfc

def z509 : W := mkw 0x02158f3546800000 0x010ac79aa3400000 0xe037cfffe7800001 0xf01be7fff3c00000

def z510 : W := mkw 0x523fadd7667ddd98 0xa91fd6ebb33eeecc 0xdf3fffffe67fff99 0xef9ffffff33fffcc

def z511 : W := mkw 0x38ccd6a000472a00 0x1c666b5000239500 0x182fc780007f8001 0x0c17e3c0003fc000

def z512 : W := mkw 0x002328cc3503aaaa 0x001194661a81d555 0x6fff387e1f87fffe 0xb7ff9c3f0fc3ffff

def z513 : W := mkw 0x42100117660881dc 0xa108008bb30440ee 0xc1d0001fe60001fe 0xe0e8000ff30000ff

def z514 : W := mkw 0x000053a0ca832a2a 0x000029d065419515 0x66c03fe01f807e7f 0x33601ff00fc03f3f

def z515 : W := mkw 0x401c8013004c0100 0x200e400980260080 0x1007001e00780000 0x0803800f003c0000

def z516 : W := mkw 0x05c0522088800000 0x02e0291044400000 0x0000000000000000 0x0000000000000000

def z517 : W := mkw 0xc95ef01bb86ee1e0 0x64af780ddc3770f0 0xfdbff87fffffe1e0 0xfedffc3ffffff0f0

def z518 : W := mkw 0xc110011bfa8881ea 0x6088008dfd4440f5 0x8190001ff80001e0 0xc0c8000ffc0000f0

def z519 : W := mkw 0x002329ce7739dddc 0x001194e73b9ceeee 0xffffffffffffffff 0xffffffffffffffff

def z520 : W := mkw 0x12010fa446911a1a 0x890087d223488d0d 0x40000f8006001819 0x200007c003000c0c

def z521 : W := mkw 0xb9fffef998777e60 0x5cffff7ccc3bbf30 0x9ebffffff87ffe61 0xcf5ffffffc3fff30

def z522 : W := mkw 0x000052a0a803aaa0 0x000029505401d550 0xeff8ffe1ff87ffff 0xf7fc7ff0ffc3ffff

def z523 : W := mkw 0x401d8817245c9190 0x200ec40b922e48c8 0xd93fc81fe67f9998 0xec9fe40ff33fcccc

def z524 : W := mkw 0x38effeec15777e00 0x1c77ff760abbbf00 0x7ffffffe1fffffff 0xbfffffff0fffffff

def z525 : W := mkw 0x0001080604385554 0x00008403021c2aaa 0x77ff387e1ff87ffe 0xbbff9c3f0ffc3fff

def z526 : W := mkw 0xc95ef013a86ee1a0 0x64af7809d43770d0 0x9d3ff01fe07fe180 0xce9ff80ff03ff0c0

def z527 : W := mkw 0x4710011fff888180 0x2388008fffc440c0 0xe110001fff800180 0xf088000fffc000c0

def z528 : W := mkw 0xdb5cd591ea47a8a8 0xedae6ac8f523d454 0x8800c781e0078001 0x440063c0f003c000

def z529 : W := mkw 0xc95ef01bb86ee1e0 0x64af780ddc3770f0 0x9fbff87ff87fffe0 0xcfdffc3ffc3ffff0

def z530 : W := mkw 0x39fffefd9d777e00 0x1cffff7ecebbbf00 0xfe3ffffffffffe01 0xff1fffffffffff00

def z531 : W := mkw 0xf9dcd7b1eac7aaaa 0x7cee6bd8f563d555 0x8800c781e0078001 0x440063c0f003c000

def z532 : W := mkw 0x8ff7ff7ddfa04040 0x47fbffbeefd02020 0xe037ffffff800001 0xf01bffffffc00000

def z533 : W := mkw 0xc310011ffe0881e0 0x6188008fff0440f0 0xc190001ffe0001e0 0xe0c8000fff0000f0

def z534 : W := mkw 0x50080082205d99ba 0xa8040041102eccdd 0x19c80000007f99fe 0x0ce40000003fccff

def z535 : W := mkw 0x415cd013a84c8180 0x20ae6809d42640c0 0x993fc01fe07f8180 0xcc9fe00ff03fc0c0

def z536 : W := mkw 0x0023294effb8d5fe 0x001194a77fdc6aff 0xf7ff387ffff87ffe 0xfbff9c3ffffc3fff

def z537 : W := mkw 0x72bd8ff7665d9f98 0xb95ec7fbb32ecfcc 0xdb3fcfffe67f9f99 0xed9fe7fff33fcfcc

def z538 : W := mkw 0x521d8d97665d9998 0xa90ec6cbb32ecccc 0xdf3fffffe67fff99 0xef9ffffff33fffcc

def z539 : W := mkw 0x40080082204fabaa 0x200400411027d5d5 0x1fc80000007ffffe 0x0fe40000003fffff

def z540 : W := mkw 0x2ff7ff7ddf822200 0x17fbffbeefc11100 0xe037ffffff800001 0xf01bffffffc00000

def z541 : W := mkw 0x0014801100000000 0x000a400880000000 0x8037c01fe0000000 0xc01be00ff0000000

def z542 : W := mkw 0x0000522088800000 0x0000291044400000 0x2000306019800000 0x100018300cc00000

def z543 : W := mkw 0x38ad8ee000777e00 0x1c56c770003bbf00 0x1e2fcfe0007ffe01 0x0f17e7f0003fff00

def z544 : W := mkw 0x07f7ad5d57000000 0x03fbd6aeab800000 0xe037ffffff800001 0xf01bffffffc00000

def z545 : W := mkw 0x28e2726088a26622 0x1471393044513311 0x26c0306019806666 0x136018300cc03333

def z546 : W := mkw 0xc9def63bb86ee1e0 0x64ef7b1ddc3770f0 0x9dbff79ff87fe1e1 0xcedffbcffc3ff0f0

def z547 : W := mkw 0x3afffff546777e00 0x1d7ffffaa33bbf00 0xde3fffffe67ffe01 0xef1ffffff33fff00

def z548 : W := mkw 0x4710011f77088198 0xa388008fbb8440cc 0xc110001fe6000198 0xe088000ff30000cc

def z549 : W := mkw 0x40080082204d8988 0x200400411026c4c4 0x19080000007f9998 0x0c840000003fcccc

def z550 : W := mkw 0x00e7ff6cdf800000 0x0073ffb66fc00000 0xe037ffffff800001 0xf01bffffffc00000

def z551 : W := mkw 0x30a37ee000337e00 0x1851bf700019bf00 0x1e2fffe0007ffe01 0x0f17fff0003fff00

def z552 : W := mkw 0x401c8013204c8180 0x200e4009902640c0 0x9dbff01ff87fe1e0 0xcedff80ffc3ff0f0

def z553 : W := mkw 0x50080082207ddddc 0xa8040041103eeeee 0x19080000007f9998 0x0c840000003fcccc

def z554 : W := mkw 0x382facc000777e00 0x1c17d660003bbf00 0x1e2fffe0007ffe01 0x0f17fff0003fff00

def z555 : W := mkw 0x00a10e6000000000 0x0050873000000000 0x00000fe000000001 0x000007f000000000

def z556 : W := mkw 0x38ccd6a000573a00 0x1c666b50002b9d00 0x1808c780007f9801 0x0c0463c0003fcc00

def z557 : W := mkw 0x2ff7ff7ddfa26644 0x17fbffbeefd13322 0xe6f7ffffff806667 0xf37bffffffc03333

def z558 : W := mkw 0x3000008000111e00 0x1800004000088f00 0x0200000000001e00 0x0100000000000f00

def z559 : W := mkw 0x0001098446111818 0x000084c223088c0c 0x40000f8006001819 0x200007c003000c0c

def z560 : W := mkw 0x07f7fe7d9d000000 0x03fbff3ece800000 0x8037fffff8000001 0xc01bfffffc000000

def z561 : W := mkw 0x52080186665d9998 0xa90400c3332ecccc 0x59080000067f9998 0x2c840000033fcccc

def z562 : W := mkw 0x0215dd15ce000000 0x010aee8ae7000000 0xc037ff9ffe000001 0xe01bffcfff000000

def z563 : W := mkw 0x8962726899a26666 0x44b139344cd13333 0x26c0306019806666 0x136018300cc03333

def z564 : W := mkw 0xf9ea72eab87fffe0 0x7cf539755c3ffff0 0x1f883060187fffe0 0x0fc418300c3ffff0

def z565 : W := mkw 0x38effee000777e18 0x9c77ff70003bbf0c 0x1e2fffe0007ffe19 0x0f17fff0003fff0c

def z566 : W := mkw 0xc95ea01b306ee1e0 0x64af500d983770f0 0x9dbfc01fe07fe1e0 0xcedfe00ff03ff0f0

def z567 : W := mkw 0x0023284e15284140 0x001194270a9420a0 0x77ff387e1ff87ffe 0xbbff9c3f0ffc3fff

def z568 : W := mkw 0x0023284811305444 0x0011942408982a22 0x36ef386019f87e66 0x1b779c300cfc3f33

def z569 : W := mkw 0x0710011fff8881fe 0x0388008fffc440ff 0xe1d0001fff8001fe 0xf0e8000fffc000ff

def z570 : W := mkw 0xc710011fff8881ea 0x6388008fffc440f5 0xe1d0001fff8001fe 0xf0e8000fffc000ff

def z571 : W := mkw 0x38effee000777e00 0x1c77ff70003bbf00 0x1e0fc780007ffe01 0x0f07e3c0003fff00

def z572 : W := mkw 0x50080182625d9998 0xa80400c1312ecccc 0xd938cf81e67f9999 0xec9c67c0f33fcccc

def z573 : W := mkw 0x07158d15ce800000 0x038ac68ae7400000 0xc037cf9fe6000001 0xe01be7cff3000000

def z574 : W := mkw 0x12232dcc57315c5c 0x891196e62b98ae2e 0x66c03fe01f807e7f 0x33601ff00fc03f3f

def z575 : W := mkw 0x10efacc000551800 0x0877d660002a8c00 0x182fcf80007f9801 0x0c17e7c0003fcc00

def z576 : W := mkw 0xc81ea01b306ee1e0 0x640f500d983770f0 0x9dbff01ff87fe1e0 0xcedff80ffc3ff0f0

def z577 : W := mkw 0x0214851142000000 0x010a4288a1000000 0x8037c79fe0000001 0xc01be3cff0000000

def z578 : W := mkw 0x42100117ee888198 0xa108008bf74440cc 0xe110001fff800198 0xf088000fffc000cc

def z579 : W := mkw 0x27f7ff7ddf800600 0x13fbffbeefc00300 0xe237ffffff800601 0xf11bffffffc00300

def z580 : W := mkw 0x38e37ee000337e00 0x1c71bf700019bf00 0x06003fe000007e01 0x03001ff000003f00

def z581 : W := mkw 0x4210011766088198 0xa108008bb30440cc 0xe1d0001fff8001fe 0xf0e8000fffc000ff

def z582 : W := mkw 0x521d8d97665d9998 0xa90ec6cbb32ecccc 0xd837cf9fe67f8001 0xec1be7cff33fc000

def z583 : W := mkw 0x421d8d17664c8198 0xa10ec68bb32640cc 0xd93fcf9fe67f8199 0xec9fe7cff33fc0cc

def z584 : W := mkw 0x38effee000777e00 0x1c77ff70003bbf00 0x1fefffe0007fffff 0x0ff7fff0003fffff

def z585 : W := mkw 0xc710011fff8881f4 0x6388008fffc440fa 0xe1d0001fff8001fe 0xf0e8000fffc000ff

def z586 : W := mkw 0x38a95ee000777e00 0x1c54af70003bbf00 0x1e28ffe0007ffe01 0x0f147ff0003fff00

def z587 : W := mkw 0x07f7ad5ddf800000 0x03fbd6aeefc00000 0xe037cf9fff800001 0xf01be7cfffc00000

def z588 : W := mkw 0xf8080082207fffea 0x7c040041103ffff5 0x1fc80000007ffffe 0x0fe40000003fffff

def z589 : W := mkw 0xd94a708ab87ff9f8 0xeca538455c3ffcfc 0x1d883000187ff9f8 0x0ec418000c3ffcfc

def z590 : W := mkw 0x12210fe447911e1e 0x891087f223c88f0f 0x62400fe007801e1f 0x312007f003c00f0f

def z591 : W := mkw 0x0023284e15385554 0x001194270a9c2aaa 0x1007001e00780000 0x0803800f003c0000

def z592 : W := mkw 0x4010011362088188 0x20080089b10440c4 0xc110001fe6000198 0xe088000ff30000cc

def z593 : W := mkw 0xc95ef3bbfaefebea 0x64af79ddfd77f5f5 0x9dbff79ff87fe1e1 0xcedffbcffc3ff0f0

def z594 : W := mkw 0x0001080404000000 0x0000840202000000 0x4037081e06000000 0xa01b840f03000000

def z595 : W := mkw 0x0237ad5f57385554 0x011bd6afab9c2aaa 0xf7fffffffff87fff 0xfbfffffffffc3fff

def z596 : W := mkw 0x07e37f6cdf800000 0x03f1bfb66fc00000 0x60003fe01f800001 0x30001ff00fc00000

def z597 : W := mkw 0x0000522000022200 0x0000291000011100 0x0600306000006600 0x0300183000003300

def z598 : W := mkw 0x0de2726899a26000 0x06f139344cd13000 0x2400306019806000 0x120018300cc03000

def z599 : W := mkw 0x000052a0a883aaaa 0x000029505441d555 0x2fc830601987fffe 0x17e418300cc3ffff

def z600 : W := mkw 0x47ffff7fffcc8180 0x23ffffbfffe640c0 0xf93fffffffff8181 0xfc9fffffffffc0c0

def z601 : W := mkw 0xc95ef01bb86ee1e0 0x64af780ddc3770f0 0xbffff07ff9ffe7e6 0xdffff83ffcfff3f3

def z602 : W := mkw 0xdb5cd7b1eac7aaaa 0xedae6bd8f563d555 0x8800c781e0078001 0x440063c0f003c000

def z603 : W := mkw 0x38ea72e000777e00 0x1c753970003bbf00 0x1e083060007ffe00 0x0f041830003fff00

def z604 : W := mkw 0xd31d8d9ffe5d99f8 0xe98ec6cfff2eccfc 0xd9bfcf9ffe7f99f9 0xecdfe7cfff3fccfc

def z605 : W := mkw 0x02158d9566018888 0x010ac6cab300c444 0xc93fcf9fe6079999 0xe49fe7cff303cccc

def z606 : W := mkw 0x411c801bb84c8180 0x208e400ddc2640c0 0x993fc01ff87f8180 0xcc9fe00ffc3fc0c0

def z607 : W := mkw 0x40080002204c8180 0x20040001102640c0 0x19080000007f8180 0x0c840000003fc0c0

def z608 : W := mkw 0xc97ef05bb96ee1e0 0x64bf782ddcb770f0 0xbdbff07ff9ffe1e0 0xdedff83ffcfff0f0

def z609 : W := mkw 0x100d8c8404551810 0x0806c642022a8c08 0x582fcf80067f9819 0x2c17e7c0033fcc0c

def z610 : W := mkw 0x12158d1546101010 0x890ac68aa3080808 0xc037cf9fe6000001 0xe01be7cff3000000

def z611 : W := mkw 0xdb5ef59bfa6fe9e8 0xedaf7acdfd37f4f4 0x9dbff79ff87fe1e1 0xcedffbcffc3ff0f0

def z612 : W := mkw 0x721d8d97665d9f98 0xb90ec6cbb32ecfcc 0xdb3fcf9fe67f9f99 0xed9fe7cff33fcfcc

def z613 : W := mkw 0x50080082205fbb98 0xa8040041102fddcc 0x1f080000007fff98 0x0f840000003fffcc

def z614 : W := mkw 0x07d4d731ca800000 0x03ea6b98e5400000 0x8037c79fe0000001 0xc01be3cff0000000

def z615 : W := mkw 0x521c859162458888 0xa90e42c8b122c444 0xc938cf81e6079999 0xe49c67c0f303cccc

def z616 : W := mkw 0xc95ea01bb86ee1e0 0x64af500ddc3770f0 0x9d9f001ff87fe1e0 0xcecf800ffc3ff0f0

def z617 : W := mkw 0xa9f7fe7998226660 0x54fbff3ccc113330 0x86b7fffff8006661 0xc35bfffffc003330

def z618 : W := mkw 0x100d8c8000551818 0x8806c640002a8c0c 0x182fcf80007f9819 0x0c17e7c0003fcc0c

def z619 : W := mkw 0x17ffacdd15551800 0x0bffd66e8aaa8c00 0x182fcf9e007f9801 0x0c17e7cf003fcc00

def z620 : W := mkw 0x38eef6e000777e00 0x1c777b70003bbf00 0x1e08f7e0007ffe01 0x0f047bf0003fff00

def z621 : W := mkw 0x28e7fe6000226600 0x1473ff3000113300 0x0627ffe000006601 0x0313fff000003300

def z622 : W := mkw 0xf8080082207ffff8 0xfc040041103ffffc 0x1f880000007ffff8 0x0fc40000003ffffc

def z623 : W := mkw 0x16810fa446911818 0x8b4087d223488c0c 0x40000f8006001819 0x200007c003000c0c

def z624 : W := mkw 0x4356f11ffe088198 0xa1ab788fff0440cc 0xc137f01ffe000198 0xe09bf80fff0000cc

def z625 : W := mkw 0x28e37a6000327600 0x1471bd3000193b00 0x162f386000787e00 0x0b179c30003c3f00

def z626 : W := mkw 0x521d8d17665c9198 0xa90ec68bb32e48cc 0xd117001fe6780198 0xe88b800ff33c00cc

def z627 : W := mkw 0x3fffff7ddff67600 0x1fffffbeeffb3b00 0xf637fffffff86601 0xfb1bfffffffc3300

def z628 : W := mkw 0x401cd3b3eacfabaa 0x200e69d9f567d5d5 0xffffffffffffffff 0xffffffffffffffff

def z629 : W := mkw 0x4310011ffe088198 0xa188008fff0440cc 0xc110001ffe000198 0xe088000fff0000cc

def z630 : W := mkw 0x0000522000000000 0x0000291000000000 0x0020ffe000000001 0x00107ff000000000

def z631 : W := mkw 0x38effee000777e00 0x1c77ff70003bbf00 0x1827ffe0007f8001 0x0c13fff0003fc000

def z632 : W := mkw 0x102facc000755c00 0x0817d660003aae00 0x182fcf80007f9801 0x0c17e7c0003fcc00

def z633 : W := mkw 0x07d6f739da800000 0x03eb7b9ced400000 0xe037ffffff800001 0xf01bffffffc00000

def z634 : W := mkw 0x0000008220199998 0x00000041100ccccc 0x19080000007f9998 0x0c840000003fcccc

def z635 : W := mkw 0x08effee000676a00 0x0477ff700033b500 0x1e2fffe0007ffe01 0x0f17fff0003fff00

def z636 : W := mkw 0x50080082207ddd98 0xa8040041103eeecc 0x1f080000007fff98 0x0f840000003fffcc

def z637 : W := mkw 0x07f7ff7ddf901400 0x03fbffbeefc80a00 0xe237ffffff801e01 0xf11bffffffc00f00

def z638 : W := mkw 0xc95ef23bb86ee1e0 0x64af791ddc3770f0 0x9dbffffff87fe1e1 0xcedffffffc3ff0f0

def z639 : W := mkw 0x03f7ff7dde000000 0x01fbffbeef000000 0xc037fffffe000001 0xe01bffffff000000

def z640 : W := mkw 0x3dfffef999f77e00 0x1effff7cccfbbf00 0xbe3ffffff9fffe01 0xdf1ffffffcffff00

def z641 : W := mkw 0xc3100117ee0881b8 0xe188008bf70440dc 0xc110001fe6000198 0xe088000ff30000cc

def z642 : W := mkw 0x07f7ff7ddf901010 0x03fbffbeefc80808 0xe037ffffff801819 0xf01bffffffc00c0c

def z643 : W := mkw 0x05e37a6e9db85554 0x02f1bd374edc2aaa 0x77ff387e1ff87ffe 0xbbff9c3f0ffc3fff

def z644 : W := mkw 0x521d8d97665d99ba 0xa90ec6cbb32eccdd 0xd9ffcf9fe67f99ff 0xecffe7cff33fccff

def z645 : W := mkw 0x4211091766189198 0xa108848bb30c48cc 0xd13f081fe6781998 0xe89f840ff33c0ccc

def z646 : W := mkw 0x50080082207dd9d8 0xa8040041103eecec 0x1d880000007ff9f8 0x0ec40000003ffcfc

def z647 : W := mkw 0x07f7ff7ddf800404 0x03fbffbeefc00202 0xe277ffffff800607 0xf13bffffffc00303

def z648 : W := mkw 0x2fffff7ddfe66600 0x17ffffbeeff33300 0xfe3fffffffffe601 0xff1ffffffffff300

def z649 : W := mkw 0xc95cd01bb84ea1e0 0x64ae680ddc2750f0 0x99bfc01ff87f81e0 0xccdfe00ffc3fc0f0

def z650 : W := mkw 0x8942722898a26262 0x44a139144c513131 0x0480300018006060 0x024018000c003030

def z651 : W := mkw 0x8942722898a26060 0x44a139144c513030 0x2480306019806060 0x124018300cc03030

def z652 : W := mkw 0x06958f3546800000 0x034ac79aa3400000 0xc037cf9fe6000001 0xe01be7cff3000000

def z653 : W := mkw 0x38effee405777e14 0x1c77ff7202bbbf0a 0x7fffffe01fffffff 0xbffffff00fffffff

def z654 : W := mkw 0x38effee404777e00 0x1c77ff72023bbf00 0x5e3ffffe067ffe01 0xaf1fffff033fff00

def z655 : W := mkw 0x00000180ea8188aa 0x000000c07540c455 0xeff8ffe1ff87ffff 0xf7fc7ff0ffc3ffff

def z656 : W := mkw 0x8956f01998226060 0x44ab780ccc113030 0x84b7f01ff8006060 0xc25bf80ffc003030

def z657 : W := mkw 0x29e2726898226600 0x14f139344c113300 0x0600306018006600 0x030018300c003300

def z658 : W := mkw 0x12010d8446111818 0x890086c223088c0c 0x62400fe007801e1f 0x312007f003c00f0f

def z659 : W := mkw 0x12210dc447111818 0x891086e223888c0c 0x60000fe007801819 0x300007f003c00c0c

def z660 : W := mkw 0xc95ef01bb86ee1e0 0x64af780ddc3770f0 0x9d8fc01fe07fe1e0 0x4ec7e00ff03ff0f0

def z661 : W := mkw 0x380d8c8000755c00 0x1c06c640003aae00 0x182fcf80007f9801 0x0c17e7c0003fcc00

def z662 : W := mkw 0x7afffef100777e00 0xbd7fff78803bbf00 0x1e2fffe0007ffe01 0x0f17fff0003fff00

def z663 : W := mkw 0x403ea05b316cc5c4 0x201f502d98b662e2 0xbffff07ff9ffe7e6 0xdffff83ffcfff3f3

def z664 : W := mkw 0x37f7fffddf911e00 0x1bfbfffeefc88f00 0xe237ffffff801e01 0xf11bffffffc00f00

def z665 : W := mkw 0xf8effee2207fffe0 0x7c77ff71103ffff0 0x1fafffe0007fffe1 0x0fd7fff0003ffff0

def z666 : W := mkw 0x521d8c97245d9990 0xa90ec64b922eccc8 0x993fcf9fe07f9981 0xcc9fe7cff03fccc0

def z667 : W := mkw 0x02158c1504000000 0x010ac60a82000000 0x0007001e00000000 0x0003800f00000000

def z668 : W := mkw 0x07d4d73ddf800000 0x03ea6b9eefc00000 0xe030ffffff800001 0xf0187fffffc00000

def z669 : W := mkw 0x521d8d97665d9b9a 0xa90ec6cbb32ecdcd 0xdb7fcf9fe67f9f9f 0xedbfe7cff33fcfcf

def z670 : W := mkw 0x521d8d97665d9998 0xa90ec6cbb32ecccc 0xfb7fcfffe7ff9f9f 0xfdbfe7fff3ffcfcf

def z671 : W := mkw 0xc310011f760881d8 0xe188008fbb0440ec 0xc110001fe6000198 0xe088000ff30000cc

def z672 : W := mkw 0x4233295f77088198 0xa11994afbb8440cc 0xe137387fff800198 0xf09b9c3fffc000cc

def z673 : W := mkw 0x102d8cc405551c14 0x0816c66202aa8e0a 0x7a6fcfe007ff9e1f 0x3d37e7f003ffcf0f

def z674 : W := mkw 0xc95ef01bb86ee1e0 0x64af780ddc3770f0 0x9c2ff01fe07fe000 0x4e17f80ff03ff000

def z675 : W := mkw 0x07f2737ddf800000 0x03f939beefc00000 0xe030ffffff800001 0xf0187fffffc00000

def z676 : W := mkw 0x05f7fe7999800000 0x02fbff3cccc00000 0xa037fffff9800001 0xd01bfffffcc00000

def z677 : W := mkw 0xcfdef73bfaeee1e0 0x67ef7b9dfd7770f0 0x9dbff79ff87fe1e1 0xcedffbcffc3ff0f0

def z678 : W := mkw 0x500d8c82205d9998 0xa806c641102ecccc 0x192fcf80007f9999 0x0c97e7c0003fcccc

def z679 : W := mkw 0xcddef23bb8eee1e0 0x66ef791ddc7770f0 0x9dbff01ff87fe1e0 0xcedff80ffc3ff0f0

def z680 : W := mkw 0x4211091766189198 0xa108848bb30c48cc 0xc110081fe6001998 0xe088040ff3000ccc

def z681 : W := mkw 0x45fef27bb9cc8180 0x22ff793ddce640c0 0xb93ff07ff9ff8180 0xdc9ff83ffcffc0c0

def z682 : W := mkw 0x38efaee000755e00 0x1c77d770003aaf00 0x1a2fcfe0007f9e01 0x0d17e7f0003fcf00

def z683 : W := mkw 0x16a10fe447911c1c 0x8b5087f223c88e0e 0x62400fe007801e1f 0x312007f003c00f0f

def z684 : W := mkw 0x07f7ff7ddf800000 0x03fbffbeefc00000 0xe13fffffff801999 0xf09fffffffc00ccc

def z685 : W := mkw 0x0014811142000000 0x000a4088a1000000 0xc037cf9fe6000001 0xe01be7cff3000000

def z686 : W := mkw 0x0021084e15181554 0x001084270a8c0aaa 0x63d0087e1f801ffe 0xb1e8043f0fc00fff

def z687 : W := mkw 0x521d8d97665d9998 0xa90ec6cbb32ecccc 0xd807cf9fe67f9819 0x6c03e7cff33fcc0c

def z688 : W := mkw 0x36a10fe447911e0a 0x1b5087f223c88f05 0x62400fe007801e1f 0x312007f003c00f0f

def z689 : W := mkw 0x02158d1d57000000 0x010ac68eab800000 0xe037cf9fff800001 0xf01be7cfffc00000

def z690 : W := mkw 0x00010ba446911a1a 0x000085d223488d0d 0x62400fe007801e1f 0x312007f003c00f0f

def z691 : W := mkw 0x521d8d97665d9980 0x290ec6cbb32eccc0 0xd93fcf9fe67f9981 0xec9fe7cff33fccc0

def z692 : W := mkw 0x0000010042000000 0x0000008021000000 0xc030cf81e6000001 0xe01867c0f3000000

def z693 : W := mkw 0x100d8c8000551800 0x0806c640002a8c00 0x1807c780007f8001 0x0c03e3c0003fc000

def z694 : W := mkw 0x38efaee000777e00 0x1c77d770003bbf00 0x1e0f0fe0007ffe01 0x0f0787f0003fff00

def z695 : W := mkw 0x0023284a10385540 0x00119425081c2aa0 0x77ff387e1ff87ffe 0xbbff9c3f0ffc3fff

def z696 : W := mkw 0x521ddfb7665fbb98 0xa90eefdbb32fddcc 0xdf3fffffe67fff99 0xef9ffffff33fffcc

def z697 : W := mkw 0x0023284e15080154 0x001194270a8400aa 0x61f7387e1f8001fe 0xb0fb9c3f0fc000ff

def z698 : W := mkw 0x38effee000777e00 0x1c77ff70003bbf00 0x7e3fffe01ffffe01 0xbf1ffff00fffff00

def z699 : W := mkw 0x561d8d9767dd9998 0xab0ec6cbb3eecccc 0xf93fcf9fe7ff9999 0xfc9fe7cff3ffcccc

def z700 : W := mkw 0x02b58f7546000000 0x015ac7baa3000000 0xc037cfffe6000001 0xe01be7fff3000000

def z701 : W := mkw 0x7adddfb7665fbb98 0xbd6eefdbb32fddcc 0xd93fcf9fe67f9999 0xec9fe7cff33fcccc

def z702 : W := mkw 0x07d58d1546000000 0x03eac68aa3000000 0xc037cf9fe6000001 0xe01be7cff3000000

def z703 : W := mkw 0xcb5ef11ffe6ee1f8 0xe5af788fff3770fc 0xddbff01ffe7fe1f8 0xeedff80fff3ff0fc

def z704 : W := mkw 0x47f7ff7fff888198 0xa3fbffbfffc440cc 0xe137ffffff800199 0xf09bffffffc000cc

def z705 : W := mkw 0x38effee000777e00 0x1c77ff70003bbf00 0x182fcf80007f9801 0x0c17e7c0003fcc00

def z706 : W := mkw 0x52fffff7665d9998 0xa97ffffbb32ecccc 0xd93fffffe67f9999 0xec9ffffff33fcccc

def z707 : W := mkw 0x3deffee899f77e22 0x1ef7ff744cfbbf11 0x3eefffe019fffe67 0x1f77fff00cffff33

def z708 : W := mkw 0x0710533ddf800000 0x0388299eefc00000 0xe010c79fff800001 0xf00863cfffc00000

def z709 : W := mkw 0xc97ef05bb96ee5e4 0x64bf782ddcb772f2 0xfffff87ffffffffe 0xfffffc3fffffffff

def z710 : W := mkw 0x07f7ff7ddfa04444 0x03fbffbeefd02222 0xe6f7ffffff806667 0xf37bffffffc03333

def z711 : W := mkw 0x12010d844711181c 0x890086c223888c0e 0x60400f800780181f 0x302007c003c00c0f

def z712 : W := mkw 0xc95ef23bb8eee3e2 0x64af791ddc7771f1 0x9dbff01ff87fe1e0 0xcedff80ffc3ff0f0

def z713 : W := mkw 0x000053aeff8babfe 0x000029d77fc5d5ff 0xeff8ffffff87ffff 0xf7fc7fffffc3ffff

def z714 : W := mkw 0x501c8493204d8980 0x280e42499026c4c0 0x993fc79fe07f8181 0xcc9fe3cff03fc0c0

def z715 : W := mkw 0x07b10f7ddf800000 0x03d887beefc00000 0xe0100fffff800001 0xf00807ffffc00000

def z716 : W := mkw 0x07d5df3ddf800000 0x03eaef9eefc00000 0xe037cf9fff800001 0xf01be7cfffc00000

def z717 : W := mkw 0x3fffff7ddfc40000 0x1fffffbeefe20000 0xe037ffffff800001 0xf01bffffffc00000

def z718 : W := mkw 0x0022204a11284544 0x00111025089422a2 0x77ff387e1ff87ffe 0xbbff9c3f0ffc3fff

def z719 : W := mkw 0x501c8093205d9998 0xa80e4049902ecccc 0x993fc01fe07f9998 0xcc9fe00ff03fcccc

def z720 : W := mkw 0x100d8c8000551800 0x0806c640002a8c00 0x1e2fffe0007ffe01 0x0f17fff0003fff00

def z721 : W := mkw 0x07f2737ddf800000 0x03f939beefc00000 0xe010307fff800000 0xf008183fffc00000

def z722 : W := mkw 0xda1d8d97667ff9f8 0xed0ec6cbb33ffcfc 0xddbfcf9fe67ff9f9 0xeedfe7cff33ffcfc

def z723 : W := mkw 0x000003a042810a0a 0x000001d021408505 0x67f83fe01f807fff 0xb3fc1ff00fc03fff

def z724 : W := mkw 0x38effee811777e00 0x1c77ff7408bbbf00 0x3e2fffe019fffe01 0x1f17fff00cffff00

def z725 : W := mkw 0x9b437d8cde337878 0xcda1bec66f19bc3c 0x44803f801e007879 0x22401fc00f003c3c

def z726 : W := mkw 0xe9fef27bb8eee7e2 0x74ff793ddc7773f1 0xbffff07ff9ffe7e6 0xdffff83ffcfff3f3

def z727 : W := mkw 0x05e2726899a04444 0x02f139344cd02222 0x26c0306019806666 0x136018300cc03333

def z728 : W := mkw 0x8ff7ff7ddf822020 0x47fbffbeefc11010 0xe037ffffff800001 0xf01bffffffc00000

def z729 : W := mkw 0x521d8d97465d1918 0xa90ec6cba32e8c8c 0x50070f9e06781819 0x280387cf033c0c0c

def z730 : W := mkw 0x3afffef504777e00 0x1d7fff7a823bbf00 0x1e2ffffe007ffe01 0x0f17ffff003fff00

def z731 : W := mkw 0x5000008220199998 0xa8000041100ccccc 0x0100000000001998 0x0080000000000ccc

def z732 : W := mkw 0x38effee000777e00 0x1c77ff70003bbf00 0x1a07cfe0007f9e01 0x0d03e7f0003fcf00

def z733 : W := mkw 0x38effee001777e04 0x1c77ff7000bbbf02 0x3e6fffe001fffe07 0x1f37fff000ffff03

def z734 : W := mkw 0x30addee000573e00 0x1856ef70002b9f00 0x1e2fffe0007ffe01 0x0f17fff0003fff00

def z735 : W := mkw 0x0714851ddf800000 0x038a428eefc00000 0xe010c79fff800001 0xf00863cfffc00000

def z736 : W := mkw 0x3fdcd7b1eac7aaaa 0x1fee6bd8f563d555 0x8800c781e0078001 0x440063c0f003c000

def z737 : W := mkw 0x50090986665d9998 0xa80484c3332ecccc 0xd93fcf9fe67f9999 0xec9fe7cff33fcccc

def z738 : W := mkw 0x084ef22000666000 0x0427791000333000 0x1c2fffe0007fe001 0x0e17fff0003ff000

def z739 : W := mkw 0x07b32f7ddf800000 0x03d997beefc00000 0xe0373fffff800001 0xf01b9fffffc00000

def z740 : W := mkw 0x1000008000111818 0x8800004000088c0c 0x0000000000001818 0x0000000000000c0c

def z741 : W := mkw 0x05e2726899822222 0x02f139344cc11111 0x26c0306019806666 0x136018300cc03333

def z742 : W := mkw 0x521c8517664c8198 0xa90e428bb32640cc 0xc110001fe6000198 0xe088000ff30000cc

def z743 : W := mkw 0x07f7fe7d15000000 0x03fbff3e8a800000 0x0027fffe00000001 0x0013ffff00000000

def z744 : W := mkw 0x12015fa4ce933a3a 0x8900afd267499d1d 0x66c03fe01f807e7f 0x33601ff00fc03f3f

def z745 : W := mkw 0x423109576718959c 0xa11884abb38c4ace 0xe350087fe7801f9e 0xf1a8043ff3c00fcf

def z746 : W := mkw 0x3fffac5d15745400 0x1fffd62e8aba2a00 0x1007001e00780000 0x0803800f003c0000

def z747 : W := mkw 0x0237ad5d57000000 0x011bd6aeab800000 0xc037cf9fe6000001 0xe01be7cff3000000

def z748 : W := mkw 0x12210dc446111c18 0x891086e223088e0c 0x42000fe006001e19 0x210007f003000f0c

def z749 : W := mkw 0x0000000200080100 0x0000000100040080 0x113f001e00780180 0x889f800f003c00c0

def z750 : W := mkw 0xbdeffee899f77e60 0x5ef7ff744cfbbf30 0x3eafffe019fffe61 0x1f57fff00cffff30

def z751 : W := mkw 0x07f7ff7ddf800000 0x03fbffbeefc00000 0xa007f7fff9800001 0x5003fbfffcc00000

def z752 : W := mkw 0x894053a0ea83aaaa 0x44a029d07541d555 0xeff8ffe1ff87ffff 0xf7fc7ff0ffc3ffff

def z753 : W := mkw 0x12010d8446111818 0x890086c223088c0c 0x0000078000000001 0x000003c000000000

def z754 : W := mkw 0x521d8c17245c9190 0xa90ec60b922e48c8 0x993fc01fe07f8180 0xcc9fe00ff03fc0c0

def z755 : W := mkw 0xd8080082207ff9e0 0x6c040041103ffcf0 0x1d880000007ff9e0 0x0ec40000003ffcf0

def z756 : W := mkw 0x2af7ff7546226600 0x157bffbaa3113300 0xc637ffffe6006601 0xe31bfffff3003300

def z757 : W := mkw 0x521c8413204c8180 0xa90e4209902640c0 0x993fc01fe07f8180 0xcc9fe00ff03fc0c0

def z758 : W := mkw 0x000d8c0000440000 0x0006c60000220000 0x182fcf80007f8001 0x0c17e7c0003fc000

def z759 : W := mkw 0x06b10f7547800000 0x035887baa3c00000 0xe0100fffe7800001 0xf00807fff3c00000

def z760 : W := mkw 0xc95ef01bb86cc1c0 0x64af780ddc3660e0 0x993ff01ff87f8180 0xcc9ff80ffc3fc0c0

def z761 : W := mkw 0x56bd8ff767dd9998 0xab5ec7fbb3eecccc 0xf93fcfffe7ff9999 0xfc9fe7fff3ffcccc

def z762 : W := mkw 0xc97ef05bb86ee5e0 0x64bf782ddc3772f0 0x9fbff07ff87fe7e0 0xcfdff83ffc3ff3f0

def z763 : W := mkw 0x28eef26000666600 0x1477793000333300 0x1e2ff060007fe600 0x0f17f830003ff300

def z764 : W := mkw 0x38ea72e000777e00 0x1c753970003bbf00 0x1e28ffe0007ffe01 0x0f147ff0003fff00

def z765 : W := mkw 0x0177fb7ddf800000 0x00bbfdbeefc00000 0xe037ffffff800001 0xf01bffffffc00000

def z766 : W := mkw 0x0023294c57000000 0x001194a62b800000 0xe037ffffff800001 0xf01bffffffc00000

def z767 : W := mkw 0x17ffff7ddfd41000 0x0bffffbeefea0800 0xf037fffffff80001 0xf81bfffffffc0000

def z768 : W := mkw 0x17f7ff7ddf901010 0x8bfbffbeefc80808 0xe037ffffff800001 0xf01bffffffc00000

def z769 : W := mkw 0x00237be0eab3feaa 0x0011bdf07559ff55 0xffffffe1ffffffff 0xfffffff0ffffffff

def z770 : W := mkw 0x000000822039dddc 0x00000041101ceeee 0x1fc80000007ffffe 0x0fe40000003fffff

def z771 : W := mkw 0x00215844ad12b4b4 0x0010ac2256895a5a 0xeff8f861ff87fffe 0xf7fc7c30ffc3ffff

def z772 : W := mkw 0x38effee088f77e22 0x1c77ff70447bbf11 0x7fffffe01fffffff 0xbffffff00fffffff

def z773 : W := mkw 0xc0000102ea8881ea 0x60000081754440f5 0xe1d00001ff8001fe 0xf0e80000ffc000ff

def z774 : W := mkw 0x10effee000573a00 0x0877ff70002b9d00 0x1e2fffe0007ffe01 0x0f17fff0003fff00

def z775 : W := mkw 0x0000008000010800 0x0000004000008400 0x0828cf8000079801 0x041467c00003cc00

def z776 : W := mkw 0x8942722898226260 0x44a139144c113130 0x0680306018006660 0x034018300c003330

def z777 : W := mkw 0x0023284c15305454 0x001194260a982a2a 0x66c038601f807e7e 0x33601c300fc03f3f

def z778 : W := mkw 0x02158d1546000000 0x010ac68aa3000000 0xe037ffffff800001 0xf01bffffffc00000

def z779 : W := mkw 0x02158d1546101010 0x010ac68aa3080808 0xc037cf9fe6001819 0xe01be7cff3000c0c

def z780 : W := mkw 0x07f7ff7ddf800000 0x03fbffbeefc00000 0xc037cf9fe6000001 0xe01be7cff3000000

def z781 : W := mkw 0xc95ef01bb84ea1a0 0x64af780ddc2750d0 0x993ff01ff87f8180 0xcc9ff80ffc3fc0c0

def z782 : W := mkw 0x3deffee899f77e44 0x1ef7ff744cfbbf22 0x3eefffe019fffe67 0x1f77fff00cffff33

def z783 : W := mkw 0xe9fef27bb96ee7e4 0x74ff793ddcb773f2 0xbffff07ff9ffe7e6 0xdffff83ffcfff3f3

def z784 : W := mkw 0x38effee000676a00 0x1c77ff700033b500 0x1c2fffe0007fe001 0x0e17fff0003ff000

def z785 : W := mkw 0x095ef01b986e6140 0x04af780dcc3730a0 0x9dbff01ff87fe1e0 0xcedff80ffc3ff0f0

def z786 : W := mkw 0x32a10fe446111e00 0x195087f223088f00 0x42000fe006001e01 0x210007f003000f00

def z787 : W := mkw 0xc11c8013a84c81a0 0x608e4009d42640d0 0x993fc01fe07f8180 0xcc9fe00ff03fc0c0

def z788 : W := mkw 0x4000000220088198 0xa0000001100440cc 0x0100000000000198 0x00800000000000cc

def z789 : W := mkw 0x084ef08000676800 0x042778400033b400 0x1c2fff80007ff801 0x0e17ffc0003ffc00

def z790 : W := mkw 0x521d8d97665d9998 0xa90ec6cbb32ecccc 0x993fc79fe07f8181 0xcc9fe3cff03fc0c0

def z791 : W := mkw 0x100ddea000551800 0x0806ef50002a8c00 0x182fffe0007f9801 0x0c17fff0003fcc00

def z792 : W := mkw 0x3fffff7ddff67400 0x1fffffbeeffb3a00 0xfc3fffffffffe001 0xfe1ffffffffff000

def z793 : W := mkw 0x05e37b6cdf800000 0x02f1bdb66fc00000 0xe037ffffff800001 0xf01bffffffc00000

def z794 : W := mkw 0x00000100ea8080aa 0x0000008075404055 0xe7f83861ff807ffe 0xf3fc1c30ffc03fff

def z795 : W := mkw 0x02158d1546000000 0x010ac68aa3000000 0xc13fcf9fe6001999 0xe09fe7cff3000ccc

def z796 : W := mkw 0x78ea72e2207fff98 0xbc753971103fffcc 0x1f083060007fff98 0x0f841830003fffcc

def z797 : W := mkw 0x12210dc447111c1c 0x891086e223888e0e 0x40000f8006001819 0x200007c003000c0c

def z798 : W := mkw 0x07f7ff7ddfa04400 0x03fbffbeefd02200 0xe637ffffff806601 0xf31bffffffc03300

def z799 : W := mkw 0x0a5ffd1546666000 0x052ffe8aa3333000 0xdc3fff9fe67fe001 0xee1fffcff33ff000

def z800 : W := mkw 0x38cddea000573a00 0x1c66ef50002b9d00 0x1e2fffe0007ffe01 0x0f17fff0003fff00

def z801 : W := mkw 0x28eef2e000676e00 0x147779700033b700 0x1e2fffe0007ffe01 0x0f17fff0003fff00

def z802 : W := mkw 0xc110011fff8881fe 0x6088008fffc440ff 0xe1d0001fff8001fe 0xf0e8000fffc000ff

def z803 : W := mkw 0x000000802003aaaa 0x000000401001d555 0x6ff838601f87fffe 0xb7fc1c300fc3ffff

def z804 : W := mkw 0x02158d15ce800000 0x010ac68ae7400000 0xe037cf9fff800001 0xf01be7cfffc00000

def z805 : W := mkw 0xc11cd01bb84ea1e0 0x608e680ddc2750f0 0x9dbff01ff87fe1e0 0xcedff80ffc3ff0f0

def z806 : W := mkw 0x0000018042010808 0x000000c021008404 0x40000f8006001819 0x200007c003000c0c

def z807 : W := mkw 0x000cd2a000472a00 0x0006695000239500 0x1e2fffe0007ffe01 0x0f17fff0003fff00

def z808 : W := mkw 0x50080082205d9998 0xa8040041102ecccc 0x7ff838601ffffffe 0xbffc1c300fffffff

def z809 : W := mkw 0x38effee405777e14 0x1c77ff7202bbbf0a 0x1e2fffe0007ffe01 0x0f17fff0003fff00

def z810 : W := mkw 0x100d8d86665d9998 0x0806c6c3332ecccc 0xd93fcf9fe67f9999 0xec9fe7cff33fcccc

def z811 : W := mkw 0x07f7ff7ddf800000 0x03fbffbeefc00000 0xe63fffffff807e01 0xf31fffffffc03f00

def z812 : W := mkw 0x4210011766088198 0xa108008bb30440cc 0xe7f8387fff807ffe 0xf3fc1c3fffc03fff

def z813 : W := mkw 0xf9def41bb86ee1e0 0x7cef7a0ddc3770f0 0x9dbff01ff87fe1e0 0xcedff80ffc3ff0f0

def z814 : W := mkw 0x00000082201bbbba 0x00000041100ddddd 0x1fc80000007ffffe 0x0fe40000003fffff

def z815 : W := mkw 0x05e7fe6899800000 0x02f3ff344cc00000 0x2027ffe019800001 0x1013fff00cc00000

def z816 : W := mkw 0x0215df35ce822222 0x010aef9ae7411111 0xe6f7ffffff806667 0xf37bffffffc03333

def z817 : W := mkw 0x421c8197664d8998 0xa10e40cbb326c4cc 0xd93fcf9fe67f9999 0xec9fe7cff33fcccc

def z818 : W := mkw 0xc112701bb82ae1e0 0x6089380ddc1570f0 0x9dbff01ff87fe1e0 0xcedff80ffc3ff0f0

def z819 : W := mkw 0x38effee810777e40 0x1c77ff74083bbf20 0x1eafffe0187ffe61 0x0f57fff00c3fff30

def z820 : W := mkw 0x2800000000226600 0x1400000000113300 0x0600000000006600 0x0300000000003300

def z821 : W := mkw 0x002273e8fba3eeee 0x001139f47dd1f777 0xeff8ffe1ff87ffff 0xf7fc7ff0ffc3ffff

def z822 : W := mkw 0x38efacc000755c00 0x1c77d660003aae00 0x1807c780007f8001 0x0c03e3c0003fc000

def z823 : W := mkw 0x30a90ee000551e00 0x18548770002a8f00 0x1a080fe0007f9e01 0x0d0407f0003fcf00

def z824 : W := mkw 0xc91c801bb86ee1e0 0x648e400ddc3770f0 0x9dbfc01ff87fe1e0 0xcedfe00ffc3ff0f0

def z825 : W := mkw 0x3ae37fe446337e18 0x9d71bff22319bf0c 0x46003fe006007e19 0x23001ff003003f0c

def z826 : W := mkw 0x521d8d97665d9998 0xa90ec6cbb32ecccc 0xf9ffcf9fffff99ff 0xfcffe7cfffffccff

def z827 : W := mkw 0x521d8d97665d9998 0xa90ec6cbb32ecccc 0xdfffcf9fe67fffff 0xefffe7cff33fffff

def z828 : W := mkw 0x38effee000777e44 0x1c77ff70003bbf22 0x1eefffe0007ffe67 0x0f77fff0003fff33

def z829 : W := mkw 0x12010d8446111818 0x890086c223088c0c 0x67f83fe01f807fff 0xb3fc1ff00fc03fff

def z830 : W := mkw 0x0237ad5546000000 0x011bd6aaa3000000 0xc037ffffe6000001 0xe01bfffff3000000

def z831 : W := mkw 0x380c848000777e00 0x1c064240003bbf00 0x1e08c780007ffe01 0x0f0463c0003fff00

def z832 : W := mkw 0x8de2726899a26464 0x46f139344cd13232 0x26c0306019806666 0x136018300cc03333

def z833 : W := mkw 0x00027328da800000 0x000139946d400000 0xe037ffffff800001 0xf01bffffffc00000

def z834 : W := mkw 0xc95ef019b866e0a0 0x64af780cdc337050 0x9c3ff01ff87fe000 0xce1ff80ffc3ff000

def z835 : W := mkw 0x535ffd9ffe5d9998 0xa9affecfff2ecccc 0xd93fff9ffe7f9999 0xec9fffcfff3fcccc

def z836 : W := mkw 0xe9fef05bb86ee5e0 0x74ff782ddc3772f0 0x9dbff01ff87fe1e0 0xcedff80ffc3ff0f0

def z837 : W := mkw 0x5a5ffd97667ff998 0xad2ffecbb33ffccc 0xdd3fff9fe67ff999 0xee9fffcff33ffccc

def z838 : W := mkw 0x38eddee000777e00 0x1c76ef70003bbf00 0x1e08cfe0007ffe01 0x0f0467f0003fff00

def z839 : W := mkw 0x121d8d97465d1910 0x090ec6cba32e8c88 0xd93fcf9fe67f9999 0xec9fe7cff33fcccc

def z840 : W := mkw 0x00237ae899b37e66 0x0011bd744cd9bf33 0x3eefffe019fffe67 0x1f77fff00cffff33

def z841 : W := mkw 0xc310011bfa0881e8 0xe188008dfd0440f4 0x8190001ff80001e0 0xc0c8000ffc0000f0

def z842 : W := mkw 0x07110d1ddf800000 0x0388868eefc00000 0xe0100f9fff800001 0xf00807cfffc00000

def z843 : W := mkw 0x0757fd1ddf800000 0x03abfe8eefc00000 0xe037ff9fff800001 0xf01bffcfffc00000

def z844 : W := mkw 0x521d8d1546440000 0xa90ec68aa3220000 0xc037cf9fe6000001 0xe01be7cff3000000

def z845 : W := mkw 0x78080082207fffdc 0xbc040041103fffee 0x1fc80000007ffffe 0x0fe40000003fffff

def z846 : W := mkw 0x06a10fe447911e1e 0x035087f223c88f0f 0x62400fe007801e1f 0x312007f003c00f0f

def z847 : W := mkw 0x12010d844691181a 0x890086c223488c0d 0x60400f800780181f 0x302007c003c00c0f

def z848 : W := mkw 0x12010fa446111a18 0x890087d223088d0c 0x42000fe006001e19 0x210007f003000f0c

def z849 : W := mkw 0xc95ef01bb86ee3e2 0x64af780ddc3771f1 0x9ffff01ff87fe7e6 0xcffff80ffc3ff3f3

def z850 : W := mkw 0x38cef6a000777e00 0x1c677b50003bbf00 0x1e2ff780007ffe01 0x0f17fbc0003fff00

def z851 : W := mkw 0x521d8d9566559888 0xa90ec6cab32acc44 0xd83fcf9fe67f9801 0xec1fe7cff33fcc00

def z852 : W := mkw 0x17fffffddfd51800 0x0bfffffeefea8c00 0xf83fffffffff9801 0xfc1fffffffffcc00

def z853 : W := mkw 0x07f7ff75ce800000 0x03fbffbae7400000 0xc037ffffe6000001 0xe01bfffff3000000

def z854 : W := mkw 0x421001176708819c 0xa108008bb38440ce 0xe150001fe780019e 0xf0a8000ff3c000cf

def z855 : W := mkw 0x00237aee153b7f54 0x0011bd770a9dbfaa 0x7ffffffe1fffffff 0xbfffffff0fffffff

def z856 : W := mkw 0x38effeec15777e14 0x1c77ff760abbbf0a 0x7e7ffffe1ffffe1f 0xbf3fffff0fffff0f

def z857 : W := mkw 0x3aeffee404777e10 0x9d77ff72023bbf08 0x1e2fffe0007ffe01 0x0f17fff0003fff00

def z858 : W := mkw 0x16a10fe447911a1a 0x8b5087f223c88d0d 0x62400fe007801e1f 0x312007f003c00f0f

def z859 : W := mkw 0x10cddea000551800 0x0866ef50002a8c00 0x182fcf80007f9801 0x0c17e7c0003fcc00

def z860 : W := mkw 0xcdfef27bb9eee3e2 0x66ff793ddcf771f1 0xbffff07ff9ffe7e6 0xdffff83ffcfff3f3

def z861 : W := mkw 0x38effee000f77e02 0x1c77ff70007bbf01 0x3e6fffe001fffe07 0x1f37fff000ffff03

def z862 : W := mkw 0x38efacc000777e00 0x1c77d660003bbf00 0x1e0f0000007ffe00 0x0f078000003fff00

def z863 : W := mkw 0x12232c4e15385554 0x891196270a9c2aaa 0x77ff387e1ff87ffe 0xbbff9c3f0ffc3fff

def z864 : W := mkw 0xdb5ef41bb86ee1e0 0xedaf7a0ddc3770f0 0x9dbff01ff87fe1e0 0xcedff80ffc3ff0f0

def z865 : W := mkw 0x0000018062018888 0x000000c03100c444 0x8800c781e0078001 0x440063c0f003c000

def z866 : W := mkw 0x07d6f739da800000 0x03eb7b9ced400000 0x8007c79fe0000001 0x4003e3cff0000000

def z867 : W := mkw 0x104ffc8000551800 0x0827fe40002a8c00 0x182fff80007f9801 0x0c17ffc0003fcc00

def z868 : W := mkw 0x06a37f6cdf800000 0x0351bfb66fc00000 0xe037ffffff800001 0xf01bffffffc00000

def z869 : W := mkw 0xc95ef01bb8eee1e2 0x64af780ddc7770f1 0xbdfff01ff9ffe1e6 0xdefff80ffcfff0f3

def z870 : W := mkw 0xc11053bbfa8babea 0x608829ddfd45d5f5 0xeff8ffffff87ffff 0xf7fc7fffffc3ffff

def z871 : W := mkw 0x52110d1766189198 0xa908868bb30c48cc 0xc110001fe6000198 0xe088000ff30000cc

def z872 : W := mkw 0x10090c8000551800 0x08048640002a8c00 0x18080f80007f9801 0x0c0407c0003fcc00

def z873 : W := mkw 0xd8080082205fb9b8 0xec040041102fdcdc 0x19080000007f9998 0x0c840000003fcccc

def z874 : W := mkw 0x4210011f770881dc 0xa108008fbb8440ee 0xc110001fe6000198 0xe088000ff30000cc

def z875 : W := mkw 0x08effe6000767400 0x0477ff30003b3a00 0x1e2fffe0007ffe01 0x0f17fff0003fff00

def z876 : W := mkw 0x12010c0404101010 0x8900860202080808 0x0000000000000000 0x0000000000000000

def z877 : W := mkw 0x42158d1766088198 0xa10ac68bb30440cc 0xc117001fe6000198 0xe08b800ff30000cc

def z878 : W := mkw 0x28e3284e15385554 0x147194270a9c2aaa 0x77ff387e1ff87ffe 0xbbff9c3f0ffc3fff

def z879 : W := mkw 0x07f7ad5ddf800000 0x03fbd6aeefc00000 0xe017001fff800000 0xf00b800fffc00000

def z880 : W := mkw 0x521d8d97665d9998 0xa90ec6cbb32ecccc 0x990fc79fe07f9999 0x4c87e3cff03fcccc

def z881 : W := mkw 0x0377fd5ddf000000 0x01bbfeaeef800000 0xe037ffffff800001 0xf01bffffffc00000

def z882 : W := mkw 0x47f7ad5f77088198 0xa3fbd6afbb8440cc 0xc117001fe6000198 0xe08b800ff30000cc

def z883 : W := mkw 0x0022736effaae7fe 0x001139b77fd573ff 0xe7d0307fff8067fe 0xf3e8183fffc033ff

def z884 : W := mkw 0x07d5df35ce800000 0x03eaef9ae7400000 0x8007c79fe0000001 0x4003e3cff0000000

def z885 : W := mkw 0x38ccd6a000777e00 0x1c666b50003bbf00 0x1800c780007f8001 0x0c0063c0003fc000

def z886 : W := mkw 0xd8080082206fe9e8 0xec0400411037f4f4 0x1d880000007fe1e0 0x0ec40000003ff0f0

def z887 : W := mkw 0x07f7ff7ddf800000 0x03fbffbeefc00000 0xe6f7ffffff806667 0xf37bffffffc03333

def z888 : W := mkw 0x0021084605181514 0x00108423028c0a8a 0x77ff387e1ff87ffe 0xbbff9c3f0ffc3fff

def z889 : W := mkw 0x8fffff7ddfe66060 0x47ffffbeeff33030 0xfcbfffffffffe061 0xfe5ffffffffff030

def z890 : W := mkw 0x8956f339daa26262 0x44ab799ced513131 0xe6f7ffffff806667 0xf37bffffffc03333

def z891 : W := mkw 0x0001080e15181154 0x000084070a8c08aa 0x77ff387e1ff87ffe 0xbbff9c3f0ffc3fff

def z892 : W := mkw 0x0733295ddf800000 0x039994aeefc00000 0xe037387fff800000 0xf01b9c3fffc00000

def z893 : W := mkw 0x521c8593624d8988 0xa90e42c9b126c4c4 0x9807c79fe07f8001 0x4c03e3cff03fc000

def z894 : W := mkw 0x28e37ae000337e00 0x1471bd700019bf00 0x1e2fffe0007ffe01 0x0f17fff0003fff00

def z895 : W := mkw 0x0710011ddf800000 0x0388008eefc00000 0xe030cf9fff800001 0xf01867cfffc00000

def z896 : W := mkw 0x401c801b304c81c0 0x200e400d982640e0 0x99bfc01ff87f81e0 0xccdfe00ffc3fc0f0

def z897 : W := mkw 0x00237becff83aaaa 0x0011bdf67fc1d555 0xefffffffff87ffff 0xf7ffffffffc3ffff

def z898 : W := mkw 0x401d8c13204c8180 0x200ec609902640c0 0x993fcf9fe07f8181 0xcc9fe7cff03fc0c0

def z899 : W := mkw 0xc97ef27bb9eee7e6 0x64bf793ddcf773f3 0xbffff07ff9ffe7e6 0xdffff83ffcfff3f3

def z900 : W := mkw 0x38effee000777e00 0x1c77ff70003bbf00 0x5f3fffe0067fff99 0xaf9ffff0033fffcc

def z901 : W := mkw 0xc95ef2bbb86febe0 0x64af795ddc37f5f0 0x9fbffffff87fffe1 0xcfdffffffc3ffff0

def z902 : W := mkw 0x38effee000777e14 0x1c77ff70003bbf0a 0x1e6fffe0007ffe1f 0x0f37fff0003fff0f

def z903 : W := mkw 0x30a32c4e15385554 0x185196270a9c2aaa 0x77ff387e1ff87ffe 0xbbff9c3f0ffc3fff

def z904 : W := mkw 0x8dc2722898a26060 0x46e139144c513030 0x0480300018006060 0x024018000c003030

def z905 : W := mkw 0x084ffc0000666000 0x0427fe0000333000 0x1c2fff80007fe001 0x0e17ffc0003ff000

def z906 : W := mkw 0x02158d1546000000 0x010ac68aa3000000 0xe7ffffffff807fff 0xf3ffffffffc03fff

def z907 : W := mkw 0x380853a0eaf7feaa 0x1c0429d0757bff55 0xfff8ffe1ffffffff 0xfffc7ff0ffffffff

def z908 : W := mkw 0x521d8d97665d9d9c 0xa90ec6cbb32ecece 0xdb7fcf9fe67f9f9f 0xedbfe7cff33fcfcf

def z909 : W := mkw 0x00e7fe6000305400 0x0073ff3000182a00 0x162fffe000787e01 0x0b17fff0003c3f00

def z910 : W := mkw 0x39effee898777e00 0x1cf7ff744c3bbf00 0x1e2fffe0187ffe01 0x0f17fff00c3fff00

def z911 : W := mkw 0x401c801120448080 0x200e400890224040 0x8800c001e0078000 0x44006000f003c000

def z912 : W := mkw 0x521d8d97665fbbba 0xa90ec6cbb32fdddd 0xdfffcf9fe67fffff 0xefffe7cff33fffff

def z913 : W := mkw 0x2ff7ff7ddfb27600 0x17fbffbeefd93b00 0xf63ffffffff87e01 0xfb1ffffffffc3f00

def z914 : W := mkw 0x100ddfa0ead7baaa 0x0806efd0756bdd55 0xffffffe1ffffffff 0xfffffff0ffffffff

def z915 : W := mkw 0x05f6f27999800000 0x02fb793cccc00000 0xa037f07ff9800000 0xd01bf83ffcc00000

def z916 : W := mkw 0xc95ef01bb96ee1e4 0x64af780ddcb770f2 0xbdfff01ff9ffe1e6 0xdefff80ffcfff0f3

def z917 : W := mkw 0x571d8d9fffdd9998 0xab8ec6cfffeecccc 0xf93fcf9fffff9999 0xfc9fe7cfffffcccc

def z918 : W := mkw 0x17f7fffddf911818 0x8bfbfffeefc88c0c 0xe037ffffff801819 0xf01bffffffc00c0c

def z919 : W := mkw 0x38effee088777e20 0x1c77ff70443bbf10 0x1eafffe0187ffe61 0x0f57fff00c3fff30

def z920 : W := mkw 0x12010d8466119898 0x890086c23308cc4c 0xc938cf81e6079999 0xe49c67c0f303cccc

def z921 : W := mkw 0x38cef6a000676a00 0x1c677b500033b500 0x1807c780007f8001 0x0c03e3c0003fc000

def z922 : W := mkw 0x4210011f77088198 0xa108008fbb8440cc 0xe110001fff800198 0xf088000fffc000cc

def z923 : W := mkw 0x382b28c000777e00 0x1c159460003bbf00 0x1e2f3860007ffe00 0x0f179c30003fff00

def z924 : W := mkw 0xcdfef27bb9eee5e4 0x66ff793ddcf772f2 0xbffff07ff9ffe7e6 0xdffff83ffcfff3f3

def z925 : W := mkw 0x015ef01998440000 0x00af780ccc220000 0x983ff01ff87f8000 0xcc1ff80ffc3fc000

def z926 : W := mkw 0xc2100117660881f8 0xe108008bb30440fc 0xc190001fe60001f8 0xe0c8000ff30000fc

def z927 : W := mkw 0x8100000898000060 0x408000044c000030 0x0080000018000060 0x004000000c000030

def z928 : W := mkw 0x00237becdfb37e7e 0x0011bdf66fd9bf3f 0x66c03fe01f807e7f 0x33601ff00fc03f3f

def z929 : W := mkw 0xb9effee088777e20 0x5cf7ff70443bbf10 0x1e2fffe0007ffe01 0x0f17fff0003fff00

def z930 : W := mkw 0x4210011162008088 0xa1080088b1004044 0x80000001e0000000 0x40000000f0000000

def z931 : W := mkw 0x084ef00ab86ee1e0 0x042778055c3770f0 0x9dbff01ff87fe1e0 0xcedff80ffc3ff0f0

def z932 : W := mkw 0x521d8d97465d1910 0xa90ec6cba32e8c88 0xd83fcf9fe67f9801 0xec1fe7cff33fcc00

def z933 : W := mkw 0x000053a06203aa88 0x000029d03101d544 0xeff8ffe1ff87ffff 0xf7fc7ff0ffc3ffff

def z934 : W := mkw 0x17e37fecdf911818 0x8bf1bff66fc88c0c 0x60003fe01f801819 0x30001ff00fc00c0c

def z935 : W := mkw 0x12158d9546111818 0x890ac6caa3088c0c 0xc037cf9fe6001819 0xe01be7cff3000c0c

def z936 : W := mkw 0x0000022000800202 0x0000011000400101 0x2240006001800606 0x1120003000c00303

def z937 : W := mkw 0x415ea01b304c8180 0x20af500d982640c0 0x993fc01fe07f8180 0xcc9fe00ff03fc0c0

def z938 : W := mkw 0xc95ea01b306cc1c0 0x64af500d983660e0 0x9807c01fe07f8000 0x4c03e00ff03fc000

def z939 : W := mkw 0x16010d8447911818 0x8b0086c223c88c0c 0x60000f8007801819 0x300007c003c00c0c

def z940 : W := mkw 0x04a0026001800000 0x0250013000c00000 0x2000006001800000 0x1000003000c00000

def z941 : W := mkw 0x000052ae150b2b54 0x000029570a8595aa 0x6ff8fffe1f87ffff 0xb7fc7fff0fc3ffff

def z942 : W := mkw 0x00e7fe6e15385554 0x0073ff370a9c2aaa 0x77fffffe1ff87fff 0xbbffffff0ffc3fff

def z943 : W := mkw 0x0000000200181110 0x00000001000c0888 0x1108000000781998 0x08840000003c0ccc

def z944 : W := mkw 0x502b28ce357ddddc 0xa81594671abeeeee 0x7fff387e1ffffffe 0xbfff9c3f0fffffff

def z945 : W := mkw 0x07b15f7ddf800000 0x03d8afbeefc00000 0xe030ffffff800001 0xf0187fffffc00000

def z946 : W := mkw 0x102faccc15551800 0x0817d6660aaa8c00 0x783ffffe1fff9801 0xbc1fffff0fffcc00

def z947 : W := mkw 0x0156f01bb82ae1e0 0x00ab780ddc1570f0 0x9dbff01ff87fe1e0 0xcedff80ffc3ff0f0

def z948 : W := mkw 0x38eef6e000676e00 0x1c777b700033b700 0x1e2ff7e0007fe601 0x0f17fbf0003ff300

def z949 : W := mkw 0x3fe37fecdfb37e00 0x1ff1bff66fd9bf00 0x66003fe01f807e01 0x33001ff00fc03f00

def z950 : W := mkw 0x12015fa4ee93baba 0x8900afd27749dd5d 0xeff8ffe1ff87ffff 0xf7fc7ff0ffc3ffff

def z951 : W := mkw 0xc95ef01bb86ee1e0 0x64af780ddc3770f0 0xddbff81ffe7ff9f8 0xeedffc0fff3ffcfc

def z952 : W := mkw 0xcfffac5f157c5554 0x67ffd62f8abe2aaa 0x1007001e00780000 0x0803800f003c0000

def z953 : W := mkw 0x00e7fee000337e00 0x0073ff700019bf00 0x1e2fffe0007ffe01 0x0f17fff0003fff00

def z954 : W := mkw 0x401c8113624c8180 0x200e4089b12640c0 0xd93fcf9fe67f8181 0xec9fe7cff33fc0c0

def z955 : W := mkw 0x3808008000777e00 0x1c040040003bbf00 0x1e28cf80007ffe01 0x0f1467c0003fff00

def z956 : W := mkw 0x42105337ee8aa3ba 0xa108299bf74551dd 0xe7d0307fff8067fe 0xf3e8183fffc033ff

def z957 : W := mkw 0xc95ef23bb8eee1e0 0x64af791ddc7770f0 0xbdbff07ff9ffe1e0 0xdedff83ffcfff0f0

def z958 : W := mkw 0x521d8d97664d8988 0xa90ec6cbb326c4c4 0xd93fcf9fe67f8181 0xec9fe7cff33fc0c0

def z959 : W := mkw 0x4232215f7728c5dc 0xa11910afbb9462ee 0xe7d0307fff8067fe 0xf3e8183fffc033ff

def z960 : W := mkw 0xb9effee810777e40 0x5cf7ff74083bbf20 0x1e2fffe0007ffe01 0x0f17fff0003fff00

def z961 : W := mkw 0x50080082204d8988 0xa80400411026c4c4 0x19080000007f8180 0x0c840000003fc0c0

def z962 : W := mkw 0x100d8c8000573a00 0x0806c640002b9d00 0x1e2fcf80007ffe01 0x0f17e7c0003fff00

def z963 : W := mkw 0x3ffffefd9d777e00 0x1fffff7ecebbbf00 0x9e3ffffff87ffe01 0xcf1ffffffc3fff00

def z964 : W := mkw 0xc8080082207ffffe 0x64040041103fffff 0x1fc80000007ffffe 0x0fe40000003fffff

def z965 : W := mkw 0x0156f119da000000 0x00ab788ced000000 0xc037ff9ffe000001 0xe01bffcfff000000

def z966 : W := mkw 0x300d8c8000551e00 0x1806c640002a8f00 0x1a2fcf80007f9e01 0x0d17e7c0003fcf00

def z967 : W := mkw 0x12010d8446111a1a 0x890086c223088d0d 0x42400f8006001e1f 0x212007c003000f0f

def z968 : W := mkw 0xc710011bfa8881e0 0x6388008dfd4440f0 0x8190001ff80001e0 0xc0c8000ffc0000f0

def z969 : W := mkw 0xc81c8013206cc1c0 0x640e4009903660e0 0x993fc01fe07f8180 0xcc9fe00ff03fc0c0

def z970 : W := mkw 0xf95ef09bb87fffe0 0x7caf784ddc3ffff0 0x9fbff01ff87fffe0 0xcfdff80ffc3ffff0

def z971 : W := mkw 0x02f7ad5546000000 0x017bd6aaa3000000 0xc037cf9fe6000001 0xe01be7cff3000000

def z972 : W := mkw 0x4210011362088198 0xa1080089b10440cc 0x81000001e0000198 0x40800000f00000cc

def z973 : W := mkw 0x000273aafaabebea 0x000139d57d55f5f5 0xffffffffffffffff 0xffffffffffffffff

def z974 : W := mkw 0x0215df35ce800000 0x010aef9ae7400000 0xc037cf9fe6000001 0xe01be7cff3000000

def z975 : W := mkw 0x07f7fe7d9d800000 0x03fbff3ecec00000 0x2007307e19800000 0x1003983f0cc00000

def z976 : W := mkw 0x4710011fff8881dc 0xa388008fffc440ee 0xe1d0001fff8001fe 0xf0e8000fffc000ff

def z977 : W := mkw 0x0fffff7ddfc62000 0x07ffffbeefe31000 0xe837ffffff878001 0xf41bffffffc3c000

def z978 : W := mkw 0x7affac5f157c5554 0xbd7fd62f8abe2aaa 0x1007001e00780000 0x0803800f003c0000

def z979 : W := mkw 0x07f7af7ddf800000 0x03fbd7beefc00000 0xe0170fffff800001 0xf00b87ffffc00000

def z980 : W := mkw 0x72bd8dd7665d9d98 0xb95ec6ebb32ececc 0xd93fcf9fe67f9999 0xec9fe7cff33fcccc

def z981 : W := mkw 0x100d8c8000755c00 0x0806c640003aae00 0x1e2fcf80007ffe01 0x0f17e7c0003fff00

def z982 : W := mkw 0x00005320ca800000 0x0000299065400000 0xe7f8ffe1ff807fff 0xf3fc7ff0ffc03fff

def z983 : W := mkw 0xc81c8013204ea1a0 0x640e4009902750d0 0x993fc01fe07f8180 0xcc9fe00ff03fc0c0

def z984 : W := mkw 0x184ddc8000573800 0x0c26ee40002b9c00 0x182fcf80007f9801 0x0c17e7c0003fcc00

def z985 : W := mkw 0x10ad8ee000551800 0x0856c770002a8c00 0x182fcfe0007f9801 0x0c17e7f0003fcc00

def z986 : W := mkw 0xc95ef01bb86ee1e0 0x64af780ddc3770f0 0x9837f01ff87f8000 0xcc1bf80ffc3fc000

def z987 : W := mkw 0x120d8c8404551810 0x8906c642022a8c08 0x182fcf80007f9801 0x0c17e7c0003fcc00

def z988 : W := mkw 0x102facc000551800 0x0817d660002a8c00 0x182fffe0007f9801 0x0c17fff0003fcc00

def z989 : W := mkw 0x071053bdff83aaaa 0x038829deffc1d555 0xeff8ffffff87ffff 0xf7fc7fffffc3ffff

def z990 : W := mkw 0x05c053a0ea83aaaa 0x02e029d07541d555 0xeff8ffe1ff87ffff 0xf7fc7ff0ffc3ffff

def z991 : W := mkw 0x02158d9766199998 0x010ac6cbb30ccccc 0xd93fcf9fe67f9999 0xec9fe7cff33fcccc

def z992 : W := mkw 0x07f7fd5ddf000000 0x03fbfeaeef800000 0xc037ff9ffe000001 0xe01bffcfff000000

def z993 : W := mkw 0x07d6f73ddf800000 0x03eb7b9eefc00000 0xe037f79fff800001 0xf01bfbcfffc00000

def z994 : W := mkw 0x03158d1dde000000 0x018ac68eef000000 0xc037cf9ffe000001 0xe01be7cfff000000

def z995 : W := mkw 0xc110011bfa8881e0 0x6088008dfd4440f0 0xe190001fff8001e0 0xf0c8000fffc000f0

def z996 : W := mkw 0x384ef2a000777e00 0x1c277950003bbf00 0x1e2fffe0007ffe01 0x0f17fff0003fff00

def z997 : W := mkw 0x380802a000777e00 0x1c040150003bbf00 0x1e080fe0007ffe01 0x0f0407f0003fff00

def z998 : W := mkw 0x18effee000777800 0x0c77ff70003bbc00 0x1c2fffe0007ff801 0x0e17fff0003ffc00

def z999 : W := mkw 0x58080082207ff998 0xac040041103ffccc 0x1d080000007ff998 0x0e840000003ffccc

def z1000 : W := mkw 0x38effe6000767400 0x1c77ff30003b3a00 0x1c2fffe0007fe001 0x0e17fff0003ff000

def z1001 : W := mkw 0x07f7ff7ddf800022 0x03fbffbeefc00011 0xe0f7ffffff800067 0xf07bffffffc00033

def z1002 : W := mkw 0x06b5df75cf800000 0x035aefbae7c00000 0xe037ffffff800001 0xf01bffffffc00000

def z1003 : W := mkw 0x4211091766088198 0xa108848bb30440cc 0xc137081fe6000198 0xe09b840ff30000cc

def z1004 : W := mkw 0xc95ef01bb86ee1e0 0x64af780ddc3770f0 0xfdfff01fffffe1fe 0xfefff80ffffff0ff

def z1005 : W := mkw 0x421c8513624c8180 0x210e4289b12640c0 0x993fc79fe07f8181 0xcc9fe3cff03fc0c0

def z1006 : W := mkw 0x50080082205d9d9c 0xa8040041102ecece 0x1b480000007f9f9e 0x0da40000003fcfcf

def z1007 : W := mkw 0x00005180ea03a8a8 0x000028c07501d454 0xcdb8ff81fe07f9f9 0xe6dc7fc0ff03fcfc

def z1008 : W := mkw 0x0001090446000000 0x0000848223000000 0xc037cf9fe6000001 0xe01be7cff3000000

def z1009 : W := mkw 0xc8080082206febea 0x640400411037f5f5 0x1d880000007fe1e0 0x0ec40000003ff0f0

def z1010 : W := mkw 0x4000010262088198 0xa0000081310440cc 0xc1100001e6000198 0xe0880000f30000cc

def z1011 : W := mkw 0xe9def23bb86ee3e0 0x74ef791ddc3771f0 0x9dbff01ff87fe1e0 0xcedff80ffc3ff0f0

def z1012 : W := mkw 0x0023284604385510 0x00119423021c2a88 0x77ff387e1ff87ffe 0xbbff9c3f0ffc3fff

def z1013 : W := mkw 0x12010d8666199998 0x890086c3330ccccc 0xd93fcf9fe67f9999 0xec9fe7cff33fcccc

def z1014 : W := mkw 0x3fffac5f157c5554 0x1fffd62f8abe2aaa 0x1007001e00780000 0x0803800f003c0000

def z1015 : W := mkw 0x0355dd15ce000000 0x01aaee8ae7000000 0xc037cf9fe6000001 0xe01be7cff3000000

def z1016 : W := mkw 0x0790073ddf800000 0x03c8039eefc00000 0xe010079fff800001 0xf00803cfffc00000

def z1017 : W := mkw 0x06f7ff7547800000 0x037bffbaa3c00000 0xe037ffffe7800001 0xf01bfffff3c00000

def z1018 : W := mkw 0x521ddfb7eedd9998 0xa90eefdbf76ecccc 0xf93fffffffff9999 0xfc9fffffffffcccc

def z1019 : W := mkw 0x0003280e14385150 0x000194070a1c28a8 0x77ff387e1ff87ffe 0xbbff9c3f0ffc3fff

def z1020 : W := mkw 0x0022204811204444 0x0011102408902222 0x67f838601f807ffe 0xb3fc1c300fc03fff

def z1021 : W := mkw 0xedfef27bb9eee7e0 0x76ff793ddcf773f0 0xbfbff07ff9ffe7e0 0xdfdff83ffcfff3f0

def z1022 : W := mkw 0x50080082205fb9b8 0xa8040041102fdcdc 0x1d880000007ff9f8 0x0ec40000003ffcfc

def z1023 : W := mkw 0x401cd013a84ea1a0 0x200e6809d42750d0 0x993fc01fe07f8180 0xcc9fe00ff03fc0c0

def z1024 : W := mkw 0x30a10ee405111e14 0x1850877202888f0a 0x62400fe007801e1f 0x312007f003c00f0f

def z1025 : W := mkw 0xa9e2726898a26662 0x54f139344c513331 0x26c0306019806666 0x136018300cc03333

def z1026 : W := mkw 0x00015aa000133a00 0x0000ad5000099d00 0x1e2fffe0007ffe01 0x0f17fff0003fff00

def z1027 : W := mkw 0x38ccd6a000676a00 0x1c666b500033b500 0x1c08c780007fe001 0x0e0463c0003ff000

def z1028 : W := mkw 0xc1f7fe7bb80881e0 0x60fbff3ddc0440f0 0x81b7fffff80001e1 0xc0dbfffffc0000f0

def z1029 : W := mkw 0x100ddea000573a00 0x0806ef50002b9d00 0x182fcf80007f9801 0x0c17e7c0003fcc00

def z1030 : W := mkw 0x401d8997665d9998 0x200ec4cbb32ecccc 0xd93fcf9fe67f9999 0xec9fe7cff33fcccc

def z1031 : W := mkw 0x38efacc000755c00 0x1c77d660003aae00 0x1e2fffe0007ffe01 0x0f17fff0003fff00

def z1032 : W := mkw 0x07f7ff7ddf822000 0x03fbffbeefc11000 0xec3fffffff87e001 0xf61fffffffc3f000

def z1033 : W := mkw 0x06a10f6447901414 0x035087b223c80a0a 0x62400fe007801e1f 0x312007f003c00f0f

def z1034 : W := mkw 0xc8effe62206ee1e0 0x6477ff31103770f0 0x1dafffe0007fe1e1 0x0ed7fff0003ff0f0

def z1035 : W := mkw 0x38effee000777e00 0x1c77ff70003bbf00 0x7e6fffe007fffe1f 0x3f37fff003ffff0f

def z1036 : W := mkw 0x0000522088822222 0x0000291044411111 0x0000000000000000 0x0000000000000000

def z1037 : W := mkw 0x415ef01bb84ea1a0 0x20af780ddc2750d0 0x9dbff01ff87fe1e0 0xcedff80ffc3ff0f0

def z1038 : W := mkw 0x2ff7ff7ddfa04400 0x17fbffbeefd02200 0xe037ffffff800001 0xf01bffffffc00000

def z1039 : W := mkw 0x500852a2a8dfbbba 0xa8042951546fdddd 0x3fc8306019fffffe 0x1fe418300cffffff

def z1040 : W := mkw 0xdb5fad9f767dd9d8 0xedafd6cfbb3eecec 0xd93fcf9fe67f9999 0xec9fe7cff33fcccc

def z1041 : W := mkw 0x30ad8cc000551c00 0x1856c660002a8e00 0x182fcf80007f9801 0x0c17e7c0003fcc00

def z1042 : W := mkw 0x502a20ca317ddddc 0xa815106518beeeee 0x3fc8306019fffffe 0x1fe418300cffffff

def z1043 : W := mkw 0x0000000220088180 0x00000001100440c0 0x993fc01fe07f8180 0xcc9fe00ff03fc0c0

def z1044 : W := mkw 0x521c8597664d8998 0xa90e42cbb326c4cc 0xd93fc79fe67f8199 0xec9fe3cff33fc0cc

def z1045 : W := mkw 0x0156f339da800000 0x00ab799ced400000 0x8037f79ff8000001 0xc01bfbcffc000000

def z1046 : W := mkw 0x07f7ff7ddfa04444 0x03fbffbeefd02222 0xe037ffffff800001 0xf01bffffffc00000

def z1047 : W := mkw 0x0023284c15101414 0x001194260a880a0a 0x6277387e1f801e1e 0xb13b9c3f0fc00f0f

def z1048 : W := mkw 0x0002200e15284154 0x000110070a9420aa 0x77ff387e1ff87ffe 0xbbff9c3f0ffc3fff

def z1049 : W := mkw 0xc95ef01bb86ee1ea 0x64af780ddc3770f5 0x9dfff01ff87fe1fe 0xcefff80ffc3ff0ff

def z1050 : W := mkw 0x2de2726899a26644 0x16f139344cd13322 0x26c0306019806666 0x136018300cc03333

def z1051 : W := mkw 0xc91a201bb86ee1e0 0x648d100ddc3770f0 0x9dbf301ff87fe1e0 0xcedf980ffc3ff0f0

def z1052 : W := mkw 0x16a10dc447111818 0x8b5086e223888c0c 0x40000f8006001819 0x200007c003000c0c

def z1053 : W := mkw 0x521ddfb7eedfbbba 0xa90eefdbf76fdddd 0xd93fcf9fe67f9999 0xec9fe7cff33fcccc

def z1054 : W := mkw 0x0715df3ddf800000 0x038aef9eefc00000 0xe037ffffff800001 0xf01bffffffc00000

def z1055 : W := mkw 0x38effcc000777c00 0x1c77fe60003bbe00 0x1c2fff80007ff801 0x0e17ffc0003ffc00

def z1056 : W := mkw 0x3ffffefd9df77e00 0x1fffff7ecefbbf00 0x3e2ffffe19fffe01 0x1f17ffff0cffff00

def z1057 : W := mkw 0xc95cd013a86ee1e0 0x64ae6809d43770f0 0x9dbfc01fe07fe1e0 0xcedfe00ff03ff0f0

def z1058 : W := mkw 0x38cddea000777e00 0x1c66ef50003bbf00 0x1e2fcf80007ffe01 0x0f17e7c0003fff00

def z1059 : W := mkw 0x421001176688819a 0xa108008bb34440cd 0xe150001fe780019e 0xf0a8000ff3c000cf

def z1060 : W := mkw 0x57ffac5f157c5554 0xabffd62f8abe2aaa 0x1007001e00780000 0x0803800f003c0000

def z1061 : W := mkw 0x08cef62000666000 0x04677b1000333000 0x1c2ff780007fe001 0x0e17fbc0003ff000

def z1062 : W := mkw 0x485ea013206cc180 0x242f5009903660c0 0x993fc01fe07f8180 0xcc9fe00ff03fc0c0

def z1063 : W := mkw 0xc97ef05bb96ee5e4 0x64bf782ddcb772f2 0x9dbff01ff87fe1e0 0xcedff80ffc3ff0f0

def z1064 : W := mkw 0x523faddf775d9998 0xa91fd6efbbaecccc 0xf93fffffffff9999 0xfc9fffffffffcccc

def z1065 : W := mkw 0x07f7ff7ddf800000 0x03fbffbeefc00000 0xe007cfffe7800001 0x7003e7fff3c00000

def z1066 : W := mkw 0xc95cd013a84ea1a0 0x64ae6809d42750d0 0x9dbff01ff87fe1e0 0xcedff80ffc3ff0f0

def z1067 : W := mkw 0x00000082202bebea 0x000000411015f5f5 0x1fc80000007ffffe 0x0fe40000003fffff

def z1068 : W := mkw 0x07f7ff7ddf822222 0x03fbffbeefc11111 0xe037ffffff800001 0xf01bffffffc00000

def z1069 : W := mkw 0x002221c87321cccc 0x001110e43990e666 0xeff8ffe1ff87ffff 0xf7fc7ff0ffc3ffff

def z1070 : W := mkw 0x38effee000573a00 0x1c77ff70002b9d00 0x182fffe0007f9801 0x0c17fff0003fcc00

def z1071 : W := mkw 0x0500000899800000 0x028000044cc00000 0x2000000019800000 0x100000000cc00000

def z1072 : W := mkw 0x70080082205d9f98 0xb8040041102ecfcc 0x1b080000007f9f98 0x0d840000003fcfcc

def z1073 : W := mkw 0x000052a000032a00 0x0000295000019500 0x6ff8ffe01f87ffff 0xb7fc7ff00fc3ffff

def z1074 : W := mkw 0x0000018262098988 0x000000c13104c4c4 0xd93fcf9fe67f9999 0xec9fe7cff33fcccc

def z1075 : W := mkw 0x38effeec15777e54 0x1c77ff760abbbf2a 0x7eefffe01ffffe7f 0x3f77fff00fffff3f

def z1076 : W := mkw 0x07f7ff7ddf822020 0x03fbffbeefc11010 0xe4b7ffffff806061 0xf25bffffffc03030

def z1077 : W := mkw 0x521d8d9566559898 0xa90ec6cab32acc4c 0xc800cf81e6079819 0x640067c0f303cc0c

def z1078 : W := mkw 0x521d8d93625d9988 0xa90ec6c9b12eccc4 0x993fcf9fe07f9981 0xcc9fe7cff03fccc0

def z1079 : W := mkw 0x0023284c15000000 0x001194260a800000 0x67ff387e1f807ffe 0xb3ff9c3f0fc03fff

def z1080 : W := mkw 0x100fac8000755800 0x0807d640003aac00 0x1c2fff80007ff801 0x0e17ffc0003ffc00

def z1081 : W := mkw 0x38ab2ee000777e00 0x1c559770003bbf00 0x1e2f3fe0007ffe01 0x0f179ff0003fff00

def z1082 : W := mkw 0x39fffef188777e00 0x1cffff78c43bbf00 0x9e2fffe1e07ffe01 0x4f17fff0f03fff00

def z1083 : W := mkw 0x0000522088822222 0x0000291044411111 0x67f838601f807ffe 0xb3fc1c300fc03fff

def z1084 : W := mkw 0x2dfef27999e66600 0x16ff793cccf33300 0xbe3ff07ff9ffe600 0xdf1ff83ffcfff300

def z1085 : W := mkw 0x50090882205d9998 0xa8048441102ecccc 0x192f0800007f9998 0x0c978400003fcccc

def z1086 : W := mkw 0x02d5df3546000000 0x016aef9aa3000000 0xc037cf9fe6000001 0xe01be7cff3000000

def z1087 : W := mkw 0x401c8013204c8198 0xa00e4009902640cc 0x993fc01fe07f8198 0xcc9fe00ff03fc0cc

def z1088 : W := mkw 0xc95ef01b306ee1c0 0x64af780d983770e0 0x9d3ff01fe07fe180 0xce9ff80ff03ff0c0

def z1089 : W := mkw 0xb9effee898f77e62 0x5cf7ff744c7bbf31 0x3eefffe019fffe67 0x1f77fff00cffff33

def z1090 : W := mkw 0xc310011fff0881fc 0xe188008fff8440fe 0xe1d0001fff8001fe 0xf0e8000fffc000ff

def z1091 : W := mkw 0x3deffeec9df77e00 0x1ef7ff764efbbf00 0x7e3ffffe1ffffe01 0xbf1fffff0fffff00

def z1092 : W := mkw 0xc7f7ff7fff8881e0 0x63fbffbfffc440f0 0xe1b7ffffff8001e1 0xf0dbffffffc000f0

def z1093 : W := mkw 0x0022204811204444 0x0011102408902222 0x0000000000000000 0x0000000000000000

def z1094 : W := mkw 0x002272eab9bbfffe 0x001139755cddffff 0x3fc8306019fffffe 0x1fe418300cffffff

def z1095 : W := mkw 0xc80853a2eaefebea 0x640429d17577f5f5 0xfff8ffe1ffffffff 0xfffc7ff0ffffffff

def z1096 : W := mkw 0x50080082205d99dc 0xa8040041102eccee 0x19c80000007f99fe 0x0ce40000003fccff

def z1097 : W := mkw 0xd21d8d97665d99f8 0xe90ec6cbb32eccfc 0xd9bfcf9fe67f99f9 0xecdfe7cff33fccfc

def z1098 : W := mkw 0x07f7ff7ddf800000 0x03fbffbeefc00000 0x8027ffffe0000001 0x4013fffff0000000

def z1099 : W := mkw 0x0214851546000000 0x010a428aa3000000 0xc010c79fe6000001 0xe00863cff3000000

def z1100 : W := mkw 0x0357ff3dde800000 0x01abff9eef400000 0xe037ffffff800001 0xf01bffffffc00000

def z1101 : W := mkw 0x57dddfb7eedd9998 0xabeeefdbf76ecccc 0xd93fcf9fe67f9999 0xec9fe7cff33fcccc

def z1102 : W := mkw 0xcf5ef11fffeee1e0 0x67af788ffff770f0 0xfdbff01fffffe1e0 0xfedff80ffffff0f0

def z1103 : W := mkw 0x50080082205d9998 0xa8040041102ecccc 0x59380800067f9998 0xac9c0400033fcccc

def z1104 : W := mkw 0x50080082205fbbba 0xa8040041102fdddd 0x19080000007f9998 0x0c840000003fcccc

def z1105 : W := mkw 0x000c808000450800 0x0006404000228400 0x182fcf80007f9801 0x0c17e7c0003fcc00

def z1106 : W := mkw 0x115ffc9998551800 0x08affe4ccc2a8c00 0x983fff9ff87f9801 0xcc1fffcffc3fcc00

def z1107 : W := mkw 0x0000000200385554 0x00000001001c2aaa 0x77f838601ff87ffe 0xbbfc1c300ffc3fff

def z1108 : W := mkw 0x42100117ee0881b8 0xa108008bf70440dc 0xc190001ffe0001f8 0xe0c8000fff0000fc

def z1109 : W := mkw 0x12010d8646191918 0x890086c3230c8c8c 0x513f0f9e06781999 0xa89f87cf033c0ccc

def z1110 : W := mkw 0x4210011766088198 0xa108008bb30440cc 0xc138081fe6001998 0xe09c040ff3000ccc

def z1111 : W := mkw 0x000001806203aaaa 0x000000c03101d555 0xeff8ffe1ff87ffff 0xf7fc7ff0ffc3ffff

def z1112 : W := mkw 0xc95ef11bfaeee1ea 0x64af788dfd7770f5 0xfdfff01fffffe1fe 0xfefff80ffffff0ff

def z1113 : W := mkw 0x32810fa446111a18 0x994087d223088d0c 0x40000f8006001819 0x200007c003000c0c

def z1114 : W := mkw 0x000052a000337e00 0x000029500019bf00 0x1e28ffe0007ffe01 0x0f147ff0003fff00

def z1115 : W := mkw 0x523d8dd7665d9d98 0xa91ec6ebb32ececc 0xdb3fcfffe67f9f99 0xed9fe7fff33fcfcc

def z1116 : W := mkw 0x382b7ae000777e00 0x1c15bd70003bbf00 0x1e2fffe0007ffe01 0x0f17fff0003fff00

def z1117 : W := mkw 0x89e2726898226060 0x44f139344c113030 0x0480306018006060 0x024018300c003030

def z1118 : W := mkw 0x000053a2eabbfffe 0x000029d1755dffff 0xfff8ffe1ffffffff 0xfffc7ff0ffffffff

def z1119 : W := mkw 0x521d8d97665d99dc 0xa90ec6cbb32eccee 0xd9ffcf9fe67f99ff 0xecffe7cff33fccff

def z1120 : W := mkw 0x07f7ff7ddf800044 0x03fbffbeefc00022 0xe0f7ffffff800067 0xf07bffffffc00033

def z1121 : W := mkw 0x086ffae000777e00 0x0437fd70003bbf00 0x1e2fffe0007ffe01 0x0f17fff0003fff00

def z1122 : W := mkw 0x07d4d735ce800000 0x03ea6b9ae7400000 0xc010c79fe6000001 0xe00863cff3000000

def z1123 : W := mkw 0x28c0522000022200 0x1460291000011100 0x0000000000000000 0x0000000000000000

def z1124 : W := mkw 0x12010d8446111818 0x890086c223088c0c 0x41380f8006001999 0xa09c07c003000ccc

def z1125 : W := mkw 0xc952733bfaaae3ea 0x64a9399dfd5571f5 0xe7d0307fff8067fe 0xf3e8183fffc033ff

def z1126 : W := mkw 0x308d8ea000551a00 0x1846c750002a8d00 0x182fcf80007f9801 0x0c17e7c0003fcc00

def z1127 : W := mkw 0x501d8c97245d9990 0x280ec64b922eccc8 0xd93fcf9fe67f9999 0xec9fe7cff33fcccc

def z1128 : W := mkw 0x002328ce353bfffe 0x001194671a9dffff 0x7fff387e1ffffffe 0xbfff9c3f0fffffff

def z1129 : W := mkw 0x3deffee088f77e00 0x1ef7ff70447bbf00 0x1e2fffe0007ffe01 0x0f17fff0003fff00

def z1130 : W := mkw 0x521fad9f767dd9d8 0xa90fd6cfbb3eecec 0xddbfff9ffe7ff9f9 0xeedfffcfff3ffcfc

def z1131 : W := mkw 0x38effee811777e44 0x1c77ff7408bbbf22 0x1e2fffe0007ffe01 0x0f17fff0003fff00

def z1132 : W := mkw 0x47f2737fff888198 0xa3f939bfffc440cc 0xe110307fff800198 0xf088183fffc000cc

def z1133 : W := mkw 0xdb5d8d97665d9998 0xedaec6cbb32ecccc 0xd93fcf9fe67f9999 0xec9fe7cff33fcccc

def z1134 : W := mkw 0x485ef013a86ee1a0 0x242f7809d43770d0 0x9dbff01ff87fe1e0 0xcedff80ffc3ff0f0

def z1135 : W := mkw 0xd8080082207ffdfc 0xec040041103ffefe 0x1fc80000007ffffe 0x0fe40000003fffff

def z1136 : W := mkw 0x38cffea000777a00 0x1c67ff50003bbd00 0x1c2fff80007ff801 0x0e17ffc0003ffc00

def z1137 : W := mkw 0x07f7ff7ddf800014 0x03fbffbeefc0000a 0xe077ffffff80001f 0xf03bffffffc0000f

def z1138 : W := mkw 0xf9def6bbb86febe0 0x7cef7b5ddc37f5f0 0x9dbff79ff87fe1e1 0xcedffbcffc3ff0f0

def z1139 : W := mkw 0x4610011767888198 0xa308008bb3c440cc 0xe110001fe7800198 0xf088000ff3c000cc

def z1140 : W := mkw 0x0756f11ddf800000 0x03ab788eefc00000 0xe037f01fff800000 0xf01bf80fffc00000

def z1141 : W := mkw 0x12232dce57395d5c 0x891196e72b9caeae 0x77ff3ffe1ff87fff 0xbbff9fff0ffc3fff

def z1142 : W := mkw 0x0002200a10385554 0x00011005081c2aaa 0x77ff387e1ff87ffe 0xbbff9c3f0ffc3fff

def z1143 : W := mkw 0x521c8593625d9998 0xa90e42c9b12ecccc 0x993fc79fe07f9999 0xcc9fe3cff03fcccc

def z1144 : W := mkw 0x0356f519da000000 0x01ab7a8ced000000 0x8037f79ff8000001 0xc01bfbcffc000000

def z1145 : W := mkw 0x523d8dd7675d9d9c 0xa91ec6ebb3aecece 0xd93fcf9fe67f9999 0xec9fe7cff33fcccc

def z1146 : W := mkw 0x0156f23998000000 0x00ab791ccc000000 0x8037fffff8000001 0xc01bfffffc000000

def z1147 : W := mkw 0xcd5ef01bb9eee1e0 0x66af780ddcf770f0 0xbdbff01ff9ffe1e0 0xdedff80ffcfff0f0

def z1148 : W := mkw 0x28e37a6e153a7754 0x1471bd370a9d3baa 0x77ff387e1ff87ffe 0xbbff9c3f0ffc3fff

def z1149 : W := mkw 0x002328c000315c00 0x001194600018ae00 0x1e2fffe0007ffe01 0x0f17fff0003fff00

def z1150 : W := mkw 0x38effeec15777e00 0x1c77ff760abbbf00 0x1e2ffffe007ffe01 0x0f17ffff003fff00

def z1151 : W := mkw 0x87f7ff7ddf800060 0x43fbffbeefc00030 0xe0b7ffffff800061 0xf05bffffffc00030

def z1152 : W := mkw 0x50080082205d9998 0xa8040041102ecccc 0x1fc80000007ffffe 0x0fe40000003fffff

def z1153 : W := mkw 0xa9e2726899226664 0x54f139344c913332 0x26c0306019806666 0x136018300cc03333

def z1154 : W := mkw 0x502908c6255d9d9c 0xa814846312aecece 0x7b48086007ff9f9e 0x3da4043003ffcfcf

def z1155 : W := mkw 0x384ef08000777e00 0x1c277840003bbf00 0x1e2ff000007ffe00 0x0f17f800003fff00

def z1156 : W := mkw 0x56bd8dd7675d9998 0xab5ec6ebb3aecccc 0xd93fcf9fe67f9999 0xec9fe7cff33fcccc

def z1157 : W := mkw 0x521c841100440000 0xa90e420880220000 0x0000000000000000 0x0000000000000000

def z1158 : W := mkw 0x0237ad5546305400 0x011bd6aaa3182a00 0xd63fffffe6787e01 0xeb1ffffff33c3f00

def z1159 : W := mkw 0x000272a000236a00 0x000139500011b500 0x1e2fffe0007ffe01 0x0f17fff0003fff00

def z1160 : W := mkw 0x4210001704080110 0xa108000b82040088 0x0000001e00000000 0x0000000f00000000

def z1161 : W := mkw 0x07f7ff7ddfa04444 0x03fbffbeefd02222 0xe7ffffffff807fff 0xf3ffffffffc03fff

def z1162 : W := mkw 0x000223aa52a94b4a 0x000111d52954a5a5 0x77ff3ffe1ff87fff 0xbbff9fff0ffc3fff

def z1163 : W := mkw 0x0f5ef11ddfe66000 0x07af788eeff33000 0xfc3ff01fffffe000 0xfe1ff80ffffff000

def z1164 : W := mkw 0x32a10fe447111e1c 0x995087f223888f0e 0x62400fe007801e1f 0x312007f003c00f0f

def z1165 : W := mkw 0x0237ad5d57204444 0x011bd6aeab902222 0xe6f7ffffff806667 0xf37bffffffc03333

def z1166 : W := mkw 0x521d8d97665d9998 0xa90ec6cbb32ecccc 0xf93fffffffff9999 0xfc9fffffffffcccc

def z1167 : W := mkw 0x485ef01b306ee1c0 0x242f780d983770e0 0x9dbff01ff87fe1e0 0xcedff80ffc3ff0f0

def z1168 : W := mkw 0xc95ef19bfa6fe9e8 0x64af78cdfd37f4f4 0xddbfff9ffe7ff9f9 0xeedfffcfff3ffcfc

def z1169 : W := mkw 0x52010d8666199998 0xa90086c3330ccccc 0x41000f8006001999 0x208007c003000ccc

def z1170 : W := mkw 0x7add8d97665d9998 0xbd6ec6cbb32ecccc 0xd93fcf9fe67f9999 0xec9fe7cff33fcccc

def z1171 : W := mkw 0x521d8d9766dd999a 0xa90ec6cbb36ecccd 0xf97fcf9fe7ff999f 0xfcbfe7cff3ffcccf

def z1172 : W := mkw 0x78efacc2207ddd98 0xbc77d661103eeecc 0x190f0000007f9998 0x0c878000003fcccc

def z1173 : W := mkw 0x07f7ff79da800000 0x03fbffbced400000 0x8037fffff8000001 0xc01bfffffc000000

def z1174 : W := mkw 0x8ff7ff7ddfa26464 0x47fbffbeefd13232 0xe6f7ffffff806667 0xf37bffffffc03333

def z1175 : W := mkw 0x07f5df7ddf800000 0x03faefbeefc00000 0xe010cfffff800001 0xf00867ffffc00000

def z1176 : W := mkw 0x401cd013a84c8180 0x200e6809d42640c0 0x993ff01ff87f8180 0xcc9ff80ffc3fc0c0

def z1177 : W := mkw 0xc95ea01b306cc1c0 0x64af500d983660e0 0x9dbff01ff87fe1e0 0xcedff80ffc3ff0f0

def z1178 : W := mkw 0x0023284200385554 0x00119421001c2aaa 0x17ef386000787ffe 0x0bf79c30003c3fff

def z1179 : W := mkw 0x0217ad1d56000000 0x010bd68eab000000 0xc037ff9ffe000001 0xe01bffcfff000000

def z1180 : W := mkw 0x36a10fe447911e14 0x1b5087f223c88f0a 0x62400fe007801e1f 0x312007f003c00f0f

def z1181 : W := mkw 0x180d8c8000777800 0x0c06c640003bbc00 0x1c2fcf80007ff801 0x0e17e7c0003ffc00

def z1182 : W := mkw 0x07f7ff7ddf822222 0x03fbffbeefc11111 0xe7ffffffff807fff 0xf3ffffffffc03fff

def z1183 : W := mkw 0x16a10fe447911800 0x0b5087f223c88c00 0x60000fe007801801 0x300007f003c00c00

def z1184 : W := mkw 0x38cddea000573a00 0x1c66ef50002b9d00 0x1807c780007f8001 0x0c03e3c0003fc000

def z1185 : W := mkw 0x100d8c8000551800 0x0806c640002a8c00 0x7fffffe01fffffff 0xbffffff00fffffff

def z1186 : W := mkw 0x0000010afa8881ea 0x000000857d4440f5 0xe1d0001fff8001fe 0xf0e8000fffc000ff

def z1187 : W := mkw 0x57dcd7b1eac7aaaa 0xabee6bd8f563d555 0x8800c781e0078001 0x440063c0f003c000

def z1188 : W := mkw 0xb8effee000777e60 0x5c77ff70003bbf30 0x1eafffe0007ffe61 0x0f57fff0003fff30

def z1189 : W := mkw 0x4210011fff8881fe 0xa108008fffc440ff 0xe1d0001fff8001fe 0xf0e8000fffc000ff

def z1190 : W := mkw 0x8de2726899a26262 0x46f139344cd13131 0x26c0306019806666 0x136018300cc03333

def z1191 : W := mkw 0x0257fd1546000000 0x012bfe8aa3000000 0xc037ff9fe6000001 0xe01bffcff3000000

def z1192 : W := mkw 0xc0000002200881e0 0x60000001100440f0 0x01800000000001e0 0x00c00000000000f0

def z1193 : W := mkw 0x07f7ff7d57000000 0x03fbffbeab800000 0xc037ffffe6000001 0xe01bfffff3000000

def z1194 : W := mkw 0x521d8d9546551818 0xa90ec6caa32a8c0c 0x40000f8006001819 0x200007c003000c0c

def z1195 : W := mkw 0x02110d1546000000 0x0108868aa3000000 0xc0100f9fe6000001 0xe00807cff3000000

def z1196 : W := mkw 0x07d7ff3dde800000 0x03ebff9eef400000 0xc037ff9ffe000001 0xe01bffcfff000000

def z1197 : W := mkw 0x401c8193624d8988 0x200e40c9b126c4c4 0x993fc79fe07f8181 0xcc9fe3cff03fc0c0

def z1198 : W := mkw 0x401ea01b306cc1c0 0x200f500d983660e0 0x993fc01fe07f8180 0xcc9fe00ff03fc0c0

def z1199 : W := mkw 0x39fffef910777e00 0x1cffff7c883bbf00 0x1e2ffffe007ffe01 0x0f17ffff003fff00

def z1200 : W := mkw 0x01f7ff79da800000 0x00fbffbced400000 0xe037ffffff800001 0xf01bffffffc00000

def z1201 : W := mkw 0xf8080082206febe0 0x7c0400411037f5f0 0x1d880000007fe1e0 0x0ec40000003ff0f0

def z1202 : W := mkw 0x00232940eab0d4aa 0x001194a075586a55 0xf7ff3861fff87ffe 0xfbff9c30fffc3fff

def z1203 : W := mkw 0xc95ef01bb86ee1e0 0x64af780ddc3770f0 0x993fc01fe07f8180 0xcc9fe00ff03fc0c0

def z1204 : W := mkw 0x121d8c9504551800 0x090ec64a822a8c00 0x182fcf9e007f9801 0x0c17e7cf003fcc00

def z1205 : W := mkw 0xc9fef27bb86ee1e0 0x64ff793ddc3770f0 0x9dbff07ff87fe1e0 0xcedff83ffc3ff0f0

def z1206 : W := mkw 0x000053a0ca832a00 0x000029d065419500 0xeff8ffe1ff87ffff 0xf7fc7ff0ffc3ffff

def z1207 : W := mkw 0x07f7ff7ddf800000 0x03fbffbeefc00000 0xe1f7ffffff8001ff 0xf0fbffffffc000ff

def z1208 : W := mkw 0x100c848000551800 0x08064240002a8c00 0x1808c780007f9801 0x0c0463c0003fcc00

def z1209 : W := mkw 0xa9c2722898226260 0x54e139144c113130 0x0480300018006060 0x024018000c003030

def z1210 : W := mkw 0x01f7fe7d9d000000 0x00fbff3ece800000 0xe037ffffff800001 0xf01bffffffc00000

def z1211 : W := mkw 0xc0000082200babea 0x600000411005d5f5 0x0fc800000007fffe 0x07e400000003ffff

def z1212 : W := mkw 0x523d8dd7675d9d9c 0xa91ec6ebb3aecece 0xffffffffffffffff 0xffffffffffffffff

def z1213 : W := mkw 0x00005322cab85554 0x00002991655c2aaa 0xf7f8ffe1fff87fff 0xfbfc7ff0fffc3fff

def z1214 : W := mkw 0x421d8d97664d8988 0x210ec6cbb326c4c4 0xd93fcf9fe67f9999 0xec9fe7cff33fcccc

def z1215 : W := mkw 0x30a10fe447911e1e 0x185087f223c88f0f 0x62400fe007801e1f 0x312007f003c00f0f

def z1216 : W := mkw 0x0842700000226000 0x0421380000113000 0x0400300000006000 0x0200180000003000

def z1217 : W := mkw 0x521d8d97665d9998 0xa90ec6cbb32ecccc 0x982fcf9fe07f9801 0x4c17e7cff03fcc00

def z1218 : W := mkw 0x00e2726000000000 0x0071393000000000 0x0000306000000000 0x0000183000000000

def z1219 : W := mkw 0xcfdcd7b1eac7aaaa 0x67ee6bd8f563d555 0x8800c781e0078001 0x440063c0f003c000

def z1220 : W := mkw 0x50080082205d9b9a 0xa8040041102ecdcd 0x1b480000007f9f9e 0x0da40000003fcfcf

def z1221 : W := mkw 0x0756f33ddf800000 0x03ab799eefc00000 0xe037ffffff800001 0xf01bffffffc00000

def z1222 : W := mkw 0xc80a700ab86ee1e0 0x640538055c3770f0 0x9dbff01ff87fe1e0 0xcedff80ffc3ff0f0

def z1223 : W := mkw 0x0210011546000000 0x0108008aa3000000 0xc030cf9fe6000001 0xe01867cff3000000

def z1224 : W := mkw 0x10effee000755c00 0x0877ff70003aae00 0x1e2fffe0007ffe01 0x0f17fff0003fff00

def z1225 : W := mkw 0x0021084605385554 0x00108423029c2aaa 0x77c8086007f87ffe 0x3be4043003fc3fff

def z1226 : W := mkw 0x380d8c8000573a00 0x1c06c640002b9d00 0x182fcf80007f9801 0x0c17e7c0003fcc00

def z1227 : W := mkw 0x38efacc000777e00 0x1c77d660003bbf00 0x1e2fcf80007ffe01 0x0f17e7c0003fff00

def z1228 : W := mkw 0x57dd8d97665d9998 0xabeec6cbb32ecccc 0xd93fcf9fe67f9999 0xec9fe7cff33fcccc

def z1229 : W := mkw 0xc156f01bb80881e0 0x60ab780ddc0440f0 0x81b7f01ff80001e0 0xc0dbf80ffc0000f0

def z1230 : W := mkw 0x07f7ff7ddfa04040 0x03fbffbeefd02020 0xe4b7ffffff806061 0xf25bffffffc03030

def z1231 : W := mkw 0x00237b6cdfa26666 0x0011bdb66fd13333 0xe6f7ffffff806667 0xf37bffffffc03333

def z1232 : W := mkw 0xc8080082206febe0 0x640400411037f5f0 0x1f880000007fffe0 0x0fc40000003ffff0

def z1233 : W := mkw 0x0710033ddf800000 0x0388019eefc00000 0xe0100fffff800001 0xf00807ffffc00000

def z1234 : W := mkw 0x07d5df35ce800000 0x03eaef9ae7400000 0xe037ffffff800001 0xf01bffffffc00000

def z1235 : W := mkw 0x07f7ad5d57000000 0x03fbd6aeab800000 0x8007c79fe0000001 0x4003e3cff0000000

def z1236 : W := mkw 0x100d8c8404551800 0x0806c642022a8c00 0x583fcf9e067f9801 0xac1fe7cf033fcc00

def z1237 : W := mkw 0x28e2726899a26666 0x147139344cd13333 0x26c0306019806666 0x136018300cc03333

def z1238 : W := mkw 0x0156f3b9fa83aaaa 0x00ab79dcfd41d555 0xefffffffff87ffff 0xf7ffffffffc3ffff

def z1239 : W := mkw 0x02358d5547101414 0x011ac6aaa3880a0a 0xe277cfffe7801e1f 0xf13be7fff3c00f0f

def z1240 : W := mkw 0x0023284405305414 0x0011942202982a0a 0x766f386007f87e1e 0x3b379c3003fc3f0f

def z1241 : W := mkw 0xcfffff7ddfc40000 0x67ffffbeefe20000 0xe037ffffff800001 0xf01bffffffc00000

def z1242 : W := mkw 0xc110011bfa0881e8 0x6088008dfd0440f4 0xc190001ffe0001f8 0xe0c8000fff0000fc

def z1243 : W := mkw 0x32a10fe446911e1a 0x995087f223488f0d 0x62400fe007801e1f 0x312007f003c00f0f

def z1244 : W := mkw 0xc85ef013206ee1e0 0x642f7809903770f0 0x9dbff01fe07fe1e0 0xcedff80ff03ff0f0

def z1245 : W := mkw 0x0023284c15305400 0x001194260a982a00 0x77ff387e1ff87ffe 0xbbff9c3f0ffc3fff

def z1246 : W := mkw 0x8942700ab82ae1e0 0x44a138055c1570f0 0x9dbff01ff87fe1e0 0xcedff80ffc3ff0f0

def z1247 : W := mkw 0x00e7fe6c15000000 0x0073ff360a800000 0x6037fffe1f800001 0xb01bffff0fc00000

def z1248 : W := mkw 0xc84ef002206ee1e0 0x64277801103770f0 0x1daff000007fe1e0 0x0ed7f800003ff0f0

def z1249 : W := mkw 0x0237ff7ddf800000 0x011bffbeefc00000 0xe037ffffff800001 0xf01bffffffc00000

def z1250 : W := mkw 0x8800000000226060 0x4400000000113030 0x0480000000006060 0x0240000000003030

def z1251 : W := mkw 0x05e2726899a26666 0x02f139344cd13333 0x26c0306019806666 0x136018300cc03333

def z1252 : W := mkw 0x521d8d97665d9998 0xa90ec6cbb32ecccc 0xd917c79fe67f8199 0xec8be3cff33fc0cc

def z1253 : W := mkw 0x00015b24ce800000 0x0000ad9267400000 0xe037ffffff800001 0xf01bffffffc00000

def z1254 : W := mkw 0x084ef2a000676a00 0x042779500033b500 0x1c2ff780007fe001 0x0e17fbc0003ff000

def z1255 : W := mkw 0x184fac8000755800 0x0c27d640003aac00 0x182fcf80007f9801 0x0c17e7c0003fcc00

def z1256 : W := mkw 0xc11c801b304c81c0 0x608e400d982640e0 0x993fc01fe07f8180 0xcc9fe00ff03fc0c0

def z1257 : W := mkw 0x0000000e15080154 0x000000070a8400aa 0x67f8387e1f807ffe 0xb3fc1c3f0fc03fff

def z1258 : W := mkw 0x0fffff7ddff67400 0x07ffffbeeffb3a00 0xfe3ffffffffffe01 0xff1fffffffffff00

def z1259 : W := mkw 0xc15ef01bb84c81e0 0x60af780ddc2640f0 0x99bff01ff87f81e0 0xccdff80ffc3fc0f0

def z1260 : W := mkw 0x401ef01bb86ee1e0 0x200f780ddc3770f0 0x9dbff01ff87fe1e0 0xcedff80ffc3ff0f0

def z1261 : W := mkw 0x521d8d97665d9998 0xa90ec6cbb32ecccc 0xddbfff9ffe7ff9f9 0xeedfffcfff3ffcfc

def z1262 : W := mkw 0x37f7ff7ddf901400 0x1bfbffbeefc80a00 0xe037ffffff800001 0xf01bffffffc00000

def z1263 : W := mkw 0x388806a000777e00 0x1c440350003bbf00 0x1e080780007ffe01 0x0f0403c0003fff00

def z1264 : W := mkw 0x521c8593624d8988 0xa90e42c9b126c4c4 0xd93fcf9fe67f9999 0xec9fe7cff33fcccc

def z1265 : W := mkw 0x30effee000551e00 0x1877ff70002a8f00 0x1a2fffe0007f9e01 0x0d17fff0003fcf00

def z1266 : W := mkw 0x0023284000305400 0x0011942000182a00 0x77ff38601ff87ffe 0xbbff9c300ffc3fff

def z1267 : W := mkw 0x521d8c9100551800 0xa90ec648802a8c00 0x182fcf80007f9801 0x0c17e7c0003fcc00

def z1268 : W := mkw 0xc95ef01bb86ee1f4 0x64af780ddc3770fa 0x9dfff01ff87fe1fe 0xcefff80ffc3ff0ff

def z1269 : W := mkw 0x521d8d97675d999c 0xa90ec6cbb3aeccce 0xf97fcf9fe7ff999f 0xfcbfe7cff3ffcccf

def z1270 : W := mkw 0x401c8013206cc1c0 0x200e4009903660e0 0x9dbfc01fe07fe1e0 0xcedfe00ff03ff0f0

def z1271 : W := mkw 0x3eeffee405777e00 0x1f77ff7202bbbf00 0x1e2fffe0007ffe01 0x0f17fff0003fff00

def z1272 : W := mkw 0x0000532cdf800000 0x000029966fc00000 0xe030ffffff800001 0xf0187fffffc00000

def z1273 : W := mkw 0x00000180ea8188aa 0x000000c07540c455 0xe9f8cf81ff8799ff 0xf4fc67c0ffc3ccff

def z1274 : W := mkw 0x47100117ee888198 0xa388008bf74440cc 0xc110001fe6000198 0xe088000ff30000cc

def z1275 : W := mkw 0x4211099766199998 0xa10884cbb30ccccc 0xd93fcf9fe67f9999 0xec9fe7cff33fcccc

def z1276 : W := mkw 0x415ef01bb86cc1c0 0x20af780ddc3660e0 0x9dbff01ff87fe1e0 0xcedff80ffc3ff0f0

def z1277 : W := mkw 0x000003a062818a8a 0x000001d03140c545 0xeff8ffe1ff87ffff 0xf7fc7ff0ffc3ffff

def z1278 : W := mkw 0xc95ea01bb86cc1e0 0x64af500ddc3660f0 0x99bfc01ff87f81e0 0xccdfe00ffc3fc0f0

def z1279 : W := mkw 0x401cd3b1eac7aaaa 0x200e69d8f563d555 0x8800c781e0078001 0x440063c0f003c000

def z1280 : W := mkw 0x12010fa446911818 0x890087d223488c0c 0x60000fe007801819 0x300007f003c00c0c

def z1281 : W := mkw 0x401c8013a84c81a0 0x200e4009d42640d0 0x99bfc01ff87f81e0 0xccdfe00ffc3fc0f0

def z1282 : W := mkw 0x8deffe6899e66060 0x46f7ff344cf33030 0x3cafffe019ffe061 0x1e57fff00cfff030

def z1283 : W := mkw 0x40e7fe6220088198 0xa073ff31100440cc 0x0127ffe000000199 0x0093fff0000000cc

def z1284 : W := mkw 0x09fffe7998666000 0x04ffff3ccc333000 0x9c3ffffff87fe001 0xce1ffffffc3ff000

def z1285 : W := mkw 0x50085322cade3332 0xa8042991656f1999 0xf6f0ffe1fff86667 0xfb787ff0fffc3333

def z1286 : W := mkw 0x102faccc15755c54 0x0817d6660abaae2a 0x7eefffe01ffffe7f 0x3f77fff00fffff3f

def z1287 : W := mkw 0x8b4ef10cde666078 0xc5a778866f33303c 0x5caff0001e7fe078 0x2e57f8000f3ff03c

def z1288 : W := mkw 0x9b637dccdf337c7c 0xcdb1bee66f99be3e 0x66c03fe01f807e7f 0x33601ff00fc03f3f

def z1289 : W := mkw 0x40105333ea8aa3aa 0x20082999f54551d5 0xe7d0307fff8067fe 0xf3e8183fffc033ff

def z1290 : W := mkw 0x401c8413204c8180 0x200e4209902640c0 0x993fc79fe07f8181 0xcc9fe3cff03fc0c0

def z1291 : W := mkw 0x0237ad5d57305454 0x011bd6aeab982a2a 0xe6f7ffffff807e7f 0xf37bffffffc03f3f

def z1292 : W := mkw 0x1156f09998111818 0x88ab784ccc088c0c 0x8037f01ff8001818 0xc01bf80ffc000c0c

def z1293 : W := mkw 0x100ddf20ead6b2aa 0x0806ef90756b5955 0xf7d73061fff867fe 0xfbeb9830fffc33ff

def z1294 : W := mkw 0xd94a708ab87ff9e0 0x6ca538455c3ffcf0 0x1d883000187ff9e0 0x0ec418000c3ffcf0

def z1295 : W := mkw 0x46a90f6667cc8180 0x235487b333e640c0 0x79080fe007ff8181 0x3c8407f003ffc0c0

def z1296 : W := mkw 0x01b10e7998000000 0x00d8873ccc000000 0x80100ffff8000001 0xc00807fffc000000

def z1297 : W := mkw 0x12015e24ac92b2b2 0x8900af1256495959 0xaff8f061f987e7e6 0xd7fc7830fcc3f3f3

def z1298 : W := mkw 0x60bc8273204c8780 0x305e4139902643c0 0x9b3fc07fe07f8780 0xcd9fe03ff03fc3c0

def z1299 : W := mkw 0x47eb7f6effcc8180 0x23f5bfb77fe640c0 0x79083fe01fff8181 0x3c841ff00fffc0c0

def z1300 : W := mkw 0x000223aa52a94b4a 0x000111d52954a5a5 0x15bf379e187861e1 0x8adf9bcf0c3c30f0

def z1301 : W := mkw 0x00015a268c9a3332 0x0000ad13464d1999 0x513f081e06781998 0xa89f840f033c0ccc

def z1302 : W := mkw 0x401c8013204c8180 0x200e4009902640c0 0x993fcf9fe07f8181 0xcc9fe7cff03fc0c0

def z1303 : W := mkw 0x3afa73f546777e00 0x1d7d39faa33bbf00 0xde18307fe67ffe00 0xef0c183ff33fff00

def z1304 : W := mkw 0x121d8d1546541000 0x090ec68aa32a0800 0xd83fcf9fe67f8001 0xec1fe7cff33fc000

def z1305 : W := mkw 0x2aeef36446666618 0x957779b22333330c 0x5e2ff060067fe618 0x2f17f830033ff30c

def z1306 : W := mkw 0x42090d06664c8180 0x21048683332640c0 0x59080f80067f8181 0x2c8407c0033fc0c0

def z1307 : W := mkw 0x102ea4ce156d4d54 0x081752670ab6a6aa 0x6fd0f7fe1f87e7ff 0xb7e87bff0fc3f3ff

def z1308 : W := mkw 0x1718019ddfd51800 0x0b8c00ceefea8c00 0xf818001fffff9800 0xfc0c000fffffcc00

def z1309 : W := mkw 0x17fa73fddfd51800 0x0bfd39feefea8c00 0xf818307fffff9800 0xfc0c183fffffcc00

def z1310 : W := mkw 0x423329597330d4cc 0xa11994acb9986a66 0xb6ef3861f9f87e66 0x5b779c30fcfc3f33

def z1311 : W := mkw 0xca090d06666ee1e0 0x65048683333770f0 0x5d880f80067fe1e1 0x2ec407c0033ff0f0

def z1312 : W := mkw 0xcfeb7f6effeee1e0 0x67f5bfb77ff770f0 0x7d883fe01fffe1e1 0x3ec41ff00ffff0f0

def z1313 : W := mkw 0x150d8c8899d51800 0x0a86c6444cea8c00 0x382fcf8019ff9801 0x1c17e7c00cffcc00

def z1314 : W := mkw 0x0236a55b53385554 0x011b52ada99c2aaa 0xb7c8f7e1f9f87fff 0x5be47bf0fcfc3fff

def z1315 : W := mkw 0x78ea72e2207fff80 0x3c753971103fffc0 0x1f083060007fff80 0x0f841830003fffc0

def z1316 : W := mkw 0x1218019546551800 0x090c00caa32a8c00 0xd818001fe67f9800 0xec0c000ff33fcc00

def z1317 : W := mkw 0x021d8d1546541000 0x010ec68aa32a0800 0xd83fcf9fe67f9801 0xec1fe7cff33fcc00

def z1318 : W := mkw 0x3ae37fe446337e00 0x1d71bff22319bf00 0x46003fe006007e01 0x23001ff003003f00

def z1319 : W := mkw 0x44bc827321cc8180 0x225e413990e640c0 0xb93fc07fe1ff8180 0xdc9fe03ff0ffc0c0

def z1320 : W := mkw 0xf000008220199fe0 0x78000041100ccff0 0x0380000000001fe0 0x01c0000000000ff0

def z1321 : W := mkw 0x70b10ef320199f80 0x38588779900ccfc0 0x83100fffe0001f81 0xc18807fff0000fc0

def z1322 : W := mkw 0x421052b78c8b2b32 0xa108295bc6459599 0x2ee8fffe1987fe67 0x17747fff0cc3ff33

def z1323 : W := mkw 0x0001098666199998 0x000084c3330ccccc 0xffffffffffffffff 0xffffffffffffffff

def z1324 : W := mkw 0xc6000106678881e0 0x6300008333c440f0 0x61800000078001e0 0x30c0000003c000f0

def z1325 : W := mkw 0x502b28cc3565cccc 0xa81594661ab2e666 0x6ef7387e1f87e666 0xb77b9c3f0fc3f333

def z1326 : W := mkw 0x0e4ef10447e66000 0x0727788223f33000 0x7c2ff00007ffe000 0x3e17f80003fff000

def z1327 : W := mkw 0x50110c9320199980 0x28088649900cccc0 0x81100f9fe0001981 0xc08807cff0000cc0

def z1328 : W := mkw 0x68e7fe62202ae798 0xb473ff31101573cc 0x0727ffe000006799 0x0393fff0000033cc

def z1329 : W := mkw 0x2a158d1546226600 0x150ac68aa3113300 0xc637cf9fe6006601 0xe31be7cff3003300

def z1330 : W := mkw 0x401c823320cc8382 0x200e4119906641c1 0xbb7fc07fe1ff8786 0xddbfe03ff0ffc3c3

def z1331 : W := mkw 0x0001098666199998 0x000084c3330ccccc 0x9807c79fe07f8001 0x4c03e3cff03fc000

def z1332 : W := mkw 0x45e7fe6ab9888198 0xa2f3ff355cc440cc 0x2127ffe019800199 0x1093fff00cc000cc

def z1333 : W := mkw 0xcb4b7d0efe6ee1e0 0x65a5be877f3770f0 0x5d883f801e7fe1e1 0x2ec41fc00f3ff0f0

def z1334 : W := mkw 0x0215deb5ac83aaaa 0x010aef5ad641d555 0x2fcf307e1987fffe 0x17e7983f0cc3ffff

def z1335 : W := mkw 0x47f2737fff888180 0x23f939bfffc440c0 0xe110307fff800180 0xf088183fffc000c0

def z1336 : W := mkw 0xc0e7fe62200881e0 0x6073ff31100440f0 0x01a7ffe0000001e1 0x00d3fff0000000f0

def z1337 : W := mkw 0x3fffaddddff77e00 0x1fffd6eeeffbbf00 0xfe1f001ffffffe00 0xff0f800fffffff00

def z1338 : W := mkw 0x121d8c9504551800 0x090ec64a822a8c00 0x983fcf9fe07f9801 0xcc1fe7cff03fcc00

def z1339 : W := mkw 0x400852a2a8cfabaa 0x200429515467d5d5 0x3fc8306019fffffe 0x1fe418300cffffff

def z1340 : W := mkw 0x3156f09998111e00 0x18ab784ccc088f00 0x8237f01ff8001e00 0xc11bf80ffc000f00

def z1341 : W := mkw 0x78f37ef3203bff80 0x3c79bf79901dffc0 0x87103fffe0007f81 0xc3881ffff0003fc0

def z1342 : W := mkw 0x910d8c8898551860 0x4886c6444c2a8c30 0x18afcf80187f9861 0x0c57e7c00c3fcc30

def z1343 : W := mkw 0x0a4ef10446666018 0x852778822333300c 0x5c2ff000067fe018 0x2e17f800033ff00c

def z1344 : W := mkw 0x08a90e6000666000 0x0454873000333000 0x1c080fe0007fe001 0x0e0407f0003ff000

def z1345 : W := mkw 0x15f6f2f999911818 0x8afb797cccc88c0c 0xa037f07ff9801818 0xd01bf83ffcc00c0c

def z1346 : W := mkw 0x020c810446440018 0x810640822322000c 0x582fc000067f8018 0x2c17e000033fc00c

def z1347 : W := mkw 0x40058c0220088198 0xa002c601100440cc 0x0127cf8000000199 0x0093e7c0000000cc

def z1348 : W := mkw 0x8a158d1546226060 0x450ac68aa3113030 0xc4b7cf9fe6006061 0xe25be7cff3003030

def z1349 : W := mkw 0xf9f37efbb83bffe0 0x7cf9bf7ddc1dfff0 0x87903ffff8007fe1 0xc3c81ffffc003ff0

def z1350 : W := mkw 0x3f5ef19ddff77e00 0x1faf78ceeffbbf00 0xfe3ff01ffffffe00 0xff1ff80fffffff00

def z1351 : W := mkw 0x17e37fecdf911800 0x0bf1bff66fc88c00 0x60003fe01f801801 0x30001ff00fc00c00

def z1352 : W := mkw 0x3ffa73fddff77e00 0x1ffd39feeffbbf00 0xfe18307ffffffe00 0xff0c183fffffff00

def z1353 : W := mkw 0xd1110c9bb81999e0 0x6888864ddc0cccf0 0x81900f9ff80019e1 0xc0c807cffc000cf0

def z1354 : W := mkw 0x1014809100111818 0x880a404880088c0c 0x8037c01fe0001818 0xc01be00ff0000c0c

def z1355 : W := mkw 0x3f3b29dddff77e00 0x1f9d94eeeffbbf00 0xfe3f387ffffffe00 0xff1f9c3fffffff00

def z1356 : W := mkw 0x9956f09998337878 0xccab784ccc19bc3c 0x84b7f01ff8007878 0xc25bf80ffc003c3c

def z1357 : W := mkw 0x002221c87321cccc 0x001110e43990e666 0xc938cf81e6079999 0xe49c67c0f303cccc

def z1358 : W := mkw 0xcb52711ffe2ae1e0 0x65a9388fff1570f0 0xc590301ffe0061e0 0xe2c8180fff0030f0

def z1359 : W := mkw 0x3a18019546777e00 0x1d0c00caa33bbf00 0xde18001fe67ffe00 0xef0c000ff33fff00

def z1360 : W := mkw 0x401cd3b3cacf2b2a 0x200e69d9e5679595 0x76c73ffe1ff87e7f 0x3b639fff0ffc3f3f

def z1361 : W := mkw 0x101d8c9504551800 0x080ec64a822a8c00 0xd83fcf9fe67f9801 0xec1fe7cff33fcc00

def z1362 : W := mkw 0xd9537c9bb83bf9e0 0x6ca9be4ddc1dfcf0 0x85903f9ff80079e1 0xc2c81fcffc003cf0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkA : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z1,z2,z3,z4,z5]),(0,[z6,z0,z1,z3,z4,z7]),(1,[z0,z8,z3,z9,z7]),(0,[z0,z1,z8,z10,z4,z7])],[(0,[z11,z1,z8,z12,z13,z7])],[(0,[z0,z1,z8,z14,z4,z15]),(0,[z16,z1,z8,z17,z4,z7]),(0,[z0,z1,z3,z18,z19,z4]),(0,[z0,z1,z2,z20,z20,z7]),(0,[z0,z1,z8,z21,z4,z7]),(0,[z0,z1,z3,z22,z4,z23]),(0,[z0,z1,z24,z3,z25,z7])],[(0,[z0,z1,z8,z3,z26,z4]),(0,[z0,z1,z8,z20,z27,z19]),(0,[z0,z1,z2,z28,z3,z7]),(0,[z0,z1,z29,z8,z30,z7]),(0,[z0,z1,z3,z22,z31,z7]),(0,[z0,z1,z32,z20,z4,z7])],[(0,[z33,z0,z1,z3,z19,z4]),(0,[z0,z1,z34,z3,z4,z7]),(0,[z0,z1,z8,z35,z3,z19]),(0,[z0,z1,z36,z37,z3,z4])],[(0,[z1,z8,z3,z19,z38,z39])],[(0,[z0,z1,z40,z3,z4,z7]),(1,[z1,z8,z3,z4,z41]),(0,[z0,z8,z3,z19,z4,z42]),(0,[z0,z1,z2,z3,z43,z7]),(0,[z1,z8,z3,z4,z7,z44])],[(0,[z33,z0,z45,z1,z3,z7]),(0,[z0,z46,z8,z3,z4,z7]),(0,[z47,z1,z8,z3,z4,z7]),(0,[z0,z1,z48,z22,z4,z7])],[(0,[z0,z1,z49,z4,z50,z7]),(0,[z1,z8,z3,z19,z4,z38]),(0,[z0,z51,z8,z3,z39,z7])],[(0,[z0,z1,z52,z3,z19,z4])],[(0,[z0,z1,z8,z20,z53,z7]),(0,[z0,z1,z8,z37,z3,z54]),(0,[z0,z1,z2,z55,z4,z7])],[(0,[z0,z1,z8,z56,z4,z7]),(0,[z57,z0,z1,z8,z3,z19]),(0,[z0,z1,z8,z20,z19,z58]),(0,[z0,z1,z59,z60,z4,z7])],[(0,[z0,z1,z2,z8,z20,z7]),(0,[z0,z1,z61,z62,z3,z7])],[(0,[z0,z1,z63,z22,z4,z7]),(0,[z0,z1,z8,z64,z4,z65]),(0,[z0,z1,z8,z20,z66,z7])],[(0,[z67,z68,z69,z8,z4,z7]),(0,[z0,z1,z2,z3,z70,z7]),(0,[z0,z1,z4,z71,z72,z7])],[(0,[z0,z1,z59,z73,z4,z7]),(0,[z0,z1,z8,z3,z19,z74]),(0,[z0,z1,z20,z75,z22,z4])],[(0,[z0,z1,z8,z76,z19,z4]),(0,[z0,z1,z8,z77,z78,z7]),(0,[z0,z1,z8,z20,z79,z4]),(0,[z0,z1,z8,z19,z77,z39]),(0,[z0,z1,z8,z3,z4,z80]),(0,[z0,z1,z20,z19,z22,z4])],[(0,[z0,z1,z81,z3,z4,z7]),(0,[z0,z1,z8,z75,z82,z4])],[(0,[z0,z83,z1,z8,z84,z7]),(0,[z0,z1,z8,z3,z85,z7])],[(0,[z0,z1,z8,z86,z4,z7]),(0,[z0,z1,z87,z3,z88,z7]),(0,[z0,z1,z22,z4,z72,z7])],[(0,[z0,z1,z8,z4,z7,z89]),(0,[z0,z1,z8,z90,z4,z7]),(0,[z0,z1,z91,z3,z4,z92]),(0,[z0,z1,z8,z20,z93,z7]),(0,[z0,z1,z8,z3,z19,z31]),(0,[z0,z1,z3,z19,z4,z94])],[(0,[z0,z1,z8,z49,z95,z7]),(0,[z96,z1,z3,z97,z4,z7])],[(1,[z1,z98,z3,z4,z7]),(0,[z0,z1,z3,z4,z7,z99]),(0,[z0,z1,z8,z100,z3,z7])],[(0,[z67,z101,z8,z3,z4,z7]),(0,[z0,z1,z8,z3,z19,z102]),(0,[z0,z1,z8,z3,z19,z103])],[(0,[z104,z1,z105,z3,z19,z4])],[(0,[z0,z1,z106,z75,z3,z4])],[(0,[z11,z1,z3,z107,z13,z7]),(0,[z57,z1,z8,z20,z108,z7]),(0,[z0,z1,z3,z109,z4,z7]),(0,[z0,z1,z110,z3,z4,z7])],[(0,[z0,z1,z8,z111,z4,z7]),(0,[z0,z1,z8,z112,z4,z7]),(0,[z0,z8,z3,z4,z113,z7]),(0,[z0,z1,z8,z75,z3,z95]),(0,[z0,z1,z8,z3,z4,z114]),(0,[z0,z1,z115,z75,z3,z4])],[(0,[z68,z0,z1,z8,z4,z7]),(0,[z116,z0,z2,z117,z4,z7]),(0,[z118,z1,z8,z3,z54,z7]),(0,[z0,z1,z8,z119,z4,z7]),(0,[z0,z1,z8,z4,z120,z7])],[(0,[z33,z0,z121,z1,z3,z4]),(0,[z0,z8,z3,z122,z4,z7]),(0,[z0,z1,z8,z123,z4,z7]),(0,[z0,z1,z124,z125,z3,z7])],[(0,[z0,z1,z8,z3,z126,z7]),(0,[z0,z1,z127,z3,z22,z4]),(0,[z0,z1,z8,z128,z4,z7]),(0,[z0,z1,z2,z20,z7,z74])],[(0,[z0,z1,z8,z129,z4,z7]),(0,[z130,z1,z8,z75,z27,z4]),(0,[z0,z1,z8,z37,z3,z4]),(0,[z131,z0,z1,z8,z3,z19])]],
   [[(0,[z0,z1,z132,z3,z4,z7])],[(0,[z0,z1,z8,z133,z4,z7]),(0,[z0,z1,z8,z20,z134,z7]),(0,[z0,z1,z3,z19,z135,z39])],[],[(0,[z0,z1,z8,z136,z77,z7]),(0,[z0,z1,z137,z8,z20,z7]),(0,[z0,z1,z8,z138,z4,z7]),(0,[z0,z1,z139,z75,z3,z4])],[(0,[z0,z140,z141,z3,z4,z7]),(0,[z142,z0,z1,z8,z4,z7]),(0,[z0,z1,z3,z143,z144,z7])],[(0,[z0,z1,z145,z3,z4,z7])],[(0,[z0,z1,z3,z146,z126,z7]),(0,[z0,z1,z147,z3,z4,z7]),(0,[z148,z1,z8,z3,z4,z7]),(0,[z0,z1,z3,z22,z4,z149])],[(0,[z0,z1,z8,z76,z19,z7]),(0,[z0,z1,z91,z150,z3,z4]),(0,[z0,z1,z151,z8,z125,z4]),(0,[z0,z1,z8,z3,z19,z152]),(0,[z0,z1,z8,z77,z25,z7]),(0,[z0,z153,z1,z8,z4,z103]),(0,[z0,z1,z8,z154,z3,z19]),(0,[z0,z1,z155,z75,z3,z4])],[(0,[z0,z1,z106,z3,z4,z7]),(0,[z0,z156,z1,z3,z19,z4])],[(0,[z0,z1,z157,z158,z4,z7])],[(0,[z0,z1,z115,z3,z4,z7]),(0,[z0,z1,z2,z159,z3,z7]),(0,[z0,z1,z59,z139,z4,z7])],[],[(0,[z0,z1,z8,z160,z126,z7]),(0,[z0,z1,z141,z3,z4,z7]),(0,[z0,z8,z161,z122,z4,z7]),(0,[z0,z162,z8,z163,z4,z7]),(0,[z0,z1,z8,z3,z19,z164])],[(0,[z0,z1,z165,z22,z4,z7]),(0,[z0,z1,z2,z166,z3,z4]),(0,[z0,z1,z8,z167,z4,z7])],[(0,[z0,z168,z169,z8,z3,z7]),(0,[z0,z1,z3,z19,z22,z39]),(0,[z0,z1,z37,z3,z135,z4]),(0,[z0,z1,z8,z170,z4,z7]),(0,[z0,z1,z59,z91,z3,z4])],[(0,[z0,z1,z8,z3,z19,z171]),(0,[z0,z1,z2,z172,z4,z7]),(0,[z0,z1,z8,z3,z173,z7])],[(0,[z0,z1,z36,z8,z3,z19]),(0,[z0,z1,z8,z174,z3,z7]),(0,[z0,z1,z175,z20,z3,z7]),(0,[z0,z1,z3,z144,z7,z99])],[],[(0,[z0,z176,z1,z8,z3,z7]),(0,[z0,z1,z2,z3,z66,z19]),(0,[z0,z1,z2,z87,z3,z19]),(0,[z0,z1,z8,z177,z25,z7])],[(0,[z0,z1,z178,z172,z4,z7]),(0,[z0,z1,z8,z3,z4,z179])],[(0,[z0,z1,z8,z180,z4,z181])],[(0,[z0,z1,z8,z182,z4,z7]),(0,[z0,z1,z183,z3,z4,z7]),(0,[z0,z1,z8,z184,z19,z4]),(0,[z0,z1,z8,z185,z3,z4]),(0,[z0,z1,z8,z20,z186,z7])],[(0,[z187,z0,z1,z2,z20,z7]),(0,[z0,z1,z8,z77,z4,z181]),(0,[z0,z1,z155,z3,z4,z7])],[],[(0,[z0,z1,z8,z188,z4,z7]),(0,[z130,z1,z8,z189,z4,z7]),(0,[z0,z1,z8,z190,z4,z7]),(0,[z0,z1,z2,z20,z191,z7]),(0,[z0,z1,z2,z75,z3,z54]),(0,[z0,z1,z8,z177,z75,z4])],[(0,[z0,z192,z8,z3,z4,z7]),(0,[z0,z1,z2,z117,z3,z19]),(0,[z0,z1,z8,z193,z77,z4])],[(0,[z0,z1,z194,z75,z3,z4]),(0,[z0,z1,z8,z165,z4,z7]),(0,[z0,z1,z8,z125,z144,z7])],[(0,[z0,z195,z196,z3,z4,z7]),(0,[z1,z8,z3,z4,z7,z197])],[(0,[z0,z1,z24,z60,z4,z92]),(0,[z0,z1,z198,z3,z4,z199])],[(0,[z0,z1,z200,z3,z19,z4]),(0,[z0,z1,z59,z2,z20,z7]),(0,[z0,z1,z8,z180,z54,z7])],[(0,[z0,z140,z8,z3,z39,z7]),(0,[z118,z1,z8,z3,z108,z7]),(0,[z0,z1,z201,z3,z4,z7]),(0,[z0,z1,z8,z202,z3,z4]),(0,[z0,z1,z75,z3,z54,z71])],[]],
   [[(0,[z0,z195,z178,z77,z4,z7])],[(0,[z0,z1,z3,z203,z4,z7]),(0,[z0,z1,z8,z204,z3,z4]),(0,[z0,z1,z3,z205,z22,z4]),(0,[z0,z1,z8,z20,z3,z19])],[(0,[z0,z1,z8,z3,z4,z206]),(0,[z104,z0,z1,z207,z4,z7])],[(0,[z1,z8,z20,z4,z38,z7]),(0,[z0,z208,z8,z20,z4,z58])],[(0,[z0,z1,z209,z3,z4,z7]),(0,[z0,z1,z3,z25,z210,z7]),(0,[z0,z1,z198,z3,z19,z4]),(0,[z0,z1,z3,z4,z7,z211])],[(0,[z67,z69,z3,z22,z4,z7]),(0,[z0,z212,z1,z8,z3,z4])],[(0,[z0,z45,z1,z8,z75,z3])],[(0,[z0,z1,z213,z3,z214,z7]),(0,[z0,z1,z8,z3,z19,z199])],[(0,[z0,z1,z215,z3,z4,z7]),(0,[z0,z1,z75,z3,z107,z4])],[(0,[z0,z1,z194,z3,z4,z7]),(0,[z0,z1,z3,z4,z50,z7]),(0,[z0,z1,z2,z20,z30,z7])],[(0,[z0,z1,z8,z20,z214,z7]),(0,[z216,z1,z8,z217,z4,z7]),(1,[z0,z218,z3,z4,z7]),(0,[z0,z1,z8,z4,z219,z7])],[(0,[z0,z1,z8,z4,z220,z7]),(0,[z118,z1,z8,z63,z4,z7]),(0,[z0,z1,z8,z221,z4,z7])],[(0,[z57,z0,z1,z2,z20,z7]),(0,[z0,z1,z8,z3,z222,z7]),(0,[z0,z1,z2,z20,z223,z7]),(0,[z224,z1,z8,z225,z4,z7])],[(0,[z0,z1,z3,z226,z4,z7]),(0,[z0,z1,z227,z3,z4,z7])],[(0,[z0,z1,z8,z77,z4,z228]),(0,[z0,z1,z229,z3,z4,z230]),(0,[z0,z1,z8,z125,z4,z231])],[(0,[z0,z1,z8,z3,z4,z232]),(0,[z0,z1,z233,z3,z4,z7])],[(0,[z67,z83,z69,z8,z3,z7]),(0,[z0,z1,z61,z3,z19,z4]),(0,[z0,z1,z3,z234,z4,z7]),(0,[z0,z1,z8,z235,z3,z144])],[(0,[z0,z1,z8,z236,z4,z7]),(0,[z0,z1,z237,z77,z4,z7]),(0,[z0,z1,z2,z62,z77,z7]),(0,[z0,z1,z8,z238,z4,z7])],[(0,[z0,z1,z3,z239,z240,z7])],[(0,[z0,z1,z24,z3,z4,z241]),(0,[z0,z1,z8,z77,z239,z7]),(0,[z0,z1,z158,z22,z4,z7])],[(0,[z0,z1,z8,z3,z19,z43])],[(0,[z0,z1,z8,z28,z77,z7])],[(0,[z0,z1,z8,z77,z4,z5]),(0,[z0,z1,z2,z3,z242,z7])],[(0,[z0,z1,z243,z3,z4,z7]),(0,[z0,z1,z244,z77,z4,z7])],[(0,[z0,z1,z8,z3,z19,z245]),(0,[z0,z246,z1,z8,z3,z7]),(0,[z0,z1,z8,z91,z60,z4])],[(0,[z33,z68,z0,z1,z4,z7]),(0,[z0,z1,z247,z3,z4,z7]),(0,[z0,z1,z2,z20,z4,z7])],[(0,[z11,z0,z1,z8,z20,z19]),(0,[z0,z1,z8,z60,z4,z7]),(0,[z0,z1,z8,z20,z75,z248])],[(0,[z0,z1,z8,z3,z4,z249]),(0,[z0,z1,z2,z3,z19,z250])],[(0,[z0,z1,z251,z77,z4,z7])],[],[(0,[z252,z0,z1,z8,z4,z7])],[(0,[z253,z1,z8,z3,z4,z41]),(0,[z0,z1,z3,z254,z25,z7])]],
   [[(0,[z0,z1,z255,z22,z4,z7]),(0,[z0,z1,z175,z77,z4,z7])],[(0,[z0,z256,z1,z2,z20,z7])],[(0,[z0,z1,z8,z257,z4,z7]),(0,[z0,z1,z8,z30,z235,z7])],[(0,[z0,z1,z8,z258,z3,z4])],[(0,[z0,z1,z8,z259,z20,z19]),(0,[z0,z1,z8,z75,z184,z4]),(0,[z0,z260,z1,z8,z3,z19]),(0,[z0,z1,z8,z77,z70,z7])],[(0,[z0,z1,z261,z8,z20,z19]),(0,[z0,z1,z2,z21,z4,z7])],[(0,[z0,z1,z262,z3,z4,z7]),(0,[z0,z1,z141,z12,z4,z7]),(0,[z0,z1,z8,z4,z7,z263])],[(0,[z0,z1,z3,z264,z4,z7]),(0,[z0,z1,z3,z22,z265,z7]),(0,[z0,z1,z8,z158,z19,z4]),(0,[z0,z1,z8,z20,z266,z7]),(0,[z0,z1,z2,z20,z75,z3])],[(0,[z0,z1,z24,z3,z4,z267])],[(0,[z0,z1,z8,z75,z14,z4]),(0,[z1,z98,z259,z3,z4,z7]),(0,[z0,z1,z3,z4,z210,z268]),(0,[z0,z269,z1,z8,z3,z4]),(0,[z0,z1,z2,z82,z4,z7])],[(0,[z0,z1,z270,z77,z4,z7])],[(0,[z0,z1,z3,z4,z271,z7]),(0,[z0,z1,z272,z254,z4,z7]),(0,[z0,z1,z3,z273,z4,z7])],[(0,[z0,z140,z3,z22,z4,z7]),(0,[z0,z141,z3,z122,z4,z7])],[(0,[z0,z1,z8,z274,z4,z7])],[(0,[z0,z195,z178,z275,z4,z7])],[(0,[z0,z1,z8,z177,z70,z7]),(0,[z0,z1,z8,z276,z19,z4])],[(0,[z0,z277,z8,z3,z95,z7]),(0,[z0,z278,z8,z279,z39,z7]),(0,[z0,z1,z8,z3,z4,z280])],[(0,[z0,z1,z281,z3,z4,z7]),(0,[z282,z0,z1,z254,z4,z7]),(0,[z0,z1,z8,z235,z283,z4])],[(0,[z0,z1,z3,z4,z284,z7]),(0,[z0,z1,z3,z19,z107,z4]),(0,[z0,z1,z285,z3,z4,z7])],[(0,[z0,z1,z2,z3,z286,z7])],[(0,[z0,z1,z8,z287,z4,z7]),(0,[z0,z1,z3,z4,z7,z288]),(0,[z118,z1,z36,z3,z4,z7]),(0,[z0,z1,z289,z20,z4,z7]),(0,[z0,z1,z8,z290,z4,z7])],[(0,[z0,z1,z8,z3,z291,z4]),(0,[z0,z1,z8,z91,z235,z4]),(0,[z0,z1,z8,z75,z4,z292])],[(0,[z0,z1,z213,z20,z4,z7]),(0,[z101,z69,z8,z3,z4,z7]),(0,[z0,z3,z22,z4,z42,z7]),(0,[z293,z0,z1,z2,z20,z7]),(0,[z0,z1,z2,z3,z79,z4])],[(0,[z0,z1,z294,z3,z4,z7]),(0,[z0,z1,z3,z4,z7,z295])],[(0,[z0,z1,z296,z3,z4,z7]),(0,[z297,z0,z1,z8,z20,z19])],[(0,[z0,z1,z2,z20,z298,z7]),(0,[z0,z1,z3,z299,z4,z7])],[(0,[z0,z1,z3,z4,z300,z7]),(0,[z0,z1,z8,z54,z219,z7])],[(0,[z0,z1,z8,z20,z301,z7]),(0,[z0,z1,z8,z302,z25,z7])],[(0,[z0,z1,z8,z303,z4,z7]),(0,[z0,z1,z2,z3,z19,z92])],[(0,[z0,z1,z8,z91,z3,z4]),(0,[z0,z1,z304,z3,z4,z7])],[(0,[z0,z1,z3,z18,z4,z7]),(0,[z0,z1,z2,z207,z4,z7]),(0,[z0,z1,z2,z3,z19,z305]),(0,[z0,z1,z3,z22,z4,z181]),(0,[z0,z1,z8,z306,z4,z7])],[(0,[z0,z1,z75,z3,z22,z54])]],
   [[(0,[z0,z1,z8,z307,z3,z4]),(0,[z11,z1,z141,z3,z13,z7]),(0,[z118,z1,z8,z75,z3,z4]),(0,[z0,z1,z8,z308,z19,z4])],[(0,[z0,z1,z2,z3,z126,z7]),(0,[z309,z1,z8,z3,z4,z310]),(0,[z297,z0,z311,z20,z4,z7]),(0,[z297,z0,z1,z2,z3,z19]),(0,[z0,z1,z8,z3,z4,z312])],[(0,[z0,z1,z3,z313,z4,z7]),(0,[z0,z1,z178,z207,z4,z7]),(0,[z0,z1,z8,z3,z19,z314]),(0,[z0,z1,z2,z37,z3,z4]),(0,[z0,z1,z315,z22,z4,z7]),(0,[z0,z1,z8,z75,z4,z72])],[(0,[z0,z316,z1,z8,z3,z4]),(0,[z0,z45,z1,z8,z3,z19]),(0,[z0,z1,z2,z20,z22,z7]),(0,[z0,z1,z8,z19,z4,z72])],[(0,[z0,z1,z317,z3,z4,z7]),(0,[z0,z1,z318,z30,z3,z7]),(0,[z0,z1,z2,z20,z250,z7]),(0,[z0,z1,z8,z20,z319,z4])],[(0,[z67,z69,z8,z3,z19,z4]),(0,[z0,z1,z52,z3,z4,z7]),(0,[z0,z1,z8,z20,z219,z7])],[(0,[z0,z1,z8,z320,z4,z7]),(0,[z0,z1,z12,z22,z4,z7]),(0,[z253,z1,z3,z4,z50,z310]),(0,[z0,z1,z8,z308,z205,z4]),(0,[z0,z1,z8,z3,z19,z321])],[(0,[z0,z1,z322,z3,z4,z7]),(0,[z0,z218,z8,z3,z4,z7]),(0,[z0,z1,z8,z63,z19,z7]),(0,[z0,z1,z270,z3,z4,z323])],[(0,[z253,z8,z3,z4,z42,z310]),(0,[z0,z1,z3,z324,z4,z7]),(0,[z0,z1,z8,z64,z19,z4])],[(0,[z0,z1,z8,z325,z4,z7]),(0,[z0,z1,z326,z8,z3,z19])],[(0,[z1,z8,z63,z4,z38,z7]),(0,[z0,z1,z8,z75,z77,z54])],[(0,[z0,z1,z8,z327,z4,z7]),(0,[z0,z1,z8,z235,z4,z328]),(0,[z329,z1,z8,z330,z4,z7])],[(0,[z0,z1,z8,z3,z4,z331]),(0,[z0,z1,z8,z332,z4,z7]),(0,[z0,z1,z3,z4,z333,z7]),(0,[z0,z1,z8,z3,z144,z7])],[(0,[z0,z121,z1,z8,z77,z4]),(0,[z0,z1,z8,z3,z334,z4]),(0,[z0,z153,z1,z2,z3,z7]),(0,[z0,z1,z335,z3,z19,z4])],[(0,[z0,z278,z8,z3,z214,z7]),(0,[z0,z1,z8,z336,z3,z4]),(0,[z0,z1,z337,z4,z338,z7])],[(0,[z0,z1,z339,z77,z4,z7]),(0,[z0,z162,z2,z163,z4,z7]),(0,[z0,z1,z2,z125,z4,z340])],[(0,[z0,z1,z19,z77,z22,z4])],[(0,[z0,z1,z8,z3,z341,z4]),(0,[z0,z342,z1,z8,z20,z19])],[(0,[z0,z83,z1,z343,z8,z7]),(0,[z0,z140,z8,z161,z4,z7]),(0,[z1,z8,z344,z3,z4,z7]),(0,[z0,z1,z345,z3,z4,z7])],[(0,[z0,z83,z1,z3,z22,z7]),(0,[z0,z1,z8,z77,z346,z7])],[(0,[z0,z1,z8,z347,z4,z7]),(0,[z0,z1,z75,z3,z22,z4]),(0,[z0,z1,z348,z8,z3,z19]),(0,[z0,z1,z24,z77,z4,z92])],[(0,[z0,z1,z3,z4,z7,z349])],[(0,[z0,z1,z8,z3,z126,z350]),(0,[z11,z1,z8,z3,z19,z13]),(0,[z0,z1,z8,z178,z20,z19]),(0,[z0,z1,z87,z8,z3,z19])],[(0,[z0,z1,z8,z3,z4,z351]),(0,[z0,z1,z318,z91,z3,z4])],[(0,[z1,z2,z3,z4,z38,z7]),(0,[z0,z1,z3,z4,z210,z352]),(0,[z0,z1,z8,z3,z353,z199])],[(0,[z0,z1,z3,z164,z4,z92]),(0,[z0,z1,z354,z3,z4,z7])],[(0,[z0,z1,z8,z161,z4,z7]),(0,[z130,z1,z52,z27,z4,z7]),(0,[z0,z1,z8,z20,z19,z328])],[(0,[z0,z355,z1,z8,z4,z7]),(0,[z0,z1,z3,z22,z239,z7]),(0,[z0,z1,z8,z356,z3,z4])],[(0,[z0,z1,z8,z3,z357,z4]),(0,[z0,z358,z1,z3,z4,z7])],[(0,[z0,z1,z8,z3,z4,z359]),(0,[z0,z1,z2,z165,z4,z7]),(0,[z0,z1,z261,z150,z19,z4])],[(0,[z0,z1,z213,z3,z126,z7]),(0,[z0,z1,z2,z3,z17,z19]),(0,[z0,z1,z3,z22,z4,z5])],[(0,[z0,z1,z163,z18,z4,z7]),(0,[z0,z1,z8,z76,z54,z7]),(0,[z0,z1,z8,z3,z4,z41]),(0,[z0,z1,z8,z3,z360,z4]),(0,[z0,z1,z24,z177,z4,z92]),(0,[z0,z1,z8,z75,z77,z4])]],
   [[(0,[z0,z1,z8,z3,z19,z361]),(0,[z0,z1,z77,z107,z4,z7]),(0,[z0,z362,z178,z3,z4,z7]),(0,[z0,z1,z8,z19,z77,z4]),(0,[z0,z1,z8,z3,z4,z231])],[(0,[z0,z1,z363,z3,z4,z7]),(0,[z0,z1,z8,z364,z4,z7]),(0,[z0,z1,z8,z3,z9,z7]),(0,[z0,z168,z1,z2,z20,z7])],[(0,[z365,z1,z8,z3,z4,z310]),(0,[z0,z1,z8,z91,z93,z3]),(0,[z0,z1,z3,z4,z366,z7])],[(0,[z0,z367,z1,z8,z3,z4])],[(0,[z0,z8,z368,z3,z4,z7]),(0,[z0,z1,z2,z20,z3,z19]),(0,[z0,z1,z175,z62,z3,z7])],[(0,[z0,z1,z8,z3,z369,z4]),(0,[z0,z260,z1,z2,z20,z7]),(0,[z0,z1,z8,z370,z3,z19])],[(0,[z371,z1,z259,z77,z4,z7]),(0,[z0,z372,z373,z8,z3,z4]),(0,[z116,z0,z1,z8,z20,z19]),(0,[z0,z1,z8,z3,z374,z7]),(0,[z0,z1,z3,z4,z375,z7]),(0,[z0,z1,z77,z4,z7,z376]),(0,[z0,z1,z377,z8,z125,z4])],[(0,[z0,z1,z2,z20,z27,z7]),(0,[z0,z1,z378,z3,z4,z7]),(0,[z0,z1,z8,z20,z19,z39]),(0,[z0,z1,z8,z3,z19,z379]),(0,[z0,z1,z59,z254,z19,z4])],[(0,[z380,z0,z8,z381,z4,z7]),(0,[z0,z1,z8,z382,z383,z4])],[(0,[z118,z1,z3,z135,z4,z7]),(0,[z118,z1,z8,z3,z79,z4]),(0,[z384,z1,z3,z385,z4,z7]),(0,[z0,z1,z20,z22,z248,z7]),(0,[z0,z1,z8,z3,z19,z70])],[(0,[z0,z1,z386,z20,z4,z7])],[],[],[(0,[z0,z1,z387,z3,z4,z7])],[(0,[z0,z1,z388,z3,z4,z7]),(0,[z0,z83,z1,z8,z3,z389]),(0,[z0,z1,z8,z390,z4,z7]),(0,[z0,z1,z8,z76,z4,z228]),(0,[z0,z1,z8,z3,z391,z4]),(0,[z0,z1,z8,z4,z392,z7]),(0,[z0,z1,z2,z8,z3,z19]),(0,[z0,z1,z87,z3,z22,z65])],[(0,[z0,z1,z98,z3,z4,z7]),(0,[z0,z1,z8,z3,z4,z393]),(0,[z116,z0,z1,z2,z3,z19]),(0,[z0,z1,z3,z79,z22,z4])],[(0,[z0,z1,z394,z3,z4,z7]),(0,[z0,z1,z36,z3,z19,z7]),(0,[z0,z1,z61,z229,z3,z4])],[(0,[z0,z1,z8,z3,z19,z395]),(0,[z0,z1,z237,z76,z4,z7]),(0,[z253,z1,z3,z22,z4,z310]),(0,[z0,z1,z3,z19,z135,z4]),(0,[z0,z1,z8,z3,z4,z396])],[(0,[z0,z121,z1,z8,z20,z4]),(0,[z0,z1,z8,z20,z173,z7])],[],[(0,[z0,z1,z397,z3,z4,z7]),(0,[z0,z398,z8,z163,z4,z7]),(0,[z0,z1,z2,z20,z399,z7]),(0,[z0,z1,z8,z75,z3,z400]),(0,[z0,z1,z8,z382,z20,z19])],[(0,[z118,z1,z8,z37,z3,z4]),(0,[z0,z1,z29,z150,z4,z7]),(0,[z0,z1,z2,z261,z20,z7]),(0,[z0,z1,z8,z62,z3,z19]),(0,[z0,z1,z401,z3,z4,z7])],[(0,[z0,z1,z8,z76,z4,z5]),(0,[z0,z1,z2,z54,z72,z7]),(0,[z0,z1,z8,z315,z19,z4]),(0,[z0,z1,z8,z75,z19,z77])],[(0,[z0,z1,z402,z3,z4,z7]),(0,[z0,z1,z403,z254,z4,z7]),(0,[z0,z1,z8,z3,z4,z404]),(0,[z0,z1,z3,z4,z405,z7]),(0,[z0,z1,z8,z4,z406,z7]),(0,[z0,z1,z8,z407,z4,z7]),(0,[z0,z1,z2,z3,z19,z25]),(0,[z0,z1,z8,z408,z4,z7]),(0,[z0,z409,z8,z410,z4,z7])],[(0,[z0,z1,z8,z3,z411,z7]),(0,[z0,z1,z289,z165,z4,z7])],[(0,[z0,z1,z8,z95,z412,z7]),(0,[z0,z1,z200,z3,z4,z7]),(0,[z0,z1,z8,z413,z4,z7])],[(0,[z0,z1,z8,z414,z19,z4]),(0,[z0,z1,z8,z49,z4,z7])],[(0,[z0,z1,z8,z3,z415,z7])],[(0,[z0,z1,z251,z76,z4,z7]),(0,[z0,z1,z308,z22,z4,z7]),(0,[z0,z1,z8,z20,z4,z65]),(0,[z0,z1,z8,z3,z4,z295]),(0,[z0,z1,z8,z20,z19,z416])],[(0,[z0,z1,z2,z60,z4,z7])],[(0,[z0,z1,z417,z3,z4,z7]),(0,[z0,z1,z3,z19,z22,z4])],[(0,[z0,z1,z418,z3,z4,z7])]],
   [[(0,[z0,z1,z198,z3,z4,z7])],[(0,[z0,z1,z194,z3,z4,z350]),(0,[z293,z1,z8,z3,z4,z298]),(0,[z0,z1,z8,z3,z19,z239]),(0,[z0,z208,z3,z22,z4,z58]),(0,[z0,z1,z8,z255,z4,z7]),(0,[z0,z1,z8,z75,z3,z25]),(0,[z0,z1,z244,z3,z353,z7])],[(0,[z0,z1,z419,z3,z4,z7]),(0,[z0,z1,z420,z77,z4,z7])],[(0,[z0,z1,z2,z20,z13,z7]),(0,[z0,z195,z1,z2,z20,z7]),(0,[z0,z1,z2,z421,z4,z7])],[(0,[z0,z45,z1,z8,z3,z7]),(0,[z0,z1,z8,z422,z4,z7]),(0,[z0,z1,z8,z20,z423,z7])],[(0,[z0,z1,z424,z3,z4,z7])],[(0,[z0,z1,z8,z20,z152,z7])],[(0,[z0,z1,z8,z3,z4,z15]),(0,[z68,z0,z83,z1,z8,z7]),(0,[z0,z1,z8,z3,z4,z425]),(0,[z0,z1,z8,z75,z4,z392])],[(0,[z0,z1,z3,z22,z214,z7]),(0,[z11,z1,z3,z22,z13,z7]),(0,[z0,z195,z178,z3,z19,z4]),(0,[z0,z1,z8,z4,z426,z7]),(0,[z0,z1,z3,z70,z71,z7])],[(0,[z0,z1,z8,z3,z427,z4]),(0,[z0,z1,z8,z77,z286,z7]),(0,[z0,z278,z8,z63,z39,z7]),(0,[z0,z1,z8,z75,z3,z428]),(0,[z0,z1,z3,z22,z88,z7]),(0,[z0,z1,z8,z77,z4,z80])],[(0,[z0,z1,z3,z429,z4,z7]),(0,[z216,z1,z8,z17,z19,z4])],[(0,[z0,z430,z8,z3,z4,z7]),(0,[z0,z1,z2,z154,z3,z7])],[(0,[z0,z1,z3,z4,z7,z431]),(0,[z0,z1,z61,z3,z4,z7]),(0,[z0,z1,z150,z4,z338,z7]),(0,[z0,z1,z8,z20,z4,z323]),(0,[z0,z1,z8,z125,z20,z19])],[(0,[z67,z45,z1,z8,z3,z7]),(0,[z0,z1,z8,z20,z117,z19]),(1,[z0,z1,z73,z4,z7])],[(0,[z0,z1,z432,z3,z4,z7]),(0,[z0,z433,z1,z8,z3,z4]),(0,[z0,z1,z8,z434,z4,z7]),(0,[z0,z1,z3,z319,z22,z4])],[(0,[z435,z0,z1,z2,z3,z19]),(0,[z0,z1,z8,z436,z4,z7]),(0,[z0,z1,z150,z60,z4,z7]),(0,[z187,z0,z1,z8,z20,z19]),(0,[z0,z153,z1,z8,z4,z416]),(0,[z0,z1,z437,z75,z3,z4])],[(0,[z67,z8,z3,z399,z108,z7]),(0,[z130,z0,z1,z2,z20,z7]),(0,[z0,z1,z8,z438,z4,z7])],[(0,[z0,z1,z8,z3,z95,z439])],[(0,[z0,z1,z8,z440,z3,z7]),(0,[z0,z1,z8,z3,z441,z4])],[(0,[z0,z1,z8,z442,z4,z7]),(0,[z0,z1,z8,z3,z19,z443]),(0,[z0,z1,z8,z184,z4,z228])],[(0,[z0,z1,z2,z3,z4,z350]),(0,[z0,z1,z8,z75,z4,z412]),(0,[z0,z1,z444,z3,z4,z7]),(0,[z0,z1,z8,z37,z77,z4]),(1,[z0,z1,z2,z445,z7])],[(0,[z0,z1,z3,z4,z240,z7]),(0,[z446,z1,z8,z3,z4,z7]),(0,[z0,z1,z8,z20,z4,z447]),(0,[z0,z1,z2,z62,z3,z199])],[(0,[z0,z1,z2,z3,z448,z7]),(0,[z0,z1,z237,z184,z4,z7]),(0,[z0,z8,z368,z163,z4,z7]),(0,[z0,z1,z8,z449,z4,z7]),(1,[z0,z1,z8,z346,z7])],[(0,[z0,z1,z8,z77,z126,z7]),(0,[z450,z0,z1,z8,z4,z7])],[(0,[z0,z1,z8,z451,z4,z7]),(0,[z0,z1,z452,z3,z4,z7]),(0,[z0,z1,z8,z93,z64,z7]),(0,[z187,z0,z1,z2,z3,z19]),(0,[z0,z1,z8,z4,z292,z7])],[(0,[z0,z1,z237,z3,z19,z4]),(0,[z0,z1,z3,z4,z453,z7]),(0,[z0,z1,z8,z20,z248,z7])],[(0,[z0,z1,z8,z454,z4,z7])],[(0,[z0,z1,z8,z184,z4,z5]),(0,[z0,z1,z8,z4,z223,z231]),(0,[z0,z1,z3,z19,z4,z71])],[(0,[z0,z1,z2,z3,z455,z7]),(0,[z0,z1,z8,z3,z456,z7]),(0,[z1,z8,z3,z4,z85,z7])],[],[(0,[z457,z0,z208,z8,z3,z4]),(0,[z0,z1,z289,z421,z4,z7]),(0,[z0,z1,z8,z458,z4,z7]),(1,[z0,z1,z8,z20,z65])],[(0,[z0,z1,z8,z48,z173,z7]),(0,[z0,z1,z459,z22,z4,z7])]],
   [[],[(0,[z0,z1,z251,z184,z4,z7]),(0,[z0,z1,z460,z3,z22,z7]),(0,[z0,z1,z3,z461,z4,z7]),(0,[z0,z1,z8,z19,z77,z462]),(0,[z0,z1,z106,z77,z4,z7])],[(0,[z0,z1,z8,z3,z4,z389]),(0,[z0,z1,z8,z20,z171,z7]),(0,[z0,z362,z3,z463,z4,z7]),(0,[z0,z1,z8,z4,z7,z464])],[(0,[z0,z1,z8,z4,z7,z231])],[(0,[z0,z1,z8,z465,z4,z7]),(0,[z0,z1,z251,z3,z19,z4])],[(0,[z0,z1,z8,z3,z466,z7]),(0,[z467,z0,z1,z8,z4,z7]),(0,[z0,z1,z261,z337,z4,z7]),(0,[z0,z1,z2,z20,z3,z7]),(0,[z0,z1,z8,z20,z19,z22])],[(0,[z0,z8,z3,z399,z214,z7]),(0,[z0,z1,z3,z4,z468,z7]),(0,[z0,z1,z469,z3,z4,z7]),(0,[z0,z1,z4,z412,z50,z7])],[],[(0,[z0,z1,z169,z8,z3,z19]),(0,[z0,z8,z4,z412,z42,z7]),(0,[z0,z1,z8,z55,z19,z4]),(0,[z0,z1,z175,z3,z19,z4])],[(0,[z0,z1,z8,z3,z470,z126])],[(0,[z0,z1,z471,z3,z4,z7])],[(0,[z0,z1,z200,z163,z4,z7]),(0,[z0,z1,z472,z3,z22,z4]),(0,[z473,z0,z1,z8,z20,z19]),(0,[z0,z1,z139,z77,z4,z7])],[(0,[z11,z1,z8,z3,z474,z13]),(0,[z0,z140,z8,z127,z3,z4])],[(0,[z0,z1,z3,z475,z4,z7]),(1,[z0,z1,z36,z3,z19]),(0,[z0,z1,z261,z8,z30,z7])],[(0,[z0,z1,z8,z3,z4,z476]),(0,[z11,z1,z8,z161,z13,z7])],[],[(0,[z0,z8,z3,z4,z477,z7]),(0,[z0,z1,z75,z3,z4,z50])],[(0,[z0,z1,z8,z14,z4,z7]),(0,[z1,z8,z3,z4,z38,z7])],[(0,[z0,z1,z478,z3,z4,z7]),(0,[z0,z1,z8,z479,z3,z7]),(0,[z0,z277,z339,z3,z4,z7]),(0,[z0,z278,z36,z3,z39,z7]),(0,[z118,z1,z2,z3,z4,z7]),(0,[z0,z1,z8,z480,z3,z19]),(0,[z0,z1,z270,z3,z19,z4])],[],[(0,[z0,z1,z8,z127,z3,z4]),(0,[z473,z0,z1,z2,z3,z19])],[(0,[z0,z1,z8,z481,z4,z7]),(0,[z371,z0,z1,z30,z3,z7]),(0,[z0,z208,z482,z8,z3,z4]),(0,[z0,z1,z311,z30,z3,z7]),(0,[z0,z1,z8,z3,z19,z462])],[(0,[z0,z1,z8,z3,z483,z7])],[(1,[z0,z1,z2,z3,z323])],[(0,[z11,z140,z1,z8,z3,z7]),(0,[z0,z1,z484,z22,z4,z7]),(0,[z0,z1,z8,z20,z321,z7])],[(0,[z0,z1,z8,z485,z4,z7]),(0,[z67,z486,z8,z3,z4,z7]),(0,[z118,z1,z8,z3,z13,z7]),(0,[z0,z1,z157,z20,z4,z7])],[(0,[z130,z0,z1,z8,z91,z4]),(0,[z116,z0,z8,z117,z19,z4]),(0,[z0,z1,z294,z20,z4,z7]),(0,[z0,z1,z139,z4,z7,z340])],[(0,[z0,z83,z1,z8,z487,z7]),(0,[z0,z1,z488,z20,z4,z7]),(0,[z0,z409,z8,z117,z4,z7]),(0,[z1,z36,z3,z4,z38,z7])],[(0,[z0,z1,z8,z3,z19,z489]),(0,[z0,z1,z8,z308,z4,z7]),(0,[z0,z1,z490,z2,z20,z7])],[],[(0,[z0,z1,z3,z491,z4,z7]),(0,[z0,z1,z36,z279,z4,z7]),(0,[z0,z1,z8,z37,z3,z428]),(0,[z0,z492,z8,z3,z4,z58])],[(0,[z67,z0,z1,z8,z20,z19]),(0,[z0,z1,z493,z3,z428,z7]),(0,[z0,z1,z87,z8,z180,z19]),(0,[z0,z1,z3,z19,z22,z462]),(0,[z0,z1,z494,z8,z19,z4])]],
   [[(0,[z0,z1,z8,z75,z207,z4]),(0,[z293,z495,z1,z8,z3,z4]),(0,[z0,z1,z496,z3,z4,z7])],[(0,[z0,z1,z2,z497,z20,z7])],[(0,[z0,z1,z194,z77,z4,z7]),(0,[z0,z140,z8,z3,z474,z4]),(0,[z0,z1,z2,z75,z77,z4])],[(0,[z0,z1,z8,z3,z19,z126]),(0,[z33,z0,z1,z20,z4,z7])],[(0,[z0,z1,z8,z3,z19,z498]),(0,[z0,z1,z499,z3,z4,z7]),(0,[z500,z0,z8,z3,z19,z4])],[],[(0,[z0,z277,z8,z75,z3,z4]),(0,[z501,z0,z1,z8,z3,z4]),(0,[z0,z1,z8,z302,z4,z7]),(0,[z0,z1,z8,z20,z19,z210]),(0,[z224,z0,z1,z8,z20,z19])],[],[(0,[z67,z0,z1,z2,z3,z19]),(0,[z371,z0,z1,z91,z3,z4]),(0,[z0,z1,z2,z259,z20,z7]),(0,[z0,z1,z52,z20,z4,z7]),(0,[z0,z1,z311,z91,z3,z4]),(0,[z0,z1,z8,z3,z4,z502])],[(0,[z68,z0,z316,z1,z8,z4]),(0,[z0,z1,z59,z91,z254,z4]),(0,[z0,z1,z3,z54,z453,z7]),(0,[z0,z1,z244,z125,z4,z7])],[(0,[z0,z83,z1,z424,z3,z7]),(0,[z0,z1,z2,z3,z323,z7])],[(0,[z0,z1,z8,z503,z4,z7]),(0,[z0,z1,z87,z270,z3,z7])],[(0,[z0,z1,z504,z3,z4,z7]),(0,[z0,z1,z8,z505,z4,z7]),(0,[z0,z1,z8,z506,z4,z7]),(0,[z0,z1,z8,z3,z507,z7])],[(0,[z0,z1,z8,z239,z412,z7]),(0,[z0,z278,z8,z3,z39,z7]),(0,[z0,z1,z8,z337,z20,z19]),(0,[z0,z1,z8,z20,z19,z19])],[(0,[z0,z1,z8,z64,z4,z181]),(0,[z0,z1,z8,z4,z423,z340]),(0,[z0,z1,z8,z75,z3,z353])],[(0,[z293,z0,z1,z8,z20,z19])],[(0,[z0,z1,z343,z8,z19,z4]),(0,[z0,z1,z8,z3,z19,z508]),(0,[z0,z1,z509,z3,z4,z7]),(0,[z0,z1,z2,z410,z20,z7])],[(0,[z0,z1,z8,z3,z95,z7]),(0,[z0,z1,z3,z22,z4,z80])],[(0,[z0,z1,z8,z3,z19,z510]),(0,[z0,z1,z8,z346,z248,z7]),(0,[z0,z1,z8,z511,z4,z7])],[(0,[z0,z1,z512,z3,z4,z7]),(0,[z130,z0,z1,z200,z4,z7]),(0,[z0,z1,z8,z513,z4,z7]),(0,[z0,z168,z8,z20,z399,z7]),(0,[z0,z1,z8,z19,z77,z399]),(0,[z514,z1,z8,z3,z515,z4])],[(0,[z0,z1,z516,z8,z3,z19])],[(0,[z0,z1,z8,z3,z4,z517]),(0,[z0,z1,z8,z4,z518,z7]),(0,[z0,z278,z519,z8,z3,z7]),(0,[z0,z1,z2,z77,z4,z7])],[(0,[z0,z1,z8,z520,z3,z4])],[(0,[z371,z0,z1,z2,z20,z7]),(0,[z104,z1,z105,z20,z4,z7]),(0,[z104,z0,z1,z30,z3,z7]),(0,[z0,z1,z339,z3,z19,z4]),(0,[z0,z1,z8,z4,z521,z7]),(1,[z0,z1,z124,z3,z7])],[(0,[z522,z1,z8,z3,z4,z7]),(0,[z0,z1,z8,z75,z3,z523]),(0,[z0,z1,z2,z62,z3,z19])],[(0,[z0,z1,z8,z524,z4,z7]),(0,[z0,z1,z8,z279,z4,z7]),(0,[z0,z1,z8,z165,z4,z447]),(0,[z0,z1,z8,z3,z19,z173])],[(0,[z0,z1,z8,z75,z3,z214]),(0,[z0,z525,z8,z3,z4,z7]),(0,[z0,z1,z3,z19,z4,z50]),(0,[z0,z1,z8,z3,z4,z526]),(0,[z0,z1,z2,z20,z439,z7]),(0,[z0,z1,z2,z19,z77,z7]),(0,[z0,z1,z8,z19,z527,z4]),(0,[z0,z1,z8,z3,z19,z528])],[(0,[z0,z1,z8,z3,z214,z15]),(0,[z0,z1,z8,z20,z150,z19])],[(0,[z0,z162,z163,z22,z4,z7]),(0,[z0,z1,z8,z20,z254,z19]),(0,[z0,z1,z8,z3,z353,z7])],[(0,[z0,z1,z207,z22,z4,z7]),(0,[z0,z1,z2,z49,z4,z7]),(0,[z0,z1,z8,z154,z77,z7])],[],[(0,[z0,z1,z8,z3,z4,z529]),(0,[z0,z1,z3,z22,z126,z7]),(0,[z0,z168,z8,z75,z3,z399]),(0,[z0,z1,z8,z530,z4,z7]),(0,[z0,z1,z75,z3,z4,z376])]],
   [[(0,[z0,z8,z3,z4,z7,z531]),(0,[z0,z1,z2,z177,z4,z7])],[(0,[z0,z1,z3,z4,z532,z7]),(0,[z0,z1,z2,z4,z533,z7])],[(0,[z0,z1,z3,z534,z4,z7]),(0,[z0,z1,z8,z3,z535,z4]),(0,[z0,z1,z20,z135,z4,z7]),(0,[z0,z1,z2,z3,z19,z416]),(0,[z0,z1,z8,z20,z19,z54])],[(0,[z116,z0,z536,z8,z4,z7]),(0,[z0,z1,z77,z4,z50,z7]),(0,[z0,z1,z59,z254,z4,z7]),(1,[z0,z1,z8,z180,z19]),(0,[z0,z1,z125,z22,z4,z340]),(0,[z0,z1,z8,z75,z3,z537])],[(0,[z293,z1,z2,z3,z4,z298])],[(0,[z0,z1,z8,z3,z538,z7]),(0,[z130,z1,z27,z22,z4,z7]),(0,[z0,z8,z77,z4,z42,z7]),(0,[z0,z1,z20,z4,z7,z99]),(0,[z0,z1,z3,z539,z4,z7])],[(0,[z0,z1,z540,z3,z4,z7]),(0,[z0,z1,z445,z4,z71,z7])],[(0,[z0,z1,z337,z30,z3,z7]),(0,[z0,z541,z1,z3,z4,z74]),(0,[z0,z1,z8,z62,z77,z199])],[(0,[z67,z33,z69,z3,z4,z7])],[(0,[z542,z0,z1,z8,z3,z19]),(0,[z0,z1,z8,z543,z4,z7])],[(0,[z0,z1,z8,z77,z4,z350]),(0,[z0,z1,z2,z3,z4,z15])],[(0,[z0,z121,z1,z343,z8,z4]),(0,[z0,z1,z8,z3,z25,z7]),(1,[z0,z1,z3,z4,z295])],[(0,[z0,z121,z1,z3,z22,z4]),(0,[z0,z1,z544,z3,z4,z7]),(0,[z0,z1,z8,z545,z77,z7]),(0,[z0,z1,z8,z77,z448,z7]),(0,[z0,z8,z20,z122,z4,z7]),(0,[z0,z1,z8,z3,z4,z546]),(0,[z0,z1,z2,z20,z39,z7]),(0,[z0,z1,z2,z20,z547,z7])],[(0,[z0,z1,z8,z548,z4,z7])],[(0,[z0,z1,z3,z549,z95,z7])],[(0,[z0,z1,z550,z3,z4,z7]),(0,[z0,z1,z8,z551,z4,z7]),(0,[z130,z1,z27,z18,z4,z7]),(0,[z0,z1,z8,z20,z19,z13]),(0,[z0,z1,z8,z3,z173,z58])],[(0,[z0,z1,z8,z3,z552,z4]),(0,[z0,z1,z3,z553,z4,z7])],[(0,[z0,z1,z8,z554,z4,z7]),(0,[z0,z162,z488,z163,z4,z7]),(0,[z0,z1,z3,z19,z22,z399]),(0,[z0,z1,z254,z266,z4,z7]),(0,[z0,z1,z555,z254,z4,z7]),(0,[z0,z541,z1,z3,z4,z92]),(0,[z0,z1,z556,z22,z4,z7])],[(0,[z0,z1,z557,z3,z4,z7]),(0,[z0,z1,z24,z558,z3,z4]),(0,[z0,z1,z8,z3,z4,z199])],[(0,[z0,z559,z45,z1,z8,z3]),(0,[z0,z1,z560,z3,z4,z7])],[(0,[z0,z1,z8,z19,z10,z4]),(0,[z0,z1,z3,z561,z4,z7])],[(0,[z0,z1,z562,z3,z4,z7]),(0,[z0,z1,z8,z150,z144,z7])],[(0,[z0,z1,z8,z414,z4,z7]),(0,[z0,z1,z8,z3,z563,z7]),(0,[z0,z1,z304,z77,z4,z7]),(0,[z0,z1,z8,z75,z484,z4])],[(0,[z118,z168,z1,z8,z3,z7]),(0,[z0,z1,z3,z4,z7,z564]),(0,[z0,z1,z565,z22,z4,z7]),(0,[z0,z1,z8,z20,z77,z7]),(0,[z0,z1,z8,z20,z19,z4])],[(0,[z0,z1,z8,z3,z4,z566]),(0,[z0,z567,z8,z3,z4,z7])],[(0,[z0,z1,z493,z75,z3,z4])],[(0,[z0,z1,z2,z178,z20,z7]),(0,[z0,z568,z8,z163,z4,z7])],[(0,[z0,z1,z569,z8,z4,z7]),(0,[z0,z1,z8,z4,z570,z7]),(0,[z0,z1,z2,z3,z4,z447]),(0,[z0,z1,z2,z4,z292,z7])],[(0,[z104,z1,z105,z207,z4,z7]),(0,[z0,z1,z200,z20,z4,z7]),(0,[z0,z1,z2,z20,z248,z7])],[(0,[z0,z1,z8,z571,z4,z7]),(0,[z0,z1,z2,z3,z572,z7]),(0,[z11,z0,z1,z8,z3,z19]),(0,[z0,z1,z573,z3,z4,z7]),(0,[z0,z1,z8,z574,z3,z39]),(0,[z0,z1,z8,z3,z399,z149]),(0,[z0,z1,z8,z20,z205,z4])],[(0,[z293,z1,z8,z3,z4,z41])],[(0,[z0,z1,z8,z575,z4,z7]),(0,[z0,z1,z8,z421,z4,z447]),(0,[z0,z1,z8,z125,z4,z267]),(0,[z0,z1,z318,z8,z20,z19]),(0,[z0,z1,z8,z235,z66,z4])]],
   [[(0,[z118,z1,z8,z3,z19,z39]),(0,[z0,z1,z8,z25,z392,z7])],[(0,[z0,z83,z1,z8,z3,z19]),(0,[z0,z1,z8,z3,z4,z576]),(0,[z0,z1,z577,z3,z4,z7]),(0,[z0,z1,z8,z193,z3,z4])],[(0,[z0,z1,z8,z578,z4,z7]),(0,[z0,z1,z8,z20,z31,z7]),(0,[z0,z1,z3,z4,z295,z92]),(0,[z0,z1,z579,z3,z4,z7])],[(0,[z0,z1,z8,z75,z3,z53]),(0,[z0,z1,z8,z20,z580,z19]),(0,[z0,z1,z8,z21,z19,z4])],[(0,[z0,z1,z8,z581,z4,z7])],[(0,[z0,z1,z8,z3,z582,z7]),(0,[z0,z1,z8,z14,z214,z7]),(0,[z0,z1,z8,z20,z163,z19]),(0,[z0,z1,z8,z3,z583,z7]),(0,[z0,z1,z3,z4,z88,z7])],[(0,[z0,z1,z8,z584,z4,z7]),(0,[z216,z1,z8,z17,z4,z7]),(0,[z0,z1,z8,z4,z585,z7])],[(0,[z0,z1,z213,z3,z4,z15]),(0,[z0,z1,z8,z586,z4,z7]),(0,[z0,z1,z8,z82,z19,z4])],[(0,[z0,z1,z587,z3,z4,z7]),(0,[z0,z1,z3,z4,z7,z588]),(0,[z118,z1,z8,z77,z4,z7]),(0,[z0,z1,z87,z8,z308,z7])],[(0,[z0,z1,z3,z4,z7,z589]),(0,[z0,z1,z3,z19,z4,z376])],[(0,[z130,z0,z1,z18,z4,z7])],[(0,[z0,z1,z8,z590,z3,z4]),(0,[z0,z591,z1,z8,z20,z19]),(0,[z0,z1,z8,z592,z95,z7]),(0,[z0,z1,z2,z3,z19,z22])],[(0,[z0,z8,z3,z4,z439,z593]),(0,[z0,z594,z595,z3,z4,z7]),(0,[z0,z1,z596,z8,z20,z7]),(0,[z0,z1,z244,z75,z3,z4])],[(0,[z1,z8,z189,z17,z4,z7]),(0,[z0,z1,z8,z3,z54,z181])],[(0,[z253,z1,z8,z3,z95,z310]),(0,[z0,z1,z77,z22,z4,z7]),(0,[z0,z1,z2,z75,z3,z250]),(0,[z0,z1,z3,z143,z4,z7])],[(0,[z0,z1,z14,z22,z4,z7]),(0,[z597,z0,z1,z8,z3,z19]),(0,[z0,z409,z1,z2,z20,z7]),(0,[z0,z1,z61,z20,z4,z7]),(0,[z0,z1,z8,z580,z66,z4])],[(1,[z0,z1,z8,z76,z19]),(0,[z0,z1,z8,z598,z3,z7])],[(0,[z0,z1,z24,z177,z4,z7])],[(0,[z0,z1,z8,z3,z4,z228]),(0,[z599,z0,z1,z2,z3,z19]),(0,[z0,z1,z8,z20,z19,z600])],[(0,[z0,z1,z8,z3,z4,z601]),(0,[z0,z1,z141,z161,z4,z7]),(0,[z57,z1,z8,z3,z19,z108])],[(0,[z0,z591,z1,z2,z3,z19]),(0,[z0,z1,z2,z20,z7,z58]),(0,[z0,z1,z596,z3,z4,z210])],[(0,[z0,z8,z3,z4,z7,z602]),(0,[z0,z1,z8,z75,z48,z4])],[(0,[z0,z1,z2,z20,z603,z7])],[(0,[z0,z1,z2,z127,z3,z4]),(0,[z0,z1,z178,z30,z3,z7]),(0,[z0,z1,z36,z63,z4,z7]),(0,[z0,z168,z8,z165,z399,z7]),(0,[z0,z1,z2,z261,z3,z19]),(0,[z0,z1,z2,z3,z7,z604])],[(0,[z0,z1,z605,z3,z22,z7]),(0,[z0,z1,z8,z3,z606,z4]),(0,[z0,z1,z2,z382,z20,z7]),(0,[z0,z1,z318,z3,z607,z4])],[(0,[z33,z0,z83,z1,z3,z7]),(0,[z0,z1,z8,z3,z4,z608]),(0,[z0,z1,z8,z609,z4,z7]),(0,[z0,z1,z2,z62,z3,z7]),(0,[z0,z1,z2,z3,z328,z7]),(0,[z0,z1,z244,z235,z3,z4])],[(0,[z0,z1,z8,z3,z4,z5]),(0,[z0,z1,z610,z3,z4,z7]),(0,[z0,z1,z8,z3,z19,z611]),(0,[z0,z1,z8,z3,z612,z7])],[(0,[z68,z0,z1,z386,z4,z7]),(0,[z0,z1,z8,z84,z4,z7]),(0,[z0,z1,z3,z613,z4,z7]),(0,[z0,z1,z244,z3,z4,z7]),(0,[z0,z1,z261,z73,z4,z7])],[(0,[z0,z1,z8,z207,z19,z4]),(1,[z0,z1,z2,z19,z77]),(0,[z0,z1,z614,z3,z4,z7])],[(0,[z0,z1,z8,z3,z19,z286]),(1,[z0,z1,z2,z3,z205])],[(0,[z0,z1,z8,z3,z19,z615]),(0,[z0,z1,z59,z8,z30,z7]),(0,[z0,z1,z64,z22,z4,z7])],[(0,[z0,z1,z8,z3,z4,z616]),(0,[z0,z1,z2,z20,z7,z340]),(0,[z0,z1,z3,z4,z617,z7]),(0,[z0,z1,z8,z618,z4,z7])]],
   [[(0,[z0,z1,z251,z3,z4,z7])],[(0,[z0,z1,z8,z619,z4,z7]),(0,[z0,z1,z8,z20,z19,z108]),(0,[z0,z1,z8,z620,z4,z7]),(0,[z0,z1,z621,z254,z4,z7]),(0,[z0,z1,z8,z225,z20,z19]),(0,[z0,z1,z20,z4,z7,z376]),(0,[z0,z1,z3,z4,z7,z622]),(0,[z0,z1,z8,z235,z4,z223])],[],[(0,[z0,z1,z8,z623,z3,z4]),(0,[z0,z1,z8,z20,z472,z4]),(0,[z0,z1,z8,z624,z4,z7]),(0,[z0,z1,z20,z230,z248,z7])],[(0,[z0,z1,z8,z625,z3,z19]),(0,[z0,z1,z8,z55,z4,z7])],[(0,[z0,z1,z8,z20,z626,z7]),(0,[z0,z1,z3,z627,z4,z7]),(0,[z11,z1,z8,z3,z628,z7]),(0,[z0,z1,z8,z20,z4,z149]),(0,[z0,z1,z8,z629,z4,z7])],[(0,[z0,z1,z318,z8,z3,z25])],[(0,[z0,z1,z2,z621,z3,z7])],[(0,[z630,z0,z1,z254,z4,z7]),(0,[z0,z1,z2,z3,z515,z19]),(0,[z0,z1,z8,z3,z70,z7])],[(0,[z130,z0,z1,z8,z20,z19]),(0,[z0,z1,z63,z135,z4,z7]),(1,[z0,z1,z59,z91,z4]),(0,[z0,z1,z106,z3,z19,z4])],[(0,[z0,z1,z8,z631,z4,z7]),(0,[z0,z1,z8,z632,z4,z7]),(0,[z0,z1,z633,z3,z4,z7]),(0,[z0,z1,z105,z8,z20,z19])],[(0,[z0,z1,z8,z3,z19,z95]),(0,[z0,z1,z8,z20,z37,z4])],[(0,[z0,z1,z177,z22,z4,z7])],[(0,[z634,z0,z1,z3,z4,z7]),(0,[z0,z1,z8,z635,z4,z7]),(0,[z0,z1,z339,z4,z412,z7]),(0,[z0,z162,z8,z163,z19,z4]),(0,[z0,z1,z8,z3,z428,z7])],[(0,[z0,z1,z8,z484,z4,z7])],[(0,[z0,z1,z3,z636,z4,z7]),(0,[z0,z1,z637,z3,z4,z7])],[(0,[z0,z278,z2,z3,z39,z7]),(0,[z0,z1,z2,z125,z20,z7]),(0,[z0,z1,z75,z3,z19,z22]),(0,[z0,z1,z8,z20,z19,z223])],[(0,[z0,z1,z213,z14,z4,z7]),(0,[z0,z1,z8,z3,z4,z638]),(0,[z0,z1,z2,z20,z117,z7]),(0,[z0,z1,z8,z580,z4,z223])],[(0,[z0,z1,z3,z22,z4,z350]),(0,[z130,z0,z1,z2,z3,z19]),(0,[z0,z1,z8,z63,z4,z7]),(0,[z0,z1,z639,z3,z4,z7]),(0,[z0,z1,z8,z75,z640,z4])],[(0,[z0,z1,z8,z4,z641,z7]),(0,[z0,z1,z8,z3,z19,z114]),(0,[z0,z1,z139,z3,z19,z4])],[(0,[z0,z1,z2,z3,z95,z7]),(0,[z0,z1,z642,z75,z3,z4])],[(0,[z435,z0,z8,z3,z19,z399]),(0,[z0,z1,z2,z76,z4,z7]),(0,[z0,z1,z124,z139,z3,z7])],[(0,[z0,z1,z261,z139,z4,z7]),(0,[z0,z1,z643,z8,z3,z19])],[],[(0,[z0,z1,z8,z3,z644,z7]),(0,[z0,z1,z8,z474,z77,z4]),(0,[z0,z277,z2,z3,z4,z7]),(0,[z0,z1,z139,z235,z4,z7])],[(0,[z0,z45,z1,z8,z77,z7]),(0,[z0,z1,z8,z20,z645,z7]),(0,[z0,z168,z2,z3,z399,z7]),(0,[z0,z1,z3,z646,z4,z7]),(0,[z0,z1,z3,z88,z250,z7])],[(0,[z293,z1,z8,z77,z4,z298]),(0,[z0,z1,z8,z368,z4,z7])],[(0,[z0,z1,z8,z165,z19,z4]),(0,[z0,z1,z647,z3,z4,z7]),(0,[z0,z1,z648,z3,z4,z7])],[(0,[z0,z1,z2,z279,z4,z7]),(0,[z0,z1,z598,z139,z3,z7])],[(0,[z0,z1,z8,z3,z474,z399]),(0,[z0,z168,z8,z421,z399,z7]),(0,[z0,z1,z8,z20,z400,z7]),(0,[z0,z1,z8,z75,z3,z19])],[(0,[z0,z1,z8,z3,z4,z649])],[(0,[z0,z1,z8,z3,z650,z7]),(0,[z0,z1,z237,z3,z4,z5]),(0,[z0,z1,z2,z3,z353,z7])]],
   [[(0,[z0,z1,z8,z77,z4,z15]),(0,[z0,z1,z8,z3,z651,z7]),(0,[z500,z0,z8,z3,z4,z7])],[(0,[z0,z1,z8,z480,z3,z173])],[(0,[z1,z101,z8,z3,z4,z7]),(0,[z0,z1,z652,z3,z4,z7]),(0,[z0,z1,z8,z93,z3,z396]),(0,[z0,z1,z8,z180,z19,z7]),(0,[z0,z1,z8,z75,z60,z4]),(0,[z0,z1,z8,z20,z62,z19])],[(0,[z0,z1,z8,z653,z4,z7]),(0,[z0,z1,z8,z654,z4,z7]),(0,[z655,z1,z8,z3,z4,z7])],[(0,[z67,z69,z8,z20,z4,z7]),(0,[z0,z1,z3,z4,z656,z92]),(0,[z0,z1,z8,z657,z60,z7])],[(0,[z0,z1,z8,z658,z3,z4]),(0,[z0,z1,z8,z659,z3,z4])],[(0,[z0,z1,z8,z3,z4,z660]),(0,[z0,z1,z8,z661,z4,z7])],[(0,[z0,z1,z8,z4,z662,z7]),(0,[z0,z1,z8,z3,z663,z4]),(0,[z0,z1,z8,z20,z438,z7])],[(0,[z0,z594,z1,z2,z3,z19]),(0,[z0,z1,z2,z3,z19,z54]),(0,[z0,z1,z318,z664,z3,z4])],[(0,[z0,z1,z8,z172,z4,z7]),(0,[z0,z1,z150,z4,z7,z665]),(0,[z0,z1,z87,z3,z71,z7])],[(0,[z0,z1,z194,z3,z19,z4]),(0,[z0,z1,z8,z414,z214,z7]),(0,[z0,z1,z8,z3,z666,z7]),(0,[z0,z1,z8,z434,z173,z7]),(0,[z0,z1,z667,z2,z20,z7])],[(0,[z0,z8,z3,z9,z39,z7]),(0,[z0,z260,z1,z254,z4,z7])],[(0,[z0,z1,z36,z75,z3,z4]),(0,[z0,z1,z8,z20,z537,z7])],[(0,[z0,z277,z8,z3,z4,z350]),(0,[z0,z1,z343,z8,z75,z4]),(0,[z0,z1,z668,z3,z4,z7]),(0,[z0,z1,z8,z3,z669,z7]),(0,[z0,z1,z8,z20,z474,z4]),(0,[z0,z1,z3,z22,z144,z7])],[(0,[z0,z1,z8,z3,z670,z7]),(0,[z0,z1,z2,z3,z245,z7]),(0,[z0,z1,z8,z4,z671,z7]),(0,[z0,z1,z8,z672,z4,z7]),(0,[z0,z1,z8,z673,z4,z7]),(0,[z0,z1,z2,z3,z25,z7])],[(0,[z0,z1,z8,z3,z4,z674]),(0,[z0,z1,z460,z8,z3,z19])],[(0,[z0,z1,z675,z20,z4,z7]),(0,[z0,z1,z676,z75,z3,z4])],[(0,[z0,z1,z8,z77,z4,z447])],[(0,[z0,z1,z24,z3,z4,z677]),(0,[z0,z1,z8,z3,z19,z678]),(1,[z0,z1,z8,z174,z7]),(0,[z0,z1,z8,z75,z3,z54])],[(0,[z0,z1,z339,z3,z4,z7]),(0,[z0,z1,z3,z73,z4,z7])],[(0,[z67,z316,z69,z8,z3,z4]),(0,[z253,z1,z8,z3,z239,z310])],[(0,[z0,z121,z1,z8,z3,z4]),(0,[z0,z1,z2,z3,z4,z199])],[(0,[z0,z1,z3,z474,z22,z4]),(0,[z0,z1,z20,z22,z54,z7]),(0,[z0,z1,z198,z3,z4,z323]),(0,[z0,z1,z8,z321,z4,z340]),(0,[z0,z1,z244,z4,z223,z7])],[(0,[z0,z1,z8,z3,z4,z679]),(0,[z0,z1,z8,z680,z4,z7]),(0,[z0,z1,z87,z8,z3,z681]),(0,[z0,z1,z8,z20,z607,z19]),(0,[z0,z1,z8,z382,z3,z19])],[(0,[z0,z1,z8,z581,z214,z7]),(0,[z0,z1,z8,z682,z4,z7]),(0,[z0,z1,z8,z683,z3,z4]),(0,[z0,z1,z24,z3,z4,z92])],[(0,[z11,z0,z1,z8,z3,z474]),(0,[z0,z8,z75,z3,z4,z42])],[(0,[z0,z1,z684,z3,z4,z7]),(0,[z0,z1,z2,z184,z4,z7]),(0,[z0,z685,z1,z3,z95,z7]),(0,[z0,z686,z8,z117,z4,z7]),(0,[z0,z1,z2,z20,z77,z7]),(0,[z0,z1,z24,z315,z4,z92])],[(0,[z371,z1,z259,z75,z3,z4]),(0,[z0,z1,z36,z3,z4,z7]),(0,[z0,z1,z2,z75,z62,z3]),(0,[z0,z1,z8,z60,z19,z4])],[(0,[z0,z1,z8,z3,z687,z7]),(0,[z0,z1,z8,z688,z3,z4]),(0,[z0,z1,z689,z3,z4,z7]),(0,[z0,z690,z1,z8,z3,z4]),(0,[z0,z1,z8,z3,z691,z7]),(1,[z0,z1,z8,z4,z231])],[],[(0,[z0,z1,z318,z261,z125,z4]),(0,[z0,z1,z490,z2,z3,z19])],[(0,[z0,z140,z8,z75,z3,z4]),(0,[z0,z1,z8,z20,z75,z54])]],
   [[(0,[z692,z0,z1,z2,z20,z7]),(0,[z0,z1,z87,z75,z3,z22])],[(0,[z0,z1,z8,z693,z126,z7]),(0,[z0,z1,z8,z694,z4,z7]),(0,[z0,z695,z8,z3,z4,z7]),(0,[z0,z1,z8,z421,z19,z4])],[(0,[z253,z0,z1,z8,z3,z173]),(0,[z0,z1,z2,z8,z445,z7])],[(0,[z0,z1,z8,z20,z696,z7]),(0,[z0,z697,z8,z117,z4,z7]),(0,[z0,z1,z8,z574,z3,z19]),(0,[z0,z1,z8,z20,z30,z7])],[(0,[z0,z1,z8,z75,z172,z4]),(0,[z0,z1,z2,z193,z3,z4])],[(0,[z0,z339,z3,z4,z42,z7]),(0,[z0,z1,z8,z30,z77,z7])],[(0,[z0,z1,z8,z698,z4,z7]),(0,[z0,z1,z8,z20,z265,z7]),(0,[z0,z1,z8,z3,z699,z7]),(0,[z0,z1,z8,z445,z4,z7]),(0,[z0,z1,z700,z3,z4,z7])],[(0,[z0,z1,z8,z75,z3,z4]),(0,[z0,z1,z8,z20,z701,z7])],[(0,[z11,z514,z1,z8,z3,z19]),(0,[z116,z0,z8,z368,z4,z7])],[(0,[z0,z1,z8,z165,z4,z149]),(0,[z0,z1,z8,z657,z3,z7])],[(0,[z0,z1,z702,z3,z4,z7]),(0,[z371,z1,z259,z3,z4,z7]),(0,[z216,z0,z1,z8,z91,z4]),(0,[z0,z1,z8,z20,z19,z399]),(0,[z0,z1,z8,z66,z4,z703]),(0,[z0,z1,z106,z3,z19,z462])],[(0,[z0,z140,z8,z20,z4,z7]),(0,[z0,z1,z2,z3,z19,z310]),(0,[z0,z1,z2,z3,z163,z19]),(0,[z0,z1,z8,z62,z77,z7])],[(0,[z67,z69,z8,z3,z126,z7]),(0,[z0,z1,z3,z25,z22,z7])],[(0,[z0,z1,z141,z127,z3,z4]),(0,[z0,z1,z29,z704,z4,z7]),(0,[z0,z1,z8,z77,z7,z604])],[(0,[z0,z1,z8,z705,z4,z7])],[(0,[z0,z1,z87,z3,z22,z181])],[(0,[z371,z0,z1,z8,z20,z19]),(0,[z0,z1,z311,z8,z20,z19]),(0,[z0,z1,z2,z3,z706,z7])],[(0,[z0,z1,z8,z19,z279,z39]),(0,[z0,z1,z2,z337,z20,z7]),(0,[z0,z1,z2,z20,z19,z7]),(0,[z0,z1,z87,z8,z20,z7])],[(0,[z0,z1,z8,z707,z4,z7]),(0,[z0,z1,z8,z37,z3,z19])],[(0,[z0,z1,z708,z3,z4,z7]),(0,[z0,z1,z8,z3,z4,z709]),(0,[z0,z1,z710,z75,z3,z4])],[(0,[z0,z1,z8,z711,z3,z4]),(0,[z0,z8,z3,z4,z9,z7]),(0,[z0,z1,z8,z125,z60,z4]),(0,[z0,z1,z8,z20,z75,z4])],[(0,[z0,z1,z8,z3,z4,z712]),(0,[z104,z1,z105,z347,z4,z7]),(0,[z130,z713,z1,z8,z4,z7]),(0,[z0,z1,z3,z95,z50,z7]),(0,[z0,z1,z8,z3,z714,z7]),(0,[z0,z1,z36,z3,z79,z4]),(0,[z0,z1,z715,z75,z3,z4]),(0,[z0,z358,z1,z3,z144,z7])],[(0,[z0,z1,z8,z3,z4,z7]),(0,[z0,z1,z213,z414,z4,z7])],[(0,[z0,z8,z3,z95,z42,z7]),(0,[z0,z1,z716,z3,z4,z7]),(0,[z0,z1,z24,z8,z174,z7]),(0,[z0,z1,z75,z270,z3,z4])],[(0,[z68,z0,z45,z1,z8,z7]),(0,[z0,z1,z3,z717,z4,z7]),(0,[z0,z1,z2,z3,z607,z7]),(0,[z0,z1,z2,z580,z3,z7]),(0,[z0,z1,z2,z3,z19,z600]),(0,[z0,z1,z20,z4,z230,z7])],[(0,[z11,z1,z8,z3,z85,z7]),(0,[z0,z718,z8,z3,z4,z7]),(0,[z0,z1,z2,z3,z719,z7]),(0,[z0,z1,z2,z3,z600,z7])],[(0,[z0,z1,z339,z3,z239,z7])],[(0,[z0,z1,z8,z720,z4,z7]),(0,[z57,z0,z1,z8,z3,z149]),(0,[z0,z1,z29,z603,z4,z7]),(0,[z0,z1,z2,z721,z20,z7]),(0,[z0,z1,z8,z3,z19,z722])],[(0,[z723,z1,z8,z3,z4,z298]),(0,[z0,z1,z8,z724,z4,z7]),(0,[z0,z1,z8,z3,z19,z265]),(0,[z0,z1,z8,z75,z3,z725])],[(0,[z0,z1,z8,z3,z4,z726]),(0,[z0,z1,z727,z8,z20,z7]),(0,[z0,z1,z8,z63,z3,z19]),(0,[z0,z1,z3,z4,z728,z7]),(0,[z0,z1,z261,z152,z4,z7]),(0,[z0,z1,z8,z20,z4,z181]),(0,[z0,z342,z8,z191,z4,z7])],[(0,[z0,z1,z3,z146,z4,z7])],[(0,[z0,z1,z8,z3,z19,z729]),(0,[z0,z1,z710,z20,z4,z7]),(0,[z0,z1,z2,z20,z150,z7])]],
   [[(0,[z57,z0,z1,z8,z3,z314]),(0,[z0,z1,z2,z20,z254,z7]),(0,[z0,z1,z2,z730,z4,z7])],[(0,[z0,z1,z180,z22,z4,z7]),(0,[z0,z1,z3,z731,z4,z7]),(0,[z0,z1,z715,z20,z4,z7]),(0,[z0,z1,z8,z75,z565,z4])],[(0,[z293,z1,z3,z22,z4,z298]),(0,[z0,z1,z2,z311,z3,z19])],[(0,[z0,z1,z8,z732,z4,z7]),(0,[z216,z0,z1,z200,z4,z7]),(1,[z11,z140,z8,z3,z7]),(0,[z0,z1,z141,z3,z474,z4]),(0,[z0,z1,z8,z733,z4,z7]),(0,[z0,z1,z8,z82,z4,z7])],[(0,[z0,z1,z8,z160,z4,z7]),(0,[z0,z1,z8,z734,z4,z7]),(0,[z0,z1,z735,z3,z4,z7]),(0,[z0,z1,z2,z620,z4,z7]),(0,[z0,z1,z2,z235,z4,z223])],[(0,[z0,z8,z3,z736,z4,z7]),(0,[z293,z0,z277,z8,z3,z4]),(0,[z0,z1,z2,z8,z3,z323])],[(0,[z0,z1,z8,z3,z737,z7]),(0,[z0,z278,z8,z77,z39,z7]),(0,[z0,z1,z2,z3,z19,z628]),(0,[z0,z1,z24,z177,z3,z4]),(0,[z0,z1,z8,z20,z54,z7]),(0,[z0,z1,z420,z3,z4,z7])],[(0,[z0,z1,z8,z738,z4,z7]),(0,[z0,z195,z178,z20,z4,z7]),(0,[z0,z1,z29,z2,z3,z19]),(0,[z0,z1,z8,z3,z54,z725])],[(0,[z0,z1,z3,z22,z4,z15]),(0,[z0,z1,z8,z20,z127,z4]),(0,[z0,z1,z739,z3,z4,z7]),(0,[z1,z8,z37,z3,z4,z38]),(0,[z0,z1,z8,z506,z173,z7]),(0,[z0,z1,z740,z3,z4,z656]),(0,[z0,z1,z8,z174,z60,z7])],[],[(0,[z0,z1,z741,z3,z22,z7]),(0,[z116,z0,z1,z2,z20,z7])],[(0,[z0,z101,z8,z3,z4,z7]),(0,[z130,z1,z8,z27,z4,z7]),(0,[z0,z1,z2,z3,z4,z149]),(0,[z0,z1,z8,z3,z19,z604])],[(0,[z0,z1,z8,z742,z4,z7]),(0,[z0,z1,z743,z254,z4,z7]),(0,[z0,z1,z8,z744,z3,z4]),(0,[z0,z1,z8,z745,z4,z7]),(0,[z0,z1,z30,z3,z22,z7])],[(0,[z0,z1,z8,z574,z3,z4])],[(0,[z68,z0,z121,z1,z8,z4]),(0,[z104,z1,z3,z746,z4,z7]),(0,[z0,z277,z8,z77,z4,z7])],[(0,[z0,z1,z747,z3,z4,z7]),(0,[z0,z195,z218,z3,z4,z7]),(0,[z0,z1,z8,z748,z3,z4]),(0,[z0,z1,z8,z421,z4,z149]),(0,[z0,z168,z8,z77,z399,z7]),(0,[z749,z0,z1,z2,z3,z19])],[(0,[z67,z11,z1,z8,z3,z19]),(0,[z253,z1,z339,z3,z4,z310]),(0,[z0,z1,z3,z135,z4,z7]),(0,[z118,z1,z8,z3,z19,z4]),(0,[z0,z1,z8,z3,z79,z4]),(0,[z0,z1,z2,z3,z428,z7]),(1,[z0,z1,z24,z3,z25]),(0,[z0,z1,z8,z4,z750,z7])],[(0,[z0,z1,z8,z75,z413,z4])],[(0,[z0,z1,z751,z3,z4,z7]),(0,[z104,z0,z1,z8,z20,z19]),(0,[z1,z8,z3,z4,z752,z7]),(0,[z0,z1,z59,z30,z4,z7]),(0,[z0,z1,z2,z3,z678,z7])],[(0,[z0,z1,z8,z753,z3,z4]),(0,[z0,z559,z1,z8,z3,z4]),(0,[z0,z1,z3,z549,z4,z7]),(0,[z0,z1,z2,z3,z754,z7]),(0,[z0,z1,z20,z4,z7,z755]),(0,[z0,z1,z8,z20,z19,z340])],[],[(0,[z67,z45,z69,z8,z3,z7]),(0,[z0,z1,z8,z347,z19,z4]),(0,[z0,z1,z2,z63,z4,z7]),(0,[z0,z1,z2,z756,z3,z7]),(0,[z0,z1,z8,z77,z353,z7])],[(0,[z0,z316,z1,z343,z8,z4]),(0,[z0,z1,z8,z3,z757,z4]),(0,[z0,z277,z8,z49,z4,z7])],[(0,[z67,z69,z194,z3,z4,z7]),(0,[z0,z316,z1,z3,z22,z4]),(0,[z0,z758,z1,z8,z4,z7]),(0,[z0,z1,z759,z77,z4,z7])],[(0,[z0,z1,z8,z207,z4,z7]),(0,[z0,z1,z8,z3,z4,z760]),(0,[z0,z1,z237,z20,z4,z7]),(0,[z0,z1,z8,z20,z761,z7])],[],[(0,[z68,z0,z1,z8,z75,z4]),(0,[z11,z0,z1,z3,z19,z22]),(0,[z0,z1,z8,z20,z239,z7])],[(0,[z104,z0,z1,z2,z3,z19]),(0,[z0,z1,z8,z161,z19,z4])],[(0,[z0,z1,z2,z178,z3,z19]),(0,[z0,z1,z8,z3,z4,z762]),(0,[z0,z1,z87,z8,z438,z7]),(0,[z0,z1,z8,z763,z4,z340])],[(0,[z0,z1,z8,z764,z4,z7]),(0,[z0,z1,z8,z20,z4,z5]),(0,[z0,z1,z2,z3,z19,z298])],[(0,[z0,z278,z8,z75,z3,z39]),(0,[z0,z1,z8,z30,z472,z3])],[(0,[z0,z1,z765,z3,z4,z7]),(0,[z0,z1,z8,z4,z346,z7]),(0,[z473,z1,z8,z3,z628,z4]),(0,[z0,z1,z3,z19,z376,z462])]],
   [[(0,[z0,z1,z766,z3,z4,z7]),(0,[z0,z1,z2,z75,z3,z19]),(0,[z0,z1,z8,z205,z77,z4]),(0,[z0,z1,z8,z4,z72,z7])],[(0,[z0,z1,z767,z3,z4,z7]),(0,[z0,z1,z75,z768,z3,z4])],[(0,[z216,z1,z769,z8,z4,z7]),(0,[z770,z0,z1,z3,z4,z7]),(0,[z0,z771,z1,z8,z3,z4]),(0,[z0,z1,z8,z772,z4,z7]),(0,[z0,z1,z8,z4,z773,z7])],[(0,[z0,z1,z8,z774,z4,z7]),(0,[z365,z0,z208,z8,z3,z4]),(0,[z0,z1,z93,z3,z22,z7]),(0,[z775,z0,z1,z2,z20,z7]),(0,[z0,z1,z2,z20,z7,z103])],[(0,[z0,z1,z8,z3,z776,z7]),(0,[z0,z777,z8,z3,z19,z399]),(0,[z0,z1,z20,z19,z22,z7]),(0,[z309,z0,z1,z8,z3,z19])],[(0,[z0,z1,z778,z3,z4,z7]),(0,[z0,z1,z2,z20,z7,z92]),(0,[z0,z1,z3,z22,z7,z722])],[(0,[z0,z1,z779,z3,z4,z7]),(0,[z0,z1,z2,z654,z4,z7]),(0,[z0,z1,z8,z235,z4,z231])],[(0,[z0,z1,z175,z20,z4,z7])],[(0,[z0,z409,z1,z8,z20,z19])],[(0,[z0,z1,z2,z20,z163,z7]),(0,[z224,z0,z1,z8,z3,z19]),(0,[z0,z1,z8,z125,z4,z340])],[(0,[z0,z1,z780,z3,z4,z7]),(0,[z435,z0,z1,z2,z20,z7]),(0,[z0,z1,z8,z3,z4,z781])],[(0,[z1,z8,z3,z108,z214,z7]),(0,[z0,z1,z8,z782,z4,z7]),(0,[z0,z1,z8,z3,z4,z783]),(0,[z0,z1,z2,z308,z3,z7]),(0,[z0,z1,z8,z77,z4,z199])],[(0,[z0,z8,z12,z122,z4,z7]),(0,[z0,z1,z8,z784,z4,z7]),(0,[z0,z1,z3,z607,z4,z352])],[(0,[z130,z1,z8,z746,z4,z7])],[(0,[z0,z1,z8,z785,z3,z4]),(0,[z0,z1,z8,z786,z3,z4])],[(0,[z371,z1,z98,z3,z4,z7]),(0,[z0,z1,z139,z3,z4,z7])],[(0,[z0,z1,z8,z12,z4,z7]),(0,[z253,z1,z8,z20,z4,z310]),(0,[z0,z1,z8,z3,z4,z787]),(0,[z0,z1,z621,z788,z4,z7]),(0,[z0,z1,z8,z20,z229,z248])],[(0,[z130,z0,z1,z8,z30,z7]),(0,[z0,z1,z8,z789,z4,z7])],[(0,[z0,z1,z8,z202,z30,z3])],[(0,[z0,z1,z8,z545,z3,z19]),(0,[z0,z1,z2,z4,z412,z7])],[(0,[z253,z0,z1,z8,z3,z95]),(0,[z0,z1,z87,z8,z20,z75])],[(0,[z0,z1,z8,z3,z790,z7]),(0,[z0,z168,z8,z3,z399,z447])],[(0,[z0,z1,z8,z791,z4,z7]),(0,[z0,z1,z8,z3,z19,z572]),(0,[z0,z1,z8,z20,z235,z19]),(0,[z0,z1,z3,z353,z7,z99]),(0,[z0,z1,z401,z3,z19,z4])],[(0,[z0,z45,z121,z1,z8,z3]),(0,[z0,z1,z3,z792,z4,z7]),(0,[z0,z1,z715,z125,z4,z340])],[(0,[z0,z1,z106,z3,z54,z7])],[],[(0,[z216,z0,z1,z18,z4,z7])],[(0,[z0,z1,z793,z3,z4,z7]),(0,[z0,z1,z8,z49,z19,z4])],[(0,[z794,z1,z8,z27,z4,z7])],[(0,[z0,z1,z795,z3,z4,z7]),(0,[z0,z1,z577,z3,z173,z7]),(0,[z0,z1,z348,z2,z3,z19]),(0,[z0,z1,z3,z4,z796,z7]),(0,[z0,z1,z8,z77,z4,z23])],[(0,[z0,z1,z8,z797,z3,z4]),(0,[z0,z1,z798,z3,z4,z7]),(0,[z0,z1,z799,z3,z4,z7])],[(0,[z67,z69,z8,z3,z4,z350]),(0,[z0,z1,z8,z800,z4,z7])]],
   [[(0,[z0,z1,z2,z3,z19,z248]),(0,[z0,z1,z8,z75,z801,z4])],[(0,[z33,z0,z1,z343,z4,z7]),(0,[z0,z1,z8,z4,z802,z7]),(0,[z803,z1,z105,z3,z4,z7]),(0,[z0,z1,z804,z3,z4,z7]),(0,[z0,z1,z493,z77,z4,z7])],[(0,[z0,z1,z8,z3,z4,z805]),(0,[z806,z0,z1,z8,z3,z95]),(0,[z0,z1,z198,z62,z3,z19]),(0,[z0,z807,z1,z8,z4,z7])],[(0,[z0,z1,z3,z808,z4,z7]),(0,[z0,z1,z8,z809,z4,z7]),(0,[z0,z1,z18,z77,z4,z7]),(0,[z0,z1,z710,z165,z4,z7])],[(0,[z0,z1,z75,z3,z18,z4]),(0,[z0,z1,z244,z150,z4,z7])],[(0,[z0,z3,z22,z122,z4,z7]),(0,[z0,z3,z4,z50,z42,z7]),(0,[z0,z1,z2,z225,z20,z7])],[(0,[z0,z1,z8,z154,z235,z4])],[(0,[z11,z1,z8,z20,z13,z7]),(0,[z0,z278,z8,z3,z79,z39])],[(0,[z0,z1,z8,z810,z3,z7])],[(0,[z0,z1,z811,z3,z4,z7]),(0,[z0,z1,z8,z812,z4,z7]),(0,[z0,z1,z3,z107,z4,z7]),(0,[z0,z1,z8,z3,z19,z78]),(0,[z0,z1,z2,z445,z4,z7])],[(0,[z0,z1,z8,z3,z4,z813]),(0,[z0,z1,z2,z75,z3,z4])],[(0,[z0,z8,z3,z239,z42,z7])],[(0,[z814,z0,z1,z3,z4,z7]),(0,[z0,z8,z3,z19,z305,z399]),(0,[z0,z1,z2,z8,z20,z75])],[(0,[z0,z1,z815,z254,z4,z7]),(0,[z0,z1,z20,z4,z71,z7])],[(0,[z0,z1,z816,z3,z4,z7]),(0,[z0,z278,z3,z22,z39,z7]),(0,[z0,z1,z8,z82,z3,z19])],[(0,[z0,z1,z8,z720,z214,z7]),(0,[z0,z1,z8,z3,z817,z7]),(0,[z0,z1,z721,z150,z4,z7]),(0,[z0,z1,z2,z595,z3,z19]),(0,[z0,z1,z3,z4,z7,z376]),(0,[z0,z1,z8,z20,z66,z19])],[(0,[z0,z1,z8,z3,z4,z818]),(0,[z0,z1,z8,z819,z4,z7]),(0,[z0,z1,z2,z820,z3,z7]),(0,[z0,z1,z8,z75,z180,z4]),(0,[z0,z1,z377,z8,z4,z423])],[(0,[z0,z140,z2,z3,z4,z7]),(0,[z57,z821,z1,z8,z3,z7]),(0,[z0,z1,z8,z3,z19,z25])],[(0,[z0,z1,z8,z822,z4,z7]),(0,[z0,z1,z2,z125,z3,z19])],[(0,[z0,z278,z8,z37,z3,z39]),(0,[z0,z1,z823,z22,z4,z7])],[(0,[z371,z0,z1,z172,z4,z7]),(0,[z0,z1,z311,z172,z4,z7]),(0,[z0,z1,z8,z3,z4,z824]),(0,[z0,z1,z3,z719,z4,z210]),(0,[z0,z1,z8,z3,z825,z4]),(0,[z0,z1,z8,z75,z449,z4])],[(0,[z0,z1,z8,z3,z826,z7])],[(0,[z1,z8,z3,z108,z395,z7]),(0,[z0,z277,z3,z22,z4,z7]),(0,[z0,z1,z339,z20,z4,z7]),(0,[z0,z1,z8,z20,z19,z144])],[(0,[z0,z1,z8,z3,z827,z7]),(0,[z0,z45,z1,z343,z8,z7]),(0,[z0,z1,z8,z828,z4,z7]),(0,[z0,z1,z2,z20,z75,z4])],[(0,[z0,z1,z8,z829,z3,z4]),(0,[z0,z45,z1,z3,z22,z7]),(0,[z0,z1,z161,z107,z4,z7]),(0,[z0,z1,z830,z3,z4,z7]),(0,[z0,z1,z8,z831,z4,z7]),(0,[z0,z1,z198,z3,z19,z7])],[(0,[z0,z1,z2,z3,z4,z7]),(0,[z216,z0,z1,z8,z20,z19]),(0,[z749,z0,z8,z3,z305,z4])],[(0,[z0,z1,z8,z3,z832,z7]),(0,[z0,z1,z8,z20,z346,z7])],[(0,[z0,z1,z8,z73,z4,z7]),(0,[z0,z1,z2,z315,z4,z7]),(0,[z0,z1,z348,z8,z3,z25]),(0,[z0,z1,z8,z20,z72,z7])],[(1,[z118,z1,z8,z3,z19])],[(0,[z0,z1,z8,z421,z4,z7]),(0,[z0,z833,z1,z3,z4,z7]),(0,[z0,z1,z8,z48,z428,z7]),(0,[z0,z1,z3,z22,z353,z7])],[(0,[z0,z1,z8,z3,z4,z834])],[(0,[z0,z1,z3,z152,z22,z7]),(0,[z0,z1,z2,z3,z835,z7])]],
   [[],[(0,[z0,z1,z8,z3,z4,z836]),(0,[z0,z1,z139,z163,z4,z7]),(0,[z0,z1,z8,z77,z4,z149]),(0,[z0,z1,z8,z3,z19,z837])],[(0,[z216,z0,z1,z2,z3,z19]),(0,[z0,z1,z193,z3,z22,z4])],[(0,[z67,z0,z1,z2,z20,z7]),(0,[z0,z1,z8,z838,z4,z7]),(0,[z0,z162,z1,z2,z20,z7]),(0,[z0,z1,z8,z63,z19,z39]),(0,[z0,z1,z318,z235,z254,z4]),(1,[z0,z1,z2,z3,z19])],[(0,[z57,z0,z1,z8,z3,z474])],[(0,[z0,z1,z8,z3,z19,z448]),(0,[z0,z1,z8,z839,z3,z7]),(0,[z0,z1,z289,z75,z3,z4])],[(0,[z1,z8,z3,z85,z13,z7]),(0,[z0,z1,z8,z77,z428,z7]),(0,[z0,z1,z2,z20,z62,z7]),(0,[z0,z1,z124,z3,z4,z7])],[(0,[z0,z1,z213,z75,z3,z4])],[(0,[z0,z1,z840,z8,z4,z7]),(0,[z0,z1,z8,z4,z841,z7]),(0,[z0,z1,z8,z77,z678,z7]),(0,[z0,z1,z261,z3,z25,z7]),(0,[z0,z1,z87,z20,z22,z7]),(0,[z0,z1,z842,z75,z3,z4])],[(0,[z0,z1,z710,z421,z4,z7]),(0,[z0,z1,z2,z20,z54,z7]),(0,[z0,z1,z843,z3,z4,z7])],[(0,[z0,z1,z3,z844,z4,z7]),(0,[z0,z1,z3,z4,z845,z7]),(0,[z224,z0,z1,z2,z20,z7]),(0,[z0,z1,z2,z8,z19,z77])],[(0,[z0,z1,z846,z8,z3,z4]),(0,[z0,z1,z8,z847,z3,z4]),(0,[z0,z1,z471,z3,z19,z4])],[(0,[z0,z1,z667,z2,z3,z19]),(0,[z599,z0,z1,z8,z3,z19])],[(0,[z0,z1,z8,z848,z3,z4]),(0,[z0,z1,z2,z3,z53,z7])],[(0,[z0,z1,z8,z3,z4,z350]),(0,[z130,z1,z2,z27,z4,z7]),(0,[z11,z8,z3,z122,z13,z7]),(0,[z0,z1,z2,z3,z19,z58]),(0,[z0,z1,z8,z20,z65,z7]),(0,[z0,z1,z24,z3,z25,z4]),(0,[z0,z1,z8,z3,z725,z7])],[(0,[z0,z1,z2,z62,z3,z323])],[(0,[z0,z1,z8,z3,z4,z849]),(0,[z0,z1,z8,z850,z4,z7]),(0,[z0,z1,z8,z3,z851,z7])],[(0,[z0,z1,z8,z161,z474,z4]),(0,[z0,z1,z8,z91,z30,z3]),(0,[z0,z1,z2,z20,z852,z7]),(0,[z0,z1,z318,z60,z4,z7]),(0,[z0,z1,z8,z3,z19,z835]),(0,[z0,z1,z8,z62,z19,z77])],[(0,[z0,z1,z8,z14,z19,z4]),(0,[z297,z0,z311,z75,z3,z4]),(0,[z0,z1,z61,z20,z248,z7])],[(0,[z0,z1,z853,z3,z4,z7]),(0,[z0,z1,z8,z854,z428,z7]),(0,[z0,z1,z59,z75,z254,z4]),(0,[z0,z1,z3,z22,z4,z199]),(0,[z0,z1,z125,z4,z99,z340])],[(0,[z0,z162,z855,z8,z4,z7]),(0,[z0,z1,z289,z3,z4,z7]),(0,[z0,z1,z8,z856,z4,z7])],[(0,[z0,z1,z8,z857,z4,z7]),(0,[z0,z2,z3,z4,z42,z7])],[(0,[z0,z1,z213,z3,z4,z7]),(0,[z0,z1,z73,z254,z4,z7])],[(0,[z0,z355,z45,z1,z8,z7]),(0,[z0,z83,z1,z8,z77,z7]),(0,[z0,z1,z8,z858,z3,z4]),(0,[z0,z1,z318,z8,z177,z4]),(0,[z0,z1,z842,z3,z4,z7])],[(0,[z0,z1,z8,z859,z4,z7]),(0,[z0,z8,z3,z19,z399,z39]),(0,[z0,z1,z8,z20,z19,z250]),(0,[z0,z1,z62,z77,z22,z7])],[],[(0,[z0,z1,z8,z3,z4,z860]),(0,[z0,z1,z8,z861,z4,z7])],[(0,[z0,z83,z1,z386,z3,z7]),(0,[z0,z1,z261,z862,z4,z7]),(0,[z0,z1,z8,z75,z64,z4])],[(0,[z0,z8,z863,z3,z4,z7]),(0,[z0,z1,z377,z8,z763,z4])],[(0,[z0,z1,z20,z54,z71,z7])],[(0,[z0,z1,z2,z3,z761,z7])],[(0,[z0,z1,z8,z3,z4,z864]),(0,[z865,z0,z1,z8,z3,z19]),(0,[z1,z105,z98,z3,z4,z7]),(0,[z0,z685,z1,z3,z4,z7]),(0,[z0,z1,z24,z8,z20,z19])]],
   [[(0,[z0,z1,z866,z3,z4,z7]),(0,[z0,z1,z8,z75,z279,z4]),(0,[z0,z1,z2,z764,z4,z7]),(0,[z0,z1,z8,z867,z4,z7])],[(0,[z0,z1,z868,z3,z4,z7]),(0,[z0,z1,z8,z3,z4,z869]),(0,[z130,z1,z8,z4,z870,z7]),(0,[z0,z1,z8,z871,z4,z7]),(0,[z0,z1,z8,z19,z279,z4]),(0,[z0,z1,z91,z139,z3,z4]),(0,[z0,z1,z318,z77,z4,z210])],[(0,[z692,z0,z1,z2,z3,z19]),(0,[z0,z1,z8,z872,z4,z7])],[(0,[z0,z1,z3,z4,z7,z873]),(0,[z0,z1,z2,z3,z22,z7]),(0,[z0,z1,z2,z4,z72,z7])],[(0,[z0,z1,z8,z874,z4,z7]),(0,[z0,z1,z8,z875,z4,z7]),(0,[z0,z1,z75,z3,z135,z4]),(0,[z0,z1,z2,z3,z250,z7]),(0,[z0,z1,z62,z3,z19,z22]),(0,[z0,z1,z8,z3,z319,z4]),(0,[z309,z1,z8,z876,z3,z4])],[(0,[z0,z8,z3,z4,z439,z350]),(0,[z0,z1,z8,z75,z445,z54])],[(0,[z0,z1,z8,z93,z3,z19])],[(0,[z0,z121,z83,z1,z8,z3])],[(0,[z0,z1,z8,z877,z4,z7]),(0,[z0,z8,z878,z3,z4,z7]),(0,[z0,z777,z8,z3,z399,z7]),(0,[z0,z1,z24,z2,z3,z19])],[(0,[z384,z1,z259,z3,z4,z7]),(0,[z514,z1,z8,z3,z4,z298]),(0,[z0,z1,z8,z459,z4,z7])],[(0,[z0,z1,z879,z150,z4,z7])],[(0,[z0,z1,z2,z20,z108,z7])],[(0,[z0,z1,z8,z3,z880,z7]),(0,[z118,z1,z8,z3,z4,z7]),(0,[z0,z1,z36,z3,z19,z39]),(0,[z0,z1,z3,z4,z94,z7])],[(0,[z0,z8,z49,z4,z42,z7]),(0,[z0,z1,z881,z3,z4,z7])],[(0,[z599,z1,z105,z3,z4,z7]),(0,[z0,z1,z8,z79,z77,z4])],[(0,[z0,z1,z8,z882,z4,z7]),(0,[z0,z1,z8,z20,z523,z7]),(0,[z0,z1,z8,z229,z77,z4])],[(0,[z0,z883,z1,z8,z4,z7]),(0,[z0,z1,z519,z8,z3,z19]),(0,[z0,z1,z884,z3,z4,z7])],[(0,[z0,z1,z8,z885,z4,z7]),(0,[z0,z1,z3,z4,z7,z886]),(0,[z0,z1,z2,z786,z3,z4]),(0,[z0,z1,z81,z20,z4,z7])],[(0,[z0,z1,z887,z3,z4,z7]),(0,[z0,z888,z8,z3,z4,z7]),(0,[z0,z1,z279,z22,z4,z7]),(0,[z0,z1,z8,z75,z54,z72])],[(0,[z0,z1,z2,z12,z4,z7]),(0,[z0,z1,z3,z22,z4,z228]),(0,[z0,z1,z8,z511,z19,z4])],[(0,[z0,z1,z36,z77,z4,z7]),(0,[z0,z1,z77,z4,z889,z7])],[(0,[z0,z1,z8,z75,z414,z4]),(0,[z67,z69,z8,z3,z4,z15])],[(0,[z253,z1,z2,z3,z4,z310]),(0,[z0,z277,z8,z3,z19,z4]),(0,[z0,z1,z3,z4,z890,z7]),(0,[z0,z1,z2,z603,z3,z19])],[(0,[z0,z891,z8,z3,z4,z7]),(0,[z0,z1,z892,z150,z4,z7]),(0,[z0,z367,z1,z8,z30,z3]),(0,[z0,z1,z8,z20,z19,z103])],[(0,[z11,z0,z140,z8,z3,z7]),(0,[z0,z1,z8,z161,z75,z4]),(0,[z0,z1,z8,z3,z893,z7]),(0,[z0,z1,z2,z3,z186,z7]),(0,[z0,z1,z8,z20,z319,z7]),(0,[z0,z1,z676,z77,z4,z7]),(0,[z0,z1,z8,z235,z383,z4]),(0,[z0,z1,z8,z3,z725,z462])],[(0,[z0,z1,z8,z894,z4,z7]),(0,[z0,z1,z24,z3,z600,z4]),(0,[z0,z1,z8,z20,z19,z92]),(0,[z0,z1,z234,z77,z4,z7])],[(0,[z0,z1,z194,z3,z214,z7]),(0,[z0,z1,z895,z3,z4,z7]),(0,[z0,z1,z8,z75,z445,z4])],[(0,[z0,z1,z386,z75,z3,z4]),(0,[z0,z208,z8,z3,z305,z4]),(0,[z0,z1,z8,z20,z19,z305]),(0,[z0,z1,z8,z75,z3,z186])],[(0,[z0,z83,z1,z8,z20,z7]),(0,[z0,z1,z8,z3,z896,z4])],[(0,[z0,z1,z125,z139,z4,z340])],[(0,[z0,z1,z8,z20,z126,z7]),(0,[z371,z1,z897,z3,z4,z7]),(0,[z57,z0,z1,z8,z76,z19]),(0,[z0,z1,z8,z3,z898,z7]),(0,[z0,z1,z59,z30,z3,z7]),(0,[z0,z1,z59,z24,z125,z4]),(0,[z0,z1,z8,z3,z19,z353])],[(0,[z0,z1,z727,z8,z3,z19]),(0,[z0,z1,z3,z79,z135,z4])]],
   [[(0,[z0,z83,z1,z8,z3,z899]),(0,[z0,z1,z141,z75,z3,z4]),(1,[z0,z1,z59,z30,z7])],[(0,[z0,z1,z8,z900,z4,z7]),(0,[z0,z1,z8,z125,z4,z901]),(0,[z0,z1,z8,z902,z4,z7]),(0,[z116,z0,z8,z75,z117,z4]),(0,[z0,z1,z62,z270,z3,z19])],[(0,[z0,z8,z903,z3,z4,z7])],[(0,[z67,z519,z8,z3,z4,z7]),(0,[z371,z0,z1,z207,z4,z7]),(0,[z371,z1,z497,z3,z4,z7]),(0,[z0,z1,z311,z207,z4,z7]),(0,[z0,z1,z8,z3,z904,z7]),(0,[z0,z278,z1,z2,z20,z7]),(0,[z0,z1,z2,z3,z19,z301]),(0,[z0,z1,z8,z75,z3,z719])],[(0,[z0,z1,z2,z905,z4,z7])],[(0,[z0,z1,z906,z3,z4,z7]),(0,[z0,z83,z1,z2,z3,z7]),(0,[z57,z0,z1,z3,z19,z22])],[(0,[z0,z1,z8,z48,z4,z7]),(0,[z0,z208,z2,z3,z4,z58]),(0,[z0,z1,z3,z4,z230,z7]),(0,[z0,z1,z24,z8,z3,z25]),(0,[z0,z1,z8,z125,z144,z4]),(0,[z0,z1,z3,z539,z19,z4])],[(0,[z216,z1,z8,z907,z4,z7]),(0,[z0,z140,z8,z77,z4,z7]),(0,[z0,z1,z8,z3,z19,z39]),(0,[z0,z1,z177,z4,z210,z7])],[(0,[z0,z1,z8,z95,z77,z7]),(0,[z0,z1,z8,z3,z908,z7]),(0,[z0,z1,z106,z20,z4,z7])],[(0,[z0,z1,z909,z254,z4,z7]),(0,[z0,z1,z8,z910,z4,z7]),(0,[z0,z1,z3,z22,z70,z7]),(0,[z0,z1,z8,z20,z911,z19])],[(0,[z0,z1,z8,z3,z19,z214]),(0,[z0,z1,z386,z3,z4,z7])],[(0,[z0,z1,z3,z22,z912,z7])],[(0,[z0,z1,z141,z20,z4,z7]),(0,[z0,z1,z8,z161,z127,z4]),(0,[z0,z1,z913,z3,z4,z7]),(0,[z0,z1,z8,z30,z3,z19])],[(0,[z0,z1,z2,z3,z214,z7]),(0,[z216,z1,z8,z914,z4,z7]),(0,[z11,z1,z2,z3,z13,z7]),(0,[z0,z1,z8,z180,z4,z7]),(0,[z599,z0,z1,z2,z20,z7]),(0,[z0,z1,z8,z125,z4,z103]),(0,[z0,z1,z915,z8,z3,z19])],[(0,[z0,z1,z3,z22,z428,z7]),(0,[z0,z1,z2,z3,z88,z7]),(0,[z0,z1,z75,z3,z4,z71])],[(0,[z0,z1,z8,z77,z4,z7]),(0,[z0,z591,z1,z2,z20,z7]),(0,[z0,z1,z8,z3,z4,z916]),(0,[z118,z0,z1,z8,z3,z19]),(0,[z0,z168,z8,z3,z19,z399]),(0,[z0,z1,z8,z3,z19,z917]),(0,[z0,z1,z348,z918,z3,z4])],[(0,[z0,z1,z8,z919,z4,z7]),(0,[z0,z1,z157,z3,z428,z7]),(0,[z0,z1,z60,z4,z7,z92])],[(0,[z45,z591,z1,z8,z3,z7])],[(0,[z0,z1,z8,z920,z3,z19]),(0,[z0,z1,z139,z20,z4,z7])],[(0,[z253,z0,z1,z8,z20,z19]),(0,[z0,z1,z8,z921,z4,z7])],[(0,[z0,z1,z8,z205,z10,z4]),(0,[z0,z1,z244,z3,z144,z7])],[(0,[z0,z1,z8,z922,z4,z7]),(0,[z0,z1,z261,z923,z4,z7]),(0,[z0,z1,z8,z37,z279,z4]),(0,[z0,z1,z8,z75,z165,z4]),(1,[z0,z1,z244,z125,z4])],[(0,[z0,z1,z49,z22,z4,z7]),(0,[z0,z1,z8,z3,z4,z924]),(0,[z0,z1,z925,z8,z20,z4])],[(0,[z0,z1,z87,z8,z20,z65]),(0,[z0,z1,z8,z4,z926,z7])],[(0,[z0,z1,z741,z8,z3,z19]),(0,[z0,z1,z8,z474,z12,z4]),(0,[z0,z1,z8,z49,z75,z4]),(0,[z0,z1,z490,z8,z3,z19]),(0,[z0,z1,z106,z82,z4,z7])],[(0,[z0,z1,z8,z20,z927,z7])],[(0,[z130,z0,z1,z139,z4,z7]),(0,[z0,z1,z8,z177,z4,z7]),(1,[z0,z1,z3,z88,z7]),(0,[z0,z1,z8,z19,z292,z462])],[(0,[z0,z1,z928,z8,z3,z4]),(0,[z0,z1,z8,z20,z17,z19]),(0,[z0,z1,z8,z4,z929,z7]),(0,[z0,z1,z710,z77,z4,z7]),(0,[z0,z1,z8,z4,z533,z7])],[(0,[z253,z0,z1,z2,z3,z19]),(0,[z0,z1,z8,z854,z4,z7]),(0,[z0,z1,z8,z3,z4,z65]),(0,[z775,z0,z1,z8,z20,z19]),(0,[z0,z568,z8,z930,z4,z7])],[(0,[z0,z1,z8,z931,z3,z4]),(0,[z0,z1,z8,z3,z932,z7]),(0,[z11,z486,z1,z8,z3,z7]),(0,[z0,z1,z715,z77,z4,z7])],[(0,[z0,z1,z37,z3,z22,z4])],[(0,[z67,z69,z8,z14,z4,z7]),(0,[z933,z1,z8,z3,z4,z7]),(0,[z0,z1,z318,z3,z4,z301])]],
   [[(0,[z0,z1,z117,z18,z4,z7])],[(0,[z293,z0,z1,z8,z3,z173]),(0,[z0,z1,z8,z934,z3,z4]),(0,[z0,z1,z3,z4,z7,z755]),(0,[z0,z1,z8,z62,z77,z323])],[(0,[z0,z1,z8,z3,z214,z350]),(0,[z0,z1,z935,z3,z22,z7]),(0,[z0,z1,z3,z353,z366,z7])],[(0,[z67,z11,z278,z8,z3,z7]),(0,[z435,z0,z1,z8,z20,z19]),(0,[z936,z0,z1,z8,z3,z19])],[(0,[z0,z1,z8,z3,z937,z4]),(0,[z0,z1,z8,z3,z4,z938])],[(0,[z0,z168,z8,z3,z399,z149]),(0,[z0,z1,z8,z939,z3,z4])],[(0,[z0,z1,z3,z95,z22,z7]),(0,[z0,z1,z8,z20,z547,z7]),(0,[z0,z153,z1,z8,z20,z19]),(0,[z0,z1,z8,z75,z3,z144])],[(0,[z216,z1,z17,z22,z4,z7]),(0,[z140,z8,z3,z108,z4,z7]),(0,[z0,z1,z8,z93,z3,z7]),(0,[z0,z1,z940,z8,z3,z19]),(1,[z0,z1,z61,z20,z7])],[(0,[z941,z0,z1,z8,z4,z7])],[(0,[z0,z1,z194,z20,z4,z7]),(0,[z0,z1,z493,z3,z19,z4])],[(0,[z0,z1,z8,z414,z4,z15]),(0,[z0,z8,z117,z368,z4,z7]),(0,[z0,z1,z942,z254,z4,z7]),(0,[z0,z1,z2,z3,z266,z7]),(0,[z0,z1,z8,z193,z10,z4]),(0,[z943,z0,z3,z944,z4,z7])],[(0,[z0,z1,z8,z254,z144,z7])],[(0,[z0,z1,z8,z3,z4,z323])],[(0,[z0,z1,z945,z3,z4,z7]),(0,[z0,z1,z8,z946,z4,z7])],[(0,[z0,z1,z947,z8,z3,z4]),(0,[z0,z8,z3,z4,z42,z7]),(0,[z0,z1,z200,z117,z4,z7]),(0,[z0,z1,z8,z948,z4,z7]),(0,[z0,z1,z8,z3,z949,z4]),(0,[z0,z1,z8,z62,z346,z7])],[(0,[z0,z153,z1,z2,z3,z19]),(0,[z0,z1,z8,z62,z72,z7]),(0,[z806,z1,z8,z950,z3,z4])],[(0,[z0,z1,z150,z73,z4,z7]),(0,[z0,z1,z198,z3,z54,z7])],[(0,[z0,z1,z8,z3,z4,z951])],[(0,[z0,z277,z8,z3,z4,z439]),(0,[z0,z1,z8,z3,z19,z181])],[(0,[z11,z1,z8,z127,z3,z13]),(0,[z1,z8,z3,z4,z7,z952]),(0,[z0,z1,z8,z75,z158,z4]),(0,[z0,z1,z318,z3,z4,z295])],[(0,[z0,z1,z953,z8,z4,z7]),(0,[z0,z1,z8,z3,z4,z899]),(0,[z0,z1,z8,z3,z954,z7]),(0,[z0,z1,z8,z955,z4,z7]),(0,[z0,z1,z8,z956,z4,z7]),(0,[z0,z1,z394,z3,z239,z7]),(0,[z0,z1,z2,z337,z3,z7])],[(0,[z0,z1,z8,z3,z4,z957]),(0,[z0,z1,z8,z3,z958,z7]),(0,[z0,z1,z8,z3,z4,z447]),(0,[z0,z1,z8,z959,z4,z7]),(0,[z0,z1,z2,z445,z3,z7])],[(0,[z0,z1,z8,z4,z960,z7])],[(0,[z0,z1,z2,z545,z3,z7]),(0,[z0,z1,z261,z704,z4,z7]),(0,[z514,z0,z1,z8,z20,z19]),(0,[z0,z1,z8,z527,z4,z7])],[],[(0,[z0,z1,z3,z961,z4,z7])],[(0,[z0,z1,z8,z962,z4,z7]),(0,[z0,z1,z8,z963,z4,z7]),(0,[z0,z1,z2,z20,z235,z7])],[(0,[z0,z1,z3,z4,z964,z7]),(0,[z0,z1,z437,z3,z4,z7])],[(0,[z0,z1,z2,z3,z361,z7]),(0,[z0,z1,z965,z3,z4,z7]),(0,[z0,z1,z8,z966,z70,z7]),(0,[z0,z1,z815,z788,z4,z7]),(0,[z0,z1,z244,z3,z19,z4])],[(0,[z0,z1,z8,z967,z3,z4]),(0,[z0,z1,z8,z275,z4,z7]),(0,[z0,z1,z8,z4,z968,z7]),(0,[z0,z1,z614,z3,z19,z4])],[(0,[z0,z1,z8,z3,z4,z969]),(0,[z0,z1,z8,z49,z239,z7])],[(0,[z0,z1,z3,z4,z210,z970])]],
   [[(0,[z118,z1,z8,z3,z214,z7]),(0,[z514,z0,z1,z2,z3,z19]),(0,[z0,z1,z8,z382,z3,z144])],[(0,[z216,z0,z1,z8,z30,z7]),(0,[z0,z1,z971,z3,z4,z7]),(0,[z0,z1,z710,z3,z4,z447]),(1,[z0,z1,z24,z177,z4])],[(0,[z371,z0,z1,z60,z4,z7]),(0,[z0,z1,z8,z972,z4,z7]),(0,[z0,z1,z311,z60,z4,z7])],[(0,[z67,z973,z8,z3,z4,z7]),(0,[z0,z1,z974,z3,z4,z7]),(0,[z0,z1,z975,z8,z3,z19]),(0,[z0,z594,z1,z2,z20,z7]),(0,[z0,z1,z2,z3,z164,z7])],[(0,[z0,z1,z69,z2,z20,z7]),(0,[z0,z1,z8,z976,z4,z7]),(0,[z116,z0,z117,z22,z4,z7]),(0,[z0,z1,z2,z3,z205,z250])],[(0,[z216,z1,z8,z189,z4,z7]),(0,[z0,z1,z977,z3,z4,z7]),(0,[z0,z1,z261,z603,z4,z7]),(0,[z0,z1,z2,z193,z3,z250]),(0,[z0,z1,z8,z75,z857,z4])],[(0,[z67,z121,z69,z8,z3,z4]),(1,[z1,z8,z189,z4,z7]),(0,[z11,z0,z1,z2,z3,z19]),(0,[z0,z1,z2,z10,z4,z7]),(0,[z0,z1,z177,z139,z4,z7])],[(0,[z1,z8,z3,z4,z978,z7]),(0,[z0,z1,z2,z3,z319,z4]),(0,[z0,z1,z4,z292,z7,z376])],[(0,[z0,z1,z218,z3,z4,z7]),(0,[z297,z0,z218,z3,z4,z7]),(0,[z0,z256,z490,z3,z4,z7])],[(0,[z0,z1,z8,z127,z12,z4])],[(0,[z0,z1,z979,z3,z4,z7]),(0,[z0,z1,z8,z3,z19,z228]),(0,[z0,z1,z460,z8,z20,z7]),(0,[z0,z1,z77,z135,z4,z7]),(0,[z0,z1,z157,z75,z3,z4]),(0,[z0,z1,z59,z8,z91,z4])],[(0,[z0,z1,z8,z3,z980,z7]),(0,[z0,z1,z2,z3,z547,z19]),(0,[z0,z1,z60,z22,z4,z7])],[(0,[z253,z1,z8,z77,z4,z310]),(0,[z0,z277,z8,z4,z412,z7]),(0,[z0,z1,z488,z75,z3,z4]),(0,[z0,z1,z59,z852,z4,z7])],[(0,[z0,z1,z8,z30,z3,z7]),(0,[z0,z1,z2,z3,z917,z7]),(0,[z0,z1,z77,z4,z7,z99]),(0,[z0,z1,z75,z648,z3,z4])],[(0,[z0,z1,z213,z3,z4,z350]),(0,[z0,z1,z8,z981,z4,z7]),(0,[z0,z1,z235,z22,z4,z223])],[(0,[z0,z1,z8,z410,z20,z19]),(1,[z0,z1,z8,z125,z144])],[(0,[z982,z1,z259,z3,z4,z7]),(0,[z0,z1,z8,z3,z4,z983])],[(0,[z0,z1,z194,z3,z126,z7]),(0,[z0,z1,z8,z20,z4,z350]),(0,[z634,z0,z45,z1,z3,z7]),(0,[z0,z1,z8,z75,z275,z4]),(0,[z0,z1,z281,z20,z4,z7])],[(0,[z0,z1,z8,z984,z4,z7]),(0,[z0,z1,z8,z985,z4,z7])],[(0,[z0,z1,z8,z63,z19,z4])],[(0,[z0,z1,z8,z3,z4,z986]),(0,[z33,z0,z1,z75,z3,z4]),(0,[z0,z8,z77,z122,z4,z7]),(0,[z0,z8,z75,z3,z122,z4]),(0,[z0,z1,z768,z3,z4,z7]),(0,[z253,z1,z8,z49,z4,z310]),(0,[z0,z372,z1,z8,z20,z19])],[(0,[z0,z1,z2,z3,z523,z7]),(0,[z0,z1,z2,z3,z19,z74])],[],[(0,[z0,z1,z3,z22,z4,z7])],[(0,[z0,z1,z251,z3,z19,z7]),(0,[z0,z1,z8,z987,z4,z7]),(0,[z0,z1,z493,z158,z4,z7]),(0,[z0,z1,z8,z180,z3,z19]),(0,[z0,z1,z3,z4,z210,z295]),(0,[z0,z1,z8,z125,z3,z144])],[(0,[z0,z1,z52,z75,z3,z4]),(0,[z11,z0,z1,z8,z19,z77]),(0,[z0,z1,z157,z3,z4,z7]),(0,[z0,z1,z124,z8,z3,z7]),(0,[z0,z1,z8,z19,z4,z292])],[(0,[z0,z1,z8,z988,z4,z7]),(0,[z0,z1,z8,z308,z75,z4])],[(0,[z0,z1,z488,z3,z4,z7]),(0,[z0,z1,z3,z4,z71,z7]),(0,[z0,z1,z8,z70,z392,z7])],[(0,[z371,z1,z989,z3,z4,z7]),(0,[z0,z162,z1,z8,z20,z19]),(0,[z0,z208,z8,z77,z4,z58])],[(0,[z0,z1,z8,z3,z474,z39]),(0,[z1,z990,z8,z3,z4,z7]),(0,[z0,z372,z1,z2,z3,z19]),(0,[z0,z1,z106,z8,z3,z19])],[(0,[z0,z1,z991,z8,z3,z7]),(0,[z0,z1,z3,z607,z25,z7])],[(0,[z0,z1,z992,z3,z4,z7]),(0,[z0,z1,z993,z3,z4,z7]),(0,[z0,z1,z8,z159,z77,z7]),(0,[z0,z1,z61,z8,z20,z7]),(0,[z0,z1,z994,z3,z4,z7])]],
   [[(0,[z0,z1,z8,z4,z995,z7]),(0,[z0,z1,z8,z996,z4,z7])],[(0,[z0,z83,z1,z8,z75,z3]),(0,[z0,z1,z2,z20,z7,z462])],[(0,[z0,z1,z8,z997,z4,z7]),(0,[z0,z1,z8,z998,z4,z7]),(0,[z0,z1,z3,z4,z999,z7])],[(0,[z0,z1,z8,z77,z214,z7]),(0,[z33,z0,z1,z3,z4,z7]),(0,[z0,z1,z8,z1000,z4,z7]),(0,[z0,z1,z1001,z3,z4,z7]),(0,[z11,z1,z8,z77,z13,z7]),(0,[z0,z1,z1002,z3,z4,z7]),(0,[z0,z256,z311,z3,z4,z7]),(0,[z0,z1,z244,z8,z125,z4])],[(0,[z67,z69,z8,z414,z4,z7]),(0,[z104,z0,z1,z60,z4,z7]),(0,[z0,z1,z8,z1003,z4,z7])],[(0,[z0,z1,z8,z3,z4,z1004]),(0,[z0,z1,z8,z3,z1005,z7]),(0,[z0,z162,z1,z2,z3,z19]),(0,[z0,z1,z3,z1006,z428,z7]),(0,[z0,z1,z318,z139,z3,z4]),(0,[z1007,z0,z1,z8,z3,z19])],[(0,[z0,z1008,z45,z1,z3,z7]),(0,[z0,z1,z161,z22,z4,z7])],[(0,[z0,z1,z756,z3,z4,z7])],[(0,[z0,z1,z3,z4,z1009,z7]),(0,[z104,z1,z105,z75,z3,z4]),(0,[z0,z1,z8,z1010,z4,z7]),(0,[z57,z0,z1,z8,z184,z19])],[(0,[z0,z1,z8,z487,z4,z7]),(0,[z0,z1,z8,z3,z4,z1011]),(0,[z0,z1,z2,z48,z4,z7])],[(0,[z0,z1012,z8,z3,z4,z7]),(0,[z0,z1,z8,z172,z19,z4]),(0,[z0,z1,z2,z3,z19,z39])],[(0,[z0,z1,z343,z386,z4,z7]),(0,[z0,z1,z8,z1013,z3,z7]),(0,[z1,z8,z3,z1014,z4,z7]),(0,[z0,z1,z8,z20,z19,z439]),(0,[z0,z1,z1015,z3,z4,z7])],[(0,[z0,z1,z8,z472,z3,z4]),(0,[z0,z1,z8,z20,z144,z7])],[(0,[z0,z1,z1016,z3,z4,z7]),(0,[z0,z1,z1017,z3,z4,z7])],[(0,[z0,z1,z62,z756,z3,z7])],[(0,[z0,z1,z2,z3,z1018,z7]),(0,[z0,z1,z8,z76,z4,z7]),(0,[z0,z1019,z8,z3,z4,z7]),(0,[z0,z1020,z8,z3,z399,z7]),(1,[z118,z278,z8,z3,z7]),(0,[z118,z1,z8,z20,z4,z7]),(0,[z1,z8,z279,z4,z38,z7]),(0,[z0,z1,z8,z3,z4,z1021]),(0,[z0,z1,z2,z3,z911,z19]),(0,[z0,z1,z8,z4,z223,z703])],[(0,[z0,z1,z3,z1022,z4,z7]),(0,[z0,z1,z8,z91,z4,z340]),(0,[z0,z1,z2,z180,z4,z7]),(0,[z775,z1,z8,z914,z4,z7]),(0,[z0,z1,z8,z75,z948,z4])],[(0,[z0,z1,z8,z3,z1023,z4]),(0,[z0,z1,z8,z1024,z4,z223]),(0,[z0,z1,z2,z10,z250,z7])],[(0,[z0,z277,z8,z3,z4,z7]),(0,[z0,z1,z8,z3,z1025,z7]),(0,[z0,z1026,z1,z8,z4,z7])],[(0,[z293,z0,z1,z8,z3,z95]),(0,[z0,z168,z8,z3,z399,z7]),(0,[z0,z1,z8,z20,z64,z7]),(0,[z0,z1,z24,z4,z392,z92]),(0,[z0,z1,z8,z1027,z4,z7])],[(0,[z0,z121,z1,z386,z3,z4]),(0,[z0,z1,z8,z4,z1028,z7])],[(0,[z0,z1,z8,z1029,z4,z7]),(0,[z0,z1,z2,z3,z173,z7]),(1,[z0,z1,z2,z308,z7])],[],[(0,[z0,z1,z8,z3,z1030,z7]),(0,[z0,z1,z8,z1031,z4,z7]),(0,[z104,z1,z105,z3,z4,z7]),(0,[z0,z1,z1032,z3,z4,z7]),(0,[z0,z1,z1033,z3,z4,z210]),(0,[z0,z1,z30,z150,z3,z7])],[(0,[z0,z1,z3,z4,z1034,z7]),(1,[z0,z1,z175,z20,z7])],[(0,[z0,z1,z8,z1035,z4,z7]),(0,[z1036,z0,z1,z8,z3,z19]),(0,[z1,z3,z22,z4,z38,z7])],[(0,[z0,z1,z8,z3,z1037,z4]),(0,[z0,z1,z339,z49,z4,z7]),(0,[z0,z1,z595,z8,z3,z19])],[(0,[z0,z1,z8,z382,z4,z328]),(0,[z0,z1,z759,z3,z4,z7])],[(0,[z0,z1,z1038,z3,z4,z7]),(0,[z0,z1,z3,z1039,z4,z7]),(0,[z0,z1,z8,z3,z19,z1040]),(0,[z0,z1,z36,z3,z19,z4])],[(0,[z0,z1,z8,z3,z470,z4]),(0,[z0,z1,z8,z1041,z4,z7]),(0,[z0,z1,z2,z311,z20,z7]),(0,[z0,z1,z3,z1042,z4,z7]),(0,[z0,z1,z8,z158,z428,z7])],[(0,[z1043,z0,z45,z1,z8,z3]),(0,[z0,z8,z3,z19,z122,z4])],[(0,[z0,z1,z2,z105,z3,z19]),(0,[z0,z1,z8,z3,z1044,z7]),(0,[z0,z168,z710,z3,z399,z7]),(0,[z0,z1,z2,z3,z4,z65]),(0,[z0,z1,z8,z308,z193,z4]),(0,[z0,z1,z445,z22,z4,z7]),(0,[z0,z1,z8,z935,z3,z19])]],
   [[(0,[z0,z1,z296,z3,z126,z7]),(0,[z1,z8,z189,z3,z4,z7]),(0,[z11,z57,z1,z8,z3,z19])],[(0,[z0,z1,z22,z4,z392,z7])],[(0,[z0,z1,z1045,z3,z4,z7]),(0,[z0,z1,z3,z22,z134,z7]),(0,[z0,z1,z29,z2,z20,z7]),(0,[z0,z1,z87,z180,z22,z7])],[(0,[z0,z1,z1046,z3,z4,z7]),(0,[z57,z0,z140,z8,z3,z7]),(0,[z0,z311,z218,z3,z4,z7])],[(0,[z0,z1,z87,z77,z22,z7])],[(0,[z1,z3,z135,z4,z38,z7]),(0,[z0,z1,z2,z77,z54,z7])],[(0,[z0,z1,z8,z3,z552,z214]),(0,[z0,z1047,z178,z3,z4,z7])],[(0,[z104,z0,z1,z91,z3,z4]),(0,[z0,z1048,z8,z3,z4,z7]),(0,[z0,z1,z8,z63,z37,z4]),(0,[z0,z1,z87,z8,z64,z19]),(0,[z0,z156,z1,z3,z4,z7]),(0,[z0,z1,z8,z445,z19,z4])],[(0,[z0,z1,z8,z3,z4,z1049]),(0,[z0,z1,z8,z1050,z3,z7])],[(0,[z0,z1,z8,z3,z4,z1051])],[(0,[z0,z1,z8,z1052,z3,z4]),(0,[z0,z1,z2,z93,z3,z7]),(0,[z0,z1,z8,z966,z4,z7])],[(0,[z0,z8,z3,z399,z1053,z7]),(0,[z371,z1,z259,z3,z19,z4]),(0,[z0,z1,z1054,z3,z4,z7])],[(0,[z692,z1,z497,z3,z4,z7])],[(0,[z11,z0,z1,z8,z3,z149]),(0,[z0,z1,z8,z1055,z4,z7]),(0,[z0,z1,z200,z75,z3,z4]),(0,[z0,z1,z289,z77,z4,z7])],[(0,[z0,z1,z8,z1056,z4,z7])],[(0,[z0,z1,z213,z77,z4,z7]),(0,[z0,z140,z8,z3,z19,z4]),(0,[z0,z1,z2,z3,z4,z323])],[(0,[z0,z1,z8,z75,z10,z4]),(0,[z0,z1,z87,z3,z19,z22])],[(0,[z0,z1,z8,z3,z4,z1057])],[(0,[z0,z316,z83,z1,z8,z3]),(0,[z0,z1,z8,z75,z347,z4]),(0,[z0,z1,z8,z77,z361,z7]),(0,[z0,z1,z8,z1058,z4,z7]),(0,[z0,z777,z1,z8,z20,z19]),(0,[z0,z1,z915,z740,z3,z4])],[(0,[z0,z1,z8,z1059,z4,z7]),(0,[z1,z8,z3,z4,z1060,z7])],[(0,[z0,z1,z8,z184,z4,z7]),(0,[z0,z1,z8,z1061,z4,z7]),(0,[z0,z1,z198,z75,z3,z4])],[(0,[z0,z1,z343,z2,z4,z7]),(0,[z0,z1,z8,z3,z1062,z4]),(0,[z0,z1,z167,z22,z4,z7]),(0,[z0,z1,z8,z640,z4,z7])],[(0,[z104,z0,z1,z2,z20,z7]),(0,[z0,z1,z82,z4,z7,z376])],[(0,[z0,z1,z8,z3,z19,z4]),(0,[z104,z1,z3,z97,z4,z7])],[(0,[z0,z1,z8,z3,z4,z1063]),(0,[z0,z1,z198,z62,z77,z7])],[(0,[z0,z277,z8,z3,z239,z7]),(0,[z0,z1,z2,z3,z1064,z7]),(0,[z118,z278,z1,z8,z3,z7])],[(0,[z0,z1,z1065,z3,z4,z7]),(0,[z1,z8,z3,z4,z41,z7]),(0,[z297,z0,z311,z77,z4,z7])],[(0,[z0,z1,z8,z3,z4,z1066]),(0,[z1067,z0,z1,z3,z4,z7]),(0,[z0,z777,z1,z2,z3,z19])],[(0,[z0,z1,z1068,z3,z4,z7]),(0,[z0,z278,z1,z8,z20,z19]),(0,[z0,z1,z2,z77,z22,z7]),(0,[z0,z541,z1,z2,z20,z7])],[(1,[z0,z1,z2,z20,z19]),(0,[z0,z1,z2,z77,z250,z7]),(0,[z0,z1,z8,z3,z205,z4]),(0,[z0,z1,z8,z77,z319,z4])],[(0,[z0,z121,z1,z2,z3,z4]),(0,[z0,z1069,z1,z8,z3,z7]),(0,[z0,z1,z8,z1070,z4,z7]),(0,[z0,z1,z1071,z8,z20,z7]),(0,[z0,z1,z8,z20,z935,z7]),(0,[z0,z1,z20,z270,z4,z7])],[(0,[z297,z0,z3,z944,z4,z7])]],
   [[(0,[z0,z1,z2,z275,z4,z7]),(0,[z0,z1,z198,z20,z4,z7]),(0,[z0,z1,z61,z75,z3,z4])],[(0,[z293,z1,z8,z20,z4,z298]),(0,[z0,z1,z8,z3,z4,z23]),(1,[z0,z1,z8,z20,z319]),(0,[z0,z1,z3,z4,z1072,z7])],[(0,[z1073,z1,z8,z17,z4,z7]),(0,[z0,z1,z8,z3,z54,z199]),(0,[z0,z1,z8,z125,z144,z340])],[(0,[z0,z1,z710,z3,z19,z4]),(0,[z0,z1,z8,z77,z917,z7])],[(0,[z0,z1,z8,z1041,z239,z7]),(0,[z0,z1,z178,z60,z4,z7]),(0,[z1074,z0,z1,z8,z3,z7]),(0,[z0,z1,z8,z1075,z19,z4]),(0,[z0,z1,z32,z3,z19,z4])],[(0,[z0,z1,z1076,z3,z4,z7]),(0,[z0,z1,z493,z3,z4,z7]),(0,[z0,z278,z1,z2,z3,z19]),(0,[z0,z1,z8,z3,z19,z1077]),(0,[z0,z1,z8,z20,z3,z65]),(0,[z0,z1,z715,z3,z19,z4])],[(0,[z0,z1,z8,z3,z1078,z7]),(0,[z0,z1,z93,z270,z3,z7])],[(0,[z0,z1,z8,z20,z4,z15]),(0,[z0,z1079,z178,z3,z4,z7]),(0,[z0,z1,z8,z1080,z4,z7]),(0,[z599,z1,z667,z3,z4,z7])],[(0,[z0,z1,z8,z1081,z4,z7])],[(0,[z0,z1,z8,z75,z3,z754]),(0,[z0,z1,z8,z1082,z4,z7]),(1,[z0,z1,z8,z63,z19]),(0,[z1083,z0,z1,z8,z3,z19])],[(0,[z11,z1,z8,z3,z19,z628])],[(0,[z0,z1,z8,z1084,z3,z4]),(0,[z0,z1,z22,z4,z292,z7]),(0,[z0,z1,z8,z19,z4,z392]),(0,[z0,z1,z8,z20,z19,z7])],[(0,[z130,z1,z8,z27,z19,z4]),(0,[z0,z1,z3,z1085,z4,z7]),(0,[z0,z1,z8,z3,z19,z725])],[(0,[z0,z1,z2,z150,z3,z19])],[(0,[z0,z1,z343,z22,z4,z7]),(0,[z0,z1,z3,z1006,z4,z7])],[(0,[z253,z277,z8,z3,z4,z310])],[(0,[z0,z1,z1086,z3,z4,z7]),(0,[z0,z1,z2,z30,z3,z7])],[(0,[z0,z1,z8,z3,z1087,z4])],[],[(0,[z0,z1,z8,z3,z4,z1088]),(0,[z0,z1,z8,z239,z1089,z7]),(0,[z118,z278,z8,z3,z4,z7]),(0,[z0,z1,z289,z3,z4,z447]),(0,[z0,z1,z59,z93,z254,z7])],[(0,[z0,z1,z2,z20,z7,z310]),(0,[z0,z1,z8,z4,z1090,z7]),(0,[z0,z1,z8,z1091,z4,z7]),(0,[z0,z1,z261,z4,z1092,z7]),(0,[z0,z260,z1,z852,z4,z7])],[(0,[z0,z1,z8,z125,z4,z416])],[],[(0,[z11,z1093,z1,z8,z3,z7])],[(0,[z0,z1094,z1,z3,z4,z7]),(0,[z104,z1,z3,z4,z1095,z7]),(0,[z0,z1,z20,z107,z4,z7]),(0,[z0,z1,z8,z19,z4,z412]),(0,[z0,z1,z3,z1096,z4,z7]),(0,[z0,z1,z348,z2,z20,z7]),(0,[z0,z1,z721,z8,z20,z19])],[(0,[z0,z1,z59,z8,z20,z19]),(0,[z0,z1,z8,z3,z7,z1097])],[(0,[z0,z1,z8,z730,z4,z7]),(0,[z0,z1,z8,z76,z3,z19])],[(0,[z0,z1,z1098,z3,z4,z7]),(0,[z0,z1,z2,z20,z210,z7]),(0,[z0,z1,z8,z82,z19,z7])],[(0,[z692,z0,z1,z8,z3,z19]),(1,[z0,z8,z368,z4,z7]),(0,[z0,z1,z91,z3,z22,z4])],[(0,[z0,z1,z1099,z3,z4,z7])],[],[(0,[z0,z1,z2,z20,z17,z7]),(0,[z0,z1,z1100,z3,z4,z7]),(0,[z0,z1,z8,z565,z4,z7])]],
   [[(1,[z67,z45,z8,z3,z7]),(0,[z0,z1,z20,z77,z22,z7])],[(0,[z0,z1,z605,z8,z20,z7]),(0,[z0,z1,z2,z3,z1101,z7]),(0,[z0,z1,z8,z4,z223,z1102]),(0,[z0,z1,z2,z20,z301,z7])],[(0,[z0,z1,z8,z3,z54,z228]),(0,[z118,z0,z278,z8,z3,z7]),(0,[z0,z1,z59,z2,z3,z19]),(0,[z0,z1,z24,z235,z150,z4]),(0,[z0,z1,z8,z3,z681,z4])],[(0,[z0,z1,z386,z77,z4,z7]),(0,[z0,z1,z2,z91,z3,z4]),(0,[z0,z1,z318,z935,z3,z4])],[(0,[z0,z1,z8,z20,z7,z722]),(1,[z0,z1,z8,z82,z19])],[(0,[z224,z1,z8,z27,z4,z7]),(0,[z0,z1,z8,z3,z4,z149]),(0,[z0,z278,z8,z3,z9,z7])],[(0,[z0,z1,z3,z1103,z4,z7]),(0,[z0,z1,z3,z1104,z4,z7]),(0,[z0,z1105,z1,z8,z95,z7]),(0,[z0,z1,z8,z158,z4,z7]),(0,[z0,z1,z915,z3,z4,z92]),(0,[z0,z1,z75,z3,z4,z99])],[(0,[z0,z1,z178,z91,z3,z4]),(0,[z0,z1,z8,z30,z7,z340]),(0,[z0,z1,z2,z318,z20,z7]),(0,[z0,z1,z8,z1106,z4,z7])],[(0,[z1107,z0,z311,z3,z4,z7]),(0,[z0,z1,z141,z77,z4,z7]),(0,[z57,z0,z1,z8,z20,z19]),(0,[z0,z1,z8,z20,z510,z7])],[(0,[z0,z1,z8,z1108,z4,z7]),(0,[z253,z0,z277,z8,z3,z4]),(0,[z0,z1,z8,z1109,z3,z19]),(0,[z0,z1,z2,z3,z19,z210])],[(0,[z67,z45,z8,z3,z4,z7]),(0,[z216,z0,z1,z139,z4,z7]),(0,[z0,z1,z2,z595,z20,z7]),(0,[z0,z1,z471,z20,z4,z7]),(0,[z0,z1,z8,z20,z319,z248])],[(0,[z0,z1,z8,z77,z173,z7])],[(0,[z0,z1,z8,z1110,z4,z7]),(0,[z0,z1,z8,z20,z443,z7]),(0,[z0,z398,z178,z3,z4,z7]),(0,[z0,z208,z1,z2,z20,z7]),(0,[z0,z1,z20,z3,z19,z22])],[(0,[z0,z1,z8,z136,z3,z19]),(0,[z1111,z1,z8,z3,z4,z7]),(0,[z0,z1,z270,z3,z4,z199])],[(0,[z0,z1,z8,z4,z223,z1112]),(0,[z0,z278,z8,z3,z19,z39]),(0,[z0,z1,z30,z3,z7,z92]),(0,[z0,z1,z8,z276,z4,z7])],[(0,[z0,z1,z8,z3,z126,z15]),(0,[z0,z162,z200,z163,z4,z7]),(0,[z0,z1,z8,z1113,z3,z4]),(0,[z0,z1,z2,z472,z3,z4]),(0,[z0,z1,z8,z3,z70,z181])],[(0,[z0,z1,z251,z3,z54,z7]),(0,[z0,z1,z8,z63,z75,z4]),(0,[z0,z1,z2,z3,z19,z19])],[(0,[z57,z0,z1,z2,z3,z19]),(0,[z0,z1,z339,z3,z95,z7]),(0,[z0,z1,z172,z22,z4,z7]),(0,[z0,z218,z178,z3,z4,z7]),(0,[z1114,z0,z1,z8,z4,z7]),(0,[z0,z1,z8,z3,z1115,z7]),(0,[z0,z1,z710,z3,z4,z149]),(0,[z0,z1,z2,z3,z19,z439])],[(0,[z0,z162,z8,z75,z163,z4]),(0,[z0,z1,z2,z2,z20,z7]),(0,[z0,z1,z2,z3,z144,z7]),(0,[z0,z1,z155,z77,z4,z7])],[(0,[z0,z1,z8,z180,z4,z65])],[(0,[z0,z1,z8,z1116,z4,z7]),(0,[z0,z1,z237,z3,z4,z228]),(0,[z0,z1,z348,z3,z4,z301])],[(0,[z67,z69,z8,z75,z3,z4]),(0,[z0,z1,z8,z3,z1117,z7]),(0,[z0,z1,z8,z77,z4,z65]),(0,[z0,z1,z8,z20,z19,z462])],[(0,[z104,z1118,z1,z3,z4,z7]),(0,[z0,z1,z8,z3,z239,z228])],[(0,[z0,z1,z8,z3,z1119,z7]),(0,[z0,z1,z1120,z3,z4,z7]),(0,[z0,z1,z24,z8,z177,z4])],[(0,[z0,z1,z8,z1121,z4,z7]),(0,[z57,z0,z1,z251,z3,z19]),(0,[z0,z1,z1122,z3,z4,z7])],[(0,[z0,z1,z8,z693,z4,z7]),(0,[z0,z1,z8,z30,z117,z7]),(0,[z0,z1,z8,z1123,z3,z19]),(0,[z0,z1,z59,z30,z254,z7])],[(0,[z0,z1,z2,z347,z4,z7])],[(0,[z0,z1,z8,z658,z3,z214]),(0,[z0,z1,z8,z1124,z3,z4]),(0,[z0,z1,z8,z4,z1125,z7]),(0,[z0,z1,z8,z1126,z4,z7])],[(0,[z0,z1,z414,z22,z4,z7]),(0,[z0,z1,z8,z3,z1127,z7]),(0,[z0,z1,z8,z93,z77,z7]),(1,[z0,z1,z8,z3,z725])],[(0,[z0,z1,z69,z8,z20,z19]),(0,[z297,z0,z1128,z3,z4,z7]),(0,[z216,z0,z1,z2,z20,z7]),(0,[z0,z1,z106,z3,z19,z7])],[(1,[z0,z1,z2,z20,z7])],[(0,[z0,z83,z1,z8,z3,z7]),(0,[z0,z1008,z1,z3,z4,z7]),(0,[z0,z1,z8,z189,z4,z7]),(0,[z0,z1,z251,z3,z4,z228]),(0,[z0,z1,z2,z3,z254,z19])]],
   [[(0,[z0,z1,z2,z161,z4,z7]),(0,[z0,z1,z642,z3,z4,z7]),(0,[z0,z1,z77,z4,z230,z7])],[(0,[z0,z1,z8,z1129,z4,z7])],[(0,[z67,z343,z69,z8,z4,z7]),(0,[z68,z0,z1,z2,z4,z7]),(0,[z0,z1,z8,z63,z54,z7])],[(0,[z0,z1,z8,z20,z837,z7]),(0,[z0,z807,z1,z8,z19,z4])],[(0,[z67,z69,z8,z3,z4,z7]),(0,[z57,z0,z1,z8,z19,z77])],[(0,[z0,z1,z8,z3,z19,z1130]),(0,[z0,z1,z318,z3,z4,z210]),(0,[z0,z1,z8,z20,z914,z19]),(0,[z0,z1,z8,z20,z515,z19]),(0,[z0,z1,z8,z77,z4,z323]),(0,[z0,z1,z8,z82,z19,z462])],[(0,[z0,z1,z69,z2,z3,z19]),(0,[z11,z1,z8,z75,z3,z13]),(0,[z0,z256,z1,z2,z3,z19]),(0,[z0,z1,z2,z19,z77,z4])],[(0,[z216,z1,z8,z75,z17,z4]),(0,[z130,z1,z8,z330,z4,z7]),(0,[z0,z1,z251,z3,z4,z5]),(0,[z0,z1,z8,z64,z4,z7]),(0,[z0,z1,z8,z62,z64,z7]),(0,[z0,z1,z87,z8,z445,z7]),(0,[z0,z1,z8,z20,z75,z19])],[(0,[z0,z1,z8,z1131,z4,z7]),(0,[z0,z1,z8,z75,z421,z4])],[(0,[z0,z1,z8,z1132,z4,z7])],[(0,[z0,z1,z8,z3,z7,z1133]),(0,[z0,z1,z22,z4,z521,z7]),(0,[z0,z1,z8,z20,z229,z4]),(0,[z0,z1,z106,z4,z292,z7])],[(0,[z0,z1,z8,z3,z1134,z4]),(0,[z0,z1,z3,z4,z7,z1135]),(0,[z0,z1,z8,z1136,z4,z7])],[(0,[z0,z1,z1137,z3,z4,z7]),(0,[z0,z1,z8,z91,z117,z4]),(0,[z0,z1,z8,z125,z4,z1138]),(0,[z0,z1,z2,z596,z3,z19]),(0,[z0,z1,z8,z235,z60,z4]),(0,[z0,z1,z335,z3,z4,z7])],[(0,[z0,z1,z8,z4,z412,z7]),(0,[z0,z1,z8,z3,z474,z4]),(0,[z0,z278,z8,z20,z39,z7]),(0,[z118,z1,z3,z22,z4,z7]),(0,[z0,z1,z8,z1139,z4,z7])],[(0,[z0,z1,z1140,z150,z4,z7]),(0,[z0,z1,z596,z8,z20,z19])],[(0,[z0,z1,z8,z3,z19,z912]),(0,[z0,z1,z8,z1141,z3,z19])],[(0,[z0,z1142,z8,z3,z4,z7]),(0,[z0,z1,z675,z3,z4,z7]),(0,[z0,z1,z8,z3,z1143,z7]),(0,[z0,z1,z1144,z3,z4,z7]),(0,[z0,z1,z24,z3,z25,z92]),(0,[z0,z1,z3,z19,z4,z99])],[(0,[z67,z386,z69,z3,z4,z7]),(0,[z435,z0,z45,z8,z3,z7]),(0,[z0,z1,z8,z20,z95,z7]),(0,[z0,z168,z289,z3,z399,z7])],[(0,[z0,z1,z8,z3,z1145,z7]),(0,[z0,z1,z2,z3,z19,z13])],[(0,[z0,z1,z1146,z3,z4,z7]),(0,[z0,z1,z8,z3,z4,z1147]),(0,[z0,z1,z8,z1148,z3,z19])],[(0,[z0,z1,z1149,z8,z4,z7]),(0,[z0,z1,z2,z4,z392,z7])],[(0,[z11,z140,z8,z3,z4,z7]),(0,[z0,z277,z8,z20,z4,z7]),(0,[z0,z1,z3,z961,z173,z7]),(0,[z0,z1,z198,z8,z3,z19])],[(0,[z0,z1,z8,z1150,z4,z7]),(0,[z0,z1,z3,z4,z1151,z7])],[(0,[z0,z1,z3,z1152,z4,z7]),(0,[z0,z1,z175,z8,z20,z7]),(0,[z0,z1,z8,z229,z3,z4]),(0,[z0,z1,z62,z270,z77,z7])],[(0,[z33,z0,z316,z1,z3,z4]),(0,[z0,z1,z8,z3,z1153,z7]),(0,[z0,z1,z254,z4,z7,z267]),(0,[z0,z1,z59,z472,z254,z4])],[(0,[z0,z1,z8,z14,z126,z7]),(0,[z0,z1,z3,z1154,z4,z7]),(0,[z0,z1,z8,z75,z3,z70]),(0,[z0,z1,z925,z8,z3,z4])],[(0,[z0,z1,z194,z3,z4,z15]),(0,[z0,z195,z178,z172,z4,z7]),(0,[z0,z1,z244,z254,z4,z7]),(0,[z0,z1,z261,z1155,z4,z7]),(0,[z0,z1,z2,z3,z19,z4])],[(0,[z68,z0,z1,z22,z4,z7]),(0,[z0,z1,z8,z3,z1156,z7]),(0,[z293,z0,z1,z2,z3,z19]),(0,[z0,z1,z8,z75,z30,z3]),(0,[z0,z1,z8,z62,z3,z114])],[(0,[z0,z1,z8,z75,z12,z4]),(0,[z0,z1,z261,z150,z4,z7]),(0,[z0,z1,z8,z20,z353,z7]),(0,[z0,z1,z676,z3,z4,z7])],[(0,[z67,z8,z3,z1157,z4,z7]),(0,[z0,z1,z8,z19,z12,z4]),(0,[z57,z0,z1,z237,z3,z19])],[(0,[z0,z1,z1158,z3,z4,z7]),(0,[z0,z1,z8,z20,z20,z19])],[(0,[z775,z0,z1,z8,z3,z19]),(0,[z0,z1,z8,z28,z3,z19]),(0,[z0,z1,z2,z3,z656,z7]),(0,[z0,z1,z8,z763,z3,z19])]],
   [[(0,[z293,z1,z8,z950,z3,z4]),(0,[z0,z1,z2,z3,z205,z4])],[(0,[z0,z1,z8,z3,z314,z4])],[(0,[z0,z1159,z1,z8,z4,z7]),(0,[z16,z1,z8,z1160,z4,z7])],[(0,[z0,z1,z1161,z3,z4,z7]),(0,[z0,z1162,z1,z8,z3,z4]),(0,[z0,z1,z8,z1163,z4,z7]),(0,[z0,z1,z24,z2,z20,z7]),(1,[z0,z1,z106,z3,z19])],[(0,[z806,z0,z1,z8,z3,z19]),(0,[z0,z1,z8,z1164,z3,z4]),(0,[z0,z1,z1165,z3,z4,z7])],[],[(0,[z0,z1,z8,z3,z1166,z7]),(0,[z0,z1,z8,z3,z1167,z4]),(0,[z0,z1,z2,z270,z3,z7])],[(0,[z435,z0,z121,z8,z3,z4]),(0,[z253,z1,z8,z3,z628,z4]),(0,[z0,z1,z596,z3,z607,z4])],[],[(0,[z0,z1,z8,z3,z19,z1168]),(0,[z0,z1,z157,z48,z4,z7])],[(0,[z0,z1,z8,z3,z19,z399]),(0,[z0,z278,z3,z135,z39,z7]),(0,[z0,z1,z8,z3,z1169,z4]),(0,[z0,z1,z87,z8,z3,z323])],[(0,[z0,z140,z8,z3,z4,z7]),(0,[z118,z8,z3,z399,z4,z7]),(0,[z0,z1,z36,z3,z54,z7]),(0,[z0,z1,z8,z20,z25,z7]),(0,[z0,z1,z8,z20,z3,z319])],[(0,[z0,z1,z8,z3,z1170,z7]),(0,[z0,z1,z8,z3,z1171,z7]),(0,[z0,z1,z3,z4,z1172,z7]),(0,[z0,z195,z595,z3,z4,z7])],[(0,[z0,z1,z1173,z3,z4,z7]),(0,[z0,z1,z3,z4,z1174,z7])],[(0,[z0,z1,z8,z75,z3,z761]),(0,[z0,z1,z8,z75,z62,z77])],[(0,[z0,z1,z1175,z3,z4,z7])],[(0,[z0,z1,z8,z3,z1176,z4])],[(0,[z0,z1,z8,z75,z3,z239]),(0,[z278,z8,z3,z38,z39,z7]),(0,[z0,z1,z2,z3,z19,z7])],[(0,[z1,z98,z8,z3,z4,z7]),(0,[z116,z0,z8,z381,z4,z7]),(0,[z0,z1,z157,z77,z4,z7]),(0,[z0,z1,z8,z20,z4,z199])],[(0,[z0,z1,z8,z3,z4,z1177]),(0,[z0,z1,z3,z22,z173,z7])],[(0,[z0,z1,z488,z77,z4,z7])],[(0,[z0,z45,z316,z1,z8,z3]),(0,[z0,z1,z289,z3,z19,z4]),(0,[z0,z1,z157,z3,z173,z7]),(0,[z0,z1,z8,z315,z4,z7]),(0,[z0,z1,z8,z91,z77,z4]),(0,[z0,z1,z8,z93,z472,z3])],[(0,[z0,z1178,z311,z3,z4,z7]),(0,[z0,z1,z1179,z3,z4,z7])],[(0,[z0,z1,z213,z3,z19,z4]),(0,[z1,z8,z3,z4,z41,z310]),(0,[z0,z1,z8,z1180,z3,z4]),(0,[z0,z1,z261,z177,z4,z7]),(0,[z0,z1,z2,z3,z205,z7])],[(0,[z0,z195,z178,z75,z3,z4]),(0,[z0,z1,z87,z8,z20,z181]),(0,[z0,z1,z75,z3,z4,z230])],[(0,[z0,z1,z8,z62,z3,z65]),(0,[z0,z1,z8,z1181,z4,z7])],[(0,[z0,z1,z8,z20,z19,z77])],[(0,[z0,z316,z1,z8,z77,z4])],[(0,[z33,z0,z1,z77,z4,z7]),(0,[z0,z1,z1182,z3,z4,z7]),(0,[z0,z1,z8,z20,z1183,z4])],[(0,[z0,z1,z8,z1184,z4,z7]),(0,[z0,z8,z3,z399,z9,z7]),(0,[z0,z168,z1,z8,z20,z19]),(0,[z0,z1,z8,z3,z4,z181]),(0,[z0,z1,z3,z22,z4,z65])],[(0,[z0,z1,z8,z1185,z4,z7]),(0,[z1043,z0,z1,z8,z3,z4]),(0,[z1186,z0,z1,z8,z4,z7]),(0,[z0,z1,z261,z75,z150,z4]),(0,[z0,z1,z8,z186,z4,z223])],[(0,[z0,z316,z1,z386,z3,z4]),(0,[z0,z8,z3,z4,z1187,z7]),(0,[z0,z1,z710,z3,z4,z7]),(0,[z0,z1,z8,z4,z1188,z7])]],
   [[(0,[z0,z208,z8,z3,z4,z179]),(0,[z0,z1,z32,z3,z4,z7]),(0,[z0,z1,z110,z3,z353,z7]),(0,[z0,z1,z8,z1075,z4,z7])],[(0,[z0,z1,z52,z77,z4,z7]),(0,[z0,z1,z715,z3,z4,z7]),(0,[z0,z1,z8,z472,z77,z4]),(1,[z0,z1,z2,z20,z75]),(0,[z0,z260,z1,z8,z20,z19])],[(0,[z0,z1,z8,z1189,z4,z7]),(0,[z0,z1,z8,z3,z1190,z7]),(0,[z297,z0,z311,z3,z19,z4]),(0,[z0,z1,z1191,z3,z4,z7])],[(0,[z749,z0,z1,z8,z20,z19]),(0,[z0,z1,z175,z75,z3,z54])],[(0,[z0,z1,z194,z14,z4,z7]),(0,[z0,z1,z2,z3,z19,z108]),(0,[z0,z8,z3,z4,z7,z179]),(0,[z0,z1,z59,z4,z1192,z7])],[(0,[z0,z8,z3,z4,z179,z58])],[(0,[z0,z1,z8,z159,z3,z19]),(0,[z0,z168,z1,z2,z3,z19])],[(0,[z0,z195,z178,z3,z4,z7])],[(0,[z0,z1,z8,z20,z19,z310]),(0,[z1,z8,z77,z4,z38,z7]),(0,[z0,z1,z493,z20,z4,z7]),(0,[z0,z1,z8,z77,z144,z7])],[(0,[z0,z1,z237,z75,z3,z4]),(0,[z0,z1,z2,z158,z4,z7]),(0,[z0,z1,z8,z75,z93,z3])],[(0,[z67,z0,z45,z8,z3,z7]),(0,[z253,z1,z8,z4,z412,z310]),(0,[z0,z260,z1,z2,z3,z19])],[(0,[z0,z1,z1193,z3,z4,z7])],[(0,[z1036,z0,z278,z8,z3,z7])],[(0,[z0,z1,z3,z474,z107,z4]),(0,[z0,z1,z8,z20,z706,z7]),(0,[z0,z1,z3,z22,z4,z323]),(0,[z0,z1,z24,z3,z70,z92])],[],[(0,[z0,z758,z1,z8,z25,z7])],[(0,[z0,z1,z8,z3,z1194,z4]),(0,[z104,z1,z105,z77,z4,z7]),(0,[z0,z1,z1195,z3,z4,z7]),(0,[z0,z1,z2,z87,z20,z7]),(0,[z0,z1,z75,z77,z22,z4])],[(0,[z0,z1,z1196,z3,z4,z7])],[(0,[z0,z1,z8,z20,z4,z228]),(0,[z0,z1,z8,z410,z3,z19]),(0,[z0,z1,z59,z547,z4,z7]),(0,[z0,z1,z8,z125,z353,z340])],[(0,[z0,z1,z8,z3,z1197,z7]),(0,[z0,z1,z741,z8,z20,z7]),(0,[z0,z1,z2,z3,z19,z223]),(0,[z0,z1,z24,z3,z4,z295]),(0,[z0,z1,z8,z82,z54,z7])],[(0,[z0,z1,z251,z75,z3,z4]),(0,[z0,z1,z8,z20,z191,z19])],[(0,[z0,z541,z1,z8,z20,z19]),(0,[z0,z1,z77,z4,z71,z7])],[(0,[z0,z1,z8,z4,z1089,z7]),(0,[z0,z1,z3,z22,z4,z447]),(0,[z0,z1,z8,z20,z193,z4]),(0,[z0,z1,z8,z20,z719,z7])],[(0,[z0,z1,z2,z14,z4,z7]),(0,[z0,z1,z8,z3,z1198,z4]),(0,[z253,z0,z1,z2,z20,z7]),(1,[z0,z1,z20,z19,z22]),(0,[z0,z1,z175,z445,z4,z7])],[(0,[z67,z69,z8,z3,z214,z7]),(0,[z0,z1,z237,z3,z4,z7]),(0,[z0,z1,z8,z1199,z4,z7]),(0,[z0,z1,z721,z337,z4,z7]),(0,[z0,z1,z61,z20,z3,z7]),(0,[z0,z1,z175,z75,z3,z4])],[(0,[z0,z1,z2,z20,z328,z7])],[(0,[z0,z1,z8,z3,z239,z7]),(0,[z0,z1,z8,z91,z20,z4])],[(0,[z0,z1,z1200,z3,z4,z7]),(0,[z0,z1,z20,z4,z50,z7]),(0,[z0,z1,z3,z4,z7,z1201]),(0,[z0,z1,z2,z3,z19,z462]),(0,[z0,z1,z244,z20,z4,z7])],[(0,[z0,z83,z1,z702,z3,z7]),(0,[z0,z1,z1202,z8,z4,z7])],[(0,[z0,z1,z8,z3,z4,z1203]),(0,[z0,z1,z8,z1204,z4,z7]),(0,[z0,z8,z20,z4,z42,z7]),(0,[z0,z1,z8,z3,z4,z1205]),(0,[z0,z1,z61,z3,z319,z4])],[(0,[z0,z1,z8,z414,z126,z7]),(0,[z1206,z1,z8,z3,z4,z7]),(0,[z0,z541,z1,z2,z3,z19]),(0,[z0,z1,z82,z22,z4,z7])],[(0,[z0,z195,z1,z8,z20,z19]),(0,[z0,z1,z177,z254,z4,z7])]],
   [[(0,[z0,z1,z1207,z3,z4,z7]),(0,[z67,z0,z121,z8,z3,z4]),(0,[z68,z0,z1,z8,z19,z4]),(0,[z0,z316,z1,z8,z20,z4]),(0,[z0,z1,z251,z20,z4,z7]),(0,[z0,z1,z2,z3,z400,z7]),(0,[z0,z1,z8,z93,z3,z1021])],[(0,[z0,z1,z8,z801,z4,z7]),(0,[z0,z1,z8,z1208,z4,z7]),(0,[z0,z1,z8,z3,z1209,z7])],[(0,[z0,z1,z8,z3,z19,z1064]),(0,[z0,z1,z2,z308,z4,z7]),(0,[z0,z1,z3,z19,z4,z230]),(0,[z0,z1,z8,z66,z144,z7])],[(0,[z0,z1,z3,z22,z171,z7]),(0,[z0,z1,z289,z3,z4,z149]),(0,[z0,z1,z2,z8,z308,z7]),(0,[z0,z1,z8,z20,z19,z628]),(0,[z0,z153,z1,z8,z4,z340])],[(0,[z0,z1,z1210,z3,z4,z7]),(0,[z118,z1,z8,z3,z19,z7]),(0,[z0,z1,z8,z174,z4,z7])],[(0,[z0,z140,z8,z12,z4,z7]),(0,[z0,z1,z3,z4,z1211,z7])],[(0,[z0,z1,z8,z3,z1212,z7]),(0,[z0,z168,z8,z3,z9,z7])],[(0,[z67,z69,z2,z3,z4,z7]),(0,[z1213,z0,z1,z3,z4,z7]),(0,[z0,z1,z8,z48,z19,z4]),(0,[z0,z1,z175,z3,z4,z7]),(0,[z0,z1,z24,z740,z3,z4])],[(0,[z0,z1,z8,z3,z1214,z7]),(0,[z0,z277,z3,z4,z50,z7]),(0,[z0,z195,z1,z2,z3,z19]),(0,[z0,z1,z8,z20,z70,z7])],[(0,[z0,z1,z8,z1215,z3,z4]),(0,[z0,z316,z1,z2,z3,z4]),(0,[z0,z1,z2,z1216,z3,z7])],[(0,[z0,z1,z8,z3,z1217,z7]),(0,[z0,z1,z8,z20,z912,z7]),(0,[z0,z153,z1,z2,z20,z7]),(0,[z0,z1,z2,z235,z3,z19]),(0,[z0,z1,z2,z64,z4,z7])],[(0,[z0,z1,z3,z1152,z214,z7]),(0,[z0,z1,z386,z3,z19,z4])],[(0,[z0,z1,z8,z14,z4,z350]),(0,[z0,z1,z184,z22,z4,z7]),(0,[z0,z1,z1218,z8,z3,z19]),(0,[z0,z1,z8,z191,z3,z19])],[(0,[z0,z8,z3,z4,z7,z1219]),(0,[z0,z1,z8,z592,z4,z7]),(0,[z0,z1,z3,z1220,z4,z7]),(0,[z0,z1,z8,z20,z428,z7]),(0,[z0,z1,z229,z3,z22,z4])],[(0,[z0,z1,z1221,z3,z4,z7]),(0,[z0,z1,z279,z135,z4,z7]),(0,[z0,z1,z8,z180,z19,z4])],[(0,[z0,z1,z2,z3,z537,z7]),(0,[z0,z1,z8,z20,z416,z7]),(0,[z0,z541,z1,z3,z600,z4])],[(0,[z0,z1,z2,z3,z474,z4]),(0,[z0,z1,z141,z3,z19,z4]),(0,[z253,z1,z8,z3,z4,z310]),(0,[z0,z1,z8,z20,z754,z7]),(0,[z0,z1,z8,z603,z3,z19])],[(0,[z11,z1,z8,z3,z214,z7]),(0,[z0,z1,z8,z3,z4,z1222]),(0,[z0,z1,z8,z30,z163,z7]),(0,[z0,z1,z270,z3,z4,z7]),(0,[z0,z1,z8,z382,z4,z223])],[(0,[z0,z1,z3,z319,z4,z230])],[(0,[z0,z1,z8,z75,z3,z126]),(0,[z0,z1,z1223,z3,z4,z7]),(0,[z0,z1,z87,z8,z20,z19])],[(0,[z0,z1,z8,z1224,z4,z7]),(0,[z0,z1225,z311,z3,z4,z7]),(0,[z0,z1,z8,z20,z498,z7]),(1,[z0,z1,z198,z3,z19])],[(0,[z0,z1,z8,z1226,z4,z7]),(0,[z0,z1,z200,z77,z4,z7]),(0,[z0,z1,z493,z48,z4,z7])],[(0,[z0,z1,z8,z1227,z4,z7]),(0,[z0,z8,z3,z474,z122,z4])],[(0,[z252,z0,z45,z1,z8,z7]),(0,[z0,z1,z76,z22,z4,z7]),(0,[z0,z1,z175,z20,z54,z7])],[(0,[z0,z1,z8,z3,z1228,z7])],[(0,[z116,z0,z8,z117,z4,z7]),(0,[z0,z1,z59,z91,z4,z7]),(0,[z0,z1,z8,z235,z4,z1229])],[(0,[z0,z1,z8,z20,z19,z298]),(0,[z0,z1,z2,z3,z78,z7]),(0,[z0,z1,z1230,z3,z4,z7]),(0,[z0,z1,z2,z229,z3,z4]),(0,[z0,z1,z2,z3,z607,z19]),(0,[z0,z1,z2,z580,z3,z19])],[(0,[z0,z1,z421,z22,z4,z7]),(0,[z0,z1,z8,z177,z19,z4])],[(0,[z0,z1,z1231,z3,z4,z7]),(0,[z0,z1,z3,z4,z1232,z7]),(0,[z0,z1,z1233,z3,z4,z7]),(0,[z0,z1,z275,z22,z4,z7]),(0,[z0,z1,z29,z8,z20,z7]),(0,[z0,z1,z87,z64,z22,z7]),(0,[z0,z1,z198,z77,z4,z7])],[(0,[z0,z1,z1234,z3,z4,z7]),(0,[z0,z1,z3,z4,z889,z7])],[(0,[z0,z208,z8,z3,z4,z350]),(0,[z0,z140,z3,z107,z4,z7]),(0,[z0,z162,z8,z368,z4,z7]),(0,[z0,z1,z8,z905,z4,z7]),(0,[z0,z1,z815,z8,z20,z7]),(0,[z0,z1,z494,z8,z4,z7])],[(0,[z0,z140,z8,z3,z214,z7]),(0,[z11,z140,z8,z3,z13,z7]),(0,[z0,z1,z1235,z3,z4,z7]),(0,[z0,z1,z2,z3,z453,z7])]],
   [[(0,[z0,z45,z1,z386,z3,z7]),(0,[z0,z208,z8,z3,z4,z58]),(0,[z0,z1,z8,z353,z72,z7])],[(0,[z11,z0,z1,z2,z20,z7]),(0,[z0,z1,z493,z3,z173,z7]),(0,[z0,z1,z244,z125,z3,z4])],[(0,[z0,z1,z150,z678,z4,z7])],[(0,[z0,z1,z605,z8,z3,z19]),(0,[z0,z1,z2,z27,z3,z19]),(0,[z0,z1,z22,z4,z412,z7]),(0,[z0,z1,z8,z1236,z4,z7]),(0,[z0,z1,z8,z75,z315,z4])],[(0,[z67,z69,z213,z3,z4,z7]),(0,[z0,z2,z3,z122,z4,z7]),(0,[z0,z1,z8,z91,z163,z4]),(0,[z0,z1,z139,z117,z4,z7])],[(0,[z0,z208,z1,z8,z20,z19]),(0,[z0,z1,z24,z139,z3,z4])],[(0,[z0,z1,z8,z1237,z3,z7]),(0,[z0,z140,z8,z3,z399,z7]),(0,[z0,z1,z3,z239,z50,z7]),(0,[z0,z1,z20,z22,z4,z7])],[(0,[z0,z1,z8,z3,z214,z7]),(0,[z11,z1,z8,z3,z13,z7]),(0,[z0,z1,z339,z75,z3,z4])],[(0,[z0,z1,z8,z20,z489,z7]),(0,[z0,z1,z8,z3,z88,z7]),(0,[z0,z1,z318,z20,z4,z210]),(0,[z0,z1,z61,z77,z4,z7]),(0,[z0,z1,z8,z144,z223,z7])],[(0,[z0,z1,z194,z414,z4,z7]),(0,[z0,z1,z347,z22,z4,z7]),(0,[z0,z1,z8,z75,z3,z173]),(0,[z0,z1,z2,z318,z3,z19])],[(0,[z371,z1,z1238,z3,z4,z7]),(0,[z0,z1,z8,z3,z19,z134]),(0,[z0,z1,z8,z166,z3,z4])],[(0,[z0,z1105,z1,z8,z4,z7]),(0,[z0,z1,z2,z8,z20,z19])],[(0,[z1,z8,z3,z4,z298,z41])],[(0,[z0,z1,z2,z3,z19,z399]),(0,[z0,z1,z2,z308,z250,z7]),(0,[z0,z1,z8,z4,z231,z340])],[(0,[z104,z1,z98,z3,z4,z7]),(0,[z0,z1,z8,z3,z95,z58]),(0,[z0,z208,z1,z2,z3,z19]),(0,[z0,z1,z8,z3,z19,z681])],[(0,[z0,z1,z343,z8,z4,z7]),(0,[z0,z1,z8,z63,z79,z4]),(0,[z0,z1,z87,z8,z19,z77])],[(0,[z0,z1,z20,z18,z4,z7]),(0,[z0,z1,z1239,z3,z4,z7]),(0,[z0,z1,z87,z8,z3,z205]),(0,[z0,z1,z8,z20,z852,z19])],[(0,[z0,z1,z2,z136,z3,z7]),(0,[z0,z1,z24,z3,z4,z74]),(0,[z0,z1,z244,z125,z4,z340]),(0,[z0,z1,z175,z4,z72,z7])],[(0,[z0,z1,z127,z3,z107,z4]),(0,[z0,z277,z8,z3,z4,z58]),(0,[z0,z1240,z8,z163,z4,z7])],[],[(0,[z0,z168,z3,z22,z399,z7]),(0,[z0,z1,z2,z2,z3,z19])],[(0,[z11,z591,z1,z8,z3,z19]),(0,[z0,z1,z8,z128,z428,z7])],[(0,[z0,z1,z8,z3,z19,z428]),(0,[z0,z541,z1,z8,z20,z7]),(0,[z0,z1,z8,z3,z19,z144])],[(1,[z0,z1,z8,z20,z19])],[(0,[z0,z1,z12,z107,z4,z7]),(0,[z0,z372,z1,z2,z20,z7]),(0,[z0,z1,z24,z20,z4,z92]),(0,[z0,z1,z8,z1183,z3,z4])],[(0,[z0,z1,z2,z445,z54,z7])],[(0,[z0,z1,z3,z4,z7,z1241]),(0,[z0,z1,z8,z4,z1242,z7]),(0,[z0,z1,z8,z3,z346,z7])],[(0,[z0,z1,z8,z1243,z3,z4]),(0,[z0,z1,z36,z20,z4,z7]),(0,[z0,z1,z8,z3,z4,z1244])],[(0,[z0,z1,z2,z414,z4,z7])],[(0,[z0,z1245,z8,z3,z4,z7]),(0,[z0,z1,z2,z20,z19,z4]),(0,[z0,z1,z8,z70,z750,z7]),(0,[z0,z1,z8,z20,z19,z248])],[(0,[z0,z1,z8,z3,z4,z1246]),(0,[z0,z1,z8,z275,z19,z4]),(0,[z1,z8,z75,z3,z4,z38])],[(0,[z0,z1,z8,z753,z3,z126]),(0,[z297,z0,z1,z2,z20,z7]),(0,[z0,z1,z8,z62,z3,z319])]],
   [[(0,[z0,z1,z1247,z254,z4,z7]),(0,[z0,z1,z318,z3,z4,z1248]),(0,[z0,z1,z2,z3,z19,z77]),(0,[z0,z1,z2,z3,z4,z181])],[(0,[z0,z45,z1,z8,z20,z7])],[(0,[z0,z1,z1249,z3,z4,z7]),(0,[z0,z1,z8,z158,z173,z7])],[(0,[z0,z1,z2,z3,z1250,z7])],[(0,[z0,z1,z2,z3,z71,z7])],[(0,[z0,z1,z8,z556,z4,z7])],[(0,[z0,z1,z1251,z8,z3,z7]),(0,[z253,z973,z1,z8,z3,z4]),(0,[z118,z278,z8,z3,z39,z7]),(0,[z0,z1,z2,z497,z3,z19])],[(0,[z0,z1,z8,z3,z1252,z7]),(0,[z0,z3,z107,z122,z4,z7]),(1,[z0,z1,z251,z3,z19]),(0,[z0,z1253,z1,z3,z4,z7])],[(0,[z0,z1,z8,z1254,z4,z7]),(0,[z0,z1,z8,z1255,z4,z7]),(0,[z0,z162,z8,z191,z4,z7]),(0,[z0,z1,z87,z3,z22,z7]),(0,[z0,z1,z2,z8,z3,z205])],[(0,[z0,z1,z8,z3,z4,z1256]),(0,[z0,z1,z2,z3,z54,z7]),(0,[z0,z1,z2,z20,z914,z7])],[(0,[z0,z45,z1,z2,z3,z7]),(0,[z371,z1,z259,z20,z4,z7]),(0,[z1257,z0,z8,z117,z4,z7]),(0,[z0,z1,z2,z852,z3,z7]),(0,[z0,z492,z8,z480,z3,z4])],[(0,[z0,z1,z1258,z3,z4,z7]),(0,[z0,z1,z8,z3,z4,z1259]),(0,[z0,z1,z2,z20,z75,z7])],[(0,[z216,z1,z2,z17,z4,z7]),(0,[z0,z1,z8,z127,z77,z4])],[(0,[z0,z1,z8,z3,z1260,z4]),(0,[z0,z1,z2,z259,z3,z19]),(0,[z0,z718,z8,z75,z3,z4])],[],[(0,[z0,z1,z8,z3,z1261,z7]),(0,[z0,z1,z1262,z3,z4,z7]),(0,[z0,z1,z8,z79,z279,z4]),(0,[z0,z1,z8,z1263,z4,z7]),(0,[z0,z1,z8,z3,z173,z439])],[(0,[z0,z1,z8,z3,z1264,z7]),(0,[z0,z1,z8,z1265,z4,z7])],[(0,[z0,z1,z8,z414,z4,z350]),(0,[z67,z0,z8,z3,z19,z399]),(0,[z0,z1266,z8,z163,z4,z7]),(0,[z0,z1,z1122,z77,z4,z7])],[(0,[z0,z1,z8,z1267,z4,z7]),(0,[z0,z1,z8,z3,z4,z1268]),(0,[z0,z1,z8,z3,z1269,z7]),(0,[z118,z1,z8,z279,z4,z7]),(0,[z0,z1,z8,z823,z4,z7])],[(0,[z104,z0,z1,z172,z4,z7])],[(0,[z0,z1,z727,z3,z22,z7])],[(0,[z0,z1,z251,z8,z3,z19]),(0,[z0,z1,z8,z3,z1270,z4]),(0,[z0,z1,z201,z3,z428,z7]),(0,[z0,z1,z59,z788,z4,z7]),(0,[z0,z1,z10,z22,z4,z7])],[(0,[z0,z1,z8,z20,z4,z7]),(0,[z0,z1,z778,z3,z214,z7]),(0,[z0,z1,z8,z1271,z4,z7]),(0,[z1272,z0,z1,z3,z4,z7]),(0,[z0,z1,z261,z8,z91,z4]),(0,[z0,z1,z2,z3,z19,z340])],[(0,[z0,z1,z8,z20,z75,z77]),(0,[z0,z1,z8,z3,z4,z725])],[(0,[z0,z1,z2,z3,z4,z228]),(0,[z0,z1,z8,z3,z39,z149]),(0,[z0,z342,z1,z2,z20,z7])],[(0,[z1,z8,z3,z79,z4,z38]),(0,[z1273,z0,z1,z8,z3,z19])],[(0,[z0,z1,z2,z105,z20,z7]),(0,[z0,z1,z8,z75,z76,z4]),(0,[z0,z1,z8,z1274,z4,z7]),(0,[z0,z1,z157,z3,z19,z4]),(0,[z0,z260,z1,z547,z4,z7]),(0,[z0,z1,z348,z3,z4,z210])],[(0,[z0,z1,z8,z3,z1275,z7]),(0,[z0,z8,z127,z3,z122,z4]),(0,[z0,z1,z8,z3,z1276,z4]),(0,[z1277,z1,z8,z3,z4,z7]),(0,[z0,z1,z2,z75,z3,z22]),(0,[z0,z1,z721,z8,z3,z19])],[(0,[z371,z0,z1,z2,z3,z19]),(0,[z0,z1,z488,z3,z19,z4])],[(0,[z67,z69,z8,z77,z4,z7]),(0,[z0,z1,z8,z3,z4,z1278]),(0,[z0,z1,z2,z3,z239,z7]),(0,[z0,z1,z318,z918,z3,z4]),(0,[z0,z1,z20,z767,z4,z7]),(0,[z0,z8,z3,z1279,z4,z7]),(0,[z0,z8,z75,z863,z3,z4])],[(0,[z0,z1,z8,z1280,z3,z4]),(0,[z0,z1,z8,z3,z1281,z4]),(0,[z297,z0,z311,z3,z4,z7]),(0,[z0,z1,z8,z4,z1282,z7])],[(0,[z1,z8,z27,z189,z4,z7]),(0,[z0,z1,z244,z60,z4,z7]),(0,[z0,z8,z3,z19,z1279,z4])]]]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkB : List (List (List (ℕ × List W))) :=
  [[[(0,[z118,z278,z8,z37,z3]),(0,[z0,z1,z59,z166,z4]),(0,[z0,z1,z20,z756,z7]),(0,[z0,z1,z75,z3,z88]),(0,[z0,z1,z125,z22,z144])],[(0,[z1,z2,z189,z4,z7]),(0,[z253,z277,z339,z3,z4]),(0,[z0,z1,z8,z63,z19]),(0,[z116,z0,z2,z117,z19]),(0,[z0,z1,z8,z125,z174]),(0,[z0,z1,z20,z19,z143])],[(0,[z0,z1,z2,z3,z470]),(0,[z1,z8,z75,z189,z4]),(0,[z0,z1,z1283,z4,z7]),(0,[z0,z594,z595,z20,z7]),(0,[z0,z1,z2,z3,z825])],[(0,[z0,z1,z64,z88,z7]),(0,[z0,z1,z244,z763,z4])],[(0,[z0,z1,z8,z619,z19]),(0,[z0,z1,z3,z19,z1039]),(0,[z0,z1,z8,z20,z334]),(0,[z118,z1,z36,z3,z19]),(0,[z0,z710,z3,z9,z7]),(0,[z282,z0,z1,z30,z7]),(0,[z0,z1,z2,z20,z472]),(0,[z0,z342,z2,z191,z7])],[(0,[z0,z1,z8,z76,z19]),(0,[z0,z1,z289,z20,z19]),(0,[z0,z1,z59,z4,z80]),(0,[z0,z1,z244,z91,z4])],[(0,[z118,z278,z8,z75,z3]),(0,[z0,z1,z73,z19,z4]),(0,[z0,z1,z180,z19,z22]),(0,[z0,z1,z177,z4,z656]),(0,[z0,z1,z335,z20,z19]),(0,[z0,z1,z125,z1284,z4])],[(0,[z0,z1,z8,z1041,z19]),(0,[z1,z3,z1285,z4,z7])]],
   [[(0,[z0,z1,z8,z144,z423]),(0,[z0,z1,z676,z125,z4])],[(0,[z0,z1,z60,z4,z677]),(0,[z0,z260,z1,z30,z7])],[(0,[z0,z1,z8,z20,z983]),(0,[z0,z8,z3,z79,z9])],[(0,[z1,z98,z20,z4,z7]),(0,[z0,z1,z139,z4,z1138]),(0,[z0,z1,z63,z19,z22]),(0,[z0,z1,z8,z20,z396])],[(0,[z0,z1,z1158,z20,z7]),(0,[z0,z1,z91,z266,z4]),(0,[z0,z1,z8,z125,z898]),(0,[z0,z1,z2,z20,z323]),(0,[z0,z1,z346,z230,z7])],[(0,[z0,z1,z2,z1125,z7]),(0,[z282,z0,z1,z91,z4]),(0,[z0,z1,z22,z346,z7]),(0,[z0,z1,z139,z4,z231])],[(0,[z0,z1,z386,z20,z19]),(0,[z500,z11,z8,z3,z7]),(0,[z0,z1,z2,z20,z474]),(0,[z0,z1,z8,z75,z346])],[(0,[z0,z1,z702,z3,z19]),(0,[z11,z140,z3,z22,z7]),(0,[z0,z1,z124,z3,z7]),(0,[z0,z1,z8,z1286,z19])]],
   [[(0,[z67,z45,z8,z77,z7]),(0,[z500,z11,z8,z3,z19]),(0,[z0,z140,z2,z20,z7]),(0,[z0,z1,z8,z1255,z19]),(0,[z0,z1,z318,z30,z235]),(0,[z0,z1,z8,z4,z1287])],[(0,[z0,z1,z779,z20,z7]),(0,[z0,z1,z8,z20,z934])],[(0,[z1,z8,z161,z85,z7]),(0,[z0,z1,z8,z946,z19]),(0,[z0,z1,z2,z511,z19]),(0,[z0,z1,z2,z3,z205]),(0,[z775,z1,z8,z914,z19]),(0,[z0,z358,z1,z20,z19])],[(0,[z0,z1105,z1,z2,z7]),(0,[z0,z1,z124,z163,z7]),(0,[z0,z1,z8,z3,z1288]),(0,[z0,z1,z24,z3,z583]),(0,[z0,z541,z1,z20,z74]),(0,[z0,z758,z1,z8,z19])],[(0,[z1111,z1,z8,z3,z19]),(0,[z0,z1,z201,z20,z7]),(0,[z0,z1,z2,z3,z396]),(0,[z0,z1,z2,z905,z19])],[(0,[z0,z355,z1,z8,z19]),(0,[z0,z1,z2,z20,z127]),(0,[z0,z218,z172,z4,z7]),(0,[z0,z1,z2,z20,z447]),(0,[z0,z758,z1,z24,z25])],[(0,[z0,z1,z8,z1289,z19]),(0,[z0,z541,z1,z20,z600])],[(0,[z0,z1,z8,z3,z1290]),(0,[z0,z200,z368,z4,z7]),(0,[z118,z8,z3,z9,z7]),(0,[z0,z1,z555,z30,z7]),(0,[z0,z1,z59,z30,z19])]],
   [[(0,[z67,z45,z8,z3,z7]),(0,[z67,z1043,z45,z8,z3]),(0,[z0,z1,z766,z3,z19]),(0,[z0,z1,z2,z172,z19]),(0,[z0,z1,z106,z3,z19]),(0,[z0,z1,z3,z70,z295])],[(0,[z0,z488,z368,z4,z7])],[(0,[z67,z45,z8,z3,z19]),(0,[z0,z1,z2,z123,z7]),(0,[z277,z8,z3,z4,z41]),(0,[z0,z1,z1017,z20,z7])],[(0,[z0,z1,z394,z3,z19]),(0,[z118,z278,z3,z22,z7]),(0,[z0,z1,z8,z180,z19]),(0,[z0,z1,z59,z202,z30]),(0,[z0,z1,z471,z20,z19])],[(0,[z0,z1,z1291,z3,z19]),(0,[z0,z1,z1292,z3,z4]),(0,[z0,z1,z8,z82,z19])],[(0,[z118,z278,z8,z279,z7]),(0,[z0,z1,z318,z20,z301]),(0,[z0,z1,z125,z4,z617])],[(0,[z0,z1,z8,z554,z19]),(0,[z0,z1,z36,z19,z77]),(0,[z0,z1,z2,z438,z7]),(0,[z0,z1,z494,z2,z7]),(0,[z0,z1,z20,z19,z94])],[(0,[z0,z355,z1008,z1,z7]),(0,[z0,z1,z2,z20,z319]),(0,[z0,z1,z77,z4,z295]),(0,[z0,z1,z915,z3,z25]),(0,[z0,z1,z8,z413,z19])]],
   [[(0,[z0,z1,z139,z4,z901]),(0,[z118,z1,z8,z63,z19]),(0,[z0,z1,z555,z91,z4]),(0,[z0,z1,z494,z2,z19])],[(0,[z0,z1,z971,z3,z19]),(0,[z0,z2,z20,z122,z7]),(0,[z0,z1,z237,z20,z19]),(0,[z0,z1,z8,z319,z346]),(0,[z0,z541,z1,z494,z4])],[(0,[z253,z1,z2,z20,z310]),(0,[z500,z0,z8,z20,z19])],[(0,[z0,z1,z194,z20,z19]),(0,[z0,z1,z702,z84,z7]),(0,[z0,z1,z2,z347,z19]),(0,[z0,z1,z3,z4,z295]),(0,[z0,z1,z596,z20,z210])],[(0,[z0,z1,z20,z19,z50]),(0,[z118,z1,z8,z574,z3]),(0,[z0,z1,z1195,z3,z19]),(0,[z0,z1,z24,z174,z92])],[],[(0,[z0,z1,z1149,z8,z19]),(0,[z0,z195,z595,z3,z19]),(0,[z1,z8,z1293,z4,z7])],[(0,[z0,z1,z3,z475,z19]),(0,[z0,z8,z20,z19,z42]),(0,[z0,z1,z2,z63,z19])]],
   [[(0,[z0,z1,z20,z844,z7]),(0,[z0,z1,z24,z3,z954]),(0,[z0,z1,z8,z831,z19]),(0,[z0,z1,z20,z7,z1294]),(0,[z0,z1,z2,z19,z292]),(0,[z0,z1,z8,z174,z235]),(0,[z0,z1,z125,z139,z144])],[(0,[z67,z45,z8,z3,z15]),(0,[z0,z1,z8,z661,z19]),(0,[z0,z218,z275,z4,z7]),(0,[z0,z1,z180,z88,z7]),(0,[z0,z1,z281,z20,z19]),(0,[z0,z1,z3,z71,z725])],[(0,[z0,z1,z8,z693,z470]),(0,[z0,z1,z702,z20,z7]),(0,[z0,z1,z59,z1084,z4]),(0,[z0,z153,z1,z2,z340]),(0,[z0,z1,z3,z1295,z4]),(0,[z0,z1,z177,z4,z295])],[(0,[z0,z1,z2,z76,z19]),(0,[z0,z1,z2,z1041,z7]),(0,[z0,z1,z1247,z30,z7]),(0,[z0,z1,z710,z20,z19]),(0,[z500,z0,z2,z3,z19]),(0,[z0,z1,z77,z88,z7]),(0,[z0,z1,z124,z318,z3])],[(0,[z0,z1,z1015,z3,z19]),(0,[z0,z367,z1,z59,z4]),(0,[z0,z367,z1,z2,z3]),(0,[z0,z1,z124,z20,z7]),(0,[z0,z1,z935,z3,z719]),(0,[z0,z1,z8,z77,z725]),(0,[z0,z1,z1296,z125,z4]),(0,[z1,z8,z1297,z3,z4])],[(0,[z0,z1,z418,z3,z19]),(0,[z0,z1,z1235,z3,z19])],[(0,[z0,z1,z8,z20,z357]),(0,[z0,z1,z8,z3,z1298])],[(0,[z0,z1,z8,z1185,z19]),(0,[z0,z1,z8,z1226,z19]),(0,[z0,z1,z3,z88,z7]),(0,[z0,z1,z2,z20,z205]),(0,[z0,z1,z8,z19,z1132]),(0,[z0,z1,z244,z174,z7]),(0,[z0,z1,z337,z174,z7]),(0,[z0,z1,z20,z539,z19]),(0,[z0,z1,z8,z725,z72])]],
   [[(0,[z0,z1,z778,z20,z7]),(0,[z1,z98,z207,z4,z7]),(0,[z0,z1,z8,z125,z714]),(0,[z0,z1,z3,z1299,z4])],[(0,[z11,z1,z8,z3,z427]),(0,[z0,z1,z2,z207,z19]),(0,[z0,z1,z2,z3,z896]),(0,[z0,z8,z3,z19,z9]),(0,[z0,z1,z2,z186,z223]),(0,[z0,z1,z24,z1284,z4])],[(0,[z68,z0,z1,z2,z19]),(0,[z0,z1300,z8,z3,z4]),(0,[z0,z1,z251,z76,z19]),(0,[z0,z1,z444,z3,z19]),(0,[z0,z1,z721,z337,z19])],[(0,[z0,z218,z75,z3,z4]),(0,[z118,z1,z3,z19,z135])],[(0,[z0,z1,z2,z987,z7]),(0,[z0,z1,z8,z3,z725])],[(0,[z67,z45,z8,z20,z7]),(0,[z0,z1301,z8,z3,z7]),(0,[z630,z0,z1,z91,z4]),(0,[z0,z1,z59,z75,z30]),(0,[z0,z1,z8,z20,z1244]),(0,[z0,z1,z2,z19,z72]),(0,[z0,z1,z174,z22,z7]),(0,[z0,z1,z106,z20,z19])],[(0,[z0,z1,z2,z20,z7]),(0,[z0,z1,z394,z20,z7]),(0,[z0,z1,z2,z946,z7]),(0,[z0,z1,z8,z673,z19]),(0,[z0,z1,z2,z20,z75]),(0,[z775,z1,z2,z914,z7]),(0,[z0,z260,z1,z852,z19])],[(0,[z1,z8,z20,z19,z38])]],
   [[(0,[z1,z189,z22,z4,z7]),(0,[z0,z8,z20,z9,z7])],[(0,[z0,z1,z2,z988,z7]),(0,[z0,z1,z24,z4,z1282]),(0,[z0,z1,z318,z20,z935]),(0,[z0,z1,z244,z4,z231])],[(0,[z0,z1,z8,z3,z1302]),(0,[z0,z1,z1303,z4,z7])],[(0,[z101,z8,z3,z4,z15]),(0,[z0,z367,z1,z59,z30]),(0,[z0,z1,z2,z654,z19]),(0,[z0,z1,z29,z603,z19]),(0,[z0,z1,z3,z19,z564]),(0,[z0,z1,z1296,z4,z231])],[(0,[z0,z1,z8,z20,z389]),(0,[z0,z1,z971,z20,z7]),(0,[z0,z1,z2,z49,z19]),(0,[z0,z1,z61,z20,z7]),(0,[z0,z1,z30,z266,z7])],[(0,[z67,z634,z45,z3,z7]),(0,[z11,z140,z8,z75,z3]),(0,[z0,z1,z1304,z3,z7]),(0,[z0,z1,z24,z484,z4]),(0,[z0,z1,z124,z125,z340])],[(0,[z67,z45,z2,z3,z7]),(0,[z0,z1,z2,z19,z527]),(0,[z0,z1,z61,z20,z19])],[(0,[z0,z1,z272,z30,z7]),(0,[z0,z1,z8,z91,z144]),(0,[z0,z1,z925,z2,z20])]],
   [[(0,[z0,z1,z8,z20,z1062]),(0,[z47,z1,z8,z3,z19]),(0,[z0,z1,z2,z20,z193])],[(0,[z0,z1,z91,z3,z25]),(0,[z599,z1,z667,z3,z19]),(0,[z0,z1,z2,z180,z19]),(0,[z0,z1,z354,z3,z19])],[(0,[z1,z189,z18,z4,z7]),(0,[z0,z1,z8,z955,z19]),(0,[z0,z1,z2,z82,z19])],[(0,[z0,z1,z8,z693,z19]),(0,[z67,z559,z45,z8,z3]),(0,[z0,z8,z20,z19,z122]),(0,[z0,z1,z2,z1208,z7]),(0,[z0,z1,z24,z25,z392])],[(0,[z0,z1,z493,z20,z19])],[(0,[z0,z1,z2,z3,z389]),(0,[z8,z3,z9,z38,z7]),(0,[z0,z1,z8,z458,z19]),(0,[z0,z1,z270,z346,z7]),(0,[z0,z1,z8,z1305,z4])],[],[(0,[z0,z1,z2,z20,z15]),(0,[z0,z1,z30,z403,z7]),(0,[z0,z1,z8,z125,z466]),(0,[z0,z1,z8,z174,z7])]],
   [[(0,[z599,z1,z105,z3,z19]),(0,[z1,z8,z3,z474,z85]),(0,[z0,z1,z272,z91,z4]),(0,[z0,z1,z59,z174,z7]),(0,[z0,z1,z124,z261,z7]),(0,[z0,z1,z3,z1306,z4]),(0,[z0,z1,z139,z20,z19])],[(0,[z0,z1,z8,z174,z19])],[(0,[z0,z2,z3,z19,z42]),(0,[z0,z1,z509,z20,z7]),(0,[z0,z1,z8,z128,z19]),(0,[z0,z1,z91,z4,z267]),(0,[z0,z1,z8,z346,z199])],[(0,[z0,z1,z24,z177,z70])],[(0,[z0,z1,z2,z3,z1256]),(0,[z0,z8,z1307,z4,z7]),(0,[z0,z1,z244,z125,z144])],[(0,[z0,z1,z2,z3,z535]),(0,[z118,z1,z8,z19,z77]),(0,[z0,z1,z20,z22,z65])],[(0,[z0,z1,z1308,z4,z7]),(0,[z0,z1,z2,z3,z1259])],[(0,[z101,z8,z3,z126,z7]),(0,[z0,z1,z8,z632,z19]),(0,[z1,z98,z3,z19,z4]),(0,[z0,z1,z8,z1106,z19])]],
   [[(0,[z0,z1,z296,z3,z470]),(0,[z0,z1,z2,z618,z7]),(0,[z0,z1,z3,z19,z88]),(0,[z0,z1,z8,z19,z219])],[(0,[z11,z140,z8,z127,z3]),(0,[z0,z1,z2,z1126,z7]),(0,[z0,z1,z8,z20,z725])],[(0,[z67,z69,z8,z20,z19]),(0,[z0,z1,z2,z55,z19])],[(0,[z0,z1,z2,z1185,z7]),(0,[z0,z195,z178,z20,z19]),(0,[z0,z1,z2,z3,z787]),(0,[z0,z358,z1,z20,z7]),(0,[z0,z1,z20,z19,z376]),(0,[z0,z1,z20,z270,z19]),(0,[z0,z1,z715,z4,z231])],[(0,[z0,z1,z8,z1055,z19]),(0,[z0,z1,z562,z3,z19]),(0,[z0,z1,z20,z19,z135]),(0,[z0,z1,z2,z19,z77]),(0,[z0,z1,z1309,z4,z7]),(0,[z0,z1,z4,z231,z99])],[(0,[z0,z121,z1,z2,z20]),(0,[z0,z8,z368,z19,z4]),(0,[z0,z3,z135,z9,z7]),(0,[z118,z1,z2,z20,z7]),(0,[z0,z260,z1,z91,z4])],[(0,[z0,z1,z2,z3,z1176]),(0,[z0,z1,z2,z1236,z7]),(0,[z0,z1,z24,z177,z4]),(0,[z0,z153,z1,z2,z416]),(0,[z0,z1,z3,z205,z88]),(0,[z0,z8,z1310,z4,z7])],[(0,[z0,z1,z8,z720,z552]),(0,[z67,z45,z386,z3,z7]),(0,[z0,z1,z237,z76,z19]),(0,[z0,z1,z735,z3,z19]),(0,[z0,z1,z193,z3,z88])]],
   [[(0,[z253,z277,z8,z49,z4]),(0,[z0,z1,z8,z20,z1270]),(0,[z0,z1,z2,z20,z37]),(0,[z0,z1,z59,z30,z7]),(0,[z0,z153,z1,z401,z4])],[(0,[z1,z8,z3,z95,z41]),(0,[z0,z8,z37,z3,z9])],[(0,[z0,z1,z91,z403,z4]),(0,[z0,z1,z2,z673,z7]),(0,[z0,z1,z2,z3,z725]),(0,[z0,z1,z2,z205,z77]),(0,[z0,z1,z20,z19,z99])],[(0,[z67,z69,z2,z3,z19]),(0,[z1,z8,z189,z4,z7]),(0,[z0,z1,z251,z19,z77]),(0,[z0,z1,z992,z3,z19]),(0,[z0,z1,z311,z174,z7]),(0,[z0,z8,z279,z9,z7]),(0,[z0,z2,z3,z9,z7])],[(0,[z371,z1,z259,z20,z19]),(0,[z0,z1,z3,z4,z1311]),(0,[z0,z1,z82,z19,z22]),(0,[z0,z1,z20,z767,z19])],[(0,[z0,z1,z1223,z20,z7]),(0,[z0,z1,z8,z20,z1087]),(0,[z0,z1,z2,z235,z328]),(0,[z0,z1,z3,z4,z1312])],[(0,[z0,z1,z4,z392,z295])],[(0,[z0,z1,z2,z434,z7]),(0,[z0,z1,z59,z1169,z4]),(0,[z0,z1,z596,z20,z607])]],
   [[(0,[z0,z1,z8,z20,z427]),(0,[z0,z1,z24,z60,z25])],[(0,[z1,z2,z3,z4,z41]),(0,[z0,z1,z59,z91,z4]),(0,[z0,z1,z8,z1313,z7]),(0,[z0,z1,z8,z346,z323])],[(0,[z0,z1,z318,z174,z7]),(0,[z0,z1,z3,z1306,z25])],[(0,[z0,z1,z573,z3,z19]),(0,[z0,z1,z20,z4,z295]),(0,[z0,z1,z24,z302,z25]),(0,[z0,z1,z82,z19,z376])],[(0,[z0,z208,z2,z20,z58]),(0,[z0,z1,z8,z125,z144])],[(0,[z67,z519,z8,z3,z19]),(0,[z1043,z0,z1,z2,z3]),(0,[z0,z1,z928,z8,z20]),(0,[z0,z1,z24,z3,z1005]),(0,[z0,z1,z8,z984,z19]),(0,[z0,z1,z1191,z3,z19]),(0,[z0,z1,z8,z725,z292])],[(0,[z0,z1,z2,z19,z279]),(0,[z0,z1,z2,z3,z1087]),(0,[z0,z1314,z3,z4,z7]),(0,[z0,z1,z8,z166,z20]),(0,[z0,z1,z715,z125,z144])],[(0,[z0,z1,z2,z693,z7]),(0,[z0,z8,z3,z9,z149]),(0,[z0,z1,z2,z20,z786]),(0,[z0,z1,z3,z19,z1315])]],
   [[(0,[z67,z1008,z45,z3,z7]),(0,[z0,z1,z965,z3,z19]),(0,[z0,z1,z76,z19,z22]),(0,[z253,z277,z8,z3,z95]),(0,[z0,z1,z61,z20,z319])],[(0,[z0,z1,z296,z3,z19]),(0,[z0,z1,z2,z3,z427]),(0,[z0,z1,z198,z3,z19]),(0,[z0,z1,z59,z30,z472]),(0,[z0,z1,z2,z580,z66])],[(0,[z0,z1,z8,z20,z341]),(0,[z0,z1,z909,z30,z7]),(0,[z0,z1,z1316,z30,z7]),(0,[z0,z1,z8,z144,z231])],[(0,[z67,z45,z343,z8,z7]),(0,[z0,z1,z2,z619,z7]),(0,[z0,z1,z577,z3,z19])],[(0,[z67,z45,z194,z3,z7]),(0,[z67,z45,z3,z22,z7]),(0,[z0,z1,z59,z91,z93]),(0,[z0,z1,z2,z64,z19])],[(0,[z67,z121,z386,z3,z4]),(0,[z1,z52,z189,z4,z7]),(0,[z0,z1,z1317,z3,z7]),(0,[z0,z1,z244,z125,z4]),(0,[z0,z1,z2,z174,z7])],[(0,[z67,z1074,z8,z3,z7]),(0,[z1,z8,z20,z85,z7]),(0,[z0,z1,z394,z1041,z7]),(0,[z118,z1,z3,z19,z22]),(0,[z118,z51,z8,z3,z7]),(0,[z0,z1,z1239,z3,z19])],[]],
   [[(0,[z11,z140,z8,z12,z7]),(0,[z0,z1,z59,z91,z30])],[(0,[z0,z1,z235,z299,z4]),(0,[z0,z1,z174,z150,z7]),(0,[z0,z1,z2,z75,z445]),(0,[z0,z1,z2,z1265,z7])],[(0,[z371,z0,z1,z174,z7]),(0,[z0,z1,z20,z322,z7]),(0,[z0,z1,z59,z100,z7]),(0,[z0,z1,z676,z4,z423])],[(0,[z0,z1,z909,z91,z4]),(0,[z0,z1,z36,z19,z279]),(0,[z0,z1,z20,z7,z589]),(0,[z0,z1,z2,z1106,z7]),(0,[z0,z1,z8,z966,z19]),(0,[z224,z1,z8,z225,z19])],[(0,[z67,z45,z121,z8,z3]),(0,[z0,z1,z2,z3,z1318]),(0,[z0,z1,z8,z867,z19]),(0,[z0,z1,z244,z20,z19])],[(0,[z0,z1,z8,z789,z19]),(0,[z0,z2,z20,z42,z7]),(0,[z0,z1,z178,z174,z7]),(0,[z0,z1,z8,z20,z114])],[(0,[z67,z69,z2,z20,z7]),(0,[z0,z1,z2,z1267,z7]),(0,[z0,z289,z3,z9,z7]),(0,[z0,z1,z3,z725,z376])],[(0,[z0,z1,z1146,z125,z4]),(0,[z0,z2,z368,z4,z7]),(0,[z0,z1,z1247,z91,z4]),(0,[z0,z1,z8,z382,z174]),(0,[z0,z1,z8,z1181,z19]),(0,[z0,z1,z401,z125,z4])]],
   [[(0,[z0,z277,z8,z20,z19]),(0,[z0,z1,z1086,z20,z7]),(0,[z0,z1,z198,z77,z323])],[(0,[z0,z1,z2,z421,z19]),(0,[z0,z1,z8,z822,z19]),(0,[z0,z1,z8,z3,z1319]),(0,[z0,z1,z60,z25,z7])],[(0,[z67,z252,z45,z8,z7]),(0,[z11,z140,z8,z3,z19]),(0,[z0,z1,z2,z3,z357]),(0,[z0,z1,z1316,z4,z7]),(0,[z0,z1,z2,z19,z392]),(0,[z0,z1,z294,z20,z19])],[(0,[z0,z1,z2,z3,z1281]),(0,[z0,z1,z318,z1163,z4]),(0,[z0,z1,z2,z7,z263])],[(0,[z0,z1,z702,z3,z389]),(0,[z118,z278,z8,z77,z7]),(0,[z0,z8,z165,z9,z7]),(0,[z0,z1,z621,z4,z80]),(0,[z0,z1,z4,z1320,z231])],[(0,[z0,z1,z24,z77,z25]),(0,[z0,z1,z8,z4,z1321]),(0,[z0,z1,z244,z321,z4])],[(0,[z130,z0,z1,z124,z7]),(0,[z0,z1,z721,z150,z19]),(0,[z1,z8,z1322,z4,z7])],[(0,[z33,z0,z1,z20,z19]),(0,[z0,z1,z8,z609,z19]),(0,[z0,z1,z61,z20,z75])]],
   [[(0,[z67,z1323,z8,z3,z7]),(0,[z0,z256,z490,z3,z19]),(0,[z0,z1,z2,z580,z223]),(0,[z0,z1,z1191,z20,z7])],[(0,[z0,z1,z8,z720,z19]),(0,[z67,z121,z343,z8,z4]),(0,[z0,z277,z2,z3,z19]),(0,[z118,z1,z8,z3,z149]),(0,[z0,z1,z261,z19,z152])],[(0,[z0,z1,z2,z19,z12]),(0,[z0,z218,z20,z4,z7]),(0,[z0,z1,z24,z1061,z4]),(0,[z0,z260,z1,z254,z19]),(0,[z0,z1,z1195,z20,z7]),(0,[z0,z1,z106,z82,z19])],[(0,[z0,z218,z3,z19,z4]),(0,[z0,z1,z1099,z3,z19]),(0,[z0,z367,z1,z8,z174]),(0,[z0,z1,z4,z1324,z295])],[(0,[z0,z1,z296,z20,z7]),(0,[z118,z278,z8,z3,z7]),(0,[z0,z1094,z1,z3,z19]),(0,[z0,z1,z157,z20,z19]),(0,[z0,z3,z1325,z4,z7]),(0,[z749,z0,z8,z20,z305])],[(0,[z0,z1,z8,z84,z19]),(0,[z11,z140,z8,z161,z7]),(0,[z0,z1,z8,z1326,z4]),(0,[z0,z1,z24,z3,z25]),(0,[z0,z1,z198,z346,z7])],[(0,[z0,z1,z2,z414,z19]),(0,[z118,z278,z8,z3,z19]),(0,[z0,z1,z2,z20,z79]),(0,[z0,z1,z8,z1080,z19]),(0,[z0,z1,z2,z48,z19]),(0,[z0,z367,z1,z2,z20]),(0,[z0,z1,z198,z20,z19])],[(0,[z0,z1,z60,z4,z241]),(0,[z0,z1,z2,z19,z412]),(0,[z0,z1,z2,z859,z7])]],
   [[(0,[z0,z1,z8,z20,z26]),(0,[z309,z1,z8,z3,z95]),(0,[z0,z1,z3,z22,z725])],[(0,[z1043,z0,z355,z1,z8]),(0,[z0,z1,z1239,z20,z7]),(0,[z0,z1,z124,z7,z340]),(0,[z0,z1,z125,z144,z99])],[(0,[z655,z1,z8,z3,z19]),(0,[z0,z1,z2,z308,z7]),(0,[z0,z1,z2,z125,z144]),(0,[z0,z358,z1,z174,z7]),(0,[z0,z1,z8,z174,z75])],[(0,[z0,z1,z2,z445,z19]),(0,[z473,z1,z8,z20,z628]),(0,[z0,z1,z8,z346,z7])],[(0,[z0,z1,z2,z308,z19])],[(0,[z0,z1,z2,z823,z7]),(0,[z749,z0,z2,z3,z305]),(0,[z0,z1,z175,z20,z7]),(0,[z0,z1,z8,z1327,z144])],[(0,[z0,z1,z4,z1328,z7]),(0,[z0,z1,z715,z20,z19])],[(0,[z67,z33,z45,z3,z7]),(0,[z0,z1,z8,z1204,z19]),(0,[z0,z1,z201,z128,z7]),(0,[z0,z1,z20,z19,z22]),(0,[z0,z1,z2,z276,z19]),(0,[z0,z1,z175,z20,z19])]],
   [[(0,[z0,z1,z444,z20,z7]),(0,[z0,z1,z1329,z3,z7]),(0,[z0,z1,z8,z872,z19])],[(0,[z0,z1,z322,z3,z19]),(0,[z0,z1,z8,z3,z1330]),(0,[z1,z3,z4,z50,z41]),(0,[z0,z1,z124,z75,z3])],[(0,[z0,z1,z254,z4,z546])],[(0,[z67,z1331,z8,z3,z7]),(0,[z0,z8,z3,z427,z399]),(0,[z8,z3,z4,z42,z41]),(0,[z0,z1,z8,z20,z65]),(0,[z0,z1,z1332,z4,z7])],[(0,[z0,z1008,z1,z3,z19]),(0,[z0,z1,z2,z3,z937]),(0,[z0,z1,z2,z303,z7]),(0,[z0,z1,z106,z19,z77]),(0,[z0,z1,z8,z4,z231]),(0,[z0,z1,z915,z484,z4])],[(0,[z8,z3,z122,z85,z7]),(0,[z0,z1,z2,z184,z19]),(0,[z1,z8,z4,z412,z41])],[(0,[z0,z1,z452,z3,z19]),(0,[z0,z1,z3,z4,z1333]),(0,[z0,z1,z815,z4,z80])],[(0,[z0,z8,z574,z3,z399]),(0,[z0,z1,z8,z170,z19]),(0,[z1,z1334,z3,z4,z7]),(0,[z0,z1,z174,z7,z92]),(0,[z0,z1,z177,z164,z4])]],
   [[(0,[z130,z1,z2,z27,z19]),(0,[z11,z1,z8,z3,z314]),(0,[z0,z1,z3,z25,z295]),(0,[z0,z153,z1,z8,z144]),(0,[z0,z1,z614,z20,z19])],[(0,[z0,z1,z339,z20,z19]),(0,[z0,z1,z91,z73,z4]),(0,[z0,z1,z8,z91,z174])],[(0,[z0,z1,z2,z14,z19]),(0,[z67,z45,z8,z75,z3]),(0,[z0,z1,z8,z20,z360]),(0,[z0,z1,z106,z3,z725])],[(0,[z0,z1,z8,z20,z757]),(0,[z0,z1,z124,z117,z7]),(0,[z0,z256,z490,z20,z7]),(0,[z0,z1,z3,z19,z453]),(0,[z0,z1,z81,z3,z19])],[(0,[z1043,z0,z1008,z1,z3]),(0,[z0,z1,z251,z184,z19]),(0,[z0,z277,z2,z20,z7]),(0,[z0,z1,z8,z19,z1125]),(0,[z0,z1,z504,z3,z19]),(0,[z0,z1,z830,z3,z19]),(0,[z0,z1,z942,z30,z7])],[(0,[z0,z1,z2,z3,z441]),(0,[z297,z0,z311,z20,z19]),(0,[z1,z2,z3,z19,z38]),(0,[z0,z1,z152,z678,z7]),(0,[z0,z342,z8,z191,z19])],[(0,[z0,z1,z8,z82,z725]),(0,[z0,z1,z676,z763,z4])],[(0,[z0,z1,z778,z720,z7]),(0,[z0,z1094,z1,z20,z7]),(0,[z0,z1,z354,z20,z7])]],
   [[],[(0,[z118,z278,z8,z20,z7]),(0,[z0,z1,z30,z7,z267]),(0,[z0,z1,z8,z19,z1335])],[(0,[z0,z1,z2,z161,z19]),(0,[z0,z1,z36,z3,z19]),(0,[z118,z1,z8,z19,z279]),(0,[z0,z1,z8,z119,z19]),(0,[z0,z8,z421,z9,z7]),(0,[z0,z1,z150,z19,z678]),(0,[z0,z1,z24,z20,z25]),(0,[z0,z1,z20,z19,z71])],[(0,[z0,z1,z2,z609,z7]),(0,[z0,z1,z93,z73,z7]),(0,[z0,z1,z4,z1336,z7])],[(0,[z0,z1,z2,z3,z757]),(0,[z0,z1,z1337,z4,z7]),(0,[z0,z1,z8,z1338,z7]),(0,[z0,z1,z20,z7,z564]),(0,[z0,z1,z2,z77,z323])],[(0,[z0,z1,z2,z720,z7]),(0,[z0,z1,z8,z20,z552]),(0,[z216,z1,z2,z17,z19]),(0,[z0,z1,z2,z20,z149]),(0,[z0,z1,z942,z91,z4]),(0,[z0,z1,z3,z1339,z19])],[(0,[z0,z1,z2,z165,z19])],[(0,[z118,z1,z8,z3,z552]),(0,[z0,z1,z1340,z3,z4]),(0,[z0,z1,z24,z905,z4]),(0,[z0,z1,z8,z4,z1341])]],
   [[(0,[z0,z1,z778,z3,z552]),(0,[z0,z1,z747,z3,z19]),(0,[z0,z1,z20,z475,z7]),(0,[z0,z1,z8,z19,z464])],[(0,[z67,z45,z316,z8,z3]),(0,[z224,z1,z8,z27,z19]),(0,[z0,z140,z8,z20,z19]),(0,[z0,z2,z3,z19,z122]),(0,[z0,z1,z8,z1342,z7])],[(0,[z118,z278,z2,z3,z7]),(0,[z0,z1,z91,z1284,z4])],[(0,[z0,z1,z213,z20,z19]),(0,[z0,z1,z8,z575,z19]),(0,[z0,z1,z804,z3,z19]),(0,[z0,z1,z8,z905,z19]),(0,[z0,z1,z106,z19,z292])],[(0,[z0,z1,z20,z19,z230])],[(0,[z0,z260,z1,z925,z4])],[(0,[z0,z1,z2,z3,z552]),(0,[z0,z1,z2,z20,z350]),(0,[z0,z1,z906,z3,z19]),(0,[z0,z1,z1158,z3,z19]),(0,[z0,z153,z1,z2,z103]),(0,[z0,z1,z8,z1327,z4])],[(0,[z0,z1008,z1,z20,z7]),(0,[z0,z1,z652,z20,z7]),(0,[z0,z1,z8,z1343,z4])]],
   [[],[(0,[z0,z8,z77,z9,z7]),(0,[z0,z1,z2,z128,z7]),(0,[z0,z367,z1,z8,z20]),(0,[z0,z1,z2,z346,z7]),(0,[z0,z1,z81,z125,z4])],[(0,[z0,z1,z587,z3,z19]),(0,[z0,z140,z2,z3,z19]),(0,[z0,z1,z2,z20,z199]),(0,[z0,z1,z3,z19,z796]),(0,[z0,z1,z20,z88,z7]),(0,[z0,z1,z2,z20,z1183])],[(0,[z11,z140,z8,z77,z7]),(0,[z1,z8,z63,z19,z38]),(0,[z0,z1,z2,z3,z606]),(0,[z0,z1,z2,z60,z19]),(0,[z0,z1,z24,z177,z25])],[(0,[z11,z140,z141,z3,z7]),(0,[z0,z8,z63,z9,z7]),(0,[z0,z1,z2,z7,z464])],[(0,[z0,z1,z24,z1344,z4]),(0,[z0,z1,z842,z3,z19])],[(0,[z0,z1,z8,z20,z470]),(0,[z0,z1,z20,z18,z19]),(0,[z0,z1,z20,z333,z7]),(0,[z0,z1,z488,z20,z19]),(0,[z0,z1,z201,z3,z19]),(0,[z0,z1,z110,z3,z19]),(0,[z0,z1,z1345,z3,z4])],[(0,[z0,z1,z8,z1031,z19]),(0,[z1,z8,z77,z4,z41]),(0,[z118,z278,z36,z3,z7]),(0,[z0,z1,z3,z25,z656])]],
   [[(0,[z45,z101,z8,z3,z7]),(0,[z0,z1,z308,z88,z7]),(0,[z0,z758,z1,z24,z4]),(0,[z0,z1,z81,z20,z19]),(0,[z0,z1,z1346,z8,z4])],[(0,[z0,z1,z1347,z4,z7]),(0,[z0,z1,z59,z925,z4]),(0,[z0,z153,z1,z244,z4])],[(0,[z0,z1,z2,z4,z231]),(0,[z0,z8,z20,z19,z1279])],[(0,[z11,z140,z8,z3,z7]),(0,[z1,z8,z3,z4,z41]),(0,[z0,z1,z8,z981,z19]),(0,[z0,z1,z2,z154,z235])],[(0,[z1,z3,z22,z4,z41]),(0,[z0,z1,z610,z3,z19]),(0,[z0,z1,z10,z88,z7])],[(0,[z104,z1,z105,z20,z19]),(0,[z0,z1,z743,z30,z7]),(0,[z0,z1,z3,z1348,z7])],[(0,[z0,z1,z8,z4,z1349])],[(0,[z1,z8,z49,z4,z41]),(0,[z0,z1,z36,z20,z19]),(0,[z514,z1,z8,z20,z515]),(0,[z0,z1,z401,z20,z7])]],
   [[(0,[z0,z1,z8,z408,z19])],[(0,[z0,z883,z1,z8,z19]),(0,[z0,z1,z8,z962,z19]),(0,[z0,z1,z401,z20,z19])],[],[(0,[z11,z140,z3,z107,z7]),(0,[z0,z685,z1,z3,z19]),(0,[z0,z1,z1350,z4,z7]),(0,[z0,z1,z75,z73,z4]),(0,[z0,z1,z2,z177,z19])],[(0,[z293,z1,z2,z20,z298]),(0,[z0,z1,z8,z20,z391]),(0,[z0,z1,z1179,z3,z19]),(0,[z0,z1,z2,z158,z19]),(0,[z0,z1,z254,z898,z7]),(0,[z0,z1,z180,z22,z65]),(0,[z0,z1,z124,z77,z7]),(0,[z0,z1,z124,z235,z7])],[(0,[z0,z1,z24,z738,z4]),(0,[z0,z1,z73,z4,z7]),(0,[z0,z1,z32,z20,z19]),(0,[z0,z1,z20,z19,z755])],[(0,[z67,z45,z8,z414,z7]),(0,[z0,z1,z743,z91,z4]),(0,[z0,z1,z348,z20,z301]),(0,[z0,z1,z2,z19,z302]),(0,[z0,z1,z2,z308,z205]),(0,[z0,z1,z8,z20,z1351])],[(0,[z1,z98,z77,z4,z7]),(0,[z0,z1,z2,z382,z328]),(0,[z0,z1,z60,z4,z295]),(0,[z0,z153,z1,z81,z4])]],
   [[(0,[z0,z1,z141,z20,z19]),(0,[z0,z1,z1284,z4,z7]),(0,[z0,z358,z1,z125,z4]),(0,[z0,z1,z175,z75,z445])],[(0,[z0,z1,z906,z20,z7]),(0,[z0,z1,z577,z20,z7]),(0,[z0,z1,z30,z73,z7]),(0,[z0,z541,z1,z177,z4])],[],[(0,[z1,z98,z3,z4,z7]),(0,[z118,z278,z3,z135,z7]),(0,[z0,z1,z1352,z4,z7])],[(0,[z121,z101,z8,z3,z4]),(0,[z0,z1,z124,z91,z3]),(0,[z0,z1,z261,z603,z19]),(0,[z0,z1,z2,z445,z7]),(0,[z0,z1,z2,z19,z10])],[(0,[z0,z1,z8,z987,z19]),(0,[z0,z1,z2,z308,z75])],[(0,[z0,z1,z124,z3,z19]),(0,[z0,z1,z994,z3,z19])],[(0,[z0,z1,z8,z20,z19]),(0,[z0,z1,z2,z575,z7]),(0,[z0,z1,z2,z166,z20])]],
   [[(0,[z216,z0,z1,z124,z7]),(0,[z0,z1,z63,z19,z135]),(0,[z0,z1,z175,z20,z75])],[(0,[z0,z1,z795,z3,z19]),(0,[z118,z1,z8,z3,z19]),(0,[z365,z1,z8,z3,z95]),(0,[z0,z8,z368,z4,z7]),(0,[z0,z8,z75,z368,z4]),(0,[z0,z1,z177,z30,z7]),(0,[z0,z1,z110,z20,z7])],[(0,[z0,z1,z778,z3,z19]),(0,[z0,z1,z2,z20,z228]),(0,[z0,z1,z8,z988,z19]),(0,[z0,z807,z1,z2,z19]),(0,[z0,z1,z2,z205,z10])],[(0,[z67,z45,z8,z3,z350]),(0,[z67,z68,z45,z8,z7]),(0,[z0,z316,z1,z2,z20]),(0,[z0,z1,z895,z3,z19]),(0,[z118,z278,z8,z63,z7]),(0,[z692,z1,z497,z3,z19]),(0,[z0,z1,z22,z4,z231])],[(0,[z118,z278,z8,z3,z79]),(0,[z0,z1,z24,z290,z4]),(0,[z0,z1,z8,z19,z346]),(0,[z0,z1,z244,z125,z353])],[(0,[z0,z1,z8,z4,z1353])],[(0,[z11,z140,z8,z3,z474]),(0,[z0,z409,z8,z410,z19])],[(0,[z0,z883,z1,z2,z7]),(0,[z0,z1,z254,z4,z638]),(0,[z0,z8,z3,z9,z447]),(0,[z0,z541,z1,z905,z4]),(0,[z473,z1,z2,z3,z628]),(0,[z0,z1,z2,z308,z193]),(0,[z0,z1,z244,z4,z423]),(0,[z0,z1,z8,z154,z186])]],
   [[(0,[z0,z1,z2,z3,z19]),(0,[z11,z140,z8,z20,z7])],[(0,[z0,z1,z544,z3,z19]),(0,[z0,z1,z2,z3,z681]),(0,[z0,z1,z759,z20,z7])],[(0,[z67,z45,z8,z14,z7]),(0,[z0,z1,z343,z2,z19]),(0,[z0,z1,z2,z20,z5]),(0,[z0,z1,z177,z91,z4]),(0,[z0,z541,z1,z20,z92]),(0,[z0,z1,z2,z966,z7])],[(0,[z0,z1,z8,z364,z19]),(0,[z0,z1,z8,z90,z19]),(0,[z1,z339,z3,z4,z41]),(0,[z0,z1,z2,z730,z19]),(0,[z0,z1,z2,z867,z7])],[(0,[z0,z1,z8,z1208,z19]),(0,[z1,z36,z3,z19,z38]),(0,[z0,z1,z2,z21,z19]),(0,[z0,z1,z20,z319,z22]),(0,[z0,z1,z1354,z3,z4])],[(0,[z0,z36,z3,z9,z7]),(0,[z0,z1,z2,z19,z533]),(0,[z0,z2,z3,z19,z1279])],[(0,[z0,z685,z1,z20,z7]),(0,[z0,z1,z1355,z4,z7]),(0,[z0,z1,z689,z3,z19]),(0,[z0,z1,z799,z3,z19])],[(0,[z0,z1,z251,z3,z19]),(0,[z1,z8,z189,z19,z4])]],
   [[(0,[z67,z343,z386,z4,z7]),(0,[z0,z1,z928,z2,z3]),(0,[z118,z8,z3,z19,z399])],[(0,[z104,z0,z1,z174,z7]),(0,[z11,z140,z2,z3,z7]),(0,[z0,z1105,z685,z1,z7]),(0,[z0,z1,z200,z20,z19]),(0,[z0,z1,z1099,z20,z7]),(0,[z0,z8,z75,z3,z9])],[(0,[z0,z1,z2,z275,z19]),(0,[z0,z1,z315,z4,z295])],[(0,[z0,z1,z8,z19,z956]),(0,[z0,z1,z8,z20,z949]),(0,[z0,z1,z348,z124,z3])],[(0,[z0,z162,z8,z191,z19]),(0,[z0,z1,z30,z621,z7]),(0,[z0,z1,z24,z315,z25])],[(0,[z0,z1,z2,z620,z19]),(0,[z0,z1,z2,z985,z7]),(0,[z0,z1,z925,z2,z3]),(0,[z0,z1,z3,z4,z1356]),(0,[z0,z1,z198,z19,z77])],[(0,[z1,z2,z20,z38,z7]),(0,[z0,z758,z1,z2,z7]),(0,[z0,z1,z2,z1075,z19]),(0,[z0,z1,z125,z143,z144])],[(0,[z0,z1,z20,z19,z107]),(0,[z0,z1,z378,z125,z4]),(0,[z0,z1,z59,z124,z7]),(0,[z0,z594,z595,z3,z19]),(0,[z0,z1,z8,z229,z346]),(0,[z0,z1,z8,z445,z725])]],
   [[(0,[z0,z355,z1,z2,z7]),(0,[z0,z1,z20,z610,z7]),(0,[z0,z1,z472,z73,z4]),(0,[z0,z758,z1,z2,z19]),(0,[z0,z758,z1,z124,z7])],[(0,[z67,z355,z45,z8,z7]),(0,[z1357,z1,z8,z3,z7]),(0,[z630,z0,z1,z30,z7]),(0,[z0,z1,z815,z30,z7]),(0,[z0,z1,z1344,z4,z295]),(0,[z0,z1,z8,z618,z19])],[(0,[z1043,z0,z1,z8,z20]),(0,[z118,z1,z8,z3,z474]),(0,[z0,z358,z1,z125,z144])],[(0,[z0,z1,z2,z20,z202]),(0,[z0,z367,z1,z124,z3])],[(0,[z0,z1,z795,z20,z7]),(0,[z118,z140,z8,z3,z7]),(0,[z0,z1,z2,z84,z7]),(0,[z1,z98,z347,z4,z7]),(0,[z0,z1,z2,z3,z949])],[(0,[z0,z1,z8,z20,z291]),(0,[z0,z1,z3,z19,z844]),(0,[z0,z1,z2,z91,z20]),(0,[z0,z1,z2,z7,z1358])],[(0,[z0,z368,z22,z4,z7]),(0,[z118,z1,z8,z20,z19]),(0,[z0,z1,z1144,z3,z19]),(0,[z692,z1,z497,z20,z7]),(0,[z0,z260,z1,z547,z19]),(0,[z0,z1,z125,z561,z4])],[(0,[z0,z1,z8,z1236,z19]),(0,[z0,z1,z2,z3,z323])]],
   [[(0,[z0,z1,z52,z20,z19]),(0,[z0,z1,z494,z24,z4]),(0,[z0,z1,z915,z177,z4])],[(0,[z0,z1,z2,z791,z7]),(0,[z0,z1,z36,z63,z19]),(0,[z0,z1,z1359,z4,z7]),(0,[z0,z1,z24,z124,z3])],[(0,[z0,z1,z8,z84,z389]),(0,[z1,z8,z3,z19,z85]),(0,[z0,z1,z577,z434,z7]),(0,[z0,z1,z24,z3,z898]),(0,[z0,z1,z815,z91,z4]),(0,[z0,z1,z8,z125,z374]),(0,[z0,z1,z700,z20,z7])],[(0,[z0,z1,z209,z20,z7]),(0,[z0,z1,z3,z25,z164]),(0,[z0,z156,z1,z20,z19])],[(0,[z67,z45,z213,z3,z7]),(0,[z0,z260,z1,z166,z4]),(0,[z0,z1,z2,z315,z19]),(0,[z0,z1,z175,z3,z725])],[(0,[z0,z1,z2,z20,z19]),(0,[z0,z1,z2,z20,z229]),(0,[z0,z358,z1,z3,z19]),(0,[z0,z1,z3,z88,z65])],[(0,[z0,z1,z2,z3,z291]),(0,[z0,z1,z2,z1204,z7]),(0,[z0,z1,z8,z123,z19]),(0,[z0,z1,z881,z3,z19]),(0,[z0,z1,z779,z3,z19]),(0,[z0,z1,z3,z88,z181]),(0,[z0,z1,z675,z20,z19]),(0,[z0,z1,z843,z3,z19])],[(0,[z0,z1,z8,z1227,z19]),(0,[z118,z1,z2,z3,z19]),(0,[z0,z1,z91,z621,z4]),(0,[z0,z1,z2,z872,z7])]],
   [[(0,[z0,z1,z296,z693,z7]),(0,[z0,z1,z8,z20,z969]),(0,[z0,z8,z3,z9,z7]),(0,[z0,z1,z8,z434,z19]),(0,[z0,z541,z1,z3,z25]),(0,[z0,z1,z20,z719,z210]),(0,[z0,z1,z8,z144,z321])],[(0,[z0,z3,z22,z9,z7]),(0,[z0,z1,z799,z20,z7]),(0,[z0,z1,z8,z20,z319]),(0,[z0,z1,z20,z319,z230]),(0,[z0,z1,z139,z144,z7])],[(0,[z0,z1,z830,z20,z7]),(0,[z0,z409,z2,z410,z7]),(0,[z0,z1,z484,z4,z656]),(0,[z0,z1,z124,z177,z7]),(0,[z0,z1,z61,z346,z7]),(0,[z0,z1,z8,z353,z231]),(0,[z0,z1,z8,z763,z144])],[(0,[z0,z1,z8,z19,z1267]),(0,[z1,z8,z20,z4,z41]),(0,[z0,z218,z77,z4,z7]),(0,[z0,z1,z61,z20,z229]),(0,[z1,z8,z3,z1360,z4])],[(0,[z0,z1,z251,z20,z19]),(0,[z0,z1,z244,z30,z7]),(0,[z0,z1,z2,z20,z65])],[(0,[z0,z1105,z1,z8,z19]),(0,[z0,z1,z3,z19,z333]),(0,[z0,z1,z2,z20,z181])],[(0,[z0,z162,z2,z163,z19]),(0,[z0,z1,z1165,z3,z19]),(0,[z0,z1,z29,z124,z7])],[(0,[z0,z1,z2,z364,z7]),(0,[z1,z98,z75,z3,z4]),(0,[z0,z1,z1223,z3,z19]),(0,[z0,z218,z3,z4,z7]),(0,[z0,z1,z8,z1361,z7]),(0,[z0,z1,z2,z764,z19]),(0,[z0,z1,z8,z4,z1362])]]]

def SA : ℕ × List W → Bool := fun c => !inB2 32 1024 bkA c

def SB : ℕ × List W → Bool := fun c => !inB2 8 256 bkB c

def parents : List (ℕ × List W) := expandN 1 (level0 8 rows)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem gf : allGoalFree 1 (level0 8 rows) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pa0 : chunkB SA 2 ((parents.drop 0).take 9) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pa1 : chunkB SA 2 ((parents.drop 9).take 9) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pa2 : chunkB SA 2 ((parents.drop 18).take 10) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pa3 : chunkB SA 2 ((parents.drop 28).take 9) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pa4 : chunkB SA 2 ((parents.drop 37).take 7) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pa5 : chunkB SA 2 ((parents.drop 44).take 7) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pa6 : chunkB SA 2 ((parents.drop 51).take 7) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pa7 : chunkB SA 2 ((parents.drop 58).take 6) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pa8 : chunkB SA 2 ((parents.drop 64).take 2) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem paend : ((parents.drop 66)).isEmpty = true := by
  decide +kernel

theorem windowsA : windowsG (chunkB SA 2) parents 0 [9, 9, 10, 9, 7, 7, 7, 6, 2] = true :=
  windowsG_cons pa0 (windowsG_cons pa1 (windowsG_cons pa2 (windowsG_cons pa3 (windowsG_cons pa4 (windowsG_cons pa5 (windowsG_cons pa6 (windowsG_cons pa7 (windowsG_cons pa8 (windowsG_nil paend)))))))))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb0 : chunkB SB 1 ((bkA.flatten.flatten.drop 0).take 633) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb1 : chunkB SB 1 ((bkA.flatten.flatten.drop 633).take 629) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb2 : chunkB SB 1 ((bkA.flatten.flatten.drop 1262).take 627) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb3 : chunkB SB 1 ((bkA.flatten.flatten.drop 1889).take 633) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb4 : chunkB SB 1 ((bkA.flatten.flatten.drop 2522).take 624) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pbend : ((bkA.flatten.flatten.drop 3146)).isEmpty = true := by
  decide +kernel

theorem windowsB : windowsG (chunkB SB 1) bkA.flatten.flatten 0 [633, 629, 627, 633, 624] = true :=
  windowsG_cons pb0 (windowsG_cons pb1 (windowsG_cons pb2 (windowsG_cons pb3 (windowsG_cons pb4 (windowsG_nil pbend)))))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc0 : chunkOK 4 ((bkB.flatten.drop 0).take 138).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc1 : chunkOK 4 ((bkB.flatten.drop 138).take 118).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pcend : ((bkB.flatten.drop 256)).isEmpty = true := by
  decide +kernel

theorem windowsC : windowsF 4 bkB.flatten 0 [138, 118] = true :=
  windowsF_cons pc0 (windowsF_cons pc1 (windowsF_nil pcend))

theorem reject : search 8 rows = false :=
  search_false_C2 (dp := 1) (J := 4) (d := 2) (g1 := 32) (nb1 := 1024) (g2 := 8) (nb2 := 256) (by norm_num) gf windowsC windowsB windowsA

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

end PEqualNP.Outside.L_meta_84415

theorem PEqualNP.Outside.L_meta_84415 :
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3903383688 * 2 ^ 32 + 3901261960) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3903383688 * 2 ^ 32 + 3901261960) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_84415.solve