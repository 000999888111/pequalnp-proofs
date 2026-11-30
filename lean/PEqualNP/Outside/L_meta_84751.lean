import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_84751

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
  Nat.testBit (3939035328 * 2 ^ 32 + 3904937984) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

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
  [(0x4278e1bf01bf0da8#64 ++ 0x4884f1c37e037e1b#64 ++ 0xe7f9e3ff03ff1ffa#64 ++ 0xebcff3c7fe07fe3f#64 : BitVec 256),
   (0x09036c5b6c5b7c19#64 ++ 0x001206d8b6d8b6f8#64 ++ 0xf90ffc7ffc7ffc2f#64 ++ 0xf7f21ff8fff8fff8#64 : BitVec 256),
   (0xb60c1685b685b684#64 ++ 0x016c182d0b6d0b6d#64 ++ 0xfe0e1f87ff87ffcd#64 ++ 0x7ffc1c3f0fff0fff#64 : BitVec 256),
   (0x7db01f681f681b03#64 ++ 0x24fb603ed03ed036#64 ++ 0xfff01ff81ff81ff1#64 ++ 0xbbffe03ff03ff03f#64 : BitVec 256),
   (0xbfdfa0001bf6c000#64 ++ 0xe37fbf400037ed80#64 ++ 0xbfffe0001fffe07e#64 ++ 0x3d7fffc0003fffc0#64 : BitVec 256),
   (0xdfefdbf6c0000000#64 ++ 0x1fbfdfb7ed800000#64 ++ 0xdfffffffe000007f#64 ++ 0xc1bfffffffc00000#64 : BitVec 256)]

def witness : Circuit :=
  ⟨[⟨.and, [0, 3]⟩, ⟨.and, [0, 4]⟩, ⟨.and, [7, 5]⟩, ⟨.or, [8, 2]⟩, ⟨.and, [6, 9]⟩, ⟨.or, [6, 9]⟩, ⟨.and, [1, 11]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [12, 13]⟩, ⟨.or, [10, 14]⟩], 15⟩

def mkw (a b c d : BitVec 64) : W := a ++ b ++ c ++ d

def z0 : W := mkw 0x09036c5b6c5b7c19 0x001206d8b6d8b6f8 0xf90ffc7ffc7ffc2f 0xf7f21ff8fff8fff8

def z1 : W := mkw 0x4030012801280900 0x0080600250025012 0xe7f003f803f81ff0 0xabcfe007f007f03f

def z2 : W := mkw 0x4278e1bf01bf0da8 0x4884f1c37e037e1b 0xe7f9e3ff03ff1ffa 0xebcff3c7fe07fe3f

def z3 : W := mkw 0x4b7bedff6dff7db9 0x4896f7dbfedbfefb 0xffffffffffffffff 0xffffffffffffffff

def z4 : W := mkw 0xb60c1685b685b684 0x016c182d0b6d0b6d 0xfe0e1f87ff87ffcd 0x7ffc1c3f0fff0fff

def z5 : W := mkw 0xbfdfa0001bf6c000 0xe37fbf400037ed80 0xbfffe0001fffe07e 0x3d7fffc0003fffc0

def z6 : W := mkw 0xdfefdbf6c0000000 0x1fbfdfb7ed800000 0xdfffffffe000007f 0xc1bfffffffc00000

def z7 : W := mkw 0x7678f7bf17bf1fa8 0x48ecf1ef7e2f7e3f 0xfff9ffff1fff1ffb 0xfbfff3fffe3ffe3f

def z8 : W := mkw 0x7db01f681f681b03 0x24fb603ed03ed036 0xfff01ff81ff81ff1 0xbbffe03ff03ff03f

def z9 : W := mkw 0x09d3a00009724000 0xe213a7400012e480 0x01f1e00000780032 0x0003e3c00000f000

def z10 : W := mkw 0xd67cf3bf81bf0da8 0x49acf9e77f037e1b 0xffffffffe3ff1fff 0xebffffffffc7fe3f

def z11 : W := mkw 0x0218208d01bf0da8 0x400430411a037e1b 0xe608038703ff1fc8 0x6bcc10070e07fe3f

def z12 : W := mkw 0x9fcf800000000000 0x033f9f0000000000 0x9fffe0000000007e 0x013fffc000000000

def z13 : W := mkw 0xfffffbf6dbf6c000 0xfffffff7edb7ed80 0xffffffffffffe07f 0xfdffffffffffffc0

def z14 : W := mkw 0x0208609f009f0c88 0x000410c13e013e19 0xe709e3ff03ff1fea 0xebce13c7fe07fe3f

def z15 : W := mkw 0xffefdbf6da40c000 0xbfffdfb7edb48180 0xdffffffffc00e07f 0xd5bffffffff801c0

def z16 : W := mkw 0x201004093fedbf87 0x20402008127fdb7f 0x200000001fffff80 0x3e400000003fffff

def z17 : W := mkw 0xb61c168dbfedbf87 0x216c382d1b7fdb7f 0xfe0e1f87ffffffcd 0x7ffc1c3f0fffffff

def z18 : W := mkw 0x09030c406c407011 0x0012061880d880e0 0x18061c00fc00e005 0x14300c3801f801c0

def z19 : W := mkw 0xffbf7fffffffff9f 0x25ff7effffffffff 0xffffffffffffffff 0xffffffffffffffff

def z20 : W := mkw 0x4278a1a401b601a0 0x4884f14348036c03 0xa7f9e38003ff03fa 0x294ff3c70007fe07

def z21 : W := mkw 0x4278c1b601a401a0 0x4884f1836c034803 0xc7f9e3ff038003fa 0xc98ff3c7fe070007

def z22 : W := mkw 0xffffbf681ffedb03 0xe7ffff7ed03ffdb6 0xfffffff81fffffff 0xbffffffff03fffff

def z23 : W := mkw 0xffffe1bf1bffcda8 0xebffffc37e37ff9b 0xffffe3ff1ffffffe 0xffffffc7fe3fffff

def z24 : W := mkw 0x824fc097e085a484 0x1b049f812fc10b49 0x000fe007e007e00e 0x44001fc00fc00fc0

def z25 : W := mkw 0x200004013685b684 0x00400008026d0b6d 0x200000001f87ff80 0x3e400000003f0fff

def z26 : W := mkw 0x49e3c97240000000 0x1e93c792e4800000 0x01f1e07800000032 0x8003e3c0f0000000

def z27 : W := mkw 0x0903685248524000 0x001206d0a490a480 0xf90ffc7ffc7fe02f 0xf5f21ff8fff8ffc0

def z28 : W := mkw 0x02488084008400a0 0x4804910108010801 0x0000000000000000 0x0000000000000000

def z29 : W := mkw 0x201024093f7b7f1b 0x20402048127ef6fe 0x200000001fffff80 0x3e400000003fffff

def z30 : W := mkw 0x0003601360136418 0x000006c026c026c8 0x000fe007e007e00e 0x44001fc00fc00fc0

def z31 : W := mkw 0x74b0132013200302 0x24e9602640264006 0x06f00380038003d0 0x080de00700070007

def z32 : W := mkw 0xbfdfb2849bf6c284 0xe37fbf650937ed85 0xbfffe3801fffe3fe 0x3d7fffc7003fffc7

def z33 : W := mkw 0x603005281f681b03 0x20c0600a503ed036 0xe7f003f81ff81ff0 0xbbcfe007f03ff03f

def z34 : W := mkw 0x201004081f681b03 0x20402008103ed036 0x200000001ff81f80 0x3a400000003ff03f

def z35 : W := mkw 0x5da01b6000000000 0x04bb4036c0000000 0xdff01ff800000071 0x81bfe03ff0000000

def z36 : W := mkw 0xdfefdff7e4013684 0x1fbfdfbfefc8026d 0xdfffffffe0001fff 0xc3bfffffffc0003f

def z37 : W := mkw 0x49e3ed7b6c5b7c19 0x1e93c7daf6d8b6f8 0xf9fffc7ffc7ffc3f 0xf7f3fff8fff8fff8

def z38 : W := mkw 0x201020001bf6c000 0xe04020400037ed80 0x200000001fffe000 0x3c400000003fffc0

def z39 : W := mkw 0x001024092dff7db9 0x40002048125bfefb 0x200000001fffff80 0x3e400000003fffff

def z40 : W := mkw 0xfffff7bfbfffffac 0xebffffef7f7fffff 0xffffffffffffffff 0xffffffffffffffff

def z41 : W := mkw 0x427881a401a401a0 0x4884f10348034803 0x06f00380038003d0 0x080de00700070007

def z42 : W := mkw 0x8b4fc8d6c0000000 0x1b169f91ad800000 0xd90ffc7fe000002f 0xc1b21ff8ffc00000

def z43 : W := mkw 0x0248e097009704a8 0x480491c12e012e09 0xe609e38703871fca 0x6bcc13c70e070e3f

def z44 : W := mkw 0x4278e1be013a0928 0x4884f1c37c027412 0xc7f9e3ff0078007a 0xc18ff3c7fe00f000

def z45 : W := mkw 0xbf0f5ed7f685b684 0x017e1ebdafed0b6d 0xff0fffffff87ffef 0xfffe1fffffff0fff

def z46 : W := mkw 0x9fcf9a40c0000000 0x173f9f3481800000 0x9ffffc00e000007f 0x013ffff801c00000

def z47 : W := mkw 0x29036c5b7edffe9d 0x005206d8b6fdbffd 0xf90ffc7fffffffaf 0xfff21ff8ffffffff

def z48 : W := mkw 0x824fe0136097e418 0xc3049fc026c12fc8 0x000fe007e007e00e 0x44001fc00fc00fc0

def z49 : W := mkw 0x7db01fedbf693f87 0x24fb603fdb7ed27f 0xfff01ffffff81ff1 0xfbffe03ffffff03f

def z50 : W := mkw 0xf6fc93a493a48000 0xffedf92749274900 0x06f0038003800050 0x080de00700070000

def z51 : W := mkw 0x0903685a485a4819 0x001206d0b490b490 0x0101e07800780022 0x800203c0f000f000

def z52 : W := mkw 0x09d3a00009724000 0xe213a7400012e480 0xb9ffe0001c7fe03e 0x3573ffc00038ffc0

def z53 : W := mkw 0x00004c5b64093c19 0x00000098b6c81278 0x40001c7fe0001c01 0xc2800038ffc00038

def z54 : W := mkw 0x0248e097009704a8 0x480491c12e012e09 0x0009e0070007000a 0x400013c00e000e00

def z55 : W := mkw 0xbfcfa0001ad6c000 0xe37f9f400035ad80 0x180fe0001c07e00e 0x14301fc000380fc0

def z56 : W := mkw 0xb65ca00013b68000 0x416cb94000276d00 0xbfffe0001fffe07e 0x3d7fffc0003fffc0

def z57 : W := mkw 0x0248800000000000 0x0004910000000000 0x87f9e0000000007a 0x010ff3c000000000

def z58 : W := mkw 0x9d871a40c0000000 0x173b0e3481800000 0x18061c00e0000005 0x00300c3801c00000

def z59 : W := mkw 0x0010200901bf0da8 0x4000204012037e1b 0x2000000003ff1f80 0x2a4000000007fe3f

def z60 : W := mkw 0x09032c480c5a5801 0x001206589018b4b0 0xf90ffc781c7ffc2f 0xb7f21ff8f038fff8

def z61 : W := mkw 0xffefdbf6d2848000 0x1fffdfb7eda50900 0xffffffffff87e07f 0xfdffffffffff0fc0

def z62 : W := mkw 0x9fcfa00008524000 0x033f9f400010a480 0xbfffe0001c7fe07e 0x357fffc00038ffc0

def z63 : W := mkw 0x824ce097a097a4ac 0x490499c12f412f49 0x000fe007e007e00e 0x44001fc00fc00fc0

def z64 : W := mkw 0xf62c57bfb68dbfac 0x09ec58af7f6d1b7f 0xfe0e1fffff87ffcd 0xfffc1c3fffff0fff

def z65 : W := mkw 0x7ff8e1bf1bff0da8 0x68fff1c37e37fe1b 0xfff9e3ff1fff1ffa 0xfbfff3c7fe3ffe3f

def z66 : W := mkw 0xf62c1fedb68dbf87 0x05ec583fdb6d1b7f 0xfe0e1fffff87ffcd 0xfffc1c3fffff0fff

def z67 : W := mkw 0x09036c5b6c5b7c19 0x001206d8b6d8b6f8 0x2101e0781c7ffc22 0xb64203c0f038fff8

def z68 : W := mkw 0xbfdfac481ffed801 0xe37fbf58903ffdb0 0xfffffc781ffffc7f 0xbffffff8f03ffff8

def z69 : W := mkw 0x54a0132000000000 0x04a9402640000000 0x06f0038000000050 0x000de00700000000

def z70 : W := mkw 0x4070e13b013b0d28 0x4880e1c27602761a 0xe1f9e07f007f1c3a 0xe3c3f3c0fe00fe38

def z71 : W := mkw 0x4070e13a013a0928 0x4880e1c274027412 0x01f1e07800780032 0x8003e3c0f000f000

def z72 : W := mkw 0xffbc1fedbfedbf87 0x25ff783fdb7fdb7f 0xfffe1ffffffffffd 0xfffffc3fffffffff

def z73 : W := mkw 0xbfdfe85a5bfec819 0xe37fbfd0b4b7fd90 0xbfffe0781fffe07e 0xbd7fffc0f03fffc0

def z74 : W := mkw 0xdfefffffec5b7c19 0x1fbfdfffffd8b6f8 0xfffffffffc7ffc7f 0xf7fffffffff8fff8

def z75 : W := mkw 0xb64cf697b697b6ac 0x496c99ed2f6d2f6d 0xfe0fff87ff87ffcf 0x7ffc1fff0fff0fff

def z76 : W := mkw 0x3d801e401e401203 0x247b003c803c8024 0x18001c001c000001 0x1030003800380000

def z77 : W := mkw 0xbd8700001a40c000 0xa37b0e0000348180 0x180600001c00e004 0x14300c00003801c0

def z78 : W := mkw 0x0043a00000124000 0xc200874000002480 0x0001e00000000002 0x000003c000000000

def z79 : W := mkw 0x7db37f7b7f7b7f1b 0x24fb66fef6fef6fe 0xffffffffffffffff 0xffffffffffffffff

def z80 : W := mkw 0x4030613b013b0d08 0x008060c27602761a 0xe7f9e3ff03ff1ffa 0xebcff3c7fe07fe3f

def z81 : W := mkw 0xb60c128492848284 0x016c182509250905 0x06000380038003c0 0x080c000700070007

def z82 : W := mkw 0xbf0f7edffedffe9d 0x017e1efdbffdbffd 0xff0fffffffffffef 0xfffe1fffffffffff

def z83 : W := mkw 0x7fb81fed1fed1f83 0x24ff703fda3fda3f 0xfff81fff1fff1ff9 0xfbfff03ffe3ffe3f

def z84 : W := mkw 0x09002c492c5b7c19 0x001200589258b6f8 0xf9001c781c7ffc21 0xb7f20038f038fff8

def z85 : W := mkw 0x09034c5364013400 0x00120698a6c80268 0xf90ffc7ffc07fc2f 0xf7f21ff8fff80ff8

def z86 : W := mkw 0x0000601b001b0c08 0x000000c036003618 0xe109e07f007f1c2a 0xe3c213c0fe00fe38

def z87 : W := mkw 0x824c800000848000 0xc304990000010900 0x0000000000000000 0x0000000000000000

def z88 : W := mkw 0x40205bf6c0000000 0x1c8040b7ed800000 0x40001fffe0000001 0xc080003fffc00000

def z89 : W := mkw 0xf6fce1bf13bf8da8 0xebedf9c37e277f1b 0xe7f9e3ff03ff1ffa 0xebcff3c7fe07fe3f

def z90 : W := mkw 0x3400160016001200 0x0068002c002c0024 0xfe001f801f801fc1 0x3bfc003f003f003f

def z91 : W := mkw 0x9fcfc096c0000000 0x1b3f9f812d800000 0x9fffe007e000007e 0x413fffc00fc00000

def z92 : W := mkw 0xbd871e40de401203 0x377b0e3c81bc8024 0x18061c00fc000005 0x10300c3801f80000

def z93 : W := mkw 0xb6dc800013a48000 0xe36db90000274900 0x06f0000003800050 0x080de00000070000

def z94 : W := mkw 0x7db03f693f7b7f1b 0x24fb607ed27ef6fe 0xfff01ff81ffffff1 0xbfffe03ff03fffff

def z95 : W := mkw 0x09030c416c417411 0x0012061882d882e8 0xf80e1c07fc07fc0d 0x77f01c380ff80ff8

def z96 : W := mkw 0x9d87000000000000 0x033b0e0000000000 0x1806000000000004 0x00300c0000000000

def z97 : W := mkw 0x4030012001200100 0x0080600240024002 0x06f00380038003d0 0x080de00700070007

def z98 : W := mkw 0x4278ffff05bf1fab 0x4c84f1fffe0b7e3f 0xe7f9ffff03ff1ffb 0xebcff3fffe07fe3f

def z99 : W := mkw 0xdfeffbffc01b0c08 0x1fbfdff7ff803618 0xffffffffe07f1c7f 0xe3ffffffffc0fe38

def z100 : W := mkw 0x00000c4064003011 0x0000001880c80060 0x00001c00e0000001 0x0000003801c00000

def z101 : W := mkw 0xdfffdbf6c1a401a0 0x5fbfffb7ed834803 0xdfffffffe38003ff 0xc9bfffffffc70007

def z102 : W := mkw 0xd6efd3b6c0000000 0x1faddfa76d800000 0x06ffe387e000005e 0x400dffc70fc00000

def z103 : W := mkw 0x74b01f6817281b03 0x24e9603ed02e5036 0x46f01ff803801fd1 0x8a8de03ff007003f

def z104 : W := mkw 0x0208008500850480 0x000410010a010a09 0xe608038703871fc8 0x6bcc10070e070e3f

def z105 : W := mkw 0x40201f6804081b03 0x0480403ed0081036 0x40001ff800001f81 0x8280003ff000003f

def z106 : W := mkw 0x824fa0000096c000 0xc3049f4000012d80 0x000fe0000007e00e 0x04001fc000000fc0

def z107 : W := mkw 0x09034c5b64093c19 0x00120698b6c81278 0xd90ffc7fe0001c2f 0xc3b21ff8ffc00038

def z108 : W := mkw 0x0000601300130408 0x000000c026002608 0x0009e0070007000a 0x400013c00e000e00

def z109 : W := mkw 0x4973e97a497a4939 0x4892e7d2f492f492 0x01f1e07800780032 0x8003e3c0f000f000

def z110 : W := mkw 0x0903200008524000 0x001206400010a480 0xb90fe0001c7fe02e 0x35721fc00038ffc0

def z111 : W := mkw 0x49e3e97a485a4819 0x1e93c7d2f490b490 0x01f1e07800780032 0x8003e3c0f000f000

def z112 : W := mkw 0x000024092c5b7c19 0x000000481258b6f8 0x200000001c7ffc00 0x364000000038fff8

def z113 : W := mkw 0xd6ec93a480000000 0x1fadd92749000000 0x06f0038000000050 0x000de00700000000

def z114 : W := mkw 0x0000000000000000 0x0000000000000000 0xe600038003801fc0 0x2bcc00070007003f

def z115 : W := mkw 0x0903485240000000 0x00120690a4800000 0xd90ffc7fe000002f 0xc1b21ff8ffc00000

def z116 : W := mkw 0xb61c368db7bfbfac 0x416c386d1b6f7f7f 0xfe0e1f87ffffffcd 0x7ffc1c3f0fffffff

def z117 : W := mkw 0x49b36d7b6d7b7d1b 0x249366daf6daf6fa 0xf9fffc7ffc7ffc3f 0xf7f3fff8fff8fff8

def z118 : W := mkw 0x4b78edff0dff1da9 0x4896f1dbfe1bfe3b 0xfff9ffff1fff1ffb 0xfbfff3fffe3ffe3f

def z119 : W := mkw 0x09000c480c481801 0x0012001890189030 0xf9001c781c781c21 0xb3f20038f038f038

def z120 : W := mkw 0x0258a00001b60000 0x4004b14000036c00 0xa7f9e00003ff007a 0x294ff3c00007fe00

def z121 : W := mkw 0xb60c000012848000 0x016c180000250900 0xbe0e00001f87e04c 0x3d7c1c00003f0fc0

def z122 : W := mkw 0x00001685a4013684 0x0000002d0b48026d 0x40001f87e0001f81 0x4280003f0fc0003f

def z123 : W := mkw 0xbd871e401e40d203 0xa77b0e3c803c81a4 0x18061c001c00e005 0x14300c38003801c0

def z124 : W := mkw 0xffefdff7f685b684 0x1fffdfbfefed0b6d 0xffffffffff87ffff 0xffffffffffff0fff

def z125 : W := mkw 0x74b0132813280b02 0x24e9602650265016 0xe7f003f803f81ff0 0xabcfe007f007f03f

def z126 : W := mkw 0xbfdfec5b7ffffc19 0xe37fbfd8b6fffff8 0xfffffc7ffffffc7f 0xfffffff8fffffff8

def z127 : W := mkw 0xffffa1281bfec900 0xe3ffff425037fd92 0xffffe3f81ffffffe 0xbfffffc7f03fffff

def z128 : W := mkw 0x2258a0001bf6c000 0xe044b1400037ed80 0xa7f9e0001fffe07a 0x3d4ff3c0003fffc0

def z129 : W := mkw 0x00036c5b641b7c19 0x000006d8b6c836f8 0x400ffc7fe007fc0f 0xc6801ff8ffc00ff8

def z130 : W := mkw 0x0000641b241b3c08 0x000000c836483678 0xf90ffc7ffc7ffc2f 0xf7f21ff8fff8fff8

def z131 : W := mkw 0xb4041600b600b204 0x0168082c016c0164 0x18061c00fc00e005 0x14300c3801f801c0

def z132 : W := mkw 0xbd9720001bf6c000 0xe37b2e400037ed80 0x380600001fffe004 0x3c700c00003fffc0

def z133 : W := mkw 0xbfdfb6001ff6d200 0xe37fbf6c003feda4 0xffffff801fffffff 0x3fffffff003fffff

def z134 : W := mkw 0x1400120000000000 0x0028002400000000 0xde001f8000000041 0x01bc003f00000000

def z135 : W := mkw 0xffefdff6d6001200 0x1fffdfbfedac0024 0xffffffffff801fff 0xfbffffffffff003f

def z136 : W := mkw 0x0900084000000000 0x0012001080000000 0xd9001c7800000021 0x81b20038f0000000

def z137 : W := mkw 0x0248e09f009f0ca8 0x480491c13e013e19 0xe109e07f007f1c2a 0xe3c213c0fe00fe38

def z138 : W := mkw 0x4b7be9ff41bf0da8 0x4896f7d3fe837e1b 0xffffffffe3ff1fff 0xebffffffffc7fe3f

def z139 : W := mkw 0x4030012801280900 0x0080600250025012 0x01f0007800780030 0x8003e000f000f000

def z140 : W := mkw 0x40205ffec4081b03 0x1c8040bffd881036 0x40001fffe0001f81 0xc280003fffc0003f

def z141 : W := mkw 0xfffc9f681fec9b03 0xe7fff93ed03fd936 0xfff01ff81ff81ff1 0xbbffe03ff03ff03f

def z142 : W := mkw 0x74b017281f681b03 0x24e9602e503ed036 0x26f003801ff81fd0 0x3a4de007003ff03f

def z143 : W := mkw 0x4278e5bf2dff7db9 0x4884f1cb7e5bfefb 0xe7f9e3ff1ffffffa 0xffcff3c7fe3fffff

def z144 : W := mkw 0x824fe096c096c000 0xdb049fc12d812d80 0x000fe007e007e00e 0x44001fc00fc00fc0

def z145 : W := mkw 0x9d875a52c0000000 0x173b0eb4a5800000 0xd90ffc7fe000002f 0xc1b21ff8ffc00000

def z146 : W := mkw 0x40205fffe4093c19 0x1c8040bfffc81278 0x40001fffe0001c01 0xc280003fffc00038

def z147 : W := mkw 0x49f0e97a097a092b 0x6c93e1d2f412f412 0x01f1e07800780032 0x8003e3c0f000f000

def z148 : W := mkw 0xf67c93a493a483a4 0x49ecf92749274907 0x06f00380038003d0 0x080de00700070007

def z149 : W := mkw 0x3480120012000202 0x2469002400240004 0x0000000000000000 0x0000000000000000

def z150 : W := mkw 0xdfeffbf6c8524000 0x1fbfdff7ed90a480 0xfffffffffc7fe07f 0xf5fffffffff8ffc0

def z151 : W := mkw 0x200000001a40c000 0xa040000000348180 0x000000001c00e000 0x14000000003801c0

def z152 : W := mkw 0x0000485a40080819 0x00000090b4801010 0x0000007800000000 0x80000000f0000000

def z153 : W := mkw 0xb6dc9685b7a5b684 0xe36db92d0b6f4b6d 0xfefe1f87ff87ffdd 0x7ffdfc3f0fff0fff

def z154 : W := mkw 0x0903685b685b6c19 0x001206d0b6d0b6d8 0x010fe07fe07fe02e 0xc4021fc0ffc0ffc0

def z155 : W := mkw 0xffffdfffffedbf87 0x3fffffbfffffdb7f 0xffffffffffffffff 0xffffffffffffffff

def z156 : W := mkw 0x4278e13a01be0928 0x4884f1c274037c12 0xa7f9e07803ff007a 0xa94ff3c0f007fe00

def z157 : W := mkw 0x3d9004081f681b03 0x207b2008103ed036 0xbff000001ff81ff0 0x3b7fe000003ff03f

def z158 : W := mkw 0xbfdfba40dbf6c000 0xf77fbf7481b7ed80 0xbffffc00ffffe07f 0x3d7ffff801ffffc0

def z159 : W := mkw 0x820c0085a085a484 0x010418010b410b49 0x000e0007e007e00c 0x44001c000fc00fc0

def z160 : W := mkw 0xbfdfa085bbf7e484 0xe37fbf410b77efc9 0xbfffe007ffffe07e 0x7d7fffc00fffffc0

def z161 : W := mkw 0xffbc1fec9fec9b87 0x25ff783fd93fd937 0xfff01ff81ff81ff1 0xbbffe03ff03ff03f

def z162 : W := mkw 0x2000000012848000 0x0040000000250900 0x200000001f87e000 0x3c400000003f0fc0

def z163 : W := mkw 0x0000401200000000 0x0000008024000000 0xc109e07f0000002a 0xc18213c0fe000000

def z164 : W := mkw 0xb404120092008204 0x0168082401240104 0x0000000000000000 0x0000000000000000

def z165 : W := mkw 0x49b3697a497a491b 0x249366d2f492f492 0x01f1e07800780032 0x8003e3c0f000f000

def z166 : W := mkw 0x3fd8a0001bf60000 0x607fb1400037ec00 0xbff9e0001fff007a 0x397ff3c0003ffe00

def z167 : W := mkw 0x3d801e401e401203 0x247b003c803c8024 0xfe001f801f801fc1 0x3bfc003f003f003f

def z168 : W := mkw 0x7da01f681e481b03 0x24fb403ed03c9036 0x58001ff81c001f81 0x92b0003ff038003f

def z169 : W := mkw 0x403041bf01290da8 0x088060837e02521b 0xe7f003ff03f81ff0 0xebcfe007fe07f03f

def z170 : W := mkw 0x820c0485a485b484 0x010418090b490b69 0xf80e1c07fc07fc0d 0x77f01c380ff80ff8

def z171 : W := mkw 0x7db01b6013200302 0x24fb6036c0264006 0xdff01ff8038003f1 0x89bfe03ff0070007

def z172 : W := mkw 0xdfefdbf6c0000000 0x1fbfdfb7ed800000 0x07f1e3f800000072 0x800fe3c7f0000000

def z173 : W := mkw 0x201024093ffffc19 0xe0402048127ffff8 0x200000001ffffc00 0x3e400000003ffff8

def z174 : W := mkw 0x824fe0970097c4a8 0xcb049fc12e012f89 0x000fe0070007e00e 0x44001fc00e000fc0

def z175 : W := mkw 0xfdb41f68bf68bb07 0x25fb683ed17ed176 0xfff61ff8fff8fff5 0xbfffec3ff1fff1ff

def z176 : W := mkw 0x000004080c481801 0x0000000810189030 0x200000001c781c00 0x324000000038f038

def z177 : W := mkw 0x4268c1b600000000 0x0884d1836c000000 0xc7f9e3ff0000007a 0xc18ff3c7fe000000

def z178 : W := mkw 0x0000000800080800 0x0000000010001010 0xe100007800781c20 0xa3c20000f000f038

def z179 : W := mkw 0x960c1685a4013400 0x012c182d0b480268 0xfe0e1f87fc07fc4d 0x77fc1c3f0ff80ff8

def z180 : W := mkw 0x4020012000000000 0x0080400240000000 0xc7f003f800000070 0x818fe007f0000000

def z181 : W := mkw 0x7db31f687f687b13 0x24fb663ed0fed0f6 0xfff61ff8fff8fff5 0xbfffec3ff1fff1ff

def z182 : W := mkw 0xd66cd3b680000000 0x09acd9a76d000000 0xdfffffffe000007f 0xc1bfffffffc00000

def z183 : W := mkw 0x4020413a00080928 0x0880408274001012 0x0000007800000000 0x80000000f0000000

def z184 : W := mkw 0x00006c5b641b3c19 0x000000d8b6c83678 0xe109fc7fe07f1c2b 0xe3c213f8ffc0fe38

def z185 : W := mkw 0x402041bf00090da8 0x088040837e00121b 0x400003ff00001f80 0xc2800007fe00003f

def z186 : W := mkw 0xbf8c1ec5bec5b687 0x257f183d8b7d8b6d 0xfe0e1f87ff87ffcd 0x7ffc1c3f0fff0fff

def z187 : W := mkw 0xdde7db72c0000000 0x1fbbcfb6e5800000 0x19f7fc78e0000037 0x8033eff8f1c00000

def z188 : W := mkw 0xffffe1b61bf6c000 0xebffffc36c37ed80 0xffffe3ff1fffe07e 0xfdffffc7fe3fffc0

def z189 : W := mkw 0x824f800000000000 0x03049f0000000000 0x000fe0000000000e 0x00001fc000000000

def z190 : W := mkw 0xb60c1684b684b284 0x016c182d096d0965 0x1e061f80ff80e3c5 0x1c3c0c3f01ff01c7

def z191 : W := mkw 0xb60c128592858684 0x016c18250b250b0d 0xe608038703871fc8 0x6bcc10070e070e3f

def z192 : W := mkw 0x9404120080000000 0x0128082401000000 0x18061c00e0000005 0x00300c3801c00000

def z193 : W := mkw 0x4278a12801be0900 0x4084f14250037c12 0xe7f9e3f803ff1ffa 0xabcff3c7f007fe3f

def z194 : W := mkw 0x3d8000001a400000 0x207b000000348000 0x180000001c000000 0x1030000000380000

def z195 : W := mkw 0x824fc096c0000000 0x1b049f812d800000 0x000fe007e000000e 0x40001fc00fc00000

def z196 : W := mkw 0x090324012c537400 0x001206480258a6e8 0xf90ffc07fc7ffc2f 0x77f21ff80ff8fff8

def z197 : W := mkw 0x9f0f5ad6c0000000 0x013e1eb5ad800000 0xdf0fffffe000006f 0xc1be1fffffc00000

def z198 : W := mkw 0x5da01f680c481801 0x04bb403ed0189030 0xfff01ff81c781c71 0xb3ffe03ff038f038

def z199 : W := mkw 0xffffb3a49bf6c000 0xffffff674937ed80 0xbfffe3801fffe07e 0x3d7fffc7003fffc0

def z200 : W := mkw 0x201024091fff1fab 0x60402048123ffe3f 0x200000001fff1f80 0x3a400000003ffe3f

def z201 : W := mkw 0xdfefc1b600000000 0x0bbfdf836c000000 0xdfffe3ff0000007e 0xc1bfffc7fe000000

def z202 : W := mkw 0x0000000000000000 0x0000000000000000 0xb80e00001c07e00c 0x35701c0000380fc0

def z203 : W := mkw 0xbf0f20001ad6c000 0x017e1e400035ad80 0xbf0fe0001fffe06e 0x3d7e1fc0003fffc0

def z204 : W := mkw 0x7db013201b600302 0x24fb60264036c006 0xbff003801ff803f0 0x397fe007003ff007

def z205 : W := mkw 0x4973ed7b6d7b7d39 0x4892e7daf6daf6fa 0xf9fffc7ffc7ffc3f 0xf7f3fff8fff8fff8

def z206 : W := mkw 0x9fdfa00001b60000 0x433fbf4000036c00 0xbfffe00003ff007e 0x297fffc00007fe00

def z207 : W := mkw 0xb60c168496001200 0x016c182d092c0024 0xfe0e1f87ff801fcd 0x7bfc1c3f0fff003f

def z208 : W := mkw 0x0000040124013400 0x0000000802480268 0xf80e1c07fc07fc0d 0x77f01c380ff80ff8

def z209 : W := mkw 0x427881a501a505a0 0x4884f1034a034a0b 0xe6f8038703871fd8 0x6bcdf0070e070e3f

def z210 : W := mkw 0xbfdfe0971bf7c4a8 0xeb7fbfc12e37ef89 0xbfffe0071fffe07e 0x7d7fffc00e3fffc0

def z211 : W := mkw 0x4060c13200000000 0x0880c18264000000 0x01f1e07800000032 0x8003e3c0f0000000

def z212 : W := mkw 0x7ff8dffe1f681b03 0x2cfff1bffc3ed036 0xfff9ffff1ff81ffb 0xfbfff3fffe3ff03f

def z213 : W := mkw 0xbd871e40f600b204 0x177b0e3c81ec0164 0x18061c00fc00e005 0x14300c3801f801c0

def z214 : W := mkw 0x7db07f7b1f7b1f0b 0x24fb60fef63ef63e 0xfff9ffff1fff1ffb 0xfbfff3fffe3ffe3f

def z215 : W := mkw 0x0000200120136418 0x00000040024026c8 0x000000000007e000 0x0400000000000fc0

def z216 : W := mkw 0xffefdbf6d2848284 0x1fffdfb7eda50905 0xdfffffffe38003ff 0xc9bfffffffc70007

def z217 : W := mkw 0x49e3c97240000000 0x1e93c792e4800000 0xd9fffc7fe000003f 0xc1b3fff8ffc00000

def z218 : W := mkw 0x5fe8dbf600000000 0x0cbfd1b7ec000000 0xdff9ffff0000007b 0xc1bff3fffe000000

def z219 : W := mkw 0xdda71b60c0000000 0x17bb4e36c1800000 0xdff61ff8e0000075 0x81bfec3ff1c00000

def z220 : W := mkw 0x200004003600b204 0x00400008006c0164 0x000000001c00e000 0x14000000003801c0

def z221 : W := mkw 0x000020000096c000 0xc000004000012d80 0x000000000007e000 0x0400000000000fc0

def z222 : W := mkw 0xf67cf7bfb7bfbfac 0x49ecf9ef7f6f7f7f 0xffffffffffffffff 0xffffffffffffffff

def z223 : W := mkw 0x960c128580850480 0x012c18250b010a09 0xfe0e1f87e3871fcd 0x6bfc1c3f0fc70e3f

def z224 : W := mkw 0x4278e1b701b705a8 0x4884f1c36e036e0b 0x06f9e387038703da 0x480df3c70e070e07

def z225 : W := mkw 0x4020012800080900 0x0080400250001012 0x400003f800001f80 0x82800007f000003f

def z226 : W := mkw 0x49b0096809680903 0x24936012d012d012 0xe7f003f803f81ff0 0xabcfe007f007f03f

def z227 : W := mkw 0x0903200008524000 0x001206400010a480 0x0101e00000780022 0x000203c00000f000

def z228 : W := mkw 0x0903084040000000 0x0012061080800000 0x18061c00e0000005 0x00300c3801c00000

def z229 : W := mkw 0x0900000008400000 0x0012000000108000 0xb90000001c780020 0x317200000038f000

def z230 : W := mkw 0xffefdff6f600b204 0x1fffdfbfedec0164 0xdffffffffc00e07f 0xd5bffffffff801c0

def z231 : W := mkw 0xbfdfa4081ffedb03 0xe37fbf48103ffdb6 0xbfffe0001ffffffe 0x3f7fffc0003fffff

def z232 : W := mkw 0x7db009681b680903 0x24fb6012d036d012 0xbff000781ff80070 0xb97fe000f03ff000

def z233 : W := mkw 0x3400160016001200 0x0068002c002c0024 0x18001c001c000001 0x1030003800380000

def z234 : W := mkw 0x5de3db7240000000 0x1ebbc7b6e4800000 0xdff1fff800000073 0x81bfe3fff0000000

def z235 : W := mkw 0x800700000000c000 0x83000e0000000180 0x000600000000e004 0x04000c00000001c0

def z236 : W := mkw 0x0980084008400003 0x2413001080108000 0x0000000000000000 0x0000000000000000

def z237 : W := mkw 0x3dd3a0001b724000 0xe27ba7400036e480 0xbff1e0001ff80072 0x397fe3c0003ff000

def z238 : W := mkw 0x7ff8ffff1fff1fab 0x6cfff1fffe3ffe3f 0xfff9ffff1fff1ffb 0xfbfff3fffe3ffe3f

def z239 : W := mkw 0x4278c1be01280900 0x0884f1837c025012 0xe7f9e3ff03f81ffa 0xebcff3c7fe07f03f

def z240 : W := mkw 0xffffdffedf681b03 0x3fffffbffdbed036 0xfffffffffff81fff 0xfbfffffffffff03f

def z241 : W := mkw 0xbfdfb685bff7f684 0xe37fbf6d0b7fefed 0xffffff87ffffffff 0x7fffffff0fffffff

def z242 : W := mkw 0x0000040124013684 0x000000080248026d 0x0000000000001f80 0x020000000000003f

def z243 : W := mkw 0x0000401b00090c08 0x0000008036001218 0x4000007f00001c00 0xc2800000fe000038

def z244 : W := mkw 0x8b4fec5b6cdffc19 0xc3169fd8b6d9bff8 0xf90ffc7ffc7ffc2f 0xf7f21ff8fff8fff8

def z245 : W := mkw 0x0003401240000000 0x0000068024800000 0x000fe007e000000e 0x40001fc00fc00000

def z246 : W := mkw 0x7db37f7a5f7a5b1b 0x24fb66fef4bef4b6 0xfff1fff81ff81ff3 0xbbffe3fff03ff03f

def z247 : W := mkw 0xb4041601b685b684 0x0168082c036d0b6d 0x38061c00ff87ff85 0x3e700c3801ff0fff

def z248 : W := mkw 0xffffa9681bfec903 0xe7ffff52d037fd92 0xbfffe0781fffe07e 0xbd7fffc0f03fffc0

def z249 : W := mkw 0xd62c5bf6c0000000 0x1dac58b7ed800000 0xde0e1fffe000004d 0xc1bc1c3fffc00000

def z250 : W := mkw 0xdfefdff6ec407011 0x1fbfdfbfedd880e0 0xdffffffffc00e07f 0xd5bffffffff801c0

def z251 : W := mkw 0x0000128480000284 0x0000002509000005 0x0000038000000380 0x0000000700000007

def z252 : W := mkw 0x2010000013a48000 0xe040200000274900 0x0000000003800000 0x0800000000070000

def z253 : W := mkw 0x402057bfa4093fac 0x088040af7f48127f 0x40001fffe0001f81 0xc280003fffc0003f

def z254 : W := mkw 0x0bdba00009f64000 0xe217b7400013ec80 0xa7f9e00003ff007a 0x294ff3c00007fe00

def z255 : W := mkw 0x0258e09701b704a8 0x4804b1c12e036e09 0xa7f9e00703ff007a 0x694ff3c00e07fe00

def z256 : W := mkw 0x000004002c407011 0x00000008005880e0 0x000000001c00e000 0x14000000003801c0

def z257 : W := mkw 0x960c128480000000 0x012c182509000000 0xde0e1f87e000004d 0x41bc1c3f0fc00000

def z258 : W := mkw 0x49b0096809680903 0x24936012d012d012 0x01f0007800780030 0x8003e000f000f000

def z259 : W := mkw 0x7430172817281b00 0x00e8602e502e5036 0xfff01ff81ff81ff1 0xbbffe03ff03ff03f

def z260 : W := mkw 0x09d3ec5b6d7b7c19 0xe213a7d8b6daf6f8 0xf9fffc7ffc7ffc3f 0xf7f3fff8fff8fff8

def z261 : W := mkw 0xb6dca00013b68000 0xe36db94000276d00 0xa7f9e00003ff007a 0x294ff3c00007fe00

def z262 : W := mkw 0xbfdfbe401ff6d203 0xe77fbf7c803feda4 0xbffffc001fffe07f 0x3d7ffff8003fffc0

def z263 : W := mkw 0xd6fc93a481a401a0 0x5fadf92749034803 0x06f00380038003d0 0x080de00700070007

def z264 : W := mkw 0xffffbfedbfffff87 0xe7ffff7fdb7fffff 0xffffffffffffffff 0xffffffffffffffff

def z265 : W := mkw 0x4278e1b601b60000 0x4884f1c36c036c00 0xe7f9e3ff03ff007a 0xe9cff3c7fe07fe00

def z266 : W := mkw 0x40204dff64093db9 0x0880409bfec8127b 0x40001fffe0001f81 0xc280003fffc0003f

def z267 : W := mkw 0xdfef9b6000000000 0x07bfdf36c0000000 0xdffffff80000007f 0x81bffffff0000000

def z268 : W := mkw 0xb60c128492848000 0x016c182509250900 0xfe0e1f87ff87e04d 0x7dfc1c3f0fff0fc0

def z269 : W := mkw 0x00001600a4003204 0x0000002c01480064 0x00001c00e0000001 0x0000003801c00000

def z270 : W := mkw 0xf67c97a5b7a5b7a4 0x49ecf92f4b6f4b6f 0xfefe1f87ff87ffdd 0x7ffdfc3f0fff0fff

def z271 : W := mkw 0x0983000008404000 0xa213060000108080 0x0000000000000000 0x0000000000000000

def z272 : W := mkw 0x49237f7b6c5b7f1b 0x049246fef6d8b6fe 0xf90ffffffc7fffaf 0xf7f21ffffff8ffff

def z273 : W := mkw 0x29136c5b7f7b7f1b 0x205226d8b6fef6fe 0xf90ffc7fffffffaf 0xfff21ff8ffffffff

def z274 : W := mkw 0xffffffffff7b7f1b 0x3ffffffffffef6fe 0xffffffffffffffff 0xffffffffffffffff

def z275 : W := mkw 0x7db35f7a5f681b03 0x24fb66bef4bed036 0xfffffffffff81fff 0xfbfffffffffff03f

def z276 : W := mkw 0x49f3a968097a4903 0xe693e752d012f492 0x01f1e07800780032 0x8003e3c0f000f000

def z277 : W := mkw 0x40205ff7e4013684 0x1c8040bfefc8026d 0x40001fffe0001f81 0xc280003fffc0003f

def z278 : W := mkw 0x0050a00001320000 0x4000a14000026400 0x01f1e00000780032 0x0003e3c00000f000

def z279 : W := mkw 0x7ff8bf681ffe1b03 0x64fff17ed03ffc36 0xfff9fff81fff1ffb 0xbbfff3fff03ffe3f

def z280 : W := mkw 0xbd876c5b7e5bfc19 0xa37b0ed8b6fcb7f8 0xf90ffc7ffc7ffc2f 0xf7f21ff8fff8fff8

def z281 : W := mkw 0x820c008480000000 0x0104180109000000 0x000e0007e000000c 0x40001c000fc00000

def z282 : W := mkw 0x4070e1bf013b0da8 0x4880e1c37e02761b 0x41f1e3ff00781fb2 0xc283e3c7fe00f03f

def z283 : W := mkw 0x402001a4000001a0 0x0880400348000003 0x0000038000000380 0x0000000700000007

def z284 : W := mkw 0x40b0012001200102 0x2481600240024002 0x00f0000000000010 0x0001e00000000000

def z285 : W := mkw 0x3490000013200000 0x2069200000264000 0x06f0000003800050 0x080de00000070000

def z286 : W := mkw 0x0208008500850480 0x000410010a010a09 0x0008000700070008 0x400010000e000e00

def z287 : W := mkw 0x4278e5bf25bf3da8 0x4884f1cb7e4b7e7b 0xffffffffffffffff 0xffffffffffffffff

def z288 : W := mkw 0xb6dca0001bf6c000 0xe36db9400037ed80 0x26f000001fffe050 0x3c4de000003fffc0

def z289 : W := mkw 0x0010000001200000 0x0000200000024000 0xa7f0000003f80070 0x294fe0000007f000

def z290 : W := mkw 0x0903685b401b0c08 0x001206d0b6803618 0xf90ffc7fe07f1c2f 0xe3f21ff8ffc0fe38

def z291 : W := mkw 0x3d801e481e481a03 0x247b003c903c9034 0xf9001c781c781c21 0xb3f20038f038f038

def z292 : W := mkw 0x402041b600000000 0x088040836c000000 0x400003ff00000000 0xc0800007fe000000

def z293 : W := mkw 0x024be097609764b8 0x480497c12ec12ec9 0x000fe007e007e00e 0x44001fc00fc00fc0

def z294 : W := mkw 0xf63c17adb7adbf84 0x01ec782f5b6f5b7f 0xfffe1ffffffffffd 0xfffffc3fffffffff

def z295 : W := mkw 0x09030c486c487811 0x0012061890d890f0 0xf9061c78fc78fc25 0xb7f20c38f1f8f1f8

def z296 : W := mkw 0xb6dfa00013b6c000 0xe36dbf4000276d80 0x06ffe0000387e05e 0x0c0dffc000070fc0

def z297 : W := mkw 0x4268dbf6c0000000 0x1c84d1b7ed800000 0xc7f9ffffe000007b 0xc18ff3ffffc00000

def z298 : W := mkw 0xdfac1be480000000 0x05bf5837c9000000 0xdffe1fffe000007d 0xc1bffc3fffc00000

def z299 : W := mkw 0x4b6bc9f640000000 0x0896d793ec800000 0xdfffffffe000007f 0xc1bfffffffc00000

def z300 : W := mkw 0x09032c406c527011 0x0012065880d8a4e0 0xb90ffc00fc7fe02f 0x35721ff801f8ffc0

def z301 : W := mkw 0x200004013685b684 0x00400008026d0b6d 0xf80e1c07ff87ff8d 0x7ff01c380fff0fff

def z302 : W := mkw 0xfffffbffdbffcda8 0xfffffff7ffb7ff9b 0xffffffffffffffff 0xffffffffffffffff

def z303 : W := mkw 0x340016013685b684 0x0068002c026d0b6d 0xfe001f801f87ffc1 0x3ffc003f003f0fff

def z304 : W := mkw 0x0208048524853480 0x000410090a490a69 0xfe0e1f87ff87ffcd 0x7ffc1c3f0fff0fff

def z305 : W := mkw 0x0000160004001200 0x0000002c00080024 0x40001f8000001f81 0x0280003f0000003f

def z306 : W := mkw 0xbfdfa4013ff7f400 0xe37fbf48027fefe8 0xfffffc07fffffc7f 0x7ffffff80ffffff8

def z307 : W := mkw 0x09c3800000000000 0x0213870000000000 0x01f1e00000000032 0x0003e3c000000000

def z308 : W := mkw 0xbfdfe0137bf7e418 0xe37fbfc026f7efc8 0xbfffe007ffffe07e 0x7d7fffc00fffffc0

def z309 : W := mkw 0x96cc800000000000 0x032d990000000000 0x06f0000000000050 0x000de00000000000

def z310 : W := mkw 0x201020091bffcda8 0xe04020401237ff9b 0x200000001fffff80 0x3e400000003fffff

def z311 : W := mkw 0x3d9000001b600000 0x207b20000036c000 0xbff000001ff80070 0x397fe000003ff000

def z312 : W := mkw 0x6278e5bf37bfbfac 0x48c4f1cb7e6f7f7f 0xe7f9e3ff1ffffffa 0xffcff3c7fe3fffff

def z313 : W := mkw 0xbf0f1ec5fec5f695 0x017e1e3d8bfd8bed 0xfe0e1f87ff87ffcd 0x7ffc1c3f0fff0fff

def z314 : W := mkw 0x3d831e407e407213 0x247b063c80fc80e4 0x18061c00fc00e005 0x14300c3801f801c0

def z315 : W := mkw 0xb6dc800013a48000 0xe36db90000274900 0xbefe00001f87e05c 0x3d7dfc00003f0fc0

def z316 : W := mkw 0xb60c1685b685b684 0x016c182d0b6d0b6d 0x180e1c07fc07e00d 0x54301c380ff80fc0

def z317 : W := mkw 0x7db01f601f601303 0x24fb603ec03ec026 0x1ef01f801f8003d1 0x183de03f003f0007

def z318 : W := mkw 0x0000641b2c5b7c19 0x000000c83658b6f8 0xe109e07f1c7ffc2a 0xf7c213c0fe38fff8

def z319 : W := mkw 0x825fa00001b6c000 0xc304bf4000036d80 0xa7ffe00003ffe07e 0x2d4fffc00007ffc0

def z320 : W := mkw 0x00004c5b64093c19 0x00000098b6c81278 0xf80e1c7ffc07fc0d 0xf7f01c38fff80ff8

def z321 : W := mkw 0xdfeffbf7c09704a8 0x5fbfdff7ef812e09 0xdfffffffe007007f 0xc1bfffffffc00e00

def z322 : W := mkw 0xb60c1600b684b204 0x016c182c016d0964 0xbe0e1c00ff87e04d 0x3d7c1c3801ff0fc0

def z323 : W := mkw 0x427881ac01ac09a0 0x4884f10358035813 0xe7f003f803f81ff0 0xabcfe007f007f03f

def z324 : W := mkw 0xdffffbffc1bf0da8 0x5fbffff7ff837e1b 0xffffffffe3ff1fff 0xebffffffffc7fe3f

def z325 : W := mkw 0x4070e13a013a0928 0x4880e1c274027412 0xe7f1e3f803f81ff2 0xabcfe3c7f007f03f

def z326 : W := mkw 0x7db03f681ffedb03 0xe4fb607ed03ffdb6 0xfff01ff81ffffff1 0xbfffe03ff03fffff

def z327 : W := mkw 0x0003000060006010 0x0000060000c000c0 0x00060000e000e004 0x04000c0001c001c0

def z328 : W := mkw 0x7db05fff1f691fab 0x2cfb60bffe3ed23f 0xfff01fff1ff81ff1 0xfbffe03ffe3ff03f

def z329 : W := mkw 0x09034c5a4c481801 0x00120698b4989030 0xf90ffc7ffc781c2f 0xf3f21ff8fff8f038

def z330 : W := mkw 0x3d9020001bf6c000 0xe07b20400037ed80 0xbff000001fffe070 0x3d7fe000003fffc0

def z331 : W := mkw 0x0000040024003000 0x0000000800480060 0x18061c00fc00e005 0x14300c3801f801c0

def z332 : W := mkw 0x4278edff65bf3db9 0x4884f1dbfecb7e7b 0xe7f9ffffe3ff1ffb 0xebcff3ffffc7fe3f

def z333 : W := mkw 0xbfdfa0851bf7c480 0xe37fbf410a37ef89 0xffffe3871ffffffe 0x7fffffc70e3fffff

def z334 : W := mkw 0xdda75bf6c0000000 0x1fbb4eb7ed800000 0x58061fffe0000005 0xc0b00c3fffc00000

def z335 : W := mkw 0xdfefdbffc0090da8 0x1fbfdfb7ff80121b 0xdfffffffe0001fff 0xc3bfffffffc0003f

def z336 : W := mkw 0x4b6bedff6c5b7c19 0x0896d7dbfed8b6f8 0xfffffffffc7ffc7f 0xf7fffffffff8fff8

def z337 : W := mkw 0xa20c0485b685b684 0x014418090b6d0b6d 0x200e0007ff87ff8c 0x7e401c000fff0fff

def z338 : W := mkw 0x4030212901bf0da8 0x4080604252037e1b 0xe7f003f803ff1ff0 0xabcfe007f007fe3f

def z339 : W := mkw 0xbd871a40da40c000 0xb77b0e3481b48180 0x18061c00fc00e005 0x14300c3801f801c0

def z340 : W := mkw 0xbd870c407e40f011 0xa37b0e1880fc81e0 0x18061c00fc00e005 0x14300c3801f801c0

def z341 : W := mkw 0xbd841e40be40b207 0x257b083c817c8164 0x18061c00fc00e005 0x14300c3801f801c0

def z342 : W := mkw 0x09036c5b6c5b7c19 0x001206d8b6d8b6f8 0x4101fc7fe0781c23 0xc28203f8ffc0f038

def z343 : W := mkw 0x0903685a485a4819 0x001206d0b490b490 0xb90fe0781c7fe02e 0xb5721fc0f038ffc0

def z344 : W := mkw 0x49300d680d681901 0x0092601ad01ad032 0xfff01ff81ff81ff1 0xbbffe03ff03ff03f

def z345 : W := mkw 0x4278e1be01be09a8 0x4884f1c37c037c13 0x07f1e3f803f803f2 0x880fe3c7f007f007

def z346 : W := mkw 0xffbc1f681fec9b03 0x25ff783ed03fd936 0xfffe1ff81ffffffd 0xbffffc3ff03fffff

def z347 : W := mkw 0x9fcfc85240000000 0x033f9f90a4800000 0xdffffc7fe000007f 0xc1bffff8ffc00000

def z348 : W := mkw 0xb60c0085b285a484 0x016c18010b650b49 0xbe0e0007ff87e04c 0x7d7c1c000fff0fc0

def z349 : W := mkw 0x34001685b6013684 0x0068002d0b6c026d 0xfe001f87ff801fc1 0x7bfc003f0fff003f

def z350 : W := mkw 0xcbefc9f6c0000000 0x1f97df93ed800000 0x01ffe07fe000003e 0xc003ffc0ffc00000

def z351 : W := mkw 0x3d9016001f601200 0x207b202c003ec024 0xfff01f801ff81ff1 0x3bffe03f003ff03f

def z352 : W := mkw 0x0903000008404000 0x0012060000108080 0x180600001c00e004 0x14300c00003801c0

def z353 : W := mkw 0x49b00d680d681903 0x2493601ad01ad032 0xf9f01c781c781c31 0xb3f3e038f038f038

def z354 : W := mkw 0x4278f7bfa5bf3fac 0x4884f1ef7f4b7e7f 0xe7f9ffffe3ff1ffb 0xebcff3ffffc7fe3f

def z355 : W := mkw 0x09036c536c537419 0x001206d8a6d8a6e8 0x180ffc07fc07e00f 0x54301ff80ff80fc0

def z356 : W := mkw 0xbf9c00001be48000 0x217f38000037c900 0xbffe00001fffe07c 0x3d7ffc00003fffc0

def z357 : W := mkw 0x5db01b6801280900 0x04bb6036d0025012 0xfff01ff803f81ff1 0xabffe03ff007f03f

def z358 : W := mkw 0x0903685360136418 0x001206d0a6c026c8 0xd90ffc7fe007e02f 0xc5b21ff8ffc00fc0

def z359 : W := mkw 0x4070e13b01bf0da8 0x4880e1c276037e1b 0x21f1e07803ff1fb2 0xaa43e3c0f007fe3f

def z360 : W := mkw 0xb60c769fb69fbe8c 0x016c18ed3f6d3f7d 0xff0fffffffffffef 0xfffe1fffffffffff

def z361 : W := mkw 0xfffffffffffffc19 0xfffffffffffffff8 0xfffffffffffffc7f 0xfffffffffffffff8

def z362 : W := mkw 0x2010240937bfbfac 0x40402048126f7f7f 0x200000001fffff80 0x3e400000003fffff

def z363 : W := mkw 0x0010000801280900 0x0000200010025012 0x2000000003f81f80 0x2a4000000007f03f

def z364 : W := mkw 0x80070000c0000000 0x13000e0001800000 0x00060000e0000004 0x00000c0001c00000

def z365 : W := mkw 0x201000001b600000 0x204020000036c000 0x200000001ff80000 0x38400000003ff000

def z366 : W := mkw 0x341016081f681b03 0x2068202c103ed036 0xfe001f801ff81fc1 0x3bfc003f003ff03f

def z367 : W := mkw 0xfffc9fec9f681b03 0x3ffff93fd93ed036 0xfff01ff81ff81ff1 0xbbffe03ff03ff03f

def z368 : W := mkw 0xb60c160016849200 0x016c182c002d0924 0xfe0e1f801f87ffcd 0x3ffc1c3f003f0fff

def z369 : W := mkw 0x5db01b6809680903 0x24bb6036d012d012 0xdff01ff800780071 0x81bfe03ff000f000

def z370 : W := mkw 0x00005edfe4093e9d 0x000000bdbfc8127d 0x40001fffe0001f81 0xc280003fffc0003f

def z371 : W := mkw 0x09032c496c5b7c19 0x0012065892d8b6f8 0x38061c00fc7ffc05 0x36700c3801f8fff8

def z372 : W := mkw 0x4bfbe1bf09ff4da8 0xea97f7c37e13fe9b 0xe7f9e3ff03ff1ffa 0xebcff3c7fe07fe3f

def z373 : W := mkw 0x76f8f3bf13bf0faa 0x6cedf1e77e277e1f 0xe7f9e3ff03ff1ffa 0xebcff3c7fe07fe3f

def z374 : W := mkw 0x0010000809680903 0x200020001012d012 0x0000000000780000 0x000000000000f000

def z375 : W := mkw 0xffffa1a41bf6c1a0 0xebffff434837ed83 0xbfffe3801fffe3fe 0x3d7fffc7003fffc7

def z376 : W := mkw 0x824fa085a097e484 0xc3049f410b412fc9 0x000fe007e007e00e 0x44001fc00fc00fc0

def z377 : W := mkw 0x0000040004001000 0x0000000800080020 0xf8001c001c001c01 0x33f0003800380038

def z378 : W := mkw 0x9fdfa00009724000 0xe33fbf400012e480 0x9fffe0000078007e 0x013fffc00000f000

def z379 : W := mkw 0x00004096c0000000 0x180000812d800000 0x00000007e0000000 0x400000000fc00000

def z380 : W := mkw 0xbfdfa4013ff7f684 0xe37fbf48027fefed 0xbfffe0001ffffffe 0x3f7fffc0003fffff

def z381 : W := mkw 0xb60c008512858480 0x016c18010a250b09 0xfe0e03871f87ffcc 0x7ffc1c070e3f0fff

def z382 : W := mkw 0xffbc1fec9f681b03 0x25ff783fd93ed036 0xfffe1ffffff81ffd 0xfbfffc3ffffff03f

def z383 : W := mkw 0xdffffbfec13a0928 0x5fbffff7fd827412 0xdfffffffe078007f 0xc1bfffffffc0f000

def z384 : W := mkw 0xf6fc81a413a481a0 0xebedf90348274903 0x06f00380038003d0 0x080de00700070007

def z385 : W := mkw 0xbf9c1685bfe5b684 0x217f382d0b7fcb6d 0xfffe1f87fffffffd 0x7ffffc3f0fffffff

def z386 : W := mkw 0x960c000000000000 0x012c180000000000 0x9e0e00000000004c 0x013c1c0000000000

def z387 : W := mkw 0xfffcffffbfffbfaf 0x6dfff9ffff7fff7f 0xffffffffffffffff 0xffffffffffffffff

def z388 : W := mkw 0xffffdbf6db600000 0x3fffffb7edb6c000 0xfffffffffff8007f 0xf9fffffffffff000

def z389 : W := mkw 0xbd9700001b60c000 0xa37b2e000036c180 0xbff600001ff8e074 0x3d7fec00003ff1c0

def z390 : W := mkw 0x0003641b6c5b7c19 0x000006c836d8b6f8 0x200fe007fc7ffc0e 0x76401fc00ff8fff8

def z391 : W := mkw 0xf67ce1bf13bf8da8 0x49ecf9c37e277f1b 0xffffe3ff1ffffffe 0xffffffc7fe3fffff

def z392 : W := mkw 0xdfefdfffe4093c19 0x1fbfdfbfffc81278 0xdfffffffe0001c7f 0xc3bfffffffc00038

def z393 : W := mkw 0x201024081ffedb03 0xe0402048103ffdb6 0x200000001fffff80 0x3e400000003fffff

def z394 : W := mkw 0x0000000100010400 0x0000000002000208 0xe008000700071c08 0x63c010000e000e38

def z395 : W := mkw 0x09d3e85a497a4819 0xe213a7d0b492f490 0x01f1e07800780032 0x8003e3c0f000f000

def z396 : W := mkw 0x0b5ba00009f64000 0x4016b7400013ec80 0xbfffe0001fffe07e 0x3d7fffc0003fffc0

def z397 : W := mkw 0x09034c526c407011 0x00120698a4d880e0 0xd90ffc7ffc00e02f 0xd5b21ff8fff801c0

def z398 : W := mkw 0xb60c000012848000 0x016c180000250900 0x0600000003800040 0x080c000000070000

def z399 : W := mkw 0x7db33f681f7a5b03 0x24fb667ed03ef4b6 0xfffffff81fffffff 0xbffffffff03fffff

def z400 : W := mkw 0xb4041600b600b204 0x0168082c016c0164 0xfe061f80ff80ffc5 0x3ffc0c3f01ff01ff

def z401 : W := mkw 0xb61c20001bf6c000 0xe16c38400037ed80 0xbe0e00001fffe04c 0x3d7c1c00003fffc0

def z402 : W := mkw 0x00001685a4013684 0x0000002d0b48026d 0xf80e1f87fc07ff8d 0x77f01c3f0ff80fff

def z403 : W := mkw 0x0248a00000960000 0x4004914000012c00 0x0009e0000007000a 0x000013c000000e00

def z404 : W := mkw 0x7db001281b680900 0x20fb60025036d012 0xfff003f81ff81ff0 0xbbffe007f03ff03f

def z405 : W := mkw 0x7db03f691fff1fab 0x64fb607ed23ffe3f 0xfff01ff81fff1ff1 0xbbffe03ff03ffe3f

def z406 : W := mkw 0xffac1fe5b685b684 0x05ff583fcb6d0b6d 0xfffe1fffff87fffd 0xfffffc3fffff0fff

def z407 : W := mkw 0xffffb3201bf6c302 0xe7ffff664037ed86 0xbfffe3801fffe3fe 0x3d7fffc7003fffc7

def z408 : W := mkw 0x200024093edffe9d 0x00400048127dbffd 0x200000001fffff80 0x3e400000003fffff

def z409 : W := mkw 0x3400120012000200 0x0068002400240004 0x06000380038003c0 0x080c000700070007

def z410 : W := mkw 0x4020132000000302 0x0480402640000006 0x0000038000000380 0x0000000700000007

def z411 : W := mkw 0x0208000000840000 0x0004100000010800 0xa608000003870048 0x294c100000070e00

def z412 : W := mkw 0xf6ec93a492848284 0x1fedd92749250905 0x06f00380038003d0 0x080de00700070007

def z413 : W := mkw 0x0010200001b60000 0x4000204000036c00 0x2000000003ff0000 0x284000000007fe00

def z414 : W := mkw 0x40301f6805281b03 0x0480603ed00a5036 0xe7f01ff803f81ff1 0xabcfe03ff007f03f

def z415 : W := mkw 0x0990000009600000 0x201320000012c000 0x01f0000000780030 0x0003e0000000f000

def z416 : W := mkw 0x0000200008524000 0x000000400010a480 0x200000001c7fe000 0x344000000038ffc0

def z417 : W := mkw 0x49336d7b6d7b7d19 0x009266daf6daf6fa 0xffffffffffffffff 0xffffffffffffffff

def z418 : W := mkw 0x0248c09600000000 0x080491812c000000 0x0009e0070000000a 0x400013c00e000000

def z419 : W := mkw 0x0903601b085b4c08 0x001206c03610b698 0xf90fe07f1c7ffc2e 0xf7f21fc0fe38fff8

def z420 : W := mkw 0x00102008013a0928 0x4000204010027412 0x0000000000780000 0x000000000000f000

def z421 : W := mkw 0x0000601a001a0808 0x000000c034003410 0x0101e07800780022 0x800203c0f000f000

def z422 : W := mkw 0x40201feda4093f87 0x0480403fdb48127f 0x40001fffe0001f81 0xc280003fffc0003f

def z423 : W := mkw 0xf6fc932013a48302 0xe7edf92640274906 0x06f00380038003d0 0x080de00700070007

def z424 : W := mkw 0x4070812001200120 0x4880e10240024002 0x00f0000000000010 0x0001e00000000000

def z425 : W := mkw 0x0b0b6cdf6cdf7c99 0x001616d9bed9bef9 0xff0fffffffffffef 0xfffe1fffffffffff

def z426 : W := mkw 0x0258a00901bf0da8 0x4004b14012037e1b 0xa7f9e00003ff1ffa 0x2b4ff3c00007fe3f

def z427 : W := mkw 0x00002008085a4819 0x000000401010b490 0x0000000000780000 0x000000000000f000

def z428 : W := mkw 0x291320001bf6c000 0xe05226400037ed80 0xb90fe0001fffe02e 0x3d721fc0003fffc0

def z429 : W := mkw 0x6278e1bf1bffcda8 0xe8c4f1c37e37ff9b 0xe7f9e3ff1ffffffa 0xffcff3c7fe3fffff

def z430 : W := mkw 0x0010000001a401a0 0x4000200000034803 0x0000000003800380 0x0800000000070007

def z431 : W := mkw 0x0040e01200120028 0x480081c024002400 0x0001e00000000002 0x000003c000000000

def z432 : W := mkw 0x7db01b601b600000 0x24fb6036c036c000 0xfff01ff81ff80071 0xb9ffe03ff03ff000

def z433 : W := mkw 0xffffdbf6d3200302 0x3fffffb7eda64006 0xdfffffffe38003ff 0xc9bfffffffc70007

def z434 : W := mkw 0x00d0800001200000 0xe201a10000024000 0x00f0000000000010 0x0001e00000000000

def z435 : W := mkw 0xb65cb685b7b7b684 0x416cb96d0b6f6f6d 0xffffff87ffffffff 0x7fffffff0fffffff

def z436 : W := mkw 0x8bdfa00009f6c000 0xe317bf400013ed80 0x01ffe000007fe03e 0x0403ffc00000ffc0

def z437 : W := mkw 0x423801ad01ad0d80 0x008470035a035a1b 0xe7f803ff03ff1ff8 0xebcff007fe07fe3f

def z438 : W := mkw 0x9fcfec5b6c5b7c19 0x033f9fd8b6d8b6f8 0xfffffc7ffc7ffc7f 0xf7fffff8fff8fff8

def z439 : W := mkw 0xb61c3685bff7f684 0xe16c386d0b7fefed 0xfe0e1f87ffffffcd 0x7ffc1c3f0fffffff

def z440 : W := mkw 0x0000000000000000 0x0000000000000000 0xd80e1c07e000000d 0x41b01c380fc00000

def z441 : W := mkw 0x2000000012848284 0x0040000000250905 0x0000000003800380 0x0800000000070007

def z442 : W := mkw 0x0208008400000000 0x0004100108000000 0xc608038700000048 0x418c10070e000000

def z443 : W := mkw 0x7db01f693fedbf87 0x24fb603ed27fdb7f 0xfff01ff81ffffff1 0xbfffe03ff03fffff

def z444 : W := mkw 0x0000401360012418 0x0000008026c00248 0x00000007e0000000 0x400000000fc00000

def z445 : W := mkw 0x9fcfdad6c0000000 0x1f3f9fb5ad800000 0x180ffc07e000000f 0x40301ff80fc00000

def z446 : W := mkw 0xf6bc13a493a48386 0x25ed782749274907 0x06f00380038003d0 0x080de00700070007

def z447 : W := mkw 0x403061bf01bf0da8 0x488060c37e037e1b 0x600003ff03ff1f80 0xeac00007fe07fe3f

def z448 : W := mkw 0xb60c04013685b684 0x016c1808026d0b6d 0xbe0e00001f87ffcc 0x3f7c1c00003f0fff

def z449 : W := mkw 0x40e0812000000000 0x1e81c10240000000 0x00f0000000000010 0x0001e00000000000

def z450 : W := mkw 0xffefdff6de401203 0x3fffdfbfedbc8024 0xdffffffffc00007f 0xd1bffffffff80000

def z451 : W := mkw 0x49a0096000000000 0x04934012c0000000 0x01f0007800000030 0x8003e000f0000000

def z452 : W := mkw 0x9fcf928480000000 0x033f9f2509000000 0xdfffff87e000007f 0x41bfffff0fc00000

def z453 : W := mkw 0x820c000000848000 0x0104180000010900 0x000e00000007e00c 0x04001c0000000fc0

def z454 : W := mkw 0x0258a08501b70480 0x4004b1410a036e09 0xe7f9e38703ff1ffa 0x6bcff3c70e07fe3f

def z455 : W := mkw 0x824fe097e0136418 0x1b049fc12fc026c8 0x000fe007e007e00e 0x44001fc00fc00fc0

def z456 : W := mkw 0xfffffffff7bfbfac 0x5fffffffffef7f7f 0xffffffffffffffff 0xffffffffffffffff

def z457 : W := mkw 0xffffbb601bf6c000 0xe7ffff76c037ed80 0xfffffff81fffe07f 0xbdfffffff03fffc0

def z458 : W := mkw 0xc27fe1bfc1bf0da8 0x5b84ffc37f837e1b 0xe7ffe3ffe3ff1ffe 0xebcfffc7ffc7fe3f

def z459 : W := mkw 0xdfffe1bf01bf0da8 0x4bbfffc37e037e1b 0xffffe3ff03ff1ffe 0xebffffc7fe07fe3f

def z460 : W := mkw 0x2000040016001200 0x00400008002c0024 0x200000001f801f80 0x3a400000003f003f

def z461 : W := mkw 0x3400160136013600 0x0068002c026c026c 0xfe0e1f87ff87ffcd 0x7ffc1c3f0fff0fff

def z462 : W := mkw 0xf66cd7b7b685b684 0x09ecd9af6f6d0b6d 0xffffffffff87ffff 0xffffffffffff0fff

def z463 : W := mkw 0xfdb71f68df681b03 0x37fb6e3ed1bed036 0xfff61ff8fff81ff5 0xbbffec3ff1fff03f

def z464 : W := mkw 0xbfdfe096dbf6c000 0xfb7fbfc12db7ed80 0xbfffe007ffffe07e 0x7d7fffc00fffffc0

def z465 : W := mkw 0xbd071e40fe40f215 0x017a0e3c81fc81e4 0x18061c00fc00e005 0x14300c3801f801c0

def z466 : W := mkw 0x0900084808480801 0x0012001090109010 0x0100007800780020 0x80020000f000f000

def z467 : W := mkw 0x3d9320001b724000 0x207b26400036e480 0xbfffe0001fffe07e 0x3d7fffc0003fffc0

def z468 : W := mkw 0xfdb71f681f68db03 0xa7fb6e3ed03ed1b6 0xfff61ff81ff8fff5 0xbfffec3ff03ff1ff

def z469 : W := mkw 0xb4041601b601b604 0x0168082c036c036c 0xf80e1c07fc07fc0d 0x77f01c380ff80ff8

def z470 : W := mkw 0x4278c1bf01ad0da8 0x4884f1837e035a1b 0x46f003ff03801fd0 0xca8de007fe07003f

def z471 : W := mkw 0x0000000000000000 0x0000000000000000 0x0000000000000000 0x0000000000000000

def z472 : W := mkw 0x000000012085a484 0x0000000002410b49 0x000000000007e000 0x0400000000000fc0

def z473 : W := mkw 0xdfeffbf6c096c000 0xdfbfdff7ed812d80 0xdfffffffe007e07f 0xc5bfffffffc00fc0

def z474 : W := mkw 0xbf0f6c5b7edffc19 0x017e1ed8b6fdbff8 0xff0ffc7ffffffc6f 0xfffe1ff8fffffff8

def z475 : W := mkw 0x7df3df7a5f681b03 0x3efbe7bef4bed036 0xfff1fff81ff81ff3 0xbbffe3fff03ff03f

def z476 : W := mkw 0x824c808480000000 0x1b04990109000000 0x0000000000000000 0x0000000000000000

def z477 : W := mkw 0x09034c5b6c497c19 0x00120698b6d892f8 0x58061c7ffc00fc05 0xd6b00c38fff801f8

def z478 : W := mkw 0xbf8f1685bec5f684 0xa37f1e2d0b7d8bed 0xfe0e1f87ff87ffcd 0x7ffc1c3f0fff0fff

def z479 : W := mkw 0x0000040124013400 0x0000000802480268 0x200000001c07fc00 0x3640000000380ff8

def z480 : W := mkw 0x402061bf001b0da8 0x088040c37e00361b 0xe109e3ff007f1faa 0xe3c213c7fe00fe3f

def z481 : W := mkw 0xc27ce1bfa1bfadac 0x4984f9c37f437f5b 0xe7ffe3ffe3fffffe 0xefcfffc7ffc7ffff

def z482 : W := mkw 0x29d3a0001bf6c000 0xe253a7400037ed80 0x21f1e0001fffe032 0x3c43e3c0003fffc0

def z483 : W := mkw 0xbfcf80001a40c000 0xa37f9f0000348180 0x9fffe0001c00e07e 0x153fffc0003801c0

def z484 : W := mkw 0xff7fffffffffffbd 0x49feffffffffffff 0xffffffffffffffff 0xffffffffffffffff

def z485 : W := mkw 0x5da35b7240000000 0x04bb46b6e4800000 0xdfffffffe000007f 0xc1bfffffffc00000

def z486 : W := mkw 0x00002001009704a8 0x4000004002012e09 0x0000000000070000 0x0000000000000e00

def z487 : W := mkw 0x0000040924093c19 0x0000000812481278 0x0000000000001c00 0x0200000000000038

def z488 : W := mkw 0x40205f7b64093f1b 0x048040bef6c8127e 0x40001fffe0001f81 0xc280003fffc0003f

def z489 : W := mkw 0xb60c168496849284 0x016c182d092d0925 0xfe001f801f801fc1 0x3bfc003f003f003f

def z490 : W := mkw 0xdfffdbfec1280900 0x1fbfffb7fd825012 0xffffffffe3f81fff 0xebffffffffc7f03f

def z491 : W := mkw 0x69b00d681f681b03 0x24d3601ad03ed036 0x21f000781ff81fb0 0xba43e000f03ff03f

def z492 : W := mkw 0x0b4becdf6cdf7cb9 0x481697d9bed9bef9 0xf90ffc7ffc7ffc2f 0xf7f21ff8fff8fff8

def z493 : W := mkw 0x00004097000104a8 0x080000812e000209 0x0000000700000000 0x400000000e000000

def z494 : W := mkw 0x4bfbe9ff41bf0da8 0x5e97f7d3fe837e1b 0xe7f9e3ff03ff1ffa 0xebcff3c7fe07fe3f

def z495 : W := mkw 0x426881a400000000 0x0884d10348000000 0x06f0038000000050 0x000de00700000000

def z496 : W := mkw 0xdfefdffecc481801 0x1fbfdfbffd989030 0xfffffffffc781c7f 0xf3fffffffff8f038

def z497 : W := mkw 0xdfec9be480000000 0x1fbfd937c9000000 0xdff01ff800000071 0x81bfe03ff0000000

def z498 : W := mkw 0xdfeffbfec85a4819 0x1fbfdff7fd90b490 0xdfffffffe078007f 0xc1bfffffffc0f000

def z499 : W := mkw 0x49201f680c481b03 0x0492403ed0189036 0xf9001ff81c781fa1 0xb3f2003ff038f03f

def z500 : W := mkw 0x0010601b01bf0da8 0x400020c036037e1b 0xe109e07f03ff1faa 0xebc213c0fe07fe3f

def z501 : W := mkw 0x49236dff6c5b7db9 0x089246dbfed8b6fb 0xf90ffffffc7fffaf 0xf7f21ffffff8ffff

def z502 : W := mkw 0x4268c1bf00090da8 0x0884d1837e00121b 0xc7f9e3ff00001ffa 0xc38ff3c7fe00003f

def z503 : W := mkw 0x3d837e5b7e5b7e1b 0x247b06fcb6fcb6fc 0xf90ffc7ffc7ffc2f 0xf7f21ff8fff8fff8

def z504 : W := mkw 0x7db01b681b680b03 0x24fb6036d036d016 0x07f003f803f803f0 0x880fe007f007f007

def z505 : W := mkw 0x09037edfec5b7e9d 0x001206fdbfd8b6fd 0xf90ffffffc7fffaf 0xf7f21ffffff8ffff

def z506 : W := mkw 0x74201f6816081b03 0x04e8403ed02c1036 0xfe001ff81f801fc1 0xbbfc003ff03f003f

def z507 : W := mkw 0xfffffffedffedb03 0xfffffffffdbffdb6 0xffffffffffffffff 0xffffffffffffffff

def z508 : W := mkw 0x74b0172017201302 0x24e9602e402e4026 0xfef01f801f801fd1 0x3bfde03f003f003f

def z509 : W := mkw 0x0903000000000000 0x0012060000000000 0x990fe0000000002e 0x01321fc000000000

def z510 : W := mkw 0xb4041685b601b684 0x0168082d0b6c036d 0x58061f87fc00ff85 0x56b00c3f0ff801ff

def z511 : W := mkw 0x40205fff04091fab 0x0c8040bffe08123f 0x40001fff00001f81 0xc280003ffe00003f

def z512 : W := mkw 0x4278e1bf01bf0da8 0x4884f1c37e037e1b 0x01f9e07f007f003a 0xc003f3c0fe00fe00

def z513 : W := mkw 0x4020497240000000 0x1c804092e4800000 0x0000007800000000 0x80000000f0000000

def z514 : W := mkw 0xffffdbf6d3a48000 0xffffffb7eda74900 0xdfffffffe380007f 0xc9bfffffffc70000

def z515 : W := mkw 0xbd8720001a52c000 0xa37b0e400034a580 0xb90fe0001c7fe02e 0x35721fc00038ffc0

def z516 : W := mkw 0x09004c5b6c493c19 0x00120098b6d89278 0xf9001c7ffc781c21 0xf3f20038fff8f038

def z517 : W := mkw 0xffff9f681f681b03 0x27ffff3ed03ed036 0xfffffff81ff81fff 0xbbfffffff03ff03f

def z518 : W := mkw 0x49e3dbf6c0000000 0x1e93c7b7ed800000 0x41f1ffffe0000033 0xc083e3ffffc00000

def z519 : W := mkw 0x201024013ff7f684 0xe0402048027fefed 0x200000001fffff80 0x3e400000003fffff

def z520 : W := mkw 0xf6ec97a5b685b684 0x1fedd92f4b6d0b6d 0xfefe1f87ff87ffdd 0x7ffdfc3f0fff0fff

def z521 : W := mkw 0xbfdfe01b1bffcc08 0xe37fbfc03637ff98 0xffffe07f1ffffc7e 0xffffffc0fe3ffff8

def z522 : W := mkw 0xffffedff7ffffdb9 0xebffffdbfefffffb 0xffffffffffffffff 0xffffffffffffffff

def z523 : W := mkw 0x9484120080000000 0x1729082401000000 0x0000000000000000 0x0000000000000000

def z524 : W := mkw 0x0000000120012400 0x0000000002400248 0x000e0007e007e00c 0x44001c000fc00fc0

def z525 : W := mkw 0x09136c5b6dff7db9 0x401226d8b6dbfefb 0xf90ffc7fffffffaf 0xfff21ff8ffffffff

def z526 : W := mkw 0x960c1685a4013684 0x012c182d0b48026d 0xde0e1f87e0001fcd 0x43bc1c3f0fc0003f

def z527 : W := mkw 0xbfdffedffffffe9d 0xe37fbffdbffffffd 0xffffffffffffffff 0xffffffffffffffff

def z528 : W := mkw 0xb404000012008000 0x0168080000240100 0x180600001c00e004 0x14300c00003801c0

def z529 : W := mkw 0xdfefdffec4081b03 0x1fbfdfbffd881036 0xdfffffffe0001fff 0xc3bfffffffc0003f

def z530 : W := mkw 0xbfdfb2849bf6c000 0xe37fbf650937ed80 0xffffff87ffffe07f 0x7dffffff0fffffc0

def z531 : W := mkw 0x820f6097e097e49c 0x01041ec12fc12fc9 0x000fe007e007e00e 0x44001fc00fc00fc0

def z532 : W := mkw 0xbfdfa0091bffcda8 0xe37fbf401237ff9b 0xbfffe0001ffffffe 0x3f7fffc0003fffff

def z533 : W := mkw 0xb60c1685b685b684 0x016c182d0b6d0b6d 0x46001f87e3801fc1 0x4a8c003f0fc7003f

def z534 : W := mkw 0x4268e1b7009704a8 0x4884d1c36e012e09 0xc7f9e3ff0007007a 0xc18ff3c7fe000e00

def z535 : W := mkw 0x7db05ffedf681b03 0x3cfb60bffdbed036 0xfff01ffffff81ff1 0xfbffe03ffffff03f

def z536 : W := mkw 0x7ffbffff7fff7fbb 0x6cfff7fffefffeff 0xffffffffffffffff 0xffffffffffffffff

def z537 : W := mkw 0xf6bc17a5b7a5b786 0x25ed782f4b6f4b6f 0xfefe1f87ff87ffdd 0x7ffdfc3f0fff0fff

def z538 : W := mkw 0xc26fc1b6c0000000 0x1b84df836d800000 0xc7ffe3ffe000007e 0xc18fffc7ffc00000

def z539 : W := mkw 0x0258e09f01bf0da8 0x4804b1c13e037e1b 0x2009e00703ff1f8a 0x6a4013c00e07fe3f

def z540 : W := mkw 0xdfefdff7e4013400 0x1fbfdfbfefc80268 0xfffffffffc07fc7f 0xf7fffffffff80ff8

def z541 : W := mkw 0xdfef9be4c0000000 0x1fbfdf37c9800000 0x1ef61f80e0000055 0x003dec3f01c00000

def z542 : W := mkw 0xbfdfac407ff6f011 0xe37fbf5880ffede0 0xbffffc00ffffe07f 0x3d7ffff801ffffc0

def z543 : W := mkw 0xbfdc80001be48000 0xe37fb9000037c900 0xbff000001ff80070 0x397fe000003ff000

def z544 : W := mkw 0x824fe097c09704a8 0x5b049fc12f812e09 0x000fe007e007000e 0x40001fc00fc00e00

def z545 : W := mkw 0xbf8f1ec5f685b684 0x177f1e3d8bed0b6d 0xfe0e1f87ff87ffcd 0x7ffc1c3f0fff0fff

def z546 : W := mkw 0x820c008480848084 0x0104180109010901 0x0000000000000000 0x0000000000000000

def z547 : W := mkw 0xffffff7b7fffff1b 0xe7fffffef6fffffe 0xffffffffffffffff 0xffffffffffffffff

def z548 : W := mkw 0x0000485240000000 0x00000090a4800000 0x40001c7fe0000001 0xc0800038ffc00000

def z549 : W := mkw 0x76f893a413a403a2 0x6cedf12748274807 0x06f00380038003d0 0x080de00700070007

def z550 : W := mkw 0xbfdf800013a48000 0xe37fbf0000274900 0x9fffe0000380007e 0x093fffc000070000

def z551 : W := mkw 0x0003601b601b6c18 0x000006c036c036d8 0xe10fe07fe07ffc2e 0xe7c21fc0ffc0fff8

def z552 : W := mkw 0x9d871e40ec407011 0x173b0e3c81d880e0 0x18061c00fc00e005 0x14300c3801f801c0

def z553 : W := mkw 0x960c128480000000 0x012c182509000000 0x0600038000000040 0x000c000700000000

def z554 : W := mkw 0xb60c368dbedffe9d 0x016c186d1b7dbffd 0xfe0e1f87ffffffcd 0x7ffc1c3f0fffffff

def z555 : W := mkw 0x3400000012000000 0x0068000000240000 0xbe0000001f800040 0x397c0000003f0000

def z556 : W := mkw 0x0000040804081b03 0x0000000810081036 0x0000000000001f80 0x020000000000003f

def z557 : W := mkw 0x7ff89fec1fec1ba3 0x6cfff13fd83fd837 0xfff01ff81ff81ff1 0xbbffe03ff03ff03f

def z558 : W := mkw 0xbd077e5bfe5bfe1d 0x017a0efcb7fcb7fc 0xf90ffc7ffc7ffc2f 0xf7f21ff8fff8fff8

def z559 : W := mkw 0xc27fe1bf01bfcda8 0xcb84ffc37e037f9b 0xe7ffe3ff03fffffe 0xefcfffc7fe07ffff

def z560 : W := mkw 0x000024092c5b7c19 0x000000481258b6f8 0xf80e1c07fc7ffc0d 0x77f01c380ff8fff8

def z561 : W := mkw 0xb60c1285b285a684 0x016c18250b650b4d 0x060e0387e387e3cc 0x4c0c1c070fc70fc7

def z562 : W := mkw 0x0003641364137418 0x000006c826c826e8 0xf80ffc07fc07fc0f 0x77f01ff80ff80ff8

def z563 : W := mkw 0x4268e1bf009f0da8 0x4884d1c37e013e1b 0x4009e3ff00071f8a 0xc28013c7fe000e3f

def z564 : W := mkw 0xb60c1684b600b204 0x016c182d096c0164 0xde0e1f87fc00e04d 0x55bc1c3f0ff801c0

def z565 : W := mkw 0x5da05bf6c0000000 0x1cbb40b7ed800000 0xdff01fffe0000071 0xc1bfe03fffc00000

def z566 : W := mkw 0x29136c5b7ffffc19 0xe05226d8b6fffff8 0xf90ffc7ffffffc2f 0xfff21ff8fffffff8

def z567 : W := mkw 0x4278fbffc1bf0da8 0x5c84f1f7ff837e1b 0xe7f9ffffe3ff1ffb 0xebcff3ffffc7fe3f

def z568 : W := mkw 0x8b4fa00008d6c000 0xc3169f400011ad80 0xb90fe0001c7fe02e 0x35721fc00038ffc0

def z569 : W := mkw 0x3d900c481f681801 0x207b2018903ed030 0xfff01c781ff81c71 0xbbffe038f03ff038

def z570 : W := mkw 0x820c1685a485b684 0x0104182d0b490b6d 0x400e1f87e007ff8d 0x46801c3f0fc00fff

def z571 : W := mkw 0x8b4fecdfec5b7c19 0x1b169fd9bfd8b6f8 0xf90ffc7ffc7ffc2f 0xf7f21ff8fff8fff8

def z572 : W := mkw 0xbfdf80001be4c000 0xe37fbf000037c980 0x1ef600001f80e054 0x1c3dec00003f01c0

def z573 : W := mkw 0xdffffbf6c1b60000 0x5fbffff7ed836c00 0xffffffffe3ff007f 0xe9ffffffffc7fe00

def z574 : W := mkw 0x1d801a4000000000 0x043b003480000000 0x18001c0000000001 0x0030003800000000

def z575 : W := mkw 0x49f3e13a097a4928 0xea93e7c27412f492 0x01f1e07800780032 0x8003e3c0f000f000

def z576 : W := mkw 0x0043c01240000000 0x1a00878024800000 0x0001e00000000002 0x000003c000000000

def z577 : W := mkw 0x960c1285a085a484 0x012c18250b410b49 0xde0e1f87e007e04d 0x45bc1c3f0fc00fc0

def z578 : W := mkw 0x80040000a000a004 0x0100080001400140 0x00060000e000e004 0x04000c0001c001c0

def z579 : W := mkw 0x7db01f681f681b03 0x24fb603ed03ed036 0x19f01c781c780031 0x9033e038f038f000

def z580 : W := mkw 0x4bf8e9ff09ff0dab 0x6c97f1d3fe13fe1b 0xe7f9e3ff03ff1ffa 0xebcff3c7fe07fe3f

def z581 : W := mkw 0x0003601240124018 0x000006c024802480 0x0001e00000000002 0x000003c000000000

def z582 : W := mkw 0x3d901e401f601203 0x247b203c803ec024 0xbff01c001ff80071 0x397fe038003ff000

def z583 : W := mkw 0xdfffdbfec9680903 0x3fbfffb7fd92d012 0xdfffffffe078007f 0xc1bfffffffc0f000

def z584 : W := mkw 0x00000c4804081801 0x0000001890081030 0x40001c7800001c01 0x82800038f0000038

def z585 : W := mkw 0xbfdfa4093ffffc19 0xe37fbf48127ffff8 0xbfffe0001ffffc7e 0x3f7fffc0003ffff8

def z586 : W := mkw 0x0983084040000000 0x1613061080800000 0x0000000000000000 0x0000000000000000

def z587 : W := mkw 0x02081685a4853684 0x0004102d0b490a6d 0xe6081f87e3871fc9 0x6bcc103f0fc70e3f

def z588 : W := mkw 0x0903601368536418 0x001206c026d0a6c8 0xb90fe007fc7fe02e 0x75721fc00ff8ffc0

def z589 : W := mkw 0xb60c5edff68dbe9d 0x016c18bdbfed1b7d 0xfe0e1fffff87ffcd 0xfffc1c3fffff0fff

def z590 : W := mkw 0xbf8f00001ac4c000 0xa37f1e0000358980 0xbe0e00001f87e04c 0x3d7c1c00003f0fc0

def z591 : W := mkw 0x09000c492c493c01 0x0012001892589278 0xf90e1c7ffc7ffc2d 0xf7f21c38fff8fff8

def z592 : W := mkw 0xbd871600be40f204 0xa37b0e2c017c81e4 0x18061c00fc00e005 0x14300c3801f801c0

def z593 : W := mkw 0xbfcf800012848000 0x037f9f0000250900 0xbfffe0001f87e07e 0x3d7fffc0003f0fc0

def z594 : W := mkw 0x2010000013200302 0x2040200000264006 0x0000000003800380 0x0800000000070007

def z595 : W := mkw 0xb60c128492848284 0x016c182509250905 0xde0e1f87e38003cd 0x49bc1c3f0fc70007

def z596 : W := mkw 0xdfefc97240000000 0x1fbfdf92e4800000 0x9fffe0780000007e 0x813fffc0f0000000

def z597 : W := mkw 0x20001685b685b684 0x0040002d0b6d0b6d 0x60001f87ff87ff81 0x7ec0003f0fff0fff

def z598 : W := mkw 0x0258800001a40000 0x4004b10000034800 0x06f0000003800050 0x080de00000070000

def z599 : W := mkw 0xd6ec93a480000000 0x1fadd92749000000 0xdefe1f87e000005d 0x41bdfc3f0fc00000

def z600 : W := mkw 0x6278e5bf1fff1fab 0x68c4f1cb7e3ffe3f 0xe7f9e3ff1fff1ffa 0xfbcff3c7fe3ffe3f

def z601 : W := mkw 0x49b01f680d681b03 0x2493603ed01ad036 0x41f01ff800781fb1 0x8283e03ff000f03f

def z602 : W := mkw 0x9f8f1ac4c0000000 0x173f1e3589800000 0xde0e1f87e000004d 0x41bc1c3f0fc00000

def z603 : W := mkw 0x3d936c5b7f7b7c19 0x207b26d8b6fef6f8 0xfffffc7ffffffc7f 0xfffffff8fffffff8

def z604 : W := mkw 0xd6fcf3bf81bf0da8 0x5fadf9e77f037e1b 0xe7f9e3ff03ff1ffa 0xebcff3c7fe07fe3f

def z605 : W := mkw 0x820c0085a085a484 0x010418010b410b49 0xe60e0387e387ffcc 0x6fcc1c070fc70fff

def z606 : W := mkw 0x5da01f6804081b03 0x04bb403ed0081036 0xdff01ff800001ff1 0x83bfe03ff000003f

def z607 : W := mkw 0xb60f7697f697f69c 0x016c1eed2fed2fed 0xfe0fff87ff87ffcf 0x7ffc1fff0fff0fff

def z608 : W := mkw 0xdfefdbf7e085a484 0x1fbfdfb7efc10b49 0xdfffffffe007e07f 0xc5bfffffffc00fc0

def z609 : W := mkw 0x1d80000000000000 0x003b000000000000 0x9ff0000000000070 0x013fe00000000000

def z610 : W := mkw 0xb60c1685b685b684 0x016c182d0b6d0b6d 0x260003801f87ffc0 0x3e4c0007003f0fff

def z611 : W := mkw 0x964fd296c0000000 0x1b2c9fa52d800000 0xde0fff87e000004f 0x41bc1fff0fc00000

def z612 : W := mkw 0xc26fdbf6c0000000 0x1f84dfb7ed800000 0x400fffffe000000f 0xc0801fffffc00000

def z613 : W := mkw 0xf6fc93a493200302 0x3fedf92749264006 0x06f00380038003d0 0x080de00700070007

def z614 : W := mkw 0x0010200009724000 0xe00020400012e480 0x0000000000780000 0x000000000000f000

def z615 : W := mkw 0x4bebc9f640000000 0x1e97d793ec800000 0xc7f9e3ff0000007a 0xc18ff3c7fe000000

def z616 : W := mkw 0x3d901e481f681b03 0x247b203c903ed036 0x38001c001ff81f81 0x3a700038003ff03f

def z617 : W := mkw 0x0903485240000000 0x00120690a4800000 0x0101e07800000022 0x800203c0f0000000

def z618 : W := mkw 0x4278a1ad01bf0da8 0x4884f1435a037e1b 0x26f0038003ff1fd0 0x2a4de0070007fe3f

def z619 : W := mkw 0x00002009001b0c08 0x0000004012003618 0x20000000007f1c00 0x224000000000fe38

def z620 : W := mkw 0x0903084048404011 0x0012061080908080 0x0000000000000000 0x0000000000000000

def z621 : W := mkw 0x09036c5a6c5a7819 0x001206d8b4d8b4f0 0x1907fc78fc78e027 0x94320ff8f1f8f1c0

def z622 : W := mkw 0xbfcf9685b685b684 0x037f9f2d0b6d0b6d 0xffffff87ff87ffff 0x7fffffff0fff0fff

def z623 : W := mkw 0xdfffffffedff7db9 0x5fbfffffffdbfefb 0xffffffffffffffff 0xffffffffffffffff

def z624 : W := mkw 0x09000c400c401001 0x0012001880188020 0x18001c001c000001 0x1030003800380000

def z625 : W := mkw 0x4b7be1bf09ff4da8 0x4896f7c37e13fe9b 0xffffe3ff1ffffffe 0xffffffc7fe3fffff

def z626 : W := mkw 0x00000085a0012484 0x000000010b400249 0x00000007e0000000 0x400000000fc00000

def z627 : W := mkw 0x422841bf008d0da8 0x088450837e011a1b 0xe60803ff03871fc8 0xebcc1007fe070e3f

def z628 : W := mkw 0x7db01f693f693f03 0x24fb603ed27ed27e 0xfffe1ffffffffffd 0xfffffc3fffffffff

def z629 : W := mkw 0xbfdfb600bff6f204 0xe37fbf6c017fede4 0xbffffc00ffffe07f 0x3d7ffff801ffffc0

def z630 : W := mkw 0x00001a40c0000000 0x1400003481800000 0x00001c00e0000001 0x0000003801c00000

def z631 : W := mkw 0x4020096800080903 0x04804012d0001012 0x0000007800000000 0x80000000f0000000

def z632 : W := mkw 0x090324092c5b7c19 0x001206481258b6f8 0xb90fe0001c7ffc2e 0x37721fc00038fff8

def z633 : W := mkw 0x0000000100850480 0x0000000002010a09 0x2000000003871f80 0x2a40000000070e3f

def z634 : W := mkw 0x9d877e5bec5b7c19 0x173b0efcb7d8b6f8 0xf90ffc7ffc7ffc2f 0xf7f21ff8fff8fff8

def z635 : W := mkw 0x40201b6000000000 0x04804036c0000000 0x40001ff800000001 0x8080003ff0000000

def z636 : W := mkw 0x5da37f7b6c5b7c19 0x04bb46fef6d8b6f8 0xfffffffffc7ffc7f 0xf7fffffffff8fff8

def z637 : W := mkw 0xffffffffdfff1fab 0x7fffffffffbffe3f 0xffffffffffff1fff 0xfbfffffffffffe3f

def z638 : W := mkw 0x0000000900090da8 0x000000001200121b 0x0000000000001f80 0x020000000000003f

def z639 : W := mkw 0xb64fa0001296c000 0xc36c9f4000252d80 0xbe0fe0001f87e04e 0x3d7c1fc0003f0fc0

def z640 : W := mkw 0xbfdfe8525bf6c000 0xe37fbfd0a4b7ed80 0xfffffc7fffffe07f 0xfdfffff8ffffffc0

def z641 : W := mkw 0x49f3e97249724000 0xfe93e7d2e492e480 0x01f1e07800780032 0x8003e3c0f000f000

def z642 : W := mkw 0xffffffff1fffdfab 0xeffffffffe3fffbf 0xffffffff1fffffff 0xfffffffffe3fffff

def z643 : W := mkw 0x427be1bf61bf6db8 0x4884f7c37ec37edb 0xe7ffe3ffe3fffffe 0xefcfffc7ffc7ffff

def z644 : W := mkw 0x7da01f601e401203 0x24fb403ec03c8024 0xdff01ff81c000071 0x91bfe03ff0380000

def z645 : W := mkw 0xdffffbf6c9724000 0xffbffff7ed92e480 0xdfffffffe078007f 0xc1bfffffffc0f000

def z646 : W := mkw 0x4268c1b700850480 0x0884d1836e010a09 0xe7f9e3ff03871ffa 0xebcff3c7fe070e3f

def z647 : W := mkw 0x402013a480000000 0x1c80402749000000 0x0000038000000000 0x0000000700000000

def z648 : W := mkw 0x220804853685b684 0x004410090a6d0b6d 0xe60803871f87ffc8 0x7fcc10070e3f0fff

def z649 : W := mkw 0x7df0ff7a1f7a1b2b 0x6cfbe1fef43ef436 0xfff1fff81ff81ff3 0xbbffe3fff03ff03f

def z650 : W := mkw 0x60301f681f681b03 0x24c0603ed03ed036 0x60001ff81ff81f81 0xbac0003ff03ff03f

def z651 : W := mkw 0x7db05f7b7f693f1b 0x24fb60bef6fed27e 0xfff01ffffff81ff1 0xfbffe03ffffff03f

def z652 : W := mkw 0x4268e1bf001b0c08 0x0884d1c37e003618 0xe7f9e3ff007f1c7a 0xe3cff3c7fe00fe38

def z653 : W := mkw 0x00001e4004001203 0x0400003c80080024 0x00001c0000000001 0x0000003800000000

def z654 : W := mkw 0xbdd7a0001b72c000 0xe37baf400036e580 0x19f7e0001c78e036 0x1433efc00038f1c0

def z655 : W := mkw 0x0258e01b01bf0c08 0x4004b1c036037e18 0xe7f9e07f03ff1c7a 0xebcff3c0fe07fe38

def z656 : W := mkw 0x0000008500010480 0x000000010a000209 0x4000038700001f80 0x428000070e00003f

def z657 : W := mkw 0x09036c5a4c5a5819 0x001206d8b498b4b0 0xf901fc781c781c23 0xb3f203f8f038f038

def z658 : W := mkw 0xa25fa0001bf6c000 0xe344bf400037ed80 0x200fe0001fffe00e 0x3c401fc0003fffc0

def z659 : W := mkw 0xb60c04013685b400 0x016c1808026d0b68 0xfe0e1c07ff87fc4d 0x7ffc1c380fff0ff8

def z660 : W := mkw 0x8b0f6cdfecdffc9d 0x01161ed9bfd9bff9 0xf90ffc7ffc7ffc2f 0xf7f21ff8fff8fff8

def z661 : W := mkw 0x7da01f6016001200 0x04fb403ec02c0024 0xfff01ff81f801ff1 0xbbffe03ff03f003f

def z662 : W := mkw 0x4b7be9ff49ff4db9 0x4896f7d3fe93fe9b 0xe7f9e3ff03ff1ffa 0xebcff3c7fe07fe3f

def z663 : W := mkw 0xb64fb685b697f684 0xc36c9f6d0b6d2fed 0xfe0fff87ff87ffcf 0x7ffc1fff0fff0fff

def z664 : W := mkw 0x0208008400840080 0x0004100108010801 0x06000380038003c0 0x080c000700070007

def z665 : W := mkw 0xb60c128492848284 0x016c182509250905 0xbe0e03801f87e3cc 0x3d7c1c07003f0fc7

def z666 : W := mkw 0x3608168516851680 0x006c102d0a2d0a2d 0xfe081f871f871fc9 0x7bfc103f0e3f0e3f

def z667 : W := mkw 0xb6dc928493a48284 0xe36db92509274905 0x06f00380038003d0 0x080de00700070007

def z668 : W := mkw 0x0003200000124000 0x0000064000002480 0x000fe0000007e00e 0x04001fc000000fc0

def z669 : W := mkw 0x9f0f7edfec5b7c19 0x013e1efdbfd8b6f8 0xff0ffffffc7ffc6f 0xf7fe1ffffff8fff8

def z670 : W := mkw 0x0000040124013400 0x0000000802480268 0x40001c07e0001c01 0x428000380fc00038

def z671 : W := mkw 0xbfdf80001b600000 0x237fbf000036c000 0xbfffe0001ff8007e 0x397fffc0003ff000

def z672 : W := mkw 0x49235bf6c0000000 0x1c9246b7ed800000 0xd90fffffe000002f 0xc1b21fffffc00000

def z673 : W := mkw 0x0903685b485b4c19 0x001206d0b690b698 0xe109e07f007f1c2a 0xe3c213c0fe00fe38

def z674 : W := mkw 0x49f3c97a49680903 0x3e93e792f492d012 0x01f1e07800780032 0x8003e3c0f000f000

def z675 : W := mkw 0x00006c5b6c5b7c19 0x000000d8b6d8b6f8 0x60001c7ffc7ffc01 0xf6c00038fff8fff8

def z676 : W := mkw 0x09006c5b0c5b1c09 0x001200d8b618b638 0xf909fc7f1c7f1c2b 0xf3f213f8fe38fe38

def z677 : W := mkw 0xffffe9725bf6c000 0xffffffd2e4b7ed80 0xbfffe0781fffe07e 0xbd7fffc0f03fffc0

def z678 : W := mkw 0x0000128480000000 0x0000002509000000 0x40001f87e0000001 0x4080003f0fc00000

def z679 : W := mkw 0x3d001e481e481a01 0x007a003c903c9034 0xff001ff81ff81fe1 0xbbfe003ff03ff03f

def z680 : W := mkw 0x49f3e97a413a0928 0x5e93e7d2f4827412 0x01f1e07800780032 0x8003e3c0f000f000

def z681 : W := mkw 0xbf0c1ecdbecdbe85 0x017e183d9b7d9b7d 0xff0e1fffffffffed 0xfffe1c3fffffffff

def z682 : W := mkw 0xdfefdbf7c0850480 0x1fbfdfb7ef810a09 0xffffffffe3871fff 0xebffffffffc70e3f

def z683 : W := mkw 0xbfdfa0001bf6c000 0xe37fbf400037ed80 0x07f1e00003f80072 0x080fe3c00007f000

def z684 : W := mkw 0x200004001e401203 0x20400008003c8024 0x000000001c000000 0x1000000000380000

def z685 : W := mkw 0xfffffff7fff7f684 0xffffffffefffefed 0xffffffffffffffff 0xffffffffffffffff

def z686 : W := mkw 0xffeffffffedffe9d 0x1fffdffffffdbffd 0xffffffffffffffff 0xffffffffffffffff

def z687 : W := mkw 0xb64fd697f685b684 0x1b6c9fad2fed0b6d 0xfe0fff87ff87ffcf 0x7ffc1fff0fff0fff

def z688 : W := mkw 0xd6ecd3b680000000 0x1fadd9a76d000000 0xc7f9e3ff0000007a 0xc18ff3c7fe000000

def z689 : W := mkw 0xbf0f3685bed7f684 0x017e1e6d0b7dafed 0xff0fff87ffffffef 0x7ffe1fff0fffffff

def z690 : W := mkw 0xdfeffbf7e0136418 0x1fbfdff7efc026c8 0xdfffffffe007e07f 0xc5bfffffffc00fc0

def z691 : W := mkw 0xd6ecdbf6c0000000 0x1fadd9b7ed800000 0x46f01fffe0000051 0xc08de03fffc00000

def z692 : W := mkw 0xdfef93a480000000 0x1fbfdf2749000000 0x9fffe3800000007e 0x013fffc700000000

def z693 : W := mkw 0x0b5bec5b6dff7c19 0x4016b7d8b6dbfef8 0xfffffc7ffffffc7f 0xfffffff8fffffff8

def z694 : W := mkw 0x5ff8fbff01bf0da8 0x4cbff1f7fe037e1b 0xfff9ffff03ff1ffb 0xebfff3fffe07fe3f

def z695 : W := mkw 0xb484000012008000 0xa369080000240100 0x0000000000000000 0x0000000000000000

def z696 : W := mkw 0xf67cf3bf93bf8fac 0x49ecf9e77f277f1f 0xe7f9e3ff03ff1ffa 0xebcff3c7fe07fe3f

def z697 : W := mkw 0x40205bffc0090da8 0x1c8040b7ff80121b 0x40001fffe0001f81 0xc280003fffc0003f

def z698 : W := mkw 0x49237fffec5b7c19 0x1c9246ffffd8b6f8 0xf90ffffffc7ffc2f 0xf7f21ffffff8fff8

def z699 : W := mkw 0x29100c481f681b03 0x20522018903ed036 0xf9001c781ff81fa1 0xbbf20038f03ff03f

def z700 : W := mkw 0x3d037e5b7e5b7e19 0x007a06fcb6fcb6fc 0xff0fffffffffffef 0xfffe1fffffffffff

def z701 : W := mkw 0x9fcfa0000096c000 0xc33f9f4000012d80 0x9fffe0000007e07e 0x053fffc000000fc0

def z702 : W := mkw 0xf62c5ff7f685b684 0x1dec58bfefed0b6d 0xfe0e1fffff87ffcd 0xfffc1c3fffff0fff

def z703 : W := mkw 0xffffe13a1bfec928 0xebffffc27437fd92 0xbfffe0781fffe07e 0xbd7fffc0f03fffc0

def z704 : W := mkw 0x0903685a485a4819 0x001206d0b490b490 0xd90ffc7fe078002f 0xc1b21ff8ffc0f000

def z705 : W := mkw 0x0000200000120000 0x0000004000002400 0xa109e000007f002a 0x214213c00000fe00

def z706 : W := mkw 0x7df3bf681f7a5b03 0xe6fbe77ed03ef4b6 0xfff1fff81ff81ff3 0xbbffe3fff03ff03f

def z707 : W := mkw 0xbd871e40fe40f215 0xa37b0e3c81fc81e4 0x18061c00fc00e005 0x14300c3801f801c0

def z708 : W := mkw 0xfda741bf1a49cda8 0xabfb4e837e34939b 0x580603ff1c00ff84 0xd6b00c07fe3801ff

def z709 : W := mkw 0x603001281b680900 0x20c060025036d012 0xe7f003f81ff81ff0 0xbbcfe007f03ff03f

def z710 : W := mkw 0x40301b6801280900 0x04806036d0025012 0xe7f01ff803f81ff1 0xabcfe03ff007f03f

def z711 : W := mkw 0x49330d686d687911 0x0092661ad0dad0f2 0xfff61ff8fff8fff5 0xbfffec3ff1fff1ff

def z712 : W := mkw 0x001024092d7b7d1b 0x20002048125af6fa 0x200000001c7ffc00 0x364000000038fff8

def z713 : W := mkw 0x3fc8fed71ed716ab 0x6c7f91fdae3dae2d 0x1809fc071c07000b 0x503013f80e380e00

def z714 : W := mkw 0xf474f73ab73abb2c 0x49e8e9ee756e7576 0x19f7fc78fc78e037 0x9433eff8f1f8f1c0

def z715 : W := mkw 0x40204dff64093c19 0x0880409bfec81278 0x40001fffe0001c01 0xc280003fffc00038

def z716 : W := mkw 0x69e3cd737685b684 0x1ed3c79ae6ed0b6d 0x21f1e0781f87ffb2 0xbe43e3c0f03f0fff

def z717 : W := mkw 0x74b373337333671a 0x24e966e666e666ce 0x06ffe387e387e3de 0x4c0dffc70fc70fc7

def z718 : W := mkw 0xfdb71f68ff687b13 0x37fb6e3ed1fed0f6 0xfff61ff8fff8fff5 0xbfffec3ff1fff1ff

def z719 : W := mkw 0x49b01f680d681b03 0x2493603ed01ad036 0xe7f01ff803f81ff1 0xabcfe03ff007f03f

def z720 : W := mkw 0xd66cdbf6c0000000 0x1dacd9b7ed800000 0xdfffffffe000007f 0xc1bfffffffc00000

def z721 : W := mkw 0x4070e1bf013b0da8 0x4880e1c37e02761b 0xe7f1e3ff03f81ff2 0xebcfe3c7fe07f03f

def z722 : W := mkw 0x4070c13a01280900 0x0880e18274025012 0xe7f1e3f803f81ff2 0xabcfe3c7f007f03f

def z723 : W := mkw 0x4278e1be01be09a8 0x4884f1c37c037c13 0xe7f1e3f803f81ff2 0xabcfe3c7f007f03f

def z724 : W := mkw 0x4278c1be01ac09a0 0x4884f1837c035813 0xe7f9e3ff03f81ffa 0xebcff3c7fe07f03f

def z725 : W := mkw 0xb64cf697b697b6ac 0x496c99ed2f6d2f6d 0x180ffc07fc07e00f 0x54301ff80ff80fc0

def z726 : W := mkw 0x824fe097a097e4ac 0xcb049fc12f412fc9 0x000fe007e007e00e 0x44001fc00fc00fc0

def z727 : W := mkw 0xffefdbf6d2008000 0x1fffdfb7eda40100 0xdffffffffc00e07f 0xd5bffffffff801c0

def z728 : W := mkw 0xffefdbf6d2000000 0x1fffdfb7eda40000 0xffffffffff80007f 0xf9ffffffffff0000

def z729 : W := mkw 0x4278e1bf01bf0da8 0x4884f1c37e037e1b 0x47f1e3ff03f81ff2 0xca8fe3c7fe07f03f

def z730 : W := mkw 0x4268c9f640000000 0x0884d193ec800000 0xc7f9ffffe000007b 0xc18ff3ffffc00000

def z731 : W := mkw 0xdfefd3b680000000 0x0bbfdfa76d000000 0xdfffffffe000007f 0xc1bfffffffc00000

def z732 : W := mkw 0xfdb701281b68c900 0xa3fb6e025036d192 0xfff603f81ff8fff4 0xbfffec07f03ff1ff

def z733 : W := mkw 0xdfefdbf6c0000000 0x1fbfdfb7ed800000 0x19fffc7fe000003f 0xc033fff8ffc00000

def z734 : W := mkw 0xb60c128592858480 0x016c18250b250b09 0xfe0e1f87ff87ffcd 0x7ffc1c3f0fff0fff

def z735 : W := mkw 0xffefdbf6d2008204 0x1fffdfb7eda40104 0xdfffffffe000007f 0xc1bfffffffc00000

def z736 : W := mkw 0xc27ce1bf81bf0da8 0x5b84f9c37f037e1b 0xe7f9e3ff03ff1ffa 0xebcff3c7fe07fe3f

def z737 : W := mkw 0xa25fc49edf681b03 0x3b44bf893dbed036 0x200fe007fff81f8e 0x7a401fc00ffff03f

def z738 : W := mkw 0x09036c5b6c5b7c19 0x001206d8b6d8b6f8 0x190ffc7ffc7fe02f 0xd4321ff8fff8ffc0

def z739 : W := mkw 0xfdb41f689f681b03 0x37fb683ed13ed036 0xfff01ff81ff81ff1 0xbbffe03ff03ff03f

def z740 : W := mkw 0xbfdfb2001bf6c200 0xe37fbf640037ed84 0xbfffe3801fffe3fe 0x3d7fffc7003fffc7

def z741 : W := mkw 0x49e3c97240000000 0x1e93c792e4800000 0x41f1fc7fe0000033 0xc083e3f8ffc00000

def z742 : W := mkw 0x60307bf6dbf6c000 0xfcc060f7edb7ed80 0x60001fffffffe001 0xfcc0003fffffffc0

def z743 : W := mkw 0xbfdfa0001b724000 0x237fbf400036e480 0xbfffe0001fffe07e 0x3d7fffc0003fffc0

def z744 : W := mkw 0xb64c9685b685b684 0x1b6c992d0b6d0b6d 0xfe0e1f87ff87ffcd 0x7ffc1c3f0fff0fff

def z745 : W := mkw 0x024be097009744a8 0x480497c12e012e89 0x000fe0070007e00e 0x44001fc00e000fc0

def z746 : W := mkw 0xb4041685b685b684 0x0168082d0b6d0b6d 0x78061f87ff87ff85 0x7ef00c3f0fff0fff

def z747 : W := mkw 0x09d3b685ad737684 0xe213a76d0b5ae6ed 0x41f1ff87e0781fb3 0x4283e3ff0fc0f03f

def z748 : W := mkw 0x09036c5a4c5a5801 0x001206d8b498b4b0 0xf90ffc7ffc7ffc2f 0xf7f21ff8fff8fff8

def z749 : W := mkw 0x7db01f681f681b03 0x24fb603ed03ed036 0xfffe1ff81ffffffd 0xbffffc3ff03fffff

def z750 : W := mkw 0x7da01f681e481a01 0x04fb403ed03c9034 0xfff01ff81ff81ff1 0xbbffe03ff03ff03f

def z751 : W := mkw 0xcbbc09eda9edad87 0x25977813db53db5b 0x01fe007fe07fe03c 0xc403fc00ffc0ffc0

def z752 : W := mkw 0x49b0012809680900 0x209360025012d012 0xe7f003f803f81ff0 0xabcfe007f007f03f

def z753 : W := mkw 0xdfefdbf6c8404011 0x1fbfdfb7ed908080 0xdfffffffe000007f 0xc1bfffffffc00000

def z754 : W := mkw 0x09036c5b6c5b7db9 0x001206d8b6d8b6fb 0xf90ffc7ffc7fffaf 0xf7f21ff8fff8ffff

def z755 : W := mkw 0x0248e0972097a4ac 0x480491c12e412f49 0x0009e0070007e00a 0x440013c00e000fc0

def z756 : W := mkw 0xbfdfa8405bf6c000 0xe37fbf5080b7ed80 0xbffffc00ffffe07f 0x3d7ffff801ffffc0

def z757 : W := mkw 0x4923497240000000 0x00924692e4800000 0xdfffffffe000007f 0xc1bfffffffc00000

def z758 : W := mkw 0xd6ecb7adac5b7c19 0x1fadd96f5b58b6f8 0x26f003801c7ffc50 0x364de0070038fff8

def z759 : W := mkw 0x3fd8a0001bf6c000 0xe07fb1400037ed80 0xbff9e0001fffe07a 0x3d7ff3c0003fffc0

def z760 : W := mkw 0xb64c9685b685b6a4 0x496c992d0b6d0b6d 0xfe0e1f87ff87ffcd 0x7ffc1c3f0fff0fff

def z761 : W := mkw 0xb65ca0001bf6c000 0xe16cb9400037ed80 0xbfffe0001fffe07e 0x3d7fffc0003fffc0

def z762 : W := mkw 0x3fdba0001bf64000 0x607fb7400037ec80 0xbfffe0001fffe07e 0x3d7fffc0003fffc0

def z763 : W := mkw 0xcbefc9f6c0000000 0x1f97df93ed800000 0xd9fffc7fe000003f 0xc1b3fff8ffc00000

def z764 : W := mkw 0xbf0f7adedadeca9d 0x017e1ef5bdb5bd95 0x0701e3f803f803e2 0x880e03c7f007f007

def z765 : W := mkw 0xfdb41f681f689b03 0x25fb683ed03ed136 0xfff61ff81ff8fff5 0xbfffec3ff03ff1ff

def z766 : W := mkw 0x0913200009724000 0x001226400012e480 0xbfffe0001fffe07e 0x3d7fffc0003fffc0

def z767 : W := mkw 0xdfefdbf6c0000000 0x1fbfdfb7ed800000 0xffffffffe3801fff 0xebffffffffc7003f

def z768 : W := mkw 0x4070e13b013b0d28 0x4880e1c27602761a 0xe7f9e3ff03ff1ffa 0xebcff3c7fe07fe3f

def z769 : W := mkw 0x7db01f681f68db03 0xa4fb603ed03ed1b6 0xfff01ff81ff8fff1 0xbfffe03ff03ff1ff

def z770 : W := mkw 0x6030052817281b00 0x00c0600a502e5036 0xe7f003f81ff81ff0 0xbbcfe007f03ff03f

def z771 : W := mkw 0x4278e13a01be0928 0x4884f1c274037c12 0xe7f9e3f803ff1ffa 0xabcff3c7f007fe3f

def z772 : W := mkw 0x7db01f601f601200 0x24fb603ec03ec024 0xfff01ff81ff81ff1 0xbbffe03ff03ff03f

def z773 : W := mkw 0x4268d3b680000000 0x0884d1a76d000000 0xc7f9ffffe000007b 0xc18ff3ffffc00000

def z774 : W := mkw 0x3d831e405e401203 0x367b063c80bc8024 0x18001c001c000001 0x1030003800380000

def z775 : W := mkw 0x49f3e97a497a491b 0xe693e7d2f492f492 0x01f1e07800780032 0x8003e3c0f000f000

def z776 : W := mkw 0xffefdbf6d2848000 0x1fffdfb7eda50900 0xdfffffffe380007f 0xc9bfffffffc70000

def z777 : W := mkw 0x402045bf24093da8 0x0880408b7e48127b 0x40001fffe0001f81 0xc280003fffc0003f

def z778 : W := mkw 0xdde7dbf6c0000000 0x1fbbcfb7ed800000 0x59f7ffffe0000037 0xc0b3efffffc00000

def z779 : W := mkw 0x201024093fffff87 0xe0402048127fffff 0x200000001fffff80 0x3e400000003fffff

def z780 : W := mkw 0x4030096801280903 0x04806012d0025012 0xe7f003f803f81ff0 0xabcfe007f007f03f

def z781 : W := mkw 0x8bdfa00009f6c000 0xe317bf400013ed80 0xb9ffe0001c7fe03e 0x3573ffc00038ffc0

def z782 : W := mkw 0x001024092d7b7d39 0x40002048125af6fa 0x200000001c7ffc00 0x364000000038fff8

def z783 : W := mkw 0x024be097409704a8 0x5a0497c12e812e09 0x0009e0070007000a 0x400013c00e000e00

def z784 : W := mkw 0x824fe097e09764b8 0x5b049fc12fc12ec9 0x000fe007e007e00e 0x44001fc00fc00fc0

def z785 : W := mkw 0xb6dccc5b77adbc19 0xe36db998b6ef5b78 0x46f01c7fe3801c51 0xca8de038ffc70038

def z786 : W := mkw 0xbfdfb2009bf6c000 0xf77fbf640137ed80 0xbfffe0001fffe07e 0x3d7fffc0003fffc0

def z787 : W := mkw 0xbfdfa0849bf6c084 0xe37fbf410937ed81 0xbfffe0001fffe07e 0x3d7fffc0003fffc0

def z788 : W := mkw 0x4930096801280900 0x00926012d0025012 0xfff01ff803f81ff1 0xabffe03ff007f03f

def z789 : W := mkw 0x220804853685b684 0x004410090a6d0b6d 0xfe0e1f87ff87ffcd 0x7ffc1c3f0fff0fff

def z790 : W := mkw 0xdfefdbf6c0848084 0x1fbfdfb7ed810901 0xdfffffffe000007f 0xc1bfffffffc00000

def z791 : W := mkw 0x40204d7b64093d39 0x0880409af6c8127a 0x40001c7fe0001c01 0xc2800038ffc00038

def z792 : W := mkw 0x69300d681f681b03 0x20d2601ad03ed036 0xfff01ff81ff81ff1 0xbbffe03ff03ff03f

def z793 : W := mkw 0x3d9320001bf6c000 0xe07b26400037ed80 0xbfffe0001fffe07e 0x3d7fffc0003fffc0

def z794 : W := mkw 0x4278e1be013a0928 0x4884f1c37c027412 0xe7f9e3ff03f81ffa 0xebcff3c7fe07f03f

def z795 : W := mkw 0x5de3db7240000000 0x1ebbc7b6e4800000 0xdfffffffe000007f 0xc1bfffffffc00000

def z796 : W := mkw 0x0248e0970097c4a8 0xc80491c12e012f89 0x0009e0070007e00a 0x440013c00e000fc0

def z797 : W := mkw 0x4930096809680901 0x00926012d012d012 0xe7f003f803f81ff0 0xabcfe007f007f03f

def z798 : W := mkw 0x9d973a49c1bf0da8 0x573b2e7493837e1b 0x38061c00e3ff1f85 0x2a700c3801c7fe3f

def z799 : W := mkw 0xbfdfa0841bf6c0a0 0xeb7fbf410837ed81 0xbfffe0001fffe07e 0x3d7fffc0003fffc0

def z800 : W := mkw 0x49f3e97a497a4928 0xfe93e7d2f492f492 0x01f1e07800780032 0x8003e3c0f000f000

def z801 : W := mkw 0x7db01b6813280b02 0x24fb6036d0265016 0xfff01ff803f81ff1 0xabffe03ff007f03f

def z802 : W := mkw 0x4278e1bf01bf0da8 0x4884f1c37e037e1b 0xffffe3ff1ffffffe 0xffffffc7fe3fffff

def z803 : W := mkw 0x9fcffad7c09704a8 0x5f3f9ff5af812e09 0x180ffc07e007000f 0x40301ff80fc00e00

def z804 : W := mkw 0xbd871e40be40f207 0xa77b0e3c817c81e4 0x18061c00fc00e005 0x14300c3801f801c0

def z805 : W := mkw 0x40302128013a0900 0x0080604250027412 0xe7f9e3f803ff1ffa 0xabcff3c7f007fe3f

def z806 : W := mkw 0x4070a128013a0900 0x4080e14250027412 0xe7f1e3f803f81ff2 0xabcfe3c7f007f03f

def z807 : W := mkw 0x7db01b681b680b03 0x24fb6036d036d016 0xe7f003f803f81ff0 0xabcfe007f007f03f

def z808 : W := mkw 0x60301f681f681b03 0x24c0603ed03ed036 0xe7f01ff81ff81ff1 0xbbcfe03ff03ff03f

def z809 : W := mkw 0xc26fbf68049edb03 0xc784df7ed0093db6 0x400ffff80007ff8f 0x86801ffff0000fff

def z810 : W := mkw 0xb68c1685b685b686 0x256d182d0b6d0b6d 0xfe0e1f87ff87ffcd 0x7ffc1c3f0fff0fff

def z811 : W := mkw 0x4bebc9f640000000 0x1e97d793ec800000 0xdfffffffe000007f 0xc1bfffffffc00000

def z812 : W := mkw 0xbfdfa0849bf6c000 0xfb7fbf410937ed80 0xbfffe0001fffe07e 0x3d7fffc0003fffc0

def z813 : W := mkw 0x0003641b641b7c18 0x000006c836c836f8 0xf90ffc7ffc7ffc2f 0xf7f21ff8fff8fff8

def z814 : W := mkw 0x7db01f68bf683b07 0x24fb603ed17ed076 0xfff01ff8fff81ff1 0xbbffe03ff1fff03f

def z815 : W := mkw 0x7db01f683f68bb07 0x24fb603ed07ed176 0xfff01ff81ff8fff1 0xbfffe03ff03ff1ff

def z816 : W := mkw 0xffefdbf6d2008000 0xbfffdfb7eda40100 0xdfffffffe000007f 0xc1bfffffffc00000

def z817 : W := mkw 0xfdb71f68ff68fb17 0x25fb6e3ed1fed1f6 0xfff61ff8fff8fff5 0xbfffec3ff1fff1ff

def z818 : W := mkw 0x201024093ffffe9d 0xe0402048127ffffd 0x200000001fffff80 0x3e400000003fffff

def z819 : W := mkw 0xbfdfa0001bf6c000 0xe37fbf400037ed80 0x19ffe0001c7fe03e 0x1433ffc00038ffc0

def z820 : W := mkw 0xbdd7a0001bf6c000 0xe37baf400037ed80 0x39f7e0001fffe036 0x3c73efc0003fffc0

def z821 : W := mkw 0xd6ecd3b680000000 0x1fadd9a76d000000 0xdfffffffe000007f 0xc1bfffffffc00000

def z822 : W := mkw 0x0258a00001b60000 0x4004b14000036c00 0xbfffe0001fffe07e 0x3d7fffc0003fffc0

def z823 : W := mkw 0x2b5ba0001bf6c000 0xe056b7400037ed80 0xbfffe0001fffe07e 0x3d7fffc0003fffc0

def z824 : W := mkw 0x201024093fffff1b 0xe0402048127ffffe 0x200000001fffff80 0x3e400000003fffff

def z825 : W := mkw 0x49e3dbf6c0000000 0x1e93c7b7ed800000 0xd9ffffffe000003f 0xc1b3ffffffc00000

def z826 : W := mkw 0xddb71b68c1280900 0x17bb6e36d1825012 0xfff61ff8e3f81ff5 0xabffec3ff1c7f03f

def z827 : W := mkw 0x0248e097609724b8 0x480491c12ec12e49 0x0009e007e007000a 0x400013c00fc00e00

def z828 : W := mkw 0x0bdba00009f64000 0xe217b7400013ec80 0xbfffe0001fffe07e 0x3d7fffc0003fffc0

def z829 : W := mkw 0xbd871e40de40d203 0xb77b0e3c81bc81a4 0x18061c00fc00e005 0x14300c3801f801c0

def z830 : W := mkw 0x5430132801280900 0x00a8602650025012 0xfff01ff803f81ff1 0xabffe03ff007f03f

def z831 : W := mkw 0x001024092d7b7d19 0x00002048125af6fa 0x200000001fffff80 0x3e400000003fffff

def z832 : W := mkw 0x743017281f681b03 0x20e8602e503ed036 0xfff01ff81ff81ff1 0xbbffe03ff03ff03f

def z833 : W := mkw 0xbfdfa0849bf6c000 0xe37fbf410937ed80 0xbfffe007ffffe07e 0x7d7fffc00fffffc0

def z834 : W := mkw 0x40204d7b64093c19 0x1c80409af6c81278 0x40001c7fe0001c01 0xc2800038ffc00038

def z835 : W := mkw 0x49b0096801280900 0x04936012d0025012 0xe7f003f803f81ff0 0xabcfe007f007f03f

def z836 : W := mkw 0x4b7b8de46de471b1 0x4896f71bc8dbc8e3 0x1ef61f80ff80e3d5 0x1c3dec3f01ff01c7

def z837 : W := mkw 0xfdb41f689f689b07 0x25fb683ed13ed136 0xfff01ff81ff81ff1 0xbbffe03ff03ff03f

def z838 : W := mkw 0xd6efdbf6c0000000 0x1faddfb7ed800000 0x46ffffffe000005f 0xc08dffffffc00000

def z839 : W := mkw 0x09d3a00009724000 0xe213a7400012e480 0x21f1e0001c7fe032 0x3443e3c00038ffc0

def z840 : W := mkw 0x69b00d681f681b03 0x24d3601ad03ed036 0xe7f003f81ff81ff0 0xbbcfe007f03ff03f

def z841 : W := mkw 0x49a3497240000000 0x04934692e4800000 0xd9fffc7fe000003f 0xc1b3fff8ffc00000

def z842 : W := mkw 0x4933697a497a4919 0x009266d2f492f492 0x01f1e07800780032 0x8003e3c0f000f000

def z843 : W := mkw 0x40205fffe4093f87 0x1c8040bfffc8127f 0x40001fffe0001f81 0xc280003fffc0003f

def z844 : W := mkw 0xdfefdbf6c8400003 0x3fbfdfb7ed908000 0xdfffffffe000007f 0xc1bfffffffc00000

def z845 : W := mkw 0x3608168536853680 0x006c102d0a6d0a6d 0xfe0e1f87ff87ffcd 0x7ffc1c3f0fff0fff

def z846 : W := mkw 0x403061bf013b0da8 0x088060c37e02761b 0xe7f9e3ff03ff1ffa 0xebcff3c7fe07fe3f

def z847 : W := mkw 0xffefdbf6d2848284 0x1fffdfb7eda50905 0xffffffffff87e3ff 0xfdffffffffff0fc7

def z848 : W := mkw 0xfdb71f681f681b03 0x27fb6e3ed03ed036 0xfff61ff81ff81ff5 0xbbffec3ff03ff03f

def z849 : W := mkw 0x403005280d681901 0x0080600a501ad032 0xe7f003f81ff81ff0 0xbbcfe007f03ff03f

def z850 : W := mkw 0x09c3c85240000000 0x02138790a4800000 0xd9fffc7fe000003f 0xc1b3fff8ffc00000

def z851 : W := mkw 0xbfdfa0001bf6c000 0xe37fbf400037ed80 0xffffe3801ffffffe 0x3fffffc7003fffff

def z852 : W := mkw 0xb65fa00013b6c000 0xc36cbf4000276d80 0xbfffe0001fffe07e 0x3d7fffc0003fffc0

def z853 : W := mkw 0x7db017281f681b00 0x20fb602e503ed036 0xfff01ff81ff81ff1 0xbbffe03ff03ff03f

def z854 : W := mkw 0x7db01f68df681b03 0x34fb603ed1bed036 0xfff01ff8fff81ff1 0xbbffe03ff1fff03f

def z855 : W := mkw 0x0b4ba00008524000 0x001697400010a480 0xbfffe0001c7fe07e 0x357fffc00038ffc0

def z856 : W := mkw 0x201024093fff7fbb 0x60402048127ffeff 0x200000001fffff80 0x3e400000003fffff

def z857 : W := mkw 0x3dd3a0001b724000 0xe27ba7400036e480 0xbfffe0001fffe07e 0x3d7fffc0003fffc0

def z858 : W := mkw 0xdfefdbf6c8404000 0xbfbfdfb7ed908080 0xdfffffffe000007f 0xc1bfffffffc00000

def z859 : W := mkw 0xb6dfa0001bf6c000 0xe36dbf400037ed80 0x26ffe0001fffe05e 0x3c4dffc0003fffc0

def z860 : W := mkw 0x3d831e401e405203 0xa67b063c803c80a4 0x18001c001c000001 0x1030003800380000

def z861 : W := mkw 0x5db0012801280900 0x00bb600250025012 0xfff003f803f81ff0 0xabffe007f007f03f

def z862 : W := mkw 0xbfdfb2849bf6c284 0xe37fbf650937ed85 0xffffff87ffffe3ff 0x7dffffff0fffffc7

def z863 : W := mkw 0x7db005281f681b03 0x20fb600a503ed036 0xfff003f81ff81ff0 0xbbffe007f03ff03f

def z864 : W := mkw 0x7db00d681f681901 0x20fb601ad03ed032 0xfff01ff81ff81ff1 0xbbffe03ff03ff03f

def z865 : W := mkw 0x7db01f681f681b03 0x24fb603ed03ed036 0x27f003f81ff81ff0 0xba4fe007f03ff03f

def z866 : W := mkw 0x0000040124013400 0x0000000802480268 0xfe0e1f87ff87ffcd 0x7ffc1c3f0fff0fff

def z867 : W := mkw 0xdda75b72c0000000 0x17bb4eb6e5800000 0xdfffffffe000007f 0xc1bfffffffc00000

def z868 : W := mkw 0xbdd7a0001b72c000 0xe37baf400036e580 0xb9ffe0001c7fe03e 0x3573ffc00038ffc0

def z869 : W := mkw 0x09006c5b2c5b3c09 0x001200d8b658b678 0xf90ffc7ffc7ffc2f 0xf7f21ff8fff8fff8

def z870 : W := mkw 0x40204d7b64093d1b 0x0480409af6c8127a 0x40001c7fe0001c01 0xc2800038ffc00038

def z871 : W := mkw 0x74b0172817281b02 0x24e9602e502e5036 0xfff01ff81ff81ff1 0xbbffe03ff03ff03f

def z872 : W := mkw 0x824ce097009784a8 0xcb0499c12e012f09 0x0009e0070007000a 0x400013c00e000e00

def z873 : W := mkw 0x54b0132801280900 0x04a9602650025012 0xe7f003f803f81ff0 0xabcfe007f007f03f

def z874 : W := mkw 0x4278a1ac01be09a0 0x4884f14358037c13 0xe7f9e3f803ff1ffa 0xabcff3c7f007fe3f

def z875 : W := mkw 0x20001685b685b684 0x0040002d0b6d0b6d 0xf80e1f87ff87ff8d 0x7ff01c3f0fff0fff

def z876 : W := mkw 0x5de3dbf6c0000000 0x1ebbc7b7ed800000 0xdff1ffffe0000073 0xc1bfe3ffffc00000

def z877 : W := mkw 0xfdb41f681f689b03 0xa7fb683ed03ed136 0xfff01ff81ff81ff1 0xbbffe03ff03ff03f

def z878 : W := mkw 0x74b017281f681b03 0x24e9602e503ed036 0xe7f003f81ff81ff0 0xbbcfe007f03ff03f

def z879 : W := mkw 0xfdb71f68ff68bb07 0x37fb6e3ed1fed176 0xfff61ff8fff8fff5 0xbfffec3ff1fff1ff

def z880 : W := mkw 0xdfefdbf6c0000000 0x1fbfdfb7ed800000 0xfffffffffc07e07f 0xf5fffffffff80fc0

def z881 : W := mkw 0x40205fffe4093e9d 0x1c8040bfffc8127d 0x40001fffe0001f81 0xc280003fffc0003f

def z882 : W := mkw 0xbfdfb2001bf6c000 0xe37fbf640037ed80 0xffffff801fffe07f 0x3dffffff003fffc0

def z883 : W := mkw 0x0b4becd76cd774b9 0x481697d9aed9aee9 0x180ffc07fc07e00f 0x54301ff80ff80fc0

def z884 : W := mkw 0xbfdfa0001bf6c1a0 0xe37fbf400037ed83 0xbfffe0001fffe3fe 0x3d7fffc0003fffc7

def z885 : W := mkw 0x40205fffe4093f1b 0x1c8040bfffc8127e 0x40001fffe0001f81 0xc280003fffc0003f

def z886 : W := mkw 0x824fe097c097c4a8 0xdb049fc12f812f89 0x000fe007e007e00e 0x44001fc00fc00fc0

def z887 : W := mkw 0x3d901e481f681a01 0x207b203c903ed034 0xfff01ff81ff81ff1 0xbbffe03ff03ff03f

def z888 : W := mkw 0x7d301f681f681b01 0x00fa603ed03ed036 0xfff01ff81ff81ff1 0xbbffe03ff03ff03f

def z889 : W := mkw 0xdfefdbf6c8404000 0x1fbfdfb7ed908080 0xdffffffffc00e07f 0xd5bffffffff801c0

def z890 : W := mkw 0xbf9f20001bf6c000 0x217f3e400037ed80 0xbfffe0001fffe07e 0x3d7fffc0003fffc0

def z891 : W := mkw 0x09036c5b6c5b7e9d 0x001206d8b6d8b6fd 0xf90ffc7ffc7fffaf 0xf7f21ff8fff8ffff

def z892 : W := mkw 0xdfefdbf6c00001a0 0x1fbfdfb7ed800003 0xdfffffffe00003ff 0xc1bfffffffc00007

def z893 : W := mkw 0x001024092d7b7c19 0xe0002048125af6f8 0x200000001c7ffc00 0x364000000038fff8

def z894 : W := mkw 0x4268c1b600000000 0x0884d1836c000000 0xdfffffffe000007f 0xc1bfffffffc00000

def z895 : W := mkw 0x0903685368536418 0x001206d0a6d0a6c8 0xf90ffc7ffc7fe02f 0xf5f21ff8fff8ffc0

def z896 : W := mkw 0x4030052805281900 0x0080600a500a5032 0xfff01ff81ff81ff1 0xbbffe03ff03ff03f

def z897 : W := mkw 0xbfdfa00013b68000 0x437fbf4000276d00 0xbfffe0001fffe07e 0x3d7fffc0003fffc0

def z898 : W := mkw 0x5db01b6809680903 0x24bb6036d012d012 0xfff01ff803f81ff1 0xabffe03ff007f03f

def z899 : W := mkw 0xb4041601b601b604 0x0168082c036c036c 0xfe0e1f87ff87ffcd 0x7ffc1c3f0fff0fff

def z900 : W := mkw 0x201024093fffbfaf 0x60402048127fff7f 0x200000001fffff80 0x3e400000003fffff

def z901 : W := mkw 0x4bebdbf6c0000000 0x1e97d7b7ed800000 0xc7f9ffffe000007b 0xc18ff3ffffc00000

def z902 : W := mkw 0x7db31f681f685b03 0xa6fb663ed03ed0b6 0xfff01ff81ff81ff1 0xbbffe03ff03ff03f

def z903 : W := mkw 0x49f3e97a497a4939 0x5e93e7d2f492f492 0x01f1e07800780032 0x8003e3c0f000f000

def z904 : W := mkw 0xb68c1685b685b684 0x176d182d0b6d0b6d 0xfe0e1f87ff87ffcd 0x7ffc1c3f0fff0fff

def z905 : W := mkw 0xf6fc93a493a483a4 0x5fedf92749274907 0x06f00380038003d0 0x080de00700070007

def z906 : W := mkw 0xbd871e40fe40f215 0x177b0e3c81fc81e4 0x18061c00fc00e005 0x14300c3801f801c0

def z907 : W := mkw 0x49f3e97a497a4903 0xfe93e7d2f492f492 0x01f1e07800780032 0x8003e3c0f000f000

def z908 : W := mkw 0xd6ecdbf6c0000000 0x1fadd9b7ed800000 0xc7f9ffffe000007b 0xc18ff3ffffc00000

def z909 : W := mkw 0x4278e1bf61bf2db8 0x4884f1c37ec37e5b 0xe7f9e3ffe3ff1ffa 0xebcff3c7ffc7fe3f

def z910 : W := mkw 0x0248e097209764b8 0x480491c12e412ec9 0x0009e0070007e00a 0x440013c00e000fc0

def z911 : W := mkw 0xa25fa0001bf6c000 0xe344bf400037ed80 0xa7ffe0001fffe07e 0x3d4fffc0003fffc0

def z912 : W := mkw 0x74301f6817281b03 0x04e8603ed02e5036 0xfff01ff81ff81ff1 0xbbffe03ff03ff03f

def z913 : W := mkw 0xbfdfb2001bf6c202 0xe77fbf640037ed84 0xbfffe0001fffe07e 0x3d7fffc0003fffc0

def z914 : W := mkw 0x5da35bf6c0000000 0x1cbb46b7ed800000 0xdfffffffe000007f 0xc1bfffffffc00000

def z915 : W := mkw 0xdfefdbf6c0000000 0x1fbfdfb7ed800000 0x47f1ffffe0000073 0xc08fe3ffffc00000

def z916 : W := mkw 0x4278e1be01be0900 0x4884f1c37c037c12 0xe7f9e3ff03ff1ffa 0xebcff3c7fe07fe3f

def z917 : W := mkw 0x824fe097e097e4bc 0x49049fc12fc12fc9 0x000fe007e007e00e 0x44001fc00fc00fc0

def z918 : W := mkw 0xdfefdb7240000000 0x07bfdfb6e4800000 0xdfffffffe000007f 0xc1bfffffffc00000

def z919 : W := mkw 0xdfefdbf6c08400a0 0x5fbfdfb7ed810801 0xdfffffffe000007f 0xc1bfffffffc00000

def z920 : W := mkw 0x40205fffe4093f9f 0x048040bfffc8127f 0x40001fffe0001f81 0xc280003fffc0003f

def z921 : W := mkw 0xbd871e407e40f213 0xa77b0e3c80fc81e4 0x18061c00fc00e005 0x14300c3801f801c0

def z922 : W := mkw 0xbfdfa000dbf6c000 0xf37fbf4001b7ed80 0xbfffe000ffffe07e 0x3d7fffc001ffffc0

def z923 : W := mkw 0xdfefdbf6c0840000 0x1fbfdfb7ed810800 0xffffffffe387007f 0xe9ffffffffc70e00

def z924 : W := mkw 0xdfefdbf6c0848000 0x1fbfdfb7ed810900 0xdfffffffe007e07f 0xc5bfffffffc00fc0

def z925 : W := mkw 0xbfdca0001bf68000 0x617fb9400037ed00 0xbfffe0001fffe07e 0x3d7fffc0003fffc0

def z926 : W := mkw 0xb60c168496849200 0x016c182d092d0924 0xfe0e1f87ff87ffcd 0x7ffc1c3f0fff0fff

def z927 : W := mkw 0x7db31f685f681b03 0x24fb663ed0bed036 0xfff61ff8fff81ff5 0xbbffec3ff1fff03f

def z928 : W := mkw 0x7db01f6817281b00 0x04fb603ed02e5036 0xfff01ff81ff81ff1 0xbbffe03ff03ff03f

def z929 : W := mkw 0xbfdfa8405bf6c000 0xf77fbf5080b7ed80 0xbfffe0001fffe07e 0x3d7fffc0003fffc0

def z930 : W := mkw 0xbd871e40fe40f217 0x257b0e3c81fc81e4 0x18061c00fc00e005 0x14300c3801f801c0

def z931 : W := mkw 0xf6fc93a493a483a6 0x6dedf92749274907 0x06f00380038003d0 0x080de00700070007

def z932 : W := mkw 0x9fcfdad6c0000000 0x033f9fb5ad800000 0xdfffffffe000007f 0xc1bfffffffc00000

def z933 : W := mkw 0x824fe097e097a4ac 0x5b049fc12fc12f49 0x000fe007e007e00e 0x44001fc00fc00fc0

def z934 : W := mkw 0x4278c1bf01290da8 0x0884f1837e02521b 0xe7f9e3ff03f81ffa 0xebcff3c7fe07f03f

def z935 : W := mkw 0x3d831e405e405213 0x247b063c80bc80a4 0x18001c001c000001 0x1030003800380000

def z936 : W := mkw 0x1d83200008524000 0x003b06400010a480 0xbfffe0001c7fe07e 0x357fffc00038ffc0

def z937 : W := mkw 0xbd871e40fe40b207 0x377b0e3c81fc8164 0x18061c00fc00e005 0x14300c3801f801c0

def z938 : W := mkw 0x0010240925bf3db9 0x40002048124b7e7b 0x2000000003ff1f80 0x2a4000000007fe3f

def z939 : W := mkw 0x7430012813280900 0x00e8600250265012 0xfff003f81ff81ff0 0xbbffe007f03ff03f

def z940 : W := mkw 0x4030012809680903 0x208060025012d012 0xe7f003f803f81ff0 0xabcfe007f007f03f

def z941 : W := mkw 0xbfcfa0001a52c000 0xa37f9f400034a580 0xbfffe0001c7fe07e 0x357fffc00038ffc0

def z942 : W := mkw 0x820c0485a485b484 0x010418090b490b69 0xfe0e1f87ff87ffcd 0x7ffc1c3f0fff0fff

def z943 : W := mkw 0xdfecdbf680000000 0x0dbfd9b7ed000000 0xdfffffffe000007f 0xc1bfffffffc00000

def z944 : W := mkw 0x5db01f6805281b03 0x04bb603ed00a5036 0xfff01ff803f81ff1 0xabffe03ff007f03f

def z945 : W := mkw 0xbfdfa8401bf6c000 0xe37fbf508037ed80 0xfffffc781fffe07f 0xbdfffff8f03fffc0

def z946 : W := mkw 0x4268e1bf009f0c88 0x0884d1c37e013e19 0xe7f9e3ff03ff1ffa 0xebcff3c7fe07fe3f

def z947 : W := mkw 0x02081685a4853684 0x0004102d0b490a6d 0xfe0e1f87ff87ffcd 0x7ffc1c3f0fff0fff

def z948 : W := mkw 0x40205fffe4093fbd 0x088040bfffc8127f 0x40001fffe0001f81 0xc280003fffc0003f

def z949 : W := mkw 0x4060dbf6c0000000 0x1c80c1b7ed800000 0x41f1ffffe0000033 0xc083e3ffffc00000

def z950 : W := mkw 0x49f3e97a497a4939 0xea93e7d2f492f492 0x01f1e07800780032 0x8003e3c0f000f000

def z951 : W := mkw 0x7db01f681f681b03 0x24fb603ed03ed036 0xfffe1ffffff81ffd 0xfbfffc3ffffff03f

def z952 : W := mkw 0x2258a00013b68000 0x4044b14000276d00 0xa7f9e0001fffe07a 0x3d4ff3c0003fffc0

def z953 : W := mkw 0x340016013685b684 0x0068002c026d0b6d 0xfe0e1f87ff87ffcd 0x7ffc1c3f0fff0fff

def z954 : W := mkw 0xb64c9685b685b684 0x016c992d0b6d0b6d 0xffffff87ff87ffff 0x7fffffff0fff0fff

def z955 : W := mkw 0x0258a00009f64000 0x4004b1400013ec80 0xa7f9e0001fffe07a 0x3d4ff3c0003fffc0

def z956 : W := mkw 0x824ce097009784a8 0x490499c12e012f09 0x000fe0070007e00e 0x44001fc00e000fc0

def z957 : W := mkw 0x824ce097809704a8 0x490499c12f012e09 0x000fe007e007000e 0x40001fc00fc00e00

def z958 : W := mkw 0x40204d7b64093d19 0x0080409af6c8127a 0x40001fffe0001f81 0xc280003fffc0003f

def z959 : W := mkw 0xd66fd3b6c0000000 0x1bacdfa76d800000 0xdfffffffe000007f 0xc1bfffffffc00000

def z960 : W := mkw 0xf6fc93a493a48386 0xe7edf92749274907 0x06f00380038003d0 0x080de00700070007

def z961 : W := mkw 0x7db31f685f685b13 0x24fb663ed0bed0b6 0xfff01ff81ff81ff1 0xbbffe03ff03ff03f

def z962 : W := mkw 0x40205f7b64093c19 0x048040bef6c81278 0x40001fffe0001c01 0xc280003fffc00038

def z963 : W := mkw 0x1d83485240000000 0x003b0690a4800000 0xdffffc7fe000007f 0xc1bffff8ffc00000

def z964 : W := mkw 0xbfdfa0001bf6c284 0xe37fbf400037ed85 0xbfffe0001fffe3fe 0x3d7fffc0003fffc7

def z965 : W := mkw 0x4030172805281b00 0x0080602e500a5036 0xe7f01ff803f81ff1 0xabcfe03ff007f03f

def z966 : W := mkw 0x4278e1b701b70480 0x4884f1c36e036e09 0xe7f9e3ff03ff1ffa 0xebcff3c7fe07fe3f

def z967 : W := mkw 0xdf6fdbf6c0000000 0x09bedfb7ed800000 0xdfffffffe000007f 0xc1bfffffffc00000

def z968 : W := mkw 0x4b6bdbf6c0000000 0x1c96d7b7ed800000 0xdfffffffe000007f 0xc1bfffffffc00000

def z969 : W := mkw 0x4930012809680900 0x009260025012d012 0xfff003f81ff81ff0 0xbbffe007f03ff03f

def z970 : W := mkw 0x3d831e405e401203 0x247b063c80bc8024 0x18061c00fc000005 0x10300c3801f80000

def z971 : W := mkw 0xf4341728b728bb04 0x01e8682e516e5176 0xfff61ff8fff8fff5 0xbfffec3ff1fff1ff

def z972 : W := mkw 0x09036c5b6c5b7c19 0x001206d8b6d8b6f8 0xff0fffffffffffef 0xfffe1fffffffffff

def z973 : W := mkw 0xdfef9be480000000 0x07bfdf37c9000000 0xdfffffffe000007f 0xc1bfffffffc00000

def z974 : W := mkw 0xfdb71f687f68fb13 0xa7fb6e3ed0fed1f6 0xfff61ff8fff8fff5 0xbfffec3ff1fff1ff

def z975 : W := mkw 0x49f3e97a497a491b 0x3e93e7d2f492f492 0x01f1e07800780032 0x8003e3c0f000f000

def z976 : W := mkw 0xf6fc93a493a481a0 0xffedf92749274903 0x06f00380038003d0 0x080de00700070007

def z977 : W := mkw 0xbfdfa0001bf6c000 0xe37fbf400037ed80 0x27f1e0001fffe072 0x3c4fe3c0003fffc0

def z978 : W := mkw 0x824fe097e097e49c 0xc3049fc12fc12fc9 0x000fe007e007e00e 0x44001fc00fc00fc0

def z979 : W := mkw 0xbfdfa0841bf6c000 0xe37fbf410837ed80 0xffffe3871fffe07e 0x7dffffc70e3fffc0

def z980 : W := mkw 0xcbefdbf6c0000000 0x1f97dfb7ed800000 0x41ffffffe000003f 0xc083ffffffc00000

def z981 : W := mkw 0xb6dca00013b68000 0xe36db94000276d00 0xbfffe0001fffe07e 0x3d7fffc0003fffc0

def z982 : W := mkw 0x201024093fffff9f 0x20402048127fffff 0x200000001fffff80 0x3e400000003fffff

def z983 : W := mkw 0x0000641b2c5b7c19 0x000000c83658b6f8 0xf90ffc7ffc7ffc2f 0xf7f21ff8fff8fff8

def z984 : W := mkw 0x7db013281b680b02 0x24fb60265036d016 0xfff003f81ff81ff0 0xbbffe007f03ff03f

def z985 : W := mkw 0x4278a12901bf0da8 0x4084f14252037e1b 0xe7f9e3f803ff1ffa 0xabcff3c7f007fe3f

def z986 : W := mkw 0x0248e097c09704a8 0x580491c12f812e09 0x0009e007e007000a 0x400013c00fc00e00

def z987 : W := mkw 0xf6fc93a493a483a4 0xebedf92749274907 0x06f00380038003d0 0x080de00700070007

def z988 : W := mkw 0xbfdf80001be48000 0x237fbf000037c900 0xbfffe0001fffe07e 0x3d7fffc0003fffc0

def z989 : W := mkw 0x7db31f681f685b03 0x24fb663ed03ed0b6 0xfff61ff81ff8fff5 0xbfffec3ff03ff1ff

def z990 : W := mkw 0x7db01b681b680900 0x24fb6036d036d012 0xfff01ff81ff81ff1 0xbbffe03ff03ff03f

def z991 : W := mkw 0x40205fff64093fbb 0x0c8040bffec8127f 0x40001fffe0001f81 0xc280003fffc0003f

def z992 : W := mkw 0xbfdfb2009bf6c204 0xe37fbf640137ed84 0xbfffe0001fffe07e 0x3d7fffc0003fffc0

def z993 : W := mkw 0x0b4bc85240000000 0x00169790a4800000 0xdffffc7fe000007f 0xc1bffff8ffc00000

def z994 : W := mkw 0xffefdbf6d2000200 0x1fffdfb7eda40004 0xdfffffffe38003ff 0xc9bfffffffc70007

def z995 : W := mkw 0xbfdfb2849bf6c000 0xe37fbf650937ed80 0xbfffe3801fffe07e 0x3d7fffc7003fffc0

def z996 : W := mkw 0xbfcfa0001ad6c000 0x037f9f400035ad80 0xbfffe0001fffe07e 0x3d7fffc0003fffc0

def z997 : W := mkw 0x4278e1bf21bfadac 0x4884f1c37e437f5b 0xe7f9e3ff03fffffa 0xefcff3c7fe07ffff

def z998 : W := mkw 0x7db009681b680903 0x24fb6012d036d012 0xfff003f81ff81ff0 0xbbffe007f03ff03f

def z999 : W := mkw 0xfdb41f689f681b03 0x25fb683ed13ed036 0xfff61ff8fff81ff5 0xbbffec3ff1fff03f

def z1000 : W := mkw 0xc27ce1bf01bf8da8 0x4984f9c37e037f1b 0xe7ffe3ff03fffffe 0xefcfffc7fe07ffff

def z1001 : W := mkw 0x4278812801280900 0x0084f10250025012 0xe7f9e3f803f81ffa 0xabcff3c7f007f03f

def z1002 : W := mkw 0x09034c5b6c493c01 0x00120698b6d89278 0xf90ffc7ffc7ffc2f 0xf7f21ff8fff8fff8

def z1003 : W := mkw 0xdfefdbf6c0000284 0x1fbfdfb7ed800005 0xdfffffffe00003ff 0xc1bfffffffc00007

def z1004 : W := mkw 0x2bdba0001bf6c000 0xe257b7400037ed80 0xa7f9e0001fffe07a 0x3d4ff3c0003fffc0

def z1005 : W := mkw 0xdfefdbf6c8400000 0x1fbfdfb7ed908000 0xfffffffffc78007f 0xf1fffffffff8f000

def z1006 : W := mkw 0x7db31f681f681b03 0x24fb663ed03ed036 0xfffffff81ff81fff 0xbbfffffff03ff03f

def z1007 : W := mkw 0x824ce097809704a8 0x5b0499c12f012e09 0x0009e0070007000a 0x400013c00e000e00

def z1008 : W := mkw 0xf6fc93a493a48302 0xffedf92749274906 0x06f00380038003d0 0x080de00700070007

def z1009 : W := mkw 0x5db01f680d681901 0x04bb603ed01ad032 0xfff01ff81ff81ff1 0xbbffe03ff03ff03f

def z1010 : W := mkw 0x4278e1bf01bf0da8 0x4884f1c37e037e1b 0xffffffffe3ff1fff 0xebffffffffc7fe3f

def z1011 : W := mkw 0xbd9720001b72c000 0xa37b2e400036e580 0xbfffe0001fffe07e 0x3d7fffc0003fffc0

def z1012 : W := mkw 0x4278e13b01bf0d08 0x4084f1c276037e1a 0xe7f9e3ff03ff1ffa 0xebcff3c7fe07fe3f

def z1013 : W := mkw 0x201024093f7b7c19 0x20402048127ef6f8 0x200000001ffffc00 0x3e400000003ffff8

def z1014 : W := mkw 0xdfaf5bf6c0000000 0x05bf5eb7ed800000 0xdfffffffe000007f 0xc1bfffffffc00000

def z1015 : W := mkw 0x4030052805281b03 0x0080600a500a5036 0xe7f003f803f81ff0 0xabcfe007f007f03f

def z1016 : W := mkw 0xbfdfa0001bf6c302 0xe37fbf400037ed86 0xbfffe0001fffe3fe 0x3d7fffc0003fffc7

def z1017 : W := mkw 0xbfcfe0971ad7c4a8 0xeb7f9fc12e35af89 0x180fe0071c07e00e 0x54301fc00e380fc0

def z1018 : W := mkw 0x824ce097809784ac 0x490499c12f012f09 0x0009e0070007000a 0x400013c00e000e00

def z1019 : W := mkw 0x024be097009744a8 0xca0497c12e012e89 0x0009e0070007000a 0x400013c00e000e00

def z1020 : W := mkw 0x5febdbf640000000 0x0cbfd7b7ec800000 0xdfffffffe000007f 0xc1bfffffffc00000

def z1021 : W := mkw 0xbfdfa0001bf6c000 0xe37fbf400037ed80 0xfffffc07ffffe07f 0x7dfffff80fffffc0

def z1022 : W := mkw 0x49b00d680d681903 0x2493601ad01ad032 0xfff01ff81ff81ff1 0xbbffe03ff03ff03f

def z1023 : W := mkw 0x09032c492c5b7c01 0x001206589258b6f8 0xf90ffc7ffc7ffc2f 0xf7f21ff8fff8fff8

def z1024 : W := mkw 0x4278e1bfc1bf0da8 0x5884f1c37f837e1b 0xe7f9e3ffe3ff1ffa 0xebcff3c7ffc7fe3f

def z1025 : W := mkw 0xb68c1685b685b684 0xa36d182d0b6d0b6d 0xfe0e1f87ff87ffcd 0x7ffc1c3f0fff0fff

def z1026 : W := mkw 0xdfefdbf6c0000302 0x1fbfdfb7ed800006 0xdfffffffe00003ff 0xc1bfffffffc00007

def z1027 : W := mkw 0x74b0012813280900 0x20e9600250265012 0xe7f003f803f81ff0 0xabcfe007f007f03f

def z1028 : W := mkw 0xdfefdbf6c000c000 0x9fbfdfb7ed800180 0xdfffffffe000e07f 0xc5bfffffffc001c0

def z1029 : W := mkw 0x402045bf24093fac 0x0880408b7e48127f 0x400003ff00001f80 0xc2800007fe00003f

def z1030 : W := mkw 0x0248e097209724a8 0x480491c12e412e49 0x000fe007e007e00e 0x44001fc00fc00fc0

def z1031 : W := mkw 0x00006c5b641b3c19 0x000000d8b6c83678 0xf90ffc7ffc7ffc2f 0xf7f21ff8fff8fff8

def z1032 : W := mkw 0x001024092dff7c19 0x40002048125bfef8 0x200000001ffffc00 0x3e400000003ffff8

def z1033 : W := mkw 0xc27ce1bf81bf0da8 0x4984f9c37f037e1b 0xe7ffe3ffe3ff1ffe 0xebcfffc7ffc7fe3f

def z1034 : W := mkw 0xdfefc9f640000000 0x0bbfdf93ec800000 0xdfffffffe000007f 0xc1bfffffffc00000

def z1035 : W := mkw 0xdfefdbf6c0840080 0x1fbfdfb7ed810801 0xdfffffffe38003ff 0xc9bfffffffc70007

def z1036 : W := mkw 0xcb6fc9f6c0000000 0x1b96df93ed800000 0xdfffffffe000007f 0xc1bfffffffc00000

def z1037 : W := mkw 0x40205fffa4093faf 0x0c8040bfff48127f 0x40001fffe0001f81 0xc280003fffc0003f

def z1038 : W := mkw 0x9fdfa00009f64000 0x433fbf400013ec80 0xbfffe0001fffe07e 0x3d7fffc0003fffc0

def z1039 : W := mkw 0x4278e1bf01bfcda8 0xc884f1c37e037f9b 0xe7f9e3ff03fffffa 0xefcff3c7fe07ffff

def z1040 : W := mkw 0xbfdfa8405bf6c011 0xe37fbf5080b7ed80 0xbfffe0001fffe07e 0x3d7fffc0003fffc0

def z1041 : W := mkw 0x7db01f681f681b03 0x24fb603ed03ed036 0x47f01ff803f81ff1 0x8a8fe03ff007f03f

def z1042 : W := mkw 0x4278c1bf01ad0d80 0x0884f1837e035a1b 0xe7f9e3ff03ff1ffa 0xebcff3c7fe07fe3f

def z1043 : W := mkw 0x2050a0001bf6c000 0xe040a1400037ed80 0x21f1e0001fffe032 0x3c43e3c0003fffc0

def z1044 : W := mkw 0xbfdfb2009bf6c000 0xe37fbf640137ed80 0xbffffc00ffffe07f 0x3d7ffff801ffffc0

def z1045 : W := mkw 0x49301f680d681b03 0x0492603ed01ad036 0xfff01ff81ff81ff1 0xbbffe03ff03ff03f

def z1046 : W := mkw 0xbfdfba401bf6c000 0xe77fbf748037ed80 0xbffffc001fffe07f 0x3d7ffff8003fffc0

def z1047 : W := mkw 0xb6dca0001bf6c000 0xe36db9400037ed80 0xa7f9e0001fffe07a 0x3d4ff3c0003fffc0

def z1048 : W := mkw 0xc27ce1bf01bf8da8 0xcb84f9c37e037f1b 0xe7f9e3ff03ff1ffa 0xebcff3c7fe07fe3f

def z1049 : W := mkw 0x34001685b6013684 0x0068002d0b6c026d 0xfe0e1f87ff87ffcd 0x7ffc1c3f0fff0fff

def z1050 : W := mkw 0x4030132801280b02 0x0480602650025016 0xe7f003f803f81ff0 0xabcfe007f007f03f

def z1051 : W := mkw 0x0010240925bf3fac 0x40002048124b7e7f 0x2000000003ff1f80 0x2a4000000007fe3f

def z1052 : W := mkw 0x7db01f683f683b03 0x24fb603ed07ed076 0xfff61ff8fff8fff5 0xbfffec3ff1fff1ff

def z1053 : W := mkw 0x402045bf24093db9 0x0880408b7e48127b 0x400003ff00001f80 0xc2800007fe00003f

def z1054 : W := mkw 0x7430132813280b00 0x00e8602650265016 0xe7f003f803f81ff0 0xabcfe007f007f03f

def z1055 : W := mkw 0x0903685a485a4819 0x001206d0b490b490 0xf90ffc7ffc7fe02f 0xf5f21ff8fff8ffc0

def z1056 : W := mkw 0x201024093fffffac 0xe0402048127fffff 0x200000001fffff80 0x3e400000003fffff

def z1057 : W := mkw 0x09836c5b6c5b7c19 0xa21306d8b6d8b6f8 0xf90ffc7ffc7ffc2f 0xf7f21ff8fff8fff8

def z1058 : W := mkw 0x09036c5b6c5b7f1b 0x001206d8b6d8b6fe 0xf90ffc7ffc7fffaf 0xf7f21ff8fff8ffff

def z1059 : W := mkw 0x201024093fffffbd 0x40402048127fffff 0x200000001fffff80 0x3e400000003fffff

def z1060 : W := mkw 0xbd871e401e401203 0x277b0e3c803c8024 0x18061c001c000005 0x10300c3800380000

def z1061 : W := mkw 0x4278e1bf21bf6db8 0x4884f1c37e437edb 0xe7f9e3ff03fffffa 0xefcff3c7fe07ffff

def z1062 : W := mkw 0x824fe097e097e49c 0x1b049fc12fc12fc9 0x000fe007e007e00e 0x44001fc00fc00fc0

def z1063 : W := mkw 0x5fe8dbf6c0000000 0x1cbfd1b7ed800000 0xdff9ffffe000007b 0xc1bff3ffffc00000

def z1064 : W := mkw 0x0903641b2c5b7c08 0x001206c83658b6f8 0xf90ffc7ffc7ffc2f 0xf7f21ff8fff8fff8

def z1065 : W := mkw 0x09036c526c527011 0x001206d8a4d8a4e0 0xf90ffc7ffc7fe02f 0xf5f21ff8fff8ffc0

def z1066 : W := mkw 0x824fe0976097e4b8 0xcb049fc12ec12fc9 0x000fe007e007e00e 0x44001fc00fc00fc0

def z1067 : W := mkw 0x4278e1bfa1bf2dac 0x4884f1c37f437e5b 0xe7f9e3ffe3ff1ffa 0xebcff3c7ffc7fe3f

def z1068 : W := mkw 0xbfdfa8401bf6c003 0xe77fbf508037ed80 0xbfffe0001fffe07e 0x3d7fffc0003fffc0

def z1069 : W := mkw 0xdde7db72c0000000 0x1fbbcfb6e5800000 0xd9fffc7fe000003f 0xc1b3fff8ffc00000

def z1070 : W := mkw 0x40b0012801280902 0x2481600250025012 0xe7f003f803f81ff0 0xabcfe007f007f03f

def z1071 : W := mkw 0xc27ce1bf81bf8dac 0x4984f9c37f037f1b 0xe7f9e3ff03ff1ffa 0xebcff3c7fe07fe3f

def z1072 : W := mkw 0x4030613b01bf0da8 0x408060c276037e1b 0xe7f9e3ff03ff1ffa 0xebcff3c7fe07fe3f

def z1073 : W := mkw 0x6030012813280b02 0x20c0600250265016 0xe7f003f803f81ff0 0xabcfe007f007f03f

def z1074 : W := mkw 0x024be097409744b8 0x480497c12e812e89 0x0009e0070007000a 0x400013c00e000e00

def z1075 : W := mkw 0x201024093ffffdb9 0xe0402048127ffffb 0x200000001fffff80 0x3e400000003fffff

def z1076 : W := mkw 0xbfdfa0841bf6c080 0xe37fbf410837ed81 0xbfffe3801fffe3fe 0x3d7fffc7003fffc7

def z1077 : W := mkw 0xb60c1685b6013600 0x016c182d0b6c026c 0xfe0e1f87ff87ffcd 0x7ffc1c3f0fff0fff

def z1078 : W := mkw 0x9fcfa00008d6c000 0xc33f9f400011ad80 0xbfffe0001c7fe07e 0x357fffc00038ffc0

def z1079 : W := mkw 0x0248e097a09724ac 0x480491c12f412e49 0x0009e007e007000a 0x400013c00fc00e00

def z1080 : W := mkw 0x8b5fa00009f6c000 0xc316bf400013ed80 0xbfffe0001fffe07e 0x3d7fffc0003fffc0

def z1081 : W := mkw 0xbd871e40fe407213 0x377b0e3c81fc80e4 0x18061c00fc00e005 0x14300c3801f801c0

def z1082 : W := mkw 0x824fe097009704a8 0x4b049fc12e012e09 0x000fe0070007000e 0x40001fc00e000e00

def z1083 : W := mkw 0xdfefdbf6c0848000 0xdfbfdfb7ed810900 0xdfffffffe000007f 0xc1bfffffffc00000

def z1084 : W := mkw 0x7db31f685f681b03 0x36fb663ed0bed036 0xfff01ff81ff81ff1 0xbbffe03ff03ff03f

def z1085 : W := mkw 0xabdfa0001bf6c000 0xe357bf400037ed80 0x21ffe0001fffe03e 0x3c43ffc0003fffc0

def z1086 : W := mkw 0x960c1685a4853480 0x012c182d0b490a69 0xfe0e1f87ff87ffcd 0x7ffc1c3f0fff0fff

def z1087 : W := mkw 0x9fcfda52c0000000 0x173f9fb4a5800000 0xdffffc7fe000007f 0xc1bffff8ffc00000

def z1088 : W := mkw 0x423861bf01bf0d88 0x008470c37e037e1b 0xe7f9e3ff03ff1ffa 0xebcff3c7fe07fe3f

def z1089 : W := mkw 0x4278e1bf01bf0da8 0x4884f1c37e037e1b 0x27f1e3f803ff1ff2 0xaa4fe3c7f007fe3f

def z1090 : W := mkw 0x4030613a013a0908 0x008060c274027412 0xe7f1e3f803f81ff2 0xabcfe3c7f007f03f

def z1091 : W := mkw 0xffefdbf6da400000 0x3fffdfb7edb48000 0xdffffffffc00007f 0xd1bffffffff80000

def z1092 : W := mkw 0x4030413a01280900 0x0080608274025012 0xe7f9e3ff03f81ffa 0xebcff3c7fe07f03f

def z1093 : W := mkw 0xf6fc93a493a48284 0xffedf92749274905 0x06f00380038003d0 0x080de00700070007

def z1094 : W := mkw 0x4963c97240000000 0x0892c792e4800000 0xd9fffc7fe000003f 0xc1b3fff8ffc00000

def z1095 : W := mkw 0xfdb71f68df68db03 0xb7fb6e3ed1bed1b6 0xfff61ff8fff8fff5 0xbfffec3ff1fff1ff

def z1096 : W := mkw 0x7db01f683f687b13 0x24fb603ed07ed0f6 0xfff01ff81ff8fff1 0xbfffe03ff03ff1ff

def z1097 : W := mkw 0x024be097409704a8 0x480497c12e812e09 0x000fe007e007000e 0x40001fc00fc00e00

def z1098 : W := mkw 0x29d3a0001bf6c000 0xe253a7400037ed80 0xb9ffe0001fffe03e 0x3d73ffc0003fffc0

def z1099 : W := mkw 0x4278e1bf013b0d08 0x0884f1c37e02761a 0xe7f9e3ff03ff1ffa 0xebcff3c7fe07fe3f

def z1100 : W := mkw 0xdfefc97240000000 0x1fbfdf92e4800000 0xdffffc7fe000007f 0xc1bffff8ffc00000

def z1101 : W := mkw 0x09836c5b6c5b7c19 0x161306d8b6d8b6f8 0xf90ffc7ffc7ffc2f 0xf7f21ff8fff8fff8

def z1102 : W := mkw 0x4278e1bf21bf2da8 0x4884f1c37e437e5b 0xe7ffe3ffe3fffffe 0xefcfffc7ffc7ffff

def z1103 : W := mkw 0x0010240925bf3da8 0x40002048124b7e7b 0x200000001fffff80 0x3e400000003fffff

def z1104 : W := mkw 0xbf5fa0001bf6c000 0x417ebf400037ed80 0xbfffe0001fffe07e 0x3d7fffc0003fffc0

def z1105 : W := mkw 0x824fe097e097e484 0xdb049fc12fc12fc9 0x000fe007e007e00e 0x44001fc00fc00fc0

def z1106 : W := mkw 0xffefdbf6d2000202 0x3fffdfb7eda40004 0xdfffffffe000007f 0xc1bfffffffc00000

def z1107 : W := mkw 0xb64c9685b685b684 0xc36c992d0b6d0b6d 0xfe0e1f87ff87ffcd 0x7ffc1c3f0fff0fff

def z1108 : W := mkw 0xfdb71f68bf68fb07 0xa7fb6e3ed17ed1f6 0xfff61ff8fff8fff5 0xbfffec3ff1fff1ff

def z1109 : W := mkw 0xbd871e40fe40f204 0xb77b0e3c81fc81e4 0x18061c00fc00e005 0x14300c3801f801c0

def z1110 : W := mkw 0x40300d6805281901 0x0080601ad00a5032 0xe7f01ff803f81ff1 0xabcfe03ff007f03f

def z1111 : W := mkw 0xc26fdbf6c0000000 0x1f84dfb7ed800000 0xc7ffffffe000007f 0xc18fffffffc00000

def z1112 : W := mkw 0x0903685b485b4c08 0x001206d0b690b698 0xf90ffc7ffc7ffc2f 0xf7f21ff8fff8fff8

def z1113 : W := mkw 0x9fcfc8d6c0000000 0x1b3f9f91ad800000 0xdffffc7fe000007f 0xc1bffff8ffc00000

def z1114 : W := mkw 0xffefdbf6dac4c000 0xbfffdfb7edb58980 0xffffffffff87e07f 0xfdffffffffff0fc0

def z1115 : W := mkw 0x3dd3a0001bf6c000 0xe27ba7400037ed80 0xbff1e0001fffe072 0x3d7fe3c0003fffc0

def z1116 : W := mkw 0x4278a1ad01bf0d80 0x4084f1435a037e1b 0xe7f9e3ff03ff1ffa 0xebcff3c7fe07fe3f

def z1117 : W := mkw 0x0993200009724000 0x201326400012e480 0xb9ffe0001c7fe03e 0x3573ffc00038ffc0

def z1118 : W := mkw 0x74b01f6817281b03 0x24e9603ed02e5036 0xe7f01ff803f81ff1 0xabcfe03ff007f03f

def z1119 : W := mkw 0xb60c16013685b600 0x016c182c026d0b6c 0xfe0e1f87ff87ffcd 0x7ffc1c3f0fff0fff

def z1120 : W := mkw 0x40205fffe4093fac 0x1c8040bfffc8127f 0x40001fffe0001f81 0xc280003fffc0003f

def z1121 : W := mkw 0x09036c536c537400 0x001206d8a6d8a6e8 0xf90ffc7ffc7ffc2f 0xf7f21ff8fff8fff8

def z1122 : W := mkw 0x3d831e401e405203 0x247b063c803c80a4 0x18061c001c00e005 0x14300c38003801c0

def z1123 : W := mkw 0x09036c5b641b3c08 0x001206d8b6c83678 0xf90ffc7ffc7ffc2f 0xf7f21ff8fff8fff8

def z1124 : W := mkw 0x09836c5b6c5b7c1b 0x241306d8b6d8b6f8 0xf90ffc7ffc7ffc2f 0xf7f21ff8fff8fff8

def z1125 : W := mkw 0x09c3a00008524000 0x021387400010a480 0xb9ffe0001c7fe03e 0x3573ffc00038ffc0

def z1126 : W := mkw 0xbfdfbac4dbf6c000 0xf77fbf7589b7ed80 0xffffff87ffffe07f 0x7dffffff0fffffc0

def z1127 : W := mkw 0x0953a00009724000 0x4012a7400012e480 0xb9ffe0001c7fe03e 0x3573ffc00038ffc0

def z1128 : W := mkw 0x74b01f681f681b03 0x24e9603ed03ed036 0x66f01ff81ff81fd1 0xbacde03ff03ff03f

def z1129 : W := mkw 0xb60c04853685b480 0x016c18090a6d0b69 0xfe0e1f87ff87ffcd 0x7ffc1c3f0fff0fff

def z1130 : W := mkw 0x9fdfa00009724000 0xe33fbf400012e480 0xbfffe0001c7fe07e 0x357fffc00038ffc0

def z1131 : W := mkw 0x49f3e97a497a493b 0x6c93e7d2f492f492 0x01f1e07800780032 0x8003e3c0f000f000

def z1132 : W := mkw 0xf6fc93a493a48386 0x3fedf92749274907 0x06f00380038003d0 0x080de00700070007

def z1133 : W := mkw 0x0258e09f01bf0c88 0x4004b1c13e037e19 0xe7f9e3ff03ff1ffa 0xebcff3c7fe07fe3f

def z1134 : W := mkw 0x4070e13b01bf0da8 0x4880e1c276037e1b 0xe7f1e3f803ff1ff2 0xabcfe3c7f007fe3f

def z1135 : W := mkw 0x40205fffe4093db9 0x1c8040bfffc8127b 0x40001fffe0001f81 0xc280003fffc0003f

def z1136 : W := mkw 0xb6cc9685b685b684 0x036d992d0b6d0b6d 0xfefe1f87ff87ffdd 0x7ffdfc3f0fff0fff

def z1137 : W := mkw 0x7db01f687f683b13 0x24fb603ed0fed076 0xfff01ff8fff81ff1 0xbbffe03ff1fff03f

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkA : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z1,z2,z3,z4,z5,z6]),(0,[z0,z2,z7,z8,z4,z5,z6]),(0,[z0,z9,z2,z8,z4,z5,z6]),(0,[z0,z2,z8,z4,z5,z10,z6]),(0,[z11,z0,z2,z8,z4,z5,z6]),(0,[z0,z2,z8,z12,z4,z5,z13])],[(0,[z14,z0,z2,z8,z4,z5,z6]),(0,[z0,z2,z8,z4,z5,z6,z15]),(0,[z0,z16,z2,z8,z4,z5,z6]),(0,[z0,z2,z8,z4,z17,z5,z6])],[(0,[z18,z0,z3,z8,z4,z5,z6]),(0,[z0,z2,z8,z4,z5,z6,z19]),(0,[z0,z20,z2,z8,z4,z5,z6]),(0,[z0,z21,z2,z8,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z22]),(0,[z0,z2,z8,z4,z5,z6,z23]),(0,[z0,z2,z8,z24,z4,z5,z6]),(0,[z0,z25,z2,z26,z8,z5,z6]),(1,[z27,z2,z8,z4,z5,z6])],[(0,[z28,z0,z2,z8,z4,z5,z6]),(0,[z0,z29,z2,z8,z4,z5,z6]),(1,[z30,z2,z31,z4,z5,z6]),(1,[z0,z2,z8,z4,z32,z6]),(0,[z0,z2,z33,z8,z4,z5,z6]),(0,[z0,z34,z2,z35,z4,z5,z6]),(0,[z0,z2,z8,z4,z5,z6,z36]),(0,[z0,z2,z37,z8,z4,z5,z6]),(0,[z0,z38,z2,z8,z4,z5,z13])],[(0,[z39,z0,z2,z3,z8,z4,z5]),(0,[z0,z2,z8,z4,z4,z5,z6]),(0,[z0,z2,z8,z4,z5,z6,z40])],[(0,[z0,z41,z2,z8,z4,z5,z6]),(0,[z0,z2,z8,z42,z4,z5,z6]),(0,[z43,z0,z2,z8,z4,z5,z6]),(0,[z0,z44,z2,z8,z4,z5,z6])],[(0,[z0,z2,z8,z4,z45,z5,z6]),(0,[z0,z2,z8,z46,z4,z5,z6]),(0,[z0,z47,z2,z8,z4,z5,z6])],[(0,[z0,z2,z8,z48,z4,z5,z6]),(0,[z0,z2,z8,z49,z4,z5,z6]),(0,[z2,z8,z4,z5,z6,z50,z13])]],
   [[(0,[z51,z0,z2,z8,z4,z5,z6]),(0,[z0,z52,z2,z8,z4,z5,z6]),(0,[z53,z54,z0,z2,z4,z5,z6])],[(0,[z0,z2,z8,z4,z55,z5,z6]),(1,[z0,z2,z8,z4,z56,z6]),(0,[z57,z0,z2,z8,z4,z5,z6]),(0,[z0,z2,z8,z58,z4,z5,z6]),(0,[z59,z0,z2,z8,z58,z4,z5]),(0,[z60,z0,z2,z8,z4,z5,z6]),(1,[z0,z2,z8,z4,z5,z61])],[(0,[z0,z2,z8,z62,z4,z5,z6]),(0,[z28,z54,z0,z2,z4,z5,z6]),(1,[z0,z2,z63,z4,z5,z6]),(0,[z0,z2,z8,z4,z5,z6,z64]),(0,[z0,z2,z8,z65,z4,z5,z6]),(0,[z0,z2,z8,z4,z5,z6,z66]),(0,[z67,z0,z2,z8,z4,z5,z6])],[(0,[z0,z2,z8,z4,z5,z68,z6]),(0,[z0,z2,z69,z8,z4,z5,z6]),(0,[z0,z70,z2,z8,z4,z5,z6]),(1,[z0,z1,z71,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z72]),(0,[z59,z0,z2,z8,z4,z5,z6])],[(0,[z0,z2,z8,z4,z5,z73,z6]),(0,[z0,z2,z8,z4,z5,z6,z74]),(0,[z54,z0,z2,z4,z5,z6,z13])],[(0,[z54,z0,z2,z4,z75,z5,z6]),(0,[z0,z76,z8,z4,z77,z5,z6]),(0,[z78,z0,z2,z8,z4,z5,z6]),(0,[z0,z2,z8,z12,z4,z5,z6])],[(0,[z2,z31,z8,z79,z4,z5,z6]),(0,[z0,z80,z8,z79,z4,z5,z6]),(0,[z2,z8,z81,z4,z82,z5,z6]),(0,[z0,z2,z8,z83,z4,z5,z6]),(0,[z84,z0,z2,z8,z4,z5,z6]),(0,[z85,z0,z2,z8,z4,z5,z6])],[(0,[z86,z0,z1,z2,z4,z5,z6]),(0,[z0,z2,z8,z87,z4,z5,z6]),(0,[z53,z0,z88,z2,z8,z4,z6]),(0,[z0,z2,z8,z4,z5,z6,z89]),(0,[z54,z0,z90,z2,z4,z5,z6]),(0,[z0,z2,z8,z91,z4,z5,z6]),(1,[z0,z8,z4,z92,z5,z6])]],
   [[(0,[z0,z1,z2,z4,z93,z5,z6]),(0,[z0,z2,z8,z94,z4,z5,z6]),(0,[z95,z0,z2,z8,z4,z5,z6]),(0,[z0,z2,z8,z96,z4,z5,z6]),(1,[z0,z2,z33,z4,z5,z6]),(0,[z0,z38,z2,z8,z4,z5,z6])],[(0,[z86,z2,z3,z8,z4,z5,z6]),(0,[z0,z1,z2,z4,z82,z5,z6]),(0,[z0,z97,z1,z2,z4,z5,z6]),(0,[z0,z2,z98,z8,z4,z5,z6])],[(0,[z0,z2,z8,z4,z5,z6,z99]),(0,[z100,z0,z2,z8,z4,z5,z6]),(0,[z0,z2,z8,z4,z5,z6,z101]),(0,[z0,z2,z8,z4,z5,z102,z6]),(0,[z0,z2,z103,z8,z4,z5,z6]),(0,[z59,z54,z0,z2,z4,z5,z6]),(0,[z104,z0,z2,z8,z4,z5,z6]),(0,[z0,z105,z2,z8,z106,z4,z6]),(0,[z107,z0,z2,z8,z4,z5,z6])],[(0,[z108,z0,z2,z8,z4,z5,z6]),(0,[z0,z2,z109,z3,z8,z5,z6]),(0,[z110,z0,z2,z8,z4,z93,z6]),(0,[z0,z2,z111,z8,z4,z5,z6]),(0,[z112,z0,z2,z8,z4,z5,z113]),(0,[z114,z0,z2,z8,z4,z5,z6])],[(0,[z115,z0,z2,z8,z4,z5,z113]),(0,[z0,z2,z8,z4,z116,z5,z6]),(0,[z0,z2,z117,z8,z4,z5,z6])],[(0,[z0,z2,z118,z8,z4,z5,z6]),(1,[z119,z2,z79,z4,z5,z6]),(0,[z120,z0,z2,z8,z121,z4,z6]),(0,[z122,z120,z0,z2,z8,z4,z6]),(0,[z0,z2,z8,z4,z123,z5,z6]),(0,[z0,z25,z2,z8,z4,z5,z124])],[(1,[z0,z2,z125,z4,z5,z6]),(0,[z119,z0,z1,z2,z4,z5,z6]),(0,[z0,z2,z8,z4,z5,z126,z6]),(0,[z0,z2,z8,z4,z5,z6,z127]),(0,[z0,z128,z2,z8,z4,z5,z6]),(0,[z129,z0,z2,z8,z4,z5,z6]),(0,[z0,z2,z26,z8,z4,z5,z13])],[(1,[z130,z2,z8,z4,z5,z6]),(0,[z0,z71,z2,z8,z131,z5,z6]),(0,[z0,z2,z8,z4,z132,z5,z6])]],
   [[(0,[z0,z2,z8,z4,z5,z133,z6])],[(0,[z119,z2,z8,z79,z4,z5,z6]),(0,[z0,z1,z2,z4,z55,z5,z6]),(0,[z0,z1,z2,z58,z4,z5,z6]),(0,[z0,z88,z1,z2,z4,z5,z6]),(0,[z104,z54,z0,z2,z4,z5,z6]),(0,[z0,z134,z2,z8,z4,z5,z6]),(0,[z0,z2,z8,z4,z5,z6,z135])],[(0,[z108,z54,z0,z2,z4,z5,z6])],[(0,[z136,z0,z2,z8,z4,z5,z6]),(0,[z137,z0,z2,z8,z4,z5,z6]),(0,[z104,z51,z0,z2,z8,z5,z6]),(0,[z0,z2,z138,z8,z4,z5,z6]),(0,[z0,z139,z2,z8,z4,z5,z6]),(0,[z0,z140,z2,z8,z4,z5,z6])],[(0,[z0,z2,z8,z4,z5,z6,z141]),(0,[z0,z2,z142,z8,z4,z5,z6]),(0,[z0,z2,z143,z8,z4,z5,z6]),(0,[z0,z90,z2,z8,z5,z6,z72]),(0,[z0,z2,z8,z144,z4,z5,z6])],[(0,[z0,z2,z8,z145,z4,z5,z6]),(0,[z0,z146,z2,z8,z4,z5,z6]),(0,[z0,z2,z147,z8,z4,z5,z6]),(0,[z0,z2,z8,z4,z5,z6,z148])],[(0,[z0,z38,z88,z2,z8,z4,z6])],[(0,[z0,z149,z2,z8,z4,z5,z6]),(0,[z0,z2,z8,z4,z5,z6,z150]),(0,[z0,z1,z2,z121,z4,z5,z6]),(0,[z0,z151,z2,z8,z4,z5,z6])]],
   [[],[(0,[z152,z0,z2,z8,z4,z5,z6]),(0,[z0,z2,z8,z4,z153,z5,z6]),(0,[z154,z0,z2,z8,z4,z5,z6]),(0,[z0,z2,z8,z4,z5,z6,z155]),(0,[z0,z156,z2,z8,z4,z5,z6]),(0,[z0,z157,z2,z8,z4,z5,z6])],[(0,[z53,z0,z2,z8,z12,z4,z6]),(0,[z0,z2,z8,z58,z4,z158,z6]),(0,[z0,z2,z8,z159,z4,z5,z6]),(0,[z0,z2,z8,z4,z5,z160,z6])],[(0,[z0,z2,z8,z4,z5,z6,z161]),(0,[z53,z0,z1,z2,z4,z5,z6]),(0,[z115,z0,z2,z8,z4,z5,z124]),(0,[z0,z162,z2,z8,z4,z5,z6]),(0,[z0,z2,z26,z8,z4,z5,z6])],[(0,[z163,z0,z2,z8,z4,z5,z6]),(0,[z86,z0,z1,z8,z4,z5,z6]),(0,[z0,z2,z8,z164,z4,z5,z6]),(0,[z0,z2,z165,z8,z4,z5,z6]),(0,[z0,z166,z2,z8,z4,z5,z6]),(0,[z120,z0,z76,z8,z4,z5,z6]),(0,[z0,z167,z2,z8,z4,z5,z6]),(0,[z0,z2,z168,z8,z4,z5,z6]),(0,[z0,z169,z2,z8,z4,z5,z6])],[(0,[z0,z2,z8,z170,z4,z5,z6]),(0,[z0,z2,z171,z8,z4,z5,z6]),(0,[z0,z90,z2,z8,z4,z5,z6])],[(0,[z41,z2,z8,z81,z4,z5,z6]),(0,[z0,z2,z8,z4,z5,z172,z6]),(1,[z0,z173,z2,z8,z4,z5]),(0,[z0,z1,z2,z4,z5,z6,z127]),(0,[z0,z2,z174,z4,z5,z6,z23])],[(1,[z0,z2,z4,z5,z6,z175])]],
   [[(0,[z176,z0,z2,z8,z4,z5,z6]),(0,[z0,z1,z177,z2,z4,z5,z6])],[(0,[z178,z0,z2,z8,z4,z5,z6]),(0,[z0,z2,z8,z179,z4,z5,z6]),(0,[z0,z180,z2,z8,z4,z5,z6])],[(0,[z0,z2,z8,z181,z4,z5,z6]),(0,[z30,z54,z0,z2,z4,z5,z6]),(1,[z54,z0,z1,z4,z5,z6]),(0,[z0,z1,z2,z106,z4,z5,z6]),(0,[z0,z2,z8,z4,z5,z182,z6]),(0,[z0,z183,z2,z8,z4,z5,z6]),(0,[z184,z0,z2,z8,z4,z5,z6])],[(0,[z53,z0,z185,z2,z8,z4,z6]),(0,[z0,z2,z8,z4,z186,z5,z6]),(0,[z0,z2,z8,z4,z5,z187,z6]),(0,[z0,z2,z8,z4,z5,z6,z188]),(0,[z0,z2,z8,z189,z4,z5,z6])],[(0,[z0,z2,z8,z190,z4,z5,z6]),(0,[z0,z2,z8,z191,z4,z5,z6]),(0,[z0,z2,z8,z192,z4,z5,z6]),(0,[z0,z193,z2,z8,z4,z5,z6])],[(0,[z112,z0,z1,z2,z4,z5,z6]),(0,[z0,z194,z2,z8,z4,z5,z6]),(0,[z0,z2,z131,z4,z5,z6,z175]),(0,[z0,z2,z8,z195,z4,z5,z6]),(0,[z196,z0,z2,z8,z4,z5,z6])],[(0,[z0,z2,z8,z197,z4,z5,z6]),(0,[z0,z2,z198,z8,z4,z5,z6]),(0,[z0,z2,z8,z4,z5,z6,z199]),(0,[z0,z200,z2,z8,z4,z5,z6]),(0,[z0,z2,z8,z4,z5,z201,z6]),(0,[z0,z34,z2,z8,z195,z4,z5])],[(0,[z202,z0,z2,z8,z4,z5,z6]),(0,[z0,z2,z8,z4,z203,z5,z6]),(0,[z0,z2,z204,z8,z4,z5,z6]),(0,[z54,z0,z185,z2,z4,z5,z6]),(0,[z0,z2,z205,z8,z4,z5,z6]),(0,[z0,z2,z8,z206,z4,z5,z6]),(0,[z0,z2,z8,z207,z4,z5,z6])]],
   [[(0,[z208,z0,z90,z2,z8,z5,z6]),(0,[z0,z209,z2,z8,z4,z5,z6]),(0,[z0,z1,z2,z26,z4,z5,z6])],[(0,[z54,z0,z2,z4,z5,z210,z6]),(0,[z0,z211,z2,z8,z4,z5,z6]),(0,[z0,z2,z8,z212,z4,z5,z6]),(0,[z0,z9,z2,z8,z4,z6,z13]),(0,[z0,z2,z8,z4,z213,z5,z6]),(0,[z0,z38,z2,z8,z12,z4,z6])],[(0,[z0,z2,z8,z214,z4,z5,z6]),(0,[z18,z0,z41,z8,z4,z5,z6]),(0,[z215,z0,z2,z8,z4,z5,z6]),(0,[z0,z2,z8,z4,z5,z6,z216]),(0,[z0,z2,z217,z8,z81,z4,z5]),(0,[z0,z1,z2,z159,z4,z5,z6]),(0,[z0,z2,z218,z8,z4,z5,z6]),(0,[z54,z0,z2,z4,z5,z219,z6]),(1,[z54,z0,z76,z4,z5,z6]),(0,[z0,z220,z2,z8,z4,z5,z6]),(0,[z221,z0,z2,z8,z4,z5,z6])],[(0,[z54,z119,z0,z2,z4,z5,z6]),(1,[z0,z2,z165,z8,z5,z6])],[(0,[z130,z2,z8,z4,z5,z6,z222]),(0,[z0,z2,z8,z223,z4,z5,z6]),(1,[z59,z0,z8,z58,z4,z5]),(0,[z27,z2,z8,z4,z5,z6,z13])],[(0,[z0,z224,z2,z8,z4,z5,z6]),(0,[z0,z225,z2,z8,z4,z5,z6]),(1,[z0,z2,z226,z4,z5,z6])],[(0,[z227,z0,z2,z8,z4,z5,z6])],[(0,[z228,z0,z2,z8,z4,z5,z6]),(0,[z119,z0,z2,z31,z4,z5,z6]),(0,[z110,z0,z2,z8,z12,z4,z6]),(0,[z0,z34,z1,z2,z4,z5,z6])]],
   [[(0,[z41,z2,z3,z8,z4,z5,z6]),(0,[z229,z0,z2,z8,z4,z5,z6]),(0,[z110,z0,z1,z2,z4,z5,z6]),(0,[z0,z2,z8,z4,z5,z6,z230]),(0,[z120,z0,z2,z8,z4,z5,z6])],[(0,[z54,z0,z2,z79,z4,z5,z6])],[(0,[z54,z0,z2,z4,z5,z113,z6]),(1,[z0,z1,z177,z4,z5,z6]),(0,[z0,z76,z2,z8,z4,z5,z6]),(0,[z0,z2,z8,z4,z5,z231,z6]),(0,[z0,z2,z232,z8,z4,z5,z6])],[(0,[z54,z18,z0,z2,z4,z5,z6]),(0,[z0,z1,z41,z2,z4,z5,z6]),(1,[z110,z2,z8,z4,z126,z6]),(0,[z0,z2,z8,z4,z75,z5,z6]),(0,[z0,z233,z2,z8,z4,z5,z6]),(0,[z0,z2,z234,z8,z4,z5,z6])],[(0,[z110,z2,z8,z4,z5,z113,z6]),(1,[z0,z1,z58,z4,z5,z6]),(0,[z0,z2,z8,z235,z4,z5,z6]),(0,[z0,z236,z2,z8,z4,z5,z6]),(0,[z0,z237,z2,z8,z4,z5,z6])],[(0,[z0,z1,z2,z195,z4,z5,z6]),(0,[z0,z2,z8,z238,z4,z5,z6]),(0,[z0,z239,z8,z4,z5,z6,z240]),(0,[z122,z0,z2,z8,z4,z241,z6]),(0,[z242,z0,z2,z8,z4,z5,z6])],[(0,[z243,z0,z2,z8,z4,z5,z6]),(0,[z0,z2,z8,z244,z4,z5,z6]),(0,[z0,z2,z8,z12,z4,z6,z13])],[(0,[z0,z2,z109,z8,z4,z5,z6]),(0,[z0,z185,z2,z8,z4,z77,z6])]],
   [[(0,[z245,z0,z2,z8,z4,z5,z6]),(0,[z0,z2,z8,z246,z4,z5,z6]),(0,[z110,z0,z185,z2,z8,z4,z6]),(0,[z0,z2,z8,z247,z4,z5,z6]),(0,[z0,z2,z8,z4,z5,z6,z248]),(0,[z0,z2,z35,z8,z195,z4,z5]),(0,[z0,z2,z8,z4,z5,z249,z6])],[(0,[z0,z2,z8,z4,z5,z6,z250]),(1,[z0,z80,z8,z4,z5,z6]),(0,[z251,z0,z2,z8,z4,z5,z6]),(0,[z0,z252,z2,z8,z4,z5,z6]),(0,[z0,z253,z2,z8,z4,z6,z222]),(0,[z0,z254,z2,z8,z4,z5,z6]),(0,[z255,z0,z2,z8,z4,z5,z6])],[(0,[z86,z2,z8,z81,z4,z5,z6]),(0,[z256,z0,z2,z8,z4,z5,z6]),(0,[z0,z105,z2,z8,z4,z5,z6])],[(0,[z122,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z257,z4,z5,z6]),(0,[z59,z0,z177,z8,z4,z5,z6]),(0,[z0,z90,z2,z258,z4,z5,z6])],[(0,[z54,z110,z0,z2,z4,z5,z6]),(1,[z0,z2,z259,z4,z5,z6]),(1,[z0,z2,z8,z121,z241,z6])],[(0,[z0,z128,z2,z8,z58,z4,z6]),(0,[z0,z260,z2,z8,z4,z5,z6])],[(0,[z0,z2,z8,z4,z261,z5,z6]),(1,[z0,z52,z2,z8,z4,z6]),(0,[z0,z2,z8,z4,z5,z262,z6]),(0,[z0,z2,z8,z4,z241,z6,z13])],[(0,[z112,z0,z2,z35,z8,z4,z5]),(0,[z0,z1,z71,z2,z4,z5,z6]),(0,[z0,z2,z8,z4,z5,z263,z6]),(0,[z0,z2,z8,z4,z5,z6,z264]),(0,[z0,z265,z2,z8,z4,z5,z6])]],
   [[(0,[z0,z266,z2,z3,z8,z4,z6]),(0,[z59,z0,z25,z2,z8,z4,z5]),(0,[z0,z2,z8,z4,z5,z267,z6]),(1,[z0,z34,z2,z195,z4,z5]),(0,[z0,z2,z8,z268,z4,z5,z6])],[(0,[z54,z115,z0,z2,z4,z5,z6]),(0,[z104,z0,z2,z8,z131,z5,z6]),(0,[z269,z0,z2,z8,z4,z5,z6]),(0,[z0,z177,z2,z8,z4,z5,z13])],[(0,[z0,z2,z8,z4,z5,z6,z270]),(0,[z112,z0,z2,z8,z4,z5,z74]),(0,[z54,z0,z2,z4,z5,z6,z222]),(0,[z0,z271,z2,z8,z4,z5,z6]),(0,[z0,z2,z272,z8,z4,z5,z6]),(0,[z0,z273,z2,z8,z4,z5,z6]),(0,[z0,z2,z8,z257,z4,z5,z124])],[(0,[z0,z2,z8,z4,z5,z6,z274]),(1,[z0,z146,z2,z8,z4,z6]),(0,[z0,z2,z63,z4,z5,z6,z222]),(0,[z122,z0,z185,z2,z8,z4,z6]),(0,[z0,z2,z258,z8,z5,z6,z72])],[(0,[z18,z0,z1,z2,z4,z5,z6]),(0,[z0,z2,z8,z4,z5,z5,z6]),(0,[z0,z2,z8,z275,z4,z5,z6]),(0,[z0,z2,z276,z8,z4,z5,z6]),(0,[z0,z277,z2,z8,z4,z5,z6])],[(1,[z86,z3,z8,z4,z5,z6]),(0,[z54,z0,z2,z31,z4,z5,z6]),(0,[z0,z1,z2,z238,z4,z5,z6]),(0,[z278,z0,z2,z8,z4,z5,z6]),(0,[z0,z2,z8,z279,z4,z5,z6]),(0,[z0,z185,z2,z8,z4,z6,z23]),(0,[z0,z2,z8,z4,z280,z5,z6]),(0,[z0,z2,z8,z281,z4,z5,z6]),(0,[z0,z193,z8,z4,z5,z6,z22]),(0,[z0,z34,z2,z195,z4,z5,z6]),(0,[z0,z282,z2,z8,z4,z5,z6])],[(0,[z0,z283,z2,z8,z4,z5,z6]),(0,[z0,z284,z2,z8,z4,z5,z6]),(0,[z0,z285,z2,z8,z4,z5,z6]),(0,[z286,z0,z2,z8,z4,z5,z6]),(0,[z0,z71,z8,z131,z4,z5,z6])],[(0,[z18,z0,z2,z125,z4,z5,z6]),(0,[z0,z2,z287,z8,z4,z5,z6]),(0,[z0,z2,z8,z4,z288,z5,z6]),(0,[z0,z1,z2,z131,z4,z5,z6]),(0,[z289,z0,z2,z8,z4,z5,z6]),(0,[z290,z0,z2,z8,z4,z5,z6])]],
   [[(0,[z208,z86,z2,z8,z4,z5,z6]),(0,[z0,z291,z2,z8,z4,z5,z6]),(0,[z0,z292,z2,z8,z4,z5,z6])],[(0,[z293,z0,z2,z8,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z294]),(0,[z54,z295,z0,z2,z4,z5,z6]),(0,[z0,z2,z8,z63,z4,z5,z6])],[(0,[z0,z2,z8,z4,z296,z5,z6]),(0,[z120,z0,z38,z2,z8,z4,z6]),(1,[z0,z297,z2,z8,z4,z5]),(0,[z0,z2,z8,z4,z5,z298,z6])],[(0,[z0,z2,z299,z8,z4,z5,z6]),(0,[z300,z0,z2,z8,z4,z5,z6])],[(0,[z112,z0,z34,z2,z8,z4,z5]),(0,[z0,z301,z2,z8,z4,z5,z6]),(0,[z0,z2,z8,z4,z5,z6,z302]),(0,[z0,z177,z2,z8,z58,z4,z5]),(0,[z0,z2,z258,z8,z4,z5,z6]),(0,[z0,z303,z2,z8,z4,z5,z6])],[(1,[z304,z0,z2,z8,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z23]),(0,[z305,z0,z2,z8,z4,z5,z6])],[(0,[z0,z2,z8,z4,z5,z306,z6]),(1,[z0,z2,z8,z4,z5,z216]),(0,[z0,z177,z2,z8,z4,z5,z6]),(0,[z0,z307,z2,z8,z4,z5,z6])],[(0,[z0,z2,z8,z4,z5,z308,z6]),(0,[z0,z2,z8,z309,z4,z5,z6]),(0,[z0,z310,z2,z8,z4,z5,z6]),(0,[z0,z311,z105,z2,z4,z5,z6]),(0,[z0,z2,z312,z8,z4,z5,z6])]],
   [[(0,[z0,z2,z8,z4,z313,z5,z6]),(0,[z0,z314,z2,z8,z4,z5,z6]),(0,[z0,z2,z8,z4,z315,z5,z6]),(0,[z0,z2,z8,z316,z4,z5,z6])],[(0,[z0,z2,z317,z8,z4,z5,z6]),(1,[z122,z0,z9,z2,z8,z6])],[(0,[z318,z0,z2,z8,z4,z5,z6]),(0,[z0,z2,z33,z58,z4,z5,z6])],[(1,[z0,z2,z217,z8,z4,z5]),(0,[z54,z0,z76,z2,z4,z5,z6]),(0,[z0,z2,z8,z319,z4,z5,z6]),(0,[z0,z2,z8,z4,z5,z182,z222]),(0,[z320,z0,z2,z8,z4,z5,z6])],[(0,[z0,z1,z71,z8,z4,z5,z6]),(0,[z54,z0,z2,z4,z5,z6,z321]),(1,[z2,z8,z4,z5,z6,z50])],[(0,[z51,z2,z8,z81,z4,z5,z6]),(0,[z0,z2,z8,z322,z4,z5,z6]),(0,[z0,z9,z38,z2,z8,z4,z6])],[(1,[z39,z0,z2,z8,z4,z5]),(0,[z0,z323,z2,z8,z4,z5,z6]),(0,[z59,z0,z2,z8,z4,z5,z324]),(0,[z0,z325,z8,z159,z4,z5,z6]),(0,[z0,z2,z8,z326,z4,z5,z6])],[(0,[z18,z0,z2,z181,z4,z5,z6]),(0,[z327,z0,z2,z8,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z74]),(0,[z0,z2,z8,z328,z4,z5,z6]),(0,[z329,z0,z2,z8,z4,z5,z6]),(0,[z0,z330,z2,z8,z4,z5,z6])]],
   [[(0,[z331,z0,z2,z8,z4,z5,z6]),(0,[z0,z2,z332,z8,z4,z5,z6]),(0,[z53,z0,z2,z8,z4,z241,z6]),(0,[z0,z1,z2,z12,z4,z5,z6]),(0,[z0,z2,z8,z4,z5,z219,z6]),(0,[z0,z2,z258,z8,z159,z5,z6]),(0,[z0,z311,z2,z8,z4,z6,z22])],[(0,[z18,z0,z1,z8,z4,z5,z6]),(0,[z59,z115,z0,z2,z8,z4,z5]),(1,[z0,z2,z8,z62,z4,z6]),(0,[z0,z2,z8,z4,z5,z333,z6]),(0,[z0,z2,z8,z4,z77,z5,z6]),(0,[z0,z2,z8,z4,z5,z334,z6]),(0,[z0,z2,z8,z4,z5,z6,z335]),(0,[z0,z2,z336,z8,z4,z5,z6]),(0,[z0,z2,z8,z337,z4,z5,z6]),(0,[z0,z338,z2,z8,z4,z5,z6]),(0,[z0,z2,z8,z4,z339,z5,z6])],[(0,[z0,z2,z8,z4,z340,z5,z6]),(0,[z53,z0,z311,z2,z8,z4,z6]),(0,[z0,z311,z1,z2,z4,z5,z6]),(0,[z0,z2,z8,z4,z341,z5,z6]),(0,[z342,z0,z2,z8,z4,z5,z6]),(0,[z343,z0,z2,z8,z4,z5,z6])],[(1,[z0,z2,z344,z4,z5,z6]),(0,[z0,z345,z2,z8,z4,z5,z6]),(0,[z0,z25,z1,z2,z4,z5,z6]),(1,[z104,z0,z8,z5,z6,z222]),(0,[z0,z2,z8,z4,z5,z6,z346])],[(0,[z86,z18,z2,z8,z4,z5,z6]),(1,[z0,z2,z8,z347,z4,z5]),(0,[z0,z2,z8,z348,z4,z5,z6]),(0,[z0,z349,z2,z8,z4,z5,z6])],[(0,[z0,z2,z8,z4,z5,z350,z6])],[(0,[z119,z0,z2,z79,z4,z5,z6]),(0,[z51,z0,z71,z2,z8,z5,z6]),(0,[z54,z0,z311,z2,z4,z5,z6]),(0,[z0,z351,z2,z8,z4,z5,z6])],[(0,[z352,z0,z2,z8,z4,z5,z6]),(0,[z0,z2,z353,z8,z4,z5,z6]),(0,[z0,z76,z8,z4,z5,z6,z222]),(0,[z0,z105,z2,z106,z4,z5,z6]),(0,[z0,z2,z354,z8,z4,z5,z6])]],
   [[(0,[z0,z2,z8,z4,z5,z113,z6]),(0,[z0,z1,z2,z316,z4,z5,z6]),(0,[z355,z0,z2,z8,z4,z5,z6]),(0,[z0,z8,z131,z4,z5,z6,z222]),(0,[z0,z88,z177,z2,z8,z4,z5]),(0,[z0,z2,z8,z4,z356,z5,z6])],[(0,[z54,z0,z2,z81,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z126,z6]),(1,[z53,z2,z8,z4,z93,z6]),(0,[z104,z0,z71,z8,z4,z5,z6]),(0,[z120,z0,z2,z8,z4,z6,z13]),(1,[z0,z2,z357,z4,z5,z6]),(0,[z358,z0,z2,z8,z4,z5,z6]),(0,[z0,z359,z2,z8,z4,z5,z6])],[(0,[z0,z2,z8,z4,z360,z5,z6]),(0,[z0,z2,z8,z4,z5,z6,z361]),(0,[z0,z1,z1,z2,z4,z5,z6]),(0,[z0,z362,z2,z8,z4,z5,z6]),(0,[z0,z185,z8,z4,z77,z5,z6]),(0,[z0,z2,z8,z121,z4,z5,z61])],[(1,[z0,z2,z8,z4,z5,z6]),(0,[z363,z0,z1,z2,z4,z5,z6]),(0,[z0,z2,z8,z364,z4,z5,z6]),(0,[z54,z0,z2,z4,z5,z6,z240]),(0,[z0,z365,z2,z8,z4,z5,z6]),(0,[z0,z366,z2,z8,z4,z5,z6])],[(0,[z51,z0,z90,z2,z8,z5,z6]),(0,[z0,z2,z8,z4,z5,z6,z367]),(0,[z54,z0,z2,z4,z5,z6,z324]),(0,[z0,z2,z8,z368,z4,z5,z6]),(0,[z0,z2,z369,z8,z4,z5,z6])],[(0,[z370,z0,z2,z8,z4,z5,z6]),(0,[z51,z0,z1,z2,z4,z5,z6]),(0,[z371,z0,z2,z8,z4,z5,z6]),(0,[z0,z2,z372,z8,z4,z5,z6])],[(0,[z119,z0,z2,z8,z4,z5,z6]),(0,[z0,z2,z373,z8,z4,z5,z6]),(0,[z0,z2,z8,z4,z5,z6,z175]),(0,[z0,z90,z2,z4,z5,z6,z72]),(0,[z374,z0,z2,z8,z4,z5,z6]),(0,[z0,z2,z8,z121,z4,z241,z6]),(1,[z0,z38,z88,z2,z8,z4])],[(0,[z0,z2,z8,z4,z5,z6,z375]),(1,[z112,z2,z8,z4,z5,z113]),(0,[z54,z0,z2,z2,z4,z5,z6]),(0,[z0,z25,z177,z2,z8,z4,z5]),(0,[z0,z2,z8,z376,z4,z5,z6]),(0,[z0,z38,z2,z8,z4,z241,z6])]],
   [[(0,[z377,z0,z2,z8,z4,z5,z6]),(0,[z30,z2,z31,z8,z4,z5,z6]),(0,[z59,z0,z1,z2,z4,z5,z6]),(1,[z0,z1,z238,z4,z5,z6]),(0,[z54,z0,z76,z8,z4,z5,z6]),(0,[z0,z2,z8,z378,z4,z5,z6]),(0,[z0,z88,z2,z26,z8,z4,z5])],[(0,[z115,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z77,z5,z6]),(0,[z0,z1,z8,z238,z4,z5,z6])],[(0,[z0,z76,z177,z8,z4,z5,z6]),(0,[z379,z0,z2,z8,z4,z5,z6]),(0,[z0,z2,z8,z4,z5,z380,z6])],[(0,[z54,z0,z2,z4,z5,z6,z124]),(0,[z54,z0,z25,z2,z4,z5,z6]),(0,[z0,z2,z8,z381,z4,z5,z6]),(0,[z0,z2,z8,z4,z5,z6,z382])],[(0,[z0,z314,z8,z79,z4,z5,z6]),(0,[z53,z0,z9,z2,z8,z4,z6]),(0,[z0,z2,z8,z4,z5,z6,z383]),(0,[z0,z2,z8,z4,z5,z6,z384]),(0,[z0,z185,z2,z8,z121,z4,z6]),(0,[z0,z2,z357,z8,z4,z5,z6]),(0,[z0,z90,z2,z8,z159,z5,z6]),(0,[z0,z2,z8,z4,z385,z5,z6]),(0,[z0,z2,z8,z386,z4,z5,z6])],[(0,[z110,z0,z2,z8,z4,z241,z6]),(0,[z0,z38,z1,z2,z4,z5,z6]),(0,[z0,z2,z8,z4,z5,z6,z387]),(0,[z0,z2,z8,z4,z5,z6,z388])],[(0,[z54,z0,z2,z4,z389,z5,z6]),(0,[z390,z0,z2,z8,z4,z5,z6]),(1,[z0,z239,z8,z4,z5,z6]),(0,[z0,z2,z8,z4,z5,z6,z391])],[(0,[z110,z0,z311,z2,z8,z4,z6]),(0,[z0,z2,z8,z4,z5,z6,z392]),(0,[z104,z0,z1,z2,z4,z5,z6]),(0,[z0,z393,z2,z8,z4,z5,z6])]],
   [[(0,[z394,z0,z2,z8,z4,z5,z6]),(0,[z0,z395,z2,z8,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z113,z6]),(0,[z54,z0,z9,z2,z4,z5,z6])],[(0,[z0,z396,z2,z3,z8,z4,z6]),(0,[z0,z173,z2,z8,z4,z5,z6]),(0,[z397,z0,z2,z8,z4,z5,z6])],[(0,[z0,z2,z8,z398,z4,z5,z6]),(0,[z0,z2,z8,z399,z4,z5,z6]),(0,[z54,z0,z2,z400,z4,z5,z6]),(0,[z0,z2,z259,z8,z4,z5,z6]),(0,[z0,z2,z8,z4,z401,z5,z6])],[(0,[z402,z0,z2,z8,z4,z5,z6]),(0,[z403,z0,z2,z8,z4,z5,z6]),(1,[z0,z2,z404,z4,z5,z6]),(0,[z0,z2,z8,z405,z4,z5,z6]),(0,[z0,z2,z8,z4,z5,z6,z406])],[(0,[z0,z2,z8,z4,z5,z6,z407]),(0,[z0,z408,z2,z8,z4,z5,z6]),(0,[z53,z2,z8,z4,z93,z5,z6]),(0,[z112,z0,z177,z2,z8,z4,z5])],[(0,[z0,z409,z2,z8,z4,z5,z6]),(0,[z0,z410,z2,z8,z4,z5,z6]),(0,[z115,z0,z177,z2,z8,z4,z5]),(0,[z411,z0,z2,z8,z4,z5,z6]),(0,[z0,z38,z185,z2,z8,z4,z6]),(0,[z0,z2,z8,z4,z5,z6,z412]),(0,[z0,z2,z8,z4,z5,z6,z13])],[(0,[z295,z0,z2,z8,z4,z5,z6]),(0,[z413,z0,z2,z8,z4,z5,z6]),(0,[z0,z414,z2,z4,z77,z5,z6]),(0,[z0,z415,z2,z8,z4,z5,z6])],[(0,[z54,z0,z2,z3,z4,z5,z6]),(0,[z416,z0,z2,z8,z4,z5,z6]),(0,[z0,z2,z417,z8,z4,z5,z6]),(0,[z418,z0,z2,z8,z4,z5,z6]),(0,[z419,z0,z2,z8,z4,z5,z6]),(0,[z0,z2,z404,z4,z5,z6,z23])]],
   [[(0,[z0,z139,z1,z2,z4,z5,z6]),(0,[z0,z1,z8,z58,z4,z5,z6]),(0,[z420,z0,z2,z8,z4,z5,z6]),(1,[z0,z2,z174,z4,z5,z6])],[(0,[z421,z0,z2,z8,z4,z5,z6]),(0,[z53,z110,z2,z8,z4,z5,z6]),(0,[z54,z0,z2,z4,z5,z6,z22]),(0,[z0,z422,z2,z8,z4,z5,z6]),(0,[z0,z2,z8,z4,z5,z6,z423])],[(0,[z0,z424,z2,z8,z4,z5,z6]),(0,[z0,z2,z8,z81,z4,z5,z216]),(0,[z403,z54,z0,z2,z4,z5,z6]),(0,[z0,z425,z2,z8,z4,z5,z6]),(0,[z426,z0,z2,z8,z4,z5,z6])],[(0,[z427,z0,z2,z8,z4,z5,z6]),(0,[z0,z428,z2,z8,z4,z5,z6]),(0,[z0,z2,z259,z4,z5,z6,z222]),(0,[z0,z2,z429,z8,z4,z5,z6])],[(0,[z0,z173,z2,z8,z4,z5,z126]),(0,[z112,z0,z2,z26,z8,z4,z5]),(0,[z54,z0,z2,z8,z4,z5,z6])],[(0,[z430,z0,z2,z8,z4,z5,z6]),(0,[z431,z0,z2,z8,z4,z5,z6]),(0,[z0,z185,z2,z8,z4,z6,z13]),(0,[z0,z2,z432,z8,z4,z5,z6])],[(0,[z0,z2,z8,z4,z5,z6,z433]),(0,[z208,z0,z2,z8,z82,z5,z6]),(0,[z434,z0,z2,z8,z4,z5,z6]),(0,[z418,z54,z0,z2,z4,z5,z6]),(0,[z104,z0,z2,z8,z5,z6,z222]),(0,[z0,z2,z8,z4,z435,z5,z6]),(0,[z59,z0,z8,z58,z4,z5,z6]),(0,[z0,z2,z8,z436,z4,z5,z6]),(0,[z0,z437,z2,z8,z4,z5,z6]),(0,[z0,z2,z8,z438,z4,z5,z6]),(0,[z0,z2,z8,z4,z439,z5,z6])],[(0,[z440,z0,z2,z8,z4,z5,z6]),(0,[z0,z441,z2,z8,z4,z5,z6]),(0,[z115,z2,z8,z4,z93,z5,z6]),(0,[z442,z0,z2,z8,z4,z5,z6]),(0,[z0,z2,z8,z443,z4,z5,z6])]],
   [[(0,[z444,z0,z2,z8,z4,z5,z6]),(0,[z30,z0,z1,z2,z4,z5,z6]),(0,[z0,z2,z8,z445,z4,z5,z6]),(0,[z59,z0,z2,z8,z257,z4,z5]),(0,[z0,z2,z8,z4,z5,z6,z446]),(0,[z0,z2,z35,z4,z5,z6,z240]),(0,[z0,z447,z2,z8,z4,z5,z6]),(0,[z0,z2,z8,z448,z4,z5,z6])],[(0,[z208,z0,z2,z8,z4,z5,z6]),(0,[z0,z449,z2,z8,z4,z5,z6]),(0,[z110,z0,z9,z2,z8,z4,z6]),(0,[z0,z2,z8,z4,z5,z6,z450]),(1,[z2,z8,z4,z5,z6,z148]),(0,[z0,z2,z451,z8,z4,z5,z6]),(0,[z0,z2,z8,z452,z4,z5,z6])],[(0,[z0,z2,z344,z3,z4,z5,z6]),(0,[z0,z2,z8,z4,z5,z6,z6]),(0,[z54,z0,z2,z4,z5,z6,z72]),(0,[z0,z2,z226,z131,z4,z5,z6]),(0,[z0,z2,z8,z453,z4,z5,z6]),(0,[z454,z0,z2,z8,z4,z5,z6]),(1,[z0,z2,z8,z257,z5,z124])],[(0,[z0,z266,z2,z8,z4,z5,z6]),(0,[z0,z1,z2,z31,z4,z5,z6]),(0,[z208,z2,z8,z4,z82,z5,z6]),(0,[z115,z0,z2,z35,z8,z4,z5]),(0,[z0,z2,z8,z455,z4,z5,z6]),(0,[z54,z54,z0,z2,z4,z5,z6]),(0,[z0,z2,z8,z4,z5,z6,z456]),(0,[z0,z2,z8,z4,z5,z6,z457]),(0,[z0,z2,z8,z4,z5,z458,z6]),(0,[z0,z2,z8,z4,z5,z6,z459])],[(0,[z0,z460,z2,z8,z4,z5,z6])],[(0,[z0,z461,z2,z8,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z13]),(0,[z0,z2,z8,z257,z5,z6,z124])],[(0,[z0,z2,z2,z8,z4,z5,z6]),(0,[z115,z0,z2,z8,z4,z5,z74]),(0,[z178,z0,z1,z2,z4,z5,z6]),(0,[z0,z180,z1,z2,z4,z5,z6]),(0,[z0,z2,z8,z4,z5,z6,z462]),(1,[z0,z2,z4,z5,z6,z463]),(0,[z0,z2,z8,z4,z5,z464,z6])],[(0,[z0,z2,z344,z8,z4,z5,z6]),(0,[z293,z0,z2,z3,z4,z5,z6]),(0,[z208,z41,z2,z8,z4,z5,z6]),(0,[z0,z2,z31,z8,z4,z5,z6]),(0,[z0,z2,z8,z4,z465,z5,z6]),(0,[z54,z0,z2,z4,z93,z5,z6]),(1,[z0,z128,z2,z8,z4,z6])]],
   [[(0,[z466,z0,z2,z8,z4,z5,z6]),(0,[z0,z467,z2,z8,z4,z5,z6]),(0,[z54,z0,z2,z4,z82,z5,z6]),(0,[z112,z115,z2,z8,z4,z5,z6]),(1,[z0,z2,z4,z5,z6,z468])],[(0,[z0,z2,z8,z469,z4,z5,z6]),(0,[z0,z470,z2,z8,z4,z5,z6]),(0,[z0,z76,z71,z8,z4,z5,z6])],[(0,[z471,z0,z2,z8,z4,z5,z6]),(0,[z472,z0,z2,z8,z4,z5,z6]),(0,[z0,z2,z8,z4,z5,z6,z473]),(0,[z0,z2,z8,z4,z474,z5,z6]),(0,[z0,z2,z8,z475,z4,z5,z6])],[(0,[z0,z2,z8,z476,z4,z5,z6]),(0,[z477,z0,z2,z8,z4,z5,z6]),(0,[z0,z2,z8,z4,z478,z5,z6])],[(0,[z208,z0,z2,z8,z81,z5,z6]),(0,[z479,z0,z2,z8,z4,z5,z6]),(0,[z0,z480,z2,z8,z4,z5,z6]),(1,[z0,z1,z4,z77,z5,z6]),(1,[z0,z8,z4,z5,z481,z6]),(0,[z122,z0,z9,z2,z8,z4,z6]),(0,[z0,z482,z2,z8,z257,z4,z6])],[(0,[z0,z1,z8,z4,z77,z5,z6])],[(0,[z86,z0,z76,z8,z4,z5,z6]),(1,[z0,z414,z2,z4,z5,z6]),(0,[z0,z2,z8,z4,z483,z5,z6])],[(0,[z0,z2,z8,z4,z5,z6,z484]),(1,[z18,z0,z1,z4,z5,z6]),(0,[z0,z2,z485,z8,z79,z4,z5]),(0,[z0,z2,z8,z81,z4,z5,z6]),(0,[z486,z0,z2,z8,z4,z5,z6]),(0,[z0,z71,z2,z8,z5,z6,z222]),(0,[z0,z185,z2,z8,z4,z5,z6]),(1,[z0,z193,z8,z4,z5,z6])]],
   [[(0,[z487,z0,z2,z8,z4,z5,z6]),(0,[z115,z0,z34,z2,z8,z4,z5]),(1,[z120,z0,z1,z4,z5,z6]),(0,[z286,z54,z0,z2,z4,z5,z6])],[(0,[z471,z54,z0,z2,z4,z5,z6]),(0,[z0,z2,z8,z4,z5,z6,z240])],[(1,[z0,z488,z2,z8,z4,z6]),(0,[z0,z2,z8,z489,z4,z5,z6]),(0,[z0,z225,z1,z2,z4,z5,z6]),(0,[z0,z2,z8,z4,z5,z6,z490]),(0,[z0,z2,z491,z8,z4,z5,z6])],[(0,[z110,z115,z2,z8,z4,z5,z6]),(0,[z0,z492,z2,z8,z4,z5,z6]),(0,[z493,z0,z2,z8,z4,z5,z6]),(1,[z0,z2,z8,z4,z5,z182]),(0,[z0,z362,z2,z8,z4,z5,z222]),(0,[z0,z2,z494,z8,z4,z5,z6])],[(0,[z0,z2,z299,z3,z8,z4,z5]),(0,[z0,z495,z2,z8,z4,z5,z6])],[(0,[z0,z2,z8,z4,z5,z6,z496]),(0,[z0,z2,z8,z4,z5,z497,z6]),(0,[z0,z2,z8,z4,z5,z6,z498]),(0,[z110,z0,z2,z8,z4,z126,z6]),(0,[z0,z2,z499,z8,z4,z5,z6]),(0,[z500,z0,z2,z8,z4,z5,z6]),(0,[z120,z0,z1,z2,z4,z5,z6]),(0,[z0,z2,z501,z8,z4,z5,z6]),(0,[z0,z502,z2,z8,z4,z5,z6])],[(0,[z486,z54,z0,z2,z4,z5,z6]),(0,[z54,z0,z2,z121,z4,z5,z6]),(0,[z0,z503,z2,z8,z4,z5,z6])],[(0,[z0,z2,z504,z8,z4,z5,z6]),(0,[z0,z76,z1,z2,z4,z5,z6]),(0,[z0,z2,z357,z4,z5,z6,z324]),(0,[z0,z505,z2,z8,z4,z5,z6])]],
   [[(0,[z0,z2,z506,z8,z4,z5,z6]),(0,[z0,z2,z26,z8,z257,z4,z5])],[(0,[z0,z2,z8,z4,z5,z32,z6]),(0,[z0,z2,z4,z77,z5,z6,z468]),(0,[z0,z2,z8,z4,z5,z6,z507]),(0,[z0,z2,z35,z8,z4,z5,z6]),(0,[z0,z2,z8,z4,z5,z6,z124])],[(1,[z0,z2,z109,z8,z5,z6]),(0,[z0,z2,z508,z8,z4,z5,z6]),(0,[z493,z54,z0,z2,z4,z5,z6]),(0,[z0,z2,z8,z4,z5,z210,z6]),(0,[z54,z0,z2,z258,z4,z5,z6]),(0,[z0,z88,z2,z8,z4,z6,z13])],[(0,[z509,z0,z2,z8,z4,z5,z6]),(0,[z0,z2,z8,z510,z4,z5,z6])],[(0,[z0,z511,z2,z8,z4,z5,z6]),(0,[z0,z2,z8,z4,z389,z5,z6]),(0,[z0,z512,z2,z8,z4,z5,z6]),(0,[z0,z513,z2,z8,z4,z5,z6]),(0,[z0,z88,z2,z8,z12,z4,z5])],[(0,[z0,z2,z8,z4,z5,z6,z514]),(0,[z0,z177,z8,z4,z5,z6,z324]),(0,[z0,z105,z2,z8,z4,z6,z22])],[],[(0,[z0,z2,z8,z4,z515,z5,z6]),(0,[z0,z1,z2,z81,z4,z5,z6]),(0,[z0,z105,z1,z2,z4,z5,z6]),(0,[z54,z0,z177,z2,z4,z5,z6]),(0,[z516,z0,z2,z8,z4,z5,z6]),(0,[z0,z2,z8,z4,z5,z6,z517])]],
   [[(0,[z0,z9,z1,z2,z4,z5,z6]),(0,[z0,z2,z8,z400,z4,z5,z6]),(0,[z0,z2,z8,z4,z5,z158,z6]),(0,[z0,z2,z518,z8,z121,z4,z5]),(0,[z0,z519,z2,z8,z4,z5,z6])],[(0,[z0,z2,z3,z8,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z240]),(0,[z54,z0,z2,z106,z4,z5,z6]),(0,[z0,z177,z2,z8,z4,z5,z324])],[(0,[z86,z0,z2,z8,z4,z5,z6]),(0,[z0,z2,z8,z79,z4,z5,z6]),(0,[z2,z8,z4,z93,z5,z126,z6]),(0,[z0,z2,z8,z4,z5,z6,z520]),(0,[z0,z1,z2,z4,z5,z6,z490])],[(0,[z0,z2,z8,z4,z5,z521,z6]),(0,[z0,z2,z8,z4,z5,z6,z522]),(0,[z0,z2,z8,z523,z4,z5,z6]),(0,[z524,z0,z2,z8,z4,z5,z6]),(0,[z54,z0,z492,z2,z4,z5,z6]),(1,[z120,z0,z8,z4,z6,z23]),(0,[z0,z525,z2,z8,z4,z5,z6])],[(0,[z0,z97,z2,z8,z4,z5,z6]),(0,[z120,z0,z8,z4,z5,z6,z23]),(0,[z0,z2,z8,z526,z4,z5,z6])],[],[(0,[z0,z2,z8,z4,z5,z527,z6]),(0,[z0,z2,z8,z528,z4,z5,z6]),(1,[z0,z325,z8,z4,z5,z6]),(0,[z0,z2,z8,z4,z5,z6,z529])],[(1,[z0,z2,z299,z8,z4,z5]),(0,[z54,z0,z2,z26,z4,z5,z6]),(0,[z0,z8,z159,z4,z5,z481,z6]),(0,[z0,z2,z8,z4,z5,z6,z22]),(0,[z0,z2,z8,z257,z4,z530,z6])]],
   [[(0,[z0,z2,z8,z531,z4,z5,z6]),(0,[z0,z2,z8,z4,z5,z532,z6]),(0,[z0,z2,z35,z8,z4,z5,z240])],[(0,[z86,z54,z0,z2,z4,z5,z6]),(0,[z112,z0,z38,z2,z8,z4,z5]),(0,[z0,z1,z2,z4,z5,z6,z124]),(1,[z0,z253,z2,z8,z4,z6])],[(0,[z0,z2,z8,z8,z4,z5,z6]),(0,[z0,z2,z8,z533,z4,z5,z6]),(0,[z115,z0,z38,z2,z8,z4,z5]),(0,[z0,z1,z2,z417,z4,z5,z6]),(0,[z120,z0,z1,z8,z4,z5,z6]),(0,[z0,z534,z2,z8,z4,z5,z6])],[],[(0,[z54,z51,z0,z2,z4,z5,z6]),(0,[z289,z0,z1,z2,z4,z5,z6]),(0,[z0,z88,z2,z8,z4,z5,z6]),(0,[z0,z2,z8,z535,z4,z5,z6])],[(0,[z0,z2,z8,z536,z4,z5,z6]),(0,[z0,z488,z2,z8,z79,z4,z6]),(0,[z0,z2,z8,z4,z5,z6,z537]),(1,[z54,z0,z2,z4,z5,z6]),(0,[z54,z0,z2,z35,z4,z5,z6]),(0,[z0,z2,z8,z4,z5,z538,z6]),(0,[z0,z76,z8,z58,z4,z5,z6]),(0,[z539,z0,z2,z8,z4,z5,z6])],[(0,[z0,z2,z8,z4,z5,z6,z540]),(1,[z208,z2,z8,z82,z5,z6]),(0,[z0,z2,z8,z121,z5,z241,z6])],[(0,[z0,z2,z8,z4,z5,z541,z6]),(0,[z0,z2,z8,z4,z5,z542,z6]),(0,[z0,z2,z8,z4,z543,z5,z6]),(0,[z0,z2,z544,z4,z5,z6,z324]),(0,[z0,z2,z8,z4,z545,z5,z6]),(0,[z0,z2,z8,z4,z5,z481,z6])]],
   [[(0,[z0,z2,z8,z546,z4,z5,z6]),(0,[z0,z2,z8,z4,z5,z6,z547]),(0,[z548,z0,z2,z8,z4,z5,z6]),(0,[z112,z0,z2,z8,z12,z4,z5]),(0,[z0,z2,z8,z4,z5,z6,z72])],[(0,[z0,z52,z2,z8,z81,z4,z6]),(0,[z2,z8,z4,z93,z5,z113,z6]),(0,[z0,z2,z549,z8,z4,z5,z6])],[(0,[z54,z0,z41,z2,z4,z5,z6]),(0,[z0,z1,z2,z79,z4,z5,z6]),(0,[z0,z488,z2,z8,z4,z5,z6]),(0,[z120,z110,z0,z2,z8,z4,z6]),(0,[z0,z2,z8,z4,z550,z5,z6]),(0,[z551,z0,z2,z8,z4,z5,z6]),(1,[z0,z362,z2,z8,z4,z5]),(0,[z0,z297,z2,z8,z4,z5,z6]),(0,[z0,z311,z2,z8,z4,z5,z6]),(0,[z0,z25,z2,z26,z8,z4,z5])],[(0,[z39,z0,z2,z8,z4,z5,z6]),(1,[z0,z29,z2,z8,z4,z5]),(0,[z0,z2,z8,z552,z4,z5,z6]),(0,[z114,z0,z1,z2,z4,z5,z6]),(0,[z54,z0,z1,z8,z4,z5,z6]),(0,[z130,z0,z2,z8,z4,z5,z6]),(0,[z0,z2,z8,z4,z5,z6,z222]),(0,[z0,z25,z2,z8,z4,z5,z6])],[(0,[z0,z396,z2,z8,z4,z5,z6]),(0,[z0,z2,z165,z8,z79,z5,z6]),(0,[z208,z51,z2,z8,z4,z5,z6]),(0,[z0,z2,z8,z553,z4,z5,z6]),(0,[z0,z2,z8,z4,z554,z5,z6]),(0,[z0,z555,z2,z8,z4,z5,z6]),(0,[z556,z0,z2,z8,z4,z5,z6])],[(0,[z0,z2,z8,z557,z4,z5,z6]),(0,[z0,z2,z8,z4,z93,z5,z6]),(0,[z0,z2,z8,z4,z56,z5,z6]),(0,[z0,z2,z8,z4,z558,z5,z6]),(0,[z0,z2,z8,z4,z5,z559,z6]),(0,[z560,z0,z2,z8,z4,z5,z6])],[(0,[z0,z2,z8,z561,z4,z5,z6]),(0,[z0,z2,z8,z4,z82,z5,z6]),(0,[z53,z0,z2,z8,z4,z5,z6]),(0,[z562,z0,z2,z8,z4,z5,z6]),(0,[z0,z563,z2,z8,z4,z5,z6])],[]],
   [[(0,[z54,z0,z2,z4,z5,z241,z6]),(0,[z0,z2,z8,z564,z4,z5,z6]),(0,[z0,z2,z565,z8,z4,z5,z6]),(0,[z0,z2,z26,z8,z5,z6,z124]),(0,[z0,z566,z2,z8,z4,z5,z6])],[(0,[z0,z2,z195,z4,z5,z6,z240]),(0,[z0,z2,z567,z8,z4,z5,z6])],[(0,[z0,z2,z8,z568,z4,z5,z6]),(0,[z51,z0,z2,z8,z82,z5,z6]),(0,[z0,z569,z2,z8,z4,z5,z6]),(0,[z0,z1,z2,z8,z4,z5,z6]),(0,[z54,z0,z2,z257,z4,z5,z6]),(0,[z54,z0,z34,z2,z4,z5,z6]),(0,[z0,z2,z159,z4,z5,z6,z72]),(0,[z0,z2,z8,z570,z4,z5,z6]),(0,[z0,z2,z8,z571,z4,z5,z6]),(1,[z0,z2,z8,z12,z4,z13])],[(0,[z0,z2,z8,z4,z572,z5,z6]),(0,[z208,z0,z2,z258,z8,z5,z6]),(0,[z363,z0,z2,z8,z4,z5,z6]),(0,[z0,z2,z8,z4,z5,z6,z573]),(0,[z0,z25,z2,z8,z257,z5,z6])],[(0,[z0,z574,z2,z8,z4,z5,z6]),(0,[z0,z2,z575,z8,z4,z5,z6]),(0,[z576,z0,z2,z8,z4,z5,z6]),(0,[z0,z2,z258,z159,z4,z5,z6])],[(0,[z86,z0,z3,z8,z4,z5,z6]),(0,[z0,z2,z8,z577,z4,z5,z6])],[(0,[z0,z2,z8,z578,z4,z5,z6]),(0,[z54,z0,z71,z2,z4,z5,z6]),(0,[z0,z2,z579,z8,z4,z5,z6]),(0,[z0,z2,z580,z8,z4,z5,z6])],[(1,[z0,z2,z485,z8,z4,z5]),(0,[z581,z0,z2,z8,z4,z5,z6]),(0,[z0,z2,z8,z174,z4,z5,z6]),(0,[z0,z582,z2,z8,z4,z5,z6]),(1,[z0,z2,z8,z4,z158,z6]),(0,[z0,z2,z8,z4,z5,z6,z583])]],
   [[(0,[z584,z0,z2,z8,z4,z5,z6]),(0,[z112,z0,z2,z8,z4,z5,z6]),(0,[z115,z0,z2,z26,z8,z4,z5]),(0,[z0,z2,z8,z4,z5,z585,z6]),(0,[z0,z2,z8,z4,z5,z530,z6])],[(0,[z0,z2,z8,z347,z4,z5,z6]),(0,[z115,z0,z2,z8,z4,z5,z6]),(0,[z0,z586,z2,z8,z4,z5,z6]),(0,[z587,z0,z2,z8,z4,z5,z6]),(0,[z588,z0,z2,z8,z4,z5,z6])],[(0,[z0,z2,z8,z4,z589,z5,z6]),(0,[z0,z2,z8,z62,z4,z6,z74]),(0,[z0,z2,z8,z4,z590,z5,z6]),(0,[z591,z0,z2,z8,z4,z5,z6]),(0,[z0,z325,z2,z8,z4,z5,z6]),(0,[z0,z2,z8,z4,z592,z5,z6]),(0,[z0,z2,z8,z4,z593,z5,z6])],[(0,[z0,z594,z2,z8,z4,z5,z6]),(0,[z53,z0,z2,z8,z4,z126,z6]),(0,[z0,z2,z8,z595,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z222]),(0,[z0,z2,z8,z4,z5,z596,z6]),(0,[z0,z88,z2,z8,z4,z5,z124]),(0,[z0,z597,z2,z8,z4,z5,z6])],[(0,[z598,z0,z2,z8,z4,z5,z6]),(0,[z0,z2,z8,z4,z5,z599,z6]),(0,[z112,z59,z0,z2,z8,z4,z5]),(0,[z54,z0,z2,z238,z4,z5,z6]),(0,[z0,z2,z600,z8,z4,z5,z6]),(0,[z0,z2,z601,z8,z4,z5,z6]),(0,[z0,z2,z8,z121,z4,z5,z6])],[(0,[z0,z2,z485,z8,z4,z5,z6]),(0,[z0,z29,z2,z8,z79,z4,z5]),(0,[z355,z0,z1,z2,z4,z5,z6]),(0,[z0,z90,z1,z2,z4,z5,z6]),(0,[z0,z2,z8,z4,z5,z6,z321]),(0,[z0,z2,z8,z602,z4,z5,z6]),(0,[z0,z603,z2,z8,z4,z5,z6]),(0,[z0,z311,z2,z8,z106,z4,z6])],[(0,[z0,z467,z2,z8,z79,z4,z6]),(0,[z0,z2,z8,z4,z5,z604,z6]),(0,[z54,z0,z2,z131,z4,z5,z6]),(0,[z0,z2,z8,z605,z4,z5,z6]),(0,[z0,z8,z58,z4,z5,z6,z324]),(0,[z0,z2,z606,z8,z4,z5,z6])],[(0,[z0,z2,z8,z4,z607,z5,z6]),(0,[z112,z54,z0,z2,z4,z5,z6]),(0,[z431,z54,z0,z2,z4,z5,z6]),(0,[z0,z414,z2,z8,z4,z5,z6]),(0,[z0,z2,z8,z4,z5,z6,z608]),(0,[z0,z609,z2,z8,z4,z5,z6])]],
   [[(0,[z51,z0,z2,z8,z81,z5,z6]),(0,[z0,z2,z8,z610,z4,z5,z6]),(1,[z0,z1,z2,z4,z5,z6]),(0,[z54,z0,z88,z2,z4,z5,z6]),(0,[z0,z2,z8,z611,z4,z5,z6]),(0,[z0,z2,z8,z4,z5,z612,z6])],[(0,[z208,z104,z0,z2,z8,z5,z6]),(0,[z0,z2,z8,z4,z5,z6,z613])],[(0,[z0,z253,z2,z8,z4,z5,z6]),(0,[z0,z34,z2,z8,z4,z5,z6]),(0,[z122,z0,z2,z8,z121,z5,z6]),(0,[z614,z0,z2,z8,z4,z5,z6])],[(1,[z293,z0,z2,z4,z5,z6]),(0,[z18,z0,z76,z8,z4,z5,z6]),(0,[z208,z54,z0,z2,z4,z5,z6]),(0,[z110,z0,z2,z8,z4,z5,z6]),(0,[z0,z2,z615,z8,z4,z5,z6]),(1,[z0,z185,z8,z4,z77,z6]),(0,[z0,z616,z2,z8,z4,z5,z6]),(0,[z0,z177,z2,z8,z257,z4,z5])],[(0,[z617,z0,z2,z8,z4,z5,z6]),(0,[z0,z2,z8,z347,z4,z5,z126]),(0,[z0,z618,z2,z8,z4,z5,z6]),(0,[z54,z0,z2,z4,z5,z6,z23])],[(0,[z619,z0,z2,z8,z4,z5,z6]),(0,[z30,z119,z2,z8,z4,z5,z6]),(0,[z0,z2,z8,z4,z5,z6,z463]),(1,[z0,z482,z2,z8,z4,z6])],[(0,[z620,z0,z2,z8,z4,z5,z6]),(0,[z115,z2,z8,z4,z5,z6,z74]),(0,[z621,z0,z2,z8,z4,z5,z6]),(0,[z0,z2,z8,z4,z622,z5,z6])],[(0,[z0,z2,z8,z4,z5,z6,z623]),(0,[z624,z0,z2,z8,z4,z5,z6]),(0,[z0,z2,z625,z8,z4,z5,z6]),(0,[z0,z2,z8,z4,z5,z6,z468]),(0,[z0,z2,z8,z106,z4,z5,z6])]],
   [[(0,[z30,z0,z2,z79,z4,z5,z6]),(0,[z0,z2,z8,z4,z77,z5,z15]),(0,[z0,z2,z58,z4,z5,z6,z463]),(1,[z0,z2,z258,z159,z5,z6]),(0,[z626,z0,z2,z8,z4,z5,z6]),(1,[z0,z105,z2,z106,z4,z6]),(0,[z0,z627,z2,z8,z4,z5,z6])],[(0,[z0,z2,z8,z628,z4,z5,z6]),(0,[z0,z2,z8,z4,z5,z629,z6]),(0,[z630,z0,z2,z8,z4,z5,z6]),(0,[z0,z631,z2,z8,z4,z5,z6]),(0,[z632,z0,z2,z8,z4,z5,z6])],[(0,[z53,z0,z105,z2,z8,z4,z6]),(0,[z633,z0,z2,z8,z4,z5,z6]),(0,[z0,z2,z8,z634,z4,z5,z6])],[(0,[z0,z1,z2,z445,z4,z5,z6]),(0,[z54,z0,z2,z58,z4,z5,z6]),(0,[z0,z635,z2,z8,z4,z5,z6]),(0,[z0,z2,z636,z8,z4,z5,z6])],[(0,[z0,z2,z8,z4,z5,z6,z637]),(0,[z54,z0,z38,z2,z4,z5,z6]),(0,[z638,z0,z2,z8,z4,z5,z6]),(0,[z0,z2,z8,z4,z639,z5,z6])],[(0,[z0,z2,z8,z4,z5,z640,z6]),(0,[z0,z146,z2,z8,z4,z6,z74]),(0,[z0,z2,z8,z4,z5,z6,z324]),(0,[z0,z8,z4,z123,z5,z6,z22]),(0,[z0,z9,z2,z8,z121,z4,z6]),(0,[z0,z2,z641,z8,z4,z5,z6])],[(0,[z54,z0,z2,z4,z5,z6,z74]),(0,[z0,z2,z8,z4,z5,z6,z642]),(0,[z54,z0,z105,z2,z4,z5,z6]),(0,[z122,z0,z2,z8,z4,z5,z6])],[(0,[z0,z2,z643,z8,z4,z5,z6]),(0,[z112,z0,z2,z8,z4,z5,z124]),(0,[z54,z0,z2,z12,z4,z5,z6]),(0,[z0,z2,z644,z8,z4,z5,z6]),(0,[z0,z2,z8,z4,z5,z6,z645]),(0,[z0,z646,z2,z8,z4,z5,z6])]],
   [[(0,[z304,z0,z2,z8,z4,z5,z6]),(0,[z30,z0,z2,z8,z4,z5,z6]),(0,[z0,z647,z2,z8,z4,z5,z6]),(0,[z0,z1,z2,z258,z4,z5,z6]),(0,[z0,z71,z2,z8,z4,z5,z6]),(0,[z120,z0,z2,z8,z4,z77,z6]),(0,[z0,z648,z2,z8,z4,z5,z6])],[(0,[z110,z0,z88,z2,z8,z4,z6]),(0,[z0,z2,z8,z649,z4,z5,z6]),(0,[z0,z34,z2,z8,z4,z5,z240]),(0,[z0,z2,z650,z8,z4,z5,z6])],[(0,[z0,z461,z2,z8,z79,z5,z6]),(0,[z0,z2,z8,z651,z4,z5,z6]),(0,[z0,z652,z2,z8,z4,z5,z6]),(0,[z653,z0,z2,z8,z4,z5,z6]),(1,[z0,z2,z8,z4,z5,z15])],[(1,[z0,z396,z2,z8,z4,z6]),(1,[z0,z2,z181,z4,z5,z6]),(0,[z0,z2,z8,z4,z654,z5,z6]),(0,[z2,z8,z4,z5,z6,z148,z222])],[(0,[z655,z0,z2,z8,z4,z5,z6]),(0,[z656,z0,z2,z8,z4,z5,z6]),(0,[z0,z2,z8,z4,z5,z124,z13])],[(0,[z122,z54,z0,z2,z4,z5,z6]),(0,[z0,z2,z8,z4,z5,z6,z61])],[(0,[z657,z0,z2,z8,z4,z5,z6]),(0,[z0,z2,z8,z658,z4,z5,z6]),(1,[z0,z2,z518,z8,z4,z5]),(0,[z0,z482,z2,z8,z4,z5,z6])],[(0,[z18,z0,z2,z8,z4,z5,z6]),(1,[z86,z0,z1,z4,z5,z6]),(0,[z208,z0,z71,z2,z8,z5,z6]),(0,[z0,z2,z8,z659,z4,z5,z6]),(0,[z0,z2,z8,z660,z4,z5,z6]),(1,[z0,z2,z8,z4,z530,z6]),(0,[z0,z2,z661,z8,z4,z5,z6])]],
   [[(0,[z0,z2,z125,z8,z4,z5,z6]),(0,[z0,z2,z662,z8,z4,z5,z6]),(0,[z54,z0,z2,z4,z5,z126,z6]),(0,[z59,z0,z88,z2,z8,z4,z5]),(0,[z0,z2,z8,z4,z663,z5,z6])],[(0,[z664,z0,z2,z8,z4,z5,z6]),(0,[z0,z2,z8,z665,z4,z5,z6]),(0,[z54,z0,z1,z2,z4,z5,z6]),(0,[z0,z76,z8,z238,z4,z5,z6]),(0,[z0,z666,z2,z8,z4,z5,z6]),(0,[z0,z2,z8,z4,z56,z6,z222]),(0,[z0,z2,z8,z4,z667,z5,z6])],[(0,[z668,z0,z2,z8,z4,z5,z6]),(0,[z110,z2,z8,z4,z5,z126,z6]),(0,[z0,z9,z2,z8,z5,z241,z6])],[(1,[z0,z314,z8,z4,z5,z6]),(0,[z0,z2,z8,z669,z4,z5,z6])],[(1,[z0,z467,z2,z8,z4,z6]),(0,[z30,z0,z2,z31,z4,z5,z6]),(0,[z670,z0,z2,z8,z4,z5,z6]),(0,[z0,z2,z8,z81,z4,z32,z6]),(0,[z0,z2,z404,z8,z4,z5,z6]),(0,[z0,z2,z8,z4,z671,z5,z6])],[(1,[z0,z266,z2,z8,z4,z6]),(0,[z18,z41,z2,z8,z4,z5,z6]),(0,[z0,z2,z672,z8,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z324]),(1,[z0,z90,z2,z5,z6,z72]),(0,[z0,z38,z88,z2,z8,z4,z5])],[(0,[z208,z0,z1,z2,z4,z5,z6]),(0,[z2,z8,z4,z5,z113,z6,z74]),(0,[z112,z2,z8,z4,z5,z113,z6]),(1,[z0,z1,z4,z5,z6,z222]),(0,[z673,z0,z2,z8,z4,z5,z6]),(0,[z120,z0,z2,z8,z4,z6,z23]),(0,[z0,z297,z2,z8,z4,z77,z5]),(1,[z0,z2,z35,z4,z5,z240]),(0,[z0,z2,z674,z8,z4,z5,z6]),(0,[z0,z2,z8,z4,z5,z241,z6]),(0,[z122,z0,z9,z2,z8,z5,z6]),(0,[z675,z0,z2,z8,z4,z5,z6])],[(1,[z0,z461,z2,z8,z5,z6]),(0,[z110,z0,z105,z2,z8,z4,z6]),(0,[z0,z1,z8,z4,z5,z6,z222]),(0,[z676,z0,z2,z8,z4,z5,z6]),(0,[z0,z239,z2,z8,z4,z5,z6]),(0,[z0,z2,z8,z4,z92,z5,z6]),(0,[z0,z2,z8,z4,z5,z6,z677])]],
   [[(0,[z0,z1,z2,z2,z4,z5,z6]),(0,[z54,z0,z2,z4,z77,z5,z6]),(0,[z678,z0,z2,z8,z4,z5,z6]),(0,[z0,z2,z8,z257,z4,z5,z6]),(0,[z0,z2,z8,z4,z5,z6,z50])],[(0,[z0,z679,z2,z8,z4,z5,z6])],[(0,[z0,z80,z2,z8,z4,z5,z6]),(1,[z0,z2,z544,z4,z5,z6]),(0,[z0,z2,z680,z8,z4,z5,z6]),(1,[z0,z8,z4,z123,z5,z6])],[(0,[z0,z2,z8,z4,z681,z5,z6]),(0,[z0,z1,z2,z35,z4,z5,z6]),(0,[z0,z2,z8,z4,z5,z6,z682]),(1,[z0,z311,z2,z4,z6,z22])],[(0,[z0,z2,z8,z4,z683,z5,z6]),(0,[z54,z0,z2,z159,z4,z5,z6])],[(0,[z86,z0,z41,z8,z4,z5,z6]),(0,[z0,z2,z217,z8,z4,z5,z6]),(0,[z53,z120,z0,z2,z8,z4,z6])],[(0,[z0,z684,z2,z8,z4,z5,z6]),(1,[z0,z177,z8,z4,z5,z324]),(0,[z0,z2,z8,z544,z4,z5,z6]),(0,[z0,z8,z4,z92,z5,z6,z240]),(0,[z0,z2,z8,z4,z5,z6,z685])],[(0,[z304,z0,z2,z3,z8,z5,z6]),(0,[z0,z2,z8,z4,z5,z6,z686]),(0,[z471,z0,z1,z2,z4,z5,z6]),(0,[z0,z2,z8,z4,z687,z5,z6])]],
   [[(0,[z0,z2,z8,z4,z5,z688,z6]),(0,[z0,z2,z8,z4,z689,z5,z6]),(1,[z115,z2,z8,z4,z5,z74]),(0,[z120,z0,z185,z8,z4,z5,z6])],[(0,[z0,z2,z8,z4,z5,z6,z690]),(0,[z0,z2,z8,z4,z5,z691,z6]),(0,[z0,z2,z8,z4,z5,z692,z6]),(0,[z54,z120,z0,z2,z4,z5,z6]),(1,[z0,z71,z8,z131,z5,z6]),(0,[z0,z693,z2,z8,z4,z5,z6]),(0,[z27,z0,z2,z8,z4,z5,z6])],[(0,[z0,z1,z177,z8,z4,z5,z6]),(0,[z0,z311,z2,z4,z5,z6,z22]),(0,[z0,z2,z694,z8,z4,z5,z6])],[(0,[z0,z2,z8,z695,z4,z5,z6]),(0,[z0,z2,z8,z4,z5,z6,z696]),(0,[z0,z697,z2,z8,z4,z5,z6]),(0,[z0,z2,z698,z8,z4,z5,z6])],[(0,[z115,z0,z2,z8,z12,z4,z5]),(0,[z0,z699,z2,z8,z4,z5,z6]),(0,[z0,z185,z1,z2,z4,z5,z6]),(0,[z0,z2,z8,z131,z4,z5,z6]),(0,[z104,z0,z8,z4,z5,z6,z222]),(0,[z0,z700,z2,z8,z4,z5,z6]),(0,[z0,z2,z8,z701,z4,z5,z6]),(0,[z0,z2,z518,z8,z4,z5,z6]),(0,[z0,z2,z8,z4,z5,z6,z702])],[(0,[z0,z2,z8,z4,z5,z6,z703]),(0,[z0,z2,z226,z8,z4,z5,z6]),(0,[z0,z8,z4,z77,z5,z6,z23]),(0,[z704,z0,z2,z8,z4,z5,z6])],[(0,[z705,z0,z2,z8,z4,z5,z6]),(0,[z53,z0,z2,z8,z4,z93,z6]),(0,[z0,z1,z2,z4,z5,z241,z6]),(0,[z0,z2,z8,z4,z5,z6,z294]),(0,[z59,z0,z2,z8,z4,z5,z13])],[(0,[z0,z0,z2,z8,z4,z5,z6]),(0,[z51,z0,z2,z258,z8,z5,z6]),(0,[z54,z0,z2,z195,z4,z5,z6]),(0,[z0,z2,z106,z4,z5,z6,z22]),(0,[z0,z2,z8,z706,z4,z5,z6])]]]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkB : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z8,z4,z707,z5,z6])],[(0,[z119,z461,z2,z79,z5,z6]),(0,[z0,z8,z4,z5,z6,z708]),(0,[z0,z2,z709,z4,z5,z6]),(0,[z0,z710,z2,z4,z5,z6])],[(0,[z0,z2,z711,z4,z5,z6]),(0,[z355,z2,z31,z4,z5,z6])],[(0,[z0,z185,z8,z4,z6,z708]),(0,[z712,z0,z2,z8,z4,z5])],[(0,[z0,z713,z8,z4,z5,z6]),(0,[z0,z71,z8,z5,z6,z714]),(0,[z0,z715,z2,z8,z4,z6]),(0,[z0,z2,z716,z8,z5,z124])],[(0,[z119,z2,z717,z4,z5,z6]),(0,[z115,z0,z2,z8,z62,z4]),(0,[z0,z2,z4,z5,z6,z718]),(0,[z0,z2,z719,z4,z5,z6]),(0,[z0,z2,z8,z452,z4,z13])],[(0,[z0,z2,z8,z4,z5,z720]),(0,[z0,z721,z8,z4,z5,z6]),(0,[z0,z722,z8,z4,z5,z6])],[(0,[z115,z2,z37,z8,z4,z5]),(0,[z477,z0,z1,z4,z5,z6]),(0,[z54,z2,z4,z5,z6,z148]),(0,[z59,z27,z2,z8,z4,z5]),(0,[z0,z38,z2,z8,z4,z249])]],
   [[(0,[z0,z723,z8,z4,z5,z6]),(0,[z0,z25,z1,z177,z4,z5]),(0,[z59,z54,z0,z58,z4,z5]),(1,[z27,z2,z8,z12,z4])],[(0,[z0,z724,z8,z4,z5,z6]),(0,[z110,z173,z2,z8,z4,z126]),(0,[z0,z1,z4,z725,z5,z6]),(0,[z0,z2,z726,z4,z5,z6]),(0,[z0,z2,z8,z4,z5,z727]),(0,[z0,z2,z8,z4,z5,z15]),(0,[z0,z2,z8,z4,z5,z728])],[(0,[z0,z2,z181,z4,z5,z6]),(0,[z0,z173,z2,z8,z4,z5]),(0,[z54,z27,z2,z4,z5,z6]),(0,[z0,z226,z4,z5,z6,z222]),(0,[z0,z177,z8,z4,z5,z10])],[(0,[z0,z729,z8,z4,z5,z6]),(0,[z0,z730,z2,z8,z4,z5]),(0,[z286,z0,z2,z75,z5,z6]),(0,[z54,z0,z71,z131,z5,z6]),(0,[z0,z2,z8,z4,z5,z731])],[(0,[z86,z304,z2,z8,z5,z6]),(0,[z304,z0,z266,z2,z8,z6]),(0,[z0,z4,z77,z5,z6,z732]),(0,[z0,z2,z8,z4,z5,z733]),(0,[z0,z8,z58,z4,z5,z450]),(0,[z0,z2,z8,z734,z5,z6])],[(0,[z0,z2,z8,z4,z5,z735]),(0,[z28,z295,z2,z4,z5,z6]),(0,[z0,z2,z106,z4,z210,z6])],[(0,[z0,z8,z4,z5,z736,z6]),(0,[z54,z0,z1,z4,z5,z6]),(0,[z54,z120,z0,z4,z6,z23]),(0,[z0,z2,z8,z737,z4,z5]),(0,[z0,z2,z8,z4,z530,z6])],[(0,[z738,z1,z2,z4,z5,z6])]],
   [[(0,[z0,z2,z4,z5,z6,z739]),(0,[z119,z29,z2,z79,z4,z5]),(0,[z0,z2,z717,z4,z5,z6]),(0,[z30,z0,z80,z4,z5,z6]),(0,[z0,z2,z8,z4,z740,z6]),(0,[z54,z110,z2,z4,z126,z6]),(0,[z0,z2,z741,z8,z4,z5]),(0,[z0,z128,z1,z2,z4,z6]),(0,[z0,z2,z742,z8,z4,z13])],[(0,[z0,z1,z4,z5,z541,z6]),(0,[z0,z2,z8,z4,z743,z6]),(0,[z54,z0,z643,z4,z5,z6]),(0,[z0,z1,z4,z545,z5,z6]),(0,[z54,z0,z4,z123,z5,z6])],[(0,[z228,z0,z1,z4,z5,z6]),(0,[z119,z80,z79,z4,z5,z6]),(0,[z27,z38,z2,z8,z4,z5])],[(0,[z0,z2,z8,z744,z5,z6]),(0,[z745,z0,z2,z4,z5,z6]),(0,[z0,z271,z1,z4,z5,z6]),(0,[z0,z2,z8,z746,z5,z6]),(0,[z0,z185,z8,z4,z339,z6]),(0,[z0,z2,z8,z4,z483,z13]),(0,[z0,z747,z2,z8,z121,z6])],[(0,[z0,z396,z2,z344,z4,z6]),(0,[z304,z0,z2,z299,z8,z5]),(0,[z0,z467,z2,z485,z8,z4]),(0,[z0,z38,z88,z1,z2,z4]),(0,[z0,z90,z2,z5,z6,z72]),(0,[z748,z2,z8,z4,z5,z6])],[(0,[z0,z2,z749,z4,z5,z6]),(0,[z0,z2,z750,z4,z5,z6]),(0,[z0,z52,z2,z8,z4,z216]),(0,[z1,z4,z5,z6,z148,z222]),(1,[z0,z2,z5,z751,z6]),(0,[z0,z2,z752,z4,z5,z6])],[(0,[z86,z18,z1,z4,z5,z6]),(0,[z0,z2,z344,z109,z5,z6]),(0,[z0,z2,z8,z4,z5,z753]),(0,[z2,z8,z4,z5,z113,z514]),(0,[z0,z1,z2,z257,z5,z124]),(0,[z54,z0,z76,z4,z5,z6]),(0,[z754,z2,z8,z4,z5,z6]),(0,[z0,z8,z4,z77,z6,z708]),(0,[z755,z0,z2,z4,z5,z6])],[(0,[z0,z2,z8,z4,z756,z6]),(0,[z0,z2,z165,z8,z5,z6]),(0,[z0,z34,z2,z94,z4,z5]),(0,[z0,z1,z2,z757,z4,z5])]],
   [[(0,[z115,z2,z336,z8,z4,z5]),(0,[z112,z2,z8,z4,z5,z758]),(0,[z0,z759,z2,z8,z4,z6]),(0,[z54,z0,z2,z760,z5,z6]),(0,[z0,z2,z8,z4,z761,z6]),(0,[z59,z0,z8,z58,z4,z5]),(0,[z0,z239,z195,z4,z5,z6])],[(0,[z0,z762,z2,z8,z4,z6]),(0,[z54,z0,z467,z2,z4,z6]),(0,[z0,z2,z8,z4,z5,z763]),(0,[z2,z8,z4,z764,z5,z6]),(0,[z178,z2,z417,z4,z5,z6]),(0,[z0,z8,z4,z123,z5,z6]),(0,[z104,z8,z5,z6,z148,z222]),(0,[z27,z2,z8,z12,z4,z5])],[(0,[z86,z287,z8,z4,z5,z6]),(0,[z54,z0,z338,z4,z5,z6]),(0,[z0,z2,z4,z5,z6,z765]),(0,[z0,z90,z2,z5,z751,z6])],[(0,[z0,z488,z1,z2,z4,z6]),(0,[z0,z766,z1,z2,z4,z6]),(0,[z0,z2,z8,z4,z5,z767]),(0,[z0,z177,z357,z4,z5,z324])],[(0,[z86,z54,z3,z4,z5,z6]),(0,[z119,z2,z485,z79,z4,z5]),(0,[z0,z768,z8,z4,z5,z6]),(0,[z0,z8,z4,z77,z262,z6]),(0,[z0,z76,z8,z4,z56,z6]),(0,[z0,z2,z769,z4,z5,z6])],[(0,[z0,z1,z4,z572,z5,z6]),(0,[z0,z76,z63,z4,z5,z6]),(0,[z0,z2,z8,z4,z56,z182]),(0,[z0,z177,z8,z4,z5,z324]),(0,[z0,z2,z770,z4,z5,z6]),(0,[z0,z2,z742,z8,z4,z6])],[(0,[z0,z266,z2,z344,z4,z6]),(0,[z0,z2,z63,z4,z5,z182]),(0,[z0,z771,z8,z4,z5,z6]),(0,[z0,z2,z772,z4,z5,z6]),(0,[z0,z773,z2,z8,z4,z5]),(0,[z0,z774,z8,z4,z5,z6])],[(0,[z0,z2,z775,z8,z5,z6]),(0,[z110,z2,z8,z4,z126,z6]),(0,[z115,z2,z8,z62,z4,z5]),(0,[z0,z2,z716,z8,z4,z5])]],
   [[(0,[z110,z693,z2,z8,z4,z6]),(0,[z0,z1,z58,z4,z5,z6]),(1,[z0,z713,z4,z5,z6]),(0,[z0,z71,z8,z131,z5,z6])],[(0,[z0,z2,z8,z4,z5,z776]),(0,[z115,z0,z1,z177,z4,z5])],[(0,[z0,z777,z2,z8,z4,z6]),(0,[z54,z0,z185,z4,z77,z6]),(0,[z0,z2,z8,z4,z5,z778]),(0,[z0,z779,z2,z8,z4,z5]),(0,[z0,z780,z2,z4,z5,z6])],[(0,[z0,z2,z8,z781,z4,z6]),(1,[z0,z128,z1,z4,z6]),(0,[z0,z8,z4,z5,z6,z714]),(0,[z0,z38,z2,z8,z4,z334])],[(0,[z0,z1,z4,z590,z5,z6]),(0,[z120,z0,z1,z4,z77,z6]),(0,[z0,z1,z4,z592,z5,z6]),(0,[z0,z2,z258,z316,z5,z6]),(0,[z782,z0,z2,z8,z4,z5]),(0,[z120,z0,z2,z8,z4,z61]),(0,[z59,z0,z2,z8,z4,z530]),(0,[z783,z0,z2,z4,z5,z6])],[(0,[z0,z2,z784,z4,z5,z6]),(1,[z2,z8,z4,z785,z6]),(0,[z0,z2,z8,z4,z530,z124])],[(0,[z39,z0,z396,z2,z8,z4]),(0,[z0,z2,z8,z4,z786,z6]),(0,[z0,z2,z8,z4,z787,z6]),(0,[z0,z1,z71,z131,z5,z6])],[(0,[z0,z2,z788,z4,z5,z6]),(0,[z115,z2,z8,z4,z5,z758]),(0,[z0,z1,z96,z4,z5,z6])]],
   [[(0,[z0,z789,z2,z8,z5,z6]),(0,[z0,z2,z8,z4,z5,z790]),(0,[z0,z71,z662,z8,z5,z6]),(0,[z2,z8,z347,z4,z93,z5]),(0,[z2,z8,z4,z5,z758,z74]),(0,[z0,z1,z4,z5,z604,z6]),(0,[z0,z2,z259,z4,z5,z6]),(0,[z0,z791,z2,z8,z4,z6]),(0,[z0,z2,z8,z121,z241,z6]),(0,[z0,z447,z2,z8,z4,z13])],[(0,[z0,z2,z792,z4,z5,z6]),(0,[z0,z793,z2,z8,z4,z6]),(0,[z27,z2,z8,z4,z5,z6]),(0,[z110,z603,z2,z8,z4,z6]),(0,[z0,z1,z652,z4,z5,z6]),(0,[z676,z0,z1,z4,z5,z6]),(0,[z0,z794,z8,z4,z5,z6])],[(0,[z0,z1,z534,z4,z5,z6]),(0,[z130,z76,z8,z4,z5,z6]),(0,[z104,z0,z8,z5,z182,z222]),(0,[z0,z311,z193,z4,z6,z22])],[(0,[z0,z314,z485,z8,z4,z5]),(0,[z0,z2,z795,z8,z4,z5]),(1,[z2,z8,z4,z5,z758]),(0,[z0,z128,z1,z8,z4,z6]),(0,[z130,z2,z8,z4,z5,z182]),(0,[z796,z0,z2,z4,z5,z6])],[(0,[z39,z54,z0,z2,z4,z5]),(0,[z0,z2,z797,z4,z5,z6]),(0,[z0,z1,z71,z5,z6,z294]),(0,[z0,z185,z297,z8,z4,z77]),(0,[z0,z177,z8,z798,z4,z5])],[(0,[z0,z2,z8,z4,z799,z6]),(0,[z0,z1,z7,z4,z5,z6]),(0,[z0,z2,z8,z257,z530,z124])],[(0,[z0,z1,z239,z4,z5,z6]),(0,[z0,z1,z4,z132,z5,z6]),(0,[z0,z2,z800,z8,z5,z6])],[(0,[z0,z2,z801,z4,z5,z6]),(0,[z0,z1,z4,z5,z6,z463]),(0,[z0,z2,z518,z8,z121,z241])]],
   [[(0,[z0,z802,z8,z4,z5,z6]),(0,[z54,z0,z2,z217,z4,z5]),(0,[z115,z2,z636,z8,z4,z5]),(0,[z0,z2,z8,z4,z56,z6])],[(0,[z54,z0,z2,z4,z32,z6]),(0,[z0,z2,z803,z4,z5,z6]),(0,[z0,z1,z4,z5,z6,z468]),(0,[z0,z2,z63,z4,z5,z6]),(0,[z0,z25,z2,z8,z116,z5]),(0,[z0,z8,z4,z804,z5,z6])],[(0,[z0,z805,z8,z4,z5,z6]),(0,[z2,z8,z4,z93,z6,z199]),(0,[z120,z0,z1,z4,z6,z23]),(0,[z0,z713,z2,z4,z5,z6]),(0,[z0,z806,z8,z4,z5,z6])],[(0,[z0,z1,z359,z4,z5,z6]),(0,[z0,z128,z76,z8,z4,z6])],[(0,[z0,z2,z807,z4,z5,z6]),(0,[z119,z2,z417,z4,z5,z6]),(0,[z0,z180,z2,z4,z5,z490]),(0,[z54,z0,z2,z4,z799,z6]),(0,[z0,z414,z2,z4,z5,z15]),(0,[z0,z2,z808,z4,z5,z6]),(0,[z0,z2,z8,z4,z809,z6])],[(0,[z0,z2,z8,z810,z5,z6]),(0,[z0,z2,z811,z8,z4,z5]),(0,[z108,z0,z80,z4,z5,z6]),(0,[z104,z0,z253,z8,z6,z222]),(0,[z0,z297,z2,z4,z5,z468])],[(0,[z119,z0,z80,z4,z5,z6]),(0,[z0,z2,z8,z4,z812,z6]),(0,[z253,z2,z8,z4,z6,z148])],[(0,[z0,z2,z165,z485,z8,z5]),(0,[z104,z54,z0,z5,z6,z222]),(0,[z54,z0,z2,z4,z56,z6]),(0,[z54,z0,z2,z4,z5,z61]),(0,[z813,z2,z8,z4,z5,z6]),(0,[z0,z2,z814,z4,z5,z6]),(0,[z0,z2,z815,z4,z5,z6]),(0,[z27,z88,z2,z8,z4,z6])]],
   [[(0,[z0,z258,z159,z5,z481,z6])],[(0,[z0,z2,z344,z299,z4,z5]),(0,[z39,z0,z266,z2,z8,z4]),(0,[z0,z2,z8,z4,z5,z816]),(0,[z0,z2,z4,z5,z6,z817]),(0,[z0,z818,z2,z8,z4,z5]),(0,[z0,z2,z8,z4,z819,z6]),(0,[z0,z2,z159,z75,z5,z6]),(0,[z0,z2,z8,z4,z820,z6])],[(0,[z86,z39,z3,z8,z4,z5]),(0,[z0,z2,z8,z4,z5,z821]),(0,[z822,z0,z2,z8,z4,z6]),(0,[z0,z2,z8,z4,z5,z216])],[(0,[z0,z823,z2,z8,z4,z6]),(0,[z0,z824,z2,z8,z4,z5]),(0,[z278,z0,z1,z4,z5,z6]),(0,[z0,z1,z649,z4,z5,z6])],[(0,[z119,z2,z79,z4,z5,z6]),(0,[z0,z29,z1,z2,z4,z5]),(0,[z0,z461,z467,z2,z8,z6]),(0,[z0,z2,z825,z8,z4,z5]),(0,[z0,z1,z4,z5,z826,z6])],[(0,[z827,z0,z2,z4,z5,z6]),(0,[z122,z0,z9,z2,z8,z6]),(0,[z27,z2,z8,z12,z4,z13])],[(0,[z0,z828,z2,z8,z4,z6]),(0,[z112,z2,z8,z4,z5,z412]),(0,[z0,z311,z2,z4,z6,z127])],[(0,[z163,z0,z1,z4,z5,z6]),(0,[z0,z177,z567,z8,z4,z5]),(0,[z0,z2,z35,z737,z4,z5])]],
   [[(0,[z2,z63,z4,z5,z6,z148]),(0,[z120,z0,z2,z8,z4,z15]),(0,[z0,z8,z4,z829,z5,z6]),(0,[z0,z2,z830,z4,z5,z6]),(0,[z27,z2,z8,z4,z5,z124])],[(0,[z119,z467,z2,z79,z4,z6]),(0,[z831,z0,z2,z8,z4,z5])],[(0,[z39,z0,z2,z8,z4,z5]),(0,[z208,z1,z2,z82,z5,z6]),(0,[z0,z253,z2,z63,z4,z6]),(0,[z0,z2,z832,z4,z5,z6]),(0,[z0,z2,z8,z4,z833,z6]),(0,[z0,z834,z2,z8,z4,z6]),(0,[z0,z2,z835,z4,z5,z6])],[(0,[z293,z0,z2,z109,z5,z6]),(0,[z53,z54,z2,z4,z93,z6]),(0,[z0,z1,z4,z56,z6,z222]),(0,[z0,z2,z8,z4,z6,z708]),(0,[z0,z9,z747,z2,z8,z6])],[(0,[z2,z836,z8,z4,z5,z6]),(0,[z0,z2,z4,z5,z6,z837]),(0,[z0,z2,z8,z4,z5,z838]),(0,[z208,z700,z2,z8,z5,z6]),(0,[z0,z839,z2,z8,z4,z6]),(0,[z0,z2,z840,z4,z5,z6]),(0,[z0,z2,z8,z268,z241,z6])],[(0,[z355,z97,z2,z4,z5,z6]),(0,[z0,z1,z354,z4,z5,z6]),(0,[z0,z2,z841,z8,z4,z5])],[(0,[z208,z2,z8,z360,z5,z6]),(0,[z0,z266,z2,z109,z8,z6]),(0,[z120,z0,z1,z4,z6,z127]),(0,[z120,z0,z8,z4,z6,z391])],[(0,[z0,z314,z181,z4,z5,z6]),(0,[z0,z1,z2,z842,z5,z6]),(0,[z104,z0,z8,z5,z6,z222]),(0,[z0,z843,z2,z8,z4,z6])]],
   [[(0,[z59,z0,z143,z8,z4,z5]),(0,[z0,z1,z4,z213,z5,z6]),(0,[z0,z2,z8,z4,z5,z844]),(0,[z0,z4,z92,z5,z6,z463])],[(0,[z0,z1,z214,z4,z5,z6]),(0,[z0,z845,z2,z8,z5,z6]),(0,[z0,z846,z8,z4,z5,z6]),(0,[z0,z2,z8,z4,z5,z847]),(0,[z112,z54,z2,z4,z5,z113]),(0,[z0,z1,z4,z92,z5,z6]),(0,[z0,z185,z4,z77,z6,z468]),(0,[z0,z2,z4,z5,z6,z848])],[(0,[z86,z417,z8,z4,z5,z6]),(0,[z0,z849,z2,z4,z5,z6]),(0,[z431,z0,z1,z4,z5,z6]),(0,[z0,z1,z193,z4,z5,z6]),(0,[z371,z0,z1,z4,z5,z6]),(0,[z493,z0,z2,z4,z389,z6]),(0,[z0,z850,z2,z8,z4,z5]),(0,[z27,z2,z8,z12,z4,z6])],[(0,[z0,z1,z2,z217,z4,z5]),(0,[z0,z1,z512,z4,z5,z6]),(0,[z0,z1,z2,z4,z851,z6]),(0,[z0,z2,z8,z4,z852,z6]),(0,[z0,z63,z4,z5,z481,z6]),(0,[z0,z362,z2,z63,z4,z5]),(0,[z0,z2,z853,z4,z5,z6]),(0,[z0,z2,z854,z4,z5,z6])],[(0,[z0,z1,z2,z4,z32,z6]),(0,[z120,z0,z1,z4,z55,z6]),(0,[z0,z855,z2,z8,z4,z6]),(0,[z0,z2,z8,z5,z751,z6]),(0,[z0,z34,z2,z737,z4,z5])],[(0,[z0,z185,z354,z8,z4,z6])],[(0,[z0,z856,z2,z8,z4,z5]),(0,[z0,z857,z2,z8,z4,z6]),(0,[z14,z0,z1,z4,z5,z6]),(0,[z110,z2,z8,z347,z4,z5]),(0,[z0,z1,z2,z12,z4,z13]),(0,[z0,z2,z4,z5,z6,z175]),(0,[z104,z0,z362,z8,z5,z222]),(0,[z0,z2,z5,z751,z6,z72])],[(0,[z0,z2,z8,z4,z5,z858]),(0,[z122,z0,z2,z8,z6,z64]),(0,[z0,z311,z4,z123,z6,z22])]],
   [[(0,[z0,z2,z8,z4,z859,z6]),(0,[z54,z115,z2,z4,z5,z74]),(0,[z115,z2,z8,z62,z4,z6]),(0,[z0,z1,z156,z4,z5,z6]),(0,[z0,z2,z195,z4,z5,z321]),(0,[z2,z8,z4,z5,z182,z148]),(0,[z0,z2,z33,z4,z158,z6]),(0,[z0,z860,z8,z4,z5,z6]),(0,[z0,z2,z861,z4,z5,z6])],[(0,[z0,z2,z8,z4,z862,z6])],[(0,[z0,z1,z4,z5,z688,z6]),(0,[z0,z1,z694,z4,z5,z6]),(0,[z0,z2,z863,z4,z5,z6])],[(0,[z112,z2,z8,z4,z5,z113]),(0,[z0,z1,z2,z4,z158,z6]),(0,[z0,z1,z235,z4,z5,z6]),(0,[z54,z0,z2,z4,z5,z15]),(0,[z0,z414,z297,z2,z4,z5])],[(0,[z0,z2,z8,z665,z241,z6]),(0,[z0,z1,z177,z4,z5,z13]),(0,[z0,z1,z238,z4,z5,z6])],[(0,[z0,z2,z864,z4,z5,z6]),(0,[z0,z314,z467,z8,z4,z6]),(0,[z0,z2,z865,z4,z5,z6]),(0,[z0,z1,z4,z5,z6,z696]),(0,[z866,z0,z1,z2,z5,z6]),(0,[z0,z1,z4,z5,z6,z732]),(0,[z0,z362,z2,z8,z4,z56]),(0,[z0,z177,z2,z8,z4,z158])],[(0,[z18,z0,z344,z4,z5,z6]),(0,[z0,z2,z8,z4,z5,z867]),(0,[z0,z2,z8,z4,z868,z6]),(0,[z0,z482,z1,z2,z4,z6]),(0,[z869,z2,z8,z4,z5,z6]),(0,[z54,z0,z177,z4,z5,z324])],[(0,[z0,z2,z8,z764,z5,z6]),(0,[z0,z870,z2,z8,z4,z6])]],
   [[(0,[z0,z2,z871,z4,z5,z6]),(0,[z0,z1,z224,z4,z5,z6]),(0,[z208,z14,z2,z8,z5,z6]),(0,[z0,z2,z872,z4,z5,z6]),(0,[z54,z0,z2,z4,z530,z6]),(0,[z0,z2,z259,z4,z5,z182])],[(0,[z0,z1,z332,z4,z5,z6]),(0,[z120,z0,z1,z121,z4,z6]),(0,[z0,z34,z2,z445,z4,z5]),(0,[z0,z1,z147,z4,z5,z6]),(0,[z130,z71,z2,z8,z5,z6]),(0,[z0,z311,z2,z4,z809,z6])],[(0,[z295,z2,z79,z4,z5,z6]),(0,[z53,z2,z8,z4,z785,z6]),(0,[z2,z8,z4,z93,z785,z6]),(0,[z0,z185,z1,z4,z77,z6]),(0,[z0,z1,z297,z4,z5,z6]),(0,[z0,z1,z4,z5,z10,z6]),(0,[z0,z90,z2,z5,z6,z294])],[(0,[z0,z2,z873,z4,z5,z6]),(0,[z54,z0,z128,z2,z4,z6])],[(0,[z54,z0,z29,z2,z4,z5]),(0,[z54,z0,z323,z4,z5,z6]),(0,[z0,z874,z8,z4,z5,z6]),(0,[z0,z875,z2,z8,z5,z6]),(0,[z0,z2,z226,z4,z5,z6]),(0,[z0,z2,z876,z8,z4,z5])],[(0,[z0,z2,z4,z5,z6,z877]),(0,[z0,z2,z878,z4,z5,z6]),(0,[z53,z0,z2,z8,z347,z4]),(0,[z112,z273,z2,z8,z4,z5]),(0,[z54,z0,z2,z4,z5,z867]),(0,[z0,z76,z297,z8,z4,z5]),(0,[z0,z2,z4,z5,z6,z879])],[(0,[z0,z2,z8,z4,z5,z880]),(0,[z0,z881,z2,z8,z4,z6]),(0,[z54,z0,z4,z341,z5,z6]),(0,[z0,z8,z131,z5,z6,z714]),(0,[z0,z2,z8,z4,z882,z6])],[(0,[z110,z2,z8,z4,z785,z6]),(0,[z0,z2,z8,z4,z5,z758]),(0,[z0,z1,z177,z58,z4,z5]),(0,[z0,z2,z404,z4,z5,z6])]],
   [[(0,[z0,z883,z2,z4,z5,z6]),(0,[z0,z2,z8,z4,z884,z6]),(0,[z0,z885,z2,z8,z4,z6]),(0,[z0,z2,z886,z4,z5,z6])],[(0,[z0,z2,z109,z299,z8,z5]),(0,[z0,z887,z2,z4,z5,z6]),(0,[z0,z185,z332,z8,z4,z6]),(0,[z0,z177,z138,z8,z4,z5]),(0,[z0,z1,z177,z4,z5,z6]),(0,[z0,z1,z580,z4,z5,z6]),(0,[z0,z177,z544,z4,z5,z324])],[(0,[z0,z2,z888,z4,z5,z6]),(0,[z0,z2,z8,z4,z5,z889]),(0,[z0,z2,z8,z4,z890,z6]),(0,[z0,z1,z345,z4,z5,z6]),(0,[z110,z0,z2,z8,z347,z4]),(0,[z120,z0,z429,z8,z4,z6]),(0,[z891,z2,z8,z4,z5,z6])],[(0,[z86,z0,z344,z4,z5,z6]),(0,[z0,z2,z8,z4,z5,z892]),(0,[z2,z8,z4,z5,z758,z6]),(0,[z893,z0,z2,z8,z4,z5]),(0,[z0,z38,z2,z742,z8,z4])],[(0,[z0,z396,z1,z2,z4,z6]),(0,[z0,z894,z2,z8,z4,z5]),(0,[z0,z1,z65,z4,z5,z6]),(0,[z0,z2,z174,z4,z5,z6]),(0,[z895,z2,z8,z4,z5,z6])],[(0,[z0,z896,z2,z4,z5,z6])],[(0,[z304,z54,z0,z2,z5,z6]),(0,[z54,z0,z146,z2,z4,z6]),(0,[z59,z0,z312,z8,z4,z5])],[(0,[z137,z0,z1,z4,z5,z6]),(0,[z289,z0,z2,z4,z6,z127]),(0,[z0,z4,z725,z5,z6,z222]),(0,[z122,z120,z0,z1,z4,z6]),(0,[z0,z2,z8,z4,z897,z6]),(0,[z0,z2,z898,z4,z5,z6])]],
   [[(0,[z0,z80,z8,z4,z5,z6]),(0,[z54,z0,z2,z109,z5,z6]),(0,[z0,z2,z8,z899,z5,z6]),(0,[z0,z38,z2,z8,z4,z585])],[(0,[z0,z1,z4,z5,z6,z89]),(0,[z0,z128,z1,z4,z5,z6]),(0,[z0,z900,z2,z8,z4,z5]),(0,[z0,z2,z901,z8,z4,z5]),(0,[z0,z482,z2,z8,z257,z124])],[(0,[z108,z492,z2,z4,z5,z6]),(0,[z54,z0,z437,z4,z5,z6]),(0,[z0,z2,z902,z4,z5,z6]),(0,[z59,z0,z8,z58,z4,z158]),(0,[z0,z2,z258,z5,z751,z6])],[(0,[z0,z2,z903,z8,z5,z6]),(0,[z0,z2,z8,z904,z5,z6]),(0,[z0,z76,z8,z4,z5,z182]),(0,[z2,z8,z4,z5,z6,z905])],[(0,[z0,z8,z4,z906,z5,z6])],[(0,[z86,z293,z3,z4,z5,z6]),(0,[z0,z467,z1,z2,z4,z6]),(0,[z0,z52,z2,z8,z4,z6]),(0,[z53,z2,z501,z8,z4,z6]),(0,[z0,z2,z907,z8,z5,z6])],[(0,[z0,z266,z1,z2,z4,z6]),(1,[z0,z1,z4,z56,z6]),(0,[z0,z1,z2,z4,z5,z15]),(0,[z0,z747,z2,z8,z241,z6])],[(0,[z0,z2,z8,z4,z5,z908]),(0,[z0,z29,z467,z2,z8,z4]),(0,[z0,z909,z8,z4,z5,z6]),(0,[z104,z0,z287,z8,z5,z6]),(0,[z51,z0,z1,z71,z5,z6]),(0,[z910,z0,z2,z4,z5,z6]),(0,[z0,z1,z4,z123,z5,z6]),(0,[z54,z0,z253,z2,z4,z6]),(0,[z0,z2,z8,z911,z4,z6]),(0,[z0,z2,z912,z4,z5,z6]),(0,[z0,z8,z58,z798,z4,z5]),(0,[z0,z34,z2,z195,z4,z5])]],
   [[(0,[z54,z0,z396,z2,z4,z6]),(0,[z0,z461,z1,z2,z5,z6]),(0,[z54,z0,z4,z5,z481,z6])],[(0,[z0,z2,z8,z4,z913,z6]),(0,[z0,z2,z914,z8,z4,z5]),(0,[z0,z2,z8,z4,z5,z915]),(0,[z0,z1,z2,z4,z5,z733]),(0,[z0,z1,z177,z4,z5,z490]),(0,[z0,z76,z713,z4,z5,z6]),(0,[z0,z185,z8,z4,z77,z15]),(0,[z0,z916,z8,z4,z5,z6])],[(0,[z86,z355,z1,z4,z5,z6]),(0,[z304,z41,z2,z8,z5,z6]),(0,[z0,z2,z917,z4,z5,z6]),(0,[z0,z314,z1,z4,z5,z6]),(0,[z0,z2,z8,z4,z5,z918]),(0,[z0,z146,z2,z8,z4,z6]),(0,[z54,z0,z297,z2,z4,z5]),(0,[z54,z0,z2,z121,z241,z6]),(0,[z0,z747,z2,z8,z4,z6])],[(0,[z0,z2,z8,z4,z5,z919]),(0,[z0,z488,z80,z8,z4,z6]),(0,[z0,z920,z2,z8,z4,z6]),(0,[z0,z8,z4,z921,z5,z6]),(0,[z208,z425,z2,z8,z5,z6]),(0,[z0,z1,z563,z4,z5,z6]),(0,[z0,z1,z2,z4,z530,z6]),(0,[z0,z128,z2,z8,z4,z6]),(0,[z2,z8,z12,z4,z50,z13])],[(0,[z86,z3,z8,z4,z5,z6]),(0,[z418,z0,z239,z4,z5,z6])],[(0,[z0,z2,z8,z595,z5,z124]),(0,[z363,z0,z2,z445,z4,z5]),(0,[z0,z253,z1,z2,z4,z6]),(0,[z130,z1,z8,z4,z5,z6]),(0,[z122,z0,z747,z2,z8,z6]),(0,[z0,z2,z8,z4,z622,z13])],[(0,[z2,z8,z62,z4,z113,z6]),(1,[z130,z1,z4,z5,z6]),(0,[z0,z2,z8,z4,z922,z6]),(0,[z0,z2,z8,z4,z5,z923]),(0,[z0,z185,z2,z8,z4,z15]),(0,[z0,z2,z8,z4,z5,z924])],[(0,[z120,z0,z625,z8,z4,z6]),(0,[z500,z0,z1,z4,z5,z6]),(0,[z318,z0,z1,z4,z5,z6]),(0,[z0,z2,z8,z4,z925,z6]),(0,[z0,z2,z8,z926,z5,z6])]],
   [[(0,[z0,z2,z927,z4,z5,z6]),(0,[z0,z1,z4,z77,z5,z6]),(0,[z2,z259,z4,z5,z6,z148]),(0,[z0,z2,z928,z4,z5,z6]),(0,[z0,z2,z8,z4,z929,z6])],[(0,[z119,z314,z79,z4,z5,z6]),(0,[z0,z8,z4,z930,z5,z6]),(0,[z0,z1,z4,z340,z5,z6]),(0,[z2,z8,z4,z5,z6,z931]),(0,[z0,z297,z2,z8,z4,z5])],[(0,[z208,z86,z1,z4,z5,z6]),(0,[z0,z414,z2,z4,z5,z6])],[(0,[z0,z2,z8,z932,z4,z5]),(0,[z0,z193,z8,z4,z5,z6]),(0,[z0,z2,z933,z4,z5,z6]),(0,[z0,z934,z8,z4,z5,z6])],[(0,[z86,z836,z8,z4,z5,z6]),(0,[z304,z0,z2,z8,z5,z6]),(0,[z0,z1,z711,z4,z5,z6]),(0,[z0,z935,z8,z4,z5,z6]),(0,[z120,z0,z1,z4,z5,z6]),(0,[z0,z1,z58,z4,z158,z6]),(0,[z59,z0,z8,z798,z4,z5])],[(0,[z39,z293,z0,z2,z4,z5]),(0,[z0,z128,z2,z4,z6,z463]),(0,[z0,z936,z2,z8,z4,z6])],[(0,[z130,z1,z4,z5,z6,z222]),(0,[z0,z362,z1,z2,z4,z5]),(0,[z0,z8,z4,z937,z5,z6])],[(0,[z0,z396,z2,z109,z8,z6]),(0,[z110,z2,z8,z347,z4,z6]),(0,[z938,z0,z2,z8,z4,z5]),(0,[z0,z2,z400,z5,z6,z72]),(0,[z0,z2,z8,z4,z5,z182]),(0,[z0,z2,z939,z4,z5,z6]),(0,[z0,z940,z2,z4,z5,z6])]],
   [[(0,[z0,z1,z2,z4,z5,z767]),(0,[z54,z0,z325,z4,z5,z6]),(0,[z418,z0,z2,z4,z5,z321])],[(0,[z0,z2,z8,z4,z941,z6]),(0,[z0,z80,z485,z8,z4,z5]),(0,[z0,z307,z2,z8,z4,z13])],[(0,[z705,z0,z1,z4,z5,z6]),(0,[z0,z2,z8,z942,z5,z6]),(0,[z0,z2,z217,z8,z4,z5]),(0,[z115,z2,z8,z438,z4,z5])],[(0,[z0,z1,z2,z109,z5,z6]),(0,[z54,z0,z266,z2,z4,z6]),(0,[z110,z260,z2,z8,z4,z6]),(0,[z2,z8,z4,z5,z6,z50]),(0,[z0,z1,z265,z4,z5,z6]),(0,[z0,z2,z8,z4,z5,z943]),(0,[z0,z2,z944,z4,z5,z6])],[(0,[z0,z1,z181,z4,z5,z6]),(0,[z0,z1,z70,z4,z5,z6]),(0,[z54,z0,z2,z4,z5,z216]),(0,[z110,z1,z2,z4,z126,z6]),(0,[z115,z1,z2,z4,z5,z74]),(0,[z0,z1,z4,z5,z182,z6]),(0,[z0,z586,z1,z4,z5,z6]),(0,[z130,z253,z2,z8,z4,z6])],[(0,[z0,z2,z8,z4,z945,z6]),(0,[z0,z946,z8,z4,z5,z6]),(0,[z112,z566,z2,z8,z4,z5]),(0,[z0,z2,z757,z8,z4,z5])],[(0,[z304,z0,z2,z344,z5,z6]),(0,[z947,z0,z2,z8,z5,z6])],[(0,[z0,z948,z2,z8,z4,z6]),(0,[z54,z0,z4,z5,z458,z6]),(0,[z0,z949,z2,z8,z4,z5])]],
   [[(0,[z119,z2,z165,z79,z5,z6]),(0,[z30,z492,z2,z4,z5,z6]),(0,[z0,z2,z8,z62,z4,z6]),(0,[z27,z2,z8,z4,z241,z6])],[(0,[z0,z2,z950,z8,z5,z6]),(0,[z0,z2,z951,z4,z5,z6]),(0,[z0,z8,z605,z5,z6,z222]),(0,[z0,z128,z2,z33,z4,z6]),(0,[z0,z2,z195,z737,z4,z5]),(0,[z0,z952,z2,z8,z4,z6])],[(0,[z0,z2,z344,z4,z5,z6]),(0,[z110,z2,z8,z347,z4,z126]),(0,[z403,z0,z193,z4,z5,z6])],[(0,[z54,z0,z2,z299,z4,z5]),(0,[z0,z953,z2,z8,z5,z6]),(0,[z0,z2,z8,z12,z4,z150]),(0,[z0,z2,z8,z347,z4,z5]),(0,[z57,z0,z1,z4,z5,z6]),(0,[z0,z1,z212,z4,z5,z6]),(0,[z54,z0,z2,z518,z4,z5]),(1,[z0,z8,z5,z6,z714]),(0,[z0,z2,z8,z954,z5,z6])],[(0,[z0,z2,z217,z8,z4,z32]),(0,[z955,z0,z2,z8,z4,z6]),(0,[z0,z1,z4,z5,z6,z387]),(0,[z0,z2,z956,z4,z5,z6]),(0,[z0,z2,z957,z4,z5,z6])],[(0,[z0,z88,z2,z8,z4,z392]),(0,[z0,z958,z1,z2,z4,z6]),(0,[z0,z1,z2,z121,z241,z6]),(0,[z403,z0,z2,z4,z210,z6]),(0,[z130,z362,z2,z8,z4,z5]),(0,[z0,z185,z414,z4,z77,z6])],[(0,[z293,z0,z396,z2,z4,z6]),(0,[z54,z0,z80,z4,z5,z6]),(0,[z27,z1,z2,z4,z5,z6]),(0,[z0,z2,z8,z4,z5,z959])],[(0,[z39,z0,z2,z344,z4,z5]),(0,[z0,z1,z118,z4,z5,z6]),(0,[z54,z0,z2,z62,z4,z6]),(0,[z0,z2,z4,z725,z5,z6]),(0,[z0,z713,z238,z4,z5,z6]),(1,[z0,z8,z798,z4,z5]),(0,[z2,z8,z4,z5,z6,z960]),(0,[z0,z2,z8,z4,z241,z61])]],
   [[(0,[z0,z2,z961,z4,z5,z6]),(0,[z208,z54,z2,z82,z5,z6]),(0,[z53,z2,z8,z4,z93,z6]),(0,[z0,z1,z429,z4,z5,z6]),(0,[z0,z2,z357,z4,z5,z6]),(0,[z362,z2,z8,z4,z5,z148]),(0,[z0,z962,z2,z8,z4,z6])],[(0,[z0,z177,z2,z8,z4,z530]),(0,[z0,z963,z2,z8,z4,z5])],[(0,[z0,z2,z8,z4,z5,z6]),(0,[z18,z1,z41,z4,z5,z6]),(0,[z0,z2,z8,z4,z964,z6]),(0,[z0,z325,z8,z4,z5,z6]),(0,[z0,z2,z4,z5,z219,z240]),(0,[z0,z965,z2,z4,z5,z6])],[(0,[z0,z2,z299,z8,z4,z5]),(0,[z53,z2,z698,z8,z4,z6]),(0,[z1,z2,z4,z5,z6,z50]),(0,[z0,z966,z8,z4,z5,z6])],[(0,[z0,z2,z8,z4,z5,z967]),(0,[z0,z2,z968,z8,z4,z5]),(0,[z54,z0,z488,z2,z4,z6]),(0,[z0,z2,z969,z4,z5,z6]),(0,[z0,z970,z8,z4,z5,z6]),(0,[z0,z2,z35,z275,z4,z5]),(0,[z0,z2,z4,z5,z6,z971]),(0,[z972,z2,z8,z4,z5,z6]),(0,[z0,z2,z8,z4,z5,z973]),(1,[z0,z2,z737,z4,z5])],[(0,[z0,z2,z4,z5,z6,z974]),(0,[z0,z105,z2,z651,z4,z6]),(0,[z0,z1,z4,z75,z5,z6]),(0,[z0,z1,z2,z4,z56,z6]),(0,[z0,z1,z2,z4,z5,z61]),(0,[z54,z0,z362,z2,z4,z5]),(0,[z0,z38,z88,z2,z8,z4])],[(0,[z0,z1,z282,z4,z5,z6]),(0,[z27,z185,z2,z8,z4,z6])],[(0,[z0,z314,z165,z8,z5,z6]),(0,[z0,z2,z975,z8,z5,z6]),(0,[z0,z2,z258,z246,z5,z6]),(0,[z2,z8,z4,z5,z6,z976])]],
   [[(0,[z86,z344,z3,z4,z5,z6]),(0,[z0,z2,z8,z4,z977,z6]),(0,[z0,z2,z978,z4,z5,z6]),(0,[z0,z128,z1,z58,z4,z6]),(0,[z431,z0,z2,z400,z5,z6]),(0,[z0,z2,z8,z4,z979,z6]),(0,[z0,z2,z8,z4,z5,z980])],[(0,[z54,z0,z2,z4,z5,z6]),(0,[z0,z2,z8,z4,z981,z6]),(0,[z54,z0,z38,z88,z2,z4]),(0,[z0,z2,z26,z8,z4,z530])],[(0,[z0,z982,z2,z8,z4,z5]),(0,[z0,z88,z2,z742,z8,z4])],[(0,[z831,z0,z1,z2,z4,z5]),(0,[z0,z1,z325,z4,z5,z6]),(0,[z0,z166,z1,z4,z5,z6]),(0,[z983,z2,z8,z4,z5,z6])],[(0,[z0,z2,z984,z4,z5,z6]),(0,[z0,z2,z8,z4,z785,z6]),(0,[z0,z985,z8,z4,z5,z6]),(0,[z0,z2,z106,z4,z809,z6]),(0,[z986,z0,z2,z4,z5,z6])],[(0,[z0,z488,z2,z165,z8,z6]),(0,[z0,z1,z211,z4,z5,z6]),(0,[z0,z1,z4,z435,z5,z6]),(0,[z0,z239,z8,z4,z5,z6]),(0,[z130,z104,z8,z5,z6,z222]),(0,[z2,z8,z4,z5,z6,z987]),(0,[z0,z71,z131,z5,z6,z175]),(0,[z0,z185,z2,z8,z4,z61]),(0,[z0,z2,z8,z4,z988,z6])],[(0,[z86,z396,z3,z8,z4,z6]),(0,[z0,z2,z989,z4,z5,z6]),(0,[z0,z1,z2,z4,z819,z6]),(0,[z0,z2,z8,z257,z5,z462]),(0,[z0,z2,z4,z5,z751,z6])],[(0,[z110,z647,z2,z8,z4,z6]),(0,[z120,z0,z404,z4,z6,z23]),(0,[z0,z404,z4,z77,z5,z6]),(0,[z0,z2,z990,z4,z5,z6])]],
   [[(0,[z0,z1,z4,z261,z5,z6]),(0,[z2,z31,z717,z4,z5,z6]),(0,[z0,z71,z8,z316,z5,z6]),(0,[z0,z193,z106,z4,z5,z6])],[(0,[z293,z0,z266,z2,z4,z6]),(0,[z0,z9,z2,z8,z533,z6]),(0,[z54,z0,z713,z4,z5,z6]),(0,[z0,z76,z4,z5,z6,z463])],[(0,[z0,z991,z2,z8,z4,z6]),(0,[z0,z2,z8,z4,z992,z6])],[(0,[z327,z0,z1,z4,z5,z6]),(0,[z130,z1,z2,z4,z5,z6]),(0,[z120,z0,z8,z4,z6,z127]),(0,[z0,z76,z4,z5,z6,z468]),(0,[z0,z993,z2,z8,z4,z5]),(0,[z0,z8,z798,z4,z5,z6])],[(0,[z0,z2,z8,z4,z5,z994]),(0,[z0,z2,z8,z4,z995,z6]),(0,[z120,z0,z174,z4,z6,z23])],[(0,[z208,z2,z8,z764,z5,z6]),(0,[z0,z2,z8,z4,z996,z6]),(0,[z0,z1,z646,z4,z5,z6]),(0,[z0,z997,z8,z4,z5,z6]),(0,[z27,z0,z2,z8,z12,z4])],[(0,[z0,z1,z2,z299,z4,z5]),(0,[z2,z8,z764,z82,z5,z6]),(0,[z0,z1,z71,z316,z5,z6]),(0,[z0,z1,z71,z5,z6,z222]),(0,[z0,z1,z2,z518,z4,z5]),(0,[z0,z2,z998,z4,z5,z6]),(0,[z0,z2,z4,z5,z6,z999]),(0,[z0,z8,z4,z5,z1000,z6])],[(0,[z0,z90,z2,z628,z5,z6]),(0,[z0,z173,z1,z2,z4,z5]),(0,[z0,z713,z1,z4,z5,z6]),(0,[z0,z1,z279,z4,z5,z6]),(0,[z0,z1001,z8,z4,z5,z6])]],
   [[(0,[z86,z266,z3,z8,z4,z6]),(0,[z0,z88,z1,z177,z4,z5]),(0,[z0,z1,z297,z8,z4,z5])],[(0,[z293,z0,z2,z299,z4,z5]),(0,[z0,z1,z143,z4,z5,z6]),(0,[z122,z54,z0,z9,z2,z6])],[(0,[z86,z299,z3,z8,z4,z5]),(0,[z54,z0,z173,z2,z4,z5]),(0,[z738,z2,z8,z4,z5,z6]),(0,[z0,z1,z8,z4,z56,z6]),(0,[z1002,z2,z8,z4,z5,z6]),(0,[z0,z2,z716,z8,z5,z6])],[(0,[z0,z2,z485,z8,z4,z5]),(0,[z0,z2,z8,z4,z5,z1003]),(0,[z0,z1,z63,z4,z5,z6]),(0,[z0,z1004,z2,z8,z4,z6]),(0,[z0,z2,z8,z4,z158,z6])],[(0,[z0,z2,z8,z4,z5,z1005])],[(0,[z0,z2,z1006,z4,z5,z6]),(0,[z0,z2,z1007,z4,z5,z6]),(0,[z120,z0,z1,z4,z6,z13]),(0,[z0,z2,z8,z5,z6,z714])],[(0,[z54,z0,z52,z2,z4,z6]),(0,[z110,z2,z8,z438,z4,z6]),(0,[z2,z8,z4,z5,z6,z1008])],[]],
   [[(0,[z2,z8,z4,z5,z6,z148]),(0,[z0,z2,z1009,z4,z5,z6]),(0,[z0,z461,z2,z485,z8,z5]),(0,[z0,z1010,z8,z4,z5,z6]),(0,[z120,z110,z0,z1,z4,z6]),(0,[z130,z0,z1,z4,z5,z6]),(0,[z0,z325,z258,z4,z5,z6])],[(0,[z0,z2,z8,z4,z1011,z6]),(0,[z0,z1012,z8,z4,z5,z6]),(0,[z0,z253,z2,z259,z4,z6]),(0,[z0,z1013,z2,z8,z4,z5]),(0,[z0,z2,z8,z257,z5,z124])],[(0,[z0,z1,z4,z313,z5,z6]),(0,[z418,z0,z1,z4,z5,z6]),(0,[z54,z0,z2,z899,z5,z6])],[(0,[z0,z2,z8,z4,z5,z1014]),(0,[z0,z1,z44,z4,z5,z6]),(0,[z0,z71,z226,z4,z5,z6]),(0,[z0,z1015,z2,z4,z5,z6])],[(0,[z0,z2,z8,z4,z1016,z6]),(0,[z0,z1,z177,z4,z5,z324]),(0,[z54,z0,z482,z2,z4,z6])],[(0,[z108,z0,z1,z4,z5,z6]),(0,[z0,z836,z8,z4,z5,z6]),(0,[z0,z1,z4,z5,z182,z222]),(0,[z0,z2,z4,z1017,z5,z6]),(0,[z0,z2,z4,z5,z6,z463])],[],[(0,[z293,z0,z2,z4,z5,z6]),(0,[z304,z293,z0,z2,z5,z6]),(0,[z39,z0,z2,z109,z8,z5]),(0,[z0,z461,z488,z2,z8,z6]),(0,[z0,z2,z1018,z4,z5,z6]),(0,[z0,z2,z4,z5,z6,z468])]],
   [[(0,[z86,z1,z81,z4,z5,z6]),(0,[z208,z424,z2,z8,z5,z6]),(1,[z115,z2,z8,z62,z4]),(0,[z104,z0,z8,z56,z6,z222]),(0,[z1019,z0,z2,z4,z5,z6]),(0,[z0,z2,z716,z8,z257,z5])],[(0,[z0,z2,z1020,z8,z4,z5]),(0,[z0,z2,z8,z4,z1021,z6]),(0,[z54,z0,z4,z5,z559,z6]),(0,[z0,z482,z2,z8,z4,z6])],[(0,[z0,z2,z1022,z4,z5,z6]),(0,[z0,z1,z4,z5,z219,z6]),(0,[z0,z8,z5,z6,z714,z222]),(0,[z0,z362,z2,z259,z4,z5]),(0,[z1023,z2,z8,z4,z5,z6])],[(0,[z0,z1,z4,z5,z334,z6]),(0,[z59,z0,z1,z58,z4,z5]),(0,[z0,z1,z4,z339,z5,z6]),(0,[z0,z8,z4,z5,z481,z6]),(0,[z0,z1024,z8,z4,z5,z6])],[(0,[z0,z2,z8,z1025,z5,z6]),(0,[z115,z146,z2,z8,z4,z74]),(0,[z0,z105,z2,z4,z55,z6]),(0,[z0,z1,z218,z4,z5,z6]),(0,[z0,z2,z258,z159,z5,z6]),(0,[z0,z2,z159,z5,z751,z6]),(0,[z431,z0,z325,z4,z5,z6]),(0,[z0,z105,z2,z106,z4,z6])],[(0,[z0,z2,z8,z4,z5,z1026]),(0,[z0,z2,z1027,z4,z5,z6]),(1,[z0,z1,z4,z5,z182]),(0,[z0,z2,z8,z4,z5,z1028]),(0,[z54,z0,z2,z4,z5,z919]),(0,[z59,z0,z33,z58,z4,z5]),(0,[z0,z1029,z2,z8,z4,z6])],[(0,[z18,z0,z1,z4,z5,z6]),(0,[z0,z29,z2,z165,z8,z5]),(0,[z1030,z0,z2,z4,z5,z6]),(0,[z1031,z2,z8,z4,z5,z6]),(0,[z1032,z0,z2,z8,z4,z5]),(0,[z0,z8,z4,z5,z1033,z6])],[(0,[z0,z2,z8,z4,z5,z1034]),(0,[z0,z2,z8,z4,z5,z1035]),(0,[z184,z0,z1,z4,z5,z6])]],
   [[(0,[z0,z2,z8,z4,z5,z1036]),(0,[z2,z8,z4,z785,z126,z6]),(0,[z1,z2,z4,z5,z6,z148]),(0,[z0,z1037,z2,z8,z4,z6])],[(0,[z0,z488,z2,z8,z4,z6]),(0,[z53,z2,z272,z8,z4,z6]),(0,[z0,z766,z2,z8,z4,z6])],[(0,[z0,z2,z8,z1038,z4,z6]),(0,[z0,z488,z2,z485,z8,z4]),(0,[z0,z139,z2,z316,z5,z6]),(0,[z0,z2,z4,z5,z826,z6]),(0,[z0,z1039,z8,z4,z5,z6])],[(0,[z86,z1,z417,z4,z5,z6]),(0,[z0,z2,z8,z4,z1040,z6]),(0,[z54,z0,z461,z2,z5,z6]),(0,[z0,z2,z1041,z4,z5,z6]),(0,[z110,z115,z2,z8,z12,z4]),(0,[z426,z0,z1,z4,z5,z6]),(0,[z0,z1042,z8,z4,z5,z6])],[(0,[z0,z1,z4,z360,z5,z6]),(0,[z115,z252,z2,z8,z4,z5]),(0,[z0,z362,z253,z2,z8,z4]),(0,[z0,z1043,z2,z8,z4,z6]),(0,[z0,z9,z2,z8,z526,z6])],[(0,[z0,z467,z80,z8,z4,z6]),(0,[z655,z0,z1,z4,z5,z6]),(0,[z0,z1,z364,z4,z5,z6]),(0,[z0,z253,z2,z8,z4,z182]),(0,[z0,z2,z8,z4,z1044,z6])],[(0,[z0,z396,z2,z299,z8,z4]),(0,[z0,z2,z259,z4,z56,z6]),(0,[z0,z2,z8,z121,z435,z6]),(0,[z0,z2,z8,z121,z241,z61])],[(0,[z0,z396,z2,z8,z4,z6]),(0,[z0,z2,z1045,z4,z5,z6]),(0,[z2,z717,z79,z4,z5,z6]),(0,[z0,z52,z1,z2,z4,z6]),(0,[z0,z1,z312,z4,z5,z6]),(0,[z0,z2,z8,z4,z1046,z6]),(0,[z0,z311,z193,z4,z5,z6])]],
   [[(0,[z0,z2,z8,z4,z1047,z6]),(0,[z0,z461,z80,z8,z5,z6]),(0,[z0,z461,z314,z8,z5,z6]),(0,[z0,z8,z4,z5,z1048,z6]),(0,[z0,z1049,z2,z8,z5,z6]),(0,[z0,z1050,z2,z4,z5,z6]),(0,[z2,z8,z4,z5,z113,z758]),(0,[z0,z177,z357,z4,z5,z6]),(0,[z1051,z0,z2,z8,z4,z5])],[(0,[z0,z2,z109,z8,z5,z6]),(0,[z0,z2,z1052,z4,z5,z6]),(0,[z0,z1053,z2,z8,z4,z6]),(0,[z54,z0,z2,z4,z5,z182])],[(0,[z352,z0,z1,z4,z5,z6]),(0,[z0,z2,z1054,z4,z5,z6]),(0,[z0,z2,z518,z8,z4,z5]),(0,[z1055,z2,z8,z4,z5,z6]),(0,[z0,z88,z2,z8,z4,z401])],[(0,[z86,z0,z1,z4,z5,z6]),(0,[z0,z311,z2,z399,z4,z6]),(0,[z0,z1056,z2,z8,z4,z5]),(0,[z1057,z2,z8,z4,z5,z6]),(0,[z57,z0,z2,z8,z4,z13]),(0,[z1058,z2,z8,z4,z5,z6])],[(0,[z0,z1059,z2,z8,z4,z5]),(0,[z0,z146,z1,z2,z4,z6]),(0,[z0,z747,z2,z8,z5,z6]),(0,[z0,z8,z4,z1060,z5,z6])],[(0,[z0,z1061,z8,z4,z5,z6]),(0,[z208,z0,z1,z71,z5,z6]),(0,[z0,z2,z1062,z4,z5,z6]),(0,[z120,z0,z8,z4,z6,z708])],[(0,[z86,z1,z3,z4,z5,z6]),(0,[z18,z0,z711,z4,z5,z6]),(0,[z0,z2,z8,z760,z5,z6]),(0,[z0,z52,z2,z217,z8,z4]),(0,[z0,z1,z4,z5,z481,z6]),(0,[z0,z2,z4,z5,z809,z6]),(0,[z0,z239,z35,z4,z5,z6])],[(0,[z0,z314,z8,z4,z5,z6]),(0,[z2,z717,z8,z4,z5,z6]),(0,[z54,z0,z2,z165,z5,z6]),(0,[z0,z1,z287,z4,z5,z6]),(0,[z112,z0,z1,z177,z4,z5]),(0,[z0,z2,z1063,z8,z4,z5]),(0,[z0,z2,z63,z4,z56,z6]),(0,[z1064,z2,z8,z4,z5,z6]),(0,[z1065,z2,z8,z4,z5,z6]),(0,[z0,z357,z58,z4,z5,z6])]],
   [[(0,[z0,z2,z1066,z4,z5,z6]),(0,[z0,z266,z2,z299,z8,z4]),(0,[z0,z467,z2,z8,z4,z6]),(0,[z54,z0,z2,z485,z4,z5]),(0,[z0,z314,z488,z8,z4,z6]),(0,[z0,z1,z297,z2,z4,z5]),(0,[z0,z1,z4,z5,z6,z391]),(0,[z54,z0,z239,z4,z5,z6]),(0,[z0,z8,z4,z6,z708,z23]),(0,[z0,z1067,z8,z4,z5,z6])],[(0,[z0,z266,z2,z8,z4,z6]),(0,[z54,z0,z314,z4,z5,z6]),(0,[z0,z2,z8,z12,z4,z640]),(0,[z0,z1,z297,z4,z77,z5]),(0,[z0,z2,z8,z4,z1068,z6]),(0,[z0,z105,z2,z4,z809,z6])],[(0,[z39,z304,z0,z2,z8,z5]),(0,[z0,z2,z8,z4,z32,z216]),(0,[z115,z2,z8,z62,z4,z74]),(0,[z0,z1,z552,z4,z5,z6]),(0,[z0,z1,z4,z5,z6,z222]),(0,[z120,z0,z38,z1,z4,z6]),(0,[z120,z0,z8,z4,z6,z23]),(0,[z59,z0,z128,z8,z58,z4]),(0,[z0,z2,z35,z4,z5,z240])],[(0,[z0,z2,z8,z4,z5,z1069]),(0,[z0,z461,z2,z8,z5,z6]),(0,[z0,z1070,z2,z4,z5,z6]),(0,[z0,z2,z35,z4,z5,z490]),(0,[z0,z2,z8,z4,z593,z13])],[(0,[z0,z8,z4,z5,z1071,z6]),(0,[z0,z1072,z8,z4,z5,z6]),(0,[z0,z2,z1073,z4,z5,z6]),(0,[z295,z0,z1,z4,z5,z6]),(0,[z0,z1,z4,z56,z5,z6]),(0,[z130,z2,z259,z4,z5,z6]),(1,[z0,z2,z742,z8,z4])],[(0,[z1074,z0,z2,z4,z5,z6]),(1,[z110,z2,z8,z347,z4]),(0,[z54,z0,z2,z347,z4,z5]),(0,[z0,z1,z502,z4,z5,z6]),(1,[z0,z747,z2,z8,z6])],[(0,[z304,z0,z1,z2,z5,z6]),(0,[z0,z2,z544,z4,z5,z6])],[(0,[z0,z1075,z2,z8,z4,z5]),(0,[z0,z2,z8,z4,z1076,z6]),(0,[z0,z29,z80,z8,z4,z5]),(0,[z0,z29,z314,z8,z4,z5]),(0,[z0,z2,z8,z1077,z5,z6]),(0,[z0,z311,z2,z4,z6,z22])]],
   [[(0,[z0,z2,z8,z1078,z4,z6]),(0,[z0,z253,z2,z8,z4,z6]),(0,[z0,z4,z123,z5,z6,z468]),(0,[z1079,z0,z2,z4,z5,z6])],[(0,[z86,z304,z3,z8,z5,z6]),(0,[z620,z0,z1,z4,z5,z6])],[(0,[z0,z2,z8,z1080,z4,z6]),(0,[z0,z8,z4,z1081,z5,z6]),(0,[z0,z177,z8,z4,z5,z490]),(0,[z54,z2,z4,z5,z6,z50]),(0,[z0,z2,z1082,z4,z5,z6]),(0,[z0,z2,z742,z8,z12,z4])],[(0,[z0,z2,z4,z5,z6,z732]),(0,[z0,z325,z4,z5,z6,z72])],[(1,[z2,z717,z4,z5,z6]),(0,[z0,z2,z8,z4,z5,z1083]),(0,[z115,z2,z8,z4,z5,z74]),(0,[z130,z2,z8,z4,z56,z6]),(0,[z0,z2,z1084,z4,z5,z6]),(0,[z0,z2,z737,z4,z5,z6])],[(0,[z208,z2,z8,z82,z5,z6]),(0,[z0,z1,z20,z4,z5,z6]),(0,[z104,z0,z259,z5,z6,z222]),(0,[z130,z2,z63,z4,z5,z6]),(0,[z27,z177,z2,z8,z4,z5]),(0,[z0,z2,z8,z1085,z4,z6]),(0,[z0,z239,z35,z4,z5,z240])],[(0,[z86,z109,z3,z8,z5,z6]),(0,[z0,z2,z8,z1086,z5,z6]),(0,[z0,z2,z8,z1087,z4,z5]),(0,[z0,z1088,z8,z4,z5,z6]),(0,[z0,z1089,z8,z4,z5,z6]),(0,[z0,z1090,z8,z4,z5,z6]),(0,[z112,z525,z2,z8,z4,z5]),(0,[z255,z0,z1,z4,z5,z6]),(0,[z0,z1,z177,z257,z4,z5]),(0,[z0,z2,z8,z4,z5,z1091]),(0,[z2,z8,z4,z56,z6,z148]),(1,[z0,z8,z4,z6,z708]),(0,[z0,z2,z4,z5,z468,z15])],[(0,[z39,z0,z1,z2,z4,z5]),(0,[z30,z2,z717,z4,z5,z6]),(0,[z0,z1092,z8,z4,z5,z6]),(0,[z2,z8,z4,z5,z6,z1093]),(0,[z27,z9,z2,z8,z4,z6])]],
   [[(0,[z0,z2,z1094,z8,z4,z5]),(0,[z0,z2,z4,z5,z6,z1095])],[(0,[z0,z2,z1096,z4,z5,z6]),(0,[z1097,z0,z2,z4,z5,z6]),(0,[z0,z362,z2,z8,z4,z5])],[(0,[z0,z29,z2,z8,z4,z5]),(0,[z0,z1,z2,z4,z5,z216]),(0,[z0,z1098,z2,z8,z4,z6]),(1,[z0,z1,z297,z4,z5])],[(0,[z421,z0,z1,z4,z5,z6]),(0,[z0,z1099,z8,z4,z5,z6])],[(0,[z0,z2,z8,z4,z5,z1100]),(0,[z0,z1,z2,z4,z5,z182]),(0,[z0,z1,z602,z4,z5,z6]),(0,[z1101,z2,z8,z4,z5,z6])],[(0,[z0,z1102,z8,z4,z5,z6]),(0,[z1103,z0,z2,z8,z4,z5]),(0,[z53,z2,z8,z4,z667,z6]),(0,[z27,z2,z26,z8,z4,z5])],[(0,[z0,z2,z8,z4,z1104,z6]),(0,[z110,z2,z8,z4,z640,z6]),(0,[z0,z480,z1,z4,z5,z6]),(0,[z0,z2,z8,z4,z851,z6]),(0,[z104,z0,z63,z5,z6,z222]),(0,[z0,z88,z2,z8,z4,z132]),(0,[z0,z9,z2,z8,z4,z61]),(0,[z0,z2,z1105,z4,z5,z6])],[(0,[z0,z2,z8,z4,z5,z1106]),(0,[z30,z2,z31,z4,z5,z6]),(0,[z0,z2,z8,z4,z32,z6]),(0,[z0,z2,z842,z8,z5,z6]),(0,[z0,z1,z98,z4,z5,z6]),(0,[z0,z2,z4,z389,z6,z22])]],
   [[(0,[z0,z2,z8,z1107,z5,z6]),(0,[z0,z1,z4,z5,z6,z462]),(0,[z59,z0,z2,z8,z4,z158])],[(0,[z0,z1,z4,z465,z5,z6]),(0,[z95,z0,z1,z4,z5,z6]),(0,[z0,z58,z4,z5,z826,z6]),(0,[z454,z0,z1,z4,z5,z6]),(0,[z120,z0,z404,z4,z5,z6]),(0,[z0,z2,z8,z46,z4,z13]),(0,[z0,z2,z8,z12,z4,z13])],[(0,[z0,z1,z2,z165,z5,z6]),(0,[z0,z29,z488,z2,z8,z4]),(0,[z539,z0,z1,z4,z5,z6]),(0,[z0,z1,z177,z445,z4,z5]),(0,[z104,z0,z1,z5,z6,z222]),(0,[z0,z71,z226,z131,z5,z6])],[(0,[z0,z1,z2,z485,z4,z5]),(0,[z486,z0,z2,z4,z5,z219]),(0,[z54,z0,z4,z92,z5,z6]),(0,[z0,z2,z737,z4,z5,z240]),(0,[z0,z2,z4,z5,z6,z1108]),(0,[z0,z8,z4,z1109,z5,z6])],[(0,[z836,z3,z8,z4,z5,z6]),(0,[z0,z1,z80,z4,z5,z6]),(0,[z0,z1110,z2,z4,z5,z6]),(0,[z0,z1,z21,z4,z5,z6]),(0,[z54,z0,z193,z4,z5,z6]),(0,[z0,z2,z8,z4,z5,z1111]),(0,[z1112,z2,z8,z4,z5,z6]),(0,[z0,z2,z742,z8,z4,z5])],[(0,[z0,z80,z165,z8,z5,z6]),(0,[z0,z2,z8,z1113,z4,z5]),(0,[z0,z1,z2,z62,z4,z6]),(0,[z0,z1,z4,z478,z5,z6]),(0,[z130,z104,z2,z8,z5,z6]),(0,[z0,z2,z8,z4,z5,z1114]),(0,[z59,z0,z8,z4,z339,z5]),(0,[z0,z1115,z2,z8,z4,z6]),(0,[z0,z2,z8,z4,z5,z61])],[(0,[z104,z0,z8,z5,z6,z714])],[(0,[z119,z488,z2,z79,z4,z6]),(0,[z0,z467,z2,z165,z8,z6]),(0,[z115,z2,z8,z4,z5,z150]),(0,[z0,z1,z71,z4,z5,z6]),(0,[z403,z0,z1,z4,z5,z6]),(0,[z0,z1,z4,z77,z5,z15]),(0,[z0,z1116,z8,z4,z5,z6]),(0,[z0,z1117,z2,z8,z4,z6]),(0,[z0,z2,z4,z809,z6,z22])]],
   [[(0,[z0,z2,z1118,z4,z5,z6]),(0,[z0,z2,z8,z1119,z5,z6]),(0,[z0,z1,z2,z347,z4,z5]),(0,[z0,z1,z567,z4,z5,z6]),(0,[z0,z958,z2,z8,z4,z6]),(0,[z54,z0,z2,z12,z4,z13]),(0,[z0,z1120,z2,z8,z4,z6])],[(0,[z130,z54,z2,z4,z5,z6]),(0,[z0,z35,z4,z92,z5,z240]),(0,[z1121,z2,z8,z4,z5,z6])],[(0,[z0,z1122,z8,z4,z5,z6]),(0,[z1123,z2,z8,z4,z5,z6])],[(0,[z0,z8,z4,z92,z5,z6]),(0,[z1124,z2,z8,z4,z5,z6]),(0,[z0,z1125,z2,z8,z4,z6])],[(0,[z114,z0,z2,z5,z6,z294]),(0,[z0,z2,z33,z4,z5,z6]),(0,[z0,z2,z8,z4,z1126,z6]),(0,[z0,z2,z8,z798,z4,z5])],[(0,[z0,z29,z461,z2,z8,z5]),(0,[z53,z1,z2,z4,z93,z6]),(0,[z54,z0,z2,z4,z158,z6])],[(0,[z0,z76,z181,z4,z5,z6]),(0,[z2,z8,z4,z785,z5,z6]),(0,[z112,z0,z2,z8,z62,z4]),(0,[z0,z225,z2,z4,z55,z6]),(0,[z0,z362,z1,z4,z5,z222]),(0,[z0,z1127,z2,z8,z4,z6]),(0,[z0,z8,z798,z4,z5,z324])],[(0,[z0,z1,z2,z4,z5,z6]),(0,[z0,z2,z1128,z4,z5,z6]),(0,[z120,z27,z2,z8,z4,z6])]],
   [[(0,[z0,z2,z8,z1129,z5,z6]),(0,[z0,z2,z8,z1130,z4,z6]),(0,[z487,z0,z2,z8,z12,z4]),(0,[z43,z0,z1,z4,z5,z6]),(0,[z0,z2,z4,z158,z6,z463])],[(0,[z0,z2,z1131,z8,z5,z6]),(0,[z304,z0,z396,z2,z8,z6]),(0,[z972,z1,z2,z4,z5,z6]),(0,[z0,z1,z8,z4,z5,z182]),(0,[z0,z1,z600,z4,z5,z6])],[(0,[z0,z2,z125,z4,z5,z6]),(0,[z0,z253,z1,z4,z6,z222]),(0,[z0,z185,z8,z4,z77,z6]),(0,[z2,z8,z4,z5,z6,z1132])],[(0,[z130,z2,z8,z4,z5,z6]),(0,[z1133,z0,z8,z4,z5,z6]),(0,[z112,z1,z2,z4,z5,z113]),(0,[z866,z0,z2,z8,z5,z6]),(0,[z54,z0,z2,z4,z1011,z6]),(0,[z54,z0,z2,z257,z5,z124]),(0,[z0,z1134,z8,z4,z5,z6])],[(0,[z0,z1135,z2,z8,z4,z6]),(0,[z53,z120,z0,z1,z4,z6]),(0,[z0,z2,z8,z1136,z5,z6]),(0,[z0,z2,z8,z268,z5,z124])],[(1,[z0,z2,z4,z809,z6])],[(0,[z0,z2,z1137,z4,z5,z6]),(0,[z0,z1,z4,z389,z5,z6]),(0,[z54,z0,z169,z4,z5,z6])],[(0,[z0,z1,z373,z4,z5,z6]),(0,[z122,z0,z9,z1,z2,z6]),(0,[z59,z0,z58,z4,z5,z463]),(0,[z0,z325,z258,z159,z5,z6])]]]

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
theorem pb0 : chunkB SB 1 ((bkA.flatten.flatten.drop 0).take 520) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb1 : chunkB SB 1 ((bkA.flatten.flatten.drop 520).take 520) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb2 : chunkB SB 1 ((bkA.flatten.flatten.drop 1040).take 185) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pbend : ((bkA.flatten.flatten.drop 1225)).isEmpty = true := by
  decide +kernel

theorem windowsB : windowsG (chunkB SB 1) bkA.flatten.flatten 0 [520, 520, 185] = true :=
  windowsG_cons pb0 (windowsG_cons pb1 (windowsG_cons pb2 (windowsG_nil pbend)))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc0 : chunkOK 5 ((bkB.flatten.drop 0).take 93).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc1 : chunkOK 5 ((bkB.flatten.drop 93).take 95).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc2 : chunkOK 5 ((bkB.flatten.drop 188).take 68).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pcend : ((bkB.flatten.drop 256)).isEmpty = true := by
  decide +kernel

theorem windowsC : windowsF 5 bkB.flatten 0 [93, 95, 68] = true :=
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

end PEqualNP.Outside.L_meta_84751

theorem PEqualNP.Outside.L_meta_84751 :
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3939035328 * 2 ^ 32 + 3904937984) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3939035328 * 2 ^ 32 + 3904937984) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_84751.solve