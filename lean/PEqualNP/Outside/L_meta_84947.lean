import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_84947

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
  Nat.testBit (3941132480 * 2 ^ 32 + 3939026944) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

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
  [(0x418ec77c0cf0f0d0#64 ++ 0x41063b1df033c3c3#64 ++ 0xcf9fcffc1ff1f1d7#64 ++ 0x9f3e7f3ff07fc7c7#64 : BitVec 256),
   (0x142150ada2175748#64 ++ 0x00508542b6885d5d#64 ++ 0xf461f0ffe23ffffa#64 ++ 0xffd187c3ff88ffff#64 : BitVec 256),
   (0xe8562b16dc3a3a04#64 ++ 0x07a158ac5b70e8e8#64 ++ 0xf87e3f1ffc3e3e3c#64 ++ 0xefe1f8fc7ff0f8f8#64 : BitVec 256),
   (0xbe803dc077402d82#64 ++ 0x2afa00f701dd00b6#64 ++ 0xff803fe07fc03fdf#64 ++ 0x3bfe00ff81ff00ff#64 : BitVec 256),
   (0x3f7b80007bad8001#64 ++ 0x1cfdee0001eeb600#64 ++ 0x7fffc0007fffc01f#64 ++ 0xcdffff0001ffff00#64 : BitVec 256),
   (0x3ffdfefb00000000#64 ++ 0xf0fff7fbec000000#64 ++ 0xbfffffff80000020#64 ++ 0x0efffffffe000000#64 : BitVec 256)]

def witness : Circuit :=
  ⟨[⟨.and, [1, 2]⟩, ⟨.and, [2, 5]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [1, 8]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [0, 10]⟩, ⟨.or, [11, 6]⟩, ⟨.and, [9, 10]⟩, ⟨.or, [7, 13]⟩, ⟨.and, [12, 14]⟩], 15⟩

def mkw (a b c d : BitVec 64) : W := a ++ b ++ c ++ d

def z0 : W := mkw 0x142150ada2175748 0x00508542b6885d5d 0xf461f0ffe23ffffa 0xffd187c3ff88ffff

def z1 : W := mkw 0x3f7b80007bad8001 0x1cfdee0001eeb600 0x7fffc0007fffc01f 0xcdffff0001ffff00

def z2 : W := mkw 0x3ffdfeffa2175748 0xf0fff7fbfe885d5d 0xffffffffe23ffffa 0xffffffffff88ffff

def z3 : W := mkw 0x3ffffefb7bad8001 0xfcfffffbedeeb600 0xffffffffffffc03f 0xcfffffffffffff00

def z4 : W := mkw 0x418ec77c0cf0f0d0 0x41063b1df033c3c3 0xcf9fcffc1ff1f1d7 0x9f3e7f3ff07fc7c7

def z5 : W := mkw 0xbe803dc077402d82 0x2afa00f701dd00b6 0xff803fe07fc03fdf 0x3bfe00ff81ff00ff

def z6 : W := mkw 0xe8562b16dc3a3a04 0x07a158ac5b70e8e8 0xf87e3f1ffc3e3e3c 0xefe1f8fc7ff0f8f8

def z7 : W := mkw 0x3ffdfefb00000000 0xf0fff7fbec000000 0xbfffffff80000020 0x0efffffffe000000

def z8 : W := mkw 0xe8562b16ffbfba05 0x0fa158ac5bfefee8 0xf87e3f1ffffffe3f 0xefe1f8fc7ffffff8

def z9 : W := mkw 0xbc2179adf6177f48 0x02f085e6b7d85dfd 0xfc61fffffe3ffffe 0xfff187fffff8ffff

def z10 : W := mkw 0x3e7178ab00000000 0xb0f9c5e2ac000000 0xb461f0ff80000020 0x0ed187c3fe000000

def z11 : W := mkw 0xe8776b3fdc3f7a4c 0x07a1ddacff70fde9 0xf87fff1ffc3ffe3c 0xefe1fffc7ff0fff8

def z12 : W := mkw 0x28d47efb00000000 0xe0a351fbec000000 0xb87e3fff80000020 0x0ee1f8fffe000000

def z13 : W := mkw 0x4086477c0c7070d0 0x4102191df031c1c3 0xc81e0ffc1c3031d4 0x9f20783ff070c0c7

def z14 : W := mkw 0x1421000022050000 0x0050840000881400 0x7461c000623fc01a 0xcdd187000188ff00

def z15 : W := mkw 0x2b5a800059a88001 0x1cad6a000166a200 0x0b9e00001dc00005 0x002e780000770000

def z16 : W := mkw 0x3f7dc23b00000000 0xd0fdf708ec000000 0x3fffc01f80000020 0x0cffff007e000000

def z17 : W := mkw 0x1729800023858001 0x185ca600008e1600 0x0781c00003c1c003 0x001e0700000f0700

def z18 : W := mkw 0xc0042b1684123a04 0x030010ac5a1048e8 0x80003f1f80003e20 0x220000fc7e0000f8

def z19 : W := mkw 0x2bdcfefb00000000 0xf0af73fbec000000 0x8b9e3fff80000020 0x022e78fffe000000

def z20 : W := mkw 0x148015c026402580 0x0052005700990096 0xff803fe07fc03fdf 0x3bfe00ff81ff00ff

def z21 : W := mkw 0x55afd7fdaef7f7d8 0x4156bf5ff6bbdfdf 0xffffffffffffffff 0xffffffffffffffff

def z22 : W := mkw 0x2a00000051000000 0x08a8000001440000 0x0b8000001dc00005 0x002e000000770000

def z23 : W := mkw 0xbe803dc055402882 0x2afa00f7015500a2 0xbf803fe01dc00005 0x0afe00ff80770000

def z24 : W := mkw 0x28542a1200000000 0x00a150a848000000 0xb87e3f1f80000020 0x0ee1f8fc7e000000

def z25 : W := mkw 0x40560216883a1204 0x050158085a20e848 0x007e001f803e0020 0xc401f8007e00f800

def z26 : W := mkw 0x1421000000000000 0x0050840000000000 0x3461c00000000000 0x0cd1870000000000

def z27 : W := mkw 0x418ec77c8cf2f2d0 0x41063b1df233cbcb 0xffffffffffffffff 0xffffffffffffffff

def z28 : W := mkw 0x010a800008a08000 0x00042a0000228200 0x4f9fc0001ff1c017 0x8d3e7f00007fc700

def z29 : W := mkw 0x7fffc77c7ffdf0d1 0x5dffff1df1fff7c3 0xffffcffc7ffff1df 0xdfffff3ff1ffffc7

def z30 : W := mkw 0xbffbbdc07fedad83 0x3effeef701ffb6b6 0xffffffe07fffffdf 0xffffffff81ffffff

def z31 : W := mkw 0xc0020104dc3a3a04 0x070008041370e8e8 0x400000007c3e3e1c 0xe100000001f0f8f8

def z32 : W := mkw 0x01fdc67b00000000 0xd007f719ec000000 0x8fffcfff80000020 0x0e3fff3ffe000000

def z33 : W := mkw 0x3ff9fceb00000000 0xf0ffe7f3ac000000 0x37e1f0e380000020 0x00df87c38e000000

def z34 : W := mkw 0x3e00108073000500 0x08f8004201cc0014 0xff8030e07fc03fdf 0x3bfe00c381ff00ff

def z35 : W := mkw 0x018a85400ce0a080 0x00062a1500338282 0xcf9fcfe01ff1f1d7 0x9f3e7f3f807fc7c7

def z36 : W := mkw 0x2850280200000000 0x00a140a008000000 0x3060300380000020 0x00c180c00e000000

def z37 : W := mkw 0xa800290054002800 0x02a000a4015000a0 0xf8003f007c003e1c 0x2be000fc01f000f8

def z38 : W := mkw 0xfed63fd6ff7a3f86 0x2ffb58ff5bfde8fe 0xfffe3ffffffe3fff 0xfffff8fffffff8ff

def z39 : W := mkw 0x3f7bd0adfbbfd749 0x1cfdef42b7eeff5d 0xfffff0ffffffffff 0xffffffc3ffffffff

def z40 : W := mkw 0x015c821200000000 0xd005720848000000 0x001e000000000000 0x0000780000000000

def z41 : W := mkw 0xc00201047ff0fdd2 0x0b00080411ffc3f7 0x400000007ff1ffdf 0xb100000001ffc7ff

def z42 : W := mkw 0x00020004fbbfd749 0x0c00080013eeff5d 0x400000007fffffdf 0xf100000001ffffff

def z43 : W := mkw 0xbe713880730d0d03 0x3ef9c4e201cc3434 0x30603000600e0e08 0x60c180c001803838

def z44 : W := mkw 0xe97feb3fdc3a3a04 0xd7a5ffacff70e8e8 0xf87fff1ffc3e3e3c 0xefe1fffc7ff0f8f8

def z45 : W := mkw 0x00842e5200000000 0xe00210b948000000 0x00000f0000000000 0x0000003c00000000

def z46 : W := mkw 0xe8562b125c282804 0x07a158ac4970a0a0 0xb87e3f1f9c000024 0x0ee1f8fc7e700000

def z47 : W := mkw 0x2852000058280000 0x04a148000160a000 0x787e00007c3e001c 0xcde1f80001f0f800

def z48 : W := mkw 0x4084477c045070d0 0x4102111df01141c3 0x80000ffc000031c0 0x1200003ff00000c7

def z49 : W := mkw 0xc18ec77c7ff0fdd2 0x4b063b1df1ffc3f7 0xcf9fcffc7ff1ffdf 0xbf3e7f3ff1ffc7ff

def z50 : W := mkw 0xffffffffdc3a3a04 0xf7ffffffff70e8e8 0xfffffffffc3e3e3c 0xeffffffffff0f8f8

def z51 : W := mkw 0x3f7b80007bad8001 0x1cfdee0001eeb600 0x307fc000603fc008 0xc4c1ff000180ff00

def z52 : W := mkw 0x177b80002bad8001 0x1c5dee0000aeb600 0x07ffc00003ffc003 0xc41fff00000fff00

def z53 : W := mkw 0x0000000480121200 0x0000000012004848 0xf060301fe03e3e38 0xefc180c07f80f8f8

def z54 : W := mkw 0xfc777bbffe3f7f4c 0x07f1ddeefff8fdfd 0xfc7ffffffe3ffffe 0xfff1fffffff8ffff

def z55 : W := mkw 0x2850000050080000 0x04a1400001402000 0x30600000600e0008 0x40c1800001803800

def z56 : W := mkw 0x297dea3b00000000 0xd0a5f7a8ec000000 0xb87fff1f80000020 0x0ee1fffc7e000000

def z57 : W := mkw 0x000050ad80125748 0x00000142b600495d 0x800030ff80003fe0 0x320000c3fe0000ff

def z58 : W := mkw 0x00000004a2175748 0x0000000012885d5d 0x40000000623fffda 0xf10000000188ffff

def z59 : W := mkw 0x2bdcae5200000000 0xf0af72b948000000 0x0b9e0f0000000000 0x002e783c00000000

def z60 : W := mkw 0xbef13dc0774d2d83 0x3efbc4f701dd34b6 0xffe03fe07fce3fdf 0x7bff80ff81ff38ff

def z61 : W := mkw 0x3ff9bcc000000000 0x30ffe6f300000000 0xbfffffe000000000 0x0effffff80000000

def z62 : W := mkw 0x010cc23800000000 0x40043308e0000000 0x001fc01c00000000 0x04007f0070000000

def z63 : W := mkw 0xbef13dc377402d82 0xbafbc4f70ddd00b6 0xffe03fe3ffc03fff 0x3bff80ff8fff00ff

def z64 : W := mkw 0x157dd2bfa2175748 0xd055f74afe885d5d 0xf47ff0ffe23ffffa 0xffd1ffc3ff88ffff

def z65 : W := mkw 0x0000402c80125240 0x00000100b2004949 0xf461f0ffe23ffffa 0xffd187c3ff88ffff

def z66 : W := mkw 0xe9deef7edcfafad4 0x47a77bbdfb73ebeb 0xffffffffffffffff 0xffffffffffffffff

def z67 : W := mkw 0x0188c46800c0c0d0 0x40062311a0030303 0x0781c0e003c1c1c3 0x101e0703800f0707

def z68 : W := mkw 0x2b5a80007bad8001 0x1cad6a0001eeb600 0x4b9e00007fffc01f 0xc12e780001ffff00

def z69 : W := mkw 0xfc773b97fe3f3f0c 0x07f1dcee5ff8fcfc 0xf87e3f1ffc3e3e3c 0xefe1f8fc7ff0f8f8

def z70 : W := mkw 0xc0847fff84123a04 0xe30211fffe1048e8 0x80003fff80003e20 0x220000fffe0000f8

def z71 : W := mkw 0x3e7300007b2d0001 0x1cf9cc0001ecb400 0x787e00007c3e001c 0xcde1f80001f0f800

def z72 : W := mkw 0x3f7bc02c7bbdd041 0x1cfdef00b1eef741 0xffffc0fc7ffff1df 0xdfffff03f1ffffc7

def z73 : W := mkw 0x3ea17ce900000000 0x20fa85f3a4000000 0xbfe1ffff80000020 0x0eff87fffe000000

def z74 : W := mkw 0xbe213881f3070f0a 0x2af884e207cc1c3c 0x30603003e00e0e28 0x60c180c00f803838

def z75 : W := mkw 0x142150ada2175748 0x00508542b6885d5d 0x3061f01fe03fce28 0xe4c187c07f80ff38

def z76 : W := mkw 0x0021402d80175248 0x00008500b6005d49 0x0061c01f803fc020 0xc40187007e00ff00

def z77 : W := mkw 0xaa802d4055402882 0x2aaa00b5015500a2 0x0b800f001dc00005 0x002e003c00770000

def z78 : W := mkw 0x7f8ec77c7ff0f0d0 0x49fe3b1df1ffc3c3 0xff9fcffc7ff1f1df 0x9ffe7f3ff1ffc7c7

def z79 : W := mkw 0x017b800008ad8001 0x1405ee000022b600 0x007fc000003fc000 0xc401ff000000ff00

def z80 : W := mkw 0x80803dc004402d82 0x220200f7001100b6 0x80003fe000003fc0 0x320000ff800000ff

def z81 : W := mkw 0xbed43fd277402d82 0x2afb50ff49dd00b6 0xfffe3fffffc03fff 0x3ffff8ffffff00ff

def z82 : W := mkw 0xd42351adfe3f7f4c 0x07508d46b7f8fdfd 0xf461f0fffe3ffffe 0xffd187c3fff8ffff

def z83 : W := mkw 0x0000000480121200 0x0000000012004848 0x0060001f803e0020 0xc40180007e00f800

def z84 : W := mkw 0xbe00388073000d02 0x2af800e201cc0034 0x3000300060000e08 0x20c000c001800038

def z85 : W := mkw 0xbffdfefb73000d02 0xfafff7fbedcc0034 0xbfffffffe0000e28 0x2effffffff800038

def z86 : W := mkw 0x000050a900004548 0x00000142a4000115 0x000000e0000001c0 0x1000000380000007

def z87 : W := mkw 0x017dc23b00000000 0xd005f708ec000000 0x007fc01f80000020 0x0401ff007e000000

def z88 : W := mkw 0x8000010077402d82 0x0a00000401dd00b6 0x400000007fc03fdf 0x3100000001ff00ff

def z89 : W := mkw 0xaa00280051000802 0x2aa800a001440020 0x0000000000000000 0x0000000000000000

def z90 : W := mkw 0xe8562b16dc3a3a04 0x07a158ac5b70e8e8 0x087e0f1f9c3e0024 0xc421f83c7e70f800

def z91 : W := mkw 0x7ffdffff045070d0 0xf1fff7fffc1141c3 0xbfffffff800031e0 0x1efffffffe0000c7

def z92 : W := mkw 0xe9deaf525ce8a894 0x47a77abd4973a2a2 0x0b9e0f001dc00005 0x002e783c00770000

def z93 : W := mkw 0x142150a922054548 0x00508542a4881515 0x0401c0e00201c1c2 0x1010070380080707

def z94 : W := mkw 0xe8542b1684123a04 0x03a150ac5a1048e8 0xb87e3f1f80003e20 0x2ee1f8fc7e0000f8

def z95 : W := mkw 0x3e803cc000000000 0x20fa00f300000000 0xbf803fe000000000 0x0afe00ff80000000

def z96 : W := mkw 0xa8502802d00a0a04 0x06a140a00b402828 0x30603003e00e0e28 0x60c180c00f803838

def z97 : W := mkw 0x3ffdfefb23400582 0xf8fff7fbec8d0016 0xbfffffff83c001e3 0x1efffffffe0f0007

def z98 : W := mkw 0x168014c023400582 0x285a0053008d0016 0x078000e003c001c3 0x101e0003800f0007

def z99 : W := mkw 0x29dcee7a00000000 0x40a773b9e8000000 0xbfffffff80000020 0x0efffffffe000000

def z100 : W := mkw 0x8000010055402882 0x0a000004015500a2 0x000000001dc00005 0x0000000000770000

def z101 : W := mkw 0x14211081a2070708 0x0050844206881c1c 0x30603003e00e0e28 0x60c180c00f803838

def z102 : W := mkw 0x3f5a80007ba88001 0x1cfd6a0001eea200 0x7f9e00007fc0001f 0x09fe780001ff0000

def z103 : W := mkw 0xc0560316dc3a3a04 0x0701580c5b70e8e8 0x407e001ffc3e3e3c 0xe501f8007ff0f8f8

def z104 : W := mkw 0x010a800008a08000 0x00042a0000228200 0x001fc0000031c000 0x84007f000000c700

def z105 : W := mkw 0x3fffc6787bad8001 0x5cffff19e1eeb600 0xffffcffc7fffc01f 0xcfffff3ff1ffff00

def z106 : W := mkw 0xbf7b81007fedad83 0x1efdee0401ffb6b6 0x7fffc0007fffffdf 0xfdffff0001ffffff

def z107 : W := mkw 0xc18ec77cdcfafad4 0x47063b1df373ebeb 0xcf9fcffc7fffffdf 0xff3e7f3ff1ffffff

def z108 : W := mkw 0x405603168c3a3204 0x0501580c5a30e8c8 0xc87e0f1f9c3e3034 0xcf21f83c7e70f8c0

def z109 : W := mkw 0x2bfdee7b00000000 0xf0aff7b9ec000000 0x0bffcf1f80000020 0x042fff3c7e000000

def z110 : W := mkw 0x0000000000000000 0x0000000000000000 0xf000300060003e18 0x2bc000c0018000f8

def z111 : W := mkw 0x142150ad00105040 0x00508542b4004141 0xf461f0ff8231f1f2 0x9fd187c3fe08c7c7

def z112 : W := mkw 0xbfdabdc07fe8ad83 0x3eff6af701ffa2b6 0xff9e3fe07fc03fdf 0x3bfe78ff81ff00ff

def z113 : W := mkw 0xebdeaf56dc3a3a04 0xf7af7abd5b70e8e8 0xfbfe3f1ffc3e3e3c 0xefeff8fc7ff0f8f8

def z114 : W := mkw 0x412fc23d88b7d258 0x4104bf08f622df49 0x007fc01f803fc020 0xc401ff007e00ff00

def z115 : W := mkw 0x4004021680121204 0x010010085a004848 0x0000001f80000020 0x000000007e000000

def z116 : W := mkw 0xfe823dc47ff0fdd2 0x2bfa08f711ffc3f7 0xff803fe07ff1ffdf 0xbbfe00ff81ffc7ff

def z117 : W := mkw 0x17a9d4e900000000 0xf05ea753a4000000 0x0781c0e000000000 0x001e070380000000

def z118 : W := mkw 0x010ac02c08b0d040 0x00042b00b022c341 0xcf9fc0fc1ff1f1d7 0x9f3e7f03f07fc7c7

def z119 : W := mkw 0xe8562b165c383804 0x07a158ac5970e0e0 0xc81e0f1c1c303014 0x8f20783c7070c0c0

def z120 : W := mkw 0x0080456c045070c0 0x00020115b01141c3 0xcf81cffc1ff1f1d7 0x9f3e073ff07fc7c7

def z121 : W := mkw 0x2850000000000000 0x00a1400000000000 0x387e000000000000 0x0ce1f80000000000

def z122 : W := mkw 0x3f7daa1200000000 0x10fdf6a848000000 0xbfffff1f80000020 0x0efffffc7e000000

def z123 : W := mkw 0xbe71388373000d02 0xbaf9c4e20dcc0034 0x30603003e0000e28 0x20c180c00f800038

def z124 : W := mkw 0x0002000008a08000 0x0000080000228200 0x400000001ff1c017 0x81000000007fc700

def z125 : W := mkw 0x157bd0adaabfd749 0x1455ef42b6aaff5d 0xf47ff0ffe23ffffa 0xffd1ffc3ff88ffff

def z126 : W := mkw 0xff7fab16ffbfba05 0x1ffdfeac5bfefee8 0xffffff1ffffffe3f 0xeffffffc7ffffff8

def z127 : W := mkw 0x418ac56c0cf0f0d0 0x41062b15b033c3c3 0x4781c0e01ff1f1d7 0x911e0703807fc7c7

def z128 : W := mkw 0x2b7b800059ad8001 0x1cadee000166b600 0x0bffc0001dffc005 0xc42fff000077ff00

def z129 : W := mkw 0x17a9d4e900000000 0xf05ea753a4000000 0xb7e1f0ff80000020 0x0edf87c3fe000000

def z130 : W := mkw 0xbe803dc004402d82 0x22fa00f7001100b6 0xbf803fe000003fc0 0x3afe00ff800000ff

def z131 : W := mkw 0x3e71388300000000 0xb0f9c4e20c000000 0x3060300380000020 0x00c180c00e000000

def z132 : W := mkw 0x400201040cf0f0d0 0x010008041033c3c3 0x400000001ff1f1d7 0x91000000007fc7c7

def z133 : W := mkw 0x0000000000000000 0x0000000000000000 0xb060301f80000020 0x0ec180c07e000000

def z134 : W := mkw 0x3ffdfeff80121200 0xf0fff7fbfe004848 0xffffffffe03e3e38 0xefffffffff80f8f8

def z135 : W := mkw 0x000200007bad8001 0x0c00080001eeb600 0x400000007fffc01f 0xc100000001ffff00

def z136 : W := mkw 0x142150ad80121200 0x00508542b6004848 0xf461f0ffe03e3e38 0xefd187c3ff80f8f8

def z137 : W := mkw 0x0000000480125748 0x000000001200495d 0x0000000000003fc0 0x30000000000000ff

def z138 : W := mkw 0x55afd7fd0cf0f0d0 0x4156bf5ff433c3c3 0xffffffff9ff1f1f7 0x9ffffffffe7fc7c7

def z139 : W := mkw 0x0000402c00105040 0x00000100b0004141 0xc401c0fc0231f1d2 0x9f100703f008c7c7

def z140 : W := mkw 0xbea17de977456dca 0x2afa85f7a5dd15b7 0xff81ffe07fc1ffdf 0x3bfe07ff81ff07ff

def z141 : W := mkw 0xbffdfffb77402d82 0xfafff7ffeddd00b6 0xffffffffffc03fff 0x3fffffffffff00ff

def z142 : W := mkw 0xbf88fde877c0edd2 0x6afe23f7a1df03b7 0xff81ffe07fc1ffdf 0x3bfe07ff81ff07ff

def z143 : W := mkw 0x0000000022000500 0x0000000000880014 0x4000000062003fda 0x31000000018800ff

def z144 : W := mkw 0x0021000180070208 0x0000840006001c08 0x00600003800e0020 0x400180000e003800

def z145 : W := mkw 0x418e87500ce0a090 0x41063a1d40338282 0x0b9e0f001dc00005 0x002e783c00770000

def z146 : W := mkw 0x000050a900000000 0x00000142a4000000 0x800030ff80000020 0x020000c3fe000000

def z147 : W := mkw 0x00847efb00000000 0xe00211fbec000000 0x80003fff80000020 0x020000fffe000000

def z148 : W := mkw 0x80803dc004402d82 0x220200f7001100b6 0xcf803fe01fc03fd7 0x3b3e00ff807f00ff

def z149 : W := mkw 0x2bdcae5200000000 0xf0af72b948000000 0xbbfe3f1f80000020 0x0eeff8fc7e000000

def z150 : W := mkw 0xe8562b125c282804 0x07a158ac4970a0a0 0x081e0f001c000004 0x0020783c00700000

def z151 : W := mkw 0xbe847ffb77402d82 0xeafa11ffeddd00b6 0xff803fffffc03fff 0x3bfe00ffffff00ff

def z152 : W := mkw 0x152bd0adaab7d748 0x0054af42b6aadf5d 0xfffff0ffffffffff 0xffffffc3ffffffff

def z153 : W := mkw 0xc0020104dcfafad4 0x070008041373ebeb 0x400000007fffffdf 0xf100000001ffffff

def z154 : W := mkw 0xe98eef7c5cf0f8d0 0x43a63bbdf173c3e3 0xff9ffffc7ff1ffdf 0xbffe7ffff1ffc7ff

def z155 : W := mkw 0xbea13dc077452d82 0x2afa84f701dd14b6 0xffe1ffe07fffffdf 0xffff87ff81ffffff

def z156 : W := mkw 0x2852000058280000 0x04a148000160a000 0x081e00001c000004 0x0020780000700000

def z157 : W := mkw 0x7fffffff0cf0f0d0 0xf1fffffffc33c3c3 0xffffffff9ff1f1f7 0x9ffffffffe7fc7c7

def z158 : W := mkw 0x3ffbd4e97bad8001 0xfcffef53a5eeb600 0x7fffc0e07fffc01f 0xcdffff0381ffff00

def z159 : W := mkw 0xc0847ffc04507dd2 0x630211fff01141f7 0x80003ffc00003fc0 0x320000fff00000ff

def z160 : W := mkw 0x142150a900000000 0x00508542a4000000 0xb461f0ff80000020 0x0ed187c3fe000000

def z161 : W := mkw 0xbe00388073000d02 0x2af800e201cc0034 0xf40030e062003fda 0x3bd000c3818800ff

def z162 : W := mkw 0x3e00000073000000 0x08f8000001cc0000 0x7f8000007fc0001f 0x09fe000001ff0000

def z163 : W := mkw 0xbe803dc054002800 0x22fa00f7015000a0 0xff803fe07c003e1c 0x2bfe00ff81f000f8

def z164 : W := mkw 0x410ec23c08b0d050 0x41043b08f022c341 0x001fc01c0031c000 0x84007f007000c700

def z165 : W := mkw 0x1729d0a92385c549 0x185ca742a48e1715 0x0781c0e003c1c1c3 0x101e0703800f0707

def z166 : W := mkw 0x3f7b800059a88001 0x1cfdee000166a200 0x3fffc0001dc00005 0x0cffff0000770000

def z167 : W := mkw 0x69dec77c5cf8f0d0 0x45a77b1df173e3c3 0xffffcffc7ffff1df 0xdfffff3ff1ffffc7

def z168 : W := mkw 0x6bdeaf520ce0a090 0xf1af7abd48338282 0x0b9e0f001dc00005 0x002e783c00770000

def z169 : W := mkw 0x40020104aef7f7d8 0x0100080412bbdfdf 0x400000007fffffdf 0xf100000001ffffff

def z170 : W := mkw 0xa85229005c282800 0x06a148a40170a0a0 0xf87e3f007c3e3e1c 0xefe1f8fc01f0f8f8

def z171 : W := mkw 0x3e7300007bad8001 0x1cf9cc0001eeb600 0x706000007fffc01f 0xc1c1800001ffff00

def z172 : W := mkw 0x018cc67800000000 0x40063319e0000000 0x8f9fcffc00000000 0x0e3e7f3ff0000000

def z173 : W := mkw 0x3f79800000000000 0x10fde60000000000 0x3fffc00000000000 0x0cffff0000000000

def z174 : W := mkw 0x9400118077402d82 0x0a50004601dd00b6 0xf40030e07fc03fdf 0x3bd000c381ff00ff

def z175 : W := mkw 0x96803dc027402d82 0x2a5a00f7009d00b6 0x87803fe003c03fc3 0x321e00ff800f00ff

def z176 : W := mkw 0xbe712802f30f0a05 0x1ef9c4a00bcc3c28 0x30603003e00e0e28 0x60c180c00f803838

def z177 : W := mkw 0xbe00398077002d02 0x2af800e601dc00b4 0xf8003f007c003e1c 0x2be000fc01f000f8

def z178 : W := mkw 0xbe503882f30a0f06 0x2ef940e20bcc283c 0x30603003e00e0e28 0x60c180c00f803838

def z179 : W := mkw 0xa800290054002800 0x02a000a4015000a0 0x08000f001c000004 0x0020003c00700000

def z180 : W := mkw 0x40020004883a1204 0x050008001220e848 0x00000000003e0000 0xc00000000000f800

def z181 : W := mkw 0x0000000023400582 0x08000000008d0016 0x0000000003c001c3 0x10000000000f0007

def z182 : W := mkw 0x400603140cf0f0d0 0x0100180c5033c3c3 0xc81e0f1c1ff1f1d7 0x9f20783c707fc7c7

def z183 : W := mkw 0x4002000408b0d050 0x010008001022c341 0x000000000031c000 0x800000000000c700

def z184 : W := mkw 0x400603100c202000 0x0100180c40308080 0x081e0f001c000004 0x0020783c00700000

def z185 : W := mkw 0x0000402c00105040 0x00000100b0004141 0x0001c01c0031c000 0x840007007000c700

def z186 : W := mkw 0x1421108100000000 0x0050844204000000 0x3060300380000020 0x00c180c00e000000

def z187 : W := mkw 0xc0062b168c323a04 0x030018ac5a30c8e8 0xc81e3f1f9c303e34 0xaf2078fc7e70c0f8

def z188 : W := mkw 0x01fdfefb00000000 0xf007f7fbec000000 0x807fffff80000020 0x0601fffffe000000

def z189 : W := mkw 0x3e803cc023400582 0x28fa00f3008d0016 0xbf803fe003c001c3 0x1afe00ff800f0007

def z190 : W := mkw 0x400603140c303000 0x0100180c5030c0c0 0xc81e0f1c1c303014 0x8f20783c7070c0c0

def z191 : W := mkw 0x0021402d80175248 0x00008500b6005d49 0xf061f01fe03ffe38 0xefc187c07f80fff8

def z192 : W := mkw 0x3ffdfefb22050000 0xf0fff7fbec881400 0xffffffffe23fc03a 0xcfffffffff88ff00

def z193 : W := mkw 0x0000000480121200 0x0000000012004848 0x8000301f80003e20 0x220000c07e0000f8

def z194 : W := mkw 0x0000000480175248 0x0000000012005d49 0x00000000003fc000 0xc00000000000ff00

def z195 : W := mkw 0x0080054004402080 0x0002001500110082 0xcf800fe01fc031d7 0x1b3e003f807f00c7

def z196 : W := mkw 0x010a800008a08000 0x00042a0000228200 0x0b9e00001dc00005 0x002e780000770000

def z197 : W := mkw 0xbfdcbfd277402d82 0xfaff72ff49dd00b6 0xff9e3fe07fc03fdf 0x3bfe78ff81ff00ff

def z198 : W := mkw 0x0080054004402080 0x0002001500110082 0x0b800f001dc00005 0x002e003c00770000

def z199 : W := mkw 0x8000010004402d82 0x02000004001100b6 0x0000000000003fc0 0x30000000000000ff

def z200 : W := mkw 0x3e710000730d0001 0x1cf9c40001cc3400 0x30600000600e0008 0x40c1800001803800

def z201 : W := mkw 0x018cc67c00105040 0x40063319f0004141 0xcf9fcffc0231f1d2 0x9f3e7f3ff008c7c7

def z202 : W := mkw 0xe8d66f7edc7a7ad4 0x47a359bdfb71e9eb 0xf87e3ffffc3e3ffc 0xffe1f8fffff0f8ff

def z203 : W := mkw 0x4006021408301000 0x010018085020c040 0x001e001c00300000 0x840078007000c000

def z204 : W := mkw 0xc00201005c282804 0x070008040170a0a0 0x000000001c000004 0x0000000000700000

def z205 : W := mkw 0xbffbad407feda883 0x3effeeb501ffb6a2 0x7fffcf007fffc01f 0xcdffff3c01ffff00

def z206 : W := mkw 0x17a9d4e923858001 0xf85ea753a48e1600 0x0781c0e003c1c003 0x001e0703800f0700

def z207 : W := mkw 0xbe803dc077402d82 0x2afa00f701dd00b6 0xb0003fe060003fc8 0x32c000ff818000ff

def z208 : W := mkw 0xffffef7efffffad5 0x5fffffbdfbffffeb 0xffffffffffffffff 0xffffffffffffffff

def z209 : W := mkw 0x0080044000000000 0x0002001100000000 0x8f800fe000000000 0x0a3e003f80000000

def z210 : W := mkw 0xead62f56dd7a3a86 0x2fab58bd5b75e8ea 0xfbfe3f1ffdfe3e3d 0xefeff8fc7ff7f8f8

def z211 : W := mkw 0x0002000058280000 0x040008000160a000 0x400000007c3e001c 0xc100000001f0f800

def z212 : W := mkw 0x3e803dc004402080 0x20fa00f700110082 0xff803fe01fc031d7 0x1bfe00ff807f00c7

def z213 : W := mkw 0x8080054077402d82 0x0a02001501dd00b6 0xcf800fe07fc03fdf 0x3b3e003f81ff00ff

def z214 : W := mkw 0xaa803dc055402d82 0x2aaa00f7015500b6 0x8b803fe01dc03fc5 0x322e00ff807700ff

def z215 : W := mkw 0x0000000000000000 0x0000000000000000 0x0000000000000000 0x0000000000000000

def z216 : W := mkw 0xc0846f7e84527ad4 0x430211bdfa1149eb 0x80003fff80003fe0 0x320000fffe0000ff

def z217 : W := mkw 0xc0020104fe3f7f4c 0x0700080413f8fdfd 0x400000007e3fffde 0xf100000001f8ffff

def z218 : W := mkw 0x3f79d0ada2175748 0x10fde742b6885d5d 0xfffff0ffe23ffffa 0xffffffc3ff88ffff

def z219 : W := mkw 0xbf8cfff877402d82 0x6afe33ffe1dd00b6 0xff9ffffc7fc03fdf 0x3ffe7ffff1ff00ff

def z220 : W := mkw 0x80803dc077402d82 0x2a0200f701dd00b6 0xc0003fe07fc03fdf 0x330000ff81ff00ff

def z221 : W := mkw 0x418effff0cf0f0d0 0xe1063bfffc33c3c3 0xcf9fffff9ff1f1f7 0x9f3e7ffffe7fc7c7

def z222 : W := mkw 0x8000010054002800 0x02000004015000a0 0x400000007c003e1c 0x2100000001f000f8

def z223 : W := mkw 0x7f7f8216fbbf9205 0x1dfdfe085beefe48 0x7fffc01fffffc03f 0xcdffff007fffff00

def z224 : W := mkw 0x152b80002aa58000 0x0054ae0000aa9600 0x7fffc0007fffc01f 0xcdffff0001ffff00

def z225 : W := mkw 0x3ff9d4e900000000 0xf0ffe753a4000000 0x3fffc0e000000000 0x0cffff0380000000

def z226 : W := mkw 0x418ed7fd8cf2f7d8 0x41063b5ff633cbdf 0xcf9fffff9ff1fff7 0xbf3e7ffffe7fc7ff

def z227 : W := mkw 0xbe807dec77507dc2 0x2afa01f7b1dd41f7 0xff81fffc7ff1ffdf 0xbffe07fff1ffc7ff

def z228 : W := mkw 0x15a9d4e922c5c5d8 0x4056a753a48b1717 0x0781c0e003c1c1c3 0x101e0703800f0707

def z229 : W := mkw 0x558ed7fc2ef0f5d0 0x41563b5ff0bbc3d7 0xff9ffffc7ff1ffdf 0xbffe7ffff1ffc7ff

def z230 : W := mkw 0xa8002904d4123a00 0x02a000a4135048e8 0xf8603f1ffc3e3e3c 0xefe180fc7ff0f8f8

def z231 : W := mkw 0x0000000000c0c0d0 0x0000000000030303 0x0000000003c1c1c3 0x10000000000f0707

def z232 : W := mkw 0x3ffbbcc07bad8001 0x3cffeef301eeb600 0xffffffe07fffc01f 0xcfffffff81ffff00

def z233 : W := mkw 0x80000000d00a0a04 0x0600000003402828 0x00000000600e0e08 0x6000000001803838

def z234 : W := mkw 0xbf7ba9007fada801 0x1efdeea401feb6a0 0xffffff007ffffe1f 0xeffffffc01fffff8

def z235 : W := mkw 0x16a154eda35757ca 0x285a8553b68d5d5f 0xf7e1f0ffe3fffffb 0xffdf87c3ff8fffff

def z236 : W := mkw 0xbc00398076002d00 0x02f000e601d800b4 0xfc003fe07e003fde 0x3bf000ff81f800ff

def z237 : W := mkw 0x140050ada2125748 0x00500142b688495d 0xf40030ffe2003ffa 0x3bd000c3ff8800ff

def z238 : W := mkw 0x408205440cf0f0d0 0x010208151033c3c3 0xcf800fe01ff1f1d7 0x9b3e003f807fc7c7

def z239 : W := mkw 0x1400108022000500 0x0050004200880014 0xf40030e062003fda 0x3bd000c3818800ff

def z240 : W := mkw 0x0021402900054048 0x00008500a4001501 0x0001c0000001c000 0x0000070000000700

def z241 : W := mkw 0x0188c46c00d0d0d0 0x40062311b0034343 0xc781c0fc03f1f1d3 0x9f1e0703f00fc7c7

def z242 : W := mkw 0xc000010484123a04 0x03000004121048e8 0x0000000000003e00 0x20000000000000f8

def z243 : W := mkw 0x8000388000000d02 0x220000e200000034 0x0000300000000e00 0x200000c000000038

def z244 : W := mkw 0x3ffdfefb22054548 0xf0fff7fbec881515 0xbfffffff8201c1e2 0x1efffffffe080707

def z245 : W := mkw 0x3e00388000000000 0x20f800e200000000 0x3000300000000000 0x00c000c000000000

def z246 : W := mkw 0x018cc77804402080 0x4006331de0110082 0xcf9fcffc1fc031d7 0x1f3e7f3ff07f00c7

def z247 : W := mkw 0xe8d67fffdc3a3a04 0xe7a359ffff70e8e8 0xf87e3ffffc3e3e3c 0xefe1f8fffff0f8f8

def z248 : W := mkw 0x17a994c023c58583 0x385ea653008f1616 0x0781c0e003c1c1c3 0x101e0703800f0707

def z249 : W := mkw 0xc0047bbf84127f4c 0x030011eefe1049fd 0x80003fff80003fe0 0x320000fffe0000ff

def z250 : W := mkw 0xff8efffc7ff0fdd2 0x6bfe3bfff1ffc3f7 0xff9ffffc7ff1ffdf 0xbffe7ffff1ffc7ff

def z251 : W := mkw 0xe8062b145c303800 0x03a018ac5170c0e0 0xf81e3f1c7c303e1c 0xafe078fc71f0c0f8

def z252 : W := mkw 0xe8042b16d4123a04 0x03a010ac5b5048e8 0xf8003f1ffc003e3c 0x2be000fc7ff000f8

def z253 : W := mkw 0xead62f525d682886 0x2fab58bd4975a0a2 0x0b9e0f001dc00005 0x002e783c00770000

def z254 : W := mkw 0x408607540c703080 0x0102181d5031c0c2 0xcf9e0ffc1ff031d7 0x9f3e783ff07fc0c7

def z255 : W := mkw 0x6bdeef7e0cf0f0d0 0xf1af7bbdf833c3c3 0xcf9fcffc1ff1f1d7 0x9f3e7f3ff07fc7c7

def z256 : W := mkw 0x3f7bc02dfbbfd249 0x1cfdef00b7eeff49 0x7fffc01fffffc03f 0xcdffff007fffff00

def z257 : W := mkw 0x0021000000050000 0x0000840000001400 0x0061c000003fc000 0xc40187000000ff00

def z258 : W := mkw 0xaa802d4055402882 0x2aaa00b5015500a2 0xfb803f007dc03e1d 0x2bee00fc01f700f8

def z259 : W := mkw 0x418e87540cf0f0d0 0x41063a1d5033c3c3 0x4b9e0f001ff1f1d7 0x912e783c007fc7c7

def z260 : W := mkw 0xbf8abdc07fe0ad82 0x2afe2af701ff82b6 0xff9fffe07ff1ffdf 0xbffe7fff81ffc7ff

def z261 : W := mkw 0x018c865000000000 0x4006321940000000 0x0b9e0f0000000000 0x002e783c00000000

def z262 : W := mkw 0x000050ad80125748 0x00000142b600495d 0xf06030ffe03e3ff8 0xffc180c3ff80f8ff

def z263 : W := mkw 0x295a800058a88000 0x04a56a000162a200 0x7fffc0007fffc01f 0xcdffff0001ffff00

def z264 : W := mkw 0x142150ada2175748 0x00508542b6885d5d 0xb06030ffe00e3fe8 0x72c180c3ff8038ff

def z265 : W := mkw 0x0052000008280000 0x040148000020a000 0x007e0000003e0000 0xc401f8000000f800

def z266 : W := mkw 0x3f7b800008a08000 0x10fdee0000228200 0x7fffc0001ff1c017 0x8dffff00007fc700

def z267 : W := mkw 0x415ec23e88bad254 0x45057b08fa22eb49 0x007fc01f803fc020 0xc401ff007e00ff00

def z268 : W := mkw 0x0388844000000000 0xf00e221100000000 0x0380000000000000 0x000e000000000000

def z269 : W := mkw 0x1421402da2175248 0x00508500b6885d49 0x7461c01fe23fc03a 0xcdd187007f88ff00

def z270 : W := mkw 0xffffffff7ff0fdd2 0xfbfffffffdffc3f7 0xfffffffffff1ffff 0xbfffffffffffc7ff

def z271 : W := mkw 0x547752bfaa3f574c 0x0551dd4afea8fd5d 0xf47ff0ffe23ffffa 0xffd1ffc3ff88ffff

def z272 : W := mkw 0x0188c56804c0e0d0 0x40062315a0130383 0xcf81cfe01fc1f1d7 0x1b3e073f807f07c7

def z273 : W := mkw 0x1400108000000000 0x0050004200000000 0xb40030e000000000 0x0ad000c380000000

def z274 : W := mkw 0xbea17dedf7577fca 0x2afa85f7b7dd5dff 0xffe1ffffffffffff 0xffff87ffffffffff

def z275 : W := mkw 0x94a17deda6577fca 0x225285f7b6995dff 0xf461ffffe23ffffa 0xffd187ffff88ffff

def z276 : W := mkw 0x7ffffffb0ce0a090 0xf1ffffffec338282 0xbfffffff9dc00025 0x0efffffffe770000

def z277 : W := mkw 0x15a9d4eda2d7d7d8 0x4056a753b68b5f5f 0xf7e1f0ffe3fffffb 0xffdf87c3ff8fffff

def z278 : W := mkw 0xc0843fd684523f86 0x230210ff5a1148fe 0x80003fff80003fe0 0x320000fffe0000ff

def z279 : W := mkw 0x3f7bd0a97bad8001 0x1cfdef42a5eeb600 0xfffff0ffffffc03f 0xcfffffc3ffffff00

def z280 : W := mkw 0x542351adaef7f7d8 0x01508d46b6bbdfdf 0xf461f0ffffffffff 0xffd187c3ffffffff

def z281 : W := mkw 0xff7b8104ffbfba05 0x1ffdee0413fefee8 0x7fffc0007ffffe1f 0xedffff0001fffff8

def z282 : W := mkw 0x3ed43ed200000000 0x20fb50fb48000000 0xbffe3fff80000020 0x0efff8fffe000000

def z283 : W := mkw 0x3ffdbed300000000 0xf0fff6fb4c000000 0x3bfe3f0380000020 0x00eff8fc0e000000

def z284 : W := mkw 0x142150ad80125748 0x00508542b600495d 0xb461f0ff80003fe0 0x3ed187c3fe0000ff

def z285 : W := mkw 0x0080054004402080 0x0002001500110082 0x80000fe0000031c0 0x1200003f800000c7

def z286 : W := mkw 0x15add6f900000000 0x4056b75be4000000 0xbfffffff80000020 0x0efffffffe000000

def z287 : W := mkw 0xffaffffdfff7ffda 0x6bfebffff7ffdfff 0xffffffffffffffff 0xffffffffffffffff

def z288 : W := mkw 0x418ec77c0cf0f0d0 0x41063b1df033c3c3 0x0b9fcf1c1df1c005 0x842e7f3c7077c700

def z289 : W := mkw 0x0002000008200000 0x0000080000208000 0x481e00001c300014 0x8d2078000070c000

def z290 : W := mkw 0x3ea17ceda2175748 0x20fa85f3b6885d5d 0xffe1ffffe23ffffa 0xffff87ffff88ffff

def z291 : W := mkw 0x142150a922000500 0x00508542a4880014 0xf461f0ffe2003ffa 0x3fd187c3ff8800ff

def z292 : W := mkw 0x0188844000c08090 0x4006221100030202 0x0380000001c00001 0x000e000000070000

def z293 : W := mkw 0x1400108022000500 0x0050004200880014 0x040000e0020001c2 0x1010000380080007

def z294 : W := mkw 0xe8562b16dc3a3a04 0x07a158ac5b70e8e8 0x881e3f1f9c003e24 0x222078fc7e7000f8

def z295 : W := mkw 0xbed23dc07f682d82 0x2efb48f701fda0b6 0xfffe3fe07ffe3fdf 0xfffff8ff81fff8ff

def z296 : W := mkw 0x400201040c303000 0x010008041030c0c0 0x400000001c303014 0x810000000070c0c0

def z297 : W := mkw 0x3e5200007b280000 0x0cf9480001eca000 0x7ffe00007ffe001f 0xcdfff80001fff800

def z298 : W := mkw 0x00847eff80125748 0xe00211fbfe00495d 0x80003fff80003fe0 0x320000fffe0000ff

def z299 : W := mkw 0xfdfffffffeffffdc 0x47f7fffffffbffff 0xffffffffffffffff 0xffffffffffffffff

def z300 : W := mkw 0xbffdfefbd00a0a04 0xf6fff7fbef402828 0xbfffffffe00e0e28 0x6effffffff803838

def z301 : W := mkw 0xbe00290077002800 0x0af800a401dc00a0 0xff803f007fc03e1f 0x2bfe00fc01ff00f8

def z302 : W := mkw 0xbed03dc2f74a2f86 0x2efb40f70bdd28be 0xffe03fe3ffce3fff 0x7bff80ff8fff38ff

def z303 : W := mkw 0xbea17de977402d82 0x2afa85f7a5dd00b6 0xffe1ffffffc03fff 0x3fff87ffffff00ff

def z304 : W := mkw 0x00042a1200000000 0x000010a848000000 0x80003f1f80000020 0x020000fc7e000000

def z305 : W := mkw 0xff8ebfd07fe0ad92 0x6bfe3aff41ff82b6 0xff9e3fe07fc03fdf 0x3bfe78ff81ff00ff

def z306 : W := mkw 0xa8802d4054402880 0x02a200b5015100a2 0xff803fe07fc03fdf 0x3bfe00ff81ff00ff

def z307 : W := mkw 0x55afc77c2ef5f0d0 0x4156bf1df0bbd7c3 0xffffcffc7ffff1df 0xdfffff3ff1ffffc7

def z308 : W := mkw 0x41afc77d8cf7f2d8 0x4106bf1df633dfcb 0xcfffcfff9ffff1f7 0xdf3fff3ffe7fffc7

def z309 : W := mkw 0x3f7b8004fbbfd749 0x1cfdee0013eeff5d 0x7fffc0007fffffdf 0xfdffff0001ffffff

def z310 : W := mkw 0x0004021000000000 0x0000100840000000 0x881e0f1c00000000 0x0e20783c70000000

def z311 : W := mkw 0x0108800000808000 0x0004220000020200 0x0781c00003c1c003 0x001e0700000f0700

def z312 : W := mkw 0x3ffdfefb23858001 0xf8fff7fbec8e1600 0xbfffffff83c1c023 0x0efffffffe0f0700

def z313 : W := mkw 0xa800290077402d82 0x0aa000a401dd00b6 0xf8003f007fc03fdf 0x3be000fc01ff00ff

def z314 : W := mkw 0x3ef57efb00000000 0xf0fbd5fbec000000 0xb0603fff80000020 0x02c180fffe000000

def z315 : W := mkw 0x0108c0280080c050 0x40042300a0020301 0x0001c0000001c000 0x0000070000000700

def z316 : W := mkw 0x2b58800000000000 0x10ad620000000000 0x0b9e000000000000 0x002e780000000000

def z317 : W := mkw 0xff7fab16dc3a3a04 0x17fdfeac5b70e8e8 0xffffff1ffc3e3e3c 0xeffffffc7ff0f8f8

def z318 : W := mkw 0x400603148c323200 0x0100180c5230c8c8 0xf87e3f1ffc3e3e3c 0xefe1f8fc7ff0f8f8

def z319 : W := mkw 0x3f7b90807bad8501 0x1cfdee4201eeb614 0xfffff0e07fffffdf 0xffffffc381ffffff

def z320 : W := mkw 0x14211081a2070708 0x0050844206881c1c 0x7461f003e23fce3a 0xedd187c00f88ff38

def z321 : W := mkw 0x418cc77c04d0f0d0 0x4106331df01343c3 0x8781cffc03c1f1c3 0x121e073ff00f07c7

def z322 : W := mkw 0xfe563b96ff3a3f06 0x2ff958ee5bfce8fc 0xf87e3f1ffc3e3e3c 0xefe1f8fc7ff0f8f8

def z323 : W := mkw 0x3e753a9300000000 0xb0f9d4ea4c000000 0xb87e3f1f80000020 0x0ee1f8fc7e000000

def z324 : W := mkw 0x017dc23f80175248 0xd005f708fe005d49 0x007fc01f803fc020 0xc401ff007e00ff00

def z325 : W := mkw 0x408457fd845277d8 0x4102115ff61149df 0x80003fff80003fe0 0x320000fffe0000ff

def z326 : W := mkw 0x17a9d4eda2175748 0xf05ea753b6885d5d 0xf7e1f0ffe23ffffa 0xffdf87c3ff88ffff

def z327 : W := mkw 0x418ec77c0cf0f0d0 0x41063b1df033c3c3 0x801fcffc0031f1c0 0x96007f3ff000c7c7

def z328 : W := mkw 0x142150ad80175248 0x00508542b6005d49 0xb461f0ff803fc020 0xced187c3fe00ff00

def z329 : W := mkw 0x142150a922050000 0x00508542a4881400 0xf461f0ffe23fc03a 0xcfd187c3ff88ff00

def z330 : W := mkw 0x3f79800073000000 0x18fde60001cc0000 0x7fffc0007fc0001f 0x0dffff0001ff0000

def z331 : W := mkw 0x3f7b800058280000 0x14fdee000160a000 0x7fffc0007c3e001c 0xcdffff0001f0f800

def z332 : W := mkw 0x7fffd7fdfffff7d9 0x5dffff5ff7ffffdf 0xffffffffffffffff 0xffffffffffffffff

def z333 : W := mkw 0xff7fab127fada805 0x1ffdfeac49feb6a0 0x7fffcf007fffc01f 0xcdffff3c01ffff00

def z334 : W := mkw 0xbff9bdc077402d82 0x3affe6f701dd00b6 0xffffffe07fc03fdf 0x3fffffff81ff00ff

def z335 : W := mkw 0x168014c023400582 0x285a0053008d0016 0xf78030e063c03fdb 0x3bde00c3818f00ff

def z336 : W := mkw 0x3ffffefb58280000 0xf4fffffbed60a000 0xfffffffffc3e003c 0xcffffffffff0f800

def z337 : W := mkw 0x41ffc77f0cf0f0d0 0xd107ff1dfc33c3c3 0xcfffcfff9ff1f1f7 0x9f3fff3ffe7fc7c7

def z338 : W := mkw 0x0000402c00105040 0x00000100b0004141 0x800000fc000031c0 0x12000003f00000c7

def z339 : W := mkw 0x16a154e9234545ca 0x285a8553a48d1517 0x0781c0e003c1c1c3 0x101e0703800f0707

def z340 : W := mkw 0x018ec67808a08000 0x40063b19e0228200 0xcf9fcffc1ff1c017 0x8f3e7f3ff07fc700

def z341 : W := mkw 0x3f7b80007bad8001 0x1cfdee0001eeb600 0x3bfe00007dce000d 0x40eff80001f73800

def z342 : W := mkw 0x0000000023858001 0x08000000008e1600 0x0000000003c1c003 0x00000000000f0700

def z343 : W := mkw 0x0129c02900000000 0xd004a700a4000000 0x0001c00000000000 0x0000070000000000

def z344 : W := mkw 0x142150ada2175748 0x00508542b6885d5d 0x4401c0e0623fffda 0xf11007038188ffff

def z345 : W := mkw 0x4086477c0cf0f0d0 0x4102191df033c3c3 0xc0000ffc1ff1f1d7 0x9300003ff07fc7c7

def z346 : W := mkw 0xabdaad405de8a883 0x3eaf6ab50177a2a2 0x0b9e0f001dc00005 0x002e783c00770000

def z347 : W := mkw 0x3f7bb8837bad8001 0xbcfdeee20deeb600 0x7ffff003ffffc03f 0xcdffffc00fffff00

def z348 : W := mkw 0x14a155eda65777c8 0x00528557b6995ddf 0xffe1ffffffffffff 0xffff87ffffffffff

def z349 : W := mkw 0x3ffdfeff00105040 0xf0fff7fbfc004141 0xffffffff8231f1f2 0x9ffffffffe08c7c7

def z350 : W := mkw 0xbe00398077402d82 0x2af800e601dd00b6 0x700030007fc03fdf 0x31c000c001ff00ff

def z351 : W := mkw 0xfe843fd6f7523f86 0x2bfa10ff5bdd48fe 0xff803fffffc03fff 0x3bfe00ffffff00ff

def z352 : W := mkw 0x0002000059a88001 0x0c0008000166a200 0x000000001dc00005 0x0000000000770000

def z353 : W := mkw 0x7ffffeff08b0d050 0xf1fffffbfc22c341 0xbfffffff8031c020 0x8efffffffe00c700

def z354 : W := mkw 0x142300007bad8001 0x0c508c0001eeb600 0x7461c0007fffc01f 0xcdd1870001ffff00

def z355 : W := mkw 0xe8022904dc3a3a04 0x07a008a41370e8e8 0xf8003f007c3e3e1c 0xebe000fc01f0f8f8

def z356 : W := mkw 0x3ffb85407feda081 0x1cffee1501ffb682 0xffffcfe07ffff1df 0xdfffff3f81ffffc7

def z357 : W := mkw 0xe8567bbfdc3a7f4c 0x07a159eeff70e9fd 0xf87e3ffffc3e3ffc 0xffe1f8fffff0f8ff

def z358 : W := mkw 0x3ffffefb08a08000 0xf0fffffbec228200 0xffffffff9ff1c037 0x8ffffffffe7fc700

def z359 : W := mkw 0xff7ffbbfffbfff4d 0x1ffdffeefffefffd 0xffffffffffffffff 0xffffffffffffffff

def z360 : W := mkw 0xe95eab16dcbaba04 0x07a57aac5b72eae8 0xffffff1ffffffe3f 0xeffffffc7ffffff8

def z361 : W := mkw 0x68562b160c303000 0x01a158ac5830c0c0 0xf87e3f1f9c303034 0x8fe1f8fc7e70c0c0

def z362 : W := mkw 0xa800280050000800 0x02a000a001400020 0x3000300060000e08 0x20c000c001800038

def z363 : W := mkw 0x41dec77e8cfaf2d4 0x45077b1dfa33ebcb 0xcfffcfff9ffff1f7 0xdf3fff3ffe7fffc7

def z364 : W := mkw 0x0000000022050000 0x0000000000881400 0x40000000623fc01a 0xc10000000188ff00

def z365 : W := mkw 0x418ec77caef7f7d8 0x41063b1df2bbdfdf 0xcf9fcffc7fffffdf 0xff3e7f3ff1ffffff

def z366 : W := mkw 0x80802d4004402882 0x220200b5001100a2 0x00000f0000000000 0x0000003c00000000

def z367 : W := mkw 0x68562a16883a1204 0x05a158a85a20e848 0xb87e3f1f803e0020 0xcee1f8fc7e00f800

def z368 : W := mkw 0x3f7faa127bad8001 0x1cfdfea849eeb600 0xffffff1fffffc03f 0xcffffffc7fffff00

def z369 : W := mkw 0xfffffffffe3f7f4c 0xf7fffffffff8fdfd 0xfffffffffe3ffffe 0xfffffffffff8ffff

def z370 : W := mkw 0x3e71000000000000 0x10f9c40000000000 0x3060000000000000 0x00c1800000000000

def z371 : W := mkw 0x57afd7fd0cf0f0d0 0xf15ebf5ff433c3c3 0xcf9fcffc1ff1f1d7 0x9f3e7f3ff07fc7c7

def z372 : W := mkw 0xfe562b16ff3a3a04 0x0ff958ac5bfce8e8 0xfffe3f1ffffe3e3f 0xeffff8fc7ffff8f8

def z373 : W := mkw 0x4084075004402090 0x4102101d40110082 0x00000f0000000000 0x0000003c00000000

def z374 : W := mkw 0xbffbfdedffffffcb 0x3effeff7b7ffffff 0xffffffffffffffff 0xffffffffffffffff

def z375 : W := mkw 0x2a802c4000000000 0x20aa00b100000000 0x0b800f0000000000 0x002e003c00000000

def z376 : W := mkw 0xbe803dc077402d82 0x2afa00f701dd00b6 0x0f800fe01fc001c7 0x103e003f807f0007

def z377 : W := mkw 0x0021402da2175748 0x00008500b6885d5d 0x4061c01fe23ffffa 0xf50187007f88ffff

def z378 : W := mkw 0x17a9d4e923400582 0xf85ea753a48d0016 0x0781c0e003c001c3 0x101e0703800f0007

def z379 : W := mkw 0x017b800008ad8001 0x1405ee000022b600 0x4fffc0001fffc017 0xcd3fff00007fff00

def z380 : W := mkw 0xe8562b16fe3f7f4c 0x07a158ac5bf8fdfd 0xf87e3f1ffe3ffffe 0xffe1f8fc7ff8ffff

def z381 : W := mkw 0xbffdfffb04402d82 0xf2fff7ffec1100b6 0xbfffffff80003fe0 0x3efffffffe0000ff

def z382 : W := mkw 0x010a80007bad8001 0x0c042a0001eeb600 0x4f9fc0007fffc01f 0xcd3e7f0001ffff00

def z383 : W := mkw 0x0000108000000500 0x0000004200000014 0x800030e000003fc0 0x320000c3800000ff

def z384 : W := mkw 0x3e803cc022000500 0x20fa00f300880014 0xff803fe062003fda 0x3bfe00ff818800ff

def z385 : W := mkw 0x3c757abb00000000 0x00f1d5eaec000000 0xbc7fffff80000020 0x0ef1fffffe000000

def z386 : W := mkw 0x418e87540cf0b090 0x41063a1d5033c2c2 0xcb9e0f1c1df03015 0x8f2e783c7077c0c0

def z387 : W := mkw 0xbf7bb8807bad8d03 0x3efdeee201eeb634 0x7ffff0007fffce1f 0xedffffc001ffff38

def z388 : W := mkw 0x3ffdfefba2070708 0xf0fff7fbee881c1c 0xbfffffffe00e0e28 0x6effffffff803838

def z389 : W := mkw 0x0000000000000000 0x0000000000000000 0x4401c0000231c012 0x8d1007000008c700

def z390 : W := mkw 0x40000104045070d0 0x01000004101141c3 0x00000000000031c0 0x10000000000000c7

def z391 : W := mkw 0x0000388300000000 0xa00000e20c000000 0x0000300380000020 0x000000c00e000000

def z392 : W := mkw 0x1421000022050000 0x0050840000881400 0x0401c0000201c002 0x0010070000080700

def z393 : W := mkw 0x800201007fedad83 0x0e00080401ffb6b6 0x400000007fffffdf 0xf100000001ffffff

def z394 : W := mkw 0x418ec7780ce0e0d0 0x41063b1de0338383 0x0f9fcfe01fc1c1c7 0x103e7f3f807f0707

def z395 : W := mkw 0x3ffdfefb22000500 0xf0fff7fbec880014 0xffffffffe2003ffa 0x3fffffffff8800ff

def z396 : W := mkw 0x4006433c0c307040 0x0100190cf030c1c1 0xcc1fcffc1e31f1d6 0x9f307f3ff078c7c7

def z397 : W := mkw 0x28562a1258280000 0x04a158a84960a000 0xf87e3f1ffc3e003c 0xcfe1f8fc7ff0f800

def z398 : W := mkw 0xbe803cc073000d02 0x2afa00f301cc0034 0xbf803fe060000e08 0x2afe00ff81800038

def z399 : W := mkw 0x3fa9fce900000000 0xf0fea7f3a4000000 0xbf81ffe000000000 0x0afe07ff80000000

def z400 : W := mkw 0x28542a1680121200 0x00a150a85a004848 0xf87e3f1fe03e3e38 0xefe1f8fc7f80f8f8

def z401 : W := mkw 0x3ffffefb08ad8001 0xf4fffffbec22b600 0xbfffffff803fc020 0xcefffffffe00ff00

def z402 : W := mkw 0x018cc67800c0c0d0 0x40063319e0030303 0x8f9fcffc03c1c1c3 0x1e3e7f3ff00f0707

def z403 : W := mkw 0x3e710000730d0001 0x1cf9c40001cc3400 0x7461c000623fc01a 0xcdd187000188ff00

def z404 : W := mkw 0x3e0200007bad8001 0x0cf8080001eeb600 0x7f8000007fffc01f 0xc9fe000001ffff00

def z405 : W := mkw 0xfc777bbfdc3a3a04 0x07f1ddeeff70e8e8 0xfc7ffffffc3e3e3c 0xeff1fffffff0f8f8

def z406 : W := mkw 0x400201000ce0a090 0x0100080400338282 0x000000001dc00005 0x0000000000770000

def z407 : W := mkw 0xbffdfffb55402882 0xfafff7ffed5500a2 0xbfffffff9dc00025 0x0efffffffe770000

def z408 : W := mkw 0x2b5a800059a88001 0x1cad6a000166a200 0x7bfe00007dfe001d 0xcdeff80001f7f800

def z409 : W := mkw 0x552fd2bdaab7d758 0x4154bf4af6aadf5d 0xf47ff0ffe23ffffa 0xffd1ffc3ff88ffff

def z410 : W := mkw 0xc0020104ffbfba05 0x0f00080413fefee8 0x400000007ffffe1f 0xe100000001fffff8

def z411 : W := mkw 0x3e7178afa2175748 0xb0f9c5e2be885d5d 0xf461f0ffe23ffffa 0xffd187c3ff88ffff

def z412 : W := mkw 0xc0060314dc3a3a04 0x0700180c5370e8e8 0xc81e0f1c7c3e3e1c 0xef20783c71f0f8f8

def z413 : W := mkw 0x968015c077402d82 0x2a5a005701dd00b6 0x478000e07fc03fdf 0x311e000381ff00ff

def z414 : W := mkw 0x7f7fc23c7bbdd051 0x5dfdff08f1eef741 0x7fffc01c7fffc01f 0xcdffff0071ffff00

def z415 : W := mkw 0x14001084a2121700 0x005000421288485c 0xf46030ffe23e3ffa 0xffd180c3ff88f8ff

def z416 : W := mkw 0x94803dc026402d82 0x225200f7009900b6 0xf4003fe062003fda 0x3bd000ff818800ff

def z417 : W := mkw 0x3e21000073050000 0x08f8840001cc1400 0x7fe1c0007fffc01f 0xcdff870001ffff00

def z418 : W := mkw 0x157dd2bb00000000 0xd055f74aec000000 0xb47ff0ff80000020 0x0ed1ffc3fe000000

def z419 : W := mkw 0x3ffdfefb73000000 0xf8fff7fbedcc0000 0xffffffffffc0003f 0x0fffffffffff0000

def z420 : W := mkw 0x3e8014c073400582 0x28fa005301cd0016 0x7f8000e07fc001df 0x19fe000381ff0007

def z421 : W := mkw 0xc0562b168c3a3a04 0x070158ac5a30e8e8 0x807e3f1f803e3e20 0xe601f8fc7e00f8f8

def z422 : W := mkw 0xc0020104ff7a3f86 0x0f00080413fde8fe 0x400000007ffe3fdf 0xf100000001fff8ff

def z423 : W := mkw 0x0308800001808001 0x180c220000060200 0x0380000001c00001 0x000e000000070000

def z424 : W := mkw 0x142150ad22155548 0x00508542b4885555 0xc401c0fc0231f1d2 0x9f100703f008c7c7

def z425 : W := mkw 0xfc772b16fe3f3a04 0x07f1dcac5bf8fce8 0xfc7fff1ffe3ffe3e 0xeff1fffc7ff8fff8

def z426 : W := mkw 0xe8562b125c282804 0x07a158ac4970a0a0 0x787e0f007c3e001c 0xcde1f83c01f0f800

def z427 : W := mkw 0x7fffffff0c303000 0xf1fffffffc30c0c0 0xffffffff9c303034 0x8ffffffffe70c0c0

def z428 : W := mkw 0x6bde87505de8a091 0x5daf7a1d4177a282 0x0b9e0f001dc00005 0x002e783c00770000

def z429 : W := mkw 0x3e713883a2070708 0xb0f9c4e20e881c1c 0x30603003e00e0e28 0x60c180c00f803838

def z430 : W := mkw 0x7fff87507feda091 0x5dfffe1d41ffb682 0x7fffcf007fffc01f 0xcdffff3c01ffff00

def z431 : W := mkw 0x80807ded84527fca 0x220201f7b61149ff 0x80003fff80003fe0 0x320000fffe0000ff

def z432 : W := mkw 0x55afd7fd2ef5f5d8 0x4156bf5ff4bbd7d7 0xcf9fcffc1ff1f1d7 0x9f3e7f3ff07fc7c7

def z433 : W := mkw 0x2800280000000000 0x00a000a000000000 0xb8003f0000000000 0x0ae000fc00000000

def z434 : W := mkw 0xbffdfffff7577fca 0xfafff7ffffdd5dff 0xffffffffffffffff 0xffffffffffffffff

def z435 : W := mkw 0x3ffb94c07bed8583 0x3cffee5301efb616 0x7fffc0e07fffc1df 0xddffff0381ffff07

def z436 : W := mkw 0x7ffffeff883a1204 0xf5fffffbfe20e848 0xbfffffff803e0020 0xcefffffffe00f800

def z437 : W := mkw 0xfef77fffff7f7fce 0x2ffbddfffffdfdff 0xffffffffffffffff 0xffffffffffffffff

def z438 : W := mkw 0x002150ad80175748 0x00008542b6005d5d 0x8061f0ff803fffe0 0xf60187c3fe00ffff

def z439 : W := mkw 0x1600108023000502 0x28580042008c0014 0x0000000000000000 0x0000000000000000

def z440 : W := mkw 0x142150a9a2074748 0x00508542a6881d1d 0x3461f0e3e20fcfea 0x70d187c38f883f3f

def z441 : W := mkw 0x3f29800073858001 0x18fca60001ce1600 0x7f81c0007fc1c01f 0x09fe070001ff0700

def z442 : W := mkw 0x0108800000000000 0x0004220000000000 0x0f9fc00000000000 0x0c3e7f0000000000

def z443 : W := mkw 0x3ffdc67800000000 0x50fff719e0000000 0xbfffcffc00000000 0x0effff3ff0000000

def z444 : W := mkw 0xa8542a12d00a0a04 0x06a150a84b402828 0xb87e3f1fe00e0e28 0x6ee1f8fc7f803838

def z445 : W := mkw 0x172b80007bad8001 0x1c5cae0001eeb600 0x4781c0007fffc01f 0xc11e070001ffff00

def z446 : W := mkw 0x142150a922054548 0x00508542a4881515 0xb461f0ff8201c1e2 0x1ed187c3fe080707

def z447 : W := mkw 0x3ef13cc300000000 0xb0fbc4f30c000000 0xbfe03fe380000020 0x0aff80ff8e000000

def z448 : W := mkw 0xfffffffb5c282804 0xf7ffffffed70a0a0 0xbfffffff9c000024 0x0efffffffe700000

def z449 : W := mkw 0xe8562b16dc3a3a04 0x07a158ac5b70e8e8 0x481e0f007c3e3e1c 0xe120783c01f0f8f8

def z450 : W := mkw 0x008054e900000000 0xe0020153a4000000 0x000000e000000000 0x0000000380000000

def z451 : W := mkw 0x8000000073000d02 0x0a00000001cc0034 0x0000000060000e08 0x2000000001800038

def z452 : W := mkw 0xbe803dc4f7577fca 0x2afa00f713dd5dff 0xff803fe07fffffdf 0xfbfe00ff81ffffff

def z453 : W := mkw 0x3ffdfefb00c0c0d0 0xf0fff7fbec030303 0xbfffffff83c1c1e3 0x1efffffffe0f0707

def z454 : W := mkw 0x418ec77c0cf0f0d0 0x41063b1df033c3c3 0x8b9e0ffc1dc031c5 0x122e783ff07700c7

def z455 : W := mkw 0x0000000000000000 0x0000000000000000 0x4f8000001fc00017 0x093e0000007f0000

def z456 : W := mkw 0x142150a922054548 0x00508542a4881515 0x7461c0e0623fc1da 0xddd187038188ff07

def z457 : W := mkw 0xfed63fd6dc3a3a04 0x27fb58ff5b70e8e8 0xfffe3ffffc3e3e3c 0xeffff8fffff0f8f8

def z458 : W := mkw 0x542753bdae377748 0x01509d4ef6b8dddd 0xfc7ffffffe3ffffe 0xfff1fffffff8ffff

def z459 : W := mkw 0x3ffffefffbbfd749 0xfcfffffbffeeff5d 0xffffffffffffffff 0xffffffffffffffff

def z460 : W := mkw 0xfed63fd27f682d86 0x2ffb58ff49fda0b6 0xff9e3fe07fc03fdf 0x3bfe78ff81ff00ff

def z461 : W := mkw 0x0000402ca2175748 0x00000100b2885d5d 0xc401c0fc623fffda 0xff100703f188ffff

def z462 : W := mkw 0x14211081a2070708 0x0050844206881c1c 0xf46030e3e20e3ffa 0x7bd180c38f8838ff

def z463 : W := mkw 0x17fdd6fb00000000 0xf05ff75bec000000 0x07ffc0ff80000020 0x041fff03fe000000

def z464 : W := mkw 0x0129800000858001 0x1004a60000021600 0x0001c0000001c000 0x0000070000000700

def z465 : W := mkw 0xfe823dc4ff7a3f86 0x2ffa08f713fde8fe 0xff803fe07ffe3fdf 0xfbfe00ff81fff8ff

def z466 : W := mkw 0x57afc77c2ff5f0d1 0x595ebf1df0bfd7c3 0xcf9fcffc1ff1f1d7 0x9f3e7f3ff07fc7c7

def z467 : W := mkw 0x7f7f83147fbdb001 0x1dfdfe0c51fef6c0 0xffffcf1c7ffff01f 0xcfffff3c71ffffc0

def z468 : W := mkw 0x17a9d4e922054548 0xf05ea753a4881515 0x0781c0e00201c1c2 0x101e070380080707

def z469 : W := mkw 0xe8562b16ff7a3f86 0x0fa158ac5bfde8fe 0xf87e3f1ffffe3fff 0xffe1f8fc7ffff8ff

def z470 : W := mkw 0x015a800008a88001 0x14056a000022a200 0x001e000000000000 0x0000780000000000

def z471 : W := mkw 0x3f7b9081fbaf8709 0x1cfdee4207eebe1c 0x7ffff003ffffce3f 0xedffffc00fffff38

def z472 : W := mkw 0x3c757abfa2175748 0x00f1d5eafe885d5d 0xfc7fffffe23ffffa 0xfff1ffffff88ffff

def z473 : W := mkw 0xbf7ba802fbaf8a05 0x1efdeea00beebe28 0x7ffff003ffffce3f 0xedffffc00fffff38

def z474 : W := mkw 0xe8542b16d41a3a04 0x07a150ac5b5068e8 0xb0603f1fe00e3e28 0x62c180fc7f8038f8

def z475 : W := mkw 0x3ffdfefb730d0001 0xfcfff7fbedcc3400 0xbfffffffe00e0028 0x4effffffff803800

def z476 : W := mkw 0x018ac46808e0c0d0 0x40062b11a0238303 0x4f9fc0e01ff1c1d7 0x9d3e7f03807fc707

def z477 : W := mkw 0x80847ffb04402d82 0xe20211ffec1100b6 0x80003fff80003fe0 0x320000fffe0000ff

def z478 : W := mkw 0x017b80007bad8001 0x1c05ee0001eeb600 0x407fc0007fffc01f 0xc501ff0001ffff00

def z479 : W := mkw 0x0054021200000000 0x0001500848000000 0x007e001f80000020 0x0401f8007e000000

def z480 : W := mkw 0x14210004a2175748 0x0050840012885d5d 0x7461c000623fffda 0xfdd187000188ffff

def z481 : W := mkw 0xbfa9fde977402d82 0xfafea7f7a5dd00b6 0xff81ffe07fc03fdf 0x3bfe07ff81ff00ff

def z482 : W := mkw 0x140050ac22105540 0x00500142b0884155 0xf401f0fc6231ffda 0xbfd007c3f188c7ff

def z483 : W := mkw 0x14a57efb00000000 0xe05295fbec000000 0xb461ffff80000020 0x0ed187fffe000000

def z484 : W := mkw 0x2bdcee7a00000000 0xf0af73b9e8000000 0x8f9fcffc00000000 0x0e3e7f3ff0000000

def z485 : W := mkw 0x7fffffff7ffdf0d1 0xfdfffffffdfff7c3 0xfffffffffffff1ff 0xdfffffffffffffc7

def z486 : W := mkw 0x018cfefb00000000 0xe00633fbec000000 0x8f9fffff80000020 0x0e3e7ffffe000000

def z487 : W := mkw 0x3f79800023858001 0x18fde600008e1600 0x3fffc00003c1c003 0x0cffff00000f0700

def z488 : W := mkw 0x1421402c22155040 0x00508500b0885541 0xf461c0fc623ff1da 0xdfd18703f188ffc7

def z489 : W := mkw 0x400201047ffdf0d1 0x0d00080411fff7c3 0x400000007ffff1df 0xd100000001ffffc7

def z490 : W := mkw 0xffdefffefffaffd6 0x6fff7bfffbffebff 0xffffffffffffffff 0xffffffffffffffff

def z491 : W := mkw 0x0000000022054548 0x0000000000881515 0x000000000201c1c2 0x1000000000080707

def z492 : W := mkw 0x0280044001400082 0x280a001100050002 0x0380000001c00001 0x000e000000070000

def z493 : W := mkw 0x3fffae527bad8001 0xfcfffeb949eeb600 0x7fffcf007fffc01f 0xcdffff3c01ffff00

def z494 : W := mkw 0x3e803cc073000000 0x28fa00f301cc0000 0xff803fe07fc0001f 0x0bfe00ff81ff0000

def z495 : W := mkw 0x1729800023858001 0x185ca600008e1600 0x77e1c00063ffc01b 0xcddf8700018fff00

def z496 : W := mkw 0x418ec67c08b0d050 0x41063b19f022c341 0x8f9fcffc0031c000 0x8e3e7f3ff000c700

def z497 : W := mkw 0x0000000480121200 0x0000000012004848 0x40000000603e3e18 0xe10000000180f8f8

def z498 : W := mkw 0x3f7dfabb00000000 0xf0fdf7eaec000000 0x307ff01f80000020 0x04c1ffc07e000000

def z499 : W := mkw 0x3c7300007a2d0000 0x04f1cc0001e8b400 0x7c7fc0007e3fc01e 0xcdf1ff0001f8ff00

def z500 : W := mkw 0x6bdec77c5df8f0d1 0x5daf7b1df177e3c3 0xcf9fcffc1ff1f1d7 0x9f3e7f3ff07fc7c7

def z501 : W := mkw 0x69deef7e0cf0f0d0 0x41a77bbdf833c3c3 0xffffffff9ff1f1f7 0x9ffffffffe7fc7c7

def z502 : W := mkw 0x3ffdae5200000000 0xf0fff6b948000000 0x3fffcf0000000000 0x0cffff3c00000000

def z503 : W := mkw 0x00000000a2070708 0x0000000002881c1c 0x00000000600e0e08 0x6000000001803838

def z504 : W := mkw 0xbe00010077402d82 0x0af8000401dd00b6 0x7f8000007fc03fdf 0x39fe000001ff00ff

def z505 : W := mkw 0x1788d4e823c0c5d2 0x685e2353a08f0317 0x0781c0e003c1c1c3 0x101e0703800f0707

def z506 : W := mkw 0x142150ada2175748 0x00508542b6885d5d 0x0461c0ff823fc1e2 0xd4118703fe08ff07

def z507 : W := mkw 0xfe847ffc77507dd2 0x6bfa11fff1dd41f7 0xff803ffc7fc03fdf 0x3bfe00fff1ff00ff

def z508 : W := mkw 0x1621000023050001 0x18588400008c1400 0x0000000000000000 0x0000000000000000

def z509 : W := mkw 0x2a50280200000000 0xb0a940a008000000 0x0000000000000000 0x0000000000000000

def z510 : W := mkw 0x0000402800004040 0x00000100a0000101 0x0401c0e00201c1c2 0x1010070380080707

def z511 : W := mkw 0xfe863fd47f703d82 0x2bfa18ff51fdc0f6 0xff9e3ffc7ff03fdf 0xbffe78fff1ffc0ff

def z512 : W := mkw 0x017bc02d88bfd249 0x1405ef00b622ff49 0x007fc01f803fc020 0xc401ff007e00ff00

def z513 : W := mkw 0x418e87500ce0a090 0x41063a1d40338282 0x4f9fcf001ff1c017 0x8d3e7f3c007fc700

def z514 : W := mkw 0xbea13dc1f7472f8a 0x2afa84f707dd1cbe 0xffe03fe3ffce3fff 0x7bff80ff8fff38ff

def z515 : W := mkw 0x3f7bd0a97badc549 0x1cfdef42a5eeb715 0x7fffc0e07fffc1df 0xddffff0381ffff07

def z516 : W := mkw 0x0084467800000000 0x40021119e0000000 0x80000ffc00000000 0x0200003ff0000000

def z517 : W := mkw 0x3ffdfeff80125748 0xf0fff7fbfe00495d 0xbfffffff80003fe0 0x3efffffffe0000ff

def z518 : W := mkw 0x3e713883730d0001 0xbcf9c4e20dcc3400 0x30603003e00e0028 0x40c180c00f803800

def z519 : W := mkw 0x54a557fda65777d8 0x4152955ff6995ddf 0xf461ffffe23ffffa 0xffd187ffff88ffff

def z520 : W := mkw 0x14210004a2171200 0x0050840012885c48 0xf461f01fe23ffe3a 0xefd187c07f88fff8

def z521 : W := mkw 0x0000010004402080 0x0000000400110082 0x400000001fc031d7 0x11000000007f00c7

def z522 : W := mkw 0x142150a922054548 0x00508542a4881515 0xf401f0e06201ffda 0x3bd007c3818807ff

def z523 : W := mkw 0x410a81040cf0f0d0 0x01042a041033c3c3 0x4f9fc0001ff1f1d7 0x9d3e7f00007fc7c7

def z524 : W := mkw 0x0000000000000000 0x0000000000000000 0xc40000e0020031d2 0x1b100003800800c7

def z525 : W := mkw 0xe9deaf56dcfaba94 0x47a77abd5b73eaea 0xfbfe3f1ffdfe3e3d 0xefeff8fc7ff7f8f8

def z526 : W := mkw 0x410e83140cb0b000 0x01043a0c5032c2c0 0xcf9fcf1c1ff1f017 0x8f3e7f3c707fc7c0

def z527 : W := mkw 0xbc7178aff21f5f4c 0x06f1c5e2bfc87d7d 0xf461f0ffe23ffffa 0xffd187c3ff88ffff

def z528 : W := mkw 0xeb8eef7c5df0f8d2 0x6bae3bbdf177c3e3 0xcf9fcffc1ff1f1d7 0x9f3e7f3ff07fc7c7

def z529 : W := mkw 0x3e847efb00000000 0xe0fa11fbec000000 0xbf803fff80000020 0x0afe00fffe000000

def z530 : W := mkw 0xe8d63fd6dc7a3f86 0x27a358ff5b71e8fe 0xf87e3ffffc3e3ffc 0xffe1f8fffff0f8ff

def z531 : W := mkw 0x1400108022000500 0x0050004200880014 0x3000300060000e08 0x20c000c001800038

def z532 : W := mkw 0xc0062b16dc3a3a04 0x070018ac5b70e8e8 0xc0003f1ffc3e3e3c 0xe30000fc7ff0f8f8

def z533 : W := mkw 0x0000000073000000 0x0800000001cc0000 0x400000007fc0001f 0x0100000001ff0000

def z534 : W := mkw 0xbe00388073000d02 0x2af800e201cc0034 0x7f8030007fc00e1f 0x29fe00c001ff0038

def z535 : W := mkw 0xffffbfd6ffffbf87 0x3ffffeff5bfffefe 0xffffffffffffffff 0xffffffffffffffff

def z536 : W := mkw 0x410ec33c0cb0f050 0x41043b0cf032c3c1 0xc81fcf1c1c31f014 0x8f207f3c7070c7c0

def z537 : W := mkw 0xaa802d4077402d82 0x2aaa00b501dd00b6 0x4b800f007fc03fdf 0x312e003c01ff00ff

def z538 : W := mkw 0x2bdeae5259a88001 0xfcaf7ab94966a200 0x0b9e0f001dc00005 0x002e783c00770000

def z539 : W := mkw 0xe9deef7e5cf8f8d4 0x47a77bbdf973e3e3 0xcf9fcffc1ff1f1d7 0x9f3e7f3ff07fc7c7

def z540 : W := mkw 0xfe773b97dc3a3a04 0xb7f9dcee5f70e8e8 0xf87e3f1ffc3e3e3c 0xefe1f8fc7ff0f8f8

def z541 : W := mkw 0x417fc23f883a1204 0xd505ff08fe20e848 0x007fc01f803e0020 0xc401ff007e00f800

def z542 : W := mkw 0xc0042b1684123a04 0x030010ac5a1048e8 0xf0603f1fe03e3e38 0xefc180fc7f80f8f8

def z543 : W := mkw 0x417fc23f08b0d050 0xd105ff08fc22c341 0x007fc01f8031c020 0x8401ff007e00c700

def z544 : W := mkw 0x7f8efffc0cf0f0d0 0x61fe3bfff033c3c3 0xff9ffffc1ff1f1d7 0x9ffe7ffff07fc7c7

def z545 : W := mkw 0x40560216883a1204 0x050158085a20e848 0xf07e301fe03e3e38 0xefc1f8c07f80f8f8

def z546 : W := mkw 0x000050ada2175748 0x00000142b6885d5d 0xc00030ffe23ffffa 0xf30000c3ff88ffff

def z547 : W := mkw 0x8000280280020a04 0x020000a00a000828 0x0000300380000e20 0x200000c00e000038

def z548 : W := mkw 0xe8562b16dcfafad4 0x07a158ac5b73ebeb 0xf87e3f1fffffffff 0xffe1f8fc7fffffff

def z549 : W := mkw 0x3f798000730d0001 0x1cfde60001cc3400 0x3fffc000600e0008 0x4cffff0001803800

def z550 : W := mkw 0xa8502902d40a2a04 0x06a140a40b5028a8 0xf8603f03fc0e3e3c 0x6be180fc0ff038f8

def z551 : W := mkw 0xbe803cc073400d82 0x2afa00f301cd0036 0x378030e063c00fcb 0x30de00c3818f003f

def z552 : W := mkw 0x172b80002ba58001 0x185cae0000ae9600 0x4f9fc0001ff1c017 0x8d3e7f00007fc700

def z553 : W := mkw 0x4004031404103000 0x0100100c501040c0 0x80000f1c00003000 0x0200003c700000c0

def z554 : W := mkw 0x2800000050000000 0x00a0000001400000 0x780000007c00001c 0x09e0000001f00000

def z555 : W := mkw 0x1621108100000000 0xb058844204000000 0x0000000000000000 0x0000000000000000

def z556 : W := mkw 0x3ffdfffb04402080 0xf0fff7ffec110082 0xffffffff9fc031f7 0x1ffffffffe7f00c7

def z557 : W := mkw 0xeb8eaf505de0a892 0x6bae3abd417782a2 0x0b9e0f001dc00005 0x002e783c00770000

def z558 : W := mkw 0x3f0a80007ba08000 0x08fc2a0001ee8200 0x7f9fc0007ff1c01f 0x8dfe7f0001ffc700

def z559 : W := mkw 0xe8562b12dc2a2a04 0x07a158ac4b70a8a8 0x387e3f03fc0e0e2c 0x60e1f8fc0ff03838

def z560 : W := mkw 0x142350adfbbfd749 0x0c508d42b7eeff5d 0xf461f0ffffffffff 0xffd187c3ffffffff

def z561 : W := mkw 0x00000000730d0001 0x0c00000001cc3400 0x00000000600e0008 0x4000000001803800

def z562 : W := mkw 0x28542a1200000000 0x00a150a848000000 0x081e0f0000000000 0x0020783c00000000

def z563 : W := mkw 0xbe803dc077402d82 0x2afa00f701dd00b6 0x3b803f007dc00e0d 0x20ee00fc01f70038

def z564 : W := mkw 0xabdcaf5255402882 0xfaaf72bd495500a2 0x0b9e0f001dc00005 0x002e783c00770000

def z565 : W := mkw 0xbe713883d00a0a04 0xb6f9c4e20f402828 0x30603003e00e0e28 0x60c180c00f803838

def z566 : W := mkw 0x0188c46800000000 0x40062311a0000000 0x0781c0e000000000 0x001e070380000000

def z567 : W := mkw 0x00710000000d0001 0x1401c40000003400 0x00600000000e0000 0x4001800000003800

def z568 : W := mkw 0x0000402d80125248 0x00000100b6004949 0x0000001f80000020 0x000000007e000000

def z569 : W := mkw 0x80000104f7577fca 0x0a00000413dd5dff 0x400000007fffffdf 0xf100000001ffffff

def z570 : W := mkw 0x157b80002aad8001 0x1455ee0000aab600 0x747fc000623fc01a 0xcdd1ff000188ff00

def z571 : W := mkw 0x17a9c46823c5c0d1 0x585ea711a08f1703 0x0781c0e003c1c1c3 0x101e0703800f0707

def z572 : W := mkw 0x000050ad80125748 0x00000142b600495d 0xc401f0ff8231fff2 0xbf1007c3fe08c7ff

def z573 : W := mkw 0xa8522802d82a0a04 0x06a148a00b60a828 0x787e3003fc3e0e3c 0xede1f8c00ff0f838

def z574 : W := mkw 0x142150ada2175748 0x00508542b6885d5d 0x8401f0ff8201ffe2 0x321007c3fe0807ff

def z575 : W := mkw 0x168015c027402582 0x285a0057009d0096 0xcf800fe01fc031d7 0x1b3e003f807f00c7

def z576 : W := mkw 0x0021402d80175248 0x00008500b6005d49 0xc461c0ff823ff1f2 0xdf118703fe08ffc7

def z577 : W := mkw 0xbe803dc4f7523f82 0x2afa00f713dd48fe 0xffe03ffffffe3fff 0xffff80fffffff8ff

def z578 : W := mkw 0x008014c000400582 0x2002005300010016 0x000000e0000001c0 0x1000000380000007

def z579 : W := mkw 0xfffdffff84123a04 0xf3fff7fffe1048e8 0xbfffffff80003e20 0x2efffffffe0000f8

def z580 : W := mkw 0x14211085a2175748 0x0050844216885d5d 0x70603003e23ffffa 0xf1c180c00f88ffff

def z581 : W := mkw 0x4084477c045070d0 0x4102111df01141c3 0xc401cffc0231f1d2 0x9f10073ff008c7c7

def z582 : W := mkw 0xe8562b125c282804 0x07a158ac4970a0a0 0xf81e3f007c003e1c 0x2be078fc01f000f8

def z583 : W := mkw 0x285200007bad8001 0x0ca1480001eeb600 0x787e00007fffc01f 0xcde1f80001ffff00

def z584 : W := mkw 0x2b5a800059a88001 0x1cad6a000166a200 0x4f9fc0001ff1c017 0x8d3e7f00007fc700

def z585 : W := mkw 0xe8520104dc3a3a04 0x07a148041370e8e8 0x787e00007c3e3e1c 0xede1f80001f0f8f8

def z586 : W := mkw 0x417fc23c08bdd051 0x5505ff08f022f741 0x007fc01c003fc000 0xc401ff007000ff00

def z587 : W := mkw 0x418ec67c08f0d0d0 0x41063b19f023c343 0x079fc0fc03f1c1c3 0x941e7f03f00fc707

def z588 : W := mkw 0x418ec77c0c303000 0x41063b1df030c0c0 0xcf9fcffc1c303014 0x8f3e7f3ff070c0c0

def z589 : W := mkw 0xe8d62f56dc7a3a84 0x07a358bd5b71e8ea 0xfffe3ffffffe3fff 0xfffff8fffffff8ff

def z590 : W := mkw 0x3e00000000000000 0x00f8000000000000 0x3f80000000000000 0x08fe000000000000

def z591 : W := mkw 0x3f79b88300000000 0xb0fde6e20c000000 0x3ffff00380000020 0x0cffffc00e000000

def z592 : W := mkw 0xeb5eab16ddbaba05 0x1fad7aac5b76eae8 0xfbfe3f1ffdfe3e3d 0xefeff8fc7ff7f8f8

def z593 : W := mkw 0x017fc23b08ad8001 0xd405ff08ec22b600 0x007fc01f803fc020 0xc401ff007e00ff00

def z594 : W := mkw 0x68560216d83a1204 0x05a158085b60e848 0x787e001ffc3e003c 0xcde1f8007ff0f800

def z595 : W := mkw 0xc18eef7e8cf2fad4 0x43063bbdfa33cbeb 0xcf9fffff9ff1fff7 0xbf3e7ffffe7fc7ff

def z596 : W := mkw 0xe95eeb3edcbafa54 0x47a57bacfb72ebe9 0xf87fff1ffc3ffe3c 0xefe1fffc7ff0fff8

def z597 : W := mkw 0x14211085a2171708 0x0050844216885c5c 0xf060301fe03e3e38 0xefc180c07f80f8f8

def z598 : W := mkw 0x4002412c0cf0f0d0 0x01000904b033c3c3 0xc401c0fc1ff1f1d7 0x9f100703f07fc7c7

def z599 : W := mkw 0x3e7150adf31f5749 0x1cf9c542b7cc7d5d 0xf461f0ffe23ffffa 0xffd187c3ff88ffff

def z600 : W := mkw 0x0071000300000000 0x9001c4000c000000 0x0060000380000020 0x000180000e000000

def z601 : W := mkw 0x3ffbc4687bedc0d1 0x5cffef11a1efb703 0x7fffc0e07fffc1df 0xddffff0381ffff07

def z602 : W := mkw 0x418ec77c7ffdf0d1 0x4d063b1df1fff7c3 0xcf9fcffc7ffff1df 0xdf3e7f3ff1ffffc7

def z603 : W := mkw 0xd4257bbfa6177f4c 0x035095eefe985dfd 0xf461ffffe23ffffa 0xffd187ffff88ffff

def z604 : W := mkw 0x15add6fda2175748 0x4056b75bf6885d5d 0xffffffffe23ffffa 0xffffffffff88ffff

def z605 : W := mkw 0xffffffffff7a3f86 0xfffffffffffde8fe 0xfffffffffffe3fff 0xfffffffffffff8ff

def z606 : W := mkw 0x00000004a2175748 0x0000000012885d5d 0xf060301fe23ffffa 0xffc180c07f88ffff

def z607 : W := mkw 0x3f798000738d8001 0x1cfde60001ce3600 0x37e1c00063cfc00b 0x40df8700018f3f00

def z608 : W := mkw 0x297b800058ad8001 0x14a5ee000162b600 0x787fc0007c3fc01c 0xcde1ff0001f0ff00

def z609 : W := mkw 0xbc713883f20f0f0c 0x06f1c4e20fc83c3c 0x30603003e00e0e28 0x60c180c00f803838

def z610 : W := mkw 0x8000290004002800 0x020000a4001000a0 0x80003f0000003e00 0x220000fc000000f8

def z611 : W := mkw 0x142150a9a2070708 0x00508542a6881c1c 0xb461f0ffe00e0e28 0x6ed187c3ff803838

def z612 : W := mkw 0x578ed7fc2ff0f5d2 0x695e3b5ff0bfc3d7 0xcf9fcffc1ff1f1d7 0x9f3e7f3ff07fc7c7

def z613 : W := mkw 0x0000108180020708 0x000000420600081c 0x0000300380000e20 0x200000c00e000038

def z614 : W := mkw 0x0021402900000000 0x00008500a4000000 0x0061c01f80000020 0x040187007e000000

def z615 : W := mkw 0x17a9d4e900c0c0d0 0xf05ea753a4030303 0x0781c0e003c1c1c3 0x101e0703800f0707

def z616 : W := mkw 0x3e711081f30f0709 0x1cf9c44207cc3c1c 0x30603003e00e0e28 0x60c180c00f803838

def z617 : W := mkw 0x3e2150adf3175748 0x08f88542b7cc5d5d 0xffe1f0ffffffffff 0xffff87c3ffffffff

def z618 : W := mkw 0x410ec33c0cf0f0d0 0x41043b0cf033c3c3 0x401fc01c1ff1f1d7 0x95007f00707fc7c7

def z619 : W := mkw 0x3e710000730d0001 0x1cf9c40001cc3400 0x7fe000007fce001f 0x49ff800001ff3800

def z620 : W := mkw 0xa850280250080804 0x06a140a009402020 0x0000000000000000 0x0000000000000000

def z621 : W := mkw 0x3f8cfef800000000 0x60fe33fbe0000000 0xbf9ffffc00000000 0x0efe7ffff0000000

def z622 : W := mkw 0x3f79800022050000 0x10fde60000881400 0x7fffc000623fc01a 0xcdffff000188ff00

def z623 : W := mkw 0x410e821008a08010 0x41043a0840228200 0x001e000000000000 0x0000780000000000

def z624 : W := mkw 0x3fdcbed200000000 0xf0ff72fb48000000 0xbf9e3fe000000000 0x0afe78ff80000000

def z625 : W := mkw 0xeb5eab125da8a805 0x1fad7aac4976a2a0 0x0b9e0f001dc00005 0x002e783c00770000

def z626 : W := mkw 0x1421108122050508 0x0050844204881414 0x0000000000000000 0x0000000000000000

def z627 : W := mkw 0x410ec23c08b0d050 0x41043b08f022c341 0x4f9fc01c1ff1c017 0x8d3e7f00707fc700

def z628 : W := mkw 0xe9deef7edc3a3a04 0x47a77bbdfb70e8e8 0xfffffffffc3e3e3c 0xeffffffffff0f8f8

def z629 : W := mkw 0x0002000008ad8001 0x040008000022b600 0x00000000003fc000 0xc00000000000ff00

def z630 : W := mkw 0x14a57effa2175748 0xe05295fbfe885d5d 0xf461ffffe23ffffa 0xffd187ffff88ffff

def z631 : W := mkw 0x17adfefb00000000 0xf05eb7fbec000000 0x8781ffff80000020 0x021e07fffe000000

def z632 : W := mkw 0x3ffdfefb00000000 0xf0fff7fbec000000 0x0f9fcfe000000000 0x003e7f3f80000000

def z633 : W := mkw 0x3e80054077402080 0x08fa001501dd0082 0xff800fe07fc031df 0x1bfe003f81ff00c7

def z634 : W := mkw 0xe97fab16dcbfba05 0x17a5feac5b72fee8 0xf87fff1ffc3ffe3c 0xefe1fffc7ff0fff8

def z635 : W := mkw 0xebdeaf525c282804 0xf7af7abd4970a0a0 0x0b9e0f001c000004 0x002e783c00700000

def z636 : W := mkw 0x0080044000400080 0x0002001100010002 0x078000e003c001c3 0x101e0003800f0007

def z637 : W := mkw 0x7fffc77c0cf0f0d0 0x51ffff1df033c3c3 0xffffcffc1ff1f1d7 0x9fffff3ff07fc7c7

def z638 : W := mkw 0x00804468004040d0 0x40020111a0010103 0x000000e0000001c0 0x1000000380000007

def z639 : W := mkw 0x14001084a2175748 0x0050004212885d5d 0xf40030e0623fffda 0xfbd000c38188ffff

def z640 : W := mkw 0xbffdfffb54002800 0xf2fff7ffed5000a0 0xfffffffffc003e3c 0x2ffffffffff000f8

def z641 : W := mkw 0x0000000400105040 0x0000000010004141 0x400000000231f1d2 0x910000000008c7c7

def z642 : W := mkw 0xa8803dc054402d82 0x22a200f7015100b6 0xf8003fe07c003fdc 0x3be000ff81f000ff

def z643 : W := mkw 0xbffffffb7fedad83 0xfeffffffedffb6b6 0xffffffffffffffff 0xffffffffffffffff

def z644 : W := mkw 0x3f7b800008ad8001 0x14fdee000022b600 0x3fffc000003fc000 0xccffff000000ff00

def z645 : W := mkw 0xbe2178adf3175f4a 0x2af885e2b7cc5d7d 0xf461f0ffe23ffffa 0xffd187c3ff88ffff

def z646 : W := mkw 0x3ffffefb59a88001 0xfcfffffbed66a200 0xbfffffff9dc00025 0x0efffffffe770000

def z647 : W := mkw 0x142150a900000000 0x00508542a4000000 0x0401c0e000000000 0x0010070380000000

def z648 : W := mkw 0x0004423b00000000 0xc0001108ec000000 0x0000001f80000020 0x000000007e000000

def z649 : W := mkw 0x4056021208280004 0x050158084820a000 0x001e000000000000 0x0000780000000000

def z650 : W := mkw 0xfe772b16ff3f3a05 0x1ff9dcac5bfcfce8 0xf87e3f1ffc3e3e3c 0xefe1f8fc7ff0f8f8

def z651 : W := mkw 0xe8566b3edc3a7a44 0x07a159acfb70e9e9 0xfc7ffffffe3ffffe 0xfff1fffffff8ffff

def z652 : W := mkw 0x3f7fc23b7bad8001 0xdcfdff08edeeb600 0x7fffc01fffffc03f 0xcdffff007fffff00

def z653 : W := mkw 0x942151adf7577fca 0x0a508546b7dd5dff 0xf461f0ffffffffff 0xffd187c3ffffffff

def z654 : W := mkw 0xbe823dc07fedad83 0x2efa08f701ffb6b6 0xff803fe07fffffdf 0xfbfe00ff81ffffff

def z655 : W := mkw 0x4004423c00105050 0x41001108f0004141 0x0000001c00000000 0x0000000070000000

def z656 : W := mkw 0xbe802d4077402882 0x2afa00b501dd00a2 0x7f800f007fc0001f 0x09fe003c01ff0000

def z657 : W := mkw 0xa8502806d01a1a04 0x06a140a01b406868 0xf060301fe03e3e38 0xefc180c07f80f8f8

def z658 : W := mkw 0x685603145c383000 0x05a1580c5170e0c0 0xf87e0f1c7c3e301c 0xcfe1f83c71f0f8c0

def z659 : W := mkw 0x3e00000073000000 0x08f8000001cc0000 0x3000000060000008 0x00c0000001800000

def z660 : W := mkw 0x1400000022000000 0x0050000000880000 0x740000006200001a 0x09d0000001880000

def z661 : W := mkw 0x0000000400101000 0x0000000010004040 0xc000001c00303010 0x8f0000007000c0c0

def z662 : W := mkw 0x410ec23c08b0d050 0x41043b08f022c341 0xc41fc0fc0231f1d2 0x9f107f03f008c7c7

def z663 : W := mkw 0x1600000023000000 0x08580000008c0000 0x0780000003c00003 0x001e0000000f0000

def z664 : W := mkw 0x41ffc77c0cfdf0d1 0x5507ff1df033f7c3 0xcfffcffc1ffff1d7 0xdf3fff3ff07fffc7

def z665 : W := mkw 0x418e87500ce0a090 0x41063a1d40338282 0xcf9e0fe01fc031d7 0x1b3e783f807f00c7

def z666 : W := mkw 0x3f7b80007bad8001 0x1cfdee0001eeb600 0x0f9fc0001fc1c007 0x003e7f00007f0700

def z667 : W := mkw 0x7f7b81047ffdf0d1 0x1dfdee0411fff7c3 0x7fffc0007ffff1df 0xddffff0001ffffc7

def z668 : W := mkw 0xa8542b1254002800 0x02a150ac495000a0 0xf87e3f1ffc003e3c 0x2fe1f8fc7ff000f8

def z669 : W := mkw 0xc0020104dc3a3a04 0x070008041370e8e8 0xf060301ffc3e3e3c 0xefc180c07ff0f8f8

def z670 : W := mkw 0x3f79d0a900000000 0x10fde742a4000000 0xbffff0ff80000020 0x0effffc3fe000000

def z671 : W := mkw 0xbe807dedf7527fca 0x2afa01f7b7dd49ff 0xff803fffffc03fff 0x3bfe00ffffff00ff

def z672 : W := mkw 0x168014c000000000 0x205a005300000000 0x078000e000000000 0x001e000380000000

def z673 : W := mkw 0x0000000080020200 0x0000000002000808 0x30603003e00e0e28 0x60c180c00f803838

def z674 : W := mkw 0x00500002800a0204 0x040140000a002808 0x00600003800e0020 0x400180000e003800

def z675 : W := mkw 0x4077423f883f524c 0x0501dd08fe20fd49 0x007fc01f803fc020 0xc401ff007e00ff00

def z676 : W := mkw 0xfffffffc7ffdfdd3 0x7ffffffff1fff7f7 0xfffffffc7fffffdf 0xfffffffff1ffffff

def z677 : W := mkw 0xaa802d4055402882 0x2aaa00b5015500a2 0xcf800fe01fc031d7 0x1b3e003f807f00c7

def z678 : W := mkw 0x418cc77c045070d0 0x4106331df01141c3 0x8f9fcffc000031c0 0x1e3e7f3ff00000c7

def z679 : W := mkw 0x0000402800000000 0x00000100a0000000 0x8401c0fc00000000 0x0e100703f0000000

def z680 : W := mkw 0x0179800000000000 0x1005e60000000000 0x007fc00000000000 0x0401ff0000000000

def z681 : W := mkw 0x28520004d83a1200 0x04a148001360e848 0xf87e301ffc3e3e3c 0xefe1f8c07ff0f8f8

def z682 : W := mkw 0xc0042b1204002804 0x030010ac481000a0 0x00000f0000000000 0x0000003c00000000

def z683 : W := mkw 0xfc563b96fe3a3f04 0x07f158ee5bf8e8fc 0xfc7e3ffffe3e3ffe 0xfff1f8fffff8f8ff

def z684 : W := mkw 0x3f7b8004fbbf9201 0x1cfdee0013eefe48 0xfffff01ffffffe3f 0xefffffc07ffffff8

def z685 : W := mkw 0x417f821688bf9205 0x1505fe085a22fe48 0x007fc01f803fc020 0xc401ff007e00ff00

def z686 : W := mkw 0x17add6f900000000 0xf05eb75be4000000 0x8f9fcffc00000000 0x0e3e7f3ff0000000

def z687 : W := mkw 0x0000000000000000 0x0000000000000000 0x70600000603e0018 0xcdc180000180f800

def z688 : W := mkw 0xe8562a16d83a1a04 0x07a158a85b60e868 0x307e301fe03e0e28 0xe4c1f8c07f80f838

def z689 : W := mkw 0x1421000022050000 0x0050840000881400 0x30600000600e0008 0x40c1800001803800

def z690 : W := mkw 0x7fffffffaef7f7d8 0xf1fffffffebbdfdf 0xffffffffffffffff 0xffffffffffffffff

def z691 : W := mkw 0x3ffdfeff80175248 0xf0fff7fbfe005d49 0xbfffffff803fc020 0xcefffffffe00ff00

def z692 : W := mkw 0x1421108022050500 0x0050844200881414 0xf461f0e0623fffda 0xffd187c38188ffff

def z693 : W := mkw 0x1729d0ada397d749 0x185ca742b68e5f5d 0xf7e1f0ffe3fffffb 0xffdf87c3ff8fffff

def z694 : W := mkw 0x2a50000051080001 0x1ca9400001442000 0x0000000000000000 0x0000000000000000

def z695 : W := mkw 0xffffffffffbfba05 0xfffffffffffefee8 0xfffffffffffffe3f 0xeffffffffffffff8

def z696 : W := mkw 0xc18efffc0cf0fdd2 0x63063bfff033c3f7 0xcf9ffffc1ff1ffd7 0xbf3e7ffff07fc7ff

def z697 : W := mkw 0x3c7350adfa3f5748 0x04f1cd42b7e8fd5d 0xfc7ff0fffe3ffffe 0xfff1ffc3fff8ffff

def z698 : W := mkw 0x418ec7780ce0a090 0x41063b1de0338282 0x8f9fcffc1dc00005 0x0e3e7f3ff0770000

def z699 : W := mkw 0x00803cc000000000 0x200200f300000000 0x80003fe000000000 0x020000ff80000000

def z700 : W := mkw 0xbfa9bdc077c5ad83 0x3afea6f701df16b6 0xff81ffe07fc1ffdf 0x3bfe07ff81ff07ff

def z701 : W := mkw 0x40847fff045070d0 0xe10211fffc1141c3 0x80003fff800031e0 0x120000fffe0000c7

def z702 : W := mkw 0x0000010004002000 0x0000000400100080 0xc8000f001c003014 0x0b20003c007000c0

def z703 : W := mkw 0x1729800000000000 0x105ca60000000000 0x0781c00000000000 0x001e070000000000

def z704 : W := mkw 0x4084477c045070d0 0x4102111df01141c3 0xcf800ffc1fc031d7 0x1b3e003ff07f00c7

def z705 : W := mkw 0xe8522906dc3a3a04 0x07a148a41b70e8e8 0x70603003fc3e3e3c 0xe1c180c00ff0f8f8

def z706 : W := mkw 0xffffffffdcfafad4 0xf7ffffffff73ebeb 0xffffffffffffffff 0xffffffffffffffff

def z707 : W := mkw 0xbea13dc177402d82 0xbafa84f705dd00b6 0xff803fe07fc03fdf 0x3bfe00ff81ff00ff

def z708 : W := mkw 0xa9d8ec6ad0cacad4 0x46a763b1ab432b2b 0x37e1f0e3e3cfcfeb 0x70df87c38f8f3f3f

def z709 : W := mkw 0x2b5ad0add9bad749 0x1cad6b42b766eb5d 0x8b9e30ff9dc03fe5 0x322e78c3fe7700ff

def z710 : W := mkw 0x3f7dfabb00000000 0xf0fdf7eaec000000 0xb87fff1f80000020 0x0ee1fffc7e000000

def z711 : W := mkw 0x56d616d6ab7a1786 0x2d5b585b5aade85e 0x07fe00ff83fe01e3 0xd41ff803fe0ff807

def z712 : W := mkw 0xbea13dc077452d82 0x2afa84f701dd14b6 0xff81ffe07fc1ffdf 0x3bfe07ff81ff07ff

def z713 : W := mkw 0xaa802d4055402882 0x2aaa00b5015500a2 0xff803fe07fc03fdf 0x3bfe00ff81ff00ff

def z714 : W := mkw 0x3fdcfefa00000000 0x60ff73fbe8000000 0xbfffffff80000020 0x0efffffffe000000

def z715 : W := mkw 0x01dcc67a00000000 0x40077319e8000000 0x8fffcfff80000020 0x0e3fff3ffe000000

def z716 : W := mkw 0x400201048cf2f7d8 0x010008041233cbdf 0x400000001ff1ffd7 0xb1000000007fc7ff

def z717 : W := mkw 0x010a800008ad8001 0x04042a000022b600 0x4f9fc0001fffc017 0xcd3e7f00007fff00

def z718 : W := mkw 0xbc803dc076402d80 0x02f200f701d900b6 0xff803fe07fc03fdf 0x3bfe00ff81ff00ff

def z719 : W := mkw 0x00867efb7bad8001 0xec0219fbedeeb600 0xc0003fffffffc03f 0xc30000ffffffff00

def z720 : W := mkw 0x28543a9300000000 0xa0a150ea4c000000 0xb87e3f1f80000020 0x0ee1f8fc7e000000

def z721 : W := mkw 0xc0020104dc7a7ad4 0x070008041371e9eb 0x400000007c3e3fdc 0xf100000001f0f8ff

def z722 : W := mkw 0x018cc77804c0e0d0 0x4006331de0130383 0xcf9fcffc1fc1f1d7 0x1f3e7f3ff07f07c7

def z723 : W := mkw 0x8080054054402880 0x02020015015100a2 0xcf800fe07fc03fdf 0x3b3e003f81ff00ff

def z724 : W := mkw 0xc0020104dc7a3a84 0x070008041371e8ea 0x400000007ffe3fdf 0xf100000001fff8ff

def z725 : W := mkw 0xbe803dc077402d82 0x2afa00f701dd00b6 0xbb803fe07dc03fcd 0x32ee00ff81f700ff

def z726 : W := mkw 0x80847fff84527fca 0xe20211fffe1149ff 0x80003fff80003fe0 0x320000fffe0000ff

def z727 : W := mkw 0x017b800008ad8001 0x1405ee000022b600 0x0bffc0001dffc005 0xc42fff000077ff00

def z728 : W := mkw 0xc0020104dc3f7a4c 0x070008041370fde9 0x400000007c3ffe1c 0xe100000001f0fff8

def z729 : W := mkw 0x3ffdfefb22050000 0xf0fff7fbec881400 0xbfffffff8201c022 0x0efffffffe080700

def z730 : W := mkw 0x17a9d4e923c5c5da 0x685ea753a48f1717 0x0781c0e003c1c1c3 0x101e0703800f0707

def z731 : W := mkw 0x17a9d4e923c58583 0xf85ea753a48f1616 0x0781c0e003c1c1c3 0x101e0703800f0707

def z732 : W := mkw 0x3e542a1273000000 0x08f950a849cc0000 0xfffe3f1fffc0003f 0x0ffff8fc7fff0000

def z733 : W := mkw 0xe8562b16dc7a7ad4 0x07a158ac5b71e9eb 0xf87e3f1ffc3e3ffc 0xffe1f8fc7ff0f8ff

def z734 : W := mkw 0x01fdfefb00000000 0xf007f7fbec000000 0x8fffffff80000020 0x0e3ffffffe000000

def z735 : W := mkw 0xe8562b16dc7a3a84 0x07a158ac5b71e8ea 0xf87e3f1ffffe3fff 0xffe1f8fc7ffff8ff

def z736 : W := mkw 0x3f7dfabb00000000 0x10fdf7eaec000000 0xbfffffff80000020 0x0efffffffe000000

def z737 : W := mkw 0x418e87540cf0b080 0x01063a1d5033c2c2 0xcf9fcffc1ff1f1d7 0x9f3e7f3ff07fc7c7

def z738 : W := mkw 0x3ffdfefb00000000 0xf0fff7fbec000000 0xffffffff8231c032 0x8ffffffffe08c700

def z739 : W := mkw 0xbe713883f30f0f0d 0x1ef9c4e20fcc3c3c 0x30603003e00e0e28 0x60c180c00f803838

def z740 : W := mkw 0xebdeaf525de8a895 0x5faf7abd4977a2a2 0x0b9e0f001dc00005 0x002e783c00770000

def z741 : W := mkw 0x3ffdbed200000000 0x30fff6fb48000000 0xbfffffff80000020 0x0efffffffe000000

def z742 : W := mkw 0x3ffdd6f900000000 0x50fff75be4000000 0xbfffffff80000020 0x0efffffffe000000

def z743 : W := mkw 0x142552b900000000 0x0050954ae4000000 0xbc7fffff80000020 0x0ef1fffffe000000

def z744 : W := mkw 0x4084477e845272d4 0x4102111dfa1149cb 0x80000fff800031e0 0x1200003ffe0000c7

def z745 : W := mkw 0xbe803dc077452d82 0x2afa00f701dd14b6 0xff803fe07fffffdf 0xfbfe00ff81ffffff

def z746 : W := mkw 0xea562b16dc3a3a04 0xb7a958ac5b70e8e8 0xf87e3f1ffc3e3e3c 0xefe1f8fc7ff0f8f8

def z747 : W := mkw 0x3ffdfefb50000000 0xf0fff7fbed400000 0xfffffffffc00003c 0x0ffffffffff00000

def z748 : W := mkw 0x017dea3b00000000 0xd005f7a8ec000000 0x807fff1f80000020 0x0601fffc7e000000

def z749 : W := mkw 0xfc777bbb7e2d6d4c 0x07f1ddeeedf8b5b5 0x0c1fcfe01e01c1c6 0x10307f3f80780707

def z750 : W := mkw 0x417fc23e88bfd255 0x5505ff08fa22ff49 0x007fc01f803fc020 0xc401ff007e00ff00

def z751 : W := mkw 0x4084477d845272d8 0x4102111df61149cb 0x80000fff800031e0 0x1200003ffe0000c7

def z752 : W := mkw 0xc0020104ddbaba05 0x0f0008041376eae8 0x400000007dfe3e1d 0xe100000001f7f8f8

def z753 : W := mkw 0xbed03dc077482d82 0x2efb40f701dd20b6 0xffe03fe07fce3fdf 0x7bff80ff81ff38ff

def z754 : W := mkw 0x96803dc027402d82 0x2a5a00f7009d00b6 0xcf803fe01fc03fd7 0x3b3e00ff807f00ff

def z755 : W := mkw 0x3ed43ed223400582 0x28fb50fb488d0016 0xbffe3fff83c001e3 0x1efff8fffe0f0007

def z756 : W := mkw 0x3ffdfefb23c0c5d2 0xf8fff7fbec8f0317 0xbfffffff83c1c1e3 0x1efffffffe0f0707

def z757 : W := mkw 0xbe803dc054402880 0x22fa00f7015100a2 0xff803fe07fc03fdf 0x3bfe00ff81ff00ff

def z758 : W := mkw 0xff0efabc7bb0dd52 0x6bfc3beaf1eec375 0x301ff01c6031ce08 0xa4c07fc07180c738

def z759 : W := mkw 0x3f5a80007ba88000 0x0cfd6a0001eea200 0x7fffc0007fffc01f 0xcdffff0001ffff00

def z760 : W := mkw 0xaaa16d6dd5577aca 0x2aaa85b5b7555deb 0x0be1cf1f9dffc025 0xc42f873c7e77ff00

def z761 : W := mkw 0x0080054004402080 0x0002001500110082 0xff803fe07fc03fdf 0x3bfe00ff81ff00ff

def z762 : W := mkw 0xc00201048c323a04 0x030008041230c8e8 0x400000001c303e14 0xa10000000070c0f8

def z763 : W := mkw 0xe8520104dc3a3a04 0x07a148041370e8e8 0x706000007c3e3e1c 0xe1c1800001f0f8f8

def z764 : W := mkw 0x3ffdfefb004040d0 0xf0fff7fbec010103 0xbfffffff800001e0 0x1efffffffe000007

def z765 : W := mkw 0x3ffdfefb00400080 0xf0fff7fbec010002 0xbfffffff83c001e3 0x1efffffffe0f0007

def z766 : W := mkw 0x40020104fffff7d9 0x0d00080413ffffdf 0x400000007fffffdf 0xf100000001ffffff

def z767 : W := mkw 0x4086477c0c7070c0 0x0102191df031c1c3 0xcf9fcffc1ff1f1d7 0x9f3e7f3ff07fc7c7

def z768 : W := mkw 0x3ffdfefb23000502 0xf8fff7fbec8c0014 0xbfffffff80000020 0x0efffffffe000000

def z769 : W := mkw 0x01dcfefb00000000 0xf00773fbec000000 0x801e3fff80000020 0x020078fffe000000

def z770 : W := mkw 0x3ffdfefb00004548 0xf0fff7fbec000115 0xbfffffff800001e0 0x1efffffffe000007

def z771 : W := mkw 0x3e713883f30f0709 0xbcf9c4e20fcc3c1c 0x30603003e00e0e28 0x60c180c00f803838

def z772 : W := mkw 0x3f7b800008ad8001 0x14fdee000022b600 0x7fffc0001fffc017 0xcdffff00007fff00

def z773 : W := mkw 0x3ffdfefb00000000 0xf0fff7fbec000000 0x3bffff1f80000020 0x04effffc7e000000

def z774 : W := mkw 0x3c757abb22054548 0x00f1d5eaec881515 0xbc7fffff8201c1e2 0x1ef1fffffe080707

def z775 : W := mkw 0x7ef5477c775d70d1 0x5dfbd51df1dd75c3 0xb0600ffc600e31c8 0x52c1803ff18038c7

def z776 : W := mkw 0xa8542b12d40a2a04 0x06a150ac4b5028a8 0xf87e3f1ffc0e3e3c 0x6fe1f8fc7ff038f8

def z777 : W := mkw 0x177b80007bad8001 0x1c5dee0001eeb600 0x47ffc0007fffc01f 0xc51fff0001ffff00

def z778 : W := mkw 0xc18ac56cdcfafad4 0x47062b15b373ebeb 0x4781c0e07fffffdf 0xf11e070381ffffff

def z779 : W := mkw 0x2bdcae56a2175748 0xf0af72b95a885d5d 0x4b9e0f00623fffda 0xf12e783c0188ffff

def z780 : W := mkw 0x3ffdfefb730d0001 0xfcfff7fbedcc3400 0xffffffffe23fc03a 0xcfffffffff88ff00

def z781 : W := mkw 0xbe713883730d0d03 0xbef9c4e20dcc3434 0x30603003e00e0e28 0x60c180c00f803838

def z782 : W := mkw 0x3f7b80007bad8001 0x1cfdee0001eeb600 0x4f9fc0007fffc01f 0xc13e7f0001ffff00

def z783 : W := mkw 0x008015c004402580 0x0002005700110096 0xcf803fe01fc03fd7 0x3b3e00ff807f00ff

def z784 : W := mkw 0x410ec23d88b2d258 0x41043b08f622cb49 0x001fc01f8031c020 0x84007f007e00c700

def z785 : W := mkw 0xbffdfefb730d0d03 0xfefff7fbedcc3434 0xbfffffffe00e0e28 0x6effffffff803838

def z786 : W := mkw 0x015a800008a88000 0x04056a000022a200 0x4fffc0001fffc017 0xcd3fff00007fff00

def z787 : W := mkw 0x0004021000000000 0x0000100840000000 0xb87e3f1f80000020 0x0ee1f8fc7e000000

def z788 : W := mkw 0x3ffdfefb00000000 0xf0fff7fbec000000 0xffffffffe0003e38 0x2fffffffff8000f8

def z789 : W := mkw 0x40020104ae377748 0x0100080412b8dddd 0x400000007e3fffde 0xf100000001f8ffff

def z790 : W := mkw 0x3f7b90817bad8001 0x1cfdee4205eeb600 0x7ffff003ffffc03f 0xcdffffc00fffff00

def z791 : W := mkw 0x3ffdfefb730d0001 0xfcfff7fbedcc3400 0xffffffffffce003f 0x4fffffffffff3800

def z792 : W := mkw 0x3fdcbed200000000 0xf0ff72fb48000000 0xbffe3fff80000020 0x0efff8fffe000000

def z793 : W := mkw 0x172b80007bad8001 0x1c5cae0001eeb600 0x4f9fc0007fffc01f 0xcd3e7f0001ffff00

def z794 : W := mkw 0x142150ada2175748 0x00508542b6885d5d 0xb061f0ffe03fffe8 0xf6c187c3ff80ffff

def z795 : W := mkw 0x3f7b90817bad8001 0xbcfdee4205eeb600 0x7fffc0007fffc01f 0xcdffff0001ffff00

def z796 : W := mkw 0x3ffdfefb73000500 0xf8fff7fbedcc0014 0xffffffffffc03fff 0x3fffffffffff00ff

def z797 : W := mkw 0x29dcee7a00c0c0d0 0x40a773b9e8030303 0xbfffffff83c1c1e3 0x1efffffffe0f0707

def z798 : W := mkw 0xaa803dc055402d82 0x2aaa00f7015500b6 0xcf803fe01fc03fd7 0x3b3e00ff807f00ff

def z799 : W := mkw 0xbea13dc077452d82 0x2afa84f701dd14b6 0xffe03fe07fce3fdf 0x7bff80ff81ff38ff

def z800 : W := mkw 0x3ffdfefb73000000 0xf8fff7fbedcc0000 0xbfffffffe0000028 0x0effffffff800000

def z801 : W := mkw 0x3ffdfefb00858001 0xf0fff7fbec021600 0xbfffffff8001c020 0x0efffffffe000700

def z802 : W := mkw 0xbf7b80007bad8d03 0x1efdee0001eeb634 0x7fffc0007fffce1f 0xedffff0001ffff38

def z803 : W := mkw 0x3ef57efb00000000 0x20fbd5fbec000000 0xbfffffff80000020 0x0efffffffe000000

def z804 : W := mkw 0x17a9d4e923c5c5d9 0x585ea753a48f1717 0x0781c0e003c1c1c3 0x101e0703800f0707

def z805 : W := mkw 0x28546a3a00000000 0x00a151a8e8000000 0xbc7fffff80000020 0x0ef1fffffe000000

def z806 : W := mkw 0x3f7b90807bad8501 0x1cfdee4201eeb614 0x7ffff0007fffce1f 0xedffffc001ffff38

def z807 : W := mkw 0x81fbbdc00cedad83 0x3607eef70033b6b6 0x807fffe0003fffc0 0xf601ffff8000ffff

def z808 : W := mkw 0x0004021480121200 0x0000100852004848 0xf87e3f1fe03e3e38 0xefe1f8fc7f80f8f8

def z809 : W := mkw 0xd7abd5eddc3a3a04 0xf75eaf57b770e8e8 0x4781c0e07c3e3e1c 0xe11e070381f0f8f8

def z810 : W := mkw 0xd4021184fe3a3f04 0x0750084613f8e8fc 0xf40030e07e3e3fde 0xfbd000c381f8f8ff

def z811 : W := mkw 0x8080054004402d82 0x02020015001100b6 0xcf800fe01fc03fd7 0x3b3e003f807f00ff

def z812 : W := mkw 0x410ec23e88b2d254 0x41043b08fa22cb49 0x001fc01f8031c020 0x84007f007e00c700

def z813 : W := mkw 0x3ffdfefb00050000 0xf0fff7fbec001400 0xbfffffff803fc020 0xcefffffffe00ff00

def z814 : W := mkw 0x28d42e5200000000 0xe0a350b948000000 0xb87e3f1f80000020 0x0ee1f8fc7e000000

def z815 : W := mkw 0xbffdfefb50080804 0xf6fff7fbed402020 0xbfffffff80000020 0x0efffffffe000000

def z816 : W := mkw 0xbea13dc177452d8a 0x2afa84f705dd14b6 0xff803fe07fc03fdf 0x3bfe00ff81ff00ff

def z817 : W := mkw 0x400201048cf2f2d0 0x010008041233cbcb 0x400000007fffffdf 0xf100000001ffffff

def z818 : W := mkw 0x017b80007bad8001 0x1c05ee0001eeb600 0x4fffc0007fffc01f 0xcd3fff0001ffff00

def z819 : W := mkw 0x418ec77c0cf0f0d0 0x41063b1df033c3c3 0x4f9fcfe01ff1f1d7 0x913e7f3f807fc7c7

def z820 : W := mkw 0xd4230104fe3f3a04 0x07508c0413f8fce8 0x7461c0007e3ffe1e 0xedd1870001f8fff8

def z821 : W := mkw 0xbed03dc077482d83 0x3efb40f701dd20b6 0xff803fe07fc03fdf 0x3bfe00ff81ff00ff

def z822 : W := mkw 0x018cc67800000000 0x40063319e0000000 0xbfffffff80000020 0x0efffffffe000000

def z823 : W := mkw 0x0000402ca2175748 0x00000100b2885d5d 0xf461f0ffe23ffffa 0xffd187c3ff88ffff

def z824 : W := mkw 0x418e87500ce0a090 0x41063a1d40338282 0xcf9fcfe01ff1f1d7 0x9f3e7f3f807fc7c7

def z825 : W := mkw 0xbffdfefb73000d02 0xfafff7fbedcc0034 0xffffffffffc00e3f 0x2fffffffffff0038

def z826 : W := mkw 0x2bfdee7b00000000 0xf0aff7b9ec000000 0xbbffff1f80000020 0x0eeffffc7e000000

def z827 : W := mkw 0x172b80002ba58001 0x185cae0000ae9600 0x7fffc0007fffc01f 0xcdffff0001ffff00

def z828 : W := mkw 0x2bdcae5200000000 0xf0af72b948000000 0x8b9e3f1f80000020 0x022e78fc7e000000

def z829 : W := mkw 0x817dc33b77402d82 0xda05f70ceddd00b6 0x407fc01fffc03fff 0x3501ff007fff00ff

def z830 : W := mkw 0x295caa1200000000 0x00a572a848000000 0xbfffff1f80000020 0x0efffffc7e000000

def z831 : W := mkw 0x010a800058a88000 0x04042a000162a200 0x4f9fc0007fffc01f 0xcd3e7f0001ffff00

def z832 : W := mkw 0xaa803dc077402d82 0x2aaa00f701dd00b6 0xcb803fe07fc03fdf 0x332e00ff81ff00ff

def z833 : W := mkw 0x55af97d1aee7a798 0x4156be5f46bb9e9e 0x3bfe3f03fdce0e2d 0x60eff8fc0ff73838

def z834 : W := mkw 0x418ec77c0cf0f0d0 0x41063b1df033c3c3 0xff9ffffc7ff1ffdf 0xbffe7ffff1ffc7ff

def z835 : W := mkw 0x01fdc67b00000000 0xd007f719ec000000 0x807fcfff80000020 0x0601ff3ffe000000

def z836 : W := mkw 0xa8802d4077402d82 0x0aa200b501dd00b6 0xff803fe07fc03fdf 0x3bfe00ff81ff00ff

def z837 : W := mkw 0x2b5a800059a88001 0x1cad6a000166a200 0x7fffc0007fffc01f 0xcdffff0001ffff00

def z838 : W := mkw 0x3ffdee7a00000000 0x50fff7b9e8000000 0xbfffffff80000020 0x0efffffffe000000

def z839 : W := mkw 0x28d43ed200000000 0x20a350fb48000000 0xb87e3fff80000020 0x0ee1f8fffe000000

def z840 : W := mkw 0xe8562a16d83a1a04 0x07a158a85b60e868 0xb87e3f1fe03e0e28 0xeee1f8fc7f80f838

def z841 : W := mkw 0x295cea3a00000000 0x40a573a8e8000000 0xb87fff1f80000020 0x0ee1fffc7e000000

def z842 : W := mkw 0xabdeaf525de8a883 0xfeaf7abd4977a2a2 0x0b9e0f001dc00005 0x002e783c00770000

def z843 : W := mkw 0x3f7ba8007bad8001 0x1cfdeea001eeb600 0xffffff007fffc01f 0xcffffffc01ffff00

def z844 : W := mkw 0x417fc23f88bfd25c 0x4505ff08fe22ff49 0x007fc01f803fc020 0xc401ff007e00ff00

def z845 : W := mkw 0xd72b8104ffbfba05 0x1f5cae0413fefee8 0x4781c0007ffffe1f 0xe11e070001fffff8

def z846 : W := mkw 0x3ffdbed300000000 0xf0fff6fb4c000000 0xbbfe3f1f80000020 0x0eeff8fc7e000000

def z847 : W := mkw 0xbe802d4077402880 0x0afa00b501dd00a2 0xff803fe07fc03fdf 0x3bfe00ff81ff00ff

def z848 : W := mkw 0x3ffdfefb00000000 0xf0fff7fbec000000 0x8f9fffff80000020 0x023e7ffffe000000

def z849 : W := mkw 0xbe00398077002d00 0x0af800e601dc00b4 0xff803fe07fc03fdf 0x3bfe00ff81ff00ff

def z850 : W := mkw 0xc0020104ff7f7fce 0x0f00080413fdfdff 0x400000007fffffdf 0xf100000001ffffff

def z851 : W := mkw 0x17fdd6fb00000000 0xf05ff75bec000000 0x8fffcfff80000020 0x0e3fff3ffe000000

def z852 : W := mkw 0x162150ada3175749 0x18588542b68c5d5d 0xf461f0ffe23ffffa 0xffd187c3ff88ffff

def z853 : W := mkw 0x96803dc077402d82 0x2a5a00f701dd00b6 0xc7803fe07fc03fdf 0x331e00ff81ff00ff

def z854 : W := mkw 0x3ffdfefb00400582 0xf0fff7fbec010016 0xbfffffff800001e0 0x1efffffffe000007

def z855 : W := mkw 0x157b80002aad8001 0x1455ee0000aab600 0x7fffc0007fffc01f 0xcdffff0001ffff00

def z856 : W := mkw 0x3f7b90817bad8509 0x1cfdee4205eeb614 0x7fffc0007fffc01f 0xcdffff0001ffff00

def z857 : W := mkw 0x3f7b90807bad8501 0x1cfdee4201eeb614 0x7fffc0e07fffc1df 0xddffff0381ffff07

def z858 : W := mkw 0x142150a922050500 0x00508542a4881414 0xf461f0ffe23ffffa 0xffd187c3ff88ffff

def z859 : W := mkw 0x3f7dba9300000000 0xb0fdf6ea4c000000 0xbfffff1f80000020 0x0efffffc7e000000

def z860 : W := mkw 0x3ffdfefb00054048 0xf0fff7fbec001501 0xbfffffff8001c020 0x0efffffffe000700

def z861 : W := mkw 0x3ef57efb00000000 0xf0fbd5fbec000000 0xb87e3fff80000020 0x0ee1f8fffe000000

def z862 : W := mkw 0x417fc23d88bfd259 0x5505ff08f622ff49 0x007fc01f803fc020 0xc401ff007e00ff00

def z863 : W := mkw 0x2b5a80007bad8001 0x1cad6a0001eeb600 0x4f9fc0007fffc01f 0xcd3e7f0001ffff00

def z864 : W := mkw 0x3c543a9200000000 0x00f150ea48000000 0xbc7e3fff80000020 0x0ef1f8fffe000000

def z865 : W := mkw 0x410ec23c88b2d250 0x41043b08f222cb49 0x007fc01f803fc020 0xc401ff007e00ff00

def z866 : W := mkw 0x28542a1250080000 0x04a150a849402000 0xb87e3f1fe00e0028 0x4ee1f8fc7f803800

def z867 : W := mkw 0xbea13dc077452d83 0x3afa84f701dd14b6 0xff803fe07fc03fdf 0x3bfe00ff81ff00ff

def z868 : W := mkw 0x28546a3b00000000 0xc0a151a8ec000000 0xb87e3f1f80000020 0x0ee1f8fc7e000000

def z869 : W := mkw 0x4084477c845277d8 0x4102111df21149df 0x80000ffc00003fc0 0x3200003ff00000ff

def z870 : W := mkw 0xbe80054077402d82 0x0afa001501dd00b6 0xff800fe07fc03fdf 0x3bfe003f81ff00ff

def z871 : W := mkw 0x0080054026402580 0x0002001500990096 0xcf800fe07fc03fdf 0x3b3e003f81ff00ff

def z872 : W := mkw 0x418ec77c0cf0f0d0 0x41063b1df033c3c3 0x0f9fcffc1ff1c1c7 0x943e7f3ff07fc707

def z873 : W := mkw 0xc0020104fe3a3f04 0x0700080413f8e8fc 0x400000007e3e3fde 0xf100000001f8f8ff

def z874 : W := mkw 0x418ec77c0cf0f0d0 0x41063b1df033c3c3 0x8f9fcffc1fc1f1c7 0x123e7f3ff07f07c7

def z875 : W := mkw 0xbffdfefb00000d02 0xf2fff7fbec000034 0xbfffffff80000e20 0x2efffffffe000038

def z876 : W := mkw 0x3f7b800058a88000 0x14fdee000162a200 0x7fffc0007fffc01f 0xcdffff0001ffff00

def z877 : W := mkw 0xfe020104ff3a3a04 0x0ff8080413fce8e8 0x7f8000007ffe3e1f 0xe9fe000001fff8f8

def z878 : W := mkw 0xea562b16dd3a3a05 0x1fa958ac5b74e8e8 0xf87e3f1ffc3e3e3c 0xefe1f8fc7ff0f8f8

def z879 : W := mkw 0x418a85440cf0f0d0 0x01062a151033c3c3 0xcf9fcfe01ff1f1d7 0x9f3e7f3f807fc7c7

def z880 : W := mkw 0x417fc23f88b7d258 0xd105ff08fe22df49 0x007fc01f803fc020 0xc401ff007e00ff00

def z881 : W := mkw 0x3ffdfefb01400082 0xf8fff7fbec050002 0xbfffffff81c00021 0x0efffffffe070000

def z882 : W := mkw 0x3ffdfefb01808001 0xf8fff7fbec060200 0xbfffffff81c00021 0x0efffffffe070000

def z883 : W := mkw 0x3c543a9222000500 0x00f150ea48880014 0xfc7e3fffe2003ffa 0x3ff1f8ffff8800ff

def z884 : W := mkw 0x295caa1200000000 0xd0a572a848000000 0xb87e3f1f80000020 0x0ee1f8fc7e000000

def z885 : W := mkw 0x28547abb00000000 0x00a151eaec000000 0xb87e3fff80000020 0x0ee1f8fffe000000

def z886 : W := mkw 0xe8020104dc3a3a04 0x07a008041370e8e8 0x780000007c3e3e1c 0xe9e0000001f0f8f8

def z887 : W := mkw 0xc0020104dc7a3f86 0x070008041371e8fe 0x400000007c3e3fdc 0xf100000001f0f8ff

def z888 : W := mkw 0xc084477c84527ad4 0x4302111df21149eb 0x80000ffc00003fc0 0x3200003ff00000ff

def z889 : W := mkw 0xd42351adfe3f7f4c 0x07508d46b7f8fdfd 0x4401c0e07e3fffde 0xf110070381f8ffff

def z890 : W := mkw 0xaa802d4077402d82 0x2aaa00b501dd00b6 0xcf800fe07fc03fdf 0x3b3e003f81ff00ff

def z891 : W := mkw 0x142150ad80125240 0x00508542b6004949 0xf461f0ffe23ffffa 0xffd187c3ff88ffff

def z892 : W := mkw 0x17a9d4e92385c549 0xf85ea753a48e1715 0x0781c0e003c1c1c3 0x101e0703800f0707

def z893 : W := mkw 0x297dea3b00000000 0xd0a5f7a8ec000000 0x087fcf1f80000020 0x0421ff3c7e000000

def z894 : W := mkw 0xd68215c4ff7a3f86 0x2f5a085713fde8fe 0x478000e07ffe3fdf 0xf11e000381fff8ff

def z895 : W := mkw 0xbef13dc3774d2d83 0xbefbc4f70ddd34b6 0xffe03fe3ffce3fff 0x7bff80ff8fff38ff

def z896 : W := mkw 0x15a9d4e922054548 0x4056a753a4881515 0x0781c0e00201c1c2 0x101e070380080707

def z897 : W := mkw 0x010a80002aa58000 0x00042a0000aa9600 0x4f9fc0007fffc01f 0xcd3e7f0001ffff00

def z898 : W := mkw 0xc0847ffe84527fd6 0x630211fffa1149ff 0x80003fff80003fe0 0x320000fffe0000ff

def z899 : W := mkw 0x17a9d4e9234545ca 0xf85ea753a48d1517 0x0781c0e003c1c1c3 0x101e0703800f0707

def z900 : W := mkw 0xc0020104fe3f3f0c 0x0700080413f8fcfc 0x400000007c3e3e1c 0xe100000001f0f8f8

def z901 : W := mkw 0xbe803dc077402d82 0x2afa00f701dd00b6 0xff81ffe07ff1ffdf 0xbffe07ff81ffc7ff

def z902 : W := mkw 0xc0020104dd7a3a86 0x0f0008041375e8ea 0x400000007dfe3e1d 0xe100000001f7f8f8

def z903 : W := mkw 0xfe730104ff3f3a05 0x1ff9cc0413fcfce8 0x706000007c3e3e1c 0xe1c1800001f0f8f8

def z904 : W := mkw 0x295a80007bad8001 0x0ca56a0001eeb600 0x7fffc0007fffc01f 0xcdffff0001ffff00

def z905 : W := mkw 0xbffdfefb73400d82 0xfafff7fbedcd0036 0xbfffffffe3c00feb 0x3effffffff8f003f

def z906 : W := mkw 0x018cfefb00000000 0xe00633fbec000000 0x8b9e3fff80000020 0x022e78fffe000000

def z907 : W := mkw 0xc0020104fffffad5 0x0f00080413ffffeb 0x400000007fffffdf 0xf100000001ffffff

def z908 : W := mkw 0xd72dab16a797ba05 0x1b5cb6ac5a9e5ee8 0x8781ff1f83c1fe23 0x221e07fc7e0f07f8

def z909 : W := mkw 0x3ffdfefb22000000 0xf0fff7fbec880000 0xffffffffe200003a 0x0fffffffff880000

def z910 : W := mkw 0x2bfdfefb00000000 0xf0aff7fbec000000 0x8bffffff80000020 0x062ffffffe000000

def z911 : W := mkw 0x3f2b80007ba58000 0x08fcae0001ee9600 0x7fffc0007fffc01f 0xcdffff0001ffff00

def z912 : W := mkw 0x400201048c323200 0x010008041230c8c8 0x400000007c3e3e1c 0xe100000001f0f8f8

def z913 : W := mkw 0x3f7daa1223858001 0x18fdf6a8488e1600 0xbfffff1f83c1c023 0x0efffffc7e0f0700

def z914 : W := mkw 0x68562b168c323200 0x01a158ac5a30c8c8 0xf87e3f1ffc3e3e3c 0xefe1f8fc7ff0f8f8

def z915 : W := mkw 0x3f79800073050000 0x18fde60001cc1400 0x7fffc0007fffc01f 0xcdffff0001ffff00

def z916 : W := mkw 0x3ffdc67b00000000 0xd0fff719ec000000 0xbfffcfff80000020 0x0effff3ffe000000

def z917 : W := mkw 0x177b80002bad8001 0x1c5dee0000aeb600 0x4fffc0001fffc017 0xcd3fff00007fff00

def z918 : W := mkw 0x3f7b80037bad8001 0x9cfdee000deeb600 0x7fffc003ffffc03f 0xcdffff000fffff00

def z919 : W := mkw 0x018cc77c045070c0 0x4006331df01141c3 0xcf9fcffc1ff1f1d7 0x9f3e7f3ff07fc7c7

def z920 : W := mkw 0x3ffdfefb00000000 0xf0fff7fbec000000 0xb07fffff80000020 0x06c1fffffe000000

def z921 : W := mkw 0xbf7ba8007bad8801 0x1efdeea001eeb620 0x7ffff0007fffce1f 0xedffffc001ffff38

def z922 : W := mkw 0xc0562b168c3a3a04 0x070158ac5a30e8e8 0xf07e3f1fe03e3e38 0xefc1f8fc7f80f8f8

def z923 : W := mkw 0x3ffdfefb00c08090 0xf0fff7fbec030202 0xbfffffff81c00021 0x0efffffffe070000

def z924 : W := mkw 0xbe803dc077402d82 0x2afa00f701dd00b6 0xffe03fffffc03fff 0x3fff80ffffff00ff

def z925 : W := mkw 0xbffdfefb50000800 0xf2fff7fbed400020 0xbfffffffe0000e28 0x2effffffff800038

def z926 : W := mkw 0x012b800008a58000 0x0004ae0000229600 0x4fffc0001fffc017 0xcd3fff00007fff00

def z927 : W := mkw 0xe8562b16dc3a3a04 0x07a158ac5b70e8e8 0xb07e3f1fe03e3e28 0xe6c1f8fc7f80f8f8

def z928 : W := mkw 0x17fdfefb00000000 0xf05ff7fbec000000 0x87ffffff80000020 0x061ffffffe000000

def z929 : W := mkw 0x80802d4004402880 0x020200b5001100a2 0xcf803fe01fc03fd7 0x3b3e00ff807f00ff

def z930 : W := mkw 0x168015c027402582 0x285a0057009d0096 0xff803fe07fc03fdf 0x3bfe00ff81ff00ff

def z931 : W := mkw 0x28d47efb00000000 0xe0a351fbec000000 0x881e3fff80000020 0x022078fffe000000

def z932 : W := mkw 0x2bdcae5200000000 0xf0af72b948000000 0x0bfe0f1f80000020 0x042ff83c7e000000

def z933 : W := mkw 0xc0062b168c323a04 0x030018ac5a30c8e8 0xf87e3f1ffc3e3e3c 0xefe1f8fc7ff0f8f8

def z934 : W := mkw 0xbe803dc0774d2d83 0x2efa00f701dd34b6 0xff803fe07fce3fdf 0x7bfe00ff81ff38ff

def z935 : W := mkw 0x3d7b80007aad8000 0x04f5ee0001eab600 0x7fffc0007fffc01f 0xcdffff0001ffff00

def z936 : W := mkw 0xc0020104feffffdc 0x0700080413fbffff 0x400000007fffffdf 0xf100000001ffffff

def z937 : W := mkw 0x2b7b800059ad8001 0x1cadee000166b600 0x4fffc0001fffc017 0xcd3fff00007fff00

def z938 : W := mkw 0x3f7dea3b00000000 0xd0fdf7a8ec000000 0xbfffff1f80000020 0x0efffffc7e000000

def z939 : W := mkw 0x3f7b80007bad8001 0x1cfdee0001eeb600 0xfffff01fffffc03f 0xcfffffc07fffff00

def z940 : W := mkw 0xc0020104dcbfba05 0x070008041372fee8 0x400000007c3ffe1c 0xe100000001f0fff8

def z941 : W := mkw 0x3ffdfefb73858001 0xf8fff7fbedce1600 0xffffffffffc1c03f 0x0fffffffffff0700

def z942 : W := mkw 0x3e803cc073000500 0x28fa00f301cc0014 0xff803fe07fc03fdf 0x3bfe00ff81ff00ff

def z943 : W := mkw 0x3ffdee7b00000000 0xf0fff7b9ec000000 0x3fffcf1f80000020 0x0cffff3c7e000000

def z944 : W := mkw 0xbf7bb8807bad8d03 0x3efdeee201eeb634 0xfffff0e07fffffdf 0xffffffc381ffffff

def z945 : W := mkw 0x162150ada3175748 0x08588542b68c5d5d 0xf7e1f0ffe3fffffb 0xffdf87c3ff8fffff

def z946 : W := mkw 0x3ffdfefb73050000 0xf8fff7fbedcc1400 0xffffffffffffc03f 0xcfffffffffffff00

def z947 : W := mkw 0xa8562a12d82a0a04 0x06a158a84b60a828 0xf87e3f1ffc3e0e3c 0xefe1f8fc7ff0f838

def z948 : W := mkw 0x418ec77c8cf2f2d0 0x41063b1df233cbcb 0xcf9fffff9ff1fff7 0xbf3e7ffffe7fc7ff

def z949 : W := mkw 0x3ffdfefb23c5c0d1 0xf8fff7fbec8f1703 0xbfffffff83c1c1e3 0x1efffffffe0f0707

def z950 : W := mkw 0xe8562b12dc2a2a04 0x07a158ac4b70a8a8 0xb87e3f1ffc0e0e2c 0x6ee1f8fc7ff03838

def z951 : W := mkw 0x418ec77c8cf2f2d0 0x41063b1df233cbcb 0xcf9fcffc7fffffdf 0xff3e7f3ff1ffffff

def z952 : W := mkw 0x3ffdfefb234545ca 0xf8fff7fbec8d1517 0xbfffffff83c1c1e3 0x1efffffffe0f0707

def z953 : W := mkw 0x142150ada2175748 0x00508542b6885d5d 0xffe1f0ffffffffff 0xffff87c3ffffffff

def z954 : W := mkw 0x3ffdfefb2385c549 0xf8fff7fbec8e1715 0xbfffffff83c1c1e3 0x1efffffffe0f0707

def z955 : W := mkw 0x2b7b80007bad8001 0x1cadee0001eeb600 0x4bffc0007fffc01f 0xc52fff0001ffff00

def z956 : W := mkw 0x28d46e7a00000000 0x40a351b9e8000000 0xb87e3fff80000020 0x0ee1f8fffe000000

def z957 : W := mkw 0x3e7300007b2d0000 0x0cf9cc0001ecb400 0x7fffc0007fffc01f 0xcdffff0001ffff00

def z958 : W := mkw 0xc0020104dcbaba04 0x070008041372eae8 0x400000007ffffe1f 0xe100000001fffff8

def z959 : W := mkw 0x3ffdfefb23050001 0xf8fff7fbec8c1400 0xbfffffff80000020 0x0efffffffe000000

def z960 : W := mkw 0x2bdcee7b00000000 0xf0af73b9ec000000 0x0b9e0f1f80000020 0x002e783c7e000000

def z961 : W := mkw 0xebdeaf525de8a896 0x6faf7abd4977a2a2 0x0b9e0f001dc00005 0x002e783c00770000

def z962 : W := mkw 0xc0020104dcbafa54 0x070008041372ebe9 0x400000007c3ffe1c 0xe100000001f0fff8

def z963 : W := mkw 0x3f7b80007bad8001 0x1cfdee0001eeb600 0xfffff0007ffffe1f 0xefffffc001fffff8

def z964 : W := mkw 0x418ec7780ce0e0d0 0x41063b1de0338383 0x8f9fcffc1fc1c1c7 0x1e3e7f3ff07f0707

def z965 : W := mkw 0x3e752a1200000000 0x10f9d4a848000000 0xb87e3f1f80000020 0x0ee1f8fc7e000000

def z966 : W := mkw 0xbed03dc277402d82 0x2afb40f709dd00b6 0xffe03fe3ffc03fff 0x3bff80ff8fff00ff

def z967 : W := mkw 0x28562a16d83a1200 0x04a158a85b60e848 0xf87e3f1ffc3e3e3c 0xefe1f8fc7ff0f8f8

def z968 : W := mkw 0xe8562b16dcbaba04 0x07a158ac5b72eae8 0xf87e3f1ffffffe3f 0xefe1f8fc7ffffff8

def z969 : W := mkw 0xe8562b16dcbafa54 0x07a158ac5b72ebe9 0xf87e3f1ffc3ffe3c 0xefe1f8fc7ff0fff8

def z970 : W := mkw 0xe8562b16dc3a3a04 0x07a158ac5b70e8e8 0xfffe3f1ffffe3e3f 0xeffff8fc7ffff8f8

def z971 : W := mkw 0x3ffdfefb00000000 0xf0fff7fbec000000 0x0fffcfff80000020 0x043fff3ffe000000

def z972 : W := mkw 0x3d7dfabb00000000 0xd0f5f7eaec000000 0xbc7fffff80000020 0x0ef1fffffe000000

def z973 : W := mkw 0xbe803dc077402d82 0x2afa00f701dd00b6 0xffe03fe07ffe3fdf 0xffff80ff81fff8ff

def z974 : W := mkw 0x15fdd6fb00000000 0xd057f75bec000000 0xbfffffff80000020 0x0efffffffe000000

def z975 : W := mkw 0x3ffdfefb22050000 0xf0fff7fbec881400 0xbfffffffe00e0028 0x4effffffff803800

def z976 : W := mkw 0x018cd6f900000000 0x4006335be4000000 0x8f9fffff80000020 0x0e3e7ffffe000000

def z977 : W := mkw 0x3f7b80007bad8001 0x1cfdee0001eeb600 0x0fffc0001fffc007 0xc43fff00007fff00

def z978 : W := mkw 0x3f7ba8027bad8001 0x1cfdeea009eeb600 0x7ffff003ffffc03f 0xcdffffc00fffff00

def z979 : W := mkw 0x29dcae5200000000 0x40a772b948000000 0xbbfe3f1f80000020 0x0eeff8fc7e000000

def z980 : W := mkw 0x28542a1250000000 0x00a150a849400000 0xf87e3f1ffc00003c 0x0fe1f8fc7ff00000

def z981 : W := mkw 0x417fc23f88bad254 0xd505ff08fe22eb49 0x007fc01f803fc020 0xc401ff007e00ff00

def z982 : W := mkw 0x162150ada2175748 0xb0588542b6885d5d 0xf461f0ffe23ffffa 0xffd187c3ff88ffff

def z983 : W := mkw 0x3ef53ed300000000 0xb0fbd4fb4c000000 0xbffe3fff80000020 0x0efff8fffe000000

def z984 : W := mkw 0x3ffdfefb00000000 0xf0fff7fbec000000 0xffffffffe03e0038 0xcfffffffff80f800

def z985 : W := mkw 0x3ffdfefb51080001 0xfcfff7fbed442000 0xbfffffff80000020 0x0efffffffe000000

def z986 : W := mkw 0x00042a1200000000 0x000010a848000000 0x881e3f1f80000020 0x0e2078fc7e000000

def z987 : W := mkw 0x3ffdfefb73400582 0xf8fff7fbedcd0016 0xffffffffffc001ff 0x1fffffffffff0007

def z988 : W := mkw 0x3e543a9200000000 0x20f950ea48000000 0xb87e3f1f80000020 0x0ee1f8fc7e000000

def z989 : W := mkw 0x3f8cfefb00000000 0xe0fe33fbec000000 0xbf9fffff80000020 0x0efe7ffffe000000

def z990 : W := mkw 0xaa803dc055402d82 0x2aaa00f7015500b6 0xfb803fe07dc03fdd 0x3bee00ff81f700ff

def z991 : W := mkw 0x0021402d80175248 0x00008500b6005d49 0xf461f0ffe23ffffa 0xffd187c3ff88ffff

def z992 : W := mkw 0xe8562b16ddbaba05 0x0fa158ac5b76eae8 0xf87e3f1ffdfe3e3d 0xefe1f8fc7ff7f8f8

def z993 : W := mkw 0x17a9d4e922c5c5d8 0xf05ea753a48b1717 0x0781c0e003c1c1c3 0x101e0703800f0707

def z994 : W := mkw 0xc0020104dcfaba94 0x070008041373eaea 0x400000007dfe3e1d 0xe100000001f7f8f8

def z995 : W := mkw 0xc0020104ff3f3a05 0x0f00080413fcfce8 0x400000007c3e3e1c 0xe100000001f0f8f8

def z996 : W := mkw 0x00542a1200000000 0x000150a848000000 0x807e3f1f80000020 0x0601f8fc7e000000

def z997 : W := mkw 0xebdeaf525ce8a894 0xf7af7abd4973a2a2 0x0b9e0f001dc00005 0x002e783c00770000

def z998 : W := mkw 0xe8522906dc3a3a04 0x07a148a41b70e8e8 0x400000007c3e3e1c 0xe100000001f0f8f8

def z999 : W := mkw 0x4084477c845272d0 0x4102111df21149cb 0x80003fff80003fe0 0x320000fffe0000ff

def z1000 : W := mkw 0x55abd5edaef7f7d8 0x4156af57b6bbdfdf 0x4781c0e07fffffdf 0xf11e070381ffffff

def z1001 : W := mkw 0x3ed47efb00000000 0xe0fb51fbec000000 0xbffe3fff80000020 0x0efff8fffe000000

def z1002 : W := mkw 0x0054021200000000 0x0001500848000000 0x887e0f1f80000020 0x0e21f83c7e000000

def z1003 : W := mkw 0x3ffdfefb00004040 0xf0fff7fbec000101 0xbfffffff8201c1e2 0x1efffffffe080707

def z1004 : W := mkw 0x3ffdfefb22c5c5d8 0xf0fff7fbec8b1717 0xbfffffff83c1c1e3 0x1efffffffe0f0707

def z1005 : W := mkw 0x3ffdfefb50080000 0xf4fff7fbed402000 0xbfffffffe00e0028 0x4effffffff803800

def z1006 : W := mkw 0x400201048cfaf2d4 0x050008041233ebcb 0x400000001ffff1d7 0xd1000000007fffc7

def z1007 : W := mkw 0x28542a1280020200 0x00a150a84a000808 0xb87e3f1fe00e0e28 0x6ee1f8fc7f803838

def z1008 : W := mkw 0x018ec67808e0c0d0 0x40063b19e0238303 0xcf9fcffc1ff1c1d7 0x9f3e7f3ff07fc707

def z1009 : W := mkw 0x3ffdfefb22054548 0xf0fff7fbec881515 0xffffffffe201fffa 0x3fffffffff8807ff

def z1010 : W := mkw 0x3f7b80007bad8001 0x1cfdee0001eeb600 0xffffc0e07ffff1df 0xdfffff0381ffffc7

def z1011 : W := mkw 0x018cc67b00000000 0xc0063319ec000000 0x8f9fcfff80000020 0x0e3e7f3ffe000000

def z1012 : W := mkw 0x3ffdfefb22050508 0xf0fff7fbec881414 0xbfffffff80000020 0x0efffffffe000000

def z1013 : W := mkw 0x400201048c3a3204 0x050008041230e8c8 0x400000001c3e3014 0xc10000000070f8c0

def z1014 : W := mkw 0x297b800058ad8001 0x14a5ee000162b600 0x7fffc0007fffc01f 0xcdffff0001ffff00

def z1015 : W := mkw 0x418ec7780ce0e0d0 0x41063b1de0338383 0x4f9fcfe01ff1c1d7 0x9d3e7f3f807fc707

def z1016 : W := mkw 0x010a800008a08000 0x00042a0000228200 0x7fffc0007fffc01f 0xcdffff0001ffff00

def z1017 : W := mkw 0xc0020104ff3a3a04 0x0f00080413fce8e8 0x400000007ffe3e1f 0xe100000001fff8f8

def z1018 : W := mkw 0x68562a16883a1204 0x05a158a85a20e848 0xf87e3f1fe03e3e38 0xefe1f8fc7f80f8f8

def z1019 : W := mkw 0x948015c077402d82 0x0a52005701dd00b6 0xff803fe07fc03fdf 0x3bfe00ff81ff00ff

def z1020 : W := mkw 0x3ffdfefb00000000 0xf0fff7fbec000000 0xffffffff820031f2 0x1ffffffffe0800c7

def z1021 : W := mkw 0x418ec77c8cfaf2d4 0x45063b1df233ebcb 0xcf9fcffc1ffff1d7 0xdf3e7f3ff07fffc7

def z1022 : W := mkw 0x3e752a12730d0001 0x1cf9d4a849cc3400 0xb87e3f1fe00e0028 0x4ee1f8fc7f803800

def z1023 : W := mkw 0x14211084a2171700 0x0050844212885c5c 0xf461f0ffe23ffffa 0xffd187c3ff88ffff

def z1024 : W := mkw 0x418ec77c0cf0f0d0 0x41063b1df033c3c3 0xffffffff9ff1f1f7 0x9ffffffffe7fc7c7

def z1025 : W := mkw 0xbffdfefb73000d02 0xfafff7fbedcc0034 0xffffffffe2003ffa 0x3fffffffff8800ff

def z1026 : W := mkw 0x15adfefb00000000 0xe056b7fbec000000 0xbfffffff80000020 0x0efffffffe000000

def z1027 : W := mkw 0xe8562b16dc3a3a04 0x07a158ac5b70e8e8 0xfc7e3ffffe3e3ffe 0xfff1f8fffff8f8ff

def z1028 : W := mkw 0xc0847ffd84527fda 0x630211fff61149ff 0x80003fff80003fe0 0x320000fffe0000ff

def z1029 : W := mkw 0x3ffdfefb23400582 0xf8fff7fbec8d0016 0xffffffffe3c03ffb 0x3fffffffff8f00ff

def z1030 : W := mkw 0x3ffdfefb00808000 0xf0fff7fbec020200 0xbfffffff83c1c023 0x0efffffffe0f0700

def z1031 : W := mkw 0x3ffdfefb0080c050 0xf0fff7fbec020301 0xbfffffff8001c020 0x0efffffffe000700

def z1032 : W := mkw 0xe8562b16dc3a7a44 0x07a158ac5b70e9e9 0xf87e3f1ffe3ffffe 0xffe1f8fc7ff8ffff

def z1033 : W := mkw 0xc0847fff84527fce 0x230211fffe1149ff 0x80003fff80003fe0 0x320000fffe0000ff

def z1034 : W := mkw 0x3c752a1222050000 0x00f1d4a848881400 0xfc7fff1fe23fc03a 0xcff1fffc7f88ff00

def z1035 : W := mkw 0x410ec33c0cb0f040 0x01043b0cf032c3c1 0xcf9fcffc1ff1f1d7 0x9f3e7f3ff07fc7c7

def z1036 : W := mkw 0xc0847fff84527fdc 0x430211fffe1149ff 0x80003fff80003fe0 0x320000fffe0000ff

def z1037 : W := mkw 0x2bdcfefb00000000 0xf0af73fbec000000 0xbbfe3fff80000020 0x0eeff8fffe000000

def z1038 : W := mkw 0x17add6f900000000 0xf05eb75be4000000 0xbfffffff80000020 0x0efffffffe000000

def z1039 : W := mkw 0xc0020104dc3a7f4c 0x070008041370e9fd 0x400000007c3e3fdc 0xf100000001f0f8ff

def z1040 : W := mkw 0xe8562b16dc3a3a04 0x07a158ac5b70e8e8 0x387e3f1ffc3e0e2c 0xe4e1f8fc7ff0f838

def z1041 : W := mkw 0x3f7bb8807bad8001 0x3cfdeee201eeb600 0x7ffff0007fffc01f 0xcdffffc001ffff00

def z1042 : W := mkw 0x28542a1200000000 0x00a150a848000000 0x881e3f1f80000020 0x022078fc7e000000

def z1043 : W := mkw 0x3cf57efb00000000 0xe0f3d5fbec000000 0xbc7fffff80000020 0x0ef1fffffe000000

def z1044 : W := mkw 0x3ffdfefb23c58583 0xf8fff7fbec8f1616 0xbfffffff83c1c1e3 0x1efffffffe0f0707

def z1045 : W := mkw 0x80020104ffffffcb 0x0e00080413ffffff 0x400000007fffffdf 0xf100000001ffffff

def z1046 : W := mkw 0x3e803dc026402580 0x20fa00f700990096 0xff803fe07fc03fdf 0x3bfe00ff81ff00ff

def z1047 : W := mkw 0xe8542b1684123a04 0x03a150ac5a1048e8 0xf87e3f1fe03e3e38 0xefe1f8fc7f80f8f8

def z1048 : W := mkw 0xbe713883f30f0f0e 0x2ef9c4e20fcc3c3c 0x30603003e00e0e28 0x60c180c00f803838

def z1049 : W := mkw 0x018ec7780ce0a080 0x40063b1de0338282 0xcf9fcffc1ff1f1d7 0x9f3e7f3ff07fc7c7

def z1050 : W := mkw 0x3f0a80007bad8001 0x0cfc2a0001eeb600 0x7f9fc0007fffc01f 0xcdfe7f0001ffff00

def z1051 : W := mkw 0xbe803dc077402d82 0x2afa00f701dd00b6 0x8f803fe01fc03fc7 0x323e00ff807f00ff

def z1052 : W := mkw 0xe8562b16dc3a3a04 0x07a158ac5b70e8e8 0xb87e3f1ffc0e3e2c 0x62e1f8fc7ff038f8

def z1053 : W := mkw 0xc0020104ffffbf87 0x0f00080413fffefe 0x400000007fffffdf 0xf100000001ffffff

def z1054 : W := mkw 0x162150ada317574a 0x28588542b68c5d5d 0xf461f0ffe23ffffa 0xffd187c3ff88ffff

def z1055 : W := mkw 0x17a9d4e923c5c5cb 0x385ea753a48f1717 0x0781c0e003c1c1c3 0x101e0703800f0707

def z1056 : W := mkw 0x01fdee7b00000000 0xf007f7b9ec000000 0x007fcf1f80000020 0x0401ff3c7e000000

def z1057 : W := mkw 0x018ac56c0cf0f0c0 0x00062b15b033c3c3 0xcf9fcffc1ff1f1d7 0x9f3e7f3ff07fc7c7

def z1058 : W := mkw 0xc00201048c3a3a04 0x070008041230e8e8 0x00000000003e3e00 0xe00000000000f8f8

def z1059 : W := mkw 0x3f7b80002aa58000 0x10fdee0000aa9600 0x7fffc0007fffc01f 0xcdffff0001ffff00

def z1060 : W := mkw 0xbea13dc177402d82 0x2afa84f705dd00b6 0xffe03fe3ffc03fff 0x3bff80ff8fff00ff

def z1061 : W := mkw 0x3ffdfefb22000500 0xf0fff7fbec880014 0xbfffffffe0000e28 0x2effffffff800038

def z1062 : W := mkw 0xc0020104dc3a3a04 0x070008041370e8e8 0x000000001c3e0004 0xc00000000070f800

def z1063 : W := mkw 0xbe713881f30f0f0b 0x3ef9c4e207cc3c3c 0x30603003e00e0e28 0x60c180c00f803838

def z1064 : W := mkw 0x7e7339870cf0f0d0 0xb1f9cce61c33c3c3 0x706030039ff1f1f7 0x91c180c00e7fc7c7

def z1065 : W := mkw 0xbe803dc377402d82 0xaafa00f70ddd00b6 0xff803fe3ffc03fff 0x3bfe00ff8fff00ff

def z1066 : W := mkw 0x3ffdfefb22054548 0xf0fff7fbec881515 0xffffffffe23fc1fa 0xdfffffffff88ff07

def z1067 : W := mkw 0x68560314dc3a3200 0x05a1580c5370e8c8 0xf87e3f1ffc3e3e3c 0xefe1f8fc7ff0f8f8

def z1068 : W := mkw 0x40847fff845277d8 0xe10211fffe1149df 0x80003fff80003fe0 0x320000fffe0000ff

def z1069 : W := mkw 0xa8542a1250000800 0x02a150a849400020 0xb87e3f1fe0000e28 0x2ee1f8fc7f800038

def z1070 : W := mkw 0x3ffdae5200000000 0xf0fff6b948000000 0xbfffff1f80000020 0x0efffffc7e000000

def z1071 : W := mkw 0xc0020104fffaffd6 0x0f00080413ffebff 0x400000007fffffdf 0xf100000001ffffff

def z1072 : W := mkw 0x94803dc026402d82 0x225200f7009900b6 0xff803fe07fc03fdf 0x3bfe00ff81ff00ff

def z1073 : W := mkw 0xc0020104dc3a3a04 0x070008041370e8e8 0x706000007c3e3e1c 0xedc1800001f0f8f8

def z1074 : W := mkw 0x410ec23c88b7d258 0x41043b08f222df49 0x001fc01c003fc000 0xc4007f007000ff00

def z1075 : W := mkw 0x29fdfefb00000000 0xf0a7f7fbec000000 0xb87fffff80000020 0x0ee1fffffe000000

def z1076 : W := mkw 0x2a542a1200000000 0xb0a950a848000000 0xb87e3f1f80000020 0x0ee1f8fc7e000000

def z1077 : W := mkw 0x17a9d4e922050508 0xf05ea753a4881414 0x0781c0e000000000 0x001e070380000000

def z1078 : W := mkw 0xbed03dc077402d82 0x2afb40f701dd00b6 0xfffe3fe07fc03fdf 0x3ffff8ff81ff00ff

def z1079 : W := mkw 0xbea13dc077402d82 0x2afa84f701dd00b6 0xffe1ffe07fc03fdf 0x3fff87ff81ff00ff

def z1080 : W := mkw 0x017fc23f88bfd249 0xd405ff08fe22ff49 0x007fc01f803fc020 0xc401ff007e00ff00

def z1081 : W := mkw 0x417fc23f88bfd24d 0x1505ff08fe22ff49 0x007fc01f803fc020 0xc401ff007e00ff00

def z1082 : W := mkw 0xbf7ba8007bad8803 0x3efdeea001eeb620 0x7fffc0007fffc01f 0xcdffff0001ffff00

def z1083 : W := mkw 0xc0847fff84527ad4 0xe30211fffe1149eb 0x80003fff80003fe0 0x320000fffe0000ff

def z1084 : W := mkw 0xfe023984ff3a3f06 0x2ff808e613fce8fc 0x700030007c3e3e1c 0xe1c000c001f0f8f8

def z1085 : W := mkw 0x28d42e5200000000 0x00a350b948000000 0xbffe3fff80000020 0x0efff8fffe000000

def z1086 : W := mkw 0x15fdfefb00000000 0xf057f7fbec000000 0xb47fffff80000020 0x0ed1fffffe000000

def z1087 : W := mkw 0xbffdfefb51000802 0xfafff7fbed440020 0xbfffffff80000020 0x0efffffffe000000

def z1088 : W := mkw 0xea562b16dd3a3a06 0x2fa958ac5b74e8e8 0xf87e3f1ffc3e3e3c 0xefe1f8fc7ff0f8f8

def z1089 : W := mkw 0x3c753a9300000000 0x00f1d4ea4c000000 0xb87e3f1f80000020 0x0ee1f8fc7e000000

def z1090 : W := mkw 0xc18ec77c8cf2fad4 0x43063b1df233cbeb 0xcf9fcffc1ff1ffd7 0xbf3e7f3ff07fc7ff

def z1091 : W := mkw 0x418ec77c0cf0f0d0 0x41063b1df033c3c3 0xffffcffc7ffff1df 0xdfffff3ff1ffffc7

def z1092 : W := mkw 0xe8022904dc3a3a04 0x07a008a41370e8e8 0x700030007c3e3e1c 0xe1c000c001f0f8f8

def z1093 : W := mkw 0x3fadfef900000000 0x60feb7fbe4000000 0xbfffffff80000020 0x0efffffffe000000

def z1094 : W := mkw 0x3ffdfefb22050500 0xf0fff7fbec881414 0xffffffffe23ffffa 0xffffffffff88ffff

def z1095 : W := mkw 0xbe713882f30f0f07 0x3ef9c4e20bcc3c3c 0x30603003e00e0e28 0x60c180c00f803838

def z1096 : W := mkw 0xbf7ba8027bad8805 0x1efdeea009eeb620 0x7fffc0007fffc01f 0xcdffff0001ffff00

def z1097 : W := mkw 0x00847efb00000000 0xe00211fbec000000 0x881e3fff80000020 0x0e2078fffe000000

def z1098 : W := mkw 0x2bdcee7a00000000 0xf0af73b9e8000000 0xbfffffff80000020 0x0efffffffe000000

def z1099 : W := mkw 0x000050ad80125748 0x00000142b600495d 0xf461f0ffe23ffffa 0xffd187c3ff88ffff

def z1100 : W := mkw 0xbe543a9273000d02 0x2af950ea49cc0034 0xb87e3f1fe0000e28 0x2ee1f8fc7f800038

def z1101 : W := mkw 0x00d47efb00000000 0xe00351fbec000000 0x807e3fff80000020 0x0601f8fffe000000

def z1102 : W := mkw 0xebdeaf525de8a887 0x3faf7abd4977a2a2 0x0b9e0f001dc00005 0x002e783c00770000

def z1103 : W := mkw 0x2b7b800059ad8001 0x1cadee000166b600 0x7bffc0007dffc01d 0xcdefff0001f7ff00

def z1104 : W := mkw 0x1421402ca2175240 0x00508500b2885d49 0xf461f0ffe23ffffa 0xffd187c3ff88ffff

def z1105 : W := mkw 0x3e542a1200000000 0x00f950a848000000 0xbffe3f1f80000020 0x0efff8fc7e000000

def z1106 : W := mkw 0x28542a1200000000 0x00a150a848000000 0xf87e3f1fe03e0038 0xcfe1f8fc7f80f800

def z1107 : W := mkw 0xc0020104dc3a3a04 0x070008041370e8e8 0xf00030007c3e3e1c 0xebc000c001f0f8f8

def z1108 : W := mkw 0x17adfefb00000000 0xf05eb7fbec000000 0x8f9fffff80000020 0x0e3e7ffffe000000

def z1109 : W := mkw 0xbe803dc077402d82 0x2afa00f701dd00b6 0x4f800fe07fc03fdf 0x313e003f81ff00ff

def z1110 : W := mkw 0x405603168c3a3204 0x0501580c5a30e8c8 0xf87e3f1ffc3e3e3c 0xefe1f8fc7ff0f8f8

def z1111 : W := mkw 0xa8803dc054402d82 0x22a200f7015100b6 0xff803fe07fc03fdf 0x3bfe00ff81ff00ff

def z1112 : W := mkw 0x3f7b800059ad8001 0x1cfdee000166b600 0x3fffc0001dffc005 0xccffff000077ff00

def z1113 : W := mkw 0x3ffdfefb00000000 0xf0fff7fbec000000 0xffffffff9fc00037 0x0ffffffffe7f0000

def z1114 : W := mkw 0x018ac5680ce0e0d0 0x40062b15a0338383 0xcf9fcfe01ff1f1d7 0x9f3e7f3f807fc7c7

def z1115 : W := mkw 0x017dc23b00000000 0xd005f708ec000000 0x887fcf1f80000020 0x0e21ff3c7e000000

def z1116 : W := mkw 0x28542a1200000000 0x00a150a848000000 0xf87e3f1fe0003e38 0x2fe1f8fc7f8000f8

def z1117 : W := mkw 0x3f7b90807bad8503 0x3cfdee4201eeb614 0x7fffc0007fffc01f 0xcdffff0001ffff00

def z1118 : W := mkw 0x418ec77d8cf2f2d8 0x41063b1df633cbcb 0xcf9fcfff9ff1f1f7 0x9f3e7f3ffe7fc7c7

def z1119 : W := mkw 0xea562b16dd3a3a04 0x0fa958ac5b74e8e8 0xfbfe3f1ffdfe3e3d 0xefeff8fc7ff7f8f8

def z1120 : W := mkw 0xbed03dc277482d86 0x2efb40f709dd20b6 0xff803fe07fc03fdf 0x3bfe00ff81ff00ff

def z1121 : W := mkw 0x968015c077402d82 0x2a5a005701dd00b6 0xcf800fe07fc03fdf 0x3b3e003f81ff00ff

def z1122 : W := mkw 0x3ffdfefb00000000 0xf0fff7fbec000000 0xbbfe3fff80000020 0x02eff8fffe000000

def z1123 : W := mkw 0x3f7b80007bad8501 0x1cfdee0001eeb614 0x7fffc0007fffffdf 0xfdffff0001ffffff

def z1124 : W := mkw 0xa8542a1250080804 0x06a150a849402020 0xb87e3f1f80000020 0x0ee1f8fc7e000000

def z1125 : W := mkw 0xbf7bb8837bad8d03 0xbefdeee20deeb634 0x7ffff003ffffce3f 0xedffffc00fffff38

def z1126 : W := mkw 0x3f7b80007bad8001 0x1cfdee0001eeb600 0x3bffc0007dffc00d 0xc4efff0001f7ff00

def z1127 : W := mkw 0x28542a1200000000 0x00a150a848000000 0x087e0f1f80000020 0x0421f83c7e000000

def z1128 : W := mkw 0xa8522904dc3a3a00 0x06a148a41370e8e8 0xf87e3f1ffc3e3e3c 0xefe1f8fc7ff0f8f8

def z1129 : W := mkw 0x2b5caa1200000000 0x10ad72a848000000 0xbbfe3f1f80000020 0x0eeff8fc7e000000

def z1130 : W := mkw 0xc0060314dc3a3a04 0x0700180c5370e8e8 0xf87e3f1ffc3e3e3c 0xefe1f8fc7ff0f8f8

def z1131 : W := mkw 0x418ec7780ce0e0d0 0x41063b1de0338383 0xcf9fcfe01fc1f1d7 0x1b3e7f3f807f07c7

def z1132 : W := mkw 0x400201048cf7f2d8 0x010008041233dfcb 0x400000001ffff1d7 0xd1000000007fffc7

def z1133 : W := mkw 0xc0020104dc3a3a04 0x070008041370e8e8 0x000000001c003e04 0x20000000007000f8

def z1134 : W := mkw 0x3c752a1200000000 0x00f1d4a848000000 0xbc7fff1f80000020 0x0ef1fffc7e000000

def z1135 : W := mkw 0x3ffdfefb51000000 0xf8fff7fbed440000 0xbfffffff9dc00025 0x0efffffffe770000

def z1136 : W := mkw 0xa8542a16d01a1a04 0x06a150a85b406868 0xf87e3f1fe03e3e38 0xefe1f8fc7f80f8f8

def z1137 : W := mkw 0x3ffdfefb22000500 0xf0fff7fbec880014 0xbfffffff820001e2 0x1efffffffe080007

def z1138 : W := mkw 0x3ffdfefb000d0001 0xf4fff7fbec003400 0xbfffffff800e0020 0x4efffffffe003800

def z1139 : W := mkw 0xa8562b125c282800 0x06a158ac4970a0a0 0xf87e3f1ffc3e3e3c 0xefe1f8fc7ff0f8f8

def z1140 : W := mkw 0x3f7ba8027bad8001 0xbcfdeea009eeb600 0x7fffc0007fffc01f 0xcdffff0001ffff00

def z1141 : W := mkw 0x418ec77e8cf2f2d4 0x41063b1dfa33cbcb 0xcf9fcfff9ff1f1f7 0x9f3e7f3ffe7fc7c7

def z1142 : W := mkw 0xc0020104ff3a3f06 0x0f00080413fce8fc 0x400000007c3e3e1c 0xe100000001f0f8f8

def z1143 : W := mkw 0x3ffdfefb00000500 0xf0fff7fbec000014 0xbfffffff80003fe0 0x3efffffffe0000ff

def z1144 : W := mkw 0xe8542b16d41a3a04 0x07a150ac5b5068e8 0xb87e3f1fe00e3e28 0x6ee1f8fc7f8038f8

def z1145 : W := mkw 0x28756a3b00000000 0x00a1d5a8ec000000 0xb87fff1f80000020 0x0ee1fffc7e000000

def z1146 : W := mkw 0x80803dc077402d82 0x2a0200f701dd00b6 0xcf803fe07fc03fdf 0x3b3e00ff81ff00ff

def z1147 : W := mkw 0x3fdcfefb00000000 0xf0ff73fbec000000 0xbf9e3fff80000020 0x0afe78fffe000000

def z1148 : W := mkw 0xe8562b16dd7a3a86 0x0fa158ac5b75e8ea 0xf87e3f1ffdfe3e3d 0xefe1f8fc7ff7f8f8

def z1149 : W := mkw 0x3ffdfefb23858001 0xf8fff7fbec8e1600 0xffffffffe3ffc03b 0xcfffffffff8fff00

def z1150 : W := mkw 0xc00201048cf2fad4 0x030008041233cbeb 0x400000001ff1ffd7 0xb1000000007fc7ff

def z1151 : W := mkw 0x3f7b90807bad8001 0x1cfdee4201eeb600 0xfffff0e07fffc01f 0xcfffffc381ffff00

def z1152 : W := mkw 0x2bdcfefb00000000 0xf0af73fbec000000 0x8f9fffff80000020 0x0e3e7ffffe000000

def z1153 : W := mkw 0x410ec23c88bad254 0x45043b08f222eb49 0x001fc01c003fc000 0xc4007f007000ff00

def z1154 : W := mkw 0x3ffdfefb23000000 0xf8fff7fbec8c0000 0xbfffffff83c00023 0x0efffffffe0f0000

def z1155 : W := mkw 0xe8562b16dc3a3a04 0x07a158ac5b70e8e8 0xfc7fff1ffe3ffe3e 0xeff1fffc7ff8fff8

def z1156 : W := mkw 0xe8562b16dcfaba94 0x07a158ac5b73eaea 0xf87e3f1ffdfe3e3d 0xefe1f8fc7ff7f8f8

def z1157 : W := mkw 0xa8542b16d4123a00 0x02a150ac5b5048e8 0xf87e3f1ffc3e3e3c 0xefe1f8fc7ff0f8f8

def z1158 : W := mkw 0x80803dc004402d82 0x220200f7001100b6 0x8b803fe01dc03fc5 0x322e00ff807700ff

def z1159 : W := mkw 0xbef13dc077402d82 0x3afbc4f701dd00b6 0xffe03fe07fc03fdf 0x3bff80ff81ff00ff

def z1160 : W := mkw 0x297daa1200000000 0x10a5f6a848000000 0xb87fff1f80000020 0x0ee1fffc7e000000

def z1161 : W := mkw 0x01fdc67b00000000 0xd007f719ec000000 0x0bffcf1f80000020 0x042fff3c7e000000

def z1162 : W := mkw 0xbed03dc277402d82 0xbafb40f709dd00b6 0xff803fe07fc03fdf 0x3bfe00ff81ff00ff

def z1163 : W := mkw 0x3ffdfefb738d8001 0xfcfff7fbedce3600 0xbfffffffe3cfc02b 0x4effffffff8f3f00

def z1164 : W := mkw 0x002150ad80175748 0x00008542b6005d5d 0xf061f0ffe03ffff8 0xffc187c3ff80ffff

def z1165 : W := mkw 0xc0020104fe3f3a04 0x0700080413f8fce8 0x400000007e3ffe1e 0xe100000001f8fff8

def z1166 : W := mkw 0x29fdee7b00000000 0xd0a7f7b9ec000000 0xbfffffff80000020 0x0efffffffe000000

def z1167 : W := mkw 0x018ec67c08b0d040 0x40063b19f022c341 0xcf9fcffc1ff1f1d7 0x9f3e7f3ff07fc7c7

def z1168 : W := mkw 0x15add6f922c5c5d8 0x4056b75be48b1717 0xbfffffff83c1c1e3 0x1efffffffe0f0707

def z1169 : W := mkw 0xe8062b14dc323a00 0x03a018ac5370c8e8 0xf87e3f1ffc3e3e3c 0xefe1f8fc7ff0f8f8

def z1170 : W := mkw 0x2bfdee7b00000000 0xf0aff7b9ec000000 0x8fffcfff80000020 0x0e3fff3ffe000000

def z1171 : W := mkw 0x152b80007bad8001 0x0c54ae0001eeb600 0x7fffc0007fffc01f 0xcdffff0001ffff00

def z1172 : W := mkw 0xc0020104dc3a7a44 0x070008041370e9e9 0x400000007e3fffde 0xf100000001f8ffff

def z1173 : W := mkw 0xbe803dc055402d82 0x2afa00f7015500b6 0xbf803fe01dc03fc5 0x3afe00ff807700ff

def z1174 : W := mkw 0xc0020104ffbfff4d 0x0f00080413fefffd 0x400000007fffffdf 0xf100000001ffffff

def z1175 : W := mkw 0x3dfdfefb00000000 0x40f7f7fbec000000 0xbfffffff80000020 0x0efffffffe000000

def z1176 : W := mkw 0x3e757abb00000000 0xb0f9d5eaec000000 0xbc7fffff80000020 0x0ef1fffffe000000

def z1177 : W := mkw 0xbe803dc004402d82 0x22fa00f7001100b6 0xff803fe01fc03fd7 0x3bfe00ff807f00ff

def z1178 : W := mkw 0x418ec77c8cf2f2d0 0x41063b1df233cbcb 0xcfffcfff9ffff1f7 0xdf3fff3ffe7fffc7

def z1179 : W := mkw 0x2ad42e5200000000 0x20ab50b948000000 0xbbfe3f1f80000020 0x0eeff8fc7e000000

def z1180 : W := mkw 0xbe713883f3070f0a 0xbaf9c4e20fcc1c3c 0x30603003e00e0e28 0x60c180c00f803838

def z1181 : W := mkw 0xc0020104fff7ffda 0x0b00080413ffdfff 0x400000007fffffdf 0xf100000001ffffff

def z1182 : W := mkw 0x28752a1300000000 0x90a1d4a84c000000 0xb87e3f1f80000020 0x0ee1f8fc7e000000

def z1183 : W := mkw 0x3e8015c077402580 0x08fa005701dd0096 0xff803fe07fc03fdf 0x3bfe00ff81ff00ff

def z1184 : W := mkw 0x018cee7a00000000 0x400633b9e8000000 0x8f9fffff80000020 0x0e3e7ffffe000000

def z1185 : W := mkw 0x140050aca2125740 0x00500142b288495d 0xf461f0ffe23ffffa 0xffd187c3ff88ffff

def z1186 : W := mkw 0x01adc67900000000 0x4006b719e4000000 0x8fffcfff80000020 0x0e3fff3ffe000000

def z1187 : W := mkw 0x3ff9fce900000000 0x30ffe7f3a4000000 0xbfffffff80000020 0x0efffffffe000000

def z1188 : W := mkw 0x418ec77f0cf0f0d0 0xc1063b1dfc33c3c3 0xcf9fcfff9ff1f1f7 0x9f3e7f3ffe7fc7c7

def z1189 : W := mkw 0x29dcfefb00000000 0xe0a773fbec000000 0xbfffffff80000020 0x0efffffffe000000

def z1190 : W := mkw 0xbef13dc0774d2d83 0x3efbc4f701dd34b6 0xffe1ffe07fffffdf 0xffff87ff81ffffff

def z1191 : W := mkw 0x018cfefb00000000 0xe00633fbec000000 0x801fffff80000020 0x06007ffffe000000

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkA : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z1,z2,z3,z4,z5,z6]),(0,[z0,z1,z7,z4,z5,z6,z8]),(0,[z0,z1,z7,z4,z9,z5,z6])],[(0,[z0,z10,z1,z7,z4,z5,z6]),(0,[z0,z1,z7,z4,z5,z6,z11]),(0,[z0,z12,z1,z7,z4,z5,z6]),(0,[z0,z1,z7,z13,z4,z5,z6])],[(0,[z14,z0,z15,z7,z4,z5,z6]),(0,[z0,z1,z16,z7,z4,z5,z6]),(1,[z0,z17,z7,z4,z5,z18])],[(1,[z0,z19,z1,z4,z5,z6]),(0,[z0,z20,z1,z7,z4,z21,z6])],[(0,[z0,z22,z1,z7,z4,z5,z6]),(0,[z0,z1,z7,z4,z23,z5,z6]),(0,[z0,z24,z1,z25,z4,z5,z6])],[(0,[z26,z0,z1,z7,z4,z5,z6]),(0,[z0,z1,z7,z4,z27,z5,z6]),(1,[z28,z0,z7,z29,z5,z6]),(0,[z0,z1,z4,z5,z30,z31,z6]),(1,[z32,z0,z1,z4,z5,z6]),(0,[z0,z1,z33,z7,z4,z5,z6])],[(0,[z0,z34,z1,z7,z4,z5,z6]),(0,[z35,z0,z1,z7,z4,z5,z6]),(0,[z0,z36,z1,z7,z4,z5,z6]),(1,[z0,z1,z7,z4,z37,z38])],[(0,[z0,z1,z39,z4,z5,z31,z6]),(0,[z40,z0,z1,z7,z4,z5,z6]),(0,[z0,z1,z7,z4,z5,z41,z6])]],
   [[(0,[z42,z0,z1,z7,z4,z5,z6]),(0,[z0,z1,z7,z43,z5,z30,z6]),(0,[z0,z1,z7,z4,z5,z6,z44])],[(0,[z45,z0,z1,z7,z4,z5,z6]),(0,[z0,z1,z7,z4,z5,z46,z6]),(0,[z0,z47,z7,z48,z4,z5,z6]),(0,[z0,z1,z7,z4,z5,z49,z6]),(0,[z0,z24,z1,z7,z4,z5,z50]),(0,[z0,z51,z1,z7,z4,z5,z6])],[(0,[z0,z1,z39,z7,z4,z5,z6]),(0,[z0,z52,z1,z7,z4,z5,z6])],[(0,[z53,z0,z1,z7,z4,z5,z54]),(0,[z0,z55,z1,z7,z4,z5,z6]),(0,[z0,z56,z1,z7,z4,z5,z6])],[(0,[z57,z28,z0,z7,z4,z5,z6]),(0,[z58,z59,z1,z7,z4,z5,z6]),(0,[z0,z1,z7,z4,z5,z60,z6]),(0,[z0,z1,z61,z7,z4,z5,z6])],[(0,[z62,z0,z1,z7,z4,z5,z6]),(0,[z0,z1,z7,z4,z5,z63,z6]),(0,[z0,z64,z1,z7,z4,z5,z6]),(0,[z65,z1,z7,z4,z5,z6,z66]),(0,[z67,z0,z1,z7,z4,z5,z66])],[(0,[z0,z68,z1,z7,z4,z5,z6]),(0,[z0,z1,z7,z4,z5,z6,z69]),(0,[z0,z1,z7,z4,z5,z70,z6]),(0,[z0,z71,z1,z7,z4,z5,z6])],[(0,[z0,z1,z72,z7,z4,z5,z6]),(0,[z0,z73,z1,z7,z4,z5,z6]),(0,[z0,z1,z7,z4,z74,z5,z6]),(0,[z0,z24,z1,z7,z4,z5,z66]),(0,[z75,z0,z1,z7,z4,z5,z6])]],
   [[(0,[z76,z0,z1,z7,z4,z77,z6]),(0,[z0,z1,z7,z4,z78,z5,z6]),(1,[z79,z0,z7,z4,z80,z6]),(0,[z0,z24,z1,z4,z5,z81,z6]),(0,[z0,z1,z7,z4,z5,z82,z6])],[(0,[z79,z0,z39,z7,z4,z5,z6]),(0,[z83,z0,z1,z7,z4,z5,z6]),(0,[z28,z0,z24,z1,z4,z5,z6]),(0,[z0,z1,z4,z84,z5,z85,z6])],[(0,[z86,z0,z1,z7,z4,z5,z6]),(1,[z87,z0,z1,z4,z88,z6])],[(0,[z87,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z7,z4,z89,z5,z6]),(0,[z0,z1,z7,z4,z5,z90,z6]),(0,[z0,z1,z7,z4,z91,z5,z6]),(1,[z1,z7,z4,z5,z6,z92])],[(0,[z93,z0,z1,z7,z4,z5,z6]),(0,[z0,z1,z7,z4,z5,z94,z6]),(0,[z0,z17,z47,z7,z4,z5,z6])],[(0,[z0,z24,z95,z1,z4,z5,z6]),(0,[z67,z0,z1,z7,z96,z5,z6]),(0,[z0,z1,z7,z97,z4,z5,z6])],[(0,[z0,z24,z1,z4,z5,z30,z6]),(0,[z0,z98,z24,z1,z4,z5,z6]),(0,[z0,z99,z1,z4,z5,z6,z66])],[(0,[z58,z0,z1,z7,z4,z5,z6]),(0,[z0,z1,z7,z4,z100,z5,z6]),(0,[z101,z0,z1,z4,z5,z31,z6]),(0,[z0,z102,z1,z7,z4,z5,z6]),(0,[z0,z1,z7,z4,z5,z103,z6]),(0,[z0,z98,z1,z7,z4,z37,z6])]],
   [[(1,[z57,z15,z7,z4,z5,z6]),(1,[z53,z0,z24,z1,z4,z5]),(0,[z104,z0,z1,z7,z4,z5,z6]),(0,[z0,z1,z7,z105,z4,z5,z6]),(0,[z0,z1,z7,z4,z5,z106,z6]),(0,[z0,z1,z4,z5,z31,z6,z50]),(0,[z0,z1,z4,z5,z31,z107,z6]),(0,[z0,z1,z7,z108,z4,z5,z6])],[(0,[z0,z109,z1,z7,z4,z5,z6]),(0,[z110,z0,z1,z7,z4,z5,z6]),(0,[z0,z1,z4,z77,z5,z31,z6]),(0,[z0,z24,z1,z4,z80,z5,z6]),(0,[z111,z0,z1,z7,z4,z5,z6]),(0,[z0,z1,z7,z4,z96,z5,z6]),(0,[z0,z1,z7,z4,z37,z5,z6])],[(0,[z0,z1,z7,z4,z5,z112,z6]),(0,[z0,z1,z7,z4,z5,z6,z113]),(0,[z0,z1,z7,z114,z4,z21,z6]),(0,[z0,z1,z7,z115,z4,z5,z6]),(0,[z0,z1,z7,z4,z5,z6,z116]),(1,[z0,z117,z1,z4,z5,z31])],[(0,[z118,z0,z1,z7,z4,z5,z6]),(0,[z0,z1,z7,z4,z5,z119,z6]),(0,[z120,z0,z1,z7,z4,z5,z6]),(0,[z0,z121,z1,z7,z4,z5,z6]),(1,[z0,z1,z122,z4,z5,z6]),(0,[z0,z1,z7,z4,z123,z5,z6]),(0,[z0,z1,z4,z5,z31,z6,z6])],[(0,[z124,z0,z1,z7,z4,z5,z6]),(0,[z0,z125,z1,z7,z4,z5,z6]),(0,[z0,z1,z4,z5,z31,z6,z126]),(0,[z0,z24,z1,z127,z4,z5,z6])],[(0,[z0,z128,z1,z7,z4,z5,z6]),(0,[z0,z129,z1,z7,z4,z5,z6]),(0,[z0,z1,z7,z4,z130,z5,z6]),(0,[z79,z0,z1,z4,z5,z31,z6]),(1,[z0,z131,z1,z132,z5,z6]),(0,[z133,z0,z24,z1,z4,z5,z6])],[(0,[z0,z1,z7,z134,z4,z5,z6]),(0,[z135,z0,z1,z4,z5,z31,z6]),(0,[z136,z0,z1,z7,z4,z5,z6])],[(0,[z137,z0,z1,z7,z4,z5,z6]),(0,[z0,z1,z7,z4,z138,z5,z6]),(0,[z139,z0,z1,z7,z21,z5,z6]),(0,[z0,z1,z7,z4,z5,z140,z6]),(0,[z0,z1,z7,z4,z5,z141,z6]),(0,[z32,z0,z1,z7,z4,z5,z6]),(0,[z0,z1,z7,z4,z5,z142,z6])]],
   [[(0,[z143,z0,z1,z7,z4,z5,z6]),(0,[z139,z0,z1,z4,z5,z31,z6])],[(0,[z144,z0,z1,z7,z4,z5,z6]),(0,[z0,z1,z7,z145,z5,z6,z66]),(0,[z135,z0,z1,z7,z4,z5,z6])],[(0,[z146,z0,z1,z7,z4,z5,z6]),(0,[z0,z59,z1,z3,z4,z5,z6]),(0,[z135,z147,z0,z1,z4,z5,z6]),(0,[z0,z1,z7,z4,z148,z5,z6])],[(0,[z0,z149,z1,z7,z4,z5,z6]),(0,[z93,z0,z1,z7,z4,z5,z150]),(0,[z0,z1,z7,z4,z5,z151,z6]),(0,[z0,z152,z1,z7,z4,z5,z6]),(1,[z0,z1,z4,z5,z153,z6]),(0,[z0,z1,z7,z4,z5,z6,z154])],[(1,[z0,z1,z7,z4,z155,z6]),(0,[z0,z156,z1,z7,z4,z5,z6]),(0,[z87,z0,z59,z1,z4,z5,z6]),(0,[z0,z131,z1,z7,z157,z5,z6]),(0,[z0,z1,z158,z7,z4,z5,z6]),(0,[z0,z1,z7,z4,z5,z159,z6])],[(0,[z160,z0,z59,z1,z4,z5,z6]),(0,[z0,z1,z7,z4,z161,z5,z6]),(1,[z0,z162,z7,z4,z30,z6]),(0,[z0,z1,z7,z4,z163,z5,z6]),(0,[z0,z1,z7,z25,z164,z4,z6]),(1,[z65,z1,z7,z4,z5,z6])],[(0,[z0,z165,z1,z7,z4,z5,z6]),(0,[z0,z166,z1,z7,z4,z5,z6]),(0,[z0,z1,z7,z4,z167,z5,z6]),(0,[z0,z1,z7,z4,z168,z5,z6])],[(1,[z0,z1,z169,z4,z5,z6]),(0,[z0,z1,z7,z4,z170,z5,z6]),(0,[z0,z171,z1,z7,z4,z5,z6])]],
   [[(0,[z58,z172,z0,z1,z4,z5,z6]),(0,[z147,z0,z173,z1,z4,z5,z6])],[(0,[z0,z1,z7,z4,z174,z5,z6]),(0,[z147,z0,z59,z1,z4,z5,z6]),(0,[z147,z87,z0,z1,z4,z5,z6]),(0,[z0,z1,z7,z4,z175,z5,z6]),(0,[z0,z1,z7,z4,z176,z5,z6]),(0,[z0,z1,z7,z4,z177,z5,z6]),(0,[z0,z1,z7,z4,z178,z5,z6])],[(0,[z28,z14,z0,z7,z4,z5,z6]),(0,[z0,z1,z7,z4,z179,z5,z6]),(0,[z0,z1,z7,z180,z4,z5,z6]),(0,[z181,z0,z1,z7,z4,z5,z6]),(0,[z0,z1,z7,z182,z4,z5,z6])],[(0,[z0,z1,z7,z183,z4,z5,z6]),(0,[z0,z24,z1,z4,z5,z6,z38])],[(0,[z0,z1,z7,z184,z4,z5,z6])],[(0,[z185,z0,z1,z7,z4,z5,z6]),(1,[z139,z1,z7,z21,z5,z6]),(0,[z0,z1,z7,z169,z4,z5,z6])],[(0,[z186,z0,z1,z7,z4,z5,z6]),(1,[z0,z1,z7,z114,z4,z6]),(0,[z0,z1,z7,z4,z5,z6,z6]),(0,[z0,z1,z7,z4,z5,z187,z6]),(0,[z188,z0,z1,z7,z4,z5,z6]),(0,[z0,z189,z1,z4,z5,z31,z6]),(0,[z0,z1,z7,z190,z4,z5,z6]),(0,[z191,z0,z1,z7,z4,z5,z6])],[(1,[z0,z1,z192,z4,z5,z6]),(0,[z193,z0,z1,z7,z4,z5,z6]),(0,[z194,z0,z1,z7,z4,z5,z6]),(0,[z195,z0,z1,z7,z4,z30,z6]),(0,[z0,z1,z7,z4,z5,z6,z126]),(0,[z0,z1,z7,z25,z4,z37,z5])]],
   [[(0,[z196,z0,z1,z7,z4,z5,z6]),(0,[z0,z1,z7,z4,z5,z197,z6]),(0,[z198,z0,z1,z7,z4,z5,z6]),(0,[z0,z1,z7,z4,z199,z5,z6]),(0,[z0,z200,z1,z7,z4,z60,z6])],[(0,[z201,z0,z1,z7,z4,z5,z6]),(0,[z28,z0,z1,z7,z4,z5,z6]),(0,[z0,z1,z7,z4,z5,z6,z202]),(1,[z172,z0,z1,z157,z5,z6]),(0,[z0,z189,z1,z7,z4,z5,z6]),(0,[z0,z1,z7,z203,z4,z5,z6]),(0,[z0,z98,z1,z7,z25,z4,z6])],[(0,[z0,z1,z7,z4,z5,z204,z6]),(0,[z0,z1,z7,z4,z5,z205,z6]),(0,[z0,z206,z1,z7,z4,z5,z6]),(0,[z147,z0,z1,z4,z5,z141,z6]),(0,[z0,z1,z7,z4,z207,z5,z6]),(0,[z0,z1,z7,z4,z5,z6,z208]),(0,[z209,z0,z1,z7,z4,z5,z6])],[(0,[z0,z1,z7,z4,z5,z6,z210]),(0,[z0,z95,z1,z7,z4,z5,z6]),(0,[z211,z0,z1,z4,z5,z31,z6])],[(0,[z53,z1,z7,z4,z5,z6,z54]),(0,[z0,z212,z1,z7,z4,z5,z6]),(0,[z0,z1,z7,z4,z213,z5,z6]),(1,[z0,z24,z1,z4,z5,z6]),(0,[z0,z117,z1,z4,z5,z31,z6])],[(0,[z0,z1,z7,z192,z4,z5,z6]),(0,[z14,z0,z1,z7,z4,z214,z6]),(0,[z14,z0,z7,z48,z4,z5,z6]),(0,[z0,z95,z1,z7,z4,z88,z6]),(0,[z215,z0,z1,z4,z5,z31,z6]),(1,[z0,z7,z4,z5,z216,z6])],[(1,[z0,z1,z4,z5,z217,z6]),(0,[z0,z218,z1,z7,z4,z5,z6]),(0,[z135,z0,z173,z7,z4,z5,z6]),(0,[z211,z0,z1,z7,z4,z5,z6]),(0,[z0,z1,z7,z4,z29,z5,z6]),(0,[z0,z1,z7,z4,z5,z219,z6])],[(0,[z0,z1,z7,z4,z5,z155,z6]),(0,[z0,z1,z7,z4,z220,z5,z6]),(0,[z0,z117,z1,z7,z4,z5,z6])]],
   [[(0,[z0,z1,z7,z4,z221,z5,z6]),(0,[z0,z1,z7,z4,z222,z5,z6]),(0,[z0,z1,z7,z4,z223,z5,z6])],[(0,[z0,z224,z7,z4,z21,z5,z6]),(0,[z0,z1,z225,z7,z4,z5,z6])],[(0,[z0,z1,z7,z4,z226,z5,z6]),(0,[z0,z1,z7,z4,z5,z227,z6]),(1,[z0,z228,z1,z7,z4,z5]),(0,[z0,z1,z7,z4,z229,z5,z6]),(0,[z0,z1,z7,z4,z230,z5,z6]),(0,[z231,z0,z1,z7,z4,z5,z6]),(0,[z0,z1,z232,z7,z4,z5,z6])],[(0,[z0,z17,z7,z4,z5,z18,z6]),(0,[z0,z1,z7,z4,z233,z5,z6]),(0,[z0,z1,z7,z4,z5,z234,z6]),(0,[z0,z235,z1,z7,z4,z5,z6])],[(0,[z0,z1,z7,z4,z5,z217,z6]),(0,[z0,z1,z7,z4,z236,z5,z6]),(0,[z237,z0,z1,z7,z4,z5,z6]),(0,[z0,z1,z7,z238,z4,z5,z6]),(0,[z0,z1,z164,z4,z5,z31,z6]),(0,[z0,z1,z4,z96,z5,z31,z6])],[(0,[z0,z59,z1,z7,z4,z5,z6]),(0,[z133,z0,z1,z7,z4,z5,z6]),(0,[z101,z0,z24,z1,z4,z5,z6]),(0,[z239,z0,z1,z7,z164,z4,z6]),(0,[z240,z0,z1,z7,z4,z5,z6]),(0,[z241,z0,z1,z7,z4,z5,z6]),(0,[z0,z1,z7,z4,z5,z242,z6]),(0,[z0,z1,z7,z4,z243,z5,z6]),(0,[z0,z1,z7,z164,z4,z30,z6]),(1,[z0,z1,z7,z4,z63,z6])],[(0,[z93,z0,z1,z244,z4,z5,z6]),(0,[z0,z245,z1,z7,z4,z5,z6]),(0,[z246,z0,z1,z7,z4,z5,z6])],[(0,[z0,z39,z7,z4,z5,z30,z6]),(0,[z0,z1,z7,z4,z5,z6,z247]),(0,[z0,z248,z1,z7,z4,z5,z6]),(0,[z0,z99,z1,z7,z4,z5,z6])]],
   [[(0,[z101,z0,z1,z7,z145,z5,z6]),(0,[z0,z1,z7,z4,z5,z249,z6]),(0,[z0,z1,z4,z5,z31,z6,z250]),(0,[z0,z1,z7,z4,z5,z251,z6]),(0,[z0,z1,z7,z190,z4,z96,z5])],[(0,[z0,z24,z173,z1,z4,z5,z6]),(0,[z0,z1,z7,z96,z5,z6,z66])],[(0,[z93,z0,z1,z7,z190,z4,z5]),(0,[z0,z200,z1,z7,z84,z5,z6]),(0,[z0,z1,z7,z4,z5,z252,z6]),(0,[z0,z1,z7,z4,z5,z6,z253]),(0,[z0,z1,z7,z254,z4,z5,z6])],[(0,[z0,z19,z1,z7,z4,z5,z6]),(0,[z0,z1,z7,z4,z255,z5,z6]),(1,[z0,z224,z7,z4,z5,z6]),(0,[z0,z1,z145,z4,z5,z31,z6]),(0,[z0,z1,z256,z7,z4,z5,z6]),(0,[z0,z162,z1,z7,z4,z5,z6]),(1,[z35,z0,z1,z7,z5,z6]),(0,[z79,z0,z24,z1,z4,z5,z6])],[(0,[z257,z0,z1,z7,z4,z5,z6]),(0,[z0,z1,z7,z4,z258,z5,z6]),(0,[z135,z0,z24,z1,z4,z5,z6]),(0,[z0,z200,z1,z7,z48,z5,z6]),(0,[z0,z1,z4,z5,z31,z31,z6])],[(0,[z0,z1,z7,z259,z4,z5,z6]),(0,[z0,z1,z7,z4,z5,z260,z6]),(1,[z0,z200,z7,z48,z5,z6]),(0,[z0,z200,z1,z4,z5,z31,z6]),(0,[z0,z24,z1,z4,z96,z5,z6]),(0,[z0,z24,z1,z4,z37,z5,z6])],[(0,[z261,z0,z1,z7,z4,z5,z6]),(0,[z139,z0,z24,z1,z4,z5,z6]),(0,[z262,z0,z1,z7,z4,z5,z6]),(1,[z0,z24,z1,z4,z96,z5]),(1,[z0,z263,z7,z4,z5,z6])],[(0,[z264,z0,z1,z7,z4,z5,z6]),(0,[z265,z0,z1,z7,z4,z5,z6]),(0,[z0,z266,z1,z7,z4,z5,z6]),(0,[z32,z0,z1,z4,z84,z5,z6])]],
   [[(0,[z0,z0,z1,z7,z4,z5,z6]),(0,[z0,z1,z7,z2,z4,z5,z6]),(0,[z87,z0,z24,z1,z4,z5,z6]),(1,[z0,z1,z7,z267,z4,z6])],[(0,[z268,z0,z1,z7,z4,z5,z6]),(0,[z139,z0,z1,z7,z145,z5,z6]),(0,[z135,z0,z1,z3,z4,z5,z6]),(0,[z269,z0,z1,z7,z4,z5,z6]),(0,[z0,z1,z7,z4,z5,z6,z270]),(0,[z195,z0,z24,z1,z4,z5,z6]),(0,[z0,z117,z1,z7,z4,z96,z5]),(0,[z195,z0,z1,z7,z4,z84,z6]),(0,[z0,z1,z7,z4,z271,z5,z6])],[(0,[z272,z0,z1,z7,z4,z5,z6])],[(0,[z273,z0,z1,z7,z4,z5,z6]),(0,[z0,z1,z7,z4,z80,z274,z6]),(0,[z28,z0,z47,z7,z4,z5,z6]),(0,[z0,z1,z7,z4,z275,z5,z6]),(0,[z0,z24,z1,z4,z5,z141,z6])],[(0,[z0,z1,z7,z4,z276,z5,z6]),(0,[z0,z1,z4,z29,z5,z31,z6]),(0,[z0,z277,z1,z7,z4,z5,z6]),(0,[z0,z1,z7,z4,z5,z278,z6])],[(0,[z1,z7,z145,z4,z21,z5,z6]),(0,[z0,z1,z3,z4,z5,z141,z6])],[(0,[z239,z0,z1,z7,z4,z274,z6]),(0,[z0,z1,z4,z5,z274,z31,z6]),(1,[z0,z173,z3,z4,z5,z6]),(1,[z135,z147,z0,z4,z5,z6]),(0,[z0,z1,z4,z233,z5,z31,z6])],[(0,[z0,z1,z279,z7,z4,z5,z6]),(0,[z0,z1,z7,z132,z4,z5,z6]),(0,[z0,z1,z7,z4,z280,z5,z6]),(0,[z0,z1,z4,z5,z31,z6,z281]),(0,[z0,z1,z4,z37,z5,z31,z6]),(0,[z0,z282,z1,z7,z4,z5,z6])]],
   [[(0,[z0,z1,z283,z7,z4,z5,z6]),(0,[z284,z0,z1,z7,z4,z5,z6]),(0,[z285,z0,z1,z7,z4,z5,z6]),(0,[z0,z98,z56,z1,z4,z5,z6])],[(1,[z0,z286,z1,z4,z5,z6]),(0,[z0,z1,z7,z4,z5,z6,z287]),(0,[z0,z1,z7,z288,z4,z5,z6]),(0,[z289,z0,z1,z7,z4,z5,z6]),(0,[z0,z131,z1,z7,z132,z5,z6]),(0,[z0,z290,z1,z7,z4,z5,z6]),(0,[z291,z0,z1,z7,z4,z5,z6]),(1,[z0,z1,z4,z5,z31,z6])],[(0,[z292,z0,z1,z7,z4,z5,z6]),(0,[z293,z0,z1,z7,z4,z5,z6])],[(0,[z0,z1,z7,z4,z5,z294,z6]),(0,[z0,z1,z7,z4,z5,z295,z6]),(0,[z0,z1,z7,z296,z4,z5,z6]),(0,[z0,z1,z7,z4,z5,z6,z250]),(0,[z0,z297,z1,z7,z4,z5,z6])],[(1,[z0,z1,z7,z4,z5,z6]),(0,[z298,z0,z1,z7,z4,z5,z6]),(0,[z0,z1,z7,z4,z5,z6,z299]),(0,[z0,z1,z7,z4,z157,z5,z6]),(0,[z0,z1,z7,z4,z5,z300,z6])],[(0,[z0,z1,z7,z4,z77,z5,z6]),(0,[z0,z1,z7,z4,z301,z5,z6]),(0,[z0,z131,z1,z4,z5,z31,z6]),(0,[z195,z0,z1,z7,z4,z6,z250]),(0,[z0,z1,z7,z4,z5,z302,z6])],[(0,[z57,z15,z1,z7,z4,z5,z6]),(0,[z0,z1,z7,z4,z5,z303,z6]),(0,[z304,z0,z1,z7,z4,z5,z6])],[(0,[z160,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z7,z4,z5,z6,z305]),(0,[z28,z0,z7,z3,z4,z5,z6]),(0,[z0,z1,z7,z4,z5,z31,z6]),(0,[z0,z1,z7,z164,z4,z84,z6]),(0,[z0,z1,z7,z4,z306,z5,z6])]],
   [[(0,[z0,z1,z7,z4,z307,z5,z6]),(0,[z0,z1,z7,z4,z308,z5,z6]),(1,[z0,z95,z1,z4,z141,z6])],[(0,[z101,z0,z1,z7,z21,z5,z6]),(0,[z135,z0,z7,z48,z4,z5,z6])],[(0,[z0,z1,z309,z7,z4,z5,z6]),(0,[z0,z1,z4,z5,z31,z150,z6]),(0,[z310,z0,z24,z1,z4,z5,z6]),(0,[z0,z24,z1,z4,z5,z6,z6]),(0,[z0,z24,z1,z190,z4,z5,z6]),(0,[z0,z117,z24,z1,z4,z5,z6])],[(0,[z147,z0,z1,z2,z4,z5,z6]),(0,[z311,z0,z1,z7,z4,z5,z6]),(0,[z0,z24,z1,z4,z5,z6,z126]),(0,[z0,z17,z1,z312,z4,z5,z6]),(0,[z215,z0,z24,z1,z4,z5,z6]),(0,[z0,z1,z7,z4,z313,z5,z6])],[(0,[z0,z1,z1,z7,z4,z5,z6]),(0,[z0,z314,z1,z7,z4,z5,z6]),(0,[z315,z0,z1,z7,z4,z5,z6])],[(0,[z0,z316,z1,z7,z4,z5,z6]),(0,[z101,z0,z1,z7,z4,z5,z6]),(0,[z0,z228,z1,z7,z4,z21,z5]),(0,[z0,z1,z7,z4,z5,z6,z317]),(0,[z87,z0,z1,z132,z4,z5,z6]),(0,[z0,z1,z7,z84,z5,z6,z250])],[(0,[z0,z24,z1,z39,z4,z5,z6]),(0,[z160,z0,z1,z132,z4,z5,z6]),(0,[z0,z1,z7,z318,z4,z21,z5]),(1,[z0,z319,z7,z4,z5,z6]),(0,[z320,z0,z1,z7,z4,z5,z6]),(0,[z0,z1,z7,z321,z4,z5,z6]),(0,[z0,z1,z7,z4,z5,z6,z322]),(0,[z0,z323,z1,z7,z4,z5,z6])],[(0,[z324,z0,z1,z7,z4,z5,z6]),(1,[z0,z7,z325,z4,z5,z6]),(0,[z0,z326,z1,z7,z4,z5,z6])]],
   [[(0,[z0,z1,z7,z327,z4,z5,z6]),(0,[z328,z0,z1,z7,z4,z5,z6])],[(0,[z329,z0,z1,z7,z4,z5,z6]),(0,[z0,z47,z7,z4,z5,z6,z126]),(0,[z0,z1,z4,z157,z5,z31,z6]),(0,[z0,z330,z1,z7,z4,z5,z6]),(0,[z0,z331,z1,z7,z4,z5,z6]),(0,[z0,z1,z4,z5,z31,z6,z66]),(0,[z0,z1,z7,z267,z4,z5,z6])],[(0,[z0,z1,z7,z4,z332,z5,z6]),(0,[z0,z1,z7,z4,z5,z6,z333]),(0,[z147,z0,z1,z132,z4,z5,z6]),(0,[z0,z24,z1,z4,z29,z5,z6]),(0,[z0,z1,z7,z4,z5,z6,z281])],[(0,[z0,z1,z7,z4,z5,z334,z6]),(0,[z79,z0,z1,z7,z4,z5,z6]),(0,[z0,z1,z132,z4,z5,z141,z6]),(0,[z87,z0,z1,z7,z4,z141,z6]),(1,[z0,z1,z7,z190,z5,z66])],[(0,[z0,z335,z1,z7,z4,z5,z6]),(0,[z0,z1,z7,z336,z4,z5,z6]),(0,[z195,z0,z1,z7,z4,z141,z6]),(0,[z0,z1,z7,z4,z337,z5,z6]),(0,[z195,z0,z1,z7,z25,z4,z6]),(0,[z0,z1,z7,z4,z306,z6,z66]),(0,[z0,z98,z1,z7,z25,z4,z5])],[(0,[z338,z0,z1,z7,z4,z5,z6]),(0,[z0,z339,z1,z7,z4,z5,z6]),(0,[z340,z0,z1,z7,z4,z5,z6]),(0,[z0,z7,z48,z4,z5,z18,z6]),(0,[z87,z0,z1,z4,z5,z31,z6])],[(0,[z0,z15,z7,z4,z5,z30,z6]),(0,[z160,z0,z1,z4,z5,z31,z6]),(0,[z139,z0,z1,z7,z4,z5,z6]),(0,[z0,z341,z1,z7,z4,z5,z6]),(0,[z0,z1,z319,z7,z4,z5,z6]),(0,[z342,z0,z1,z7,z4,z5,z6]),(0,[z343,z0,z1,z7,z4,z5,z6]),(0,[z344,z0,z24,z1,z4,z5,z6]),(0,[z195,z0,z1,z4,z5,z31,z6])],[(0,[z0,z1,z7,z325,z4,z5,z6]),(0,[z0,z1,z7,z4,z5,z5,z6]),(0,[z67,z93,z0,z1,z7,z4,z5]),(0,[z0,z1,z7,z345,z4,z5,z6]),(0,[z0,z1,z122,z4,z5,z6,z126])]],
   [[(0,[z79,z0,z15,z7,z4,z5,z6]),(0,[z239,z0,z109,z1,z4,z5,z6]),(0,[z35,z0,z1,z7,z5,z30,z6]),(0,[z87,z0,z1,z7,z4,z5,z6])],[(0,[z14,z0,z19,z1,z4,z5,z6]),(0,[z53,z0,z1,z4,z5,z31,z6]),(0,[z28,z0,z200,z7,z4,z5,z6]),(0,[z0,z1,z7,z4,z346,z5,z6]),(0,[z0,z1,z347,z7,z4,z5,z6]),(0,[z0,z348,z1,z7,z4,z5,z6]),(0,[z195,z0,z1,z7,z4,z5,z6])],[(0,[z0,z1,z7,z349,z4,z5,z6]),(0,[z147,z0,z1,z4,z5,z31,z6]),(0,[z0,z1,z7,z4,z350,z5,z6])],[(0,[z0,z1,z7,z4,z5,z6,z351]),(0,[z0,z98,z1,z97,z4,z5,z6])],[(0,[z352,z0,z1,z7,z4,z5,z6]),(0,[z0,z1,z7,z4,z353,z5,z6]),(0,[z0,z1,z7,z4,z5,z153,z6])],[(0,[z139,z101,z1,z7,z4,z5,z6]),(0,[z239,z1,z7,z4,z5,z274,z6]),(0,[z0,z1,z7,z4,z80,z77,z6]),(0,[z0,z1,z7,z4,z5,z150,z6])],[(0,[z0,z354,z1,z7,z4,z5,z6]),(0,[z79,z0,z162,z7,z4,z5,z6]),(0,[z0,z1,z7,z4,z5,z355,z6]),(0,[z0,z1,z7,z4,z5,z6,z50]),(0,[z0,z1,z7,z4,z5,z107,z6]),(0,[z0,z1,z7,z267,z4,z6,z66]),(0,[z0,z1,z7,z4,z37,z6,z38])],[(1,[z0,z47,z7,z4,z5,z126]),(0,[z0,z1,z356,z7,z4,z5,z6])]],
   [[(0,[z0,z1,z7,z4,z5,z6,z357]),(0,[z239,z0,z1,z7,z4,z77,z6]),(0,[z76,z0,z24,z1,z4,z5,z6]),(0,[z0,z1,z7,z358,z4,z5,z6]),(1,[z0,z99,z1,z4,z5,z6]),(0,[z0,z1,z7,z25,z4,z6,z38])],[(0,[z57,z14,z1,z7,z4,z5,z6]),(0,[z0,z1,z7,z4,z5,z6,z359]),(0,[z0,z1,z7,z4,z5,z6,z360]),(0,[z0,z200,z1,z7,z4,z148,z6]),(0,[z0,z162,z1,z7,z4,z80,z6]),(0,[z0,z1,z7,z164,z84,z5,z6])],[(0,[z28,z0,z7,z4,z5,z18,z6]),(0,[z0,z1,z7,z4,z361,z5,z6]),(0,[z0,z1,z7,z164,z4,z141,z6]),(0,[z0,z1,z7,z4,z362,z5,z6]),(0,[z67,z0,z323,z1,z4,z5,z6]),(0,[z0,z1,z7,z4,z363,z5,z6])],[(0,[z364,z0,z1,z7,z4,z5,z6]),(0,[z0,z1,z7,z4,z365,z5,z6]),(1,[z188,z0,z1,z4,z5,z6])],[(0,[z57,z0,z39,z7,z4,z5,z6]),(0,[z0,z24,z15,z1,z4,z5,z6]),(0,[z0,z24,z1,z2,z4,z5,z6]),(1,[z0,z1,z7,z43,z5,z6]),(1,[z0,z24,z1,z4,z5,z50]),(0,[z0,z1,z7,z190,z4,z5,z66]),(0,[z0,z1,z7,z4,z5,z6,z66])],[(0,[z0,z1,z7,z4,z366,z5,z6]),(0,[z0,z1,z7,z4,z367,z5,z6]),(0,[z0,z24,z1,z368,z4,z5,z6])],[(0,[z172,z160,z0,z1,z4,z5,z6]),(0,[z0,z1,z7,z4,z5,z6,z369]),(0,[z93,z0,z24,z1,z7,z4,z5]),(0,[z0,z370,z1,z7,z4,z5,z6]),(0,[z0,z1,z7,z4,z371,z5,z6]),(1,[z67,z0,z1,z7,z96,z5])],[(0,[z0,z1,z4,z5,z31,z6,z54]),(0,[z0,z1,z7,z4,z5,z6,z372]),(0,[z0,z117,z1,z7,z4,z5,z50]),(0,[z0,z1,z4,z222,z5,z31,z6])]],
   [[(0,[z0,z1,z7,z373,z4,z5,z6]),(0,[z0,z1,z7,z4,z5,z374,z6]),(0,[z0,z375,z1,z7,z4,z5,z6]),(0,[z0,z1,z7,z145,z4,z5,z6]),(0,[z0,z1,z7,z4,z376,z5,z6]),(0,[z377,z0,z1,z7,z4,z5,z6]),(0,[z0,z378,z1,z7,z4,z5,z6]),(1,[z379,z0,z7,z4,z5,z6])],[(0,[z0,z1,z7,z4,z5,z6,z380]),(1,[z58,z59,z1,z4,z5,z6]),(0,[z0,z1,z7,z4,z5,z381,z6]),(0,[z382,z0,z1,z7,z4,z5,z6]),(0,[z304,z0,z24,z1,z4,z5,z6]),(0,[z0,z1,z4,z84,z5,z31,z6])],[(0,[z383,z0,z1,z7,z4,z5,z6]),(0,[z0,z384,z1,z7,z4,z5,z6]),(0,[z0,z385,z1,z7,z4,z5,z6]),(0,[z0,z1,z7,z386,z4,z5,z6]),(0,[z0,z24,z162,z1,z4,z5,z6]),(0,[z172,z0,z1,z7,z132,z5,z6]),(0,[z310,z0,z1,z7,z4,z5,z6]),(0,[z0,z1,z7,z4,z88,z5,z6]),(1,[z0,z24,z1,z4,z5,z66]),(1,[z0,z7,z4,z5,z387,z6])],[(0,[z215,z0,z1,z7,z4,z5,z6]),(0,[z0,z1,z7,z388,z4,z5,z6]),(0,[z53,z0,z1,z7,z4,z5,z150]),(0,[z0,z24,z1,z132,z4,z5,z6])],[(0,[z389,z0,z1,z7,z4,z5,z6]),(0,[z93,z1,z7,z4,z5,z150,z6]),(0,[z0,z1,z7,z390,z4,z5,z6]),(0,[z391,z0,z1,z7,z4,z5,z6]),(0,[z379,z0,z1,z7,z4,z5,z6]),(1,[z0,z98,z1,z7,z25,z4])],[(0,[z392,z0,z1,z7,z4,z5,z6]),(0,[z0,z286,z1,z4,z21,z5,z6]),(0,[z0,z1,z3,z132,z4,z5,z6]),(1,[z0,z1,z7,z4,z148,z6]),(0,[z0,z1,z7,z4,z393,z5,z6]),(0,[z0,z117,z1,z7,z4,z5,z66])],[(1,[z0,z1,z7,z394,z5,z6])],[(0,[z239,z0,z1,z395,z4,z5,z6]),(0,[z0,z1,z7,z396,z4,z5,z6]),(0,[z0,z397,z1,z7,z4,z5,z6]),(0,[z0,z1,z7,z4,z398,z5,z6]),(0,[z0,z24,z1,z4,z5,z6,z250]),(0,[z0,z1,z399,z7,z4,z5,z6])]],
   [[(0,[z57,z0,z1,z4,z5,z31,z6]),(1,[z0,z400,z1,z7,z4,z5]),(0,[z0,z1,z7,z401,z4,z5,z6]),(0,[z0,z24,z1,z4,z157,z5,z6]),(0,[z0,z24,z1,z7,z4,z5,z31]),(0,[z402,z0,z1,z4,z5,z31,z6])],[(0,[z0,z403,z1,z7,z4,z5,z6]),(0,[z0,z24,z1,z4,z77,z5,z6]),(0,[z0,z1,z4,z5,z217,z6,z54]),(0,[z0,z404,z1,z7,z4,z5,z6]),(0,[z67,z0,z1,z4,z5,z31,z6])],[(0,[z0,z1,z7,z4,z5,z6,z405]),(0,[z0,z1,z7,z406,z4,z5,z6]),(0,[z239,z0,z128,z7,z4,z5,z6]),(0,[z0,z1,z7,z4,z5,z274,z6]),(0,[z0,z1,z7,z3,z4,z5,z6]),(0,[z0,z1,z7,z4,z84,z5,z6]),(0,[z0,z1,z7,z4,z5,z387,z6])],[(0,[z0,z24,z1,z4,z5,z31,z6])],[(0,[z0,z1,z7,z4,z5,z407,z6]),(0,[z0,z131,z1,z7,z4,z63,z6])],[(0,[z0,z24,z59,z1,z4,z5,z6]),(0,[z0,z408,z1,z7,z4,z5,z6]),(0,[z0,z1,z3,z4,z5,z31,z6]),(0,[z0,z1,z7,z4,z409,z5,z6])],[(0,[z0,z1,z4,z5,z410,z6,z126]),(0,[z0,z411,z1,z7,z4,z5,z6]),(0,[z0,z1,z7,z4,z5,z412,z6]),(0,[z344,z0,z1,z7,z4,z5,z6]),(0,[z0,z1,z7,z4,z413,z5,z6]),(0,[z0,z1,z7,z4,z414,z5,z6]),(0,[z415,z0,z1,z7,z4,z5,z6])],[(0,[z0,z1,z7,z4,z416,z5,z6]),(0,[z93,z0,z149,z1,z4,z5,z6])]],
   [[(0,[z0,z417,z1,z7,z4,z5,z6]),(0,[z0,z418,z1,z7,z4,z5,z6]),(1,[z93,z0,z24,z1,z4,z5]),(0,[z0,z162,z1,z419,z4,z5,z6]),(0,[z0,z420,z1,z7,z4,z5,z6]),(0,[z87,z0,z1,z4,z88,z5,z6])],[(0,[z0,z1,z7,z4,z5,z421,z6]),(0,[z172,z0,z1,z4,z5,z141,z6]),(1,[z0,z1,z7,z4,z213,z6]),(1,[z0,z1,z4,z5,z422,z6])],[(0,[z14,z0,z1,z7,z4,z155,z6]),(0,[z423,z0,z1,z7,z4,z5,z6]),(0,[z0,z7,z325,z4,z21,z5,z6]),(0,[z0,z1,z4,z5,z31,z18,z6]),(0,[z424,z0,z1,z7,z4,z5,z6])],[(0,[z0,z1,z7,z4,z5,z6,z425]),(0,[z0,z1,z7,z4,z5,z426,z6]),(0,[z139,z1,z7,z4,z5,z150,z6]),(0,[z0,z200,z1,z7,z4,z5,z6]),(0,[z0,z47,z1,z4,z5,z31,z6]),(0,[z0,z1,z7,z4,z427,z5,z6])],[(0,[z160,z0,z24,z1,z4,z5,z6]),(0,[z53,z139,z1,z7,z4,z5,z6]),(0,[z0,z1,z7,z4,z428,z5,z6])],[(0,[z0,z429,z1,z7,z4,z5,z6]),(0,[z101,z1,z7,z145,z4,z5,z6]),(0,[z0,z1,z7,z4,z430,z5,z6]),(0,[z0,z1,z7,z4,z431,z5,z6]),(0,[z76,z0,z1,z4,z5,z31,z6]),(0,[z0,z1,z7,z4,z432,z5,z6]),(0,[z0,z433,z24,z1,z4,z5,z6]),(0,[z195,z0,z1,z7,z4,z37,z6])],[(0,[z0,z1,z7,z4,z5,z434,z6]),(1,[z0,z1,z7,z27,z5,z6]),(0,[z0,z1,z180,z4,z5,z31,z6]),(0,[z0,z1,z435,z7,z4,z5,z6]),(0,[z0,z1,z7,z4,z436,z5,z6])],[(0,[z0,z1,z7,z4,z5,z6,z437]),(0,[z53,z0,z24,z1,z4,z5,z6]),(0,[z438,z0,z1,z7,z4,z5,z6]),(0,[z0,z47,z1,z7,z4,z5,z126]),(0,[z0,z439,z1,z7,z4,z5,z6]),(0,[z440,z0,z1,z7,z4,z5,z6]),(0,[z0,z1,z7,z4,z5,z422,z6]),(0,[z0,z441,z1,z7,z4,z5,z6])]],
   [[(0,[z58,z0,z59,z1,z4,z5,z6]),(0,[z76,z0,z1,z7,z4,z5,z6]),(0,[z442,z0,z1,z7,z4,z5,z6]),(0,[z87,z0,z1,z3,z4,z5,z6]),(0,[z147,z0,z24,z1,z4,z5,z6]),(0,[z0,z1,z443,z7,z4,z5,z6]),(0,[z172,z0,z1,z7,z157,z5,z6]),(0,[z0,z131,z1,z132,z4,z5,z6]),(0,[z0,z1,z7,z132,z4,z444,z5]),(0,[z0,z445,z24,z1,z4,z5,z6]),(0,[z446,z0,z1,z4,z5,z31,z6]),(0,[z0,z447,z1,z7,z4,z5,z6]),(0,[z67,z0,z1,z7,z190,z5,z6])],[(0,[z0,z1,z7,z4,z5,z6,z448]),(0,[z79,z0,z1,z7,z4,z80,z6])],[(0,[z0,z1,z7,z4,z5,z449,z6]),(0,[z0,z20,z1,z7,z4,z5,z6]),(0,[z450,z0,z1,z7,z4,z5,z6]),(0,[z0,z1,z7,z4,z451,z5,z6])],[(0,[z0,z1,z7,z4,z5,z452,z6]),(1,[z0,z1,z453,z4,z5,z6])],[(0,[z0,z1,z7,z454,z4,z5,z6]),(0,[z0,z1,z7,z48,z4,z5,z6]),(0,[z455,z0,z1,z7,z4,z5,z6]),(0,[z456,z0,z1,z7,z4,z5,z6]),(0,[z0,z1,z7,z4,z5,z6,z457]),(0,[z0,z1,z7,z4,z458,z5,z6])],[(0,[z14,z0,z1,z192,z4,z5,z6]),(0,[z0,z1,z7,z459,z4,z5,z6]),(0,[z0,z1,z7,z4,z5,z6,z460]),(0,[z461,z0,z1,z7,z4,z5,z6]),(1,[z0,z1,z7,z4,z444,z5])],[(0,[z0,z286,z1,z7,z4,z5,z6]),(0,[z53,z0,z1,z7,z394,z5,z6]),(0,[z462,z0,z1,z7,z4,z5,z6]),(0,[z0,z463,z1,z7,z4,z5,z6])],[(0,[z464,z0,z1,z7,z4,z5,z6]),(0,[z195,z0,z1,z7,z4,z80,z6]),(0,[z0,z1,z4,z5,z31,z6,z465])]],
   [[(0,[z0,z1,z4,z21,z5,z31,z6]),(0,[z0,z1,z7,z4,z466,z5,z6]),(0,[z0,z1,z7,z4,z467,z5,z6])],[(1,[z0,z468,z1,z7,z4,z5]),(0,[z0,z24,z1,z4,z5,z150,z6]),(1,[z0,z1,z419,z4,z5,z6]),(0,[z0,z1,z4,z80,z5,z31,z6]),(0,[z0,z1,z7,z4,z5,z6,z469]),(0,[z0,z1,z7,z453,z4,z5,z6])],[(0,[z470,z0,z1,z7,z4,z5,z6]),(0,[z0,z1,z471,z7,z4,z5,z6]),(0,[z53,z0,z1,z7,z190,z4,z5]),(0,[z0,z24,z1,z4,z5,z6,z50])],[(0,[z79,z0,z7,z48,z4,z5,z6]),(0,[z0,z131,z1,z7,z4,z5,z6]),(0,[z0,z24,z472,z1,z4,z5,z6]),(0,[z0,z1,z7,z164,z4,z37,z6]),(0,[z0,z1,z7,z4,z5,z473,z6])],[(0,[z28,z0,z1,z7,z29,z5,z6])],[(0,[z0,z1,z7,z7,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z141,z6]),(0,[z0,z1,z7,z21,z5,z6,z66]),(0,[z76,z1,z7,z4,z77,z5,z6]),(0,[z0,z1,z7,z4,z5,z474,z6]),(0,[z0,z200,z1,z475,z4,z5,z6]),(0,[z0,z1,z7,z4,z5,z18,z6]),(0,[z476,z0,z1,z7,z4,z5,z6])],[(0,[z0,z1,z7,z4,z477,z5,z6]),(0,[z0,z1,z4,z5,z204,z31,z6])],[(0,[z478,z0,z1,z7,z4,z5,z6])]],
   [[(0,[z479,z0,z24,z1,z4,z5,z6]),(0,[z0,z24,z1,z4,z5,z6,z66])],[(0,[z480,z0,z1,z7,z4,z5,z6])],[(0,[z0,z17,z12,z1,z4,z5,z6]),(0,[z0,z1,z7,z4,z5,z481,z6]),(0,[z482,z0,z1,z7,z4,z5,z6]),(0,[z379,z0,z7,z4,z84,z5,z6]),(0,[z0,z7,z4,z5,z216,z6,z66])],[(0,[z0,z483,z1,z7,z4,z5,z6]),(0,[z0,z484,z1,z7,z4,z5,z6]),(0,[z0,z1,z7,z4,z485,z5,z6]),(0,[z486,z0,z200,z1,z4,z5,z6]),(0,[z0,z487,z1,z4,z5,z31,z6]),(0,[z0,z1,z190,z4,z5,z31,z6])],[(0,[z0,z24,z1,z145,z4,z5,z6]),(0,[z488,z0,z1,z7,z4,z5,z6]),(0,[z0,z1,z7,z489,z4,z5,z6]),(0,[z0,z7,z4,z80,z5,z30,z6]),(0,[z172,z0,z24,z1,z4,z5,z6]),(1,[z0,z347,z7,z4,z5,z6]),(0,[z0,z1,z4,z5,z242,z31,z6]),(0,[z0,z1,z7,z4,z5,z6,z490])],[(0,[z491,z0,z1,z7,z4,z5,z6]),(0,[z492,z0,z1,z7,z4,z5,z6]),(0,[z93,z0,z117,z1,z7,z4,z5]),(0,[z0,z1,z7,z164,z4,z80,z6])],[(0,[z57,z0,z24,z1,z4,z5,z6]),(0,[z0,z1,z7,z493,z4,z5,z6]),(0,[z0,z494,z1,z7,z4,z5,z6]),(0,[z0,z24,z1,z4,z88,z5,z6]),(0,[z0,z487,z1,z7,z4,z5,z6]),(0,[z0,z1,z7,z164,z4,z6,z250]),(1,[z0,z1,z4,z5,z85,z6])],[(0,[z0,z495,z1,z7,z4,z5,z6]),(0,[z0,z24,z200,z1,z4,z5,z6]),(0,[z195,z0,z200,z1,z7,z5,z6]),(0,[z0,z1,z48,z4,z5,z31,z6]),(1,[z0,z1,z4,z5,z410,z6]),(0,[z0,z1,z7,z496,z4,z5,z6]),(0,[z67,z0,z24,z1,z4,z5,z6]),(0,[z497,z0,z1,z4,z5,z31,z6]),(0,[z0,z1,z498,z7,z4,z5,z6]),(0,[z0,z1,z7,z4,z37,z5,z38])]],
   [[(0,[z0,z499,z1,z7,z4,z5,z6]),(1,[z0,z385,z1,z4,z5,z6]),(0,[z0,z173,z1,z4,z5,z31,z6]),(0,[z0,z1,z7,z4,z43,z5,z6]),(0,[z0,z131,z347,z7,z4,z5,z6]),(0,[z1,z7,z4,z5,z6,z92,z66]),(1,[z0,z1,z7,z4,z306,z6])],[(0,[z0,z1,z7,z4,z500,z5,z6]),(0,[z0,z1,z7,z114,z4,z5,z6]),(1,[z0,z1,z475,z4,z5,z6]),(0,[z0,z24,z24,z1,z4,z5,z6]),(0,[z0,z1,z7,z4,z501,z5,z6]),(0,[z0,z1,z4,z5,z31,z6,z38])],[(0,[z0,z1,z502,z7,z4,z5,z6]),(0,[z503,z0,z1,z7,z4,z5,z6]),(0,[z0,z1,z169,z4,z21,z5,z6]),(0,[z67,z0,z1,z7,z145,z5,z6]),(0,[z0,z385,z1,z4,z5,z6,z54]),(0,[z135,z28,z0,z7,z4,z5,z6]),(0,[z0,z1,z7,z4,z504,z5,z6]),(0,[z0,z1,z7,z4,z5,z6,z465]),(0,[z0,z505,z1,z7,z4,z5,z6]),(0,[z506,z0,z1,z7,z4,z5,z6])],[(0,[z14,z0,z39,z7,z4,z5,z6]),(0,[z0,z173,z1,z7,z4,z5,z6]),(0,[z0,z1,z7,z4,z5,z6,z507])],[(0,[z160,z0,z1,z7,z4,z5,z6]),(0,[z160,z1,z7,z2,z4,z5,z6]),(0,[z0,z508,z1,z7,z4,z5,z6]),(0,[z0,z1,z25,z4,z5,z31,z6])],[(1,[z14,z39,z7,z4,z5,z6]),(0,[z0,z509,z1,z7,z4,z5,z6]),(0,[z510,z0,z1,z7,z4,z5,z6]),(1,[z53,z1,z7,z4,z5,z54]),(0,[z0,z1,z7,z4,z5,z410,z6]),(0,[z0,z433,z1,z7,z4,z5,z6]),(0,[z87,z0,z1,z7,z4,z88,z6])],[(0,[z0,z1,z7,z4,z274,z30,z6]),(0,[z0,z24,z1,z3,z4,z5,z6]),(0,[z195,z0,z1,z7,z4,z88,z6]),(0,[z0,z24,z1,z4,z84,z5,z6]),(0,[z0,z1,z7,z4,z5,z6,z511])],[(0,[z512,z0,z1,z7,z4,z5,z6]),(0,[z0,z1,z7,z513,z4,z5,z6]),(0,[z0,z1,z7,z4,z5,z514,z6]),(0,[z53,z0,z1,z7,z4,z5,z6]),(0,[z0,z1,z515,z7,z4,z5,z6]),(0,[z516,z0,z1,z7,z4,z5,z6]),(0,[z0,z1,z7,z475,z4,z5,z6])]],
   [[(0,[z0,z1,z7,z517,z4,z5,z6]),(0,[z147,z0,z1,z7,z4,z5,z6]),(0,[z0,z518,z1,z7,z4,z5,z6]),(0,[z0,z445,z1,z7,z4,z5,z6])],[(0,[z0,z1,z7,z4,z519,z5,z6]),(0,[z0,z47,z1,z7,z4,z5,z18]),(0,[z0,z47,z24,z1,z4,z5,z6]),(0,[z520,z0,z1,z7,z4,z5,z6]),(1,[z195,z0,z1,z7,z6,z250]),(0,[z0,z282,z1,z4,z5,z6,z38]),(1,[z0,z56,z1,z4,z5,z6])],[(0,[z0,z7,z48,z4,z5,z30,z6]),(0,[z521,z0,z1,z7,z4,z5,z6]),(0,[z0,z24,z1,z4,z413,z5,z6]),(0,[z522,z0,z1,z7,z4,z5,z6])],[(0,[z93,z0,z1,z7,z4,z5,z54]),(0,[z0,z1,z7,z523,z4,z5,z6]),(0,[z0,z1,z4,z5,z141,z31,z6])],[(0,[z524,z0,z1,z7,z4,z5,z6]),(0,[z87,z0,z95,z1,z4,z5,z6])],[(0,[z0,z1,z7,z4,z5,z6,z525]),(0,[z195,z28,z0,z1,z7,z5,z6]),(0,[z0,z1,z7,z526,z4,z5,z6]),(1,[z0,z1,z312,z4,z5,z6]),(0,[z0,z95,z1,z4,z5,z141,z6]),(0,[z0,z1,z7,z4,z527,z5,z6])],[(0,[z0,z1,z7,z4,z5,z6,z528]),(0,[z0,z529,z1,z7,z4,z5,z6]),(0,[z0,z1,z7,z4,z5,z6,z530])],[(0,[z14,z0,z1,z4,z5,z31,z6]),(0,[z531,z0,z1,z7,z4,z5,z6]),(0,[z0,z1,z7,z4,z5,z532,z6]),(0,[z533,z0,z1,z7,z4,z5,z6]),(0,[z0,z1,z7,z4,z534,z5,z6]),(0,[z0,z1,z7,z4,z5,z6,z535]),(0,[z0,z1,z4,z88,z5,z141,z6]),(0,[z0,z1,z7,z536,z4,z5,z6])]],
   [[(0,[z0,z1,z7,z4,z537,z5,z6]),(0,[z0,z538,z1,z7,z4,z5,z6])],[(0,[z0,z400,z1,z7,z4,z5,z6]),(0,[z0,z228,z1,z7,z4,z5,z6]),(0,[z76,z239,z1,z7,z4,z5,z6]),(0,[z0,z1,z7,z4,z5,z6,z539]),(0,[z0,z1,z7,z4,z5,z6,z540])],[(0,[z0,z1,z7,z318,z4,z5,z6]),(0,[z0,z1,z7,z541,z4,z5,z6]),(0,[z0,z1,z7,z164,z4,z5,z6])],[(0,[z0,z1,z7,z4,z5,z542,z6]),(0,[z1,z7,z4,z5,z150,z6,z54]),(0,[z0,z7,z48,z4,z29,z5,z6]),(0,[z0,z1,z7,z543,z4,z5,z6]),(0,[z0,z1,z7,z4,z544,z5,z6])],[(1,[z0,z1,z7,z318,z4,z5]),(0,[z87,z172,z0,z1,z4,z5,z6]),(0,[z0,z1,z7,z164,z4,z88,z6]),(0,[z0,z472,z1,z7,z4,z5,z6])],[(1,[z160,z1,z2,z4,z5,z6]),(0,[z0,z1,z7,z545,z4,z5,z6])],[(0,[z546,z0,z1,z7,z4,z5,z6]),(0,[z0,z1,z7,z4,z547,z5,z6]),(0,[z172,z0,z1,z4,z157,z5,z6]),(1,[z0,z282,z1,z4,z5,z6])],[(0,[z14,z1,z39,z7,z4,z5,z6]),(0,[z0,z59,z1,z4,z5,z141,z6]),(0,[z135,z147,z0,z7,z4,z5,z6]),(0,[z28,z0,z7,z4,z5,z30,z6]),(0,[z28,z79,z0,z7,z4,z5,z6]),(0,[z0,z7,z4,z5,z18,z6,z126]),(0,[z0,z1,z7,z4,z5,z6,z548])]],
   [[(0,[z0,z24,z1,z48,z4,z5,z6]),(0,[z0,z549,z1,z7,z4,z5,z6]),(0,[z479,z0,z1,z7,z4,z5,z6]),(0,[z0,z1,z368,z7,z4,z5,z6]),(0,[z0,z1,z7,z4,z550,z5,z6]),(0,[z0,z1,z7,z4,z551,z5,z6]),(0,[z0,z552,z1,z7,z4,z5,z6])],[(1,[z0,z1,z244,z4,z5,z6]),(0,[z147,z172,z0,z1,z4,z5,z6]),(0,[z0,z1,z7,z553,z4,z5,z6]),(0,[z0,z554,z1,z7,z4,z5,z6]),(0,[z172,z0,z1,z4,z5,z31,z6]),(0,[z0,z555,z1,z7,z4,z5,z6]),(0,[z0,z1,z7,z556,z4,z5,z6]),(0,[z0,z1,z7,z4,z5,z6,z557]),(0,[z0,z558,z1,z7,z4,z5,z6])],[(0,[z58,z0,z1,z2,z4,z5,z6])],[(0,[z0,z1,z7,z4,z5,z559,z6]),(0,[z67,z0,z1,z7,z21,z5,z6]),(0,[z0,z560,z1,z7,z4,z5,z6]),(0,[z561,z0,z1,z7,z4,z5,z6]),(0,[z0,z200,z7,z48,z4,z5,z6]),(0,[z0,z562,z24,z1,z4,z5,z6]),(0,[z67,z0,z1,z453,z4,z5,z6])],[(0,[z0,z1,z7,z4,z563,z5,z6]),(1,[z101,z1,z7,z145,z5,z6]),(0,[z172,z0,z1,z7,z4,z5,z6]),(0,[z0,z1,z7,z4,z564,z5,z6]),(0,[z0,z1,z7,z4,z565,z5,z6]),(0,[z0,z1,z7,z4,z5,z6,z92]),(0,[z0,z98,z1,z7,z4,z5,z38])],[(0,[z486,z0,z1,z7,z4,z5,z6]),(0,[z566,z0,z1,z7,z4,z5,z6])],[(0,[z57,z0,z1,z7,z4,z5,z6]),(0,[z567,z0,z1,z7,z4,z5,z6]),(0,[z0,z162,z1,z7,z4,z30,z6]),(0,[z402,z0,z1,z7,z4,z5,z6])],[(0,[z568,z0,z1,z7,z4,z5,z6]),(0,[z0,z1,z7,z4,z21,z5,z6]),(0,[z0,z1,z7,z4,z569,z5,z6]),(0,[z0,z570,z1,z7,z4,z5,z6]),(0,[z0,z1,z7,z244,z4,z5,z6]),(1,[z0,z149,z1,z4,z5,z6]),(0,[z0,z571,z1,z7,z4,z5,z6]),(0,[z572,z0,z1,z7,z4,z5,z6]),(0,[z0,z1,z7,z4,z573,z5,z6]),(0,[z195,z0,z1,z7,z164,z5,z6]),(0,[z67,z0,z1,z7,z4,z5,z6])]],
   [[(0,[z59,z1,z7,z2,z4,z5,z6]),(0,[z28,z0,z7,z4,z29,z5,z6]),(0,[z574,z0,z1,z7,z4,z5,z6]),(0,[z0,z1,z296,z4,z5,z31,z6]),(0,[z0,z575,z1,z7,z4,z5,z6])],[(0,[z58,z0,z1,z132,z4,z5,z6]),(0,[z0,z1,z7,z394,z4,z5,z6]),(0,[z0,z24,z1,z4,z5,z18,z6]),(0,[z0,z24,z1,z7,z4,z5,z6]),(0,[z576,z0,z1,z7,z4,z5,z6])],[(0,[z0,z1,z7,z4,z5,z577,z6]),(0,[z578,z0,z1,z7,z4,z5,z6]),(0,[z0,z1,z7,z4,z5,z6,z579]),(0,[z580,z0,z1,z7,z4,z5,z6])],[(0,[z57,z0,z15,z7,z4,z5,z6]),(0,[z0,z1,z7,z581,z4,z5,z6]),(0,[z0,z1,z7,z4,z4,z5,z6]),(0,[z0,z1,z7,z4,z5,z582,z6])],[(0,[z0,z468,z1,z7,z4,z5,z6]),(1,[z0,z109,z1,z4,z5,z6]),(0,[z0,z583,z1,z7,z4,z5,z6]),(1,[z0,z1,z97,z4,z5,z6])],[(0,[z0,z1,z7,z4,z214,z5,z6]),(0,[z0,z1,z7,z4,z5,z6,z54]),(1,[z486,z0,z1,z4,z5,z6])],[(0,[z0,z224,z1,z7,z4,z5,z6]),(0,[z0,z584,z1,z7,z4,z5,z6]),(0,[z53,z0,z24,z1,z7,z4,z5]),(0,[z93,z0,z1,z4,z5,z31,z6]),(0,[z0,z1,z7,z4,z5,z585,z6]),(0,[z0,z1,z7,z586,z4,z5,z6]),(0,[z0,z1,z7,z587,z4,z5,z6])],[(1,[z0,z1,z7,z4,z214,z6]),(0,[z0,z1,z7,z588,z4,z5,z6]),(0,[z0,z1,z7,z4,z5,z6,z589])]],
   [[(0,[z239,z0,z24,z1,z4,z5,z6]),(1,[z93,z1,z7,z4,z5,z150]),(0,[z0,z590,z1,z7,z4,z5,z6]),(0,[z0,z591,z1,z7,z4,z5,z6]),(0,[z0,z131,z1,z7,z4,z213,z6])],[(0,[z58,z0,z1,z4,z5,z31,z6]),(0,[z0,z173,z7,z3,z4,z5,z6]),(0,[z0,z162,z7,z4,z5,z30,z6]),(0,[z0,z47,z1,z7,z4,z5,z6])],[(0,[z0,z1,z7,z4,z5,z6,z592]),(1,[z76,z1,z7,z4,z77,z6]),(0,[z593,z0,z1,z7,z4,z5,z6]),(0,[z0,z1,z7,z4,z594,z5,z6])],[(0,[z0,z173,z1,z3,z4,z5,z6]),(0,[z0,z1,z7,z4,z5,z595,z6]),(0,[z0,z1,z7,z4,z5,z6,z596]),(0,[z597,z0,z1,z7,z4,z5,z6])],[],[(0,[z0,z15,z1,z4,z5,z31,z6]),(0,[z58,z160,z1,z7,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z31,z6]),(0,[z0,z1,z7,z598,z4,z5,z6]),(0,[z195,z239,z0,z1,z7,z4,z6]),(0,[z0,z1,z122,z7,z4,z5,z6]),(0,[z0,z24,z1,z4,z501,z5,z6])],[(0,[z147,z0,z7,z3,z4,z5,z6]),(0,[z0,z599,z1,z7,z4,z5,z6]),(0,[z600,z0,z1,z7,z4,z5,z6]),(0,[z446,z0,z1,z7,z4,z5,z6]),(0,[z0,z1,z601,z7,z4,z5,z6])],[(0,[z0,z1,z7,z4,z602,z5,z6]),(0,[z172,z0,z131,z1,z4,z5,z6]),(0,[z0,z1,z7,z190,z5,z6,z66])]],
   [[(0,[z0,z15,z1,z7,z4,z5,z6]),(0,[z0,z1,z7,z4,z77,z30,z6]),(0,[z0,z1,z7,z4,z5,z603,z6]),(0,[z0,z604,z1,z7,z4,z5,z6]),(0,[z0,z1,z7,z25,z4,z5,z6])],[(0,[z53,z93,z1,z7,z4,z5,z6]),(0,[z0,z1,z7,z4,z5,z6,z605]),(0,[z606,z0,z1,z7,z4,z5,z6]),(0,[z0,z7,z4,z84,z5,z387,z6]),(0,[z0,z607,z1,z7,z4,z5,z6]),(0,[z67,z0,z1,z7,z4,z96,z5])],[(0,[z0,z17,z1,z7,z4,z5,z18]),(0,[z0,z17,z24,z1,z4,z5,z6]),(0,[z0,z608,z1,z7,z4,z5,z6])],[(1,[z239,z1,z7,z4,z274,z6]),(0,[z0,z1,z7,z4,z609,z5,z6]),(0,[z0,z1,z7,z4,z610,z5,z6]),(0,[z0,z1,z132,z4,z157,z5,z6]),(0,[z611,z0,z1,z7,z4,z5,z6]),(0,[z0,z24,z1,z7,z4,z96,z5]),(0,[z0,z1,z7,z4,z612,z5,z6])],[(0,[z613,z0,z1,z7,z4,z5,z6]),(0,[z614,z0,z1,z7,z4,z5,z6]),(0,[z0,z615,z1,z7,z4,z5,z6]),(0,[z0,z24,z131,z1,z4,z5,z6]),(0,[z0,z263,z1,z7,z4,z5,z6])],[(0,[z14,z0,z24,z1,z4,z5,z6]),(0,[z0,z616,z1,z7,z4,z5,z6]),(0,[z76,z0,z1,z7,z164,z4,z6]),(0,[z0,z617,z1,z7,z4,z5,z6])],[(0,[z1,z7,z4,z77,z5,z274,z6]),(0,[z0,z1,z132,z4,z5,z31,z6]),(0,[z0,z1,z7,z618,z4,z5,z6]),(0,[z0,z619,z1,z7,z4,z5,z6])],[(1,[z0,z20,z1,z7,z4,z6]),(0,[z0,z1,z7,z4,z620,z5,z6]),(0,[z53,z1,z7,z145,z4,z5,z6]),(0,[z188,z0,z162,z1,z4,z5,z6])]],
   [[(0,[z0,z1,z7,z132,z4,z5,z548]),(0,[z0,z1,z621,z7,z4,z5,z6])],[(0,[z0,z622,z1,z7,z4,z5,z6]),(0,[z0,z1,z7,z623,z4,z5,z6]),(0,[z0,z1,z624,z7,z4,z5,z6]),(0,[z53,z67,z0,z1,z7,z4,z5]),(0,[z0,z1,z7,z4,z5,z6,z625]),(0,[z65,z0,z1,z7,z4,z5,z6])],[(0,[z626,z0,z1,z7,z4,z5,z6]),(0,[z0,z1,z7,z419,z4,z5,z6]),(0,[z0,z1,z7,z627,z4,z5,z6])],[(0,[z0,z562,z1,z7,z4,z5,z6]),(1,[z0,z1,z395,z4,z5,z6]),(0,[z0,z1,z7,z4,z5,z6,z628])],[(0,[z0,z1,z7,z4,z5,z81,z6])],[(0,[z139,z1,z7,z4,z21,z5,z6]),(0,[z629,z0,z1,z7,z4,z5,z6]),(0,[z0,z630,z1,z7,z4,z5,z6]),(0,[z0,z631,z1,z7,z4,z5,z6]),(1,[z0,z1,z7,z4,z5,z548])],[(1,[z0,z128,z7,z4,z5,z6]),(0,[z0,z1,z632,z7,z4,z5,z6]),(0,[z0,z633,z1,z7,z4,z5,z6]),(0,[z79,z0,z1,z7,z4,z30,z6]),(0,[z0,z1,z7,z4,z5,z6,z634]),(0,[z382,z0,z131,z7,z4,z5,z6]),(0,[z0,z36,z24,z1,z4,z5,z6]),(0,[z0,z24,z1,z164,z4,z5,z6]),(0,[z0,z1,z7,z4,z5,z6,z635]),(0,[z636,z0,z1,z7,z4,z5,z6])],[(0,[z0,z1,z7,z4,z637,z5,z6]),(0,[z638,z0,z1,z7,z4,z5,z6]),(0,[z639,z0,z1,z7,z4,z5,z6]),(0,[z0,z1,z4,z5,z153,z6,z66]),(0,[z0,z1,z7,z4,z5,z640,z6])]],
   [[(0,[z641,z0,z1,z7,z4,z5,z6]),(0,[z28,z0,z1,z7,z84,z5,z6]),(0,[z0,z1,z7,z4,z642,z5,z6])],[(0,[z0,z1,z7,z395,z4,z5,z6]),(0,[z53,z0,z1,z7,z27,z5,z6]),(0,[z0,z1,z7,z4,z5,z643,z6]),(0,[z0,z644,z1,z7,z4,z5,z6]),(0,[z0,z1,z7,z4,z645,z5,z6])],[(0,[z0,z1,z7,z646,z4,z5,z6]),(0,[z647,z0,z1,z7,z4,z5,z6]),(0,[z648,z0,z1,z7,z4,z5,z6]),(0,[z28,z0,z1,z7,z48,z5,z6]),(0,[z0,z1,z7,z4,z5,z30,z6])],[(0,[z0,z400,z1,z7,z2,z4,z5]),(0,[z28,z0,z1,z4,z5,z31,z6]),(0,[z0,z95,z1,z7,z4,z141,z6]),(1,[z0,z24,z1,z4,z5,z31]),(0,[z0,z1,z4,z5,z422,z6,z38])],[(0,[z0,z1,z7,z649,z4,z5,z6]),(0,[z172,z0,z1,z3,z4,z5,z6]),(0,[z0,z1,z7,z4,z5,z6,z650])],[(0,[z15,z1,z39,z7,z4,z5,z6]),(0,[z497,z0,z1,z7,z4,z5,z6]),(0,[z0,z1,z7,z4,z5,z6,z651]),(0,[z239,z0,z1,z4,z5,z31,z6]),(0,[z0,z1,z7,z4,z80,z5,z6]),(0,[z0,z95,z1,z4,z5,z31,z6]),(0,[z0,z1,z652,z7,z4,z5,z6]),(0,[z0,z1,z7,z4,z653,z5,z6])],[(0,[z76,z0,z1,z7,z4,z274,z6]),(0,[z0,z1,z7,z4,z5,z654,z6]),(0,[z0,z1,z7,z655,z4,z5,z6]),(0,[z0,z117,z1,z7,z4,z5,z31])],[(0,[z0,z1,z7,z4,z656,z5,z6]),(0,[z0,z1,z7,z4,z657,z5,z6]),(0,[z0,z1,z7,z4,z658,z5,z6]),(0,[z0,z1,z4,z88,z5,z31,z6]),(0,[z0,z1,z7,z4,z5,z85,z6])]],
   [[(0,[z239,z0,z1,z7,z4,z5,z6]),(0,[z76,z195,z0,z1,z7,z4,z6]),(0,[z0,z659,z1,z7,z4,z5,z6]),(0,[z0,z1,z7,z127,z4,z5,z6]),(0,[z0,z98,z1,z4,z5,z31,z6])],[(0,[z660,z0,z1,z7,z4,z5,z6]),(0,[z661,z0,z1,z7,z4,z5,z6]),(0,[z0,z24,z1,z4,z5,z274,z6]),(0,[z0,z1,z7,z662,z4,z5,z6]),(0,[z0,z663,z1,z7,z4,z5,z6]),(0,[z0,z1,z7,z4,z664,z5,z6]),(0,[z195,z0,z1,z7,z5,z6,z250])],[(0,[z0,z1,z7,z665,z4,z5,z6]),(0,[z0,z666,z1,z7,z4,z5,z6]),(1,[z382,z0,z7,z4,z5,z6]),(0,[z0,z1,z7,z4,z667,z5,z6]),(0,[z0,z1,z7,z4,z668,z5,z6])],[(0,[z0,z1,z7,z4,z5,z669,z6]),(0,[z0,z24,z1,z4,z21,z5,z6]),(0,[z1,z7,z145,z4,z5,z150,z6]),(0,[z0,z98,z1,z7,z4,z5,z6])],[(0,[z0,z670,z1,z7,z4,z5,z6]),(0,[z93,z0,z24,z1,z4,z5,z6]),(0,[z79,z0,z7,z4,z80,z5,z6]),(0,[z0,z263,z7,z4,z5,z6,z66])],[(0,[z0,z1,z7,z4,z5,z671,z6]),(0,[z0,z1,z7,z4,z444,z5,z6]),(0,[z0,z672,z1,z7,z4,z5,z6])],[(0,[z673,z0,z1,z7,z4,z5,z6]),(0,[z0,z200,z1,z7,z29,z5,z6]),(0,[z674,z0,z1,z7,z4,z5,z6])],[(0,[z58,z0,z24,z1,z4,z5,z6]),(0,[z0,z59,z1,z4,z5,z31,z6]),(0,[z0,z1,z7,z675,z4,z5,z6]),(0,[z0,z7,z3,z48,z4,z5,z6]),(0,[z0,z1,z7,z4,z5,z6,z676]),(0,[z0,z17,z1,z4,z5,z31,z6])]],
   [[(0,[z0,z1,z7,z4,z677,z5,z6]),(0,[z0,z1,z7,z678,z4,z5,z6])],[(0,[z679,z0,z1,z7,z4,z5,z6]),(0,[z0,z24,z1,z4,z5,z6,z54]),(0,[z680,z0,z1,z7,z4,z5,z6]),(1,[z0,z1,z7,z4,z60,z6])],[(0,[z0,z681,z1,z7,z4,z5,z6]),(0,[z0,z1,z7,z4,z5,z682,z6]),(0,[z239,z0,z319,z7,z4,z5,z6]),(0,[z0,z1,z7,z4,z5,z6,z683]),(0,[z0,z1,z684,z7,z4,z5,z6]),(0,[z0,z17,z1,z7,z4,z5,z6]),(0,[z0,z1,z7,z685,z4,z5,z6]),(0,[z0,z1,z7,z4,z5,z216,z6]),(0,[z0,z686,z1,z7,z4,z5,z6])],[(0,[z687,z0,z1,z7,z4,z5,z6]),(0,[z0,z17,z1,z7,z4,z5,z126]),(0,[z0,z121,z24,z1,z4,z5,z6]),(0,[z0,z1,z7,z4,z5,z688,z6])],[(0,[z689,z0,z1,z7,z4,z5,z6]),(0,[z0,z1,z7,z4,z690,z5,z6]),(0,[z0,z1,z7,z691,z4,z5,z6]),(0,[z692,z0,z1,z7,z4,z5,z6]),(0,[z0,z693,z1,z7,z4,z5,z6]),(1,[z0,z12,z1,z4,z5,z6])],[(0,[z14,z0,z1,z7,z4,z5,z6]),(0,[z0,z694,z1,z7,z4,z5,z6]),(0,[z53,z0,z117,z1,z7,z4,z5]),(0,[z0,z1,z7,z4,z5,z6,z695]),(0,[z0,z162,z1,z4,z5,z31,z6]),(0,[z0,z1,z7,z4,z5,z696,z6]),(0,[z0,z697,z1,z7,z4,z5,z6]),(0,[z0,z1,z4,z5,z31,z82,z6])],[(0,[z57,z0,z7,z48,z4,z5,z6]),(0,[z0,z468,z1,z7,z2,z4,z5]),(0,[z0,z1,z7,z698,z4,z5,z6]),(0,[z699,z0,z1,z7,z4,z5,z6]),(0,[z0,z1,z7,z312,z4,z5,z6]),(0,[z0,z1,z7,z4,z5,z700,z6]),(0,[z0,z1,z7,z701,z4,z5,z6]),(0,[z702,z0,z1,z7,z4,z5,z6])],[(0,[z0,z703,z1,z7,z4,z5,z6]),(0,[z0,z1,z7,z704,z4,z5,z6]),(0,[z0,z1,z7,z4,z5,z705,z6]),(0,[z0,z1,z7,z4,z5,z6,z706]),(1,[z0,z323,z1,z4,z5,z6]),(0,[z0,z1,z7,z4,z5,z6,z38])]]]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkB : List (List (List (ℕ × List W))) :=
  [[[(0,[z139,z224,z7,z21,z5,z6]),(0,[z0,z24,z1,z4,z60,z6]),(0,[z0,z1,z7,z4,z707,z6]),(0,[z0,z24,z1,z4,z5,z596]),(0,[z0,z1,z7,z708,z5,z6])],[(0,[z15,z709,z7,z4,z5,z6]),(0,[z0,z224,z7,z114,z4,z6]),(0,[z195,z0,z7,z4,z387,z6]),(0,[z0,z1,z710,z4,z5,z6]),(0,[z0,z1,z7,z4,z711,z37])],[(0,[z0,z1,z7,z4,z712,z6]),(0,[z0,z1,z7,z4,z713,z6]),(0,[z0,z7,z327,z4,z30,z6])],[(0,[z67,z0,z1,z7,z27,z5]),(0,[z0,z1,z714,z4,z5,z6]),(0,[z715,z0,z1,z4,z5,z6])],[(0,[z0,z1,z716,z4,z5,z6]),(0,[z0,z24,z1,z4,z5,z449]),(0,[z0,z20,z1,z169,z4,z6]),(0,[z692,z1,z7,z4,z274,z6]),(0,[z0,z1,z27,z5,z31,z6]),(0,[z87,z0,z1,z4,z350,z6]),(0,[z717,z0,z7,z4,z5,z6])],[(0,[z65,z1,z7,z21,z5,z6]),(0,[z0,z1,z7,z4,z718,z6]),(0,[z719,z0,z173,z4,z5,z6]),(0,[z0,z720,z1,z4,z5,z6]),(0,[z0,z1,z4,z5,z721,z6]),(0,[z722,z0,z1,z7,z5,z6]),(0,[z497,z1,z4,z5,z82,z6]),(0,[z0,z1,z7,z4,z723,z6]),(0,[z0,z1,z4,z5,z724,z6])],[(0,[z0,z1,z7,z4,z725,z6]),(0,[z0,z7,z4,z726,z5,z6]),(0,[z727,z0,z7,z4,z5,z6]),(0,[z65,z1,z4,z5,z31,z6]),(0,[z0,z4,z5,z31,z216,z6])],[(0,[z0,z1,z4,z5,z728,z6]),(0,[z0,z1,z4,z5,z31,z8]),(0,[z0,z1,z4,z361,z5,z31])]],
   [[(0,[z0,z1,z729,z4,z5,z6]),(0,[z0,z730,z1,z7,z4,z5]),(0,[z67,z0,z1,z7,z657,z5]),(0,[z195,z0,z319,z7,z4,z6]),(0,[z0,z731,z1,z7,z4,z5]),(0,[z0,z732,z1,z4,z5,z6])],[(0,[z65,z1,z7,z4,z5,z6]),(0,[z0,z1,z7,z4,z5,z733]),(0,[z734,z0,z1,z4,z5,z6]),(0,[z0,z162,z7,z4,z30,z6]),(0,[z0,z1,z7,z4,z5,z735]),(0,[z24,z1,z4,z5,z92,z66]),(0,[z0,z7,z4,z306,z216,z6])],[(0,[z0,z1,z4,z367,z5,z31])],[(0,[z0,z1,z736,z4,z5,z6]),(0,[z0,z1,z169,z4,z5,z6]),(0,[z0,z1,z7,z737,z5,z6]),(0,[z382,z0,z7,z4,z213,z6])],[(0,[z0,z1,z738,z4,z5,z6]),(0,[z14,z39,z7,z4,z214,z6]),(0,[z0,z1,z7,z739,z5,z6]),(0,[z93,z277,z1,z7,z4,z5]),(0,[z1,z7,z4,z5,z6,z740]),(0,[z0,z1,z741,z4,z5,z6]),(0,[z0,z1,z7,z4,z5,z548])],[(0,[z0,z1,z742,z4,z5,z6]),(0,[z0,z24,z1,z4,z37,z38]),(0,[z0,z743,z1,z4,z5,z6]),(0,[z0,z7,z744,z4,z5,z6])],[(0,[z0,z1,z7,z4,z745,z6]),(0,[z709,z39,z7,z4,z5,z6]),(0,[z0,z1,z7,z4,z5,z746]),(0,[z139,z286,z1,z21,z5,z6]),(0,[z53,z1,z7,z27,z5,z54]),(0,[z0,z1,z747,z4,z5,z6]),(0,[z748,z0,z1,z4,z5,z6])],[(0,[z0,z286,z1,z114,z4,z6]),(0,[z1,z7,z4,z5,z6,z749])]],
   [[(0,[z0,z1,z7,z164,z308,z6]),(0,[z76,z1,z7,z4,z409,z6]),(0,[z0,z1,z7,z750,z4,z6]),(0,[z0,z24,z1,z4,z5,z628]),(0,[z0,z1,z7,z182,z5,z66])],[(0,[z0,z7,z751,z4,z5,z6]),(0,[z0,z200,z7,z48,z60,z6])],[(0,[z0,z1,z4,z5,z752,z6]),(0,[z0,z1,z7,z114,z4,z6]),(0,[z0,z1,z7,z4,z753,z6]),(0,[z0,z1,z7,z4,z754,z6]),(0,[z0,z24,z1,z4,z5,z31]),(0,[z0,z755,z1,z4,z5,z6]),(0,[z0,z1,z756,z4,z5,z6])],[(0,[z0,z1,z192,z4,z5,z6]),(0,[z0,z34,z7,z4,z30,z6]),(0,[z0,z1,z7,z4,z757,z6]),(0,[z65,z0,z24,z1,z4,z5]),(0,[z0,z1,z7,z4,z6,z758]),(0,[z0,z759,z7,z4,z5,z6])],[(0,[z0,z1,z395,z164,z4,z6]),(0,[z76,z1,z7,z4,z760,z6]),(0,[z0,z615,z1,z4,z5,z31]),(0,[z195,z0,z1,z4,z85,z6])],[(0,[z160,z400,z1,z2,z4,z5]),(0,[z0,z24,z1,z4,z230,z5]),(0,[z761,z0,z1,z7,z4,z6]),(0,[z0,z1,z4,z5,z762,z6]),(0,[z0,z1,z4,z5,z763,z6]),(0,[z0,z1,z764,z4,z5,z6]),(0,[z172,z0,z1,z157,z5,z6]),(0,[z0,z1,z4,z398,z141,z6]),(0,[z0,z1,z765,z4,z5,z6])],[(0,[z0,z1,z766,z4,z5,z6]),(0,[z0,z1,z7,z4,z760,z6]),(0,[z0,z1,z7,z767,z5,z6]),(0,[z0,z117,z1,z244,z4,z5]),(0,[z28,z0,z475,z4,z5,z6]),(0,[z0,z1,z132,z4,z63,z6]),(0,[z0,z189,z1,z180,z4,z6]),(0,[z0,z1,z768,z4,z5,z6])],[(0,[z769,z0,z1,z4,z5,z6]),(0,[z133,z472,z1,z4,z5,z6])]],
   [[(0,[z0,z1,z770,z4,z5,z6]),(0,[z0,z1,z132,z365,z5,z6]),(0,[z147,z0,z171,z4,z5,z6]),(0,[z65,z1,z7,z190,z5,z66])],[(0,[z0,z771,z1,z7,z5,z6]),(0,[z58,z0,z1,z4,z444,z5]),(0,[z0,z7,z4,z5,z216,z6]),(0,[z0,z24,z1,z4,z5,z412])],[(0,[z0,z1,z4,z5,z217,z6]),(0,[z673,z0,z24,z1,z4,z5]),(0,[z0,z47,z122,z4,z5,z126]),(0,[z0,z772,z7,z4,z5,z6])],[(0,[z0,z1,z773,z4,z5,z6]),(0,[z0,z1,z7,z25,z4,z596])],[(0,[z0,z24,z774,z1,z4,z5]),(0,[z0,z518,z1,z132,z5,z6]),(0,[z0,z487,z3,z4,z5,z6]),(1,[z0,z7,z775,z5,z6]),(0,[z28,z0,z7,z167,z5,z6]),(0,[z0,z1,z7,z4,z776,z5]),(0,[z0,z24,z1,z4,z5,z107])],[(0,[z0,z7,z325,z114,z4,z6]),(0,[z239,z348,z1,z7,z4,z6]),(0,[z0,z777,z24,z4,z5,z6]),(0,[z0,z1,z4,z5,z778,z6]),(0,[z0,z1,z7,z25,z4,z711])],[(0,[z58,z779,z1,z4,z5,z6]),(0,[z0,z1,z780,z4,z5,z6]),(0,[z0,z1,z7,z781,z5,z6]),(0,[z0,z24,z782,z4,z5,z6]),(0,[z0,z263,z7,z267,z4,z6])],[(0,[z0,z19,z1,z4,z214,z6]),(0,[z783,z0,z1,z7,z4,z6]),(0,[z0,z1,z7,z784,z4,z6]),(0,[z0,z117,z1,z7,z27,z5]),(0,[z0,z1,z43,z5,z785,z6]),(0,[z786,z0,z7,z4,z5,z6])]],
   [[(0,[z0,z1,z7,z4,z60,z6]),(0,[z0,z1,z164,z4,z85,z6])],[(0,[z76,z1,z4,z77,z31,z6]),(0,[z93,z1,z244,z4,z5,z150])],[(0,[z0,z7,z48,z226,z5,z6]),(0,[z139,z20,z1,z7,z21,z6]),(0,[z787,z0,z1,z318,z4,z5]),(0,[z0,z1,z788,z4,z5,z6]),(0,[z239,z1,z4,z274,z31,z6]),(0,[z87,z0,z1,z4,z504,z6]),(0,[z0,z1,z789,z4,z5,z6])],[(0,[z0,z790,z7,z4,z5,z6]),(0,[z0,z7,z318,z325,z4,z5]),(0,[z1,z7,z4,z77,z760,z6]),(0,[z0,z12,z1,z4,z5,z6]),(0,[z24,z1,z4,z5,z6,z92]),(0,[z0,z1,z791,z4,z5,z6])],[(0,[z0,z224,z4,z5,z31,z6]),(0,[z0,z1,z792,z4,z5,z6]),(0,[z0,z793,z7,z4,z5,z6]),(0,[z0,z24,z1,z4,z5,z103])],[(0,[z0,z24,z1,z4,z5,z559]),(0,[z53,z1,z7,z4,z458,z5]),(0,[z794,z1,z7,z4,z5,z6]),(0,[z172,z0,z1,z337,z5,z6]),(0,[z0,z795,z7,z4,z5,z6]),(0,[z0,z1,z4,z306,z31,z6]),(0,[z65,z99,z1,z4,z5,z6])],[(0,[z0,z323,z1,z4,z5,z6]),(0,[z0,z263,z99,z4,z5,z6])],[(0,[z0,z224,z7,z4,z5,z6]),(0,[z0,z1,z796,z4,z5,z6]),(0,[z93,z149,z1,z4,z5,z150]),(0,[z35,z0,z1,z7,z5,z6]),(0,[z0,z797,z1,z4,z5,z6])]],
   [[(0,[z0,z1,z7,z4,z798,z6]),(0,[z0,z20,z7,z325,z4,z6]),(0,[z1,z7,z145,z27,z5,z6]),(0,[z761,z0,z1,z7,z27,z6]),(0,[z53,z385,z1,z4,z5,z54])],[(0,[z0,z1,z7,z4,z799,z6]),(0,[z0,z162,z7,z43,z30,z6]),(0,[z195,z0,z24,z1,z6,z250])],[(0,[z0,z263,z7,z4,z5,z6]),(0,[z0,z1,z800,z4,z5,z6]),(0,[z0,z1,z801,z4,z5,z6]),(0,[z0,z7,z4,z5,z802,z6])],[(0,[z0,z24,z1,z4,z155,z6]),(0,[z160,z0,z1,z4,z444,z5]),(0,[z291,z1,z2,z4,z5,z6]),(0,[z0,z803,z1,z4,z5,z6]),(0,[z0,z206,z1,z4,z5,z31])],[(0,[z0,z804,z1,z7,z4,z5]),(0,[z58,z0,z400,z1,z4,z5]),(0,[z0,z805,z1,z4,z5,z6]),(0,[z0,z806,z7,z4,z5,z6]),(0,[z101,z1,z145,z5,z31,z6]),(0,[z28,z0,z7,z29,z5,z6]),(0,[z0,z1,z7,z4,z807,z6]),(0,[z808,z0,z1,z7,z4,z5]),(0,[z0,z24,z1,z4,z5,z706]),(0,[z0,z1,z4,z5,z31,z809])],[(0,[z0,z1,z4,z5,z810,z6]),(0,[z719,z0,z1,z4,z5,z6]),(0,[z0,z1,z7,z4,z811,z6]),(0,[z0,z1,z7,z812,z4,z6]),(0,[z0,z1,z7,z4,z37,z38]),(0,[z0,z1,z7,z4,z711,z38])],[(0,[z0,z1,z813,z4,z5,z6]),(0,[z0,z709,z7,z4,z5,z6]),(0,[z0,z814,z1,z4,z5,z6]),(0,[z160,z468,z1,z2,z4,z5]),(0,[z0,z1,z4,z5,z815,z6]),(0,[z0,z1,z7,z4,z816,z6]),(0,[z0,z1,z817,z27,z5,z6]),(0,[z818,z0,z7,z4,z5,z6]),(0,[z0,z24,z1,z819,z5,z6])],[(0,[z0,z1,z4,z5,z820,z6]),(0,[z0,z1,z7,z4,z821,z6]),(0,[z65,z1,z7,z145,z5,z6]),(0,[z65,z24,z1,z4,z5,z66]),(0,[z0,z98,z1,z25,z4,z31])]],
   [[(0,[z160,z779,z1,z4,z5,z6]),(0,[z822,z0,z1,z4,z5,z6]),(0,[z93,z0,z385,z1,z4,z5])],[(0,[z382,z0,z24,z4,z5,z6]),(0,[z823,z1,z7,z4,z5,z6]),(0,[z67,z0,z24,z1,z96,z5])],[(0,[z0,z1,z7,z824,z5,z6]),(0,[z135,z147,z0,z4,z5,z6]),(0,[z0,z1,z475,z4,z60,z6]),(0,[z0,z1,z7,z4,z708,z5])],[(0,[z0,z192,z48,z4,z5,z6]),(0,[z486,z0,z200,z48,z5,z6]),(0,[z0,z1,z4,z5,z825,z6])],[(0,[z139,z24,z1,z21,z5,z6]),(0,[z0,z826,z1,z4,z5,z6]),(0,[z1,z7,z267,z4,z6,z92])],[(0,[z0,z1,z4,z5,z31,z6]),(0,[z0,z286,z1,z4,z5,z6]),(0,[z0,z24,z1,z114,z4,z6]),(0,[z0,z827,z7,z4,z5,z6]),(0,[z0,z828,z1,z4,z5,z6]),(0,[z0,z1,z4,z444,z5,z141]),(0,[z87,z0,z1,z4,z444,z5]),(0,[z0,z1,z7,z4,z829,z6]),(0,[z0,z24,z1,z4,z5,z44]),(0,[z67,z0,z323,z1,z96,z5])],[(0,[z446,z1,z2,z4,z5,z6]),(0,[z0,z830,z1,z4,z5,z6]),(0,[z0,z131,z1,z132,z213,z6]),(0,[z831,z0,z7,z4,z5,z6])],[(0,[z0,z1,z7,z4,z832,z6]),(0,[z139,z1,z7,z833,z5,z6]),(0,[z239,z109,z1,z4,z274,z6]),(0,[z0,z1,z7,z834,z5,z6]),(0,[z835,z0,z1,z4,z5,z6]),(0,[z79,z0,z7,z4,z80,z6]),(0,[z0,z162,z7,z4,z807,z6]),(0,[z0,z1,z7,z4,z836,z6]),(0,[z65,z1,z7,z190,z4,z5])]],
   [[(0,[z0,z837,z7,z4,z5,z6]),(0,[z269,z1,z7,z4,z77,z6]),(0,[z0,z1,z838,z4,z5,z6]),(0,[z0,z24,z1,z43,z5,z6]),(0,[z0,z839,z1,z4,z5,z6]),(0,[z0,z1,z7,z4,z5,z840]),(0,[z0,z841,z1,z4,z5,z6]),(0,[z0,z323,z1,z4,z96,z5])],[(0,[z1,z7,z4,z842,z5,z6]),(0,[z0,z843,z7,z4,z5,z6]),(0,[z0,z1,z4,z829,z141,z6]),(0,[z0,z263,z7,z190,z5,z66])],[(0,[z0,z1,z4,z306,z153,z6])],[(0,[z237,z15,z7,z4,z5,z6]),(0,[z0,z1,z7,z844,z4,z6]),(0,[z0,z263,z7,z4,z306,z6])],[(0,[z147,z0,z404,z4,z5,z6]),(0,[z0,z1,z4,z5,z845,z6]),(0,[z0,z447,z1,z4,z141,z6]),(0,[z0,z793,z24,z4,z5,z6])],[(0,[z0,z1,z846,z4,z5,z6]),(0,[z135,z0,z314,z4,z5,z6]),(0,[z0,z1,z7,z4,z847,z6])],[(0,[z0,z1,z848,z4,z5,z6]),(0,[z0,z1,z7,z4,z849,z6]),(0,[z195,z0,z1,z395,z4,z6]),(0,[z0,z1,z7,z190,z708,z5])],[(0,[z0,z319,z4,z5,z31,z6]),(0,[z239,z1,z7,z4,z760,z6]),(0,[z0,z1,z4,z5,z850,z6]),(0,[z53,z0,z24,z1,z4,z5]),(0,[z195,z0,z1,z7,z696,z6]),(0,[z0,z851,z1,z4,z5,z6])]],
   [[(0,[z852,z1,z7,z4,z5,z6]),(0,[z0,z24,z1,z4,z853,z6]),(0,[z1,z7,z190,z5,z92,z66])],[(0,[z0,z24,z1,z4,z148,z6]),(0,[z0,z1,z854,z4,z5,z6]),(0,[z0,z17,z24,z4,z5,z18]),(0,[z0,z117,z1,z4,z5,z31]),(0,[z195,z0,z1,z7,z6,z758])],[(0,[z0,z319,z7,z4,z5,z6]),(0,[z0,z855,z7,z4,z5,z6]),(0,[z0,z856,z7,z4,z5,z6]),(0,[z0,z857,z7,z4,z5,z6]),(0,[z0,z1,z122,z4,z5,z6]),(0,[z858,z1,z7,z4,z5,z6]),(0,[z0,z1,z859,z4,z5,z6]),(0,[z0,z347,z4,z5,z31,z6]),(0,[z0,z131,z1,z132,z444,z5])],[(0,[z0,z1,z860,z4,z5,z6]),(0,[z65,z1,z7,z27,z5,z6]),(0,[z53,z0,z323,z1,z4,z5]),(0,[z209,z0,z1,z4,z141,z6])],[(0,[z0,z400,z1,z4,z5,z141]),(0,[z0,z861,z1,z4,z5,z6]),(0,[z0,z617,z7,z4,z30,z6]),(0,[z0,z7,z4,z807,z5,z6]),(0,[z0,z131,z1,z132,z5,z6]),(0,[z0,z24,z1,z4,z63,z6]),(0,[z0,z95,z1,z4,z81,z6]),(0,[z0,z1,z267,z4,z153,z6])],[(0,[z0,z1,z7,z862,z4,z6]),(0,[z0,z863,z7,z4,z5,z6]),(0,[z0,z1,z4,z213,z31,z6])],[(0,[z0,z864,z1,z4,z5,z6]),(0,[z0,z1,z7,z865,z4,z6]),(0,[z0,z866,z1,z4,z5,z6]),(0,[z0,z1,z7,z4,z867,z6]),(0,[z0,z868,z1,z4,z5,z6]),(0,[z0,z51,z7,z4,z80,z6]),(0,[z0,z1,z7,z708,z5,z66])],[(0,[z0,z7,z869,z4,z5,z6]),(0,[z0,z24,z1,z4,z5,z113]),(0,[z0,z1,z7,z4,z870,z6]),(0,[z0,z17,z312,z4,z5,z18]),(0,[z0,z1,z7,z190,z267,z66])]],
   [[(0,[z871,z0,z1,z7,z4,z6]),(0,[z0,z1,z7,z872,z5,z6]),(0,[z0,z1,z4,z5,z873,z6]),(0,[z0,z99,z1,z267,z4,z6])],[(0,[z0,z24,z1,z4,z5,z355])],[(0,[z0,z1,z7,z874,z5,z6]),(0,[z57,z24,z15,z4,z5,z6]),(0,[z0,z1,z4,z5,z875,z6]),(0,[z0,z1,z4,z5,z153,z6])],[(0,[z0,z1,z7,z4,z155,z6]),(0,[z0,z1,z192,z4,z214,z6]),(0,[z0,z876,z7,z4,z5,z6]),(0,[z195,z0,z1,z7,z49,z6]),(0,[z0,z24,z1,z501,z96,z5])],[(0,[z57,z7,z4,z519,z5,z6]),(0,[z1,z7,z4,z760,z5,z6]),(0,[z0,z1,z4,z5,z6,z877])],[(0,[z0,z1,z7,z4,z5,z878]),(0,[z442,z0,z3,z4,z5,z6]),(0,[z0,z549,z3,z4,z5,z6]),(0,[z0,z1,z7,z879,z5,z6])],[(0,[z28,z0,z7,z307,z5,z6]),(0,[z0,z1,z7,z819,z5,z6]),(0,[z0,z1,z7,z880,z4,z6]),(0,[z239,z1,z395,z4,z274,z6]),(0,[z0,z1,z881,z4,z5,z6]),(0,[z1,z7,z4,z5,z150,z749]),(0,[z195,z0,z1,z7,z60,z6]),(0,[z0,z162,z419,z4,z30,z6]),(0,[z0,z99,z4,z5,z216,z6])],[(0,[z0,z1,z882,z4,z5,z6]),(0,[z0,z1,z318,z4,z5,z31]),(0,[z0,z883,z1,z4,z5,z6]),(0,[z0,z884,z1,z4,z5,z6]),(0,[z0,z24,z1,z267,z4,z6])]],
   [[(0,[z0,z15,z7,z4,z155,z6]),(0,[z0,z885,z1,z4,z5,z6]),(0,[z0,z1,z4,z5,z886,z6]),(0,[z0,z47,z4,z5,z31,z126])],[(0,[z344,z59,z1,z4,z5,z6]),(0,[z239,z128,z7,z4,z274,z6]),(0,[z79,z0,z7,z4,z207,z6]),(0,[z0,z1,z4,z5,z887,z6]),(0,[z0,z7,z4,z5,z888,z6])],[(0,[z53,z0,z24,z1,z27,z5]),(0,[z0,z1,z4,z5,z889,z6]),(0,[z0,z200,z7,z48,z148,z6]),(1,[z0,z1,z4,z5,z809]),(0,[z0,z24,z1,z4,z5,z809]),(0,[z379,z32,z0,z4,z5,z6])],[(0,[z0,z1,z7,z4,z890,z6]),(0,[z0,z417,z7,z4,z30,z6]),(0,[z93,z1,z7,z4,z5,z749]),(0,[z891,z1,z7,z4,z5,z6]),(0,[z382,z0,z131,z132,z5,z6])],[(0,[z0,z892,z1,z7,z4,z5]),(0,[z0,z468,z24,z1,z4,z5]),(0,[z139,z1,z7,z21,z5,z6]),(0,[z0,z893,z1,z4,z5,z6]),(0,[z0,z99,z1,z4,z5,z6]),(0,[z0,z24,z1,z4,z5,z705]),(0,[z0,z1,z4,z5,z894,z6]),(0,[z0,z1,z4,z5,z809,z50]),(0,[z0,z282,z1,z4,z37,z38])],[(0,[z0,z1,z7,z4,z895,z6]),(0,[z0,z896,z1,z7,z4,z5]),(0,[z0,z1,z4,z88,z829,z6]),(0,[z0,z24,z4,z5,z216,z6])],[(0,[z0,z1,z7,z318,z114,z4]),(0,[z0,z397,z1,z4,z5,z31]),(0,[z486,z0,z1,z4,z60,z6]),(0,[z0,z7,z267,z4,z216,z6])],[(0,[z897,z0,z7,z4,z5,z6]),(0,[z0,z20,z24,z1,z4,z6]),(0,[z53,z24,z472,z1,z4,z5]),(0,[z188,z0,z1,z4,z5,z6]),(0,[z0,z1,z4,z5,z809,z6]),(0,[z0,z7,z4,z5,z898,z6])]],
   [[(1,[z1,z7,z4,z5,z749]),(0,[z28,z0,z29,z5,z31,z6]),(0,[z0,z1,z7,z43,z5,z6]),(0,[z0,z7,z48,z4,z60,z6]),(1,[z0,z1,z4,z829,z6]),(0,[z0,z24,z1,z4,z5,z778]),(0,[z0,z24,z263,z4,z5,z6])],[(0,[z28,z0,z192,z4,z5,z6]),(0,[z0,z899,z1,z7,z4,z5]),(0,[z497,z0,z24,z1,z4,z5]),(0,[z0,z1,z4,z5,z900,z6]),(0,[z0,z128,z395,z4,z5,z6]),(0,[z0,z7,z4,z534,z30,z6]),(0,[z379,z0,z4,z5,z31,z6])],[(0,[z0,z1,z7,z4,z901,z6]),(0,[z0,z1,z7,z833,z5,z6]),(0,[z0,z24,z1,z21,z5,z66]),(0,[z0,z24,z128,z4,z5,z6]),(0,[z0,z1,z4,z5,z902,z6]),(0,[z93,z0,z774,z1,z4,z5]),(0,[z0,z1,z4,z5,z6,z903]),(0,[z0,z904,z7,z4,z5,z6]),(0,[z0,z1,z4,z233,z444,z5]),(0,[z0,z1,z4,z5,z905,z6])],[(0,[z0,z24,z1,z4,z5,z6]),(0,[z639,z59,z1,z4,z5,z6]),(0,[z906,z0,z1,z4,z5,z6]),(0,[z0,z1,z4,z5,z907,z6]),(0,[z0,z1,z4,z60,z31,z6])],[(0,[z1,z7,z4,z5,z749,z54]),(0,[z379,z0,z7,z4,z5,z6]),(0,[z0,z1,z7,z775,z5,z6]),(0,[z0,z1,z7,z4,z5,z908])],[(0,[z65,z1,z7,z4,z306,z6])],[(0,[z67,z0,z1,z7,z318,z5]),(0,[z0,z7,z4,z5,z387,z6]),(0,[z0,z24,z1,z4,z5,z202])],[(0,[z139,z7,z325,z21,z5,z6]),(0,[z0,z24,z1,z4,z5,z300])]],
   [[(0,[z0,z1,z909,z4,z5,z6]),(0,[z0,z910,z1,z4,z5,z6]),(0,[z709,z1,z7,z4,z5,z6]),(0,[z0,z911,z7,z4,z5,z6]),(0,[z0,z1,z912,z318,z4,z5]),(0,[z0,z24,z1,z4,z5,z210]),(0,[z0,z1,z7,z4,z853,z6]),(0,[z135,z719,z0,z4,z5,z6]),(0,[z0,z1,z913,z4,z5,z6])],[(0,[z0,z1,z7,z4,z914,z5]),(0,[z0,z915,z7,z4,z5,z6]),(0,[z0,z228,z1,z7,z4,z5]),(0,[z0,z1,z7,z4,z148,z6]),(0,[z0,z1,z916,z4,z5,z6]),(0,[z0,z917,z7,z4,z5,z6])],[(0,[z0,z918,z7,z4,z5,z6])],[(0,[z919,z0,z1,z7,z5,z6]),(0,[z0,z109,z319,z4,z5,z6]),(0,[z0,z1,z920,z4,z5,z6]),(0,[z0,z1,z4,z5,z778,z66]),(0,[z446,z1,z4,z5,z204,z6]),(0,[z0,z7,z4,z5,z921,z6]),(0,[z0,z99,z1,z190,z5,z66])],[(0,[z0,z1,z7,z4,z5,z922]),(0,[z0,z1,z923,z4,z5,z6]),(0,[z0,z1,z7,z4,z63,z6]),(0,[z0,z24,z1,z4,z924,z6])],[(0,[z195,z0,z1,z7,z6,z154]),(0,[z0,z1,z4,z5,z925,z6])],[(0,[z926,z0,z7,z4,z5,z6]),(0,[z135,z0,z4,z5,z6,z281]),(0,[z28,z0,z7,z4,z60,z6]),(0,[z0,z1,z7,z4,z5,z927]),(0,[z0,z928,z1,z4,z5,z6]),(0,[z0,z1,z7,z4,z929,z6]),(0,[z67,z0,z1,z453,z96,z5])],[(0,[z53,z1,z7,z396,z4,z5]),(1,[z65,z24,z1,z4,z5])]],
   [[(0,[z7,z4,z5,z216,z6,z92])],[(0,[z0,z24,z1,z4,z5,z669]),(0,[z0,z169,z325,z4,z5,z6])],[(0,[z0,z930,z1,z7,z4,z6]),(0,[z1,z7,z4,z5,z150,z525]),(0,[z822,z0,z1,z27,z5,z6]),(0,[z0,z931,z1,z4,z5,z6]),(0,[z0,z200,z7,z5,z387,z6]),(0,[z172,z0,z1,z501,z5,z6]),(0,[z0,z24,z1,z190,z5,z66]),(0,[z0,z932,z1,z4,z5,z6])],[(0,[z93,z326,z1,z7,z4,z5]),(0,[z65,z24,z1,z7,z4,z5]),(0,[z211,z0,z4,z5,z6,z281]),(0,[z32,z0,z4,z5,z387,z6])],[(0,[z14,z39,z192,z4,z5,z6]),(0,[z0,z1,z7,z4,z5,z933]),(0,[z719,z0,z3,z4,z5,z6]),(0,[z0,z1,z7,z4,z934,z6]),(0,[z0,z24,z1,z4,z5,z247]),(0,[z0,z200,z7,z48,z5,z6]),(0,[z0,z24,z1,z4,z306,z6]),(0,[z0,z323,z1,z4,z5,z66])],[(0,[z0,z935,z7,z4,z5,z6]),(0,[z28,z0,z356,z7,z5,z6]),(0,[z0,z1,z4,z5,z422,z6]),(0,[z0,z24,z1,z4,z96,z5])],[(0,[z0,z1,z4,z5,z936,z6]),(0,[z0,z937,z7,z4,z5,z6]),(0,[z0,z1,z938,z4,z5,z6]),(0,[z0,z24,z939,z4,z5,z6])],[(0,[z0,z1,z4,z5,z940,z6]),(0,[z0,z1,z7,z267,z4,z6]),(0,[z0,z1,z941,z4,z5,z6])]],
   [[(0,[z0,z942,z1,z7,z4,z6])],[(0,[z160,z604,z1,z4,z5,z6]),(0,[z139,z1,z7,z114,z21,z6]),(0,[z0,z347,z7,z4,z63,z6])],[(0,[z0,z1,z943,z4,z5,z6]),(0,[z0,z779,z1,z4,z5,z6]),(0,[z53,z67,z1,z7,z145,z5]),(0,[z0,z7,z4,z5,z944,z6]),(0,[z945,z1,z7,z4,z5,z6]),(0,[z0,z1,z7,z4,z5,z809]),(0,[z0,z1,z267,z4,z31,z6])],[(0,[z0,z1,z169,z318,z4,z5]),(0,[z0,z1,z946,z4,z5,z6]),(0,[z53,z1,z4,z5,z217,z54]),(0,[z0,z1,z7,z4,z947,z5]),(0,[z0,z1,z4,z157,z444,z5]),(0,[z67,z0,z1,z96,z5,z31]),(0,[z0,z98,z1,z7,z4,z711])],[(0,[z0,z1,z7,z948,z5,z6]),(0,[z0,z1,z618,z4,z141,z6]),(0,[z0,z4,z5,z387,z31,z6]),(0,[z722,z0,z1,z5,z31,z6])],[(0,[z0,z224,z228,z7,z4,z5]),(0,[z0,z173,z3,z4,z5,z6]),(0,[z0,z330,z3,z4,z5,z6]),(0,[z172,z0,z1,z4,z63,z6])],[(0,[z0,z1,z394,z5,z31,z6]),(0,[z0,z1,z949,z4,z5,z6]),(0,[z0,z47,z7,z4,z5,z908])],[(0,[z0,z1,z7,z4,z5,z950]),(0,[z0,z1,z453,z4,z5,z6])]],
   [[(0,[z0,z1,z7,z951,z5,z6]),(0,[z1,z7,z318,z145,z4,z5]),(0,[z0,z1,z952,z4,z5,z6]),(0,[z0,z24,z1,z545,z4,z5]),(0,[z953,z1,z7,z4,z5,z6]),(0,[z28,z0,z7,z5,z387,z6])],[(0,[z0,z1,z954,z4,z5,z6]),(0,[z0,z955,z7,z4,z5,z6]),(0,[z0,z939,z7,z4,z5,z6]),(0,[z0,z518,z7,z48,z5,z6]),(0,[z0,z200,z48,z5,z31,z6]),(0,[z0,z956,z1,z4,z5,z6]),(0,[z0,z24,z1,z4,z565,z5])],[(0,[z0,z957,z7,z4,z5,z6]),(0,[z147,z0,z1,z4,z444,z5]),(0,[z0,z1,z4,z5,z958,z6]),(0,[z0,z1,z959,z4,z5,z6]),(0,[z0,z960,z1,z4,z5,z6]),(0,[z0,z17,z12,z4,z5,z18]),(0,[z1,z7,z4,z5,z6,z961]),(0,[z0,z1,z4,z5,z962,z6])],[(0,[z0,z1,z7,z4,z5,z6]),(0,[z0,z963,z7,z4,z5,z6]),(0,[z0,z1,z964,z5,z31,z6])],[(0,[z0,z965,z1,z4,z5,z6]),(0,[z0,z24,z1,z4,z966,z6])],[(0,[z139,z228,z1,z7,z21,z5]),(0,[z0,z347,z132,z4,z5,z6])],[(0,[z0,z967,z1,z7,z4,z5]),(0,[z139,z1,z21,z5,z31,z6]),(0,[z0,z1,z7,z4,z5,z968]),(0,[z0,z200,z475,z48,z5,z6]),(0,[z0,z1,z7,z4,z5,z969]),(0,[z0,z24,z1,z4,z5,z457])],[(0,[z0,z20,z224,z7,z4,z6]),(0,[z0,z494,z1,z4,z141,z6]),(0,[z0,z1,z7,z4,z5,z970]),(0,[z0,z95,z1,z4,z141,z6])]],
   [[(0,[z14,z152,z7,z4,z5,z6]),(0,[z0,z1,z4,z5,z31,z380]),(0,[z0,z224,z286,z4,z5,z6]),(0,[z0,z1,z971,z4,z5,z6]),(0,[z0,z972,z1,z4,z5,z6]),(0,[z0,z7,z4,z5,z908,z6]),(0,[z0,z24,z843,z4,z5,z6])],[(0,[z14,z19,z39,z4,z5,z6]),(0,[z0,z1,z7,z4,z973,z6]),(0,[z160,z0,z400,z1,z4,z5]),(0,[z0,z974,z1,z4,z5,z6]),(0,[z0,z7,z4,z5,z908,z126]),(0,[z0,z95,z1,z4,z829,z6]),(0,[z0,z1,z4,z829,z5,z6]),(0,[z0,z117,z1,z4,z5,z809])],[(0,[z0,z1,z975,z4,z5,z6]),(0,[z976,z0,z1,z4,z5,z6]),(0,[z0,z224,z24,z4,z5,z6]),(0,[z0,z977,z7,z4,z5,z6]),(0,[z0,z591,z3,z4,z5,z6]),(0,[z0,z24,z978,z4,z5,z6])],[(0,[z0,z7,z48,z4,z155,z6]),(0,[z0,z228,z7,z325,z4,z5]),(0,[z0,z979,z1,z4,z5,z6]),(0,[z0,z24,z1,z134,z4,z5]),(0,[z0,z774,z1,z4,z5,z6]),(0,[z0,z980,z1,z4,z5,z6]),(0,[z0,z1,z7,z981,z4,z6]),(0,[z982,z1,z7,z4,z5,z6])],[(0,[z0,z1,z7,z4,z924,z6]),(0,[z0,z24,z1,z145,z5,z66])],[(0,[z147,z0,z354,z4,z5,z6]),(0,[z0,z24,z1,z394,z5,z6]),(0,[z0,z983,z1,z4,z5,z6]),(0,[z67,z0,z1,z7,z708,z5])],[(0,[z0,z1,z984,z4,z5,z6]),(0,[z0,z7,z325,z4,z5,z6]),(0,[z0,z1,z985,z4,z5,z6]),(0,[z986,z0,z1,z4,z5,z6]),(0,[z0,z1,z987,z4,z5,z6]),(0,[z0,z988,z1,z4,z5,z6])],[(0,[z719,z0,z7,z4,z5,z6]),(0,[z28,z0,z24,z29,z5,z6]),(0,[z0,z1,z989,z4,z5,z6]),(0,[z0,z1,z4,z668,z5,z31])]],
   [[(0,[z0,z1,z7,z4,z990,z6]),(0,[z0,z384,z1,z4,z141,z6]),(0,[z101,z24,z1,z145,z5,z6]),(1,[z1,z7,z4,z760,z6]),(0,[z53,z344,z24,z1,z4,z5]),(0,[z0,z347,z7,z4,z5,z6]),(0,[z991,z1,z7,z4,z5,z6])],[(0,[z0,z1,z7,z4,z5,z992]),(0,[z0,z993,z1,z7,z4,z5]),(1,[z1,z7,z833,z5,z6]),(0,[z0,z1,z4,z5,z994,z6]),(0,[z53,z472,z1,z7,z4,z5]),(0,[z0,z1,z4,z5,z995,z6]),(0,[z996,z0,z1,z4,z5,z6])],[(0,[z597,z1,z7,z145,z5,z6]),(0,[z0,z24,z1,z4,z5,z317]),(0,[z1,z7,z4,z5,z6,z997]),(0,[z0,z1,z4,z444,z5,z31]),(0,[z0,z1,z7,z190,z5,z66])],[(0,[z87,z0,z400,z1,z4,z5]),(0,[z0,z1,z4,z5,z998,z6]),(0,[z0,z7,z999,z4,z5,z6]),(0,[z0,z1,z4,z5,z410,z6]),(0,[z0,z475,z48,z4,z5,z6]),(0,[z195,z0,z1,z31,z6,z250])],[(0,[z0,z1,z4,z1000,z5,z6]),(0,[z79,z0,z4,z80,z31,z6]),(0,[z0,z131,z1,z4,z444,z5]),(0,[z0,z1,z7,z4,z306,z6]),(0,[z0,z4,z5,z153,z216,z6])],[(0,[z0,z1,z475,z4,z5,z6]),(0,[z0,z1001,z1,z4,z5,z6]),(0,[z1002,z0,z1,z4,z5,z6])],[(0,[z14,z39,z4,z5,z31,z6]),(0,[z0,z1,z1003,z4,z5,z6]),(0,[z0,z1,z1004,z4,z5,z6]),(0,[z53,z1,z4,z5,z31,z54]),(0,[z0,z1,z1005,z4,z5,z6]),(0,[z0,z1,z1006,z4,z5,z6])],[(0,[z0,z224,z7,z318,z4,z5]),(0,[z0,z1007,z1,z7,z4,z5]),(0,[z0,z319,z7,z164,z4,z6]),(0,[z1008,z0,z1,z7,z5,z6]),(0,[z0,z1,z1009,z4,z5,z6])]],
   [[(0,[z0,z7,z48,z43,z5,z6]),(0,[z0,z24,z1,z4,z213,z6]),(0,[z0,z1,z498,z4,z88,z6])],[(0,[z28,z0,z7,z4,z155,z6]),(0,[z0,z1010,z7,z4,z5,z6]),(0,[z53,z0,z24,z1,z394,z5]),(0,[z1011,z0,z1,z4,z5,z6]),(0,[z0,z24,z1,z127,z96,z5]),(0,[z424,z0,z24,z1,z4,z5])],[(0,[z139,z1,z7,z27,z5,z6]),(0,[z0,z228,z1,z1004,z4,z5]),(0,[z0,z1,z1012,z4,z5,z6]),(0,[z79,z0,z24,z4,z80,z6]),(0,[z0,z1,z1013,z4,z5,z6]),(0,[z0,z1014,z7,z4,z5,z6])],[(0,[z0,z24,z1,z4,z214,z6]),(0,[z0,z1,z7,z1015,z5,z6])],[(0,[z1016,z0,z7,z4,z5,z6]),(0,[z0,z7,z48,z775,z5,z6]),(0,[z0,z1,z4,z5,z1017,z6]),(1,[z0,z1,z7,z4,z711])],[(0,[z0,z1,z7,z4,z1018,z5]),(0,[z0,z1,z7,z4,z1019,z6]),(0,[z0,z1,z1020,z4,z5,z6]),(0,[z0,z24,z1,z27,z5,z6]),(0,[z147,z719,z0,z4,z5,z6]),(0,[z446,z0,z24,z1,z4,z5]),(0,[z0,z24,z1,z267,z4,z66]),(0,[z195,z0,z1,z7,z6,z250])],[(0,[z58,z1,z4,z280,z5,z6]),(0,[z0,z228,z1,z4,z5,z31]),(0,[z35,z0,z1,z5,z31,z6]),(0,[z0,z1,z43,z5,z31,z6]),(0,[z0,z47,z7,z4,z5,z126]),(0,[z0,z1,z1021,z5,z31,z6])],[(0,[z692,z39,z7,z4,z5,z6]),(0,[z0,z1022,z1,z4,z5,z6])]],
   [[(0,[z0,z20,z286,z1,z4,z6]),(0,[z1023,z1,z7,z4,z5,z6]),(0,[z0,z24,z1,z1024,z5,z6])],[(0,[z0,z1,z4,z5,z1025,z6]),(0,[z0,z619,z7,z4,z30,z6]),(0,[z99,z1,z4,z5,z6,z92])],[(0,[z0,z1026,z1,z4,z5,z6]),(0,[z58,z1,z4,z5,z82,z6]),(0,[z0,z1,z7,z4,z5,z1027]),(0,[z0,z7,z4,z5,z1028,z6]),(0,[z0,z1,z1029,z4,z5,z6]),(0,[z0,z1,z1030,z4,z5,z6]),(0,[z0,z24,z4,z5,z387,z6]),(0,[z65,z117,z1,z7,z4,z5]),(0,[z0,z1,z1031,z4,z5,z6])],[(0,[z0,z1,z4,z214,z31,z6]),(0,[z0,z22,z7,z4,z30,z6]),(0,[z0,z1,z7,z4,z5,z1032]),(0,[z0,z1,z4,z5,z31,z46]),(0,[z479,z0,z1,z4,z413,z6]),(0,[z0,z24,z4,z5,z216,z66]),(0,[z0,z24,z1,z4,z5,z50]),(0,[z0,z1,z7,z190,z306,z66])],[(0,[z0,z1,z4,z155,z31,z6]),(0,[z0,z286,z325,z4,z5,z6]),(0,[z0,z7,z4,z5,z1033,z6]),(0,[z0,z1,z7,z865,z27,z6]),(0,[z0,z24,z1,z4,z5,z532]),(0,[z0,z1,z7,z4,z966,z6]),(0,[z0,z24,z1,z4,z444,z5]),(0,[z0,z1,z4,z222,z6,z465])],[(0,[z0,z1034,z1,z4,z5,z6]),(0,[z0,z286,z1,z318,z4,z5]),(0,[z0,z7,z4,z5,z18,z908]),(0,[z0,z1,z7,z1021,z5,z6]),(0,[z67,z0,z1,z7,z96,z5])],[(0,[z0,z1,z7,z1035,z5,z6]),(0,[z0,z7,z4,z5,z1036,z6]),(0,[z0,z24,z1,z4,z5,z360]),(0,[z28,z0,z7,z43,z5,z6]),(0,[z0,z24,z1,z4,z170,z5]),(0,[z0,z24,z263,z4,z5,z66])],[(0,[z0,z1,z7,z4,z711,z6])]],
   [[(0,[z0,z1037,z1,z4,z5,z6]),(1,[z709,z7,z4,z5,z6]),(0,[z58,z59,z1,z4,z5,z6]),(0,[z779,z1,z2,z4,z5,z6]),(0,[z0,z1038,z1,z4,z5,z6]),(0,[z53,z24,z1,z145,z4,z5]),(0,[z0,z319,z7,z4,z274,z6]),(0,[z0,z1,z4,z5,z31,z469]),(0,[z0,z24,z1,z4,z550,z5])],[(0,[z0,z1,z4,z5,z1039,z6]),(0,[z0,z1,z7,z4,z5,z1040]),(0,[z0,z1,z3,z4,z444,z5]),(0,[z0,z1041,z7,z4,z5,z6]),(0,[z0,z24,z1,z4,z5,z66]),(0,[z402,z0,z1,z233,z5,z6])],[(0,[z0,z1042,z1,z4,z5,z6]),(0,[z0,z1043,z1,z4,z5,z6]),(0,[z0,z24,z1,z4,z5,z542]),(0,[z0,z228,z1,z169,z4,z5]),(0,[z0,z1,z1044,z4,z5,z6]),(0,[z0,z282,z1,z4,z5,z6]),(0,[z65,z67,z1,z7,z4,z5])],[(0,[z0,z24,z1,z4,z5,z153]),(0,[z0,z98,z1,z7,z25,z4])],[(0,[z14,z39,z7,z4,z155,z6]),(0,[z0,z1,z4,z1045,z5,z6]),(0,[z0,z1046,z1,z7,z4,z6]),(0,[z101,z1,z7,z833,z5,z6])],[(0,[z0,z1,z7,z4,z5,z1047]),(0,[z0,z1,z244,z4,z5,z6]),(0,[z0,z1,z7,z394,z5,z6]),(0,[z0,z1,z7,z1048,z5,z6]),(0,[z1049,z0,z1,z7,z5,z6]),(0,[z0,z1050,z7,z4,z5,z6])],[(0,[z0,z1,z7,z4,z1051,z6]),(0,[z0,z47,z4,z5,z410,z126])],[(0,[z0,z1,z7,z4,z5,z1052]),(0,[z0,z400,z1,z7,z4,z5]),(0,[z0,z20,z1,z4,z31,z6]),(0,[z0,z1,z4,z5,z1053,z6]),(0,[z65,z7,z4,z5,z216,z6])]],
   [[(0,[z101,z1,z7,z145,z5,z6]),(0,[z0,z24,z1,z4,z5,z688]),(0,[z1054,z1,z7,z4,z5,z6]),(0,[z0,z99,z1,z4,z306,z6])],[(0,[z0,z1055,z1,z7,z4,z5]),(0,[z0,z24,z1,z4,z432,z5]),(1,[z0,z7,z4,z807,z6])],[(0,[z1056,z0,z1,z4,z5,z6]),(0,[z57,z709,z7,z4,z5,z6]),(0,[z59,z779,z1,z4,z5,z6]),(0,[z1,z7,z4,z760,z274,z6])],[(0,[z1057,z0,z1,z7,z5,z6]),(0,[z0,z149,z1,z4,z5,z6]),(0,[z0,z1,z4,z5,z1058,z6])],[(0,[z0,z681,z24,z1,z4,z5]),(0,[z0,z1059,z7,z4,z5,z6])],[(0,[z0,z1,z7,z4,z1060,z6]),(0,[z0,z1,z1061,z4,z5,z6]),(0,[z0,z1,z4,z5,z1062,z6]),(0,[z1,z4,z5,z153,z6,z92])],[(0,[z0,z131,z347,z132,z5,z6]),(0,[z379,z0,z4,z5,z85,z6])],[(0,[z0,z1,z7,z1063,z5,z6]),(0,[z0,z24,z1,z4,z5,z405]),(0,[z0,z24,z400,z1,z4,z5]),(0,[z93,z0,z24,z1,z4,z5]),(0,[z0,z1,z132,z1064,z5,z6]),(0,[z0,z1,z7,z5,z6,z758])]],
   [[(0,[z0,z1,z7,z4,z1065,z6]),(0,[z0,z1,z1066,z4,z5,z6]),(0,[z0,z1,z7,z4,z213,z6]),(0,[z0,z1,z190,z5,z153,z66])],[(0,[z0,z1,z7,z4,z1067,z5]),(0,[z0,z7,z1068,z4,z5,z6]),(0,[z0,z570,z7,z4,z80,z6]),(0,[z486,z0,z1,z4,z5,z6]),(0,[z0,z248,z24,z1,z4,z5]),(0,[z1011,z0,z1,z43,z5,z6]),(0,[z0,z378,z1,z4,z5,z31]),(0,[z0,z1,z7,z127,z96,z5]),(0,[z0,z7,z164,z4,z387,z6]),(0,[z0,z1,z4,z1069,z5,z6])],[(0,[z0,z1,z1070,z4,z5,z6]),(0,[z779,z1,z7,z4,z5,z6]),(0,[z0,z20,z228,z1,z7,z4]),(0,[z0,z131,z1,z127,z5,z6]),(0,[z0,z24,z1,z4,z306,z66]),(0,[z0,z1,z4,z5,z1071,z6])],[(0,[z0,z1,z7,z4,z214,z6]),(0,[z93,z0,z323,z1,z4,z5])],[(0,[z0,z1,z7,z4,z1072,z6]),(0,[z93,z1,z7,z4,z5,z150]),(0,[z53,z24,z1,z4,z5,z54]),(0,[z0,z3,z345,z4,z5,z6])],[(0,[z0,z1,z4,z5,z1073,z6]),(0,[z0,z1,z7,z1074,z4,z6]),(0,[z0,z1,z7,z27,z5,z6]),(0,[z0,z1075,z1,z4,z5,z6]),(1,[z0,z1,z7,z708,z5])],[(0,[z0,z228,z1076,z1,z4,z5]),(0,[z0,z1077,z1,z7,z4,z5]),(0,[z0,z1,z475,z4,z148,z6]),(0,[z0,z1,z7,z164,z363,z6])],[(0,[z0,z19,z1,z4,z155,z6]),(0,[z0,z24,z1,z4,z1078,z6]),(0,[z379,z0,z24,z4,z5,z6])]],
   [[(0,[z0,z1,z7,z4,z1079,z6]),(0,[z0,z1,z7,z1024,z5,z6]),(0,[z0,z7,z775,z29,z5,z6]),(0,[z0,z1,z4,z37,z31,z38]),(0,[z65,z263,z7,z4,z5,z6])],[],[(0,[z1080,z0,z1,z7,z4,z6]),(0,[z0,z1,z7,z1081,z4,z6]),(0,[z787,z0,z1,z4,z5,z6]),(0,[z0,z1,z114,z4,z31,z6]),(0,[z0,z7,z4,z5,z1082,z6]),(0,[z79,z0,z7,z4,z807,z6]),(0,[z0,z1,z7,z1064,z5,z6]),(0,[z402,z0,z1,z157,z5,z6]),(0,[z0,z7,z4,z5,z1083,z6]),(0,[z0,z1,z4,z5,z6,z1084]),(0,[z0,z1085,z1,z4,z5,z6]),(0,[z0,z1,z7,z6,z758,z250]),(0,[z263,z7,z4,z5,z6,z92])],[(0,[z0,z1086,z1,z4,z5,z6]),(0,[z0,z1,z4,z5,z1087,z6]),(0,[z0,z1,z7,z4,z5,z1088]),(0,[z0,z1089,z1,z4,z5,z6]),(0,[z0,z1,z7,z5,z1090,z6]),(0,[z0,z7,z48,z5,z595,z6]),(0,[z0,z162,z4,z30,z31,z6]),(0,[z35,z0,z24,z1,z5,z6])],[(0,[z0,z1,z7,z1091,z5,z6]),(0,[z0,z1,z7,z190,z27,z5]),(0,[z0,z1,z7,z4,z444,z5]),(0,[z0,z1,z4,z5,z1092,z6])],[(0,[z0,z1,z1093,z4,z5,z6]),(0,[z0,z1,z1094,z4,z5,z6]),(0,[z0,z1,z7,z1095,z5,z6]),(0,[z0,z7,z4,z80,z807,z6]),(0,[z0,z347,z7,z4,z213,z6])],[(0,[z0,z7,z4,z5,z1096,z6]),(0,[z53,z93,z24,z1,z4,z5]),(0,[z0,z1,z4,z5,z785,z6]),(0,[z344,z562,z1,z4,z5,z6]),(0,[z0,z1,z5,z31,z1090,z6]),(0,[z1097,z0,z1,z4,z5,z6])],[(0,[z0,z1098,z1,z4,z5,z6]),(0,[z239,z1,z7,z4,z274,z6]),(0,[z0,z7,z4,z5,z18,z202]),(0,[z0,z7,z43,z5,z387,z6]),(0,[z382,z0,z7,z4,z63,z6])]],
   [[(0,[z0,z468,z1,z7,z4,z5]),(0,[z139,z1,z7,z318,z4,z5]),(0,[z53,z0,z385,z1,z4,z5]),(0,[z0,z1,z419,z4,z5,z6]),(0,[z1099,z1,z7,z4,z5,z6]),(0,[z0,z1,z132,z123,z5,z6])],[(0,[z0,z325,z4,z5,z31,z6]),(0,[z0,z1,z4,z1100,z5,z6]),(0,[z1101,z0,z1,z4,z5,z6])],[(0,[z0,z782,z7,z4,z5,z6]),(0,[z53,z139,z24,z1,z4,z5]),(0,[z0,z24,z325,z4,z5,z6]),(0,[z0,z319,z7,z4,z77,z6]),(0,[z1,z7,z4,z5,z6,z1102]),(0,[z0,z777,z7,z4,z5,z6]),(0,[z0,z7,z190,z5,z216,z66])],[(0,[z0,z20,z1,z7,z4,z6]),(0,[z0,z24,z1,z318,z4,z5]),(0,[z0,z1103,z7,z4,z5,z6]),(0,[z0,z1,z7,z96,z708,z5])],[(0,[z0,z1,z7,z318,z5,z66]),(0,[z1104,z1,z7,z4,z5,z6]),(0,[z304,z0,z445,z4,z5,z6])],[(0,[z0,z7,z999,z27,z5,z6]),(0,[z0,z1105,z1,z4,z5,z6]),(0,[z0,z24,z1,z4,z233,z5]),(0,[z0,z24,z347,z4,z5,z6])],[(0,[z0,z1076,z1,z4,z5,z6]),(0,[z455,z0,z7,z4,z30,z6]),(0,[z0,z1,z4,z5,z31,z548])],[(0,[z0,z1,z395,z4,z5,z6]),(0,[z0,z128,z4,z5,z31,z6]),(1,[z0,z24,z1,z27,z5]),(0,[z0,z7,z4,z807,z30,z6])]],
   [[(0,[z0,z1106,z1,z4,z5,z6]),(0,[z160,z472,z1,z4,z5,z6]),(0,[z0,z1,z4,z5,z1107,z6]),(0,[z0,z1108,z1,z4,z5,z6]),(0,[z0,z24,z1,z4,z1109,z6])],[(0,[z0,z1,z7,z1110,z4,z5]),(0,[z239,z319,z7,z4,z274,z6]),(0,[z0,z4,z5,z387,z85,z6])],[(0,[z0,z128,z7,z4,z5,z6]),(0,[z0,z468,z1,z244,z4,z5]),(0,[z195,z0,z1,z7,z260,z6]),(0,[z0,z1,z7,z4,z1111,z6]),(0,[z35,z0,z162,z7,z30,z6])],[(0,[z0,z24,z319,z4,z5,z6]),(0,[z0,z7,z4,z775,z5,z6]),(0,[z172,z0,z1,z1064,z5,z6])],[(0,[z0,z1112,z7,z4,z5,z6]),(0,[z0,z1,z4,z723,z31,z6])],[(0,[z1,z7,z145,z833,z5,z6]),(0,[z28,z0,z7,z602,z5,z6]),(0,[z0,z1,z4,z5,z85,z6]),(0,[z0,z131,z1,z1064,z5,z6])],[(0,[z1016,z0,z7,z27,z5,z6]),(0,[z0,z1,z1113,z4,z5,z6]),(0,[z0,z1,z4,z63,z31,z6])],[(0,[z0,z385,z1,z4,z5,z6]),(0,[z1114,z0,z1,z7,z5,z6]),(0,[z1115,z0,z1,z4,z5,z6])]],
   [[(0,[z147,z0,z400,z1,z4,z5]),(0,[z1,z7,z833,z21,z5,z6]),(0,[z0,z1116,z1,z4,z5,z6]),(0,[z0,z1,z132,z5,z107,z6])],[(0,[z0,z319,z395,z4,z5,z6]),(0,[z0,z24,z1,z4,z5,z585]),(0,[z0,z1117,z7,z4,z5,z6])],[(0,[z0,z165,z24,z1,z4,z5]),(0,[z0,z1,z7,z1118,z5,z6]),(0,[z0,z1,z7,z4,z5,z1119]),(0,[z0,z1,z7,z964,z5,z6]),(0,[z195,z0,z1,z7,z229,z6]),(0,[z0,z117,z1,z4,z5,z153]),(0,[z0,z1,z7,z4,z711,z5])],[(0,[z0,z24,z1,z4,z27,z5]),(0,[z382,z0,z4,z5,z31,z6])],[(0,[z14,z39,z7,z4,z5,z6]),(0,[z0,z228,z1,z7,z114,z4]),(0,[z0,z1,z7,z4,z1120,z6]),(0,[z53,z1,z7,z4,z5,z54]),(0,[z0,z1,z4,z5,z31,z94]),(0,[z0,z24,z1,z4,z1121,z6]),(0,[z0,z1,z296,z5,z107,z6])],[(0,[z0,z1,z1122,z4,z5,z6]),(0,[z0,z1123,z7,z4,z5,z6]),(0,[z0,z131,z1,z132,z5,z548])],[(0,[z0,z1,z4,z1124,z5,z6]),(0,[z382,z0,z7,z4,z5,z6]),(0,[z0,z7,z4,z5,z1125,z6]),(0,[z0,z98,z56,z1,z25,z4])],[(0,[z329,z1,z2,z4,z5,z6]),(0,[z0,z1126,z7,z4,z5,z6]),(0,[z0,z24,z1,z4,z5,z651]),(0,[z0,z1127,z1,z4,z5,z6]),(0,[z0,z1,z7,z4,z1078,z6]),(0,[z0,z200,z7,z775,z5,z6]),(0,[z0,z487,z4,z5,z242,z6])]],
   [[(0,[z0,z1,z7,z4,z1128,z5]),(0,[z0,z1129,z1,z4,z5,z6]),(0,[z0,z1,z7,z4,z5,z1130]),(0,[z0,z24,z1,z4,z657,z5]),(0,[z0,z1,z7,z1131,z5,z6]),(0,[z0,z47,z7,z4,z5,z360]),(0,[z0,z1,z7,z164,z43,z6]),(0,[z0,z56,z1,z4,z5,z6]),(0,[z65,z1,z4,z5,z153,z6])],[(0,[z14,z709,z7,z4,z5,z6]),(0,[z0,z1,z1132,z4,z5,z6]),(0,[z76,z24,z1,z4,z77,z6]),(0,[z67,z0,z1,z7,z432,z5]),(1,[z0,z7,z4,z5,z908])],[(0,[z0,z1,z4,z5,z1133,z6]),(0,[z0,z1134,z1,z4,z5,z6]),(0,[z497,z0,z400,z1,z4,z5]),(0,[z486,z0,z1,z4,z148,z6])],[(0,[z0,z1,z1135,z4,z5,z6]),(0,[z87,z0,z1,z4,z174,z6]),(0,[z626,z0,z24,z1,z4,z5]),(0,[z0,z1,z4,z5,z153,z548])],[(0,[z0,z400,z1,z4,z5,z31]),(0,[z1,z7,z145,z5,z6,z539]),(0,[z0,z1,z312,z4,z5,z6])],[(0,[z0,z1,z7,z4,z1136,z5]),(0,[z1,z7,z4,z833,z5,z6]),(0,[z0,z1,z1137,z4,z5,z6]),(0,[z0,z24,z1,z4,z5,z474]),(0,[z0,z24,z200,z48,z5,z6]),(1,[z0,z1,z1064,z5,z6]),(0,[z87,z0,z1,z4,z413,z6])],[(0,[z0,z1,z1138,z4,z5,z6]),(0,[z0,z978,z7,z4,z5,z6]),(0,[z0,z1,z4,z88,z6,z465]),(0,[z0,z1,z190,z5,z31,z66])],[(0,[z0,z1,z7,z4,z1139,z5])]],
   [[(0,[z172,z0,z1,z138,z5,z6]),(0,[z0,z1140,z7,z4,z5,z6]),(0,[z0,z1,z7,z1141,z5,z6]),(0,[z0,z1,z4,z5,z1142,z6])],[],[(0,[z0,z1,z1143,z4,z5,z6]),(0,[z0,z24,z1,z4,z5,z525]),(0,[z239,z24,z1,z4,z274,z6])],[(0,[z0,z1,z192,z4,z155,z6]),(0,[z0,z1,z7,z318,z4,z5]),(0,[z53,z1,z7,z4,z5,z749]),(0,[z0,z1,z7,z4,z5,z1144]),(0,[z0,z17,z4,z5,z31,z18])],[(0,[z160,z1,z2,z4,z5,z6]),(1,[z779,z1,z4,z5,z6]),(0,[z139,z1,z169,z21,z5,z6]),(0,[z0,z1145,z1,z4,z5,z6]),(0,[z0,z1,z7,z4,z1146,z6]),(0,[z1,z4,z5,z31,z6,z92]),(0,[z0,z263,z4,z5,z31,z6])],[(0,[z0,z1,z1147,z4,z5,z6]),(0,[z0,z1,z169,z114,z4,z6]),(0,[z28,z0,z7,z775,z5,z6]),(0,[z0,z98,z1,z97,z25,z4])],[(0,[z0,z1,z7,z4,z5,z1148]),(0,[z0,z1,z7,z4,z5,z749]),(0,[z0,z17,z7,z4,z5,z18]),(0,[z0,z24,z1,z4,z5,z540])],[(0,[z0,z19,z1,z4,z5,z6]),(0,[z0,z24,z1,z244,z4,z5]),(0,[z0,z1,z1149,z4,z5,z6]),(0,[z28,z0,z7,z664,z5,z6]),(0,[z0,z17,z7,z4,z5,z908]),(0,[z0,z1,z4,z5,z1150,z6]),(0,[z0,z36,z1,z127,z5,z6]),(0,[z1,z7,z4,z306,z6,z92])]],
   [[(0,[z0,z1151,z7,z4,z5,z6]),(0,[z0,z1,z7,z4,z1109,z6]),(0,[z0,z128,z109,z4,z5,z6]),(0,[z0,z1,z4,z1064,z5,z6])],[(0,[z0,z1152,z1,z4,z5,z6]),(0,[z32,z0,z1,z4,z5,z6]),(0,[z65,z24,z1,z4,z5,z6]),(0,[z0,z1,z1153,z4,z31,z6])],[(0,[z0,z1,z1154,z4,z5,z6]),(0,[z0,z131,z1,z132,z63,z6]),(0,[z0,z1,z7,z1153,z4,z6])],[(0,[z195,z0,z1,z7,z43,z6]),(0,[z0,z1,z1064,z157,z5,z6])],[(0,[z0,z1,z7,z4,z5,z1155]),(0,[z0,z1,z7,z4,z5,z1156]),(0,[z0,z1,z7,z4,z1157,z5]),(0,[z0,z1,z7,z4,z1158,z6]),(0,[z0,z1,z7,z4,z1159,z6]),(0,[z0,z24,z1,z4,z5,z548])],[(0,[z0,z1160,z1,z4,z5,z6])],[(0,[z480,z59,z1,z4,z5,z6]),(0,[z1161,z0,z1,z4,z5,z6])],[(0,[z0,z1,z7,z4,z1162,z6]),(0,[z0,z189,z1,z4,z141,z6]),(0,[z0,z24,z1,z96,z5,z66]),(0,[z0,z1,z1163,z4,z5,z6])]],
   [[(0,[z0,z24,z1,z7,z27,z5]),(0,[z0,z1,z4,z148,z31,z6]),(0,[z1164,z1,z7,z4,z5,z6]),(0,[z136,z0,z24,z1,z4,z5]),(0,[z831,z0,z4,z5,z31,z6]),(0,[z0,z1,z4,z37,z422,z38])],[(0,[z0,z1,z4,z5,z1165,z6]),(0,[z0,z47,z24,z4,z5,z126]),(0,[z87,z0,z1,z4,z829,z6])],[(0,[z0,z20,z1,z7,z318,z4])],[(0,[z0,z109,z1,z4,z5,z6]),(0,[z0,z228,z286,z1,z4,z5]),(0,[z53,z292,z1,z7,z4,z5]),(0,[z0,z1,z97,z4,z5,z6])],[(0,[z0,z400,z1,z3,z4,z5]),(0,[z53,z1,z7,z4,z5,z651]),(0,[z0,z1,z817,z4,z5,z6]),(0,[z0,z1,z7,z4,z1121,z6]),(0,[z310,z0,z1,z501,z5,z6]),(0,[z0,z98,z24,z1,z25,z4]),(0,[z0,z1166,z1,z4,z5,z6])],[(0,[z14,z24,z39,z4,z5,z6]),(0,[z1167,z0,z1,z7,z5,z6]),(0,[z0,z622,z3,z4,z5,z6]),(0,[z0,z468,z1,z4,z5,z31]),(0,[z0,z228,z24,z1,z4,z5]),(0,[z0,z1168,z1,z4,z5,z6]),(0,[z0,z1,z7,z4,z5,z1169]),(0,[z0,z1170,z1,z4,z5,z6])],[(0,[z0,z1171,z7,z4,z5,z6]),(0,[z0,z1,z4,z5,z1172,z6]),(0,[z0,z1,z7,z318,z27,z5]),(0,[z195,z28,z0,z7,z30,z6]),(0,[z172,z0,z347,z4,z5,z6]),(0,[z87,z0,z1,z4,z88,z6])],[(0,[z0,z1,z7,z4,z1173,z6]),(0,[z0,z1,z4,z5,z1174,z6]),(0,[z1,z7,z4,z5,z6,z92]),(0,[z0,z1175,z1,z4,z5,z6]),(0,[z0,z1176,z1,z4,z5,z6])]],
   [[(0,[z0,z1,z912,z4,z5,z6]),(0,[z0,z1,z7,z4,z1177,z6])],[(0,[z0,z39,z7,z4,z155,z6]),(0,[z57,z15,z4,z5,z31,z6]),(0,[z76,z1,z7,z4,z77,z6]),(0,[z0,z339,z24,z1,z4,z5]),(0,[z0,z1,z7,z1178,z5,z6]),(0,[z0,z173,z368,z4,z5,z6]),(0,[z172,z0,z1,z221,z5,z6]),(0,[z0,z263,z4,z5,z153,z6])],[(0,[z0,z224,z169,z4,z5,z6]),(0,[z0,z1179,z1,z4,z5,z6]),(1,[z719,z0,z4,z5,z6]),(0,[z188,z0,z162,z4,z30,z6])],[(0,[z0,z1,z7,z1180,z5,z6]),(0,[z0,z1,z4,z5,z1181,z6]),(0,[z0,z4,z5,z31,z888,z6]),(0,[z0,z1182,z1,z4,z5,z6])],[(0,[z57,z15,z7,z4,z5,z6]),(0,[z0,z1183,z1,z7,z4,z6]),(0,[z147,z0,z445,z4,z5,z6]),(0,[z1184,z0,z1,z4,z5,z6]),(0,[z0,z24,z1,z4,z5,z589]),(0,[z0,z1,z951,z5,z31,z6]),(0,[z1185,z1,z7,z4,z5,z6])],[(0,[z1186,z0,z1,z4,z5,z6]),(0,[z0,z1,z7,z43,z60,z6]),(0,[z0,z121,z368,z4,z5,z6]),(0,[z0,z433,z1,z4,z81,z6]),(0,[z0,z1,z7,z4,z37,z589]),(0,[z65,z1,z7,z267,z4,z6])],[(0,[z0,z1,z1187,z4,z5,z6]),(0,[z491,z0,z24,z1,z4,z5]),(0,[z53,z1,z7,z394,z5,z54]),(0,[z0,z1,z7,z1188,z5,z6]),(0,[z0,z1189,z1,z4,z5,z6]),(0,[z0,z24,z1,z4,z573,z5]),(0,[z0,z24,z162,z4,z30,z6]),(0,[z1008,z0,z1,z5,z31,z6])],[(0,[z79,z0,z7,z4,z416,z6]),(0,[z0,z24,z1,z4,z5,z592]),(0,[z139,z1,z7,z318,z21,z5]),(0,[z0,z1,z7,z4,z1190,z6]),(0,[z1191,z0,z1,z4,z5,z6])]]]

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
theorem pb0 : chunkB SB 1 ((bkA.flatten.flatten.drop 0).take 531) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb1 : chunkB SB 1 ((bkA.flatten.flatten.drop 531).take 523) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb2 : chunkB SB 1 ((bkA.flatten.flatten.drop 1054).take 169) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pbend : ((bkA.flatten.flatten.drop 1223)).isEmpty = true := by
  decide +kernel

theorem windowsB : windowsG (chunkB SB 1) bkA.flatten.flatten 0 [531, 523, 169] = true :=
  windowsG_cons pb0 (windowsG_cons pb1 (windowsG_cons pb2 (windowsG_nil pbend)))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc0 : chunkOK 5 ((bkB.flatten.drop 0).take 108).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc1 : chunkOK 5 ((bkB.flatten.drop 108).take 109).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc2 : chunkOK 5 ((bkB.flatten.drop 217).take 39).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pcend : ((bkB.flatten.drop 256)).isEmpty = true := by
  decide +kernel

theorem windowsC : windowsF 5 bkB.flatten 0 [108, 109, 39] = true :=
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

end PEqualNP.Outside.L_meta_84947

theorem PEqualNP.Outside.L_meta_84947 :
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3941132480 * 2 ^ 32 + 3939026944) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3941132480 * 2 ^ 32 + 3939026944) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_84947.solve