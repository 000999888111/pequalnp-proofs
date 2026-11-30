import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_84519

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
  Nat.testBit (3936929928 * 2 ^ 32 + 3900751872) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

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
  [(0x00273b86d8777e12#64 ++ 0xa0009cee1b61ddf8#64 ++ 0xdc7fff8ff8fffe3a#64 ++ 0xfb71fffe3fe3fff8#64 : BitVec 256),
   (0x0d90853b6b0bb6c8#64 ++ 0x10364214edac2edb#64 ++ 0xff9087ffff0fffff#64 ++ 0x5ffe421ffffc3fff#64 : BitVec 256),
   (0x42e0d8d1c5b0db46#64 ++ 0x090b83634716c36d#64 ++ 0x6fe0f8f1c7f0ffdf#64 ++ 0xedbf83e3c71fc3ff#64 : BitVec 256),
   (0x2f7b00ee06dd0d81#64 ++ 0x84bdec03b81b7436#64 ++ 0xffff00fe07ff0fef#64 ++ 0x8ffffc03f81ffc3f#64 : BitVec 256),
   (0x17ddef0007eee000#64 ++ 0x7c5f77bc001fbb80#64 ++ 0x7fffff0007fff033#64 ++ 0xf1fffffc001fffc0#64 : BitVec 256),
   (0xfbfef6fdb0000000#64 ++ 0x03effbdbf6c00000#64 ++ 0x8bfffffff8000003#64 ++ 0xfe2fffffffe00000#64 : BitVec 256)]

def witness : Circuit :=
  ⟨[⟨.and, [0, 4]⟩, ⟨.and, [0, 5]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [1, 9]⟩, ⟨.or, [1, 9]⟩, ⟨.and, [6, 11]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [12, 13]⟩, ⟨.or, [14, 10]⟩], 15⟩

def mkw (a b c d : BitVec 64) : W := a ++ b ++ c ++ d

def z0 : W := mkw 0x00273b86d8777e12 0xa0009cee1b61ddf8 0xdc7fff8ff8fffe3a 0xfb71fffe3fe3fff8

def z1 : W := mkw 0x0d90853b6b0bb6c8 0x10364214edac2edb 0xff9087ffff0fffff 0x5ffe421ffffc3fff

def z2 : W := mkw 0x17ddef0007eee000 0x7c5f77bc001fbb80 0x7fffff0007fff033 0xf1fffffc001fffc0

def z3 : W := mkw 0x2d3b00ae025d0c81 0x84b4ec02b8097432 0xdc7f008e00ff0e2a 0x8b71fc023803fc38

def z4 : W := mkw 0x2f7b00ee06dd0d81 0x84bdec03b81b7436 0xffff00fe07ff0fef 0x8ffffc03f81ffc3f

def z5 : W := mkw 0x42e0d8d1c5b0db46 0x090b83634716c36d 0x6fe0f8f1c7f0ffdf 0xedbf83e3c71fc3ff

def z6 : W := mkw 0xfbfef6fdb0000000 0x03effbdbf6c00000 0x8bfffffff8000003 0xfe2fffffffe00000

def z7 : W := mkw 0x0022008400000000 0x0000880210000000 0x887f008e00000002 0x8a21fc0238000000

def z8 : W := mkw 0x0026328490000000 0x000098ca12400000 0x887fff8ff8000002 0xfa21fffe3fe00000

def z9 : W := mkw 0x026000c004900900 0x0009800300124024 0x6fe000f007f00fcf 0x8dbf8003c01fc03f

def z10 : W := mkw 0xfffef7fdb30aa000 0x13fffbdff6cc2a80 0xffffffffff0ff033 0xfffffffffffc3fc0

def z11 : W := mkw 0x17ddef116feef248 0x7c5f77bc45bfbbc9 0x7fffff01fffff033 0xf1fffffc07ffffc0

def z12 : W := mkw 0x0000000000000000 0x0000000000000000 0x8810878ff8000002 0x5a20421e3fe00000

def z13 : W := mkw 0x00001000d8001212 0x0000004003600048 0x00000001f8000000 0x0000000007e00000

def z14 : W := mkw 0x00221086d8111e12 0x800088421b604478 0x8000008ff8000e08 0x0a0000023fe00038

def z15 : W := mkw 0x2b7b00ec04d40901 0x84adec03b0135024 0x8bff00fe00f00003 0x8e2ffc03f803c000

def z16 : W := mkw 0x291a002c00000000 0x00a46800b0000000 0x801f000e00000000 0x02007c0038000000

def z17 : W := mkw 0x0000080045b0db46 0x080000200116c36d 0x6400000007f0ffdc 0x01900000001fc3ff

def z18 : W := mkw 0xfbfefefdf5b0db46 0x0beffbfbf7d6c36d 0xeffffffffff0ffdf 0xffbfffffffffc3ff

def z19 : W := mkw 0x066100c206dd0d81 0x84198403081b7436 0x7fe000f007ff0fef 0x8dff8003c01ffc3f

def z20 : W := mkw 0x42677ac494f44916 0xa9099deb1253d124 0x006f780000f00000 0xa001bde00003c000

def z21 : W := mkw 0x0001090248777e12 0xa00004240921ddf8 0x5400000000fffe38 0x015000000003fff8

def z22 : W := mkw 0x0990843920000000 0x00264210e4800000 0x8b9087fff8000003 0x5e2e421fffe00000

def z23 : W := mkw 0x0d10002a02090480 0x00344000a8082412 0xff9000fe070f0fef 0x0ffe4003f81c3c3f

def z24 : W := mkw 0x2ffb85ff6fdfbfc9 0x94bfee17fdbf7eff 0xffff87ffffffffff 0xdffffe1fffffffff

def z25 : W := mkw 0x02c0c80005a0c000 0x080b032000168300 0x6fe0f80007f0f013 0xe1bf83e0001fc3c0

def z26 : W := mkw 0x0759000006cc0000 0x041d6400001b3000 0x7fff000007ff0023 0x81fffc00001ffc00

def z27 : W := mkw 0xeae2d0fdb0000000 0x03ab8b43f6c00000 0x8be0f8fff8000003 0xee2f83e3ffe00000

def z28 : W := mkw 0xfbdce67920000000 0x03ef7399e4800000 0x0bffff7000000003 0xf42ffffdc0000000

def z29 : W := mkw 0xd2e4fed1f5b0db46 0x0b4b93fb47d6c36d 0x6fe0fff1fff0ffdf 0xfdbf83ffc7ffc3ff

def z30 : W := mkw 0x17ddef0047fefb46 0x7c5f77bc011ffbed 0x7fffff0007ffffff 0xf1fffffc001fffff

def z31 : W := mkw 0x124d6a0004e44000 0x6c4935a800139100 0x006f780000f00000 0xa001bde00003c000

def z32 : W := mkw 0x0000000000000000 0x0000000000000000 0x6f8000f007000fcf 0x0dbe0003c01c003f

def z33 : W := mkw 0x00273a8490744812 0xa0009cea1241d120 0x006f780000f00000 0xa001bde00003c000

def z34 : W := mkw 0x17ddff00dfeef212 0x7c5f77fc037fbbc8 0x7fffff01fffff033 0xf1fffffc07ffffc0

def z35 : W := mkw 0xfbfefffdf8227212 0x23effbfff7e089c8 0x8bfffffff800f013 0xfe2fffffffe003c0

def z36 : W := mkw 0x0022008600110c00 0x8000880218004430 0x8000008e00000e08 0x0a00000238000038

def z37 : W := mkw 0x00201880c0305a02 0x000080620300c168 0x4c60f881c0f0fe1a 0xe93183e20703c3f8

def z38 : W := mkw 0x0080801141009240 0x0002020045040249 0x6f8080f1c700ffdf 0x4dbe0203c71c03ff

def z39 : W := mkw 0x6ffbd8ffc7fddfc7 0x8dbfef63ff1ff77f 0xfffff8ffc7ffffff 0xefffffe3ff1fffff

def z40 : W := mkw 0x40a7fb97d977fe56 0xa9029fee5f65dff9 0xdc7fff8ff8fffe3a 0xfb71fffe3fe3fff8

def z41 : W := mkw 0x17d8c500078aa000 0x5c5f6314001e2a80 0x7f908700070ff033 0x51fe421c001c3fc0

def z42 : W := mkw 0x124d6b0004e66000 0x6c4935ac00139980 0x5c7fff0000fff032 0xf171fffc0003ffc0

def z43 : W := mkw 0x0d908539230aa0c8 0x10364214e48c2a83 0x7f908770070ff1f7 0x55fe421dc01c3fc7

def z44 : W := mkw 0x2f7b10eededd1f93 0x84bdec43bb7b747e 0xffff00ffffff0fef 0x8ffffc03fffffc3f

def z45 : W := mkw 0xb93e36acb0000000 0x02e4f8dab2c00000 0x887fff8ff8000002 0xfa21fffe3fe00000

def z46 : W := mkw 0x040109024feff6c8 0x7c100424093fbfdb 0x7400000007fffffc 0x01d00000001fffff

def z47 : W := mkw 0x1fddef3b6feff6c8 0x7c7f77bcedbfbfdb 0xffffffffffffffff 0xffffffffffffffff

def z48 : W := mkw 0x6ffbd0ff86dd0d81 0x85bfef43fe1b7436 0xfffff8ffc7ff0fef 0xefffffe3ff1ffc3f

def z49 : W := mkw 0x42e7fbd7ddf7ff56 0xa90b9fef5f77dffd 0xffffffffffffffff 0xffffffffffffffff

def z50 : W := mkw 0x0004220000000000 0x0000108800000000 0x087fff0000000002 0xf021fffc00000000

def z51 : W := mkw 0x277b00c406dc0901 0x849dec03101b7024 0x7fff000007ff0023 0x81fffc00001ffc00

def z52 : W := mkw 0x42e0d0d180000000 0x010b834346000000 0x0be0f8f1c0000003 0xec2f83e3c7000000

def z53 : W := mkw 0xb91e262c30000000 0x02e47898b0c00000 0x801f070e38000000 0x12007c1c38e00000

def z54 : W := mkw 0xfbfffffdb0666000 0x23effffff6c19980 0xdffffffff8fff033 0xff7fffffffe3ffc0

def z55 : W := mkw 0xe82632fdb0000000 0x03a098cbf6c00000 0x887ffffff8000002 0xfe21ffffffe00000

def z56 : W := mkw 0xd084ff11b122e000 0x7b4213fc46c48b80 0x0000ff01f800f010 0x700003fc07e003c0

def z57 : W := mkw 0x0000010248033600 0x0000000409200cd8 0xdc10878ff80ffe3a 0x5b70421e3fe03ff8

def z58 : W := mkw 0x13fef68490000000 0x004ffbda12400000 0x8bffff8ff8000003 0xfa2ffffe3fe00000

def z59 : W := mkw 0x17ffff86dffffe12 0xfc5ffffe1b7ffff8 0xffffff8ffffffe3b 0xfbfffffe3ffffff8

def z60 : W := mkw 0x12cdea0005e4c000 0x6c4b37a800179300 0x6feff80007f0f013 0xe1bfbfe0001fc3c0

def z61 : W := mkw 0xbd1e272e3a0b2488 0x12f4789cb8e82c92 0x901f070e380f0020 0x12407c1c38e03c00

def z62 : W := mkw 0x00231986d8777e12 0xa0008c661b61ddf8 0xd400008ff8fffe38 0x0b5000023fe3fff8

def z63 : W := mkw 0x402010d1c0101b46 0x010080434700406d 0x000000f1c0000fcc 0x0c000003c700003f

def z64 : W := mkw 0x126f7b86dcf77e12 0xec49bdee1b73ddf8 0xdc7fff8ff8fffe3a 0xfb71fffe3fe3fff8

def z65 : W := mkw 0x0d10052a2a0b2488 0x10344014a8a82c92 0x9010070e380f0020 0x1240401c38e03c00

def z66 : W := mkw 0x426058c084b04906 0x090981630212c124 0x0060780000f00000 0xa00181e00003c000

def z67 : W := mkw 0x06c1c90007eee000 0x7c1b0724001fbb80 0x7fe0f80007fff033 0xe1ff83e0001fffc0

def z68 : W := mkw 0x0db7bfbffb7ffeda 0xb036defeffedfffb 0xffffffffffffffff 0xffffffffffffffff

def z69 : W := mkw 0x0001080000744812 0xa00004200001d120 0x0000000000f00000 0x000000000003c000

def z70 : W := mkw 0x05908500030aa000 0x10164214000c2a80 0x7f908700070ff033 0x51fe421c001c3fc0

def z71 : W := mkw 0x0800003b680116c8 0x00200000eda0045b 0x800000fff8000fcc 0x0e000003ffe0003f

def z72 : W := mkw 0x57d8c45107888144 0x5d5f6311441e2205 0x23800070070001c5 0x048e0001c01c0007

def z73 : W := mkw 0x42e6fad5d5b0db46 0x090b9beb5756c36d 0xeffffffffff0ffdf 0xffbfffffffffc3ff

def z74 : W := mkw 0x42e0d8c085b0c906 0x090b83630216c324 0x6fe0f80007f0f013 0xe1bf83e0001fc3c0

def z75 : W := mkw 0xfffff6ffb24d0481 0x87ffffdbfec93412 0x9bfffffff80f0023 0xfe6fffffffe03c00

def z76 : W := mkw 0x2f58006806880181 0x04bd6001a01a2006 0x23800070070001c5 0x048e0001c01c0007

def z77 : W := mkw 0x2f7f3beedeff7f93 0xa4bdfcefbb7bfdfe 0xffffffffffffffff 0xffffffffffffffff

def z78 : W := mkw 0xfffef6fdb6880181 0x07fffbdbf6da2006 0xabffffffff0001c7 0xfeaffffffffc0007

def z79 : W := mkw 0x05918d0007eee000 0x7c164634001fbb80 0x7f90870007fff033 0x51fe421c001fffc0

def z80 : W := mkw 0x42e0d0d1c0101b46 0x010b83434700406d 0x0be0f8f1c0000fcf 0xec2f83e3c700003f

def z81 : W := mkw 0x04273b86deff7f93 0xa4109cee1b7bfdfe 0xfc7fff8ffffffffe 0xfbf1fffe3fffffff

def z82 : W := mkw 0x0595af00036ee000 0x301656bc000dbb80 0x7fffff0007fff033 0xf1fffffc001fffc0

def z83 : W := mkw 0xfbfef6fff8111e12 0x83effbdbffe04478 0x8bfffffff8000e0b 0xfe2fffffffe00038

def z84 : W := mkw 0x2f7f32ee96dd0d81 0x84bdfccbba5b7436 0xffffffffffff0fef 0xfffffffffffffc3f

def z85 : W := mkw 0x226b00c404d40901 0x8489ac0310135024 0x006f000000f00000 0x8001bc000003c000

def z86 : W := mkw 0x04273b86db7ffeda 0xb0109cee1b6dfffb 0xfc7fff8ffffffffe 0xfbf1fffe3fffffff

def z87 : W := mkw 0xf26f7bc6d8777e12 0xa3c9bdef1b61ddf8 0xdc7fff8ff8fffe3a 0xfb71fffe3fe3fff8

def z88 : W := mkw 0x426010d1c4901b46 0x010980434712406d 0x6fe000f1c7f00fcf 0x8dbf8003c71fc03f

def z89 : W := mkw 0x0401090007eee000 0x7c100424001fbb80 0x7400000007fff030 0x01d00000001fffc0

def z90 : W := mkw 0x13dce60000000000 0x004f739800000000 0x0bffff0000000003 0xf02ffffc00000000

def z91 : W := mkw 0x2f58006a06890581 0x04bd6001a81a2416 0xff9000fe070f0fef 0x0ffe4003f81c3c3f

def z92 : W := mkw 0x0d908439230880c8 0x10364210e48c2203 0x23800070070001c5 0x048e0001c01c0007

def z93 : W := mkw 0x00052b0000666000 0x200014ac00019980 0x5c7fff0000fff032 0xf171fffc0003ffc0

def z94 : W := mkw 0x00043b00d8227212 0x200010ec036089c8 0x0000ff01f800f010 0x700003fc07e003c0

def z95 : W := mkw 0xffffffffffeff6c8 0x7fffffffffffbfdb 0xffffffffffffffff 0xffffffffffffffff

def z96 : W := mkw 0xe02210c490000000 0x0380884312400000 0x0000000000000000 0x0000000000000000

def z97 : W := mkw 0xef7b10ffb6dd0d81 0x87bdec43fedb7436 0xffff00ffffff0fef 0x8ffffc03fffffc3f

def z98 : W := mkw 0x42c0c85105a0c144 0x090b032144168305 0x6fe0f87007f0f1d7 0xe5bf83e1c01fc3c7

def z99 : W := mkw 0xfffffffdb7eee000 0x7ffffffff6dfbb80 0xfffffffffffff033 0xffffffffffffffc0

def z100 : W := mkw 0x2ffbc8ee07fdcd81 0x8cbfef23b81ff736 0xfffff8fe07ffffff 0xefffffe3f81fffff

def z101 : W := mkw 0xbf7f26ee36dd0d81 0x86fdfc9bb8db7436 0xffff07fe3fff0fef 0x9ffffc1ff8fffc3f

def z102 : W := mkw 0x0401000206dd0d81 0x84100400081b7436 0x7400000007ff0fec 0x01d00000001ffc3f

def z103 : W := mkw 0x151d2f00026e6000 0x745474bc0009b980 0x5c7fff0000fff032 0xf171fffc0003ffc0

def z104 : W := mkw 0xfbfffffff8777e12 0xa3efffffffe1ddf8 0xdffffffff8fffe3b 0xff7fffffffe3fff8

def z105 : W := mkw 0x5ffdfffbefffffce 0x7d7ff7ffefbfffff 0xffffffffffffffff 0xffffffffffffffff

def z106 : W := mkw 0x4000580080204006 0x0900016002008100 0x0000780000000000 0x200001e000000000

def z107 : W := mkw 0x000001004902b248 0x1000000401240ac9 0x000000000000f010 0x00000000000003c0

def z108 : W := mkw 0x3bfee6ec00000000 0x00effb9bb0000000 0x8bfffffe00000003 0xfe2ffffff8000000

def z109 : W := mkw 0x4d90dd3beb2bf6ce 0x19364374efacafdb 0xff90ffffff0fffff 0x7ffe43fffffc3fff

def z110 : W := mkw 0x00053b02d8777e12 0xa00014ec0b61ddf8 0x5400ff01f8fffe38 0x715003fc07e3fff8

def z111 : W := mkw 0x2b7e32ec90000000 0x00adf8cbb2400000 0x8bfffffff8000003 0xfe2fffffffe00000

def z112 : W := mkw 0x42e5fbd1c5f6fb46 0x290b97ef4717dbed 0x7ffffff1c7ffffff 0xfdffffffc71fffff

def z113 : W := mkw 0x151d2700024e2000 0x7454749c00093880 0x101f0700000f0020 0x10407c1c00003c00

def z114 : W := mkw 0x4240404004800104 0x0909010100120004 0x0000000000000000 0x0000000000000000

def z115 : W := mkw 0x4080d811c120d246 0x0902036047048349 0x0000f801c000f010 0x600003e0070003c0

def z116 : W := mkw 0x000109024df7ff56 0xa80004240937dffd 0x7400000007fffffc 0x01d00000001fffff

def z117 : W := mkw 0xffddef7927eee000 0x7fff77bde49fbb80 0x7fffff7007fff033 0xf5fffffdc01fffc0

def z118 : W := mkw 0x13ddee0004e44000 0x6c4f77b800139100 0x0bffff0000f00003 0xf02ffffc0003c000

def z119 : W := mkw 0x0401090207ffed81 0xfc100424081fffb6 0x7400000007fffffc 0x01d00000001fffff

def z120 : W := mkw 0x6bfad8fdc5b0db46 0x09afeb63f716c36d 0xeffff8ffc7f0ffdf 0xefbfffe3ff1fc3ff

def z121 : W := mkw 0x2f7b08ee47fddfc7 0x8cbdec23b91ff77f 0xffff00fe07ffffff 0x8ffffc03f81fffff

def z122 : W := mkw 0x3fffefee07ffed81 0xfcffffbfb81fffb6 0xfffffffe07ffffff 0xfffffffff81fffff

def z123 : W := mkw 0x1084ef000122e000 0x784213bc00048b80 0x0000ff000000f010 0x700003fc000003c0

def z124 : W := mkw 0x0d908d3b6fbbffce 0x18364234edbeefff 0xff9087ffffffffff 0x5ffe421fffffffff

def z125 : W := mkw 0x17ffff8497fee812 0xfc5ffffe125ffba0 0x7fffff0007fff033 0xf1fffffc001fffc0

def z126 : W := mkw 0x0d95af3b6b6ff6c8 0x303656bcedadbfdb 0xffffffffffffffff 0xffffffffffffffff

def z127 : W := mkw 0x00052b0248677600 0x200014ac09219dd8 0xdc7fff8ff8fffe3a 0xfb71fffe3fe3fff8

def z128 : W := mkw 0x00273386d8573e12 0xa0009cce1b615cf8 0x901f078ff80f0e28 0x1a407c1e3fe03c38

def z129 : W := mkw 0x159def00036ee000 0x7c5677bc000dbb80 0x101fff00000ff030 0x70407ffc00003fc0

def z130 : W := mkw 0xd084f611b0000000 0x034213d846c00000 0x0000ff01f8000000 0x700003fc07e00000

def z131 : W := mkw 0x13dcee0005a0c000 0x084f73b800168300 0x6fffff0007f0f013 0xf1bffffc001fc3c0

def z132 : W := mkw 0xfbfad4fdb0000000 0x03efeb53f6c00000 0x838000fff8000001 0x0e0e0003ffe00000

def z133 : W := mkw 0xfbfff6ffb0550c00 0x83efffdbfec15430 0xdffffffff8ff0e2b 0xff7fffffffe3fc38

def z134 : W := mkw 0x0fd9853b6fcfb6c8 0x143f6614edbf3edb 0xffff87ffffffffff 0xdffffe1fffffffff

def z135 : W := mkw 0x42c0d811c5a0d246 0x090b036047168349 0x6fe0f801c7f0f013 0xe1bf83e0071fc3c0

def z136 : W := mkw 0xfffff6ffb6dd0d81 0x87ffffdbfedb7436 0xffffffffffff0fef 0xfffffffffffffc3f

def z137 : W := mkw 0x048081134b0bb6c8 0x101202044d2c2edb 0x7f8080f1c70fffff 0x4dfe0203c71c3fff

def z138 : W := mkw 0x4ff0dcf9e7b8dbce 0x193fc373e79ee36f 0x6fe0f8f1c7f0ffdf 0xedbf83e3c71fc3ff

def z139 : W := mkw 0x1085ef000166e000 0x784217bc00059b80 0x5c7fff0000fff032 0xf171fffc0003ffc0

def z140 : W := mkw 0x07d9850007cea000 0x141f6614001f3a80 0x7fff870007fff033 0xd1fffe1c001fffc0

def z141 : W := mkw 0xfbfef6fdb4900900 0x03effbdbf6d24024 0xeffffffffff00fcf 0xffbfffffffffc03f

def z142 : W := mkw 0xfbd8c47920000000 0x03ef6311e4800000 0x0380007000000001 0x040e0001c0000000

def z143 : W := mkw 0x00053b00d8667212 0x200014ec036199c8 0x5c7fff01f8fff032 0xf171fffc07e3ffc0

def z144 : W := mkw 0x1d9da73b6b4fb6c8 0x7476769cedad3edb 0xff9f87ffff0fffff 0x5ffe7e1ffffc3fff

def z145 : W := mkw 0xbfdfef2c37eee000 0x7eff7fbcb0dfbb80 0xffffff0e3ffff033 0xf3fffffc38ffffc0

def z146 : W := mkw 0x008085116902b248 0x1002021445a40ac9 0x00008701f800f010 0x5000021c07e003c0

def z147 : W := mkw 0x282200ee00110d81 0x80a08803b8004436 0x800000fe00000fcc 0x0e000003f800003f

def z148 : W := mkw 0x1d94ef3b6b2bf6c8 0x787653bcedacafdb 0xff90ffffff0fffff 0x7ffe43fffffc3fff

def z149 : W := mkw 0x0d90853b6b0bb6c8 0x10364214edac2edb 0x77800070070ffffd 0x05de0001c01c3fff

def z150 : W := mkw 0x2f7b01ee4edf3f81 0x84bdec07b93b7cfe 0xffff87ffffffffff 0xdffffe1fffffffff

def z151 : W := mkw 0x0005230000462000 0x2000148c00011880 0x101f0700000f0020 0x10407c1c00003c00

def z152 : W := mkw 0x17d8c40007888000 0x5c5f6310001e2200 0x2380000007000001 0x008e0000001c0000

def z153 : W := mkw 0x026000c004900900 0x0009800300124024 0x0060000000f00000 0x800180000003c000

def z154 : W := mkw 0x3fddef6807eee181 0x7cff77bda01fbb86 0x7fffff7007fff1f7 0xf5fffffdc01fffc7

def z155 : W := mkw 0x0020108080000000 0x0000804202000000 0x0860f881c0000002 0xe82183e207000000

def z156 : W := mkw 0x008085000102a000 0x1002021400040a80 0x000087000000f010 0x5000021c000003c0

def z157 : W := mkw 0x00273b86d8777e12 0xa0009cee1b61ddf8 0x546f780000fffe38 0xa151bde00003fff8

def z158 : W := mkw 0x2f7a00ee02090480 0x00bde803b8082412 0xffff00fe070f0fef 0x8ffffc03f81c3c3f

def z159 : W := mkw 0x17ddef024feff6c8 0x7c5f77bc093fbfdb 0x7fffff0007ffffff 0xf1fffffc001fffff

def z160 : W := mkw 0xf93e36fdb0000000 0x03e4f8dbf6c00000 0x801f07fff8000000 0x1e007c1fffe00000

def z161 : W := mkw 0x226f3ac494f44913 0xa489bceb1253d124 0x006f780000f00000 0xa001bde00003c000

def z162 : W := mkw 0x1004270000022000 0x7040109c00000880 0x0000070000000000 0x1000001c00000000

def z163 : W := mkw 0x4080d811c5b0db46 0x090203604716c36d 0x6400f801c7f0ffdc 0x619003e0071fc3ff

def z164 : W := mkw 0x42e0d0d185808144 0x090b834346160205 0x2be0f8f1c70001c7 0xecaf83e3c71c0007

def z165 : W := mkw 0x6ffbddffefffffcf 0x9dbfef77ffbfffff 0xffffffffffffffff 0xffffffffffffffff

def z166 : W := mkw 0x0800013b680336c8 0x00200004eda00cdb 0xdc1087fff80ffffe 0x5f70421fffe03fff

def z167 : W := mkw 0x1bdce63920000000 0x006f7398e4800000 0x8bfffffff8000003 0xfe2fffffffe00000

def z168 : W := mkw 0x4ff0ddfbefbbffce 0x193fc377efbeefff 0xfff0ffffffffffff 0xffffc3ffffffffff

def z169 : W := mkw 0xf99ef63db0000000 0x03e67bd8f6c00000 0x801fff0ff8000000 0x72007ffc3fe00000

def z170 : W := mkw 0x0d90803b430996c0 0x00364200ed0c265b 0xff9080ffc70fffff 0x4ffe4203ff1c3fff

def z171 : W := mkw 0x00042b0000226000 0x200010ac00008980 0x0000ff000000f010 0x700003fc000003c0

def z172 : W := mkw 0x57ffffd7dfffff56 0xfd5fffff5f7ffffd 0xffffffffffffffff 0xffffffffffffffff

def z173 : W := mkw 0x04052b0007eee000 0x7c1014ac001fbb80 0x7c7fff0007fff032 0xf1f1fffc001fffc0

def z174 : W := mkw 0x426058d1c4b05b46 0x090981634712c16d 0x006078f1c0f00fcc 0xac0181e3c703c03f

def z175 : W := mkw 0x100d220000440000 0x6440348800011000 0x000f000000000000 0x00003c0000000000

def z176 : W := mkw 0x07d0cd0007aae000 0x181f4334001eab80 0x7ff0ff0007fff033 0xf1ffc3fc001fffc0

def z177 : W := mkw 0x17fdefc007fee900 0x7c5ff7bf001ffba4 0x7ffffff007ffffff 0xfdffffffc01fffff

def z178 : W := mkw 0x00273a86d8755e12 0xa0009cea1b61d578 0x806f788ff8f00e08 0xaa01bde23fe3c038

def z179 : W := mkw 0x2d3200ee02190d81 0x80b4c803b8086436 0xff9000fe070f0fef 0x0ffe4003f81c3c3f

def z180 : W := mkw 0x2db285ff6b1bbfc9 0x90b6ca17fdac6eff 0xff9087ffff0fffff 0x5ffe421ffffc3fff

def z181 : W := mkw 0x04010100024e2000 0x7410040400093880 0x10000000000f0020 0x0040000000003c00

def z182 : W := mkw 0x402210d7d8111f56 0x810088435f60447d 0x800000fff8000fcc 0x0e000003ffe0003f

def z183 : W := mkw 0x42e0d0d1c1009240 0x010b834347040249 0x6fe0f8f1c700ffdf 0xedbf83e3c71c03ff

def z184 : W := mkw 0x0000010248033600 0x0000000409200cd8 0x54000000000ffe38 0x0150000000003ff8

def z185 : W := mkw 0xbbdee62c30000000 0x02ef7b98b0c00000 0x8bffff0e38000003 0xf22ffffc38e00000

def z186 : W := mkw 0x0d17272e3a4f2498 0xb0345c9cb8e93c92 0x901f070e380f0020 0x12407c1c38e03c00

def z187 : W := mkw 0x09b6b6bdb0000000 0x0026dadaf6c00000 0x8bfffffff8000003 0xfe2fffffffe00000

def z188 : W := mkw 0x2f59006a06dd0d81 0x84bd6401a81b7436 0x7780007007ff0fed 0x05de0001c01ffc3f

def z189 : W := mkw 0x42e0d0d1c5909b46 0x090b83434716426d 0x238000f1c7000fcd 0x0c8e0003c71c003f

def z190 : W := mkw 0x2d3b00ee025d0d81 0x84b4ec03b8097436 0x901f00fe000f0fec 0x0e407c03f8003c3f

def z191 : W := mkw 0x00073b06d8677612 0xa0001cec1b619dd8 0x901fff0ff80ff030 0x72407ffc3fe03fc0

def z192 : W := mkw 0x17ddef024feff600 0x7c5f77bc093fbfd8 0xffffff8ffffffe3b 0xfbfffffe3ffffff8

def z193 : W := mkw 0xf26e72c490000000 0x03c9b9cb12400000 0x887fff8ff8000002 0xfa21fffe3fe00000

def z194 : W := mkw 0x0d373baeda7f7e92 0xa034dceebb69fdfa 0xffffffffffffffff 0xffffffffffffffff

def z195 : W := mkw 0x164d6b0007eee000 0x7c5935ac001fbb80 0x746f780007fff030 0xa1d1bde0001fffc0

def z196 : W := mkw 0x53fcf6d180000000 0x014ff3db46000000 0x0bfffff1c0000003 0xfc2fffffc7000000

def z197 : W := mkw 0xe8273bfff8777e12 0xa3a09cefffe1ddf8 0xdc7ffffff8fffe3a 0xff71ffffffe3fff8

def z198 : W := mkw 0x0023008600550c00 0x80008c0218015430 0xdc7f008e00ff0e2a 0x8b71fc023803fc38

def z199 : W := mkw 0x0007230618472410 0xa0001c8c18611c90 0x901f070e380f0020 0x12407c1c38e03c00

def z200 : W := mkw 0xf26e72c490000000 0x03c9b9cb12400000 0x006f780000000000 0xa001bde000000000

def z201 : W := mkw 0x3fffe6ee06dd0d81 0x84ffff9bb81b7436 0xfffffffe07ff0fef 0xfffffffff81ffc3f

def z202 : W := mkw 0xe82210fdb0000000 0x03a08843f6c00000 0x800000fff8000000 0x0e000003ffe00000

def z203 : W := mkw 0x0000000004900900 0x0000000000124024 0x6400000007f00fcc 0x01900000001fc03f

def z204 : W := mkw 0x175d270006ce2000 0x745d749c001b3880 0x7fff070007ff0023 0x91fffc1c001ffc00

def z205 : W := mkw 0x42c0d851c5a0d346 0x090b03614716834d 0x2380f871c700f1d5 0x648e03e1c71c03c7

def z206 : W := mkw 0x42e0ddd1edb2fb4e 0x190b837747b6cbed 0x6fe0fff1fff0ffdf 0xfdbf83ffc7ffc3ff

def z207 : W := mkw 0x00052a0000644000 0x200014a800019100 0x006f780000f00000 0xa001bde00003c000

def z208 : W := mkw 0x040109024ffffe12 0xfc100424093ffff8 0x7400000007fffe38 0x01d00000001ffff8

def z209 : W := mkw 0x0022108490000000 0x0000884212400000 0x8000008ff8000000 0x0a0000023fe00000

def z210 : W := mkw 0x0080801141009240 0x0002020045040249 0x00008001c000f010 0x40000200070003c0

def z211 : W := mkw 0x6ae2d8ffc5b1dfc7 0x89ab8b63ff16c77f 0xefe0f8ffc7f0ffdf 0xefbf83e3ff1fc3ff

def z212 : W := mkw 0x07d9c80007ecc000 0x0c1f6720001fb300 0x7ffff80007fff033 0xe1ffffe0001fffc0

def z213 : W := mkw 0x175d6a0006ec4000 0x6c5d75a8001bb100 0x7fff780007ff0023 0xa1fffde0001ffc00

def z214 : W := mkw 0x1fddef3927eee000 0x7c7f77bce49fbb80 0xfffffffffffff033 0xffffffffffffffc0

def z215 : W := mkw 0x3ffbc4ee07dd8d81 0xdcffef13b81f7636 0xffff00fe07ff0fef 0x8ffffc03f81ffc3f

def z216 : W := mkw 0x17dde70007cea000 0x7c5f779c001f3a80 0x339f0700070f0021 0x10ce7c1c001c3c00

def z217 : W := mkw 0x0022108490100812 0x8000884212404020 0x0000000000000000 0x0000000000000000

def z218 : W := mkw 0x37ffefc407fee901 0xfcdfffbf101ffba4 0x7fffff0007fff033 0xf1fffffc001fffc0

def z219 : W := mkw 0x153f3f86da7f7e12 0xf454fcfe1b69fdf8 0xdc7fff8ff8fffe3a 0xfb71fffe3fe3fff8

def z220 : W := mkw 0x111c260000000000 0x0044709800000000 0x001f070000000000 0x10007c1c00000000

def z221 : W := mkw 0x2ffa85ff6b0bb6c8 0x10bfea17fdac2edb 0xffff87ffff0fffff 0xdffffe1ffffc3fff

def z222 : W := mkw 0x17dce60007888000 0x5c5f7398001e2200 0x2bffff0007000003 0xf0affffc001c0000

def z223 : W := mkw 0xf2eef2d590000000 0x03cbbbcb56400000 0x0beff8f1c0000003 0xec2fbfe3c7000000

def z224 : W := mkw 0x57fdffd1c7fefb46 0x7d5ff7ff471ffbed 0x7ffffff1c7ffffff 0xfdffffffc71fffff

def z225 : W := mkw 0x00273b8490666000 0x20009cee12419980 0xdc7fff8ff8fff032 0xfb71fffe3fe3ffc0

def z226 : W := mkw 0x00243b80d8327a12 0x200090ee0360c9e8 0x4c60ff81f8f0fe1a 0xf93183fe07e3c3f8

def z227 : W := mkw 0x17ddee0007ecc000 0x7c5f77b8001fb300 0x23ef780007f00001 0xa08fbde0001fc000

def z228 : W := mkw 0xffd8c57b6b0bb6c8 0x13ff6315edac2edb 0xff9087ffff0fffff 0x5ffe421ffffc3fff

def z229 : W := mkw 0x0080c8000120c000 0x0802032000048300 0x0000f8000000f010 0x600003e0000003c0

def z230 : W := mkw 0x2d9b853f6b4fb6c9 0x94b66e14fdad3edb 0xff9f87ffff0fffff 0x5ffe7e1ffffc3fff

def z231 : W := mkw 0x0db6b7bffb0bb6c8 0x1036dadeffec2edb 0xffffffffff0fffff 0xfffffffffffc3fff

def z232 : W := mkw 0x0d90843b230984c8 0x10364210ec8c2613 0xff9000fe070f0fef 0x0ffe4003f81c3c3f

def z233 : W := mkw 0x1d1d272a2a4f2488 0x7474749ca8a93c92 0x901f070e380f0020 0x12407c1c38e03c00

def z234 : W := mkw 0x077900c006dc0900 0x041de403001b7024 0x7fff00f007ff0fef 0x8dfffc03c01ffc3f

def z235 : W := mkw 0x40273bd7d8777f56 0xa1009cef5f61ddfd 0xdc7ffffff8fffffe 0xff71ffffffe3ffff

def z236 : W := mkw 0x13ffff86d8777e12 0xa04ffffe1b61ddf8 0xdfffff8ff8fffe3b 0xfb7ffffe3fe3fff8

def z237 : W := mkw 0x6fd8c079078881c5 0x0dbf6301e41e2207 0x23800070070001c5 0x048e0001c01c0007

def z238 : W := mkw 0x082210bff8111eda 0x80208842ffe0447b 0x800000fff8000fcc 0x0e000003ffe0003f

def z239 : W := mkw 0x4080c01101008044 0x0902030044040201 0x0000000000000000 0x0000000000000000

def z240 : W := mkw 0xfbd8c47920000000 0x03ef6311e4800000 0x8b9087fff8000003 0x5e2e421fffe00000

def z241 : W := mkw 0xfffef6fdb7888000 0x5ffffbdbf6de2200 0xabffffffff000003 0xfeaffffffffc0000

def z242 : W := mkw 0x47f9d8d1c7fcdb46 0x0d1fe763471ff36d 0x7ffff8f1c7ffffff 0xedffffe3c71fffff

def z243 : W := mkw 0x0ff085fb6f9bbfc8 0x103fc217edbe6eff 0xfff087ffffffffff 0xdfffc21fffffffff

def z244 : W := mkw 0x00a09891c130da42 0x000282624704c369 0x6fe0f8f1c7f0ffdf 0xedbf83e3c71fc3ff

def z245 : W := mkw 0x040109024b7ffeda 0xb0100424092dfffb 0x7400000007fffffc 0x01d00000001fffff

def z246 : W := mkw 0x0002000618010410 0x8000080018600410 0x8000000e38000000 0x0200000038e00000

def z247 : W := mkw 0x026300c604d50d00 0x80098c0318135434 0xffff00fe07ff0fef 0x8ffffc03f81ffc3f

def z248 : W := mkw 0x2f7b00ff6edd1fc9 0x84bdec03fdbb747f 0xffff00ffffff0fef 0x8ffffc03fffffc3f

def z249 : W := mkw 0x2b7a00ec00000000 0x00ade803b0000000 0x8bff00fe00000003 0x8e2ffc03f8000000

def z250 : W := mkw 0xfffef7fffb0bb6c8 0x13fffbdfffec2edb 0xffffffffff0fffff 0xfffffffffffc3fff

def z251 : W := mkw 0x059085024b0bb600 0x10164214092c2ed8 0xff90878fff0ffe3b 0x5bfe421e3ffc3ff8

def z252 : W := mkw 0x05908511430ab240 0x10164214450c2ac9 0x7f9087f1c70fffff 0x5dfe421fc71c3fff

def z253 : W := mkw 0x4fd0c57b6f8bb7cc 0x193f4315edbe2edf 0xff9087ffff0fffff 0x5ffe421ffffc3fff

def z254 : W := mkw 0x42e1d9d3cdf7ff56 0xa90b87674f37dffd 0x7fe0f8f1c7ffffff 0xedff83e3c71fffff

def z255 : W := mkw 0x682210ffc0111fc7 0x81a08843ff00447f 0x800000ffc0000fcc 0x0e000003ff00003f

def z256 : W := mkw 0x17ffef8607ffec00 0xfc5fffbe181fffb0 0xffffff8e07fffe3b 0xfbfffffe381ffff8

def z257 : W := mkw 0x0d90853b6b0bb6c8 0x10364214edac2edb 0x9010870ff80ff030 0x5240421c3fe03fc0

def z258 : W := mkw 0x47f0ddd1c7bafb46 0x191fc377471eebed 0x7ff0fff1c7ffffff 0xfdffc3ffc71fffff

def z259 : W := mkw 0x02c5eb0005e6e000 0x280b17ac00179b80 0x7fffff0007fff033 0xf1fffffc001fffc0

def z260 : W := mkw 0xe82210fff8111e12 0x83a08843ffe04478 0x800000fff8000e08 0x0e000003ffe00038

def z261 : W := mkw 0xffd8c47927888000 0x5fff6311e49e2200 0x2380007007000001 0x048e0001c01c0000

def z262 : W := mkw 0x2fd8857b6f8bb7c9 0x14bf6215edbe2edf 0xff9087ffff0fffff 0x5ffe421ffffc3fff

def z263 : W := mkw 0x040001024b0bb6c8 0x10100004092c2edb 0x74000000070ffffc 0x01d00000001c3fff

def z264 : W := mkw 0x3fdfef2e07efe481 0xfcff7fbcb81fbf92 0xffffff0e07fff033 0xf3fffffc381fffc0

def z265 : W := mkw 0x040109024eff7f93 0xa4100424093bfdfe 0x7400000007fffffc 0x01d00000001fffff

def z266 : W := mkw 0x4080dd11e922f24e 0x1902037447a48bc9 0x0000ff01f800f010 0x700003fc07e003c0

def z267 : W := mkw 0xf26f7ac494e44000 0x6fc9bdeb12539100 0x006f780000f00000 0xa001bde00003c000

def z268 : W := mkw 0x2f7b00ec06cc0000 0x04bdec03b01b3000 0xffff00fe07ff0023 0x8ffffc03f81ffc00

def z269 : W := mkw 0x0027238618572c10 0xa0009c8e18615cb0 0xdc7f078e38ff0e2a 0x9b71fc1e38e3fc38

def z270 : W := mkw 0x0006220410000000 0x0000188810400000 0x801f070e38000000 0x12007c1c38e00000

def z271 : W := mkw 0xfbfffefdb4e44000 0x6feffffbf6d39100 0x8bfffffff8f00003 0xfe2fffffffe3c000

def z272 : W := mkw 0x00a7bb97d977fe52 0xa0029eee5f65dff9 0xffffffffffffffff 0xffffffffffffffff

def z273 : W := mkw 0x0358000000000000 0x000d600000000000 0x0bff000000000003 0x802ffc0000000000

def z274 : W := mkw 0x1084ef116922f248 0x784213bc45a48bc9 0x0000ff01f800f010 0x700003fc07e003c0

def z275 : W := mkw 0x42c0c05105808144 0x090b030144160205 0x23800070070001c5 0x048e0001c01c0007

def z276 : W := mkw 0x0db295bffb1bbeda 0x9036ca56ffec6efb 0xff9087ffff0fffff 0x5ffe421ffffc3fff

def z277 : W := mkw 0x00263a84d0305a02 0x000098ea1340c168 0xcc7fff8ff8f0fe1a 0xfb31fffe3fe3c3f8

def z278 : W := mkw 0x42e7fad5d5f4db56 0xa90b9feb5757d36d 0x6feff8f1c7f0ffdf 0xedbfbfe3c71fc3ff

def z279 : W := mkw 0x02e0d880c5b0da02 0x080b83620316c368 0x6fe0f881c7f0fe1b 0xe9bf83e2071fc3f8

def z280 : W := mkw 0xfbdee67d30000000 0x03ef7b99f4c00000 0x839f077e38000001 0x160e7c1df8e00000

def z281 : W := mkw 0x266b00c606dd0d81 0x8499ac03181b7436 0x746f000007ff0fec 0x81d1bc00001ffc3f

def z282 : W := mkw 0x05190000024c0000 0x0414640000093000 0x101f0000000f0020 0x00407c0000003c00

def z283 : W := mkw 0x0001000000440000 0x0000040000011000 0x5c7f000000ff0022 0x8171fc000003fc00

def z284 : W := mkw 0x075d2b0006ee6000 0x241d74ac001bb980 0x7fffff0007fff033 0xf1fffffc001fffc0

def z285 : W := mkw 0x46e1d9d1c7fefb46 0x7d1b8767471ffbed 0x7fe0f8f1c7ffffff 0xedff83e3c71fffff

def z286 : W := mkw 0x1fd8c53b6f8bb6c8 0x5c7f6314edbe2edb 0xff9087ffff0fffff 0x5ffe421ffffc3fff

def z287 : W := mkw 0x00263b84d8227212 0x200098ee136089c8 0x887fff8ff800f012 0xfa21fffe3fe003c0

def z288 : W := mkw 0x04000000030880c8 0x10100000000c2203 0x20000000070001c4 0x00800000001c0007

def z289 : W := mkw 0x12c4ef0005a2e000 0x784b13bc00168b80 0x6fe0ff0007f0f013 0xf1bf83fc001fc3c0

def z290 : W := mkw 0x0d3300ae025d0c80 0x8034cc02b8097432 0xffff00fe07ff0fef 0x8ffffc03f81ffc3f

def z291 : W := mkw 0x008081134903b640 0x000202044d240ed9 0xff9087ffff0fffff 0x5ffe421ffffc3fff

def z292 : W := mkw 0x00273a8690754c12 0xa0009cea1a41d530 0xdc7f788e00ff0e2a 0xab71fde23803fc38

def z293 : W := mkw 0xb918042820000000 0x02e46010a0800000 0x0000000000000000 0x0000000000000000

def z294 : W := mkw 0x2f7a00ec06880181 0x04bde803b01a2006 0xabff00fe070001c7 0x8eaffc03f81c0007

def z295 : W := mkw 0x0000080000204000 0x0000002000008100 0x4c60f80000f0f012 0xe13183e00003c3c0

def z296 : W := mkw 0x6ffffbffdfffffd7 0xadbfffefff7fffff 0xffffffffffffffff 0xffffffffffffffff

def z297 : W := mkw 0xd0a6f695b0000000 0x03429bda56c00000 0x887fff8ff8000002 0xfa21fffe3fe00000

def z298 : W := mkw 0x17d8cc0007a8c000 0x5c5f6330001ea300 0x6fe0f80007f0f013 0xe1bf83e0001fc3c0

def z299 : W := mkw 0x42e0d8d184b04906 0x090b83634612c124 0x0be0f8f1c0f00003 0xec2f83e3c703c000

def z300 : W := mkw 0x048085136b0bb6c8 0x101202144dac2edb 0x74008701ff0ffffc 0x51d0021c07fc3fff

def z301 : W := mkw 0x0d908439230880c8 0x10364210e48c2203 0xab9087ffff0001c7 0x5eae421ffffc0007

def z302 : W := mkw 0x4080d811c120d246 0x0902036047048349 0x6f80f8f1c700ffdf 0x6dbe03e3c71c03ff

def z303 : W := mkw 0x46e1d8d3c7fddfc7 0x8d1b87634f1ff77f 0x7fe0f8f1c7ffffff 0xedff83e3c71fffff

def z304 : W := mkw 0x00201080c0101a02 0x0000804203004068 0x00000081c0000e08 0x0800000207000038

def z305 : W := mkw 0xe9b294fdb0000000 0x03a6ca53f6c00000 0x8b9087fff8000003 0x5e2e421fffe00000

def z306 : W := mkw 0x0c00013b6b0bb6c8 0x10300004edac2edb 0xf40000ffff0ffffc 0x0fd00003fffc3fff

def z307 : W := mkw 0x2f7b00ee024d0481 0x84bdec03b8093412 0x9bff00fe000f0023 0x8e6ffc03f8003c00

def z308 : W := mkw 0x42e6f2d590000000 0x010b9bcb56400000 0x8bfffffff8000003 0xfe2fffffffe00000

def z309 : W := mkw 0x42e0d8d1c0305a02 0x010b83634700c168 0x4fe0f8f1c0f0fe1b 0xed3f83e3c703c3f8

def z310 : W := mkw 0xfbf8dcf9e5b0db46 0x0befe373e796c36d 0x6fe0f8f1c7f0ffdf 0xedbf83e3c71fc3ff

def z311 : W := mkw 0x1fd8c439278880c8 0x5c7f6310e49e2203 0x23800070070001c5 0x048e0001c01c0007

def z312 : W := mkw 0x2f7b05ee2edf2d89 0x94bdec17b8bb7cb6 0xffff07fe3fff0fef 0x9ffffc1ff8fffc3f

def z313 : W := mkw 0x2f7b01ee4fdfbfc9 0x94bdec07b93f7eff 0xffff00fe07ffffff 0x8ffffc03f81fffff

def z314 : W := mkw 0x42c0c05145809344 0x090b03014516024d 0x6f8080f1c700ffdf 0x4dbe0203c71c03ff

def z315 : W := mkw 0xfffff7fdb24e2000 0x77ffffdff6c93880 0x9bfffffff80f0023 0xfe6fffffffe03c00

def z316 : W := mkw 0x00072b0618676410 0xa0001cac18619d90 0xdc7fff0e38fff032 0xf371fffc38e3ffc0

def z317 : W := mkw 0x0000000248011600 0x0000000009200458 0x8000008ff8000e08 0x0a0000023fe00038

def z318 : W := mkw 0x0001090000666000 0x2000042400019980 0x5400000000fff030 0x015000000003ffc0

def z319 : W := mkw 0xe800007920000000 0x03a00001e4800000 0x0000007000000000 0x04000001c0000000

def z320 : W := mkw 0x402018d1c0305b46 0x010080634700c16d 0x4c60f8f1c0f0ffde 0xed3183e3c703c3ff

def z321 : W := mkw 0x0000001140001240 0x0000000045000049 0x000000f1c0000fcc 0x0c000003c700003f

def z322 : W := mkw 0x00000002480116c8 0x000000000920045b 0x0000000000000fcc 0x000000000000003f

def z323 : W := mkw 0x0080801100000000 0x0002020044000000 0x0b8080f1c0000003 0x4c2e0203c7000000

def z324 : W := mkw 0x077f3b86deff7e12 0xa41dfcee1b7bfdf8 0xffffff8ffffffe3b 0xfbfffffe3ffffff8

def z325 : W := mkw 0x2d1b002e024d0481 0x84b46c00b8093412 0x901f000e000f0020 0x02407c0038003c00

def z326 : W := mkw 0x0d10053b6a0b36c8 0x10344014eda82cdb 0x901007fff80f0fec 0x1e40401fffe03c3f

def z327 : W := mkw 0x04010002024d0481 0x8410040008093412 0x10000000000f0020 0x0040000000003c00

def z328 : W := mkw 0x3fffefec07eee000 0x7cffffbfb01fbb80 0xfffffffe07fff033 0xfffffffff81fffc0

def z329 : W := mkw 0x0d10012a4b0bb6c8 0x10344004a92c2edb 0xff9000fe070fffff 0x0ffe4003f81c3fff

def z330 : W := mkw 0x0084bf11f922f25a 0x300212fc47e48bc9 0x0000ff01f800f010 0x700003fc07e003c0

def z331 : W := mkw 0x42e4fbd1ddb2fb56 0x290b93ef4776cbed 0x6fe0fff1fff0ffdf 0xfdbf83ffc7ffc3ff

def z332 : W := mkw 0x0d918d3b6b7ffeda 0xb0364634edadfffb 0xff9087ffffffffff 0x5ffe421fffffffff

def z333 : W := mkw 0x02c0c81145a0d240 0x080b032045168349 0x6fe0f8f1c7f0ffdf 0xedbf83e3c71fc3ff

def z334 : W := mkw 0x026008c045b0db46 0x080980230116c36d 0x6fe000f007f0ffdf 0x8dbf8003c01fc3ff

def z335 : W := mkw 0xf26e7ac494b04906 0x0bc9b9eb1252c124 0x006f780000f00000 0xa001bde00003c000

def z336 : W := mkw 0x17ddef024ffffe12 0xfc5f77bc093ffff8 0x7fffff0007fffe3b 0xf1fffffc001ffff8

def z337 : W := mkw 0x175d6f0006ee6000 0x7c5d75bc001bb980 0x107f7f0000ff0020 0xb041fdfc0003fc00

def z338 : W := mkw 0x0000000000000000 0x0000000000000000 0x0000000000000000 0x0000000000000000

def z339 : W := mkw 0x13ddef0000666000 0x204f77bc00019980 0x5fffff0000fff033 0xf17ffffc0003ffc0

def z340 : W := mkw 0x0d90852a030ba480 0x10364214a80c2e92 0xff9087fe070fffff 0x5ffe421ff81c3fff

def z341 : W := mkw 0x282200ec00000000 0x00a08803b0000000 0x800000fe00000000 0x0e000003f8000000

def z342 : W := mkw 0x02673bc6dcf77f12 0xa0099cef1b73ddfc 0xffffffffffffffff 0xffffffffffffffff

def z343 : W := mkw 0x0990843920000000 0x00264210e4800000 0x0380007000000001 0x040e0001c0000000

def z344 : W := mkw 0xfffef6fdb30880c8 0x13fffbdbf6cc2203 0xabffffffff0001c7 0xfeaffffffffc0007

def z345 : W := mkw 0x0d97a73f7b4fb6d8 0xb0365e9cfded3edb 0xff9f87ffff0fffff 0x5ffe7e1ffffc3fff

def z346 : W := mkw 0x526d7ac084f44906 0x6d49b5eb0213d124 0x006f780000f00000 0xa001bde00003c000

def z347 : W := mkw 0x0000000248111e12 0x8000000009204478 0x0000000000000e08 0x0000000000000038

def z348 : W := mkw 0x00221186d8133e12 0x800088461b604cf8 0xdc10878ff80ffe3a 0x5b70421e3fe03ff8

def z349 : W := mkw 0xbd9ea73f7b0bb6c8 0x12f67a9cfdec2edb 0xff9f87ffff0fffff 0x5ffe7e1ffffc3fff

def z350 : W := mkw 0xfbfff7ffb8472410 0xa3efffdffee11c90 0x9bfffffff80f0023 0xfe6fffffffe03c00

def z351 : W := mkw 0x42c0c85145b0db46 0x090b03214516c36d 0x6780007007f0ffdd 0x059e0001c01fc3ff

def z352 : W := mkw 0x2fd88479278881c9 0x14bf6211e49e2207 0x23800070070001c5 0x048e0001c01c0007

def z353 : W := mkw 0x0880803b690196c8 0x00220200eda4065b 0xef8080ffff00ffdf 0x4fbe0203fffc03ff

def z354 : W := mkw 0xfffffffffb7ffeda 0xb3ffffffffedfffb 0xffffffffffffffff 0xffffffffffffffff

def z355 : W := mkw 0xffd8c479230880c8 0x13ff6311e48c2203 0x23800070070001c5 0x048e0001c01c0007

def z356 : W := mkw 0x0001090248777e12 0xa00004240921ddf8 0xdc10878ff8fffe3a 0x5b70421e3fe3fff8

def z357 : W := mkw 0x00273b86ddf7ff56 0xa8009cee1b77dffd 0xfc7fff8ffffffffe 0xfbf1fffe3fffffff

def z358 : W := mkw 0x040001020a0b2488 0x1010000408282c92 0x10000000000f0020 0x0040000000003c00

def z359 : W := mkw 0x000009000122e000 0x7800002400048b80 0x000000000000f010 0x00000000000003c0

def z360 : W := mkw 0x0d94bf3bfb2bf6da 0x303652fcefecafdb 0xff90ffffff0fffff 0x7ffe43fffffc3fff

def z361 : W := mkw 0x0d10052a6a0b3688 0x10344014a9a82cda 0xdc10878ff80ffe3a 0x5b70421e3fe03ff8

def z362 : W := mkw 0x00273a84d0745a12 0xa0009cea1341d168 0x4c6ff881c0f0fe1a 0xe931bfe20703c3f8

def z363 : W := mkw 0x0000010000022000 0x0000000400000880 0x5c108700000ff032 0x5170421c00003fc0

def z364 : W := mkw 0xd7ddff11b7eee000 0x7f5f77fc46dfbb80 0x7fffff01fffff033 0xf1fffffc07ffffc0

def z365 : W := mkw 0x2f7b00ec06dc0981 0x84bdec03b01b7026 0x23ef007007f001c5 0x848fbc01c01fc007

def z366 : W := mkw 0xfb7e76ecb0000000 0x03edf9dbb2c00000 0x807f7f0e38000000 0xb201fdfc38e00000

def z367 : W := mkw 0x0990843b680116c8 0x00264210eda0045b 0x8b9087fff8000fcf 0x5e2e421fffe0003f

def z368 : W := mkw 0x099085396902b248 0x10264214e5a40ac9 0x8b9087fff800f013 0x5e2e421fffe003c0

def z369 : W := mkw 0x0d90853b2a0b2488 0x10364214eca82c92 0x9b9087fff80f0023 0x5e6e421fffe03c00

def z370 : W := mkw 0xb93f3faef8777e12 0xa2e4fcfebbe1ddf8 0xdc7fff8ff8fffe3a 0xfb71fffe3fe3fff8

def z371 : W := mkw 0x0d10002802080080 0x00344000a0082002 0x23800070070001c5 0x048e0001c01c0007

def z372 : W := mkw 0x46e0d9d3cfbbffce 0x191b83674f3eefff 0x7fe0f8f1c7ffffff 0xedff83e3c71fffff

def z373 : W := mkw 0x2d1f232e1a4f2491 0xa4b47c8cb8693c92 0x901f070e380f0020 0x12407c1c38e03c00

def z374 : W := mkw 0x1518040002080000 0x5454601000082000 0x0000000000000000 0x0000000000000000

def z375 : W := mkw 0x10046a0000204000 0x684011a800008100 0x0000780000000000 0x200001e000000000

def z376 : W := mkw 0x0001080004e44000 0x6c00042000139100 0x0000000000f00000 0x000000000003c000

def z377 : W := mkw 0x00221886d8315e12 0x800088621b60c578 0xcc60f88ff8f0fe1a 0xeb3183e23fe3c3f8

def z378 : W := mkw 0x4080d01180000000 0x0102034046000000 0x0000f801c0000000 0x600003e007000000

def z379 : W := mkw 0x1485ef0007eee000 0x7c5217bc001fbb80 0x7400ff0007fff030 0x71d003fc001fffc0

def z380 : W := mkw 0xf26f7ac490744812 0xa3c9bdeb1241d120 0x006f780000f00000 0xa001bde00003c000

def z381 : W := mkw 0x08273bbff8777eda 0xa0209ceeffe1ddfb 0xdc7ffffff8fffffe 0xff71ffffffe3ffff

def z382 : W := mkw 0x0d10002a02090480 0x00344000a8082412 0x9010000e000f0020 0x0240400038003c00

def z383 : W := mkw 0x040101024fdfbfc9 0x94100404093f7eff 0x7400000007fffffc 0x01d00000001fffff

def z384 : W := mkw 0x00253b80c0767a02 0x200094ee0301d9e8 0x5c7fff81c0fffe3a 0xf971fffe0703fff8

def z385 : W := mkw 0x626b58c484f44907 0x8d89ad631213d124 0x006f780000f00000 0xa001bde00003c000

def z386 : W := mkw 0x13d8c40000000000 0x004f631000000000 0x0380000000000001 0x000e000000000000

def z387 : W := mkw 0x0000080005a0c000 0x0800002000168300 0x6400000007f0f010 0x01900000001fc3c0

def z388 : W := mkw 0x0023008400540800 0x80008c0210015020 0x006f000000f00000 0x8001bc000003c000

def z389 : W := mkw 0x2ffb84ff26dd0d81 0x84bfee13fc9b7436 0xffff87ffffff0fef 0xdffffe1ffffffc3f

def z390 : W := mkw 0x2802002e00010481 0x80a00800b8000412 0x8000000e00000000 0x0200000038000000

def z391 : W := mkw 0xd994f639b0000000 0x036653d8e6c00000 0x8b90fffff8000003 0x7e2e43ffffe00000

def z392 : W := mkw 0x6f7b58ee86fd4d87 0x8dbded63ba1bf536 0xffff78fe07ff0fef 0xaffffde3f81ffc3f

def z393 : W := mkw 0x0023098648777e12 0xa0008c261921ddf8 0xdc7f008e00fffe3a 0x8b71fc023803fff8

def z394 : W := mkw 0x42e0d8d185b0c946 0x090b83634616c325 0x23e0787007f001c5 0xa48f81e1c01fc007

def z395 : W := mkw 0x2f7a00ee06990d81 0x84bde803b81a6436 0xa38000fe07000fcd 0x0e8e0003f81c003f

def z396 : W := mkw 0x2d1b002e06dd0d81 0x84b46c00b81b7436 0xf41f000e07ff0fec 0x03d07c00381ffc3f

def z397 : W := mkw 0xfffffffffeff7f93 0xa7fffffffffbfdfe 0xffffffffffffffff 0xffffffffffffffff

def z398 : W := mkw 0x1594ef00032ae000 0x785653bc000cab80 0x7f90ff00070ff033 0x71fe43fc001c3fc0

def z399 : W := mkw 0x4bf0dcf9e5b0db46 0x092fc373e796c36d 0xeff0fffffff0ffdf 0xffbfc3ffffffc3ff

def z400 : W := mkw 0xffd8c47926880181 0x07ff6311e49a2006 0x23800070070001c5 0x048e0001c01c0007

def z401 : W := mkw 0x0423008606dd0d81 0x84108c02181b7436 0xfc7f008e07ff0fee 0x8bf1fc02381ffc3f

def z402 : W := mkw 0xfffff7ffffdfbfc9 0x97ffffdfffff7eff 0xffffffffffffffff 0xffffffffffffffff

def z403 : W := mkw 0x426058c084b04906 0x090981630212c124 0x6fe078f007f00fcf 0xadbf81e3c01fc03f

def z404 : W := mkw 0x000008004120d246 0x0800002001048349 0x000000000000f010 0x00000000000003c0

def z405 : W := mkw 0x42e7fbd7d8777e12 0xa10b9fef5f61ddf8 0xdffffffff8fffe3b 0xff7fffffffe3fff8

def z406 : W := mkw 0x4ff0d5fbeb0bb6c8 0x113fc357efac2edb 0xfff0ffffff0fffff 0xffffc3fffffc3fff

def z407 : W := mkw 0x17ddef1147eef240 0x7c5f77bc451fbbc9 0x7ffffff1c7ffffff 0xfdffffffc71fffff

def z408 : W := mkw 0x0000000040101b46 0x000000000100406d 0x0000000000000fcc 0x000000000000003f

def z409 : W := mkw 0x0027328690550c00 0x80009cca1a415430 0xdc7fff8ff8ff0e2a 0xfb71fffe3fe3fc38

def z410 : W := mkw 0x00052b0248777e12 0xa00014ac0921ddf8 0x5c7fff0000fffe3a 0xf171fffc0003fff8

def z411 : W := mkw 0x008085116902b248 0x1002021445a40ac9 0x6f8087f1ff00ffdf 0x5dbe021fc7fc03ff

def z412 : W := mkw 0x2d1b002e024d0481 0x84b46c00b8093412 0xff9f00fe070f0fef 0x0ffe7c03f81c3c3f

def z413 : W := mkw 0xf7ffffc497eee000 0x7fdfffff125fbb80 0x7fffff0007fff033 0xf1fffffc001fffc0

def z414 : W := mkw 0x00263286d8111e12 0x800098ca1b604478 0x887fff8ff8000e0a 0xfa21fffe3fe00038

def z415 : W := mkw 0x2b58006800000000 0x00ad6001a0000000 0x0380007000000001 0x040e0001c0000000

def z416 : W := mkw 0x0027338698472410 0xa0009cce1a611c90 0x987fff8ff80f0022 0xfa61fffe3fe03c00

def z417 : W := mkw 0xfffbc4ff26dd0d81 0x87ffef13fc9b7436 0xffff00fe07ff0fef 0x8ffffc03f81ffc3f

def z418 : W := mkw 0xeae2d8fdf5b0db46 0x0bab8b63f7d6c36d 0xefe0f8fffff0ffdf 0xefbf83e3ffffc3ff

def z419 : W := mkw 0x0db385bf6b5fbec8 0x9036ce16fdad7efb 0xffff87ffffffffff 0xdffffe1fffffffff

def z420 : W := mkw 0xfbdcf679b0000000 0x03ef73d9e6c00000 0x0380ff71f8000001 0x740e03fdc7e00000

def z421 : W := mkw 0x3d1f272e024f2481 0xf4f47c9cb8093c92 0x901f070e000f0020 0x12407c1c38003c00

def z422 : W := mkw 0x0d9085396b0ab2c8 0x10364214e5ac2acb 0x23808771ff00f1d5 0x548e021dc7fc03c7

def z423 : W := mkw 0x008085136903b648 0x100202144da40ed9 0xdc10878ff80ffe3a 0x5b70421e3fe03ff8

def z424 : W := mkw 0x57ddef5107eee144 0x7d5f77bd441fbb85 0x7fffff7007fff1f7 0xf5fffffdc01fffc7

def z425 : W := mkw 0xfbfefefdb4b04906 0x0beffbfbf6d2c124 0x8bfffffff8f00003 0xfe2fffffffe3c000

def z426 : W := mkw 0xf8a6f6fdb0000000 0x03e29bdbf6c00000 0x8000fffff8000000 0x7e0003ffffe00000

def z427 : W := mkw 0x17ddef0207ffed81 0xfc5f77bc081fffb6 0x7fffff0007ffffff 0xf1fffffc001fffff

def z428 : W := mkw 0x0000000200010400 0x0000000008000410 0xdc10008e000f0e2a 0x0b70400238003c38

def z429 : W := mkw 0x3fffffeedfffff93 0xfcffffffbb7ffffe 0xffffffffffffffff 0xffffffffffffffff

def z430 : W := mkw 0x04000100030aa000 0x10100004000c2a80 0x74000000070ff030 0x01d00000001c3fc0

def z431 : W := mkw 0x0400000202090480 0x0010000008082412 0x74000000070f0fec 0x01d00000001c3c3f

def z432 : W := mkw 0x3f7f6aee06fd4d81 0xecfdfdabb81bf536 0xffff78fe07ff0fef 0xaffffde3f81ffc3f

def z433 : W := mkw 0xfbfefefdf0305a02 0x03effbfbf7c0c168 0xcffffffff8f0fe1b 0xff3fffffffe3c3f8

def z434 : W := mkw 0x2a6200ee04910d81 0x80a98803b8124436 0xefe000fe07f00fcf 0x8fbf8003f81fc03f

def z435 : W := mkw 0x0990843961009240 0x00264210e5840249 0xef9087ffff00ffdf 0x5fbe421ffffc03ff

def z436 : W := mkw 0x0004230018022010 0x2000108c00600880 0x0000070038000000 0x1000001c00e00000

def z437 : W := mkw 0x0db09dbbeb3bfeca 0x1036c276efaceffb 0xfff0ffffffffffff 0xffffc3ffffffffff

def z438 : W := mkw 0xfbfef6fdf0101b46 0x03effbdbf7c0406d 0x8bfffffff8000fcf 0xfe2fffffffe0003f

def z439 : W := mkw 0xfffffffffffffe12 0xfffffffffffffff8 0xfffffffffffffe3b 0xfffffffffffffff8

def z440 : W := mkw 0x4084fb11d922f256 0x290213ec47648bc9 0x0000ff01f800f010 0x700003fc07e003c0

def z441 : W := mkw 0x0000080040305a02 0x000000200100c168 0x4400000000f0fe18 0x011000000003c3f8

def z442 : W := mkw 0x05b7bf86db7ffe12 0xb016defe1b6dfff8 0xffffff8ffffffe3b 0xfbfffffe3ffffff8

def z443 : W := mkw 0x05100500020a2000 0x1014401400082880 0x10100700000f0020 0x1040401c00003c00

def z444 : W := mkw 0x1fddef2a2fefe488 0x7c7f77bca8bfbf92 0xffffff0e3ffff033 0xf3fffffc38ffffc0

def z445 : W := mkw 0xff7f72ee96dd0d81 0x87fdfdcbba5b7436 0xffff78fe07ff0fef 0xaffffde3f81ffc3f

def z446 : W := mkw 0x6ffbc0ff07dd8dc5 0x8dbfef03fc1f7637 0xffff00fe07ff0fef 0x8ffffc03f81ffc3f

def z447 : W := mkw 0x2a6b00ee04d50d81 0x84a9ac03b8135436 0x806f00fe00f00fcc 0x8e01bc03f803c03f

def z448 : W := mkw 0x00263b86d8337e12 0xa00098ee1b60cdf8 0x8000ff8ff800fe18 0x7a0003fe3fe003f8

def z449 : W := mkw 0x0000090048227212 0x20000024012089c8 0x000000000000f010 0x00000000000003c0

def z450 : W := mkw 0x2ffb85ee07dfad81 0x94bfee17b81f7eb6 0xffff87fe07ffffff 0xdffffe1ff81fffff

def z451 : W := mkw 0x2f7b09ee4eff7f93 0xa4bdec27b93bfdfe 0xffff00fe07ffffff 0x8ffffc03f81fffff

def z452 : W := mkw 0x0240000004800000 0x0009000000120000 0x6fe0000007f00003 0x81bf8000001fc000

def z453 : W := mkw 0x0080800001008000 0x0002020000040200 0x6f8080000700f013 0x41be0200001c03c0

def z454 : W := mkw 0x0080841120000000 0x0002021044800000 0x00008701f8000000 0x5000021c07e00000

def z455 : W := mkw 0x0020188080304802 0x000080620200c120 0x0060780000f00000 0xa00181e00003c000

def z456 : W := mkw 0x00043a0090204012 0x200010e802408100 0x0000780000000000 0x200001e000000000

def z457 : W := mkw 0x2f7b18eec6fd5f83 0x84bdec63bb1bf57e 0xfffff8ffc7ffffff 0xefffffe3ff1fffff

def z458 : W := mkw 0xfffeffffffbbffce 0x1bfffbfffffeefff 0xffffffffffffffff 0xffffffffffffffff

def z459 : W := mkw 0x0401000006cc0000 0x04100400001b3000 0x7400000007ff0020 0x01d00000001ffc00

def z460 : W := mkw 0x17d9c40007cc8000 0x5c5f6710001f3200 0x7fff000007ff0023 0x81fffc00001ffc00

def z461 : W := mkw 0x0400000006880181 0x04100000001a2006 0x20000000070001c4 0x00800000001c0007

def z462 : W := mkw 0x0800003920000000 0x00200000e4800000 0x800000fff8000000 0x0e000003ffe00000

def z463 : W := mkw 0x2f7b00ee06dd0d81 0x84bdec03b81b7436 0x907f000e00ff0020 0x8241fc003803fc00

def z464 : W := mkw 0xfbfef6ffb0110d81 0x83effbdbfec04436 0x8bfffffff8000fcf 0xfe2fffffffe0003f

def z465 : W := mkw 0x02e7fb86ddf7fe12 0xa80b9fee1b77dff8 0xffffff8ffffffe3b 0xfbfffffe3ffffff8

def z466 : W := mkw 0x02c0c00000000000 0x000b030000000000 0x0be0f80000000003 0xe02f83e000000000

def z467 : W := mkw 0xe82210fdf0101b46 0x03a08843f7c0406d 0x800000fff8000fcc 0x0e000003ffe0003f

def z468 : W := mkw 0xfbfef7fff8033600 0x03effbdfffe00cd8 0xdffffffff80ffe3b 0xff7fffffffe03ff8

def z469 : W := mkw 0xfbfefffdb122e000 0x7beffbfff6c48b80 0x8bfffffff800f013 0xfe2fffffffe003c0

def z470 : W := mkw 0xd2e4f6d1b0000000 0x034b93db46c00000 0x0be0fff1f8000003 0xfc2f83ffc7e00000

def z471 : W := mkw 0x2f7f2bee06ff6d81 0xa4bdfcafb81bfdb6 0xfffffffe07ffffff 0xfffffffff81fffff

def z472 : W := mkw 0x0190840000000000 0x0006421000000000 0x0b90870000000003 0x502e421c00000000

def z473 : W := mkw 0x00273b8698776c12 0xa0009cee1a61ddb0 0x907f7f0e38ff0020 0xb241fdfc38e3fc00

def z474 : W := mkw 0x10a7ff86d977fe12 0xf8429ffe1b65dff8 0xdc7fff8ff8fffe3a 0xfb71fffe3fe3fff8

def z475 : W := mkw 0x0758000006880000 0x041d6000001a2000 0x2380000007000001 0x008e0000001c0000

def z476 : W := mkw 0x57f8dcd1c7b8db46 0x5d5fe373471ee36d 0x6fe0f8f1c7f0ffdf 0xedbf83e3c71fc3ff

def z477 : W := mkw 0x57fdffc087fee906 0x7d5ff7ff021ffba4 0x7fffff0007fff033 0xf1fffffc001fffc0

def z478 : W := mkw 0x0759000206dd0d81 0x841d6400081b7436 0x7fff000007ff0fef 0x81fffc00001ffc3f

def z479 : W := mkw 0xfbfffefdb0744812 0xa3effffbf6c1d120 0x8bfffffff8f00003 0xfe2fffffffe3c000

def z480 : W := mkw 0x0d90843b6b0996c8 0x10364210edac265b 0xa38000ffff000fcd 0x0e8e0003fffc003f

def z481 : W := mkw 0x0000050028022008 0x1000001400a00880 0x0000070038000000 0x1000001c00e00000

def z482 : W := mkw 0x0000000040001200 0x0000000001000048 0x4c008081c000fe1a 0x49300202070003f8

def z483 : W := mkw 0x2f7f23ee1edf2d91 0xa4bdfc8fb87b7cb6 0xffff07fe3fff0fef 0x9ffffc1ff8fffc3f

def z484 : W := mkw 0x0910002800000000 0x00244000a0000000 0x8b9000fe00000003 0x0e2e4003f8000000

def z485 : W := mkw 0xe82210fff80116c8 0x03a08843ffe0045b 0x800000fff8000fcc 0x0e000003ffe0003f

def z486 : W := mkw 0x0240004004800100 0x0009000100120004 0x23800070070001c5 0x048e0001c01c0007

def z487 : W := mkw 0xfbfef6fdb5808144 0x0beffbdbf6d60205 0xabffffffff0001c7 0xfeaffffffffc0007

def z488 : W := mkw 0x5084ff11c122f246 0x794213fc47048bc9 0x0000ff01c000f010 0x700003fc070003c0

def z489 : W := mkw 0x42e0c0d105908944 0x090b830344164225 0x6fe000f007f00fcf 0x8dbf8003c01fc03f

def z490 : W := mkw 0x0990853b68033600 0x00264214eda00cd8 0xdf9087fff80ffe3b 0x5f7e421fffe03ff8

def z491 : W := mkw 0x17fdff80c7fefa02 0x7c5ff7fe031ffbe8 0x7fffff81c7fffe3b 0xf9fffffe071ffff8

def z492 : W := mkw 0x0023018648573e00 0x80008c0619215cf8 0xdc7f878ff8fffe3a 0xdb71fe1e3fe3fff8

def z493 : W := mkw 0x226a00c400000000 0x0089a80310000000 0x006f000000000000 0x8001bc0000000000

def z494 : W := mkw 0x2f5b002e06cd0481 0x84bd6c00b81b3412 0xffff000e07ff0023 0x83fffc00381ffc00

def z495 : W := mkw 0x059085024b0bb6c8 0x10164214092c2edb 0x7f908700070fffff 0x51fe421c001c3fff

def z496 : W := mkw 0x2800006800000181 0x00a00001a0000006 0x00000070000001c4 0x04000001c0000007

def z497 : W := mkw 0x0007230658473610 0xa0001c8c19611cd8 0xdc1f878ff80ffe3a 0x5b707e1e3fe03ff8

def z498 : W := mkw 0x4ae0d8fbedb1dfce 0x092b8363efb6c77f 0xefe0f8fffff0ffdf 0xefbf83e3ffffc3ff

def z499 : W := mkw 0x151f27061a4f2410 0xf4547c9c18693c90 0x901f070e380f0020 0x12407c1c38e03c00

def z500 : W := mkw 0x0d10012a4a0b3680 0x00344004a9282cda 0xff9087ffff0fffff 0x5ffe421ffffc3fff

def z501 : W := mkw 0x6f7b10ffc6dd1fc7 0x85bdec43ff1b747f 0xffff00ffc7ff0fef 0x8ffffc03ff1ffc3f

def z502 : W := mkw 0x2b7f3beed8777e12 0xa0adfcefbb61ddf8 0xdffffffff8fffe3b 0xff7fffffffe3fff8

def z503 : W := mkw 0x0d908439630892c8 0x10364210e58c224b 0x6f8080f1c700ffdf 0x4dbe0203c71c03ff

def z504 : W := mkw 0x0d11002a06dd0d81 0x84344400a81b7436 0xff9000fe07ff0fef 0x0ffe4003f81ffc3f

def z505 : W := mkw 0x2b7a00ee00110d81 0x80ade803b8004436 0x8bff00fe00000fcf 0x8e2ffc03f800003f

def z506 : W := mkw 0xd084f711f902b248 0x134213dc47e40ac9 0x0000ff01f800f010 0x700003fc07e003c0

def z507 : W := mkw 0x0fd0cd3b6fabf6c8 0x183f4334edbeafdb 0xfff0ffffffffffff 0xffffc3ffffffffff

def z508 : W := mkw 0x6bfad0fd80000000 0x01afeb43f6000000 0x8bfff8ffc0000003 0xee2fffe3ff000000

def z509 : W := mkw 0x17dde700024e2000 0x745f779c00093880 0x1bffff00000f0023 0xf06ffffc00003c00

def z510 : W := mkw 0x1084ff00d922f212 0x784213fc03648bc8 0x0000ff01f800f010 0x700003fc07e003c0

def z511 : W := mkw 0x53fcfed1c5b0db46 0x094ff3fb4716c36d 0x6ffffff1c7f0ffdf 0xfdbfffffc71fc3ff

def z512 : W := mkw 0x00231886c0755e02 0x80008c621b01d578 0xdc7ff88fc0fffe3a 0xeb71ffe23f03fff8

def z513 : W := mkw 0x0d91853b6fdfbfc9 0x94364614edbf7eff 0xff9087ffffffffff 0x5ffe421fffffffff

def z514 : W := mkw 0xdd94f73bfb0bb6c8 0x137653dcefec2edb 0xff90ffffff0fffff 0x7ffe43fffffc3fff

def z515 : W := mkw 0xfbfff6fdb4d40901 0x87efffdbf6d35024 0x8bfffffff8f00003 0xfe2fffffffe3c000

def z516 : W := mkw 0xb00e220410000000 0x02c0388810400000 0x000f000000000000 0x00003c0000000000

def z517 : W := mkw 0x151d2f0007eee000 0x7c5474bc001fbb80 0x741f070007fff030 0x11d07c1c001fffc0

def z518 : W := mkw 0x42c0c05100000000 0x010b030144000000 0x0380007000000001 0x040e0001c0000000

def z519 : W := mkw 0x402010c080100906 0x0100804302004024 0x0000000000000000 0x0000000000000000

def z520 : W := mkw 0xfbfef6fff80116c8 0x03effbdbffe0045b 0x8bfffffff8000fcf 0xfe2fffffffe0003f

def z521 : W := mkw 0x08000039200000c8 0x00200000e4800003 0x00000070000001c4 0x04000001c0000007

def z522 : W := mkw 0x0004320090000000 0x000010c802400000 0x0000ff01f8000000 0x700003fc07e00000

def z523 : W := mkw 0x0800002a28010488 0x00200000a8a00412 0x8000000e38000000 0x0200000038e00000

def z524 : W := mkw 0x0d918d3b6feff6c8 0x7c364634edbfbfdb 0xff9087ffffffffff 0x5ffe421fffffffff

def z525 : W := mkw 0x0f59002a06cd0480 0x043d6400a81b3412 0xffff00fe07ff0fef 0x8ffffc03f81ffc3f

def z526 : W := mkw 0x00273b84d8767a12 0xa0009cee1361d9e8 0x006fff01f8f0f010 0xf001bffc07e3c3c0

def z527 : W := mkw 0x7fffffffc7ffffc7 0xfdffffffff1fffff 0xffffffffc7ffffff 0xffffffffff1fffff

def z528 : W := mkw 0xfffffefff7fddfc7 0x8ffffffbffdff77f 0xffffffffffffffff 0xffffffffffffffff

def z529 : W := mkw 0x4000005100000144 0x0100000144000005 0x00000070000001c4 0x04000001c0000007

def z530 : W := mkw 0x0d373faefa7f7e9a 0xb034dcfebbe9fdfa 0xdc7fff8ff8fffe3a 0xfb71fffe3fe3fff8

def z531 : W := mkw 0xf2eefad5d5b0db46 0x0bcbbbeb5756c36d 0x6feff8f1c7f0ffdf 0xedbfbfe3c71fc3ff

def z532 : W := mkw 0xeb7a10fdb0000000 0x03ade843f6c00000 0x8bff00fff8000003 0x8e2ffc03ffe00000

def z533 : W := mkw 0x42e0d8d185a0c000 0x090b836346168300 0x6fe0f8f1c7f0f013 0xedbf83e3c71fc3c0

def z534 : W := mkw 0x026018c0c4b05b02 0x000980630312c16c 0x6fe0f8f1c7f0ffdf 0xedbf83e3c71fc3ff

def z535 : W := mkw 0xfbfac4fd20000000 0x03efeb13f4800000 0x8bff00fe00000003 0x8e2ffc03f8000000

def z536 : W := mkw 0x4ff0d8fbc7b9dfc6 0x093fc363ef1ee77f 0xfff0f8ffc7ffffff 0xefffc3e3ff1fffff

def z537 : W := mkw 0xbb7e26ec30000000 0x02edf89bb0c00000 0x8bff07fe38000003 0x9e2ffc1ff8e00000

def z538 : W := mkw 0x42e2d8d7ddb1df56 0x890b8b635f76c77d 0xefe0f8fffff0ffdf 0xefbf83e3ffffc3ff

def z539 : W := mkw 0x282210eed8111f93 0x80a08843bb60447e 0x800000fff8000fcc 0x0e000003ffe0003f

def z540 : W := mkw 0x226f3bc6dcf77f13 0xa489bcef1b73ddfc 0xdc7fff8ff8fffe3a 0xfb71fffe3fe3fff8

def z541 : W := mkw 0x42e3d8d7c5f5df46 0x890b8f635f17d77d 0xfffff8ffc7ffffff 0xefffffe3ff1fffff

def z542 : W := mkw 0x17dfef061fefe410 0xfc5f7fbc187fbf90 0xffffff0e3ffff033 0xf3fffffc38ffffc0

def z543 : W := mkw 0x52edfad1c5f4db46 0x6d4bb7eb4717d36d 0x6feff8f1c7f0ffdf 0xedbfbfe3c71fc3ff

def z544 : W := mkw 0x282200ff68111fc9 0x80a08803fda0447f 0x800000fff8000fcc 0x0e000003ffe0003f

def z545 : W := mkw 0x3fd8c46807888181 0x5cff6311a01e2206 0x23800070070001c5 0x048e0001c01c0007

def z546 : W := mkw 0x42e0d8d1c120d246 0x090b836347048349 0x0be0f8f1c000f013 0xec2f83e3c70003c0

def z547 : W := mkw 0x3fffefff6fffffc9 0xfcffffbffdbfffff 0xffffffffffffffff 0xffffffffffffffff

def z548 : W := mkw 0x482010fbe8111fce 0x01208043efa0447f 0x800000fff8000fcc 0x0e000003ffe0003f

def z549 : W := mkw 0x4ff7ffffffffffde 0xb93fdfffffffffff 0xffffffffffffffff 0xffffffffffffffff

def z550 : W := mkw 0x1fddef3927eee0c8 0x7c7f77bce49fbb83 0x7fffff7007fff1f7 0xf5fffffdc01fffc7

def z551 : W := mkw 0x17dcef0007aae000 0x7c5f73bc001eab80 0x2380ff000700f011 0x708e03fc001c03c0

def z552 : W := mkw 0x0001000200550c00 0x8000040008015430 0x5400000000ff0e28 0x015000000003fc38

def z553 : W := mkw 0x2ffb80ff47dd9fc1 0x84bfee03fd1f767f 0xffff80ffc7ffffff 0xcffffe03ff1fffff

def z554 : W := mkw 0x0007220410440010 0xa0001c8810411000 0x000f000000000000 0x00003c0000000000

def z555 : W := mkw 0x40001011c0001246 0x0100004047000049 0x00000001c0000000 0x0000000007000000

def z556 : W := mkw 0x2d1b052e2a4f2489 0x94b46c14b8a93c92 0x901f070e380f0020 0x12407c1c38e03c00

def z557 : W := mkw 0x52e4ffd1c5b2fb46 0x794b93ff4716cbed 0x6fe0fff1c7f0ffdf 0xfdbf83ffc71fc3ff

def z558 : W := mkw 0xd3dcf611b0000000 0x034f73d846c00000 0x0bffff01f8000003 0xf02ffffc07e00000

def z559 : W := mkw 0x282300ee00550d81 0x80a08c03b8015436 0xdc7f00fe00ff0fee 0x8f71fc03f803fc3f

def z560 : W := mkw 0x0001010208472410 0xa000040408211c90 0x10000000000f0020 0x0040000000003c00

def z561 : W := mkw 0x0026328490000000 0x000098ca12400000 0x006f780000000000 0xa001bde000000000

def z562 : W := mkw 0x17ffff8497eee000 0x7c5ffffe125fbb80 0xffffff8ffffff033 0xfbfffffe3fffffc0

def z563 : W := mkw 0xfbfef6fdf1009240 0x03effbdbf7c40249 0xefffffffff00ffdf 0xffbffffffffc03ff

def z564 : W := mkw 0x00201982c8337e02 0x000080660b20cdf8 0xdc70ff8ff8fffe3a 0xfb71c3fe3fe3fff8

def z565 : W := mkw 0x402018d1c5b0db46 0x090080634716c36d 0x640000f1c7f0ffdc 0x0d900003c71fc3ff

def z566 : W := mkw 0x2f7800e806980981 0x04bde003a01a6026 0x6fe000f007f00fcf 0x8dbf8003c01fc03f

def z567 : W := mkw 0x00043b02d8237612 0x200010ec0b608dd8 0xdc10ff8ff80ffe3a 0x7b7043fe3fe03ff8

def z568 : W := mkw 0x0080881145b0db46 0x080202204516c36d 0x6f8080f1c7f0ffdf 0x4dbe0203c71fc3ff

def z569 : W := mkw 0x04273b86dffffe12 0xfc109cee1b7ffff8 0xfc7fff8ffffffe3a 0xfbf1fffe3ffffff8

def z570 : W := mkw 0xa802002c30000000 0x02a00800b0c00000 0x8000000e38000000 0x0200000038e00000

def z571 : W := mkw 0x0401080247fddfc7 0x8c100420091ff77f 0x7400000007fffffc 0x01d00000001fffff

def z572 : W := mkw 0xe82210ffb0110d81 0x83a08843fec04436 0x800000fff8000fcc 0x0e000003ffe0003f

def z573 : W := mkw 0x077b008606dd0c00 0x841dec02181b7430 0xffff008e07ff0e2b 0x8bfffc02381ffc38

def z574 : W := mkw 0x6ff8d8f9c7b8dbc7 0x0dbfe363e71ee36f 0x6fe0f8f1c7f0ffdf 0xedbf83e3c71fc3ff

def z575 : W := mkw 0x42e0d9d3cdb3ff46 0x090b83674f36cffd 0xfff0ffffffffffff 0xffffc3ffffffffff

def z576 : W := mkw 0xd080c41120000000 0x0342031044800000 0x0000000000000000 0x0000000000000000

def z577 : W := mkw 0x62ebd8d5c5f4db47 0x8d8baf635717d36d 0x6feff8f1c7f0ffdf 0xedbfbfe3c71fc3ff

def z578 : W := mkw 0x28273beed8777f93 0xa0a09cefbb61ddfe 0xdc7ffffff8fffffe 0xff71ffffffe3ffff

def z579 : W := mkw 0x0590840003088000 0x10164210000c2200 0x2380000007000001 0x008e0000001c0000

def z580 : W := mkw 0xf2eef6d5b0000000 0x03cbbbdb56c00000 0x006fff01f8000000 0xf001bffc07e00000

def z581 : W := mkw 0x17dde60006cc0000 0x045f7798001b3000 0x7fffff0007ff0023 0xf1fffffc001ffc00

def z582 : W := mkw 0x0000010208032400 0x0000000408200c90 0x9010070e380f0020 0x1240401c38e03c00

def z583 : W := mkw 0x2f5b006e06cd0581 0x84bd6c01b81b3416 0xb39f007e070f01e5 0x06ce7c01f81c3c07

def z584 : W := mkw 0x0d10003b6a0916c8 0x00344000eda8245b 0xff9000ffff0f0fef 0x0ffe4003fffc3c3f

def z585 : W := mkw 0x42e0d8d1c5b0db46 0x090b83634716c36d 0x0060f801c0f0f010 0xe00183e00703c3c0

def z586 : W := mkw 0x040009024fbbffce 0x18100024093eefff 0x7400000007fffffc 0x01d00000001fffff

def z587 : W := mkw 0x0080801101008040 0x0002020044040201 0x23800070070001c5 0x048e0001c01c0007

def z588 : W := mkw 0x2f59006806cc0181 0x04bd6401a01b3006 0x7fff007007ff01e7 0x85fffc01c01ffc07

def z589 : W := mkw 0x00a7bf97f977fe5a 0xb0029efe5fe5dff9 0xdc7fff8ff8fffe3a 0xfb71fffe3fe3fff8

def z590 : W := mkw 0x426058c0c4b05b06 0x090981630312c16c 0x4c60f881c0f0fe1a 0xe93183e20703c3f8

def z591 : W := mkw 0x0d908539230aa000 0x10364214e48c2a80 0xff9087ffff0ff033 0x5ffe421ffffc3fc0

def z592 : W := mkw 0x0d90843b22090480 0x00364210ec882412 0xff9087ffff0f0fef 0x5ffe421ffffc3c3f

def z593 : W := mkw 0x0759090007eee000 0x7c1d6424001fbb80 0x7fff000007fff033 0x81fffc00001fffc0

def z594 : W := mkw 0xfbfef7fdf902b248 0x13effbdff7e40ac9 0x8bfffffff800f013 0xfe2fffffffe003c0

def z595 : W := mkw 0x0001000004d40901 0x8400040000135024 0x0000000000f00000 0x000000000003c000

def z596 : W := mkw 0x17d9cd0007eee000 0x7c5f6734001fbb80 0x7780000007fff031 0x01de0000001fffc0

def z597 : W := mkw 0xf3fef6c490000000 0x03cffbdb12400000 0x0bffff0000000003 0xf02ffffc00000000

def z598 : W := mkw 0x1080c40001008000 0x5842031000040200 0x0000000000000000 0x0000000000000000

def z599 : W := mkw 0x0910042820000000 0x00244010a0800000 0x8010070e38000000 0x1200401c38e00000

def z600 : W := mkw 0x2d3f3baeda7f7e93 0xa4b4fceebb69fdfa 0xdc7fff8ff8fffe3a 0xfb71fffe3fe3fff8

def z601 : W := mkw 0x02c0c00005808000 0x080b030000160200 0x2380000007000001 0x008e0000001c0000

def z602 : W := mkw 0x2c2300ee06dd0d81 0x84b08c03b81b7436 0xf40000fe07ff0fec 0x0fd00003f81ffc3f

def z603 : W := mkw 0xd084ff11f8227212 0x234213fc47e089c8 0x0000ff01f800f010 0x700003fc07e003c0

def z604 : W := mkw 0x040001024b0bb6c8 0x10100004092c2edb 0xfc10878fff0ffffe 0x5bf0421e3ffc3fff

def z605 : W := mkw 0x0401090047fefb46 0x7c100424011ffbed 0x7400000007fffffc 0x01d00000001fffff

def z606 : W := mkw 0xedb295fffb0bb6c8 0x13b6ca57ffec2edb 0xff9087ffff0fffff 0x5ffe421ffffc3fff

def z607 : W := mkw 0x42e0d0d184900900 0x010b834346124024 0x6fe0f8f1c7f00fcf 0xedbf83e3c71fc03f

def z608 : W := mkw 0x2248004004800101 0x0489200100120004 0x0000000000000000 0x0000000000000000

def z609 : W := mkw 0x00273b8490766812 0xa0009cee1241d9a0 0x5c7fff0000fff032 0xf171fffc0003ffc0

def z610 : W := mkw 0x0d10052a6b0bb6c8 0x10344014a9ac2edb 0xf410070e3f0ffffc 0x13d0401c38fc3fff

def z611 : W := mkw 0xfbd8c47925808144 0x0bef6311e4960205 0x23800070070001c5 0x048e0001c01c0007

def z612 : W := mkw 0x0d90853b2b0ba4c8 0x10364214ecac2e93 0xb390077e3f0f01e5 0x16ce401df8fc3c07

def z613 : W := mkw 0x00211982c8777e12 0xa00084660b21ddf8 0x5c60f881c0fffe3a 0xe97183e20703fff8

def z614 : W := mkw 0x00273a8490744812 0xa0009cea1241d120 0x887fff8ff8f00002 0xfa21fffe3fe3c000

def z615 : W := mkw 0x2b7a00ec04900900 0x00ade803b0124024 0xefff00fe07f00fcf 0x8fbffc03f81fc03f

def z616 : W := mkw 0xfa6e72fdb0000000 0x03e9b9cbf6c00000 0x806f78fff8000000 0xae01bde3ffe00000

def z617 : W := mkw 0xd0a7ff97f8777e12 0xa3429ffe5fe1ddf8 0xdc7fff8ff8fffe3a 0xfb71fffe3fe3fff8

def z618 : W := mkw 0x2b7b00ee00550c00 0x80adec03b8015430 0xdfff00fe00ff0e2b 0x8f7ffc03f803fc38

def z619 : W := mkw 0x0000001168001248 0x0000000045a00049 0x00000001f8000000 0x0000000007e00000

def z620 : W := mkw 0x0f7000ea06990d80 0x003dc003a81a6436 0xfff000fe07ff0fef 0x8fffc003f81ffc3f

def z621 : W := mkw 0x0000010048023200 0x00000004012008c8 0x00008701f800f010 0x5000021c07e003c0

def z622 : W := mkw 0x02e080d145909b40 0x000b82034516426d 0x6fe080f1c7f0ffdf 0xcdbf8203c71fc3ff

def z623 : W := mkw 0xfb7e72ec90000000 0x03edf9cbb2400000 0x8bff78fe00000003 0xae2ffde3f8000000

def z624 : W := mkw 0x2f7b09ee07ffed81 0xfcbdec27b81fffb6 0xffff00fe07ffffff 0x8ffffc03f81fffff

def z625 : W := mkw 0x4fd0c479278881cc 0x193f4311e49e2207 0x23800070070001c5 0x048e0001c01c0007

def z626 : W := mkw 0x002000c000100900 0x0000800300004024 0x000000f000000fcc 0x0c000003c000003f

def z627 : W := mkw 0xfbf8d4f9a0000000 0x03efe353e6800000 0x0be0f8f1c0000003 0xec2f83e3c7000000

def z628 : W := mkw 0x124c620000000000 0x0049318800000000 0x006f780000000000 0xa001bde000000000

def z629 : W := mkw 0x0d90852a2b0ba488 0x10364214a8ac2e92 0xff90870e3f0ff033 0x53fe421c38fc3fc0

def z630 : W := mkw 0x09b7bfbff8777e12 0xa026defeffe1ddf8 0xdffffffff8fffe3b 0xff7fffffffe3fff8

def z631 : W := mkw 0x57fdffd187eee000 0x7d5ff7ff461fbb80 0x7ffffff1c7fff033 0xfdffffffc71fffc0

def z632 : W := mkw 0x202200c400100901 0x8080880310004024 0x0000000000000000 0x0000000000000000

def z633 : W := mkw 0x2bfa84fd20000000 0x00afea13f4800000 0x8bff87fff8000003 0xde2ffe1fffe00000

def z634 : W := mkw 0x02e0c8c005b0c900 0x080b83230016c324 0x6fe0f8f007f0ffdf 0xedbf83e3c01fc3ff

def z635 : W := mkw 0xb91f272e38472410 0xa2e47c9cb8e11c90 0x901f070e380f0020 0x12407c1c38e03c00

def z636 : W := mkw 0x0800002a00010480 0x00200000a8000412 0x800000fe00000fcc 0x0e000003f800003f

def z637 : W := mkw 0x2ffb84ff27dd8dc9 0x94bfee13fc9f7637 0xffff00fe07ff0fef 0x8ffffc03f81ffc3f

def z638 : W := mkw 0x00001800c0205202 0x0000006003008148 0x0000f801c000f010 0x600003e0070003c0

def z639 : W := mkw 0x40a090d1c1109b46 0x010282434704426d 0x6f8080f1c700ffdf 0x4dbe0203c71c03ff

def z640 : W := mkw 0xfffef6ffb2090480 0x03fffbdbfec82412 0xffffffffff0f0fef 0xfffffffffffc3c3f

def z641 : W := mkw 0x4db095fbeb1bbfce 0x1136c257efac6eff 0xff9087ffff0fffff 0x5ffe421ffffc3fff

def z642 : W := mkw 0x0d10042822080088 0x10344010a0882002 0x0000000000000000 0x0000000000000000

def z643 : W := mkw 0x40a0d891c130da46 0x090283624704c369 0x4c60f881c0f0fe1a 0xe93183e20703c3f8

def z644 : W := mkw 0xb99ea63d30000000 0x02e67a98f4c00000 0x8b9f87fff8000003 0x5e2e7e1fffe00000

def z645 : W := mkw 0x1fffffbffffffeda 0xfc7ffffefffffffb 0xffffffffffffffff 0xffffffffffffffff

def z646 : W := mkw 0x226b00c604d50d01 0x8489ac0318135434 0xdc7f008e00ff0e2a 0x8b71fc023803fc38

def z647 : W := mkw 0x0249000004c40000 0x0409240000131000 0x006f000000f00000 0x8001bc000003c000

def z648 : W := mkw 0x426058c0c5b0db46 0x090981630316c36d 0x6460780007f0ffdc 0xa19181e0001fc3ff

def z649 : W := mkw 0x17dce700030aa000 0x105f739c000c2a80 0x7fffff00070ff033 0xf1fffffc001c3fc0

def z650 : W := mkw 0x00272b8600776c00 0xa0009cae1801ddb0 0xdc7fff8e00fffe3a 0xfb71fffe3803fff8

def z651 : W := mkw 0x2d18002802080081 0x04b46000a0082002 0x0000000000000000 0x0000000000000000

def z652 : W := mkw 0x42677bc6dcf77f16 0xa9099def1b73ddfc 0xdc7fff8ff8fffe3a 0xfb71fffe3fe3fff8

def z653 : W := mkw 0xd084fe11f120d246 0x0b4213f847c48349 0x0000ff01f800f010 0x700003fc07e003c0

def z654 : W := mkw 0x00201880c5b0db46 0x080080620316c36d 0x6c60f881c7f0ffde 0xe9b183e2071fc3ff

def z655 : W := mkw 0x2fffbfffffffffdb 0xb4bffeffffffffff 0xffffffffffffffff 0xffffffffffffffff

def z656 : W := mkw 0x0000000041009240 0x0000000001040249 0x640000000700ffdc 0x01900000001c03ff

def z657 : W := mkw 0x426050c080000000 0x0109814302000000 0x0060780000000000 0xa00181e000000000

def z658 : W := mkw 0x0510000002080000 0x0014400000082000 0x7f900000070f0023 0x01fe4000001c3c00

def z659 : W := mkw 0xd004720090000000 0x034011c802400000 0x0000780000000000 0x200001e000000000

def z660 : W := mkw 0x159da700034ea000 0x7456769c000d3a80 0x7f9f8700070ff033 0x51fe7e1c001c3fc0

def z661 : W := mkw 0x326f6ac404f44901 0xecc9bdab1013d124 0x006f780000f00000 0xa001bde00003c000

def z662 : W := mkw 0xfbfef6fdb0000000 0x03effbdbf6c00000 0x03ef787000000001 0xa40fbde1c0000000

def z663 : W := mkw 0x200b000400440001 0x84802c0010011000 0x000f000000000000 0x00003c0000000000

def z664 : W := mkw 0x00263386d8033600 0x000098ce1b600cd8 0xdc7fff8ff80ffe3a 0xfb71fffe3fe03ff8

def z665 : W := mkw 0xfffffffdf7fefb46 0x7ffffffff7dffbed 0xffffffffffffffff 0xffffffffffffffff

def z666 : W := mkw 0x02c0c80045b0db46 0x080b03200116c36d 0x6fe0f80007f0ffdf 0xe1bf83e0001fc3ff

def z667 : W := mkw 0xbd1f272c324e2000 0x76f47c9cb0c93880 0x901f070e380f0020 0x12407c1c38e03c00

def z668 : W := mkw 0x126f7a8494f44812 0xec49bdea1253d120 0x006f780000f00000 0xa001bde00003c000

def z669 : W := mkw 0x0240480004a04000 0x0809012000128100 0x0060780000f00000 0xa00181e00003c000

def z670 : W := mkw 0x57ddff11c7eef246 0x7d5f77fc471fbbc9 0x7fffff01c7fff033 0xf1fffffc071fffc0

def z671 : W := mkw 0x0003000600450400 0x80000c0018011410 0x901f000e000f0020 0x02407c0038003c00

def z672 : W := mkw 0x0400000007888000 0x5c100000001e2200 0x2000000007000000 0x00800000001c0000

def z673 : W := mkw 0xfbfefefdb5a0c000 0x0beffbfbf6d68300 0xeffffffffff0f013 0xffbfffffffffc3c0

def z674 : W := mkw 0x12cdef0005e6e000 0x7c4b37bc00179b80 0x006fff0000f0f010 0xf001bffc0003c3c0

def z675 : W := mkw 0xfffef7ffba0b2488 0x13fffbdffee82c92 0x9bfffffff80f0023 0xfe6fffffffe03c00

def z676 : W := mkw 0x0000000005808144 0x0800000000160205 0x20000000070001c4 0x00800000001c0007

def z677 : W := mkw 0x3f7f27ee06df2d81 0xf4fdfc9fb81b7cb6 0xffff07fe07ff0fef 0x9ffffc1ff81ffc3f

def z678 : W := mkw 0x00072b0658777e12 0xa0001cac1961ddf8 0xd41f070e38fffe38 0x13507c1c38e3fff8

def z679 : W := mkw 0xbd1f262e324d0481 0x86f47c98b8c93412 0x901f070e380f0020 0x12407c1c38e03c00

def z680 : W := mkw 0x1fddef2a07efe480 0x7c7f77bca81fbf92 0xfffffffe07ffffff 0xfffffffff81fffff

def z681 : W := mkw 0x0880853b6903b6c8 0x10220214eda40edb 0x800087fff800ffdc 0x5e00021fffe003ff

def z682 : W := mkw 0x0d10052a2a0b2488 0x10344014a8a82c92 0xff9007fe3f0f0fef 0x1ffe401ff8fc3c3f

def z683 : W := mkw 0xfbfffffffdf7ff56 0xabeffffffff7dffd 0xffffffffffffffff 0xffffffffffffffff

def z684 : W := mkw 0x0000080004b04906 0x080000200012c124 0x0000000000f00000 0x000000000003c000

def z685 : W := mkw 0x40a0d8d1c130db46 0x090283634704c36d 0x0000f8f1c000ffdc 0x6c0003e3c70003ff

def z686 : W := mkw 0xf248404000000000 0x03c9210100000000 0x0000000000000000 0x0000000000000000

def z687 : W := mkw 0x1084e60000000000 0x0042139800000000 0x0000ff0000000000 0x700003fc00000000

def z688 : W := mkw 0x026000c000000000 0x0009800300000000 0x0be000f000000003 0x8c2f8003c0000000

def z689 : W := mkw 0x0020008000100800 0x0000800200004020 0x4c60008000f00e0a 0x893180020003c038

def z690 : W := mkw 0xfffff6fdb6cc0000 0x07ffffdbf6db3000 0xffffffffffff0023 0xfffffffffffffc00

def z691 : W := mkw 0xffffffffb7ffed81 0xfffffffffedfffb6 0xffffffffffffffff 0xffffffffffffffff

def z692 : W := mkw 0x13dcef000122e000 0x784f73bc00048b80 0x0bffff000000f013 0xf02ffffc000003c0

def z693 : W := mkw 0xfbfefefdf120d246 0x0beffbfbf7c48349 0x8bfffffff800f013 0xfe2fffffffe003c0

def z694 : W := mkw 0x4bf0d4f9a0000000 0x012fc353e6800000 0x8bf0fffff8000003 0xfe2fc3ffffe00000

def z695 : W := mkw 0x1fdce73b6b0bb6c8 0x107f739cedac2edb 0xffffffffff0fffff 0xfffffffffffc3fff

def z696 : W := mkw 0xf26f72c494d40901 0x87c9bdcb12535024 0x006f780000f00000 0xa001bde00003c000

def z697 : W := mkw 0x0080841121008048 0x1002021044840201 0x0000000000000000 0x0000000000000000

def z698 : W := mkw 0x402010d180000000 0x0100804346000000 0x000000f1c0000000 0x0c000003c7000000

def z699 : W := mkw 0xc0001011b0000000 0x0300004046c00000 0x00000001f8000000 0x0000000007e00000

def z700 : W := mkw 0x00231086d8551e12 0x80008c421b615478 0xdc7f008ff8ff0e2a 0x8b71fc023fe3fc38

def z701 : W := mkw 0x1248400004800000 0x4c49210000120000 0x0000000000000000 0x0000000000000000

def z702 : W := mkw 0x2f7f3aee96fd4d93 0xa4bdfcebba5bf536 0xffff78fe07ff0fef 0xaffffde3f81ffc3f

def z703 : W := mkw 0x0000000200110d81 0x8000000008004436 0x0000000000000fcc 0x000000000000003f

def z704 : W := mkw 0x9004260030000000 0x0240109800c00000 0x0000070038000000 0x1000001c00e00000

def z705 : W := mkw 0x226b00c404d40901 0x8489ac0310135024 0x6fef00f007f00fcf 0x8dbfbc03c01fc03f

def z706 : W := mkw 0x059085116b0ab248 0x1016421445ac2ac9 0x7f908701ff0ff033 0x51fe421c07fc3fc0

def z707 : W := mkw 0xf2eef6d5b0000000 0x03cbbbdb56c00000 0x887fff8ff8000002 0xfa21fffe3fe00000

def z708 : W := mkw 0x00221097f8111e5a 0x800088425fe04479 0x8000008ff8000e08 0x0a0000023fe00038

def z709 : W := mkw 0x3fddef2807eee081 0x7cff77bca01fbb82 0x7fffff0007fff033 0xf1fffffc001fffc0

def z710 : W := mkw 0x6d9bd83fc36dd6c7 0x8db66f60ff0db75b 0x901ff80fc00ff030 0x62407fe03f003fc0

def z711 : W := mkw 0x040109024a7f7e9a 0xb01004240929fdfa 0x5400000000fffe38 0x015000000003fff8

def z712 : W := mkw 0x2f7b00ee06dd0d81 0x84bdec03b81b7436 0xffff87ffffff0fef 0xdffffe1ffffffc3f

def z713 : W := mkw 0xd2e0dcd1e5b0db46 0x0b4b83734796c36d 0x6fe0f8f1c7f0ffdf 0xedbf83e3c71fc3ff

def z714 : W := mkw 0x0f59002a06dd0d81 0x843d6400a81b7436 0xffff00fe07ff0fef 0x8ffffc03f81ffc3f

def z715 : W := mkw 0xe02210c6d8111e12 0x838088431b604478 0x8000008ff8000e08 0x0a0000023fe00038

def z716 : W := mkw 0x07d9c90007eee000 0x7c1f6724001fbb80 0x7ffff80007fff033 0xe1ffffe0001fffc0

def z717 : W := mkw 0x0db7bebdb37cc8da 0xb036defaf6cdf323 0x23ef787007f001c5 0xa48fbde1c01fc007

def z718 : W := mkw 0x000109024cf77f16 0xa80004240933ddfc 0x5400000000fffe38 0x015000000003fff8

def z719 : W := mkw 0x40a6f29590000000 0x01029bca56400000 0x887fff8ff8000002 0xfa21fffe3fe00000

def z720 : W := mkw 0x22eb85d56dd6bb49 0x948bae1755b75aed 0x006f8701f8f0f010 0xd001be1c07e3c3c0

def z721 : W := mkw 0x13ddef0004e66000 0x6c4f77bc00139980 0x5fffff0000fff033 0xf17ffffc0003ffc0

def z722 : W := mkw 0x4f705deaaebb6d8e 0x193dc177aabaedb6 0x90707f0e38ff0020 0xb241c1fc38e3fc00

def z723 : W := mkw 0x17fad486df999e12 0xdc5feb521b7e6678 0xa380008fff000e09 0x0a8e00023ffc0038

def z724 : W := mkw 0xd7ddef1127eee000 0x7f5f77bc449fbb80 0x7fffff0007fff033 0xf1fffffc001fffc0

def z725 : W := mkw 0x02e0d891c5b0da42 0x080b83624716c369 0x6fe0f8f1c7f0ffdf 0xedbf83e3c71fc3ff

def z726 : W := mkw 0x175d6f0006ee6000 0x7c5d75bc001bb980 0x5c7fff0000fff032 0xf171fffc0003ffc0

def z727 : W := mkw 0x008085136903b648 0x100202144da40ed9 0xff9087ffff0fffff 0x5ffe421ffffc3fff

def z728 : W := mkw 0x42c0c85145b0db46 0x090b03214516c36d 0x6fe0f87007f0ffdf 0xe5bf83e1c01fc3ff

def z729 : W := mkw 0xfffef6fdb7888144 0x5ffffbdbf6de2205 0xabffffffff0001c7 0xfeaffffffffc0007

def z730 : W := mkw 0x2d98853b6b0bb6c9 0x14b66214edac2edb 0xff9087ffff0fffff 0x5ffe421ffffc3fff

def z731 : W := mkw 0x2f7e32ec96880181 0x04bdf8cbb25a2006 0xabffffffff0001c7 0xfeaffffffffc0007

def z732 : W := mkw 0xf8a6f6fdb0000000 0x03e29bdbf6c00000 0x887ffffff8000002 0xfe21ffffffe00000

def z733 : W := mkw 0x0001090248677600 0x2000042409219dd8 0x5400000000fffe38 0x015000000003fff8

def z734 : W := mkw 0x0085ab000166e000 0x200216ac00059b80 0x7fffff0007fff033 0xf1fffffc001fffc0

def z735 : W := mkw 0xf3fef6c490000000 0x03cffbdb12400000 0x8bffff8ff8000003 0xfa2ffffe3fe00000

def z736 : W := mkw 0x00a6b695b0000000 0x00029ada56c00000 0x887fff8ff8000002 0xfa21fffe3fe00000

def z737 : W := mkw 0x38a6efee0133ed81 0xf8e29bbfb804cfb6 0x8000fffe0000ffdc 0x7e0003fff80003ff

def z738 : W := mkw 0xd2e6f6d5b0000000 0x034b9bdb56c00000 0x8bfffffff8000003 0xfe2fffffffe00000

def z739 : W := mkw 0x093636acb0000000 0x0024d8dab2c00000 0x887fff8ff8000002 0xfa21fffe3fe00000

def z740 : W := mkw 0x040109024feff600 0x7c100424093fbfd8 0x7400000007fffe38 0x01d00000001ffff8

def z741 : W := mkw 0x040109024b7ffe12 0xb0100424092dfff8 0x7400000007fffe38 0x01d00000001ffff8

def z742 : W := mkw 0x02c0c80005a0c000 0x080b032000168300 0x6fe0f8f007f0ffdf 0xedbf83e3c01fc3ff

def z743 : W := mkw 0x42e2d8d5d5b0db46 0x090b8b635756c36d 0xefe0f8fffff0ffdf 0xefbf83e3ffffc3ff

def z744 : W := mkw 0x00a6b29590000000 0x00029aca56400000 0x8bfffffff8000003 0xfe2fffffffe00000

def z745 : W := mkw 0x00221086d8111e12 0x800088421b604478 0x0000000000000e08 0x0000000000000038

def z746 : W := mkw 0xe82210fff0111fc7 0x83a08843ffc0447f 0x800000fff8000fcc 0x0e000003ffe0003f

def z747 : W := mkw 0x008088114120d240 0x0002022045048349 0x6fe0f8f1c7f0ffdf 0xedbf83e3c71fc3ff

def z748 : W := mkw 0x093632ac90000000 0x0024d8cab2400000 0x8bfffffff8000003 0xfe2fffffffe00000

def z749 : W := mkw 0x040109024fffffc9 0xfc100424093fffff 0x7400000007fffffc 0x01d00000001fffff

def z750 : W := mkw 0x426672c490000000 0x010999cb12400000 0x887fff8ff8000002 0xfa21fffe3fe00000

def z751 : W := mkw 0xffddef7927eee000 0x7fff77bde49fbb80 0xfffffffffffff033 0xffffffffffffffc0

def z752 : W := mkw 0xfbfef6fdb0100901 0x83effbdbf6c04024 0x8bfffffff8000003 0xfe2fffffffe00000

def z753 : W := mkw 0x2f7b10ee96dd0d93 0x84bdec43ba5b7436 0xffff00fe07ff0fef 0x8ffffc03f81ffc3f

def z754 : W := mkw 0x17dde70007cea000 0x145f779c001f3a80 0x7fffff0007fff033 0xf1fffffc001fffc0

def z755 : W := mkw 0xe9b6b6fdb0000000 0x03a6dadbf6c00000 0x8bfffffff8000003 0xfe2fffffffe00000

def z756 : W := mkw 0x0d95af39236ee0c8 0x303656bce48dbb83 0x7fffff7007fff1f7 0xf5fffffdc01fffc7

def z757 : W := mkw 0x037e328490000000 0x000df8ca12400000 0x8bffff8ff8000003 0xfa2ffffe3fe00000

def z758 : W := mkw 0x1fd9cd3b6feff6c8 0x7c7f6734edbfbfdb 0x7780007007fffffd 0x05de0001c01fffff

def z759 : W := mkw 0x111d2f0000666000 0x204474bc00019980 0x5c7fff0000fff032 0xf171fffc0003ffc0

def z760 : W := mkw 0x040109024fffffde 0xb8100424093fffff 0x7400000007fffffc 0x01d00000001fffff

def z761 : W := mkw 0xd485f613b6dd0d81 0x875217d84edb7436 0x7400ff01ffff0fec 0x71d003fc07fffc3f

def z762 : W := mkw 0x17ddef0007eee000 0x7c5f77bc001fbb80 0x7ffffff007ffffff 0xfdffffffc01fffff

def z763 : W := mkw 0xec2319fdb7eee000 0x7fb08c67f6dfbb80 0xf40000fffffff030 0x0fd00003ffffffc0

def z764 : W := mkw 0xfbfef6fdb0000181 0x03effbdbf6c00006 0x8bfffffff80001c7 0xfe2fffffffe00007

def z765 : W := mkw 0x17ddef00026e6000 0x745f77bc0009b980 0x5fffff0000fff033 0xf17ffffc0003ffc0

def z766 : W := mkw 0x402210c6d8111f16 0x810088431b60447c 0x8000008ff8000e08 0x0a0000023fe00038

def z767 : W := mkw 0x17ddef1127eee048 0x7c5f77bc449fbb81 0x7fffff0007fff033 0xf1fffffc001fffc0

def z768 : W := mkw 0x0994a63920000000 0x00265298e4800000 0x8bfffffff8000003 0xfe2fffffffe00000

def z769 : W := mkw 0x02e0c8c045b0db46 0x080b83230116c36d 0x6fe0f8f007f0ffdf 0xedbf83e3c01fc3ff

def z770 : W := mkw 0x026100c004d40900 0x0009840300135024 0x7fff00f007ff0fef 0x8dfffc03c01ffc3f

def z771 : W := mkw 0x175d2f0006ee6000 0x745d74bc001bb980 0x7fffff0007fff033 0xf1fffffc001fffc0

def z772 : W := mkw 0x226b00c604d50d01 0x8489ac0318135434 0xffff00fe07ff0fef 0x8ffffc03f81ffc3f

def z773 : W := mkw 0x07ddeb0007eee000 0x2c1f77ac001fbb80 0x7fffff0007fff033 0xf1fffffc001fffc0

def z774 : W := mkw 0xfbddef7920666000 0x23ef77bde4819980 0x5fffff7000fff033 0xf57ffffdc003ffc0

def z775 : W := mkw 0xfbfef6fdb1008044 0x0beffbdbf6c40201 0x8bfffffff8000003 0xfe2fffffffe00000

def z776 : W := mkw 0x1fddef3927eee0c8 0x7c7f77bce49fbb83 0xfffffffffffff1f7 0xffffffffffffffc7

def z777 : W := mkw 0x0d90853b230ba480 0x10364214ec8c2e92 0xff9087ffff0fffff 0x5ffe421ffffc3fff

def z778 : W := mkw 0xa82632acb0000000 0x02a098cab2c00000 0x887fff8ff8000002 0xfa21fffe3fe00000

def z779 : W := mkw 0xfffef6fdb78881c5 0x0ffffbdbf6de2207 0xabffffffff0001c7 0xfeaffffffffc0007

def z780 : W := mkw 0x42c0c85145a0d344 0x090b03214516834d 0x6fe0f8f1c7f0ffdf 0xedbf83e3c71fc3ff

def z781 : W := mkw 0x42c7e3571dc7a554 0xa90b1f8d5c771e95 0xb39f077e3f0f01e5 0x16ce7c1df8fc3c07

def z782 : W := mkw 0x1a4d6a3b6ce556c8 0x6c6935a8edb3955b 0x806f78fff8f00fcc 0xae01bde3ffe3c03f

def z783 : W := mkw 0xfbfef6fdb0000144 0x03effbdbf6c00005 0x8bfffffff80001c7 0xfe2fffffffe00007

def z784 : W := mkw 0xb02e328490000000 0x02c0b8ca12400000 0x887fff8ff8000002 0xfa21fffe3fe00000

def z785 : W := mkw 0xfbfef6fdb4800101 0x07effbdbf6d20004 0x8bfffffff8000003 0xfe2fffffffe00000

def z786 : W := mkw 0x175d6f0007eee000 0x7c5d75bc001fbb80 0x747f7f0007fff030 0xb1d1fdfc001fffc0

def z787 : W := mkw 0x124d6b0000666000 0x204935ac00019980 0x5c7fff0000fff032 0xf171fffc0003ffc0

def z788 : W := mkw 0x00273b84d0767a02 0x20009cee1341d9e8 0xdc7fff8ff8fffe3a 0xfb71fffe3fe3fff8

def z789 : W := mkw 0xfbfef6fdb1008000 0x5beffbdbf6c40200 0x8bfffffff8000003 0xfe2fffffffe00000

def z790 : W := mkw 0xeae6f2fdb0000000 0x03ab9bcbf6c00000 0x8bfffffff8000003 0xfe2fffffffe00000

def z791 : W := mkw 0xfffef6fdb7888181 0x5ffffbdbf6de2206 0xabffffffff0001c7 0xfeaffffffffc0007

def z792 : W := mkw 0x10052f0000666000 0x704014bc00019980 0x5c7fff0000fff032 0xf171fffc0003ffc0

def z793 : W := mkw 0xf2eef2d590000000 0x03cbbbcb56400000 0x8bfffffff8000003 0xfe2fffffffe00000

def z794 : W := mkw 0xc0221097f8111e12 0x830088425fe04478 0x8000008ff8000e08 0x0a0000023fe00038

def z795 : W := mkw 0x42e2d8d5d5b0db56 0x890b8b635756c36d 0x6fe0f8f1c7f0ffdf 0xedbf83e3c71fc3ff

def z796 : W := mkw 0x17ddee0007ecc000 0x0c5f77b8001fb300 0x7fffff0007fff033 0xf1fffffc001fffc0

def z797 : W := mkw 0xfbfef6fdb5908944 0x0beffbdbf6d64225 0xeffffffffff00fcf 0xffbfffffffffc03f

def z798 : W := mkw 0xb91e2e2c75b0db46 0x0ae478b8b1d6c36d 0xe41f070e3ff0ffdc 0x13907c1c38ffc3ff

def z799 : W := mkw 0x00231986c8777e02 0x80008c661b21ddf8 0xdc7fff8ff8fffe3a 0xfb71fffe3fe3fff8

def z800 : W := mkw 0x0006320490000000 0x000018c812400000 0x801fff0ff8000000 0x72007ffc3fe00000

def z801 : W := mkw 0xfbfef6fdb0000000 0x03effbdbf6c00000 0x807fff0ff8000000 0xf201fffc3fe00000

def z802 : W := mkw 0xf26f7ac494f44907 0x8fc9bdeb1253d124 0x006f780000f00000 0xa001bde00003c000

def z803 : W := mkw 0x20273bc6d8777f13 0xa0809cef1b61ddfc 0xdc7fff8ff8fffe3a 0xfb71fffe3fe3fff8

def z804 : W := mkw 0xaf7b00ee36dd0d81 0x86bdec03b8db7436 0xffff00fe3fff0fef 0x8ffffc03f8fffc3f

def z805 : W := mkw 0x2f5c3b68deaa7393 0x24bd70eda37aa9ce 0x2380ff71ff00f1d5 0x748e03fdc7fc03c7

def z806 : W := mkw 0x2f7b10ee96dd0d81 0x84bdec43ba5b7436 0xffff00ffffff0fef 0x8ffffc03fffffc3f

def z807 : W := mkw 0x1fddef2807eee000 0x7c7f77bca01fbb80 0xfffffffe07fff033 0xfffffffff81fffc0

def z808 : W := mkw 0x42e0d0d1c5909b40 0x010b83434716426d 0x6fe0f8f1c7f0ffdf 0xedbf83e3c71fc3ff

def z809 : W := mkw 0x16cdeb0007eee000 0x7c5b37ac001fbb80 0x7feff80007fff033 0xe1ffbfe0001fffc0

def z810 : W := mkw 0xe82210fff8111f56 0x83a08843ffe0447d 0x800000fff8000fcc 0x0e000003ffe0003f

def z811 : W := mkw 0x0085af000166e000 0x300216bc00059b80 0x5c7fff0000fff032 0xf171fffc0003ffc0

def z812 : W := mkw 0x0021098248777e12 0xa00084260921ddf8 0x5c60008000fffe3a 0x897180020003fff8

def z813 : W := mkw 0x17ddef4007eee100 0x7c5f77bd001fbb84 0x7fffff7007fff1f7 0xf5fffffdc01fffc7

def z814 : W := mkw 0x326f7ac494f44913 0xecc9bdeb1253d124 0x006f780000f00000 0xa001bde00003c000

def z815 : W := mkw 0x42e6f2d595808144 0x090b9bcb56560205 0xabffffffff0001c7 0xfeaffffffffc0007

def z816 : W := mkw 0x7fddef7907eee1c5 0x7dff77bde41fbb87 0x7fffff7007fff1f7 0xf5fffffdc01fffc7

def z817 : W := mkw 0x0995af3920666000 0x202656bce4819980 0xdffffffff8fff033 0xff7fffffffe3ffc0

def z818 : W := mkw 0x1d1f272e3a4f2498 0xf4747c9cb8e93c92 0x901f070e380f0020 0x12407c1c38e03c00

def z819 : W := mkw 0xd084ff11f922f25a 0x334213fc47e48bc9 0x0000ff01f800f010 0x700003fc07e003c0

def z820 : W := mkw 0xbf7b04ee26dd0d81 0x86fdec13b89b7436 0xffff00fe07ff0fef 0x8ffffc03f81ffc3f

def z821 : W := mkw 0x00052b0018666010 0x200014ac00619980 0x5c7fff0038fff032 0xf171fffc00e3ffc0

def z822 : W := mkw 0x282210aed8111e93 0x80a08842bb60447a 0x8000008ff8000e08 0x0a0000023fe00038

def z823 : W := mkw 0x00053b02d8677612 0x200014ec0b619dd8 0xdc7fff8ff8fffe3a 0xfb71fffe3fe3fff8

def z824 : W := mkw 0x1d90c53b6b0bb6c8 0x58764314edac2edb 0xff9087ffff0fffff 0x5ffe421ffffc3fff

def z825 : W := mkw 0xe82210fff8111eda 0x83a08843ffe0447b 0x800000fff8000fcc 0x0e000003ffe0003f

def z826 : W := mkw 0x0990853b6903b640 0x00264214eda40ed9 0xff9087ffff0fffff 0x5ffe421ffffc3fff

def z827 : W := mkw 0x6f7b40ee06dd0d85 0x8dbded03b81b7436 0xffff00fe07ff0fef 0x8ffffc03f81ffc3f

def z828 : W := mkw 0xfb7e76fdb0000000 0x03edf9dbf6c00000 0x807f7ffff8000000 0xbe01fdffffe00000

def z829 : W := mkw 0x42e0d8d1ddb0db56 0x090b83634776c36d 0x6fe0f8f1fff0ffdf 0xedbf83e3c7ffc3ff

def z830 : W := mkw 0x040109024fffff56 0xfc100424093ffffd 0x7400000007fffffc 0x01d00000001fffff

def z831 : W := mkw 0x2bfeb6fdb0000000 0x00affadbf6c00000 0x8bfffffff8000003 0xfe2fffffffe00000

def z832 : W := mkw 0xfbfef6fdb4800000 0x03effbdbf6d20000 0xeffffffffff00003 0xffbfffffffffc000

def z833 : W := mkw 0x0db294bffb199eda 0x9036ca52ffec667b 0xa38000ffff000fcd 0x0e8e0003fffc003f

def z834 : W := mkw 0x42e2d8d5c5b0db46 0x090b8b635716c36d 0xeffff8ffc7f0ffdf 0xefbfffe3ff1fc3ff

def z835 : W := mkw 0x040109024fffffd7 0xac100424093fffff 0x7400000007fffffc 0x01d00000001fffff

def z836 : W := mkw 0xbfddef2827eee000 0x7eff77bca09fbb80 0x7fffff0007fff033 0xf1fffffc001fffc0

def z837 : W := mkw 0x42e0d8d1c130da42 0x010b83634704c369 0x6fe0f8f1c7f0ffdf 0xedbf83e3c71fc3ff

def z838 : W := mkw 0x1084ff11f922f25a 0x784213fc47e48bc9 0x0000ff01f800f010 0x700003fc07e003c0

def z839 : W := mkw 0x2f5b006e06dd0d81 0x84bd6c01b81b7436 0xf79f007e07ff0fed 0x07de7c01f81ffc3f

def z840 : W := mkw 0x09b294bff8111e12 0x8026ca52ffe04478 0x8b9087fff8000e0b 0x5e2e421fffe00038

def z841 : W := mkw 0x6ffad0ffc7999fc7 0x8dbfeb43ff1e667f 0xa38000ffc7000fcd 0x0e8e0003ff1c003f

def z842 : W := mkw 0x97ddef0037eee000 0x7e5f77bc00dfbb80 0x7fffff003ffff033 0xf1fffffc00ffffc0

def z843 : W := mkw 0xfffef6fdb2080000 0x03fffbdbf6c82000 0xffffffffff0f0023 0xfffffffffffc3c00

def z844 : W := mkw 0x42e0d8d1c5b0db46 0x090b83634716c36d 0x67e0787007f0ffdd 0xa59f81e1c01fc3ff

def z845 : W := mkw 0xf9bef6fdb0000000 0x03e6fbdbf6c00000 0x801ffffff8000000 0x7e007fffffe00000

def z846 : W := mkw 0x553d37d1c25e3b46 0x7554f4df470978ed 0x101f07f1c00f0fec 0x1c407c1fc7003c3f

def z847 : W := mkw 0x3bfef6ec90000000 0x00effbdbb2400000 0x8bfffffff8000003 0xfe2fffffffe00000

def z848 : W := mkw 0xfffef6fdb78880c8 0x5ffffbdbf6de2203 0xabffffffff0001c7 0xfeaffffffffc0007

def z849 : W := mkw 0x2f59006a06cd0581 0x04bd6401a81b3416 0xffff00fe07ff0fef 0x8ffffc03f81ffc3f

def z850 : W := mkw 0xffd8c479278881c5 0x0fff6311e49e2207 0x23800070070001c5 0x048e0001c01c0007

def z851 : W := mkw 0x4d90c53b6b0bb6cc 0x19364314edac2edb 0xff9087ffff0fffff 0x5ffe421ffffc3fff

def z852 : W := mkw 0x0000010248033600 0x0000000409200cd8 0xff9087ffff0fffff 0x5ffe421ffffc3fff

def z853 : W := mkw 0x040109024a7f7e12 0xf41004240929fdf8 0x5400000000fffe38 0x015000000003fff8

def z854 : W := mkw 0xf66e73c6db0bb6c8 0x13d9b9cf1b6c2edb 0x746f7800070ffffc 0xa1d1bde0001c3fff

def z855 : W := mkw 0xffd8c47927888181 0x5fff6311e49e2206 0x23800070070001c5 0x048e0001c01c0007

def z856 : W := mkw 0x059085134b0bb640 0x101642144d2c2ed9 0xff9087ffff0fffff 0x5ffe421ffffc3fff

def z857 : W := mkw 0x1fddef2827eee088 0x7c7f77bca09fbb82 0x7fffff0007fff033 0xf1fffffc001fffc0

def z858 : W := mkw 0x040109024a7f7e93 0xa41004240929fdfa 0x5400000000fffe38 0x015000000003fff8

def z859 : W := mkw 0x2f7b00ee1edd0d91 0x84bdec03b87b7436 0xffff00fe3fff0fef 0x8ffffc03f8fffc3f

def z860 : W := mkw 0x2f59006a06dd0d81 0x84bd6401a81b7436 0x7fff007007ff0fef 0x85fffc01c01ffc3f

def z861 : W := mkw 0x42e0c8d105b0c944 0x090b83234416c325 0x6fe0f8f007f0ffdf 0xedbf83e3c01fc3ff

def z862 : W := mkw 0x2f5b002e06cd0481 0x84bd6c00b81b3412 0xffff00fe07ff0fef 0x8ffffc03f81ffc3f

def z863 : W := mkw 0x0d11002a024d0480 0x00344400a8093412 0xffff00fe07ff0fef 0x8ffffc03f81ffc3f

def z864 : W := mkw 0x0026328490100812 0x800098ca12404020 0x887fff8ff8000002 0xfa21fffe3fe00000

def z865 : W := mkw 0x42e0dcd1e5b0db46 0x090b83734796c36d 0x6fe0fff1fff0ffdf 0xfdbf83ffc7ffc3ff

def z866 : W := mkw 0xfbfef6fdb4900900 0x03effbdbf6d24024 0x8bfffffff8f00003 0xfe2fffffffe3c000

def z867 : W := mkw 0x17ddef0007eee000 0x7c5f77bc001fbb80 0xffffff8ffffff033 0xfbfffffe3fffffc0

def z868 : W := mkw 0x1595ef00036ee000 0x785657bc000dbb80 0x7fffff0007fff033 0xf1fffffc001fffc0

def z869 : W := mkw 0x42e0dcd1e5b0db4e 0x190b83734796c36d 0x6fe0f8f1c7f0ffdf 0xedbf83e3c71fc3ff

def z870 : W := mkw 0xffd8c47927888144 0x5fff6311e49e2205 0x23800070070001c5 0x048e0001c01c0007

def z871 : W := mkw 0x682210ffd8111fd7 0x81a08843ff60447f 0x800000fff8000fcc 0x0e000003ffe0003f

def z872 : W := mkw 0xe82210fff8111fce 0x03a08843ffe0447f 0x800000fff8000fcc 0x0e000003ffe0003f

def z873 : W := mkw 0x040109024fffffce 0x7c100424093fffff 0x7400000007fffffc 0x01d00000001fffff

def z874 : W := mkw 0x42c5eb5105e6e144 0x290b17ad44179b85 0x7fffff7007fff1f7 0xf5fffffdc01fffc7

def z875 : W := mkw 0xff7b40ee06dd0d81 0x87fded03b81b7436 0xffff00fe07ff0fef 0x8ffffc03f81ffc3f

def z876 : W := mkw 0x0db6b6bdb30880c8 0x1036dadaf6cc2203 0xabffffffff0001c7 0xfeaffffffffc0007

def z877 : W := mkw 0x02e098d1c5b0db42 0x000b82634716c36d 0x6fe0f8f1c7f0ffdf 0xedbf83e3c71fc3ff

def z878 : W := mkw 0x17ddef1107eee000 0x7c5f77bc441fbb80 0x7ffffff1c7fff033 0xfdffffffc71fffc0

def z879 : W := mkw 0xf26f7ac494f44916 0xabc9bdeb1253d124 0x006f780000f00000 0xa001bde00003c000

def z880 : W := mkw 0x00221097d8111e52 0x800088425f604479 0x800000fff8000fcc 0x0e000003ffe0003f

def z881 : W := mkw 0x02673ac494f44912 0xa0099ceb1253d124 0x006f780000f00000 0xa001bde00003c000

def z882 : W := mkw 0x40221097d8111e56 0x810088425f604479 0x8000008ff8000e08 0x0a0000023fe00038

def z883 : W := mkw 0xbd1f272e324f2481 0xf6f47c9cb8c93c92 0x901f070e380f0020 0x12407c1c38e03c00

def z884 : W := mkw 0x0f7300ee06dd0d80 0x803dcc03b81b7436 0xffff00fe07ff0fef 0x8ffffc03f81ffc3f

def z885 : W := mkw 0x00221086c0111e02 0x800088421b004478 0x8000008fc0000e08 0x0a0000023f000038

def z886 : W := mkw 0x05152b00026e6000 0x201454ac0009b980 0x7fffff0007fff033 0xf1fffffc001fffc0

def z887 : W := mkw 0x00052b0000666000 0x200014ac00019980 0xdc7fff8ff8fff032 0xfb71fffe3fe3ffc0

def z888 : W := mkw 0x293e32ac90000000 0x00a4f8cab2400000 0x887fff8ff8000002 0xfa21fffe3fe00000

def z889 : W := mkw 0x3f7b40ee06dd0d81 0xccfded03b81b7436 0xffff00fe07ff0fef 0x8ffffc03f81ffc3f

def z890 : W := mkw 0x17ddef0006ee6000 0x245f77bc001bb980 0x7fffff0007fff033 0xf1fffffc001fffc0

def z891 : W := mkw 0x01b6b68490000000 0x0006dada12400000 0x8bffff8ff8000003 0xfa2ffffe3fe00000

def z892 : W := mkw 0xdbdcf639b0000000 0x036f73d8e6c00000 0x8bfffffff8000003 0xfe2fffffffe00000

def z893 : W := mkw 0x00273b86d8777f93 0xa0009cee1b61ddfe 0xdc7fff8ff8fffffe 0xfb71fffe3fe3ffff

def z894 : W := mkw 0x13ddef000166e000 0x784f77bc00059b80 0x5fffff0000fff033 0xf17ffffc0003ffc0

def z895 : W := mkw 0x526f7ac494f44916 0xed49bdeb1253d124 0x006f780000f00000 0xa001bde00003c000

def z896 : W := mkw 0xe82210fff8111fc9 0x83a08843ffe0447f 0x800000fff8000fcc 0x0e000003ffe0003f

def z897 : W := mkw 0x082210bff8111e12 0x80208842ffe04478 0x800000fff8000e08 0x0e000003ffe00038

def z898 : W := mkw 0xa82210aef8111e12 0x82a08842bbe04478 0x8000008ff8000e08 0x0a0000023fe00038

def z899 : W := mkw 0x159def00036ee000 0x7c5677bc000dbb80 0x5c7fff0000fff032 0xf171fffc0003ffc0

def z900 : W := mkw 0x1d98853b6b0bb6c8 0x54766214edac2edb 0xff9087ffff0fffff 0x5ffe421ffffc3fff

def z901 : W := mkw 0x626f7ac494f44917 0xad89bdeb1253d124 0x006f780000f00000 0xa001bde00003c000

def z902 : W := mkw 0x42e0d8c085b0c906 0x090b83630216c324 0x6fe0f8f007f0ffdf 0xedbf83e3c01fc3ff

def z903 : W := mkw 0x1085ef0000666000 0x204217bc00019980 0x5c7fff0000fff032 0xf171fffc0003ffc0

def z904 : W := mkw 0x402632d590000000 0x010098cb56400000 0x887ffffff8000002 0xfe21ffffffe00000

def z905 : W := mkw 0x151d2f0007eee000 0x7c5474bc001fbb80 0x7c7fff0007fff032 0xf1f1fffc001fffc0

def z906 : W := mkw 0x07ddaf0007eee000 0x341f76bc001fbb80 0x7fffff0007fff033 0xf1fffffc001fffc0

def z907 : W := mkw 0x026008c004b04900 0x000980230012c124 0x6fe0f8f007f0ffdf 0xedbf83e3c01fc3ff

def z908 : W := mkw 0x00201880c0305a02 0x000080620300c168 0x6fe0f8f1c7f0ffdf 0xedbf83e3c71fc3ff

def z909 : W := mkw 0x00052b000166e000 0x780014ac00059b80 0x5c7fff0000fff032 0xf171fffc0003ffc0

def z910 : W := mkw 0x426058c0c5b0db46 0x090981630316c36d 0x6fe078f007f0ffdf 0xadbf81e3c01fc3ff

def z911 : W := mkw 0xfbfef6fdb4800000 0x4feffbdbf6d20000 0x8bfffffff8000003 0xfe2fffffffe00000

def z912 : W := mkw 0x4bf6f6fdb0000000 0x012fdbdbf6c00000 0x8bfffffff8000003 0xfe2fffffffe00000

def z913 : W := mkw 0xdd90c53b6b0bb6c8 0x13764314edac2edb 0xff9087ffff0fffff 0x5ffe421ffffc3fff

def z914 : W := mkw 0x00273b86d8777f56 0xa0009cee1b61ddfd 0xdc7fff8ff8fffffe 0xfb71fffe3fe3ffff

def z915 : W := mkw 0x02456b0004e66000 0x280915ac00139980 0x5c7fff0000fff032 0xf171fffc0003ffc0

def z916 : W := mkw 0x57ddef4007eee104 0x7d5f77bd001fbb84 0x7fffff0007fff033 0xf1fffffc001fffc0

def z917 : W := mkw 0x53fef6d590000000 0x014ffbdb56400000 0x8bfffffff8000003 0xfe2fffffffe00000

def z918 : W := mkw 0x17ddef0007eee181 0x7c5f77bc001fbb86 0x7fffff0007fff1f7 0xf1fffffc001fffc7

def z919 : W := mkw 0x2f7a10eede991f93 0x84bde843bb7a647e 0xa38000ffff000fcd 0x0e8e0003fffc003f

def z920 : W := mkw 0x402210d7c0111f46 0x810088435f00447d 0x800000ffc0000fcc 0x0e000003ff00003f

def z921 : W := mkw 0x2f7b00ee06dd0d81 0x84bdec03b81b7436 0x77ef007007ff0fed 0x85dfbc01c01ffc3f

def z922 : W := mkw 0x00272b8648777e00 0xa0009cae1921ddf8 0xdc7fff8ff8fffe3a 0xfb71fffe3fe3fff8

def z923 : W := mkw 0x13dce60000000000 0x004f739800000000 0x8bffff8ff8000003 0xfa2ffffe3fe00000

def z924 : W := mkw 0x2b7b00ee04d50d00 0x80adec03b8135434 0xffff00fe07ff0fef 0x8ffffc03f81ffc3f

def z925 : W := mkw 0x124d6b0004e66000 0x6c4935ac00139980 0x546f780000fff030 0xa151bde00003ffc0

def z926 : W := mkw 0x00273b86d8777e12 0xa0009cee1b61ddf8 0xffffffffffffffff 0xffffffffffffffff

def z927 : W := mkw 0xfbfef6fdb0100800 0x03effbdbf6c04020 0xcffffffff8f00e0b 0xff3fffffffe3c038

def z928 : W := mkw 0xfffef6fdb6980981 0x07fffbdbf6da6026 0xeffffffffff00fcf 0xffbfffffffffc03f

def z929 : W := mkw 0x164d6b0007eee000 0x7c5935ac001fbb80 0x7c7fff0007fff032 0xf1f1fffc001fffc0

def z930 : W := mkw 0xd3fef695b0000000 0x034ffbda56c00000 0x8bffff8ff8000003 0xfa2ffffe3fe00000

def z931 : W := mkw 0xfffef6fdb2080000 0x57fffbdbf6c82000 0x8bfffffff8000003 0xfe2fffffffe00000

def z932 : W := mkw 0x075d2b0007eee000 0x7c1d74ac001fbb80 0x7fffff0007fff033 0xf1fffffc001fffc0

def z933 : W := mkw 0x077b00c606dd0d00 0x841dec03181b7434 0xffff00fe07ff0fef 0x8ffffc03f81ffc3f

def z934 : W := mkw 0x0d918d3b6b7ffeda 0xb0364634edadfffb 0x7780007007fffffd 0x05de0001c01fffff

def z935 : W := mkw 0x426058c0c4b05b06 0x090981630312c16c 0x6fe0f8f1c7f0ffdf 0xedbf83e3c71fc3ff

def z936 : W := mkw 0x17d9cc0007ecc000 0x5c5f6730001fb300 0x7ffff80007fff033 0xe1ffffe0001fffc0

def z937 : W := mkw 0x06c5eb0007eee000 0x7c1b17ac001fbb80 0x7fffff0007fff033 0xf1fffffc001fffc0

def z938 : W := mkw 0x2f7b00ee2edd0d89 0x84bdec03b8bb7436 0xffff00fe3fff0fef 0x8ffffc03f8fffc3f

def z939 : W := mkw 0x17ddef0007eee000 0x7c5f77bc001fbb80 0x107fff0000fff030 0xf041fffc0003ffc0

def z940 : W := mkw 0x02c5eb0000666000 0x200b17ac00019980 0x5fffff0000fff033 0xf17ffffc0003ffc0

def z941 : W := mkw 0x282210fff8111fdb 0x80a08843ffe0447f 0x800000fff8000fcc 0x0e000003ffe0003f

def z942 : W := mkw 0x082210aed8111e92 0x80208842bb60447a 0x800000fff8000fcc 0x0e000003ffe0003f

def z943 : W := mkw 0x17dcef0007aae000 0x185f73bc001eab80 0x7fffff0007fff033 0xf1fffffc001fffc0

def z944 : W := mkw 0xf93e36fdb0000000 0x03e4f8dbf6c00000 0x887ffffff8000002 0xfe21ffffffe00000

def z945 : W := mkw 0xbd1f272e3a4f2488 0x76f47c9cb8e93c92 0x901f070e380f0020 0x12407c1c38e03c00

def z946 : W := mkw 0x6f7b50ee86dd0d81 0x85bded43ba1b7436 0xffff78fe07ff0fef 0xaffffde3f81ffc3f

def z947 : W := mkw 0x00273b86d8777eda 0xa0009cee1b61ddfb 0xdc7fff8ff8fffffe 0xfb71fffe3fe3ffff

def z948 : W := mkw 0x17fef68497888000 0x5c5ffbda125e2200 0xabffff8fff000003 0xfaaffffe3ffc0000

def z949 : W := mkw 0x159daf00036ee000 0x745676bc000dbb80 0x7fffff0007fff033 0xf1fffffc001fffc0

def z950 : W := mkw 0xfbd9cd7b68777e12 0xa3ef6735eda1ddf8 0x5780007000fffe39 0x055e0001c003fff8

def z951 : W := mkw 0x17ddea0007ecc000 0x6c5f77a8001fb300 0x7ffff80007fff033 0xe1ffffe0001fffc0

def z952 : W := mkw 0x040109024b6ff6c8 0x30100424092dbfdb 0x7400000007fffffc 0x01d00000001fffff

def z953 : W := mkw 0x6fd9c87907ecc1c5 0x0dbf6721e41fb307 0x7ffff87007fff1f7 0xe5ffffe1c01fffc7

def z954 : W := mkw 0x1fdce639278880c8 0x5c7f7398e49e2203 0xabffffffff0001c7 0xfeaffffffffc0007

def z955 : W := mkw 0xd9b6f6bdb0000000 0x0366dbdaf6c00000 0x8bfffffff8000003 0xfe2fffffffe00000

def z956 : W := mkw 0x05152f00026e6000 0x301454bc0009b980 0x5c7fff0000fff032 0xf171fffc0003ffc0

def z957 : W := mkw 0x3fddef7927eee1c9 0x7cff77bde49fbb87 0x7fffff7007fff1f7 0xf5fffffdc01fffc7

def z958 : W := mkw 0xffddef7927eee0c8 0x7fff77bde49fbb83 0x7fffff7007fff1f7 0xf5fffffdc01fffc7

def z959 : W := mkw 0xd084ff11f122f246 0x7b4213fc47c48bc9 0x0000ff01f800f010 0x700003fc07e003c0

def z960 : W := mkw 0x000109024977fe12 0xf80004240925dff8 0x5400000000fffe38 0x015000000003fff8

def z961 : W := mkw 0x00052b0004e66000 0x6c0014ac00139980 0x5c7fff0000fff032 0xf171fffc0003ffc0

def z962 : W := mkw 0x0d908539630ab240 0x10364214e58c2ac9 0xff9087ffff0fffff 0x5ffe421ffffc3fff

def z963 : W := mkw 0x6bfef2fd90000000 0x01affbcbf6400000 0x8bfffffff8000003 0xfe2fffffffe00000

def z964 : W := mkw 0x52e8d8d1c5b0db46 0x4d4ba3634716c36d 0x6fe0f8f1c7f0ffdf 0xedbf83e3c71fc3ff

def z965 : W := mkw 0x2f7b10ee86dd0d81 0x84bdec43ba1b7436 0xfffff8ffc7ff0fef 0xefffffe3ff1ffc3f

def z966 : W := mkw 0xfffef6fdb78881cc 0x1bfffbdbf6de2207 0xabffffffff0001c7 0xfeaffffffffc0007

def z967 : W := mkw 0xf26f7ac494f44913 0xa7c9bdeb1253d124 0x006f780000f00000 0xa001bde00003c000

def z968 : W := mkw 0x2d1f232e024f2481 0xa4b47c8cb8093c92 0x901f070e000f0020 0x12407c1c38003c00

def z969 : W := mkw 0xef7b10ee96dd0d81 0x87bdec43ba5b7436 0xffff00fe07ff0fef 0x8ffffc03f81ffc3f

def z970 : W := mkw 0x07d9cd0007eee000 0x1c1f6734001fbb80 0x7fffff0007fff033 0xf1fffffc001fffc0

def z971 : W := mkw 0x02e0c8d145b0db40 0x080b83234516c36d 0x6fe0f8f1c7f0ffdf 0xedbf83e3c71fc3ff

def z972 : W := mkw 0x62ead8d5c5b0db46 0x098bab635716c36d 0x6feff8f1c7f0ffdf 0xedbfbfe3c71fc3ff

def z973 : W := mkw 0x048081134b0bb6c8 0x101202044d2c2edb 0xff9087ffff0fffff 0x5ffe421ffffc3fff

def z974 : W := mkw 0x040109024a7f7e92 0xa01004240929fdfa 0x7400000007fffffc 0x01d00000001fffff

def z975 : W := mkw 0x0759000006cc0000 0x041d6400001b3000 0x7fff00f007ff0fef 0x8dfffc03c01ffc3f

def z976 : W := mkw 0xfa6e72fdb0000000 0x03e9b9cbf6c00000 0x887ffffff8000002 0xfe21ffffffe00000

def z977 : W := mkw 0x0d10012a4b0bb6c8 0x10344004a92c2edb 0xff9087ffff0fffff 0x5ffe421ffffc3fff

def z978 : W := mkw 0x16cdef0007eee000 0x7c5b37bc001fbb80 0x746fff0007fff030 0xf1d1bffc001fffc0

def z979 : W := mkw 0x00273bc6d8777f12 0xa0009cef1b61ddfc 0xdc7ffffff8fffffe 0xff71ffffffe3ffff

def z980 : W := mkw 0x000109024977fe52 0xa00004240925dff9 0x7400000007fffffc 0x01d00000001fffff

def z981 : W := mkw 0x02452b0004e66000 0x200914ac00139980 0x7fffff0007fff033 0xf1fffffc001fffc0

def z982 : W := mkw 0x0004220000000000 0x0000108800000000 0x887fff8ff8000002 0xfa21fffe3fe00000

def z983 : W := mkw 0x42e0d8d1edb0db4e 0x090b836347b6c36d 0x6fe0f8f1fff0ffdf 0xedbf83e3c7ffc3ff

def z984 : W := mkw 0x0759080006ec4000 0x041d6420001bb100 0x7ffff80007fff033 0xe1ffffe0001fffc0

def z985 : W := mkw 0xfffef6fdb2080081 0x07fffbdbf6c82002 0x8bfffffff8000003 0xfe2fffffffe00000

def z986 : W := mkw 0x2d1f272e3a4f2499 0xb4b47c9cb8e93c92 0x901f070e380f0020 0x12407c1c38e03c00

def z987 : W := mkw 0xe2e2d8d5d5b0db46 0x0b8b8b635756c36d 0x6fe0f8f1c7f0ffdf 0xedbf83e3c71fc3ff

def z988 : W := mkw 0x42e0d8d1c5a0d240 0x090b836347168349 0x6fe0f8f1c7f0ffdf 0xedbf83e3c71fc3ff

def z989 : W := mkw 0x040109024fffff93 0xfc100424093ffffe 0x7400000007fffffc 0x01d00000001fffff

def z990 : W := mkw 0xf9bef6bdb0000000 0x03e6fbdaf6c00000 0x887fff8ff8000002 0xfa21fffe3fe00000

def z991 : W := mkw 0xfb7e76ecb0000000 0x03edf9dbb2c00000 0x887fff8ff8000002 0xfa21fffe3fe00000

def z992 : W := mkw 0x0d90852a4b0bb680 0x10364214a92c2eda 0xff9087ffff0fffff 0x5ffe421ffffc3fff

def z993 : W := mkw 0xfbfef6fdb0100812 0x83effbdbf6c04020 0x8bfffffff8000003 0xfe2fffffffe00000

def z994 : W := mkw 0x12cdeb0005e6e000 0x6c4b37ac00179b80 0x7fffff0007fff033 0xf1fffffc001fffc0

def z995 : W := mkw 0xeb7e32fdb0000000 0x03adf8cbf6c00000 0x8bfffffff8000003 0xfe2fffffffe00000

def z996 : W := mkw 0x00231986d8777e12 0xa0008c661b61ddf8 0x5400000000fffe38 0x015000000003fff8

def z997 : W := mkw 0x1fd8c43927888000 0x5c7f6310e49e2200 0x2380007007000001 0x048e0001c01c0000

def z998 : W := mkw 0xb9beb6bdb0000000 0x02e6fadaf6c00000 0x8bfffffff8000003 0xfe2fffffffe00000

def z999 : W := mkw 0xfb7e72ec90000000 0x03edf9cbb2400000 0x8bfffffff8000003 0xfe2fffffffe00000

def z1000 : W := mkw 0xbb7e36ecb0000000 0x02edf8dbb2c00000 0x8bfffffff8000003 0xfe2fffffffe00000

def z1001 : W := mkw 0x42c0d811c5a0d246 0x090b036047168349 0x6fe0f8f1c7f0ffdf 0xedbf83e3c71fc3ff

def z1002 : W := mkw 0x6bfad4fda0000000 0x01afeb53f6800000 0x8bfffffff8000003 0xfe2fffffffe00000

def z1003 : W := mkw 0xfaeef6fdb0000000 0x03ebbbdbf6c00000 0x806ffffff8000000 0xfe01bfffffe00000

def z1004 : W := mkw 0x035d2b0000666000 0x200d74ac00019980 0x5fffff0000fff033 0xf17ffffc0003ffc0

def z1005 : W := mkw 0x0026328490100800 0x000098ca12404020 0xcc7fff8ff8f00e0a 0xfb31fffe3fe3c038

def z1006 : W := mkw 0xbd1f272e3a4f2491 0xa6f47c9cb8e93c92 0x901f070e380f0020 0x12407c1c38e03c00

def z1007 : W := mkw 0x0880813b6903b6c8 0x00220204eda40edb 0xff9087ffff0fffff 0x5ffe421ffffc3fff

def z1008 : W := mkw 0x42c0d851c5b0db46 0x090b03614716c36d 0x6780f871c7f0ffdd 0x659e03e1c71fc3ff

def z1009 : W := mkw 0x2f7900e806dc0981 0x04bde403a01b7026 0x7fff00f007ff0fef 0x8dfffc03c01ffc3f

def z1010 : W := mkw 0x3d1f272e1a4f2491 0xf4f47c9cb8693c92 0x901f070e380f0020 0x12407c1c38e03c00

def z1011 : W := mkw 0xe02632c490000000 0x038098cb12400000 0x887fff8ff8000002 0xfa21fffe3fe00000

def z1012 : W := mkw 0xb91e362cb0000000 0x02e478d8b2c00000 0x801fff0ff8000000 0x72007ffc3fe00000

def z1013 : W := mkw 0xfbfef6fdb0100906 0x03effbdbf6c04024 0x8bfffffff8000003 0xfe2fffffffe00000

def z1014 : W := mkw 0x00273b8698676410 0xa0009cee1a619d90 0xdc7fff8ff8fff032 0xfb71fffe3fe3ffc0

def z1015 : W := mkw 0x040109024fffffdb 0xb4100424093fffff 0x7400000007fffffc 0x01d00000001fffff

def z1016 : W := mkw 0xf2e8d8d1c5b0db46 0x0bcba3634716c36d 0x6fe0f8f1c7f0ffdf 0xedbf83e3c71fc3ff

def z1017 : W := mkw 0x5fddef7927eee1cc 0x7d7f77bde49fbb87 0x7fffff7007fff1f7 0xf5fffffdc01fffc7

def z1018 : W := mkw 0xfbdef67db0000000 0x03ef7bd9f6c00000 0x839fff7ff8000001 0x760e7ffdffe00000

def z1019 : W := mkw 0x066300c606dd0d81 0x84198c03181b7436 0xffff00fe07ff0fef 0x8ffffc03f81ffc3f

def z1020 : W := mkw 0x00073b06d8677612 0xa0001cec1b619dd8 0xdc7fff0ff8fff032 0xf371fffc3fe3ffc0

def z1021 : W := mkw 0x682210ffe8111fcf 0x81a08843ffa0447f 0x800000fff8000fcc 0x0e000003ffe0003f

def z1022 : W := mkw 0x0f7900ea06dd0d80 0x043de403a81b7436 0xffff00fe07ff0fef 0x8ffffc03f81ffc3f

def z1023 : W := mkw 0xffd8c479278881cc 0x1bff6311e49e2207 0x23800070070001c5 0x048e0001c01c0007

def z1024 : W := mkw 0x4084fb11c122f246 0x290213ec47048bc9 0x0000ff01c000f010 0x700003fc070003c0

def z1025 : W := mkw 0xd084ff11f922f248 0x7b4213fc47e48bc9 0x0000ff01f800f010 0x700003fc07e003c0

def z1026 : W := mkw 0x00221086d8111f93 0x800088421b60447e 0x8000008ff8000fcc 0x0a0000023fe0003f

def z1027 : W := mkw 0x000109024cf77f13 0xa40004240933ddfc 0x5400000000fffe38 0x015000000003fff8

def z1028 : W := mkw 0x000109024977fe5a 0xb00004240925dff9 0x5400000000fffe38 0x015000000003fff8

def z1029 : W := mkw 0x42e2d0d7dd919f56 0x890b8b435f76467d 0xa38000ffff000fcd 0x0e8e0003fffc003f

def z1030 : W := mkw 0x62e8d8d1c5b0db47 0x0d8ba3634716c36d 0x6fe0f8f1c7f0ffdf 0xedbf83e3c71fc3ff

def z1031 : W := mkw 0xfffef6fdb3088000 0x13fffbdbf6cc2200 0xabffffffff000003 0xfeaffffffffc0000

def z1032 : W := mkw 0xfbfef6fdb1008048 0x13effbdbf6c40201 0x8bfffffff8000003 0xfe2fffffffe00000

def z1033 : W := mkw 0x026632c494900900 0x000998cb12524024 0xeffffffffff00fcf 0xffbfffffffffc03f

def z1034 : W := mkw 0xfffef6fdb78881c9 0x17fffbdbf6de2207 0xabffffffff0001c7 0xfeaffffffffc0007

def z1035 : W := mkw 0x0d90843b630996c0 0x00364210ed8c265b 0xff9087ffff0fffff 0x5ffe421ffffc3fff

def z1036 : W := mkw 0xfbfad4fff8111e12 0x83efeb53ffe04478 0x838000fff8000e09 0x0e0e0003ffe00038

def z1037 : W := mkw 0x000109024cf77f12 0xa00004240933ddfc 0x7400000007fffffc 0x01d00000001fffff

def z1038 : W := mkw 0x2f7a00ee06990d80 0x00bde803b81a6436 0xffff00fe07ff0fef 0x8ffffc03f81ffc3f

def z1039 : W := mkw 0x2f7b00ee06cd0480 0x04bdec03b81b3412 0xffff00fe07ff0fef 0x8ffffc03f81ffc3f

def z1040 : W := mkw 0xe82210fff8111f93 0x83a08843ffe0447e 0x800000fff8000fcc 0x0e000003ffe0003f

def z1041 : W := mkw 0x42c1c9534df7ff56 0xa90b07254d37dffd 0x7780007007fffffd 0x05de0001c01fffff

def z1042 : W := mkw 0x00221086d8111f56 0x800088421b60447d 0x8000008ff8000fcc 0x0a0000023fe0003f

def z1043 : W := mkw 0xffddef7927eee181 0x7fff77bde49fbb86 0x7fffff7007fff1f7 0xf5fffffdc01fffc7

def z1044 : W := mkw 0x4084ff11f922f25e 0x390213fc47e48bc9 0x0000ff01f800f010 0x700003fc07e003c0

def z1045 : W := mkw 0x0084bb11d922f252 0x200212ec47648bc9 0x0000ff01f800f010 0x700003fc07e003c0

def z1046 : W := mkw 0x00052b0005e6e000 0x280014ac00179b80 0x7c7fff0007fff032 0xf1f1fffc001fffc0

def z1047 : W := mkw 0x42e0d8d1c5b0db46 0x090b83634716c36d 0xeff0fffffff0ffdf 0xffbfc3ffffffc3ff

def z1048 : W := mkw 0x1fddef2827eee000 0x7c7f77bca09fbb80 0xffffff0e3ffff033 0xf3fffffc38ffffc0

def z1049 : W := mkw 0xbbfef6acb0000000 0x02effbdab2c00000 0x8bffff8ff8000003 0xfa2ffffe3fe00000

def z1050 : W := mkw 0x0d15272a2a4f2488 0x3034549ca8a93c92 0x901f070e380f0020 0x12407c1c38e03c00

def z1051 : W := mkw 0xffddef7927eee144 0x7fff77bde49fbb85 0x7fffff7007fff1f7 0xf5fffffdc01fffc7

def z1052 : W := mkw 0x0595af0007eee000 0x7c1656bc001fbb80 0x7fffff0007fff033 0xf1fffffc001fffc0

def z1053 : W := mkw 0x17ddef00036ee000 0x305f77bc000dbb80 0x7fffff0007fff033 0xf1fffffc001fffc0

def z1054 : W := mkw 0x2d3300ee025d0d81 0x80b4cc03b8097436 0xffff00fe07ff0fef 0x8ffffc03f81ffc3f

def z1055 : W := mkw 0x17ddef1107eee040 0x7c5f77bc441fbb81 0x7fffff7007fff1f7 0xf5fffffdc01fffc7

def z1056 : W := mkw 0x282632ec90000000 0x00a098cbb2400000 0x887ffffff8000002 0xfe21ffffffe00000

def z1057 : W := mkw 0x40273bc6d8777f16 0xa1009cef1b61ddfc 0xdc7fff8ff8fffe3a 0xfb71fffe3fe3fff8

def z1058 : W := mkw 0xd084ff11f922f256 0x2b4213fc47e48bc9 0x0000ff01f800f010 0x700003fc07e003c0

def z1059 : W := mkw 0x1bfef6bdb0000000 0x006ffbdaf6c00000 0x8bfffffff8000003 0xfe2fffffffe00000

def z1060 : W := mkw 0x000109024cf77e12 0xec0004240933ddf8 0x5400000000fffe38 0x015000000003fff8

def z1061 : W := mkw 0xfbfef6fdb0000000 0x03effbdbf6c00000 0xefffffffff000fcf 0xffbffffffffc003f

def z1062 : W := mkw 0x1084ef114122f240 0x784213bc45048bc9 0x0000ff01c000f010 0x700003fc070003c0

def z1063 : W := mkw 0x5084ff11d922f256 0x794213fc47648bc9 0x0000ff01f800f010 0x700003fc07e003c0

def z1064 : W := mkw 0x02c1c80005e4c000 0x080b072000179300 0x7ffff80007fff033 0xe1ffffe0001fffc0

def z1065 : W := mkw 0x040109024fffffcf 0x9c100424093fffff 0x7400000007fffffc 0x01d00000001fffff

def z1066 : W := mkw 0x2f7b00ec06dc0900 0x04bdec03b01b7024 0xffff00fe07ff0fef 0x8ffffc03f81ffc3f

def z1067 : W := mkw 0x00221086d8111eda 0x800088421b60447b 0x8000008ff8000fcc 0x0a0000023fe0003f

def z1068 : W := mkw 0xe0273bc6d8777e12 0xa3809cef1b61ddf8 0xdc7fff8ff8fffe3a 0xfb71fffe3fe3fff8

def z1069 : W := mkw 0x0d10052a6a0b3688 0x10344014a9a82cda 0xff9087ffff0fffff 0x5ffe421ffffc3fff

def z1070 : W := mkw 0x13ddef0005e6e000 0x284f77bc00179b80 0x7fffff0007fff033 0xf1fffffc001fffc0

def z1071 : W := mkw 0x482210fff8111fde 0x81208843ffe0447f 0x800000fff8000fcc 0x0e000003ffe0003f

def z1072 : W := mkw 0x202210c6d8111f13 0x808088431b60447c 0x8000008ff8000e08 0x0a0000023fe00038

def z1073 : W := mkw 0xfbdce67920000000 0x03ef7399e4800000 0x8bfffffff8000003 0xfe2fffffffe00000

def z1074 : W := mkw 0xfbfef6fdb5808000 0x0beffbdbf6d60200 0xabffffffff000003 0xfeaffffffffc0000

def z1075 : W := mkw 0x04052b0006ee6000 0x241014ac001bb980 0x7c7fff0007fff032 0xf1f1fffc001fffc0

def z1076 : W := mkw 0xfffef6fdb2080088 0x13fffbdbf6c82002 0x8bfffffff8000003 0xfe2fffffffe00000

def z1077 : W := mkw 0xfbfef6fdb4800100 0x03effbdbf6d20004 0xabffffffff0001c7 0xfeaffffffffc0007

def z1078 : W := mkw 0x6f7b10ee86dd0d87 0x85bdec43ba1b7436 0xffff00fe07ff0fef 0x8ffffc03f81ffc3f

def z1079 : W := mkw 0xfbfef6fdb1008040 0x03effbdbf6c40201 0xabffffffff0001c7 0xfeaffffffffc0007

def z1080 : W := mkw 0x57ddef1107eee044 0x7d5f77bc441fbb81 0x7fffff0007fff033 0xf1fffffc001fffc0

def z1081 : W := mkw 0x42e0d8d1c4b05b02 0x010b83634712c16c 0x6fe0f8f1c7f0ffdf 0xedbf83e3c71fc3ff

def z1082 : W := mkw 0x04052b00036ee000 0x301014ac000dbb80 0x7c7fff0007fff032 0xf1f1fffc001fffc0

def z1083 : W := mkw 0x113e368490000000 0x0044f8da12400000 0x887fff8ff8000002 0xfa21fffe3fe00000

def z1084 : W := mkw 0x000109024df7fe12 0xa80004240937dff8 0x7400000007fffe38 0x01d00000001ffff8

def z1085 : W := mkw 0x0001090248777eda 0xa00004240921ddfb 0x5400000000fffffc 0x015000000003ffff

def z1086 : W := mkw 0xfbdef63db0000000 0x03ef7bd8f6c00000 0x8bffff0ff8000003 0xf22ffffc3fe00000

def z1087 : W := mkw 0x2f5d2b6806ee6181 0x24bd74ada01bb986 0x7fffff7007fff1f7 0xf5fffffdc01fffc7

def z1088 : W := mkw 0xffd8c479278881c9 0x17ff6311e49e2207 0x23800070070001c5 0x048e0001c01c0007

def z1089 : W := mkw 0x282210eec0111f83 0x80a08843bb00447e 0x800000ffc0000fcc 0x0e000003ff00003f

def z1090 : W := mkw 0x3bfee6fd20000000 0x00effb9bf4800000 0x8bfffffff8000003 0xfe2fffffffe00000

def z1091 : W := mkw 0x5bfcf6f9a0000000 0x016ff3dbe6800000 0x8bfffffff8000003 0xfe2fffffffe00000

def z1092 : W := mkw 0x1d1d272a024f2480 0x7474749ca8093c92 0x901f070e000f0020 0x12407c1c38003c00

def z1093 : W := mkw 0x002210c6d8111f12 0x800088431b60447c 0x800000fff8000fcc 0x0e000003ffe0003f

def z1094 : W := mkw 0x00221086d8111e12 0x800088421b604478 0x8810878ff8000e0a 0x5a20421e3fe00038

def z1095 : W := mkw 0x12c5ef0005e6e000 0x784b17bc00179b80 0x7fffff0007fff033 0xf1fffffc001fffc0

def z1096 : W := mkw 0x2f7b00ee025d0c80 0x80bdec03b8097432 0xffff00fe07ff0fef 0x8ffffc03f81ffc3f

def z1097 : W := mkw 0x051d2b00026e6000 0x241474ac0009b980 0x5c7fff0000fff032 0xf171fffc0003ffc0

def z1098 : W := mkw 0x1485ef0007eee000 0x7c5217bc001fbb80 0x7c7fff0007fff032 0xf1f1fffc001fffc0

def z1099 : W := mkw 0x17ddef0007eee144 0x7c5f77bc001fbb85 0x7fffff0007fff1f7 0xf1fffffc001fffc7

def z1100 : W := mkw 0x277b00c406dc0901 0x849dec03101b7024 0x7fff00f007ff0fef 0x8dfffc03c01ffc3f

def z1101 : W := mkw 0x175d6b0006ee6000 0x6c5d75ac001bb980 0x7fffff0007fff033 0xf1fffffc001fffc0

def z1102 : W := mkw 0x00273b86d8677600 0x20009cee1b619dd8 0xdc7fff8ff8fffe3a 0xfb71fffe3fe3fff8

def z1103 : W := mkw 0x0001080000644000 0x0000042000019100 0x5c7ff80000fff032 0xe171ffe00003ffc0

def z1104 : W := mkw 0x126e728490000000 0x0049b9ca12400000 0x887fff8ff8000002 0xfa21fffe3fe00000

def z1105 : W := mkw 0x0001090248777f93 0xa00004240921ddfe 0x5400000000fffffc 0x015000000003ffff

def z1106 : W := mkw 0x04052b0007eee000 0x7c1014ac001fbb80 0x746f780007fff030 0xa1d1bde0001fffc0

def z1107 : W := mkw 0xbd1f272e3a4f2489 0x96f47c9cb8e93c92 0x901f070e380f0020 0x12407c1c38e03c00

def z1108 : W := mkw 0x040109024ffffeda 0xfc100424093ffffb 0x7400000007fffffc 0x01d00000001fffff

def z1109 : W := mkw 0x00263386d8133e12 0xa00098ce1b604cf8 0x8000078ff8000e08 0x1a00001e3fe00038

def z1110 : W := mkw 0x00253b82c8777e02 0x200094ee0b21ddf8 0xdc7fff8ff8fffe3a 0xfb71fffe3fe3fff8

def z1111 : W := mkw 0x226e32c490000000 0x0089b8cb12400000 0x887fff8ff8000002 0xfa21fffe3fe00000

def z1112 : W := mkw 0x17ddef001feee010 0x7c5f77bc007fbb80 0x7fffff003ffff033 0xf1fffffc00ffffc0

def z1113 : W := mkw 0x10056b0000666000 0x684015ac00019980 0x5c7fff0000fff032 0xf171fffc0003ffc0

def z1114 : W := mkw 0x17ddef1127eee000 0x7c5f77bc449fbb80 0x7fffff01fffff033 0xf1fffffc07ffffc0

def z1115 : W := mkw 0xbbdee63d30000000 0x02ef7b98f4c00000 0x8bfffffff8000003 0xfe2fffffffe00000

def z1116 : W := mkw 0x00052b0000666000 0x200014ac00019980 0x546f780000fff030 0xa151bde00003ffc0

def z1117 : W := mkw 0x024d2b0004e66000 0x240934ac00139980 0x5c7fff0000fff032 0xf171fffc0003ffc0

def z1118 : W := mkw 0x62e2d8d5c5b0db47 0x898b8b635716c36d 0x6fe0f8f1c7f0ffdf 0xedbf83e3c71fc3ff

def z1119 : W := mkw 0x0195af0000666000 0x200656bc00019980 0x5fffff0000fff033 0xf17ffffc0003ffc0

def z1120 : W := mkw 0x0d90813b4b0bb6c0 0x00364204ed2c2edb 0xff9087ffff0fffff 0x5ffe421ffffc3fff

def z1121 : W := mkw 0xbd1f272e3a4f2498 0xb2f47c9cb8e93c92 0x901f070e380f0020 0x12407c1c38e03c00

def z1122 : W := mkw 0x0001090248777f56 0xa00004240921ddfd 0x5400000000fffffc 0x015000000003ffff

def z1123 : W := mkw 0x0084af116922f248 0x300212bc45a48bc9 0x0000ff01f800f010 0x700003fc07e003c0

def z1124 : W := mkw 0x0023008600550c00 0x80008c0218015430 0xffff00fe07ff0fef 0x8ffffc03f81ffc3f

def z1125 : W := mkw 0x5fd8c479278881cc 0x5d7f6311e49e2207 0x23800070070001c5 0x048e0001c01c0007

def z1126 : W := mkw 0xbd98853b6b0bb6c8 0x12f66214edac2edb 0xff9087ffff0fffff 0x5ffe421ffffc3fff

def z1127 : W := mkw 0xfbfef6fdb1008000 0x03effbdbf6c40200 0xefffffffff00f013 0xffbffffffffc03c0

def z1128 : W := mkw 0x082632bdb0000000 0x002098caf6c00000 0x887ffffff8000002 0xfe21ffffffe00000

def z1129 : W := mkw 0x12cdef0005e6e000 0x7c4b37bc00179b80 0x5c7fff0000fff032 0xf171fffc0003ffc0

def z1130 : W := mkw 0x026018c0c5b0db46 0x080980630316c36d 0x6fe0f8f1c7f0ffdf 0xedbf83e3c71fc3ff

def z1131 : W := mkw 0xf99ef63db0000000 0x03e67bd8f6c00000 0x8b9ffffff8000003 0x7e2e7fffffe00000

def z1132 : W := mkw 0x1fddef2807eee080 0x7c7f77bca01fbb82 0x7fffff7007fff1f7 0xf5fffffdc01fffc7

def z1133 : W := mkw 0x17d9cd024ffffe12 0xfc5f6734093ffff8 0x7780000007fffe39 0x01de0000001ffff8

def z1134 : W := mkw 0x42e0d8d185b0c900 0x090b83634616c324 0x6fe0f8f1c7f0ffdf 0xedbf83e3c71fc3ff

def z1135 : W := mkw 0x082210aef8111e9a 0x80208842bbe0447a 0x8000008ff8000e08 0x0a0000023fe00038

def z1136 : W := mkw 0x00072b0658677610 0xa0001cac19619dd8 0xdc7fff8ff8fffe3a 0xfb71fffe3fe3fff8

def z1137 : W := mkw 0x00273b8690776c00 0xa0009cee1a41ddb0 0xdc7fff8ff8fffe3a 0xfb71fffe3fe3fff8

def z1138 : W := mkw 0x0d10013b6a0b36c8 0x00344004eda82cdb 0xff9087ffff0fffff 0x5ffe421ffffc3fff

def z1139 : W := mkw 0x17ddef0007eee0c8 0x7c5f77bc001fbb83 0x7fffff0007fff1f7 0xf1fffffc001fffc7

def z1140 : W := mkw 0x00273a86d0755e02 0x80009cea1b41d578 0xdc7fff8ff8fffe3a 0xfb71fffe3fe3fff8

def z1141 : W := mkw 0x40a098d1c130db46 0x010282634704c36d 0x6fe0f8f1c7f0ffdf 0xedbf83e3c71fc3ff

def z1142 : W := mkw 0x426018d1c4b05b46 0x010980634712c16d 0x6fe0f8f1c7f0ffdf 0xedbf83e3c71fc3ff

def z1143 : W := mkw 0x2f7b04ee26dd0d89 0x94bdec13b89b7436 0xffff00fe07ff0fef 0x8ffffc03f81ffc3f

def z1144 : W := mkw 0x266b00c606dd0d81 0x8499ac03181b7436 0x7fef00f007ff0fef 0x8dffbc03c01ffc3f

def z1145 : W := mkw 0x3d1f272e2a4f2489 0xf4f47c9cb8a93c92 0x901f070e380f0020 0x12407c1c38e03c00

def z1146 : W := mkw 0x02c0c81145b0db46 0x080b03204516c36d 0x6fe0f8f1c7f0ffdf 0xedbf83e3c71fc3ff

def z1147 : W := mkw 0x0d3300ae06dd0d81 0x8434cc02b81b7436 0xffff00fe07ff0fef 0x8ffffc03f81ffc3f

def z1148 : W := mkw 0x00263b86d8337e02 0x000098ee1b60cdf8 0xdc7fff8ff8fffe3a 0xfb71fffe3fe3fff8

def z1149 : W := mkw 0x0d90853b6a0b3680 0x00364214eda82cda 0xff9087ffff0fffff 0x5ffe421ffffc3fff

def z1150 : W := mkw 0x2f59096a4eff7f93 0xa4bd6425a93bfdfe 0x7780007007fffffd 0x05de0001c01fffff

def z1151 : W := mkw 0x17ddef002feee008 0x7c5f77bc00bfbb80 0x7fffff003ffff033 0xf1fffffc00ffffc0

def z1152 : W := mkw 0x40a0d891c130da46 0x090283624704c369 0x6fe0f8f1c7f0ffdf 0xedbf83e3c71fc3ff

def z1153 : W := mkw 0xfbfef6fdb0100900 0x03effbdbf6c04024 0x8bfffffff8000fcf 0xfe2fffffffe0003f

def z1154 : W := mkw 0x00273b84d8667212 0x20009cee136199c8 0xdc7fff8ff8fff032 0xfb71fffe3fe3ffc0

def z1155 : W := mkw 0xd084ff11f922f24e 0x1b4213fc47e48bc9 0x0000ff01f800f010 0x700003fc07e003c0

def z1156 : W := mkw 0xf7ddef4007eee000 0x7fdf77bd001fbb80 0x7fffff0007fff033 0xf1fffffc001fffc0

def z1157 : W := mkw 0x52e0dcd1c5b0db46 0x594b83734716c36d 0x6fe0f8f1c7f0ffdf 0xedbf83e3c71fc3ff

def z1158 : W := mkw 0x000109024977fe56 0xa80004240925dff9 0x5400000000fffe38 0x015000000003fff8

def z1159 : W := mkw 0x17ddef0007eee000 0x7c5f77bc001fbb80 0x77ef780007fff031 0xa1dfbde0001fffc0

def z1160 : W := mkw 0x0f7b00ae06dd0c80 0x843dec02b81b7432 0xffff00fe07ff0fef 0x8ffffc03f81ffc3f

def z1161 : W := mkw 0x402210d7d8111e12 0x810088435f604478 0x800000fff8000e08 0x0e000003ffe00038

def z1162 : W := mkw 0xc0263295b0000000 0x030098ca56c00000 0x887fff8ff8000002 0xfa21fffe3fe00000

def z1163 : W := mkw 0x3fddef6807eee000 0x7cff77bda01fbb80 0x7fffff7007fff033 0xf5fffffdc01fffc0

def z1164 : W := mkw 0x00273b86d8777e12 0xa0009cee1b61ddf8 0x907fff0ff8fff030 0xf241fffc3fe3ffc0

def z1165 : W := mkw 0x04052b00026e6000 0x741014ac0009b980 0x5c7fff0000fff032 0xf171fffc0003ffc0

def z1166 : W := mkw 0x2d3b00ae025d0c81 0x84b4ec02b8097432 0xffff00fe07ff0fef 0x8ffffc03f81ffc3f

def z1167 : W := mkw 0xd026728490000000 0x034099ca12400000 0x887fff8ff8000002 0xfa21fffe3fe00000

def z1168 : W := mkw 0x90263684b0000000 0x024098da12c00000 0x887fff8ff8000002 0xfa21fffe3fe00000

def z1169 : W := mkw 0x0001090248677612 0xa000042409219dd8 0x10000000000ff030 0x0040000000003fc0

def z1170 : W := mkw 0x3fd8c479278881c9 0x5cff6311e49e2207 0x23800070070001c5 0x048e0001c01c0007

def z1171 : W := mkw 0x040109024eff7e12 0xa4100424093bfdf8 0x7400000007fffe38 0x01d00000001ffff8

def z1172 : W := mkw 0x100d2b0000666000 0x644034ac00019980 0x5c7fff0000fff032 0xf171fffc0003ffc0

def z1173 : W := mkw 0x37ddef4007eee101 0x7cdf77bd001fbb84 0x7fffff0007fff033 0xf1fffffc001fffc0

def z1174 : W := mkw 0x00a09891c5b0db46 0x080282624716c36d 0x6fe0f8f1c7f0ffdf 0xedbf83e3c71fc3ff

def z1175 : W := mkw 0x57ddef5107eee000 0x7d5f77bd441fbb80 0x7fffff7007fff033 0xf5fffffdc01fffc0

def z1176 : W := mkw 0x0085eb000166e000 0x280217ac00059b80 0x5c7fff0000fff032 0xf171fffc0003ffc0

def z1177 : W := mkw 0xfbfef6fdb00000c8 0x03effbdbf6c00003 0x8bfffffff80001c7 0xfe2fffffffe00007

def z1178 : W := mkw 0xfffef6fdb2080080 0x03fffbdbf6c82002 0xabffffffff0001c7 0xfeaffffffffc0007

def z1179 : W := mkw 0x6fd8c479278881cd 0x1dbf6311e49e2207 0x23800070070001c5 0x048e0001c01c0007

def z1180 : W := mkw 0x026109c24cf77f12 0xa00984270933ddfc 0x7fe000f007ffffff 0x8dff8003c01fffff

def z1181 : W := mkw 0x02e0d8c0c5b0db02 0x080b83630316c36c 0x6fe0f8f1c7f0ffdf 0xedbf83e3c71fc3ff

def z1182 : W := mkw 0x2a6300ee04d50d81 0x80a98c03b8135436 0xffff00fe07ff0fef 0x8ffffc03f81ffc3f

def z1183 : W := mkw 0x026632c490000000 0x000998cb12400000 0x8bfffffff8000003 0xfe2fffffffe00000

def z1184 : W := mkw 0x07d5ef0007eee000 0x381f57bc001fbb80 0x7fffff0007fff033 0xf1fffffc001fffc0

def z1185 : W := mkw 0x00273b8490766812 0xa0009cee1241d9a0 0xdc7fff8ff8fff032 0xfb71fffe3fe3ffc0

def z1186 : W := mkw 0x175d6b0007eee000 0x7c5d75ac001fbb80 0x7fff780007fff033 0xa1fffde0001fffc0

def z1187 : W := mkw 0xf26f7ac494f44906 0x6fc9bdeb1253d124 0x006f780000f00000 0xa001bde00003c000

def z1188 : W := mkw 0xd086f615b0000000 0x03421bd856c00000 0x801fff0ff8000000 0x72007ffc3fe00000

def z1189 : W := mkw 0x5084ff11e922f24e 0x794213fc47a48bc9 0x0000ff01f800f010 0x700003fc07e003c0

def z1190 : W := mkw 0xfffef6fdb6880000 0x07fffbdbf6da2000 0xabffffffff000003 0xfeaffffffffc0000

def z1191 : W := mkw 0x02e6f28490000000 0x000b9bca12400000 0x8bffff8ff8000003 0xfa2ffffe3fe00000

def z1192 : W := mkw 0x3f7b04ee06dd0d81 0xd4fdec13b81b7436 0xffff00fe07ff0fef 0x8ffffc03f81ffc3f

def z1193 : W := mkw 0xffd8c479278880c8 0x5fff6311e49e2203 0x23800070070001c5 0x048e0001c01c0007

def z1194 : W := mkw 0x00052b0248777e12 0xa00014ac0921ddf8 0xdc7fff8ff8fffe3a 0xfb71fffe3fe3fff8

def z1195 : W := mkw 0x1fddef3927eee000 0x7c7f77bce49fbb80 0x7fffff7007fff033 0xf5fffffdc01fffc0

def z1196 : W := mkw 0x077900c206dd0d81 0x841de403081b7436 0x7fff00f007ff0fef 0x8dfffc03c01ffc3f

def z1197 : W := mkw 0x00273386d8573e00 0x80009cce1b615cf8 0xdc7fff8ff8fffe3a 0xfb71fffe3fe3fff8

def z1198 : W := mkw 0x10a6f68490000000 0x00429bda12400000 0x887fff8ff8000002 0xfa21fffe3fe00000

def z1199 : W := mkw 0x2d1b002e06dd0d81 0x84b46c00b81b7436 0xff9f00fe07ff0fef 0x0ffe7c03f81ffc3f

def z1200 : W := mkw 0x4080d811c5b0db46 0x090203604716c36d 0x6f80f8f1c7f0ffdf 0x6dbe03e3c71fc3ff

def z1201 : W := mkw 0x0d17232e1a4f2490 0xa0345c8cb8693c92 0x901f070e380f0020 0x12407c1c38e03c00

def z1202 : W := mkw 0x2f7b04ee26dd0d81 0x84bdec13b89b7436 0xffff07fe3fff0fef 0x9ffffc1ff8fffc3f

def z1203 : W := mkw 0xc2e0d8d1f5b0db46 0x0b0b836347d6c36d 0x6fe0f8f1fff0ffdf 0xedbf83e3c7ffc3ff

def z1204 : W := mkw 0xfbfef6fdb4800104 0x0beffbdbf6d20004 0x8bfffffff8000003 0xfe2fffffffe00000

def z1205 : W := mkw 0xf26f7ac494f44901 0xefc9bdeb1253d124 0x006f780000f00000 0xa001bde00003c000

def z1206 : W := mkw 0x282210eed8111e12 0x80a08843bb604478 0x800000fff8000e08 0x0e000003ffe00038

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkA : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z1,z2,z3,z4,z5,z6]),(0,[z7,z8,z0,z1,z2,z4,z5]),(0,[z8,z0,z9,z1,z2,z4,z5]),(0,[z0,z1,z2,z4,z5,z6,z10]),(0,[z0,z1,z2,z11,z4,z5,z6])],[(0,[z12,z0,z1,z2,z4,z5,z6]),(0,[z13,z14,z0,z1,z4,z5,z6]),(0,[z0,z1,z2,z15,z4,z5,z6]),(0,[z0,z1,z2,z16,z4,z5,z6]),(0,[z17,z0,z1,z2,z4,z5,z18]),(0,[z0,z19,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z20,z5,z6]),(0,[z21,z0,z22,z1,z2,z4,z5]),(0,[z0,z23,z2,z4,z24,z5,z6]),(0,[z0,z25,z26,z1,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z27,z6])],[(0,[z14,z0,z1,z4,z5,z28,z6]),(0,[z0,z1,z2,z4,z5,z29,z6]),(0,[z0,z1,z2,z30,z4,z5,z6])],[(0,[z21,z14,z0,z1,z2,z4,z5]),(0,[z8,z0,z1,z31,z2,z4,z5]),(0,[z32,z0,z1,z2,z4,z5,z6])],[(0,[z33,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z34,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z35]),(0,[z0,z1,z2,z4,z5,z6,z18])],[(0,[z36,z0,z1,z2,z4,z5,z6]),(0,[z37,z0,z38,z1,z2,z4,z6]),(0,[z21,z0,z1,z2,z4,z5,z39]),(0,[z0,z1,z2,z4,z40,z5,z6])],[(0,[z0,z1,z41,z2,z4,z5,z6]),(1,[z0,z1,z42,z4,z5,z6]),(0,[z14,z0,z43,z1,z4,z5,z6]),(0,[z0,z1,z2,z4,z44,z5,z6]),(1,[z0,z1,z2,z4,z5,z45]),(0,[z0,z46,z1,z2,z47,z4,z5]),(0,[z0,z1,z2,z4,z5,z48,z6])]],
   [[(0,[z14,z0,z1,z4,z5,z49,z6]),(0,[z50,z8,z0,z1,z2,z4,z5]),(0,[z0,z1,z2,z51,z4,z5,z6]),(0,[z0,z1,z2,z4,z52,z5,z53])],[(0,[z0,z1,z2,z4,z5,z6,z54]),(0,[z0,z1,z2,z4,z5,z55,z6]),(0,[z0,z1,z2,z4,z5,z56,z6])],[(0,[z57,z0,z38,z2,z4,z5,z6]),(0,[z0,z1,z58,z2,z59,z4,z5]),(0,[z0,z1,z60,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z61,z6]),(0,[z62,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z52,z6,z18])],[(0,[z14,z0,z1,z4,z63,z5,z6]),(0,[z0,z1,z31,z2,z4,z5,z6]),(0,[z0,z1,z64,z2,z4,z5,z6]),(1,[z0,z65,z2,z4,z66,z6]),(0,[z0,z67,z1,z2,z4,z5,z6])],[(0,[z57,z0,z68,z2,z4,z5,z6]),(0,[z69,z21,z0,z1,z2,z4,z5]),(0,[z0,z70,z2,z47,z4,z5,z6]),(0,[z0,z71,z1,z47,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z72,z6])],[(0,[z57,z8,z0,z1,z2,z4,z5]),(1,[z0,z1,z2,z4,z5,z55]),(0,[z8,z0,z1,z2,z4,z5,z73]),(0,[z0,z1,z2,z4,z74,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z75])],[(1,[z0,z1,z2,z4,z5,z6]),(0,[z1,z2,z76,z4,z77,z5,z6]),(1,[z0,z1,z2,z4,z5,z78]),(0,[z8,z0,z23,z1,z2,z4,z5]),(0,[z0,z79,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z80,z5,z6]),(0,[z0,z81,z1,z2,z4,z5,z6])],[(1,[z0,z82,z1,z4,z5,z6]),(0,[z14,z0,z1,z4,z5,z6,z83]),(0,[z7,z0,z1,z2,z4,z5,z6]),(0,[z8,z0,z1,z2,z4,z84,z5]),(0,[z0,z23,z1,z2,z85,z5,z6]),(0,[z0,z86,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z87,z6]),(0,[z0,z1,z2,z4,z88,z5,z6]),(0,[z0,z89,z1,z90,z4,z5,z6])]],
   [[(0,[z0,z1,z2,z91,z4,z5,z6]),(0,[z33,z92,z1,z2,z4,z5,z6]),(0,[z93,z0,z65,z1,z4,z5,z6]),(0,[z21,z94,z0,z1,z2,z4,z5]),(0,[z8,z0,z1,z2,z4,z63,z5]),(0,[z0,z1,z2,z4,z5,z6,z95]),(0,[z0,z1,z2,z4,z5,z96,z6]),(0,[z0,z1,z2,z4,z5,z97,z6])],[(0,[z17,z93,z0,z1,z4,z5,z6]),(0,[z93,z1,z2,z59,z4,z5,z6]),(0,[z0,z1,z2,z4,z98,z5,z6]),(0,[z0,z1,z31,z4,z5,z6,z99]),(0,[z0,z1,z2,z4,z100,z5,z6]),(0,[z0,z1,z2,z4,z5,z101,z6])],[(0,[z93,z0,z102,z1,z4,z5,z6]),(0,[z0,z1,z103,z2,z4,z5,z6]),(0,[z8,z1,z2,z4,z5,z6,z104]),(0,[z0,z1,z2,z4,z5,z105,z6]),(0,[z0,z1,z2,z4,z106,z5,z6]),(0,[z107,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z108,z5,z6]),(0,[z0,z1,z2,z4,z5,z109,z6]),(0,[z110,z0,z1,z2,z4,z5,z6])],[(0,[z14,z0,z22,z1,z4,z5,z6]),(0,[z0,z1,z2,z111,z4,z5,z6])],[(0,[z93,z0,z1,z4,z5,z112,z6]),(0,[z0,z1,z2,z2,z4,z5,z6]),(0,[z21,z14,z0,z1,z4,z5,z6]),(0,[z0,z65,z1,z113,z2,z4,z6])],[(0,[z0,z1,z2,z4,z114,z5,z6]),(0,[z14,z14,z0,z1,z4,z5,z6]),(0,[z14,z0,z1,z4,z115,z5,z6]),(0,[z0,z2,z4,z20,z5,z49,z6]),(1,[z116,z0,z1,z2,z4,z5]),(1,[z0,z1,z4,z5,z6,z117]),(0,[z0,z1,z118,z2,z4,z5,z6]),(0,[z0,z119,z1,z2,z4,z5,z6]),(0,[z0,z9,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z120,z6]),(0,[z0,z1,z2,z4,z121,z5,z6])],[(0,[z8,z0,z1,z2,z4,z122,z5]),(0,[z21,z0,z1,z123,z2,z4,z5]),(0,[z0,z1,z124,z2,z4,z5,z6])],[(0,[z0,z1,z2,z125,z4,z5,z6]),(0,[z93,z0,z1,z126,z4,z5,z6]),(0,[z50,z0,z1,z2,z4,z5,z6]),(0,[z8,z0,z1,z2,z59,z4,z5]),(0,[z8,z0,z1,z2,z4,z77,z5]),(1,[z127,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z24,z5,z6]),(0,[z128,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z129,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z130,z18]),(0,[z0,z1,z131,z2,z4,z5,z6])]],
   [[(0,[z93,z0,z1,z4,z5,z132,z6])],[(0,[z14,z0,z1,z4,z5,z53,z6]),(0,[z0,z1,z2,z4,z5,z6,z133]),(0,[z0,z1,z134,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z135,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z136]),(0,[z0,z137,z1,z2,z4,z5,z6])],[(0,[z93,z0,z1,z68,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z138,z6]),(1,[z0,z1,z139,z4,z5,z6]),(1,[z37,z1,z2,z4,z49,z6]),(0,[z0,z140,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z122,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z99]),(1,[z0,z1,z2,z4,z5,z141])],[(0,[z94,z0,z1,z2,z115,z5,z6]),(0,[z8,z0,z38,z1,z2,z4,z5]),(0,[z21,z0,z1,z2,z4,z122,z5]),(0,[z21,z1,z2,z4,z5,z142,z6]),(0,[z0,z1,z2,z4,z5,z6,z117]),(0,[z143,z0,z1,z2,z4,z5,z6])],[(0,[z57,z0,z1,z2,z4,z5,z6]),(0,[z93,z8,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z144,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z145,z6])],[(0,[z93,z0,z146,z1,z4,z5,z6]),(0,[z94,z8,z0,z1,z2,z4,z5]),(0,[z21,z0,z1,z2,z147,z4,z5]),(0,[z0,z1,z2,z148,z4,z5,z6])],[(0,[z14,z0,z1,z47,z4,z5,z6]),(0,[z0,z149,z1,z2,z4,z5,z6]),(0,[z0,z26,z1,z4,z63,z5,z6])],[(0,[z0,z1,z2,z4,z150,z5,z6]),(0,[z151,z93,z0,z1,z4,z5,z6]),(0,[z1,z152,z2,z4,z5,z142,z6]),(1,[z0,z1,z2,z111,z4,z5]),(0,[z0,z153,z1,z2,z4,z5,z6])]],
   [[(1,[z93,z1,z4,z5,z142,z6]),(0,[z0,z1,z76,z4,z154,z5,z6]),(0,[z155,z8,z0,z1,z2,z4,z5]),(0,[z0,z156,z1,z2,z4,z5,z6]),(0,[z157,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z158,z4,z5,z6]),(0,[z0,z1,z2,z159,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z160,z6])],[(0,[z0,z1,z2,z161,z4,z5,z6]),(0,[z0,z1,z162,z2,z4,z5,z6]),(0,[z0,z25,z1,z2,z4,z63,z6]),(0,[z0,z9,z1,z2,z4,z5,z141]),(0,[z0,z1,z2,z4,z163,z5,z6])],[(0,[z94,z0,z9,z1,z2,z5,z6]),(0,[z8,z0,z1,z2,z4,z115,z5]),(0,[z0,z1,z2,z4,z164,z5,z6]),(0,[z0,z1,z2,z4,z5,z165,z6]),(0,[z0,z102,z1,z2,z4,z5,z136])],[(0,[z0,z166,z1,z2,z4,z5,z6]),(0,[z0,z31,z2,z47,z4,z5,z6]),(0,[z0,z1,z2,z167,z47,z4,z5]),(0,[z0,z38,z1,z2,z4,z5,z6]),(0,[z0,z65,z1,z2,z4,z168,z6]),(0,[z0,z9,z1,z2,z4,z5,z169]),(0,[z0,z170,z1,z2,z4,z5,z6])],[(0,[z171,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z172,z6]),(0,[z0,z173,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z174,z5,z6]),(0,[z0,z1,z175,z2,z4,z5,z6]),(0,[z0,z176,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z177,z4,z5,z6])],[(0,[z0,z1,z152,z2,z4,z5,z55]),(0,[z178,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z179,z4,z5,z6]),(0,[z0,z1,z2,z180,z4,z5,z6]),(0,[z0,z181,z1,z2,z4,z5,z6])],[(0,[z0,z1,z152,z2,z4,z5,z6]),(0,[z0,z1,z4,z182,z5,z49,z6]),(0,[z0,z70,z1,z31,z4,z5,z6]),(0,[z0,z1,z2,z4,z183,z5,z6]),(0,[z0,z25,z1,z113,z4,z5,z6])],[(0,[z14,z0,z1,z123,z4,z5,z6]),(0,[z21,z21,z0,z1,z2,z4,z5]),(0,[z184,z21,z0,z1,z2,z4,z5]),(0,[z0,z1,z2,z4,z5,z185,z6])]],
   [[(0,[z0,z186,z1,z2,z4,z5,z6]),(0,[z0,z187,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z188,z4,z5,z6]),(0,[z8,z0,z1,z2,z4,z5,z18])],[(0,[z93,z0,z1,z4,z189,z5,z6]),(0,[z21,z0,z71,z1,z2,z4,z5]),(0,[z0,z1,z2,z190,z4,z5,z6]),(0,[z191,z0,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z192,z4,z5,z6]),(0,[z0,z92,z1,z2,z4,z5,z193]),(0,[z0,z1,z139,z76,z4,z5,z6]),(0,[z0,z194,z1,z2,z4,z5,z6]),(0,[z0,z22,z1,z195,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z196,z6]),(0,[z0,z1,z2,z4,z5,z197,z6])],[(0,[z33,z0,z92,z2,z4,z5,z6]),(0,[z93,z198,z0,z1,z4,z5,z6]),(0,[z17,z14,z0,z1,z4,z5,z6]),(0,[z199,z8,z0,z1,z2,z4,z5]),(0,[z0,z1,z2,z4,z5,z200,z6]),(0,[z0,z1,z2,z4,z201,z5,z6]),(1,[z0,z89,z1,z4,z5,z202]),(0,[z203,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z204,z2,z4,z5,z6])],[(0,[z93,z0,z1,z4,z5,z6,z104]),(0,[z0,z1,z2,z4,z205,z5,z6]),(0,[z0,z1,z2,z4,z5,z206,z6])],[(0,[z207,z93,z0,z1,z4,z5,z6]),(1,[z93,z8,z0,z1,z4,z5]),(0,[z93,z0,z89,z1,z4,z5,z6]),(0,[z0,z1,z2,z59,z4,z5,z6]),(0,[z0,z208,z1,z2,z59,z4,z5]),(0,[z209,z14,z0,z1,z4,z5,z6]),(0,[z0,z210,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z211,z6]),(0,[z0,z212,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z39,z6])],[(0,[z0,z1,z213,z2,z4,z5,z6]),(0,[z0,z1,z113,z2,z4,z5,z6])],[(0,[z0,z0,z1,z2,z4,z5,z6]),(0,[z155,z0,z1,z2,z4,z5,z6]),(0,[z0,z22,z1,z214,z4,z5,z6])]],
   [[(0,[z0,z1,z2,z4,z215,z5,z6]),(0,[z94,z0,z23,z1,z2,z5,z6]),(0,[z0,z1,z216,z2,z4,z5,z6])],[(0,[z217,z0,z1,z2,z4,z5,z6]),(1,[z21,z8,z1,z2,z4,z5]),(0,[z0,z1,z2,z4,z218,z5,z6]),(0,[z0,z1,z219,z2,z4,z5,z6]),(0,[z0,z1,z220,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z221,z5,z6])],[(0,[z21,z0,z1,z222,z2,z4,z5]),(0,[z0,z1,z2,z4,z5,z223,z6]),(0,[z0,z1,z4,z63,z5,z224,z6]),(0,[z225,z1,z2,z4,z5,z6,z99]),(0,[z226,z0,z1,z2,z4,z5,z6]),(1,[z0,z1,z2,z4,z52,z18])],[(0,[z0,z1,z227,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z228]),(0,[z0,z229,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z230,z4,z5,z6])],[(0,[z0,z1,z2,z4,z77,z5,z6]),(0,[z0,z1,z231,z2,z4,z5,z6]),(0,[z21,z0,z70,z1,z2,z4,z5]),(1,[z0,z26,z1,z122,z5,z6]),(0,[z17,z0,z1,z2,z4,z52,z6])],[(0,[z69,z0,z1,z2,z4,z5,z6]),(0,[z0,z232,z1,z2,z4,z5,z6]),(0,[z21,z0,z26,z1,z2,z4,z5]),(1,[z0,z1,z2,z233,z4,z6]),(1,[z0,z1,z123,z147,z5,z6]),(0,[z0,z234,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z235,z5,z6]),(0,[z0,z1,z236,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z237,z6])],[(0,[z0,z238,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z239,z5,z6])],[(0,[z0,z1,z2,z4,z5,z240,z6]),(0,[z93,z93,z0,z1,z4,z5,z6]),(0,[z14,z0,z1,z4,z66,z5,z6]),(0,[z14,z0,z1,z4,z5,z202,z6]),(0,[z0,z1,z152,z2,z4,z5,z241]),(0,[z0,z1,z2,z4,z5,z5,z6]),(0,[z0,z1,z2,z4,z5,z242,z6]),(0,[z0,z1,z243,z2,z4,z5,z6])]],
   [[(1,[z0,z244,z1,z2,z4,z6]),(0,[z0,z245,z1,z68,z2,z4,z5]),(0,[z246,z14,z0,z1,z4,z5,z6]),(1,[z0,z247,z1,z2,z5,z6]),(0,[z21,z0,z0,z1,z2,z4,z5]),(0,[z21,z0,z1,z2,z85,z4,z5]),(0,[z0,z1,z2,z4,z248,z5,z6]),(0,[z0,z1,z2,z249,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z6,z241]),(0,[z0,z1,z2,z4,z5,z6,z250])],[(0,[z0,z251,z1,z2,z4,z5,z6]),(0,[z14,z0,z71,z1,z4,z5,z6]),(0,[z199,z0,z1,z2,z4,z5,z6]),(0,[z0,z26,z1,z123,z4,z5,z6]),(0,[z0,z252,z1,z2,z4,z5,z6])],[(1,[z0,z1,z4,z182,z5,z6]),(0,[z0,z1,z2,z4,z5,z253,z6]),(0,[z0,z1,z2,z4,z5,z254,z6]),(0,[z0,z9,z1,z2,z4,z115,z6]),(1,[z0,z1,z4,z5,z255,z6])],[(1,[z0,z187,z1,z2,z4,z5]),(0,[z0,z1,z2,z256,z4,z5,z6]),(0,[z8,z0,z1,z2,z4,z5,z136]),(0,[z0,z146,z1,z2,z4,z5,z6]),(0,[z0,z1,z123,z2,z115,z5,z6]),(0,[z0,z257,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z52,z5,z6])],[(0,[z13,z0,z1,z2,z4,z5,z6]),(0,[z8,z0,z1,z2,z4,z5,z99]),(0,[z0,z1,z2,z4,z5,z258,z6])],[(0,[z0,z259,z1,z2,z4,z5,z6]),(0,[z199,z0,z9,z1,z2,z4,z6]),(0,[z0,z1,z4,z5,z260,z6,z104]),(0,[z0,z1,z2,z4,z5,z6,z261])],[(1,[z8,z1,z152,z2,z4,z5]),(0,[z0,z1,z2,z4,z262,z5,z6]),(0,[z0,z71,z1,z2,z4,z5,z6]),(0,[z0,z2,z4,z66,z5,z168,z6]),(0,[z0,z263,z1,z2,z4,z5,z250]),(0,[z0,z1,z2,z4,z264,z5,z6])]],
   [[(0,[z93,z37,z0,z1,z4,z5,z6]),(0,[z0,z265,z1,z2,z4,z5,z6]),(0,[z8,z0,z22,z1,z2,z4,z5]),(0,[z0,z1,z2,z4,z266,z5,z6]),(0,[z0,z1,z2,z4,z5,z267,z6]),(0,[z0,z1,z2,z268,z4,z5,z6]),(0,[z269,z0,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z182,z5,z6]),(0,[z0,z65,z2,z4,z66,z5,z6]),(0,[z0,z263,z22,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z255,z6])],[(0,[z57,z0,z92,z2,z4,z5,z6]),(1,[z21,z93,z0,z1,z4,z5]),(0,[z14,z0,z1,z4,z5,z6,z18]),(0,[z14,z8,z0,z1,z2,z4,z5]),(0,[z270,z8,z0,z1,z2,z4,z5]),(0,[z0,z1,z2,z4,z5,z6,z271]),(0,[z0,z1,z113,z2,z4,z63,z6])],[(0,[z0,z1,z2,z4,z5,z45,z6]),(0,[z0,z272,z1,z2,z4,z5,z6]),(0,[z0,z273,z1,z2,z4,z5,z6])],[(0,[z14,z0,z1,z4,z44,z5,z6]),(0,[z8,z0,z1,z2,z4,z5,z39]),(1,[z0,z1,z274,z2,z5,z6]),(0,[z0,z263,z1,z90,z2,z4,z5]),(0,[z0,z1,z2,z4,z5,z53,z130])],[(0,[z14,z0,z70,z1,z4,z5,z6])],[(0,[z93,z0,z1,z4,z275,z5,z6]),(0,[z14,z0,z1,z276,z4,z5,z6]),(0,[z14,z0,z26,z1,z4,z5,z6]),(0,[z0,z212,z1,z4,z5,z39,z6]),(0,[z277,z0,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z278,z6]),(0,[z93,z0,z1,z76,z4,z5,z6]),(0,[z93,z0,z1,z4,z63,z5,z6]),(0,[z0,z279,z1,z2,z4,z5,z6]),(1,[z14,z8,z0,z1,z4,z5]),(0,[z0,z1,z2,z4,z5,z280,z6]),(0,[z0,z1,z2,z281,z4,z5,z6]),(0,[z0,z282,z1,z2,z4,z5,z6]),(0,[z225,z0,z1,z2,z4,z5,z6])]],
   [[(0,[z283,z93,z0,z1,z4,z5,z6]),(0,[z93,z199,z0,z1,z4,z5,z6]),(1,[z0,z284,z1,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z285,z6])],[(0,[z57,z0,z2,z85,z4,z5,z6]),(0,[z14,z0,z0,z1,z4,z5,z6]),(0,[z0,z1,z2,z286,z4,z5,z6]),(1,[z0,z46,z1,z2,z4,z5]),(0,[z287,z0,z1,z2,z4,z5,z6])],[(1,[z0,z245,z1,z2,z4,z5]),(0,[z93,z33,z0,z1,z4,z5,z6]),(0,[z0,z288,z1,z2,z4,z5,z6]),(0,[z0,z1,z289,z2,z4,z5,z6])],[(0,[z0,z290,z1,z68,z2,z5,z6]),(1,[z0,z291,z2,z4,z5,z6]),(0,[z292,z0,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z293,z6]),(0,[z0,z1,z2,z294,z4,z5,z6]),(0,[z0,z38,z2,z4,z5,z168,z6])],[(0,[z295,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z296,z6]),(0,[z0,z1,z2,z76,z4,z5,z297]),(0,[z0,z1,z298,z2,z4,z5,z6]),(0,[z0,z1,z195,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z299,z5,z6]),(0,[z0,z1,z123,z2,z4,z5,z6]),(0,[z0,z300,z1,z2,z4,z5,z6])],[(0,[z14,z0,z1,z4,z98,z5,z6]),(0,[z0,z301,z1,z2,z4,z5,z6]),(0,[z0,z9,z1,z2,z4,z39,z6])],[(0,[z8,z0,z25,z1,z2,z4,z5]),(0,[z0,z1,z2,z4,z302,z5,z6]),(0,[z0,z1,z2,z4,z5,z303,z6]),(0,[z17,z0,z1,z2,z4,z53,z6])]],
   [[(0,[z184,z0,z1,z2,z4,z5,z6]),(0,[z304,z14,z0,z1,z4,z5,z6]),(0,[z116,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z305,z6]),(0,[z0,z25,z1,z2,z4,z5,z6]),(0,[z0,z306,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z307,z4,z5,z6])],[(0,[z93,z14,z0,z1,z4,z5,z6]),(0,[z14,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z308,z6]),(0,[z0,z1,z2,z4,z309,z5,z6]),(0,[z0,z1,z2,z4,z5,z310,z6]),(0,[z1,z2,z311,z47,z4,z5,z6]),(0,[z0,z1,z2,z4,z312,z5,z6]),(0,[z0,z1,z2,z4,z313,z5,z6]),(0,[z0,z1,z90,z2,z4,z5,z99]),(0,[z0,z1,z4,z5,z255,z39,z6])],[(0,[z0,z1,z2,z4,z314,z5,z6]),(0,[z93,z0,z9,z1,z4,z5,z6]),(0,[z0,z291,z2,z4,z5,z49,z6]),(0,[z0,z1,z2,z4,z5,z6,z315]),(0,[z316,z0,z1,z2,z4,z5,z6])],[(0,[z8,z0,z92,z1,z2,z4,z5]),(0,[z21,z0,z1,z2,z4,z5,z202]),(0,[z0,z26,z1,z2,z115,z5,z6]),(1,[z225,z1,z2,z4,z5,z6])],[(0,[z14,z0,z1,z4,z24,z5,z6]),(0,[z8,z0,z1,z123,z2,z4,z5]),(0,[z21,z0,z25,z1,z2,z4,z5]),(0,[z0,z1,z2,z233,z47,z4,z6])],[(0,[z317,z0,z1,z2,z4,z5,z6]),(0,[z318,z93,z0,z1,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z319,z6]),(0,[z0,z1,z2,z4,z320,z5,z6]),(0,[z321,z0,z1,z2,z4,z5,z6]),(0,[z322,z0,z1,z2,z4,z5,z6]),(0,[z0,z323,z1,z2,z4,z5,z6]),(0,[z0,z324,z1,z2,z4,z5,z6])],[(0,[z57,z1,z152,z2,z4,z5,z6]),(0,[z93,z0,z1,z31,z4,z5,z6]),(0,[z14,z0,z1,z325,z4,z5,z6]),(0,[z14,z0,z1,z4,z5,z6,z136]),(0,[z0,z326,z1,z2,z4,z5,z6]),(0,[z0,z327,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z328,z5,z6]),(0,[z0,z329,z1,z2,z4,z5,z6])],[(0,[z0,z330,z1,z68,z2,z5,z6]),(0,[z14,z0,z1,z4,z5,z6,z99]),(0,[z0,z1,z2,z4,z5,z331,z6]),(0,[z21,z0,z1,z332,z2,z4,z5]),(1,[z0,z333,z1,z2,z4,z6]),(0,[z0,z334,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z335,z6])]],
   [[(0,[z21,z0,z92,z1,z2,z4,z5]),(0,[z0,z1,z2,z4,z5,z112,z6]),(0,[z93,z1,z2,z4,z5,z142,z6]),(1,[z0,z208,z1,z2,z4,z5]),(0,[z0,z1,z276,z2,z4,z5,z6]),(0,[z21,z0,z1,z2,z336,z4,z5]),(0,[z0,z1,z337,z2,z4,z5,z6])],[(0,[z338,z93,z0,z1,z4,z5,z6]),(0,[z0,z1,z2,z111,z4,z77,z5]),(0,[z199,z0,z38,z1,z2,z4,z6]),(0,[z8,z0,z1,z2,z4,z5,z224]),(0,[z0,z1,z339,z2,z4,z5,z6]),(0,[z21,z0,z1,z113,z2,z4,z5]),(0,[z0,z340,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z341,z4,z5,z6]),(1,[z0,z25,z1,z4,z224,z6]),(0,[z0,z342,z1,z2,z4,z5,z6])],[(0,[z0,z343,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z344]),(0,[z93,z0,z1,z4,z5,z168,z6]),(0,[z0,z1,z345,z2,z4,z5,z6]),(0,[z8,z0,z1,z2,z4,z5,z53]),(0,[z0,z2,z85,z4,z24,z5,z6]),(0,[z0,z1,z2,z4,z5,z346,z6])],[(0,[z347,z14,z0,z1,z4,z5,z6]),(0,[z8,z0,z1,z2,z147,z4,z5]),(0,[z348,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z123,z2,z147,z5,z6]),(0,[z0,z102,z1,z2,z249,z5,z6]),(0,[z0,z1,z2,z4,z5,z349,z6])],[(0,[z0,z1,z2,z4,z5,z132,z6]),(0,[z0,z1,z2,z4,z5,z6,z350]),(0,[z0,z1,z2,z4,z351,z5,z6]),(0,[z8,z0,z1,z2,z4,z5,z250]),(0,[z0,z1,z2,z4,z352,z5,z6])],[],[(0,[z93,z0,z1,z85,z4,z5,z6]),(0,[z21,z0,z1,z2,z4,z5,z224]),(0,[z0,z353,z1,z2,z4,z5,z6])],[(0,[z92,z1,z68,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z354]),(1,[z8,z1,z2,z4,z5,z104]),(0,[z21,z0,z1,z2,z4,z5,z53]),(0,[z0,z1,z2,z4,z5,z6,z355]),(0,[z356,z0,z1,z2,z4,z5,z6]),(0,[z0,z9,z1,z123,z2,z5,z6]),(0,[z0,z357,z1,z2,z4,z5,z6])]],
   [[(0,[z93,z0,z23,z1,z4,z5,z6]),(0,[z0,z358,z1,z2,z4,z5,z6]),(0,[z359,z0,z1,z2,z4,z5,z6]),(1,[z1,z2,z4,z5,z6,z261]),(1,[z0,z1,z2,z249,z5,z136])],[(0,[z0,z1,z360,z2,z4,z5,z6]),(1,[z94,z1,z2,z76,z5,z6]),(0,[z0,z361,z1,z2,z4,z5,z6]),(0,[z21,z0,z1,z2,z4,z5,z250])],[(0,[z0,z187,z1,z68,z2,z4,z5]),(0,[z362,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z90,z2,z4,z5,z202])],[(0,[z92,z1,z152,z2,z4,z5,z6]),(0,[z363,z93,z0,z1,z4,z5,z6]),(0,[z0,z2,z161,z4,z77,z5,z6]),(0,[z37,z0,z1,z2,z4,z275,z6]),(1,[z0,z38,z2,z4,z168,z6]),(0,[z0,z1,z2,z4,z5,z364,z6])],[(0,[z0,z1,z2,z365,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z366,z6]),(0,[z0,z26,z1,z2,z4,z5,z6]),(0,[z0,z367,z1,z2,z4,z5,z6]),(0,[z0,z368,z1,z2,z4,z5,z6]),(0,[z0,z369,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z370,z6])],[(0,[z0,z1,z68,z2,z4,z5,z6]),(0,[z0,z371,z1,z2,z4,z5,z6]),(0,[z14,z0,z25,z1,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z372,z6])],[(1,[z0,z1,z2,z373,z4,z6]),(0,[z37,z0,z65,z1,z2,z4,z6]),(0,[z21,z0,z1,z90,z2,z4,z5]),(1,[z0,z1,z2,z167,z4,z5])],[(0,[z0,z1,z374,z2,z4,z5,z6]),(0,[z8,z0,z71,z1,z2,z4,z5]),(0,[z0,z1,z375,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z53,z6,z18])]],
   [[(0,[z37,z14,z0,z1,z4,z5,z6]),(0,[z14,z0,z1,z4,z5,z200,z6]),(0,[z0,z1,z2,z373,z4,z77,z6]),(0,[z376,z0,z1,z2,z4,z5,z6]),(0,[z0,z26,z23,z1,z2,z5,z6]),(0,[z0,z1,z2,z249,z5,z6,z136])],[(0,[z14,z0,z92,z1,z4,z5,z6]),(0,[z0,z146,z2,z85,z4,z5,z6]),(0,[z377,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z378,z5,z6]),(0,[z0,z1,z379,z2,z4,z5,z6])],[(0,[z14,z0,z1,z59,z4,z5,z6]),(0,[z14,z0,z1,z4,z5,z39,z6]),(0,[z14,z0,z1,z113,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z380,z6]),(0,[z0,z381,z1,z2,z4,z5,z6]),(0,[z0,z382,z1,z2,z4,z5,z6]),(0,[z0,z146,z1,z2,z24,z5,z6]),(0,[z0,z383,z1,z2,z4,z5,z6]),(0,[z384,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z385,z6])],[(0,[z0,z1,z386,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z78]),(0,[z0,z1,z2,z4,z5,z6,z6]),(0,[z0,z65,z1,z2,z4,z66,z6]),(0,[z387,z0,z1,z2,z4,z5,z6])],[(0,[z388,z0,z1,z2,z4,z5,z6]),(0,[z14,z0,z263,z1,z4,z5,z6]),(0,[z0,z1,z2,z4,z389,z5,z6]),(0,[z0,z263,z1,z2,z4,z5,z200]),(0,[z0,z1,z2,z390,z4,z5,z6])],[(0,[z93,z0,z38,z1,z4,z5,z6]),(0,[z93,z0,z1,z4,z5,z224,z6]),(0,[z21,z0,z1,z2,z325,z4,z5]),(0,[z0,z70,z1,z47,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z391,z6]),(0,[z0,z1,z2,z4,z5,z392,z6]),(0,[z393,z0,z1,z2,z4,z5,z6])],[(0,[z347,z21,z0,z1,z2,z4,z5])],[(0,[z0,z1,z2,z4,z394,z5,z6]),(0,[z93,z0,z1,z395,z4,z5,z6]),(0,[z94,z0,z1,z2,z4,z5,z6]),(0,[z0,z89,z1,z31,z4,z5,z6]),(0,[z0,z1,z2,z396,z4,z5,z6])]],
   [[(0,[z198,z0,z1,z2,z76,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z397]),(0,[z0,z1,z2,z4,z5,z6,z104]),(0,[z0,z1,z398,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z399,z6]),(0,[z0,z1,z2,z4,z5,z6,z400])],[(0,[z14,z0,z1,z4,z77,z5,z6]),(0,[z0,z1,z4,z5,z142,z6,z117]),(0,[z0,z401,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z402]),(0,[z0,z1,z2,z4,z403,z5,z6]),(0,[z0,z38,z65,z2,z4,z5,z6]),(0,[z0,z263,z1,z2,z4,z5,z6]),(0,[z404,z0,z1,z2,z4,z5,z6])],[(1,[z0,z186,z1,z2,z4,z6]),(0,[z8,z0,z70,z1,z2,z4,z5]),(0,[z0,z1,z2,z4,z5,z405,z6]),(0,[z0,z1,z2,z4,z5,z406,z6])],[(0,[z93,z0,z1,z4,z5,z142,z6]),(1,[z21,z14,z0,z1,z4,z5]),(0,[z8,z0,z1,z152,z2,z4,z5]),(0,[z8,z0,z26,z1,z2,z4,z5])],[(0,[z0,z1,z2,z407,z4,z5,z6]),(0,[z408,z0,z1,z2,z4,z5,z6]),(0,[z0,z102,z1,z2,z4,z5,z6]),(0,[z409,z0,z1,z2,z4,z5,z6])],[(0,[z0,z1,z1,z2,z4,z5,z6]),(1,[z93,z0,z1,z4,z5,z6]),(0,[z14,z0,z1,z249,z4,z5,z6]),(0,[z0,z1,z274,z2,z47,z5,z6]),(0,[z0,z22,z2,z4,z5,z6,z250]),(1,[z0,z263,z2,z4,z5,z200]),(0,[z410,z0,z1,z2,z4,z5,z6]),(0,[z0,z411,z1,z2,z4,z5,z6])],[(0,[z14,z0,z1,z4,z5,z6,z250]),(0,[z8,z0,z0,z1,z2,z4,z5]),(0,[z8,z0,z1,z2,z85,z4,z5]),(0,[z0,z38,z25,z1,z2,z4,z6]),(0,[z0,z1,z2,z412,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z413,z6]),(0,[z414,z0,z1,z2,z4,z5,z6]),(0,[z17,z0,z1,z2,z4,z5,z53])],[(0,[z14,z0,z1,z90,z4,z5,z6]),(0,[z94,z0,z1,z2,z77,z5,z6]),(0,[z0,z1,z2,z415,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z141]),(0,[z416,z0,z1,z2,z4,z5,z6])]],
   [[(0,[z21,z0,z1,z152,z2,z4,z5]),(0,[z0,z1,z2,z4,z5,z6,z417]),(0,[z0,z1,z2,z4,z5,z418,z6])],[(0,[z0,z1,z419,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z420,z6]),(1,[z0,z1,z2,z4,z421,z6])],[(0,[z0,z422,z1,z2,z4,z5,z6]),(0,[z0,z423,z1,z2,z4,z5,z6]),(1,[z0,z1,z4,z5,z424,z6]),(0,[z0,z1,z2,z4,z5,z6,z425]),(0,[z0,z1,z2,z4,z5,z426,z6]),(0,[z0,z1,z2,z427,z4,z5,z6])],[(0,[z428,z0,z1,z2,z4,z5,z6]),(0,[z93,z0,z1,z147,z4,z5,z6]),(0,[z0,z1,z2,z4,z429,z5,z6]),(0,[z37,z0,z1,z2,z4,z49,z6]),(0,[z0,z430,z1,z2,z4,z5,z6]),(0,[z0,z431,z1,z2,z4,z5,z6]),(0,[z0,z38,z1,z113,z2,z4,z6]),(0,[z0,z263,z89,z1,z2,z4,z5])],[(0,[z93,z0,z1,z4,z5,z130,z6])],[(0,[z0,z82,z1,z68,z4,z5,z6]),(0,[z21,z0,z1,z2,z4,z275,z5])],[(0,[z50,z93,z0,z1,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z308,z49]),(0,[z0,z1,z2,z4,z432,z5,z6]),(0,[z0,z9,z26,z1,z2,z5,z6]),(0,[z0,z1,z123,z2,z122,z5,z6])],[(0,[z0,z1,z2,z4,z5,z6,z433]),(0,[z8,z8,z0,z1,z2,z4,z5]),(0,[z0,z22,z1,z2,z4,z5,z250]),(0,[z0,z1,z2,z434,z4,z5,z6]),(0,[z0,z435,z1,z2,z4,z5,z6])]],
   [[(0,[z0,z238,z1,z68,z4,z5,z6]),(0,[z436,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z437,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z424,z6]),(0,[z21,z0,z65,z1,z2,z4,z5]),(0,[z0,z1,z147,z4,z122,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z438])],[(0,[z0,z1,z58,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z439]),(0,[z0,z1,z2,z4,z440,z5,z6]),(0,[z441,z21,z0,z1,z2,z4,z5]),(0,[z17,z21,z0,z1,z2,z4,z5]),(0,[z0,z442,z1,z2,z4,z5,z6]),(0,[z0,z443,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z444,z4,z5,z6])],[(0,[z0,z1,z126,z2,z4,z5,z6]),(0,[z318,z21,z0,z1,z2,z4,z5]),(0,[z21,z0,z102,z1,z2,z4,z5]),(0,[z0,z1,z2,z4,z5,z6,z445])],[(0,[z57,z93,z0,z1,z4,z5,z6]),(1,[z0,z265,z1,z2,z4,z5]),(0,[z37,z1,z2,z4,z5,z49,z6]),(0,[z0,z1,z2,z4,z5,z446,z6]),(0,[z0,z1,z2,z4,z275,z5,z45]),(0,[z0,z1,z2,z447,z4,z5,z6]),(0,[z448,z0,z1,z2,z4,z5,z6])],[(0,[z21,z8,z0,z1,z2,z4,z5]),(0,[z449,z21,z0,z1,z2,z4,z5]),(0,[z0,z22,z1,z90,z2,z4,z5])],[(0,[z93,z0,z0,z1,z4,z5,z6]),(0,[z8,z0,z1,z2,z76,z4,z5]),(1,[z0,z1,z339,z4,z5,z6]),(0,[z0,z1,z2,z4,z450,z5,z6])],[(0,[z0,z265,z1,z2,z4,z77,z5]),(0,[z0,z1,z2,z4,z451,z5,z6]),(0,[z0,z146,z1,z123,z2,z5,z6])],[(1,[z93,z14,z1,z4,z5,z6]),(0,[z93,z0,z1,z4,z5,z49,z6]),(1,[z0,z1,z195,z4,z5,z6]),(0,[z0,z452,z1,z2,z4,z5,z6])]],
   [[(0,[z0,z1,z103,z4,z275,z5,z6])],[(0,[z14,z0,z1,z152,z4,z5,z6]),(0,[z0,z453,z1,z2,z4,z5,z6]),(0,[z0,z454,z1,z2,z4,z5,z6])],[(0,[z455,z0,z1,z2,z4,z5,z6]),(0,[z33,z0,z2,z4,z66,z5,z6]),(0,[z21,z0,z1,z2,z76,z4,z5]),(0,[z0,z1,z2,z4,z275,z5,z6]),(0,[z0,z38,z1,z2,z4,z168,z6]),(0,[z0,z1,z2,z4,z5,z53,z136])],[(0,[z456,z0,z1,z2,z4,z5,z6]),(0,[z171,z93,z0,z1,z4,z5,z6]),(0,[z14,z1,z152,z2,z4,z5,z6]),(0,[z0,z1,z2,z76,z4,z5,z6]),(0,[z0,z1,z2,z76,z4,z5,z78]),(0,[z0,z1,z2,z4,z457,z5,z6]),(0,[z21,z0,z1,z2,z4,z52,z5]),(1,[z0,z71,z31,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z458]),(0,[z0,z459,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z63,z5,z6])],[(0,[z0,z1,z460,z2,z4,z5,z6]),(0,[z0,z461,z1,z2,z4,z5,z6]),(0,[z0,z462,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z463,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z464]),(0,[z0,z465,z1,z2,z4,z5,z6]),(0,[z0,z466,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z467,z6])],[(0,[z0,z1,z2,z4,z5,z6,z468]),(0,[z0,z290,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z469]),(0,[z0,z1,z4,z5,z202,z6,z99]),(0,[z0,z1,z2,z4,z5,z470,z6])],[(0,[z8,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z336,z4,z5,z6]),(0,[z21,z0,z1,z2,z4,z5,z200]),(0,[z0,z102,z1,z2,z5,z130,z6])],[(1,[z14,z0,z1,z4,z5,z6]),(0,[z93,z0,z1,z4,z471,z5,z6]),(0,[z0,z472,z1,z2,z4,z5,z6]),(0,[z473,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z474,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z18,z136])]],
   [[(0,[z93,z0,z1,z4,z24,z5,z6]),(0,[z0,z475,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z476,z6]),(0,[z0,z1,z2,z373,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z477,z6]),(0,[z0,z478,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z6,z479]),(0,[z0,z480,z1,z2,z4,z5,z6]),(0,[z14,z0,z65,z1,z4,z5,z6]),(0,[z8,z0,z1,z2,z4,z5,z202]),(0,[z481,z0,z1,z2,z4,z5,z6])],[(0,[z482,z0,z1,z2,z4,z5,z6]),(0,[z93,z0,z22,z1,z4,z5,z6]),(0,[z93,z0,z1,z325,z4,z5,z6]),(0,[z0,z1,z2,z4,z483,z5,z6]),(0,[z0,z484,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z485,z6]),(1,[z0,z1,z2,z325,z115,z6])],[(0,[z93,z0,z1,z4,z5,z6,z99]),(0,[z14,z0,z102,z1,z4,z5,z6]),(0,[z21,z0,z1,z2,z4,z5,z6]),(0,[z8,z0,z1,z2,z4,z5,z142]),(0,[z0,z1,z2,z4,z421,z5,z6])],[(0,[z93,z0,z1,z4,z115,z5,z6]),(0,[z0,z486,z1,z2,z4,z5,z6]),(0,[z270,z0,z1,z2,z4,z5,z6]),(1,[z0,z1,z2,z4,z5,z487]),(0,[z0,z1,z2,z4,z5,z488,z6])],[(0,[z57,z1,z68,z2,z4,z5,z6]),(1,[z93,z92,z1,z4,z5,z6]),(0,[z1,z152,z2,z59,z4,z5,z6]),(0,[z14,z8,z0,z1,z4,z5,z6]),(0,[z0,z1,z2,z4,z489,z5,z6]),(0,[z199,z1,z2,z4,z275,z5,z6]),(0,[z0,z490,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z491,z4,z5,z6]),(0,[z37,z0,z1,z2,z325,z4,z6]),(0,[z492,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z493,z4,z5,z6]),(0,[z0,z1,z2,z494,z4,z5,z6]),(0,[z0,z495,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z496,z4,z5,z6]),(0,[z8,z0,z1,z113,z2,z4,z5]),(0,[z0,z1,z2,z4,z84,z5,z6]),(0,[z0,z70,z71,z2,z4,z5,z6]),(0,[z497,z0,z1,z2,z4,z5,z6])]],
   [[(0,[z93,z0,z1,z4,z5,z53,z6]),(0,[z21,z0,z1,z2,z4,z5,z104]),(0,[z21,z0,z1,z2,z4,z5,z142]),(0,[z0,z1,z2,z4,z5,z498,z6]),(0,[z0,z89,z1,z2,z4,z5,z99]),(0,[z0,z1,z2,z115,z5,z39,z6])],[(0,[z0,z330,z1,z2,z4,z5,z6]),(1,[z0,z1,z4,z154,z5,z6]),(0,[z8,z0,z263,z1,z2,z4,z5])],[(0,[z14,z0,z1,z4,z122,z5,z6]),(0,[z0,z1,z2,z233,z4,z5,z6])],[(0,[z0,z1,z499,z2,z4,z5,z6]),(0,[z21,z198,z0,z1,z2,z4,z5]),(1,[z0,z500,z2,z4,z5,z6]),(1,[z0,z2,z4,z20,z5,z6]),(0,[z17,z8,z0,z1,z2,z4,z5]),(0,[z0,z89,z22,z1,z2,z4,z5]),(0,[z0,z1,z2,z4,z5,z501,z6]),(0,[z0,z1,z2,z502,z4,z5,z6])],[(0,[z93,z14,z1,z2,z4,z5,z6]),(0,[z0,z503,z1,z2,z4,z5,z6]),(0,[z0,z504,z1,z2,z4,z5,z6]),(0,[z0,z9,z1,z2,z5,z39,z6])],[(0,[z93,z0,z1,z47,z4,z5,z6]),(0,[z209,z8,z0,z1,z2,z4,z5]),(0,[z21,z0,z89,z1,z2,z4,z5])],[(0,[z14,z0,z146,z1,z4,z5,z6]),(0,[z0,z247,z1,z2,z5,z49,z6]),(0,[z21,z0,z263,z1,z2,z4,z5]),(0,[z0,z1,z2,z4,z5,z168,z6]),(0,[z0,z1,z2,z505,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z169,z6])],[(0,[z0,z1,z2,z4,z154,z5,z6]),(1,[z1,z2,z311,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z506,z6]),(0,[z0,z1,z507,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z508,z6]),(0,[z0,z1,z509,z2,z4,z5,z6])]],
   [[(1,[z57,z93,z1,z4,z5,z6]),(0,[z0,z1,z510,z2,z4,z5,z6]),(0,[z0,z1,z222,z2,z4,z5,z6]),(0,[z0,z70,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z511,z6]),(1,[z0,z1,z90,z4,z5,z99]),(0,[z0,z1,z2,z249,z4,z5,z130])],[(0,[z57,z0,z2,z4,z66,z5,z6]),(0,[z93,z0,z25,z1,z4,z5,z6]),(0,[z21,z0,z1,z2,z4,z164,z5]),(0,[z512,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z513,z2,z4,z5,z6])],[(0,[z0,z500,z2,z4,z77,z5,z6]),(1,[z0,z173,z1,z4,z5,z6]),(0,[z127,z1,z2,z47,z4,z5,z6]),(0,[z0,z1,z2,z85,z4,z5,z6]),(0,[z0,z1,z90,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z514,z6])],[(0,[z33,z0,z23,z2,z4,z5,z6]),(0,[z8,z0,z1,z231,z2,z4,z5]),(0,[z0,z23,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z515]),(0,[z0,z1,z2,z4,z5,z516,z6]),(0,[z0,z1,z517,z2,z4,z5,z6])],[(0,[z0,z208,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z518,z5,z6]),(0,[z8,z0,z1,z90,z2,z4,z5]),(0,[z0,z333,z1,z2,z47,z4,z6]),(0,[z0,z1,z2,z4,z519,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z520])],[(0,[z93,z0,z92,z1,z4,z5,z6]),(0,[z0,z521,z1,z2,z4,z5,z6]),(0,[z522,z8,z0,z1,z2,z4,z5]),(0,[z1,z2,z4,z5,z142,z6,z104]),(0,[z0,z523,z1,z2,z4,z5,z6]),(0,[z0,z146,z26,z1,z2,z5,z6]),(0,[z0,z2,z4,z5,z200,z6,z250]),(0,[z0,z1,z113,z4,z63,z5,z6]),(0,[z0,z1,z524,z2,z4,z5,z6])],[(0,[z93,z0,z1,z123,z4,z5,z6]),(0,[z93,z0,z1,z113,z4,z5,z6]),(1,[z0,z1,z2,z440,z5,z6]),(0,[z0,z1,z332,z2,z4,z5,z6]),(0,[z0,z1,z525,z2,z47,z5,z6]),(0,[z526,z0,z1,z2,z4,z5,z6])],[(0,[z21,z93,z0,z1,z2,z4,z5]),(0,[z0,z1,z2,z4,z5,z527,z6]),(0,[z0,z1,z2,z4,z5,z6,z528])]],
   [[(0,[z0,z1,z2,z4,z529,z5,z6]),(0,[z198,z0,z9,z1,z2,z5,z6]),(0,[z0,z146,z1,z2,z85,z5,z6]),(0,[z0,z530,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z531,z6]),(0,[z0,z1,z2,z4,z5,z532,z6]),(0,[z0,z1,z113,z2,z4,z224,z6]),(0,[z0,z1,z90,z4,z5,z6,z99]),(0,[z0,z1,z2,z4,z533,z5,z6]),(0,[z0,z1,z2,z5,z130,z6,z136])],[(0,[z0,z534,z1,z2,z4,z77,z6]),(0,[z0,z1,z2,z4,z5,z535,z6]),(0,[z0,z1,z2,z4,z5,z536,z6]),(0,[z0,z1,z2,z4,z5,z537,z6])],[(0,[z0,z1,z2,z4,z5,z538,z6]),(1,[z0,z1,z539,z4,z5,z6]),(0,[z441,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z540,z4,z5,z6]),(0,[z0,z25,z1,z4,z5,z224,z6]),(0,[z17,z0,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z193,z6]),(0,[z318,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z541,z6]),(0,[z0,z1,z2,z542,z4,z5,z6]),(0,[z8,z0,z1,z2,z325,z4,z5]),(0,[z0,z1,z2,z4,z5,z543,z6]),(0,[z0,z1,z2,z544,z4,z5,z6]),(0,[z0,z1,z2,z4,z545,z5,z6]),(0,[z0,z9,z25,z1,z2,z4,z6]),(0,[z0,z1,z2,z4,z546,z5,z6])],[(0,[z14,z198,z0,z1,z4,z5,z6]),(0,[z209,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z547,z5,z6]),(0,[z0,z1,z2,z4,z5,z548,z6]),(0,[z0,z22,z1,z2,z4,z5,z200]),(1,[z0,z22,z2,z4,z5,z250])],[(0,[z93,z0,z1,z4,z77,z5,z6]),(0,[z14,z0,z1,z4,z5,z6,z104]),(0,[z449,z0,z1,z2,z4,z5,z6]),(0,[z0,z26,z1,z4,z122,z5,z6]),(0,[z0,z1,z2,z4,z421,z122,z6])],[(0,[z0,z1,z2,z4,z5,z549,z6]),(0,[z0,z92,z1,z550,z4,z5,z6]),(0,[z14,z0,z89,z1,z4,z5,z6]),(0,[z0,z1,z551,z2,z4,z5,z6])],[(0,[z21,z0,z301,z1,z2,z4,z5]),(0,[z552,z21,z0,z1,z2,z4,z5]),(0,[z0,z1,z2,z4,z553,z5,z6])]],
   [[(0,[z554,z0,z1,z2,z4,z5,z6]),(0,[z33,z0,z38,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z189,z5,z6]),(0,[z0,z1,z2,z539,z4,z5,z6]),(0,[z21,z37,z0,z1,z2,z4,z5]),(1,[z0,z1,z4,z5,z260,z6]),(0,[z21,z0,z1,z2,z4,z66,z5]),(0,[z0,z1,z2,z4,z555,z5,z6]),(0,[z0,z9,z1,z113,z2,z4,z6])],[(1,[z93,z8,z1,z2,z4,z5]),(0,[z0,z1,z2,z556,z4,z5,z6]),(0,[z0,z22,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z557,z6]),(0,[z0,z1,z2,z4,z5,z558,z6]),(0,[z0,z1,z2,z4,z5,z224,z6])],[(0,[z217,z14,z0,z1,z4,z5,z6]),(0,[z0,z1,z2,z559,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z297,z6]),(0,[z0,z259,z1,z4,z5,z49,z6]),(0,[z560,z21,z0,z1,z2,z4,z5])],[(0,[z0,z1,z2,z395,z4,z5,z6]),(0,[z0,z1,z139,z2,z4,z5,z6]),(0,[z561,z8,z0,z1,z2,z4,z5]),(0,[z0,z1,z2,z562,z4,z5,z6]),(0,[z21,z0,z1,z2,z249,z4,z5]),(0,[z0,z1,z2,z4,z5,z6,z563])],[(0,[z295,z93,z0,z1,z4,z5,z6]),(0,[z522,z0,z1,z2,z4,z5,z6]),(0,[z564,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z565,z5,z6])],[(0,[z0,z1,z2,z566,z4,z5,z6]),(0,[z0,z1,z339,z4,z5,z6,z104]),(0,[z567,z0,z1,z2,z4,z5,z6]),(0,[z0,z568,z1,z2,z4,z5,z6]),(0,[z0,z26,z1,z2,z147,z5,z6]),(0,[z0,z569,z1,z2,z4,z5,z6])],[(1,[z33,z92,z2,z4,z5,z6]),(0,[z93,z0,z1,z4,z66,z5,z6]),(0,[z93,z0,z1,z4,z5,z202,z6]),(0,[z338,z14,z0,z1,z4,z5,z6]),(0,[z198,z0,z23,z1,z2,z5,z6]),(0,[z198,z0,z146,z1,z2,z5,z6]),(0,[z199,z0,z1,z2,z4,z275,z6]),(0,[z0,z89,z1,z47,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z570,z6]),(0,[z0,z9,z1,z2,z325,z5,z6]),(0,[z0,z571,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z572,z6])],[(1,[z57,z68,z2,z4,z5,z6]),(0,[z246,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z142,z6])]],
   [[(0,[z151,z0,z1,z2,z4,z5,z6]),(0,[z0,z573,z1,z2,z4,z5,z6])],[(0,[z93,z0,z71,z1,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z574,z6])],[(0,[z57,z0,z23,z2,z4,z5,z6]),(0,[z21,z33,z0,z1,z2,z4,z5]),(1,[z0,z2,z161,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z575,z6]),(1,[z0,z330,z1,z2,z5,z6]),(0,[z199,z14,z0,z1,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z576,z6]),(0,[z8,z0,z1,z2,z4,z275,z5]),(0,[z21,z0,z1,z2,z47,z4,z5]),(0,[z0,z1,z2,z4,z5,z577,z6]),(0,[z0,z1,z2,z578,z4,z5,z6])],[(0,[z0,z579,z1,z2,z4,z5,z6]),(0,[z14,z0,z1,z4,z52,z5,z6]),(1,[z198,z1,z2,z77,z5,z6]),(0,[z0,z247,z1,z2,z4,z5,z6]),(0,[z8,z0,z1,z2,z188,z4,z5]),(0,[z21,z0,z1,z2,z4,z5,z168]),(0,[z0,z65,z1,z2,z4,z5,z6])],[],[(0,[z8,z0,z65,z1,z2,z4,z5]),(0,[z0,z1,z2,z4,z5,z580,z6]),(0,[z0,z1,z581,z2,z4,z5,z6])],[(0,[z582,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z583,z4,z5,z6]),(0,[z8,z0,z1,z2,z4,z24,z5]),(0,[z0,z1,z2,z147,z4,z5,z6]),(0,[z0,z584,z1,z2,z4,z5,z6])]],
   [[(0,[z21,z0,z1,z2,z4,z5,z49]),(0,[z116,z0,z1,z2,z4,z5,z49]),(0,[z8,z0,z102,z1,z2,z4,z5]),(0,[z0,z1,z2,z311,z4,z5,z6]),(0,[z0,z1,z2,z4,z585,z5,z6]),(0,[z0,z586,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z130,z6])],[(0,[z0,z587,z1,z2,z4,z5,z6]),(1,[z93,z8,z1,z4,z5,z6]),(0,[z93,z0,z1,z4,z5,z6,z18]),(0,[z93,z8,z0,z1,z2,z4,z5]),(0,[z0,z1,z2,z588,z4,z5,z6]),(0,[z0,z589,z1,z2,z4,z5,z6])],[(0,[z561,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z590,z5,z6]),(0,[z21,z0,z9,z1,z2,z4,z5]),(0,[z0,z591,z1,z2,z4,z5,z6]),(0,[z0,z592,z1,z2,z4,z5,z6]),(0,[z0,z593,z1,z2,z4,z5,z6])],[(1,[z0,z1,z58,z2,z4,z5]),(0,[z0,z1,z2,z4,z5,z6,z594]),(0,[z595,z0,z1,z2,z4,z5,z6])],[(0,[z93,z0,z70,z1,z4,z5,z6]),(0,[z0,z284,z1,z2,z4,z5,z6]),(0,[z8,z0,z1,z596,z2,z4,z5]),(0,[z21,z0,z1,z2,z4,z24,z5]),(0,[z0,z1,z2,z4,z5,z597,z6])],[(1,[z0,z1,z550,z4,z5,z6]),(0,[z93,z0,z1,z4,z5,z6,z54]),(0,[z93,z0,z1,z152,z4,z5,z6]),(0,[z93,z0,z26,z1,z4,z5,z6]),(0,[z0,z1,z598,z2,z4,z5,z6]),(0,[z0,z71,z1,z31,z4,z5,z6]),(0,[z0,z1,z2,z325,z115,z5,z6])],[(0,[z207,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z28,z6]),(0,[z21,z0,z1,z31,z2,z4,z5]),(0,[z0,z599,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z600,z4,z5,z6])],[(0,[z14,z0,z1,z4,z275,z5,z6]),(0,[z0,z601,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z73,z6]),(0,[z0,z173,z1,z4,z5,z142,z6]),(0,[z0,z1,z2,z602,z4,z5,z6])]],
   [[(0,[z8,z0,z1,z68,z2,z4,z5]),(0,[z14,z0,z1,z76,z4,z5,z6]),(0,[z8,z1,z152,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z603,z6]),(0,[z0,z604,z1,z2,z4,z5,z6]),(0,[z0,z605,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z606,z6]),(0,[z0,z1,z2,z4,z607,z5,z6])],[(0,[z0,z1,z2,z608,z4,z5,z6]),(0,[z8,z0,z1,z2,z4,z52,z5]),(0,[z338,z21,z0,z1,z2,z4,z5]),(0,[z0,z1,z274,z2,z4,z5,z6])],[(0,[z0,z244,z1,z68,z2,z4,z6]),(0,[z36,z14,z0,z1,z4,z5,z6]),(0,[z0,z25,z1,z2,z4,z224,z6])],[(0,[z14,z33,z0,z1,z4,z5,z6]),(0,[z0,z1,z2,z550,z4,z5,z6]),(0,[z94,z1,z2,z76,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z49,z6]),(0,[z8,z0,z146,z1,z2,z4,z5])],[(0,[z8,z0,z1,z2,z4,z5,z200]),(0,[z609,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z325,z4,z39,z6])],[(0,[z21,z0,z1,z68,z2,z4,z5]),(0,[z0,z1,z2,z4,z275,z5,z487]),(0,[z0,z610,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z611,z6])],[(0,[z57,z93,z1,z2,z4,z5,z6]),(0,[z199,z0,z1,z2,z4,z49,z6]),(1,[z0,z234,z1,z2,z5,z6])],[(0,[z304,z0,z1,z2,z4,z5,z6]),(1,[z14,z1,z152,z4,z5,z6]),(0,[z0,z25,z65,z1,z2,z4,z6]),(1,[z0,z1,z214,z4,z5,z6]),(0,[z0,z89,z1,z4,z5,z202,z6])]],
   [[(0,[z93,z0,z1,z2,z4,z5,z6]),(1,[z0,z1,z2,z4,z5,z297]),(0,[z0,z612,z1,z2,z4,z5,z6]),(0,[z21,z0,z23,z1,z2,z4,z5]),(0,[z21,z0,z146,z1,z2,z4,z5]),(0,[z613,z0,z1,z2,z4,z5,z6])],[(0,[z93,z8,z0,z1,z4,z5,z6]),(0,[z0,z534,z1,z2,z4,z5,z6]),(0,[z0,z23,z1,z2,z24,z5,z6]),(0,[z614,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z615,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z6,z83]),(0,[z94,z198,z1,z2,z4,z5,z6]),(0,[z21,z0,z1,z2,z4,z63,z5]),(0,[z0,z1,z2,z4,z5,z616,z6]),(0,[z0,z38,z1,z2,z4,z66,z6])],[(1,[z0,z290,z1,z2,z5,z6]),(0,[z0,z1,z2,z4,z471,z5,z6]),(0,[z14,z0,z9,z1,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z617,z6])],[(0,[z21,z0,z1,z2,z4,z451,z5])],[(0,[z93,z0,z1,z4,z5,z6,z136]),(0,[z0,z1,z2,z618,z4,z5,z6]),(0,[z0,z1,z47,z4,z5,z6,z99]),(0,[z619,z0,z1,z2,z4,z5,z6]),(0,[z0,z71,z31,z2,z4,z5,z6]),(0,[z0,z1,z620,z2,z4,z5,z6]),(0,[z0,z1,z2,z214,z4,z5,z6])],[(0,[z621,z0,z1,z2,z4,z5,z6]),(0,[z94,z93,z0,z1,z4,z5,z6]),(0,[z93,z0,z1,z4,z122,z5,z6]),(0,[z317,z14,z0,z1,z4,z5,z6]),(0,[z8,z0,z149,z1,z2,z4,z5]),(0,[z8,z0,z1,z2,z4,z5,z104]),(0,[z0,z1,z2,z325,z4,z5,z6]),(0,[z0,z1,z2,z4,z52,z5,z18])],[(0,[z14,z0,z1,z31,z4,z5,z6])]],
   [[(0,[z552,z0,z1,z2,z4,z5,z6]),(0,[z37,z8,z0,z1,z2,z4,z5]),(0,[z8,z0,z1,z2,z4,z351,z5]),(0,[z21,z0,z1,z2,z294,z4,z5]),(0,[z0,z622,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z623,z6]),(0,[z0,z26,z1,z2,z122,z5,z6]),(0,[z0,z1,z2,z4,z624,z5,z6]),(0,[z0,z1,z2,z4,z115,z5,z6])],[(1,[z93,z1,z59,z4,z5,z6]),(0,[z21,z0,z1,z2,z59,z4,z5]),(0,[z21,z0,z1,z2,z4,z77,z5]),(0,[z0,z1,z2,z4,z5,z625,z6]),(0,[z0,z1,z2,z5,z488,z224,z6]),(1,[z0,z1,z2,z4,z5,z169])],[(1,[z0,z238,z1,z4,z5,z6]),(0,[z347,z0,z1,z2,z4,z5,z6]),(0,[z0,z146,z23,z2,z4,z5,z6]),(1,[z0,z23,z2,z24,z5,z6]),(0,[z626,z0,z1,z2,z4,z5,z6])],[(0,[z93,z92,z1,z2,z4,z5,z6]),(0,[z14,z0,z1,z4,z5,z168,z6]),(0,[z0,z43,z1,z2,z4,z5,z6]),(0,[z560,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z627,z6]),(1,[z0,z1,z103,z4,z5,z6]),(0,[z8,z0,z89,z1,z2,z4,z5]),(0,[z0,z1,z628,z2,z4,z5,z6]),(0,[z0,z629,z1,z2,z4,z5,z6])],[(1,[z0,z1,z2,z4,z5,z241]),(0,[z1,z2,z4,z275,z5,z49,z6]),(0,[z0,z630,z1,z2,z4,z5,z6]),(0,[z0,z102,z1,z2,z4,z5,z130]),(0,[z0,z1,z2,z4,z5,z631,z6]),(0,[z0,z1,z2,z4,z5,z53,z6])],[(0,[z0,z1,z596,z2,z4,z5,z6]),(0,[z21,z0,z38,z1,z2,z4,z5]),(1,[z0,z70,z47,z4,z5,z6]),(0,[z0,z1,z113,z2,z325,z4,z6])],[(0,[z14,z0,z1,z68,z4,z5,z6]),(0,[z0,z1,z2,z632,z4,z5,z6]),(0,[z0,z1,z2,z633,z4,z5,z6]),(0,[z0,z634,z1,z2,z4,z5,z6])],[(0,[z14,z0,z1,z85,z4,z5,z6]),(0,[z21,z8,z1,z2,z4,z5,z6]),(0,[z0,z46,z1,z2,z4,z5,z6])]],
   [[(0,[z57,z14,z0,z1,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z635,z6]),(0,[z0,z636,z1,z2,z4,z5,z6])],[(0,[z57,z33,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z637,z5,z6]),(0,[z93,z0,z480,z1,z4,z5,z6]),(0,[z283,z0,z1,z2,z4,z5,z6]),(0,[z14,z0,z23,z1,z4,z5,z6]),(0,[z638,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z47,z4,z5,z6]),(0,[z0,z1,z2,z4,z639,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z640])],[(0,[z0,z1,z2,z4,z5,z641,z6])],[(0,[z0,z642,z1,z2,z4,z5,z6]),(0,[z0,z500,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z643,z5,z6]),(0,[z338,z8,z0,z1,z2,z4,z5]),(0,[z0,z1,z2,z4,z5,z644,z6])],[(0,[z0,z1,z2,z645,z4,z5,z6]),(0,[z0,z1,z2,z646,z4,z5,z6]),(0,[z198,z0,z1,z2,z115,z5,z6]),(0,[z0,z284,z1,z4,z77,z5,z6]),(0,[z21,z0,z1,z2,z4,z115,z5]),(0,[z0,z647,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z648,z5,z6]),(0,[z0,z1,z649,z2,z4,z5,z6]),(0,[z0,z263,z2,z4,z5,z200,z6]),(0,[z650,z0,z1,z2,z4,z5,z6]),(0,[z1,z2,z4,z5,z6,z261,z99])],[(0,[z0,z1,z2,z651,z4,z5,z6]),(1,[z21,z0,z1,z2,z4,z5]),(0,[z0,z1,z2,z4,z652,z5,z6])],[(0,[z0,z92,z1,z2,z4,z5,z344]),(0,[z198,z8,z0,z1,z2,z4,z5]),(0,[z0,z1,z2,z249,z4,z5,z136]),(0,[z0,z1,z2,z4,z5,z653,z6])],[(0,[z93,z0,z1,z4,z5,z200,z6]),(0,[z14,z0,z1,z4,z5,z538,z6]),(0,[z37,z0,z1,z2,z4,z5,z6]),(0,[z654,z0,z1,z2,z4,z5,z6])]],
   [[],[(0,[z0,z1,z2,z4,z655,z5,z6]),(0,[z93,z0,z1,z4,z5,z39,z6]),(0,[z93,z0,z1,z59,z4,z5,z6]),(0,[z0,z1,z2,z4,z4,z5,z6]),(1,[z0,z259,z1,z4,z5,z6]),(0,[z199,z0,z1,z2,z325,z4,z6]),(0,[z656,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z657,z5,z6]),(0,[z0,z89,z1,z2,z4,z5,z6]),(1,[z0,z102,z1,z2,z5,z130])],[(0,[z94,z0,z1,z2,z76,z5,z6]),(0,[z21,z0,z1,z2,z4,z5,z18]),(0,[z0,z658,z1,z2,z4,z5,z6]),(0,[z0,z333,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z659,z6]),(0,[z0,z1,z660,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z661,z5,z6])],[(0,[z0,z1,z2,z4,z5,z662,z6]),(0,[z93,z0,z263,z1,z4,z5,z6]),(0,[z37,z0,z9,z1,z2,z4,z6])],[(0,[z0,z1,z42,z2,z4,z5,z6]),(0,[z0,z1,z2,z663,z4,z5,z6]),(0,[z664,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z665]),(0,[z0,z89,z1,z2,z4,z5,z202]),(0,[z0,z666,z1,z2,z4,z5,z6]),(1,[z0,z212,z1,z4,z5,z6])],[(0,[z0,z1,z539,z4,z77,z5,z6]),(1,[z0,z534,z1,z2,z4,z6]),(0,[z94,z0,z146,z1,z2,z5,z6]),(0,[z0,z23,z1,z123,z2,z5,z6]),(0,[z0,z1,z2,z4,z5,z667,z6])],[(0,[z0,z1,z668,z2,z4,z5,z6]),(0,[z14,z0,z38,z1,z4,z5,z6]),(0,[z14,z0,z1,z4,z5,z224,z6]),(0,[z8,z0,z1,z2,z4,z66,z5]),(0,[z0,z669,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z670,z6])],[(0,[z33,z0,z2,z85,z4,z5,z6]),(0,[z671,z0,z1,z2,z4,z5,z6])]],
   [[(0,[z0,z82,z1,z2,z4,z5,z6]),(0,[z0,z92,z1,z42,z4,z5,z6]),(0,[z94,z14,z0,z1,z4,z5,z6]),(0,[z0,z672,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z440,z5,z49,z6]),(0,[z127,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z673])],[(0,[z0,z1,z2,z4,z5,z6,z487]),(0,[z8,z0,z1,z2,z249,z4,z5]),(0,[z0,z1,z674,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z675]),(0,[z0,z1,z147,z4,z63,z5,z6])],[(0,[z338,z0,z1,z2,z4,z5,z6]),(0,[z676,z0,z1,z2,z4,z5,z6]),(0,[z12,z8,z0,z1,z2,z4,z5]),(0,[z21,z0,z1,z2,z4,z5,z254]),(0,[z0,z1,z2,z4,z677,z5,z6]),(0,[z678,z0,z1,z2,z4,z5,z6])],[(0,[z57,z21,z0,z1,z2,z4,z5]),(1,[z0,z1,z2,z4,z5,z308])],[(0,[z0,z186,z1,z68,z2,z4,z6]),(0,[z93,z0,z1,z249,z4,z5,z6]),(0,[z14,z0,z1,z4,z5,z142,z6]),(0,[z0,z1,z2,z4,z5,z679,z6])],[(0,[z33,z0,z68,z2,z4,z5,z6]),(0,[z93,z0,z1,z4,z5,z6,z250]),(0,[z198,z0,z1,z2,z4,z5,z6]),(0,[z199,z37,z1,z2,z4,z5,z6]),(0,[z0,z1,z4,z275,z5,z424,z6]),(1,[z0,z1,z525,z2,z5,z6]),(0,[z0,z1,z2,z680,z4,z5,z6]),(0,[z0,z681,z1,z2,z4,z5,z6]),(0,[z0,z682,z1,z2,z4,z5,z6])],[(0,[z93,z0,z1,z90,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z683]),(0,[z8,z0,z1,z2,z4,z5,z130]),(0,[z684,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z685,z5,z6])],[(0,[z0,z92,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z686,z6]),(0,[z0,z1,z687,z2,z4,z5,z6]),(0,[z0,z688,z1,z2,z4,z5,z6])]],
   [[(0,[z8,z33,z0,z1,z2,z4,z5]),(0,[z93,z0,z1,z4,z52,z5,z6]),(0,[z689,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z6,z690]),(0,[z0,z634,z1,z2,z4,z122,z6]),(0,[z0,z1,z2,z4,z5,z6,z691]),(0,[z0,z1,z123,z147,z4,z5,z6]),(1,[z0,z1,z113,z4,z63,z6]),(0,[z0,z1,z692,z2,z4,z5,z6])],[(0,[z8,z0,z1,z2,z47,z4,z5]),(0,[z0,z1,z2,z4,z5,z260,z6]),(0,[z0,z1,z2,z4,z5,z6,z693])],[(2,[z93,z8,z1,z4,z5]),(0,[z21,z93,z0,z1,z4,z5,z6]),(0,[z198,z1,z2,z4,z77,z5,z6]),(0,[z8,z0,z1,z2,z4,z5,z168]),(0,[z0,z1,z525,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z66,z5,z6]),(0,[z0,z1,z2,z4,z5,z694,z6]),(0,[z0,z1,z2,z695,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z202,z6]),(1,[z0,z9,z1,z2,z39,z6]),(0,[z0,z1,z2,z4,z5,z696,z6])],[(0,[z21,z199,z0,z1,z2,z4,z5]),(0,[z21,z0,z1,z2,z4,z5,z130]),(0,[z0,z1,z2,z167,z4,z5,z6]),(1,[z0,z634,z1,z2,z4,z6]),(0,[z0,z25,z1,z147,z4,z5,z6])],[(0,[z363,z0,z1,z2,z4,z5,z6]),(0,[z0,z697,z1,z2,z4,z5,z6]),(0,[z14,z0,z1,z147,z4,z5,z6]),(0,[z0,z291,z1,z2,z4,z5,z6]),(0,[z199,z0,z65,z1,z2,z4,z6]),(1,[z0,z1,z2,z5,z488,z6]),(0,[z0,z1,z2,z4,z698,z5,z6]),(0,[z0,z1,z2,z325,z4,z115,z6])],[(1,[z0,z1,z2,z4,z5,z344]),(0,[z14,z0,z1,z4,z5,z130,z6]),(0,[z198,z0,z1,z2,z77,z5,z6]),(0,[z0,z1,z2,z4,z5,z699,z6]),(0,[z700,z0,z1,z2,z4,z5,z6]),(0,[z0,z234,z1,z2,z5,z224,z6])],[(0,[z0,z1,z701,z2,z4,z5,z6]),(0,[z0,z244,z1,z2,z4,z5,z6]),(0,[z0,z245,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z702,z5,z6]),(1,[z0,z1,z2,z4,z5,z193]),(0,[z14,z0,z1,z588,z4,z5,z6]),(0,[z8,z0,z1,z2,z4,z5,z49]),(0,[z21,z0,z1,z2,z4,z5,z136]),(0,[z703,z0,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z704,z6])],[(1,[z8,z0,z1,z2,z4,z5]),(0,[z8,z0,z1,z2,z562,z4,z5]),(0,[z21,z0,z1,z2,z4,z5,z99]),(0,[z0,z1,z2,z705,z4,z5,z6]),(0,[z0,z706,z1,z2,z4,z5,z6]),(0,[z0,z25,z1,z2,z325,z4,z6])]]]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkB : List (List (List (ℕ × List W))) :=
  [[[(0,[z93,z8,z9,z1,z4,z5]),(0,[z93,z1,z4,z5,z6,z400]),(0,[z0,z1,z2,z4,z5,z169])],[(0,[z0,z265,z284,z1,z4,z5]),(0,[z21,z0,z1,z2,z440,z5]),(0,[z0,z247,z1,z2,z5,z308]),(0,[z127,z1,z4,z5,z6,z99]),(0,[z492,z0,z23,z2,z5,z6])],[(0,[z57,z93,z38,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z707]),(0,[z93,z8,z1,z4,z189,z5]),(0,[z0,z1,z2,z4,z5,z241]),(0,[z708,z0,z1,z4,z5,z6])],[(0,[z0,z1,z4,z709,z5,z6]),(0,[z0,z1,z4,z182,z5,z308]),(0,[z0,z70,z47,z4,z5,z6]),(0,[z225,z1,z47,z4,z5,z6]),(0,[z0,z9,z1,z2,z710,z6])],[(0,[z316,z14,z1,z4,z5,z6]),(0,[z8,z1,z2,z4,z5,z617]),(0,[z552,z0,z1,z2,z451,z5])],[(0,[z0,z711,z1,z2,z4,z5]),(0,[z0,z25,z1,z4,z242,z6]),(0,[z512,z0,z9,z1,z2,z6])],[(0,[z0,z1,z2,z712,z5,z6]),(0,[z0,z1,z2,z4,z713,z6]),(0,[z0,z1,z714,z2,z5,z6]),(0,[z0,z1,z4,z5,z715,z6]),(0,[z0,z716,z1,z4,z5,z6])],[(0,[z0,z717,z2,z4,z5,z6]),(0,[z93,z8,z1,z249,z4,z5]),(0,[z198,z0,z500,z2,z5,z6])],[(0,[z0,z23,z2,z150,z5,z6]),(0,[z0,z330,z82,z1,z5,z6]),(0,[z0,z330,z186,z1,z2,z6]),(0,[z718,z0,z1,z2,z4,z5]),(0,[z0,z1,z2,z4,z719,z5])],[(0,[z0,z2,z720,z24,z5,z6])],[(0,[z57,z290,z68,z2,z5,z6]),(0,[z8,z0,z238,z1,z4,z5]),(0,[z21,z0,z534,z1,z2,z4]),(0,[z37,z272,z1,z2,z4,z6])],[(0,[z0,z1,z721,z4,z5,z6]),(0,[z0,z1,z2,z188,z5,z130]),(0,[z0,z25,z234,z1,z5,z6]),(0,[z225,z1,z90,z4,z5,z99])],[(0,[z93,z8,z1,z4,z471,z5]),(0,[z0,z2,z4,z5,z722,z6])],[(0,[z93,z8,z149,z1,z4,z5]),(0,[z14,z0,z1,z373,z4,z6]),(0,[z14,z0,z1,z167,z4,z5]),(0,[z0,z89,z1,z159,z4,z5])],[(0,[z8,z0,z1,z42,z4,z5]),(0,[z93,z209,z8,z1,z4,z5]),(0,[z14,z0,z208,z1,z4,z5]),(0,[z14,z1,z723,z4,z5,z6]),(0,[z0,z1,z4,z5,z724,z6]),(0,[z0,z26,z1,z100,z5,z6])]],
   [[(0,[z93,z8,z1,z47,z4,z5]),(0,[z21,z0,z500,z2,z4,z5]),(0,[z0,z1,z123,z5,z670,z6]),(0,[z0,z102,z1,z2,z5,z130])],[(0,[z0,z725,z1,z2,z4,z6]),(0,[z93,z8,z0,z1,z4,z5]),(0,[z93,z8,z1,z4,z5,z168]),(0,[z8,z1,z2,z4,z5,z261])],[(0,[z57,z238,z68,z4,z5,z6]),(0,[z0,z1,z726,z4,z5,z6]),(0,[z0,z727,z2,z4,z5,z6])],[(0,[z0,z1,z588,z122,z5,z6])],[(0,[z0,z244,z245,z1,z2,z4]),(0,[z93,z700,z1,z4,z5,z6]),(0,[z0,z1,z2,z4,z728,z6]),(0,[z0,z1,z2,z4,z5,z729])],[(0,[z21,z8,z1,z2,z4,z5])],[(0,[z93,z8,z1,z188,z4,z5]),(0,[z93,z8,z1,z562,z4,z5]),(0,[z0,z2,z730,z4,z5,z6]),(0,[z0,z1,z2,z4,z52,z18])],[(0,[z93,z8,z25,z1,z4,z5]),(0,[z8,z672,z1,z2,z4,z5]),(0,[z0,z1,z2,z4,z731,z5]),(0,[z0,z1,z2,z249,z84,z5])],[(0,[z0,z1,z2,z4,z5,z732]),(0,[z8,z0,z1,z339,z4,z5]),(0,[z733,z0,z1,z2,z4,z5]),(0,[z21,z1,z2,z4,z5,z355])],[(0,[z93,z614,z1,z4,z5,z6])],[(0,[z93,z8,z1,z596,z4,z5]),(0,[z0,z500,z2,z373,z4,z6])],[(0,[z57,z272,z2,z4,z5,z6]),(0,[z1,z2,z4,z5,z261,z241]),(0,[z0,z734,z1,z4,z5,z6]),(0,[z0,z1,z2,z325,z677,z6])],[(0,[z57,z93,z126,z4,z5,z6]),(0,[z93,z0,z187,z1,z4,z5]),(0,[z8,z0,z38,z2,z4,z168])],[(0,[z209,z0,z89,z1,z4,z5]),(0,[z8,z1,z2,z578,z4,z5])],[(0,[z0,z1,z2,z4,z5,z735]),(0,[z0,z1,z42,z4,z5,z193])],[(0,[z57,z93,z68,z4,z5,z6]),(0,[z0,z736,z1,z2,z4,z5]),(0,[z0,z1,z4,z5,z255,z6]),(0,[z0,z1,z147,z737,z5,z6]),(0,[z0,z1,z113,z4,z63,z6])]],
   [[(0,[z93,z0,z1,z325,z115,z6]),(0,[z21,z0,z284,z1,z4,z5]),(0,[z0,z1,z2,z4,z5,z738]),(0,[z8,z630,z1,z2,z4,z5])],[(0,[z0,z739,z1,z2,z4,z5])],[(0,[z93,z62,z1,z4,z5,z6]),(0,[z318,z0,z1,z4,z5,z132]),(0,[z14,z1,z4,z235,z5,z6]),(0,[z8,z0,z71,z31,z4,z5])],[(0,[z0,z740,z1,z2,z4,z5]),(0,[z8,z1,z152,z2,z4,z5])],[(0,[z347,z0,z1,z4,z5,z28]),(0,[z0,z741,z1,z2,z4,z5]),(0,[z0,z742,z1,z2,z4,z6])],[(0,[z57,z93,z8,z1,z4,z5]),(0,[z50,z93,z8,z1,z4,z5]),(0,[z8,z0,z1,z2,z4,z743]),(0,[z127,z1,z525,z2,z5,z6]),(0,[z0,z744,z1,z2,z4,z5])],[(0,[z93,z1,z4,z5,z625,z6]),(0,[z745,z0,z1,z4,z5,z6]),(0,[z0,z1,z4,z5,z746,z6])],[(0,[z33,z2,z4,z652,z5,z6]),(0,[z93,z0,z747,z1,z4,z6]),(0,[z0,z25,z1,z4,z112,z6]),(0,[z21,z0,z2,z161,z4,z5]),(0,[z127,z71,z1,z4,z5,z6]),(0,[z0,z748,z1,z2,z4,z5])],[(0,[z93,z664,z1,z4,z5,z6]),(0,[z8,z1,z2,z4,z5,z405]),(0,[z0,z749,z1,z2,z4,z5]),(0,[z0,z1,z2,z4,z750,z5])],[(0,[z0,z1,z4,z5,z6,z751]),(0,[z0,z1,z539,z373,z4,z6]),(0,[z110,z8,z1,z2,z4,z5]),(0,[z0,z1,z2,z4,z5,z752])],[(0,[z94,z1,z2,z40,z5,z6]),(0,[z0,z23,z2,z720,z5,z6])],[(0,[z0,z1,z2,z753,z5,z6]),(0,[z14,z8,z0,z1,z4,z5]),(0,[z14,z1,z4,z5,z6,z261]),(0,[z8,z0,z1,z113,z4,z63])],[(0,[z0,z1,z754,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z755]),(0,[z209,z0,z1,z596,z4,z5])],[(0,[z92,z1,z756,z4,z5,z6]),(0,[z93,z8,z1,z4,z77,z5]),(0,[z93,z0,z9,z1,z39,z6]),(0,[z0,z333,z1,z274,z2,z6]),(0,[z0,z757,z1,z2,z4,z5])],[(0,[z0,z1,z2,z758,z4,z5]),(0,[z127,z8,z1,z2,z4,z5])]],
   [[(0,[z198,z1,z2,z111,z77,z5]),(0,[z0,z1,z759,z4,z5,z6])],[(0,[z0,z760,z1,z2,z4,z5]),(0,[z8,z0,z1,z525,z2,z5]),(0,[z8,z0,z1,z195,z4,z5]),(0,[z127,z1,z274,z2,z5,z6]),(0,[z0,z9,z1,z255,z39,z6]),(0,[z0,z1,z2,z5,z761,z6])],[(0,[z127,z70,z1,z4,z5,z6]),(0,[z0,z1,z762,z4,z5,z6])],[(0,[z1,z152,z4,z5,z6,z117])],[(0,[z717,z68,z2,z4,z5,z6]),(0,[z0,z2,z85,z702,z5,z6])],[(0,[z93,z8,z22,z1,z4,z5]),(0,[z0,z1,z2,z4,z5,z78])],[(0,[z14,z0,z187,z1,z4,z5]),(0,[z21,z0,z330,z1,z2,z5])],[],[(0,[z198,z194,z1,z2,z5,z6]),(0,[z0,z146,z2,z148,z5,z6])],[(0,[z93,z8,z1,z4,z115,z5]),(0,[z0,z1,z4,z5,z763,z99])],[(0,[z0,z1,z2,z4,z5,z764]),(0,[z14,z0,z1,z325,z115,z6])],[(0,[z0,z82,z186,z1,z4,z6]),(1,[z93,z1,z58,z4,z5]),(0,[z0,z1,z765,z4,z5,z6]),(0,[z0,z333,z1,z2,z4,z6]),(0,[z0,z1,z4,z766,z5,z6]),(0,[z0,z22,z2,z695,z4,z5])],[(0,[z116,z0,z1,z2,z4,z5]),(0,[z0,z1,z737,z122,z5,z6])],[(0,[z0,z1,z767,z4,z5,z6]),(0,[z93,z0,z768,z1,z4,z5]),(0,[z0,z769,z1,z2,z4,z6])],[(0,[z93,z0,z38,z4,z168,z6]),(0,[z8,z0,z1,z139,z4,z5])],[(0,[z93,z8,z1,z4,z5,z18]),(0,[z0,z770,z1,z2,z5,z6]),(0,[z0,z1,z771,z4,z5,z6])]],
   [[(0,[z0,z1,z2,z772,z5,z6]),(0,[z0,z773,z1,z4,z5,z6])],[(0,[z37,z1,z2,z4,z49,z6])],[(0,[z8,z1,z2,z4,z5,z197])],[(0,[z93,z1,z562,z4,z5,z6]),(0,[z21,z409,z1,z2,z4,z5])],[(0,[z1,z4,z5,z142,z774,z6]),(0,[z1,z2,z4,z5,z6,z261]),(0,[z0,z1,z2,z4,z5,z775]),(0,[z21,z0,z1,z776,z4,z5]),(0,[z0,z777,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z778]),(0,[z0,z1,z2,z4,z5,z779])],[(0,[z0,z1,z2,z4,z780,z6]),(0,[z0,z1,z2,z4,z781,z6]),(0,[z0,z1,z103,z4,z5,z487]),(0,[z512,z8,z1,z2,z4,z5]),(0,[z0,z1,z782,z4,z5,z6]),(0,[z0,z1,z167,z4,z5,z99])],[(0,[z0,z1,z2,z4,z5,z783]),(0,[z0,z70,z167,z47,z4,z5]),(0,[z0,z333,z1,z525,z2,z6]),(0,[z0,z1,z2,z4,z5,z784])],[(0,[z0,z1,z2,z4,z5,z785]),(0,[z0,z25,z1,z390,z4,z6]),(0,[z1,z90,z4,z5,z261,z99]),(0,[z0,z1,z4,z5,z202,z763])],[(0,[z14,z0,z9,z1,z39,z6]),(0,[z0,z1,z786,z4,z5,z6]),(0,[z0,z1,z787,z4,z5,z6])],[(0,[z0,z1,z4,z737,z5,z6]),(0,[z788,z1,z2,z4,z5,z6])],[(0,[z171,z93,z8,z1,z4,z5]),(0,[z94,z1,z2,z76,z5,z297])],[(0,[z37,z14,z1,z4,z49,z6]),(0,[z0,z1,z2,z4,z5,z789]),(0,[z0,z1,z2,z4,z5,z790]),(0,[z0,z1,z2,z4,z722,z6]),(0,[z0,z1,z2,z4,z5,z791]),(0,[z0,z1,z792,z4,z5,z6])],[(0,[z21,z0,z1,z2,z233,z4]),(0,[z0,z22,z195,z4,z5,z250])],[(0,[z8,z0,z82,z1,z4,z5]),(0,[z0,z1,z2,z4,z5,z793]),(0,[z225,z1,z90,z2,z4,z5]),(0,[z0,z1,z4,z5,z794,z6])],[(0,[z93,z497,z1,z4,z5,z6]),(0,[z93,z8,z1,z31,z4,z5]),(0,[z14,z0,z1,z4,z795,z6]),(0,[z14,z0,z1,z440,z5,z6]),(0,[z0,z1,z796,z4,z5,z6])],[(0,[z93,z0,z263,z4,z5,z200]),(0,[z8,z1,z2,z4,z5,z241]),(0,[z1,z4,z5,z6,z261,z117])]],
   [[(0,[z57,z14,z68,z4,z5,z6]),(0,[z93,z1,z311,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z797]),(0,[z410,z8,z1,z2,z4,z5]),(0,[z0,z1,z2,z4,z798,z6])],[(0,[z33,z92,z550,z4,z5,z6]),(0,[z93,z521,z1,z4,z5,z6])],[(0,[z93,z0,z1,z4,z5,z45]),(0,[z799,z1,z2,z4,z5,z6]),(0,[z0,z89,z1,z4,z5,z202])],[(0,[z0,z1,z4,z5,z28,z99]),(0,[z198,z8,z1,z2,z77,z5]),(0,[z800,z0,z1,z2,z4,z5]),(0,[z0,z782,z47,z4,z5,z6]),(0,[z0,z89,z1,z4,z5,z305]),(0,[z0,z1,z2,z4,z5,z801])],[(0,[z57,z93,z480,z4,z5,z6]),(0,[z356,z93,z1,z4,z5,z6]),(0,[z0,z534,z1,z2,z111,z4]),(0,[z0,z2,z4,z5,z802,z6])],[(0,[z0,z247,z2,z20,z5,z6]),(0,[z1,z2,z803,z4,z5,z6]),(0,[z0,z1,z2,z5,z804,z6])],[],[(0,[z93,z569,z1,z4,z5,z6]),(0,[z1,z2,z805,z4,z5,z6]),(0,[z0,z291,z2,z4,z5,z308]),(0,[z0,z1,z4,z5,z424,z45]),(0,[z0,z89,z1,z336,z4,z5])],[(0,[z14,z0,z38,z4,z168,z6]),(0,[z8,z0,z1,z2,z806,z5]),(0,[z0,z1,z807,z4,z5,z6]),(0,[z0,z1,z2,z4,z808,z6]),(0,[z0,z1,z809,z4,z5,z6])],[(0,[z93,z0,z1,z4,z5,z6]),(0,[z93,z604,z1,z4,z5,z6]),(0,[z0,z1,z4,z5,z810,z6]),(0,[z0,z811,z1,z4,z5,z6]),(0,[z0,z263,z2,z4,z5,z200]),(0,[z812,z0,z1,z2,z4,z5])],[(0,[z21,z0,z186,z1,z2,z4]),(0,[z93,z8,z1,z395,z4,z5])],[(0,[z93,z1,z550,z4,z5,z6]),(0,[z93,z8,z1,z4,z5,z39]),(0,[z0,z1,z813,z4,z5,z6]),(0,[z0,z26,z1,z122,z5,z6]),(0,[z0,z1,z2,z115,z557,z6])],[(0,[z0,z9,z1,z2,z541,z6]),(0,[z0,z1,z2,z233,z4,z6]),(0,[z0,z1,z2,z5,z710,z6])],[(0,[z0,z2,z4,z814,z5,z6]),(0,[z0,z1,z2,z4,z5,z815]),(0,[z0,z65,z345,z2,z4,z6]),(0,[z8,z0,z1,z2,z4,z421]),(0,[z8,z0,z1,z4,z5,z260]),(0,[z225,z1,z90,z4,z5,z6])],[(0,[z0,z1,z4,z5,z424,z6]),(0,[z0,z1,z4,z5,z816,z6])],[(0,[z1,z152,z2,z4,z5,z193]),(0,[z93,z0,z234,z1,z5,z6])]],
   [[(0,[z0,z817,z1,z4,z5,z6])],[(0,[z0,z634,z26,z1,z4,z6]),(0,[z0,z1,z2,z4,z5,z763])],[(0,[z0,z1,z2,z818,z4,z6])],[(0,[z57,z93,z85,z4,z5,z6]),(0,[z0,z1,z2,z5,z819,z6]),(0,[z8,z0,z291,z2,z4,z5]),(0,[z0,z1,z2,z5,z820,z6])],[(0,[z0,z38,z2,z4,z575,z6]),(0,[z0,z186,z290,z1,z2,z6]),(0,[z1,z723,z59,z4,z5,z6]),(0,[z37,z0,z291,z2,z4,z6]),(0,[z0,z2,z4,z20,z5,z308])],[(0,[z93,z0,z1,z4,z5,z141]),(0,[z0,z259,z1,z440,z5,z6]),(0,[z0,z263,z332,z2,z4,z5])],[(0,[z561,z0,z149,z2,z4,z5]),(0,[z46,z1,z2,z311,z4,z5]),(0,[z0,z234,z1,z63,z5,z6]),(0,[z0,z1,z2,z4,z607,z18])],[(0,[z93,z0,z1,z4,z5,z169]),(0,[z821,z0,z1,z4,z5,z6])],[(0,[z93,z92,z1,z4,z5,z344]),(0,[z0,z1,z822,z4,z5,z6])],[(0,[z14,z0,z263,z4,z5,z200]),(0,[z8,z0,z1,z2,z4,z728]),(0,[z823,z1,z2,z4,z5,z6])],[(0,[z93,z0,z1,z4,z5,z241]),(0,[z14,z1,z311,z4,z5,z6]),(0,[z0,z1,z2,z710,z39,z6])],[(0,[z1,z2,z723,z4,z5,z6]),(0,[z0,z2,z824,z4,z5,z6])],[(0,[z1,z58,z152,z2,z4,z5]),(0,[z199,z0,z291,z2,z4,z6])],[(0,[z0,z1,z4,z5,z825,z6]),(0,[z93,z0,z634,z1,z4,z6]),(0,[z0,z826,z2,z4,z5,z6]),(0,[z0,z25,z234,z1,z2,z6])],[(0,[z0,z1,z2,z5,z827,z6]),(0,[z93,z287,z1,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z828])],[(0,[z93,z8,z38,z1,z4,z5]),(0,[z0,z284,z1,z4,z5,z6]),(0,[z0,z1,z2,z4,z829,z6]),(0,[z0,z1,z2,z440,z5,z308]),(0,[z0,z1,z2,z4,z164,z18]),(0,[z0,z25,z1,z407,z4,z6])]],
   [[(0,[z93,z8,z1,z4,z122,z5]),(0,[z0,z830,z1,z2,z4,z5])],[(0,[z0,z1,z2,z831,z4,z5]),(0,[z8,z0,z26,z1,z122,z5])],[(0,[z93,z8,z1,z147,z4,z5]),(0,[z0,z1,z2,z4,z5,z832]),(0,[z0,z9,z1,z162,z2,z6])],[],[(0,[z0,z1,z833,z4,z5,z6]),(0,[z8,z0,z1,z2,z4,z834])],[(0,[z0,z146,z360,z2,z5,z6]),(0,[z0,z1,z167,z214,z4,z5])],[(0,[z0,z835,z1,z2,z4,z5]),(0,[z0,z1,z4,z5,z836,z6]),(0,[z8,z1,z2,z4,z5,z87]),(0,[z21,z0,z333,z1,z2,z4])],[(0,[z0,z1,z2,z4,z837,z6]),(0,[z564,z8,z1,z2,z4,z5]),(0,[z21,z0,z70,z47,z4,z5])],[(0,[z0,z1,z838,z2,z5,z6]),(0,[z14,z381,z1,z4,z5,z6]),(0,[z0,z1,z2,z839,z5,z6]),(0,[z0,z25,z1,z488,z224,z6])],[(0,[z8,z0,z259,z1,z4,z5]),(0,[z127,z46,z1,z2,z4,z5]),(0,[z0,z367,z31,z4,z5,z6]),(0,[z0,z26,z1,z177,z5,z6])],[],[(0,[z0,z840,z1,z4,z5,z6])],[],[(0,[z0,z1,z4,z5,z841,z6]),(0,[z93,z0,z1,z4,z52,z18]),(0,[z1,z152,z723,z4,z5,z6]),(0,[z94,z0,z500,z2,z5,z6]),(0,[z94,z1,z76,z154,z5,z6]),(0,[z21,z0,z1,z123,z147,z5]),(0,[z0,z1,z4,z5,z842,z6])],[(0,[z0,z1,z2,z4,z5,z843])],[(0,[z0,z208,z1,z2,z4,z5]),(0,[z14,z0,z1,z4,z5,z141])]],
   [[(0,[z0,z1,z2,z4,z844,z6]),(0,[z8,z33,z92,z2,z4,z5]),(0,[z0,z301,z2,z4,z5,z250]),(0,[z0,z1,z2,z4,z5,z845]),(0,[z0,z1,z2,z4,z846,z6])],[(0,[z0,z1,z2,z4,z847,z5]),(0,[z14,z0,z1,z4,z5,z169])],[(0,[z93,z81,z1,z4,z5,z6]),(0,[z1,z2,z311,z4,z5,z848]),(0,[z1,z2,z167,z311,z4,z5])],[(0,[z14,z0,z1,z849,z5,z6]),(0,[z8,z0,z1,z4,z5,z424]),(0,[z8,z0,z634,z1,z2,z4])],[(0,[z0,z330,z187,z1,z2,z5]),(0,[z93,z357,z1,z4,z5,z6]),(0,[z14,z0,z1,z4,z5,z241]),(0,[z225,z89,z1,z2,z4,z5])],[(0,[z1,z2,z4,z5,z6,z850])],[(0,[z21,z93,z1,z59,z4,z5]),(0,[z93,z0,z1,z58,z4,z5])],[(0,[z93,z208,z1,z59,z4,z5]),(0,[z14,z0,z634,z1,z4,z6]),(0,[z0,z2,z4,z5,z851,z6]),(0,[z852,z0,z2,z4,z5,z6]),(0,[z0,z1,z2,z249,z5,z136])],[(0,[z0,z853,z1,z2,z4,z5])],[(0,[z93,z8,z8,z1,z4,z5]),(0,[z21,z614,z1,z2,z4,z5])],[(0,[z93,z1,z219,z4,z5,z6]),(1,[z0,z2,z4,z5,z854])],[],[(0,[z295,z0,z1,z4,z112,z6]),(0,[z8,z0,z65,z2,z4,z66]),(0,[z21,z0,z9,z1,z2,z39]),(0,[z0,z1,z2,z720,z5,z6]),(0,[z1,z2,z4,z5,z6,z855])],[(0,[z93,z8,z1,z85,z4,z5]),(0,[z0,z856,z2,z4,z5,z6])],[(1,[z717,z2,z4,z5,z6]),(0,[z0,z1,z857,z4,z5,z6]),(0,[z0,z858,z1,z2,z4,z5])],[(0,[z93,z348,z1,z4,z5,z6]),(0,[z304,z0,z1,z4,z538,z6]),(0,[z0,z1,z2,z859,z5,z6]),(0,[z198,z2,z161,z77,z5,z6]),(0,[z116,z0,z259,z1,z4,z5])]],
   [[(0,[z0,z1,z2,z860,z5,z6]),(0,[z8,z650,z1,z2,z4,z5])],[(0,[z0,z1,z2,z4,z861,z6]),(0,[z0,z1,z2,z862,z5,z6])],[(0,[z93,z0,z863,z1,z5,z6])],[],[(0,[z864,z0,z1,z2,z4,z5]),(0,[z0,z1,z2,z4,z865,z6]),(0,[z0,z1,z2,z4,z5,z866]),(0,[z0,z25,z1,z4,z846,z6])],[(0,[z93,z270,z8,z1,z4,z5]),(0,[z14,z0,z1,z4,z728,z6])],[(0,[z8,z0,z1,z867,z4,z5]),(0,[z0,z149,z2,z4,z5,z200]),(0,[z127,z1,z2,z167,z4,z5])],[(0,[z0,z1,z868,z4,z5,z6]),(0,[z0,z1,z2,z4,z869,z6]),(0,[z93,z8,z225,z1,z4,z5]),(0,[z36,z0,z1,z44,z5,z6]),(0,[z14,z0,z1,z4,z52,z18])],[(0,[z0,z1,z550,z4,z5,z344]),(0,[z93,z0,z4,z20,z5,z6]),(0,[z21,z664,z1,z2,z4,z5]),(0,[z1,z2,z4,z5,z6,z870]),(0,[z225,z0,z1,z90,z4,z5])],[(0,[z0,z186,z1,z2,z4,z6]),(0,[z116,z93,z0,z1,z4,z5]),(0,[z0,z768,z1,z2,z4,z5]),(0,[z198,z0,z534,z1,z2,z6]),(0,[z0,z70,z525,z47,z5,z6]),(0,[z0,z65,z2,z4,z722,z6])],[(0,[z33,z92,z2,z4,z5,z6])],[(0,[z57,z68,z2,z4,z5,z6]),(0,[z127,z89,z1,z4,z5,z6])],[(0,[z93,z0,z1,z4,z5,z78]),(0,[z0,z1,z4,z5,z871,z6]),(1,[z0,z1,z4,z5,z763])],[(0,[z0,z1,z4,z5,z872,z6])],[(0,[z93,z8,z102,z1,z4,z5]),(0,[z0,z873,z1,z2,z4,z5])],[(0,[z0,z1,z4,z874,z5,z6]),(0,[z0,z291,z4,z182,z5,z6])]],
   [[(0,[z12,z93,z1,z4,z5,z6]),(0,[z14,z0,z1,z58,z4,z5]),(0,[z198,z1,z2,z77,z5,z6]),(0,[z0,z9,z1,z2,z457,z6]),(0,[z37,z8,z1,z2,z4,z49]),(0,[z21,z0,z1,z4,z5,z255]),(0,[z0,z1,z2,z4,z421,z6])],[(0,[z8,z0,z1,z2,z373,z4])],[(0,[z1,z2,z805,z77,z5,z6]),(0,[z0,z1,z4,z63,z211,z6])],[(0,[z0,z1,z2,z5,z6,z875]),(0,[z0,z1,z4,z5,z846,z6])],[(0,[z0,z1,z876,z2,z4,z5]),(0,[z0,z877,z1,z2,z4,z6]),(0,[z0,z1,z878,z4,z5,z6])],[(0,[z1,z311,z550,z4,z5,z6]),(0,[z0,z265,z1,z539,z4,z5]),(0,[z0,z2,z4,z5,z879,z6]),(0,[z0,z70,z274,z47,z5,z6]),(0,[z880,z0,z1,z4,z5,z6]),(0,[z0,z1,z113,z4,z264,z6])],[(0,[z0,z2,z4,z722,z168,z6]),(0,[z0,z881,z2,z4,z5,z6]),(0,[z0,z1,z4,z882,z5,z6])],[(0,[z93,z0,z244,z1,z4,z6]),(0,[z0,z1,z58,z2,z4,z5]),(0,[z0,z89,z1,z167,z4,z5]),(0,[z0,z1,z2,z4,z883,z6]),(0,[z0,z1,z2,z4,z798,z18])],[(0,[z0,z1,z884,z2,z5,z6]),(0,[z93,z8,z1,z4,z5,z202]),(0,[z885,z0,z1,z4,z5,z6]),(0,[z21,z0,z25,z1,z4,z224]),(0,[z0,z886,z1,z4,z5,z6])],[(0,[z94,z589,z1,z2,z5,z6]),(1,[z887,z1,z4,z5,z6])],[(0,[z0,z238,z290,z1,z5,z6]),(0,[z0,z265,z1,z2,z4,z5]),(0,[z0,z1,z2,z888,z4,z5])],[(0,[z0,z1,z2,z889,z5,z6]),(0,[z0,z1,z890,z4,z5,z6]),(0,[z0,z891,z1,z2,z4,z5])],[(0,[z93,z92,z1,z4,z5,z193]),(0,[z14,z0,z1,z753,z5,z6])],[],[(0,[z93,z14,z1,z4,z5,z6]),(0,[z21,z0,z1,z2,z325,z115]),(0,[z0,z1,z195,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z892]),(0,[z0,z26,z1,z555,z5,z6])],[(0,[z14,z0,z1,z4,z5,z45]),(0,[z0,z2,z161,z111,z4,z5]),(0,[z893,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z325,z710,z6])]],
   [[(0,[z0,z1,z894,z4,z5,z6]),(0,[z0,z46,z1,z2,z233,z4])],[(0,[z0,z187,z186,z1,z2,z4]),(0,[z21,z357,z1,z2,z4,z5])],[(0,[z93,z8,z65,z1,z4,z5]),(0,[z0,z2,z4,z5,z895,z6]),(0,[z14,z0,z4,z20,z5,z6]),(0,[z0,z71,z31,z4,z5,z6]),(0,[z0,z1,z4,z5,z896,z6]),(0,[z887,z1,z214,z4,z5,z6])],[],[(0,[z93,z8,z1,z4,z5,z53]),(0,[z8,z0,z2,z4,z20,z5]),(0,[z0,z897,z1,z4,z5,z6]),(0,[z0,z1,z90,z214,z4,z5]),(0,[z0,z1,z4,z5,z898,z6])],[(0,[z0,z1,z899,z4,z5,z6]),(0,[z21,z0,z212,z1,z4,z5]),(0,[z21,z0,z173,z1,z4,z5])],[(0,[z14,z0,z1,z4,z5,z6]),(0,[z0,z82,z187,z1,z4,z5]),(0,[z93,z8,z1,z4,z5,z250]),(0,[z0,z1,z90,z4,z5,z54]),(0,[z93,z1,z64,z4,z5,z6]),(0,[z14,z0,z1,z4,z5,z78]),(0,[z14,z1,z4,z5,z72,z6]),(0,[z0,z2,z900,z4,z5,z6])],[(0,[z93,z0,z161,z4,z5,z6]),(0,[z93,z416,z1,z4,z5,z6]),(0,[z0,z2,z4,z5,z901,z6]),(0,[z0,z1,z2,z4,z902,z6]),(0,[z0,z1,z903,z4,z5,z6])],[(0,[z0,z1,z113,z4,z189,z6]),(0,[z0,z1,z2,z805,z5,z6]),(0,[z0,z1,z103,z4,z5,z45]),(0,[z21,z0,z1,z214,z4,z5]),(0,[z0,z1,z2,z4,z904,z5])],[(0,[z0,z1,z2,z4,z743,z6]),(0,[z0,z1,z905,z4,z5,z6])],[(0,[z0,z906,z1,z4,z5,z6]),(0,[z93,z0,z907,z1,z4,z6]),(0,[z198,z1,z2,z373,z77,z6]),(0,[z8,z1,z339,z4,z5,z104]),(0,[z908,z0,z1,z2,z4,z6])],[(0,[z57,z93,z4,z66,z5,z6]),(0,[z93,z178,z1,z4,z5,z6]),(0,[z21,z0,z247,z1,z2,z5]),(1,[z0,z1,z4,z846,z6])],[(0,[z14,z0,z234,z1,z5,z6]),(0,[z116,z0,z291,z2,z4,z5]),(0,[z21,z0,z1,z274,z2,z5])],[(0,[z8,z0,z244,z1,z2,z4]),(0,[z37,z1,z2,z4,z781,z6]),(0,[z225,z1,z31,z4,z5,z6]),(0,[z909,z0,z1,z4,z5,z6])],[(0,[z283,z93,z8,z1,z4,z5]),(0,[z171,z0,z1,z395,z5,z6]),(0,[z8,z1,z236,z2,z4,z5]),(0,[z0,z23,z2,z24,z5,z6]),(0,[z0,z1,z2,z4,z910,z6])],[(0,[z0,z1,z2,z4,z5,z911]),(0,[z0,z1,z2,z4,z5,z912]),(0,[z0,z1,z103,z4,z5,z6]),(0,[z0,z2,z4,z5,z913,z6]),(0,[z914,z1,z2,z4,z5,z6])]],
   [[(0,[z21,z93,z92,z1,z4,z5]),(0,[z151,z0,z1,z4,z189,z6]),(0,[z0,z1,z4,z154,z5,z6]),(0,[z0,z1,z4,z154,z5,z78]),(0,[z0,z1,z139,z4,z5,z297]),(0,[z37,z342,z1,z2,z4,z6]),(0,[z0,z915,z1,z4,z5,z6])],[(0,[z14,z0,z244,z1,z4,z6]),(0,[z0,z1,z4,z5,z916,z6]),(0,[z93,z8,z480,z1,z4,z5]),(0,[z0,z1,z2,z4,z5,z917]),(0,[z0,z1,z2,z325,z483,z6])],[(0,[z0,z500,z2,z4,z5,z6]),(0,[z93,z8,z1,z325,z4,z5])],[(0,[z93,z0,z1,z233,z4,z6])],[(0,[z14,z1,z152,z4,z5,z241]),(0,[z21,z0,z1,z539,z4,z5]),(0,[z0,z1,z918,z4,z5,z6])],[(0,[z0,z1,z919,z4,z5,z6]),(0,[z0,z1,z4,z920,z5,z6]),(0,[z8,z0,z1,z2,z921,z5])],[(0,[z1,z2,z311,z4,z5,z6]),(0,[z93,z37,z8,z1,z4,z5]),(0,[z14,z0,z1,z4,z780,z6])],[(0,[z57,z93,z23,z4,z5,z6]),(0,[z116,z37,z1,z2,z4,z49]),(0,[z922,z1,z2,z4,z5,z6]),(0,[z0,z1,z90,z4,z5,z99])],[(0,[z0,z1,z923,z2,z4,z5]),(0,[z0,z1,z2,z924,z5,z6]),(0,[z0,z1,z925,z4,z5,z6]),(0,[z926,z1,z2,z4,z5,z6])],[(0,[z21,z0,z1,z2,z4,z5]),(0,[z93,z198,z1,z77,z5,z6])],[(0,[z93,z0,z23,z24,z5,z6]),(0,[z116,z14,z0,z1,z4,z5]),(0,[z0,z1,z2,z4,z5,z927]),(0,[z116,z0,z2,z4,z20,z5]),(0,[z0,z1,z2,z4,z5,z928])],[(0,[z0,z1,z2,z4,z834,z6])],[(0,[z93,z343,z1,z4,z5,z6]),(0,[z21,z0,z1,z4,z5,z117])],[(0,[z0,z259,z1,z4,z5,z6]),(0,[z0,z284,z161,z4,z5,z6]),(0,[z0,z1,z2,z167,z233,z4]),(0,[z0,z1,z4,z5,z763,z6])],[(0,[z21,z0,z1,z113,z4,z63]),(0,[z0,z22,z2,z4,z5,z854])],[(0,[z0,z23,z419,z2,z5,z6]),(0,[z21,z94,z1,z2,z76,z5])]],
   [[(0,[z0,z2,z4,z66,z722,z6]),(0,[z0,z212,z1,z4,z5,z6]),(0,[z0,z1,z2,z615,z5,z136])],[(0,[z92,z2,z286,z4,z5,z6]),(0,[z0,z1,z929,z4,z5,z6]),(0,[z0,z1,z539,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z930]),(0,[z0,z1,z2,z4,z5,z931]),(0,[z0,z932,z1,z4,z5,z6]),(1,[z0,z782,z4,z5,z6]),(0,[z0,z591,z47,z4,z5,z6])],[(0,[z93,z8,z1,z4,z275,z5]),(0,[z0,z933,z1,z2,z5,z6]),(0,[z143,z8,z1,z2,z4,z5])],[(0,[z0,z1,z934,z2,z4,z5]),(0,[z0,z863,z1,z2,z5,z6])],[(0,[z0,z1,z2,z4,z935,z6]),(0,[z93,z251,z1,z4,z5,z6]),(0,[z0,z1,z936,z4,z5,z6]),(0,[z0,z937,z1,z4,z5,z6]),(0,[z21,z0,z1,z525,z2,z5]),(0,[z21,z0,z1,z195,z4,z5]),(0,[z1,z274,z2,z311,z5,z6]),(0,[z0,z1,z2,z938,z5,z6]),(0,[z0,z9,z212,z1,z5,z6])],[(0,[z57,z21,z68,z2,z4,z5]),(0,[z0,z1,z939,z4,z5,z6])],[(0,[z0,z940,z1,z4,z5,z6])],[(0,[z21,z0,z290,z1,z2,z5]),(0,[z0,z1,z2,z4,z5,z308]),(0,[z8,z0,z1,z2,z5,z488]),(1,[z0,z2,z4,z722,z6])],[],[(0,[z0,z1,z941,z4,z5,z6]),(0,[z93,z0,z291,z4,z5,z6]),(0,[z0,z942,z1,z4,z5,z6]),(0,[z0,z1,z943,z4,z5,z6])],[],[(0,[z0,z1,z2,z4,z5,z944]),(0,[z8,z0,z23,z2,z24,z5]),(0,[z0,z1,z2,z4,z945,z6]),(0,[z0,z31,z782,z4,z5,z6])],[(0,[z0,z1,z550,z4,z5,z193]),(0,[z317,z127,z1,z4,z5,z6]),(0,[z0,z1,z2,z5,z946,z6]),(1,[z225,z1,z90,z4,z5])],[(0,[z14,z0,z1,z233,z4,z6])],[(0,[z0,z71,z276,z4,z5,z6]),(0,[z21,z0,z1,z4,z154,z5]),(0,[z21,z287,z1,z2,z4,z5]),(0,[z947,z1,z2,z4,z5,z6])],[(0,[z0,z634,z1,z2,z4,z6]),(0,[z0,z1,z2,z5,z130,z761])]],
   [[(0,[z8,z1,z2,z502,z4,z5]),(0,[z0,z1,z525,z2,z167,z5]),(0,[z0,z1,z2,z5,z488,z6])],[(0,[z0,z1,z2,z4,z5,z344]),(0,[z93,z155,z8,z1,z4,z5]),(0,[z567,z93,z1,z4,z5,z6]),(0,[z93,z191,z1,z4,z5,z6]),(0,[z1,z152,z2,z948,z4,z5]),(0,[z21,z0,z1,z139,z4,z5]),(1,[z0,z25,z234,z1,z6])],[(0,[z0,z1,z949,z4,z5,z6]),(0,[z0,z1,z2,z4,z52,z798])],[(0,[z1,z152,z550,z4,z5,z6]),(0,[z318,z93,z8,z1,z4,z5]),(0,[z93,z8,z1,z4,z5,z200]),(0,[z14,z198,z1,z77,z5,z6]),(0,[z1,z2,z4,z5,z950,z104]),(0,[z0,z1,z951,z4,z5,z6])],[(0,[z93,z0,z952,z1,z4,z5]),(0,[z14,z0,z23,z24,z5,z6]),(0,[z0,z1,z4,z5,z953,z6]),(0,[z0,z1,z2,z954,z4,z5]),(0,[z0,z263,z524,z2,z4,z5])],[(0,[z93,z414,z1,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z955]),(0,[z8,z225,z1,z2,z4,z5]),(0,[z93,z8,z1,z123,z4,z5]),(0,[z70,z311,z47,z4,z5,z6]),(0,[z0,z956,z1,z4,z5,z6])],[(0,[z93,z0,z330,z1,z5,z6]),(0,[z21,z14,z1,z152,z4,z5]),(0,[z0,z2,z440,z20,z5,z6]),(0,[z0,z1,z4,z957,z5,z6]),(0,[z0,z1,z4,z5,z6,z958]),(0,[z0,z1,z2,z5,z959,z6])],[(0,[z0,z9,z1,z2,z242,z6])],[(0,[z0,z102,z1,z2,z451,z5]),(0,[z887,z0,z1,z4,z5,z6])],[(0,[z8,z609,z1,z2,z4,z5]),(0,[z960,z0,z1,z2,z4,z5])],[(0,[z0,z1,z42,z4,z5,z6]),(0,[z62,z8,z1,z2,z4,z5]),(0,[z961,z0,z1,z4,z5,z6]),(0,[z0,z962,z2,z4,z5,z6])],[(0,[z93,z1,z4,z352,z5,z6]),(0,[z0,z534,z2,z161,z4,z6]),(0,[z0,z1,z2,z4,z5,z963]),(0,[z21,z0,z1,z925,z4,z5]),(0,[z0,z1,z274,z2,z167,z5])],[(0,[z57,z186,z68,z2,z4,z6]),(0,[z93,z8,z1,z4,z5,z104])],[(0,[z0,z1,z2,z4,z964,z6]),(0,[z8,z0,z1,z550,z4,z5]),(0,[z93,z0,z1,z249,z5,z136]),(0,[z8,z0,z1,z2,z965,z5]),(0,[z0,z1,z2,z4,z5,z966])],[(0,[z57,z82,z1,z4,z5,z6]),(0,[z93,z8,z1,z4,z351,z5]),(0,[z93,z1,z4,z5,z6,z355]),(0,[z0,z2,z4,z5,z967,z6])]],
   [[(0,[z0,z1,z2,z968,z4,z6]),(0,[z0,z1,z2,z5,z969,z6]),(0,[z0,z970,z1,z4,z5,z6])],[(0,[z21,z0,z238,z1,z4,z5]),(0,[z93,z7,z8,z1,z4,z5]),(0,[z0,z1,z2,z4,z5,z55]),(0,[z8,z1,z2,z4,z5,z72])],[(1,[z93,z8,z1,z4,z5]),(0,[z93,z1,z58,z59,z4,z5]),(0,[z21,z81,z1,z2,z4,z5]),(0,[z0,z1,z525,z2,z233,z6])],[(0,[z0,z82,z1,z4,z5,z6])],[],[(0,[z21,z0,z1,z42,z4,z5])],[(0,[z93,z33,z92,z4,z5,z6]),(0,[z14,z1,z152,z4,z5,z6]),(0,[z0,z971,z1,z2,z4,z6]),(0,[z0,z1,z2,z4,z972,z6])],[(0,[z0,z1,z2,z4,z5,z297]),(0,[z0,z973,z2,z4,z5,z6]),(0,[z21,z1,z2,z4,z5,z261]),(0,[z0,z974,z1,z2,z4,z5]),(0,[z0,z975,z1,z2,z5,z6])],[(0,[z93,z8,z1,z126,z4,z5]),(0,[z564,z0,z38,z2,z4,z6])],[(0,[z0,z1,z2,z4,z5,z976]),(0,[z0,z977,z2,z4,z5,z6]),(0,[z0,z1,z978,z4,z5,z6])],[],[(0,[z0,z1,z2,z4,z52,z73]),(0,[z979,z1,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z950]),(0,[z980,z0,z1,z2,z4,z5]),(0,[z0,z981,z1,z4,z5,z6])],[(0,[z93,z324,z1,z4,z5,z6]),(0,[z982,z127,z1,z2,z4,z5])],[(0,[z50,z0,z1,z4,z5,z54]),(0,[z198,z534,z1,z2,z77,z6]),(0,[z21,z0,z1,z339,z4,z5]),(0,[z0,z1,z274,z2,z233,z6]),(0,[z0,z1,z2,z4,z983,z6]),(0,[z209,z225,z1,z4,z5,z6])],[(0,[z0,z984,z1,z4,z5,z6])]],
   [[],[(0,[z14,z0,z330,z1,z5,z6]),(0,[z0,z1,z123,z395,z5,z6]),(0,[z0,z1,z2,z4,z5,z985]),(0,[z8,z0,z1,z103,z4,z5])],[(0,[z0,z1,z2,z986,z4,z6]),(0,[z0,z245,z186,z1,z2,z4]),(0,[z21,z93,z1,z4,z5,z142]),(0,[z8,z1,z2,z311,z4,z5]),(0,[z21,z0,z38,z2,z4,z168])],[(0,[z0,z1,z2,z111,z4,z5]),(0,[z0,z38,z437,z2,z4,z6]),(0,[z333,z1,z2,z311,z4,z6])],[(0,[z1,z2,z4,z781,z49,z6])],[(0,[z93,z8,z1,z4,z66,z5]),(0,[z1,z525,z2,z311,z5,z6]),(0,[z0,z1,z2,z4,z987,z6])],[(0,[z0,z238,z186,z1,z4,z6]),(0,[z217,z0,z43,z4,z5,z6]),(0,[z14,z384,z1,z4,z5,z6])],[(0,[z93,z0,z1,z4,z421,z6]),(0,[z14,z8,z1,z4,z5,z104])],[(0,[z93,z0,z245,z1,z4,z5]),(0,[z14,z0,z1,z249,z5,z136]),(0,[z21,z0,z71,z31,z4,z5]),(0,[z0,z1,z2,z4,z988,z6]),(0,[z0,z1,z2,z4,z5,z761])],[(0,[z0,z1,z4,z5,z774,z6])],[(0,[z0,z291,z2,z440,z5,z6]),(0,[z0,z9,z25,z26,z1,z6])],[(0,[z8,z0,z234,z1,z2,z5])],[(0,[z0,z989,z1,z2,z4,z5]),(0,[z0,z1,z2,z4,z5,z990]),(0,[z0,z259,z4,z20,z5,z6])],[(0,[z0,z1,z2,z4,z5,z991]),(0,[z0,z992,z2,z4,z5,z6]),(0,[z127,z70,z47,z4,z5,z6])],[(0,[z82,z92,z1,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z993]),(0,[z0,z1,z994,z4,z5,z6]),(0,[z0,z907,z1,z2,z4,z6]),(0,[z0,z1,z2,z4,z5,z995]),(0,[z94,z0,z534,z1,z2,z6]),(0,[z0,z1,z2,z4,z710,z6])],[(0,[z0,z330,z244,z1,z2,z6]),(0,[z50,z0,z1,z4,z5,z99]),(0,[z996,z0,z1,z2,z4,z5])]],
   [[(0,[z14,z0,z1,z859,z5,z6]),(0,[z1,z2,z997,z4,z5,z6])],[(0,[z14,z0,z1,z860,z5,z6]),(0,[z0,z1,z2,z806,z5,z6]),(0,[z318,z225,z1,z2,z4,z5])],[(0,[z14,z0,z1,z4,z861,z6]),(0,[z393,z8,z1,z2,z4,z5])],[(0,[z0,z1,z2,z4,z5,z998]),(0,[z92,z717,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z999]),(0,[z0,z26,z1,z471,z5,z6]),(0,[z14,z0,z161,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z1000]),(0,[z347,z0,z1,z222,z4,z5])],[(0,[z93,z8,z1,z4,z5,z49]),(0,[z0,z952,z1,z2,z4,z5]),(0,[z0,z1,z2,z4,z1001,z6]),(0,[z0,z1,z2,z4,z5,z1002])],[(0,[z0,z1,z2,z4,z5,z1003]),(1,[z0,z634,z26,z1,z6]),(0,[z0,z1004,z1,z4,z5,z6])],[(0,[z93,z8,z26,z1,z4,z5]),(0,[z14,z1,z4,z5,z197,z6]),(0,[z1005,z0,z1,z2,z4,z5]),(1,[z0,z9,z212,z1,z6])],[(0,[z0,z534,z500,z2,z4,z6]),(0,[z0,z1,z2,z4,z1006,z6]),(0,[z0,z291,z259,z4,z5,z6])],[(0,[z93,z8,z1,z4,z24,z5]),(0,[z0,z1,z123,z147,z5,z6])],[(0,[z0,z1007,z2,z4,z5,z6]),(0,[z8,z0,z1,z2,z4,z1008]),(0,[z0,z25,z234,z1,z4,z6])],[(0,[z33,z0,z244,z2,z4,z6]),(0,[z198,z1,z2,z805,z5,z6]),(0,[z8,z0,z1,z2,z440,z5]),(0,[z62,z0,z1,z4,z5,z99])],[(0,[z0,z244,z1,z2,z4,z6]),(0,[z0,z1,z2,z1009,z5,z6]),(0,[z0,z247,z1,z2,z5,z6]),(0,[z37,z259,z1,z4,z49,z6]),(0,[z0,z1,z525,z2,z5,z6])],[(0,[z0,z1,z2,z4,z1010,z6]),(0,[z198,z284,z1,z77,z5,z6]),(0,[z0,z1,z2,z4,z5,z1011]),(0,[z225,z1,z4,z5,z202,z6])],[(0,[z93,z93,z8,z1,z4,z5]),(0,[z0,z46,z70,z47,z4,z5])],[(0,[z93,z198,z8,z1,z4,z5]),(0,[z0,z1,z4,z182,z5,z6]),(0,[z0,z1,z4,z63,z538,z6]),(0,[z0,z2,z720,z4,z5,z6])]],
   [[(0,[z0,z187,z1,z2,z4,z5]),(0,[z14,z650,z1,z4,z5,z6]),(0,[z0,z2,z4,z5,z854,z6])],[(0,[z93,z8,z1,z68,z4,z5]),(0,[z318,z0,z1,z4,z5,z202]),(0,[z14,z0,z1,z4,z421,z6])],[(0,[z14,z0,z245,z1,z4,z5]),(0,[z0,z1,z2,z4,z5,z1012])],[(0,[z0,z1,z2,z4,z5,z1013]),(0,[z1014,z1,z2,z4,z5,z6])],[(0,[z0,z1015,z1,z2,z4,z5]),(0,[z0,z1,z2,z4,z1016,z6]),(0,[z93,z8,z1,z4,z5,z73])],[(0,[z0,z1,z2,z4,z5,z193]),(0,[z0,z265,z1,z2,z373,z4])],[(0,[z21,z93,z0,z1,z4,z5]),(0,[z283,z0,z1,z471,z5,z6]),(0,[z93,z8,z1,z4,z84,z5]),(0,[z318,z0,z1,z336,z4,z5])],[(0,[z93,z8,z1,z4,z63,z5]),(0,[z0,z161,z539,z4,z5,z6]),(0,[z21,z416,z1,z2,z4,z5]),(0,[z0,z1,z4,z5,z1017,z6])],[(0,[z93,z0,z22,z4,z5,z250]),(0,[z0,z534,z284,z1,z4,z6]),(0,[z8,z1,z4,z5,z260,z104]),(0,[z0,z1,z274,z2,z5,z6])],[(0,[z93,z0,z247,z1,z5,z6]),(0,[z0,z1,z2,z4,z5,z1018]),(0,[z0,z1019,z1,z2,z5,z6])],[(0,[z0,z244,z290,z1,z2,z6]),(0,[z8,z0,z500,z2,z4,z5]),(0,[z1020,z1,z2,z4,z5,z6])],[(0,[z8,z0,z1,z4,z182,z5]),(0,[z0,z1,z4,z5,z1021,z6])],[(0,[z93,z8,z1,z113,z4,z5])],[(0,[z93,z8,z1,z4,z5,z112])],[(0,[z0,z187,z290,z1,z2,z5]),(0,[z0,z89,z1,z214,z4,z5])],[(0,[z93,z8,z263,z1,z4,z5]),(0,[z316,z8,z1,z2,z4,z5]),(0,[z0,z1,z1022,z2,z5,z6]),(0,[z1,z2,z4,z5,z6,z1023])]],
   [[(0,[z295,z93,z8,z1,z4,z5]),(0,[z0,z1,z2,z1024,z5,z6]),(0,[z0,z1,z2,z5,z1025,z6]),(0,[z1026,z0,z1,z4,z5,z6])],[(0,[z116,z0,z1,z2,z440,z5])],[(0,[z0,z65,z2,z4,z66,z6])],[(0,[z21,z0,z82,z1,z4,z5]),(0,[z14,z0,z1,z4,z829,z6]),(0,[z155,z0,z1,z2,z4,z73]),(0,[z1027,z0,z1,z2,z4,z5])],[(0,[z93,z8,z23,z1,z4,z5]),(0,[z93,z1,z236,z4,z5,z6]),(0,[z1028,z0,z1,z2,z4,z5]),(0,[z887,z1,z2,z4,z5,z6])],[(0,[z0,z1,z4,z5,z1029,z6]),(0,[z21,z199,z1,z2,z4,z275]),(0,[z733,z127,z1,z2,z4,z5]),(0,[z0,z9,z212,z1,z2,z6])],[(0,[z0,z1,z2,z4,z1030,z6]),(0,[z0,z1,z2,z4,z5,z1031]),(0,[z0,z1,z2,z4,z5,z1032]),(0,[z93,z448,z1,z4,z5,z6]),(0,[z14,z0,z291,z4,z5,z6]),(0,[z0,z1033,z1,z2,z4,z5]),(0,[z0,z1,z2,z4,z5,z1034]),(0,[z410,z0,z89,z1,z4,z5]),(0,[z0,z1035,z2,z4,z5,z6])],[(0,[z225,z1,z2,z4,z5,z6]),(0,[z37,z1,z2,z4,z308,z49])],[(0,[z93,z1,z4,z5,z662,z6])],[(0,[z0,z1,z4,z5,z1036,z6]),(0,[z0,z2,z161,z373,z4,z6]),(0,[z1037,z0,z1,z2,z4,z5])],[(0,[z207,z93,z8,z1,z4,z5]),(0,[z93,z1,z540,z4,z5,z6]),(0,[z14,z0,z1,z4,z743,z6]),(0,[z8,z0,z284,z1,z4,z5])],[(0,[z93,z1,z4,z5,z193,z6]),(0,[z0,z1,z596,z4,z5,z202]),(0,[z0,z1,z2,z1038,z5,z6])],[(0,[z0,z245,z290,z1,z2,z5]),(0,[z0,z1,z4,z5,z6,z117]),(0,[z8,z1,z2,z4,z5,z370]),(0,[z0,z1,z2,z1039,z5,z6])],[(0,[z0,z284,z1,z111,z4,z5])],[(0,[z57,z93,z92,z4,z5,z6]),(0,[z127,z1,z2,z4,z5,z6]),(0,[z93,z0,z1,z4,z5,z308]),(0,[z93,z0,z102,z1,z5,z130]),(1,[z1,z2,z805,z5,z6])],[(0,[z0,z1,z4,z5,z202,z83]),(0,[z69,z0,z301,z2,z4,z5])]],
   [[(0,[z0,z1,z4,z5,z1040,z6]),(0,[z0,z1,z2,z4,z1041,z5]),(0,[z1042,z0,z1,z4,z5,z6])],[(0,[z12,z93,z8,z1,z4,z5]),(0,[z8,z0,z2,z161,z4,z5]),(0,[z0,z534,z265,z1,z2,z4]),(0,[z116,z0,z1,z4,z182,z5]),(0,[z0,z1,z4,z5,z6,z1043])],[(0,[z0,z1,z2,z1044,z5,z6]),(0,[z0,z1045,z1,z2,z5,z6]),(0,[z1046,z0,z1,z4,z5,z6])],[(0,[z0,z1,z2,z4,z1047,z6]),(0,[z0,z1,z723,z4,z5,z6]),(0,[z0,z247,z1,z182,z5,z6]),(0,[z8,z1,z2,z4,z5,z104]),(0,[z21,z0,z1,z4,z5,z260]),(0,[z21,z0,z1,z2,z4,z421])],[(0,[z0,z244,z238,z1,z4,z6]),(0,[z0,z1,z2,z115,z331,z6]),(0,[z0,z26,z1,z680,z5,z6]),(0,[z0,z1,z1048,z4,z5,z6])],[(0,[z93,z0,z290,z1,z5,z6]),(0,[z207,z0,z480,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z1049]),(0,[z8,z0,z1,z2,z712,z5])],[(0,[z436,z0,z9,z1,z2,z6])],[(0,[z57,z82,z68,z4,z5,z6]),(0,[z93,z1,z4,z5,z142,z6]),(0,[z93,z0,z1,z5,z488,z6]),(0,[z0,z38,z2,z4,z168,z6])],[(0,[z93,z0,z1,z4,z5,z344]),(0,[z127,z14,z1,z4,z5,z6]),(0,[z8,z1,z2,z4,z5,z950])],[(0,[z93,z86,z1,z4,z5,z6]),(0,[z0,z1050,z1,z2,z4,z6]),(0,[z21,z0,z291,z2,z4,z5])],[(0,[z17,z93,z8,z1,z4,z5]),(0,[z0,z1,z2,z373,z4,z6]),(0,[z0,z1,z2,z167,z4,z5])],[(0,[z0,z1,z2,z921,z5,z6])],[],[(0,[z0,z1,z4,z5,z6,z1051])],[(0,[z0,z1052,z1,z4,z5,z6]),(0,[z554,z0,z38,z2,z4,z6])],[(0,[z0,z1,z1053,z4,z5,z6]),(0,[z93,z14,z8,z1,z4,z5])]],
   [[(0,[z8,z0,z330,z1,z2,z5]),(0,[z0,z1,z2,z1054,z5,z6]),(0,[z0,z1,z1055,z4,z5,z6]),(0,[z93,z8,z1,z4,z5,z130]),(0,[z0,z1,z222,z4,z5,z99])],[(0,[z93,z8,z1,z90,z4,z5]),(0,[z94,z1,z139,z76,z5,z6]),(0,[z0,z22,z214,z4,z5,z250])],[(0,[z57,z0,z244,z2,z4,z6]),(0,[z93,z0,z534,z1,z4,z6]),(0,[z0,z291,z247,z2,z5,z6]),(0,[z0,z1,z2,z1056,z4,z5])],[(0,[z14,z33,z92,z4,z5,z6]),(0,[z93,z8,z1,z4,z5,z136]),(0,[z0,z89,z1,z4,z5,z132]),(0,[z0,z1,z2,z965,z5,z6]),(0,[z0,z634,z26,z1,z5,z6])],[(0,[z93,z8,z1,z4,z5,z99]),(0,[z21,z37,z1,z2,z4,z49])],[(0,[z14,z1,z4,z545,z5,z6]),(0,[z21,z414,z1,z2,z4,z5])],[(0,[z0,z245,z238,z1,z4,z5]),(0,[z93,z1,z4,z5,z28,z6])],[(0,[z21,z14,z0,z1,z4,z5]),(0,[z93,z0,z1,z968,z4,z6]),(0,[z1,z2,z76,z805,z5,z6]),(0,[z21,z0,z2,z4,z20,z5]),(0,[z21,z0,z26,z1,z122,z5]),(0,[z1,z2,z4,z1057,z5,z6]),(0,[z0,z19,z1,z2,z5,z130])],[(0,[z93,z0,z1,z4,z5,z55]),(0,[z14,z0,z102,z1,z5,z130]),(0,[z0,z1,z2,z5,z1058,z6]),(0,[z0,z1,z2,z4,z5,z798])],[(0,[z93,z1,z58,z2,z4,z5])],[(0,[z93,z43,z1,z4,z5,z6]),(0,[z318,z8,z1,z2,z4,z5])],[(0,[z0,z1,z2,z1059,z4,z5]),(0,[z93,z465,z1,z4,z5,z6]),(0,[z1060,z0,z1,z2,z4,z5])],[(0,[z93,z225,z1,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z1061]),(0,[z0,z1,z1062,z2,z5,z6])],[(0,[z93,z1,z4,z5,z611,z6]),(0,[z0,z1,z2,z5,z1063,z6]),(0,[z0,z1064,z1,z4,z5,z6]),(0,[z0,z1065,z1,z2,z4,z5])],[(0,[z21,z93,z14,z1,z4,z5]),(0,[z93,z0,z1,z4,z5,z297]),(0,[z0,z500,z539,z4,z5,z6]),(0,[z0,z1,z2,z1066,z5,z6])],[(0,[z21,z0,z259,z1,z4,z5]),(0,[z1067,z0,z1,z4,z5,z6])]],
   [[(0,[z21,z0,z244,z1,z2,z4]),(0,[z1,z2,z4,z5,z1068,z6])],[(0,[z94,z93,z1,z76,z5,z6]),(0,[z14,z0,z1,z5,z488,z6]),(0,[z184,z0,z332,z2,z4,z5])],[(0,[z14,z0,z1,z4,z5,z344]),(0,[z209,z0,z1,z4,z5,z83]),(0,[z0,z1069,z2,z4,z5,z6]),(0,[z8,z1,z339,z2,z4,z5]),(0,[z1,z997,z214,z4,z5,z6])],[(0,[z0,z1,z1070,z4,z5,z6]),(0,[z0,z46,z1,z274,z2,z5]),(0,[z0,z25,z1,z177,z4,z6])],[],[(0,[z0,z1,z4,z5,z1071,z6]),(0,[z14,z1,z578,z4,z5,z6]),(0,[z613,z8,z1,z2,z4,z5]),(0,[z127,z1,z2,z233,z4,z6]),(0,[z0,z1,z1072,z4,z5,z6])],[(0,[z0,z1,z756,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z1073]),(0,[z21,z33,z92,z2,z4,z5]),(0,[z8,z0,z1,z2,z233,z4])],[(0,[z93,z8,z70,z1,z4,z5]),(0,[z0,z1,z2,z4,z5,z1074]),(0,[z0,z1075,z1,z4,z5,z6])],[(0,[z0,z1,z2,z4,z5,z1076]),(0,[z8,z0,z534,z1,z2,z4])],[(0,[z0,z1,z339,z4,z5,z6]),(0,[z93,z1,z58,z4,z5,z6]),(0,[z410,z14,z1,z4,z5,z6]),(0,[z0,z1,z4,z98,z224,z6]),(0,[z0,z1,z2,z4,z5,z1077]),(0,[z21,z0,z1,z4,z5,z424]),(0,[z21,z0,z634,z1,z2,z4]),(0,[z0,z1,z776,z4,z5,z6]),(0,[z0,z1,z2,z294,z5,z136]),(0,[z0,z333,z1,z2,z167,z4]),(0,[z0,z1,z2,z5,z1078,z6]),(0,[z0,z26,z1,z737,z5,z6])],[(0,[z93,z0,z1,z111,z4,z5]),(0,[z0,z263,z2,z4,z5,z854])],[(0,[z57,z194,z2,z4,z5,z6]),(0,[z0,z244,z187,z1,z2,z4]),(0,[z0,z1,z2,z4,z5,z1079]),(0,[z0,z1,z4,z5,z1080,z6]),(0,[z0,z1,z2,z4,z1081,z6]),(0,[z37,z247,z1,z2,z49,z6])],[(0,[z14,z0,z534,z1,z4,z6]),(0,[z356,z8,z1,z2,z4,z5])],[(0,[z93,z492,z1,z4,z5,z6]),(0,[z93,z0,z1,z274,z5,z6]),(0,[z0,z634,z26,z1,z122,z6])],[(0,[z37,z1,z4,z182,z49,z6]),(0,[z0,z1082,z1,z4,z5,z6]),(0,[z0,z1,z1083,z2,z4,z5])],[(0,[z1084,z0,z1,z2,z4,z5])]],
   [[(0,[z57,z244,z68,z2,z4,z6]),(0,[z0,z330,z245,z1,z2,z5]),(0,[z198,z500,z2,z77,z5,z6]),(0,[z1,z2,z4,z781,z5,z6]),(0,[z0,z46,z1,z2,z4,z5])],[(0,[z0,z245,z1,z2,z4,z5]),(0,[z93,z8,z1,z59,z4,z5]),(0,[z0,z2,z4,z5,z200,z854])],[(0,[z0,z291,z2,z4,z5,z6]),(0,[z8,z1,z2,z4,z352,z5]),(0,[z21,z0,z65,z2,z4,z66]),(0,[z1085,z0,z1,z2,z4,z5]),(0,[z0,z1,z2,z4,z5,z1086])],[],[(0,[z57,z187,z68,z2,z4,z5]),(0,[z0,z1,z1087,z4,z5,z6])],[(0,[z93,z128,z1,z4,z5,z6]),(0,[z93,z1,z4,z652,z5,z6])],[],[(0,[z0,z70,z233,z47,z4,z6]),(0,[z1,z2,z4,z5,z6,z1088])],[(0,[z93,z1,z4,z5,z774,z6]),(0,[z93,z342,z1,z4,z5,z6]),(0,[z14,z0,z1,z4,z5,z297]),(0,[z0,z1,z1089,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z487]),(0,[z0,z1,z2,z4,z1090,z5])],[(0,[z93,z92,z1,z4,z5,z6])],[(0,[z57,z8,z68,z2,z4,z5]),(0,[z93,z0,z333,z1,z4,z6]),(0,[z14,z609,z1,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z1091]),(0,[z0,z1,z2,z1092,z4,z6])],[(0,[z0,z46,z1,z525,z2,z5]),(0,[z0,z102,z1,z2,z5,z761])],[(0,[z1093,z0,z1,z4,z5,z6])],[(0,[z1094,z0,z1,z4,z5,z6])],[(0,[z0,z70,z126,z4,z5,z6]),(0,[z0,z1,z1095,z4,z5,z6]),(0,[z37,z291,z2,z4,z49,z6]),(0,[z8,z0,z1,z2,z4,z844]),(0,[z21,z0,z23,z2,z24,z5])],[(0,[z0,z2,z4,z20,z5,z6]),(0,[z198,z1,z539,z77,z5,z6]),(0,[z0,z71,z782,z4,z5,z6]),(0,[z0,z212,z1,z325,z4,z6])]],
   [[(0,[z0,z1,z2,z1096,z5,z6]),(0,[z93,z0,z265,z1,z4,z5]),(0,[z0,z25,z1,z4,z224,z6])],[(0,[z0,z238,z187,z1,z4,z5]),(0,[z93,z442,z1,z4,z5,z6]),(0,[z0,z1097,z1,z4,z5,z6])],[(0,[z57,z245,z68,z2,z4,z5]),(0,[z93,z199,z1,z4,z275,z6]),(0,[z0,z1,z4,z154,z5,z297])],[(0,[z0,z1,z1098,z4,z5,z6]),(0,[z0,z1,z1099,z4,z5,z6]),(0,[z0,z1,z2,z1100,z5,z6]),(0,[z0,z634,z1,z123,z2,z6])],[(1,[z93,z1,z4,z5,z193]),(0,[z0,z1,z1101,z4,z5,z6]),(0,[z14,z0,z1,z111,z4,z5]),(0,[z1102,z1,z2,z4,z5,z6])],[(0,[z93,z0,z1,z525,z5,z6]),(0,[z14,z0,z22,z4,z5,z250]),(0,[z449,z0,z1,z2,z294,z5])],[(0,[z0,z244,z82,z1,z4,z6]),(0,[z93,z8,z1,z4,z5,z54]),(0,[z1103,z0,z1,z4,z5,z6]),(0,[z14,z0,z247,z1,z5,z6]),(0,[z0,z1,z1104,z2,z4,z5]),(0,[z1105,z0,z1,z2,z4,z5]),(0,[z0,z25,z234,z1,z224,z6])],[(0,[z0,z1106,z1,z4,z5,z6]),(0,[z94,z93,z8,z1,z4,z5]),(0,[z93,z0,z46,z1,z4,z5]),(0,[z14,z0,z1,z274,z5,z6]),(0,[z21,z0,z1,z2,z373,z4]),(0,[z127,z333,z1,z2,z4,z6]),(0,[z0,z1,z90,z4,z5,z763])],[(0,[z93,z8,z33,z1,z4,z5]),(0,[z94,z1,z2,z76,z5,z6]),(0,[z94,z1,z2,z76,z5,z78]),(0,[z0,z1,z2,z4,z1107,z6]),(0,[z0,z9,z1,z2,z100,z6])],[(0,[z0,z1108,z1,z2,z4,z5]),(0,[z33,z92,z2,z4,z5,z344]),(0,[z0,z747,z1,z2,z4,z6]),(0,[z0,z1,z90,z562,z4,z5]),(0,[z1109,z0,z1,z4,z5,z6])],[(0,[z33,z717,z2,z4,z5,z6]),(0,[z93,z277,z1,z4,z5,z6]),(0,[z0,z1,z2,z440,z5,z6]),(0,[z0,z70,z782,z4,z5,z6]),(0,[z1110,z1,z2,z4,z5,z6])],[(0,[z363,z93,z8,z1,z4,z5])],[(0,[z93,z0,z1,z4,z5,z193]),(0,[z347,z0,z1,z90,z4,z5]),(0,[z8,z157,z1,z2,z4,z5]),(0,[z384,z8,z1,z2,z4,z5]),(0,[z0,z1,z2,z1111,z4,z5])],[(0,[z0,z1,z182,z440,z5,z6]),(0,[z0,z1,z123,z737,z5,z6])],[(0,[z246,z0,z1,z4,z98,z6]),(0,[z0,z1,z1112,z4,z5,z6])],[(0,[z14,z0,z1,z4,z5,z993]),(0,[z8,z1,z2,z4,z5,z237])]],
   [[(0,[z0,z500,z2,z111,z4,z5]),(0,[z8,z0,z333,z1,z2,z4]),(0,[z0,z1,z1113,z4,z5,z6]),(0,[z0,z1,z1114,z4,z5,z6])],[(0,[z1,z717,z2,z4,z5,z6]),(0,[z8,z0,z70,z47,z4,z5]),(0,[z0,z1,z2,z4,z5,z1115])],[(0,[z93,z377,z1,z4,z5,z6]),(0,[z1116,z0,z1,z4,z5,z6]),(0,[z14,z0,z1,z806,z5,z6]),(0,[z94,z14,z1,z76,z5,z6]),(0,[z0,z1117,z1,z4,z5,z6]),(0,[z0,z1,z147,z5,z501,z6])],[(0,[z33,z92,z42,z4,z5,z6]),(0,[z0,z1,z2,z4,z1118,z6]),(0,[z0,z1119,z1,z4,z5,z6])],[],[(0,[z93,z8,z1,z2,z4,z5]),(0,[z0,z1120,z2,z4,z5,z6])],[(0,[z0,z1,z2,z4,z1121,z6]),(0,[z1122,z0,z1,z2,z4,z5])],[(0,[z93,z0,z1123,z1,z5,z6]),(0,[z93,z0,z1,z1024,z5,z6]),(0,[z1124,z0,z1,z2,z5,z6])],[(0,[z0,z245,z82,z1,z4,z5]),(0,[z1,z2,z4,z5,z1125,z6])],[(0,[z0,z2,z4,z5,z1126,z6]),(0,[z0,z1,z2,z4,z5,z1127]),(0,[z0,z1,z113,z4,z846,z6])],[(0,[z14,z0,z265,z1,z4,z5])],[(0,[z14,z0,z1,z4,z5,z308]),(0,[z0,z1128,z1,z2,z4,z5])],[(0,[z0,z1,z1129,z4,z5,z6]),(0,[z0,z1,z2,z5,z761,z136])],[(0,[z57,z21,z93,z1,z4,z5]),(0,[z14,z0,z1,z1009,z5,z6]),(0,[z198,z342,z1,z2,z5,z6]),(0,[z0,z1130,z1,z2,z4,z6]),(0,[z0,z1,z4,z846,z224,z6])],[(0,[z21,z93,z8,z1,z4,z5])],[(0,[z0,z330,z1,z2,z5,z6]),(0,[z93,z1,z4,z5,z87,z6]),(0,[z14,z0,z1,z525,z5,z6]),(0,[z0,z1,z539,z111,z4,z5]),(0,[z12,z0,z231,z2,z4,z5]),(0,[z0,z1,z2,z4,z5,z1131])]],
   [[(0,[z93,z0,z500,z4,z5,z6])],[(0,[z93,z0,z186,z1,z4,z6]),(0,[z0,z1,z1132,z4,z5,z6]),(0,[z363,z0,z126,z4,z5,z6]),(0,[z93,z8,z1,z152,z4,z5]),(0,[z14,z0,z46,z1,z4,z5])],[(0,[z14,z0,z290,z1,z5,z6]),(0,[z0,z1,z1133,z2,z4,z5])],[(0,[z0,z1,z2,z4,z1134,z6])],[(0,[z0,z1135,z1,z4,z5,z6])],[(0,[z8,z381,z1,z2,z4,z5])],[(0,[z14,z0,z1,z4,z5,z193]),(0,[z1136,z1,z2,z4,z5,z6]),(0,[z1137,z1,z2,z4,z5,z6])],[(0,[z93,z199,z8,z1,z4,z5]),(0,[z0,z1138,z2,z4,z5,z6]),(0,[z8,z1,z2,z4,z235,z5])],[(0,[z0,z1,z1139,z4,z5,z6]),(0,[z1140,z1,z2,z4,z5,z6])],[(0,[z0,z1,z550,z4,z5,z6]),(0,[z0,z1,z2,z4,z1141,z6]),(0,[z93,z8,z1,z4,z5,z132]),(0,[z0,z1,z2,z4,z1142,z6])],[(0,[z0,z1,z2,z1143,z5,z6]),(0,[z0,z234,z1,z113,z2,z6])],[(0,[z93,z8,z92,z1,z4,z5]),(0,[z93,z1,z4,z5,z6,z117]),(0,[z0,z1,z2,z1144,z5,z6]),(0,[z0,z26,z1,z421,z122,z6])],[(0,[z0,z1,z2,z4,z1145,z6]),(0,[z0,z1146,z1,z2,z4,z6])],[(0,[z0,z1147,z1,z2,z5,z6])],[(0,[z1,z2,z311,z4,z5,z1011]),(0,[z0,z1,z2,z4,z5,z848])],[]],
   [[],[(0,[z93,z209,z1,z4,z5,z6]),(0,[z93,z0,z1,z373,z4,z6]),(0,[z93,z0,z1,z167,z4,z5]),(0,[z414,z0,z1,z4,z5,z202])],[(0,[z0,z247,z259,z1,z5,z6]),(0,[z0,z259,z1,z4,z5,z308])],[(0,[z93,z8,z1,z4,z5,z224]),(0,[z8,z0,z1,z2,z860,z5]),(0,[z1,z2,z233,z311,z4,z6]),(0,[z0,z1,z214,z4,z5,z6]),(0,[z887,z22,z1,z4,z5,z6])],[],[(0,[z14,z0,z1,z4,z5,z55]),(0,[z8,z1,z339,z4,z5,z6])],[(0,[z0,z284,z500,z4,z5,z6]),(0,[z8,z0,z1,z2,z4,z1047])],[(0,[z8,z0,z186,z1,z2,z4]),(0,[z93,z8,z1,z231,z4,z5]),(0,[z93,z564,z1,z4,z5,z6]),(0,[z1148,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z737,z5,z6]),(1,[z0,z1,z2,z5,z761])],[(0,[z21,z198,z1,z2,z77,z5])],[(0,[z93,z127,z1,z4,z5,z6]),(0,[z33,z0,z290,z2,z5,z6]),(0,[z93,z37,z1,z4,z49,z6]),(0,[z14,z225,z1,z4,z5,z6]),(0,[z0,z1,z2,z325,z115,z6])],[(0,[z93,z1,z192,z4,z5,z6]),(0,[z93,z8,z71,z1,z4,z5]),(0,[z0,z23,z134,z2,z5,z6])],[(0,[z14,z0,z186,z1,z4,z6]),(0,[z522,z93,z8,z1,z4,z5]),(0,[z0,z1,z147,z44,z5,z6]),(0,[z14,z8,z1,z152,z4,z5]),(0,[z0,z1149,z2,z4,z5,z6])],[(0,[z0,z634,z1,z147,z4,z6])],[(0,[z93,z1,z59,z4,z5,z6]),(0,[z0,z1,z2,z1150,z4,z5]),(0,[z21,z0,z1,z2,z5,z488]),(1,[z0,z1,z2,z710,z6])],[(0,[z0,z238,z1,z4,z5,z6]),(0,[z0,z1,z1151,z4,z5,z6]),(0,[z0,z89,z1,z4,z5,z763])],[(0,[z0,z1,z2,z849,z5,z6]),(0,[z1,z339,z4,z5,z142,z6]),(0,[z0,z212,z1,z115,z5,z6])]],
   [[],[(0,[z57,z717,z2,z4,z5,z6]),(0,[z0,z1,z2,z4,z1152,z6]),(0,[z0,z1,z2,z111,z373,z4]),(0,[z0,z1,z2,z4,z5,z1153])],[(0,[z317,z0,z276,z4,z5,z6]),(0,[z8,z0,z25,z1,z4,z224])],[],[],[(0,[z0,z265,z2,z161,z4,z5])],[(0,[z0,z43,z47,z4,z5,z6]),(0,[z1154,z1,z2,z4,z5,z6])],[(0,[z57,z93,z1,z4,z5,z6]),(0,[z0,z330,z238,z1,z5,z6]),(0,[z93,z8,z89,z1,z4,z5]),(0,[z0,z284,z1,z373,z4,z6])],[(0,[z8,z0,z1,z2,z325,z115]),(0,[z560,z0,z1,z2,z4,z164]),(0,[z0,z1,z2,z5,z1155,z6])],[(0,[z0,z1,z4,z5,z1156,z6]),(0,[z93,z0,z65,z4,z66,z6]),(0,[z0,z173,z1,z4,z5,z6]),(1,[z1,z723,z4,z5,z6]),(0,[z93,z1,z474,z4,z5,z6]),(0,[z0,z1,z2,z4,z1157,z6]),(0,[z492,z8,z1,z2,z4,z5]),(0,[z8,z1,z2,z4,z5,z625])],[(0,[z0,z2,z4,z66,z278,z6]),(0,[z8,z0,z1,z2,z839,z5]),(0,[z0,z9,z212,z1,z39,z6])],[],[(0,[z0,z534,z1,z539,z4,z6]),(0,[z21,z225,z1,z2,z4,z5]),(0,[z1158,z0,z1,z2,z4,z5])],[(0,[z0,z1,z2,z4,z795,z6]),(0,[z33,z92,z2,z4,z5,z193])],[(0,[z93,z1,z4,z5,z6,z261]),(0,[z37,z2,z4,z20,z49,z6]),(0,[z21,z0,z1,z4,z182,z5]),(0,[z0,z1,z123,z11,z5,z6])],[(0,[z0,z1,z1159,z4,z5,z6]),(0,[z0,z1,z1160,z2,z5,z6]),(0,[z21,z14,z8,z1,z4,z5]),(0,[z8,z1,z2,z4,z545,z5]),(0,[z8,z0,z212,z1,z4,z5]),(0,[z8,z0,z173,z1,z4,z5]),(0,[z0,z1,z4,z1161,z5,z6])]],
   [[(0,[z0,z1,z2,z4,z5,z1162])],[(0,[z0,z534,z1,z2,z4,z6]),(0,[z50,z0,z1,z562,z4,z5])],[(0,[z0,z1,z4,z1163,z5,z6]),(0,[z8,z0,z1,z214,z4,z5]),(0,[z1164,z1,z2,z4,z5,z6]),(0,[z0,z1165,z1,z4,z5,z6])],[(0,[z0,z1,z2,z1166,z5,z6]),(0,[z93,z409,z1,z4,z5,z6]),(0,[z94,z1,z2,z805,z5,z6]),(0,[z0,z22,z2,z4,z5,z250])],[(0,[z21,z0,z1,z550,z4,z5]),(0,[z7,z0,z1,z2,z84,z5])],[(0,[z93,z1,z756,z4,z5,z6]),(0,[z8,z0,z247,z1,z2,z5])],[(0,[z37,z0,z247,z1,z2,z6]),(0,[z678,z8,z1,z2,z4,z5]),(0,[z8,z0,z1,z274,z2,z5]),(0,[z0,z1,z2,z4,z5,z1167]),(0,[z0,z38,z507,z2,z4,z6]),(0,[z0,z1,z2,z4,z5,z1168])],[(0,[z93,z1,z2,z4,z5,z193]),(0,[z0,z1,z4,z5,z260,z6]),(0,[z14,z0,z333,z1,z4,z6]),(0,[z198,z265,z1,z2,z77,z5]),(0,[z0,z22,z231,z2,z4,z5])],[(0,[z151,z93,z8,z1,z4,z5]),(0,[z1169,z0,z1,z2,z4,z5]),(0,[z1,z2,z4,z1170,z5,z6])],[(0,[z0,z1,z2,z4,z1008,z6]),(0,[z37,z1,z2,z440,z49,z6])],[(0,[z0,z1,z42,z4,z5,z344]),(0,[z0,z480,z31,z4,z5,z6]),(0,[z0,z4,z182,z20,z5,z6]),(0,[z8,z0,z1,z1159,z4,z5]),(0,[z8,z0,z1,z123,z147,z5]),(0,[z0,z1171,z1,z2,z4,z5])],[(0,[z93,z0,z1050,z1,z4,z6]),(0,[z0,z1,z1172,z4,z5,z6])],[(0,[z0,z1,z4,z1173,z5,z6]),(0,[z0,z1174,z1,z2,z4,z6]),(0,[z8,z1,z2,z4,z5,z54]),(0,[z0,z1,z4,z5,z1175,z6])],[(0,[z8,z1,z222,z2,z4,z5])],[(0,[z8,z0,z1,z539,z4,z5]),(0,[z199,z0,z247,z1,z2,z6]),(0,[z1,z2,z4,z5,z950,z6]),(0,[z0,z1,z113,z444,z4,z6]),(0,[z0,z9,z1,z2,z39,z6])],[(0,[z0,z82,z290,z1,z5,z6]),(0,[z93,z8,z1,z76,z4,z5]),(0,[z93,z0,z1,z4,z5,z487]),(0,[z0,z1176,z1,z4,z5,z6])]],
   [[(0,[z0,z1,z2,z4,z5,z1177]),(0,[z0,z1,z2,z4,z5,z1178]),(0,[z93,z8,z1,z4,z52,z5]),(0,[z982,z0,z1,z2,z4,z5]),(0,[z1,z2,z4,z5,z1179,z6])],[(0,[z0,z2,z161,z4,z5,z6]),(1,[z8,z1,z339,z4,z5])],[(0,[z0,z9,z212,z1,z4,z6])],[(0,[z8,z0,z1,z2,z4,z5]),(0,[z317,z93,z1,z4,z5,z6]),(0,[z0,z1123,z1,z2,z5,z6]),(0,[z14,z0,z65,z4,z66,z6])],[(0,[z0,z1,z4,z5,z424,z487]),(0,[z0,z1180,z1,z2,z4,z5]),(0,[z0,z2,z782,z4,z5,z6])],[(0,[z93,z1,z4,z5,z319,z6]),(0,[z0,z1181,z1,z2,z4,z6]),(0,[z0,z1,z2,z1182,z5,z6])],[(0,[z8,z0,z1,z4,z5,z117]),(0,[z21,z127,z1,z2,z4,z5]),(0,[z0,z1183,z1,z2,z4,z5])],[(0,[z14,z0,z1,z4,z5,z1073]),(0,[z13,z0,z1,z588,z5,z6]),(0,[z21,z0,z1,z103,z4,z5]),(0,[z0,z65,z2,z144,z4,z6])],[(0,[z0,z1184,z1,z4,z5,z6]),(0,[z93,z8,z1,z4,z5,z6]),(0,[z21,z1,z2,z311,z4,z5]),(0,[z1185,z1,z2,z4,z5,z6])],[(0,[z8,z0,z9,z1,z2,z39]),(0,[z0,z333,z70,z47,z4,z6])],[(0,[z338,z93,z8,z1,z4,z5]),(0,[z0,z1,z2,z948,z4,z5]),(0,[z0,z1,z1186,z4,z5,z6]),(0,[z0,z2,z4,z5,z1187,z6]),(0,[z0,z9,z1,z2,z39,z141])],[(0,[z93,z0,z770,z1,z5,z6]),(0,[z143,z14,z1,z4,z5,z6]),(0,[z0,z1,z2,z4,z5,z45]),(0,[z116,z0,z247,z1,z2,z5]),(0,[z0,z1,z2,z4,z5,z1188])],[(0,[z33,z2,z540,z4,z5,z6]),(0,[z0,z1,z2,z5,z1189,z6]),(0,[z0,z9,z1,z2,z39,z169])],[(0,[z93,z8,z146,z1,z4,z5]),(0,[z93,z8,z1,z4,z5,z142]),(0,[z0,z1,z2,z4,z5,z1190])],[(0,[z0,z2,z4,z5,z854,z250]),(0,[z0,z1191,z1,z2,z4,z5])],[(0,[z93,z561,z8,z1,z4,z5]),(0,[z0,z1,z2,z1192,z5,z6]),(0,[z1,z2,z4,z5,z6,z1193]),(0,[z1194,z1,z2,z4,z5,z6]),(0,[z0,z1,z2,z249,z5,z761])]],
   [[(0,[z57,z0,z290,z2,z5,z6])],[(0,[z8,z0,z290,z1,z2,z5]),(0,[z93,z0,z1,z440,z5,z6]),(0,[z0,z265,z500,z2,z4,z5]),(0,[z21,z0,z234,z1,z2,z5])],[(0,[z0,z1,z2,z4,z5,z6]),(1,[z0,z1,z737,z5,z6])],[(0,[z57,z330,z68,z2,z5,z6]),(0,[z0,z1,z1195,z4,z5,z6]),(0,[z8,z1,z2,z948,z4,z5]),(0,[z94,z8,z1,z2,z76,z5]),(0,[z0,z1196,z1,z2,z5,z6])],[(0,[z522,z0,z1,z2,z188,z5]),(0,[z1197,z1,z2,z4,z5,z6])],[(0,[z0,z1,z867,z4,z5,z6]),(0,[z93,z1,z723,z4,z5,z6]),(0,[z93,z0,z208,z1,z4,z5]),(0,[z14,z1,z152,z4,z5,z55]),(0,[z0,z333,z46,z1,z2,z4]),(0,[z0,z234,z1,z2,z5,z6]),(0,[z0,z1,z1198,z2,z4,z5])],[(0,[z456,z0,z23,z2,z5,z6]),(0,[z0,z38,z2,z4,z722,z6]),(0,[z0,z1,z2,z1199,z5,z6])],[(0,[z0,z634,z26,z1,z2,z6]),(0,[z0,z1,z4,z63,z846,z6])],[(0,[z8,z0,z1,z4,z154,z5]),(0,[z0,z1,z2,z4,z1200,z6])],[(0,[z14,z0,z1,z4,z5,z487]),(0,[z0,z1201,z1,z2,z4,z6]),(0,[z0,z1,z2,z1202,z5,z6]),(0,[z0,z1,z2,z4,z1203,z6])],[(0,[z0,z290,z1,z2,z5,z6]),(0,[z21,z277,z1,z2,z4,z5])],[(0,[z57,z126,z2,z4,z5,z6])],[(0,[z93,z149,z1,z4,z5,z6])],[(0,[z14,z0,z500,z4,z5,z6]),(0,[z8,z0,z1,z4,z5,z255]),(0,[z0,z1,z2,z115,z710,z6])],[(0,[z0,z1,z139,z4,z5,z6]),(0,[z0,z1,z139,z4,z5,z78]),(0,[z0,z1,z2,z4,z5,z854]),(0,[z0,z1,z2,z4,z5,z141])],[(0,[z0,z1,z2,z4,z5,z1204]),(0,[z0,z2,z4,z5,z1205,z6]),(0,[z0,z1,z1206,z4,z5,z6])]]]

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
theorem pb0 : chunkB SB 1 ((bkA.flatten.flatten.drop 0).take 510) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb1 : chunkB SB 1 ((bkA.flatten.flatten.drop 510).take 507) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb2 : chunkB SB 1 ((bkA.flatten.flatten.drop 1017).take 348) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pbend : ((bkA.flatten.flatten.drop 1365)).isEmpty = true := by
  decide +kernel

theorem windowsB : windowsG (chunkB SB 1) bkA.flatten.flatten 0 [510, 507, 348] = true :=
  windowsG_cons pb0 (windowsG_cons pb1 (windowsG_cons pb2 (windowsG_nil pbend)))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc0 : chunkOK 5 ((bkB.flatten.drop 0).take 114).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc1 : chunkOK 5 ((bkB.flatten.drop 114).take 133).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc2 : chunkOK 5 ((bkB.flatten.drop 247).take 122).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc3 : chunkOK 5 ((bkB.flatten.drop 369).take 130).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc4 : chunkOK 5 ((bkB.flatten.drop 499).take 13).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pcend : ((bkB.flatten.drop 512)).isEmpty = true := by
  decide +kernel

theorem windowsC : windowsF 5 bkB.flatten 0 [114, 133, 122, 130, 13] = true :=
  windowsF_cons pc0 (windowsF_cons pc1 (windowsF_cons pc2 (windowsF_cons pc3 (windowsF_cons pc4 (windowsF_nil pcend)))))

theorem reject : search 8 rows = false :=
  search_false_C2 (dp := 0) (J := 5) (d := 2) (g1 := 8) (nb1 := 256) (g2 := 16) (nb2 := 512) (by norm_num) gf windowsC windowsB windowsA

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

end PEqualNP.Outside.L_meta_84519

theorem PEqualNP.Outside.L_meta_84519 :
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3936929928 * 2 ^ 32 + 3900751872) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3936929928 * 2 ^ 32 + 3900751872) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_84519.solve