import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_83571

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
  Nat.testBit (3939033280 * 2 ^ 32 + 3925901312) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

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
  [(0x0102bc3c3f106dba#64 ++ 0xa020578787e20db7#64 ++ 0xdf27fc7c7f10fffa#64 ++ 0xfbe4ff8f8fe21fff#64 : BitVec 256),
   (0x480985dd83771c59#64 ++ 0x890130bbb06ee38b#64 ++ 0xe7f98fff87ff1c7f#64 ++ 0x5cff31fff0ffe38f#64 : BitVec 256),
   (0x24360e82ddbbe068#64 ++ 0x6486c1d05bb77c0d#64 ++ 0xf5fe0f87ffffe07f#64 ++ 0x9ebfc1f0fffffc0f#64 : BitVec 256),
   (0xe0bdd007e80db6f0#64 ++ 0x1c17ba00fd01b6de#64 ++ 0xf97ff007f81ffffb#64 ++ 0xff2ffe00ff03ffff#64 : BitVec 256),
   (0x1c7f6fe8001edb00#64 ++ 0x038fedfd0003db60#64 ++ 0x7e7ffff8001fff83#64 ++ 0xefcfffff0003fff0#64 : BitVec 256),
   (0x03dffb7776c00000#64 ++ 0x007bff6eeed80000#64 ++ 0x7fbfffffffe00004#64 ++ 0x0ff7fffffffc0000#64 : BitVec 256)]

def witness : Circuit :=
  ⟨[⟨.and, [0, 1]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [0, 3]⟩, ⟨.or, [8, 1]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [10, 2]⟩, ⟨.and, [9, 11]⟩, ⟨.and, [3, 7]⟩, ⟨.or, [13, 5]⟩, ⟨.and, [12, 14]⟩], 15⟩

def mkw (a b c d : BitVec 64) : W := a ++ b ++ c ++ d

def z0 : W := mkw 0x0102bc3c3f106dba 0xa020578787e20db7 0xdf27fc7c7f10fffa 0xfbe4ff8f8fe21fff

def z1 : W := mkw 0x03dffb7776c00000 0x007bff6eeed80000 0x7fbfffffffe00004 0x0ff7fffffffc0000

def z2 : W := mkw 0x1c7f6fe8001edb00 0x038fedfd0003db60 0x7e7ffff8001fff83 0xefcfffff0003fff0

def z3 : W := mkw 0x20349006e809a4f0 0x04069200dd01349e 0xf97ff007f81ffffb 0xff2ffe00ff03ffff

def z4 : W := mkw 0x24360e82ddbbe068 0x6486c1d05bb77c0d 0xf5fe0f87ffffe07f 0x9ebfc1f0fffffc0f

def z5 : W := mkw 0x480985dd83771c59 0x890130bbb06ee38b 0xe7f98fff87ff1c7f 0x5cff31fff0ffe38f

def z6 : W := mkw 0x010238203c0061a2 0x2020470407800c34 0x180670007800e380 0xa300ce000f001c70

def z7 : W := mkw 0x490bbdfdbf777dfb 0xa92177bfb7eeefbf 0xffffffffffffffff 0xffffffffffffffff

def z8 : W := mkw 0xe0bdd007e80db6f0 0x1c17ba00fd01b6de 0xf97ff007f81ffffb 0xff2ffe00ff03ffff

def z9 : W := mkw 0x0000048081330048 0x0000009010266009 0xe5f80f8787ff007f 0x1cbf01f0f0ffe00f

def z10 : W := mkw 0x03c9f17522400000 0x00793e2ea4480000 0x0a01f07800000000 0x01403e0f00000000

def z11 : W := mkw 0x0102b8343e0061a2 0x2020570687c00c34 0x5f27fc7c7f00e380 0xabe4ff8f8fe01c70

def z12 : W := mkw 0xe0bdd007e80db6f0 0x1c17ba00fd01b6de 0xa1580007f80f0079 0x142b0000ff01e00f

def z13 : W := mkw 0xe0a09007e80db6f0 0x1c141200fd01b6de 0x81400007f81ffffb 0xf0280000ff03ffff

def z14 : W := mkw 0x4800048881371c59 0x890000911026e38b 0x80400000001f1c7b 0x500800000003e38f

def z15 : W := mkw 0x03422b7016c00000 0x0068456e02d80000 0x06800ff807e00004 0x00d001ff00fc0000

def z16 : W := mkw 0xe0200000880db6f0 0x1c0400001101b6de 0x80400000001ffffb 0xf00800000003ffff

def z17 : W := mkw 0x24360a025c88e020 0x6486c1404b911c04 0x100600007800e000 0x8200c0000f001c00

def z18 : W := mkw 0xe8bdd5dfeb7fbef9 0x9d17babbfd6ff7df 0xffffffffffffffff 0xffffffffffffffff

def z19 : W := mkw 0xe2fd4343c0cd9240 0x1c5fa8687819b248 0x20d8038380ef0005 0x041b0070701de000

def z20 : W := mkw 0x1849616800041b00 0x03092c2d00008360 0x0a01f07800001f80 0x61403e0f000003f0

def z21 : W := mkw 0x20000002dda12068 0x640000005bb4240d 0x81800007ffe0007c 0x10300000fffc000f

def z22 : W := mkw 0x4009800500041410 0x08013000a0008282 0x0001800000001c00 0x4000300000000380

def z23 : W := mkw 0xa0b4400240088200 0x1416880048011040 0x0000000000000000 0x0000000000000000

def z24 : W := mkw 0x00160a0254800000 0x0002c1404a900000 0x75be0f87ffe00004 0x0eb7c1f0fffc0000

def z25 : W := mkw 0x24200480893be068 0x6484009011277c0d 0x80400000001fe07b 0x900800000003fc0f

def z26 : W := mkw 0x24360e82ddbbe068 0x6486c1d05bb77c0d 0x90460000781fe07b 0x9208c0000f03fc0f

def z27 : W := mkw 0x2102bc3effb16dfa 0xe4205787dff62dbf 0xdfa7fc7ffff0fffe 0xfbf4ff8ffffe1fff

def z28 : W := mkw 0x14766a200008c300 0x028ecd4400011860 0x180670000000e380 0xa300ce0000001c70

def z29 : W := mkw 0x5c7feffd837fdf59 0x8b8ffdffb06ffbeb 0xffffffff87ffffff 0xfffffffff0ffffff

def z30 : W := mkw 0x1c7f6fe81d1efb28 0x238fedfd03a3df65 0xff7ffffc7f1ffffb 0xffefffff8fe3ffff

def z31 : W := mkw 0x409dd007e0051450 0x0813ba00fc00a28a 0xf97ff007f81f1c7b 0x5f2ffe00ff03e38f

def z32 : W := mkw 0x25363a227c88e1a2 0x64a6c7444f911c34 0x180670007800e380 0xa300ce000f001c70

def z33 : W := mkw 0x2536bebeffbbedfa 0xe4a6d7d7dff77dbf 0xffffffffffffffff 0xffffffffffffffff

def z34 : W := mkw 0x43809017f7e10459 0x88701202fefc208b 0x81800007ffe0007c 0x10300000fffc000f

def z35 : W := mkw 0x0102b8243c0065b2 0x2020570487800cb6 0xd927f0047810fffa 0xfb24fe008f021fff

def z36 : W := mkw 0x480985dd8b777dfb 0xa90130bbb16eefbf 0xe7f98fff87ffffff 0xfcff31fff0ffffff

def z37 : W := mkw 0x0000040809106dba 0xa000008101220db7 0x800000000010fffa 0xf000000000021fff

def z38 : W := mkw 0x02dd434340c00000 0x005ba86868180000 0x2098038380e00004 0x04130070701c0000

def z39 : W := mkw 0x080985dd02561800 0x010130bba04ac300 0x67f98fff87ff1c07 0x4cff31fff0ffe380

def z40 : W := mkw 0x080005c800120800 0x010000b900024100 0x06000ff800000000 0x00c001ff00000000

def z41 : W := mkw 0xd8c9f16d20041f90 0x1b193e2da40083f2 0x0a01f07800001f80 0x61403e0f000003f0

def z42 : W := mkw 0x4800048889377dfb 0xa90000911126efbf 0x80400000001ffffb 0xf00800000003ffff

def z43 : W := mkw 0x34766ea2ddbbe368 0x668ecdd45bb77c6d 0xfdfe7f87ffffe3ff 0xbfbfcff0fffffc7f

def z44 : W := mkw 0x480b8ddd9f777c79 0xa90171bbb3eeef8f 0xf7ff8ffffffffc7f 0xdefff1ffffffff8f

def z45 : W := mkw 0x4809815d02441c11 0x8901302ba0488382 0x0201807800001c00 0x4040300f00000380

def z46 : W := mkw 0x1fffffff7fdeffba 0xa3ffffffeffbdff7 0xffffffffffffffff 0xffffffffffffffff

def z47 : W := mkw 0xe0bdc007c00d9650 0x1c17b800f801b2ca 0xe1798007801f1c7b 0x5c2f3000f003e38f

def z48 : W := mkw 0x080001c000620001 0x01000038000c4000 0x0080038000e00004 0x00100070001c0000

def z49 : W := mkw 0x003d4000000c9200 0x0007a80000019240 0x787ff000001fff83 0xef0ffe000003fff0

def z50 : W := mkw 0x005f6b6000000000 0x000bed6c00000000 0x7e3ffff800000000 0x0fc7ffff00000000

def z51 : W := mkw 0x26fd43c3c0eb8040 0x44dfa878781d7008 0x20d8038380ef0005 0x041b0070701de000

def z52 : W := mkw 0x03d67a2274800000 0x007acf444e900000 0x1806700078000000 0x0300ce000f000000

def z53 : W := mkw 0x4bdffffff7f71c59 0x897bfffffefee38b 0xffffffffffff1c7f 0x5fffffffffffe38f

def z54 : W := mkw 0x010090143f0024ba 0xa020120287e00497 0x810000047f000078 0x102000008fe0000f

def z55 : W := mkw 0x1fffffff76dedb00 0x03ffffffeedbdb60 0x7fffffffffffff87 0xeffffffffffffff0

def z56 : W := mkw 0x00020c001d106028 0x2000418003a20c05 0xd5260c047f10e07a 0x9aa4c1808fe21c0f

def z57 : W := mkw 0x480905c181771049 0x090120b8302ee209 0xe5f80f8787ff007f 0x1cbf01f0f0ffe00f

def z58 : W := mkw 0x23809017ffe12068 0x64701202fffc240d 0x81800007ffe0007c 0x10300000fffc000f

def z59 : W := mkw 0x0000015002400000 0x0000002a00480000 0x06800ff807e00004 0x00d001ff00fc0000

def z60 : W := mkw 0x20000482ddb32068 0x640000905bb6640d 0xe5f80f87ffff007f 0x1cbf01f0ffffe00f

def z61 : W := mkw 0x00022c2800104900 0x0000458500020920 0x5e27fc780010ff82 0xebc4ff8f00021ff0

def z62 : W := mkw 0x080905c800161800 0x010120b90002c300 0x66798ff8001f1c03 0x4ccf31ff0003e380

def z63 : W := mkw 0xe4bdd287e8afb6f0 0x5c97ba50fd15f6de 0xf9fff387f8ffffff 0xff3ffe70ff1fffff

def z64 : W := mkw 0x0009815502400000 0x0001302aa0480000 0x67b98fff87e00004 0x0cf731fff0fc0000

def z65 : W := mkw 0xe0b45002e80db6f0 0x1c168a005d01b6de 0x98467000781ffffb 0xf308ce000f03ffff

def z66 : W := mkw 0x0000000015a00008 0x6000000002b40001 0x0080000007e00004 0x0010000000fc0000

def z67 : W := mkw 0x01023c203d1061aa 0x2020478407a20c35 0xdd267c047f10e3fa 0xbba4cf808fe21c7f

def z68 : W := mkw 0x04360e80001ac000 0x0086c1d000035800 0x747e0f80001fe003 0x8e8fc1f00003fc00

def z69 : W := mkw 0x003d4000000c9200 0x0007a80000019240 0x20580000000f0001 0x040b00000001e000

def z70 : W := mkw 0xe0bfdc07fd1df6f8 0x3c17fb80ffa3bedf 0xfd7ffc07ff1ffffb 0xffafff80ffe3ffff

def z71 : W := mkw 0x4009841d83151c58 0x88013083b062a38b 0xe7798c7f871f1c7b 0x5cef318ff0e3e38f

def z72 : W := mkw 0x013ffc3c3f1cffba 0xa027ff8787e39ff7 0xff7ffc7c7f1ffffb 0xffefff8f8fe3ffff

def z73 : W := mkw 0x243f4e82ddbff268 0x6487e9d05bb7fe4d 0xfdffff87ffffffff 0xffbffff0ffffffff

def z74 : W := mkw 0x0102bcbcbf336dfa 0xa020579797e66dbf 0xffffffffffffffff 0xffffffffffffffff

def z75 : W := mkw 0x00009004280024b0 0x0000120085000496 0xd927f0047810fffa 0xfb24fe008f021fff

def z76 : W := mkw 0x0102b83436000000 0x0020570686c00000 0x5f27fc7c7f000000 0x0be4ff8f8fe00000

def z77 : W := mkw 0x24360e025d98e028 0x6486c1c04bb31c05 0xd5260c047f10e07a 0x9aa4c1808fe21c0f

def z78 : W := mkw 0x001d400000000000 0x0003a80000000000 0x783ff00000000000 0x0f07fe0000000000

def z79 : W := mkw 0xa02000000808a2a0 0x1404000001011454 0x000000000000e380 0xa000000000001c70

def z80 : W := mkw 0x480985cd80171c50 0x090130b9b002e38a 0xe7798fff801f1c7b 0x5cef31fff003e38f

def z81 : W := mkw 0x003dd004280cb6b0 0x0007ba00850196d6 0xf97ff004781ffffb 0xff2ffe008f03ffff

def z82 : W := mkw 0x02ddc35742c00000 0x005bb86ae8580000 0x67b98fff87e00004 0x0cf731fff0fc0000

def z83 : W := mkw 0x24340682c1bb8048 0x448680d058377009 0xe5f80f8787ff007f 0x1cbf01f0f0ffe00f

def z84 : W := mkw 0x14766e280018cb00 0x028ecdc500031960 0x5e27fc780010ff82 0xebc4ff8f00021ff0

def z85 : W := mkw 0x4b4baffd97f71c59 0x896975ffb2fee38b 0xe7f98fff87ff1c7f 0x5cff31fff0ffe38f

def z86 : W := mkw 0x680985dfdff73c79 0xed0130bbfbfee78f 0xe7f98fffffff1c7f 0x5cff31ffffffe38f

def z87 : W := mkw 0x481f8fdfd7f71c59 0x8903f1fbfafee38b 0xf7ff8fffffff1c7f 0x5efff1ffffffe38f

def z88 : W := mkw 0x24360e82c81be060 0x0486c1d059037c0c 0xf57e0f87f81fe07b 0x9eafc1f0ff03fc0f

def z89 : W := mkw 0x1c7f6fe8813fdb48 0x038fedfd1027fb69 0xffffffff87ffffff 0xfffffffff0ffffff

def z90 : W := mkw 0x3c7f4fc2ddbff268 0x678fe9f85bb7fe4d 0xf5fe0f87ffffe07f 0x9ebfc1f0fffffc0f

def z91 : W := mkw 0x03c2bb7776c00000 0x0078576eeed80000 0x07800fffffe00004 0x00f001fffffc0000

def z92 : W := mkw 0x4009800580051450 0x08013000b000a28a 0xe1798007801f1c7b 0x5c2f3000f003e38f

def z93 : W := mkw 0xe82985dd8b7fbef9 0x9d0530bbb16ff7df 0xe7f98fff87ffffff 0xfcff31fff0ffffff

def z94 : W := mkw 0xe0bd4003c00d9240 0x1c17a8007801b248 0x20580003800f0001 0x040b00007001e000

def z95 : W := mkw 0x185f6b6800041b00 0x030bed6d00008360 0x7e3ffff800001f80 0x6fc7ffff000003f0

def z96 : W := mkw 0x039dd01776c00000 0x0073ba02eed80000 0x79bff007ffe00004 0x0f37fe00fffc0000

def z97 : W := mkw 0x07dffff777f24008 0x60fbfffeeefe4801 0x7fbfffffffe00004 0x0ff7fffffffc0000

def z98 : W := mkw 0xc18bfc3d3f147fba 0xb8317f87a7e28ff7 0xdf27fc7c7f10fffa 0xfbe4ff8f8fe21fff

def z99 : W := mkw 0x1c7f6ff8037edb09 0x838fedff006fdb61 0x7efffff807ffff87 0xefdfffff00fffff0

def z100 : W := mkw 0x24360e8addbbedfa 0xe486c1d15bb77dbf 0xf5fe0f87ffffffff 0xfebfc1f0ffffffff

def z101 : W := mkw 0xe0298005880db6f0 0x1c053000b101b6de 0xe1798007801ffffb 0xfc2f3000f003ffff

def z102 : W := mkw 0x0100b03422000000 0x0020160684400000 0x0a01f07800000000 0x01403e0f00000000

def z103 : W := mkw 0xe3ffff7fffddfffa 0xbc7fffeffffbbfff 0xffffffffffffffff 0xffffffffffffffff

def z104 : W := mkw 0x20020c02ddb16068 0x640041805bb62c0d 0xd5a60c07fff0e07e 0x9ab4c180fffe1c0f

def z105 : W := mkw 0x0000900420000000 0x0000120084000000 0x5927f00478000000 0x0b24fe008f000000

def z106 : W := mkw 0x40099005a80534f0 0x08013200b500a69e 0xf97ff007f81ffffb 0xff2ffe00ff03ffff

def z107 : W := mkw 0x1c7f6fea549edb00 0x038fedfd4a93db60 0x7fffffffffffff87 0xeffffffffffffff0

def z108 : W := mkw 0x1c6965e8001edb00 0x038d2cbd0003db60 0x0a41f078001fff83 0xe1483e0f0003fff0

def z109 : W := mkw 0x4000801583610459 0x88001002b06c208b 0x8180000787e0007c 0x10300000f0fc000f

def z110 : W := mkw 0x0102382034000000 0x0020470406800000 0x1806700078000000 0x0300ce000f000000

def z111 : W := mkw 0x485feffd83771c59 0x890bfdffb06ee38b 0xffffffff87ff1c7f 0x5ffffffff0ffe38f

def z112 : W := mkw 0x00160e82d5b30048 0x0002c1d05ab66009 0xf5fe0f87ffff007f 0x1ebfc1f0ffffe00f

def z113 : W := mkw 0x3c7d43c2c0af9240 0x478fa8785815f248 0x20d8038380ef0005 0x041b0070701de000

def z114 : W := mkw 0x3c7f6feaddbffb68 0x678fedfd5bb7ff6d 0xffffffffffffffff 0xffffffffffffffff

def z115 : W := mkw 0xf8fdf16fe80dbff0 0x1f1fbe2dfd01b7fe 0xfb7ff07ff81ffffb 0xff6ffe0fff03ffff

def z116 : W := mkw 0x6c3f8fdfdffffc79 0xed87f1fbfbffff8f 0xf7ff8ffffffffc7f 0xdefff1ffffffff8f

def z117 : W := mkw 0xe0209004a80db6f0 0x1c0412009501b6de 0xd967f004781ffffb 0xfb2cfe008f03ffff

def z118 : W := mkw 0x1c200488001edb00 0x038400910003db60 0x00400000001fff83 0xe00800000003fff0

def z119 : W := mkw 0xe3fffb77fecdb6f0 0x1c7fff6effd9b6de 0xffffffffffffffff 0xffffffffffffffff

def z120 : W := mkw 0x0102ac3c17104d1a 0xa020558782e209a3 0xc7218c7c07101c7a 0x58e4318f80e2038f

def z121 : W := mkw 0xe0bd5003e80db2e0 0x1c17aa007d01b65c 0x385e7003f80fe381 0xa70bce007f01fc70

def z122 : W := mkw 0x0380901776c00000 0x00701202eed80000 0x01800007ffe00004 0x00300000fffc0000

def z123 : W := mkw 0x34766a225c88e320 0x668ecd444b911c64 0x180670007800e380 0xa300ce000f001c70

def z124 : W := mkw 0x5849e17d02441f11 0x8b093c2fa04883e2 0x0a01f07800001f80 0x61403e0f000003f0

def z125 : W := mkw 0x1d422ff81712490a 0xa3a845ff02e24921 0x06000ff807000000 0x00c001ff00e00000

def z126 : W := mkw 0x1d7ffffc3f1effba 0xa3afffff87e3dff7 0xff7ffffc7f1ffffb 0xffefffff8fe3ffff

def z127 : W := mkw 0xa1b678227c08e3a2 0x3436cf044f811c74 0x180670007800e380 0xa300ce000f001c70

def z128 : W := mkw 0x0100b03c22000d92 0x80201607844001b2 0x0a01f07800001f80 0x61403e0f000003f0

def z129 : W := mkw 0x1fff7fea749edb00 0x03ffeffd4e93db60 0x7e7ffff8781fff83 0xefcfffff0f03fff0

def z130 : W := mkw 0x0000048001320008 0x0000009000264001 0x04800f8007e00004 0x009001f000fc0000

def z131 : W := mkw 0x60008017dfe12479 0xec001002fbfc248f 0x81800007ffe0007c 0x10300000fffc000f

def z132 : W := mkw 0x3c7f6fea5c9efb20 0x678fedfd4b93df64 0x7e7ffff8781fff83 0xefcfffff0f03fff0

def z133 : W := mkw 0x080005d803720809 0x810000bb006e4101 0x06800ff807e00004 0x00d001ff00fc0000

def z134 : W := mkw 0xa0b450026808a2a0 0x14168a004d011454 0x180670007800e380 0xa300ce000f001c70

def z135 : W := mkw 0xe1bffc3fff1dfffa 0xbc37ff87ffe3bfff 0xff7ffc7fff1ffffb 0xffefff8fffe3ffff

def z136 : W := mkw 0x01022c381f10692a 0xa020458703e20d25 0xd7260c7c7f10e07a 0x9ae4c18f8fe21c0f

def z137 : W := mkw 0x1c7d43c0000e9200 0x038fa8780001d240 0x20580380000f0001 0x040b00700001e000

def z138 : W := mkw 0x480905c881371c59 0x890120b91026e38b 0xe6798ff8001f1c7b 0x5ccf31ff0003e38f

def z139 : W := mkw 0xe4bfde87e81ff6f0 0x1c97fbd0fd03fede 0xfd7fff87f81ffffb 0xffaffff0ff03ffff

def z140 : W := mkw 0x0002bc2c28106db0 0x0000578585020db6 0xdf27fc7c7810fffa 0xfbe4ff8f8f021fff

def z141 : W := mkw 0xe0bdd007680cb6b0 0x1c17ba00ed0196d6 0x1807f0007800ff80 0xe300fe000f001ff0

def z142 : W := mkw 0x24362eaaddbbe968 0x6486c5d55bb77d2d 0xffffffffffffffff 0xffffffffffffffff

def z143 : W := mkw 0x01022c381710490a 0xa020458702e20921 0x06000c7807000000 0x00c0018f00e00000

def z144 : W := mkw 0x003f6c28001cdb00 0x0007ed8500039b60 0x7e7ffc78001fff83 0xefcfff8f0003fff0

def z145 : W := mkw 0xe0bd4003c00d9240 0x1c17a8007801b248 0x787ff003801fff83 0xef0ffe007003fff0

def z146 : W := mkw 0xe1809017ff0124fa 0xbc301202ffe0249f 0x81000007ff000078 0x10200000ffe0000f

def z147 : W := mkw 0x03dffb7522400000 0x007bff6ea4480000 0x7e3ffff800000000 0x0fc7ffff00000000

def z148 : W := mkw 0xe0809007e80124f0 0x1c101200fd00249e 0x81000007f8000078 0x10200000ff00000f

def z149 : W := mkw 0x20340482c93ba068 0x040680905927740d 0xf5fe0f87ffffe07f 0x9ebfc1f0fffffc0f

def z150 : W := mkw 0x005d434000000000 0x000ba86800000000 0x2018038000000000 0x0403007000000000

def z151 : W := mkw 0x24340282c0ab8040 0x4486805058157008 0x20d8038380ef0005 0x041b0070701de000

def z152 : W := mkw 0x04362ea8001ac900 0x0086c5d500035920 0x7e7ffff8001fff83 0xefcfffff0003fff0

def z153 : W := mkw 0x1c422fe815b24908 0x638845fd02b64921 0x06800ff807e00004 0x00d001ff00fc0000

def z154 : W := mkw 0xe09dd007e80124f0 0x1c13ba00fd00249e 0xf93ff007f8000078 0x1f27fe00ff00000f

def z155 : W := mkw 0x0000841c03100c18 0x8000108380620183 0xc7218c7c07101c7a 0x58e4318f80e2038f

def z156 : W := mkw 0x4009815583610459 0x8801302ab06c208b 0xe7b98fff87e0007c 0x1cf731fff0fc000f

def z157 : W := mkw 0x0014000240000000 0x0002800048000000 0x713e0007f8000000 0x0e27c000ff000000

def z158 : W := mkw 0xe8200488893fbef9 0x9d0400911127f7df 0x80400000001ffffb 0xf00800000003ffff

def z159 : W := mkw 0x0000000000000000 0x0000000000000000 0x5827f0000010ff82 0xeb04fe0000021ff0

def z160 : W := mkw 0x010010003c0020a2 0x2020020007800414 0x0000000078000000 0x000000000f000000

def z161 : W := mkw 0xc3c9f17522441690 0x18793e2ea44882d2 0x0a01f07800001f80 0x61403e0f000003f0

def z162 : W := mkw 0x0000000000000000 0x0000000000000000 0x0000000000000000 0x0000000000000000

def z163 : W := mkw 0x03dfff7f76d04900 0x007bffefeeda0920 0x7fbffffffff0ff86 0xeff7fffffffe1ff0

def z164 : W := mkw 0x480981d583671459 0x8901303ab06ce28b 0xa1d8038787ef007d 0x143b0070f0fde00f

def z165 : W := mkw 0x17fffb7776c8c300 0x02ffff6eeed91860 0x7fbfffffffe0e384 0xaff7fffffffc1c70

def z166 : W := mkw 0x009dd15762400000 0x0013ba2aec480000 0x7fbfffffffe00004 0x0ff7fffffffc0000

def z167 : W := mkw 0x1c3d4488001edb00 0x0387a8910003db60 0x787ff000001fff83 0xef0ffe000003fff0

def z168 : W := mkw 0xe089d007e80536f0 0x1c113a00fd00a6de 0x8901f007f8001ff8 0x71203e00ff0003ff

def z169 : W := mkw 0x1c4b6fe800165b00 0x03896dfd0002cb60 0x0e01fff800001f80 0x61c03fff000003f0

def z170 : W := mkw 0x0116ba3676800000 0x0022d746ced00000 0x7fbfffffffe00004 0x0ff7fffffffc0000

def z171 : W := mkw 0x09022df81772490b 0xa12045bf02ee4921 0x06800ff807e00004 0x00d001ff00fc0000

def z172 : W := mkw 0xe0809017eb6124f9 0x9c101202fd6c249f 0x81800007ffe0007c 0x10300000fffc000f

def z173 : W := mkw 0x1c7f6fe8091effba 0xa38fedfd0123dff7 0xfe7ffff8001ffffb 0xffcfffff0003ffff

def z174 : W := mkw 0x080b2de800165900 0x010165bd0002cb20 0x7e7ffff8001fff83 0xefcfffff0003fff0

def z175 : W := mkw 0x480981c580671451 0x09013038b00ce28a 0xe1f9838780ff1c7f 0x5c3f3070f01fe38f

def z176 : W := mkw 0x20160a02dda12068 0x6402c1405bb4240d 0xf5be0f87ffe0007c 0x1eb7c1f0fffc000f

def z177 : W := mkw 0x480005d883771c59 0x890000bb106ee38b 0x86c00ff807ff1c7f 0x50d801ff00ffe38f

def z178 : W := mkw 0x010090143f0024ba 0xa020120287e00497 0xd927f0047f10fffa 0xfb24fe008fe21fff

def z179 : W := mkw 0x009dd007680024b0 0x0013ba00ed000496 0xf93ff007f810fffa 0xff27fe00ff021fff

def z180 : W := mkw 0x0000008080230040 0x0000001010046008 0x20d8038380ef0005 0x041b0070701de000

def z181 : W := mkw 0x085f6fe800161800 0x010bedfd0002c300 0x7e7ffff8001f1c03 0x4fcfffff0003e380

def z182 : W := mkw 0x1f7f6ff816dedb00 0x03efedff02dbdb60 0x7efffff807ffff87 0xefdfffff00fffff0

def z183 : W := mkw 0x080005d883730849 0x810000bb106e6109 0xe7f80fff87ff007f 0x1cff01fff0ffe00f

def z184 : W := mkw 0x00022c281d106928 0x2000458503a20d25 0xdf27fc7c7f10fffa 0xfbe4ff8f8fe21fff

def z185 : W := mkw 0x080905c881371848 0x010120b91026e309 0xe7f98fff87ff1c7f 0x5cff31fff0ffe38f

def z186 : W := mkw 0x187d6168000c9b00 0x030fac2d00019360 0x7a7ff078001fff83 0xef4ffe0f0003fff0

def z187 : W := mkw 0x3c360e8addbffb68 0x6786c1d15bb7ff6d 0xf5fe0f87ffffffff 0xfebfc1f0ffffffff

def z188 : W := mkw 0xa3f67a227c88a2a0 0x147ecf444f911454 0x180670007800e380 0xa300ce000f001c70

def z189 : W := mkw 0x480085dd83730c59 0x890010bbb06e618b 0x87800fff87e0007c 0x10f001fff0fc000f

def z190 : W := mkw 0x0000000800000d92 0x80000001000001b2 0x0000000000001f80 0x60000000000003f0

def z191 : W := mkw 0x4000841d83710c59 0x88001083b06e218b 0xc7a18c7f87f01c7e 0x58f4318ff0fe038f

def z192 : W := mkw 0x4bc9f17d22441c11 0x89793e2fa4488382 0x0a01f07800001c00 0x41403e0f00000380

def z193 : W := mkw 0x1c4003c000020000 0x0388007800004000 0x0000038000000000 0x0000007000000000

def z194 : W := mkw 0x007f6b60000c9200 0x000fed6c00019240 0x7e7ffff8001fff83 0xefcfffff0003fff0

def z195 : W := mkw 0x005feb7502400000 0x000bfd6ea0480000 0x7fbfffff87e00004 0x0ff7fffff0fc0000

def z196 : W := mkw 0x03d67a2274800000 0x007acf444e900000 0x7dbe7f87ffe00004 0x0fb7cff0fffc0000

def z197 : W := mkw 0x01023c383f1069aa 0xa020478707e20d35 0x1e067c787f00e380 0xa3c0cf8f0fe01c70

def z198 : W := mkw 0xe03d4000880db6f0 0x1c07a8001101b6de 0xf87ff000001ffffb 0xff0ffe000003ffff

def z199 : W := mkw 0x14766ea0001ac300 0x028ecdd400035860 0x7c7e7f80001fe383 0xaf8fcff00003fc70

def z200 : W := mkw 0x1c7f4fc0001ed200 0x038fe9f80003da40 0x747e0f80001fe003 0x8e8fc1f00003fc00

def z201 : W := mkw 0x0400028000a20000 0x4080005000144000 0x0080038000e00004 0x00100070001c0000

def z202 : W := mkw 0x0100b43c2b106dba 0xa020168785620db7 0x8a01f0780010fffa 0xf1403e0f00021fff

def z203 : W := mkw 0x0340217002400000 0x0068042e00480000 0x0200007800000000 0x0040000f00000000

def z204 : W := mkw 0xe88995dfeb773cf9 0x9d1132bbfd6ee79f 0xe7f98fffffff1c7f 0x5cff31ffffffe38f

def z205 : W := mkw 0x04020e8095b34048 0x608041d012b66809 0xe5f80f8787ff007f 0x1cbf01f0f0ffe00f

def z206 : W := mkw 0x24340282ddaba068 0x648680505bb5740d 0xa1d80387ffef007d 0x143b0070fffde00f

def z207 : W := mkw 0x0000048081330048 0x0000009010266009 0x80400000001f007b 0x100800000003e00f

def z208 : W := mkw 0x0000940c29106dba 0xa000128185220db7 0xd927f0047810fffa 0xfb24fe008f021fff

def z209 : W := mkw 0x1576fe3c3f18efba 0xa2aedfc787e31df7 0xdf27fc7c7f10fffa 0xfbe4ff8f8fe21fff

def z210 : W := mkw 0x00020c809d336068 0x2000419013a66c0d 0xf5fe0f87ffffe07f 0x9ebfc1f0fffffc0f

def z211 : W := mkw 0xebffffffffffbef9 0x9d7ffffffffff7df 0xffffffffffffffff 0xffffffffffffffff

def z212 : W := mkw 0x6c360e8addbffc79 0xed86c1d15bb7ff8f 0xf5fe0f87fffffc7f 0xdebfc1f0ffffff8f

def z213 : W := mkw 0x04360e80813bc048 0x0086c1d010277809 0xf5fe0f8787ffe07f 0x9ebfc1f0f0fffc0f

def z214 : W := mkw 0x00566a2000000000 0x000acd4400000000 0x1806700000000000 0x0300ce0000000000

def z215 : W := mkw 0x0380100274800000 0x007002004e900000 0x0000000078000000 0x000000000f000000

def z216 : W := mkw 0x01023c283d106dba 0xa020478507a20db7 0x980670007810fffa 0xf300ce000f021fff

def z217 : W := mkw 0x24200480893be068 0x6484009011277c0d 0xe5f80f8787ffe07f 0x9cbf01f0f0fffc0f

def z218 : W := mkw 0x4800849c83371c59 0x890010939066e38b 0xc7618c7c071f1c7b 0x58ec318f80e3e38f

def z219 : W := mkw 0x00020c0015104008 0x2000418002a20801 0x04000c0007000000 0x0080018000e00000

def z220 : W := mkw 0x3d7ffffeffbffffa 0xe7afffffdff7ffff 0xffffffffffffffff 0xffffffffffffffff

def z221 : W := mkw 0x1c5f6fe800124900 0x038bedfd00024920 0x7e3ffff800000000 0x0fc7ffff00000000

def z222 : W := mkw 0xc3dffb7776c41690 0x187bff6eeed882d2 0x7fbfffffffe01f84 0x6ff7fffffffc03f0

def z223 : W := mkw 0xe3809017fec124f0 0x1c701202ffd8249e 0x81800007ffe0007c 0x10300000fffc000f

def z224 : W := mkw 0x00160a0254800000 0x0002c1404a900000 0x1006000078000000 0x0200c0000f000000

def z225 : W := mkw 0x0014020240800000 0x0002804048100000 0x2098038380e00004 0x04130070701c0000

def z226 : W := mkw 0x4000801502400411 0x88001002a0480082 0x0000000000000000 0x0000000000000000

def z227 : W := mkw 0x20340002c809a060 0x040680005901340c 0xf17e0007f81fe07b 0x9e2fc000ff03fc0f

def z228 : W := mkw 0xe4bfde87fdbff6f8 0x7c97fbd0ffb7fedf 0xfdffff87ffffffff 0xffbffff0ffffffff

def z229 : W := mkw 0xe0fffb67e80db6f0 0x1c1fff6cfd01b6de 0xff7ffffff81ffffb 0xffefffffff03ffff

def z230 : W := mkw 0x5c7fefed801fdf50 0x0b8ffdfdb003fbea 0xff7fffff801ffffb 0xffeffffff003ffff

def z231 : W := mkw 0xe8bd41c3c06f9241 0x1d17a838780df248 0x20d8038380ef0005 0x041b0070701de000

def z232 : W := mkw 0x0000040009106028 0x2000008001220c05 0x800000000010e07a 0x9000000000021c0f

def z233 : W := mkw 0x03dffb7f76c00d92 0x807bff6feed801b2 0x7fbfffffffe01f84 0x6ff7fffffffc03f0

def z234 : W := mkw 0x3ffffffffffffb68 0x67ffffffffffff6d 0xffffffffffffffff 0xffffffffffffffff

def z235 : W := mkw 0x1c766ea8001edb00 0x038ecdd50003db60 0x18467000001fff83 0xe308ce000003fff0

def z236 : W := mkw 0x1c422fe800124900 0x038845fd00024920 0x06000ff800000000 0x00c001ff00000000

def z237 : W := mkw 0xc089400100041200 0x1811280020008240 0x0000000000000000 0x0000000000000000

def z238 : W := mkw 0x489dd5dfe3771c59 0x8913babbfc6ee38b 0xffffffffffff1c7f 0x5fffffffffffe38f

def z239 : W := mkw 0x043f4e80001ed200 0x0087e9d00003da40 0x7c7fff80001fff83 0xef8ffff00003fff0

def z240 : W := mkw 0x0000000254800000 0x000000004a900000 0x01800007ffe00004 0x00300000fffc0000

def z241 : W := mkw 0x25363ea2fdbbe1ea 0x64a6c7d45fb77c3d 0xfdfe7f87ffffe3ff 0xbfbfcff0fffffc7f

def z242 : W := mkw 0x1bc9f17d22441b00 0x03793e2fa4488360 0x0a01f07800001f80 0x61403e0f000003f0

def z243 : W := mkw 0x27fffff7fffbe068 0x64fffffeffff7c0d 0xffffffffffffe07f 0x9ffffffffffffc0f

def z244 : W := mkw 0x1bdffb7f76c41b00 0x037bff6feed88360 0x7fbfffffffe01f84 0x6ff7fffffffc03f0

def z245 : W := mkw 0x03969a1776c00000 0x0072d342eed80000 0x75be0f87ffe00004 0x0eb7c1f0fffc0000

def z246 : W := mkw 0x0100b43c23100d9a 0x80201687846201b3 0xcf21fc7c07101ffa 0x79e43f8f80e203ff

def z247 : W := mkw 0x15767a203c08e3a2 0x22aecf4407811c74 0x180670007800e380 0xa300ce000f001c70

def z248 : W := mkw 0x03df6b7356c00000 0x007bed6e6ad80000 0x26980ffb87e00004 0x04d301ff70fc0000

def z249 : W := mkw 0x0102283016000000 0x0020450602c00000 0x06000c7807000000 0x00c0018f00e00000

def z250 : W := mkw 0xe0800003c0010040 0x1c10000078002008 0x0000000380000000 0x0000000070000000

def z251 : W := mkw 0x00bdd007600c9200 0x0017ba00ec019240 0x797ff007f81fff83 0xef2ffe00ff03fff0

def z252 : W := mkw 0x0034400000088200 0x0006880000011040 0x180670000000e380 0xa300ce0000001c70

def z253 : W := mkw 0x4000800580010450 0x08001000b000208a 0x8100000780000078 0x10200000f000000f

def z254 : W := mkw 0xc000000000041690 0x18000000000082d2 0x0000000000001f80 0x60000000000003f0

def z255 : W := mkw 0xc889d15d22441e91 0x99113a2ba44883d2 0x0a01f07800001f80 0x61403e0f000003f0

def z256 : W := mkw 0x24200488893bedfa 0xe484009111277dbf 0x80400000001ffffb 0xf00800000003ffff

def z257 : W := mkw 0x480901c180671041 0x09012038300ce208 0x20d8038380ef0005 0x041b0070701de000

def z258 : W := mkw 0x083d45c8001e9a00 0x0107a8b90003d340 0x7e7ffff8001fff83 0xefcfffff0003fff0

def z259 : W := mkw 0x009dd00760000000 0x0013ba00ec000000 0x793ff007f8000000 0x0f27fe00ff000000

def z260 : W := mkw 0x04360e8015bac008 0x6086c1d002b75801 0x74fe0f8007ffe007 0x8e9fc1f000fffc00

def z261 : W := mkw 0xc089d00520041690 0x18113a00a40082d2 0x0801f00000001f80 0x61003e00000003f0

def z262 : W := mkw 0x0000941c2b102cb8 0x8000128385620597 0xdf27fc7c7f10fffa 0xfbe4ff8f8fe21fff

def z263 : W := mkw 0x0102bc343f106028 0x2020578687e20c05 0xdf27fc7c7f10e07a 0x9be4ff8f8fe21c0f

def z264 : W := mkw 0x03cbfb7536c00000 0x00797f6ea6d80000 0x0e81fff807e00004 0x01d03fff00fc0000

def z265 : W := mkw 0xc889d5dda3771ed9 0x99113abbb46ee3db 0xeff9ffff87ff1fff 0x7dff3ffff0ffe3ff

def z266 : W := mkw 0x643f8e87ddbff478 0x6c87f1d0fbb7fe8f 0xf5ff8f87fffffc7f 0xdebff1f0ffffff8f

def z267 : W := mkw 0x0102b8343e0024b0 0x0020570687c00496 0xdf27fc7c7f10fffa 0xfbe4ff8f8fe21fff

def z268 : W := mkw 0x7c7fefffdfffff79 0xef8ffdfffbffffef 0xffffffffffffffff 0xffffffffffffffff

def z269 : W := mkw 0x4809014100441001 0x0901202820088200 0x0000000000000000 0x0000000000000000

def z270 : W := mkw 0x01023c283c1069a2 0x2020478507820d34 0x5e27fc787810ff82 0xebc4ff8f0f021ff0

def z271 : W := mkw 0x04020e8015b24008 0x608041d002b64801 0x04800f8007e00004 0x009001f000fc0000

def z272 : W := mkw 0x03d6fe3e7f906dba 0xa07adfc7cff20db7 0xdf27fc7c7f10fffa 0xfbe4ff8f8fe21fff

def z273 : W := mkw 0xfcff6febc01fdb40 0x1f9fedfd7803fb68 0x7e7ffffb801fff83 0xefcfffff7003fff0

def z274 : W := mkw 0x0009815502400000 0x0001302aa0480000 0x0201807800000000 0x0040300f00000000

def z275 : W := mkw 0x1d42bffc3f126dba 0xa3a857ff87e24db7 0xdf27fffc7f10fffa 0xfbe4ffff8fe21fff

def z276 : W := mkw 0x03dffb777fc024ba 0xa07bff6eeff80497 0xffbfffffffe0007c 0x1ff7fffffffc000f

def z277 : W := mkw 0x0000040001100008 0x0000008000220001 0xc5200c040710007a 0x18a4018080e2000f

def z278 : W := mkw 0xe0a9d005a80db6f0 0x1c153a00b501b6de 0x8841f000001ffffb 0xf1083e000003ffff

def z279 : W := mkw 0xfcffffefe81ffff0 0x1f9ffffdfd03fffe 0xff7ffffff81ffffb 0xffefffffff03ffff

def z280 : W := mkw 0xe0bdd017eb6db6f9 0x9c17ba02fd6db6df 0xf9fff007ffffffff 0xff3ffe00ffffffff

def z281 : W := mkw 0x5c4baffd83775d59 0x8b8975ffb06eebab 0xe7f98fff87ff1c7f 0x5cff31fff0ffe38f

def z282 : W := mkw 0xe0bdd487e93fb6f8 0x1c17ba90fd27f6df 0xfdffff87ffffffff 0xffbffff0ffffffff

def z283 : W := mkw 0x147f6b600008c300 0x028fed6c00011860 0x7e3ffff80000e380 0xafc7ffff00001c70

def z284 : W := mkw 0x203d4002c80db260 0x0407a8005901b64c 0xf97ff007f81ffffb 0xff2ffe00ff03ffff

def z285 : W := mkw 0x20340002dda9a068 0x640680005bb5340d 0xf1fe0007ffffe07f 0x9e3fc000fffffc0f

def z286 : W := mkw 0x0009014100400000 0x0001202820080000 0x2098038380e00004 0x04130070701c0000

def z287 : W := mkw 0x02df4b4354c00000 0x005be9686a980000 0x75be0f87ffe00004 0x0eb7c1f0fffc0000

def z288 : W := mkw 0x1c200488091effba 0xa38400910123dff7 0x80400000001ffffb 0xf00800000003ffff

def z289 : W := mkw 0xfdffffffff1ffffa 0xbfbfffffffe3ffff 0xff7fffffff1ffffb 0xffefffffffe3ffff

def z290 : W := mkw 0xe9bffdffff7ffffb 0xbd37ffbfffefffff 0xffffffffffffffff 0xffffffffffffffff

def z291 : W := mkw 0x27f67a227c88e020 0x64fecf444f911c04 0x180670007800e000 0x8300ce000f001c00

def z292 : W := mkw 0x0000048000120000 0x0000009000024000 0x64780f80001f0003 0x0c8f01f00003e000

def z293 : W := mkw 0x03fffb7776cc9200 0x007fff6eeed99240 0x7fffffffffffff87 0xeffffffffffffff0

def z294 : W := mkw 0x1c7f6fe815bedb08 0x638fedfd02b7db61 0x7efffff807ffff87 0xefdfffff00fffff0

def z295 : W := mkw 0x1c422fe800124900 0x038845fd00024920 0x5e27fff80010ff82 0xebc4ffff00021ff0

def z296 : W := mkw 0xe0000000880124f0 0x1c0000001100249e 0x8000000000000078 0x100000000000000f

def z297 : W := mkw 0x1040602000000300 0x02080c0400000060 0x0800700000000380 0x21000e0000000070

def z298 : W := mkw 0x03c9f17522400000 0x00793e2ea4480000 0x6fb9ffff87e00004 0x0df73ffff0fc0000

def z299 : W := mkw 0x1849414000041200 0x0309282800008240 0x0000000000000000 0x0000000000000000

def z300 : W := mkw 0x0342bf7c3fd06dba 0xa06857ef87fa0db7 0xdfa7fffc7ff0fffe 0xfbf4ffff8ffe1fff

def z301 : W := mkw 0x1c222ca8001edb00 0x038445950003db60 0x5e67fc78001fff83 0xebccff8f0003fff0

def z302 : W := mkw 0x03dfff7f7fd06dba 0xa07bffefeffa0db7 0xffbffffffff0fffe 0xfff7fffffffe1fff

def z303 : W := mkw 0x17f67a227488c300 0x02fecf444e911860 0x180670007800e380 0xa300ce000f001c70

def z304 : W := mkw 0x1ffffbf776ce9200 0x03ffff7eeed9d240 0x7fffffffffef0005 0x0ffffffffffde000

def z305 : W := mkw 0x04020e801db26028 0x608041d003b64c05 0xd5a60f847ff0e07e 0x9ab4c1f08ffe1c0f

def z306 : W := mkw 0x683d85dfcb7fbc79 0x8d07b0bbf96ff78f 0xf7ff8ffffffffc7f 0xdefff1ffffffff8f

def z307 : W := mkw 0x1c4b2fe800165900 0x038965fd0002cb20 0x66798ff8001f1c03 0x4ccf31ff0003e380

def z308 : W := mkw 0x27f67ea2fdbbe068 0x64fecfd45fb77c0d 0xfdfe7f87ffffe07f 0x9fbfcff0fffffc0f

def z309 : W := mkw 0x03dffb7776c00000 0x007bff6eeed80000 0x1a07f07878000000 0x0340fe0f0f000000

def z310 : W := mkw 0x009d400340000000 0x0013a80068000000 0x2018000380000000 0x0403000070000000

def z311 : W := mkw 0x0000900420000490 0x0000120084000092 0x0801f00000001f80 0x61003e00000003f0

def z312 : W := mkw 0x200000025c802020 0x640000004b900404 0x0000000078000000 0x000000000f000000

def z313 : W := mkw 0xe4200480893ff6f8 0x7c8400901127fedf 0x80400000001ffffb 0xf00800000003ffff

def z314 : W := mkw 0x1c7d47c8001edb00 0x038fa8f90003db60 0x20580380001fff83 0xe40b00700003fff0

def z315 : W := mkw 0x0000849c83330c58 0x800010939066618b 0xe7f98fff87ff1c7f 0x5cff31fff0ffe38f

def z316 : W := mkw 0x0bdfffff76d61800 0x017bffffeedac300 0x7fffffffffff1c07 0x4fffffffffffe380

def z317 : W := mkw 0x4809815d83651c59 0x8901302bb06ca38b 0x8381807f87e01c7c 0x5070300ff0fc038f

def z318 : W := mkw 0xc080900520000490 0x18101200a4000092 0x0000000000000000 0x0000000000000000

def z319 : W := mkw 0x1c7f6b68000cdb00 0x038fed6d00019b60 0x1a07f0780000ff80 0xe340fe0f00001ff0

def z320 : W := mkw 0x3c7f6feac81ffb60 0x078fedfd5903ff6c 0xff7ffffff81ffffb 0xffefffffff03ffff

def z321 : W := mkw 0x1eff6feb40dedb00 0x03dfedfd681bdb60 0x7efffffb80ffff87 0xefdfffff701ffff0

def z322 : W := mkw 0x04160e8255b24008 0x6082c1d04ab64801 0x75be0f87ffe00004 0x0eb7c1f0fffc0000

def z323 : W := mkw 0x3c200488893ffb68 0x678400911127ff6d 0x80400000001ffffb 0xf00800000003ffff

def z324 : W := mkw 0x2434020240888000 0x4486804048111000 0x0000000000000000 0x0000000000000000

def z325 : W := mkw 0x6ffffffffffffc79 0xedffffffffffff8f 0xfffffffffffffc7f 0xdfffffffffffff8f

def z326 : W := mkw 0x0034000000088000 0x0006800000011000 0x707e0000001fe003 0x8e0fc0000003fc00

def z327 : W := mkw 0x005f6b6254800000 0x000bed6c4a900000 0x7fbfffffffe00004 0x0ff7fffffffc0000

def z328 : W := mkw 0x034bab7516c00000 0x0069756ea2d80000 0x67b98fff87e00004 0x0cf731fff0fc0000

def z329 : W := mkw 0x490995ddbf773cfb 0xa92132bbb7eee79f 0xe7f98fffffff1c7f 0x5cff31ffffffe38f

def z330 : W := mkw 0xe0b4d007e809a6f0 0x1c169a00fd0134de 0x99067007f800e3f8 0xb320ce00ff001c7f

def z331 : W := mkw 0x403dc005800d9650 0x0807b800b001b2ca 0xf97ff007801ffffb 0xff2ffe00f003ffff

def z332 : W := mkw 0x480905c981771c59 0x890120b9302ee38b 0xa0d8038380ff1c7f 0x541b0070701fe38f

def z333 : W := mkw 0x0080900760000000 0x00101200ec000000 0x01000007f8000000 0x00200000ff000000

def z334 : W := mkw 0x01022c381f106dba 0xa020458703e20db7 0x86000c780710fffa 0xf0c0018f00e21fff

def z335 : W := mkw 0x2136bc3eff19edfa 0xa426d787dfe33dbf 0xff7ffc7fff1ffffb 0xffefff8fffe3ffff

def z336 : W := mkw 0xe0bdd007e00d9240 0x1c17ba00fc01b248 0x797ff007f80f0001 0x0f2ffe00ff01e000

def z337 : W := mkw 0x0100901422000492 0x8020120284400092 0x0000000000000000 0x0000000000000000

def z338 : W := mkw 0x1d7f6ff8171edb0a 0xa3afedff02e3db61 0x7e7ffff8071fff83 0xefcfffff00e3fff0

def z339 : W := mkw 0x24368e9edfbbec78 0xe486d1d3dbf77d8f 0xf7ff8ffffffffc7f 0xdefff1ffffffff8f

def z340 : W := mkw 0x41009015bf6124fb 0xa8201202b7ec249f 0x81800007ffe0007c 0x10300000fffc000f

def z341 : W := mkw 0x090bbdfc3f167dba 0xa12177bf87e2cfb7 0xff7ffffc7f1ffffb 0xffefffff8fe3ffff

def z342 : W := mkw 0xa0bd5002680cb2a0 0x1417aa004d019654 0x787ff000781fff83 0xef0ffe000f03fff0

def z343 : W := mkw 0x21009016ffa124fa 0xe4201202dff4249f 0x81800007ffe0007c 0x10300000fffc000f

def z344 : W := mkw 0x1c766fe8001acb00 0x038ecdfd00035960 0x1e067ff80000e380 0xa3c0cfff00001c70

def z345 : W := mkw 0xe1bdf03fea0dbff2 0x9c37be07fd41b7fe 0xfb7ff07ff81ffffb 0xff6ffe0fff03ffff

def z346 : W := mkw 0xfffffffffedffff0 0x1fffffffffdbfffe 0xffffffffffffffff 0xffffffffffffffff

def z347 : W := mkw 0x047f6fe0001ac000 0x008fedfc00035800 0x7e7ffff8001fe003 0x8fcfffff0003fc00

def z348 : W := mkw 0xe0bdd157ea4db6f0 0x1c17ba2afd49b6de 0xffffffffffffffff 0xffffffffffffffff

def z349 : W := mkw 0x5c7f6fe9807fdb41 0x0b8fedfd300ffb68 0x7efffffb80ffff87 0xefdfffff701ffff0

def z350 : W := mkw 0x1c360e88001edb00 0x0386c1d10003db60 0x747e0f80001fff83 0xee8fc1f00003fff0

def z351 : W := mkw 0x1efd43c340ce9200 0x03dfa8786819d240 0x20d8038380ef0005 0x041b0070701de000

def z352 : W := mkw 0x4c0b8fdd97f75c59 0xe98171fbb2feeb8b 0xe7f98fff87ff1c7f 0x5cff31fff0ffe38f

def z353 : W := mkw 0xe2fdd347e8cdb6f0 0x1c5fba68fd19b6de 0xf9fff387f8ffffff 0xff3ffe70ff1fffff

def z354 : W := mkw 0x1d7ffffc221edf92 0x83afffff8443dbf2 0x7e7ffff8001fff83 0xefcfffff0003fff0

def z355 : W := mkw 0x4809848d81371c59 0x89013091b026e38b 0xe1798007801f1c7b 0x5c2f3000f003e38f

def z356 : W := mkw 0x010bb97536400000 0x0021772ea6c80000 0x7fbfffffffe00004 0x0ff7fffffffc0000

def z357 : W := mkw 0x24340482c93be068 0x6486809059277c0d 0xf17e0007f81fe07b 0x9e2fc000ff03fc0f

def z358 : W := mkw 0x0000000081210048 0x0000000010242009 0x8180000787e0007c 0x10300000f0fc000f

def z359 : W := mkw 0x5ffffffff7ffdf59 0x8bfffffffefffbeb 0xffffffffffffffff 0xffffffffffffffff

def z360 : W := mkw 0x1c2905c8001edb00 0x038520b90003db60 0x66798ff8001fff83 0xeccf31ff0003fff0

def z361 : W := mkw 0x5849e5fd83771f59 0x8b093cbfb06ee3eb 0xeff9ffff87ff1fff 0x7dff3ffff0ffe3ff

def z362 : W := mkw 0x4009801583651459 0x88013002b06ca28b 0xe1f9800787ff1c7f 0x5c3f3000f0ffe38f

def z363 : W := mkw 0x0502bebc3fb26dba 0xe0a057d787f64db7 0xdfa7fffc7ff0fffe 0xfbf4ffff8ffe1fff

def z364 : W := mkw 0x1c7d43c0000e9200 0x038fa8780001d240 0x787ff380001fff83 0xef0ffe700003fff0

def z365 : W := mkw 0x0102b83c3e006db2 0xa020570787c00db6 0x1a07f0787800ff80 0xe340fe0f0f001ff0

def z366 : W := mkw 0x0000041803100808 0x8000008300620101 0x06000c7807000000 0x00c0018f00e00000

def z367 : W := mkw 0x2000000089212068 0x640000001124240d 0x8000000000000078 0x100000000000000f

def z368 : W := mkw 0x001f8b5756c00000 0x0003f16aead80000 0x77bf8fffffe00004 0x0ef7f1fffffc0000

def z369 : W := mkw 0x0000801403000418 0x8000100280600083 0x8100000407000078 0x1020000080e0000f

def z370 : W := mkw 0x20360c02dd19e068 0x2406c1805ba33c0d 0xf57e0c07ff1fe07b 0x9eafc180ffe3fc0f

def z371 : W := mkw 0x23fffb77fec9a060 0x047fff6effd9340c 0xffffffffffffe07f 0x9ffffffffffffc0f

def z372 : W := mkw 0x0100b03c2a002db2 0x80201607854005b6 0xdb27f07c7810fffa 0xfb64fe0f8f021fff

def z373 : W := mkw 0x184b6d6800145b00 0x03096dad00028b60 0x5e27fc780010ff82 0xebc4ff8f00021ff0

def z374 : W := mkw 0x000985d583730048 0x000130bab06e6009 0xe7f98fff87ff007f 0x1cff31fff0ffe00f

def z375 : W := mkw 0x1949f17c22041f92 0x83293e2f844083f2 0x0a01f07800001f80 0x61403e0f000003f0

def z376 : W := mkw 0x4809815d82451c51 0x8901302bb048a38a 0xe379807f801f1c7b 0x5c6f300ff003e38f

def z377 : W := mkw 0x0102282014004102 0x2020450402800820 0x0000000000000000 0x0000000000000000

def z378 : W := mkw 0x03ddd35776c00000 0x007bba6aeed80000 0x21980387ffe00004 0x04330070fffc0000

def z379 : W := mkw 0x4800849d83771c59 0x89001093b06ee38b 0x81c0000787ff1c7f 0x50380000f0ffe38f

def z380 : W := mkw 0x03562b7256c00000 0x006ac56e4ad80000 0x77be0fffffe00004 0x0ef7c1fffffc0000

def z381 : W := mkw 0x1c7feffc031edf18 0x838ffdff8063dbe3 0xff7ffffc071ffffb 0xffefffff80e3ffff

def z382 : W := mkw 0x000208001c006020 0x2000410003800c04 0x100600007800e000 0x8200c0000f001c00

def z383 : W := mkw 0x480905d983771849 0x890120bb306ee309 0x26d80ffb87ef0005 0x04db01ff70fde000

def z384 : W := mkw 0x4b8995dff7f71c59 0x897132bbfefee38b 0xe7f98fffffff1c7f 0x5cff31ffffffe38f

def z385 : W := mkw 0x2536be3e7f98edba 0xe4a6d7c7cff31db7 0xdf27fc7c7f10fffa 0xfbe4ff8f8fe21fff

def z386 : W := mkw 0x26ff4fc3ddfbe068 0x64dfe9f87bbf7c0d 0xf5fe0f87ffffe07f 0x9ebfc1f0fffffc0f

def z387 : W := mkw 0x03dfff777fd06028 0x207bffeeeffa0c05 0xffbffffffff0e07e 0x9ff7fffffffe1c0f

def z388 : W := mkw 0xc189f03d22041f92 0x98313e07a44083f2 0x0a01f07800001f80 0x61403e0f000003f0

def z389 : W := mkw 0x04340280000a8000 0x0086805000015000 0x20580380000f0001 0x040b00700001e000

def z390 : W := mkw 0x1c7f6be0000ed300 0x038fed7c0001da60 0x385e7380000fe381 0xa70bce700001fc70

def z391 : W := mkw 0x1d22bcbc3f1effba 0xa3a4579787e3dff7 0xdf67fc7c7f1ffffb 0xfbecff8f8fe3ffff

def z392 : W := mkw 0x0b422ff817f20809 0x816845ff02fe4101 0x06800ff807e00004 0x00d001ff00fc0000

def z393 : W := mkw 0x0102b83c36000d92 0x8020570786c001b2 0x5f27fc7c7f001f80 0x6be4ff8f8fe003f0

def z394 : W := mkw 0x5c7d43c1806f9241 0x0b8fa878300df248 0x20d8038380ef0005 0x041b0070701de000

def z395 : W := mkw 0x038090177fc024ba 0xa0701202eff80497 0x81800007ffe0007c 0x10300000fffc000f

def z396 : W := mkw 0x5c7dc7dd837f9e59 0x8b8fb8fbb06ff3cb 0xe7f98fff87ff1c7f 0x5cff31fff0ffe38f

def z397 : W := mkw 0x0800048801320809 0x8100009100264101 0x0000000000000000 0x0000000000000000

def z398 : W := mkw 0x080905d803761809 0x810120bb006ec301 0x66f98ff807ff1c07 0x4cdf31ff00ffe380

def z399 : W := mkw 0x1c7f6be0000e9200 0x038fed7c0001d240 0x7e7ffff8000f0001 0x0fcfffff0001e000

def z400 : W := mkw 0x0116be3e7f906dba 0xa022d7c7cff20db7 0xffbffffffff0fffe 0xfff7fffffffe1fff

def z401 : W := mkw 0x490bbd7d3f547dbb 0xa92177afa7ea8fb7 0xdf27fc7c7f10fffa 0xfbe4ff8f8fe21fff

def z402 : W := mkw 0x1f422ff816d24900 0x03e845ff02da4920 0x06800ff807e00004 0x00d001ff00fc0000

def z403 : W := mkw 0x24360a025c88e020 0x6486c1404b911c04 0x75be0f87ffe0e004 0x8eb7c1f0fffc1c00

def z404 : W := mkw 0xfcfd43c3c00f9240 0x1f9fa8787801f248 0x20580383800f0001 0x040b00707001e000

def z405 : W := mkw 0x0382bc3f7fd06dba 0xa0705787effa0db7 0xdfa7fc7ffff0fffe 0xfbf4ff8ffffe1fff

def z406 : W := mkw 0x4bc9f5fda3771c59 0x89793ebfb46ee38b 0xeff9ffff87ff1c7f 0x5dff3ffff0ffe38f

def z407 : W := mkw 0x242000000808e020 0x6484000001011c04 0x000000000000e000 0x8000000000001c00

def z408 : W := mkw 0x1c622fe8001edb00 0x038c45fd0003db60 0x06400ff8001fff83 0xe0c801ff0003fff0

def z409 : W := mkw 0x0102bc3c22104d92 0x80205787844209b2 0x5e27fc780010ff82 0xebc4ff8f00021ff0

def z410 : W := mkw 0x6c200488893ffc79 0xed8400911127ff8f 0x80400000001ffc7b 0xd00800000003ff8f

def z411 : W := mkw 0x02d4420240800000 0x005a884048100000 0x0000000000000000 0x0000000000000000

def z412 : W := mkw 0x00160a0000000000 0x0002c14000000000 0x743e0f8000000000 0x0e87c1f000000000

def z413 : W := mkw 0x4000000080051450 0x080000001000a28a 0x80400000001f1c7b 0x500800000003e38f

def z414 : W := mkw 0xdcffffed201edf90 0x1b9ffffda403dbf2 0x7e7ffff8001fff83 0xefcfffff0003fff0

def z415 : W := mkw 0x0000801402000000 0x0000100280400000 0x47218c7c07000000 0x08e4318f80e00000

def z416 : W := mkw 0x0009800500000000 0x00013000a0000000 0x6139800780000000 0x0c273000f0000000

def z417 : W := mkw 0x27762ff2dffbe068 0x64eec5fe5bff7c0d 0xf7fe0fffffffe07f 0x9effc1fffffffc0f

def z418 : W := mkw 0xe0bdd007e00d96d0 0x1c17ba00fc01b2da 0x2859f003800f1f81 0x650b3e007001e3f0

def z419 : W := mkw 0x0002080014000000 0x0000410002800000 0x55260c047f000000 0x0aa4c1808fe00000

def z420 : W := mkw 0x4809855d03541c19 0x890130aba06a8383 0xc7218c7c07101c7a 0x58e4318f80e2038f

def z421 : W := mkw 0x1800000800041b00 0x0300000100008360 0x0000000000001f80 0x60000000000003f0

def z422 : W := mkw 0x03df7b6274800000 0x007bef6c4e900000 0x7e3ffff878000000 0x0fc7ffff0f000000

def z423 : W := mkw 0x0000000000000000 0x0000000000000000 0x65b80f8787e00004 0x0cb701f0f0fc0000

def z424 : W := mkw 0xe122bc3cbf1dfffa 0xbc24578797e3bfff 0xdf67fc7c7f1ffffb 0xfbecff8f8fe3ffff

def z425 : W := mkw 0x005f6f6800104900 0x000beded00020920 0x7e3ffff80010ff82 0xefc7ffff00021ff0

def z426 : W := mkw 0x480981d582671041 0x0901303ab04ce208 0x67f98fff87ef0005 0x0cff31fff0fde000

def z427 : W := mkw 0x0000800400000410 0x0000100080000082 0xc121800400101c7a 0x582430008002038f

def z428 : W := mkw 0x4809815d02441c11 0x8901302ba0488382 0x67b98fff87e01c04 0x4cf731fff0fc0380

def z429 : W := mkw 0xfc200488881ffff0 0x1f8400911103fffe 0x80400000001ffffb 0xf00800000003ffff

def z430 : W := mkw 0x0240034000c00000 0x0048006800180000 0x0080038000e00004 0x00100070001c0000

def z431 : W := mkw 0x0089d00520000000 0x00113a00a4000000 0x0801f00000000000 0x01003e0000000000

def z432 : W := mkw 0x3c7f6fe8893ffb68 0x678fedfd1127ff6d 0xfe7ffff8001ffffb 0xffcfffff0003ffff

def z433 : W := mkw 0xe3dffb77fec124f0 0x1c7bff6effd8249e 0xffbfffffffe0007c 0x1ff7fffffffc000f

def z434 : W := mkw 0x03d67b7276c00000 0x007acf6e4ed80000 0x1e867ff87fe00004 0x03d0cfff0ffc0000

def z435 : W := mkw 0x2536beb6ffbbe068 0x64a6d7d6dff77c0d 0xffffffffffffe07f 0x9ffffffffffffc0f

def z436 : W := mkw 0x0100941c3f102cba 0xa020128387e20597 0xc7218c7c7f101c7a 0x58e4318f8fe2038f

def z437 : W := mkw 0x480995ddab773cf9 0x890132bbb56ee79f 0xffffffffffffffff 0xffffffffffffffff

def z438 : W := mkw 0x00022c2800104900 0x0000458500020920 0x06000c7800000000 0x00c0018f00000000

def z439 : W := mkw 0x0000000008002020 0x0000000001000404 0xd12600047810e07a 0x9a24c0008f021c0f

def z440 : W := mkw 0xe0bdd41feb1dbef8 0x9c17ba83fd63b7df 0xff7ffc7fff1ffffb 0xffefff8fffe3ffff

def z441 : W := mkw 0x4bdffbf7f6e71041 0x097bff7efedce208 0x7fffffffffef0005 0x0ffffffffffde000

def z442 : W := mkw 0x01029c143f1064ba 0xa020538287e20c97 0xd5260c047f10e07a 0x9aa4c1808fe21c0f

def z443 : W := mkw 0x6c3f0fc3ddfff069 0x6d87e1f87bbffe0d 0xf5fe0f87ffffe07f 0x9ebfc1f0fffffc0f

def z444 : W := mkw 0x0902bdfc3f726dbb 0xa12057bf87ee4db7 0xdfa7fffc7ff0fffe 0xfbf4ffff8ffe1fff

def z445 : W := mkw 0x0382b83776c00000 0x00705706eed80000 0x5fa7fc7fffe00004 0x0bf4ff8ffffc0000

def z446 : W := mkw 0x0000801502400000 0x00001002a0480000 0x0180000787e00004 0x00300000f0fc0000

def z447 : W := mkw 0x07fffff776dac000 0x00fffffeeedb5800 0x7fffffffffffe007 0x8ffffffffffffc00

def z448 : W := mkw 0x0002ac3c03104d18 0x80005587806209a3 0xdf27fc7c0710fffa 0xfbe4ff8f80e21fff

def z449 : W := mkw 0x0102bc3c3f106dba 0xa020578787e20db7 0x87000c7c7f000078 0x10e0018f8fe0000f

def z450 : W := mkw 0xa4b65a027c88e2a0 0x7496cb404f911c54 0x180670007800e380 0xa300ce000f001c70

def z451 : W := mkw 0x3c7f6feac0bfdb40 0x478fedfd5817fb68 0x7efffffb80ffff87 0xefdfffff701ffff0

def z452 : W := mkw 0xe0bfda07fc8db6f0 0x1c17fb40ff91b6de 0xfdffff87ffffffff 0xffbffff0ffffffff

def z453 : W := mkw 0x5d7ffffdbf7ffffb 0xabafffffb7efffff 0xffffffffffffffff 0xffffffffffffffff

def z454 : W := mkw 0x194bfd7c3f147fba 0xa3297faf87e28ff7 0xdf27fc7c7f10fffa 0xfbe4ff8f8fe21fff

def z455 : W := mkw 0xe8bdc5dfc37f9e59 0x9d17b8bbf86ff3cb 0xe7f98fff87ff1c7f 0x5cff31fff0ffe38f

def z456 : W := mkw 0x247f6fe2ddbbe068 0x648fedfc5bb77c0d 0xffffffffffffe07f 0x9ffffffffffffc0f

def z457 : W := mkw 0x4000000081210459 0x880000001024208b 0x8000000000000078 0x100000000000000f

def z458 : W := mkw 0x0009400000041200 0x0001280000008240 0x0801f00000001f80 0x61003e00000003f0

def z459 : W := mkw 0x5c7feffd025edf11 0x8b8ffdffa04bdbe2 0x7e7ffff8001fff83 0xefcfffff0003fff0

def z460 : W := mkw 0xe0bffc2fe81dfff0 0x1c17ff85fd03bffe 0xff7ffc7ff81ffffb 0xffefff8fff03ffff

def z461 : W := mkw 0xf4fffa27e80df7f0 0x1e9fff44fd01befe 0xf97ff007f81ffffb 0xff2ffe00ff03ffff

def z462 : W := mkw 0x24360a02dc89e060 0x6486c1405b913c0c 0xf17e0007f81fe07b 0x9e2fc000ff03fc0f

def z463 : W := mkw 0x24220c809d3be068 0x6484419013a77c0d 0xd5660c047f1fe07b 0x9aacc1808fe3fc0f

def z464 : W := mkw 0xe1bdd017ff0db6fa 0xbc37ba02ffe1b6df 0xf97ff007ff1ffffb 0xff2ffe00ffe3ffff

def z465 : W := mkw 0x010000101700000a 0xa020000202e00001 0x0000000007000000 0x0000000000e00000

def z466 : W := mkw 0x480981dd82671c51 0x8901303bb04ce38a 0x22d983fb80ef1c05 0x445b307f701de380

def z467 : W := mkw 0x0100302020000182 0x0020060404000030 0x0800700000000380 0x21000e0000000070

def z468 : W := mkw 0x64368e97dffbe479 0xec86d1d2fbff7c8f 0xf5fe0f87ffffe07f 0x9ebfc1f0fffffc0f

def z469 : W := mkw 0x00020a0014800000 0x0000414002900000 0x04800f8007e00004 0x009001f000fc0000

def z470 : W := mkw 0x07422ff017f24008 0x60e845fe02fe4801 0x06800ff807e00004 0x00d001ff00fc0000

def z471 : W := mkw 0xe3fdf177ea4db6f0 0x1c7fbe2efd49b6de 0xfb7ff07ff81ffffb 0xff6ffe0fff03ffff

def z472 : W := mkw 0x0c3f0fc8001ed800 0x0187e1f90003db00 0x767f8ff8001ffc03 0xcecff1ff0003ff80

def z473 : W := mkw 0x480badfd83775d59 0x890175bfb06eebab 0xffffffff87ffffff 0xfffffffff0ffffff

def z474 : W := mkw 0x04360e801d1ae028 0x2086c1d003a35c05 0xf57e0f847f1fe07b 0x9eafc1f08fe3fc0f

def z475 : W := mkw 0xe3fffb77f6cd9240 0x1c7fff6efed9b248 0x7fffffffffef0005 0x0ffffffffffde000

def z476 : W := mkw 0x1c7d47c8001e9a00 0x038fa8f90003d340 0x66798ff8001f1c03 0x4ccf31ff0003e380

def z477 : W := mkw 0x03d6fa3676800000 0x007adf46ced00000 0x5f27fc7c7f000000 0x0be4ff8f8fe00000

def z478 : W := mkw 0x0400048001324008 0x6080009000264801 0x0000000000000000 0x0000000000000000

def z479 : W := mkw 0x0000000080010040 0x0000000010002008 0xe1780007801f007b 0x1c2f0000f003e00f

def z480 : W := mkw 0x00001000280020a0 0x0000020005000414 0x180670007800e380 0xa300ce000f001c70

def z481 : W := mkw 0x24360e80893be068 0x6486c1d011277c0d 0xf47e0f80001fe07b 0x9e8fc1f00003fc0f

def z482 : W := mkw 0x4add43c3c0e71041 0x095ba878781ce208 0x20d8038380ef0005 0x041b0070701de000

def z483 : W := mkw 0x1fdfffff76d24900 0x03fbffffeeda4920 0x7fbfffffffe00004 0x0ff7fffffffc0000

def z484 : W := mkw 0xa0b45002e809a2e0 0x14168a005d01345c 0xf97e7007f81fe3fb 0xbf2fce00ff03fc7f

def z485 : W := mkw 0x4addc7dfc3f71c59 0x895bb8fbf87ee38b 0xe7f98fff87ff1c7f 0x5cff31fff0ffe38f

def z486 : W := mkw 0x0000841c0b106dba 0xa000108381620db7 0xc7218c7c0710fffa 0xf8e4318f80e21fff

def z487 : W := mkw 0x20000002c8012060 0x040000005900240c 0x81000007f8000078 0x10200000ff00000f

def z488 : W := mkw 0x000004080110490a 0xa000008100220921 0x0000000000000000 0x0000000000000000

def z489 : W := mkw 0xe0bd4003c80db260 0x1c17a8007901b64c 0xf17e0007f81fe07b 0x9e2fc000ff03fc0f

def z490 : W := mkw 0x0800015802400801 0x8100002b00480100 0x0200007800000000 0x0040000f00000000

def z491 : W := mkw 0xa0bdd0076808a2a0 0x1417ba00ed011454 0x793ff007f800e380 0xaf27fe00ff001c70

def z492 : W := mkw 0xfcfdd3c7e80fb6f0 0x1f9fba78fd01f6de 0xf97ff387f81ffffb 0xff2ffe70ff03ffff

def z493 : W := mkw 0xe8bdd1c7e86fb6f1 0x1d17ba38fd0df6de 0xf9fff387f8ffffff 0xff3ffe70ff1fffff

def z494 : W := mkw 0x00020c081d106dba 0xa000418103a20db7 0xd5260c047f10fffa 0xfaa4c1808fe21fff

def z495 : W := mkw 0x080985dd03720809 0x810130bba06e4101 0x67b98fff87e00004 0x0cf731fff0fc0000

def z496 : W := mkw 0xe8bdd15fea4dbef1 0x9d17ba2bfd49b7de 0xfb7ff07ff81ffffb 0xff6ffe0fff03ffff

def z497 : W := mkw 0x03ddf17762400000 0x007bbe2eec480000 0x7b3ff07ff8000000 0x0f67fe0fff000000

def z498 : W := mkw 0xa0b4d0066808a6b0 0x14169a00cd0114d6 0xd927f0047810fffa 0xfb24fe008f021fff

def z499 : W := mkw 0x20000002c0a10040 0x4400000058142008 0x0080000380e00004 0x00100000701c0000

def z500 : W := mkw 0x0342bb7436c00000 0x0068576e86d80000 0x5fa7fffc7fe00004 0x0bf4ffff8ffc0000

def z501 : W := mkw 0xe0340002c80db6f0 0x1c0680005901b6de 0xf17e0007f81ffffb 0xfe2fc000ff03ffff

def z502 : W := mkw 0x410bbc3dbf157dfa 0xa8217787b7e2afbf 0xff7ffc7fff1ffffb 0xffefff8fffe3ffff

def z503 : W := mkw 0x03cbfd7d3f506dba 0xa0797fafa7ea0db7 0xdf27fc7c7f10fffa 0xfbe4ff8f8fe21fff

def z504 : W := mkw 0x14422a2000004100 0x0288454400000820 0x0000000000000000 0x0000000000000000

def z505 : W := mkw 0xa3fffb777ec8a2a0 0x147fff6eefd91454 0x7fbfffffffe0e384 0xaff7fffffffc1c70

def z506 : W := mkw 0x03c9f17d22400d92 0x80793e2fa44801b2 0x0a01f07800001f80 0x61403e0f000003f0

def z507 : W := mkw 0x0389915776c00000 0x0071322aeed80000 0x67b98fffffe00004 0x0cf731fffffc0000

def z508 : W := mkw 0x1c00048800124900 0x0380009100024920 0x0000000000000000 0x0000000000000000

def z509 : W := mkw 0x4009815582451450 0x0801302ab048a28a 0xe7f98fff87ff1c7f 0x5cff31fff0ffe38f

def z510 : W := mkw 0x0102bc3c3710490a 0xa020578786e20921 0x5f27fc7c7f000000 0x0be4ff8f8fe00000

def z511 : W := mkw 0x1c7f6fe8001edb00 0x038fedfd0003db60 0x26580ff8000f0001 0x04cb01ff0001e000

def z512 : W := mkw 0xe4b69e87fdbbe4f8 0x7c96d3d0ffb77c9f 0xf5fe0f87ffffe07f 0x9ebfc1f0fffffc0f

def z513 : W := mkw 0x6c2985dd8b7ffc79 0xed8530bbb16fff8f 0xe7f98fff87fffc7f 0xdcff31fff0ffff8f

def z514 : W := mkw 0x0000801c02000c10 0x8000100380400182 0x0201807800001c00 0x4040300f00000380

def z515 : W := mkw 0x4c3f8fdd837fdc59 0x8987f1fbb06ffb8b 0xf7ff8fff87fffc7f 0xdefff1fff0ffff8f

def z516 : W := mkw 0x480985dd03761c19 0x890130bba06ec383 0x06818ff807e01c04 0x40d031ff00fc0380

def z517 : W := mkw 0x00160e025d906028 0x2002c1c04bb20c05 0xf5be0f87fff0e07e 0x9eb7c1f0fffe1c0f

def z518 : W := mkw 0xe0bdd40fe91dfffa 0xbc17ba81fd23bfff 0xf97ff007f81ffffb 0xff2ffe00ff03ffff

def z519 : W := mkw 0xe3bdd017fecdb6f0 0x1c77ba02ffd9b6de 0xf9fff007ffffffff 0xff3ffe00ffffffff

def z520 : W := mkw 0xe4360e82ddbff6f8 0x7c86c1d05bb7fedf 0xf5fe0f87ffffffff 0xfebfc1f0ffffffff

def z521 : W := mkw 0x490badfd97775d5b 0xa92175bfb2eeebab 0xe7f98fff87ff1c7f 0x5cff31fff0ffe38f

def z522 : W := mkw 0x0049616000000000 0x00092c2c00000000 0x0a01f07800000000 0x01403e0f00000000

def z523 : W := mkw 0x20360a02dc89a060 0x0406c1405b91340c 0xf5fe0f87ffffe07f 0x9ebfc1f0fffffc0f

def z524 : W := mkw 0xfcffffeffdbffff8 0x7f9ffffdffb7ffff 0xffffffffffffffff 0xffffffffffffffff

def z525 : W := mkw 0x2c3f0fcaddbff868 0x6587e1f95bb7ff0d 0xf7ff8ffffffffc7f 0xdefff1ffffffff8f

def z526 : W := mkw 0x27b69e97fffbe068 0x64f6d3d2ffff7c0d 0xf5fe0f87ffffe07f 0x9ebfc1f0fffffc0f

def z527 : W := mkw 0x202000008809a060 0x040400001101340c 0x80400000001fe07b 0x900800000003fc0f

def z528 : W := mkw 0x0009855d03500c18 0x800130aba06a0183 0xe7b98fff87f01c7e 0x5cf731fff0fe038f

def z529 : W := mkw 0x03dffb777ec061a2 0x207bff6eefd80c34 0x7fbfffffffe0e384 0xaff7fffffffc1c70

def z530 : W := mkw 0xe0200408891dfffa 0xbc0400811123bfff 0x80400000001ffffb 0xf00800000003ffff

def z531 : W := mkw 0x27fffbf7f6eb8040 0x44ffff7efedd7008 0x7fffffffffef0005 0x0ffffffffffde000

def z532 : W := mkw 0x6c3d87dfc3ff9c59 0xcd87b0fbf87ff38b 0xe7f98fff87ff1c7f 0x5cff31fff0ffe38f

def z533 : W := mkw 0x03dffb777ec024b0 0x007bff6eefd80496 0xffbffffffff0fffe 0xfff7fffffffe1fff

def z534 : W := mkw 0x1c7feffd025edb00 0x038ffdffa04bdb60 0x7fffffff87ffff87 0xeffffffff0fffff0

def z535 : W := mkw 0x4bdffffffff77dfb 0xa97bfffffffeefbf 0xffffffffffffffff 0xffffffffffffffff

def z536 : W := mkw 0x0000040801100c18 0x8000008100220183 0x8000000000101c7a 0x500000000002038f

def z537 : W := mkw 0x05022eb817b2490a 0xe0a045d702f64921 0x06800ff807e00004 0x00d001ff00fc0000

def z538 : W := mkw 0x24360a82dcabe060 0x6486c1505b957c0c 0x30de0383f8efe005 0x861bc0707f1dfc00

def z539 : W := mkw 0x3c762feaddbbe968 0x678ec5fd5bb77d2d 0xf7fe0fffffffe07f 0x9effc1fffffffc0f

def z540 : W := mkw 0x03d67a227c8061a2 0x207acf444f900c34 0x180670007800e380 0xa300ce000f001c70

def z541 : W := mkw 0x03422f7817d0490a 0xa06845ef02fa0921 0x06800ff807e00004 0x00d001ff00fc0000

def z542 : W := mkw 0xb4f67a226808e3a0 0x169ecf444d011c74 0x180670007800e380 0xa300ce000f001c70

def z543 : W := mkw 0x009fda0774800000 0x0013fb40ee900000 0x7dbfff87ffe00004 0x0fb7fff0fffc0000

def z544 : W := mkw 0x0280000340c00000 0x0050000068180000 0x0080000380e00004 0x00100000701c0000

def z545 : W := mkw 0xe5bffebfffbffffa 0xfcb7ffd7fff7ffff 0xffffffffffffffff 0xffffffffffffffff

def z546 : W := mkw 0x01022c381710490a 0xa020458702e20921 0x5e27fc780710ff82 0xebc4ff8f00e21ff0

def z547 : W := mkw 0x0809014800041800 0x0101202900008300 0x0201807800001c00 0x4040300f00000380

def z548 : W := mkw 0x20340002c0098040 0x0406800058013008 0x20580003800f0001 0x040b00007001e000

def z549 : W := mkw 0x4800048881371c59 0x890000911026e38b 0xe5f80f8787ff1c7f 0x5cbf01f0f0ffe38f

def z550 : W := mkw 0x24020e82ddb36068 0x648041d05bb66c0d 0x85800f87ffe0007c 0x10b001f0fffc000f

def z551 : W := mkw 0x0536bebc3f1aedba 0xa0a6d7d787e35db7 0xff7ffffc7f1ffffb 0xffefffff8fe3ffff

def z552 : W := mkw 0x480905c980771841 0x090120b9300ee308 0x66f98ffb80ff1c07 0x4cdf31ff701fe380

def z553 : W := mkw 0x03dfff7f77d0490a 0xa07bffefeefa0921 0x7fbfffffffe00004 0x0ff7fffffffc0000

def z554 : W := mkw 0x04020e8000124000 0x008041d000024800 0x04000f8000000000 0x008001f000000000

def z555 : W := mkw 0x142000000008c300 0x0284000000011860 0x000000000000e380 0xa000000000001c70

def z556 : W := mkw 0x603d8007c80db470 0x0c07b000f901b68e 0xf17f8007f81ffc7b 0xde2ff000ff03ff8f

def z557 : W := mkw 0x0102bc3c37100c18 0x8020578786e20183 0xdf27fc7c7f101c7a 0x5be4ff8f8fe2038f

def z558 : W := mkw 0xfcffffffeb7ffff9 0x9f9ffffffd6fffff 0xffffffffffffffff 0xffffffffffffffff

def z559 : W := mkw 0x03dfff7f77d00c18 0x807bffefeefa0183 0xffbffffffff01c7e 0x5ff7fffffffe038f

def z560 : W := mkw 0x03c0702020000000 0x00780e0404000000 0x0800700000000000 0x01000e0000000000

def z561 : W := mkw 0x24bfde87fdbbe068 0x6497fbd0ffb77c0d 0xfdffff87ffffe07f 0x9fbffff0fffffc0f

def z562 : W := mkw 0xe1bff837fe0db6f0 0x1c37ff06ffc1b6de 0xff7ffc7fff1ffffb 0xffefff8fffe3ffff

def z563 : W := mkw 0xa0801002680020a0 0x141002004d000414 0x0000000078000000 0x000000000f000000

def z564 : W := mkw 0x03c9f17776c00000 0x00793e2eeed80000 0x0b81f07fffe00004 0x01703e0ffffc0000

def z565 : W := mkw 0x480985dd02561c11 0x890130bba04ac382 0x66798ff8001f1c03 0x4ccf31ff0003e380

def z566 : W := mkw 0xe0bd4003c80db6f0 0x1c17a8007901b6de 0xa0580003801ffffb 0xf40b00007003ffff

def z567 : W := mkw 0x00000000090024ba 0xa000000001200497 0x8000000000000078 0x100000000000000f

def z568 : W := mkw 0x4009848581371458 0x08013090b026e28b 0xe5f98f8787ff1c7f 0x5cbf31f0f0ffe38f

def z569 : W := mkw 0x02df6b6340c00000 0x005bed6c68180000 0x7ebffffb80e00004 0x0fd7ffff701c0000

def z570 : W := mkw 0x4909b17d22441d93 0x8921362fa44883b2 0x0a01f07800001f80 0x61403e0f000003f0

def z571 : W := mkw 0xe0809007fda124f8 0x7c101200ffb4249f 0x81800007ffe0007c 0x10300000fffc000f

def z572 : W := mkw 0x25362ebadfbbe96a 0xe4a6c5d75bf77d2d 0xf7fe0fffffffe07f 0x9effc1fffffffc0f

def z573 : W := mkw 0xe3fffa27fc8db6f0 0x1c7fff44ff91b6de 0xf97ff007f81ffffb 0xff2ffe00ff03ffff

def z574 : W := mkw 0x4102bc3dbf716dfb 0xa8205787b7ee2dbf 0xdfa7fc7ffff0fffe 0xfbf4ff8ffffe1fff

def z575 : W := mkw 0x24360e825c9ae020 0x6486c1d04b935c04 0x747e0f80781fe003 0x8e8fc1f00f03fc00

def z576 : W := mkw 0x00029c043d1064b8 0x2000538087a20c97 0xdd27fc047f10fffa 0xfba4ff808fe21fff

def z577 : W := mkw 0x0000040800100800 0x0000008100020100 0x46218c7800101c02 0x48c4318f00020380

def z578 : W := mkw 0xe4bdd487e93ff6f8 0x7c97ba90fd27fedf 0xf97ff007f81ffffb 0xff2ffe00ff03ffff

def z579 : W := mkw 0xe0899007e80534f0 0x1c113200fd00a69e 0xe1798007f81f1c7b 0x5c2f3000ff03e38f

def z580 : W := mkw 0x0002282000000000 0x0000450400000000 0x5e27fc7800000000 0x0bc4ff8f00000000

def z581 : W := mkw 0x6d3fbffffffffdfb 0xeda7f7ffffffffbf 0xffffffffffffffff 0xffffffffffffffff

def z582 : W := mkw 0x00000000080024b0 0x0000000001000496 0x800000000010fffa 0xf000000000021fff

def z583 : W := mkw 0x1c7fffec281effb0 0x038ffffd8503dff6 0xff7ffffc781ffffb 0xffefffff8f03ffff

def z584 : W := mkw 0xe8bdd48fe93fbef9 0x9d17ba91fd27f7df 0xf97ff007f81ffffb 0xff2ffe00ff03ffff

def z585 : W := mkw 0x483dc5dd837f9e59 0x8907b8bbb06ff3cb 0xffffffff87ffffff 0xfffffffff0ffffff

def z586 : W := mkw 0xe0200000800d9240 0x1c0400001001b248 0x00400000000f0001 0x000800000001e000

def z587 : W := mkw 0x080985dc03161c18 0x810130bb8062c383 0xe7798ffc071f1c7b 0x5cef31ff80e3e38f

def z588 : W := mkw 0x4902bcbcbf377dfb 0xa920579797e6efbf 0xdf67fc7c7f1ffffb 0xfbecff8f8fe3ffff

def z589 : W := mkw 0xe4bfda07fc8df6f0 0x7c97fb40ff91bede 0xf97ff007f81ffffb 0xff2ffe00ff03ffff

def z590 : W := mkw 0x00020c0000104000 0x0000418000020800 0x54260c000010e002 0x8a84c18000021c00

def z591 : W := mkw 0x03422a2014800000 0x0068454402900000 0x0000000000000000 0x0000000000000000

def z592 : W := mkw 0x24220e809dbbe068 0x648441d013b77c0d 0x84c00f8007ffe07f 0x909801f000fffc0f

def z593 : W := mkw 0x4009000180051040 0x080120003000a208 0x20580003800f0001 0x040b00007001e000

def z594 : W := mkw 0x0102b8343f0024ba 0xa020570687e00497 0xdf27fc7c7f000078 0x1be4ff8f8fe0000f

def z595 : W := mkw 0x203400024808a020 0x0406800049011404 0x100600007800e000 0x8200c0000f001c00

def z596 : W := mkw 0x0100901436000000 0x0020120286c00000 0x010000047f000000 0x002000008fe00000

def z597 : W := mkw 0x20bdd007e809a060 0x0417ba00fd01340c 0xf97ff007f81fe07b 0x9f2ffe00ff03fc0f

def z598 : W := mkw 0x1c762fe8001ac900 0x038ec5fd00035920 0x767e0ff8001fe003 0x8ecfc1ff0003fc00

def z599 : W := mkw 0x0380901522400000 0x00701202a4480000 0x0000000000000000 0x0000000000000000

def z600 : W := mkw 0x019ffc3f7f106dba 0xa033ff87efe20db7 0xff3ffc7fff10fffa 0xffe7ff8fffe21fff

def z601 : W := mkw 0x24360e82c0bbc040 0x4486c1d058177808 0x74fe0f8380ffe007 0x8e9fc1f0701ffc00

def z602 : W := mkw 0x5c200488813fdf59 0x8b8400911027fbeb 0x80400000001ffffb 0xf00800000003ffff

def z603 : W := mkw 0xc09dd00760041690 0x1813ba00ec0082d2 0x793ff007f8001f80 0x6f27fe00ff0003f0

def z604 : W := mkw 0x04360e82549ac000 0x0086c1d04a935800 0x75fe0f87ffffe007 0x8ebfc1f0fffffc00

def z605 : W := mkw 0x04200480001ac000 0x0084009000035800 0x00400000001fe003 0x800800000003fc00

def z606 : W := mkw 0x24369e86fdbbe4f8 0x6486d3d0dfb77c9f 0xfdffff87ffffffff 0xffbffff0ffffffff

def z607 : W := mkw 0x480985dd83771c59 0x890130bbb06ee38b 0x82418078001f1c7b 0x5048300f0003e38f

def z608 : W := mkw 0x03dffff7f7f30048 0x007bfffefefe6009 0xffffffffffff007f 0x1fffffffffffe00f

def z609 : W := mkw 0x24360e82d5bbc048 0x6486c1d05ab77809 0x24d80f8387ef0005 0x049b01f070fde000

def z610 : W := mkw 0xfc7f6fe8881ffff0 0x1f8fedfd1103fffe 0xfe7ffff8001ffffb 0xffcfffff0003ffff

def z611 : W := mkw 0xa1b6fc3e7f18efba 0xb436df87cfe31df7 0xdf27fc7c7f10fffa 0xfbe4ff8f8fe21fff

def z612 : W := mkw 0x080901c000061000 0x010120380000c200 0x20580380000f0001 0x040b00700001e000

def z613 : W := mkw 0x1ffffffd225edb00 0x03ffffffa44bdb60 0x7e7ffff8001fff83 0xefcfffff0003fff0

def z614 : W := mkw 0x010bbd7d3f506dba 0xa02177afa7ea0db7 0xffbffffffff0fffe 0xfff7fffffffe1fff

def z615 : W := mkw 0x00028c1c1f106c38 0xa000518383e20d87 0xd7278c7c7f10fc7a 0xdae4f18f8fe21f8f

def z616 : W := mkw 0xc089d005280436b0 0x18113a00a50086d6 0xd927f0047810fffa 0xfb24fe008f021fff

def z617 : W := mkw 0x24200482ddbbe068 0x648400905bb77c0d 0x81c00007ffffe07f 0x90380000fffffc0f

def z618 : W := mkw 0x1c422ff803724909 0x838845ff006e4921 0x06800ff807e00004 0x00d001ff00fc0000

def z619 : W := mkw 0x27fffb777ec8e020 0x64ffff6eefd91c04 0x7fbfffffffe0e004 0x8ff7fffffffc1c00

def z620 : W := mkw 0x02c9414100400000 0x0059282820080000 0x0000000000000000 0x0000000000000000

def z621 : W := mkw 0x00422b6000000000 0x0008456c00000000 0x06000ff800000000 0x00c001ff00000000

def z622 : W := mkw 0x0c020fd817f24809 0xe18041fb02fe4901 0x06800ff807e00004 0x00d001ff00fc0000

def z623 : W := mkw 0x27fffffffffbedfa 0xe4ffffffffff7dbf 0xffffffffffffffff 0xffffffffffffffff

def z624 : W := mkw 0x0800048800161800 0x010000910002c300 0x00400000001f1c03 0x400800000003e380

def z625 : W := mkw 0xe0809007e80124f0 0x1c101200fd00249e 0xd927f007f810fffa 0xfb24fe00ff021fff

def z626 : W := mkw 0x00200000000c9200 0x0004000000019240 0x00400000001fff83 0xe00800000003fff0

def z627 : W := mkw 0xa4b65e82fdbbe2e8 0x7496cbd05fb77c5d 0xfdfe7f87ffffe3ff 0xbfbfcff0fffffc7f

def z628 : W := mkw 0x24360a82d4ab8040 0x4486c1505a957008 0x75fe0f87ffef0005 0x0ebfc1f0fffde000

def z629 : W := mkw 0xe1bff827fc0df7f2 0x3c37ff04ff81befe 0xf97ff007f81ffffb 0xff2ffe00ff03ffff

def z630 : W := mkw 0x4bdffb7f76c41c11 0x897bff6feed88382 0x7fbfffffffe01c04 0x4ff7fffffffc0380

def z631 : W := mkw 0x43dffb77f6c51450 0x087bff6efed8a28a 0xffffffffffff1c7f 0x5fffffffffffe38f

def z632 : W := mkw 0x24340682c9bbe068 0x648680d059377c0d 0xa0d8038380ffe07f 0x941b0070701ffc0f

def z633 : W := mkw 0x24200080802b8040 0x4484001010057008 0x00400000000f0001 0x000800000001e000

def z634 : W := mkw 0x019ff83776000000 0x0033ff06eec00000 0x7f3ffc7fff000000 0x0fe7ff8fffe00000

def z635 : W := mkw 0x147f6a20000cd300 0x028fed4400019a60 0x787ff000001fff83 0xef0ffe000003fff0

def z636 : W := mkw 0x1c7d63e8000e9b00 0x038fac7d0001d360 0x2a59f3f8000f1f81 0x654b3e7f0001e3f0

def z637 : W := mkw 0xe8bdd5cfe81fbef0 0x1d17bab9fd03f7de 0xff7ffffff81ffffb 0xffefffffff03ffff

def z638 : W := mkw 0xe182bc3fff116dfa 0xbc305787ffe22dbf 0xdf27fc7fff10fffa 0xfbe4ff8fffe21fff

def z639 : W := mkw 0x0000202800000900 0x0000040500000120 0x0a01f07800001f80 0x61403e0f000003f0

def z640 : W := mkw 0x2522bcbcbf3bedfa 0xe4a4579797e77dbf 0xdf67fc7c7f1ffffb 0xfbecff8f8fe3ffff

def z641 : W := mkw 0x015fff7c3f106dba 0xa02bffef87e20db7 0xff3ffffc7f10fffa 0xffe7ffff8fe21fff

def z642 : W := mkw 0x00022c2809106dba 0xa000458501220db7 0xde27fc780010fffa 0xfbc4ff8f00021fff

def z643 : W := mkw 0x0300001016c00000 0x0060000202d80000 0x0080000007e00004 0x0010000000fc0000

def z644 : W := mkw 0x03df7b6374c00000 0x007bef6c6e980000 0x389e7383f8e00004 0x0713ce707f1c0000

def z645 : W := mkw 0x0102bc3c37104d9a 0xa020578786e209b3 0x0e01fc7807001f80 0x61c03f8f00e003f0

def z646 : W := mkw 0x2c360fdadffbe869 0xe586c1fb5bff7d0d 0xf7fe0fffffffe07f 0x9effc1fffffffc0f

def z647 : W := mkw 0x0000040800104900 0x0000008100020920 0x000000000010ff82 0xe000000000021ff0

def z648 : W := mkw 0x0002282000004100 0x0000450400000820 0x180670000000e380 0xa300ce0000001c70

def z649 : W := mkw 0x0094500260000000 0x00128a004c000000 0x1806700078000000 0x0300ce000f000000

def z650 : W := mkw 0x1cffffef601edb00 0x039ffffdec03db60 0x7f7ffffff81fff83 0xefefffffff03fff0

def z651 : W := mkw 0x0100b03c3f002dba 0xa020160787e005b7 0x8b01f07c7f001ff8 0x71603e0f8fe003ff

def z652 : W := mkw 0x23dffb77ffe12068 0x647bff6efffc240d 0xffbfffffffe0007c 0x1ff7fffffffc000f

def z653 : W := mkw 0x04020a0014804000 0x6080414002900800 0x0000000000000000 0x0000000000000000

def z654 : W := mkw 0x24360e825dbae028 0x6486c1d04bb75c05 0x14860f807fe0e004 0x8290c1f00ffc1c00

def z655 : W := mkw 0x03ddf37762c00000 0x007bbe6eec580000 0x2a99f3fb80e00004 0x05533e7f701c0000

def z656 : W := mkw 0x0100941c3f106dba 0xa020128387e20db7 0x810000047f10fffa 0xf02000008fe21fff

def z657 : W := mkw 0xbcff7fea681efba0 0x179feffd4d03df74 0x7e7ffff8781fff83 0xefcfffff0f03fff0

def z658 : W := mkw 0x25369e96ffbbe4fa 0xe4a6d3d2dff77c9f 0xf5fe0f87ffffe07f 0x9ebfc1f0fffffc0f

def z659 : W := mkw 0x24340282c8aba060 0x448680505915740c 0xf1fe0387f8ffe07f 0x9e3fc070ff1ffc0f

def z660 : W := mkw 0x04360a000008c000 0x0086c14000011800 0x100600000000e000 0x8200c00000001c00

def z661 : W := mkw 0x0102b8343f0065ba 0xa020570687e00cb7 0x990670047f00e3f8 0xb320ce008fe01c7f

def z662 : W := mkw 0x1c200080000e9200 0x038400100001d240 0x00400000000f0001 0x000800000001e000

def z663 : W := mkw 0x0100203802000902 0x8020040700400120 0x0200007800000000 0x0040000f00000000

def z664 : W := mkw 0xe7fffff7fffff6f8 0x7cfffffefffffedf 0xffffffffffffffff 0xffffffffffffffff

def z665 : W := mkw 0x1474420000088200 0x028e884000011040 0x0000000000000000 0x0000000000000000

def z666 : W := mkw 0x4909b5fda3771ddb 0x892136bfb46ee3bb 0xeff9ffff87ff1fff 0x7dff3ffff0ffe3ff

def z667 : W := mkw 0x1840216800000900 0x0308042d00000120 0x0200007800000000 0x0040000f00000000

def z668 : W := mkw 0x4000000180610041 0x08000000300c2008 0x0080000380e00004 0x00100000701c0000

def z669 : W := mkw 0x490bbdfdb7771c59 0x892177bfb6eee38b 0xffffffffffff1c7f 0x5fffffffffffe38f

def z670 : W := mkw 0x0102bc3c36104900 0x0020578786c20920 0x5f27fc7c7f10ff82 0xebe4ff8f8fe21ff0

def z671 : W := mkw 0x243f8fd7dffbe068 0x6487f1fafbff7c0d 0xf7ff8fffffffe07f 0x9efff1fffffffc0f

def z672 : W := mkw 0x5c7f6fe8813fdf59 0x8b8fedfd1027fbeb 0xfe7ffff8001ffffb 0xffcfffff0003ffff

def z673 : W := mkw 0x0009000000041000 0x0001200000008200 0x60798000001f1c03 0x4c0f30000003e380

def z674 : W := mkw 0xe4bd4283c0af9240 0x5c97a8507815f248 0x20d8038380ef0005 0x041b0070701de000

def z675 : W := mkw 0x0bdfffff77f20809 0x817bffffeefe4101 0x7fbfffffffe00004 0x0ff7fffffffc0000

def z676 : W := mkw 0x000000001d002028 0x2000000003a00405 0x810000047f000078 0x102000008fe0000f

def z677 : W := mkw 0x0000001003600009 0x80000002006c0001 0x0080000007e00004 0x0010000000fc0000

def z678 : W := mkw 0x035f6b7016c00000 0x006bed6e02d80000 0x7ebffff807e00004 0x0fd7ffff00fc0000

def z679 : W := mkw 0x6c3d03c3c0ef9041 0x4d87a078781df208 0x20d8038380ef0005 0x041b0070701de000

def z680 : W := mkw 0xecbfdfdffffffef9 0xfd97fbfbffffffdf 0xffffffffffffffff 0xffffffffffffffff

def z681 : W := mkw 0xe4bf4e83ddbff268 0x7c97e9d07bb7fe4d 0xf5fe0f87ffffe07f 0x9ebfc1f0fffffc0f

def z682 : W := mkw 0xc0bdd005200c9690 0x1817ba00a40192d2 0x787ff000001fff83 0xef0ffe000003fff0

def z683 : W := mkw 0x43dffb77f7e10459 0x887bff6efefc208b 0xffbfffffffe0007c 0x1ff7fffffffc000f

def z684 : W := mkw 0x4800008080271041 0x090000101004e208 0x00400000000f0001 0x000800000001e000

def z685 : W := mkw 0x00000000080061a2 0x2000000001000c34 0x000000000000e380 0xa000000000001c70

def z686 : W := mkw 0x015ffb7436000000 0x002bff6e86c00000 0x7f3ffffc7f000000 0x0fe7ffff8fe00000

def z687 : W := mkw 0x1d7f7fe83c1efba2 0x23afeffd0783df74 0x7e7ffff8781fff83 0xefcfffff0f03fff0

def z688 : W := mkw 0x4800000800041c11 0x8900000100008382 0x0000000000001c00 0x4000000000000380

def z689 : W := mkw 0xe0bdd007fdadb6f8 0x7c17ba00ffb5b6df 0xf9fff007ffffffff 0xff3ffe00ffffffff

def z690 : W := mkw 0x8080500020000280 0x10100a0004000050 0x0800700000000380 0x21000e0000000070

def z691 : W := mkw 0x02ddd34760c00000 0x005bba68ec180000 0x79bff387f8e00004 0x0f37fe70ff1c0000

def z692 : W := mkw 0x03cbf97536400000 0x00797f2ea6c80000 0x5f27fc7c7f000000 0x0be4ff8f8fe00000

def z693 : W := mkw 0x03dffa2774800000 0x007bff44ee900000 0x793ff007f8000000 0x0f27fe00ff000000

def z694 : W := mkw 0x080085dc03720c19 0x810010bb806e4183 0xc7a18ffc07f01c7e 0x58f431ff80fe038f

def z695 : W := mkw 0x0009014000000000 0x0001202800000000 0x66398ff800000000 0x0cc731ff00000000

def z696 : W := mkw 0xfcbdd48fe81ffff0 0x1f97ba91fd03fffe 0xf97ff007f81ffffb 0xff2ffe00ff03ffff

def z697 : W := mkw 0x00dffb6760000000 0x001bff6cec000000 0x7f3ffffff8000000 0x0fe7ffffff000000

def z698 : W := mkw 0x184965e800161b00 0x03092cbd0002c360 0x6e79fff8001f1f83 0x6dcf3fff0003e3f0

def z699 : W := mkw 0x4000849583730459 0x88001092b06e608b 0xe5f80f8787ff007f 0x1cbf01f0f0ffe00f

def z700 : W := mkw 0xe0b49007e809a4f0 0x1c169200fd01349e 0xf17e0007f81fe07b 0x9e2fc000ff03fc0f

def z701 : W := mkw 0x24360a02dda9e068 0x6486c1405bb53c0d 0x91860007ffe0e07c 0x9230c000fffc1c0f

def z702 : W := mkw 0x00009004280024b0 0x0000120085000496 0x8100000478000078 0x102000008f00000f

def z703 : W := mkw 0x5c2985dd837fdf59 0x8b8530bbb06ffbeb 0xe7f98fff87ffffff 0xfcff31fff0ffffff

def z704 : W := mkw 0x03d6fa3776c00000 0x007adf46eed80000 0x19867007ffe00004 0x0330ce00fffc0000

def z705 : W := mkw 0xc089d005a00516d0 0x18113a00b400a2da 0xe979f007801f1ffb 0x7d2f3e00f003e3ff

def z706 : W := mkw 0x1d7ffffc361edb00 0x03afffff86c3db60 0x7f7ffffc7f1fff83 0xefefffff8fe3fff0

def z707 : W := mkw 0x1bc9f17d22441f92 0x83793e2fa44883f2 0x0a01f07800001f80 0x61403e0f000003f0

def z708 : W := mkw 0x26f64e82ddbbe068 0x64dec9d05bb77c0d 0xf5fe0f87ffffe07f 0x9ebfc1f0fffffc0f

def z709 : W := mkw 0x1d7dd3d43f0eb6ba 0xa3afba7a87e1d6d7 0xa15803847f0f0079 0x142b00708fe1e00f

def z710 : W := mkw 0x1d7f6fe8141edb02 0x23afedfd0283db60 0x7e7ffff8001fff83 0xefcfffff0003fff0

def z711 : W := mkw 0x01023c283d1069aa 0x2020478507a20d35 0xdf27fc7c7f10fffa 0xfbe4ff8f8fe21fff

def z712 : W := mkw 0xc889915d22441c91 0x9911322ba4488392 0x0201807800001c00 0x4040300f00000380

def z713 : W := mkw 0x0000048881330848 0x0000009110266109 0xe7f98fff87ff1c7f 0x5cff31fff0ffe38f

def z714 : W := mkw 0x0102b8343f0024ba 0xa020570687e00497 0xdf27fc7c7f10fffa 0xfbe4ff8f8fe21fff

def z715 : W := mkw 0xe1009014bf0124fa 0xbc20120297e0249f 0x810000047f000078 0x102000008fe0000f

def z716 : W := mkw 0x24340282ddaba068 0x648680505bb5740d 0xf1fe0387ffffe07f 0x9e3fc070fffffc0f

def z717 : W := mkw 0x04222ca8001ac900 0x0084459500035920 0x5e67fc78001fff83 0xebccff8f0003fff0

def z718 : W := mkw 0x04022ea815b24908 0x608045d502b64921 0x06800ff807e00004 0x00d001ff00fc0000

def z719 : W := mkw 0x480985dd83775d59 0x890130bbb06eebab 0xe7f98fff87ffffff 0xfcff31fff0ffffff

def z720 : W := mkw 0xe1bdd017ea0db6f2 0x9c37ba02fd41b6de 0xf97ff007f81ffffb 0xff2ffe00ff03ffff

def z721 : W := mkw 0x24340682c9bba068 0x448680d05937740d 0xf5fe0f87ffffe07f 0x9ebfc1f0fffffc0f

def z722 : W := mkw 0x080985dd83771848 0x010130bbb06ee309 0xe7f98fff87ff1c7f 0x5cff31fff0ffe38f

def z723 : W := mkw 0x147f6b60000cd300 0x028fed6c00019a60 0x7e7ffff8001fff83 0xefcfffff0003fff0

def z724 : W := mkw 0x039dd15776c00000 0x0073ba2aeed80000 0x7fbfffffffe00004 0x0ff7fffffffc0000

def z725 : W := mkw 0x25363a227c88e020 0x64a6c7444f911c04 0x180670007800e000 0x8300ce000f001c00

def z726 : W := mkw 0xc182bc3d3f106dba 0xb8305787a7e20db7 0xdf27fc7c7f10fffa 0xfbe4ff8f8fe21fff

def z727 : W := mkw 0x03dffb7776c41200 0x007bff6eeed88240 0x7fbfffffffe01f84 0x6ff7fffffffc03f0

def z728 : W := mkw 0x083f6de8001edb00 0x0107edbd0003db60 0x7e7ffff8001fff83 0xefcfffff0003fff0

def z729 : W := mkw 0xe0bdd157ea4db6f0 0x1c17ba2afd49b6de 0xfb7ff07ff81ffffb 0xff6ffe0fff03ffff

def z730 : W := mkw 0x04160e82d5b34048 0x6082c1d05ab66809 0xf5fe0f87ffff007f 0x1ebfc1f0ffffe00f

def z731 : W := mkw 0x00bdd007680cb6b0 0x0017ba00ed0196d6 0xf97ff007f81ffffb 0xff2ffe00ff03ffff

def z732 : W := mkw 0x24200488893be968 0x6484009111277d2d 0x80400000001ffffb 0xf00800000003ffff

def z733 : W := mkw 0x01022cb81732490a 0xa020459702e64921 0x06800ff807e00004 0x00d001ff00fc0000

def z734 : W := mkw 0xa3f67a227c88e3a2 0x347ecf444f911c74 0x180670007800e380 0xa300ce000f001c70

def z735 : W := mkw 0xc48bde8535b65698 0x78917bd0a6b6cad3 0x0c81ff8007e01f84 0x61903ff000fc03f0

def z736 : W := mkw 0x0380915776c00000 0x0070122aeed80000 0x07800fffffe00004 0x00f001fffffc0000

def z737 : W := mkw 0xe0a09007e80db6f0 0x1c141200fd01b6de 0xd967f007f81ffffb 0xfb2cfe00ff03ffff

def z738 : W := mkw 0x03dffb7776c00492 0x807bff6eeed80092 0x7fbfffffffe00004 0x0ff7fffffffc0000

def z739 : W := mkw 0x27762ea2ddbbe068 0x64eec5d45bb77c0d 0xf5fe0f87ffffe07f 0x9ebfc1f0fffffc0f

def z740 : W := mkw 0x5849c5dd83771e59 0x8b0938bbb06ee3cb 0xe7f98fff87ff1c7f 0x5cff31fff0ffe38f

def z741 : W := mkw 0x1bdffb7776c41200 0x037bff6eeed88240 0x7fbfffffffe00004 0x0ff7fffffffc0000

def z742 : W := mkw 0x08022ca800165900 0x010045950002cb20 0x5e67fc78001fff83 0xebccff8f0003fff0

def z743 : W := mkw 0x4bd67eaaf5b71c59 0x897acfd55eb6e38b 0x98467000781f1c7b 0x5308ce000f03e38f

def z744 : W := mkw 0x603dc007c80db670 0x0c07b800f901b6ce 0xf97ff007f81ffffb 0xff2ffe00ff03ffff

def z745 : W := mkw 0x27762a225c88e020 0x64eec5444b911c04 0x100600007800e000 0x8200c0000f001c00

def z746 : W := mkw 0x1e7f6fe800dedb00 0x03cfedfd001bdb60 0x7efffff800ffff87 0xefdfffff001ffff0

def z747 : W := mkw 0x3849616adda53b68 0x67092c2d5bb4a76d 0x8b81f07fffe01ffc 0x71703e0ffffc03ff

def z748 : W := mkw 0xe0b4d007e80db6f0 0x1c169a00fd01b6de 0x99467007f81ffffb 0xf328ce00ff03ffff

def z749 : W := mkw 0xa7f67a227c88e2a0 0x74fecf444f911c54 0x180670007800e380 0xa300ce000f001c70

def z750 : W := mkw 0x24340482c93be068 0x6486809059277c0d 0xf5fe0f87ffffe07f 0x9ebfc1f0fffffc0f

def z751 : W := mkw 0x009fdb5776c00000 0x0013fb6aeed80000 0x7fbfffffffe00004 0x0ff7fffffffc0000

def z752 : W := mkw 0xe0809017eb0124f8 0x9c101202fd60249f 0x81000007ff000078 0x10200000ffe0000f

def z753 : W := mkw 0x019ff97776400000 0x0033ff2eeec80000 0x7fbfffffffe00004 0x0ff7fffffffc0000

def z754 : W := mkw 0x480985dd83771c59 0x890130bbb06ee38b 0xffffffff87ffffff 0xfffffffff0ffffff

def z755 : W := mkw 0x1c422fe815124908 0x238845fd02a24921 0x06000ff807000000 0x00c001ff00e00000

def z756 : W := mkw 0x04360e82d5bbc048 0x0086c1d05ab77809 0xf5fe0f87ffffe07f 0x9ebfc1f0fffffc0f

def z757 : W := mkw 0x080085dc83730c59 0x810010bb906e618b 0xe7f98fff87ff1c7f 0x5cff31fff0ffe38f

def z758 : W := mkw 0xe0fd4343c00d9240 0x1c1fa8687801b248 0x20580383800f0001 0x040b00707001e000

def z759 : W := mkw 0x0089915762400000 0x0011322aec480000 0x67b98fffffe00004 0x0cf731fffffc0000

def z760 : W := mkw 0x03d6fb7776c00000 0x007adf6eeed80000 0x1f867fffffe00004 0x03f0cffffffc0000

def z761 : W := mkw 0xe3622b709ecdb6f0 0x1c6c456e13d9b6de 0x86c00ff807ffffff 0xf0d801ff00ffffff

def z762 : W := mkw 0x03d6bb7776c00000 0x007ad76eeed80000 0x77be0fffffe00004 0x0ef7c1fffffc0000

def z763 : W := mkw 0x20bdd007e809a4f0 0x0417ba00fd01349e 0xf97ff007f81ffffb 0xff2ffe00ff03ffff

def z764 : W := mkw 0xe0899007e80534f0 0x1c113200fd00a69e 0xf97ff007f81ffffb 0xff2ffe00ff03ffff

def z765 : W := mkw 0xe0b45002e80db6f0 0x1c168a005d01b6de 0xf97e7007f81ffffb 0xff2fce00ff03ffff

def z766 : W := mkw 0x0000901c2a002cb0 0x8000120385400596 0xdb27f07c7810fffa 0xfb64fe0f8f021fff

def z767 : W := mkw 0xc3dffb7776c41200 0x187bff6eeed88240 0x7fbfffffffe00004 0x0ff7fffffffc0000

def z768 : W := mkw 0xe3809017ffe124f8 0x7c701202fffc249f 0x81800007ffe0007c 0x10300000fffc000f

def z769 : W := mkw 0x00562b6254800000 0x000ac56c4a900000 0x77be0fffffe00004 0x0ef7c1fffffc0000

def z770 : W := mkw 0x23809017ffe124fa 0xe4701202fffc249f 0x81800007ffe0007c 0x10300000fffc000f

def z771 : W := mkw 0x000985dd83730c58 0x800130bbb06e618b 0xe7f98fff87ff1c7f 0x5cff31fff0ffe38f

def z772 : W := mkw 0x480985dd83775d5b 0xa90130bbb06eebab 0xe7f98fff87ff1c7f 0x5cff31fff0ffe38f

def z773 : W := mkw 0x2534b2bee2ab8dd2 0xc4a69657dc5571ba 0x2ad9f3fb80ef1f85 0x655b3e7f701de3f0

def z774 : W := mkw 0x02dfcb5756c00000 0x005bf96aead80000 0x77bf8fffffe00004 0x0ef7f1fffffc0000

def z775 : W := mkw 0xe1bf6c3bd71ddb4a 0xbc37ed877ae3bb69 0x26580c7b870f0001 0x04cb018f70e1e000

def z776 : W := mkw 0x5476ea358369c759 0x8a8edd46b06d38eb 0x9986700787e0e3fc 0xb330ce00f0fc1c7f

def z777 : W := mkw 0x6c3f8b5f5eccfc31 0xed87f16bebd99f86 0x120780787800fc00 0xc240f00f0f001f80

def z778 : W := mkw 0x187d65e8001e9b00 0x030facbd0003d360 0x7e7ffff8001fff83 0xefcfffff0003fff0

def z779 : W := mkw 0xe6fd43c3c0ef9240 0x5cdfa878781df248 0x20d8038380ef0005 0x041b0070701de000

def z780 : W := mkw 0x1c7f6fe8141edb00 0x038fedfd0283db60 0x7f7ffffc7f1fff83 0xefefffff8fe3fff0

def z781 : W := mkw 0x1c6b6de8001edb00 0x038d6dbd0003db60 0x5e67fc78001fff83 0xebccff8f0003fff0

def z782 : W := mkw 0xe0bdd007e8adb6f0 0x5c17ba00fd15b6de 0xf9fff007f8ffffff 0xff3ffe00ff1fffff

def z783 : W := mkw 0x043f6ea8001edb00 0x0087edd50003db60 0x7e7ffff8001fff83 0xefcfffff0003fff0

def z784 : W := mkw 0x1c7f6fe8013edb08 0x038fedfd0027db61 0x7efffff807ffff87 0xefdfffff00fffff0

def z785 : W := mkw 0x1fa0949f76dedb00 0x03f41293eedbdb60 0x01c00007ffffff87 0xe0380000fffffff0

def z786 : W := mkw 0xfcc2bfefe8136df0 0x1f9857fdfd026dbe 0x87000ffff8000078 0x10e001ffff00000f

def z787 : W := mkw 0x1c766ea8001edb00 0x038ecdd50003db60 0x5e67fc78001fff83 0xebccff8f0003fff0

def z788 : W := mkw 0x34764e82ddbbe268 0x668ec9d05bb77c4d 0xf5fe0f87ffffe07f 0x9ebfc1f0fffffc0f

def z789 : W := mkw 0xa3fffb7776c88200 0x147fff6eeed91040 0x7fbfffffffe00004 0x0ff7fffffffc0000

def z790 : W := mkw 0x0102bc3c3f106928 0x2020578787e20d25 0xdf27fc7c7f10fffa 0xfbe4ff8f8fe21fff

def z791 : W := mkw 0x0100b43c2b106dba 0xa020168785620db7 0xdb27f07c7810fffa 0xfb64fe0f8f021fff

def z792 : W := mkw 0x480985dd83771ddb 0x890130bbb06ee3bb 0xe7f98fff87ff1fff 0x7cff31fff0ffe3ff

def z793 : W := mkw 0xa8b455da6b7aaaa9 0x95168abb4d6f5555 0x1e867ff87fe0e384 0xa3d0cfff0ffc1c70

def z794 : W := mkw 0xc089d15522441690 0x18113a2aa44882d2 0x0a01f07800001f80 0x61403e0f000003f0

def z795 : W := mkw 0x00022c2808106920 0x0000458501020d24 0xdf27fc7c7810fffa 0xfbe4ff8f8f021fff

def z796 : W := mkw 0x40bdd007e00d9650 0x0817ba00fc01b2ca 0xf97ff007f81ffffb 0xff2ffe00ff03ffff

def z797 : W := mkw 0x0100b0342a0024b0 0x0020160685400496 0xdb27f07c7810fffa 0xfb64fe0f8f021fff

def z798 : W := mkw 0x0000941c2b106dba 0xa000128385620db7 0xdf27fc7c7f10fffa 0xfbe4ff8f8fe21fff

def z799 : W := mkw 0x20360e02dd99e068 0x2406c1c05bb33c0d 0xf5fe0f87ffffe07f 0x9ebfc1f0fffffc0f

def z800 : W := mkw 0x003d4140000c9200 0x0007a82800019240 0x7e7ffff8001fff83 0xefcfffff0003fff0

def z801 : W := mkw 0x0c3f2fe8001ed900 0x0187e5fd0003db20 0x7e7ffff8001fff83 0xefcfffff0003fff0

def z802 : W := mkw 0x1d02bcbc3f126dba 0xa3a0579787e24db7 0xdf27fc7c7f10fffa 0xfbe4ff8f8fe21fff

def z803 : W := mkw 0x1d022cb81712490a 0xa3a0459702e24921 0x06000c7807000000 0x00c0018f00e00000

def z804 : W := mkw 0x000090142a0024b0 0x0000120285400496 0xdf27fc7c7f10fffa 0xfbe4ff8f8fe21fff

def z805 : W := mkw 0x1c3f6ca8001edb00 0x0387ed950003db60 0x7e7ffc78001fff83 0xefcfff8f0003fff0

def z806 : W := mkw 0x2c360e8addbbe869 0xe586c1d15bb77d0d 0xf5fe0f87ffffe07f 0x9ebfc1f0fffffc0f

def z807 : W := mkw 0x1c4b2fe800165900 0x038965fd0002cb20 0x7e7ffff8001fff83 0xefcfffff0003fff0

def z808 : W := mkw 0x0396ba3776c00000 0x0072d746eed80000 0x7fbfffffffe00004 0x0ff7fffffffc0000

def z809 : W := mkw 0x003d6028000c9b00 0x0007ac0500019360 0x7a7ff078001fff83 0xef4ffe0f0003fff0

def z810 : W := mkw 0x03dffb7776c41000 0x007bff6eeed88200 0x7fffffffffff1c07 0x4fffffffffffe380

def z811 : W := mkw 0x1c7f6fe8149edb00 0x038fedfd0293db60 0x7efffff807ffff87 0xefdfffff00fffff0

def z812 : W := mkw 0x20340002c809a060 0x040680005901340c 0xf5fe0f87ffffe07f 0x9ebfc1f0fffffc0f

def z813 : W := mkw 0x20000482c9332068 0x040000905926640d 0xe5f80f87ffff007f 0x1cbf01f0ffffe00f

def z814 : W := mkw 0x24360e82ddbbe068 0x6486c1d05bb77c0d 0xa5d80f87ffef007d 0x14bb01f0fffde00f

def z815 : W := mkw 0x02df6b6354c00000 0x005bed6c6a980000 0x7fbfffffffe00004 0x0ff7fffffffc0000

def z816 : W := mkw 0x0002bc2c3d106db8 0x2000578587a20db7 0xdf27fc7c7f10fffa 0xfbe4ff8f8fe21fff

def z817 : W := mkw 0x0100b43c2b102dba 0x80201687856205b7 0xdf27fc7c7f10fffa 0xfbe4ff8f8fe21fff

def z818 : W := mkw 0x400985d583730459 0x880130bab06e608b 0xe7f98fff87ff007f 0x1cff31fff0ffe00f

def z819 : W := mkw 0xe2bdd007e8cdb6f0 0x1c57ba00fd19b6de 0xf9fff007f8ffffff 0xff3ffe00ff1fffff

def z820 : W := mkw 0x0002ac3c1f106d38 0xa000558783e20da7 0xdf27fc7c7f10fffa 0xfbe4ff8f8fe21fff

def z821 : W := mkw 0x61009017ffe124fb 0xec201202fffc249f 0x81800007ffe0007c 0x10300000fffc000f

def z822 : W := mkw 0x02dd474b49d06dba 0xa05ba8e9693a0db7 0xa098038380f0fffe 0xf4130070701e1fff

def z823 : W := mkw 0x1c3d45c8001edb00 0x0387a8b90003db60 0x7e7ffff8001fff83 0xefcfffff0003fff0

def z824 : W := mkw 0x03cbfb7776c00000 0x00797f6eeed80000 0x0f81ffffffe00004 0x01f03ffffffc0000

def z825 : W := mkw 0x03cbbb7776c00000 0x0079776eeed80000 0x67b98fffffe00004 0x0cf731fffffc0000

def z826 : W := mkw 0x4bc9f17d22441d93 0x89793e2fa44883b2 0x0a01f07800001f80 0x61403e0f000003f0

def z827 : W := mkw 0x1c7f6be0000e9200 0x038fed7c0001d240 0x7e7ffff8001fff83 0xefcfffff0003fff0

def z828 : W := mkw 0x03df6b7356c00000 0x007bed6e6ad80000 0x77be0fffffe00004 0x0ef7c1fffffc0000

def z829 : W := mkw 0x25362a225c88e122 0x64a6c5444b911c24 0x100600007800e000 0x8200c0000f001c00

def z830 : W := mkw 0x17dffb7776c04100 0x02fbff6eeed80820 0x7fbfffffffe00004 0x0ff7fffffffc0000

def z831 : W := mkw 0x07422ff817f2490a 0xe0e845ff02fe4921 0x06800ff807e00004 0x00d001ff00fc0000

def z832 : W := mkw 0xa5b67a227c88e3a2 0x74b6cf444f911c74 0x180670007800e380 0xa300ce000f001c70

def z833 : W := mkw 0x490b39e1bc6771e3 0x2921673c378cee3c 0x38de7383f8efe385 0xa71bce707f1dfc70

def z834 : W := mkw 0x0102bc3c3f106dba 0xa020578787e20db7 0x9a07f0787810fffa 0xf340fe0f0f021fff

def z835 : W := mkw 0x00dffb7762400000 0x001bff6eec480000 0x7fbfffffffe00004 0x0ff7fffffffc0000

def z836 : W := mkw 0x41009014bf2124fb 0xa820120297e4249f 0x810000047f000078 0x102000008fe0000f

def z837 : W := mkw 0x0000940c28102cb0 0x0000128185020596 0xdf27fc7c7810fffa 0xfbe4ff8f8f021fff

def z838 : W := mkw 0x1c7f6fe8151edb08 0x238fedfd02a3db61 0x7e7ffff8071fff83 0xefcfffff00e3fff0

def z839 : W := mkw 0x0356bb7676c00000 0x006ad76eced80000 0x7fbfffffffe00004 0x0ff7fffffffc0000

def z840 : W := mkw 0x011fbb7776c00000 0x0023f76eeed80000 0x7fbfffffffe00004 0x0ff7fffffffc0000

def z841 : W := mkw 0x04020e809db36068 0x608041d013b66c0d 0xf5fe0f87ffffe07f 0x9ebfc1f0fffffc0f

def z842 : W := mkw 0xdbc9f17d22441f90 0x1b793e2fa44883f2 0x0a01f07800001f80 0x61403e0f000003f0

def z843 : W := mkw 0x0302bc3c3fd06dba 0xa060578787fa0db7 0xdfa7fc7c7ff0fffe 0xfbf4ff8f8ffe1fff

def z844 : W := mkw 0x20340002c809a060 0x040680005901340c 0xf97ff007f81ffffb 0xff2ffe00ff03ffff

def z845 : W := mkw 0x14766ea8001acb00 0x028ecdd500035960 0x7e7ffff8001fff83 0xefcfffff0003fff0

def z846 : W := mkw 0x01022c381f10692a 0xa020458703e20d25 0xdf27fc7c7f10fffa 0xfbe4ff8f8fe21fff

def z847 : W := mkw 0x1d422ff81772490b 0xa3a845ff02ee4921 0x06800ff807e00004 0x00d001ff00fc0000

def z848 : W := mkw 0x01009014bf2124fa 0xa020120297e4249f 0x81800007ffe0007c 0x10300000fffc000f

def z849 : W := mkw 0x480905c981771849 0x090120b9302ee309 0xe7f98fff87ff1c7f 0x5cff31fff0ffe38f

def z850 : W := mkw 0xc3fffb7776cc9690 0x187fff6eeed992d2 0x7fffffffffffff87 0xeffffffffffffff0

def z851 : W := mkw 0x1c7f6fe8011edb0a 0xa38fedfd0023db61 0x7e7ffff8001fff83 0xefcfffff0003fff0

def z852 : W := mkw 0xe0b49007e809a4f0 0x1c169200fd01349e 0xf97ff007f81ffffb 0xff2ffe00ff03ffff

def z853 : W := mkw 0x5efd43c3c0ef9241 0x0bdfa878781df248 0x20d8038380ef0005 0x041b0070701de000

def z854 : W := mkw 0x0009815756c00000 0x0001302aead80000 0x67b98fffffe00004 0x0cf731fffffc0000

def z855 : W := mkw 0x1c7f6fe9005edb00 0x038fedfd200bdb60 0x7efffffb80ffff87 0xefdfffff701ffff0

def z856 : W := mkw 0xe0349006e80db6f0 0x1c069200dd01b6de 0xf97ff007f81ffffb 0xff2ffe00ff03ffff

def z857 : W := mkw 0x1c762fe8001ac900 0x038ec5fd00035920 0x7e7ffff8001fff83 0xefcfffff0003fff0

def z858 : W := mkw 0x03dffb7776c04102 0x207bff6eeed80820 0x7fbfffffffe00004 0x0ff7fffffffc0000

def z859 : W := mkw 0x007d6160000c9200 0x000fac2c00019240 0x7a7ff078001fff83 0xef4ffe0f0003fff0

def z860 : W := mkw 0x015ffb7536400000 0x002bff6ea6c80000 0x7fbfffffffe00004 0x0ff7fffffffc0000

def z861 : W := mkw 0xbcff6fea401edb00 0x179fedfd4803db60 0x7e7ffff8001fff83 0xefcfffff0003fff0

def z862 : W := mkw 0x43dffb7776c41410 0x087bff6eeed88282 0x7fbfffffffe01c04 0x4ff7fffffffc0380

def z863 : W := mkw 0x480981d583671459 0x8901303ab06ce28b 0xe7f98fff87ef007d 0x1cff31fff0fde00f

def z864 : W := mkw 0x184b6de800165b00 0x03096dbd0002cb60 0x7e7ffff8001fff83 0xefcfffff0003fff0

def z865 : W := mkw 0x03dffb7776c00410 0x007bff6eeed80082 0xffbffffffff01c7e 0x5ff7fffffffe038f

def z866 : W := mkw 0x0102bc3c3e106db0 0x0020578787c20db6 0xdf27fc7c7f10fffa 0xfbe4ff8f8fe21fff

def z867 : W := mkw 0x7c200488893fff79 0xef8400911127ffef 0x80400000001ffffb 0xf00800000003ffff

def z868 : W := mkw 0x4000849d83730c59 0x88001093b06e618b 0xe7f98fff87ff1c7f 0x5cff31fff0ffe38f

def z869 : W := mkw 0x40009015ab6124f9 0x88001202b56c249f 0x81800007ffe0007c 0x10300000fffc000f

def z870 : W := mkw 0xec200488893ffef9 0xfd8400911127ffdf 0x80400000001ffffb 0xf00800000003ffff

def z871 : W := mkw 0x035fab7756c00000 0x006bf56eead80000 0x77bf8fffffe00004 0x0ef7f1fffffc0000

def z872 : W := mkw 0x00022c281d106dba 0xa000458503a20db7 0xdf27fc7c7f10fffa 0xfbe4ff8f8fe21fff

def z873 : W := mkw 0xe8bdd147e84db6f1 0x1d17ba28fd09b6de 0xf97ff007f81ffffb 0xff2ffe00ff03ffff

def z874 : W := mkw 0x04360e825d9ae028 0x2086c1d04bb35c05 0xf5fe0f87ffffe07f 0x9ebfc1f0fffffc0f

def z875 : W := mkw 0x43809017ffe124fb 0xa8701202fffc249f 0x81800007ffe0007c 0x10300000fffc000f

def z876 : W := mkw 0x1c7f6fe8001edb00 0x038fedfd0003db60 0x1a47f078001fff83 0xe348fe0f0003fff0

def z877 : W := mkw 0x24020e82ddb36068 0x648041d05bb66c0d 0xe5f80f87ffff007f 0x1cbf01f0ffffe00f

def z878 : W := mkw 0x27f67a227c88e1a2 0x64fecf444f911c34 0x180670007800e380 0xa300ce000f001c70

def z879 : W := mkw 0xe1809017ff6124fb 0xbc301202ffec249f 0x81800007ffe0007c 0x10300000fffc000f

def z880 : W := mkw 0xe3bdd017ea4db6f0 0x1c77ba02fd49b6de 0xf97ff007f81ffffb 0xff2ffe00ff03ffff

def z881 : W := mkw 0xe0bd4143c04d9240 0x1c17a8287809b248 0x20d8038380ef0005 0x041b0070701de000

def z882 : W := mkw 0xe0bdd147e80db6f0 0x1c17ba28fd01b6de 0xff7ffffff81ffffb 0xffefffffff03ffff

def z883 : W := mkw 0x20360a02dda9a068 0x6406c1405bb5340d 0xf5fe0f87ffffe07f 0x9ebfc1f0fffffc0f

def z884 : W := mkw 0xf8fd4143c00d9240 0x1f1fa8287801b248 0x20580003800f0001 0x040b00007001e000

def z885 : W := mkw 0x21009016ff0124fa 0xa4201202dfe0249f 0x81000007ff000078 0x10200000ffe0000f

def z886 : W := mkw 0x24362a225c88e120 0x6486c5444b911c24 0x180670007800e380 0xa300ce000f001c70

def z887 : W := mkw 0x17f67a227c88e3a2 0x22fecf444f911c74 0x180670007800e380 0xa300ce000f001c70

def z888 : W := mkw 0xe03dd004a80db6f0 0x1c07ba009501b6de 0xf97ff004781ffffb 0xff2ffe008f03ffff

def z889 : W := mkw 0x480985dd83771c59 0x890130bbb06ee38b 0xa7d80fff87ef007d 0x14fb01fff0fde00f

def z890 : W := mkw 0x1c7f6fe800bedb00 0x438fedfd0017db60 0x7efffff800ffff87 0xefdfffff001ffff0

def z891 : W := mkw 0x24200488893bec78 0xe484009111277d8f 0x80400000001ffc7b 0xd00800000003ff8f

def z892 : W := mkw 0x20360e82ddbba068 0x0406c1d05bb7740d 0xf5fe0f87ffffe07f 0x9ebfc1f0fffffc0f

def z893 : W := mkw 0x40009004a80534f0 0x080012009500a69e 0xd967f004781ffffb 0xfb2cfe008f03ffff

def z894 : W := mkw 0x24360a82ddabe068 0x6486c1505bb57c0d 0xb1de0387ffefe07d 0x963bc070fffdfc0f

def z895 : W := mkw 0xc0bdd005280cb6b0 0x1817ba00a50196d6 0xf97ff004781ffffb 0xff2ffe008f03ffff

def z896 : W := mkw 0x1eff6fea409edb00 0x03dfedfd4813db60 0x7e7ffff8001fff83 0xefcfffff0003fff0

def z897 : W := mkw 0x3c360e8addbbe968 0x6786c1d15bb77d2d 0xf5fe0f87ffffe07f 0x9ebfc1f0fffffc0f

def z898 : W := mkw 0x3c7f6fea409edb00 0x478fedfd4813db60 0x7e7ffff8001fff83 0xefcfffff0003fff0

def z899 : W := mkw 0x03c9f17776c00000 0x00793e2eeed80000 0x6fb9ffffffe00004 0x0df73ffffffc0000

def z900 : W := mkw 0x1c7f6b68000cdb00 0x038fed6d00019b60 0x7a7ff078001fff83 0xef4ffe0f0003fff0

def z901 : W := mkw 0xe0a9d005a80db6f0 0x1c153a00b501b6de 0xd967f004781ffffb 0xfb2cfe008f03ffff

def z902 : W := mkw 0x400985d583771458 0x080130bab06ee28b 0xe7f98fff87ff1c7f 0x5cff31fff0ffe38f

def z903 : W := mkw 0x0100941c3f102cba 0xa020128387e20597 0xdf27fc7c7f10fffa 0xfbe4ff8f8fe21fff

def z904 : W := mkw 0xfcfd43c3c0af9240 0x5f9fa8787815f248 0x20d8038380ef0005 0x041b0070701de000

def z905 : W := mkw 0x480985cd81371c58 0x090130b9b026e38b 0xe7f98fff87ff1c7f 0x5cff31fff0ffe38f

def z906 : W := mkw 0x00162a2254800000 0x0002c5444a900000 0x7fbfffffffe00004 0x0ff7fffffffc0000

def z907 : W := mkw 0x03fffb7776c88200 0x007fff6eeed91040 0x7fbfffffffe0e384 0xaff7fffffffc1c70

def z908 : W := mkw 0xe0bdd147e84db6f0 0x1c17ba28fd09b6de 0xf9fff387f8ffffff 0xff3ffe70ff1fffff

def z909 : W := mkw 0x24220c809d3be068 0x6484419013a77c0d 0xf5fe0f87ffffe07f 0x9ebfc1f0fffffc0f

def z910 : W := mkw 0xe800048889373cf9 0x9d0000911126e79f 0x80400000001f1c7b 0x500800000003e38f

def z911 : W := mkw 0x480995dda3771c59 0x890132bbb46ee38b 0xffffffffffff1c7f 0x5fffffffffffe38f

def z912 : W := mkw 0x24362ea2ddbbe168 0x6486c5d45bb77c2d 0xfdfe7f87ffffe3ff 0xbfbfcff0fffffc7f

def z913 : W := mkw 0x203dd006e80db6f0 0x0407ba00dd01b6de 0xf97ff007f81ffffb 0xff2ffe00ff03ffff

def z914 : W := mkw 0x5c7f6fe9005edb01 0x0b8fedfd200bdb60 0x7e7ffff8001fff83 0xefcfffff0003fff0

def z915 : W := mkw 0xa4b64e82ddbbe268 0x7496c9d05bb77c4d 0xf5fe0f87ffffe07f 0x9ebfc1f0fffffc0f

def z916 : W := mkw 0x035f6b7256c00000 0x006bed6e4ad80000 0x7fbfffffffe00004 0x0ff7fffffffc0000

def z917 : W := mkw 0xc989f17d22441f93 0x99313e2fa44883f2 0x0a01f07800001f80 0x61403e0f000003f0

def z918 : W := mkw 0x02ddd35762c00000 0x005bba6aec580000 0x7fbfffffffe00004 0x0ff7fffffffc0000

def z919 : W := mkw 0x0502bebc3f126dba 0xa0a057d787e24db7 0xdf27fffc7f10fffa 0xfbe4ffff8fe21fff

def z920 : W := mkw 0x00dffb6774800000 0x001bff6cee900000 0x7fbfffffffe00004 0x0ff7fffffffc0000

def z921 : W := mkw 0x1d422ff817b2490a 0xe3a845ff02f64921 0x06800ff807e00004 0x00d001ff00fc0000

def z922 : W := mkw 0x480905d983771c59 0x890120bb306ee38b 0xa6d80ffb87ff1c7f 0x54db01ff70ffe38f

def z923 : W := mkw 0x000004809d332068 0x2000009013a6640d 0xe5f80f87ffff007f 0x1cbf01f0ffffe00f

def z924 : W := mkw 0x0000048089332068 0x000000901126640d 0xf5fe0f87ffffe07f 0x9ebfc1f0fffffc0f

def z925 : W := mkw 0xc3dffb7776c00490 0x187bff6eeed80092 0x7fbfffffffe00004 0x0ff7fffffffc0000

def z926 : W := mkw 0x001f0b4254800000 0x0003e1684a900000 0x77bf8fffffe00004 0x0ef7f1fffffc0000

def z927 : W := mkw 0x0102bcbc3f326dba 0xa020579787e64db7 0xdfa7fffc7ff0fffe 0xfbf4ffff8ffe1fff

def z928 : W := mkw 0x03422b7256c00000 0x0068456e4ad80000 0x07800fffffe00004 0x00f001fffffc0000

def z929 : W := mkw 0x187f6d68001cdb00 0x030fedad00039b60 0x7e7ffc78001fff83 0xefcfff8f0003fff0

def z930 : W := mkw 0x20360c82dd3be068 0x2406c1905ba77c0d 0xf5fe0f87ffffe07f 0x9ebfc1f0fffffc0f

def z931 : W := mkw 0x1c7f6fe8013edb08 0x638fedfd0027db61 0x7e7ffff8001fff83 0xefcfffff0003fff0

def z932 : W := mkw 0x03ddf17762400000 0x007bbe2eec480000 0x7fbfffffffe00004 0x0ff7fffffffc0000

def z933 : W := mkw 0x00222c28001cdb00 0x0004458500039b60 0x5e67fc78001fff83 0xebccff8f0003fff0

def z934 : W := mkw 0x0102bc2c3c106db2 0x2020578587820db6 0xdf27fc7c7810fffa 0xfbe4ff8f8f021fff

def z935 : W := mkw 0x000b2c2800145900 0x0001658500028b20 0x7e7ffc78001fff83 0xefcfff8f0003fff0

def z936 : W := mkw 0x3c200488893ffffa 0xe78400911127ffff 0x80400000001ffffb 0xf00800000003ffff

def z937 : W := mkw 0x1c7f6fe8001edb00 0x038fedfd0003db60 0x7fffffff87ffff87 0xeffffffff0fffff0

def z938 : W := mkw 0x24200482ddbbe068 0x648400905bb77c0d 0xe5f80f87ffffe07f 0x9cbf01f0fffffc0f

def z939 : W := mkw 0x00140482c1330048 0x0002809058266009 0xf5fe0f87ffff007f 0x1ebfc1f0ffffe00f

def z940 : W := mkw 0x005feb7756c00000 0x000bfd6eead80000 0x7fbfffffffe00004 0x0ff7fffffffc0000

def z941 : W := mkw 0x03d67b7276c00000 0x007acf6e4ed80000 0x7fbe7fffffe00004 0x0ff7cffffffc0000

def z942 : W := mkw 0x4009815583651459 0x8801302ab06ca28b 0xe7f98fff87ff1c7f 0x5cff31fff0ffe38f

def z943 : W := mkw 0x1f422ff817d2490a 0xa3e845ff02fa4921 0x06800ff807e00004 0x00d001ff00fc0000

def z944 : W := mkw 0x0b422ff817f2490b 0xa16845ff02fe4921 0x06800ff807e00004 0x00d001ff00fc0000

def z945 : W := mkw 0x1c2024a8001edb00 0x038404950003db60 0x0a41f078001fff83 0xe1483e0f0003fff0

def z946 : W := mkw 0xfefd43c3c0cf9240 0x1fdfa8787819f248 0x20d8038380ef0005 0x041b0070701de000

def z947 : W := mkw 0x0342be3c3f906dba 0xa06857c787f20db7 0xdf27fc7c7f10fffa 0xfbe4ff8f8fe21fff

def z948 : W := mkw 0xe0bd5003e80db6f0 0x1c17aa007d01b6de 0xb85e7003f81ffffb 0xf70bce007f03ffff

def z949 : W := mkw 0xe4200488893ffffa 0xfc8400911127ffff 0x80400000001ffffb 0xf00800000003ffff

def z950 : W := mkw 0x24200488893be96a 0xe484009111277d2d 0x80400000001fe07b 0x900800000003fc0f

def z951 : W := mkw 0x7c7d43c3c0ef9241 0x4f8fa878781df248 0x20d8038380ef0005 0x041b0070701de000

def z952 : W := mkw 0x00020c8095330048 0x0000419012a66009 0xf5fe0f87ffff007f 0x1ebfc1f0ffffe00f

def z953 : W := mkw 0x0d022ff817f2490b 0xe1a045ff02fe4921 0x06800ff807e00004 0x00d001ff00fc0000

def z954 : W := mkw 0x0102bc3c37104d18 0x8020578786e209a3 0xdf27fc7c7f10fffa 0xfbe4ff8f8fe21fff

def z955 : W := mkw 0x1c7f6fe8149edb00 0x638fedfd0293db60 0x7e7ffff8001fff83 0xefcfffff0003fff0

def z956 : W := mkw 0xe0bdd207e88db6f0 0x1c17ba40fd11b6de 0xf9fff387f8ffffff 0xff3ffe70ff1fffff

def z957 : W := mkw 0x038bb97776c00000 0x0071772eeed80000 0x7fbfffffffe00004 0x0ff7fffffffc0000

def z958 : W := mkw 0xc3c9f17d22441f92 0x98793e2fa44883f2 0x0a01f07800001f80 0x61403e0f000003f0

def z959 : W := mkw 0x27fffb7776c88000 0x44ffff6eeed91000 0x7fbfffffffe00004 0x0ff7fffffffc0000

def z960 : W := mkw 0x1eff6feb54dedb00 0x03dfedfd6a9bdb60 0x7fffffffffffff87 0xeffffffffffffff0

def z961 : W := mkw 0x047f6fe8001ac900 0x008fedfd00035920 0x7e7ffff8001fff83 0xefcfffff0003fff0

def z962 : W := mkw 0xe2fdd147e84db6f0 0x1c5fba28fd09b6de 0xf97ff007f81ffffb 0xff2ffe00ff03ffff

def z963 : W := mkw 0xe0809017ffe124f9 0xfc101202fffc249f 0x81800007ffe0007c 0x10300000fffc000f

def z964 : W := mkw 0x17fffb7776ccd300 0x02ffff6eeed99a60 0x7fffffffffffff87 0xeffffffffffffff0

def z965 : W := mkw 0x000905c081330048 0x000120b810266009 0xe7f98fff87ff007f 0x1cff31fff0ffe00f

def z966 : W := mkw 0xe0b4d006e80db6f0 0x1c169a00dd01b6de 0xd967f004781ffffb 0xfb2cfe008f03ffff

def z967 : W := mkw 0x1c7d65e8001edb00 0x038facbd0003db60 0x7a7ff078001fff83 0xef4ffe0f0003fff0

def z968 : W := mkw 0xe0809017ea4124f0 0x1c101202fd48249e 0x81800007ffe0007c 0x10300000fffc000f

def z969 : W := mkw 0x24360e8addbbe868 0x6486c1d15bb77d0d 0xf7ff8ffffffffc7f 0xdefff1ffffffff8f

def z970 : W := mkw 0x0102bc3c3fb06dba 0xe020578787f60db7 0xdfa7fc7c7ff0fffe 0xfbf4ff8f8ffe1fff

def z971 : W := mkw 0x03dffb7776c00182 0x007bff6eeed80030 0x7fbfffffffe00384 0x2ff7fffffffc0070

def z972 : W := mkw 0x03cbf97536400000 0x00797f2ea6c80000 0x7fbfffffffe00004 0x0ff7fffffffc0000

def z973 : W := mkw 0x00209004280cb6b0 0x00041200850196d6 0xd967f004781ffffb 0xfb2cfe008f03ffff

def z974 : W := mkw 0x20160e82ddb32068 0x6402c1d05bb6640d 0xf5fe0f87ffff007f 0x1ebfc1f0ffffe00f

def z975 : W := mkw 0x00099004280434b0 0x0001320085008696 0xf97ff004781ffffb 0xff2ffe008f03ffff

def z976 : W := mkw 0x24360e82d5bb8048 0x4486c1d05ab77009 0xf5fe0f87ffff007f 0x1ebfc1f0ffffe00f

def z977 : W := mkw 0x4800849c83371c59 0x890010939066e38b 0xe7f98fff87ff1c7f 0x5cff31fff0ffe38f

def z978 : W := mkw 0x403dd005a80db6f0 0x0807ba00b501b6de 0xf97ff007f81ffffb 0xff2ffe00ff03ffff

def z979 : W := mkw 0x0009815582410040 0x0001302ab0482008 0xe7f98fff87ff007f 0x1cff31fff0ffe00f

def z980 : W := mkw 0x147f6e28001cdb00 0x028fedc500039b60 0x7e7ffc78001fff83 0xefcfff8f0003fff0

def z981 : W := mkw 0x0102b83c3e006db2 0xa020570787c00db6 0xdb27f07c7810fffa 0xfb64fe0f8f021fff

def z982 : W := mkw 0x4009849d83371c58 0x88013093b066e38b 0xe7f98fff87ff1c7f 0x5cff31fff0ffe38f

def z983 : W := mkw 0x085f6fe800165900 0x010bedfd0002cb20 0x7e7ffff8001fff83 0xefcfffff0003fff0

def z984 : W := mkw 0xc089d005a80536f0 0x18113a00b500a6de 0xf97ff007f81ffffb 0xff2ffe00ff03ffff

def z985 : W := mkw 0x34360e82ddbbe368 0x6686c1d05bb77c6d 0xf5fe0f87ffffe3ff 0xbebfc1f0fffffc7f

def z986 : W := mkw 0x24360e8addbbe968 0x6486c1d15bb77d2d 0xf5fe0f87ffffffff 0xfebfc1f0ffffffff

def z987 : W := mkw 0xa0bdd006680cb6b0 0x1417ba00cd0196d6 0xf97ff004781ffffb 0xff2ffe008f03ffff

def z988 : W := mkw 0xe0201000a80db6f0 0x1c0402001501b6de 0x98467000781ffffb 0xf308ce000f03ffff

def z989 : W := mkw 0x01023c283d106dba 0xa020478507a20db7 0xde27fc787810fffa 0xfbc4ff8f0f021fff

def z990 : W := mkw 0xeafd43c3c0ef9241 0x1d5fa878781df248 0x20d8038380ef0005 0x041b0070701de000

def z991 : W := mkw 0x4889d15d22441c11 0x89113a2ba4488382 0x0a01f07800001c00 0x41403e0f00000380

def z992 : W := mkw 0x24362eaaddbbe968 0x6486c5d55bb77d2d 0xf7fe0fffffffe07f 0x9effc1fffffffc0f

def z993 : W := mkw 0x1c6b6fe8001edb00 0x038d6dfd0003db60 0x0e41fff8001fff83 0xe1c83fff0003fff0

def z994 : W := mkw 0x480005d883771c59 0x890000bb106ee38b 0xe7f80fff87ff1c7f 0x5cff01fff0ffe38f

def z995 : W := mkw 0x83dffb7776c00280 0x107bff6eeed80050 0x7fbfffffffe00384 0x2ff7fffffffc0070

def z996 : W := mkw 0x24360e8addbbe96a 0xe486c1d15bb77d2d 0xf5fe0f87ffffe07f 0x9ebfc1f0fffffc0f

def z997 : W := mkw 0x01162a3256800000 0x0022c5464ad00000 0x77be0fffffe00004 0x0ef7c1fffffc0000

def z998 : W := mkw 0xe0bdd017ea0db6f0 0x1c17ba02fd41b6de 0xff7ffc7fff1ffffb 0xffefff8fffe3ffff

def z999 : W := mkw 0x24340682ddbbe068 0x648680d05bb77c0d 0xa1d80387ffffe07f 0x943b0070fffffc0f

def z1000 : W := mkw 0x0000049883330848 0x8000009310666109 0xe7f80fff87ff007f 0x1cff01fff0ffe00f

def z1001 : W := mkw 0x27e9f5f5ab7be068 0x64fd3ebeb56f7c0d 0x8a41f078001fe07b 0x91483e0f0003fc0f

def z1002 : W := mkw 0xe2fdd207e88db6f0 0x1c5fba40fd11b6de 0xf97ff007f81ffffb 0xff2ffe00ff03ffff

def z1003 : W := mkw 0xe1809017ea0124f2 0x9c301202fd40249e 0x81000007f8000078 0x10200000ff00000f

def z1004 : W := mkw 0x0009915522400000 0x0001322aa4480000 0x7fbfffffffe00004 0x0ff7fffffffc0000

def z1005 : W := mkw 0x087f6fe8001e9a00 0x010fedfd0003d340 0x7e7ffff8001fff83 0xefcfffff0003fff0

def z1006 : W := mkw 0x080985dc83371c58 0x810130bb9066e38b 0xe7f98fff87ff1c7f 0x5cff31fff0ffe38f

def z1007 : W := mkw 0xe0bd4003c80db260 0x1c17a8007901b64c 0xf97ff007f81ffffb 0xff2ffe00ff03ffff

def z1008 : W := mkw 0x0102b83c3e002db2 0x8020570787c005b6 0xdf27fc7c7f10fffa 0xfbe4ff8f8fe21fff

def z1009 : W := mkw 0x080985dd03561c18 0x810130bba06ac383 0xe7f98fff87ff1c7f 0x5cff31fff0ffe38f

def z1010 : W := mkw 0xe0809017ea4124f1 0x9c101202fd48249e 0x81000007f8000078 0x10200000ff00000f

def z1011 : W := mkw 0x24360e82ddbbe068 0x6486c1d05bb77c0d 0xfdffff87ffffffff 0xffbffff0ffffffff

def z1012 : W := mkw 0x03dffb7776c00490 0x007bff6eeed80092 0x7fbfffffffe01f84 0x6ff7fffffffc03f0

def z1013 : W := mkw 0x4800048889373cf9 0x890000911126e79f 0x80400000001ffffb 0xf00800000003ffff

def z1014 : W := mkw 0x0102b8343e0065b2 0x2020570687c00cb6 0xdf27fc7c7f10fffa 0xfbe4ff8f8fe21fff

def z1015 : W := mkw 0x4bdffb7776c41001 0x097bff6eeed88200 0x7fbfffffffe00004 0x0ff7fffffffc0000

def z1016 : W := mkw 0x05022cb81732490a 0xe0a0459702e64921 0x06000c7807000000 0x00c0018f00e00000

def z1017 : W := mkw 0x083d4148000c9a00 0x0107a82900019340 0x7a7ff078001fff83 0xef4ffe0f0003fff0

def z1018 : W := mkw 0x24362ea2ddbbe068 0x6486c5d45bb77c0d 0xffffffffffffe07f 0x9ffffffffffffc0f

def z1019 : W := mkw 0x24360a82dcaba060 0x4486c1505b95740c 0xf5fe0f87ffffe07f 0x9ebfc1f0fffffc0f

def z1020 : W := mkw 0xe0bdd017ea4db6f0 0x1c17ba02fd49b6de 0xf9fff007ffffffff 0xff3ffe00ffffffff

def z1021 : W := mkw 0x1c7f6fe8011edb08 0x038fedfd0023db61 0xff7ffffc071ffffb 0xffefffff80e3ffff

def z1022 : W := mkw 0x5c0985dd83775d59 0x8b8130bbb06eebab 0xe7f98fff87ff1c7f 0x5cff31fff0ffe38f

def z1023 : W := mkw 0xfc200488893ffff9 0x9f8400911127ffff 0x80400000001ffffb 0xf00800000003ffff

def z1024 : W := mkw 0x20340482ddbba068 0x640680905bb7740d 0xf5fe0f87ffffe07f 0x9ebfc1f0fffffc0f

def z1025 : W := mkw 0xe3809017ffc124fa 0xbc701202fff8249f 0x81800007ffe0007c 0x10300000fffc000f

def z1026 : W := mkw 0x480981d582671451 0x0901303ab04ce28a 0xe7f98fff87ff1c7f 0x5cff31fff0ffe38f

def z1027 : W := mkw 0x047f6fe0001ed200 0x008fedfc0003da40 0x7e7ffff8001fff83 0xefcfffff0003fff0

def z1028 : W := mkw 0x480985d583771049 0x090130bab06ee209 0xe7f98fff87ff007f 0x1cff31fff0ffe00f

def z1029 : W := mkw 0xc889c5dd83771e59 0x991138bbb06ee3cb 0xe7f98fff87ff1c7f 0x5cff31fff0ffe38f

def z1030 : W := mkw 0x0382bc3d3f506dba 0xa0705787a7ea0db7 0xdf27fc7c7f10fffa 0xfbe4ff8f8fe21fff

def z1031 : W := mkw 0x6800048889373c79 0xed0000911126e78f 0x80400000001f1c7b 0x500800000003e38f

def z1032 : W := mkw 0x03d6fa3676800000 0x007adf46ced00000 0x7fbfffffffe00004 0x0ff7fffffffc0000

def z1033 : W := mkw 0x1c7f6fea549edb00 0x038fedfd4a93db60 0x7e7ffff8781fff83 0xefcfffff0f03fff0

def z1034 : W := mkw 0x019ffa3776800000 0x0033ff46eed00000 0x7fbfffffffe00004 0x0ff7fffffffc0000

def z1035 : W := mkw 0x1c422ff817f24909 0xe38845ff02fe4921 0x06800ff807e00004 0x00d001ff00fc0000

def z1036 : W := mkw 0x4009855d83551c58 0x880130abb06aa38b 0xe7f98fff87ff1c7f 0x5cff31fff0ffe38f

def z1037 : W := mkw 0x0000b02c28002db0 0x00001605850005b6 0xdb27f07c7810fffa 0xfb64fe0f8f021fff

def z1038 : W := mkw 0x24360a82ddaba068 0x6486c1505bb5740d 0xf5fe0f87ffef007d 0x1ebfc1f0fffde00f

def z1039 : W := mkw 0xa0b4d006e809a6f0 0x14169a00dd0134de 0xf97ff007f81ffffb 0xff2ffe00ff03ffff

def z1040 : W := mkw 0x20209004a809a4f0 0x040412009501349e 0xd967f004781ffffb 0xfb2cfe008f03ffff

def z1041 : W := mkw 0x43dffb7776c00411 0x887bff6eeed80082 0x7fbfffffffe00004 0x0ff7fffffffc0000

def z1042 : W := mkw 0x1542be3c3f106dba 0xa2a857c787e20db7 0xdf27fc7c7f10fffa 0xfbe4ff8f8fe21fff

def z1043 : W := mkw 0x3c7d43c2c00f9240 0x078fa8785801f248 0x20580383800f0001 0x040b00707001e000

def z1044 : W := mkw 0x4889d5dda3771c59 0x89113abbb46ee38b 0xeff9ffff87ff1c7f 0x5dff3ffff0ffe38f

def z1045 : W := mkw 0x20bdd007e80db260 0x0417ba00fd01b64c 0xf97ff007f81ffffb 0xff2ffe00ff03ffff

def z1046 : W := mkw 0xa4360e82ddbbe2e8 0x7486c1d05bb77c5d 0xf5fe0f87ffffe3ff 0xbebfc1f0fffffc7f

def z1047 : W := mkw 0x03df7b6274800000 0x007bef6c4e900000 0x7fbfffffffe00004 0x0ff7fffffffc0000

def z1048 : W := mkw 0x080905d883771849 0x810120bb106ee309 0xe7f98fff87ff1c7f 0x5cff31fff0ffe38f

def z1049 : W := mkw 0x0c3f4fc8001eda00 0x0187e9f90003db40 0x7e7ffff8001fff83 0xefcfffff0003fff0

def z1050 : W := mkw 0xe0bdd007e86db6f1 0x1c17ba00fd0db6de 0xf9fff007f8ffffff 0xff3ffe00ff1fffff

def z1051 : W := mkw 0x00029c1c3f106cb8 0xa000538387e20d97 0xdf27fc7c7f10fffa 0xfbe4ff8f8fe21fff

def z1052 : W := mkw 0x409dd007e80534f0 0x0813ba00fd00a69e 0xf97ff007f81ffffb 0xff2ffe00ff03ffff

def z1053 : W := mkw 0x35767a227c88e3a2 0x66aecf444f911c74 0x180670007800e380 0xa300ce000f001c70

def z1054 : W := mkw 0x0102b83436000000 0x0020570686c00000 0x7fbfffffffe00004 0x0ff7fffffffc0000

def z1055 : W := mkw 0xe8bd4143c04d9241 0x1d17a8287809b248 0x20580003800f0001 0x040b00007001e000

def z1056 : W := mkw 0x24360a02dc89e060 0x6486c1405b913c0c 0xf5fe0f87ffffe07f 0x9ebfc1f0fffffc0f

def z1057 : W := mkw 0x034bbb7536c00000 0x0069776ea6d80000 0x7fbfffffffe00004 0x0ff7fffffffc0000

def z1058 : W := mkw 0x080905c800161800 0x010120b90002c300 0x7e7ffff8001fff83 0xefcfffff0003fff0

def z1059 : W := mkw 0x0102be3c3f906dba 0xa02057c787f20db7 0xdfa7fffc7ff0fffe 0xfbf4ffff8ffe1fff

def z1060 : W := mkw 0x080985dd83730849 0x810130bbb06e6109 0xe7f98fff87ff007f 0x1cff31fff0ffe00f

def z1061 : W := mkw 0x34762a225c88e120 0x668ec5444b911c24 0x100600007800e000 0x8200c0000f001c00

def z1062 : W := mkw 0x00168a1656800000 0x0002d142cad00000 0x77bf8fffffe00004 0x0ef7f1fffffc0000

def z1063 : W := mkw 0x24766a225c88e020 0x648ecd444b911c04 0x180670007800e000 0x8300ce000f001c00

def z1064 : W := mkw 0x00000482d5b30048 0x000000905ab66009 0xe5f80f87ffff007f 0x1cbf01f0ffffe00f

def z1065 : W := mkw 0x24360e82dc9be060 0x0486c1d05b937c0c 0xf5fe0f87ffffe07f 0x9ebfc1f0fffffc0f

def z1066 : W := mkw 0x480085dd83730c59 0x890010bbb06e618b 0xe7f80fff87ff007f 0x1cff01fff0ffe00f

def z1067 : W := mkw 0x00022ca800124900 0x0000459500024920 0x7e7ffff8001fff83 0xefcfffff0003fff0

def z1068 : W := mkw 0x00009004a80124f0 0x000012009500249e 0xf97ff007f81ffffb 0xff2ffe00ff03ffff

def z1069 : W := mkw 0x015ffb7676800000 0x002bff6eced00000 0x7fbfffffffe00004 0x0ff7fffffffc0000

def z1070 : W := mkw 0x17fffb7776c88200 0x02ffff6eeed91040 0x7fbfffffffe00004 0x0ff7fffffffc0000

def z1071 : W := mkw 0x1c7f6fe8007edb01 0x038fedfd000fdb60 0x7efffff800ffff87 0xefdfffff001ffff0

def z1072 : W := mkw 0x003f6820000c9200 0x0007ed0400019240 0x7e7ffc78001fff83 0xefcfff8f0003fff0

def z1073 : W := mkw 0x080005c881330848 0x010000b910266109 0xe7f80fff87ff007f 0x1cff01fff0ffe00f

def z1074 : W := mkw 0x580985dd83771f59 0x8b0130bbb06ee3eb 0xe7f98fff87ff1fff 0x7cff31fff0ffe3ff

def z1075 : W := mkw 0x2c200488893ff868 0x658400911127ff0d 0x80400000001ffc7b 0xd00800000003ff8f

def z1076 : W := mkw 0x4ac9c5dd83771c59 0x895938bbb06ee38b 0xe7f98fff87ff1c7f 0x5cff31fff0ffe38f

def z1077 : W := mkw 0x03df7b7376c00000 0x007bef6e6ed80000 0x3e9e7ffbffe00004 0x07d3cfff7ffc0000

def z1078 : W := mkw 0x0102bc3c3f102cb8 0x8020578787e20597 0xdf27fc7c7f10fffa 0xfbe4ff8f8fe21fff

def z1079 : W := mkw 0x4809c5dd83771e59 0x890138bbb06ee3cb 0xeff9ffff87ff1fff 0x7dff3ffff0ffe3ff

def z1080 : W := mkw 0x4909915d22441c93 0x8921322ba4488392 0x0201807800001c00 0x4040300f00000380

def z1081 : W := mkw 0xf8fdd147e80db6f0 0x1f1fba28fd01b6de 0xf97ff007f81ffffb 0xff2ffe00ff03ffff

def z1082 : W := mkw 0xe3809017ffe124f9 0x9c701202fffc249f 0x81800007ffe0007c 0x10300000fffc000f

def z1083 : W := mkw 0x20000082dda32068 0x640000105bb4640d 0xa1d80387ffef007d 0x143b0070fffde00f

def z1084 : W := mkw 0x1c6965e8001edb00 0x038d2cbd0003db60 0x6e79fff8001fff83 0xedcf3fff0003fff0

def z1085 : W := mkw 0x0102bc343f1064b8 0x2020578687e20c97 0xdf27fc7c7f10fffa 0xfbe4ff8f8fe21fff

def z1086 : W := mkw 0x34766eaaddbbeb68 0x668ecdd55bb77d6d 0xffffffffffffffff 0xffffffffffffffff

def z1087 : W := mkw 0xe4bdd207e88db6f0 0x5c97ba40fd11b6de 0xf97ff007f81ffffb 0xff2ffe00ff03ffff

def z1088 : W := mkw 0x0102bcbc3f126dba 0xa020579787e24db7 0xff7ffffc7f1ffffb 0xffefffff8fe3ffff

def z1089 : W := mkw 0xe0fdd347e80db6f0 0x1c1fba68fd01b6de 0xf97ff387f81ffffb 0xff2ffe70ff03ffff

def z1090 : W := mkw 0xe03d4002c80db6f0 0x1c07a8005901b6de 0xf97ff007f81ffffb 0xff2ffe00ff03ffff

def z1091 : W := mkw 0x6c200488893ffdfb 0xed8400911127ffbf 0x80400000001ffffb 0xf00800000003ffff

def z1092 : W := mkw 0x18696168000c9b00 0x030d2c2d00019360 0x0a41f078001fff83 0xe1483e0f0003fff0

def z1093 : W := mkw 0x0100b03c3f002dba 0xa020160787e005b7 0xdb27f07c7f10fffa 0xfb64fe0f8fe21fff

def z1094 : W := mkw 0x4102bc3d3f506dbb 0xa8205787a7ea0db7 0xdf27fc7c7f10fffa 0xfbe4ff8f8fe21fff

def z1095 : W := mkw 0x34762ea2ddbbe168 0x668ec5d45bb77c2d 0xf5fe0f87ffffe07f 0x9ebfc1f0fffffc0f

def z1096 : W := mkw 0x007f6f68001cdb00 0x000feded00039b60 0x7e7ffff8001fff83 0xefcfffff0003fff0

def z1097 : W := mkw 0x13dffb7776c00300 0x027bff6eeed80060 0x7fbfffffffe00384 0x2ff7fffffffc0070

def z1098 : W := mkw 0x09022df81712490a 0xa12045bf02e24921 0x06000ff807000000 0x00c001ff00e00000

def z1099 : W := mkw 0xa0bd5002e80db2e0 0x1417aa005d01b65c 0xf97ff007f81ffffb 0xff2ffe00ff03ffff

def z1100 : W := mkw 0x03c2bb7776c00000 0x0078576eeed80000 0x5fa7ffffffe00004 0x0bf4fffffffc0000

def z1101 : W := mkw 0x21009014bf2124fa 0xe420120297e4249f 0x810000047f000078 0x102000008fe0000f

def z1102 : W := mkw 0x001d815742400000 0x0003b02ae8480000 0x77bf8fffffe00004 0x0ef7f1fffffc0000

def z1103 : W := mkw 0x1c7d47c8001e9a00 0x038fa8f90003d340 0x7e7ffff8001fff83 0xefcfffff0003fff0

def z1104 : W := mkw 0x0102b83c3f006dba 0xa020570787e00db7 0x9b07f07c7f00fff8 0xf360fe0f8fe01fff

def z1105 : W := mkw 0x03ddd35776c00000 0x007bba6aeed80000 0x67b98fffffe00004 0x0cf731fffffc0000

def z1106 : W := mkw 0x0502bcbc3f326dba 0xe0a0579787e64db7 0xdf27fc7c7f10fffa 0xfbe4ff8f8fe21fff

def z1107 : W := mkw 0x0002bc3c2b106db8 0x8000578785620db7 0xdf27fc7c7f10fffa 0xfbe4ff8f8fe21fff

def z1108 : W := mkw 0x43c9f17522441410 0x08793e2ea4488282 0x0a01f07800001c00 0x41403e0f00000380

def z1109 : W := mkw 0x0000849483330048 0x0000109290666009 0xe7f98fff87ff007f 0x1cff31fff0ffe00f

def z1110 : W := mkw 0xb7f67a227c88e3a0 0x16fecf444f911c74 0x180670007800e380 0xa300ce000f001c70

def z1111 : W := mkw 0x24364e82ddbbe268 0x6486c9d05bb77c4d 0xfdfe7f87ffffe3ff 0xbfbfcff0fffffc7f

def z1112 : W := mkw 0x5bc9f17d22441f11 0x8b793e2fa44883e2 0x0a01f07800001f80 0x61403e0f000003f0

def z1113 : W := mkw 0x4b8995dda3771c59 0x897132bbb46ee38b 0xe7f98fff87ff1c7f 0x5cff31fff0ffe38f

def z1114 : W := mkw 0x000b895516400000 0x0001712aa2c80000 0x77bf8fffffe00004 0x0ef7f1fffffc0000

def z1115 : W := mkw 0xe1809017ffa124fa 0xfc301202fff4249f 0x81800007ffe0007c 0x10300000fffc000f

def z1116 : W := mkw 0x03fffb7776c88000 0x007fff6eeed91000 0x7fffffffffffe007 0x8ffffffffffffc00

def z1117 : W := mkw 0x003d4000080cb220 0x0007a80001019644 0xf97ff004781ffffb 0xff2ffe008f03ffff

def z1118 : W := mkw 0x1f422ff817f24909 0x83e845ff02fe4921 0x06800ff807e00004 0x00d001ff00fc0000

def z1119 : W := mkw 0x00160b5256c00000 0x0002c16a4ad80000 0x77be0fffffe00004 0x0ef7c1fffffc0000

def z1120 : W := mkw 0x2c200488893be869 0xe584009111277d0d 0x80400000001fe07b 0x900800000003fc0f

def z1121 : W := mkw 0x003d4408001c9a00 0x0007a88100039340 0x7e7ffc78001fff83 0xefcfff8f0003fff0

def z1122 : W := mkw 0x09022cb81732490b 0xa120459702e64921 0x06000c7807000000 0x00c0018f00e00000

def z1123 : W := mkw 0x20020c82ddb36068 0x640041905bb66c0d 0xf5fe0f87ffffe07f 0x9ebfc1f0fffffc0f

def z1124 : W := mkw 0x480985dd82571c50 0x090130bbb04ae38a 0xe7f98fff87ff1c7f 0x5cff31fff0ffe38f

def z1125 : W := mkw 0x480905c881371c59 0x890120b91026e38b 0xe7f98fff87ff1c7f 0x5cff31fff0ffe38f

def z1126 : W := mkw 0x0102bc3c3f106dba 0xa020578787e20db7 0xffbffffffff0fffe 0xfff7fffffffe1fff

def z1127 : W := mkw 0x1c7d63e8000e9b00 0x038fac7d0001d360 0x7a7ff3f8001fff83 0xef4ffe7f0003fff0

def z1128 : W := mkw 0xe0bdd017ea4db6f1 0x9c17ba02fd49b6de 0xf97ff007f81ffffb 0xff2ffe00ff03ffff

def z1129 : W := mkw 0x03dffb7776c00000 0x007bff6eeed80000 0x27980fffffe00004 0x04f301fffffc0000

def z1130 : W := mkw 0x480905d983771849 0x890120bb306ee309 0xe7f80fff87ff007f 0x1cff01fff0ffe00f

def z1131 : W := mkw 0x41009015bf0124fa 0xa8201202b7e0249f 0x81000007ff000078 0x10200000ffe0000f

def z1132 : W := mkw 0x3efd43c3c0ef9240 0x47dfa878781df248 0x20d8038380ef0005 0x041b0070701de000

def z1133 : W := mkw 0x24360e82c93be068 0x0486c1d059277c0d 0xf5fe0f87ffffe07f 0x9ebfc1f0fffffc0f

def z1134 : W := mkw 0x1cff6feb401edb00 0x039fedfd6803db60 0x7e7ffffb801fff83 0xefcfffff7003fff0

def z1135 : W := mkw 0x00160a02d4810040 0x0002c1405a902008 0xf5fe0f87ffff007f 0x1ebfc1f0ffffe00f

def z1136 : W := mkw 0xe1809017fe0124f0 0x1c301202ffc0249e 0x81000007ff000078 0x10200000ffe0000f

def z1137 : W := mkw 0x5949f17d22441f93 0x8b293e2fa44883f2 0x0a01f07800001f80 0x61403e0f000003f0

def z1138 : W := mkw 0x4809915d22441c91 0x8901322ba4488392 0x0a01f07800001f80 0x61403e0f000003f0

def z1139 : W := mkw 0x490995dda3771cdb 0x892132bbb46ee39b 0xe7f98fff87ff1c7f 0x5cff31fff0ffe38f

def z1140 : W := mkw 0xe0bdd007e80db6f0 0x1c17ba00fd01b6de 0x9847f000781ffffb 0xf308fe000f03ffff

def z1141 : W := mkw 0xe2fd4143c04d9240 0x1c5fa8287809b248 0x20580003800f0001 0x040b00007001e000

def z1142 : W := mkw 0x07fffb7776c8c000 0x00ffff6eeed91800 0x7fbfffffffe0e004 0x8ff7fffffffc1c00

def z1143 : W := mkw 0xd8c9f17d22441f91 0x9b193e2fa44883f2 0x0a01f07800001f80 0x61403e0f000003f0

def z1144 : W := mkw 0xc88995dda3771cd9 0x991132bbb46ee39b 0xe7f98fff87ff1c7f 0x5cff31fff0ffe38f

def z1145 : W := mkw 0x23f67a227c88a020 0x047ecf444f911404 0x180670007800e000 0x8300ce000f001c00

def z1146 : W := mkw 0xe8bd41c3c00f9240 0x1d17a8387801f248 0x20580383800f0001 0x040b00707001e000

def z1147 : W := mkw 0x24340682ddbba068 0x648680d05bb7740d 0xe5f80f87ffff007f 0x1cbf01f0ffffe00f

def z1148 : W := mkw 0xe8200488893ffffb 0xbd0400911127ffff 0x80400000001ffffb 0xf00800000003ffff

def z1149 : W := mkw 0x1c7f6fea401edb00 0x038fedfd4803db60 0x7f7ffffff81fff83 0xefefffffff03fff0

def z1150 : W := mkw 0xe0bd5002e80db6f0 0x1c17aa005d01b6de 0xf87ff000781ffffb 0xff0ffe000f03ffff

def z1151 : W := mkw 0x0502be3c3f906dba 0xe0a057c787f20db7 0xdf27fc7c7f10fffa 0xfbe4ff8f8fe21fff

def z1152 : W := mkw 0x05022eb81712490a 0xa0a045d702e24921 0x06000ff807000000 0x00c001ff00e00000

def z1153 : W := mkw 0x00362c280018c900 0x0006c58500031920 0x7e7ffc78001fff83 0xefcfff8f0003fff0

def z1154 : W := mkw 0x00160e82ddb36068 0x2002c1d05bb66c0d 0xf5fe0f87ffffe07f 0x9ebfc1f0fffffc0f

def z1155 : W := mkw 0x1f422ff817f24908 0x63e845ff02fe4921 0x06800ff807e00004 0x00d001ff00fc0000

def z1156 : W := mkw 0x1c7f6fe8013edb09 0x838fedfd0027db61 0x7e7ffff8001fff83 0xefcfffff0003fff0

def z1157 : W := mkw 0x4800048889373cfb 0xa90000911126e79f 0x80400000001f1c7b 0x500800000003e38f

def z1158 : W := mkw 0x603d9007e80db4f0 0x0c07b200fd01b69e 0xf97ff007f81ffffb 0xff2ffe00ff03ffff

def z1159 : W := mkw 0x0002bc2c29106dba 0xa000578585220db7 0xdf27fc7c7810fffa 0xfbe4ff8f8f021fff

def z1160 : W := mkw 0x4809815d82451c51 0x8901302bb048a38a 0xe7f98fff87ff1c7f 0x5cff31fff0ffe38f

def z1161 : W := mkw 0x039f9b5776c00000 0x0073f36aeed80000 0x77bf8fffffe00004 0x0ef7f1fffffc0000

def z1162 : W := mkw 0x4800048889377c79 0xa90000911126ef8f 0x80400000001ffc7b 0xd00800000003ff8f

def z1163 : W := mkw 0x37f67a227c88e320 0x66fecf444f911c64 0x180670007800e380 0xa300ce000f001c70

def z1164 : W := mkw 0xe3809017ea4124f0 0x1c701202fd48249e 0x81000007f8000078 0x10200000ff00000f

def z1165 : W := mkw 0x07dffb7776c04000 0x60fbff6eeed80800 0x7fbfffffffe00004 0x0ff7fffffffc0000

def z1166 : W := mkw 0xe0299005a80db6f0 0x1c053200b501b6de 0xf97ff007f81ffffb 0xff2ffe00ff03ffff

def z1167 : W := mkw 0x03dffb7776c00000 0x007bff6eeed80000 0x7fbffffffff0ff86 0xeff7fffffffe1ff0

def z1168 : W := mkw 0x0002b824280024b0 0x0000570485000496 0xdf27fc7c7810fffa 0xfbe4ff8f8f021fff

def z1169 : W := mkw 0x000005d083730048 0x000000ba106e6009 0xe7f80fff87ff007f 0x1cff01fff0ffe00f

def z1170 : W := mkw 0x03dffb7776c04100 0x007bff6eeed80820 0x7fbfffffffe0e384 0xaff7fffffffc1c70

def z1171 : W := mkw 0x1c622fe8001edb00 0x038c45fd0003db60 0x5e67fff8001fff83 0xebccffff0003fff0

def z1172 : W := mkw 0xc80985dd83771ed9 0x990130bbb06ee3db 0xe7f98fff87ff1fff 0x7cff31fff0ffe3ff

def z1173 : W := mkw 0x0902bcbc3f326dbb 0xa120579787e64db7 0xdf27fc7c7f10fffa 0xfbe4ff8f8fe21fff

def z1174 : W := mkw 0x1c7f6fea55bedb08 0x638fedfd4ab7db61 0x7fffffffffffff87 0xeffffffffffffff0

def z1175 : W := mkw 0xfcfd43c3c06f9241 0x1f9fa878780df248 0x20d8038380ef0005 0x041b0070701de000

def z1176 : W := mkw 0x4c0985dd83775c59 0xe98130bbb06eeb8b 0xe7f98fff87ff1c7f 0x5cff31fff0ffe38f

def z1177 : W := mkw 0xdcff6fe9001edb00 0x1b9fedfd2003db60 0x7e7ffff8001fff83 0xefcfffff0003fff0

def z1178 : W := mkw 0xe0bdd007e80db6f0 0x1c17ba00fd01b6de 0xfdffff87ffffffff 0xffbffff0ffffffff

def z1179 : W := mkw 0x24360e82ddbbe1ea 0x6486c1d05bb77c3d 0xf5fe0f87ffffe3ff 0xbebfc1f0fffffc7f

def z1180 : W := mkw 0x1c7f6fea409edb00 0x038fedfd4813db60 0x7efffffb80ffff87 0xefdfffff701ffff0

def z1181 : W := mkw 0x25362ea2ddbbe16a 0x64a6c5d45bb77c2d 0xf5fe0f87ffffe07f 0x9ebfc1f0fffffc0f

def z1182 : W := mkw 0x1c7d67e8001edb00 0x038facfd0003db60 0x2a59f3f8001fff83 0xe54b3e7f0003fff0

def z1183 : W := mkw 0x4909b17d22441c11 0x8921362fa4488382 0x0a01f07800001c00 0x41403e0f00000380

def z1184 : W := mkw 0x5c200488893ffffb 0xab8400911127ffff 0x80400000001ffffb 0xf00800000003ffff

def z1185 : W := mkw 0x03fffb7776cc9200 0x007fff6eeed99240 0x7fffffffffef0005 0x0ffffffffffde000

def z1186 : W := mkw 0x0000048889336dfa 0xa000009111266dbf 0x80400000001ffffb 0xf00800000003ffff

def z1187 : W := mkw 0x0102bc3d3f506dba 0xa0205787a7ea0db7 0xdfa7fc7ffff0fffe 0xfbf4ff8ffffe1fff

def z1188 : W := mkw 0x1c2b2de8001edb00 0x038565bd0003db60 0x7e7ffff8001fff83 0xefcfffff0003fff0

def z1189 : W := mkw 0xf4fdd207e80db6f0 0x1e9fba40fd01b6de 0xf97ff007f81ffffb 0xff2ffe00ff03ffff

def z1190 : W := mkw 0x4b89915d22441c11 0x8971322ba4488382 0x0201807800001c00 0x4040300f00000380

def z1191 : W := mkw 0x1c362ea8001edb00 0x0386c5d50003db60 0x7e7ffff8001fff83 0xefcfffff0003fff0

def z1192 : W := mkw 0x1c7f6be8000edb00 0x038fed7d0001db60 0x3a5ff3f8000fff81 0xe74bfe7f0001fff0

def z1193 : W := mkw 0x480995dda3771cd9 0x890132bbb46ee39b 0xeff9ffff87ff1fff 0x7dff3ffff0ffe3ff

def z1194 : W := mkw 0xb4f67a227c88e3a0 0x769ecf444f911c74 0x180670007800e380 0xa300ce000f001c70

def z1195 : W := mkw 0x04360e809d3be068 0x2086c1d013a77c0d 0xf5fe0f87ffffe07f 0x9ebfc1f0fffffc0f

def z1196 : W := mkw 0xe2fdd357eacdb6f0 0x1c5fba6afd59b6de 0xffffffffffffffff 0xffffffffffffffff

def z1197 : W := mkw 0x003490042808a4b0 0x0006920085011496 0xf97ff004781ffffb 0xff2ffe008f03ffff

def z1198 : W := mkw 0x1f7f6fe8149edb00 0x03efedfd0293db60 0x7e7ffff8001fff83 0xefcfffff0003fff0

def z1199 : W := mkw 0xecbd43c3c0ef9241 0x5d97a878781df248 0x20d8038380ef0005 0x041b0070701de000

def z1200 : W := mkw 0xcbc9f17d22441e91 0x99793e2fa44883d2 0x0a01f07800001f80 0x61403e0f000003f0

def z1201 : W := mkw 0x3c200488893be968 0x6784009111277d2d 0x80400000001fe07b 0x900800000003fc0f

def z1202 : W := mkw 0x0109915536400000 0x0021322aa6c80000 0x67b98fffffe00004 0x0cf731fffffc0000

def z1203 : W := mkw 0x0102bc3c2a106db2 0x8020578785420db6 0xdf27fc7c7810fffa 0xfbe4ff8f8f021fff

def z1204 : W := mkw 0x0102bc3c3f706dbb 0xa020578787ee0db7 0xdfa7fc7c7ff0fffe 0xfbf4ff8f8ffe1fff

def z1205 : W := mkw 0x68200488893fbc79 0x8d0400911127f78f 0x80400000001ffc7b 0xd00800000003ff8f

def z1206 : W := mkw 0x24766ea2ddbbe068 0x648ecdd45bb77c0d 0xfdfe7f87ffffe07f 0x9fbfcff0fffffc0f

def z1207 : W := mkw 0x187f6b68000c9b00 0x030fed6d00019360 0x7e7ffff8001fff83 0xefcfffff0003fff0

def z1208 : W := mkw 0x1eff6fe9005edb00 0x03dfedfd200bdb60 0x7e7ffff8001fff83 0xefcfffff0003fff0

def z1209 : W := mkw 0xfc200488893ffff8 0x7f8400911127ffff 0x80400000001ffffb 0xf00800000003ffff

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkA : List (List (List (ℕ × List W))) :=
  [[[(1,[z0,z1,z2,z3,z4,z5]),(0,[z6,z0,z1,z2,z4,z7,z8]),(0,[z9,z0,z10,z1,z2,z5,z8]),(0,[z11,z0,z1,z2,z4,z5,z8])],[(0,[z0,z1,z2,z4,z5,z12,z8]),(0,[z0,z1,z2,z4,z5,z13,z8]),(0,[z0,z1,z2,z4,z14,z5,z8]),(0,[z0,z15,z2,z4,z5,z16,z8]),(0,[z0,z1,z2,z17,z4,z8,z18])],[(1,[z1,z2,z4,z5,z8,z19]),(0,[z0,z1,z20,z2,z21,z5,z8]),(0,[z0,z1,z2,z4,z22,z5,z8])],[(0,[z0,z1,z2,z4,z5,z23,z8]),(0,[z24,z0,z1,z2,z25,z5,z8]),(0,[z0,z1,z2,z26,z4,z5,z8]),(0,[z0,z1,z2,z27,z4,z5,z8]),(0,[z0,z1,z28,z2,z4,z29,z8])],[(0,[z0,z1,z2,z30,z4,z5,z8]),(0,[z0,z1,z2,z4,z31,z5,z8])],[(0,[z0,z1,z2,z4,z32,z33,z8]),(0,[z0,z1,z2,z4,z34,z5,z8]),(0,[z35,z0,z1,z2,z4,z5,z8])],[(0,[z0,z1,z2,z4,z5,z36,z8]),(0,[z37,z38,z1,z2,z4,z5,z8]),(0,[z0,z1,z39,z2,z4,z5,z8]),(0,[z0,z1,z40,z2,z4,z5,z8]),(0,[z0,z1,z2,z4,z5,z41,z8])],[(0,[z0,z2,z4,z42,z5,z7,z8]),(0,[z0,z1,z28,z2,z43,z5,z8])]],
   [[(0,[z0,z1,z2,z4,z5,z44,z8]),(0,[z24,z0,z1,z2,z45,z5,z8])],[(0,[z0,z1,z2,z46,z4,z5,z8]),(0,[z0,z1,z2,z4,z5,z47,z8]),(0,[z0,z1,z48,z2,z4,z5,z8]),(0,[z49,z50,z0,z1,z4,z5,z8]),(0,[z0,z1,z2,z4,z51,z5,z8]),(0,[z0,z52,z1,z2,z4,z53,z8])],[(0,[z54,z0,z1,z55,z4,z5,z8]),(0,[z56,z0,z1,z2,z45,z5,z8]),(0,[z0,z1,z2,z4,z57,z5,z8]),(0,[z0,z1,z2,z58,z4,z5,z8]),(0,[z59,z0,z1,z2,z4,z5,z8]),(0,[z0,z1,z2,z60,z4,z5,z8])],[(0,[z61,z0,z1,z62,z4,z5,z8]),(0,[z0,z1,z2,z4,z5,z8,z63]),(0,[z64,z0,z1,z2,z4,z5,z65]),(0,[z0,z1,z20,z21,z4,z5,z8]),(0,[z66,z0,z1,z2,z4,z5,z8]),(0,[z67,z0,z1,z2,z4,z5,z8])],[(0,[z54,z0,z1,z68,z4,z5,z8]),(0,[z69,z0,z1,z2,z4,z5,z8]),(0,[z0,z1,z2,z4,z5,z8,z70]),(0,[z0,z1,z2,z4,z71,z5,z8]),(0,[z0,z1,z62,z28,z4,z5,z8]),(0,[z0,z72,z1,z2,z4,z5,z8]),(0,[z0,z1,z2,z4,z73,z5,z8]),(0,[z0,z74,z1,z2,z4,z5,z8])],[],[(0,[z75,z76,z1,z2,z4,z5,z8]),(0,[z0,z1,z2,z77,z4,z5,z8]),(0,[z78,z0,z1,z2,z4,z5,z8]),(0,[z0,z1,z2,z4,z5,z79,z8]),(0,[z0,z1,z2,z4,z80,z5,z8])],[(0,[z0,z38,z1,z2,z4,z5,z8]),(1,[z81,z0,z1,z2,z4,z5]),(0,[z0,z82,z1,z2,z4,z5,z8]),(0,[z0,z1,z2,z83,z4,z5,z8]),(0,[z0,z1,z84,z2,z4,z5,z8]),(0,[z0,z1,z2,z4,z5,z85,z8]),(0,[z0,z1,z2,z4,z5,z86,z8]),(0,[z9,z0,z1,z28,z2,z4,z8])]],
   [[(0,[z0,z1,z2,z4,z5,z87,z8]),(0,[z0,z1,z2,z88,z4,z5,z8]),(0,[z0,z1,z2,z89,z4,z5,z8])],[(0,[z0,z1,z2,z4,z90,z5,z8]),(0,[z0,z1,z2,z21,z33,z5,z8]),(0,[z0,z1,z62,z2,z4,z29,z8]),(0,[z49,z0,z91,z2,z4,z5,z8]),(0,[z0,z1,z2,z4,z92,z5,z18])],[(0,[z0,z1,z2,z4,z5,z8,z93])],[(0,[z1,z2,z4,z33,z5,z94,z8]),(0,[z0,z1,z95,z2,z4,z5,z8]),(0,[z0,z96,z1,z2,z4,z5,z8]),(0,[z0,z1,z97,z2,z4,z5,z8]),(0,[z0,z1,z2,z4,z5,z98,z8]),(0,[z0,z1,z2,z99,z4,z5,z8])],[(0,[z0,z1,z2,z4,z100,z5,z8]),(0,[z0,z1,z2,z4,z5,z101,z8])],[(0,[z102,z0,z1,z2,z4,z5,z8]),(0,[z0,z1,z2,z4,z5,z8,z103]),(0,[z0,z1,z2,z104,z4,z5,z8]),(0,[z0,z1,z2,z17,z4,z45,z8])],[(0,[z105,z0,z1,z2,z4,z5,z8]),(1,[z0,z1,z2,z4,z106,z5]),(0,[z24,z0,z1,z107,z4,z5,z8])],[(0,[z24,z0,z1,z108,z4,z5,z8]),(0,[z0,z1,z28,z4,z109,z5,z8])]],
   [[(0,[z110,z0,z1,z2,z4,z5,z8]),(0,[z0,z1,z2,z4,z5,z111,z8]),(1,[z112,z0,z1,z2,z5,z8]),(0,[z1,z2,z4,z113,z114,z5,z8]),(0,[z0,z1,z2,z4,z5,z8,z115]),(1,[z9,z0,z1,z2,z116,z8])],[(1,[z0,z1,z2,z4,z5,z117]),(0,[z0,z1,z118,z4,z114,z5,z8]),(0,[z0,z2,z25,z4,z5,z8,z119]),(0,[z120,z0,z1,z2,z4,z5,z8])],[(0,[z0,z1,z2,z4,z5,z121,z8]),(0,[z0,z122,z2,z4,z5,z8,z119]),(1,[z0,z1,z2,z4,z123,z8]),(0,[z0,z1,z2,z4,z5,z124,z8])],[(0,[z0,z1,z2,z125,z126,z4,z5]),(0,[z0,z1,z2,z4,z4,z5,z8]),(0,[z0,z1,z2,z4,z5,z127,z8])],[(0,[z128,z0,z1,z2,z4,z5,z8]),(0,[z0,z1,z2,z129,z4,z5,z8]),(0,[z130,z0,z1,z2,z4,z5,z8])],[(0,[z0,z1,z2,z4,z5,z65,z8]),(0,[z0,z1,z62,z2,z4,z5,z8]),(0,[z0,z1,z2,z4,z5,z131,z8]),(0,[z0,z1,z2,z4,z132,z5,z8]),(1,[z0,z1,z133,z2,z4,z134])],[(0,[z75,z1,z2,z4,z5,z8,z135]),(0,[z136,z0,z1,z2,z4,z5,z8])],[(0,[z1,z137,z2,z126,z4,z5,z8]),(0,[z0,z1,z2,z4,z138,z5,z8]),(0,[z24,z0,z15,z2,z4,z5,z8]),(0,[z0,z2,z4,z14,z5,z53,z8]),(0,[z0,z1,z2,z4,z5,z8,z139]),(0,[z140,z0,z1,z2,z4,z5,z8])]],
   [[(0,[z61,z0,z1,z137,z4,z5,z8]),(0,[z0,z1,z4,z109,z5,z29,z8]),(0,[z0,z1,z2,z4,z5,z141,z8])],[(0,[z61,z0,z1,z2,z142,z5,z8]),(0,[z75,z143,z1,z2,z4,z5,z8]),(0,[z144,z0,z1,z4,z5,z8,z135]),(0,[z143,z0,z1,z2,z4,z5,z119])],[(0,[z0,z1,z2,z4,z5,z145,z8]),(0,[z75,z0,z1,z2,z4,z5,z119]),(0,[z0,z1,z2,z4,z5,z8,z146]),(0,[z0,z15,z1,z2,z4,z5,z119]),(0,[z0,z1,z2,z4,z5,z134,z119]),(0,[z0,z147,z1,z2,z4,z5,z8]),(0,[z0,z1,z2,z4,z5,z148,z8]),(1,[z0,z1,z2,z149,z5,z8])],[(0,[z150,z0,z1,z2,z4,z5,z8]),(0,[z1,z2,z151,z4,z33,z5,z8]),(1,[z0,z1,z152,z4,z5,z8]),(0,[z0,z2,z4,z5,z16,z8,z119]),(1,[z0,z1,z153,z2,z4,z5])],[(0,[z0,z1,z2,z4,z5,z154,z8]),(0,[z0,z1,z20,z2,z114,z5,z8])],[(1,[z155,z1,z2,z4,z7,z8]),(0,[z0,z1,z2,z4,z42,z5,z8]),(0,[z0,z1,z2,z4,z156,z5,z8]),(0,[z157,z0,z1,z2,z4,z5,z8]),(0,[z0,z2,z4,z5,z8,z158,z18])],[(0,[z159,z0,z1,z2,z4,z5,z8]),(0,[z160,z0,z1,z2,z4,z5,z8]),(0,[z0,z1,z2,z4,z5,z161,z8])],[(0,[z162,z0,z1,z2,z4,z5,z8]),(0,[z0,z1,z163,z2,z4,z5,z8]),(0,[z0,z1,z2,z4,z164,z5,z8]),(0,[z61,z0,z1,z55,z4,z5,z8]),(0,[z0,z10,z1,z2,z25,z5,z8]),(0,[z0,z28,z165,z2,z4,z5,z8]),(1,[z140,z1,z2,z4,z5,z8]),(0,[z166,z0,z1,z2,z4,z5,z8])]],
   [[(0,[z0,z38,z1,z2,z4,z5,z117]),(0,[z9,z0,z52,z1,z2,z4,z8]),(0,[z0,z1,z2,z4,z5,z8,z119]),(0,[z0,z1,z167,z2,z4,z5,z8]),(0,[z0,z1,z2,z4,z5,z168,z8]),(0,[z0,z1,z169,z2,z4,z5,z8])],[(0,[z61,z0,z1,z68,z4,z5,z8]),(0,[z0,z170,z2,z4,z33,z5,z8]),(1,[z0,z1,z171,z2,z4,z5]),(0,[z9,z0,z1,z2,z4,z116,z8]),(0,[z0,z1,z2,z4,z5,z116,z8]),(0,[z166,z0,z2,z4,z5,z8,z18]),(0,[z0,z1,z2,z4,z5,z172,z8])],[(0,[z0,z1,z1,z2,z4,z5,z8]),(0,[z0,z1,z2,z173,z4,z5,z8]),(0,[z0,z1,z174,z4,z5,z7,z8]),(0,[z0,z1,z2,z4,z175,z5,z8]),(0,[z0,z1,z2,z176,z4,z5,z8]),(0,[z0,z1,z2,z4,z177,z5,z8]),(0,[z178,z0,z1,z2,z4,z5,z8])],[(0,[z179,z0,z1,z2,z4,z5,z8]),(0,[z38,z1,z2,z4,z5,z94,z8]),(0,[z54,z0,z1,z2,z4,z5,z8]),(0,[z56,z0,z1,z2,z151,z5,z8]),(0,[z180,z0,z1,z2,z4,z5,z8]),(0,[z0,z15,z2,z55,z4,z5,z8]),(0,[z0,z1,z181,z2,z4,z5,z8]),(0,[z0,z1,z2,z182,z4,z5,z8]),(1,[z0,z1,z183,z2,z4,z8])],[(0,[z0,z15,z122,z2,z4,z5,z8]),(0,[z0,z10,z1,z2,z45,z5,z8]),(1,[z184,z1,z2,z4,z5,z8]),(1,[z0,z1,z185,z2,z4,z8]),(0,[z0,z1,z186,z2,z4,z5,z8]),(0,[z0,z1,z2,z4,z5,z8,z18])],[(1,[z0,z1,z174,z4,z5,z8]),(0,[z144,z0,z1,z2,z4,z5,z8]),(0,[z0,z1,z2,z4,z187,z5,z8]),(1,[z0,z1,z2,z4,z188,z8]),(0,[z0,z1,z2,z4,z189,z5,z8])],[(0,[z190,z0,z1,z2,z4,z5,z8]),(0,[z0,z1,z2,z4,z191,z5,z8]),(0,[z0,z1,z118,z2,z4,z5,z8]),(0,[z0,z1,z2,z4,z5,z192,z8]),(0,[z0,z52,z1,z2,z4,z14,z8]),(0,[z0,z1,z2,z4,z5,z16,z8])],[(0,[z0,z1,z193,z2,z4,z5,z8]),(0,[z194,z0,z1,z4,z5,z8,z119]),(0,[z0,z1,z153,z2,z4,z5,z8]),(0,[z195,z0,z1,z2,z4,z5,z8]),(1,[z0,z1,z2,z17,z45,z8]),(0,[z0,z196,z1,z2,z4,z5,z8]),(0,[z197,z0,z1,z2,z4,z5,z8])]],
   [[(0,[z76,z0,z1,z2,z4,z5,z8]),(0,[z0,z1,z2,z4,z5,z198,z8]),(0,[z9,z24,z0,z1,z2,z5,z8]),(0,[z0,z1,z199,z2,z4,z5,z8])],[(0,[z0,z1,z200,z2,z4,z5,z8]),(0,[z0,z1,z201,z2,z4,z5,z8]),(0,[z202,z0,z1,z2,z4,z5,z8]),(0,[z0,z203,z1,z2,z4,z5,z8]),(0,[z0,z1,z2,z4,z5,z8,z204]),(1,[z0,z1,z186,z4,z5,z8]),(0,[z0,z1,z205,z2,z4,z5,z8])],[(0,[z61,z0,z1,z2,z206,z5,z8]),(0,[z207,z0,z1,z2,z4,z5,z8]),(0,[z0,z1,z2,z4,z5,z119,z18]),(0,[z208,z0,z1,z2,z4,z5,z8]),(0,[z0,z1,z209,z2,z4,z5,z8])],[(1,[z210,z0,z1,z2,z5,z8]),(0,[z0,z1,z2,z4,z5,z8,z211]),(0,[z0,z1,z2,z4,z5,z212,z8]),(0,[z0,z1,z213,z2,z4,z5,z8])],[(0,[z214,z0,z1,z2,z4,z5,z8]),(0,[z0,z215,z1,z2,z4,z5,z8]),(0,[z216,z0,z1,z2,z4,z5,z8]),(0,[z0,z1,z2,z217,z4,z5,z8]),(0,[z0,z1,z2,z4,z134,z8,z18])],[(0,[z0,z1,z2,z4,z218,z5,z8]),(0,[z219,z0,z1,z2,z4,z5,z8]),(1,[z50,z0,z55,z4,z5,z8])],[(0,[z0,z1,z2,z4,z220,z5,z8]),(0,[z0,z1,z221,z2,z4,z5,z8]),(1,[z0,z2,z4,z5,z222,z8])],[(0,[z128,z1,z2,z151,z4,z5,z8]),(0,[z50,z0,z2,z55,z4,z5,z8])]],
   [[(0,[z54,z1,z137,z2,z4,z5,z8]),(0,[z0,z1,z2,z4,z5,z8,z223])],[(0,[z0,z1,z2,z4,z32,z5,z8]),(0,[z224,z0,z1,z2,z4,z5,z8]),(0,[z64,z0,z2,z4,z5,z53,z8])],[(0,[z225,z0,z1,z2,z4,z5,z8]),(0,[z0,z1,z4,z5,z8,z146,z135]),(0,[z64,z0,z1,z2,z4,z14,z8]),(0,[z0,z1,z2,z4,z226,z5,z8]),(0,[z0,z1,z2,z227,z5,z8,z228])],[(0,[z0,z1,z2,z4,z5,z8,z229]),(1,[z0,z1,z20,z21,z5,z8]),(1,[z0,z1,z2,z43,z5,z8]),(0,[z0,z1,z2,z4,z5,z230,z8]),(1,[z1,z2,z4,z5,z8,z231])],[(0,[z232,z0,z1,z2,z4,z5,z8]),(0,[z0,z1,z233,z2,z4,z5,z8]),(0,[z0,z1,z2,z4,z234,z5,z8]),(0,[z0,z1,z235,z2,z4,z5,z8]),(0,[z0,z1,z68,z4,z114,z5,z8]),(0,[z0,z1,z236,z2,z4,z5,z8])],[(0,[z0,z1,z2,z4,z5,z237,z8]),(0,[z155,z6,z1,z2,z4,z5,z8]),(0,[z0,z1,z174,z2,z4,z5,z8]),(0,[z0,z1,z2,z4,z5,z238,z8]),(0,[z0,z1,z236,z2,z227,z4,z5]),(0,[z0,z1,z239,z2,z4,z5,z8])],[(1,[z0,z2,z4,z42,z5,z8]),(0,[z240,z0,z1,z2,z4,z5,z8]),(0,[z0,z1,z185,z2,z4,z114,z8])],[(0,[z0,z1,z2,z4,z241,z5,z8]),(0,[z0,z1,z242,z2,z4,z5,z8]),(1,[z24,z0,z2,z243,z5,z8]),(0,[z64,z0,z52,z2,z4,z5,z8]),(0,[z0,z1,z244,z2,z4,z5,z8]),(0,[z0,z245,z1,z2,z4,z5,z8]),(0,[z246,z0,z1,z2,z4,z5,z8])]],
   [[(0,[z0,z1,z247,z2,z4,z5,z8]),(0,[z0,z248,z1,z2,z4,z5,z8])],[(0,[z249,z0,z1,z2,z4,z5,z8]),(0,[z0,z1,z2,z4,z5,z250,z8]),(0,[z251,z0,z1,z2,z4,z5,z8]),(0,[z0,z1,z108,z2,z4,z5,z8]),(0,[z0,z1,z20,z4,z5,z148,z8]),(0,[z252,z0,z1,z2,z4,z5,z8]),(0,[z0,z1,z2,z4,z253,z5,z8]),(0,[z0,z1,z2,z17,z4,z116,z8])],[(0,[z64,z76,z0,z2,z4,z5,z8]),(0,[z0,z1,z2,z4,z5,z254,z8]),(0,[z0,z1,z2,z4,z5,z255,z8])],[(1,[z0,z1,z2,z4,z5,z8]),(0,[z37,z0,z1,z2,z4,z5,z8]),(0,[z0,z2,z256,z4,z33,z5,z8]),(0,[z1,z2,z4,z257,z5,z94,z8]),(1,[z64,z0,z2,z4,z53,z8]),(0,[z112,z0,z1,z2,z5,z53,z8]),(0,[z0,z1,z258,z2,z4,z5,z8])],[(0,[z259,z0,z1,z2,z4,z5,z8]),(0,[z0,z1,z260,z2,z4,z5,z8]),(0,[z0,z1,z2,z5,z261,z8,z228]),(0,[z262,z0,z1,z2,z4,z5,z8])],[(1,[z37,z38,z2,z4,z5,z8]),(0,[z143,z0,z1,z2,z4,z5,z16]),(0,[z263,z0,z1,z2,z4,z5,z8]),(0,[z0,z264,z1,z2,z4,z5,z8]),(1,[z0,z1,z2,z4,z265,z8]),(0,[z0,z1,z2,z4,z5,z266,z8])],[(0,[z9,z6,z0,z1,z2,z4,z8]),(0,[z75,z0,z1,z2,z4,z5,z16]),(1,[z267,z1,z2,z4,z5,z8]),(0,[z0,z15,z1,z2,z4,z5,z16]),(0,[z0,z1,z2,z4,z5,z268,z8])],[(0,[z76,z1,z2,z4,z5,z94,z8]),(0,[z0,z1,z2,z4,z269,z5,z8]),(0,[z270,z0,z1,z2,z4,z5,z8]),(0,[z0,z1,z271,z2,z4,z5,z228])]],
   [[(0,[z0,z272,z1,z2,z4,z5,z8])],[(0,[z0,z1,z2,z4,z5,z8,z273]),(0,[z274,z0,z1,z2,z4,z5,z8]),(1,[z0,z91,z2,z4,z5,z8]),(0,[z0,z1,z2,z275,z4,z5,z8]),(0,[z9,z0,z1,z133,z2,z4,z8])],[(0,[z76,z0,z2,z4,z14,z5,z8]),(0,[z0,z1,z276,z2,z4,z5,z8]),(0,[z277,z0,z1,z2,z4,z5,z8]),(0,[z0,z1,z2,z4,z5,z278,z8]),(0,[z140,z1,z2,z4,z5,z8,z279])],[(0,[z54,z0,z1,z118,z4,z5,z8]),(0,[z0,z1,z2,z4,z5,z8,z280]),(0,[z0,z1,z2,z4,z5,z281,z8]),(0,[z0,z1,z2,z4,z5,z8,z282])],[(0,[z0,z0,z1,z2,z4,z5,z8]),(0,[z0,z1,z283,z2,z4,z5,z8]),(0,[z0,z1,z2,z284,z4,z5,z8]),(0,[z0,z1,z2,z285,z4,z5,z8])],[(0,[z76,z0,z38,z2,z4,z5,z8]),(0,[z286,z0,z1,z2,z4,z5,z8]),(0,[z0,z287,z1,z2,z4,z5,z8])],[(0,[z0,z1,z288,z2,z4,z5,z8]),(0,[z0,z1,z2,z4,z5,z8,z289]),(0,[z0,z1,z2,z4,z5,z8,z290]),(0,[z0,z1,z2,z4,z291,z5,z8]),(0,[z0,z1,z2,z4,z5,z8,z19]),(1,[z0,z1,z2,z5,z161,z8]),(0,[z292,z0,z1,z2,z4,z5,z8]),(0,[z49,z0,z293,z2,z4,z5,z8]),(0,[z9,z0,z1,z2,z4,z5,z8]),(1,[z0,z1,z294,z4,z5,z8])],[(0,[z0,z1,z295,z2,z4,z5,z8]),(0,[z0,z1,z2,z4,z5,z296,z8]),(0,[z0,z1,z297,z2,z4,z5,z8]),(0,[z0,z298,z1,z2,z4,z5,z8])]],
   [[(0,[z0,z1,z299,z2,z4,z5,z8]),(0,[z0,z300,z1,z2,z4,z5,z8]),(0,[z0,z1,z2,z4,z123,z5,z8]),(0,[z9,z0,z1,z2,z227,z5,z8])],[(0,[z0,z1,z301,z2,z4,z5,z8]),(0,[z0,z1,z68,z2,z4,z5,z8])],[(0,[z38,z1,z302,z2,z4,z5,z8]),(0,[z0,z1,z303,z2,z4,z5,z8])],[(0,[z0,z1,z2,z304,z4,z5,z8]),(0,[z0,z1,z2,z4,z257,z5,z8]),(0,[z0,z1,z305,z2,z4,z5,z8]),(0,[z49,z0,z1,z2,z4,z5,z148]),(0,[z0,z1,z2,z4,z5,z306,z8]),(0,[z0,z1,z307,z2,z4,z5,z8])],[(0,[z0,z1,z2,z3,z4,z5,z8]),(0,[z0,z1,z2,z4,z308,z5,z8]),(0,[z0,z309,z1,z2,z4,z5,z8])],[(0,[z310,z0,z1,z2,z4,z5,z8]),(0,[z311,z0,z1,z2,z4,z5,z8]),(0,[z0,z1,z2,z312,z4,z5,z8]),(0,[z0,z1,z2,z4,z5,z8,z313])],[(0,[z0,z1,z314,z2,z4,z5,z8]),(1,[z315,z0,z1,z2,z4,z8]),(1,[z0,z1,z2,z5,z192,z8]),(1,[z0,z15,z2,z4,z5,z16]),(1,[z1,z2,z4,z113,z5,z8]),(0,[z0,z1,z2,z4,z43,z5,z8]),(0,[z49,z0,z1,z4,z109,z5,z8])],[(0,[z24,z0,z1,z2,z227,z5,z8]),(0,[z0,z1,z316,z2,z4,z5,z8]),(0,[z0,z1,z28,z2,z17,z4,z8]),(0,[z0,z1,z2,z4,z5,z8,z228]),(0,[z0,z1,z2,z4,z5,z8,z158])]],
   [[(0,[z56,z128,z1,z2,z4,z5,z8]),(0,[z0,z1,z2,z55,z4,z5,z8]),(0,[z0,z1,z2,z4,z317,z5,z8]),(0,[z184,z0,z1,z2,z4,z5,z8]),(0,[z0,z1,z21,z4,z114,z5,z8]),(0,[z0,z1,z2,z4,z5,z318,z8]),(0,[z0,z1,z319,z2,z4,z5,z8]),(0,[z0,z1,z2,z4,z320,z5,z8]),(0,[z1,z2,z4,z5,z8,z231,z18])],[(1,[z0,z1,z321,z4,z5,z8]),(0,[z0,z1,z137,z2,z4,z5,z8]),(0,[z155,z0,z1,z2,z17,z4,z8]),(0,[z0,z1,z2,z4,z106,z5,z8]),(0,[z0,z52,z1,z2,z4,z5,z8]),(0,[z0,z1,z322,z2,z4,z5,z8]),(0,[z0,z2,z4,z323,z114,z5,z8]),(1,[z49,z0,z1,z4,z5,z279])],[(0,[z0,z1,z2,z324,z4,z5,z8]),(0,[z0,z1,z2,z4,z5,z325,z8]),(0,[z326,z0,z1,z2,z4,z5,z8]),(0,[z327,z0,z2,z4,z114,z5,z8])],[(0,[z54,z0,z1,z21,z4,z5,z8]),(0,[z315,z0,z1,z2,z4,z33,z8]),(0,[z0,z328,z1,z2,z4,z5,z8])],[(0,[z0,z1,z2,z4,z5,z329,z8]),(0,[z0,z1,z2,z21,z45,z5,z8]),(0,[z0,z1,z2,z4,z5,z330,z8]),(0,[z0,z1,z2,z4,z331,z5,z8]),(0,[z9,z0,z1,z2,z5,z116,z8])],[(0,[z0,z1,z2,z4,z332,z5,z8]),(0,[z37,z0,z2,z4,z14,z5,z8]),(0,[z333,z0,z1,z2,z4,z5,z8]),(0,[z334,z0,z1,z2,z4,z5,z8]),(0,[z49,z0,z1,z236,z4,z5,z8]),(0,[z0,z1,z2,z335,z4,z5,z8])],[(0,[z0,z1,z2,z4,z5,z336,z8]),(0,[z337,z0,z1,z2,z4,z5,z8]),(0,[z0,z1,z2,z338,z4,z5,z8]),(0,[z259,z0,z2,z4,z14,z5,z8]),(1,[z327,z0,z2,z4,z5,z8]),(0,[z0,z1,z2,z4,z5,z261,z8])],[(0,[z61,z1,z2,z4,z5,z94,z8]),(0,[z0,z1,z2,z4,z339,z5,z8]),(1,[z0,z1,z4,z340,z5,z8]),(0,[z0,z1,z2,z25,z4,z5,z8])]],
   [[(0,[z37,z0,z38,z2,z4,z5,z8]),(0,[z112,z0,z1,z2,z4,z5,z8]),(0,[z0,z1,z341,z2,z4,z5,z8])],[(0,[z0,z1,z2,z4,z5,z342,z8])],[(0,[z54,z0,z1,z126,z4,z5,z8]),(1,[z0,z1,z343,z4,z5,z8]),(0,[z0,z1,z344,z2,z4,z5,z8]),(1,[z166,z0,z2,z4,z5,z8])],[(0,[z0,z1,z2,z4,z5,z94,z8])],[(0,[z56,z1,z137,z2,z4,z5,z8]),(0,[z0,z1,z2,z4,z5,z8,z345]),(0,[z0,z1,z2,z4,z5,z8,z346]),(0,[z24,z0,z1,z2,z243,z5,z8]),(0,[z0,z1,z347,z2,z4,z5,z8]),(0,[z0,z1,z2,z4,z5,z8,z348]),(0,[z0,z1,z133,z2,z4,z5,z8])],[(0,[z76,z0,z2,z25,z4,z5,z8]),(0,[z143,z0,z1,z133,z2,z4,z5]),(0,[z64,z0,z1,z2,z4,z5,z8])],[(0,[z0,z1,z2,z4,z5,z349,z8]),(0,[z75,z0,z1,z133,z2,z4,z5]),(0,[z143,z0,z1,z2,z4,z5,z135]),(0,[z0,z1,z350,z2,z4,z5,z8]),(0,[z0,z1,z2,z17,z4,z5,z8]),(0,[z0,z1,z2,z4,z261,z265,z8])],[(0,[z0,z1,z2,z351,z4,z5,z8]),(0,[z0,z1,z2,z4,z5,z352,z8])]],
   [[(0,[z0,z38,z1,z321,z4,z5,z8]),(0,[z0,z1,z2,z4,z5,z8,z353]),(0,[z0,z1,z2,z354,z4,z5,z8]),(0,[z49,z0,z122,z1,z4,z5,z8]),(0,[z0,z1,z2,z4,z355,z5,z8])],[(0,[z49,z143,z0,z1,z2,z4,z5])],[(0,[z0,z356,z2,z4,z5,z7,z8]),(0,[z0,z1,z2,z357,z4,z5,z8]),(0,[z358,z0,z1,z2,z4,z5,z8]),(1,[z0,z1,z2,z5,z255,z8])],[(0,[z0,z1,z2,z4,z5,z359,z8]),(0,[z0,z1,z360,z2,z4,z5,z8]),(0,[z0,z1,z2,z4,z5,z361,z8]),(0,[z0,z1,z2,z4,z362,z5,z8]),(1,[z1,z363,z2,z4,z5,z8])],[(0,[z0,z1,z2,z4,z5,z117,z8]),(1,[z0,z1,z2,z125,z4,z5]),(0,[z0,z1,z364,z2,z4,z5,z8]),(0,[z365,z0,z1,z2,z4,z5,z8])],[(0,[z0,z118,z2,z25,z4,z5,z8]),(0,[z1,z2,z4,z5,z8,z19,z119]),(1,[z0,z1,z68,z114,z5,z8]),(0,[z0,z1,z293,z2,z4,z5,z8])],[(0,[z76,z1,z302,z2,z4,z5,z8]),(0,[z366,z0,z1,z2,z4,z5,z8]),(0,[z0,z1,z2,z367,z4,z5,z8]),(1,[z368,z0,z2,z4,z5,z8]),(0,[z0,z1,z2,z227,z45,z5,z8])],[(0,[z369,z0,z1,z2,z4,z5,z8]),(0,[z0,z1,z2,z370,z4,z5,z8]),(0,[z50,z0,z1,z4,z5,z148,z8]),(0,[z24,z0,z2,z4,z14,z5,z8]),(0,[z0,z1,z28,z2,z60,z5,z8]),(0,[z0,z1,z2,z371,z4,z5,z8]),(1,[z372,z1,z2,z4,z5,z8])]],
   [[(0,[z0,z1,z373,z2,z4,z5,z8]),(0,[z374,z0,z1,z2,z4,z5,z8]),(0,[z184,z1,z2,z4,z114,z5,z8]),(1,[z0,z2,z4,z5,z8,z158])],[(0,[z0,z1,z375,z2,z4,z5,z8]),(1,[z0,z1,z2,z4,z291,z8]),(0,[z0,z1,z2,z4,z376,z5,z8])],[(0,[z377,z0,z1,z2,z4,z5,z8])],[(0,[z0,z378,z1,z2,z4,z5,z8]),(0,[z6,z0,z1,z2,z17,z4,z8]),(0,[z0,z1,z2,z4,z379,z5,z8]),(0,[z0,z52,z2,z4,z14,z5,z8]),(1,[z0,z380,z2,z4,z5,z8])],[(0,[z0,z38,z1,z2,z4,z5,z353]),(1,[z61,z1,z126,z4,z5,z8]),(0,[z0,z1,z2,z381,z4,z5,z8])],[(0,[z24,z76,z0,z2,z4,z5,z8]),(0,[z9,z0,z1,z2,z21,z5,z8])],[(0,[z54,z0,z1,z4,z109,z5,z8])],[(0,[z382,z0,z1,z2,z4,z5,z8]),(0,[z0,z1,z2,z4,z383,z5,z8]),(0,[z0,z1,z20,z55,z4,z5,z8]),(0,[z0,z1,z2,z4,z5,z384,z8]),(0,[z0,z1,z2,z4,z5,z8,z279]),(0,[z368,z0,z1,z2,z4,z5,z8]),(0,[z0,z1,z2,z4,z385,z5,z8])]],
   [[(0,[z37,z0,z2,z25,z4,z5,z8]),(0,[z0,z1,z2,z4,z386,z5,z8]),(0,[z0,z1,z387,z2,z4,z5,z8]),(0,[z0,z1,z2,z4,z5,z388,z8]),(0,[z0,z1,z68,z2,z21,z5,z8]),(0,[z0,z1,z165,z2,z4,z5,z8])],[(0,[z0,z1,z2,z2,z4,z5,z8]),(0,[z0,z1,z389,z2,z4,z5,z8]),(0,[z0,z1,z390,z2,z4,z5,z8]),(1,[z0,z356,z2,z4,z5,z8]),(0,[z0,z1,z2,z391,z4,z5,z8]),(0,[z0,z1,z392,z2,z4,z5,z8])],[(0,[z393,z0,z1,z2,z4,z5,z8]),(0,[z0,z1,z2,z4,z5,z394,z8])],[(0,[z0,z395,z1,z2,z4,z5,z8]),(0,[z0,z1,z2,z4,z5,z396,z8]),(0,[z50,z0,z122,z2,z4,z5,z8]),(0,[z0,z1,z397,z2,z4,z5,z8]),(0,[z0,z1,z2,z4,z5,z188,z8]),(0,[z0,z1,z398,z2,z4,z5,z8])],[(0,[z0,z1,z399,z2,z4,z5,z8]),(0,[z0,z400,z1,z2,z4,z5,z8]),(0,[z0,z1,z2,z4,z5,z401,z8])],[(0,[z75,z38,z1,z2,z4,z5,z8]),(0,[z0,z1,z2,z21,z151,z5,z8]),(0,[z0,z1,z2,z402,z4,z5,z8]),(0,[z0,z1,z2,z5,z161,z8,z119])],[(0,[z0,z1,z2,z403,z4,z5,z8]),(1,[z1,z2,z4,z5,z8,z404])],[(0,[z0,z405,z1,z2,z4,z5,z8]),(0,[z0,z1,z2,z4,z5,z406,z8]),(0,[z0,z1,z2,z407,z4,z5,z8]),(0,[z0,z1,z408,z2,z4,z5,z8]),(0,[z409,z0,z1,z2,z4,z5,z8]),(0,[z49,z0,z1,z2,z4,z5,z279]),(0,[z0,z1,z2,z4,z5,z410,z8])]],
   [[(0,[z0,z1,z4,z340,z5,z7,z8]),(0,[z194,z0,z1,z2,z4,z5,z8]),(0,[z0,z1,z271,z2,z4,z5,z261]),(1,[z0,z1,z258,z4,z5,z8])],[(0,[z0,z411,z1,z2,z4,z5,z8]),(0,[z0,z1,z2,z4,z106,z5,z7]),(0,[z412,z0,z1,z2,z4,z5,z8]),(0,[z0,z1,z2,z4,z413,z5,z8]),(0,[z372,z0,z1,z2,z4,z5,z8]),(0,[z0,z1,z2,z4,z5,z414,z8])],[(0,[z415,z0,z1,z2,z4,z5,z8]),(0,[z0,z122,z1,z4,z5,z148,z8]),(0,[z416,z0,z1,z2,z4,z5,z8])],[(0,[z0,z1,z2,z4,z33,z5,z8]),(0,[z0,z1,z2,z4,z417,z5,z8]),(0,[z0,z1,z62,z4,z5,z148,z8]),(0,[z0,z1,z2,z4,z92,z8,z18])],[(0,[z0,z1,z2,z4,z5,z418,z8]),(0,[z128,z0,z1,z2,z33,z5,z8]),(0,[z1,z2,z4,z5,z8,z404,z279])],[(0,[z419,z0,z1,z2,z4,z5,z8]),(0,[z0,z1,z2,z4,z420,z5,z8]),(0,[z0,z1,z421,z2,z4,z5,z8]),(0,[z259,z0,z2,z4,z5,z8,z119]),(0,[z0,z1,z2,z4,z5,z29,z8]),(0,[z0,z422,z1,z2,z4,z5,z8]),(0,[z0,z1,z271,z236,z2,z4,z5])],[(0,[z423,z0,z1,z2,z4,z5,z8]),(0,[z0,z1,z2,z4,z5,z8,z424]),(1,[z0,z293,z2,z4,z5,z8]),(0,[z0,z1,z133,z2,z4,z5,z134])],[(0,[z425,z0,z1,z2,z4,z5,z8]),(0,[z0,z1,z2,z4,z426,z5,z8]),(0,[z61,z54,z1,z2,z4,z5,z8]),(0,[z427,z0,z1,z2,z4,z5,z8]),(0,[z0,z1,z2,z4,z5,z8,z404]),(0,[z0,z1,z2,z4,z5,z8,z231])]],
   [[(0,[z0,z10,z1,z2,z243,z5,z8]),(0,[z0,z1,z2,z4,z428,z5,z8]),(0,[z0,z1,z2,z4,z5,z8,z429])],[(0,[z0,z430,z1,z2,z4,z5,z8]),(0,[z1,z2,z4,z257,z5,z7,z8]),(0,[z431,z0,z1,z2,z4,z5,z8]),(0,[z0,z1,z2,z4,z432,z5,z8]),(0,[z0,z1,z2,z4,z5,z134,z16]),(0,[z0,z1,z2,z4,z5,z8,z433]),(0,[z0,z434,z1,z2,z4,z5,z8])],[(0,[z0,z1,z2,z4,z435,z5,z8]),(0,[z0,z1,z302,z2,z4,z5,z8]),(0,[z9,z128,z0,z1,z2,z5,z8]),(0,[z436,z0,z1,z2,z4,z5,z8])],[(0,[z61,z0,z1,z2,z4,z5,z8]),(0,[z0,z1,z2,z4,z5,z437,z8]),(0,[z49,z0,z1,z62,z4,z5,z8]),(0,[z9,z0,z1,z2,z17,z5,z8]),(0,[z0,z1,z2,z4,z45,z5,z8])],[(0,[z438,z0,z1,z2,z4,z5,z8]),(0,[z439,z0,z1,z2,z4,z5,z8]),(0,[z128,z0,z1,z2,z45,z5,z8]),(0,[z0,z2,z55,z4,z14,z5,z8])],[],[(0,[z56,z1,z2,z4,z33,z5,z8]),(0,[z0,z1,z2,z3,z4,z33,z5]),(0,[z0,z1,z2,z4,z5,z8,z440]),(0,[z0,z1,z171,z2,z4,z5,z8]),(0,[z0,z1,z2,z4,z5,z441,z8]),(0,[z143,z0,z1,z236,z2,z4,z5]),(0,[z0,z1,z2,z5,z192,z53,z8]),(0,[z442,z0,z1,z2,z4,z5,z8]),(0,[z0,z1,z2,z45,z5,z116,z8])],[(0,[z1,z137,z2,z4,z5,z94,z8]),(0,[z0,z1,z2,z4,z5,z443,z8]),(0,[z75,z0,z1,z236,z2,z4,z5]),(0,[z0,z1,z2,z4,z123,z114,z8]),(0,[z0,z1,z444,z2,z4,z5,z8])]],
   [[(0,[z0,z445,z1,z2,z4,z5,z8]),(1,[z143,z1,z2,z4,z5,z94]),(0,[z446,z0,z1,z2,z4,z5,z8]),(0,[z0,z1,z447,z2,z4,z5,z8]),(0,[z448,z0,z1,z2,z4,z5,z8]),(0,[z449,z0,z1,z2,z4,z5,z8]),(0,[z0,z1,z2,z4,z5,z450,z8])],[(0,[z0,z1,z2,z4,z451,z5,z8]),(0,[z0,z1,z2,z4,z5,z5,z8]),(0,[z0,z1,z2,z4,z5,z8,z452]),(1,[z0,z165,z2,z4,z5,z8]),(0,[z9,z0,z1,z2,z5,z261,z8])],[(0,[z0,z2,z4,z14,z5,z16,z8])],[(0,[z0,z1,z2,z4,z5,z453,z8]),(0,[z0,z1,z4,z5,z8,z223,z119]),(0,[z0,z1,z454,z2,z4,z5,z8]),(0,[z0,z1,z2,z4,z5,z265,z8])],[(0,[z56,z61,z1,z2,z4,z5,z8]),(0,[z0,z1,z2,z4,z5,z8,z455]),(0,[z0,z1,z2,z149,z5,z8,z18])],[(0,[z0,z38,z1,z301,z4,z5,z8]),(0,[z0,z1,z2,z33,z114,z5,z8]),(0,[z0,z1,z2,z4,z456,z5,z8]),(0,[z0,z1,z2,z4,z457,z5,z8]),(0,[z64,z24,z0,z2,z4,z5,z8]),(0,[z458,z0,z1,z2,z4,z5,z8]),(0,[z0,z1,z2,z4,z5,z459,z8]),(0,[z0,z1,z2,z227,z4,z5,z228])],[(0,[z0,z1,z2,z4,z5,z8,z460]),(0,[z24,z0,z2,z4,z5,z8,z119]),(0,[z0,z1,z2,z4,z5,z8,z461]),(0,[z0,z1,z2,z462,z4,z5,z8])],[(0,[z37,z76,z1,z2,z4,z5,z8]),(0,[z0,z1,z2,z463,z4,z5,z8]),(0,[z0,z1,z2,z4,z5,z8,z464]),(0,[z465,z0,z1,z2,z4,z5,z8]),(0,[z0,z1,z2,z4,z466,z5,z8]),(0,[z64,z259,z0,z2,z4,z5,z8])]],
   [[(1,[z0,z170,z2,z4,z5,z8]),(0,[z0,z1,z2,z343,z4,z5,z8]),(0,[z467,z0,z1,z2,z4,z5,z8]),(0,[z24,z0,z1,z2,z4,z5,z8]),(0,[z24,z0,z10,z2,z4,z5,z8]),(0,[z24,z0,z2,z4,z243,z5,z8]),(0,[z24,z0,z1,z2,z5,z261,z8]),(0,[z0,z1,z2,z4,z5,z468,z8]),(1,[z0,z2,z4,z5,z410,z8])],[(0,[z0,z1,z2,z256,z4,z5,z8]),(0,[z0,z1,z152,z2,z4,z5,z8]),(0,[z49,z0,z1,z20,z4,z5,z8]),(1,[z0,z1,z2,z227,z5,z228])],[(0,[z56,z0,z1,z2,z4,z5,z8]),(0,[z469,z0,z1,z2,z4,z5,z8]),(0,[z0,z1,z470,z2,z4,z5,z8]),(0,[z0,z1,z2,z4,z5,z8,z471]),(0,[z64,z0,z2,z25,z4,z5,z8]),(0,[z0,z1,z2,z4,z5,z16,z18]),(0,[z0,z1,z472,z2,z4,z5,z8])],[(0,[z0,z1,z2,z4,z5,z473,z8]),(0,[z0,z1,z474,z2,z4,z5,z8]),(0,[z0,z1,z2,z4,z5,z8,z475])],[(0,[z0,z1,z476,z2,z4,z5,z8]),(0,[z0,z477,z1,z2,z4,z5,z8]),(0,[z24,z0,z118,z2,z4,z5,z8]),(0,[z0,z1,z478,z2,z4,z5,z8]),(0,[z479,z0,z1,z2,z4,z5,z8])],[(0,[z480,z0,z1,z2,z4,z5,z8]),(0,[z0,z1,z2,z481,z4,z5,z8]),(0,[z0,z1,z2,z4,z5,z482,z8]),(0,[z0,z1,z2,z483,z4,z5,z8]),(0,[z0,z1,z2,z4,z5,z484,z8])],[(0,[z0,z1,z2,z4,z5,z485,z8]),(0,[z210,z0,z1,z2,z4,z5,z8]),(0,[z486,z0,z1,z2,z4,z5,z8]),(0,[z0,z1,z2,z487,z4,z5,z8])],[(0,[z488,z0,z1,z2,z4,z5,z8]),(0,[z81,z0,z1,z2,z4,z5,z8]),(0,[z0,z1,z2,z4,z5,z489,z8]),(0,[z143,z0,z1,z2,z4,z5,z94]),(0,[z0,z1,z490,z2,z4,z5,z8]),(0,[z0,z380,z1,z2,z4,z5,z8])]],
   [[(1,[z56,z1,z2,z33,z5,z8]),(0,[z155,z75,z1,z2,z4,z5,z8]),(0,[z0,z1,z2,z4,z5,z491,z8])],[(0,[z0,z1,z2,z4,z5,z8,z492]),(0,[z0,z1,z2,z4,z5,z8,z493]),(0,[z494,z0,z1,z2,z4,z5,z8]),(0,[z0,z1,z495,z2,z4,z5,z8]),(0,[z0,z1,z2,z4,z5,z8,z496]),(0,[z0,z497,z1,z2,z4,z5,z8])],[(0,[z155,z1,z2,z4,z5,z94,z8]),(0,[z374,z0,z1,z2,z4,z243,z8]),(0,[z0,z1,z2,z4,z113,z5,z8]),(0,[z0,z1,z2,z5,z255,z8,z18])],[(0,[z37,z0,z302,z2,z4,z5,z8]),(0,[z0,z1,z152,z4,z33,z5,z8]),(0,[z0,z1,z2,z4,z5,z498,z8]),(1,[z0,z1,z2,z60,z5,z8])],[(0,[z0,z1,z2,z499,z4,z5,z8]),(0,[z0,z500,z1,z2,z4,z5,z8]),(0,[z0,z1,z2,z4,z5,z501,z8]),(1,[z0,z1,z2,z4,z5,z348])],[(0,[z50,z0,z1,z55,z4,z5,z8]),(0,[z0,z1,z2,z4,z502,z5,z8])],[(0,[z61,z1,z2,z151,z4,z5,z8]),(0,[z0,z503,z1,z2,z4,z5,z8]),(0,[z0,z1,z504,z2,z4,z5,z8]),(0,[z0,z1,z2,z4,z5,z505,z8])],[(0,[z0,z506,z1,z2,z4,z5,z8]),(0,[z0,z1,z2,z4,z114,z5,z8]),(0,[z0,z507,z28,z2,z4,z5,z8])]],
   [[(1,[z0,z1,z2,z4,z5,z353]),(0,[z0,z1,z508,z2,z4,z5,z8]),(0,[z0,z1,z2,z4,z509,z8,z119]),(0,[z510,z0,z1,z2,z4,z5,z8]),(0,[z0,z1,z62,z2,z17,z4,z8])],[(0,[z0,z1,z2,z4,z5,z7,z8]),(0,[z0,z1,z511,z2,z4,z5,z8]),(1,[z0,z1,z4,z5,z8,z146]),(0,[z0,z118,z2,z55,z4,z5,z8]),(0,[z0,z1,z2,z4,z5,z8,z512])],[(0,[z0,z1,z2,z151,z4,z5,z8]),(0,[z75,z0,z1,z2,z4,z5,z135]),(0,[z0,z1,z2,z4,z5,z513,z8])],[(0,[z61,z0,z1,z118,z4,z5,z8]),(0,[z54,z0,z1,z62,z4,z5,z8]),(0,[z514,z0,z1,z2,z4,z5,z8]),(0,[z24,z50,z0,z2,z4,z5,z8]),(0,[z0,z1,z2,z4,z5,z515,z8]),(0,[z0,z1,z2,z4,z516,z5,z8])],[(0,[z6,z1,z2,z4,z257,z5,z8]),(0,[z64,z0,z2,z4,z5,z16,z8]),(0,[z259,z0,z1,z2,z4,z5,z119])],[(0,[z517,z0,z1,z2,z4,z5,z8]),(0,[z0,z1,z2,z4,z5,z8,z518]),(0,[z128,z0,z1,z2,z151,z5,z8]),(0,[z0,z1,z2,z4,z5,z8,z519]),(0,[z0,z1,z2,z4,z5,z8,z520]),(0,[z0,z91,z1,z2,z4,z5,z8])],[(1,[z0,z10,z2,z25,z5,z8])],[(0,[z0,z1,z2,z4,z5,z521,z8]),(0,[z522,z0,z1,z2,z4,z5,z8]),(0,[z0,z1,z2,z523,z4,z5,z8]),(0,[z0,z1,z2,z4,z5,z8,z524]),(0,[z0,z1,z2,z4,z525,z5,z8])]],
   [[(0,[z0,z1,z2,z126,z4,z5,z8]),(0,[z0,z1,z2,z4,z5,z8,z135]),(0,[z0,z1,z2,z4,z526,z5,z8]),(0,[z0,z122,z2,z4,z14,z5,z8]),(0,[z0,z1,z2,z527,z4,z5,z8]),(0,[z267,z1,z2,z4,z5,z8,z119])],[(0,[z528,z0,z1,z2,z4,z5,z8]),(0,[z0,z1,z2,z4,z142,z5,z8]),(0,[z0,z1,z529,z2,z4,z5,z8]),(1,[z6,z1,z2,z4,z257,z8]),(0,[z0,z1,z2,z4,z5,z530,z8])],[(1,[z0,z2,z256,z4,z5,z8]),(0,[z0,z1,z2,z4,z531,z5,z8]),(0,[z0,z1,z2,z4,z5,z532,z8]),(0,[z0,z1,z271,z2,z227,z5,z8]),(0,[z0,z1,z183,z2,z4,z261,z8])],[(0,[z0,z2,z55,z4,z5,z8,z119]),(0,[z0,z1,z258,z4,z5,z8,z18])],[(1,[z76,z302,z2,z4,z5,z8]),(0,[z0,z1,z533,z2,z4,z5,z8])],[(0,[z0,z1,z2,z534,z4,z5,z8])],[(0,[z0,z1,z2,z4,z5,z535,z8]),(0,[z536,z0,z1,z2,z4,z5,z8]),(0,[z37,z24,z0,z2,z4,z5,z8]),(0,[z0,z1,z537,z2,z4,z5,z8]),(0,[z0,z1,z2,z538,z4,z5,z8]),(0,[z0,z1,z2,z4,z539,z5,z8])],[(0,[z0,z540,z1,z2,z4,z5,z8]),(0,[z0,z541,z1,z2,z4,z5,z8]),(0,[z1,z2,z4,z5,z94,z8,z135]),(1,[z0,z1,z62,z4,z29,z8]),(0,[z0,z1,z2,z4,z5,z542,z8]),(0,[z543,z0,z1,z2,z4,z5,z8]),(0,[z0,z1,z363,z2,z4,z5,z8])]],
   [[(0,[z0,z544,z1,z2,z4,z5,z8]),(0,[z0,z1,z2,z4,z5,z8,z545]),(0,[z0,z122,z1,z55,z4,z5,z8]),(0,[z546,z0,z1,z2,z4,z5,z8]),(0,[z0,z2,z4,z5,z261,z222,z8])],[(0,[z143,z0,z1,z2,z4,z5,z8]),(1,[z194,z0,z1,z4,z5,z8]),(0,[z0,z1,z547,z2,z4,z5,z8]),(0,[z368,z0,z2,z4,z5,z116,z8])],[(0,[z75,z0,z1,z2,z4,z5,z8]),(0,[z143,z0,z1,z2,z227,z4,z5]),(0,[z0,z15,z1,z2,z4,z5,z8])],[(0,[z61,z0,z1,z21,z4,z5,z8]),(0,[z75,z128,z1,z2,z4,z5,z8]),(0,[z0,z1,z2,z548,z4,z5,z8]),(0,[z75,z0,z1,z2,z227,z4,z5]),(0,[z0,z1,z2,z4,z549,z5,z8]),(1,[z0,z1,z2,z523,z5,z8]),(0,[z0,z1,z2,z550,z4,z5,z8])],[(0,[z0,z10,z1,z2,z4,z5,z8]),(0,[z0,z10,z1,z2,z5,z261,z8]),(0,[z0,z1,z2,z523,z5,z8,z119]),(0,[z0,z1,z551,z2,z4,z5,z8])],[(0,[z0,z1,z2,z4,z552,z5,z8]),(0,[z0,z1,z553,z2,z4,z5,z8]),(0,[z0,z1,z554,z2,z4,z5,z8]),(0,[z0,z1,z4,z109,z5,z148,z8])],[(0,[z49,z54,z0,z1,z4,z5,z8]),(0,[z0,z1,z555,z2,z4,z5,z8]),(0,[z0,z10,z1,z2,z227,z5,z8]),(0,[z0,z1,z4,z5,z148,z8,z279]),(0,[z0,z1,z2,z4,z5,z556,z8])],[(0,[z56,z0,z1,z2,z33,z5,z8]),(0,[z557,z0,z1,z2,z4,z5,z8]),(1,[z0,z1,z4,z5,z8,z223]),(0,[z0,z1,z2,z4,z5,z8,z558])]],
   [[(0,[z54,z0,z1,z137,z4,z5,z8]),(0,[z0,z1,z559,z2,z4,z5,z8]),(0,[z0,z1,z2,z4,z5,z8,z8])],[(0,[z9,z56,z0,z1,z2,z5,z8]),(0,[z75,z1,z2,z4,z257,z5,z8]),(1,[z0,z1,z107,z4,z5,z8]),(0,[z0,z560,z1,z2,z4,z5,z8])],[(0,[z61,z0,z1,z126,z4,z5,z8]),(1,[z75,z1,z2,z4,z5,z135]),(1,[z0,z1,z108,z4,z5,z8]),(0,[z0,z1,z2,z4,z561,z5,z8]),(0,[z0,z507,z1,z2,z4,z5,z8])],[(0,[z0,z1,z2,z4,z5,z8,z562]),(0,[z0,z1,z2,z4,z291,z243,z8]),(0,[z0,z1,z2,z4,z5,z563,z8]),(0,[z0,z1,z2,z45,z5,z261,z8])],[(0,[z0,z52,z1,z2,z4,z92,z8]),(0,[z0,z564,z1,z2,z4,z5,z8]),(0,[z0,z1,z2,z4,z565,z5,z8]),(0,[z0,z1,z2,z4,z109,z5,z8])],[(0,[z0,z1,z2,z4,z5,z566,z8]),(0,[z567,z0,z1,z2,z4,z5,z8]),(0,[z0,z52,z1,z2,z4,z134,z8]),(0,[z0,z1,z2,z4,z568,z5,z8])],[(0,[z0,z569,z1,z2,z4,z5,z8]),(1,[z0,z1,z2,z5,z570,z8]),(0,[z50,z0,z1,z2,z4,z5,z8]),(0,[z64,z0,z1,z2,z4,z5,z348]),(0,[z49,z0,z1,z4,z5,z8,z279]),(0,[z0,z1,z2,z4,z5,z571,z8]),(0,[z0,z1,z2,z149,z4,z5,z8])],[(0,[z81,z0,z1,z2,z126,z4,z5]),(0,[z75,z1,z137,z2,z4,z5,z8]),(0,[z0,z1,z2,z4,z572,z5,z8]),(0,[z0,z1,z2,z4,z5,z8,z573]),(0,[z0,z1,z2,z4,z574,z5,z8]),(0,[z0,z1,z2,z575,z4,z5,z8]),(0,[z0,z1,z236,z2,z4,z5,z148]),(0,[z0,z1,z2,z294,z4,z5,z8]),(0,[z0,z1,z2,z4,z92,z5,z134])]],
   [[(0,[z143,z0,z1,z271,z2,z4,z5]),(0,[z49,z0,z1,z2,z4,z5,z8]),(0,[z576,z0,z1,z2,z4,z5,z8])],[(1,[z0,z1,z301,z4,z5,z8]),(0,[z577,z0,z1,z2,z4,z5,z8]),(0,[z75,z0,z1,z271,z2,z4,z5]),(1,[z374,z0,z1,z2,z4,z8]),(0,[z0,z1,z2,z4,z5,z8,z578]),(0,[z0,z1,z2,z4,z5,z579,z8]),(0,[z49,z0,z1,z2,z227,z4,z5])],[(0,[z580,z0,z1,z2,z4,z5,z8]),(0,[z0,z1,z343,z4,z33,z5,z8]),(0,[z0,z1,z2,z4,z5,z581,z8])],[(0,[z582,z0,z1,z2,z4,z5,z8]),(0,[z0,z1,z2,z583,z4,z5,z8]),(0,[z0,z1,z2,z4,z5,z8,z584]),(0,[z259,z0,z15,z2,z4,z5,z8]),(0,[z0,z1,z2,z4,z5,z585,z8])],[(0,[z0,z1,z2,z4,z5,z586,z8]),(0,[z0,z1,z587,z2,z4,z5,z8]),(0,[z0,z1,z2,z4,z5,z588,z8]),(0,[z0,z1,z28,z2,z4,z5,z8]),(0,[z0,z1,z2,z4,z5,z8,z589])],[(0,[z590,z0,z1,z2,z4,z5,z8]),(0,[z155,z0,z1,z2,z4,z257,z8]),(0,[z0,z591,z1,z2,z4,z5,z8]),(0,[z0,z1,z2,z592,z4,z5,z8])],[(0,[z155,z0,z1,z2,z4,z5,z8]),(0,[z0,z1,z2,z4,z593,z5,z8]),(0,[z594,z0,z1,z2,z4,z5,z8]),(0,[z0,z1,z2,z4,z509,z5,z8]),(0,[z0,z1,z2,z595,z4,z5,z8]),(0,[z0,z1,z2,z227,z4,z5,z261])],[(0,[z0,z1,z133,z2,z4,z92,z8])]],
   [[(0,[z596,z0,z1,z2,z4,z5,z8]),(0,[z0,z170,z1,z2,z4,z5,z8]),(0,[z143,z1,z2,z4,z5,z94,z8]),(0,[z0,z1,z2,z597,z4,z5,z8]),(0,[z64,z0,z1,z2,z4,z92,z8]),(0,[z259,z0,z1,z2,z4,z5,z16]),(0,[z0,z1,z598,z2,z4,z5,z8]),(0,[z0,z1,z133,z2,z4,z5,z18]),(0,[z0,z1,z133,z2,z4,z134,z8])],[(0,[z0,z599,z1,z2,z4,z5,z8]),(0,[z64,z0,z1,z2,z4,z134,z8])],[(0,[z0,z1,z2,z321,z4,z5,z8]),(0,[z315,z0,z1,z2,z4,z5,z8]),(0,[z64,z0,z1,z2,z4,z53,z8]),(0,[z0,z600,z1,z2,z4,z5,z8])],[(0,[z76,z0,z302,z2,z4,z5,z8]),(0,[z0,z1,z2,z601,z4,z5,z8]),(0,[z0,z1,z55,z4,z114,z5,z8]),(0,[z0,z1,z4,z114,z5,z148,z8]),(0,[z0,z1,z2,z4,z5,z602,z8]),(0,[z0,z380,z2,z4,z5,z261,z8])],[(1,[z54,z1,z137,z4,z5,z8]),(0,[z54,z0,z1,z4,z5,z148,z8]),(0,[z0,z1,z2,z4,z5,z603,z8]),(0,[z267,z0,z1,z2,z4,z5,z8])],[(1,[z128,z1,z2,z151,z5,z8]),(0,[z143,z0,z1,z2,z4,z92,z5]),(1,[z0,z122,z118,z4,z5,z8])],[(0,[z37,z64,z0,z2,z4,z5,z8]),(0,[z61,z0,z1,z4,z109,z5,z8]),(0,[z1,z137,z2,z151,z4,z5,z8]),(0,[z75,z0,z1,z2,z4,z92,z5]),(0,[z64,z0,z2,z55,z4,z5,z8]),(0,[z0,z1,z604,z2,z4,z5,z8]),(0,[z0,z1,z605,z2,z4,z5,z8]),(0,[z0,z1,z2,z17,z45,z5,z8])],[(0,[z0,z1,z2,z4,z606,z5,z8]),(0,[z64,z0,z122,z2,z4,z5,z8]),(0,[z0,z1,z2,z4,z607,z5,z8]),(0,[z49,z0,z1,z271,z2,z4,z5]),(0,[z0,z1,z608,z2,z4,z5,z8]),(1,[z0,z1,z2,z4,z92,z18]),(1,[z262,z1,z2,z4,z5,z8])]],
   [[(0,[z0,z1,z2,z4,z340,z5,z8]),(0,[z0,z1,z2,z609,z4,z5,z8]),(0,[z0,z2,z25,z4,z243,z5,z8])],[(1,[z0,z1,z2,z142,z5,z8]),(0,[z0,z122,z1,z2,z4,z5,z8]),(0,[z0,z1,z2,z4,z5,z8,z610]),(0,[z0,z1,z2,z4,z5,z611,z8])],[(0,[z0,z1,z612,z2,z4,z5,z8]),(0,[z0,z1,z2,z613,z4,z5,z8]),(0,[z0,z614,z1,z2,z4,z5,z8]),(0,[z9,z0,z1,z2,z114,z5,z8]),(0,[z0,z1,z28,z2,z4,z109,z8]),(0,[z0,z1,z2,z4,z5,z222,z8])],[(0,[z0,z1,z20,z2,z4,z5,z8]),(0,[z0,z1,z2,z4,z323,z5,z8]),(0,[z615,z0,z1,z2,z4,z5,z8])],[(0,[z0,z1,z153,z2,z4,z114,z5])],[(0,[z0,z1,z2,z4,z5,z616,z8]),(0,[z0,z1,z2,z617,z4,z5,z8]),(0,[z0,z122,z118,z2,z4,z5,z8]),(1,[z259,z0,z2,z4,z5,z119]),(0,[z0,z1,z68,z2,z114,z5,z8]),(0,[z327,z0,z1,z2,z4,z5,z8]),(0,[z0,z1,z618,z2,z4,z5,z8]),(1,[z0,z1,z236,z4,z5,z148])],[(0,[z0,z1,z2,z4,z619,z5,z8])],[(0,[z0,z620,z1,z2,z4,z5,z8]),(0,[z75,z49,z0,z1,z2,z4,z5]),(0,[z621,z0,z1,z2,z4,z5,z8]),(0,[z0,z1,z68,z20,z4,z5,z8]),(0,[z0,z1,z622,z2,z4,z5,z8])]],
   [[(0,[z0,z1,z2,z4,z623,z5,z8]),(0,[z0,z1,z624,z2,z4,z5,z8]),(1,[z0,z1,z271,z2,z5,z261])],[(0,[z0,z1,z2,z4,z5,z625,z8]),(1,[z0,z1,z2,z4,z32,z8]),(0,[z0,z1,z2,z4,z5,z570,z8]),(0,[z0,z1,z2,z5,z570,z7,z8]),(0,[z626,z0,z1,z2,z4,z5,z8]),(0,[z9,z64,z0,z1,z2,z4,z8]),(0,[z0,z1,z271,z186,z4,z5,z8]),(0,[z262,z1,z2,z4,z5,z8,z18]),(0,[z0,z1,z2,z4,z5,z627,z8])],[(0,[z0,z1,z2,z628,z4,z5,z8]),(0,[z0,z1,z2,z4,z5,z8,z629]),(0,[z0,z1,z2,z4,z5,z630,z8]),(0,[z0,z1,z2,z4,z631,z5,z8])],[(0,[z0,z1,z2,z632,z4,z5,z8]),(0,[z0,z1,z2,z633,z4,z5,z8]),(0,[z75,z0,z1,z2,z4,z5,z94]),(0,[z0,z634,z1,z2,z4,z5,z8]),(0,[z9,z0,z1,z62,z2,z4,z8]),(0,[z0,z1,z635,z2,z4,z5,z8])],[(0,[z0,z1,z636,z2,z4,z5,z8]),(0,[z9,z155,z0,z1,z2,z4,z8]),(0,[z0,z52,z1,z2,z17,z4,z8]),(0,[z0,z1,z2,z4,z5,z8,z637]),(0,[z0,z1,z2,z4,z5,z8,z638])],[(0,[z639,z0,z1,z2,z4,z5,z8]),(0,[z0,z1,z2,z4,z640,z5,z8]),(0,[z0,z1,z2,z4,z188,z8,z119]),(0,[z0,z1,z236,z4,z5,z148,z8]),(0,[z372,z1,z271,z2,z4,z5,z8]),(0,[z0,z1,z183,z2,z4,z5,z8])],[(0,[z155,z0,z1,z2,z4,z7,z8]),(0,[z0,z641,z1,z2,z4,z5,z8]),(0,[z50,z0,z1,z118,z4,z5,z8]),(0,[z642,z0,z1,z2,z4,z5,z8]),(0,[z0,z643,z1,z2,z4,z5,z8]),(0,[z0,z1,z62,z4,z5,z29,z8])],[(0,[z0,z644,z1,z2,z4,z5,z8]),(0,[z6,z0,z1,z2,z4,z257,z8]),(0,[z0,z1,z2,z4,z243,z5,z8]),(0,[z0,z2,z4,z5,z410,z116,z8]),(0,[z645,z0,z1,z2,z4,z5,z8]),(0,[z0,z1,z2,z4,z646,z5,z8])]],
   [[(0,[z647,z0,z1,z2,z4,z5,z8]),(0,[z6,z0,z1,z2,z4,z5,z8]),(0,[z155,z1,z2,z4,z5,z7,z8]),(0,[z0,z1,z62,z2,z4,z109,z8]),(0,[z0,z1,z2,z4,z92,z5,z8])],[(0,[z648,z0,z1,z2,z4,z5,z8]),(0,[z210,z0,z1,z2,z5,z7,z8]),(1,[z0,z1,z2,z4,z5,z65]),(0,[z649,z0,z1,z2,z4,z5,z8]),(0,[z0,z1,z2,z650,z4,z5,z8]),(0,[z651,z0,z1,z2,z4,z5,z8]),(0,[z9,z0,z1,z2,z4,z8,z18])],[(1,[z0,z1,z2,z206,z5,z8]),(0,[z61,z49,z0,z1,z4,z5,z8]),(1,[z0,z1,z537,z2,z4,z5]),(0,[z0,z1,z2,z652,z4,z5,z8])],[(0,[z0,z356,z1,z2,z4,z5,z8]),(0,[z0,z1,z653,z2,z4,z5,z8]),(0,[z1,z271,z363,z2,z4,z5,z8]),(0,[z0,z1,z2,z654,z4,z5,z8])],[(0,[z0,z655,z1,z2,z4,z5,z8]),(0,[z656,z0,z1,z2,z4,z5,z8]),(0,[z0,z1,z2,z21,z4,z5,z8]),(0,[z0,z1,z2,z4,z5,z657,z8])],[(0,[z0,z1,z2,z4,z658,z5,z8]),(0,[z0,z1,z2,z659,z4,z5,z8]),(0,[z0,z1,z660,z2,z4,z5,z8]),(0,[z0,z1,z2,z114,z45,z5,z8]),(0,[z661,z0,z1,z2,z4,z5,z8])],[(0,[z0,z1,z662,z2,z4,z5,z8]),(0,[z663,z0,z1,z2,z4,z5,z8]),(0,[z0,z1,z2,z4,z5,z8,z664])],[(0,[z61,z1,z2,z126,z4,z5,z8]),(0,[z0,z1,z665,z2,z4,z5,z8]),(0,[z0,z1,z2,z4,z5,z666,z8]),(0,[z0,z15,z2,z25,z4,z5,z8]),(0,[z0,z1,z667,z2,z4,z5,z8]),(0,[z0,z1,z133,z2,z17,z4,z8])]],
   [[(0,[z0,z1,z2,z4,z668,z5,z8]),(0,[z0,z1,z537,z2,z4,z33,z5]),(0,[z128,z1,z2,z4,z5,z94,z8]),(0,[z64,z0,z1,z2,z17,z4,z8])],[(0,[z0,z1,z2,z4,z5,z669,z8]),(0,[z61,z0,z1,z4,z5,z148,z8]),(0,[z75,z1,z2,z4,z33,z5,z8]),(0,[z670,z0,z1,z2,z4,z5,z8]),(0,[z0,z10,z2,z25,z4,z5,z8]),(0,[z0,z1,z2,z4,z671,z5,z8]),(0,[z0,z1,z2,z4,z5,z672,z8]),(0,[z673,z0,z1,z2,z4,z5,z8]),(0,[z0,z1,z2,z4,z5,z8,z674])],[(0,[z0,z1,z2,z206,z4,z5,z8]),(0,[z0,z2,z25,z4,z14,z5,z8]),(1,[z0,z52,z2,z4,z14,z8]),(1,[z0,z1,z2,z284,z4,z5]),(1,[z0,z507,z2,z4,z5,z8]),(0,[z0,z1,z675,z2,z4,z5,z8])],[(0,[z0,z1,z2,z125,z4,z5,z8]),(0,[z0,z1,z2,z151,z114,z5,z8]),(1,[z0,z1,z2,z4,z509,z8]),(0,[z0,z1,z236,z2,z4,z5,z279]),(0,[z0,z1,z271,z2,z4,z5,z8]),(0,[z0,z1,z271,z2,z5,z261,z8]),(1,[z0,z1,z4,z5,z172,z8])],[(0,[z676,z0,z1,z2,z4,z5,z8]),(1,[z0,z2,z4,z323,z5,z8]),(0,[z677,z0,z1,z2,z4,z5,z8]),(0,[z0,z678,z1,z2,z4,z5,z8]),(0,[z0,z1,z2,z4,z5,z679,z8])],[(0,[z0,z1,z2,z4,z5,z8,z680])],[(0,[z0,z1,z2,z4,z5,z8,z681]),(0,[z49,z0,z1,z4,z114,z5,z8]),(0,[z0,z1,z2,z4,z5,z682,z8]),(0,[z0,z1,z2,z4,z683,z5,z8]),(0,[z0,z1,z4,z5,z172,z8,z18])],[(0,[z0,z1,z2,z4,z684,z5,z8]),(0,[z685,z0,z1,z2,z4,z5,z8]),(0,[z75,z61,z1,z2,z4,z5,z8]),(0,[z0,z686,z1,z2,z4,z5,z8]),(1,[z144,z0,z1,z4,z5,z8]),(0,[z0,z1,z2,z107,z4,z5,z8])]],
   [[(0,[z0,z1,z2,z687,z4,z5,z8]),(0,[z0,z1,z2,z4,z688,z5,z8]),(0,[z0,z1,z2,z4,z5,z8,z689]),(0,[z0,z1,z2,z4,z5,z690,z8])],[(0,[z0,z1,z171,z2,z4,z5,z7]),(0,[z0,z691,z1,z2,z4,z5,z8]),(0,[z0,z122,z1,z118,z4,z5,z8]),(0,[z0,z1,z2,z284,z4,z114,z5])],[(0,[z0,z692,z1,z2,z4,z5,z8]),(0,[z0,z693,z1,z2,z4,z5,z8])],[(0,[z0,z1,z694,z2,z4,z5,z8]),(0,[z50,z0,z2,z25,z4,z5,z8]),(0,[z0,z1,z20,z118,z4,z5,z8])],[(0,[z695,z0,z1,z2,z4,z5,z8]),(0,[z0,z1,z2,z4,z5,z8,z696]),(0,[z697,z0,z1,z2,z4,z5,z8]),(0,[z0,z1,z698,z2,z4,z5,z8])],[(0,[z0,z1,z2,z4,z699,z5,z8]),(0,[z0,z1,z2,z4,z5,z700,z8]),(0,[z0,z1,z2,z701,z4,z5,z8]),(1,[z0,z1,z28,z4,z109,z8]),(0,[z9,z0,z1,z2,z4,z45,z8]),(0,[z0,z1,z2,z4,z5,z134,z8])],[(0,[z702,z0,z1,z2,z4,z5,z8]),(0,[z0,z1,z2,z4,z5,z703,z8]),(0,[z0,z1,z2,z4,z5,z53,z8]),(0,[z0,z704,z1,z2,z4,z5,z8]),(0,[z0,z1,z2,z4,z5,z705,z8]),(0,[z0,z1,z2,z227,z4,z5,z8]),(0,[z0,z1,z271,z294,z4,z5,z8])],[(0,[z0,z1,z2,z706,z4,z5,z8]),(0,[z0,z1,z185,z2,z4,z5,z8])]]]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkB : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z1,z707,z2,z5,z8]),(0,[z0,z1,z2,z708,z5,z8]),(0,[z0,z1,z2,z142,z5,z8]),(0,[z1,z137,z709,z4,z5,z8]),(0,[z0,z1,z174,z171,z4,z5]),(0,[z0,z1,z710,z4,z5,z8]),(0,[z143,z0,z1,z2,z4,z509]),(0,[z64,z112,z0,z1,z2,z8]),(0,[z711,z1,z2,z4,z5,z8]),(0,[z0,z1,z2,z5,z712,z8]),(0,[z0,z1,z2,z4,z705,z18])],[(0,[z713,z0,z1,z2,z142,z8]),(0,[z0,z1,z2,z5,z261,z471])],[(0,[z315,z0,z1,z2,z3,z4]),(0,[z75,z1,z2,z335,z4,z5]),(0,[z714,z1,z2,z4,z5,z8]),(0,[z0,z1,z4,z5,z8,z715]),(0,[z184,z1,z2,z284,z4,z5])],[(0,[z0,z1,z2,z716,z5,z8]),(0,[z61,z81,z1,z4,z5,z8])],[(0,[z0,z1,z717,z4,z5,z8]),(0,[z184,z49,z1,z4,z5,z8]),(0,[z184,z2,z4,z323,z5,z8]),(0,[z0,z1,z236,z4,z5,z148])],[(0,[z76,z533,z2,z4,z5,z8]),(0,[z0,z1,z718,z2,z4,z5]),(0,[z368,z0,z2,z45,z5,z8])],[(0,[z0,z1,z2,z4,z719,z8]),(0,[z0,z1,z2,z4,z5,z720]),(0,[z0,z1,z2,z721,z5,z8]),(0,[z0,z1,z722,z2,z4,z8]),(0,[z0,z1,z723,z4,z5,z8]),(0,[z0,z724,z2,z4,z5,z8])],[(0,[z0,z1,z2,z4,z725,z8]),(0,[z0,z1,z152,z4,z5,z8]),(0,[z155,z1,z2,z4,z106,z5]),(0,[z0,z1,z153,z2,z4,z5]),(0,[z1,z2,z4,z5,z726,z8]),(0,[z0,z727,z2,z4,z5,z8]),(0,[z0,z1,z271,z2,z5,z261])]],
   [[(0,[z0,z1,z728,z4,z5,z8]),(0,[z0,z1,z2,z4,z5,z729]),(0,[z0,z1,z730,z2,z5,z8])],[(0,[z24,z0,z2,z435,z5,z8]),(0,[z731,z0,z1,z2,z4,z5]),(0,[z0,z2,z732,z142,z5,z8]),(0,[z1,z137,z4,z451,z5,z8]),(0,[z155,z1,z2,z4,z7,z8]),(0,[z733,z0,z1,z2,z4,z5])],[(0,[z0,z1,z2,z4,z734,z8]),(0,[z37,z2,z4,z640,z5,z8]),(0,[z194,z267,z1,z4,z5,z8]),(1,[z0,z1,z2,z5,z735])],[(0,[z140,z1,z2,z4,z5,z8])],[(0,[z409,z1,z2,z151,z5,z8]),(0,[z0,z1,z495,z2,z4,z134]),(0,[z0,z736,z2,z4,z5,z8])],[(0,[z0,z1,z171,z2,z4,z5]),(0,[z143,z1,z444,z2,z4,z5]),(0,[z0,z2,z5,z255,z8,z158])],[(0,[z0,z1,z2,z4,z5,z737]),(0,[z0,z738,z2,z4,z5,z8]),(0,[z0,z1,z2,z739,z5,z8])],[(0,[z0,z1,z153,z4,z5,z148])]],
   [[(0,[z0,z1,z2,z4,z740,z8]),(0,[z0,z15,z2,z4,z5,z198]),(0,[z0,z1,z185,z2,z4,z8])],[(0,[z76,z614,z2,z4,z5,z8]),(0,[z0,z1,z2,z206,z5,z8]),(0,[z0,z1,z174,z4,z5,z8]),(0,[z54,z1,z351,z4,z5,z8]),(0,[z0,z741,z2,z4,z5,z8]),(0,[z0,z1,z742,z4,z5,z8]),(0,[z0,z507,z2,z43,z5,z8]),(0,[z0,z1,z2,z92,z255,z18])],[(0,[z0,z1,z604,z114,z5,z8]),(0,[z0,z1,z4,z109,z8,z204])],[(0,[z713,z0,z1,z2,z4,z8]),(0,[z9,z0,z1,z2,z4,z348]),(0,[z0,z1,z2,z17,z4,z348]),(0,[z0,z2,z4,z5,z743,z8]),(0,[z0,z1,z2,z4,z5,z744]),(0,[z0,z1,z2,z17,z45,z8])],[(0,[z0,z1,z171,z4,z340,z5]),(0,[z64,z0,z2,z4,z31,z8]),(0,[z0,z1,z2,z4,z745,z8]),(0,[z166,z0,z2,z17,z4,z8])],[(0,[z0,z1,z746,z4,z5,z8]),(0,[z194,z0,z1,z523,z5,z8]),(0,[z166,z0,z2,z4,z5,z16]),(1,[z0,z1,z747,z5,z8]),(0,[z9,z0,z1,z2,z255,z8]),(0,[z0,z1,z271,z186,z5,z261])],[(0,[z0,z537,z2,z256,z4,z5]),(0,[z0,z1,z2,z4,z5,z748]),(0,[z0,z1,z2,z4,z749,z8]),(0,[z0,z1,z2,z750,z5,z8]),(0,[z751,z0,z2,z4,z5,z8])],[(0,[z0,z1,z4,z5,z752,z8]),(0,[z0,z753,z2,z4,z5,z8]),(0,[z9,z327,z0,z2,z5,z8])]],
   [[(0,[z0,z1,z2,z4,z754,z8]),(0,[z0,z1,z755,z2,z4,z5]),(0,[z0,z1,z756,z2,z5,z8]),(0,[z0,z1,z4,z5,z148,z280])],[(0,[z61,z0,z293,z4,z5,z8]),(0,[z0,z1,z757,z2,z4,z8]),(0,[z143,z0,z1,z186,z4,z5]),(0,[z50,z0,z55,z4,z5,z8]),(0,[z0,z507,z2,z4,z5,z8]),(0,[z1,z2,z4,z5,z8,z758]),(0,[z0,z1,z2,z284,z4,z5]),(0,[z759,z0,z2,z4,z5,z8])],[(0,[z64,z0,z2,z4,z669,z8]),(0,[z0,z2,z4,z5,z222,z8]),(0,[z0,z1,z2,z4,z509,z8]),(0,[z64,z0,z2,z4,z631,z8]),(0,[z0,z760,z2,z4,z5,z8]),(0,[z166,z2,z4,z5,z8,z231])],[(0,[z1,z2,z151,z142,z5,z8]),(0,[z0,z1,z2,z4,z5,z761]),(0,[z0,z762,z2,z4,z5,z8])],[(0,[z0,z1,z2,z763,z4,z5]),(0,[z0,z1,z2,z4,z5,z764]),(0,[z56,z170,z2,z33,z5,z8]),(0,[z0,z1,z2,z4,z5,z765]),(0,[z0,z1,z28,z43,z109,z8]),(0,[z766,z1,z2,z4,z5,z8])],[(0,[z49,z465,z0,z1,z4,z5]),(0,[z0,z2,z4,z5,z767,z8]),(0,[z0,z1,z4,z5,z8,z768]),(0,[z267,z1,z2,z4,z509,z8]),(0,[z769,z0,z2,z4,z5,z8]),(0,[z166,z0,z2,z4,z92,z18])],[(0,[z0,z1,z770,z4,z5,z8]),(0,[z771,z0,z1,z2,z4,z8]),(0,[z194,z259,z0,z4,z5,z119]),(0,[z0,z1,z2,z284,z4,z123]),(0,[z0,z258,z4,z5,z8,z158])],[(0,[z0,z1,z20,z21,z5,z8])]],
   [[(0,[z0,z1,z2,z4,z772,z8]),(0,[z0,z1,z118,z142,z5,z8]),(0,[z1,z2,z709,z4,z5,z8]),(0,[z0,z1,z2,z773,z5,z8]),(0,[z0,z343,z256,z4,z5,z8]),(0,[z0,z774,z2,z4,z5,z8]),(0,[z368,z0,z2,z17,z4,z8])],[(0,[z61,z1,z391,z4,z5,z8]),(0,[z128,z1,z2,z773,z5,z8]),(0,[z1,z2,z4,z5,z775,z135]),(0,[z143,z1,z2,z4,z5,z775]),(0,[z327,z0,z55,z4,z5,z8]),(0,[z49,z0,z1,z4,z5,z115]),(1,[z0,z1,z4,z776,z8]),(0,[z0,z1,z2,z45,z777,z8])],[(0,[z327,z0,z153,z2,z4,z5]),(0,[z0,z1,z28,z4,z132,z8]),(0,[z0,z1,z778,z4,z5,z8])],[(0,[z0,z356,z2,z5,z570,z8]),(0,[z50,z0,z293,z4,z5,z8]),(0,[z1,z2,z4,z5,z8,z779]),(0,[z0,z1,z4,z509,z8,z223]),(0,[z262,z1,z2,z4,z5,z119])],[(0,[z0,z1,z780,z4,z5,z8]),(0,[z0,z1,z781,z4,z5,z8]),(0,[z0,z1,z2,z4,z5,z782]),(0,[z0,z303,z2,z4,z14,z8])],[(0,[z61,z1,z21,z151,z5,z8]),(0,[z0,z1,z783,z4,z5,z8]),(0,[z0,z1,z784,z4,z5,z8])],[(0,[z0,z1,z785,z4,z5,z8]),(0,[z0,z1,z2,z4,z5,z786]),(0,[z9,z0,z1,z2,z306,z8])],[(0,[z0,z1,z2,z4,z5,z8]),(0,[z0,z1,z787,z4,z5,z8]),(0,[z0,z1,z2,z788,z5,z8]),(0,[z0,z2,z4,z5,z789,z8]),(0,[z790,z1,z2,z4,z5,z8]),(0,[z791,z1,z2,z4,z5,z8]),(0,[z64,z0,z2,z4,z53,z8])]],
   [[(0,[z0,z1,z2,z4,z792,z8]),(0,[z0,z283,z55,z4,z5,z8]),(1,[z0,z2,z4,z5,z761]),(0,[z372,z1,z236,z2,z4,z5]),(0,[z0,z1,z2,z4,z793,z8])],[(0,[z1,z2,z4,z5,z8,z19]),(0,[z0,z1,z21,z658,z5,z8]),(0,[z0,z10,z2,z5,z222,z8]),(0,[z0,z1,z2,z5,z794,z348]),(0,[z0,z1,z2,z4,z776,z8]),(0,[z9,z368,z0,z2,z116,z8]),(0,[z795,z1,z2,z4,z5,z8])],[(0,[z267,z1,z2,z4,z5,z8]),(0,[z0,z1,z2,z4,z796,z5]),(0,[z0,z118,z785,z4,z5,z8]),(0,[z797,z1,z2,z4,z5,z8]),(0,[z798,z1,z2,z4,z5,z8]),(0,[z184,z1,z2,z4,z123,z8])],[(0,[z0,z1,z2,z799,z5,z8]),(0,[z800,z0,z1,z4,z5,z8]),(0,[z327,z0,z185,z2,z4,z8])],[(0,[z61,z1,z4,z5,z250,z8]),(0,[z0,z1,z801,z4,z5,z8]),(0,[z1,z2,z802,z4,z5,z8]),(0,[z0,z15,z107,z4,z5,z8]),(0,[z1,z4,z5,z172,z8,z231])],[(0,[z210,z0,z1,z2,z106,z5]),(0,[z75,z1,z2,z4,z71,z5]),(0,[z75,z0,z1,z2,z523,z5]),(0,[z0,z91,z2,z4,z5,z8]),(0,[z0,z1,z2,z803,z4,z5]),(0,[z24,z0,z2,z671,z5,z8]),(0,[z804,z1,z2,z4,z5,z8]),(1,[z0,z1,z2,z777,z8])],[(0,[z315,z0,z170,z2,z4,z8]),(0,[z1,z2,z4,z5,z8,z775]),(0,[z0,z122,z235,z4,z5,z8]),(0,[z259,z267,z2,z4,z5,z119]),(0,[z1,z153,z2,z4,z113,z5]),(0,[z0,z1,z2,z227,z73,z5])],[(0,[z0,z1,z805,z4,z5,z8]),(0,[z315,z0,z2,z256,z4,z8]),(0,[z0,z1,z2,z806,z5,z8]),(0,[z2,z4,z323,z113,z5,z8])]],
   [[(0,[z76,z400,z2,z4,z5,z8]),(0,[z0,z1,z21,z142,z5,z8]),(0,[z61,z1,z709,z4,z5,z8]),(0,[z0,z356,z2,z4,z106,z5]),(0,[z0,z1,z807,z4,z5,z8]),(0,[z49,z0,z1,z583,z4,z5]),(0,[z0,z107,z4,z5,z8,z119]),(0,[z0,z1,z319,z21,z5,z8])],[(0,[z61,z1,z126,z142,z5,z8]),(0,[z0,z808,z2,z4,z5,z8]),(0,[z809,z0,z1,z4,z5,z8]),(0,[z1,z2,z4,z257,z8,z455]),(0,[z75,z0,z293,z2,z4,z5]),(0,[z374,z24,z0,z2,z243,z8]),(0,[z0,z10,z2,z5,z630,z8]),(0,[z327,z2,z4,z113,z5,z8]),(0,[z0,z810,z2,z4,z5,z8])],[(0,[z54,z1,z709,z4,z5,z8]),(0,[z0,z1,z811,z4,z5,z8]),(0,[z0,z1,z2,z5,z161,z8]),(0,[z0,z1,z2,z812,z5,z348]),(0,[z0,z1,z258,z17,z4,z8])],[(1,[z0,z785,z4,z5,z8]),(0,[z184,z1,z153,z2,z4,z5]),(0,[z372,z1,z271,z2,z5,z261])],[(0,[z0,z245,z118,z4,z5,z8]),(0,[z24,z0,z2,z688,z5,z8]),(0,[z0,z328,z2,z4,z5,z16]),(0,[z0,z1,z2,z813,z5,z8])],[(0,[z0,z1,z2,z814,z5,z8]),(0,[z0,z815,z2,z4,z5,z8]),(0,[z155,z210,z1,z2,z7,z8]),(0,[z6,z1,z2,z4,z385,z8]),(0,[z267,z1,z2,z5,z161,z8]),(0,[z816,z1,z2,z4,z5,z8]),(0,[z817,z1,z2,z4,z5,z8]),(0,[z0,z271,z2,z5,z261,z222])],[(0,[z56,z2,z256,z33,z5,z8]),(0,[z0,z785,z55,z4,z5,z8]),(0,[z0,z1,z2,z4,z818,z8]),(0,[z0,z2,z4,z5,z16,z584])],[(0,[z0,z1,z2,z4,z5,z819]),(0,[z315,z128,z0,z1,z2,z8]),(0,[z64,z0,z2,z4,z79,z8]),(0,[z0,z1,z523,z5,z8,z223]),(0,[z0,z1,z2,z284,z45,z5]),(0,[z820,z1,z2,z4,z5,z8]),(0,[z0,z380,z271,z2,z5,z261])]],
   [[(0,[z56,z1,z2,z142,z5,z8]),(0,[z1,z2,z151,z90,z5,z8]),(0,[z315,z56,z0,z1,z2,z8]),(0,[z0,z1,z4,z5,z821,z8]),(0,[z0,z1,z2,z45,z666,z8]),(0,[z64,z0,z107,z4,z5,z8])],[(0,[z822,z302,z2,z4,z5,z8]),(0,[z0,z170,z2,z3,z4,z5]),(0,[z75,z1,z363,z2,z4,z5]),(0,[z50,z0,z785,z4,z5,z8]),(0,[z64,z0,z2,z4,z87,z8]),(0,[z0,z1,z823,z4,z5,z8]),(0,[z259,z0,z2,z523,z5,z119]),(0,[z0,z824,z2,z4,z5,z8]),(0,[z0,z1,z68,z123,z114,z8]),(0,[z166,z0,z4,z5,z172,z8])],[(0,[z315,z0,z1,z2,z4,z8]),(0,[z0,z1,z2,z5,z192,z8]),(0,[z0,z15,z2,z4,z5,z16]),(0,[z0,z825,z2,z4,z5,z8])],[(0,[z0,z1,z2,z5,z826,z8]),(0,[z0,z1,z827,z4,z5,z8]),(0,[z0,z828,z2,z4,z5,z8]),(0,[z1,z2,z151,z773,z5,z8]),(0,[z0,z1,z2,z4,z829,z8]),(0,[z1,z2,z5,z161,z8,z19]),(0,[z9,z0,z1,z2,z123,z8]),(0,[z0,z293,z20,z4,z5,z8]),(0,[z49,z0,z293,z4,z5,z279]),(0,[z1,z2,z4,z92,z231,z18]),(0,[z0,z1,z258,z4,z92,z18]),(0,[z262,z1,z258,z4,z5,z8])],[(0,[z0,z4,z340,z42,z5,z8]),(0,[z0,z1,z2,z106,z5,z570]),(0,[z144,z143,z0,z1,z4,z5]),(0,[z0,z830,z2,z4,z5,z8])],[(0,[z0,z1,z831,z2,z4,z5]),(0,[z1,z2,z142,z5,z94,z8]),(0,[z0,z1,z2,z4,z832,z8]),(0,[z0,z122,z2,z4,z5,z348])],[(0,[z75,z61,z49,z1,z4,z5]),(0,[z0,z1,z2,z4,z833,z8]),(1,[z1,z2,z4,z5,z775]),(0,[z834,z1,z2,z4,z5,z8]),(0,[z835,z0,z2,z4,z5,z8]),(0,[z0,z2,z4,z92,z158,z18])],[(0,[z56,z1,z152,z4,z5,z8]),(0,[z155,z356,z2,z4,z7,z8]),(0,[z9,z0,z1,z107,z5,z8]),(0,[z140,z49,z1,z2,z4,z5])]],
   [[(0,[z0,z1,z2,z4,z5,z117])],[(0,[z56,z1,z537,z2,z33,z5]),(0,[z194,z143,z0,z1,z4,z5]),(0,[z0,z1,z2,z4,z123,z8]),(0,[z0,z1,z4,z776,z29,z8]),(0,[z0,z1,z28,z60,z109,z8])],[(0,[z37,z38,z2,z4,z5,z117]),(0,[z61,z1,z126,z206,z5,z8]),(0,[z143,z1,z2,z275,z4,z5]),(0,[z327,z0,z2,z4,z5,z8]),(0,[z24,z0,z2,z291,z243,z8]),(0,[z0,z1,z4,z836,z5,z8]),(0,[z837,z1,z2,z4,z5,z8])],[(0,[z0,z1,z838,z4,z5,z8]),(0,[z0,z1,z537,z343,z4,z5]),(0,[z0,z839,z2,z4,z5,z8]),(0,[z0,z356,z171,z2,z4,z5]),(0,[z0,z52,z2,z4,z743,z8]),(0,[z0,z1,z2,z4,z509,z18])],[(0,[z0,z840,z2,z4,z5,z8]),(0,[z0,z1,z841,z2,z5,z8]),(0,[z49,z0,z1,z4,z5,z229]),(0,[z0,z1,z2,z5,z842,z8]),(0,[z843,z1,z2,z4,z5,z8]),(0,[z9,z64,z24,z0,z2,z8]),(0,[z0,z1,z133,z2,z4,z134])],[(0,[z0,z1,z2,z844,z142,z5]),(0,[z0,z1,z845,z4,z5,z8]),(0,[z1,z2,z4,z257,z833,z8]),(0,[z75,z1,z2,z4,z502,z5]),(0,[z0,z1,z747,z114,z5,z8]),(0,[z846,z1,z2,z4,z5,z8]),(0,[z0,z1,z2,z5,z735,z228])],[(0,[z0,z1,z343,z4,z5,z8]),(0,[z0,z1,z2,z847,z4,z5]),(0,[z0,z569,z55,z4,z5,z8]),(0,[z374,z24,z0,z1,z2,z8]),(0,[z0,z1,z62,z89,z4,z8]),(0,[z848,z0,z1,z4,z5,z8]),(0,[z262,z1,z2,z17,z4,z8])],[(0,[z0,z1,z2,z4,z849,z8]),(0,[z155,z2,z4,z42,z7,z8]),(0,[z0,z356,z174,z4,z5,z8]),(0,[z210,z0,z1,z174,z5,z8]),(0,[z262,z1,z2,z4,z5,z16]),(0,[z0,z2,z4,z5,z850,z8])]],
   [[(0,[z0,z1,z851,z4,z5,z8]),(0,[z0,z1,z373,z21,z5,z8]),(0,[z0,z2,z55,z4,z509,z8])],[(0,[z0,z1,z2,z4,z5,z852]),(0,[z56,z1,z2,z32,z33,z8]),(0,[z0,z1,z2,z227,z606,z5]),(0,[z1,z2,z4,z5,z853,z8]),(0,[z0,z1,z2,z149,z5,z8])],[(0,[z24,z0,z2,z4,z509,z8]),(0,[z854,z0,z2,z4,z5,z8])],[(0,[z0,z1,z855,z4,z5,z8]),(0,[z155,z1,z2,z4,z833,z8]),(0,[z1,z2,z284,z4,z113,z5]),(0,[z0,z1,z236,z294,z4,z5]),(0,[z0,z1,z2,z5,z261,z496]),(0,[z0,z1,z2,z4,z5,z735])],[(0,[z0,z1,z2,z4,z5,z856]),(0,[z61,z1,z499,z4,z5,z8]),(0,[z0,z1,z857,z4,z5,z8]),(0,[z9,z0,z1,z2,z339,z8]),(0,[z0,z858,z2,z4,z5,z8]),(0,[z859,z0,z1,z4,z5,z8]),(0,[z259,z0,z2,z4,z509,z8])],[(0,[z374,z24,z0,z2,z4,z8]),(0,[z259,z0,z2,z4,z5,z761]),(0,[z0,z1,z21,z747,z5,z8]),(0,[z0,z1,z2,z227,z5,z735])],[(0,[z0,z860,z2,z4,z5,z8]),(0,[z0,z1,z4,z106,z340,z5]),(0,[z0,z1,z4,z5,z861,z8]),(0,[z194,z0,z55,z4,z5,z8]),(0,[z0,z10,z1,z183,z2,z8]),(0,[z0,z1,z2,z123,z45,z8]),(0,[z9,z368,z0,z2,z5,z8]),(0,[z0,z1,z2,z5,z255,z8]),(0,[z0,z2,z4,z862,z5,z8])],[(0,[z0,z1,z2,z4,z863,z8]),(0,[z1,z363,z2,z4,z5,z8]),(0,[z0,z1,z864,z4,z5,z8]),(0,[z0,z865,z2,z4,z5,z8]),(0,[z866,z1,z2,z4,z5,z8]),(0,[z0,z2,z25,z4,z509,z8]),(0,[z0,z2,z4,z5,z867,z8]),(0,[z0,z1,z153,z2,z4,z123]),(0,[z262,z1,z2,z4,z92,z18])]],
   [[(0,[z0,z1,z2,z4,z868,z8]),(0,[z0,z1,z271,z2,z572,z5])],[(0,[z0,z2,z4,z106,z42,z5])],[(0,[z0,z1,z4,z869,z5,z8]),(0,[z0,z1,z183,z2,z4,z8]),(0,[z0,z2,z4,z5,z8,z870]),(0,[z0,z871,z2,z4,z5,z8])],[(0,[z184,z1,z2,z4,z5,z8]),(0,[z0,z1,z2,z17,z241,z8]),(0,[z872,z1,z2,z4,z5,z8]),(0,[z0,z28,z165,z4,z109,z8])],[(0,[z315,z56,z1,z2,z33,z8]),(0,[z0,z1,z2,z4,z5,z873]),(0,[z0,z2,z4,z5,z8,z158]),(0,[z0,z1,z2,z4,z188,z8]),(0,[z259,z0,z4,z5,z223,z119])],[(0,[z0,z1,z874,z2,z5,z8]),(0,[z0,z1,z4,z875,z5,z8]),(0,[z0,z2,z25,z100,z5,z8]),(0,[z0,z1,z301,z4,z5,z353]),(0,[z0,z1,z876,z4,z5,z8]),(0,[z0,z1,z2,z4,z291,z8]),(0,[z194,z0,z25,z4,z5,z8]),(0,[z0,z1,z2,z877,z5,z8])],[(0,[z0,z1,z2,z4,z878,z8]),(0,[z0,z1,z4,z5,z8,z879]),(0,[z0,z1,z2,z4,z5,z880]),(0,[z1,z2,z4,z5,z881,z348]),(0,[z0,z1,z153,z294,z4,z5]),(0,[z0,z1,z271,z294,z5,z261])],[(0,[z56,z1,z2,z3,z33,z5]),(0,[z0,z1,z2,z4,z5,z882]),(0,[z0,z1,z2,z883,z5,z8]),(0,[z0,z380,z2,z4,z5,z8]),(0,[z64,z0,z608,z2,z4,z8]),(0,[z267,z1,z2,z4,z188,z8]),(0,[z1,z2,z4,z5,z8,z884]),(0,[z0,z1,z885,z4,z5,z8])]],
   [[(0,[z0,z1,z2,z4,z886,z8]),(0,[z56,z1,z2,z773,z5,z8]),(0,[z75,z1,z4,z5,z146,z135]),(0,[z0,z1,z107,z45,z5,z8]),(0,[z0,z1,z186,z4,z5,z8]),(0,[z0,z2,z284,z4,z323,z5]),(0,[z0,z1,z2,z17,z255,z8])],[(0,[z0,z1,z887,z2,z4,z8]),(0,[z0,z1,z2,z4,z5,z888]),(0,[z0,z1,z2,z4,z889,z8]),(0,[z0,z1,z890,z4,z5,z8]),(0,[z0,z2,z891,z4,z5,z8]),(0,[z24,z0,z2,z5,z222,z8]),(0,[z0,z52,z2,z4,z505,z8]),(0,[z0,z380,z2,z4,z265,z8])],[(0,[z210,z0,z1,z2,z5,z8]),(0,[z0,z2,z4,z14,z513,z8]),(0,[z0,z1,z2,z892,z5,z8]),(0,[z0,z1,z2,z4,z893,z5])],[(0,[z0,z1,z2,z894,z5,z8]),(0,[z0,z1,z2,z4,z5,z895]),(0,[z0,z1,z271,z2,z5,z735]),(0,[z2,z4,z5,z8,z158,z231])],[(0,[z0,z1,z896,z4,z5,z8]),(0,[z75,z144,z0,z1,z4,z5]),(0,[z0,z1,z2,z897,z5,z8]),(0,[z327,z0,z2,z4,z123,z8])],[(0,[z0,z356,z2,z4,z5,z8]),(0,[z0,z170,z2,z4,z32,z8]),(0,[z0,z1,z4,z898,z5,z8]),(0,[z0,z899,z2,z4,z5,z8]),(0,[z0,z1,z900,z4,z5,z8])],[(0,[z0,z1,z2,z4,z5,z901]),(0,[z1,z152,z4,z5,z94,z8]),(0,[z0,z1,z2,z4,z902,z8]),(0,[z903,z1,z2,z4,z5,z8])],[(0,[z49,z0,z1,z142,z5,z8]),(0,[z267,z2,z25,z4,z5,z8]),(0,[z1,z2,z4,z5,z8,z904]),(0,[z0,z1,z2,z4,z905,z8])]],
   [[(0,[z906,z0,z2,z4,z5,z8]),(0,[z9,z0,z560,z1,z2,z8]),(0,[z0,z907,z2,z4,z5,z8]),(0,[z0,z2,z4,z222,z265,z8])],[(0,[z0,z1,z2,z4,z5,z908]),(0,[z0,z1,z2,z909,z5,z8]),(1,[z1,z2,z773,z5,z8]),(1,[z0,z1,z4,z5,z786]),(0,[z140,z49,z0,z1,z4,z5]),(0,[z0,z2,z4,z5,z8,z910]),(0,[z0,z4,z5,z172,z8,z158])],[(0,[z0,z1,z2,z4,z911,z8]),(0,[z0,z1,z2,z912,z5,z8]),(0,[z1,z2,z4,z5,z8,z404]),(0,[z1,z2,z4,z5,z8,z231]),(0,[z327,z0,z118,z4,z5,z8]),(0,[z0,z2,z4,z5,z16,z761]),(0,[z0,z1,z2,z43,z5,z8])],[(0,[z0,z1,z2,z913,z4,z5]),(0,[z0,z1,z4,z5,z914,z8]),(0,[z0,z1,z2,z5,z915,z8]),(1,[z64,z112,z0,z2,z8]),(0,[z0,z916,z2,z4,z5,z8])],[],[(0,[z0,z2,z4,z42,z5,z8]),(0,[z61,z81,z0,z1,z4,z5]),(0,[z0,z1,z2,z5,z917,z8]),(0,[z0,z918,z2,z4,z5,z8]),(0,[z1,z919,z2,z4,z5,z8]),(0,[z0,z1,z68,z284,z114,z5]),(0,[z920,z0,z2,z4,z5,z8]),(0,[z0,z1,z133,z2,z4,z141])],[(0,[z0,z1,z2,z921,z4,z5]),(0,[z0,z170,z537,z2,z4,z5]),(0,[z24,z0,z2,z243,z5,z8]),(0,[z1,z2,z4,z509,z8,z19]),(0,[z9,z0,z1,z2,z265,z8])],[(0,[z0,z1,z2,z4,z922,z8]),(0,[z38,z822,z2,z4,z5,z8]),(0,[z0,z378,z118,z4,z5,z8]),(0,[z0,z2,z25,z5,z161,z8]),(0,[z262,z1,z133,z2,z4,z5])]],
   [[(0,[z923,z0,z1,z2,z5,z8]),(0,[z155,z1,z4,z340,z7,z8]),(0,[z924,z0,z1,z2,z5,z8]),(0,[z0,z2,z4,z5,z925,z8]),(0,[z926,z0,z2,z4,z5,z8]),(0,[z927,z1,z2,z4,z5,z8]),(0,[z166,z0,z2,z149,z5,z8])],[(0,[z0,z1,z2,z4,z743,z8]),(0,[z0,z928,z2,z4,z5,z8])],[(0,[z0,z1,z929,z4,z5,z8]),(0,[z0,z1,z2,z930,z5,z8]),(0,[z64,z0,z2,z407,z4,z8]),(0,[z0,z1,z931,z4,z5,z8]),(0,[z0,z932,z2,z4,z5,z8])],[(0,[z75,z0,z1,z2,z4,z509]),(0,[z933,z0,z1,z4,z5,z8]),(0,[z934,z1,z2,z4,z5,z8]),(0,[z935,z0,z1,z4,z5,z8]),(0,[z262,z1,z4,z5,z172,z8])],[(0,[z37,z38,z2,z4,z5,z8]),(0,[z0,z2,z4,z936,z5,z8]),(0,[z327,z0,z68,z114,z5,z8]),(0,[z0,z1,z2,z4,z265,z8])],[(0,[z0,z1,z937,z4,z5,z8]),(0,[z0,z1,z68,z153,z114,z5]),(0,[z0,z1,z4,z5,z8,z786]),(0,[z0,z1,z133,z2,z4,z793])],[(0,[z61,z81,z1,z126,z4,z5]),(0,[z0,z1,z2,z938,z5,z8]),(0,[z9,z615,z0,z1,z2,z8]),(0,[z0,z183,z2,z4,z222,z8])],[(0,[z939,z0,z1,z2,z5,z8]),(0,[z0,z2,z5,z161,z222,z8]),(0,[z940,z0,z2,z4,z5,z8]),(0,[z0,z941,z2,z4,z5,z8])]],
   [[(0,[z0,z1,z2,z4,z942,z8])],[(0,[z0,z1,z2,z943,z4,z5]),(0,[z54,z1,z4,z574,z5,z8]),(0,[z0,z1,z152,z21,z5,z8])],[(0,[z0,z1,z944,z2,z4,z5]),(0,[z0,z1,z945,z4,z5,z8]),(0,[z1,z2,z4,z5,z8,z946]),(0,[z947,z1,z2,z4,z5,z8]),(0,[z0,z1,z2,z4,z5,z793])],[(0,[z0,z1,z2,z4,z5,z948]),(0,[z0,z2,z732,z4,z5,z8]),(0,[z0,z2,z4,z5,z8,z949]),(0,[z184,z1,z118,z4,z5,z8]),(1,[z374,z24,z0,z2,z8]),(0,[z112,z0,z2,z14,z5,z8]),(0,[z140,z49,z1,z4,z5,z279])],[(0,[z143,z1,z2,z4,z5,z94]),(0,[z0,z2,z25,z5,z212,z8]),(0,[z0,z1,z4,z109,z776,z8])],[(0,[z0,z2,z950,z4,z5,z8]),(0,[z0,z165,z2,z4,z5,z8]),(0,[z0,z1,z294,z4,z5,z8]),(0,[z1,z2,z4,z5,z951,z8])],[(0,[z952,z0,z1,z2,z5,z8]),(0,[z0,z1,z953,z2,z4,z5]),(1,[z0,z2,z4,z743,z8]),(0,[z64,z112,z0,z2,z5,z8])],[(1,[z1,z709,z4,z5,z8]),(0,[z1,z537,z2,z4,z5,z94]),(0,[z0,z2,z256,z4,z32,z8]),(0,[z954,z1,z2,z4,z5,z8]),(0,[z0,z1,z955,z4,z5,z8])]],
   [[(0,[z0,z1,z2,z4,z5,z956]),(0,[z184,z1,z2,z33,z5,z8]),(0,[z194,z1,z4,z5,z8,z19])],[(0,[z0,z957,z2,z4,z5,z8]),(0,[z0,z507,z2,z60,z5,z8])],[(0,[z1,z2,z523,z5,z8,z19]),(0,[z0,z1,z68,z185,z114,z8])],[(0,[z0,z1,z2,z5,z958,z8]),(0,[z61,z1,z551,z4,z5,z8]),(0,[z0,z2,z4,z959,z5,z8]),(0,[z0,z1,z2,z4,z509,z348])],[(0,[z0,z2,z4,z5,z603,z119]),(0,[z0,z1,z4,z747,z5,z8]),(0,[z49,z327,z0,z4,z5,z8]),(0,[z0,z1,z271,z183,z2,z261])],[(0,[z1,z2,z4,z113,z5,z8]),(0,[z0,z1,z960,z4,z5,z8]),(0,[z75,z144,z1,z2,z4,z5]),(0,[z184,z1,z68,z114,z5,z8]),(0,[z0,z1,z2,z227,z5,z228])],[(0,[z0,z1,z961,z4,z5,z8]),(0,[z0,z1,z2,z4,z5,z962]),(0,[z0,z118,z4,z432,z5,z8]),(0,[z0,z153,z2,z4,z323,z5])],[(0,[z0,z248,z2,z4,z5,z16]),(0,[z143,z0,z1,z2,z523,z5]),(0,[z0,z2,z4,z743,z53,z8]),(0,[z0,z1,z4,z5,z963,z8]),(1,[z0,z1,z2,z4,z793]),(0,[z0,z964,z2,z4,z5,z8])]],
   [[(0,[z0,z1,z321,z4,z5,z8]),(0,[z0,z1,z4,z109,z329,z8]),(0,[z965,z0,z1,z2,z4,z8]),(0,[z0,z68,z323,z114,z5,z8]),(0,[z9,z0,z507,z2,z4,z8]),(0,[z49,z0,z1,z4,z5,z279]),(0,[z1,z363,z186,z4,z5,z8])],[(0,[z0,z1,z2,z4,z5,z966]),(0,[z0,z1,z967,z4,z5,z8]),(0,[z0,z1,z4,z5,z968,z8])],[(0,[z37,z38,z321,z4,z5,z8]),(0,[z0,z1,z2,z969,z5,z8]),(0,[z970,z1,z2,z4,z5,z8]),(0,[z0,z380,z183,z2,z4,z8]),(0,[z0,z1,z149,z5,z172,z8])],[(0,[z315,z1,z2,z4,z94,z8]),(0,[z0,z971,z2,z4,z5,z8]),(0,[z0,z972,z2,z4,z5,z8]),(0,[z1,z2,z4,z5,z833,z8]),(0,[z973,z0,z1,z2,z4,z5]),(0,[z0,z1,z2,z974,z5,z8]),(0,[z0,z2,z4,z14,z743,z8]),(0,[z184,z1,z21,z4,z5,z8]),(0,[z975,z0,z1,z2,z4,z5])],[(0,[z0,z1,z2,z976,z5,z8]),(0,[z75,z1,z2,z4,z5,z440]),(0,[z75,z0,z1,z186,z4,z5]),(0,[z372,z1,z186,z4,z5,z8])],[(0,[z61,z1,z341,z4,z5,z8]),(0,[z0,z1,z2,z5,z794,z8])],[(0,[z0,z1,z2,z4,z977,z8]),(0,[z61,z81,z1,z2,z4,z5]),(0,[z0,z1,z4,z340,z5,z8]),(0,[z0,z1,z2,z4,z978,z5]),(0,[z9,z0,z1,z2,z525,z8]),(0,[z979,z0,z1,z2,z4,z8]),(0,[z0,z1,z258,z149,z5,z8])],[(0,[z315,z0,z1,z152,z4,z8]),(0,[z0,z1,z2,z3,z4,z32]),(0,[z0,z1,z980,z4,z5,z8]),(0,[z75,z1,z2,z4,z5,z19]),(0,[z0,z1,z2,z60,z5,z8])]],
   [[(0,[z61,z72,z1,z4,z5,z8]),(0,[z0,z1,z2,z4,z5,z348]),(0,[z981,z1,z2,z4,z5,z8])],[(0,[z0,z1,z2,z4,z982,z8]),(0,[z128,z1,z2,z5,z401,z8]),(0,[z166,z0,z2,z4,z5,z8])],[(0,[z49,z372,z1,z2,z4,z5])],[(0,[z0,z1,z983,z4,z5,z8]),(0,[z0,z1,z2,z4,z5,z984]),(0,[z0,z1,z2,z985,z5,z8]),(0,[z9,z184,z1,z2,z5,z8]),(0,[z49,z1,z4,z5,z404,z279])],[(0,[z0,z1,z2,z986,z5,z8]),(0,[z0,z1,z2,z4,z5,z987]),(0,[z0,z1,z2,z4,z5,z988]),(0,[z75,z1,z2,z4,z5,z775]),(0,[z0,z122,z2,z4,z509,z8]),(0,[z800,z0,z1,z4,z5,z348]),(0,[z9,z0,z1,z2,z43,z8])],[(0,[z61,z1,z474,z4,z5,z8]),(0,[z989,z1,z2,z4,z5,z8]),(0,[z1,z2,z4,z5,z8,z990]),(0,[z0,z1,z2,z5,z991,z8]),(0,[z49,z0,z1,z185,z4,z8]),(0,[z49,z0,z91,z4,z5,z279])],[(0,[z0,z1,z2,z992,z5,z8]),(0,[z1,z709,z126,z4,z5,z8]),(0,[z54,z1,z4,z5,z8,z638]),(0,[z1,z537,z363,z2,z4,z5]),(0,[z804,z1,z2,z4,z5,z348]),(0,[z9,z0,z1,z258,z4,z8]),(0,[z0,z1,z2,z5,z261,z735])],[(0,[z0,z1,z993,z4,z5,z8]),(0,[z0,z1,z2,z4,z994,z8]),(0,[z49,z0,z1,z4,z320,z5]),(0,[z0,z2,z4,z5,z995,z8])]],
   [[(0,[z0,z1,z2,z996,z5,z8]),(0,[z0,z997,z2,z4,z5,z8]),(0,[z194,z0,z1,z4,z509,z8]),(0,[z1,z185,z2,z4,z113,z8]),(0,[z0,z1,z2,z777,z116,z8]),(0,[z0,z1,z5,z255,z172,z8])],[(0,[z0,z1,z2,z4,z5,z998]),(0,[z75,z170,z2,z4,z5,z8]),(0,[z155,z1,z171,z2,z4,z7])],[(0,[z0,z1,z2,z999,z5,z8]),(0,[z1000,z0,z1,z2,z4,z8]),(0,[z0,z2,z4,z1001,z5,z8]),(0,[z0,z1,z2,z523,z509,z8]),(0,[z9,z0,z380,z2,z5,z8])],[(0,[z0,z1,z2,z125,z4,z5]),(0,[z0,z1,z152,z114,z5,z8]),(0,[z210,z0,z1,z340,z5,z8])],[(0,[z0,z1,z174,z5,z570,z8]),(0,[z0,z1,z68,z114,z5,z8]),(0,[z0,z1,z2,z4,z793,z18])],[(0,[z0,z1,z2,z4,z5,z1002]),(0,[z0,z1,z4,z5,z8,z1003]),(0,[z6,z1,z2,z4,z257,z8]),(0,[z1004,z0,z2,z4,z5,z8]),(0,[z368,z0,z2,z4,z5,z8]),(0,[z0,z1,z1005,z4,z5,z8])],[(0,[z0,z2,z256,z4,z5,z8]),(0,[z0,z1,z1006,z2,z4,z8]),(0,[z0,z1,z2,z4,z5,z1007]),(0,[z372,z1,z2,z4,z5,z8]),(0,[z1,z305,z2,z33,z5,z8]),(0,[z0,z1,z20,z176,z5,z8]),(0,[z1008,z1,z2,z4,z5,z8])],[]],
   [[(0,[z0,z1,z1009,z2,z4,z8]),(0,[z1,z2,z773,z33,z5,z8]),(0,[z0,z293,z4,z114,z5,z8]),(0,[z0,z1,z4,z5,z1010,z8])],[(0,[z0,z1,z321,z4,z5,z117]),(0,[z0,z1,z2,z1011,z5,z8]),(0,[z0,z1012,z2,z4,z5,z8]),(0,[z0,z2,z4,z1013,z5,z8]),(0,[z1014,z1,z2,z4,z5,z8])],[(0,[z0,z1,z2,z844,z4,z5]),(0,[z0,z2,z4,z5,z1015,z8]),(0,[z0,z1,z1016,z2,z4,z5]),(0,[z0,z1,z2,z4,z134,z573]),(0,[z0,z1,z1017,z4,z5,z8]),(0,[z0,z1,z4,z92,z172,z18])],[(0,[z0,z1,z2,z1018,z5,z8]),(0,[z0,z1,z2,z1019,z5,z8]),(0,[z61,z1,z126,z4,z5,z8]),(0,[z0,z1,z2,z4,z5,z1020]),(0,[z194,z0,z293,z4,z5,z8]),(1,[z140,z49,z1,z4,z5]),(0,[z49,z0,z1,z294,z4,z5])],[(0,[z0,z1,z55,z142,z5,z8]),(0,[z0,z1,z1021,z4,z5,z8]),(0,[z128,z1,z2,z609,z5,z8]),(0,[z1,z2,z4,z833,z7,z8]),(0,[z0,z1,z2,z4,z1022,z8]),(0,[z0,z2,z4,z5,z8,z1023]),(0,[z0,z1,z2,z1024,z5,z8]),(0,[z9,z368,z0,z2,z4,z8]),(0,[z1,z271,z363,z2,z5,z261])],[(0,[z0,z1,z4,z5,z8,z1025]),(0,[z0,z1,z2,z4,z1026,z8]),(0,[z75,z1,z2,z4,z5,z345]),(0,[z155,z1,z2,z570,z7,z8]),(0,[z194,z0,z1,z4,z5,z8]),(0,[z0,z1,z1027,z4,z5,z8]),(0,[z0,z52,z2,z4,z619,z8]),(0,[z0,z185,z2,z4,z323,z8]),(0,[z1,z363,z294,z4,z5,z8])],[(0,[z38,z2,z4,z5,z8,z475]),(0,[z0,z1,z68,z142,z5,z8])],[(0,[z0,z1,z2,z4,z1028,z8]),(0,[z49,z0,z1,z4,z5,z460]),(0,[z0,z170,z152,z4,z5,z8]),(0,[z0,z1,z2,z4,z1029,z8]),(0,[z1030,z1,z2,z4,z5,z8]),(0,[z0,z1,z2,z523,z5,z8]),(0,[z0,z1,z260,z114,z5,z8]),(0,[z0,z2,z4,z5,z1031,z8])]],
   [[(0,[z75,z1,z537,z2,z4,z5]),(0,[z75,z194,z0,z1,z4,z5]),(0,[z75,z72,z1,z2,z4,z5])],[(0,[z75,z1,z2,z4,z5,z353]),(0,[z184,z1,z2,z151,z5,z8]),(0,[z0,z1,z2,z1001,z5,z8]),(0,[z0,z10,z2,z1001,z5,z8]),(0,[z372,z1,z294,z4,z5,z8])],[(0,[z0,z1032,z2,z4,z5,z8]),(0,[z0,z1,z1033,z4,z5,z8]),(0,[z267,z1,z2,z523,z5,z8]),(0,[z0,z15,z2,z4,z5,z761])],[(0,[z1,z2,z4,z5,z94,z353]),(0,[z0,z1034,z2,z4,z5,z8]),(0,[z0,z1,z4,z188,z8,z223]),(0,[z0,z1,z1035,z2,z4,z5])],[(0,[z0,z822,z2,z4,z5,z8]),(0,[z0,z1,z2,z4,z1036,z8]),(0,[z1037,z1,z2,z4,z5,z8]),(0,[z0,z507,z2,z17,z4,z8])],[(0,[z1,z152,z151,z4,z5,z8]),(0,[z0,z1,z152,z4,z32,z8]),(0,[z0,z1,z107,z4,z5,z8]),(0,[z24,z0,z2,z5,z161,z8])],[(0,[z0,z1,z2,z1038,z5,z8]),(0,[z0,z1,z2,z4,z5,z1039]),(0,[z75,z1,z2,z4,z5,z135]),(0,[z24,z0,z608,z2,z5,z8]),(0,[z267,z1,z4,z5,z8,z223]),(0,[z262,z166,z2,z4,z5,z8])],[(0,[z0,z1,z4,z5,z148,z464]),(0,[z56,z1,z152,z33,z5,z8]),(0,[z75,z144,z1,z4,z5,z135]),(0,[z0,z1,z258,z4,z5,z8])]],
   [[(0,[z0,z1,z2,z1040,z4,z5]),(0,[z9,z0,z1,z2,z671,z8]),(0,[z194,z0,z1,z5,z161,z8]),(0,[z0,z2,z4,z1041,z5,z8])],[(0,[z0,z122,z4,z5,z8,z433]),(0,[z374,z0,z2,z25,z4,z8]),(0,[z64,z0,z2,z4,z238,z8]),(0,[z0,z1,z62,z4,z776,z8])],[(0,[z75,z1,z193,z2,z4,z5]),(0,[z315,z0,z1,z537,z2,z4]),(0,[z49,z0,z1,z4,z5,z637]),(0,[z1,z1042,z2,z4,z5,z8]),(0,[z1,z2,z4,z1043,z5,z8])],[(0,[z210,z0,z356,z2,z5,z8]),(0,[z0,z1,z2,z4,z1044,z8]),(0,[z0,z1,z20,z747,z5,z8]),(0,[z9,z0,z1,z2,z777,z8])],[(0,[z61,z1,z30,z4,z5,z8]),(0,[z0,z1,z2,z1045,z4,z5]),(0,[z0,z122,z167,z4,z5,z8]),(0,[z0,z1,z2,z5,z1046,z8]),(0,[z184,z327,z2,z4,z5,z8]),(0,[z0,z1047,z2,z4,z5,z8]),(0,[z0,z1,z1048,z2,z4,z8]),(0,[z0,z1,z1049,z4,z5,z8])],[(0,[z0,z1,z2,z4,z5,z1050]),(0,[z54,z1,z27,z4,z5,z8]),(0,[z6,z1,z2,z4,z833,z8]),(0,[z0,z293,z2,z4,z5,z8]),(0,[z374,z0,z1,z2,z4,z8]),(0,[z1051,z1,z2,z4,z5,z8])],[(0,[z0,z1,z2,z4,z1052,z5]),(0,[z0,z1,z2,z4,z1053,z8]),(1,[z0,z2,z1001,z5,z8]),(0,[z1054,z0,z2,z4,z5,z8]),(0,[z1,z2,z4,z5,z8,z1055])],[(0,[z315,z0,z1,z343,z4,z8]),(0,[z0,z1,z2,z1056,z5,z8])]],
   [[(0,[z0,z1,z718,z2,z142,z5]),(0,[z0,z1057,z2,z4,z5,z8]),(0,[z0,z1,z1058,z4,z5,z8]),(0,[z1059,z1,z2,z4,z5,z8]),(0,[z0,z1,z1060,z2,z4,z8]),(0,[z0,z165,z2,z43,z5,z8]),(0,[z0,z1,z2,z4,z1061,z8]),(0,[z166,z0,z2,z5,z255,z8])],[(0,[z1062,z0,z2,z4,z5,z8]),(0,[z0,z1,z2,z4,z1063,z8]),(0,[z1064,z0,z1,z2,z5,z8]),(0,[z0,z2,z25,z187,z5,z8]),(0,[z0,z1,z2,z4,z777,z8])],[(0,[z81,z54,z0,z1,z4,z5]),(0,[z210,z0,z2,z42,z5,z8]),(1,[z75,z144,z1,z4,z5]),(0,[z0,z1,z2,z1065,z5,z8]),(0,[z64,z0,z2,z4,z134,z16]),(0,[z0,z1,z2,z509,z161,z8]),(0,[z327,z0,z2,z45,z5,z8]),(0,[z0,z1,z185,z153,z2,z4]),(0,[z0,z1,z2,z4,z1066,z8]),(0,[z1067,z0,z1,z4,z5,z8]),(0,[z1068,z0,z1,z2,z4,z5])],[],[(0,[z0,z2,z3,z256,z4,z5]),(0,[z0,z1,z537,z2,z4,z32]),(0,[z259,z0,z2,z4,z509,z119]),(0,[z140,z1,z4,z5,z148,z8]),(0,[z0,z1,z2,z227,z5,z282]),(0,[z9,z166,z0,z2,z4,z8])],[(0,[z76,z822,z2,z4,z5,z8]),(0,[z0,z1069,z2,z4,z5,z8]),(0,[z0,z1070,z2,z4,z5,z8]),(0,[z0,z1,z1071,z4,z5,z8])],[(0,[z1072,z0,z1,z4,z5,z8]),(0,[z0,z2,z4,z14,z36,z8]),(0,[z61,z1,z583,z4,z5,z8]),(0,[z0,z152,z256,z4,z5,z8]),(0,[z0,z1,z1073,z2,z4,z8]),(0,[z9,z0,z2,z410,z116,z8])],[(0,[z0,z1,z2,z4,z1074,z8]),(0,[z0,z1,z2,z227,z5,z452]),(0,[z0,z2,z4,z1075,z5,z8])]],
   [[(0,[z0,z1,z2,z4,z1076,z8]),(0,[z0,z1077,z2,z4,z5,z8]),(0,[z0,z2,z785,z4,z5,z8]),(0,[z1078,z1,z2,z4,z5,z8]),(0,[z0,z1,z2,z4,z1079,z8]),(1,[z9,z368,z0,z2,z8])],[(0,[z0,z1,z2,z5,z1080,z8]),(0,[z128,z1,z2,z151,z5,z8]),(0,[z184,z1,z4,z5,z148,z8])],[(0,[z0,z1,z2,z4,z5,z1081]),(0,[z0,z1,z2,z4,z5,z775]),(0,[z0,z1,z4,z5,z8,z1082]),(0,[z0,z1,z271,z2,z261,z265])],[(0,[z262,z1,z2,z4,z5,z8]),(0,[z0,z1,z2,z1083,z5,z8]),(0,[z0,z1,z1084,z4,z5,z8]),(0,[z1085,z1,z2,z4,z5,z8]),(0,[z0,z1,z68,z747,z5,z8]),(0,[z0,z1,z236,z4,z5,z786]),(0,[z0,z1,z2,z4,z92,z18])],[(0,[z0,z356,z4,z340,z5,z8]),(0,[z374,z24,z0,z2,z5,z8]),(0,[z140,z49,z1,z4,z5,z8])],[(0,[z0,z1,z2,z1086,z5,z8]),(0,[z0,z1,z236,z338,z4,z5]),(0,[z0,z1,z4,z5,z148,z519]),(0,[z194,z0,z122,z4,z5,z8]),(0,[z0,z2,z25,z4,z5,z348]),(0,[z0,z1,z185,z2,z284,z4])],[(0,[z0,z1,z2,z4,z5,z1087]),(0,[z1088,z1,z2,z4,z5,z8])],[(0,[z0,z170,z2,z4,z5,z8]),(0,[z0,z1,z2,z4,z5,z1089]),(0,[z315,z0,z1,z2,z21,z8]),(0,[z75,z1,z2,z4,z5,z424]),(0,[z0,z1,z2,z4,z5,z1090]),(0,[z24,z0,z2,z417,z5,z8]),(0,[z0,z2,z4,z5,z410,z8])]],
   [[(0,[z0,z2,z4,z5,z1091,z8]),(0,[z327,z0,z107,z4,z5,z8]),(0,[z0,z1,z1092,z4,z5,z8]),(0,[z1093,z1,z2,z4,z5,z8]),(0,[z0,z1,z199,z114,z5,z8]),(0,[z1,z2,z4,z1094,z5,z8]),(0,[z0,z1,z2,z1095,z5,z8])],[(0,[z1,z137,z4,z5,z8,z273]),(0,[z155,z1,z2,z4,z106,z7]),(0,[z24,z0,z1,z183,z2,z8]),(0,[z259,z0,z2,z4,z5,z119])],[(0,[z1096,z0,z1,z4,z5,z8]),(0,[z75,z1,z301,z4,z5,z8]),(1,[z1,z2,z4,z833,z8]),(0,[z210,z0,z1,z171,z2,z5]),(0,[z0,z2,z4,z14,z8,z93]),(0,[z0,z1097,z2,z4,z5,z8]),(0,[z0,z1,z1098,z2,z4,z5])],[(0,[z61,z1,z125,z126,z4,z5]),(0,[z184,z1,z2,z45,z5,z8]),(0,[z49,z0,z1,z153,z4,z5]),(0,[z0,z1,z2,z4,z5,z1099])],[(0,[z0,z1100,z2,z4,z5,z8]),(0,[z0,z1,z152,z3,z4,z5]),(0,[z24,z267,z2,z4,z5,z8]),(0,[z64,z112,z0,z2,z4,z8]),(0,[z259,z2,z4,z5,z19,z119])],[(0,[z0,z1,z2,z4,z32,z8]),(0,[z0,z122,z293,z4,z5,z8]),(0,[z0,z1,z1101,z4,z5,z8]),(0,[z1102,z0,z2,z4,z5,z8])],[(0,[z0,z1,z301,z4,z5,z117]),(0,[z0,z1,z1103,z4,z5,z8]),(0,[z143,z0,z293,z2,z4,z5]),(0,[z0,z107,z4,z14,z5,z8]),(0,[z1104,z1,z2,z4,z5,z8]),(0,[z1,z68,z113,z114,z5,z8]),(0,[z166,z0,z258,z4,z5,z8])],[(0,[z0,z1105,z2,z4,z5,z8]),(0,[z56,z1,z2,z33,z5,z8]),(0,[z1,z1106,z2,z4,z5,z8]),(0,[z0,z1,z2,z123,z43,z8]),(0,[z1107,z1,z2,z4,z5,z8]),(0,[z0,z380,z2,z45,z5,z8])]],
   [[(0,[z0,z1,z2,z45,z406,z8]),(0,[z49,z0,z1,z4,z5,z786]),(0,[z0,z1,z2,z1108,z5,z8])],[(0,[z1109,z0,z1,z2,z4,z8]),(0,[z0,z171,z2,z4,z42,z5]),(0,[z0,z1,z2,z4,z1110,z8]),(0,[z0,z1,z2,z1111,z5,z8])],[(0,[z0,z1,z2,z5,z1112,z8]),(0,[z194,z0,z1,z4,z188,z8]),(0,[z1,z2,z149,z5,z8,z231])],[(0,[z144,z1,z4,z5,z94,z8]),(0,[z0,z1,z2,z4,z1113,z8]),(0,[z64,z0,z2,z4,z53,z348]),(0,[z9,z262,z1,z2,z4,z8])],[(0,[z37,z822,z2,z4,z5,z8]),(0,[z1114,z0,z2,z4,z5,z8]),(0,[z259,z0,z2,z5,z161,z119]),(0,[z0,z1,z2,z523,z188,z8])],[(0,[z0,z1,z4,z5,z8,z1115]),(0,[z155,z210,z0,z1,z2,z8]),(0,[z0,z1,z2,z4,z5,z65]),(0,[z64,z0,z2,z4,z53,z65]),(0,[z0,z1116,z2,z4,z5,z8])],[(0,[z1117,z0,z1,z2,z4,z5]),(0,[z0,z1,z537,z2,z4,z5]),(0,[z143,z1,z363,z2,z4,z5]),(0,[z0,z1,z2,z1118,z4,z5]),(0,[z0,z1,z20,z550,z5,z8]),(0,[z0,z1,z258,z5,z255,z8]),(0,[z1119,z0,z2,z4,z5,z8]),(0,[z0,z2,z4,z1120,z5,z8])],[(0,[z0,z1,z2,z4,z5,z353]),(0,[z0,z1,z142,z5,z148,z8]),(0,[z75,z1,z2,z4,z5,z460]),(0,[z0,z1,z152,z537,z4,z5]),(0,[z1121,z0,z1,z4,z5,z8]),(0,[z155,z74,z1,z2,z4,z8]),(0,[z0,z2,z4,z5,z16,z348]),(0,[z0,z1,z1122,z2,z4,z5]),(0,[z0,z1,z185,z4,z148,z8]),(0,[z0,z1,z2,z17,z43,z8]),(0,[z0,z1,z4,z5,z786,z279]),(0,[z0,z1,z4,z5,z148,z786])]],
   [[(0,[z0,z1,z4,z5,z8,z146]),(0,[z64,z0,z2,z192,z53,z8])],[(0,[z37,z38,z2,z4,z5,z353]),(0,[z81,z1,z137,z2,z4,z5]),(0,[z0,z1,z2,z1123,z5,z8]),(0,[z0,z2,z42,z5,z570,z8]),(0,[z1,z2,z4,z5,z94,z775]),(0,[z24,z0,z2,z456,z5,z8]),(0,[z0,z1,z2,z4,z1124,z8]),(0,[z0,z1,z2,z4,z1125,z8]),(0,[z1126,z1,z2,z4,z5,z8]),(0,[z24,z0,z2,z1001,z5,z8]),(0,[z0,z1,z2,z812,z5,z8])],[(0,[z75,z1,z2,z142,z5,z8]),(0,[z0,z1,z1127,z4,z5,z8]),(0,[z0,z1,z2,z4,z5,z1128])],[(0,[z1,z301,z4,z5,z94,z8]),(0,[z0,z1129,z2,z4,z5,z8]),(0,[z0,z1,z2,z4,z1130,z8]),(0,[z0,z507,z28,z4,z109,z8]),(0,[z0,z1,z4,z1131,z5,z8])],[(0,[z0,z1,z340,z5,z570,z8]),(0,[z1,z2,z4,z1132,z5,z8]),(0,[z0,z1,z2,z1133,z5,z8])],[(0,[z0,z1,z1134,z4,z5,z8]),(0,[z210,z6,z0,z1,z2,z8]),(0,[z0,z10,z2,z25,z5,z8]),(0,[z0,z165,z2,z60,z5,z8]),(0,[z0,z1,z28,z4,z776,z8]),(0,[z1135,z0,z1,z2,z5,z8])],[(0,[z0,z1,z4,z5,z8,z1136]),(0,[z0,z1,z2,z5,z1137,z8]),(0,[z75,z1,z48,z2,z4,z5]),(0,[z0,z1,z2,z5,z1138,z8]),(0,[z0,z2,z25,z1001,z5,z8]),(0,[z0,z52,z2,z4,z14,z8])],[(0,[z0,z1,z2,z4,z1139,z8]),(0,[z0,z1,z4,z5,z172,z8]),(0,[z262,z1,z2,z4,z92,z5])]],
   [[(0,[z54,z0,z293,z4,z5,z8]),(0,[z0,z2,z4,z323,z5,z8]),(0,[z0,z1,z2,z4,z5,z1140]),(0,[z1,z2,z4,z5,z8,z1141]),(0,[z9,z368,z0,z1,z2,z8]),(0,[z1,z2,z5,z255,z8,z231])],[(0,[z822,z1,z2,z4,z5,z8]),(0,[z75,z1,z152,z4,z5,z8]),(0,[z143,z1,z2,z4,z5,z19]),(0,[z9,z0,z1,z2,z646,z8])],[(0,[z0,z1142,z2,z4,z5,z8]),(0,[z0,z1,z2,z747,z5,z8]),(0,[z0,z1,z2,z5,z1143,z8])],[(0,[z76,z302,z2,z4,z5,z8]),(0,[z0,z1,z2,z886,z142,z8]),(0,[z144,z0,z1,z4,z5,z8]),(0,[z9,z0,z1,z2,z44,z8]),(0,[z0,z1,z2,z4,z92,z437]),(0,[z0,z122,z785,z4,z5,z8]),(0,[z0,z1,z2,z4,z1144,z8]),(0,[z0,z1,z2,z1145,z4,z8])],[(0,[z1,z2,z4,z5,z94,z492]),(0,[z1,z2,z4,z5,z94,z493]),(0,[z0,z2,z4,z5,z761,z119]),(0,[z1,z2,z4,z5,z8,z1146]),(0,[z0,z1,z2,z45,z265,z8])],[(0,[z0,z1,z2,z1147,z5,z8]),(0,[z0,z2,z4,z5,z8,z1148]),(0,[z0,z1,z1149,z4,z5,z8]),(0,[z0,z1,z2,z149,z92,z18]),(0,[z0,z1,z2,z4,z92,z793]),(0,[z262,z1,z2,z149,z5,z8])],[(0,[z0,z170,z343,z4,z5,z8]),(0,[z0,z1,z2,z4,z5,z1150]),(0,[z24,z0,z2,z371,z5,z8]),(0,[z0,z1,z62,z4,z29,z8]),(0,[z0,z1,z271,z2,z539,z5]),(0,[z1,z1151,z2,z4,z5,z8]),(0,[z0,z1,z2,z4,z134,z793])],[(0,[z112,z0,z52,z1,z2,z8]),(0,[z0,z1,z1152,z2,z4,z5]),(0,[z1153,z0,z1,z4,z5,z8])]],
   [[(0,[z1154,z0,z1,z2,z5,z8]),(0,[z0,z1,z152,z142,z5,z8]),(0,[z0,z691,z2,z4,z5,z119]),(0,[z0,z1,z2,z1155,z4,z5]),(0,[z140,z1,z236,z2,z4,z5])],[(0,[z0,z1,z1156,z4,z5,z8]),(0,[z1,z2,z4,z123,z113,z8]),(0,[z0,z1,z28,z4,z109,z8]),(0,[z0,z1,z62,z4,z585,z8])],[(0,[z0,z1,z4,z5,z968,z348]),(0,[z9,z0,z1,z2,z284,z5]),(0,[z9,z0,z1,z2,z86,z8]),(0,[z262,z1,z2,z5,z255,z8])],[(0,[z0,z2,z4,z1157,z5,z8]),(0,[z0,z1,z2,z4,z5,z1158]),(0,[z64,z0,z2,z4,z384,z8]),(0,[z1159,z1,z2,z4,z5,z8]),(0,[z9,z0,z1,z2,z87,z8]),(0,[z0,z1,z2,z4,z1160,z8]),(0,[z64,z112,z0,z2,z53,z8]),(0,[z0,z1,z2,z17,z308,z8]),(0,[z0,z1161,z2,z4,z5,z8])],[(0,[z0,z2,z4,z1162,z5,z8]),(0,[z0,z1,z2,z3,z4,z5]),(0,[z170,z2,z4,z5,z94,z8]),(0,[z0,z1,z343,z4,z32,z8]),(0,[z1,z2,z4,z106,z257,z5]),(0,[z0,z1,z174,z4,z106,z5]),(0,[z24,z0,z107,z243,z5,z8]),(0,[z0,z15,z2,z4,z5,z278]),(0,[z0,z1,z2,z5,z777,z8])],[(1,[z822,z2,z4,z5,z8]),(0,[z0,z1,z321,z4,z5,z353]),(0,[z0,z1,z171,z2,z5,z570]),(0,[z0,z1,z2,z4,z1163,z8]),(0,[z24,z0,z108,z243,z5,z8]),(0,[z0,z1,z4,z5,z8,z1164]),(0,[z1,z4,z5,z8,z19,z223]),(0,[z0,z1165,z2,z4,z5,z8])],[(0,[z0,z1,z2,z4,z5,z1166]),(0,[z0,z1167,z2,z4,z5,z8]),(0,[z56,z1,z343,z33,z5,z8]),(0,[z0,z174,z4,z42,z5,z8]),(0,[z1168,z1,z2,z4,z5,z8]),(0,[z0,z1,z4,z5,z8,z223]),(0,[z1,z2,z4,z188,z8,z19]),(0,[z1169,z0,z1,z2,z4,z8])],[(0,[z0,z1170,z2,z4,z5,z8])]],
   [[(0,[z0,z1,z1171,z4,z5,z8]),(0,[z315,z0,z1,z2,z114,z8]),(0,[z0,z2,z1001,z243,z5,z8]),(0,[z0,z1,z2,z4,z1172,z8]),(0,[z1,z1173,z2,z4,z5,z8]),(0,[z0,z1,z1174,z4,z5,z8]),(0,[z1,z2,z4,z5,z8,z1175]),(0,[z262,z2,z4,z5,z8,z158])],[(0,[z184,z1,z2,z142,z5,z8]),(0,[z0,z1,z108,z4,z5,z8]),(0,[z0,z1,z2,z4,z1176,z8]),(0,[z1,z258,z4,z5,z8,z231])],[(0,[z0,z1,z4,z5,z1177,z8]),(0,[z0,z1,z2,z4,z5,z1178]),(0,[z374,z0,z10,z1,z2,z8]),(0,[z166,z0,z2,z4,z5,z348])],[(0,[z0,z1,z2,z1179,z5,z8]),(0,[z0,z1,z1180,z4,z5,z8]),(0,[z155,z1,z2,z4,z437,z8]),(0,[z0,z1,z2,z1181,z5,z8]),(0,[z327,z0,z4,z5,z148,z8])],[(0,[z0,z1,z1182,z4,z5,z8]),(0,[z0,z1,z2,z5,z1183,z8]),(0,[z0,z2,z4,z5,z1184,z8]),(0,[z0,z118,z107,z4,z5,z8])],[(0,[z0,z1,z2,z5,z570,z8])],[(0,[z0,z1185,z2,z4,z5,z8]),(0,[z259,z0,z2,z4,z188,z119]),(0,[z0,z2,z4,z509,z16,z8]),(0,[z0,z2,z4,z123,z323,z8]),(0,[z1186,z0,z2,z4,z5,z8]),(0,[z0,z1,z2,z17,z777,z8])],[(0,[z1,z2,z4,z773,z5,z8]),(0,[z56,z74,z1,z2,z5,z8]),(0,[z184,z1,z55,z4,z5,z8]),(0,[z1187,z1,z2,z4,z5,z8]),(0,[z0,z1,z2,z188,z161,z8])]],
   [[(0,[z0,z1,z301,z4,z5,z8]),(0,[z0,z1,z1188,z4,z5,z8]),(0,[z0,z1,z2,z4,z5,z1189]),(0,[z0,z1,z2,z5,z1190,z8])],[(0,[z37,z2,z4,z5,z588,z8]),(0,[z9,z467,z0,z1,z2,z8]),(0,[z166,z0,z2,z4,z5,z119]),(0,[z184,z1,z68,z4,z5,z8]),(0,[z327,z0,z2,z284,z4,z5]),(0,[z0,z1,z2,z5,z735,z8])],[(0,[z37,z38,z301,z4,z5,z8])],[(0,[z0,z1,z1191,z4,z5,z8]),(0,[z0,z1,z709,z4,z5,z8]),(0,[z81,z0,z1,z2,z4,z5]),(0,[z155,z1,z174,z4,z7,z8]),(0,[z0,z1,z2,z4,z92,z348])],[(0,[z0,z1,z62,z4,z473,z8]),(0,[z0,z1,z1192,z4,z5,z8]),(0,[z0,z1,z2,z4,z1193,z8]),(0,[z0,z1,z2,z4,z134,z348]),(0,[z0,z2,z4,z5,z8,z761]),(0,[z166,z0,z2,z4,z92,z8])],[(0,[z0,z1,z133,z2,z4,z521]),(0,[z1,z2,z4,z5,z881,z8]),(0,[z0,z1,z2,z4,z1194,z8]),(0,[z166,z0,z2,z4,z134,z8])],[(0,[z1,z2,z4,z5,z19,z353]),(0,[z906,z0,z2,z142,z5,z8]),(0,[z0,z1,z1195,z2,z5,z8]),(0,[z0,z1,z2,z4,z5,z1196]),(0,[z251,z0,z2,z4,z5,z119]),(0,[z24,z194,z0,z4,z5,z8])],[(0,[z1197,z0,z1,z2,z4,z5])]],
   [[(0,[z315,z75,z1,z2,z4,z8]),(0,[z0,z1,z5,z161,z8,z223])],[(0,[z0,z2,z55,z4,z5,z348]),(0,[z0,z1,z1198,z4,z5,z8]),(0,[z0,z1,z2,z4,z509,z134]),(0,[z184,z1,z185,z2,z4,z8]),(0,[z1,z2,z4,z5,z8,z1199])],[(0,[z0,z1,z3,z343,z4,z5]),(0,[z0,z1,z2,z4,z106,z5]),(0,[z75,z144,z1,z4,z5,z8])],[(0,[z54,z1,z137,z4,z5,z8]),(0,[z50,z0,z107,z4,z5,z8]),(0,[z24,z0,z2,z4,z5,z348]),(0,[z0,z1,z2,z5,z1200,z8]),(0,[z0,z2,z4,z1201,z5,z8]),(0,[z0,z1,z2,z255,z265,z8])],[(0,[z75,z1,z2,z4,z5,z562]),(0,[z0,z122,z118,z4,z5,z8]),(0,[z112,z0,z1,z2,z5,z8]),(0,[z64,z0,z2,z4,z743,z8]),(0,[z9,z0,z1,z2,z116,z8])],[(0,[z0,z1202,z2,z4,z5,z8]),(0,[z259,z0,z2,z4,z5,z348]),(0,[z1203,z1,z2,z4,z5,z8]),(0,[z1204,z1,z2,z4,z5,z8]),(0,[z0,z2,z4,z5,z1205,z8])],[(0,[z0,z1,z2,z1206,z5,z8]),(0,[z0,z1,z1207,z4,z5,z8]),(0,[z0,z1,z4,z5,z776,z8])],[(0,[z0,z1,z1208,z4,z5,z8]),(1,[z61,z81,z1,z4,z5]),(0,[z0,z2,z4,z5,z8,z1209]),(0,[z0,z2,z149,z5,z8,z158])]]]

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
theorem pb1 : chunkB SB 1 ((bkA.flatten.flatten.drop 531).take 529) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb2 : chunkB SB 1 ((bkA.flatten.flatten.drop 1060).take 102) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pbend : ((bkA.flatten.flatten.drop 1162)).isEmpty = true := by
  decide +kernel

theorem windowsB : windowsG (chunkB SB 1) bkA.flatten.flatten 0 [531, 529, 102] = true :=
  windowsG_cons pb0 (windowsG_cons pb1 (windowsG_cons pb2 (windowsG_nil pbend)))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc0 : chunkOK 5 ((bkB.flatten.drop 0).take 95).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc1 : chunkOK 5 ((bkB.flatten.drop 95).take 104).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc2 : chunkOK 5 ((bkB.flatten.drop 199).take 57).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pcend : ((bkB.flatten.drop 256)).isEmpty = true := by
  decide +kernel

theorem windowsC : windowsF 5 bkB.flatten 0 [95, 104, 57] = true :=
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

end PEqualNP.Outside.L_meta_83571

theorem PEqualNP.Outside.L_meta_83571 :
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3939033280 * 2 ^ 32 + 3925901312) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3939033280 * 2 ^ 32 + 3925901312) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_83571.solve