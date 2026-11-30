import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_85859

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
  Nat.testBit (4008241824 * 2 ^ 32 + 3972063360) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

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
  [(0x061b836b3e310da0#64 ++ 0x100c3706d67c621b#64 ++ 0x8e3f8fff7e311fd5#64 ++ 0xfd1c7f1ffefc623f#64 : BitVec 256),
   (0x30c5b71806d76290#64 ++ 0x08618b6e300daec5#64 ++ 0x71c7f7188fffe3fe#64 ++ 0xfee38fee311fffc7#64 : BitVec 256),
   (0x81685815d02ab708#64 ++ 0x4702d0b02ba0556e#64 ++ 0x81f8781ff03fff9f#64 ++ 0xdf03f0f03fe07fff#64 : BitVec 256),
   (0xda006da0eb41d804#64 ++ 0x27b400db41d683b0#64 ++ 0xfe007fe0ffc1fc67#64 ++ 0x6ffc00ffc1ff83f8#64 : BitVec 256),
   (0xefbe8000fdbc0002#64 ++ 0x93df7d0001fb7800#64 ++ 0xffff8000fffe0078#64 ++ 0x77ffff0001fffc00#64 : BitVec 256),
   (0xfdf77ede00000001#64 ++ 0xebfbeefdbc000000#64 ++ 0xffffffff00000000#64 ++ 0x7bfffffffe000000#64 : BitVec 256)]

def witness : Circuit :=
  ⟨[⟨.and, [0, 2]⟩, ⟨.and, [0, 5]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [6, 10]⟩, ⟨.and, [9, 11]⟩, ⟨.or, [12, 3]⟩, ⟨.or, [9, 11]⟩, ⟨.and, [14, 13]⟩], 15⟩

def mkw (a b c d : BitVec 64) : W := a ++ b ++ c ++ d

def z0 : W := mkw 0x061a006338200d20 0x100c3400c670401a 0x8e3808e770001c01 0x011c7011cee00038

def z1 : W := mkw 0x061b836b3e310da0 0x100c3706d67c621b 0x8e3f8fff7e311fd5 0xfd1c7f1ffefc623f

def z2 : W := mkw 0x30c4341000c66210 0x0861886820018cc4 0x71c0700081cee02a 0x02e380e001039dc0

def z3 : W := mkw 0x81685815d02ab708 0x4702d0b02ba0556e 0x81f8781ff03fff9f 0xdf03f0f03fe07fff

def z4 : W := mkw 0xda006da0eb41d804 0x27b400db41d683b0 0xfe007fe0ffc1fc67 0x6ffc00ffc1ff83f8

def z5 : W := mkw 0xefbe8000fdbc0002 0x93df7d0001fb7800 0xffff8000fffe0078 0x77ffff0001fffc00

def z6 : W := mkw 0xfdf77ede00000001 0xebfbeefdbc000000 0xffffffff00000000 0x7bfffffffe000000

def z7 : W := mkw 0x020881213e310da0 0x10041102427c621b 0x000000007e311fd5 0x8400000000fc623f

def z8 : W := mkw 0x061a80003c300000 0x100c350000786000 0x8e3f80007e300050 0x751c7f0000fc6000

def z9 : W := mkw 0x30c5b71806d76290 0x08618b6e300daec5 0x71c7f7188fffe3fe 0xfee38fee311fffc7

def z10 : W := mkw 0xd8006c8000000000 0x23b000d900000000 0xfe007fe000000000 0x6bfc00ffc0000000

def z11 : W := mkw 0x10006da00241d804 0x242000db400483b0 0x00007fe00001fc07 0x080000ffc00003f8

def z12 : W := mkw 0x25be800014bc0002 0x904b7d0000297800 0x01ff8000003e0018 0x1003ff0000007c00

def z13 : W := mkw 0x816058150002b708 0x4702c0b02a00056e 0x81f8781f0001ff87 0xdb03f0f03e0003ff

def z14 : W := mkw 0x0001036b02010da0 0x00000206d604021b 0x00000fff00011f85 0x8800001ffe00023f

def z15 : W := mkw 0x2084800004940000 0x0041090000092800 0x71c780008ffe0078 0x76e38f00011ffc00

def z16 : W := mkw 0x80004800c0009000 0x0700009001800120 0x8000080070001c01 0x0100001000e00038

def z17 : W := mkw 0x1000250002414000 0x0020004a00048280 0x000077000001e006 0x080000ee000003c0

def z18 : W := mkw 0x1041371802436290 0x0820826e300486c5 0x000077180001e386 0x880000ee300003c7

def z19 : W := mkw 0x5a0025a02b414804 0x20b4004b40568290 0x7e0007e00fc00060 0x20fc000fc01f8000

def z20 : W := mkw 0xcb6858b5f92abf0c 0x6796d0b16bf2557e 0x8ff878fff03fff9f 0xdf1ff0f1ffe07fff

def z21 : W := mkw 0x0000800004940000 0x0000010000092800 0x000000008ffe0078 0x04000000011ffc00

def z22 : W := mkw 0x0413824a041000a0 0x1008270494082001 0x0007800000000000 0x00000f0000000000

def z23 : W := mkw 0xde1befebff71dda4 0x37bc37dfd7fee3bb 0xfe3ffffffff1fff7 0xfffc7fffffffe3ff

def z24 : W := mkw 0x01681015102a2708 0x4002d0202a20544e 0x81f8081f703f1f9d 0xdd03f0103ee07e3f

def z25 : W := mkw 0xfdffffdfd6fff799 0xeffbffffbfadffef 0xffffffffffffffff 0xffffffffffffffff

def z26 : W := mkw 0x020081202e1108a0 0x10040102405c2211 0x000000000e000040 0x00000000001c0000

def z27 : W := mkw 0x83685935fa2bbf08 0x4706d0b26bf4577e 0x8ff87ffffe3fffdf 0xff1ff0fffffc7fff

def z28 : W := mkw 0x0413024a00000000 0x0008260494000000 0x8e3f8fff00000000 0x791c7f1ffe000000

def z29 : W := mkw 0xffffffff3e310da1 0xfbfffffffe7c621b 0xffffffff7e311fd5 0xfffffffffefc623f

def z30 : W := mkw 0x8368d935fe3bbfa8 0x5706d1b26bfc777f 0x81f8781ffe3fffdf 0xdf03f0f03ffc7fff

def z31 : W := mkw 0xfdf77ede00022201 0xebfbeefdbc000444 0xffffffff803fe39e 0xffffffffff007fc7

def z32 : W := mkw 0x061a006338200d20 0x100c3400c670401a 0x8e3808ff70311f95 0xdd1c7011fee0623f

def z33 : W := mkw 0x81284805d0289508 0x470250900ba0512a 0x81f80807f03e1c19 0x5703f0100fe07c38

def z34 : W := mkw 0x02080121fb6bff0c 0x0404100243f6d7fe 0x00000000ffffffff 0x8400000001ffffff

def z35 : W := mkw 0x0613836a2e1108a0 0x100c2706d45c2211 0x0e0787e00e000040 0x201c0f0fc01c0000

def z36 : W := mkw 0xf9e47c9400000001 0xebf3c8f928000000 0xffc07fe000000000 0x6bff80ffc0000000

def z37 : W := mkw 0xa1ac8000d4bc0000 0x0343590001a97800 0xf1ff8000fffe0078 0x77e3ff0001fffc00

def z38 : W := mkw 0xe9e45814c18eb20a 0xc7d3c8b029831d64 0x71c0700081cee02a 0x02e380e001039dc0

def z39 : W := mkw 0x1000a50006d76290 0x0020014a000daec5 0x700077008fffe3fe 0xeee000ee011fffc7

def z40 : W := mkw 0xe9a40000c18c0002 0x83d3480001831800 0x71c0000081ce0028 0x02e3800001039c00

def z41 : W := mkw 0x0000000000000000 0x0000000000000000 0x0000000000000000 0x0000000000000000

def z42 : W := mkw 0x2084800004940000 0x0041090000092800 0x01c78000003e0018 0x10038f0000007c00

def z43 : W := mkw 0x000000010002b708 0x040000000200056e 0x000000000001ff87 0x80000000000003ff

def z44 : W := mkw 0x30c4341000000000 0x0861886820000000 0x71c0700000000000 0x02e380e000000000

def z45 : W := mkw 0xefbf836bffbd0da2 0x93df7f06d7ff7a1b 0xffff8fffffff1ffd 0xffffff1ffffffe3f

def z46 : W := mkw 0xefbe80003c300000 0x93df7d0000786000 0xffff80007e300050 0x77ffff0000fc6000

def z47 : W := mkw 0xca0048a0e9009804 0x2794009141d20130 0xfe0008e0ffc01c61 0x67fc0011c1ff8038

def z48 : W := mkw 0x8120000000000000 0x0302400000000000 0x81f8000000000000 0x5303f00000000000

def z49 : W := mkw 0x0413024a00000000 0x0008260494000000 0x003f801f00000000 0x10007f003e000000

def z50 : W := mkw 0x10417edf0002b709 0x6c2082fdbe00056e 0x00007fff0001ff87 0x880000fffe0003ff

def z51 : W := mkw 0x30c5b61804d66290 0x08618b6c3009acc5 0x71c7f01881fee3ba 0x92e38fe03103fdc7

def z52 : W := mkw 0xedb6000000000000 0x83db6c0000000000 0xffff800000000000 0x73ffff0000000000

def z53 : W := mkw 0x004058150002b708 0x440080b02a00056e 0x0000781f0001ff87 0x880000f03e0003ff

def z54 : W := mkw 0xfdf77edec140d005 0xeffbeefdbd8281a0 0xffffffff81c0e022 0x7bffffffff0381c0

def z55 : W := mkw 0x4a0000a029000804 0x2094000140520010 0x0e0000e000000000 0x001c0001c0000000

def z56 : W := mkw 0x14537ede00000001 0x6828a6fdbc000000 0x8e3fffff00000000 0x791c7ffffe000000

def z57 : W := mkw 0xf9e47c9400000001 0xebf3c8f928000000 0x71c0700000000000 0x02e380e000000000

def z58 : W := mkw 0x061b826b3c300da0 0x100c3704d678601b 0x8e3f88ff70301f91 0x911c7f11fee0603f

def z59 : W := mkw 0x20c5921804962290 0x08418b2430092c45 0x01c78018003e0398 0x90038f0030007c07

def z60 : W := mkw 0xfac5ffb8efd7fa94 0x2ff58bff71dfaff5 0xffc7fff8ffffffff 0xffff8ffff1ffffff

def z61 : W := mkw 0x30c5ffb806d7fa94 0x2c618bff700daff5 0x71c7fff88fffffff 0xfee38ffff11fffff

def z62 : W := mkw 0xfdf77ffe0241d805 0xeffbeefffc0483b0 0xffffffff0001fc07 0x7bfffffffe0003f8

def z63 : W := mkw 0xfdfffede14bc0003 0xfbfbfffdbc297800 0xffffffff003e0018 0x7bfffffffe007c00

def z64 : W := mkw 0xefbf8308ffbd0082 0x93df7f0611ff7a01 0xffff8718ffff03fc 0xffffff0e31fffe07

def z65 : W := mkw 0x0001830806110080 0x00000306100c2201 0x000787180e3103d4 0xfc000f0e301c6207

def z66 : W := mkw 0xffffb77bffff6fb2 0x9bffff6ef7fffedf 0xffffffffffffffff 0xffffffffffffffff

def z67 : W := mkw 0x2085830806950080 0x00410b06100d2a01 0x71c787188fff03fc 0xfee38f0e311ffe07

def z68 : W := mkw 0x8160581400000000 0x4302c0b028000000 0x81f8781f00000000 0x5b03f0f03e000000

def z69 : W := mkw 0xfdff7edfd02ab709 0xeffbfefdbfa0556e 0xfffffffff03fff9f 0xffffffffffe07fff

def z70 : W := mkw 0xde1aeda0ff71d804 0x37bc35db41fee3b0 0xfe3fffe0fff1fc77 0x7ffc7fffc1ffe3f8

def z71 : W := mkw 0x6fbe80003dbc0002 0x90df7d00007b7800 0x7fff80000ffe0078 0x30ffff00001ffc00

def z72 : W := mkw 0x80004800c0009000 0x0700009001800120 0x80007800f001fc07 0x4f0000f001e003f8

def z73 : W := mkw 0xf9e47c94c00ab209 0xeff3c8f929801564 0x71c07000800ee00a 0x02e380e001001dc0

def z74 : W := mkw 0x10006c8000000000 0x202000d900000000 0x00007fe000000000 0x080000ffc0000000

def z75 : W := mkw 0x81605814c0009000 0x4702c0b029800120 0x81f8781ff001fc07 0x5f03f0f03fe003f8

def z76 : W := mkw 0xefbe8063fdbc0d22 0x93df7d00c7fb781a 0xffff88e7fffe1c79 0x77ffff11cffffc38

def z77 : W := mkw 0x0008000110200500 0x000010000220400a 0x8038081f70311f95 0xdd0070103ee0623f

def z78 : W := mkw 0xefb68000ed9c0002 0x93df6d0001db3800 0x7fc780008fce0068 0x22ff8f00011f9c00

def z79 : W := mkw 0x81605814c00ab208 0x4702c0b029801564 0x01c07000800ee00a 0x020380e001001dc0

def z80 : W := mkw 0x81685814d0280000 0x4302d0b029a05000 0x81f8781ff03e0018 0x5f03f0f03fe07c00

def z81 : W := mkw 0xcf3a0000f9280002 0x939e740001f25000 0x8e38000070000000 0x011c700000e00000

def z82 : W := mkw 0x0000810006d76290 0x00000102000daec5 0x000000008fffe3fe 0x84000000011fffc7

def z83 : W := mkw 0xfdf7ffde06d76291 0xebfbefffbc0daec5 0xffffffff8fffe3fe 0xffffffffff1fffc7

def z84 : W := mkw 0x00080000d0280000 0x0000100001a05000 0x00000000f03e0018 0x0400000001e07c00

def z85 : W := mkw 0x3085a70806d54090 0x08610b4e100daa81 0x700787000fc00060 0x20e00f0e001f8000

def z86 : W := mkw 0x81284805d0289508 0x470250900ba0512a 0x8038080770001c01 0x010070100ee00038

def z87 : W := mkw 0x6e9680002d940002 0x90dd2d00005b2800 0x7fc780008ffe0078 0x76ff8f00011ffc00

def z88 : W := mkw 0x30c5361800000000 0x08618a6c30000000 0x71c7f71800000000 0x7ae38fee30000000

def z89 : W := mkw 0xfdf77ede00000001 0xebfbeefdbc000000 0x71fff01f00000000 0x12e3ffe03e000000

def z90 : W := mkw 0xd8006c80c140d004 0x27b000d9018281a0 0x7000700081c0e022 0x02e000e0010381c0

def z91 : W := mkw 0xca000000e9000000 0x0394000001d20000 0xfe000000ffc00060 0x67fc000001ff8000

def z92 : W := mkw 0xfdf77fde02436291 0xebfbeeffbc0486c5 0xffffffff0001e386 0xfbfffffffe0003c7

def z93 : W := mkw 0x81685814d02ab208 0x4702d0b029a05564 0x81f87000f03ee01a 0x5703f0e001e07dc0

def z94 : W := mkw 0x02000120eb41d804 0x0404000241d683b0 0x8e000fe0ffc1fc67 0x6d1c001fc1ff83f8

def z95 : W := mkw 0x21ed921d14be2798 0x4843db243a297c4f 0x01ff801f003e0398 0x9003ff003e007c07

def z96 : W := mkw 0xa5fed815d4beb70a 0xd74bfdb02ba97d6e 0x81fff81ff03fff9f 0xdf03fff03fe07fff

def z97 : W := mkw 0xefff925efdbc0003 0xdbdfff24bdfb7800 0xffff801ffffe0078 0x77ffff003ffffc00

def z98 : W := mkw 0x061b036b3a210da0 0x100c3606d674421b 0x8e380fff70011f85 0x891c701ffee0023f

def z99 : W := mkw 0x0040911006d76290 0x00008122200daec5 0x01c070188fffe3fe 0xde0380e0311fffc7

def z100 : W := mkw 0x6e9680002d940002 0x90dd2d00005b2800 0x7e0780000fc00060 0x20fc0f00001f8000

def z101 : W := mkw 0x02000000e9000000 0x0004000001d20000 0x00000000ffc00060 0x0400000001ff8000

def z102 : W := mkw 0xfffffedefdbc0003 0xfbfffffdbdfb7800 0xfffffffffffe0078 0x7ffffffffffffc00

def z103 : W := mkw 0x0001030802010080 0x0000020610040201 0x0000071800010384 0x8800000e30000207

def z104 : W := mkw 0x36dfb77b3ef76fb0 0x186dbf6ef67deedf 0xffffffffffffffff 0xffffffffffffffff

def z105 : W := mkw 0xca0048a0e9009804 0x2794009141d20130 0x8e0078e0f001fc07 0x4f1c00f1c1e003f8

def z106 : W := mkw 0x1041b71806d76290 0x0820836e300daec5 0x000077188fffe3fe 0x8c0000ee311fffc7

def z107 : W := mkw 0x24df925b14b627b0 0x1849bf24b6296c4f 0x01ff801f003e0398 0x9003ff003e007c07

def z108 : W := mkw 0x020983293e310da0 0x10041306527c621b 0x000787187e311fd5 0xfc000f0e30fc623f

def z109 : W := mkw 0x82004920ea019800 0x0704009241d40330 0x8e007fe0fe01fc47 0x6f1c00ffc1fc03f8

def z110 : W := mkw 0xe9ac0000d1ac0002 0x83d3580001a35800 0xf1f80000f1fe0038 0x57e3f00001e3fc00

def z111 : W := mkw 0x32cdb7393ef76fb0 0x18659b6e727deedf 0x71c7f718ffffffff 0xfee38fee31ffffff

def z112 : W := mkw 0xffbeeda0fffdd806 0xb7ff7ddb41fffbb0 0xffffffe0fffffc7f 0x7fffffffc1fffff8

def z113 : W := mkw 0xf8c57e9800000000 0x2bf18afd30000000 0xffc7fff800000000 0x7bff8ffff0000000

def z114 : W := mkw 0xffffb718ffff6292 0x9bffff6e31fffec5 0xfffff718ffffe3fe 0xffffffee31ffffc7

def z115 : W := mkw 0x36dfb77b3e310da0 0x186dbf6ef67c621b 0xffffffff7e311fd5 0xfffffffffefc623f

def z116 : W := mkw 0xe9a48000c59c0002 0x83d34900018b3800 0x71c780008ffe0078 0x76e38f00011ffc00

def z117 : W := mkw 0xce1a8000fd300000 0x139c350001fa6000 0xfe3f8000fff00070 0x77fc7f0001ffe000

def z118 : W := mkw 0x35ffb71816ff6292 0x986bff6e302dfec5 0x71fff7188fffe3fe 0xfee3ffee311fffc7

def z119 : W := mkw 0xfedffffbfff7ffb4 0x3ffdbffff7ffefff 0xffffffffffffffff 0xffffffffffffffff

def z120 : W := mkw 0x2084000000840000 0x0041080000010800 0x71c0000081ce0028 0x02e3800001039c00

def z121 : W := mkw 0xffffffffff71dda5 0xfffffffffffee3bb 0xfffffffffff1fff7 0xffffffffffffe3ff

def z122 : W := mkw 0xcd3248c600000001 0xe39a64918c000000 0x8e3808e700000000 0x011c7011ce000000

def z123 : W := mkw 0xfdff7edf10200501 0xebfbfefdbe20400a 0xffffffff70311f95 0xfffffffffee0623f

def z124 : W := mkw 0x877bdb7ffe3bbfa8 0x570ef7b6fffc777f 0x8ffffffffe3fffdf 0xff1ffffffffc7fff

def z125 : W := mkw 0x02088121fe3bbfa8 0x1404110243fc777f 0x00000000fe3fffdf 0x8400000001fc7fff

def z126 : W := mkw 0x5a0025a02b414804 0x20b4004b40568290 0xfe000fe07fc11c65 0x6dfc001fc0ff8238

def z127 : W := mkw 0xda016febeb41dda4 0x27b402dfd7d683bb 0xfe007fffffc1ffe7 0xeffc00ffffff83ff

def z128 : W := mkw 0x0413834a06110080 0x00082706940c2201 0x8e3f8fff0e3103d4 0xfd1c7f1ffe1c6207

def z129 : W := mkw 0x02000120eb41d804 0x0404000241d683b0 0x00000000ffc1fc67 0x0400000001ff83f8

def z130 : W := mkw 0xedf6581400000000 0xc3dbecb028000000 0xfffff81f00000000 0x7bfffff03e000000

def z131 : W := mkw 0xfff77ffeeb41d805 0xefffeefffdd683b0 0xffffffffffc1fc67 0x7fffffffffff83f8

def z132 : W := mkw 0x120025202a414800 0x0024004a40548290 0xfe007fe0ffc1fc67 0x6ffc00ffc1ff83f8

def z133 : W := mkw 0x00080001d02ab708 0x0400100003a0556e 0x00000000f03fff9f 0x8400000001e07fff

def z134 : W := mkw 0x0040101000022200 0x0000802020000444 0x01c07018803fe39e 0xde0380e031007fc7

def z135 : W := mkw 0x91617ede00000001 0x6b22c2fdbc000000 0x81f87fff00000000 0x5b03f0fffe000000

def z136 : W := mkw 0x020001202a010800 0x0004000240540210 0x8e000fe07e011c45 0x6d1c001fc0fc0238

def z137 : W := mkw 0xedb60000c18c0002 0x83db6c0001831800 0xffff800081ce0028 0x73ffff0001039c00

def z138 : W := mkw 0x35f7365e00000001 0xc86bee6cbc000000 0x71fff71f00000000 0x7ae3ffee3e000000

def z139 : W := mkw 0xeffe9015fdbe270a 0xd3dffd202bfb7c4e 0xffff801ffffe03f8 0xf7ffff003ffffc07

def z140 : W := mkw 0x30c5361800c66210 0x08618a6c30018cc4 0x71c7f71881cee02a 0x7ae38fee31039dc0

def z141 : W := mkw 0x0040101000022200 0x0000802020000444 0x01c00018003e0398 0x9003800030007c07

def z142 : W := mkw 0x0040101000000000 0x0000802020000000 0x01c0701800000000 0x5a0380e030000000

def z143 : W := mkw 0xefbe8000fdbc0002 0x93df7d0001fb7800 0x8fff8000703e0018 0x111fff0000e07c00

def z144 : W := mkw 0xffffffb8fffffa96 0xbfffffff71fffff5 0xfffffff8ffffffff 0xfffffffff1ffffff

def z145 : W := mkw 0x10417ede00000001 0x682082fdbc000000 0x00007fff00000000 0x080000fffe000000

def z146 : W := mkw 0xca0048a0e9009804 0x2794009141d20130 0x8e0008e070001c01 0x011c0011c0e00038

def z147 : W := mkw 0x7c9726ca00000001 0xa8f92e4d94000000 0x7e0787e000000000 0x20fc0f0fc0000000

def z148 : W := mkw 0x0000010002010000 0x0000000200040200 0x000007000e010044 0x6c00000e001c0200

def z149 : W := mkw 0xd8006d80c341d004 0x27b000db018683a0 0x700077008fc1e066 0x6ee000ee011f83c0

def z150 : W := mkw 0xdc136eca00000000 0x23b826dd94000000 0xfe3fffff00000000 0x7bfc7ffffe000000

def z151 : W := mkw 0x3697a76a2ed548b0 0x186d2f4ed45daa91 0x7e0787e00fc00060 0x20fc0f0fc01f8000

def z152 : W := mkw 0xfdf77edec18c0003 0xebfbeefdbd831800 0xffffffff81ce0028 0x7bffffffff039c00

def z153 : W := mkw 0x0040101000022200 0x0000802020000444 0x000070180001e386 0x880000e0300003c7

def z154 : W := mkw 0x5a0025a02b414804 0x20b4004b40568290 0x7e0077e08fc1e066 0x6efc00efc11f83c0

def z155 : W := mkw 0xfac47db0ebc7fa14 0x2ff588fb61d78ff4 0xffc07fe0ffcffc6f 0x6fff80ffc1ff9ff8

def z156 : W := mkw 0xedf75ade00000001 0xebdbeeb5bc000000 0x8fff88ff00000000 0x111fff11fe000000

def z157 : W := mkw 0x10417fb80243fa94 0x2c2082ff700487f5 0x00007ff80001ff87 0x880000fff00003ff

def z158 : W := mkw 0x02088000fdbc0002 0x1004110001fb7800 0x00000000fffe0078 0x0400000001fffc00

def z159 : W := mkw 0xedb7024a00000000 0x83db6e0494000000 0xffff8fff00000000 0x7bffff1ffe000000

def z160 : W := mkw 0x10006da00241d804 0x242000db400483b0 0x70007fe08fc1fc67 0x6ee000ffc11f83f8

def z161 : W := mkw 0x3085a70806d54090 0x08610b4e100daa81 0x7007f7008fc1e066 0x6ee00fee011f83c0

def z162 : W := mkw 0xefbe8001fdbeb70a 0x97df7d0003fb7d6e 0xffff8000ffffffff 0xf7ffff0001ffffff

def z163 : W := mkw 0x020881213e310da0 0x10041102427c621b 0x8e000fe07e311fd5 0xed1c001fc0fc623f

def z164 : W := mkw 0xca088000fdbc0002 0x1394110001fb7800 0xfe000000fffe0078 0x67fc000001fffc00

def z165 : W := mkw 0xefbec800fdbc9002 0x97df7d9001fb7920 0xfffff800fffffc7f 0x7ffffff001fffff8

def z166 : W := mkw 0x6e9f836b3fb50da2 0x90dd3f06d67f6a1b 0xfe3f8fff7ff11ff5 0xfdfc7f1ffeffe23f

def z167 : W := mkw 0x25f7125e00000001 0xc84bee24bc000000 0x01ff801f00000000 0x1003ff003e000000

def z168 : W := mkw 0x0001820804100080 0x0000030410082001 0x0007801800300390 0x90000f0030006007

def z169 : W := mkw 0x80405815c002b708 0x470080b02b80056e 0x8000781ff001ff87 0xcf0000f03fe003ff

def z170 : W := mkw 0x0001024a00000000 0x0000020494000000 0x00000fff00000000 0x0800001ffe000000

def z171 : W := mkw 0x7ac5b7b82fd76a94 0x28f58b6f705faed5 0x7fc7f7f88fffe3fe 0xfeff8feff11fffc7

def z172 : W := mkw 0xfdff7eded0280001 0xebfbfefdbda05000 0xfffffffff03e0018 0x7fffffffffe07c00

def z173 : W := mkw 0xffbeec80fdbc0002 0xb3ff7dd901fb7800 0xffffffe0fffe0078 0x7fffffffc1fffc00

def z174 : W := mkw 0xffb66da0eb41d804 0xa7ff6cdb41d683b0 0xffffffe0ffc1fc67 0x7fffffffc1ff83f8

def z175 : W := mkw 0x041a004310200520 0x100834008620400a 0x0038000700000000 0x000070000e000000

def z176 : W := mkw 0xeffed815fdbeb70a 0xd7dffdb02bfb7d6e 0xfffff81fffffffff 0xfffffff03fffffff

def z177 : W := mkw 0x041b024b10200500 0x000836049620400a 0x8e3f8fff70311f95 0xfd1c7f1ffee0623f

def z178 : W := mkw 0x0000810006110080 0x00000102000c2201 0x000000000e3103d4 0x84000000001c6207

def z179 : W := mkw 0x0000000000000000 0x0000000000000000 0x700000008fc00060 0x66e00000011f8000

def z180 : W := mkw 0xfdf77ede00c66211 0xebfbeefdbc018cc4 0xffffffff81cee02a 0x7bffffffff039dc0

def z181 : W := mkw 0xedbe8000d5bc0002 0x93db7d0001ab7800 0x71ff800081fe0038 0x12e3ff000103fc00

def z182 : W := mkw 0xda006da0eb41d804 0x27b400db41d683b0 0xfe000fe07fc01c61 0x21fc001fc0ff8038

def z183 : W := mkw 0xfac57fb8eb41d804 0x2ff58aff71d683b0 0xffc7fff8ffc1fc67 0x7fff8ffff1ff83f8

def z184 : W := mkw 0x20c4901004962200 0x0041892020092c44 0x71c7f0188fffe3fe 0xfee38fe0311fffc7

def z185 : W := mkw 0x1000250002414000 0x0020004a00048280 0x700077008fc1e066 0x6ee000ee011f83c0

def z186 : W := mkw 0x165bb77b3e736fb0 0x182cb76ef67ce6df 0x8e3fffff7e31ffd7 0xfd1c7ffffefc63ff

def z187 : W := mkw 0x01681015d02ab708 0x4402d0202ba0556e 0x01f8001ff03fff9f 0x9403f0003fe07fff

def z188 : W := mkw 0x80405810c002b200 0x070080b021800564 0x81c07818f03fff9f 0xdf0380f031e07fff

def z189 : W := mkw 0x80000000c0000000 0x0300000001800000 0x80000000f0000000 0x4700000001e00000

def z190 : W := mkw 0xa5be8000d4bc0002 0x934b7d0001a97800 0x81ff8000f03e0018 0x5703ff0001e07c00

def z191 : W := mkw 0x3085260800000000 0x08610a4c10000000 0x7007870000000000 0x20e00f0e00000000

def z192 : W := mkw 0xf9e57e9c00000001 0xebf3cafd38000000 0x71c7f71800000000 0x7ae38fee30000000

def z193 : W := mkw 0xee968000ed940002 0x93dd2d0001db2800 0xfe078000ffc00060 0x67fc0f0001ff8000

def z194 : W := mkw 0x81280000d0280000 0x0302500001a05000 0x81f80000f03e0018 0x5703f00001e07c00

def z195 : W := mkw 0xedbe0000d0280000 0x83db7c0001a05000 0xffff8000f03e0018 0x77ffff0001e07c00

def z196 : W := mkw 0x061b836b3e310da0 0x100c3706d67c621b 0x003f801f7e311fd5 0x94007f003efc623f

def z197 : W := mkw 0x0000000000000000 0x0000000000000000 0x8038081f00000000 0x590070103e000000

def z198 : W := mkw 0xb1edff1dd6fff798 0x4f63dbfe3badffef 0xf1ffff1fffffffff 0xffe3fffe3fffffff

def z199 : W := mkw 0xffbea500fffd4002 0x93ff7d4a01fffa80 0xfffff700ffffe07e 0x7fffffee01ffffc0

def z200 : W := mkw 0x0040581400000000 0x400080b028000000 0x0000781f00000000 0x080000f03e000000

def z201 : W := mkw 0x0000800004100000 0x0000010000082000 0x000780000e300050 0x74000f00001c6000

def z202 : W := mkw 0xfdf7ffde06110081 0xebfbefffbc0c2201 0xffffffff0e3103d4 0xfffffffffe1c6207

def z203 : W := mkw 0x25bf824b14bc05a2 0x904b7f049629780b 0x01ff801f003e0398 0x9003ff003e007c07

def z204 : W := mkw 0xcf3b836bff390da2 0x939e7706d7fe721b 0x8e3f8fff7e311fd5 0xfd1c7f1ffefc623f

def z205 : W := mkw 0x30c5b71806d54090 0x08618b6e300daa81 0x71c7f7180fc00060 0x7ae38fee301f8000

def z206 : W := mkw 0x269e80003cb40000 0x104d3d0000796800 0xffff8000fffe0078 0x77ffff0001fffc00

def z207 : W := mkw 0x041b824b143005a0 0x100837049628600b 0x003f801f00300390 0x90007f003e006007

def z208 : W := mkw 0x10006c800040d004 0x242000d9000081a0 0x000070000000e002 0x000000e0000001c0

def z209 : W := mkw 0x0040101000022200 0x0000802020000444 0x01c07000800ee00a 0x020380e001001dc0

def z210 : W := mkw 0xde13efeaef51d8a4 0x37bc27dfd5dea3b1 0xfe07ffe0ffc1fc67 0x6ffc0fffc1ff83f8

def z211 : W := mkw 0x0008000110200500 0x000010000220400a 0x0000000070311f95 0x8400000000e0623f

def z212 : W := mkw 0xdd737ede00000001 0xebbae6fdbc000000 0x8e387fff00000000 0x091c70fffe000000

def z213 : W := mkw 0x0000480000009000 0x0400009000000120 0x000078000001fc07 0x080000f0000003f8

def z214 : W := mkw 0x21e4101400000001 0xc843c82028000000 0x01c0000000000000 0x0003800000000000

def z215 : W := mkw 0x30c4351002c76210 0x0861886a20058ec4 0x71c077008fcfe06e 0x6ee380ee011f9fc0

def z216 : W := mkw 0x2084000000000000 0x0041080000000000 0x71c7800000000000 0x72e38f0000000000

def z217 : W := mkw 0xcf3a0063f9280d22 0x939e7400c7f2501a 0x8e3808e770001c01 0x011c7011cee00038

def z218 : W := mkw 0xf9e5b718c7df6292 0x8bf3cb6e318fbec5 0x71c7f7188fffe3fe 0xfee38fee311fffc7

def z219 : W := mkw 0xfffeb410fdfe6212 0x9bfffd6821fbfcc4 0xfffff000fffee07a 0x77ffffe001fffdc0

def z220 : W := mkw 0x01681015102a2708 0x4002d0202a20544e 0x01f8701f803fe39e 0xde03f0e03f007fc7

def z221 : W := mkw 0xedb648c600000001 0xe3db6c918c000000 0xffff88e700000000 0x73ffff11ce000000

def z222 : W := mkw 0x5e13a7ea2f5148a4 0x30bc274fd45ea291 0x7e0787e00fc00060 0x20fc0f0fc01f8000

def z223 : W := mkw 0xdb687db5fb6bff0c 0x67b6d0fb6bf6d7fe 0xfff87fffffffffff 0xfffff0ffffffffff

def z224 : W := mkw 0x6c96000000000000 0x80d92c0000000000 0x7e07800000000000 0x20fc0f0000000000

def z225 : W := mkw 0x061a81633e310da0 0x100c3502c67c621b 0x8e3808e77e311fd5 0x851c7011cefc623f

def z226 : W := mkw 0x2496800004940002 0x90492d0000092800 0x0007800000000000 0x00000f0000000000

def z227 : W := mkw 0xefbec805fdbc950a 0xd7df7d900bfb792a 0xffff8807fffe1c79 0x77ffff100ffffc38

def z228 : W := mkw 0xf8c47c90c1c6f214 0x2ff188f921838de4 0x71c0700081cee02a 0x02e380e001039dc0

def z229 : W := mkw 0xcd32000000000000 0x839a640000000000 0x8e38000000000000 0x011c700000000000

def z230 : W := mkw 0x02088121ff71dda4 0x1404110243fee3bb 0x00000000fff1fff7 0x8400000001ffe3ff

def z231 : W := mkw 0xda006da02a010800 0x23b400db40540210 0xfe007fe07e011c45 0x6ffc00ffc0fc0238

def z232 : W := mkw 0x0041121800022290 0x0800822430000445 0x0000001800000380 0x8000000030000007

def z233 : W := mkw 0xffff7ffffb6bff0d 0xeffffefffff6d7fe 0xffffffffffffffff 0xffffffffffffffff

def z234 : W := mkw 0xca004800e9009000 0x0794009001d20120 0xfe007800ffc1fc67 0x6ffc00f001ff83f8

def z235 : W := mkw 0xda086da1fb6bff0c 0x27b410db43f6d7fe 0xfe007fe0ffffffff 0xeffc00ffc1ffffff

def z236 : W := mkw 0xcd334ace00000001 0xe39a66959c000000 0x8e3f8fff00000000 0x791c7f1ffe000000

def z237 : W := mkw 0x061280002c100000 0x100c250000582000 0x0e0780000e000040 0x201c0f00001c0000

def z238 : W := mkw 0xda006c80e940d004 0x27b400d901d281a0 0xfe007000ffc0e062 0x67fc00e001ff81c0

def z239 : W := mkw 0xcf3a4805f928950a 0xd79e74900bf2512a 0x8e38080770001c01 0x011c70100ee00038

def z240 : W := mkw 0xde1a6de3fb61dd24 0x37bc34dbc7f6c3ba 0xfe387fe7ffc1fc67 0x6ffc70ffcfff83f8

def z241 : W := mkw 0x1040341000426210 0x08208068200084c4 0x000070000000e002 0x000000e0000001c0

def z242 : W := mkw 0x0000000000000000 0x0000000000000000 0x8000080070011c05 0x4d00001000e00238

def z243 : W := mkw 0x81280001d0280500 0x0302500003a0500a 0x81f8081ff03f1f9d 0xdf03f0103fe07e3f

def z244 : W := mkw 0x000001200241d804 0x04000002400483b0 0x000000000001fc07 0x00000000000003f8

def z245 : W := mkw 0x30c4b51006d76290 0x0861896a200daec5 0x71c070008fffe3fe 0x86e380e0011fffc7

def z246 : W := mkw 0xda08eda1ff71dda4 0x37b411db43fee3bb 0xfe007fe0fff1fff7 0xeffc00ffc1ffe3ff

def z247 : W := mkw 0x1001270802414090 0x0820024e10048281 0x0000070000000000 0x0000000e00000000

def z248 : W := mkw 0x30c5b71806d76290 0x08618b6e300daec5 0x7007f7180fc1e3e6 0xa8e00fee301f83c7

def z249 : W := mkw 0xfac5b718efd76290 0x0bf58b6e31dfaec5 0xffc7f718ffffe3fe 0xffff8fee31ffffc7

def z250 : W := mkw 0x25b6000000000000 0x804b6c0000000000 0x01ff800000000000 0x1003ff0000000000

def z251 : W := mkw 0x01681015102a2708 0x4002d0202a20544e 0x01f8001f003e0398 0x9003f0003e007c07

def z252 : W := mkw 0xb7ffff7ffeffffb8 0x5f6ffffefffdffff 0xffffffffffffffff 0xffffffffffffffff

def z253 : W := mkw 0x0200000028000000 0x0004000000500000 0x8e0000007e000040 0x651c000000fc0000

def z254 : W := mkw 0x0008000010200000 0x0000100000204000 0x8038000070300010 0x5500700000e06000

def z255 : W := mkw 0x7c9726ca00000001 0xa8f92e4d94000000 0xfe3f8fff00000000 0x79fc7f1ffe000000

def z256 : W := mkw 0xfff77efee9009805 0xefffeefdfdd20130 0xffffffff70001c01 0x7bfffffffee00038

def z257 : W := mkw 0xfe976feaeb41d805 0xaffd2edfd5d683b0 0xfe07ffe0ffc1fc67 0x6ffc0fffc1ff83f8

def z258 : W := mkw 0x91687db5d26bff0c 0x6722d0fb6ba4d7fe 0x81f87ffff03fff9f 0xdf03f0ffffe07fff

def z259 : W := mkw 0x0000000100000500 0x000000000200000a 0x0000081f00011f85 0x880000103e00023f

def z260 : W := mkw 0xda407db0eb43fa04 0x27b480fb61d687f4 0xffc07ff8ffffffff 0xffff80fff1ffffff

def z261 : W := mkw 0x00485815d02ab708 0x440090b02ba0556e 0x0000781ff03fff9f 0x8c0000f03fe07fff

def z262 : W := mkw 0x81280001d02ab708 0x0702500003a0556e 0x81f80000f03fff9f 0xd703f00001e07fff

def z263 : W := mkw 0x85735a5e00000000 0x430ae6b4bc000000 0x8fffffff00000000 0x7b1ffffffe000000

def z264 : W := mkw 0x3085a70806d54090 0x08610b4e100daa81 0x700787180ff103f4 0xfce00f0e301fe207

def z265 : W := mkw 0x30cdb719d6fff798 0x0c619b6e33adffef 0x71c7f718ffffffff 0xfee38fee31ffffff

def z266 : W := mkw 0x1041371802436290 0x0820826e300486c5 0x700077188fc1e3e6 0xeee000ee311f83c7

def z267 : W := mkw 0xffbfa708fffd4092 0x9bff7f4e11fffa81 0xffff8700fffe0078 0x77ffff0e01fffc00

def z268 : W := mkw 0x20c5121800000000 0x08418a2430000000 0x01c7801800000000 0x10038f0030000000

def z269 : W := mkw 0xc800488000000000 0x2390009100000000 0x8e0008e000000000 0x011c0011c0000000

def z270 : W := mkw 0xfdf7fede04940001 0xebfbeffdbc092800 0xffffffff8ffe0078 0x7fffffffff1ffc00

def z271 : W := mkw 0x0008800014bc0002 0x1000110000297800 0x00000000003e0018 0x0000000000007c00

def z272 : W := mkw 0xfbedffbdffffff9c 0x6ff7dbff7bffffff 0xffffffffffffffff 0xffffffffffffffff

def z273 : W := mkw 0xdb286da5fb69dd0c 0x67b650db4bf6d3ba 0xfe387fe7ffc1fc67 0x6ffc70ffcfff83f8

def z274 : W := mkw 0xedb6800004940000 0x83db6d0000092800 0xffff80008ffe0078 0x77ffff00011ffc00

def z275 : W := mkw 0x0008000110200500 0x000010000220400a 0x0038001f00300390 0x900070003e006007

def z276 : W := mkw 0x80004800c0009000 0x0700009001800120 0x000070008000e002 0x020000e0010001c0

def z277 : W := mkw 0x161ba76b3e714da0 0x102c374ed67ce29b 0xfe3ffffffff1fff7 0xfffc7fffffffe3ff

def z278 : W := mkw 0x81685815d02ab708 0x4702d0b02ba0556e 0x81f8081f703e1f99 0x9103f0103ee07c3f

def z279 : W := mkw 0x000048a000009804 0x2400009140000130 0x000008e000001c01 0x00000011c0000038

def z280 : W := mkw 0xfdf77edec00ab209 0xeffbeefdbd801564 0xffffffff800ee00a 0x7bffffffff001dc0

def z281 : W := mkw 0xd9687c95d02ab708 0x67b2d0f92ba0556e 0xfff87ffff03fff9f 0xfffff0ffffe07fff

def z282 : W := mkw 0x041b824b143005a0 0x100837049628600b 0x8e3f8fff00300390 0xf91c7f1ffe006007

def z283 : W := mkw 0x1041377b02436fb0 0x0820826ef60486df 0x00007fff0001ff87 0x880000fffe0003ff

def z284 : W := mkw 0x36d7b77a2ed76ab0 0x186daf6ef45daed5 0x7fc7f7f88fffe3fe 0xfeff8feff11fffc7

def z285 : W := mkw 0xefff9218fdbe2292 0x9bdfff2431fb7c45 0xffff8018fffe03f8 0xf7ffff0031fffc07

def z286 : W := mkw 0x81685815d02ab708 0x4702d0b02ba0556e 0x8038781f7001ff87 0x890070f03ee003ff

def z287 : W := mkw 0xb1e5ff1c06d76290 0x4b63cbfe380daec5 0xf1ffff1f8fffe3fe 0xffe3fffe3f1fffc7

def z288 : W := mkw 0x857b5a5fd02ab708 0x470af6b4bfa0556e 0x8ffffffff03fff9f 0xff1fffffffe07fff

def z289 : W := mkw 0x0000012102010da0 0x000000024204021b 0x0000000000011f85 0x800000000000023f

def z290 : W := mkw 0x2497024a00000001 0x88492e0494000000 0x0007800000000000 0x00000f0000000000

def z291 : W := mkw 0x0001024b000005a0 0x000002049600000b 0x0000001f00000380 0x800000003e000007

def z292 : W := mkw 0x02088100ffff6292 0x1004110201fffec5 0x00000000ffffe3fe 0x8400000001ffffc7

def z293 : W := mkw 0x30c57ede00000001 0x68618afdbc000000 0x71c7ffff00000000 0x7ae38ffffe000000

def z294 : W := mkw 0xdd326cc600000001 0xe3ba64d98c000000 0xfe387fe700000000 0x6bfc70ffce000000

def z295 : W := mkw 0xa1ecd815d4beb708 0x4743d9b02ba97d6e 0xf1fff81fffffffff 0xffe3fff03fffffff

def z296 : W := mkw 0xa5f75a5e00000001 0xcb4beeb4bc000000 0x81fff81f00000000 0x5b03fff03e000000

def z297 : W := mkw 0xda407db5eb43ff0c 0x67b480fb6bd687fe 0xfe007fffffc1ffe7 0xeffc00ffffff83ff

def z298 : W := mkw 0xda006c80e9000000 0x23b400d901d20000 0xfe007fe0ffc00060 0x6ffc00ffc1ff8000

def z299 : W := mkw 0xde136feaeb41d804 0x27bc26dfd5d683b0 0xfe3fffffffc1fc67 0x7ffc7fffffff83f8

def z300 : W := mkw 0x0000012002010800 0x0000000240040210 0x00000fe000011c05 0x0800001fc0000238

def z301 : W := mkw 0xd8006c80c140d004 0x27b000d9018281a0 0xfe007fe081c0e022 0x6bfc00ffc10381c0

def z302 : W := mkw 0xefb60000e9000000 0x83df6c0001d20000 0xffff8000ffc00060 0x77ffff0001ff8000

def z303 : W := mkw 0x061a000038200000 0x100c340000704000 0x8e38000070000000 0x011c700000e00000

def z304 : W := mkw 0x81280000d0280000 0x0302500001a05000 0x8038000070000000 0x0100700000e00000

def z305 : W := mkw 0x3084240000c44010 0x0861084800018880 0x7000000001c00020 0x00e0000000038000

def z306 : W := mkw 0x0413024a00000000 0x0008260494000000 0x0e0787e000000000 0x201c0f0fc0000000

def z307 : W := mkw 0xfdfffedf143005a1 0xfbfbfffdbe28600b 0xffffffff00300390 0xfbfffffffe006007

def z308 : W := mkw 0xffff7eff38200d21 0xfbfffefdfe70401a 0xffffffff70001c01 0x7bfffffffee00038

def z309 : W := mkw 0x020001202a010800 0x0004000240540210 0x0e0007e00e000040 0x201c000fc01c0000

def z310 : W := mkw 0x7e97a7ea2e1108a1 0xb8fd2f4fd45c2211 0x7e0787e00e000040 0x20fc0f0fc01c0000

def z311 : W := mkw 0xfdf7ffde06d54091 0xebfbefffbc0daa81 0xffffffff0fc00060 0x7bfffffffe1f8000

def z312 : W := mkw 0x0000480500009508 0x440000900a00012a 0x0000080700001c01 0x000000100e000038

def z313 : W := mkw 0x061a80633c300d20 0x100c3500c678601a 0x8e3f88e77e301c51 0x751c7f11cefc6038

def z314 : W := mkw 0x30c4b41004d66210 0x086189682009acc4 0x71c7f0008ffee07a 0x76e38fe0011ffdc0

def z315 : W := mkw 0x873bcb6ffe399da8 0x570e7796dffc733b 0x8e3f8fff7e311fd5 0xfd1c7f1ffefc623f

def z316 : W := mkw 0x3085a70806d54090 0x08610b4e100daa81 0x71c787008ffe0078 0x76e38f0e011ffc00

def z317 : W := mkw 0xfe96eda0efd5d806 0xb7fd2ddb41dfabb0 0xfe07ffe0ffc1fc67 0x6ffc0fffc1ff83f8

def z318 : W := mkw 0x20c5931806972290 0x08418b26300d2e45 0x01c787180e3f03dc 0xfc038f0e301c7e07

def z319 : W := mkw 0xfbe47db4eb41d805 0xeff7c8fb69d683b0 0xffc07fe0ffc1fc67 0x6fff80ffc1ff83f8

def z320 : W := mkw 0x90006da0c241d804 0x272000db418483b0 0x80007fe0f001fc07 0x4f0000ffc1e003f8

def z321 : W := mkw 0x00088001143005a0 0x100011000228600b 0x0000000000300390 0x8000000000006007

def z322 : W := mkw 0x061b83083e310080 0x100c3706107c6201 0x8e3f87187e3103d4 0xfd1c7f0e30fc6207

def z323 : W := mkw 0x6884000001840002 0x80d1080000030800 0x7000000001c00020 0x00e0000000038000

def z324 : W := mkw 0xfffffffffe3bbfa9 0xfffffffffffc777f 0xfffffffffe3fffdf 0xfffffffffffc7fff

def z325 : W := mkw 0x02080000f9280002 0x1004100001f25000 0x0000000070000000 0x0000000000e00000

def z326 : W := mkw 0xca0049a0eb41d804 0x2794009341d683b0 0x8e0008e0ffc1fc67 0x051c0011c1ff83f8

def z327 : W := mkw 0x83288000fdbc0002 0x1306510001fb7800 0x81f80000fffe0078 0x5703f00001fffc00

def z328 : W := mkw 0x0001036a020108a0 0x00000206d4040211 0x000007e000000000 0x0000000fc0000000

def z329 : W := mkw 0x065b937b3e332fa0 0x100cb726f67c665f 0x8ffffffffe3fffdf 0xff1ffffffffc7fff

def z330 : W := mkw 0xf8c5ff9806d76290 0x2bf18bff300daec5 0xffc7fff88fffe3fe 0xffff8ffff11fffc7

def z331 : W := mkw 0xda08eda0fffdd806 0x37b411db41fffbb0 0xfe007fe0fffffc7f 0x6ffc00ffc1fffff8

def z332 : W := mkw 0x369fa76b3ef54db0 0x186d3f4ed67dea9b 0xfe3f8fff7ff11ff5 0xfdfc7f1ffeffe23f

def z333 : W := mkw 0x1041361800000000 0x0820826c30000000 0x0000771800000000 0x080000ee30000000

def z334 : W := mkw 0x10417fde02436291 0x682082ffbc0486c5 0x00007fff0001e386 0x880000fffe0003c7

def z335 : W := mkw 0x873a4867f8289d28 0x570e7490cff0513a 0x8e3808e770001c01 0x011c7011cee00038

def z336 : W := mkw 0x10407c9400000001 0x682080f928000000 0x0000700000000000 0x000000e000000000

def z337 : W := mkw 0x0412000000000000 0x0008240000000000 0x8e3f800000000000 0x711c7f0000000000

def z338 : W := mkw 0x81605814c00ab208 0x4702c0b029801564 0x81f8781f800ee00a 0x5b03f0f03f001dc0

def z339 : W := mkw 0xefbe8120ffbd0802 0x93df7d0241ff7a10 0xffff8fe0ffff1c7d 0x7fffff1fc1fffe38

def z340 : W := mkw 0xd8006c80c0009000 0x27b000d901800120 0xfe007fe0f001fc07 0x6ffc00ffc1e003f8

def z341 : W := mkw 0xfff7fffeefd7fa95 0xefffeffffddfaff5 0xffffffffffffffff 0xffffffffffffffff

def z342 : W := mkw 0xfdb66c8000000000 0xa3fb6cd900000000 0xffffffe000000000 0x7bffffffc0000000

def z343 : W := mkw 0x0000000000000000 0x0000000000000000 0x0000001800310394 0xdc00000030006207

def z344 : W := mkw 0x0000010002414000 0x0000000200048280 0x000000008fc1e066 0x04000000011f83c0

def z345 : W := mkw 0xefbe8120fffdd806 0x97df7d0241fffbb0 0xffff8000fffffc7f 0x77ffff0001fffff8

def z346 : W := mkw 0xb1e57e1c00000000 0x4b63cafc38000000 0xf1ffff1f00000000 0x7be3fffe3e000000

def z347 : W := mkw 0x1000250002414000 0x0020004a00048280 0x700007000fc00060 0x20e0000e001f8000

def z348 : W := mkw 0xda00eda0efd7fa94 0x27b401db41dfaff5 0xfe007fe0ffffffff 0xeffc00ffc1ffffff

def z349 : W := mkw 0x228c8000fdbc0002 0x1045190001fb7800 0x71c78000fffe0078 0x76e38f0001fffc00

def z350 : W := mkw 0x10417ffe0241d805 0x6c2082fffc0483b0 0x00007fff0001fc07 0x080000fffe0003f8

def z351 : W := mkw 0x32c5b7382ed76a90 0x08658b6e705daed5 0xffc7fff8ffffffff 0xffff8ffff1ffffff

def z352 : W := mkw 0xeffe9010fdbe2202 0x93dffd2021fb7c44 0xfffff018ffffe3fe 0xffffffe031ffffc7

def z353 : W := mkw 0xea848000ed940000 0x03d5090001db2800 0xffc78000fffe0078 0x77ff8f0001fffc00

def z354 : W := mkw 0xcf3a0000f9280002 0x939e740001f25000 0xfe380000ffc00060 0x67fc700001ff8000

def z355 : W := mkw 0xcb2848a5f9289d0c 0x679650914bf2513a 0x8e3808e770001c01 0x011c7011cee00038

def z356 : W := mkw 0xce1bcbebff319da4 0x379c3797d7fe633b 0x8e3f8fff7e311fd5 0xfd1c7f1ffefc623f

def z357 : W := mkw 0x83685935fb6bff0c 0x4706d0b26bf6d7fe 0x81f8781fffffffff 0xdf03f0f03fffffff

def z358 : W := mkw 0x20c4101000862210 0x0841882020010c44 0x01c00000000e0008 0x0003800000001c00

def z359 : W := mkw 0x8168581510200500 0x4302d0b02a20400a 0x81f8781f70311f95 0xdf03f0f03ee0623f

def z360 : W := mkw 0xefbe8121ffbd0da2 0x93df7d0243ff7a1b 0xffff8000ffff1ffd 0xf7ffff0001fffe3f

def z361 : W := mkw 0xb0c5ff18c6d7f290 0x0f618bfe318dafe5 0xf1c7ff18ffffffff 0xffe38ffe31ffffff

def z362 : W := mkw 0xfba46da0ebcdd806 0xa7f748db41d79bb0 0xffc07fe0ffcffc6f 0x6fff80ffc1ff9ff8

def z363 : W := mkw 0x12002520eb41d804 0x0424004a41d683b0 0x70007700ffc1fc67 0x6ee000ee01ff83f8

def z364 : W := mkw 0x30c5b77b06d76fb0 0x08618b6ef60daedf 0x71c7ffff8fffffff 0xfee38fffff1fffff

def z365 : W := mkw 0x00000000c0009000 0x0400000001800120 0x00000000f001fc07 0x0400000001e003f8

def z366 : W := mkw 0x3085a70806d76290 0x08610b4e100daec5 0x700787008fffe3fe 0xa4e00f0e011fffc7

def z367 : W := mkw 0xd8006da0c341d804 0x27b000db418683b0 0x70007fe081c1fc27 0x0ae000ffc10383f8

def z368 : W := mkw 0x81204804c0089008 0x4702409009801120 0x0000000000000000 0x0000000000000000

def z369 : W := mkw 0x81685815d02ab708 0x4702d0b02ba0556e 0x01c07000f03fff9f 0x860380e001e07fff

def z370 : W := mkw 0x061b836bfe3bbfa8 0x140c3706d7fc777f 0x8e3f8ffffe3fffdf 0xfd1c7f1ffffc7fff

def z371 : W := mkw 0xefffdb7fffbfbfaa 0xd7dfffb6ffff7f7f 0xffffffffffffffff 0xffffffffffffffff

def z372 : W := mkw 0xcb685815f92ab708 0x4796d0b02bf2556e 0xfff8781fffffffff 0xfffff0f03fffffff

def z373 : W := mkw 0x0008000110200500 0x000010000220400a 0x8038080770001c01 0x010070100ee00038

def z374 : W := mkw 0xce1a48e3f9209d24 0x379c3491c7f2413a 0x8e3808e770001c01 0x011c7011cee00038

def z375 : W := mkw 0x27be8000fdbc0002 0x904f7d0001fb7800 0x01ff8000fffe0078 0x1403ff0001fffc00

def z376 : W := mkw 0xefbec8c6fdbc0003 0xf3df7d918dfb7800 0xffff88e7fffe0078 0x77ffff11cffffc00

def z377 : W := mkw 0x041b834b163105a0 0x10083706962c620b 0x003f871f0e3103d4 0xfc007f0e3e1c6207

def z378 : W := mkw 0x269f836b3eb50da0 0x104d3f06d67d6a1b 0xffff8fffffff1ffd 0xffffff1ffffffe3f

def z379 : W := mkw 0xde1befeb3e310da0 0x33bc37dfd67c621b 0xfe3fffff7e311fd5 0xfffc7ffffefc623f

def z380 : W := mkw 0xffffffff3ef76fb1 0xfbfffffffe7deedf 0xffffffffffffffff 0xffffffffffffffff

def z381 : W := mkw 0xfdb76ece00000001 0xebfb6edd9c000000 0xfe3f8fe700000000 0x21fc7f1fce000000

def z382 : W := mkw 0xfdf77edec0009001 0xeffbeefdbd800120 0xfffffffff001fc07 0x7fffffffffe003f8

def z383 : W := mkw 0xca0049a0eb019804 0x2794009341d60330 0x8e000fe07e011c45 0x6d1c001fc0fc0238

def z384 : W := mkw 0x01601014000a2208 0x4002c02028001444 0x01c00000000e0008 0x0003800000001c00

def z385 : W := mkw 0xf9e5ff9c06d76291 0xebf3cbff380daec5 0x71c7f7188fffe3fe 0xfee38fee311fffc7

def z386 : W := mkw 0x0009830916310580 0x00001306122c620b 0x803f8f1f7e311fd5 0xfd007f1e3efc623f

def z387 : W := mkw 0x2084800004940000 0x0041090000092800 0x700780000fc00060 0x20e00f00001f8000

def z388 : W := mkw 0x7c97a7ca06d54091 0xa8f92f4f940daa81 0x7e0787e00fc00060 0x20fc0f0fc01f8000

def z389 : W := mkw 0x8000480000000000 0x0300009000000000 0x8000780000000000 0x4b0000f000000000

def z390 : W := mkw 0xf9e47c94c140d005 0xeff3c8f9298281a0 0x71c0700081c0e022 0x02e380e0010381c0

def z391 : W := mkw 0x2084810006d76290 0x00410902000daec5 0x71c780008fffe3fe 0xf6e38f00011fffc7

def z392 : W := mkw 0x0612006228000820 0x100c2400c4500010 0x0e0000e000000000 0x001c0001c0000000

def z393 : W := mkw 0xfff77ffe2a010801 0xebffeefffc540210 0xffffffff7e011c45 0x7ffffffffefc0238

def z394 : W := mkw 0x053a000010280002 0x900a740000205000 0x0038000000000000 0x0000700000000000

def z395 : W := mkw 0x0000010002436290 0x00000002000486c5 0x000000000001e386 0x80000000000003c7

def z396 : W := mkw 0x25fe901514be270a 0xd04bfd202a297c4e 0x01ff801f003e0398 0x9003ff003e007c07

def z397 : W := mkw 0x5e1ba7eb3f714da4 0x30bc374fd67ee29b 0xfe3f8fff7ff11ff5 0xfdfc7f1ffeffe23f

def z398 : W := mkw 0x81681015d02a2708 0x4302d0202ba0544e 0x81f8001ff03e0398 0xd703f0003fe07c07

def z399 : W := mkw 0xda417ffeeb41d805 0x6fb482fffdd683b0 0xfe007fffffc1fc67 0x6ffc00ffffff83f8

def z400 : W := mkw 0xc920488400000001 0xe392409108000000 0x0000000000000000 0x0000000000000000

def z401 : W := mkw 0x00000000c140d004 0x04000000018281a0 0x0000000081c0e022 0x00000000010381c0

def z402 : W := mkw 0xffff7edef9280003 0xfbfffefdbdf25000 0xffffffff70000000 0x7bfffffffee00000

def z403 : W := mkw 0x30c5b71806d76290 0x08618b6e300daec5 0x71c787180ffe03f8 0xb0e38f0e301ffc07

def z404 : W := mkw 0x0000000000000000 0x0000000000000000 0x000070008001e006 0x4e0000e0010003c0

def z405 : W := mkw 0x0000000000022200 0x0000000000000444 0x00000000803fe39e 0x8400000001007fc7

def z406 : W := mkw 0x00481011d02ab708 0x0400902023a0556e 0x01c07018f03fff9f 0xde0380e031e07fff

def z407 : W := mkw 0x81685815d02ab708 0x4702d0b02ba0556e 0x81f87807f00efc0b 0x0303f0f00fe01df8

def z408 : W := mkw 0x25f7125e00000001 0xc84bee24bc000000 0x8fff8fff00000000 0x791fff1ffe000000

def z409 : W := mkw 0x0000810006d54090 0x00000102000daa81 0x000000000fc00060 0x00000000001f8000

def z410 : W := mkw 0xefbe8001fdbc0502 0x93df7d0003fb780a 0xffff881fffff1ffd 0xffffff103ffffe3f

def z411 : W := mkw 0x82004920eb41d804 0x0704009241d683b0 0x80007800ffc1fc67 0x4f0000f001ff83f8

def z412 : W := mkw 0x020881213ef76fb0 0x10041102427deedf 0x00000000ffffffff 0x8400000001ffffff

def z413 : W := mkw 0x81605814c00ab208 0x4702c0b029801564 0x81c07800f00ffc0f 0x4f0380f001e01ff8

def z414 : W := mkw 0x004858151022b708 0x440090b02a20456e 0x8038781f7031ff97 0xdd0070f03ee063ff

def z415 : W := mkw 0xcd7a58d7d02ab709 0xe79af4b1afa0556e 0x8ff878fff03fff9f 0xdf1ff0f1ffe07fff

def z416 : W := mkw 0x061b836bff71dda4 0x140c3706d7fee3bb 0x8e3f8ffffff1fff7 0xfd1c7f1fffffe3ff

def z417 : W := mkw 0xcf3a8000fd380002 0x939e750001fa7000 0x8e3f80007e300050 0x751c7f0000fc6000

def z418 : W := mkw 0x0041931806132280 0x00008326300c2645 0x01c7f7188e3fe3de 0xfe038fee311c7fc7

def z419 : W := mkw 0x91697edfd02ab709 0x6f22d2fdbfa0556e 0x81f87ffff03fff9f 0xdf03f0ffffe07fff

def z420 : W := mkw 0xfdf77ede00000001 0xebfbeefdbc000000 0x7fc7f7e000000000 0x22ff8fefc0000000

def z421 : W := mkw 0x81681010d02a2200 0x0302d02021a05444 0x81f87018f03fe39e 0xdf03f0e031e07fc7

def z422 : W := mkw 0x90006d00c241d000 0x072000da018483a0 0xf0007f00ffc1fc67 0x6fe000fe01ff83f8

def z423 : W := mkw 0x10417f1d0243f798 0x4c2082fe3a0487ef 0x00007f1f0001ff87 0x880000fe3e0003ff

def z424 : W := mkw 0xdb286da0fb69d804 0x27b650db41f6d3b0 0xfff87fe0fffffc7f 0x7ffff0ffc1fffff8

def z425 : W := mkw 0x30c5361800022200 0x08618a6c30000444 0x71c7f718803fe39e 0xfee38fee31007fc7

def z426 : W := mkw 0x00080001d02ab708 0x0400100003a0556e 0x8038081ff03fff9f 0xdd0070103fe07fff

def z427 : W := mkw 0x4c1200c200000001 0xa098240184000000 0x0e0000e000000000 0x001c0001c0000000

def z428 : W := mkw 0xfa84eda0efd5d804 0x27f509db41dfabb0 0xffc7ffe0fffffc7f 0x7fff8fffc1fffff8

def z429 : W := mkw 0x20c5931806d76290 0x08418b26300daec5 0x01c780188fffe3fe 0x94038f00311fffc7

def z430 : W := mkw 0xc8000000c1000000 0x0390000001820000 0x7000000081c00020 0x02e0000001038000

def z431 : W := mkw 0x30cdb71916f76790 0x08619b6e322deecf 0xf1ffff1fffffffff 0xffe3fffe3fffffff

def z432 : W := mkw 0x80084801d0209500 0x0700109003a0412a 0x8038781ff031ff97 0xdf0070f03fe063ff

def z433 : W := mkw 0xcb280000f9280000 0x0396500001f25000 0xfff80000fffe0078 0x77fff00001fffc00

def z434 : W := mkw 0xf9e57ede00000001 0xebf3cafdbc000000 0x71c07fff00000000 0x0ae380fffe000000

def z435 : W := mkw 0xfffffedffdbeb70b 0xfffffffdbffb7d6e 0xffffffffffffffff 0xffffffffffffffff

def z436 : W := mkw 0xda006ca0e940d804 0x27b400d941d281b0 0xfe0078e0f1c0fc23 0x03fc00f1c1e381f8

def z437 : W := mkw 0x161befeb3e71dda4 0x342c37dfd67ce3bb 0x8e3fffff7e31ffd7 0xfd1c7ffffefc63ff

def z438 : W := mkw 0xd8006d8002414000 0x23b000db00048280 0xfe007fe08fc1e066 0x6ffc00ffc11f83c0

def z439 : W := mkw 0x7cd77ede00000001 0xe8f9aefdbc000000 0x7e07ffff00000000 0x28fc0ffffe000000

def z440 : W := mkw 0xfffffffefffdd807 0xfffffffffdfffbb0 0xfffffffffffffc7f 0x7ffffffffffffff8

def z441 : W := mkw 0x0000006300000d20 0x00000000c600001a 0x000008e700001c01 0x00000011ce000038

def z442 : W := mkw 0xefbec8a0fdbc9806 0xb7df7d9141fb7930 0xffff88e0fffe1c79 0x77ffff11c1fffc38

def z443 : W := mkw 0xffffb618fdbc0002 0x9bffff6c31fb7800 0xfffff718fffe0078 0x7fffffee31fffc00

def z444 : W := mkw 0xcf3a48a0f9289806 0xb79e749141f25130 0x8e3808e070001c01 0x011c7011c0e00038

def z445 : W := mkw 0x8168d915d6fff798 0x4702d1b22badffef 0x81f8781fffffffff 0xdf03f0f03fffffff

def z446 : W := mkw 0x27ff937f3e310da1 0xd84fff26fe7c621b 0x8fff8fff7e311fd5 0xfd1fff1ffefc623f

def z447 : W := mkw 0xfc976eca00000001 0xabf92edd94000000 0xfe07ffe000000000 0x6bfc0fffc0000000

def z448 : W := mkw 0xcf3248e6e9009805 0xe79e6491cdd20130 0x8e3808e770001c01 0x011c7011cee00038

def z449 : W := mkw 0x0209836b3e310da0 0x10041306d67c621b 0x00000fff7e311fd5 0x8c00001ffefc623f

def z450 : W := mkw 0x061b026b38200d20 0x100c3604d670401a 0x8e3f8fff70001c01 0x791c7f1ffee00038

def z451 : W := mkw 0x041b824b143005a0 0x100837049628600b 0x803f881f70311f95 0xdd007f103ee0623f

def z452 : W := mkw 0xfff77ffe2b414805 0xebffeefffc568290 0xffffffff0fc00060 0x7bfffffffe1f8000

def z453 : W := mkw 0x020080002d940002 0x10040100005b2800 0x000000000fc00060 0x00000000001f8000

def z454 : W := mkw 0x30c5b71806d76290 0x08618b6e300daec5 0x01c7f718003fe39e 0x98038fee30007fc7

def z455 : W := mkw 0xffffffdeffff6293 0xfbffffffbdfffec5 0xffffffffffffe3fe 0xffffffffffffffc7

def z456 : W := mkw 0x7e9fa7eb3e310da1 0xb8fd3f4fd67c621b 0xfe3f8fff7e311fd5 0xfdfc7f1ffefc623f

def z457 : W := mkw 0x020881213e310da0 0x10041102427c621b 0x8038081f7e311fd5 0xdd0070103efc623f

def z458 : W := mkw 0x3084a50006d54000 0x0061094a000daa80 0x71c7f7008fffe07e 0x7ee38fee011fffc0

def z459 : W := mkw 0xfffefdb5ffffff0e 0xf7fffdfb6bfffffe 0xffffffffffffffff 0xffffffffffffffff

def z460 : W := mkw 0x00415b7f0203bfa8 0x440082b6fe04077f 0x00007fff0001ff87 0x880000fffe0003ff

def z461 : W := mkw 0x81685815d02ab708 0x4702d0b02ba0556e 0x01f8701f803ee39a 0x9203f0e03f007dc7

def z462 : W := mkw 0xeffed814fdbc0002 0xd3dffdb029fb7800 0xfffff81ffffe0078 0x7ffffff03ffffc00

def z463 : W := mkw 0x061b824b3c3005a0 0x100c37049678600b 0x8e3f801f7e3003d0 0xf51c7f003efc6007

def z464 : W := mkw 0xdb607db4eb41d804 0x67b6c0fb69d683b0 0xfff87fffffc1fc67 0x7ffff0ffffff83f8

def z465 : W := mkw 0x30c5b71806d76290 0x08618b6e300daec5 0x71c7f7008fcee06a 0x22e38fee011f9dc0

def z466 : W := mkw 0x2085820804940090 0x08410b0410092801 0x0007800000000000 0x00000f0000000000

def z467 : W := mkw 0xf9e43410c1ce6212 0x8bf3c86821839cc4 0x71c0700081cee02a 0x02e380e001039dc0

def z468 : W := mkw 0xda0025a0eb414804 0x23b4004b41d68290 0xfe0007e0ffc00060 0x67fc000fc1ff8000

def z469 : W := mkw 0x1041371802436290 0x0820826e300486c5 0x01c07718803fe39e 0xde0380ee31007fc7

def z470 : W := mkw 0x81605814c00ab208 0x4702c0b029801564 0x01c07018803fe39e 0xde0380e031007fc7

def z471 : W := mkw 0xefbf824afdbc0002 0x93df7f0495fb7800 0xffff8ffffffe0078 0x7fffff1ffffffc00

def z472 : W := mkw 0x877bdb7f3e310da0 0x530ef7b6fe7c621b 0x8fffffff7e311fd5 0xff1ffffffefc623f

def z473 : W := mkw 0x061a81203e310800 0x100c3502407c6210 0x8e3f8fe07e311c55 0x7d1c7f1fc0fc6238

def z474 : W := mkw 0x0000000000c66210 0x0000000000018cc4 0x0000000081cee02a 0x0000000001039dc0

def z475 : W := mkw 0x27be80003cbc0002 0x904f7d0000797800 0x8fff80007e3e0058 0x751fff0000fc7c00

def z476 : W := mkw 0xfdb726ca00000001 0xabfb6e4d94000000 0xffff87e000000000 0x73ffff0fc0000000

def z477 : W := mkw 0x8169db1dd63bb788 0x4702d3b63bac776f 0x81ffff1ffe3fffdf 0xff03fffe3ffc7fff

def z478 : W := mkw 0x877ad815fc3ab708 0x570ef5b02bf8756e 0x8ffff81ffe3fffdf 0xff1ffff03ffc7fff

def z479 : W := mkw 0x0613836a2e1108a0 0x100c2706d45c2211 0x8e078fe07e011c45 0x6d1c0f1fc0fc0238

def z480 : W := mkw 0x30c5ff1d06d7f798 0x4c618bfe3a0dafef 0x71c7ff1f8fffffff 0xfee38ffe3f1fffff

def z481 : W := mkw 0xffbfefebfffddda6 0xb7ff7fdfd7fffbbb 0xffffffffffffffff 0xffffffffffffffff

def z482 : W := mkw 0xcd3a48c7d0289509 0xe79a74918fa0512a 0x8e3808e770001c01 0x011c7011cee00038

def z483 : W := mkw 0x0208002138200d20 0x100410004270401a 0x0000000070001c01 0x0000000000e00038

def z484 : W := mkw 0x0128000510280508 0x400250000a20500a 0x0038000700000000 0x000070000e000000

def z485 : W := mkw 0x7cd7b7da06d76291 0xa8f9af6fb40daec5 0x7fc7f7f88fffe3fe 0xfeff8feff11fffc7

def z486 : W := mkw 0xf9ec7c95d02ab709 0xeff3d8f92ba0556e 0xf1f8781ff03fff9f 0xdfe3f0f03fe07fff

def z487 : W := mkw 0xda006ca0e9009804 0x27b400d941d20130 0xfe007fe070001c01 0x6bfc00ffc0e00038

def z488 : W := mkw 0x061b836a3e3108a0 0x100c3706d47c6211 0x8e3f87e07e300050 0x751c7f0fc0fc6000

def z489 : W := mkw 0x02088120fffdd806 0x1404110241fffbb0 0x00000000fffffc7f 0x0400000001fffff8

def z490 : W := mkw 0xda01efa8ef51d884 0x27b403df51dea3b1 0xfe07fff8fff1fff7 0xfffc0ffff1ffe3ff

def z491 : W := mkw 0x1001a70806514080 0x0020034e100ca281 0x7007f7188ff1e3f6 0xfee00fee311fe3c7

def z492 : W := mkw 0x0613836b2e110da0 0x100c2706d65c221b 0x0e078fff0e011fc5 0xa81c0f1ffe1c023f

def z493 : W := mkw 0x0613036a2a010800 0x000c2606d4540210 0x8e3f8fff7e011c45 0x7d1c7f1ffefc0238

def z494 : W := mkw 0xeba40000e98c0002 0x83d7480001d31800 0xffc00000ffce0068 0x67ff800001ff9c00

def z495 : W := mkw 0x34d7b75a06d76290 0x0869af6eb40daec5 0xffffffff8fffe3fe 0xffffffffff1fffc7

def z496 : W := mkw 0xfa85efa8efd5d894 0x2ff50bdf51dfabb1 0xfe07ffe0ffc1fc67 0x6ffc0fffc1ff83f8

def z497 : W := mkw 0xa1edda1dd4beb798 0x4f43dbb43ba97d6f 0x81fff81ff03fff9f 0xdf03fff03fe07fff

def z498 : W := mkw 0x4a00000029000000 0x0094000000520000 0x7e0000000fc00060 0x20fc0000001f8000

def z499 : W := mkw 0x041b836b16310da0 0x10083706d62c621b 0x003f8fff00311f95 0x98007f1ffe00623f

def z500 : W := mkw 0x34d7365a00000000 0x0869ae6cb4000000 0xffffffff00000000 0x7bfffffffe000000

def z501 : W := mkw 0x061b836b3e310da0 0x100c3706d67c621b 0x0e3f87ff0e3003d0 0xb01c7f0ffe1c6007

def z502 : W := mkw 0x81284805d0289508 0x470250900ba0512a 0x8038081f70311f95 0xdd0070103ee0623f

def z503 : W := mkw 0xd8006c8000000000 0x23b000d900000000 0x7000700000000000 0x02e000e000000000

def z504 : W := mkw 0x000048c600000001 0x600000918c000000 0x000008e700000000 0x00000011ce000000

def z505 : W := mkw 0x02088001fdbeb70a 0x1404110003fb7d6e 0x00000000ffffffff 0x8400000001ffffff

def z506 : W := mkw 0x30c4341000c66210 0x0861886820018cc4 0x71c0701881ffe3be 0xdee380e03103ffc7

def z507 : W := mkw 0xefbf824bfdbc05a2 0x93df7f0497fb780b 0xffff801ffffe03f8 0xf7ffff003ffffc07

def z508 : W := mkw 0x8120480400000000 0x4302409008000000 0x8038080700000000 0x010070100e000000

def z509 : W := mkw 0x00080001102a2708 0x000010000220544e 0x00000000003e0398 0x8000000000007c07

def z510 : W := mkw 0x061b836b3ef76fb0 0x100c3706d67deedf 0x8e3f8fffffffffff 0xfd1c7f1fffffffff

def z511 : W := mkw 0x0041125e00000001 0x48008224bc000000 0x0000001f00000000 0x000000003e000000

def z512 : W := mkw 0xffffffffffbd0da3 0xfbffffffffff7a1b 0xffffffffffff1ffd 0xfffffffffffffe3f

def z513 : W := mkw 0x91697f1dd26bf798 0x4f22d2fe3ba4d7ef 0x81f87f1ff03fff9f 0xdf03f0fe3fe07fff

def z514 : W := mkw 0x7df736de00000001 0xe8fbee6dbc000000 0x7fff87ff00000000 0x30ffff0ffe000000

def z515 : W := mkw 0x873b836bfe390da0 0x130e7706d7fc721b 0x8fff8ffffe3f1fdd 0xff1fff1ffffc7e3f

def z516 : W := mkw 0x12006da0eb41d804 0x242400db41d683b0 0x00007fe0ffc1fc67 0x0c0000ffc1ff83f8

def z517 : W := mkw 0x5800248001404004 0x20b0004900028080 0x7000000001c00020 0x00e0000000038000

def z518 : W := mkw 0x36dfb7183ef76290 0x186dbf6e307deec5 0xfffff718ffffe3fe 0xffffffee31ffffc7

def z519 : W := mkw 0xcf3a8000fdbc0002 0x939e750001fb7800 0x8e380000fffe0078 0x051c700001fffc00

def z520 : W := mkw 0x6e9e8000fdbc0002 0x90dd3d0001fb7800 0x7e078000fffe0078 0x24fc0f0001fffc00

def z521 : W := mkw 0xda086da1fb61dd04 0x27b410db43f6c3ba 0xfe387ffffff1fff7 0xfffc70ffffffe3ff

def z522 : W := mkw 0x6e9e80003db40002 0x90dd3d00007b6800 0xfe3f80007ff00070 0x75fc7f0000ffe000

def z523 : W := mkw 0xd9687c95d16af70c 0x67b2d0f92ba2d5ee 0xf1f8781ff1ffffbf 0xdfe3f0f03fe3ffff

def z524 : W := mkw 0x0532004600000001 0xc00a64008c000000 0x0038000700000000 0x000070000e000000

def z525 : W := mkw 0x5a0025a0eb41d804 0x24b4004b41d683b0 0x7e0007e0ffc1fc67 0x24fc000fc1ff83f8

def z526 : W := mkw 0x061b824a3c300000 0x100c370494786000 0x8e3f8fff7e300050 0x7d1c7f1ffefc6000

def z527 : W := mkw 0xfff7fffe2e1108a1 0xfbffeffffc5c2211 0xffffffff0e000040 0x7bfffffffe1c0000

def z528 : W := mkw 0xebac8000fdbc0002 0x93d7590001fb7800 0x71c00000fffe0078 0x06e3800001fffc00

def z529 : W := mkw 0xdf326de6eb41d805 0xe7be64dbcdd683b0 0xfe387fe7ffc1fc67 0x6ffc70ffcfff83f8

def z530 : W := mkw 0x020001202a010800 0x0004000240540210 0x000000007e011c45 0x0400000000fc0238

def z531 : W := mkw 0x91687d15d26bf708 0x4722d0fa2ba4d7ee 0xf1f87f1fffffffff 0xffe3f0fe3fffffff

def z532 : W := mkw 0x34dfb75b16f767b0 0x1869bf6eb62deecf 0x71fff71f8fffe3fe 0xfee3ffee3f1fffc7

def z533 : W := mkw 0xe9a4000000000000 0x83d3480000000000 0x71c0000000000000 0x02e3800000000000

def z534 : W := mkw 0xefb680002d940002 0x93df6d00005b2800 0xffff80000fc00060 0x73ffff00001f8000

def z535 : W := mkw 0xc800000000000000 0x0390000000000000 0xfe00000000000000 0x63fc000000000000

def z536 : W := mkw 0x10016feb0241dda4 0x242002dfd60483bb 0x00007fff0001ff87 0x880000fffe0003ff

def z537 : W := mkw 0x0001020800000000 0x0000020410000000 0x0007871800000000 0x78000f0e30000000

def z538 : W := mkw 0xb1e5ff1cc6dff298 0x4f63cbfe398dbfe5 0x71c7f7188fffe3fe 0xfee38fee311fffc7

def z539 : W := mkw 0x7e97a7082fd54092 0x98fd2f4e105faa81 0x7e0787000fc00060 0x20fc0f0e001f8000

def z540 : W := mkw 0xa5ff5a5fd02ab709 0xcf4bfeb4bfa0556e 0x81fff81ff03fff9f 0xdf03fff03fe07fff

def z541 : W := mkw 0x7e97a6ca2d940003 0xb8fd2f4d945b2800 0x7e0787e00fc00060 0x20fc0f0fc01f8000

def z542 : W := mkw 0x00000000c18c0002 0x0000000001831800 0x0000000081ce0028 0x0000000001039c00

def z543 : W := mkw 0x30c5b71806110080 0x08618b6e300c2201 0x71c7f7180e3103d4 0xfee38fee301c6207

def z544 : W := mkw 0x100126ca00000001 0x2820024d94000000 0x000007e000000000 0x0000000fc0000000

def z545 : W := mkw 0x165bffff3e310da1 0x782cb7fffe7c621b 0x8e3fffff7e311fd5 0xfd1c7ffffefc623f

def z546 : W := mkw 0xca000000e9000000 0x0394000001d20000 0x8e00000070000000 0x011c000000e00000

def z547 : W := mkw 0xda002500eb414000 0x03b4004a01d68280 0xfe007700ffc1e066 0x6ffc00ee01ff83c0

def z548 : W := mkw 0x1040351002436200 0x0020806a200486c4 0x71c077188fffe3fe 0xfee380ee311fffc7

def z549 : W := mkw 0xb1ec7c15d0eef718 0x4f63d8f82ba1ddee 0xf1f8781ff1ffffbf 0xdfe3f0f03fe3ffff

def z550 : W := mkw 0x0000000000000000 0x0000000000000000 0x01c00000803e0018 0x5603800001007c00

def z551 : W := mkw 0x0200002028000800 0x0004000040500010 0x8e0008e070001c01 0x011c0011c0e00038

def z552 : W := mkw 0x81605815c00ab708 0x4702c0b02b80156e 0x01c0781f800fff8f 0x8a0380f03f001fff

def z553 : W := mkw 0xda006da0eb41d804 0x27b400db41d683b0 0x70007000ffc1fc67 0x06e000e001ff83f8

def z554 : W := mkw 0xb1e47c14c0cef218 0x4f63c8f829819de4 0x71c0700081cee02a 0x02e380e001039dc0

def z555 : W := mkw 0x020880003c300000 0x1004110000786000 0x000000007e300050 0x0400000000fc6000

def z556 : W := mkw 0xfdff7edf102a2709 0xebfbfefdbe20544e 0xffffffff003e0398 0xfbfffffffe007c07

def z557 : W := mkw 0x0613836a2e1108a0 0x100c2706d45c2211 0x0e0787f80e3103d4 0xfc1c0f0ff01c6207

def z558 : W := mkw 0xfdf77fde02414001 0xebfbeeffbc048280 0xffffffff8fc1e066 0x7fffffffff1f83c0

def z559 : W := mkw 0xcf3bcbef3e310da1 0xf39e7797de7c621b 0x8e3f8fff7e311fd5 0xfd1c7f1ffefc623f

def z560 : W := mkw 0x81685815102a2708 0x4302d0b02a20544e 0x81f8781f003e0398 0xdb03f0f03e007c07

def z561 : W := mkw 0x26df937b3eb72fb0 0x184dbf26f67d6e5f 0x8fff8fff7e3f1fdd 0xfd1fff1ffefc7e3f

def z562 : W := mkw 0xda417fb8eb43fa94 0x2fb482ff71d687f5 0xfe007ff8ffc1ffe7 0xeffc00fff1ff83ff

def z563 : W := mkw 0x0128000010280000 0x0002500000205000 0x01f80000003e0018 0x1003f00000007c00

def z564 : W := mkw 0x061b836b3e310da0 0x100c3706d67c621b 0x0e0787e07e311fd5 0xa41c0f0fc0fc623f

def z565 : W := mkw 0x0048101110222700 0x000090202220444e 0x81f8781ff03fff9f 0xdf03f0f03fe07fff

def z566 : W := mkw 0x0000000000000000 0x0000000000000000 0x8e000fe000000000 0x691c001fc0000000

def z567 : W := mkw 0x020183282e110880 0x00040306505c2211 0x8e078ff87e311fd5 0xfd1c0f1ff0fc623f

def z568 : W := mkw 0xefbe8100ffff6292 0x93df7d0201fffec5 0xffff8000ffffe3fe 0xf7ffff0001ffffc7

def z569 : W := mkw 0xfdf7361800000000 0x8bfbee6c30000000 0xfffff71800000000 0x7bffffee30000000

def z570 : W := mkw 0x061a81213e310da0 0x100c3502427c621b 0x8e3f80007e311fd5 0xf51c7f0000fc623f

def z571 : W := mkw 0xd8006c80c140d004 0x27b000d9018281a0 0xf0007800f1c1fc27 0x4fe000f001e383f8

def z572 : W := mkw 0x81200000c0080000 0x0302400001801000 0x01c00000800e0008 0x0203800001001c00

def z573 : W := mkw 0x061a01633a210d20 0x100c3402c674421a 0x8e380fe77e011c45 0x6d1c701fcefc0238

def z574 : W := mkw 0x057b925f143a27a8 0x500af724be28744f 0x01ff801f003e0398 0x9003ff003e007c07

def z575 : W := mkw 0x4e12000029000002 0x909c240000520000 0x0e00000000000000 0x001c000000000000

def z576 : W := mkw 0x30c5371802436290 0x08618a6e300486c5 0x71c7f7180001e386 0xfae38fee300003c7

def z577 : W := mkw 0x30c5ffde06d76291 0x68618bffbc0daec5 0x71c7ffff8fffe3fe 0xfee38fffff1fffc7

def z578 : W := mkw 0xcf3a48e738200d21 0xf39e7491ce70401a 0x8e3808e770001c01 0x011c7011cee00038

def z579 : W := mkw 0xfdf77edf0002b709 0xeffbeefdbe00056e 0xffffffff0001ff87 0xfbfffffffe0003ff

def z580 : W := mkw 0x21a40000008c0002 0x8043480000011800 0x01c00000000e0008 0x0003800000001c00

def z581 : W := mkw 0xb1ed7e1dd02ab708 0x4f63dafc3ba0556e 0xf1ffff1ff03fff9f 0xffe3fffe3fe07fff

def z582 : W := mkw 0xf9a46c80c1ccd006 0xa7f348d9018399a0 0x71c0700081cee02a 0x02e380e001039dc0

def z583 : W := mkw 0xca000120eb41d804 0x0794000241d683b0 0xfe000000ffc1fc67 0x67fc000001ff83f8

def z584 : W := mkw 0x25f7925e04962291 0xc84bef24bc092c45 0x01ff801f003e0398 0x9003ff003e007c07

def z585 : W := mkw 0xeffed814fdbeb20a 0xd7dffdb029fb7d64 0xfffff000fffee07a 0x77ffffe001fffdc0

def z586 : W := mkw 0x0613836a2e1108a0 0x100c2706d45c2211 0x8e3f8fff0e000040 0x791c7f1ffe1c0000

def z587 : W := mkw 0x1000240000000000 0x0020004800000000 0x7000770000000000 0x6ae000ee00000000

def z588 : W := mkw 0x861bcb6bfe319da0 0x170c3796d7fc633b 0x8e3ffffffe31ffd7 0xff1c7ffffffc63ff

def z589 : W := mkw 0xdf7bffffff7bffac 0x77bef7fffffef7ff 0xffffffffffffffff 0xffffffffffffffff

def z590 : W := mkw 0x7884248000000001 0xa8f1084900000000 0x7000000000000000 0x00e0000000000000

def z591 : W := mkw 0x061b836b3e310da0 0x100c3706d67c621b 0x8e3f8fe77e001c41 0x211c7f1fcefc0038

def z592 : W := mkw 0x25ff125f102a2709 0xc84bfe24be20544e 0x01ff801f003e0398 0x9003ff003e007c07

def z593 : W := mkw 0xce1b836bff310da0 0x139c3706d7fe621b 0xfe3f8ffffff11ff5 0xfffc7f1fffffe23f

def z594 : W := mkw 0xffbeec80fdfcd006 0xb7ff7dd901fbf9a0 0xfffff000fffee07a 0x77ffffe001fffdc0

def z595 : W := mkw 0xda006da02b414804 0x23b400db40568290 0xfe007fe00fc00060 0x6bfc00ffc01f8000

def z596 : W := mkw 0x35f77ede00000001 0xe86beefdbc000000 0x01ffffff00000000 0x1803fffffe000000

def z597 : W := mkw 0xe9ec5815d1aeb70a 0xc7d3d8b02ba35d6e 0xf1f8781ff1ffffbf 0xdfe3f0f03fe3ffff

def z598 : W := mkw 0x061a80013c300500 0x100c35000278600a 0x8e3f881f7e311fd5 0xfd1c7f103efc623f

def z599 : W := mkw 0x0160101400000000 0x4002c02028000000 0x01f8001f00000000 0x1003f0003e000000

def z600 : W := mkw 0x20c5921804962290 0x08418b2430092c45 0x71c780188ffe03f8 0xf6e38f00311ffc07

def z601 : W := mkw 0xedbe800014bc0002 0x93db7d0000297800 0xffff8000003e0018 0x73ffff0000007c00

def z602 : W := mkw 0x0412004200000000 0x0008240084000000 0x8e3808e700000000 0x011c7011ce000000

def z603 : W := mkw 0xfdf67c9400000001 0xebfbecf928000000 0xfffff00000000000 0x73ffffe000000000

def z604 : W := mkw 0xf9e47c9400c66211 0xebf3c8f928018cc4 0x71c0700081cee02a 0x02e380e001039dc0

def z605 : W := mkw 0xffbfa6cafdbc0003 0xbbff7f4d95fb7800 0xffff87e0fffe0078 0x77ffff0fc1fffc00

def z606 : W := mkw 0x00088101d6fff798 0x0400110203adffef 0x00000000ffffffff 0x8400000001ffffff

def z607 : W := mkw 0x0000800004962290 0x0000010000092c45 0x00000000003e0398 0x8000000000007c07

def z608 : W := mkw 0x25be800014bc0002 0x904b7d0000297800 0x71ff80008ffe0078 0x76e3ff00011ffc00

def z609 : W := mkw 0xefbf836affbd08a2 0x93df7f06d5ff7a11 0xffff87e0fffe0078 0x77ffff0fc1fffc00

def z610 : W := mkw 0x077b937f3e3b2fa8 0x500ef726fe7c765f 0x8fff8fff7e3f1fdd 0xfd1fff1ffefc7e3f

def z611 : W := mkw 0x30c5371802414000 0x08618a6e30048280 0x71c7f7188fc1e066 0x7ee38fee311f83c0

def z612 : W := mkw 0x35f7b75e06d76291 0xc86bef6ebc0daec5 0x71fff71f8fffe3fe 0xfee3ffee3f1fffc7

def z613 : W := mkw 0x857bda5fd43ab7a8 0x570af7b4bfa8756f 0x81fff81ff03fff9f 0xdf03fff03fe07fff

def z614 : W := mkw 0x81284805d0289508 0x470250900ba0512a 0x80387807f001fc07 0x4f0070f00fe003f8

def z615 : W := mkw 0x0001836b06110da0 0x00000306d60c221b 0x00078fff0e311fd5 0xfc000f1ffe1c623f

def z616 : W := mkw 0x8160581400022200 0x4302c0b028000444 0x81f8781f803fe39e 0xdf03f0f03f007fc7

def z617 : W := mkw 0xca000120eb010800 0x0394000241d60210 0xfe000fe0ffc11c65 0x6ffc001fc1ff8238

def z618 : W := mkw 0xcd7258d600000001 0xe39ae4b1ac000000 0x8ff878ff00000000 0x5b1ff0f1fe000000

def z619 : W := mkw 0xcf7a5815f92ab70a 0xd79ef4b02bf2556e 0x8ff8781ff03fff9f 0xdf1ff0f03fe07fff

def z620 : W := mkw 0xf9e47c9400000001 0xebf3c8f928000000 0xf1f8781f00000000 0x5be3f0f03e000000

def z621 : W := mkw 0xb1edb718d6ff6290 0x0b63db6e31adfec5 0xf1fff718ffffe3fe 0xffe3ffee31ffffc7

def z622 : W := mkw 0x27bf836b3ebd0da2 0x904f7f06d67d7a1b 0x8fff8fff7e3f1fdd 0xfd1fff1ffefc7e3f

def z623 : W := mkw 0x12006da02a41d804 0x242400db405483b0 0x8e007fe07e01fc47 0x6d1c00ffc0fc03f8

def z624 : W := mkw 0xfffefc94fdbc0003 0xfbfffdf929fb7800 0xfffff000fffe0078 0x77ffffe001fffc00

def z625 : W := mkw 0xefbe0000f9280002 0x93df7c0001f25000 0xffff800070000000 0x73ffff0000e00000

def z626 : W := mkw 0xd8006da00241d804 0x27b000db400483b0 0xfe007fe00001fc07 0x6bfc00ffc00003f8

def z627 : W := mkw 0x02088121ffbd0da2 0x1004110243ff7a1b 0x00000000ffff1ffd 0x8400000001fffe3f

def z628 : W := mkw 0xfff7fede2d940003 0xfbffeffdbc5b2800 0xffffffff0fc00060 0x7bfffffffe1f8000

def z629 : W := mkw 0xc8004880c1009004 0x2790009101820120 0x0000000000000000 0x0000000000000000

def z630 : W := mkw 0xffbea5a0fffd4806 0xb3ff7d4b41fffa90 0xffff87e0fffe0078 0x77ffff0fc1fffc00

def z631 : W := mkw 0x81284800d0289000 0x0702509001a05120 0x81f87800f03ffc1f 0x5f03f0f001e07ff8

def z632 : W := mkw 0x30c5b61804962290 0x08618b6c30092c45 0x71c7f718003e0398 0xfae38fee30007c07

def z633 : W := mkw 0xf8c5ff98c7d7f294 0x2ff18bff318fafe5 0x71c7f7188fffe3fe 0xfee38fee311fffc7

def z634 : W := mkw 0x00080001d0289508 0x0400100003a0512a 0x0000000070001c01 0x0000000000e00038

def z635 : W := mkw 0xda006da0eb41d804 0x27b400db41d683b0 0x8e007fe07001fc07 0x091c00ffc0e003f8

def z636 : W := mkw 0x10417fff02010da1 0x682082fffe04021b 0x00007fff00011f85 0x880000fffe00023f

def z637 : W := mkw 0xfdf7fede04962291 0xebfbeffdbc092c45 0xffffffff003e0398 0xfbfffffffe007c07

def z638 : W := mkw 0x7ed7b7182fd76292 0x98fdaf6e305faec5 0x7fc7f7188fffe3fe 0xfeff8fee311fffc7

def z639 : W := mkw 0x25ff925e14bc0003 0xd84bff24bc297800 0x01ff801f003e0018 0x1003ff003e007c00

def z640 : W := mkw 0xdb607db4eb4bfa0c 0x67b6c0fb69d697f4 0xffc07fe0ffcffc6f 0x6fff80ffc1ff9ff8

def z641 : W := mkw 0xfffffede3c300001 0xfbfffffdbc786000 0xffffffff7e300050 0x7ffffffffefc6000

def z642 : W := mkw 0x25ff921814be2292 0x984bff2430297c45 0x01ff8018003e0398 0x9003ff0030007c07

def z643 : W := mkw 0xcf3a48c6f9280003 0xf39e74918df25000 0x8e3808e770000000 0x011c7011cee00000

def z644 : W := mkw 0x0001830806110080 0x00000306100c2201 0x000787000e000040 0x20000f0e001c0000

def z645 : W := mkw 0x0001830806d76290 0x00000306100daec5 0x000787188fffe3fe 0xfc000f0e311fffc7

def z646 : W := mkw 0xd8417ede00000001 0x6bb082fdbc000000 0xfe007fff00000000 0x6bfc00fffe000000

def z647 : W := mkw 0xfdf7b71806d76290 0x8bfbef6e300daec5 0xfffff7188fffe3fe 0xffffffee311fffc7

def z648 : W := mkw 0x020801213a210d00 0x000410024274421a 0x8e380fff7e311fd5 0xfd1c701ffefc623f

def z649 : W := mkw 0x7e96a5a02fd54806 0xb0fd2d4b405faa90 0x7e0787e00fc00060 0x20fc0f0fc01f8000

def z650 : W := mkw 0xedfe5815d02ab708 0xc7dbfcb02ba0556e 0xfffff81ff03fff9f 0xfffffff03fe07fff

def z651 : W := mkw 0x25ff925f143005a1 0xd84bff24be28600b 0x01ff801f00300390 0x9003ff003e006007

def z652 : W := mkw 0xefbe8000fdbc0002 0x93df7d0001fb7800 0xfe3f80007fc00060 0x21fc7f0000ff8000

def z653 : W := mkw 0xfdf67cd600000001 0xebfbecf9ac000000 0xfff878e700000000 0x03fff0f1ce000000

def z654 : W := mkw 0xda006da0eb41d804 0x27b400db41d683b0 0x7e0077e08fc0e062 0x22fc00efc11f81c0

def z655 : W := mkw 0xfdff7edfd0289509 0xeffbfefdbfa0512a 0xffffffff70001c01 0x7bfffffffee00038

def z656 : W := mkw 0x7cd736da00000001 0xa8f9ae6db4000000 0x7fc7f7f800000000 0x7aff8feff0000000

def z657 : W := mkw 0x100025a002414804 0x2020004b40048290 0x000007e000000000 0x0000000fc0000000

def z658 : W := mkw 0x8160581400000000 0x4302c0b028000000 0x01c0700000000000 0x020380e000000000

def z659 : W := mkw 0x30c5371802c76290 0x08618a6e30058ec5 0x71c0771881cfe3ae 0x8ae380ee31039fc7

def z660 : W := mkw 0x6e97836a2f9508a2 0x90dd2f06d45f2a11 0x7e0787e00fc00060 0x20fc0f0fc01f8000

def z661 : W := mkw 0xfdf77fff02010da1 0xebfbeefffe04021b 0xffffffff00011f85 0xfbfffffffe00023f

def z662 : W := mkw 0xd9607c9400000000 0x63b2c0f928000000 0xfff87fff00000000 0x7bfff0fffe000000

def z663 : W := mkw 0x02008120efd7fa94 0x0404010241dfaff5 0x00000000ffffffff 0x8400000001ffffff

def z664 : W := mkw 0x81284805d02ab708 0x470250900ba0556e 0x80380807f03fff9f 0x850070100fe07fff

def z665 : W := mkw 0x20c5921804962290 0x08418b2430092c45 0x01c7f018803fe39e 0xde038fe031007fc7

def z666 : W := mkw 0xedf7125e00000001 0xcbdbee24bc000000 0xffff801f00000000 0x73ffff003e000000

def z667 : W := mkw 0x0201036b2a010da0 0x00040206d654021b 0x8e000fff7e011fc5 0xed1c001ffefc023f

def z668 : W := mkw 0xc9200000c1080002 0x8392400001821000 0x0000000000000000 0x0000000000000000

def z669 : W := mkw 0x0009036b12210da0 0x00001206d624421b 0x80380fff70311f95 0xdd00701ffee0623f

def z670 : W := mkw 0x020001202b414804 0x0004000240568290 0x000000000fc00060 0x00000000001f8000

def z671 : W := mkw 0x004058140002b208 0x440080b028000564 0x000070000000e002 0x000000e0000001c0

def z672 : W := mkw 0x30c5b61804940000 0x08618b6c30092800 0x71c7f7188ffe0078 0x7ee38fee311ffc00

def z673 : W := mkw 0x1041b71806536290 0x0820836e300ca6c5 0x0007f7180e31e3d6 0xfc000fee301c63c7

def z674 : W := mkw 0x004058150002b708 0x440080b02a00056e 0x01c0781f803fff9f 0xde0380f03f007fff

def z675 : W := mkw 0xcf3a0000f9280002 0x939e740001f25000 0x8ff80000f03e0018 0x571ff00001e07c00

def z676 : W := mkw 0x31edb71d16ff6798 0x4863db6e3a2dfecf 0x71fff71f8fffe3fe 0xfee3ffee3f1fffc7

def z677 : W := mkw 0xf9e47c94c18c0003 0xebf3c8f929831800 0x71c0700081ce0028 0x02e380e001039c00

def z678 : W := mkw 0x32cdb718ffff6292 0x18659b6e31fffec5 0x71c7f718ffffe3fe 0xfee38fee31ffffc7

def z679 : W := mkw 0xdf3a6da0fb69d806 0xb7be74db41f6d3b0 0xfe387fe0ffc1fc67 0x6ffc70ffc1ff83f8

def z680 : W := mkw 0x1000240000404000 0x0020004800008080 0x7000700081c0e022 0x02e000e0010381c0

def z681 : W := mkw 0x00000000c00ab208 0x0400000001801564 0x00000000800ee00a 0x0000000001001dc0

def z682 : W := mkw 0x81685815d0289508 0x4702d0b02ba0512a 0x81f8781f70001c01 0x5b03f0f03ee00038

def z683 : W := mkw 0x5800248000000000 0x20b0004900000000 0x7e0007e000000000 0x20fc000fc0000000

def z684 : W := mkw 0x02000020e9009804 0x0404000041d20130 0x0000000070001c01 0x0000000000e00038

def z685 : W := mkw 0x061b836bffbd0da2 0x100c3706d7ff7a1b 0x8e3f8fffffff1ffd 0xfd1c7f1ffffffe3f

def z686 : W := mkw 0xd9607c94c14af20c 0x67b2c0f9298295e4 0x71c0700081cee02a 0x02e380e001039dc0

def z687 : W := mkw 0x5a006da02b41d804 0x24b400db405683b0 0x7e007fe00fc1fc67 0x28fc00ffc01f83f8

def z688 : W := mkw 0x32c5b738efd7fa94 0x0c658b6e71dfaff5 0x71c7f718ffffffff 0xfee38fee31ffffff

def z689 : W := mkw 0x10407db50243ff0c 0x642080fb6a0487fe 0x00007fff0001ff87 0x880000fffe0003ff

def z690 : W := mkw 0x80084801d02ab708 0x0700109003a0556e 0x80007800f03fff9f 0xcf0000f001e07fff

def z691 : W := mkw 0x01685815102ab708 0x4402d0b02a20556e 0x01f8781f003fff9f 0x9803f0f03e007fff

def z692 : W := mkw 0xfff77edee9000001 0xebffeefdbdd20000 0xffffffffffc00060 0x7fffffffffff8000

def z693 : W := mkw 0x873a8000fc380000 0x130e750001f87000 0x8fff8000fe3e0058 0x771fff0001fc7c00

def z694 : W := mkw 0x065bdb7f3e33bfa8 0x540cb7b6fe7c677f 0x8e3fffff7e31ffd7 0xfd1c7ffffefc63ff

def z695 : W := mkw 0x877a5877f82abf28 0x570ef4b0eff0557e 0x8ff878fff03fff9f 0xdf1ff0f1ffe07fff

def z696 : W := mkw 0x81695b7fd22bbfa8 0x4702d2b6ffa4577f 0x81f87ffff03fff9f 0xdf03f0ffffe07fff

def z697 : W := mkw 0x061a8000fdbc0002 0x100c350001fb7800 0x8e3f8000fffe0078 0x751c7f0001fffc00

def z698 : W := mkw 0x7a85a7a82fd54894 0x28f50b4f505faa91 0x7e0787e00fc00060 0x20fc0f0fc01f8000

def z699 : W := mkw 0xefbe0000f9ac0002 0x93df7c0001f35800 0xfff80000f1ce0028 0x03fff00001e39c00

def z700 : W := mkw 0x041a800014300000 0x1008350000286000 0x003f800000300010 0x10007f0000006000

def z701 : W := mkw 0x7e9727ea2b414805 0xa8fd2e4fd4568290 0x7e0787e00fc00060 0x20fc0f0fc01f8000

def z702 : W := mkw 0xefbf836b3e310da0 0x93df7f06d67c621b 0xffff8fff7e311fd5 0xffffff1ffefc623f

def z703 : W := mkw 0x0413036b02010da0 0x00082606d604021b 0x8e3f8fff00011f85 0xf91c7f1ffe00023f

def z704 : W := mkw 0xffffff1dfffff79a 0xdffffffe3bffffef 0xffffff1fffffffff 0xfffffffe3fffffff

def z705 : W := mkw 0x0040101500022708 0x400080202a00044e 0x0000001f00000380 0x800000003e000007

def z706 : W := mkw 0x8368d815fdbeb70a 0x5706d1b02bfb7d6e 0x81f8781fffffffff 0xdf03f0f03fffffff

def z707 : W := mkw 0x02088121fe399da8 0x1404110243fc733b 0x000000007e311fd5 0x8400000000fc623f

def z708 : W := mkw 0xdb206da4eb41d804 0x67b640db49d683b0 0xfe387fe7ffc1fc67 0x6ffc70ffcfff83f8

def z709 : W := mkw 0xdd737fde02436291 0xebbae6ffbc0486c5 0x8e387fff0001e386 0x891c70fffe0003c7

def z710 : W := mkw 0x35beeda016fdd806 0xb46b7ddb402dfbb0 0x01ffffe0003ffc1f 0x1803ffffc0007ff8

def z711 : W := mkw 0xefbe8001fdbc950a 0x97df7d0003fb792a 0xffff8000fffe1c79 0x77ffff0001fffc38

def z712 : W := mkw 0xdd737ede00000001 0xebbae6fdbc000000 0x8e3fffff00000000 0x791c7ffffe000000

def z713 : W := mkw 0x7c9726ca00000001 0xa8f92e4d94000000 0xfe3f8fe700000000 0x21fc7f1fce000000

def z714 : W := mkw 0x020881213e310da0 0x10041102427c621b 0x000000187e311fd5 0xdc00000030fc623f

def z715 : W := mkw 0xefbec804fdbc0002 0xd3df7d9009fb7800 0xffff8807fffe0078 0x77ffff100ffffc00

def z716 : W := mkw 0x104137190243f798 0x0c20826e320487ef 0x000077180001ff87 0x880000ee300003ff

def z717 : W := mkw 0x0453125e00000001 0x4808a624bc000000 0x8e3f8fff00000000 0x791c7f1ffe000000

def z718 : W := mkw 0xe884800004940000 0x03d1090000092800 0xffc780008ffe0078 0x77ff8f00011ffc00

def z719 : W := mkw 0xda006da0eb41d804 0x27b400db41d683b0 0xfe007fe0ffc0fc63 0x23fc00ffc1ff81f8

def z720 : W := mkw 0x269e8000fdbc0002 0x104d3d0001fb7800 0xffff8000fffe0078 0x77ffff0001fffc00

def z721 : W := mkw 0x1249fedefdbc0003 0x782493fdbdfb7800 0x00007ffffffe0078 0x0c0000fffffffc00

def z722 : W := mkw 0x30c5b71806d76290 0x08618b6e300daec5 0x71c7f7188ffee3fa 0xb2e38fee311ffdc7

def z723 : W := mkw 0x5a0025a0eb41d804 0x24b4004b41d683b0 0x7e0077e0ffc1fc67 0x6efc00efc1ff83f8

def z724 : W := mkw 0xcd33024a00000000 0x839a660494000000 0x8e3f8fff00000000 0x791c7f1ffe000000

def z725 : W := mkw 0x30c4b41004d66210 0x086189682009acc4 0x71c7f0188fffe3fe 0xfee38fe0311fffc7

def z726 : W := mkw 0x061b836b3fb50da2 0x100c3706d67f6a1b 0x8e3f8fff7ff11ff5 0xfd1c7f1ffeffe23f

def z727 : W := mkw 0xdd336ece00000001 0xe3ba66dd9c000000 0xfe3fffff00000000 0x7bfc7ffffe000000

def z728 : W := mkw 0xefbe8021fdbc0d22 0x93df7d0043fb781a 0xffff8000fffe1c79 0x77ffff0001fffc38

def z729 : W := mkw 0x30c5b71806d76290 0x08618b6e300daec5 0xffc7fff88fffe3fe 0xffff8ffff11fffc7

def z730 : W := mkw 0xfdf77edec1ccd007 0xeffbeefdbd8399a0 0xffffffff81cee02a 0x7bffffffff039dc0

def z731 : W := mkw 0xb1adef0dd6fdd598 0x4f635bde1badfbab 0xf03f8f077fc01c61 0x21e07f1e0eff8038

def z732 : W := mkw 0xcd32c9c606d76291 0xe39a65938c0daec5 0x8e3808e78fffe3fe 0x851c7011cf1fffc7

def z733 : W := mkw 0x1413264a00000000 0x0028264c94000000 0xfe3fffff00000000 0x7bfc7ffffe000000

def z734 : W := mkw 0x25b7024a00000000 0x804b6e0494000000 0x8fff8fff00000000 0x791fff1ffe000000

def z735 : W := mkw 0xefbe8000fdbc0002 0x93df7d0001fb7800 0x7fff80008ffe0078 0x32ffff00011ffc00

def z736 : W := mkw 0x228c80003cb40000 0x1045190000796800 0x71c78000fffe0078 0x76e38f0001fffc00

def z737 : W := mkw 0xeac5dab8ed96ba94 0x2fd58bb571db2d75 0x8fc788f8703e1f99 0x911f8f11f0e07c3f

def z738 : W := mkw 0x6ed6d8152d96b70a 0xd4ddadb02a5b2d6e 0x7e07f81f0fc1ffe7 0xa8fc0ff03e1f83ff

def z739 : W := mkw 0x80485811d022b700 0x070090b023a0456e 0x81f8781ff03fff9f 0xdf03f0f03fe07fff

def z740 : W := mkw 0xfdb66cc600000001 0xe3fb6cd98c000000 0xffffffe700000000 0x7bffffffce000000

def z741 : W := mkw 0x21ac800014bc0000 0x0043590000297800 0x71ff80008ffe0078 0x76e3ff00011ffc00

def z742 : W := mkw 0x8773db7eee1bbaa8 0x570ee7b6fddc3775 0x0fc7f7e08e0ee04a 0x221f8fefc11c1dc0

def z743 : W := mkw 0xe9a5036bc38d0da2 0x83d34a06d7871a1b 0x71c00fff81cf1fad 0x8ae3801fff039e3f

def z744 : W := mkw 0xfdf77ede00000001 0xebfbeefdbc000000 0xfe3fffff00000000 0x29fc7ffffe000000

def z745 : W := mkw 0x2084800004940000 0x0041090000092800 0x71c780000ffe0078 0x30e38f00001ffc00

def z746 : W := mkw 0xfdf77edec0089009 0xeffbeefdbd801120 0xffffffff00000000 0x7bfffffffe000000

def z747 : W := mkw 0x01685815102ab708 0x4402d0b02a20556e 0x81f8781f703fff9f 0xdd03f0f03ee07fff

def z748 : W := mkw 0x6fbe80003dbc0002 0x90df7d00007b7800 0x7fff80008ffe0078 0x76ffff00011ffc00

def z749 : W := mkw 0xdf7b3718fb6b6292 0x9bbef66e31f6d6c5 0x8e3877187001e386 0x891c70ee30e003c7

def z750 : W := mkw 0xda002520eb414800 0x03b4004a41d68290 0xfe007fe0ffc1fc67 0x6ffc00ffc1ff83f8

def z751 : W := mkw 0xfdf77edec1080003 0xebfbeefdbd821000 0xffffffff00000000 0x7bfffffffe000000

def z752 : W := mkw 0xedf75a5e00000000 0xc3dbeeb4bc000000 0xffffffff00000000 0x7bfffffffe000000

def z753 : W := mkw 0x10417f9c02436291 0x682082ff380486c5 0x000077180001e386 0x880000ee300003c7

def z754 : W := mkw 0x020881213f714da4 0x10041102427ee29b 0x000000007ff11ff5 0x8400000000ffe23f

def z755 : W := mkw 0x061b826b3c300da0 0x100c3704d678601b 0x8e3f8fff70301f91 0xf91c7f1ffee0603f

def z756 : W := mkw 0xdb206da4eb41d805 0xe7b640db49d683b0 0xfe007fe0ffc1fc67 0x6ffc00ffc1ff83f8

def z757 : W := mkw 0x30c5b71806d76290 0x08618b6e300daec5 0xf1c7ff18ffffffff 0xffe38ffe31ffffff

def z758 : W := mkw 0xfdf77edec00ab209 0xeffbeefdbd801564 0xfffffffff00ffc0f 0x7fffffffffe01ff8

def z759 : W := mkw 0x81685815d02ab708 0x4702d0b02ba0556e 0x81f8781f703fff9f 0x9903f0f03ee07fff

def z760 : W := mkw 0x7df736de00000001 0xe8fbee6dbc000000 0xffff8fff00000000 0x79ffff1ffe000000

def z761 : W := mkw 0xfdf77ede00022291 0xebfbeefdbc000445 0xffffffff00000380 0xfbfffffffe000007

def z762 : W := mkw 0x5b6835b53b6b6f0c 0x60b6d06b6a76d6de 0x7ff807ff0ffe03f8 0xb0fff00ffe1ffc07

def z763 : W := mkw 0xefbe8001fdbc0502 0x93df7d0003fb780a 0xffff8000ffff1ffd 0xf7ffff0001fffe3f

def z764 : W := mkw 0x30c5b73806d76a90 0x08618b6e700daed5 0x71c7fff88fffffff 0xfee38ffff11fffff

def z765 : W := mkw 0xfdf77ede008c0003 0xebfbeefdbc011800 0xffffffff000e0008 0x7bfffffffe001c00

def z766 : W := mkw 0x020881213e310da0 0x10041102427c621b 0x000000000e3003d0 0x80000000001c6007

def z767 : W := mkw 0xfdf77edec0080001 0xebfbeefdbd801000 0xffffffff800e0008 0x7bffffffff001c00

def z768 : W := mkw 0xefbe8001fdbc05a2 0x93df7d0003fb780b 0xffff8000fffe03f8 0xf7ffff0001fffc07

def z769 : W := mkw 0xfdf77ede00426211 0xebfbeefdbc0084c4 0xffffffff0000e002 0x7bfffffffe0001c0

def z770 : W := mkw 0xda006da0eb41d804 0x27b400db41d683b0 0xfe387fffffc1fc67 0x7ffc70ffffff83f8

def z771 : W := mkw 0xfbecfdb53e310da1 0xfbf7d9fb6a7c621b 0x71c070007e311fd5 0x86e380e000fc623f

def z772 : W := mkw 0xefbe8000fdbc9002 0x97df7d0001fb7920 0xffff8000fffffc7f 0x77ffff0001fffff8

def z773 : W := mkw 0x004858151022b708 0x440090b02a20456e 0x81f8781ff03fff9f 0xdf03f0f03fe07fff

def z774 : W := mkw 0xefbe8042fdbc0002 0x93df7d0085fb7800 0xffff88e7fffe0078 0x77ffff11cffffc00

def z775 : W := mkw 0xefbe8000fdbc0002 0x93df7d0001fb7800 0x71ff8000fffe0078 0x16e3ff0001fffc00

def z776 : W := mkw 0x8368d935fe3bbfa8 0x5706d1b26bfc777f 0x01c07000fe3fffdf 0x860380e001fc7fff

def z777 : W := mkw 0xda006da0eb41d804 0x27b400db41d683b0 0xffc07fe0fffffc7f 0x7fff80ffc1fffff8

def z778 : W := mkw 0xefbec884fdbc0003 0xf3df7d9109fb7800 0xffff8000fffe0078 0x77ffff0001fffc00

def z779 : W := mkw 0x6e9680002d940002 0x90dd2d00005b2800 0x7fc780000ffe0078 0x30ff8f00001ffc00

def z780 : W := mkw 0xfdf77ede00000001 0xebfbeefdbc000000 0xffffffff8fc00060 0x7fffffffff1f8000

def z781 : W := mkw 0x7c9f26cbd02ab709 0xacf93e4d97a0556e 0x7e0787e0f03fff9f 0xa4fc0f0fc1e07fff

def z782 : W := mkw 0x020881213e310da0 0x10041102427c621b 0x000000007e001c41 0x0000000000fc0038

def z783 : W := mkw 0x02088121fe319da0 0x1404110243fc633b 0x00000000fe31ffd7 0x8400000001fc63ff

def z784 : W := mkw 0x7e97a7ea2fd548b4 0x38fd2f4fd45faa91 0x7e0787e00fc00060 0x20fc0f0fc01f8000

def z785 : W := mkw 0x36de347338e66f30 0x186dbc68e671ccde 0xfff878e7f1cefc2b 0x03fff0f1cfe39df8

def z786 : W := mkw 0x1041371802436290 0x0820826e300486c5 0x000077180031e396 0xdc0000ee300063c7

def z787 : W := mkw 0xdc1beecbd570d5a4 0x37b837dd97aae1ab 0x703ff01f81f0e3b2 0x92e07fe03f03e1c7

def z788 : W := mkw 0xfdf77edec0000001 0xebfbeefdbd800000 0xfffffffff0000000 0x7fffffffffe00000

def z789 : W := mkw 0xefbe8000fdbc0002 0x93df7d0001fb7800 0x7fc78000fffe0078 0x26ff8f0001fffc00

def z790 : W := mkw 0xcf3a4867f9289d2a 0xd79e7490cff2513a 0x8e3808e770001c01 0x011c7011cee00038

def z791 : W := mkw 0x7c9726ca00000001 0xa8f92e4d94000000 0x7e3f87ff00000000 0x30fc7f0ffe000000

def z792 : W := mkw 0x02088121ffffff9c 0x0404110243ffffff 0x00000000ffffffff 0x8400000001ffffff

def z793 : W := mkw 0xedbe8000d4bc0000 0x83db7d0001a97800 0xffff8000fffe0078 0x77ffff0001fffc00

def z794 : W := mkw 0xefbe8000fdbc0002 0x93df7d0001fb7800 0xffff8000ffce0068 0x23ffff0001ff9c00

def z795 : W := mkw 0xb5f77e5e00000000 0x4b6beefcbc000000 0xffffffff00000000 0x7bfffffffe000000

def z796 : W := mkw 0xfdf77ede00000001 0xebfbeefdbc000000 0x7ffff7ff00000000 0x32ffffeffe000000

def z797 : W := mkw 0x85735a5ec00ab208 0x470ae6b4bd801564 0x8fffffff800ee00a 0x7b1fffffff001dc0

def z798 : W := mkw 0xfdf77ede00c44011 0xebfbeefdbc018880 0xffffffff01c00020 0x7bfffffffe038000

def z799 : W := mkw 0xefbe8063fdbc0d22 0x93df7d00c7fb781a 0xffff88ffffff1ffd 0xffffff11fffffe3f

def z800 : W := mkw 0x81685815d02ab708 0x4702d0b02ba0556e 0xf1f8781fffffffff 0xffe3f0f03fffffff

def z801 : W := mkw 0x0453125a00022200 0x0008a624b4000444 0x8fffffff803fe39e 0xff1fffffff007fc7

def z802 : W := mkw 0x061b836b3eb50da0 0x100c3706d67d6a1b 0x8e3f8fffffff1ffd 0xfd1c7f1ffffffe3f

def z803 : W := mkw 0x2084800004940000 0x0041090000092800 0x71c780188fff03fc 0xfee38f00311ffe07

def z804 : W := mkw 0xcf3a8000fd380000 0x139e750001fa7000 0xffff8000fffe0078 0x77ffff0001fffc00

def z805 : W := mkw 0x5a006da0eb41d804 0x24b400db41d683b0 0x7e007fe0ffc1fc67 0x2cfc00ffc1ff83f8

def z806 : W := mkw 0x10417f1c02436290 0x482082fe380486c5 0x00007f1f0001e386 0x880000fe3e0003c7

def z807 : W := mkw 0x25f7125e00000001 0xc84bee24bc000000 0x0fff87ff00000000 0x301fff0ffe000000

def z808 : W := mkw 0x30c5b77a06d76ab0 0x08618b6ef40daed5 0x71c7f7f88fffe3fe 0xfee38feff11fffc7

def z809 : W := mkw 0x228480002c940000 0x0045090000592800 0xffc78000fffe0078 0x77ff8f0001fffc00

def z810 : W := mkw 0x1453365a00000000 0x0828a66cb4000000 0x8e3fffff00000000 0x791c7ffffe000000

def z811 : W := mkw 0x5c1326ca00000000 0x20b8264d94000000 0xfe3f8fff00000000 0x79fc7f1ffe000000

def z812 : W := mkw 0xefbe8001fdbc0502 0x93df7d0003fb780a 0xffff801ffffe03f8 0xf7ffff003ffffc07

def z813 : W := mkw 0x30c5b7b806d76a94 0x28618b6f700daed5 0x71c7f7f88fffe3fe 0xfee38feff11fffc7

def z814 : W := mkw 0xf9e57e9c00000000 0x6bf3cafd38000000 0xffffffff00000000 0x7bfffffffe000000

def z815 : W := mkw 0x1049371912636790 0x0820926e3224c6cf 0x80387f1f7031ff97 0xdd0070fe3ee063ff

def z816 : W := mkw 0xedb74ace00000001 0xe3db6e959c000000 0xffff8fff00000000 0x7bffff1ffe000000

def z817 : W := mkw 0xdd737ede00000000 0x63bae6fdbc000000 0xffffffff00000000 0x7bfffffffe000000

def z818 : W := mkw 0x30c5b75e06d76291 0x48618b6ebc0daec5 0x71c7f71f8fffe3fe 0xfee38fee3f1fffc7

def z819 : W := mkw 0x27f7137eeb41d805 0xcc4fee26fdd683b0 0x01ff801fffc1fc67 0x1403ff003fff83f8

def z820 : W := mkw 0x35f7365e00000001 0xc86bee6cbc000000 0xffffffff00000000 0x7bfffffffe000000

def z821 : W := mkw 0xfdf77ede00000001 0xebfbeefdbc000000 0xffffffff8001e006 0x7fffffffff0003c0

def z822 : W := mkw 0x020881213e736fb0 0x10041102427ce6df 0x000000007e31ffd7 0x8400000000fc63ff

def z823 : W := mkw 0xda006da0eb41d804 0x27b400db41d683b0 0xfe007fe07fc1fc67 0x29fc00ffc0ff83f8

def z824 : W := mkw 0xa084c800c4949000 0x0741099001892920 0xf1c7f800fffffc7f 0x7fe38ff001fffff8

def z825 : W := mkw 0xf9e47c94c1cef20e 0xe7f3c8f929839de4 0x71c0700081cee02a 0x02e380e001039dc0

def z826 : W := mkw 0x00481011d02ab708 0x0400902023a0556e 0x81f8781ff03fff9f 0xdf03f0f03fe07fff

def z827 : W := mkw 0x208c800114b40500 0x004119000229680a 0xf1ff881fffff1ffd 0xffe3ff103ffffe3f

def z828 : W := mkw 0x7df77ede00000001 0xe8fbeefdbc000000 0x7fffffff00000000 0x38fffffffe000000

def z829 : W := mkw 0x92006d20ea41d800 0x072400da41d483b0 0xfe007fe0ffc1fc67 0x6ffc00ffc1ff83f8

def z830 : W := mkw 0xefbec801fdbc9502 0x97df7d9003fb792a 0xfffff81fffffffff 0xfffffff03fffffff

def z831 : W := mkw 0xfdf736de00000001 0xebfbee6dbc000000 0xffff87ff00000000 0x73ffff0ffe000000

def z832 : W := mkw 0x061b836b3e310da0 0x100c3706d67c621b 0xfe3f8ffffff11ff5 0xfffc7f1fffffe23f

def z833 : W := mkw 0xf9e47c94c18eb20b 0xeff3c8f929831d64 0x71c0700081cee02a 0x02e380e001039dc0

def z834 : W := mkw 0xfdf77ede00000001 0xebfbeefdbc000000 0x8fffffff00000000 0x191ffffffe000000

def z835 : W := mkw 0x02088121ffffff0e 0x1404110243fffffe 0x00000000ffffffff 0x8400000001ffffff

def z836 : W := mkw 0xdb206da0eb41d804 0x27b640db41d683b0 0xfff87fe0ffc1fc67 0x7ffff0ffc1ff83f8

def z837 : W := mkw 0xc9685815d12ab70a 0xc792d0b02ba2556e 0x81f8781ff03fff9f 0xdf03f0f03fe07fff

def z838 : W := mkw 0x269e80633cb40d20 0x104d3d00c679681a 0xffff88e7fffe1c79 0x77ffff11cffffc38

def z839 : W := mkw 0xa7be8000fcbc0000 0x134f7d0001f97800 0xffff8000fffe0078 0x77ffff0001fffc00

def z840 : W := mkw 0xefbec880fdbc9006 0xb7df7d9101fb7920 0xffff8000fffe0078 0x77ffff0001fffc00

def z841 : W := mkw 0xfdb726ca00000001 0xabfb6e4d94000000 0xffff8fff00000000 0x7bffff1ffe000000

def z842 : W := mkw 0x020881213ef54db0 0x10041102427dea9b 0x000000007ff11ff5 0x8400000000ffe23f

def z843 : W := mkw 0xc9685895d12ab70c 0x6792d0b12ba2556e 0x81f8781ff03fff9f 0xdf03f0f03fe07fff

def z844 : W := mkw 0x228480002d940002 0x10450900005b2800 0x71c780008ffe0078 0x76e38f00011ffc00

def z845 : W := mkw 0x01681015102a2708 0x4002d0202a20544e 0x81f8781ff03fff9f 0xdf03f0f03fe07fff

def z846 : W := mkw 0xfdf77ede00862211 0xebfbeefdbc010c44 0xffffffff000e0008 0x7bfffffffe001c00

def z847 : W := mkw 0x061b836b3f714da4 0x100c3706d67ee29b 0x8e3f8fff7ff11ff5 0xfd1c7f1ffeffe23f

def z848 : W := mkw 0xefbe8000fdbc0002 0x93df7d0001fb7800 0xffff881ffffe0078 0x7fffff103ffffc00

def z849 : W := mkw 0xfdf77ede00000001 0xebfbeefdbc000000 0xffffffff00310394 0xfffffffffe006207

def z850 : W := mkw 0xfdf77ede00404001 0xebfbeefdbc008080 0xffffffff81c0e022 0x7bffffffff0381c0

def z851 : W := mkw 0x30c5b71806d76290 0x08618b6e300daec5 0x71c7f0188fffe3fe 0x96e38fe0311fffc7

def z852 : W := mkw 0xfdf77ede01404005 0xebfbeefdbc028080 0xffffffff01c00020 0x7bfffffffe038000

def z853 : W := mkw 0x020881213e3b2fa8 0x10041102427c765f 0x000000007e3f1fdd 0x8400000000fc7e3f

def z854 : W := mkw 0x6884800005940002 0x80d10900000b2800 0x71c780008ffe0078 0x76e38f00011ffc00

def z855 : W := mkw 0x269680002c940000 0x104d2d0000592800 0x7fc780008ffe0078 0x76ff8f00011ffc00

def z856 : W := mkw 0xea84c8a0ed949804 0x27d5099141db2930 0xffc788e0fffe1c79 0x77ff8f11c1fffc38

def z857 : W := mkw 0x2496800004940002 0x90492d0000092800 0x71c780008ffe0078 0x76e38f00011ffc00

def z858 : W := mkw 0x1041371902436790 0x0820826e320486cf 0x00007f1f0001ff87 0x880000fe3e0003ff

def z859 : W := mkw 0x1041371d02436798 0x4820826e3a0486cf 0x0000771f0001e386 0x880000ee3e0003c7

def z860 : W := mkw 0x20c5931806972280 0x00418b26300d2e45 0x71c7f7188fffe3fe 0xfee38fee311fffc7

def z861 : W := mkw 0xdb206da0eb49d806 0xa7b640db41d693b0 0xfe007fe0ffc1fc67 0x6ffc00ffc1ff83f8

def z862 : W := mkw 0xcd735ade00000001 0xe39ae6b5bc000000 0x8fffffff00000000 0x7b1ffffffe000000

def z863 : W := mkw 0xefbec8e7fdbc0d23 0xf3df7d91cffb781a 0xffff88e7fffe1c79 0x77ffff11cffffc38

def z864 : W := mkw 0xebac8000fdbc0002 0x93d7590001fb7800 0x71c78000fffe0078 0x76e38f0001fffc00

def z865 : W := mkw 0x2496800004940000 0x00492d0000092800 0xffff80008ffe0078 0x77ffff00011ffc00

def z866 : W := mkw 0x10417ffe0243fa95 0x6c2082fffc0487f5 0x00007fff0001ff87 0x880000fffe0003ff

def z867 : W := mkw 0xfdf67c9400000000 0xe3fbecf928000000 0xffffffff00000000 0x7bfffffffe000000

def z868 : W := mkw 0x10417fdf0243f799 0x6c2082ffbe0487ef 0x00007fff0001ff87 0x880000fffe0003ff

def z869 : W := mkw 0xcc134aca00000000 0x2398269594000000 0x8e3f8fff00000000 0x791c7f1ffe000000

def z870 : W := mkw 0xa5f75a5e00000001 0xcb4beeb4bc000000 0x8fffffff00000000 0x7b1ffffffe000000

def z871 : W := mkw 0xefbec800fdbc9002 0x97df7d9001fb7920 0xffff8800fffe1c79 0x77ffff1001fffc38

def z872 : W := mkw 0x3497264a00000000 0x08692e4c94000000 0xfe3f8fff00000000 0x79fc7f1ffe000000

def z873 : W := mkw 0xedb68000c59c0002 0x83db6d00018b3800 0xffff80008ffe0078 0x77ffff00011ffc00

def z874 : W := mkw 0x20c5921804962290 0x08418b2430092c45 0x71c7f0188fffe3fe 0xfee38fe0311fffc7

def z875 : W := mkw 0x02088121ff310da0 0x1004110243fe621b 0x00000000fff11ff5 0x8400000001ffe23f

def z876 : W := mkw 0x32ccb5313ef76fb0 0x1865996a627deedf 0x71c07000ffffffff 0x86e380e001ffffff

def z877 : W := mkw 0xdb206da4eb49d80c 0x67b640db49d693b0 0xfe007fe0ffc1fc67 0x6ffc00ffc1ff83f8

def z878 : W := mkw 0x04535a5e00000000 0x4008a6b4bc000000 0x8e3fffff00000000 0x791c7ffffe000000

def z879 : W := mkw 0xefb68000ed940000 0x83df6d0001db2800 0xffff8000fffe0078 0x77ffff0001fffc00

def z880 : W := mkw 0x061b836b3e310da0 0x100c3706d67c621b 0x8e3f8fff70311f95 0x991c7f1ffee0623f

def z881 : W := mkw 0xefb68000ed9c0002 0x93df6d0001db3800 0x7fc780008ffe0078 0x76ff8f00011ffc00

def z882 : W := mkw 0xfdf77ede0002b209 0xeffbeefdbc000564 0xffffffff0000e002 0x7bfffffffe0001c0

def z883 : W := mkw 0xa1a4800004940000 0x0343490000092800 0xf1ff80008ffe0078 0x77e3ff00011ffc00

def z884 : W := mkw 0xefb68000ed9c0002 0x93df6d0001db3800 0xffff80008fce0068 0x73ffff00011f9c00

def z885 : W := mkw 0xfdf77ede00000001 0xebfbeefdbc000000 0xffffffe700000000 0x23ffffffce000000

def z886 : W := mkw 0xedbe8000d5bc0002 0x93db7d0001ab7800 0x71ff80008ffe0078 0x76e3ff00011ffc00

def z887 : W := mkw 0x6fbe80003dbc0002 0x90df7d00007b7800 0xffff80007ffe0078 0x75ffff0000fffc00

def z888 : W := mkw 0x1041375b024367b0 0x0820826eb60486cf 0x0000771f0001e386 0x880000ee3e0003c7

def z889 : W := mkw 0xe9a4800004940000 0x83d3490000092800 0x71c780008ffe0078 0x76e38f00011ffc00

def z890 : W := mkw 0x30c5b61804962200 0x08618b6c30092c44 0x71c7f7188fffe3fe 0xfee38fee311fffc7

def z891 : W := mkw 0x02088121ffbfbfaa 0x1404110243ff7f7f 0x00000000ffffffff 0x8400000001ffffff

def z892 : W := mkw 0xda417fb8eb43fa94 0x2fb482ff71d687f5 0x8e007ff87001ff87 0x891c00fff0e003ff

def z893 : W := mkw 0x061b836b3e310da0 0x100c3706d67c621b 0x8e3f8fff7e011fc5 0xa91c7f1ffefc023f

def z894 : W := mkw 0x020881213ebd0da2 0x10041102427d7a1b 0x000000007e3f1fdd 0x8400000000fc7e3f

def z895 : W := mkw 0xefbe80003cb40000 0x93df7d0000796800 0xffff8000fffe0078 0x77ffff0001fffc00

def z896 : W := mkw 0xfdf77ede00022201 0xebfbeefdbc000444 0xffffffff0001e386 0xfbfffffffe0003c7

def z897 : W := mkw 0x22848000ed940000 0x0045090001db2800 0x71c78000fffe0078 0x76e38f0001fffc00

def z898 : W := mkw 0x81685815d02ab708 0x4702d0b02ba0556e 0x8ff87ffff03fff9f 0xff1ff0ffffe07fff

def z899 : W := mkw 0xf9e47c94c0cef219 0xeff3c8f929819de4 0x71c0700081cee02a 0x02e380e001039dc0

def z900 : W := mkw 0xefbec804fdbc900a 0xd7df7d9009fb7920 0xffff8000fffe0078 0x77ffff0001fffc00

def z901 : W := mkw 0xfdf77ede00022201 0xebfbeefdbc000444 0xffffffff800ee00a 0x7bffffffff001dc0

def z902 : W := mkw 0xefbec880fdbc0002 0xb3df7d9101fb7800 0xffff88e0fffe0078 0x77ffff11c1fffc00

def z903 : W := mkw 0x020881213e310da0 0x10041102427c621b 0x800008007e311fd5 0xcd00001000fc623f

def z904 : W := mkw 0x7e97a76a2fd548b2 0x98fd2f4ed45faa91 0x7e0787e00fc00060 0x20fc0f0fc01f8000

def z905 : W := mkw 0xee9e8000fdb40000 0x13dd3d0001fb6800 0xffff8000fffe0078 0x77ffff0001fffc00

def z906 : W := mkw 0xfdf77ede01840003 0xebfbeefdbc030800 0xffffffff01c00020 0x7bfffffffe038000

def z907 : W := mkw 0xfdb76ece00000001 0xebfb6edd9c000000 0xffff8fe700000000 0x73ffff1fce000000

def z908 : W := mkw 0xfdf77edec1000001 0xebfbeefdbd820000 0xffffffff81c00020 0x7bffffffff038000

def z909 : W := mkw 0x020881213e332fa0 0x10041102427c665f 0x00000000fe3fffdf 0x8400000001fc7fff

def z910 : W := mkw 0x041b824b143005a0 0x100837049628600b 0x8e3f8fff70311f95 0xfd1c7f1ffee0623f

def z911 : W := mkw 0xe9a48000c59c0002 0x83d34900018b3800 0x71c780008fce0068 0x22e38f00011f9c00

def z912 : W := mkw 0xcf3a48c7f928950b 0xf79e74918ff2512a 0x8e3808e770001c01 0x011c7011cee00038

def z913 : W := mkw 0xfdb76eca00000000 0xa3fb6edd94000000 0xffffffff00000000 0x7bfffffffe000000

def z914 : W := mkw 0x104137da02436291 0x2820826fb40486c5 0x000077f80001e386 0x880000eff00003c7

def z915 : W := mkw 0xfdf77ede00840001 0xebfbeefdbc010800 0xffffffff81ce0028 0x7bffffffff039c00

def z916 : W := mkw 0x2084800004940000 0x0041090000092800 0x71c7f0008fffe07e 0x7ee38fe0011fffc0

def z917 : W := mkw 0x061b836b3ef54db0 0x100c3706d67dea9b 0x8e3f8fff7ff11ff5 0xfd1c7f1ffeffe23f

def z918 : W := mkw 0x3084a50006d76290 0x0061094a000daec5 0x71c7f7008fffe3fe 0xfee38fee011fffc7

def z919 : W := mkw 0x7cd77ede00000001 0xe8f9aefdbc000000 0xfe3fffff00000000 0x79fc7ffffe000000

def z920 : W := mkw 0xfdf77ede00022201 0xebfbeefdbc000444 0xffffffff003e0398 0xfbfffffffe007c07

def z921 : W := mkw 0x6c97024a00000000 0x80d92e0494000000 0xfe3f8fff00000000 0x79fc7f1ffe000000

def z922 : W := mkw 0xc9685815d12ab708 0x4792d0b02ba2556e 0xf1f8781ff1ffffbf 0xdfe3f0f03fe3ffff

def z923 : W := mkw 0xefbe8000fdbc0002 0x93df7d0001fb7800 0xffff8800ffff1c7d 0x7fffff1001fffe38

def z924 : W := mkw 0xefb68000ed9c0002 0x93df6d0001db3800 0xffc78000ffce0068 0x67ff8f0001ff9c00

def z925 : W := mkw 0x02088121ffff6fb2 0x1004110243fffedf 0x00000000ffffffff 0x8400000001ffffff

def z926 : W := mkw 0x024891313e332fa0 0x10049122627c665f 0x01c07018fe3fffdf 0xde0380e031fc7fff

def z927 : W := mkw 0xfdf77edec1c6f215 0xeffbeefdbd838de4 0xffffffff81cee02a 0x7bffffffff039dc0

def z928 : W := mkw 0x061b036b3a210da0 0x100c3606d674421b 0x8e3f8fff70011f85 0xf91c7f1ffee0023f

def z929 : W := mkw 0x02088121fff7ffb4 0x1404110243ffefff 0x00000000ffffffff 0x8400000001ffffff

def z930 : W := mkw 0xfdf77edec00ab209 0xeffbeefdbd801564 0xffffffff803fe39e 0xffffffffff007fc7

def z931 : W := mkw 0x95737ede00000001 0x6b2ae6fdbc000000 0x8fffffff00000000 0x7b1ffffffe000000

def z932 : W := mkw 0xcd334ace00000001 0xe39a66959c000000 0x8e3f8fe700000000 0x211c7f1fce000000

def z933 : W := mkw 0x0413024a00000000 0x0008260494000000 0x0e3f87ff00000000 0x301c7f0ffe000000

def z934 : W := mkw 0x061b836b3e310da0 0x100c3706d67c621b 0x8fff8ffffe3f1fdd 0xff1fff1ffffc7e3f

def z935 : W := mkw 0xfdf77edec14af20d 0xeffbeefdbd8295e4 0xffffffff81cee02a 0x7bffffffff039dc0

def z936 : W := mkw 0x1041373902436fb0 0x0820826e720486df 0x000077180001ff87 0x880000ee300003ff

def z937 : W := mkw 0x061b026b38200d20 0x100c3604d670401a 0x8e3f8fff70311f95 0xfd1c7f1ffee0623f

def z938 : W := mkw 0xefbec8e6fdbc9807 0xf7df7d91cdfb7930 0xffff88e7fffe1c79 0x77ffff11cffffc38

def z939 : W := mkw 0xdc136ecac140d004 0x27b826dd958281a0 0xfe3fffff81c0e022 0x7bfc7fffff0381c0

def z940 : W := mkw 0x30c5b71806d76290 0x08618b6e300daec5 0x71c7f7008fffe3fe 0xa6e38fee011fffc7

def z941 : W := mkw 0x061b836b3e310da0 0x100c3706d67c621b 0x8e3ffffffe31ffd7 0xff1c7ffffffc63ff

def z942 : W := mkw 0x061b836b3e310da0 0x100c3706d67c621b 0x8e3f8fff7e301fd1 0xb11c7f1ffefc603f

def z943 : W := mkw 0x061a81213e310d00 0x100c3502427c621a 0x8e3f8fff7e311fd5 0xfd1c7f1ffefc623f

def z944 : W := mkw 0x6e9e80003db40002 0x90dd3d00007b6800 0xffff8000fffe0078 0x77ffff0001fffc00

def z945 : W := mkw 0x1041375a02436290 0x0820826eb40486c5 0x00007fff0001e386 0x880000fffe0003c7

def z946 : W := mkw 0x1041b71806536280 0x0020836e300ca6c5 0x71c7f7188fffe3fe 0xfee38fee311fffc7

def z947 : W := mkw 0xa1a48000c49c0000 0x0343490001893800 0x71c780008ffe0078 0x76e38f00011ffc00

def z948 : W := mkw 0x4c1302ca00000001 0xa098260594000000 0x8e3f8fff00000000 0x791c7f1ffe000000

def z949 : W := mkw 0xcf3a48a5f9289d0e 0xf79e74914bf2513a 0x8e3808e770001c01 0x011c7011cee00038

def z950 : W := mkw 0x020881213e714da0 0x10041102427ce29b 0x00000000fff1fff7 0x8400000001ffe3ff

def z951 : W := mkw 0xfdf7365a00000000 0x8bfbee6cb4000000 0xffffffff00000000 0x7bfffffffe000000

def z952 : W := mkw 0x25b6800004940000 0x804b6d0000092800 0x71ff80008ffe0078 0x76e3ff00011ffc00

def z953 : W := mkw 0xefbe8062fdbc0822 0x93df7d00c5fb7810 0xffff80e0fffe0078 0x77ffff01c1fffc00

def z954 : W := mkw 0xfdf77ede0040d005 0xeffbeefdbc0081a0 0xffffffff0000e002 0x7bfffffffe0001c0

def z955 : W := mkw 0xfdf77ede000a2209 0xebfbeefdbc001444 0xffffffff000e0008 0x7bfffffffe001c00

def z956 : W := mkw 0x061b836b3ebd0da2 0x100c3706d67d7a1b 0x8e3f8fff7e3f1fdd 0xfd1c7f1ffefc7e3f

def z957 : W := mkw 0xefbec867fdbc9d2a 0xd7df7d90cffb793a 0xffff88e7fffe1c79 0x77ffff11cffffc38

def z958 : W := mkw 0x8168581510222700 0x4302d0b02a20444e 0x81f8781ff03fff9f 0xdf03f0f03fe07fff

def z959 : W := mkw 0xfdb76ece00000001 0xebfb6edd9c000000 0xfe3fffe700000000 0x6bfc7fffce000000

def z960 : W := mkw 0x30c4b51006d76290 0x0861896a200daec5 0x71c7f0008fffe3fe 0xf6e38fe0011fffc7

def z961 : W := mkw 0x5a0025a02b414804 0x20b4004b40568290 0xfe007fe0ffc1fc67 0x6ffc00ffc1ff83f8

def z962 : W := mkw 0xedb7024ac18c0002 0x83db6e0495831800 0xffff8fff81ce0028 0x7bffff1fff039c00

def z963 : W := mkw 0xfdf77ede00000001 0xebfbeefdbc000000 0xffff8fff00000000 0x31ffff1ffe000000

def z964 : W := mkw 0x2497024a00000000 0x00492e0494000000 0xffff8fff00000000 0x7bffff1ffe000000

def z965 : W := mkw 0x10417f7f0243ffb8 0x4c2082fefe0487ff 0x00007fff0001ff87 0x880000fffe0003ff

def z966 : W := mkw 0x25ff925b14be27b2 0x984bff24b6297c4f 0x01ff801f003e0398 0x9003ff003e007c07

def z967 : W := mkw 0x12006da02a41d804 0x242400db405483b0 0xfe007fe0ffc1fc67 0x6ffc00ffc1ff83f8

def z968 : W := mkw 0x8208c921fe319da0 0x1704119243fc633b 0x80007800fe31ffd7 0xcf0000f001fc63ff

def z969 : W := mkw 0x020881213e33bfa8 0x14041102427c677f 0x000000007e31ffd7 0x8400000000fc63ff

def z970 : W := mkw 0x34d7365a00c66210 0x0869ae6cb4018cc4 0xffffffff81cee02a 0x7bffffffff039dc0

def z971 : W := mkw 0x141326ca00000001 0x2828264d94000000 0x8e3f8fff00000000 0x791c7f1ffe000000

def z972 : W := mkw 0x25ff925f14be27b8 0x584bff24be297c4f 0x01ff801f003e0398 0x9003ff003e007c07

def z973 : W := mkw 0x02088121ff7bffac 0x1404110243fef7ff 0x00000000ffffffff 0x8400000001ffffff

def z974 : W := mkw 0x21a48000049c0002 0x8043490000093800 0x71c780008ffe0078 0x76e38f00011ffc00

def z975 : W := mkw 0xedf7125e00000001 0xcbdbee24bc000000 0xffff8fff00000000 0x7bffff1ffe000000

def z976 : W := mkw 0x85334a4e00000000 0x430a66949c000000 0x8e3f8fff00000000 0x791c7f1ffe000000

def z977 : W := mkw 0xfdf77edec0009001 0xeffbeefdbd800120 0xffffffff70001c01 0x7bfffffffee00038

def z978 : W := mkw 0x25ff925f14b627b1 0xd84bff24be296c4f 0x01ff801f003e0398 0x9003ff003e007c07

def z979 : W := mkw 0x5a006da02b41d804 0x24b400db405683b0 0xfe007fe07fc1fc67 0x6dfc00ffc0ff83f8

def z980 : W := mkw 0xefbe8020fdbc9806 0x97df7d0041fb7930 0xffff8000fffe1c79 0x77ffff0001fffc38

def z981 : W := mkw 0xfdf77edec0cef219 0xeffbeefdbd819de4 0xffffffff81cee02a 0x7bffffffff039dc0

def z982 : W := mkw 0x1041373802436a90 0x0820826e700486d5 0x00007ff80001ff87 0x880000fff00003ff

def z983 : W := mkw 0xfdf77edec1ce6213 0xebfbeefdbd839cc4 0xffffffff81cee02a 0x7bffffffff039dc0

def z984 : W := mkw 0xefbe0000f9280000 0x83df7c0001f25000 0xffff8000fffe0078 0x77ffff0001fffc00

def z985 : W := mkw 0xa1acc805d4bc9508 0x474359900ba9792a 0xf1ff8807fffe1c79 0x77e3ff100ffffc38

def z986 : W := mkw 0xebac8000fdbc0000 0x03d7590001fb7800 0xffff8000fffe0078 0x77ffff0001fffc00

def z987 : W := mkw 0xa3ac8000fdbc0002 0x1347590001fb7800 0xf1ff8000fffe0078 0x77e3ff0001fffc00

def z988 : W := mkw 0xcf3a48e7f9289d0d 0xe79e7491cff2513a 0x8e3808e770001c01 0x011c7011cee00038

def z989 : W := mkw 0x25ff925f14be27aa 0xd04bff24be297c4f 0x01ff801f003e0398 0x9003ff003e007c07

def z990 : W := mkw 0xefbe8001fdbc0502 0x93df7d0003fb780a 0xffff8807fffe1c79 0x77ffff100ffffc38

def z991 : W := mkw 0x3085a70806d54080 0x00610b4e100daa81 0x71c7f7188fffe3fe 0xfee38fee311fffc7

def z992 : W := mkw 0x0533024e00000001 0xc00a66049c000000 0x8e3f8fff00000000 0x791c7f1ffe000000

def z993 : W := mkw 0x6a8480002d940000 0x00d50900005b2800 0x7fc780008ffe0078 0x76ff8f00011ffc00

def z994 : W := mkw 0x25ff925f14be270b 0xd84bff24be297c4e 0x01ff801f003e0398 0x9003ff003e007c07

def z995 : W := mkw 0x30c5b7da06d76291 0x28618b6fb40daec5 0x71c7f7f88fffe3fe 0xfee38feff11fffc7

def z996 : W := mkw 0x208c800014b40000 0x0041190000296800 0xf1ff8000fffe0078 0x77e3ff0001fffc00

def z997 : W := mkw 0xe8848000c5940000 0x03d10900018b2800 0x71c780008ffe0078 0x76e38f00011ffc00

def z998 : W := mkw 0x84134a4ac0009000 0x0708269495800120 0x8e3ffffff001fc07 0x7f1c7fffffe003f8

def z999 : W := mkw 0x061b824b3c300500 0x100c37049678600a 0x8e3f8fff7e311fd5 0xfd1c7f1ffefc623f

def z1000 : W := mkw 0x35f77ede00000001 0xe86beefdbc000000 0x8fffffff00000000 0x791ffffffe000000

def z1001 : W := mkw 0xee968000ed940002 0x93dd2d0001db2800 0xffc78000fffe0078 0x77ff8f0001fffc00

def z1002 : W := mkw 0x165b377b3a636fb0 0x182cb66ef674c6df 0x8e387fff7001ff87 0x891c70fffee003ff

def z1003 : W := mkw 0x30c5371802436200 0x08618a6e300486c4 0x71c7f7188fffe3fe 0xfee38fee311fffc7

def z1004 : W := mkw 0xfc976eca00000001 0xabf92edd94000000 0xfe3fffff00000000 0x7bfc7ffffe000000

def z1005 : W := mkw 0xefbe80a0fdbc0806 0xb3df7d0141fb7810 0xffff80e0fffe0078 0x77ffff01c1fffc00

def z1006 : W := mkw 0xfdf77ede00009001 0xeffbeefdbc000120 0xffffffff0001fc07 0x7bfffffffe0003f8

def z1007 : W := mkw 0x208c8000d4bc0000 0x0041190001a97800 0x71c78000fffe0078 0x76e38f0001fffc00

def z1008 : W := mkw 0xefbec8e3fdbc9d26 0xb7df7d91c7fb793a 0xffff88e7fffe1c79 0x77ffff11cffffc38

def z1009 : W := mkw 0xda006da02a414800 0x23b400db40548290 0xfe007fe0ffc1fc67 0x6ffc00ffc1ff83f8

def z1010 : W := mkw 0xefbe8043fdbc0522 0x93df7d0087fb780a 0xffff8007fffe0078 0x77ffff000ffffc00

def z1011 : W := mkw 0x1041377a02436ab0 0x0820826ef40486d5 0x000077f80001e386 0x880000eff00003c7

def z1012 : W := mkw 0x061b836b3e714da0 0x100c3706d67ce29b 0x8e3f8ffffff1fff7 0xfd1c7f1fffffe3ff

def z1013 : W := mkw 0xefbec8a5fdbc9d0e 0xf7df7d914bfb793a 0xffff88e7fffe1c79 0x77ffff11cffffc38

def z1014 : W := mkw 0x061b036b3a210d00 0x000c3606d674421a 0x8e3f8fff7e311fd5 0xfd1c7f1ffefc623f

def z1015 : W := mkw 0x25be800014bc0002 0x904b7d0000297800 0x71ff80000ffe0078 0x30e3ff00001ffc00

def z1016 : W := mkw 0x02088121ff390da2 0x1004110243fe721b 0x000000007e311fd5 0x8400000000fc623f

def z1017 : W := mkw 0xc9685815d02ab708 0x4792d0b02ba0556e 0xfff8781ff03fff9f 0xfffff0f03fe07fff

def z1018 : W := mkw 0xda08eda1ff71dda4 0x37b411db43fee3bb 0x70007000fff1fff7 0x86e000e001ffe3ff

def z1019 : W := mkw 0x041b036b12210da0 0x00083606d624421b 0x8e3f8fff70311f95 0xfd1c7f1ffee0623f

def z1020 : W := mkw 0xefbe8005fdbc050a 0xd3df7d000bfb780a 0xffff8007fffe0078 0x77ffff000ffffc00

def z1021 : W := mkw 0x02088121ff319da4 0x1404110243fe633b 0x000000007e311fd5 0x8400000000fc623f

def z1022 : W := mkw 0x1041371802436290 0x0820826e300486c5 0x0000071800000380 0x8000000e30000007

def z1023 : W := mkw 0x0413024a00000000 0x0008260494000000 0x8e3f8fff00310394 0xfd1c7f1ffe006207

def z1024 : W := mkw 0x84134a4a00000000 0x0308269494000000 0x8e3fffff00000000 0x7b1c7ffffe000000

def z1025 : W := mkw 0x2497024a00000001 0x88492e0494000000 0x8e3f8fff00000000 0x791c7f1ffe000000

def z1026 : W := mkw 0x30c5b71806d76290 0x08618b6e300daec5 0xf1ffff1f8fffe3fe 0xffe3fffe3f1fffc7

def z1027 : W := mkw 0xedbe800014bc0002 0x93db7d0000297800 0xffff80008ffe0078 0x77ffff00011ffc00

def z1028 : W := mkw 0x1041375e02436291 0x4820826ebc0486c5 0x0000771f0001e386 0x880000ee3e0003c7

def z1029 : W := mkw 0xda006da0eb41d804 0x27b400db41d683b0 0xfe007ff8fff1fff7 0xfffc00fff1ffe3ff

def z1030 : W := mkw 0x81605814c002b200 0x4702c0b029800564 0x81f8781ff03fff9f 0xdf03f0f03fe07fff

def z1031 : W := mkw 0xf9e47c94c14af20d 0xeff3c8f9298295e4 0x71c0700081cee02a 0x02e380e001039dc0

def z1032 : W := mkw 0xefbe8000fdbc0002 0x93df7d0001fb7800 0xffff8018ffff03fc 0xffffff0031fffe07

def z1033 : W := mkw 0xfcd77eda00000000 0x2bf9aefdb4000000 0xffffffff00000000 0x7bfffffffe000000

def z1034 : W := mkw 0xefbe8020fdbc0802 0x93df7d0041fb7810 0xffff88e0fffe1c79 0x77ffff11c1fffc38

def z1035 : W := mkw 0x04134ace00000001 0x600826959c000000 0x8e3f8fff00000000 0x791c7f1ffe000000

def z1036 : W := mkw 0x6fb680002d9c0002 0x90df6d00005b3800 0x7fc780000fce0068 0x20ff8f00001f9c00

def z1037 : W := mkw 0x0413024a00000000 0x0008260494000000 0x8e3f8fff70011c05 0x7d1c7f1ffee00238

def z1038 : W := mkw 0x34d77ede00000001 0x6869aefdbc000000 0xffffffff00000000 0x7bfffffffe000000

def z1039 : W := mkw 0x24d7125a00000000 0x0849ae24b4000000 0x8fff8fff00000000 0x791fff1ffe000000

def z1040 : W := mkw 0xefbec805fdbc950a 0xd7df7d900bfb792a 0xfffff807fffffc7f 0x7ffffff00ffffff8

def z1041 : W := mkw 0x90417f18c243f290 0x0f2082fe318487e5 0x80007f18f001ff87 0xcf0000fe31e003ff

def z1042 : W := mkw 0x12002520eb41d804 0x0424004a41d683b0 0xfe007fe0ffc1fc67 0x6ffc00ffc1ff83f8

def z1043 : W := mkw 0xdc537ede00000001 0x6bb8a6fdbc000000 0xfe3fffff00000000 0x7bfc7ffffe000000

def z1044 : W := mkw 0x249e800014b40000 0x10493d0000296800 0x71ff80008ffe0078 0x76e3ff00011ffc00

def z1045 : W := mkw 0xefbe8046fdbc0003 0xd3df7d008dfb7800 0xffff8007fffe0078 0x77ffff000ffffc00

def z1046 : W := mkw 0x8533024a00000000 0x030a660494000000 0x8fff8fff00000000 0x7b1fff1ffe000000

def z1047 : W := mkw 0xfdb76ece00000001 0xebfb6edd9c000000 0xfe3f8fff00000000 0x79fc7f1ffe000000

def z1048 : W := mkw 0xefbec805fdbc950a 0xd7df7d900bfb792a 0xffff881fffff1ffd 0xffffff103ffffe3f

def z1049 : W := mkw 0x0573125e00000000 0x400ae624bc000000 0x8fff8fff00000000 0x791fff1ffe000000

def z1050 : W := mkw 0x020983293e310d80 0x00041306527c621b 0x8e3f8fff7e311fd5 0xfd1c7f1ffefc623f

def z1051 : W := mkw 0x020881213eb50da0 0x10041102427d6a1b 0x00000000ffff1ffd 0x8400000001fffe3f

def z1052 : W := mkw 0x02088121feffffb8 0x1404110243fdffff 0x00000000ffffffff 0x8400000001ffffff

def z1053 : W := mkw 0x01681015d02ab708 0x4402d0202ba0556e 0x01f8701ff03fff9f 0xde03f0e03fe07fff

def z1054 : W := mkw 0x10417fff02436fb1 0x682082fffe0486df 0x00007fff0001ff87 0x880000fffe0003ff

def z1055 : W := mkw 0xefb60000e98c0002 0x83df6c0001d31800 0xffff8000ffce0068 0x77ffff0001ff9c00

def z1056 : W := mkw 0xcc13024a00000000 0x0398260494000000 0xfe3f8fff00000000 0x7bfc7f1ffe000000

def z1057 : W := mkw 0xebac8121ffbd0da2 0x93d7590243ff7a1b 0x71c00000ffff1ffd 0x86e3800001fffe3f

def z1058 : W := mkw 0x30c5b75a06d76290 0x08618b6eb40daec5 0x71c7ffff8fffe3fe 0xfee38fffff1fffc7

def z1059 : W := mkw 0xa5be8000d4bc0002 0x934b7d0001a97800 0xf1ff8000fffe0078 0x77e3ff0001fffc00

def z1060 : W := mkw 0xda006da0eb41d804 0x27b400db41d683b0 0x7e0077e0ffc1fc67 0x26fc00efc1ff83f8

def z1061 : W := mkw 0xfdf77ede00000001 0xebfbeefdbc000000 0xffffffff803e0018 0x7fffffffff007c00

def z1062 : W := mkw 0x1041371802436290 0x0820826e300486c5 0x000077188001e386 0xce0000ee310003c7

def z1063 : W := mkw 0x0613036b2a010da0 0x000c2606d654021b 0x8e3f8fff7e011fc5 0xfd1c7f1ffefc023f

def z1064 : W := mkw 0x27be80003cbc0002 0x904f7d0000797800 0xffff8000fffe0078 0x77ffff0001fffc00

def z1065 : W := mkw 0x20848000c59c0002 0x00410900018b3800 0x71c780008ffe0078 0x76e38f00011ffc00

def z1066 : W := mkw 0x0613836a2e110880 0x000c2706d45c2211 0x8e3f8fff7e311fd5 0xfd1c7f1ffefc623f

def z1067 : W := mkw 0xfdf77ede00c66211 0xebfbeefdbc018cc4 0xffffffff81ffe3be 0xffffffffff03ffc7

def z1068 : W := mkw 0xefbe8000fdbc0002 0x93df7d0001fb7800 0xffff8fe0fffe0078 0x7fffff1fc1fffc00

def z1069 : W := mkw 0x81685815d02ab708 0x4702d0b02ba0556e 0x01f8701ff03fff9f 0x9603f0e03fe07fff

def z1070 : W := mkw 0x7df736de00000001 0xe8fbee6dbc000000 0x7ffff7ff00000000 0x7affffeffe000000

def z1071 : W := mkw 0xcf3a48e3f9289d26 0xb79e7491c7f2513a 0x8e3808e770001c01 0x011c7011cee00038

def z1072 : W := mkw 0x208c800014bc0002 0x1041190000297800 0x71c780008ffe0078 0x76e38f00011ffc00

def z1073 : W := mkw 0x02088121fe390da0 0x1004110243fc721b 0x00000000fe3f1fdd 0x8400000001fc7e3f

def z1074 : W := mkw 0xfdf77edec140d005 0xeffbeefdbd8281a0 0xfffffffff1c1fc27 0x7fffffffffe383f8

def z1075 : W := mkw 0x0413024a00000000 0x0008260494000000 0x8e3f8fe700000000 0x211c7f1fce000000

def z1076 : W := mkw 0x14136eca00000000 0x202826dd94000000 0x8e3fffff00000000 0x791c7ffffe000000

def z1077 : W := mkw 0xda006c80e9009000 0x27b400d901d20120 0xfe007fe0ffc1fc67 0x6ffc00ffc1ff83f8

def z1078 : W := mkw 0xc9685895d02ab709 0xe792d0b12ba0556e 0x81f8781ff03fff9f 0xdf03f0f03fe07fff

def z1079 : W := mkw 0xfdf77edec18eb20b 0xeffbeefdbd831d64 0xffffffff81cee02a 0x7bffffffff039dc0

def z1080 : W := mkw 0x020881213fb50da2 0x10041102427f6a1b 0x000000007ff11ff5 0x8400000000ffe23f

def z1081 : W := mkw 0xefbec800fdbc9002 0x97df7d9001fb7920 0xfffff000fffee07a 0x77ffffe001fffdc0

def z1082 : W := mkw 0xefbe80c2fdbc0003 0xb3df7d0185fb7800 0xffff80e0fffe0078 0x77ffff01c1fffc00

def z1083 : W := mkw 0xefbe8000fdbc0002 0x93df7d0001fb7800 0xffff80007ffe0078 0x31ffff0000fffc00

def z1084 : W := mkw 0x10417fbd0243ff9c 0x6c2082ff7a0487ff 0x00007fff0001ff87 0x880000fffe0003ff

def z1085 : W := mkw 0x81681011d02a2700 0x0302d02023a0544e 0x81f8781ff03fff9f 0xdf03f0f03fe07fff

def z1086 : W := mkw 0xf9e47c94c1c6f215 0xeff3c8f929838de4 0x71c0700081cee02a 0x02e380e001039dc0

def z1087 : W := mkw 0x7e97a7ea2fd54895 0xa8fd2f4fd45faa91 0x7e0787e00fc00060 0x20fc0f0fc01f8000

def z1088 : W := mkw 0x10417f9802436290 0x282082ff300486c5 0x00007ff80001e386 0x880000fff00003c7

def z1089 : W := mkw 0x7cd736da00000001 0xa8f9ae6db4000000 0xffffffff00000000 0x7bfffffffe000000

def z1090 : W := mkw 0x6e9e8000fdbc0002 0x90dd3d0001fb7800 0x7fc78000fffe0078 0x76ff8f0001fffc00

def z1091 : W := mkw 0xefbec8c7fdbc950b 0xf7df7d918ffb792a 0xffff88e7fffe1c79 0x77ffff11cffffc38

def z1092 : W := mkw 0xdb206da0eb49d804 0x27b640db41d693b0 0xffc07fe0ffcffc6f 0x6fff80ffc1ff9ff8

def z1093 : W := mkw 0xc9685895d02ab708 0x6792d0b12ba0556e 0x8ff878fff03fff9f 0xdf1ff0f1ffe07fff

def z1094 : W := mkw 0x30c5b61804d66290 0x08618b6c3009acc5 0x71c7f0188ffee3fa 0xf6e38fe0311ffdc7

def z1095 : W := mkw 0x020881213eb72fb0 0x10041102427d6e5f 0x000000007e3f1fdd 0x8400000000fc7e3f

def z1096 : W := mkw 0x6e9680002d940002 0x90dd2d00005b2800 0x7fc780008fce0068 0x22ff8f00011f9c00

def z1097 : W := mkw 0x0453125a00000000 0x0008a624b4000000 0x8fffffff00000000 0x7b1ffffffe000000

def z1098 : W := mkw 0x041b834b16310580 0x00083706962c620b 0x8e3f8fff7e311fd5 0xfd1c7f1ffefc623f

def z1099 : W := mkw 0x10417f1c0243f298 0x4c2082fe380487e5 0x000077180001e386 0x880000ee300003c7

def z1100 : W := mkw 0x10417f180243f290 0x0c2082fe300487e5 0x00007f180001ff87 0x880000fe300003ff

def z1101 : W := mkw 0x020881213e71dda4 0x14041102427ce3bb 0x000000007e31ffd7 0x8400000000fc63ff

def z1102 : W := mkw 0xeba48000ed9c0002 0x83d7490001db3800 0xffc78000fffe0078 0x77ff8f0001fffc00

def z1103 : W := mkw 0xcf3a48e7f9289d2c 0x779e7491cff2513a 0x8e3808e770001c01 0x011c7011cee00038

def z1104 : W := mkw 0x7e97a7ea2fd548a6 0xb0fd2f4fd45faa91 0x7e0787e00fc00060 0x20fc0f0fc01f8000

def z1105 : W := mkw 0x01685815d02ab708 0x4402d0b02ba0556e 0x01f8781ff03fff9f 0x9c03f0f03fe07fff

def z1106 : W := mkw 0xfdf77ede00000001 0xebfbeefdbc000000 0xffffffff70011c05 0x7ffffffffee00238

def z1107 : W := mkw 0x81284801d0289500 0x0702509003a0512a 0x81f8781ff03fff9f 0xdf03f0f03fe07fff

def z1108 : W := mkw 0x91697f1dd26bf798 0x4f22d2fe3ba4d7ef 0x80387f1f7001ff87 0x890070fe3ee003ff

def z1109 : W := mkw 0xefb680002d940002 0x93df6d00005b2800 0xffff80008ffe0078 0x77ffff00011ffc00

def z1110 : W := mkw 0xe9ac8000d5bc0002 0x83d3590001ab7800 0xf1ff8000fffe0078 0x77e3ff0001fffc00

def z1111 : W := mkw 0xd8006d80c241d000 0x27b000db018483a0 0xfe007fe0ffc1fc67 0x6ffc00ffc1ff83f8

def z1112 : W := mkw 0xca004920eb019800 0x0794009241d60330 0xfe007fe0ffc1fc67 0x6ffc00ffc1ff83f8

def z1113 : W := mkw 0x6fbe8000fdbc0002 0x90df7d0001fb7800 0x7fff8000fffe0078 0x34ffff0001fffc00

def z1114 : W := mkw 0xfdf77edec0009001 0xeffbeefdbd800120 0xffffffff8000e002 0x7bffffffff0001c0

def z1115 : W := mkw 0xfdf77edec1009005 0xeffbeefdbd820120 0xffffffff00000000 0x7bfffffffe000000

def z1116 : W := mkw 0xefbec800fdbc0002 0x93df7d9001fb7800 0xfffff800fffe0078 0x7ffffff001fffc00

def z1117 : W := mkw 0xefbe80003dbc0002 0x93df7d00007b7800 0xffff80000ffe0078 0x73ffff00001ffc00

def z1118 : W := mkw 0x25ff925f14be2799 0xc84bff24be297c4f 0x01ff801f003e0398 0x9003ff003e007c07

def z1119 : W := mkw 0xedb6c8c604940001 0xe3db6d918c092800 0xffff88e78ffe0078 0x77ffff11cf1ffc00

def z1120 : W := mkw 0x10417ffb0243ffb4 0x2c2082fff60487ff 0x00007fff0001ff87 0x880000fffe0003ff

def z1121 : W := mkw 0xedf75ade00000001 0xebdbeeb5bc000000 0x8fff8fff00000000 0x791fff1ffe000000

def z1122 : W := mkw 0x02088121fffddda6 0x1404110243fffbbb 0x00000000ffffffff 0x8400000001ffffff

def z1123 : W := mkw 0xea8c8000fdbc0002 0x13d5190001fb7800 0xffc78000fffe0078 0x77ff8f0001fffc00

def z1124 : W := mkw 0x7db726ce00000001 0xe8fb6e4d9c000000 0x7e3f87e700000000 0x20fc7f0fce000000

def z1125 : W := mkw 0xa0848000c4940000 0x0341090001892800 0xf1c78000fffe0078 0x77e38f0001fffc00

def z1126 : W := mkw 0x20c4911006d76290 0x00418922200daec5 0x71c7f0188fffe3fe 0xfee38fe0311fffc7

def z1127 : W := mkw 0x6c96800004940000 0x80d92d0000092800 0x7fc780008ffe0078 0x76ff8f00011ffc00

def z1128 : W := mkw 0x1041371802436290 0x0820826e300486c5 0x000077000000e002 0x000000ee000001c0

def z1129 : W := mkw 0x104137b802436a94 0x2820826f700486d5 0x000077f80001e386 0x880000eff00003c7

def z1130 : W := mkw 0xefbec8a0fdbc9806 0xb7df7d9141fb7930 0xfffff8e0fffffc7f 0x7ffffff1c1fffff8

def z1131 : W := mkw 0x10417fff0243ffac 0x642082fffe0487ff 0x00007fff0001ff87 0x880000fffe0003ff

def z1132 : W := mkw 0x10417f980243f294 0x2c2082ff300487e5 0x000077180001e386 0x880000ee300003c7

def z1133 : W := mkw 0xefbe8000fdbc0002 0x93df7d0001fb7800 0xfffff000ffffe07e 0x7fffffe001ffffc0

def z1134 : W := mkw 0x7e97a7ea2ed548b1 0xb8fd2f4fd45daa91 0x7e0787e00fc00060 0x20fc0f0fc01f8000

def z1135 : W := mkw 0x2084800004940000 0x0041090000092800 0x71c780008fce0068 0x22e38f00011f9c00

def z1136 : W := mkw 0xf9e47c94c1cef21c 0x6ff3c8f929839de4 0x71c0700081cee02a 0x02e380e001039dc0

def z1137 : W := mkw 0xfdf77edec002b201 0xeffbeefdbd800564 0xfffffffff03fff9f 0xffffffffffe07fff

def z1138 : W := mkw 0x27be8000fdbc0002 0x904f7d0001fb7800 0x71ff8000fffe0078 0x76e3ff0001fffc00

def z1139 : W := mkw 0x30c4b51006d76200 0x0061896a200daec4 0x71c7f7188fffe3fe 0xfee38fee311fffc7

def z1140 : W := mkw 0x10417fff0243ff0d 0x6c2082fffe0487fe 0x00007fff0001ff87 0x880000fffe0003ff

def z1141 : W := mkw 0x104137380243fa94 0x0c20826e700487f5 0x000077180001ff87 0x880000ee300003ff

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkA : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z1,z2,z3,z4,z5,z6]),(0,[z7,z8,z1,z9,z3,z4,z5]),(0,[z7,z1,z9,z3,z10,z4,z5]),(1,[z1,z11,z12,z9,z3,z6]),(0,[z1,z9,z13,z3,z4,z5,z6])],[(0,[z14,z1,z15,z9,z3,z4,z6]),(0,[z1,z9,z16,z3,z4,z5,z6]),(0,[z1,z17,z18,z9,z3,z4,z6]),(0,[z1,z18,z9,z19,z3,z4,z6])],[(0,[z1,z9,z3,z20,z4,z5,z6]),(0,[z21,z1,z9,z3,z4,z5,z6])],[(0,[z22,z1,z9,z3,z4,z5,z6]),(0,[z7,z1,z9,z3,z4,z23,z5]),(0,[z24,z1,z9,z3,z4,z5,z6]),(0,[z1,z9,z3,z4,z5,z6,z25])],[(0,[z26,z1,z9,z3,z4,z5,z6]),(0,[z1,z9,z3,z27,z4,z5,z6]),(0,[z28,z9,z3,z4,z5,z6,z29]),(0,[z1,z9,z3,z30,z4,z5,z6]),(0,[z1,z9,z3,z4,z5,z6,z31]),(0,[z32,z1,z9,z3,z4,z5,z6]),(0,[z1,z18,z9,z33,z3,z4,z6]),(0,[z34,z1,z9,z3,z4,z5,z6])],[(0,[z28,z35,z1,z9,z3,z4,z5]),(0,[z1,z9,z3,z4,z5,z36,z6]),(0,[z1,z9,z3,z37,z4,z5,z6]),(0,[z1,z11,z18,z9,z3,z4,z6]),(0,[z1,z9,z3,z4,z38,z5,z6]),(0,[z1,z39,z9,z3,z4,z5,z6])],[(0,[z1,z15,z9,z3,z4,z40,z6]),(0,[z41,z28,z1,z9,z3,z4,z5]),(0,[z1,z42,z9,z3,z4,z5,z6]),(0,[z1,z18,z12,z9,z3,z4,z6]),(0,[z43,z1,z9,z3,z4,z5,z6])],[(0,[z1,z44,z9,z3,z4,z5,z6]),(0,[z1,z18,z9,z3,z4,z45,z6]),(0,[z1,z9,z3,z4,z46,z5,z6]),(0,[z1,z18,z9,z3,z47,z4,z6]),(0,[z1,z9,z48,z3,z4,z5,z6])]],
   [[(0,[z49,z1,z9,z3,z4,z5,z6]),(0,[z1,z50,z9,z3,z4,z5,z6])],[(0,[z1,z51,z9,z3,z4,z5,z6]),(0,[z28,z1,z9,z3,z4,z52,z5]),(0,[z53,z7,z1,z9,z3,z4,z5])],[(1,[z1,z9,z3,z4,z5,z54]),(0,[z1,z9,z55,z3,z4,z5,z6])],[(0,[z8,z1,z18,z9,z3,z4,z6]),(0,[z1,z56,z9,z3,z4,z40,z5]),(0,[z28,z1,z9,z3,z4,z5,z57]),(0,[z28,z1,z9,z3,z4,z5,z29]),(0,[z58,z1,z9,z3,z4,z5,z6]),(0,[z1,z59,z9,z3,z5,z60,z6]),(0,[z1,z9,z61,z3,z4,z5,z6]),(0,[z1,z9,z3,z4,z5,z6,z62]),(0,[z1,z9,z3,z4,z5,z6,z63])],[(0,[z1,z9,z3,z4,z5,z64,z6]),(0,[z65,z28,z1,z9,z3,z4,z5]),(0,[z1,z9,z3,z4,z5,z6,z66]),(0,[z1,z67,z9,z3,z4,z5,z6]),(0,[z1,z9,z68,z4,z5,z6,z69])],[(0,[z1,z9,z3,z4,z70,z5,z6]),(0,[z28,z1,z9,z3,z4,z5,z60]),(0,[z1,z9,z71,z72,z3,z4,z6]),(0,[z9,z3,z4,z5,z73,z6,z69]),(0,[z1,z74,z9,z3,z4,z5,z6]),(0,[z1,z9,z3,z10,z4,z5,z6]),(0,[z1,z9,z75,z3,z4,z5,z6])],[(0,[z0,z1,z9,z3,z4,z76,z6]),(0,[z77,z1,z9,z3,z4,z78,z6]),(1,[z28,z9,z79,z3,z4,z5]),(0,[z1,z9,z80,z3,z4,z5,z6])],[(0,[z1,z18,z3,z81,z4,z5,z6]),(0,[z82,z1,z9,z3,z4,z5,z83]),(0,[z84,z1,z9,z3,z4,z5,z6])]],
   [[(1,[z1,z85,z86,z4,z5,z6])],[(0,[z7,z1,z9,z19,z3,z4,z5]),(1,[z1,z9,z87,z3,z4,z6]),(0,[z1,z18,z9,z3,z4,z60,z6]),(0,[z1,z15,z88,z9,z3,z4,z6])],[(0,[z77,z1,z18,z9,z3,z4,z6]),(0,[z1,z9,z3,z4,z5,z89,z6]),(0,[z1,z18,z9,z3,z90,z4,z6]),(0,[z7,z1,z9,z3,z91,z4,z5]),(0,[z1,z9,z3,z4,z5,z6,z92])],[(0,[z1,z9,z93,z3,z4,z5,z6]),(0,[z94,z1,z9,z3,z4,z5,z6]),(0,[z1,z95,z9,z3,z4,z5,z6]),(0,[z1,z18,z85,z9,z3,z4,z6]),(0,[z1,z9,z3,z96,z4,z5,z6]),(0,[z1,z9,z3,z4,z5,z97,z6])],[(0,[z98,z1,z15,z9,z3,z4,z6]),(0,[z99,z1,z9,z3,z4,z5,z6])],[(0,[z7,z28,z9,z3,z4,z5,z6]),(0,[z1,z15,z9,z100,z3,z4,z6]),(0,[z101,z1,z9,z3,z4,z5,z6]),(0,[z1,z9,z3,z4,z52,z5,z102])],[(0,[z103,z1,z9,z3,z4,z5,z6]),(0,[z1,z15,z9,z104,z3,z4,z6]),(0,[z7,z1,z12,z9,z3,z4,z5]),(0,[z1,z9,z3,z105,z4,z5,z6]),(0,[z1,z15,z9,z3,z4,z6,z83]),(1,[z1,z9,z71,z3,z4,z6]),(0,[z1,z106,z9,z3,z4,z5,z6])],[(0,[z1,z107,z9,z3,z4,z5,z6]),(0,[z28,z1,z59,z9,z3,z4,z5]),(0,[z108,z1,z9,z3,z4,z5,z6])]],
   [[(0,[z1,z9,z3,z109,z4,z5,z6]),(0,[z1,z9,z3,z4,z110,z5,z6]),(0,[z7,z1,z9,z111,z3,z4,z5]),(0,[z7,z1,z9,z3,z4,z5,z112]),(0,[z1,z9,z3,z4,z5,z113,z6]),(0,[z1,z15,z9,z3,z4,z6,z114]),(0,[z1,z9,z115,z3,z4,z5,z6])],[(1,[z1,z9,z3,z4,z116,z6]),(0,[z1,z9,z3,z117,z4,z5,z6]),(0,[z1,z9,z118,z3,z4,z5,z6])],[(0,[z65,z7,z1,z9,z3,z4,z5]),(0,[z1,z9,z3,z4,z5,z6,z119]),(0,[z1,z120,z9,z3,z4,z5,z6]),(0,[z1,z18,z9,z79,z3,z4,z6]),(0,[z1,z9,z3,z4,z5,z6,z121]),(0,[z7,z1,z9,z3,z122,z4,z5])],[(1,[z1,z9,z3,z4,z5,z6]),(0,[z1,z9,z3,z4,z5,z6,z123]),(0,[z77,z1,z9,z124,z4,z5,z6]),(0,[z77,z9,z3,z4,z5,z57,z6]),(0,[z125,z1,z9,z3,z4,z5,z6]),(0,[z1,z9,z126,z3,z4,z5,z6]),(0,[z1,z9,z3,z4,z127,z5,z6]),(0,[z128,z1,z9,z3,z4,z5,z6])],[(1,[z14,z9,z3,z4,z40,z6]),(0,[z129,z28,z1,z9,z3,z4,z5]),(0,[z1,z9,z3,z4,z130,z5,z6]),(0,[z129,z1,z9,z3,z4,z5,z131])],[(0,[z1,z132,z9,z104,z3,z5,z6]),(0,[z28,z1,z9,z68,z3,z4,z5]),(0,[z133,z28,z1,z9,z3,z4,z5]),(1,[z7,z9,z3,z4,z5,z57]),(0,[z134,z1,z18,z9,z3,z4,z6]),(0,[z1,z9,z87,z3,z4,z5,z6]),(0,[z1,z18,z9,z3,z4,z6,z69]),(0,[z1,z9,z3,z135,z4,z5,z6])],[(0,[z134,z35,z1,z9,z4,z5,z6]),(0,[z136,z1,z18,z9,z3,z4,z6]),(0,[z1,z9,z3,z4,z137,z5,z6]),(0,[z1,z9,z138,z3,z4,z5,z6]),(0,[z1,z9,z3,z4,z5,z139,z6])],[(0,[z28,z1,z15,z9,z3,z4,z6]),(0,[z7,z1,z140,z9,z3,z4,z5]),(0,[z141,z1,z9,z3,z4,z5,z6]),(0,[z142,z1,z9,z3,z4,z5,z6]),(0,[z1,z9,z3,z4,z143,z5,z6]),(0,[z1,z9,z3,z4,z5,z6,z144])]],
   [[(0,[z1,z9,z3,z4,z4,z5,z6]),(0,[z28,z1,z145,z9,z3,z4,z5]),(0,[z1,z9,z3,z146,z4,z5,z6]),(0,[z1,z18,z9,z3,z81,z4,z6]),(0,[z1,z18,z9,z3,z4,z6,z112]),(0,[z1,z9,z147,z3,z122,z4,z5])],[(0,[z148,z1,z9,z3,z4,z5,z6]),(0,[z1,z9,z3,z149,z4,z5,z6]),(0,[z1,z9,z3,z4,z150,z23,z5]),(0,[z1,z9,z100,z3,z4,z40,z6]),(1,[z1,z9,z68,z4,z5,z69])],[(0,[z1,z9,z151,z3,z4,z5,z6]),(0,[z1,z9,z3,z4,z5,z6,z152]),(0,[z153,z1,z9,z3,z4,z5,z6]),(0,[z1,z9,z154,z3,z4,z5,z6])],[(0,[z1,z9,z3,z4,z5,z155,z6]),(0,[z1,z9,z3,z4,z156,z5,z6]),(0,[z1,z157,z9,z3,z4,z5,z6]),(0,[z158,z1,z9,z3,z4,z5,z102])],[(0,[z14,z8,z9,z3,z4,z5,z6]),(0,[z1,z9,z3,z4,z159,z5,z6]),(0,[z1,z85,z9,z3,z4,z5,z6]),(0,[z1,z160,z9,z3,z4,z5,z6]),(0,[z1,z161,z9,z3,z4,z5,z6]),(0,[z1,z9,z68,z3,z4,z5,z6]),(0,[z1,z9,z3,z4,z5,z162,z6]),(0,[z163,z1,z9,z3,z4,z5,z6]),(0,[z1,z9,z3,z164,z4,z5,z6]),(0,[z1,z9,z3,z4,z52,z6,z102])],[(0,[z1,z3,z146,z4,z5,z60,z6]),(0,[z1,z9,z3,z81,z4,z5,z6]),(1,[z1,z9,z3,z4,z165,z6]),(0,[z1,z9,z166,z3,z4,z5,z6]),(0,[z1,z11,z12,z9,z3,z4,z6]),(0,[z1,z167,z9,z3,z4,z5,z6])],[(0,[z168,z1,z9,z3,z4,z5,z6]),(0,[z7,z1,z9,z3,z4,z5,z6]),(0,[z158,z1,z18,z9,z3,z4,z6]),(0,[z1,z9,z169,z3,z4,z5,z6])],[(1,[z77,z9,z124,z4,z5,z6]),(0,[z170,z1,z9,z3,z4,z5,z6]),(0,[z1,z85,z86,z3,z4,z5,z6]),(0,[z1,z9,z171,z3,z4,z5,z6]),(0,[z1,z9,z3,z4,z5,z6,z172]),(0,[z1,z9,z3,z4,z5,z6,z173]),(0,[z1,z9,z3,z4,z5,z6,z174])]],
   [[(0,[z175,z1,z9,z3,z4,z5,z6]),(0,[z7,z1,z9,z3,z4,z5,z176]),(0,[z1,z9,z3,z4,z5,z176,z6]),(0,[z177,z1,z9,z3,z4,z5,z6])],[(0,[z14,z1,z18,z9,z3,z4,z6]),(0,[z28,z1,z9,z3,z4,z40,z5]),(0,[z178,z7,z1,z9,z3,z4,z5]),(0,[z179,z1,z15,z9,z3,z4,z6])],[(0,[z1,z9,z3,z4,z5,z6,z180]),(0,[z7,z1,z9,z79,z3,z4,z5]),(0,[z1,z9,z3,z4,z181,z5,z6]),(0,[z129,z7,z1,z9,z3,z4,z5]),(0,[z1,z9,z3,z182,z4,z5,z6]),(0,[z1,z9,z3,z4,z5,z183,z6]),(1,[z1,z184,z3,z4,z5,z6])],[(0,[z1,z9,z3,z4,z5,z6,z29]),(0,[z7,z1,z9,z3,z30,z4,z5]),(0,[z133,z7,z1,z9,z3,z4,z5]),(0,[z1,z185,z3,z4,z5,z60,z6]),(0,[z1,z18,z186,z9,z3,z4,z6]),(0,[z187,z1,z9,z3,z4,z5,z6])],[(0,[z8,z1,z9,z3,z4,z45,z6]),(1,[z1,z15,z86,z3,z4,z6]),(0,[z1,z9,z147,z3,z4,z5,z6]),(0,[z1,z9,z3,z4,z5,z69,z131])],[(0,[z65,z1,z104,z3,z4,z5,z6]),(0,[z7,z28,z1,z9,z3,z4,z5]),(0,[z1,z9,z188,z3,z4,z5,z6]),(0,[z1,z9,z189,z3,z4,z5,z6]),(0,[z1,z9,z3,z190,z4,z5,z6])],[(0,[z170,z28,z1,z9,z3,z4,z5]),(0,[z1,z191,z9,z3,z4,z5,z6]),(0,[z1,z15,z9,z72,z3,z4,z6])],[(1,[z1,z107,z9,z3,z5,z6]),(0,[z1,z9,z3,z4,z5,z192,z6]),(1,[z1,z9,z3,z4,z159,z5]),(0,[z1,z9,z3,z4,z193,z5,z6]),(0,[z1,z9,z194,z4,z5,z176,z6]),(0,[z1,z9,z3,z4,z195,z5,z6]),(1,[z133,z1,z9,z147,z4,z5]),(0,[z196,z1,z9,z3,z4,z5,z6])]],
   [[(0,[z197,z28,z1,z9,z3,z4,z5]),(0,[z7,z1,z9,z3,z81,z4,z5]),(0,[z1,z15,z9,z3,z198,z4,z6]),(0,[z1,z9,z3,z4,z5,z6,z199]),(0,[z1,z18,z9,z194,z3,z4,z6]),(0,[z1,z88,z9,z3,z122,z4,z5]),(0,[z200,z1,z9,z3,z4,z5,z6])],[(0,[z201,z1,z9,z3,z4,z5,z6]),(0,[z1,z9,z3,z4,z5,z6,z202]),(0,[z1,z15,z9,z3,z124,z4,z6]),(0,[z1,z15,z3,z4,z5,z6,z114])],[(0,[z1,z203,z9,z3,z4,z5,z6]),(1,[z1,z157,z9,z3,z4,z6]),(0,[z1,z59,z9,z3,z146,z5,z6]),(0,[z1,z9,z3,z204,z4,z5,z6]),(0,[z1,z205,z9,z3,z4,z5,z6])],[(0,[z1,z206,z9,z3,z4,z5,z6]),(0,[z28,z207,z1,z9,z3,z4,z5]),(0,[z1,z208,z9,z3,z4,z5,z6])],[(0,[z1,z9,z3,z124,z4,z5,z6])],[(1,[z177,z9,z3,z4,z5,z6]),(0,[z1,z11,z9,z3,z91,z5,z6]),(0,[z1,z145,z9,z3,z4,z52,z5])],[(0,[z209,z1,z9,z3,z4,z5,z6]),(0,[z1,z9,z3,z4,z210,z5,z6]),(0,[z1,z9,z3,z4,z5,z45,z6]),(0,[z211,z7,z1,z9,z3,z4,z5]),(0,[z1,z86,z3,z198,z4,z5,z6]),(1,[z1,z185,z3,z5,z60,z6]),(0,[z1,z9,z3,z4,z212,z5,z6])],[(1,[z1,z132,z9,z3,z5,z6]),(0,[z207,z1,z9,z3,z23,z5,z6]),(0,[z1,z18,z9,z86,z3,z4,z6]),(0,[z1,z15,z9,z3,z10,z4,z6]),(0,[z213,z1,z9,z3,z4,z5,z6]),(0,[z53,z1,z9,z3,z4,z5,z6])]],
   [[(0,[z1,z214,z9,z3,z4,z5,z6]),(0,[z1,z215,z9,z3,z4,z5,z6]),(0,[z1,z216,z9,z3,z4,z5,z6])],[(0,[z1,z9,z3,z217,z4,z5,z6]),(0,[z1,z9,z3,z4,z5,z218,z6]),(0,[z1,z11,z12,z9,z3,z5,z6])],[(0,[z1,z9,z3,z4,z5,z6,z219]),(0,[z1,z15,z9,z3,z4,z23,z6]),(0,[z220,z1,z9,z3,z4,z5,z6]),(0,[z1,z18,z9,z3,z4,z221,z6])],[(0,[z1,z9,z222,z3,z4,z5,z6]),(0,[z1,z15,z9,z3,z4,z223,z6]),(0,[z1,z9,z224,z3,z4,z5,z6])],[(0,[z225,z1,z9,z3,z4,z5,z6]),(0,[z1,z88,z9,z3,z4,z5,z6]),(0,[z82,z1,z88,z3,z4,z5,z6]),(0,[z1,z226,z9,z3,z4,z5,z6])],[(0,[z1,z9,z3,z4,z40,z5,z6]),(0,[z1,z9,z86,z3,z4,z227,z6]),(0,[z1,z9,z3,z4,z5,z228,z6]),(0,[z1,z9,z3,z229,z4,z5,z6])],[(1,[z230,z1,z9,z3,z4,z5]),(0,[z53,z28,z1,z9,z3,z4,z5]),(0,[z1,z9,z3,z231,z4,z5,z6]),(0,[z7,z1,z1,z9,z3,z4,z5]),(0,[z232,z1,z18,z9,z3,z4,z6]),(0,[z1,z9,z3,z4,z5,z6,z233]),(0,[z1,z9,z3,z234,z4,z5,z6]),(0,[z1,z9,z3,z4,z235,z5,z6]),(0,[z1,z11,z9,z3,z4,z5,z6]),(1,[z1,z9,z3,z10,z5,z131]),(1,[z129,z1,z167,z9,z3,z5])],[(1,[z1,z9,z3,z236,z4,z5]),(1,[z8,z9,z3,z4,z45,z6]),(0,[z1,z18,z9,z9,z3,z4,z6]),(0,[z1,z11,z9,z3,z4,z6,z112])]],
   [[(0,[z237,z1,z9,z3,z4,z5,z6]),(0,[z1,z9,z3,z238,z4,z5,z6]),(0,[z7,z1,z9,z194,z3,z4,z5]),(0,[z1,z9,z3,z4,z5,z60,z6]),(0,[z1,z15,z9,z3,z4,z176,z6])],[(0,[z7,z1,z9,z3,z4,z5,z83]),(0,[z1,z3,z239,z4,z5,z176,z6])],[(0,[z1,z9,z3,z4,z240,z5,z6]),(0,[z1,z241,z9,z3,z4,z5,z6]),(0,[z242,z1,z9,z3,z4,z5,z6]),(0,[z1,z9,z243,z3,z4,z5,z6]),(0,[z1,z9,z3,z4,z159,z5,z45]),(0,[z28,z1,z9,z3,z146,z4,z5]),(0,[z244,z1,z9,z3,z4,z5,z6])],[(1,[z77,z28,z9,z3,z4,z5]),(0,[z1,z245,z9,z3,z4,z5,z6]),(0,[z1,z15,z9,z3,z4,z6,z29]),(0,[z7,z1,z9,z3,z4,z5,z114]),(0,[z1,z9,z3,z4,z246,z5,z6]),(0,[z1,z247,z9,z3,z4,z5,z6]),(0,[z1,z248,z9,z3,z4,z5,z6]),(0,[z1,z9,z3,z4,z5,z249,z6]),(0,[z1,z250,z9,z3,z4,z5,z6])],[(0,[z28,z9,z79,z3,z4,z5,z6]),(0,[z1,z9,z3,z4,z150,z5,z6]),(0,[z8,z1,z9,z3,z4,z5,z6]),(0,[z7,z1,z9,z3,z4,z5,z45]),(0,[z28,z1,z9,z3,z4,z5,z102]),(0,[z251,z1,z18,z9,z3,z4,z6])],[(0,[z1,z9,z3,z252,z4,z5,z6]),(1,[z1,z9,z3,z4,z76,z6]),(0,[z253,z1,z9,z3,z4,z5,z6]),(0,[z1,z9,z194,z3,z4,z176,z6])],[(0,[z254,z1,z9,z3,z4,z5,z6]),(1,[z1,z9,z255,z3,z4,z5]),(0,[z134,z1,z3,z81,z4,z5,z6]),(0,[z1,z9,z3,z4,z5,z6,z256]),(0,[z1,z9,z3,z4,z5,z6,z257]),(0,[z1,z9,z3,z258,z4,z5,z6])],[(0,[z259,z1,z9,z3,z4,z5,z6]),(0,[z28,z1,z18,z9,z3,z4,z6]),(0,[z7,z1,z9,z86,z3,z4,z5]),(0,[z1,z9,z3,z4,z260,z5,z6]),(0,[z1,z9,z147,z3,z4,z5,z83]),(0,[z177,z9,z3,z4,z5,z6,z69]),(0,[z261,z1,z9,z3,z4,z5,z6]),(0,[z1,z9,z262,z3,z4,z5,z6])]],
   [[(0,[z65,z1,z9,z3,z4,z5,z6]),(0,[z1,z9,z3,z263,z124,z4,z5]),(0,[z1,z264,z9,z3,z4,z5,z6]),(0,[z1,z18,z9,z3,z4,z57,z6]),(0,[z1,z15,z15,z9,z3,z4,z6]),(0,[z1,z15,z9,z19,z3,z4,z6]),(0,[z1,z9,z265,z3,z4,z5,z6]),(0,[z1,z266,z9,z3,z4,z5,z6])],[(0,[z1,z9,z3,z37,z198,z4,z6]),(0,[z1,z9,z3,z4,z5,z6,z267]),(0,[z1,z268,z9,z3,z4,z5,z6]),(0,[z1,z9,z3,z269,z4,z5,z6]),(0,[z1,z9,z3,z4,z5,z6,z270]),(0,[z1,z15,z9,z3,z91,z4,z6]),(0,[z1,z9,z3,z4,z176,z6,z112]),(0,[z271,z1,z9,z3,z4,z5,z6])],[(0,[z14,z1,z9,z3,z4,z45,z6]),(0,[z1,z9,z3,z4,z5,z272,z6]),(0,[z1,z9,z3,z4,z273,z5,z6]),(1,[z1,z59,z3,z146,z5,z6]),(0,[z1,z9,z3,z4,z274,z5,z6])],[(0,[z28,z1,z2,z9,z3,z4,z5]),(0,[z275,z1,z9,z3,z4,z5,z6]),(0,[z1,z9,z276,z3,z4,z5,z6]),(0,[z1,z277,z9,z3,z4,z5,z6]),(0,[z1,z185,z59,z3,z4,z5,z6]),(0,[z1,z9,z278,z3,z4,z5,z6]),(0,[z279,z1,z9,z3,z4,z5,z6]),(0,[z1,z145,z15,z9,z3,z4,z6])],[(1,[z1,z9,z3,z4,z5,z280]),(0,[z1,z9,z3,z4,z5,z6,z69]),(0,[z1,z9,z3,z281,z4,z5,z6])],[(0,[z1,z18,z167,z9,z3,z4,z6]),(0,[z282,z1,z9,z3,z4,z5,z6])],[(1,[z1,z283,z9,z3,z4,z6]),(0,[z1,z9,z284,z3,z4,z5,z6]),(0,[z1,z9,z3,z4,z5,z285,z6]),(0,[z1,z9,z286,z3,z4,z5,z6]),(0,[z1,z9,z3,z287,z4,z5,z6])],[(0,[z207,z1,z9,z3,z4,z5,z6]),(0,[z28,z1,z9,z3,z288,z4,z5]),(0,[z289,z7,z1,z9,z3,z4,z5]),(0,[z1,z18,z9,z147,z3,z4,z6]),(0,[z1,z290,z9,z3,z4,z5,z6]),(0,[z133,z1,z9,z147,z3,z4,z5])]],
   [[(0,[z291,z1,z9,z3,z4,z5,z6]),(0,[z1,z59,z3,z146,z4,z5,z6]),(0,[z82,z1,z15,z9,z3,z4,z6])],[(0,[z1,z15,z9,z3,z122,z4,z6]),(0,[z292,z1,z9,z3,z4,z5,z6]),(0,[z1,z293,z9,z3,z4,z5,z6]),(0,[z1,z9,z3,z10,z5,z6,z131]),(0,[z1,z9,z3,z4,z52,z5,z6])],[(1,[z28,z9,z3,z4,z5,z29]),(0,[z1,z9,z3,z4,z294,z5,z6]),(0,[z1,z15,z9,z3,z295,z4,z6]),(0,[z1,z9,z3,z296,z4,z5,z6]),(0,[z1,z9,z3,z4,z297,z5,z6]),(0,[z1,z9,z3,z298,z4,z5,z6])],[(0,[z1,z2,z9,z3,z4,z5,z180]),(0,[z28,z1,z9,z3,z4,z299,z5]),(0,[z28,z1,z9,z3,z198,z4,z5])],[(0,[z300,z1,z9,z3,z4,z5,z6]),(1,[z136,z9,z3,z23,z5,z6]),(0,[z7,z1,z9,z3,z301,z4,z5]),(0,[z251,z1,z9,z3,z223,z5,z6]),(0,[z1,z9,z3,z4,z302,z5,z6])],[(0,[z303,z1,z9,z3,z4,z5,z6]),(0,[z1,z9,z304,z3,z4,z5,z6])],[(0,[z1,z305,z9,z3,z4,z5,z6]),(0,[z306,z1,z9,z3,z4,z5,z6]),(1,[z1,z9,z3,z4,z150,z5]),(0,[z1,z9,z3,z4,z5,z6,z307]),(0,[z207,z1,z9,z3,z90,z5,z6])],[(0,[z178,z1,z9,z3,z4,z5,z6]),(0,[z1,z9,z3,z4,z5,z6,z308]),(0,[z309,z1,z9,z3,z4,z5,z6]),(0,[z1,z9,z310,z3,z4,z5,z6]),(0,[z1,z9,z3,z4,z5,z6,z311]),(0,[z312,z1,z9,z3,z4,z5,z6]),(0,[z313,z1,z18,z9,z3,z4,z6]),(0,[z1,z88,z9,z3,z4,z5,z83]),(0,[z129,z1,z167,z9,z3,z5,z6])]],
   [[(1,[z1,z9,z3,z4,z78,z6]),(0,[z1,z314,z9,z3,z4,z5,z6]),(0,[z1,z9,z3,z315,z4,z5,z6]),(0,[z1,z15,z9,z3,z4,z60,z6]),(0,[z129,z1,z9,z3,z4,z5,z6])],[(0,[z1,z316,z9,z3,z4,z5,z6]),(0,[z1,z9,z3,z4,z5,z6,z317]),(0,[z133,z1,z9,z3,z4,z5,z6])],[(0,[z1,z318,z9,z3,z4,z5,z6]),(0,[z28,z8,z1,z9,z3,z4,z5]),(0,[z28,z1,z9,z3,z10,z4,z5]),(0,[z1,z9,z3,z4,z5,z319,z6]),(0,[z1,z9,z3,z320,z4,z5,z6])],[(0,[z35,z1,z9,z3,z4,z5,z6]),(0,[z321,z7,z1,z9,z3,z4,z5]),(0,[z41,z1,z15,z9,z3,z4,z6]),(0,[z322,z1,z9,z3,z4,z5,z6])],[(0,[z1,z9,z323,z3,z4,z5,z6]),(0,[z1,z9,z3,z4,z5,z6,z324]),(0,[z1,z18,z9,z3,z4,z52,z6]),(0,[z325,z1,z9,z3,z4,z5,z6]),(0,[z1,z9,z3,z326,z4,z5,z6]),(0,[z1,z9,z3,z327,z4,z5,z6]),(0,[z1,z12,z9,z3,z91,z4,z6])],[(0,[z1,z206,z9,z104,z3,z4,z6]),(0,[z328,z1,z9,z3,z4,z5,z6]),(0,[z306,z28,z1,z9,z3,z4,z5]),(0,[z134,z28,z1,z9,z3,z4,z5]),(0,[z7,z1,z167,z9,z3,z4,z5]),(0,[z1,z329,z9,z3,z4,z5,z6]),(0,[z1,z9,z72,z3,z4,z5,z6]),(0,[z1,z9,z3,z4,z5,z330,z6]),(0,[z1,z9,z3,z4,z331,z5,z6])],[(0,[z136,z28,z1,z9,z3,z4,z5]),(0,[z8,z1,z9,z3,z4,z40,z6]),(0,[z28,z1,z9,z3,z4,z223,z5]),(0,[z1,z9,z332,z3,z4,z5,z6]),(0,[z21,z1,z15,z9,z3,z4,z6]),(0,[z1,z333,z18,z9,z3,z4,z6]),(0,[z1,z334,z9,z3,z4,z6,z83]),(0,[z1,z167,z9,z147,z3,z4,z5])],[(0,[z1,z9,z3,z335,z4,z5,z6]),(0,[z1,z336,z9,z3,z4,z5,z6]),(0,[z337,z28,z1,z9,z3,z4,z5]),(0,[z7,z1,z9,z338,z3,z4,z5]),(0,[z7,z1,z9,z147,z3,z4,z5])]],
   [[(0,[z77,z7,z1,z9,z3,z4,z5]),(0,[z1,z9,z3,z4,z5,z339,z6]),(0,[z1,z9,z3,z340,z4,z5,z6])],[(0,[z1,z9,z3,z4,z5,z6,z341]),(0,[z1,z9,z3,z47,z4,z5,z6]),(0,[z1,z9,z3,z4,z5,z342,z6])],[(0,[z343,z1,z9,z3,z4,z5,z6]),(1,[z1,z9,z3,z4,z5,z180]),(0,[z344,z1,z9,z3,z4,z5,z6]),(0,[z1,z42,z15,z9,z3,z4,z6]),(0,[z1,z18,z9,z3,z4,z5,z6]),(0,[z1,z9,z3,z4,z5,z345,z6])],[(0,[z1,z9,z3,z346,z4,z5,z6]),(0,[z1,z347,z9,z3,z4,z5,z6]),(0,[z1,z185,z9,z3,z4,z5,z6]),(0,[z1,z9,z3,z4,z348,z5,z6]),(0,[z1,z349,z9,z3,z4,z5,z6]),(0,[z1,z350,z9,z3,z4,z5,z6])],[(0,[z65,z1,z2,z3,z4,z5,z6]),(0,[z211,z1,z9,z3,z4,z5,z6]),(0,[z28,z1,z11,z9,z3,z4,z5]),(0,[z1,z15,z9,z3,z4,z6,z69]),(0,[z1,z9,z3,z4,z5,z6,z131]),(0,[z1,z9,z3,z4,z5,z6,z102])],[(0,[z1,z9,z351,z3,z4,z5,z6]),(0,[z7,z1,z9,z3,z90,z4,z5])],[(0,[z158,z28,z1,z9,z3,z4,z5]),(0,[z7,z1,z85,z9,z3,z4,z5]),(0,[z1,z9,z3,z4,z5,z352,z6]),(1,[z1,z9,z3,z4,z353,z6]),(0,[z1,z9,z3,z354,z4,z5,z6]),(0,[z1,z9,z3,z355,z4,z5,z6])],[(0,[z1,z9,z255,z3,z4,z5,z6]),(0,[z1,z9,z3,z356,z4,z5,z6]),(0,[z1,z9,z72,z3,z4,z165,z6]),(0,[z1,z9,z3,z357,z4,z5,z6])]],
   [[(0,[z0,z1,z18,z9,z3,z4,z6]),(0,[z1,z358,z9,z3,z4,z5,z6]),(0,[z7,z35,z1,z9,z3,z4,z5]),(0,[z1,z9,z359,z3,z4,z5,z6]),(0,[z7,z1,z9,z3,z4,z246,z5]),(0,[z1,z9,z3,z4,z5,z360,z6]),(0,[z1,z9,z3,z361,z4,z5,z6])],[(0,[z14,z28,z1,z9,z3,z4,z5]),(0,[z1,z9,z3,z4,z5,z362,z6]),(0,[z1,z363,z9,z3,z4,z5,z6]),(0,[z1,z167,z9,z3,z5,z6,z131])],[(1,[z1,z206,z9,z3,z4,z6]),(0,[z1,z9,z364,z3,z4,z5,z6]),(0,[z1,z18,z59,z9,z3,z4,z6]),(0,[z365,z1,z9,z3,z4,z5,z6]),(0,[z1,z9,z72,z4,z223,z5,z6]),(0,[z1,z366,z9,z3,z4,z5,z6]),(0,[z1,z9,z3,z91,z5,z6,z112])],[(0,[z1,z9,z79,z3,z4,z5,z6]),(0,[z1,z9,z3,z367,z4,z5,z6]),(0,[z28,z1,z15,z9,z3,z4,z5]),(0,[z134,z7,z1,z9,z3,z4,z5]),(0,[z1,z12,z9,z100,z3,z4,z6])],[(0,[z1,z9,z368,z3,z4,z5,z6]),(0,[z197,z1,z9,z3,z4,z5,z6]),(0,[z136,z7,z1,z9,z3,z4,z5]),(0,[z28,z1,z9,z3,z91,z4,z5]),(0,[z1,z9,z369,z3,z4,z5,z6]),(0,[z7,z1,z9,z3,z4,z52,z5]),(0,[z1,z370,z9,z3,z4,z5,z6])],[(0,[z1,z9,z3,z4,z5,z371,z6]),(0,[z134,z1,z85,z3,z4,z5,z6]),(0,[z1,z9,z3,z4,z353,z60,z6]),(0,[z1,z9,z3,z372,z4,z5,z6])],[(0,[z373,z1,z9,z3,z4,z5,z6]),(0,[z1,z9,z3,z374,z4,z5,z6]),(0,[z7,z1,z9,z3,z4,z5,z57]),(0,[z1,z85,z9,z198,z4,z5,z6]),(0,[z1,z375,z9,z3,z4,z5,z6])],[(1,[z125,z1,z9,z3,z4,z5]),(0,[z28,z1,z9,z3,z4,z5,z69]),(0,[z1,z9,z3,z4,z5,z376,z6])]],
   [[(0,[z1,z18,z9,z68,z3,z4,z6])],[(0,[z377,z1,z9,z3,z4,z5,z6]),(0,[z1,z378,z9,z3,z4,z5,z6]),(0,[z1,z12,z9,z3,z5,z6,z112]),(0,[z1,z9,z3,z4,z379,z5,z6])],[(0,[z1,z9,z3,z4,z5,z6,z380]),(0,[z1,z9,z3,z4,z45,z176,z6]),(0,[z28,z1,z9,z3,z4,z5,z112]),(0,[z134,z1,z9,z3,z4,z5,z381]),(0,[z133,z1,z15,z9,z3,z4,z6]),(0,[z1,z9,z3,z4,z5,z6,z382])],[(0,[z1,z9,z3,z383,z4,z5,z6]),(0,[z1,z18,z145,z9,z3,z4,z6]),(0,[z251,z1,z9,z19,z3,z5,z6])],[(0,[z1,z9,z3,z263,z4,z5,z6]),(0,[z384,z1,z9,z3,z4,z5,z6]),(0,[z1,z9,z111,z3,z4,z5,z6]),(0,[z158,z7,z1,z9,z3,z4,z5]),(0,[z1,z9,z3,z4,z5,z385,z6]),(0,[z386,z1,z9,z3,z4,z5,z6]),(0,[z1,z387,z9,z3,z4,z5,z6]),(0,[z1,z9,z388,z3,z4,z5,z6]),(0,[z1,z9,z3,z4,z274,z6,z83]),(0,[z1,z9,z389,z3,z4,z5,z6]),(0,[z1,z9,z3,z4,z5,z390,z6]),(0,[z1,z391,z9,z3,z4,z5,z6])],[(0,[z392,z1,z9,z3,z4,z5,z6]),(0,[z1,z9,z3,z4,z5,z6,z393]),(0,[z136,z9,z3,z4,z23,z5,z6]),(0,[z394,z1,z9,z3,z4,z5,z6]),(0,[z395,z1,z18,z9,z3,z4,z6]),(0,[z1,z396,z9,z3,z4,z5,z6])],[(0,[z1,z120,z15,z9,z3,z4,z6])],[(0,[z14,z7,z1,z9,z3,z4,z5]),(0,[z1,z9,z3,z4,z5,z57,z6]),(0,[z28,z1,z88,z9,z3,z4,z5]),(1,[z1,z15,z9,z3,z4,z6]),(0,[z1,z15,z9,z194,z3,z4,z6]),(0,[z1,z334,z9,z3,z4,z5,z6]),(0,[z1,z9,z397,z3,z4,z5,z6]),(0,[z1,z9,z398,z3,z4,z5,z6]),(0,[z1,z9,z3,z4,z399,z5,z6])]],
   [[(0,[z1,z9,z9,z3,z4,z5,z6]),(0,[z1,z9,z3,z400,z4,z5,z6]),(0,[z401,z1,z9,z3,z4,z5,z6]),(0,[z82,z1,z18,z9,z3,z4,z6]),(0,[z1,z9,z3,z4,z5,z6,z402]),(0,[z82,z1,z3,z122,z4,z5,z6]),(0,[z1,z403,z9,z3,z4,z5,z6]),(0,[z1,z184,z3,z4,z5,z176,z6])],[(0,[z404,z1,z9,z3,z4,z5,z6]),(0,[z405,z1,z9,z3,z4,z5,z6]),(0,[z406,z1,z9,z3,z4,z5,z6])],[(0,[z1,z9,z407,z3,z4,z5,z6]),(1,[z207,z9,z3,z90,z5,z6]),(0,[z1,z9,z3,z90,z4,z5,z54]),(0,[z1,z408,z9,z3,z90,z4,z5]),(0,[z7,z1,z59,z9,z3,z4,z5]),(0,[z409,z1,z9,z3,z4,z5,z6]),(0,[z1,z15,z9,z3,z4,z212,z6])],[(1,[z1,z9,z3,z4,z410,z6]),(0,[z28,z1,z245,z9,z3,z4,z5]),(0,[z28,z1,z9,z100,z3,z4,z5]),(0,[z1,z9,z86,z3,z4,z5,z6]),(0,[z1,z9,z3,z411,z4,z5,z6])],[(0,[z28,z1,z9,z104,z3,z4,z5]),(0,[z412,z1,z9,z104,z3,z4,z5]),(0,[z230,z1,z9,z3,z4,z23,z5]),(0,[z1,z18,z9,z3,z4,z40,z6]),(0,[z1,z15,z9,z3,z4,z6,z131]),(0,[z1,z15,z9,z3,z4,z6,z102])],[(0,[z77,z28,z9,z3,z4,z5,z6]),(0,[z1,z9,z413,z3,z4,z5,z6]),(0,[z289,z1,z9,z3,z4,z5,z6]),(0,[z1,z17,z9,z3,z4,z5,z6])],[(0,[z207,z1,z185,z9,z3,z5,z6]),(0,[z1,z408,z9,z3,z4,z5,z6]),(0,[z414,z1,z9,z3,z4,z5,z6]),(0,[z1,z15,z9,z86,z3,z4,z6]),(1,[z1,z88,z3,z4,z5,z83]),(0,[z1,z9,z3,z415,z4,z5,z6]),(0,[z1,z9,z3,z4,z5,z73,z6]),(0,[z1,z416,z9,z3,z4,z5,z6])],[(0,[z1,z9,z3,z417,z4,z5,z6]),(0,[z418,z1,z9,z3,z4,z5,z6]),(1,[z1,z9,z3,z4,z5,z31]),(0,[z1,z88,z3,z4,z5,z6,z83]),(0,[z1,z145,z9,z3,z4,z6,z102])]],
   [[(0,[z1,z283,z9,z3,z4,z5,z6]),(0,[z0,z2,z9,z3,z4,z5,z6]),(1,[z1,z9,z72,z223,z5,z6]),(0,[z1,z9,z3,z419,z4,z5,z6])],[(0,[z1,z9,z3,z4,z5,z420,z6]),(0,[z1,z9,z421,z3,z4,z5,z6])],[(0,[z136,z1,z9,z3,z23,z5,z6]),(0,[z28,z1,z9,z3,z4,z5,z176]),(0,[z7,z1,z15,z9,z3,z4,z6]),(0,[z1,z9,z3,z422,z4,z5,z6]),(1,[z1,z423,z9,z3,z4,z6]),(0,[z1,z9,z3,z4,z221,z5,z6]),(0,[z1,z9,z3,z4,z424,z5,z6]),(0,[z1,z425,z9,z3,z4,z5,z6])],[(0,[z7,z1,z145,z9,z3,z4,z5]),(0,[z426,z1,z9,z3,z4,z5,z6]),(0,[z1,z9,z427,z3,z4,z5,z6]),(0,[z1,z185,z9,z3,z5,z60,z6]),(0,[z1,z9,z3,z4,z5,z428,z6]),(1,[z1,z15,z3,z4,z6,z114]),(0,[z41,z1,z18,z9,z3,z4,z6])],[(0,[z251,z28,z1,z9,z3,z4,z5])],[(0,[z1,z429,z9,z3,z4,z5,z6])],[(0,[z1,z9,z3,z430,z4,z5,z6])],[(0,[z1,z9,z431,z3,z4,z5,z6]),(0,[z1,z9,z432,z3,z4,z5,z6]),(0,[z28,z28,z1,z9,z3,z4,z5]),(0,[z28,z1,z9,z3,z4,z5,z131]),(1,[z1,z18,z15,z3,z4,z6]),(0,[z1,z18,z88,z9,z3,z4,z6]),(0,[z1,z9,z3,z433,z4,z5,z6])]],
   [[(1,[z0,z2,z3,z4,z5,z6]),(0,[z1,z9,z3,z4,z5,z434,z6]),(0,[z1,z85,z9,z86,z4,z5,z6]),(0,[z1,z9,z71,z3,z4,z5,z6]),(0,[z1,z9,z100,z4,z5,z176,z6])],[(0,[z2,z9,z104,z3,z4,z5,z6]),(0,[z321,z1,z9,z3,z4,z5,z6]),(0,[z1,z9,z3,z4,z5,z6,z435])],[(0,[z1,z9,z3,z436,z4,z5,z6]),(0,[z1,z437,z9,z3,z4,z5,z6])],[(0,[z1,z9,z3,z90,z4,z5,z6])],[(1,[z35,z9,z79,z4,z5,z6]),(0,[z7,z1,z9,z3,z4,z40,z5]),(0,[z1,z18,z9,z3,z4,z6,z83]),(0,[z1,z9,z3,z438,z4,z5,z6]),(0,[z1,z9,z439,z3,z4,z5,z6]),(0,[z1,z9,z3,z4,z5,z6,z440])],[(0,[z7,z1,z185,z9,z3,z4,z5]),(0,[z201,z1,z15,z9,z3,z4,z6]),(1,[z1,z9,z3,z91,z6,z112])],[(0,[z441,z1,z9,z3,z4,z5,z6]),(0,[z77,z1,z9,z3,z4,z5,z6]),(0,[z28,z1,z9,z369,z3,z4,z5]),(0,[z1,z9,z3,z4,z5,z442,z6]),(0,[z1,z18,z9,z3,z4,z6,z114]),(0,[z1,z9,z3,z4,z5,z6,z443]),(0,[z1,z9,z3,z444,z4,z5,z6])],[(0,[z7,z0,z1,z9,z3,z4,z5]),(0,[z1,z9,z3,z4,z5,z6,z54]),(0,[z1,z9,z3,z445,z4,z5,z6]),(0,[z129,z1,z167,z9,z3,z4,z5]),(0,[z1,z446,z9,z3,z4,z5,z6])]],
   [[(0,[z1,z15,z9,z286,z3,z4,z6]),(0,[z1,z15,z12,z9,z3,z4,z6]),(0,[z1,z9,z3,z4,z5,z447,z6]),(0,[z1,z9,z3,z448,z4,z5,z6])],[(0,[z1,z9,z3,z4,z5,z5,z6]),(0,[z1,z15,z9,z3,z4,z45,z6]),(0,[z1,z9,z3,z4,z5,z83,z69]),(0,[z251,z1,z9,z72,z4,z5,z6]),(0,[z449,z1,z9,z3,z4,z5,z6])],[(0,[z251,z7,z1,z9,z3,z4,z5]),(0,[z450,z1,z9,z3,z4,z5,z6]),(0,[z451,z1,z9,z3,z4,z5,z6]),(0,[z1,z9,z3,z4,z5,z6,z452]),(0,[z1,z9,z100,z194,z3,z4,z6]),(0,[z453,z1,z9,z3,z4,z5,z6]),(0,[z133,z1,z9,z147,z4,z5,z6]),(0,[z1,z454,z9,z3,z4,z5,z6]),(0,[z1,z9,z3,z4,z5,z6,z112])],[(0,[z28,z1,z18,z9,z3,z4,z5]),(0,[z53,z1,z15,z9,z3,z4,z6]),(0,[z1,z9,z3,z4,z5,z6,z455]),(0,[z1,z9,z456,z3,z4,z5,z6]),(0,[z457,z1,z9,z3,z4,z5,z6]),(0,[z1,z458,z9,z3,z4,z5,z6])],[(0,[z28,z1,z9,z72,z3,z4,z5]),(0,[z1,z216,z15,z9,z3,z4,z6]),(0,[z1,z15,z167,z9,z3,z4,z6]),(0,[z1,z9,z3,z4,z5,z6,z459]),(0,[z53,z1,z9,z194,z4,z5,z6])],[(0,[z77,z28,z1,z9,z3,z4,z5]),(0,[z460,z1,z9,z3,z4,z5,z6]),(0,[z1,z9,z461,z3,z4,z5,z6]),(0,[z1,z423,z9,z3,z4,z5,z6]),(0,[z1,z18,z9,z3,z146,z4,z6]),(0,[z1,z9,z3,z4,z5,z462,z6]),(0,[z463,z1,z9,z3,z4,z5,z6])],[(0,[z7,z207,z1,z9,z3,z4,z5]),(0,[z1,z9,z3,z4,z5,z227,z6]),(0,[z1,z15,z9,z147,z3,z4,z6]),(0,[z1,z12,z9,z3,z4,z176,z6]),(0,[z1,z9,z3,z4,z464,z5,z6]),(1,[z1,z9,z3,z4,z52,z102])],[(0,[z1,z465,z9,z3,z4,z5,z6]),(0,[z28,z1,z9,z3,z124,z4,z5]),(0,[z1,z466,z9,z3,z4,z5,z6]),(0,[z1,z9,z3,z4,z5,z467,z6]),(0,[z1,z9,z3,z468,z4,z5,z6]),(0,[z1,z469,z9,z3,z4,z5,z6])]],
   [[(0,[z1,z107,z9,z104,z3,z5,z6]),(0,[z1,z9,z470,z3,z4,z5,z6]),(0,[z28,z1,z9,z3,z4,z5,z471]),(0,[z1,z9,z3,z472,z4,z5,z6])],[(0,[z65,z0,z9,z3,z4,z5,z6]),(0,[z134,z1,z9,z3,z4,z5,z6]),(0,[z1,z186,z9,z3,z4,z5,z6]),(0,[z473,z1,z9,z3,z4,z5,z6])],[(0,[z1,z9,z3,z236,z4,z5,z6]),(1,[z1,z9,z3,z263,z4,z5]),(0,[z136,z1,z9,z3,z4,z5,z6]),(0,[z1,z11,z15,z9,z3,z4,z6]),(0,[z103,z1,z18,z9,z3,z4,z6])],[(1,[z65,z104,z3,z4,z5,z6]),(0,[z35,z1,z85,z9,z4,z5,z6]),(0,[z337,z1,z9,z3,z4,z5,z6]),(0,[z1,z15,z9,z3,z4,z428,z6]),(0,[z1,z9,z3,z4,z5,z165,z6])],[(0,[z1,z132,z9,z3,z4,z5,z6]),(0,[z474,z1,z9,z3,z4,z5,z6]),(0,[z1,z9,z79,z3,z4,z5,z280]),(0,[z1,z15,z9,z3,z90,z4,z6]),(0,[z1,z475,z9,z3,z4,z5,z6]),(1,[z1,z3,z239,z4,z5,z6]),(0,[z1,z9,z3,z4,z5,z476,z6]),(0,[z158,z1,z9,z3,z4,z52,z6])],[(0,[z1,z9,z3,z477,z4,z5,z6]),(0,[z1,z9,z3,z478,z4,z5,z6]),(1,[z1,z9,z3,z4,z5,z152]),(0,[z1,z15,z85,z9,z3,z4,z6])],[(0,[z1,z18,z2,z9,z3,z4,z6]),(0,[z1,z18,z15,z3,z4,z5,z6]),(0,[z479,z1,z9,z3,z4,z5,z6]),(0,[z1,z9,z480,z3,z4,z5,z6])],[(0,[z1,z9,z3,z4,z5,z6,z481]),(0,[z230,z1,z9,z3,z4,z5,z6]),(1,[z1,z18,z9,z3,z4,z6]),(0,[z1,z9,z3,z482,z4,z5,z6])]],
   [[(0,[z1,z9,z104,z3,z4,z5,z6]),(0,[z28,z1,z9,z3,z4,z23,z5]),(0,[z8,z1,z15,z9,z3,z4,z6]),(0,[z1,z9,z3,z4,z5,z6,z6]),(0,[z483,z7,z1,z9,z3,z4,z5]),(0,[z134,z1,z9,z198,z4,z5,z6]),(0,[z484,z1,z9,z3,z4,z5,z6]),(1,[z82,z1,z3,z122,z4,z5]),(0,[z1,z9,z485,z3,z4,z5,z6])],[(0,[z0,z1,z9,z3,z4,z5,z6]),(0,[z136,z1,z9,z3,z90,z5,z6]),(0,[z1,z9,z3,z4,z5,z486,z6]),(0,[z1,z9,z3,z487,z4,z5,z6])],[(0,[z35,z1,z9,z79,z4,z5,z6]),(0,[z1,z9,z3,z4,z299,z5,z6]),(0,[z1,z9,z3,z4,z5,z471,z6]),(0,[z1,z9,z19,z72,z3,z5,z6]),(0,[z488,z1,z9,z3,z4,z5,z6]),(0,[z489,z1,z9,z3,z4,z5,z6]),(0,[z158,z1,z9,z3,z4,z5,z6])],[(0,[z1,z9,z3,z4,z490,z5,z6]),(0,[z1,z491,z9,z3,z4,z5,z6]),(0,[z492,z1,z9,z3,z4,z5,z6]),(0,[z53,z1,z9,z100,z3,z4,z6]),(0,[z493,z1,z9,z3,z4,z5,z6])],[(0,[z65,z1,z15,z9,z3,z4,z6]),(0,[z1,z15,z9,z79,z3,z4,z6]),(0,[z1,z9,z3,z4,z494,z5,z6]),(0,[z1,z9,z495,z3,z4,z5,z6]),(0,[z1,z9,z3,z4,z5,z496,z6]),(0,[z1,z9,z3,z497,z4,z5,z6]),(0,[z1,z15,z9,z3,z4,z6,z270]),(0,[z1,z9,z498,z3,z4,z5,z6]),(0,[z499,z1,z9,z3,z4,z5,z6])],[(0,[z1,z9,z500,z104,z3,z4,z5]),(0,[z14,z1,z9,z3,z4,z5,z6]),(1,[z1,z56,z9,z3,z4,z5]),(0,[z1,z56,z9,z3,z4,z5,z6]),(1,[z28,z1,z15,z9,z3,z4]),(0,[z7,z1,z9,z3,z146,z4,z5])],[(0,[z1,z9,z338,z3,z4,z5,z6]),(0,[z1,z18,z9,z3,z198,z4,z6]),(0,[z153,z1,z18,z9,z3,z4,z6])],[(0,[z1,z9,z3,z3,z4,z5,z6]),(0,[z501,z1,z9,z3,z4,z5,z6])]],
   [[(0,[z1,z9,z502,z3,z4,z5,z6]),(0,[z1,z9,z3,z295,z4,z5,z6]),(0,[z1,z9,z3,z122,z4,z5,z69])],[(0,[z1,z9,z3,z503,z4,z5,z6]),(0,[z504,z1,z9,z3,z4,z5,z6]),(0,[z505,z1,z9,z3,z4,z5,z6])],[(0,[z1,z506,z9,z3,z4,z5,z6]),(0,[z1,z9,z3,z4,z5,z507,z6]),(0,[z7,z1,z18,z9,z3,z4,z6]),(0,[z1,z185,z9,z3,z146,z5,z6]),(0,[z1,z15,z9,z3,z81,z4,z6]),(0,[z1,z15,z9,z3,z4,z6,z112]),(1,[z1,z9,z3,z4,z5,z382])],[(0,[z207,z1,z15,z9,z3,z4,z6]),(0,[z1,z9,z508,z3,z4,z5,z6]),(0,[z509,z1,z9,z3,z4,z5,z6]),(0,[z251,z1,z9,z19,z4,z5,z6])],[(0,[z1,z9,z100,z3,z4,z45,z6]),(1,[z28,z1,z18,z9,z3,z4]),(0,[z1,z15,z86,z3,z4,z5,z6]),(0,[z1,z510,z9,z3,z4,z5,z6]),(0,[z511,z1,z9,z3,z4,z5,z6])],[(0,[z1,z9,z3,z4,z5,z6,z512]),(0,[z1,z86,z3,z81,z4,z5,z6]),(0,[z1,z18,z9,z3,z10,z4,z6]),(0,[z1,z9,z3,z513,z4,z5,z6]),(0,[z1,z9,z514,z72,z3,z4,z5]),(0,[z1,z9,z3,z515,z4,z5,z6]),(0,[z1,z516,z9,z3,z4,z5,z6])],[(0,[z7,z1,z2,z9,z3,z4,z5]),(0,[z1,z9,z517,z3,z4,z5,z6]),(0,[z1,z9,z255,z79,z3,z4,z5]),(0,[z207,z1,z59,z9,z3,z5,z6]),(0,[z1,z9,z518,z3,z4,z5,z6]),(0,[z28,z1,z9,z19,z3,z4,z5]),(0,[z1,z9,z3,z198,z4,z5,z6]),(0,[z1,z9,z3,z519,z4,z5,z6]),(1,[z1,z349,z9,z3,z4,z6]),(0,[z1,z9,z194,z3,z4,z5,z6]),(0,[z1,z9,z520,z3,z4,z5,z6])],[(1,[z412,z1,z9,z3,z4,z5]),(0,[z1,z9,z3,z4,z521,z5,z6]),(0,[z9,z79,z3,z124,z4,z5,z6]),(0,[z1,z9,z522,z3,z4,z5,z6]),(0,[z1,z9,z3,z523,z4,z5,z6]),(0,[z524,z1,z9,z3,z4,z5,z6]),(0,[z1,z9,z525,z3,z4,z5,z6]),(1,[z9,z3,z4,z5,z73,z6]),(0,[z526,z1,z9,z3,z4,z5,z6])]],
   [[(0,[z1,z9,z3,z4,z5,z6,z527]),(0,[z1,z9,z3,z4,z528,z5,z6]),(0,[z1,z3,z81,z4,z5,z6,z114]),(0,[z1,z9,z3,z4,z529,z5,z6])],[(0,[z7,z1,z9,z3,z4,z5,z29]),(0,[z530,z7,z1,z9,z3,z4,z5]),(0,[z1,z9,z3,z531,z4,z5,z6]),(0,[z1,z15,z59,z9,z3,z4,z6]),(0,[z1,z15,z378,z9,z3,z4,z6]),(0,[z1,z18,z9,z3,z4,z223,z6])],[],[(0,[z1,z9,z532,z3,z4,z5,z6]),(0,[z1,z9,z3,z4,z533,z5,z6]),(0,[z28,z1,z9,z495,z3,z4,z5]),(0,[z28,z1,z12,z9,z3,z4,z5]),(0,[z7,z1,z9,z3,z4,z5,z60]),(1,[z7,z1,z15,z9,z3,z4]),(0,[z7,z9,z3,z4,z5,z57,z6]),(0,[z1,z9,z3,z4,z534,z5,z6]),(0,[z1,z9,z3,z535,z4,z5,z6]),(0,[z158,z1,z145,z9,z3,z4,z6])],[(0,[z1,z536,z9,z3,z4,z5,z6]),(0,[z537,z28,z1,z9,z3,z4,z5]),(0,[z28,z1,z9,z3,z4,z528,z5]),(0,[z129,z1,z15,z9,z3,z4,z6]),(0,[z1,z9,z3,z4,z223,z5,z6])],[(0,[z1,z9,z3,z538,z4,z5,z6]),(0,[z1,z9,z539,z3,z4,z5,z6]),(0,[z1,z9,z3,z540,z4,z5,z6]),(0,[z1,z9,z541,z3,z4,z5,z6])],[(0,[z1,z9,z3,z4,z78,z5,z6]),(0,[z136,z1,z59,z9,z3,z5,z6]),(0,[z542,z1,z9,z3,z4,z5,z6]),(0,[z1,z543,z9,z3,z4,z5,z6]),(0,[z1,z544,z9,z3,z4,z5,z6]),(0,[z1,z9,z3,z91,z4,z6,z112]),(0,[z1,z545,z9,z3,z4,z5,z6])],[(0,[z35,z1,z15,z9,z3,z4,z6]),(0,[z28,z1,z9,z3,z122,z4,z5]),(0,[z1,z9,z3,z546,z4,z5,z6]),(0,[z1,z9,z3,z547,z4,z5,z6]),(0,[z1,z548,z9,z3,z4,z5,z6])]],
   [[(0,[z1,z9,z3,z549,z4,z5,z6]),(0,[z82,z28,z1,z9,z3,z4,z5]),(0,[z98,z1,z9,z3,z4,z5,z6])],[(0,[z1,z18,z9,z3,z4,z6,z29]),(0,[z550,z1,z9,z3,z4,z5,z6])],[(1,[z7,z1,z18,z9,z3,z4]),(0,[z134,z1,z9,z86,z4,z5,z6]),(0,[z232,z1,z9,z3,z4,z5,z6])],[(0,[z65,z9,z104,z3,z4,z5,z6]),(0,[z551,z1,z9,z3,z4,z5,z6]),(0,[z7,z1,z9,z3,z4,z5,z360]),(0,[z53,z1,z18,z9,z3,z4,z6]),(0,[z1,z9,z3,z4,z5,z6,z83])],[(0,[z1,z9,z552,z3,z4,z5,z6]),(0,[z1,z9,z3,z553,z4,z5,z6]),(0,[z1,z9,z3,z554,z4,z5,z6]),(0,[z1,z167,z9,z3,z10,z4,z5])],[(0,[z555,z7,z1,z9,z3,z4,z5]),(0,[z1,z9,z3,z4,z5,z6,z114]),(0,[z1,z9,z3,z4,z5,z6,z556])],[(0,[z557,z1,z9,z3,z4,z5,z6]),(0,[z1,z9,z3,z4,z5,z6,z558]),(0,[z1,z9,z3,z4,z353,z5,z6]),(0,[z1,z18,z15,z9,z3,z4,z6]),(0,[z1,z9,z3,z559,z4,z5,z6]),(0,[z1,z9,z560,z3,z4,z5,z6])],[(0,[z28,z1,z9,z3,z90,z4,z5]),(0,[z14,z1,z9,z3,z4,z40,z6]),(0,[z1,z9,z3,z4,z40,z5,z152]),(0,[z1,z185,z15,z9,z3,z4,z6]),(0,[z1,z561,z9,z3,z4,z5,z6]),(0,[z1,z18,z9,z3,z91,z4,z6])]],
   [[(0,[z28,z1,z85,z9,z3,z4,z5]),(0,[z1,z9,z3,z4,z562,z5,z6]),(0,[z251,z1,z9,z3,z4,z5,z6]),(0,[z563,z1,z9,z3,z4,z5,z6]),(0,[z564,z1,z9,z3,z4,z5,z6])],[(0,[z565,z1,z9,z104,z4,z5,z6]),(1,[z7,z28,z9,z3,z4,z5]),(0,[z566,z28,z1,z9,z3,z4,z5]),(0,[z7,z1,z9,z3,z4,z223,z5]),(0,[z567,z1,z9,z3,z4,z5,z6]),(0,[z1,z9,z3,z4,z5,z568,z6])],[(0,[z1,z9,z3,z4,z5,z569,z6]),(0,[z133,z1,z9,z3,z4,z5,z69]),(0,[z570,z1,z9,z3,z4,z5,z6])],[(0,[z412,z1,z9,z3,z4,z5,z6]),(0,[z1,z9,z3,z571,z4,z5,z6]),(0,[z1,z9,z572,z3,z4,z5,z6]),(0,[z28,z1,z9,z3,z4,z5,z6]),(0,[z7,z1,z9,z68,z3,z4,z5]),(0,[z573,z1,z9,z3,z4,z5,z6]),(0,[z1,z3,z122,z4,z5,z6,z83])],[(0,[z574,z1,z9,z3,z4,z5,z6]),(0,[z9,z3,z4,z5,z57,z6,z29]),(0,[z1,z9,z575,z3,z4,z5,z6]),(0,[z1,z9,z100,z3,z4,z5,z6]),(0,[z1,z576,z9,z3,z4,z5,z6]),(0,[z1,z9,z577,z3,z4,z5,z6])],[(0,[z565,z1,z9,z3,z4,z5,z6]),(0,[z1,z9,z3,z4,z23,z5,z6]),(0,[z1,z9,z3,z578,z4,z5,z6]),(0,[z1,z9,z3,z4,z5,z6,z579]),(0,[z1,z9,z100,z3,z4,z6,z112])],[(0,[z1,z580,z9,z3,z4,z5,z6]),(0,[z82,z7,z1,z9,z3,z4,z5]),(0,[z1,z241,z18,z9,z3,z4,z6]),(0,[z1,z9,z3,z581,z4,z5,z6]),(0,[z1,z9,z19,z3,z4,z5,z6]),(0,[z1,z9,z3,z4,z5,z582,z6]),(0,[z1,z9,z3,z583,z4,z5,z6])],[(0,[z28,z1,z9,z79,z3,z4,z5]),(0,[z7,z1,z11,z9,z3,z4,z5]),(0,[z1,z247,z18,z9,z3,z4,z6]),(0,[z1,z18,z9,z3,z122,z4,z6]),(0,[z1,z584,z9,z3,z4,z5,z6])]],
   [[(0,[z1,z9,z3,z4,z5,z585,z6]),(0,[z1,z18,z9,z3,z4,z562,z6]),(0,[z1,z349,z9,z3,z122,z4,z6]),(0,[z1,z184,z9,z3,z4,z5,z6]),(0,[z586,z1,z9,z3,z4,z5,z6])],[(0,[z1,z2,z9,z3,z4,z5,z6]),(0,[z0,z1,z104,z3,z4,z5,z6]),(0,[z136,z1,z185,z9,z3,z5,z6]),(0,[z28,z1,z9,z3,z553,z4,z5]),(0,[z1,z587,z9,z3,z4,z5,z6]),(0,[z1,z15,z9,z9,z3,z4,z6]),(0,[z1,z9,z3,z588,z4,z5,z6]),(0,[z1,z9,z147,z68,z3,z4,z5])],[(0,[z1,z9,z3,z4,z589,z5,z6]),(0,[z1,z9,z590,z3,z4,z5,z6]),(0,[z9,z3,z90,z4,z23,z5,z6]),(0,[z591,z1,z9,z3,z4,z5,z6]),(1,[z1,z9,z3,z37,z4,z6])],[(1,[z134,z1,z198,z4,z5,z6]),(0,[z1,z592,z9,z3,z4,z5,z6])],[(0,[z65,z1,z18,z9,z3,z4,z6]),(0,[z49,z28,z1,z9,z3,z4,z5]),(1,[z134,z1,z15,z3,z4,z6]),(1,[z1,z9,z194,z4,z176,z6]),(0,[z1,z9,z3,z593,z4,z5,z6])],[(0,[z1,z9,z3,z4,z5,z6,z594]),(0,[z28,z1,z9,z3,z81,z4,z5]),(0,[z179,z1,z9,z3,z4,z5,z6]),(0,[z1,z9,z3,z595,z4,z5,z6])],[(0,[z483,z1,z9,z3,z4,z5,z6]),(0,[z77,z1,z85,z9,z4,z5,z6]),(0,[z7,z1,z15,z9,z3,z4,z5]),(0,[z1,z18,z9,z100,z3,z4,z6]),(0,[z53,z1,z9,z3,z4,z176,z6]),(0,[z1,z9,z596,z3,z4,z5,z6])],[(0,[z1,z18,z9,z104,z3,z4,z6]),(0,[z1,z9,z3,z4,z597,z5,z6]),(0,[z134,z1,z3,z198,z4,z5,z6]),(0,[z598,z1,z9,z3,z4,z5,z6])]],
   [[(0,[z1,z387,z15,z9,z3,z4,z6]),(0,[z1,z9,z68,z3,z4,z5,z69])],[(0,[z1,z9,z3,z4,z5,z6,z280]),(0,[z41,z7,z1,z9,z3,z4,z5]),(0,[z599,z1,z9,z3,z4,z5,z6]),(0,[z1,z9,z147,z4,z5,z6,z69]),(0,[z1,z167,z9,z3,z4,z5,z69]),(0,[z1,z600,z9,z3,z4,z5,z6]),(0,[z1,z9,z3,z10,z4,z5,z131]),(0,[z1,z9,z3,z4,z601,z5,z6])],[(0,[z1,z9,z3,z4,z116,z5,z6]),(0,[z602,z1,z9,z3,z4,z5,z6]),(0,[z1,z9,z3,z4,z5,z603,z6]),(0,[z7,z1,z9,z3,z4,z5,z69]),(0,[z1,z15,z9,z3,z4,z57,z6]),(0,[z1,z157,z9,z3,z4,z60,z6]),(0,[z550,z1,z15,z9,z3,z4,z6]),(0,[z1,z9,z3,z4,z5,z604,z6])],[(0,[z207,z1,z18,z9,z3,z4,z6]),(0,[z8,z9,z3,z4,z5,z45,z6]),(0,[z313,z1,z9,z3,z4,z5,z6]),(0,[z1,z9,z19,z4,z223,z5,z6]),(0,[z1,z9,z3,z4,z5,z6,z605])],[(0,[z1,z9,z3,z4,z40,z176,z6]),(0,[z1,z9,z3,z4,z5,z381,z6]),(0,[z606,z1,z9,z3,z4,z5,z6]),(0,[z607,z1,z9,z3,z4,z5,z6]),(0,[z1,z9,z33,z3,z4,z5,z6]),(1,[z251,z1,z9,z19,z5,z6])],[(0,[z77,z1,z9,z79,z4,z5,z6]),(0,[z134,z1,z15,z3,z4,z5,z6]),(1,[z1,z9,z3,z4,z442,z6]),(1,[z1,z608,z9,z3,z4,z6]),(0,[z1,z608,z9,z3,z146,z4,z6])],[(0,[z1,z9,z3,z4,z5,z609,z6]),(0,[z26,z7,z1,z9,z3,z4,z5]),(0,[z1,z610,z9,z3,z4,z5,z6]),(0,[z1,z611,z9,z3,z4,z5,z6]),(0,[z1,z9,z612,z3,z4,z5,z6])],[(0,[z1,z9,z3,z613,z4,z5,z6]),(0,[z1,z9,z3,z288,z4,z5,z6]),(0,[z1,z9,z614,z3,z4,z5,z6]),(0,[z615,z1,z9,z3,z4,z5,z6]),(0,[z1,z9,z616,z3,z4,z5,z6])]],
   [[(0,[z77,z9,z3,z124,z4,z5,z6]),(0,[z1,z9,z3,z617,z4,z5,z6]),(0,[z1,z9,z3,z618,z4,z5,z6]),(0,[z1,z9,z3,z619,z4,z5,z6])],[(0,[z1,z9,z3,z4,z5,z620,z6]),(0,[z602,z28,z1,z9,z3,z4,z5]),(0,[z1,z423,z9,z3,z198,z4,z6]),(0,[z251,z1,z15,z9,z3,z4,z6])],[(0,[z7,z1,z88,z9,z3,z4,z5]),(0,[z1,z9,z3,z146,z4,z442,z6]),(0,[z1,z333,z9,z3,z4,z5,z6]),(0,[z1,z9,z3,z122,z4,z376,z6]),(0,[z1,z9,z3,z621,z4,z5,z6]),(0,[z1,z622,z9,z3,z4,z5,z6])],[(0,[z1,z9,z151,z104,z4,z5,z6]),(0,[z1,z623,z9,z3,z4,z5,z6]),(0,[z28,z1,z1,z9,z3,z4,z5]),(0,[z1,z9,z3,z4,z5,z6,z624]),(0,[z1,z9,z3,z4,z625,z5,z6]),(0,[z1,z9,z3,z626,z4,z5,z6])],[(0,[z35,z9,z79,z3,z4,z5,z6]),(1,[z1,z408,z9,z3,z4,z5]),(0,[z1,z15,z9,z3,z146,z4,z6]),(0,[z129,z1,z18,z9,z3,z4,z6]),(0,[z1,z9,z514,z3,z4,z5,z6])],[(1,[z1,z9,z500,z3,z4,z5]),(0,[z627,z1,z9,z3,z4,z5,z6]),(0,[z28,z1,z9,z194,z3,z4,z5]),(1,[z1,z9,z3,z4,z227,z6]),(0,[z133,z1,z18,z9,z3,z4,z6]),(0,[z1,z9,z3,z4,z5,z6,z628])],[(0,[z1,z9,z3,z629,z4,z5,z6]),(0,[z28,z1,z9,z3,z4,z5,z83]),(0,[z7,z1,z9,z100,z3,z4,z5]),(0,[z1,z9,z3,z4,z5,z6,z630]),(0,[z1,z9,z631,z3,z4,z5,z6]),(0,[z1,z632,z9,z3,z4,z5,z6])],[(0,[z7,z1,z9,z104,z3,z4,z5]),(0,[z35,z1,z18,z9,z3,z4,z6]),(0,[z530,z1,z9,z3,z4,z5,z6]),(0,[z1,z9,z3,z4,z5,z633,z6]),(1,[z28,z1,z9,z3,z4,z5]),(0,[z634,z1,z9,z3,z4,z5,z6]),(0,[z1,z9,z3,z635,z4,z5,z6])]],
   [[(0,[z28,z1,z9,z3,z4,z5,z114]),(0,[z1,z636,z9,z3,z4,z5,z6]),(0,[z1,z9,z3,z4,z5,z6,z637]),(0,[z1,z15,z9,z3,z635,z4,z6])],[(0,[z28,z1,z9,z3,z4,z5,z45]),(0,[z1,z9,z638,z3,z4,z5,z6]),(0,[z1,z639,z9,z3,z4,z5,z6])],[(1,[z565,z1,z9,z4,z5,z6]),(0,[z0,z1,z9,z3,z4,z116,z6]),(0,[z1,z9,z3,z4,z640,z5,z6]),(0,[z1,z9,z3,z4,z5,z6,z641])],[(0,[z1,z18,z9,z3,z4,z6,z92])],[(0,[z28,z1,z9,z86,z3,z4,z5]),(0,[z1,z642,z9,z3,z4,z5,z6]),(0,[z1,z9,z3,z643,z4,z5,z6])],[(0,[z644,z1,z9,z3,z4,z5,z6]),(0,[z1,z15,z2,z9,z3,z4,z6]),(0,[z645,z1,z9,z3,z4,z5,z6]),(0,[z1,z608,z9,z3,z4,z5,z6]),(0,[z1,z9,z3,z646,z4,z5,z6]),(0,[z1,z9,z3,z4,z5,z6,z647])],[(0,[z77,z134,z1,z9,z4,z5,z6]),(0,[z1,z15,z9,z3,z4,z52,z6]),(0,[z1,z18,z18,z9,z3,z4,z6]),(0,[z648,z1,z9,z3,z4,z5,z6]),(0,[z1,z9,z649,z3,z4,z5,z6]),(0,[z1,z9,z3,z4,z650,z5,z6])],[(0,[z28,z1,z185,z9,z3,z4,z5]),(0,[z1,z651,z9,z3,z4,z5,z6]),(0,[z7,z1,z9,z3,z4,z137,z5]),(0,[z1,z9,z3,z4,z652,z5,z6]),(0,[z1,z185,z18,z9,z3,z4,z6]),(0,[z1,z18,z9,z72,z3,z4,z6]),(1,[z1,z9,z3,z4,z274,z6]),(1,[z53,z1,z9,z100,z4,z6])]],
   [[(0,[z1,z9,z3,z4,z5,z653,z6]),(0,[z1,z9,z3,z654,z4,z5,z6]),(0,[z35,z1,z9,z124,z4,z5,z6]),(0,[z9,z3,z4,z40,z5,z45,z6]),(0,[z1,z9,z3,z4,z5,z6,z655]),(0,[z1,z9,z656,z3,z4,z5,z6]),(0,[z82,z1,z9,z3,z122,z4,z5]),(0,[z1,z657,z9,z3,z4,z5,z6])],[(0,[z28,z0,z1,z9,z3,z4,z5]),(0,[z1,z9,z658,z3,z4,z5,z6]),(0,[z1,z659,z9,z3,z4,z5,z6]),(0,[z1,z9,z660,z3,z4,z5,z6]),(0,[z1,z9,z3,z4,z5,z6,z661]),(0,[z1,z9,z3,z662,z4,z5,z6])],[(0,[z1,z1,z9,z3,z4,z5,z6]),(0,[z77,z1,z15,z9,z3,z4,z6]),(0,[z1,z18,z9,z3,z124,z4,z6]),(0,[z7,z1,z9,z3,z4,z5,z131]),(0,[z7,z1,z9,z3,z4,z5,z102]),(0,[z663,z1,z9,z3,z4,z5,z6])],[(0,[z555,z1,z9,z3,z4,z5,z6]),(0,[z1,z59,z9,z3,z4,z5,z6]),(0,[z1,z9,z664,z3,z4,z5,z6]),(1,[z1,z334,z9,z3,z4,z6]),(0,[z1,z665,z9,z3,z4,z5,z6]),(0,[z1,z9,z3,z4,z666,z5,z6]),(0,[z667,z1,z9,z3,z4,z5,z6])],[(0,[z1,z9,z3,z668,z4,z5,z6]),(0,[z1,z9,z500,z3,z4,z5,z6]),(0,[z1,z15,z9,z3,z4,z5,z6]),(0,[z1,z9,z72,z3,z4,z5,z382]),(0,[z669,z1,z9,z3,z4,z5,z6])],[(0,[z1,z283,z9,z104,z3,z4,z6]),(0,[z1,z2,z9,z3,z236,z4,z5]),(1,[z7,z1,z9,z3,z4,z5]),(1,[z1,z9,z514,z3,z4,z5]),(0,[z670,z1,z9,z3,z4,z5,z6])],[(0,[z77,z1,z9,z3,z4,z410,z6]),(1,[z158,z1,z145,z9,z3,z4])],[(0,[z125,z1,z9,z3,z124,z4,z5]),(0,[z671,z1,z9,z3,z4,z5,z6]),(0,[z1,z9,z3,z301,z4,z5,z6]),(0,[z53,z1,z9,z100,z4,z5,z6]),(0,[z1,z145,z9,z3,z4,z5,z6])]],
   [[(0,[z537,z1,z9,z3,z4,z5,z6]),(0,[z207,z9,z3,z90,z4,z5,z6]),(0,[z1,z9,z147,z3,z4,z5,z131]),(0,[z1,z672,z9,z3,z4,z5,z6])],[(0,[z1,z9,z3,z4,z5,z410,z6]),(0,[z1,z673,z9,z3,z4,z5,z6]),(0,[z395,z1,z9,z3,z4,z5,z6]),(0,[z674,z1,z9,z3,z4,z5,z6]),(0,[z1,z9,z72,z3,z223,z5,z6])],[(0,[z9,z79,z3,z4,z5,z57,z6]),(0,[z136,z207,z9,z3,z4,z5,z6]),(0,[z1,z9,z3,z675,z4,z5,z6]),(0,[z1,z9,z87,z86,z3,z4,z6]),(0,[z1,z18,z9,z3,z4,z6,z131]),(0,[z1,z18,z9,z3,z4,z6,z102]),(0,[z1,z9,z676,z3,z4,z5,z6]),(0,[z1,z9,z3,z4,z5,z677,z6]),(0,[z1,z9,z678,z3,z4,z5,z6])],[(0,[z1,z18,z9,z3,z4,z23,z6]),(0,[z1,z9,z3,z4,z679,z5,z6])],[(0,[z1,z680,z9,z3,z4,z5,z6]),(0,[z681,z1,z9,z3,z4,z5,z6]),(1,[z1,z9,z3,z4,z5,z381]),(0,[z1,z18,z9,z3,z513,z4,z6]),(0,[z82,z1,z9,z3,z4,z5,z6]),(0,[z1,z9,z682,z3,z4,z5,z6]),(0,[z1,z9,z683,z3,z4,z5,z6])],[(0,[z134,z1,z15,z9,z3,z4,z6]),(0,[z684,z1,z9,z3,z4,z5,z6]),(0,[z1,z685,z9,z3,z4,z5,z6])],[(0,[z136,z1,z15,z9,z3,z4,z6]),(0,[z7,z1,z18,z9,z3,z4,z5]),(0,[z1,z9,z3,z686,z4,z5,z6]),(0,[z1,z9,z687,z3,z4,z5,z6]),(0,[z133,z1,z9,z68,z4,z5,z6]),(0,[z1,z9,z688,z3,z4,z5,z6])],[(0,[z7,z1,z9,z72,z3,z4,z5]),(0,[z1,z689,z9,z3,z4,z5,z6]),(0,[z1,z9,z690,z3,z4,z5,z6])]],
   [[(1,[z627,z1,z9,z3,z4,z5]),(0,[z14,z9,z3,z4,z40,z5,z6]),(0,[z7,z7,z1,z9,z3,z4,z5]),(0,[z691,z1,z9,z3,z4,z5,z6]),(0,[z1,z9,z3,z91,z4,z5,z6])],[(0,[z7,z1,z9,z3,z198,z4,z5]),(0,[z1,z18,z9,z3,z4,z176,z6]),(1,[z1,z9,z3,z4,z376,z6]),(0,[z1,z9,z3,z239,z4,z5,z6]),(0,[z1,z9,z3,z4,z5,z6,z692])],[(0,[z7,z1,z9,z3,z124,z4,z5]),(0,[z1,z9,z3,z693,z4,z5,z6]),(0,[z28,z1,z167,z9,z3,z4,z5]),(0,[z1,z15,z9,z68,z3,z4,z6]),(0,[z1,z694,z9,z3,z4,z5,z6]),(0,[z129,z1,z9,z3,z10,z5,z6])],[(0,[z1,z9,z3,z695,z4,z5,z6]),(0,[z77,z35,z9,z3,z4,z5,z6]),(0,[z627,z1,z9,z3,z4,z5,z45]),(0,[z1,z9,z3,z696,z4,z5,z6]),(0,[z697,z1,z9,z3,z4,z5,z6]),(0,[z1,z9,z698,z3,z4,z5,z6])],[(0,[z1,z9,z3,z4,z699,z5,z6]),(1,[z1,z9,z151,z4,z5,z6]),(0,[z28,z1,z9,z147,z3,z4,z5]),(0,[z1,z9,z3,z122,z4,z5,z6])],[(0,[z0,z1,z15,z9,z3,z4,z6]),(0,[z566,z1,z9,z3,z4,z5,z6]),(0,[z134,z1,z9,z3,z4,z5,z31])],[(0,[z1,z9,z3,z4,z5,z76,z6]),(0,[z700,z1,z9,z3,z4,z5,z6]),(0,[z1,z140,z9,z3,z4,z5,z6]),(0,[z158,z1,z15,z9,z3,z4,z6]),(0,[z1,z9,z701,z3,z4,z5,z6]),(0,[z1,z9,z3,z4,z5,z702,z6]),(0,[z703,z1,z9,z3,z4,z5,z6])],[(0,[z41,z1,z9,z3,z4,z5,z6]),(0,[z1,z9,z3,z4,z5,z6,z704]),(0,[z705,z1,z9,z3,z4,z5,z6]),(0,[z1,z12,z9,z3,z4,z5,z6]),(0,[z1,z9,z3,z706,z4,z5,z6]),(0,[z158,z1,z145,z9,z3,z4,z5])]]]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkB : List (List (List (ℕ × List W))) :=
  [[[(0,[z28,z1,z184,z3,z4,z5]),(0,[z707,z1,z9,z3,z4,z5]),(0,[z1,z9,z3,z708,z5,z6]),(0,[z1,z9,z3,z4,z709,z6]),(1,[z1,z9,z710,z3,z6])],[(0,[z1,z15,z659,z3,z4,z6]),(0,[z7,z9,z3,z4,z5,z57]),(0,[z1,z9,z3,z4,z711,z6]),(0,[z1,z15,z9,z3,z4,z712])],[(0,[z1,z9,z713,z3,z4,z5]),(0,[z211,z28,z9,z3,z4,z5]),(0,[z714,z1,z9,z3,z4,z5]),(0,[z1,z9,z3,z4,z715,z6]),(0,[z1,z184,z194,z4,z176,z6]),(0,[z1,z716,z9,z3,z4,z6]),(0,[z717,z1,z9,z3,z4,z5])],[(0,[z65,z132,z104,z3,z5,z6]),(0,[z1,z408,z9,z3,z4,z5]),(0,[z178,z1,z111,z3,z4,z5]),(0,[z211,z177,z9,z3,z4,z5]),(0,[z1,z9,z3,z4,z718,z6])],[(0,[z1,z9,z3,z719,z5,z6]),(0,[z1,z9,z500,z3,z4,z5]),(0,[z1,z720,z9,z3,z4,z6]),(0,[z7,z207,z9,z3,z90,z5]),(0,[z1,z9,z3,z4,z227,z6]),(0,[z1,z721,z9,z3,z4,z102])],[(0,[z1,z722,z3,z4,z5,z6]),(0,[z1,z18,z9,z3,z4,z152]),(0,[z28,z1,z9,z3,z4,z227]),(0,[z7,z1,z608,z9,z3,z4]),(0,[z1,z9,z723,z3,z5,z6]),(0,[z1,z9,z3,z724,z4,z5])],[(0,[z28,z1,z9,z3,z4,z5]),(0,[z35,z9,z332,z4,z5,z6]),(0,[z134,z1,z15,z286,z4,z6])],[(0,[z1,z725,z3,z4,z5,z6]),(0,[z9,z3,z4,z5,z73,z280]),(0,[z7,z1,z157,z9,z3,z4]),(0,[z1,z469,z15,z3,z4,z6]),(0,[z726,z9,z3,z4,z5,z6])]],
   [[(0,[z1,z9,z3,z4,z727,z5]),(0,[z1,z15,z51,z3,z4,z6]),(0,[z7,z1,z9,z3,z4,z728])],[(0,[z565,z1,z9,z4,z5,z6]),(0,[z565,z1,z206,z9,z4,z6]),(0,[z1,z283,z132,z9,z3,z6]),(0,[z77,z28,z9,z3,z4,z410]),(0,[z28,z1,z729,z3,z4,z5]),(0,[z1,z9,z3,z4,z165,z6]),(0,[z1,z9,z100,z169,z4,z6]),(0,[z1,z9,z3,z4,z5,z730])],[(1,[z1,z731,z4,z5,z6]),(0,[z82,z1,z3,z732,z4,z5])],[(0,[z77,z9,z124,z4,z5,z6]),(0,[z1,z721,z9,z3,z4,z52])],[(0,[z1,z15,z85,z86,z4,z6]),(0,[z1,z733,z9,z3,z4,z5]),(0,[z1,z9,z71,z72,z223,z6]),(0,[z1,z734,z9,z3,z4,z5])],[(0,[z1,z18,z9,z3,z4,z180]),(0,[z134,z1,z431,z4,z5,z6]),(0,[z1,z9,z3,z4,z735,z6]),(0,[z177,z9,z3,z122,z4,z5])],[(0,[z7,z1,z736,z9,z3,z4]),(0,[z7,z526,z9,z3,z4,z5]),(0,[z7,z1,z184,z3,z4,z5]),(0,[z1,z185,z3,z737,z5,z6]),(0,[z1,z15,z612,z3,z4,z6]),(0,[z1,z9,z3,z4,z274,z6]),(0,[z53,z1,z9,z100,z4,z6]),(0,[z1,z9,z738,z3,z4,z6])],[(0,[z1,z9,z739,z4,z5,z6]),(0,[z1,z9,z243,z4,z176,z6]),(0,[z28,z1,z59,z3,z146,z5]),(0,[z28,z9,z359,z3,z4,z5]),(0,[z1,z185,z18,z3,z60,z6]),(0,[z1,z18,z9,z3,z4,z740]),(0,[z1,z184,z3,z4,z6,z112])]],
   [[(0,[z1,z15,z86,z3,z4,z6]),(0,[z1,z15,z3,z4,z352,z6]),(0,[z1,z18,z391,z3,z4,z6]),(0,[z1,z741,z9,z3,z4,z6])],[(0,[z9,z79,z742,z4,z5,z6]),(0,[z9,z3,z4,z40,z743,z6]),(0,[z1,z15,z9,z3,z4,z744]),(0,[z1,z745,z9,z3,z4,z6]),(0,[z1,z11,z9,z3,z562,z6])],[(0,[z1,z9,z3,z4,z5,z746]),(0,[z28,z1,z9,z3,z4,z76]),(0,[z1,z729,z3,z4,z5,z6]),(0,[z747,z1,z9,z4,z5,z6]),(0,[z1,z9,z748,z3,z4,z6]),(0,[z1,z334,z9,z3,z4,z6])],[(0,[z1,z9,z3,z4,z159,z5]),(0,[z7,z1,z9,z3,z4,z227]),(0,[z134,z1,z731,z4,z5,z6]),(0,[z1,z9,z3,z737,z5,z6]),(0,[z1,z9,z3,z4,z749,z6]),(0,[z133,z1,z9,z147,z4,z5])],[(0,[z1,z9,z3,z750,z5,z6]),(0,[z1,z9,z3,z4,z5,z751]),(0,[z1,z9,z514,z3,z4,z5])],[(0,[z565,z1,z132,z9,z5,z6]),(0,[z1,z9,z3,z4,z752,z5]),(0,[z1,z18,z408,z9,z3,z4]),(0,[z1,z753,z9,z3,z4,z6]),(0,[z1,z425,z3,z4,z5,z83]),(0,[z1,z9,z71,z514,z3,z4]),(0,[z754,z1,z9,z3,z4,z5])],[(0,[z681,z28,z9,z3,z4,z5]),(0,[z28,z1,z15,z245,z3,z4]),(0,[z755,z9,z3,z4,z5,z6]),(0,[z1,z157,z9,z3,z4,z6])],[(0,[z1,z283,z9,z500,z3,z4]),(0,[z1,z9,z3,z756,z5,z6]),(0,[z1,z757,z3,z4,z5,z6]),(0,[z1,z9,z3,z4,z5,z758]),(0,[z1,z15,z9,z759,z4,z6])]],
   [[(0,[z1,z9,z760,z3,z4,z5]),(0,[z7,z128,z9,z3,z4,z5]),(0,[z1,z9,z3,z4,z5,z761])],[(0,[z177,z9,z3,z4,z5,z6]),(0,[z77,z18,z9,z124,z4,z6]),(0,[z125,z1,z15,z9,z3,z4]),(0,[z1,z9,z762,z4,z5,z6])],[(0,[z1,z9,z3,z4,z763,z6]),(0,[z1,z764,z3,z4,z5,z6]),(0,[z1,z9,z3,z4,z5,z765]),(0,[z766,z1,z9,z3,z4,z5]),(0,[z1,z185,z3,z5,z60,z6]),(0,[z1,z15,z454,z3,z4,z6])],[(0,[z1,z132,z9,z3,z5,z6]),(0,[z1,z9,z3,z4,z5,z767]),(0,[z1,z9,z3,z4,z768,z6]),(0,[z134,z28,z1,z198,z4,z5]),(0,[z1,z9,z3,z4,z5,z381]),(0,[z1,z15,z421,z3,z4,z6]),(1,[z1,z9,z762,z5,z6])],[(0,[z1,z9,z3,z4,z5,z769]),(0,[z28,z1,z9,z3,z770,z5]),(0,[z9,z3,z4,z5,z57,z771])],[(0,[z7,z1,z59,z3,z146,z5]),(0,[z1,z9,z3,z4,z772,z6])],[(0,[z773,z1,z9,z4,z5,z6]),(0,[z28,z1,z9,z3,z4,z774]),(0,[z28,z1,z9,z3,z4,z775]),(0,[z28,z446,z9,z3,z4,z5]),(0,[z7,z685,z9,z3,z4,z5]),(0,[z1,z194,z239,z4,z176,z6])],[(0,[z77,z9,z263,z124,z4,z5]),(0,[z1,z9,z3,z776,z4,z5]),(0,[z28,z9,z3,z4,z5,z280]),(0,[z49,z1,z9,z3,z553,z5]),(0,[z1,z15,z9,z3,z777,z6]),(0,[z1,z184,z194,z3,z4,z6])]],
   [[(0,[z1,z9,z3,z4,z778,z6]),(0,[z7,z1,z9,z3,z4,z76]),(0,[z1,z15,z3,z335,z4,z6]),(0,[z125,z1,z18,z9,z3,z4]),(0,[z28,z1,z9,z71,z3,z4]),(0,[z1,z9,z779,z3,z4,z6]),(0,[z1,z15,z9,z3,z4,z780]),(0,[z133,z1,z9,z781,z4,z5]),(1,[z1,z721,z9,z3,z4])],[(0,[z782,z1,z9,z3,z4,z5]),(0,[z1,z18,z672,z3,z4,z6]),(0,[z406,z1,z9,z147,z4,z5]),(0,[z783,z1,z9,z3,z4,z5])],[(0,[z1,z9,z784,z4,z5,z6]),(0,[z2,z785,z3,z4,z5,z6]),(0,[z1,z15,z495,z3,z4,z6]),(0,[z129,z1,z167,z9,z3,z5])],[(0,[z1,z9,z3,z236,z4,z5]),(0,[z1,z9,z151,z4,z5,z6])],[(0,[z1,z15,z107,z9,z3,z6]),(0,[z1,z786,z9,z3,z4,z6]),(0,[z136,z28,z9,z3,z23,z5]),(0,[z9,z3,z4,z787,z5,z6]),(0,[z1,z9,z3,z4,z5,z788])],[(0,[z565,z28,z1,z9,z4,z5]),(0,[z1,z18,z9,z500,z3,z4]),(0,[z1,z9,z3,z4,z789,z6]),(0,[z28,z9,z3,z4,z5,z228]),(0,[z28,z1,z9,z3,z4,z442])],[(0,[z1,z3,z790,z4,z5,z6]),(0,[z35,z18,z9,z79,z4,z6]),(0,[z1,z9,z791,z3,z4,z5]),(0,[z792,z1,z9,z3,z4,z5]),(0,[z1,z9,z3,z4,z793,z6]),(0,[z1,z9,z514,z72,z223,z5])],[(0,[z1,z9,z3,z4,z794,z6]),(0,[z1,z9,z3,z795,z4,z5]),(0,[z1,z9,z3,z4,z5,z796]),(0,[z9,z79,z3,z797,z4,z5]),(0,[z28,z9,z338,z3,z4,z5]),(0,[z1,z11,z12,z9,z3,z6]),(0,[z1,z12,z9,z710,z3,z6])]],
   [[(0,[z1,z9,z3,z4,z5,z798]),(0,[z1,z9,z68,z288,z4,z5]),(0,[z1,z9,z3,z4,z799,z6]),(0,[z1,z9,z800,z4,z5,z6])],[(0,[z1,z9,z3,z4,z76,z6]),(0,[z28,z0,z2,z3,z4,z5]),(0,[z801,z1,z9,z3,z4,z5]),(0,[z555,z1,z9,z3,z4,z360]),(0,[z802,z9,z3,z4,z5,z6])],[(0,[z1,z9,z255,z3,z4,z5]),(0,[z1,z803,z9,z3,z4,z6]),(0,[z1,z9,z3,z804,z4,z6]),(0,[z1,z18,z9,z3,z4,z31]),(0,[z1,z86,z731,z4,z5,z6]),(0,[z1,z9,z805,z3,z5,z6]),(0,[z1,z806,z9,z3,z4,z6])],[(0,[z230,z1,z15,z9,z3,z4])],[(0,[z1,z807,z9,z3,z4,z5]),(0,[z1,z808,z3,z4,z5,z6]),(0,[z1,z18,z56,z9,z3,z4])],[(0,[z7,z1,z9,z151,z4,z5]),(0,[z1,z15,z9,z3,z236,z4]),(0,[z1,z185,z351,z3,z5,z6]),(0,[z1,z809,z9,z3,z4,z6]),(0,[z7,z8,z9,z3,z4,z45]),(0,[z1,z145,z9,z3,z4,z528]),(0,[z1,z15,z3,z239,z4,z6])],[(0,[z7,z1,z9,z71,z3,z4])],[(0,[z7,z416,z9,z3,z4,z5]),(0,[z1,z18,z810,z9,z3,z4]),(0,[z1,z9,z811,z3,z4,z5])]],
   [[(0,[z1,z9,z3,z4,z5,z280]),(0,[z1,z9,z3,z4,z812,z6]),(0,[z77,z28,z15,z9,z3,z4]),(0,[z134,z35,z1,z15,z4,z6]),(0,[z1,z15,z3,z4,z249,z6])],[(0,[z1,z813,z3,z4,z5,z6])],[(0,[z230,z1,z18,z9,z3,z4]),(0,[z1,z9,z3,z4,z5,z814]),(0,[z1,z15,z485,z3,z4,z6])],[(0,[z1,z206,z9,z500,z3,z4]),(0,[z1,z815,z9,z3,z4,z6]),(0,[z14,z7,z9,z3,z4,z40]),(0,[z211,z1,z9,z30,z4,z5]),(0,[z7,z1,z9,z3,z4,z442]),(0,[z7,z9,z3,z4,z5,z390]),(0,[z1,z86,z619,z4,z5,z6]),(0,[z1,z15,z9,z514,z3,z4])],[(0,[z1,z9,z3,z4,z816,z5]),(0,[z1,z9,z3,z4,z817,z5]),(0,[z1,z15,z9,z3,z4,z150]),(0,[z158,z1,z9,z3,z4,z360]),(0,[z1,z18,z85,z86,z4,z6]),(0,[z177,z9,z3,z4,z5,z83]),(0,[z1,z9,z738,z4,z176,z6]),(0,[z1,z818,z3,z4,z5,z6])],[(0,[z449,z28,z9,z3,z4,z5]),(0,[z1,z185,z157,z3,z60,z6]),(0,[z129,z1,z819,z9,z3,z5])],[(0,[z1,z9,z820,z3,z4,z5]),(0,[z28,z9,z3,z4,z5,z29]),(0,[z1,z9,z3,z4,z5,z821]),(0,[z822,z1,z18,z9,z3,z4]),(0,[z1,z333,z9,z3,z4,z92]),(0,[z1,z9,z3,z732,z4,z5]),(0,[z1,z9,z72,z223,z5,z382])],[(1,[z785,z3,z4,z5,z6]),(0,[z7,z0,z2,z3,z4,z5]),(0,[z77,z28,z18,z9,z3,z4]),(0,[z1,z88,z495,z3,z4,z5]),(0,[z1,z15,z9,z3,z823,z6]),(0,[z1,z9,z3,z824,z4,z6]),(0,[z9,z3,z4,z5,z825,z6])]],
   [[(0,[z826,z1,z9,z4,z5,z6]),(0,[z136,z9,z3,z23,z5,z6]),(0,[z207,z18,z9,z3,z90,z6]),(0,[z627,z8,z9,z3,z4,z45]),(0,[z386,z28,z9,z3,z4,z5]),(0,[z1,z9,z87,z3,z4,z6])],[(0,[z77,z28,z9,z288,z4,z5]),(0,[z1,z827,z9,z3,z4,z6]),(0,[z9,z3,z787,z23,z5,z6]),(0,[z28,z196,z9,z3,z4,z5]),(0,[z1,z9,z828,z3,z4,z5]),(0,[z1,z9,z631,z4,z176,z6])],[(0,[z1,z9,z3,z829,z5,z6]),(0,[z1,z9,z3,z4,z830,z6]),(0,[z1,z810,z9,z3,z4,z5]),(0,[z1,z819,z9,z3,z5,z131])],[(0,[z1,z9,z3,z4,z5,z831])],[(0,[z565,z412,z1,z9,z4,z5]),(0,[z28,z15,z9,z79,z3,z4]),(0,[z832,z9,z3,z4,z5,z6]),(0,[z21,z1,z9,z3,z4,z212]),(0,[z9,z3,z4,z5,z833,z6])],[(0,[z28,z9,z456,z3,z4,z5]),(0,[z1,z9,z3,z4,z5,z834])],[(0,[z65,z107,z104,z3,z5,z6]),(0,[z1,z283,z107,z9,z3,z6]),(0,[z77,z28,z9,z124,z4,z5]),(0,[z1,z85,z731,z4,z5,z6]),(0,[z835,z1,z9,z3,z4,z5]),(0,[z1,z9,z3,z836,z5,z6])],[(0,[z1,z9,z837,z4,z5,z6]),(0,[z136,z9,z3,z787,z5,z6]),(0,[z134,z28,z1,z15,z3,z4]),(0,[z28,z9,z3,z559,z4,z5])]],
   [[(0,[z1,z9,z3,z4,z116,z6]),(0,[z1,z838,z9,z3,z4,z6]),(0,[z1,z9,z3,z839,z4,z6]),(0,[z1,z9,z3,z4,z840,z6]),(0,[z77,z9,z3,z263,z4,z5]),(0,[z1,z9,z3,z4,z5,z841]),(0,[z134,z1,z15,z86,z4,z6]),(0,[z842,z1,z9,z3,z4,z5]),(0,[z1,z15,z3,z4,z227,z6])],[(0,[z1,z9,z843,z4,z5,z6]),(0,[z9,z3,z4,z743,z45,z6]),(0,[z1,z844,z9,z3,z4,z6])],[(0,[z1,z9,z3,z4,z775,z6]),(0,[z14,z56,z9,z3,z4,z40]),(0,[z28,z378,z9,z3,z4,z5]),(0,[z1,z18,z577,z3,z4,z6]),(0,[z1,z334,z88,z3,z4,z83])],[(0,[z1,z785,z3,z4,z5,z6]),(0,[z65,z15,z104,z3,z4,z6]),(0,[z845,z1,z9,z4,z5,z6]),(0,[z1,z9,z3,z4,z5,z846]),(0,[z14,z9,z3,z4,z40,z6]),(0,[z1,z15,z678,z3,z4,z6]),(0,[z847,z9,z3,z4,z5,z6]),(0,[z158,z1,z721,z9,z3,z4])],[(0,[z1,z9,z3,z4,z848,z6])],[(0,[z1,z9,z3,z4,z5,z849]),(0,[z1,z9,z3,z4,z5,z850]),(0,[z1,z851,z3,z4,z5,z6]),(0,[z7,z493,z9,z3,z4,z5])],[(0,[z1,z9,z3,z4,z5,z852]),(0,[z207,z9,z3,z787,z5,z6]),(0,[z28,z622,z9,z3,z4,z5]),(0,[z853,z1,z9,z3,z4,z5])],[(0,[z1,z9,z854,z3,z4,z6]),(0,[z1,z855,z9,z3,z4,z6]),(0,[z1,z185,z3,z353,z60,z6]),(0,[z1,z9,z3,z4,z856,z6]),(0,[z1,z857,z9,z3,z4,z6]),(0,[z1,z9,z781,z4,z5,z69])]],
   [[(0,[z1,z858,z9,z3,z4,z6]),(0,[z28,z15,z378,z9,z3,z4]),(0,[z1,z859,z9,z3,z4,z6]),(0,[z1,z9,z68,z4,z5,z69])],[(0,[z1,z860,z3,z4,z5,z6])],[(0,[z565,z1,z107,z9,z5,z6]),(0,[z1,z9,z3,z861,z5,z6]),(0,[z1,z9,z3,z862,z4,z5]),(0,[z1,z15,z9,z3,z4,z54]),(0,[z28,z1,z9,z3,z37,z4]),(0,[z1,z9,z3,z4,z863,z6]),(0,[z1,z9,z3,z4,z353,z6])],[(0,[z1,z9,z3,z4,z864,z6]),(0,[z28,z1,z865,z9,z3,z4]),(0,[z1,z866,z9,z3,z4,z6]),(0,[z1,z9,z616,z4,z5,z69])],[(0,[z1,z18,z107,z9,z3,z6]),(0,[z251,z1,z15,z9,z19,z6]),(0,[z1,z9,z3,z4,z5,z867])],[(0,[z207,z9,z3,z90,z5,z54]),(0,[z1,z18,z67,z3,z4,z6]),(0,[z1,z9,z762,z72,z5,z6])],[(0,[z136,z277,z9,z3,z5,z6]),(0,[z1,z868,z9,z3,z4,z6]),(0,[z1,z9,z3,z869,z4,z5]),(0,[z1,z216,z9,z3,z4,z270])],[(0,[z77,z125,z9,z124,z4,z5]),(0,[z1,z9,z3,z870,z4,z5]),(0,[z1,z56,z15,z9,z3,z4]),(0,[z28,z32,z9,z3,z4,z5]),(0,[z28,z1,z334,z9,z3,z4]),(0,[z1,z9,z3,z4,z871,z6]),(0,[z1,z15,z3,z4,z749,z6])]],
   [[(0,[z457,z28,z9,z3,z4,z5]),(0,[z1,z9,z872,z3,z4,z5]),(0,[z177,z167,z9,z3,z4,z5])],[(0,[z77,z134,z1,z15,z4,z6]),(0,[z136,z9,z3,z150,z23,z5]),(0,[z7,z1,z9,z3,z4,z873]),(0,[z1,z184,z3,z4,z5,z6]),(0,[z1,z15,z665,z3,z4,z6])],[(0,[z77,z9,z742,z4,z5,z6]),(0,[z28,z225,z9,z3,z4,z5]),(0,[z28,z1,z9,z3,z4,z848]),(0,[z1,z18,z9,z3,z4,z816]),(0,[z1,z874,z3,z4,z5,z6]),(0,[z875,z1,z9,z3,z4,z5])],[(0,[z1,z9,z876,z3,z4,z5]),(0,[z125,z1,z9,z3,z4,z5]),(0,[z1,z9,z147,z369,z4,z5]),(0,[z7,z370,z9,z3,z4,z5]),(0,[z1,z15,z3,z482,z4,z6]),(0,[z251,z1,z18,z9,z19,z6])],[(0,[z1,z9,z3,z877,z5,z6]),(0,[z878,z1,z9,z3,z4,z5]),(0,[z1,z9,z3,z340,z5,z131])],[(0,[z28,z1,z11,z12,z9,z3]),(0,[z1,z15,z184,z3,z4,z6]),(0,[z1,z9,z3,z4,z879,z6]),(0,[z832,z15,z9,z3,z4,z6]),(0,[z1,z18,z9,z3,z4,z382]),(0,[z1,z18,z3,z239,z4,z6])],[(0,[z1,z107,z9,z3,z5,z6]),(0,[z134,z1,z198,z4,z5,z31]),(0,[z1,z3,z731,z4,z5,z6]),(0,[z880,z9,z3,z4,z5,z6])],[(0,[z1,z9,z3,z4,z881,z6]),(0,[z9,z742,z124,z4,z5,z6]),(0,[z1,z9,z3,z4,z5,z882]),(0,[z134,z1,z15,z3,z4,z31]),(0,[z1,z9,z738,z194,z4,z6])]],
   [[(0,[z7,z1,z9,z3,z37,z4]),(0,[z1,z387,z9,z286,z4,z6]),(0,[z1,z9,z3,z883,z4,z6])],[(0,[z412,z1,z15,z9,z3,z4]),(0,[z1,z9,z3,z4,z884,z6]),(0,[z1,z15,z9,z3,z263,z4]),(0,[z7,z510,z9,z3,z4,z5])],[(0,[z1,z9,z3,z4,z5,z885]),(0,[z1,z18,z132,z9,z3,z6]),(0,[z1,z9,z3,z4,z886,z6]),(0,[z1,z9,z887,z3,z4,z6]),(0,[z1,z15,z351,z3,z4,z6]),(0,[z1,z888,z9,z3,z4,z6]),(0,[z1,z9,z3,z4,z889,z6]),(0,[z82,z1,z3,z122,z4,z376]),(0,[z1,z890,z3,z4,z5,z6])],[(0,[z1,z15,z9,z3,z4,z6]),(0,[z891,z1,z9,z3,z4,z5]),(0,[z1,z9,z3,z4,z892,z6]),(0,[z893,z15,z9,z3,z4,z6]),(0,[z894,z1,z9,z3,z4,z5])],[(0,[z412,z1,z107,z9,z3,z5]),(0,[z1,z9,z3,z4,z895,z6]),(0,[z1,z18,z9,z3,z4,z150]),(0,[z530,z1,z9,z3,z246,z5]),(0,[z1,z9,z710,z3,z4,z6])],[(0,[z65,z283,z104,z3,z4,z6]),(0,[z7,z15,z9,z3,z4,z57]),(0,[z7,z1,z334,z9,z3,z4]),(0,[z1,z18,z9,z3,z4,z896]),(0,[z1,z897,z9,z3,z4,z6])],[(0,[z207,z9,z3,z90,z5,z6]),(0,[z134,z1,z423,z198,z4,z6])],[(0,[z1,z9,z3,z4,z410,z6]),(0,[z1,z9,z898,z4,z5,z6]),(0,[z9,z3,z4,z5,z899,z6])]],
   [[(0,[z412,z1,z18,z9,z3,z4]),(0,[z1,z9,z500,z151,z4,z5]),(0,[z1,z9,z3,z4,z900,z6]),(0,[z1,z9,z3,z4,z5,z901]),(0,[z77,z134,z28,z9,z4,z5]),(0,[z1,z9,z3,z4,z902,z6]),(0,[z1,z3,z4,z749,z5,z6]),(0,[z903,z1,z9,z3,z4,z5])],[],[(0,[z65,z7,z104,z3,z4,z5]),(0,[z28,z1,z9,z151,z4,z5]),(0,[z28,z1,z9,z3,z4,z410]),(0,[z28,z8,z9,z3,z4,z45]),(0,[z1,z736,z9,z3,z4,z6]),(0,[z1,z88,z3,z4,z5,z83]),(0,[z177,z9,z68,z4,z5,z69])],[(0,[z1,z9,z904,z4,z5,z6]),(0,[z7,z1,z11,z12,z9,z3]),(0,[z1,z9,z3,z4,z5,z31])],[(0,[z1,z9,z3,z4,z905,z6]),(0,[z28,z18,z9,z79,z3,z4]),(0,[z28,z1,z423,z9,z3,z4]),(0,[z1,z15,z59,z3,z146,z6]),(0,[z1,z106,z15,z3,z4,z6]),(0,[z18,z9,z3,z4,z73,z6])],[(0,[z1,z9,z3,z4,z5,z906]),(0,[z1,z15,z506,z3,z4,z6]),(0,[z230,z1,z9,z3,z4,z5]),(0,[z598,z9,z3,z4,z45,z6]),(0,[z1,z9,z3,z777,z5,z6]),(0,[z1,z9,z3,z4,z5,z907]),(0,[z1,z18,z9,z68,z4,z69]),(0,[z1,z9,z3,z10,z5,z131])],[(0,[z1,z491,z15,z3,z4,z6]),(0,[z1,z9,z3,z4,z5,z908]),(0,[z8,z9,z3,z4,z45,z6])],[(0,[z28,z9,z3,z4,z5,z73]),(0,[z909,z1,z9,z3,z4,z5]),(0,[z910,z9,z3,z4,z5,z6])]],
   [[(0,[z28,z1,z9,z87,z3,z4]),(0,[z1,z9,z3,z4,z911,z6]),(0,[z1,z3,z912,z4,z5,z6])],[(0,[z28,z9,z3,z4,z5,z123]),(0,[z1,z9,z3,z4,z5,z913]),(0,[z28,z1,z9,z3,z4,z864]),(0,[z822,z1,z9,z3,z4,z5])],[(0,[z1,z132,z15,z9,z3,z6]),(0,[z412,z1,z132,z9,z3,z5]),(0,[z77,z28,z9,z3,z4,z5]),(0,[z1,z9,z731,z4,z5,z6]),(0,[z1,z9,z100,z738,z4,z6])],[(0,[z785,z104,z3,z4,z5,z6]),(0,[z65,z18,z104,z3,z4,z6]),(0,[z77,z9,z124,z4,z410,z6]),(0,[z1,z184,z3,z4,z40,z6]),(0,[z7,z28,z15,z9,z3,z4]),(0,[z1,z914,z9,z3,z4,z6])],[(0,[z0,z2,z3,z4,z5,z6]),(0,[z1,z9,z3,z4,z728,z6]),(0,[z1,z9,z3,z4,z5,z915]),(0,[z1,z15,z9,z3,z4,z159]),(0,[z28,z98,z15,z9,z3,z4])],[(0,[z321,z1,z9,z3,z301,z5]),(0,[z1,z15,z9,z72,z223,z6]),(0,[z1,z18,z458,z3,z4,z6]),(0,[z1,z916,z9,z3,z4,z6])],[(0,[z53,z7,z1,z9,z100,z4]),(0,[z917,z9,z3,z4,z5,z6]),(0,[z1,z59,z3,z146,z442,z6]),(0,[z1,z3,z732,z4,z5,z6]),(0,[z1,z918,z3,z4,z5,z6])],[(0,[z1,z9,z919,z3,z4,z5]),(0,[z1,z9,z3,z4,z5,z920]),(0,[z1,z9,z921,z3,z4,z5])]],
   [[(0,[z35,z9,z79,z4,z5,z6]),(0,[z7,z1,z9,z3,z4,z410]),(0,[z1,z9,z922,z4,z5,z6])],[(0,[z1,z9,z3,z4,z923,z6]),(0,[z1,z9,z3,z4,z924,z6]),(0,[z28,z1,z349,z9,z3,z4]),(0,[z1,z59,z3,z146,z5,z6]),(0,[z153,z1,z9,z513,z4,z6]),(0,[z1,z88,z3,z4,z274,z83]),(0,[z1,z9,z710,z3,z6,z112])],[(0,[z1,z18,z9,z3,z4,z54]),(0,[z7,z28,z18,z9,z3,z4]),(0,[z7,z1,z423,z9,z3,z4])],[(0,[z251,z7,z1,z9,z19,z5]),(0,[z1,z15,z425,z3,z4,z6])],[(0,[z925,z1,z9,z3,z4,z5]),(0,[z412,z1,z283,z9,z3,z4]),(0,[z1,z9,z3,z10,z299,z5]),(0,[z7,z282,z9,z3,z4,z5])],[(0,[z1,z283,z9,z3,z4,z6]),(0,[z207,z408,z9,z3,z90,z5]),(0,[z28,z1,z185,z3,z5,z60]),(0,[z926,z1,z9,z3,z4,z5]),(0,[z7,z9,z3,z4,z5,z73]),(0,[z1,z9,z3,z4,z5,z927]),(0,[z177,z15,z9,z3,z4,z6]),(0,[z928,z9,z3,z4,z5,z6])],[(0,[z929,z1,z9,z3,z4,z5]),(0,[z1,z9,z3,z4,z5,z930]),(0,[z306,z1,z9,z369,z4,z5]),(0,[z7,z1,z9,z87,z3,z4])],[(0,[z1,z132,z9,z151,z5,z6]),(0,[z1,z9,z3,z931,z4,z5]),(0,[z1,z9,z3,z932,z4,z5]),(0,[z933,z1,z9,z3,z4,z5]),(0,[z28,z1,z9,z3,z4,z165]),(0,[z934,z9,z3,z4,z5,z6]),(0,[z1,z15,z9,z3,z4,z381]),(0,[z1,z9,z3,z4,z5,z935])]],
   [[(0,[z1,z936,z9,z3,z4,z6]),(0,[z937,z9,z3,z4,z5,z6])],[(0,[z65,z206,z104,z3,z4,z6]),(0,[z9,z3,z4,z5,z771,z29]),(0,[z1,z9,z3,z4,z938,z6])],[(0,[z9,z79,z4,z5,z486,z6]),(0,[z1,z9,z3,z4,z939,z5]),(0,[z7,z1,z9,z3,z4,z768])],[(0,[z153,z1,z15,z3,z4,z6]),(1,[z1,z9,z781,z4,z5])],[],[(0,[z1,z940,z3,z4,z5,z6]),(0,[z1,z9,z3,z4,z150,z5]),(0,[z941,z9,z3,z4,z5,z6]),(0,[z942,z9,z3,z4,z5,z6]),(0,[z1,z39,z15,z3,z4,z6]),(0,[z1,z18,z184,z3,z4,z6])],[(0,[z418,z1,z15,z3,z4,z6]),(0,[z28,z9,z3,z4,z5,z771]),(0,[z1,z17,z9,z3,z562,z6])],[(0,[z65,z104,z3,z4,z5,z6]),(0,[z1,z9,z3,z4,z78,z6]),(0,[z7,z1,z349,z9,z3,z4]),(0,[z1,z9,z194,z295,z4,z6]),(0,[z943,z9,z3,z4,z5,z6])]],
   [[(0,[z1,z9,z944,z3,z4,z6]),(0,[z8,z9,z3,z4,z743,z6]),(0,[z1,z945,z9,z3,z4,z6]),(0,[z1,z3,z239,z4,z5,z6])],[(0,[z1,z107,z9,z500,z3,z5]),(0,[z1,z18,z9,z3,z263,z4]),(0,[z1,z946,z3,z4,z5,z6]),(0,[z1,z9,z3,z947,z4,z6]),(0,[z1,z9,z3,z4,z5,z152]),(0,[z28,z9,z3,z554,z4,z5]),(0,[z1,z9,z948,z3,z4,z5]),(0,[z1,z3,z949,z4,z5,z6])],[(0,[z1,z245,z3,z122,z4,z5]),(0,[z7,z1,z85,z86,z4,z5]),(0,[z950,z1,z9,z3,z4,z5]),(0,[z201,z378,z9,z3,z4,z6]),(0,[z1,z145,z9,z3,z4,z92])],[(0,[z1,z18,z9,z3,z4,z6]),(1,[z9,z3,z4,z5,z771]),(0,[z7,z1,z185,z3,z5,z60]),(0,[z7,z9,z3,z4,z5,z677]),(0,[z134,z1,z15,z198,z4,z6]),(0,[z1,z721,z9,z3,z4,z6])],[(0,[z65,z500,z104,z3,z4,z5]),(0,[z1,z9,z3,z4,z5,z951]),(0,[z313,z9,z3,z4,z45,z6]),(0,[z1,z9,z33,z4,z176,z6]),(0,[z82,z1,z3,z122,z4,z5]),(0,[z1,z952,z9,z3,z4,z6])],[(0,[z1,z9,z3,z4,z953,z6]),(0,[z77,z28,z9,z369,z4,z5]),(0,[z7,z1,z9,z3,z4,z165]),(0,[z1,z3,z239,z4,z227,z6]),(0,[z802,z15,z9,z3,z4,z6]),(0,[z1,z9,z514,z3,z4,z165]),(0,[z133,z177,z9,z3,z4,z5])],[(0,[z28,z58,z9,z3,z4,z5]),(0,[z1,z184,z12,z3,z4,z6])],[(0,[z28,z1,z9,z3,z4,z78]),(0,[z1,z9,z3,z4,z5,z954])]],
   [[(0,[z1,z9,z3,z4,z5,z955]),(0,[z28,z9,z332,z3,z4,z5])],[(0,[z1,z9,z3,z4,z5,z180]),(0,[z1,z132,z9,z500,z3,z5]),(0,[z1,z56,z9,z3,z4,z5]),(0,[z28,z1,z15,z9,z3,z4]),(0,[z1,z3,z732,z4,z5,z83]),(0,[z956,z9,z3,z4,z5,z6])],[(0,[z1,z9,z3,z4,z957,z6]),(0,[z98,z9,z3,z4,z40,z6]),(0,[z1,z865,z9,z3,z4,z6]),(0,[z28,z9,z3,z4,z5,z702]),(0,[z134,z1,z18,z198,z4,z6])],[(0,[z1,z9,z958,z4,z5,z6]),(0,[z77,z9,z124,z4,z78,z6]),(0,[z28,z9,z3,z4,z38,z5]),(0,[z7,z9,z3,z4,z5,z604]),(0,[z1,z9,z3,z4,z5,z959]),(0,[z1,z9,z3,z4,z5,z740]),(0,[z1,z15,z88,z3,z4,z83])],[(0,[z1,z15,z9,z3,z4,z280]),(0,[z1,z960,z3,z4,z5,z6]),(0,[z7,z9,z3,z4,z5,z771]),(0,[z1,z15,z638,z3,z4,z6])],[(0,[z134,z1,z37,z198,z4,z6]),(0,[z153,z1,z184,z3,z4,z6])],[(0,[z1,z9,z961,z3,z5,z6]),(0,[z1,z9,z3,z4,z962,z5]),(0,[z1,z15,z248,z3,z4,z6]),(0,[z1,z9,z781,z68,z4,z5])],[(0,[z9,z3,z90,z787,z5,z6]),(0,[z1,z9,z3,z4,z5,z771]),(0,[z1,z9,z3,z4,z5,z963]),(0,[z312,z1,z15,z3,z4,z6]),(0,[z251,z1,z9,z762,z5,z6])]],
   [[(0,[z9,z3,z742,z4,z5,z6]),(0,[z28,z1,z18,z9,z3,z4]),(0,[z934,z15,z9,z3,z4,z6]),(0,[z1,z964,z9,z3,z4,z5])],[(0,[z1,z206,z9,z3,z4,z6]),(0,[z103,z186,z9,z3,z4,z6])],[(0,[z412,z1,z206,z9,z3,z4]),(0,[z28,z15,z9,z3,z4,z29]),(0,[z99,z1,z3,z122,z4,z5])],[(0,[z412,z1,z9,z3,z4,z5]),(0,[z1,z965,z9,z3,z4,z6]),(0,[z1,z966,z9,z3,z5,z6]),(0,[z1,z967,z9,z3,z5,z6]),(0,[z9,z3,z4,z5,z73,z6]),(0,[z1,z9,z3,z968,z4,z5]),(0,[z969,z1,z9,z3,z4,z5])],[(0,[z1,z9,z970,z3,z4,z5]),(0,[z0,z785,z3,z4,z5,z6]),(0,[z136,z15,z9,z3,z23,z6]),(0,[z1,z15,z518,z3,z4,z6])],[(0,[z7,z1,z9,z3,z4,z78]),(0,[z28,z9,z3,z797,z4,z5]),(0,[z28,z1,z945,z9,z3,z4]),(0,[z28,z1,z3,z239,z4,z5]),(0,[z1,z18,z9,z72,z223,z6]),(0,[z1,z971,z9,z3,z4,z5]),(0,[z1,z11,z9,z710,z3,z6])],[(0,[z1,z972,z9,z3,z5,z6]),(0,[z28,z570,z9,z3,z4,z5])],[(0,[z973,z1,z9,z3,z4,z5]),(0,[z1,z18,z364,z3,z4,z6]),(0,[z7,z1,z15,z9,z3,z4])]],
   [[(0,[z1,z18,z9,z3,z236,z4]),(0,[z1,z974,z9,z3,z4,z6]),(0,[z1,z9,z3,z4,z975,z5])],[(0,[z28,z1,z9,z3,z4,z376]),(0,[z1,z15,z9,z3,z4,z834]),(0,[z1,z12,z9,z3,z635,z6])],[(0,[z28,z1,z132,z9,z3,z5]),(0,[z7,z1,z107,z9,z3,z5]),(0,[z28,z9,z3,z472,z4,z5]),(0,[z134,z1,z3,z37,z4,z6]),(0,[z1,z9,z3,z976,z4,z5]),(0,[z1,z9,z3,z4,z5,z977])],[(0,[z1,z978,z9,z3,z5,z6]),(0,[z1,z9,z979,z3,z5,z6]),(0,[z28,z1,z940,z3,z4,z5]),(0,[z1,z9,z3,z4,z980,z6]),(0,[z1,z9,z3,z4,z221,z102]),(0,[z1,z9,z781,z3,z4,z5]),(0,[z1,z9,z75,z4,z5,z69])],[(0,[z9,z3,z4,z743,z5,z6]),(0,[z1,z9,z3,z4,z5,z981]),(0,[z1,z85,z87,z86,z4,z6]),(0,[z1,z18,z9,z3,z4,z761]),(0,[z1,z819,z9,z3,z10,z5])],[(0,[z395,z1,z9,z3,z4,z221]),(0,[z1,z9,z738,z4,z5,z6]),(1,[z1,z819,z9,z3,z5])],[(0,[z1,z982,z9,z3,z4,z6]),(0,[z7,z1,z18,z9,z3,z4]),(0,[z28,z277,z9,z3,z4,z5]),(0,[z550,z1,z9,z295,z4,z6]),(0,[z1,z9,z3,z4,z5,z983]),(0,[z1,z18,z9,z514,z3,z4]),(0,[z1,z9,z3,z4,z984,z6])],[(0,[z1,z18,z9,z3,z4,z381]),(0,[z1,z9,z3,z985,z4,z6]),(0,[z1,z9,z3,z4,z986,z6]),(0,[z1,z9,z3,z987,z4,z6])]],
   [[(0,[z77,z28,z9,z79,z4,z5]),(0,[z1,z18,z9,z3,z4,z769]),(0,[z1,z3,z988,z4,z5,z6])],[(0,[z1,z989,z9,z3,z5,z6]),(0,[z35,z9,z79,z4,z5,z280]),(0,[z7,z450,z9,z3,z4,z5])],[(0,[z1,z15,z9,z255,z3,z4]),(0,[z627,z1,z15,z9,z3,z4]),(0,[z414,z1,z9,z100,z4,z6]),(0,[z1,z86,z3,z985,z4,z6]),(0,[z1,z9,z3,z4,z52,z270])],[(0,[z1,z132,z206,z9,z3,z6]),(0,[z1,z9,z3,z4,z990,z6]),(0,[z7,z1,z3,z239,z4,z5]),(0,[z179,z1,z9,z3,z428,z6])],[(0,[z28,z1,z283,z9,z3,z4]),(0,[z1,z991,z3,z4,z5,z6]),(0,[z14,z28,z9,z3,z4,z40]),(0,[z28,z545,z9,z3,z4,z5]),(0,[z992,z1,z9,z3,z4,z5]),(0,[z53,z1,z9,z513,z4,z6]),(0,[z1,z9,z993,z3,z4,z6]),(0,[z1,z994,z9,z3,z5,z6]),(0,[z1,z995,z3,z4,z5,z6])],[(0,[z1,z996,z9,z3,z4,z6]),(0,[z1,z9,z3,z4,z997,z6]),(0,[z7,z28,z9,z3,z4,z5]),(0,[z28,z1,z851,z3,z4,z5]),(0,[z134,z1,z15,z295,z4,z6]),(0,[z1,z9,z3,z91,z428,z6])],[(0,[z28,z1,z9,z3,z4,z116]),(0,[z1,z9,z3,z797,z4,z5]),(0,[z28,z98,z9,z3,z4,z5]),(0,[z1,z9,z3,z998,z4,z5]),(0,[z99,z1,z15,z3,z4,z6])],[(0,[z65,z412,z104,z3,z4,z5]),(0,[z8,z9,z3,z4,z159,z45]),(0,[z7,z1,z9,z3,z4,z376]),(0,[z1,z9,z72,z223,z5,z6])]],
   [[(0,[z7,z1,z132,z9,z3,z5]),(0,[z1,z167,z9,z3,z553,z5]),(0,[z999,z9,z3,z4,z5,z6]),(0,[z1,z9,z147,z781,z4,z5])],[(0,[z1,z9,z1000,z3,z4,z5]),(0,[z627,z1,z18,z9,z3,z4]),(0,[z669,z28,z9,z3,z4,z5]),(0,[z7,z1,z9,z3,z4,z884]),(0,[z1,z423,z9,z3,z4,z6]),(0,[z1,z59,z608,z3,z146,z6])],[(0,[z1,z15,z408,z9,z3,z4]),(0,[z134,z7,z1,z198,z4,z5]),(0,[z1,z9,z3,z4,z1001,z6]),(0,[z1,z15,z3,z4,z6,z114])],[(0,[z1,z1002,z9,z3,z4,z6]),(0,[z7,z703,z9,z3,z4,z5]),(0,[z1,z1003,z3,z4,z5,z6])],[(0,[z565,z1,z9,z500,z4,z5]),(0,[z1,z9,z3,z4,z5,z1004]),(0,[z1,z59,z532,z3,z5,z6]),(0,[z1,z9,z3,z4,z1005,z6]),(0,[z1,z9,z3,z4,z5,z1006]),(0,[z1,z1007,z9,z3,z4,z6])],[(0,[z0,z2,z3,z4,z116,z6]),(0,[z1,z9,z3,z4,z1008,z6]),(0,[z129,z1,z9,z3,z246,z5]),(0,[z1,z3,z737,z5,z60,z6]),(0,[z1,z9,z762,z223,z5,z6])],[(0,[z1,z9,z3,z770,z5,z6]),(0,[z77,z15,z9,z124,z4,z6]),(0,[z77,z9,z288,z4,z5,z6]),(0,[z1,z9,z3,z37,z4,z6]),(0,[z1,z18,z15,z3,z4,z6]),(0,[z1,z819,z9,z3,z4,z5])],[(0,[z1,z9,z3,z1009,z5,z6]),(0,[z1,z15,z284,z3,z4,z6]),(0,[z98,z120,z9,z3,z4,z6]),(0,[z232,z1,z9,z3,z47,z6])]],
   [[(0,[z1,z9,z3,z4,z1010,z6]),(0,[z1,z1011,z9,z3,z4,z6]),(0,[z134,z1,z15,z3,z4,z6]),(0,[z1012,z9,z3,z4,z5,z6]),(0,[z1,z9,z194,z4,z176,z6])],[(0,[z1,z86,z3,z37,z4,z6]),(0,[z1,z9,z72,z223,z165,z6]),(0,[z1,z9,z3,z4,z1013,z6]),(0,[z1014,z9,z3,z4,z5,z6])],[(0,[z7,z1,z283,z9,z3,z4]),(0,[z1,z107,z9,z151,z5,z6]),(1,[z9,z3,z4,z743,z6]),(0,[z667,z28,z9,z3,z4,z5]),(0,[z289,z1,z9,z3,z4,z137]),(0,[z1,z1015,z9,z3,z4,z6]),(0,[z880,z15,z9,z3,z4,z6]),(0,[z1016,z1,z9,z3,z4,z5]),(0,[z1,z9,z1017,z4,z5,z6])],[(0,[z0,z15,z2,z3,z4,z6]),(0,[z136,z7,z9,z3,z23,z5]),(0,[z1,z9,z3,z4,z1018,z5]),(0,[z28,z9,z166,z3,z4,z5]),(1,[z1,z3,z737,z5,z6]),(0,[z158,z1,z9,z3,z4,z212]),(0,[z1,z18,z88,z3,z4,z83]),(0,[z1019,z9,z3,z4,z5,z6]),(0,[z1,z9,z710,z3,z5,z6])],[(0,[z65,z565,z104,z4,z5,z6]),(0,[z565,z7,z1,z9,z4,z5]),(0,[z7,z1,z9,z3,z4,z116]),(0,[z566,z1,z9,z3,z299,z5]),(0,[z1,z9,z3,z4,z1020,z6]),(0,[z1021,z1,z9,z3,z4,z5]),(0,[z133,z1,z15,z9,z147,z4]),(0,[z1,z18,z316,z3,z4,z6]),(0,[z1,z1022,z9,z3,z4,z6]),(0,[z1,z9,z3,z91,z6,z112]),(0,[z1,z145,z721,z9,z3,z4])],[(0,[z133,z1,z9,z30,z4,z5]),(0,[z1,z9,z3,z4,z5,z744])],[(0,[z77,z28,z85,z9,z4,z5]),(0,[z1023,z1,z9,z3,z4,z5]),(0,[z1,z15,z171,z3,z4,z6]),(0,[z177,z9,z68,z3,z4,z5])],[(0,[z1,z15,z9,z151,z4,z6]),(0,[z28,z1,z85,z86,z4,z5]),(0,[z1,z9,z3,z1024,z4,z5]),(0,[z1,z1025,z9,z3,z4,z5])]],
   [[(0,[z1,z1026,z3,z4,z5,z6]),(0,[z1,z9,z3,z4,z1027,z6]),(0,[z1,z1028,z9,z3,z4,z6])],[(0,[z1,z9,z3,z1029,z5,z6]),(0,[z1,z9,z3,z301,z5,z131]),(0,[z1,z9,z1030,z4,z5,z6]),(0,[z1,z9,z3,z47,z6,z112]),(0,[z9,z3,z4,z5,z1031,z6]),(0,[z1,z819,z9,z3,z5,z6])],[],[(0,[z1,z9,z3,z4,z1032,z6]),(0,[z1,z9,z3,z4,z5,z1033]),(0,[z1,z9,z3,z4,z1034,z6]),(0,[z35,z15,z9,z79,z4,z6]),(0,[z1,z3,z4,z737,z5,z6]),(0,[z1,z3,z146,z737,z5,z6]),(0,[z1035,z1,z9,z3,z4,z5]),(0,[z133,z1,z18,z9,z147,z4])],[(0,[z136,z18,z9,z3,z23,z6]),(0,[z537,z1,z495,z3,z4,z5])],[(0,[z28,z35,z9,z79,z4,z5]),(0,[z9,z3,z4,z5,z57,z280]),(0,[z1,z9,z1036,z3,z4,z6]),(0,[z1,z15,z245,z3,z4,z6]),(0,[z1037,z1,z9,z3,z4,z5]),(0,[z1,z9,z3,z4,z52,z102])],[(0,[z1,z9,z1038,z3,z4,z5]),(0,[z1,z9,z3,z4,z743,z6]),(0,[z1,z1039,z9,z3,z4,z5]),(0,[z1,z9,z3,z4,z1040,z6]),(0,[z1,z9,z3,z1041,z4,z6]),(1,[z1,z9,z738,z4,z6])],[(0,[z1,z1042,z9,z3,z5,z6]),(0,[z1,z9,z3,z4,z1043,z5]),(0,[z1,z1044,z9,z3,z4,z6]),(0,[z28,z1,z9,z898,z4,z5]),(0,[z567,z28,z9,z3,z4,z5]),(0,[z28,z1,z15,z3,z4,z114]),(0,[z1,z15,z9,z3,z4,z31]),(0,[z1,z9,z3,z4,z1045,z6]),(0,[z1,z9,z3,z1046,z4,z5])]],
   [[(0,[z1,z9,z3,z4,z5,z1047]),(0,[z1,z9,z3,z4,z1048,z6]),(0,[z1049,z1,z9,z3,z4,z5]),(0,[z53,z1,z184,z3,z4,z6]),(0,[z1,z167,z9,z3,z411,z5])],[(0,[z1,z9,z3,z263,z4,z5]),(0,[z26,z1,z9,z338,z4,z5]),(0,[z1050,z9,z3,z4,z5,z6]),(0,[z1051,z1,z15,z9,z3,z4]),(0,[z1,z9,z100,z286,z4,z6]),(0,[z1,z88,z3,z732,z4,z5])],[(0,[z28,z1,z206,z9,z3,z4]),(0,[z1052,z1,z9,z3,z4,z5]),(0,[z28,z9,z397,z3,z4,z5]),(0,[z28,z1,z9,z194,z4,z176]),(0,[z28,z1,z9,z3,z91,z112]),(0,[z1053,z1,z9,z4,z5,z6]),(0,[z1,z9,z147,z690,z4,z5])],[(0,[z1,z9,z3,z4,z712,z5])],[(0,[z1,z1054,z9,z3,z4,z6]),(0,[z7,z1,z9,z3,z4,z1055]),(0,[z1,z9,z3,z4,z5,z780]),(0,[z1,z266,z15,z3,z4,z6]),(0,[z1,z18,z600,z3,z4,z6])],[(0,[z14,z9,z3,z4,z40,z152]),(0,[z82,z1,z111,z3,z4,z5]),(0,[z1,z185,z15,z3,z60,z6]),(0,[z53,z1,z9,z738,z4,z6]),(0,[z1,z9,z3,z1056,z4,z5])],[],[(1,[z9,z742,z4,z5,z6]),(0,[z1,z9,z3,z4,z1057,z5])]],
   [[(0,[z28,z1,z1058,z3,z4,z5]),(0,[z7,z18,z9,z3,z4,z57]),(0,[z1,z9,z3,z1059,z4,z6]),(0,[z1,z15,z9,z3,z4,z915]),(0,[z1,z167,z819,z9,z3,z5])],[(0,[z1,z9,z3,z1060,z5,z6]),(0,[z8,z378,z9,z3,z4,z6]),(0,[z1,z15,z118,z3,z4,z6])],[(0,[z1,z18,z9,z255,z3,z4]),(0,[z28,z1,z15,z495,z3,z4]),(0,[z1,z15,z9,z3,z10,z131])],[(0,[z7,z35,z9,z79,z4,z5]),(0,[z1,z673,z15,z3,z4,z6]),(0,[z28,z564,z9,z3,z4,z5]),(0,[z134,z1,z198,z4,z5,z381])],[(0,[z648,z28,z9,z3,z4,z5]),(0,[z1,z9,z3,z4,z5,z1061]),(0,[z134,z1,z15,z3,z4,z381]),(0,[z1,z15,z9,z800,z4,z6]),(0,[z1,z9,z71,z3,z4,z382])],[(0,[z77,z7,z9,z124,z4,z5]),(0,[z35,z9,z255,z79,z4,z5]),(0,[z207,z15,z9,z3,z90,z6]),(0,[z7,z1,z15,z3,z4,z114]),(0,[z1,z1062,z9,z3,z4,z6]),(0,[z1063,z9,z3,z4,z5,z6])],[(0,[z1,z1064,z9,z3,z4,z6]),(0,[z136,z230,z9,z3,z23,z5]),(0,[z1,z9,z3,z4,z1055,z6]),(0,[z1,z9,z3,z4,z52,z471]),(0,[z28,z9,z3,z4,z379,z5]),(0,[z1,z1065,z9,z3,z4,z6]),(0,[z134,z7,z1,z15,z3,z4]),(0,[z1066,z9,z3,z4,z5,z6])],[(0,[z28,z1,z107,z9,z3,z5]),(0,[z1,z9,z3,z4,z5,z1067]),(0,[z1,z18,z59,z3,z146,z6]),(0,[z1,z3,z4,z749,z6,z114]),(0,[z1,z721,z9,z3,z4,z5])]],
   [[(0,[z7,z1,z206,z9,z3,z4]),(0,[z565,z1,z15,z9,z4,z6]),(0,[z1,z9,z3,z4,z1068,z6]),(0,[z28,z1,z1026,z3,z4,z5]),(0,[z28,z1,z9,z1069,z4,z5]),(0,[z7,z586,z9,z3,z4,z5]),(0,[z7,z1,z9,z194,z4,z176]),(0,[z7,z1,z9,z3,z91,z112])],[(0,[z7,z1,z9,z3,z4,z5]),(0,[z9,z785,z3,z4,z5,z6]),(0,[z1,z283,z9,z151,z4,z6]),(0,[z28,z1,z9,z3,z4,z353]),(0,[z1,z9,z1070,z3,z4,z5]),(0,[z928,z15,z9,z3,z4,z6]),(0,[z1,z15,z3,z621,z4,z6]),(0,[z1,z9,z3,z4,z5,z382])],[(0,[z1,z15,z576,z3,z4,z6]),(0,[z1,z548,z15,z3,z4,z6]),(0,[z1,z15,z3,z4,z6,z647]),(0,[z158,z1,z145,z9,z3,z4])],[(0,[z65,z28,z104,z3,z4,z5]),(0,[z0,z2,z3,z236,z4,z5]),(0,[z1,z9,z742,z4,z5,z6]),(0,[z1,z15,z3,z374,z4,z6]),(0,[z1,z3,z1071,z4,z5,z6]),(0,[z1,z1072,z9,z3,z4,z6])],[(0,[z28,z9,z115,z3,z4,z5]),(0,[z1073,z1,z9,z3,z4,z5])],[(0,[z1,z9,z3,z4,z5,z1074]),(0,[z1075,z1,z9,z3,z4,z5]),(0,[z28,z1,z9,z72,z223,z5]),(0,[z1,z349,z9,z3,z4,z6]),(0,[z1,z1076,z9,z3,z4,z5])],[(0,[z1,z85,z284,z4,z5,z6]),(1,[z1,z3,z732,z4,z5])],[(0,[z565,z1,z18,z9,z4,z6]),(0,[z1,z18,z9,z3,z4,z159]),(0,[z669,z9,z3,z4,z40,z6])]],
   [[(0,[z77,z329,z9,z4,z5,z6]),(0,[z207,z561,z9,z3,z5,z6]),(0,[z1,z15,z964,z9,z3,z4]),(0,[z1,z9,z3,z1077,z5,z6])],[(0,[z1,z9,z1078,z4,z5,z6]),(0,[z0,z2,z3,z4,z76,z6]),(0,[z28,z1,z960,z3,z4,z5]),(0,[z1,z9,z3,z4,z5,z896]),(0,[z1,z9,z3,z4,z5,z1079]),(0,[z1080,z1,z9,z3,z4,z5])],[(0,[z1,z9,z3,z4,z1081,z6]),(0,[z108,z28,z9,z3,z4,z5]),(0,[z1,z9,z3,z4,z1082,z6])],[(0,[z28,z177,z9,z3,z4,z5]),(0,[z1,z9,z3,z4,z1083,z6]),(0,[z1,z1084,z9,z3,z4,z6]),(0,[z1,z15,z3,z985,z4,z6]),(0,[z1,z15,z3,z355,z4,z6]),(0,[z1,z9,z3,z4,z165,z382])],[(0,[z1,z9,z1085,z4,z5,z6]),(0,[z627,z1,z9,z3,z4,z5])],[(0,[z1,z15,z9,z3,z4,z152]),(0,[z9,z3,z4,z5,z1086,z6]),(0,[z1,z9,z1087,z4,z5,z6]),(0,[z1,z15,z33,z3,z4,z6]),(0,[z1,z9,z3,z4,z376,z6]),(0,[z82,z1,z349,z3,z122,z4]),(0,[z177,z9,z3,z4,z5,z131]),(0,[z1,z1088,z9,z3,z4,z6])],[(0,[z65,z785,z3,z4,z5,z6]),(0,[z1,z9,z1089,z3,z4,z5]),(0,[z1,z107,z206,z9,z3,z6]),(0,[z170,z1,z9,z3,z4,z528]),(0,[z1,z9,z1090,z3,z4,z6]),(0,[z1,z9,z781,z4,z5,z6])],[(0,[z1,z18,z9,z151,z4,z6]),(0,[z53,z28,z1,z9,z100,z4]),(0,[z7,z1,z9,z3,z4,z353]),(0,[z313,z241,z9,z3,z4,z6]),(0,[z1,z9,z3,z4,z1091,z6])]],
   [[(0,[z1,z9,z3,z1092,z5,z6]),(0,[z1,z9,z1093,z4,z5,z6]),(0,[z177,z18,z9,z3,z4,z6])],[(0,[z28,z598,z9,z3,z4,z5]),(0,[z7,z1,z9,z3,z4,z763]),(0,[z1,z9,z762,z3,z5,z6])],[(0,[z1,z1094,z3,z4,z5,z6]),(1,[z9,z3,z787,z5,z6]),(0,[z1095,z1,z9,z3,z4,z5])],[(0,[z1,z9,z1096,z3,z4,z6]),(0,[z1,z15,z3,z4,z218,z6]),(0,[z7,z1,z9,z72,z223,z5]),(0,[z1097,z1,z9,z3,z4,z5]),(0,[z1098,z9,z3,z4,z5,z6])],[(0,[z1,z1099,z9,z3,z4,z6]),(0,[z1,z18,z314,z3,z4,z6]),(0,[z251,z28,z1,z9,z19,z5]),(0,[z1,z9,z338,z4,z5,z69]),(0,[z1,z1100,z9,z3,z4,z6]),(0,[z1101,z1,z9,z3,z4,z5])],[(0,[z1,z9,z3,z4,z1102,z6]),(0,[z1,z15,z9,z3,z4,z180]),(0,[z1,z3,z1103,z4,z5,z6]),(0,[z1,z9,z1104,z4,z5,z6]),(0,[z1,z15,z9,z3,z4,z1061]),(0,[z1105,z1,z9,z4,z5,z6])],[(0,[z1,z9,z3,z4,z5,z1106]),(0,[z1,z9,z1107,z4,z5,z6])],[(0,[z1,z9,z3,z1108,z4,z6]),(0,[z1,z9,z3,z4,z1109,z6]),(0,[z1,z9,z759,z4,z5,z6])]],
   [[(0,[z1,z9,z3,z4,z1110,z6]),(0,[z14,z9,z3,z4,z743,z6]),(0,[z28,z1,z9,z3,z4,z1068]),(0,[z1,z9,z3,z1111,z5,z6])],[(0,[z1,z9,z3,z1112,z5,z6]),(0,[z7,z177,z9,z3,z4,z5]),(0,[z1,z18,z9,z3,z4,z907]),(0,[z1,z9,z1113,z3,z4,z6])],[(0,[z1,z9,z3,z4,z5,z1114]),(0,[z1,z140,z3,z4,z5,z83]),(0,[z1,z15,z9,z3,z4,z382]),(0,[z1,z247,z9,z33,z4,z6]),(0,[z1,z12,z9,z3,z320,z6])],[(0,[z565,z1,z283,z9,z4,z6]),(0,[z1,z9,z3,z4,z5,z1115]),(0,[z77,z28,z9,z3,z4,z78]),(0,[z28,z1,z9,z3,z4,z274]),(0,[z1,z9,z3,z4,z1116,z6]),(0,[z1,z9,z3,z4,z1117,z6])],[(0,[z28,z1,z18,z15,z3,z4]),(0,[z134,z1,z295,z4,z5,z6]),(0,[z1,z1118,z9,z3,z5,z6]),(0,[z1,z9,z3,z4,z1119,z6]),(0,[z1,z18,z61,z3,z4,z6])],[(0,[z1,z206,z9,z151,z4,z6]),(0,[z1,z1120,z9,z3,z4,z6])],[(0,[z1,z9,z3,z4,z5,z54]),(0,[z1,z9,z3,z787,z5,z6]),(0,[z28,z1,z15,z86,z3,z4]),(0,[z28,z451,z9,z3,z4,z5]),(0,[z9,z3,z4,z5,z771,z6]),(0,[z15,z9,z3,z4,z73,z6])],[(0,[z412,z1,z9,z151,z4,z5]),(0,[z1,z9,z3,z4,z1121,z5]),(0,[z1122,z1,z9,z3,z4,z5]),(0,[z28,z9,z3,z686,z4,z5])]],
   [[(0,[z602,z1,z245,z3,z4,z5]),(0,[z7,z1,z936,z9,z3,z4])],[],[(0,[z28,z9,z79,z3,z4,z5]),(0,[z14,z186,z9,z3,z4,z6]),(0,[z28,z1,z9,z3,z4,z789]),(0,[z134,z1,z198,z4,z5,z6]),(0,[z1,z18,z9,z3,z10,z131])],[],[(0,[z1,z9,z3,z4,z873,z6]),(0,[z1,z85,z86,z4,z5,z6]),(0,[z1,z9,z3,z4,z1123,z6])],[(0,[z1,z9,z3,z4,z137,z102]),(0,[z1,z9,z1124,z3,z4,z5]),(0,[z82,z1,z15,z3,z122,z4]),(0,[z129,z1,z15,z167,z9,z3]),(0,[z1,z9,z3,z1125,z4,z6])],[(0,[z0,z2,z3,z4,z5,z180]),(0,[z28,z207,z9,z3,z90,z5]),(0,[z1,z184,z3,z4,z45,z6]),(0,[z1,z9,z3,z234,z6,z112]),(0,[z1,z1126,z3,z4,z5,z6]),(0,[z1,z9,z1127,z3,z4,z6])],[(0,[z1,z1128,z9,z3,z4,z6]),(0,[z1,z18,z9,z3,z4,z280]),(0,[z197,z1,z9,z288,z4,z5]),(0,[z28,z1,z608,z9,z3,z4])]],
   [[(0,[z1,z42,z9,z3,z635,z6]),(0,[z1,z1129,z9,z3,z4,z6]),(0,[z1,z9,z710,z3,z91,z6])],[(0,[z28,z1,z157,z9,z3,z4]),(0,[z7,z1,z9,z3,z4,z274]),(0,[z1,z9,z3,z4,z1130,z6]),(0,[z1,z85,z86,z4,z227,z6])],[(0,[z7,z1,z18,z15,z3,z4]),(0,[z1,z731,z198,z4,z5,z6]),(0,[z1,z15,z9,z68,z4,z69]),(0,[z1,z9,z71,z3,z4,z6]),(0,[z1,z9,z19,z762,z5,z6])],[(0,[z1,z1131,z9,z3,z4,z6]),(0,[z1,z9,z1069,z4,z5,z6]),(0,[z1,z1132,z9,z3,z4,z6]),(0,[z1,z59,z3,z737,z5,z6]),(0,[z1051,z1,z9,z3,z4,z5]),(0,[z251,z1,z9,z19,z5,z6])],[(0,[z1,z1058,z3,z4,z5,z6]),(0,[z483,z1,z140,z3,z4,z5]),(0,[z7,z1,z15,z86,z3,z4]),(0,[z1,z9,z3,z4,z1133,z6]),(0,[z1,z9,z3,z4,z442,z6]),(0,[z1,z608,z9,z3,z4,z6]),(0,[z82,z1,z18,z3,z122,z4]),(0,[z129,z1,z18,z167,z9,z3])],[(0,[z65,z151,z104,z4,z5,z6]),(0,[z1,z15,z9,z500,z3,z4]),(0,[z1,z9,z1134,z4,z5,z6]),(0,[z1,z1135,z9,z3,z4,z6]),(0,[z35,z9,z742,z4,z5,z6]),(0,[z28,z1,z9,z3,z1060,z5]),(0,[z28,z18,z9,z3,z4,z29]),(0,[z1,z3,z122,z732,z4,z5])],[(0,[z163,z28,z9,z3,z4,z5]),(0,[z1,z9,z3,z823,z5,z6]),(0,[z9,z3,z4,z5,z1136,z6]),(0,[z1,z9,z3,z4,z5,z1137]),(0,[z1,z1138,z9,z3,z4,z6]),(0,[z1,z1139,z3,z4,z5,z6]),(0,[z1,z1140,z9,z3,z4,z6])],[(0,[z1,z9,z3,z4,z5,z6]),(0,[z1,z9,z3,z4,z774,z6]),(0,[z9,z79,z3,z263,z4,z5]),(0,[z337,z1,z9,z3,z4,z471]),(0,[z893,z9,z3,z4,z5,z6]),(0,[z9,z68,z4,z5,z73,z69]),(0,[z1,z1141,z9,z3,z4,z6])]]]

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
theorem pb0 : chunkB SB 1 ((bkA.flatten.flatten.drop 0).take 523) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb1 : chunkB SB 1 ((bkA.flatten.flatten.drop 523).take 521) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb2 : chunkB SB 1 ((bkA.flatten.flatten.drop 1044).take 257) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pbend : ((bkA.flatten.flatten.drop 1301)).isEmpty = true := by
  decide +kernel

theorem windowsB : windowsG (chunkB SB 1) bkA.flatten.flatten 0 [523, 521, 257] = true :=
  windowsG_cons pb0 (windowsG_cons pb1 (windowsG_cons pb2 (windowsG_nil pbend)))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc0 : chunkOK 5 ((bkB.flatten.drop 0).take 107).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc1 : chunkOK 5 ((bkB.flatten.drop 107).take 116).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc2 : chunkOK 5 ((bkB.flatten.drop 223).take 33).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pcend : ((bkB.flatten.drop 256)).isEmpty = true := by
  decide +kernel

theorem windowsC : windowsF 5 bkB.flatten 0 [107, 116, 33] = true :=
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

end PEqualNP.Outside.L_meta_85859

theorem PEqualNP.Outside.L_meta_85859 :
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4008241824 * 2 ^ 32 + 3972063360) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4008241824 * 2 ^ 32 + 3972063360) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_85859.solve