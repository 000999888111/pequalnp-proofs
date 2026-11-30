import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_85081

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
  Nat.testBit (3941132936 * 2 ^ 32 + 3934838784) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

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
  [(0x0083a15b615b7868#64 ++ 0x00041d0adb0adbc3#64 ++ 0xe787e3ffe3fff8fd#64 ++ 0xff3c3f1fff1fffc7#64 : BitVec 256),
   (0xaa384cc5acc5bb04#64 ++ 0x0551c2662d662dd8#64 ++ 0xfa787cc7fcc7ff1e#64 ++ 0xefd3c3e63fe63ff8#64 : BitVec 256),
   (0x545d970717070da2#64 ++ 0x2aa2ecb838b8386d#64 ++ 0xfc7f9f071f071ff7#64 ++ 0x7fe3fcf838f838ff#64 : BitVec 256),
   (0x7f001ae81ae816c1#64 ++ 0x03f800d740d740b6#64 ++ 0x7f801ff81ff81fe7#64 ++ 0xbbfc00ffc0ffc0ff#64 : BitVec 256),
   (0x9feee0001fb6c000#64 ++ 0x9cff770000fdb600#64 ++ 0xbfffe0001fffe007#64 ++ 0xcdffff0000ffff00#64 : BitVec 256),
   (0x1ff77fb6c0000000#64 ++ 0x70ffbbfdb6000000#64 ++ 0xdfffffffe0000018#64 ++ 0x0effffffff000000#64 : BitVec 256)]

def witness : Circuit :=
  ⟨[⟨.or, [0, 1]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [0, 7]⟩, ⟨.and, [6, 2]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [3, 10]⟩, ⟨.and, [9, 11]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [8, 13]⟩, ⟨.or, [14, 12]⟩], 15⟩

def mkw (a b c d : BitVec 64) : W := a ++ b ++ c ++ d

def z0 : W := mkw 0x0083215b60493868 0x0004190adb0249c3 0xc787e3ffe00018f8 0x3e3c3f1fff0000c7

def z1 : W := mkw 0x0083a15b615b7868 0x00041d0adb0adbc3 0xe787e3ffe3fff8fd 0xff3c3f1fff1fffc7

def z2 : W := mkw 0x1ff77fb6c0000000 0x70ffbbfdb6000000 0xdfffffffe0000018 0x0effffffff000000

def z3 : W := mkw 0x545d970717070da2 0x2aa2ecb838b8386d 0xfc7f9f071f071ff7 0x7fe3fcf838f838ff

def z4 : W := mkw 0x7f001ae81ae816c1 0x03f800d740d740b6 0x7f801ff81ff81fe7 0xbbfc00ffc0ffc0ff

def z5 : W := mkw 0x9feee0001fb6c000 0x9cff770000fdb600 0xbfffe0001fffe007 0xcdffff0000ffff00

def z6 : W := mkw 0xaa384cc5acc5bb04 0x0551c2662d662dd8 0xfa787cc7fcc7ff1e 0xefd3c3e63fe63ff8

def z7 : W := mkw 0x00f76516c0000000 0x7007bb28b6000000 0xc7ffe3ffe0000018 0x0e3fff1fff000000

def z8 : W := mkw 0x0019850705070920 0x0000cc2838283849 0xfc7f9f071f071ff7 0x7fe3fcf838f838ff

def z9 : W := mkw 0xaabbeddfeddffb6c 0x0555df6eff6effdb 0xffffffffffffffff 0xffffffffffffffff

def z10 : W := mkw 0xaa384cc5acc5bb04 0x0551c2662d662dd8 0x38781c001cc7ff06 0xe1c3c0e000e63ff8

def z11 : W := mkw 0x00f76516c0000000 0x7007bb28b6000000 0x807fe007e0000018 0x0403ff003f000000

def z12 : W := mkw 0x9fffffb6dfb6c000 0xfcfffffdb6fdb600 0xffffffffffffe01f 0xcfffffffffffff00

def z13 : W := mkw 0xffeefae81ffed6c1 0x9fff77d740fff6b6 0xfffffff81fffffe7 0xffffffffc0ffffff

def z14 : W := mkw 0xa08ba15b6ddffb6c 0x05045d0adb6effdb 0xe787e3ffffffffff 0xff3c3f1fffffffff

def z15 : W := mkw 0x0083a11b411b4868 0x00041d08da08da43 0xe587833f033f18f5 0x7f2c3c19f819f8c7

def z16 : W := mkw 0xaba268e808f8d241 0x955d13474047c692 0x038060f800f8e000 0x801c0307c007c700

def z17 : W := mkw 0xa00800412cc5bb04 0x0500400209662dd8 0xe20060c7fcc7ff1e 0xef1003063fe63ff8

def z18 : W := mkw 0x2a00088008800200 0x0150004400440010 0x18001c001c000702 0x00c000e000e00038

def z19 : W := mkw 0x0082a00001124000 0x0004150000089200 0xa787e00003ffe005 0xcd3c3f00001fff00

def z20 : W := mkw 0x8a2840000c848000 0x0451420000642400 0xba7860001cc7e006 0xcdd3c30000e63f00

def z21 : W := mkw 0x0ba268b0c0000000 0x505d134586000000 0x038060f8e0000008 0x001c0307c7000000

def z22 : W := mkw 0x800800012405a904 0x0400400009202d48 0x000000000007e000 0x4000000000003f00

def z23 : W := mkw 0x7f833bfa5ae816c1 0x03fc19dfd2d740b6 0xff87fffffff81fff 0xbffc3fffffffc0ff

def z24 : W := mkw 0x600080493bfb7ee9 0x0300040249dfdbf7 0x200000001fffffe7 0xf100000000ffffff

def z25 : W := mkw 0x80384445a445b904 0x0401c2222d222dc8 0xe27860c7e0c7f81c 0xef13c3063f063fc0

def z26 : W := mkw 0x1ff7ffbec11a4068 0x70ffbffdf608d203 0xdfffffffe33800f9 0x1effffffff19c007

def z27 : W := mkw 0xffff7ffffeedbfc5 0x77fffbfffff76dfe 0xffffffffffffffff 0xffffffffffffffff

def z28 : W := mkw 0x00f7e55fe15b7868 0x7007bf2aff0adbc3 0xe7ffe3ffe3fff8fd 0xff3fff1fff1fffc7

def z29 : W := mkw 0x145d970617060000 0x28a2ecb830b83000 0xfc7f9f071f070017 0x4fe3fcf838f83800

def z30 : W := mkw 0x8beee0000db6c000 0x9c5f7700006db600 0x83ffe00000ffe000 0xc41fff000007ff00

def z31 : W := mkw 0x5545932a132a04e3 0x2aaa2c9950995027 0x05878338033800e1 0x102c3c19c019c007

def z32 : W := mkw 0x00f7e517e1136828 0x7007bf28bf089b41 0x807fe007e007e018 0x4403ff003f003f00

def z33 : W := mkw 0x0000004020403000 0x0000000201020180 0x020060c0e0c0e008 0x8010030607060700

def z34 : W := mkw 0x8ba2e00009b2c000 0x945d1700004d9600 0xa787e00003ffe005 0xcd3c3f00001fff00

def z35 : W := mkw 0x55001268126814c1 0x02a80093409340a6 0x678003f803f818e5 0xbb3c001fc01fc0c7

def z36 : W := mkw 0x2b0008e808e81241 0x0158004740474092 0x038000f800f80000 0x801c0007c007c000

def z37 : W := mkw 0x1f0000001aa00000 0x00f8000000d50000 0x3f8000001ff80007 0x89fc000000ffc000

def z38 : W := mkw 0x60001ae8004816c1 0x030000d7400240b6 0x40001ff800001fe0 0x320000ffc00000ff

def z39 : W := mkw 0x0000000000000000 0x0000000000000000 0x2780000003f80005 0x893c0000001fc000

def z40 : W := mkw 0x80ffe5070517c922 0xbc07ff283828be49 0x807fe0070007e010 0x4403ff0038003f00

def z41 : W := mkw 0x54459302130204a2 0x2aa22c9810981025 0x04078300030000e1 0x10203c1800180007

def z42 : W := mkw 0xfe7ddfc7bfc7bfa6 0x2ff3eefe3dfe3dfd 0xfe7fffc7ffc7ffff 0xfff3fffe3ffe3fff

def z43 : W := mkw 0x544c920017060480 0x0aa2649000b83024 0xfc7f9f001f071fe7 0x7fe3fcf800f838ff

def z44 : W := mkw 0x0000004120413800 0x00000002090209c0 0x2000000000c7f804 0xe100000000063fc0

def z45 : W := mkw 0x54dfb71f571f4dea 0x2aa6fdb8fab8fa6f 0xfdff9f3f1f3f1ff7 0x7feffcf9f8f9f8ff

def z46 : W := mkw 0x4011170700010da2 0x220088b83800086d 0x40001f0700001ff0 0x320000f8380000ff

def z47 : W := mkw 0x800880001fb6c000 0x8c00440000fdb600 0x200000001fffe007 0xc100000000ffff00

def z48 : W := mkw 0x15c7b37b615b7868 0x70ae3d9bdb0adbc3 0xe787e3ffe3fff8fd 0xff3c3f1fff1fffc7

def z49 : W := mkw 0x009ba55f655f7968 0x0004dd2afb2afbcb 0xffffffffffffffff 0xffffffffffffffff

def z50 : W := mkw 0x7f001ae81ae816c1 0x03f800d740d740b6 0x078003f803f800e1 0x903c001fc01fc007

def z51 : W := mkw 0x0000800101030820 0x0000040008081841 0x20000000030718e5 0x71000000001838c7

def z52 : W := mkw 0x0a384c8584050900 0x0051c2642c202848 0xfa787cc7fc071f1e 0x6fd3c3e63fe038f8

def z53 : W := mkw 0xa00880492ddffb6c 0x05004402496effdb 0x200000001fffffe7 0xf100000000ffffff

def z54 : W := mkw 0x9ffeec849fb6c000 0x9cfff76424fdb600 0xfffffcc7ffffe01f 0xcfffffe63fffff00

def z55 : W := mkw 0xea385eedaccdbfc5 0x0751c2f76d666dfe 0xfa787ffffcc7fffe 0xffd3c3ffffe63fff

def z56 : W := mkw 0x40001228000804c1 0x0200009140004026 0x00000338000000e0 0x10000019c0000007

def z57 : W := mkw 0x1f745ea480000000 0x70fba2f524000000 0x18781c0000000000 0x00c3c0e000000000

def z58 : W := mkw 0xaa38ccc5bff7fb04 0x8d51c6662dffbfd8 0xfa787cc7ffffff1f 0xefd3c3e63ffffff8

def z59 : W := mkw 0x0001810301030820 0x00000c0818081841 0xe4078307030718f5 0x7f203c18381838c7

def z60 : W := mkw 0x2a0008c808c81240 0x0150004640464092 0x7f801ff81ff81fe7 0xbbfc00ffc0ffc0ff

def z61 : W := mkw 0x9fa260001ab0c000 0x94fd130000d58600 0x3f8060001ff8e007 0x89fc030000ffc700

def z62 : W := mkw 0xbfeee8c0bff6f204 0x9dff774605ffb790 0xbfffe0c0ffffe00f 0xcdffff0607ffff00

def z63 : W := mkw 0x1fe7611240000000 0x10ff3b0892000000 0xdfffe3ffe0000018 0x0effff1fff000000

def z64 : W := mkw 0x1f001aa000000000 0x00f800d500000000 0x5f801ff800000000 0x0afc00ffc0000000

def z65 : W := mkw 0x7ff77ffedae816c1 0x73ffbbfff6d740b6 0xfffffffffff81fff 0xbfffffffffffc0ff

def z66 : W := mkw 0x6b001ae808e816c1 0x035800d7404740b6 0x43801ff800f81fe0 0xb21c00ffc007c0ff

def z67 : W := mkw 0x1ff77fb6daa00000 0x70ffbbfdb6d50000 0xfffffffffff8001f 0x8fffffffffffc000

def z68 : W := mkw 0x0ba369b2c0000000 0x505d1b4d96000000 0xc787e3ffe0000018 0x0e3c3f1fff000000

def z69 : W := mkw 0x0083a11361136828 0x00041d089b089b41 0x8007e007e007e018 0x44003f003f003f00

def z70 : W := mkw 0x2a0008c008c01200 0x0150004600460090 0x7a001cc01cc01f06 0xabd000e600e600f8

def z71 : W := mkw 0xfe385ec5bec5bf84 0x07f1c2f62df62dfc 0xfe787fc7ffc7ffff 0xfff3c3fe3ffe3fff

def z72 : W := mkw 0x144c800017060000 0x08a2640000b83000 0xbc7f80001f070007 0x4de3fc0000f83800

def z73 : W := mkw 0x5400120012000480 0x02a0009000900024 0x7c001f001f001fe7 0x3be000f800f800ff

def z74 : W := mkw 0x1fe77bb2c0000000 0x70ff3bdd96000000 0x0787e3f8e0000008 0x003c3f1fc7000000

def z75 : W := mkw 0x5583b33a533a44e9 0x02ac1d99d299d227 0x05878338033800e1 0x102c3c19c019c007

def z76 : W := mkw 0x0a20488080000000 0x0051024404000000 0x020060c0e0000008 0x0010030607000000

def z77 : W := mkw 0x7f5d9fef1fef1fe3 0x2bfaecff78ff78ff 0xffff9fff1fff1ff7 0xfffffcfff8fff8ff

def z78 : W := mkw 0xdffff75f7ffffdea 0xbeffffbafbffffef 0xffffffffffffffff 0xffffffffffffffff

def z79 : W := mkw 0x55001228122804c1 0x02a8009140914026 0x05800338033800e1 0x102c0019c019c007

def z80 : W := mkw 0x0000800001020000 0x0000040000081000 0xa407800003070005 0x4d203c0000183800

def z81 : W := mkw 0x0083a11241124028 0x00041d0892089201 0x0007800000000000 0x00003c0000000000

def z82 : W := mkw 0x0083211240000000 0x0004190892000000 0xc787e3ffe0000018 0x0e3c3f1fff000000

def z83 : W := mkw 0x1f745ea480000000 0x70fba2f524000000 0xda787cc7e0000018 0x0ed3c3e63f000000

def z84 : W := mkw 0x600000481ae816c1 0x0300000240d740b6 0x200000001ff81fe7 0xb100000000ffc0ff

def z85 : W := mkw 0x5ff77fb7c0010da2 0x72ffbbfdbe00086d 0xdfffffffe0001ff8 0x3effffffff0000ff

def z86 : W := mkw 0x0001015b60493868 0x0000080adb0249c3 0x400003ffe00018f8 0x3200001fff0000c7

def z87 : W := mkw 0x80eee0000516c000 0x9c0777000028b600 0x807fe0000007e000 0x4403ff0000003f00

def z88 : W := mkw 0x00111fb6c0000000 0x600088fdb6000000 0x40001fffe0000018 0x020000ffff000000

def z89 : W := mkw 0xbf7c5ea48c848304 0x75fbe2f524642418 0x18781c001c000702 0x00c3c0e000e00038

def z90 : W := mkw 0x1fa27ab0c0000000 0x50fd13d586000000 0x5f807ff8e0000008 0x0afc03ffc7000000

def z91 : W := mkw 0x54c7b35b735b7cea 0x2aa63d9adb9adbe7 0xe787e3ffe3fff8fd 0xff3c3f1fff1fffc7

def z92 : W := mkw 0x1fe6e00001124000 0x10ff370000089200 0xbfffe00003ffe005 0xcdffff00001fff00

def z93 : W := mkw 0x7fdfbfff7fff7feb 0x2bfefdfffbfffbff 0xffffffffffffffff 0xffffffffffffffff

def z94 : W := mkw 0x4019970717070da2 0x2a00ccb838b8386d 0x60001f071f071ff7 0x730000f838f838ff

def z95 : W := mkw 0x0a304c8480000000 0x0051826424000000 0xda787cc7e0000018 0x0ed3c3e63f000000

def z96 : W := mkw 0xbfff7ff7ecc5bb04 0x75fffbffbf662dd8 0xfffffffffcc7ff1e 0xefffffffffe63ff8

def z97 : W := mkw 0xff385eedbeedbfc5 0x07f9c2f76df76dfe 0xfff87fffffffffff 0xffffc3ffffffffff

def z98 : W := mkw 0x40088049375f7dea 0x0a00440249bafbef 0x200000001fffffe7 0xf100000000ffffff

def z99 : W := mkw 0x7f83bbfb7bfb7ee9 0x03fc1ddfdbdfdbf7 0xff87ffffffffffff 0xfffc3fffffffffff

def z100 : W := mkw 0x7ff77fb6daa00681 0x73ffbbfdb6d50034 0xdffffffffc00071a 0x0effffffffe00038

def z101 : W := mkw 0x0000000000000000 0x0000000000000000 0xa200600000c7e004 0xcd10030000063f00

def z102 : W := mkw 0x0000004800481040 0x0000000240024082 0x678003f803f818e5 0xbb3c001fc01fc0c7

def z103 : W := mkw 0x8baa60000cb4c000 0x945d53000065a600 0xbbf860001cffe006 0xcddfc30000e7ff00

def z104 : W := mkw 0x9ffefea49fb6c000 0xfcfff7f524fdb600 0xbffffc001fffe007 0xcdffffe000ffff00

def z105 : W := mkw 0x0001010300010820 0x0000080818000841 0x40000307000018f0 0x32000018380000c7

def z106 : W := mkw 0x0018040504050900 0x0000c02028202848 0xf8781c071c071f16 0x6fc3c0e038e038f8

def z107 : W := mkw 0x0083a11a411a4068 0x00041d08d208d203 0x05878338033800e1 0x102c3c19c019c007

def z108 : W := mkw 0xaa384c848c848304 0x0551c26424642418 0x18781c001c000702 0x00c3c0e000e00038

def z109 : W := mkw 0x0182203040000000 0x500c110182000000 0x0180003800000000 0x000c0001c0000000

def z110 : W := mkw 0x4008800117070da2 0x0a00440008b8386d 0x200000001f071fe7 0x7100000000f838ff

def z111 : W := mkw 0x14cfa15b775f7868 0x08a67d0adbbafbc3 0xffffe3fffffff8ff 0xffffff1fffffffc7

def z112 : W := mkw 0x00008049215b7868 0x00000402490adbc3 0x2000000003fff8e5 0xf1000000001fffc7

def z113 : W := mkw 0xa00800412cc5bb04 0x0500400209662dd8 0x200000001cc7ff06 0xe100000000e63ff8

def z114 : W := mkw 0x55001228122804c1 0x02a8009140914026 0x7d801f381f381fe7 0x3bec00f9c0f9c0ff

def z115 : W := mkw 0x80384405a405a904 0x0401c2202d202d48 0xf8787c07fc07ff1e 0x6fc3c3e03fe03ff8

def z116 : W := mkw 0x005c040404040102 0x2802e02020202008 0x0078000000000000 0x0003c00000000000

def z117 : W := mkw 0x0000004120413800 0x00000002090209c0 0xe20060c7e0c7f81c 0xef1003063f063fc0

def z118 : W := mkw 0x5ff77fb6d2000480 0x72ffbbfdb6900024 0xffffffffff001fff 0x3ffffffffff800ff

def z119 : W := mkw 0x0000800121136828 0x0000040009089b41 0x000000000007e000 0x4000000000003f00

def z120 : W := mkw 0xea38ccc5bfc7bfa6 0x0f51c6662dfe3dfd 0xfa787cc7ffc7ffff 0xffd3c3e63ffe3fff

def z121 : W := mkw 0xaa304cc4a8c0b204 0x0551826625460590 0xda787cc7e0c0e018 0x8ed3c3e63f060700

def z122 : W := mkw 0x5401930313030ca0 0x02a00c9818981865 0xfc079f071f071ff7 0x7fe03cf838f838ff

def z123 : W := mkw 0x0001133240000000 0x6000089992000000 0x0000033800000000 0x00000019c0000000

def z124 : W := mkw 0x0ab3eddfe15b7868 0x00559f6eff0adbc3 0xffffffffe3fff8fd 0xffffffffff1fffc7

def z125 : W := mkw 0xaafeecc5add7fb04 0x9d57f7662d6ebfd8 0xfa7ffcc7fcc7ff1e 0xefd3ffe63fe63ff8

def z126 : W := mkw 0x4011175f60493dea 0x220088bafb0249ef 0x40001fffe0001ff8 0x320000ffff0000ff

def z127 : W := mkw 0x8ba2605868f8f048 0x945d1302c347c782 0x038060f8e0f8e008 0x801c0307c707c700

def z128 : W := mkw 0xabba6cf5ecc5bb04 0x555dd367af662dd8 0xfbf87cfffcc7ff1e 0xefdfc3e7ffe63ff8

def z129 : W := mkw 0x9fee60000c848000 0x14ff730000642400 0xbfffe0001cc7e006 0xcdffff0000e63f00

def z130 : W := mkw 0xaa384cc5acc5bb04 0x0551c2662d662dd8 0x827860c7e0c7e018 0xc413c3063f063f00

def z131 : W := mkw 0x40011302000004a2 0x2200089810000025 0x00000300000000e0 0x1000001800000007

def z132 : W := mkw 0x8ba2600008b0c000 0x945d130000458600 0x0380600000f8e000 0x801c03000007c700

def z133 : W := mkw 0x80384405a405a904 0x0401c2202d202d48 0x80786007e007e018 0x4403c3003f003f00

def z134 : W := mkw 0xaa2048c0a8c0b204 0x0551024605460590 0x020060c0e0c0e008 0x8010030607060700

def z135 : W := mkw 0x1ff66c8480000000 0x10ffb36424000000 0xdffffcc7e0000018 0x0effffe63f000000

def z136 : W := mkw 0x54dfb75f775f7dea 0x2aa6fdbafbbafbef 0xffffffffffffffff 0xffffffffffffffff

def z137 : W := mkw 0x0082205860587048 0x00041102c302c382 0x038060f8e0f8e008 0x801c0307c707c700

def z138 : W := mkw 0x545c160416040582 0x2aa2e0b020b0202c 0x18781c001c000702 0x00c3c0e000e00038

def z139 : W := mkw 0xaa384ccdaccdbb44 0x0551c2666d666dda 0xfff87fffffffffff 0xffffc3ffffffffff

def z140 : W := mkw 0x1f83bbfb615b7868 0x00fc1ddfdb0adbc3 0xff87ffffe3fff8fd 0xfffc3fffff1fffc7

def z141 : W := mkw 0x8a384c85a405a904 0x0451c2642d202d48 0xda787cc7e007e018 0x4ed3c3e63f003f00

def z142 : W := mkw 0x5f7ddfa797070da2 0x7afbeefd3cb8386d 0xfc7f9f071f071ff7 0x7fe3fcf838f838ff

def z143 : W := mkw 0x545d974737473da2 0x2aa2ecba39ba39ed 0xfe7fffc7ffc7ffff 0xfff3fffe3ffe3fff

def z144 : W := mkw 0x5ffff70717070da2 0x3affffb838b8386d 0xffffff071f071ff7 0x7ffffff838f838ff

def z145 : W := mkw 0x0011050700010922 0x2000882838000849 0x0000000700000010 0x0000000038000000

def z146 : W := mkw 0x005d850705070922 0x2802ec2838283849 0x807f800700070010 0x4403fc0038003800

def z147 : W := mkw 0x9ff77fb6c8b0c000 0xf4ffbbfdb6458600 0xdfffffffe0f8e018 0x8effffffff07c700

def z148 : W := mkw 0x55c6b228133a44c1 0x9aae35914099d226 0x05878338033800e1 0x102c3c19c019c007

def z149 : W := mkw 0x1ff76516c0000000 0x70ffbb28b6000000 0x9fffe007e0000018 0x0cffff003f000000

def z150 : W := mkw 0x0082201060106008 0x0004110083008300 0x00006000e000e008 0x0000030007000700

def z151 : W := mkw 0x5500122012200481 0x02a8009100910024 0x0000000000000000 0x0000000000000000

def z152 : W := mkw 0x20100cc5a0413b04 0x010080662d0209d8 0x40001cc7e0001f18 0x220000e63f0000f8

def z153 : W := mkw 0xab384cedacedbb45 0x0559c2676d676dda 0xfbf87cfffcffff1e 0xefdfc3e7ffe7fff8

def z154 : W := mkw 0x7f019beb1beb1ee1 0x03f80cdf58df58f7 0xff879fff1fff1ff7 0xfffc3cfff8fff8ff

def z155 : W := mkw 0x5455170612000480 0x22a2a8b830900024 0xfc7f9f071f001ff7 0x3fe3fcf838f800ff

def z156 : W := mkw 0x2ba268f8c8e81241 0x515d1347c6474092 0x038060f8e0f80008 0x801c0307c707c000

def z157 : W := mkw 0x0001815b615b7868 0x00000c0adb0adbc3 0x600003ffe3fff8fd 0xf300001fff1fffc7

def z158 : W := mkw 0x15c7333240000000 0x70ae399992000000 0x0587833800000000 0x002c3c19c0000000

def z159 : W := mkw 0x0008000004040000 0x0000400000202000 0xb87800001c070006 0x4dc3c00000e03800

def z160 : W := mkw 0x745d9fc7b7473fa6 0x2ba2ecfe3dba39fd 0xfc7f9fc7ff071fff 0x7fe3fcfe3ff838ff

def z161 : W := mkw 0x0b2048a080000000 0x5059024504000000 0x0000000000000000 0x0000000000000000

def z162 : W := mkw 0x7f001aa01aa00681 0x03f800d500d50034 0x7c001f001f001fe7 0x3be000f800f800ff

def z163 : W := mkw 0x807dc507a507a926 0x2c03ee283d283d49 0x807fe007e007e018 0x4403ff003f003f00

def z164 : W := mkw 0x9feee0493ffff868 0x9cff770249ffffc3 0xbfffe0001ffff8e7 0xfdffff0000ffffc7

def z165 : W := mkw 0x00933fb6c0000000 0x600499fdb6000000 0xc787ffffe0000018 0x0e3c3fffff000000

def z166 : W := mkw 0x005d850705070922 0x2802ec2838283849 0xf87f9c071c071f16 0x6fc3fce038e038f8

def z167 : W := mkw 0x1fe6600000000000 0x10ff330000000000 0x9fffe00000000000 0x0cffff0000000000

def z168 : W := mkw 0x1ff77ffec0481040 0x70ffbbfff6024082 0xffffffffe3f818fd 0xbfffffffff1fc0c7

def z169 : W := mkw 0xbfff7fb6cc848304 0x75fffbfdb6642418 0xdffffffffc00071a 0x0effffffffe00038

def z170 : W := mkw 0x7fc73bfa5ae816c1 0x73fe39dfd2d740b6 0x7f879ff81ff81fe7 0xbbfc3cffc0ffc0ff

def z171 : W := mkw 0x15c6a00013324000 0x98ae350000999200 0x0587800003380001 0x002c3c000019c000

def z172 : W := mkw 0xbffeecc5bff7fb04 0x9dfff7662dffbfd8 0xfffffcc7ffffff1f 0xefffffe63ffffff8

def z173 : W := mkw 0x0001011360012828 0x000008089b000941 0x00000007e0000018 0x000000003f000000

def z174 : W := mkw 0x0083a15b615b7868 0x00041d0adb0adbc3 0xa007e007e3fff8fd 0xf5003f003f1fffc7

def z175 : W := mkw 0xa00880413ff7fb04 0x8d00440209ffbfd8 0x200000001fffff07 0xe100000000fffff8

def z176 : W := mkw 0x0055050600000000 0x2002a82830000000 0x807f800700000010 0x0403fc0038000000

def z177 : W := mkw 0x9fffffb6c516c000 0xfcfffffdb628b600 0xdfffffffe007e018 0x4effffffff003f00

def z178 : W := mkw 0x3f0008c01ae01200 0x01f8004600d70090 0x7f801cc01ff81f07 0xabfc00e600ffc0f8

def z179 : W := mkw 0x806c400004048000 0x9c03620000202400 0x0078000000000000 0x0003c00000000000

def z180 : W := mkw 0xbffffff7fff7fb04 0xfdffffffbfffbfd8 0xffffffffffffff1f 0xeffffffffffffff8

def z181 : W := mkw 0x2a304cc5a0413b04 0x015182662d0209d8 0xda787cc7e0001f18 0x2ed3c3e63f0000f8

def z182 : W := mkw 0x00dfa55f655f796a 0x2806fd2afb2afbcb 0xe7ffe3ffe3fff8fd 0xff3fff1fff1fffc7

def z183 : W := mkw 0xaa2848c00cc49200 0x0551424600662490 0xfa787cc01cc7ff06 0xefd3c3e600e63ff8

def z184 : W := mkw 0x00dfa5176517692a 0x2806fd28bb28bb49 0x807fe007e007e018 0x4403ff003f003f00

def z185 : W := mkw 0x9f6cc0001fa68000 0x9cfb660000fd3400 0xbc7f80001f070007 0x4de3fc0000f83800

def z186 : W := mkw 0x9fefe11a5fbec068 0x9cff7f08d2fdf603 0xbfffe3381fffe0e7 0xddffff19c0ffff07

def z187 : W := mkw 0x0001815b614b3868 0x00000c0adb0a59c3 0xe40783ffe30718fd 0x7f203c1fff1838c7

def z188 : W := mkw 0x9f6cc0001fb6c000 0x9cfb660000fdb600 0x387800001fffe007 0xc1c3c00000ffff00

def z189 : W := mkw 0x00111fffe0493868 0x600088ffff0249c3 0x40001fffe00018f8 0x320000ffff0000c7

def z190 : W := mkw 0xaa395ff7ecc5bb04 0x6551caffbf662dd8 0xfa787ffffcc7ff1e 0xefd3c3ffffe63ff8

def z191 : W := mkw 0x8a384405ac85a904 0x0451c2202d642d48 0xba786007fcc7e01e 0xcdd3c3003fe63f00

def z192 : W := mkw 0x8aeee0000d96c000 0x9c577700006cb600 0xba7fe0001cc7e006 0xcdd3ff0000e63f00

def z193 : W := mkw 0x0000004800481040 0x0000000240024082 0x400003f8000018e0 0x3200001fc00000c7

def z194 : W := mkw 0x408ba15b775f7dea 0x0a045d0adbbafbef 0xe787e3ffffffffff 0xff3c3f1fffffffff

def z195 : W := mkw 0xff205ae8bae8b6c5 0x07f902d745d745b6 0x7f807ff8fff8ffef 0xbbfc03ffc7ffc7ff

def z196 : W := mkw 0x1455170600000000 0x20a2a8b830000000 0xdc7f9f0700000010 0x0ee3fcf838000000

def z197 : W := mkw 0x5fffffb7d7070da2 0x7afffffdbeb8386d 0xffffffffff071fff 0x7ffffffffff838ff

def z198 : W := mkw 0x1f001ae800481040 0x00f800d740024082 0x7f801ff803f818e5 0xbbfc00ffc01fc0c7

def z199 : W := mkw 0x800880493ffff868 0x8c00440249ffffc3 0x200000001ffff8e7 0xf100000000ffffc7

def z200 : W := mkw 0x5411170712010da2 0x22a088b83890086d 0x7c001f071f001ff7 0x3be000f838f800ff

def z201 : W := mkw 0x145c840517070900 0x08a2e42028b83848 0xfc7f9c071f071f17 0x6fe3fce038f838f8

def z202 : W := mkw 0x1ff7ffb6d3324000 0xf8ffbffdb6999200 0xdfffffffe3380019 0x0effffffff19c000

def z203 : W := mkw 0x9fefe1137fb7e828 0x9cff7f089bfdbf41 0xbfffe007ffffe01f 0xcdffff003fffff00

def z204 : W := mkw 0xffeefaa01fb6c681 0x9fff77d500fdb634 0xbffffc001fffe707 0xcdffffe000ffff38

def z205 : W := mkw 0x8a2840000c848000 0x0451420000642400 0x187800001c000002 0x00c3c00000e00000

def z206 : W := mkw 0xbff77ff6e8c0b204 0x75ffbbffb7460590 0xdfffffffe0c0e018 0x8effffffff060700

def z207 : W := mkw 0x2a83a9db69db7a68 0x01541d4edb4edbd3 0xff87ffffffffffff 0xfffc3fffffffffff

def z208 : W := mkw 0x944c80001fb6c000 0x8ca2640000fdb600 0xbc7f80001fffe007 0xcde3fc0000ffff00

def z209 : W := mkw 0xdffff7071fb7cda2 0xbeffffb838fdbe6d 0xffffff071ffffff7 0xfffffff838ffffff

def z210 : W := mkw 0x5455970713030da2 0x2aa2acb83898186d 0x44079f0703001ff1 0x32203cf8381800ff

def z211 : W := mkw 0xfeffffdfffdfffee 0x2ff7fffefffeffff 0xffffffffffffffff 0xffffffffffffffff

def z212 : W := mkw 0xaa384cc5acc5bb04 0x0551c2662d662dd8 0x58781cc7fc001f1a 0x22c3c0e63fe000f8

def z213 : W := mkw 0x7f089ae91fef1fe3 0x0bf844d748ff78ff 0x7f801ff81fff1fe7 0xfbfc00ffc0fff8ff

def z214 : W := mkw 0x0001015b60493868 0x0000080adb0249c3 0xe20063ffe0c7f8fc 0xff10031fff063fc7

def z215 : W := mkw 0x14cea00017164000 0x08a6750000b8b200 0xbfffe0001fffe007 0xcdffff0000ffff00

def z216 : W := mkw 0xdfeee0011fb7cda2 0x9eff770008fdbe6d 0xbfffe0001fffffe7 0xfdffff0000ffffff

def z217 : W := mkw 0xa0384445acc5bb04 0x0501c2222d662dd8 0xa0786007fcc7ff1e 0xe503c3003fe63ff8

def z218 : W := mkw 0x9f2840001ea48000 0x04f9420000f52400 0xbff860001fffe007 0xcdffc30000ffff00

def z219 : W := mkw 0x2a0008c128c13a00 0x01500046094609d0 0xfa007cc7fcc7ff1e 0xefd003e63fe63ff8

def z220 : W := mkw 0x4011970701030da2 0x22008cb83808186d 0xe4079f0703071ff5 0x7f203cf8381838ff

def z221 : W := mkw 0x1444800013020000 0x08a2240000981000 0x0407800003000001 0x00203c0000180000

def z222 : W := mkw 0x9feefaa01fb6c000 0x9cff77d500fdb600 0xfffffff81fffe007 0xcfffffffc0ffff00

def z223 : W := mkw 0xbe7cccc5bfc7bb04 0x0df3e6662dfe3dd8 0xfe7ffcc7ffc7ff1f 0xeff3ffe63ffe3ff8

def z224 : W := mkw 0xc00880011fb7cda2 0x8e00440008fdbe6d 0x200000001fffffe7 0xf100000000ffffff

def z225 : W := mkw 0x1f305ea480000000 0x00f982f524000000 0xdff87fffe0000018 0x0effc3ffff000000

def z226 : W := mkw 0x3f001ae808e81241 0x01f800d740474092 0x5f801ff800f80000 0x8afc00ffc007c000

def z227 : W := mkw 0x5ffffffff75f7dea 0x7affffffffbafbef 0xffffffffffffffff 0xffffffffffffffff

def z228 : W := mkw 0x0018044524453900 0x0000c022292229c8 0xfa787cc7fcc7ff1e 0xefd3c3e63fe63ff8

def z229 : W := mkw 0xaa384c85ac85ab04 0x0551c2642d642d58 0x98787c07fc07e71a 0x44c3c3e03fe03f38

def z230 : W := mkw 0x0010040400000000 0x0000802020000000 0xd8781c0700000010 0x0ec3c0e038000000

def z231 : W := mkw 0x00e6600000000000 0x1007330000000000 0x807fe00000000000 0x0403ff0000000000

def z232 : W := mkw 0x1455970701030820 0x20a2acb838081841 0xfc7f9f07030718f5 0x7fe3fcf8381838c7

def z233 : W := mkw 0x1ff7ffffe15b7868 0x70ffbfffff0adbc3 0xffffffffe3fff8fd 0xffffffffff1fffc7

def z234 : W := mkw 0x9f6c40001ea48000 0x9cfb620000f52400 0x187800001c000002 0x00c3c00000e00000

def z235 : W := mkw 0x8aaae0000d96c000 0x04555700006cb600 0xbfffe0001fffe007 0xcdffff0000ffff00

def z236 : W := mkw 0x7fffffffdfef1fe3 0x7bfffffffeff78ff 0xffffffffffff1fff 0xfffffffffffff8ff

def z237 : W := mkw 0xffeee0481ffed6c1 0x9fff770240fff6b6 0xbfffe0001fffffe7 0xfdffff0000ffffff

def z238 : W := mkw 0x2b8228f868f87249 0x015c1147c347c392 0x038060f8e0f8e008 0x801c0307c707c700

def z239 : W := mkw 0x545d170716050da2 0x2aa2e8b838b0286d 0x58781f071c001ff2 0x32c3c0f838e000ff

def z240 : W := mkw 0xfffffff7ffc7bfa6 0x7fffffffbffe3dfd 0xffffffffffc7ffff 0xfffffffffffe3fff

def z241 : W := mkw 0xa0180cc5acc5bb04 0x0500c0662d662dd8 0x60001cc7fcc7ff1e 0xe30000e63fe63ff8

def z242 : W := mkw 0x15c7b33253324000 0xf8ae3d9992999200 0x0587833803380001 0x002c3c19c019c000

def z243 : W := mkw 0x14551fb6c0000000 0x60a2a8fdb6000000 0xdc7f9fffe0000018 0x0ee3fcffff000000

def z244 : W := mkw 0xa00800000c848304 0x0500400000642418 0x000000001c000702 0x0000000000e00038

def z245 : W := mkw 0x0000005860483048 0x00000002c3024182 0x000000f8e0000008 0x00000007c7000000

def z246 : W := mkw 0xfe7c5ec5bec5bf86 0x2ff3e2f62df62dfc 0xfa787cc7fcc7ff1e 0xefd3c3e63fe63ff8

def z247 : W := mkw 0xff089ae81ffed6c1 0x8ff844d740fff6b6 0x7f801ff81fffffe7 0xfbfc00ffc0ffffff

def z248 : W := mkw 0x00f77fb6c0000000 0x7007bbfdb6000000 0xc07fffffe0000018 0x0603ffffff000000

def z249 : W := mkw 0xff6c5aa01ea48681 0x9ffb62d500f52434 0x18781c001c000702 0x00c3c0e000e00038

def z250 : W := mkw 0x60111fc7a0413fa6 0x230088fe3d0209fd 0x40001fc7e0001ff8 0x320000fe3f0000ff

def z251 : W := mkw 0x4019170704050da2 0x2200c8b83820286d 0xf8781f071c071ff6 0x7fc3c0f838e038ff

def z252 : W := mkw 0x7f459bea1bea16e3 0x2bfa2cdf50df50b7 0x7f879ff81ff81fe7 0xbbfc3cffc0ffc0ff

def z253 : W := mkw 0xff385ea49ea48785 0x07f9c2f524f5243c 0x18781c001c000702 0x00c3c0e000e00038

def z254 : W := mkw 0x4008000016040582 0x0a00400000b0202c 0x000000001c000702 0x0000000000e00038

def z255 : W := mkw 0x5445930313030ca2 0x2aa22c9818981865 0xe4078307030718f5 0x7f203c18381838c7

def z256 : W := mkw 0x9fffe516dfb6c000 0xfcffff28b6fdb600 0xbfffe007ffffe01f 0xcdffff003fffff00

def z257 : W := mkw 0x0083a15b615b7868 0x00041d0adb0adbc3 0x8387e0ffe0ffe018 0xc41c3f07ff07ff00

def z258 : W := mkw 0x405d970705070da2 0x2a02ecb83828386d 0xc07f9f0700071ff0 0x7603fcf8380038ff

def z259 : W := mkw 0x80efe15b655ff868 0x9c077f0adb2affc3 0xe7ffe3ffe3fff8fd 0xff3fff1fff1fffc7

def z260 : W := mkw 0x545d974f375f7dea 0x2aa2ecba79bafbef 0xfc7f9f071ffffff7 0xffe3fcf838ffffff

def z261 : W := mkw 0x144d810317070820 0x08a26c0818b83841 0xfc7f83071f0718f7 0x7fe3fc1838f838c7

def z262 : W := mkw 0x5f5d9fa717070da2 0x2afaecfd38b8386d 0xffff9fff1f071ff7 0x7ffffcfff8f838ff

def z263 : W := mkw 0x9f0880001fb6c000 0x8cf8440000fdb600 0x3f8000001fffe007 0xc9fc000000ffff00

def z264 : W := mkw 0x8baae0001fb6c000 0x9c5d570000fdb600 0x238060001fffe007 0xc11c030000ffff00

def z265 : W := mkw 0x8a28c0001fb6c000 0x8c51460000fdb600 0xba7860001fffe007 0xcdd3c30000ffff00

def z266 : W := mkw 0x0a00000008800000 0x0050000000440000 0x3a0000001cc00006 0x89d0000000e60000

def z267 : W := mkw 0x55dfb70717374da2 0xbaaefdb838b9ba6d 0xfdff9f071f3f1ff7 0x7feffcf838f9f8ff

def z268 : W := mkw 0x0000004120413800 0x00000002090209c0 0x400000c7e0001818 0x220000063f0000c0

def z269 : W := mkw 0x8aabe15b6ddff868 0x04555f0adb6effc3 0xffffe3fffffff8ff 0xffffff1fffffffc7

def z270 : W := mkw 0x1ff7ffb7c1030820 0x70ffbffdbe081841 0xffffffffe30718fd 0x7fffffffff1838c7

def z271 : W := mkw 0x7f001aa01aa00681 0x03f800d500d50034 0x18001c001c000702 0x00c000e000e00038

def z272 : W := mkw 0x005d850705070922 0x2802ec2838283849 0xe47f8307030718f5 0x7f23fc18381838c7

def z273 : W := mkw 0x9fefe15b7ffff868 0x9cff7f0adbffffc3 0xffffe3fffffff8ff 0xffffff1fffffffc7

def z274 : W := mkw 0x9e6cc0001f868000 0x0cf3660000fc3400 0xbe7fe0001fc7e007 0xcdf3ff0000fe3f00

def z275 : W := mkw 0x0083a15a415a5068 0x00041d0ad20ad283 0x678783f803f818e5 0xbb3c3c1fc01fc0c7

def z276 : W := mkw 0xaa38cccdaddffb6c 0x0551c6666d6effdb 0xfa787cc7ffffffff 0xffd3c3e63fffffff

def z277 : W := mkw 0x0000000800080040 0x0000000040004002 0x05800338033800e1 0x102c0019c019c007

def z278 : W := mkw 0x6b0008e81ae816c1 0x0358004740d740b6 0x238000f81ff81fe7 0xb11c0007c0ffc0ff

def z279 : W := mkw 0x00a26010c0000000 0x5005130086000000 0x00006000e0000008 0x0000030007000000

def z280 : W := mkw 0x5f0012001aa00480 0x02f8009000d50024 0x7f801f001ff81fe7 0xbbfc00f800ffc0ff

def z281 : W := mkw 0x545d970717070da2 0x2aa2ecb838b8386d 0x847f8307030700f1 0x5423fc1838183807

def z282 : W := mkw 0x600000001aa00681 0x0300000000d50034 0x000000001c000702 0x0000000000e00038

def z283 : W := mkw 0x145d170704050900 0x20a2e8b838202848 0xfc7f9f071c071f16 0x6fe3fcf838e038f8

def z284 : W := mkw 0x80ff6517e405a904 0x7407fb28bf202d48 0x807fe007e007e018 0x4403ff003f003f00

def z285 : W := mkw 0x80bbe517e517e92c 0x0405df28bf28bf49 0x807fe007e007e018 0x4403ff003f003f00

def z286 : W := mkw 0x00ffe517c5070922 0x7807ff28be283849 0x807fe007e0070018 0x4403ff003f003800

def z287 : W := mkw 0xff285ae81eec96c1 0x07f942d740f764b6 0xfff87ff81fffffe7 0xffffc3ffc0ffffff

def z288 : W := mkw 0x0018040404040100 0x0000c02020202008 0x18781c001c000702 0x00c3c0e000e00038

def z289 : W := mkw 0x54dfb70717174da2 0x2aa6fdb838b8ba6d 0xffffff071ffffff7 0xfffffff838ffffff

def z290 : W := mkw 0xfffffffedffed6c1 0xfffffffff6fff6b6 0xffffffffffffffff 0xffffffffffffffff

def z291 : W := mkw 0x0083a11361136828 0x00041d089b089b41 0xe407e307e307f8fd 0x7f203f183f183fc7

def z292 : W := mkw 0x5418160516050d80 0x02a0c0b028b0286c 0xfc781f071f071ff7 0x7fe3c0f838f838ff

def z293 : W := mkw 0x1f745ea480000000 0x70fba2f524000000 0x5ff81ff800000000 0x0affc0ffc0000000

def z294 : W := mkw 0x60001ae8004816c1 0x030000d7400240b6 0x67801ff803f81fe5 0xbb3c00ffc01fc0ff

def z295 : W := mkw 0x1445130200000000 0x20a2289810000000 0x0407830000000000 0x00203c1800000000

def z296 : W := mkw 0x1ff67eb4c0000000 0x70ffb3f5a6000000 0x1bf87cf8e0000008 0x00dfc3e7c7000000

def z297 : W := mkw 0x5e7ddf8797070da2 0x2af3eefc3cb8386d 0xfe7fffc7ff071fff 0x7ff3fffe3ff838ff

def z298 : W := mkw 0x0bb26cb4c0000000 0x505d9365a6000000 0xdbf87cffe0000018 0x0edfc3e7ff000000

def z299 : W := mkw 0x00c6a00001124000 0x9806350000089200 0x0007800000000000 0x00003c0000000000

def z300 : W := mkw 0x0083a11241124000 0x00041d0892089200 0xe787e3ffe3ffe01d 0xcf3c3f1fff1fff00

def z301 : W := mkw 0x0083215360413800 0x0004190a9b0209c0 0xe787e3ffe0c7f81c 0xef3c3f1fff063fc0

def z302 : W := mkw 0x0074440480000000 0x7003a22024000000 0x0078000000000000 0x0003c00000000000

def z303 : W := mkw 0xaaba6cddecddfb4c 0x0555d366ef66efda 0xfbf87cfffcffff1e 0xefdfc3e7ffe7fff8

def z304 : W := mkw 0x0ba3e9fbe15b7868 0x505d1f4fdf0adbc3 0xe787e3ffe3fff8fd 0xff3c3f1fff1fffc7

def z305 : W := mkw 0x0000004800481040 0x0000000240024082 0x2000000003f818e5 0xb1000000001fc0c7

def z306 : W := mkw 0xaa20488088808204 0x0551024404440410 0x0000000000000000 0x0000000000000000

def z307 : W := mkw 0x0000000000000000 0x0000000000000000 0xc20060c7e0000018 0x0e1003063f000000

def z308 : W := mkw 0x1400120000000000 0x00a0009000000000 0x5c001f0000000000 0x0ae000f800000000

def z309 : W := mkw 0x55c7b332530204a2 0x7aae3d9992981025 0x05878338030000e1 0x102c3c19c0180007

def z310 : W := mkw 0x00008049215b7868 0x00000402490adbc3 0x678003f803fff8e5 0xfb3c001fc01fffc7

def z311 : W := mkw 0x20180cc5a4453b04 0x0100c0662d2229d8 0xf8781cc7fc071f1e 0x6fc3c0e63fe038f8

def z312 : W := mkw 0x7f305eec9ae816c1 0x03f982f764d740b6 0xfff87ffffff81fff 0xbfffc3ffffffc0ff

def z313 : W := mkw 0x7f001ae81ae816c1 0x03f800d740d740b6 0x38001c001ff81fe7 0xb1c000e000ffc0ff

def z314 : W := mkw 0x800800001ea48000 0x8c00400000f52400 0x000000001c000002 0x0000000000e00000

def z315 : W := mkw 0x0000000100010800 0x0000000008000840 0xe000000700071814 0x6f000000380038c0

def z316 : W := mkw 0xaaa268d8e8d8f24c 0x05551346c746c792 0x038060f8e0f8e008 0x801c0307c707c700

def z317 : W := mkw 0x000000001aa00000 0x0000000000d50000 0x200000001ff80007 0x8100000000ffc000

def z318 : W := mkw 0x545c160416040582 0x2aa2e0b020b0202c 0x7c781f001f001fe7 0x3be3c0f800f800ff

def z319 : W := mkw 0x80eee0000516c000 0x9c0777000028b600 0xa7ffe00003ffe005 0xcd3fff00001fff00

def z320 : W := mkw 0x545c960417060582 0x2aa2e4b020b8302c 0xbc7f9c001f070707 0x4de3fce000f83838

def z321 : W := mkw 0x0000000000000000 0x0000000000000000 0x78001c001c001f06 0x2bc000e000e000f8

def z322 : W := mkw 0x1f551fa600000000 0x20faa8fd30000000 0xdfff9fff00000010 0x0efffcfff8000000

def z323 : W := mkw 0x145d970705070922 0x28a2ecb838283849 0xdc7f9f0700070010 0x4ee3fcf838003800

def z324 : W := mkw 0x2000004120413b04 0x01000002090209d8 0x0000000000001f00 0x20000000000000f8

def z325 : W := mkw 0x3f001ae008c01200 0x01f800d700460090 0x7f801ff81cc01f06 0xabfc00ffc0e600f8

def z326 : W := mkw 0xaaa3e9dbe9dbfa6c 0x05551f4edf4edfd3 0xe787e3ffe3fff8fd 0xff3c3f1fff1fffc7

def z327 : W := mkw 0x555d972f172f0de3 0x2aaaecb978b9786f 0xfdff9f3f1f3f1ff7 0x7feffcf9f8f9f8ff

def z328 : W := mkw 0xaaff6dd7ecc5bb04 0x7557fb6ebf662dd8 0xfa7ffcc7fcc7ff1e 0xefd3ffe63fe63ff8

def z329 : W := mkw 0x0082a049215b7868 0x00041502490adbc3 0xa787e00003fff8e5 0xfd3c3f00001fffc7

def z330 : W := mkw 0x0082205860587048 0x00041102c302c382 0x678063f8e3f8f8ed 0xbb3c031fc71fc7c7

def z331 : W := mkw 0xdf7dd7071fa78da2 0xbefbeeb838fd3c6d 0xfc7f9f071f071ff7 0x7fe3fcf838f838ff

def z332 : W := mkw 0xdfeef2001fb6c480 0x9eff779000fdb624 0xffffff001fffffe7 0xfffffff800ffffff

def z333 : W := mkw 0xbfeee8e81ffed241 0x9dff774740fff692 0xbfffe0f81fffe007 0xcdffff07c0ffff00

def z334 : W := mkw 0x0100002800280041 0x0008000140014002 0x0180003800380000 0x000c0001c001c000

def z335 : W := mkw 0xaa384c848c848304 0x0551c26424642418 0xda787cc7fc00071a 0x0ed3c3e63fe00038

def z336 : W := mkw 0xdffef6041fb6c582 0xbefff7b020fdb62c 0xbffffc001fffe707 0xcdffffe000ffff38

def z337 : W := mkw 0x5455170700010da2 0x22a2a8b83800086d 0xdc7f9f0700001ff0 0x3ee3fcf8380000ff

def z338 : W := mkw 0x6a0008c81ae816c1 0x0350004640d740b6 0x7a001cc01ff81fe7 0xbbd000e600ffc0ff

def z339 : W := mkw 0x7f5d9fa71fa70fa3 0x2bfaecfd38fd387d 0xfc7f9f071f071ff7 0x7fe3fcf838f838ff

def z340 : W := mkw 0x1ff77fffe0493868 0x70ffbbffff0249c3 0xdfffffffe00018f8 0x3effffffff0000c7

def z341 : W := mkw 0x1544000012200000 0x98aa200000910000 0x0000000000000000 0x0000000000000000

def z342 : W := mkw 0x2a304cc488c01200 0x0151826624460090 0xfa787cc7fcc01f1e 0xafd3c3e63fe600f8

def z343 : W := mkw 0x0001011240000000 0x0000080892000000 0x400003ffe0000018 0x0200001fff000000

def z344 : W := mkw 0x15c7b33a411a4068 0x70ae3d99d208d203 0x05878338033800e1 0x102c3c19c019c007

def z345 : W := mkw 0x0001810301030820 0x00000c0818081841 0x8007800700070010 0x44003c0038003800

def z346 : W := mkw 0x0011170600000000 0x200088b830000000 0x40001f0700000010 0x020000f838000000

def z347 : W := mkw 0x40111fb7c0010da2 0x620088fdbe00086d 0x40001fffe0001ff8 0x320000ffff0000ff

def z348 : W := mkw 0x0001015b60493868 0x0000080adb0249c3 0x678003ffe3f818fd 0xbb3c001fff1fc0c7

def z349 : W := mkw 0xbfeee8c01ff6d200 0x9dff774600ffb690 0xfffffcc01fffff07 0xefffffe600fffff8

def z350 : W := mkw 0x7f5c1eec1eec17c3 0x2bfae0f760f760be 0x7ff81ff81ff81fe7 0xbbffc0ffc0ffc0ff

def z351 : W := mkw 0x7e001ac01ac01680 0x03f000d600d600b4 0x7e001fc01fc01fe7 0xbbf000fe00fe00ff

def z352 : W := mkw 0x54001248124814c0 0x02a00092409240a6 0x7f801ff81ff81fe7 0xbbfc00ffc0ffc0ff

def z353 : W := mkw 0xaabaecc5add7fb04 0x0555d7662d6ebfd8 0xfffffcc7ffffff1f 0xefffffe63ffffff8

def z354 : W := mkw 0x0ab36d96c0000000 0x00559b6cb6000000 0xdfffffffe0000018 0x0effffffff000000

def z355 : W := mkw 0x1f00000000000000 0x00f8000000000000 0x1f80000000000000 0x08fc000000000000

def z356 : W := mkw 0x1ff7770600000000 0x30ffbbb830000000 0xdfffff0700000010 0x0efffff838000000

def z357 : W := mkw 0x0083a15a615a7068 0x00041d0ad30ad383 0x0787e3f8e3f8e0e9 0x903c3f1fc71fc707

def z358 : W := mkw 0x0082201040000000 0x0004110082000000 0x038060f8e0000008 0x001c0307c7000000

def z359 : W := mkw 0x80eee0001fb6c000 0x9c07770000fdb600 0xa07fe0001fffe007 0xc503ff0000ffff00

def z360 : W := mkw 0x4000120000000480 0x0200009000000024 0x40001f0000001fe0 0x320000f8000000ff

def z361 : W := mkw 0x0083211240000000 0x0004190892000000 0x8007e007e0000018 0x04003f003f000000

def z362 : W := mkw 0x0083a15b615b7868 0x00041d0adb0adbc3 0x2587833803fff8e5 0xf12c3c19c01fffc7

def z363 : W := mkw 0xffa27ae81af8d6c1 0x97fd13d740d7c6b6 0x7f807ff81ff8ffe7 0xbbfc03ffc0ffc7ff

def z364 : W := mkw 0xbfffeddffffffb6c 0x9dffff6effffffdb 0xffffffffffffffff 0xffffffffffffffff

def z365 : W := mkw 0x7f83bbfa5bfa56e9 0x03fc1ddfd2dfd2b7 0x7f879ff81ff81fe7 0xbbfc3cffc0ffc0ff

def z366 : W := mkw 0x0083a11361136828 0x00041d089b089b41 0xc787e3ffe007e018 0x4e3c3f1fff003f00

def z367 : W := mkw 0x0000004820587048 0x000000024102c382 0x0000000000f8e000 0x800000000007c700

def z368 : W := mkw 0x1ff77ffee0587048 0x70ffbbfff702c382 0xdfffffffe0f8e018 0x8effffffff07c700

def z369 : W := mkw 0x750012681ae816c1 0x03a8009340d740b6 0x258003381ff81fe7 0xb12c0019c0ffc0ff

def z370 : W := mkw 0x9ffffffffffff868 0xfcffffffffffffc3 0xfffffffffffff8ff 0xffffffffffffffc7

def z371 : W := mkw 0x00008008011a4068 0x000004004008d203 0x00000000033800e1 0x100000000019c007

def z372 : W := mkw 0x1f111fb6c0000000 0x60f888fdb6000000 0x5f801fffe0000018 0x0afc00ffff000000

def z373 : W := mkw 0xbfffffffeddffb6c 0x75ffffffff6effdb 0xffffffffffffffff 0xffffffffffffffff

def z374 : W := mkw 0x7f011bfb7ae93ee9 0x03f808dfdbd749f7 0x7f801ffffff81fff 0xbbfc00ffffffc0ff

def z375 : W := mkw 0x94eee0001716c000 0x9ca7770000b8b600 0xbc7fe0001f07e007 0x4de3ff0000f83f00

def z376 : W := mkw 0xdf7c56041ea48582 0xbefbe2b020f5242c 0x18781c001c000702 0x00c3c0e000e00038

def z377 : W := mkw 0x8b20400008a08000 0x9459020000450400 0x0000000000000000 0x0000000000000000

def z378 : W := mkw 0x1f0000481ae81040 0x00f8000240d74082 0x7f8003f81ff818e7 0xbbfc001fc0ffc0c7

def z379 : W := mkw 0x7f001ae01ae01681 0x03f800d700d700b4 0x7a001cc01cc01f06 0xabd000e600e600f8

def z380 : W := mkw 0x00c7211240000000 0x7006390892000000 0x0007800000000000 0x00003c0000000000

def z381 : W := mkw 0x1f001aa01aa00000 0x00f800d500d50000 0x7f801ff81ff80007 0x8bfc00ffc0ffc000

def z382 : W := mkw 0x0093bfffe15b7868 0x60049dffff0adbc3 0xe787ffffe3fff8fd 0xff3c3fffff1fffc7

def z383 : W := mkw 0x5f0012281aa804c1 0x02f8009140d54026 0x3f8003381ff800e7 0x99fc0019c0ffc007

def z384 : W := mkw 0x1f0000001aa00000 0x00f8000000d50000 0x180000001c000002 0x00c0000000e00000

def z385 : W := mkw 0x60001aa000000681 0x030000d500000034 0x00001c0000000700 0x000000e000000038

def z386 : W := mkw 0x2000004808e81241 0x0100000240474092 0x0000000000f80000 0x800000000007c000

def z387 : W := mkw 0x0008000104050900 0x0000400008202848 0x200000001c071f06 0x6100000000e038f8

def z388 : W := mkw 0x808ba15b7ffff868 0x8c045d0adbffffc3 0xe787e3fffffff8ff 0xff3c3f1fffffffc7

def z389 : W := mkw 0x7f001ae8004816c1 0x03f800d7400240b6 0x5f801ff800001fe0 0x3afc00ffc00000ff

def z390 : W := mkw 0x0000800013324000 0x8800040000999200 0x0000000003380001 0x000000000019c000

def z391 : W := mkw 0x5583b37b737b7ce9 0x02ac1d9bdb9bdbe7 0xe787e3ffe3fff8fd 0xff3c3f1fff1fffc7

def z392 : W := mkw 0x600000481ae816c1 0x0300000240d740b6 0x678003f81ff81fe7 0xbb3c001fc0ffc0ff

def z393 : W := mkw 0x7f001ae81ae816c1 0x03f800d740d740b6 0x1b801cf81cf80702 0x80dc00e7c0e7c038

def z394 : W := mkw 0x1400000012000000 0x00a0000000900000 0x3c0000001f000007 0x09e0000000f80000

def z395 : W := mkw 0xaa2048c0a8c0b204 0x0551024605460590 0x7a007cc0fcc0ff0e 0xabd003e607e607f8

def z396 : W := mkw 0x7f82bae81bfa56c1 0x03fc15d740dfd2b6 0xff87fff81fffffe7 0xfffc3fffc0ffffff

def z397 : W := mkw 0x5400120012000480 0x02a0009000900024 0x04000300030000e1 0x1020001800180007

def z398 : W := mkw 0x60101eeda0493fc5 0x030080f76d0249fe 0x40001fffe0001ff8 0x320000ffff0000ff

def z399 : W := mkw 0x1ff67ea480000000 0x70ffb3f524000000 0x9ffffc0000000000 0x0cffffe000000000

def z400 : W := mkw 0xaa2848c1acc5bb04 0x055142460d662dd8 0x220060c0fcc7ff0e 0xe110030607e63ff8

def z401 : W := mkw 0x9feee8b0dfb6c000 0xdcff774586fdb600 0xbfffe0f8ffffe00f 0xcdffff07c7ffff00

def z402 : W := mkw 0x9fefe1031fb7c820 0x9cff7f0818fdbe41 0xffffe3071ffff8f7 0xffffff1838ffffc7

def z403 : W := mkw 0x20110ddfe0493b6c 0x0100886eff0249db 0x40001fffe0001ff8 0x320000ffff0000ff

def z404 : W := mkw 0x9fe6600008b0c000 0x94ff330000458600 0x9fffe00000f8e000 0x8cffff000007c700

def z405 : W := mkw 0x1fe6e00013324000 0x98ff370000999200 0x9fffe00003380001 0x0cffff000019c000

def z406 : W := mkw 0x1fe668b0c0000000 0x50ff334586000000 0x9fffe0f8e0000008 0x0cffff07c7000000

def z407 : W := mkw 0x4009810317070da2 0x0a004c0818b8386d 0xe40783071f071ff7 0x7f203c1838f838ff

def z408 : W := mkw 0xaba268f0e8c0b204 0x555d134787460590 0x038060f8e0c0e008 0x801c0307c7060700

def z409 : W := mkw 0x145d850717070922 0x28a2ec2838b83849 0xbc7f80071f070017 0x4de3fc0038f83800

def z410 : W := mkw 0x0083a15361537828 0x00041d0a9b0a9bc1 0xe207e0c7e0c7f81c 0xef103f063f063fc0

def z411 : W := mkw 0x0000000120012800 0x0000000009000940 0x80006007e007e018 0x440003003f003f00

def z412 : W := mkw 0xbf7c4cc5bee5bb04 0x9dfbe2662df72dd8 0xfa787cc7fcc7ff1e 0xefd3c3e63fe63ff8

def z413 : W := mkw 0x745d9fef174f1fe3 0x2ba2ecff78ba78ff 0xfc7f9fff1f071ff7 0x7fe3fcfff8f838ff

def z414 : W := mkw 0x200008c0a0403204 0x0100004605020190 0x000000c0e0000008 0x0000000607000000

def z415 : W := mkw 0xbf7c5ee5acc5bb04 0x75fbe2f72d662dd8 0xfa787cc7fcc7ff1e 0xefd3c3e63fe63ff8

def z416 : W := mkw 0x0083a11a411a4068 0x00041d08d208d203 0xa787e33803ffe0e5 0xdd3c3f19c01fff07

def z417 : W := mkw 0x0082205960597848 0x00041102cb02cbc2 0xe38060ffe0fff81c 0xef1c0307ff07ffc0

def z418 : W := mkw 0x3ff77ff7e0413b04 0x71ffbbffbf0209d8 0xdfffffffe0001f18 0x2effffffff0000f8

def z419 : W := mkw 0x00110516c0000000 0x60008828b6000000 0x00000007e0000018 0x000000003f000000

def z420 : W := mkw 0x7f745eec9ae816c1 0x73fba2f764d740b6 0x7ff81ff81ff81fe7 0xbbffc0ffc0ffc0ff

def z421 : W := mkw 0x545d970717070da2 0x2aa2ecb838b8386d 0x987f9c071c070712 0x44c3fce038e03838

def z422 : W := mkw 0x0000000000000000 0x0000000000000000 0x64000300030018e5 0x3b200018001800c7

def z423 : W := mkw 0x740012481ae816c1 0x03a0009240d740b6 0x7c001f001ff81fe7 0xbbe000f800ffc0ff

def z424 : W := mkw 0x14d7371640000000 0x20a6b9b8b2000000 0xdfffffffe0000018 0x0effffffff000000

def z425 : W := mkw 0x800800000c848000 0x0400400000642400 0x200000001cc7e006 0xc100000000e63f00

def z426 : W := mkw 0x5fff7fb6d6040582 0x7afffbfdb6b0202c 0xdffffffffc00071a 0x0effffffffe00038

def z427 : W := mkw 0x9f6c40001ea48000 0x9cfb620000f52400 0x3ff800001ff80007 0x89ffc00000ffc000

def z428 : W := mkw 0x8ba3e15b69fbf868 0x945d1f0adb4fdfc3 0xe787e3ffe3fff8fd 0xff3c3f1fff1fffc7

def z429 : W := mkw 0x9feee0000516c000 0x9cff77000028b600 0x9fffe0000007e000 0x4cffff0000003f00

def z430 : W := mkw 0x54dfb71777176daa 0x2aa6fdb8bbb8bb6d 0xfc7fff07ff07ffff 0x7fe3fff83ff83fff

def z431 : W := mkw 0x9feee0001fb6c000 0x9cff770000fdb600 0x1dff80001f380003 0x00effc0000f9c000

def z432 : W := mkw 0xaabb6dd7ecc5bb04 0x0555db6ebf662dd8 0xfffffffffcc7ff1e 0xefffffffffe63ff8

def z433 : W := mkw 0xff6c5ae81eec96c1 0x9ffb62d740f764b6 0x7ff81ff81ff81fe7 0xbbffc0ffc0ffc0ff

def z434 : W := mkw 0x0001810201020020 0x00000c0810081001 0x04078300030000e1 0x10203c1800180007

def z435 : W := mkw 0xff385eec9eec97c5 0x07f9c2f764f764be 0x7ff81ff81ff81fe7 0xbbffc0ffc0ffc0ff

def z436 : W := mkw 0xaa0808c12cc5bb04 0x0550404609662dd8 0x7a001cc01cc7ff06 0xebd000e600e63ff8

def z437 : W := mkw 0x7f181eed1eed1fc1 0x03f8c0f768f768fe 0xfff81fff1fff1ff7 0xffffc0fff8fff8ff

def z438 : W := mkw 0x2b0008e808e81241 0x0158004740474092 0x678003f803f818e5 0xbb3c001fc01fc0c7

def z439 : W := mkw 0x54559706130204a2 0x2aa2acb830981025 0xdc7f9f07030000f1 0x1ee3fcf838180007

def z440 : W := mkw 0x9ffff7061fb6c000 0xbcffffb830fdb600 0xffffff071fffe017 0xcffffff838ffff00

def z441 : W := mkw 0xde7dd7071f878da2 0x2ef3eeb838fc3c6d 0xfe7fff071fc7fff7 0xfff3fff838fe3fff

def z442 : W := mkw 0x1ff7ffb7e1136828 0x70ffbffdbf089b41 0xdfffffffe007e018 0x4effffffff003f00

def z443 : W := mkw 0xdfffffb7dfb7cda2 0xfefffffdbefdbe6d 0xffffffffffffffff 0xffffffffffffffff

def z444 : W := mkw 0x8a20400008808000 0x0451020000440400 0x0200600000c0e000 0x8010030000060700

def z445 : W := mkw 0x0082a00001124000 0x0004150000089200 0x0587800003380001 0x002c3c000019c000

def z446 : W := mkw 0xa01804452cc5bb04 0x0500c02229662dd8 0xf8781c071cc7ff16 0xefc3c0e038e63ff8

def z447 : W := mkw 0x544c800117070da2 0x0aa2640008b8386d 0xbc7f80001f071fe7 0x7de3fc0000f838ff

def z448 : W := mkw 0x1e755f8680000000 0x20f3aafc34000000 0xde7fffc7e0000018 0x0ef3fffe3f000000

def z449 : W := mkw 0x3ff77ffec8e81241 0x71ffbbfff6474092 0xdfffffffe0f80018 0x8effffffff07c000

def z450 : W := mkw 0x6a001ae808c816c1 0x035000d7404640b6 0x7a001ff81cc01fe6 0xbbd000ffc0e600ff

def z451 : W := mkw 0x5483b35b735b7ce8 0x02a41d9adb9adbe7 0xff87ffffffffffff 0xfffc3fffffffffff

def z452 : W := mkw 0x8a2840412cc5b800 0x0451420209662dc0 0xfa7860c7fcc7f81e 0xefd3c3063fe63fc0

def z453 : W := mkw 0x0bf76db6c0000000 0x705fbb6db6000000 0x83ffe0ffe0000018 0x041fff07ff000000

def z454 : W := mkw 0x1fffffb7c5070922 0x78fffffdbe283849 0xdfffffffe0070018 0x4effffffff003800

def z455 : W := mkw 0x55c7333a522804c1 0x72ae3999d2914026 0x05878338033800e1 0x102c3c19c019c007

def z456 : W := mkw 0x0018040504050900 0x0000c02028202848 0x8078000700070010 0x4403c00038003800

def z457 : W := mkw 0x5ff7ffb6d30204a2 0x7affbffdb6981025 0xdfffffffe30000f9 0x1effffffff180007

def z458 : W := mkw 0x80efe1136517e828 0x9c077f089b28bf41 0x807fe007e007e018 0x4403ff003f003f00

def z459 : W := mkw 0x2000004008c01200 0x0100000200460090 0x200000001cc01f06 0xa100000000e600f8

def z460 : W := mkw 0x00100405a0012904 0x000080202d000948 0x00000007e0000018 0x000000003f000000

def z461 : W := mkw 0x1ff7ffb6c1124000 0x70ffbffdb6089200 0xffffffffe3ffe01d 0xcfffffffff1fff00

def z462 : W := mkw 0x95cea0001fb6c000 0x9cae750000fdb600 0x258780001fffe007 0xc12c3c0000ffff00

def z463 : W := mkw 0x15c7a15b737b7868 0x98ae3d0adb9bdbc3 0xe787e3ffe3fff8fd 0xff3c3f1fff1fffc7

def z464 : W := mkw 0x0082200000104000 0x0004110000008200 0x0380600000f8e000 0x801c03000007c700

def z465 : W := mkw 0x60001ae81ae816c1 0x030000d740d740b6 0x60001ff81ff81fe7 0xb30000ffc0ffc0ff

def z466 : W := mkw 0x0008800105070922 0x0800440008283849 0x0000000000070000 0x4000000000003800

def z467 : W := mkw 0x1fffffb6d7060000 0x78fffffdb6b83000 0xffffffffff07001f 0x4ffffffffff83800

def z468 : W := mkw 0x200008c000401200 0x0100004600020090 0x40001cc000001f00 0x220000e6000000f8

def z469 : W := mkw 0x9feee0587ffef048 0x9cff7702c3fff782 0xbfffe0f8ffffe00f 0xcdffff07c7ffff00

def z470 : W := mkw 0x7f551fee1ae816c1 0x23faa8ff70d740b6 0xffff9fff1ff81ff7 0xbffffcfff8ffc0ff

def z471 : W := mkw 0x0083a11341030820 0x00041d089a081841 0xe787e3ffe30718fd 0x7f3c3f1fff1838c7

def z472 : W := mkw 0x8028400004048000 0x0401420000202400 0x807860000007e000 0x4403c30000003f00

def z473 : W := mkw 0x9feee0481ffed040 0x9cff770240fff682 0xffffe3f81ffff8e7 0xffffff1fc0ffffc7

def z474 : W := mkw 0x15d7373640000000 0x70aeb9b9b2000000 0xddff9f3f00000010 0x0eeffcf9f8000000

def z475 : W := mkw 0x1454160400000000 0x20a2a0b020000000 0x18781c0000000000 0x00c3c0e000000000

def z476 : W := mkw 0x0001814b215b7868 0x00000c0a590adbc3 0xe407830703fff8f5 0xff203c18381fffc7

def z477 : W := mkw 0x00001aa000000000 0x000000d500000000 0x40001ff800000000 0x020000ffc0000000

def z478 : W := mkw 0xd47dd707b707ada6 0x2ea3eeb83db83d6d 0xfc7fff07ff07ffff 0x7fe3fff83ff83fff

def z479 : W := mkw 0x0082200000000000 0x0004110000000000 0x8787e00000000000 0x0c3c3f0000000000

def z480 : W := mkw 0x545d974f174f1de2 0x2aa2ecba78ba78ef 0xffff9fff1fff1ff7 0xfffffcfff8fff8ff

def z481 : W := mkw 0x7f001aa01aa00681 0x03f800d500d50034 0x3f801c001ff80707 0x89fc00e000ffc038

def z482 : W := mkw 0x9feee0413ff7f800 0x9cff770209ffbfc0 0xffffe0c7fffff81f 0xefffff063fffffc0

def z483 : W := mkw 0x8a384c848c848000 0x0451c26424642400 0xfa787cc7fcc7e01e 0xcfd3c3e63fe63f00

def z484 : W := mkw 0x7e5d9fc71fc71fa2 0x2bf2ecfe38fe38fd 0xfe7f9fc71fc71ff7 0xfff3fcfe38fe38ff

def z485 : W := mkw 0x9feee0001fb6c000 0x9cff770000fdb600 0x987fe0001c07e002 0x44c3ff0000e03f00

def z486 : W := mkw 0x0082a00001124000 0x0004150000089200 0x8007e0000007e000 0x44003f0000003f00

def z487 : W := mkw 0x0001814b014b1860 0x00000c0a580a58c3 0xe78783ff03ff18f5 0xff3c3c1ff81ff8c7

def z488 : W := mkw 0x8a3844050c858900 0x0451c22028642c48 0xfa787c071cc7ff16 0xefd3c3e038e63ff8

def z489 : W := mkw 0x004c800005060000 0x0802640000283000 0x807f800000070000 0x4403fc0000003800

def z490 : W := mkw 0x8038440484048104 0x0401c22024202408 0x0078000000000000 0x0003c00000000000

def z491 : W := mkw 0xf45d97473fc7bfa6 0x2fa2ecba39fe3dfd 0xfc7f9f071fc7fff7 0xffe3fcf838fe3fff

def z492 : W := mkw 0x9fe6e0001bb2c000 0x9cff370000dd9600 0x0787e00003f8e001 0x803c3f00001fc700

def z493 : W := mkw 0x9ffee405bfb7e904 0x9cfff7202dfdbf48 0xbfffe007ffffe01f 0xcdffff003fffff00

def z494 : W := mkw 0x8ba268b0c8b0c000 0xd45d134586458600 0x038060f8e0f8e008 0x801c0307c707c700

def z495 : W := mkw 0x544d930317070da2 0x2aa26c9818b8386d 0x240783001f071fe7 0x71203c1800f838ff

def z496 : W := mkw 0xdfeff3021fb6c4a2 0xbeff7f9810fdb625 0xbfffe3001fffe0e7 0xddffff1800ffff07

def z497 : W := mkw 0x1f83a15b7bfb7868 0x00fc1d0adbdfdbc3 0xff87e3fffffff8ff 0xfffc3f1fffffffc7

def z498 : W := mkw 0x9fff7fb6dea48000 0xfcfffbfdb6f52400 0xdffffffffc00001a 0x0effffffffe00000

def z499 : W := mkw 0x9fefe1125fb6c000 0x9cff7f0892fdb600 0xffffe3ffffffe01f 0xcfffff1fffffff00

def z500 : W := mkw 0x1f755fa680000000 0x70fbaafd34000000 0xdc7f9f0700000010 0x0ee3fcf838000000

def z501 : W := mkw 0x5400120012000480 0x02a0009000900024 0x18001c001c000702 0x00c000e000e00038

def z502 : W := mkw 0xbf385ee5acc5bb04 0x05f9c2f72d662dd8 0xfff87ffffcc7ff1e 0xefffc3ffffe63ff8

def z503 : W := mkw 0x1ff77fb6c0000000 0x70ffbbfdb6000000 0x987ffc07e0000018 0x04c3ffe03f000000

def z504 : W := mkw 0xaa384c858c858b04 0x0551c2642c642c58 0xf8781c071c071f16 0x6fc3c0e038e038f8

def z505 : W := mkw 0xabba6cc5acf5fb04 0x955dd3662d67afd8 0xfbf87cc7fcffff1e 0xefdfc3e63fe7fff8

def z506 : W := mkw 0xff385ee5bee5bf85 0x07f9c2f72df72dfc 0xfa787cc7fcc7ff1e 0xefd3c3e63fe63ff8

def z507 : W := mkw 0x545d9706170605a2 0x2aa2ecb830b8302d 0x1c7f9f001f0007e3 0x10e3fcf800f8003f

def z508 : W := mkw 0x4093b75f615b7dea 0x22049dbafb0adbef 0xe787ffffe3fffffd 0xff3c3fffff1fffff

def z509 : W := mkw 0x808aa0001fb6c000 0x8c04550000fdb600 0xa787e0001fffe007 0xcd3c3f0000ffff00

def z510 : W := mkw 0xe00800493eedbfc5 0x0700400249f76dfe 0x200000001fffffe7 0xf100000000ffffff

def z511 : W := mkw 0x0af76d96c0000000 0x7057bb6cb6000000 0xda7ffcc7e0000018 0x0ed3ffe63f000000

def z512 : W := mkw 0x54c7b31a531a44ea 0x2aa63d98d298d227 0x05878338033800e1 0x102c3c19c019c007

def z513 : W := mkw 0x545d170616040582 0x2aa2e8b830b0202c 0xdc7f9f071c000712 0x0ee3fcf838e00038

def z514 : W := mkw 0x20100c8480000304 0x0100806424000018 0x00001c0000000700 0x000000e000000038

def z515 : W := mkw 0x1fff7fb7c4050900 0x70fffbfdbe202848 0xfffffffffc071f1e 0x6fffffffffe038f8

def z516 : W := mkw 0x0000004920493868 0x00000002490249c3 0x00000000000018e0 0x30000000000000c7

def z517 : W := mkw 0xaa394ddfeccdbb6c 0x0551ca6eff666ddb 0xfa787ffffcc7fffe 0xffd3c3ffffe63fff

def z518 : W := mkw 0x15c6a00013324000 0x98ae350000999200 0xa787e00003ffe005 0xcd3c3f00001fff00

def z519 : W := mkw 0x55dfb73757070da2 0x7aaefdb9bab8386d 0xfdff9f3f1f071ff7 0x7feffcf9f8f838ff

def z520 : W := mkw 0x80a260000010c000 0x9405130000008600 0x000060000000e000 0x0000030000000700

def z521 : W := mkw 0x0000004800481040 0x0000000240024082 0x038000f800f80000 0x801c0007c007c000

def z522 : W := mkw 0x2b83a9fb69fb7a69 0x015c1d4fdb4fdbd3 0xe787e3ffe3fff8fd 0xff3c3f1fff1fffc7

def z523 : W := mkw 0x3ff77ff6c8c01200 0x71ffbbffb6460090 0xfffffffffcc01f1e 0xafffffffffe600f8

def z524 : W := mkw 0x0000004920493840 0x00000002490249c2 0xe78063ffe3fff8fd 0xff3c031fff1fffc7

def z525 : W := mkw 0x00101ea480000000 0x600080f524000000 0x00001c0000000000 0x000000e000000000

def z526 : W := mkw 0x000008b0c0000000 0x4000004586000000 0x000000f8e0000008 0x00000007c7000000

def z527 : W := mkw 0x7fe67ae81ae816c1 0x13ff33d740d740b6 0xfffffff81ff81fe7 0xbfffffffc0ffc0ff

def z528 : W := mkw 0x15f77736c0000000 0x70afbbb9b6000000 0x85ffe33fe0000018 0x042fff19ff000000

def z529 : W := mkw 0x60111ffec04816c1 0x630088fff60240b6 0x40001fffe0001ff8 0x320000ffff0000ff

def z530 : W := mkw 0x1f4c80001fa60000 0x08fa640000fd3000 0xbfff80001fff0007 0xcdfffc0000fff800

def z531 : W := mkw 0x9feff3325fb6c000 0xfcff7f9992fdb600 0xbfffe3381fffe007 0xcdffff19c0ffff00

def z532 : W := mkw 0x1feee00017060000 0x18ff770000b83000 0xbfffe0001f070007 0x4dffff0000f83800

def z533 : W := mkw 0xaa384cc4acc4b304 0x0551c26625662598 0x1a787cc0fcc0e70a 0x80d3c3e607e60738

def z534 : W := mkw 0x7f001ae93ae93ec1 0x03f800d749d749f6 0xff807fffffffffff 0xfffc03ffffffffff

def z535 : W := mkw 0x80bbe55fe55ff96c 0x0405df2aff2affcb 0xe7ffe3ffe3fff8fd 0xff3fff1fff1fffc7

def z536 : W := mkw 0x75001ae8126816c1 0x03a800d7409340b6 0x45801ff803381fe1 0x322c00ffc019c0ff

def z537 : W := mkw 0x544d9302170604a2 0x2aa26c9810b83025 0xbc7f83001f0700e7 0x5de3fc1800f83807

def z538 : W := mkw 0x0083215a60587048 0x0004190ad302c382 0xc787e3ffe0f8e018 0x8e3c3f1fff07c700

def z539 : W := mkw 0x0030440480000000 0x0001822024000000 0x80786007e0000018 0x0403c3003f000000

def z540 : W := mkw 0x15c7333240000000 0x70ae399992000000 0xc787e3ffe0000018 0x0e3c3f1fff000000

def z541 : W := mkw 0x1444000000000000 0x00a2200000000000 0x9c7f800000000000 0x0ce3fc0000000000

def z542 : W := mkw 0x0083a11a411a4068 0x00041d08d208d203 0xc787e3ffe33800f9 0x1e3c3f1fff19c007

def z543 : W := mkw 0x1fe67aa000000000 0x10ff33d500000000 0xdffffff800000000 0x0effffffc0000000

def z544 : W := mkw 0xbffeec849fb6c304 0x9dfff76424fdb618 0xbffffc001fffe707 0xcdffffe000ffff38

def z545 : W := mkw 0x15cea00017364000 0x98ae750000b9b200 0xbdff80001f3f0007 0x4deffc0000f9f800

def z546 : W := mkw 0x0083a15b615b7868 0x00041d0adb0adbc3 0xc007e3ffe007f8f8 0x76003f1fff003fc7

def z547 : W := mkw 0xaba268c0a8f0f204 0x955d134605478790 0x038060c0e0f8e008 0x801c03060707c700

def z548 : W := mkw 0x7f823af87af876c9 0x03fc11d7c3d7c3b6 0x7f807ff8fff8ffef 0xbbfc03ffc7ffc7ff

def z549 : W := mkw 0x0008800017060000 0x0800440000b83000 0x200000001f070007 0x4100000000f83800

def z550 : W := mkw 0x5f001aa8122804c1 0x02f800d540914026 0x5f801ff8033800e1 0x1afc00ffc019c007

def z551 : W := mkw 0x1fe7733240000000 0x70ff3b9992000000 0x9fffe33800000000 0x0cffff19c0000000

def z552 : W := mkw 0x4010160400000582 0x220080b02000002c 0x00001c0000000700 0x000000e000000038

def z553 : W := mkw 0x1f82a0001bb24000 0x00fc150000dd9200 0xbf87e0001fffe007 0xcdfc3f0000ffff00

def z554 : W := mkw 0x0a20400000000000 0x0051020000000000 0x9a78600000000000 0x0cd3c30000000000

def z555 : W := mkw 0x2b0008e808e81241 0x0158004740474092 0x7b801cf81cf81f06 0xabdc00e7c0e7c0f8

def z556 : W := mkw 0xaa304cc5a8c1bb04 0x055182662d460dd8 0x42007cc7e0c0ff18 0xa21003e63f0607f8

def z557 : W := mkw 0x6083bbfb615b7ee9 0x03041ddfdb0adbf7 0xe787ffffe3fffffd 0xff3c3fffff1fffff

def z558 : W := mkw 0xaa39cdc7adc7bb24 0x0551ce6e3d6e3dd9 0xfe7fffc7ffc7ffff 0xfff3fffe3ffe3fff

def z559 : W := mkw 0x54fff717d7070da2 0x7aa7ffb8beb8386d 0xfc7fff07ff071fff 0x7fe3fff83ff838ff

def z560 : W := mkw 0xbf384cc5bee5bb04 0x05f9c2662df72dd8 0xfff87cc7ffffff1f 0xefffc3e63ffffff8

def z561 : W := mkw 0x7fc6bae81bfa56c1 0x9bfe35d740dfd2b6 0x7f879ff81ff81fe7 0xbbfc3cffc0ffc0ff

def z562 : W := mkw 0x7f101eedbae93fc5 0x03f880f76dd749fe 0x7f801ffffff81fff 0xbbfc00ffffffc0ff

def z563 : W := mkw 0x0000800001124000 0x0000040000089200 0x2000000003ffe005 0xc1000000001fff00

def z564 : W := mkw 0x2a180cc50cc51b00 0x0150c066286628d8 0xfa781cc71cc71f16 0xefd3c0e638e638f8

def z565 : W := mkw 0xfffefeedbfffffc5 0x9ffff7f76dfffffe 0xffffffffffffffff 0xffffffffffffffff

def z566 : W := mkw 0x1f64400000000000 0x10fb220000000000 0x1878000000000000 0x00c3c00000000000

def z567 : W := mkw 0x0a315fb6c0000000 0x60518afdb6000000 0xda787fffe0000018 0x0ed3c3ffff000000

def z568 : W := mkw 0x60000048004816c1 0x03000002400240b6 0x0000000000001fe0 0x30000000000000ff

def z569 : W := mkw 0xaa2840412cc5bb04 0x0551420209662dd8 0xba7860001cc7ff06 0xedd3c30000e63ff8

def z570 : W := mkw 0x0083a10301134820 0x00041d0818089a41 0xe787e30703fff8f5 0xff3c3f18381fffc7

def z571 : W := mkw 0x2b0008a008a00201 0x0158004500450010 0x0000000000000000 0x0000000000000000

def z572 : W := mkw 0xfe7ddf879f878fa6 0x2ff3eefc3cfc3c7d 0xfc7f9f071f071ff7 0x7fe3fcf838f838ff

def z573 : W := mkw 0x5f5d97071fa70da2 0x2afaecb838fd386d 0xffff9f071fff1ff7 0xfffffcf838fff8ff

def z574 : W := mkw 0x5f001aa012000480 0x02f800d500900024 0x7f801ff81f001fe7 0x3bfc00ffc0f800ff

def z575 : W := mkw 0xffffffc7bff7ffa6 0xbffffffe3dffbffd 0xffffffc7ffffffff 0xfffffffe3fffffff

def z576 : W := mkw 0x1f755fb6c0000000 0x70fbaafdb6000000 0x58781fffe0000018 0x02c3c0ffff000000

def z577 : W := mkw 0x3f0008e81ae81241 0x01f8004740d74092 0x3f8000f81ff80007 0x89fc0007c0ffc000

def z578 : W := mkw 0xea395fc7acc5bfa6 0x2751cafe3d662dfd 0xfa787fc7fcc7fffe 0xffd3c3fe3fe63fff

def z579 : W := mkw 0x5444120012000482 0x2aa2209000900024 0x0000000000000000 0x0000000000000000

def z580 : W := mkw 0x0010040500010900 0x0000802028000848 0x40001c0700001f10 0x220000e0380000f8

def z581 : W := mkw 0xa0384cc5a445bb04 0x0501c2662d222dd8 0xc0787cc7e007ff18 0x6603c3e63f003ff8

def z582 : W := mkw 0x9fff7fb6cc848000 0x74fffbfdb6642400 0xfffffffffcc7e01e 0xcfffffffffe63f00

def z583 : W := mkw 0xbf7c4c849ea48304 0x9dfbe26424f52418 0x18781c001c000702 0x00c3c0e000e00038

def z584 : W := mkw 0x0001011a40080068 0x00000808d2004003 0x00000338000000e0 0x10000019c0000007

def z585 : W := mkw 0x7f111ffedae816c1 0x63f888fff6d740b6 0x7f801ffffff81fff 0xbbfc00ffffffc0ff

def z586 : W := mkw 0x14d7b75f615b7868 0x20a6bdbafb0adbc3 0xffffffffe3fff8fd 0xffffffffff1fffc7

def z587 : W := mkw 0x7ff77ffec04816c1 0x73ffbbfff60240b6 0xdfffffffe0001ff8 0x3effffffff0000ff

def z588 : W := mkw 0x2a100cc5a8c13b04 0x015080662d4609d8 0x7a001cc7fcc01f1e 0xabd000e63fe600f8

def z589 : W := mkw 0x20111ff7e0413b04 0x610088ffbf0209d8 0x40001fffe0001f18 0x220000ffff0000f8

def z590 : W := mkw 0x14f77716c0000000 0x70a7bbb8b6000000 0xdc7fff07e0000018 0x0ee3fff83f000000

def z591 : W := mkw 0x1500000012200000 0x00a8000000910000 0x0580000003380001 0x002c00000019c000

def z592 : W := mkw 0x5ff77fbed22804c1 0x72ffbbfdf6914026 0xdfffffffe33800f9 0x1effffffff19c007

def z593 : W := mkw 0x7f745ea49aa00681 0x73fba2f524d50034 0x18781c001c000702 0x00c3c0e000e00038

def z594 : W := mkw 0x5408920117070da2 0x0aa0449008b8386d 0x7c001f001f071fe7 0x7be000f800f838ff

def z595 : W := mkw 0x0a304cc5a0413800 0x005182662d0209c0 0xfa787cc7e0c7f81c 0xefd3c3e63f063fc0

def z596 : W := mkw 0x80204000a000a004 0x0401020005000500 0x00006000e000e008 0x0000030007000700

def z597 : W := mkw 0xaa2848c0acc4b204 0x0551424605662590 0xba7860c0fcc7e00e 0xcdd3c30607e63f00

def z598 : W := mkw 0x0082201840184048 0x00041100c200c202 0x0180003800380000 0x000c0001c001c000

def z599 : W := mkw 0xbfeee0413ff7fb04 0x9dff770209ffbfd8 0xbfffe0001fffff07 0xedffff0000fffff8

def z600 : W := mkw 0x405d850717070da2 0x2a02ec2838b8386d 0xa07f80071f071ff7 0x7503fc0038f838ff

def z601 : W := mkw 0xab2048e8a8e8b245 0x0559024745474592 0x038060f8e0f8e008 0x801c0307c707c700

def z602 : W := mkw 0x1544122000000000 0x70aa209100000000 0x0000000000000000 0x0000000000000000

def z603 : W := mkw 0x00008049215b7868 0x00000402490adbc3 0xe20060c7e3fff8fd 0xff1003063f1fffc7

def z604 : W := mkw 0x545d975f774f3dea 0x2aa2ecbafbba79ef 0xfc7f9fffff071fff 0x7fe3fcfffff838ff

def z605 : W := mkw 0x1f833bb240000000 0x00fc19dd92000000 0xdf87ffffe0000018 0x0efc3fffff000000

def z606 : W := mkw 0x40000008122804c1 0x0200000040914026 0x00000000033800e1 0x100000000019c007

def z607 : W := mkw 0xbffe6cc5acc5bb04 0x15fff3662d662dd8 0xfffffcc7fcc7ff1e 0xefffffe63fe63ff8

def z608 : W := mkw 0xfe7c5e849e848786 0x2ff3e2f424f4243c 0x18781c001c000702 0x00c3c0e000e00038

def z609 : W := mkw 0xaa2048c1a8c1ba04 0x055102460d460dd0 0xe20060c7e0c7f81c 0xef1003063f063fc0

def z610 : W := mkw 0x9f7c5ea49ea48000 0xfcfbe2f524f52400 0x18781c001c000002 0x00c3c0e000e00000

def z611 : W := mkw 0x60111fef00491fe3 0x230088ff780248ff 0x40001fff00001ff0 0x320000fff80000ff

def z612 : W := mkw 0x0083a11361136828 0x00041d089b089b41 0xa787e007e3ffe01d 0xcd3c3f003f1fff00

def z613 : W := mkw 0x8000000008b0c000 0x8400000000458600 0x0000000000f8e000 0x800000000007c700

def z614 : W := mkw 0x0b0008a000000000 0x0058004500000000 0x038000f800000000 0x001c0007c0000000

def z615 : W := mkw 0x0000000000000000 0x0000000000000000 0x0000000000000000 0x0000000000000000

def z616 : W := mkw 0xffffffef1fffdfe3 0xbfffffff78fffeff 0xffffffff1ffffff7 0xfffffffff8ffffff

def z617 : W := mkw 0x0083a11b611b6868 0x00041d08db08db43 0x8587e33fe33fe0f9 0x542c3f19ff19ff07

def z618 : W := mkw 0x0000000000000000 0x0000000000000000 0x478003f800000000 0x0a3c001fc0000000

def z619 : W := mkw 0x40008000130204a2 0x0a00040000981025 0x00000000030000e1 0x1000000000180007

def z620 : W := mkw 0x0082a048015a5040 0x00041502400ad282 0xe787e3f803fff8e5 0xff3c3f1fc01fffc7

def z621 : W := mkw 0xd4fff7071717cda2 0xbea7ffb838b8be6d 0xfc7fff071f07fff7 0x7fe3fff838f83fff

def z622 : W := mkw 0x0001010200000000 0x0000080810000000 0xc407830700000010 0x0e203c1838000000

def z623 : W := mkw 0x7f009ae93bfb7ee9 0x03f804d749dfdbf7 0x7f801ff81fffffe7 0xfbfc00ffc0ffffff

def z624 : W := mkw 0xff7ddfefbfefbfe7 0x2ffbeeff7dff7dff 0xffffffffffffffff 0xffffffffffffffff

def z625 : W := mkw 0x2093addfe15b7b6c 0x01049d6eff0adbdb 0xe787ffffe3fffffd 0xff3c3fffff1fffff

def z626 : W := mkw 0xffeffbfb7ffffee9 0x9fff7fdfdbfffff7 0xffffffffffffffff 0xffffffffffffffff

def z627 : W := mkw 0x9f6c40001ea48000 0x9cfb620000f52400 0xba7860001cc7e006 0xcdd3c30000e63f00

def z628 : W := mkw 0x6083a15b7bfb7ee9 0x03041d0adbdfdbf7 0xe787e3ffffffffff 0xff3c3f1fffffffff

def z629 : W := mkw 0x7f111fef1ae91fe3 0x23f888ff78d748ff 0x7f801fff1ff81ff7 0xbbfc00fff8ffc0ff

def z630 : W := mkw 0xffbbffffffffffed 0x07fddfffffffffff 0xffffffffffffffff 0xffffffffffffffff

def z631 : W := mkw 0x1fe660001aa00000 0x10ff330000d50000 0xbfffe0001ff80007 0x8dffff0000ffc000

def z632 : W := mkw 0xea384ccdbeedbfc5 0x0751c2666df76dfe 0xfa787cc7ffffffff 0xffd3c3e63fffffff

def z633 : W := mkw 0xdfeef2281fbec4c1 0x9eff779140fdf626 0xbfffe3381fffe0e7 0xddffff19c0ffff07

def z634 : W := mkw 0x20100cc5a0413b04 0x010080662d0209d8 0xe2007cc7e0c7ff1c 0xef1003e63f063ff8

def z635 : W := mkw 0x7f001aa81aa806c1 0x03f800d540d54036 0x1d801f381f3807e3 0x10ec00f9c0f9c03f

def z636 : W := mkw 0x15c6200000000000 0x10ae310000000000 0x0587800000000000 0x002c3c0000000000

def z637 : W := mkw 0x54459302130204a2 0x2aa22c9810981025 0x7c079f001f001fe7 0x3be03cf800f800ff

def z638 : W := mkw 0x54dfb71757070da2 0x2aa6fdb8bab8386d 0xffffffffff071fff 0x7ffffffffff838ff

def z639 : W := mkw 0x545d9fb7d7070da2 0x6aa2ecfdbeb8386d 0xfc7f9fffff071fff 0x7fe3fcfffff838ff

def z640 : W := mkw 0x0b00000008a00000 0x0058000000450000 0x0380000000f80000 0x801c00000007c000

def z641 : W := mkw 0x2a0008c008c01200 0x0150004600460090 0x020000c000c00000 0x8010000600060000

def z642 : W := mkw 0x0082a059615b7868 0x00041502cb0adbc3 0x238060f8e3fff8ed 0xf11c0307c71fffc7

def z643 : W := mkw 0xbe7d5fc7acc5bb04 0x25f3eafe3d662dd8 0xfe7fffc7fcc7ff1e 0xeff3fffe3fe63ff8

def z644 : W := mkw 0x7ff7fffffbfb7ee9 0x73ffbfffffdfdbf7 0xffffffffffffffff 0xffffffffffffffff

def z645 : W := mkw 0x144c000016040000 0x08a2600000b02000 0x187800001c000002 0x00c3c00000e00000

def z646 : W := mkw 0x0ba2600000000000 0x105d130000000000 0x0380600000000000 0x001c030000000000

def z647 : W := mkw 0x0000004000401000 0x0000000200020080 0x620000c000c01804 0xab100006000600c0

def z648 : W := mkw 0x7fa27af8dae816c1 0x53fd13d7c6d740b6 0x7f807ff8fff81fef 0xbbfc03ffc7ffc0ff

def z649 : W := mkw 0xe00880413fc7bfa6 0x0f00440209fe3dfd 0x200000001fc7ffe7 0xf100000000fe3fff

def z650 : W := mkw 0x545c960517070da2 0x2aa2e4b028b8386d 0x38781c001f071fe7 0x71c3c0e000f838ff

def z651 : W := mkw 0x15d73fb6c0000000 0x70aeb9fdb6000000 0x45879fffe0000018 0x022c3cffff000000

def z652 : W := mkw 0x80fee405a517e904 0x9c07f7202d28bf48 0x807fe007e007e018 0x4403ff003f003f00

def z653 : W := mkw 0xaa384cc48cc49304 0x0551c26624662498 0x7a781cc01cc01f06 0xabd3c0e600e600f8

def z654 : W := mkw 0x0083215a40481040 0x0004190ad2024082 0xe787e3ffe3f818fd 0xbf3c3f1fff1fc0c7

def z655 : W := mkw 0x1ff77fb6c0000000 0x70ffbbfdb6000000 0x1dff9f3800000000 0x00effcf9c0000000

def z656 : W := mkw 0x800880000516c000 0x8c0044000028b600 0x000000000007e000 0x4000000000003f00

def z657 : W := mkw 0x0a304c8480000000 0x0051826424000000 0x18781c0000000000 0x00c3c0e000000000

def z658 : W := mkw 0xaa384c848c848304 0x0551c26424642418 0xba787c001cc7e706 0xcdd3c3e000e63f38

def z659 : W := mkw 0x5f7c5ea496040582 0x7afbe2f524b0202c 0x18781c001c000702 0x00c3c0e000e00038

def z660 : W := mkw 0x0bb37fb6c0000000 0x705d9bfdb6000000 0x43807fffe0000018 0x021c03ffff000000

def z661 : W := mkw 0x0045810201020022 0x28022c0810081001 0x0007800000000000 0x00003c0000000000

def z662 : W := mkw 0x0182200000304000 0x900c110000018200 0x0180000000380000 0x000c00000001c000

def z663 : W := mkw 0x545c160516050d82 0x2aa2e0b028b0286c 0xf8781c071c071f16 0x6fc3c0e038e038f8

def z664 : W := mkw 0x7f4c9ae81fee16c1 0x0bfa64d740ff70b6 0xffff9ff81fff1fe7 0xfffffcffc0fff8ff

def z665 : W := mkw 0x0082a058615a7048 0x00041502c30ad382 0xa787e0f8e3ffe00d 0xcd3c3f07c71fff00

def z666 : W := mkw 0x0083211240000000 0x0004190892000000 0x0587833800000000 0x002c3c19c0000000

def z667 : W := mkw 0x1f001aa000000000 0x00f800d500000000 0x18001c0000000000 0x00c000e000000000

def z668 : W := mkw 0x55c7b302133244a2 0xbaae3d9810999225 0x05878300033800e1 0x102c3c180019c007

def z669 : W := mkw 0x0083a15b615b7868 0x00041d0adb0adbc3 0x458783ffe33818f9 0x322c3c1fff19c0c7

def z670 : W := mkw 0xff081ae93eedbfc5 0x07f840d749f76dfe 0x7f801ff81fffffe7 0xfbfc00ffc0ffffff

def z671 : W := mkw 0x95eee0001736c000 0x9caf770000b9b600 0x85ffe000033fe001 0x442fff000019ff00

def z672 : W := mkw 0x0001814321433820 0x00000c0a190a19c1 0xe607e3c7e3c7f8fd 0xff303f1e3f1e3fc7

def z673 : W := mkw 0x80ffe516c516c000 0xfc07ff28b628b600 0x807fe007e007e018 0x4403ff003f003f00

def z674 : W := mkw 0xd45d97071fb7cda2 0xaea2ecb838fdbe6d 0xfc7f9f071ffffff7 0xffe3fcf838ffffff

def z675 : W := mkw 0x1fc73bb240000000 0x70fe39dd92000000 0x5f879ff800000000 0x0afc3cffc0000000

def z676 : W := mkw 0x15c7a11a533a4068 0x98ae3d08d299d203 0x05878338033800e1 0x102c3c19c019c007

def z677 : W := mkw 0x4000000100010da2 0x020000000800086d 0x0000000000001fe0 0x30000000000000ff

def z678 : W := mkw 0x0a00088000000000 0x0050004400000000 0x5a001cc000000000 0x0ad000e600000000

def z679 : W := mkw 0x7f0000481ae816c1 0x03f8000240d740b6 0x3f8000001ff81fe7 0xb9fc000000ffc0ff

def z680 : W := mkw 0x600880491fef1fe3 0x0b00440248ff78ff 0x200000001fff1fe7 0xf100000000fff8ff

def z681 : W := mkw 0x200008e800481241 0x0100004740024092 0x000000f800000000 0x00000007c0000000

def z682 : W := mkw 0x1ff77ff7e0413800 0x70ffbbffbf0209c0 0xffffffffe0c7f81c 0xefffffffff063fc0

def z683 : W := mkw 0xaa7dcdc7adc7bb26 0x2d53ee6e3d6e3dd9 0xfa7ffcc7fcc7ff1e 0xefd3ffe63fe63ff8

def z684 : W := mkw 0x1fe7e15b615b7868 0x10ff3f0adb0adbc3 0xffffe3ffe3fff8fd 0xffffff1fff1fffc7

def z685 : W := mkw 0x0083215b60597868 0x0004190adb02cbc3 0x438063ffe0f8f8f8 0xb21c031fff07c7c7

def z686 : W := mkw 0x0082a04121537800 0x00041502090a9bc0 0xe787e0c7e3fff81d 0xef3c3f063f1fffc0

def z687 : W := mkw 0x9fee60001ea48000 0x9cff730000f52400 0x9fffe0001c000002 0x0cffff0000e00000

def z688 : W := mkw 0x7f001ae81ae816c1 0x03f800d740d740b6 0x58001ff81c001fe2 0x32c000ffc0e000ff

def z689 : W := mkw 0x9fee60001eb4c000 0x9cff730000f5a600 0x1bf860001cf8e002 0x80dfc30000e7c700

def z690 : W := mkw 0xaabbedd7edd7fb2c 0x0555df6ebf6ebfd9 0xfa7ffcc7fcc7ff1e 0xefd3ffe63fe63ff8

def z691 : W := mkw 0x0ba268f8e0587048 0x505d1347c702c382 0x038060f8e0f8e008 0x801c0307c707c700

def z692 : W := mkw 0x7f001aa01aa00681 0x03f800d500d50034 0x5f801ff81c000702 0x0afc00ffc0e00038

def z693 : W := mkw 0x4000000012000480 0x0200000000900024 0x200000001f001fe7 0x3100000000f800ff

def z694 : W := mkw 0xa000004028c0b204 0x0500000201460590 0x0000000000c0e000 0x8000000000060700

def z695 : W := mkw 0x1500122000000000 0x00a8009100000000 0x0580033800000000 0x002c0019c0000000

def z696 : W := mkw 0x745d974f1fef1fe3 0x2ba2ecba78ff78ff 0xfc7f9f071fff1ff7 0xffe3fcf838fff8ff

def z697 : W := mkw 0x00100c8480000000 0x0000806424000000 0x40001cc7e0000018 0x020000e63f000000

def z698 : W := mkw 0x7f5c1ea41ea40783 0x2bfae0f520f5203c 0x18781c001c000702 0x00c3c0e000e00038

def z699 : W := mkw 0xe00880481ffed6c1 0x8f00440240fff6b6 0x200000001fffffe7 0xf100000000ffffff

def z700 : W := mkw 0x9fff7fb7e405a904 0x74fffbfdbf202d48 0xdfffffffe007e018 0x4effffffff003f00

def z701 : W := mkw 0x1fc6a0001bb24000 0x98fe350000dd9200 0x3f8780001ff80007 0x89fc3c0000ffc000

def z702 : W := mkw 0x74001ae8124816c1 0x03a000d7409240b6 0x7c001ff81f001fe7 0x3be000ffc0f800ff

def z703 : W := mkw 0x60011bfb60493ee9 0x030008dfdb0249f7 0x40001fffe0001ff8 0x320000ffff0000ff

def z704 : W := mkw 0x9fffe5071fb7c922 0xbcffff2838fdbe49 0xbfffe0071fffe017 0xcdffff0038ffff00

def z705 : W := mkw 0x9ffee4051fb7c900 0x9cfff72028fdbe48 0xfffffc071fffff17 0xefffffe038fffff8

def z706 : W := mkw 0x4018840517070da2 0x0a00c42028b8386d 0xf8781c071f071ff7 0x7fc3c0e038f838ff

def z707 : W := mkw 0xab384cedacedbb45 0x0559c2676d676dda 0xfff87fffffffffff 0xffffc3ffffffffff

def z708 : W := mkw 0x80384405a405a904 0x0401c2202d202d48 0x98787c07fc07e71a 0x44c3c3e03fe03f38

def z709 : W := mkw 0x0aa2e00001124000 0x0055170000089200 0xbfffe00003ffe005 0xcdffff00001fff00

def z710 : W := mkw 0xaba268e8a8f8f245 0x955d13474547c792 0x038060f8e0f8e008 0x801c0307c707c700

def z711 : W := mkw 0x2b5d8def0def1b63 0x295aec6f786f78db 0x83ff80ff00ff0010 0xc41ffc07f807f800

def z712 : W := mkw 0x008aa00005164000 0x000455000028b200 0xbfffe0001fffe007 0xcdffff0000ffff00

def z713 : W := mkw 0x545d970617060480 0x2aa2ecb830b83024 0xfc7f9f071f071ff7 0x7fe3fcf838f838ff

def z714 : W := mkw 0x5419970717070da0 0x02a0ccb838b8386d 0xfc7f9f071f071ff7 0x7fe3fcf838f838ff

def z715 : W := mkw 0x9f6d415b7eedb868 0x9cfb6a0adbf76dc3 0x587803fffc0018fa 0x32c3c01fffe000c7

def z716 : W := mkw 0xaabbed9ecd9ec36c 0x0555df6cf66cf61b 0x1dff9f381f3807e3 0x10effcf9c0f9c03f

def z717 : W := mkw 0x80ffe517c517c922 0xfc07ff28be28be49 0x807fe007e007e018 0x4403ff003f003f00

def z718 : W := mkw 0x9fe6e00009b2c000 0x94ff3700004d9600 0xbfffe00003ffe005 0xcdffff00001fff00

def z719 : W := mkw 0x545d971777072daa 0x2aa2ecb8bbb8396d 0xfc7f9f07ff071fff 0x7fe3fcf83ff838ff

def z720 : W := mkw 0xd45d97073707ada6 0x2ea2ecb839b83d6d 0xfc7f9f071f07fff7 0x7fe3fcf838f83fff

def z721 : W := mkw 0x9feee8801fb6c000 0x9cff774400fdb600 0xfffffcc01fffe007 0xcfffffe600ffff00

def z722 : W := mkw 0xb5cf33736cc5bb04 0x75ae799b9b662dd8 0x258783381cc7ff06 0xe12c3c19c0e63ff8

def z723 : W := mkw 0x545d170716050da2 0x2aa2e8b838b0286d 0xdc7f9f071c001ff2 0x3ee3fcf838e000ff

def z724 : W := mkw 0x405d970705070da2 0x2a02ecb83828386d 0xf87f9f071c071ff6 0x7fc3fcf838e038ff

def z725 : W := mkw 0x4baae8b1d7070da2 0x5a5d57458eb8386d 0x238060f8ff071fef 0x711c0307c7f838ff

def z726 : W := mkw 0x555d972717270da3 0x2aaaecb938b9386d 0xfc7f9f071f071ff7 0x7fe3fcf838f838ff

def z727 : W := mkw 0xfe65dbc2bbc2b6a6 0x2ff32ede15de15b5 0x0607e3c0e3c0e0e9 0x90303f1e071e0707

def z728 : W := mkw 0x55c7b31a533a44ea 0xbaae3d98d299d227 0x05878338033800e1 0x102c3c19c019c007

def z729 : W := mkw 0x0083a11341134820 0x00041d089a089a41 0xe787e3ffe3fff8fd 0xff3c3f1fff1fffc7

def z730 : W := mkw 0xdfeef2001fb6c480 0x9eff779000fdb624 0xbfffe3001fffe0e7 0xddffff1800ffff07

def z731 : W := mkw 0x2a304cc5a8c13a00 0x015182662d4609d0 0xfa787cc7fcc7ff1e 0xefd3c3e63fe63ff8

def z732 : W := mkw 0x7f645ae81ae816c1 0x13fb22d740d740b6 0x7ff81ff81ff81fe7 0xbbffc0ffc0ffc0ff

def z733 : W := mkw 0x0bf76db6c0000000 0x705fbb6db6000000 0xc7ffe3ffe0000018 0x0e3fff1fff000000

def z734 : W := mkw 0x60f7655edae816c1 0x7307bb2af6d740b6 0xa07fe007fff81fff 0xb503ff003fffc0ff

def z735 : W := mkw 0x9ff77fb6c010c000 0xf4ffbbfdb6008600 0xdfffffffe000e018 0x0effffffff000700

def z736 : W := mkw 0x545c960517070d80 0x0aa2e4b028b8386c 0xfc7f9f071f071ff7 0x7fe3fcf838f838ff

def z737 : W := mkw 0x00dfa5174517492a 0x2806fd28ba28ba49 0x807f800700070010 0x4403fc0038003800

def z738 : W := mkw 0xe00880493fffffed 0x0700440249ffffff 0x200000001fffffe7 0xf100000000ffffff

def z739 : W := mkw 0x54001208120804c0 0x02a0009040904026 0x7d801f381f381fe7 0x3bec00f9c0f9c0ff

def z740 : W := mkw 0x405d850717070da2 0x2a02ec2838b8386d 0xf87f9c071f071ff7 0x7fc3fce038f838ff

def z741 : W := mkw 0x00088049255f7968 0x00004402492afbcb 0x200000001fffffe7 0xf100000000ffffff

def z742 : W := mkw 0xe0eefae8055ed6c1 0x9f0777d7402af6b6 0xc07ffff80007ffe0 0x7603ffffc0003fff

def z743 : W := mkw 0x555d970717270da2 0xbaaaecb838b9386d 0xfc7f9f071f071ff7 0x7fe3fcf838f838ff

def z744 : W := mkw 0x55c7b33a533a44c1 0xfaae3d99d299d226 0x05878338033800e1 0x102c3c19c019c007

def z745 : W := mkw 0xff7c5ea49ea48785 0x77fbe2f524f5243c 0x18781c001c000702 0x00c3c0e000e00038

def z746 : W := mkw 0x545d971757070da2 0x2aa2ecb8bab8386d 0xfc7f9fffff071fff 0x7fe3fcfffff838ff

def z747 : W := mkw 0xdfeee0001fb6c4a2 0x9eff770000fdb625 0xbfffe0001fffe0e7 0xddffff0000ffff07

def z748 : W := mkw 0xff7c5ea49ea48787 0x2ffbe2f524f5243c 0x18781c001c000702 0x00c3c0e000e00038

def z749 : W := mkw 0x54de365c765c75ca 0x2aa6f1b2e3b2e3ae 0x1bf87cf8fcf8e70a 0x80dfc3e7c7e7c738

def z750 : W := mkw 0x0bf77fb6c0000000 0x705fbbfdb6000000 0xc3ffffffe0000018 0x061fffffff000000

def z751 : W := mkw 0x1fcea0001fb64000 0x08fe750000fdb200 0xbfffe0001fffe007 0xcdffff0000ffff00

def z752 : W := mkw 0x1ff77fb6c0000000 0x70ffbbfdb6000000 0xffffffffe3f8001d 0x8fffffffff1fc000

def z753 : W := mkw 0x9faae0001fb6c000 0x04fd570000fdb600 0xbfffe0001fffe007 0xcdffff0000ffff00

def z754 : W := mkw 0x8aeee0000d96c000 0x9c577700006cb600 0xbfffe0001fffe007 0xcdffff0000ffff00

def z755 : W := mkw 0x555d972717070da2 0x7aaaecb938b8386d 0xfc7f9f071f071ff7 0x7fe3fcf838f838ff

def z756 : W := mkw 0xbfeee8801fb6c200 0x9dff774400fdb610 0xbffffc001fffe707 0xcdffffe000ffff38

def z757 : W := mkw 0x1ff77fb6c0304000 0xf0ffbbfdb6018200 0xdfffffffe0380018 0x0effffffff01c000

def z758 : W := mkw 0x9feee0001fb6c000 0x9cff770000fdb600 0x9bffe0001cffe002 0xc4dfff0000e7ff00

def z759 : W := mkw 0x35d6acc5b3737b04 0x99aeb5662d9b9bd8 0x45879cc7e3381f19 0x222c3ce63f19c0f8

def z760 : W := mkw 0x00ffe517e517692a 0x7807ff28bf28bb49 0x807fe007e007e018 0x4403ff003f003f00

def z761 : W := mkw 0x7f205ae89ae816c1 0x53f902d744d740b6 0x7f801ff81ff81fe7 0xbbfc00ffc0ffc0ff

def z762 : W := mkw 0xff001ae83ae8b6c5 0x07f800d741d745b6 0x7f801ff81ff8ffe7 0xbbfc00ffc0ffc7ff

def z763 : W := mkw 0x5ff77fb6c0000480 0x72ffbbfdb6000024 0xdfffffffe0001ff8 0x3effffffff0000ff

def z764 : W := mkw 0x80ffe517e517e92c 0x9c07ff28bf28bf49 0x807fe007e007e018 0x4403ff003f003f00

def z765 : W := mkw 0x00088049375f7868 0x0800440249bafbc3 0x200000001ffff8e7 0xf100000000ffffc7

def z766 : W := mkw 0x80aae0000516c000 0x040557000028b600 0xa7ffe00003ffe005 0xcd3fff00001fff00

def z767 : W := mkw 0x80ffe5176517e92a 0xbc07ff28bb28bf49 0x807fe007e007e018 0x4403ff003f003f00

def z768 : W := mkw 0x9fee60001ea48000 0x14ff730000f52400 0xbfffe0001fffe007 0xcdffff0000ffff00

def z769 : W := mkw 0x0018040524052900 0x0000c02029202948 0xf8787c07fc07ff1e 0x6fc3c3e03fe03ff8

def z770 : W := mkw 0x5ff77fb6daa00480 0x72ffbbfdb6d50024 0xfffffffffff81fff 0xbfffffffffffc0ff

def z771 : W := mkw 0x1ff77fb6c0000000 0x70ffbbfdb6000000 0xffffffffe0c7e01c 0xcfffffffff063f00

def z772 : W := mkw 0xcbb3770708b1cda2 0xb65d9bb838458e6d 0x43807f0700f8fff0 0xb21c03f83807c7ff

def z773 : W := mkw 0x8baae0000db6c000 0x945d5700006db600 0xbfffe0001fffe007 0xcdffff0000ffff00

def z774 : W := mkw 0xd538562db62dadc5 0x06a9c2b16db16d6e 0x85f8633fe33fe0f9 0x542fc319ff19ff07

def z775 : W := mkw 0x0083a11a411a4068 0x00041d08d208d203 0xe787e3ffe3ffe0fd 0xdf3c3f1fff1fff07

def z776 : W := mkw 0x8beee0000db6c000 0x9c5f7700006db600 0xbbffe0001cffe006 0xcddfff0000e7ff00

def z777 : W := mkw 0x9feefab0dfb6c000 0xdcff77d586fdb600 0xfffffff8ffffe00f 0xcfffffffc7ffff00

def z778 : W := mkw 0x555d970717270da2 0x2aaaecb838b9386d 0xfdff9f071f3f1ff7 0x7feffcf838f9f8ff

def z779 : W := mkw 0x1ff76d96c0000000 0x10ffbb6cb6000000 0xdfffffffe0000018 0x0effffffff000000

def z780 : W := mkw 0x00551fb6c0000000 0x6002a8fdb6000000 0xc07f9fffe0000018 0x0603fcffff000000

def z781 : W := mkw 0x1ff77fb6c0000000 0x70ffbbfdb6000000 0xffffffffe30018fd 0x3fffffffff1800c7

def z782 : W := mkw 0x54c7b312531244aa 0x2aa63d9892989225 0x04078300030000e1 0x10203c1800180007

def z783 : W := mkw 0x545d170704050da2 0x22a2e8b83820286d 0xfc7f9f071c071ff6 0x7fe3fcf838e038ff

def z784 : W := mkw 0x5ff77fb6d2000482 0x7affbbfdb6900024 0xdfffffffe0000018 0x0effffffff000000

def z785 : W := mkw 0x00f76db6c0000000 0x7007bb6db6000000 0x807fe0ffe0000018 0x0403ff07ff000000

def z786 : W := mkw 0x1ff77fb6c8a00000 0x70ffbbfdb6450000 0xdfffffffe0f80018 0x8effffffff07c000

def z787 : W := mkw 0x5f0012281aa804c1 0x02f8009140d54026 0x7f801f381ff81fe7 0xbbfc00f9c0ffc0ff

def z788 : W := mkw 0x545d973757070da2 0x6aa2ecb9bab8386d 0xfc7f9f3f1f071ff7 0x7fe3fcf9f8f838ff

def z789 : W := mkw 0xbfeee8a01fb6c201 0x9dff774500fdb610 0xbfffe0001fffe007 0xcdffff0000ffff00

def z790 : W := mkw 0x9feef2001fb6c000 0x9cff779000fdb600 0xffffff001fffe007 0xcffffff800ffff00

def z791 : W := mkw 0x6a0008c81ae816c1 0x0350004640d740b6 0x7f801ff81ff81fe7 0xbbfc00ffc0ffc0ff

def z792 : W := mkw 0x0000004800481040 0x0000000240024082 0x7f801ff81ff81fe7 0xbbfc00ffc0ffc0ff

def z793 : W := mkw 0x7f205ae81ae816c1 0x03f902d740d740b6 0xfff87ff81ff81fe7 0xbfffc3ffc0ffc0ff

def z794 : W := mkw 0x0011055f60493968 0x0000882afb0249cb 0x40001fffe0001ff8 0x320000ffff0000ff

def z795 : W := mkw 0x7f001ae81ae816c1 0x03f800d740d740b6 0xff807ff81fffffe7 0xfffc03ffc0ffffff

def z796 : W := mkw 0x9feee0001fb6c000 0x9cff770000fdb600 0xfffffc001fffff07 0xefffffe000fffff8

def z797 : W := mkw 0x1ff77fb6daa00000 0x70ffbbfdb6d50000 0xdffffffffc00001a 0x0effffffffe00000

def z798 : W := mkw 0x14c6a00001124000 0x00a6350000089200 0xbfffe00003ffe005 0xcdffff00001fff00

def z799 : W := mkw 0x545c840517070da2 0x0aa2e42028b8386d 0xfc7f9c071f071ff7 0x7fe3fce038f838ff

def z800 : W := mkw 0xaa384cc5acc5bb04 0x0551c2662d662dd8 0xd8787cc7fc07ff1a 0x66c3c3e63fe03ff8

def z801 : W := mkw 0xaba268f8c8f8d241 0xd55d1347c647c692 0x038060f8e0f8e008 0x801c0307c707c700

def z802 : W := mkw 0x1ff77fb6c0000000 0x70ffbbfdb6000000 0xfffffffffc001f1e 0x2fffffffffe000f8

def z803 : W := mkw 0x15f77736c0000000 0x70afbbb9b6000000 0xc7ffe3ffe0000018 0x0e3fff1fff000000

def z804 : W := mkw 0x1ff77fb6c0000000 0x70ffbbfdb6000000 0x87ffe3ffe0000018 0x043fff1fff000000

def z805 : W := mkw 0x00110ddfe0493868 0x0000886eff0249c3 0x40001fffe00018f8 0x320000ffff0000c7

def z806 : W := mkw 0xaa384cedaccdbb45 0x0551c2676d666dda 0xfa787cfffcc7ff1e 0xefd3c3e7ffe63ff8

def z807 : W := mkw 0x009ba51765176928 0x0004dd28bb28bb49 0x807fe007e007e018 0x4403ff003f003f00

def z808 : W := mkw 0x1f74deeda15b7868 0x70fba6f76d0adbc3 0x38781c0003fff8e5 0xf1c3c0e0001fffc7

def z809 : W := mkw 0x0a384cc5a4453900 0x0051c2662d2229c8 0xfa787cc7fcc7ff1e 0xefd3c3e63fe63ff8

def z810 : W := mkw 0x60111fffe0493fed 0x030088ffff0249ff 0x40001fffe0001ff8 0x320000ffff0000ff

def z811 : W := mkw 0x5f001aa8122804c1 0x02f800d540914026 0x7f801ff81f381fe7 0x3bfc00ffc0f9c0ff

def z812 : W := mkw 0x00e6e00001124000 0x1007370000089200 0xa7ffe00003ffe005 0xcd3fff00001fff00

def z813 : W := mkw 0xbfeee0001fb6c304 0x9dff770000fdb618 0xbfffe0001fffe707 0xcdffff0000ffff38

def z814 : W := mkw 0x60111fff60493feb 0x230088fffb0249ff 0x40001fffe0001ff8 0x320000ffff0000ff

def z815 : W := mkw 0x7f441ae81ae816c3 0x2bfa20d740d740b6 0x7f801ff81ff81fe7 0xbbfc00ffc0ffc0ff

def z816 : W := mkw 0x7f001ae81ae816c1 0x03f800d740d740b6 0x5d801ff81f381fe3 0x32ec00ffc0f9c0ff

def z817 : W := mkw 0xaba268f868f8f249 0x955d1347c347c792 0x038060f8e0f8e008 0x801c0307c707c700

def z818 : W := mkw 0x9eeee0001f96c000 0x0cf7770000fcb600 0xbfffe0001fffe007 0xcdffff0000ffff00

def z819 : W := mkw 0x804c80001fb6c000 0x8c02640000fdb600 0xa07f80001fffe007 0xc503fc0000ffff00

def z820 : W := mkw 0x5ff77fb6c0000582 0x72ffbbfdb600002c 0xdfffffffe0000718 0x0effffffff000038

def z821 : W := mkw 0x9feee0001fb6c000 0x9cff770000fdb600 0x3dff80001fffe007 0xc1effc0000ffff00

def z822 : W := mkw 0xaba268f8e8d8f24c 0x555d1347c746c792 0x038060f8e0f8e008 0x801c0307c707c700

def z823 : W := mkw 0x545d970717070da2 0x2aa2ecb838b8386d 0xfe7fffc7ff071fff 0x7ff3fffe3ff838ff

def z824 : W := mkw 0x40088049374f3dea 0x0a00440249ba79ef 0x200000001f071fe7 0x7100000000f838ff

def z825 : W := mkw 0x9ff77fb6c8808000 0x74ffbbfdb6440400 0xdfffffffe0c0e018 0x8effffffff060700

def z826 : W := mkw 0x545c960417060582 0x2aa2e4b020b8302c 0xfc7f9f001f071fe7 0x7fe3fcf800f838ff

def z827 : W := mkw 0xaa384ccdaccdbb44 0x0551c2666d666dda 0xfa787cc7ffffffff 0xffd3c3e63fffffff

def z828 : W := mkw 0xd45d97071717cda2 0xaea2ecb838b8be6d 0xfc7f9f071f07fff7 0x7fe3fcf838f83fff

def z829 : W := mkw 0x544d930317070ca0 0x0aa26c9818b83865 0xfc7f9f071f071ff7 0x7fe3fcf838f838ff

def z830 : W := mkw 0x15d73fb6c0000000 0x70aeb9fdb6000000 0xddff9fffe0000018 0x0eeffcffff000000

def z831 : W := mkw 0x9feee8a09fb6c000 0xdcff774504fdb600 0xbfffe0001fffe007 0xcdffff0000ffff00

def z832 : W := mkw 0x55c7b33a533a44eb 0x2aae3d99d299d227 0x05878338033800e1 0x102c3c19c019c007

def z833 : W := mkw 0x0ab37fb6c0000000 0x60559bfdb6000000 0xdfffffffe0000018 0x0effffffff000000

def z834 : W := mkw 0x545d170716050d80 0x22a2e8b838b0286c 0xfc7f9f071f071ff7 0x7fe3fcf838f838ff

def z835 : W := mkw 0x9f6cc0001fb6c000 0x9cfb660000fdb600 0xbc7f80001fffe007 0xcde3fc0000ffff00

def z836 : W := mkw 0x1ff76516c0000000 0x70ffbb28b6000000 0xdfffe3ffe0000018 0x0effff1fff000000

def z837 : W := mkw 0x0011055fe0493868 0x6000882aff0249c3 0x400003ffe00018f8 0x3200001fff0000c7

def z838 : W := mkw 0x0011055f6049396a 0x2000882afb0249cb 0x400003ffe00018f8 0x3200001fff0000c7

def z839 : W := mkw 0x7f001ae8bae836c5 0x03f800d745d741b6 0x7f801ff8fff81fef 0xbbfc00ffc7ffc0ff

def z840 : W := mkw 0xaa384ccdaccdbb6c 0x0551c2666d666ddb 0xfa787cc7fcc7fffe 0xffd3c3e63fe63fff

def z841 : W := mkw 0x1f755fb6c0000000 0x70fbaafdb6000000 0xdc7f9fffe0000018 0x0ee3fcffff000000

def z842 : W := mkw 0xa00880493ffffb6c 0x8d00440249ffffdb 0x200000001fffffe7 0xf100000000ffffff

def z843 : W := mkw 0x94cea0001fb6c000 0x8ca6750000fdb600 0xbfffe0001fffe007 0xcdffff0000ffff00

def z844 : W := mkw 0x0083215b60493840 0x0004190adb0249c2 0xe787e3ffe3fff8fd 0xff3c3f1fff1fffc7

def z845 : W := mkw 0x80199fb6dfb6c000 0xec00ccfdb6fdb600 0x60001fffffffe01f 0xc30000ffffffff00

def z846 : W := mkw 0x1ff77fb6c0000000 0x70ffbbfdb6000000 0x9bfffcffe0000018 0x04dfffe7ff000000

def z847 : W := mkw 0x1fe769b2c0000000 0x50ff3b4d96000000 0xdfffe3ffe0000018 0x0effff1fff000000

def z848 : W := mkw 0xdf7c5ea49ea48582 0xfefbe2f524f5242c 0x18781c001c000702 0x00c3c0e000e00038

def z849 : W := mkw 0x0093251640000000 0x00049928b2000000 0xdfffffffe0000018 0x0effffffff000000

def z850 : W := mkw 0x1fe6e00013324000 0x98ff370000999200 0xbfffe00003ffe005 0xcdffff00001fff00

def z851 : W := mkw 0x80eee0000516c000 0x9c0777000028b600 0xa07fe00003ffe005 0xc503ff00001fff00

def z852 : W := mkw 0x15cea00017364000 0x98ae750000b9b200 0xbfffe0001fffe007 0xcdffff0000ffff00

def z853 : W := mkw 0x1feee00017164000 0x18ff770000b8b200 0xbfffe0001fffe007 0xcdffff0000ffff00

def z854 : W := mkw 0x7f205ae89ae816c1 0x03f902d744d740b6 0x7f807ff8fff81fef 0xbbfc03ffc7ffc0ff

def z855 : W := mkw 0x14f77fb6c0000000 0x70a7bbfdb6000000 0xdc7fffffe0000018 0x0ee3ffffff000000

def z856 : W := mkw 0x1ff67ea480000000 0x10ffb3f524000000 0xdfffffffe0000018 0x0effffffff000000

def z857 : W := mkw 0x80ffe517e517e92c 0x7407ff28bf28bf49 0x807fe007e007e018 0x4403ff003f003f00

def z858 : W := mkw 0xab384ce5ace5bb05 0x0559c2672d672dd8 0xfa787cc7fcc7ff1e 0xefd3c3e63fe63ff8

def z859 : W := mkw 0x7ff77fb6daa00681 0x73ffbbfdb6d50034 0xffffffffff001fff 0x3ffffffffff800ff

def z860 : W := mkw 0xff205ae81ae896c1 0x07f902d740d744b6 0x7f807ff81ff8ffe7 0xbbfc03ffc0ffc7ff

def z861 : W := mkw 0xaa384cc5acc5bb04 0x0551c2662d662dd8 0x9a787cc7fcc7e71a 0xc4d3c3e63fe63f38

def z862 : W := mkw 0xdfeef2001fb6c482 0xbeff779000fdb624 0xbfffe0001fffe007 0xcdffff0000ffff00

def z863 : W := mkw 0x555d972717070da2 0x2aaaecb938b8386d 0xfdff9f3f1f071ff7 0x7feffcf9f8f838ff

def z864 : W := mkw 0x3ff77fb6c8800200 0x71ffbbfdb6440010 0xdffffffffc00071a 0x0effffffffe00038

def z865 : W := mkw 0xdfeef2201fb6c481 0x9eff779100fdb624 0xbfffe0001fffe007 0xcdffff0000ffff00

def z866 : W := mkw 0x8a384405ac85a904 0x0451c2202d642d48 0xfa787c07fcc7ff1e 0xefd3c3e03fe63ff8

def z867 : W := mkw 0x55c7b33a531a44ea 0x7aae3d99d298d227 0x05878338033800e1 0x102c3c19c019c007

def z868 : W := mkw 0x9feee0000db6c000 0x9cff7700006db600 0x9fffe00000ffe000 0xccffff000007ff00

def z869 : W := mkw 0xe00880493fffffc5 0x8f00440249fffffe 0x200000001fffffe7 0xf100000000ffffff

def z870 : W := mkw 0x7f001ae81ae816c1 0x03f800d740d740b6 0x3d801f381ff81fe7 0xb1ec00f9c0ffc0ff

def z871 : W := mkw 0x0bf76db6c0000000 0x705fbb6db6000000 0xdbfffcffe0000018 0x0edfffe7ff000000

def z872 : W := mkw 0x545d970737072da2 0x2aa2ecb839b8396d 0xfc7fff07ff07ffff 0x7fe3fff83ff83fff

def z873 : W := mkw 0x8aeee0001fb6c000 0x9c57770000fdb600 0xba7fe0001fffe007 0xcdd3ff0000ffff00

def z874 : W := mkw 0x0083a15b615b7868 0x00041d0adb0adbc3 0x8787e3ffe3ffe0f9 0xd43c3f1fff1fff07

def z875 : W := mkw 0xe00880493fefbfe7 0x0f00440249ff7dff 0x200000001fffffe7 0xf100000000ffffff

def z876 : W := mkw 0x9e6cc0001fb6c000 0x8cf3660000fdb600 0xbe7fe0001fffe007 0xcdf3ff0000ffff00

def z877 : W := mkw 0x00cea00005164000 0x080675000028b200 0xa7ffe00003ffe005 0xcd3fff00001fff00

def z878 : W := mkw 0xa01804452cc5bb04 0x0500c02229662dd8 0xfa787cc7fcc7ff1e 0xefd3c3e63fe63ff8

def z879 : W := mkw 0x7e001ac81ac816c0 0x03f000d640d640b6 0x7f801ff81ff81fe7 0xbbfc00ffc0ffc0ff

def z880 : W := mkw 0x7f001ae83ae836c1 0x03f800d741d741b6 0x7f807ff8fff8ffef 0xbbfc03ffc7ffc7ff

def z881 : W := mkw 0x545d970737176daa 0x2aa2ecb839b8bb6d 0xfc7f9f071f07fff7 0x7fe3fcf838f83fff

def z882 : W := mkw 0x0011055fe049396c 0x0000882aff0249cb 0x400003ffe00018f8 0x3200001fff0000c7

def z883 : W := mkw 0x5455970713030ca0 0x22a2acb838981865 0xfc7f9f071f071ff7 0x7fe3fcf838f838ff

def z884 : W := mkw 0x60001ae81ae816c1 0x030000d740d740b6 0x67801ff81ff81fe7 0xbb3c00ffc0ffc0ff

def z885 : W := mkw 0x5444120012000480 0x02a2209000900024 0xfc7f9f001f001fe7 0x3fe3fcf800f800ff

def z886 : W := mkw 0x600880493fff7feb 0x0b00440249fffbff 0x200000001fffffe7 0xf100000000ffffff

def z887 : W := mkw 0x1ff77fb6c0104000 0x70ffbbfdb6008200 0xdfffffffe0f8e018 0x8effffffff07c700

def z888 : W := mkw 0x9feee0001fb6c000 0x9cff770000fdb600 0xffffe3f81fffe007 0xcfffff1fc0ffff00

def z889 : W := mkw 0x9f6cc0001fa68000 0x0cfb660000fd3400 0xbfffe0001fffe007 0xcdffff0000ffff00

def z890 : W := mkw 0xaa384ccdacedbb45 0x0551c2666d676dda 0xfa787cc7fcffff1e 0xefd3c3e63fe7fff8

def z891 : W := mkw 0x545d970717174da2 0x2aa2ecb838b8ba6d 0xfc7f9f071ffffff7 0xffe3fcf838ffffff

def z892 : W := mkw 0x5f0012481ae814c0 0x02f8009240d740a6 0x7f801ff81ff81fe7 0xbbfc00ffc0ffc0ff

def z893 : W := mkw 0xaa384cc48cc49200 0x0551c26624662490 0xfa787cc7fcc7ff1e 0xefd3c3e63fe63ff8

def z894 : W := mkw 0x1ff77fb6d2200000 0x70ffbbfdb6910000 0xdfffffffe3380019 0x0effffffff19c000

def z895 : W := mkw 0x8a384c858c858900 0x0451c2642c642c48 0xfa787cc7fcc7ff1e 0xefd3c3e63fe63ff8

def z896 : W := mkw 0x8aaae0001fb6c000 0x8c55570000fdb600 0xbfffe0001fffe007 0xcdffff0000ffff00

def z897 : W := mkw 0xff7c5ea49ea48681 0xfffbe2f524f52434 0x18781c001c000702 0x00c3c0e000e00038

def z898 : W := mkw 0x2ba268e808e81241 0x115d134740474092 0x038060f800f80000 0x801c0307c007c000

def z899 : W := mkw 0x005d850705070922 0x2802ec2838283849 0xfc7f9f071f071ff7 0x7fe3fcf838f838ff

def z900 : W := mkw 0x8beee0001fb6c000 0x9c5f770000fdb600 0xa3ffe0001fffe007 0xc51fff0000ffff00

def z901 : W := mkw 0x7ff77fb6daa00681 0x73ffbbfdb6d50034 0xfffffffffff8071f 0x8fffffffffffc038

def z902 : W := mkw 0x750012681ae816c1 0x03a8009340d740b6 0x7d801f381ff81fe7 0xbbec00f9c0ffc0ff

def z903 : W := mkw 0x4019970705070da2 0x2200ccb83828386d 0xfc7f9f071f071ff7 0x7fe3fcf838f838ff

def z904 : W := mkw 0x15f77fb6c0000000 0x70afbbfdb6000000 0xc5ffffffe0000018 0x062fffffff000000

def z905 : W := mkw 0x545d170616040582 0x2aa2e8b830b0202c 0xfc7f9f071f001ff7 0x3fe3fcf838f800ff

def z906 : W := mkw 0xaa384cc5acc5bb04 0x0551c2662d662dd8 0xfe787fc7ffc7ffff 0xfff3c3fe3ffe3fff

def z907 : W := mkw 0x15d7373640000000 0x70aeb9b9b2000000 0xdfffffffe0000018 0x0effffffff000000

def z908 : W := mkw 0x7f441ae81ae816c1 0x9bfa20d740d740b6 0x7f801ff81ff81fe7 0xbbfc00ffc0ffc0ff

def z909 : W := mkw 0x9feee0105fb6c000 0x9cff770082fdb600 0xbfffe0f8ffffe00f 0xcdffff07c7ffff00

def z910 : W := mkw 0x6b001ae81ae816c1 0x035800d740d740b6 0x63801ff81ff81fe7 0xb31c00ffc0ffc0ff

def z911 : W := mkw 0x1fd73fb640000000 0x20feb9fdb2000000 0xdfffffffe0000018 0x0effffffff000000

def z912 : W := mkw 0xaa384c85ac85ab04 0x0551c2642d642d58 0xda787cc7fc07e71a 0x4ed3c3e63fe03f38

def z913 : W := mkw 0x0083a15b615b7868 0x00041d0adb0adbc3 0xff87ffffffffffff 0xfffc3fffffffffff

def z914 : W := mkw 0x7ff77fb6c0000681 0x73ffbbfdb6000034 0xdfffffffe0000718 0x0effffffff000038

def z915 : W := mkw 0xdfeef2001fb6c480 0x9eff779000fdb624 0xbffffc001fffe707 0xcdffffe000ffff38

def z916 : W := mkw 0x94eee0001fb6c000 0x9ca7770000fdb600 0xbc7fe0001fffe007 0xcde3ff0000ffff00

def z917 : W := mkw 0x544d9302170604a2 0x2aa26c9810b83025 0xfc7f9f001f071fe7 0x7fe3fcf800f838ff

def z918 : W := mkw 0xab384ce5acc5bb04 0x0559c2672d662dd8 0xfbf87cfffcc7ff1e 0xefdfc3e7ffe63ff8

def z919 : W := mkw 0x75001ae81ae816c1 0x03a800d740d740b6 0x65801ff81ff81fe7 0xb32c00ffc0ffc0ff

def z920 : W := mkw 0x95eee0001736c000 0x9caf770000b9b600 0xa7ffe00003ffe005 0xcd3fff00001fff00

def z921 : W := mkw 0xaa2848c12cc5ba00 0x0551424609662dd0 0xfa787cc7fcc7ff1e 0xefd3c3e63fe63ff8

def z922 : W := mkw 0x00d7251640000000 0x2006b928b2000000 0xc7ffe3ffe0000018 0x0e3fff1fff000000

def z923 : W := mkw 0x9feee0001fb6c000 0x9cff770000fdb600 0xffffe0c7ffffe01f 0xcfffff063fffff00

def z924 : W := mkw 0x40111fffe0493dea 0x620088ffff0249ef 0x40001fffe0001ff8 0x320000ffff0000ff

def z925 : W := mkw 0x55c7b33a533a44e9 0x9aae3d99d299d227 0x05878338033800e1 0x102c3c19c019c007

def z926 : W := mkw 0x3ff77fb6c8a00201 0x71ffbbfdb6450010 0xdfffffffe0000018 0x0effffffff000000

def z927 : W := mkw 0x1ff7771640000000 0x30ffbbb8b2000000 0xdfffffffe0000018 0x0effffffff000000

def z928 : W := mkw 0xaa384cc5acc5bb04 0x0551c2662d662dd8 0xfff87cc7ffffff1f 0xefffc3e63ffffff8

def z929 : W := mkw 0x7f83bbb37bb36ea9 0x03fc1ddd9bdd9b75 0x9807fc07fc07e71a 0x44c03fe03fe03f38

def z930 : W := mkw 0x5ff77fb6d2200481 0x72ffbbfdb6910024 0xdfffffffe0000018 0x0effffffff000000

def z931 : W := mkw 0x60111fffe0493ee9 0x630088ffff0249f7 0x40001fffe0001ff8 0x320000ffff0000ff

def z932 : W := mkw 0x0011175f60493868 0x200088bafb0249c3 0x40001fffe00018f8 0x320000ffff0000c7

def z933 : W := mkw 0x00f77fb6c0000000 0x7007bbfdb6000000 0xc7ffffffe0000018 0x0e3fffffff000000

def z934 : W := mkw 0x55c7b332533244a2 0xfaae3d9992999225 0x05878338033800e1 0x102c3c19c019c007

def z935 : W := mkw 0x1ff76db6c0000000 0x70ffbb6db6000000 0x9fffe0ffe0000018 0x0cffff07ff000000

def z936 : W := mkw 0x9feee0001fb6c000 0x9cff770000fdb600 0xb87fe0001fffe007 0xc5c3ff0000ffff00

def z937 : W := mkw 0x544c920117070da2 0x0aa2649008b8386d 0xfc7f9f001f071fe7 0x7fe3fcf800f838ff

def z938 : W := mkw 0x800880492ddff868 0x04004402496effc3 0x200000001ffff8e7 0xf100000000ffffc7

def z939 : W := mkw 0x3f001ae808c81240 0x01f800d740464092 0x7f801ff81ff81fe7 0xbbfc00ffc0ffc0ff

def z940 : W := mkw 0x740012481ae816c1 0x03a0009240d740b6 0x7f801ff81ff81fe7 0xbbfc00ffc0ffc0ff

def z941 : W := mkw 0x14f77716c0000000 0x70a7bbb8b6000000 0xdfffffffe0000018 0x0effffffff000000

def z942 : W := mkw 0x145d970705070920 0x20a2ecb838283849 0xfc7f9f071f071ff7 0x7fe3fcf838f838ff

def z943 : W := mkw 0xc00880493ffffdea 0x8e00440249ffffef 0x200000001fffffe7 0xf100000000ffffff

def z944 : W := mkw 0x545d9706170605a2 0x2aa2ecb830b8302d 0x7c7f9f001f001fe7 0x3be3fcf800f800ff

def z945 : W := mkw 0x1f755fa680000000 0x20fbaafd34000000 0xdfffffffe0000018 0x0effffffff000000

def z946 : W := mkw 0x9feef2201fb6c000 0xfcff779100fdb600 0xbfffe0001fffe007 0xcdffff0000ffff00

def z947 : W := mkw 0x1ef77f96c0000000 0x20f7bbfcb6000000 0xdfffffffe0000018 0x0effffffff000000

def z948 : W := mkw 0x9feee0305fb6c000 0xdcff770182fdb600 0xbfffe0381fffe007 0xcdffff01c0ffff00

def z949 : W := mkw 0x9ff77fb6dab0c000 0xf4ffbbfdb6d58600 0xfffffffffff8e01f 0x8fffffffffffc700

def z950 : W := mkw 0x1fe77bb240000000 0x10ff3bdd92000000 0xdfffffffe0000018 0x0effffffff000000

def z951 : W := mkw 0x00088049255f796a 0x08004402492afbcb 0x2000000003fff8e5 0xf1000000001fffc7

def z952 : W := mkw 0xff7c5ea49ea48785 0x9ffbe2f524f5243c 0x18781c001c000702 0x00c3c0e000e00038

def z953 : W := mkw 0x9feee0000d96c000 0x14ff7700006cb600 0xbfffe0001fffe007 0xcdffff0000ffff00

def z954 : W := mkw 0x9feefaa01fb6c000 0x9cff77d500fdb600 0xbffffc001fffe007 0xcdffffe000ffff00

def z955 : W := mkw 0xff205ae81ae896c1 0x97f902d740d744b6 0x7f801ff81ff81fe7 0xbbfc00ffc0ffc0ff

def z956 : W := mkw 0xaa384ccdaccdbb44 0x0551c2666d666dda 0xfbf87cfffcffff1e 0xefdfc3e7ffe7fff8

def z957 : W := mkw 0x0aa3611240000000 0x00551b0892000000 0xdfffe3ffe0000018 0x0effff1fff000000

def z958 : W := mkw 0x545d970717070da2 0x2aa2ecb838b8386d 0x5c7f9f071f001ff3 0x32e3fcf838f800ff

def z959 : W := mkw 0xaa384c848c848304 0x0551c26424642418 0xfa787cc7fcc7e71e 0xcfd3c3e63fe63f38

def z960 : W := mkw 0x5f001ae8124814c0 0x02f800d7409240a6 0x7f801ff81ff81fe7 0xbbfc00ffc0ffc0ff

def z961 : W := mkw 0xdfeee0001fb6c582 0x9eff770000fdb62c 0xbfffe0001fffe707 0xcdffff0000ffff38

def z962 : W := mkw 0x144c800017164000 0x08a2640000b8b200 0xbc7f80001fffe007 0xcde3fc0000ffff00

def z963 : W := mkw 0x00f76516c0000000 0x7007bb28b6000000 0x83ffe0ffe0000018 0x041fff07ff000000

def z964 : W := mkw 0xa0384445acc5bb04 0x0501c2222d662dd8 0xf8787c07fcc7ff1e 0xefc3c3e03fe63ff8

def z965 : W := mkw 0x5ff77fb6d2000480 0x72ffbbfdb6900024 0xdfffffffe30000f9 0x1effffffff180007

def z966 : W := mkw 0xffeefaa01fb6c681 0x9fff77d500fdb634 0xfffffff81fffe707 0xcfffffffc0ffff38

def z967 : W := mkw 0x9ff77fb6c8a08000 0xf4ffbbfdb6450400 0xdfffffffe0000018 0x0effffffff000000

def z968 : W := mkw 0x0af76d96c0000000 0x7057bb6cb6000000 0xdfffffffe0000018 0x0effffffff000000

def z969 : W := mkw 0x54559706130204a2 0x2aa2acb830981025 0xfc7f9f071f001ff7 0x3fe3fcf838f800ff

def z970 : W := mkw 0x7f001ae81ae816c1 0x03f800d740d740b6 0xff807ffffff81fff 0xbffc03ffffffc0ff

def z971 : W := mkw 0xffeefaa01fb6c681 0x9fff77d500fdb634 0xffffff001fffffe7 0xfffffff800ffffff

def z972 : W := mkw 0x2b0008e808e81241 0x0158004740474092 0x7f801ff81ff81fe7 0xbbfc00ffc0ffc0ff

def z973 : W := mkw 0x60111fdfe0493fee 0x230088feff0249ff 0x40001fffe0001ff8 0x320000ffff0000ff

def z974 : W := mkw 0xab384cc5ace5bb04 0x9559c2662d672dd8 0xfa787cc7fcc7ff1e 0xefd3c3e63fe63ff8

def z975 : W := mkw 0x545d970717070da2 0x2aa2ecb838b8386d 0xb87f9c071f071ff7 0x75c3fce038f838ff

def z976 : W := mkw 0x80eee0001fb6c000 0x9c07770000fdb600 0xa7ffe0001fffe007 0xcd3fff0000ffff00

def z977 : W := mkw 0x4011174f20493dea 0x220088ba790249ef 0x40001f0700001ff0 0x320000f8380000ff

def z978 : W := mkw 0x545d9707b7072da6 0x2aa2ecb83db8396d 0xfc7f9f07ff071fff 0x7fe3fcf83ff838ff

def z979 : W := mkw 0x60111fffe0493fc5 0x630088ffff0249fe 0x40001fffe0001ff8 0x320000ffff0000ff

def z980 : W := mkw 0x545c960517070da2 0x2aa2e4b028b8386d 0xbc7f9c001f071fe7 0x7de3fce000f838ff

def z981 : W := mkw 0x8a3844452cc5b900 0x0451c22229662dc8 0xfa787cc7fcc7ff1e 0xefd3c3e63fe63ff8

def z982 : W := mkw 0xaa384c85ac85ab04 0x0551c2642d642d58 0xf8787c07fc07ff1e 0x6fc3c3e03fe03ff8

def z983 : W := mkw 0x1ff77fb6d2200000 0xf8ffbbfdb6910000 0xdfffffffe0000018 0x0effffffff000000

def z984 : W := mkw 0x545d970717070da2 0x2aa2ecb838b8386d 0x3c7f9f001f071fe7 0x71e3fcf800f838ff

def z985 : W := mkw 0x545d970717070da2 0x2aa2ecb838b8386d 0xd87f9f071c071ff2 0x76c3fcf838e038ff

def z986 : W := mkw 0xe00880493ffffee9 0x8f00440249fffff7 0x200000001fffffe7 0xf100000000ffffff

def z987 : W := mkw 0x8a384c85a405a904 0x0451c2642d202d48 0xfa787cc7fc07ff1e 0x6fd3c3e63fe03ff8

def z988 : W := mkw 0x60111fefa0493fe7 0x230088ff7d0249ff 0x40001fffe0001ff8 0x320000ffff0000ff

def z989 : W := mkw 0x2083a15b615b7b6c 0x01041d0adb0adbdb 0xe787e3ffe3fffffd 0xff3c3f1fff1fffff

def z990 : W := mkw 0x0082a049215b7840 0x00041502490adbc2 0xe787e3ffe3fff8fd 0xff3c3f1fff1fffc7

def z991 : W := mkw 0x1ff77fb6c0000000 0x70ffbbfdb6000000 0x5dff9fffe0000018 0x02effcffff000000

def z992 : W := mkw 0x7f441ae81ae816c1 0x03fa20d740d740b6 0xffff9ff81ff81fe7 0xbffffcffc0ffc0ff

def z993 : W := mkw 0x5455170712010da2 0x22a2a8b83890086d 0xfc7f9f071f001ff7 0x3fe3fcf838f800ff

def z994 : W := mkw 0xdfeefaa01fb6c480 0x9eff77d500fdb624 0xfffffff81fffffe7 0xffffffffc0ffffff

def z995 : W := mkw 0x9feee0001fb6c000 0x9cff770000fdb600 0x87ffe00003ffe001 0xc43fff00001fff00

def z996 : W := mkw 0x1f551fb6c0000000 0x60faa8fdb6000000 0xdfff9fffe0000018 0x0efffcffff000000

def z997 : W := mkw 0xbfeee8809fb6c204 0x9dff774404fdb610 0xbfffe0001fffe007 0xcdffff0000ffff00

def z998 : W := mkw 0xa0384cc5a445bb04 0x0501c2662d222dd8 0xf8787cc7fc07ff1e 0x6fc3c3e63fe03ff8

def z999 : W := mkw 0x545d970717070da2 0x2aa2ecb838b8386d 0xffff9f071fff1ff7 0xfffffcf838fff8ff

def z1000 : W := mkw 0x545d9717d7070da2 0x6aa2ecb8beb8386d 0xfc7f9f07ff071fff 0x7fe3fcf83ff838ff

def z1001 : W := mkw 0x5ff77fb6d2000480 0x72ffbbfdb6900024 0xdffffffffc00071a 0x0effffffffe00038

def z1002 : W := mkw 0x545d970717374da2 0xaaa2ecb838b9ba6d 0xfc7f9f071f3f1ff7 0x7fe3fcf838f9f8ff

def z1003 : W := mkw 0xaba268f8e8f8f24d 0x055d1347c747c792 0x038060f8e0f8e008 0x801c0307c707c700

def z1004 : W := mkw 0x80384445a445b904 0x0401c2222d222dc8 0xfa787cc7fcc7ff1e 0xefd3c3e63fe63ff8

def z1005 : W := mkw 0x1fb37fb6c0000000 0x00fd9bfdb6000000 0xdfffffffe0000018 0x0effffffff000000

def z1006 : W := mkw 0x1fe7733240000000 0x70ff3b9992000000 0xdfffe3ffe0000018 0x0effff1fff000000

def z1007 : W := mkw 0xffeee0001fb6c681 0x9fff770000fdb634 0xbfffe0001fffe707 0xcdffff0000ffff38

def z1008 : W := mkw 0x20111fffe0493b6c 0x610088ffff0249db 0x40001fffe0001ff8 0x320000ffff0000ff

def z1009 : W := mkw 0x0001814b214b3860 0x00000c0a590a59c3 0xe787e3ffe3fff8fd 0xff3c3f1fff1fffc7

def z1010 : W := mkw 0xe00880493fdfffee 0x0f00440249feffff 0x200000001fffffe7 0xf100000000ffffff

def z1011 : W := mkw 0x9fee60000cb4c000 0x94ff73000065a600 0xbfffe0001cffe006 0xcdffff0000e7ff00

def z1012 : W := mkw 0x94eee0001716c000 0x9ca7770000b8b600 0xbfffe0001fffe007 0xcdffff0000ffff00

def z1013 : W := mkw 0x1ff77fb6c8800000 0x70ffbbfdb6440000 0xfffffffffcc0001e 0x8fffffffffe60000

def z1014 : W := mkw 0x74001ae8124816c1 0x03a000d7409240b6 0x7f801ff81ff81fe7 0xbbfc00ffc0ffc0ff

def z1015 : W := mkw 0x6a001ae808c816c1 0x035000d7404640b6 0x7f801ff81ff81fe7 0xbbfc00ffc0ffc0ff

def z1016 : W := mkw 0xab384cc5ace5bb04 0x0559c2662d672dd8 0xfbf87cc7fcffff1e 0xefdfc3e63fe7fff8

def z1017 : W := mkw 0x5ff77fb6c00004a2 0x72ffbbfdb6000025 0xdfffffffe00000f8 0x1effffffff000007

def z1018 : W := mkw 0x9f4c80001fb6c000 0x8cfa640000fdb600 0xbfff80001fffe007 0xcdfffc0000ffff00

def z1019 : W := mkw 0x75001ae8126816c1 0x03a800d7409340b6 0x7d801ff81f381fe7 0x3bec00ffc0f9c0ff

def z1020 : W := mkw 0x545d970717070da2 0x2aa2ecb838b8386d 0xffff9fff1f071ff7 0x7ffffcfff8f838ff

def z1021 : W := mkw 0x7f441ae81ae816c1 0x73fa20d740d740b6 0x7f801ff81ff81fe7 0xbbfc00ffc0ffc0ff

def z1022 : W := mkw 0x80ffe517e517e92e 0x2c07ff28bf28bf49 0x807fe007e007e018 0x4403ff003f003f00

def z1023 : W := mkw 0xaba268d8e8f8f24c 0x955d1346c747c792 0x038060f8e0f8e008 0x801c0307c707c700

def z1024 : W := mkw 0x00b36516c0000000 0x00059b28b6000000 0xc7ffe3ffe0000018 0x0e3fff1fff000000

def z1025 : W := mkw 0x0bb36db6c0000000 0x505d9b6db6000000 0xdfffffffe0000018 0x0effffffff000000

def z1026 : W := mkw 0x545d970717070da2 0x2aa2ecb838b8386d 0xfe7fff071fc7fff7 0xfff3fff838fe3fff

def z1027 : W := mkw 0x3f0008c81ae81240 0x01f8004640d74092 0x7f801ff81ff81fe7 0xbbfc00ffc0ffc0ff

def z1028 : W := mkw 0x14d73fb6c0000000 0x60a6b9fdb6000000 0xdfffffffe0000018 0x0effffffff000000

def z1029 : W := mkw 0x55001268126814c1 0x02a80093409340a6 0x7f801ff81ff81fe7 0xbbfc00ffc0ffc0ff

def z1030 : W := mkw 0x8beee0000db6c000 0x9c5f7700006db600 0xa7ffe00003ffe005 0xcd3fff00001fff00

def z1031 : W := mkw 0x1ff77fb6d2000000 0x70ffbbfdb6900000 0xffffffffff00001f 0x0ffffffffff80000

def z1032 : W := mkw 0x1ff66cb4c0000000 0x50ffb365a6000000 0xdffffcffe0000018 0x0effffe7ff000000

def z1033 : W := mkw 0xaa384ccdaccdbb44 0x0551c2666d666dda 0xfa787ffffcc7fffe 0xffd3c3ffffe63fff

def z1034 : W := mkw 0x80088049255ff96c 0x04004402492affcb 0x2000000003fff8e5 0xf1000000001fffc7

def z1035 : W := mkw 0xbff77fb6c8808204 0x75ffbbfdb6440410 0xdfffffffe0000018 0x0effffffff000000

def z1036 : W := mkw 0x20180cc5a4453b04 0x0100c0662d2229d8 0xfa787cc7fcc7ff1e 0xefd3c3e63fe63ff8

def z1037 : W := mkw 0x80eee0000516c000 0x9c0777000028b600 0x83ffe00000ffe000 0xc41fff000007ff00

def z1038 : W := mkw 0x1e755fb6c0000000 0x60f3aafdb6000000 0xde7fffffe0000018 0x0ef3ffffff000000

def z1039 : W := mkw 0x145d850717070920 0x08a2ec2838b83849 0xfc7f9f071f071ff7 0x7fe3fcf838f838ff

def z1040 : W := mkw 0x2ba268f8e8f87249 0x515d1347c747c392 0x038060f8e0f8e008 0x801c0307c707c700

def z1041 : W := mkw 0x9feee0001fb6c000 0x9cff770000fdb600 0xffffe3001ffff8e7 0xffffff1800ffffc7

def z1042 : W := mkw 0x1ff77fb6c0000000 0x70ffbbfdb6000000 0xd87fffffe0000018 0x06c3ffffff000000

def z1043 : W := mkw 0x1455171640000000 0x20a2a8b8b2000000 0xdc7f9fffe0000018 0x0ee3fcffff000000

def z1044 : W := mkw 0xaa384cc5acc5bb04 0x0551c2662d662dd8 0xb8787c07fcc7ff1e 0xe5c3c3e03fe63ff8

def z1045 : W := mkw 0x1fe6e0001bb24000 0x10ff370000dd9200 0xbfffe0001fffe007 0xcdffff0000ffff00

def z1046 : W := mkw 0x5f001aa01aa00480 0x02f800d500d50024 0x7f801ff81ff81fe7 0xbbfc00ffc0ffc0ff

def z1047 : W := mkw 0x80eee0000db6c000 0x9c077700006db600 0x807fe00000ffe000 0xc403ff000007ff00

def z1048 : W := mkw 0xdfeee0001fb6c480 0x9eff770000fdb624 0xbfffe0001fffffe7 0xfdffff0000ffffff

def z1049 : W := mkw 0xaa384cc5acc5bb04 0x0551c2662d662dd8 0xfff87ffffcc7ff1e 0xefffc3ffffe63ff8

def z1050 : W := mkw 0x55c7b33a533a44e9 0x72ae3d99d299d227 0x05878338033800e1 0x102c3c19c019c007

def z1051 : W := mkw 0xab384ce5acc5bb04 0x5559c2672d662dd8 0xfa787cc7fcc7ff1e 0xefd3c3e63fe63ff8

def z1052 : W := mkw 0x9feef2201fb6c000 0x9cff779100fdb600 0xbfffe3381fffe007 0xcdffff19c0ffff00

def z1053 : W := mkw 0x95eee0001fb6c000 0x9caf770000fdb600 0xa5ffe0001fffe007 0xc52fff0000ffff00

def z1054 : W := mkw 0x80088049255ff868 0x8c004402492affc3 0x2000000003fff8e5 0xf1000000001fffc7

def z1055 : W := mkw 0x4019850717070da2 0x0a00cc2838b8386d 0xfc7f9f071f071ff7 0x7fe3fcf838f838ff

def z1056 : W := mkw 0x0083a15a415a5040 0x00041d0ad20ad282 0xe787e3ffe3fff8fd 0xff3c3f1fff1fffc7

def z1057 : W := mkw 0x00f76516c0000000 0x7007bb28b6000000 0xc07fe3ffe0000018 0x0603ff1fff000000

def z1058 : W := mkw 0x9feee010dfb6c000 0xdcff770086fdb600 0xbfffe000ffffe00f 0xcdffff0007ffff00

def z1059 : W := mkw 0x7f001aa81aa806c1 0x03f800d540d54036 0x7d801f381f381fe7 0x3bec00f9c0f9c0ff

def z1060 : W := mkw 0xff205ae89ae896c5 0x07f902d744d744b6 0x7f801ff81ff81fe7 0xbbfc00ffc0ffc0ff

def z1061 : W := mkw 0xaa384c85ac85ab04 0x0551c2642d642d58 0xba787c07fcc7e71e 0xcdd3c3e03fe63f38

def z1062 : W := mkw 0x3ff77fb6c0000304 0x71ffbbfdb6000018 0xdfffffffe0000718 0x0effffffff000038

def z1063 : W := mkw 0xaba268f8e8e8b245 0x555d1347c7474592 0x038060f8e0f8e008 0x801c0307c707c700

def z1064 : W := mkw 0x14c7211240000000 0x00a6390892000000 0xdfffe3ffe0000018 0x0effff1fff000000

def z1065 : W := mkw 0x95cea0001fb6c000 0x9cae750000fdb600 0xbdff80001fffe007 0xcdeffc0000ffff00

def z1066 : W := mkw 0x9feee8a01fb6c000 0x9cff774500fdb600 0xbfffe0f81fffe007 0xcdffff07c0ffff00

def z1067 : W := mkw 0x9feee0000516c000 0x9cff77000028b600 0xbfffe00003ffe005 0xcdffff00001fff00

def z1068 : W := mkw 0x9feee8809fb6c000 0x9cff774404fdb600 0xbfffe0c0ffffe00f 0xcdffff0607ffff00

def z1069 : W := mkw 0x2a180cc52cc53b00 0x0150c066296629d8 0xfa787cc7fcc7ff1e 0xefd3c3e63fe63ff8

def z1070 : W := mkw 0x00e7611240000000 0x10073b0892000000 0xc7ffe3ffe0000018 0x0e3fff1fff000000

def z1071 : W := mkw 0x0af77fb6c0000000 0x7057bbfdb6000000 0xda7fffffe0000018 0x0ed3ffffff000000

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkA : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z1,z2,z3,z4,z5,z6])],[(1,[z1,z7,z3,z4,z5,z6]),(0,[z8,z1,z2,z4,z5,z6,z9])],[(0,[z1,z2,z3,z4,z5,z10,z6]),(0,[z1,z11,z3,z4,z5,z12,z6]),(0,[z1,z2,z3,z4,z12,z6,z13]),(0,[z1,z2,z3,z4,z5,z14,z6]),(0,[z15,z1,z2,z3,z4,z5,z6]),(1,[z1,z2,z4,z5,z6,z16])],[(0,[z1,z2,z3,z4,z5,z17,z6]),(0,[z1,z2,z18,z3,z4,z5,z6]),(0,[z19,z1,z2,z3,z4,z20,z6]),(0,[z1,z11,z21,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z22,z5,z6])],[(0,[z1,z2,z3,z4,z23,z5,z6]),(0,[z1,z2,z3,z24,z4,z5,z6]),(0,[z1,z2,z3,z4,z25,z5,z6]),(0,[z1,z2,z26,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z27]),(0,[z1,z28,z2,z3,z4,z5,z6]),(0,[z1,z29,z2,z3,z4,z5,z6]),(1,[z1,z2,z3,z4,z30,z6]),(0,[z1,z2,z3,z31,z4,z5,z6])],[(0,[z1,z32,z2,z3,z4,z5,z6]),(0,[z33,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z34,z5,z6]),(0,[z1,z2,z3,z35,z4,z5,z6]),(0,[z1,z2,z36,z3,z4,z5,z6]),(0,[z1,z37,z2,z3,z38,z5,z6])],[(0,[z39,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z40,z5,z6]),(0,[z1,z2,z41,z3,z4,z5,z42]),(0,[z1,z2,z43,z3,z4,z5,z6])],[(0,[z44,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z45,z4,z5,z6]),(0,[z1,z2,z46,z3,z4,z47,z6]),(0,[z1,z48,z2,z3,z4,z5,z6]),(0,[z1,z49,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z50,z4,z5,z6])]],
   [[(0,[z51,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z3,z4,z5,z6]),(0,[z1,z52,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z53,z6]),(0,[z1,z2,z3,z4,z5,z54,z6]),(0,[z1,z2,z3,z4,z5,z6,z55]),(0,[z1,z2,z56,z3,z4,z5,z6])],[(0,[z1,z57,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z58])],[(0,[z59,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z60,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z61,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z62])],[(1,[z1,z63,z3,z4,z5,z6]),(0,[z1,z64,z3,z4,z65,z5,z6]),(0,[z1,z2,z3,z66,z4,z5,z6]),(0,[z1,z37,z67,z3,z4,z5,z6])],[(0,[z1,z68,z2,z3,z4,z5,z6]),(0,[z69,z1,z2,z70,z3,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z71]),(0,[z1,z72,z2,z73,z4,z5,z6]),(0,[z1,z74,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z75,z4,z5,z6]),(1,[z1,z3,z4,z5,z53,z6]),(0,[z1,z76,z2,z3,z4,z5,z6]),(0,[z1,z2,z36,z4,z77,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z78]),(0,[z1,z2,z73,z3,z79,z5,z6])]],
   [[(0,[z80,z1,z2,z3,z4,z5,z6]),(0,[z81,z1,z2,z3,z4,z5,z6])],[(0,[z82,z1,z57,z3,z4,z5,z6]),(0,[z1,z83,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z84,z4,z5,z6]),(0,[z1,z2,z3,z4,z77,z5,z6]),(0,[z1,z2,z3,z85,z4,z5,z6])],[(0,[z86,z1,z2,z3,z4,z87,z6]),(0,[z88,z1,z3,z4,z65,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z89]),(0,[z1,z90,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z91,z4,z5,z6])],[(0,[z1,z92,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z93,z5,z6]),(0,[z1,z2,z94,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z16])],[],[(0,[z1,z95,z2,z3,z4,z5,z96]),(0,[z1,z2,z3,z79,z4,z5,z97])],[(0,[z1,z2,z98,z3,z4,z5,z6]),(0,[z69,z1,z2,z3,z99,z5,z6]),(0,[z1,z2,z3,z4,z100,z5,z6])],[(0,[z101,z1,z2,z3,z4,z5,z6])]],
   [[(0,[z102,z69,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z103,z5,z6])],[(0,[z1,z2,z3,z4,z5,z104,z6]),(0,[z105,z1,z2,z3,z4,z5,z6]),(0,[z59,z106,z1,z2,z4,z5,z6]),(0,[z107,z1,z2,z3,z4,z5,z108]),(0,[z1,z109,z2,z3,z4,z5,z6]),(0,[z1,z21,z110,z3,z4,z5,z6]),(0,[z1,z111,z2,z3,z4,z5,z6])],[(0,[z82,z1,z3,z4,z47,z5,z6]),(0,[z112,z1,z3,z4,z5,z113,z6]),(1,[z1,z2,z3,z114,z5,z6])],[(1,[z1,z3,z4,z100,z5,z6]),(1,[z1,z2,z3,z4,z115,z5])],[(0,[z116,z1,z2,z3,z4,z5,z6]),(0,[z117,z1,z2,z3,z4,z5,z108]),(0,[z1,z2,z3,z118,z4,z5,z6]),(0,[z1,z2,z70,z3,z5,z6,z97])],[(0,[z119,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z120]),(0,[z1,z2,z3,z4,z5,z121,z6])],[(0,[z1,z2,z122,z3,z4,z5,z6]),(0,[z123,z1,z2,z3,z4,z5,z6]),(0,[z1,z124,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z125])],[(1,[z1,z2,z126,z3,z4,z6]),(0,[z1,z2,z3,z4,z127,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z128]),(0,[z1,z2,z3,z4,z129,z5,z6]),(0,[z1,z2,z3,z4,z5,z130,z6]),(0,[z1,z2,z131,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z132,z6,z13]),(0,[z1,z2,z3,z79,z4,z133,z5])]],
   [[(0,[z1,z2,z41,z4,z5,z134,z6]),(0,[z1,z135,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z136,z4,z5,z6]),(1,[z137,z2,z138,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z139]),(0,[z1,z140,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z141,z5,z6])],[(0,[z1,z2,z3,z142,z4,z5,z6]),(0,[z1,z2,z3,z143,z4,z5,z6]),(0,[z1,z2,z3,z144,z4,z5,z6]),(0,[z145,z1,z2,z3,z4,z5,z6]),(0,[z146,z1,z2,z3,z5,z6,z97]),(0,[z1,z2,z3,z4,z5,z147,z6]),(0,[z1,z2,z3,z148,z4,z5,z6]),(0,[z1,z149,z2,z3,z4,z5,z6])],[(0,[z150,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z151,z4,z5,z6]),(0,[z86,z1,z2,z152,z3,z4,z6]),(0,[z117,z2,z3,z4,z5,z6,z9]),(0,[z1,z72,z2,z3,z4,z47,z6]),(1,[z1,z2,z3,z4,z5,z153])],[(0,[z1,z2,z3,z4,z154,z5,z6]),(0,[z59,z1,z2,z136,z4,z5,z6]),(0,[z1,z2,z155,z4,z65,z5,z6]),(0,[z1,z2,z156,z3,z4,z5,z6]),(0,[z157,z1,z2,z3,z4,z5,z6]),(0,[z1,z95,z158,z3,z4,z5,z6]),(0,[z159,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z160,z4,z5,z6])],[(0,[z1,z161,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z162,z4,z5,z6]),(1,[z106,z1,z2,z4,z5,z42]),(0,[z1,z2,z3,z4,z163,z5,z6])],[(0,[z1,z2,z3,z4,z5,z164,z6]),(0,[z1,z2,z3,z4,z99,z5,z6])],[(0,[z1,z165,z2,z3,z4,z5,z6]),(1,[z1,z3,z4,z5,z147,z6]),(0,[z166,z1,z2,z3,z4,z5,z6])]],
   [[(0,[z112,z1,z167,z3,z4,z5,z6]),(0,[z1,z2,z168,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z169]),(0,[z1,z2,z3,z4,z170,z5,z6]),(0,[z1,z2,z3,z4,z20,z5,z6]),(0,[z1,z171,z2,z3,z4,z5,z172])],[(0,[z19,z1,z2,z3,z4,z6,z13]),(0,[z1,z2,z36,z3,z4,z115,z5])],[(0,[z173,z1,z2,z3,z4,z5,z6]),(0,[z174,z1,z2,z3,z4,z5,z6]),(0,[z106,z1,z2,z3,z4,z5,z134]),(0,[z1,z2,z3,z4,z5,z175,z6])],[(0,[z176,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z87,z12,z6]),(0,[z146,z1,z2,z73,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z177,z6]),(0,[z1,z2,z178,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z179,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z180]),(0,[z1,z2,z181,z3,z4,z5,z6]),(0,[z1,z182,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z183,z6])],[(0,[z1,z184,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z185,z5,z6]),(0,[z1,z2,z3,z4,z5,z186,z6]),(0,[z187,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z188,z5,z6]),(1,[z189,z1,z2,z3,z4,z6]),(0,[z1,z2,z3,z4,z5,z6,z190]),(0,[z1,z2,z3,z4,z191,z5,z6]),(0,[z1,z2,z3,z4,z192,z5,z6]),(0,[z1,z171,z2,z152,z3,z4,z5])],[(0,[z193,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z194,z3,z4,z5,z6]),(0,[z1,z2,z73,z3,z4,z5,z6]),(0,[z1,z2,z3,z5,z134,z6,z195]),(0,[z1,z2,z3,z38,z4,z6,z13])]],
   [[(0,[z1,z196,z2,z197,z4,z5,z6])],[(0,[z1,z198,z2,z3,z4,z5,z6]),(0,[z1,z184,z2,z3,z136,z5,z6]),(1,[z1,z3,z4,z199,z5,z6]),(0,[z1,z2,z36,z3,z4,z5,z153]),(0,[z1,z2,z200,z3,z4,z5,z6]),(0,[z1,z201,z2,z3,z4,z5,z6]),(0,[z1,z2,z202,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z203,z6]),(0,[z1,z2,z3,z4,z5,z6,z204]),(0,[z1,z2,z3,z4,z205,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z206]),(0,[z1,z2,z207,z3,z4,z5,z6])],[(0,[z1,z21,z2,z3,z4,z208,z6]),(0,[z1,z72,z2,z3,z4,z6,z209]),(0,[z1,z2,z210,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z211]),(0,[z102,z1,z2,z73,z3,z5,z6]),(0,[z1,z2,z3,z4,z5,z212,z6]),(0,[z1,z2,z3,z4,z213,z5,z6]),(0,[z214,z1,z2,z3,z4,z5,z6])],[(0,[z1,z215,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z216]),(0,[z1,z167,z2,z3,z4,z12,z6])],[(0,[z1,z2,z3,z4,z5,z217,z6]),(0,[z1,z158,z3,z4,z5,z113,z6]),(0,[z1,z2,z3,z4,z218,z5,z6])],[(0,[z1,z2,z219,z3,z4,z5,z6]),(0,[z1,z2,z220,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z133,z5,z108]),(0,[z1,z221,z2,z3,z4,z5,z6])]],
   [[(0,[z1,z2,z3,z4,z5,z9,z97]),(1,[z1,z2,z3,z4,z222,z6]),(0,[z1,z2,z73,z4,z77,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z223]),(0,[z1,z2,z3,z4,z5,z6,z224]),(0,[z1,z225,z2,z3,z4,z5,z6])],[(0,[z1,z196,z2,z3,z4,z5,z6]),(0,[z1,z64,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z97])],[(0,[z1,z2,z226,z3,z4,z5,z6])],[(0,[z1,z2,z3,z227,z4,z5,z6]),(1,[z59,z2,z136,z4,z5,z6]),(0,[z228,z1,z2,z3,z136,z4,z5]),(1,[z1,z2,z3,z4,z5,z229]),(0,[z86,z1,z2,z3,z4,z5,z6]),(0,[z230,z1,z2,z3,z4,z5,z6]),(0,[z1,z231,z2,z3,z4,z5,z6])],[(0,[z1,z232,z2,z3,z4,z5,z6]),(0,[z1,z92,z2,z233,z3,z4,z6]),(0,[z1,z2,z3,z4,z5,z5,z6]),(1,[z86,z2,z3,z4,z234,z6]),(0,[z86,z2,z3,z4,z234,z5,z6]),(0,[z86,z1,z167,z2,z3,z4,z6]),(1,[z1,z2,z3,z4,z235,z6]),(1,[z1,z196,z197,z4,z5,z6]),(0,[z1,z2,z3,z4,z236,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z237]),(0,[z1,z2,z73,z3,z4,z30,z6])],[(0,[z102,z1,z2,z3,z133,z5,z6]),(0,[z1,z2,z238,z3,z4,z5,z6]),(0,[z1,z2,z239,z3,z4,z5,z6]),(0,[z1,z2,z4,z5,z6,z16,z13])],[(0,[z189,z1,z2,z233,z3,z4,z6]),(0,[z1,z2,z41,z3,z4,z5,z134])],[(0,[z1,z2,z3,z4,z5,z6,z240]),(0,[z88,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z241,z6]),(0,[z1,z242,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z47,z6,z13]),(1,[z1,z243,z3,z4,z5,z6])]],
   [[(0,[z82,z1,z233,z3,z4,z5,z6]),(0,[z82,z1,z3,z4,z65,z5,z6]),(0,[z1,z2,z3,z4,z5,z244,z6]),(0,[z245,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z246]),(0,[z1,z2,z3,z4,z5,z6,z247]),(0,[z1,z248,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z249])],[(0,[z1,z72,z2,z3,z4,z132,z6]),(0,[z1,z2,z3,z250,z4,z5,z6]),(0,[z1,z2,z251,z3,z4,z5,z6])],[(0,[z146,z69,z1,z2,z3,z5,z6]),(0,[z1,z2,z3,z4,z5,z134,z6]),(0,[z1,z2,z3,z4,z252,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z253])],[(0,[z1,z2,z254,z3,z4,z5,z6]),(0,[z112,z1,z110,z3,z4,z5,z6]),(0,[z59,z2,z3,z136,z4,z5,z6]),(0,[z1,z2,z255,z3,z4,z5,z6]),(0,[z1,z21,z3,z4,z65,z5,z6]),(0,[z1,z2,z3,z4,z5,z256,z6]),(0,[z257,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z258,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z259,z5,z6])],[(0,[z1,z2,z3,z260,z4,z5,z6]),(0,[z1,z261,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z262,z4,z5,z6]),(0,[z1,z2,z3,z4,z263,z5,z6])],[(0,[z59,z1,z2,z4,z5,z134,z6]),(0,[z1,z2,z3,z4,z264,z5,z6]),(0,[z1,z2,z3,z4,z265,z5,z6])],[(0,[z1,z196,z3,z197,z4,z5,z6]),(0,[z1,z266,z2,z3,z4,z5,z6])],[(0,[z112,z1,z3,z4,z47,z5,z6])]],
   [[(0,[z1,z3,z4,z65,z5,z12,z6]),(0,[z1,z2,z3,z267,z4,z5,z6])],[(0,[z82,z2,z233,z3,z4,z5,z6]),(0,[z268,z1,z2,z3,z4,z5,z6]),(0,[z2,z3,z4,z5,z108,z6,z9]),(0,[z106,z107,z1,z2,z3,z4,z5]),(1,[z146,z1,z2,z36,z5,z6]),(0,[z1,z2,z3,z4,z269,z5,z6])],[(0,[z112,z1,z95,z3,z4,z5,z6]),(0,[z1,z2,z270,z3,z4,z5,z6]),(1,[z69,z2,z3,z271,z5,z6])],[(0,[z1,z2,z3,z4,z87,z6,z209])],[(0,[z272,z1,z2,z3,z4,z5,z6]),(0,[z1,z63,z3,z4,z5,z273,z6]),(0,[z1,z2,z3,z4,z274,z5,z6]),(0,[z275,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z276]),(0,[z277,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z278,z4,z5,z6]),(0,[z1,z279,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z280,z4,z5,z6]),(0,[z1,z2,z281,z3,z4,z5,z6])],[(0,[z1,z2,z3,z282,z4,z5,z6]),(0,[z1,z283,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z284,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z172])],[(0,[z1,z2,z3,z4,z285,z5,z6]),(0,[z1,z243,z3,z4,z132,z5,z6])]],
   [[(0,[z112,z82,z2,z3,z4,z5,z6]),(0,[z146,z1,z2,z36,z4,z5,z6]),(0,[z1,z2,z70,z3,z4,z133,z5])],[(0,[z1,z286,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z287])],[(1,[z1,z215,z2,z3,z4,z6]),(0,[z288,z1,z2,z3,z4,z5,z6]),(0,[z86,z1,z2,z46,z3,z4,z6]),(0,[z1,z2,z3,z79,z133,z5,z6])],[(0,[z1,z2,z3,z289,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z290]),(0,[z291,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z292,z3,z4,z5,z6])],[(0,[z1,z293,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z294,z4,z5,z6]),(0,[z1,z295,z2,z3,z4,z5,z6])],[(0,[z1,z296,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z297,z4,z5,z6]),(0,[z1,z298,z2,z3,z4,z5,z6]),(0,[z1,z299,z2,z3,z4,z5,z6]),(0,[z1,z171,z2,z152,z3,z4,z6])],[(0,[z57,z2,z233,z3,z4,z5,z6]),(0,[z300,z1,z2,z3,z4,z5,z6]),(0,[z301,z1,z2,z3,z4,z5,z6])],[(0,[z302,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z303]),(0,[z1,z304,z2,z3,z4,z5,z6])]],
   [[(0,[z305,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z306,z6])],[(0,[z307,z1,z2,z3,z4,z5,z6]),(1,[z1,z92,z2,z3,z4,z6]),(0,[z1,z308,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z309,z4,z5,z6]),(0,[z310,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z311,z3,z4,z5,z6])],[(0,[z102,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z312,z5,z6])],[(0,[z1,z2,z3,z313,z4,z5,z6]),(0,[z1,z2,z3,z4,z314,z5,z6]),(0,[z315,z1,z2,z3,z4,z5,z6]),(1,[z1,z2,z4,z5,z6,z316]),(0,[z317,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z318,z3,z4,z5,z6]),(0,[z69,z2,z3,z271,z4,z5,z6]),(0,[z1,z2,z3,z271,z4,z319,z6]),(0,[z1,z2,z320,z3,z4,z5,z6]),(1,[z1,z2,z156,z4,z5,z6]),(0,[z321,z1,z2,z3,z4,z5,z6]),(0,[z1,z322,z2,z3,z4,z5,z6])],[(0,[z1,z21,z2,z36,z4,z5,z6]),(0,[z1,z110,z3,z4,z5,z12,z6]),(0,[z1,z323,z2,z3,z4,z5,z6]),(0,[z1,z2,z324,z3,z4,z5,z6]),(0,[z1,z2,z325,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z326]),(0,[z1,z2,z67,z3,z4,z5,z6]),(0,[z1,z2,z3,z327,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z328])],[(0,[z19,z1,z2,z3,z4,z234,z6]),(0,[z329,z1,z2,z3,z4,z5,z6]),(0,[z330,z1,z2,z3,z4,z5,z6])]],
   [[(0,[z1,z7,z3,z271,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z331]),(1,[z1,z2,z3,z4,z6,z332]),(0,[z1,z2,z3,z4,z5,z6,z333]),(0,[z1,z334,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z335,z6]),(0,[z137,z2,z138,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z336]),(0,[z1,z2,z337,z3,z4,z5,z6]),(0,[z1,z2,z3,z338,z4,z5,z6])],[(0,[z1,z2,z126,z3,z136,z4,z6]),(1,[z1,z67,z3,z4,z5,z6])],[],[(0,[z1,z2,z3,z4,z339,z5,z6]),(0,[z1,z2,z340,z3,z4,z5,z6]),(0,[z1,z341,z2,z3,z4,z5,z6]),(0,[z1,z2,z342,z3,z4,z5,z6])],[(0,[z343,z1,z2,z3,z4,z5,z6]),(0,[z1,z344,z2,z3,z4,z5,z6]),(0,[z345,z1,z2,z3,z4,z5,z6]),(0,[z346,z1,z2,z3,z4,z5,z6])],[(0,[z117,z106,z1,z2,z3,z4,z5]),(0,[z1,z2,z347,z3,z4,z5,z6]),(0,[z1,z2,z3,z38,z4,z87,z6]),(0,[z348,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z349])],[(0,[z1,z2,z3,z4,z350,z5,z6]),(0,[z1,z21,z2,z197,z4,z5,z6]),(0,[z1,z2,z155,z3,z4,z5,z6]),(0,[z1,z72,z2,z4,z5,z6,z209]),(0,[z1,z2,z3,z114,z5,z134,z6])]],
   [[(1,[z19,z2,z3,z4,z273,z6]),(0,[z1,z2,z3,z351,z4,z5,z6])],[(1,[z1,z2,z352,z3,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z353]),(0,[z1,z354,z3,z4,z5,z6,z9]),(0,[z107,z2,z3,z4,z5,z108,z6]),(0,[z1,z355,z2,z3,z4,z5,z6]),(0,[z1,z356,z2,z3,z4,z5,z6]),(0,[z357,z1,z2,z3,z4,z5,z6])],[(0,[z358,z1,z2,z3,z4,z5,z6]),(1,[z1,z2,z3,z4,z359,z6]),(0,[z1,z2,z360,z3,z4,z5,z6])],[(0,[z361,z1,z2,z3,z4,z5,z6]),(0,[z362,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z363])],[(0,[z1,z2,z352,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z364]),(0,[z1,z2,z3,z4,z5,z6,z316]),(0,[z1,z2,z3,z4,z365,z5,z6]),(0,[z366,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z46,z3,z4,z5,z6])],[(0,[z82,z1,z2,z3,z4,z5,z6]),(0,[z112,z1,z233,z3,z4,z5,z6]),(0,[z367,z1,z2,z3,z4,z5,z6]),(0,[z112,z1,z3,z4,z65,z5,z6]),(0,[z1,z2,z368,z3,z4,z5,z6]),(0,[z1,z2,z3,z369,z4,z5,z6]),(0,[z1,z171,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z370,z6]),(0,[z371,z1,z2,z3,z4,z5,z6]),(0,[z86,z1,z72,z2,z3,z4,z6]),(0,[z1,z372,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z373]),(0,[z1,z2,z3,z4,z199,z5,z6]),(0,[z1,z2,z3,z4,z374,z5,z6]),(0,[z1,z2,z3,z4,z375,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z376]),(0,[z1,z2,z3,z4,z5,z6,z195]),(0,[z1,z2,z3,z79,z4,z5,z6])]],
   [[(0,[z1,z2,z352,z3,z136,z5,z6]),(0,[z1,z2,z3,z4,z377,z5,z6]),(1,[z102,z2,z3,z99,z5,z6]),(0,[z1,z21,z2,z3,z4,z5,z6]),(0,[z1,z11,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z42])],[(0,[z1,z378,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z379,z4,z5,z6]),(0,[z1,z380,z2,z3,z4,z5,z6]),(0,[z1,z2,z46,z3,z4,z12,z6]),(0,[z1,z381,z2,z3,z4,z5,z6]),(0,[z1,z382,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z383,z4,z5,z6])],[(0,[z1,z384,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z385,z4,z5,z6]),(0,[z86,z1,z2,z3,z4,z20,z6]),(0,[z1,z2,z386,z3,z4,z5,z6]),(0,[z387,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z388,z5,z6]),(0,[z1,z2,z3,z389,z4,z5,z6]),(0,[z390,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z113,z6]),(0,[z1,z2,z3,z4,z5,z6,z96]),(0,[z1,z2,z3,z391,z4,z5,z6])],[(0,[z1,z2,z3,z392,z4,z5,z6]),(0,[z1,z2,z3,z393,z4,z5,z6]),(0,[z1,z95,z3,z4,z5,z6,z96]),(0,[z1,z73,z3,z118,z4,z5,z6]),(0,[z1,z394,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z395,z6])],[(0,[z1,z2,z3,z4,z396,z5,z6]),(0,[z19,z2,z3,z4,z5,z273,z6]),(0,[z1,z196,z2,z110,z4,z5,z6]),(0,[z1,z2,z397,z3,z4,z5,z6]),(0,[z1,z2,z3,z398,z4,z5,z6])],[(0,[z1,z399,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z400,z6]),(0,[z1,z2,z3,z4,z5,z401,z6]),(1,[z88,z1,z3,z4,z47,z6]),(0,[z1,z72,z2,z36,z4,z5,z6]),(1,[z1,z2,z3,z38,z87,z6])],[(0,[z1,z2,z3,z4,z5,z402,z6]),(0,[z107,z1,z2,z3,z4,z5,z9]),(1,[z1,z2,z403,z3,z4,z6]),(0,[z1,z2,z3,z4,z404,z5,z6]),(0,[z1,z405,z2,z3,z4,z5,z6]),(0,[z1,z406,z2,z3,z4,z5,z6])],[(0,[z1,z2,z407,z3,z4,z5,z6]),(0,[z1,z3,z4,z47,z5,z12,z6]),(0,[z1,z2,z3,z4,z5,z6,z408]),(0,[z1,z409,z2,z3,z4,z5,z6]),(0,[z410,z1,z2,z3,z4,z5,z6])]],
   [[(0,[z411,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z412]),(0,[z1,z11,z2,z3,z65,z5,z6]),(0,[z1,z37,z2,z3,z4,z87,z6]),(0,[z1,z2,z3,z413,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z229,z6]),(0,[z117,z1,z2,z3,z4,z5,z9]),(0,[z106,z1,z2,z41,z4,z5,z6])],[(0,[z1,z64,z2,z3,z4,z222,z6]),(0,[z1,z2,z414,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z415]),(0,[z416,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z36,z4,z132,z5,z6]),(0,[z417,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z418,z3,z4,z5,z6])],[(0,[z1,z11,z3,z197,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z222,z6]),(0,[z419,z1,z2,z3,z4,z5,z6]),(0,[z106,z1,z2,z4,z5,z6,z42])],[(0,[z1,z2,z3,z4,z420,z5,z6]),(0,[z1,z2,z3,z4,z319,z5,z6])],[(0,[z1,z167,z3,z4,z5,z12,z6]),(0,[z1,z2,z3,z4,z132,z5,z6])]],
   [[(1,[z82,z233,z3,z4,z5,z6]),(0,[z1,z2,z421,z3,z4,z5,z6]),(0,[z1,z2,z70,z3,z79,z5,z6])],[(0,[z112,z1,z57,z3,z4,z5,z6]),(0,[z422,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z423,z4,z5,z6]),(0,[z1,z158,z2,z3,z4,z5,z113])],[(1,[z1,z424,z3,z4,z5,z6]),(0,[z107,z1,z2,z3,z4,z5,z6]),(0,[z8,z1,z2,z3,z4,z5,z6]),(1,[z1,z21,z110,z4,z5,z6]),(0,[z1,z2,z3,z4,z425,z5,z6]),(0,[z106,z1,z2,z3,z4,z133,z5])],[(0,[z137,z1,z2,z138,z4,z5,z6]),(0,[z1,z2,z73,z3,z77,z5,z6])],[(0,[z1,z424,z2,z3,z4,z5,z6]),(0,[z1,z98,z3,z136,z4,z5,z6]),(0,[z1,z2,z3,z4,z235,z5,z6]),(0,[z1,z64,z2,z3,z65,z5,z6]),(0,[z1,z2,z3,z4,z5,z12,z6]),(0,[z1,z3,z4,z132,z5,z147,z6]),(0,[z1,z2,z152,z3,z4,z5,z6])],[(0,[z1,z2,z3,z426,z4,z5,z6]),(1,[z1,z2,z3,z4,z5,z139]),(0,[z1,z2,z3,z4,z427,z5,z6]),(0,[z117,z1,z2,z3,z4,z5,z6])],[(1,[z1,z95,z3,z4,z5,z96]),(0,[z146,z1,z2,z3,z79,z5,z6])],[(0,[z69,z1,z2,z73,z3,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z9]),(0,[z88,z1,z2,z3,z4,z12,z6]),(0,[z1,z2,z3,z4,z428,z5,z6]),(1,[z1,z2,z3,z79,z133,z5])]],
   [[(0,[z1,z2,z3,z4,z429,z5,z6]),(0,[z1,z167,z2,z3,z4,z47,z6]),(0,[z1,z72,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z430,z4,z5,z6]),(0,[z1,z2,z3,z4,z431,z5,z6]),(1,[z1,z2,z3,z285,z5,z6]),(0,[z1,z2,z4,z5,z134,z6,z42]),(0,[z1,z2,z70,z3,z4,z5,z97])],[(0,[z1,z2,z3,z4,z5,z6,z432]),(0,[z1,z2,z3,z4,z5,z6,z433])],[(0,[z434,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z435]),(0,[z1,z2,z3,z4,z5,z436,z6]),(0,[z1,z2,z3,z4,z437,z5,z6])],[(0,[z1,z2,z438,z3,z4,z5,z6]),(0,[z88,z1,z196,z3,z4,z5,z6]),(0,[z1,z2,z439,z3,z4,z5,z6]),(1,[z1,z248,z3,z4,z5,z6])],[(0,[z1,z2,z3,z271,z4,z6,z204]),(0,[z1,z2,z3,z4,z5,z440,z6]),(0,[z1,z2,z3,z4,z5,z6,z441])],[(0,[z1,z2,z442,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z443]),(0,[z1,z11,z3,z84,z4,z5,z6]),(0,[z1,z2,z3,z4,z444,z5,z6]),(0,[z1,z2,z3,z38,z4,z5,z6])]],
   [[(0,[z69,z1,z2,z3,z133,z5,z6]),(0,[z445,z1,z2,z3,z4,z5,z6]),(0,[z86,z1,z2,z3,z4,z273,z6]),(1,[z1,z354,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z446,z6]),(0,[z1,z2,z447,z3,z4,z5,z6]),(0,[z1,z448,z2,z3,z4,z5,z6])],[(0,[z1,z2,z138,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z273,z6]),(0,[z86,z88,z1,z2,z3,z4,z6]),(0,[z1,z2,z449,z3,z4,z5,z6]),(0,[z1,z2,z3,z450,z4,z5,z6])],[(0,[z1,z2,z3,z451,z4,z5,z6])],[(0,[z1,z2,z3,z4,z452,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z6]),(0,[z1,z453,z2,z3,z4,z5,z6]),(0,[z1,z2,z454,z3,z4,z5,z6])],[(0,[z1,z2,z3,z455,z4,z5,z6]),(0,[z456,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z457,z4,z5,z6]),(0,[z1,z2,z152,z3,z4,z20,z5])],[(0,[z1,z2,z3,z4,z458,z5,z6]),(0,[z1,z2,z459,z3,z4,z5,z6]),(0,[z460,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z461,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z208,z5,z6]),(0,[z1,z2,z3,z4,z462,z5,z6]),(0,[z1,z2,z41,z3,z4,z133,z5]),(0,[z1,z2,z152,z3,z4,z6,z172]),(0,[z1,z463,z2,z3,z4,z5,z6])],[(0,[z464,z1,z2,z3,z4,z5,z6]),(0,[z102,z2,z3,z4,z99,z5,z6]),(0,[z1,z2,z3,z465,z4,z5,z6])]],
   [[(0,[z1,z2,z3,z271,z4,z5,z6]),(0,[z1,z2,z73,z3,z4,z6,z332]),(1,[z1,z72,z2,z4,z6,z209]),(1,[z1,z171,z2,z152,z3,z4])],[(0,[z466,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z467,z3,z4,z5,z6]),(0,[z1,z2,z468,z3,z4,z5,z6])],[(0,[z112,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z469,z6]),(0,[z86,z19,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z470,z5,z6]),(0,[z471,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z472,z5,z6])],[(0,[z1,z2,z3,z4,z5,z473,z6]),(0,[z1,z2,z110,z3,z4,z5,z6]),(0,[z1,z474,z2,z3,z4,z5,z6])],[(0,[z1,z475,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z87,z132,z6])],[(0,[z476,z1,z2,z3,z4,z5,z6]),(0,[z477,z1,z2,z3,z4,z5,z6])],[(1,[z228,z1,z2,z3,z4,z5]),(0,[z102,z1,z2,z3,z4,z5,z229]),(1,[z117,z2,z3,z4,z5,z9]),(0,[z1,z2,z3,z4,z5,z6,z478])],[(0,[z1,z2,z3,z4,z47,z5,z6])]],
   [[(0,[z479,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z480,z4,z5,z6]),(0,[z1,z2,z3,z481,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z482,z6]),(0,[z1,z2,z3,z4,z483,z5,z6]),(0,[z1,z2,z3,z484,z4,z5,z6]),(0,[z1,z2,z70,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z133,z5,z6])],[(0,[z1,z2,z3,z4,z485,z5,z6]),(0,[z486,z1,z2,z3,z4,z5,z6]),(0,[z487,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z488,z5,z6]),(0,[z1,z37,z2,z3,z4,z5,z6])],[(0,[z489,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z490,z5,z6]),(0,[z19,z1,z2,z3,z4,z87,z6]),(0,[z1,z2,z4,z5,z6,z316,z9]),(1,[z1,z2,z60,z3,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z491]),(0,[z1,z2,z3,z4,z492,z5,z6]),(0,[z1,z2,z3,z4,z5,z493,z6])],[(0,[z1,z2,z3,z4,z494,z5,z6]),(0,[z1,z2,z495,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z496]),(0,[z1,z497,z2,z3,z4,z5,z6]),(0,[z1,z171,z2,z3,z4,z20,z6])],[(0,[z82,z1,z11,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z498,z6]),(0,[z1,z2,z3,z4,z5,z6,z332]),(0,[z146,z1,z2,z36,z3,z5,z6])],[(0,[z146,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z73,z4,z132,z5,z6])],[(0,[z1,z2,z3,z4,z5,z499,z6]),(0,[z1,z500,z2,z3,z4,z5,z6]),(0,[z1,z2,z501,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z502])]],
   [[(0,[z1,z503,z2,z3,z4,z5,z6]),(1,[z1,z64,z3,z65,z5,z6])],[(0,[z1,z2,z3,z4,z5,z504,z6]),(0,[z1,z2,z403,z3,z4,z5,z6]),(0,[z1,z21,z2,z3,z4,z401,z6]),(0,[z1,z2,z3,z4,z5,z6,z505]),(1,[z1,z2,z3,z5,z6,z195])],[(0,[z82,z1,z3,z4,z5,z113,z6])],[(0,[z1,z2,z3,z4,z5,z6,z506]),(0,[z1,z2,z507,z3,z4,z5,z6]),(0,[z1,z21,z2,z110,z4,z5,z6]),(0,[z1,z2,z73,z3,z5,z6,z97]),(0,[z1,z2,z4,z132,z5,z6,z209])],[(0,[z102,z1,z2,z3,z271,z5,z6]),(0,[z1,z64,z2,z3,z4,z359,z6]),(0,[z1,z2,z508,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z509,z5,z6]),(0,[z69,z1,z2,z3,z4,z5,z6]),(0,[z1,z63,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z510]),(0,[z1,z511,z2,z3,z4,z5,z6])],[(0,[z59,z137,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z512,z4,z5,z6]),(1,[z1,z2,z43,z4,z5,z6])],[]],
   [[(0,[z1,z2,z513,z3,z4,z5,z6]),(0,[z2,z3,z4,z234,z5,z273,z6]),(0,[z1,z2,z514,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z30,z5,z6]),(0,[z1,z2,z515,z3,z4,z5,z6])],[(0,[z516,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z517]),(0,[z1,z3,z84,z4,z65,z5,z6])],[(0,[z2,z3,z271,z4,z99,z5,z6]),(0,[z1,z518,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z519,z4,z5,z6]),(0,[z1,z2,z3,z4,z520,z5,z6])],[(0,[z1,z424,z3,z136,z4,z5,z6]),(1,[z1,z2,z41,z4,z5,z134])],[(0,[z521,z1,z2,z3,z4,z5,z6]),(0,[z19,z1,z2,z152,z3,z4,z6]),(0,[z1,z2,z522,z3,z4,z5,z6]),(0,[z1,z2,z523,z3,z4,z5,z6]),(0,[z524,z1,z2,z3,z4,z5,z6])],[(0,[z525,z1,z2,z3,z4,z5,z6]),(0,[z526,z1,z2,z3,z4,z5,z6]),(0,[z1,z11,z2,z3,z84,z5,z6]),(0,[z1,z2,z3,z4,z527,z5,z6]),(0,[z1,z2,z3,z38,z87,z5,z6]),(0,[z1,z528,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z529,z4,z5,z6]),(0,[z1,z158,z2,z3,z4,z5,z6]),(0,[z1,z530,z2,z3,z4,z5,z6])],[(1,[z1,z184,z2,z3,z5,z6]),(1,[z1,z11,z3,z84,z5,z6]),(0,[z1,z2,z3,z4,z5,z531,z6])]],
   [[(0,[z1,z532,z2,z3,z4,z5,z6])],[(0,[z137,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z126,z3,z4,z5,z6]),(0,[z107,z1,z2,z41,z3,z4,z5]),(0,[z1,z2,z3,z4,z5,z108,z97]),(0,[z1,z2,z3,z4,z47,z87,z6])],[(0,[z1,z2,z3,z4,z5,z533,z6]),(0,[z102,z1,z2,z70,z3,z5,z6]),(0,[z1,z7,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z534,z5,z6]),(1,[z1,z2,z3,z4,z208,z6]),(0,[z88,z1,z11,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z535,z5,z6])],[(0,[z82,z1,z196,z3,z4,z5,z6]),(0,[z112,z57,z2,z3,z4,z5,z6]),(0,[z106,z137,z1,z2,z4,z5,z6]),(1,[z1,z2,z3,z4,z319,z6]),(0,[z1,z2,z3,z285,z5,z6,z9]),(0,[z106,z1,z2,z3,z4,z5,z97]),(0,[z1,z2,z3,z536,z4,z5,z6]),(0,[z1,z2,z537,z3,z4,z5,z6])],[(0,[z2,z138,z3,z136,z4,z5,z6]),(0,[z19,z1,z72,z2,z3,z4,z6]),(0,[z117,z1,z2,z41,z3,z4,z5]),(0,[z538,z1,z2,z3,z4,z5,z6]),(0,[z539,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z4,z5,z6]),(0,[z1,z540,z2,z3,z4,z5,z6]),(0,[z1,z541,z2,z3,z4,z5,z6]),(0,[z542,z1,z2,z3,z4,z5,z6]),(0,[z1,z543,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z544]),(0,[z1,z21,z196,z3,z4,z5,z6]),(0,[z1,z196,z2,z73,z4,z5,z6]),(0,[z1,z95,z2,z3,z4,z5,z113]),(0,[z1,z545,z2,z3,z4,z5,z6]),(0,[z546,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z547])],[(0,[z1,z2,z3,z4,z548,z5,z6]),(0,[z549,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z550,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z153]),(0,[z1,z551,z2,z3,z4,z5,z6])]],
   [[(0,[z1,z2,z552,z3,z4,z5,z6]),(0,[z1,z553,z2,z3,z4,z5,z6]),(0,[z1,z554,z2,z3,z4,z5,z6]),(0,[z1,z2,z555,z3,z4,z5,z6]),(0,[z1,z37,z2,z3,z5,z6,z13])],[(0,[z1,z64,z2,z3,z84,z5,z6]),(0,[z1,z2,z3,z4,z5,z556,z6]),(0,[z1,z2,z3,z557,z4,z5,z6])],[(0,[z1,z3,z271,z4,z100,z5,z6]),(1,[z1,z453,z3,z4,z5,z6]),(0,[z1,z243,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z558]),(0,[z102,z1,z2,z3,z99,z5,z6]),(0,[z1,z2,z3,z559,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z560]),(0,[z1,z2,z3,z4,z561,z5,z6]),(0,[z1,z2,z3,z4,z562,z5,z6])],[(0,[z563,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z564,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z565])],[(0,[z1,z2,z233,z3,z4,z5,z6]),(0,[z1,z566,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z65,z5,z6]),(0,[z1,z567,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z568,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z569,z6])],[(0,[z102,z146,z1,z2,z3,z5,z6]),(0,[z570,z1,z2,z3,z4,z5,z6])]],
   [[(0,[z1,z2,z571,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z572]),(0,[z1,z2,z3,z573,z4,z5,z6])],[(1,[z8,z1,z2,z4,z5,z6]),(0,[z1,z2,z3,z574,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z575])],[(0,[z1,z576,z2,z3,z4,z5,z6]),(0,[z1,z2,z577,z3,z4,z5,z6])],[(0,[z1,z196,z3,z4,z5,z12,z6]),(0,[z1,z2,z3,z4,z5,z6,z578])],[(0,[z1,z2,z579,z3,z4,z5,z6]),(0,[z19,z1,z2,z3,z4,z5,z6]),(0,[z580,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z581,z6]),(0,[z1,z2,z3,z4,z5,z582,z6]),(0,[z1,z2,z3,z4,z5,z6,z583])],[(0,[z19,z1,z167,z2,z3,z4,z6]),(0,[z584,z1,z2,z3,z4,z5,z6]),(0,[z88,z1,z167,z3,z4,z5,z6]),(1,[z1,z167,z3,z4,z12,z6]),(0,[z1,z2,z3,z4,z585,z5,z6]),(1,[z1,z2,z46,z4,z132,z6])],[(0,[z86,z1,z2,z3,z4,z234,z6]),(0,[z1,z586,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z587,z5,z6]),(0,[z1,z2,z588,z3,z4,z5,z6]),(0,[z1,z2,z3,z133,z5,z6,z97])],[(0,[z1,z2,z3,z4,z235,z6,z9]),(0,[z1,z2,z589,z3,z4,z5,z6]),(0,[z1,z590,z2,z3,z4,z5,z6]),(0,[z1,z2,z41,z3,z4,z5,z97]),(0,[z1,z591,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z592,z4,z5,z6])]],
   [[(0,[z1,z2,z3,z4,z5,z108,z6]),(0,[z1,z2,z3,z4,z593,z5,z6]),(0,[z1,z2,z594,z3,z4,z5,z6]),(0,[z1,z72,z2,z3,z4,z12,z6]),(0,[z1,z453,z73,z3,z4,z5,z6]),(1,[z1,z2,z73,z77,z5,z6])],[(0,[z1,z595,z2,z3,z4,z5,z6]),(1,[z1,z2,z155,z4,z5,z6]),(0,[z1,z2,z3,z4,z596,z5,z6]),(0,[z1,z2,z3,z4,z5,z597,z6])],[(0,[z189,z1,z2,z3,z4,z5,z6]),(0,[z112,z1,z11,z3,z4,z5,z6]),(0,[z137,z1,z2,z136,z4,z5,z6]),(0,[z598,z1,z2,z3,z4,z5,z6]),(0,[z1,z3,z197,z4,z65,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z599]),(0,[z106,z1,z2,z3,z4,z5,z6])],[(0,[z82,z1,z110,z3,z4,z5,z6]),(0,[z1,z2,z600,z3,z4,z5,z6])],[(0,[z1,z354,z2,z3,z4,z5,z6]),(0,[z1,z2,z46,z3,z4,z6,z209]),(0,[z1,z2,z3,z4,z5,z6,z601])],[(0,[z1,z602,z2,z3,z4,z5,z6]),(0,[z59,z1,z2,z138,z4,z5,z6]),(0,[z1,z2,z60,z3,z5,z6,z9]),(0,[z603,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z604,z4,z5,z6]),(0,[z1,z11,z64,z3,z4,z5,z6])],[(0,[z1,z605,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z133,z5,z9]),(0,[z1,z2,z606,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z607]),(0,[z1,z2,z3,z4,z5,z6,z608])]],
   [[(1,[z1,z98,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z609,z6]),(0,[z1,z110,z3,z197,z4,z5,z6]),(0,[z1,z2,z3,z4,z610,z5,z6]),(0,[z1,z158,z2,z3,z4,z5,z96]),(0,[z1,z2,z3,z611,z4,z5,z6]),(1,[z1,z37,z2,z3,z6,z13]),(0,[z612,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z613,z5,z6])],[(0,[z82,z1,z95,z3,z4,z5,z6]),(1,[z1,z2,z3,z512,z4,z5]),(0,[z1,z614,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z359,z5,z6]),(0,[z88,z1,z2,z3,z4,z47,z6]),(0,[z1,z3,z4,z5,z113,z6,z96]),(0,[z1,z2,z43,z4,z5,z6,z13])],[(0,[z615,z1,z2,z3,z4,z5,z6]),(0,[z86,z1,z2,z3,z4,z6,z13]),(0,[z1,z2,z3,z4,z5,z6,z616]),(0,[z1,z2,z3,z4,z6,z209,z13])],[(0,[z1,z2,z3,z4,z5,z6,z13]),(0,[z617,z1,z2,z3,z4,z5,z6])],[(0,[z618,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z619,z3,z4,z5,z6]),(0,[z620,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z621])],[(0,[z622,z1,z2,z3,z4,z5,z6]),(0,[z1,z215,z2,z3,z136,z4,z6]),(0,[z19,z1,z2,z3,z4,z273,z6]),(0,[z88,z19,z1,z2,z3,z4,z6]),(1,[z1,z3,z118,z4,z5,z6])],[(0,[z1,z2,z3,z4,z623,z5,z6]),(0,[z1,z2,z36,z73,z3,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z624]),(0,[z1,z2,z625,z3,z4,z5,z6])]],
   [[(0,[z1,z2,z3,z4,z5,z6,z626]),(0,[z1,z2,z3,z4,z627,z5,z6]),(0,[z1,z2,z3,z628,z4,z5,z6]),(0,[z1,z2,z3,z4,z629,z5,z6])],[(0,[z1,z2,z156,z4,z65,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z630]),(0,[z1,z3,z4,z5,z53,z6,z9]),(0,[z1,z631,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z632]),(0,[z1,z2,z46,z3,z4,z132,z6]),(0,[z1,z2,z3,z114,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z633])],[(0,[z19,z1,z2,z46,z3,z4,z6]),(0,[z117,z107,z2,z3,z4,z5,z6]),(0,[z1,z196,z2,z36,z4,z5,z6]),(0,[z1,z2,z3,z4,z115,z5,z6]),(0,[z1,z2,z46,z4,z132,z5,z6]),(0,[z1,z2,z3,z4,z87,z5,z6]),(0,[z1,z2,z3,z4,z20,z5,z172])],[(0,[z1,z2,z634,z3,z4,z5,z6]),(0,[z1,z2,z3,z635,z4,z5,z6]),(0,[z1,z636,z2,z3,z4,z5,z6]),(0,[z1,z2,z637,z3,z4,z5,z6])],[(0,[z1,z2,z3,z638,z4,z5,z6]),(0,[z1,z2,z3,z639,z4,z5,z6]),(0,[z1,z640,z2,z3,z4,z5,z6]),(0,[z1,z2,z641,z3,z4,z5,z6])],[(0,[z642,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z643]),(0,[z1,z2,z41,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z644,z5,z6]),(0,[z1,z645,z2,z3,z4,z5,z6]),(0,[z1,z646,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z209])]],
   [[(0,[z112,z1,z196,z3,z4,z5,z6]),(0,[z647,z1,z2,z3,z4,z5,z6]),(0,[z102,z1,z2,z3,z4,z5,z139]),(0,[z1,z2,z3,z4,z648,z5,z6]),(0,[z88,z1,z110,z3,z4,z5,z6]),(0,[z1,z72,z2,z46,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z649])],[(0,[z1,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z650,z3,z4,z5,z6]),(0,[z1,z651,z2,z3,z4,z5,z6]),(1,[z1,z2,z3,z4,z20,z172]),(0,[z1,z2,z3,z4,z652,z5,z6])],[(0,[z1,z2,z3,z4,z5,z653,z6]),(0,[z1,z2,z3,z4,z234,z5,z6]),(0,[z654,z1,z2,z3,z4,z5,z6])],[(0,[z1,z655,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z656,z5,z6])],[(0,[z1,z657,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z658,z6]),(1,[z107,z2,z3,z4,z5,z108]),(0,[z1,z2,z3,z659,z4,z5,z6]),(0,[z88,z1,z3,z4,z47,z5,z6]),(0,[z1,z660,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z512,z136,z4,z5]),(1,[z1,z2,z3,z4,z6,z204]),(1,[z1,z2,z3,z4,z401,z6]),(0,[z1,z167,z2,z3,z4,z5,z6]),(0,[z661,z1,z2,z3,z4,z5,z6]),(0,[z1,z662,z2,z3,z4,z5,z6])],[(0,[z1,z2,z663,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z664,z5,z6]),(0,[z665,z1,z2,z3,z4,z5,z6])],[(0,[z666,z1,z2,z3,z4,z5,z6]),(0,[z1,z667,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z668,z4,z5,z6])]],
   [[(0,[z669,z1,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6,z670]),(0,[z1,z2,z3,z4,z671,z5,z6])],[(0,[z1,z2,z2,z3,z4,z5,z6]),(0,[z106,z1,z2,z3,z4,z5,z42]),(0,[z672,z1,z2,z3,z4,z5,z6])],[(0,[z137,z1,z2,z4,z5,z134,z6]),(0,[z1,z2,z3,z4,z673,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z674]),(0,[z1,z95,z2,z3,z4,z5,z6]),(0,[z1,z675,z2,z3,z4,z5,z6])],[(0,[z1,z676,z2,z3,z4,z5,z6]),(0,[z1,z2,z403,z3,z4,z6,z9]),(0,[z1,z2,z677,z3,z4,z5,z6]),(0,[z1,z678,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z679,z4,z5,z6]),(0,[z1,z2,z3,z680,z4,z5,z6])],[(0,[z1,z21,z2,z73,z4,z5,z6]),(0,[z1,z2,z681,z3,z4,z5,z6])],[(1,[z112,z57,z3,z4,z5,z6]),(0,[z1,z2,z682,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z683]),(0,[z1,z248,z37,z3,z4,z5,z6])],[(1,[z1,z2,z3,z4,z5,z6]),(0,[z1,z684,z2,z3,z4,z5,z6]),(0,[z685,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z20,z6,z172]),(0,[z686,z1,z2,z3,z4,z5,z6])]],
   [[(0,[z1,z2,z3,z4,z687,z5,z6]),(0,[z1,z2,z3,z688,z4,z5,z6])],[(0,[z1,z2,z3,z4,z689,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z690])],[(0,[z1,z691,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z692,z4,z5,z6]),(0,[z1,z2,z693,z3,z4,z5,z6]),(0,[z146,z1,z2,z3,z77,z5,z6])],[(0,[z82,z1,z167,z3,z4,z5,z6])],[(0,[z228,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z694,z6]),(0,[z1,z695,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z696,z4,z5,z6]),(0,[z697,z1,z2,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z698,z5,z6]),(0,[z1,z2,z3,z4,z5,z6,z699]),(0,[z1,z2,z3,z87,z5,z6,z13]),(0,[z1,z2,z3,z4,z5,z700,z6]),(0,[z1,z701,z2,z3,z4,z5,z6])],[(0,[z1,z2,z3,z702,z4,z5,z6]),(1,[z1,z2,z70,z3,z5,z97])],[(0,[z1,z2,z3,z703,z4,z5,z6]),(0,[z1,z3,z4,z199,z5,z273,z6]),(0,[z1,z2,z3,z4,z5,z704,z6]),(0,[z1,z2,z3,z4,z5,z705,z6]),(0,[z1,z37,z2,z3,z4,z6,z13])],[(0,[z69,z1,z2,z3,z271,z5,z6]),(0,[z1,z2,z3,z197,z4,z5,z6]),(0,[z1,z2,z706,z3,z4,z5,z6])]]]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkB : List (List (List (ℕ × List W))) :=
  [[[(0,[z1,z2,z3,z4,z5,z707]),(0,[z1,z2,z3,z4,z708,z5]),(0,[z1,z709,z2,z3,z4,z6]),(0,[z1,z2,z4,z5,z6,z710])],[(0,[z1,z2,z3,z512,z4,z5]),(0,[z117,z2,z403,z3,z4,z9]),(0,[z1,z2,z711,z73,z5,z6])],[(0,[z102,z2,z3,z451,z5,z6]),(0,[z1,z712,z2,z3,z4,z6])],[(0,[z112,z3,z4,z5,z14,z6]),(0,[z1,z2,z126,z3,z4,z6])],[(0,[z1,z2,z73,z77,z30,z6])],[(0,[z112,z1,z92,z3,z4,z6]),(0,[z137,z2,z138,z4,z5,z6]),(0,[z1,z3,z118,z4,z5,z6]),(0,[z1,z2,z713,z4,z5,z6])],[(0,[z1,z2,z714,z4,z5,z6]),(0,[z1,z2,z3,z4,z715,z6]),(0,[z1,z196,z639,z4,z5,z6]),(0,[z1,z2,z41,z4,z5,z601])],[(0,[z2,z3,z4,z234,z715,z6]),(0,[z107,z2,z3,z4,z5,z716]),(0,[z1,z2,z3,z717,z5,z6]),(0,[z1,z37,z67,z3,z6,z13])]],
   [[(0,[z1,z2,z3,z4,z718,z6]),(0,[z1,z2,z719,z4,z5,z6]),(0,[z1,z2,z4,z5,z6,z720])],[(0,[z1,z2,z3,z4,z721,z6]),(0,[z1,z3,z4,z5,z722,z96]),(0,[z106,z1,z2,z4,z5,z42])],[(0,[z1,z2,z723,z4,z5,z6]),(0,[z117,z2,z3,z4,z235,z9]),(0,[z275,z2,z3,z4,z5,z108]),(0,[z1,z2,z724,z4,z5,z6])],[(0,[z1,z2,z352,z3,z512,z5])],[],[(0,[z1,z2,z725,z4,z5,z6])],[],[(0,[z8,z1,z2,z60,z5,z6]),(0,[z1,z2,z60,z3,z235,z6]),(0,[z1,z155,z4,z5,z12,z6]),(0,[z1,z543,z3,z4,z12,z6])]],
   [[(0,[z59,z215,z2,z136,z4,z6]),(0,[z1,z2,z726,z4,z5,z6]),(0,[z2,z3,z4,z5,z6,z716]),(0,[z1,z243,z36,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z727]),(0,[z1,z2,z3,z4,z20,z172])],[],[(0,[z1,z2,z3,z728,z4,z5]),(0,[z729,z2,z3,z4,z5,z6]),(0,[z1,z3,z118,z4,z30,z6]),(0,[z1,z2,z3,z4,z6,z730])],[(0,[z1,z2,z36,z711,z5,z6])],[(0,[z1,z2,z731,z3,z4,z5]),(0,[z112,z3,z4,z593,z5,z6]),(0,[z1,z2,z3,z732,z5,z6]),(0,[z1,z733,z3,z4,z5,z6]),(0,[z117,z2,z3,z285,z5,z9]),(0,[z1,z2,z3,z4,z401,z6]),(0,[z1,z64,z3,z734,z5,z6]),(0,[z1,z3,z4,z5,z735,z6]),(0,[z672,z106,z1,z2,z4,z5]),(0,[z1,z2,z736,z4,z5,z6])],[(0,[z1,z2,z60,z3,z5,z139]),(0,[z1,z737,z2,z3,z5,z6])],[],[(0,[z1,z3,z4,z5,z6,z738])]],
   [[(0,[z117,z8,z2,z4,z5,z9]),(0,[z1,z2,z739,z3,z5,z6])],[(0,[z146,z1,z2,z3,z5,z139]),(0,[z117,z2,z3,z4,z5,z716]),(0,[z1,z21,z594,z4,z5,z6]),(0,[z1,z2,z740,z4,z5,z6]),(0,[z741,z1,z3,z4,z5,z6]),(0,[z1,z37,z2,z3,z6,z742])],[(0,[z1,z2,z743,z4,z5,z6]),(0,[z1,z2,z3,z744,z4,z5]),(0,[z2,z3,z4,z5,z6,z745])],[(0,[z1,z2,z746,z4,z5,z6]),(0,[z1,z424,z352,z3,z5,z6]),(0,[z117,z354,z3,z4,z5,z9]),(0,[z1,z354,z4,z5,z6,z316])],[(0,[z1,z215,z424,z3,z4,z6]),(0,[z69,z2,z3,z535,z5,z6]),(0,[z1,z2,z3,z4,z222,z6]),(0,[z1,z631,z3,z4,z12,z6])],[(0,[z1,z72,z2,z289,z4,z6]),(0,[z1,z2,z3,z4,z6,z747]),(0,[z2,z3,z4,z5,z6,z748])],[(0,[z137,z2,z749,z4,z5,z6]),(0,[z1,z750,z3,z4,z5,z6])],[(0,[z1,z751,z2,z3,z4,z6]),(0,[z1,z752,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z753,z6]),(0,[z1,z2,z3,z4,z754,z6])]],
   [[(0,[z1,z2,z755,z4,z5,z6]),(0,[z86,z2,z3,z4,z234,z6]),(0,[z1,z110,z4,z494,z5,z6])],[(0,[z1,z2,z3,z4,z6,z756]),(0,[z1,z757,z3,z4,z5,z6])],[(0,[z19,z2,z3,z4,z715,z6]),(0,[z19,z1,z63,z3,z4,z6])],[(0,[z1,z2,z3,z4,z758,z6]),(0,[z1,z2,z73,z4,z208,z6]),(0,[z1,z2,z152,z759,z3,z4])],[(0,[z1,z760,z2,z3,z5,z6]),(0,[z1,z2,z3,z761,z5,z6]),(0,[z1,z184,z215,z2,z3,z6]),(0,[z69,z2,z3,z271,z6,z204]),(0,[z1,z2,z152,z3,z4,z517]),(0,[z1,z2,z3,z5,z6,z762]),(0,[z1,z2,z73,z3,z5,z153]),(0,[z1,z3,z763,z4,z5,z6]),(0,[z1,z2,z70,z3,z5,z97])],[(0,[z59,z228,z1,z2,z4,z5]),(0,[z1,z2,z3,z764,z5,z6]),(0,[z1,z3,z4,z147,z6,z13]),(0,[z1,z2,z3,z6,z742,z13])],[(0,[z1,z3,z285,z5,z53,z6]),(0,[z1,z3,z4,z5,z6,z722]),(0,[z765,z1,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z766,z6])],[(0,[z1,z2,z3,z767,z5,z6]),(0,[z1,z2,z3,z4,z768,z6])]],
   [[(0,[z1,z7,z3,z4,z5,z6])],[],[(0,[z228,z1,z2,z352,z3,z5])],[(0,[z769,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z4,z20,z353]),(0,[z1,z2,z3,z4,z30,z6])],[(0,[z1,z3,z770,z4,z5,z6])],[(0,[z1,z725,z197,z4,z5,z6]),(0,[z146,z1,z2,z36,z5,z6])],[(0,[z1,z3,z692,z65,z5,z6]),(0,[z59,z2,z512,z136,z4,z5]),(0,[z1,z771,z3,z4,z5,z6]),(0,[z117,z2,z60,z3,z5,z9])],[(0,[z1,z72,z2,z4,z6,z772]),(0,[z1,z2,z4,z6,z772,z209])]],
   [[(0,[z112,z194,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z773,z6]),(0,[z1,z2,z70,z3,z5,z774])],[],[(0,[z1,z63,z3,z4,z5,z6]),(0,[z1,z372,z3,z4,z47,z6])],[(0,[z1,z215,z98,z3,z4,z6]),(0,[z228,z1,z184,z2,z3,z5])],[(0,[z1,z3,z4,z5,z53,z6]),(0,[z69,z2,z3,z271,z319,z6]),(0,[z86,z2,z508,z3,z4,z6]),(0,[z8,z1,z2,z4,z235,z6]),(0,[z775,z2,z3,z4,z5,z6]),(0,[z1,z95,z3,z4,z5,z722])],[(0,[z1,z215,z2,z3,z4,z6]),(0,[z1,z354,z403,z3,z4,z6]),(0,[z1,z725,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z776,z6]),(0,[z1,z2,z3,z4,z777,z6]),(0,[z1,z2,z778,z4,z5,z6])],[(0,[z1,z779,z3,z4,z5,z6]),(0,[z1,z2,z60,z3,z133,z5]),(0,[z780,z1,z3,z4,z5,z6]),(0,[z106,z1,z2,z4,z5,z478])]],
   [[(0,[z189,z82,z233,z3,z4,z6]),(0,[z1,z781,z3,z4,z5,z6])],[(0,[z1,z2,z3,z782,z4,z5]),(0,[z1,z2,z3,z4,z6,z772])],[(0,[z1,z2,z783,z4,z5,z6])],[(0,[z1,z46,z3,z4,z147,z6])],[(0,[z1,z3,z784,z4,z5,z6]),(0,[z8,z1,z2,z403,z4,z6]),(0,[z1,z785,z3,z4,z5,z6]),(0,[z1,z243,z46,z4,z132,z6]),(0,[z1,z2,z3,z38,z6,z742])],[(0,[z1,z196,z118,z4,z5,z6]),(0,[z1,z2,z43,z4,z6,z209])],[(0,[z1,z2,z43,z4,z6,z332]),(0,[z1,z786,z3,z4,z5,z6]),(0,[z1,z2,z3,z787,z5,z6])],[(0,[z1,z2,z4,z5,z6,z316]),(0,[z1,z2,z788,z4,z5,z6])]],
   [[(0,[z82,z124,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z6,z789]),(0,[z1,z60,z3,z5,z53,z6]),(0,[z1,z2,z3,z4,z790,z6]),(0,[z1,z11,z3,z679,z5,z6])],[(0,[z1,z2,z3,z791,z5,z6]),(0,[z792,z1,z2,z3,z5,z6])],[],[(0,[z59,z98,z136,z4,z5,z6]),(0,[z1,z2,z3,z793,z5,z6]),(0,[z1,z2,z711,z4,z5,z6]),(0,[z794,z1,z2,z3,z4,z6])],[(0,[z1,z2,z3,z795,z5,z6]),(0,[z1,z94,z3,z4,z12,z6]),(0,[z1,z2,z3,z4,z6,z332]),(0,[z1,z2,z3,z4,z796,z6])],[(0,[z1,z797,z3,z4,z5,z6]),(0,[z8,z107,z1,z2,z4,z5]),(0,[z1,z798,z2,z3,z4,z6]),(0,[z1,z2,z799,z4,z5,z6]),(0,[z321,z1,z2,z3,z5,z97])],[(0,[z1,z2,z3,z4,z5,z800]),(0,[z1,z67,z3,z4,z5,z6]),(0,[z1,z2,z4,z5,z6,z801]),(0,[z1,z802,z3,z4,z5,z6])],[(0,[z228,z137,z1,z2,z4,z5])]],
   [[(0,[z1,z803,z3,z4,z5,z6]),(0,[z1,z804,z3,z4,z5,z6])],[(0,[z1,z196,z638,z4,z5,z6]),(0,[z106,z1,z2,z143,z4,z5]),(0,[z1,z354,z3,z285,z5,z6]),(0,[z805,z1,z2,z3,z4,z6]),(1,[z1,z2,z3,z6,z742])],[(0,[z300,z1,z167,z3,z4,z6]),(0,[z1,z2,z3,z4,z5,z153]),(0,[z1,z2,z3,z4,z5,z806]),(0,[z1,z807,z2,z3,z5,z6]),(0,[z1,z2,z4,z5,z134,z727])],[(0,[z82,z808,z3,z4,z5,z6]),(0,[z1,z809,z2,z3,z4,z5]),(0,[z1,z2,z3,z810,z4,z6]),(0,[z1,z2,z3,z811,z5,z6]),(0,[z1,z812,z2,z3,z4,z6]),(0,[z1,z2,z43,z4,z132,z6])],[(0,[z1,z11,z3,z4,z401,z6])],[(0,[z1,z2,z3,z4,z6,z813]),(0,[z1,z2,z3,z814,z4,z6]),(0,[z1,z3,z734,z4,z5,z6])],[(0,[z1,z2,z3,z815,z5,z6]),(0,[z1,z2,z3,z816,z5,z6]),(0,[z1,z3,z4,z5,z147,z6]),(0,[z1,z2,z3,z4,z359,z6])],[(0,[z228,z1,z215,z2,z3,z4]),(0,[z1,z2,z4,z5,z6,z817])]],
   [[(0,[z1,z2,z3,z4,z818,z6]),(0,[z1,z2,z3,z4,z819,z6])],[(0,[z1,z3,z820,z4,z5,z6]),(1,[z1,z3,z734,z5,z6]),(0,[z146,z1,z2,z36,z115,z5]),(0,[z1,z248,z37,z3,z6,z13])],[(0,[z1,z2,z3,z4,z821,z6]),(0,[z1,z2,z4,z5,z6,z822]),(0,[z1,z453,z3,z4,z6,z332])],[(0,[z1,z2,z823,z4,z5,z6]),(0,[z19,z2,z3,z4,z259,z6])],[(0,[z2,z749,z136,z4,z5,z6]),(0,[z59,z49,z2,z4,z5,z6]),(0,[z102,z2,z3,z99,z5,z6]),(0,[z1,z824,z3,z4,z5,z6])],[(0,[z189,z1,z2,z3,z4,z6]),(0,[z1,z4,z5,z53,z6,z316]),(0,[z1,z3,z734,z65,z5,z6]),(0,[z1,z3,z4,z5,z825,z6])],[(0,[z1,z2,z826,z4,z5,z6]),(0,[z1,z2,z46,z4,z6,z772])],[(0,[z1,z2,z3,z4,z5,z827]),(0,[z19,z1,z2,z43,z4,z6]),(0,[z1,z2,z4,z5,z6,z828]),(0,[z1,z2,z3,z5,z6,z742])]],
   [[(0,[z1,z3,z4,z199,z5,z6])],[(0,[z1,z184,z2,z3,z512,z5]),(0,[z1,z2,z403,z3,z285,z6]),(0,[z88,z1,z3,z4,z47,z6]),(0,[z1,z2,z3,z38,z87,z6])],[(0,[z1,z2,z829,z4,z5,z6]),(0,[z1,z2,z3,z688,z87,z6]),(0,[z1,z2,z403,z3,z4,z6]),(0,[z1,z830,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z831,z6]),(0,[z1,z2,z3,z832,z4,z5]),(0,[z1,z833,z3,z4,z5,z6]),(0,[z1,z196,z725,z4,z5,z6]),(0,[z1,z2,z834,z4,z5,z6])],[(0,[z808,z233,z3,z4,z5,z6]),(0,[z106,z1,z2,z4,z5,z558])],[(0,[z1,z2,z3,z4,z835,z6]),(0,[z1,z836,z3,z4,z5,z6]),(0,[z8,z1,z2,z4,z133,z5]),(0,[z837,z1,z2,z3,z4,z6]),(0,[z1,z381,z2,z3,z6,z13]),(0,[z838,z1,z2,z3,z4,z6]),(0,[z1,z2,z3,z839,z5,z6]),(0,[z106,z1,z2,z3,z5,z195])],[(0,[z1,z2,z3,z4,z5,z840]),(0,[z1,z841,z3,z4,z5,z6]),(0,[z1,z3,z4,z5,z842,z6])],[(0,[z1,z2,z3,z4,z843,z6])]],
   [[(0,[z516,z1,z167,z3,z4,z6]),(0,[z1,z2,z73,z77,z6,z332]),(0,[z1,z67,z3,z4,z87,z6])],[(0,[z844,z2,z3,z4,z5,z6]),(0,[z106,z1,z2,z4,z5,z727])],[(0,[z59,z2,z136,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z229]),(0,[z1,z2,z73,z480,z5,z6]),(0,[z1,z196,z3,z4,z401,z6]),(0,[z1,z2,z200,z4,z132,z6])],[(0,[z1,z2,z3,z4,z235,z6]),(0,[z1,z354,z60,z3,z5,z6]),(0,[z1,z196,z197,z4,z5,z6]),(0,[z1,z2,z281,z3,z5,z97])],[(0,[z82,z233,z3,z4,z5,z6]),(0,[z1,z155,z118,z4,z5,z6])],[],[(0,[z1,z424,z3,z4,z5,z6]),(0,[z2,z138,z749,z4,z5,z6]),(0,[z1,z243,z3,z4,z5,z6])],[(0,[z106,z598,z1,z2,z4,z5]),(0,[z1,z2,z3,z133,z5,z690])]],
   [[(0,[z1,z2,z126,z352,z3,z6]),(0,[z88,z1,z340,z3,z4,z6])],[(0,[z1,z2,z3,z4,z5,z139])],[(0,[z59,z2,z352,z136,z5,z6])],[(1,[z808,z3,z4,z5,z6]),(0,[z1,z2,z3,z734,z5,z6]),(0,[z1,z3,z4,z47,z845,z6])],[(0,[z117,z49,z2,z3,z4,z5]),(0,[z1,z21,z110,z4,z208,z6])],[(0,[z1,z846,z3,z4,z5,z6]),(0,[z1,z847,z3,z4,z5,z6]),(0,[z1,z2,z3,z285,z5,z6]),(0,[z2,z3,z4,z5,z6,z848]),(0,[z1,z2,z4,z5,z6,z772]),(0,[z1,z849,z3,z4,z5,z6])],[(0,[z82,z28,z3,z4,z5,z6]),(0,[z1,z850,z2,z3,z4,z6]),(0,[z1,z3,z118,z4,z6,z332])],[(0,[z1,z2,z3,z4,z851,z6]),(1,[z1,z2,z4,z5,z727])]],
   [[(0,[z1,z852,z2,z3,z4,z6]),(0,[z1,z2,z60,z3,z5,z97]),(0,[z1,z2,z43,z4,z47,z6])],[(0,[z1,z853,z2,z3,z4,z6]),(0,[z1,z98,z352,z3,z5,z6]),(0,[z69,z2,z3,z271,z5,z6]),(0,[z1,z2,z3,z854,z5,z6]),(0,[z1,z855,z3,z4,z5,z6]),(0,[z1,z856,z3,z4,z5,z6])],[(0,[z1,z2,z3,z857,z5,z6]),(0,[z1,z3,z4,z47,z164,z6]),(0,[z1,z184,z2,z126,z3,z6]),(0,[z1,z2,z3,z4,z5,z858]),(0,[z1,z3,z4,z859,z5,z6])],[(0,[z112,z3,z4,z388,z5,z6]),(0,[z1,z2,z285,z5,z6,z316]),(0,[z1,z2,z403,z60,z3,z6]),(0,[z1,z2,z3,z5,z6,z860])],[(0,[z1,z2,z3,z4,z5,z861]),(0,[z1,z2,z3,z4,z6,z862])],[(0,[z86,z1,z63,z3,z4,z6]),(0,[z86,z2,z3,z4,z715,z6]),(0,[z1,z2,z863,z4,z5,z6])],[(0,[z1,z2,z4,z132,z6,z333]),(0,[z1,z2,z36,z5,z6,z363])],[(0,[z1,z2,z41,z45,z4,z5])]],
   [[(0,[z1,z864,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z6,z865]),(0,[z8,z1,z4,z5,z53,z6]),(0,[z1,z2,z3,z4,z866,z5])],[(0,[z1,z2,z3,z867,z4,z5]),(0,[z1,z2,z3,z4,z868,z6]),(0,[z1,z2,z555,z3,z5,z97]),(0,[z1,z3,z4,z5,z6,z869])],[(0,[z1,z110,z3,z4,z401,z6])],[(0,[z82,z1,z155,z4,z5,z6]),(0,[z69,z7,z3,z271,z5,z6])],[(0,[z1,z2,z3,z870,z5,z6]),(0,[z1,z871,z3,z4,z5,z6]),(0,[z1,z72,z2,z4,z6,z209]),(0,[z1,z171,z2,z152,z3,z4])],[(0,[z1,z2,z872,z4,z5,z6]),(0,[z1,z3,z4,z235,z53,z6]),(0,[z107,z2,z3,z91,z4,z5]),(0,[z1,z2,z3,z4,z873,z6]),(0,[z1,z72,z2,z4,z6,z332])],[(0,[z874,z2,z3,z4,z5,z6]),(0,[z1,z3,z4,z5,z6,z875])],[(1,[z2,z3,z4,z5,z716]),(0,[z8,z1,z354,z4,z5,z6])]],
   [[(0,[z1,z92,z2,z3,z4,z6]),(0,[z1,z2,z73,z470,z5,z6]),(0,[z1,z2,z3,z4,z876,z6]),(0,[z1,z73,z118,z77,z5,z6]),(0,[z1,z877,z2,z3,z4,z6])],[(0,[z1,z2,z3,z4,z5,z878]),(0,[z1,z2,z3,z879,z5,z6]),(0,[z1,z660,z3,z4,z47,z6]),(0,[z146,z1,z2,z711,z5,z6]),(0,[z1,z72,z3,z4,z147,z6])],[(0,[z117,z2,z3,z4,z5,z9]),(0,[z8,z1,z2,z285,z5,z6]),(0,[z1,z21,z118,z4,z5,z6])],[(0,[z1,z2,z3,z880,z5,z6]),(0,[z1,z2,z156,z4,z5,z6])],[(0,[z1,z2,z881,z4,z5,z6]),(0,[z882,z1,z2,z3,z4,z6])],[(0,[z1,z2,z883,z4,z5,z6]),(0,[z1,z2,z3,z884,z5,z6]),(0,[z1,z2,z885,z4,z5,z6]),(1,[z1,z2,z711,z5,z6]),(1,[z1,z2,z3,z5,z774])],[(0,[z1,z3,z886,z4,z5,z6]),(0,[z1,z887,z3,z4,z5,z6]),(0,[z1,z2,z73,z3,z5,z139])],[(0,[z1,z2,z3,z4,z888,z6]),(0,[z1,z2,z60,z3,z5,z6]),(0,[z1,z2,z4,z235,z6,z316]),(0,[z1,z2,z3,z4,z889,z6])]],
   [[(0,[z1,z2,z3,z4,z5,z890])],[(0,[z808,z2,z3,z4,z5,z6]),(0,[z1,z2,z891,z4,z5,z6]),(0,[z1,z2,z3,z892,z5,z6])],[(0,[z524,z2,z3,z4,z5,z9]),(0,[z1,z155,z197,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z893]),(0,[z1,z231,z3,z4,z12,z6]),(0,[z1,z3,z84,z734,z5,z6]),(0,[z1,z894,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z895,z5]),(0,[z1,z2,z36,z4,z208,z6]),(0,[z1,z21,z155,z4,z5,z6]),(0,[z1,z2,z3,z50,z133,z5])],[(0,[z1,z2,z3,z4,z896,z6]),(0,[z1,z424,z3,z512,z4,z5]),(0,[z86,z2,z625,z3,z4,z6]),(0,[z1,z64,z3,z65,z5,z6]),(0,[z2,z3,z4,z5,z6,z897]),(0,[z1,z2,z898,z4,z5,z6]),(0,[z1,z2,z3,z280,z6,z13])],[(0,[z146,z1,z2,z430,z5,z6]),(0,[z899,z1,z2,z4,z5,z6]),(0,[z1,z2,z3,z4,z900,z6]),(0,[z1,z2,z3,z5,z6,z195])],[(0,[z1,z424,z126,z3,z4,z6]),(0,[z19,z111,z2,z3,z4,z6]),(0,[z1,z3,z4,z901,z5,z6]),(0,[z1,z2,z3,z902,z5,z6])],[(0,[z1,z2,z3,z133,z5,z139]),(0,[z19,z2,z3,z4,z273,z6]),(0,[z1,z2,z903,z4,z5,z6]),(0,[z1,z167,z3,z4,z845,z6])]],
   [[(0,[z1,z2,z352,z3,z5,z6]),(0,[z1,z2,z403,z4,z6,z316]),(0,[z2,z3,z4,z5,z108,z716]),(0,[z146,z1,z2,z5,z6,z601]),(0,[z1,z904,z3,z4,z5,z6])],[(0,[z1,z2,z905,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z906]),(0,[z1,z907,z3,z4,z5,z6]),(0,[z86,z2,z3,z4,z6,z249])],[],[(0,[z1,z2,z3,z908,z5,z6])],[(0,[z1,z2,z3,z4,z909,z6]),(1,[z2,z749,z4,z5,z6]),(0,[z1,z2,z3,z910,z5,z6]),(1,[z1,z2,z759,z3,z4])],[(0,[z1,z808,z3,z4,z5,z6]),(0,[z1,z911,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z6,z742])],[(0,[z1,z2,z3,z4,z5,z912]),(0,[z8,z1,z2,z4,z5,z97]),(0,[z88,z1,z3,z4,z264,z6]),(0,[z913,z2,z3,z4,z5,z6])],[(0,[z1,z3,z4,z914,z5,z6]),(0,[z1,z11,z3,z4,z222,z6]),(0,[z1,z2,z711,z77,z5,z6]),(0,[z1,z2,z41,z4,z5,z134])]],
   [[(0,[z88,z1,z155,z4,z5,z6]),(0,[z1,z2,z711,z3,z5,z6]),(1,[z1,z2,z4,z6,z772])],[(0,[z117,z3,z4,z5,z53,z9])],[(0,[z1,z11,z3,z313,z5,z6])],[(0,[z1,z215,z2,z352,z3,z6]),(0,[z1,z2,z4,z5,z6,z727])],[(0,[z1,z2,z3,z4,z6,z915]),(0,[z1,z2,z3,z4,z916,z6]),(0,[z146,z1,z2,z36,z5,z153]),(0,[z1,z2,z917,z4,z5,z6])],[(0,[z228,z1,z2,z126,z3,z4]),(0,[z1,z2,z3,z4,z5,z918]),(0,[z1,z2,z3,z919,z5,z6])],[(0,[z1,z2,z3,z4,z920,z6]),(0,[z1,z167,z461,z3,z4,z6]),(0,[z1,z2,z3,z4,z208,z6])],[(0,[z1,z2,z3,z4,z319,z6]),(0,[z1,z2,z3,z4,z5,z921]),(0,[z1,z21,z110,z4,z401,z6]),(0,[z1,z922,z3,z4,z5,z6])]],
   [[(0,[z1,z2,z3,z4,z923,z6]),(0,[z1,z2,z924,z3,z4,z6]),(0,[z1,z2,z3,z925,z4,z5]),(0,[z1,z21,z725,z4,z5,z6]),(0,[z1,z2,z759,z3,z4,z172])],[(0,[z1,z926,z3,z4,z5,z6]),(0,[z1,z927,z3,z4,z5,z6]),(0,[z2,z3,z4,z715,z5,z6]),(0,[z88,z1,z3,z4,z845,z6])],[(0,[z1,z403,z3,z4,z53,z6])],[(0,[z82,z1,z92,z3,z4,z6]),(0,[z1,z2,z3,z4,z5,z928]),(0,[z2,z3,z929,z99,z5,z6]),(0,[z1,z3,z930,z4,z5,z6])],[(0,[z1,z2,z3,z931,z4,z6]),(0,[z69,z182,z2,z3,z5,z6]),(0,[z19,z63,z3,z4,z273,z6]),(1,[z1,z3,z4,z845,z6])],[(0,[z932,z1,z2,z3,z4,z6])],[(0,[z1,z933,z3,z4,z5,z6]),(0,[z1,z453,z3,z4,z5,z6]),(0,[z1,z2,z3,z934,z4,z5]),(0,[z1,z935,z3,z4,z5,z6])],[(0,[z1,z3,z4,z404,z12,z6]),(0,[z1,z2,z3,z5,z6,z774])]],
   [[],[(0,[z1,z2,z3,z4,z5,z716]),(0,[z1,z21,z110,z4,z5,z6]),(0,[z1,z64,z155,z65,z5,z6])],[(0,[z86,z1,z2,z43,z4,z6])],[(0,[z1,z2,z3,z4,z936,z6]),(0,[z228,z1,z424,z3,z4,z5]),(0,[z1,z2,z3,z481,z6,z13]),(0,[z1,z2,z937,z4,z5,z6]),(0,[z1,z406,z3,z4,z12,z6]),(0,[z1,z3,z4,z938,z5,z6])],[(0,[z1,z2,z939,z3,z5,z6]),(0,[z1,z2,z3,z940,z5,z6]),(0,[z1,z941,z3,z4,z5,z6])],[(0,[z1,z942,z2,z4,z5,z6]),(0,[z112,z808,z3,z4,z5,z6]),(0,[z8,z1,z2,z4,z5,z6]),(0,[z1,z3,z4,z5,z6,z943]),(0,[z2,z3,z4,z929,z5,z6]),(0,[z117,z8,z1,z2,z4,z5]),(0,[z1,z95,z3,z4,z5,z96])],[(0,[z1,z3,z4,z845,z5,z6]),(0,[z1,z2,z3,z79,z133,z5])],[(0,[z1,z2,z944,z4,z5,z6]),(0,[z1,z945,z3,z4,z5,z6])]],
   [[(0,[z1,z2,z3,z4,z946,z6]),(0,[z1,z947,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z948,z6]),(0,[z1,z3,z4,z5,z949,z6]),(0,[z1,z2,z4,z132,z6,z772])],[(0,[z1,z950,z3,z4,z5,z6]),(0,[z1,z167,z3,z4,z12,z6]),(0,[z951,z1,z3,z4,z5,z6]),(0,[z1,z2,z46,z4,z132,z6]),(0,[z2,z3,z4,z5,z6,z952])],[(0,[z1,z2,z3,z4,z953,z6]),(0,[z1,z46,z4,z132,z147,z6]),(0,[z1,z3,z4,z87,z147,z6])],[(0,[z1,z2,z3,z4,z954,z6]),(0,[z1,z2,z3,z5,z6,z955]),(0,[z1,z2,z3,z4,z5,z956]),(0,[z1,z2,z41,z3,z5,z195]),(0,[z1,z957,z3,z4,z5,z6])],[(0,[z1,z248,z3,z4,z5,z6])],[],[(0,[z57,z808,z3,z4,z5,z6]),(0,[z1,z2,z958,z4,z5,z6]),(0,[z1,z11,z3,z423,z5,z6]),(0,[z1,z110,z725,z4,z5,z6])],[(0,[z1,z354,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z959]),(0,[z146,z1,z2,z3,z5,z153]),(0,[z1,z2,z41,z4,z5,z727])]],
   [[(0,[z1,z2,z3,z960,z5,z6]),(0,[z59,z184,z2,z136,z5,z6]),(0,[z86,z382,z2,z3,z4,z6])],[(0,[z1,z2,z3,z4,z6,z961]),(0,[z1,z962,z2,z3,z4,z6])],[(0,[z1,z963,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z964]),(0,[z1,z3,z965,z4,z5,z6]),(0,[z1,z2,z4,z5,z727,z42]),(0,[z1,z2,z41,z114,z5,z134])],[(0,[z1,z2,z3,z4,z6,z966]),(0,[z1,z3,z4,z5,z967,z6]),(0,[z1,z968,z3,z4,z5,z6]),(0,[z1,z2,z969,z4,z5,z6]),(0,[z1,z2,z3,z87,z6,z742])],[(0,[z1,z2,z3,z970,z5,z6]),(0,[z82,z684,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z6,z971]),(0,[z1,z2,z972,z3,z5,z6])],[(0,[z1,z2,z3,z973,z4,z6]),(0,[z1,z2,z3,z5,z395,z97])],[(0,[z1,z2,z749,z4,z5,z6]),(0,[z1,z2,z3,z4,z845,z6]),(0,[z1,z2,z759,z3,z4,z5])],[(0,[z1,z2,z3,z4,z5,z974])]],
   [[(0,[z1,z110,z260,z4,z5,z6]),(0,[z1,z2,z759,z3,z4,z20])],[(0,[z1,z2,z975,z4,z5,z6]),(0,[z1,z2,z3,z4,z976,z6]),(0,[z102,z2,z207,z3,z5,z6])],[(0,[z1,z2,z126,z3,z512,z4]),(0,[z1,z453,z73,z77,z5,z6])],[(0,[z1,z2,z977,z3,z4,z6]),(0,[z228,z1,z98,z3,z4,z5]),(0,[z1,z3,z4,z100,z319,z6])],[(0,[z1,z184,z424,z3,z5,z6]),(0,[z1,z2,z978,z4,z5,z6])],[(0,[z1,z95,z3,z4,z5,z432]),(0,[z228,z1,z2,z3,z4,z5]),(0,[z1,z2,z3,z979,z4,z6])],[(0,[z1,z2,z980,z4,z5,z6])],[]],
   [[(0,[z1,z2,z3,z4,z5,z722])],[(0,[z1,z2,z3,z4,z981,z5]),(0,[z1,z2,z3,z4,z5,z982]),(0,[z1,z2,z70,z3,z5,z139]),(0,[z19,z3,z4,z199,z273,z6]),(0,[z1,z983,z3,z4,z5,z6])],[(0,[z1,z2,z984,z4,z5,z6]),(0,[z1,z2,z985,z4,z5,z6])],[(0,[z2,z3,z271,z929,z5,z6]),(0,[z1,z72,z2,z4,z6,z674])],[(0,[z1,z3,z4,z5,z6,z986]),(0,[z1,z2,z3,z4,z987,z5]),(0,[z1,z2,z3,z988,z4,z6])],[(0,[z1,z64,z3,z65,z222,z6]),(0,[z2,z989,z3,z4,z5,z6]),(0,[z990,z2,z3,z4,z5,z6])],[(0,[z1,z991,z3,z4,z5,z6]),(0,[z1,z2,z3,z992,z5,z6]),(0,[z1,z2,z993,z4,z5,z6])],[(0,[z1,z2,z3,z35,z133,z5]),(0,[z1,z2,z3,z4,z6,z994])]],
   [[(0,[z107,z2,z3,z4,z5,z108]),(0,[z1,z2,z3,z4,z995,z6]),(0,[z1,z996,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z6,z997]),(0,[z1,z2,z3,z4,z6,z204]),(0,[z1,z2,z3,z4,z5,z998]),(0,[z1,z2,z3,z4,z5,z774])],[(0,[z1,z2,z999,z4,z5,z6]),(0,[z1,z2,z1000,z4,z5,z6])],[(0,[z137,z2,z4,z5,z6,z326]),(0,[z1,z171,z2,z759,z3,z4])],[(0,[z1,z167,z3,z4,z499,z6]),(0,[z19,z2,z3,z4,z269,z6]),(0,[z1,z2,z73,z664,z5,z6])],[(0,[z1,z3,z1001,z4,z5,z6]),(0,[z1,z2,z46,z604,z4,z6]),(0,[z1,z2,z1002,z4,z5,z6]),(0,[z1,z2,z43,z4,z5,z6])],[(0,[z1,z2,z4,z5,z6,z1003])],[(0,[z1,z2,z3,z4,z1004,z5]),(0,[z1,z1005,z3,z4,z5,z6]),(0,[z1,z1006,z3,z4,z5,z6]),(0,[z1,z2,z73,z327,z5,z6])]],
   [[(0,[z1,z2,z3,z4,z6,z1007]),(0,[z1,z2,z1008,z3,z4,z6]),(0,[z19,z684,z2,z3,z4,z6]),(0,[z1009,z2,z3,z4,z5,z6])],[(0,[z1,z3,z4,z5,z6,z1010]),(0,[z1,z2,z4,z5,z134,z303]),(0,[z1,z2,z3,z929,z5,z6]),(0,[z1,z2,z3,z4,z1011,z6])],[(0,[z112,z57,z3,z4,z5,z6]),(0,[z1,z2,z3,z4,z1012,z6]),(0,[z69,z2,z3,z929,z5,z6]),(0,[z1,z2,z43,z4,z12,z6]),(0,[z1,z1013,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z6]),(0,[z59,z228,z2,z136,z4,z5]),(0,[z1,z2,z3,z1014,z5,z6]),(0,[z102,z2,z3,z99,z5,z229]),(0,[z69,z3,z271,z100,z5,z6]),(0,[z1,z7,z3,z4,z6,z204]),(0,[z1,z2,z3,z1015,z5,z6]),(0,[z1,z21,z449,z4,z5,z6]),(0,[z1,z2,z3,z4,z5,z1016])],[(0,[z1,z184,z98,z3,z5,z6]),(1,[z2,z3,z4,z715,z6]),(0,[z1,z3,z1017,z4,z5,z6]),(0,[z1,z37,z2,z43,z6,z13])],[(0,[z112,z1,z155,z4,z5,z6]),(0,[z59,z2,z126,z136,z4,z6]),(0,[z2,z3,z749,z4,z5,z6]),(0,[z1,z2,z3,z4,z1018,z6]),(0,[z1,z2,z3,z79,z5,z130])],[(0,[z1,z184,z2,z3,z5,z6]),(0,[z1,z11,z3,z84,z5,z6]),(0,[z1,z2,z3,z1019,z5,z6])],[]],
   [[(0,[z1,z2,z1020,z4,z5,z6]),(0,[z1,z2,z3,z1021,z5,z6]),(0,[z1,z2,z3,z1022,z5,z6]),(0,[z1,z2,z4,z5,z6,z1023])],[(0,[z1,z2,z60,z5,z6,z316]),(0,[z1,z1024,z3,z4,z5,z6])],[(0,[z1,z98,z3,z512,z4,z5]),(0,[z1,z1025,z3,z4,z5,z6]),(0,[z102,z2,z3,z99,z5,z139]),(0,[z1,z2,z1026,z4,z5,z6]),(0,[z1,z2,z1027,z3,z5,z6])],[(0,[z1,z1028,z3,z4,z5,z6]),(0,[z1,z2,z3,z1029,z5,z6]),(0,[z1,z2,z3,z4,z1030,z6]),(0,[z1,z1031,z3,z4,z5,z6]),(0,[z1,z1032,z3,z4,z5,z6]),(0,[z1,z2,z41,z5,z134,z195]),(0,[z1,z37,z2,z6,z16,z13])],[(0,[z1,z98,z126,z3,z4,z6]),(0,[z1,z2,z3,z4,z5,z1033]),(0,[z1,z3,z4,z1034,z5,z6])],[(0,[z1,z2,z3,z702,z87,z6]),(0,[z1,z2,z759,z3,z4,z6])],[(0,[z1,z3,z4,z5,z6,z1035]),(0,[z88,z1,z3,z4,z263,z6]),(0,[z1,z11,z3,z734,z5,z6]),(0,[z1,z3,z4,z527,z12,z6]),(0,[z1,z2,z4,z5,z6,z16]),(0,[z1,z67,z3,z4,z6,z13])],[(0,[z1,z2,z1036,z3,z4,z5]),(0,[z1,z2,z3,z4,z1037,z6]),(0,[z1,z3,z4,z65,z401,z6]),(0,[z1,z1038,z3,z4,z5,z6])]],
   [[(0,[z1,z1039,z2,z4,z5,z6])],[(0,[z1,z2,z1040,z4,z5,z6]),(0,[z1,z2,z3,z4,z1041,z6]),(0,[z59,z2,z749,z4,z5,z6]),(0,[z1,z1042,z3,z4,z5,z6]),(0,[z102,z2,z3,z929,z5,z6]),(0,[z1,z1043,z3,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z1044]),(0,[z1,z1045,z2,z3,z4,z6]),(0,[z1,z2,z46,z4,z494,z6]),(0,[z1,z2,z3,z5,z774,z97])],[(0,[z1,z2,z3,z1046,z5,z6]),(0,[z1,z243,z73,z4,z5,z6])],[(0,[z82,z92,z233,z3,z4,z6]),(0,[z1,z7,z3,z4,z319,z6]),(0,[z1,z2,z3,z4,z1047,z6]),(0,[z1,z2,z3,z4,z6,z1048])],[(0,[z1,z2,z3,z4,z5,z1049]),(0,[z1,z2,z3,z1050,z4,z5]),(0,[z59,z424,z136,z4,z5,z6])],[(0,[z1,z2,z3,z4,z5,z1051]),(0,[z1,z2,z3,z4,z1052,z6])],[(0,[z82,z586,z3,z4,z5,z6]),(0,[z1,z3,z4,z65,z222,z6]),(0,[z1,z2,z3,z4,z1053,z6])]],
   [[(0,[z1,z3,z4,z1054,z5,z6])],[(0,[z1,z64,z156,z65,z5,z6])],[(0,[z1,z2,z1055,z4,z5,z6]),(1,[z2,z3,z929,z5,z6]),(0,[z1056,z2,z3,z4,z5,z6])],[(0,[z1,z1057,z3,z4,z5,z6]),(1,[z1,z725,z4,z5,z6]),(0,[z1,z2,z36,z648,z5,z6])],[(0,[z1,z2,z3,z79,z5,z774])],[(0,[z1,z215,z2,z3,z512,z4]),(0,[z1,z3,z4,z100,z6,z204]),(0,[z1,z2,z3,z285,z235,z6]),(0,[z1,z2,z3,z4,z1058,z6])],[(0,[z1,z2,z3,z1059,z5,z6]),(0,[z2,z3,z4,z715,z273,z6]),(0,[z1,z3,z4,z845,z12,z6]),(0,[z1,z453,z3,z4,z30,z6])],[(0,[z1,z2,z3,z5,z6,z1060]),(0,[z1,z2,z3,z4,z5,z1061]),(0,[z1,z1062,z3,z4,z5,z6]),(0,[z1,z381,z3,z65,z5,z6]),(0,[z1,z2,z4,z5,z6,z1063]),(0,[z1,z2,z73,z77,z5,z6]),(0,[z1,z2,z3,z133,z5,z774])]],
   [[(0,[z2,z3,z4,z5,z716,z9]),(0,[z1,z2,z155,z4,z5,z6]),(0,[z1,z1064,z3,z4,z5,z6])],[(0,[z1,z541,z3,z4,z12,z6]),(0,[z1,z2,z3,z4,z1065,z6])],[(0,[z1,z2,z3,z4,z1066,z6])],[],[(0,[z1,z2,z3,z4,z1067,z6]),(0,[z1,z354,z3,z4,z235,z6]),(0,[z1,z2,z3,z4,z1068,z6])],[(0,[z1,z3,z574,z65,z5,z6])],[(0,[z1,z2,z1069,z3,z4,z5]),(0,[z117,z2,z4,z5,z316,z9]),(0,[z1,z2,z3,z389,z87,z6]),(0,[z1,z2,z4,z132,z6,z332]),(0,[z1,z2,z3,z114,z5,z6]),(0,[z1,z1070,z3,z4,z5,z6])],[(0,[z1,z98,z3,z4,z5,z6]),(0,[z1,z3,z4,z100,z5,z6]),(0,[z1,z64,z3,z65,z359,z6]),(0,[z1,z2,z3,z4,z115,z5]),(0,[z1,z37,z2,z3,z6,z13]),(0,[z1,z1071,z3,z4,z5,z6])]]]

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
theorem pb0 : chunkB SB 1 ((bkA.flatten.flatten.drop 0).take 555) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb1 : chunkB SB 1 ((bkA.flatten.flatten.drop 555).take 486) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pbend : ((bkA.flatten.flatten.drop 1041)).isEmpty = true := by
  decide +kernel

theorem windowsB : windowsG (chunkB SB 1) bkA.flatten.flatten 0 [555, 486] = true :=
  windowsG_cons pb0 (windowsG_cons pb1 (windowsG_nil pbend))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc0 : chunkOK 5 ((bkB.flatten.drop 0).take 183).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc1 : chunkOK 5 ((bkB.flatten.drop 183).take 73).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pcend : ((bkB.flatten.drop 256)).isEmpty = true := by
  decide +kernel

theorem windowsC : windowsF 5 bkB.flatten 0 [183, 73] = true :=
  windowsF_cons pc0 (windowsF_cons pc1 (windowsF_nil pcend))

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

end PEqualNP.Outside.L_meta_85081

theorem PEqualNP.Outside.L_meta_85081 :
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3941132936 * 2 ^ 32 + 3934838784) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3941132936 * 2 ^ 32 + 3934838784) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_85081.solve